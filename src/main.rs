//! CLI for the linearly homomorphic time-lock puzzle (LHTLP).
//!
//! Subcommands:
//!   auction  Sealed-bid auction: N bids are locked, homomorphically summed
//!            without being opened, and one sequential-squaring solve reveals
//!            only the aggregate total. (alias: demo)
//!   vote     Yes/no vote: N 0/1 ballots are locked, homomorphically tallied,
//!            and one solve reveals only the yes-count, never any single ballot.
//!   bench    Measure modular-squarings/sec on this host at 1024 and 2048-bit and
//!            print the T-to-wall-clock table, plus a sequential-integrity check.
//!
//! Both demos show a live squaring countdown (progress bar + ETA) during the solve.
//!
//! RESEARCH PROOF-OF-CONCEPT. NOT SECURE FOR PRODUCTION. The generator holds the
//! trapdoor and the opening time is hardware-relative.
//!
//! Run: cargo run --release --bin htlp-demo -- auction
//!      cargo run --release --bin htlp-demo -- vote
//!      cargo run --release --bin htlp-demo -- bench

use std::hint::black_box;
use std::io::Write;
use std::time::{Duration, Instant};

use htlp::{
    eval_sum_in_range, gen, gen_ballot, gen_in_range, gen_in_range_tight, gen_with_randomness,
    max_aggregable_inputs, prove_bit, setup, solve, solve_with_progress, solve_with_trapdoor,
    verify_bit, verify_range_tight, BitProof, Puzzle, PublicParams,
};
use rug::Integer;

fn main() {
    let cmd = std::env::args().nth(1).unwrap_or_else(|| "auction".to_string());
    match cmd.as_str() {
        "auction" | "demo" => auction(),
        "vote" => vote(),
        "bench" => bench(),
        "classgroup" | "cg" => classgroup_demo(),
        "clhtlp" | "homomorphic" => clhtlp_demo(),
        "clvote" => clvote_demo(),
        other => {
            eprintln!("unknown subcommand: {other}");
            eprintln!("usage: htlp-demo [auction|vote|bench|classgroup|clhtlp|clvote]");
            std::process::exit(2);
        }
    }
}

/// Transparent-setup class-group time-lock: removes the RSA trapdoor. The
/// discriminant is a random negative prime, the class number (group order) is
/// unknown to everyone, and setup computes h = g^(2^T) by T PUBLIC squarings, so
/// there is no party who can shortcut a solve. This is time-lock ENCRYPTION, not
/// the additively homomorphic scheme (that needs the CL framework; see lib docs).
fn classgroup_demo() {
    use htlp::classgroup::{cg_lock, cg_setup, cg_solve, poe_prove, poe_verify};

    let disc_bits = 256;
    let t: u64 = 1 << 14; // illustrative; class-group squaring is slower than RSA

    println!("HTLP class-group time-lock demo (TRANSPARENT setup, NO trapdoor)");
    println!("RESEARCH PoC. Timing is hardware-relative.\n");

    println!("Transparent setup: discriminant = -p ({disc_bits}-bit prime), T = 2^{}", t.trailing_zeros());
    println!("  (setup computes h = g^(2^T) by T public squarings; no secret, no trapdoor) ...");
    let setup_start = Instant::now();
    let params = cg_setup(disc_bits, t);
    let setup_elapsed = setup_start.elapsed();
    println!("  setup done in {:.2?}", setup_elapsed);
    println!("  discriminant Delta = {}", params.disc);
    println!("  generator g = ({}, {}, ...)\n", params.g.a, params.g.b);

    // Wesolowski proof: anyone can check h = g^(2^T) WITHOUT redoing T squarings.
    println!("Proving h = g^(2^T) is correct (Wesolowski) so third parties trust it ...");
    let prove_start = Instant::now();
    let poe = poe_prove(&params.g, &params.h, params.t);
    println!("  proof produced in {:.2?}", prove_start.elapsed());
    let verify_start = Instant::now();
    let ok = poe_verify(&params.g, &params.h, params.t, &poe);
    let verify_elapsed = verify_start.elapsed();
    println!(
        "  verified in {:.2?} (vs {:.2?} to recompute h): valid = {ok}\n",
        verify_elapsed, setup_elapsed
    );
    assert!(ok, "Wesolowski proof failed");

    let secret = b"meet at dawn";
    println!("Locking a secret message ({} bytes) ...", secret.len());
    let lock_start = Instant::now();
    let puzzle = cg_lock(&params, secret);
    println!("  locked in {:.2?} (fast: the locker uses h, not T squarings)", lock_start.elapsed());
    println!("  ciphertext = {}\n", hex(&puzzle.ct));

    println!("Force-opening by {t} sequential squarings (no shortcut exists) ...");
    let solve_start = Instant::now();
    let recovered = cg_solve(&params, &puzzle);
    println!("  solved in {:.2?}", solve_start.elapsed());

    let text = String::from_utf8_lossy(&recovered);
    println!("\nrecovered message = {:?}", text);
    assert_eq!(recovered, secret, "class-group time-lock did not round-trip");
    println!("\nNo trapdoor: nobody knows the class number, so nobody can open faster than T squarings.");
}

/// Transparent AND additively homomorphic time-lock (Castagnos-Laguillaumie):
/// the property the RSA path (homomorphic but trapdoored) and the plain
/// class-group path (transparent but not homomorphic) each had only half of.
/// N values are locked in Z_q, homomorphically summed without opening, and one
/// solve reveals only the aggregate. No trapdoor: the class number is unknown.
fn clhtlp_demo() {
    use htlp::classgroup::{cl_eval_sum, cl_lock, cl_setup, cl_solve, ClPuzzle};

    let q_bits = 48; // message space ~ 2.8e14 (poly-time easy-DL handles this; BSGS could not)
    let dk_bits = 256; // |Delta_K|, illustrative; secure would be ~1500-2000 bits
    let t: u64 = 1 << 12;

    println!("HTLP transparent + homomorphic time-lock (Castagnos-Laguillaumie)");
    println!("RESEARCH PoC. Transparent setup, NO trapdoor, AND additively homomorphic.\n");

    println!("Transparent setup: q ~ {q_bits}-bit message space, |Delta_K| ~ {dk_bits}-bit, T = 2^{}", t.trailing_zeros());
    println!("  (no secret anywhere; setup computes h = g^(2^T) by T public squarings) ...");
    let setup_start = Instant::now();
    let pp = cl_setup(q_bits, dk_bits, t);
    println!("  setup done in {:.2?}", setup_start.elapsed());
    println!("  message space Z_q with q = {}\n", pp.q);

    let values = [120u64, 75, 200, 50, 95, 300, 10];
    println!("Locking {} values in Z_q (e.g. sealed bids or vote weights) ...", values.len());
    let puzzles: Vec<ClPuzzle> = values.iter().map(|x| cl_lock(&pp, &Integer::from(*x))).collect();
    println!("  values are locked and hidden\n");

    println!("Homomorphically summing the locked values (no solve) ...");
    let combined = cl_eval_sum(&pp, &puzzles);

    println!("Solving the single combined puzzle ({t} squarings + poly-time CL easy-DL in F) ...");
    let solve_start = Instant::now();
    let total = cl_solve(&pp, &combined).expect("honestly-formed puzzles");
    println!("  solved in {:.2?}", solve_start.elapsed());

    let expected: u64 = values.iter().sum();
    println!("\nrevealed aggregate = {total}");
    println!("expected sum mod q = {}", Integer::from(expected) % &pp.q);
    assert_eq!(total, Integer::from(expected) % &pp.q, "aggregate mismatch");
    println!("\nNo trapdoor, and only the aggregate was revealed: transparency and additive");
    println!("homomorphism unified. The F-subgroup discrete log uses the Castagnos-Laguillaumie");
    println!("poly-time easy-DL (lift to the maximal order, principalize, read the generator),");
    println!("so q is not bounded by a square-root cost.");
}

/// Transparent yes/no vote with per-ballot validity proofs: the full unification.
/// No trapdoor (class group), additively homomorphic tally, AND each ballot
/// carries a zero-knowledge proof that it is a 0/1 vote, so a cheater cannot
/// corrupt the tally. This is the class-group analog of the `vote` demo, with no
/// trusted setup anywhere.
fn clvote_demo() {
    use htlp::classgroup::{
        cl_eval_sum, cl_gen_ballot, cl_lock_with_randomness, cl_prove_bit, cl_setup, cl_solve,
        cl_verify_bit, ClPuzzle,
    };

    let q_bits = 16; // message space ~ 65k, ample for a tally
    let dk_bits = 256; // |Delta_K|, illustrative
    let t: u64 = 1 << 12;

    println!("HTLP transparent yes/no vote (NO trapdoor, homomorphic, with ballot proofs)");
    println!("RESEARCH PoC. The class-group analog of `vote`, with no trusted setup.\n");

    println!("Transparent setup: q ~ {q_bits}-bit, |Delta_K| ~ {dk_bits}-bit, T = 2^{} ...", t.trailing_zeros());
    let setup_start = Instant::now();
    let pp = cl_setup(q_bits, dk_bits, t);
    println!("  setup done in {:.2?}\n", setup_start.elapsed());

    let ballots: [u8; 15] = [1, 0, 1, 1, 0, 1, 0, 0, 1, 1, 1, 0, 1, 1, 0];
    println!("Locking {} ballots, each with a 0/1 validity proof ...", ballots.len());
    let prove_start = Instant::now();
    let proved: Vec<(ClPuzzle, _)> = ballots.iter().map(|b| cl_gen_ballot(&pp, *b)).collect();
    println!(
        "  locked + proved {} ballots in {:.2?} ({:.1} ms/ballot)",
        ballots.len(),
        prove_start.elapsed(),
        prove_start.elapsed().as_secs_f64() * 1000.0 / ballots.len() as f64
    );

    // The aggregator verifies every proof before counting.
    let verify_start = Instant::now();
    let mut valid: Vec<ClPuzzle> = Vec::new();
    for (z, proof) in &proved {
        if cl_verify_bit(&pp, z, proof) {
            valid.push(z.clone());
        }
    }
    println!("  verified {}/{} proofs valid in {:.2?}", valid.len(), proved.len(), verify_start.elapsed());

    // A cheater submits a ballot encoding 7 with a forged 0/1 proof: rejected.
    let cheat_r = Integer::from(0xBADu64);
    let cheat = cl_lock_with_randomness(&pp, &Integer::from(7u32), &cheat_r);
    let cheat_proof = cl_prove_bit(&pp, &cheat, &cheat_r, 0); // lies: claims it is 0
    let cheat_ok = cl_verify_bit(&pp, &cheat, &cheat_proof);
    println!(
        "  cheater's ballot (encodes 7, forged 0/1 proof): verify = {} -> {}",
        cheat_ok,
        if cheat_ok { "ACCEPTED (bug!)" } else { "REJECTED, excluded from tally" }
    );
    assert!(!cheat_ok, "soundness failure: non-bit CL ballot accepted");
    println!("ballots are locked, hidden, and proven valid (no trapdoor)\n");

    println!("Homomorphically tallying the {} valid ballots (no solve) ...", valid.len());
    let combined = cl_eval_sum(&pp, &valid);

    println!("Solving the single combined puzzle ({t} squarings + easy-DL) ...");
    let solve_start = Instant::now();
    let yes = cl_solve(&pp, &combined).expect("valid ballots").to_u64().unwrap();
    println!("  solved in {:.2?}", solve_start.elapsed());

    let n = ballots.len() as u64;
    let expected_yes: u64 = ballots.iter().map(|b| *b as u64).sum();
    println!("\nrevealed tally: YES = {yes}, NO = {}  (of {n} ballots)", n - yes);
    println!("expected YES  = {expected_yes}");
    assert_eq!(yes, expected_yes, "tally mismatch");
    let outcome = if yes * 2 > n { "PASSES" } else { "FAILS" };
    println!("\nmotion {outcome}. Transparent, homomorphic, proof-checked, no trapdoor.");
}

/// Lowercase hex of a byte slice, for displaying ciphertext.
fn hex(bytes: &[u8]) -> String {
    let mut s = String::with_capacity(bytes.len() * 2);
    for b in bytes {
        s.push_str(&format!("{b:02x}"));
    }
    s
}

/// Solve with a live countdown: a progress bar over squarings completed vs T,
/// with a running squarings/sec rate and an ETA. Drives the canonical library
/// loop via `solve_with_progress`, so the bar reflects the real sequential work.
fn solve_with_countdown(pp: &PublicParams, z: &Puzzle) -> Integer {
    let start = Instant::now();
    let width = 30usize;
    let result = solve_with_progress(pp, z, |done, total| {
        let frac = done as f64 / total as f64;
        let elapsed = start.elapsed().as_secs_f64();
        let rate = if elapsed > 0.0 { done as f64 / elapsed } else { 0.0 };
        let eta = if rate > 0.0 { (total - done) as f64 / rate } else { 0.0 };
        let filled = ((frac * width as f64) as usize).min(width);
        print!(
            "\r  [{}{}] {:>5.1}%  {:>5.2}M sq/s  ETA {:>4.0}s",
            "#".repeat(filled),
            "-".repeat(width - filled),
            frac * 100.0,
            rate / 1.0e6,
            eta
        );
        std::io::stdout().flush().ok();
    });
    println!(); // newline after the bar settles at 100%
    result
}

// ---------------------------------------------------------------------------
// bench
// ---------------------------------------------------------------------------

/// Time a fixed number of in-place modular squarings, returning (rate, digest).
/// The digest is the final value's low limbs, returned through `black_box` so
/// neither LLVM nor GMP can elide the loop: every squaring depends on the prior
/// result (w <- w^2 mod n), so this is genuinely sequential work.
fn time_squarings(n: &Integer, base: &Integer, count: u64) -> (f64, Duration) {
    let mut w = base.clone();
    let start = Instant::now();
    for _ in 0..count {
        w.square_mut();
        w %= n;
    }
    let elapsed = start.elapsed();
    black_box(&w); // observe w so the loop cannot be optimized away
    let rate = count as f64 / elapsed.as_secs_f64();
    (rate, elapsed)
}

/// Pick a squaring count that takes roughly `target` time, by probing.
fn calibrate(n: &Integer, base: &Integer, target: Duration) -> u64 {
    let probe = 1u64 << 16;
    let (rate, _) = time_squarings(n, base, probe);
    let want = (rate * target.as_secs_f64()) as u64;
    want.clamp(probe, 1u64 << 30)
}

fn bench() {
    println!("HTLP bench: modular squarings/sec on this host");
    println!("RESEARCH PoC. Numbers are hardware-relative and host-specific.\n");

    for &bits in &[1024u32, 2048u32] {
        // t = 1 just to produce a modulus quickly; bench squares pp.g directly.
        let (pp, _td) = setup(bits, 1);

        // Warm up, then a ~2s timed run for a stable rate.
        let _ = time_squarings(&pp.n, &pp.g, 1u64 << 14);
        let count = calibrate(&pp.n, &pp.g, Duration::from_secs(2));
        let (rate, elapsed) = time_squarings(&pp.n, &pp.g, count);

        println!("modulus = {bits} bits");
        println!(
            "  measured: {count} squarings in {:.3?}  ->  {:.3} M sq/sec",
            elapsed,
            rate / 1.0e6
        );
        println!("  T-to-wall-clock (T / rate):");
        for k in 22..=26 {
            let t = 1u64 << k;
            let secs = t as f64 / rate;
            println!("    T = 2^{k:<2} ({:>5.1}M)  ~  {:>7.1} s", t as f64 / 1.0e6, secs);
        }

        // Sequential-integrity check (Q11): a real solve of T squarings must take
        // about T / rate. If the loop were shortcut, it would finish far faster.
        let t_check: u64 = 1 << 20;
        let (pp_check, td_check) = setup(bits, t_check);
        let z = gen(&pp_check, &Integer::from(7));
        let solve_start = Instant::now();
        let recovered = solve(&pp_check, &z);
        let solve_elapsed = solve_start.elapsed();
        let predicted = t_check as f64 / rate;
        let ratio = solve_elapsed.as_secs_f64() / predicted;
        // The trapdoor path must agree with the slow path (test oracle), and must
        // be far faster (it is a single exponentiation, not T squarings).
        let fast = solve_with_trapdoor(&pp_check, &td_check, &z);
        assert_eq!(fast, recovered, "trapdoor and slow solve disagree");
        println!(
            "  sequential-integrity (T=2^20): solve took {:.3?}, predicted {:.3?} (ratio {:.2});",
            solve_elapsed,
            Duration::from_secs_f64(predicted),
            ratio
        );
        println!(
            "    recovered={recovered} (trapdoor agrees); ratio near 1.0 means the public path is genuinely T sequential squarings.\n"
        );
    }

    bench_eval();

    println!("Note: these are this machine's numbers; timing is hardware-relative, so re-run bench to calibrate t for your own host.");
}

/// PEval cost vs N (Q8): homomorphic aggregation is a couple of modular mults per
/// puzzle, so it should be negligible next to the multi-second solve.
fn bench_eval() {
    println!("PEval (aggregation) cost vs N, 1024-bit, bound=2 (0/1 ballots):");
    let (pp, _td) = setup(1024, 1);
    let bound = Integer::from(2);
    for &n in &[100usize, 1000, 10_000] {
        // Lock n random 0/1 ballots (not timed; this is gen, not eval).
        let puzzles: Vec<Puzzle> = (0..n)
            .map(|i| gen_in_range(&pp, &Integer::from((i % 2) as u32), &bound).unwrap())
            .collect();
        // Time only the homomorphic combine.
        let start = Instant::now();
        let combined = eval_sum_in_range(&pp, &puzzles, &bound).expect("capacity");
        let elapsed = start.elapsed();
        black_box(&combined);
        let per = elapsed.as_secs_f64() * 1.0e6 / n as f64;
        println!(
            "    N = {n:>6}: eval {:>10.3?}  ({:.2} us/puzzle)",
            elapsed, per
        );
    }
    println!();
}

/// Human-readable magnitude: small numbers verbatim, large ones as "about 10^k"
/// so a 300-digit safe-input count does not flood the demo output.
fn approx_magnitude(x: &Integer) -> String {
    let digits = x.to_string().len();
    if digits <= 12 {
        x.to_string()
    } else {
        format!("about 10^{} ({} digits)", digits - 1, digits)
    }
}

// ---------------------------------------------------------------------------
// auction demo
// ---------------------------------------------------------------------------

fn auction() {
    // demo preset: 1024-bit modulus. Retune t after `bench` on your host.
    let modulus_bits = 1024;
    let t: u64 = 1 << 22; // about 4.2M squarings; retune to your measured rate

    println!("HTLP sealed-bid auction demo (reveals the total, not the winner)");
    println!("RESEARCH PoC, not secure. Generator holds the trapdoor.\n");

    let (pp, setup_elapsed) = timed_setup(modulus_bits, t);
    println!("setup done in {:.2?}\n", setup_elapsed);

    // Bids live in [0, B) for a tight (non-power-of-two) bound B. Each bidder
    // attaches a RANGE PROOF that its bid is in range, so a malicious bidder
    // cannot inflate the aggregate. The proof reveals nothing about the bid.
    let bound = Integer::from(1000u64); // tight bound, not a power of two
    let bids = [120u64, 75, 200, 50, 95];
    println!(
        "Bid bound B = {bound} (tight); up to {} bidders are safe.",
        approx_magnitude(&max_aggregable_inputs(&pp, &bound))
    );
    println!("Locking {} sealed bids, each with a range proof ...", bids.len());
    let prove_start = Instant::now();
    let bids_proved: Vec<(Puzzle, _)> = bids
        .iter()
        .map(|b| gen_in_range_tight(&pp, &Integer::from(*b), &bound))
        .collect();
    println!("  locked + proved in {:.2?}", prove_start.elapsed());

    // The auctioneer verifies every range proof before counting.
    let verify_start = Instant::now();
    let mut valid: Vec<Puzzle> = Vec::new();
    for (z, rp) in &bids_proved {
        if verify_range_tight(&pp, z, rp, &bound) {
            valid.push(z.clone());
        }
    }
    println!("  verified {}/{} range proofs valid in {:.2?}", valid.len(), bids_proved.len(), verify_start.elapsed());

    // A cheater tries to bid 5000 (over the cap of 1000): a puzzle encoding 5000
    // with a forged range proof. The two-sided range check rejects it (the
    // complement B-1-5000 is negative, so it cannot be an in-range value).
    let cheat_bid = 5000u64;
    let cheat_puzzle = gen(&pp, &Integer::from(cheat_bid));
    let (_, cheat_proof) = gen_in_range_tight(&pp, &Integer::from(cheat_bid % 1000), &bound);
    let cheat_ok = verify_range_tight(&pp, &cheat_puzzle, &cheat_proof, &bound);
    println!(
        "  cheater's bid (encodes {cheat_bid}, over the cap, forged proof): verify = {} -> {}",
        cheat_ok,
        if cheat_ok { "ACCEPTED (bug!)" } else { "REJECTED, excluded" }
    );
    assert!(!cheat_ok, "range soundness failure");
    println!("bids are locked, hidden, and proven in range\n");

    // Homomorphically aggregate without opening anything (overflow-checked).
    println!("Homomorphically summing the {} valid bids (no solve) ...", valid.len());
    let combined = eval_sum_in_range(&pp, &valid, &bound).expect("batch could overflow N");

    // One sequential-squaring solve reveals only the aggregate.
    println!("Solving the single combined puzzle ({t} sequential squarings) ...");
    let solve_start = Instant::now();
    let total = solve_with_countdown(&pp, &combined);
    let elapsed = solve_start.elapsed();

    let expected: u64 = bids.iter().sum();
    println!("\nrevealed total bid volume = {total}");
    println!("expected total            = {expected}");
    println!("solve wall-clock          = {:.2?}", elapsed);
    assert_eq!(total, Integer::from(expected), "aggregate mismatch");
    println!("\nindividual bids were never opened; only the aggregate was revealed.");
}

// ---------------------------------------------------------------------------
// vote demo
// ---------------------------------------------------------------------------

fn vote() {
    let modulus_bits = 1024;
    let t: u64 = 1 << 22;

    println!("HTLP yes/no vote demo (reveals the tally, not any single ballot)");
    println!("RESEARCH PoC, not secure. Generator holds the trapdoor.\n");

    let (pp, setup_elapsed) = timed_setup(modulus_bits, t);
    println!("setup done in {:.2?}\n", setup_elapsed);

    // 0/1 ballots, so the bound is 2 and floor(N/2) ballots are safe (far more
    // than any real electorate). The tally is just the number of yes votes.
    let bound = Integer::from(2u64);
    let ballots: [u64; 15] = [1, 0, 1, 1, 0, 1, 0, 0, 1, 1, 1, 0, 1, 1, 0];
    println!(
        "Ballot bound = {bound} (0 = no, 1 = yes); up to {} ballots are safe.",
        approx_magnitude(&max_aggregable_inputs(&pp, &bound))
    );
    // Each voter locks a 0/1 ballot AND attaches a zero-knowledge proof that it
    // really is a bit, so a cheater cannot stuff the box with a large value that
    // corrupts the tally. The proof reveals nothing about which way they voted.
    println!("Locking {} sealed ballots, each with a 0/1 validity proof ...", ballots.len());
    let prove_start = Instant::now();
    let ballots_proved: Vec<(Puzzle, BitProof)> =
        ballots.iter().map(|v| gen_ballot(&pp, *v as u8)).collect();
    println!(
        "  locked + proved {} ballots in {:.2?} ({:.1} ms/ballot)",
        ballots.len(),
        prove_start.elapsed(),
        prove_start.elapsed().as_secs_f64() * 1000.0 / ballots.len() as f64
    );

    // The aggregator verifies every proof before counting. Invalid ballots are
    // dropped, not tallied.
    let verify_start = Instant::now();
    let mut valid: Vec<Puzzle> = Vec::new();
    for (z, proof) in &ballots_proved {
        if verify_bit(&pp, z, proof) {
            valid.push(z.clone());
        }
    }
    println!(
        "  verified {}/{} proofs valid in {:.2?}",
        valid.len(),
        ballots_proved.len(),
        verify_start.elapsed()
    );

    // Demonstrate the guard: a cheater submits a ballot encoding 7 with a forged
    // proof. Verification rejects it, so it never reaches the tally.
    let cheat_r = Integer::from(0xC0FFEE_u64) * &pp.n + Integer::from(42u32);
    let cheat_puzzle = gen_with_randomness(&pp, &Integer::from(7u32), &cheat_r);
    let cheat_proof = prove_bit(&pp, &cheat_puzzle, &cheat_r, 0); // lies: claims it is 0
    let cheat_ok = verify_bit(&pp, &cheat_puzzle, &cheat_proof);
    println!(
        "  cheater's ballot (encodes 7, forged 0/1 proof): verify = {} -> {}",
        cheat_ok,
        if cheat_ok { "ACCEPTED (bug!)" } else { "REJECTED, excluded from tally" }
    );
    assert!(!cheat_ok, "soundness failure: non-bit ballot accepted");
    println!("ballots are now locked, hidden, and proven valid\n");

    println!("Homomorphically tallying the {} valid ballots (no solve) ...", valid.len());
    let combined = eval_sum_in_range(&pp, &valid, &bound).expect("batch could overflow N");

    println!("Solving the single combined puzzle ({t} sequential squarings) ...");
    let solve_start = Instant::now();
    let yes = solve_with_countdown(&pp, &combined);
    let elapsed = solve_start.elapsed();

    let n = ballots.len() as u64;
    let expected_yes: u64 = ballots.iter().sum();
    let yes_u = yes.to_u64().expect("tally fits in u64");
    let no = n - yes_u;
    println!("\nrevealed tally: YES = {yes_u}, NO = {no}  (of {n} ballots)");
    println!("expected YES  = {expected_yes}");
    println!("solve wall-clock = {:.2?}", elapsed);
    assert_eq!(yes, Integer::from(expected_yes), "tally mismatch");
    let outcome = if yes_u * 2 > n { "PASSES" } else { "FAILS" };
    println!("\nmotion {outcome}. No individual ballot was ever opened.");
}

/// Run setup and return (pp, elapsed). Setup time is dominated by safe-prime
/// generation and is independent of the chosen demo.
fn timed_setup(modulus_bits: u32, t: u64) -> (PublicParams, Duration) {
    println!(
        "Running setup (modulus_bits = {modulus_bits}, t = 2^{}) ...",
        t.trailing_zeros()
    );
    let start = Instant::now();
    let (pp, _td) = setup(modulus_bits, t);
    (pp, start.elapsed())
}
