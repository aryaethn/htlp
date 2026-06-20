//! Linearly homomorphic time-lock puzzle (LHTLP).
//!
//! Faithful to Malavolta and Thyagarajan, "Homomorphic Time-Lock Puzzles and
//! Applications", CRYPTO 2019, Section 4.1 (Paillier-style additive scheme).
//! See MATH.md for the construction.
//!
//! RESEARCH PROOF-OF-CONCEPT. NOT SECURE FOR PRODUCTION.
//! The modulus is generated locally, so the generator knows the trapdoor and
//! can open any puzzle instantly. The opening time is hardware-relative and is
//! not a real-time guarantee. Randomness is drawn from the OS CSPRNG (see
//! `OsRandGen`), not GMP's non-cryptographic default generator.

use std::fmt;

use rug::integer::{IsPrime, Order};
use rug::rand::{RandGen, RandState};
use rug::{Assign, Integer};

/// Transparent-setup class-group time-lock (stretch b): removes the RSA trapdoor.
pub mod classgroup;

/// Public parameters for the puzzle scheme.
#[derive(Clone, Debug)]
pub struct PublicParams {
    /// Number of sequential squarings.
    pub t: u64,
    /// RSA modulus N = p * q.
    pub n: Integer,
    /// N^2, precomputed.
    pub n2: Integer,
    /// Base g in Z_N^*.
    pub g: Integer,
    /// h = g^(2^t) mod N, precomputed by the generator using the trapdoor.
    pub h: Integer,
}

/// The trapdoor. Holding this lets you open any puzzle instantly.
/// DEMO ONLY: in a real deployment nobody may know this.
#[derive(Clone, Debug)]
pub struct Trapdoor {
    /// phi(N) = (p-1)(q-1).
    pub phi: Integer,
}

/// A puzzle locking a value in Z_N.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Puzzle {
    /// u = g^r mod N.
    pub u: Integer,
    /// v = h^(r*N) * (1+N)^s mod N^2.
    pub v: Integer,
}

/// An OS-CSPRNG-backed source of 32-bit words for rug's `RandState`. Every word
/// comes from `getrandom` (the operating system CSPRNG), buffered so we do one
/// syscall per 64 words instead of one per word. This deliberately replaces
/// GMP's default `RandState::new()` generator, which is a Mersenne Twister and
/// is NOT cryptographically secure: its full internal state is recoverable from
/// a run of consecutive outputs, after which all past and future outputs are
/// predictable. Driving secret material (the primes, the puzzle randomness `r`,
/// the proof mask `k`, and the published simulated-branch values `c_j`/`z_j`)
/// from a non-CSPRNG is unacceptable for a security claim, so we use the OS RNG.
struct OsRandGen {
    buf: [u8; 256],
    pos: usize,
}

impl OsRandGen {
    fn new() -> OsRandGen {
        // pos == buf.len() forces a refill on the first draw.
        OsRandGen { buf: [0u8; 256], pos: 256 }
    }
}

impl RandGen for OsRandGen {
    fn gen(&mut self) -> u32 {
        if self.pos + 4 > self.buf.len() {
            getrandom::getrandom(&mut self.buf).expect("getrandom failed");
            self.pos = 0;
        }
        let word = u32::from_le_bytes(self.buf[self.pos..self.pos + 4].try_into().unwrap());
        self.pos += 4;
        word
    }
}

/// Build a fresh RNG backed by the OS CSPRNG (see `OsRandGen`). The returned
/// state owns its generator, so it is `'static` and safe to hand to the bignum
/// samplers without seeding from a weaker PRNG.
fn fresh_rng() -> RandState<'static> {
    RandState::new_custom_boxed(Box::new(OsRandGen::new()))
}

/// Generate a safe prime p (p = 2p' + 1 with p' also prime) of the given bit size.
fn gen_safe_prime(bits: u32, rng: &mut RandState) -> Integer {
    loop {
        // candidate p' of (bits - 1) bits, forced odd and top bit set
        let mut p_prime = Integer::from(Integer::random_bits(bits - 1, rng));
        p_prime.set_bit(bits - 2, true);
        p_prime.set_bit(0, true);
        if p_prime.is_probably_prime(40) == IsPrime::No {
            continue;
        }
        let p = Integer::from(&p_prime * 2u32) + 1u32;
        if p.is_probably_prime(40) != IsPrime::No {
            return p;
        }
    }
}

/// PSetup: produce public parameters and (for the demo) the trapdoor.
///
/// `modulus_bits` is the size of N; each prime is half that. `t` is the number
/// of sequential squarings.
pub fn setup(modulus_bits: u32, t: u64) -> (PublicParams, Trapdoor) {
    let mut rng = fresh_rng();
    let prime_bits = modulus_bits / 2;

    let p = gen_safe_prime(prime_bits, &mut rng);
    let mut q = gen_safe_prime(prime_bits, &mut rng);
    while q == p {
        q = gen_safe_prime(prime_bits, &mut rng);
    }

    let n = Integer::from(&p * &q);
    let n2 = Integer::from(n.square_ref());
    let phi = Integer::from(&p - 1) * Integer::from(&q - 1);

    // Sample a base g in Z_N^*. Square a uniform unit so g is a quadratic
    // residue: this keeps <g> inside QR_N (away from the Jacobi-symbol coset and
    // the order-2 element -1), matching the MT19 construction and removing a
    // one-bit Jacobi leak on u = g^r. Squaring a unit yields a unit.
    let g = {
        let x = sample_unit(&n, &mut rng);
        Integer::from(x.square_ref()) % &n
    };

    // h = g^(2^t) mod N, computed fast with the trapdoor: e = 2^t mod phi.
    // e is derived from the secret phi, so use the side-channel-resistant modexp.
    let e = Integer::from(2).pow_mod(&Integer::from(t), &phi).unwrap();
    let h = g.clone().secure_pow_mod(&e, &n);

    (PublicParams { t, n, n2, g, h }, Trapdoor { phi })
}

/// Sample a uniform element of Z_n^* (coprime to n).
fn sample_unit(n: &Integer, rng: &mut RandState) -> Integer {
    loop {
        let mut x = Integer::new();
        x.assign(n.random_below_ref(rng));
        if x > 1 && Integer::from(x.gcd_ref(n)) == 1 {
            return x;
        }
    }
}

/// Sample puzzle randomness r uniform in [1, N^2).
fn sample_randomness(pp: &PublicParams, rng: &mut RandState) -> Integer {
    let mut r = Integer::new();
    r.assign(pp.n2.random_below_ref(rng));
    if r == 0 {
        r += 1;
    }
    r
}

/// PGen with explicit randomness. Deterministic given r. Exposed so a prover can
/// keep r and prove properties of the puzzle (see `prove_bit`); also handy for
/// reproducible test vectors.
pub fn gen_with_randomness(pp: &PublicParams, s: &Integer, r: &Integer) -> Puzzle {
    // (1+N)^s mod N^2 = (1 + s*N) mod N^2
    let enc = (Integer::from(s * &pp.n) + 1u32) % &pp.n2;

    // secure_pow_mod requires a positive exponent. r = 0 is a degenerate (and
    // insecure) choice but must not panic: then u = g^0 = 1 and v = (1 + sN).
    if *r == 0 {
        return Puzzle { u: Integer::from(1), v: enc };
    }

    // r is the secret blinding randomness; use side-channel-resistant modexps.
    let u = pp.g.clone().secure_pow_mod(r, &pp.n);
    let rn = Integer::from(r * &pp.n);
    let hr = pp.h.clone().secure_pow_mod(&rn, &pp.n2);
    let v = (hr * enc) % &pp.n2;

    Puzzle { u, v }
}

/// PGen: lock a message s in Z_N into a puzzle, sampling fresh randomness.
pub fn gen(pp: &PublicParams, s: &Integer) -> Puzzle {
    let mut rng = fresh_rng();
    let r = sample_randomness(pp, &mut rng);
    gen_with_randomness(pp, s, &r)
}

/// PSolve: open a puzzle by doing t sequential squarings. This is the slow path.
///
/// Precondition: `z` is a well-formed puzzle, i.e. `z.u` is a unit mod N. Every
/// puzzle produced by this crate (including homomorphic aggregates of them, since
/// a product of units is a unit) satisfies this. The only way to violate it is to
/// supply a `z.u` sharing a factor with N, which requires knowing the
/// factorization; in that degenerate case `extract` panics rather than returning
/// a wrong answer. Untrusted inputs should be gated through the validity proofs
/// (`verify_bit` / `verify_range*`), whose verifiers are panic-safe, before solve.
pub fn solve(pp: &PublicParams, z: &Puzzle) -> Integer {
    solve_with_progress(pp, z, |_done, _total| {})
}

/// PSolve with a progress callback, invoked about 100 times during the squaring
/// loop with (squarings_done, total). The loop body is identical to the one
/// `solve` uses (in fact `solve` calls this with a no-op callback), so there is a
/// single canonical sequential path and the progress UI cannot drift from the
/// real work. The callback adds only a cheap u64 compare per squaring; the
/// dominant cost remains the modular square. Used by the CLI countdown.
pub fn solve_with_progress<F: FnMut(u64, u64)>(
    pp: &PublicParams,
    z: &Puzzle,
    mut progress: F,
) -> Integer {
    // w = u^(2^t) mod N, by squaring t times in sequence.
    let report_every = (pp.t / 100).max(1);
    let mut next_report = report_every;
    let mut w = z.u.clone();
    for i in 0..pp.t {
        w.square_mut();
        w %= &pp.n;
        if i + 1 == next_report {
            progress(i + 1, pp.t);
            next_report += report_every;
        }
    }
    if pp.t > 0 {
        progress(pp.t, pp.t); // guarantee a final 100% report
    }
    extract(pp, z, &w)
}

/// Trapdoor fast solve: skip the t squarings using phi(N). DEMO ORACLE ONLY.
pub fn solve_with_trapdoor(pp: &PublicParams, td: &Trapdoor, z: &Puzzle) -> Integer {
    // e is derived from the secret trapdoor; use the side-channel-resistant modexp.
    let e = Integer::from(2).pow_mod(&Integer::from(pp.t), &td.phi).unwrap();
    let w = z.u.clone().secure_pow_mod(&e, &pp.n);
    extract(pp, z, &w)
}

/// Given w = u^(2^t) mod N, recover s.
fn extract(pp: &PublicParams, z: &Puzzle, w: &Integer) -> Integer {
    // denom = w^N mod N^2 == h^(r*N) mod N^2
    let denom = w.clone().pow_mod(&pp.n, &pp.n2).unwrap();
    let denom_inv = denom.invert(&pp.n2).expect("w^N not invertible mod N^2");
    let t = (Integer::from(&z.v * &denom_inv)) % &pp.n2; // == (1+N)^s mod N^2
    // L(t) = (t - 1) / N, then mod N
    let l = Integer::from(&t - 1) / &pp.n;
    l % &pp.n
}

/// PEval: homomorphically combine puzzles. The result opens to the sum of the
/// locked messages mod N. Caller must ensure the true sum stays below N to read
/// it as an integer (see the overflow-safe API below: `gen_in_range` / `eval_sum_in_range`).
pub fn eval_sum(pp: &PublicParams, puzzles: &[Puzzle]) -> Puzzle {
    assert!(!puzzles.is_empty(), "need at least one puzzle");
    let mut u = Integer::from(1);
    let mut v = Integer::from(1);
    for z in puzzles {
        u = (u * &z.u) % &pp.n;
        v = (v * &z.v) % &pp.n2;
    }
    Puzzle { u, v }
}

// ---------------------------------------------------------------------------
// Overflow-safe API (Q10)
// ---------------------------------------------------------------------------
//
// The homomorphism is mod N: solving PEval(puzzles) yields (sum of messages)
// mod N. The recovered value reads as the true integer sum ONLY if that sum
// stays below N. Crucially, overflow CANNOT be detected after the fact from the
// combined puzzle: it is just a valid puzzle for the wrapped value, and a wrong
// answer is indistinguishable from a right one. So overflow must be prevented by
// construction. With a per-input bound B (messages in [0, B)) and n inputs, the
// worst-case sum is n*(B-1) < n*B, so requiring n*B <= N guarantees no wrap.
// We enforce B at lock time (`gen_in_range`) and n*B <= N at combine time
// (`eval_sum_in_range`).

/// Errors from the overflow-safe API.
#[derive(Clone, Debug, PartialEq, Eq)]
pub enum HtlpError {
    /// A message was not in the declared range [0, bound).
    MessageOutOfRange { bound: Integer },
    /// PEval was called on an empty batch.
    EmptyBatch,
    /// The batch could overflow the solution space: n_inputs * bound > N.
    CapacityExceeded {
        n_inputs: usize,
        bound: Integer,
        max_inputs: Integer,
    },
}

impl fmt::Display for HtlpError {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        match self {
            HtlpError::MessageOutOfRange { bound } => {
                write!(f, "message out of range: must be in [0, {bound})")
            }
            HtlpError::EmptyBatch => write!(f, "cannot aggregate an empty batch"),
            HtlpError::CapacityExceeded {
                n_inputs,
                bound,
                max_inputs,
            } => write!(
                f,
                "capacity exceeded: {n_inputs} inputs with bound {bound} can overflow N; \
                 at this bound at most {max_inputs} inputs are safe"
            ),
        }
    }
}

impl std::error::Error for HtlpError {}

/// The most inputs that can be safely summed at a given per-input bound, i.e.
/// the largest n with n * bound <= N. Returns floor(N / bound).
pub fn max_aggregable_inputs(pp: &PublicParams, bound: &Integer) -> Integer {
    Integer::from(&pp.n / bound)
}

/// PGen with a declared per-input bound: locks s only if s is in [0, bound).
/// This is the lock-time half of the overflow guard (Q10).
pub fn gen_in_range(pp: &PublicParams, s: &Integer, bound: &Integer) -> Result<Puzzle, HtlpError> {
    if *s < 0 || s >= bound {
        return Err(HtlpError::MessageOutOfRange {
            bound: bound.clone(),
        });
    }
    Ok(gen(pp, s))
}

/// PEval with an overflow check: combines the batch only if n_inputs * bound <= N,
/// so the aggregate cannot wrap the solution space. This is the combine-time half
/// of the overflow guard (Q10). Messages must have been locked with the SAME bound
/// (use `gen_in_range`); the bound is a caller-declared invariant, not recoverable
/// from the puzzles.
pub fn eval_sum_in_range(
    pp: &PublicParams,
    puzzles: &[Puzzle],
    bound: &Integer,
) -> Result<Puzzle, HtlpError> {
    if puzzles.is_empty() {
        return Err(HtlpError::EmptyBatch);
    }
    let max_inputs = max_aggregable_inputs(pp, bound);
    if puzzles.len() > max_inputs {
        return Err(HtlpError::CapacityExceeded {
            n_inputs: puzzles.len(),
            bound: bound.clone(),
            max_inputs,
        });
    }
    Ok(eval_sum(pp, puzzles))
}

// ---------------------------------------------------------------------------
// Ballot-validity proof: a NIZK that a puzzle locks a bit s in {0, 1} (stretch a)
// ---------------------------------------------------------------------------
//
// Without this, a malicious locker can encode s = 7 and silently corrupt the
// tally. The proof shows knowledge of (r, s) with s in {0,1} such that
//   u = g^r mod N   and   v = H^r * (1+N)^s mod N^2,   where H = h^N mod N^2,
// without revealing r or s. Note the SAME r must appear in both equations:
// if r differed between u and v the puzzle would not decode to a clean bit, so
// the proof binds them together (a cross-group equality-of-exponent, Chaum-
// Pedersen style) and ORs the two cases s=0 / s=1 (Cramer-Damgaard-Schoenmakers).
//
// Setting (load-bearing for the security claims, stated honestly):
// - The group has UNKNOWN order (nobody but the trapdoor holder knows phi(N)),
//   so responses are computed over the integers and the witness is hidden by
//   masking: the commitment exponent is sampled ~2^128 times larger than any
//   challenge*witness product, giving 2^-128 statistical HVZK.
// - Soundness of the OR (that s really is a bit) holds in the random-oracle
//   model via Fiat-Shamir. Knowledge-soundness (extracting r) in an unknown-
//   order group rests on a strong-RSA-style assumption; we do not claim a clean
//   integer extractor. This is an honest sigma protocol, not a SNARK.
// - Fiat-Shamir binds the FULL statement and ALL commitments (Q12): the SHA-256
//   transcript covers a domain tag, N, g, h, H, u, v, and all four commitments,
//   each length-prefixed to avoid concatenation ambiguity.

/// Statistical-hiding slack added on top of the witness size, in bits.
const PROOF_STAT_BITS: u32 = 128;
/// Fiat-Shamir challenge size (SHA-256 output), in bits.
const PROOF_CHALLENGE_BITS: u32 = 256;

/// A non-interactive proof that a puzzle locks a bit s in {0, 1}.
/// Index 0 is the s=0 branch, index 1 the s=1 branch (CDS OR-proof).
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct BitProof {
    /// Commitments in base g (mod N), per branch.
    a1: [Integer; 2],
    /// Commitments in base H = h^N (mod N^2), per branch.
    a2: [Integer; 2],
    /// Per-branch challenges; the two must XOR to the Fiat-Shamir challenge.
    c: [Integer; 2],
    /// Per-branch responses (integers, masked).
    z: [Integer; 2],
}

/// H = h^N mod N^2, the base that carries the time-lock mask in v.
fn h_cap(pp: &PublicParams) -> Integer {
    pp.h.clone().pow_mod(&pp.n, &pp.n2).unwrap()
}

/// The two branch targets: v_0 = v, v_1 = v * (1+N)^{-1} mod N^2. An honest
/// puzzle for bit s has v_s == H^r, i.e. branch s is the real one.
/// (1+N)^{-1} = (1 - N) mod N^2 = N^2 - N + 1, since (1+N)(1-N) = 1 - N^2.
fn branch_targets(pp: &PublicParams, z: &Puzzle) -> [Integer; 2] {
    let inv_1pn = (Integer::from(&pp.n2 - &pp.n) + 1u32) % &pp.n2;
    let v0 = z.v.clone() % &pp.n2;
    let v1 = Integer::from(&z.v * &inv_1pn) % &pp.n2;
    [v0, v1]
}

/// Fiat-Shamir challenge over the full statement and all commitments (Q12).
fn fs_challenge(pp: &PublicParams, hh: &Integer, z: &Puzzle, a1: &[Integer; 2], a2: &[Integer; 2]) -> Integer {
    use sha2::{Digest, Sha256};
    let mut hasher = Sha256::new();
    hasher.update(b"HTLP-bit-proof-v1");
    let fields = [&pp.n, &pp.g, &pp.h, hh, &z.u, &z.v, &a1[0], &a2[0], &a1[1], &a2[1]];
    for x in fields {
        let bytes = x.to_digits::<u8>(Order::MsfBe);
        hasher.update((bytes.len() as u32).to_be_bytes());
        hasher.update(&bytes);
    }
    let digest = hasher.finalize();
    Integer::from_digits(&digest, Order::MsfBe)
}

/// Prove that puzzle z locks bit `s_bit` in {0,1}, given the witness randomness r
/// (the r used to build z). Honest-prover only; `s_bit` must be the true bit.
pub fn prove_bit(pp: &PublicParams, z: &Puzzle, r: &Integer, s_bit: u8) -> BitProof {
    assert!(s_bit == 0 || s_bit == 1, "s_bit must be a bit");
    let mut rng = fresh_rng();
    let hh = h_cap(pp);
    let vt = branch_targets(pp, z);

    // Mask size: larger than challenge (256) * witness (r < N^2, ~2*|N| bits)
    // by PROOF_STAT_BITS, for statistical hiding of r.
    let z_bits = 2 * pp.n.significant_bits() + PROOF_CHALLENGE_BITS + PROOF_STAT_BITS;

    let b = s_bit as usize; // real branch
    let j = 1 - b; // simulated branch

    // Simulate the false branch j: pick c_j, z_j, then back out the commitments.
    let c_j = Integer::from(Integer::random_bits(PROOF_CHALLENGE_BITS, &mut rng));
    let z_j = Integer::from(Integer::random_bits(z_bits, &mut rng));
    let u_inv = z.u.clone().invert(&pp.n).expect("u must be a unit mod N");
    let vj_inv = vt[j].clone().invert(&pp.n2).expect("v_j must be a unit mod N^2");
    let a1_j = (pp.g.clone().pow_mod(&z_j, &pp.n).unwrap() * u_inv.pow_mod(&c_j, &pp.n).unwrap()) % &pp.n;
    let a2_j = (hh.clone().pow_mod(&z_j, &pp.n2).unwrap() * vj_inv.pow_mod(&c_j, &pp.n2).unwrap()) % &pp.n2;

    // Real branch b: honest commitment with shared exponent k. k MUST be uniform
    // in [0, 2^z_bits): the zero-knowledge of the OR-proof relies on the real
    // response z_b = k + c_b*r being statistically close to the simulated z_j
    // (also uniform in that range). Do NOT force any bit of k (forcing the top
    // bit would push z_b into the top half and reveal which branch is real, i.e.
    // leak the ballot). The k == 0 guard only avoids a secure_pow_mod panic and
    // has negligible (2^-z_bits) measure, so it does not affect the distribution.
    let mut k = Integer::from(Integer::random_bits(z_bits, &mut rng));
    if k == 0 {
        k += 1;
    }
    let a1_b = pp.g.clone().secure_pow_mod(&k, &pp.n);
    let a2_b = hh.clone().secure_pow_mod(&k, &pp.n2);

    // Order commitments as [branch 0, branch 1].
    let mut a1 = [Integer::new(), Integer::new()];
    let mut a2 = [Integer::new(), Integer::new()];
    a1[j] = a1_j;
    a2[j] = a2_j;
    a1[b] = a1_b;
    a2[b] = a2_b;

    // Fiat-Shamir, then split: c_b = c XOR c_j, z_b = k + c_b * r (over integers).
    let c = fs_challenge(pp, &hh, z, &a1, &a2);
    let c_b = Integer::from(&c ^ &c_j);
    let z_b = k + Integer::from(&c_b * r);

    let mut c_arr = [Integer::new(), Integer::new()];
    let mut z_arr = [Integer::new(), Integer::new()];
    c_arr[j] = c_j;
    z_arr[j] = z_j;
    c_arr[b] = c_b;
    z_arr[b] = z_b;

    BitProof { a1, a2, c: c_arr, z: z_arr }
}

/// Verify a ballot-validity proof: returns true iff z provably locks a bit.
pub fn verify_bit(pp: &PublicParams, z: &Puzzle, proof: &BitProof) -> bool {
    let hh = h_cap(pp);
    let vt = branch_targets(pp, z);

    // The two branch challenges must XOR to the Fiat-Shamir challenge.
    let c = fs_challenge(pp, &hh, z, &proof.a1, &proof.a2);
    if Integer::from(&proof.c[0] ^ &proof.c[1]) != c {
        return false;
    }

    // Honest responses satisfy 0 <= z < 2^z_bits (+1 from the masking carry); cap
    // them so the accepted proof space is canonical (rejects malleated/oversized
    // proofs and bounds verification cost).
    let z_max_bits = 2 * pp.n.significant_bits() + PROOF_CHALLENGE_BITS + PROOF_STAT_BITS + 2;
    for j in 0..2 {
        let cj = &proof.c[j];
        let zj = &proof.z[j];
        // Reject out-of-range challenges/responses (defensive against malformed proofs).
        if *cj < 0
            || cj.significant_bits() > PROOF_CHALLENGE_BITS
            || *zj < 0
            || zj.significant_bits() > z_max_bits
        {
            return false;
        }
        // Reject non-canonical commitments: honest ones are reduced into [0, N)
        // and [0, N^2). This matters once proofs are deserialized from untrusted
        // bytes (negative or oversized forms would otherwise reach the modular
        // arithmetic below); it is cheap and never rejects an honest proof.
        if proof.a1[j] < 0
            || proof.a1[j] >= pp.n
            || proof.a2[j] < 0
            || proof.a2[j] >= pp.n2
        {
            return false;
        }
        // g^{z_j} == a1_j * u^{c_j} mod N
        let lhs1 = pp.g.clone().pow_mod(zj, &pp.n).unwrap();
        let rhs1 = Integer::from(&proof.a1[j] * &z.u.clone().pow_mod(cj, &pp.n).unwrap()) % &pp.n;
        if lhs1 != rhs1 {
            return false;
        }
        // H^{z_j} == a2_j * v_j^{c_j} mod N^2
        let lhs2 = hh.clone().pow_mod(zj, &pp.n2).unwrap();
        let rhs2 = Integer::from(&proof.a2[j] * &vt[j].clone().pow_mod(cj, &pp.n2).unwrap()) % &pp.n2;
        if lhs2 != rhs2 {
            return false;
        }
    }
    true
}

/// Lock a 0/1 ballot and produce its validity proof in one step. The randomness
/// is sampled internally and not returned, so the proof is the only thing that
/// attests to validity.
pub fn gen_ballot(pp: &PublicParams, s_bit: u8) -> (Puzzle, BitProof) {
    assert!(s_bit == 0 || s_bit == 1, "ballot must be 0 or 1");
    let mut rng = fresh_rng();
    let r = sample_randomness(pp, &mut rng);
    let z = gen_with_randomness(pp, &Integer::from(s_bit), &r);
    let proof = prove_bit(pp, &z, &r, s_bit);
    (z, proof)
}

// ---------------------------------------------------------------------------
// Range proof for auction bids: prove s in [0, 2^L) by bit-decomposition
// ---------------------------------------------------------------------------
//
// Generalizes the 0/1 ballot proof to a bounded bid. The bid puzzle is built as
// the homomorphic combination of L bit-puzzles, Z = prod_i Z_i^(2^i), so that
// solving Z yields s = sum_i b_i 2^i. The proof is the L per-bit validity proofs
// plus the public recombination: the verifier checks each Z_i locks a bit and
// that Z equals prod_i Z_i^(2^i), which together force s in [0, 2^L). The bits
// stay hidden (each Z_i is itself a hiding puzzle with a zero-knowledge proof),
// so the bid is not revealed before the solve.

/// A proof that a puzzle locks a value in [0, 2^L): one bit-puzzle and one 0/1
/// proof per bit. The puzzle itself is prod_i bit_puzzles[i]^(2^i).
#[derive(Clone, Debug)]
pub struct RangeProof {
    bit_puzzles: Vec<Puzzle>,
    bit_proofs: Vec<BitProof>,
}

impl RangeProof {
    /// Number of bits L (so the proven range is [0, 2^L)).
    pub fn bits(&self) -> usize {
        self.bit_puzzles.len()
    }
}

/// Combine bit-puzzles into the value puzzle: prod_i Z_i^(2^i).
fn combine_bit_puzzles(pp: &PublicParams, bit_puzzles: &[Puzzle]) -> Puzzle {
    let mut u = Integer::from(1);
    let mut v = Integer::from(1);
    for (i, z) in bit_puzzles.iter().enumerate() {
        let e = Integer::from(1) << (i as u32); // 2^i
        u = (u * z.u.clone().pow_mod(&e, &pp.n).unwrap()) % &pp.n;
        v = (v * z.v.clone().pow_mod(&e, &pp.n2).unwrap()) % &pp.n2;
    }
    Puzzle { u, v }
}

/// Build the bit-decomposition of s in [0, 2^l_bits): the bit-puzzles, their 0/1
/// proofs, and the total randomness r = sum_i r_i 2^i (so the combined puzzle is
/// gen_with_randomness(s, r)). Returns (RangeProof, combined puzzle, r).
fn build_bit_range(
    pp: &PublicParams,
    s: &Integer,
    l_bits: u32,
    rng: &mut RandState,
) -> (RangeProof, Puzzle, Integer) {
    let mut bit_puzzles = Vec::with_capacity(l_bits as usize);
    let mut bit_proofs = Vec::with_capacity(l_bits as usize);
    let mut r_total = Integer::from(0);
    for i in 0..l_bits {
        let b_i = s.get_bit(i) as u8;
        let r_i = sample_randomness(pp, rng);
        let z_i = gen_with_randomness(pp, &Integer::from(b_i), &r_i);
        let proof_i = prove_bit(pp, &z_i, &r_i, b_i);
        r_total += Integer::from(&r_i << i); // r_i * 2^i
        bit_puzzles.push(z_i);
        bit_proofs.push(proof_i);
    }
    let z = combine_bit_puzzles(pp, &bit_puzzles);
    (RangeProof { bit_puzzles, bit_proofs }, z, r_total)
}

/// Lock a value s in [0, 2^l_bits) and produce a range proof. The bid puzzle is
/// the bit-combination, so its randomness is determined by the per-bit randomness.
/// Panics if s does not fit in l_bits bits.
pub fn gen_in_range_proved(pp: &PublicParams, s: &Integer, l_bits: u32) -> (Puzzle, RangeProof) {
    assert!(*s >= 0 && s.significant_bits() <= l_bits, "s out of [0, 2^l_bits)");
    let mut rng = fresh_rng();
    let (proof, z, _r) = build_bit_range(pp, s, l_bits, &mut rng);
    (z, proof)
}

/// Verify that puzzle z locks a value in [0, 2^l_bits): every bit-puzzle locks a
/// bit, and z is exactly their 2^i-weighted homomorphic combination.
pub fn verify_range(pp: &PublicParams, z: &Puzzle, proof: &RangeProof, l_bits: u32) -> bool {
    if proof.bit_puzzles.len() != l_bits as usize || proof.bit_proofs.len() != l_bits as usize {
        return false;
    }
    for (z_i, proof_i) in proof.bit_puzzles.iter().zip(proof.bit_proofs.iter()) {
        if !verify_bit(pp, z_i, proof_i) {
            return false;
        }
    }
    *z == combine_bit_puzzles(pp, &proof.bit_puzzles)
}

// ---------------------------------------------------------------------------
// Tight range proof for an arbitrary bound: s in [0, B) (Boudot two-sided)
// ---------------------------------------------------------------------------
//
// A power-of-two range proves s in [0, 2^L). For a tight [0, B) with arbitrary B,
// prove BOTH s in [0, 2^L) AND (B-1-s) in [0, 2^L), where 2^L >= B. The first
// gives s >= 0 (and s < 2^L); the second gives B-1-s >= 0, i.e. s <= B-1. Together
// s in [0, B). The two range proofs are tied to the same s by a Chaum-Pedersen
// proof that the product of their puzzles encodes the PUBLIC constant B-1: if
// Z encodes s and Z_comp encodes c, then Z*Z_comp encodes s+c, and proving it
// equals B-1 forces c = B-1-s (so a cheater cannot pair an in-range s with an
// unrelated in-range c). A malicious s >= B makes B-1-s negative, hence ~N when
// reduced mod N, which cannot be an L-bit number, so no valid proof exists.

/// L such that 2^L >= B (the bit length needed to cover [0, B)).
fn ceil_log2(b: &Integer) -> u32 {
    if *b <= 1 {
        return 0;
    }
    let n = Integer::from(b - 1u32);
    n.significant_bits()
}

/// A Chaum-Pedersen proof of knowledge of R with A = g^R mod N and Bb = H^R mod
/// N^2 (H = h^N): i.e. that (A, Bb) is a well-formed encryption of 0.
#[derive(Clone, Debug)]
pub struct EqDlogProof {
    a1: Integer,
    a2: Integer,
    z: Integer,
}

fn fs_eqdlog(pp: &PublicParams, hh: &Integer, cap_a: &Integer, cap_b: &Integer, a1: &Integer, a2: &Integer) -> Integer {
    use sha2::{Digest, Sha256};
    let mut hasher = Sha256::new();
    hasher.update(b"HTLP-eqdlog-v1");
    for x in [&pp.n, &pp.g, &pp.h, hh, cap_a, cap_b, a1, a2] {
        let bytes = x.to_digits::<u8>(Order::MsfBe);
        hasher.update((bytes.len() as u32).to_be_bytes());
        hasher.update(&bytes);
    }
    Integer::from_digits(&hasher.finalize(), Order::MsfBe)
}

/// Prove knowledge of R with A = g^R mod N, Bb = H^R mod N^2. `r_bits` bounds R.
fn prove_eqdlog(pp: &PublicParams, cap_a: &Integer, cap_b: &Integer, r: &Integer, r_bits: u32) -> EqDlogProof {
    let hh = h_cap(pp);
    let mut rng = fresh_rng();
    let z_bits = r_bits + PROOF_CHALLENGE_BITS + PROOF_STAT_BITS + 2;
    let mut k = Integer::from(Integer::random_bits(z_bits, &mut rng));
    if k == 0 {
        k += 1;
    }
    let a1 = pp.g.clone().secure_pow_mod(&k, &pp.n);
    let a2 = hh.clone().secure_pow_mod(&k, &pp.n2);
    let c = fs_eqdlog(pp, &hh, cap_a, cap_b, &a1, &a2);
    let z = k + Integer::from(&c * r);
    EqDlogProof { a1, a2, z }
}

fn verify_eqdlog(pp: &PublicParams, cap_a: &Integer, cap_b: &Integer, proof: &EqDlogProof) -> bool {
    if proof.z < 0 {
        return false;
    }
    let hh = h_cap(pp);
    let c = fs_eqdlog(pp, &hh, cap_a, cap_b, &proof.a1, &proof.a2);
    // g^z == a1 * A^c mod N
    let lhs1 = pp.g.clone().pow_mod(&proof.z, &pp.n).unwrap();
    let rhs1 = Integer::from(&proof.a1 * &cap_a.clone().pow_mod(&c, &pp.n).unwrap()) % &pp.n;
    if lhs1 != rhs1 {
        return false;
    }
    // H^z == a2 * Bb^c mod N^2
    let lhs2 = hh.clone().pow_mod(&proof.z, &pp.n2).unwrap();
    let rhs2 = Integer::from(&proof.a2 * &cap_b.clone().pow_mod(&c, &pp.n2).unwrap()) % &pp.n2;
    lhs2 == rhs2
}

/// A tight range proof that a puzzle locks a value in [0, B): a range proof for
/// s, a range proof for the complement B-1-s, and a proof tying them to B-1.
#[derive(Clone, Debug)]
pub struct RangeProofTight {
    proof_s: RangeProof,    // value puzzle z = combine(proof_s); s in [0, 2^L)
    proof_comp: RangeProof, // complement Z_comp = combine(proof_comp); (B-1-s) in [0, 2^L)
    sum_proof: EqDlogProof, // z * Z_comp encodes B-1
}

/// Lock a value s in [0, B) for an arbitrary bound B and produce a tight range
/// proof. Panics if s is not in [0, B).
pub fn gen_in_range_tight(pp: &PublicParams, s: &Integer, b: &Integer) -> (Puzzle, RangeProofTight) {
    assert!(*s >= 0 && s < b, "s out of [0, B)");
    let l_bits = ceil_log2(b);
    let mut rng = fresh_rng();
    let (proof_s, z, r) = build_bit_range(pp, s, l_bits, &mut rng);
    let bm1 = Integer::from(b - 1u32); // B - 1
    let comp = Integer::from(&bm1 - s); // B-1-s in [0, B-1]
    let (proof_comp, z_comp, r_comp) = build_bit_range(pp, &comp, l_bits, &mut rng);

    // z * z_comp = (g^(r+r_comp), H^(r+r_comp) (1+N)^(B-1)). After dividing out
    // (1+N)^(B-1), it is (g^R, H^R), R = r + r_comp; prove knowledge of R.
    let cap_r = Integer::from(&r + &r_comp);
    let cap_a = Integer::from(&z.u * &z_comp.u) % &pp.n;
    let enc_bm1 = (Integer::from(&bm1 * &pp.n) + 1u32) % &pp.n2; // (1+N)^(B-1)
    let enc_inv = enc_bm1.invert(&pp.n2).unwrap();
    let cap_b = (Integer::from(&z.v * &z_comp.v) % &pp.n2) * &enc_inv % &pp.n2;
    let r_size = 2 * pp.n.significant_bits() + l_bits + 1;
    let sum_proof = prove_eqdlog(pp, &cap_a, &cap_b, &cap_r, r_size);

    (z, RangeProofTight { proof_s, proof_comp, sum_proof })
}

/// Verify that puzzle z locks a value in [0, B).
pub fn verify_range_tight(pp: &PublicParams, z: &Puzzle, proof: &RangeProofTight, b: &Integer) -> bool {
    let l_bits = ceil_log2(b);
    // Capacity guard: the two range sub-proofs put s and (B-1-s) in [0, 2^L), so
    // their sum can reach 2*(2^L - 1). The eqdlog only forces s + (B-1-s) = B-1
    // MOD N, so if that max sum can reach N a cheater can lock an out-of-range
    // value and pass via the mod-N wrap. Require the sum to stay below N. (On the
    // RSA path this needs B ~ N/2 to violate, far beyond any real bound, but the
    // guard makes the bound explicit and mirrors the CL path where q is small.)
    let max_sum = (Integer::from(1) << (l_bits + 1)) - 2u32;
    if max_sum >= pp.n {
        return false;
    }
    // s in [0, 2^L): z is the combination and every bit is 0/1.
    if !verify_range(pp, z, &proof.proof_s, l_bits) {
        return false;
    }
    // complement in [0, 2^L).
    let z_comp = combine_bit_puzzles(pp, &proof.proof_comp.bit_puzzles);
    if !verify_range(pp, &z_comp, &proof.proof_comp, l_bits) {
        return false;
    }
    // z * z_comp, with (1+N)^(B-1) divided out, must be (g^R, H^R).
    let cap_a = Integer::from(&z.u * &z_comp.u) % &pp.n;
    let bm1 = Integer::from(b - 1u32);
    let enc_bm1 = (Integer::from(&bm1 * &pp.n) + 1u32) % &pp.n2;
    let enc_inv = enc_bm1.invert(&pp.n2).unwrap();
    let cap_b = (Integer::from(&z.v * &z_comp.v) % &pp.n2) * &enc_inv % &pp.n2;
    verify_eqdlog(pp, &cap_a, &cap_b, &proof.sum_proof)
}

#[cfg(test)]
mod tests {
    use super::*;

    fn small_params() -> (PublicParams, Trapdoor) {
        // Small modulus and small t for fast tests. NOT secure.
        setup(512, 1 << 12)
    }

    #[test]
    fn round_trip() {
        let (pp, td) = small_params();
        let s = Integer::from(42);
        let z = gen(&pp, &s);
        assert_eq!(solve(&pp, &z), s);
        assert_eq!(solve_with_trapdoor(&pp, &td, &z), s);
    }

    #[test]
    fn trapdoor_agrees_over_many_messages() {
        // The slow path and the trapdoor path must agree on every message; this
        // is the test oracle for the squaring loop and the reason the generator
        // must be honest. Messages chosen across the range, including edges.
        let (pp, td) = small_params();
        let mut rng = fresh_rng();
        for _ in 0..32 {
            let mut s = Integer::new();
            s.assign(pp.n.random_below_ref(&mut rng));
            let z = gen(&pp, &s);
            let slow = solve(&pp, &z);
            let fast = solve_with_trapdoor(&pp, &td, &z);
            assert_eq!(slow, s, "slow solve did not recover the message");
            assert_eq!(fast, s, "trapdoor solve did not recover the message");
        }
        // Edge messages: 0 and N-1.
        for s in [Integer::from(0), Integer::from(&pp.n - 1)] {
            let z = gen(&pp, &s);
            assert_eq!(solve(&pp, &z), s);
            assert_eq!(solve_with_trapdoor(&pp, &td, &z), s);
        }
    }

    #[test]
    fn additive_homomorphism() {
        let (pp, _td) = small_params();
        let values = [3, 7, 11, 100];
        let puzzles: Vec<_> = values
            .iter()
            .map(|x| gen(&pp, &Integer::from(*x)))
            .collect();
        let combined = eval_sum(&pp, &puzzles);
        let got = solve(&pp, &combined);
        let want: i64 = values.iter().sum();
        assert_eq!(got, Integer::from(want));
    }

    #[test]
    fn bit_proof_accepts_valid_ballots() {
        let (pp, _td) = small_params();
        for s in [0u8, 1u8] {
            let (z, proof) = gen_ballot(&pp, s);
            assert!(verify_bit(&pp, &z, &proof), "valid bit {s} rejected");
        }
    }

    #[test]
    fn bit_proof_rejects_non_bit_message() {
        // A puzzle that locks s = 2 (or 7) must not be provable as a bit, even by
        // a prover who knows the randomness and lies about which branch is real.
        let (pp, _td) = small_params();
        let mut rng = fresh_rng();
        for bad_val in [2u32, 7, 1000] {
            let r = sample_randomness(&pp, &mut rng);
            let z = gen_with_randomness(&pp, &Integer::from(bad_val), &r);
            for claimed in [0u8, 1u8] {
                let forged = prove_bit(&pp, &z, &r, claimed);
                assert!(
                    !verify_bit(&pp, &z, &forged),
                    "non-bit value {bad_val} accepted on branch {claimed}"
                );
            }
        }
    }

    #[test]
    fn bit_proof_rejects_tampering() {
        let (pp, _td) = small_params();
        let (z, proof) = gen_ballot(&pp, 1);
        assert!(verify_bit(&pp, &z, &proof));

        // Tamper with a response.
        let mut t1 = proof.clone();
        t1.z[0] += 1;
        assert!(!verify_bit(&pp, &z, &t1), "tampered response accepted");

        // Tamper with a commitment.
        let mut t2 = proof.clone();
        t2.a1[1] += 1;
        assert!(!verify_bit(&pp, &z, &t2), "tampered commitment accepted");

        // Tamper with a challenge (breaks the XOR binding).
        let mut t3 = proof.clone();
        t3.c[0] += 1;
        assert!(!verify_bit(&pp, &z, &t3), "tampered challenge accepted");

        // Re-use a valid proof against a different puzzle (transcript binding).
        let (z2, _p2) = gen_ballot(&pp, 0);
        assert!(!verify_bit(&pp, &z2, &proof), "proof verified against wrong puzzle");
    }

    #[test]
    fn bit_proof_rejects_wrong_randomness() {
        // Honest bit, but the proof is made with the wrong r: must fail (the
        // g-equation ties the response to the actual r in u = g^r).
        let (pp, _td) = small_params();
        let mut rng = fresh_rng();
        let r = sample_randomness(&pp, &mut rng);
        let z = gen_with_randomness(&pp, &Integer::from(1), &r);
        let wrong_r = sample_randomness(&pp, &mut rng);
        let bad = prove_bit(&pp, &z, &wrong_r, 1);
        assert!(!verify_bit(&pp, &z, &bad), "proof with wrong randomness accepted");
    }

    #[test]
    fn range_proof_accepts_valid_and_solves_to_s() {
        // A range proof for s in [0, 2^L) verifies, and the bit-combined puzzle
        // actually solves to s (validates the homomorphic recombination).
        let (pp, _td) = small_params();
        let l = 8u32;
        for s_val in [0u32, 1, 42, 200, 255] {
            let s = Integer::from(s_val);
            let (z, proof) = gen_in_range_proved(&pp, &s, l);
            assert!(verify_range(&pp, &z, &proof, l), "valid range proof rejected (s={s_val})");
            assert_eq!(solve(&pp, &z), s, "combined puzzle solved to the wrong value");
        }
    }

    #[test]
    fn range_proof_rejects_tampering_and_wrong_bounds() {
        let (pp, _td) = small_params();
        let l = 8u32;
        let (z, proof) = gen_in_range_proved(&pp, &Integer::from(170), l);
        assert!(verify_range(&pp, &z, &proof, l));

        // Swap in a non-bit puzzle: its bit proof no longer matches it.
        let mut t = proof.clone();
        t.bit_puzzles[0] = gen(&pp, &Integer::from(2));
        assert!(!verify_range(&pp, &z, &t, l), "tampered bit puzzle accepted");

        // A different puzzle is not the combination of these bit puzzles.
        let z2 = gen(&pp, &Integer::from(171));
        assert!(!verify_range(&pp, &z2, &proof, l), "wrong puzzle accepted");

        // Wrong declared bit length.
        assert!(!verify_range(&pp, &z, &proof, l + 1), "wrong l_bits accepted");
    }

    #[test]
    fn tight_range_accepts_valid_and_solves() {
        // Tight [0, B) for a non-power-of-two B: verifies across the range and at
        // the boundary B-1, and the value puzzle solves to s.
        let (pp, _td) = small_params();
        let b = Integer::from(1000);
        for s_val in [0u32, 1, 500, 999] {
            let s = Integer::from(s_val);
            let (z, proof) = gen_in_range_tight(&pp, &s, &b);
            assert!(verify_range_tight(&pp, &z, &proof, &b), "valid tight range rejected (s={s_val})");
            assert_eq!(solve(&pp, &z), s, "tight-range puzzle solved wrong");
        }
        // A proof for s=500 does not verify against a tighter bound it violates.
        let (z, proof) = gen_in_range_tight(&pp, &Integer::from(500), &b);
        assert!(!verify_range_tight(&pp, &z, &proof, &Integer::from(400)));
    }

    #[test]
    fn tight_range_rejects_out_of_range_value() {
        // The hard case: a value that FITS in L bits but is >= B (in the gap
        // [B, 2^L)). Hand-build the most favorable cheat and confirm rejection.
        let (pp, _td) = small_params();
        let b = Integer::from(600u32); // L = ceil_log2(600) = 10; 900 fits in 10 bits
        let l = ceil_log2(&b);
        let mut rng = fresh_rng();
        let (proof_s, z, r) = build_bit_range(&pp, &Integer::from(900u32), l, &mut rng);
        // Best the cheater can do for the complement: (B-1-900) mod 2^L, in range.
        let two_l = Integer::from(1) << l;
        let bm1 = Integer::from(&b - 1u32);
        let comp = {
            let raw = Integer::from(&bm1 - 900u32);
            ((raw % &two_l) + &two_l) % &two_l
        };
        let (proof_comp, z_comp, r_comp) = build_bit_range(&pp, &comp, l, &mut rng);
        // Forge the sum proof on the actual product (which encodes 900 + comp != B-1).
        let cap_r = Integer::from(&r + &r_comp);
        let cap_a = Integer::from(&z.u * &z_comp.u) % &pp.n;
        let enc_bm1 = (Integer::from(&bm1 * &pp.n) + 1u32) % &pp.n2;
        let enc_inv = enc_bm1.invert(&pp.n2).unwrap();
        let cap_b = (Integer::from(&z.v * &z_comp.v) % &pp.n2) * &enc_inv % &pp.n2;
        let r_size = 2 * pp.n.significant_bits() + l + 1;
        let sum_proof = prove_eqdlog(&pp, &cap_a, &cap_b, &cap_r, r_size);
        let cheat = RangeProofTight { proof_s, proof_comp, sum_proof };
        assert!(
            !verify_range_tight(&pp, &z, &cheat, &b),
            "out-of-range value (900 >= 600) accepted by tight range proof"
        );
    }

    #[test]
    fn bit_proof_is_witness_indistinguishable() {
        // Regression test for the ZK property: the real-branch response z must be
        // statistically close to the simulated one (both ~uniform in [0, 2^z_bits)).
        // If the mask k were forced into the top half, z[real] would always have
        // bit (z_bits-1) set, revealing the branch (hence the ballot). Check that
        // across proofs the real-branch response is NOT always in the top half.
        // Small modulus + many samples: with uniform k the false-failure rate is
        // ~2^-SAMPLES, negligible, while the bug makes every sample top-half.
        const SAMPLES: usize = 48;
        let (pp, _td) = setup(256, 2);
        let z_bits = 2 * pp.n.significant_bits() + 256 + 128;
        for s_bit in [0u8, 1u8] {
            let real = s_bit as usize;
            let mut saw_low_half = false;
            for _ in 0..SAMPLES {
                let (zc, proof) = gen_ballot(&pp, s_bit);
                let _ = zc;
                // real-branch response below 2^(z_bits-1) means bit z_bits-1 is 0
                if proof.z[real].significant_bits() < z_bits {
                    saw_low_half = true;
                    break;
                }
            }
            assert!(
                saw_low_half,
                "real-branch response always in top half: ZK leak (bit {s_bit})"
            );
        }
    }

    #[test]
    fn gen_in_range_rejects_out_of_range() {
        let (pp, _td) = small_params();
        let bound = Integer::from(1000);
        // in range
        assert!(gen_in_range(&pp, &Integer::from(0), &bound).is_ok());
        assert!(gen_in_range(&pp, &Integer::from(999), &bound).is_ok());
        // out of range: s == bound and s > bound and s < 0
        assert_eq!(
            gen_in_range(&pp, &Integer::from(1000), &bound),
            Err(HtlpError::MessageOutOfRange { bound: bound.clone() })
        );
        assert_eq!(
            gen_in_range(&pp, &Integer::from(5000), &bound),
            Err(HtlpError::MessageOutOfRange { bound: bound.clone() })
        );
        assert_eq!(
            gen_in_range(&pp, &Integer::from(-1), &bound),
            Err(HtlpError::MessageOutOfRange { bound })
        );
    }

    #[test]
    fn eval_sum_in_range_rejects_overflow_and_empty() {
        let (pp, _td) = small_params();
        // empty batch
        assert_eq!(
            eval_sum_in_range(&pp, &[], &Integer::from(2)),
            Err(HtlpError::EmptyBatch)
        );
        // bound = N forces capacity 1; two puzzles must be rejected, one accepted.
        let bound = pp.n.clone();
        let max = max_aggregable_inputs(&pp, &bound);
        assert_eq!(max, Integer::from(1));
        let z = gen_in_range(&pp, &Integer::from(1), &bound).unwrap();
        assert!(eval_sum_in_range(&pp, std::slice::from_ref(&z), &bound).is_ok());
        let two = [z.clone(), z];
        assert_eq!(
            eval_sum_in_range(&pp, &two, &bound),
            Err(HtlpError::CapacityExceeded {
                n_inputs: 2,
                bound,
                max_inputs: max,
            })
        );
    }

    #[test]
    fn checked_batches_never_wrap() {
        // Within the declared bound and capacity, the solved aggregate is the
        // true integer sum, every time, for varying N. (Q10 / Phase 2 gate.)
        let (pp, _td) = small_params();
        let bound = Integer::from(1000);
        let mut rng = fresh_rng();
        for &n_inputs in &[5usize, 10, 50] {
            for _ in 0..10 {
                let mut vals: Vec<Integer> = Vec::new();
                for _ in 0..n_inputs {
                    let mut x = Integer::new();
                    x.assign(bound.random_below_ref(&mut rng));
                    vals.push(x);
                }
                let puzzles: Vec<Puzzle> = vals
                    .iter()
                    .map(|x| gen_in_range(&pp, x, &bound).unwrap())
                    .collect();
                let combined = eval_sum_in_range(&pp, &puzzles, &bound).unwrap();
                let got = solve(&pp, &combined);
                let want: Integer = vals.iter().sum();
                assert!(want < pp.n, "test setup error: sum should be in range");
                assert_eq!(got, want, "checked batch wrapped or mis-summed");
            }
        }
    }
}
