//! Transparent-setup time-lock in the class group of an imaginary quadratic
//! order. This removes the RSA trapdoor-honesty problem: the discriminant is a
//! random negative prime generated from public randomness, the class number (the
//! group order) is unknown to everyone, so there is no trapdoor and no party can
//! shortcut the sequential squaring.
//!
//! This module implements:
//!   - binary quadratic form arithmetic (reduce, compose, square, inverse, pow),
//!     reduced after every operation;
//!   - transparent discriminant generation (Delta = -p, p prime, p = 3 mod 4);
//!   - a class-group TIME-LOCK ENCRYPTION (cg_*): lock a message, force-open by T
//!     sequential squarings, with no trapdoor (but NOT homomorphic);
//!   - a Wesolowski proof of exponentiation (poe_*): verify h = g^(2^T) in
//!     O(lambda) group operations instead of redoing the T squarings;
//!   - a transparent AND additively homomorphic time-lock (cl_*), via the
//!     Castagnos-Laguillaumie framework: messages in Z_q encoded in the order-q
//!     easy subgroup F of a non-maximal order, summable, opened by one solve.
//!     This unifies transparency with additive homomorphism, with the F discrete
//!     log recovered by CL's poly-time easy-DL (cl_easy_dl), not a sqrt-cost
//!     search. See:
//! Castagnos and Laguillaumie, "Linearly Homomorphic Encryption from DDH" (CT-RSA 2015): https://eprint.iacr.org/2015/047
//! Thyagarajan, Castagnos, Laguillaumie, Malavolta, "Efficient CCA Timed Commitments in Class Groups" (CCS 2021): https://eprint.iacr.org/2021/1272
//!
//! The setup computes h = g^(2^T) by T sequential squarings, ONCE and in public.
//! This is the transparent analog of the RSA precomputation: it uses no secret,
//! and the party who computes it gains no ability to open puzzles faster (it does
//! not learn the class number). Setup therefore costs about one solve; for the
//! demo we keep Delta and T small and label it illustrative.

#[cfg(test)]
use std::collections::HashMap;

use rug::integer::IsPrime;
use rug::rand::RandState;
use rug::Integer;
use sha2::{Digest, Sha256};

use super::fresh_rng;

/// floor(n / d) for d > 0.
fn fdiv(n: &Integer, d: &Integer) -> Integer {
    let mut q = Integer::from(n / d);
    let r = Integer::from(n - &Integer::from(&q * d));
    if r < 0 {
        q -= 1;
    }
    q
}

/// Non-negative remainder a mod m, m > 0.
fn posmod(a: &Integer, m: &Integer) -> Integer {
    let r = Integer::from(a % m);
    if r < 0 {
        r + m
    } else {
        r
    }
}

/// Extended gcd: returns (g, s, t) with g = s*a + t*b.
fn xgcd(a: &Integer, b: &Integer) -> (Integer, Integer, Integer) {
    a.clone().extended_gcd(b.clone(), Integer::new())
}

/// A binary quadratic form a x^2 + b x y + c y^2, an element of the class group
/// of discriminant Delta = b^2 - 4ac. We keep positive-definite (a > 0) reduced
/// forms as the canonical class representatives.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Form {
    pub a: Integer,
    pub b: Integer,
    pub c: Integer,
}

impl Form {
    pub fn discriminant(&self) -> Integer {
        Integer::from(self.b.square_ref()) - Integer::from(&self.a * &self.c) * 4
    }

    /// The principal form (identity) for Delta = 1 mod 4: (1, 1, (1-Delta)/4).
    pub fn identity(disc: &Integer) -> Form {
        let c = Integer::from(1 - disc) / 4;
        Form { a: Integer::from(1), b: Integer::from(1), c }
    }

    /// Inverse class: (a, -b, c), reduced.
    pub fn inverse(&self) -> Form {
        reduce(Form {
            a: self.a.clone(),
            b: Integer::from(-&self.b),
            c: self.c.clone(),
        })
    }

    pub fn is_identity(&self) -> bool {
        self.a == 1
    }

    /// Structural validity for an UNTRUSTED form claimed to live in the class
    /// group of discriminant `disc`. True iff the form is positive-definite
    /// (`a > 0`, which with `disc < 0` forces `c > 0` too) and has exactly that
    /// discriminant. This is the gate every public entry point applies to
    /// attacker-supplied forms before any composition/reduction: the form
    /// arithmetic divides by `a` (and by `a/gcd`), so a degenerate `a <= 0` form
    /// would otherwise abort the process with a division-by-zero, and a negative
    /// `a` (which can still match a negative discriminant) would send `reduce`
    /// into a non-terminating loop. `disc` must itself be negative (a genuine
    /// imaginary-quadratic discriminant); a non-negative value can never be the
    /// discriminant of a positive-definite form.
    pub fn is_valid(&self, disc: &Integer) -> bool {
        *disc < 0 && self.a > 0 && self.discriminant() == *disc
    }
}

/// Normalize so that -a < b <= a, preserving the discriminant.
fn normalize(f: Form) -> Form {
    // Honest callers only ever reduce positive-definite forms (a > 0); every
    // intermediate in compose/square is a positive product/quotient. Untrusted
    // forms are screened by `Form::is_valid` at the public entry points before
    // they reach here, so this guard is a development backstop, not the gate.
    debug_assert!(f.a > 0, "normalize requires a > 0 (got a = {})", f.a);
    let two_a = Integer::from(&f.a * 2);
    let r = fdiv(&Integer::from(&f.a - &f.b), &two_a);
    let nb = &f.b + Integer::from(2 * &r) * &f.a;
    // nc = a*r^2 + b*r + c
    let nc = (&f.a * Integer::from(r.square_ref())) + Integer::from(&f.b * &r) + &f.c;
    Form { a: f.a, b: nb, c: nc }
}

/// Reduce a positive-definite form to its canonical reduced representative.
pub fn reduce(f: Form) -> Form {
    let mut f = normalize(f);
    loop {
        if f.a < f.c {
            break;
        }
        if f.a == f.c {
            if f.b < 0 {
                f.b = Integer::from(-&f.b);
            }
            break;
        }
        // a > c: rho step (swap and negate b), then renormalize.
        f = Form { a: f.c.clone(), b: Integer::from(-&f.b), c: f.a.clone() };
        f = normalize(f);
    }
    f
}

/// Square a form (NUDUPL, plain), reduced. Verified by hand on Delta = -23.
pub fn square(f: &Form) -> Form {
    let disc = f.discriminant();
    // (d, u, _) = xgcd(b, a): d = u*b + _*a
    let (d, u, _v) = xgcd(&f.b, &f.a);
    let a_over_d = Integer::from(&f.a / &d);
    let cap_a = Integer::from(a_over_d.square_ref());
    // B = b - 2*(a/d)*((u*c) mod (a/d))
    let t = posmod(&Integer::from(&u * &f.c), &a_over_d);
    let cap_b = &f.b - Integer::from(2 * &a_over_d) * &t;
    // C = (B^2 - Delta) / (4A)
    let cap_c = (Integer::from(cap_b.square_ref()) - &disc) / Integer::from(4 * &cap_a);
    reduce(Form { a: cap_a, b: cap_b, c: cap_c })
}

/// Compose two forms of the same discriminant (Dirichlet composition via Bezout
/// coefficients), reduced. Verified by hand on Delta = -23 for both gcd cases.
pub fn compose(f1: &Form, f2: &Form) -> Form {
    let disc = f1.discriminant();
    let s = Integer::from(&f1.b + &f2.b) / 2;

    // Bezout for e = gcd(a1, a2, s) = U*a1 + V*a2 + W*s:
    //   g = p*a1 + q*a2, then e = r*g + w*s, so U = r*p, V = r*q, W = w.
    let (g, p, q) = xgcd(&f1.a, &f2.a);
    let (e, r, w) = xgcd(&g, &s);
    let cap_u = Integer::from(&r * &p);
    let cap_v = Integer::from(&r * &q);

    // A = a1*a2 / e^2.
    let cap_a = Integer::from(&f1.a * &f2.a) / Integer::from(e.square_ref());
    let two_cap_a = Integer::from(&cap_a * 2);

    // B = (U*a1*b2 + V*a2*b1 + W*(b1*b2 + D)/2) / e, mod 2A. (ideal product)
    let term1 = Integer::from(&cap_u * &f1.a) * &f2.b;
    let term2 = Integer::from(&cap_v * &f2.a) * &f1.b;
    let mixed = (Integer::from(&f1.b * &f2.b) + &disc) / 2;
    let term3 = Integer::from(&w * &mixed);
    let mut cap_b = (term1 + term2 + term3) / &e;
    cap_b = posmod(&cap_b, &two_cap_a);

    // C = (B^2 - D) / (4A).
    let cap_c = (Integer::from(cap_b.square_ref()) - &disc) / Integer::from(4 * &cap_a);
    reduce(Form { a: cap_a, b: cap_b, c: cap_c })
}

/// Exponentiate g^exp (exp >= 0) by square-and-multiply. Use this for PUBLIC
/// exponents: the operation pattern depends on the exponent bits (a multiply
/// happens only on 1-bits), so it leaks the exponent's Hamming weight via timing.
pub fn pow(g: &Form, exp: &Integer) -> Form {
    let disc = g.discriminant();
    let mut result = Form::identity(&disc);
    let mut base = g.clone();
    let bits = exp.significant_bits();
    for i in 0..bits {
        if exp.get_bit(i) {
            result = compose(&result, &base);
        }
        base = square(&base);
    }
    result
}

/// Exponentiate g^exp for a SECRET exponent, by a Montgomery ladder over a fixed
/// `width` bits. Every bit position performs exactly one compose and one square,
/// in the same order, so the operation count and sequence are independent of the
/// exponent (no square-and-multiply / Hamming-weight leak), and the fixed width
/// hides the exponent's magnitude. Caveat: the underlying form arithmetic is GMP-
/// backed and not itself constant-time, so this is leakage reduction, not a
/// constant-time guarantee. See the hardening notes in SECURITY.md.
pub fn pow_ct(g: &Form, exp: &Integer, width: u32) -> Form {
    // `width` must cover the exponent, or high bits are silently dropped.
    debug_assert!(
        width >= exp.significant_bits(),
        "pow_ct width {width} too small for {}-bit exponent",
        exp.significant_bits()
    );
    let disc = g.discriminant();
    let mut r0 = Form::identity(&disc);
    let mut r1 = g.clone();
    for i in (0..width).rev() {
        let prod = compose(&r0, &r1);
        if exp.get_bit(i) {
            r1 = square(&r1);
            r0 = prod;
        } else {
            r0 = square(&r0);
            r1 = prod;
        }
    }
    r0
}

/// The sequential time-lock chain: g^(2^t) by t squarings in sequence. This is
/// the inherently sequential step with no trapdoor in a class group.
pub fn repeated_square(g: &Form, t: u64) -> Form {
    let mut f = g.clone();
    for _ in 0..t {
        f = square(&f);
    }
    f
}

// ---------------------------------------------------------------------------
// Wesolowski proof of exponentiation (PoE): verify h = g^(2^t) in O(lambda)
// ---------------------------------------------------------------------------
//
// A solver (or the setup) computes h = g^(2^t) by t sequential squarings. The
// PoE lets anyone verify the claim with a constant number of group operations,
// without redoing the t squarings. Fiat-Shamir derives a prime l from (g, h, t);
// the proof is pi = g^floor(2^t / l), and the verifier checks pi^l g^(2^t mod l)
// = h. The verifier computes r = 2^t mod l by fast modular exponentiation (never
// forming the t-bit integer 2^t). Soundness rests on the adaptive root assumption
// in the group of unknown order. See "Efficient Verifiable Delay Functions"
// (Wesolowski, EUROCRYPT 2019): https://eprint.iacr.org/2018/623.

/// A Wesolowski proof of exponentiation for the statement h = g^(2^t).
#[derive(Clone, Debug)]
pub struct PoE {
    pub pi: Form,
}

/// Fiat-Shamir challenge: a ~128-bit prime derived from (g, h, t). Prover and
/// verifier derive the same l, so it binds the full statement.
fn poe_challenge_prime(g: &Form, h: &Form, t: u64) -> Integer {
    // Bind the FULL statement: the discriminant (the group), g, h, and t. Without
    // the discriminant the challenge would not pin down which class group the
    // statement lives in (the same (a,b) is a valid form in many discriminants).
    let disc = g.discriminant();
    for counter in 0u32.. {
        let mut hasher = Sha256::new();
        hasher.update(b"HTLP-wesolowski-poe-v1");
        hasher.update(counter.to_be_bytes());
        hasher.update(t.to_be_bytes());
        for x in [&disc, &g.a, &g.b, &h.a, &h.b] {
            let bytes = x.to_digits::<u8>(rug::integer::Order::MsfBe);
            hasher.update(if *x < 0 { 1u8 } else { 0u8 }.to_be_bytes());
            hasher.update((bytes.len() as u32).to_be_bytes());
            hasher.update(&bytes);
        }
        let digest = hasher.finalize();
        // take the low 16 bytes as a 128-bit candidate; force odd and top bit set
        let mut cand = Integer::from_digits(&digest[16..], rug::integer::Order::MsfBe);
        cand.set_bit(127, true);
        cand.set_bit(0, true);
        if cand.is_probably_prime(40) != IsPrime::No {
            return cand;
        }
    }
    unreachable!()
}

/// Prove that h = g^(2^t). Costs one exponentiation by a t-bit quotient (about
/// the same as the original t squarings); the prover already did the work.
pub fn poe_prove(g: &Form, h: &Form, t: u64) -> PoE {
    let l = poe_challenge_prime(g, h, t);
    // q = floor(2^t / l). 2^t is a t-bit integer (fine for the modest t used here).
    let two_t = Integer::from(1) << u32::try_from(t).expect("t too large to form 2^t");
    let q = two_t / &l;
    PoE { pi: pow(g, &q) }
}

/// Verify a PoE for h = g^(2^t) in O(lambda) group operations.
pub fn poe_verify(g: &Form, h: &Form, t: u64, proof: &PoE) -> bool {
    // Screen every untrusted form before the group arithmetic below. The
    // statement's discriminant is g's own; a degenerate g (a <= 0, hence a
    // non-negative discriminant) or an h / pi of the wrong discriminant must be
    // rejected rather than fed into pow/compose (which would divide by zero).
    let disc = g.discriminant();
    if !g.is_valid(&disc) || !h.is_valid(&disc) || !proof.pi.is_valid(&disc) {
        return false;
    }
    let l = poe_challenge_prime(g, h, t);
    // r = 2^t mod l, by fast modular exponentiation (never forms 2^t).
    let r = Integer::from(2).pow_mod(&Integer::from(t), &l).unwrap();
    // check pi^l * g^r == h
    let lhs = compose(&pow(&proof.pi, &l), &pow(g, &r));
    lhs == *h
}

/// Generate a transparent fundamental discriminant Delta = -p with p prime and
/// p = 3 mod 4 (so Delta = 1 mod 4). No secret: the prime is public, and there
/// is no factorization trapdoor (Delta itself is a negated prime).
pub fn transparent_discriminant(bits: u32) -> Integer {
    let mut rng = fresh_rng();
    loop {
        let mut p = Integer::from(Integer::random_bits(bits, &mut rng));
        p.set_bit(bits - 1, true); // full size
        p.set_bit(0, true); // odd
        p.set_bit(1, true); // p = 3 mod 4
        if p.is_probably_prime(40) != IsPrime::No {
            return -p;
        }
    }
}

/// Smallest x in [0, m) with x^2 = n (mod m), by brute force. Used only for the
/// generator's small prime norm, so m is tiny.
fn sqrt_mod_small(n: &Integer, m: u64) -> Option<u64> {
    let nr = posmod(n, &Integer::from(m)).to_u64().unwrap();
    for x in 0..m {
        if (x as u128 * x as u128 % m as u128) as u64 == nr {
            return Some(x);
        }
    }
    None
}

/// A transparent generator: the prime form of smallest prime norm that splits in
/// the order. Heuristically this prime is small, and such forms have large order
/// with overwhelming probability, which is what the time-lock needs.
pub fn generator(disc: &Integer) -> Form {
    // small primes to try as the form's leading coefficient
    const SMALL_PRIMES: [u64; 25] = [
        2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61, 67, 71, 73, 79, 83, 89,
        97,
    ];
    for &ell in SMALL_PRIMES.iter() {
        if disc.is_divisible(&Integer::from(ell)) {
            continue;
        }
        if ell == 2 {
            // 2 splits iff Delta = 1 mod 8; then (2, 1, (1-Delta)/8) is a form.
            if posmod(disc, &Integer::from(8)) == 1 {
                let c = Integer::from(1 - disc) / 8;
                return reduce(Form { a: Integer::from(2), b: Integer::from(1), c });
            }
            continue;
        }
        // odd prime: need b with b^2 = Delta (mod 4*ell). b odd handles mod 4
        // (Delta = 1 mod 4), and b = t mod ell from the small square root.
        if let Some(t) = sqrt_mod_small(disc, ell) {
            let mut b = Integer::from(t);
            if b.is_even() {
                b += ell; // make b odd (ell is odd)
            }
            // c = (b^2 - Delta) / (4*ell)
            let num = Integer::from(b.square_ref()) - disc;
            let den = Integer::from(4 * ell);
            if num.is_divisible(&den) {
                let c = Integer::from(&num / &den);
                return reduce(Form { a: Integer::from(ell), b, c });
            }
        }
    }
    panic!("no small prime form found; discriminant too special");
}

// ---------------------------------------------------------------------------
// Transparent-setup time-lock encryption
// ---------------------------------------------------------------------------

/// Public parameters for the class-group time-lock. No trapdoor exists.
#[derive(Clone, Debug)]
pub struct CgParams {
    pub disc: Integer,
    pub t: u64,
    pub g: Form,
    /// h = g^(2^t), computed once in public by t sequential squarings.
    pub h: Form,
}

/// A class-group time-lock puzzle: u = g^r, and ciphertext = msg XOR KDF(h^r).
#[derive(Clone, Debug)]
pub struct CgPuzzle {
    pub u: Form,
    pub ct: Vec<u8>,
}

/// Transparent setup. Computes h = g^(2^t) by t public sequential squarings.
pub fn cg_setup(disc_bits: u32, t: u64) -> CgParams {
    let disc = transparent_discriminant(disc_bits);
    let g = generator(&disc);
    let h = repeated_square(&g, t);
    CgParams { disc, t, g, h }
}

/// Serialize a form and hash it into `len` bytes of key stream.
fn kdf(f: &Form, len: usize) -> Vec<u8> {
    let mut out = Vec::with_capacity(len);
    let a_bytes = f.a.to_digits::<u8>(rug::integer::Order::MsfBe);
    let b_bytes = f.b.to_digits::<u8>(rug::integer::Order::MsfBe);
    let mut counter: u32 = 0;
    while out.len() < len {
        let mut hasher = Sha256::new();
        hasher.update(b"HTLP-classgroup-kdf-v1");
        hasher.update(counter.to_be_bytes());
        hasher.update((a_bytes.len() as u32).to_be_bytes());
        hasher.update(&a_bytes);
        hasher.update((b_bytes.len() as u32).to_be_bytes());
        hasher.update(&b_bytes);
        out.extend_from_slice(&hasher.finalize());
        counter += 1;
    }
    out.truncate(len);
    out
}

/// Lock a message. Fast for the generator (g^r, h^r are short exponentiations);
/// only the solver pays the T sequential squarings. No trapdoor.
pub fn cg_lock(params: &CgParams, msg: &[u8]) -> CgPuzzle {
    let mut rng = fresh_rng();
    // r is secret; sample it at a fixed bit-width and exponentiate with the
    // constant-width ladder, like cl_lock (the plain `pow` would leak r's
    // Hamming weight via the square-and-multiply pattern).
    let r_bits = params.disc.significant_bits();
    let mut r = Integer::from(Integer::random_bits(r_bits, &mut rng));
    r.set_bit(r_bits - 1, true);

    let u = pow_ct(&params.g, &r, r_bits);
    // y = h^r = g^(r * 2^T) = u^(2^T): the value the solver must reconstruct.
    let y = pow_ct(&params.h, &r, r_bits);
    let pad = kdf(&y, msg.len());
    let ct: Vec<u8> = msg.iter().zip(pad.iter()).map(|(m, p)| m ^ p).collect();
    CgPuzzle { u, ct }
}

/// Force-open a puzzle by T sequential squarings.
pub fn cg_solve(params: &CgParams, puzzle: &CgPuzzle) -> Vec<u8> {
    let y = repeated_square(&puzzle.u, params.t);
    let pad = kdf(&y, puzzle.ct.len());
    puzzle.ct.iter().zip(pad.iter()).map(|(c, p)| c ^ p).collect()
}

// ---------------------------------------------------------------------------
// Transparent AND additively homomorphic time-lock (Castagnos-Laguillaumie)
// ---------------------------------------------------------------------------
//
// This unifies the two properties that the RSA and plain class-group paths each
// have only one of: transparency (no trapdoor) AND additive homomorphism. The
// trick is the Castagnos-Laguillaumie framework. We work in the class group of a
// NON-maximal order of discriminant Delta_q = q^2 * Delta_K, with Delta_K = -p~q
// (so q ramifies, q | Delta_K). That group has a subgroup F of order exactly q,
// generated by f = [(q^2, q, .)], in which the discrete log is tractable; F plays
// the role Paillier's (1+N) subgroup plays in the RSA scheme.
//
// Construction (transparent, no trapdoor):
//   Setup: pick q (message space Z_q) and Delta_K = -p~q transparently; let f
//     generate F; let g generate the hard subgroup G (an element with trivial
//     F-component, obtained as a prime-form raised to the q-th power); compute
//     h = g^(2^T) by T PUBLIC sequential squarings.
//   Lock(s in Z_q): sample r; u = g^r; v = h^r * f^s.
//   Solve: w = u^(2^T) = h^r by T sequential squarings; f^s = v * w^{-1}; then
//     recover s as the discrete log of f^s in F.
//   Eval: componentwise compose; the result locks the sum of the messages mod q.
//
// The F discrete log uses CL's poly-time easy-DL (cl_easy_dl): lift the element
// to a principal ideal of the maximal order, reduce to the principal form while
// tracking the SL2 transform, and read the generator alpha from it; because q
// ramifies, O_K/qO_K is the dual numbers and the log is a coordinate ratio of
// alpha mod q (calibrated against f). No square-root cost, so q is unbounded by
// enumeration (validated correct up to q ~ 2^64; BSGS kept as a test oracle).
// Security rests on the unknown order of G (so Delta_K must be large; the demo
// uses a small one and is illustrative).
// See "Linearly Homomorphic Encryption from DDH": https://eprint.iacr.org/2015/047.

/// Public parameters for the transparent homomorphic time-lock. No trapdoor.
#[derive(Clone, Debug)]
pub struct ClParams {
    /// Message-space prime (messages live in Z_q).
    pub q: Integer,
    /// Fundamental discriminant Delta_K = -p~ q of the maximal order.
    pub dk: Integer,
    /// Non-maximal discriminant Delta_q = q^2 Delta_K (where the group lives).
    pub dq: Integer,
    /// Generator of the order-q easy subgroup F.
    pub f: Form,
    /// Generator of the hard subgroup G (trivial F-component).
    pub g: Form,
    /// h = g^(2^T), computed by T public squarings.
    pub h: Form,
    /// Time parameter.
    pub t: u64,
}

/// A homomorphic time-lock puzzle: u = g^r, v = h^r f^s.
#[derive(Clone, Debug)]
pub struct ClPuzzle {
    pub u: Form,
    pub v: Form,
}

/// Sample an odd prime of the given bit size.
fn gen_prime(bits: u32, rng: &mut RandState) -> Integer {
    loop {
        let mut p = Integer::from(Integer::random_bits(bits, rng));
        p.set_bit(bits - 1, true);
        p.set_bit(0, true);
        if p.is_probably_prime(40) != IsPrime::No {
            return p;
        }
    }
}

/// Transparent setup for the homomorphic class-group time-lock.
/// `q_bits` sizes the message-space prime; `dk_bits` sizes |Delta_K| (the
/// security parameter for the hard subgroup); `t` is the time parameter.
pub fn cl_setup(q_bits: u32, dk_bits: u32, t: u64) -> ClParams {
    let mut rng = fresh_rng();
    let q = gen_prime(q_bits, &mut rng);

    // Delta_K = -p~ q with p~ prime, p~*q = 3 mod 4 (so Delta_K = 1 mod 4),
    // and |Delta_K| about dk_bits. q | Delta_K gives the ramified, order-q F.
    let four = Integer::from(4);
    let (dk, dq, f) = loop {
        let pt = gen_prime(dk_bits.saturating_sub(q_bits).max(8), &mut rng);
        if pt == q {
            continue;
        }
        let prod = Integer::from(&pt * &q);
        if Integer::from(&prod % &four) != 3 {
            continue;
        }
        let dk = -prod;
        let dq = Integer::from(&q * &q) * &dk; // Delta_q = q^2 * Delta_K
        let cf = Integer::from(1 - &dk) / 4;
        let f = reduce(Form { a: Integer::from(&q * &q), b: q.clone(), c: cf });
        break (dk, dq, f);
    };

    // g generates the hard subgroup G with trivial F-component AND no 2-torsion.
    // Raising a prime form to the q-th power kills the order-q F-component (|F| = q);
    // raising to 2q ALSO squares away the order-2 element. By Gauss genus theory the
    // 2-rank of Cl(Delta_K) is (number of prime factors of Delta_K) - 1 = 1 here
    // (Delta_K = -p~q has two prime factors), so Cl(Delta_K) contains one element of
    // order 2. q is odd, so (prime form)^q would inherit it; (prime form)^(2q) lands
    // in the odd-order squares subgroup. Working in this low-order-free subgroup is
    // what makes the ballot-validity proof (cl_prove_bit) sound: a low-order element
    // would break sigma-protocol soundness in a group of unknown order.
    let two_q = Integer::from(&q * 2);
    let g = pow(&generator(&dq), &two_q);
    let h = repeated_square(&g, t);

    ClParams { q, dk, dq, f, g, h, t }
}

/// Sample the secret randomness r: a fixed-width (r_bits) value with the top bit
/// forced, so the constant-width ladder has a fixed iteration count. The width is
/// |Delta_K|, large enough to statistically cover the hard subgroup G.
fn cl_sample_r(pp: &ClParams, rng: &mut RandState) -> Integer {
    let r_bits = pp.dk.significant_bits();
    let mut r = Integer::from(Integer::random_bits(r_bits, rng));
    r.set_bit(r_bits - 1, true);
    r
}

/// Lock a message s in Z_q with explicit randomness r. Deterministic given r.
/// Exposed so a locker can keep r and prove the ballot is well-formed (see
/// `cl_prove_bit`); the secret exponents use the constant-width Montgomery ladder.
pub fn cl_lock_with_randomness(pp: &ClParams, s: &Integer, r: &Integer) -> ClPuzzle {
    let r_bits = pp.dk.significant_bits();
    let q_bits = pp.q.significant_bits(); // q is public; its bit-length is public
    let s_red = Integer::from(s % &pp.q);
    let u = pow_ct(&pp.g, r, r_bits);
    let v = compose(&pow_ct(&pp.h, r, r_bits), &pow_ct(&pp.f, &s_red, q_bits));
    ClPuzzle { u, v }
}

/// Lock a message s in Z_q. Fast for the locker; only the solver pays T squarings.
/// The randomness r and the message s are secret at lock time (s is revealed only
/// by a solve), so their exponentiations use the constant-width Montgomery ladder.
pub fn cl_lock(pp: &ClParams, s: &Integer) -> ClPuzzle {
    let mut rng = fresh_rng();
    let r = cl_sample_r(pp, &mut rng);
    cl_lock_with_randomness(pp, s, &r)
}

// ---------------------------------------------------------------------------
// Ballot-validity proof for the CL homomorphic path (0/1 votes)
// ---------------------------------------------------------------------------
//
// Closes the CL input-validity gap for votes: a NIZK that a puzzle locks a bit.
// The puzzle (u, v) = (g^r, h^r f^s) is exactly a CL ciphertext under the public
// "key" h = g^(2^T), so this proves well-formedness of a CL ciphertext AND that
// s in {0,1}. It is the same Cramer-Damgaard-Schoenmakers OR of two cross-base
// Chaum-Pedersen statements as the RSA ballot proof (lib.rs), with f in place of
// (1+N), class-group arithmetic, and v_1 = v * f^{-1}.
//
// Soundness rests on more than the RSA case: responses are computed over the
// integers in a group of unknown order, so knowledge soundness needs a strong-
// root-style assumption (Damgaard-Fujisaki), AND class groups can contain low-
// order elements that break soundness. This is why cl_setup puts g in the odd-
// order squares subgroup (no 2-torsion); the remaining small-order risk is the
// low-order assumption (Boneh-Bunz-Fisch). HVZK is statistical via masking (the
// mask k is sampled UNIFORMLY; forcing a bit would leak the ballot, see lib.rs).
// See "Bandwidth-Efficient Threshold EC-DSA": https://eprint.iacr.org/2020/084.

const CL_PROOF_CHALLENGE_BITS: u32 = 256;
const CL_PROOF_STAT_BITS: u32 = 128;

/// A NIZK that a CL puzzle locks a bit s in {0, 1}. Index 0 is the s=0 branch.
#[derive(Clone, Debug)]
pub struct CgBitProof {
    a1: [Form; 2], // commitments in base g
    a2: [Form; 2], // commitments in base h
    c: [Integer; 2],
    z: [Integer; 2],
}

/// Absorb an integer (sign, length, big-endian bytes) into the FS hash.
fn hash_int(hasher: &mut Sha256, x: &Integer) {
    let bytes = x.to_digits::<u8>(rug::integer::Order::MsfBe);
    hasher.update([if *x < 0 { 1u8 } else { 0u8 }]);
    hasher.update((bytes.len() as u32).to_be_bytes());
    hasher.update(&bytes);
}

/// Fiat-Shamir challenge over the full statement: the group (Delta_K, q), the
/// bases (g, h, f), the statement (u, v), and all four commitments.
fn cl_fs_challenge(pp: &ClParams, u: &Form, v: &Form, a1: &[Form; 2], a2: &[Form; 2]) -> Integer {
    let mut hasher = Sha256::new();
    hasher.update(b"HTLP-cl-bit-proof-v1");
    hash_int(&mut hasher, &pp.dk);
    hash_int(&mut hasher, &pp.q);
    for form in [&pp.g, &pp.h, &pp.f, u, v, &a1[0], &a2[0], &a1[1], &a2[1]] {
        hash_int(&mut hasher, &form.a);
        hash_int(&mut hasher, &form.b);
    }
    Integer::from_digits(&hasher.finalize(), rug::integer::Order::MsfBe)
}

/// Prove that the puzzle locks bit `s_bit` in {0,1}, given the witness randomness
/// r. Honest-prover only; `s_bit` must be the true bit.
pub fn cl_prove_bit(pp: &ClParams, puzzle: &ClPuzzle, r: &Integer, s_bit: u8) -> CgBitProof {
    assert!(s_bit == 0 || s_bit == 1, "s_bit must be a bit");
    let mut rng = fresh_rng();
    let (u, v) = (&puzzle.u, &puzzle.v);
    let finv = pp.f.inverse();
    let vt = [v.clone(), compose(v, &finv)]; // v_0 = v, v_1 = v f^{-1}

    let l_bits = pp.dk.significant_bits() + CL_PROOF_CHALLENGE_BITS + CL_PROOF_STAT_BITS;
    let b = s_bit as usize; // real branch
    let j = 1 - b; // simulated branch

    // Simulate the false branch j: pick c_j, z_j, back out commitments.
    let c_j = Integer::from(Integer::random_bits(CL_PROOF_CHALLENGE_BITS, &mut rng));
    let z_j = Integer::from(Integer::random_bits(l_bits, &mut rng));
    let a1_j = compose(&pow(&pp.g, &z_j), &pow(u, &c_j).inverse());
    let a2_j = compose(&pow(&pp.h, &z_j), &pow(&vt[j], &c_j).inverse());

    // Real branch b: honest commitment with shared exponent k. k is UNIFORM (do
    // not force any bit, see lib.rs prove_bit); hardened with the ladder.
    let k = Integer::from(Integer::random_bits(l_bits, &mut rng));
    let a1_b = pow_ct(&pp.g, &k, l_bits);
    let a2_b = pow_ct(&pp.h, &k, l_bits);

    let mut a1 = [Form::identity(&pp.dq), Form::identity(&pp.dq)];
    let mut a2 = [Form::identity(&pp.dq), Form::identity(&pp.dq)];
    a1[j] = a1_j;
    a2[j] = a2_j;
    a1[b] = a1_b;
    a2[b] = a2_b;

    let c = cl_fs_challenge(pp, u, v, &a1, &a2);
    let c_b = Integer::from(&c ^ &c_j);
    let z_b = k + Integer::from(&c_b * r);

    let mut c_arr = [Integer::new(), Integer::new()];
    let mut z_arr = [Integer::new(), Integer::new()];
    c_arr[j] = c_j;
    z_arr[j] = z_j;
    c_arr[b] = c_b;
    z_arr[b] = z_b;
    CgBitProof { a1, a2, c: c_arr, z: z_arr }
}

/// Verify a CL ballot-validity proof: true iff the puzzle provably locks a bit.
pub fn cl_verify_bit(pp: &ClParams, puzzle: &ClPuzzle, proof: &CgBitProof) -> bool {
    // Validate the untrusted puzzle's OWN forms before any composition. The very
    // next line composes `v`, so a degenerate or foreign-discriminant `u`/`v`
    // would divide by zero (or loop in reduce) here. The RSA verifier is
    // panic-safe for free because it works mod N; the class-group path needs this
    // explicit gate, and SECURITY.md documents it.
    if !puzzle.u.is_valid(&pp.dq) || !puzzle.v.is_valid(&pp.dq) {
        return false;
    }
    let (u, v) = (&puzzle.u, &puzzle.v);
    let finv = pp.f.inverse();
    let vt = [v.clone(), compose(v, &finv)];

    // Reject commitments that are not valid forms of this class group: an honest
    // prover's forms are all positive-definite with discriminant dq. This guards
    // the compose/pow below once proofs are deserialized from untrusted bytes (a
    // degenerate or foreign-discriminant form would otherwise reach composition).
    // Note: the discriminant alone does not exclude a negative leading
    // coefficient, so we use the full `is_valid` (a > 0) check.
    for form in [&proof.a1[0], &proof.a1[1], &proof.a2[0], &proof.a2[1]] {
        if !form.is_valid(&pp.dq) {
            return false;
        }
    }

    let c = cl_fs_challenge(pp, u, v, &proof.a1, &proof.a2);
    if Integer::from(&proof.c[0] ^ &proof.c[1]) != c {
        return false;
    }
    let z_max_bits = pp.dk.significant_bits() + CL_PROOF_CHALLENGE_BITS + CL_PROOF_STAT_BITS + 2;
    for j in 0..2 {
        let cj = &proof.c[j];
        let zj = &proof.z[j];
        if *cj < 0
            || cj.significant_bits() > CL_PROOF_CHALLENGE_BITS
            || *zj < 0
            || zj.significant_bits() > z_max_bits
        {
            return false;
        }
        // g^{z_j} == a1_j * u^{c_j}
        if pow(&pp.g, zj) != compose(&proof.a1[j], &pow(u, cj)) {
            return false;
        }
        // h^{z_j} == a2_j * v_j^{c_j}
        if pow(&pp.h, zj) != compose(&proof.a2[j], &pow(&vt[j], cj)) {
            return false;
        }
    }
    true
}

/// Lock a 0/1 ballot and produce its CL validity proof in one step.
pub fn cl_gen_ballot(pp: &ClParams, s_bit: u8) -> (ClPuzzle, CgBitProof) {
    assert!(s_bit == 0 || s_bit == 1, "ballot must be 0 or 1");
    let mut rng = fresh_rng();
    let r = cl_sample_r(pp, &mut rng);
    let puzzle = cl_lock_with_randomness(pp, &Integer::from(s_bit), &r);
    let proof = cl_prove_bit(pp, &puzzle, &r, s_bit);
    (puzzle, proof)
}

/// A proof that a CL puzzle locks a value in [0, 2^L): one bit-puzzle and one 0/1
/// proof per bit. The puzzle itself is prod_i bit_puzzles[i]^(2^i). Requires
/// 2^L <= q so the bit combination does not wrap the message space.
#[derive(Clone, Debug)]
pub struct ClRangeProof {
    bit_puzzles: Vec<ClPuzzle>,
    bit_proofs: Vec<CgBitProof>,
}

impl ClRangeProof {
    pub fn bits(&self) -> usize {
        self.bit_puzzles.len()
    }
}

/// Combine CL bit-puzzles into the value puzzle: prod_i Z_i^(2^i).
fn combine_cl_bit_puzzles(pp: &ClParams, bit_puzzles: &[ClPuzzle]) -> ClPuzzle {
    let mut u = Form::identity(&pp.dq);
    let mut v = Form::identity(&pp.dq);
    for (i, z) in bit_puzzles.iter().enumerate() {
        let e = Integer::from(1) << (i as u32); // 2^i
        u = compose(&u, &pow(&z.u, &e));
        v = compose(&v, &pow(&z.v, &e));
    }
    ClPuzzle { u, v }
}

/// Build the CL bit-decomposition of s in [0, 2^l_bits): the range proof, the
/// combined puzzle, and the total randomness r = sum_i r_i 2^i.
fn build_cl_bit_range(
    pp: &ClParams,
    s: &Integer,
    l_bits: u32,
    rng: &mut RandState,
) -> (ClRangeProof, ClPuzzle, Integer) {
    let mut bit_puzzles = Vec::with_capacity(l_bits as usize);
    let mut bit_proofs = Vec::with_capacity(l_bits as usize);
    let mut r_total = Integer::from(0);
    for i in 0..l_bits {
        let b_i = s.get_bit(i) as u8;
        let r_i = cl_sample_r(pp, rng);
        let z_i = cl_lock_with_randomness(pp, &Integer::from(b_i), &r_i);
        let proof_i = cl_prove_bit(pp, &z_i, &r_i, b_i);
        r_total += Integer::from(&r_i << i);
        bit_puzzles.push(z_i);
        bit_proofs.push(proof_i);
    }
    let z = combine_cl_bit_puzzles(pp, &bit_puzzles);
    (ClRangeProof { bit_puzzles, bit_proofs }, z, r_total)
}

/// Lock a value s in [0, 2^l_bits) on the CL path and produce a range proof.
/// Requires 2^l_bits <= q. Panics if s does not fit in l_bits bits.
pub fn cl_gen_in_range_proved(pp: &ClParams, s: &Integer, l_bits: u32) -> (ClPuzzle, ClRangeProof) {
    assert!(*s >= 0 && s.significant_bits() <= l_bits, "s out of [0, 2^l_bits)");
    assert!(Integer::from(1) << l_bits <= pp.q, "2^l_bits must be <= q");
    let mut rng = fresh_rng();
    let (proof, z, _r) = build_cl_bit_range(pp, s, l_bits, &mut rng);
    (z, proof)
}

/// Every bit-puzzle form in a range proof is a structurally valid form of this
/// group. Call this before `combine_cl_bit_puzzles`, which composes the
/// bit-puzzles and would divide by zero on a degenerate one.
fn range_proof_forms_valid(pp: &ClParams, proof: &ClRangeProof) -> bool {
    proof
        .bit_puzzles
        .iter()
        .all(|z| z.u.is_valid(&pp.dq) && z.v.is_valid(&pp.dq))
}

/// Verify that a CL puzzle z locks a value in [0, 2^l_bits).
pub fn cl_verify_range(pp: &ClParams, z: &ClPuzzle, proof: &ClRangeProof, l_bits: u32) -> bool {
    if proof.bit_puzzles.len() != l_bits as usize || proof.bit_proofs.len() != l_bits as usize {
        return false;
    }
    // Screen the untrusted bit-puzzle forms up front: `cl_verify_bit` validates
    // each one too, but `combine_cl_bit_puzzles` below composes them, so the gate
    // must hold even if the per-bit checks are ever reordered.
    if !range_proof_forms_valid(pp, proof) {
        return false;
    }
    for (z_i, proof_i) in proof.bit_puzzles.iter().zip(proof.bit_proofs.iter()) {
        if !cl_verify_bit(pp, z_i, proof_i) {
            return false;
        }
    }
    let combined = combine_cl_bit_puzzles(pp, &proof.bit_puzzles);
    z.u == combined.u && z.v == combined.v
}

/// A Chaum-Pedersen proof of knowledge of R with A = g^R, Bb = h^R (class group).
#[derive(Clone, Debug)]
pub struct ClEqDlogProof {
    a1: Form,
    a2: Form,
    z: Integer,
}

fn cl_fs_eqdlog(pp: &ClParams, cap_a: &Form, cap_b: &Form, a1: &Form, a2: &Form) -> Integer {
    let mut hasher = Sha256::new();
    hasher.update(b"HTLP-cl-eqdlog-v1");
    hash_int(&mut hasher, &pp.dk);
    hash_int(&mut hasher, &pp.q);
    for form in [&pp.g, &pp.h, cap_a, cap_b, a1, a2] {
        hash_int(&mut hasher, &form.a);
        hash_int(&mut hasher, &form.b);
    }
    Integer::from_digits(&hasher.finalize(), rug::integer::Order::MsfBe)
}

fn cl_prove_eqdlog(pp: &ClParams, cap_a: &Form, cap_b: &Form, r: &Integer, r_bits: u32) -> ClEqDlogProof {
    let mut rng = fresh_rng();
    let l_bits = r_bits + CL_PROOF_CHALLENGE_BITS + CL_PROOF_STAT_BITS + 2;
    let k = Integer::from(Integer::random_bits(l_bits, &mut rng));
    let a1 = pow_ct(&pp.g, &k, l_bits);
    let a2 = pow_ct(&pp.h, &k, l_bits);
    let c = cl_fs_eqdlog(pp, cap_a, cap_b, &a1, &a2);
    let z = k + Integer::from(&c * r);
    ClEqDlogProof { a1, a2, z }
}

fn cl_verify_eqdlog(pp: &ClParams, cap_a: &Form, cap_b: &Form, proof: &ClEqDlogProof) -> bool {
    if proof.z < 0 {
        return false;
    }
    let c = cl_fs_eqdlog(pp, cap_a, cap_b, &proof.a1, &proof.a2);
    // g^z == a1 * A^c and h^z == a2 * Bb^c
    pow(&pp.g, &proof.z) == compose(&proof.a1, &pow(cap_a, &c))
        && pow(&pp.h, &proof.z) == compose(&proof.a2, &pow(cap_b, &c))
}

/// A tight CL range proof that a puzzle locks a value in [0, B).
#[derive(Clone, Debug)]
pub struct ClRangeProofTight {
    proof_s: ClRangeProof,
    proof_comp: ClRangeProof,
    sum_proof: ClEqDlogProof,
}

/// Lock a value s in [0, B) on the CL path with a tight range proof. Requires
/// B <= q. Panics if s is not in [0, B).
pub fn cl_gen_in_range_tight(pp: &ClParams, s: &Integer, b: &Integer) -> (ClPuzzle, ClRangeProofTight) {
    assert!(*s >= 0 && s < b, "s out of [0, B)");
    assert!(*b <= pp.q, "B must be <= q");
    let l_bits = {
        let n = Integer::from(b - 1u32);
        n.significant_bits()
    };
    // Soundness guard (see cl_verify_range_tight): the complement sum s+(B-1-s)
    // must not wrap F (order q). Both summands are in [0, 2^L), so require
    // 2*(2^L - 1) < q. The verifier enforces this too; assert here so an honest
    // caller that picks B too close to q fails loudly instead of producing a
    // proof the verifier will reject.
    let max_sum = (Integer::from(1) << (l_bits + 1)) - 2u32;
    assert!(max_sum < pp.q, "B too large for q: need 2*(2^ceil_log2(B) - 1) < q");
    let mut rng = fresh_rng();
    let (proof_s, z, r) = build_cl_bit_range(pp, s, l_bits, &mut rng);
    let bm1 = Integer::from(b - 1u32);
    let comp = Integer::from(&bm1 - s);
    let (proof_comp, z_comp, r_comp) = build_cl_bit_range(pp, &comp, l_bits, &mut rng);

    // z * z_comp = (g^R, h^R f^(B-1)); divide out f^(B-1) -> (g^R, h^R), prove R.
    let cap_r = Integer::from(&r + &r_comp);
    let cap_a = compose(&z.u, &z_comp.u);
    let f_bm1 = pow(&pp.f, &bm1);
    let cap_b = compose(&compose(&z.v, &z_comp.v), &f_bm1.inverse());
    let r_size = pp.dk.significant_bits() + l_bits + 1;
    let sum_proof = cl_prove_eqdlog(pp, &cap_a, &cap_b, &cap_r, r_size);
    (z, ClRangeProofTight { proof_s, proof_comp, sum_proof })
}

/// Verify that a CL puzzle z locks a value in [0, B).
pub fn cl_verify_range_tight(pp: &ClParams, z: &ClPuzzle, proof: &ClRangeProofTight, b: &Integer) -> bool {
    // Screen every untrusted form before any composition. `combine_cl_bit_puzzles`
    // is called on `proof.proof_comp.bit_puzzles` below BEFORE `cl_verify_range`
    // would validate them, so without this gate a degenerate complement-bit form
    // divides by zero. Validate both sub-proofs' forms up front.
    if !range_proof_forms_valid(pp, &proof.proof_s) || !range_proof_forms_valid(pp, &proof.proof_comp) {
        return false;
    }
    let l_bits = {
        let n = Integer::from(b - 1u32);
        n.significant_bits()
    };
    // Capacity guard (load-bearing for soundness): the two range sub-proofs put
    // s and (B-1-s) in [0, 2^L), so their sum can reach 2*(2^L - 1). The sum
    // proof only forces s + (B-1-s) = B-1 MOD q (F has order q). If the max sum
    // can reach q, a cheater locks an out-of-range m in [B, q) and sets the
    // complement to (B-1)+q-m so the relation holds via the mod-q wrap, with both
    // m and the complement fitting in L bits. Reject any (B, q) where 2^L can
    // wrap q, i.e. require 2*(2^L - 1) < q.
    let max_sum = (Integer::from(1) << (l_bits + 1)) - 2u32;
    if max_sum >= pp.q {
        return false;
    }
    if !cl_verify_range(pp, z, &proof.proof_s, l_bits) {
        return false;
    }
    let z_comp = combine_cl_bit_puzzles(pp, &proof.proof_comp.bit_puzzles);
    if !cl_verify_range(pp, &z_comp, &proof.proof_comp, l_bits) {
        return false;
    }
    let bm1 = Integer::from(b - 1u32);
    let cap_a = compose(&z.u, &z_comp.u);
    let f_bm1 = pow(&pp.f, &bm1);
    let cap_b = compose(&compose(&z.v, &z_comp.v), &f_bm1.inverse());
    cl_verify_eqdlog(pp, &cap_a, &cap_b, &proof.sum_proof)
}

/// Open a puzzle: T sequential squarings strip the mask, then recover s by the
/// Castagnos-Laguillaumie poly-time discrete log of f^s in F. Returns
/// `Err(MalformedPuzzle)` if v w^{-1} is not in F, which happens iff the puzzle
/// was not honestly formed (the CL scheme has no input-validity proof, so a
/// malicious participant can submit such a puzzle; see SECURITY.md).
pub fn cl_solve(pp: &ClParams, puzzle: &ClPuzzle) -> Result<Integer, ClError> {
    // Structurally validate the untrusted puzzle BEFORE the squaring chain. A
    // degenerate form (e.g. a zero leading coefficient) would divide by zero in
    // `repeated_square` -> `square`, so without this gate the documented
    // "returns Err rather than panicking" contract (SECURITY.md) would be false.
    if !puzzle.u.is_valid(&pp.dq) || !puzzle.v.is_valid(&pp.dq) {
        return Err(ClError::MalformedPuzzle);
    }
    let w = repeated_square(&puzzle.u, pp.t); // = h^r
    let fs = compose(&puzzle.v, &w.inverse()); // = f^s if well-formed
    cl_easy_dl(pp, &fs).ok_or(ClError::MalformedPuzzle)
}

/// Homomorphically combine puzzles: the result locks the sum of the messages mod q.
///
/// Precondition: every input is a well-formed CL puzzle (u = g^r, v = h^r f^s).
/// The CL scheme has no implicit input check, so a single malformed puzzle (a v
/// carrying a residual G-component) makes the aggregate fail to open. This is not
/// silently-wrong (`cl_solve` returns `Err(MalformedPuzzle)`), but it denies the
/// aggregate, so callers must gate inputs through `cl_verify_bit` /
/// `cl_verify_range*` before aggregating (as the `clvote` demo does).
pub fn cl_eval_sum(pp: &ClParams, puzzles: &[ClPuzzle]) -> ClPuzzle {
    assert!(!puzzles.is_empty(), "need at least one puzzle");
    let mut u = puzzles[0].u.clone();
    let mut v = puzzles[0].v.clone();
    for z in &puzzles[1..] {
        u = compose(&u, &z.u);
        v = compose(&v, &z.v);
    }
    let _ = pp;
    ClPuzzle { u, v }
}

/// Canonical key for a reduced form (a, b uniquely identify the class).
#[cfg(test)]
fn form_key(f: &Form) -> String {
    format!("{},{}", f.a, f.b)
}

/// A 2x2 integer matrix, for tracking the reduction transform.
struct Mat2 {
    m00: Integer,
    m01: Integer,
    m10: Integer,
    m11: Integer,
}

impl Mat2 {
    fn identity() -> Mat2 {
        Mat2 { m00: Integer::from(1), m01: Integer::from(0), m10: Integer::from(0), m11: Integer::from(1) }
    }
    /// self * other.
    fn mul(&self, o: &Mat2) -> Mat2 {
        Mat2 {
            m00: Integer::from(&self.m00 * &o.m00) + Integer::from(&self.m01 * &o.m10),
            m01: Integer::from(&self.m00 * &o.m01) + Integer::from(&self.m01 * &o.m11),
            m10: Integer::from(&self.m10 * &o.m00) + Integer::from(&self.m11 * &o.m10),
            m11: Integer::from(&self.m10 * &o.m01) + Integer::from(&self.m11 * &o.m11),
        }
    }
}

/// Reduce a positive-definite form, returning the reduced form and the
/// accumulated SL2(Z) transform M (the substitution applied to the variables).
fn reduce_with_transform(mut a: Integer, mut b: Integer, mut c: Integer) -> (Form, Mat2) {
    let mut m = Mat2::identity();
    // normalize: bring b into (-a, a]
    let normalize = |a: &mut Integer, b: &mut Integer, c: &mut Integer, m: &mut Mat2| {
        let two_a = Integer::from(&*a * 2);
        let r = fdiv(&Integer::from(&*a - &*b), &two_a);
        // c' = a r^2 + b r + c ; b' = b + 2 r a
        *c = (&*a * Integer::from(r.square_ref())) + Integer::from(&*b * &r) + &*c;
        *b = &*b + Integer::from(2 * &r) * &*a;
        let t = Mat2 { m00: Integer::from(1), m01: r, m10: Integer::from(0), m11: Integer::from(1) };
        *m = m.mul(&t);
    };
    normalize(&mut a, &mut b, &mut c, &mut m);
    loop {
        if a < c {
            break;
        }
        if a == c {
            if b < 0 {
                // apply the sign flip to the transform; b itself is not needed again
                let flip = Mat2 { m00: Integer::from(1), m01: Integer::from(0), m10: Integer::from(0), m11: Integer::from(-1) };
                m = m.mul(&flip);
            }
            break;
        }
        // rho: (a,b,c) -> (c,-b,a)
        let na = c.clone();
        let nb = Integer::from(-&b);
        let nc = a.clone();
        a = na;
        b = nb;
        c = nc;
        let s = Mat2 { m00: Integer::from(0), m01: Integer::from(-1), m10: Integer::from(1), m11: Integer::from(0) };
        m = m.mul(&s);
        normalize(&mut a, &mut b, &mut c, &mut m);
    }
    (Form { a, b, c }, m)
}

/// Error opening a CL puzzle: the recovered element was not in the subgroup F,
/// which means the puzzle was malformed (not of the form u = g^r, v = h^r f^s).
#[derive(Clone, Debug, PartialEq, Eq)]
pub enum ClError {
    MalformedPuzzle,
}

/// Lift a form (a, b) of disc Delta_q to disc Delta_K (requires gcd(a, q) = 1):
/// b_K = b q^{-1} mod 2a with the parity making b_K^2 = Delta_K mod 4a. Returns
/// None for inputs that are not valid F elements (defensive against malformed
/// puzzles, which is possible since the CL scheme has no input-validity proof).
fn lift_to_dk(a: &Integer, b: &Integer, dk: &Integer, q: &Integer) -> Option<(Integer, Integer)> {
    let two_a = Integer::from(a * 2);
    let qi = q.clone().invert(&two_a).ok()?; // gcd(q, 2a) != 1 -> not a valid F element
    let bk0 = posmod(&Integer::from(b * &qi), &two_a);
    let four_a = Integer::from(a * 4);
    for k in [0i32, -2, 2, -4, 4] {
        let cand = &bk0 + Integer::from(k) * a;
        if ((Integer::from(cand.square_ref()) - dk) % &four_a) == 0 {
            return Some((a.clone(), cand));
        }
    }
    None
}

/// The un-calibrated F-log ratio of a form x: read the principal-ideal generator
/// alpha = (P + R sqrt(Delta_K)) from the reduction transform of x's lift, and
/// return (R / (2P + R)) mod q. None if x is not a valid F element. The true
/// discrete log is this ratio divided by the ratio of f (calibration).
fn raw_ratio(pp: &ClParams, x: &Form) -> Option<Integer> {
    // Representative with gcd(a, q) = 1 (a primitive F-form has a or c coprime to q).
    let (a, b) = if Integer::from(&x.a % &pp.q) == 0 {
        (x.c.clone(), Integer::from(-&x.b))
    } else {
        (x.a.clone(), x.b.clone())
    };
    let (a, bk) = lift_to_dk(&a, &b, &pp.dk, &pp.q)?;
    let ck = (Integer::from(bk.square_ref()) - &pp.dk) / Integer::from(&a * 4);
    let (reduced, m) = reduce_with_transform(a, bk, ck);
    // Membership test: x is in F iff its lift to the maximal order is PRINCIPAL,
    // i.e. the reduced form is the identity of Cl(Delta_K). A malformed puzzle
    // (whose v has a residual G-component) lifts to a non-principal class and is
    // rejected here, so cl_solve returns MalformedPuzzle instead of garbage.
    if reduced != Form::identity(&pp.dk) {
        return None;
    }
    // M^{-1} column 0 = (M.m11, -M.m10) = (P, R) with alpha = P + R*omega.
    let cap_p = m.m11;
    let cap_r = Integer::from(-&m.m10);
    let x_coord = Integer::from(&cap_p * 2) + &cap_r; // 2P + R
    let y_coord = cap_r;
    let xinv = posmod(&x_coord, &pp.q).invert(&pp.q).ok()?; // not invertible -> not in F
    Some(posmod(&Integer::from(&y_coord * &xinv), &pp.q))
}

/// Discrete log of x in F = <f> (order q), by the Castagnos-Laguillaumie easy-DL:
/// poly-time in log q (one lift and one reduction), no square-root cost. Removes
/// the q-size bound that baby-step-giant-step imposes. Returns None if x is not in
/// F (a malformed puzzle); honest puzzles always yield Some.
fn cl_easy_dl(pp: &ClParams, x: &Form) -> Option<Integer> {
    if x.is_identity() {
        return Some(Integer::from(0));
    }
    let rf = raw_ratio(pp, &pp.f)?; // calibration: f has log 1 (always valid)
    let rx = raw_ratio(pp, x)?;
    let rf_inv = rf.invert(&pp.q).ok()?;
    Some(posmod(&Integer::from(&rx * &rf_inv), &pp.q))
}

/// Discrete log of x in F = <f> (order q), by baby-step-giant-step. Generic
/// O(sqrt q) method, kept as an independent cross-check of `cl_easy_dl` in tests.
#[cfg(test)]
fn dlog_in_f(pp: &ClParams, x: &Form) -> Integer {
    let t = Integer::from(pp.q.sqrt_ref()) + 1u32; // ceil(sqrt(q)) bound
    let steps = t.to_u64().expect("q too large for BSGS");

    // Baby steps: table[f^j] = j for j in 0..t.
    let mut table: HashMap<String, u64> = HashMap::with_capacity(steps as usize);
    let mut cur = Form::identity(&pp.dq);
    for j in 0..steps {
        table.insert(form_key(&cur), j);
        cur = compose(&cur, &pp.f);
    }

    // Giant steps: multiply x by f^{-t} repeatedly.
    let factor = pow(&pp.f, &t).inverse();
    let mut gamma = x.clone();
    for i in 0..=steps {
        if let Some(&j) = table.get(&form_key(&gamma)) {
            return (Integer::from(i) * &t + j) % &pp.q;
        }
        gamma = compose(&gamma, &factor);
    }
    panic!("discrete log not found in F (not a valid F element?)");
}

#[cfg(test)]
mod tests {
    use super::*;

    // A tiny known class group: Delta = -23 has class number 3, generated by
    // g = (2, 1, 3) with g^3 = identity and g^2 = g^{-1}.
    fn d23() -> (Integer, Form) {
        let disc = Integer::from(-23);
        let g = Form { a: Integer::from(2), b: Integer::from(1), c: Integer::from(3) };
        assert_eq!(g.discriminant(), disc);
        (disc, g)
    }

    #[test]
    fn known_group_d23() {
        let (disc, g) = d23();
        let id = Form::identity(&disc);
        assert_eq!(id, Form { a: Integer::from(1), b: Integer::from(1), c: Integer::from(6) });
        // g^2 = g^{-1}, g^3 = identity, g != identity.
        let g2 = square(&g);
        assert_eq!(g2, g.inverse());
        assert_ne!(g, id);
        let g3 = compose(&g2, &g);
        assert_eq!(g3, id);
        // square matches compose-with-self.
        assert_eq!(square(&g), compose(&g, &g));
    }

    #[test]
    fn reduce_is_idempotent_and_disc_invariant() {
        let disc = transparent_discriminant(128);
        let g = generator(&disc);
        let mut f = g.clone();
        for _ in 0..20 {
            f = square(&f);
            assert_eq!(f.discriminant(), disc, "discriminant changed");
            assert_eq!(reduce(f.clone()), f, "reduce not idempotent");
            assert!(f.a > 0);
        }
    }

    #[test]
    fn group_axioms_on_random_elements() {
        let disc = transparent_discriminant(160);
        let g = generator(&disc);
        let id = Form::identity(&disc);
        // build a few distinct elements via exponentiation
        let elems: Vec<Form> = (1u64..=6).map(|k| pow(&g, &Integer::from(k * 7 + 1))).collect();
        for x in &elems {
            // identity
            assert_eq!(compose(x, &id), *x);
            assert_eq!(compose(&id, x), *x);
            // inverse
            assert_eq!(compose(x, &x.inverse()), id);
            // square == compose self
            assert_eq!(square(x), compose(x, x));
            for y in &elems {
                // commutativity
                assert_eq!(compose(x, y), compose(y, x));
                for z in &elems {
                    // associativity
                    assert_eq!(
                        compose(&compose(x, y), z),
                        compose(x, &compose(y, z)),
                        "composition not associative"
                    );
                }
            }
        }
    }

    #[test]
    fn pow_is_additive_and_matches_repeated_square() {
        let disc = transparent_discriminant(160);
        let g = generator(&disc);
        // g^x * g^y == g^(x+y)
        for (x, y) in [(3u64, 5), (10, 7), (100, 1), (0, 9)] {
            let lhs = compose(&pow(&g, &Integer::from(x)), &pow(&g, &Integer::from(y)));
            let rhs = pow(&g, &Integer::from(x + y));
            assert_eq!(lhs, rhs);
        }
        // repeated_square(g, k) == g^(2^k)
        for k in 0u64..12 {
            let lhs = repeated_square(&g, k);
            let rhs = pow(&g, &(Integer::from(1) << k as u32));
            assert_eq!(lhs, rhs, "repeated_square disagrees with pow at k={k}");
        }
    }

    #[test]
    fn pow_ct_matches_pow() {
        // The constant-width Montgomery ladder computes the same result as
        // square-and-multiply, for exponents of varying Hamming weight and for
        // widths larger than the exponent (leading-zero padding).
        let disc = transparent_discriminant(160);
        let g = generator(&disc);
        for e in [0u64, 1, 2, 7, 8, 255, 1024, 65535, 1_000_003] {
            let exp = Integer::from(e);
            let want = pow(&g, &exp);
            for width in [exp.significant_bits().max(1), 32, 64] {
                assert_eq!(pow_ct(&g, &exp, width), want, "pow_ct wrong at e={e}, width={width}");
            }
        }
    }

    #[test]
    fn wesolowski_poe_round_trip_and_rejects_forgery() {
        let disc = transparent_discriminant(160);
        let g = generator(&disc);
        let t = 1u64 << 10;
        let h = repeated_square(&g, t); // h = g^(2^t)

        // Honest proof verifies.
        let proof = poe_prove(&g, &h, t);
        assert!(poe_verify(&g, &h, t, &proof), "honest PoE rejected");

        // Wrong claimed output is rejected (challenge binds h).
        let wrong_h = compose(&h, &g);
        assert!(!poe_verify(&g, &wrong_h, t, &proof), "PoE accepted wrong h");

        // Tampered proof is rejected.
        let tampered = PoE { pi: compose(&proof.pi, &g) };
        assert!(!poe_verify(&g, &h, t, &tampered), "PoE accepted tampered proof");

        // Wrong exponent t is rejected (challenge binds t).
        assert!(!poe_verify(&g, &h, t + 1, &proof), "PoE accepted wrong t");
    }

    #[test]
    fn timelock_round_trips_no_trapdoor() {
        // Small params for a fast test. Setup itself does T squarings publicly.
        let params = cg_setup(160, 1 << 8);
        let msg = b"to the future!!!";
        let puzzle = cg_lock(&params, msg);
        let recovered = cg_solve(&params, &puzzle);
        assert_eq!(&recovered, msg, "time-lock did not round-trip");
    }

    #[test]
    fn cl_transparent_homomorphic_round_trip_and_sum() {
        // Small q and Delta_K for a fast test. q ~ 13 bits keeps BSGS tiny.
        let pp = cl_setup(13, 64, 1 << 6);

        // f generates F of order exactly q.
        assert_eq!(pow(&pp.f, &pp.q), Form::identity(&pp.dq));
        assert_ne!(pp.f, Form::identity(&pp.dq));

        // Round trip across the message range.
        let qm1 = Integer::from(&pp.q - 1);
        for s in [Integer::from(0), Integer::from(1), Integer::from(42), qm1.clone()] {
            let z = cl_lock(&pp, &s);
            assert_eq!(cl_solve(&pp, &z).unwrap(), s, "CL round trip failed for s={s}");
        }

        // Additive homomorphism: solving the combined puzzle yields the sum mod q.
        let vals = [Integer::from(7), Integer::from(11), Integer::from(100), Integer::from(3)];
        let puzzles: Vec<ClPuzzle> = vals.iter().map(|v| cl_lock(&pp, v)).collect();
        let combined = cl_eval_sum(&pp, &puzzles);
        let got = cl_solve(&pp, &combined).unwrap();
        let want = vals.iter().sum::<Integer>() % &pp.q;
        assert_eq!(got, want, "CL additive homomorphism failed");
    }

    #[test]
    fn cl_ballot_proof_accepts_valid_and_rejects_invalid() {
        let pp = cl_setup(8, 64, 1);

        // Valid 0/1 ballots verify.
        for s in [0u8, 1u8] {
            let (z, proof) = cl_gen_ballot(&pp, s);
            assert!(cl_verify_bit(&pp, &z, &proof), "valid CL ballot {s} rejected");
        }

        let mut rng = fresh_rng();
        // A puzzle that locks a non-bit (2, 7) cannot be proven as a bit, even by
        // a prover who knows r and lies about which branch is real.
        for bad in [2u32, 7, 1000] {
            let r = cl_sample_r(&pp, &mut rng);
            let z = cl_lock_with_randomness(&pp, &Integer::from(bad), &r);
            for claimed in [0u8, 1u8] {
                let forged = cl_prove_bit(&pp, &z, &r, claimed);
                assert!(!cl_verify_bit(&pp, &z, &forged), "non-bit {bad} accepted (branch {claimed})");
            }
        }

        // Wrong randomness fails (the g-equation ties z to the real r in u = g^r).
        let r = cl_sample_r(&pp, &mut rng);
        let z = cl_lock_with_randomness(&pp, &Integer::from(1), &r);
        let wrong = cl_sample_r(&pp, &mut rng);
        assert!(!cl_verify_bit(&pp, &z, &cl_prove_bit(&pp, &z, &wrong, 1)));

        // Tampering and rebinding are rejected.
        let (z, proof) = cl_gen_ballot(&pp, 1);
        let mut t = proof.clone();
        t.z[0] += 1;
        assert!(!cl_verify_bit(&pp, &z, &t), "tampered response accepted");
        let mut t = proof.clone();
        t.a1[1] = compose(&t.a1[1], &pp.g);
        assert!(!cl_verify_bit(&pp, &z, &t), "tampered commitment accepted");
        let mut t = proof.clone();
        t.c[0] += 1;
        assert!(!cl_verify_bit(&pp, &z, &t), "tampered challenge accepted");
        let (z2, _p2) = cl_gen_ballot(&pp, 0);
        assert!(!cl_verify_bit(&pp, &z2, &proof), "proof verified against wrong puzzle");
    }

    #[test]
    fn cl_range_proof_accepts_and_solves() {
        let pp = cl_setup(10, 48, 1); // q ~ 10-bit, > 2^6
        let l = 6u32;
        for s_val in [0u32, 1, 13, 42, 63] {
            let s = Integer::from(s_val);
            let (z, proof) = cl_gen_in_range_proved(&pp, &s, l);
            assert!(cl_verify_range(&pp, &z, &proof, l), "valid CL range rejected (s={s_val})");
            assert_eq!(cl_solve(&pp, &z).unwrap(), s, "CL combined puzzle solved wrong");
        }
        // Tampering and wrong bound are rejected.
        let (z, proof) = cl_gen_in_range_proved(&pp, &Integer::from(42), l);
        let mut t = proof.clone();
        t.bit_puzzles[0] = cl_lock(&pp, &Integer::from(2));
        assert!(!cl_verify_range(&pp, &z, &t, l), "tampered CL bit puzzle accepted");
        assert!(!cl_verify_range(&pp, &z, &proof, l + 1), "wrong l_bits accepted");
    }

    #[test]
    fn cl_tight_range_accepts_and_rejects() {
        let pp = cl_setup(10, 48, 1); // q ~ 10-bit, B = 50 <= q
        let b = Integer::from(50u32); // tight, non-power-of-two
        for s_val in [0u32, 1, 25, 49] {
            let s = Integer::from(s_val);
            let (z, proof) = cl_gen_in_range_tight(&pp, &s, &b);
            assert!(cl_verify_range_tight(&pp, &z, &proof, &b), "valid CL tight rejected (s={s_val})");
            assert_eq!(cl_solve(&pp, &z).unwrap(), s, "CL tight puzzle solved wrong");
        }
        // Out-of-range value (60 >= 50, fits in 6 bits): hand-built cheat rejected.
        let l = { let n = Integer::from(&b - 1u32); n.significant_bits() };
        let mut rng = fresh_rng();
        let (proof_s, z, r) = build_cl_bit_range(&pp, &Integer::from(60u32), l, &mut rng);
        let bm1 = Integer::from(&b - 1u32);
        let two_l = Integer::from(1) << l;
        let comp = ((Integer::from(&bm1 - 60u32) % &two_l) + &two_l) % &two_l;
        let (proof_comp, z_comp, r_comp) = build_cl_bit_range(&pp, &comp, l, &mut rng);
        let cap_r = Integer::from(&r + &r_comp);
        let cap_a = compose(&z.u, &z_comp.u);
        let cap_b = compose(&compose(&z.v, &z_comp.v), &pow(&pp.f, &bm1).inverse());
        let r_size = pp.dk.significant_bits() + l + 1;
        let sum_proof = cl_prove_eqdlog(&pp, &cap_a, &cap_b, &cap_r, r_size);
        let cheat = ClRangeProofTight { proof_s, proof_comp, sum_proof };
        assert!(!cl_verify_range_tight(&pp, &z, &cheat, &b), "out-of-range CL value accepted");
    }

    #[test]
    fn cl_ballot_proof_is_witness_indistinguishable() {
        // Regression: the real-branch response must not be systematically larger
        // than the simulated one (the top-bit-forcing ZK bug, but in the CL proof).
        // Small params + many samples: false-failure rate ~2^-SAMPLES (negligible);
        // the bug (forced top bit) would make every sample land in the top half.
        const SAMPLES: usize = 48;
        let pp = cl_setup(8, 48, 1);
        let l_bits = pp.dk.significant_bits() + CL_PROOF_CHALLENGE_BITS + CL_PROOF_STAT_BITS;
        for s_bit in [0u8, 1u8] {
            let real = s_bit as usize;
            let mut saw_low_half = false;
            for _ in 0..SAMPLES {
                let (_z, proof) = cl_gen_ballot(&pp, s_bit);
                if proof.z[real].significant_bits() < l_bits {
                    saw_low_half = true;
                    break;
                }
            }
            assert!(saw_low_half, "CL real-branch response always in top half: ZK leak (bit {s_bit})");
        }
    }

    #[test]
    fn cl_tight_range_rejects_mod_q_wrap_cheat() {
        // Regression for the soundness guard: when 2^ceil_log2(B) > q, a cheater
        // can lock an out-of-range m in [B, q) and forge a tight [0, B) proof via
        // the mod-q wrap (m + ((B-1)+q-m) = B-1+q = B-1 mod q, both < q < 2^L).
        // The capacity guard in cl_verify_range_tight must reject it.
        let pp = cl_setup(8, 80, 1);
        let q = pp.q.to_u64().unwrap();
        let b = Integer::from(q - 1); // largest B the old assert (B <= q) allowed
        let l = { let n = Integer::from(&b - 1u32); n.significant_bits() };
        let two_l = Integer::from(1u32) << l;
        assert!(two_l > pp.q, "probe precondition: need 2^L > q (q={q})");

        let m = Integer::from(q - 1); // out of range [0, B) since m == B
        let bm1 = Integer::from(&b - 1u32);
        let cprime = Integer::from(&bm1 + &pp.q) - &m; // (B-1)+q-m, in [0, q) < 2^L

        let mut rng = fresh_rng();
        let (proof_s, z, r) = build_cl_bit_range(&pp, &m, l, &mut rng);
        let (proof_comp, z_comp, r_comp) = build_cl_bit_range(&pp, &cprime, l, &mut rng);
        let cap_r = Integer::from(&r + &r_comp);
        let cap_a = compose(&z.u, &z_comp.u);
        let cap_b = compose(&compose(&z.v, &z_comp.v), &pow(&pp.f, &bm1).inverse());
        let r_size = pp.dk.significant_bits() + l + 1;
        let sum_proof = cl_prove_eqdlog(&pp, &cap_a, &cap_b, &cap_r, r_size);
        let cheat = ClRangeProofTight { proof_s, proof_comp, sum_proof };

        // The puzzle genuinely opens to an out-of-range value, and the guard rejects.
        assert!(cl_solve(&pp, &z).unwrap() >= b, "test setup: z should open out of range");
        assert!(
            !cl_verify_range_tight(&pp, &z, &cheat, &b),
            "SOUNDNESS: mod-q wrap cheat accepted by tight range proof"
        );
    }

    #[test]
    fn cl_easy_dl_matches_bsgs_and_is_correct() {
        // The poly-time CL easy-DL agrees with brute-force BSGS on every element
        // of F, and recovers the exponent f^m -> m.
        let pp = cl_setup(12, 80, 1);
        let q_u64 = pp.q.to_u64().unwrap();
        for m in 0..q_u64.min(400) {
            let fm = pow(&pp.f, &Integer::from(m));
            let easy = cl_easy_dl(&pp, &fm).unwrap();
            let bsgs = dlog_in_f(&pp, &fm);
            assert_eq!(easy, Integer::from(m), "easy-DL wrong at m={m}");
            assert_eq!(easy, bsgs, "easy-DL disagrees with BSGS at m={m}");
        }
    }

    #[test]
    fn cl_homomorphism_wraps_mod_q() {
        // A sum exceeding q wraps mod q (the message space), as expected.
        let pp = cl_setup(11, 64, 1 << 5);
        let a = Integer::from(&pp.q - 2);
        let b = Integer::from(5);
        let za = cl_lock(&pp, &a);
        let zb = cl_lock(&pp, &b);
        let got = cl_solve(&pp, &cl_eval_sum(&pp, &[za, zb])).unwrap();
        assert_eq!(got, Integer::from(&a + &b) % &pp.q);
    }

    #[test]
    fn cl_solve_rejects_malformed_puzzle_without_panic() {
        // A malicious puzzle whose v carries a residual G-component is detected
        // (lift is non-principal) and returns Err, never panics or returns garbage.
        let pp = cl_setup(10, 64, 1);
        let honest = cl_lock(&pp, &Integer::from(3));
        assert_eq!(cl_solve(&pp, &honest).unwrap(), 3);

        for s in 0..20u32 {
            let z = cl_lock(&pp, &Integer::from(s));
            let malformed = ClPuzzle { u: z.u.clone(), v: compose(&z.v, &pp.g) };
            assert_eq!(
                cl_solve(&pp, &malformed),
                Err(ClError::MalformedPuzzle),
                "malformed puzzle not rejected (s={s})"
            );
        }
    }

    #[test]
    fn cl_easy_dl_correct_at_large_q() {
        // The easy-DL is poly-time, so it works at q far beyond BSGS range. Check
        // exponents across the range at a ~48-bit q (BSGS would need ~2^24 steps).
        let pp = cl_setup(48, 128, 1);
        let q = pp.q.clone();
        let probes = [
            Integer::from(0),
            Integer::from(1),
            Integer::from(2),
            Integer::from(123_456_789u64),
            Integer::from(&q / 2),
            Integer::from(&q - 1),
        ];
        for m in probes {
            let fm = pow(&pp.f, &m);
            assert_eq!(cl_easy_dl(&pp, &fm).unwrap(), m, "easy-DL wrong at large q");
        }
    }

    /// A structurally invalid form: zero leading coefficient. Feeding it to the
    /// form arithmetic divides by zero; every public entry point must screen it.
    fn degenerate_form() -> Form {
        Form { a: Integer::from(0), b: Integer::from(1), c: Integer::from(1) }
    }

    /// A well-formed reduced form, but of a DIFFERENT (foreign) discriminant than
    /// the scheme's. Composing it against scheme forms is silently wrong, so it
    /// must be rejected, not mixed in.
    fn foreign_form() -> Form {
        // disc = 1 - 24 = -23, a genuine positive-definite form, but not dq.
        Form { a: Integer::from(2), b: Integer::from(1), c: Integer::from(3) }
    }

    #[test]
    fn is_valid_screens_degenerate_and_foreign_forms() {
        let pp = cl_setup(8, 64, 1);
        assert!(pp.f.is_valid(&pp.dq), "honest f must be valid");
        assert!(pp.g.is_valid(&pp.dq), "honest g must be valid");
        assert!(!degenerate_form().is_valid(&pp.dq), "a=0 must be rejected");
        assert!(!foreign_form().is_valid(&pp.dq), "wrong discriminant must be rejected");
        // A negative leading coefficient can still match a negative discriminant,
        // and must be rejected (it would loop reduce); check the gate catches it.
        let neg = Form { a: Integer::from(-1), b: Integer::from(1), c: Integer::from(-1) };
        assert_eq!(neg.discriminant(), Integer::from(-3));
        assert!(!neg.is_valid(&Integer::from(-3)), "negative a must be rejected");
    }

    #[test]
    fn cl_solve_returns_err_not_panic_on_malformed_form() {
        // SECURITY.md contract: a malformed puzzle yields Err, never a panic.
        let pp = cl_setup(8, 64, 4);
        for bad in [
            ClPuzzle { u: degenerate_form(), v: pp.f.clone() },
            ClPuzzle { u: pp.g.clone(), v: degenerate_form() },
            ClPuzzle { u: foreign_form(), v: pp.f.clone() },
        ] {
            assert_eq!(cl_solve(&pp, &bad), Err(ClError::MalformedPuzzle));
        }
    }

    #[test]
    fn cl_verify_bit_returns_false_not_panic_on_malformed_puzzle() {
        // An honest proof reused against a malformed puzzle: the verifier must
        // reject (false), not divide by zero in the branch-target composition.
        let pp = cl_setup(8, 64, 1);
        let (_z, proof) = cl_gen_ballot(&pp, 1);
        for bad in [
            ClPuzzle { u: degenerate_form(), v: pp.f.clone() },
            ClPuzzle { u: pp.g.clone(), v: degenerate_form() },
            ClPuzzle { u: foreign_form(), v: pp.f.clone() },
        ] {
            assert!(!cl_verify_bit(&pp, &bad, &proof));
        }
    }

    #[test]
    fn cl_verify_range_tight_rejects_degenerate_complement_bit() {
        // Regression for the verify-before-combine ordering: a degenerate form
        // planted in the complement bit-puzzles is composed by
        // combine_cl_bit_puzzles BEFORE the per-bit checks. The up-front gate
        // must reject it (false), not panic.
        let pp = cl_setup(10, 48, 1);
        let b = Integer::from(50u32);
        let (z, mut proof) = cl_gen_in_range_tight(&pp, &Integer::from(25), &b);
        assert!(cl_verify_range_tight(&pp, &z, &proof, &b), "honest tight proof must pass");
        // Plant a degenerate form in the complement decomposition.
        proof.proof_comp.bit_puzzles[0].u = degenerate_form();
        assert!(!cl_verify_range_tight(&pp, &z, &proof, &b));
        // And in the primary decomposition.
        let (z2, mut proof2) = cl_gen_in_range_tight(&pp, &Integer::from(25), &b);
        proof2.proof_s.bit_puzzles[1].v = degenerate_form();
        assert!(!cl_verify_range_tight(&pp, &z2, &proof2, &b));
    }

    #[test]
    fn cl_verify_range_rejects_degenerate_bit_puzzle() {
        let pp = cl_setup(10, 48, 1);
        let l = 6u32;
        let (z, mut proof) = cl_gen_in_range_proved(&pp, &Integer::from(42), l);
        assert!(cl_verify_range(&pp, &z, &proof, l));
        proof.bit_puzzles[2].u = degenerate_form();
        assert!(!cl_verify_range(&pp, &z, &proof, l));
    }

    #[test]
    fn poe_verify_returns_false_not_panic_on_malformed_forms() {
        let disc = transparent_discriminant(160);
        let g = generator(&disc);
        let t = 1u64 << 8;
        let h = repeated_square(&g, t);
        let proof = poe_prove(&g, &h, t);
        assert!(poe_verify(&g, &h, t, &proof), "honest PoE must pass");
        // Degenerate / foreign forms in any position must be rejected, not panic.
        assert!(!poe_verify(&degenerate_form(), &h, t, &proof));
        assert!(!poe_verify(&g, &degenerate_form(), t, &proof));
        assert!(!poe_verify(&g, &h, t, &PoE { pi: degenerate_form() }));
        assert!(!poe_verify(&g, &foreign_form(), t, &proof));
        assert!(!poe_verify(&g, &h, t, &PoE { pi: foreign_form() }));
    }

    #[test]
    fn lock_uses_h_solve_uses_squaring_asymmetry() {
        // Lock fast via h^r, solve slow via u^(2^T): for the SAME r they agree.
        // We check the algebra directly (h^r == repeated_square(g^r, T)).
        let params = cg_setup(160, 1 << 6);
        let r = Integer::from(123_456_789u64);
        let u = pow(&params.g, &r); // = g^r
        let locker_y = pow(&params.h, &r); // = (g^(2^T))^r, the fast path
        let solver_y = repeated_square(&u, params.t); // = (g^r)^(2^T), the slow path
        assert_eq!(locker_y, solver_y, "lock/solve asymmetry broken");
    }
}
