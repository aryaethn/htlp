#!/usr/bin/env python3
"""Independent oracle for the linearly homomorphic time-lock puzzle (LHTLP).

Faithful to Malavolta and Thyagarajan, "Homomorphic Time-Lock Puzzles and
Applications," CRYPTO 2019, Section 4.1 (Paillier-style additive scheme).
This is a reference cross-check for src/lib.rs: it re-derives the same
construction in plain Python (arbitrary-precision ints) so the Rust code can be
validated against an independent implementation, and so the load-bearing
identities are checked numerically.

RESEARCH PROOF-OF-CONCEPT. The modulus is generated locally with a known
factorization, so the trapdoor is held here on purpose (it is the fast oracle).
Not secure for any real use.

Run: python3 tools/lhtlp_oracle.py
"""

import random


# ---------------------------------------------------------------------------
# Number theory helpers (deterministic, seedable, no external deps)
# ---------------------------------------------------------------------------

def is_probable_prime(n, rng, rounds=40):
    """Miller-Rabin with `rounds` random witnesses."""
    if n < 2:
        return False
    for p in (2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37):
        if n % p == 0:
            return n == p
    d = n - 1
    r = 0
    while d % 2 == 0:
        d //= 2
        r += 1
    for _ in range(rounds):
        a = rng.randrange(2, n - 1)
        x = pow(a, d, n)
        if x == 1 or x == n - 1:
            continue
        for _ in range(r - 1):
            x = pow(x, 2, n)
            if x == n - 1:
                break
        else:
            return False
    return True


def gen_safe_prime(bits, rng):
    """Safe prime p = 2*p' + 1 with p' also prime, of `bits` bits."""
    while True:
        p_prime = rng.getrandbits(bits - 1) | (1 << (bits - 2)) | 1
        if not is_probable_prime(p_prime, rng):
            continue
        p = 2 * p_prime + 1
        if is_probable_prime(p, rng):
            return p


def sample_unit(n, rng):
    """Uniform element of Z_n^* (coprime to n), > 1."""
    from math import gcd
    while True:
        x = rng.randrange(2, n)
        if gcd(x, n) == 1:
            return x


# ---------------------------------------------------------------------------
# LHTLP scheme (MT19 Section 4.1)
# ---------------------------------------------------------------------------

class PublicParams:
    def __init__(self, t, n, g, h):
        self.t = t
        self.n = n
        self.n2 = n * n
        self.g = g
        self.h = h


def setup(modulus_bits, t, rng):
    """PSetup -> (pp, phi). phi is the trapdoor, kept here for the fast oracle."""
    prime_bits = modulus_bits // 2
    p = gen_safe_prime(prime_bits, rng)
    q = gen_safe_prime(prime_bits, rng)
    while q == p:
        q = gen_safe_prime(prime_bits, rng)
    n = p * q
    phi = (p - 1) * (q - 1)
    g = sample_unit(n, rng)
    # h = g^(2^t) mod N, computed fast with the trapdoor: e = 2^t mod phi.
    e = pow(2, t, phi)
    h = pow(g, e, n)
    return PublicParams(t, n, g, h), phi


def gen(pp, s, rng):
    """PGen(pp, s) -> (u, v), locking message s in Z_N."""
    r = rng.randrange(1, pp.n2)
    u = pow(pp.g, r, pp.n)
    enc = (1 + s * pp.n) % pp.n2            # (1+N)^s mod N^2 = 1 + sN
    hr = pow(pp.h, r * pp.n, pp.n2)         # h^(rN) mod N^2
    v = (hr * enc) % pp.n2
    return (u, v)


def _extract(pp, v, w):
    """Given w = u^(2^T) mod N, recover s from v."""
    denom = pow(w, pp.n, pp.n2)             # w^N mod N^2 == h^(rN) mod N^2
    denom_inv = pow(denom, -1, pp.n2)
    t = (v * denom_inv) % pp.n2             # == (1+N)^s mod N^2
    l = (t - 1) // pp.n                     # L(t) = (t-1)/N over the integers
    return l % pp.n


def solve(pp, z):
    """PSolve: T sequential squarings. The slow path."""
    u, v = z
    w = u
    for _ in range(pp.t):                   # genuinely sequential: w_{i+1} = w_i^2 mod N
        w = (w * w) % pp.n
    return _extract(pp, v, w)


def solve_with_trapdoor(pp, phi, z):
    """Fast oracle: skip the T squarings via e = 2^T mod phi(N)."""
    u, v = z
    e = pow(2, pp.t, phi)
    w = pow(u, e, pp.n)
    return _extract(pp, v, w)


def eval_sum(pp, puzzles):
    """PEval additive: componentwise product -> puzzle of the sum (mod N)."""
    assert puzzles, "need at least one puzzle"
    u, v = 1, 1
    for (ui, vi) in puzzles:
        u = (u * ui) % pp.n
        v = (v * vi) % pp.n2
    return (u, v)


# ---------------------------------------------------------------------------
# Checks
# ---------------------------------------------------------------------------

def check_paillier_lemma(rng, trials=200):
    """a == b (mod N)  =>  a^N == b^N (mod N^2).

    This is *why* the solver only needs w mod N: w == h^r (mod N) is enough for
    w^N == h^(rN) (mod N^2), which is what _extract divides out. If this lemma
    failed, the slow path (which only ever knows w mod N) could not recover s.
    """
    for _ in range(trials):
        bits = rng.choice([16, 24, 32])
        n = rng.getrandbits(bits) | 1
        if n < 3:
            continue
        n2 = n * n
        b = rng.randrange(0, n)
        k = rng.randrange(0, 50)
        a = b + k * n                       # a == b (mod N) by construction
        if pow(a, n, n2) != pow(b, n, n2):
            return False
    return True


def main():
    rng = random.Random(20260617)          # fixed seed: reproducible reference vector

    print("LHTLP oracle (MT19 Sec 4.1) -- independent cross-check for src/lib.rs")
    print("=" * 70)

    # 1. Paillier lemma underpinning the whole scheme.
    ok = check_paillier_lemma(rng)
    print(f"[1] Paillier lemma a=b mod N => a^N=b^N mod N^2 : {'PASS' if ok else 'FAIL'}")
    assert ok

    # 2. Small deterministic instance -> reference vector.
    modulus_bits = 256                      # tiny, for a fast deterministic vector
    t = 1 << 10                             # 1024 squarings
    pp, phi = setup(modulus_bits, t, rng)
    print(f"[2] setup: |N|={pp.n.bit_length()} bits, T=2^{t.bit_length()-1}")

    # 3. Round-trip: slow solve == trapdoor solve == plaintext.
    s = 42
    z = gen(pp, s, rng)
    slow = solve(pp, z)
    fast = solve_with_trapdoor(pp, phi, z)
    print(f"[3] round-trip s={s}: slow={slow}, trapdoor={fast} : "
          f"{'PASS' if slow == s == fast else 'FAIL'}")
    assert slow == s == fast

    # 4. Additive homomorphism across randomized batches and N.
    all_ok = True
    for n_inputs in (5, 10, 50):
        for _ in range(20):
            vals = [rng.randrange(0, 1000) for _ in range(n_inputs)]
            # keep the true sum below N so it reads as an integer (overflow caveat Q10)
            assert sum(vals) < pp.n
            puzzles = [gen(pp, x, rng) for x in vals]
            combined = eval_sum(pp, puzzles)
            got = solve(pp, combined)
            if got != sum(vals):
                all_ok = False
    print(f"[4] additive homomorphism (N=5,10,50, 20 batches each): "
          f"{'PASS' if all_ok else 'FAIL'}")
    assert all_ok

    # 5. Overflow is mod N, not a silent integer wrap: demonstrate Q10 explicitly.
    big = pp.n - 1
    z1 = gen(pp, big, rng)
    z2 = gen(pp, 5, rng)
    combined = eval_sum(pp, [z1, z2])
    got = solve(pp, combined)
    expected_mod = (big + 5) % pp.n
    true_sum = big + 5
    print(f"[5] overflow is mod N: solved={got} == (a+b) mod N={expected_mod} "
          f"(true integer sum {true_sum} > N, so must be a checked error in real use): "
          f"{'PASS' if got == expected_mod and true_sum > pp.n else 'FAIL'}")
    assert got == expected_mod and true_sum > pp.n

    # 6. Reference vector for the Rust impl to match (same seed, same construction).
    print("\n[6] Reference vector (seed=20260617, |N|=256, T=2^10):")
    print(f"    N = {pp.n}")
    print(f"    g = {pp.g}")
    print(f"    h = {pp.h}")
    print(f"    gen(s=42) -> u = {z[0]}")
    print(f"                 v = {z[1]}")
    print(f"    solve(gen(42)) = {slow}")

    print("\nAll oracle checks PASSED.")


if __name__ == "__main__":
    main()
