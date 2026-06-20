#!/usr/bin/env python3
"""Independent oracle for the transparent + homomorphic class-group time-lock
(Castagnos-Laguillaumie framework), the cross-check for the cl_* functions in
src/classgroup.rs.

It validates the unification of transparency (no trapdoor) with additive
homomorphism: messages live in Z_q, encoded in the order-q subgroup F of the
class group of the non-maximal order of discriminant Delta_q = q^2 * Delta_K
(with Delta_K = -p~q, so q ramifies and |F| = q). The discrete log in F is
recovered with baby-step-giant-step, as in the Rust PoC.

Run: python3 tools/cl_oracle.py
"""

import math
import random
import sys

sys.path.insert(0, "/home/aria/HTLP/tools")
from classgroup_oracle import compose, reduce_f, identity  # noqa: E402


def powf(g, n, D):
    res = identity(D)
    base = g
    while n > 0:
        if n & 1:
            res = compose(res, base)
        base = compose(base, base)
        n >>= 1
    return res


def inv_form(f):
    a, b, c = f
    return reduce_f(a, -b, c)


def is_prime(n):
    if n < 2:
        return False
    for p in (2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37):
        if n % p == 0:
            return n == p
    d, r = n - 1, 0
    while d % 2 == 0:
        d //= 2
        r += 1
    for a in (2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37):
        x = pow(a, d, n)
        if x in (1, n - 1):
            continue
        for _ in range(r - 1):
            x = x * x % n
            if x == n - 1:
                break
        else:
            return False
    return True


def prime_form(D):
    for ell in [2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43]:
        if D % ell == 0:
            continue
        if ell == 2:
            if D % 8 == 1:
                return reduce_f(2, 1, (1 - D) // 8)
            continue
        t = next((x for x in range(ell) if (x * x - D) % ell == 0), None)
        if t is None:
            continue
        b = t + ell if t % 2 == 0 else t
        if (b * b - D) % (4 * ell) == 0:
            return reduce_f(ell, b, (b * b - D) // (4 * ell))
    raise Exception("no prime form")


def setup(q, dk_bits, T, rng):
    assert is_prime(q)
    target = 1 << dk_bits
    while True:
        pt = rng.randrange(target // q, 2 * target // q) | 1
        if not is_prime(pt) or pt == q or (pt * q) % 4 != 3:
            continue
        DK = -pt * q
        if DK % 4 == 1:
            break
    Dq = q * q * DK
    f = reduce_f(q * q, q, (1 - DK) // 4)
    g = powf(prime_form(Dq), q, Dq)   # hard-subgroup generator (trivial F-part)
    h = powf(g, 1 << T, Dq)           # h = g^(2^T), by T public squarings
    return dict(q=q, DK=DK, Dq=Dq, f=f, g=g, h=h, T=T)


def dlog_in_F_bsgs(x, pp):
    """Baby-step-giant-step DL in F (O(sqrt q)); independent cross-check."""
    q, f, Dq = pp["q"], pp["f"], pp["Dq"]
    t = int(math.isqrt(q)) + 1
    table, cur = {}, identity(Dq)
    for j in range(t):
        table[cur] = j
        cur = compose(cur, f)
    factor = inv_form(powf(f, t, Dq))
    gamma = x
    for i in range(t + 1):
        if gamma in table:
            return (i * t + table[gamma]) % q
        gamma = compose(gamma, factor)
    raise Exception("DL not found")


def _matmul(A, B):
    return [[A[0][0] * B[0][0] + A[0][1] * B[1][0], A[0][0] * B[0][1] + A[0][1] * B[1][1]],
            [A[1][0] * B[0][0] + A[1][1] * B[1][0], A[1][0] * B[0][1] + A[1][1] * B[1][1]]]


def _reduce_with_transform(a, b, c):
    """Reduce to the principal form, returning the accumulated SL2 transform."""
    M = [[1, 0], [0, 1]]

    def norm(a, b, c, M):
        r = (a - b) // (2 * a)
        return a, b + 2 * r * a, a * r * r + b * r + c, _matmul(M, [[1, r], [0, 1]])

    a, b, c, M = norm(a, b, c, M)
    while True:
        if a < c:
            break
        if a == c:
            if b < 0:
                M = _matmul(M, [[1, 0], [0, -1]])
            break
        a, b, c = c, -b, a
        M = _matmul(M, [[0, -1], [1, 0]])
        a, b, c, M = norm(a, b, c, M)
    return M


def _raw_ratio(X, pp):
    q, DK = pp["q"], pp["DK"]
    a, b, c = X
    if a % q == 0:           # ensure gcd(a, q) = 1 via the rho-neighbor
        a, b, c = c, -b, a
    qi = pow(q % (2 * a), -1, 2 * a)
    bK = (b * qi) % (2 * a)
    for cand in (bK, bK - 2 * a, bK + 2 * a, bK - 4 * a, bK + 4 * a):
        if (cand * cand - DK) % (4 * a) == 0:
            bK = cand
            break
    cK = (bK * bK - DK) // (4 * a)
    M = _reduce_with_transform(a, bK, cK)
    P, R = M[1][1], -M[1][0]           # M^{-1} column 0 = (P, R), alpha = P + R*omega
    x, y = 2 * P + R, R
    return (y * pow(x % q, -1, q)) % q


def dlog_in_F(x, pp):
    """Castagnos-Laguillaumie poly-time easy-DL (no sqrt(q) cost)."""
    if x == identity(pp["Dq"]):
        return 0
    return (_raw_ratio(x, pp) * pow(_raw_ratio(pp["f"], pp), -1, pp["q"])) % pp["q"]


def lock(pp, s, rng):
    r = rng.randrange(1, abs(pp["DK"]))
    u = powf(pp["g"], r, pp["Dq"])
    v = compose(powf(pp["h"], r, pp["Dq"]), powf(pp["f"], s % pp["q"], pp["Dq"]))
    return (u, v)


def solve(pp, Z):
    u, v = Z
    w = powf(u, 1 << pp["T"], pp["Dq"])      # u^(2^T) = h^r
    return dlog_in_F(compose(v, inv_form(w)), pp)  # DL of f^s


def eval_sum(pp, Zs):
    u, v = Zs[0]
    for ui, vi in Zs[1:]:
        u, v = compose(u, ui), compose(v, vi)
    return (u, v)


def main():
    print("CL transparent + homomorphic time-lock oracle -- cross-check for cl_* in Rust")
    print("=" * 74)
    rng = random.Random(20260618)
    q = 1009
    pp = setup(q, 80, 6, rng)
    print(f"[setup] q={q}, |Delta_K|={pp['DK'].bit_length()} bits, |Delta_q|={pp['Dq'].bit_length()} bits, T=2^6")

    # F has order exactly q.
    f_order_ok = powf(pp["f"], q, pp["Dq"]) == identity(pp["Dq"]) and pp["f"] != identity(pp["Dq"])
    print(f"[1] ord(f) == q (order-q easy subgroup): {f_order_ok}")
    assert f_order_ok

    # The poly-time easy-DL agrees with brute-force BSGS on every element of F.
    dl_ok = all(dlog_in_F(powf(pp["f"], m, pp["Dq"]), pp) == m == dlog_in_F_bsgs(powf(pp["f"], m, pp["Dq"]), pp)
                for m in range(q))
    print(f"[1b] easy-DL == BSGS == m for all m in F: {dl_ok}")
    assert dl_ok

    # Round trip.
    rt = all(solve(pp, lock(pp, s, rng)) == s for s in [0, 1, 42, 500, q - 1])
    print(f"[2] round-trip lock/solve over the message range: {rt}")
    assert rt

    # Additive homomorphism mod q.
    hom = True
    for _ in range(20):
        vals = [rng.randrange(q) for _ in range(5)]
        if solve(pp, eval_sum(pp, [lock(pp, v, rng) for v in vals])) != sum(vals) % q:
            hom = False
    print(f"[3] additive homomorphism (20 random batches of 5): {hom}")
    assert hom

    print("\nAll CL oracle checks PASSED (transparent setup, no trapdoor, additively homomorphic).")


if __name__ == "__main__":
    main()
