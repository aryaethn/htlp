#!/usr/bin/env python3
"""Independent oracle for the CL ballot-validity proof (cl_prove_bit/cl_verify_bit
in src/classgroup.rs): a NIZK that a CL puzzle (u, v) = (g^r, h^r f^s) locks a bit
s in {0, 1}. It is a Cramer-Damgaard-Schoenmakers OR of two cross-base
Chaum-Pedersen statements, with f in place of Paillier's (1+N).

This validated the construction (completeness, soundness, witness
indistinguishability) before it was ported to Rust. Note the generator uses
(prime form)^(2q): the 2q (not q) lands g in the odd-order squares subgroup,
eliminating the order-2 element (genus theory), which is required for soundness.

Run: python3 tools/cl_ballot_oracle.py
"""

import hashlib
import random
import sys

sys.path.insert(0, "/home/aria/HTLP/tools")
from classgroup_oracle import compose, reduce_f, identity  # noqa: E402

CHALLENGE_BITS = 256
STAT_BITS = 128


def powf(g, n, D):
    res = identity(D)
    base = g
    while n > 0:
        if n & 1:
            res = compose(res, base)
        base = compose(base, base)
        n >>= 1
    return res


def inv(f):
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


def cl_setup(q, dk_bits, T, rng):
    while True:
        pt = rng.randrange(1 << (dk_bits - 1), 1 << dk_bits) | 1
        if not is_prime(pt) or pt == q or (pt * q) % 4 != 3:
            continue
        DK = -pt * q
        if DK % 4 == 1:
            break
    Dq = q * q * DK
    f = reduce_f(q * q, q, (1 - DK) // 4)
    g = powf(prime_form(Dq), 2 * q, Dq)   # 2q: odd-order squares subgroup (no 2-torsion)
    h = powf(g, 1 << T, Dq)
    return dict(q=q, DK=DK, Dq=Dq, f=f, g=g, h=h, T=T, rbits=dk_bits)


def fs(pp, u, v, a1, a2):
    s = "|".join(str(x) for x in
                 [pp["DK"], pp["q"], pp["g"], pp["h"], pp["f"], u, v,
                  a1[0], a2[0], a1[1], a2[1]])
    return int.from_bytes(hashlib.sha256(s.encode()).digest(), "big")


def lock_with_r(pp, s, r):
    Dq = pp["Dq"]
    u = powf(pp["g"], r, Dq)
    v = compose(powf(pp["h"], r, Dq), powf(pp["f"], s % pp["q"], Dq))
    return u, v


def prove_bit(pp, u, v, r, s_bit, rng):
    Dq, g, h = pp["Dq"], pp["g"], pp["h"]
    vt = [v, compose(v, inv(pp["f"]))]
    L = pp["rbits"] + CHALLENGE_BITS + STAT_BITS
    b, j = s_bit, 1 - s_bit
    c_j, z_j = rng.getrandbits(CHALLENGE_BITS), rng.getrandbits(L)
    a1, a2 = [None, None], [None, None]
    a1[j] = compose(powf(g, z_j, Dq), inv(powf(u, c_j, Dq)))
    a2[j] = compose(powf(h, z_j, Dq), inv(powf(vt[j], c_j, Dq)))
    k = rng.getrandbits(L)                          # UNIFORM; no top-bit forcing
    a1[b], a2[b] = powf(g, k, Dq), powf(h, k, Dq)
    c = fs(pp, u, v, a1, a2)
    c_b = c ^ c_j
    z_b = k + c_b * r
    cc, zz = [None, None], [None, None]
    cc[j], zz[j], cc[b], zz[b] = c_j, z_j, c_b, z_b
    return dict(a1=a1, a2=a2, c=cc, z=zz)


def verify_bit(pp, u, v, pr):
    Dq, g, h = pp["Dq"], pp["g"], pp["h"]
    vt = [v, compose(v, inv(pp["f"]))]
    if (pr["c"][0] ^ pr["c"][1]) != fs(pp, u, v, pr["a1"], pr["a2"]):
        return False
    for j in (0, 1):
        cj, zj = pr["c"][j], pr["z"][j]
        if cj < 0 or cj >= (1 << CHALLENGE_BITS) or zj < 0:
            return False
        if powf(g, zj, Dq) != compose(pr["a1"][j], powf(u, cj, Dq)):
            return False
        if powf(h, zj, Dq) != compose(pr["a2"][j], powf(vt[j], cj, Dq)):
            return False
    return True


def main():
    print("CL ballot-validity proof oracle -- cross-check for cl_prove_bit/cl_verify_bit")
    print("=" * 76)
    rng = random.Random(20260618)
    pp = cl_setup(1009, 80, 6, rng)
    rb = pp["rbits"]
    print(f"setup: |Delta_K| = {pp['DK'].bit_length()} bits, q = {pp['q']}")

    comp = True
    for s in (0, 1):
        r = rng.randrange(1, 1 << rb)
        u, v = lock_with_r(pp, s, r)
        if not verify_bit(pp, u, v, prove_bit(pp, u, v, r, s, rng)):
            comp = False
    print(f"[1] completeness (s = 0, 1 verify): {comp}")
    assert comp

    sound = True
    for _ in range(10):
        r = rng.randrange(1, 1 << rb)
        u, v = lock_with_r(pp, 2, r)            # encodes 2, not a bit
        for claimed in (0, 1):
            if verify_bit(pp, u, v, prove_bit(pp, u, v, r, claimed, rng)):
                sound = False
    print(f"[2] soundness (s = 2 rejected on both branches): {sound}")
    assert sound

    L = rb + CHALLENGE_BITS + STAT_BITS
    wi = True
    for s_bit in (0, 1):
        top = 0
        for _ in range(40):
            r = rng.randrange(1, 1 << rb)
            u, v = lock_with_r(pp, s_bit, r)
            pr = prove_bit(pp, u, v, r, s_bit, rng)
            if pr["z"][s_bit].bit_length() >= L:
                top += 1
        if top >= 40:
            wi = False
    print(f"[3] witness indistinguishability (real-branch z not always in top half): {wi}")
    assert wi

    print("\nAll CL ballot-proof oracle checks PASSED.")


if __name__ == "__main__":
    main()
