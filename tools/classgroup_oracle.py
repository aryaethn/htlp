#!/usr/bin/env python3
"""Independent oracle for the class-group binary quadratic form arithmetic.

Cross-checks src/classgroup.rs: the same reduction and composition, in plain
Python, validated against KNOWN class numbers (the generator's order must divide
h(Delta)) and the full group axioms. This is how the composition formula in the
Rust code was nailed down before porting.

Run: python3 tools/classgroup_oracle.py
"""

import itertools
import random


def xgcd(a, b):
    old_r, r = a, b
    old_s, s = 1, 0
    old_t, t = 0, 1
    while r:
        q = old_r // r
        old_r, r = r, old_r - q * r
        old_s, s = s, old_s - q * s
        old_t, t = t, old_t - q * t
    return old_r, old_s, old_t  # g = old_s*a + old_t*b


def disc(f):
    a, b, c = f
    return b * b - 4 * a * c


def normalize(a, b, c):
    r = (a - b) // (2 * a)
    return (a, b + 2 * r * a, a * r * r + b * r + c)


def reduce_f(a, b, c):
    a, b, c = normalize(a, b, c)
    while True:
        if a < c:
            break
        if a == c:
            if b < 0:
                b = -b
            break
        a, b, c = c, -b, a
        a, b, c = normalize(a, b, c)
    return (a, b, c)


def compose(f1, f2):
    a1, b1, c1 = f1
    a2, b2, c2 = f2
    D = disc(f1)
    s = (b1 + b2) // 2
    g, p, q = xgcd(a1, a2)          # g = p*a1 + q*a2
    e, r, w = xgcd(g, s)            # e = r*g + w*s
    U, V, W = r * p, r * q, w       # e = U*a1 + V*a2 + W*s
    A = a1 * a2 // (e * e)
    # B from the ideal product, reduced mod 2A.
    B = (U * a1 * b2 + V * a2 * b1 + W * (b1 * b2 + D) // 2) // e
    B %= 2 * A
    C = (B * B - D) // (4 * A)
    return reduce_f(A, B, C)


def identity(D):
    return reduce_f(1, 1, (1 - D) // 4)


def inverse(f):
    a, b, c = f
    return reduce_f(a, -b, c)


def powf(g, n, D):
    res = identity(D)
    base = g
    while n > 0:
        if n & 1:
            res = compose(res, base)
        base = compose(base, base)
        n >>= 1
    return res


def generator(D):
    for ell in [2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47]:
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
    raise Exception("no small prime form")


def order_of(f, D, bound):
    idf = identity(D)
    cur, o = f, 1
    while cur != idf and o <= bound:
        cur = compose(cur, f)
        o += 1
    return o


def main():
    print("Class-group form arithmetic oracle -- cross-check for src/classgroup.rs")
    print("=" * 70)

    # 1. Generator order must divide the known class number.
    known = [(-23, 3), (-47, 5), (-71, 7), (-103, 5), (-199, 9), (-647, 23)]
    all_ok = True
    for D, h in known:
        g = generator(D)
        o = order_of(g, D, 4 * h + 5)
        ok = h % o == 0
        all_ok &= ok
        print(f"[1] Delta={D:>5} h={h:>2}: gen={g}, order={o}, divides h: {ok}")
    assert all_ok

    # 2. Full group axioms on a random ~160-bit discriminant.
    rng = random.Random(20260617)

    def rand_disc(bits):
        while True:
            p = rng.getrandbits(bits) | (1 << (bits - 1)) | 3
            if all(p % q for q in (3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37)) \
                    and pow(2, p - 1, p) == 1 and pow(3, p - 1, p) == 1:
                return -p

    D = rand_disc(160)
    g = generator(D)
    idf = identity(D)
    els = [powf(g, k, D) for k in (1, 2, 3, 5, 8, 13, 21)]
    assoc = all(compose(compose(x, y), z) == compose(x, compose(y, z))
                for x, y, z in itertools.product(els, repeat=3))
    comm = all(compose(x, y) == compose(y, x) for x, y in itertools.product(els, repeat=2))
    ident = all(compose(x, idf) == x for x in els)
    inv = all(compose(x, inverse(x)) == idf for x in els)
    addtv = all(compose(powf(g, a, D), powf(g, b, D)) == powf(g, a + b, D)
                for a in (3, 7) for b in (5, 11))
    disc_inv = all(disc(x) == D for x in els)
    print(f"\n[2] 160-bit Delta: assoc={assoc} comm={comm} identity={ident} "
          f"inverse={inv} pow_additive={addtv} disc_invariant={disc_inv}")
    assert assoc and comm and ident and inv and addtv and disc_inv

    # 3. Wesolowski proof-of-exponentiation algebra (fixed prime l):
    #    pi^l * g^(2^t mod l) == g^(2^t), with pi = g^floor(2^t / l).
    t = 64
    h = powf(g, 1 << t, D)
    el = 2147483647  # 2^31 - 1, prime
    pi = powf(g, (1 << t) // el, D)
    poe_ok = compose(powf(pi, el, D), powf(g, (1 << t) % el, D)) == h
    print(f"[3] Wesolowski PoE algebra (pi^l * g^(2^t mod l) == g^(2^t)): {poe_ok}")
    assert poe_ok

    print("\nAll class-group oracle checks PASSED.")


if __name__ == "__main__":
    main()
