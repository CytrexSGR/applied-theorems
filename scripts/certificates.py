#!/usr/bin/env python3
"""Exact checks for the computer-assisted steps of the paper
"A proof of a conjecture of van der Hofstad, Müller and Riddlesden on
threshold group testing", the written version of AppliedTheorems/GroupTesting.lean.
Lemma numbers refer to that paper.

Python 3 standard library only. All arithmetic uses integers and fractions.
No floating point number enters any check. Run:  python3 certificates.py
Use  python3 certificates.py --dump  to print the expanded certificate polynomials.
"""
import sys
import time
from fractions import Fraction as Fr
from math import factorial

START = time.time()
DUMP = "--dump" in sys.argv


# ---------------------------------------------------------------------------
# Integer polynomials in three variables: {(i, j, k): coefficient}
# ---------------------------------------------------------------------------
def clean(p):
    return {m: c for m, c in p.items() if c}


def const(c):
    return clean({(0, 0, 0): c})


def var(n):
    m = [0, 0, 0]
    m[n] = 1
    return {tuple(m): 1}


def add(*ps):
    out = {}
    for p in ps:
        for m, c in p.items():
            out[m] = out.get(m, 0) + c
    return clean(out)


def neg(p):
    return {m: -c for m, c in p.items()}


def sub(p, q):
    return add(p, neg(q))


def mul(*ps):
    out = const(1)
    for q in ps:
        new = {}
        for (a, b, c), u in out.items():
            for (d, e, f), v in q.items():
                m = (a + d, b + e, c + f)
                new[m] = new.get(m, 0) + u * v
        out = clean(new)
    return out


def power(p, n):
    return mul(*([p] * n))


def check(name, ok):
    print(("ok    " if ok else "FAIL  ") + name)
    if not ok:
        sys.exit(1)


# ---------------------------------------------------------------------------
# The polynomials of the paper. Variables: alpha, r, s.
# ---------------------------------------------------------------------------
al, r, s = var(0), var(1), var(2)
one = const(1)
b = sub(one, al)                      # b = 1 - alpha
g = add(one, al)                      # g = 1 + alpha
b2, g2 = power(b, 2), power(g, 2)

E = add(power(al, 4), mul(const(4), power(al, 3)), mul(const(-2), power(al, 2)), one)
m1 = sub(mul(al, E), mul(const(2), add(mul(al, s), r), b2, g2))
n0 = sub(mul(const(2), r, b, power(g, 3)),
         mul(al, add(one, mul(const(2), al), neg(power(al, 2)))))
m0 = mul(s, b2, n0)

# B = X / (alpha g^2),   C = Y / (alpha g^2)
X = add(mul(r, b2, g2), mul(al, g2), mul(const(-2), al))
Y = neg(mul(s, b2, sub(mul(r, g2), al)))


def divide_by_alpha(p, n):
    assert all(m[0] >= n for m in p), "not divisible by a power of alpha"
    return {(m[0] - n, m[1], m[2]): c for m, c in p.items()}


def divide_by_one_plus_alpha(p):
    """Exact division by (1 + alpha); fails if the remainder is not zero."""
    rest = dict(p)
    quot = {}
    top = max(m[0] for m in rest)
    for i in range(top, 0, -1):
        for m in [m for m in rest if m[0] == i]:
            c = rest.pop(m)
            q = (i - 1, m[1], m[2])
            quot[q] = quot.get(q, 0) + c
            rest[q] = rest.get(q, 0) - c
    assert not clean(rest), "not divisible by 1 + alpha"
    return clean(quot)


numerator = add(
    mul(sub(mul(r, g2), al), power(m1, 2)),
    mul(add(mul(r, b2, g2), mul(al, add(power(al, 2), mul(const(2), al), const(-1)))), m1, n0),
    neg(mul(al, s, b2, g2, power(n0, 2))),
)
Pi = divide_by_one_plus_alpha(divide_by_alpha(numerator, 2))
deg = tuple(max(m[i] for m in Pi) for i in range(3))
check("Pi is a polynomial of degrees (10, 3, 2) in (alpha, r, s), %d monomials" % len(Pi),
      deg == (10, 3, 2))

print("\n-- polynomial identities used in Lemmas 10 and 12 --")
# alpha*m1 and alpha*m0 are the two coefficients in the barrier identity
am1 = add(
    power(X, 2),
    neg(mul(X, r, b2, g2)),
    neg(mul(const(2), s, r, b2, al, power(g, 4))),
    neg(mul(const(2), Y, al, g2)),
    neg(mul(r, b2, al, power(g, 4))),
    mul(const(4), power(al, 3), b),
)
check("m1/(alpha g^4) = B^2 - B z - 2 s z - 2 C + B'/k", am1 == mul(al, m1))
am0 = add(
    mul(X, Y),
    neg(mul(const(2), r, b2, g2, Y)),
    neg(mul(X, s, r, b2, g2)),
    mul(s, sub(mul(r, b2, al, power(g, 4)), mul(const(4), power(al, 3), b2))),
)
check("m0/(alpha g^4) = B C - 2 z C - B s z + C'/k", am0 == mul(al, m0))
lhs = add(mul(al, g2, power(m0, 2)), neg(mul(X, m0, m1)), mul(Y, power(m1, 2)))
rhs = neg(mul(power(al, 2), g, s, b2, Pi))
check("m0^2 - B m0 m1 + C m1^2 = - alpha s b^2 Pi / g", lhs == rhs)


# ---------------------------------------------------------------------------
# The three certificates (Lemma 11).
# New variables x, y, u >= 0.
# ---------------------------------------------------------------------------
def table(num, den, deg_):
    """[num^i * den^(deg_-i) for i = 0..deg_]"""
    pn, pd = [const(1)], [const(1)]
    for _ in range(deg_):
        pn.append(mul(pn[-1], num))
        pd.append(mul(pd[-1], den))
    return [mul(pn[i], pd[deg_ - i]) for i in range(deg_ + 1)]


def substitute(p, a_nd, r_nd, s_nd):
    """A_den^10 R_den^3 S_den^2 * p(A_num/A_den, R_num/R_den, S_num/S_den)."""
    ta = table(a_nd[0], a_nd[1], 10)
    tr = table(r_nd[0], r_nd[1], 3)
    ts = table(s_nd[0], s_nd[1], 2)
    rs = {}
    out = {}
    for (i, j, k), c in p.items():
        if (j, k) not in rs:
            rs[(j, k)] = mul(tr[j], ts[k])
        for m, v in mul(ta[i], rs[(j, k)]).items():
            out[m] = out.get(m, 0) + c * v
    return clean(out)


x, y, u = var(0), var(1), var(2)

# A and B1:  s = 2 + u,  r = s + y/(1+y)
rden = add(one, y)
rnum = add(mul(add(const(2), u), rden), y)
sA = (add(const(2), u), one)
# A:  alpha = 1 - x / (4 r (1+x))
aden_A = mul(const(4), rnum, add(one, x))
anum_A = sub(aden_A, mul(x, rden))
# B1: alpha = 1 / (2 (1+x))
aden_B1 = mul(const(2), add(one, x))

# B2: rho' = 7 + 5u,  r = rho'^2 / 25,  s = r - y/(1+y),
#     alpha = 1 - b,  b = (25 (1+x) + x (7 rho' - 25)) / (14 rho' (1+x))
rho = add(const(7), mul(const(5), u))
r_B2 = (power(rho, 2), const(25))
s_B2 = (sub(mul(power(rho, 2), rden), mul(const(25), y)), mul(const(25), rden))
aden_B2 = mul(const(14), rho, add(one, x))
anum_B2 = sub(aden_B2, add(mul(const(25), add(one, x)),
                           mul(x, sub(mul(const(7), rho), const(25)))))

print("\n-- certificates (all coefficients nonnegative) --")
certs = [
    ("A : +Pi on b < 1/(4r)",         Pi,      (anum_A, aden_A), (rnum, rden), sA),
    ("B1: -Pi on 1/2 <= b < 1",       neg(Pi), (one, aden_B1),   (rnum, rden), sA),
    ("B2: -Pi on 5/(14 sqrt r) <= b < 1/2",
                                      neg(Pi), (anum_B2, aden_B2), r_B2,       s_B2),
]
for name, p, a_nd, r_nd, s_nd in certs:
    q = substitute(p, a_nd, r_nd, s_nd)
    check("%s: %d monomials in (x, y, u), smallest coefficient %d"
          % (name, len(q), min(q.values())), min(q.values()) > 0)
    if DUMP:
        for m in sorted(q):
            print("      x^%d y^%d u^%d  %d" % (m + (q[m],)))


# ---------------------------------------------------------------------------
# Numerical constants (Lemmas 4, 5, 7, 11 and the Remarks). Rigorous bounds for exp.
# ---------------------------------------------------------------------------
def exp_lower(v, n=40):
    assert v >= 0
    return sum(Fr(v) ** i / factorial(i) for i in range(n))


def exp_upper(v, n=40):
    assert 0 <= v < n + 1
    v = Fr(v)
    return exp_lower(v, n) + v ** n / factorial(n) / (1 - v / (n + 1))


print("\n-- numerical constants --")
for n in (2, 3, 4, 5):
    S = sum(Fr(n) ** i / factorial(i) for i in range(n))     # q = e^-n S
    e = Fr(n) ** n / factorial(n)                            # f = e^-n e
    exponent = n - n * (e / S) ** 2
    check("Lemma 7, n = %d: S = %s < exp(%s), hence n h^2 < -log q" % (n, S, exponent),
          S < exp_lower(exponent))
q0 = Fr(4456, 10000)
S6 = sum(Fr(6) ** i / factorial(i) for i in range(6))
check("Lemma 7: P(Po(6) <= 5) = (899/5) e^-6 >= 0.4456",
      S6 == Fr(899, 5) and q0 * exp_upper(6) <= S6)
check("Lemma 7: -log 0.4456 >= 0.805", exp_upper(Fr(805, 1000)) <= 1 / q0)
check("Lemma 7: 0.4456^2 * 0.805 > 1/(2 * 3.1415)",
      q0 ** 2 * Fr(805, 1000) > 1 / (2 * Fr(31415, 10000)))
check("Lemma 4: P(Po(1.7) <= 1) = 2.7 e^-1.7 <= 1/2", exp_lower(Fr(17, 10)) >= Fr(54, 10))
check("Lemma 4: P(Po(2) <= 1) = 3 e^-2 <= 1/2", exp_lower(2) >= 6)
check("Lemma 5: 2 e^-2 <= 0.28 and e^-1 <= 0.37",
      2 <= Fr(28, 100) * exp_lower(2) and 1 <= Fr(37, 100) * exp_lower(1))


def F(a):
    return a * (a**4 + 4 * a**3 - 2 * a**2 + 1) - Fr(25, 98) * (1 + a) ** 3


check("Lemma 11: F(37/50) > 0", F(Fr(37, 50)) > 0)
check("Lemma 11: 1 - (5/14)/sqrt 2 >= 37/50", (Fr(13, 50) * Fr(14, 5)) ** 2 * 2 >= 1)
# Remarks: t = 2, r = 11/5: r h^2 > -log q
q_exp = Fr(16, 5)                                  # q = e^{-11/5} * 16/5
rh2 = Fr(11, 5) * (Fr(11, 5) / q_exp) ** 2         # -log q = 11/5 - log(16/5)
check("Remarks: r h^2 > -log q at t = 2, r = 11/5", exp_upper(Fr(11, 5) - rh2) < q_exp)

print("\nall checks passed in %.2f s" % (time.time() - START))
