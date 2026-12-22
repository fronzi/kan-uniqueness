"""Exact check of the planar Bol-type bound of the web appendix (d' pairwise transverse
classes: dim of derivative-tuple abelian relations <= (d'-1)(d'-2)/2) on
explicit additive planar webs, by exact truncated Taylor linear algebra.

Exact rationals (SymPy). Evidence for the bound, not a proof;
the proof is in the web appendix.

Method: base point x = (0,0). Y_i(x1,x2) = a_i(x1) + b_i(x2) - Y_i(0), with
a_i, b_i polynomials with rational coefficients. Unknowns: Taylor coefficients
g_{i,k}, k = 0..N, of g_i at 0. Equations: coefficients of x1^a x2^b, a+b <= N-1,
of  sum_i g_i(Y_i) a_i'(x1)  and  sum_i g_i(Y_i) b_i'(x2). The kernel is
projected to the level-0 and level-1 data (g_{i,0}, g_{i,1}). For N large this
projected rank is an upper bound for dim A' (the jet map is injective by the
proof of the lemma); it must be <= (d'-1)(d'-2)/2.

Run: python3 exploration/verify_webs_bol_bound.py > exploration/verify_webs_bol_bound.log
"""
import random

import sympy as sp

x1, x2 = sp.symbols("x1 x2")
ok_all = True


def check(name, cond):
    global ok_all
    print(f"[{'PASS' if cond else 'FAIL'}] {name}")
    ok_all &= bool(cond)


def projected_rank(webs, N):
    d = len(webs)
    g = [[sp.Symbol(f"g{i}_{k}") for k in range(N + 1)] for i in range(d)]
    exprs = [0, 0]
    for i, (a, b) in enumerate(webs):
        Y = sp.expand(a + b - (a + b).subs({x1: 0, x2: 0}))
        gi = sum(g[i][k] * Y**k / sp.factorial(k) for k in range(N + 1))
        exprs[0] += gi * sp.diff(a, x1)
        exprs[1] += gi * sp.diff(b, x2)
    eqs = []
    for e in exprs:
        P = sp.Poly(sp.expand(e), x1, x2)
        for (i, j), c in P.terms():
            if i + j <= N - 1:
                eqs.append(c)
    unknowns = [s for row in g for s in row]
    A = sp.Matrix([[sp.diff(eq, u) for u in unknowns] for eq in eqs])
    ker = A.nullspace()
    idx = [i * (N + 1) + k for i in range(d) for k in (0, 1)]
    if not ker:
        return 0
    K = sp.Matrix.hstack(*ker)
    return K.extract(idx, list(range(K.shape[1]))).rank()


random.seed(9)
def rpoly(deg=3):
    return lambda v: sum(sp.Rational(random.randint(-5, 5), random.randint(1, 4)) * v**k
                         for k in range(2, deg + 1))


# transverse classes: linear parts give distinct slopes
cases = {
    2: [(x1 + rpoly()(x1), 2 * x2 + rpoly()(x2)), (x1 + rpoly()(x1), -x2 + rpoly()(x2))],
    3: [(x1 + rpoly()(x1), x2 + rpoly()(x2)), (x1 + rpoly()(x1), 2 * x2 + rpoly()(x2)),
        (x1 + rpoly()(x1), -3 * x2 + rpoly()(x2))],
    4: [(x1 + rpoly()(x1), x2 + rpoly()(x2)), (x1 + rpoly()(x1), 2 * x2 + rpoly()(x2)),
        (x1 + rpoly()(x1), -3 * x2 + rpoly()(x2)), (2 * x1 + rpoly()(x1), x2 + rpoly()(x2))],
}
for dprime, webs in cases.items():
    bound = (dprime - 1) * (dprime - 2) // 2
    for N in (6, 8):
        r = projected_rank(webs, N)
        check(f"d'={dprime}, N={N}: projected relation rank {r} <= bound {bound}", r <= bound)

# benchmark with a known answer: linear 3-web x1, x2, x1+x2 has exactly the
# 1-dim space g = (c, c, -c) (Cauchy); 4-web x1, x2, x1+x2, x1-x2 has rank 3 (algebraic web).
r3 = projected_rank([(x1, 0 * x2), (0 * x1, x2), (x1, x2)], 6)
check(f"benchmark linear 3-web: rank {r3} == 1", r3 == 1)
r4 = projected_rank([(x1, 0 * x2), (0 * x1, x2), (x1, x2), (x1, -x2)], 6)
check(f"benchmark linear 4-web: rank {r4} == 3", r4 == 3)

print("\nALL PASS" if ok_all else "\nSOME CHECK FAILED")
