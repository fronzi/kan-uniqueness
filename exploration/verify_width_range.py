"""Exact check for the section "Limits and open questions": the identity of Step 1 in the proof of the
sharpness proposition holds for any number n of distinct nodes, and for m <= n <= 2m-2 the network Theta
(m exponential nodes with inner functions log(y+lambda_q)) has a competitor Xi with n-m+1 <= m-1 nodes
(n-m exponential nodes plus one affine node). SymPy, exact rationals. Seed recorded.
Run: python3 verify_width_range.py > verify_width_range.log"""
import random, itertools, sympy as sp

random.seed(20261222)
ok = True

def eps(nodes):
    return [1/sp.Mul(*[(nu - nl) for l, nl in enumerate(nodes) if l != i]) for i, nu in enumerate(nodes)]

# (1) identity with symbolic nodes, n = 1..5
for n in range(1, 6):
    y = sp.symbols('y1:%d' % (n + 1)); nu = sp.symbols('n1:%d' % (n + 1))
    e = eps(nu)
    lhs = sum(e[i] * sp.Mul(*[(yp + nu[i]) for yp in y]) for i in range(n))
    res = sp.simplify(sp.together(lhs - (sum(y) + sum(nu))))
    print('symbolic nodes n=%d: identity residual = %s' % (n, res)); ok &= (res == 0)

# (2) competitor for m <= n <= 2m-2, m = 2..5, two node sets each
for m in range(2, 6):
    for n in range(m, 2 * m - 1):
        sets = [[sp.Rational(i) for i in range(n)]]
        s = set()
        while len(s) < n: s.add(sp.Rational(random.randint(0, 40), random.randint(1, 7)))
        sets.append(sorted(s))
        for nodes in sets:
            y = sp.symbols('y1:%d' % (n + 1)); e = eps(nodes)
            lam, mu = list(range(m)), list(range(m, n))   # first m nodes -> Theta, rest -> Xi
            FT = sum(e[i] * sp.Mul(*[(yp + nodes[i]) for yp in y]) for i in lam)
            FX = sum(-e[i] * sp.Mul(*[(yp + nodes[i]) for yp in y]) for i in mu) + sum(y) + sum(nodes)
            eq = sp.expand(FT - FX) == 0
            # (A4_m): u_q(t) = 1/(t+lambda_q), q<=m, independent: nonzero det at m points of (1,2)
            ts = [1 + sp.Rational(k + 1, m + 1) for k in range(m)]
            D = sp.Matrix(m, m, lambda k, q: 1 / (ts[k] + nodes[lam[q]])).det()
            # (A2): Phi_q''' = eps_q e^t, eps_q != 0
            a2 = all(e[i] != 0 for i in lam)
            cnt = len(mu) + 1
            good = eq and D != 0 and a2 and cnt <= m - 1 and all(v >= 0 for v in nodes) and len(set(nodes)) == n
            print('m=%d n=%d nodes=%s: F_Theta=F_Xi %s, det(A4)=%s, (A2) %s, competitor nodes %d <= m-1=%d: %s'
                  % (m, n, [str(v) for v in nodes], eq, D, a2, cnt, m - 1, 'PASS' if good else 'FAIL'))
            ok &= good
print('ALL OK' if ok else 'FAILURE')
