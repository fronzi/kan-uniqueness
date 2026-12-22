"""Exact check of the n = 3 witness in the remark "Why n = 3 fails" of the Hessian appendix, for every s.

For SYMBOLIC e_1, e_2, e_3 > 0: (1) the identity
    prod x_p + prod (x_p + e_p) = (1/5) prod (x_p + 2 e_p) + (9/5) prod (x_p + e_p/3) - (2/3) e_1 e_2 e_3;
(2) V_p^T = h_p U_p^T M with M = [[1/3, 2], [2/3, -1]] and h_p = x_p (x_p + e_p) / ((x_p + 2 e_p)(x_p + e_p/3));
(3) for EVERY s in {1, 2, 3}: the quadratic Q_s(rho; x) of Lemma H5, Step 1, vanishes at rho = tau_p for the
two indices p != s.  (4) Q_s is not identically zero in rho: its rho-coefficients are evaluated exactly at
the rational point x = (1, 3, 5), e = (1, 2, 3).
SymPy, exact arithmetic.
Usage: python3 verify_hessian_n3_all_s.py > verify_hessian_n3_all_s.log
"""
import sympy as sp

res = {}
x = sp.symbols('x1:4', positive=True)
e = sp.symbols('e1:4', positive=True)
R = sp.Rational
lhs = sp.prod(x) + sp.prod([a + b for a, b in zip(x, e)])
rhs = R(1, 5) * sp.prod([a + 2 * b for a, b in zip(x, e)]) + R(9, 5) * sp.prod([a + b / 3 for a, b in zip(x, e)]) - R(2, 3) * sp.prod(e)
res['identity (symbolic e)'] = sp.expand(lhs - rhs) == 0
U = [(1 / x[p], 1 / (x[p] + e[p])) for p in range(3)]
V = [(1 / (x[p] + 2 * e[p]), 1 / (x[p] + e[p] / 3)) for p in range(3)]
M = sp.Matrix([[R(1, 3), 2], [R(2, 3), -1]])
h = [x[p] * (x[p] + e[p]) / ((x[p] + 2 * e[p]) * (x[p] + e[p] / 3)) for p in range(3)]
ok = True
for p in range(3):
    row = sp.Matrix([[U[p][0], U[p][1]]]) * M * h[p]
    ok &= all(sp.simplify(row[j] - V[p][j]) == 0 for j in range(2))
res['V_p^T = h_p U_p^T M'] = ok
rho = sp.Symbol('rho')
z1 = sum(sp.log(x[p]) for p in range(3)); z2 = sum(sp.log(x[p] + e[p]) for p in range(3))
w1 = sum(sp.log(x[p] + 2 * e[p]) for p in range(3)); w2 = sum(sp.log(x[p] + e[p] / 3) for p in range(3))
Nr = sp.exp(z1) + rho * sp.exp(z2)
NX = sp.Matrix([sp.exp(w1) / 5, 9 * sp.exp(w2) / 5])
Pr = (sp.Matrix([[1, rho]]) * M * NX)[0]
tau = [U[p][1] / U[p][0] for p in range(3)]
pt = {x[0]: 1, x[1]: 3, x[2]: 5, e[0]: 1, e[1]: 2, e[2]: 3}
for s in range(3):
    Q = sp.diff(Nr, x[s]) * Pr - Nr * sp.diff(Pr, x[s])
    vanish = all(sp.simplify(Q.subs(rho, tau[p])) == 0 for p in range(3) if p != s)
    Qpt = sp.Poly(sp.nsimplify(sp.simplify(sp.expand(Q.subs(pt)))), rho)
    res[f's={s+1}: Q_s(tau_p)=0 for p!=s'] = vanish
    res[f's={s+1}: Q_s not identically 0 (coeffs at rational point)'] = (Qpt.all_coeffs(), any(c != 0 for c in Qpt.all_coeffs()))
for k, v in res.items():
    print(f'{k}: {v}')
print('sympy', sp.__version__)
