"""Exact check of the n = 3 witness in the remark "Why n = 3 fails" of the Hessian appendix,
for SYMBOLIC e_1, e_2, e_3 > 0.
Checks: (1) the identity; (2) V_p^T = h_p U_p^T M with the stated M and h_p; det M; h_p nonconstant;
(3) mu_12 = m'_12/m_12 separable; (4) (A4) for Theta and A2; (5) competitor not in the gauge orbit
(psi'_{j,p}/phi'_{k,p} nonconstant for all j,k); (6) at n = 3 the polynomial Q_s(rho; x) of Lemma 'Gradient',
Step 1, vanishes at the two prescribed roots tau_p, p != s, but is NOT identically zero in rho;
(7) the constant at e = (1,2,3) equals -4.
Usage: python3 verify_hessian_n3_witness.py > verify_hessian_n3_witness.log"""
import sympy as sp, itertools
x = sp.symbols('x1:4', positive=True); e = sp.symbols('e1:4', positive=True); R = sp.Rational
res = {}
lhs = sp.prod(x) + sp.prod([a + b for a, b in zip(x, e)])
rhs = R(1,5)*sp.prod([a + 2*b for a, b in zip(x, e)]) + R(9,5)*sp.prod([a + b/3 for a, b in zip(x, e)]) - R(2,3)*sp.prod(e)
res['identity'] = sp.expand(lhs - rhs) == 0
phi = [[sp.log(x[p]) for p in range(3)], [sp.log(x[p] + e[p]) for p in range(3)]]
psi = [[sp.log(x[p] + 2*e[p]) for p in range(3)], [sp.log(x[p] + e[p]/3) for p in range(3)]]
u = [[sp.diff(phi[k][p], x[p]) for p in range(3)] for k in range(2)]
v = [[sp.diff(psi[j][p], x[p]) for p in range(3)] for j in range(2)]
M = sp.Matrix([[R(1,3), 2], [R(2,3), -1]])  # rows (A1 A2),(B1 B2): v_j = h (A_j u1 + B_j u2)
h = [x[p]*(x[p]+e[p])/((x[p]+2*e[p])*(x[p]+e[p]/3)) for p in range(3)]
res['structure V=hU^TM'] = all(sp.simplify(v[j][p] - h[p]*(M[0, j]*u[0][p] + M[1, j]*u[1][p])) == 0
                               for j in range(2) for p in range(3))
res['det M != 0'] = M.det() != 0
res['h_p nonconstant'] = all(sp.simplify(sp.diff(h[p], x[p])) != 0 for p in range(3))
m = lambda w, p, q: w[0][p]*w[1][q] - w[0][q]*w[1][p]
mu12 = sp.simplify(m(v, 0, 1)/m(u, 0, 1))
res['mu12 separable'] = sp.simplify(sp.diff(sp.log(mu12), x[0], x[1])) == 0
res['mu12 = detM h1 h2'] = sp.simplify(mu12 - M.det()*h[0]*h[1]) == 0
# (A4): Wronskian of 1, phi1, phi2 nonzero
for p in range(3):
    W = sp.Matrix([[1, phi[0][p], phi[1][p]], [0, u[0][p], u[1][p]], [0, sp.diff(u[0][p], x[p]), sp.diff(u[1][p], x[p])]]).det()
    res[f'A4 Wronskian p={p+1} != 0'] = sp.simplify(W) != 0
# not in gauge orbit: psi_{j,p}' = lambda phi_{k,p}' would need constant ratio
res['not gauge'] = all(sp.simplify(sp.diff(v[j][0]/u[k][0], x[0])) != 0 for j in range(2) for k in range(2))
# Q_s at n = 3
rho = sp.Symbol('rho')
z = [sum(phi[k]) for k in range(2)]; w = [sum(psi[j]) for j in range(2)]
N = [sp.exp(z[0]), sp.exp(z[1])]                       # Phi_k' (z_k) with Phi = exp
NX = [sp.exp(w[0])/5, 9*sp.exp(w[1])/5]                # Psi_j'(w_j)
Nr = N[0] + rho*N[1]
Pr = (sp.Matrix([[1, rho]])*M*sp.Matrix(NX))[0]
tau = [sp.simplify(u[1][p]/u[0][p]) for p in range(3)]
# identity N(tau_p) = h_p P(tau_p)
res['N(tau_p)=h_p P(tau_p)'] = all(sp.simplify(Nr.subs(rho, tau[p]) - h[p]*Pr.subs(rho, tau[p])) == 0 for p in range(3))
s = 2
Q = sp.expand(sp.simplify(sp.diff(Nr, x[s])*Pr - Nr*sp.diff(Pr, x[s])))
res['Q_s(tau_p)=0, p!=s'] = all(sp.simplify(Q.subs(rho, tau[p])) == 0 for p in range(3) if p != s)
Qpoly = sp.Poly(sp.simplify(Q), rho)
res['Q_s not identically 0'] = any(sp.simplify(c) != 0 for c in Qpoly.all_coeffs())
res['Q_s degree'] = Qpoly.degree()
lhs0 = lhs.subs(dict(zip(e, [1, 2, 3]))); r0 = rhs.subs(dict(zip(e, [1, 2, 3])))
res['constant at e=(1,2,3)'] = -R(2,3)*6
for k_, v_ in res.items():
    print(f'{k_}: {v_}')
print('sympy', sp.__version__)
# exact confirmation that Q_s is not identically zero: evaluate its rho-coefficients at a rational point
pt = {x[0]: 1, x[1]: 3, x[2]: 5, e[0]: 1, e[1]: 2, e[2]: 3}
coeffs_at_pt = [sp.nsimplify(sp.simplify(c.subs(pt))) for c in Qpoly.all_coeffs()]
print('Q_s coefficients at x=(1,3,5), e=(1,2,3) [tau_1=1/2, tau_2=3/5 distinct]:', coeffs_at_pt, '| nonzero:', any(c != 0 for c in coeffs_at_pt))
Qpt = sp.Poly(sum(c*rho**i for i, c in enumerate(reversed(coeffs_at_pt))), rho)
print('Q_s at that point, factored:', sp.factor(Qpt.as_expr()), '| roots tau_1, tau_2 =', [tau[p].subs(pt) for p in range(2)])
