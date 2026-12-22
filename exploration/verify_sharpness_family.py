"""Exact checks of the sharpness construction at n = 2m - 1 (Proposition "Sharpness at n = 2m-1", proof in the
appendix on the lemmas from the revised version of the earlier work), for m = 2, 3, 4.

Construction. n = 2m - 1 distinct nodes nu_1..nu_n >= 0, split into lambda_1..lambda_m and mu_1..mu_{m-1};
eps_i = 1 / prod_{l != i} (nu_i - nu_l). Here lambda_q = q - 1 and mu_j = j - 1/2 (for m = 2 these are the nodes
(0, 1, 1/2) of Proposition "The multiplicative family").
  Theta: phi_{q,p}(y) = log(y + lambda_q),  Phi_q(t) = eps_{lambda_q} e^t            (q = 1..m)
  Xi:    psi_{j,p}(y) = log(y + mu_j),      Psi_j(t) = -eps_{mu_j} e^t               (j = 1..m-1)
         psi_{m,p}(y) = y,                  Psi_m(t) = t + sum_i nu_i
Checks, all in exact rational arithmetic:
 1. divided differences: sum_i eps_i nu_i^k = 0 (k <= n-2), 1 (k = n-1), sum_i nu_i (k = n);
 2. the polynomial identity sum_i eps_i prod_p (y_p + nu_i) = sum_p y_p + sum_i nu_i;
 3. F_Theta = F_Xi as functions of y (after exp(log) is reduced; y_p > 0);
 4. (A2): Phi_q''' = eps_{lambda_q} e^t with eps_{lambda_q} != 0;
 5. (A4_m): the Wronskian of 1, phi_{1,p}, ..., phi_{m,p} is nonzero at y = 3/2 in (1, 2) (a nonzero Wronskian at
    one point implies linear independence on the interval);
 6. Xi is not in G_0.Theta: Psi_m'' = 0 identically, while Phi_q'' = eps_{lambda_q} e^t is nowhere zero for every q;
    and each z_q is nonconstant (d z_q / d y_p = 1/(y_p + lambda_q) != 0), so z_q(Omega) is a nondegenerate interval.
 7. for m = 2: (eps_0, eps_1, eps_{1/2}) = (2, 2, -4), and the identity divided by 2 is that of Proposition
    "The multiplicative family".
Usage: python3 exploration/verify_sharpness_family.py > exploration/verify_sharpness_family.log
"""
import sympy as sp

R = sp.Rational
t = sp.Symbol('t', real=True)
ok_all = True


def report(name, cond):
    global ok_all
    ok_all &= bool(cond)
    print(('PASS ' if cond else 'FAIL ') + name)


def eps_of(nu):
    return [1 / sp.prod([nu[i] - nu[l] for l in range(len(nu)) if l != i]) for i in range(len(nu))]


print('sympy', sp.__version__)
for m in (2, 3, 4):
    n = 2 * m - 1
    lam = [R(q) for q in range(m)]                       # 0, 1, ..., m-1
    mu = [R(2 * j - 1, 2) for j in range(1, m)]          # 1/2, 3/2, ..., m - 3/2
    nu = lam + mu
    assert len(set(nu)) == n and all(v >= 0 for v in nu)
    eps = eps_of(nu)
    eps_lam, eps_mu = eps[:m], eps[m:]
    print('\nm = %d, n = %d, lambda = %s, mu = %s' % (m, n, lam, mu))
    print('   eps_lambda = %s, eps_mu = %s' % (eps_lam, eps_mu))
    y = sp.symbols('y1:%d' % (n + 1), positive=True)

    # 1. divided differences
    dd = [sp.nsimplify(sum(e * v**k for e, v in zip(eps, nu))) for k in range(n + 1)]
    report('m=%d divided differences sum eps_i nu_i^k = 0 (k<=n-2), 1 (k=n-1), sum nu (k=n)' % m,
           all(dd[k] == 0 for k in range(n - 1)) and dd[n - 1] == 1 and dd[n] == sum(nu))

    # 2. polynomial identity
    lhs = sum(e * sp.prod([yp + v for yp in y]) for e, v in zip(eps, nu))
    rhs = sum(y) + sum(nu)
    report('m=%d identity sum_i eps_i prod_p (y_p+nu_i) = sum_p y_p + sum_i nu_i' % m, sp.expand(lhs - rhs) == 0)

    # 3. F_Theta = F_Xi with the network functions
    z = [sum(sp.log(yp + l) for yp in y) for l in lam]
    w = [sum(sp.log(yp + u) for yp in y) for u in mu] + [sum(y)]
    Phi = [lambda s, e=e: e * sp.exp(s) for e in eps_lam]
    Psi = [lambda s, e=e: -e * sp.exp(s) for e in eps_mu] + [lambda s: s + sum(nu)]
    F_Theta = sum(P(zq) for P, zq in zip(Phi, z))
    F_Xi = sum(P(wj) for P, wj in zip(Psi, w))
    diff = sp.expand(sp.expand(F_Theta - F_Xi, power_exp=True))
    report('m=%d F_Theta = F_Xi (exact)' % m, diff == 0)

    # 4. (A2)
    report('m=%d (A2): Phi_q\'\'\' = eps_lambda_q e^t, all eps_lambda_q != 0' % m,
           all(sp.simplify(sp.diff(P(t), t, 3) - e * sp.exp(t)) == 0 and e != 0 for P, e in zip(Phi, eps_lam)))

    # 5. (A4_m): Wronskian of 1, log(s + lambda_1), ..., log(s + lambda_m) at s = 3/2
    s = sp.Symbol('s', positive=True)
    funcs = [sp.Integer(1)] + [sp.log(s + l) for l in lam]
    Wr = sp.Matrix(m + 1, m + 1, lambda k, i: sp.diff(funcs[i], s, k)).det()
    W0 = sp.nsimplify(sp.simplify(Wr.subs(s, R(3, 2))))
    print('   Wronskian of 1, phi_{1,p}, ..., phi_{m,p} at y_p = 3/2:', W0)
    report('m=%d (A4_m): Wronskian nonzero at y_p = 3/2' % m, W0 != 0 and W0.is_Rational)

    # 6. not in the gauge orbit
    aff = sp.diff(Psi[-1](t), t, 2) == 0
    curv = all(sp.simplify(sp.diff(P(t), t, 2) - e * sp.exp(t)) == 0 and e != 0 for P, e in zip(Phi, eps_lam))
    noncst = all(sp.diff(zq, y[0]) == 1 / (y[0] + l) for zq, l in zip(z, lam))
    report('m=%d Psi_m\'\' = 0, every Phi_q\'\' = eps e^t != 0, every z_q nonconstant' % m, aff and curv and noncst)

    if m == 2:
        report('m=2 (eps_0, eps_1, eps_1/2) = (2, 2, -4)', eps == [2, 2, -4])
        x = y
        emult_l = x[0] * x[1] * x[2] + (x[0] + 1) * (x[1] + 1) * (x[2] + 1)
        emult_r = 2 * sp.prod([xp + R(1, 2) for xp in x]) + sum(R(1, 2) * xp + R(1, 4) for xp in x)
        report('m=2 (identity of Proposition "The multiplicative family") = (identity above) / 2',
               sp.expand(emult_l - emult_r - (lhs - rhs) / 2) == 0 and sp.expand(emult_l - emult_r) == 0)

print('\nALL OK' if ok_all else '\nSOME CHECK FAILED')
