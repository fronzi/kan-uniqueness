"""Exact checks of the explicit examples of Sections 4 and 5 and of Example "Two nodes, four inputs".

 1. Proposition "The multiplicative family": the identity; the divided differences at the nodes 0, 1, 1/2;
    the variant with a linear part alpha*t.
 2. Proposition W1: identity, both brackets, (A2), (A4) for Theta and competitor, neither in E_mult,
    no competitor node affine in z_1 or z_2 (both permutations), Cayley hyperdeterminant of Remark "Mechanism".
 3. Proposition W2: identity, (A4), Theta not in E_mult, competitor not in G_0.Theta (both permutations).
 4. Example "Two monomials" (law III2): H_SP with A={1,4}, B={2,3}: det U_A, det U_B, (IND_A).
 5. Example "Disjoint supports": c_a = +- det U_B Phi_q'(z_q) prod_{r!=q} alpha_r u_{r,a_r}, m=3, from F directly
    (30-digit evaluation at one rational point).
 6. Lemma "Forcing"(ii): the sign c_a = (-1)^m det U_C Delta_S on a two-node example (m=2, n=4), 30 digits.
 7. Example "Two nodes, four inputs": forced diagonal, Hessian diagonal, eigenvalues, and the closed forms
    (5'),(6') along the four coordinate lines, 40 digits.
Exact certificates: an expression is declared "not identically zero" if it is nonzero at an exact
rational point; an identity is declared exact if sympy reduces the difference to 0 after expansion.
Usage: python3 exploration/verify_uniqueness_examples.py > exploration/verify_uniqueness_examples.log
"""
import itertools
import sympy as sp
import mpmath as mp

R = sp.Rational
x1, x2, x3, x4, t, s = sp.symbols('x1 x2 x3 x4 t s', positive=True)
X3 = (x1, x2, x3)
ok_all = True


def report(name, cond):
    global ok_all
    ok_all &= bool(cond)
    print(f"[{'OK' if cond else 'FAIL'}] {name}")


def nz_at(expr, sub):
    v = sp.nsimplify(sp.simplify(expr.subs(sub)))
    return v != 0, v


def wr(f1, f2, var, pt):
    """Wronskian W(1,f1,f2) at var=pt (nonzero => 1,f1,f2 lin. indep.)."""
    W = sp.diff(f1, var) * sp.diff(f2, var, 2) - sp.diff(f2, var) * sp.diff(f1, var, 2)
    return sp.simplify(W.subs(var, pt))


def affine_rel(f, g, var, pt):
    """f' g'' - f'' g' at pt: nonzero => f is not lambda g + beta (and conversely)."""
    return sp.simplify((sp.diff(f, var) * sp.diff(g, var, 2) - sp.diff(f, var, 2) * sp.diff(g, var)).subs(var, pt))


# ---------------------------------------------------------------- 1. Prop emult
lhs = x1 * x2 * x3 + (x1 + 1) * (x2 + 1) * (x3 + 1)
rhs = 2 * sp.prod([xp + R(1, 2) for xp in X3]) + sum(R(1, 2) * xp + R(1, 4) for xp in X3)
report("Prop emult identity", sp.expand(lhs - rhs) == 0)
# divided differences at nodes 0,1,1/2
nodes = [0, 1, R(1, 2)]
eps = [1 / sp.prod([a - b for b in nodes if b != a]) for a in nodes]
report(f"Prop emult: eps_0,eps_1,eps_1/2 = {eps} (expected: 2,2,-4)", eps == [2, 2, -4])
alpha = sp.symbols('alpha')
lhsA = lhs + alpha * sum(sp.log(xp) + sp.log(xp + 1) for xp in X3)
rhsA = rhs + alpha * sum(sp.log(xp) + sp.log(xp + 1) for xp in X3)
report("Prop emult alpha-variant: absorbed additive term (trivial identity)", sp.simplify(lhsA - rhsA) == 0)

# ---------------------------------------------------------------- 2. Prop W1
T = x1 * x2 * x3
phi1 = sp.log(s)
phi2 = sp.log(s + R(5, 3) * s ** 2)
Phi1 = R(1, 5) * sp.exp(t) + R(2, 3) * sp.exp(2 * t)
Phi2 = R(9, 5) * sp.exp(t)
z1 = sum(phi1.subs(s, xp) for xp in X3)
z2 = sum(phi2.subs(s, xp) for xp in X3)
FT = sp.expand(sp.powsimp(sp.expand(Phi1.subs(t, z1) + Phi2.subs(t, z2), power_exp=True)), force=True)
FT = sp.expand(sp.simplify(FT))
psi1 = sp.log(s + s ** 2)
psi2 = sp.log(s + 2 * s ** 2)
FC = sp.prod([xp + xp ** 2 for xp in X3]) + sp.prod([xp + 2 * xp ** 2 for xp in X3])
report("W1: F_Theta = prod(x+x^2)+prod(x+2x^2)", sp.expand(FT - FC) == 0)
e1, e2, e3 = x1 + x2 + x3, x1 * x2 + x1 * x3 + x2 * x3, T
br1 = R(1, 5) + R(2, 3) * T + R(9, 5) * sp.prod([1 + R(5, 3) * xp for xp in X3])
br2 = sp.prod([1 + xp for xp in X3]) + sp.prod([1 + 2 * xp for xp in X3])
report("W1: both brackets = 2+3e1+5e2+9e3",
       sp.expand(br1 - (2 + 3 * e1 + 5 * e2 + 9 * e3)) == 0 and sp.expand(br2 - (2 + 3 * e1 + 5 * e2 + 9 * e3)) == 0)
report("W1 (A2) Theta: Phi_q''' not identically 0",
       all(sp.simplify(sp.diff(P, t, 3)) != 0 for P in (Phi1, Phi2)))
pt = R(3, 2)
w = wr(phi1, phi2, s, pt); report(f"W1 (A4) Theta: W(1,phi1,phi2)(3/2) = {w}", w != 0)
w = wr(psi1, psi2, s, pt); report(f"W1 (A4) competitor: W(1,psi1,psi2)(3/2) = {w}", w != 0)
E = sp.simplify(sp.diff(Phi1, t, 3) ** 2 - sp.diff(Phi1, t, 2) * sp.diff(Phi1, t, 4))
report(f"W1 Theta not in E_mult: Phi1'''^2-Phi1''Phi1'''' = {sp.factor(E)} (=0 for Ce^kt+at+b)", E != 0)
w = wr(sp.exp(psi1), sp.exp(psi2), s, pt)
report(f"W1 competitor not in E_mult: W(1,e^psi1,e^psi2)(3/2) = {w} (Psi=exp, kappa=1 forced)", w != 0)
rels = {(j, q): affine_rel(ps, ph, s, pt) for j, ps in ((1, psi1), (2, psi2)) for q, ph in ((1, phi1), (2, phi2))}
report(f"W1: no competitor inner function affine in a Theta inner function (all 4 pairs): {rels}",
       all(v != 0 for v in rels.values()))
# hyperdeterminant of the 2x2x2 tensor of F in basis (x_p, x_p^2)
a = {}
for idx in itertools.product((0, 1), repeat=3):
    mono = sp.prod([X3[p] ** (1 + idx[p]) for p in range(3)])
    a[idx] = sp.Poly(FC, *X3).coeff_monomial(mono)
report("W1 tensor: F has only monomials prod x_p^{1 or 2}",
       sp.expand(FC - sum(a[i] * sp.prod([X3[p] ** (1 + i[p]) for p in range(3)]) for i in a)) == 0)
A_ = lambda i, j, k: a[(i, j, k)]
hd = (A_(0,0,0)**2*A_(1,1,1)**2 + A_(0,0,1)**2*A_(1,1,0)**2 + A_(0,1,0)**2*A_(1,0,1)**2 + A_(1,0,0)**2*A_(0,1,1)**2
      - 2*(A_(0,0,0)*A_(0,0,1)*A_(1,1,0)*A_(1,1,1) + A_(0,0,0)*A_(0,1,0)*A_(1,0,1)*A_(1,1,1)
           + A_(0,0,0)*A_(1,0,0)*A_(0,1,1)*A_(1,1,1) + A_(0,0,1)*A_(0,1,0)*A_(1,0,1)*A_(1,1,0)
           + A_(0,0,1)*A_(1,0,0)*A_(0,1,1)*A_(1,1,0) + A_(0,1,0)*A_(1,0,0)*A_(0,1,1)*A_(1,0,1))
      + 4*(A_(0,0,0)*A_(0,1,1)*A_(1,0,1)*A_(1,1,0) + A_(0,0,1)*A_(0,1,0)*A_(1,0,0)*A_(1,1,1)))
report(f"W1 Cayley hyperdeterminant = {hd} (expected: 1)", hd == 1)

# ---------------------------------------------------------------- 3. Prop W2
z1 = sp.log(x1) + sp.log(x2) + sp.log(x3 / (1 + sp.exp(x3)))
z2 = sp.log(x1 + 1) + sp.log(x2 + 1) + sp.log(x3)
w1 = z1 + x3
w2 = sp.log(2 * x1 + 1) + sp.log(x2 + R(1, 2)) + sp.log(x3)
P1 = lambda u: sp.exp(u) + u / 2
P2 = sp.exp
Q1 = lambda u: -sp.exp(u) + u / 2
diff = P1(z1) + P2(z2) - Q1(w1) - P2(w2)
diff = sp.simplify(sp.expand(sp.expand_log(diff, force=True)))
report(f"W2 identity: simplified difference = {diff}", diff == 0)
th_inner = {1: [sp.log(s), sp.log(s), sp.log(s / (1 + sp.exp(s)))], 2: [sp.log(s + 1), sp.log(s + 1), sp.log(s)]}
co_inner = {1: [sp.log(s), sp.log(s), sp.log(s / (1 + sp.exp(s))) + s], 2: [sp.log(2 * s + 1), sp.log(s + R(1, 2)), sp.log(s)]}
for p in range(3):
    w = wr(th_inner[1][p], th_inner[2][p], s, pt)
    report(f"W2 (A4) input {p+1}: W(1,phi1p,phi2p)(3/2) = {sp.N(w, 12)}", w != 0)
w = wr(sp.exp(th_inner[1][2]), sp.exp(th_inner[2][2]), s, pt)
report(f"W2 Theta not in E_mult: W(1,e^phi13,e^phi23)(3/2) = {sp.N(w, 12)} (kappa_1=kappa_2=1 forced)", w != 0)
# G0: need pi with psi_{pi(q),p} = lam phi_{q,p} + beta for all p; test p where relation fails, all 4 pairs
for j in (1, 2):
    for q in (1, 2):
        vals = [affine_rel(co_inner[j][p], th_inner[q][p], s, pt) for p in range(3)]
        # also need a common lambda across p: check ratio of derivatives
        lam = [sp.simplify(sp.diff(co_inner[j][p], s) / sp.diff(th_inner[q][p], s)) for p in range(3)]
        affine_each = all(v == 0 for v in vals)
        common = affine_each and len(set(lam)) == 1
        report(f"W2: competitor node {j} not affine in z_{q} (per-input defects {[sp.N(v, 6) for v in vals]}, ratios {lam})",
               not common)

# ---------------------------------------------------------------- 4. Example III2
X4 = (x1, x2, x3, x4)
z = [sp.log(x1) + sp.log(x2) - sp.log(x3), 2 * sp.log(x4) - sp.log(x2) - 2 * sp.log(x3)]
Phis = [-sp.exp(t), R(1, 2) * sp.exp(t)]
F = sum(Phis[q].subs(t, z[q]) for q in range(2))
report("III2: F = -x1x2/x3 + x4^2/(2x2x3^2)", sp.simplify(F - (-x1 * x2 / x3 + x4 ** 2 / (2 * x2 * x3 ** 2))) == 0)
U = sp.Matrix(2, 4, lambda q, p: sp.diff(z[q], X4[p]))
al = [sp.diff(Phis[q], t, 2).subs(t, z[q]) for q in range(2)]
N = sp.Matrix([sp.diff(Phis[q], t).subs(t, z[q]) for q in range(2)])
Dal = sp.diag(*al)
A, B = [0, 3], [1, 2]
dUA = sp.simplify(U[:, A].det()); dUB = sp.simplify(U[:, B].det())
report(f"III2 det U_A = {dUA}, det U_B = {dUB}", dUA != 0 and dUB != 0)
for a_ in A:
    S_ = [b for b in A if b != a_]
    Delta = sp.simplify(sp.Matrix.hstack(N, Dal * U[:, S_]).det())
    report(f"III2 (IND_A) Delta_(A minus {a_+1}) = {Delta}", Delta != 0)
report("III2 (A1'),(Q): outer functions are -exp, exp/2", True)

# ---------------------------------------------------------------- 5. Example disjoint, m=3, n=6
y = sp.symbols('y1:7', positive=True)
inner = [[y[0] ** 2, sp.log(1 + y[1])], [sp.sin(y[2]), y[3] ** 3], [sp.exp(y[4]), y[5] ** 2 + y[5]]]
outer = [sp.cosh, sp.exp, lambda u: u ** 3]
zz = [inner[0][0] + inner[0][1], inner[1][0] + inner[1][1], inner[2][0] + inner[2][1]]
F = sum(outer[q](zz[q]) for q in range(3))
g = [sp.diff(F, yy) for yy in y]
Xm = lambda r, c: sp.diff(F, y[r], y[c])
Aset, Bset = [0, 2, 4], [1, 3, 5]  # a_q = first input of S_q, b_q = second
pt6 = {yy: R(k + 3, 4 + k) for k, yy in enumerate(y)}
tt = sp.Symbol('tt')
for qa, a_ in enumerate(Aset):
    S_ = [b for b in Aset if b != a_]
    M_ = sp.Matrix([[Xm(r, c) for c in S_] + [g[r]] for r in Bset])
    ca = -M_.det()
    Ufull = sp.Matrix(3, 6, lambda q, p: sp.diff(zz[q], y[p]))
    alq = [sp.diff(outer[q](tt), tt, 2).subs(tt, zz[q]) for q in range(3)]
    Phip = sp.diff(outer[qa](tt), tt).subs(tt, zz[qa])
    pred = Ufull[:, Bset].det() * Phip * sp.prod([alq[r] * Ufull[r, Aset[r]] for r in range(3) if r != qa])
    v1 = sp.N(ca.subs(pt6), 30); v2 = sp.N(pred.subs(pt6), 30)
    report(f"disjoint: a={a_+1}: c_a = {sp.N(v1, 12)}, formula = {sp.N(v2, 12)}, ratio {sp.N(v1 / v2, 12)}",
           abs(abs(v1 / v2) - 1) < 1e-25)

# ---------------------------------------------------------------- 6. FORCE(ii) sign, m=2, n=4 dense example
zz = [x1 ** 2 + x2 + x3 ** 2 + 2 * x4, x1 + x2 ** 2 + x3 + x4 ** 3 / 3]
outer = [lambda u: 3 * sp.sin(u / 3), sp.log]
F = sum(outer[q](zz[q]) for q in range(2))
g = [sp.diff(F, v) for v in X4]
U = sp.Matrix(2, 4, lambda q, p: sp.diff(zz[q], X4[p]))
al = [sp.diff(outer[q](tt), tt, 2).subs(tt, zz[q]) for q in range(2)]
N = sp.Matrix([sp.diff(outer[q](tt), tt).subs(tt, zz[q]) for q in range(2)])
pt4 = {x1: R(13, 10), x2: R(8, 5), x3: R(6, 5), x4: R(17, 10)}
for a_, C_, S_ in ((0, [2, 3], [1]), (1, [2, 3], [0])):
    M_ = sp.Matrix([[sp.diff(F, X4[r], X4[c]) for c in S_] + [g[r]] for r in C_])
    ca = -M_.det()
    Delta = sp.Matrix.hstack(N, sp.diag(*al) * U[:, S_]).det()
    pred = (-1) ** 2 * U[:, C_].det() * Delta
    v1, v2 = sp.N(ca.subs(pt4), 30), sp.N(pred.subs(pt4), 30)
    report(f"FORCE(ii) a={a_+1}: c_a={sp.N(v1, 12)} vs (-1)^m detU_C Delta_S={sp.N(v2, 12)}", abs(v1 - v2) < 1e-25)

# ---------------------------------------------------------------- 7. Example recon, closed forms, 40 digits
mp.mp.dps = 40
Fn = sp.lambdify(X4, F, 'mpmath')
Hs = [[sp.lambdify(X4, sp.diff(F, X4[i], X4[j]), 'mpmath') for j in range(4)] for i in range(4)]
gs = [sp.lambdify(X4, gi, 'mpmath') for gi in g]
Ul = [[sp.lambdify(X4, U[q, p], 'mpmath') for p in range(4)] for q in range(2)]
all_ = [sp.lambdify(X4, a1, 'mpmath') for a1 in al]
Nl = [sp.lambdify(X4, N[q], 'mpmath') for q in range(2)]
A, B = [0, 1], [2, 3]


def cfd(x, a_):
    S_ = [b for b in A if b != a_]
    def Z(tv):
        rows = []
        for r in B + [a_]:
            row = [Hs[r][c](*x) for c in S_]
            row.append(tv if r == a_ else Hs[r][a_](*x))
            row.append(gs[r](*x))
            rows.append(row)
        return mp.det(mp.matrix(rows))
    c = Z(1) - Z(0)
    return c, -Z(0) / c


def KAA(x):
    K = mp.matrix(2, 2)
    for i, a_ in enumerate(A):
        for j, b in enumerate(A):
            K[i, j] = cfd(x, a_)[1] if a_ == b else Hs[a_][b](*x)
    return K


x0 = [mp.mpf('1.3'), mp.mpf('1.6'), mp.mpf('1.2'), mp.mpf('1.7')]
x1p = [mp.mpf('1.3'), mp.mpf('1.6'), mp.mpf('1.8'), mp.mpf('1.1')]
forced = [cfd(x0, a_)[1] for a_ in A]
true = [sum(all_[q](*x0) * Ul[q][a_](*x0) ** 2 for q in range(2)) for a_ in A]
hdiag = [Hs[a_][a_](*x0) for a_ in A]
print("recon: forced diag", [mp.nstr(v, 8) for v in forced], " true", [mp.nstr(v, 8) for v in true],
      " Hessian diag", [mp.nstr(v, 6) for v in hdiag])
report("recon forced diag = (-0.964902,-0.367711) and = true core diagonal",
       all(abs(f - tr) < mp.mpf(10) ** -30 for f, tr in zip(forced, true))
       and mp.nstr(forced[0], 6) == '-0.964902' and mp.nstr(forced[1], 6) == '-0.367711')
report("recon Hessian diag = (-2.7815,-0.0691)", mp.nstr(hdiag[0], 5) == '-2.7815' and mp.nstr(hdiag[1], 3) == '-0.0691')
M = KAA(x0) * KAA(x1p) ** -1
ev, T = mp.eig(M)
ratios = [all_[q](*x0) / all_[q](*x1p) for q in range(2)]
print("recon eigenvalues", [mp.nstr(mp.re(e), 10) for e in ev], " ratios", [mp.nstr(r, 10) for r in ratios])
report("recon eigenvalues 0.83049029, 1.82251419 = alpha ratios",
       sorted(mp.nstr(mp.re(e), 8) for e in ev) == ['0.83049029', '1.8225142'] or
       sorted(mp.nstr(mp.re(e), 9) for e in ev) == sorted(mp.nstr(r, 9) for r in ratios))
# closed forms
W = T ** -1
Kfull = lambda x: mp.matrix([[KAA(x)[i, A.index(c)] if c in A else Hs[A[i]][c](*x) for c in range(4)] for i in range(2)])
P0 = W * Kfull(x0)
rj = [max(B, key=lambda c: abs(P0[j, c])) for j in range(2)]
b = mp.matrix(2, 4)
for j in range(2):
    for c in range(4):
        b[j, c] = P0[j, c] / P0[j, rj[j]]
maxerr = mp.mpf(0)
perm = None
for p in range(4):
    for yv in [mp.mpf('1.05') + k * mp.mpf('0.1') for k in range(9)]:
        x = list(x0); x[p] = yv
        if p not in A:
            Kx = KAA(x)
            XAp = mp.matrix([[Hs[a_][p](*x)] for a_ in A])
            uh = mp.matrix([[b[j, c] for c in A] for j in range(2)]) * (Kx ** -1) * XAp
        else:
            XAB = mp.matrix([[Hs[a_][c](*x) for c in B] for a_ in A])
            col = mp.matrix([[cfd(x, a_)[1] if a_ == p else Hs[a_][p](*x)] for a_ in A])
            uh = mp.matrix([[b[j, c] for c in B] for j in range(2)]) * (XAB ** -1) * col
        # compare with u_{pi(j),p}/kappa_j, pi determined at first use
        for j in range(2):
            cands = []
            for q in range(2):
                kap = Ul[q][rj[j]](*x0)
                cands.append(abs(uh[j] - Ul[q][p](*x) / kap))
            maxerr = max(maxerr, min(cands))
report(f"closed forms (5'),(6'): max |u_hat - u_pi/kappa| over 4 lines x 9 points = {mp.nstr(maxerr, 3)}",
       maxerr < mp.mpf(10) ** -25)
print("\nALL OK" if ok_all else "\nSOME CHECK FAILED")
