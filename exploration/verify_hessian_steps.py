"""Exact checks of algebraic steps of the Hessian proof of the case m = 2, n >= 4 (Hessian appendix).

SymPy, exact arithmetic. Items CB and ST are cited in the appendix; no step of the proof depends on them.
Sections:
 H1  off-diagonal Hessian of Phi(z), z additive
 CB  Cauchy-Binet: off-diagonal 2x2 minors of S = a uu^T + b u'u'^T
 D5  n >= 5: 3x3 minor identity forcing D_pp = 0; Groebner D = 0 at random data (n = 5)
 K4  n = 4: explicit 1-parameter family of diagonal D with rank(S - D) <= 2
     (shows the Hessian alone does NOT suffice at n = 4)
 ST  structure lemma, polynomial step E(rho,sigma) = k (sigma - rho)  =>  N = k I
 GR  gradient lemma: q_s is a polynomial of degree <= 2 in rho; binary-form step
 E2E end-to-end on test objects: gauge competitor (n=4), rotation witness W_A2a (n=4),
     n = 3 E_mult competitor (pair ratio separable, V_p = h_p U_p M with nonconstant h_p)
Run: python3 exploration/verify_hessian_steps.py > exploration/verify_hessian_steps.log
"""
import sympy as sp, itertools, random
ok = True
def check(name, c):
    global ok
    print(f"[{'PASS' if c else 'FAIL'}] {name}"); ok &= bool(c)

# ---------------- H1
x = sp.symbols('x1:5')
f = [sp.Function(f'f{p}') for p in range(4)]
Phi = sp.Function('Phi')
z = sum(f[p](x[p]) for p in range(4))
s_ = sp.Symbol('s')
Phi2 = sp.Subs(sp.Derivative(Phi(s_), s_, 2), s_, z)
ok_h1 = all(sp.simplify(sp.diff(Phi(z), x[p], x[r]).doit() - Phi2.doit()
                        * sp.diff(f[p](x[p]), x[p]) * sp.diff(f[r](x[r]), x[r])) == 0
            for p, r in itertools.combinations(range(4), 2))
check("H1: d_p d_r Phi(z) = Phi''(z) u_p u_r for p != r (n=4, generic f_p)", ok_h1)

# ---------------- CB
al, be = sp.symbols('alpha beta')
u = sp.symbols('u1:5'); up = sp.symbols('v1:5')
S = sp.Matrix(4, 4, lambda i, j: al*u[i]*u[j] + be*up[i]*up[j])
m = lambda p, q: u[p]*up[q] - u[q]*up[p]
cb = all(sp.expand(S.extract([p, q], [r, s]).det() - al*be*m(p, q)*m(r, s)) == 0
         for p, q, r, s in itertools.permutations(range(4)) if p < q and r < s)
check("CB: det S[{p,q},{r,s}] = alpha beta m_pq m_rs for disjoint pairs", cb)

# ---------------- D5
n = 5
u5 = sp.symbols('u1:6'); w5 = sp.symbols('w1:6'); d5 = sp.symbols('d1:6')
S5 = sp.Matrix(n, n, lambda i, j: al*u5[i]*u5[j] + be*w5[i]*w5[j])
N5 = S5 - sp.diag(*d5)
sub = N5.extract([0, 1, 2], [0, 3, 4])
m5 = lambda p, q: u5[p]*w5[q] - u5[q]*w5[p]
check("D5: det (S-D)[{1,2,3},{1,4,5}] = -d1 alpha beta m_23 m_45",
      sp.expand(sub.det() + d5[0]*al*be*m5(1, 2)*m5(3, 4)) == 0)
random.seed(20261212)
for n in (5,):
    for trial in range(2):
        uu = [sp.Rational(random.randint(1, 9), random.randint(1, 4)) for _ in range(n)]
        ww = [sp.Rational(random.randint(-9, 9), random.randint(1, 4)) for _ in range(n)]
        a_, b_ = sp.Rational(random.randint(1, 9), 2), -sp.Rational(random.randint(1, 9), 3)
        d = sp.symbols(f'd1:{n+1}')
        M = sp.Matrix(n, n, lambda i, j: a_*uu[i]*uu[j] + b_*ww[i]*ww[j]) - sp.diag(*d)
        mins = [M.extract(list(R), list(C)).det() for R in itertools.combinations(range(n), 3)
                for C in itertools.combinations(range(n), 3)]
        G = sp.groebner([sp.expand(q) for q in mins if sp.expand(q) != 0], *d, order='grevlex')
        check(f"D5: n={n} trial {trial}: rank(S-D)<=2 forces D=0 (reduced Groebner basis = {list(G.exprs)})",
              set(G.exprs) == set(d))

# ---------------- K4
r = sp.symbols('r1:5'); K = sp.symbols('K')
s1 = sum(r); s2 = sum(r[i]*r[j] for i, j in itertools.combinations(range(4), 2))
g = lambda t: t**3 - s1*t**2 + s2*t
pi = [sp.Mul(*[r[p] - r[q] for q in range(4) if q != p]) for p in range(4)]
dK = [al*be*pi[p]/(K + al*r[p] + be*g(r[p])) for p in range(4)]
SK = sp.Matrix(4, 4, lambda i, j: al + be*r[i]*r[j]) - sp.diag(*dK)
# exact check with K symbolic and (alpha, beta, r) at three rational data points
allz = True
for dat in ({al: 3, be: -2, r[0]: 0, r[1]: 1, r[2]: 3, r[3]: -2},
            {al: sp.Rational(1, 2), be: 5, r[0]: 2, r[1]: -1, r[2]: sp.Rational(1, 3), r[3]: 7},
            {al: -4, be: sp.Rational(3, 7), r[0]: 1, r[1]: 2, r[2]: 5, r[3]: -3}):
    SKd = SK.subs(dat)
    for R_ in itertools.combinations(range(4), 3):
        for C_ in itertools.combinations(range(4), 3):
            if sp.cancel(sp.together(SKd.extract(list(R_), list(C_)).det())) != 0:
                allz = False
check("K4: n=4, S = alpha 11^T + beta rr^T: all 3x3 minors of S - D_K vanish identically in K "
      "(3 rational data points; Hessian alone insufficient)", allz)
check("K4: D_K -> 0 as K -> oo", all(sp.limit(dk, K, sp.oo) == 0 for dk in dK))

# ---------------- ST
n11, n12, n21, n22, k, rho, sig = sp.symbols('n11 n12 n21 n22 k rho sigma')
E = (n11 + n21*rho)*sig - (n12 + n22*rho)
sol = sp.solve(sp.Poly(sp.expand(E - k*(sig - rho)), rho, sig).coeffs(), [n11, n12, n21, n22], dict=True)
check(f"ST: E == k(sigma-rho) identically  =>  N = k I  ({sol})",
      sol == [{n11: k, n12: 0, n21: 0, n22: k}])
# (sigma - rho) D(sigma) affine in sigma for two rho values => D constant (illustration, D poly deg <= 4)
dc = sp.symbols('c0:5'); Dp = sum(dc[i]*sig**i for i in range(5))
conds = []
for rv in (0, 1):
    pexpr = sp.Poly(sp.expand((sig - rv)*Dp), sig)
    conds += [pexpr.coeff_monomial(sig**j) for j in range(2, 6)]
solD = sp.solve(conds, dc[1:], dict=True)
check(f"ST: (sigma-rho)D(sigma) affine for rho=0,1 => D const  ({solD})",
      solD == [{dc[i]: 0 for i in range(1, 5)}])

# ---------------- GR
N1, N2, P1, P2 = [sp.Function(nm)(x[0], x[1], x[2], x[3]) for nm in ('N1', 'N2', 'P1', 'P2')]
Nr = N1 + rho*N2; Pr = P1 + rho*P2
qs = sp.expand(sp.diff(Nr, x[3])*Pr - Nr*sp.diff(Pr, x[3]))
check("GR: q_s(rho) has degree <= 2 in rho", sp.Poly(qs, rho).degree() <= 2)
# binary forms: l_N l_P0 = l_N0 l_P with N0, P0 non-proportional => N || N0
a1, a2, b1, b2 = sp.symbols('a1 a2 b1 b2')
N0 = (2, 3); P0 = (1, -1)
eq = sp.Poly(sp.expand((a1 + a2*rho)*(P0[0] + P0[1]*rho) - (N0[0] + N0[1]*rho)*(b1 + b2*rho)), rho).coeffs()
solb = sp.solve(eq, [a1, a2, b1, b2], dict=True)
check(f"GR: binary-form step, sample N0=(2,3), P0=(1,-1): N = t N0, P = t P0  ({solb})",
      all(sp.simplify(s_[a1]*N0[1] - s_.get(a2, a2)*N0[0]) == 0 for s_ in solb))

# ---------------- E2E
X = sp.symbols('x1:5', positive=True)
def minors(V1, V2, n):
    return {(p, q): sp.simplify(V1[p]*V2[q] - V1[q]*V2[p]) for p, q in itertools.combinations(range(n), 2)}
def grad(f_, n): return [sp.diff(f_, X[p]) for p in range(n)]
# (a) gauge competitor, n = 4: w1 = 2 z2 + 1, w2 = -z1/3
z1 = sum(sp.log(1 + X[p]) * (p + 1) for p in range(4)); z2 = sum(X[p]**2 + X[p] for p in range(4))
F = sp.exp(z1) + z2**3
w1 = 2*z2 + 1; w2 = -z1/3
Ft = ((w1 - 1)/2)**3 + sp.exp(-3*w2)
check("E2E(a): gauge competitor reproduces F", sp.simplify(F - Ft) == 0)
# (b) W_A2a at n=4 (violates A2): rotation competitor; structure lemma holds with h const, M rotation
z1 = sum(X[:4]); z2 = sum(t**2 for t in X[:4])
w1 = (3*z1 - 4*z2)/5; w2 = (4*z1 + 3*z2)/5
check("E2E(b): W_A2a z1^2+z2^2 = w1^2+w2^2 (n=4); excluded only by Phi''' != 0 in Lemma H6, first case",
      sp.expand(z1**2 + z2**2 - w1**2 - w2**2) == 0)
# (c) n = 3 E_mult competitor: pair ratio mu_12 = m'_12/m_12 is separable; the n = 3 obstruction is in Lemma H5
e_ = [1, 2, 3]
z1 = sum(sp.log(X[p]) for p in range(3)); z2 = sum(sp.log(X[p] + e_[p]) for p in range(3))
w1 = sum(sp.log(X[p] + 2*e_[p]) for p in range(3)); w2 = sum(sp.log(X[p] + sp.Rational(e_[p], 3)) for p in range(3))
res = sp.simplify(sp.exp(z1) + sp.exp(z2) - sp.exp(w1)/5 - 9*sp.exp(w2)/5)
check(f"E2E(c): n=3 E_mult identity, residual constant = {res}", sp.diff(res, X[0]) == 0)
mu = sp.simplify(minors(grad(w1, 3), grad(w2, 3), 3)[(0, 1)] / minors(grad(z1, 3), grad(z2, 3), 3)[(0, 1)])
sep = sp.simplify(sp.diff(sp.log(mu), X[0], X[1]))
check(f"E2E(c): n=3 witness: mu_12 IS separable (d1 d2 log mu_12 = {sep}); so H3/H4 structure can hold at n=3", sep == 0)
# H4 structure at n=3: V_p = h_p U_p M with M constant, h_p nonconstant; the obstruction is H5 (2 roots only)
A_, B_ = sp.symbols('A B')
Ms = []
hs = []
for p in range(3):
    up_ = [sp.diff(z1, X[p]), sp.diff(z2, X[p])]; vp_ = [sp.diff(w1, X[p]), sp.diff(w2, X[p])]
    h_ = sp.Function('h')(X[p])
    # solve v_jp = h (A_j u1p + B_j u2p) with h := (v_1p) / (A1 u1p + B1 u2p) and M normalised by first column
    cols = []
    for vj in vp_:
        # v_j / (u1, u2) combination modulo common h: ratio v_j/v_1 must be (A_j u1+B_j u2)/(A_1 u1+B_1 u2)
        cols.append(vj)
    hs.append(sp.simplify(vp_[0] * sp.Symbol('dummy')))
    # explicit: h_p = x(x+e)/((x+2e)(x+e/3)), M = [[1/3, 1/3*0+...]] checked by identity below
    e = e_[p]
    hp = X[p]*(X[p] + e)/((X[p] + 2*e)*(X[p] + sp.Rational(e, 3)))
    M = sp.Matrix([[sp.Rational(1, 3), 2], [sp.Rational(2, 3), -1]])   # columns j: v_j = h (M[0,j] u1 + M[1,j] u2)
    okp = all(sp.simplify(vp_[jj] - hp*(M[0, jj]*up_[0] + M[1, jj]*up_[1])) == 0 for jj in range(2))
    Ms.append(okp)
check("E2E(c): n=3 witness satisfies V_p = h_p U_p M with ONE constant M and nonconstant h_p "
      "(so at n=3 the proof breaks exactly at H5 Step 1: q_s has only 2 prescribed roots)", all(Ms))
print("ALL PASS" if ok else "SOME FAIL")
