"""The closed forms (5'), (6') of Lemma "Closed forms", checked symbolically for a generic network with m = 2, n = 4
(independent symbols for N, alpha, V).

Checked identities (A = {1,2}, B = {3,4}); data of a generic 2-node network at one point: g_p = sum_q N_q v_qp,
X_pr = sum_q alpha_q v_qp v_qr (p != r), with N_q, alpha_q, v_qp independent symbols:
 (FORCE) the forced diagonal K_aa (Lemma "Forcing", C = B, S = A - a) equals sum_q alpha_q v_qa^2;
 (a) p not in A (p = 3, 4):  K[A,A](x)^{-1} X[A,p](x) = V_A^{-1} v_p(y)
 (b) a in A     (a = 1, 2):  X[A,B](x)^{-1} K[A,a](x) = V_B^{-1} v_a(y)          (K_aa(x) forced, X_{qa} off-diagonal)
 where V is the inner-derivative matrix (rows = nodes) evaluated at x.
 (c) at y = x0_p both closed forms with b := S W K[A,.](x0) return b_{.,p} (pure algebra, any F): checked on random
     rational matrices (seed fixed below).
The Hessian diagonal is represented by unrelated symbols Hdiag_p; it must not (and does not) occur.
Usage: python3 exploration/verify_closed_forms.py > exploration/verify_closed_forms.log
"""
import random
import sympy as sp

# generic network data at one point x: N_q = Phi_q'(z_q), alpha_q = Phi_q''(z_q), v_qp = f_qp'(x_p) (independent symbols)
Nn = sp.symbols('N1:3'); al = sp.symbols('alpha1:3')
V = sp.Matrix(2, 4, lambda q, p: sp.Symbol('v%d%d' % (q + 1, p + 1)))
g = [sum(Nn[q] * V[q, p] for q in range(2)) for p in range(4)]
H = [[sum(al[q] * V[q, i] * V[q, j] for q in range(2)) if i != j else sp.Symbol('Hdiag%d' % (i + 1)) for j in range(4)]
     for i in range(4)]          # the Hessian diagonal is an unrelated symbol: it must not be used
A, B = [0, 1], [2, 3]
s = sp.Symbol('s')


def forced(a, C, S):
    rows, cols = list(C) + [a], list(S) + [a]
    Z0 = sp.Matrix([[(H[r][c] if (r, c) != (a, a) else 0) for c in cols] + [g[r]] for r in rows])
    Y = sp.Matrix([[H[r][c] for c in S] + [g[r]] for r in C])
    return -Z0.det() / (-Y.det())


def minv(Mx):
    return Mx.adjugate() / Mx.det()


Kd = {a: forced(a, B, [q for q in A if q != a]) for a in A}
# sanity: the forced diagonal equals the true K_aa = sum_q Phi_q''(z_q) f_qa'^2 (Lemma FORCE(i))
for a in A:
    true = sum(al[q] * V[q, a] ** 2 for q in range(2))
    print('FORCE(i) a = %d: forced - true == 0:' % (a + 1), sp.cancel(sp.together(Kd[a] - true)) == 0)
KAA = sp.Matrix(2, 2, lambda i, j: Kd[A[i]] if i == j else H[A[i]][A[j]])
VA, VB = V[:, A], V[:, B]
ok = True
for p in B:
    lhs = minv(KAA) * sp.Matrix([H[a][p] for a in A])
    rhs = minv(VA) * V[:, p]
    d = [sp.cancel(sp.together(e)) for e in (lhs - rhs)]
    print('(a) p = %d: K[A,A]^{-1} X[A,p] - V_A^{-1} v_p == 0:' % (p + 1), all(e == 0 for e in d))
    ok &= all(e == 0 for e in d)
XAB = sp.Matrix(2, 2, lambda i, j: H[A[i]][B[j]])
for a in A:
    col = sp.Matrix([Kd[a] if q == a else H[q][a] for q in A])
    lhs = minv(XAB) * col
    rhs = minv(VB) * V[:, a]
    d = [sp.cancel(sp.together(e)) for e in (lhs - rhs)]
    print('(b) a = %d: X[A,B]^{-1} K[A,a] - V_B^{-1} v_a == 0:' % (a + 1), all(e == 0 for e in d))
    ok &= all(e == 0 for e in d)
print('Note: (a), (b) are identities between the data (g, off-diagonal X) of any <= 2-node network at one point x and its')
print('inner derivatives V(x); the closed forms use them at x = x0[p<-y], where V_A (p not in A) resp. V_B (a in A) equal')
print('the constants V_A(x0_A), V_B(x0_B).  The Hessian diagonal (symbols Hdiag) does not occur.')

# (c) algebraic identity at x0, random rational data (any F): b_A K0^{-1} K0[A,p] = b_{.,p} and b_B X0[A,B]^{-1} K0[A,a] = b_{.,a}
rng = random.Random(20261214)
okc = True
for trial in range(20):
    m, n = 2 + trial % 2, 6
    Ap, Bp = list(range(m)), list(range(m, 2 * m))
    K0 = sp.Matrix(m, n, lambda i, j: sp.Rational(rng.randint(-9, 9), rng.randint(1, 5)))
    W = sp.Matrix(m, m, lambda i, j: sp.Rational(rng.randint(-9, 9), rng.randint(1, 5)))
    P0 = W * K0
    if K0[:, Ap].det() == 0 or K0[:, Bp].det() == 0 or W.det() == 0 or any(P0[j, Bp[0]] == 0 for j in range(m)):
        continue
    Sd = sp.diag(*[1 / P0[j, Bp[0]] for j in range(m)])
    b = Sd * P0
    for p in range(n):
        if p in Ap:
            v = b[:, Bp] * K0[:, Bp].inv() * K0[:, p]
        else:
            v = b[:, Ap] * K0[:, Ap].inv() * K0[:, p]
        okc &= (v - b[:, p]) == sp.zeros(m, 1)
print('(c) identity at x0 on random rational data:', okc)
print('LEMMA CLOSED CHECKS:', 'PASS' if ok and okc else 'FAIL')
