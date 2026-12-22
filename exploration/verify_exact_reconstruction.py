"""Exact-data run of the reconstruction of Section "Exact reconstruction" (ratio variant, Section "Exact examples"),
with exact derivatives, on the laws I1, III2, III3, I3 and II1, and comparison of the output with the known network
Theta up to the gauge G_0.  Exact (SymPy, rationals); one high-precision numerical residual check (mpmath, 30 digits)
labelled as evidence.

Run: python3 verify_exact_reconstruction.py [LAW ...] > verify_exact_reconstruction.log

The construction sees only F (through its symbolic derivatives).  The known Theta
(reconstruction_common.known_theta) is used only in the blocks marked COMPARE.
Steps:
  S2  diagonal of the core on A by the forcing formula (C = B, S = A minus a)
  S3  eigen-step  M = K_AA(x0) K_AA(x1)^{-1},  x1 = x0 off A
  S4  propagation off A along lines x0[p <- y]:  u^_{q,p}(y) = P_{q,p}/P_{q,ref_q},  P = T^{-1} K_{A,.}
  S5a A-columns via the B-side: P^B = U^_B^{-T} K_{B,.} along x0[a <- y]
  S5b (sparse fallback) re-eigen at x0[a <- y] and match rows by proportionality off a  (pointwise, III3)
  S6  phi^ = integral of u^;  S7  N^ = U^_A^{-T} g_A;  S8  Phi^ by a line integral;  S9  (E1), (E2), residual
"""
import sys, os
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
import sympy as sp
import mpmath as mp
from reconstruction_common import Jet, force_diag, core_block, eig_real_simple, proportional, known_theta, Q

mp.mp.dps = 30
print('sympy', sp.__version__, 'mpmath', mp.__version__)
y = sp.Symbol('y', positive=True)

CASES = {
    #        A          B          x0                      x1 (= x0 off A)            sample-y generator (t values)
    'I1':   ([0, 1],    [2, 3],    [1, 2, 2, 4],           [1, 2, 4, 10]),
    'III2': ([0, 3],    [1, 2],    [2, 3, 5, 7],           [2, Q(1, 2), Q(4, 3), 7]),
    'III3': ([0, 2],    [1, 3],    [12, 5, 8, 6],          [12, 9, 8, 15]),
    'I3':   ([0, 1, 2], [3, 4, 5], [1, 2, 3, 4, 5, 27],    [1, 2, 3, 4, 6, Q(31, 2)]),
    'II1':  ([0],       [1],       [1, 2, 2, 4],           [1, 2, 4, 10]),   # m = 1 sanity case
}


def S(e):
    return sp.simplify(sp.cancel(sp.together(e)))


def run(name):
    print('\n' + '=' * 100 + '\nLAW', name)
    T = known_theta(name)
    F, xs, n, m = T['F'], T['x'], T['n'], T['m']
    A, B, x0, x1 = CASES[name]
    J = Jet(F, xs)
    nonA = [p for p in range(n) if p not in A]
    nonB = [p for p in range(n) if p not in B]
    print('m = %d, n = %d, A = %s, B = %s, x0 = %s, x1 = %s' % (m, n, [a + 1 for a in A], [b + 1 for b in B], x0, x1))

    # ---- S2: forcing on A at x0, x1 ----------------------------------------------------------------------------
    def diagA(g, H):
        d = {}
        for a in A:
            Sa = [b for b in A if b != a]
            val, c = force_diag(a, B, Sa, g, H)
            if val is None:
                return None
            d[a] = val
        return d

    def diagB(g, H):
        d = {}
        for b in B:
            Sb = [a for a in B if a != b]
            val, c = force_diag(b, A, Sb, g, H)
            if val is None:
                return None
            d[b] = val
        return d

    jets = [J.at(x0), J.at(x1)]
    dA = [diagA(*jets[0]), diagA(*jets[1])]
    assert dA[0] is not None and dA[1] is not None, 'S2 failed: forcing denominator zero'
    KAA = [core_block(A, A, jets[j][0], jets[j][1], lambda a, j=j: dA[j][a]) for j in range(2)]
    print('S2 forcing denominators nonzero at x0, x1; K_AA(x1) det =', KAA[1].det())
    assert KAA[1].det() != 0

    # ---- S3: eigen-step ------------------------------------------------------------------------------------------
    M = KAA[0] * KAA[1].inv()
    ev = eig_real_simple(M)
    assert ev is not None, 'S3: repeated eigenvalue (retry other points)'
    lams = [l for l, _ in ev]
    assert all(l.is_real for l in lams), 'S3: non-real eigenvalue = certificate of non-existence'
    Tm = sp.Matrix.hstack(*[v for _, v in ev])
    W = Tm.inv()
    print('S3 eigenvalues of M (simple, real):', lams)

    # ---- S4: propagation off A -----------------------------------------------------------------------------------
    g0, H0 = jets[0]
    P0 = W * core_block(A, list(range(n)), g0, H0, lambda a: dA[0][a])        # m x n at x0
    # references: prefer r not in A (no forcing needed on lines), else a in A
    ref = []
    for q in range(m):
        cand = [p for p in nonA if P0[q, p] != 0] + [a for a in A if P0[q, a] != 0]
        ref.append(cand)
    Ub = [[S(P0[q, p] / P0[q, ref[q][0]]) for p in range(n)] for q in range(m)]   # base values, normalised

    def P_line(p, yy, rowsA, Wm, diag_fn, cols):
        """P = Wm K_{rowsA, cols} at x0[p <- yy] (symbolic yy allowed)."""
        g, H = J.at_sym(x0, p, yy)
        need_diag = any(c in rowsA for c in cols)
        d = diag_fn(g, H) if need_diag else {}
        Kb = core_block(rowsA, cols, g, H, lambda a: d[a])
        return Wm * Kb

    uhat = [[None] * n for _ in range(m)]
    for p in nonA:
        for q in range(m):
            r = next((c for c in ref[q] if c != p), None)
            cols = [p, r]
            Pl = P_line(p, y, A, W, diagA, cols)
            uhat[q][p] = S(Pl[q, 0] / Pl[q, 1] * Ub[q][r])
    print('S4 u^_{q,p}(y), p not in A:')
    for q in range(m):
        print('   q=%d:' % (q + 1), {p + 1: uhat[q][p] for p in nonA})

    # ---- S5a: A-columns through the B side -----------------------------------------------------------------------
    if A != B:
        UB = sp.Matrix([[Ub[q][b] for b in B] for q in range(m)])
        assert UB.det() != 0, 'S5a: U^_B(x0) singular'
        WB = UB.T.inv()
        dB0 = diagB(g0, H0)
        Pb0 = WB * core_block(B, list(range(n)), g0, H0, lambda b: dB0[b])
        for a in A:
            for q in range(m):
                # reference column for row q on the B-side: prefer A minus a or outside A u B (no forcing on B)
                cand = [c for c in nonB if c != a and Pb0[q, c] != 0] + [b for b in B if Pb0[q, b] != 0]
                r = cand[0]
                Pl = P_line(a, y, B, WB, diagB, [a, r])
                uhat[q][a] = S(Pl[q, 0] / Pl[q, 1] * Ub[q][r])
        print('S5a u^_{q,a}(y), a in A:')
        for q in range(m):
            print('   q=%d:' % (q + 1), {a + 1: uhat[q][a] for a in A})

    # ---- COMPARE inner derivatives with Theta up to gauge -------------------------------------------------------
    sub0 = J.sub(x0)
    Utrue0 = [[T['U'][q][p].xreplace(sub0) for p in range(n)] for q in range(m)]
    perm = []
    for q in range(m):
        hits = [r for r in range(m) if proportional(Ub[q], Utrue0[r])]
        assert len(hits) == 1, ('COMPARE: base row not matched', q, hits)
        perm.append(hits[0])
    kappa = [S(Utrue0[perm[q]][ref[q][0]]) for q in range(m)]
    ok_u = True
    for q in range(m):
        for p in range(n):
            truth = T['U'][perm[q]][p].xreplace({xs[p]: y}) / kappa[q]
            dif = S(uhat[q][p] - truth)
            ok_u &= (dif == 0)
    print('COMPARE perm (algorithm node -> Theta node):', [pi + 1 for pi in perm], ' kappa:', kappa)
    print('COMPARE u^_{q,p}(y) == u_{perm(q),p}(y)/kappa_q identically in y for all q, p:', ok_u)

    # ---- S6: inner functions -------------------------------------------------------------------------------------
    phihat = [[sp.integrate(uhat[q][p], (y, x0[p], xs[p])) for p in range(n)] for q in range(m)]
    zhat = [sum(phihat[q]) for q in range(m)]
    ok_z = all(S(sp.expand_log(zhat[q] - (T['z'][perm[q]] - T['z'][perm[q]].xreplace(sub0)) / kappa[q], force=True)) == 0
               for q in range(m))
    print('S6/COMPARE z^_q == (z_perm(q) - z_perm(q)(x0))/kappa_q identically:', ok_z)

    # ---- S7: outer derivatives N^ = U^_A(x_A)^{-T} g_A ----------------------------------------------------------
    UA = sp.Matrix([[uhat[q][a].xreplace({y: xs[a]}) for a in A] for q in range(m)])
    gA = sp.Matrix([J.g[a] for a in A])
    Nhat = UA.T.inv() * gA                        # symbolic in x
    # (E1): g_p == U^_p^T N^ for p not in A ; (E2): grad N^_q parallel to grad z^_q   -- exact at rational points
    test_pts = {'I1': [[1, 2, 2, 4], [2, 3, 6, 24], [1, 2, 4, 10], [3, 4, 12, 84]],
                'III2': [[2, 3, 5, 7], [Q(1, 2), 4, Q(3, 2), 2], [3, 1, 2, 5]],
                'III3': [[12, 5, 8, 6], [3, 4, 5, 12], [12, 9, 8, 15]],
                'I3': [[1, 2, 3, 4, 5, 27], [1, 2, 3, 4, 6, Q(31, 2)], [2, 3, 4, 5, 6, Q(43, 2)]],
                'II1': [[1, 2, 2, 4], [2, 3, 6, 24]]}[name]
    ok_E1 = ok_E2 = ok_N = True
    Uhat_full = [[uhat[q][p].xreplace({y: xs[p]}) for p in range(n)] for q in range(m)]
    for pt in test_pts:
        s = J.sub(pt)
        Nv = [S(Nhat[q].xreplace(s)) for q in range(m)]
        for p in nonA:
            lhs = J.g[p].xreplace(s)
            rhs = sum(Uhat_full[q][p].xreplace(s) * Nv[q] for q in range(m))
            ok_E1 &= (S(lhs - rhs) == 0)
        for q in range(m):
            dN = [sp.diff(Nhat[q], xs[p]).xreplace(s) for p in range(n)]
            uu = [Uhat_full[q][p].xreplace(s) for p in range(n)]
            for p in range(n):
                for p2 in range(p + 1, n):
                    ok_E2 &= (S(dN[p] * uu[p2] - dN[p2] * uu[p]) == 0)
            # COMPARE: N^_q == kappa_q Phi'_perm(q)(z_perm(q)(x))
            tr = kappa[q] * sp.diff(T['Phi'][perm[q]], T['t']).subs(T['t'], T['z'][perm[q]].xreplace(s))
            ok_N &= (S(Nv[q] - tr) == 0)
    print('S9 (E1) exact at %d points: %s;  (E2) exact: %s;  COMPARE N^_q == kappa_q Phi\'(z): %s'
          % (len(test_pts), ok_E1, ok_E2, ok_N))

    # ---- S8: outer functions by a line integral, and residual (numerical, evidence) ------------------------------
    # Phi^_q(s) on the line x0[p_q <- y]: Phi^_q(z^_q) = F(x0) [q=0] + int_{x0_p}^{y} N^_q u^_{q,p} dy
    resid = []
    Phih = []
    for q in range(m):
        pq = max((p for p in nonA if uhat[q][p] != 0), key=lambda p: x0[p])
        sline = J.sub(x0); sline[xs[pq]] = y
        integrand = S(Nhat[q].xreplace(sline) * uhat[q][pq])
        f_num = sp.lambdify(y, integrand, 'mpmath')
        zline = sp.lambdify(y, phihat[q][pq].xreplace({xs[pq]: y}), 'mpmath')
        Phih.append((pq, f_num, zline))
    Fn = sp.lambdify(xs, F, 'mpmath')
    zn = [sp.lambdify(xs, zhat[q], 'mpmath') for q in range(m)]
    import random
    random.seed(20261214)
    for trial in range(3):
        pt = [mp.mpf(x0[i]) * (1 + mp.mpf(random.uniform(-0.05, 0.05))) for i in range(n)]
        tot = mp.mpf(Fn(*[mp.mpf(v) for v in x0]))
        for q in range(m):
            pq, f_num, zline = Phih[q]
            target = zn[q](*pt)
            yq = mp.findroot(lambda yy: zline(yy) - target, mp.mpf(x0[pq]))
            tot += mp.quad(f_num, [mp.mpf(x0[pq]), yq])
        resid.append(abs(Fn(*pt) - tot))
    print('S8/S9 residual |F - sum Phi^_q(z^_q)| at 3 random points (30 digits, evidence):',
          [mp.nstr(r, 3) for r in resid])
    good = ok_u and ok_z and ok_E1 and ok_E2 and ok_N and max(resid) < mp.mpf(10)**-20
    print('RESULT', name, 'EXISTS, output in G_0.Theta:' if good else 'MISMATCH', good)
    return good


def s5b_demo():
    """Sparse fallback S5b on III3: re-eigen at x0[a <- y], match rows by proportionality off a, pointwise."""
    print('\n' + '=' * 100 + '\nS5b demo on III3 (only IND_A used for the A-columns)')
    T = known_theta('III3'); J = Jet(T['F'], T['x']); n, m = 4, 2
    A, B, x0, x1 = CASES['III3']
    def diagA(g, H):
        return {a: force_diag(a, B, [b for b in A if b != a], g, H)[0] for a in A}
    def P_at(pt, pt_partner):
        jt = [J.at(pt), J.at(pt_partner)]
        d = [diagA(*jt[0]), diagA(*jt[1])]
        K = [core_block(A, A, jt[j][0], jt[j][1], lambda a, j=j: d[j][a]) for j in range(2)]
        ev = eig_real_simple(K[0] * K[1].inv())
        Tm = sp.Matrix.hstack(*[v for _, v in ev])
        return Tm.inv() * core_block(A, list(range(n)), jt[0][0], jt[0][1], lambda a: d[0][a])
    P0 = P_at(x0, x1)
    s0 = J.sub(x0)
    U0 = [[T['U'][r][c].xreplace(s0) for c in range(n)] for r in range(m)]
    perm0 = [next(r for r in range(m) if proportional([P0[q, c] for c in range(n)], U0[r])) for q in range(m)]
    print('   base rows of P(x0) matched to Theta nodes:', [r + 1 for r in perm0])
    ok = True
    # a = 0 (p1); values y with 25 + y^2 a square: y = (25/t - t)/2 ... p1^2 + m1^2 must be square: m1 = 5
    for yv in [Q(25 - 1, 2), Q(25 * 1 - 4, 4), Q(25 - 9, 6)]:          # (25/t - t)/2 for t = 1, 2, 3
        pt = list(x0); pt[0] = yv; partner = list(x1); partner[0] = yv
        Py = P_at(pt, partner)
        for j in range(m):
            off = [c for c in range(n) if c != 0]
            hits = [q for q in range(m) if proportional([Py[j, c] for c in off], [P0[q, c] for c in off])]
            if len(hits) != 1:
                # rows of III3 vanish on most columns: match by the nonzero pattern off a, then by proportionality
                hits = [q for q in range(m) if all((Py[j, c] == 0) == (P0[q, c] == 0) for c in off)
                        and any(Py[j, c] != 0 for c in off)]
            assert len(hits) == 1
            q = hits[0]
            r = next(c for c in off if P0[q, c] != 0)
            ratio = S(Py[j, 0] / Py[j, r])               # u_{q,1}(y)/u_{q,r}(x0_r)
            truth = S(T['U'][perm0[q]][0].xreplace({T['x'][0]: yv}) / T['U'][perm0[q]][r].xreplace(J.sub(x0)))
            ok &= (ratio == truth)
            print('   y=%s: row %d matched to base row %d, ratio u_{q,1}(y)/u_{q,%d}(x0) = %s (truth %s)'
                  % (yv, j + 1, q + 1, r + 1, ratio, truth))
    print('S5b demo correct:', ok)
    return ok


if __name__ == '__main__':
    names = sys.argv[1:] or ['I1', 'III2', 'III3', 'I3', 'II1']
    res = {nm: run(nm) for nm in names}
    if 'III3' in names:
        res['S5b'] = s5b_demo()
    print('\nSUMMARY', res)
    print('ALL CHECKS PASSED' if all(res.values()) else 'SOME CHECK FAILED')
