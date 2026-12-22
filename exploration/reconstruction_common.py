"""Shared exact routines for the exact-data reconstruction check (exploration/verify_exact_reconstruction.py).

Everything is exact: symbolic derivatives of F (SymPy), evaluated at rational points chosen so that every
square root that occurs is rational; matrices over Q; eigenvectors over Q (or Q-bar when needed).

Notation (Section "Exact reconstruction" of the paper):
  g(x)   gradient of F,  X(x) off-diagonal Hessian (diagonal entries are NOT used),
  K(x)   rank-m core U^T D_alpha U, whose diagonal entries are obtained by the forcing formula (Lemma FORCE).
"""
import itertools
import sympy as sp

Q = sp.Rational


class Jet:
    """Symbolic gradient and Hessian of F; exact evaluation at a point (dict or list)."""

    def __init__(self, F, x):
        self.F, self.x, self.n = F, list(x), len(x)
        self.g = [sp.diff(F, v) for v in self.x]
        self.H = [[sp.diff(self.g[p], self.x[r]) for r in range(self.n)] for p in range(self.n)]

    def sub(self, pt):
        return {self.x[i]: pt[i] for i in range(self.n)}

    def at(self, pt):
        s = self.sub(pt)
        ev = lambda e: (lambda v: v if v.is_Rational else sp.simplify(v))(e.xreplace(s))
        g = [ev(e) for e in self.g]
        H = [[ev(self.H[p][r]) for r in range(self.n)] for p in range(self.n)]
        return g, H

    def at_sym(self, pt, p, y):
        """Gradient and Hessian along the line x = pt with x_p replaced by the symbol y (exact, symbolic in y)."""
        s = self.sub(pt); s[self.x[p]] = y
        g = [e.xreplace(s) for e in self.g]
        H = [[self.H[i][r].xreplace(s) for r in range(self.n)] for i in range(self.n)]
        return g, H


def force_diag(a, C, S, g, H):
    """Lemma FORCE: diagonal entry K_aa of the rank-m core from the (m+1)-minor of [X|g] with rows C+[a],
    columns S+[a]+[g]. det is affine in the (a,a) entry t: det Z(t) = det Z(0) + t*c.  Returns (t, c)
    with t = -det Z(0)/c; c = 0 means the formula is undefined at this point."""
    rows = list(C) + [a]
    cols = list(S) + [a]
    def Z(t):
        M = sp.zeros(len(rows), len(cols) + 1)
        for i, r in enumerate(rows):
            for j, c in enumerate(cols):
                M[i, j] = t if (r == a and c == a) else (H[r][c] if r != c else None)
            M[i, len(cols)] = g[r]
        return M
    for r in rows:
        for c in cols:
            assert not (r == c and r != a), 'diagonal entry other than (a,a) inside the forcing minor'
    D0 = sp.simplify(Z(0).det())
    c = sp.simplify(Z(1).det() - D0)
    if c == 0:
        return None, c
    return sp.simplify(-D0 / c), c


def force_diag_h(a, C, Cp, H):
    """Lemma FORCE (h-variant, n >= 2m+1, no gradient): rows [a]+C, columns [a]+Cp of X, C, Cp disjoint m-sets
    not containing a."""
    rows = [a] + list(C); cols = [a] + list(Cp)
    def Z(t):
        M = sp.zeros(len(rows), len(cols))
        for i, r in enumerate(rows):
            for j, c in enumerate(cols):
                M[i, j] = t if (r == a and c == a) else H[r][c]
        return M
    D0 = sp.simplify(Z(0).det()); c = sp.simplify(Z(1).det() - D0)
    if c == 0:
        return None, c
    return sp.simplify(-D0 / c), c


def core_block(rowsA, colsP, g, H, diag_rule):
    """K[rowsA, colsP]; diagonal entries via diag_rule(a) -> value."""
    M = sp.zeros(len(rowsA), len(colsP))
    for i, r in enumerate(rowsA):
        for j, c in enumerate(colsP):
            M[i, j] = diag_rule(r) if r == c else H[r][c]
    return M


def eig_real_simple(M):
    """Exact eigen-decomposition; returns list of (eigenvalue, eigenvector) if all eigenvalues are simple,
    else None. Eigenvectors are sympy column vectors."""
    ev = M.eigenvects()
    out = []
    for lam, mult, vecs in ev:
        if mult != 1:
            return None
        out.append((sp.simplify(lam), sp.simplify(vecs[0])))
    return out


def proportional(v, w):
    """Exact test: v and w (sequences) proportional (both nonzero)."""
    v = [sp.simplify(e) for e in v]; w = [sp.simplify(e) for e in w]
    n = len(v)
    for i in range(n):
        for j in range(i + 1, n):
            if sp.simplify(v[i] * w[j] - v[j] * w[i]) != 0:
                return False
    return any(e != 0 for e in v) and any(e != 0 for e in w)


def rational_sqrt_point(base, p, c_sum_others, t):
    """Point with x_p chosen so that c + x_p^2 is a rational square: x_p = (c/t - t)/2."""
    y = (Q(c_sum_others) / t - t) / 2
    pt = list(base); pt[p] = y
    return pt


# ---------------------------------------------------------------------------------------------------------------
# Known representations Theta of the test laws (reconstruction_laws.py), used ONLY to compare the output of the
# algorithm with the truth; the algorithm itself sees F only.
def known_theta(name):
    import sys, os
    sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
    from reconstruction_laws import laws
    L = laws()[name]; x = list(L['x']); F = L['F']; n = len(x)
    t = sp.Symbol('t')
    if name in ('I1', 'I2'):
        z = [sum(v**2 for v in x), sum(sp.log(v) for v in x)]
        Phi = [sp.sqrt(t), sp.exp(t)]
    elif name == 'I3':
        z = [sum(v**2 for v in x), sum(sp.log(v) for v in x), sum(x)]
        Phi = [sp.sqrt(t), sp.exp(t), 1 / (1 + t)]
    elif name == 'II1':
        z = [sum(v**2 for v in x)]; Phi = [sp.sqrt(t)]
    elif name == 'III2':
        z = [sp.log(x[0]) + sp.log(x[1]) - sp.log(x[2]), 2 * sp.log(x[3]) - sp.log(x[1]) - 2 * sp.log(x[2])]
        Phi = [-sp.exp(t), sp.exp(t) / 2]
    elif name == 'III3':
        z = [x[0]**2 + x[1]**2, x[2]**2 + x[3]**2]; Phi = [sp.sqrt(t), sp.sqrt(t)]
    else:
        raise KeyError(name)
    U = [[sp.diff(zq, v) for v in x] for zq in z]
    # sanity: F == sum Phi_q(z_q) (exact, symbolic)
    res = sp.simplify(sp.expand_log(F - sum(P.subs(t, zq) for P, zq in zip(Phi, z)), force=True))
    return dict(x=x, F=F, n=n, m=len(z), z=z, Phi=Phi, t=t, U=U, residual=res)
