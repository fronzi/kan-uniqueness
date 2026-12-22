#!/usr/bin/env python3
"""Exact checks of the tensor steps used to close Lemmas MIX, CAFF (cosh/trig) and Ba (cubic) of the
appendix on exponential plus linear outer functions (n = 3, m = 2).  SymPy, Groebner bases over Q.

Encoding.  On an input of dimension 3, V_s = <1, Y_s, W_s>; the letters Y_s, W_s are treated as
independent symbols (they are linearly independent functions together with 1, and a tensor
identity in V_1 (x) V_2 (x) V_3 is a polynomial identity, multilinear in the slots).  On a
dimension-2 input, W_s = k_s Y_s + c_s.  "mod additive" = discard monomials involving at most one
slot.  A competitor mode A_{j,s} is a generic element of V_s (unknown coefficients).

MIX-1  : inputs 1,2 dim 3, input 3 dim 2; POLE-1 gives A_{1,3} = Y_3, A_{2,3} = W_3 (scales into D).
MIX-2c : inputs 2,3 dim 2, consistent pairing A_{1,s} = Y_s, A_{2,s} = W_s (s = 2,3); POLE-1 also
         forces the one-slot components on inputs 2, 3 to be constant.
MIX-2m : inputs 2,3 dim 2, mixed pairing A_{1,2} = Y_2, A_{1,3} = W_3, A_{2,2} = W_2, A_{2,3} = Y_3.
Expected: MIX-1, MIX-2c: every solution has A_{1,1} prop. Y_1 and A_{2,1} prop. W_1 (and A_{j,2}
likewise in MIX-1) -> affine node.  MIX-2m: no solution.
CAFF-cosh: shapes of Y, W in <1, s, 1/s> with common root r; coefficients of s_p^{+-1} s_q^{+-1} s_r^0
must vanish; Groebner [1] expected for every pair of distinct shapes.
B-cubic: 2-slot equation  kappa*Ybar_p (x) Ybar_r + beta t(x)t = 3c (t^2 (x) t + t (x) t^2), Ybar = u t + v t^2,
v != 0 => c = 0.
"""
import itertools
import sympy as sp

def mod_additive_coeffs(expr, slotvars):
    """slotvars: list of 3 lists of symbols (the non-constant basis symbols of each slot).
    Return coefficients of monomials with >= 2 nonconstant slots."""
    allv = [v for sv in slotvars for v in sv]
    P = sp.Poly(sp.expand(expr), *allv)
    out = []
    for mon, co in P.terms():
        used = 0
        i = 0
        for sv in slotvars:
            if any(mon[i + k] for k in range(len(sv))):
                used += 1
            i += len(sv)
        if used >= 2:
            out.append(co)
    return out

def one_slot_coeffs(expr, slotvars, s):
    allv = [v for sv in slotvars for v in sv]
    P = sp.Poly(sp.expand(expr), *allv)
    out = []
    idx = [0, len(slotvars[0]), len(slotvars[0]) + len(slotvars[1])]
    for mon, co in P.terms():
        nz = [q for q in range(3) if any(mon[idx[q] + k] for k in range(len(slotvars[q])))]
        if nz == [s]:
            out.append(co)
    return out

def mix():
    Y = sp.symbols('Y1:4'); W = sp.symbols('W1:4')
    k = sp.symbols('k1:4'); c = sp.symbols('c1:4')
    C1, C2, D1, D2, u = sp.symbols('C1 C2 D1 D2 u')
    res = {}
    # ---------- MIX-1
    a = sp.symbols('a0:6'); b = sp.symbols('b0:6')
    W3 = k[2] * Y[2] + c[2]
    A1 = [a[0] + a[1] * Y[0] + a[2] * W[0], a[3] + a[4] * Y[1] + a[5] * W[1], Y[2]]
    A2 = [b[0] + b[1] * Y[0] + b[2] * W[0], b[3] + b[4] * Y[1] + b[5] * W[1], W3]
    F = C1 * Y[0] * Y[1] * Y[2] + C2 * W[0] * W[1] * W3
    G = F - D1 * A1[0] * A1[1] * A1[2] - D2 * A2[0] * A2[1] * A2[2]
    sv = [[Y[0], W[0]], [Y[1], W[1]], [Y[2]]]
    eqs = mod_additive_coeffs(G, sv) + [C1 * C2 * D1 * D2 * k[2] * c[2] * u - 1]
    gens = list(a) + list(b) + [D1, D2, u]
    Gb = sp.groebner(eqs, *gens, order='lex')
    # claim: a0 = a2 = a3 = a5 = 0 and b0 = b1 = b3 = b4 = 0 in the ideal
    claims = [a[0], a[2], a[3], a[5], b[0], b[1], b[3], b[4]]
    res['MIX-1'] = [Gb.reduce(cl)[1] == 0 for cl in claims]
    # ---------- MIX-2c
    a = sp.symbols('a0:3'); b = sp.symbols('b0:3')
    W2 = k[1] * Y[1] + c[1]; W3 = k[2] * Y[2] + c[2]
    A1 = [a[0] + a[1] * Y[0] + a[2] * W[0], Y[1], Y[2]]
    A2 = [b[0] + b[1] * Y[0] + b[2] * W[0], W2, W3]
    F = C1 * Y[0] * Y[1] * Y[2] + C2 * W[0] * W2 * W3
    G = F - D1 * sp.Mul(*A1) - D2 * sp.Mul(*A2)
    sv = [[Y[0], W[0]], [Y[1]], [Y[2]]]
    eqs = mod_additive_coeffs(G, sv) + one_slot_coeffs(G, sv, 1) + one_slot_coeffs(G, sv, 2)
    eqs += [C1 * C2 * D1 * D2 * k[1] * k[2] * c[1] * c[2] * u - 1]
    Gb = sp.groebner(eqs, *(list(a) + list(b) + [D1, D2, u]), order='lex')
    res['MIX-2c'] = [Gb.reduce(cl)[1] == 0 for cl in [a[0], a[2], b[0], b[1]]]
    # same without the one-slot conditions: shows they are needed
    eqs2 = mod_additive_coeffs(G, sv) + [C1 * C2 * D1 * D2 * k[1] * k[2] * c[1] * c[2] * u - 1]
    Gb2 = sp.groebner(eqs2, *(list(a) + list(b) + [D1, D2, u]), order='lex')
    res['MIX-2c without one-slot conditions (expect False somewhere)'] = \
        [Gb2.reduce(cl)[1] == 0 for cl in [a[0], a[2], b[0], b[1]]]
    # ---------- MIX-2m
    A1 = [a[0] + a[1] * Y[0] + a[2] * W[0], Y[1], W3]
    A2 = [b[0] + b[1] * Y[0] + b[2] * W[0], W2, Y[2]]
    G = F - D1 * sp.Mul(*A1) - D2 * sp.Mul(*A2)
    eqs = mod_additive_coeffs(G, sv) + [C1 * C2 * D1 * D2 * k[1] * k[2] * c[1] * c[2] * u - 1]
    Gb = sp.groebner(eqs, *(list(a) + list(b) + [D1, D2, u, C1, C2]), order='lex')
    res['MIX-2m (expect [1])'] = list(Gb.exprs) == [1]
    return res

def caff_cosh():
    s = sp.symbols('s1:4'); r = sp.symbols('r1:4')
    C1, C2, u = sp.symbols('C1 C2 u')
    def shapes(q):
        return [s[q] - r[q], 1 - r[q] / s[q], s[q] - 2 * r[q] + r[q] ** 2 / s[q]]
    ok = True
    for pat in itertools.product(itertools.permutations(range(3), 2), repeat=3):
        Yf = [shapes(q)[pat[q][0]] for q in range(3)]
        Wf = [shapes(q)[pat[q][1]] for q in range(3)]
        G = sp.expand((C1 * sp.Mul(*Yf) + C2 * sp.Mul(*Wf)) * s[0] * s[1] * s[2])
        P = sp.Poly(G, *s)
        eqs = []
        for (e1, e2, e3), co in P.terms():
            ex = (e1 - 1, e2 - 1, e3 - 1)
            if sum(1 for e in ex if e != 0) == 2:   # exactly one slot with exponent 0
                eqs.append(co)
        eqs.append(C1 * C2 * r[0] * r[1] * r[2] * u - 1)
        Gb = sp.groebner(eqs, C1, C2, u, *r, order='grevlex')
        if list(Gb.exprs) != [1]:
            ok = False
            print('   CAFF-cosh: not [1] for pattern', pat)
    return ok

def b_cubic():
    t2, t, kap, beta, c, u_, v_, w = sp.symbols('t2 t kap beta c u v w')
    # tensors in <t, t^2> (x) <t, t^2>, coordinates as 2x2 matrices, basis order (t, t^2)
    up, vp, ur, vr = sp.symbols('up vp ur vr')
    Yp = sp.Matrix([up, vp]); Yr = sp.Matrix([ur, vr])
    T = kap * Yp * Yr.T + beta * sp.Matrix([[1, 0], [0, 0]]) - 3 * c * sp.Matrix([[0, 1], [1, 0]])
    eqs = list(T) + [vp * vr * w - 1]
    Gb = sp.groebner(eqs, kap, beta, c, w, up, vp, ur, vr, order='lex')
    return Gb.reduce(c)[1] == 0

if __name__ == '__main__':
    print('sympy', sp.__version__)
    for kk, vv in mix().items():
        print(kk, vv)
    print('CAFF-cosh all patterns Groebner [1]:', caff_cosh())
    print('B-cubic forces c = 0:', b_cubic())
