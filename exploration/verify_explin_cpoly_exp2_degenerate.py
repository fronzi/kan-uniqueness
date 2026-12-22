#!/usr/bin/env python3
"""Lemma CPOLY of the appendix on exponential plus linear outer functions (n = 3, m = 2), third part: exp2 + exp2 where on some inputs the two bases are
proportional (r_s = 0, i.e. psi_{2,s} affine in psi_{1,s}).  EXACT (SymPy Groebner).
Per input either kind 'gen' (points 0, r_s != 0, rho_s; divisor condition
a m_y + b m_Y = (c1, c2, 0)) or kind 'deg' (r_s = 0; points 0, rho_s;
a m_y + b m_Y = (c1 + c2, 0)).  Triples containing at least one 'deg' input are tested here
(all-'gen' triples: verify_explin_cpoly_exp2_exp2.py).  Identity:
 C1 prod y + C2 prod Y = D1 prod t + D1' prod t^2 + D2 prod (t - r) + D2' prod (t - r)^2 + K.
"""
import itertools
import sympy as sp
t = sp.symbols('t1:4'); r = sp.symbols('r1:4'); rho = sp.symbols('rho1:4')
C1, C2, D1, D1p, D2, D2p, K, u = sp.symbols('C1 C2 D1 D1p D2 D2p K u')
a, b, c1, c2 = sp.symbols('a b c1 c2')
P3 = [m for m in itertools.product(range(3), repeat=3) if 1 <= sum(m) <= 2]
P2 = [m for m in itertools.product(range(3), repeat=2) if 1 <= sum(m) <= 2]
def pf(kind, m, s):
    if kind == 'gen': return t[s]**m[0]*(t[s]-r[s])**m[1]*(t[s]-rho[s])**m[2]
    return t[s]**m[0]*(t[s]-rho[s])**m[1]
def dim3(kind, pair):
    y = sp.Poly(sp.expand(pf(kind,pair[0],0)), t[0]).all_coeffs()[::-1]; y += [0]*(3-len(y))
    Y = sp.Poly(sp.expand(pf(kind,pair[1],0)), t[0]).all_coeffs()[::-1]; Y += [0]*(3-len(Y))
    return sp.simplify(sp.Matrix([[1,0,0],y,Y]).det()) != 0
def eqs_ab(kind, my, mY):
    if kind == 'gen': return [a*my[0]+b*mY[0]-c1, a*my[1]+b*mY[1]-c2, a*my[2]+b*mY[2]]
    return [a*my[0]+b*mY[0]-c1-c2, a*my[1]+b*mY[1]]
items = []
for kind, PP in (('gen', P3), ('deg', P2)):
    for my in PP:
        for mY in PP:
            if sp.Matrix([my, mY]).rank() == 2 and dim3(kind, (my, mY)):
                items.append((kind, my, mY))
print('sympy', sp.__version__, '; per-input items:', len(items))
n = bad = 0
for tri in itertools.combinations_with_replacement(range(len(items)), 3):
    tr = [items[i] for i in tri]
    if all(k == 'gen' for k, _, _ in tr): continue
    E = sum((eqs_ab(*x) for x in tr), [])
    ok = False
    for s in sp.linsolve(E, [a, b, c1, c2]):
        ok = not (s[0] == 0 or s[1] == 0)
    if not ok: continue
    n += 1
    rr = [r[s] if tr[s][0] == 'gen' else 0 for s in range(3)]
    lhs = C1*sp.Mul(*[pf(tr[s][0], tr[s][1], s) for s in range(3)]) + C2*sp.Mul(*[pf(tr[s][0], tr[s][2], s) for s in range(3)])
    rhs = D1*t[0]*t[1]*t[2] + D1p*(t[0]*t[1]*t[2])**2 + D2*sp.Mul(*[t[s]-rr[s] for s in range(3)]) + D2p*sp.Mul(*[(t[s]-rr[s])**2 for s in range(3)]) + K
    eqs = list(sp.Poly(sp.expand(lhs-rhs), *t).coeffs()) + [C1*C2*u-1]
    gens = [C1, C2, D1, D1p, D2, D2p, K, u]
    for s in range(3):
        k, my, mY = tr[s]
        if k == 'gen':
            ws = sp.Symbol('v%d'%s); eqs.append(r[s]*ws-1); gens += [r[s], ws]
            if my[2] or mY[2]:
                w = sp.Symbol('w%d'%s); eqs.append(rho[s]*(rho[s]-r[s])*w-1); gens += [rho[s], w]
        elif my[1] or mY[1]:
            w = sp.Symbol('w%d'%s); eqs.append(rho[s]*w-1); gens += [rho[s], w]
    G = sp.groebner(eqs, *gens, order='grevlex')
    if list(G.exprs) != [1]:
        bad += 1; print('  Groebner != [1]:', tr)
print('mixed triples passing divisor condition:', n, '; Groebner != [1]:', bad)
