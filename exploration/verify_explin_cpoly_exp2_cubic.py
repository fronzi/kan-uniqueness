#!/usr/bin/env python3
"""Lemma CPOLY of the appendix on exponential plus linear outer functions (n = 3, m = 2), second half: node 1 of type exp2, node 2 cubic.  EXACT (SymPy Groebner).
(First half, exp2 + exp2: verify_explin_cpoly_exp2_exp2.py.  cubic + cubic is excluded by hand in the
appendix: no logarithmic pieces, so (A4) fails.)
Identity to be satisfied exactly (see Lemma CPOLY):
  C1 prod y_s + C2 prod Y_s = D1 prod t_s + D1' prod t_s^2 + P(p1 t1 + p2 t2 + p3 t3),
  P(w) = c3 w^3 + c2 w^2 + c1 w + c0,  p_s != 0, C1 C2 != 0,
y_s, Y_s products of (t_s)^{m0} (t_s - rho_s)^{m1}, degree 1..2, exponent vectors independent,
<1,y_s,Y_s> 3-dim, a m_y + b m_Y = (c, 0) with a, b != 0 common to all inputs.
Groebner basis [1] = no complex solution.
"""
import itertools
import sympy as sp
t = sp.symbols('t1:4'); p = sp.symbols('p1:4'); rho = sp.symbols('rho1:4')
C1, C2, D1, D1p, c3, c2, c1, c0, u, v = sp.symbols('C1 C2 D1 D1p c3 c2 c1 c0 u v')
PATS = [m for m in itertools.product(range(3), repeat=2) if 1 <= sum(m) <= 2]
def poly_of(m, s): return t[s]**m[0]*(t[s]-rho[s])**m[1]
def dim3(pair):
    y = sp.Poly(sp.expand(poly_of(pair[0],0)), t[0]).all_coeffs()[::-1]; y += [0]*(3-len(y))
    Y = sp.Poly(sp.expand(poly_of(pair[1],0)), t[0]).all_coeffs()[::-1]; Y += [0]*(3-len(Y))
    return sp.simplify(sp.Matrix([[1,0,0],y,Y]).det()) != 0
def abok(tr):
    a,b,c = sp.symbols('a b c')
    eqs=[]
    for (my,mY) in tr: eqs += [a*my[0]+b*mY[0]-c, a*my[1]+b*mY[1]]
    for s in sp.linsolve(eqs,[a,b,c]):
        return not (s[0]==0 or s[1]==0)
    return False
pairs=[(my,mY) for my in PATS for mY in PATS if sp.Matrix([my,mY]).rank()==2]
pairs=[q for q in pairs if dim3(q)]
print('sympy', sp.__version__); print('patterns', len(pairs), pairs)
n=bad=0
for tri in itertools.combinations_with_replacement(range(len(pairs)),3):
    tr=[pairs[i] for i in tri]
    if not abok(tr): continue
    n+=1
    w = sum(p[s]*t[s] for s in range(3))
    lhs = C1*sp.Mul(*[poly_of(tr[s][0],s) for s in range(3)]) + C2*sp.Mul(*[poly_of(tr[s][1],s) for s in range(3)])
    rhs = D1*t[0]*t[1]*t[2] + D1p*(t[0]*t[1]*t[2])**2 + c3*w**3 + c2*w**2 + c1*w + c0
    eqs = list(sp.Poly(sp.expand(lhs-rhs),*t).coeffs()) + [C1*C2*u-1, p[0]*p[1]*p[2]*v-1]
    gens=[C1,C2,D1,D1p,c3,c2,c1,c0,u,v]+list(p)
    for s in range(3):
        if tr[s][0][1] or tr[s][1][1]:
            ws=sp.Symbol('w%d'%s); eqs.append(rho[s]*ws-1); gens += [rho[s],ws]
    G=sp.groebner(eqs,*gens,order='grevlex')
    if list(G.exprs)!=[1]:
        bad+=1; print('  Groebner != [1]:', tr)
print('triples passing divisor condition:', n, '; with Groebner != [1]:', bad)
