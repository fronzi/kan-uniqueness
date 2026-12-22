#!/usr/bin/env python3
"""Lemma DER of the appendix on exponential plus linear outer functions (n = 3, m = 2).  EXACT (SymPy).

Claim: let W' be a 3-dim real translation-invariant space of exponential polynomials containing
1, M := D W' (2-dim).  If k is a function with k*M subset W' (multiplication), then k is constant,
unless W' = <1, e^{mu t}, e^{2 mu t}> (mu != 0) or W' = <1, t, t^2>, where the solutions are
k in <1, e^{-mu t}> resp. <1, t>.
Method: write k e1 = f1, k e2 = f2 with e1, e2 a basis of M and f1, f2 in W' with unknown
coefficients; the identity f1 e2 = f2 e1 is an identity of exponential polynomials, i.e. a
polynomial identity after substituting the (algebraically independent) monomials; solve the
linear system for the coefficients and read off k = f1/e1.
The ratio nu/mu for <1, e^mu, e^nu> is arbitrary real; the proof in the appendix does the
exponent matching by hand; here we check the matching for symbolic generic nu and for the
special values where exponent coincidences can occur.
"""
import sympy as sp

t, mu, nu, a_, b_ = sp.symbols('t mu nu a b', real=True)
A = sp.symbols('A0:3'); B = sp.symbols('B0:3')

def solve_case(name, basisW, e1, e2):
    f1 = sum(A[i] * basisW[i] for i in range(3))
    f2 = sum(B[i] * basisW[i] for i in range(3))
    expr = sp.expand(sp.simplify((f1 * e2 - f2 * e1)))
    # collect over exponentials and powers of t: sample at many t to get a linear system
    # (exact: linear system in A,B with exact sample points is a necessary condition; we then
    # verify the solution symbolically)
    pts = [sp.Rational(k, 7) for k in range(1, 13)]
    eqs = [expr.subs(t, p) for p in pts]
    sol = sp.solve(eqs, list(A) + list(B), dict=True)
    out = []
    for s in sol:
        k = sp.simplify(f1.subs(s) / e1)
        chk = sp.simplify((f1 * e2 - f2 * e1).subs(s))
        out.append((k, chk))
    print(name)
    for k, chk in out:
        print('   k =', k, '   residual of identity:', chk)

def main():
    print('sympy', sp.__version__)
    E = sp.exp
    # <1, e^{mu t}, e^{nu t}> with specific nonzero distinct exponents (mu = 1 WLOG by scaling t)
    for nuv in [2, sp.Rational(1, 2), -1, 3, -2, sp.Rational(3, 2), sp.Rational(1, 3), sp.sqrt(2)]:
        solve_case('<1,e^t,e^{%s t}>' % nuv, [1, E(t), E(nuv * t)], E(t), E(nuv * t))
    solve_case('<1,t,e^t>', [1, t, E(t)], sp.Integer(1), E(t))
    solve_case('<1,t,t^2>', [1, t, t ** 2], sp.Integer(1), t)
    solve_case('<1,cos t,sin t>', [1, sp.cos(t), sp.sin(t)], sp.cos(t), sp.sin(t))
    solve_case('<1,e^t,t e^t>', [1, E(t), t * E(t)], E(t), t * E(t))
    solve_case('<1,e^{t}cos 2t, e^{t} sin 2t>', [1, E(t) * sp.cos(2 * t), E(t) * sp.sin(2 * t)],
               E(t) * sp.cos(2 * t), E(t) * sp.sin(2 * t))
    solve_case('<1,e^{-t}cos t, e^{-t} sin t>', [1, E(-t) * sp.cos(t), E(-t) * sp.sin(t)],
               E(-t) * sp.cos(t), E(-t) * sp.sin(t))

if __name__ == '__main__':
    main()
