#!/usr/bin/env python3
"""Lemma CPOLY of the appendix on exponential plus linear outer functions (n = 3, m = 2),
exp2 + exp2 with r_s != 0 on all inputs.  EXACT (SymPy Groebner) check.

Setting of CPOLY (after Lemmas DER and ADDpoly of the appendix): on every input s the space
V_s = <1, y_s, Y_s> equals <1, t_s, t_s^2> in a coordinate t_s; both competitor nodes are of
type exp2:  Psi_j = D_j e^{mu_j w} + D'_j e^{2 mu_j w} + gamma_j w, base g_{j,s} := e^{mu_j psi_{j,s}}
affine in t_s.  Coordinates: g_{1,s} = t_s, g_{2,s} = p_s (t_s - r_s), r_s != 0.
Lemma ADD-poly gives: y_s, Y_s are products of linear factors (t - root) whose roots are
0, r_s, or extra real roots rho with a*mult_rho(y) + b*mult_rho(Y) = 0, and
a*mult(y) + b*mult(Y) = (c_1, c_2) at (0, r_s), with a, b != 0 and (a, b, c_1, c_2) the same for
all s.  Exponent vectors of y_s and Y_s must be independent ((A4)), and <1, y_s, Y_s> 3-dim.

The tensor identity that must hold EXACTLY (difference additive and, by ADD-poly, constant):
   C1 prod y_s + C2 prod Y_s = D1 prod t_s + D1' prod t_s^2 + D2 prod (t_s - r_s)
                               + D2' prod (t_s - r_s)^2 + K.
(p_s absorbed into D2, D2'; leading constants of y, Y absorbed into C1, C2.)
For every admissible per-input pattern we compute a Groebner basis of the coefficient
equations together with C1*C2*u - 1 = 0, prod r_s * v - 1 = 0 (non-degeneracy) and
(rho - 0)(rho - r_s) w - 1 = 0 for extra roots.  Basis [1] means: no solution over C.
"""
import itertools, sys
import sympy as sp

t = sp.symbols('t1:4')
r = sp.symbols('r1:4')
rho = sp.symbols('rho1:4')
C1, C2, D1, D1p, D2, D2p, K, u, v = sp.symbols('C1 C2 D1 D1p D2 D2p K u v')

# a factor pattern: multiplicities at (0, r, rho), total degree 1 or 2
PATS = [m for m in itertools.product(range(3), repeat=3) if 1 <= sum(m) <= 2]

def admissible_pairs():
    out = []
    for my in PATS:
        for mY in PATS:
            # independence of exponent vectors
            M = sp.Matrix([my, mY])
            if M.rank() < 2:
                continue
            # <1, y, Y> 3-dim: at least one quadratic and not both affine; checked symbolically later
            out.append((my, mY))
    return out

def ab_condition(pairs):
    """For a triple of per-input pairs, decide if there exist a,b != 0, c1, c2 with
    a*my + b*mY = (c1, c2, 0) for every input.  Returns True/False."""
    a, b, c1, c2 = sp.symbols('a b c1 c2')
    eqs = []
    for (my, mY) in pairs:
        eqs += [a * my[0] + b * mY[0] - c1, a * my[1] + b * mY[1] - c2, a * my[2] + b * mY[2]]
    sol = sp.linsolve(eqs, [a, b, c1, c2])
    for s in sol:
        # parametric solution; check whether a and b can both be nonzero
        free = set().union(*[e.free_symbols for e in s])
        if s[0] == 0 or s[1] == 0:
            return False
        return True  # a, b nonzero for generic parameter values
    return False

def poly_of(m, s):
    return t[s] ** m[0] * (t[s] - r[s]) ** m[1] * (t[s] - rho[s]) ** m[2]

def check(triple):
    lhs = C1 * sp.Mul(*[poly_of(triple[s][0], s) for s in range(3)]) + \
          C2 * sp.Mul(*[poly_of(triple[s][1], s) for s in range(3)])
    rhs = D1 * t[0] * t[1] * t[2] + D1p * (t[0] * t[1] * t[2]) ** 2 + \
          D2 * sp.Mul(*[(t[s] - r[s]) for s in range(3)]) + \
          D2p * sp.Mul(*[(t[s] - r[s]) ** 2 for s in range(3)]) + K
    P = sp.Poly(sp.expand(lhs - rhs), *t)
    eqs = list(P.coeffs())
    eqs.append(C1 * C2 * u - 1)
    eqs.append(r[0] * r[1] * r[2] * v - 1)
    gens = [C1, C2, D1, D1p, D2, D2p, K, u, v] + list(r)
    for s in range(3):
        if triple[s][0][2] or triple[s][1][2]:
            w = sp.Symbol('w%d' % s)
            eqs.append(rho[s] * (rho[s] - r[s]) * w - 1)
            gens += [rho[s], w]
    G = sp.groebner(eqs, *gens, order='grevlex')
    return list(G.exprs) == [1]

def dim3(pair, s):
    y = sp.Poly(sp.expand(poly_of(pair[0], s)), t[s]).all_coeffs()[::-1]
    Y = sp.Poly(sp.expand(poly_of(pair[1], s)), t[s]).all_coeffs()[::-1]
    y += [0] * (3 - len(y)); Y += [0] * (3 - len(Y))
    M = sp.Matrix([[1, 0, 0], y, Y])
    return sp.simplify(M.det()) != 0

def main():
    pairs = admissible_pairs()
    pairs = [p for p in pairs if dim3(p, 0)]
    print('admissible per-input patterns (independent exponents, dim V_s = 3):', len(pairs))
    # canonical: the triple problem is symmetric under permuting inputs; enumerate multisets
    n_tested = n_sol = 0
    seen = set()
    for triple in itertools.combinations_with_replacement(range(len(pairs)), 3):
        tr = [pairs[i] for i in triple]
        if not ab_condition(tr):
            continue
        n_tested += 1
        ok_none = check(tr)
        if not ok_none:
            n_sol += 1
            print('  POSSIBLE SOLUTION (Groebner != [1]) for pattern', tr)
    print('triples passing the ADD divisor condition:', n_tested)
    print('triples with Groebner basis != [1]:', n_sol)

if __name__ == '__main__':
    print('sympy', sp.__version__)
    main()
