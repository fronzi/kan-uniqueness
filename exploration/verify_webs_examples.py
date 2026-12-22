"""Exact verification of the examples W_A2a, W_A2b and W_A4 (two separate checks).

Check 1 (SymPy, symbolic): identity F_Theta == F_tildeTheta, hypotheses
(A1),(A2),(A4) for Theta (A3 follows from A4), and gauge
non-membership: for no permutation and no lambda is tilde z_{pi(q)} - lambda z_q
constant (solved exactly).
Check 2 (fractions.Fraction, no SymPy): the identity at 200 random rational
points of Omega (seed 7), with the KANs re-implemented directly from the
definition F = sum_q Phi_q(sum_p phi_{q,p}(x_p)).

Usage: python3 verify_webs_examples.py > verify_webs_examples.log
"""
import random
from fractions import Fraction as Fr
import sympy as sp

x = sp.symbols('x1:4')
S = sp.Symbol('s')


def check1(name, phi, Phi, tphi, tPhi, A2_expected=None):
    print(f"--- {name} (SymPy) ---")
    z = [sum(phi[q][p](x[p]) for p in range(3)) for q in range(2)]
    w = [sum(tphi[q][p](x[p]) for p in range(3)) for q in range(2)]
    F = sum(Phi[q](z[q]) for q in range(2))
    Ft = sum(tPhi[q](w[q]) for q in range(2))
    print("  F - tildeF simplifies to:", sp.simplify(sp.expand(F - Ft)))
    # (A1)
    u = [[sp.diff(phi[q][p](x[p]), x[p]) for p in range(3)] for q in range(2)]
    for a, b in ((0, 1), (0, 2), (1, 2)):
        print(f"  (A1) minor ({a+1},{b+1}) =", sp.factor(u[0][a] * u[1][b] - u[0][b] * u[1][a]))
    # (A2)
    for q in range(2):
        print(f"  (A2) Phi_{q+1}''' =", sp.diff(Phi[q](S), S, 3))
    # (A4): Wronskian of 1, phi_1p, phi_2p
    for p in range(3):
        f1, f2 = phi[0][p](x[p]), phi[1][p](x[p])
        W = sp.Matrix([[1, f1, f2], [0, sp.diff(f1, x[p]), sp.diff(f2, x[p])], [0, sp.diff(f1, x[p], 2), sp.diff(f2, x[p], 2)]]).det()
        print(f"  (A4) Wronskian(1,phi_1{p+1},phi_2{p+1}) =", sp.factor(W))
    # gauge non-membership
    lam = sp.Symbol('lam')
    match = {}
    for qq in range(2):
        for q in range(2):
            eqs = [sp.expand(sp.diff(w[qq] - lam * z[q], xi)) for xi in x]
            sol = sp.solve([c for e in eqs for c in sp.Poly(e, *x).coeffs()], lam, dict=True)
            sol = [d for d in sol if d[lam] != 0]
            match[(qq, q)] = bool(sol)
            print(f"  tilde z_{qq+1} - lam z_{q+1} constant (lam != 0): solutions {sol}")
    # G_0 needs a permutation pi with tilde z_{pi(q)} = lam_q z_q + const for BOTH q
    in_gauge = (match[(0, 0)] and match[(1, 1)]) or (match[(1, 0)] and match[(0, 1)])
    print("  NOT in G_0 . Theta:", not in_gauge)


def check2(name, phi, Phi, tphi, tPhi, box):
    rng = random.Random(7)
    bad = 0
    for _ in range(200):
        pt = [Fr(rng.randint(1, 10 ** 6), 10 ** 6) * (box[1] - box[0]) + box[0] for _ in range(3)]
        F = Fr(0)
        for q in range(2):
            zq = sum(phi[q][p](pt[p]) for p in range(3))
            F += Phi[q](zq)
        Ft = Fr(0)
        for q in range(2):
            wq = sum(tphi[q][p](pt[p]) for p in range(3))
            Ft += tPhi[q](wq)
        bad += (F != Ft)
    print(f"--- {name} (Fraction check, 200 points in {box}^3, seed 7): mismatches = {bad}")


def main():
    # Witness W_A2: A2 fails at both nodes (quadratic outer); rotation by the
    # Pythagorean angle (3/5, 4/5).  Theta satisfies A1, A3, A4.
    phi = [[lambda t: t] * 3, [lambda t: t ** 2] * 3]
    Phi = [lambda s: s ** 2, lambda s: s ** 2]
    tphi = [[lambda t: Fr(3, 5) * t - Fr(4, 5) * t ** 2 if isinstance(t, Fr) else sp.Rational(3, 5) * t - sp.Rational(4, 5) * t ** 2] * 3,
            [lambda t: Fr(4, 5) * t + Fr(3, 5) * t ** 2 if isinstance(t, Fr) else sp.Rational(4, 5) * t + sp.Rational(3, 5) * t ** 2] * 3]
    tPhi = Phi
    check1("W_A2a: Phi=s^2,s^2, rotation", phi, Phi, tphi, tPhi)
    check2("W_A2a", phi, Phi, tphi, tPhi, (Fr(1), Fr(2)))

    # Witness W_A2b: A2 fails at node 1 only, Phi_1 affine.
    Phi = [lambda s: s, lambda s: s ** 3]
    tphi = [[lambda t: t + t ** 2] * 3, [lambda t: t ** 2] * 3]
    tPhi = [lambda s: s, lambda s: s ** 3 - s]
    check1("W_A2b: Phi=s, s^3; shear z1 -> z1 + z2", phi, Phi, tphi, tPhi)
    check2("W_A2b", phi, Phi, tphi, tPhi, (Fr(1), Fr(2)))

    # Witness W_A4 (A4 fails at p = 1): exp-outer.
    # e^x[yz + (y+1)(z+2)] = e^x[y(3z/4 - 1/2) + (5y/4 + 1)(z + 2)], Omega=(0,1)x(1,2)x(1,2)
    # Check the identity of the bracket polynomials exactly; the exp factor is common.
    y, zz = sp.symbols('y z')
    lhs = y * zz + (y + 1) * (zz + 2)
    rhs = y * (sp.Rational(3, 4) * zz - sp.Rational(1, 2)) + (sp.Rational(5, 4) * y + 1) * (zz + 2)
    print("--- W_A4 bracket identity: lhs - rhs =", sp.expand(lhs - rhs))
    # as KANs: node factors log y + log z, log(y+1) + log(z+2) vs log y + log(3z/4-1/2), log(5y/4+1)+log(z+2)
    # positivity of the log arguments on Omega: 3z/4 - 1/2 > 0 for z in (1,2): min 1/4 > 0.
    print("    3z/4-1/2 at z=1:", sp.Rational(3, 4) - sp.Rational(1, 2), "(positive on (1,2))")
    rng = random.Random(7)
    bad = 0
    for _ in range(200):
        yy = 1 + Fr(rng.randint(1, 10 ** 6), 10 ** 6); z3 = 1 + Fr(rng.randint(1, 10 ** 6), 10 ** 6)
        bad += (yy * z3 + (yy + 1) * (z3 + 2)) != (yy * (Fr(3, 4) * z3 - Fr(1, 2)) + (Fr(5, 4) * yy + 1) * (z3 + 2))
    print("    Fraction check of the bracket at 200 points: mismatches =", bad)
    # gauge non-membership: tilde z for node 1 is x + log y + log(3z/4 - 1/2); compare with
    # z_1 = x + log y + log z and z_2 = x + log(y+1) + log(z+2): the z-parts log(3z/4-1/2)
    # are not lam*log z + c nor lam*log(z+2) + c (check second derivative ratios).
    Z = sp.Symbol('Z', positive=True)
    for g in (sp.log(Z), sp.log(Z + 2)):
        r = sp.simplify(sp.diff(sp.log(sp.Rational(3, 4) * Z - sp.Rational(1, 2)), Z) / sp.diff(g, Z))
        print(f"    d/dZ log(3Z/4-1/2) / d/dZ {g} = {r}  (non-constant => not affine-related)")


if __name__ == "__main__":
    main()
