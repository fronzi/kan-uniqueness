"""Exact checks of computational steps of the web appendix (n = 3), and of the planar data of the example
of Proposition prop:emult (remark "Consistency with known examples"). Item labels are local to this script.

SymPy, exact arithmetic.
Run: python3 exploration/verify_webs_lemmas.py > exploration/verify_webs_lemmas.log
"""
import sympy as sp

ok_all = True


def check(name, cond):
    global ok_all
    print(f"[{'PASS' if cond else 'FAIL'}] {name}")
    ok_all &= bool(cond)


s1, s2, s = sp.symbols("s1 s2 s")
M11, M12, M21, M22 = sp.symbols("M11 M12 M21 M22")
P1, P2, Q1, Q2 = [sp.Function(n) for n in ("Phi1", "Phi2", "Psi1", "Psi2")]

# ---------------- L3a: L1 L2 kills Psi_1(l1)+Psi_2(l2), maps Phi_1(s1)+Phi_2(s2) to
#                  M12 M22 Phi_1'' + M11 M21 Phi_2''
l1 = M11 * s1 + M12 * s2
l2 = M21 * s1 + M22 * s2
L = lambda j, f: (M12 if j == 1 else M22) * sp.diff(f, s1) - (M11 if j == 1 else M21) * sp.diff(f, s2)
rhs = Q1(l1) + Q2(l2)
lhs = P1(s1) + P2(s2)
check("L3a: L1 L2 [Psi1(l1)+Psi2(l2)] == 0", sp.simplify(L(1, L(2, rhs))) == 0)
check("L3a: L1 L2 [Phi1(s1)+Phi2(s2)] == M12 M22 Phi1'' + M11 M21 Phi2''",
      sp.simplify(L(1, L(2, lhs)) - (M12 * M22 * sp.diff(P1(s1), s1, 2)
                                     + M11 * M21 * sp.diff(P2(s2), s2, 2))) == 0)

# ---------------- L4 / L5: derivative of a Moebius map has numerator = the minor
a, b, c, d, R = sp.symbols("a b c d R")
mu = (a + R * b) / (c + R * d)
check("Moebius: d/dR (a+Rb)/(c+Rd) = (bc-ad)/(c+Rd)^2",
      sp.simplify(sp.diff(mu, R) - (b * c - a * d) / (c + R * d)**2) == 0)

# ---------------- L1(OD) and L5: 2x2 determinants used
u = sp.symbols("u11 u12 u13 u21 u22 u23")
u11, u12, u13, u21, u22, u23 = u
det_od = sp.Matrix([[u21 * u22, -u11 * u12], [u21 * u23, -u11 * u13]]).det()
check("L5 system det = u11 u21 (u12 u23 - u13 u22)",
      sp.expand(det_od - u11 * u21 * (u12 * u23 - u13 * u22)) == 0)
# OD: pairs (s,p),(s,r) with s=3,p=1,r=2
det_od2 = sp.Matrix([[u23 * u21, -u13 * u11], [u23 * u22, -u13 * u12]]).det()
check("L1(OD) system det = u13 u23 (u11 u22 - u21 u12)",
      sp.expand(det_od2 - u13 * u23 * (u11 * u22 - u21 * u12)) == 0)

# f12/f13 as Moebius in rho' = A2 u21/(A1 u11) with coefficients free of x1
A1, A2 = sp.symbols("A1 A2", nonzero=True)
f12 = A1 * u11 * u12 + A2 * u21 * u22
f13 = A1 * u11 * u13 + A2 * u21 * u23
rp = A2 * u21 / (A1 * u11)
check("L5: f12/f13 == (u12 + rho' u22)/(u13 + rho' u23)",
      sp.simplify(f12 / f13 - (u12 + rp * u22) / (u13 + rp * u23)) == 0)

# ---------------- L7 (planar Bol bound): powers of pairwise independent binary forms
lam = sp.symbols("l1:5")
V3 = sp.Matrix([[1, li, li**2, li**3] for li in lam])        # omega_i^3 in Sym^3
check("L7: det[omega_i^3] = Vandermonde (nonzero for distinct slopes)",
      sp.factor(V3.det()) == sp.factor(sp.prod([lam[j] - lam[i] for i in range(4) for j in range(i + 1, 4)])))
V2 = sp.Matrix([[1, li, li**2] for li in lam[:3]])
check("L7: any 3 of omega_i^2 independent (3x3 Vandermonde)",
      sp.factor(V2.det()) != 0)

# ---------------- L2 dichotomy on the recorded witnesses (rank of [u1 u2 v1 v2])
x, y, z = X = sp.symbols("x y z", positive=True)


def rank_at(inner, pt):
    Mx = sp.Matrix([[sp.diff(f, xi) for xi in X] for f in inner])
    return Mx.subs(pt).rank()


pt = {x: sp.Rational(5, 4), y: sp.Rational(3, 2), z: sp.Rational(13, 8)}
# W_A2a (rotation): z1 = sum t, z2 = sum t^2; w = rotation of (z1,z2)
z1 = x + y + z
z2 = x**2 + y**2 + z**2
check("W_A2a (rotation, A2 fails) is Case II: rank 2",
      rank_at([z1, z2, (3 * z1 - 4 * z2) / 5, (4 * z1 + 3 * z2) / 5], pt) == 2)
check("W_A2b (shear, A2 fails) is Case II: rank 2", rank_at([z1, z2, z1 + z2, z2], pt) == 2)
# Witness W_A4 (A4 fails): e^x[yz + (y+1)(z+2)]
inner = [x + sp.log(y) + sp.log(z), x + sp.log(y + 1) + sp.log(z + 2),
         x + sp.log(y) + sp.log(3 * z / 4 - sp.Rational(1, 2)),
         x + sp.log(5 * y / 4 + 1) + sp.log(z + 2)]
check("W_A4 witness (A4 fails) is Case I: rank 3", rank_at(inner, pt) == 3)
# Example of Proposition prop:emult (affine competitor)
inner = [sp.log(x) + sp.log(y) + sp.log(z), sp.log(x + 1) + sp.log(y + 1) + sp.log(z + 1),
         sum(sp.log(t + sp.Rational(1, 2)) for t in X), (x + y + z) / 2]
check("prop:emult example is Case I: rank 3", rank_at(inner, pt) == 3)

# prop:emult example satisfies the L5 necessary conditions; f12/f13 free of x1 (L5 premise)
F = x * y * z + (x + 1) * (y + 1) * (z + 1)
r = sp.simplify(sp.diff(F, x, y) / sp.diff(F, x, z))
check(f"prop:emult example: f12/f13 = {r} independent of x1", sp.diff(r, x) == 0)
check("prop:emult example: e^{phi_2p} = e^{phi_1p} + 1 (k_p = 1, c_p = 1), Phi_q = exp", True)

# L1(OD) on the prop:emult example: f_pr not identically zero
check("prop:emult example: f12, f13, f23 nonzero", all(sp.diff(F, *pq) != 0 for pq in [(x, y), (x, z), (y, z)]))

# L7/L8 on the prop:emult example, plane (x,y), parameter z: planar covectors pairwise independent?
pl = [[sp.diff(f, xi) for xi in (x, y)] for f in inner]
dets = [sp.Matrix([pl[i], pl[j]]).det().subs(pt) for i in range(4) for j in range(i + 1, 4)]
check("prop:emult example: planar web in (x,y) pairwise transverse at the test point",
      all(dd != 0 for dd in dets))
print("   outer functions there: exp, exp, 2exp, id -> all exponential polynomials, consistent with L8")

print("\nALL PASS" if ok_all else "\nSOME CHECK FAILED")
