"""Figures 'Hessian blocks' and 'exact reconstruction' of the paper (fig3_hessian_blocks, fig6_reconstruction).
Every plotted number is computed here from explicit formulas (double precision). Output: PDF and PNG files in
the folder figures_check/ next to this script. Run: python3 make_figures.py > make_figures.log"""
import os
import numpy as np, sympy as sp, matplotlib; matplotlib.use("Agg")
import matplotlib.pyplot as plt
from matplotlib.patches import FancyArrowPatch, Rectangle, FancyBboxPatch
plt.rcParams.update({"font.size": 9, "axes.spines.top": False, "axes.spines.right": False, "mathtext.fontset": "cm"})
BL, RD, GR, GY = "#1f5f8b", "#c1440e", "#3a7d44", "0.45"
OUT = os.path.join(os.path.dirname(os.path.abspath(__file__)), "figures_check"); os.makedirs(OUT, exist_ok=True)
def save(fig, name):
    fig.savefig(os.path.join(OUT, "%s.pdf" % name)); fig.savefig(os.path.join(OUT, "%s.png" % name), dpi=170); plt.close(fig)

# ---------- demo network (m = 2, n = 4) used in both figures ---------------------------------------------
x = sp.symbols("x1:5"); z1 = x[0]**2 + x[1] + x[2]**2 + 2 * x[3]; z2 = x[0] + x[1]**2 + x[2] + x[3]**3 / 3
Fs = 3 * sp.sin(z1 / 3) + sp.log(z2)
gfun = sp.lambdify(x, [sp.diff(Fs, v) for v in x], "numpy"); Hfun = sp.lambdify(x, sp.hessian(Fs, x), "numpy")
Utrue = lambda p, y: np.array([[2 * y, 1, 2 * y, 2][p], [1, 2 * y, 1, y**2][p]], float)
zf = sp.lambdify(x, [z1, z2], "numpy")
# ---------- Figure fig3_hessian_blocks: the Hessian and the blocks ------------------------------------------------------------
x0 = np.array([1.3, 1.6, 1.2, 1.7]); H = np.array(Hfun(*x0), float)
fig, ax = plt.subplots(1, 2, figsize=(7.2, 2.9), gridspec_kw={"width_ratios": [1, 1.25]})
im = ax[0].imshow(H, cmap="RdBu_r", vmin=-abs(H).max(), vmax=abs(H).max()); ax[0].set_xticks(range(4)); ax[0].set_yticks(range(4))
ax[0].set_xticklabels([r"$x_%d$" % i for i in range(1, 5)]); ax[0].set_yticklabels([r"$x_%d$" % i for i in range(1, 5)])
for i in range(4):
    ax[0].add_patch(Rectangle((i - .5, i - .5), 1, 1, fill=False, hatch="////", ec="k", lw=0))
    for j in range(4): ax[0].text(j, i, "%.2f" % H[i, j], ha="center", va="center", fontsize=7, bbox=dict(fc="white", ec="none", pad=0.6, alpha=0.8))
ax[0].add_patch(Rectangle((1.5, -.5), 2, 2, fill=False, ec=GR, lw=2.5)); ax[0].text(2.5, -0.75, r"block $A\times B$", color=GR, ha="center", fontsize=8)
ax[0].set_title("(a) Hessian of $F$ at one point", fontsize=9, loc="left", pad=16); ax[0].spines[:].set_visible(False)
ax[0].set_xlabel("hatched: diagonal (contains unknown $\\phi''$ terms)", fontsize=7)
a = ax[1]; a.axis("off"); a.set_xlim(0, 10); a.set_ylim(0, 6); a.set_title("(b) why $2m$ inputs ($m=2$)", fontsize=9, loc="left")
def row(y, n, lab, cols, note):
    a.text(0.1, y + 0.3, lab, fontsize=8, va="center")
    for i in range(n):
        a.add_patch(FancyBboxPatch((2.3 + 1.05 * i, y), 0.8, 0.6, boxstyle="round,pad=0.03", fc=cols[i], ec="k", lw=0.6)); a.text(2.7 + 1.05 * i, y + 0.3, r"$x_%d$" % (i + 1), ha="center", va="center", fontsize=8, color="white" if cols[i] != "white" else "k")
    a.text(2.3, y - 0.42, note, fontsize=7, color=GY, va="center")
row(4.4, 4, r"$n=4$", [BL, BL, RD, RD], r"two disjoint blocks $A$ (blue), $B$ (red): $H_{A,B}$ is $2\times2$, rank test works")
row(2.4, 3, r"$n=3$", [BL, BL, RD], r"only one input left for $B$: no $2\times2$ off-diagonal block")
row(0.5, 5, r"$n=5$", [BL, BL, RD, RD, "white"], r"one spare input: a shorter proof is available")
fig.tight_layout(); save(fig, "fig3_hessian_blocks")
print("fig3: Hessian at x0 =", x0.tolist(), "\n", np.round(H, 4))


# ---------- Figure fig6_reconstruction: exact reconstruction on the demo network (double precision) -----------------------------------------
A, B = [0, 1], [2, 3]
def force(pt, a_):
    g = np.array(gfun(*pt), float); X = np.array(Hfun(*pt), float); C = B; S = [q for q in A if q != a_]
    def Z(tv):
        M = np.zeros((3, 3)); rows = C + [a_]; cols = S + [a_]
        for i, r in enumerate(rows):
            for j, c in enumerate(cols): M[i, j] = tv if (r == a_ and c == a_) else X[r, c]
            M[i, 2] = g[r]
        return M
    d0 = np.linalg.det(Z(0.0)); ca = np.linalg.det(Z(1.0)) - d0; return -d0 / ca
def core(pt):
    g = np.array(gfun(*pt), float); X = np.array(Hfun(*pt), float); K = X[np.ix_(A, A)].copy()
    for i, a_ in enumerate(A): K[i, i] = force(pt, a_)
    return K, X, g
x0 = np.array([1.3, 1.6, 1.2, 1.7]); x1 = np.array([1.3, 1.6, 1.8, 1.1])
K0, X0, g0 = core(x0); K1, _, _ = core(x1); Hd = np.array(Hfun(*x0), float)
print("fig6 forced diagonal at x0: %s ; true sum_q alpha_q u_qa^2: computed below" % np.round(np.diag(K0), 6))
zz = zf(*x0); al = np.array([-np.sin(zz[0] / 3) / 3, -1 / zz[1]**2]); UA = np.column_stack([Utrue(p, x0[p]) for p in A])
print("fig6 true core diagonal: %s ; Hessian diagonal (differs, contains phi''): %s" % (np.round(np.diag(UA.T @ np.diag(al) @ UA), 6), np.round(np.diag(Hd)[:2], 6)))
Mm = K0 @ np.linalg.inv(K1); ev, T = np.linalg.eig(Mm); ev, T = ev.real, T.real; W = np.linalg.inv(T)
zz1 = zf(*x1); al1 = np.array([-np.sin(zz1[0] / 3) / 3, -1 / zz1[1]**2]); print("fig6 eigenvalues of M: %s ; true ratios alpha(x0)/alpha(x1): %s" % (np.round(np.sort(ev), 8), np.round(np.sort(al / al1), 8)))
P0 = W @ np.column_stack([K0, X0[np.ix_(A, B)]]); rj = [B[int(np.argmax(np.abs(P0[j, 2:])))] for j in range(2)]
b = np.diag([1 / P0[j, rj[j]] for j in range(2)]) @ P0; bA, bB = b[:, :2], b[:, 2:]
def uhat(p, yv):
    pt = x0.copy(); pt[p] = yv; K, X, g = core(pt)
    if p not in A: return bA @ np.linalg.solve(K, X[A, p])
    col = X[A, p].copy(); col[A.index(p)] = K[A.index(p), A.index(p)]; return bB @ np.linalg.solve(X[np.ix_(A, B)], col)
ys = np.linspace(1.02, 1.98, 49); UH = np.array([[uhat(p, yv) for yv in ys] for p in range(4)])     # (p, y, j)
# identify the permutation and scales from the truth (for the comparison only)
perm = []; kap = []
for j in range(2):
    errs = [np.abs(UH[rj[j], :, j] * Utrue(rj[j], x0[rj[j]])[q] - np.array([Utrue(rj[j], yv)[q] for yv in ys])).max() for q in range(2)]
    q = int(np.argmin(errs)); perm.append(q); kap.append(Utrue(rj[j], x0[rj[j]])[q])
fig, ax = plt.subplots(1, 3, figsize=(7.5, 2.7)); cols = [BL, RD]; err = 0
for j in range(2):
    for p, ls, mk in zip(range(4), ("-", "--", "-.", ":"), ("o", "s", "^", "v")):
        tr = np.array([Utrue(p, yv)[perm[j]] for yv in ys]) / kap[j]; err = max(err, np.abs(UH[p, :, j] - tr).max())
        ax[j].plot(ys, tr, color=cols[j], ls=ls, lw=1.0); ax[j].plot(ys[::6], UH[p, ::6, j], mk, color="k", ms=3.2, mfc="none", label=r"$p=%d$" % (p + 1))
    ax[j].set_title("(%s) node %d: inner derivatives" % ("ab"[j], j + 1), fontsize=9, loc="left"); ax[j].set_xlabel(r"$x_p$"); ax[j].legend(frameon=False, fontsize=6.5, ncol=1, loc="upper left", title="markers:\nreconstructed", title_fontsize=6.5, handletextpad=0.2)
ax[0].set_ylabel(r"$\hat u_{j,p}(x_p)$  (lines: truth$/\kappa_j$)")
print("fig6 max |u_hat - u_true/kappa| over 4 inputs x 49 points x 2 nodes = %.2e ; permutation %s ; kappa %s ; reference inputs %s" % (err, perm, kap, [r + 1 for r in rj]))
# outer derivatives along the line x0[4 <- y]: N_hat = U_A^{-T} g_A (U_A(x0_A) = b_A), versus kappa_j Phi'_pi(j)(z)
NH = []; TRU = []; ZT = []
for yv in ys:
    pt = x0.copy(); pt[3] = yv; g = np.array(gfun(*pt), float); NH.append(np.linalg.solve(bA.T, g[A])); zt = zf(*pt); dPhi = np.array([np.cos(zt[0] / 3), 1 / zt[1]])
    TRU.append([kap[j] * dPhi[perm[j]] for j in range(2)]); ZT.append([zt[perm[j]] for j in range(2)])
NH, TRU, ZT = np.array(NH), np.array(TRU), np.array(ZT)
for j in range(2): ax[2].plot(ZT[:, j], TRU[:, j], color=cols[j], lw=1.0); ax[2].plot(ZT[::4, j], NH[::4, j], "o", color="k", ms=3.2, mfc="none")
ax[2].set_title("(c) outer derivatives", fontsize=9, loc="left"); ax[2].set_xlabel(r"hidden coordinate $z_{\pi(j)}$"); ax[2].set_ylabel(r"$\hat N_j$  (lines: $\kappa_j\Phi'_{\pi(j)}$)")
print("fig6 max |N_hat - kappa Phi'| along the line = %.2e" % np.abs(NH - TRU).max())
fig.tight_layout(); save(fig, "fig6_reconstruction")
