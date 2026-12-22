# Lean 4 formalization of Theorem M

This folder contains a Lean 4 / Mathlib proof of Theorem M: identifiability of two-layer
real-analytic Kolmogorov–Arnold networks (KANs) modulo the gauge group, for `m ≥ 2` hidden
nodes and `n ≥ 2m` inputs.

## Files

| File | Content |
|---|---|
| `KANTheoremM.lean` | Definitions of the model and of the statement (`KAN`, `GaugeEquiv`, `Identifiable`, `A2`, `A4`, `IdentifiabilityHolds`, `TheoremM`) and the proof of `theoremM : TheoremM`. Namespace `KANGeneralizations`. |
| `Mathematician/KanIdentifiability/LemmaJ.lean` | Lemma J (uniqueness of a full-rank `m × m × 2` tensor decomposition) and the pencil lemma `monomial_of_pencil`. |
| `Mathematician/KanIdentifiability/Calculus.lean` | Mixed partial derivatives of a two-layer KAN along coordinate lines (`kan_second`, `kan_third`). |
| `Mathematician/KanIdentifiability/StageA.lean` | Algebraic core on a box (one permutation and constant scalings from the third-order and Hessian identities). |
| `Mathematician/KanIdentifiability/Theorem2.lean` | Theorem 2: identifiability modulo the gauge group under a non-degeneracy hypothesis (H1) on two disjoint `m`-sets of inputs and two further inputs, and (H2) `Φ_q‴ ≢ 0` (`kan_unique_mod_gauge`, `kan_width_minimal`). Namespace `KanIdentifiability`. |
| `lakefile.toml`, `lean-toolchain`, `lake-manifest.json` | Lake project with pinned versions. |

`KANTheoremM.lean` imports `Mathematician.KanIdentifiability.Theorem2`. The four library files
import only Mathlib and each other.

## Main theorem

```lean
def KANGeneralizations.TheoremM : Prop :=
  ∀ m n : ℕ, 2 ≤ m → 2 * m ≤ n → IdentifiabilityHolds m n

theorem KANGeneralizations.theoremM : TheoremM
```

In words. Let `m ≥ 2` and `n ≥ 2m`. Let `Ω = I_1 × … × I_n` be a product of nonempty open
intervals. Let `N` be a KAN with `m` hidden nodes, `F(x) = Σ_q Φ_q(z_q(x))` with
`z_q(x) = Σ_p φ_{q,p}(x_p)`, where every `φ_{q,p}` is real-analytic on `I_p`, and every `Φ_q` is
real-analytic on an open interval `J_q` that contains `z_q(Ω)`. Assume

* (A2) for every `q`, the third derivative `Φ_q‴` is not identically zero on `J_q`;
* (A4_m) for every input `p`, the functions `1, φ_{1,p}, …, φ_{m,p}` are linearly independent
  on `I_p`.

Then `N` is identifiable on `Ω` (`Identifiable`):

1. no real-analytic KAN with fewer than `m` hidden nodes has the same `F` on `Ω`;
2. every real-analytic KAN with `m` hidden nodes, inner functions `ψ_{q,p}`, outer functions
   `Ψ_q` and the same `F` on `Ω` is gauge equivalent to `N` (`GaugeEquiv`): there are a
   permutation `π` of the nodes, constants `λ_q ≠ 0`, `β_{q,p}`, and `d_q` with
   `Σ_q d_q = 0`, such that
   `ψ_{π q,p}(t) = λ_q φ_{q,p}(t) + β_{q,p}` for `t ∈ I_p`, and
   `Ψ_{π q}(λ_q z_q(x) + Σ_p β_{q,p}) = Φ_q(z_q(x)) + d_q` for `x ∈ Ω`.
   (In the Lean source the competitor is a second network `N'`, with fields `N'.φ` and `N'.Φ`;
   the prime there names the second network, not a derivative.)

An interval is encoded as an open, order-connected set (`IsOpenBox`). (A4_m) is stated in
explicit form; `A4_iff_linearIndependent` proves it equivalent to Mathlib's
`LinearIndependent`. `GaugeEquiv.eqOn_F` proves the converse direction: gauge-equivalent
networks have the same `F` on `Ω`.

The file contains two proofs of `TheoremM`. `theoremM` is a direct proof for all `n ≥ 2m`.
`theoremM_via_cases` proves the cases `n = 2m` and `n = 2m + 1` directly and takes the range
`n ≥ 2m + 2` from Theorem 2 (`identifiabilityHolds_of_two_mul_add_two_le`).

## Versions

| Item | Version |
|---|---|
| Lean | `v4.37.0-rc1` (commit `0b77e12952ad39077d80d8bd6b66d601f225c321`) |
| Lake | `5.0.0-src+0b77e12` |
| Mathlib | tag `v4.37.0-rc1`, commit `31ce06eaadf4a200c0e1407c5f10953cf606b8f8` |

The exact commits of Mathlib and of its dependencies are in `lake-manifest.json`.

## Build

With `elan` installed, from this folder:

```sh
lake exe cache get   # download the prebuilt Mathlib files for the pinned commit
lake build
```

`lake build` compiles the four library modules and `KANTheoremM.lean` (5 modules on top of
Mathlib; a few minutes on a laptop once Mathlib is available). It reports deprecation and
linter warnings and no errors. The `#print axioms` commands at the end of each file print
their output during the build.

## Axioms

```
'KANGeneralizations.theoremM' depends on axioms: [propext, Classical.choice, Quot.sound]
'KANGeneralizations.theoremM_via_cases' depends on axioms: [propext, Classical.choice, Quot.sound]
```

These are the three standard axioms of Lean's classical logic. No `sorry`, no additional axiom
and no `native_decide` is used. The same holds for every declaration listed in the
`#print axioms` commands of the five files (`injective_update_of_forall_ne` uses no axiom).
To print the axioms of the main theorem separately, compile a file containing

```lean
import KANTheoremM
#print axioms KANGeneralizations.theoremM
```
