import Mathematician.KanIdentifiability.Theorem2

/-!
# Theorem M for every `n ≥ 2m`

Identifiability, modulo the gauge group `G₀`, of two-layer real-analytic Kolmogorov–Arnold
networks with `m ≥ 2` hidden nodes and `n ≥ 2m` inputs, under the assumptions (A2) and (A4_m).

The first part of the file states the model and the main statement (definitions `IsOpenBox`,
`KAN`, `KAN.z`, `KAN.F`, `KAN.IsAnalytic`, `GaugeEquiv`, `Identifiable`, `A2`, `A4`,
`IdentifiabilityHolds`, `TheoremM`), proves that the gauge preserves the network function,
rewrites (A4_m) as Mathlib linear independence, and deduces the range `n ≥ 2m + 2` from
Theorem 2 (module `Mathematician.KanIdentifiability.Theorem2`). The second part proves

* `identifiabilityHolds_of_two_mul_le : 2 ≤ m → 2 * m ≤ n → IdentifiabilityHolds m n`,
* `identifiabilityHolds_two_mul`, `identifiabilityHolds_two_mul_add_one` (the cases `n = 2m`,
  `n = 2m + 1`, which the reduction to Theorem 2 does not cover),
* `theoremM : TheoremM` (directly) and `theoremM_via_cases : TheoremM` (through
  `theoremM_of_cases`).

Formal route: Lemma GM with one constant row on sub-boxes
(`exists_point_det_cons_ne_zero`) → Lemma IND (`indDet_exists_ne_zero`) → Lemma LAM applied to
`H_A = U_A⁻¹ V_A` (constant on a box) → Hessian pencil `D_α = H D_γ Hᵀ` and its derivative →
monomiality (`KanIdentifiability.monomial_of_pencil`) → Steps 5–6 of the proof of Theorem 2
(`gauge_of_local_scale`); width minimality by padding (`kan_width_minimal_of_two_mul_le`).
-/

open Set Function

namespace KANGeneralizations

/-! ## The model -/

/-- `Ω = ∏_p I_p` is a product of nonempty open intervals (an interval of `ℝ` is encoded as an
order-connected set). -/
def IsOpenBox {n : ℕ} (I : Fin n → Set ℝ) : Prop :=
  ∀ p, IsOpen (I p) ∧ (I p).OrdConnected ∧ (I p).Nonempty

/-- A two-layer KAN with `k` hidden nodes and `n` inputs: inner functions `φ q p`, outer
functions `Φ q`, and for each node an interval `J q` on which `Φ q` is required to be analytic. -/
structure KAN (k n : ℕ) where
  φ : Fin k → Fin n → ℝ → ℝ
  Φ : Fin k → ℝ → ℝ
  J : Fin k → Set ℝ

namespace KAN

variable {k n : ℕ}

/-- Hidden coordinate `z_q(x) = Σ_p φ_{q,p}(x_p)`. -/
def z (N : KAN k n) (q : Fin k) (x : Fin n → ℝ) : ℝ := ∑ p, N.φ q p (x p)

/-- Network output `F(x) = Σ_q Φ_q(z_q(x))`. -/
def F (N : KAN k n) (x : Fin n → ℝ) : ℝ := ∑ q, N.Φ q (N.z q x)

/-- `N` is a real-analytic KAN on `Ω = ∏ I p`: every `J q` is an open interval containing
`z_q(Ω)`, every `φ q p` is analytic on `I p`, every `Φ q` is analytic on `J q`. -/
def IsAnalytic (N : KAN k n) (I : Fin n → Set ℝ) : Prop :=
  (∀ q, IsOpen (N.J q) ∧ (N.J q).OrdConnected) ∧
  (∀ q p, AnalyticOnNhd ℝ (N.φ q p) (I p)) ∧
  (∀ q, AnalyticOnNhd ℝ (N.Φ q) (N.J q)) ∧
  (∀ q, ∀ x ∈ univ.pi I, N.z q x ∈ N.J q)

end KAN

variable {m n : ℕ}

/-- `N' ∈ G₀ · N` (the gauge group `G₀`): a permutation `π` of nodes, `z_q ↦ λ_q z_q + β_q` with
`λ_q ≠ 0` and `β_q` split as constants `β_{q,p}` over the inputs, outer functions composed with
the inverse affine maps and shifted by constants `d_q` with `Σ d_q = 0`.  Inner relations are
required on `I p`; outer relations on the attained values `z_q(Ω)` only. -/
def GaugeEquiv (I : Fin n → Set ℝ) (N N' : KAN m n) : Prop :=
  ∃ π : Equiv.Perm (Fin m), ∃ lam : Fin m → ℝ, ∃ β : Fin m → Fin n → ℝ, ∃ d : Fin m → ℝ,
    (∀ q, lam q ≠ 0) ∧ (∑ q, d q = 0) ∧
    (∀ q p, ∀ t ∈ I p, N'.φ (π q) p t = lam q * N.φ q p t + β q p) ∧
    (∀ q, ∀ x ∈ univ.pi I,
      N'.Φ (π q) (lam q * N.z q x + ∑ p, β q p) = N.Φ q (N.z q x) + d q)

/-- "Identifiable": (i) no real-analytic competitor with fewer than `m`
nodes has the same `F` on `Ω`; (ii) every real-analytic competitor with `m` nodes and the same
`F` on `Ω` lies in `G₀ · N`.  (A competitor with `k < m` nodes padded by `ψ = 0, Ψ = 0` is the
`k`-node network of (i).) -/
def Identifiable (I : Fin n → Set ℝ) (N : KAN m n) : Prop :=
  (∀ k < m, ∀ N' : KAN k n, N'.IsAnalytic I → ¬ EqOn N'.F N.F (univ.pi I)) ∧
  (∀ N' : KAN m n, N'.IsAnalytic I → EqOn N'.F N.F (univ.pi I) → GaugeEquiv I N N')

/-- (A2): `Φ_q‴` is not identically zero on `J_q`, for every `q`. -/
def A2 (N : KAN m n) : Prop :=
  ∀ q, ∃ s ∈ N.J q, iteratedDeriv 3 (N.Φ q) s ≠ 0

/-- (A4_m): for every input `p`, the functions `1, φ_{1,p}, …, φ_{m,p}` are linearly
independent on `I_p` (explicit form; see `A4_iff_linearIndependent`). -/
def A4 (I : Fin n → Set ℝ) (N : KAN m n) : Prop :=
  ∀ p, ∀ c₀ : ℝ, ∀ c : Fin m → ℝ,
    (∀ t ∈ I p, c₀ + ∑ q, c q * N.φ q p t = 0) → c₀ = 0 ∧ ∀ q, c q = 0

/-- Conclusion of Theorem M for fixed `(m, n)`: on every box, every real-analytic `m`-node
network with (A2) and (A4_m) is identifiable. -/
def IdentifiabilityHolds (m n : ℕ) : Prop :=
  ∀ I : Fin n → Set ℝ, IsOpenBox I → ∀ N : KAN m n, N.IsAnalytic I → A2 N → A4 I N →
    Identifiable I N

/-- **Theorem M**: for `m ≥ 2` and `n ≥ 2m`, (A2) + (A4_m) imply
identifiability. Proved below as `theoremM`. -/
def TheoremM : Prop :=
  ∀ m n : ℕ, 2 ≤ m → 2 * m ≤ n → IdentifiabilityHolds m n

/-! ## Easy direction: the gauge preserves `F` -/

/-- Gauge-equivalent networks compute the same function on `Ω`. -/
theorem GaugeEquiv.eqOn_F {I : Fin n → Set ℝ} {N N' : KAN m n} (h : GaugeEquiv I N N') :
    EqOn N'.F N.F (univ.pi I) := by
  obtain ⟨π, lam, β, d, -, hd, hφ, hΦ⟩ := h
  intro x hx
  have hz : ∀ q, N'.z (π q) x = lam q * N.z q x + ∑ p, β q p := by
    intro q
    simp only [KAN.z, Finset.mul_sum, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun p _ => hφ q p (x p) (hx p (mem_univ p))
  calc N'.F x = ∑ q, N'.Φ (π q) (N'.z (π q) x) :=
        (Equiv.sum_comp π (fun j => N'.Φ j (N'.z j x))).symm
    _ = ∑ q, (N.Φ q (N.z q x) + d q) :=
        Finset.sum_congr rfl fun q _ => by rw [hz q, hΦ q x hx]
    _ = N.F x := by rw [Finset.sum_add_distrib, hd, add_zero]; rfl

/-- `G₀` contains the identity (sanity check of the definition). -/
theorem GaugeEquiv.refl (I : Fin n → Set ℝ) (N : KAN m n) : GaugeEquiv I N N :=
  ⟨Equiv.refl _, fun _ => 1, fun _ _ => 0, fun _ => 0, fun _ => one_ne_zero, by simp,
    fun q p t _ => by simp, fun q x _ => by simp⟩

/-! ## Bridge: (A4_m) as Mathlib linear independence -/

/-- The family `1, φ_{1,p}, …, φ_{m,p}` of functions on `I p`, indexed by `Option (Fin m)`
(`none ↦ 1`). -/
def a4Family (I : Fin n → Set ℝ) (N : KAN m n) (p : Fin n) :
    Option (Fin m) → (I p → ℝ) :=
  fun i t => i.elim (1 : ℝ) (fun q => N.φ q p t)

theorem A4_iff_linearIndependent (I : Fin n → Set ℝ) (N : KAN m n) :
    A4 I N ↔ ∀ p, LinearIndependent ℝ (a4Family I N p) := by
  refine forall_congr' fun p => ?_
  rw [Fintype.linearIndependent_iff]
  constructor
  · intro h g hg
    have key : ∀ t ∈ I p, g none + ∑ q, g (some q) * N.φ q p t = 0 := by
      intro t ht
      have := congrFun hg ⟨t, ht⟩
      simpa [Fintype.sum_option, a4Family] using this
    obtain ⟨h0, hq⟩ := h (g none) (fun q => g (some q)) key
    intro i
    cases i with
    | none => exact h0
    | some q => exact hq q
  · intro h c₀ c hc
    let g : Option (Fin m) → ℝ := fun i => i.elim c₀ c
    have hg : ∑ i, g i • a4Family I N p i = 0 := by
      funext t
      simpa [Fintype.sum_option, a4Family, g] using hc t t.2
    exact ⟨h g hg none, fun q => h g hg (some q)⟩

/-! ## Lemma GM (existential part) -/

/-- A multilinear form that vanishes when each argument runs through a spanning set vanishes
identically. -/
theorem multilinear_eq_zero_of_span {ι M : Type*} [Fintype ι] [DecidableEq ι]
    [AddCommGroup M] [Module ℝ M] (f : MultilinearMap (RingHom.id ℝ) (fun _ : ι => M) ℝ)
    (S : ι → Set M) (hS : ∀ i, Submodule.span ℝ (S i) = ⊤)
    (h : ∀ v : ι → M, (∀ i, v i ∈ S i) → f v = 0) (v : ι → M) : f v = 0 := by
  have key : ∀ T : Finset ι, ∀ v : ι → M, (∀ i, i ∉ T → v i ∈ S i) → f v = 0 := by
    intro T
    induction T using Finset.induction_on with
    | empty => exact fun v hv => h v fun i => hv i (by simp)
    | insert j T _ ih =>
      intro v hv
      have hlin : f.toLinearMap v j = 0 := by
        refine LinearMap.ext_on (hS j) ?_
        intro w hw
        simp only [MultilinearMap.toLinearMap_apply, LinearMap.zero_apply]
        refine ih _ fun i hi => ?_
        by_cases hij : i = j
        · subst hij
          simpa using hw
        · rw [Function.update_of_ne hij]
          exact hv i (by simp [hij, hi])
      have := LinearMap.congr_fun hlin (v j)
      simpa [MultilinearMap.toLinearMap_apply] using this
  exact key Finset.univ v fun i hi => absurd (Finset.mem_univ i) hi

/-- If `S_1, …, S_k ⊆ ℝ^k` all span `ℝ^k`, one can pick `v_i ∈ S_i` with `det[v_1; …; v_k] ≠ 0`. -/
theorem exists_mem_det_ne_zero {k : ℕ} (S : Fin k → Set (Fin k → ℝ))
    (hS : ∀ i, Submodule.span ℝ (S i) = ⊤) :
    ∃ v : Fin k → Fin k → ℝ, (∀ i, v i ∈ S i) ∧ (Matrix.of v).det ≠ 0 := by
  by_contra hcon
  push Not at hcon
  have h0 := multilinear_eq_zero_of_span
    (Matrix.detRowAlternating : (Fin k → ℝ) [⋀^Fin k]→ₗ[ℝ] ℝ).toMultilinearMap S hS
    (fun v hv => hcon v hv) (1 : Matrix (Fin k) (Fin k) ℝ)
  have h1 : (1 : Matrix (Fin k) (Fin k) ℝ).det = 0 := h0
  rw [Matrix.det_one] at h1
  exact one_ne_zero h1

/-- **Linear fullness**: under (A4_m) at input `p`, the values
`U_p(t) = (φ_{q,p}′(t))_q`, `t ∈ I_p`, span `ℝ^m`. -/
theorem span_deriv_eq_top {I : Set ℝ} (hIo : IsOpen I) (hIc : I.OrdConnected) (hIne : I.Nonempty)
    (φ : Fin m → ℝ → ℝ) (hφ : ∀ q, AnalyticOnNhd ℝ (φ q) I)
    (hA4 : ∀ c₀ : ℝ, ∀ c : Fin m → ℝ, (∀ t ∈ I, c₀ + ∑ q, c q * φ q t = 0) →
      c₀ = 0 ∧ ∀ q, c q = 0) :
    Submodule.span ℝ (range fun t : I => fun q => deriv (φ q) t) = ⊤ := by
  by_contra hne
  obtain ⟨f, hf0, hle⟩ := Submodule.exists_le_ker_of_lt_top _ (lt_top_iff_ne_top.2 hne)
  set c : Fin m → ℝ := fun q => f (fun j => if q = j then 1 else 0) with hc
  have hf : ∀ v, f v = ∑ q, c q * v q := by
    intro v
    rw [LinearMap.pi_apply_eq_sum_univ f v]
    refine Finset.sum_congr rfl fun q _ => ?_
    simp [hc, mul_comm]
  -- `Σ c_q φ_q′ = 0` on `I`
  have hder : ∀ t ∈ I, ∑ q, c q * deriv (φ q) t = 0 := by
    intro t ht
    have hmem : (fun q => deriv (φ q) t) ∈ LinearMap.ker f :=
      hle (Submodule.subset_span ⟨⟨t, ht⟩, rfl⟩)
    rw [LinearMap.mem_ker, hf] at hmem
    exact hmem
  set g : ℝ → ℝ := fun t => ∑ q, c q * φ q t with hg
  have hdiff : ∀ q, DifferentiableOn ℝ (φ q) I := fun q => (hφ q).differentiableOn
  have hgd : DifferentiableOn ℝ g I := by
    intro t ht
    exact (DifferentiableAt.differentiableWithinAt (by
      simp only [hg]
      exact DifferentiableAt.fun_sum fun q _ =>
        ((hdiff q t ht).differentiableAt (hIo.mem_nhds ht)).const_mul _))
  have hgder : EqOn (deriv g) 0 I := by
    intro t ht
    have hda : ∀ q, DifferentiableAt ℝ (φ q) t :=
      fun q => (hdiff q t ht).differentiableAt (hIo.mem_nhds ht)
    simp only [hg, Pi.zero_apply]
    rw [deriv_fun_sum fun q _ => (hda q).const_mul _]
    simp only [deriv_const_mul _ (hda _)]
    exact hder t ht
  obtain ⟨t₀, ht₀⟩ := hIne
  have hconst : ∀ t ∈ I, -g t₀ + ∑ q, c q * φ q t = 0 := by
    intro t ht
    have := hIo.is_const_of_deriv_eq_zero hIc.isPreconnected hgd hgder ht ht₀
    simp only [hg] at this ⊢
    linarith
  obtain ⟨-, hc0⟩ := hA4 _ c hconst
  apply hf0
  ext v
  simp [hf, hc0]

/-- **Lemma GM, existential form** (`k ≤ m` distinct inputs, `k` distinct rows):
under (A4_m) there is a point of `Ω` at which the `k × k` minor of the inner-derivative matrix
on inputs `e` and rows `r` is nonzero. -/
theorem exists_point_det_ne_zero {I : Fin n → Set ℝ} (hI : IsOpenBox I)
    (φ : Fin m → Fin n → ℝ → ℝ) (hφ : ∀ q p, AnalyticOnNhd ℝ (φ q p) (I p))
    (hA4 : ∀ p, ∀ c₀ : ℝ, ∀ c : Fin m → ℝ, (∀ t ∈ I p, c₀ + ∑ q, c q * φ q p t = 0) →
      c₀ = 0 ∧ ∀ q, c q = 0)
    {k : ℕ} (e : Fin k → Fin n) (he : Injective e) (r : Fin k → Fin m) (hr : Injective r) :
    ∃ x ∈ univ.pi I, (Matrix.of fun i j => deriv (φ (r j) (e i)) (x (e i))).det ≠ 0 := by
  classical
  -- spanning sets after restricting to the rows `r`
  let P : (Fin m → ℝ) →ₗ[ℝ] (Fin k → ℝ) := LinearMap.funLeft ℝ ℝ r
  have hP : Surjective P := LinearMap.funLeft_surjective_of_injective _ _ r hr
  let S : Fin k → Set (Fin k → ℝ) := fun i =>
    P '' range fun t : I (e i) => fun q => deriv (φ q (e i)) t
  have hS : ∀ i, Submodule.span ℝ (S i) = ⊤ := by
    intro i
    rw [Submodule.span_image, span_deriv_eq_top (hI (e i)).1 (hI (e i)).2.1 (hI (e i)).2.2
      (fun q => φ q (e i)) (fun q => hφ q (e i)) (hA4 (e i)), Submodule.map_top,
      LinearMap.range_eq_top]
    exact hP
  obtain ⟨v, hv, hdet⟩ := exists_mem_det_ne_zero S hS
  have hv' : ∀ i, ∃ s : I (e i), P (fun q => deriv (φ q (e i)) s) = v i := by
    intro i
    obtain ⟨y, ⟨s, rfl⟩, hy⟩ := hv i
    exact ⟨s, hy⟩
  choose t ht using hv'
  let x₀ : Fin n → ℝ := fun p => (hI p).2.2.some
  let x : Fin n → ℝ := extend e (fun i => ((t i : I (e i)) : ℝ)) x₀
  have hxe : ∀ i, x (e i) = (t i : ℝ) := fun i => he.extend_apply _ _ i
  refine ⟨x, ?_, ?_⟩
  · intro p _
    by_cases hp : ∃ i, e i = p
    · obtain ⟨i, rfl⟩ := hp
      rw [hxe i]
      exact (t i).2
    · simp only [x, extend_apply' _ _ _ hp]
      exact (hI p).2.2.some_mem
  · have hM : (Matrix.of fun i j => deriv (φ (r j) (e i)) (x (e i))) = Matrix.of v := by
      ext i j
      rw [Matrix.of_apply, Matrix.of_apply, ← ht i, hxe i]
      rfl
    rw [hM]
    exact hdet

/-! ## Theorem M for `n ≥ 2m + 2`, via Theorem 2 -/

/-- **Theorem M in the range `n ≥ 2m + 2`** (by reduction to
`KanIdentifiability.kan_unique_mod_gauge` and `KanIdentifiability.kan_width_minimal`).
This is the deduction of Theorem M from Theorem 2 in this range ((A4_m) ⇒ (H1) of
Theorem 2 when `n ≥ 2m + 2`).  It does NOT cover `n = 2m` or `n = 2m + 1`. -/
theorem identifiabilityHolds_of_two_mul_add_two_le (hm : 2 ≤ m) (hn : 2 * m + 2 ≤ n) :
    IdentifiabilityHolds m n := by
  intro I hI N hN hA2 hA4
  obtain ⟨hJ, hφ, hΦ, hz⟩ := hN
  -- index sets `A = {0..m-1}`, `B = {m..2m-1}`, `c₁ = 2m`, `c₂ = 2m+1`
  let eA : Fin m → Fin n := fun i => ⟨i, by omega⟩
  let eB : Fin m → Fin n := fun j => ⟨m + j, by omega⟩
  let c₁ : Fin n := ⟨2 * m, by omega⟩
  let c₂ : Fin n := ⟨2 * m + 1, by omega⟩
  have heA : Injective eA := fun i j h => Fin.ext (by simpa [eA] using congrArg Fin.val h)
  have heB : Injective eB := fun i j h => Fin.ext (by simpa [eB] using congrArg Fin.val h)
  have hc : c₁ ≠ c₂ := fun h => by simpa [c₁, c₂] using congrArg Fin.val h
  have hAB : ∀ i j, eA i ≠ eB j := fun i j h => by
    have := congrArg Fin.val h; simp [eA, eB] at this; omega
  have hAC : ∀ i, eA i ≠ c₁ ∧ eA i ≠ c₂ := fun i =>
    ⟨fun h => by have := congrArg Fin.val h; simp [eA, c₁] at this; omega,
     fun h => by have := congrArg Fin.val h; simp [eA, c₂] at this; omega⟩
  have hBC : ∀ j, eB j ≠ c₁ ∧ eB j ≠ c₂ := fun j =>
    ⟨fun h => by have := congrArg Fin.val h; simp [eB, c₁] at this; omega,
     fun h => by have := congrArg Fin.val h; simp [eB, c₂] at this; omega⟩
  have hA4' := hA4
  -- (H1) of Theorem 2, from (A4_m) (Lemma GM)
  have hdet : ∀ e : Fin m → Fin n, Injective e → ∃ x ∈ univ.pi I,
      (Matrix.of fun q i => deriv (N.φ q (e i)) (x (e i))).det ≠ 0 := by
    intro e he
    obtain ⟨x, hx, hne⟩ := exists_point_det_ne_zero hI N.φ hφ hA4' e he id injective_id
    refine ⟨x, hx, ?_⟩
    rw [← Matrix.det_transpose]
    exact hne
  have hminor : ∀ q q', q ≠ q' → ∃ x ∈ univ.pi I,
      deriv (N.φ q c₁) (x c₁) * deriv (N.φ q' c₂) (x c₂) -
        deriv (N.φ q c₂) (x c₂) * deriv (N.φ q' c₁) (x c₁) ≠ 0 := by
    intro q q' hqq'
    have he : Injective ![c₁, c₂] := by
      intro i j h
      fin_cases i <;> fin_cases j <;> simp_all [Ne.symm hc]
    have hr : Injective ![q, q'] := by
      intro i j h
      fin_cases i <;> fin_cases j <;> simp_all [Ne.symm hqq']
    obtain ⟨x, hx, hne⟩ := exists_point_det_ne_zero hI N.φ hφ hA4' ![c₁, c₂] he ![q, q'] hr
    refine ⟨x, hx, ?_⟩
    rw [Matrix.det_fin_two] at hne
    simp only [Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one] at hne
    intro h0
    apply hne
    linarith [h0]
  obtain ⟨xA, hxA, hdetA⟩ := hdet eA heA
  obtain ⟨xB, hxB, hdetB⟩ := hdet eB heB
  refine ⟨?_, ?_⟩
  · -- (i) no competitor with fewer nodes
    intro k hk N' hN' hF
    obtain ⟨hJ', hφ', hΦ', hz'⟩ := hN'
    exact KanIdentifiability.kan_width_minimal hm I hI N.φ N.Φ N.J hJ hφ hΦ hz eA eB heA heB
      c₁ c₂ hc hAB hAC hBC ⟨xA, hxA, hdetA⟩ ⟨xB, hxB, hdetB⟩ hminor hA2 hk N'.φ N'.Φ N'.J hJ'
      hφ' hΦ' hz' (fun x hx => (hF hx).symm)
  · -- (ii) every `m`-node competitor is in `G₀ · N`
    intro N' hN' hF
    obtain ⟨hJ', hφ', hΦ', hz'⟩ := hN'
    exact KanIdentifiability.kan_unique_mod_gauge hm I hI N.φ N.Φ N.J hJ hφ hΦ hz N'.φ N'.Φ
      N'.J hJ' hφ' hΦ' hz' eA eB heA heB c₁ c₂ hc hAB hAC hBC ⟨xA, hxA, hdetA⟩
      ⟨xB, hxB, hdetB⟩ hminor hA2 (fun x hx => (hF hx).symm)

/-- `TheoremM` reduces to the two cases `n = 2m` and `n = 2m + 1`. -/
theorem theoremM_of_cases
    (h : ∀ m : ℕ, 2 ≤ m → IdentifiabilityHolds m (2 * m) ∧ IdentifiabilityHolds m (2 * m + 1)) :
    TheoremM := by
  intro m n hm hn
  rcases Nat.lt_or_ge n (2 * m + 2) with hlt | hge
  · rcases Nat.lt_or_ge n (2 * m + 1) with hlt' | hge'
    · have : n = 2 * m := by omega
      subst this; exact (h m hm).1
    · have : n = 2 * m + 1 := by omega
      subst this; exact (h m hm).2
  · exact identifiabilityHolds_of_two_mul_add_two_le hm hge


open Matrix Filter Topology

/-! ## Theorem M for every `n ≥ 2m` -/

/-- A function on a product box that is invariant under changing any single coordinate inside
the box is constant on the box. -/
theorem eq_of_update_invariant {β : Type*} {V : Fin n → Set ℝ} (f : (Fin n → ℝ) → β)
    (hf : ∀ x ∈ univ.pi V, ∀ p, ∀ t ∈ V p, f (update x p t) = f x)
    {x : Fin n → ℝ} (hx : x ∈ univ.pi V) {y : Fin n → ℝ} (hy : y ∈ univ.pi V) : f x = f y := by
  classical
  have key : ∀ s : Finset (Fin n), f (fun p => if p ∈ s then y p else x p) = f x := by
    intro s
    induction s using Finset.induction_on with
    | empty => simp
    | insert a s ha ih =>
      have hmem : (fun p => if p ∈ s then y p else x p) ∈ univ.pi V := by
        intro p _
        by_cases h : p ∈ s
        · simp only [h, if_true]; exact hy p (mem_univ _)
        · simp only [h, if_false]; exact hx p (mem_univ _)
      have e : (fun p => if p ∈ insert a s then y p else x p) =
          update (fun p => if p ∈ s then y p else x p) a (y a) := by
        funext p
        by_cases h : p = a
        · subst h; simp
        · rw [update_of_ne h]; simp [Finset.mem_insert, h]
      rw [e, hf _ hmem a (y a) (hy a (mem_univ _)), ih]
  have := key Finset.univ
  simp only [Finset.mem_univ, if_true] at this
  exact this.symm

/-- Choice of `j` indices avoiding the range of `s`. -/
theorem exists_injective_avoid {k j : ℕ} (s : Fin k → Fin n) (h : k + j ≤ n) :
    ∃ e : Fin j → Fin n, Injective e ∧ ∀ i i', e i ≠ s i' := by
  classical
  set T : Finset (Fin n) := (Finset.univ.image s)ᶜ with hT
  have hcard : j ≤ T.card := by
    rw [hT, Finset.card_compl, Fintype.card_fin]
    have := Finset.card_image_le (s := Finset.univ) (f := s)
    rw [Finset.card_univ, Fintype.card_fin] at this
    omega
  obtain ⟨emb⟩ : Nonempty (Fin j ↪ T) :=
    Function.Embedding.nonempty_of_card_le (by simpa using hcard)
  refine ⟨fun i => (emb i).1, fun a b hab => emb.injective (Subtype.ext hab), fun i i' h => ?_⟩
  have h2 : (emb i : Fin n) ∉ Finset.univ.image s := Finset.mem_compl.mp (emb i).2
  exact h2 (Finset.mem_image.mpr ⟨i', Finset.mem_univ _, h.symm⟩)

/-- A ball box inside an open set. -/
theorem exists_ball_box {O : Set (Fin n → ℝ)} (hO : IsOpen O) {x0 : Fin n → ℝ} (hx0 : x0 ∈ O) :
    ∃ ε > 0, univ.pi (fun p => Metric.ball (x0 p) ε) ⊆ O := by
  obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.mp hO x0 hx0
  exact ⟨ε, hε, by rw [← ball_pi x0 hε]; exact hball⟩

/-- `det [r; v₁; …; v_k] ≠ 0` for a suitable choice of `v`, whenever `r ≠ 0`. -/
theorem exists_det_cons_ne_zero {k : ℕ} {r : Fin (k + 1) → ℝ} (hr : r ≠ 0) :
    ∃ v : Fin k → Fin (k + 1) → ℝ,
      (Matrix.of (Fin.cons r v : Fin (k + 1) → Fin (k + 1) → ℝ)).det ≠ 0 := by
  classical
  obtain ⟨j, hj⟩ : ∃ j, r j ≠ 0 := by
    by_contra h
    push Not at h
    exact hr (funext h)
  let v : Fin k → Fin (k + 1) → ℝ := fun i => Pi.single (j.succAbove i) 1
  refine ⟨v, ?_⟩
  have hli : LinearIndependent ℝ (Fin.cons r v : Fin (k + 1) → Fin (k + 1) → ℝ) := by
    rw [linearIndependent_finCons]
    refine ⟨?_, ?_⟩
    · have := (Pi.basisFun ℝ (Fin (k + 1))).linearIndependent.comp _
        (Fin.succAbove_right_injective (p := j))
      simpa [v, Function.comp_def, Pi.basisFun_apply] using this
    · intro hmem
      have hle : Submodule.span ℝ (range v) ≤ LinearMap.ker (LinearMap.proj j) := by
        rw [Submodule.span_le]
        rintro _ ⟨i, rfl⟩
        simp [v, Pi.single_apply, Fin.succAbove_ne j i]
      have := hle hmem
      simp at this
      exact hj this
  have hunit : IsUnit (Matrix.of (Fin.cons r v : Fin (k + 1) → Fin (k + 1) → ℝ)) :=
    Matrix.linearIndependent_row_iff_isUnit.mp hli
  exact ((Matrix.isUnit_iff_isUnit_det _).mp hunit).ne_zero

/-- Linearity of `det [v; W]` in the first row. -/
theorem det_cons_eq_sum {k : ℕ} (v : Fin (k + 1) → ℝ) (W : Fin k → Fin (k + 1) → ℝ) :
    (Matrix.of (Fin.cons v W : Fin (k + 1) → Fin (k + 1) → ℝ)).det =
      ∑ q, v q * (Matrix.of (Fin.cons (fun j => if q = j then (1 : ℝ) else 0) W :
        Fin (k + 1) → Fin (k + 1) → ℝ)).det := by
  let f : (Fin (k + 1) → ℝ) →ₗ[ℝ] ℝ :=
    (Matrix.detRowAlternating : (Fin (k + 1) → ℝ) [⋀^Fin (k + 1)]→ₗ[ℝ] ℝ).toMultilinearMap.toLinearMap
      (Fin.cons 0 W) 0
  have hf : ∀ w, f w = (Matrix.of (Fin.cons w W : Fin (k + 1) → Fin (k + 1) → ℝ)).det := by
    intro w
    simp only [f, MultilinearMap.toLinearMap_apply, Fin.update_cons_zero]
    rfl
  rw [← hf, LinearMap.pi_apply_eq_sum_univ f v]
  refine Finset.sum_congr rfl fun q _ => ?_
  rw [hf, smul_eq_mul]


/-! ### Linear fullness on subintervals and Lemma GM with a constant row -/

/-- Linear fullness on every open subinterval: under (A4_m) on `I`, the values
`U(t) = (φ_q′(t))_q`, `t ∈ V`, span `ℝ^m` for every nonempty open `V ⊆ I`. -/
theorem span_deriv_sub_eq_top {I V : Set ℝ} (hIo : IsOpen I) (hIc : I.OrdConnected)
    (hIne : I.Nonempty) (hVo : IsOpen V) (hVne : V.Nonempty) (hVI : V ⊆ I)
    (φ : Fin m → ℝ → ℝ) (hφ : ∀ q, AnalyticOnNhd ℝ (φ q) I)
    (hA4 : ∀ c₀ : ℝ, ∀ c : Fin m → ℝ, (∀ t ∈ I, c₀ + ∑ q, c q * φ q t = 0) →
      c₀ = 0 ∧ ∀ q, c q = 0) :
    Submodule.span ℝ (range fun t : V => fun q => deriv (φ q) t) = ⊤ := by
  have htop := span_deriv_eq_top hIo hIc hIne φ hφ hA4
  by_contra hne
  obtain ⟨f, hf0, hle⟩ := Submodule.exists_le_ker_of_lt_top _ (lt_top_iff_ne_top.2 hne)
  apply hf0
  set g : ℝ → ℝ := fun t => f (fun q => deriv (φ q) t) with hg
  have hgeq : g = fun t => ∑ q, f (fun j => if q = j then 1 else 0) * deriv (φ q) t := by
    funext t
    simp only [hg]
    rw [LinearMap.pi_apply_eq_sum_univ f]
    simp [smul_eq_mul, mul_comm]
  have hgana : AnalyticOnNhd ℝ g I := by
    rw [hgeq]
    intro t ht
    exact Finset.analyticAt_fun_sum _ fun q _ => analyticAt_const.fun_mul ((hφ q).deriv t ht)
  obtain ⟨t0, ht0⟩ := hVne
  have hzero : EqOn g 0 I :=
    hgana.eqOn_zero_of_preconnected_of_eventuallyEq_zero hIc.isPreconnected (hVI ht0) (by
      filter_upwards [hVo.mem_nhds ht0] with t ht
      exact LinearMap.mem_ker.mp (hle (Submodule.subset_span ⟨⟨t, ht⟩, rfl⟩)))
  have hker : Submodule.span ℝ (range fun t : I => fun q => deriv (φ q) t) ≤
      LinearMap.ker f := by
    rw [Submodule.span_le]
    rintro _ ⟨⟨t, ht⟩, rfl⟩
    exact LinearMap.mem_ker.mpr (hzero ht)
  rw [htop] at hker
  exact LinearMap.ext fun v => by simpa using hker (Submodule.mem_top (x := v))

/-- **Lemma GM with one constant row** (`k = m − 1`, one constant vector `r ≠ 0`),
on an arbitrary open sub-box `∏ V_p ⊆ ∏ I_p`. -/
theorem exists_point_det_cons_ne_zero {k : ℕ} {I V : Fin n → Set ℝ} (hI : IsOpenBox I)
    (hVo : ∀ p, IsOpen (V p)) (hVne : ∀ p, (V p).Nonempty) (hVI : ∀ p, V p ⊆ I p)
    (φ : Fin (k + 1) → Fin n → ℝ → ℝ) (hφ : ∀ q p, AnalyticOnNhd ℝ (φ q p) (I p))
    (hA4 : ∀ p, ∀ c₀ : ℝ, ∀ c : Fin (k + 1) → ℝ, (∀ t ∈ I p, c₀ + ∑ q, c q * φ q p t = 0) →
      c₀ = 0 ∧ ∀ q, c q = 0)
    {r : Fin (k + 1) → ℝ} (hr : r ≠ 0) (s : Fin k → Fin n) (hs : Injective s) :
    ∃ x ∈ univ.pi V, (Matrix.of (Fin.cons r (fun i q => deriv (φ q (s i)) (x (s i))) :
      Fin (k + 1) → Fin (k + 1) → ℝ)).det ≠ 0 := by
  classical
  let S : Fin k → Set (Fin (k + 1) → ℝ) := fun i =>
    range fun t : V (s i) => fun q => deriv (φ q (s i)) t
  have hS : ∀ i, Submodule.span ℝ (S i) = ⊤ := fun i =>
    span_deriv_sub_eq_top (hI (s i)).1 (hI (s i)).2.1 (hI (s i)).2.2 (hVo (s i)) (hVne (s i))
      (hVI (s i)) _ (fun q => hφ q (s i)) (hA4 (s i))
  let f := (Matrix.detRowAlternating :
    (Fin (k + 1) → ℝ) [⋀^Fin (k + 1)]→ₗ[ℝ] ℝ).toMultilinearMap.curryLeft r
  have hfv : ∀ v, f v = (Matrix.of (Fin.cons r v : Fin (k + 1) → Fin (k + 1) → ℝ)).det := by
    intro v
    simp only [f, MultilinearMap.curryLeft_apply]
    rfl
  obtain ⟨v₀, hv₀⟩ := exists_det_cons_ne_zero hr
  have hex : ∃ v : Fin k → Fin (k + 1) → ℝ, (∀ i, v i ∈ S i) ∧ f v ≠ 0 := by
    by_contra hcon
    push Not at hcon
    exact hv₀ ((hfv v₀).symm.trans (multilinear_eq_zero_of_span f S hS hcon v₀))
  obtain ⟨v, hv, hfne⟩ := hex
  have hv' : ∀ i, ∃ t : V (s i), (fun q => deriv (φ q (s i)) t) = v i := fun i => hv i
  choose t ht using hv'
  let x0 : Fin n → ℝ := fun p => (hVne p).some
  let x : Fin n → ℝ := extend s (fun i => ((t i : V (s i)) : ℝ)) x0
  have hxs : ∀ i, x (s i) = (t i : ℝ) := fun i => hs.extend_apply _ _ i
  refine ⟨x, ?_, ?_⟩
  · intro p _
    by_cases hp : ∃ i, s i = p
    · obtain ⟨i, rfl⟩ := hp
      rw [hxs i]
      exact (t i).2
    · simp only [x, extend_apply' _ _ _ hp]
      exact (hVne p).some_mem
  · rw [← hfv]
    have : (fun i q => deriv (φ q (s i)) (x (s i))) = v := by
      funext i q
      rw [← ht i, hxs i]
    rw [this]
    exact hfne


/-! ### Lemma IND -/

open KanIdentifiability in
/-- Chain rule along a coordinate line for `g ∘ z_q`. -/
theorem hasDerivAt_comp_innerSum {φ : Fin m → Fin n → ℝ → ℝ} {g : ℝ → ℝ} (q : Fin m)
    (x : Fin n → ℝ) (p : Fin n) (hφ : DifferentiableAt ℝ (φ q p) (x p))
    (hg : DifferentiableAt ℝ g (innerSum φ q x)) :
    HasDerivAt (fun t => g (innerSum φ q (update x p t)))
      (deriv g (innerSum φ q x) * deriv (φ q p) (x p)) (x p) := by
  have hc : HasDerivAt g (deriv g (innerSum φ q x)) (innerSum φ q (update x p (x p))) := by
    rw [update_eq_self]
    exact hg.hasDerivAt
  exact hc.comp (x p) (hasDerivAt_innerSum_update φ q x p hφ)

open KanIdentifiability in
/-- Analyticity of `y ↦ det [r(y); W(y)]`. -/
theorem analyticAt_det_cons {k : ℕ} {x : Fin n → ℝ} (r : (Fin n → ℝ) → Fin (k + 1) → ℝ)
    (W : (Fin n → ℝ) → Fin k → Fin (k + 1) → ℝ)
    (hr : ∀ q, AnalyticAt ℝ (fun y => r y q) x) (hW : ∀ i q, AnalyticAt ℝ (fun y => W y i q) x) :
    AnalyticAt ℝ (fun y => (Matrix.of (Fin.cons (r y) (W y) :
      Fin (k + 1) → Fin (k + 1) → ℝ)).det) x := by
  apply analyticAt_det (g := fun a b y => (Fin.cons (r y) (W y) : Fin (k + 1) → Fin (k + 1) → ℝ) a b)
  intro a b
  cases a using Fin.cases with
  | zero => simpa using hr b
  | succ i => simpa using hW i b

open KanIdentifiability in
/-- The function of Lemma IND: `Δ_S(x) = det [N(x); D_α(x) U_{s_1}; …; D_α(x) U_{s_k}]`, with
`N = (Φ_q′(z_q))_q`, `α = (Φ_q″(z_q))_q`, written with rows. -/
noncomputable def indDet {k : ℕ} (φ : Fin (k + 1) → Fin n → ℝ → ℝ) (Φ : Fin (k + 1) → ℝ → ℝ)
    (s : Fin k → Fin n) (x : Fin n → ℝ) : ℝ :=
  (Matrix.of (Fin.cons (fun q => deriv (Φ q) (innerSum φ q x))
    (fun i q => deriv (deriv (Φ q)) (innerSum φ q x) * deriv (φ q (s i)) (x (s i))) :
      Fin (k + 1) → Fin (k + 1) → ℝ)).det

open KanIdentifiability in
/-- **Lemma IND** (needs `n ≥ 2m − 1`): for every injective `s : Fin (m−1) → Fin n`,
`Δ_S ≢ 0` on `Ω`. -/
theorem indDet_exists_ne_zero {k : ℕ} {I : Fin n → Set ℝ} (hI : IsOpenBox I)
    (φ : Fin (k + 1) → Fin n → ℝ → ℝ) (Φ : Fin (k + 1) → ℝ → ℝ) (J : Fin (k + 1) → Set ℝ)
    (hJ : ∀ q, IsOpen (J q) ∧ (J q).OrdConnected)
    (hφ : ∀ q p, AnalyticOnNhd ℝ (φ q p) (I p)) (hΦ : ∀ q, AnalyticOnNhd ℝ (Φ q) (J q))
    (hz : ∀ q, ∀ x ∈ univ.pi I, innerSum φ q x ∈ J q)
    (hA2 : ∀ q, ∃ s ∈ J q, iteratedDeriv 3 (Φ q) s ≠ 0)
    (hA4 : ∀ p, ∀ c₀ : ℝ, ∀ c : Fin (k + 1) → ℝ, (∀ t ∈ I p, c₀ + ∑ q, c q * φ q p t = 0) →
      c₀ = 0 ∧ ∀ q, c q = 0)
    (hn : 2 * k + 1 ≤ n) (s : Fin k → Fin n) (hs : Injective s) :
    ∃ x ∈ univ.pi I, indDet φ Φ s x ≠ 0 := by
  classical
  set Ω := univ.pi I with hΩ
  have hIo : ∀ p, IsOpen (I p) := fun p => (hI p).1
  have hΩo : IsOpen Ω := isOpen_set_pi finite_univ fun p _ => hIo p
  have hΩc : IsPreconnected Ω := isPreconnected_univ_pi fun p => (hI p).2.1.isPreconnected
  have hΩne : Ω.Nonempty := ⟨fun p => (hI p).2.2.some, fun p _ => (hI p).2.2.some_mem⟩
  have hJo : ∀ q, IsOpen (J q) := fun q => (hJ q).1
  have hu : ∀ q p, AnalyticOnNhd ℝ (deriv (φ q p)) (I p) := fun q p => (hφ q p).deriv
  have huA : ∀ q p, ∀ x ∈ Ω, AnalyticAt ℝ (fun y : Fin n → ℝ => deriv (φ q p) (y p)) x :=
    fun q p x hx => analyticAt_apply_comp p (hu q p (x p) (hx p (mem_univ _)))
  have anaZ : ∀ q, ∀ ψ : ℝ → ℝ, AnalyticOnNhd ℝ ψ (J q) → ∀ x ∈ Ω,
      AnalyticAt ℝ (fun x => ψ (innerSum φ q x)) x :=
    fun q ψ hψ x hx => (hψ _ (hz q x hx)).comp (analyticAt_innerSum hφ hx q)
  have hΦ1 : ∀ q, AnalyticOnNhd ℝ (deriv (Φ q)) (J q) := fun q => (hΦ q).deriv
  have hΦ2 : ∀ q, AnalyticOnNhd ℝ (deriv (deriv (Φ q))) (J q) := fun q => (hΦ q).deriv.deriv
  have hΦ3 : ∀ q, AnalyticOnNhd ℝ (deriv (deriv (deriv (Φ q)))) (J q) :=
    fun q => (hΦ q).deriv.deriv.deriv
  have dφ : ∀ x ∈ Ω, ∀ q p, DifferentiableAt ℝ (φ q p) (x p) :=
    fun x hx q p => (hφ q p (x p) (hx p (mem_univ _))).differentiableAt
  have dΦ1 : ∀ x ∈ Ω, ∀ q, DifferentiableAt ℝ (deriv (Φ q)) (innerSum φ q x) :=
    fun x hx q => (hΦ1 q _ (hz q x hx)).differentiableAt
  have dΦ2 : ∀ x ∈ Ω, ∀ q, DifferentiableAt ℝ (deriv (deriv (Φ q))) (innerSum φ q x) :=
    fun x hx q => (hΦ2 q _ (hz q x hx)).differentiableAt
  -- some `u_{q,p₀}` is not identically zero
  let p0 : Fin n := ⟨0, by omega⟩
  have hu_nz : ∀ q, ∃ x ∈ Ω, deriv (φ q p0) (x p0) ≠ 0 := by
    intro q
    obtain ⟨x, hx, h⟩ := exists_point_det_ne_zero hI φ hφ hA4 ![p0]
      (fun i j _ => Subsingleton.elim i j) ![q] (fun i j _ => Subsingleton.elim i j)
    exact ⟨x, hx, by simpa [Matrix.det_unique] using h⟩
  have hvanish : ∀ q, ∀ ψ : ℝ → ℝ, AnalyticOnNhd ℝ ψ (J q) →
      (∀ x ∈ Ω, ψ (innerSum φ q x) = 0) → EqOn ψ 0 (J q) := by
    intro q ψ hψ h0
    obtain ⟨x1, hx1, hi⟩ := hu_nz q
    refine eqOn_zero_of_comp_innerSum hIo hφ (hJ q).2.isPreconnected q (hz q) hx1 hi hψ ?_
    filter_upwards [(hIo p0).mem_nhds (hx1 p0 (mem_univ _))] with t ht
    exact h0 _ (update_mem_univ_pi hx1 ht)
  have hα_nz : ∀ q, ∃ x ∈ Ω, deriv (deriv (Φ q)) (innerSum φ q x) ≠ 0 := by
    intro q
    by_contra hcon
    push Not at hcon
    obtain ⟨s0, hs0, hs3⟩ := hA2 q
    have h0 := hvanish q _ (hΦ2 q) hcon
    apply hs3
    rw [iteratedDeriv_three]
    have : deriv (deriv (Φ q)) =ᶠ[𝓝 s0] fun _ => 0 := by
      filter_upwards [(hJo q).mem_nhds hs0] with r hr
      exact h0 hr
    rw [this.deriv_eq, deriv_const]
  -- an `m`-set `A` disjoint from `S`
  obtain ⟨A, hA, hAs⟩ := exists_injective_avoid (j := k + 1) s (by omega)
  -- the cofactor functions `L_q`
  let L : Fin (k + 1) → (Fin n → ℝ) → ℝ := fun q x =>
    (Matrix.of (Fin.cons (fun j => if q = j then (1 : ℝ) else 0)
      (fun i q' => deriv (φ q' (s i)) (x (s i))) : Fin (k + 1) → Fin (k + 1) → ℝ)).det
  let UA : (Fin n → ℝ) → ℝ := fun x =>
    (Matrix.of fun i q => deriv (φ q (A i)) (x (A i))).det
  have hL_nz : ∀ q, ∃ x ∈ Ω, L q x ≠ 0 := by
    intro q
    have hr : (fun j => if q = j then (1 : ℝ) else 0) ≠ 0 := fun h => by
      have := congrFun h q
      simp at this
    exact exists_point_det_cons_ne_zero hI (fun p => hIo p) (fun p => (hI p).2.2)
      (fun p => subset_rfl) φ hφ hA4 hr s hs
  have hUA_nz : ∃ x ∈ Ω, UA x ≠ 0 :=
    exists_point_det_ne_zero hI φ hφ hA4 A hA id injective_id
  -- a box `B` on which `α_q`, `L_q`, `det U_A` do not vanish
  obtain ⟨O1o, O1ne⟩ := common_nonvanishing hΩc (Finset.univ : Finset (Fin (k + 1)))
    (fun q x => deriv (deriv (Φ q)) (innerSum φ q x))
    (fun q _ x hx => anaZ q _ (hΦ2 q) x hx) (fun q _ => hα_nz q) hΩo subset_rfl hΩne
  obtain ⟨O2o, O2ne⟩ := common_nonvanishing hΩc (Finset.univ : Finset (Fin (k + 1))) L
    (fun q _ x hx => analyticAt_det_cons _ _ (fun j => analyticAt_const)
      (fun i q' => huA q' (s i) x hx)) (fun q _ => hL_nz q) O1o (fun x hx => hx.1) O1ne
  obtain ⟨O3o, O3ne⟩ := common_nonvanishing hΩc (Finset.univ : Finset Unit) (fun _ => UA)
    (fun _ _ x hx => analyticAt_det fun i q => huA q (A i) x hx) (fun _ _ => hUA_nz) O2o
    (fun x hx => hx.1.1) O2ne
  obtain ⟨x0, hx0⟩ := O3ne
  obtain ⟨ε, hε, hBsub⟩ := exists_ball_box O3o hx0
  set Vb : Fin n → Set ℝ := fun p => Metric.ball (x0 p) ε with hVb
  set B := univ.pi Vb with hB
  have hx0B : x0 ∈ B := fun p _ => Metric.mem_ball_self hε
  have hBΩ : B ⊆ Ω := fun x hx => (hBsub hx).1.1.1
  have hBα : ∀ x ∈ B, ∀ q, deriv (deriv (Φ q)) (innerSum φ q x) ≠ 0 :=
    fun x hx q => (hBsub hx).1.1.2 q (Finset.mem_univ _)
  have hBL : ∀ x ∈ B, ∀ q, L q x ≠ 0 := fun x hx q => (hBsub hx).1.2 q (Finset.mem_univ _)
  have hBA : ∀ x ∈ B, UA x ≠ 0 := fun x hx => (hBsub hx).2 () (Finset.mem_univ _)
  have hVbo : ∀ p, IsOpen (Vb p) := fun p => Metric.isOpen_ball
  have hVbc : ∀ p, IsPreconnected (Vb p) := fun p => (convex_ball (x0 p) ε).isPreconnected
  have hVbI : ∀ p, Vb p ⊆ I p := by
    intro p t ht
    have := hBΩ (update_mem_univ_pi hx0B (I := Vb) ht) p (mem_univ _)
    simpa using this
  -- suppose `Δ_S ≡ 0`
  by_contra hcon
  push Not at hcon
  -- `ρ_q = Φ_q′ / Φ_q″` along `z_q`, and `E_q = Φ_q″² − Φ_q′ Φ_q‴`
  let ρ : Fin (k + 1) → (Fin n → ℝ) → ℝ := fun q x =>
    deriv (Φ q) (innerSum φ q x) / deriv (deriv (Φ q)) (innerSum φ q x)
  let E : Fin (k + 1) → ℝ → ℝ := fun q t =>
    deriv (deriv (Φ q)) t ^ 2 - deriv (Φ q) t * deriv (deriv (deriv (Φ q))) t
  have hρd : ∀ y ∈ B, ∀ q p, HasDerivAt (fun t => ρ q (update y p t))
      (deriv (φ q p) (y p) * E q (innerSum φ q y) /
        deriv (deriv (Φ q)) (innerSum φ q y) ^ 2) (y p) := by
    intro y hy q p
    have h1 := hasDerivAt_comp_innerSum q y p (dφ y (hBΩ hy) q p) (dΦ1 y (hBΩ hy) q)
    have h2 := hasDerivAt_comp_innerSum q y p (dφ y (hBΩ hy) q p) (dΦ2 y (hBΩ hy) q)
    have hne : deriv (deriv (Φ q)) (innerSum φ q (update y p (y p))) ≠ 0 := by
      rw [update_eq_self]; exact hBα y hy q
    have h3 := h1.div h2 hne
    simp only [update_eq_self] at h3
    have h4 : HasDerivAt (fun t => ρ q (update y p t))
        ((deriv (deriv (Φ q)) (innerSum φ q y) * deriv (φ q p) (y p) *
          deriv (deriv (Φ q)) (innerSum φ q y) - deriv (Φ q) (innerSum φ q y) *
          (deriv (deriv (deriv (Φ q))) (innerSum φ q y) * deriv (φ q p) (y p))) /
          deriv (deriv (Φ q)) (innerSum φ q y) ^ 2) (y p) := h3
    convert h4 using 1
    simp only [E]
    ring
  -- `Σ_q ρ_q L_q = 0` on `B`
  have hsum : ∀ x ∈ B, ∑ q, ρ q x * L q x = 0 := by
    intro x hx
    have hfac : (Matrix.of (Fin.cons (fun q => deriv (Φ q) (innerSum φ q x))
        (fun i q => deriv (deriv (Φ q)) (innerSum φ q x) * deriv (φ q (s i)) (x (s i))) :
          Fin (k + 1) → Fin (k + 1) → ℝ)) =
        (Matrix.of (Fin.cons (fun q => ρ q x) (fun i q => deriv (φ q (s i)) (x (s i))) :
          Fin (k + 1) → Fin (k + 1) → ℝ)) *
        diagonal (fun q => deriv (deriv (Φ q)) (innerSum φ q x)) := by
      ext a b
      rw [Matrix.mul_diagonal]
      cases a using Fin.cases with
      | zero =>
        simp only [Matrix.of_apply, Fin.cons_zero, ρ]
        exact (div_mul_cancel₀ _ (hBα x hx b)).symm
      | succ i =>
        simp only [Matrix.of_apply, Fin.cons_succ]
        ring
    have h0 := hcon x (hBΩ hx)
    unfold indDet at h0
    rw [hfac, det_mul, det_diagonal] at h0
    have hprod : ∏ q, deriv (deriv (Φ q)) (innerSum φ q x) ≠ 0 :=
      Finset.prod_ne_zero_iff.mpr fun q _ => hBα x hx q
    have h1 := (mul_eq_zero.mp h0).resolve_right hprod
    rw [det_cons_eq_sum] at h1
    exact h1
  -- `E_q(z_q) = 0` on `B`
  have hE : ∀ x ∈ B, ∀ q, E q (innerSum φ q x) = 0 := by
    intro x hx
    have hc : ∀ i, ∑ q, deriv (φ q (A i)) (x (A i)) *
        (E q (innerSum φ q x) / deriv (deriv (Φ q)) (innerSum φ q x) ^ 2 * L q x) = 0 := by
      intro i
      set a := A i
      have hLx : ∀ q t, L q (update x a t) = L q x := by
        intro q t
        have hW : (fun i' q' => deriv (φ q' (s i')) (update x a t (s i'))) =
            (fun i' q' => deriv (φ q' (s i')) (x (s i'))) := by
          funext i' q'
          rw [update_of_ne (fun h => hAs i i' h.symm)]
        simp only [L, hW]
      have hg : HasDerivAt (fun t => ∑ q, ρ q (update x a t) * L q x)
          (∑ q, deriv (φ q a) (x a) * E q (innerSum φ q x) /
            deriv (deriv (Φ q)) (innerSum φ q x) ^ 2 * L q x) (x a) :=
        HasDerivAt.fun_sum fun q _ => (hρd x hx q a).mul_const _
      have heq : (fun t => ∑ q, ρ q (update x a t) * L q x) =ᶠ[𝓝 (x a)] fun _ => 0 := by
        filter_upwards [(hVbo a).mem_nhds (hx a (mem_univ _))] with t ht
        have hmem := update_mem_univ_pi hx (I := Vb) ht
        have h := hsum _ hmem
        simp only [hLx] at h
        exact h
      have h0 := hg.unique ((hasDerivAt_const (x a) (0 : ℝ)).congr_of_eventuallyEq heq)
      rw [← h0]
      exact Finset.sum_congr rfl fun q _ => by ring
    have hvec : (Matrix.of fun i q => deriv (φ q (A i)) (x (A i))) *ᵥ
        (fun q => E q (innerSum φ q x) / deriv (deriv (Φ q)) (innerSum φ q x) ^ 2 * L q x) = 0 := by
      funext i
      simpa [Matrix.mulVec, dotProduct] using hc i
    have h0 := Matrix.eq_zero_of_mulVec_eq_zero (hBA x hx) hvec
    intro q
    have := congrFun h0 q
    simp only [Pi.zero_apply, mul_eq_zero, div_eq_zero_iff] at this
    rcases this with (h | h) | h
    · exact h
    · exact absurd h (pow_ne_zero 2 (hBα x hx q))
    · exact absurd h (hBL x hx q)
  -- `ρ_q` is constant on `B`
  have hρc : ∀ q, ∀ x ∈ B, ρ q x = ρ q x0 := by
    intro q x hx
    refine eq_of_update_invariant (V := Vb) (ρ q) ?_ hx hx0B
    intro y hy p τ hτ
    have hd : ∀ τ' ∈ Vb p, HasDerivAt (fun t => ρ q (update y p t)) 0 τ' := by
      intro τ' hτ'
      have hy' := update_mem_univ_pi hy (I := Vb) hτ'
      have h := hρd _ hy' q p
      rw [hE _ hy' q] at h
      simp only [update_idem, update_self, mul_zero, zero_div] at h
      exact h
    have := (hVbo p).is_const_of_deriv_eq_zero (hVbc p)
      (fun t ht => (hd t ht).differentiableAt.differentiableWithinAt)
      (fun t ht => (hd t ht).deriv) hτ (hy p (mem_univ _))
    simpa [update_eq_self] using this
  set r : Fin (k + 1) → ℝ := fun q => ρ q x0 with hr
  -- `r ≠ 0`
  have hr0 : r ≠ 0 := by
    intro h0
    have hN0 : ∀ x ∈ B, deriv (Φ 0) (innerSum φ 0 x) = 0 := by
      intro x hx
      have := hρc 0 x hx
      have h' : ρ 0 x = 0 := by rw [this]; exact congrFun h0 0
      simp only [ρ, div_eq_zero_iff] at h'
      exact h'.resolve_right (hBα x hx 0)
    apply hBA x0 hx0B
    apply det_eq_zero_of_column_eq_zero 0
    intro i
    simp only [Matrix.of_apply]
    have hg := hasDerivAt_comp_innerSum 0 x0 (A i) (dφ x0 (hBΩ hx0B) 0 (A i))
      (dΦ1 x0 (hBΩ hx0B) 0)
    have heq : (fun t => deriv (Φ 0) (innerSum φ 0 (update x0 (A i) t))) =ᶠ[𝓝 (x0 (A i))]
        fun _ => 0 := by
      filter_upwards [(hVbo (A i)).mem_nhds (hx0B (A i) (mem_univ _))] with t ht
      exact hN0 _ (update_mem_univ_pi hx0B (I := Vb) ht)
    have h0' := hg.unique ((hasDerivAt_const (x0 (A i)) (0 : ℝ)).congr_of_eventuallyEq heq)
    exact (mul_eq_zero.mp h0').resolve_left (hBα x0 hx0B 0)
  -- contradiction with Lemma GM (one constant row) on `B`
  obtain ⟨x, hx, hne⟩ := exists_point_det_cons_ne_zero hI hVbo
    (fun p => ⟨x0 p, Metric.mem_ball_self hε⟩) hVbI φ hφ hA4 hr0 s hs
  apply hne
  rw [det_cons_eq_sum]
  refine (Finset.sum_congr rfl fun q _ => ?_).trans (hsum x hx)
  exact congrArg₂ (· * ·) (hρc q x hx).symm rfl

/-! ### Two small helpers for the main argument -/

theorem injective_update_of_forall_ne {k : ℕ} {e : Fin k → Fin n} (he : Injective e) (i : Fin k)
    {b : Fin n} (hb : ∀ i', e i' ≠ b) : Injective (update e i b) := by
  intro a c hac
  by_cases ha : a = i <;> by_cases hc : c = i
  · rw [ha, hc]
  · subst ha
    rw [update_self, update_of_ne hc] at hac
    exact absurd hac.symm (hb c)
  · subst hc
    rw [update_self, update_of_ne ha] at hac
    exact absurd hac (hb a)
  · rw [update_of_ne ha, update_of_ne hc] at hac
    exact he hac

open KanIdentifiability in
/-- From (A2): `Φ_q″ ∘ z_q` and `Φ_q‴ ∘ z_q` are not identically zero on `Ω`. -/
theorem exists_comp_innerSum_ne_zero {I : Fin n → Set ℝ} (hI : IsOpenBox I)
    (φ : Fin m → Fin n → ℝ → ℝ) {K : Set ℝ} (hK : IsPreconnected K)
    (hφ : ∀ q p, AnalyticOnNhd ℝ (φ q p) (I p))
    (hA4 : ∀ p, ∀ c₀ : ℝ, ∀ c : Fin m → ℝ, (∀ t ∈ I p, c₀ + ∑ q, c q * φ q p t = 0) →
      c₀ = 0 ∧ ∀ q, c q = 0)
    (hn : 1 ≤ n) (q : Fin m) (hzK : ∀ x ∈ univ.pi I, innerSum φ q x ∈ K)
    {ψ : ℝ → ℝ} (hψ : AnalyticOnNhd ℝ ψ K) (hne : ∃ s ∈ K, ψ s ≠ 0) :
    ∃ x ∈ univ.pi I, ψ (innerSum φ q x) ≠ 0 := by
  have hIo : ∀ p, IsOpen (I p) := fun p => (hI p).1
  let p0 : Fin n := ⟨0, by omega⟩
  obtain ⟨x1, hx1, hi⟩ : ∃ x ∈ univ.pi I, deriv (φ q p0) (x p0) ≠ 0 := by
    obtain ⟨x, hx, h⟩ := exists_point_det_ne_zero hI φ hφ hA4 ![p0]
      (fun i j _ => Subsingleton.elim i j) ![q] (fun i j _ => Subsingleton.elim i j)
    exact ⟨x, hx, by simpa [Matrix.det_unique] using h⟩
  by_contra hcon
  push Not at hcon
  obtain ⟨s0, hs0, hs⟩ := hne
  refine hs (eqOn_zero_of_comp_innerSum hIo hφ hK q hzK hx1 hi hψ ?_ hs0)
  filter_upwards [(hIo p0).mem_nhds (hx1 p0 (mem_univ _))] with t ht
  exact hcon _ (update_mem_univ_pi hx1 ht)

/-- `Φ‴(s) ≠ 0` at one point of the open set `K` forces `Φ″ ≠ 0` somewhere on `K`. -/
theorem exists_deriv2_ne_zero {K : Set ℝ} (hK : IsOpen K) {Φ : ℝ → ℝ}
    (h : ∃ s ∈ K, iteratedDeriv 3 Φ s ≠ 0) : ∃ s ∈ K, deriv (deriv Φ) s ≠ 0 := by
  obtain ⟨s0, hs0, hs3⟩ := h
  by_contra hcon
  push Not at hcon
  apply hs3
  rw [KanIdentifiability.iteratedDeriv_three]
  have : deriv (deriv Φ) =ᶠ[𝓝 s0] fun _ => 0 := by
    filter_upwards [hK.mem_nhds hs0] with r hr
    exact hcon r hr
  rw [this.deriv_eq, deriv_const]

open KanIdentifiability in
/-- Steps 5–6 of the proof of Theorem 2 (the argument of `Theorem2.lean`, up to the row
convention for `det U_e`), as a stand-alone lemma: a local scaling relation `ψ_{π q,p}′ = λ_q φ_{q,p}′` on a
ball box `W ⊆ Ω` on which some `det U_e` does not vanish yields the `G₀` relation on `Ω`. -/
theorem gauge_of_local_scale
    (I : Fin n → Set ℝ) (hI : ∀ p, IsOpen (I p) ∧ (I p).OrdConnected ∧ (I p).Nonempty)
    (φ : Fin m → Fin n → ℝ → ℝ) (Φ : Fin m → ℝ → ℝ) (J : Fin m → Set ℝ)
    (hJ : ∀ q, IsOpen (J q) ∧ (J q).OrdConnected)
    (hφ : ∀ q p, AnalyticOnNhd ℝ (φ q p) (I p)) (hΦ : ∀ q, AnalyticOnNhd ℝ (Φ q) (J q))
    (hz : ∀ q, ∀ x ∈ Set.univ.pi I, ∑ p, φ q p (x p) ∈ J q)
    (φ' : Fin m → Fin n → ℝ → ℝ) (Φ' : Fin m → ℝ → ℝ) (J' : Fin m → Set ℝ)
    (hJ' : ∀ q, IsOpen (J' q) ∧ (J' q).OrdConnected)
    (hφ' : ∀ q p, AnalyticOnNhd ℝ (φ' q p) (I p)) (hΦ' : ∀ q, AnalyticOnNhd ℝ (Φ' q) (J' q))
    (hz' : ∀ q, ∀ x ∈ Set.univ.pi I, ∑ p, φ' q p (x p) ∈ J' q)
    (hF : ∀ x ∈ Set.univ.pi I,
      ∑ q, Φ q (∑ p, φ q p (x p)) = ∑ q, Φ' q (∑ p, φ' q p (x p)))
    (x0 : Fin n → ℝ) {ε : ℝ} (hε : 0 < ε)
    (hWΩ : Set.univ.pi (fun p => Metric.ball (x0 p) ε) ⊆ Set.univ.pi I)
    (eA : Fin m → Fin n)
    (WdetA : ∀ x ∈ Set.univ.pi (fun p => Metric.ball (x0 p) ε),
      (Matrix.of fun i q => deriv (φ q (eA i)) (x (eA i))).det ≠ 0)
    (π : Equiv.Perm (Fin m)) (lam : Fin m → ℝ) (hlam : ∀ q, lam q ≠ 0)
    (hscale' : ∀ q p, ∀ t ∈ Metric.ball (x0 p) ε,
      deriv (φ' (π q) p) t = lam q * deriv (φ q p) t) :
    ∃ π : Equiv.Perm (Fin m), ∃ lam : Fin m → ℝ, ∃ β : Fin m → Fin n → ℝ, ∃ d : Fin m → ℝ,
      (∀ q, lam q ≠ 0) ∧ (∑ q, d q = 0) ∧
      (∀ q p, ∀ t ∈ I p, φ' (π q) p t = lam q * φ q p t + β q p) ∧
      (∀ q, ∀ x ∈ Set.univ.pi I,
        Φ' (π q) (lam q * ∑ p, φ q p (x p) + ∑ p, β q p) = Φ q (∑ p, φ q p (x p)) + d q) := by
  classical
  set Ω := Set.univ.pi I with hΩ
  have hIo : ∀ p, IsOpen (I p) := fun p => (hI p).1
  have hJo : ∀ q, IsOpen (J q) := fun q => (hJ q).1
  have hJ'o : ∀ q, IsOpen (J' q) := fun q => (hJ' q).1
  have hzΩ : ∀ q, ∀ x ∈ Ω, innerSum φ q x ∈ J q := hz
  have hzΩ' : ∀ q, ∀ x ∈ Ω, innerSum φ' q x ∈ J' q := hz'
  have hFΩ : EqOn (kanMap φ Φ) (kanMap φ' Φ') Ω := fun x hx => hF x hx
  have hu : ∀ q p, AnalyticOnNhd ℝ (deriv (φ q p)) (I p) := fun q p => (hφ q p).deriv
  have hu' : ∀ q p, AnalyticOnNhd ℝ (deriv (φ' q p)) (I p) := fun q p => (hφ' q p).deriv
  set V : Fin n → Set ℝ := fun p => Metric.ball (x0 p) ε with hVdef
  set W := Set.univ.pi V with hWdef
  have hx0W : x0 ∈ W := fun p _ => Metric.mem_ball_self hε
  have hx0Ω : x0 ∈ Ω := hWΩ hx0W
  /- Step 5: globalise on `I p` and integrate. -/
  have hderiv : ∀ q p, ∀ t ∈ I p, deriv (φ' (π q) p) t = lam q * deriv (φ q p) t := by
    intro q p
    have hana : AnalyticOnNhd ℝ (fun t => deriv (φ' (π q) p) t - lam q * deriv (φ q p) t)
        (I p) := fun t ht => (hu' (π q) p t ht).fun_sub (analyticAt_const.fun_mul (hu q p t ht))
    have h0 := hana.eqOn_zero_of_preconnected_of_eventuallyEq_zero (hI p).2.1.isPreconnected
      (hx0Ω p (mem_univ _)) (by
        filter_upwards [Metric.ball_mem_nhds (x0 p) hε] with t ht
        simp [hscale' q p t ht])
    intro t ht
    have := h0 ht
    simp only [Pi.zero_apply, sub_eq_zero] at this
    exact this
  set β : Fin m → Fin n → ℝ := fun q p => φ' (π q) p (x0 p) - lam q * φ q p (x0 p) with hβdef
  have hinner : ∀ q p, ∀ t ∈ I p, φ' (π q) p t = lam q * φ q p t + β q p := by
    intro q p t ht
    have hdiff : DifferentiableOn ℝ (fun t => φ' (π q) p t - lam q * φ q p t) (I p) :=
      fun s hs => ((hφ' (π q) p s hs).differentiableAt.sub
        ((hφ q p s hs).differentiableAt.const_mul _)).differentiableWithinAt
    have hd0 : EqOn (deriv fun t => φ' (π q) p t - lam q * φ q p t) 0 (I p) := by
      intro s hs
      show deriv _ s = 0
      rw [((hφ' (π q) p s hs).differentiableAt.hasDerivAt.fun_sub
        (((hφ q p s hs).differentiableAt.hasDerivAt).const_mul (lam q))).deriv, hderiv q p s hs]
      ring
    have h' : φ' (π q) p t - lam q * φ q p t =
        φ' (π q) p (x0 p) - lam q * φ q p (x0 p) :=
      (hIo p).is_const_of_deriv_eq_zero (hI p).2.1.isPreconnected hdiff hd0 ht
        (hx0Ω p (mem_univ _))
    simp only [hβdef]
    linarith
  /- Step 6: outer functions. -/
  set β' : Fin m → ℝ := fun q => ∑ p, β q p with hβ'def
  have hz'eq : ∀ q, ∀ x ∈ Ω, innerSum φ' (π q) x = lam q * innerSum φ q x + β' q := by
    intro q x hx
    simp only [innerSum, hβ'def, Finset.mul_sum, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun p _ => hinner q p (x p) (hx p (mem_univ _))
  set K : Fin m → Set ℝ := fun q => J q ∩ (fun s => lam q * s + β' q) ⁻¹' J' (π q) with hKdef
  have hKo : ∀ q, IsOpen (K q) := fun q =>
    (hJo q).inter ((hJ'o (π q)).preimage (by fun_prop))
  have hKc : ∀ q, IsPreconnected (K q) := by
    intro q
    apply Set.OrdConnected.isPreconnected
    refine (hJ q).2.inter ⟨fun x hx y hy s hs => ?_⟩
    have hx' : lam q * x + β' q ∈ J' (π q) := hx
    have hy' : lam q * y + β' q ∈ J' (π q) := hy
    show lam q * s + β' q ∈ J' (π q)
    have hsub := (hJ' (π q)).2.uIcc_subset hx' hy'
    apply hsub
    rw [Set.mem_uIcc]
    rcases le_total 0 (lam q) with hl | hl
    · left
      constructor <;> nlinarith [hs.1, hs.2]
    · right
      constructor <;> nlinarith [hs.1, hs.2]
  have hzK : ∀ q, ∀ x ∈ Ω, innerSum φ q x ∈ K q := fun q x hx =>
    ⟨hzΩ q x hx, by
      show lam q * innerSum φ q x + β' q ∈ J' (π q)
      rw [← hz'eq q x hx]
      exact hzΩ' (π q) x hx⟩
  set Ψ : Fin m → ℝ → ℝ := fun q s => Φ' (π q) (lam q * s + β' q) - Φ q s with hΨdef
  have hΨ : ∀ q, AnalyticOnNhd ℝ (Ψ q) (K q) := by
    intro q s hs
    have h1 : AnalyticAt ℝ (fun s => Φ' (π q) (lam q * s + β' q)) s :=
      AnalyticAt.comp (g := Φ' (π q)) (f := fun s => lam q * s + β' q) (x := s)
        (hΦ' (π q) (lam q * s + β' q) hs.2) (by fun_prop)
    exact h1.fun_sub (hΦ q s hs.1)
  have hsumΨ : EqOn (fun x => ∑ q, Ψ q (innerSum φ q x) * (fun _ _ => (1 : ℝ)) q x)
      (fun _ => 0) Ω := by
    intro x hx
    simp only [mul_one, hΨdef, Finset.sum_sub_distrib]
    rw [sub_eq_zero]
    have e1 : ∑ q, Φ' (π q) (lam q * innerSum φ q x + β' q) =
        ∑ q, Φ' (π q) (innerSum φ' (π q) x) :=
      Finset.sum_congr rfl fun q _ => by rw [hz'eq q x hx]
    rw [e1, Equiv.sum_comp π (fun q => Φ' q (innerSum φ' q x))]
    exact (hFΩ hx).symm
  have hdΨW : ∀ x ∈ W, ∀ q, deriv (Ψ q) (innerSum φ q x) = 0 := by
    intro x hx
    have hxΩ := hWΩ hx
    have hlin : ∀ i, ∑ q, (Matrix.of fun i q => deriv (φ q (eA i)) (x (eA i))) i q *
        deriv (Ψ q) (innerSum φ q x) = 0 := by
      intro i
      have e := pd_congr hIo hsumΨ (eA i) hxΩ
      rw [pd_zero, pd_sum φ Ψ _ x (eA i)
        (fun q => (hΨ q _ (hzK q x hxΩ)).differentiableAt)
        (fun q => (hφ q (eA i) _ (hxΩ _ (mem_univ _))).differentiableAt)
        (fun _ _ => rfl)] at e
      rw [← e]
      exact Finset.sum_congr rfl fun q _ => by simp only [Matrix.of_apply]; ring
    have hunit : IsUnit (Matrix.of fun i q => deriv (φ q (eA i)) (x (eA i))).det := by
      rw [isUnit_iff_ne_zero]
      exact WdetA x hx
    intro q
    exact congrFun (eq_zero_of_mulVec hunit hlin) q
  have hconst : ∀ q, ∀ x ∈ Ω, Ψ q (innerSum φ q x) = Ψ q (innerSum φ q x0) := by
    intro q
    have hdt : (Matrix.of fun i q => deriv (φ q (eA i)) (x0 (eA i)))ᵀ.det ≠ 0 := by
      rw [det_transpose]; exact WdetA x0 hx0W
    obtain ⟨i, hi⟩ := row_ne_zero_of_det hdt q
    simp only [transpose_apply, Matrix.of_apply] at hi
    have h0 : EqOn (deriv (Ψ q)) 0 (K q) := by
      refine eqOn_zero_of_comp_innerSum hIo hφ (hKc q) q (hzK q) hx0Ω hi (hΨ q).deriv ?_
      filter_upwards [Metric.ball_mem_nhds (x0 (eA i)) hε] with t ht
      exact hdΨW _ (update_mem_univ_pi hx0W ht) q
    intro x hx
    exact (hKo q).is_const_of_deriv_eq_zero (hKc q)
      (fun s hs => (hΨ q s hs).differentiableAt.differentiableWithinAt) h0
      (hzK q x hx) (hzK q x0 hx0Ω)
  refine ⟨π, lam, β, fun q => Ψ q (innerSum φ q x0), hlam, ?_, hinner, ?_⟩
  · have := hsumΨ hx0Ω
    simpa using this
  · intro q x hx
    have := hconst q x hx
    simp only [hΨdef] at this
    show Φ' (π q) (lam q * innerSum φ q x + β' q) = Φ q (innerSum φ q x) + Ψ q (innerSum φ q x0)
    simp only [hΨdef] at this ⊢
    linarith

open KanIdentifiability in
/-- **Theorem M, uniqueness part, for every `n ≥ 2m`** (raw form, same conclusion as
`KanIdentifiability.kan_unique_mod_gauge`, `m = k + 1`).  Route: Lemma IND, then Lemma LAM applied to
`H_A := U_A⁻¹ V_A` (which makes `H_A` constant), the Hessian pencil `D_α = H D_γ Hᵀ` and its
derivative (monomiality via `monomial_of_pencil`), and Steps 5–6 of the proof of Theorem 2. -/
theorem kan_unique_of_two_mul_le {k : ℕ} (hn : 2 * (k + 1) ≤ n)
    (I : Fin n → Set ℝ) (hI : IsOpenBox I)
    (φ : Fin (k + 1) → Fin n → ℝ → ℝ) (Φ : Fin (k + 1) → ℝ → ℝ) (J : Fin (k + 1) → Set ℝ)
    (hJ : ∀ q, IsOpen (J q) ∧ (J q).OrdConnected)
    (hφ : ∀ q p, AnalyticOnNhd ℝ (φ q p) (I p)) (hΦ : ∀ q, AnalyticOnNhd ℝ (Φ q) (J q))
    (hz : ∀ q, ∀ x ∈ Set.univ.pi I, ∑ p, φ q p (x p) ∈ J q)
    (φ' : Fin (k + 1) → Fin n → ℝ → ℝ) (Φ' : Fin (k + 1) → ℝ → ℝ) (J' : Fin (k + 1) → Set ℝ)
    (hJ' : ∀ q, IsOpen (J' q) ∧ (J' q).OrdConnected)
    (hφ' : ∀ q p, AnalyticOnNhd ℝ (φ' q p) (I p)) (hΦ' : ∀ q, AnalyticOnNhd ℝ (Φ' q) (J' q))
    (hz' : ∀ q, ∀ x ∈ Set.univ.pi I, ∑ p, φ' q p (x p) ∈ J' q)
    (hA2 : ∀ q, ∃ s ∈ J q, iteratedDeriv 3 (Φ q) s ≠ 0)
    (hA4 : ∀ p, ∀ c₀ : ℝ, ∀ c : Fin (k + 1) → ℝ, (∀ t ∈ I p, c₀ + ∑ q, c q * φ q p t = 0) →
      c₀ = 0 ∧ ∀ q, c q = 0)
    (hF : ∀ x ∈ Set.univ.pi I,
      ∑ q, Φ q (∑ p, φ q p (x p)) = ∑ q, Φ' q (∑ p, φ' q p (x p))) :
    ∃ π : Equiv.Perm (Fin (k + 1)), ∃ lam : Fin (k + 1) → ℝ, ∃ β : Fin (k + 1) → Fin n → ℝ,
      ∃ d : Fin (k + 1) → ℝ,
      (∀ q, lam q ≠ 0) ∧ (∑ q, d q = 0) ∧
      (∀ q p, ∀ t ∈ I p, φ' (π q) p t = lam q * φ q p t + β q p) ∧
      (∀ q, ∀ x ∈ Set.univ.pi I,
        Φ' (π q) (lam q * ∑ p, φ q p (x p) + ∑ p, β q p) = Φ q (∑ p, φ q p (x p)) + d q) := by
  classical
  set Ω := univ.pi I with hΩ
  have hIo : ∀ p, IsOpen (I p) := fun p => (hI p).1
  have hΩo : IsOpen Ω := isOpen_set_pi finite_univ fun p _ => hIo p
  have hΩc : IsPreconnected Ω := isPreconnected_univ_pi fun p => (hI p).2.1.isPreconnected
  have hΩne : Ω.Nonempty := ⟨fun p => (hI p).2.2.some, fun p _ => (hI p).2.2.some_mem⟩
  have hJo : ∀ q, IsOpen (J q) := fun q => (hJ q).1
  have hJ'o : ∀ q, IsOpen (J' q) := fun q => (hJ' q).1
  have hzΩ : ∀ q, ∀ x ∈ Ω, innerSum φ q x ∈ J q := hz
  have hzΩ' : ∀ q, ∀ x ∈ Ω, innerSum φ' q x ∈ J' q := hz'
  have hFΩ : EqOn (kanMap φ Φ) (kanMap φ' Φ') Ω := fun x hx => hF x hx
  have hu : ∀ q p, AnalyticOnNhd ℝ (deriv (φ q p)) (I p) := fun q p => (hφ q p).deriv
  have huA : ∀ q p, ∀ x ∈ Ω, AnalyticAt ℝ (fun y : Fin n → ℝ => deriv (φ q p) (y p)) x :=
    fun q p x hx => analyticAt_apply_comp p (hu q p (x p) (hx p (mem_univ _)))
  have anaZ : ∀ q, ∀ ψ : ℝ → ℝ, AnalyticOnNhd ℝ ψ (J q) → ∀ x ∈ Ω,
      AnalyticAt ℝ (fun x => ψ (innerSum φ q x)) x :=
    fun q ψ hψ x hx => (hψ _ (hzΩ q x hx)).comp (analyticAt_innerSum hφ hx q)
  have dφ : ∀ x ∈ Ω, ∀ q p, DifferentiableAt ℝ (φ q p) (x p) :=
    fun x hx q p => (hφ q p (x p) (hx p (mem_univ _))).differentiableAt
  have dφ' : ∀ x ∈ Ω, ∀ q p, DifferentiableAt ℝ (φ' q p) (x p) :=
    fun x hx q p => (hφ' q p (x p) (hx p (mem_univ _))).differentiableAt
  have dD : ∀ (ψ : Fin (k + 1) → Fin n → ℝ → ℝ) (Ψ : Fin (k + 1) → ℝ → ℝ)
      (K : Fin (k + 1) → Set ℝ), (∀ q, AnalyticOnNhd ℝ (Ψ q) (K q)) →
      (∀ q, ∀ x ∈ Ω, innerSum ψ q x ∈ K q) → ∀ x ∈ Ω, ∀ q,
      DifferentiableAt ℝ (deriv (Ψ q)) (innerSum ψ q x) ∧
      DifferentiableAt ℝ (deriv (deriv (Ψ q))) (innerSum ψ q x) := by
    intro ψ Ψ K hΨ hzK x hx q
    exact ⟨((hΨ q).deriv _ (hzK q x hx)).differentiableAt,
      ((hΨ q).deriv.deriv _ (hzK q x hx)).differentiableAt⟩
  /- Notation: `U_e`, `V_e` (rows = inputs), `H_e = U_e⁻¹ V_e`, `N`, `P`. -/
  let U : (Fin (k + 1) → Fin n) → (Fin n → ℝ) → Matrix (Fin (k + 1)) (Fin (k + 1)) ℝ :=
    fun e x => Matrix.of fun i q => deriv (φ q (e i)) (x (e i))
  let V : (Fin (k + 1) → Fin n) → (Fin n → ℝ) → Matrix (Fin (k + 1)) (Fin (k + 1)) ℝ :=
    fun e x => Matrix.of fun i j => deriv (φ' j (e i)) (x (e i))
  let Hm : (Fin (k + 1) → Fin n) → (Fin n → ℝ) → Matrix (Fin (k + 1)) (Fin (k + 1)) ℝ :=
    fun e x => (U e x)⁻¹ * V e x
  let N : (Fin n → ℝ) → Fin (k + 1) → ℝ := fun x q => deriv (Φ q) (innerSum φ q x)
  let P : (Fin n → ℝ) → Fin (k + 1) → ℝ := fun x j => deriv (Φ' j) (innerSum φ' j x)
  /- Step 0: functions that are not identically zero on `Ω`. -/
  have hUnz : ∀ e : Fin (k + 1) ↪ Fin n, ∃ x ∈ Ω, (U e x).det ≠ 0 := fun e =>
    exists_point_det_ne_zero hI φ hφ hA4 e e.injective id injective_id
  have hΔnz : ∀ s : Fin k ↪ Fin n, ∃ x ∈ Ω, indDet φ Φ s x ≠ 0 := fun s =>
    indDet_exists_ne_zero hI φ Φ J hJ hφ hΦ hz hA2 hA4 (by omega) s s.injective
  have h3nz : ∀ q, ∃ x ∈ Ω, deriv (deriv (deriv (Φ q))) (innerSum φ q x) ≠ 0 := by
    intro q
    refine exists_comp_innerSum_ne_zero hI φ (hJ q).2.isPreconnected hφ hA4 (by omega) q
      (hzΩ q) (hΦ q).deriv.deriv.deriv ?_
    obtain ⟨s0, hs0, h⟩ := hA2 q
    exact ⟨s0, hs0, by rwa [iteratedDeriv_three] at h⟩
  /- The box `W`. -/
  obtain ⟨O1o, O1ne⟩ := common_nonvanishing hΩc (Finset.univ : Finset (Fin (k + 1) ↪ Fin n))
    (fun e x => (U e x).det) (fun e _ x hx => analyticAt_det fun i q => huA q (e i) x hx)
    (fun e _ => hUnz e) hΩo subset_rfl hΩne
  obtain ⟨O2o, O2ne⟩ := common_nonvanishing hΩc (Finset.univ : Finset (Fin k ↪ Fin n))
    (fun s x => indDet φ Φ s x)
    (fun s _ x hx => analyticAt_det_cons _ _ (fun q => anaZ q _ (hΦ q).deriv x hx)
      (fun i q => (anaZ q _ (hΦ q).deriv.deriv x hx).fun_mul (huA q (s i) x hx)))
    (fun s _ => hΔnz s) O1o (fun x hx => hx.1) O1ne
  obtain ⟨O3o, O3ne⟩ := common_nonvanishing hΩc (Finset.univ : Finset (Fin (k + 1)))
    (fun q x => deriv (deriv (deriv (Φ q))) (innerSum φ q x))
    (fun q _ x hx => anaZ q _ (hΦ q).deriv.deriv.deriv x hx) (fun q _ => h3nz q) O2o
    (fun x hx => hx.1.1) O2ne
  obtain ⟨x0, hx0⟩ := O3ne
  obtain ⟨ε, hε, hWsub⟩ := exists_ball_box O3o hx0
  set Vw : Fin n → Set ℝ := fun p => Metric.ball (x0 p) ε with hVw
  set W := univ.pi Vw with hW
  have hx0W : x0 ∈ W := fun p _ => Metric.mem_ball_self hε
  have hWΩ : W ⊆ Ω := fun x hx => (hWsub hx).1.1.1
  have hWU : ∀ x ∈ W, ∀ e : Fin (k + 1) → Fin n, Injective e → (U e x).det ≠ 0 :=
    fun x hx e he => (hWsub hx).1.1.2 ⟨e, he⟩ (Finset.mem_univ _)
  have hWΔ : ∀ x ∈ W, ∀ s : Fin k → Fin n, Injective s → indDet φ Φ s x ≠ 0 :=
    fun x hx s hs => (hWsub hx).1.2 ⟨s, hs⟩ (Finset.mem_univ _)
  have hW3 : ∀ q, deriv (deriv (deriv (Φ q))) (innerSum φ q x0) ≠ 0 :=
    fun q => (hWsub hx0W).2 q (Finset.mem_univ _)
  have hVwo : ∀ p, IsOpen (Vw p) := fun p => Metric.isOpen_ball
  have hUunit : ∀ x ∈ W, ∀ e, Injective e → IsUnit (U e x).det :=
    fun x hx e he => isUnit_iff_ne_zero.mpr (hWU x hx e he)
  /- Step 1: gradient identity. -/
  have hgrad : ∀ x ∈ Ω, ∀ p, ∑ q, N x q * deriv (φ q p) (x p) =
      ∑ j, P x j * deriv (φ' j p) (x p) := by
    intro x hx p
    have e := pd_congr hIo hFΩ p hx
    rw [kan_pd1 hIo hJo hφ hΦ hzΩ p hx, kan_pd1 hIo hJ'o hφ' hΦ' hzΩ' p hx] at e
    simpa [N, P] using e
  /- Step 2: `N = H_e P` and `V_e = U_e H_e`. -/
  have hVUH : ∀ x ∈ W, ∀ e, Injective e → V e x = U e x * Hm e x := by
    intro x hx e he
    simp only [Hm]
    rw [← Matrix.mul_assoc, mul_nonsing_inv _ (hUunit x hx e he), Matrix.one_mul]
  have hNHP : ∀ x ∈ W, ∀ e, Injective e → N x = Hm e x *ᵥ P x := by
    intro x hx e he
    have h1 : U e x *ᵥ N x = V e x *ᵥ P x := by
      funext i
      simp only [U, V, Matrix.mulVec, dotProduct, Matrix.of_apply]
      have := hgrad x (hWΩ hx) (e i)
      rw [show (∑ q, deriv (φ q (e i)) (x (e i)) * N x q) = ∑ q, N x q * deriv (φ q (e i)) (x (e i))
        from Finset.sum_congr rfl fun q _ => mul_comm _ _, this]
      exact Finset.sum_congr rfl fun q _ => mul_comm _ _
    have h2 := congrArg (fun v => (U e x)⁻¹ *ᵥ v) h1
    simp only [Matrix.mulVec_mulVec, nonsing_inv_mul _ (hUunit x hx e he), Matrix.one_mulVec]
      at h2
    exact h2
  /- Step 3: `H_e` depends only on `x_e`. -/
  have hHcongr : ∀ e x y, (∀ i, x (e i) = y (e i)) → Hm e x = Hm e y := by
    intro e x y h
    simp only [Hm, U, V, h]
  /- Step 4: derivative of `N = H_e P` along `s ∉ e`. -/
  have hdNP : ∀ x ∈ W, ∀ e, Injective e → ∀ s0, (∀ i, e i ≠ s0) → ∀ q,
      deriv (deriv (Φ q)) (innerSum φ q x) * deriv (φ q s0) (x s0) =
        ∑ j, Hm e x q j * (deriv (deriv (Φ' j)) (innerSum φ' j x) * deriv (φ' j s0) (x s0)) := by
    intro x hx e he s0 hs0 q
    have hxΩ := hWΩ hx
    have h1 := hasDerivAt_comp_innerSum q x s0 (dφ x hxΩ q s0)
      (dD φ Φ J hΦ hzΩ x hxΩ q).1
    have h2 : HasDerivAt (fun t => ∑ j, Hm e x q j * P (update x s0 t) j)
        (∑ j, Hm e x q j * (deriv (deriv (Φ' j)) (innerSum φ' j x) *
          deriv (φ' j s0) (x s0))) (x s0) :=
      HasDerivAt.fun_sum fun j _ => (hasDerivAt_comp_innerSum j x s0 (dφ' x hxΩ j s0)
        (dD φ' Φ' J' hΦ' hzΩ' x hxΩ j).1).const_mul _
    have heq : (fun t => ∑ j, Hm e x q j * P (update x s0 t) j) =ᶠ[𝓝 (x s0)]
        fun t => deriv (Φ q) (innerSum φ q (update x s0 t)) := by
      filter_upwards [(hVwo s0).mem_nhds (hx s0 (mem_univ _))] with t ht
      have hy := update_mem_univ_pi hx (I := Vw) ht
      have e1 := congrFun (hNHP _ hy e he) q
      rw [hHcongr e (update x s0 t) x (fun i => update_of_ne (hs0 i) _ _)] at e1
      simp only [N, Matrix.mulVec, dotProduct] at e1
      exact e1.symm
    exact h1.unique (h2.congr_of_eventuallyEq heq.symm)
  /- Step 5 (Lemma LAM): `H_e = H_{e[i ↦ b]}` on `W`. -/
  have hLAM : ∀ x ∈ W, ∀ e, Injective e → ∀ i b, (∀ i', e i' ≠ b) →
      Hm e x = Hm (update e i b) x := by
    intro x hx e he i b hb
    set e' := update e i b with he'
    have he'i : Injective e' := injective_update_of_forall_ne he i hb
    obtain ⟨s, hs, hsav⟩ := exists_injective_avoid (j := k) (Fin.cons b e : Fin (k + 2) → Fin n)
      (by omega)
    have hse : ∀ i', ∀ i'', e i'' ≠ s i' := fun i' i'' h => hsav i' i''.succ (by
      rw [Fin.cons_succ]; exact h.symm)
    have hsb : ∀ i', b ≠ s i' := fun i' h => hsav i' 0 (by rw [Fin.cons_zero]; exact h.symm)
    have hse' : ∀ i', ∀ i'', e' i'' ≠ s i' := by
      intro i' i''
      by_cases h : i'' = i
      · rw [h, he', update_self]; exact hsb i'
      · rw [he', update_of_ne h]; exact hse i' i''
    let MN : Matrix (Fin (k + 1)) (Fin (k + 1)) ℝ := Matrix.of (Fin.cons (N x)
      (fun i' q => deriv (deriv (Φ q)) (innerSum φ q x) * deriv (φ q (s i')) (x (s i'))) :
        Fin (k + 1) → Fin (k + 1) → ℝ)
    let MP : Matrix (Fin (k + 1)) (Fin (k + 1)) ℝ := Matrix.of (Fin.cons (P x)
      (fun i' j => deriv (deriv (Φ' j)) (innerSum φ' j x) * deriv (φ' j (s i')) (x (s i'))) :
        Fin (k + 1) → Fin (k + 1) → ℝ)
    have hfac : ∀ f, Injective f → (∀ i' i'', f i'' ≠ s i') → MN = MP * (Hm f x)ᵀ := by
      intro f hf hfs
      ext a q
      rw [Matrix.mul_apply]
      cases a using Fin.cases with
      | zero =>
        simp only [MN, MP, Matrix.of_apply, Fin.cons_zero, transpose_apply]
        rw [hNHP x hx f hf]
        simp only [Matrix.mulVec, dotProduct]
        exact Finset.sum_congr rfl fun j _ => mul_comm _ _
      | succ i' =>
        simp only [MN, MP, Matrix.of_apply, Fin.cons_succ, transpose_apply]
        rw [hdNP x hx f hf (s i') (fun i'' => hfs i' i'') q]
        exact Finset.sum_congr rfl fun j _ => mul_comm _ _
    have hMN : MN.det ≠ 0 := hWΔ x hx s hs
    have h1 := hfac e he hse
    have h2 := hfac e' he'i hse'
    have hMP : IsUnit MP := by
      rw [Matrix.isUnit_iff_isUnit_det]
      refine isUnit_iff_ne_zero.mpr fun h0 => hMN ?_
      rw [h1, det_mul, h0, zero_mul]
    have := hMP.mul_left_cancel (h1.symm.trans h2)
    simpa using congrArg transpose this
  /- Step 6: `H_{e₀}` is constant on `W`. -/
  let e₀ : Fin (k + 1) → Fin n := fun i => ⟨i, by omega⟩
  have he₀ : Injective e₀ := fun a b h => Fin.ext (by simpa [e₀] using congrArg Fin.val h)
  let bb : Fin n := ⟨k + 1, by omega⟩
  have hbb : ∀ i, e₀ i ≠ bb := fun i h => by
    have := congrArg Fin.val h; simp [e₀, bb] at this; omega
  have hHinv : ∀ x ∈ W, ∀ p, ∀ τ ∈ Vw p, Hm e₀ (update x p τ) = Hm e₀ x := by
    intro x hx p τ hτ
    have hy := update_mem_univ_pi hx (I := Vw) hτ
    by_cases hp : ∃ i, e₀ i = p
    · obtain ⟨i, rfl⟩ := hp
      have hcong : ∀ j, update x (e₀ i) τ (update e₀ i bb j) = x (update e₀ i bb j) := by
        intro j
        apply update_of_ne
        by_cases hj : j = i
        · rw [hj, update_self]; exact (hbb i).symm
        · rw [update_of_ne hj]; exact fun h => hj (he₀ h)
      rw [hLAM _ hy e₀ he₀ i bb hbb, hLAM x hx e₀ he₀ i bb hbb]
      exact hHcongr _ _ _ hcong
    · push Not at hp
      exact hHcongr _ _ _ fun i => update_of_ne (hp i) _ _
  set H := Hm e₀ x0 with hHdef
  have hHc : ∀ x ∈ W, Hm e₀ x = H := fun x hx =>
    eq_of_update_invariant (V := Vw) (Hm e₀) hHinv hx hx0W
  /- Step 7: `V_p = H U_p` on the sides of `W`. -/
  have hVp : ∀ p, ∀ t ∈ Vw p, ∀ j, deriv (φ' j p) t = ∑ q, deriv (φ q p) t * H q j := by
    intro p t ht j
    set x := update x0 p t with hxdef
    have hx : x ∈ W := update_mem_univ_pi hx0W (I := Vw) ht
    have hxp : x p = t := update_self _ _ _
    obtain ⟨e, he, i0, hei0, hHe⟩ : ∃ e, Injective e ∧ ∃ i0, e i0 = p ∧ Hm e x = H := by
      by_cases hp : ∃ i, e₀ i = p
      · obtain ⟨i, hi⟩ := hp
        exact ⟨e₀, he₀, i, hi, hHc x hx⟩
      · push Not at hp
        refine ⟨update e₀ 0 p, injective_update_of_forall_ne he₀ 0 hp, 0, update_self _ _ _, ?_⟩
        rw [← hLAM x hx e₀ he₀ 0 p hp, hHc x hx]
    have := congrFun (congrFun (hVUH x hx e he) i0) j
    simp only [V, U, Matrix.of_apply, Matrix.mul_apply, hHe, hei0, hxp] at this
    exact this
  have hVH : ∀ x ∈ W, ∀ e : Fin (k + 1) → Fin n, V e x = U e x * H := by
    intro x hx e
    ext i j
    simp only [V, U, Matrix.of_apply, Matrix.mul_apply]
    exact hVp (e i) (x (e i)) (hx (e i) (mem_univ _)) j
  /- Step 8: the pencil `D_α = H D_γ Hᵀ` on `W`. -/
  let B₀ : Fin (k + 1) → Fin n := fun i => ⟨k + 1 + i, by omega⟩
  have hB₀ : Injective B₀ := fun a b h => Fin.ext (by
    have := congrArg Fin.val h; simp [B₀] at this; omega)
  have hAB : ∀ i i', e₀ i ≠ B₀ i' := fun i i' h => by
    have := congrArg Fin.val h; simp [e₀, B₀] at this; omega
  let α : (Fin n → ℝ) → Fin (k + 1) → ℝ := fun x q => deriv (deriv (Φ q)) (innerSum φ q x)
  let γ : (Fin n → ℝ) → Fin (k + 1) → ℝ := fun x j => deriv (deriv (Φ' j)) (innerSum φ' j x)
  have hpencil : ∀ x ∈ W, diagonal (α x) = H * diagonal (γ x) * Hᵀ := by
    intro x hx
    have hhess : U e₀ x * diagonal (α x) * (U B₀ x)ᵀ = V e₀ x * diagonal (γ x) * (V B₀ x)ᵀ := by
      ext i i'
      simp only [Matrix.mul_apply, transpose_apply, U, V, Matrix.of_apply,
        α, γ, Matrix.diagonal_apply, mul_ite, ite_mul, mul_zero, zero_mul, Finset.sum_ite_eq, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
      have := kan_second hIo hJo hJ'o hφ hΦ hφ' hΦ' hzΩ hzΩ' hFΩ (hAB i i') (hWΩ hx)
      refine (Finset.sum_congr rfl fun q _ => ?_).trans
        (this.trans (Finset.sum_congr rfl fun q _ => ?_)) <;> ring
    rw [hVH x hx, hVH x hx, transpose_mul] at hhess
    have e1 : U e₀ x * diagonal (α x) * (U B₀ x)ᵀ =
        U e₀ x * (H * diagonal (γ x) * Hᵀ) * (U B₀ x)ᵀ := by
      rw [hhess]; simp only [Matrix.mul_assoc]
    have hT : IsUnit (U B₀ x)ᵀ.det := by rw [det_transpose]; exact hUunit x hx B₀ hB₀
    exact cancel_left (hUunit x hx e₀ he₀) (cancel_right hT e1)
  /- Step 9: derivative of the pencil at `x0` along every input. -/
  let α3 : Fin (k + 1) → ℝ := fun q => deriv (deriv (deriv (Φ q))) (innerSum φ q x0)
  let γ3 : Fin (k + 1) → ℝ := fun j => deriv (deriv (deriv (Φ' j))) (innerSum φ' j x0)
  have hx0Ω := hWΩ hx0W
  have hdpencil : ∀ a q q', (if q = q' then α3 q * deriv (φ q a) (x0 a) else 0) =
      ∑ j, H q j * (γ3 j * deriv (φ' j a) (x0 a)) * H q' j := by
    intro a q q'
    have h2 : HasDerivAt (fun t => ∑ j, H q j * γ (update x0 a t) j * H q' j)
        (∑ j, H q j * (γ3 j * deriv (φ' j a) (x0 a)) * H q' j) (x0 a) :=
      HasDerivAt.fun_sum fun j _ => ((hasDerivAt_comp_innerSum j x0 a (dφ' x0 hx0Ω j a)
        (dD φ' Φ' J' hΦ' hzΩ' x0 hx0Ω j).2).const_mul _).mul_const _
    have heq : (fun t => ∑ j, H q j * γ (update x0 a t) j * H q' j) =ᶠ[𝓝 (x0 a)]
        fun t => diagonal (α (update x0 a t)) q q' := by
      filter_upwards [(hVwo a).mem_nhds (hx0W a (mem_univ _))] with t ht
      have hy := update_mem_univ_pi hx0W (I := Vw) ht
      rw [hpencil _ hy]
      simp only [Matrix.mul_apply, transpose_apply, Matrix.diagonal_apply, mul_ite, ite_mul, mul_zero, zero_mul, Finset.sum_ite_eq, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
    by_cases hqq : q = q'
    · subst hqq
      simp only [if_true]
      have h1 := hasDerivAt_comp_innerSum q x0 a (dφ x0 hx0Ω q a)
        (dD φ Φ J hΦ hzΩ x0 hx0Ω q).2
      have h1' : HasDerivAt (fun t => diagonal (α (update x0 a t)) q q)
          (α3 q * deriv (φ q a) (x0 a)) (x0 a) := by
        simpa [diagonal_apply_eq, α, α3] using h1
      exact h1'.unique (h2.congr_of_eventuallyEq heq.symm)
    · simp only [hqq, if_false]
      have h1' : HasDerivAt (fun t => diagonal (α (update x0 a t)) q q') 0 (x0 a) := by
        simpa [diagonal_apply_ne _ hqq] using hasDerivAt_const (x0 a) (0 : ℝ)
      exact h1'.unique (h2.congr_of_eventuallyEq heq.symm)
  /- Step 10: linear extension in the direction vector. -/
  let Dlin : (Fin (k + 1) → ℝ) →ₗ[ℝ] Matrix (Fin (k + 1)) (Fin (k + 1)) ℝ :=
    { toFun := fun y => diagonal (fun q => α3 q * y q) -
        H * diagonal (fun j => γ3 j * (Hᵀ *ᵥ y) j) * Hᵀ
      map_add' := by
        intro y y'
        have h1 : (fun q => α3 q * (y + y') q) = fun q => α3 q * y q + α3 q * y' q := by
          funext q; simp only [Pi.add_apply, mul_add]
        have h2 : (fun j => γ3 j * (Hᵀ *ᵥ (y + y')) j) =
            fun j => γ3 j * (Hᵀ *ᵥ y) j + γ3 j * (Hᵀ *ᵥ y') j := by
          funext j; simp only [Matrix.mulVec_add, Pi.add_apply, mul_add]
        beta_reduce
        rw [h1, h2, ← diagonal_add, ← diagonal_add, Matrix.mul_add, Matrix.add_mul]
        abel
      map_smul' := by
        intro c y
        have h1 : (fun q => α3 q * (c • y) q) = c • fun q => α3 q * y q := by
          funext q; simp only [Pi.smul_apply, smul_eq_mul]; ring
        have h2 : (fun j => γ3 j * (Hᵀ *ᵥ (c • y)) j) = c • fun j => γ3 j * (Hᵀ *ᵥ y) j := by
          funext j; simp only [Matrix.mulVec_smul, Pi.smul_apply, smul_eq_mul]; ring
        simp only [h1, h2, diagonal_smul, Matrix.mul_smul, Matrix.smul_mul, RingHom.id_apply,
          smul_sub] }
  have hDlin_row : ∀ i, Dlin (fun q => deriv (φ q (e₀ i)) (x0 (e₀ i))) = 0 := by
    intro i
    ext q q'
    have := hdpencil (e₀ i) q q'
    simp only [Dlin, LinearMap.coe_mk, AddHom.coe_mk, Matrix.sub_apply, Matrix.zero_apply,
      Matrix.mul_apply, transpose_apply, Matrix.diagonal_apply, mul_ite, ite_mul, mul_zero, zero_mul, Finset.sum_ite_eq, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
    rw [sub_eq_zero, this]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [hVp (e₀ i) (x0 (e₀ i)) (hx0W _ (mem_univ _)) j]
    simp only [Matrix.mulVec, dotProduct, transpose_apply, Finset.mul_sum, Finset.sum_mul]
    exact Finset.sum_congr rfl fun q'' _ => by ring
  have hDlin : ∀ y, Dlin y = 0 := by
    intro y
    set X0 := U e₀ x0 with hX0
    have hX0u := hUunit x0 hx0W e₀ he₀
    set c := y ᵥ* X0⁻¹ with hc
    have hy : y = ∑ i, c i • (fun q => deriv (φ q (e₀ i)) (x0 (e₀ i))) := by
      have e1 : c ᵥ* X0 = y := by
        rw [hc, Matrix.vecMul_vecMul, nonsing_inv_mul _ hX0u, Matrix.vecMul_one]
      rw [← e1]
      funext q
      simp [Matrix.vecMul, dotProduct, X0, U, Finset.sum_apply]
    rw [hy, map_sum]
    exact Finset.sum_eq_zero fun i _ => by rw [map_smul, hDlin_row i, smul_zero]
  /- Step 11: monomiality (`KanIdentifiability.monomial_of_pencil`). -/
  let y1 : Fin (k + 1) → ℝ := fun _ => 1
  let y2 : Fin (k + 1) → ℝ := fun q => ((q : ℕ) : ℝ) + 1
  have hpen : ∀ y, H * diagonal (fun j => γ3 j * (Hᵀ *ᵥ y) j) * Hᵀ =
      diagonal (fun q => α3 q * y q) := by
    intro y
    have := hDlin y
    simp only [Dlin, LinearMap.coe_mk, AddHom.coe_mk, sub_eq_zero] at this
    exact this.symm
  obtain ⟨-, -, σ, hσ, -⟩ := monomial_of_pencil H Hᵀ (fun q => α3 q * y1 q)
    (fun q => α3 q * y2 q) (fun j => γ3 j * (Hᵀ *ᵥ y1) j) (fun j => γ3 j * (Hᵀ *ᵥ y2) j)
    (hpen y1) (hpen y2) (fun q => by simpa [y1, α3] using hW3 q) (by
      intro i i' hii'
      have hW3' : ∀ q, α3 q ≠ 0 := hW3
      have hne : ((i' : ℕ) : ℝ) - ((i : ℕ) : ℝ) ≠ 0 := by
        rw [sub_ne_zero]
        intro h
        exact hii' (Fin.ext (by exact_mod_cast h.symm))
      have h3 := mul_ne_zero (mul_ne_zero (hW3' i) (hW3' i')) hne
      intro h0
      apply h3
      simp only [y1, y2] at h0
      linear_combination h0)
  /- Step 12: the scaling relation and Steps 5–6. -/
  have hcol : ∀ q q'', H q'' (σ.symm q) ≠ 0 ↔ q'' = q := by
    intro q q''
    rw [hσ q'' (σ.symm q), Equiv.apply_symm_apply]
  have hscale : ∀ q p, ∀ t ∈ Metric.ball (x0 p) ε,
      deriv (φ' (σ.symm q) p) t = H q (σ.symm q) * deriv (φ q p) t := by
    intro q p t ht
    rw [hVp p t ht (σ.symm q), Finset.sum_eq_single q]
    · ring
    · intro q'' _ hq''
      have : H q'' (σ.symm q) = 0 := by
        by_contra h
        exact hq'' ((hcol q q'').1 h)
      rw [this, mul_zero]
    · intro h; exact absurd (Finset.mem_univ q) h
  exact gauge_of_local_scale I hI φ Φ J hJ hφ hΦ hz φ' Φ' J' hJ' hφ' hΦ' hz' hF x0 hε hWΩ e₀
    (fun x hx => hWU x hx e₀ he₀) σ.symm (fun q => H q (σ.symm q))
    (fun q => (hcol q q).2 rfl) hscale

open KanIdentifiability in
/-- **Width minimality for every `n ≥ 2m`**: under (A2), (A4_m), no analytic KAN with fewer
than `m` nodes realises `F` on `Ω` (padding argument of `KanIdentifiability.kan_width_minimal`,
with `kan_unique_of_two_mul_le` in place of `kan_unique_mod_gauge`). -/
theorem kan_width_minimal_of_two_mul_le {k : ℕ} (hn : 2 * (k + 1) ≤ n)
    (I : Fin n → Set ℝ) (hI : IsOpenBox I)
    (φ : Fin (k + 1) → Fin n → ℝ → ℝ) (Φ : Fin (k + 1) → ℝ → ℝ) (J : Fin (k + 1) → Set ℝ)
    (hJ : ∀ q, IsOpen (J q) ∧ (J q).OrdConnected)
    (hφ : ∀ q p, AnalyticOnNhd ℝ (φ q p) (I p)) (hΦ : ∀ q, AnalyticOnNhd ℝ (Φ q) (J q))
    (hz : ∀ q, ∀ x ∈ Set.univ.pi I, ∑ p, φ q p (x p) ∈ J q)
    (hA2 : ∀ q, ∃ s ∈ J q, iteratedDeriv 3 (Φ q) s ≠ 0)
    (hA4 : ∀ p, ∀ c₀ : ℝ, ∀ c : Fin (k + 1) → ℝ, (∀ t ∈ I p, c₀ + ∑ q, c q * φ q p t = 0) →
      c₀ = 0 ∧ ∀ q, c q = 0)
    {m' : ℕ} (hm' : m' < k + 1)
    (φ' : Fin m' → Fin n → ℝ → ℝ) (Φ' : Fin m' → ℝ → ℝ) (J' : Fin m' → Set ℝ)
    (hJ' : ∀ q, IsOpen (J' q) ∧ (J' q).OrdConnected)
    (hφ' : ∀ q p, AnalyticOnNhd ℝ (φ' q p) (I p)) (hΦ' : ∀ q, AnalyticOnNhd ℝ (Φ' q) (J' q))
    (hz' : ∀ q, ∀ x ∈ Set.univ.pi I, ∑ p, φ' q p (x p) ∈ J' q)
    (hF : ∀ x ∈ Set.univ.pi I,
      ∑ q, Φ q (∑ p, φ q p (x p)) = ∑ q, Φ' q (∑ p, φ' q p (x p))) :
    False := by
  classical
  -- pad the competitor with zero nodes (as in `KanIdentifiability.kan_width_minimal`)
  set φ'' : Fin (k + 1) → Fin n → ℝ → ℝ := fun q p =>
    if h : (q : ℕ) < m' then φ' ⟨q, h⟩ p else fun _ => 0 with hφ''
  set Φ'' : Fin (k + 1) → ℝ → ℝ := fun q =>
    if h : (q : ℕ) < m' then Φ' ⟨q, h⟩ else fun _ => 0 with hΦ''
  set J'' : Fin (k + 1) → Set ℝ := fun q =>
    if h : (q : ℕ) < m' then J' ⟨q, h⟩ else Set.univ with hJ''
  have hJ''p : ∀ q, IsOpen (J'' q) ∧ (J'' q).OrdConnected := by
    intro q
    by_cases h : (q : ℕ) < m'
    · simp only [hJ'', dif_pos h]
      exact hJ' _
    · simp only [hJ'', dif_neg h]
      exact ⟨isOpen_univ, ordConnected_univ⟩
  have hφ''p : ∀ q p, AnalyticOnNhd ℝ (φ'' q p) (I p) := by
    intro q p
    by_cases h : (q : ℕ) < m'
    · simp only [hφ'', dif_pos h]
      exact hφ' _ p
    · simp only [hφ'', dif_neg h]
      exact analyticOnNhd_const
  have hΦ''p : ∀ q, AnalyticOnNhd ℝ (Φ'' q) (J'' q) := by
    intro q
    by_cases h : (q : ℕ) < m'
    · simp only [hΦ'', hJ'', dif_pos h]
      exact hΦ' _
    · simp only [hΦ'', hJ'', dif_neg h]
      exact analyticOnNhd_const
  have hz''p : ∀ q, ∀ x ∈ Set.univ.pi I, ∑ p, φ'' q p (x p) ∈ J'' q := by
    intro q x hx
    by_cases h : (q : ℕ) < m'
    · simp only [hφ'', hJ'', dif_pos h]
      exact hz' _ x hx
    · simp only [hJ'', dif_neg h]
      exact mem_univ _
  have hF'' : ∀ x ∈ Set.univ.pi I,
      ∑ q, Φ q (∑ p, φ q p (x p)) = ∑ q, Φ'' q (∑ p, φ'' q p (x p)) := by
    intro x hx
    rw [hF x hx]
    set H : ℕ → ℝ := fun k => if h : k < m' then Φ' ⟨k, h⟩ (∑ p, φ' ⟨k, h⟩ p (x p)) else 0
      with hH
    have e1 : ∑ q : Fin (k + 1), Φ'' q (∑ p, φ'' q p (x p)) = ∑ q : Fin (k + 1), H q := by
      refine Finset.sum_congr rfl fun q _ => ?_
      by_cases h : (q : ℕ) < m'
      · simp only [hΦ'', hφ'', hH, dif_pos h]
      · simp only [hΦ'', hH, dif_neg h]
    have e2 : ∑ q : Fin m', Φ' q (∑ p, φ' q p (x p)) = ∑ q : Fin m', H q := by
      refine Finset.sum_congr rfl fun q _ => ?_
      simp only [hH, dif_pos q.isLt, Fin.eta]
    rw [e1, e2, Fin.sum_univ_eq_sum_range H, Fin.sum_univ_eq_sum_range H]
    refine Finset.sum_subset (Finset.range_subset_range.mpr hm'.le) ?_
    intro k _ hk
    simp only [Finset.mem_range, not_lt] at hk
    simp only [hH, dif_neg (not_lt.mpr hk)]
  obtain ⟨π, lam, β, d, hlam, -, hinner, -⟩ := kan_unique_of_two_mul_le hn I hI φ Φ J hJ hφ hΦ
    hz φ'' Φ'' J'' hJ''p hφ''p hΦ''p hz''p hA2 hA4 hF''
  -- the node matched with a padded node has constant inner functions
  set q := π.symm ⟨m', hm'⟩ with hqdef
  have hπq : π q = ⟨m', hm'⟩ := by rw [hqdef, Equiv.apply_symm_apply]
  let a : Fin n := ⟨0, by omega⟩
  obtain ⟨x1, hx1, hi⟩ : ∃ x ∈ univ.pi I, deriv (φ q a) (x a) ≠ 0 := by
    obtain ⟨x, hx, h⟩ := exists_point_det_ne_zero hI φ hφ hA4 ![a]
      (fun i j _ => Subsingleton.elim i j) ![q] (fun i j _ => Subsingleton.elim i j)
    exact ⟨x, hx, by simpa [Matrix.det_unique] using h⟩
  apply hi
  have hconst : ∀ t ∈ I a, φ q a t = -β q a / lam q := by
    intro t ht
    have e := hinner q a t ht
    rw [hπq] at e
    simp [hφ''] at e
    field_simp [hlam q]
    linarith
  have : φ q a =ᶠ[𝓝 (x1 a)] fun _ => -β q a / lam q := by
    filter_upwards [(hI a).1.mem_nhds (hx1 a (mem_univ _))] with t ht
    exact hconst t ht
  rw [this.deriv_eq, deriv_const]

/-- **Theorem M for every `n ≥ 2m`** (direct proof; no reduction to
Theorem 2). -/
theorem identifiabilityHolds_of_two_mul_le (hm : 2 ≤ m) (hn : 2 * m ≤ n) :
    IdentifiabilityHolds m n := by
  obtain ⟨k, rfl⟩ : ∃ k, m = k + 1 := ⟨m - 1, by omega⟩
  intro I hI N hN hA2 hA4
  obtain ⟨hJ, hφ, hΦ, hz⟩ := hN
  refine ⟨?_, ?_⟩
  · intro k' hk' N' hN' hF
    obtain ⟨hJ', hφ', hΦ', hz'⟩ := hN'
    exact kan_width_minimal_of_two_mul_le hn I hI N.φ N.Φ N.J hJ hφ hΦ hz hA2 hA4 hk' N'.φ
      N'.Φ N'.J hJ' hφ' hΦ' hz' (fun x hx => (hF hx).symm)
  · intro N' hN' hF
    obtain ⟨hJ', hφ', hΦ', hz'⟩ := hN'
    exact kan_unique_of_two_mul_le hn I hI N.φ N.Φ N.J hJ hφ hΦ hz N'.φ N'.Φ N'.J hJ' hφ'
      hΦ' hz' hA2 hA4 (fun x hx => (hF hx).symm)

/-- **Theorem M, case `n = 2m`.** -/
theorem identifiabilityHolds_two_mul (hm : 2 ≤ m) : IdentifiabilityHolds m (2 * m) :=
  identifiabilityHolds_of_two_mul_le hm le_rfl

/-- **Theorem M, case `n = 2m + 1`.** -/
theorem identifiabilityHolds_two_mul_add_one (hm : 2 ≤ m) :
    IdentifiabilityHolds m (2 * m + 1) :=
  identifiabilityHolds_of_two_mul_le hm (Nat.le_succ _)

/-- **Theorem M**: the statement `TheoremM` holds for all `m ≥ 2`,
`n ≥ 2m`. -/
theorem theoremM : TheoremM := fun _ _ hm hn => identifiabilityHolds_of_two_mul_le hm hn

/-- The same, through the reduction `theoremM_of_cases` (cases `n = 2m`,
`n = 2m + 1`; the range `n ≥ 2m + 2` from Theorem 2). -/
theorem theoremM_via_cases : TheoremM :=
  theoremM_of_cases fun _ hm => ⟨identifiabilityHolds_two_mul hm,
    identifiabilityHolds_two_mul_add_one hm⟩

end KANGeneralizations

#print axioms KANGeneralizations.GaugeEquiv.eqOn_F
#print axioms KANGeneralizations.GaugeEquiv.refl
#print axioms KANGeneralizations.A4_iff_linearIndependent
#print axioms KANGeneralizations.multilinear_eq_zero_of_span
#print axioms KANGeneralizations.exists_mem_det_ne_zero
#print axioms KANGeneralizations.span_deriv_eq_top
#print axioms KANGeneralizations.exists_point_det_ne_zero
#print axioms KANGeneralizations.identifiabilityHolds_of_two_mul_add_two_le
#print axioms KANGeneralizations.theoremM_of_cases
#print axioms KANGeneralizations.eq_of_update_invariant
#print axioms KANGeneralizations.exists_injective_avoid
#print axioms KANGeneralizations.exists_ball_box
#print axioms KANGeneralizations.exists_det_cons_ne_zero
#print axioms KANGeneralizations.det_cons_eq_sum
#print axioms KANGeneralizations.span_deriv_sub_eq_top
#print axioms KANGeneralizations.exists_point_det_cons_ne_zero
#print axioms KANGeneralizations.hasDerivAt_comp_innerSum
#print axioms KANGeneralizations.analyticAt_det_cons
#print axioms KANGeneralizations.indDet_exists_ne_zero
#print axioms KANGeneralizations.injective_update_of_forall_ne
#print axioms KANGeneralizations.exists_comp_innerSum_ne_zero
#print axioms KANGeneralizations.exists_deriv2_ne_zero
#print axioms KANGeneralizations.gauge_of_local_scale
#print axioms KANGeneralizations.kan_unique_of_two_mul_le
#print axioms KANGeneralizations.kan_width_minimal_of_two_mul_le
#print axioms KANGeneralizations.identifiabilityHolds_of_two_mul_le
#print axioms KANGeneralizations.identifiabilityHolds_two_mul
#print axioms KANGeneralizations.identifiabilityHolds_two_mul_add_one
#print axioms KANGeneralizations.theoremM
#print axioms KANGeneralizations.theoremM_via_cases
