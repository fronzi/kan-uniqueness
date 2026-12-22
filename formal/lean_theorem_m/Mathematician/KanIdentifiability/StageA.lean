import Mathematician.KanIdentifiability.LemmaJ

/-!
# Stage A of Theorem 2 (Steps 1–4 of the proof): the algebraic core on a box

Pointwise part (`pointwise_core`): Lemma J applied to the third-order tensor, then the three
Hessian blocks force a single scaling `α_q` for the `A`, `B` and `C` factors and
`Φ_q''(z_q) = α_q² Φ̃_{σ q}''(z̃_{σ q})`.

Box part (`stageA`): on a box `W = ∏ V p` with preconnected factors, the permutation is constant
(the sets `S σ` partition `W` and are closed, hence clopen), the scaling is constant (Step 3,
mixing coordinates in `A` and in `B`), and the `p × A` Hessian identities transport the scaling to
all other inputs (Step 4).

No calculus appears here: all derivatives enter as abstract functions `u q p`, `g2 q`, `g3 q`.
-/

open Matrix

namespace KanIdentifiability

variable {m : ℕ}

/-! ### Linear-algebra helpers -/

lemma eq_zero_of_bilinear {A B : Matrix (Fin m) (Fin m) ℝ} (hA : IsUnit A.det)
    (hB : IsUnit B.det) {d : Fin m → ℝ} (h : ∀ i j, ∑ q, d q * A i q * B j q = 0) : d = 0 := by
  have h1 : A * diagonal (0 : Fin m → ℝ) * Bᵀ = A * diagonal d * Bᵀ := by
    apply contract
    intro i j
    simp only [Pi.zero_apply, mul_zero, Finset.sum_const_zero]
    rw [← h i j]
    exact Finset.sum_congr rfl fun q _ => by ring
  have h2 := normalize hA hB h1
  rw [nonsing_inv_mul A hA, mul_nonsing_inv _ (by rwa [det_transpose]), Matrix.one_mul,
    Matrix.mul_one] at h2
  funext q
  have := congrFun (congrFun h2 q) q
  simpa using this

lemma eq_zero_of_mulVec {A : Matrix (Fin m) (Fin m) ℝ} (hA : IsUnit A.det) {w : Fin m → ℝ}
    (h : ∀ i, ∑ q, A i q * w q = 0) : w = 0 := by
  apply Matrix.eq_zero_of_mulVec_eq_zero (isUnit_iff_ne_zero.mp hA)
  funext i
  simpa [Matrix.mulVec, dotProduct] using h i

lemma exists_col_ne_zero {A : Matrix (Fin m) (Fin m) ℝ} (hA : IsUnit A.det) (q : Fin m) :
    ∃ i, A i q ≠ 0 := by
  by_contra hcon
  push Not at hcon
  exact (isUnit_iff_ne_zero.mp hA) (det_eq_zero_of_column_eq_zero q hcon)

/-- Two proportional columns (the second nonzero) force `det = 0`. -/
lemma det_eq_zero_of_parallel {M : Matrix (Fin m) (Fin m) ℝ} {r q : Fin m} (hrq : r ≠ q)
    (hpar : ∀ i i', M i r * M i' q = M i' r * M i q) (hq : ∃ i, M i q ≠ 0) : M.det = 0 := by
  obtain ⟨i0, hi0⟩ := hq
  set c := M i0 r / M i0 q with hc
  have hcol : ∀ i, M i r = c * M i q := by
    intro i
    rw [hc, div_mul_eq_mul_div, eq_div_iff hi0]
    linear_combination hpar i i0
  rw [← Matrix.exists_mulVec_eq_zero_iff]
  refine ⟨Pi.single r 1 - c • Pi.single q 1, ?_, ?_⟩
  · intro h
    have := congrFun h r
    simp [Pi.single_apply, hrq] at this
  · funext i
    simp [Matrix.mulVec, dotProduct, Pi.single_apply, mul_sub, Finset.sum_sub_distrib,
      Finset.mul_sum, hcol i]
    ring

lemma exists_ne_zero_of_minor (hm : 2 ≤ m) {C : Fin m → Fin 2 → ℝ}
    (hC : ∀ q q', q ≠ q' → C q 0 * C q' 1 - C q 1 * C q' 0 ≠ 0) (q : Fin m) :
    ∃ k, C q k ≠ 0 := by
  obtain ⟨q', hq'⟩ := Fintype.exists_ne_of_one_lt_card (by rw [Fintype.card_fin]; omega) q
  by_contra hcon
  push Not at hcon
  exact hC q q' hq'.symm (by rw [hcon 0, hcon 1]; ring)

/-! ### Pointwise core (Steps 1–2 at one point) -/

/-- Steps 1–2 of the proof of Theorem 2 at a single point. Columns of `A`, `B` are `u_q^A`, `u_q^B`;
`C q` is `u_q^C ∈ ℝ²`; `g2 q = Φ_q''(z_q)`, `g3 q = Φ_q'''(z_q)`; primes for the competitor. -/
theorem pointwise_core (hm : 2 ≤ m) (A B A' B' : Matrix (Fin m) (Fin m) ℝ)
    (C C' : Fin m → Fin 2 → ℝ) (g2 g3 g2' g3' : Fin m → ℝ)
    (hA : IsUnit A.det) (hB : IsUnit B.det)
    (hC : ∀ q q', q ≠ q' → C q 0 * C q' 1 - C q 1 * C q' 0 ≠ 0)
    (hg2 : ∀ q, g2 q ≠ 0) (hg3 : ∀ q, g3 q ≠ 0)
    (hT : ∀ i j k, ∑ q, g3 q * A i q * B j q * C q k = ∑ q, g3' q * A' i q * B' j q * C' q k)
    (hAB : ∀ i j, ∑ q, g2 q * A i q * B j q = ∑ q, g2' q * A' i q * B' j q)
    (hAC : ∀ i k, ∑ q, g2 q * A i q * C q k = ∑ q, g2' q * A' i q * C' q k)
    (hBC : ∀ j k, ∑ q, g2 q * B j q * C q k = ∑ q, g2' q * B' j q * C' q k) :
    IsUnit A'.det ∧ ∃ σ : Equiv.Perm (Fin m), ∃ α : Fin m → ℝ, (∀ q, α q ≠ 0) ∧
      (∀ q i, A' i (σ q) = α q * A i q) ∧ (∀ q j, B' j (σ q) = α q * B j q) ∧
      (∀ q k, C' (σ q) k = α q * C q k) ∧ (∀ q, g2 q = α q ^ 2 * g2' (σ q)) := by
  obtain ⟨hA', -, σ, α, β, γ, hαβγ, hAσ, hBσ, hcσ⟩ :=
    lemmaJ hm A B A' B' (fun q k => g3 q * C q k) (fun q k => g3' q * C' q k) hA hB
      (by
        intro q q' hqq'
        have := mul_ne_zero (mul_ne_zero (hg3 q) (hg3 q')) (hC q q' hqq')
        intro h
        apply this
        linear_combination h)
      (by
        intro i j k
        calc ∑ q, A i q * B j q * (g3 q * C q k) = ∑ q, g3 q * A i q * B j q * C q k :=
              Finset.sum_congr rfl fun q _ => by ring
          _ = ∑ q, g3' q * A' i q * B' j q * C' q k := hT i j k
          _ = ∑ q, A' i q * B' j q * (g3' q * C' q k) :=
              Finset.sum_congr rfl fun q _ => by ring)
  have hα : ∀ q, α q ≠ 0 := fun q h => by
    have := hαβγ q
    rw [h] at this
    simp at this
  have hβ : ∀ q, β q ≠ 0 := fun q h => by
    have := hαβγ q
    rw [h] at this
    simp at this
  have hγ : ∀ q, γ q ≠ 0 := fun q h => by
    have := hαβγ q
    rw [h] at this
    simp at this
  have hCne := exists_ne_zero_of_minor hm hC
  -- `g3'` does not vanish on the matched nodes
  have hg3' : ∀ q, g3' (σ q) ≠ 0 := by
    intro q h
    obtain ⟨k, hk⟩ := hCne q
    have e := hcσ q k
    rw [h, zero_mul] at e
    exact mul_ne_zero (hγ q) (mul_ne_zero (hg3 q) hk) e.symm
  set κ : Fin m → ℝ := fun q => γ q * g3 q / g3' (σ q) with hκdef
  have hκ : ∀ q, κ q ≠ 0 := fun q =>
    div_ne_zero (mul_ne_zero (hγ q) (hg3 q)) (hg3' q)
  have hCσ : ∀ q k, C' (σ q) k = κ q * C q k := by
    intro q k
    have e := hcσ q k
    rw [hκdef]
    show C' (σ q) k = γ q * g3 q / g3' (σ q) * C q k
    rw [div_mul_eq_mul_div, eq_div_iff (hg3' q)]
    linear_combination e
  -- Step 2: the three Hessian blocks
  have reidx : ∀ f : Fin m → ℝ, ∑ q, f q = ∑ q, f (σ q) := fun f =>
    (Equiv.sum_comp σ f).symm
  have D1 : (fun q => g2 q - g2' (σ q) * α q * β q) = 0 := by
    apply eq_zero_of_bilinear hA hB
    intro i j
    have e := hAB i j
    rw [reidx (fun q => g2' q * A' i q * B' j q)] at e
    simp only [hAσ, hBσ] at e
    rw [← sub_eq_zero] at e
    rw [← e, ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun q _ => by ring
  have D2 : ∀ q, g2 q - g2' (σ q) * α q * κ q = 0 := by
    intro q
    obtain ⟨k, hk⟩ := hCne q
    have hw : (fun q => (g2 q - g2' (σ q) * α q * κ q) * C q k) = 0 := by
      apply eq_zero_of_mulVec hA
      intro i
      have e := hAC i k
      rw [reidx (fun q => g2' q * A' i q * C' q k)] at e
      simp only [hAσ, hCσ] at e
      rw [← sub_eq_zero] at e
      rw [← e, ← Finset.sum_sub_distrib]
      exact Finset.sum_congr rfl fun q _ => by ring
    have := congrFun hw q
    simp only [Pi.zero_apply] at this
    exact (mul_eq_zero.mp this).resolve_right hk
  have D3 : ∀ q, g2 q - g2' (σ q) * β q * κ q = 0 := by
    intro q
    obtain ⟨k, hk⟩ := hCne q
    have hw : (fun q => (g2 q - g2' (σ q) * β q * κ q) * C q k) = 0 := by
      apply eq_zero_of_mulVec hB
      intro j
      have e := hBC j k
      rw [reidx (fun q => g2' q * B' j q * C' q k)] at e
      simp only [hBσ, hCσ] at e
      rw [← sub_eq_zero] at e
      rw [← e, ← Finset.sum_sub_distrib]
      exact Finset.sum_congr rfl fun q _ => by ring
    have := congrFun hw q
    simp only [Pi.zero_apply] at this
    exact (mul_eq_zero.mp this).resolve_right hk
  have D1' : ∀ q, g2 q - g2' (σ q) * α q * β q = 0 := fun q => by
    have := congrFun D1 q
    simp only [Pi.zero_apply] at this
    exact this
  have E1 : ∀ q, g2 q = g2' (σ q) * α q * β q := fun q => by
    linarith [D1' q]
  have hg2' : ∀ q, g2' (σ q) ≠ 0 := fun q h => hg2 q (by rw [E1 q, h]; ring)
  have hβκ : ∀ q, β q = κ q := fun q => by
    have e : g2' (σ q) * α q * (β q - κ q) = 0 := by linear_combination D2 q - D1' q
    rcases mul_eq_zero.mp e with h | h
    · exact absurd h (mul_ne_zero (hg2' q) (hα q))
    · linarith
  have hακ : ∀ q, α q = κ q := fun q => by
    have e : g2' (σ q) * κ q * (α q - β q) = 0 := by linear_combination D3 q - D2 q
    rcases mul_eq_zero.mp e with h | h
    · exact absurd h (mul_ne_zero (hg2' q) (hκ q))
    · rw [hβκ q] at h
      linarith
  refine ⟨hA', σ, α, hα, hAσ, fun q j => by rw [hBσ, hβκ, hακ], fun q k => by rw [hCσ, hακ],
    fun q => by rw [E1, hβκ, ← hακ]; ring⟩

/-! ### The box version (Steps 1–4 on a box `W = ∏ V p`) -/

variable {n : ℕ}

lemma update_mem_pi {V : Fin n → Set ℝ} {x : Fin n → ℝ} (hx : x ∈ Set.univ.pi V) {p : Fin n}
    {t : ℝ} (ht : t ∈ V p) : Function.update x p t ∈ Set.univ.pi V := by
  intro p' _
  by_cases h : p' = p
  · subst h
    simpa using ht
  · rw [Function.update_of_ne h]
    exact hx p' (Set.mem_univ _)

/-- **Stage A** (Steps 1–4 of the proof of Theorem 2). On a box `W = ∏ V p` with preconnected
factors, the third-order and Hessian identities together with the Step-0 nonvanishing conditions
force one permutation `π` and nonzero constants `lam` with `u'_{π q, p} = lam_q u_{q,p}` on every
factor `V p`. Here `u q p t` stands for `φ_{q,p}'(t)`, `g2 q x` for `Φ_q''(z_q x)` and `g3 q x` for
`Φ_q'''(z_q x)`; primes denote the competitor. -/
theorem stageA (hm : 2 ≤ m) (eA eB : Fin m → Fin n) (c : Fin 2 → Fin n)
    (hAB : ∀ i j, eA i ≠ eB j)
    (V : Fin n → Set ℝ) (hV : ∀ p, IsPreconnected (V p)) (x0 : Fin n → ℝ)
    (hx0 : x0 ∈ Set.univ.pi V)
    (u u' : Fin m → Fin n → ℝ → ℝ)
    (hu : ∀ q p, ContinuousOn (u q p) (V p)) (hu' : ∀ q p, ContinuousOn (u' q p) (V p))
    (g2 g3 g2' g3' : Fin m → (Fin n → ℝ) → ℝ)
    (hdetA : ∀ x ∈ Set.univ.pi V, (Matrix.of fun q i => u q (eA i) (x (eA i))).det ≠ 0)
    (hdetB : ∀ x ∈ Set.univ.pi V, (Matrix.of fun q j => u q (eB j) (x (eB j))).det ≠ 0)
    (hminor : ∀ x ∈ Set.univ.pi V, ∀ q q', q ≠ q' →
      u q (c 0) (x (c 0)) * u q' (c 1) (x (c 1)) - u q (c 1) (x (c 1)) * u q' (c 0) (x (c 0))
        ≠ 0)
    (hg2 : ∀ x ∈ Set.univ.pi V, ∀ q, g2 q x ≠ 0)
    (hg3 : ∀ x ∈ Set.univ.pi V, ∀ q, g3 q x ≠ 0)
    (hT : ∀ x ∈ Set.univ.pi V, ∀ i j k,
      ∑ q, g3 q x * u q (eA i) (x (eA i)) * u q (eB j) (x (eB j)) * u q (c k) (x (c k)) =
        ∑ q, g3' q x * u' q (eA i) (x (eA i)) * u' q (eB j) (x (eB j)) * u' q (c k) (x (c k)))
    (hHAB : ∀ x ∈ Set.univ.pi V, ∀ i j,
      ∑ q, g2 q x * u q (eA i) (x (eA i)) * u q (eB j) (x (eB j)) =
        ∑ q, g2' q x * u' q (eA i) (x (eA i)) * u' q (eB j) (x (eB j)))
    (hHAC : ∀ x ∈ Set.univ.pi V, ∀ i k,
      ∑ q, g2 q x * u q (eA i) (x (eA i)) * u q (c k) (x (c k)) =
        ∑ q, g2' q x * u' q (eA i) (x (eA i)) * u' q (c k) (x (c k)))
    (hHBC : ∀ x ∈ Set.univ.pi V, ∀ j k,
      ∑ q, g2 q x * u q (eB j) (x (eB j)) * u q (c k) (x (c k)) =
        ∑ q, g2' q x * u' q (eB j) (x (eB j)) * u' q (c k) (x (c k)))
    (hHpA : ∀ x ∈ Set.univ.pi V, ∀ p, p ∉ Set.range eA → ∀ i,
      ∑ q, g2 q x * u q p (x p) * u q (eA i) (x (eA i)) =
        ∑ q, g2' q x * u' q p (x p) * u' q (eA i) (x (eA i))) :
    ∃ π : Equiv.Perm (Fin m), ∃ lam : Fin m → ℝ, (∀ q, lam q ≠ 0) ∧
      ∀ q p, ∀ t ∈ V p, u' (π q) p t = lam q * u q p t := by
  classical
  set W := Set.univ.pi V with hW
  -- the factor matrices at a point
  let Am : (Fin n → ℝ) → Matrix (Fin m) (Fin m) ℝ := fun x => fun i q => u q (eA i) (x (eA i))
  let Am' : (Fin n → ℝ) → Matrix (Fin m) (Fin m) ℝ := fun x => fun i q => u' q (eA i) (x (eA i))
  let Bm : (Fin n → ℝ) → Matrix (Fin m) (Fin m) ℝ := fun x => fun j q => u q (eB j) (x (eB j))
  let Bm' : (Fin n → ℝ) → Matrix (Fin m) (Fin m) ℝ := fun x => fun j q => u' q (eB j) (x (eB j))
  let Cm : (Fin n → ℝ) → Fin m → Fin 2 → ℝ := fun x q k => u q (c k) (x (c k))
  let Cm' : (Fin n → ℝ) → Fin m → Fin 2 → ℝ := fun x q k => u' q (c k) (x (c k))
  have hAu : ∀ x ∈ W, IsUnit (Am x).det := fun x hx => by
    rw [isUnit_iff_ne_zero, ← det_transpose]
    exact hdetA x hx
  have hBu : ∀ x ∈ W, IsUnit (Bm x).det := fun x hx => by
    rw [isUnit_iff_ne_zero, ← det_transpose]
    exact hdetB x hx
  -- the property "σ matches at x with scalings α"
  let P : (Fin n → ℝ) → Equiv.Perm (Fin m) → Prop := fun x σ => ∃ α : Fin m → ℝ,
    (∀ q, α q ≠ 0) ∧ (∀ q i, Am' x i (σ q) = α q * Am x i q) ∧
      (∀ q j, Bm' x j (σ q) = α q * Bm x j q) ∧ (∀ q, g2 q x = α q ^ 2 * g2' (σ q) x)
  have core : ∀ x ∈ W, ∃ σ, P x σ := by
    intro x hx
    obtain ⟨-, σ, α, hα, hA', hB', -, hg⟩ := pointwise_core hm (Am x) (Bm x) (Am' x) (Bm' x)
      (Cm x) (Cm' x) (fun q => g2 q x) (fun q => g3 q x) (fun q => g2' q x) (fun q => g3' q x)
      (hAu x hx) (hBu x hx) (fun q q' h => hminor x hx q q' h) (hg2 x hx) (hg3 x hx)
      (hT x hx) (hHAB x hx) (hHAC x hx) (hHBC x hx)
    exact ⟨σ, α, hα, hA', hB', hg⟩
  -- the parallelism sets
  let S : Equiv.Perm (Fin m) → Set W := fun σ =>
    {y | ∀ q i i', Am' y.1 i (σ q) * Am y.1 i' q = Am' y.1 i' (σ q) * Am y.1 i q}
  have memS : ∀ y : W, ∀ σ, P y.1 σ → y ∈ S σ := by
    rintro y σ ⟨α, -, hA', -, -⟩ q i i'
    rw [hA', hA']
    ring
  have uniqS : ∀ y : W, ∀ σ σ', P y.1 σ' → y ∈ S σ → σ = σ' := by
    rintro y σ σ' ⟨α, hα, hA', -, -⟩ hy
    ext q
    set r := σ'.symm (σ q) with hr
    have hσr : σ' r = σ q := by rw [hr, Equiv.apply_symm_apply]
    by_contra hne
    have hrq : r ≠ q := by
      intro h
      apply hne
      rw [← hσr, h]
    apply isUnit_iff_ne_zero.mp (hAu y.1 y.2)
    apply det_eq_zero_of_parallel hrq _ (exists_col_ne_zero (hAu y.1 y.2) q)
    intro i i'
    have e := hy q i i'
    rw [← hσr, hA', hA'] at e
    apply mul_left_cancel₀ (hα r)
    linear_combination e
  -- continuity of the entries on the subtype
  have contU : ∀ (w : Fin m → Fin n → ℝ → ℝ), (∀ q p, ContinuousOn (w q p) (V p)) →
      ∀ q p, Continuous fun y : W => w q p (y.1 p) := by
    intro w hw q p
    exact (hw q p).comp_continuous ((continuous_apply p).comp continuous_subtypeVal)
      fun y => y.2 p (Set.mem_univ p)
  have closedS : ∀ σ, IsClosed (S σ) := by
    intro σ
    simp only [S, Set.setOf_forall]
    refine isClosed_iInter fun q => isClosed_iInter fun i => isClosed_iInter fun i' => ?_
    exact isClosed_eq (((contU u' hu') _ _).mul ((contU u hu) _ _))
      (((contU u' hu') _ _).mul ((contU u hu) _ _))
  have complS : ∀ σ, (S σ)ᶜ = ⋃ σ' : {σ' : Equiv.Perm (Fin m) // σ' ≠ σ}, S σ'.1 := by
    intro σ
    ext y
    simp only [Set.mem_compl_iff, Set.mem_iUnion]
    constructor
    · intro hy
      obtain ⟨σ', hσ'⟩ := core y.1 y.2
      refine ⟨⟨σ', fun h => hy (h ▸ memS y σ' hσ')⟩, memS y σ' hσ'⟩
    · rintro ⟨⟨σ', hne⟩, hy'⟩ hy
      obtain ⟨τ, hτ⟩ := core y.1 y.2
      exact hne ((uniqS y σ' τ hτ hy').trans (uniqS y σ τ hτ hy).symm)
  have clopenS : ∀ σ, IsClopen (S σ) := by
    intro σ
    refine ⟨closedS σ, ?_⟩
    rw [← isClosed_compl_iff, complS σ]
    exact isClosed_iUnion_of_finite fun σ' => closedS σ'.1
  haveI : PreconnectedSpace W :=
    isPreconnected_iff_preconnectedSpace.mp (isPreconnected_univ_pi hV)
  obtain ⟨π, hπ0⟩ := core x0 hx0
  have Suniv : S π = Set.univ :=
    (clopenS π).eq_univ ⟨⟨x0, hx0⟩, memS ⟨x0, hx0⟩ π hπ0⟩
  have Pall : ∀ x ∈ W, P x π := by
    intro x hx
    obtain ⟨τ, hτ⟩ := core x hx
    have hxS : (⟨x, hx⟩ : W) ∈ S π := by rw [Suniv]; trivial
    rwa [uniqS ⟨x, hx⟩ π τ hτ hxS]
  -- Step 3: the scaling is constant
  obtain ⟨lam, hlam, hA0, hB0, -⟩ := hπ0
  have Ares : ∀ x ∈ W, ∀ q i, Am' x i (π q) = lam q * Am x i q := by
    intro x hx q i
    let y : Fin n → ℝ := fun p => if p ∈ Set.range eA then x p else x0 p
    have hy : y ∈ W := by
      intro p _
      by_cases h : p ∈ Set.range eA
      · simp only [y, if_pos h]
        exact hx p (Set.mem_univ _)
      · simp only [y, if_neg h]
        exact hx0 p (Set.mem_univ _)
    have yA : ∀ i, y (eA i) = x (eA i) := fun i => by simp [y]
    have yB : ∀ j, y (eB j) = x0 (eB j) := fun j => by
      have : eB j ∉ Set.range eA := by
        rintro ⟨i, hi⟩
        exact hAB i j hi
      simp only [y, if_neg this]
    obtain ⟨α, -, hAy, hBy, -⟩ := Pall y hy
    have hαq : α q = lam q := by
      obtain ⟨j, hj⟩ := exists_col_ne_zero (hBu x0 hx0) q
      apply mul_right_cancel₀ hj
      have e1 := hBy q j
      have e2 := hB0 q j
      simp only [Bm, Bm', yB] at e1 e2 hj ⊢
      rw [← e1, e2]
    have e := hAy q i
    simp only [Am', Am, yA] at e ⊢
    rw [e, hαq]
  have g2res : ∀ x ∈ W, ∀ q, g2 q x = lam q ^ 2 * g2' (π q) x := by
    intro x hx q
    obtain ⟨α, -, hAx, -, hg⟩ := Pall x hx
    obtain ⟨i, hi⟩ := exists_col_ne_zero (hAu x hx) q
    have : α q = lam q := by
      apply mul_right_cancel₀ hi
      rw [← hAx, Ares x hx]
    rw [hg, this]
  -- Step 4 and conclusion
  have main : ∀ x ∈ W, ∀ q p, u' (π q) p (x p) = lam q * u q p (x p) := by
    intro x hx q p
    by_cases hp : p ∈ Set.range eA
    · obtain ⟨i, rfl⟩ := hp
      have := Ares x hx q i
      simpa [Am, Am'] using this
    · have hw : (fun q => g2 q x * u q p (x p) - g2' (π q) x * u' (π q) p (x p) * lam q) = 0 := by
        apply eq_zero_of_mulVec (hAu x hx)
        intro i
        have e := hHpA x hx p hp i
        rw [← (Equiv.sum_comp π (fun q => g2' q x * u' q p (x p) * u' q (eA i) (x (eA i))))]
          at e
        have e' : ∀ q, u' (π q) (eA i) (x (eA i)) = lam q * u q (eA i) (x (eA i)) := by
          intro q
          have := Ares x hx q i
          simpa [Am, Am'] using this
        simp only [e'] at e
        rw [← sub_eq_zero] at e
        rw [← e, ← Finset.sum_sub_distrib]
        exact Finset.sum_congr rfl fun q _ => by simp only [Am]; ring
      have e := congrFun hw q
      simp only [Pi.zero_apply] at e
      rw [g2res x hx q] at e
      have hg2' : g2' (π q) x ≠ 0 := fun h => hg2 x hx q (by rw [g2res x hx q, h, mul_zero])
      have e2 : (lam q * g2' (π q) x) * (lam q * u q p (x p) - u' (π q) p (x p)) = 0 := by
        linear_combination e
      rcases mul_eq_zero.mp e2 with h | h
      · exact absurd h (mul_ne_zero (hlam q) hg2')
      · linarith
  refine ⟨π, lam, hlam, fun q p t ht => ?_⟩
  have := main _ (update_mem_pi hx0 ht) q p
  simpa using this

end KanIdentifiability

#print axioms KanIdentifiability.eq_zero_of_bilinear
#print axioms KanIdentifiability.eq_zero_of_mulVec
#print axioms KanIdentifiability.det_eq_zero_of_parallel
#print axioms KanIdentifiability.pointwise_core
#print axioms KanIdentifiability.stageA
