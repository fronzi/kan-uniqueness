import Mathlib

/-!
# Lemma J (full-rank Kruskal uniqueness for an `m × m × 2` tensor)

Conventions. Factor vectors are stored as columns: `a_q i = A i q`, `b_q j = B j q`,
`ã_q i = A' i q`, `b̃_q j = B' j q`, and `c_q k = c q k` (`k : Fin 2`). The tensor identity
`∑_q a_q ⊗ b_q ⊗ c_q = ∑_q ã_q ⊗ b̃_q ⊗ c̃_q` is the entrywise hypothesis `hT`.
"`(a_q)` is a basis" is `IsUnit A.det`; "`c_q, c_{q'}` linearly independent" for `q ≠ q'` is
`c q 0 * c q' 1 - c q 1 * c q' 0 ≠ 0`.

Route: with `X = A⁻¹ A'` and `G = B'ᵀ (Bᵀ)⁻¹` every contraction of the third slot reads
`X · diag(c̃·w) · G = diag(c·w)`. Taking `w = (1,t)` with `t` generic and `w' = (0,1)` gives two
such identities; cancelling `G` (resp. `X`) yields `diag(v) X diag(u') = diag(u) X diag(v')`
(resp. the transposed relation for `G`), which forces `X` and `G` to be monomial with the same
permutation, because `u_i v_{i'} - u_{i'} v_i = det[c_i c_{i'}] ≠ 0`.

Also included: the algebraic separation-of-variables step of Proposition 1.
-/

open Matrix

namespace KanIdentifiability

variable {m : ℕ}

/-! ### Auxiliary matrix lemmas -/

/-- Contracting the third slot: an entrywise identity of weighted sums is a matrix identity. -/
lemma contract {A B A' B' : Matrix (Fin m) (Fin m) ℝ} {d d' : Fin m → ℝ}
    (h : ∀ i j, ∑ q, A i q * B j q * d q = ∑ q, A' i q * B' j q * d' q) :
    A * diagonal d * Bᵀ = A' * diagonal d' * B'ᵀ := by
  ext i j
  rw [Matrix.mul_apply, Matrix.mul_apply]
  simp only [mul_diagonal, transpose_apply]
  calc ∑ q, A i q * d q * B j q = ∑ q, A i q * B j q * d q :=
        Finset.sum_congr rfl fun q _ => by ring
    _ = ∑ q, A' i q * B' j q * d' q := h i j
    _ = ∑ q, A' i q * d' q * B' j q := Finset.sum_congr rfl fun q _ => by ring

/-- Change of basis `X = A⁻¹ A'`, `G = B'ᵀ (Bᵀ)⁻¹`. -/
lemma normalize {A B A' B' : Matrix (Fin m) (Fin m) ℝ} (hA : IsUnit A.det) (hB : IsUnit B.det)
    {d d' : Fin m → ℝ} (h : A * diagonal d * Bᵀ = A' * diagonal d' * B'ᵀ) :
    (A⁻¹ * A') * diagonal d' * (B'ᵀ * (Bᵀ)⁻¹) = diagonal d := by
  have hBt : IsUnit Bᵀ.det := by rwa [det_transpose]
  calc (A⁻¹ * A') * diagonal d' * (B'ᵀ * (Bᵀ)⁻¹)
        = A⁻¹ * (A' * diagonal d' * B'ᵀ) * (Bᵀ)⁻¹ := by simp only [Matrix.mul_assoc]
    _ = A⁻¹ * (A * diagonal d * Bᵀ) * (Bᵀ)⁻¹ := by rw [h]
    _ = (A⁻¹ * A) * diagonal d * (Bᵀ * (Bᵀ)⁻¹) := by simp only [Matrix.mul_assoc]
    _ = diagonal d := by
        rw [nonsing_inv_mul A hA, mul_nonsing_inv _ hBt, Matrix.one_mul, Matrix.mul_one]

lemma cancel_right {X Y G : Matrix (Fin m) (Fin m) ℝ} (hG : IsUnit G.det)
    (h : X * G = Y * G) : X = Y := by
  calc X = X * G * G⁻¹ := by rw [Matrix.mul_assoc, mul_nonsing_inv G hG, Matrix.mul_one]
    _ = Y * G * G⁻¹ := by rw [h]
    _ = Y := by rw [Matrix.mul_assoc, mul_nonsing_inv G hG, Matrix.mul_one]

lemma cancel_left {X Y G : Matrix (Fin m) (Fin m) ℝ} (hG : IsUnit G.det)
    (h : G * X = G * Y) : X = Y := by
  calc X = G⁻¹ * (G * X) := by rw [← Matrix.mul_assoc, nonsing_inv_mul G hG, Matrix.one_mul]
    _ = G⁻¹ * (G * Y) := by rw [h]
    _ = Y := by rw [← Matrix.mul_assoc, nonsing_inv_mul G hG, Matrix.one_mul]

/-! ### The pencil lemma: `X` and `G` are monomial with a common permutation -/

/-- If `X · diag u' · G = diag u` and `X · diag v' · G = diag v` with all `u i ≠ 0` and the
pairs `(u i, v i)` pairwise non-proportional, then `X`, `G` are invertible and monomial:
`X i q ≠ 0 ↔ i = σ q` and `G q j ≠ 0 ↔ j = σ q` for a single permutation `σ`. -/
theorem monomial_of_pencil (X G : Matrix (Fin m) (Fin m) ℝ) (u v u' v' : Fin m → ℝ)
    (h1 : X * diagonal u' * G = diagonal u) (h2 : X * diagonal v' * G = diagonal v)
    (hu : ∀ i, u i ≠ 0) (hd : ∀ i i', i ≠ i' → u i * v i' - u i' * v i ≠ 0) :
    IsUnit X.det ∧ IsUnit G.det ∧ ∃ σ : Equiv.Perm (Fin m),
      (∀ i q, X i q ≠ 0 ↔ i = σ q) ∧ (∀ q j, G q j ≠ 0 ↔ j = σ q) := by
  -- determinants
  have hdet : X.det * (∏ q, u' q) * G.det = ∏ i, u i := by
    have := congrArg Matrix.det h1
    rwa [det_mul, det_mul, det_diagonal, det_diagonal] at this
  have hprod : (∏ i, u i) ≠ 0 := Finset.prod_ne_zero_iff.mpr fun i _ => hu i
  rw [← hdet] at hprod
  have hX : X.det ≠ 0 := fun h => hprod (by rw [h]; ring)
  have hG : G.det ≠ 0 := fun h => hprod (by rw [h]; ring)
  have hu' : ∀ q, u' q ≠ 0 := by
    intro q hq
    apply hprod
    rw [Finset.prod_eq_zero (Finset.mem_univ q) hq]
    ring
  have hXu : IsUnit X.det := isUnit_iff_ne_zero.mpr hX
  have hGu : IsUnit G.det := isUnit_iff_ne_zero.mpr hG
  -- commutation relations
  have R1 : diagonal v * X * diagonal u' = diagonal u * X * diagonal v' := by
    apply cancel_right hGu
    calc diagonal v * X * diagonal u' * G = diagonal v * (X * diagonal u' * G) := by
          simp only [Matrix.mul_assoc]
      _ = diagonal u * (X * diagonal v' * G) := by
          rw [h1, h2, diagonal_mul_diagonal, diagonal_mul_diagonal]
          congr 1
          funext i
          ring
      _ = diagonal u * X * diagonal v' * G := by simp only [Matrix.mul_assoc]
  have R2 : diagonal u' * G * diagonal v = diagonal v' * G * diagonal u := by
    apply cancel_left hXu
    calc X * (diagonal u' * G * diagonal v) = (X * diagonal u' * G) * diagonal v := by
          simp only [Matrix.mul_assoc]
      _ = (X * diagonal v' * G) * diagonal u := by
          rw [h1, h2, diagonal_mul_diagonal, diagonal_mul_diagonal]
          congr 1
          funext i
          ring
      _ = X * (diagonal v' * G * diagonal u) := by simp only [Matrix.mul_assoc]
  have r1 : ∀ i q, X i q ≠ 0 → v i * u' q = u i * v' q := by
    intro i q hiq
    have e := congrFun (congrFun R1 i) q
    simp only [mul_diagonal, diagonal_mul] at e
    apply mul_right_cancel₀ hiq
    linear_combination e
  have r2 : ∀ q j, G q j ≠ 0 → v j * u' q = u j * v' q := by
    intro q j hqj
    have e := congrFun (congrFun R2 q) j
    simp only [mul_diagonal, diagonal_mul] at e
    apply mul_right_cancel₀ hqj
    linear_combination e
  -- the pairs (u i, v i) are pairwise non-proportional
  have key : ∀ i i' q, v i * u' q = u i * v' q → v i' * u' q = u i' * v' q → i = i' := by
    intro i i' q e1 e2
    by_contra hne
    apply hd i i' hne
    apply mul_left_cancel₀ (hu' q)
    linear_combination (u i) * e2 - (u i') * e1
  -- nonzero entries in every column / row
  have colX : ∀ q, ∃ i, X i q ≠ 0 := by
    intro q
    by_contra hcon
    push Not at hcon
    exact hX (det_eq_zero_of_column_eq_zero q hcon)
  have rowX : ∀ i, ∃ q, X i q ≠ 0 := by
    intro i
    by_contra hcon
    push Not at hcon
    exact hX (det_eq_zero_of_row_eq_zero i hcon)
  have rowG : ∀ q, ∃ j, G q j ≠ 0 := by
    intro q
    by_contra hcon
    push Not at hcon
    exact hG (det_eq_zero_of_row_eq_zero q hcon)
  choose f hf using colX
  choose g hg using rowG
  have hfX : ∀ i q, X i q ≠ 0 ↔ i = f q := by
    intro i q
    constructor
    · intro h
      exact key i (f q) q (r1 i q h) (r1 _ q (hf q))
    · rintro rfl
      exact hf q
  have hgG : ∀ q j, G q j ≠ 0 ↔ j = g q := by
    intro q j
    constructor
    · intro h
      exact key j (g q) q (r2 q j h) (r2 q _ (hg q))
    · rintro rfl
      exact hg q
  have hsurj : Function.Surjective f := by
    intro i
    obtain ⟨q, hq⟩ := rowX i
    exact ⟨q, ((hfX i q).1 hq).symm⟩
  have hbij : Function.Bijective f := ⟨Finite.injective_iff_surjective.mpr hsurj, hsurj⟩
  -- the two permutations agree
  have hfg : ∀ q, g q = f q := by
    intro q
    by_contra hne
    have e := congrFun (congrFun h1 (f q)) (g q)
    rw [diagonal_apply_ne _ (Ne.symm hne), Matrix.mul_apply, Finset.sum_eq_single q] at e
    · rw [mul_diagonal] at e
      exact mul_ne_zero (mul_ne_zero (hf q) (hu' q)) (hg q) e
    · intro l _ hl
      have hx : X (f q) l = 0 := by
        by_contra hx
        exact hl (hbij.1 ((hfX _ _).1 hx)).symm
      rw [mul_diagonal, hx, zero_mul, zero_mul]
    · intro h
      exact absurd (Finset.mem_univ q) h
  refine ⟨hXu, hGu, Equiv.ofBijective f hbij, fun i q => hfX i q, fun q j => ?_⟩
  rw [hgG, hfg]
  rfl

/-! ### Lemma J -/

/-- **Lemma J**, existence part. Columns of `A, B, A', B'` are the factor
vectors; `c q` and `c' q` are the third factors in `ℝ²`. -/
theorem lemmaJ (hm : 2 ≤ m) (A B A' B' : Matrix (Fin m) (Fin m) ℝ) (c c' : Fin m → Fin 2 → ℝ)
    (hA : IsUnit A.det) (hB : IsUnit B.det)
    (hc : ∀ q q', q ≠ q' → c q 0 * c q' 1 - c q 1 * c q' 0 ≠ 0)
    (hT : ∀ i j k, ∑ q, A i q * B j q * c q k = ∑ q, A' i q * B' j q * c' q k) :
    IsUnit A'.det ∧ IsUnit B'.det ∧ ∃ π : Equiv.Perm (Fin m), ∃ α β γ : Fin m → ℝ,
      (∀ q, α q * β q * γ q = 1) ∧
      (∀ q i, A' i (π q) = α q * A i q) ∧ (∀ q j, B' j (π q) = β q * B j q) ∧
      (∀ q k, c' (π q) k = γ q * c q k) := by
  -- each `c q` is nonzero (this is where `2 ≤ m` enters)
  have hc0 : ∀ q, c q 0 ≠ 0 ∨ c q 1 ≠ 0 := by
    intro q
    obtain ⟨q', hq'⟩ := Fintype.exists_ne_of_one_lt_card (by rw [Fintype.card_fin]; omega) q
    by_contra hcon
    push Not at hcon
    exact hc q q' hq'.symm (by rw [hcon.1, hcon.2]; ring)
  -- a generic weight `w = (1, t)` avoiding all lines `c_q^⊥`
  obtain ⟨t, ht⟩ := Infinite.exists_notMem_finset (Finset.univ.image fun q => -c q 0 / c q 1)
  have hu : ∀ q, c q 0 + t * c q 1 ≠ 0 := by
    intro q hq
    by_cases h1 : c q 1 = 0
    · rw [h1, mul_zero, add_zero] at hq
      rcases hc0 q with h | h <;> contradiction
    · apply ht
      refine Finset.mem_image.mpr ⟨q, Finset.mem_univ q, ?_⟩
      rw [div_eq_iff h1]
      linarith
  have hTu : ∀ i j, ∑ q, A i q * B j q * (c q 0 + t * c q 1)
      = ∑ q, A' i q * B' j q * (c' q 0 + t * c' q 1) := by
    intro i j
    have L : ∀ (P Q : Matrix (Fin m) (Fin m) ℝ) (d : Fin m → Fin 2 → ℝ),
        ∑ q, P i q * Q j q * (d q 0 + t * d q 1)
          = ∑ q, P i q * Q j q * d q 0 + t * ∑ q, P i q * Q j q * d q 1 := by
      intro P Q d
      rw [Finset.mul_sum, ← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun q _ => by ring
    rw [L, L, hT i j 0, hT i j 1]
  -- change of basis
  obtain ⟨X, hX⟩ : ∃ X, X = A⁻¹ * A' := ⟨_, rfl⟩
  obtain ⟨G, hG⟩ : ∃ G, G = B'ᵀ * (Bᵀ)⁻¹ := ⟨_, rfl⟩
  have hN : ∀ d d' : Fin m → ℝ,
      (∀ i j, ∑ q, A i q * B j q * d q = ∑ q, A' i q * B' j q * d' q) →
        X * diagonal d' * G = diagonal d := by
    intro d d' h
    rw [hX, hG]
    exact normalize hA hB (contract h)
  have hk : ∀ k, X * diagonal (fun q => c' q k) * G = diagonal (fun q => c q k) :=
    fun k => hN _ _ fun i j => hT i j k
  obtain ⟨hXu, hGu, σ, hσX, hσG⟩ := monomial_of_pencil X G
    (fun q => c q 0 + t * c q 1) (fun q => c q 1)
    (fun q => c' q 0 + t * c' q 1) (fun q => c' q 1)
    (hN _ _ hTu) (hk 1) hu (by
      intro i i' h h'
      apply hc i i' h
      linear_combination h')
  have hBt : IsUnit Bᵀ.det := by rwa [det_transpose]
  have hAX : A' = A * X := by
    rw [hX, ← Matrix.mul_assoc, mul_nonsing_inv A hA, Matrix.one_mul]
  have hBG : B'ᵀ = G * Bᵀ := by
    rw [hG, Matrix.mul_assoc, nonsing_inv_mul _ hBt, Matrix.mul_one]
  -- columns of `A'` and `B'`
  have hXcol : ∀ q i, A' i (σ.symm q) = X q (σ.symm q) * A i q := by
    intro q i
    rw [hAX, Matrix.mul_apply, Finset.sum_eq_single q]
    · ring
    · intro l _ hl
      have hx : X l (σ.symm q) = 0 := by
        by_contra hx
        exact hl (by rw [(hσX l _).1 hx, Equiv.apply_symm_apply])
      rw [hx, mul_zero]
    · intro h
      exact absurd (Finset.mem_univ q) h
  have hGrow : ∀ q j, B' j (σ.symm q) = G (σ.symm q) q * B j q := by
    intro q j
    have e : B' j (σ.symm q) = (G * Bᵀ) (σ.symm q) j := by rw [← hBG, transpose_apply]
    rw [e, Matrix.mul_apply, Finset.sum_eq_single q]
    · rw [transpose_apply]
    · intro l _ hl
      have hx : G (σ.symm q) l = 0 := by
        by_contra hx
        exact hl (by rw [(hσG _ l).1 hx, Equiv.apply_symm_apply])
      rw [hx, zero_mul]
    · intro h
      exact absurd (Finset.mem_univ q) h
  -- third factors
  have hcrel : ∀ q k, X q (σ.symm q) * c' (σ.symm q) k * G (σ.symm q) q = c q k := by
    intro q k
    have e := congrFun (congrFun (hk k) q) q
    rw [diagonal_apply_eq, Matrix.mul_apply, Finset.sum_eq_single (σ.symm q)] at e
    · rw [mul_diagonal] at e
      exact e
    · intro l _ hl
      have hx : X q l = 0 := by
        by_contra hx
        exact hl (by rw [(hσX q l).1 hx, Equiv.symm_apply_apply])
      rw [mul_diagonal, hx, zero_mul, zero_mul]
    · intro h
      exact absurd (Finset.mem_univ _) h
  have hα : ∀ q, X q (σ.symm q) ≠ 0 := fun q => (hσX q _).2 (by simp)
  have hβ : ∀ q, G (σ.symm q) q ≠ 0 := fun q => (hσG _ q).2 (by simp)
  refine ⟨?_, ?_, σ.symm, fun q => X q (σ.symm q), fun q => G (σ.symm q) q,
    fun q => (X q (σ.symm q) * G (σ.symm q) q)⁻¹, ?_, hXcol, hGrow, ?_⟩
  · rw [hAX, det_mul]
    exact hA.mul hXu
  · rw [← det_transpose, hBG, det_mul]
    exact hGu.mul hBt
  · intro q
    exact mul_inv_cancel₀ (mul_ne_zero (hα q) (hβ q))
  · intro q k
    show c' (σ.symm q) k = (X q (σ.symm q) * G (σ.symm q) q)⁻¹ * c q k
    rw [eq_inv_mul_iff_mul_eq₀ (mul_ne_zero (hα q) (hβ q))]
    linear_combination hcrel q k

/-- **Lemma J**, uniqueness of the permutation. Only the relation on the third factors and the
pairwise independence of the `c q` are needed. -/
theorem lemmaJ_perm_unique (c c' : Fin m → Fin 2 → ℝ)
    (hc : ∀ q q', q ≠ q' → c q 0 * c q' 1 - c q 1 * c q' 0 ≠ 0)
    (π₁ π₂ : Equiv.Perm (Fin m)) (γ₁ γ₂ : Fin m → ℝ) (hγ₁ : ∀ q, γ₁ q ≠ 0)
    (h₁ : ∀ q k, c' (π₁ q) k = γ₁ q * c q k) (h₂ : ∀ q k, c' (π₂ q) k = γ₂ q * c q k) :
    π₁ = π₂ := by
  apply Equiv.ext
  intro q
  by_contra hne
  obtain ⟨q', hq'⟩ : ∃ q', π₂ q' = π₁ q := ⟨π₂.symm (π₁ q), by simp⟩
  have hqq : q ≠ q' := by
    rintro rfl
    exact hne hq'.symm
  have e : ∀ k, γ₁ q * c q k = γ₂ q' * c q' k := fun k => by rw [← h₁, ← h₂, hq']
  apply hc q q' hqq
  apply mul_left_cancel₀ (hγ₁ q)
  linear_combination (c q' 1) * e 0 - (c q' 0) * e 1

/-- **Lemma J**, full uniqueness in the form of the conclusion of `lemmaJ`: any two witness
tuples `(π, α, β, γ)` coincide. -/
theorem lemmaJ_unique (hm : 2 ≤ m) (A B A' B' : Matrix (Fin m) (Fin m) ℝ)
    (c c' : Fin m → Fin 2 → ℝ) (hA : IsUnit A.det) (hB : IsUnit B.det)
    (hc : ∀ q q', q ≠ q' → c q 0 * c q' 1 - c q 1 * c q' 0 ≠ 0)
    (π₁ π₂ : Equiv.Perm (Fin m)) (α₁ β₁ γ₁ α₂ β₂ γ₂ : Fin m → ℝ)
    (h₁ : ∀ q, α₁ q * β₁ q * γ₁ q = 1)
    (hA₁ : ∀ q i, A' i (π₁ q) = α₁ q * A i q) (hB₁ : ∀ q j, B' j (π₁ q) = β₁ q * B j q)
    (hc₁ : ∀ q k, c' (π₁ q) k = γ₁ q * c q k)
    (hA₂ : ∀ q i, A' i (π₂ q) = α₂ q * A i q) (hB₂ : ∀ q j, B' j (π₂ q) = β₂ q * B j q)
    (hc₂ : ∀ q k, c' (π₂ q) k = γ₂ q * c q k) :
    π₁ = π₂ ∧ α₁ = α₂ ∧ β₁ = β₂ ∧ γ₁ = γ₂ := by
  have hγ₁ : ∀ q, γ₁ q ≠ 0 := fun q => right_ne_zero_of_mul_eq_one (h₁ q)
  have hπ := lemmaJ_perm_unique c c' hc π₁ π₂ γ₁ γ₂ hγ₁ hc₁ hc₂
  subst hπ
  refine ⟨rfl, ?_, ?_, ?_⟩
  · funext q
    obtain ⟨i, hi⟩ : ∃ i, A i q ≠ 0 := by
      by_contra hcon
      push Not at hcon
      exact (isUnit_iff_ne_zero.mp hA) (det_eq_zero_of_column_eq_zero q hcon)
    exact mul_right_cancel₀ hi ((hA₁ q i).symm.trans (hA₂ q i))
  · funext q
    obtain ⟨j, hj⟩ : ∃ j, B j q ≠ 0 := by
      by_contra hcon
      push Not at hcon
      exact (isUnit_iff_ne_zero.mp hB) (det_eq_zero_of_column_eq_zero q hcon)
    exact mul_right_cancel₀ hj ((hB₁ q j).symm.trans (hB₂ q j))
  · funext q
    obtain ⟨k, hk⟩ : ∃ k, c q k ≠ 0 := by
      obtain ⟨q', hq'⟩ := Fintype.exists_ne_of_one_lt_card (by rw [Fintype.card_fin]; omega) q
      by_contra hcon
      push Not at hcon
      exact hc q q' hq'.symm (by rw [hcon 0, hcon 1]; ring)
    exact mul_right_cancel₀ hk ((hc₁ q k).symm.trans (hc₂ q k))

/-! ### Separation of variables (algebraic core of Proposition 1) -/

/-- If `u x · v' y = v y · u' x` for all `x, y` and `u x₀ ≠ 0`, `v y₀ ≠ 0`, then
`u' = a u` and `v' = a v` with one constant `a`. In Proposition 1: `u = φ_p'`, `v = φ_r'`,
`u' = φ̃_p'`, `v' = φ̃_r'`. -/
theorem separation {X Y : Type*} (u u' : X → ℝ) (v v' : Y → ℝ)
    (h : ∀ x y, u x * v' y = v y * u' x) (x₀ : X) (y₀ : Y) (hx₀ : u x₀ ≠ 0) (hy₀ : v y₀ ≠ 0) :
    ∃ a : ℝ, (∀ x, u' x = a * u x) ∧ ∀ y, v' y = a * v y := by
  refine ⟨v' y₀ / v y₀, fun x => ?_, fun y => ?_⟩
  · rw [div_mul_eq_mul_div, eq_div_iff hy₀]
    linear_combination -(h x y₀)
  · have key : v' y * v y₀ = v' y₀ * v y :=
      mul_left_cancel₀ hx₀ (by linear_combination (v y₀) * h x₀ y - (v y) * h x₀ y₀)
    rw [div_mul_eq_mul_div, eq_div_iff hy₀]
    linear_combination key

/-! ### Role of `2 ≤ m` -/

/-- Without `2 ≤ m` the statement fails: for `m = 1` the pairwise condition is vacuous and
`c = 0`, `A' = 0` satisfy every hypothesis of `lemmaJ` while `A'` is singular. -/
theorem lemmaJ_false_for_m_eq_one :
    ∃ A B A' B' : Matrix (Fin 1) (Fin 1) ℝ, ∃ c c' : Fin 1 → Fin 2 → ℝ,
      IsUnit A.det ∧ IsUnit B.det ∧
      (∀ q q', q ≠ q' → c q 0 * c q' 1 - c q 1 * c q' 0 ≠ 0) ∧
      (∀ i j k, ∑ q, A i q * B j q * c q k = ∑ q, A' i q * B' j q * c' q k) ∧
      ¬ IsUnit A'.det :=
  ⟨1, 1, 0, 1, 0, 0, by simp, by simp, fun q q' h => absurd (Subsingleton.elim q q') h,
    fun i j k => by simp, by simp⟩

end KanIdentifiability

#print axioms KanIdentifiability.monomial_of_pencil
#print axioms KanIdentifiability.lemmaJ
#print axioms KanIdentifiability.lemmaJ_perm_unique
#print axioms KanIdentifiability.lemmaJ_unique
#print axioms KanIdentifiability.separation
#print axioms KanIdentifiability.lemmaJ_false_for_m_eq_one
