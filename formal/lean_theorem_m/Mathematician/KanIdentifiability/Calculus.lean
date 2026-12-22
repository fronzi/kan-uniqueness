import Mathlib

/-!
# Stage B of Theorem 2: mixed partial derivatives of a 2-layer KAN

Partial derivatives are one-variable derivatives along coordinate lines,
`pd p G x = deriv (fun t => G (Function.update x p t)) (x p)`.
Only one-variable analyticity of the `φ q p` on `I p` and of the `Φ q` on `J q` is used.

Results:
* `pd_congr` — equality of two functions on the open box `Ω = ∏ I p` passes to `pd p`.
* `pd_sum` — chain rule for `x ↦ ∑ q, ψ q (z q x) * h q x` with `h q` independent of `x p`.
* `kan_second` / `kan_third` — if two KANs agree on `Ω`, their second and third mixed partials
  along distinct coordinates agree on `Ω` (the identities of Steps 1, 2, 4 of the proof of Theorem 2).
-/

open Filter Topology Set

namespace KanIdentifiability

variable {m n : ℕ}

/-- `z_q(x) = ∑_p φ_{q,p}(x_p)`. -/
def innerSum (φ : Fin m → Fin n → ℝ → ℝ) (q : Fin m) (x : Fin n → ℝ) : ℝ :=
  ∑ p, φ q p (x p)

/-- `F(x) = ∑_q Φ_q(z_q(x))`. -/
def kanMap (φ : Fin m → Fin n → ℝ → ℝ) (Φ : Fin m → ℝ → ℝ) (x : Fin n → ℝ) : ℝ :=
  ∑ q, Φ q (innerSum φ q x)

/-- Partial derivative along coordinate `p`, as a one-variable derivative along the line. -/
noncomputable def pd (p : Fin n) (G : (Fin n → ℝ) → ℝ) (x : Fin n → ℝ) : ℝ :=
  deriv (fun t => G (Function.update x p t)) (x p)

lemma update_mem_univ_pi {I : Fin n → Set ℝ} {x : Fin n → ℝ} (hx : x ∈ univ.pi I) {p : Fin n}
    {t : ℝ} (ht : t ∈ I p) : Function.update x p t ∈ univ.pi I := by
  intro p' _
  by_cases h : p' = p
  · subst h
    simpa using ht
  · rw [Function.update_of_ne h]
    exact hx p' (mem_univ _)

lemma pd_congr {I : Fin n → Set ℝ} (hI : ∀ p, IsOpen (I p)) {G G' : (Fin n → ℝ) → ℝ}
    (h : EqOn G G' (univ.pi I)) (p : Fin n) : EqOn (pd p G) (pd p G') (univ.pi I) := by
  intro x hx
  apply Filter.EventuallyEq.deriv_eq
  filter_upwards [(hI p).mem_nhds (hx p (mem_univ _))] with t ht
  exact h (update_mem_univ_pi hx ht)

lemma hasDerivAt_innerSum_update (φ : Fin m → Fin n → ℝ → ℝ) (q : Fin m) (x : Fin n → ℝ)
    (p : Fin n) (hφ : DifferentiableAt ℝ (φ q p) (x p)) :
    HasDerivAt (fun t => innerSum φ q (Function.update x p t)) (deriv (φ q p) (x p)) (x p) := by
  have H : ∀ p' ∈ (Finset.univ : Finset (Fin n)),
      HasDerivAt (fun t => φ q p' (Function.update x p t p'))
        (if p' = p then deriv (φ q p) (x p) else 0) (x p) := by
    intro p' _
    by_cases h : p' = p
    · subst h
      rw [if_pos rfl]
      simp only [Function.update_self]
      exact hφ.hasDerivAt
    · simp only [Function.update_of_ne h, if_neg h]
      exact hasDerivAt_const _ _
  have h2 := HasDerivAt.fun_sum H
  simp only [Finset.sum_ite_eq', Finset.sum_ite_eq, Finset.mem_univ, if_true] at h2
  exact h2

/-- Chain rule for one coordinate: `∂_p ∑_q ψ_q(z_q) h_q = ∑_q ψ_q'(z_q) φ_{q,p}' h_q` when the
`h_q` do not depend on `x_p`. -/
lemma pd_sum (φ : Fin m → Fin n → ℝ → ℝ) (ψ : Fin m → ℝ → ℝ) (h : Fin m → (Fin n → ℝ) → ℝ)
    (x : Fin n → ℝ) (p : Fin n)
    (hψ : ∀ q, DifferentiableAt ℝ (ψ q) (innerSum φ q x))
    (hφ : ∀ q, DifferentiableAt ℝ (φ q p) (x p))
    (hh : ∀ q t, h q (Function.update x p t) = h q x) :
    pd p (fun y => ∑ q, ψ q (innerSum φ q y) * h q y) x =
      ∑ q, deriv (ψ q) (innerSum φ q x) * (deriv (φ q p) (x p) * h q x) := by
  unfold pd
  simp only [hh]
  have H : ∀ q ∈ (Finset.univ : Finset (Fin m)),
      HasDerivAt (fun t => ψ q (innerSum φ q (Function.update x p t)) * h q x)
        (deriv (ψ q) (innerSum φ q x) * deriv (φ q p) (x p) * h q x) (x p) := by
    intro q _
    have hc : HasDerivAt (ψ q) (deriv (ψ q) (innerSum φ q x))
        (innerSum φ q (Function.update x p (x p))) := by
      rw [Function.update_eq_self]
      exact (hψ q).hasDerivAt
    exact (hc.comp (x p) (hasDerivAt_innerSum_update φ q x p (hφ q))).mul_const _
  exact (HasDerivAt.fun_sum H).deriv.trans (Finset.sum_congr rfl fun q _ => by ring)

/-! ### Mixed partials of a KAN -/

section Network

variable {I : Fin n → Set ℝ} (hI : ∀ p, IsOpen (I p))
  {φ : Fin m → Fin n → ℝ → ℝ} {Φ : Fin m → ℝ → ℝ} {J : Fin m → Set ℝ}
  (hJ : ∀ q, IsOpen (J q))
  (hφ : ∀ q p, AnalyticOnNhd ℝ (φ q p) (I p)) (hΦ : ∀ q, AnalyticOnNhd ℝ (Φ q) (J q))
  (hz : ∀ q, ∀ x ∈ univ.pi I, innerSum φ q x ∈ J q)
include hI hJ hφ hΦ hz

lemma diff_phi {x : Fin n → ℝ} (hx : x ∈ univ.pi I) (q : Fin m) (p : Fin n) :
    DifferentiableAt ℝ (φ q p) (x p) :=
  (hφ q p (x p) (hx p (mem_univ _))).differentiableAt

lemma diff_Phi_iter (k : ℕ) {x : Fin n → ℝ} (hx : x ∈ univ.pi I) (q : Fin m) :
    DifferentiableAt ℝ (deriv^[k] (Φ q)) (innerSum φ q x) := by
  have : AnalyticOnNhd ℝ (deriv^[k] (Φ q)) (J q) := by
    induction k with
    | zero => exact hΦ q
    | succ k ih =>
      rw [Function.iterate_succ_apply']
      exact ih.deriv
  exact (this _ (hz q x hx)).differentiableAt

lemma kan_pd1 (a : Fin n) :
    EqOn (pd a (kanMap φ Φ))
      (fun x => ∑ q, deriv (Φ q) (innerSum φ q x) * (deriv (φ q a) (x a) * 1)) (univ.pi I) := by
  intro x hx
  have e : kanMap φ Φ = fun y => ∑ q, Φ q (innerSum φ q y) * (fun _ _ => (1 : ℝ)) q y := by
    funext y
    simp [kanMap]
  rw [e]
  exact pd_sum φ Φ _ x a (fun q => diff_Phi_iter hI hJ hφ hΦ hz 0 hx q)
    (fun q => diff_phi hI hJ hφ hΦ hz hx q a) (fun _ _ => rfl)

lemma kan_pd2 {a b : Fin n} (hab : a ≠ b) :
    EqOn (pd b (pd a (kanMap φ Φ)))
      (fun x => ∑ q, deriv (deriv (Φ q)) (innerSum φ q x) *
        (deriv (φ q b) (x b) * (deriv (φ q a) (x a) * 1))) (univ.pi I) := by
  intro x hx
  rw [pd_congr hI (kan_pd1 hI hJ hφ hΦ hz a) b hx]
  exact pd_sum φ (fun q => deriv (Φ q)) (fun q y => deriv (φ q a) (y a) * 1) x b
    (fun q => diff_Phi_iter hI hJ hφ hΦ hz 1 hx q)
    (fun q => diff_phi hI hJ hφ hΦ hz hx q b)
    (fun q t => by simp only [Function.update_of_ne hab])

lemma kan_pd3 {a b c : Fin n} (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c) :
    EqOn (pd c (pd b (pd a (kanMap φ Φ))))
      (fun x => ∑ q, deriv (deriv (deriv (Φ q))) (innerSum φ q x) *
        (deriv (φ q c) (x c) * (deriv (φ q b) (x b) * (deriv (φ q a) (x a) * 1))))
      (univ.pi I) := by
  intro x hx
  rw [pd_congr hI (kan_pd2 hI hJ hφ hΦ hz hab) c hx]
  exact pd_sum φ (fun q => deriv (deriv (Φ q)))
    (fun q y => deriv (φ q b) (y b) * (deriv (φ q a) (y a) * 1)) x c
    (fun q => diff_Phi_iter hI hJ hφ hΦ hz 2 hx q)
    (fun q => diff_phi hI hJ hφ hΦ hz hx q c)
    (fun q t => by simp only [Function.update_of_ne hac, Function.update_of_ne hbc])

end Network

lemma iteratedDeriv_three (f : ℝ → ℝ) : iteratedDeriv 3 f = deriv (deriv (deriv f)) := by
  rw [iteratedDeriv_eq_iterate]
  rfl

/-- **Stage B, second order.** Two KANs with the same map on the open box `Ω` have the same
second mixed partials `∂_a ∂_b`, `a ≠ b`, at every point of `Ω`. -/
theorem kan_second {I : Fin n → Set ℝ} (hI : ∀ p, IsOpen (I p))
    {φ φ' : Fin m → Fin n → ℝ → ℝ} {Φ Φ' : Fin m → ℝ → ℝ} {J J' : Fin m → Set ℝ}
    (hJ : ∀ q, IsOpen (J q)) (hJ' : ∀ q, IsOpen (J' q))
    (hφ : ∀ q p, AnalyticOnNhd ℝ (φ q p) (I p)) (hΦ : ∀ q, AnalyticOnNhd ℝ (Φ q) (J q))
    (hφ' : ∀ q p, AnalyticOnNhd ℝ (φ' q p) (I p)) (hΦ' : ∀ q, AnalyticOnNhd ℝ (Φ' q) (J' q))
    (hz : ∀ q, ∀ x ∈ univ.pi I, innerSum φ q x ∈ J q)
    (hz' : ∀ q, ∀ x ∈ univ.pi I, innerSum φ' q x ∈ J' q)
    (hF : EqOn (kanMap φ Φ) (kanMap φ' Φ') (univ.pi I))
    {a b : Fin n} (hab : a ≠ b) {x : Fin n → ℝ} (hx : x ∈ univ.pi I) :
    ∑ q, deriv (deriv (Φ q)) (innerSum φ q x) * deriv (φ q a) (x a) * deriv (φ q b) (x b) =
      ∑ q, deriv (deriv (Φ' q)) (innerSum φ' q x) * deriv (φ' q a) (x a) *
        deriv (φ' q b) (x b) := by
  have e := pd_congr hI (pd_congr hI hF a) b hx
  rw [kan_pd2 hI hJ hφ hΦ hz hab hx, kan_pd2 hI hJ' hφ' hΦ' hz' hab hx] at e
  refine (Finset.sum_congr rfl fun q _ => ?_).trans (e.trans (Finset.sum_congr rfl fun q _ => ?_))
    <;> ring

/-- **Stage B, third order.** Same for `∂_a ∂_b ∂_c` with `a, b, c` pairwise distinct. -/
theorem kan_third {I : Fin n → Set ℝ} (hI : ∀ p, IsOpen (I p))
    {φ φ' : Fin m → Fin n → ℝ → ℝ} {Φ Φ' : Fin m → ℝ → ℝ} {J J' : Fin m → Set ℝ}
    (hJ : ∀ q, IsOpen (J q)) (hJ' : ∀ q, IsOpen (J' q))
    (hφ : ∀ q p, AnalyticOnNhd ℝ (φ q p) (I p)) (hΦ : ∀ q, AnalyticOnNhd ℝ (Φ q) (J q))
    (hφ' : ∀ q p, AnalyticOnNhd ℝ (φ' q p) (I p)) (hΦ' : ∀ q, AnalyticOnNhd ℝ (Φ' q) (J' q))
    (hz : ∀ q, ∀ x ∈ univ.pi I, innerSum φ q x ∈ J q)
    (hz' : ∀ q, ∀ x ∈ univ.pi I, innerSum φ' q x ∈ J' q)
    (hF : EqOn (kanMap φ Φ) (kanMap φ' Φ') (univ.pi I))
    {a b c : Fin n} (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c) {x : Fin n → ℝ}
    (hx : x ∈ univ.pi I) :
    ∑ q, iteratedDeriv 3 (Φ q) (innerSum φ q x) * deriv (φ q a) (x a) * deriv (φ q b) (x b) *
        deriv (φ q c) (x c) =
      ∑ q, iteratedDeriv 3 (Φ' q) (innerSum φ' q x) * deriv (φ' q a) (x a) *
        deriv (φ' q b) (x b) * deriv (φ' q c) (x c) := by
  have e := pd_congr hI (pd_congr hI (pd_congr hI hF a) b) c hx
  rw [kan_pd3 hI hJ hφ hΦ hz hab hac hbc hx, kan_pd3 hI hJ' hφ' hΦ' hz' hab hac hbc hx] at e
  simp only [iteratedDeriv_three]
  refine (Finset.sum_congr rfl fun q _ => ?_).trans (e.trans (Finset.sum_congr rfl fun q _ => ?_))
    <;> ring

end KanIdentifiability

#print axioms KanIdentifiability.pd_congr
#print axioms KanIdentifiability.pd_sum
#print axioms KanIdentifiability.kan_second
#print axioms KanIdentifiability.kan_third
