import Mathematician.KanIdentifiability.StageA
import Mathematician.KanIdentifiability.Calculus

/-!
# Theorem 2 (identifiability of 2-layer analytic KANs modulo the gauge group)

Stage C: Step 0 (a generic box from analyticity), Step 5 (identity theorem on `I p`, integration),
Step 6 (outer functions), assembly into `kan_unique_mod_gauge`, and the width corollary
`kan_width_minimal`.
-/

open Filter Topology Set Matrix

namespace KanIdentifiability

variable {m n : ℕ}

/-! ### Analytic helpers -/

section Analytic

/-- Isolated zeros along a curve with nonzero speed. -/
lemma eqOn_zero_of_curve {ψ : ℝ → ℝ} {K : Set ℝ} (hψ : AnalyticOnNhd ℝ ψ K)
    (hK : IsPreconnected K) {g : ℝ → ℝ} {t0 g' : ℝ} (hg : HasDerivAt g g' t0) (hg' : g' ≠ 0)
    (hgK : g t0 ∈ K) (hzero : ∀ᶠ t in 𝓝 t0, ψ (g t) = 0) : EqOn ψ 0 K := by
  apply hψ.eqOn_zero_of_preconnected_of_frequently_eq_zero hK hgK
  apply (hg.tendsto_nhdsNE hg').frequently
  exact (hzero.filter_mono nhdsWithin_le_nhds).frequently

lemma analyticAt_apply_comp {ψ : ℝ → ℝ} {x : Fin n → ℝ} (p : Fin n)
    (h : AnalyticAt ℝ ψ (x p)) : AnalyticAt ℝ (fun y : Fin n → ℝ => ψ (y p)) x :=
  AnalyticAt.comp (g := ψ) (f := (ContinuousLinearMap.proj p : (Fin n → ℝ) →L[ℝ] ℝ)) (x := x) h
    (ContinuousLinearMap.analyticAt _ x)

lemma analyticAt_innerSum {I : Fin n → Set ℝ} {φ : Fin m → Fin n → ℝ → ℝ}
    (hφ : ∀ q p, AnalyticOnNhd ℝ (φ q p) (I p)) {x : Fin n → ℝ} (hx : x ∈ univ.pi I)
    (q : Fin m) : AnalyticAt ℝ (innerSum φ q) x := by
  unfold innerSum
  exact Finset.analyticAt_fun_sum _ fun p _ =>
    analyticAt_apply_comp p (hφ q p (x p) (hx p (mem_univ _)))

lemma analyticAt_det {g : Fin m → Fin m → (Fin n → ℝ) → ℝ} {x : Fin n → ℝ}
    (hg : ∀ q i, AnalyticAt ℝ (g q i) x) :
    AnalyticAt ℝ (fun y => (Matrix.of fun q i => g q i y).det) x := by
  simp only [Matrix.det_apply, Matrix.of_apply, Units.smul_def, zsmul_eq_mul]
  exact Finset.analyticAt_fun_sum _ fun σ _ =>
    analyticAt_const.fun_mul (Finset.analyticAt_fun_prod _ fun i _ => hg _ _)

lemma analyticOnNhd_iterate_deriv {ψ : ℝ → ℝ} {K : Set ℝ} (h : AnalyticOnNhd ℝ ψ K) (k : ℕ) :
    AnalyticOnNhd ℝ (deriv^[k] ψ) K := by
  induction k with
  | zero => exact h
  | succ k ih =>
    rw [Function.iterate_succ_apply']
    exact ih.deriv

/-- Finitely many analytic functions, none identically zero on the open preconnected set `U`,
have a common nonvanishing point in every nonempty open subset `O ⊆ U`; the set of such points
is open. -/
lemma common_nonvanishing {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {U : Set E}
    (hUc : IsPreconnected U) {ι : Type*} (s : Finset ι) (f : ι → E → ℝ)
    (hf : ∀ i ∈ s, AnalyticOnNhd ℝ (f i) U) (hnz : ∀ i ∈ s, ∃ x ∈ U, f i x ≠ 0)
    {O : Set E} (hO : IsOpen O) (hOU : O ⊆ U) (hOne : O.Nonempty) :
    IsOpen {x | x ∈ O ∧ ∀ i ∈ s, f i x ≠ 0} ∧ {x | x ∈ O ∧ ∀ i ∈ s, f i x ≠ 0}.Nonempty := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using ⟨hO, hOne⟩
  | insert j s hj ih =>
    obtain ⟨ih1, ih2⟩ := ih (fun i hi => hf i (Finset.mem_insert_of_mem hi))
      (fun i hi => hnz i (Finset.mem_insert_of_mem hi))
    set S := {x | x ∈ O ∧ ∀ i ∈ s, f i x ≠ 0} with hS
    have hSU : S ⊆ U := fun x hx => hOU hx.1
    have heq : {x | x ∈ O ∧ ∀ i ∈ insert j s, f i x ≠ 0} = S ∩ f j ⁻¹' {0}ᶜ := by
      ext x
      simp only [Finset.mem_insert, forall_eq_or_imp, mem_setOf_eq, mem_inter_iff,
        mem_preimage, mem_compl_iff, mem_singleton_iff, hS]
      tauto
    rw [heq]
    refine ⟨((hf j (Finset.mem_insert_self j s)).continuousOn.mono hSU).isOpen_inter_preimage
      ih1 isOpen_compl_singleton, ?_⟩
    by_contra hcon
    rw [not_nonempty_iff_eq_empty] at hcon
    obtain ⟨x1, hx1⟩ := ih2
    have hzero : f j =ᶠ[𝓝 x1] 0 := by
      filter_upwards [ih1.mem_nhds hx1] with y hy
      by_contra hne
      have : y ∈ S ∩ f j ⁻¹' {0}ᶜ := ⟨hy, hne⟩
      rw [hcon] at this
      exact this
    have := (hf j (Finset.mem_insert_self j s)).eqOn_zero_of_preconnected_of_eventuallyEq_zero
      hUc (hSU hx1) hzero
    obtain ⟨x2, hx2U, hx2⟩ := hnz j (Finset.mem_insert_self j s)
    exact hx2 (this hx2U)

end Analytic

lemma row_ne_zero_of_det {M : Matrix (Fin m) (Fin m) ℝ} (h : M.det ≠ 0) (q : Fin m) :
    ∃ i, M q i ≠ 0 := by
  by_contra hcon
  push Not at hcon
  exact h (det_eq_zero_of_row_eq_zero q hcon)

lemma pd_zero (p : Fin n) (x : Fin n → ℝ) : pd p (fun _ => (0 : ℝ)) x = 0 := by
  simp [pd]

/-- A function analytic on `J q` that vanishes along `z_q(Ω)` vanishes on `J q`, provided some
`φ_{q,a}'` is nonzero somewhere on `Ω`. -/
lemma eqOn_zero_of_comp_innerSum {I : Fin n → Set ℝ} (hI : ∀ p, IsOpen (I p))
    {φ : Fin m → Fin n → ℝ → ℝ} (hφ : ∀ q p, AnalyticOnNhd ℝ (φ q p) (I p))
    {K : Set ℝ} (hK : IsPreconnected K) (q : Fin m)
    (hzK : ∀ x ∈ univ.pi I, innerSum φ q x ∈ K)
    {x1 : Fin n → ℝ} (hx1 : x1 ∈ univ.pi I) {a : Fin n} (ha : deriv (φ q a) (x1 a) ≠ 0)
    {ψ : ℝ → ℝ} (hψ : AnalyticOnNhd ℝ ψ K)
    (hzero : ∀ᶠ t in 𝓝 (x1 a), ψ (innerSum φ q (Function.update x1 a t)) = 0) :
    EqOn ψ 0 K := by
  refine eqOn_zero_of_curve hψ hK
    (hasDerivAt_innerSum_update φ q x1 a (hφ q a (x1 a) (hx1 a (mem_univ _))).differentiableAt)
    ha ?_ hzero
  rw [Function.update_eq_self]
  exact hzK x1 hx1

/-! ### Main theorem -/

/-- **Theorem 2**, with `m̃ = m`. `Ω = ∏ I p`; `z q x = ∑ p, φ q p (x p)`;
(H1) is encoded by `eA, eB, c₁, c₂` and the three "not identically zero" conditions;
(H2) by `hH2`. -/
theorem kan_unique_mod_gauge (hm : 2 ≤ m)
    (I : Fin n → Set ℝ) (hI : ∀ p, IsOpen (I p) ∧ (I p).OrdConnected ∧ (I p).Nonempty)
    (φ : Fin m → Fin n → ℝ → ℝ) (Φ : Fin m → ℝ → ℝ) (J : Fin m → Set ℝ)
    (hJ : ∀ q, IsOpen (J q) ∧ (J q).OrdConnected)
    (hφ : ∀ q p, AnalyticOnNhd ℝ (φ q p) (I p)) (hΦ : ∀ q, AnalyticOnNhd ℝ (Φ q) (J q))
    (hz : ∀ q, ∀ x ∈ Set.univ.pi I, ∑ p, φ q p (x p) ∈ J q)
    (φ' : Fin m → Fin n → ℝ → ℝ) (Φ' : Fin m → ℝ → ℝ) (J' : Fin m → Set ℝ)
    (hJ' : ∀ q, IsOpen (J' q) ∧ (J' q).OrdConnected)
    (hφ' : ∀ q p, AnalyticOnNhd ℝ (φ' q p) (I p)) (hΦ' : ∀ q, AnalyticOnNhd ℝ (Φ' q) (J' q))
    (hz' : ∀ q, ∀ x ∈ Set.univ.pi I, ∑ p, φ' q p (x p) ∈ J' q)
    (eA eB : Fin m → Fin n) (_heA : Function.Injective eA) (_heB : Function.Injective eB)
    (c₁ c₂ : Fin n) (_hc : c₁ ≠ c₂)
    (hAB : ∀ i j, eA i ≠ eB j) (hAC : ∀ i, eA i ≠ c₁ ∧ eA i ≠ c₂)
    (hBC : ∀ j, eB j ≠ c₁ ∧ eB j ≠ c₂)
    (hdetA : ∃ x ∈ Set.univ.pi I,
      (Matrix.of fun q i => deriv (φ q (eA i)) (x (eA i))).det ≠ 0)
    (hdetB : ∃ x ∈ Set.univ.pi I,
      (Matrix.of fun q j => deriv (φ q (eB j)) (x (eB j))).det ≠ 0)
    (hminor : ∀ q q', q ≠ q' → ∃ x ∈ Set.univ.pi I,
      deriv (φ q c₁) (x c₁) * deriv (φ q' c₂) (x c₂) -
        deriv (φ q c₂) (x c₂) * deriv (φ q' c₁) (x c₁) ≠ 0)
    (hH2 : ∀ q, ∃ s ∈ J q, iteratedDeriv 3 (Φ q) s ≠ 0)
    (hF : ∀ x ∈ Set.univ.pi I,
      ∑ q, Φ q (∑ p, φ q p (x p)) = ∑ q, Φ' q (∑ p, φ' q p (x p))) :
    ∃ π : Equiv.Perm (Fin m), ∃ lam : Fin m → ℝ, ∃ β : Fin m → Fin n → ℝ, ∃ d : Fin m → ℝ,
      (∀ q, lam q ≠ 0) ∧ (∑ q, d q = 0) ∧
      (∀ q p, ∀ t ∈ I p, φ' (π q) p t = lam q * φ q p t + β q p) ∧
      (∀ q, ∀ x ∈ Set.univ.pi I,
        Φ' (π q) (lam q * ∑ p, φ q p (x p) + ∑ p, β q p) = Φ q (∑ p, φ q p (x p)) + d q) := by
  classical
  set Ω := Set.univ.pi I with hΩ
  have hIo : ∀ p, IsOpen (I p) := fun p => (hI p).1
  have hΩo : IsOpen Ω := isOpen_set_pi finite_univ fun p _ => hIo p
  have hΩc : IsPreconnected Ω := isPreconnected_univ_pi fun p => (hI p).2.1.isPreconnected
  have hJo : ∀ q, IsOpen (J q) := fun q => (hJ q).1
  have hJ'o : ∀ q, IsOpen (J' q) := fun q => (hJ' q).1
  have hJc : ∀ q, IsPreconnected (J q) := fun q => (hJ q).2.isPreconnected
  have hzΩ : ∀ q, ∀ x ∈ Ω, innerSum φ q x ∈ J q := hz
  have hzΩ' : ∀ q, ∀ x ∈ Ω, innerSum φ' q x ∈ J' q := hz'
  have hFΩ : EqOn (kanMap φ Φ) (kanMap φ' Φ') Ω := fun x hx => hF x hx
  obtain ⟨x1, hx1, hdet1⟩ := hdetA
  have hrow1 := row_ne_zero_of_det hdet1
  -- the derivative functions are analytic on `I p`
  have hu : ∀ q p, AnalyticOnNhd ℝ (deriv (φ q p)) (I p) := fun q p => (hφ q p).deriv
  have hu' : ∀ q p, AnalyticOnNhd ℝ (deriv (φ' q p)) (I p) := fun q p => (hφ' q p).deriv
  have huA : ∀ q p, ∀ x ∈ Ω, AnalyticAt ℝ (fun y : Fin n → ℝ => deriv (φ q p) (y p)) x :=
    fun q p x hx => analyticAt_apply_comp p (hu q p (x p) (hx p (mem_univ _)))
  /- Step 0: a generic box. -/
  -- outer derivatives along `z_q` are not identically zero
  have hvanish : ∀ q, ∀ ψ : ℝ → ℝ, AnalyticOnNhd ℝ ψ (J q) →
      (∀ x ∈ Ω, ψ (innerSum φ q x) = 0) → EqOn ψ 0 (J q) := by
    intro q ψ hψ h0
    obtain ⟨i, hi⟩ := hrow1 q
    simp only [Matrix.of_apply] at hi
    refine eqOn_zero_of_comp_innerSum hIo hφ (hJc q) q (hzΩ q) hx1 (a := eA i) hi hψ ?_
    filter_upwards [(hIo (eA i)).mem_nhds (hx1 (eA i) (mem_univ _))] with t ht
    exact h0 _ (update_mem_univ_pi hx1 ht)
  have hΦ3 : ∀ q, AnalyticOnNhd ℝ (iteratedDeriv 3 (Φ q)) (J q) := fun q => by
    rw [iteratedDeriv_eq_iterate]
    exact analyticOnNhd_iterate_deriv (hΦ q) 3
  have hΦ2 : ∀ q, AnalyticOnNhd ℝ (deriv (deriv (Φ q))) (J q) := fun q =>
    analyticOnNhd_iterate_deriv (hΦ q) 2
  have hg3nz : ∀ q, ∃ x ∈ Ω, iteratedDeriv 3 (Φ q) (innerSum φ q x) ≠ 0 := by
    intro q
    by_contra hcon
    push Not at hcon
    obtain ⟨s, hs, hs3⟩ := hH2 q
    exact hs3 (hvanish q _ (hΦ3 q) hcon hs)
  have hg2nz : ∀ q, ∃ x ∈ Ω, deriv (deriv (Φ q)) (innerSum φ q x) ≠ 0 := by
    intro q
    by_contra hcon
    push Not at hcon
    obtain ⟨s, hs, hs3⟩ := hH2 q
    have h0 := hvanish q _ (hΦ2 q) hcon
    apply hs3
    rw [iteratedDeriv_three]
    have : deriv (deriv (Φ q)) =ᶠ[𝓝 s] fun _ => 0 := by
      filter_upwards [(hJo q).mem_nhds hs] with r hr
      exact h0 hr
    rw [this.deriv_eq, deriv_const]
  -- multivariate analyticity of the Step-0 functions
  have anaZ : ∀ q, ∀ ψ : ℝ → ℝ, AnalyticOnNhd ℝ ψ (J q) →
      AnalyticOnNhd ℝ (fun x => ψ (innerSum φ q x)) Ω := fun q ψ hψ x hx =>
    (hψ _ (hzΩ q x hx)).comp (analyticAt_innerSum hφ hx q)
  -- successive refinement of open sets
  obtain ⟨O1o, O1ne⟩ := common_nonvanishing hΩc (Finset.univ : Finset Bool)
    (fun b x => if b then (Matrix.of fun q i => deriv (φ q (eA i)) (x (eA i))).det
      else (Matrix.of fun q j => deriv (φ q (eB j)) (x (eB j))).det)
    (by
      intro b _ x hx
      cases b
      · exact analyticAt_det fun q j => huA q (eB j) x hx
      · exact analyticAt_det fun q i => huA q (eA i) x hx)
    (by
      intro b _
      cases b
      · simpa using hdetB
      · exact ⟨x1, hx1, by simpa using hdet1⟩)
    hΩo subset_rfl ⟨x1, hx1⟩
  obtain ⟨O2o, O2ne⟩ := common_nonvanishing hΩc
    (Finset.univ.filter fun qq : Fin m × Fin m => qq.1 ≠ qq.2)
    (fun qq x => deriv (φ qq.1 c₁) (x c₁) * deriv (φ qq.2 c₂) (x c₂) -
        deriv (φ qq.1 c₂) (x c₂) * deriv (φ qq.2 c₁) (x c₁))
    (fun qq _ x hx => ((huA _ _ x hx).fun_mul (huA _ _ x hx)).fun_sub
      ((huA _ _ x hx).fun_mul (huA _ _ x hx)))
    (by
      intro qq hqq
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hqq
      exact hminor qq.1 qq.2 hqq)
    O1o (fun x hx => hx.1) O1ne
  obtain ⟨O3o, O3ne⟩ := common_nonvanishing hΩc (Finset.univ : Finset (Fin m))
    (fun q x => deriv (deriv (Φ q)) (innerSum φ q x))
    (fun q _ => anaZ q _ (hΦ2 q)) (fun q _ => hg2nz q) O2o (fun x hx => hx.1.1) O2ne
  obtain ⟨O4o, O4ne⟩ := common_nonvanishing hΩc (Finset.univ : Finset (Fin m))
    (fun q x => iteratedDeriv 3 (Φ q) (innerSum φ q x))
    (fun q _ => anaZ q _ (hΦ3 q)) (fun q _ => hg3nz q) O3o (fun x hx => hx.1.1.1) O3ne
  obtain ⟨x0, hx0⟩ := O4ne
  obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.mp O4o x0 hx0
  set V : Fin n → Set ℝ := fun p => Metric.ball (x0 p) ε with hVdef
  have hWball : Metric.ball x0 ε = Set.univ.pi V := ball_pi x0 hε
  set W := Set.univ.pi V with hWdef
  have hx0W : x0 ∈ W := by rw [← hWball]; exact Metric.mem_ball_self hε
  have hWO4 := hball
  rw [hWball] at hWO4
  have hWΩ : W ⊆ Ω := fun x hx => (hWO4 hx).1.1.1.1
  have hVI : ∀ p, V p ⊆ I p := by
    intro p t ht
    have := hWΩ (update_mem_univ_pi hx0W ht) p (mem_univ _)
    simpa using this
  have hx0Ω : x0 ∈ Ω := hWΩ hx0W
  -- the conditions on `W`
  have WdetA : ∀ x ∈ W, (Matrix.of fun q i => deriv (φ q (eA i)) (x (eA i))).det ≠ 0 :=
    fun x hx => by simpa using (hWO4 hx).1.1.1.2 true (Finset.mem_univ _)
  have WdetB : ∀ x ∈ W, (Matrix.of fun q j => deriv (φ q (eB j)) (x (eB j))).det ≠ 0 :=
    fun x hx => by simpa using (hWO4 hx).1.1.1.2 false (Finset.mem_univ _)
  have Wminor : ∀ x ∈ W, ∀ q q', q ≠ q' →
      deriv (φ q c₁) (x c₁) * deriv (φ q' c₂) (x c₂) -
        deriv (φ q c₂) (x c₂) * deriv (φ q' c₁) (x c₁) ≠ 0 := fun x hx q q' hqq' =>
    (hWO4 hx).1.1.2 (q, q') (by simpa using hqq')
  have Wg2 : ∀ x ∈ W, ∀ q, deriv (deriv (Φ q)) (innerSum φ q x) ≠ 0 :=
    fun x hx q => (hWO4 hx).1.2 q (Finset.mem_univ _)
  have Wg3 : ∀ x ∈ W, ∀ q, iteratedDeriv 3 (Φ q) (innerSum φ q x) ≠ 0 :=
    fun x hx q => (hWO4 hx).2 q (Finset.mem_univ _)
  /- Steps 1–4: Stage A. -/
  set c : Fin 2 → Fin n := ![c₁, c₂] with hcdef
  have hc0 : c 0 = c₁ := rfl
  have hc1 : c 1 = c₂ := rfl
  have hAc : ∀ i k, eA i ≠ c k := fun i k => by
    fin_cases k
    · exact (hAC i).1
    · exact (hAC i).2
  have hBc : ∀ j k, eB j ≠ c k := fun j k => by
    fin_cases k
    · exact (hBC j).1
    · exact (hBC j).2
  obtain ⟨π, lam, hlam, hscale⟩ := stageA hm eA eB c hAB V
    (fun p => (convex_ball (x0 p) ε).isPreconnected) x0 hx0W
    (fun q p t => deriv (φ q p) t) (fun q p t => deriv (φ' q p) t)
    (fun q p => (hu q p).continuousOn.mono (hVI p))
    (fun q p => (hu' q p).continuousOn.mono (hVI p))
    (fun q x => deriv (deriv (Φ q)) (innerSum φ q x))
    (fun q x => iteratedDeriv 3 (Φ q) (innerSum φ q x))
    (fun q x => deriv (deriv (Φ' q)) (innerSum φ' q x))
    (fun q x => iteratedDeriv 3 (Φ' q) (innerSum φ' q x))
    WdetA WdetB (fun x hx q q' h => Wminor x hx q q' h) Wg2 Wg3
    (fun x hx i j k => kan_third hIo hJo hJ'o hφ hΦ hφ' hΦ' hzΩ hzΩ' hFΩ (hAB i j) (hAc i k)
      (hBc j k) (hWΩ hx))
    (fun x hx i j => kan_second hIo hJo hJ'o hφ hΦ hφ' hΦ' hzΩ hzΩ' hFΩ (hAB i j) (hWΩ hx))
    (fun x hx i k => kan_second hIo hJo hJ'o hφ hΦ hφ' hΦ' hzΩ hzΩ' hFΩ (hAc i k) (hWΩ hx))
    (fun x hx j k => kan_second hIo hJo hJ'o hφ hΦ hφ' hΦ' hzΩ hzΩ' hFΩ (hBc j k) (hWΩ hx))
    (fun x hx p hp i => kan_second hIo hJo hJ'o hφ hΦ hφ' hΦ' hzΩ hzΩ' hFΩ
      (fun h => hp ⟨i, h.symm⟩) (hWΩ hx))
  have hscale' : ∀ q p, ∀ t ∈ V p, deriv (φ' (π q) p) t = lam q * deriv (φ q p) t := hscale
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
      rw [isUnit_iff_ne_zero, ← det_transpose]
      exact WdetA x hx
    intro q
    exact congrFun (eq_zero_of_mulVec hunit hlin) q
  have hconst : ∀ q, ∀ x ∈ Ω, Ψ q (innerSum φ q x) = Ψ q (innerSum φ q x0) := by
    intro q
    obtain ⟨i, hi⟩ := row_ne_zero_of_det (WdetA x0 hx0W) q
    simp only [Matrix.of_apply] at hi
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

/-- **Width minimality** (Theorem 2, case `m̃ < m`): under the hypotheses of
Theorem 2 on `Θ`, no analytic KAN with `m' < m` hidden nodes realises the same map on `Ω`. -/
theorem kan_width_minimal (hm : 2 ≤ m)
    (I : Fin n → Set ℝ) (hI : ∀ p, IsOpen (I p) ∧ (I p).OrdConnected ∧ (I p).Nonempty)
    (φ : Fin m → Fin n → ℝ → ℝ) (Φ : Fin m → ℝ → ℝ) (J : Fin m → Set ℝ)
    (hJ : ∀ q, IsOpen (J q) ∧ (J q).OrdConnected)
    (hφ : ∀ q p, AnalyticOnNhd ℝ (φ q p) (I p)) (hΦ : ∀ q, AnalyticOnNhd ℝ (Φ q) (J q))
    (hz : ∀ q, ∀ x ∈ Set.univ.pi I, ∑ p, φ q p (x p) ∈ J q)
    (eA eB : Fin m → Fin n) (heA : Function.Injective eA) (heB : Function.Injective eB)
    (c₁ c₂ : Fin n) (hc : c₁ ≠ c₂)
    (hAB : ∀ i j, eA i ≠ eB j) (hAC : ∀ i, eA i ≠ c₁ ∧ eA i ≠ c₂)
    (hBC : ∀ j, eB j ≠ c₁ ∧ eB j ≠ c₂)
    (hdetA : ∃ x ∈ Set.univ.pi I,
      (Matrix.of fun q i => deriv (φ q (eA i)) (x (eA i))).det ≠ 0)
    (hdetB : ∃ x ∈ Set.univ.pi I,
      (Matrix.of fun q j => deriv (φ q (eB j)) (x (eB j))).det ≠ 0)
    (hminor : ∀ q q', q ≠ q' → ∃ x ∈ Set.univ.pi I,
      deriv (φ q c₁) (x c₁) * deriv (φ q' c₂) (x c₂) -
        deriv (φ q c₂) (x c₂) * deriv (φ q' c₁) (x c₁) ≠ 0)
    (hH2 : ∀ q, ∃ s ∈ J q, iteratedDeriv 3 (Φ q) s ≠ 0)
    {m' : ℕ} (hm' : m' < m)
    (φ' : Fin m' → Fin n → ℝ → ℝ) (Φ' : Fin m' → ℝ → ℝ) (J' : Fin m' → Set ℝ)
    (hJ' : ∀ q, IsOpen (J' q) ∧ (J' q).OrdConnected)
    (hφ' : ∀ q p, AnalyticOnNhd ℝ (φ' q p) (I p)) (hΦ' : ∀ q, AnalyticOnNhd ℝ (Φ' q) (J' q))
    (hz' : ∀ q, ∀ x ∈ Set.univ.pi I, ∑ p, φ' q p (x p) ∈ J' q)
    (hF : ∀ x ∈ Set.univ.pi I,
      ∑ q, Φ q (∑ p, φ q p (x p)) = ∑ q, Φ' q (∑ p, φ' q p (x p))) :
    False := by
  classical
  -- pad the competitor with zero nodes
  set φ'' : Fin m → Fin n → ℝ → ℝ := fun q p =>
    if h : (q : ℕ) < m' then φ' ⟨q, h⟩ p else fun _ => 0 with hφ''
  set Φ'' : Fin m → ℝ → ℝ := fun q =>
    if h : (q : ℕ) < m' then Φ' ⟨q, h⟩ else fun _ => 0 with hΦ''
  set J'' : Fin m → Set ℝ := fun q =>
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
    have e1 : ∑ q : Fin m, Φ'' q (∑ p, φ'' q p (x p)) = ∑ q : Fin m, H q := by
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
  obtain ⟨π, lam, β, d, hlam, -, hinner, -⟩ := kan_unique_mod_gauge hm I hI φ Φ J hJ hφ hΦ hz
    φ'' Φ'' J'' hJ''p hφ''p hΦ''p hz''p eA eB heA heB c₁ c₂ hc hAB hAC hBC hdetA hdetB hminor
    hH2 hF''
  -- the node matched with a padded node has constant inner functions
  set q := π.symm ⟨m', hm'⟩ with hqdef
  have hπq : π q = ⟨m', hm'⟩ := by rw [hqdef, Equiv.apply_symm_apply]
  obtain ⟨x1, hx1, hdet1⟩ := hdetA
  obtain ⟨i, hi⟩ := row_ne_zero_of_det hdet1 q
  simp only [Matrix.of_apply] at hi
  set a := eA i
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

end KanIdentifiability

#print axioms KanIdentifiability.common_nonvanishing
#print axioms KanIdentifiability.eqOn_zero_of_curve
#print axioms KanIdentifiability.kan_unique_mod_gauge
#print axioms KanIdentifiability.kan_width_minimal
