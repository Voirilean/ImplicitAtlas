import ImplicitAtlas.Specs.Full.DM.CurveFamilyData
import Mathlib.Analysis.Analytic.Inverse
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.FDeriv
import Mathlib.Analysis.Calculus.FDeriv.Analytic
import Mathlib.Analysis.SpecialFunctions.Complex.Analytic

/-!
Holomorphic normal form `(x, y, s) ↦ (x y, s)` of a nodal family at a non-smooth point
(PRC02A1-NODE).  The real smooth node chart of `NodalGeometry` shows that the holomorphic
derivative has a two-dimensional kernel and that the fibre Hessian is nondegenerate; the
holomorphic coordinates then come from the analytic inverse function theorem, an analytic
Hadamard division and an explicit factorisation of a binary quadratic form.
-/

noncomputable section
open scoped Manifold ContDiff Topology NNReal
open Filter

namespace ImplicitAtlas.Full.DM.Impl.Deformation

/-! ### Analytic Hadamard division -/

section Hadamard

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
  [NormedAddCommGroup F] [NormedSpace ℂ F] [CompleteSpace F]

/-- The permutation moving the slot `i` to the last position. -/
private def slotPerm (m : ℕ) (i : Fin (m+1)) : Fin (m+1) ≃ Fin (m+1) :=
  (finSuccEquiv' i).trans finSuccEquivLast.symm

private lemma snoc_slotPerm (m : ℕ) (i : Fin (m+1)) (v : Fin m → E) (e : E) :
    (fun j => (Fin.snoc v e : Fin (m+1) → E) (slotPerm m i j)) = Fin.insertNth i e v := by
  funext j
  induction j using Fin.succAboveCases i with
  | x => simp [slotPerm, finSuccEquiv'_at]
  | p k => simp [slotPerm, finSuccEquiv'_succAbove]

/-- Division of an analytic function along a contraction `P`. -/
theorem exists_hadamard {g : E → F} (hg : AnalyticAt ℂ g 0) (P : E →L[ℂ] E)
    (hP : ‖P‖ ≤ 1) :
    ∃ G : E → E →L[ℂ] F, AnalyticAt ℂ G 0 ∧
      ∀ᶠ w in 𝓝 0, g w - g (P w) = G w (w - P w) := by
  obtain ⟨p, r, hr⟩ := hg
  obtain ⟨r0, h0, h1⟩ := ENNReal.lt_iff_exists_nnreal_btwn.1 hr.r_pos
  have h0' : (0:ℝ≥0) < r0 := by exact_mod_cast h0
  have h0r : (0:ℝ) < r0 := by exact_mod_cast h0'
  obtain ⟨C, hC0, hC⟩ := p.norm_mul_pow_le_of_lt_radius (h1.trans_le hr.r_le)
  let L : (m : ℕ) → Fin (m+1) → Fin (m+1) → (E →L[ℂ] E) := fun _ i j =>
    if j < i then P else ContinuousLinearMap.id ℂ E
  let t : (m : ℕ) → Fin (m+1) → ContinuousMultilinearMap ℂ (fun _ : Fin m => E) (E →L[ℂ] F) :=
    fun m i => (((p (m+1)).compContinuousLinearMap (L m i)).domDomCongr
      (slotPerm m i)).curryRight
  let q : FormalMultilinearSeries ℂ E (E →L[ℂ] F) := fun m => ∑ i : Fin (m+1), t m i
  have hL : ∀ (m : ℕ) (i j : Fin (m+1)), ‖L m i j‖ ≤ 1 := by
    intro m i j
    simp only [L]
    split
    · exact hP
    · exact ContinuousLinearMap.norm_id_le
  have hqn : ∀ m, ‖q m‖ ≤ (m+1) * ‖p (m+1)‖ := by
    intro m
    change ‖∑ i : Fin (m+1), t m i‖ ≤ _
    refine le_trans (norm_sum_le Finset.univ (t m)) ?_
    have hterm : ∀ i : Fin (m+1), ‖t m i‖ ≤ ‖p (m+1)‖ := by
      intro i
      simp only [t]
      rw [ContinuousMultilinearMap.curryRight_norm, ContinuousMultilinearMap.norm_domDomCongr]
      refine (ContinuousMultilinearMap.norm_compContinuousLinearMap_le _ _).trans ?_
      refine mul_le_of_le_one_right (norm_nonneg _) ?_
      exact Finset.prod_le_one (fun j _ => norm_nonneg _) (fun j _ => hL m i j)
    refine (Finset.sum_le_sum fun i _ => hterm i).trans ?_
    simp
  have hqr : ((r0/2 : ℝ≥0) : ENNReal) ≤ q.radius := by
    refine q.le_radius_of_bound (C / r0) fun m => ?_
    have hp1 : ‖p (m+1)‖ ≤ C / (r0:ℝ)^(m+1) := by
      rw [le_div_iff₀ (pow_pos h0r _)]
      exact hC (m+1)
    have h2 : ((m:ℝ)+1) ≤ 2^m := by
      have : m + 1 ≤ 2^m := Nat.lt_two_pow_self
      exact_mod_cast this
    have hcast : (((r0/2 : ℝ≥0)) : ℝ) = (r0:ℝ)/2 := by norm_num
    rw [hcast]
    calc ‖q m‖ * ((r0:ℝ)/2)^m
        ≤ (((m:ℝ)+1) * (C / (r0:ℝ)^(m+1))) * ((r0:ℝ)/2)^m := by
          refine mul_le_mul_of_nonneg_right ?_ (pow_nonneg (by positivity) _)
          exact (hqn m).trans (mul_le_mul_of_nonneg_left hp1 (by positivity))
      _ = (C / r0) * (((m:ℝ)+1) / 2^m) := by
          rw [div_pow, pow_succ]
          field_simp
          ring
      _ ≤ (C / r0) * 1 := by
          refine mul_le_mul_of_nonneg_left ?_ (div_nonneg hC0.le h0r.le)
          rw [div_le_one (by positivity)]
          exact h2
      _ = C / r0 := mul_one _
  have hqpos : 0 < q.radius :=
    lt_of_lt_of_le (by exact_mod_cast (div_pos h0' two_pos)) hqr
  have hq := q.hasFPowerSeriesOnBall hqpos
  refine ⟨q.sum, hq.hasFPowerSeriesAt.analyticAt, ?_⟩
  have hball : ∀ᶠ w in 𝓝 (0:E), w ∈ EMetric.ball (0:E) ((r0/2 : ℝ≥0) : ENNReal) := by
    refine EMetric.isOpen_ball.mem_nhds (EMetric.mem_ball_self ?_)
    exact_mod_cast (div_pos h0' two_pos)
  filter_upwards [hball] with w hw
  have hwr : w ∈ EMetric.ball (0:E) r := by
    refine EMetric.ball_subset_ball ?_ hw
    exact (ENNReal.coe_le_coe.2 (half_le_self zero_le')).trans h1.le
  have hPw : P w ∈ EMetric.ball (0:E) r := by
    rw [EMetric.mem_ball, edist_zero_right] at hwr ⊢
    refine lt_of_le_of_lt ?_ hwr
    rw [enorm_eq_nnnorm, enorm_eq_nnnorm, ENNReal.coe_le_coe, ← NNReal.coe_le_coe,
      coe_nnnorm, coe_nnnorm]
    exact (P.le_opNorm w).trans (mul_le_of_le_one_left (norm_nonneg _) hP)
  have s1 := hr.hasSum hwr
  have s2 := hr.hasSum hPw
  rw [zero_add] at s1 s2
  have s3 := s1.sub s2
  have s4 := (hasSum_nat_add_iff' 1).2 s3
  simp only [Finset.sum_range_one] at s4
  have h00 : (p 0 fun _ => w) - (p 0 fun _ => P w) = 0 := by
    have : (fun _ : Fin 0 => w) = (fun _ : Fin 0 => P w) := Subsingleton.elim _ _
    rw [this, sub_self]
  rw [h00, sub_zero] at s4
  have t1 := hq.hasSum (y := w) (EMetric.ball_subset_ball hqr hw)
  rw [zero_add] at t1
  have t2 := (ContinuousLinearMap.apply ℂ F (w - P w)).hasSum t1
  have key : ∀ m, (ContinuousLinearMap.apply ℂ F (w - P w)) (q m fun _ => w)
      = (p (m+1) fun _ => w) - (p (m+1) fun _ => P w) := by
    intro m
    set c : ℕ → F := fun k => p (m+1) (fun j => if (j:ℕ) < k then P w else w) with hc
    have hterm : ∀ i : Fin (m+1), (t m i (fun _ => w)) (w - P w) = c i - c (i+1) := by
      intro i
      simp only [t]
      rw [ContinuousMultilinearMap.curryRight_apply]
      change (p (m+1)) (fun j => L m i j
        ((Fin.snoc (fun _ : Fin m => w) (w - P w) : Fin (m+1) → E) (slotPerm m i j))) = _
      have harg : (fun j => L m i j
            ((Fin.snoc (fun _ : Fin m => w) (w - P w) : Fin (m+1) → E) (slotPerm m i j)))
          = Function.update (fun j : Fin (m+1) => if (j:ℕ) < (i:ℕ) then P w else w) i
              (w - P w) := by
        funext j
        have hs := congrFun (snoc_slotPerm m i (fun _ : Fin m => w) (w - P w)) j
        rw [hs]
        induction j using Fin.succAboveCases i with
        | x => simp [L]
        | p k =>
          rw [Fin.insertNth_apply_succAbove,
            Function.update_of_ne (Fin.succAbove_ne i k)]
          simp only [L, Fin.lt_def]
          split <;> simp
      rw [harg, ContinuousMultilinearMap.map_update_sub]
      simp only [hc]
      congr 1
      · congr 1
        funext j
        by_cases h : j = i
        · subst h; simp
        · rw [Function.update_of_ne h]
      · congr 1
        funext j
        by_cases h : j = i
        · subst h; simp
        · rw [Function.update_of_ne h]
          have h' : (j:ℕ) ≠ (i:ℕ) := fun hh => h (Fin.ext hh)
          have hiff : (j:ℕ) < (i:ℕ) + 1 ↔ (j:ℕ) < (i:ℕ) := by omega
          simp only [hiff]
    have hsum : (q m fun _ => w) (w - P w) = ∑ i : Fin (m+1), (c i - c (i+1)) := by
      simp only [q, ContinuousMultilinearMap.sum_apply, ContinuousLinearMap.sum_apply]
      exact Finset.sum_congr rfl fun i _ => hterm i
    rw [ContinuousLinearMap.apply_apply, hsum,
      Fin.sum_univ_eq_sum_range (fun k => c k - c (k+1)), Finset.sum_range_sub']
    simp only [hc]
    congr 1
    congr 1
    funext j
    exact if_pos j.isLt
  have t3 : HasSum (fun m => (p (m+1) fun _ => w) - (p (m+1) fun _ => P w))
      ((ContinuousLinearMap.apply ℂ F (w - P w)) (q.sum w)) := by
    have : (fun m => (p (m+1) fun _ => w) - (p (m+1) fun _ => P w))
        = fun m => (ContinuousLinearMap.apply ℂ F (w - P w)) (q m fun _ => w) :=
      funext fun m => (key m).symm
    rw [this]
    exact t2
  exact s4.unique t3

end Hadamard

/-! ### Analytic local coordinates -/

section Biholo

variable {E F G : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] [CompleteSpace E]
  [NormedAddCommGroup F] [NormedSpace ℂ F] [CompleteSpace F]
  [NormedAddCommGroup G] [NormedSpace ℂ G] [CompleteSpace G]

/-- A partial homeomorphism which is analytic in both directions. -/
structure IsBiholo (e : PartialHomeomorph E F) : Prop where
  fwd : AnalyticOnNhd ℂ e e.source
  inv : AnalyticOnNhd ℂ e.symm e.target

lemma IsBiholo.trans {e : PartialHomeomorph E F} {e' : PartialHomeomorph F G}
    (h : IsBiholo e) (h' : IsBiholo e') : IsBiholo (e.trans e') := by
  constructor
  · intro x hx
    rw [PartialHomeomorph.trans_source] at hx
    exact (h'.fwd _ hx.2).comp (h.fwd x hx.1)
  · intro y hy
    rw [PartialHomeomorph.trans_target] at hy
    exact (h.inv _ hy.2).comp (h'.inv y hy.1)

lemma isBiholo_cle (i : E ≃L[ℂ] F) : IsBiholo i.toHomeomorph.toPartialHomeomorph :=
  ⟨fun x _ => (i : E →L[ℂ] F).analyticAt x, fun y _ => (i.symm : F →L[ℂ] E).analyticAt y⟩

lemma isBiholo_addRight (a : E) : IsBiholo (Homeomorph.addRight a).toPartialHomeomorph :=
  ⟨fun _ _ => analyticAt_id.add analyticAt_const,
    fun _ _ => analyticAt_id.add analyticAt_const⟩

/-- The analytic inverse function theorem in the form of a local coordinate. -/
lemma exists_biholo {f : E → F} {x : E} (hf : AnalyticAt ℂ f x) (i : E ≃L[ℂ] F)
    (hi : HasFDerivAt f (i : E →L[ℂ] F) x) :
    ∃ e : PartialHomeomorph E F, x ∈ e.source ∧ (e : E → F) = f ∧ IsBiholo e := by
  have hs : HasStrictFDerivAt f (i : E →L[ℂ] F) x := by
    have := hf.hasStrictFDerivAt
    rwa [hi.fderiv] at this
  set e0 := hs.toPartialHomeomorph f with he0
  have hcoe : (e0 : E → F) = f := hs.toPartialHomeomorph_coe
  have hx0 : x ∈ e0.source := hs.mem_toPartialHomeomorph_source
  set A : Set E := {y | AnalyticAt ℂ f y} with hA
  set U : Set E := A ∩ (fderiv ℂ f) ⁻¹' (Set.range ((↑) : (E ≃L[ℂ] F) → E →L[ℂ] F))
    with hU
  have hUo : IsOpen U := by
    refine ContinuousOn.isOpen_inter_preimage ?_ (isOpen_analyticAt ℂ f)
      (ContinuousLinearEquiv.isOpen)
    exact fun y hy => (AnalyticAt.fderiv hy).continuousAt.continuousWithinAt
  have hxU : x ∈ U := ⟨hf, i, by rw [hi.fderiv]⟩
  refine ⟨e0.restrOpen U hUo, ⟨hx0, hxU⟩, hcoe, ?_, ?_⟩
  · intro y hy
    change AnalyticAt ℂ (e0 : E → F) y
    rw [hcoe]
    exact hy.2.1
  · intro y hy
    have h1 : (e0.restrOpen U hUo).symm y ∈ (e0.restrOpen U hUo).source :=
      (e0.restrOpen U hUo).map_target hy
    obtain ⟨j, hj⟩ := h1.2.2
    refine PartialHomeomorph.analyticAt_symm (e0.restrOpen U hUo) (i := j) hy ?_ ?_
    · change AnalyticAt ℂ (e0 : E → F) _
      rw [hcoe]
      exact h1.2.1
    · change fderiv ℂ (e0 : E → F) _ = _
      rw [hcoe]
      exact hj.symm

/-- The same for an endomorphism with injective derivative. -/
lemma exists_biholo_endo [FiniteDimensional ℂ E] {f : E → E} {x : E} (hf : AnalyticAt ℂ f x)
    (A : E →L[ℂ] E) (hA : HasFDerivAt f A x) (hinj : ∀ v, A v = 0 → v = 0) :
    ∃ e : PartialHomeomorph E E, x ∈ e.source ∧ (e : E → E) = f ∧ IsBiholo e := by
  have h : Function.Injective (A : E →ₗ[ℂ] E) := by
    rw [← LinearMap.ker_eq_bot]
    exact LinearMap.ker_eq_bot'.2 hinj
  let i : E ≃L[ℂ] E := (LinearEquiv.ofInjectiveEndo (A : E →ₗ[ℂ] E) h).toContinuousLinearEquiv
  have hi : (i : E →L[ℂ] E) = A := by
    ext v
    rfl
  exact exists_biholo hf i (hi ▸ hA)

end Biholo

/-! ### Linear algebra and the factorisation -/

lemma quadratic_factor {A B C D : ℂ} (hD : D^2 = B^2 - A*C) (hS : B + D ≠ 0) (u v : ℂ) :
    (u + C/(B+D) * v) * (A*u + (B+D)*v) = A*u^2 + 2*B*u*v + C*v^2 := by
  have h : C / (B+D) * (B+D) = C := div_mul_cancel₀ _ hS
  have h2 : (B+D) + A * (C/(B+D)) = 2*B := by
    field_simp
    linear_combination hD
  linear_combination (u*v) * h2 + v^2 * h

lemma finrank_two_prod : Module.finrank ℂ (ℂ × ℂ) = 2 := by
  simp [Module.finrank_prod]

/-! ### The normal form in a model space -/

section Model

variable {d m : ℕ}

/-- Splitting coordinates adapted to a linear map with two-dimensional kernel. -/
lemma exists_adapted (A : (Fin (m+2) → ℂ) →ₗ[ℂ] (Fin (m+1) → ℂ))
    (hker : Module.finrank ℂ (LinearMap.ker A) = 2) :
    ∃ (M : (Fin (m+2) → ℂ) ≃ₗ[ℂ] ((ℂ × ℂ) × (Fin m → ℂ)))
      (L : (Fin (m+1) → ℂ) ≃ₗ[ℂ] (ℂ × (Fin m → ℂ))),
      (∀ v, L (A v) = (0, (M v).2)) ∧ (∀ k : ℂ × ℂ, A (M.symm (k, 0)) = 0) ∧
      (∀ v, A v = 0 → (M v).2 = 0) := by
  have hrange : Module.finrank ℂ (LinearMap.range A) = m := by
    have := A.finrank_range_add_finrank_ker
    rw [hker, Module.finrank_fin_fun] at this
    omega
  obtain ⟨Kc, hK⟩ := Submodule.exists_isCompl (LinearMap.ker A)
  obtain ⟨Wc, hW⟩ := Submodule.exists_isCompl (LinearMap.range A)
  have hWc : Module.finrank ℂ Wc = 1 := by
    have := Submodule.finrank_add_eq_of_isCompl hW
    rw [hrange, Module.finrank_fin_fun] at this
    omega
  let κ : LinearMap.ker A ≃ₗ[ℂ] (ℂ × ℂ) :=
    LinearEquiv.ofFinrankEq _ _ (by rw [hker, finrank_two_prod])
  let om : LinearMap.range A ≃ₗ[ℂ] (Fin m → ℂ) :=
    LinearEquiv.ofFinrankEq _ _ (by rw [hrange, Module.finrank_fin_fun])
  let τ : Wc ≃ₗ[ℂ] ℂ := LinearEquiv.ofFinrankEq _ _ (by rw [hWc, Module.finrank_self])
  let ρ : Kc ≃ₗ[ℂ] LinearMap.range A :=
    (Submodule.quotientEquivOfIsCompl (LinearMap.ker A) Kc hK).symm.trans A.quotKerEquivRange
  have hρ : ∀ k : Kc, (ρ k : Fin (m+1) → ℂ) = A k := by
    intro k
    simp [ρ, Submodule.quotientEquivOfIsCompl_symm_apply, LinearMap.quotKerEquivRange_apply_mk]
  let eE := Submodule.prodEquivOfIsCompl (LinearMap.ker A) Kc hK
  let eF := Submodule.prodEquivOfIsCompl Wc (LinearMap.range A) hW.symm
  let M : (Fin (m+2) → ℂ) ≃ₗ[ℂ] ((ℂ × ℂ) × (Fin m → ℂ)) :=
    eE.symm.trans (κ.prod (ρ.trans om))
  let L : (Fin (m+1) → ℂ) ≃ₗ[ℂ] (ℂ × (Fin m → ℂ)) := eF.symm.trans (τ.prod om)
  have hM : ∀ v, (M v).2 = om (ρ (eE.symm v).2) := fun v => rfl
  have hL : ∀ w : LinearMap.range A, L w = (0, om w) := by
    intro w
    have : eF.symm (w : Fin (m+1) → ℂ) = (0, w) :=
      Submodule.prodEquivOfIsCompl_symm_apply_right Wc (LinearMap.range A) hW.symm w
    simp only [L, LinearEquiv.trans_apply, this, LinearEquiv.prod_apply, map_zero]
  have hA : ∀ v, A v = A ((eE.symm v).2) := by
    intro v
    have h1 : eE (eE.symm v) = v := eE.apply_symm_apply v
    have h2 : eE (eE.symm v) = ((eE.symm v).1 : Fin (m+2) → ℂ) + (eE.symm v).2 :=
      Submodule.coe_prodEquivOfIsCompl' (LinearMap.ker A) Kc hK (eE.symm v)
    conv_lhs => rw [← h1, h2]
    rw [map_add, LinearMap.mem_ker.1 (eE.symm v).1.2, zero_add]
  have p1 : ∀ v, L (A v) = (0, (M v).2) := by
    intro v
    have : A v = (ρ (eE.symm v).2 : Fin (m+1) → ℂ) := by rw [hρ]; exact hA v
    rw [this, hL, hM]
  refine ⟨M, L, p1, fun k => ?_, fun v hv => ?_⟩
  · have : M.symm (k, 0) = (κ.symm k : Fin (m+2) → ℂ) := by
      apply M.injective
      rw [M.apply_symm_apply]
      have : eE.symm (κ.symm k : Fin (m+2) → ℂ) = (κ.symm k, 0) :=
        Submodule.prodEquivOfIsCompl_symm_apply_left (LinearMap.ker A) Kc hK _
      simp [M, this]
    rw [this]
    exact LinearMap.mem_ker.1 (κ.symm k).2
  · have h := p1 v
    rw [hv, map_zero] at h
    exact (congrArg Prod.snd h).symm

end Model

/-! ### Nondegeneracy from a smooth node chart -/

section Smooth

variable {m : ℕ}

lemma hasFDerivAt_complex_to_real {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    [NormedAddCommGroup F] [NormedSpace ℂ F] {f : E → F} {f' : E →L[ℂ] F} {x : E}
    (h : HasFDerivAt f f' x) : HasFDerivAt (𝕜 := ℝ) f (f'.restrictScalars ℝ) x :=
  h.restrictScalars ℝ

/-- If a holomorphic function `h0` with a critical point at `0` satisfies
`δ (h0 z) = γ₁ z * γ₂ z` with smooth `γ` whose derivative is injective, then its complex
Hessian is nondegenerate. -/
lemma hessian_nondegenerate {h0 : ℂ × ℂ → ℂ} (hh : AnalyticAt ℂ h0 0) (h00 : h0 0 = 0)
    (hd : fderiv ℂ h0 0 = 0) {δ : ℂ → ℂ} (hδ : ContDiffAt ℝ 2 δ 0)
    {γ1 γ2 : ℂ × ℂ → ℂ} (h1 : ContDiffAt ℝ 2 γ1 0) (h2 : ContDiffAt ℝ 2 γ2 0)
    (h10 : γ1 0 = 0) (h20 : γ2 0 = 0)
    (heq : ∀ᶠ z in 𝓝 0, δ (h0 z) = γ1 z * γ2 z)
    (hsurj : ∀ x y : ℂ, ∃ k, fderiv ℝ γ1 0 k = x ∧ fderiv ℝ γ2 0 k = y)
    (hinj : ∀ k, fderiv ℝ γ1 0 k = 0 → fderiv ℝ γ2 0 k = 0 → k = 0)
    (k1 : ℂ × ℂ) (hk : ∀ k2, fderiv ℂ (fderiv ℂ h0) 0 k1 k2 = 0) : k1 = 0 := by
  have main : ∀ k2, fderiv ℝ γ1 0 k1 * fderiv ℝ γ2 0 k2
      + fderiv ℝ γ2 0 k1 * fderiv ℝ γ1 0 k2 = 0 := by
    intro k2
    set φ : ℂ × ℂ → ℂ := fun z => fderiv ℝ δ (h0 z) (fderiv ℂ h0 z k2) with hφ
    set ψ : ℂ × ℂ → ℂ := fun z =>
      γ1 z * fderiv ℝ γ2 z k2 + γ2 z * fderiv ℝ γ1 z k2 with hψ
    have hφψ : φ =ᶠ[𝓝 0] ψ := by
      have hA : ∀ᶠ z in 𝓝 (0 : ℂ × ℂ), AnalyticAt ℂ h0 z := hh.eventually_analyticAt
      have hD : ∀ᶠ z in 𝓝 (0 : ℂ × ℂ), DifferentiableAt ℝ δ (h0 z) := by
        have : ∀ᶠ w in 𝓝 (h0 0), DifferentiableAt ℝ δ w := by
          rw [h00]
          exact (hδ.eventually (by simp)).mono fun w hw => hw.differentiableAt (by norm_num)
        exact hh.continuousAt.eventually this
      have hG1 : ∀ᶠ z in 𝓝 (0 : ℂ × ℂ), DifferentiableAt ℝ γ1 z :=
        (h1.eventually (by simp)).mono fun w hw => hw.differentiableAt (by norm_num)
      have hG2 : ∀ᶠ z in 𝓝 (0 : ℂ × ℂ), DifferentiableAt ℝ γ2 z :=
        (h2.eventually (by simp)).mono fun w hw => hw.differentiableAt (by norm_num)
      filter_upwards [heq.eventually_nhds, hA, hD, hG1, hG2] with z hz ha hdz g1 g2
      have L1 : HasFDerivAt (𝕜 := ℝ) (fun w => δ (h0 w))
          ((fderiv ℝ δ (h0 z)).comp ((fderiv ℂ h0 z).restrictScalars ℝ)) z :=
        hdz.hasFDerivAt.comp z
          (hasFDerivAt_complex_to_real ha.differentiableAt.hasFDerivAt)
      have L2 := g1.hasFDerivAt.mul g2.hasFDerivAt
      have L3 := L1.unique (L2.congr_of_eventuallyEq hz)
      have L4 := congrArg (fun T => T k2) L3
      simpa [hφ, hψ] using L4
    have hu : HasFDerivAt (𝕜 := ℝ) (fun z => fderiv ℂ h0 z k2)
        (((fderiv ℂ (fderiv ℂ h0) 0).flip k2).restrictScalars ℝ) 0 := by
      have h' : HasFDerivAt (fderiv ℂ h0) (fderiv ℂ (fderiv ℂ h0) 0) 0 :=
        hh.fderiv.differentiableAt.hasFDerivAt
      have h'' := h'.clm_apply (hasFDerivAt_const k2 (0 : ℂ × ℂ))
      rw [ContinuousLinearMap.comp_zero, zero_add] at h''
      exact hasFDerivAt_complex_to_real h''
    have hc : DifferentiableAt ℝ (fun z => fderiv ℝ δ (h0 z)) 0 := by
      have h' : DifferentiableAt ℝ (fderiv ℝ δ) (h0 0) := by
        rw [h00]
        exact (hδ.fderiv_right (m := 1) (by norm_num)).differentiableAt le_rfl
      exact h'.comp 0 (hh.differentiableAt.restrictScalars ℝ)
    have Dφ := hc.hasFDerivAt.clm_apply hu
    have hu0 : fderiv ℂ h0 0 k2 = 0 := by rw [hd]; rfl
    have hg1 : DifferentiableAt ℝ (fun z => fderiv ℝ γ1 z k2) 0 :=
      ((h1.fderiv_right (m := 1) (by norm_num)).differentiableAt le_rfl).clm_apply
        (differentiableAt_const _)
    have hg2 : DifferentiableAt ℝ (fun z => fderiv ℝ γ2 z k2) 0 :=
      ((h2.fderiv_right (m := 1) (by norm_num)).differentiableAt le_rfl).clm_apply
        (differentiableAt_const _)
    have Dψ := ((h1.differentiableAt (by norm_num)).hasFDerivAt.mul hg2.hasFDerivAt).add
      ((h2.differentiableAt (by norm_num)).hasFDerivAt.mul hg1.hasFDerivAt)
    have U := Dφ.unique (Dψ.congr_of_eventuallyEq hφψ)
    have U1 := congrArg (fun T => T k1) U
    have hk' : fderiv ℂ (fderiv ℂ h0) 0 k1 k2 = 0 := hk k2
    simp only [hu0, map_zero, add_zero, h10, h20, zero_smul, zero_add,
      ContinuousLinearMap.comp_apply, ContinuousLinearMap.add_apply,
      ContinuousLinearMap.smul_apply, ContinuousLinearMap.coe_restrictScalars',
      ContinuousLinearMap.flip_apply, hk', smul_eq_mul] at U1
    linear_combination -U1
  obtain ⟨ka, ha1, ha2⟩ := hsurj 1 0
  obtain ⟨kb, hb1, hb2⟩ := hsurj 0 1
  have ea := main ka
  have eb := main kb
  rw [ha1, ha2] at ea
  rw [hb1, hb2] at eb
  refine hinj k1 ?_ ?_
  · simpa using eb
  · simpa using ea

end Smooth

/-! ### Holomorphic coordinates near the node in the model spaces -/

section Core

variable {m : ℕ}

private abbrev Dom (m : ℕ) := (ℂ × ℂ) × (Fin m → ℂ)

set_option maxHeartbeats 1000000 in
/-- The quadratic factorisation of `h` with critical locus straightened. -/
lemma core_normal_form (h : Dom m → ℂ) (hh : AnalyticAt ℂ h 0) (h0 : fderiv ℂ h 0 = 0)
    (hnd : ∀ k : ℂ × ℂ,
      (∀ k', fderiv ℂ (fderiv ℂ (fun z : ℂ × ℂ => h (z, 0))) 0 k k' = 0) → k = 0) :
    ∃ (r : (Fin m → ℂ) → ℂ) (e : PartialHomeomorph (Dom m) (Dom m)),
      AnalyticAt ℂ r 0 ∧ (0 : Dom m) ∈ e.source ∧ e 0 = 0 ∧ IsBiholo e ∧
      (∀ᶠ p in 𝓝 0, (e p).2 = p.2 ∧ h p = r p.2 + (e p).1.1 * (e p).1.2) := by
  set i1 : (ℂ × ℂ) →L[ℂ] Dom m := ContinuousLinearMap.inl ℂ (ℂ × ℂ) (Fin m → ℂ) with hi1
  set e1 : ℂ × ℂ := (1, 0) with he1
  set e2 : ℂ × ℂ := (0, 1) with he2
  have hz : ∀ z : ℂ × ℂ, z = z.1 • e1 + z.2 • e2 := by
    intro z
    ext <;> simp [he1, he2]
  -- the critical locus
  have hdh : AnalyticAt ℂ (fderiv ℂ h) 0 := hh.fderiv
  set Ψ : Dom m → Dom m := fun w => ((fderiv ℂ h w (i1 e1), fderiv ℂ h w (i1 e2)), w.2) with hΨ
  have hΨa : AnalyticAt ℂ Ψ 0 := by
    refine AnalyticAt.prod (AnalyticAt.prod ?_ ?_) analyticAt_snd
    · exact ((ContinuousLinearMap.apply ℂ ℂ (i1 e1)).analyticAt _).comp hdh
    · exact ((ContinuousLinearMap.apply ℂ ℂ (i1 e2)).analyticAt _).comp hdh
  have hdh' : HasFDerivAt (fderiv ℂ h) (fderiv ℂ (fderiv ℂ h) 0) 0 :=
    hdh.differentiableAt.hasFDerivAt
  set D2 := fderiv ℂ (fderiv ℂ h) 0 with hD2
  set Ψ' : Dom m →L[ℂ] Dom m :=
    (((ContinuousLinearMap.apply ℂ ℂ (i1 e1)).comp D2).prod
      ((ContinuousLinearMap.apply ℂ ℂ (i1 e2)).comp D2)).prod
      (ContinuousLinearMap.snd ℂ (ℂ × ℂ) (Fin m → ℂ)) with hΨ'
  have hΨd : HasFDerivAt Ψ Ψ' 0 := by
    refine HasFDerivAt.prod (HasFDerivAt.prod ?_ ?_) hasFDerivAt_snd
    · exact (ContinuousLinearMap.apply ℂ ℂ (i1 e1)).hasFDerivAt.comp 0 hdh'
    · exact (ContinuousLinearMap.apply ℂ ℂ (i1 e2)).hasFDerivAt.comp 0 hdh'
  -- Hessian of the slice
  have hslice : fderiv ℂ (fderiv ℂ (fun z : ℂ × ℂ => h (z, 0))) 0
      = (((ContinuousLinearMap.compL ℂ (ℂ × ℂ) (Dom m) ℂ).flip i1).comp D2).comp i1 := by
    have hev : ∀ᶠ z in 𝓝 (0 : ℂ × ℂ), AnalyticAt ℂ h (i1 z) := by
      have hc : ContinuousAt (fun z : ℂ × ℂ => i1 z) 0 := i1.continuous.continuousAt
      have : ∀ᶠ w in 𝓝 (i1 0), AnalyticAt ℂ h w := by
        rw [map_zero]
        exact hh.eventually_analyticAt
      exact hc.eventually this
    have heq : fderiv ℂ (fun z : ℂ × ℂ => h (z, 0))
        =ᶠ[𝓝 0] fun z => (fderiv ℂ h (i1 z)).comp i1 := by
      filter_upwards [hev] with z hz'
      exact (hz'.differentiableAt.hasFDerivAt.comp z i1.hasFDerivAt).fderiv
    rw [heq.fderiv_eq]
    have hd1 : HasFDerivAt (fun z => fderiv ℂ h (i1 z)) (D2.comp i1) 0 := by
      have : HasFDerivAt (fderiv ℂ h) D2 (i1 0) := by rw [map_zero]; exact hdh'
      exact this.comp 0 i1.hasFDerivAt
    exact (((ContinuousLinearMap.compL ℂ (ℂ × ℂ) (Dom m) ℂ).flip i1).hasFDerivAt.comp 0 hd1).fderiv
  have hnd' : ∀ k : ℂ × ℂ, D2 (i1 k) (i1 e1) = 0 → D2 (i1 k) (i1 e2) = 0 → k = 0 := by
    intro k a b
    refine hnd k fun k' => ?_
    rw [hslice]
    change D2 (i1 k) (i1 k') = 0
    rw [hz k', map_add, map_smul, map_smul, map_add, map_smul, map_smul, a, b]
    simp
  have hΨinj : ∀ v, Ψ' v = 0 → v = 0 := by
    intro v hv
    have h2 : v.2 = 0 := congrArg Prod.snd hv
    have hv1 : v = i1 v.1 := by
      ext <;> simp [hi1, h2]
    have a : D2 v (i1 e1) = 0 := congrArg (fun q : Dom m => q.1.1) hv
    have b : D2 v (i1 e2) = 0 := congrArg (fun q : Dom m => q.1.2) hv
    rw [hv1] at a b
    rw [hv1, hnd' v.1 a b, map_zero]
  obtain ⟨Ψe, hΨs, hΨc, hΨb⟩ := exists_biholo_endo hΨa Ψ' hΨd hΨinj
  have hΨ0 : Ψ 0 = 0 := by
    simp only [hΨ, h0, ContinuousLinearMap.zero_apply, Prod.snd_zero, Prod.mk_zero_zero]
  have hΨe0 : Ψe 0 = 0 := by rw [hΨc]; exact hΨ0
  have ht0 : (0 : Dom m) ∈ Ψe.target := by
    have := Ψe.map_source hΨs
    rwa [hΨe0] at this
  have hsymm0 : Ψe.symm 0 = 0 := by
    have := Ψe.left_inv hΨs
    rwa [hΨe0] at this
  set j : (Fin m → ℂ) →L[ℂ] Dom m := ContinuousLinearMap.inr ℂ (ℂ × ℂ) (Fin m → ℂ) with hj
  set ζ : (Fin m → ℂ) → ℂ × ℂ := fun s => (Ψe.symm (j s)).1 with hζ
  have hζa : AnalyticAt ℂ ζ 0 := by
    have h1 : AnalyticAt ℂ Ψe.symm (j 0) := by rw [map_zero]; exact hΨb.inv 0 ht0
    exact analyticAt_fst.comp (h1.comp (j.analyticAt 0))
  have hζ0 : ζ 0 = 0 := by simp only [hζ, map_zero, hsymm0, Prod.fst_zero]
  have hcrit : ∀ᶠ s in 𝓝 (0 : Fin m → ℂ),
      fderiv ℂ h (ζ s, s) (i1 e1) = 0 ∧ fderiv ℂ h (ζ s, s) (i1 e2) = 0 := by
    have : ∀ᶠ s in 𝓝 (0 : Fin m → ℂ), j s ∈ Ψe.target := by
      refine j.continuous.continuousAt.preimage_mem_nhds (Ψe.open_target.mem_nhds ?_)
      rwa [map_zero]
    filter_upwards [this] with s hs
    have h1 := Ψe.right_inv hs
    rw [hΨc] at h1
    have h2 : (Ψe.symm (j s)).2 = s := congrArg Prod.snd h1
    have h3 : Ψe.symm (j s) = (ζ s, s) := Prod.ext rfl h2
    rw [h3] at h1
    exact ⟨congrArg (fun q : Dom m => q.1.1) h1, congrArg (fun q : Dom m => q.1.2) h1⟩
  -- shift the critical locus to zero
  set σ : Dom m → Dom m := fun w => (w.1 + ζ w.2, w.2) with hσ
  have hσ0 : σ 0 = 0 := by simp [hσ, hζ0]
  have hζs : AnalyticAt ℂ (fun w : Dom m => ζ w.2) 0 := by
    have : AnalyticAt ℂ ζ ((0 : Dom m).2) := hζa
    exact this.comp analyticAt_snd
  have hσa : AnalyticAt ℂ σ 0 := (analyticAt_fst.add hζs).prod analyticAt_snd
  set ht : Dom m → ℂ := fun w => h (σ w) with hht
  have hta : AnalyticAt ℂ ht 0 := by
    have : AnalyticAt ℂ h (σ 0) := by rw [hσ0]; exact hh
    exact this.comp hσa
  set P : Dom m →L[ℂ] Dom m := j.comp (ContinuousLinearMap.snd ℂ (ℂ × ℂ) (Fin m → ℂ)) with hP
  have hPn : ‖P‖ ≤ 1 := by
    refine ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun v => ?_
    rw [one_mul]
    change ‖((0 : ℂ × ℂ), v.2)‖ ≤ ‖v‖
    rw [Prod.norm_def, norm_zero]
    exact max_le (norm_nonneg _) (norm_snd_le v)
  obtain ⟨G, hGa, hG⟩ := exists_hadamard hta P hPn
  -- the first order terms vanish on the critical locus
  have hPi : ∀ k : ℂ × ℂ, P (i1 k) = 0 := by
    intro k
    change j (i1 k).2 = 0
    simp [hi1]
  have hQi : ∀ k : ℂ × ℂ, i1 k - P (i1 k) = i1 k := fun k => by rw [hPi, sub_zero]
  have hPP : ∀ w, P (P w) = P w := fun w => rfl
  have hPcont : Tendsto (fun w => P w) (𝓝 0) (𝓝 0) := by
    have := P.continuous.tendsto 0
    rwa [map_zero] at this
  have hsndcont : Tendsto (fun w : Dom m => w.2) (𝓝 0) (𝓝 0) := by
    have := (continuous_snd (X := ℂ × ℂ) (Y := Fin m → ℂ)).tendsto 0
    exact this
  have hG10 : ∀ᶠ w in 𝓝 (0 : Dom m), (G (P w)).comp i1 = 0 := by
    have h1 : ∀ᶠ w in 𝓝 (0 : Dom m),
        (∀ᶠ x in 𝓝 w, ht x - ht (P x) = G x (x - P x)) := hG.eventually_nhds
    have h2 : ∀ᶠ w in 𝓝 (0 : Dom m), AnalyticAt ℂ G w := hGa.eventually_analyticAt
    have h3 : ∀ᶠ w in 𝓝 (0 : Dom m), AnalyticAt ℂ ht w := hta.eventually_analyticAt
    have h4 : ∀ᶠ w in 𝓝 (0 : Dom m), AnalyticAt ℂ h (σ w) := by
      have : ∀ᶠ x in 𝓝 (σ 0), AnalyticAt ℂ h x := by
        rw [hσ0]; exact hh.eventually_analyticAt
      exact hσa.continuousAt.eventually this
    have h5 : ∀ᶠ w in 𝓝 (0 : Dom m), DifferentiableAt ℂ (fun x : Dom m => ζ x.2) w :=
      hζs.eventually_analyticAt.mono fun _ h => h.differentiableAt
    have h6 : ∀ᶠ w in 𝓝 (0 : Dom m),
        fderiv ℂ h (ζ w.2, w.2) (i1 e1) = 0 ∧ fderiv ℂ h (ζ w.2, w.2) (i1 e2) = 0 :=
      hsndcont.eventually hcrit
    filter_upwards [hPcont.eventually h1, hPcont.eventually h2, hPcont.eventually h3,
      hPcont.eventually h4, hPcont.eventually h5, h6] with w a1 a2 a3 a4 a5 a6
    refine ContinuousLinearMap.ext fun k => ?_
    set w0 := P w with hw0
    have hPw0 : P w0 = w0 := hPP w
    have hw02 : w0.2 = w.2 := rfl
    have hw01 : w0.1 = 0 := rfl
    have D1 : HasFDerivAt (fun x => ht x - ht (P x)) (fderiv ℂ ht w0 - (fderiv ℂ ht w0).comp P) w0 := by
      have hd := a3.differentiableAt.hasFDerivAt
      have hd' : HasFDerivAt ht (fderiv ℂ ht w0) (P w0) := by rw [hPw0]; exact hd
      exact hd.sub (hd'.comp w0 P.hasFDerivAt)
    have D2' := a2.differentiableAt.hasFDerivAt.clm_apply
      ((hasFDerivAt_id (𝕜 := ℂ) w0).sub P.hasFDerivAt)
    have U := D1.unique (D2'.congr_of_eventuallyEq a1)
    have U1 := congrArg (fun T => T (i1 k)) U
    simp only [ContinuousLinearMap.sub_apply, ContinuousLinearMap.comp_apply, hPi, map_zero,
      sub_zero, ContinuousLinearMap.add_apply, ContinuousLinearMap.coe_id', id_eq,
      ContinuousLinearMap.flip_apply, Pi.sub_apply, hPw0, sub_self, add_zero] at U1
    have hσw : σ w0 = (ζ w.2, w.2) := by
      simp [hσ, hw01, hw02]
    have dσ : HasFDerivAt σ ((ContinuousLinearMap.fst ℂ (ℂ × ℂ) (Fin m → ℂ)
          + fderiv ℂ (fun x : Dom m => ζ x.2) w0).prod
          (ContinuousLinearMap.snd ℂ (ℂ × ℂ) (Fin m → ℂ))) w0 :=
      (hasFDerivAt_fst.add a5.hasFDerivAt).prod hasFDerivAt_snd
    have dζ : fderiv ℂ (fun x : Dom m => ζ x.2) w0 (i1 k) = 0 := by
      have hline : (fun t : ℂ => (fun x : Dom m => ζ x.2) (w0 + t • i1 k))
          = fun _ => ζ w0.2 := by
        funext t
        simp [hi1]
      have := a5.hasFDerivAt.hasLineDerivAt (i1 k)
      have h0' : HasLineDerivAt ℂ (fun x : Dom m => ζ x.2) 0 w0 (i1 k) := by
        unfold HasLineDerivAt
        rw [hline]
        exact hasDerivAt_const _ _
      exact this.unique h0'
    have dht : fderiv ℂ ht w0 (i1 k) = fderiv ℂ h (σ w0) (i1 k) := by
      have := (a4.differentiableAt.hasFDerivAt.comp w0 dσ)
      rw [show ht = h ∘ σ from rfl, this.fderiv]
      change fderiv ℂ h (σ w0) _ = _
      congr 1
      refine Prod.ext ?_ ?_
      · change (i1 k).1 + fderiv ℂ (fun x : Dom m => ζ x.2) w0 (i1 k) = (i1 k).1
        rw [dζ, add_zero]
      · rfl
    have hfin : fderiv ℂ h (σ w0) (i1 k) = 0 := by
      rw [hσw, hz k, map_add, map_smul, map_smul, map_add, map_smul, map_smul, a6.1, a6.2]
      simp
    change G w0 (i1 k) = 0
    rw [← U1, dht, hfin]
  set G1 : Dom m → (ℂ × ℂ) →L[ℂ] ℂ := fun w => (G w).comp i1 with hG1
  have hG1a : AnalyticAt ℂ G1 0 :=
    (ContDiffAt.clm_comp (hGa.contDiffAt (n := ω)) contDiffAt_const).analyticAt
  obtain ⟨H, hHa, hH⟩ := exists_hadamard hG1a P hPn
  set H' : Dom m → (ℂ × ℂ) →L[ℂ] (ℂ × ℂ) →L[ℂ] ℂ := fun w => (H w).comp i1 with hH'
  have hH'a : AnalyticAt ℂ H' 0 :=
    (ContDiffAt.clm_comp (hHa.contDiffAt (n := ω)) contDiffAt_const).analyticAt
  have hQ : ∀ w : Dom m, w - P w = i1 w.1 := by
    intro w
    refine Prod.ext ?_ ?_
    · change w.1 - 0 = w.1
      rw [sub_zero]
    · change w.2 - w.2 = 0
      rw [sub_self]
  have hquad : ∀ᶠ w in 𝓝 (0 : Dom m), ht w = ht (0, w.2) + H' w w.1 w.1 := by
    filter_upwards [hG, hH, hG10] with w a b c
    have hPw : P w = (0, w.2) := rfl
    have hG1P : G1 (P w) = 0 := c
    rw [hG1P, sub_zero, hQ] at b
    rw [hQ, hPw] at a
    have : G w (i1 w.1) = H' w w.1 w.1 := by
      change G1 w w.1 = H w (i1 w.1) w.1
      rw [b]
    rw [this] at a
    linear_combination a
  set A : Dom m → ℂ := fun w => H' w e1 e1 with hA
  set B : Dom m → ℂ := fun w => (H' w e1 e2 + H' w e2 e1)/2 with hB
  set C : Dom m → ℂ := fun w => H' w e2 e2 with hC
  have happ : ∀ a b : ℂ × ℂ, AnalyticAt ℂ (fun w => H' w a b) 0 := by
    intro a b
    exact (((hH'a.contDiffAt (n := ω)).clm_apply contDiffAt_const).clm_apply
      contDiffAt_const).analyticAt
  have hAa : AnalyticAt ℂ A 0 := happ e1 e1
  have hBa : AnalyticAt ℂ B 0 := ((happ e1 e2).add (happ e2 e1)).div analyticAt_const two_ne_zero
  have hCa : AnalyticAt ℂ C 0 := happ e2 e2
  have hbin : ∀ w (z : ℂ × ℂ), H' w z z = A w * z.1^2 + 2 * B w * z.1 * z.2 + C w * z.2^2 := by
    intro w z
    conv_lhs => rw [hz z]
    simp only [map_add, map_smul, ContinuousLinearMap.add_apply,
      ContinuousLinearMap.smul_apply, smul_eq_mul, hA, hB, hC]
    ring
  -- the Hessian of the slice through the quadratic coefficients
  have hHess : ∀ k k' : ℂ × ℂ,
      fderiv ℂ (fderiv ℂ (fun z : ℂ × ℂ => h (z, 0))) 0 k k' = H' 0 k k' + H' 0 k' k := by
    intro k k'
    set M : ℂ × ℂ → (ℂ × ℂ) →L[ℂ] (ℂ × ℂ) →L[ℂ] ℂ := fun z => H' (i1 z) with hM
    have hMa : AnalyticAt ℂ M 0 := by
      have : AnalyticAt ℂ H' (i1 0) := by rw [map_zero]; exact hH'a
      exact this.comp (i1.analyticAt 0)
    set f0 : ℂ × ℂ → ℂ := fun z => h (z, 0) with hf0
    have hfq : f0 =ᶠ[𝓝 0] fun z => ht (0, 0) + M z z z := by
      have hc : Tendsto (fun z : ℂ × ℂ => i1 z) (𝓝 0) (𝓝 0) := by
        have := i1.continuous.tendsto 0
        rwa [map_zero] at this
      filter_upwards [hc.eventually hquad] with z hz'
      have : ht (i1 z) = f0 z := by
        change h (z + ζ 0, 0) = h (z, 0)
        rw [hζ0, add_zero]
      rw [← this]
      exact hz'
    have hf0a : AnalyticAt ℂ f0 0 := by
      have : AnalyticAt ℂ h (i1 0) := by rw [map_zero]; exact hh
      exact this.comp (i1.analyticAt 0)
    set u : ℂ × ℂ → (ℂ × ℂ) →L[ℂ] (ℂ × ℂ) →L[ℂ] ℂ := fun z => fderiv ℂ M z k' with hu
    have hua : DifferentiableAt ℂ u 0 :=
      ((hMa.fderiv.contDiffAt (n := ω)).clm_apply contDiffAt_const).analyticAt.differentiableAt
    have hfd : (fun z => fderiv ℂ f0 z k')
        =ᶠ[𝓝 0] fun z => u z z z + M z k' z + M z z k' := by
      filter_upwards [hfq.eventually_nhds, hMa.eventually_analyticAt] with z hz' hm
      have d1 := hm.differentiableAt.hasFDerivAt
      have d2 := (d1.clm_apply (hasFDerivAt_id (𝕜 := ℂ) z)).clm_apply
        (hasFDerivAt_id (𝕜 := ℂ) z)
      have d3 := d2.const_add (ht (0, 0))
      have d4 := d3.congr_of_eventuallyEq hz'
      rw [d4.fderiv]
      simp [hu]
      ring
    have hd0 : fderiv ℂ (fun z => fderiv ℂ f0 z k') 0 k
        = fderiv ℂ (fderiv ℂ f0) 0 k k' := by
      have := (hf0a.fderiv.differentiableAt.hasFDerivAt).clm_apply
        (hasFDerivAt_const k' (0 : ℂ × ℂ))
      rw [this.fderiv]
      simp
    have dM := hMa.differentiableAt.hasFDerivAt
    have dI : HasFDerivAt (fun z : ℂ × ℂ => z) (ContinuousLinearMap.id ℂ (ℂ × ℂ)) 0 :=
      hasFDerivAt_id (0 : ℂ × ℂ)
    have dk : HasFDerivAt (fun _ : ℂ × ℂ => k') (0 : (ℂ × ℂ) →L[ℂ] (ℂ × ℂ)) 0 :=
      hasFDerivAt_const k' (0 : ℂ × ℂ)
    have S1 : HasFDerivAt (fun z => u z z) _ 0 := hua.hasFDerivAt.clm_apply dI
    have T1 : HasFDerivAt (fun z => u z z z) _ 0 := S1.clm_apply dI
    have S2 : HasFDerivAt (fun z => M z k') _ 0 := dM.clm_apply dk
    have T2 : HasFDerivAt (fun z => M z k' z) _ 0 := S2.clm_apply dI
    have S3 : HasFDerivAt (fun z => M z z) _ 0 := dM.clm_apply dI
    have T3 : HasFDerivAt (fun z => M z z k') _ 0 := S3.clm_apply dk
    have T := (T1.add T2).add T3
    rw [← hd0, hfd.fderiv_eq]
    have T' := T.fderiv
    refine (congrArg (fun S : (ℂ × ℂ) →L[ℂ] ℂ => S k) T').trans ?_
    have hM0 : M 0 = H' 0 := by simp only [hM, map_zero]
    simp [hM0, add_comm]
  have hΔ : B 0^2 - A 0 * C 0 ≠ 0 := by
    intro hΔ
    have kill : ∀ k : ℂ × ℂ, A 0 * k.1 + B 0 * k.2 = 0 → B 0 * k.1 + C 0 * k.2 = 0 → k = 0 := by
      intro k a b
      refine hnd k fun k' => ?_
      have v1 : fderiv ℂ (fderiv ℂ (fun z : ℂ × ℂ => h (z, 0))) 0 k e1
          = 2 * (A 0 * k.1 + B 0 * k.2) := by
        rw [hHess]
        conv_lhs => rw [hz k]
        simp only [map_add, map_smul, ContinuousLinearMap.add_apply,
          ContinuousLinearMap.smul_apply, smul_eq_mul, hA, hB, hC]
        ring
      have v2 : fderiv ℂ (fderiv ℂ (fun z : ℂ × ℂ => h (z, 0))) 0 k e2
          = 2 * (B 0 * k.1 + C 0 * k.2) := by
        rw [hHess]
        conv_lhs => rw [hz k]
        simp only [map_add, map_smul, ContinuousLinearMap.add_apply,
          ContinuousLinearMap.smul_apply, smul_eq_mul, hA, hB, hC]
        ring
      rw [hz k', map_add, map_smul, map_smul, v1, v2, a, b]
      simp
    by_cases hab : A 0 = 0 ∧ B 0 = 0
    · have h1 := kill (1, 0) (by simp [hab.1]) (by simp [hab.2])
      exact one_ne_zero (congrArg Prod.fst h1)
    · have h1 := kill (B 0, -A 0) (by ring) (by
        show B 0 * B 0 + C 0 * -A 0 = 0
        linear_combination hΔ)
      apply hab
      refine ⟨?_, congrArg Prod.fst h1⟩
      have := congrArg Prod.snd h1
      simpa using this
  -- a square root of the discriminant
  obtain ⟨D0, hD0, hS0⟩ : ∃ D0 : ℂ, D0^2 = B 0^2 - A 0 * C 0 ∧ B 0 + D0 ≠ 0 := by
    set δ := B 0^2 - A 0 * C 0 with hδ
    set D1 : ℂ := δ ^ ((2:ℕ)⁻¹ : ℂ) with hD1
    have h1 : D1^2 = δ := Complex.cpow_nat_inv_pow δ two_ne_zero
    by_cases h : B 0 + D1 = 0
    · refine ⟨-D1, by rw [neg_sq, h1], fun h' => hΔ ?_⟩
      have hD10 : D1 = 0 := by linear_combination (h - h')/2
      rw [← h1, hD10]
      ring
    · exact ⟨D1, h1, h⟩
  have hD0ne : D0 ≠ 0 := by
    intro h
    apply hΔ
    rw [← hD0, h]
    ring
  set Δ : Dom m → ℂ := fun w => B w^2 - A w * C w with hΔdef
  have hΔa : AnalyticAt ℂ Δ 0 := (hBa.pow 2).sub (hAa.mul hCa)
  set D : Dom m → ℂ := fun w => D0 * (Δ w / Δ 0) ^ ((2:ℕ)⁻¹ : ℂ) with hDdef
  have hΔ0 : Δ 0 ≠ 0 := hΔ
  have hDa : AnalyticAt ℂ D 0 := by
    refine analyticAt_const.mul (AnalyticAt.cpow (hΔa.div analyticAt_const hΔ0)
      analyticAt_const ?_)
    rw [div_self hΔ0]
    exact Complex.one_mem_slitPlane
  have hD00 : D 0 = D0 := by
    simp only [hDdef, div_self hΔ0, Complex.one_cpow, mul_one]
  have hDsq : ∀ w, D w^2 = B w^2 - A w * C w := by
    intro w
    have h1 : ((Δ w / Δ 0) ^ ((2:ℕ)⁻¹ : ℂ))^2 = Δ w / Δ 0 :=
      Complex.cpow_nat_inv_pow _ two_ne_zero
    have h2 : D0^2 = Δ 0 := hD0
    simp only [hDdef, mul_pow, h1, h2]
    rw [mul_div_cancel₀ _ hΔ0]
  set S : Dom m → ℂ := fun w => B w + D w with hSdef
  have hSa : AnalyticAt ℂ S 0 := hBa.add hDa
  have hS00 : S 0 ≠ 0 := by simp only [hSdef, hD00]; exact hS0
  set K : Dom m → ℂ := fun w => C w / S w with hKdef
  have hKa : AnalyticAt ℂ K 0 := hCa.div hSa hS00
  set X : Dom m → Dom m := fun w => ((w.1.1 + K w * w.1.2, A w * w.1.1 + S w * w.1.2), w.2)
    with hX
  have hc1 : AnalyticAt ℂ (fun w : Dom m => w.1.1) 0 := analyticAt_fst.comp analyticAt_fst
  have hc2 : AnalyticAt ℂ (fun w : Dom m => w.1.2) 0 := analyticAt_snd.comp analyticAt_fst
  have hXa : AnalyticAt ℂ X 0 :=
    ((hc1.add (hKa.mul hc2)).prod ((hAa.mul hc1).add (hSa.mul hc2))).prod analyticAt_snd
  set l1 : Dom m →L[ℂ] ℂ := (ContinuousLinearMap.fst ℂ ℂ ℂ).comp
    (ContinuousLinearMap.fst ℂ (ℂ × ℂ) (Fin m → ℂ)) with hl1
  set l2 : Dom m →L[ℂ] ℂ := (ContinuousLinearMap.snd ℂ ℂ ℂ).comp
    (ContinuousLinearMap.fst ℂ (ℂ × ℂ) (Fin m → ℂ)) with hl2
  set X' : Dom m →L[ℂ] Dom m := ((l1 + K 0 • l2).prod (A 0 • l1 + S 0 • l2)).prod
    (ContinuousLinearMap.snd ℂ (ℂ × ℂ) (Fin m → ℂ)) with hX'
  have hXd : HasFDerivAt X X' 0 := by
    have d1 : HasFDerivAt (fun w : Dom m => w.1.1) l1 0 := l1.hasFDerivAt
    have d2 : HasFDerivAt (fun w : Dom m => w.1.2) l2 0 := l2.hasFDerivAt
    refine HasFDerivAt.prod (HasFDerivAt.prod ?_ ?_) hasFDerivAt_snd
    · have := d1.add (hKa.differentiableAt.hasFDerivAt.mul d2)
      simpa using this
    · have := (hAa.differentiableAt.hasFDerivAt.mul d1).add
        (hSa.differentiableAt.hasFDerivAt.mul d2)
      simpa using this
  set σi : Dom m → Dom m := fun w => (w.1 - ζ w.2, w.2) with hσi
  have hσi0 : σi 0 = 0 := by simp [hσi, hζ0]
  have hσia : AnalyticAt ℂ σi 0 := (analyticAt_fst.sub hζs).prod analyticAt_snd
  set Z : Dom m →L[ℂ] ℂ × ℂ := fderiv ℂ (fun w : Dom m => ζ w.2) 0 with hZ
  set σi' : Dom m →L[ℂ] Dom m := (ContinuousLinearMap.fst ℂ (ℂ × ℂ) (Fin m → ℂ) - Z).prod
    (ContinuousLinearMap.snd ℂ (ℂ × ℂ) (Fin m → ℂ)) with hσi'
  have hσid : HasFDerivAt σi σi' 0 :=
    (hasFDerivAt_fst.sub hζs.differentiableAt.hasFDerivAt).prod hasFDerivAt_snd
  have hXa' : AnalyticAt ℂ X (σi 0) := by rw [hσi0]; exact hXa
  have hXd' : HasFDerivAt X X' (σi 0) := by rw [hσi0]; exact hXd
  have hinj : ∀ v, (X'.comp σi') v = 0 → v = 0 := by
    intro v hv
    set w := σi' v with hw
    have hv2 : v.2 = 0 := congrArg Prod.snd (show X' w = 0 from hv)
    have a : w.1.1 + K 0 * w.1.2 = 0 := congrArg (fun q : Dom m => q.1.1) (show X' w = 0 from hv)
    have b : A 0 * w.1.1 + S 0 * w.1.2 = 0 :=
      congrArg (fun q : Dom m => q.1.2) (show X' w = 0 from hv)
    have hdet : S 0^2 - A 0 * C 0 ≠ 0 := by
      have e : S 0^2 - A 0 * C 0 = 2 * D0 * S 0 := by
        have hS : S 0 = B 0 + D0 := by simp only [hSdef, hD00]
        rw [hS]
        linear_combination -hD0
      rw [e]
      exact mul_ne_zero (mul_ne_zero two_ne_zero hD0ne) hS00
    have hK : K 0 * S 0 = C 0 := div_mul_cancel₀ _ hS00
    have h2 : w.1.2 = 0 := by
      have : (S 0^2 - A 0 * C 0) * w.1.2 = 0 := by
        linear_combination (S 0) * b - (A 0 * S 0) * a + (A 0 * w.1.2) * hK
      exact (mul_eq_zero.1 this).resolve_left hdet
    have h1 : w.1.1 = 0 := by rw [h2, mul_zero, add_zero] at a; exact a
    have hw0 : w = 0 := by
      refine Prod.ext (Prod.ext h1 h2) ?_
      exact hv2
    have hZv : Z v = 0 := by
      have hline : (fun t : ℂ => (fun x : Dom m => ζ x.2) (0 + t • v)) = fun _ => ζ 0 := by
        funext t
        simp [hv2]
      have d := hζs.differentiableAt.hasFDerivAt.hasLineDerivAt v
      have h0' : HasLineDerivAt ℂ (fun x : Dom m => ζ x.2) 0 0 v := by
        unfold HasLineDerivAt
        rw [hline]
        exact hasDerivAt_const _ _
      exact d.unique h0'
    refine Prod.ext ?_ hv2
    have : w.1 = v.1 - Z v := rfl
    rw [hZv, sub_zero, hw0] at this
    exact this.symm
  obtain ⟨e, hes, hec, heb⟩ := exists_biholo_endo (hXa'.comp hσia) (X'.comp σi')
    (hXd'.comp 0 hσid) hinj
  refine ⟨fun s => ht (0, s), e, ?_, hes, ?_, heb, ?_⟩
  · have : AnalyticAt ℂ ht (j 0) := by rw [map_zero]; exact hta
    exact this.comp (j.analyticAt 0)
  · rw [hec]
    change X (σi 0) = 0
    rw [hσi0]
    simp [hX]
  · have hσic : Tendsto σi (𝓝 0) (𝓝 0) := by
      have := hσia.continuousAt.tendsto
      rwa [hσi0] at this
    have hSne : ∀ᶠ w in 𝓝 (0 : Dom m), S w ≠ 0 := hSa.continuousAt.eventually_ne hS00
    filter_upwards [hσic.eventually hquad, hσic.eventually hSne] with p hq hs
    have hep : e p = X (σi p) := by rw [hec]; rfl
    refine ⟨by rw [hep], ?_⟩
    have h1 : ht (σi p) = h p := by
      change h ((p.1 - ζ p.2) + ζ p.2, p.2) = h p
      rw [sub_add_cancel]
    rw [← h1, hq, hep]
    congr 1
    rw [hbin]
    exact (quadratic_factor (hDsq (σi p)) hs _ _).symm

end Core

/-! ### The theorem -/

section Main

open ImplicitAtlas.Full ImplicitAtlas.Full.DM ImplicitAtlas.Full.GW

lemma chart_trans_biholo {G G' : Type*} [NormedAddCommGroup G] [NormedSpace ℂ G] [CompleteSpace G]
    [NormedAddCommGroup G'] [NormedSpace ℂ G'] [CompleteSpace G']
    {N : Type*} [TopologicalSpace N] [ChartedSpace G N] [IsManifold 𝓘(ℂ, G) ω N] (x : N)
    (e : PartialHomeomorph G G') (he : IsBiholo e) (U : Set N) (hU : IsOpen U) :
    ContMDiffOn 𝓘(ℂ, G) 𝓘(ℂ, G') ω (((chartAt G x).trans e).restrOpen U hU)
        (((chartAt G x).trans e).restrOpen U hU).source ∧
      ContMDiffOn 𝓘(ℂ, G') 𝓘(ℂ, G) ω (((chartAt G x).trans e).restrOpen U hU).symm
        (((chartAt G x).trans e).restrOpen U hU).target := by
  have h1 : ContMDiffOn 𝓘(ℂ, G) 𝓘(ℂ, G') ω e e.source :=
    (he.fwd.contDiffOn_of_completeSpace).contMDiffOn
  have h2 : ContMDiffOn 𝓘(ℂ, G') 𝓘(ℂ, G) ω e.symm e.target :=
    (he.inv.contDiffOn_of_completeSpace).contMDiffOn
  have c1 : ContMDiffOn 𝓘(ℂ, G) 𝓘(ℂ, G) ω (chartAt G x) (chartAt G x).source :=
    contMDiffOn_chart
  have c2 : ContMDiffOn 𝓘(ℂ, G) 𝓘(ℂ, G) ω (chartAt G x).symm (chartAt G x).target :=
    contMDiffOn_chart_symm
  constructor
  · refine ContMDiffOn.mono (s := ((chartAt G x).trans e).source) ?_ (fun y hy => hy.1)
    refine h1.comp (c1.mono fun y hy => ?_) fun y hy => ?_
    · rw [PartialHomeomorph.trans_source] at hy
      exact hy.1
    · rw [PartialHomeomorph.trans_source] at hy
      exact hy.2
  · refine ContMDiffOn.mono (s := ((chartAt G x).trans e).target) ?_ (fun y hy => hy.1)
    refine c2.comp (h2.mono fun y hy => ?_) fun y hy => ?_
    · rw [PartialHomeomorph.trans_target] at hy
      exact hy.1
    · rw [PartialHomeomorph.trans_target] at hy
      exact hy.2

set_option maxHeartbeats 1000000 in
theorem nodeNormalForm (g n : ℕ) (hg : stableRange g n) (P : CurveFamilyData g n) (c : P.T)
    (hc : c ∉ P.F.smoothLocus 𝓘(ℝ, BaseModel g n) 𝓘(ℝ, TotalModel g n)) :
    ∃ (m : ℕ) (a : PartialHomeomorph P.T (ℂ × ℂ × (Fin m → ℂ)))
      (b : PartialHomeomorph P.B (ℂ × (Fin m → ℂ))),
      c ∈ a.source ∧ a c = 0 ∧ Set.MapsTo P.F.proj a.source b.source ∧
      ContMDiffOn 𝓘(ℂ, TotalModel g n) 𝓘(ℂ, ℂ × ℂ × (Fin m → ℂ)) ω a a.source ∧
      ContMDiffOn 𝓘(ℂ, ℂ × ℂ × (Fin m → ℂ)) 𝓘(ℂ, TotalModel g n) ω a.symm a.target ∧
      ContMDiffOn 𝓘(ℂ, BaseModel g n) 𝓘(ℂ, ℂ × (Fin m → ℂ)) ω b b.source ∧
      ContMDiffOn 𝓘(ℂ, ℂ × (Fin m → ℂ)) 𝓘(ℂ, BaseModel g n) ω b.symm b.target ∧
      ∀ y ∈ a.source, b (P.F.proj y) = ((a y).1 * (a y).2.1, (a y).2.2) := by
  letI : IsManifold 𝓘(ℝ, TotalModel g n) ∞ P.T := P.geom.total
  letI : IsManifold 𝓘(ℝ, BaseModel g n) ∞ P.B := P.geom.base
  obtain ⟨m, a, b, hca, hac, hmaps, ha, has, hb, hbs, hid⟩ := P.geom.nodes c hc
  -- dimensions
  set d := 3*g + n - 3 with hd
  set t0 : TotalModel g n := chartAt (TotalModel g n) c c with ht0
  set u0 : BaseModel g n := chartAt (BaseModel g n) (P.F.proj c) (P.F.proj c) with hu0
  set χT : TotalModel g n → P.T := fun w => (chartAt (TotalModel g n) c).symm (w + t0) with hχT
  set χB : BaseModel g n → P.B := fun t =>
    (chartAt (BaseModel g n) (P.F.proj c)).symm (t + u0) with hχB
  set F : TotalModel g n → BaseModel g n := fun w =>
    chartAt (BaseModel g n) (P.F.proj c) (P.F.proj (χT w)) - u0 with hF
  have hχT0 : χT 0 = c := by
    simp only [hχT, zero_add, ht0]
    exact (chartAt (TotalModel g n) c).left_inv (mem_chart_source _ c)
  have hF0 : F 0 = 0 := by simp only [hF, hχT0, hu0, sub_self]
  have ht0t : t0 ∈ (chartAt (TotalModel g n) c).target := mem_chart_target _ c
  have hu0t : u0 ∈ (chartAt (BaseModel g n) (P.F.proj c)).target := mem_chart_target _ _
  have hFa : AnalyticAt ℂ F 0 := by
    have h1 := P.hol c
    rw [contMDiffAt_iff] at h1
    have h2 := h1.2
    simp only [extChartAt, PartialHomeomorph.extend, modelWithCornersSelf_partialEquiv,
      PartialEquiv.trans_refl, modelWithCornersSelf_coe, Set.range_id] at h2
    have h3 := (contDiffWithinAt_univ.1 h2).analyticAt
    have h4 : AnalyticAt ℂ (fun w : TotalModel g n => w + t0) 0 :=
      analyticAt_id.add analyticAt_const
    exact (h3.comp_of_eq h4 (zero_add t0)).sub analyticAt_const
  -- the real smooth node charts
  set α : TotalModel g n → ℂ × ℂ × (Fin m → ℂ) := fun w => a (χT w) with hα
  set αi : ℂ × ℂ × (Fin m → ℂ) → TotalModel g n := fun v =>
    chartAt (TotalModel g n) c (a.symm v) - t0 with hαi
  set β : BaseModel g n → ℂ × (Fin m → ℂ) := fun t => b (χB t) with hβ
  set βi : ℂ × (Fin m → ℂ) → BaseModel g n := fun v =>
    chartAt (BaseModel g n) (P.F.proj c) (b.symm v) - u0 with hβi
  have h0at : (0 : ℂ × ℂ × (Fin m → ℂ)) ∈ a.target := by
    have := a.map_source hca
    rwa [hac] at this
  have hasymm0 : a.symm 0 = c := by
    have := a.left_inv hca
    rwa [hac] at this
  have hcb : P.F.proj c ∈ b.source := hmaps hca
  have hbc : b (P.F.proj c) = 0 := by
    rw [hid c hca, hac]
    simp
  have h0bt : (0 : ℂ × (Fin m → ℂ)) ∈ b.target := by
    have := b.map_source hcb
    rwa [hbc] at this
  have hbsymm0 : b.symm 0 = P.F.proj c := by
    have := b.left_inv hcb
    rwa [hbc] at this
  have hα0 : α 0 = 0 := by simp only [hα, hχT0, hac]
  have hαi0 : αi 0 = 0 := by simp only [hαi, hasymm0, ht0, sub_self]
  have hβ0 : β 0 = 0 := by
    have : χB 0 = P.F.proj c := by
      simp only [hχB, zero_add, hu0]
      exact (chartAt (BaseModel g n) _).left_inv (mem_chart_source _ _)
    simp only [hβ, this, hbc]
  have hαs : ContDiffAt ℝ ∞ α 0 := by
    have h1 : ContMDiffAt 𝓘(ℝ, TotalModel g n) 𝓘(ℝ, TotalModel g n) ∞
        (fun w : TotalModel g n => w + t0) 0 :=
      (contDiffAt_id.add contDiffAt_const).contMDiffAt
    have h2 : ContMDiffAt 𝓘(ℝ, TotalModel g n) 𝓘(ℝ, TotalModel g n) ∞
        (chartAt (TotalModel g n) c).symm ((fun w : TotalModel g n => w + t0) 0) := by
      simp only [zero_add]
      exact contMDiffOn_chart_symm.contMDiffAt ((chartAt _ c).open_target.mem_nhds ht0t)
    have h3 : ContMDiffAt 𝓘(ℝ, TotalModel g n) 𝓘(ℝ, ℂ × ℂ × (Fin m → ℂ)) ∞ a (χT 0) := by
      rw [hχT0]
      exact ha.contMDiffAt (a.open_source.mem_nhds hca)
    exact (h3.comp 0 (h2.comp 0 h1)).contDiffAt
  have hβs : ContDiffAt ℝ ∞ β 0 := by
    have h1 : ContMDiffAt 𝓘(ℝ, BaseModel g n) 𝓘(ℝ, BaseModel g n) ∞
        (fun w : BaseModel g n => w + u0) 0 :=
      (contDiffAt_id.add contDiffAt_const).contMDiffAt
    have h2 : ContMDiffAt 𝓘(ℝ, BaseModel g n) 𝓘(ℝ, BaseModel g n) ∞
        (chartAt (BaseModel g n) (P.F.proj c)).symm ((fun w : BaseModel g n => w + u0) 0) := by
      simp only [zero_add]
      exact contMDiffOn_chart_symm.contMDiffAt ((chartAt _ _).open_target.mem_nhds hu0t)
    have h3 : ContMDiffAt 𝓘(ℝ, BaseModel g n) 𝓘(ℝ, ℂ × (Fin m → ℂ)) ∞ b (χB 0) := by
      have : χB 0 = P.F.proj c := by
        simp only [hχB, zero_add, hu0]
        exact (chartAt (BaseModel g n) _).left_inv (mem_chart_source _ _)
      rw [this]
      exact hb.contMDiffAt (b.open_source.mem_nhds hcb)
    exact (h3.comp 0 (h2.comp 0 h1)).contDiffAt
  have hαis : ContDiffAt ℝ ∞ αi 0 := by
    have h1 : ContMDiffAt 𝓘(ℝ, ℂ × ℂ × (Fin m → ℂ)) 𝓘(ℝ, TotalModel g n) ∞ a.symm 0 :=
      has.contMDiffAt (a.open_target.mem_nhds h0at)
    have h2 : ContMDiffAt 𝓘(ℝ, TotalModel g n) 𝓘(ℝ, TotalModel g n) ∞
        (chartAt (TotalModel g n) c) (a.symm 0) := by
      rw [hasymm0]
      exact contMDiffOn_chart.contMDiffAt
        ((chartAt _ c).open_source.mem_nhds (mem_chart_source _ c))
    exact (h2.comp 0 h1).contDiffAt.sub contDiffAt_const
  have hβis : ContDiffAt ℝ ∞ βi 0 := by
    have h1 : ContMDiffAt 𝓘(ℝ, ℂ × (Fin m → ℂ)) 𝓘(ℝ, BaseModel g n) ∞ b.symm 0 :=
      hbs.contMDiffAt (b.open_target.mem_nhds h0bt)
    have h2 : ContMDiffAt 𝓘(ℝ, BaseModel g n) 𝓘(ℝ, BaseModel g n) ∞
        (chartAt (BaseModel g n) (P.F.proj c)) (b.symm 0) := by
      rw [hbsymm0]
      exact contMDiffOn_chart.contMDiffAt
        ((chartAt _ _).open_source.mem_nhds (mem_chart_source _ _))
    exact (h2.comp 0 h1).contDiffAt.sub contDiffAt_const
  have h1le : (1 : WithTop ℕ∞) ≤ ∞ := by exact_mod_cast le_top
  have h2le : (2 : WithTop ℕ∞) ≤ ∞ := WithTop.coe_le_coe.2 le_top
  have hαd := (hαs.differentiableAt h1le).hasFDerivAt
  have hαid := (hαis.differentiableAt h1le).hasFDerivAt
  have hβd := (hβs.differentiableAt h1le).hasFDerivAt
  have hβid := (hβis.differentiableAt h1le).hasFDerivAt
  set Dα := fderiv ℝ α 0 with hDα
  set Dαi := fderiv ℝ αi 0 with hDαi
  set Dβ := fderiv ℝ β 0 with hDβ
  set Dβi := fderiv ℝ βi 0 with hDβi
  -- eventual identities in the chart
  have hχTc : ContinuousAt χT 0 := by
    have h1 : ContinuousAt (fun w : TotalModel g n => w + t0) 0 :=
      (continuous_id.add continuous_const).continuousAt
    have h2 : ContinuousAt (chartAt (TotalModel g n) c).symm t0 :=
      (chartAt _ c).continuousAt_symm ht0t
    exact h2.comp_of_eq h1 (zero_add t0)
  have hev : ∀ᶠ w in 𝓝 (0 : TotalModel g n), w + t0 ∈ (chartAt (TotalModel g n) c).target ∧
      χT w ∈ a.source ∧ P.F.proj (χT w) ∈ (chartAt (BaseModel g n) (P.F.proj c)).source := by
    refine Filter.Eventually.and ?_ (Filter.Eventually.and ?_ ?_)
    · have h1 : ContinuousAt (fun w : TotalModel g n => w + t0) 0 :=
        (continuous_id.add continuous_const).continuousAt
      refine h1.preimage_mem_nhds ((chartAt _ c).open_target.mem_nhds ?_)
      simpa using ht0t
    · refine hχTc.preimage_mem_nhds (a.open_source.mem_nhds ?_)
      rwa [hχT0]
    · have h1 : ContinuousAt (fun w => P.F.proj (χT w)) 0 :=
        P.F.proj_continuous.continuousAt.comp hχTc
      refine h1.preimage_mem_nhds ((chartAt _ _).open_source.mem_nhds ?_)
      rw [hχT0]
      exact mem_chart_source _ _
  have hχBF : ∀ᶠ w in 𝓝 (0 : TotalModel g n), χB (F w) = P.F.proj (χT w) := by
    filter_upwards [hev] with w hw
    simp only [hχB, hF, sub_add_cancel]
    exact (chartAt _ _).left_inv hw.2.2
  have hmodel : ∀ᶠ w in 𝓝 (0 : TotalModel g n),
      β (F w) = ((α w).1 * (α w).2.1, (α w).2.2) := by
    filter_upwards [hev, hχBF] with w hw h
    simp only [hβ, h, hα]
    exact hid _ hw.2.1
  have hinvα : (∀ v, Dαi (Dα v) = v) ∧ (∀ v, Dα (Dαi v) = v) := by
    have e1 : ∀ᶠ w in 𝓝 (0 : TotalModel g n), αi (α w) = w := by
      filter_upwards [hev] with w hw
      have h1 := a.left_inv hw.2.1
      simp only [hαi, hα]
      rw [h1]
      simp only [hχT]
      rw [(chartAt _ c).right_inv hw.1, add_sub_cancel_right]
    have e2 : ∀ᶠ v in 𝓝 (0 : ℂ × ℂ × (Fin m → ℂ)), α (αi v) = v := by
      have h1 : ∀ᶠ v in 𝓝 (0 : ℂ × ℂ × (Fin m → ℂ)), v ∈ a.target :=
        a.open_target.mem_nhds h0at
      have h2 : ∀ᶠ v in 𝓝 (0 : ℂ × ℂ × (Fin m → ℂ)),
          a.symm v ∈ (chartAt (TotalModel g n) c).source := by
        refine (a.continuousAt_symm h0at).preimage_mem_nhds
          ((chartAt _ c).open_source.mem_nhds ?_)
        rw [hasymm0]
        exact mem_chart_source _ _
      filter_upwards [h1, h2] with v hv1 hv2
      simp only [hα, hαi, hχT, sub_add_cancel]
      rw [(chartAt _ c).left_inv hv2, a.right_inv hv1]
    constructor
    · intro v
      have d1 : HasFDerivAt (𝕜 := ℝ) (fun w => αi (α w)) (Dαi.comp Dα) 0 := by
        have : HasFDerivAt αi Dαi (α 0) := by rw [hα0]; exact hαid
        exact this.comp 0 hαd
      have d2 := (hasFDerivAt_id (𝕜 := ℝ) (0 : TotalModel g n)).congr_of_eventuallyEq e1
      exact congrArg (fun T => T v) (d1.unique d2)
    · intro v
      have d1 : HasFDerivAt (𝕜 := ℝ) (fun w => α (αi w)) (Dα.comp Dαi) 0 := by
        have : HasFDerivAt α Dα (αi 0) := by rw [hαi0]; exact hαd
        exact this.comp 0 hαid
      have d2 := (hasFDerivAt_id (𝕜 := ℝ) (0 : ℂ × ℂ × (Fin m → ℂ))).congr_of_eventuallyEq e2
      exact congrArg (fun T => T v) (d1.unique d2)
  have hinvβ : ∀ v, Dβi (Dβ v) = v := by
    have e1 : ∀ᶠ t in 𝓝 (0 : BaseModel g n), βi (β t) = t := by
      have h1 : ContinuousAt (fun t : BaseModel g n => t + u0) 0 :=
        (continuous_id.add continuous_const).continuousAt
      have h2 : ∀ᶠ t in 𝓝 (0 : BaseModel g n),
          t + u0 ∈ (chartAt (BaseModel g n) (P.F.proj c)).target := by
        refine h1.preimage_mem_nhds ((chartAt _ _).open_target.mem_nhds ?_)
        simpa using hu0t
      have h3 : ContinuousAt χB 0 := by
        have h4 : ContinuousAt (chartAt (BaseModel g n) (P.F.proj c)).symm u0 :=
          (chartAt _ _).continuousAt_symm hu0t
        exact h4.comp_of_eq h1 (zero_add u0)
      have h5 : ∀ᶠ t in 𝓝 (0 : BaseModel g n), χB t ∈ b.source := by
        refine h3.preimage_mem_nhds (b.open_source.mem_nhds ?_)
        have : χB 0 = P.F.proj c := by
          simp only [hχB, zero_add, hu0]
          exact (chartAt (BaseModel g n) _).left_inv (mem_chart_source _ _)
        rwa [this]
      filter_upwards [h2, h5] with t ht1 ht2
      have h1 := b.left_inv ht2
      simp only [hβi, hβ]
      rw [h1]
      simp only [hχB]
      rw [(chartAt _ _).right_inv ht1, add_sub_cancel_right]
    intro v
    have d1 : HasFDerivAt (𝕜 := ℝ) (fun t => βi (β t)) (Dβi.comp Dβ) 0 := by
      have : HasFDerivAt βi Dβi (β 0) := by rw [hβ0]; exact hβid
      exact this.comp 0 hβd
    have d2 := (hasFDerivAt_id (𝕜 := ℝ) (0 : BaseModel g n)).congr_of_eventuallyEq e1
    exact congrArg (fun T => T v) (d1.unique d2)
  -- the holomorphic derivative
  set Ac : TotalModel g n →L[ℂ] BaseModel g n := fderiv ℂ F 0 with hAc
  have hFd : HasFDerivAt F Ac 0 := hFa.differentiableAt.hasFDerivAt
  have hfirst : ∀ v, Dβ (Ac v) = (0, (Dα v).2.2) := by
    intro v
    have d1 : HasFDerivAt (𝕜 := ℝ) (fun w => β (F w)) (Dβ.comp (Ac.restrictScalars ℝ)) 0 := by
      have : HasFDerivAt β Dβ (F 0) := by rw [hF0]; exact hβd
      exact this.comp 0 (hasFDerivAt_complex_to_real hFd)
    set p1 : ℂ × ℂ × (Fin m → ℂ) →L[ℝ] ℂ := ContinuousLinearMap.fst ℝ ℂ (ℂ × (Fin m → ℂ))
    set p2 : ℂ × ℂ × (Fin m → ℂ) →L[ℝ] ℂ :=
      (ContinuousLinearMap.fst ℝ ℂ (Fin m → ℂ)).comp
        (ContinuousLinearMap.snd ℝ ℂ (ℂ × (Fin m → ℂ)))
    set p3 : ℂ × ℂ × (Fin m → ℂ) →L[ℝ] (Fin m → ℂ) :=
      (ContinuousLinearMap.snd ℝ ℂ (Fin m → ℂ)).comp
        (ContinuousLinearMap.snd ℝ ℂ (ℂ × (Fin m → ℂ)))
    have q1 : HasFDerivAt (𝕜 := ℝ) (fun w => (α w).1) (p1.comp Dα) 0 :=
      p1.hasFDerivAt.comp 0 hαd
    have q2 : HasFDerivAt (𝕜 := ℝ) (fun w => (α w).2.1) (p2.comp Dα) 0 :=
      p2.hasFDerivAt.comp 0 hαd
    have q3 : HasFDerivAt (𝕜 := ℝ) (fun w => (α w).2.2) (p3.comp Dα) 0 :=
      p3.hasFDerivAt.comp 0 hαd
    have d2 := ((q1.mul q2).prod q3).congr_of_eventuallyEq hmodel
    have U := congrArg (fun T => T v) (d1.unique d2)
    have z1 : (α 0).1 = 0 := by rw [hα0]; rfl
    have z2 : (α 0).2.1 = 0 := by rw [hα0]; rfl
    refine U.trans (Prod.ext ?_ rfl)
    change (α 0).1 * (Dα v).2.1 + (α 0).2.1 * (Dα v).1 = 0
    rw [z1, z2, zero_mul, zero_mul, add_zero]
  have hDβ0 : ∀ v, Dβ v = 0 → v = 0 := by
    intro v hv
    have := hinvβ v
    rw [hv, map_zero] at this
    exact this.symm
  have hkerα : ∀ v, Ac v = 0 ↔ (Dα v).2.2 = 0 := by
    intro v
    constructor
    · intro h
      have := hfirst v
      rw [h, map_zero] at this
      exact (congrArg Prod.snd this).symm
    · intro h
      refine hDβ0 _ ?_
      rw [hfirst, h]
      rfl
  have hker : Module.finrank ℂ (LinearMap.ker (Ac : TotalModel g n →ₗ[ℂ] BaseModel g n)) = 2 := by
    set K := LinearMap.ker (Ac : TotalModel g n →ₗ[ℂ] BaseModel g n) with hK
    have hmem : ∀ x y : ℂ, Dαi (x, y, 0) ∈ K := by
      intro x y
      refine LinearMap.mem_ker.2 ((hkerα _).2 ?_)
      rw [hinvα.2]
    let fwd : K →ₗ[ℝ] ℂ × ℂ :=
      { toFun := fun v => ((Dα v).1, (Dα v).2.1)
        map_add' := fun v w => by simp
        map_smul' := fun r v => by
          change ((Dα (r • (v : TotalModel g n))).1, (Dα (r • (v : TotalModel g n))).2.1) = _
          rw [map_smul]
          rfl }
    have hinj : Function.Injective fwd := by
      intro v w h
      have hv := (hkerα v.1).1 (LinearMap.mem_ker.1 v.2)
      have hw := (hkerα w.1).1 (LinearMap.mem_ker.1 w.2)
      have h'' : ((Dα v).1, (Dα v).2.1) = ((Dα w).1, (Dα w).2.1) := h
      obtain ⟨c1, c2⟩ := Prod.mk.inj h''
      have h' : Dα v = Dα w := by
        refine Prod.ext c1 (Prod.ext c2 ?_)
        rw [hv, hw]
      apply Subtype.ext
      rw [← hinvα.1 v, ← hinvα.1 w, h']
    have hsurj : Function.Surjective fwd := by
      intro q
      refine ⟨⟨Dαi (q.1, q.2, 0), hmem _ _⟩, ?_⟩
      change ((Dα (Dαi _)).1, (Dα (Dαi _)).2.1) = q
      rw [hinvα.2]
    have h4 : Module.finrank ℝ K = 4 := by
      rw [LinearEquiv.finrank_eq (LinearEquiv.ofBijective fwd ⟨hinj, hsurj⟩),
        Module.finrank_prod, Complex.finrank_real_complex]
    have := finrank_real_of_complex K
    omega
  have hdim : d = m + 1 := by
    let e : TotalModel g n ≃ₗ[ℝ] ℂ × ℂ × (Fin m → ℂ) :=
      { Dα.toLinearMap with
        invFun := Dαi
        left_inv := hinvα.1
        right_inv := hinvα.2 }
    have h1 := e.finrank_eq
    rw [finrank_real_of_complex, finrank_real_of_complex, Module.finrank_fin_fun,
      Module.finrank_prod, Module.finrank_prod, Module.finrank_self,
      Module.finrank_fin_fun] at h1
    omega
  -- adapted linear coordinates
  have hdT : d + 1 = m + 2 := by omega
  set ιT : (Fin (m+2) → ℂ) ≃ₗ[ℂ] TotalModel g n :=
    LinearEquiv.funCongrLeft ℂ ℂ (finCongr hdT) with hιT
  set ιB : BaseModel g n ≃ₗ[ℂ] (Fin (m+1) → ℂ) :=
    LinearEquiv.funCongrLeft ℂ ℂ (finCongr hdim.symm) with hιB
  set A0 : (Fin (m+2) → ℂ) →ₗ[ℂ] (Fin (m+1) → ℂ) :=
    ιB.toLinearMap ∘ₗ (Ac : TotalModel g n →ₗ[ℂ] BaseModel g n) ∘ₗ ιT.toLinearMap with hA0
  have hA0v : ∀ v, A0 v = 0 ↔ Ac (ιT v) = 0 := by
    intro v
    change ιB (Ac (ιT v)) = 0 ↔ _
    exact ιB.map_eq_zero_iff
  have hker0 : Module.finrank ℂ (LinearMap.ker A0) = 2 := by
    have : LinearMap.ker A0 = (LinearMap.ker (Ac : TotalModel g n →ₗ[ℂ] BaseModel g n)).map
        (ιT.symm : TotalModel g n →ₗ[ℂ] (Fin (m+2) → ℂ)) := by
      ext v
      rw [Submodule.mem_map_equiv, LinearMap.mem_ker, LinearEquiv.symm_symm, LinearMap.mem_ker]
      exact hA0v v
    rw [this, LinearEquiv.finrank_map_eq, hker]
  obtain ⟨M0, L0, p1, p2, p3⟩ := exists_adapted A0 hker0
  set M : TotalModel g n ≃L[ℂ] Dom m := (ιT.symm.trans M0).toContinuousLinearEquiv with hM
  set L : BaseModel g n ≃L[ℂ] (ℂ × (Fin m → ℂ)) := (ιB.trans L0).toContinuousLinearEquiv with hL
  have hLA : ∀ v, L (Ac v) = (0, (M v).2) := by
    intro v
    have := p1 (ιT.symm v)
    have h' : A0 (ιT.symm v) = ιB (Ac v) := by
      change ιB (Ac (ιT (ιT.symm v))) = _
      rw [ιT.apply_symm_apply]
    rw [h'] at this
    exact this
  have hMsymm : ∀ k : ℂ × ℂ, Ac (M.symm (k, 0)) = 0 := fun k => (hA0v _).1 (p2 k)
  have hM2 : ∀ v, Ac v = 0 → (M v).2 = 0 := by
    intro v hv
    refine p3 (ιT.symm v) ((hA0v _).2 ?_)
    rw [ιT.apply_symm_apply]
    exact hv
  -- first coordinate change
  set Φ : TotalModel g n → Dom m := fun w => ((M w).1, (L (F w)).2) with hΦ
  have hΦa : AnalyticAt ℂ Φ 0 := by
    refine AnalyticAt.prod ?_ ?_
    · exact analyticAt_fst.comp ((M : TotalModel g n →L[ℂ] Dom m).analyticAt 0)
    · exact analyticAt_snd.comp
        (((L : BaseModel g n →L[ℂ] (ℂ × (Fin m → ℂ))).analyticAt _).comp hFa)
  have hΦd : HasFDerivAt Φ (M : TotalModel g n →L[ℂ] Dom m) 0 := by
    have d1 : HasFDerivAt (fun w => (M w).1)
        ((ContinuousLinearMap.fst ℂ (ℂ × ℂ) (Fin m → ℂ)).comp
          (M : TotalModel g n →L[ℂ] Dom m)) 0 :=
      ((ContinuousLinearMap.fst ℂ (ℂ × ℂ) (Fin m → ℂ)).comp
        (M : TotalModel g n →L[ℂ] Dom m)).hasFDerivAt
    have d2 : HasFDerivAt (fun w => (L (F w)).2)
        ((ContinuousLinearMap.snd ℂ ℂ (Fin m → ℂ)).comp
          ((L : BaseModel g n →L[ℂ] (ℂ × (Fin m → ℂ))).comp Ac)) 0 :=
      (ContinuousLinearMap.snd ℂ ℂ (Fin m → ℂ)).hasFDerivAt.comp 0
        ((L : BaseModel g n →L[ℂ] (ℂ × (Fin m → ℂ))).hasFDerivAt.comp 0 hFd)
    have := d1.prod d2
    refine this.congr_fderiv ?_
    refine ContinuousLinearMap.ext fun v => Prod.ext rfl ?_
    change (L (Ac v)).2 = (M v).2
    rw [hLA]
  obtain ⟨e1, he1s, he1c, he1b⟩ := exists_biholo hΦa M hΦd
  have hΦ0 : Φ 0 = 0 := by
    simp only [hΦ, hF0, map_zero, Prod.fst_zero, Prod.snd_zero, Prod.mk_zero_zero]
  have he10 : e1 0 = 0 := by rw [he1c]; exact hΦ0
  have h0t1 : (0 : Dom m) ∈ e1.target := by
    have := e1.map_source he1s
    rwa [he10] at this
  have he1s0 : e1.symm 0 = 0 := by
    have := e1.left_inv he1s
    rwa [he10] at this
  set h : Dom m → ℂ := fun p => (L (F (e1.symm p))).1 with hh
  have hha : AnalyticAt ℂ h 0 := by
    have h1 : AnalyticAt ℂ e1.symm 0 := he1b.inv 0 h0t1
    have h2 : AnalyticAt ℂ F (e1.symm 0) := by rw [he1s0]; exact hFa
    exact analyticAt_fst.comp
      (((L : BaseModel g n →L[ℂ] (ℂ × (Fin m → ℂ))).analyticAt _).comp (h2.comp h1))
  have he1sd : HasFDerivAt e1.symm (M.symm : Dom m →L[ℂ] TotalModel g n) 0 := by
    refine e1.hasFDerivAt_symm (f' := M) h0t1 ?_
    rw [he1s0, he1c]
    exact hΦd
  have hhd : fderiv ℂ h 0 = 0 := by
    have h2 : HasFDerivAt F Ac (e1.symm 0) := by rw [he1s0]; exact hFd
    have d := (ContinuousLinearMap.fst ℂ ℂ (Fin m → ℂ)).hasFDerivAt.comp 0
      ((L : BaseModel g n →L[ℂ] (ℂ × (Fin m → ℂ))).hasFDerivAt.comp 0 (h2.comp 0 he1sd))
    refine d.fderiv.trans (ContinuousLinearMap.ext fun v => ?_)
    change (L (Ac (M.symm v))).1 = 0
    rw [hLA]
  -- nondegeneracy of the fibre Hessian
  set i1 : (ℂ × ℂ) →L[ℂ] Dom m := ContinuousLinearMap.inl ℂ (ℂ × ℂ) (Fin m → ℂ) with hi1
  set h0 : ℂ × ℂ → ℂ := fun z => h (z, 0) with hh0
  have hnd : ∀ k : ℂ × ℂ, (∀ k', fderiv ℂ (fderiv ℂ h0) 0 k k' = 0) → k = 0 := by
    set ψ : ℂ × ℂ → TotalModel g n := fun z => e1.symm (i1 z) with hψ
    set j1 : ℂ →L[ℂ] BaseModel g n :=
      (L.symm : (ℂ × (Fin m → ℂ)) →L[ℂ] BaseModel g n).comp
        (ContinuousLinearMap.inl ℂ ℂ (Fin m → ℂ)) with hj1
    set δ : ℂ → ℂ := fun t => (β (j1 t)).1 with hδ
    set γ1 : ℂ × ℂ → ℂ := fun z => (α (ψ z)).1 with hγ1
    set γ2 : ℂ × ℂ → ℂ := fun z => (α (ψ z)).2.1 with hγ2
    have hψ0 : ψ 0 = 0 := by simp only [hψ, map_zero, he1s0]
    have hψd : HasFDerivAt ψ ((M.symm : Dom m →L[ℂ] TotalModel g n).comp i1) 0 := by
      have : HasFDerivAt e1.symm (M.symm : Dom m →L[ℂ] TotalModel g n) (i1 0) := by
        rw [map_zero]; exact he1sd
      exact this.comp 0 i1.hasFDerivAt
    have hψa : AnalyticAt ℂ ψ 0 := by
      have : AnalyticAt ℂ e1.symm (i1 0) := by rw [map_zero]; exact he1b.inv 0 h0t1
      exact this.comp (i1.analyticAt 0)
    have hψs : ContDiffAt ℝ 2 ψ 0 := (hψa.contDiffAt.restrict_scalars ℝ)
    have h0a : AnalyticAt ℂ h0 0 := by
      have : AnalyticAt ℂ h (i1 0) := by rw [map_zero]; exact hha
      exact this.comp (i1.analyticAt 0)
    have h00 : h0 0 = 0 := by
      change (L (F (e1.symm 0))).1 = 0
      rw [he1s0, hF0, map_zero]
      rfl
    have h0d : fderiv ℂ h0 0 = 0 := by
      have : HasFDerivAt h (fderiv ℂ h 0) (i1 0) := by
        rw [map_zero]; exact hha.differentiableAt.hasFDerivAt
      have d := this.comp 0 i1.hasFDerivAt
      refine d.fderiv.trans ?_
      rw [hhd, ContinuousLinearMap.zero_comp]
    have hδs : ContDiffAt ℝ 2 δ 0 := by
      have h1 : ContDiffAt ℝ ∞ β (j1 0) := by rw [map_zero]; exact hβs
      have h2 : ContDiffAt ℝ ∞ (fun t : ℂ => j1 t) 0 := (j1.restrictScalars ℝ).contDiff.contDiffAt
      exact ((h1.comp 0 h2).fst).of_le h2le
    have hαψ : ContDiffAt ℝ 2 (fun z => α (ψ z)) 0 := by
      have h1 : ContDiffAt ℝ 2 α (ψ 0) := by rw [hψ0]; exact hαs.of_le h2le
      exact h1.comp 0 hψs
    have h1s : ContDiffAt ℝ 2 γ1 0 := hαψ.fst
    have h2s : ContDiffAt ℝ 2 γ2 0 := hαψ.snd.fst
    have h10 : γ1 0 = 0 := by simp only [hγ1, hψ0, hα0, Prod.fst_zero]
    have h20 : γ2 0 = 0 := by simp only [hγ2, hψ0, hα0, Prod.snd_zero, Prod.fst_zero]
    have heq : ∀ᶠ z in 𝓝 0, δ (h0 z) = γ1 z * γ2 z := by
      have hψc : Tendsto ψ (𝓝 0) (𝓝 0) := by
        have := hψa.continuousAt.tendsto
        rwa [hψ0] at this
      have htg : ∀ᶠ z in 𝓝 (0 : ℂ × ℂ), i1 z ∈ e1.target := by
        refine i1.continuous.continuousAt.preimage_mem_nhds (e1.open_target.mem_nhds ?_)
        rwa [map_zero]
      filter_upwards [hψc.eventually hmodel, htg] with z hz hz'
      have h1 := e1.right_inv hz'
      rw [he1c] at h1
      have h2 : (L (F (ψ z))).2 = 0 := congrArg Prod.snd h1
      have h3 : L (F (ψ z)) = (h0 z, 0) := Prod.ext rfl h2
      have h4 : F (ψ z) = j1 (h0 z) := by
        apply L.injective
        rw [h3]
        change (h0 z, (0 : Fin m → ℂ)) = L (L.symm (h0 z, 0))
        rw [L.apply_symm_apply]
      have h5 := congrArg Prod.fst hz
      rw [h4] at h5
      exact h5
    -- the derivative of the smooth coordinates on the kernel
    have hαψd : HasFDerivAt (𝕜 := ℝ) (fun z => α (ψ z))
        (Dα.comp (((M.symm : Dom m →L[ℂ] TotalModel g n).comp i1).restrictScalars ℝ)) 0 := by
      have : HasFDerivAt α Dα (ψ 0) := by rw [hψ0]; exact hαd
      exact this.comp 0 (hasFDerivAt_complex_to_real hψd)
    have hd1 : ∀ k, fderiv ℝ γ1 0 k = (Dα (M.symm (k, 0))).1 := by
      intro k
      have d := (ContinuousLinearMap.fst ℝ ℂ (ℂ × (Fin m → ℂ))).hasFDerivAt.comp 0 hαψd
      exact congrArg (fun T => T k) d.fderiv
    have hd2 : ∀ k, fderiv ℝ γ2 0 k = (Dα (M.symm (k, 0))).2.1 := by
      intro k
      have d := ((ContinuousLinearMap.fst ℝ ℂ (Fin m → ℂ)).comp
        (ContinuousLinearMap.snd ℝ ℂ (ℂ × (Fin m → ℂ)))).hasFDerivAt.comp 0 hαψd
      exact congrArg (fun T => T k) d.fderiv
    have hsurj : ∀ x y : ℂ, ∃ k, fderiv ℝ γ1 0 k = x ∧ fderiv ℝ γ2 0 k = y := by
      intro x y
      set v := Dαi (x, y, 0) with hv
      have hAv : Ac v = 0 := (hkerα v).2 (by rw [hv, hinvα.2])
      refine ⟨(M v).1, ?_⟩
      have : M.symm ((M v).1, 0) = v := by
        have h2 : M v = ((M v).1, 0) := Prod.ext rfl (hM2 v hAv)
        rw [← h2, M.symm_apply_apply]
      rw [hd1, hd2, this, hv, hinvα.2]
      exact ⟨rfl, rfl⟩
    have hinj : ∀ k, fderiv ℝ γ1 0 k = 0 → fderiv ℝ γ2 0 k = 0 → k = 0 := by
      intro k a1 a2
      rw [hd1] at a1
      rw [hd2] at a2
      have h3 := (hkerα _).1 (hMsymm k)
      have h4 : Dα (M.symm (k, 0)) = 0 := Prod.ext a1 (Prod.ext a2 h3)
      have h5 : M.symm (k, (0 : Fin m → ℂ)) = 0 := by
        rw [← hinvα.1 (M.symm (k, 0)), h4, map_zero]
      have h6 := congrArg M h5
      rw [M.apply_symm_apply, map_zero] at h6
      exact congrArg Prod.fst h6
    exact fun k hk => hessian_nondegenerate h0a h00 h0d hδs h1s h2s h10 h20 heq hsurj hinj k hk
  obtain ⟨r, e2, hra, he2s, he20, he2b, he2⟩ := core_normal_form h hha hhd hnd
  -- base coordinate
  set sh : (ℂ × (Fin m → ℂ)) → (ℂ × (Fin m → ℂ)) := fun q => (q.1 - r q.2, q.2) with hsh
  have hrs : AnalyticAt ℂ (fun q : ℂ × (Fin m → ℂ) => r q.2) 0 := by
    have : AnalyticAt ℂ r ((0 : ℂ × (Fin m → ℂ)).2) := hra
    exact this.comp analyticAt_snd
  have hsha : AnalyticAt ℂ sh 0 := (analyticAt_fst.sub hrs).prod analyticAt_snd
  have hr0 : r 0 = 0 := by
    have h1 := he2.self_of_nhds
    have h2 : h 0 = 0 := by
      change (L (F (e1.symm 0))).1 = 0
      rw [he1s0, hF0, map_zero]
      rfl
    have h3 := h1.2
    rw [he20, h2] at h3
    simpa using h3.symm
  obtain ⟨es, hess, hesc, hesb⟩ : ∃ es : PartialHomeomorph (ℂ × (Fin m → ℂ)) (ℂ × (Fin m → ℂ)),
      (0 : ℂ × (Fin m → ℂ)) ∈ es.source ∧ (es : (ℂ × (Fin m → ℂ)) → (ℂ × (Fin m → ℂ))) = sh ∧
      IsBiholo es := by
    set R := fderiv ℂ (fun q : ℂ × (Fin m → ℂ) => r q.2) 0 with hR
    refine exists_biholo_endo hsha
      ((ContinuousLinearMap.fst ℂ ℂ (Fin m → ℂ) - R).prod
        (ContinuousLinearMap.snd ℂ ℂ (Fin m → ℂ)))
      ((hasFDerivAt_fst.sub hrs.differentiableAt.hasFDerivAt).prod hasFDerivAt_snd) ?_
    intro v hv
    have h2 : v.2 = 0 := congrArg Prod.snd hv
    have h1 : v.1 - R v = 0 := congrArg Prod.fst hv
    have hRv : R v = 0 := by
      have hline : (fun t : ℂ => (fun q : ℂ × (Fin m → ℂ) => r q.2) (0 + t • v))
          = fun _ => r 0 := by
        funext t
        simp [h2]
      have d := hrs.differentiableAt.hasFDerivAt.hasLineDerivAt v
      have h0' : HasLineDerivAt ℂ (fun q : ℂ × (Fin m → ℂ) => r q.2) 0 0 v := by
        unfold HasLineDerivAt
        rw [hline]
        exact hasDerivAt_const _ _
      exact d.unique h0'
    rw [hRv, sub_zero] at h1
    exact Prod.ext h1 h2
  -- assembly
  set assoc : Dom m ≃L[ℂ] (ℂ × ℂ × (Fin m → ℂ)) :=
    (LinearEquiv.prodAssoc ℂ ℂ ℂ (Fin m → ℂ)).toContinuousLinearEquiv with hassoc
  set trT := (Homeomorph.addRight (-t0)).toPartialHomeomorph with htrT
  set trB := (Homeomorph.addRight (-u0)).toPartialHomeomorph with htrB
  set aM : PartialHomeomorph (TotalModel g n) (ℂ × ℂ × (Fin m → ℂ)) :=
    ((trT.trans e1).trans e2).trans assoc.toHomeomorph.toPartialHomeomorph with haM
  set bM : PartialHomeomorph (BaseModel g n) (ℂ × (Fin m → ℂ)) :=
    (trB.trans L.toHomeomorph.toPartialHomeomorph).trans es with hbM
  have haMb : IsBiholo aM :=
    (((isBiholo_addRight (-t0)).trans he1b).trans he2b).trans (isBiholo_cle assoc)
  have hbMb : IsBiholo bM := ((isBiholo_addRight (-u0)).trans (isBiholo_cle L)).trans hesb
  set a0 := (chartAt (TotalModel g n) c).trans aM with ha0
  set b0 := (chartAt (BaseModel g n) (P.F.proj c)).trans bM with hb0
  have haMap : ∀ w, aM w = assoc (e2 (e1 (w - t0))) := fun w => by
    change assoc (e2 (e1 (w + -t0))) = _
    rw [← sub_eq_add_neg]
  have hbMap : ∀ t, bM t = sh (L (t - u0)) := fun t => by
    change es (L (t + -u0)) = _
    rw [← sub_eq_add_neg, hesc]
  have hcb0 : P.F.proj c ∈ b0.source := by
    refine ⟨mem_chart_source _ _, ?_⟩
    change chartAt (BaseModel g n) (P.F.proj c) (P.F.proj c) ∈ bM.source
    refine ⟨⟨trivial, trivial⟩, ?_⟩
    change L (u0 + -u0) ∈ es.source
    rw [add_neg_cancel, map_zero]
    exact hess
  have hca0 : c ∈ a0.source := by
    refine ⟨mem_chart_source _ _, ?_⟩
    change t0 ∈ aM.source
    refine ⟨⟨⟨trivial, ?_⟩, ?_⟩, trivial⟩
    · change t0 + -t0 ∈ e1.source
      rw [add_neg_cancel]
      exact he1s
    · change e1 (t0 + -t0) ∈ e2.source
      rw [add_neg_cancel, he10]
      exact he2s
  have ha0c : a0 c = 0 := by
    change aM t0 = 0
    rw [haMap, sub_self, he10, he20, map_zero]
  have hgood : ∀ᶠ y in 𝓝 c, P.F.proj y ∈ b0.source ∧
      (y ∈ a0.source → b0 (P.F.proj y) = ((a0 y).1 * (a0 y).2.1, (a0 y).2.2)) := by
    have hproj : ∀ᶠ y in 𝓝 c, P.F.proj y ∈ b0.source :=
      P.F.proj_continuous.continuousAt.preimage_mem_nhds (b0.open_source.mem_nhds hcb0)
    have hT : ∀ᶠ y in 𝓝 c, y ∈ (chartAt (TotalModel g n) c).source :=
      (chartAt _ c).open_source.mem_nhds (mem_chart_source _ c)
    have hB : ∀ᶠ y in 𝓝 c, P.F.proj y ∈ (chartAt (BaseModel g n) (P.F.proj c)).source :=
      P.F.proj_continuous.continuousAt.preimage_mem_nhds
        ((chartAt _ _).open_source.mem_nhds (mem_chart_source _ _))
    set τ : P.T → TotalModel g n := fun y => chartAt (TotalModel g n) c y - t0 with hτ
    have hτc : Tendsto τ (𝓝 c) (𝓝 0) := by
      have h1 : ContinuousAt τ c :=
        ((chartAt _ c).continuousAt (mem_chart_source _ c)).sub continuousAt_const
      have h2 : τ c = 0 := sub_self _
      have := h1.tendsto
      rwa [h2] at this
    have h1c : Tendsto (fun y => e1 (τ y)) (𝓝 c) (𝓝 0) := by
      have h1 : Tendsto e1 (𝓝 0) (𝓝 0) := by
        have := (e1.continuousAt he1s).tendsto
        rwa [he10] at this
      exact h1.comp hτc
    filter_upwards [hproj, hT, hB, h1c.eventually he2] with y y1 y2 y3 y4
    refine ⟨y1, fun hy => ?_⟩
    have hw : τ y ∈ e1.source := by
      have h1 : chartAt (TotalModel g n) c y ∈ aM.source := hy.2
      have h2 := h1.1.1.2
      change chartAt (TotalModel g n) c y + -t0 ∈ e1.source at h2
      rwa [← sub_eq_add_neg] at h2
    set p := e1 (τ y) with hp
    have hFy : F (τ y) = chartAt (BaseModel g n) (P.F.proj c) (P.F.proj y) - u0 := by
      have : χT (τ y) = y := by
        simp only [hχT, hτ, sub_add_cancel]
        exact (chartAt _ c).left_inv y2
      simp only [hF, this]
    have hLF : L (F (τ y)) = (h p, p.2) := by
      have hpF : e1.symm p = τ y := e1.left_inv hw
      refine Prod.ext ?_ ?_
      · change _ = (L (F (e1.symm p))).1
        rw [hpF]
      · change _ = (e1 (τ y)).2
        rw [he1c]
    have hay : a0 y = assoc (e2 p) := haMap _
    have hby : b0 (P.F.proj y) = sh (L (F (τ y))) := by
      change bM (chartAt (BaseModel g n) (P.F.proj c) (P.F.proj y)) = _
      rw [hbMap, hFy]
    rw [hby, hLF, hay]
    refine Prod.ext ?_ ?_
    · change h p - r p.2 = (e2 p).1.1 * (e2 p).1.2
      rw [y4.2]
      ring
    · exact y4.1.symm
  obtain ⟨U, hUgood, hUo, hcU⟩ := eventually_nhds_iff.1 hgood
  have Ha := chart_trans_biholo c aM haMb U hUo
  have Hb := chart_trans_biholo (P.F.proj c) bM hbMb Set.univ isOpen_univ
  refine ⟨m, a0.restrOpen U hUo, b0.restrOpen Set.univ isOpen_univ, ⟨hca0, hcU⟩, ha0c,
    fun y hy => ⟨(hUgood y hy.2).1, trivial⟩, Ha.1, Ha.2, Hb.1, Hb.2,
    fun y hy => (hUgood y hy.2).2 hy.1⟩

end Main

end ImplicitAtlas.Full.DM.Impl.Deformation
end
