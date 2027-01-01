import Mathlib
import ImplicitAtlas.Specs.Full.GW.AtlasFamilyResidualNeckRem

/-!
# Smooth Parametric Taylor Operators `Bcoord` and `Hcoord` (`TaylorOp`)

Provides:
1. `contDiffOn_intervalIntegral_zero_one`: `ContDiffOn ℝ ∞` for `x ↦ ∫ t in (0:ℝ)..1, G (x, t)`
   between finite-dimensional real normed spaces.
2. `taylor_rem_integral`: 1D Taylor integral remainder `g 1 - g 0 - deriv g 0 = ∫₀¹ (1 - t) g''(t) dt`.
3. Coordinate equivalences `jetBaseEquiv`, `jetFieldEquiv`, `farWEquiv`.
4. Smooth scalar kernels `Bcoord` and `Hcoord` giving:
   - Globally on `K j × closedBall 0 ρ₁ × closedBall 0 ρ₁`:
     `remOp (Ψ j) xb U V i = ∑ α β, Bcoord ... * V_α * V_β`.
   - Near `xb = 0` (when `remOp (Ψ j) 0 (c_u, 0) (c_v, 0) = 0`):
     the 4-term vanishing-subtracted decomposition using `Hcoord` and `Bcoord`.
-/

noncomputable section

open ImplicitAtlas.Full ImplicitAtlas.Full.GW ImplicitAtlas.Full.GW.AtlasFamily
open ImplicitAtlas.Full.GW.AtlasFamilyNeck ImplicitAtlas.Full.GW.AtlasFamilyResidualNeckRem
open ImplicitAtlas.Full.AN ImplicitAtlas.Full.EL
open Set MeasureTheory Filter
open scoped Topology ContDiff Classical BigOperators

namespace ImplicitAtlas.Impl.Full.GW.AtlasRegularity.GeometricFamily.Residual.Diff.Neck.Rem.Sobolev

set_option maxHeartbeats 2400000
set_option synthInstance.maxHeartbeats 80000
set_option maxRecDepth 4000

/-! ### 1. Parametric interval integrals and 1D Taylor integral remainder -/

private lemma contDiffOn_intervalIntegral_zero_one_nat
    (n : ℕ) :
    ∀ {E F : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
      [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
      {W : Set (E × ℝ)} (_hW : IsOpen W)
      {G : E × ℝ → F} (_hG : ContDiffOn ℝ ∞ G W)
      {S : Set E} (_hS : IsOpen S) (_hSW : S ×ˢ Icc (0 : ℝ) 1 ⊆ W),
      ContDiffOn ℝ (n : WithTop ℕ∞) (fun x => ∫ t in (0 : ℝ)..1, G (x, t)) S := by
  induction n with
  | zero =>
    intro E F _ _ _ _ _ _ W hW G hG S hS hSW
    rw [Nat.cast_zero, contDiffOn_zero]
    intro x₀ hx₀
    obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.mp hS x₀ hx₀
    let r := ε / 2
    have hr : 0 < r := half_pos hε
    have hcb : Metric.closedBall x₀ r ⊆ S :=
      (Metric.closedBall_subset_ball (half_lt_self hε)).trans hball
    have hK_cpt : IsCompact (Metric.closedBall x₀ r ×ˢ Icc (0 : ℝ) 1) :=
      (isCompact_closedBall x₀ r).prod isCompact_Icc
    have hK_sub : Metric.closedBall x₀ r ×ˢ Icc (0 : ℝ) 1 ⊆ W :=
      (Set.prod_mono_left hcb).trans hSW
    obtain ⟨M, hM⟩ := hK_cpt.exists_bound_of_continuousOn (hG.continuousOn.mono hK_sub)
    let μ : Measure ℝ := volume.restrict (Ioc (0 : ℝ) 1)
    have hcont_Ioc : ContinuousOn (fun x => ∫ t, G (x, t) ∂μ) (Metric.closedBall x₀ r) := by
      refine continuousOn_of_dominated (bound := fun _ => max M 0) ?_ ?_ ?_ ?_
      · intro x hx
        have hxc : ContinuousOn (fun t => G (x, t)) (Icc (0 : ℝ) 1) :=
          hG.continuousOn.comp (continuousOn_const.prod continuousOn_id)
            (fun t ht => hK_sub ⟨hx, ht⟩)
        exact (hxc.mono Ioc_subset_Icc_self).aestronglyMeasurable measurableSet_Ioc
      · intro x hx
        filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht
        exact (hM (x, t) ⟨hx, Ioc_subset_Icc_self ht⟩).trans (le_max_left _ _)
      · exact integrableOn_const.mpr (Or.inr (by simp))
      · filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht
        intro x hx
        exact (hG.continuousOn.comp (continuousOn_id.prod continuousOn_const)
          (fun y hy => hK_sub ⟨hy, Ioc_subset_Icc_self ht⟩)) x hx
    have heq : (fun x => ∫ t in (0 : ℝ)..1, G (x, t)) = fun x => ∫ t, G (x, t) ∂μ := by
      funext x; exact intervalIntegral.integral_of_le zero_le_one
    rw [heq]
    exact (hcont_Ioc.continuousAt (Metric.closedBall_mem_nhds x₀ hr)).continuousWithinAt
  | succ n ih =>
    intro E F _ _ _ _ _ _ W hW G hG S hS hSW
    have hG1 : ContDiffOn ℝ ∞
        (fun p : E × ℝ => (fderiv ℝ G p).comp (ContinuousLinearMap.inl ℝ E ℝ)) W := by
      let L : ((E × ℝ) →L[ℝ] F) →L[ℝ] (E →L[ℝ] F) :=
        ContinuousLinearMap.compL ℝ E (E × ℝ) F |>.flip (ContinuousLinearMap.inl ℝ E ℝ)
      exact L.contDiff.comp_contDiffOn (hG.fderiv_of_isOpen hW (by simp))
    let G₁ : E × ℝ → E →L[ℝ] F := fun p => (fderiv ℝ G p).comp (ContinuousLinearMap.inl ℝ E ℝ)
    let f' : E → E →L[ℝ] F := fun x => ∫ t in (0 : ℝ)..1, G₁ (x, t)
    have hf'_cd : ContDiffOn ℝ (n : WithTop ℕ∞) f' S :=
      ih (F := E →L[ℝ] F) (G := G₁) hW hG1 hS hSW
    have hhasFDeriv : ∀ x₀ ∈ S, HasFDerivAt (fun x => ∫ t in (0 : ℝ)..1, G (x, t)) (f' x₀) x₀ := by
      intro x₀ hx₀
      obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.mp hS x₀ hx₀
      let r := ε / 2
      have hr : 0 < r := half_pos hε
      have hcb : Metric.closedBall x₀ r ⊆ S :=
        (Metric.closedBall_subset_ball (half_lt_self hε)).trans hball
      have hK_cpt : IsCompact (Metric.closedBall x₀ r ×ˢ Icc (0 : ℝ) 1) :=
        (isCompact_closedBall x₀ r).prod isCompact_Icc
      have hK_sub : Metric.closedBall x₀ r ×ˢ Icc (0 : ℝ) 1 ⊆ W :=
        (Set.prod_mono_left hcb).trans hSW
      obtain ⟨M, hM⟩ := hK_cpt.exists_bound_of_continuousOn (hG1.continuousOn.mono hK_sub)
      let μ : Measure ℝ := volume.restrict (Ioc (0 : ℝ) 1)
      have heq : (fun x => ∫ t in (0 : ℝ)..1, G (x, t)) = fun x => ∫ t, G (x, t) ∂μ := by
        funext x; exact intervalIntegral.integral_of_le zero_le_one
      have heq' : f' x₀ = ∫ t, G₁ (x₀, t) ∂μ := intervalIntegral.integral_of_le zero_le_one
      rw [heq, heq']
      have h1 : ∀ᶠ x in 𝓝 x₀, AEStronglyMeasurable (fun t => G (x, t)) μ := by
        filter_upwards [Metric.closedBall_mem_nhds x₀ hr] with x hx
        have hxc : ContinuousOn (fun t => G (x, t)) (Icc (0 : ℝ) 1) :=
          hG.continuousOn.comp (continuousOn_const.prod continuousOn_id)
            (fun t ht => hK_sub ⟨hx, ht⟩)
        exact (hxc.mono Ioc_subset_Icc_self).aestronglyMeasurable measurableSet_Ioc
      have h2 : Integrable (fun t => G (x₀, t)) μ := by
        have hxc : ContinuousOn (fun t => G (x₀, t)) (Icc (0 : ℝ) 1) :=
          hG.continuousOn.comp (continuousOn_const.prod continuousOn_id)
            (fun t ht => hK_sub ⟨Metric.mem_closedBall_self hr.le, ht⟩)
        exact (hxc.integrableOn_Icc).mono_set Ioc_subset_Icc_self
      have h3 : AEStronglyMeasurable (fun t => G₁ (x₀, t)) μ := by
        have hxc : ContinuousOn (fun t => G₁ (x₀, t)) (Icc (0 : ℝ) 1) :=
          hG1.continuousOn.comp (continuousOn_const.prod continuousOn_id)
            (fun t ht => hK_sub ⟨Metric.mem_closedBall_self hr.le, ht⟩)
        exact (hxc.mono Ioc_subset_Icc_self).aestronglyMeasurable measurableSet_Ioc
      have h4 : ∀ᵐ t ∂μ, ∀ x ∈ Metric.ball x₀ r, ‖G₁ (x, t)‖ ≤ max M 0 := by
        filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht x hx
        exact (hM (x, t) ⟨Metric.ball_subset_closedBall hx, Ioc_subset_Icc_self ht⟩).trans (le_max_left _ _)
      have h5 : Integrable (fun _ : ℝ => max M 0) μ :=
        integrableOn_const.mpr (Or.inr (by simp))
      have h6 : ∀ᵐ t ∂μ, ∀ x ∈ Metric.ball x₀ r, HasFDerivAt (fun y => G (y, t)) (G₁ (x, t)) x := by
        filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht x hx
        have hmem : (x, t) ∈ W := hK_sub ⟨Metric.ball_subset_closedBall hx, Ioc_subset_Icc_self ht⟩
        have hGd : DifferentiableAt ℝ G (x, t) :=
          (hG.contDiffAt (hW.mem_nhds hmem)).differentiableAt (by simp)
        have hinl : HasFDerivAt (fun y : E => (y, t)) (ContinuousLinearMap.inl ℝ E ℝ) x :=
          (hasFDerivAt_id x).prod (hasFDerivAt_const t x)
        exact hGd.hasFDerivAt.comp x hinl
      exact hasFDerivAt_integral_of_dominated_of_fderiv_le hr h1 h2 h3 h4 h5 h6
    intro x₀ hx₀
    have hcd_at : ContDiffAt ℝ ((n + 1 : ℕ) : WithTop ℕ∞)
        (fun x => ∫ t in (0 : ℝ)..1, G (x, t)) x₀ := by
      rw [show ((n + 1 : ℕ) : WithTop ℕ∞) = (n : WithTop ℕ∞) + 1 by norm_cast]
      rw [contDiffAt_succ_iff_hasFDerivAt]
      exact ⟨f', ⟨S, hS.mem_nhds hx₀, hhasFDeriv⟩, hf'_cd.contDiffAt (hS.mem_nhds hx₀)⟩
    exact hcd_at.contDiffWithinAt

theorem contDiffOn_intervalIntegral_zero_one
    {E F : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
    {W : Set (E × ℝ)} (hW : IsOpen W)
    {G : E × ℝ → F} (hG : ContDiffOn ℝ ∞ G W)
    {S : Set E} (hS : IsOpen S) (hSW : S ×ˢ Icc (0 : ℝ) 1 ⊆ W) :
    ContDiffOn ℝ ∞ (fun x => ∫ t in (0 : ℝ)..1, G (x, t)) S :=
  contDiffOn_infty.mpr fun n => contDiffOn_intervalIntegral_zero_one_nat n hW hG hS hSW

/-- 1D Taylor integral remainder on `[0, 1]`. -/
lemma taylor_rem_integral {W : Set ℝ} (hW : IsOpen W) (h01 : Icc (0 : ℝ) 1 ⊆ W)
    {g : ℝ → ℝ} (hg : ContDiffOn ℝ ∞ g W) :
    g 1 - g 0 - deriv g 0 = ∫ t in (0 : ℝ)..1, (1 - t) * deriv (deriv g) t := by
  let h : ℝ → ℝ := fun t => g t + (1 - t) * deriv g t
  have hderiv : ∀ t ∈ Set.uIcc (0 : ℝ) 1, HasDerivAt h ((1 - t) * deriv (deriv g) t) t := by
    intro t ht
    have ht' : t ∈ Icc (0 : ℝ) 1 := by simpa [Set.uIcc_of_le (zero_le_one : (0 : ℝ) ≤ 1)] using ht
    have hg1 : ContDiffOn ℝ ∞ (deriv g) W :=
      hg.deriv_of_isOpen hW (m := ∞) (by simp)
    have hgt : ContDiffAt ℝ ∞ g t := hg.contDiffAt (hW.mem_nhds (h01 ht'))
    have hgt1 : ContDiffAt ℝ ∞ (deriv g) t := hg1.contDiffAt (hW.mem_nhds (h01 ht'))
    have hd1 : HasDerivAt g (deriv g t) t := (hgt.differentiableAt (by simp)).hasDerivAt
    have hd2 : HasDerivAt (deriv g) (deriv (deriv g) t) t := (hgt1.differentiableAt (by simp)).hasDerivAt
    have hd3 : HasDerivAt (fun s : ℝ => 1 - s) (-1) t := by
      simpa using (hasDerivAt_const t (1 : ℝ)).sub (hasDerivAt_id t)
    have hd4 : HasDerivAt (fun s => (1 - s) * deriv g s)
        ((-1) * deriv g t + (1 - t) * deriv (deriv g) t) t := hd3.mul hd2
    convert hd1.add hd4 using 1; ring
  have hint : IntervalIntegrable (fun t => (1 - t) * deriv (deriv g) t) volume 0 1 := by
    have hcont : ContinuousOn (fun t => (1 - t) * deriv (deriv g) t) (Icc (0 : ℝ) 1) := by
      have hg1 : ContDiffOn ℝ ∞ (deriv g) W := hg.deriv_of_isOpen hW (m := ∞) (by simp)
      have hg2 : ContDiffOn ℝ ∞ (deriv (deriv g)) W := hg1.deriv_of_isOpen hW (m := ∞) (by simp)
      exact (continuousOn_const.sub continuousOn_id).mul (hg2.continuousOn.mono h01)
    exact hcont.intervalIntegrable_of_Icc zero_le_one
  have heq := intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint
  rw [heq]
  simp only [h, sub_self, zero_mul, add_zero, sub_zero, one_mul]
  ring

/-! ### 2. Finite-dimensional coordinate equivalences for `JetBase` and `JetField` -/

abbrev BaseIdx (I : Context) := G.UnitFrame (I := I) ⊕ (Fin 2 × G.UnitFrame (I := I))
abbrev FieldIdx (I : Context) := G.UnitFrame (I := I) ⊕ (Fin 2 × G.UnitFrame (I := I))
abbrev FarWIdx (I : Context) := BaseIdx I ⊕ FieldIdx I ⊕ FieldIdx I

private lemma t2Space_of_metric_to {α : Type*} [MetricSpace α] : T2Space α :=
  ⟨fun x y hxy => by
    refine ⟨Metric.ball x (dist x y / 2), Metric.ball y (dist x y / 2),
      Metric.isOpen_ball, Metric.isOpen_ball,
      Metric.mem_ball_self (half_pos (dist_pos.mpr hxy)),
      Metric.mem_ball_self (half_pos (dist_pos.mpr hxy)),
      Set.disjoint_left.mpr fun z hzx hzy => ?_⟩
    rw [Metric.mem_ball] at hzx hzy
    linarith [dist_triangle x z y, dist_comm z x]⟩

/-- Coordinate equivalence `JetField I ≃L[ℝ] (FieldIdx I → ℝ)`. -/
def jetFieldEquiv (I : Context) : JetField I ≃L[ℝ] (FieldIdx I → ℝ) :=
  letI : T2Space I.R := t2Space_of_metric_to
  letI : T2Space (PlaneCoord →L[ℝ] I.R) := t2Space_of_metric_to
  letI : T2Space (JetField I) := t2Space_of_metric_to
  letI : T2Space (FieldIdx I → ℝ) := t2Space_of_metric_to
  LinearEquiv.toContinuousLinearEquiv
    { toFun := fun p idx => match idx with
        | .inl a => p.1 a
        | .inr (e, a) => p.2 (planeDir e) a
      invFun := fun c =>
        (fun a => c (.inl a),
         ∑ e : Fin 2, (EuclideanSpace.proj e : PlaneCoord →L[ℝ] ℝ).smulRight (fun a => c (.inr (e, a))))
      map_add' := fun p q => by funext idx; rcases idx with a | ⟨e, a⟩ <;> simp
      map_smul' := fun r p => by funext idx; rcases idx with a | ⟨e, a⟩ <;> simp
      left_inv := fun p => by
        rcases p with ⟨v, L⟩
        refine Prod.ext (funext fun a => rfl) (ContinuousLinearMap.ext fun x => ?_)
        have hx : x = ∑ e : Fin 2, x e • planeDir e := by
          ext i; fin_cases i <;> simp [Fin.sum_univ_two, planeDir]
        conv_rhs => rw [hx]
        simp [ContinuousLinearMap.sum_apply, map_sum, _root_.map_smul, Fin.sum_univ_two]
      right_inv := fun c => by
        funext idx
        rcases idx with a | ⟨e, a⟩
        · rfl
        · fin_cases e <;> simp [Fin.sum_univ_two, planeDir] }

/-- Coordinate equivalence `JetBase I ≃L[ℝ] (BaseIdx I → ℝ)`. -/
def jetBaseEquiv {I : Context} (g : G I) (j : Fin g.D.N) : JetBase I ≃L[ℝ] (BaseIdx I → ℝ) :=
  letI : FiniteDimensional ℝ I.V := I.J.ac.finite
  letI : T2Space I.V := t2Space_of_metric_to
  letI : T2Space (PlaneCoord →L[ℝ] I.V) := t2Space_of_metric_to
  letI : T2Space (JetBase I) := t2Space_of_metric_to
  letI : T2Space (BaseIdx I → ℝ) := t2Space_of_metric_to
  LinearEquiv.toContinuousLinearEquiv
    { toFun := fun p idx => match idx with
        | .inl a => g.nodeFrame j p.1 a
        | .inr (e, a) => g.nodeFrame j (p.2 (planeDir e)) a
      invFun := fun c =>
        ((g.nodeFrame j).symm (fun a => c (.inl a)),
         ∑ e : Fin 2, (EuclideanSpace.proj e : PlaneCoord →L[ℝ] ℝ).smulRight
           ((g.nodeFrame j).symm (fun a => c (.inr (e, a)))))
      map_add' := fun p q => by funext idx; rcases idx with a | ⟨e, a⟩ <;> simp
      map_smul' := fun r p => by funext idx; rcases idx with a | ⟨e, a⟩ <;> simp
      left_inv := fun p => by
        rcases p with ⟨v, L⟩
        refine Prod.ext ((g.nodeFrame j).symm_apply_apply v) (ContinuousLinearMap.ext fun x => ?_)
        have hx : x = ∑ e : Fin 2, x e • planeDir e := by
          ext i; fin_cases i <;> simp [Fin.sum_univ_two, planeDir]
        conv_rhs => rw [hx]
        simp [ContinuousLinearMap.sum_apply, map_sum, _root_.map_smul, Fin.sum_univ_two,
          (g.nodeFrame j).symm_apply_apply]
      right_inv := fun c => by
        funext idx
        rcases idx with a | ⟨e, a⟩
        · exact congrFun ((g.nodeFrame j).apply_symm_apply (fun a => c (.inl a))) a
        · fin_cases e <;>
            simp [Fin.sum_univ_two, planeDir, (g.nodeFrame j).apply_symm_apply] }

/-- Coordinate equivalence `(JetBase I × JetField I × JetField I) ≃L[ℝ] (FarWIdx I → ℝ)`. -/
def farWEquiv {I : Context} (g : G I) (j : Fin g.D.N) :
    (JetBase I × JetField I × JetField I) ≃L[ℝ] (FarWIdx I → ℝ) :=
  letI : FiniteDimensional ℝ I.V := I.J.ac.finite
  letI : T2Space (JetBase I × JetField I × JetField I) := t2Space_of_metric_to
  letI : T2Space (FarWIdx I → ℝ) := t2Space_of_metric_to
  LinearEquiv.toContinuousLinearEquiv
    { toFun := fun q idx => match idx with
        | .inl a => jetBaseEquiv g j q.1 a
        | .inr (.inl a) => jetFieldEquiv I q.2.1 a
        | .inr (.inr a) => jetFieldEquiv I q.2.2 a
      invFun := fun c =>
        ((jetBaseEquiv g j).symm (fun a => c (.inl a)),
         (jetFieldEquiv I).symm (fun a => c (.inr (.inl a))),
         (jetFieldEquiv I).symm (fun a => c (.inr (.inr a))))
      map_add' := fun p q => by funext idx; rcases idx with a | a | a <;> simp
      map_smul' := fun r p => by funext idx; rcases idx with a | a | a <;> simp
      left_inv := fun q => by
        rcases q with ⟨xb, u, v⟩
        ext <;> simp [ContinuousLinearEquiv.symm_apply_apply]
      right_inv := fun c => by
        funext idx; rcases idx with a | a | a <;>
          simp [ContinuousLinearEquiv.apply_symm_apply] }

def fieldVec (I : Context) (α : FieldIdx I) : JetField I :=
  (jetFieldEquiv I).symm (Pi.single α (1 : ℝ))

def farWVec {I : Context} (g : G I) (j : Fin g.D.N) (γ : FarWIdx I) :
    JetBase I × JetField I × JetField I :=
  (farWEquiv g j).symm (Pi.single γ (1 : ℝ))

lemma jetField_decomp {I : Context} (V : JetField I) :
    V = ∑ α : FieldIdx I, jetFieldEquiv I V α • fieldVec I α := by
  let e : FieldIdx I → (FieldIdx I → ℝ) := fun α => Pi.single α (1 : ℝ)
  have h1 : jetFieldEquiv I V =
      ∑ α : FieldIdx I, jetFieldEquiv I V α • e α := by
    funext β; simp [e, Finset.sum_apply, Pi.single_apply]
  calc V = (jetFieldEquiv I).symm (jetFieldEquiv I V) := ((jetFieldEquiv I).symm_apply_apply V).symm
    _ = (jetFieldEquiv I).symm (∑ α : FieldIdx I, jetFieldEquiv I V α • e α) := congrArg _ h1
    _ = ∑ α : FieldIdx I, jetFieldEquiv I V α • fieldVec I α := by
        simp [e, fieldVec, map_sum, _root_.map_smul]

lemma farW_decomp {I : Context} (g : G I) (j : Fin g.D.N) (q : JetBase I × JetField I × JetField I) :
    q = ∑ γ : FarWIdx I, farWEquiv g j q γ • farWVec g j γ := by
  let e : FarWIdx I → (FarWIdx I → ℝ) := fun γ => Pi.single γ (1 : ℝ)
  have h1 : farWEquiv g j q =
      ∑ γ : FarWIdx I, farWEquiv g j q γ • e γ := by
    funext δ; simp [e, Finset.sum_apply, Pi.single_apply]
  calc q = (farWEquiv g j).symm (farWEquiv g j q) := ((farWEquiv g j).symm_apply_apply q).symm
    _ = (farWEquiv g j).symm (∑ γ : FarWIdx I, farWEquiv g j q γ • e γ) := congrArg _ h1
    _ = ∑ γ : FarWIdx I, farWEquiv g j q γ • farWVec g j γ := by
        simp [e, farWVec, map_sum, _root_.map_smul]

lemma jetFieldEquiv_const {I : Context} (c : I.R) (α : FieldIdx I) :
    jetFieldEquiv I (c, (0 : PlaneCoord →L[ℝ] I.R)) α =
      match α with | .inl a => c a | .inr _ => 0 := by
  rcases α with a | ⟨e, a⟩ <;> rfl

/-! ### 3. Smooth bilinear kernel `Bcoord` and vanishing-subtracted kernel `Hcoord` -/

/-- Smooth bilinear Taylor remainder kernel in coordinates. -/
def Bcoord {I : Context} (Ψ : JetBase I × JetField I → Values I)
    (i : Row I) (α β : FieldIdx I) (q : JetBase I × JetField I × JetField I) : ℝ :=
  ∫ t in (0 : ℝ)..1, (1 - t) *
    fderiv ℝ (fun u => fderiv ℝ (fun u' => Ψ (q.1, u') i) u (fieldVec I α))
      (q.2.1 + t • q.2.2) (fieldVec I β)

/-- Open domain on which the segment `t ↦ (q.1, q.2.1 + t • q.2.2)` stays inside `U`. -/
def segOpen {I : Context} (U : Set (JetBase I × JetField I)) :
    Set (JetBase I × JetField I × JetField I) :=
  {q | ∀ t ∈ Icc (0 : ℝ) 1, (q.1, q.2.1 + t • q.2.2) ∈ U}

lemma isOpen_segOpen {I : Context} {U : Set (JetBase I × JetField I)} (hU : IsOpen U) :
    IsOpen (segOpen U) := by
  let φ : (JetBase I × JetField I × JetField I) × ℝ → JetBase I × JetField I :=
    fun qt => (qt.1.1, qt.1.2.1 + qt.2 • qt.1.2.2)
  have hφ : Continuous φ :=
    (continuous_fst.comp continuous_fst).prod_mk
      ((continuous_fst.comp (continuous_snd.comp continuous_fst)).add
        (continuous_snd.smul (continuous_snd.comp (continuous_snd.comp continuous_fst))))
  have hopen : IsOpen (φ ⁻¹' U) := hU.preimage hφ
  rw [isOpen_iff_mem_nhds]
  intro q hq
  have hsub : ({q} : Set _) ×ˢ Icc (0 : ℝ) 1 ⊆ φ ⁻¹' U := by
    rintro ⟨q', t⟩ ⟨hq', ht⟩
    have hqq : q' = q := mem_singleton_iff.mp hq'
    subst hqq; exact hq t ht
  obtain ⟨V, W, hVo, _, hqV, h01W, hVW⟩ :=
    generalized_tube_lemma isCompact_singleton isCompact_Icc hopen hsub
  exact Filter.mem_of_superset (hVo.mem_nhds (hqV rfl)) fun q' hq' t ht =>
    hVW (show (q', t) ∈ V ×ˢ W from ⟨hq', h01W ht⟩)

lemma Bcoord_contDiffOn {I : Context} {U : Set (JetBase I × JetField I)} (hU : IsOpen U)
    {Ψ : JetBase I × JetField I → Values I} (hΨ : ContDiffOn ℝ ∞ Ψ U)
    (i : Row I) (α β : FieldIdx I) :
    ContDiffOn ℝ ∞ (Bcoord Ψ i α β) (segOpen U) := by
  letI : FiniteDimensional ℝ I.V := I.J.ac.finite
  let φ : (JetBase I × JetField I × JetField I) × ℝ → JetBase I × JetField I :=
    fun qt => (qt.1.1, qt.1.2.1 + qt.2 • qt.1.2.2)
  have hφ_cd : ContDiff ℝ ∞ φ :=
    (contDiff_fst.comp contDiff_fst).prod
      ((contDiff_fst.comp (contDiff_snd.comp contDiff_fst)).add
        (contDiff_snd.smul (contDiff_snd.comp (contDiff_snd.comp contDiff_fst))))
  let Ψi : JetBase I × JetField I → ℝ := fun p => Ψ p i
  have hΨi : ContDiffOn ℝ ∞ Ψi U :=
    (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Row I => ℝ) i).contDiff.comp_contDiffOn hΨ
  let D1 : JetBase I × JetField I → ℝ := fun p =>
    fderiv ℝ Ψi p (0, fieldVec I α)
  have hD1 : ContDiffOn ℝ ∞ D1 U :=
    (hΨi.fderiv_of_isOpen hU (by simp)).clm_apply contDiffOn_const
  let D2 : JetBase I × JetField I → ℝ := fun p =>
    fderiv ℝ D1 p (0, fieldVec I β)
  have hD2 : ContDiffOn ℝ ∞ D2 U :=
    (hD1.fderiv_of_isOpen hU (by simp)).clm_apply contDiffOn_const
  have hD1_eq : ∀ p ∈ U, D1 p = fderiv ℝ (fun u' => Ψ (p.1, u') i) p.2 (fieldVec I α) := by
    intro p hp
    have hd : DifferentiableAt ℝ Ψi p := (hΨi.contDiffAt (hU.mem_nhds hp)).differentiableAt (by simp)
    have hinr : HasFDerivAt (fun u' : JetField I => (p.1, u'))
        (ContinuousLinearMap.inr ℝ (JetBase I) (JetField I)) p.2 :=
      (hasFDerivAt_const p.1 p.2).prod (hasFDerivAt_id p.2)
    have hcomp := hd.hasFDerivAt.comp p.2 hinr
    change fderiv ℝ Ψi p (0, fieldVec I α) = fderiv ℝ (Ψi ∘ fun u' => (p.1, u')) p.2 (fieldVec I α)
    rw [hcomp.fderiv]; rfl
  have hD2_eq : ∀ p ∈ U, D2 p =
      fderiv ℝ (fun u => fderiv ℝ (fun u' => Ψ (p.1, u') i) u (fieldVec I α)) p.2 (fieldVec I β) := by
    intro p hp
    have hd : DifferentiableAt ℝ D1 p := (hD1.contDiffAt (hU.mem_nhds hp)).differentiableAt (by simp)
    have hinr : HasFDerivAt (fun u : JetField I => (p.1, u))
        (ContinuousLinearMap.inr ℝ (JetBase I) (JetField I)) p.2 :=
      (hasFDerivAt_const p.1 p.2).prod (hasFDerivAt_id p.2)
    have hcomp := hd.hasFDerivAt.comp p.2 hinr
    have hev : (fun u => fderiv ℝ (fun u' => Ψ (p.1, u') i) u (fieldVec I α)) =ᶠ[𝓝 p.2]
        (fun u => D1 (p.1, u)) := by
      have hpre : IsOpen {u : JetField I | (p.1, u) ∈ U} :=
        hU.preimage (continuous_const.prod_mk continuous_id)
      filter_upwards [hpre.mem_nhds hp] with u hu using (hD1_eq (p.1, u) hu).symm
    rw [hev.fderiv_eq]
    change fderiv ℝ D1 p (0, fieldVec I β) = fderiv ℝ (D1 ∘ fun u => (p.1, u)) p.2 (fieldVec I β)
    rw [hcomp.fderiv]; rfl
  let W_int : Set ((JetBase I × JetField I × JetField I) × ℝ) := φ ⁻¹' U
  have hW_int : IsOpen W_int := hU.preimage hφ_cd.continuous
  have hG_cd : ContDiffOn ℝ ∞ (fun qt : (JetBase I × JetField I × JetField I) × ℝ =>
      (1 - qt.2) * D2 (φ qt)) W_int :=
    (contDiff_const.sub contDiff_snd).contDiffOn.mul (hD2.comp hφ_cd.contDiffOn fun _ h => h)
  have hcd_int := contDiffOn_intervalIntegral_zero_one hW_int hG_cd (isOpen_segOpen hU)
    (fun qt hqt => hqt.1 qt.2 hqt.2)
  refine hcd_int.congr fun q hq => ?_
  unfold Bcoord
  refine intervalIntegral.integral_congr fun t ht => ?_
  have ht' : t ∈ Icc (0 : ℝ) 1 := by simpa [Set.uIcc_of_le (zero_le_one : (0 : ℝ) ≤ 1)] using ht
  rw [← hD2_eq (φ (q, t)) (hq t ht')]

private lemma intervalIntegrable_finset_sum_01 {ι : Type*} (s : Finset ι) (f : ι → ℝ → ℝ)
    (hf : ∀ i ∈ s, IntervalIntegrable (f i) volume 0 1) :
    IntervalIntegrable (fun t => ∑ i ∈ s, f i t) volume 0 1 := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    simp_rw [Finset.sum_empty]
    exact intervalIntegrable_const
  | @insert a s ha ih =>
    simp_rw [Finset.sum_insert ha]
    exact (hf a (Finset.mem_insert_self a s)).add
      (ih fun i hi => hf i (Finset.mem_insert_of_mem hi))

private lemma integral_finset_sum_01 {ι : Type*} (s : Finset ι) (f : ι → ℝ → ℝ)
    (hf : ∀ i ∈ s, IntervalIntegrable (f i) volume 0 1) :
    (∫ t in (0 : ℝ)..1, ∑ i ∈ s, f i t) = ∑ i ∈ s, ∫ t in (0 : ℝ)..1, f i t := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    simp_rw [Finset.sum_insert ha]
    rw [intervalIntegral.integral_add (hf a (Finset.mem_insert_self a s))
      (intervalIntegrable_finset_sum_01 s f fun i hi => hf i (Finset.mem_insert_of_mem hi)),
      ih fun i hi => hf i (Finset.mem_insert_of_mem hi)]

/-- Abstract bilinear Taylor remainder on a finite-dimensional normed space `E` with basis `(e, c)`. -/
private lemma taylor_rem_bilinear {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {ι : Type} [Fintype ι] (e : ι → E) (c : E → ι → ℝ)
    (hdecomp : ∀ v : E, v = ∑ α : ι, c v α • e α)
    {S : Set E} (hS : IsOpen S) {f : E → ℝ} (hf : ContDiffOn ℝ ∞ f S)
    {u v : E} (hseg : ∀ t ∈ Icc (0 : ℝ) 1, u + t • v ∈ S) :
    f (u + v) - f u - fderiv ℝ f u v =
      ∑ α : ι, ∑ β : ι,
        (∫ t in (0 : ℝ)..1,
          (1 - t) * fderiv ℝ (fun q => fderiv ℝ f q (e α)) (u + t • v) (e β)) *
          c v α * c v β := by
  let γ : ℝ → E := fun t => u + t • v
  have hγ_cd : ContDiff ℝ ∞ γ := contDiff_const.add (contDiff_id.smul contDiff_const)
  let W : Set ℝ := γ ⁻¹' S
  have hW : IsOpen W := hS.preimage hγ_cd.continuous
  have h01 : Icc (0 : ℝ) 1 ⊆ W := fun t ht => hseg t ht
  have hg_cd : ContDiffOn ℝ ∞ (f ∘ γ) W := hf.comp hγ_cd.contDiffOn fun _ h => h
  have hrem_eq : f (u + v) - f u - fderiv ℝ f u v = (f ∘ γ) 1 - (f ∘ γ) 0 - deriv (f ∘ γ) 0 := by
    have h0S : u ∈ S := by simpa [γ] using hseg 0 ⟨le_rfl, zero_le_one⟩
    have hdf : DifferentiableAt ℝ f (γ 0) := by
      simpa [γ] using (hf.contDiffAt (hS.mem_nhds h0S)).differentiableAt (by simp)
    have hγ0 : HasDerivAt γ v 0 := by
      simpa [γ] using (hasDerivAt_const (0 : ℝ) u).add ((hasDerivAt_id (0 : ℝ)).smul_const v)
    have hdg0 : deriv (f ∘ γ) 0 = fderiv ℝ f u v := by
      simpa [γ] using (hdf.hasFDerivAt.comp_hasDerivAt 0 hγ0).deriv
    simp [γ, hdg0]
  rw [hrem_eq, taylor_rem_integral hW h01 hg_cd]
  have hcd_α : ∀ α : ι, ContDiffOn ℝ ∞ (fun q => fderiv ℝ f q (e α)) S := fun α =>
    (hf.fderiv_of_isOpen hS (by simp)).clm_apply contDiffOn_const
  have hcd_αβ : ∀ α β : ι,
      ContDiffOn ℝ ∞ (fun q => fderiv ℝ (fun q' => fderiv ℝ f q' (e α)) q (e β)) S := fun α β =>
    ((hcd_α α).fderiv_of_isOpen hS (by simp)).clm_apply contDiffOn_const
  have hd2_eq : ∀ t ∈ Icc (0 : ℝ) 1,
      deriv (deriv (f ∘ γ)) t =
        ∑ α : ι, ∑ β : ι,
          fderiv ℝ (fun q => fderiv ℝ f q (e α)) (γ t) (e β) * c v α * c v β := by
    intro t ht
    have htW : t ∈ W := h01 ht
    have hdg_ev : deriv (f ∘ γ) =ᶠ[𝓝 t] fun s => fderiv ℝ f (γ s) v := by
      filter_upwards [hW.mem_nhds htW] with s hs
      have hds : DifferentiableAt ℝ f (γ s) :=
        (hf.contDiffAt (hS.mem_nhds hs)).differentiableAt (by simp)
      have hγs : HasDerivAt γ v s := by
        simpa [γ] using (hasDerivAt_const s u).add ((hasDerivAt_id s).smul_const v)
      exact (hds.hasFDerivAt.comp_hasDerivAt s hγs).deriv
    rw [hdg_ev.deriv_eq]
    have hlin1 : (fun s => fderiv ℝ f (γ s) v) =
        fun s => ∑ α : ι, c v α * fderiv ℝ f (γ s) (e α) := by
      funext s
      conv_lhs => rw [hdecomp v]
      simp [map_sum, _root_.map_smul, smul_eq_mul]
    rw [hlin1]
    have hd_α : ∀ α : ι,
        HasDerivAt (fun s => c v α * fderiv ℝ f (γ s) (e α))
          (c v α * fderiv ℝ (fun q => fderiv ℝ f q (e α)) (γ t) v) t := by
      intro α
      have hd_q : DifferentiableAt ℝ (fun q => fderiv ℝ f q (e α)) (γ t) :=
        ((hcd_α α).contDiffAt (hS.mem_nhds htW)).differentiableAt (by simp)
      have hγt : HasDerivAt γ v t := by
        simpa [γ] using (hasDerivAt_const t u).add ((hasDerivAt_id t).smul_const v)
      exact (hd_q.hasFDerivAt.comp_hasDerivAt t hγt).const_mul _
    rw [(HasDerivAt.sum fun α _ => hd_α α).deriv]
    refine Finset.sum_congr rfl fun α _ => ?_
    have hlin2 : fderiv ℝ (fun q => fderiv ℝ f q (e α)) (γ t) v =
        ∑ β : ι, c v β * fderiv ℝ (fun q => fderiv ℝ f q (e α)) (γ t) (e β) := by
      conv_lhs => rw [hdecomp v]
      simp [map_sum, _root_.map_smul, smul_eq_mul]
    rw [hlin2, Finset.mul_sum]
    refine Finset.sum_congr rfl fun β _ => by ring
  have hcongr : (∫ t in (0 : ℝ)..1, (1 - t) * deriv (deriv (f ∘ γ)) t) =
      ∫ t in (0 : ℝ)..1, ∑ α : ι, ∑ β : ι,
        ((1 - t) * fderiv ℝ (fun q => fderiv ℝ f q (e α)) (γ t) (e β)) * (c v α * c v β) := by
    refine intervalIntegral.integral_congr fun t ht => ?_
    have ht' : t ∈ Icc (0 : ℝ) 1 := by simpa [Set.uIcc_of_le (zero_le_one : (0 : ℝ) ≤ 1)] using ht
    rw [hd2_eq t ht', Finset.mul_sum]
    refine Finset.sum_congr rfl fun α _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun β _ => by ring
  rw [hcongr]
  have hint_term : ∀ α β : ι,
      IntervalIntegrable (fun t =>
        ((1 - t) * fderiv ℝ (fun q => fderiv ℝ f q (e α)) (γ t) (e β)) * (c v α * c v β)) volume 0 1 := by
    intro α β
    have hcont : ContinuousOn (fun t =>
        ((1 - t) * fderiv ℝ (fun q => fderiv ℝ f q (e α)) (γ t) (e β)) * (c v α * c v β)) (Icc (0 : ℝ) 1) :=
      ((continuousOn_const.sub continuousOn_id).mul
        ((hcd_αβ α β).continuousOn.comp hγ_cd.continuous.continuousOn h01)).mul continuousOn_const
    exact hcont.intervalIntegrable_of_Icc zero_le_one
  rw [integral_finset_sum_01 Finset.univ
    (fun α t => ∑ β : ι,
      ((1 - t) * fderiv ℝ (fun q => fderiv ℝ f q (e α)) (γ t) (e β)) * (c v α * c v β))
    (fun α _ => intervalIntegrable_finset_sum_01 Finset.univ _ fun β _ => hint_term α β)]
  refine Finset.sum_congr rfl fun α _ => ?_
  rw [integral_finset_sum_01 Finset.univ
    (fun β t =>
      ((1 - t) * fderiv ℝ (fun q => fderiv ℝ f q (e α)) (γ t) (e β)) * (c v α * c v β))
    (fun β _ => hint_term α β)]
  refine Finset.sum_congr rfl fun β _ => ?_
  rw [intervalIntegral.integral_mul_const, mul_assoc]

/-- Global quadratic representation `remOp Ψ xb U V i = ∑ α β, Bcoord ... * V_α * V_β`. -/
theorem remOp_eq_Bcoord_sum {I : Context} {U : Set (JetBase I × JetField I)} (hU : IsOpen U)
    {Ψ : JetBase I × JetField I → Values I} (hΨ : ContDiffOn ℝ ∞ Ψ U)
    {xb : JetBase I} {u v : JetField I} (hseg : (xb, u, v) ∈ segOpen U) (i : Row I) :
    remOp Ψ xb u v i =
      ∑ α : FieldIdx I, ∑ β : FieldIdx I,
        Bcoord Ψ i α β (xb, u, v) * jetFieldEquiv I v α * jetFieldEquiv I v β := by
  let U_xb : Set (JetField I) := {q | (xb, q) ∈ U}
  have hU_xb : IsOpen U_xb := hU.preimage (continuous_const.prod_mk continuous_id)
  have hpair_cd : ContDiffOn ℝ ∞ (fun q : JetField I => (xb, q)) U_xb :=
    ((contDiff_const (c := xb)).prod contDiff_id).contDiffOn
  have hΨ_xb : ContDiffOn ℝ ∞ (fun q : JetField I => Ψ (xb, q)) U_xb :=
    hΨ.comp hpair_cd fun _ h => h
  have hproj_cd : ContDiffOn ℝ ∞ (fun w : Values I => w i) univ :=
    (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Row I => ℝ) i).contDiff.contDiffOn
  have hΨi : ContDiffOn ℝ ∞ (fun q : JetField I => Ψ (xb, q) i) U_xb :=
    hproj_cd.comp hΨ_xb fun _ _ => mem_univ _
  have h0U : u ∈ U_xb := by simpa using hseg 0 ⟨le_rfl, zero_le_one⟩
  have hdΨ : DifferentiableAt ℝ (fun q => Ψ (xb, q)) u :=
    (hΨ_xb.contDiffAt (hU_xb.mem_nhds h0U)).differentiableAt (by simp)
  have hfd_i : fderiv ℝ (fun q : JetField I => Ψ (xb, q) i) u v =
      fderiv ℝ (fun q : JetField I => Ψ (xb, q)) u v i := by
    have hpi : HasFDerivAt (fun q : JetField I => Ψ (xb, q) i)
        ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Row I => ℝ) i).comp
          (fderiv ℝ (fun q => Ψ (xb, q)) u)) u :=
      (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Row I => ℝ) i).hasFDerivAt.comp u hdΨ.hasFDerivAt
    rw [hpi.fderiv]; rfl
  have hrem_lhs : remOp Ψ xb u v i =
      Ψ (xb, u + v) i - Ψ (xb, u) i - fderiv ℝ (fun q : JetField I => Ψ (xb, q) i) u v := by
    simp only [remOp, Pi.sub_apply, hfd_i]
  rw [hrem_lhs]
  exact taylor_rem_bilinear (fieldVec I) (jetFieldEquiv I) jetField_decomp hU_xb hΨi hseg

/-- Vanishing-subtracted smooth kernel `Hcoord` for the constant-jet difference on the far neck. -/
def Hcoord {I : Context} (g : G I) (j : Fin g.D.N)
    (Ψ : JetBase I × JetField I → Values I) (i : Row I) (γ : FarWIdx I)
    (b₁ b₂ : G.UnitFrame (I := I))
    (q : (JetBase I × JetField I × JetField I) × (I.R × I.R)) : ℝ :=
  ∫ s in (0 : ℝ)..1,
    fderiv ℝ (Bcoord Ψ i (.inl b₁) (.inl b₂))
      (s • q.1.1, (q.2.1, 0) + s • q.1.2.1, (q.2.2, 0) + s • q.1.2.2) (farWVec g j γ)

/-- Open domain for `Hcoord` where the ray `s ↦ (s • xb, (c_u, 0) + s • Ut, (c_v, 0) + s • Vt)`
stays inside `segOpen U`. -/
def farSegOpen {I : Context} (U : Set (JetBase I × JetField I)) :
    Set ((JetBase I × JetField I × JetField I) × (I.R × I.R)) :=
  {q | ∀ s ∈ Icc (0 : ℝ) 1,
    (s • q.1.1, (q.2.1, (0 : PlaneCoord →L[ℝ] I.R)) + s • q.1.2.1,
      (q.2.2, (0 : PlaneCoord →L[ℝ] I.R)) + s • q.1.2.2) ∈ segOpen U}

lemma isOpen_farSegOpen {I : Context} {U : Set (JetBase I × JetField I)} (hU : IsOpen U) :
    IsOpen (farSegOpen U) := by
  let ψ : ((JetBase I × JetField I × JetField I) × (I.R × I.R)) × ℝ →
      JetBase I × JetField I × JetField I :=
    fun qs => (qs.2 • qs.1.1.1,
      (qs.1.2.1, (0 : PlaneCoord →L[ℝ] I.R)) + qs.2 • qs.1.1.2.1,
      (qs.1.2.2, (0 : PlaneCoord →L[ℝ] I.R)) + qs.2 • qs.1.1.2.2)
  have hψ : Continuous ψ :=
    (continuous_snd.smul (continuous_fst.comp (continuous_fst.comp continuous_fst))).prod_mk
      ((((continuous_fst.comp (continuous_snd.comp continuous_fst)).prod_mk continuous_const).add
          (continuous_snd.smul (continuous_fst.comp (continuous_snd.comp (continuous_fst.comp continuous_fst))))).prod_mk
        (((continuous_snd.comp (continuous_snd.comp continuous_fst)).prod_mk continuous_const).add
          (continuous_snd.smul (continuous_snd.comp (continuous_snd.comp (continuous_fst.comp continuous_fst))))))
  have hopen : IsOpen (ψ ⁻¹' segOpen U) := (isOpen_segOpen hU).preimage hψ
  rw [isOpen_iff_mem_nhds]
  intro q hq
  have hsub : ({q} : Set _) ×ˢ Icc (0 : ℝ) 1 ⊆ ψ ⁻¹' segOpen U := by
    rintro ⟨q', s⟩ ⟨hq', hs⟩
    have hqq : q' = q := mem_singleton_iff.mp hq'
    subst hqq; exact hq s hs
  obtain ⟨V, W, hVo, _, hqV, h01W, hVW⟩ :=
    generalized_tube_lemma isCompact_singleton isCompact_Icc hopen hsub
  exact Filter.mem_of_superset (hVo.mem_nhds (hqV rfl)) fun q' hq' s hs =>
    hVW (show (q', s) ∈ V ×ˢ W from ⟨hq', h01W hs⟩)

lemma Hcoord_contDiffOn {I : Context} (g : G I) (j : Fin g.D.N)
    {U : Set (JetBase I × JetField I)} (hU : IsOpen U)
    {Ψ : JetBase I × JetField I → Values I} (hΨ : ContDiffOn ℝ ∞ Ψ U)
    (i : Row I) (γ : FarWIdx I) (b₁ b₂ : G.UnitFrame (I := I)) :
    ContDiffOn ℝ ∞ (Hcoord g j Ψ i γ b₁ b₂) (farSegOpen U) := by
  letI : FiniteDimensional ℝ I.V := I.J.ac.finite
  let Dom := ((JetBase I × JetField I × JetField I) × (I.R × I.R)) × ℝ
  let ψ : Dom → JetBase I × JetField I × JetField I :=
    fun qs => (qs.2 • qs.1.1.1,
      (qs.1.2.1, (0 : PlaneCoord →L[ℝ] I.R)) + qs.2 • qs.1.1.2.1,
      (qs.1.2.2, (0 : PlaneCoord →L[ℝ] I.R)) + qs.2 • qs.1.1.2.2)
  have h1 : ContDiff ℝ ∞ (fun qs : Dom => qs.2 • qs.1.1.1) :=
    contDiff_snd.smul (contDiff_fst.comp (contDiff_fst.comp contDiff_fst))
  have h2 : ContDiff ℝ ∞ (fun qs : Dom =>
      (qs.1.2.1, (0 : PlaneCoord →L[ℝ] I.R)) + qs.2 • qs.1.1.2.1) :=
    ((contDiff_fst.comp (contDiff_snd.comp contDiff_fst)).prod contDiff_const).add
      (contDiff_snd.smul (contDiff_fst.comp (contDiff_snd.comp (contDiff_fst.comp contDiff_fst))))
  have h3 : ContDiff ℝ ∞ (fun qs : Dom =>
      (qs.1.2.2, (0 : PlaneCoord →L[ℝ] I.R)) + qs.2 • qs.1.1.2.2) :=
    ((contDiff_snd.comp (contDiff_snd.comp contDiff_fst)).prod contDiff_const).add
      (contDiff_snd.smul (contDiff_snd.comp (contDiff_snd.comp (contDiff_fst.comp contDiff_fst))))
  have hψ_cd : ContDiff ℝ ∞ ψ := h1.prod (h2.prod h3)
  have hB_cd : ContDiffOn ℝ ∞ (Bcoord Ψ i (.inl b₁) (.inl b₂)) (segOpen U) :=
    Bcoord_contDiffOn hU hΨ i (.inl b₁) (.inl b₂)
  have hDB_cd : ContDiffOn ℝ ∞
      (fun p => fderiv ℝ (Bcoord Ψ i (.inl b₁) (.inl b₂)) p (farWVec g j γ)) (segOpen U) :=
    (hB_cd.fderiv_of_isOpen (isOpen_segOpen hU) (by simp)).clm_apply contDiffOn_const
  let W_int := ψ ⁻¹' segOpen U
  have hW_int : IsOpen W_int := (isOpen_segOpen hU).preimage hψ_cd.continuous
  have hG_cd : ContDiffOn ℝ ∞
      (fun qs => fderiv ℝ (Bcoord Ψ i (.inl b₁) (.inl b₂)) (ψ qs) (farWVec g j γ)) W_int :=
    hDB_cd.comp hψ_cd.contDiffOn fun _ h => h
  exact contDiffOn_intervalIntegral_zero_one hW_int hG_cd (isOpen_farSegOpen hU)
    (fun qs hqs => hqs.1 qs.2 hqs.2)

/-- Four-term vanishing-subtracted decomposition of `remOp Ψ xb (U₀ + Ut) (V₀ + Vt) i`. -/
theorem remOp_far_decomp {I : Context} (g : G I) (j : Fin g.D.N)
    {U : Set (JetBase I × JetField I)} (hU : IsOpen U)
    {Ψ : JetBase I × JetField I → Values I} (hΨ : ContDiffOn ℝ ∞ Ψ U)
    {xb : JetBase I} {c_u c_v : I.R} {Ut Vt : JetField I}
    (hfar : ((xb, Ut, Vt), (c_u, c_v)) ∈ farSegOpen U)
    (hvan : remOp Ψ (0 : JetBase I) (c_u, 0) (c_v, 0) = 0) (i : Row I) :
    let U_tot : JetField I := (c_u, 0) + Ut
    let V_tot : JetField I := (c_v, 0) + Vt
    remOp Ψ xb U_tot V_tot i =
      (∑ γ : FarWIdx I, ∑ b₁ : G.UnitFrame (I := I), ∑ b₂ : G.UnitFrame (I := I),
        (c_v b₁ * c_v b₂) *
          (Hcoord g j Ψ i γ b₁ b₂ ((xb, Ut, Vt), (c_u, c_v)) * farWEquiv g j (xb, Ut, Vt) γ)) +
      (∑ b₁ : G.UnitFrame (I := I), ∑ β : FieldIdx I,
        c_v b₁ * (Bcoord Ψ i (.inl b₁) β (xb, U_tot, V_tot) * jetFieldEquiv I Vt β)) +
      (∑ α : FieldIdx I, ∑ b₂ : G.UnitFrame (I := I),
        c_v b₂ * (Bcoord Ψ i α (.inl b₂) (xb, U_tot, V_tot) * jetFieldEquiv I Vt α)) +
      (∑ α : FieldIdx I, ∑ β : FieldIdx I,
        Bcoord Ψ i α β (xb, U_tot, V_tot) * (jetFieldEquiv I Vt α * jetFieldEquiv I Vt β)) := by
  intro U_tot V_tot
  have hseg1 : (xb, U_tot, V_tot) ∈ segOpen U := by
    simpa [U_tot, V_tot] using hfar 1 ⟨zero_le_one, le_rfl⟩
  have hseg0 : ((0 : JetBase I), (c_u, (0 : PlaneCoord →L[ℝ] I.R)), (c_v, (0 : PlaneCoord →L[ℝ] I.R))) ∈ segOpen U := by
    simpa using hfar 0 ⟨le_rfl, zero_le_one⟩
  rw [remOp_eq_Bcoord_sum hU hΨ hseg1 i]
  have hV_add : ∀ α : FieldIdx I,
      jetFieldEquiv I V_tot α =
        jetFieldEquiv I (c_v, (0 : PlaneCoord →L[ℝ] I.R)) α + jetFieldEquiv I Vt α := fun α =>
    map_add (jetFieldEquiv I) _ _ ▸ rfl
  have hsplit :
      (∑ α : FieldIdx I, ∑ β : FieldIdx I,
        Bcoord Ψ i α β (xb, U_tot, V_tot) * jetFieldEquiv I V_tot α * jetFieldEquiv I V_tot β) =
      (∑ b₁ : G.UnitFrame (I := I), ∑ b₂ : G.UnitFrame (I := I),
        (c_v b₁ * c_v b₂) * Bcoord Ψ i (.inl b₁) (.inl b₂) (xb, U_tot, V_tot)) +
      (∑ b₁ : G.UnitFrame (I := I), ∑ β : FieldIdx I,
        c_v b₁ * (Bcoord Ψ i (.inl b₁) β (xb, U_tot, V_tot) * jetFieldEquiv I Vt β)) +
      (∑ α : FieldIdx I, ∑ b₂ : G.UnitFrame (I := I),
        c_v b₂ * (Bcoord Ψ i α (.inl b₂) (xb, U_tot, V_tot) * jetFieldEquiv I Vt α)) +
      (∑ α : FieldIdx I, ∑ β : FieldIdx I,
        Bcoord Ψ i α β (xb, U_tot, V_tot) * (jetFieldEquiv I Vt α * jetFieldEquiv I Vt β)) := by
    simp_rw [hV_add]
    have hexpand : ∀ α β : FieldIdx I,
        Bcoord Ψ i α β (xb, U_tot, V_tot) *
          (jetFieldEquiv I (c_v, 0) α + jetFieldEquiv I Vt α) *
          (jetFieldEquiv I (c_v, 0) β + jetFieldEquiv I Vt β) =
        Bcoord Ψ i α β (xb, U_tot, V_tot) * jetFieldEquiv I (c_v, 0) α * jetFieldEquiv I (c_v, 0) β +
        Bcoord Ψ i α β (xb, U_tot, V_tot) * jetFieldEquiv I (c_v, 0) α * jetFieldEquiv I Vt β +
        Bcoord Ψ i α β (xb, U_tot, V_tot) * jetFieldEquiv I Vt α * jetFieldEquiv I (c_v, 0) β +
        Bcoord Ψ i α β (xb, U_tot, V_tot) * (jetFieldEquiv I Vt α * jetFieldEquiv I Vt β) :=
      fun _ _ => by ring
    simp_rw [hexpand, Finset.sum_add_distrib]
    congr 1; congr 1; congr 1
    · rw [Fintype.sum_sum_type]
      simp only [Fintype.sum_sum_type, jetFieldEquiv_const, mul_zero, zero_mul, Finset.sum_const_zero, add_zero]
      refine Finset.sum_congr rfl fun b₁ _ => Finset.sum_congr rfl fun b₂ _ => by ring
    · rw [Fintype.sum_sum_type]
      simp only [jetFieldEquiv_const, mul_zero, zero_mul, Finset.sum_const_zero, add_zero]
      refine Finset.sum_congr rfl fun b₁ _ => Finset.sum_congr rfl fun β _ => by ring
    · refine Finset.sum_congr rfl fun α _ => ?_
      rw [Fintype.sum_sum_type]
      simp only [jetFieldEquiv_const, mul_zero, Finset.sum_const_zero, add_zero]
      refine Finset.sum_congr rfl fun b₂ _ => by ring
  rw [hsplit]
  congr 1; congr 1; congr 1
  -- Show the constant-constant term equals the `Hcoord` triple sum via 1D FTC
  let path : ℝ → JetBase I × JetField I × JetField I := fun s =>
    (s • xb, (c_u, 0) + s • Ut, (c_v, 0) + s • Vt)
  have hpath_deriv : ∀ s : ℝ, HasDerivAt path (xb, Ut, Vt) s := by
    intro s
    have hp1 : HasDerivAt (fun t : ℝ => t • xb) xb s := by
      simpa using (hasDerivAt_id s).smul_const xb
    have hp2 : HasDerivAt (fun t : ℝ => (c_u, 0) + t • Ut) Ut s := by
      simpa using (hasDerivAt_const s ((c_u, 0) : JetField I)).add ((hasDerivAt_id s).smul_const Ut)
    have hp3 : HasDerivAt (fun t : ℝ => (c_v, 0) + t • Vt) Vt s := by
      simpa using (hasDerivAt_const s ((c_v, 0) : JetField I)).add ((hasDerivAt_id s).smul_const Vt)
    exact hp1.prod (hp2.prod hp3)
  have hpath_mem : ∀ s ∈ Icc (0 : ℝ) 1, path s ∈ segOpen U := fun s hs => hfar s hs
  have hvan_sum : (∑ b₁ : G.UnitFrame (I := I), ∑ b₂ : G.UnitFrame (I := I),
      (c_v b₁ * c_v b₂) * Bcoord Ψ i (.inl b₁) (.inl b₂) (path 0)) = 0 := by
    have h0 := remOp_eq_Bcoord_sum hU hΨ hseg0 i
    rw [hvan] at h0
    simp only [Pi.zero_apply] at h0
    rw [Fintype.sum_sum_type] at h0
    simp only [Fintype.sum_sum_type, jetFieldEquiv_const, mul_zero, zero_mul, Finset.sum_const_zero, add_zero] at h0
    calc (∑ b₁, ∑ b₂, (c_v b₁ * c_v b₂) * Bcoord Ψ i (.inl b₁) (.inl b₂) (path 0))
        = ∑ b₁, ∑ b₂, Bcoord Ψ i (.inl b₁) (.inl b₂) (0, (c_u, 0), (c_v, 0)) * c_v b₁ * c_v b₂ := by
          refine Finset.sum_congr rfl fun b₁ _ => Finset.sum_congr rfl fun b₂ _ => by
            simp only [path, zero_smul, add_zero]; ring
      _ = 0 := h0.symm
  have hftc : ∀ b₁ b₂ : G.UnitFrame (I := I),
      Bcoord Ψ i (.inl b₁) (.inl b₂) (path 1) - Bcoord Ψ i (.inl b₁) (.inl b₂) (path 0) =
        ∑ γ : FarWIdx I, Hcoord g j Ψ i γ b₁ b₂ ((xb, Ut, Vt), (c_u, c_v)) *
          farWEquiv g j (xb, Ut, Vt) γ := by
    intro b₁ b₂
    have hB_cd := Bcoord_contDiffOn hU hΨ i (.inl b₁) (.inl b₂)
    have hd : ∀ s ∈ Set.uIcc (0 : ℝ) 1,
        HasDerivAt (fun t => Bcoord Ψ i (.inl b₁) (.inl b₂) (path t))
          (fderiv ℝ (Bcoord Ψ i (.inl b₁) (.inl b₂)) (path s) (xb, Ut, Vt)) s := by
      intro s hs
      have hs' : s ∈ Icc (0 : ℝ) 1 := by simpa [Set.uIcc_of_le (zero_le_one : (0 : ℝ) ≤ 1)] using hs
      have hdiff := (hB_cd.contDiffAt ((isOpen_segOpen hU).mem_nhds (hpath_mem s hs'))).differentiableAt (by simp)
      exact hdiff.hasFDerivAt.comp_hasDerivAt s (hpath_deriv s)
    have hint_γ : ∀ γ : FarWIdx I,
        IntervalIntegrable (fun s => fderiv ℝ (Bcoord Ψ i (.inl b₁) (.inl b₂)) (path s) (farWVec g j γ) *
          farWEquiv g j (xb, Ut, Vt) γ) volume 0 1 := by
      intro γ
      have hDB := (hB_cd.fderiv_of_isOpen (isOpen_segOpen hU) (m := 0) (by simp)).clm_apply
        (contDiffOn_const (c := farWVec g j γ))
      have hcont : ContinuousOn (fun s =>
          fderiv ℝ (Bcoord Ψ i (.inl b₁) (.inl b₂)) (path s) (farWVec g j γ) *
            farWEquiv g j (xb, Ut, Vt) γ) (Icc (0 : ℝ) 1) :=
        (hDB.continuousOn.comp
          (continuous_id.smul continuous_const |>.prod_mk
            ((continuous_const.add (continuous_id.smul continuous_const)).prod_mk
              (continuous_const.add (continuous_id.smul continuous_const)))).continuousOn
          hpath_mem).mul continuousOn_const
      exact hcont.intervalIntegrable_of_Icc zero_le_one
    have hdeq : ∀ s : ℝ, fderiv ℝ (Bcoord Ψ i (.inl b₁) (.inl b₂)) (path s) (xb, Ut, Vt) =
        ∑ γ : FarWIdx I,
          fderiv ℝ (Bcoord Ψ i (.inl b₁) (.inl b₂)) (path s) (farWVec g j γ) *
            farWEquiv g j (xb, Ut, Vt) γ := by
      intro s
      conv_lhs => rw [farW_decomp g j (xb, Ut, Vt)]
      simp [map_sum, _root_.map_smul, smul_eq_mul, mul_comm]
    have hint : IntervalIntegrable
        (fun s => fderiv ℝ (Bcoord Ψ i (.inl b₁) (.inl b₂)) (path s) (xb, Ut, Vt)) volume 0 1 := by
      simp_rw [hdeq]
      exact intervalIntegrable_finset_sum_01 Finset.univ _ fun γ _ => hint_γ γ
    rw [← intervalIntegral.integral_eq_sub_of_hasDerivAt hd hint]
    simp_rw [hdeq]
    rw [integral_finset_sum_01 Finset.univ
      (fun γ s => fderiv ℝ (Bcoord Ψ i (.inl b₁) (.inl b₂)) (path s) (farWVec g j γ) *
        farWEquiv g j (xb, Ut, Vt) γ)
      (fun γ _ => hint_γ γ)]
    refine Finset.sum_congr rfl fun γ _ => ?_
    rw [intervalIntegral.integral_mul_const]; rfl
  have h1 : (∑ b₁, ∑ b₂, (c_v b₁ * c_v b₂) * Bcoord Ψ i (.inl b₁) (.inl b₂) (xb, U_tot, V_tot)) =
      ∑ b₁, ∑ b₂, (c_v b₁ * c_v b₂) *
        (Bcoord Ψ i (.inl b₁) (.inl b₂) (path 1) - Bcoord Ψ i (.inl b₁) (.inl b₂) (path 0)) := by
    have hsub : (∑ b₁, ∑ b₂, (c_v b₁ * c_v b₂) * Bcoord Ψ i (.inl b₁) (.inl b₂) (path 1)) -
        (∑ b₁, ∑ b₂, (c_v b₁ * c_v b₂) * Bcoord Ψ i (.inl b₁) (.inl b₂) (path 0)) =
        ∑ b₁, ∑ b₂, (c_v b₁ * c_v b₂) *
          (Bcoord Ψ i (.inl b₁) (.inl b₂) (path 1) - Bcoord Ψ i (.inl b₁) (.inl b₂) (path 0)) := by
      rw [← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun b₁ _ => ?_
      rw [← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun b₂ _ => by ring
    have hp1 : path 1 = (xb, U_tot, V_tot) := by simp only [path, one_smul, U_tot, V_tot]
    rw [← hsub, hvan_sum, sub_zero, hp1]
  rw [h1]
  simp_rw [hftc, Finset.mul_sum]
  calc (∑ b₁ : G.UnitFrame (I := I), ∑ b₂ : G.UnitFrame (I := I), ∑ γ : FarWIdx I,
        (c_v b₁ * c_v b₂) *
          (Hcoord g j Ψ i γ b₁ b₂ ((xb, Ut, Vt), (c_u, c_v)) * farWEquiv g j (xb, Ut, Vt) γ))
      = ∑ b₁ : G.UnitFrame (I := I), ∑ γ : FarWIdx I, ∑ b₂ : G.UnitFrame (I := I),
          (c_v b₁ * c_v b₂) *
            (Hcoord g j Ψ i γ b₁ b₂ ((xb, Ut, Vt), (c_u, c_v)) * farWEquiv g j (xb, Ut, Vt) γ) := by
        refine Finset.sum_congr rfl fun b₁ _ => Finset.sum_comm
    _ = ∑ γ : FarWIdx I, ∑ b₁ : G.UnitFrame (I := I), ∑ b₂ : G.UnitFrame (I := I),
          (c_v b₁ * c_v b₂) *
            (Hcoord g j Ψ i γ b₁ b₂ ((xb, Ut, Vt), (c_u, c_v)) * farWEquiv g j (xb, Ut, Vt) γ) :=
        Finset.sum_comm

end ImplicitAtlas.Impl.Full.GW.AtlasRegularity.GeometricFamily.Residual.Diff.Neck.Rem.Sobolev
