import ImplicitAtlas.Impl.Full.XP.Completion.FredholmAnalysis.FloerBridge.Geometry

/-!
# Qualitative chart Sobolev calculus used by the EL04 bridge

Pardon, arXiv:1309.2370v6, Appendix B.4 and Remark C.4.2.
-/

noncomputable section

namespace ImplicitAtlas.Impl.Full.XP.Completion.FredholmAnalysis.FloerBridge

open MeasureTheory Set Filter ImplicitAtlas.Full.EL ImplicitAtlas.Full.AN
open ImplicitAtlas.Impl.Full.XP.TerminalAnalysis.RecoveredFredholm.FloerEndMap
open ImplicitAtlas.Full.EL.Impl.SobolevChartCalculus
open scoped ENNReal Topology ContDiff Manifold

theorem two_exponent : IsSobolevExponent 2 := ⟨by norm_num, by norm_num⟩

theorem sob_restrict {U V : Set PlaneCoord} (hU : IsOpen U) (hV : IsOpen V) (h : V ⊆ U) {k : ℕ}
    {f : PlaneCoord → ℝ} (hf : IsChartSobolev U k 2 f) : IsChartSobolev V k 2 f := by
  obtain ⟨G, hG⟩ := hf
  exact ⟨G, fun ab hab => ⟨Tube.word_restrict hV hU h _ _ _ (hG ab hab).1,
    (hG ab hab).2.mono_measure (Measure.restrict_mono h le_rfl)⟩⟩

theorem sob_ae {U : Set PlaneCoord} (hU : IsOpen U) {k : ℕ} {f g : PlaneCoord → ℝ}
    (hf : IsChartSobolev U k 2 f) (h : f =ᵐ[volume.restrict U] g) : IsChartSobolev U k 2 g :=
  (chartCalculus.1 U hU k 2 two_exponent f g h hf).1

theorem weak_zero_fn (U : Set PlaneCoord) (v : PlaneCoord) :
    chartWeakDeriv U v (fun _ => (0 : ℝ)) (fun _ => 0) :=
  ⟨locallyIntegrableOn_zero, locallyIntegrableOn_zero, fun φ _ => by simp⟩

theorem word_zero_fn (U : Set PlaneCoord) :
    ∀ w : List PlaneCoord, chartWeakDerivWord U w (fun _ => (0 : ℝ)) (fun _ => 0)
  | [] => EventuallyEq.rfl
  | v :: w => ⟨_, word_zero_fn U w, weak_zero_fn U v⟩

theorem sob_zero_fn (U : Set PlaneCoord) (k : ℕ) : IsChartSobolev U k 2 (fun _ => (0 : ℝ)) :=
  ⟨fun _ _ => 0, fun _ _ => ⟨word_zero_fn U _, zero_memℒp⟩⟩

theorem relCompact_ball {z : PlaneCoord} {r : ℝ} {U : Set PlaneCoord} (hr : 0 < r)
    (h : Metric.closedBall z (2 * r) ⊆ U) : IsChartRelCompact (Metric.ball z r) U :=
  ⟨(isCompact_closedBall z r).of_isClosed_subset isClosed_closure
      Metric.closure_ball_subset_closedBall,
    Metric.closure_ball_subset_closedBall.trans
      ((Metric.closedBall_subset_closedBall (by linarith)).trans h)⟩

theorem exists_ball {U : Set PlaneCoord} (hU : IsOpen U) {z : PlaneCoord} (hz : z ∈ U) :
    ∃ r : ℝ, 0 < r ∧ Metric.closedBall z (2 * r) ⊆ U := by
  obtain ⟨e, he, h⟩ := Metric.isOpen_iff.1 hU z hz
  exact ⟨e / 3, by linarith, (Metric.closedBall_subset_ball (by linarith)).trans h⟩

/-- Multiplication by a smooth rectangular coefficient on a relatively compact open set. -/
theorem sob_clm {α β : Type} [Fintype α] [DecidableEq α] [Fintype β] [DecidableEq β]
    {U W : Set PlaneCoord} (hU : IsOpen U) (hW : IsOpen W) (hWU : IsChartRelCompact W U)
    (A : PlaneCoord → ((α → ℝ) →L[ℝ] (β → ℝ))) (hA : ∀ r : ℕ, ContDiffOn ℝ r A U) {k : ℕ}
    {f : PlaneCoord → α → ℝ} (hf : ∀ i, IsChartSobolev W k 2 (fun y => f y i)) (j : β) :
    IsChartSobolev W k 2 (fun y => A y (f y) j) := by
  set M : PlaneCoord → Matrix (α ⊕ β) (α ⊕ β) ℝ := fun y =>
    Matrix.fromBlocks 0 0 (Matrix.of fun j i => A y (Pi.single i 1) j) 0 with hM
  have hMs : ∀ r : ℕ, ContDiffOn ℝ r (fun x i j => M x i j) U := by
    intro r
    refine contDiffOn_pi.2 fun a => contDiffOn_pi.2 fun b => ?_
    cases a with
    | inl a => cases b <;> exact contDiffOn_const
    | inr a =>
      cases b with
      | inl b =>
        have h := (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : β => ℝ) a).contDiff.comp_contDiffOn
          ((hA r).clm_apply (contDiffOn_const (c := (Pi.single b 1 : α → ℝ))))
        exact h
      | inr b => exact contDiffOn_const
  obtain ⟨C, -, hC⟩ := chartCalculus.2.2.1 (α ⊕ β) U hU M hMs k 2 two_exponent W hW hWU
  set f' : PlaneCoord → α ⊕ β → ℝ := fun y => Sum.elim (f y) 0 with hf'
  have hf's : IsChartSobolevVec W k 2 f' := by
    intro i
    cases i with
    | inl i => exact hf i
    | inr i => exact sob_zero_fn W k
  have h := (hC f' hf's).1 (Sum.inr j)
  have e : (fun y => (M y).mulVec (f' y) (Sum.inr j)) = fun y => A y (f y) j := by
    funext y
    have hsum : f y = ∑ i, f y i • (Pi.single i 1 : α → ℝ) := by
      conv_lhs => rw [← Finset.univ_sum_single (f y)]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [← Pi.single_smul, smul_eq_mul, mul_one]
    conv_rhs => rw [hsum, map_sum, Finset.sum_apply]
    rw [Matrix.mulVec, dotProduct, Fintype.sum_sum_type]
    simp only [hM, hf', Matrix.fromBlocks_apply₂₁, Matrix.fromBlocks_apply₂₂, Matrix.of_apply,
      Matrix.zero_apply, zero_mul, Finset.sum_const_zero, add_zero, Sum.elim_inl]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [_root_.map_smul, Pi.smul_apply, smul_eq_mul, mul_comm]
  rw [e] at h
  exact h

theorem chartInverse_sub {lift : PlaneCoord → PlaneCoord} {U : Set PlaneCoord}
    (L : LocalLift lift U) {W : Set PlaneCoord} (hW : IsOpen W) (h : W ⊆ L.V) :
    HasSmoothChartInverse W L.f := by
  refine ⟨?_, L.g, fun r => (L.smooth_g r).mono (image_subset _ h),
    fun z hz => L.left_inv (h hz)⟩
  have e : L.f '' W = L.f '' L.V ∩ L.g ⁻¹' W := by
    ext y
    constructor
    · rintro ⟨z, hz, rfl⟩
      exact ⟨⟨z, h hz, rfl⟩, by rw [mem_preimage, L.left_inv (h hz)]; exact hz⟩
    · rintro ⟨hy, hg⟩
      exact ⟨L.g y, hg, L.f_g hy⟩
  rw [e]
  exact (L.smooth_g 0).continuousOn.isOpen_inter_preimage L.isOpen_image hW

/-- Pull-back by a smooth map with invertible derivative, near a point. -/
theorem sob_comp {U : Set PlaneCoord} (hU : IsOpen U) {Φ : PlaneCoord → PlaneCoord}
    (hΦ : ContDiffOn ℝ ∞ Φ U) (hbij : ∀ z ∈ U, Function.Bijective (fderiv ℝ Φ z))
    {z0 : PlaneCoord} (hz0 : z0 ∈ U) {Wt : Set PlaneCoord} (hWt : IsOpen Wt) (h0 : Φ z0 ∈ Wt) :
    ∃ V : Set PlaneCoord, IsOpen V ∧ z0 ∈ V ∧ V ⊆ U ∧ Set.MapsTo Φ V Wt ∧
      ∀ (k : ℕ) (f : PlaneCoord → ℝ), IsChartSobolev Wt k 2 f →
        IsChartSobolev V k 2 (fun y => f (Φ y)) := by
  obtain ⟨L, hzL, hLf⟩ := exists_diffeoLift hU hΦ hbij hz0
  have hVo : IsOpen (L.V ∩ Φ ⁻¹' Wt) :=
    ((hΦ.continuousOn).mono L.V_sub).isOpen_inter_preimage L.isOpen_V hWt
  have hinv : HasSmoothChartInverse (L.V ∩ Φ ⁻¹' Wt) Φ := by
    have h := chartInverse_sub L hVo inter_subset_left
    rwa [hLf] at h
  have hz : z0 ∈ L.V ∩ Φ ⁻¹' Wt := ⟨hzL, h0⟩
  obtain ⟨r, hr, hball⟩ := exists_ball hVo hz
  have hsub : Metric.ball z0 r ⊆ L.V ∩ Φ ⁻¹' Wt :=
    (Metric.ball_subset_closedBall.trans (Metric.closedBall_subset_closedBall (by linarith))).trans
      hball
  refine ⟨Metric.ball z0 r, Metric.isOpen_ball, Metric.mem_ball_self hr,
    hsub.trans (inter_subset_left.trans L.V_sub), fun y hy => (hsub hy).2, fun k f hf => ?_⟩
  obtain ⟨C, -, V', hV', hV'W, -, hC⟩ := chartCalculus.2.1 Unit (L.V ∩ Φ ⁻¹' Wt) Wt hVo hWt Φ
    (fun n => (hΦ.mono (inter_subset_left.trans L.V_sub)).of_le (by exact_mod_cast le_top))
    (fun y hy => hy.2) hinv k 2 two_exponent (Metric.ball z0 r) Metric.isOpen_ball
    (relCompact_ball hr hball)
  have hf' : IsChartSobolevVec V' k 2 (fun y (_ : Unit) => f y) := fun _ =>
    sob_restrict hWt hV' (subset_closure.trans hV'W.2) hf
  exact (hC _ hf').1 ()

/-- Local Sobolev data on a neighbourhood of the closure give a Sobolev function. -/
theorem sob_local {U : Set PlaneCoord} (hU : IsOpen U) (hUc : IsCompact (closure U)) {k : ℕ}
    {f : PlaneCoord → ℝ}
    (h : ∀ z ∈ closure U, ∃ V : Set PlaneCoord, IsOpen V ∧ z ∈ V ∧
      ∃ g, IsChartSobolev V k 2 g ∧ f =ᵐ[volume.restrict (V ∩ U)] g) :
    IsChartSobolev U k 2 f := by
  classical
  choose V hV hzV g hg hfg using h
  obtain ⟨t, ht⟩ := hUc.elim_finite_subcover (fun z : closure U => V z.1 z.2)
    (fun z => hV z.1 z.2) (fun z hz => mem_iUnion.2 ⟨⟨z, hz⟩, hzV z hz⟩)
  refine (chartCalculus.2.2.2 t U hU (fun z => V z.1.1 z.1.2 ∩ U) (fun z => (hV _ _).inter hU)
    (fun y hy => ?_) k 2 two_exponent (fun z => g z.1.1 z.1.2)
    (fun z => sob_restrict (hV _ _) ((hV _ _).inter hU) inter_subset_left (hg _ _))
    f (fun z => hfg _ _)).1
  obtain ⟨z, hz⟩ := mem_iUnion.1 (ht (subset_closure hy))
  obtain ⟨hzt, hyz⟩ := mem_iUnion.1 hz
  exact mem_iUnion.2 ⟨⟨z, hzt⟩, hyz, hy⟩

end ImplicitAtlas.Impl.Full.XP.Completion.FredholmAnalysis.FloerBridge

end
