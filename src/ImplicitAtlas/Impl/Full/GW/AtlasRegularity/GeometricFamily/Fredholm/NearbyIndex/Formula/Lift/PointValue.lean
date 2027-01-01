import ImplicitAtlas.Impl.Full.GW.AtlasRegularity.GeometricFamily.Fredholm.NearbyIndex.Formula.Lift.Defs
import ImplicitAtlas.Impl.Full.EL.SobolevChartCalculus.PullbackMeasure.Basic

/-!
# From Sobolev Membership of `coordField` to `x ∈ Set.range inc.i`

Given `x : (w.f p).X` whose coordinate readout `s := coordField g w p B x` is continuous on every
chart target and lies in `sobolevSections B.bundle.S B.bundle.T g.D.k 2`, realizes `s` in `Wsp`,
verifies the nodal matching and tangency constraints via `IsPointValue`, and concludes
`x ∈ Set.range inc.i`.
-/

noncomputable section

open scoped Manifold ContDiff Topology
open MeasureTheory Set Filter
open ImplicitAtlas.Full ImplicitAtlas.Full.GW ImplicitAtlas.Full.GW.AtlasFamily
open ImplicitAtlas.Full.GW.AtlasFamily.FredholmParts.Index.FormulaParts
open ImplicitAtlas.Full.AN ImplicitAtlas.Full.EL ImplicitAtlas.Full.DM

namespace ImplicitAtlas.Impl.Full.GW.AtlasRegularity.GeometricFamily.Fredholm.NearbyIndex.Formula.Lift

set_option maxHeartbeats 800000

variable {I : Context}

/-- If `RW.sec ξ₀` agrees a.e. with a compatible continuous section family `s` on every core,
then `IsPointValue B.bundle.S (RW.sec ξ₀) a z (s a (B.bundle.S.chart a z))` holds for EVERY
chart `a` containing `z`. -/
lemma isPointValue_of_ae_cores {g : G I} {p : g.D.P} (B : BundleData I g p)
    {Wsp : Type} [NormedAddCommGroup Wsp] [NormedSpace ℝ Wsp]
    (RW : SobolevRealization B.bundle.S B.bundle.T g.D.k 2 Wsp)
    {s : SectionFamily B.A (Fin (Module.finrank ℝ I.V))}
    (hs_compat : ∀ a b, ∀ y ∈ ((B.bundle.S.chart a).symm.trans (B.bundle.S.chart b)).source,
      s b (B.bundle.S.chart b ((B.bundle.S.chart a).symm y)) =
        Matrix.mulVec (B.bundle.T.trans a b ((B.bundle.S.chart a).symm y)) (s a y))
    (hs_cont : ∀ a, ContinuousOn (s a) (B.bundle.S.chart a).target)
    {ξ₀ : Wsp} (hξ : ∀ a, RW.sec ξ₀ a =ᵐ[volume.restrict (B.bundle.S.core a)] s a)
    (a : B.A) (z : (fibCurve g p).N) (hza : z ∈ (B.bundle.S.chart a).source) :
    IsPointValue B.bundle.S (RW.sec ξ₀) a z (s a (B.bundle.S.chart a z)) := by
  obtain ⟨b, hzb, hyb⟩ := B.bundle.S.core_cover z
  let Uab := ((B.bundle.S.chart a).symm.trans (B.bundle.S.chart b)).source
  let Uba := ((B.bundle.S.chart b).symm.trans (B.bundle.S.chart a)).source
  let Φ : PlaneCoord → PlaneCoord := fun y => B.bundle.S.chart b ((B.bundle.S.chart a).symm y)
  let Ψ : PlaneCoord → PlaneCoord := fun y' => B.bundle.S.chart a ((B.bundle.S.chart b).symm y')
  let V : Set PlaneCoord := Uab ∩ Φ ⁻¹' (B.bundle.S.core b)
  have hUab_open : IsOpen Uab := B.bundle.hasOpenOverlaps a b
  have hΦ_cd : ∀ r : ℕ, ContDiffOn ℝ r Φ Uab := fun r => B.bundle.smoothAtlas r a b
  have hΨ_cd : ∀ r : ℕ, ContDiffOn ℝ r Ψ Uba := fun r => B.bundle.smoothAtlas r b a
  have hV_open : IsOpen V :=
    (hΦ_cd 0).continuousOn.isOpen_inter_preimage hUab_open (B.bundle.S.isOpen_core b)
  have hy_mem_Uab : B.bundle.S.chart a z ∈ Uab :=
    ⟨(B.bundle.S.chart a).map_source hza, by
      change (B.bundle.S.chart a).symm (B.bundle.S.chart a z) ∈ (B.bundle.S.chart b).source
      rwa [(B.bundle.S.chart a).left_inv hza]⟩
  have hy_mem_V : B.bundle.S.chart a z ∈ V := by
    refine ⟨hy_mem_Uab, ?_⟩
    change B.bundle.S.chart b ((B.bundle.S.chart a).symm (B.bundle.S.chart a z)) ∈ B.bundle.S.core b
    rwa [(B.bundle.S.chart a).left_inv hza]
  obtain ⟨r, hr_pos, hr_sub⟩ := Metric.isOpen_iff.mp hV_open (B.bundle.S.chart a z) hy_mem_V
  let W : Set PlaneCoord := Metric.ball (B.bundle.S.chart a z) (r / 2)
  have hW_open : IsOpen W := Metric.isOpen_ball
  have hy_mem_W : B.bundle.S.chart a z ∈ W := Metric.mem_ball_self (by linarith)
  have hW_rc : IsChartRelCompact W V :=
    ⟨(isCompact_closedBall _ _).of_isClosed_subset isClosed_closure
      Metric.closure_ball_subset_closedBall,
     Metric.closure_ball_subset_closedBall.trans
       ((Metric.closedBall_subset_ball (by linarith)).trans hr_sub)⟩
  have hW_V : W ⊆ V := subset_closure.trans hW_rc.2
  have hW_sub_tgt : W ⊆ (B.bundle.S.chart a).target :=
    hW_V.trans (inter_subset_left.trans fun _ hy => hy.1)
  have hΦ_img : Φ '' V = B.bundle.S.core b ∩ Uba ∩ Ψ ⁻¹' V := by
    ext y'; constructor
    · rintro ⟨y, hyV, rfl⟩
      have hyab : y ∈ Uab := hyV.1
      set zy := (B.bundle.S.chart a).symm y
      have hzy_a : zy ∈ (B.bundle.S.chart a).source := (B.bundle.S.chart a).map_target hyab.1
      have hzy_b : zy ∈ (B.bundle.S.chart b).source := hyab.2
      refine ⟨⟨hyV.2, (B.bundle.S.chart b).map_source hzy_b, ?_⟩, ?_⟩
      · change (B.bundle.S.chart b).symm (B.bundle.S.chart b zy) ∈ (B.bundle.S.chart a).source
        rwa [(B.bundle.S.chart b).left_inv hzy_b]
      · change B.bundle.S.chart a ((B.bundle.S.chart b).symm (B.bundle.S.chart b zy)) ∈ V
        rw [(B.bundle.S.chart b).left_inv hzy_b]
        change B.bundle.S.chart a ((B.bundle.S.chart a).symm y) ∈ V
        rwa [(B.bundle.S.chart a).right_inv hyab.1]
    · rintro ⟨⟨hy'c, hy'ba⟩, hy'V⟩
      set zy' := (B.bundle.S.chart b).symm y'
      have hzy'_a : zy' ∈ (B.bundle.S.chart a).source := hy'ba.2
      refine ⟨Ψ y', hy'V, ?_⟩
      change B.bundle.S.chart b ((B.bundle.S.chart a).symm (B.bundle.S.chart a zy')) = y'
      rw [(B.bundle.S.chart a).left_inv hzy'_a]
      exact (B.bundle.S.chart b).right_inv hy'ba.1
  have hΦ_inv : ImplicitAtlas.Full.EL.Impl.SobolevChartCalculus.HasSmoothChartInverse V Φ := by
    refine ⟨?_, Ψ, fun r' => (hΨ_cd r').mono (by rw [hΦ_img]; exact inter_subset_left.trans inter_subset_right),
      fun y hy => ?_⟩
    · rw [hΦ_img]
      exact ((hΨ_cd 0).continuousOn.mono inter_subset_right).isOpen_inter_preimage
        ((B.bundle.S.isOpen_core b).inter (B.bundle.hasOpenOverlaps b a)) hV_open
    · set zy := (B.bundle.S.chart a).symm y
      have hzy_b : zy ∈ (B.bundle.S.chart b).source := hy.1.2
      change B.bundle.S.chart a ((B.bundle.S.chart b).symm (B.bundle.S.chart b zy)) = y
      rw [(B.bundle.S.chart b).left_inv hzy_b]
      exact (B.bundle.S.chart a).right_inv hy.1.1
  obtain ⟨M, -, hmap_le⟩ := ImplicitAtlas.Full.EL.Impl.SobolevChartCalculus.map_restrict_le
    V hV_open Φ (fun r' => (hΦ_cd r').mono inter_subset_left) hΦ_inv W hW_open hW_rc
    (B.bundle.S.core b) (B.bundle.S.isOpen_core b) (fun y hy => (hW_rc.2 hy).2)
  have hΦ_aem : AEMeasurable Φ (volume.restrict W) :=
    ((hΦ_cd 0).continuousOn.mono (hW_V.trans inter_subset_left)).aemeasurable hW_open.measurableSet
  have hpull : (fun y => RW.sec ξ₀ b (Φ y)) =ᵐ[volume.restrict W] (fun y => s b (Φ y)) := by
    have hsmul : RW.sec ξ₀ b =ᵐ[ENNReal.ofReal M • volume.restrict (B.bundle.S.core b)] s b := by
      by_cases hM : ENNReal.ofReal M = 0
      · simp [hM, Filter.EventuallyEq]
      · exact (Measure.ae_smul_measure_iff hM).2 (hξ b)
    have h1 : RW.sec ξ₀ b =ᵐ[Measure.map Φ (volume.restrict W)] s b :=
      Measure.ae_mono' (Measure.absolutelyContinuous_of_le hmap_le) hsmul
    exact ae_of_ae_map hΦ_aem h1
  have hcomp_ξ : ∀ᵐ y ∂volume.restrict W,
      RW.sec ξ₀ b (Φ y) =
        Matrix.mulVec (B.bundle.T.trans a b ((B.bundle.S.chart a).symm y)) (RW.sec ξ₀ a y) :=
    ae_restrict_of_ae_restrict_of_subset (hW_V.trans inter_subset_left) ((RW.mem ξ₀).1 a b)
  have hae_W : RW.sec ξ₀ a =ᵐ[volume.restrict W] s a := by
    filter_upwards [ae_restrict_mem hW_open.measurableSet, hpull, hcomp_ξ] with y hyW hpb hcx
    have hyab : y ∈ Uab := (hW_V hyW).1
    set zy := (B.bundle.S.chart a).symm y
    have hzy_a : zy ∈ (B.bundle.S.chart a).source := (B.bundle.S.chart a).map_target hyab.1
    have hzy_b : zy ∈ (B.bundle.S.chart b).source := hyab.2
    have h1 : Matrix.mulVec (B.bundle.T.trans a b zy) (RW.sec ξ₀ a y) =
        Matrix.mulVec (B.bundle.T.trans a b zy) (s a y) := by
      rw [← hcx, hpb, hs_compat a b y hyab]
    have h2 := congrArg (Matrix.mulVec (B.bundle.T.trans b a zy)) h1
    rw [Matrix.mulVec_mulVec, Matrix.mulVec_mulVec,
      B.bundle.T.trans_comp a b a zy hzy_a hzy_b hzy_a,
      B.bundle.T.trans_self a zy hzy_a, Matrix.one_mulVec, Matrix.one_mulVec] at h2
    exact h2
  exact ⟨hza, s a, W, hW_open, hy_mem_W, hW_sub_tgt, (hs_cont a).mono hW_sub_tgt, hae_W, rfl⟩

/-- If `coordField g w p B x` is continuous on every chart target and belongs to
`sobolevSections B.bundle.S B.bundle.T g.D.k 2`, then `x ∈ Set.range inc.i`. -/
theorem mem_range_inc_i_of_sobolev {g : G I} {w : W g} {p : g.D.P}
    (hsp : w.SpacesAt p) (B : BundleData I g p)
    {Wsp Ysp : Type} [NormedAddCommGroup Wsp] [NormedSpace ℝ Wsp] [CompleteSpace Wsp]
    [NormedAddCommGroup Ysp] [NormedSpace ℝ Ysp] [CompleteSpace Ysp]
    (RW : SobolevRealization B.bundle.S B.bundle.T g.D.k 2 Wsp)
    (RY : SobolevRealization B.bundle.S B.bundle.F (g.D.k - 1) 2 Ysp)
    (evP evM : Fin (fibCurve g p).numNodes → Wsp →L[ℝ] (Fin (Module.finrank ℝ I.V) → ℝ))
    (evQ : Fin g.D.S.stab.ℓ → Wsp →L[ℝ] (Fin (Module.finrank ℝ I.V) → ℝ))
    (inc : CanonicalInclusions I g w p B RW RY evP evM evQ)
    (hevP : ∀ i, IsPointEvaluation B.bundle.S RW.sec (B.pNode i).plusChart (B.pNode i).plus (evP i).toLinearMap)
    (hevM : ∀ i, IsPointEvaluation B.bundle.S RW.sec (B.pNode i).minusChart (B.pNode i).minus (evM i).toLinearMap)
    (hevQ : ∀ j, IsPointEvaluation B.bundle.S RW.sec (B.qMark j).chart (B.qMark j).pt (evQ j).toLinearMap)
    {x : (w.f p).X}
    (hcont : ∀ a, ContinuousOn (coordField g w p B x a) (B.bundle.S.chart a).target)
    (hsob : coordField g w p B x ∈ sobolevSections B.bundle.S B.bundle.T g.D.k 2) :
    x ∈ Set.range inc.i := by
  obtain ⟨ξ₀, hξ₀⟩ := RW.surj (coordField g w p B x) hsob
  have hpv : ∀ a z, z ∈ (B.bundle.S.chart a).source →
      IsPointValue B.bundle.S (RW.sec ξ₀) a z
        (coordField g w p B x a (B.bundle.S.chart a z)) :=
    isPointValue_of_ae_cores B RW (coordField_trans g w p B x) hcont hξ₀
  have hpv_eq : ∀ a z (hza : z ∈ (B.bundle.S.chart a).source),
      coordField g w p B x a (B.bundle.S.chart a z) =
        (B.e a z).symm (w.fld p x (point g p z)) := by
    intro a z hza
    dsimp only [coordField]
    rw [(B.bundle.S.chart a).left_inv hza]
  have hmem : ξ₀ ∈ continuousNodalSubspace B.pNode evP evM evQ B.TSub := by
    rw [mem_continuousNodalSubspace]
    refine ⟨fun i => ?_, fun j => ?_⟩
    · have hP : evP i ξ₀ = (B.e (B.pNode i).plusChart (B.pNode i).plus).symm
          (w.fld p x (point g p (B.pNode i).plus)) := by
        rw [← hpv_eq (B.pNode i).plusChart (B.pNode i).plus (B.pNode i).mem_plus]
        exact pointValue_unique (hevP i ξ₀) (hpv _ _ (B.pNode i).mem_plus)
      have hM : evM i ξ₀ = (B.e (B.pNode i).minusChart (B.pNode i).minus).symm
          (w.fld p x (point g p (B.pNode i).minus)) := by
        rw [← hpv_eq (B.pNode i).minusChart (B.pNode i).minus (B.pNode i).mem_minus]
        exact pointValue_unique (hevM i ξ₀) (hpv _ _ (B.pNode i).mem_minus)
      rw [hP, hM]
      apply (B.e (B.pNode i).minusChart (B.pNode i).minus).injective
      rw [B.pNode_glue i, ContinuousLinearEquiv.apply_symm_apply,
        ContinuousLinearEquiv.apply_symm_apply]
      unfold point
      rw [B.pNode_ν i]
    · have hQ : evQ j ξ₀ = (B.e (B.qMark j).chart (B.qMark j).pt).symm
          (w.fld p x (point g p (B.qMark j).pt)) := by
        rw [← hpv_eq (B.qMark j).chart (B.qMark j).pt (B.qMark j).mem]
        exact pointValue_unique (hevQ j ξ₀) (hpv _ _ (B.qMark j).mem)
      rw [hQ, B.TSub_eq j, ContinuousLinearEquiv.apply_symm_apply]
      have hpt : point g p (B.qMark j).pt = g.tip p j := B.qMark_ν j
      rw [hpt]
      exact (hsp.2.2.1 x).1 j
  refine ⟨(⟨ξ₀, hmem⟩, w.coeff p x), ?_⟩
  apply hsp.2.2.2.2.1
  refine Prod.ext ?_ (inc.i_coeff ⟨ξ₀, hmem⟩ (w.coeff p x))
  funext q
  obtain ⟨c, hc⟩ := (g.D.S.P.realise (g.D.base p)).surjective q
  obtain ⟨z, hz⟩ := (fibCurve g p).ν_surjective c
  have hzq : point g p z = q := by unfold point; rw [hz, hc]
  obtain ⟨a, hza⟩ := B.bundle.S.cover z
  have h1 := inc.i_fld ⟨ξ₀, hmem⟩ (w.coeff p x) a z hza
  have h2 := hpv a z hza
  have heq := pointValue_unique h1 h2
  rw [hpv_eq a z hza] at heq
  have heq' := (B.e a z).symm.injective heq
  change w.fld p (inc.i (⟨ξ₀, hmem⟩, w.coeff p x)) (point g p z) = w.fld p x (point g p z) at heq'
  rwa [hzq] at heq'

end ImplicitAtlas.Impl.Full.GW.AtlasRegularity.GeometricFamily.Fredholm.NearbyIndex.Formula.Lift
end
