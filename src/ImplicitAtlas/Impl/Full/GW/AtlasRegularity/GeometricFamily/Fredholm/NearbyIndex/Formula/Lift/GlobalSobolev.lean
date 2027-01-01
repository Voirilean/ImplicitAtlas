import ImplicitAtlas.Impl.Full.GW.AtlasRegularity.GeometricFamily.Fredholm.NearbyIndex.Formula.Lift.PointValue
import ImplicitAtlas.Impl.Full.GW.AtlasRegularity.GeometricFamily.Fredholm.NearbyIndex.Formula.Lift.NodeLoc
import ImplicitAtlas.Impl.Full.XP.Completion.FredholmAnalysis.FloerOperatorFredholm.Approximation.Perturbation.Models.Local

/-!
# Global Sobolev Gluing and Main Conditional Theorem `proved_of_smooth`

Glues the local `W^{k,2}` regularity at regular points (`RegularLoc.regular_local_sobolev`,
covering both the compact core and all smoothed necks `p.1 j ≠ 0`) and at unsmoothed node
preimages (`NodeLoc.node_local_sobolev`, covering `p.1 j = 0` via `ChartNodeRemovability`) across
every chart core `B.bundle.S.core a` using `isChartSobolev_of_compact_local` and smooth bundle
chart changes, then concludes `x ∈ Set.range inc.i` via `PointValue.mem_range_inc_i_of_sobolev`.

The sole hypothesis beyond `BundleData` is `FrameSmooth B` (smoothness of `B.e`), cleanly factored
so that once `BundleData` carries `e_smooth`, `Basic.proved` is a one-line instantiation.
-/

noncomputable section

open scoped Manifold ContDiff Topology ENNReal
open MeasureTheory Set Metric Filter
open ImplicitAtlas.Full ImplicitAtlas.Full.GW ImplicitAtlas.Full.GW.AtlasFamily
open ImplicitAtlas.Full.GW.AtlasFamily.FredholmParts.Index.FormulaParts
open ImplicitAtlas.Full.AN ImplicitAtlas.Full.EL ImplicitAtlas.Full.DM

namespace ImplicitAtlas.Impl.Full.GW.AtlasRegularity.GeometricFamily.Fredholm.NearbyIndex.Formula.Lift

variable {I : Context}

private lemma isSobolevExponent_two_gs : IsSobolevExponent (2 : ℝ≥0∞) :=
  ⟨by norm_num, ENNReal.ofNat_lt_top⟩

/-- Pull back local `W^{k,2}` regularity of `coordField` from a chart `b` to an overlapping
chart `a` around `y₀ ∈ (B.bundle.S.chart a).target` with `B.bundle.S.chart b z₀ ∈ V_b`. -/
private lemma pullback_coordField_chart {g : G I} {w : W g} {p : g.D.P}
    (B : BundleData I g p) (x : (w.f p).X) (a b : B.A)
    {y₀ : PlaneCoord} (hy₀ : y₀ ∈ (B.bundle.S.chart a).target)
    {Vb : Set PlaneCoord} (hVb_open : IsOpen Vb) (hVb_tgt : Vb ⊆ (B.bundle.S.chart b).target)
    (hz₀_b : (B.bundle.S.chart a).symm y₀ ∈ (B.bundle.S.chart b).source)
    (hy₀'_mem : B.bundle.S.chart b ((B.bundle.S.chart a).symm y₀) ∈ Vb)
    (hVb_sob : IsChartSobolevVec Vb g.D.k 2 (coordField g w p B x b)) :
    ∃ V : Set PlaneCoord, IsOpen V ∧ y₀ ∈ V ∧
      IsChartSobolevVec V g.D.k 2 (coordField g w p B x a) := by
  let Uab := ((B.bundle.S.chart a).symm.trans (B.bundle.S.chart b)).source
  let Uba := ((B.bundle.S.chart b).symm.trans (B.bundle.S.chart a)).source
  let Φ : PlaneCoord → PlaneCoord := fun y => B.bundle.S.chart b ((B.bundle.S.chart a).symm y)
  let Ψ : PlaneCoord → PlaneCoord := fun y' => B.bundle.S.chart a ((B.bundle.S.chart b).symm y')
  let Ω : Set PlaneCoord := Uab ∩ Φ ⁻¹' Vb
  have hUab_open : IsOpen Uab := B.bundle.hasOpenOverlaps a b
  have hΦ_cd : ∀ r : ℕ, ContDiffOn ℝ r Φ Uab := fun r => B.bundle.smoothAtlas r a b
  have hΩ_open : IsOpen Ω := (hΦ_cd 0).continuousOn.isOpen_inter_preimage hUab_open hVb_open
  have hy₀Ω : y₀ ∈ Ω := ⟨⟨hy₀, hz₀_b⟩, hy₀'_mem⟩
  have hΦ_img : Φ '' Ω = Vb ∩ Uba ∩ Ψ ⁻¹' Ω := by
    ext y'; constructor
    · rintro ⟨y, hyΩ, rfl⟩
      have hyab : y ∈ Uab := hyΩ.1
      have hzb : (B.bundle.S.chart a).symm y ∈ (B.bundle.S.chart b).source := hyab.2
      refine ⟨⟨hyΩ.2, (B.bundle.S.chart b).map_source hzb, ?_⟩, ?_⟩
      · change (B.bundle.S.chart b).symm (B.bundle.S.chart b ((B.bundle.S.chart a).symm y)) ∈
          (B.bundle.S.chart a).source
        rw [(B.bundle.S.chart b).left_inv hzb]
        exact (B.bundle.S.chart a).map_target hyab.1
      · change B.bundle.S.chart a ((B.bundle.S.chart b).symm
          (B.bundle.S.chart b ((B.bundle.S.chart a).symm y))) ∈ Ω
        rw [(B.bundle.S.chart b).left_inv hzb, (B.bundle.S.chart a).right_inv hyab.1]
        exact hyΩ
    · rintro ⟨⟨hy'Vb, hy'ba⟩, hy'Ω⟩
      have hza : (B.bundle.S.chart b).symm y' ∈ (B.bundle.S.chart a).source := hy'ba.2
      refine ⟨Ψ y', hy'Ω, ?_⟩
      dsimp only [Φ, Ψ]
      rw [(B.bundle.S.chart a).left_inv hza, (B.bundle.S.chart b).right_inv (hVb_tgt hy'Vb)]
  have hΨ_cd : ∀ r : ℕ, ContDiffOn ℝ r Ψ Uba := fun r => B.bundle.smoothAtlas r b a
  have hΦ_inv : ImplicitAtlas.Full.EL.Impl.SobolevChartCalculus.HasSmoothChartInverse Ω Φ := by
    refine ⟨?_, Ψ, fun r => (hΨ_cd r).mono (by rw [hΦ_img]; exact inter_subset_left.trans inter_subset_right),
      fun y hy => ?_⟩
    · rw [hΦ_img]
      exact ((hΨ_cd 0).continuousOn.mono inter_subset_right).isOpen_inter_preimage
        (hVb_open.inter (B.bundle.hasOpenOverlaps b a)) hΩ_open
    · have hzb : (B.bundle.S.chart a).symm y ∈ (B.bundle.S.chart b).source := hy.1.2
      dsimp only [Φ, Ψ]
      rw [(B.bundle.S.chart b).left_inv hzb, (B.bundle.S.chart a).right_inv hy.1.1]
  obtain ⟨r, hr_pos, hr_sub⟩ := Metric.isOpen_iff.mp hΩ_open y₀ hy₀Ω
  let V : Set PlaneCoord := Metric.ball y₀ (r / 2)
  have hV_rc : IsChartRelCompact V Ω :=
    ⟨(isCompact_closedBall y₀ (r / 2)).of_isClosed_subset isClosed_closure
      Metric.closure_ball_subset_closedBall,
     Metric.closure_ball_subset_closedBall.trans ((Metric.closedBall_subset_ball (by linarith)).trans hr_sub)⟩
  obtain ⟨_, _, V', hV'_open, hV'_rc, _, hpull⟩ :=
    ImplicitAtlas.Full.EL.Impl.SobolevChartCalculus.chartCalculus.2.1
      (Fin (Module.finrank ℝ I.V)) Ω Vb hΩ_open hVb_open Φ
      (fun r' => (hΦ_cd r').mono inter_subset_left) (fun _ h => h.2) hΦ_inv
      g.D.k 2 isSobolevExponent_two_gs V Metric.isOpen_ball hV_rc
  have hV'_sob : IsChartSobolevVec V' g.D.k 2 (coordField g w p B x b) :=
    ImplicitAtlas.Full.EL.Impl.SobolevSectionsBanach.Algebra.isChartSobolevVec_restrict
      Vb V' hV'_open (subset_closure.trans hV'_rc.2) g.D.k 2 hVb_sob
  have hpull_sob := (hpull _ hV'_sob).1
  let M : PlaneCoord → Matrix (Fin (Module.finrank ℝ I.V)) (Fin (Module.finrank ℝ I.V)) ℝ :=
    fun y => B.bundle.T.trans b a ((B.bundle.S.chart a).symm y)
  have hM_cd : ∀ r' : ℕ, ContDiffOn ℝ r' (fun y i j => M y i j) Ω := fun r' => by
    have hT_ba := B.bundle.smoothT r' b a
    have hΦ_Ω : ContDiffOn ℝ r' Φ Ω := (hΦ_cd r').mono inter_subset_left
    have hcomp := hT_ba.comp hΦ_Ω (fun y hy => by
      have hzb : (B.bundle.S.chart a).symm y ∈ (B.bundle.S.chart b).source := hy.1.2
      refine ⟨(B.bundle.S.chart b).map_source hzb, ?_⟩
      change (B.bundle.S.chart b).symm (B.bundle.S.chart b ((B.bundle.S.chart a).symm y)) ∈
        (B.bundle.S.chart a).source
      rw [(B.bundle.S.chart b).left_inv hzb]
      exact (B.bundle.S.chart a).map_target hy.1.1)
    refine hcomp.congr fun y hy => ?_
    have hzb : (B.bundle.S.chart a).symm y ∈ (B.bundle.S.chart b).source := hy.1.2
    ext i j
    change B.bundle.T.trans b a ((B.bundle.S.chart a).symm y) i j =
      B.bundle.T.trans b a ((B.bundle.S.chart b).symm (B.bundle.S.chart b ((B.bundle.S.chart a).symm y))) i j
    rw [(B.bundle.S.chart b).left_inv hzb]
  obtain ⟨_, _, hmul⟩ := ImplicitAtlas.Full.EL.Impl.SobolevChartCalculus.chartCalculus.2.2.1
    (Fin (Module.finrank ℝ I.V)) Ω hΩ_open M hM_cd g.D.k 2 isSobolevExponent_two_gs V
    Metric.isOpen_ball hV_rc
  have hV_Ω : V ⊆ Ω := subset_closure.trans hV_rc.2
  have hEqV : EqOn (fun y => (M y).mulVec (coordField g w p B x b (Φ y)))
      (coordField g w p B x a) V := by
    intro y hy
    have hyab : y ∈ Uab := (hV_Ω hy).1
    set zy := (B.bundle.S.chart a).symm y
    have hzy_a : zy ∈ (B.bundle.S.chart a).source := (B.bundle.S.chart a).map_target hyab.1
    have hzy_b : zy ∈ (B.bundle.S.chart b).source := hyab.2
    dsimp only [M, Φ]
    rw [coordField_trans g w p B x a b hyab, Matrix.mulVec_mulVec,
      B.bundle.T.trans_comp a b a zy hzy_a hzy_b hzy_a,
      B.bundle.T.trans_self a zy hzy_a, Matrix.one_mulVec]
  refine ⟨V, Metric.isOpen_ball, Metric.mem_ball_self (by linarith), fun i => ?_⟩
  exact (ImplicitAtlas.Full.EL.Impl.SobolevChartCalculus.chartCalculus.1 V Metric.isOpen_ball
    g.D.k 2 isSobolevExponent_two_gs _ _
    ((ae_restrict_mem Metric.isOpen_ball.measurableSet).mono fun y hy => congrFun (hEqV hy) i)
    ((hmul _ hpull_sob).1 i)).1

/-- Full proof of `EllipticLift` parameterized by `FrameSmooth B` (smoothness of `B.e`). -/
theorem proved_of_smooth
    (hsmooth : ∀ {I : Context} {g : G I} {p : g.D.P} (B : BundleData I g p), FrameSmooth B) :
    EllipticLift := by
  intro I g w hg hw
  obtain ⟨C_emb, r_emb, hC_emb, hr_emb, hemb⟩ := hw.2.2.2.2.1
  filter_upwards [hg.1.2.2.2.2.2.2.2.2.2.2.2.2.1.mem_nhds hg.1.2.2.2.2.2.2.2.2.2.2.2.2.2.1,
    hw.2.2.2.2.2, hemb] with p hp hwp hemb_p
  intro B Wsp Ysp _ _ _ _ _ _ RW RY evP evM evQ inc hevP hevM hevQ x hDx
  obtain ⟨η, hη⟩ := hDx
  have hsp : w.SpacesAt p := hwp.1
  have heq : w.EquationAt p := hwp.2.1
  have hdom_ball : ∀ ξ : (w.f p).X, ‖ξ‖ ≤ r_emb → ξ ∈ w.dom p := fun ξ hξ => (hemb_p ξ).1 hξ
  have hemb_node := (hemb_p x).2.2.2
  have hsm : FrameSmooth B := hsmooth B
  -- Step 1: `coordField g w p B x a` is continuous on `(B.bundle.S.chart a).target` for every `a`.
  have hcont : ∀ a, ContinuousOn (coordField g w p B x a) (B.bundle.S.chart a).target := by
    intro a y₀ hy₀
    by_cases hreg : (point g p ((B.bundle.S.chart a).symm y₀)).val ∈ g.D.reg
    · obtain ⟨V, hV_open, hy₀V, _, hV_cont, _, _⟩ :=
        regular_local_sobolev hg hp hsp B hsm x a hy₀ hreg
      exact (hV_cont.continuousAt (hV_open.mem_nhds hy₀V)).continuousWithinAt
    · exact (node_continuousAt hg hp hsp B hC_emb hemb_node a hy₀ hreg).continuousWithinAt
  -- Step 2: `coordField g w p B x` belongs to `sobolevSections B.bundle.S B.bundle.T g.D.k 2`.
  have hsob : coordField g w p B x ∈ sobolevSections B.bundle.S B.bundle.T g.D.k 2 := by
    refine ⟨coordField_compatible g w p B x, fun a i => ?_⟩
    refine ImplicitAtlas.Impl.Full.XP.Completion.FredholmAnalysis.FloerOperatorFredholm.Approximation.Perturbation.Models.isChartSobolev_of_compact_local
      (B.bundle.S.isOpen_core a) (B.bundle.S.relCompact_core a).1 fun y₀ hy₀_cl => ?_
    have hy₀_tgt : y₀ ∈ (B.bundle.S.chart a).target := (B.bundle.S.relCompact_core a).2 hy₀_cl
    by_cases hreg : (point g p ((B.bundle.S.chart a).symm y₀)).val ∈ g.D.reg
    · obtain ⟨V, hV_open, hy₀V, _, _, _, hV_sob⟩ :=
        regular_local_sobolev hg hp hsp B hsm x a hy₀_tgt hreg
      exact ⟨V, hV_open, hy₀V, hV_sob i⟩
    · set z₀ := (B.bundle.S.chart a).symm y₀
      obtain ⟨b, hz₀_b, hy₀'_core⟩ := B.bundle.S.core_cover z₀
      have hnotreg_b : (point g p ((B.bundle.S.chart b).symm (B.bundle.S.chart b z₀))).val ∉ g.D.reg := by
        rwa [(B.bundle.S.chart b).left_inv hz₀_b]
      obtain ⟨Vb, hVb_open, hy₀'_Vb, hVb_core, hVb_sob⟩ :=
        node_local_sobolev hg hp hsp heq hC_emb hr_emb hdom_ball B hsm RW RY evP evM evQ inc
          hη.symm hemb_node b hy₀'_core hnotreg_b
      obtain ⟨V, hV_open, hy₀V, hV_sob⟩ := pullback_coordField_chart B x a b hy₀_tgt
        hVb_open (hVb_core.trans (subset_closure.trans (B.bundle.S.relCompact_core b).2))
        hz₀_b hy₀'_Vb hVb_sob
      exact ⟨V, hV_open, hy₀V, hV_sob i⟩
  -- Step 3: Realize `coordField g w p B x` in `Wsp` and identify with `x` via `inc.i`.
  exact mem_range_inc_i_of_sobolev hsp B RW RY evP evM evQ inc hevP hevM hevQ hcont hsob

end ImplicitAtlas.Impl.Full.GW.AtlasRegularity.GeometricFamily.Fredholm.NearbyIndex.Formula.Lift
end
