import ImplicitAtlas.Impl.Full.GW.AtlasRegularity.GeometricFamily.Fredholm.NearbyIndex.Formula.Lift.RegularLocAux
import ImplicitAtlas.Impl.Full.GW.AtlasRegularity.GeometricFamily.Decode.Regular.C1
import ImplicitAtlas.Impl.Full.GW.AtlasRegularity.GeometricFamily.Fredholm.CentralKernel.Cyl
import ImplicitAtlas.Impl.Full.EL.SobolevChartCalculus.Basic
import ImplicitAtlas.Impl.Full.EL.SobolevSectionsBanach.Algebra

/-!
# Local `W^{k,2}` and `C^2` Regularity at Regular Points

At every point `y₀ ∈ (B.bundle.S.chart a).target` whose fibre image lies in `g.D.reg`
(covering the compact core, punctured cylindrical ends, AND all smoothed necks `p.1 j ≠ 0`),
pulls back the weighted Sobolev regularity of `w.fld p x` from `Fibres.Cover.covers` and
`RegularLocAux.patch_field_sobolevLoc` into `B.bundle.S.chart a` and `B.e a` using `FrameSmooth B`.
-/

noncomputable section

open scoped Manifold ContDiff Topology ENNReal
open MeasureTheory Set Metric Filter
open ImplicitAtlas.Full ImplicitAtlas.Full.GW ImplicitAtlas.Full.GW.AtlasFamily
open ImplicitAtlas.Full.GW.AtlasFamily.FredholmParts.Index.FormulaParts
open ImplicitAtlas.Full.GW.AtlasFamilyFibresPieces
open ImplicitAtlas.Full.AN ImplicitAtlas.Full.EL ImplicitAtlas.Full.DM
open ImplicitAtlas.Impl.Full.GW.AtlasRegularity.GeometricFamily.Fibres.Cover
open ImplicitAtlas.Impl.Full.GW.AtlasRegularity.GeometricFamily.Decode.Regular
open ImplicitAtlas.Impl.Full.GW.AtlasRegularity.GeometricFamily.Fredholm.CentralKernel

namespace ImplicitAtlas.Impl.Full.GW.AtlasRegularity.GeometricFamily.Fredholm.NearbyIndex.Formula.Lift

variable {I : Context}

/-- At every regular point `y₀ ∈ (B.bundle.S.chart a).target`, `coordField g w p B x a` is locally
`W^{k,2}`, continuous, and `C^2` on an open neighborhood of `y₀`. -/
theorem regular_local_sobolev {g : G I} {w : W g} (hg : g.Good) {p : g.D.P} (hp : p ∈ g.D.Ω)
    (hsp : w.SpacesAt p) (B : BundleData I g p) (hsm : FrameSmooth B) (x : (w.f p).X)
    (a : B.A) {y₀ : PlaneCoord} (hy₀ : y₀ ∈ (B.bundle.S.chart a).target)
    (hreg : (point g p ((B.bundle.S.chart a).symm y₀)).val ∈ g.D.reg) :
    ∃ V : Set PlaneCoord, IsOpen V ∧ y₀ ∈ V ∧ V ⊆ (B.bundle.S.chart a).target ∧
      ContinuousOn (coordField g w p B x a) V ∧
      ContDiffOn ℝ 2 (coordField g w p B x a) V ∧
      IsChartSobolevVec V g.D.k 2 (coordField g w p B x a) := by
  letI := I.J.ac.manifold
  have hk6 : 6 ≤ g.D.k := hg.1.2.2.2.2.2.2.2.2.1
  set z₀N := (B.bundle.S.chart a).symm y₀
  set z₀ := toRiem g p z₀N
  have hreg' : ((g.D.norm p).ν z₀).val ∈ g.D.reg := by rwa [← point_eq_norm_nu]
  obtain ⟨P, w₀, hw₀_in, hlift_eq⟩ := Fibres.Cover.covers hg hp z₀ hreg'
  have hP_sm : ContMDiffOn 𝓘(ℝ, PlaneCoord) 𝓘(ℝ, ℂ) ∞ (lift g p P)
      (AtlasFamilyFibresPieces.inner g p P) := by
    cases P with
    | inl i => exact ((hg.2.1.2 p hp).2.2.2.1 i).1.mono (Metric.ball_subset_ball (by norm_num))
    | inr jb =>
      exact (((hg.2.2.1.2 p hp).2.2 jb.1).2.2.2 jb.2).1.mono
        (inner_subset_wide g p jb.1 jb.2)
  have hP_bij : Function.Bijective (mfderiv 𝓘(ℝ, PlaneCoord) 𝓘(ℝ, ℂ) (lift g p P) w₀) := by
    cases P with
    | inl i => exact (((hg.2.1.2 p hp).2.2.2.1 i).2 w₀
        (Metric.ball_subset_ball (by norm_num) hw₀_in)).2
    | inr jb => exact ((((hg.2.2.1.2 p hp).2.2 jb.1).2.2.2 jb.2).2 w₀
        (inner_subset_wide g p jb.1 jb.2 hw₀_in)).2.2.1
  obtain ⟨W, Vp, Φ, Ψ, hy₀W, hW_tgt, hVp_in, hΦy₀, hT, hlift, _⟩ :=
    build_transition (B.bundle.S.isOpen_target a) hy₀ (toRiem_chart_symm_contMDiffOn B a)
      (toRiem_chart_symm_bijective B a hy₀) (inner_isOpen g p P) hw₀_in hP_sm hP_bij hlift_eq.symm
  have hw₀_dom : InDom g p P w₀ := by
    cases P with
    | inl i => exact Metric.ball_subset_ball (by norm_num) hw₀_in
    | inr jb => exact inner_subset_valid g p jb.1 jb.2 hw₀_in
  obtain ⟨U_fr, hUfr_open, hw₀_fr, hfr_sm⟩ := patch_bundle_smooth hg hp P hw₀_dom
  set x₀ : I.X := fibMap g p ((fibCurve g p).ν z₀N)
  have hu_cont : ContinuousOn (fun y => fibMap g p ((fibCurve g p).ν ((B.bundle.S.chart a).symm y)))
      (B.bundle.S.chart a).target :=
    (B.smooth_u.comp_contMDiffOn (chart_symm_contMDiffOn B a)).continuousOn
  let Ω : Set PlaneCoord := (W ∩ Φ ⁻¹' U_fr) ∩
    (fun y => fibMap g p ((fibCurve g p).ν ((B.bundle.S.chart a).symm y))) ⁻¹' (chartAt I.V x₀).source
  have hΩ_open : IsOpen Ω :=
    ((hu_cont.mono (inter_subset_left.trans hW_tgt)).isOpen_inter_preimage
      (hT.2.2.2.2.2.2.1.continuousOn.isOpen_inter_preimage hT.1 hUfr_open)
      (chartAt I.V x₀).open_source)
  have hΩ_W : Ω ⊆ W := inter_subset_left.trans inter_subset_left
  have hy₀Ω : y₀ ∈ Ω := ⟨⟨hy₀W, by simpa [hΦy₀] using hw₀_fr⟩, mem_chart_source I.V x₀⟩
  let F : PlaneCoord → I.R → I.V := fun y v => (frame g p P (Φ y)).symm v
  have hF_sm : ∀ v : I.R, ContMDiffOn 𝓘(ℝ, PlaneCoord) 𝓘(ℝ, I.V).tangent ∞
      (fun y => (⟨fibMap g p ((fibCurve g p).ν ((B.bundle.S.chart a).symm y)), F y v⟩ : I.TX)) Ω := by
    intro v
    have hpair : ContMDiffOn 𝓘(ℝ, PlaneCoord) 𝓘(ℝ, PlaneCoord × I.R) ∞
        (fun y => (Φ y, v)) Ω :=
      ((hT.2.2.2.2.2.2.1.mono hΩ_W).prod contDiffOn_const).contMDiffOn
    have hcomp := hfr_sm.comp hpair fun y hy => ⟨hy.1.2, mem_univ _⟩
    refine hcomp.congr fun y hy => ?_
    change (⟨fibMap g p ((fibCurve g p).ν ((B.bundle.S.chart a).symm y)), F y v⟩ : I.TX) =
      (⟨g.u p ((g.D.norm p).ν (lift g p P (Φ y))), (frame g p P (Φ y)).symm v⟩ : I.TX)
    rw [fibMap_eq_u_norm_nu, hlift y (hΩ_W hy)]
  obtain ⟨hM_cd, hM_mul⟩ := smooth_frame_transition B hsm a hΩ_open (hΩ_W.trans hW_tgt) x₀
    (fun _ hy => hy.2) F (fun y _ => (frame g p P (Φ y)).symm.isLinear) hF_sm
  let M : PlaneCoord → Matrix (Fin (Module.finrank ℝ I.V)) (Fin (Module.finrank ℝ I.V)) ℝ :=
    fun y i j => (B.e a ((B.bundle.S.chart a).symm y)).symm
      (F y (Pi.single j (1 : ℝ) : Fin (Module.finrank ℝ I.V) → ℝ)) i
  obtain ⟨r, hr_pos, hr_sub⟩ := Metric.isOpen_iff.mp hΩ_open y₀ hy₀Ω
  let V : Set PlaneCoord := Metric.ball y₀ (r / 2)
  have hV_open : IsOpen V := Metric.isOpen_ball
  have hy₀V : y₀ ∈ V := Metric.mem_ball_self (by linarith)
  have hV_rc : IsChartRelCompact V Ω :=
    ⟨(isCompact_closedBall y₀ (r / 2)).of_isClosed_subset isClosed_closure
      Metric.closure_ball_subset_closedBall,
      Metric.closure_ball_subset_closedBall.trans ((Metric.closedBall_subset_ball (by linarith)).trans hr_sub)⟩
  have hΦ_maps : MapsTo Φ Ω (AtlasFamilyFibresPieces.inner g p P) :=
    fun y hy => hVp_in (hT.2.2.1 (hΩ_W hy))
  have hΦ_img : Φ '' Ω = Vp ∩ Ψ ⁻¹' Ω := by
    ext z; constructor
    · rintro ⟨y, hy, rfl⟩
      exact ⟨hT.2.2.1 (hΩ_W hy), by simpa [hT.2.2.2.2.1 (hΩ_W hy)] using hy⟩
    · rintro ⟨hzVp, hzΩ⟩
      exact ⟨Ψ z, hzΩ, hT.2.2.2.2.2.1 hzVp⟩
  have hΦ_inv : ImplicitAtlas.Full.EL.Impl.SobolevChartCalculus.HasSmoothChartInverse Ω Φ :=
    ⟨by rw [hΦ_img]; exact hT.2.2.2.2.2.2.2.continuousOn.isOpen_inter_preimage hT.2.1 hΩ_open,
     Ψ, fun r' => (hT.2.2.2.2.2.2.2.mono (by rw [hΦ_img]; exact inter_subset_left)).of_le
       (WithTop.coe_le_coe.mpr le_top),
     fun y hy => hT.2.2.2.2.1 (hΩ_W hy)⟩
  obtain ⟨_, _, V', hV'_open, hV'_rc, _, hpull⟩ :=
    ImplicitAtlas.Full.EL.Impl.SobolevChartCalculus.chartCalculus.2.1
      (Fin (Module.finrank ℝ I.V)) Ω (AtlasFamilyFibresPieces.inner g p P) hΩ_open
      (inner_isOpen g p P) Φ
      (fun r' => (hT.2.2.2.2.2.2.1.mono hΩ_W).of_le (WithTop.coe_le_coe.mpr le_top))
      hΦ_maps hΦ_inv g.D.k 2 isSobolevExponent_two V hV_open hV_rc
  obtain ⟨hP_cont, hP_loc⟩ := patch_field_sobolevLoc hg hp hsp x P
  let hP : PlaneCoord → I.R := fun y' => frame g p P y' (w.fld p x ((g.D.norm p).ν (lift g p P y')))
  have hpull_sob : IsChartSobolevVec V g.D.k 2 (fun y => hP (Φ y)) :=
    (hpull hP (fun i => hP_loc i V' hV'_open hV'_rc)).1
  obtain ⟨_, _, hmul⟩ := ImplicitAtlas.Full.EL.Impl.SobolevChartCalculus.chartCalculus.2.2.1
    (Fin (Module.finrank ℝ I.V)) Ω hΩ_open M
    (fun r' => hM_cd.of_le (WithTop.coe_le_coe.mpr le_top))
    g.D.k 2 isSobolevExponent_two V hV_open hV_rc
  have hV_Ω : V ⊆ Ω := subset_closure.trans hV_rc.2
  have hEqV : EqOn (fun y => (M y).mulVec (hP (Φ y))) (coordField g w p B x a) V := by
    intro y hy
    have hmul_y := hM_mul y (hV_Ω hy) (hP (Φ y))
    change (M y).mulVec (hP (Φ y)) = _ at hmul_y
    dsimp only
    rw [hmul_y]
    simp only [F, hP, LinearEquiv.symm_apply_apply, coordField, point_eq_norm_nu,
      hlift y (hΩ_W (hV_Ω hy))]
  have hV_sob : IsChartSobolevVec V g.D.k 2 (coordField g w p B x a) := fun i =>
    (ImplicitAtlas.Full.EL.Impl.SobolevChartCalculus.chartCalculus.1 V hV_open g.D.k 2
      isSobolevExponent_two _ _ ((ae_restrict_mem hV_open.measurableSet).mono fun y hy =>
        congrFun (hEqV hy) i) ((hmul _ hpull_sob).1 i)).1
  have hV_cont : ContinuousOn (coordField g w p B x a) V := by
    have hM_c : ContinuousOn (fun y => (M y).mulVec (hP (Φ y))) V := by
      rw [continuousOn_pi]; intro i
      simp only [Matrix.mulVec, dotProduct]
      refine continuousOn_finset_sum _ fun j _ => ?_
      have h1 := ((contDiffOn_pi.mp (contDiffOn_pi.mp hM_cd i) j).continuousOn).mono hV_Ω
      have h2 := ((continuous_apply j).comp_continuousOn
        (hP_cont.comp (hT.2.2.2.2.2.2.1.continuousOn.mono (hV_Ω.trans hΩ_W))
          (fun y hy => hΦ_maps (hV_Ω hy))))
      exact h1.mul h2
    exact hM_c.congr fun y hy => (hEqV hy).symm
  have hV_loc : IsChartSobolevLocVec V g.D.k 2 (coordField g w p B x a) := fun i U hU hUrc =>
    ImplicitAtlas.Full.EL.Impl.SobolevSectionsBanach.Algebra.isChartSobolevVec_restrict
      V U hU (subset_closure.trans hUrc.2) g.D.k 2 hV_sob i
  have hV_c2 : ContDiffOn ℝ 2 (coordField g w p B x a) V :=
    contDiffOn_two_of_isChartSobolevLocVec hV_open hk6 hV_cont hV_loc
  exact ⟨V, hV_open, hy₀V, hV_Ω.trans (hΩ_W.trans hW_tgt), hV_cont, hV_c2, hV_sob⟩

end ImplicitAtlas.Impl.Full.GW.AtlasRegularity.GeometricFamily.Fredholm.NearbyIndex.Formula.Lift
end
