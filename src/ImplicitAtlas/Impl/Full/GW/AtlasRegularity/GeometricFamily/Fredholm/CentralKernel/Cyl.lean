import ImplicitAtlas.Impl.Full.GW.AtlasRegularity.GeometricFamily.Decode.Regular.C1
import ImplicitAtlas.Impl.Full.GW.AtlasRegularity.GeometricFamily.Fibres.Residual.Cylinders.VanishingLambda
import ImplicitAtlas.Impl.Full.GW.AtlasRegularity.GeometricFamily.Fredholm.CentralKernel.Smooth
import ImplicitAtlas.Impl.Full.GW.AtlasRegularity.GeometricFamily.Fredholm.CentralKernel.Charts
import ImplicitAtlas.Impl.Full.GW.AtlasRegularity.GeometricFamily.Fredholm.CentralKernel.Equation

/-!
# The central kernel on the half cylinders at the nodes
-/

noncomputable section

open scoped Manifold ContDiff Topology ENNReal
open ImplicitAtlas.Full ImplicitAtlas.Full.GW ImplicitAtlas.Full.GW.Vertical
open ImplicitAtlas.Full.GW.AtlasFamily ImplicitAtlas.Full.GW.AtlasFamilyFibresPieces
open Set Metric Topology Filter MeasureTheory
open ImplicitAtlas.Full.AN ImplicitAtlas.Full.EL ImplicitAtlas.Full.DM
open ImplicitAtlas.Impl.Full.GW.AtlasRegularity.GeometricFamily.Fibres.Residual.Cylinders

namespace ImplicitAtlas.Impl.Full.GW.AtlasRegularity.GeometricFamily.Fredholm.CentralKernel

/-- Local `W^{k,2}` with `k ≥ 6` plus continuity on an open planar set implies `C²`. -/
theorem contDiffOn_two_of_isChartSobolevLocVec {ι : Type} [Fintype ι]
    {U : Set PlaneCoord} (hU : IsOpen U) {k : ℕ} (hk : 6 ≤ k)
    {f : PlaneCoord → ι → ℝ} (hcont : ContinuousOn f U)
    (hsob : IsChartSobolevLocVec U k 2 f) :
    ContDiffOn ℝ 2 f U := by
  have hpt : ChartSobolevPointwiseCondition k 2 (2 : ℝ≥0∞) := by
    unfold ChartSobolevPointwiseCondition
    have hk' : (6 : ℝ) ≤ k := by exact_mod_cast hk
    rw [show (2 : ℝ≥0∞).toReal = 2 by norm_num]
    norm_num
    linarith
  have hp : IsSobolevExponent (2 : ℝ≥0∞) := ⟨by norm_num, ENNReal.ofNat_lt_top⟩
  refine contDiffOn_pi.2 fun m z hz => ?_
  obtain ⟨ρ, hρ, hcb⟩ := Metric.nhds_basis_closedBall.mem_iff.1 (hU.mem_nhds hz)
  have hrel : IsChartRelCompact (ball z ρ) U :=
    ⟨(isCompact_closedBall z ρ).of_isClosed_subset isClosed_closure closure_ball_subset_closedBall,
      closure_ball_subset_closedBall.trans hcb⟩
  have hrep :=
    ImplicitAtlas.Impl.Full.XP.TerminalAnalysis.RecoveredFredholm.LocalChart.Representative.representativeEmbedding
      (ball z ρ) isOpen_ball k 2 2 hp hpt (fun y => f y m) (hsob m (ball z ρ) isOpen_ball hrel)
  obtain ⟨F, hF1, hFae⟩ := hrep
  have hcm : ContinuousOn (fun y => f y m) (ball z ρ) :=
    ((continuous_apply m).comp_continuousOn hcont).mono (ball_subset_closedBall.trans hcb)
  have heq : EqOn (fun y => f y m) F (ball z ρ) :=
    Measure.eqOn_open_of_ae_eq hFae isOpen_ball hcm hF1.continuousOn
  have hball1 : ContDiffOn ℝ 2 (fun y => f y m) (ball z ρ) := hF1.congr heq
  exact (hball1.contDiffAt (ball_mem_nhds z hρ)).contDiffWithinAt

lemma mem_bubbleEnd_strip (y : PlaneCoord) :
    y ∈ PieceKind.bubbleEnd.region.strip ↔ 0 < y 1 := by
  simp only [PieceKind.region, CylinderRegion.strip, mem_setOf_eq]

variable {I : Context} {g : G I} {w : W g}

set_option maxHeartbeats 1600000 in
/-- The neck field of a central kernel element is `C²` on the open half cylinder. -/
lemma central_neck_two (hg : g.Good) (hw : w.Good) (κ : w.K) (j : Fin g.D.N) (b : Bool) :
    ContDiffOn ℝ 2 (g.neckField 0 (w.fld 0 κ.val) j b) PieceKind.bubbleEnd.region.strip := by
  have hk6 : 6 ≤ g.D.k := hg.1.2.2.2.2.2.2.2.2.1
  have hδ0 : 0 < g.D.δ := hg.1.2.2.2.2.2.2.2.2.2.1
  have hsp : w.SpacesAt 0 := (hw.2.2.2.2.2.self_of_nhds).1
  have hpieces := ImplicitAtlas.Impl.Full.GW.AtlasRegularity.GeometricFamily.Fibres.Pieces.Basic.proved
    (Fin (Module.finrank ℝ I.V)) g.D.k (by omega)
  obtain ⟨_, a_core, b_neck, _, hneck, _⟩ := hsp.2.2.1 κ.val
  have ha : (0 : g.D.P).1 j = 0 := rfl
  have hnj := hneck j
  simp only [CylSq, ha, ↓reduceIte] at hnj
  obtain ⟨x₁, x₂, htrue, hfalse, _⟩ := hnj
  have hpiece : OpenPiece true g.D.k g.D.δ .bubbleEnd (g.neckField 0 (w.fld 0 κ.val) j b)
      (g.nodeFrame j (w.fld 0 κ.val (g.c.pair 0 j 0))) (if b then x₁ else x₂) := by
    cases b
    · exact ⟨hfalse.1.mono (fun y' hy' => by
        simp only [PieceKind.region, CylinderRegion.strip, mem_setOf_eq] at hy'
        exact ⟨hy'.le, Or.inl rfl⟩), hfalse.2.1, hfalse.2.2.1, hfalse.2.2.2⟩
    · exact ⟨htrue.1.mono (fun y' hy' => by
        simp only [PieceKind.region, CylinderRegion.strip, mem_setOf_eq] at hy'
        exact ⟨hy'.le, Or.inl rfl⟩), htrue.2.1, htrue.2.2.1, htrue.2.2.2⟩
  exact contDiffOn_two_of_isChartSobolevLocVec PieceKind.bubbleEnd.region.isOpen_strip hk6 hpiece.1
    (hpieces.2.2.2.1 true g.D.δ hδ0 .bubbleEnd (Or.inl rfl) _ _ _ hpiece)

set_option maxHeartbeats 3200000 in
/-- The kernel section is `C²` near every point of the open half cylinders. -/
lemma cyl_section_two (hg : g.Good) (hw : w.Good) (κ : w.K) (j : Fin g.D.N) (b : Bool)
    {y₀ : PlaneCoord} (hy₀ : 0 < y₀ 1) :
    letI := I.J.ac.manifold
    ∀ᶠ z' in 𝓝 (g.c.cyl 0 j b y₀), ContMDiffAt 𝓘(ℝ, ℂ) 𝓘(ℝ, I.V).tangent 2
      (fun y : g.D.Riem 0 => (⟨g.u 0 ((g.D.norm 0).ν y),
        w.fld 0 κ.val ((g.D.norm 0).ν y)⟩ : I.TX)) z' := by
  letI := I.J.ac.manifold
  letI := I.J.ac.finite
  have h0Ω : (0 : g.D.P) ∈ g.D.Ω := hg.1.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have h2n : (2 : WithTop ℕ∞) ≤ ((⊤ : ℕ∞) : WithTop ℕ∞) := WithTop.coe_le_coe.2 le_top
  have hstrip_open : IsOpen PieceKind.bubbleEnd.region.strip :=
    PieceKind.bubbleEnd.region.isOpen_strip
  have hvalid : ∀ y ∈ PieceKind.bubbleEnd.region.strip, valid ((0 : g.D.P).1 j) (y 1) :=
    fun y hy => ⟨((mem_bubbleEnd_strip y).1 hy).le, Or.inl rfl⟩
  have hwide : ∀ y ∈ PieceKind.bubbleEnd.region.strip, y ∈ wide ((0 : g.D.P).1 j) := by
    intro y hy
    have h1 := (mem_bubbleEnd_strip y).1 hy
    exact ⟨by linarith, Or.inl rfl⟩
  have hn := (((hg.2.2.1.2 0 h0Ω).2.2 j).2.2.2 b)
  have hcyl_sm : ContMDiffOn 𝓘(ℝ, PlaneCoord) 𝓘(ℝ, ℂ) ∞ (g.c.cyl 0 j b)
      PieceKind.bubbleEnd.region.strip := hn.1.mono hwide
  have hu_cyl_sm : ContMDiffOn 𝓘(ℝ, PlaneCoord) 𝓘(ℝ, I.V) ∞
      (fun y' => g.u 0 (g.c.endPt 0 j b y')) PieceKind.bubbleEnd.region.strip :=
    (hg.2.2.2.2.1.2.2 0 h0Ω).1.comp_contMDiffOn hcyl_sm
  have hnf_cd : ContDiff ℝ ∞ (g.nodeFrame j).symm :=
    (g.nodeFrame j).symm.toLinearMap.toContinuousLinearMap.contDiff
  have hvec : ContMDiffOn 𝓘(ℝ, PlaneCoord) 𝓘(ℝ, I.V).tangent 2
      (fun y' => (⟨g.node j, (g.nodeFrame j).symm (g.neckField 0 (w.fld 0 κ.val) j b y')⟩ : I.TX))
      PieceKind.bubbleEnd.region.strip := by
    have hcd : ContDiffOn ℝ 2
        (fun y' => (g.nodeFrame j).symm (g.neckField 0 (w.fld 0 κ.val) j b y'))
        PieceKind.bubbleEnd.region.strip :=
      (hnf_cd.of_le h2n).comp_contDiffOn (central_neck_two hg hw κ j b)
    intro y' hy'
    rw [Bundle.contMDiffWithinAt_totalSpace]
    refine ⟨contMDiffWithinAt_const, ?_⟩
    let L : I.V →L[ℝ] I.V :=
      fderivWithin ℝ (writtenInExtChartAt 𝓘(ℝ, I.V) 𝓘(ℝ, I.V) (g.node j)
        (extChartAt 𝓘(ℝ, I.V) (g.node j))) (range 𝓘(ℝ, I.V))
        (extChartAt 𝓘(ℝ, I.V) (g.node j) (g.node j))
    have htriv : ∀ v : I.V,
        (trivializationAt I.V (TangentSpace 𝓘(ℝ, I.V)) (g.node j) (⟨g.node j, v⟩ : I.TX)).2
          = L v := by
      intro v
      rw [TangentBundle.trivializationAt_apply]
      rfl
    have hLcd : ContDiffOn ℝ 2
        (fun y'' => L ((g.nodeFrame j).symm (g.neckField 0 (w.fld 0 κ.val) j b y'')))
        PieceKind.bubbleEnd.region.strip := (L.contDiff.of_le h2n).comp_contDiffOn hcd
    simpa [htriv] using (contMDiffOn_iff_contDiffOn.2 hLcd) y' hy'
  have htgt_on : ∀ y' ∈ PieceKind.bubbleEnd.region.strip,
      (g.node j, g.u 0 (g.c.endPt 0 j b y')) ∈ g.tube.target := by
    intro y' hy'
    have hpre := ((hg.2.2.2.2.1.2.2 0 h0Ω).2.2.2 j).2 b y' (hvalid y' hy')
    have h1 := (hg.2.2.2.1.2.2.2.2.2.2.1 ⟨g.node j, g.flat 0 j b (y' 1, y' 0)⟩ hpre.2.1).1
    rwa [← hpre.1] at h1
  have hsec_md : ContMDiffOn 𝓘(ℝ, PlaneCoord) 𝓘(ℝ, I.V).tangent 2
      (fun y' => (⟨g.u 0 (g.c.endPt 0 j b y'),
        g.tube.pt (g.node j) (g.u 0 (g.c.endPt 0 j b y'))
          ((g.nodeFrame j).symm (g.neckField 0 (w.fld 0 κ.val) j b y'))⟩ : I.TX))
      PieceKind.bubbleEnd.region.strip := by
    have hpt := (hg.2.2.2.1.2.2.2.2.1).of_le h2n
    exact hpt.comp (hvec.prod_mk (hu_cyl_sm.of_le h2n)) (fun y' hy' => htgt_on y' hy')
  have hS : ContMDiffOn 𝓘(ℝ, PlaneCoord) 𝓘(ℝ, I.V).tangent 2
      ((fun y : g.D.Riem 0 => (⟨g.u 0 ((g.D.norm 0).ν y),
        w.fld 0 κ.val ((g.D.norm 0).ν y)⟩ : I.TX)) ∘ g.c.cyl 0 j b)
      PieceKind.bubbleEnd.region.strip := by
    refine hsec_md.congr fun y' hy' => ?_
    have htgt' : (g.u 0 (g.c.endPt 0 j b y'), g.node j) ∈ g.tube.target :=
      (hg.2.2.2.1.2.2.2.2.2.2.2 _ _ (htgt_on y' hy')).1
    have hpt_inv : g.tube.pt (g.node j) (g.u 0 (g.c.endPt 0 j b y'))
        (g.tube.pt (g.u 0 (g.c.endPt 0 j b y')) (g.node j) (w.fld 0 κ.val (g.c.endPt 0 j b y'))) =
        w.fld 0 κ.val (g.c.endPt 0 j b y') :=
      ((hg.2.2.2.1.2.2.2.2.2.2.2 _ _ htgt').2.2.2 _).1
    show (⟨g.u 0 (g.c.endPt 0 j b y'), w.fld 0 κ.val (g.c.endPt 0 j b y')⟩ : I.TX) =
      ⟨g.u 0 (g.c.endPt 0 j b y'), g.tube.pt (g.node j) (g.u 0 (g.c.endPt 0 j b y'))
        ((g.nodeFrame j).symm (g.neckField 0 (w.fld 0 κ.val) j b y'))⟩
    simp only [G.neckField, G.anchored, LinearEquiv.symm_apply_apply, hpt_inv]
  exact contMDiffAt_of_param (M := g.D.Riem 0) (f := g.c.cyl 0 j b)
    (U := PieceKind.bubbleEnd.region.strip) hstrip_open hcyl_sm
    (fun y hy => (hn.2 y (hwide y hy)).2.2.1)
    (fun y hy => hS.contMDiffAt (hstrip_open.mem_nhds hy)) ((mem_bubbleEnd_strip y₀).2 hy₀)

set_option maxHeartbeats 3200000 in
/-- The central kernel is smooth at the points of the open half cylinders. -/
lemma cyl_smooth (hg : g.Good) (hw : w.Good) (κ : w.K) (j : Fin g.D.N) (b : Bool)
    {y₀ : PlaneCoord} (hy₀ : 0 < y₀ 1) :
    letI := I.J.ac.manifold
    ContMDiffAt 𝓘(ℝ, ℂ) 𝓘(ℝ, I.V).tangent ∞
      (fun y : g.D.Riem 0 => (⟨g.u 0 ((g.D.norm 0).ν y),
        w.fld 0 κ.val ((g.D.norm 0).ν y)⟩ : I.TX)) (g.c.cyl 0 j b y₀) := by
  letI := I.J.ac.manifold
  letI := I.J.ac.finite
  have h0Ω : (0 : g.D.P) ∈ g.D.Ω := hg.1.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have hsecev := fun (y : PlaneCoord) (hy : 0 < y 1) => cyl_section_two hg hw κ j b hy
  have hwide : ∀ y ∈ PieceKind.bubbleEnd.region.strip, y ∈ wide ((0 : g.D.P).1 j) := by
    intro y hy
    have h1 := (mem_bubbleEnd_strip y).1 hy
    exact ⟨by linarith, Or.inl rfl⟩
  have hn := (((hg.2.2.1.2 0 h0Ω).2.2 j).2.2.2 b)
  obtain ⟨Ω₀, h, hΩ₀, hζ0, hΩt, -, -, hmaps, hfh⟩ :=
    exists_local_inverse (M := g.D.Riem 0) (f := g.c.cyl 0 j b)
      (U := PieceKind.bubbleEnd.region.strip) PieceKind.bubbleEnd.region.isOpen_strip
      (hn.1.mono hwide) (fun y hy => (hn.2 y (hwide y hy)).2.2.1)
      ((mem_bubbleEnd_strip y₀).2 hy₀)
  have hu_sm : ContMDiff 𝓘(ℝ, ℂ) 𝓘(ℝ, I.V) ∞ (fun y : g.D.Riem 0 => g.u 0 ((g.D.norm 0).ν y)) :=
    (hg.2.2.2.2.1.2.2 0 h0Ω).1
  have hsec₀ := hsecev y₀ hy₀
  set z₀ : g.D.Riem 0 := g.c.cyl 0 j b y₀ with hz₀
  set x₀ : I.X := g.u 0 ((g.D.norm 0).ν z₀) with hx₀
  set χ : PartialHomeomorph I.X I.V := chartAt I.V x₀ with hχ
  set z : ℂ → g.D.Riem 0 := ⇑(chartAt ℂ z₀).symm with hzdef
  have hz : ContMDiffOn 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) ∞ z Ω₀ :=
    (contMDiffOn_chart_symm (I := 𝓘(ℝ, ℂ)) (x := z₀)).mono hΩt
  set Ω : Set ℂ := Ω₀ ∩ (fun ζ => g.u 0 ((g.D.norm 0).ν (z ζ))) ⁻¹' χ.source with hΩdef
  have hΩ : IsOpen Ω :=
    (hu_sm.comp_contMDiffOn hz).continuousOn.isOpen_inter_preimage hΩ₀ χ.open_source
  have hz0 : z (chartAt ℂ z₀ z₀) = z₀ := (chartAt ℂ z₀).left_inv (mem_chart_source ℂ z₀)
  have hζ₀ : chartAt ℂ z₀ z₀ ∈ Ω := by
    refine ⟨hζ0, ?_⟩
    show g.u 0 ((g.D.norm 0).ν (z (chartAt ℂ z₀ z₀))) ∈ χ.source
    rw [hz0]
    exact mem_chart_source I.V x₀
  have hcylz : ∀ ζ ∈ Ω, g.c.cyl 0 j b (h ζ) = z ζ := fun ζ hζ => hfh ζ hζ.1
  have hsecΩ : ∀ ζ ∈ Ω, ContMDiffAt 𝓘(ℝ, ℂ) 𝓘(ℝ, I.V).tangent 2
      (fun y : g.D.Riem 0 => (⟨g.u 0 ((g.D.norm 0).ν y),
        w.fld 0 κ.val ((g.D.norm 0).ν y)⟩ : I.TX)) (z ζ) := by
    intro ζ hζ
    rw [← hcylz ζ hζ]
    exact (hsecev (h ζ) ((mem_bubbleEnd_strip _).1 (hmaps hζ.1))).self_of_nhds
  have hreg : ∀ ζ ∈ Ω, ((g.D.norm 0).ν (z ζ)).val ∈ g.D.reg := by
    intro ζ hζ
    rw [← hcylz ζ hζ]
    exact (hn.2 _ (hwide _ (hmaps hζ.1))).2.1
  exact smooth_of_equations hg κ hsec₀ (M := ℝ) (Φ := fun _ => 0) (O := univ) (m₀ := 0) (m' := 0)
    hΩ hζ₀ (inter_subset_left.trans hΩt) (fun ζ hζ => hζ.2) isOpen_univ contDiffOn_const
    (fun _ _ => mem_univ _)
    (fun ζ hζ => chart_equation hg hw κ hΩ (hz.mono inter_subset_left) hζ
      (chart_symm_I z₀ (hΩt hζ.1)) (hreg ζ hζ) hsecΩ x₀ (fun ζ hζ => hζ.2)
      (M := ℝ) (m := fun _ => 0) (m' := 0) (hasDerivAt_const (0 : ℝ) (0 : ℝ))
      (Φ := fun _ => 0) (O := univ) isOpen_univ contDiffOn_const (mem_univ _)
      (Filter.Eventually.of_forall fun s hx => by
        intro T
        have hv : valid ((0 : g.D.P).1 j) (h ζ 1) :=
          ⟨((mem_bubbleEnd_strip _).1 (hmaps hζ.1)).le, Or.inl rfl⟩
        have h0 := lam_pullback_eq_zero_on_valid hg h0Ω j b (y := h ζ) hv
          (w.tuple 0 (s • κ.val)).param (w.pts 0 (s • κ.val)) hx T
          (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) z ζ (1 : ℂ))
        rw [hcylz ζ hζ] at h0
        erw [h0, map_zero]))

end ImplicitAtlas.Impl.Full.GW.AtlasRegularity.GeometricFamily.Fredholm.CentralKernel
