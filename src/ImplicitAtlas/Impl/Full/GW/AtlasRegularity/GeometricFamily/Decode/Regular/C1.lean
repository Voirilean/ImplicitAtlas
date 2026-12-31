import ImplicitAtlas.Impl.Full.GW.AtlasRegularity.GeometricFamily.Decode.Regular.Helpers
import ImplicitAtlas.Impl.Full.GW.AtlasRegularity.GeometricFamily.Fibres.Pieces.Basic
import ImplicitAtlas.Impl.Full.XP.TerminalAnalysis.RecoveredFredholm.LocalChart.Representative.Basic

/-!
# `C¹` regularity on the regular locus

Converts `SourceSq` (`CompactSq` on core disks and `CylSq` on neck/end strips, with `k ≥ 6`)
into `C¹` regularity of `(w.tuple p ξ).map ∘ (g.D.norm p).ν` at every point of the normalization
mapping to the smooth locus `g.D.reg`.
-/

noncomputable section
open scoped Manifold ContDiff Topology ENNReal
open ImplicitAtlas.Full ImplicitAtlas.Full.GW ImplicitAtlas.Full.GW.Vertical
open ImplicitAtlas.Full.GW.AtlasFamily ImplicitAtlas.Full.GW.AtlasFamilyFibresPieces
open Set Metric Topology Filter MeasureTheory AN EL DM

namespace ImplicitAtlas.Impl.Full.GW.AtlasRegularity.GeometricFamily.Decode.Regular

set_option maxHeartbeats 2000000
set_option maxRecDepth 3000

section SobolevC1

/-- Local `W^{k,2}` (`k ≥ 4`) plus continuity on an open set `U ⊆ ℝ²` implies `C¹` on `U`. -/
theorem contDiffOn_one_of_isChartSobolevLocVec {ι : Type} [Fintype ι]
    {U : Set PlaneCoord} (hU : IsOpen U) {k : ℕ} (hk : 4 ≤ k)
    {f : PlaneCoord → ι → ℝ} (hcont : ContinuousOn f U)
    (hsob : IsChartSobolevLocVec U k 2 f) :
    ContDiffOn ℝ 1 f U := by
  have hpt : ChartSobolevPointwiseCondition k 1 (2 : ℝ≥0∞) := by
    unfold ChartSobolevPointwiseCondition
    have hk' : (4 : ℝ) ≤ k := by exact_mod_cast hk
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
      (ball z ρ) isOpen_ball k 1 2 hp hpt (fun y => f y m) (hsob m (ball z ρ) isOpen_ball hrel)
  obtain ⟨F, hF1, hFae⟩ := hrep
  have hcm : ContinuousOn (fun y => f y m) (ball z ρ) :=
    ((continuous_apply m).comp_continuousOn hcont).mono (ball_subset_closedBall.trans hcb)
  have heq : EqOn (fun y => f y m) F (ball z ρ) :=
    Measure.eqOn_open_of_ae_eq hFae isOpen_ball hcm hF1.continuousOn
  have hball1 : ContDiffOn ℝ 1 (fun y => f y m) (ball z ρ) := hF1.congr heq
  exact (hball1.contDiffAt (ball_mem_nhds z hρ)).contDiffWithinAt

end SobolevC1

section RegularC1

variable {I : Context} {g : G I} {w : W g}

/-- Every solution in `w.dom p` with `w.SpacesAt p` is `C¹` at every point of the
normalization mapping to the smooth locus `g.D.reg`. -/
theorem contMDiffAt_one_of_regular (hg : g.Good) {p : g.D.P} (hp : p ∈ g.D.Ω)
    (hsp : w.SpacesAt p) {ξ : (w.f p).X} (hξdom : ξ ∈ w.dom p)
    {z : g.D.Riem p} (hreg : ((g.D.norm p).ν z).val ∈ g.D.reg) :
    letI := I.J.ac.manifold
    ContMDiffAt 𝓘(ℝ, ℂ) 𝓘(ℝ, I.V) 1
      (fun l => (w.tuple p ξ).map ((g.D.norm p).ν l)) z := by
  letI := I.J.ac.manifold
  haveI : FiniteDimensional ℝ I.V := I.J.ac.finite
  have hk6 : 6 ≤ g.D.k := hg.1.2.2.2.2.2.2.2.2.1
  have hδ0 : 0 < g.D.δ := hg.1.2.2.2.2.2.2.2.2.2.1
  have hpieces := ImplicitAtlas.Impl.Full.GW.AtlasRegularity.GeometricFamily.Fibres.Pieces.Basic.proved
    (Fin (Module.finrank ℝ I.V)) g.D.k (by omega)
  obtain ⟨_, a_core, b_neck, hcore, hneck, _⟩ := hsp.2.2.1 ξ
  have htube_exp : ContMDiffOn 𝓘(ℝ, I.V).tangent 𝓘(ℝ, I.V) ∞
      (fun t : I.TX => g.tube.exp t.1 t.2) g.tube.source := hg.2.2.2.1.2.2.1
  have hsrc_all : ∀ q : g.D.C p, (⟨g.u p q, w.fld p ξ q⟩ : I.TX) ∈ g.tube.source := hξdom.2.2.1
  by_cases hmid : (g.D.norm p).ν z ∈ g.c.middle p (Real.exp (-1 / 4))
  · -- Neck / End case
    obtain ⟨j, ζ, hζ_ann, hζ_eq⟩ := hmid
    have hζ_ne : ζ ≠ 0 := by
      intro h0
      subst h0
      have ha0 : p.1 j = 0 := by simpa [ann] using hζ_ann.1.symm
      have hnot : ((g.D.norm p).ν z).val ∉ g.D.reg :=
        ((hg.2.2.1.2 p hp).1 ((g.D.norm p).ν z)).2 ⟨j, ha0, hζ_eq.symm⟩
      exact hnot hreg
    obtain ⟨b, y, hab, hy0, hy_up, hy_wide, hbox⟩ := ann_mem_box_strip hζ_ann hζ_ne
    have hend_eq : g.c.endPt p j b y = (g.D.norm p).ν z := by
      have h1 := ((hg.2.2.1.2 p hp).2.2 j |>.2.2.2 b).2 y hy_wide |>.1
      rw [h1, ← hbox, hζ_eq]
    have hz_eq : z = g.c.cyl p j b y :=
      (g.D.norm p).unique_lift z (g.c.cyl p j b y) hreg hend_eq.symm
    let kind : PieceKind := if p.1 j = 0 then .bubbleEnd else .bubbleNeck (length (p.1 j))
    have hstrip_open : IsOpen kind.region.strip := kind.region.isOpen_strip
    have hy_strip : y ∈ kind.region.strip := by
      by_cases ha : p.1 j = 0
      · simp [kind, ha, PieceKind.region, CylinderRegion.strip, hy0]
      · simp only [kind, ha, ↓reduceIte, PieceKind.region, CylinderRegion.strip, mem_setOf_eq]
        exact ⟨hy0, hy_up.resolve_left ha⟩
    have hstrip_valid : ∀ y' ∈ kind.region.strip, valid (p.1 j) (y' 1) := by
      intro y' hy'
      by_cases ha : p.1 j = 0
      · simp only [kind, ha, ↓reduceIte, PieceKind.region, CylinderRegion.strip, mem_setOf_eq] at hy'
        exact ⟨hy'.le, Or.inl ha⟩
      · simp only [kind, ha, ↓reduceIte, PieceKind.region, CylinderRegion.strip, mem_setOf_eq] at hy'
        exact ⟨hy'.1.le, Or.inr hy'.2.le⟩
    have hstrip_wide : ∀ y' ∈ kind.region.strip, y' ∈ wide (p.1 j) := fun y' hy' =>
      let hv := hstrip_valid y' hy'
      ⟨by linarith [hv.1], hv.2.imp_right fun h => by linarith⟩
    have hsob_and_cont :
        ContinuousOn (g.neckField p (w.fld p ξ) j b) kind.region.strip ∧
          IsChartSobolevLocVec kind.region.strip g.D.k 2 (g.neckField p (w.fld p ξ) j b) := by
      have hnj := hneck j
      by_cases ha : p.1 j = 0
      · simp only [CylSq, ha, ↓reduceIte] at hnj
        obtain ⟨x₁, x₂, htrue, hfalse, _⟩ := hnj
        have hpiece : OpenPiece true g.D.k g.D.δ .bubbleEnd (g.neckField p (w.fld p ξ) j b)
            (g.nodeFrame j (w.fld p ξ (g.c.pair p j 0))) (if b then x₁ else x₂) := by
          cases b
          · exact ⟨hfalse.1.mono (fun y' hy' => by
              simp only [PieceKind.region, CylinderRegion.strip, mem_setOf_eq] at hy'
              exact ⟨hy'.le, Or.inl rfl⟩), hfalse.2.1, hfalse.2.2.1, hfalse.2.2.2⟩
          · exact ⟨htrue.1.mono (fun y' hy' => by
              simp only [PieceKind.region, CylinderRegion.strip, mem_setOf_eq] at hy'
              exact ⟨hy'.le, Or.inl rfl⟩), htrue.2.1, htrue.2.2.1, htrue.2.2.2⟩
        have hkind : kind = .bubbleEnd := by simp [kind, ha]
        rw [hkind]
        exact ⟨hpiece.1, hpieces.2.2.2.1 true g.D.δ hδ0 .bubbleEnd (Or.inl rfl) _ _ _ hpiece⟩
      · have hb : b = true := hab.resolve_left ha
        subst hb
        simp only [CylSq, ha, ↓reduceIte] at hnj
        obtain ⟨c, hpiece0⟩ := hnj
        have hlen_pos : 0 < length (p.1 j) := by
          have h4 := (hg.2.2.1.2 p hp).2.2 j |>.1 ha
          linarith
        have hpiece : OpenPiece true g.D.k g.D.δ (.bubbleNeck (length (p.1 j)))
            (g.neckField p (w.fld p ξ) j true) c (b_neck j) :=
          ⟨hpiece0.1.mono (fun y' hy' => by
            simp only [PieceKind.region, CylinderRegion.strip, mem_setOf_eq] at hy'
            exact ⟨hy'.1.le, Or.inr hy'.2.le⟩), hpiece0.2.1, hpiece0.2.2.1, hpiece0.2.2.2⟩
        have hkind : kind = .bubbleNeck (length (p.1 j)) := by simp [kind, ha]
        rw [hkind]
        exact ⟨hpiece.1,
          hpieces.2.2.2.1 true g.D.δ hδ0 (.bubbleNeck (length (p.1 j)))
            (Or.inr ⟨length (p.1 j), hlen_pos, rfl⟩) _ _ _ hpiece⟩
    have hc1_neck : ContDiffOn ℝ 1 (g.neckField p (w.fld p ξ) j b) kind.region.strip :=
      contDiffOn_one_of_isChartSobolevLocVec hstrip_open (by omega) hsob_and_cont.1 hsob_and_cont.2
    have hcyl_sm : ContMDiffOn 𝓘(ℝ, PlaneCoord) 𝓘(ℝ, ℂ) ∞ (g.c.cyl p j b) (wide (p.1 j)) :=
      ((hg.2.2.1.2 p hp).2.2 j |>.2.2.2 b).1
    have hu_cyl_sm : ContMDiffOn 𝓘(ℝ, PlaneCoord) 𝓘(ℝ, I.V) ∞
        (fun y' => g.u p (g.c.endPt p j b y')) kind.region.strip :=
      ((hg.2.2.2.2.1.2.2 p hp).1.comp_contMDiffOn (hcyl_sm.mono hstrip_wide))
    have hnf_cd : ContDiff ℝ ∞ (g.nodeFrame j).symm :=
      (g.nodeFrame j).symm.toLinearMap.toContinuousLinearMap.contDiff
    have hvec_c1 : ContMDiffOn 𝓘(ℝ, PlaneCoord) 𝓘(ℝ, I.V).tangent 1
        (fun y' => (⟨g.node j, (g.nodeFrame j).symm (g.neckField p (w.fld p ξ) j b y')⟩ : I.TX))
        kind.region.strip := by
      have hcd : ContDiffOn ℝ 1 (fun y' => (g.nodeFrame j).symm (g.neckField p (w.fld p ξ) j b y'))
          kind.region.strip := (hnf_cd.of_le (by simp)).comp_contDiffOn hc1_neck
      intro y' hy'
      rw [Bundle.contMDiffWithinAt_totalSpace]
      refine ⟨contMDiffWithinAt_const, ?_⟩
      let L : I.V →L[ℝ] I.V :=
        fderivWithin ℝ (writtenInExtChartAt 𝓘(ℝ, I.V) 𝓘(ℝ, I.V) (g.node j)
          (extChartAt 𝓘(ℝ, I.V) (g.node j))) (range 𝓘(ℝ, I.V))
          (extChartAt 𝓘(ℝ, I.V) (g.node j) (g.node j))
      have htriv : ∀ v : I.V,
          (trivializationAt I.V (TangentSpace 𝓘(ℝ, I.V)) (g.node j) (⟨g.node j, v⟩ : I.TX)).2 = L v := by
        intro v
        rw [TangentBundle.trivializationAt_apply]
        rfl
      have hLcd : ContDiffOn ℝ 1 (fun y'' => L ((g.nodeFrame j).symm (g.neckField p (w.fld p ξ) j b y'')))
          kind.region.strip := (L.contDiff.of_le (by norm_cast)).comp_contDiffOn hcd
      simpa [htriv] using (contMDiffOn_iff_contDiffOn.2 hLcd) y' hy'
    have htgt_on : ∀ y' ∈ kind.region.strip, (g.node j, g.u p (g.c.endPt p j b y')) ∈ g.tube.target := by
      intro y' hy'
      have hpre := ((hg.2.2.2.2.1.2.2 p hp).2.2.2 j).2 b y' (hstrip_valid y' hy')
      have h1 := (hg.2.2.2.1.2.2.2.2.2.2.1 ⟨g.node j, g.flat p j b (y' 1, y' 0)⟩ hpre.2.1).1
      rwa [← hpre.1] at h1
    have hsec_md : ContMDiffOn 𝓘(ℝ, PlaneCoord) 𝓘(ℝ, I.V).tangent 1
        (fun y' => (⟨g.u p (g.c.endPt p j b y'),
          g.tube.pt (g.node j) (g.u p (g.c.endPt p j b y'))
            ((g.nodeFrame j).symm (g.neckField p (w.fld p ξ) j b y'))⟩ : I.TX))
        kind.region.strip := by
      have h1le : (1 : WithTop ℕ∞) ≤ (⊤ : ℕ∞) := by norm_cast
      have hpt := (hg.2.2.2.1.2.2.2.2.1).of_le h1le
      exact hpt.comp (hvec_c1.prod_mk (hu_cyl_sm.of_le h1le)) (fun y' hy' => htgt_on y' hy')
    have hcomp_eq : ∀ y' ∈ kind.region.strip,
        (w.tuple p ξ).map ((g.D.norm p).ν (g.c.cyl p j b y')) =
          g.tube.exp (g.u p (g.c.endPt p j b y'))
            (g.tube.pt (g.node j) (g.u p (g.c.endPt p j b y'))
              ((g.nodeFrame j).symm (g.neckField p (w.fld p ξ) j b y'))) := by
      intro y' hy'
      have htgt' : (g.u p (g.c.endPt p j b y'), g.node j) ∈ g.tube.target :=
        (hg.2.2.2.1.2.2.2.2.2.2.2 _ _ (htgt_on y' hy')).1
      have hpt_inv : g.tube.pt (g.node j) (g.u p (g.c.endPt p j b y'))
          (g.tube.pt (g.u p (g.c.endPt p j b y')) (g.node j) (w.fld p ξ (g.c.endPt p j b y'))) =
          w.fld p ξ (g.c.endPt p j b y') :=
        ((hg.2.2.2.1.2.2.2.2.2.2.2 _ _ htgt').2.2.2 _).1
      simp only [W.tuple, G.neckField, G.anchored, LinearEquiv.symm_apply_apply, hpt_inv]
    have hfh_on : ContMDiffOn 𝓘(ℝ, PlaneCoord) 𝓘(ℝ, I.V) 1
        (fun y' => (w.tuple p ξ).map ((g.D.norm p).ν (g.c.cyl p j b y'))) kind.region.strip := by
      have h1 : ContMDiffOn 𝓘(ℝ, PlaneCoord) 𝓘(ℝ, I.V) 1
          (fun y' => g.tube.exp (g.u p (g.c.endPt p j b y'))
            (g.tube.pt (g.node j) (g.u p (g.c.endPt p j b y'))
              ((g.nodeFrame j).symm (g.neckField p (w.fld p ξ) j b y')))) kind.region.strip := by
        refine (htube_exp.of_le (by simp)).comp hsec_md fun y' hy' => ?_
        have htgt' : (g.u p (g.c.endPt p j b y'), g.node j) ∈ g.tube.target :=
          (hg.2.2.2.1.2.2.2.2.2.2.2 _ _ (htgt_on y' hy')).1
        have hpt_inv : g.tube.pt (g.node j) (g.u p (g.c.endPt p j b y'))
            (g.tube.pt (g.u p (g.c.endPt p j b y')) (g.node j) (w.fld p ξ (g.c.endPt p j b y'))) =
            w.fld p ξ (g.c.endPt p j b y') :=
          ((hg.2.2.2.1.2.2.2.2.2.2.2 _ _ htgt').2.2.2 _).1
        have := hsrc_all (g.c.endPt p j b y')
        simpa [G.neckField, G.anchored, LinearEquiv.symm_apply_apply, hpt_inv] using this
      exact h1.congr hcomp_eq
    have hwide_open : IsOpen (wide (p.1 j)) := by
      unfold wide
      have hproj : Continuous (fun y : PlaneCoord => y 1) := (EuclideanSpace.proj (1 : Fin 2)).continuous
      refine (isOpen_lt continuous_const hproj).inter ?_
      by_cases ha : p.1 j = 0
      · simp only [ha, true_or]
        exact isOpen_univ
      · simp only [ha, false_or]
        exact isOpen_lt hproj continuous_const
    rw [hz_eq]
    exact contMDiffAt_of_local_diffeo hwide_open hy_wide hcyl_sm
      (((hg.2.2.1.2 p hp).2.2 j |>.2.2.2 b).2 y hy_wide).2.2.1
      (hfh_on.contMDiffAt (hstrip_open.mem_nhds hy_strip))
  · -- Core disk case
    have hdisk : (g.D.norm p).ν z ∈ g.c.disks p 1 := (hg.2.1.2 p hp).2.1 hmid
    obtain ⟨i, w₀, hw₀, hpos_eq⟩ := hdisk
    have hz_eq : z = g.c.patch p i w₀ :=
      (g.D.norm p).unique_lift z (g.c.patch p i w₀) hreg hpos_eq.symm
    obtain ⟨hcont2, J, hJ2, hwn⟩ := hcore i
    have hdisk12 : disk 1 ⊆ disk 2 := ball_subset_ball (by norm_num)
    have hinner : InnerSq g.D.k (g.coreField p (w.fld p ξ) i) 0 (a_core i) := by
      refine ⟨rfl, hcont2.mono hdisk12, J, ?_, hwn⟩
      intro word hword
      exact ImplicitAtlas.Impl.Full.GW.AtlasRegularity.GeometricFamily.Fibres.Pieces.restrictWord
        isOpen_ball isOpen_ball hdisk12 (hJ2 word hword)
    have hsob : IsChartSobolevLocVec (disk 1) g.D.k 2 (g.coreField p (w.fld p ξ) i) :=
      hpieces.2.2.1 _ _ _ hinner
    have hc1_core : ContDiffOn ℝ 1 (g.coreField p (w.fld p ξ) i) (disk 1) :=
      contDiffOn_one_of_isChartSobolevLocVec isOpen_ball (by omega) (hcont2.mono hdisk12) hsob
    have hcomp_eq : ∀ y ∈ disk 1,
        (w.tuple p ξ).map ((g.D.norm p).ν (g.c.patch p i y)) =
          g.tube.exp (g.u 0 (g.c.pos 0 i y))
            ((g.frame i y).symm (g.coreField p (w.fld p ξ) i y)) := by
      intro y hy
      have hu_eq : g.u p (g.c.pos p i y) = g.u 0 (g.c.pos 0 i y) :=
        (hg.2.2.2.2.1.2.2 p hp).2.1 i y (hdisk12 hy)
      simp only [W.tuple, G.coreField, LinearEquiv.symm_apply_apply, hu_eq]
    have hsec_md : ContMDiffOn 𝓘(ℝ, PlaneCoord) 𝓘(ℝ, I.V).tangent 1
        (fun y => (⟨g.u 0 (g.c.pos 0 i y),
          (g.frame i y).symm (g.coreField p (w.fld p ξ) i y)⟩ : I.TX)) (disk 1) := by
      have hpair : ContMDiffOn 𝓘(ℝ, PlaneCoord) 𝓘(ℝ, PlaneCoord × I.R) 1
          (fun y => (y, g.coreField p (w.fld p ξ) i y)) (disk 1) :=
        contMDiffOn_iff_contDiffOn.2 (contDiffOn_id.prod hc1_core)
      have h1le : (1 : WithTop ℕ∞) ≤ (⊤ : ℕ∞) := by norm_cast
      have hfr := (hg.2.2.2.2.1.2.1 i).of_le h1le
      exact hfr.comp hpair (fun y hy => ⟨hdisk12 hy, mem_univ _⟩)
    have hfh_on : ContMDiffOn 𝓘(ℝ, PlaneCoord) 𝓘(ℝ, I.V) 1
        (fun y => (w.tuple p ξ).map ((g.D.norm p).ν (g.c.patch p i y))) (disk 1) := by
      have h1 : ContMDiffOn 𝓘(ℝ, PlaneCoord) 𝓘(ℝ, I.V) 1
          (fun y => g.tube.exp (g.u 0 (g.c.pos 0 i y))
            ((g.frame i y).symm (g.coreField p (w.fld p ξ) i y))) (disk 1) := by
        have h1le : (1 : WithTop ℕ∞) ≤ (⊤ : ℕ∞) := by norm_cast
        refine (htube_exp.of_le h1le).comp hsec_md fun y hy => ?_
        have hu_eq : g.u p (g.c.pos p i y) = g.u 0 (g.c.pos 0 i y) :=
          (hg.2.2.2.2.1.2.2 p hp).2.1 i y (hdisk12 hy)
        have := hsrc_all (g.c.pos p i y)
        change (⟨g.u 0 (g.c.pos 0 i y),
          (g.frame i y).symm (g.coreField p (w.fld p ξ) i y)⟩ : I.TX) ∈ g.tube.source
        rw [← hu_eq]
        simpa [G.coreField, LinearEquiv.symm_apply_apply] using this
      exact h1.congr hcomp_eq
    rw [hz_eq]
    exact contMDiffAt_of_local_diffeo isOpen_ball (hdisk12 hw₀)
      ((hg.2.1.2 p hp).2.2.2.1 i).1
      (((hg.2.1.2 p hp).2.2.2.1 i).2 w₀ (hdisk12 hw₀)).2
      (hfh_on.contMDiffAt (isOpen_ball.mem_nhds hw₀))

end RegularC1

end ImplicitAtlas.Impl.Full.GW.AtlasRegularity.GeometricFamily.Decode.Regular
