import ImplicitAtlas.Impl.Full.GW.AtlasRegularity.GeometricFamily.Fredholm.NearbyIndex.Weighted.Model.Spaces.TgtSurj.LocalRep
import ImplicitAtlas.Impl.Full.GW.AtlasRegularity.GeometricFamily.Fibres.Pieces.Recover

/-!
# Core Disk and Finite Neck Target Energy

Proves `∃ r, energy g p a sec r` for every compact core disk patch `a = .inl i` and every
finite neck patch `a = .inr (j, b)` (`p.1 j ≠ 0`), using `viewed_local_sobolev` together with
compact finite subcovers and `hasCovJet_of_isChartSobolevVec`.
-/

noncomputable section

open scoped Manifold ContDiff Topology ENNReal BigOperators
open MeasureTheory Set Filter
open ImplicitAtlas.Full ImplicitAtlas.Full.GW ImplicitAtlas.Full.GW.AtlasFamily
open ImplicitAtlas.Full.GW.AtlasFamily.FredholmParts.Index.Weighted.Model
open ImplicitAtlas.Full.GW.AtlasFamilyFibresPieces
open ImplicitAtlas.Full.AN ImplicitAtlas.Full.EL
open ImplicitAtlas.Impl.Full.GW.AtlasRegularity.GeometricFamily.Fredholm.NearbyIndex.Weighted.Model.Atlas
open ImplicitAtlas.Impl.Full.GW.AtlasRegularity.GeometricFamily.Fredholm.NearbyIndex.Weighted.Model.Atlas.Basic
open ImplicitAtlas.Impl.Full.GW.AtlasRegularity.GeometricFamily.Fibres.Spaces.Target.Assemble
open ImplicitAtlas.Impl.Full.GW.AtlasRegularity.GeometricFamily.Fibres.Cover
open ImplicitAtlas.Impl.Full.GW.AtlasRegularity.GeometricFamily.Fibres.Pieces
open ImplicitAtlas.Full.EL.Impl.SobolevChartCalculus

namespace ImplicitAtlas.Impl.Full.GW.AtlasRegularity.GeometricFamily.Fredholm.NearbyIndex.Weighted.Model.Spaces.TgtSurj

set_option maxHeartbeats 2000000
set_option maxRecDepth 2000

/-! ### 1. Null sets and cylindrical periodicity -/

lemma volume_coord_eq_zero (i : Fin 2) (c : ℝ) :
    volume {x : PlaneCoord | x i = c} = 0 := by
  let S : Submodule ℝ PlaneCoord := LinearMap.ker (EuclideanSpace.proj i : PlaneCoord →L[ℝ] ℝ).toLinearMap
  have hne : S ≠ ⊤ := by
    intro htop
    have hmem : planeDir i ∈ S := htop ▸ Submodule.mem_top
    have h1 : (planeDir i) i = 0 := hmem
    simp [planeDir, EuclideanSpace.single_apply] at h1
  have hsub : {x : PlaneCoord | x i = c} =
      (fun x => x + (-(c • planeDir i))) ⁻¹' (S : Set PlaneCoord) := by
    ext x
    change x i = c ↔ (x + (-(c • planeDir i))) i = 0
    simp only [PiLp.add_apply, PiLp.neg_apply, PiLp.smul_apply, smul_eq_mul,
      planeDir, EuclideanSpace.single_apply, ↓reduceIte, mul_one]
    constructor <;> intro h <;> linarith
  rw [hsub, MeasureTheory.measure_preimage_add_right]
  exact Measure.addHaar_submodule volume S hne

lemma cyl_add_dir0 {I : Context} {g : G I} (hg : g.Good) {p : g.D.P} (hp : p ∈ g.D.Ω)
    (j : Fin g.D.N) (b : Bool) {y : PlaneCoord} (hy : y ∈ wide (p.1 j)) :
    g.c.cyl p j b (y + planeDir 0) = g.c.cyl p j b y := by
  have hy1 : (y + planeDir 0) 1 = y 1 := by simp [planeDir, EuclideanSpace.single_apply]
  have hy' : y + planeDir 0 ∈ wide (p.1 j) := by
    change -(1 : ℝ) / 4 < (y + planeDir 0) 1 ∧ (p.1 j = 0 ∨ (y + planeDir 0) 1 < 6 * length (p.1 j) + 1 / 4)
    rw [hy1]; exact hy
  have hend_to : endToDisc (y + planeDir 0) = endToDisc y :=
    (endToDisc_eq_iff _ _).mpr ⟨1, by simp⟩
  have hdisc : disc (y + planeDir 0) = disc y := by
    unfold disc; rw [hend_to]
  have hbox : box (p.1 j) b (y + planeDir 0) = box (p.1 j) b y := by
    cases b <;> simp [box, hdisc]
  have h1 := (((hg.2.2.1.2 p hp).2.2 j).2.2.2 b).2 (y + planeDir 0) hy'
  have h2 := (((hg.2.2.1.2 p hp).2.2 j).2.2.2 b).2 y hy
  have hend : g.c.endPt p j b (y + planeDir 0) = g.c.endPt p j b y := by
    rw [h1.1, h2.1, hbox]
  exact (g.D.norm p).unique_lift _ _ h1.2.1 hend

lemma deriv_cyl_add_dir0 {I : Context} {g : G I} (hg : g.Good) {p : g.D.P} (hp : p ∈ g.D.Ω)
    (j : Fin g.D.N) (b : Bool) {y : PlaneCoord} (hy : y ∈ wide (p.1 j)) (v : PlaneCoord) :
    g.deriv p (g.c.cyl p j b) (y + planeDir 0) v = g.deriv p (g.c.cyl p j b) y v := by
  have hy1 : (y + planeDir 0) 1 = y 1 := by simp [planeDir, EuclideanSpace.single_apply]
  have hy' : y + planeDir 0 ∈ wide (p.1 j) := by
    change -(1 : ℝ) / 4 < (y + planeDir 0) 1 ∧ (p.1 j = 0 ∨ (y + planeDir 0) 1 < 6 * length (p.1 j) + 1 / 4)
    rw [hy1]; exact hy
  have hev : (fun w => g.c.cyl p j b (w + planeDir 0)) =ᶠ[𝓝 y] g.c.cyl p j b := by
    filter_upwards [(wide_isOpen (p.1 j)).mem_nhds hy] with w hw
    exact cyl_add_dir0 hg hp j b hw
  have hmd1 : MDifferentiableAt 𝓘(ℝ, PlaneCoord) 𝓘(ℝ, ℂ) (g.c.cyl p j b) (y + planeDir 0) :=
    ((((hg.2.2.1.2 p hp).2.2 j).2.2.2 b).1.contMDiffAt
      ((wide_isOpen (p.1 j)).mem_nhds hy')).mdifferentiableAt (by simp)
  have hmd2 : MDifferentiableAt 𝓘(ℝ, PlaneCoord) 𝓘(ℝ, PlaneCoord) (fun w => w + planeDir 0) y :=
    ((hasFDerivAt_id y).add_const (planeDir 0)).differentiableAt.mdifferentiableAt
  have hcomp := mfderiv_comp (I := 𝓘(ℝ, PlaneCoord)) (I' := 𝓘(ℝ, PlaneCoord)) (I'' := 𝓘(ℝ, ℂ))
    y hmd1 hmd2
  have hmf_add : mfderiv 𝓘(ℝ, PlaneCoord) 𝓘(ℝ, PlaneCoord) (fun w => w + planeDir 0) y =
      ContinuousLinearMap.id ℝ PlaneCoord := by
    rw [mfderiv_eq_fderiv]; exact ((hasFDerivAt_id y).add_const (planeDir 0)).fderiv
  have hEqv := congrArg (fun L => L v) (hev.mfderiv_eq :
    mfderiv 𝓘(ℝ, PlaneCoord) 𝓘(ℝ, ℂ) (g.c.cyl p j b ∘ fun w => w + planeDir 0) y =
      mfderiv 𝓘(ℝ, PlaneCoord) 𝓘(ℝ, ℂ) (g.c.cyl p j b) y)
  change mfderiv 𝓘(ℝ, PlaneCoord) 𝓘(ℝ, ℂ) (g.c.cyl p j b ∘ fun w => w + planeDir 0) y v =
    mfderiv 𝓘(ℝ, PlaneCoord) 𝓘(ℝ, ℂ) (g.c.cyl p j b) y v at hEqv
  rw [hcomp, hmf_add] at hEqv
  exact hEqv

lemma viewed_cyl_periodic {I : Context} {g : G I} (hg : g.Good) {p : g.D.P} (hp : p ∈ g.D.Ω)
    (sec : Sec g p) (j : Fin g.D.N) (b : Bool) {y : PlaneCoord} (hy : y ∈ wide (p.1 j)) :
    viewed g p sec (.inr (j, b)) (y + planeDir 0) = viewed g p sec (.inr (j, b)) y := by
  have hcyl := cyl_add_dir0 hg hp j b hy
  have hend : g.c.endPt p j b (y + planeDir 0) = g.c.endPt p j b y :=
    congrArg (g.D.norm p).ν hcyl
  funext r
  change frame g p (.inr (j, b)) (y + planeDir 0)
      (sec (g.c.cyl p j b (y + planeDir 0)) (g.deriv p (g.c.cyl p j b) (y + planeDir 0) (planeDir r.1))) r.2 =
    frame g p (.inr (j, b)) y
      (sec (g.c.cyl p j b y) (g.deriv p (g.c.cyl p j b) y (planeDir r.1))) r.2
  simp only [frame, hend, hcyl, deriv_cyl_add_dir0 hg hp j b hy]

/-! ### 2. Compact finite subcover Sobolev regularity inside a patch buffer -/

theorem sobolev_of_compact_in_buffer {I : Context} {g : G I} (hg : g.Good) {p : g.D.P} (hp : p ∈ g.D.Ω)
    {t : TgtTuple (modelWeightedAtlasData hg hp).dummyData}
    (ht : t ∈ tgtSections (modelWeightedAtlasData hg hp).dummyData g.D.k g.D.δ (1 / 2))
    {coreRep : (modelWeightedAtlasData hg hp).A → PlaneCoord → I.R}
    {endRep : NodeEnd g p → PlaneCoord → I.R}
    (hcore_cont : ∀ c, ContinuousOn (coreRep c) ((modelWeightedAtlasData hg hp).dummyData.puncturedCore c))
    (hcore_ae : ∀ c, t.1 c =ᵐ[volume.restrict ((modelWeightedAtlasData hg hp).dummyData.puncturedCore c)] coreRep c)
    (hcore_compat : ∀ c d y, y ∈ (modelWeightedAtlasData hg hp).dummyData.puncturedCore c →
      ((modelWeightedAtlasData hg hp).S.chart c).symm y ∈ ((modelWeightedAtlasData hg hp).S.chart d).source →
      (modelWeightedAtlasData hg hp).S.chart d (((modelWeightedAtlasData hg hp).S.chart c).symm y) ∈
        (modelWeightedAtlasData hg hp).dummyData.puncturedCore d →
      coreRep d ((modelWeightedAtlasData hg hp).S.chart d (((modelWeightedAtlasData hg hp).S.chart c).symm y)) =
        ((modelWeightedAtlasData hg hp).tgt.trans c d (((modelWeightedAtlasData hg hp).S.chart c).symm y)).mulVec
          (coreRep c y))
    (hend_cont : ∀ e, ContinuousOn (endRep e) (((modelWeightedAtlasData hg hp).dummyData.endData e).region.strip))
    (hend_per : ∀ e y, y ∈ (((modelWeightedAtlasData hg hp).dummyData.endData e).region.strip) →
      endRep e (y + planeDir 0) = endRep e y)
    (hend_ae : ∀ e, t.2 e =ᵐ[volume.restrict (((modelWeightedAtlasData hg hp).dummyData.endData e).region.strip)] endRep e)
    (hcollar : ∀ e y, y ∈ ((modelWeightedAtlasData hg hp).dummyData.endData e).collar →
      coreRep ((modelWeightedAtlasData hg hp).dummyData.endData e).chartIdx
        (((modelWeightedAtlasData hg hp).dummyData.endData e).change y) =
      (((modelWeightedAtlasData hg hp).dummyData.endData e).tgtFrame y).mulVec (endRep e y))
    (a : Patch g) {U : Set PlaneCoord} (hU : IsOpen U) (hU_cl : IsCompact (closure U))
    (hU_buf : closure U ⊆ buffer g p a) :
    let sec := reconstructedSec hg hp coreRep endRep
    ContinuousOn (viewed g p sec a) (closure U) ∧
      IsChartSobolevVec U (g.D.k - 1) 2 (viewed g p sec a) := by
  intro sec
  have hloc : ∀ z : closure U, ∃ W : Set PlaneCoord, IsOpen W ∧ z.1 ∈ W ∧
      ContinuousOn (viewed g p sec a) W ∧ IsChartSobolevVec W (g.D.k - 1) 2 (viewed g p sec a) :=
    fun z => viewed_local_sobolev hg hp ht hcore_cont hcore_ae hcore_compat
      hend_cont hend_per hend_ae hcollar a (hU_buf z.2)
  choose W hWo hzW hWc hWs using hloc
  have hcont : ContinuousOn (viewed g p sec a) (closure U) := fun z hz =>
    ((hWc ⟨z, hz⟩ z (hzW ⟨z, hz⟩)).continuousAt ((hWo ⟨z, hz⟩).mem_nhds (hzW ⟨z, hz⟩))).continuousWithinAt
  have hcov : closure U ⊆ ⋃ z : closure U, W z := fun z hz =>
    mem_iUnion.mpr ⟨⟨z, hz⟩, hzW ⟨z, hz⟩⟩
  obtain ⟨s, hs⟩ := hU_cl.elim_finite_subcover W hWo hcov
  have hUcov : U ⊆ ⋃ x : s, W x.1 := by
    intro z hz
    obtain ⟨w, hw⟩ := mem_iUnion.mp (hs (subset_closure hz))
    obtain ⟨hws, hzw⟩ := mem_iUnion.mp hw
    exact mem_iUnion.mpr ⟨⟨w, hws⟩, hzw⟩
  refine ⟨hcont, fun r => ?_⟩
  exact (finiteCover s U hU (fun x => W x.1) (fun x => hWo x.1) hUcov
    (g.D.k - 1) 2 ⟨by norm_num, by norm_num⟩
    (fun _ y => viewed g p sec a y r) (fun x => hWs x.1 r)
    (fun y => viewed g p sec a y r) (fun _ => EventuallyEq.rfl)).1

/-! ### 3. Core disk energy -/

theorem energy_coreDisk {I : Context} {g : G I} (hg : g.Good) {p : g.D.P} (hp : p ∈ g.D.Ω)
    {t : TgtTuple (modelWeightedAtlasData hg hp).dummyData}
    (ht : t ∈ tgtSections (modelWeightedAtlasData hg hp).dummyData g.D.k g.D.δ (1 / 2))
    {coreRep : (modelWeightedAtlasData hg hp).A → PlaneCoord → I.R}
    {endRep : NodeEnd g p → PlaneCoord → I.R}
    (hcore_cont : ∀ c, ContinuousOn (coreRep c) ((modelWeightedAtlasData hg hp).dummyData.puncturedCore c))
    (hcore_ae : ∀ c, t.1 c =ᵐ[volume.restrict ((modelWeightedAtlasData hg hp).dummyData.puncturedCore c)] coreRep c)
    (hcore_compat : ∀ c d y, y ∈ (modelWeightedAtlasData hg hp).dummyData.puncturedCore c →
      ((modelWeightedAtlasData hg hp).S.chart c).symm y ∈ ((modelWeightedAtlasData hg hp).S.chart d).source →
      (modelWeightedAtlasData hg hp).S.chart d (((modelWeightedAtlasData hg hp).S.chart c).symm y) ∈
        (modelWeightedAtlasData hg hp).dummyData.puncturedCore d →
      coreRep d ((modelWeightedAtlasData hg hp).S.chart d (((modelWeightedAtlasData hg hp).S.chart c).symm y)) =
        ((modelWeightedAtlasData hg hp).tgt.trans c d (((modelWeightedAtlasData hg hp).S.chart c).symm y)).mulVec
          (coreRep c y))
    (hend_cont : ∀ e, ContinuousOn (endRep e) (((modelWeightedAtlasData hg hp).dummyData.endData e).region.strip))
    (hend_per : ∀ e y, y ∈ (((modelWeightedAtlasData hg hp).dummyData.endData e).region.strip) →
      endRep e (y + planeDir 0) = endRep e y)
    (hend_ae : ∀ e, t.2 e =ᵐ[volume.restrict (((modelWeightedAtlasData hg hp).dummyData.endData e).region.strip)] endRep e)
    (hcollar : ∀ e y, y ∈ ((modelWeightedAtlasData hg hp).dummyData.endData e).collar →
      coreRep ((modelWeightedAtlasData hg hp).dummyData.endData e).chartIdx
        (((modelWeightedAtlasData hg hp).dummyData.endData e).change y) =
      (((modelWeightedAtlasData hg hp).dummyData.endData e).tgtFrame y).mulVec (endRep e y))
    (i : Fin g.c.m) :
    ∃ r : ℝ, energy g p (.inl i) (reconstructedSec hg hp coreRep endRep) r := by
  let sec := reconstructedSec hg hp coreRep endRep
  have hcl_sub : closure (disk 1) ⊆ Metric.closedBall (0 : PlaneCoord) 1 :=
    Metric.closure_ball_subset_closedBall
  have hcl_cpt : IsCompact (closure (disk 1)) :=
    (isCompact_closedBall (0 : PlaneCoord) 1).of_isClosed_subset isClosed_closure hcl_sub
  have hcl_buf : closure (disk 1) ⊆ buffer g p (.inl i) :=
    hcl_sub.trans (Metric.closedBall_subset_ball (by norm_num : (1 : ℝ) < 2))
  obtain ⟨hcont, hsob⟩ := sobolev_of_compact_in_buffer hg hp ht hcore_cont hcore_ae hcore_compat
    hend_cont hend_per hend_ae hcollar (.inl i) Metric.isOpen_ball hcl_cpt hcl_buf
  obtain ⟨G, hG, hint⟩ := hasCovJet_of_isChartSobolevVec Metric.isOpen_ball hsob
  refine ⟨0 + weightedIntegral (volume.restrict (disk 1)) (g.D.k - 1) 0 (fun _ => 0)
      (pieceJets 0 (viewed g p sec (.inl i)) G), rfl, hcont.mono subset_closure, G, hG, ?_, rfl⟩
  change Integrable (fun x => (∑ j ∈ Finset.range (g.D.k - 1 + 1),
      (pieceJets 0 (viewed g p sec (.inl i)) G x j) ^ 2) * Real.exp (2 * 0 * 0))
    (volume.restrict (disk 1))
  have heq : (fun x : PlaneCoord => (∑ j ∈ Finset.range (g.D.k - 1 + 1),
      (pieceJets 0 (viewed g p sec (.inl i)) G x j) ^ 2) * Real.exp (2 * 0 * 0)) =
      (fun x : PlaneCoord => ∑ j ∈ Finset.range (g.D.k - 1 + 1),
        (pieceJets 0 (viewed g p sec (.inl i)) G x j) ^ 2) := by
    funext x; simp
  rw [heq]; exact hint

/-! ### 4. Finite neck energy -/

theorem energy_finiteNeck {I : Context} {g : G I} (hg : g.Good) {p : g.D.P} (hp : p ∈ g.D.Ω)
    {t : TgtTuple (modelWeightedAtlasData hg hp).dummyData}
    (ht : t ∈ tgtSections (modelWeightedAtlasData hg hp).dummyData g.D.k g.D.δ (1 / 2))
    {coreRep : (modelWeightedAtlasData hg hp).A → PlaneCoord → I.R}
    {endRep : NodeEnd g p → PlaneCoord → I.R}
    (hcore_cont : ∀ c, ContinuousOn (coreRep c) ((modelWeightedAtlasData hg hp).dummyData.puncturedCore c))
    (hcore_ae : ∀ c, t.1 c =ᵐ[volume.restrict ((modelWeightedAtlasData hg hp).dummyData.puncturedCore c)] coreRep c)
    (hcore_compat : ∀ c d y, y ∈ (modelWeightedAtlasData hg hp).dummyData.puncturedCore c →
      ((modelWeightedAtlasData hg hp).S.chart c).symm y ∈ ((modelWeightedAtlasData hg hp).S.chart d).source →
      (modelWeightedAtlasData hg hp).S.chart d (((modelWeightedAtlasData hg hp).S.chart c).symm y) ∈
        (modelWeightedAtlasData hg hp).dummyData.puncturedCore d →
      coreRep d ((modelWeightedAtlasData hg hp).S.chart d (((modelWeightedAtlasData hg hp).S.chart c).symm y)) =
        ((modelWeightedAtlasData hg hp).tgt.trans c d (((modelWeightedAtlasData hg hp).S.chart c).symm y)).mulVec
          (coreRep c y))
    (hend_cont : ∀ e, ContinuousOn (endRep e) (((modelWeightedAtlasData hg hp).dummyData.endData e).region.strip))
    (hend_per : ∀ e y, y ∈ (((modelWeightedAtlasData hg hp).dummyData.endData e).region.strip) →
      endRep e (y + planeDir 0) = endRep e y)
    (hend_ae : ∀ e, t.2 e =ᵐ[volume.restrict (((modelWeightedAtlasData hg hp).dummyData.endData e).region.strip)] endRep e)
    (hcollar : ∀ e y, y ∈ ((modelWeightedAtlasData hg hp).dummyData.endData e).collar →
      coreRep ((modelWeightedAtlasData hg hp).dummyData.endData e).chartIdx
        (((modelWeightedAtlasData hg hp).dummyData.endData e).change y) =
      (((modelWeightedAtlasData hg hp).dummyData.endData e).tgtFrame y).mulVec (endRep e y))
    (j : Fin g.D.N) (h0 : p.1 j ≠ 0) (b : Bool) :
    ∃ r : ℝ, energy g p (.inr (j, b)) (reconstructedSec hg hp coreRep endRep) r := by
  let sec := reconstructedSec hg hp coreRep endRep
  cases b with
  | false =>
    refine ⟨0, ?_⟩
    simp [energy, localSq, h0]
  | true =>
    let S := length (p.1 j)
    let reg := (PieceKind.bubbleNeck S).region
    have hS_pos : 0 < S := lt_trans (by norm_num) (((hg.2.2.1.2 p hp).2.2 j).1 h0)
    have hstrip_buf : reg.strip ⊆ buffer g p (.inr (j, true)) := fun y hy =>
      ⟨hy.1.le, Or.inr hy.2.le⟩
    have hstrip_wide : reg.strip ⊆ wide (p.1 j) := fun y hy =>
      valid_mem_wide (hstrip_buf hy)
    have hcont : ContinuousOn (viewed g p sec (.inr (j, true))) reg.strip := fun z hz => by
      obtain ⟨W, hWo, hzW, hWc, _⟩ := viewed_local_sobolev hg hp ht hcore_cont hcore_ae hcore_compat
        hend_cont hend_per hend_ae hcollar (.inr (j, true)) (hstrip_buf hz)
      exact ((hWc z hzW).continuousAt (hWo.mem_nhds hzW)).continuousWithinAt
    have hper : IsPeriodicIn reg (viewed g p sec (.inr (j, true))) :=
      (ae_restrict_iff' reg.isOpen_strip.measurableSet).mpr
        (ae_of_all _ fun y hy => viewed_cyl_periodic hg hp sec j true (hstrip_wide hy))
    have hloc : IsChartSobolevLocVec reg.strip (g.D.k - 1) 2 (viewed g p sec (.inr (j, true))) :=
      localFromCover fun z hz => by
        obtain ⟨W, hWo, hzW, _, hWs⟩ := viewed_local_sobolev hg hp ht hcore_cont hcore_ae hcore_compat
          hend_cont hend_per hend_ae hcollar (.inr (j, true)) (hstrip_buf hz)
        exact ⟨W, hzW, hWo, hWs⟩
    obtain ⟨G, hG⟩ := glueOrdered reg.isOpen_strip hloc
    let U : Set PlaneCoord := {y | 0 < y 0 ∧ y 0 < 1 ∧ 0 < y 1 ∧ y 1 < 6 * S}
    have h0c : Continuous (fun y : PlaneCoord => y 0) := (EuclideanSpace.proj (0 : Fin 2)).continuous
    have h1c : Continuous (fun y : PlaneCoord => y 1) := (EuclideanSpace.proj (1 : Fin 2)).continuous
    have hU_open : IsOpen U :=
      (isOpen_lt continuous_const h0c).inter
        ((isOpen_lt h0c continuous_const).inter
          ((isOpen_lt continuous_const h1c).inter (isOpen_lt h1c continuous_const)))
    let K : Set PlaneCoord := {y | 0 ≤ y 0 ∧ y 0 ≤ 1 ∧ 0 ≤ y 1 ∧ y 1 ≤ 6 * S}
    have hK_closed : IsClosed K :=
      (isClosed_le continuous_const h0c).inter
        ((isClosed_le h0c continuous_const).inter
          ((isClosed_le continuous_const h1c).inter (isClosed_le h1c continuous_const)))
    have hK_sub_ball : K ⊆ Metric.closedBall (0 : PlaneCoord) (1 + 6 * S) := by
      intro y hy
      rw [Metric.mem_closedBall, dist_zero_right]
      have hnorm : ‖y‖ ^ 2 = (y 0) ^ 2 + (y 1) ^ 2 := by
        rw [PiLp.norm_sq_eq_of_L2, Fin.sum_univ_two]; simp
      have hsq : ‖y‖ ^ 2 ≤ (1 + 6 * S) ^ 2 := by
        rw [hnorm]; nlinarith [hy.1, hy.2.1, hy.2.2.1, hy.2.2.2]
      exact le_of_sq_le_sq hsq (by linarith)
    have hU_cl_sub_K : closure U ⊆ K :=
      closure_minimal (fun y hy => ⟨hy.1.le, hy.2.1.le, hy.2.2.1.le, hy.2.2.2.le⟩) hK_closed
    have hU_cl_cpt : IsCompact (closure U) :=
      (isCompact_closedBall (0 : PlaneCoord) (1 + 6 * S)).of_isClosed_subset isClosed_closure
        (hU_cl_sub_K.trans hK_sub_ball)
    have hU_cl_buf : closure U ⊆ buffer g p (.inr (j, true)) :=
      hU_cl_sub_K.trans fun y hy => ⟨hy.2.2.1, Or.inr hy.2.2.2⟩
    obtain ⟨_, hU_sob⟩ := sobolev_of_compact_in_buffer hg hp ht hcore_cont hcore_ae hcore_compat
      hend_cont hend_per hend_ae hcollar (.inr (j, true)) hU_open hU_cl_cpt hU_cl_buf
    obtain ⟨G_box, hG_box, hint_box⟩ := hasCovJet_of_isChartSobolevVec hU_open hU_sob
    have hU_sub_strip : U ⊆ reg.strip := fun y hy => ⟨hy.2.2.1, hy.2.2.2⟩
    have hU_sub_per : U ⊆ reg.period := fun y hy => ⟨hy.1.le, hy.2.1, hy.2.2.1.le, hy.2.2.2.le⟩
    have hper_ae_U : (reg.period : Set PlaneCoord) =ᵐ[volume] U := by
      refine MeasureTheory.ae_eq_set.mpr ⟨?_, ?_⟩
      · have hdiff : reg.period \ U ⊆
            {y : PlaneCoord | y 0 = 0} ∪
              ({y : PlaneCoord | y 1 = 0} ∪ {y : PlaneCoord | y 1 = 6 * S}) := by
          rintro y ⟨⟨h0le, h0lt, h1le, h1leS⟩, hnU⟩
          by_cases h0eq : y 0 = 0
          · exact Or.inl h0eq
          · by_cases h1eq : y 1 = 0
            · exact Or.inr (Or.inl h1eq)
            · by_cases h1eqS : y 1 = 6 * S
              · exact Or.inr (Or.inr h1eqS)
              · exact (hnU ⟨lt_of_le_of_ne h0le (Ne.symm h0eq), h0lt,
                  lt_of_le_of_ne h1le (Ne.symm h1eq), lt_of_le_of_ne h1leS h1eqS⟩).elim
        exact measure_mono_null hdiff
          (measure_union_null (volume_coord_eq_zero 0 0)
            (measure_union_null (volume_coord_eq_zero 1 0) (volume_coord_eq_zero 1 (6 * S))))
      · rw [Set.diff_eq_empty.mpr hU_sub_per]; simp
    have hG_eq : ∀ w : List (Fin 2), w.length ≤ g.D.k - 1 →
        G w =ᵐ[volume.restrict U] G_box w := fun w hw =>
      wordUnique hU_open w (restrictWord reg.isOpen_strip hU_open hU_sub_strip (hG w hw)) (hG_box w hw)
    have hpj_eq : (fun x => ∑ m ∈ Finset.range (g.D.k - 1 + 1),
          (pieceJets 0 (viewed g p sec (.inr (j, true))) G x m) ^ 2) =ᵐ[volume.restrict U]
        (fun x => ∑ m ∈ Finset.range (g.D.k - 1 + 1),
          (pieceJets 0 (viewed g p sec (.inr (j, true))) G_box x m) ^ 2) := by
      have hall : ∀ᵐ x ∂(volume.restrict U),
          ∀ m ∈ Finset.range (g.D.k - 1 + 1),
            ∀ u : Fin m → Fin 2, G (List.ofFn u) x = G_box (List.ofFn u) x := by
        refine (ae_ball_iff (Finset.countable_toSet _)).mpr fun m hm => ae_all_iff.mpr fun u => ?_
        have hlen : (List.ofFn u).length ≤ g.D.k - 1 := by
          rw [List.length_ofFn]; exact Nat.lt_succ_iff.mp (Finset.mem_range.mp hm)
        exact hG_eq (List.ofFn u) hlen
      filter_upwards [hall] with x hx
      refine Finset.sum_congr rfl fun m hm => ?_
      cases m with
      | zero => rfl
      | succ m' =>
        rw [pieceJets_succ_sq, pieceJets_succ_sq]
        refine Finset.sum_congr rfl fun u _ => ?_
        rw [hx (m' + 1) hm u]
    have hδ_pos : 0 < g.D.δ := hg.1.2.2.2.2.2.2.2.2.2.1
    have hdom_int : Integrable (fun x => Real.exp (2 * g.D.δ * (6 * S)) *
        ∑ m ∈ Finset.range (g.D.k - 1 + 1),
          (pieceJets 0 (viewed g p sec (.inr (j, true))) G_box x m) ^ 2) (volume.restrict U) :=
      hint_box.const_mul _
    have hwt_U : weightedFinite (volume.restrict U) (g.D.k - 1) g.D.δ reg.distance
        (pieceJets 0 (viewed g p sec (.inr (j, true))) G) := by
      refine hdom_int.mono' ?_ ?_
      · refine (hint_box.aestronglyMeasurable.congr hpj_eq.symm).mul ?_
        exact (Real.continuous_exp.comp (continuous_const.mul reg.continuous_distance)).aestronglyMeasurable
      · filter_upwards [hpj_eq, ae_restrict_mem hU_open.measurableSet] with x hx hxU
        rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (Finset.sum_nonneg fun _ _ => sq_nonneg _)
          (Real.exp_pos _).le), hx, mul_comm]
        refine mul_le_mul_of_nonneg_right ?_ (Finset.sum_nonneg fun _ _ => sq_nonneg _)
        refine Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left ?_ (by linarith))
        exact (min_le_left _ _).trans (by change x 1 - 0 ≤ 6 * S; linarith [hxU.2.2.2])
    have hwt_per : weightedFinite (volume.restrict reg.period) (g.D.k - 1) g.D.δ reg.distance
        (pieceJets 0 (viewed g p sec (.inr (j, true))) G) := by
      rwa [Measure.restrict_congr_set hper_ae_U]
    refine ⟨frameNormSq (0 : Vec I) + weightedIntegral (volume.restrict reg.period)
        (g.D.k - 1) g.D.δ reg.distance (pieceJets 0 (viewed g p sec (.inr (j, true))) G), ?_⟩
    simp only [energy, localSq, if_neg h0, ↓reduceIte, OpenPiece]
    exact ⟨hcont, hper, trivial, G, hG, hwt_per, rfl⟩

end ImplicitAtlas.Impl.Full.GW.AtlasRegularity.GeometricFamily.Fredholm.NearbyIndex.Weighted.Model.Spaces.TgtSurj
