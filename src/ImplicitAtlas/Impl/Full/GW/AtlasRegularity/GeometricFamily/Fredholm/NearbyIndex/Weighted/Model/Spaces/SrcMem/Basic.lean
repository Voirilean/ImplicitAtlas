import Mathlib
import ImplicitAtlas.Specs.Full.GW.AtlasFredholmWeightedModelParts
import ImplicitAtlas.Impl.Full.EL.SobolevSectionsBanach.Algebra
import ImplicitAtlas.Impl.Full.EL.CylindricalElliptic.PuncturedCoreRegression
import ImplicitAtlas.Impl.Full.GW.AtlasRegularity.GeometricFamily.Fredholm.NearbyIndex.Weighted.Model.Atlas.Basic
import ImplicitAtlas.Impl.Full.GW.AtlasRegularity.GeometricFamily.Fredholm.NearbyIndex.Weighted.Model.Spaces.SrcMem.StripSobolev
import ImplicitAtlas.Impl.Full.GW.AtlasRegularity.GeometricFamily.Fredholm.NearbyIndex.Weighted.Model.Spaces.SrcMem.EndRem
import ImplicitAtlas.Impl.Full.GW.AtlasRegularity.GeometricFamily.Fredholm.NearbyIndex.Weighted.Model.Spaces.SrcMem.AnnulusPullback

/-!
# Source Space Membership for `modelWeightedAtlasData`

Proves `NearbyWeightedSrcMem`: for `p` near `0 : g.D.P` with `p ∈ g.D.Ω`, the canonical map
`A.srcMap w` sends every element of `FrozenSubspace w p` into
`srcSections A.dummyData g.D.k g.D.δ (1 / 2)` where `A = modelWeightedAtlasData hg hp`.
-/

noncomputable section
open scoped BigOperators ENNReal Manifold ContDiff Topology
open ImplicitAtlas.Full ImplicitAtlas.Full.GW ImplicitAtlas.Full.GW.AtlasFamily
open ImplicitAtlas.Full.GW.AtlasFamily.FredholmParts.Index.Weighted
open ImplicitAtlas.Full.GW.AtlasFamily.FredholmParts.Index.Weighted.Model
open ImplicitAtlas.Full.AN ImplicitAtlas.Full.EL
open ImplicitAtlas.Full.EL.Impl.SobolevSectionsBanach.Algebra
open ImplicitAtlas.Impl.Full.GW.AtlasRegularity.GeometricFamily.Fibres.Insert
open ImplicitAtlas.Impl.Full.GW.AtlasRegularity.GeometricFamily.Fibres.Spaces.Sobolev
open ImplicitAtlas.Impl.Full.GW.AtlasRegularity.GeometricFamily.Fredholm.NearbyIndex.Weighted.Model.Atlas
open ImplicitAtlas.Impl.Full.GW.AtlasRegularity.GeometricFamily.Fredholm.NearbyIndex.Weighted.Model.Spaces.SrcMem
open MeasureTheory Set Filter Metric

namespace ImplicitAtlas.Impl.Full.GW.AtlasRegularity.GeometricFamily.Fredholm.NearbyIndex.Weighted.Model.Spaces.SrcMem.Basic

set_option maxHeartbeats 2400000

private lemma isChartSobolevVec_congr_eqOn {ι : Type*} [Fintype ι] {U : Set PlaneCoord}
    (hU : IsOpen U) {k : ℕ} {p : ℝ≥0∞} {f₁ f₂ : PlaneCoord → ι → ℝ}
    (heq : EqOn f₁ f₂ U) (hf : IsChartSobolevVec U k p f₁) :
    IsChartSobolevVec U k p f₂ := by
  intro i
  rcases hf i with ⟨G, hG⟩
  refine ⟨G, fun ab hab => ⟨?_, (hG ab hab).2⟩⟩
  exact (chartWeakDerivWord_congr U _
    (ae_restrict_of_forall_mem hU.measurableSet fun x hx => congrFun (heq hx) i) _).mp
    (hG ab hab).1

private lemma srcMap_core_eq {I : Context} {g : G I} (hg : g.Good) {p : g.D.P} (hp : p ∈ g.D.Ω)
    (w : W g) (ξ : FrozenSubspace w p) (i : Fin g.c.m) {y : PlaneCoord} (hy : y ∈ disk 1) :
    ((Atlas.Basic.modelWeightedAtlasData hg hp).srcMap w ξ).1 (.inl i) y =
      g.coreField p (w.fld p ξ.1) i y := by
  have hy2 : y ∈ disk 2 := Metric.ball_subset_ball (by norm_num) hy
  change g.frame i ((coreDiskChart hg hp i) ((coreDiskChart hg hp i).symm y))
      (w.fld p ξ.1 ((g.D.norm p).ν ((coreDiskChart hg hp i).symm y))) =
    g.frame i y (w.fld p ξ.1 (g.c.pos p i y))
  rw [(coreDiskChart hg hp i).right_inv hy2]
  rfl

private lemma srcMap_node_eq {I : Context} {g : G I} (hg : g.Good) {p : g.D.P} (hp : p ∈ g.D.Ω)
    (w : W g) (ξ : FrozenSubspace w p) (e : NodeEnd g p) {y : PlaneCoord} (hy : 0 < y 1) :
    ((Atlas.Basic.modelWeightedAtlasData hg hp).srcMap w ξ).1 (.inr (.inl e)) (endToDisc y) =
      g.neckField p (w.fld p ξ.1) e.1.1 e.1.2 y := by
  change g.nodeFrame e.1.1
      (g.tube.pt (g.u p ((g.D.norm p).ν (nodeDiscMap hg hp e (endToDisc y)))) (g.node e.1.1)
        (w.fld p ξ.1 ((g.D.norm p).ν (nodeDiscMap hg hp e (endToDisc y))))) =
    g.nodeFrame e.1.1
      (g.tube.pt (g.u p (g.c.endPt p e.1.1 e.1.2 y)) (g.node e.1.1)
        (w.fld p ξ.1 (g.c.endPt p e.1.1 e.1.2 y)))
  rw [nodeDiscMap_endToDisc hg hp e hy]

private lemma srcMap_neck_eq {I : Context} {g : G I} (hg : g.Good) {p : g.D.P} (hp : p ∈ g.D.Ω)
    (w : W g) (ξ : FrozenSubspace w p) (j : {j : Fin g.D.N // p.1 j ≠ 0}) {y : PlaneCoord}
    (hy0 : 0 < y 1) (hy1 : y 1 < 6 * length (p.1 j.1)) :
    ((Atlas.Basic.modelWeightedAtlasData hg hp).srcMap w ξ).1 (.inr (.inr j)) (endToDisc y) =
      g.neckField p (w.fld p ξ.1) j.1 true y := by
  change g.nodeFrame j.1
      (g.tube.pt (g.u p ((g.D.norm p).ν (neckAnnulusMap g p j (endToDisc y)))) (g.node j.1)
        (w.fld p ξ.1 ((g.D.norm p).ν (neckAnnulusMap g p j (endToDisc y))))) =
    g.nodeFrame j.1
      (g.tube.pt (g.u p (g.c.endPt p j.1 true y)) (g.node j.1)
        (w.fld p ξ.1 (g.c.endPt p j.1 true y)))
  rw [neckAnnulusMap_endToDisc hg hp j hy0 hy1]

private lemma isPuncturedSobolev_srcMap {I : Context} [Nontrivial I.V] {g : G I} {w : W g}
    (hg : g.Good) {p : g.D.P} (hp : p ∈ g.D.Ω) (hSp : w.SpacesAt p)
    (hp_small : ∀ j : Fin g.D.N, ‖p.1 j‖ < Real.exp (-1)) (ξ : FrozenSubspace w p) :
    let A := Atlas.Basic.modelWeightedAtlasData hg hp
    A.dummyData.IsPuncturedSobolevSection A.dummyData.src g.D.k 2 (A.srcMap w ξ).1 := by
  intro A
  have hδ_pos : 0 < g.D.δ := by
    rcases hg.1 with ⟨_, _, _, _, _, _, _, _, _, hδ, _⟩
    exact hδ
  have hisOpen_pcore : ∀ a : A.A, IsOpen (A.dummyData.puncturedCore a) := fun a => by
    have heq : A.dummyData.puncturedCore a = A.S.core a ∩ A.dummyData.puncturedTarget a := by
      ext y
      exact ⟨fun ⟨hy1, hy2⟩ => ⟨hy1, (A.S.relCompact_core a).2 (subset_closure hy1), hy2⟩,
        fun ⟨hy1, _, hy2⟩ => ⟨hy1, hy2⟩⟩
    rw [heq]
    exact (A.S.isOpen_core a).inter
      (A.dummyData.isOpen_puncturedTarget_of_separated A.separatedAtlas a)
  have hsrc : g.SourceSq p (w.fld p ξ.1) (w.coeff p ξ.1) (‖ξ.1‖ ^ 2) := hSp.2.2.1 ξ.1
  rcases hsrc with ⟨_, a_core, b_cyl, hcore_sq, hcyl_sq, _⟩
  refine ⟨?_, ?_⟩
  · -- Punctured compatibility via `A.srcTriv_trans`.
    intro a b
    have hsub : A.dummyData.puncturedOverlap a b ⊆ A.S.overlap a b := fun y hy => hy.1
    refine ae_restrict_of_ae_restrict_of_subset hsub ?_
    refine ae_restrict_of_forall_mem (A.openOverlaps a b).measurableSet fun y hy => ?_
    have hz_a : (A.S.chart a).symm y ∈ (A.S.chart a).source := (A.S.chart a).map_target hy.1
    have hz_b : (A.S.chart a).symm y ∈ (A.S.chart b).source := hy.2
    change A.srcTriv b ((A.S.chart b).symm ((A.S.chart b) ((A.S.chart a).symm y)))
        (w.fld p ξ.1 ((g.D.norm p).ν ((A.S.chart b).symm ((A.S.chart b) ((A.S.chart a).symm y))))) =
      (A.src.trans a b ((A.S.chart a).symm y)).mulVec
        (A.srcTriv a ((A.S.chart a).symm y) (w.fld p ξ.1 ((g.D.norm p).ν ((A.S.chart a).symm y))))
    rw [(A.S.chart b).left_inv hz_b]
    exact A.srcTriv_trans a b ((A.S.chart a).symm y) hz_a hz_b _
  · -- Local `W^{k,2}` regularity on each punctured core chart.
    intro a
    rcases a with i | e | j
    · -- Core disk chart `.inl i`.
      rcases hcore_sq i with ⟨hcont, J, hJ, hW⟩
      have hsub12 : disk 1 ⊆ disk 2 := Metric.ball_subset_ball (by norm_num)
      have hJ1 : HasCovJet (disk 1) 0 g.D.k (g.coreField p (w.fld p ξ.1) i) J :=
        hasCovJet_mono hsub12 Metric.isOpen_ball.measurableSet hJ
      have hE1 : IntegrableOn
          (fun y => ∑ m ∈ Finset.range (g.D.k + 1),
            (pieceJets 0 (g.coreField p (w.fld p ξ.1) i) J y m) ^ 2) (disk 1) volume := by
        have h := hW.1
        unfold weightedFinite at h
        simpa only [mul_zero, Real.exp_zero, mul_one] using h
      have hsob_core : IsChartSobolevVec (disk 1) g.D.k 2 (g.coreField p (w.fld p ξ.1) i) := fun m =>
        (isChartSobolev_of_hasCovJet Metric.isOpen_ball (hcont.mono hsub12) hJ1 hE1 m).1
      have hsob_disk : IsChartSobolevVec (disk 1) g.D.k 2 ((A.srcMap w ξ).1 (.inl i)) :=
        isChartSobolevVec_congr_eqOn Metric.isOpen_ball
          (fun y hy => (srcMap_core_eq hg hp w ξ i hy).symm) hsob_core
      exact isChartSobolevVec_restrict (disk 1) (A.dummyData.puncturedCore (.inl i))
        (hisOpen_pcore (.inl i)) (fun y hy => hy.1) g.D.k 2 hsob_disk
    · -- Node disc chart `.inr (.inl e)`.
      have hcyl := hcyl_sq e.1.1
      simp only [CylSq, e.2, ↓reduceIte] at hcyl
      rcases hcyl with ⟨xT, xF, hT, hF, _⟩
      have hpiece_all : ContinuousOn (g.neckField p (w.fld p ξ.1) e.1.1 e.1.2)
            {y | valid 0 (y 1)} ∧
          IsPeriodicIn (CylinderRegion.positive 0) (g.neckField p (w.fld p ξ.1) e.1.1 e.1.2) ∧
          HasPieceNormSq (CylinderRegion.positive 0) 0 g.D.k g.D.δ
            (g.nodeFrame e.1.1 (w.fld p ξ.1 (g.c.pair p e.1.1 0)))
            (g.neckField p (w.fld p ξ.1) e.1.1 e.1.2) (if e.1.2 then xT else xF) := by
        cases hb : e.1.2
        · simp only [hb, Bool.false_eq_true, ↓reduceIte]
          exact ⟨hF.1, hF.2.1, hF.2.2.2⟩
        · simp only [hb, ↓reduceIte]
          exact ⟨hT.1, hT.2.1, hT.2.2.2⟩
      have hcont_strip : ContinuousOn (g.neckField p (w.fld p ξ.1) e.1.1 e.1.2)
          (CylinderRegion.positive 0).strip :=
        hpiece_all.1.mono fun y hy => ⟨le_of_lt hy, Or.inl rfl⟩
      have hrect : IsChartSobolevVec
          {y : PlaneCoord | -1 < y 0 ∧ y 0 < 1 ∧ 0 < y 1 ∧ y 1 < 3} g.D.k 2
          (g.neckField p (w.fld p ξ.1) e.1.1 e.1.2) :=
        isChartSobolevVec_rect_of_hasPieceNormSq (r := CylinderRegion.positive 0) hδ_pos.le
          (fun y hy => by simpa [CylinderRegion.distance] using hy.2.2)
          (fun y hy h0 h1 => ⟨h0, h1, le_of_lt hy⟩)
          hcont_strip hpiece_all.2.1 hpiece_all.2.2 le_rfl le_rfl
          (fun y hy => hy.2.2.1)
      have hann : IsChartSobolevVec
          {z : PlaneCoord | Real.exp (-2) < ‖z‖ ∧ ‖z‖ < Real.exp (-(1 / 8))} g.D.k 2
          ((A.srcMap w ξ).1 (.inr (.inl e))) :=
        isChartSobolevVec_annulus_of_rect (a := 0) (b := 3) (s₁ := 1 / 8) (s₂ := 2)
          (by norm_num) (by norm_num) (by norm_num) hrect
          (fun y hy0 _ => srcMap_node_eq hg hp w ξ e hy0)
      have hsub_ann : A.dummyData.puncturedCore (.inr (.inl e)) ⊆
          {z : PlaneCoord | Real.exp (-2) < ‖z‖ ∧ ‖z‖ < Real.exp (-(1 / 8))} := by
        intro z hz
        have hlt : ‖z‖ < Real.exp (-(1 / 8)) := by
          have h1 : z ∈ disk (Real.exp (-1 / 8)) := hz.1
          simp only [disk, Metric.mem_ball, dist_zero_right] at h1
          simpa [neg_div] using h1
        have hgt : Real.exp (-2) < ‖z‖ := by
          by_contra hle
          push_neg at hle
          have hmem_exc : z ∈ (A.dummyData.endData e).excised := by
            simpa [A, Atlas.Basic.modelWeightedAtlasData, WeightedAtlasData.dummyData,
              WeightedAtlasData.toData, WeightedEndGeom.toCylindricalEnd, modelEndGeom,
              Metric.mem_closedBall, dist_zero_right] using hle
          exact hz.2 (Set.mem_iUnion.mpr ⟨e, z, hmem_exc, rfl⟩)
        exact ⟨hgt, hlt⟩
      exact isChartSobolevVec_restrict _ (A.dummyData.puncturedCore (.inr (.inl e)))
        (hisOpen_pcore (.inr (.inl e))) hsub_ann g.D.k 2 hann
    · -- Neck annulus chart `.inr (.inr j)`.
      have hcyl := hcyl_sq j.1
      simp only [CylSq, j.2, ↓reduceIte] at hcyl
      rcases hcyl with ⟨c, hcont, hper, _, hpiece⟩
      have ha_pos : 0 < ‖p.1 j.1‖ := norm_pos_iff.mpr j.2
      have hL_gt : (1 : ℝ) < 6 * length (p.1 j.1) := by
        unfold length
        have hlog : Real.log ‖p.1 j.1‖ < -1 := by
          rw [Real.log_lt_iff_lt_exp ha_pos]
          exact hp_small j.1
        linarith
      have hcont_strip : ContinuousOn (g.neckField p (w.fld p ξ.1) j.1 true)
          (CylinderRegion.finite 0 (6 * length (p.1 j.1))).strip :=
        hcont.mono fun y hy => ⟨le_of_lt hy.1, Or.inr (le_of_lt hy.2)⟩
      have hrect : IsChartSobolevVec
          {y : PlaneCoord | -1 < y 0 ∧ y 0 < 1 ∧ 0 < y 1 ∧ y 1 < 6 * length (p.1 j.1)} g.D.k 2
          (g.neckField p (w.fld p ξ.1) j.1 true) :=
        isChartSobolevVec_rect_of_hasPieceNormSq
          (r := CylinderRegion.finite 0 (6 * length (p.1 j.1))) hδ_pos.le
          (fun y hy => by
            simp only [CylinderRegion.distance, sub_zero, le_min_iff]
            exact ⟨hy.2.2.1, sub_nonneg.mpr hy.2.2.2⟩)
          (fun y hy h0 h1 => ⟨h0, h1, le_of_lt hy.1, le_of_lt hy.2⟩)
          hcont_strip hper hpiece le_rfl le_rfl (fun y hy => ⟨hy.2.2.1, hy.2.2.2⟩)
      have hann : IsChartSobolevVec
          {z : PlaneCoord | Real.exp (-(6 * length (p.1 j.1) - 1 / 8)) < ‖z‖ ∧
            ‖z‖ < Real.exp (-(1 / 8))} g.D.k 2
          ((A.srcMap w ξ).1 (.inr (.inr j))) :=
        isChartSobolevVec_annulus_of_rect (a := 0) (b := 6 * length (p.1 j.1))
          (s₁ := 1 / 8) (s₂ := 6 * length (p.1 j.1) - 1 / 8)
          (by norm_num) (by linarith) (by linarith) hrect
          (fun y hy0 hy1 => srcMap_neck_eq hg hp w ξ j hy0 hy1)
      have hsub_ann : A.dummyData.puncturedCore (.inr (.inr j)) ⊆
          {z : PlaneCoord | Real.exp (-(6 * length (p.1 j.1) - 1 / 8)) < ‖z‖ ∧
            ‖z‖ < Real.exp (-(1 / 8))} := by
        intro z hz
        have hcore : ‖p.1 j.1‖ * Real.exp (1 / 8) < ‖z‖ ∧ ‖z‖ < Real.exp (-1 / 8) := hz.1
        have hexp_eq : Real.exp (-(6 * length (p.1 j.1) - 1 / 8)) =
            ‖p.1 j.1‖ * Real.exp (1 / 8) := by
          unfold length
          have h1 : -(6 * (-Real.log ‖p.1 j.1‖ / 6) - 1 / 8) = Real.log ‖p.1 j.1‖ + 1 / 8 := by ring
          rw [h1, Real.exp_add, Real.exp_log ha_pos]
        exact ⟨hexp_eq.symm ▸ hcore.1, by simpa [neg_div] using hcore.2⟩
      exact isChartSobolevVec_restrict _ (A.dummyData.puncturedCore (.inr (.inr j)))
        (hisOpen_pcore (.inr (.inr j))) hsub_ann g.D.k 2 hann

/-- Main theorem: `A.srcMap w ξ ∈ srcSections A.dummyData g.D.k g.D.δ (1 / 2)` for `p` near `0`. -/
theorem proved :
    ∀ (I : Context) [Nontrivial I.V] (g : G I) (w : W g) (hg : g.Good), w.Good →
      ∀ᶠ p in nhds (0 : g.D.P), ∀ (hp : p ∈ g.D.Ω),
        let A := Atlas.Basic.modelWeightedAtlasData hg hp
        ∀ ξ, A.srcMap w ξ ∈ srcSections A.dummyData g.D.k g.D.δ (1 / 2) := by
  intro I _ g w hg hw
  have hsmall_ev : ∀ᶠ p in 𝓝 (0 : g.D.P), ∀ j : Fin g.D.N, ‖p.1 j‖ < Real.exp (-1) := by
    have hopen : IsOpen {p : g.D.P | ∀ j : Fin g.D.N, ‖p.1 j‖ < Real.exp (-1)} := by
      have heq : {p : g.D.P | ∀ j : Fin g.D.N, ‖p.1 j‖ < Real.exp (-1)} =
          ⋂ j : Fin g.D.N, {p : g.D.P | ‖p.1 j‖ < Real.exp (-1)} := by
        ext p; simp
      rw [heq]
      refine isOpen_iInter_of_finite fun j => ?_
      exact isOpen_lt ((continuous_apply j).comp continuous_fst).norm continuous_const
    have h0 : (0 : g.D.P) ∈ {p : g.D.P | ∀ j : Fin g.D.N, ‖p.1 j‖ < Real.exp (-1)} := fun j => by
      simp [Real.exp_pos]
    exact hopen.mem_nhds h0
  filter_upwards [hw.2.2.2.2.2, hsmall_ev] with p ⟨hSp, _⟩ hp_small hp
  intro A ξ
  have hsrc : g.SourceSq p (w.fld p ξ.1) (w.coeff p ξ.1) (‖ξ.1‖ ^ 2) := hSp.2.2.1 ξ.1
  rcases hsrc with ⟨_, _, b_cyl, _, hcyl_sq, _⟩
  refine ⟨isPuncturedSobolev_srcMap hg hp hSp hp_small ξ, ?_, ?_, ?_⟩
  · -- Main-end vanishing is vacuous for bubble ends.
    intro e hmain
    exact False.elim hmain
  · -- Weighted remainder on each bubble end lies in `IsEndSobolevVec`.
    intro e
    have hcyl := hcyl_sq e.1.1
    simp only [CylSq, e.2, ↓reduceIte] at hcyl
    rcases hcyl with ⟨xT, xF, hT, hF, _⟩
    cases hb : e.1.2
    · have hper : IsPeriodicIn (CylinderRegion.positive 0)
          (g.neckField p (w.fld p ξ.1) e.1.1 e.1.2) := by
        simpa [hb] using hF.2.1
      have hpiece : HasPieceNormSq (CylinderRegion.positive 0) 0 g.D.k g.D.δ
          (g.nodeFrame e.1.1 (w.fld p ξ.1 (g.c.pair p e.1.1 0)))
          (g.neckField p (w.fld p ξ.1) e.1.1 e.1.2) xF := by
        simpa [hb] using hF.2.2.2
      exact isEndSobolevVec_weighted_rem hper hpiece
    · have hper : IsPeriodicIn (CylinderRegion.positive 0)
          (g.neckField p (w.fld p ξ.1) e.1.1 e.1.2) := by
        simpa [hb] using hT.2.1
      have hpiece : HasPieceNormSq (CylinderRegion.positive 0) 0 g.D.k g.D.δ
          (g.nodeFrame e.1.1 (w.fld p ξ.1 (g.c.pair p e.1.1 0)))
          (g.neckField p (w.fld p ξ.1) e.1.1 e.1.2) xT := by
        simpa [hb] using hT.2.2.2
      exact isEndSobolevVec_weighted_rem hper hpiece
  · -- Collar compatibility between core chart expression and weighted end expression.
    intro e
    refine ae_restrict_of_forall_mem (A.endGeom e).isOpen_collar.measurableSet fun y hy => ?_
    change A.srcTriv (A.endGeom e).chartIdx
        ((A.S.chart (A.endGeom e).chartIdx).symm ((A.endGeom e).change y))
        (w.fld p ξ.1 ((g.D.norm p).ν ((A.S.chart (A.endGeom e).chartIdx).symm ((A.endGeom e).change y)))) =
      ((A.endGeom e).srcFrame y).mulVec
        (g.nodeFrame e.1.1 (w.fld p ξ.1 (g.c.pair p e.1.1 0)) +
          Real.exp (-g.D.δ * ((A.endGeom e).direction.region (A.endGeom e).start).distance y) •
            (Real.exp (g.D.δ * ((A.endGeom e).direction.region (A.endGeom e).start).distance y) •
              (g.neckField p (w.fld p ξ.1) e.1.1 e.1.2 y -
                g.nodeFrame e.1.1 (w.fld p ξ.1 (g.c.pair p e.1.1 0)))))
    rw [A.end_change_eq e y hy, A.end_srcFrame_eq e y hy]
    rw [smul_smul, ← Real.exp_add]
    have hzero : -g.D.δ * ((A.endGeom e).direction.region (A.endGeom e).start).distance y +
        g.D.δ * ((A.endGeom e).direction.region (A.endGeom e).start).distance y = 0 := by ring
    rw [hzero, Real.exp_zero, one_smul, add_sub_cancel]
    rfl

end ImplicitAtlas.Impl.Full.GW.AtlasRegularity.GeometricFamily.Fredholm.NearbyIndex.Weighted.Model.Spaces.SrcMem.Basic
