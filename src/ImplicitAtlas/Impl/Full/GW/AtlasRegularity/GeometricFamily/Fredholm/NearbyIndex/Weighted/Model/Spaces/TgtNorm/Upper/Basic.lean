import Mathlib
import ImplicitAtlas.Impl.Full.GW.AtlasRegularity.GeometricFamily.Fredholm.NearbyIndex.Weighted.Model.Spaces.TgtNorm.Upper.EndTail
import ImplicitAtlas.Impl.Full.GW.AtlasRegularity.GeometricFamily.Fredholm.NearbyIndex.Weighted.Model.Spaces.TgtNorm.Upper.Annulus
import ImplicitAtlas.Impl.Full.GW.AtlasRegularity.GeometricFamily.Fredholm.NearbyIndex.Weighted.Model.Spaces.TgtNorm.Upper.FrameEq

/-!
# Target Norm Upper Bound: Assembly (`XT3_GW_WMODEL_TGT_NORM_UPPER`)

Combines:
1. Core disk chart bounds (`coreDisk_norm_bound`),
2. Node disc punctured-core bounds via `annulus_norm_bound` + `nodeDisc_tgtMap_eq`,
3. Neck annulus punctured-core bounds via `annulus_norm_bound` + `neckAnnulus_tgtMap_eq`,
4. Cylindrical bubble end tail bounds (`endTail_norm_bound`),
and sums over the finite index sets `ModelChart g p` and `NodeEnd g p` to prove
`tgtNorm A.dummyData g.D.k g.D.δ (1 / 2) (A.tgtMap w η) ≤ C₄ * ‖η‖`.
-/

noncomputable section
open scoped Manifold ContDiff Topology ENNReal
open ImplicitAtlas.Full ImplicitAtlas.Full.GW ImplicitAtlas.Full.GW.AtlasFamily
open ImplicitAtlas.Full.GW.AtlasFamily.FredholmParts.Index.Weighted.Model
open ImplicitAtlas.Full.AN ImplicitAtlas.Full.EL
open ImplicitAtlas.Impl.Full.GW.AtlasRegularity.GeometricFamily.Fredholm.NearbyIndex.Weighted.Model.Atlas
open ImplicitAtlas.Impl.Full.GW.AtlasRegularity.GeometricFamily.Residual.Small
open ImplicitAtlas.Impl.Full.GW.AtlasRegularity.GeometricFamily.Fibres.Pieces
open Set MeasureTheory Filter

namespace ImplicitAtlas.Impl.Full.GW.AtlasRegularity.GeometricFamily.Fredholm.NearbyIndex.Weighted.Model.Spaces.TgtNorm.Upper.Basic

set_option maxHeartbeats 2000000
set_option maxRecDepth 3000

private lemma nodeDisc_norm_bound {I : Context} {g : G I} (w : W g) (hg : g.Good) {p : g.D.P}
    (hp : p ∈ g.D.Ω) (hsp : w.SpacesAt p) (e : NodeEnd g p) :
    ∃ C : ℝ, 0 < C ∧ ∀ η : (w.f p).H,
      chartSobolevNormVec
        ((Atlas.Basic.modelWeightedAtlasData hg hp).dummyData.puncturedCore (.inr (.inl e)))
        (g.D.k - 1) 2 (((Atlas.Basic.modelWeightedAtlasData hg hp).tgtMap w η).1 (.inr (.inl e))) ≤
        C * ‖η‖ := by
  let A := Atlas.Basic.modelWeightedAtlasData hg hp
  let U := A.dummyData.puncturedCore (.inr (.inl e))
  have hU_sub : U ⊆ {z : PlaneCoord | Real.exp (-2) ≤ ‖z‖ ∧ ‖z‖ ≤ Real.exp (-1 / 8)} := by
    intro z hz
    have hz_core : z ∈ disk (Real.exp (-1 / 8)) := hz.1
    refine ⟨?_, (show ‖z‖ < Real.exp (-1 / 8) by simpa [disk, Metric.mem_ball] using hz_core).le⟩
    by_contra hlt
    push_neg at hlt
    have hmem_exc : z ∈ (A.endGeom e).excised := by
      change z ∈ Metric.closedBall (0 : PlaneCoord) (Real.exp (-2))
      simpa [Metric.mem_closedBall, dist_zero_right] using hlt.le
    exact hz.2 (mem_iUnion.mpr ⟨e, ⟨z, hmem_exc, rfl⟩⟩)
  have hK_strip : ∀ z : PlaneCoord, Real.exp (-2) ≤ ‖z‖ → ‖z‖ ≤ Real.exp (-1 / 8) →
      plane (-Real.log ‖planeToC z‖) (-Complex.arg (planeToC z) / (2 * Real.pi)) ∈
        (CylinderRegion.positive 0).strip := by
    intro z hlo hhi
    show (0 : ℝ) < (plane (-Real.log ‖planeToC z‖) (-Complex.arg (planeToC z) / (2 * Real.pi))) 1
    rw [plane_apply_one, norm_planeToC]
    have hlog : Real.log ‖z‖ ≤ -1 / 8 := by
      calc Real.log ‖z‖ ≤ Real.log (Real.exp (-1 / 8)) :=
            Real.log_le_log (lt_of_lt_of_le (Real.exp_pos _) hlo) hhi
        _ = -1 / 8 := Real.log_exp _
    linarith
  obtain ⟨C, hC_pos, hC⟩ := annulus_norm_bound
    (fun l : G.UnitFrame (I := I) => ((1 : Fin 2), l))
    (CylinderRegion.positive 0) (puncturedCore_isOpen hg hp (.inr (.inl e)))
    (Real.exp_pos (-2)) hU_sub hK_strip (nodeTgtFrame g e.1.1) (nodeTgtFrame_contDiff g e.1.1)
    (g.D.k - 1) hg.1.2.2.2.2.2.2.2.2.2.1
  refine ⟨C, hC_pos, fun η => ?_⟩
  obtain ⟨_, a, b, ha, hb, hr⟩ := hsp.2.2.2.1 η
  have hbj_le : b e.1.1 ≤ ‖η‖ ^ 2 := by
    have hsum_a : 0 ≤ ∑ i', a i' := Finset.sum_nonneg fun i' _ => compactSq_nonneg (ha i')
    have h1 : b e.1.1 ≤ ∑ j, b j :=
      Finset.single_le_sum (fun j _ => cylSq_nonneg (hb j)) (Finset.mem_univ e.1.1)
    linarith
  have hcyl := hb e.1.1
  unfold CylSq at hcyl
  rw [if_pos e.2] at hcyl
  obtain ⟨xT, xF, hT, hF, hbeq⟩ := hcyl
  have hx_piece : ∃ x : ℝ, 0 ≤ x ∧ x ≤ ‖η‖ ^ 2 ∧
      ContinuousOn (g.neckForm p (w.form p η) e.1.1 e.1.2) {y | valid (p.1 e.1.1) (y 1)} ∧
      IsPeriodicIn (CylinderRegion.positive 0) (g.neckForm p (w.form p η) e.1.1 e.1.2) ∧
      HasPieceNormSq (CylinderRegion.positive 0) 0 (g.D.k - 1) g.D.δ 0
        (g.neckForm p (w.form p η) e.1.1 e.1.2) x := by
    cases hside : e.1.2
    · exact ⟨xF, hasPieceNormSq_nonneg hF.2.2.2,
        by linarith [hasPieceNormSq_nonneg hT.2.2.2], hF.1, hF.2.1, hF.2.2.2⟩
    · exact ⟨xT, hasPieceNormSq_nonneg hT.2.2.2,
        by linarith [hasPieceNormSq_nonneg hF.2.2.2], hT.1, hT.2.1, hT.2.2.2⟩
  obtain ⟨x, hx_nn, hx_le, hcont, hper, hpiece⟩ := hx_piece
  have hcont' : ContinuousOn (g.neckForm p (w.form p η) e.1.1 e.1.2) (CylinderRegion.positive 0).strip :=
    hcont.mono fun y hy => ⟨le_of_lt hy, Or.inl e.2⟩
  refine (hC (g.neckForm p (w.form p η) e.1.1 e.1.2) ((A.tgtMap w η).1 (.inr (.inl e))) x
    hx_nn hcont' hper hpiece (fun y hy _ => nodeDisc_tgtMap_eq w hg hp hsp e η hy)).trans ?_
  exact mul_le_mul_of_nonneg_left (Real.sqrt_le_iff.mpr ⟨norm_nonneg η, hx_le⟩) hC_pos.le

private lemma neckAnnulus_norm_bound {I : Context} {g : G I} (w : W g) (hg : g.Good) {p : g.D.P}
    (hp : p ∈ g.D.Ω) (hsp : w.SpacesAt p) (j : {j : Fin g.D.N // p.1 j ≠ 0}) :
    ∃ C : ℝ, 0 < C ∧ ∀ η : (w.f p).H,
      chartSobolevNormVec
        ((Atlas.Basic.modelWeightedAtlasData hg hp).dummyData.puncturedCore (.inr (.inr j)))
        (g.D.k - 1) 2 (((Atlas.Basic.modelWeightedAtlasData hg hp).tgtMap w η).1 (.inr (.inr j))) ≤
        C * ‖η‖ := by
  let A := Atlas.Basic.modelWeightedAtlasData hg hp
  let U := A.dummyData.puncturedCore (.inr (.inr j))
  let r : CylinderRegion := CylinderRegion.finite 0 (6 * length (p.1 j.1))
  have ha_pos : 0 < ‖p.1 j.1‖ := norm_pos_iff.mpr j.2
  have hU_sub : U ⊆ {z : PlaneCoord | ‖p.1 j.1‖ * Real.exp (1 / 8) ≤ ‖z‖ ∧ ‖z‖ ≤ Real.exp (-1 / 8)} := by
    intro z hz
    exact ⟨hz.1.1.le, hz.1.2.le⟩
  have hK_strip : ∀ z : PlaneCoord,
      ‖p.1 j.1‖ * Real.exp (1 / 8) ≤ ‖z‖ → ‖z‖ ≤ Real.exp (-1 / 8) →
      plane (-Real.log ‖planeToC z‖) (-Complex.arg (planeToC z) / (2 * Real.pi)) ∈ r.strip := by
    intro z hlo hhi
    show (0 : ℝ) < (plane (-Real.log ‖planeToC z‖) (-Complex.arg (planeToC z) / (2 * Real.pi))) 1 ∧
      (plane (-Real.log ‖planeToC z‖) (-Complex.arg (planeToC z) / (2 * Real.pi))) 1 < 6 * length (p.1 j.1)
    rw [plane_apply_one, norm_planeToC]
    have hlog_hi : Real.log ‖z‖ ≤ -1 / 8 := by
      calc Real.log ‖z‖ ≤ Real.log (Real.exp (-1 / 8)) :=
            Real.log_le_log (lt_of_lt_of_le (mul_pos ha_pos (Real.exp_pos _)) hlo) hhi
        _ = -1 / 8 := Real.log_exp _
    have hlog_lo : Real.log ‖p.1 j.1‖ + 1 / 8 ≤ Real.log ‖z‖ := by
      calc Real.log ‖p.1 j.1‖ + 1 / 8
          = Real.log ‖p.1 j.1‖ + Real.log (Real.exp (1 / 8)) := by rw [Real.log_exp]
        _ = Real.log (‖p.1 j.1‖ * Real.exp (1 / 8)) := (Real.log_mul ha_pos.ne' (Real.exp_pos _).ne').symm
        _ ≤ Real.log ‖z‖ := Real.log_le_log (mul_pos ha_pos (Real.exp_pos _)) hlo
    rw [length]
    constructor <;> linarith
  obtain ⟨C, hC_pos, hC⟩ := annulus_norm_bound
    (fun l : G.UnitFrame (I := I) => ((1 : Fin 2), l))
    r (puncturedCore_isOpen hg hp (.inr (.inr j)))
    (mul_pos ha_pos (Real.exp_pos _)) hU_sub hK_strip (nodeTgtFrame g j.1) (nodeTgtFrame_contDiff g j.1)
    (g.D.k - 1) hg.1.2.2.2.2.2.2.2.2.2.1
  refine ⟨C, hC_pos, fun η => ?_⟩
  obtain ⟨_, a, b, ha, hb, hr⟩ := hsp.2.2.2.1 η
  have hbj_le : b j.1 ≤ ‖η‖ ^ 2 := by
    have hsum_a : 0 ≤ ∑ i', a i' := Finset.sum_nonneg fun i' _ => compactSq_nonneg (ha i')
    have h1 : b j.1 ≤ ∑ j', b j' :=
      Finset.single_le_sum (fun j' _ => cylSq_nonneg (hb j')) (Finset.mem_univ j.1)
    linarith
  have hcyl := hb j.1
  unfold CylSq at hcyl
  rw [if_neg j.2] at hcyl
  obtain ⟨c0, hcont, hper, hc0, hpiece⟩ := hcyl
  simp only [Bool.false_eq_true, ↓reduceIte] at hc0
  subst hc0
  have hcont' : ContinuousOn (g.neckForm p (w.form p η) j.1 true) r.strip :=
    hcont.mono fun y ⟨hy0, hy1⟩ => ⟨le_of_lt hy0, Or.inr (le_of_lt hy1)⟩
  have hbj_nn : 0 ≤ b j.1 := hasPieceNormSq_nonneg hpiece
  refine (hC (g.neckForm p (w.form p η) j.1 true) ((A.tgtMap w η).1 (.inr (.inr j))) (b j.1)
    hbj_nn hcont' hper hpiece (fun y ⟨hy0, hy1⟩ _ => neckAnnulus_tgtMap_eq w hg hp hsp j η hy0 hy1)).trans ?_
  exact mul_le_mul_of_nonneg_left (Real.sqrt_le_iff.mpr ⟨norm_nonneg η, hbj_le⟩) hC_pos.le

/-- Target theorem `XT3_GW_WMODEL_TGT_NORM_UPPER`:
for every good family `g` and `w`, near `0 : g.D.P` there exists `C₄ > 0` such that
`tgtNorm A.dummyData g.D.k g.D.δ (1 / 2) (A.tgtMap w η) ≤ C₄ * ‖η‖` for all `η : (w.f p).H`. -/
theorem proved :
    ∀ (I : Context) [Nontrivial I.V] (g : G I) (w : W g) (hg : g.Good), w.Good →
      ∀ᶠ p in nhds (0 : g.D.P), ∀ (hp : p ∈ g.D.Ω),
        let A := Atlas.Basic.modelWeightedAtlasData hg hp
        ∃ C₄ : ℝ, 0 < C₄ ∧ ∀ η : (w.f p).H,
          tgtNorm A.dummyData g.D.k g.D.δ (1 / 2) (A.tgtMap w η) ≤ C₄ * ‖η‖ := by
  intro I _ g w hg hw
  filter_upwards [hw.2.2.2.2.2] with p hwp hp
  have hsp : w.SpacesAt p := hwp.1
  let A := Atlas.Basic.modelWeightedAtlasData hg hp
  have hchart : ∀ a : ModelChart g p, ∃ C : ℝ, 0 < C ∧ ∀ η : (w.f p).H,
      chartSobolevNormVec (A.dummyData.puncturedCore a) (g.D.k - 1) 2 ((A.tgtMap w η).1 a) ≤
        C * ‖η‖ := by
    rintro (i | e | j)
    · exact coreDisk_norm_bound w hg hp hsp i
    · exact nodeDisc_norm_bound w hg hp hsp e
    · exact neckAnnulus_norm_bound w hg hp hsp j
  have hend : ∀ e : NodeEnd g p, ∃ C : ℝ, 0 < C ∧ ∀ η : (w.f p).H,
      endSobolevNormVec (CylinderRegion.positive 1) (g.D.k - 1)
        (tgtWeighted A.dummyData g.D.δ (1 / 2) (A.tgtMap w η) e) ≤ C * ‖η‖ :=
    fun e => endTail_norm_bound w hg hp hsp e
  choose Cc hCc_pos hCc using hchart
  choose Ce hCe_pos hCe using hend
  let C₄ : ℝ := (∑ a : A.A, Cc a) + (∑ e : NodeEnd g p, Ce e) + 1
  have hC₄_pos : 0 < C₄ :=
    add_pos_of_nonneg_of_pos
      (add_nonneg (Finset.sum_nonneg fun a _ => (hCc_pos a).le)
        (Finset.sum_nonneg fun e _ => (hCe_pos e).le))
      one_pos
  refine ⟨C₄, hC₄_pos, fun η => ?_⟩
  unfold tgtNorm
  calc (∑ a : A.A, chartSobolevNormVec (A.dummyData.puncturedCore a) (g.D.k - 1) 2
          ((A.tgtMap w η).1 a)) +
        ∑ e : NodeEnd g p, endSobolevNormVec (CylinderRegion.positive 1) (g.D.k - 1)
          (tgtWeighted A.dummyData g.D.δ (1 / 2) (A.tgtMap w η) e)
      ≤ (∑ a : A.A, Cc a * ‖η‖) + ∑ e : NodeEnd g p, Ce e * ‖η‖ :=
        add_le_add (Finset.sum_le_sum fun a _ => hCc a η) (Finset.sum_le_sum fun e _ => hCe e η)
    _ = ((∑ a : A.A, Cc a) + ∑ e : NodeEnd g p, Ce e) * ‖η‖ := by
        rw [← Finset.sum_mul, ← Finset.sum_mul, add_mul]
    _ ≤ C₄ * ‖η‖ := mul_le_mul_of_nonneg_right (by dsimp [C₄]; linarith) (norm_nonneg η)

end ImplicitAtlas.Impl.Full.GW.AtlasRegularity.GeometricFamily.Fredholm.NearbyIndex.Weighted.Model.Spaces.TgtNorm.Upper.Basic
