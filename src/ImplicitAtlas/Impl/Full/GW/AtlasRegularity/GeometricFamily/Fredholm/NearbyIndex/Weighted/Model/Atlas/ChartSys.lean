import Mathlib
import ImplicitAtlas.Impl.Full.GW.AtlasRegularity.GeometricFamily.Fredholm.NearbyIndex.Weighted.Model.Atlas.NodeChart

/-!
# ChartSystem on `g.D.Riem p`

Assembles the core disk charts, node disk charts, and neck annulus charts into a smooth,
separated `ChartSystem (g.D.Riem p) (ModelChart g p)` with open overlaps and relatively
compact cores covering `g.D.Riem p`.
-/

noncomputable section
open scoped Manifold ContDiff Topology
open ImplicitAtlas.Full ImplicitAtlas.Full.GW ImplicitAtlas.Full.GW.AtlasFamily
open ImplicitAtlas.Full.GW.AtlasFamily.FredholmParts.Index.Weighted.Model
open ImplicitAtlas.Full.AN ImplicitAtlas.Full.EL
open Set Metric Topology Filter

namespace ImplicitAtlas.Impl.Full.GW.AtlasRegularity.GeometricFamily.Fredholm.NearbyIndex.Weighted.Model.Atlas

set_option maxHeartbeats 4000000
set_option maxRecDepth 4000

/-- Chart index type for the nearby weighted model atlas on `g.D.Riem p`. -/
abbrev ModelChart {I : Context} (g : G I) (p : g.D.P) : Type :=
  Fin g.c.m ⊕ NodeEnd g p ⊕ {j : Fin g.D.N // p.1 j ≠ 0}

noncomputable instance instFintypeModelChart {I : Context} (g : G I) (p : g.D.P) :
    Fintype (ModelChart g p) := by
  letI := Classical.decPred (fun j : Fin g.D.N => p.1 j ≠ 0)
  infer_instance

/-- The three chart families indexed by `ModelChart g p`. -/
def modelChart {I : Context} {g : G I} (hg : g.Good) {p : g.D.P} (hp : p ∈ g.D.Ω) :
    ModelChart g p → PartialEquiv (g.D.Riem p) PlaneCoord
  | .inl i => coreDiskChart hg hp i
  | .inr (.inl e) => nodeDiscChart hg hp e
  | .inr (.inr j) => neckAnnulusChart hg hp j

/-- Relatively compact core subsets inside each chart target. -/
def modelCore {I : Context} (g : G I) (p : g.D.P) : ModelChart g p → Set PlaneCoord
  | .inl _ => disk 1
  | .inr (.inl _) => disk (Real.exp (-1 / 8))
  | .inr (.inr j) =>
      {z : PlaneCoord | ‖p.1 j.1‖ * Real.exp (1 / 8) < ‖z‖ ∧ ‖z‖ < Real.exp (-1 / 8)}

lemma modelChart_isOpen_source {I : Context} {g : G I} (hg : g.Good) {p : g.D.P} (hp : p ∈ g.D.Ω)
    (a : ModelChart g p) :
    IsOpen (modelChart hg hp a).source := by
  rcases a with i | e | j
  · exact coreDiskChart_isOpen_source hg hp i
  · exact nodeDiscChart_isOpen_source hg hp e
  · exact neckAnnulusChart_isOpen_source hg hp j

lemma modelChart_isOpen_target {I : Context} {g : G I} (hg : g.Good) {p : g.D.P} (hp : p ∈ g.D.Ω)
    (a : ModelChart g p) :
    IsOpen (modelChart hg hp a).target := by
  rcases a with i | e | j
  · exact Metric.isOpen_ball
  · exact Metric.isOpen_ball
  · exact isOpen_neckTarget g p j

lemma modelChart_contMDiffOn_toFun {I : Context} {g : G I} (hg : g.Good) {p : g.D.P}
    (hp : p ∈ g.D.Ω) (a : ModelChart g p) :
    ContMDiffOn 𝓘(ℝ, ℂ) 𝓘(ℝ, PlaneCoord) ∞
      (modelChart hg hp a) (modelChart hg hp a).source := by
  rcases a with i | e | j
  · exact coreDiskChart_contMDiffOn_toFun hg hp i
  · exact nodeDiscChart_contMDiffOn_toFun hg hp e
  · exact neckAnnulusChart_contMDiffOn_toFun hg hp j

lemma modelChart_contMDiffOn_symm {I : Context} {g : G I} (hg : g.Good) {p : g.D.P}
    (hp : p ∈ g.D.Ω) (a : ModelChart g p) :
    ContMDiffOn 𝓘(ℝ, PlaneCoord) 𝓘(ℝ, ℂ) ∞
      (modelChart hg hp a).symm (modelChart hg hp a).target := by
  rcases a with i | e | j
  · exact coreDiskChart_contMDiffOn_symm hg hp i
  · exact nodeDiscMap_contMDiffOn hg hp e
  · exact neckAnnulusMap_contMDiffOn hg hp j

lemma modelCore_isOpen {I : Context} (g : G I) (p : g.D.P) (a : ModelChart g p) :
    IsOpen (modelCore g p a) := by
  rcases a with i | e | j
  · exact Metric.isOpen_ball
  · exact Metric.isOpen_ball
  · exact (isOpen_lt continuous_const continuous_norm).inter
      (isOpen_lt continuous_norm continuous_const)

lemma isChartRelCompact_disk {r R : ℝ} (_hr : 0 < r) (hrR : r < R) :
    IsChartRelCompact (disk r) (disk R) := by
  have hcl_sub : closure (disk r) ⊆ Metric.closedBall (0 : PlaneCoord) r :=
    closure_minimal Metric.ball_subset_closedBall (isCompact_closedBall (0 : PlaneCoord) r).isClosed
  refine ⟨(isCompact_closedBall (0 : PlaneCoord) r).of_isClosed_subset isClosed_closure hcl_sub, ?_⟩
  intro z hz
  have hz' := hcl_sub hz
  simp only [Metric.mem_closedBall, dist_zero_right] at hz'
  simp only [disk, Metric.mem_ball, dist_zero_right]
  exact lt_of_le_of_lt hz' hrR

lemma modelCore_relCompact {I : Context} {g : G I} (hg : g.Good) {p : g.D.P} (hp : p ∈ g.D.Ω)
    (a : ModelChart g p) :
    IsChartRelCompact (modelCore g p a) (modelChart hg hp a).target := by
  rcases a with i | e | j
  · exact isChartRelCompact_disk (by norm_num) (by norm_num)
  · exact isChartRelCompact_disk (Real.exp_pos _) (Real.exp_lt_one_iff.mpr (by norm_num))
  · let K : Set PlaneCoord :=
      {z : PlaneCoord | ‖p.1 j.1‖ * Real.exp (1 / 8) ≤ ‖z‖ ∧ ‖z‖ ≤ Real.exp (-1 / 8)}
    have hK_closed : IsClosed K :=
      (isClosed_le continuous_const continuous_norm).inter
        (isClosed_le continuous_norm continuous_const)
    have hsub : modelCore g p (.inr (.inr j)) ⊆ K := fun z ⟨h1, h2⟩ => ⟨le_of_lt h1, le_of_lt h2⟩
    have hcl_sub : closure (modelCore g p (.inr (.inr j))) ⊆ K := closure_minimal hsub hK_closed
    have hK_sub_cb : K ⊆ Metric.closedBall (0 : PlaneCoord) (Real.exp (-1 / 8)) := by
      intro z hz
      simp only [Metric.mem_closedBall, dist_zero_right]
      exact hz.2
    have hK_cpt : IsCompact K :=
      (isCompact_closedBall (0 : PlaneCoord) (Real.exp (-1 / 8))).of_isClosed_subset hK_closed hK_sub_cb
    refine ⟨hK_cpt.of_isClosed_subset isClosed_closure hcl_sub, ?_⟩
    intro z hz
    have hzK := hcl_sub hz
    have ha_pos : 0 < ‖p.1 j.1‖ := norm_pos_iff.mpr j.2
    have hexp_gt : (1 : ℝ) < Real.exp (1 / 8) := Real.one_lt_exp_iff.mpr (by norm_num)
    have hexp_lt : Real.exp (-1 / 8) < 1 := Real.exp_lt_one_iff.mpr (by norm_num)
    exact ⟨lt_of_lt_of_le (by nlinarith) hzK.1, lt_of_le_of_lt hzK.2 hexp_lt⟩

lemma modelCore_cover {I : Context} {g : G I} (hg : g.Good) {p : g.D.P} (hp : p ∈ g.D.Ω)
    (x : g.D.Riem p) :
    ∃ a : ModelChart g p, ∃ _ : x ∈ (modelChart hg hp a).source,
      modelChart hg hp a x ∈ modelCore g p a := by
  have hcore := hg.2.1.2 p hp
  have hnode := hg.2.2.1.2 p hp
  let q := (g.D.norm p).ν x
  by_cases hmid : q ∉ g.c.middle p (Real.exp (-1 / 4))
  · obtain ⟨i, z, hz1, hpos⟩ := hcore.2.1 hmid
    have hz2 : z ∈ disk 2 := Metric.ball_subset_ball (by norm_num) hz1
    have hreg : (g.c.pos p i z).val ∈ g.D.reg := ((hcore.2.2.2.1 i).2 z hz2).1
    have hx_eq : g.c.patch p i z = x := (g.D.norm p).unique_lift _ _ hreg hpos
    refine ⟨.inl i, ⟨z, hz2, hx_eq⟩, ?_⟩
    rw [← hx_eq]
    change coreDiskChart hg hp i ((coreDiskChart hg hp i).symm z) ∈ disk 1
    rw [(coreDiskChart hg hp i).right_inv hz2]
    exact hz1
  · push_neg at hmid
    obtain ⟨j, w, hw_ann, hw_eq⟩ := hmid
    have hw_ann2 : w ∈ ann (p.1 j) 2 := by
      refine ⟨hw_ann.1, lt_trans hw_ann.2.1 ?_, lt_trans hw_ann.2.2 ?_⟩
      · exact lt_trans (Real.exp_lt_one_iff.mpr (by norm_num)) (by norm_num)
      · exact lt_trans (Real.exp_lt_one_iff.mpr (by norm_num)) (by norm_num)
    by_cases ha : p.1 j = 0
    · by_cases hw0 : w = 0
      · subst hw0
        have hq_sing : q.val ∉ g.D.reg := (hnode.1 q).mpr ⟨j, ha, hw_eq.symm⟩
        obtain ⟨z₁, z₂, hz₁₂, hlifts⟩ := (g.D.norm p).two_lifts q hq_sing
        let eT : NodeEnd g p := ⟨(j, true), ha⟩
        let eF : NodeEnd g p := ⟨(j, false), ha⟩
        have hT0 : (g.D.norm p).ν (nodeDiscMap hg hp eT 0) = q := by
          rw [nodeDiscMap_zero_nu, hw_eq]
        have hF0 : (g.D.norm p).ν (nodeDiscMap hg hp eF 0) = q := by
          rw [nodeDiscMap_zero_nu, hw_eq]
        have hTF_ne : nodeDiscMap hg hp eT 0 ≠ nodeDiscMap hg hp eF 0 :=
          nodeDiscMap_zero_ne hg hp j ha
        have hT_mem := (hlifts _).mp hT0
        have hF_mem := (hlifts _).mp hF0
        have hx_mem := (hlifts x).mp rfl
        have h0_disk : (0 : PlaneCoord) ∈ disk 1 := by simp [disk]
        have h0_core : (0 : PlaneCoord) ∈ disk (Real.exp (-1 / 8)) := by
          simp [disk, Real.exp_pos]
        have hx_cases : x = nodeDiscMap hg hp eT 0 ∨ x = nodeDiscMap hg hp eF 0 := by
          rcases hT_mem with hT1 | hT2 <;> rcases hF_mem with hF1 | hF2
          · exact absurd (hT1.trans hF1.symm) hTF_ne
          · rcases hx_mem with rfl | rfl
            · exact Or.inl hT1.symm
            · exact Or.inr hF2.symm
          · rcases hx_mem with rfl | rfl
            · exact Or.inr hF1.symm
            · exact Or.inl hT2.symm
          · exact absurd (hT2.trans hF2.symm) hTF_ne
        rcases hx_cases with hxT | hxF
        · refine ⟨.inr (.inl eT), ⟨0, h0_disk, hxT.symm⟩, ?_⟩
          rw [hxT]
          change nodeDiscChart hg hp eT ((nodeDiscChart hg hp eT).symm 0) ∈ disk (Real.exp (-1 / 8))
          rw [(nodeDiscChart hg hp eT).right_inv h0_disk]
          exact h0_core
        · refine ⟨.inr (.inl eF), ⟨0, h0_disk, hxF.symm⟩, ?_⟩
          rw [hxF]
          change nodeDiscChart hg hp eF ((nodeDiscChart hg hp eF).symm 0) ∈ disk (Real.exp (-1 / 8))
          rw [(nodeDiscChart hg hp eF).right_inv h0_disk]
          exact h0_core
      · have hq_reg : q.val ∈ g.D.reg := by
          by_contra hsing
          obtain ⟨l, hl0, hql⟩ := (hnode.1 q).mp hsing
          have hlj : l = j := by
            by_contra hne
            have h0_ann : (0 : ℂ × ℂ) ∈ ann (p.1 l) 2 := by
              simp [ann, hl0]
            exact Set.disjoint_left.mp (hnode.2.1 l j hne)
              ⟨0, h0_ann, hql.symm⟩ ⟨w, hw_ann2, hw_eq⟩
          subst hlj
          have hxy := (hnode.2.2 l).2.2.1
          have h0_ann : (0 : ℂ × ℂ) ∈ ann (p.1 l) 2 := by simp [ann, hl0]
          have : w = 0 := by
            rw [← hxy w hw_ann2, hw_eq, hql, hxy 0 h0_ann]
          exact hw0 this
        have hmul : w.1 * w.2 = 0 := by rw [← ha]; exact hw_ann.1
        rcases mul_eq_zero.mp hmul with hw1 | hw2
        · let eF : NodeEnd g p := ⟨(j, false), ha⟩
          let z : PlaneCoord := planeToC.symm w.2
          have hz_core : z ∈ disk (Real.exp (-1 / 8)) := by
            simp only [disk, Metric.mem_ball, dist_zero_right, z, norm_planeToC_symm]
            exact lt_trans (by simpa [← Complex.norm_eq_abs] using hw_ann.2.2)
              (Real.exp_lt_exp.mpr (by norm_num))
          have hz_disk : z ∈ disk 1 :=
            Metric.ball_subset_ball (le_of_lt (Real.exp_lt_one_iff.mpr (by norm_num))) hz_core
          have hν : (g.D.norm p).ν (nodeDiscMap hg hp eF z) = q := by
            rw [nodeDiscMap_nu hg hp eF hz_disk]
            simp only [eF, Bool.false_eq_true, ↓reduceIte, z, planeToC.apply_symm_apply]
            have hw_pair : (0, w.2) = w := Prod.ext hw1.symm rfl
            rw [hw_pair, hw_eq]
          have hx_eq : nodeDiscMap hg hp eF z = x :=
            (g.D.norm p).unique_lift _ _ (hν ▸ hq_reg) hν
          refine ⟨.inr (.inl eF), ⟨z, hz_disk, hx_eq⟩, ?_⟩
          rw [← hx_eq]
          change nodeDiscChart hg hp eF ((nodeDiscChart hg hp eF).symm z) ∈ disk (Real.exp (-1 / 8))
          rw [(nodeDiscChart hg hp eF).right_inv hz_disk]
          exact hz_core
        · let eT : NodeEnd g p := ⟨(j, true), ha⟩
          let z : PlaneCoord := planeToC.symm w.1
          have hz_core : z ∈ disk (Real.exp (-1 / 8)) := by
            simp only [disk, Metric.mem_ball, dist_zero_right, z, norm_planeToC_symm]
            exact lt_trans (by simpa [← Complex.norm_eq_abs] using hw_ann.2.1)
              (Real.exp_lt_exp.mpr (by norm_num))
          have hz_disk : z ∈ disk 1 :=
            Metric.ball_subset_ball (le_of_lt (Real.exp_lt_one_iff.mpr (by norm_num))) hz_core
          have hν : (g.D.norm p).ν (nodeDiscMap hg hp eT z) = q := by
            rw [nodeDiscMap_nu hg hp eT hz_disk]
            simp only [eT, ↓reduceIte, z, planeToC.apply_symm_apply]
            have hw_pair : (w.1, 0) = w := Prod.ext rfl hw2.symm
            rw [hw_pair, hw_eq]
          have hx_eq : nodeDiscMap hg hp eT z = x :=
            (g.D.norm p).unique_lift _ _ (hν ▸ hq_reg) hν
          refine ⟨.inr (.inl eT), ⟨z, hz_disk, hx_eq⟩, ?_⟩
          rw [← hx_eq]
          change nodeDiscChart hg hp eT ((nodeDiscChart hg hp eT).symm z) ∈ disk (Real.exp (-1 / 8))
          rw [(nodeDiscChart hg hp eT).right_inv hz_disk]
          exact hz_core
    · let j' : {j : Fin g.D.N // p.1 j ≠ 0} := ⟨j, ha⟩
      have hw1_ne : w.1 ≠ 0 := fun h => ha (by rw [← hw_ann.1, h, zero_mul])
      have hw2_eq : w.2 = p.1 j / w.1 := eq_div_of_mul_eq hw1_ne (by rw [mul_comm]; exact hw_ann.1)
      have hw1_lt : ‖w.1‖ < Real.exp (-1 / 4) := by simpa [← Complex.norm_eq_abs] using hw_ann.2.1
      have hw2_lt : ‖w.2‖ < Real.exp (-1 / 4) := by simpa [← Complex.norm_eq_abs] using hw_ann.2.2
      have ha_pos : 0 < ‖p.1 j‖ := norm_pos_iff.mpr ha
      have hw1_gt : ‖p.1 j‖ * Real.exp (1 / 4) < ‖w.1‖ := by
        have h1 : ‖p.1 j‖ = ‖w.1‖ * ‖w.2‖ := by rw [← hw_ann.1, norm_mul]
        have h2 : ‖p.1 j‖ < ‖w.1‖ * Real.exp (-1 / 4) := by
          rw [h1]; exact mul_lt_mul_of_pos_left hw2_lt (norm_pos_iff.mpr hw1_ne)
        have h3 : Real.exp (-1 / 4) * Real.exp (1 / 4) = 1 := by
          rw [← Real.exp_add]; norm_num
        have h4 : ‖p.1 j‖ * Real.exp (1 / 4) < (‖w.1‖ * Real.exp (-1 / 4)) * Real.exp (1 / 4) :=
          mul_lt_mul_of_pos_right h2 (Real.exp_pos _)
        rwa [mul_assoc, h3, mul_one] at h4
      let z : PlaneCoord := planeToC.symm w.1
      have hz_core : z ∈ modelCore g p (.inr (.inr j')) := by
        simp only [modelCore, mem_setOf_eq, z, norm_planeToC_symm]
        refine ⟨lt_trans ?_ hw1_gt, lt_trans hw1_lt (Real.exp_lt_exp.mpr (by norm_num))⟩
        exact mul_lt_mul_of_pos_left (Real.exp_lt_exp.mpr (by norm_num)) ha_pos
      have hz_tgt : z ∈ neckTarget g p j' := by
        refine ⟨lt_trans ?_ hz_core.1, lt_trans hz_core.2 (Real.exp_lt_one_iff.mpr (by norm_num))⟩
        have : (1 : ℝ) < Real.exp (1 / 8) := Real.one_lt_exp_iff.mpr (by norm_num)
        nlinarith
      have hν : (g.D.norm p).ν (neckAnnulusMap g p j' z) = q := by
        rw [neckAnnulusMap_nu hg hp j' hz_tgt]
        simp only [j', z, planeToC.apply_symm_apply]
        have hw_pair : (w.1, p.1 j / w.1) = w := Prod.ext rfl hw2_eq.symm
        rw [hw_pair, hw_eq]
      have hq_reg : q.val ∈ g.D.reg := by
        by_contra hsing
        obtain ⟨l, hl0, hql⟩ := (hnode.1 q).mp hsing
        have hlj : l = j := by
          by_contra hne
          have h0_ann : (0 : ℂ × ℂ) ∈ ann (p.1 l) 2 := by simp [ann, hl0]
          exact Set.disjoint_left.mp (hnode.2.1 l j hne)
            ⟨0, h0_ann, hql.symm⟩ ⟨w, hw_ann2, hw_eq⟩
        subst hlj
        exact ha hl0
      have hx_eq : neckAnnulusMap g p j' z = x :=
        (g.D.norm p).unique_lift _ _ (hν ▸ hq_reg) hν
      refine ⟨.inr (.inr j'), ⟨z, hz_tgt, hx_eq⟩, ?_⟩
      rw [← hx_eq]
      change neckAnnulusChart hg hp j' ((neckAnnulusChart hg hp j').symm z) ∈
        modelCore g p (.inr (.inr j'))
      rw [(neckAnnulusChart hg hp j').right_inv hz_tgt]
      exact hz_core

/-- Smoothness of chart changes `modelChart b ∘ (modelChart a).symm` on overlaps. -/
lemma modelChart_contDiffOn_change {I : Context} {g : G I} (hg : g.Good) {p : g.D.P}
    (hp : p ∈ g.D.Ω) (m : ℕ) (a b : ModelChart g p) :
    ContDiffOn ℝ m (fun y => modelChart hg hp b ((modelChart hg hp a).symm y))
      (((modelChart hg hp a).symm.trans (modelChart hg hp b)).source) := by
  have hcomp : ContMDiffOn 𝓘(ℝ, PlaneCoord) 𝓘(ℝ, PlaneCoord) ∞
      (fun y => modelChart hg hp b ((modelChart hg hp a).symm y))
      (((modelChart hg hp a).symm.trans (modelChart hg hp b)).source) := by
    refine (modelChart_contMDiffOn_toFun hg hp b).comp
      ((modelChart_contMDiffOn_symm hg hp a).mono (fun y hy => hy.1)) ?_
    intro y hy
    exact hy.2
  exact (contMDiffOn_iff_contDiffOn.mp hcomp).of_le (WithTop.coe_le_coe.mpr le_top)

/-- The smooth, separated `ChartSystem` on `g.D.Riem p` for any `p ∈ g.D.Ω`. -/
def modelChartSystem {I : Context} {g : G I} (hg : g.Good) {p : g.D.P} (hp : p ∈ g.D.Ω) :
    ChartSystem (g.D.Riem p) (ModelChart g p) where
  chart := modelChart hg hp
  isOpen_target := modelChart_isOpen_target hg hp
  cover x := let ⟨a, ha, _⟩ := modelCore_cover hg hp x; ⟨a, ha⟩
  core := modelCore g p
  isOpen_core := modelCore_isOpen g p
  relCompact_core := modelCore_relCompact hg hp
  core_cover := modelCore_cover hg hp
  regularity := g.D.k
  contDiffOn_change := modelChart_contDiffOn_change hg hp g.D.k

lemma modelChartSystem_hasOpenOverlaps {I : Context} {g : G I} (hg : g.Good) {p : g.D.P}
    (hp : p ∈ g.D.Ω) :
    (modelChartSystem hg hp).HasOpenOverlaps := by
  intro a b
  have hcont : ContinuousOn (modelChart hg hp a).symm (modelChart hg hp a).target :=
    (modelChart_contMDiffOn_symm hg hp a).continuousOn
  exact hcont.isOpen_inter_preimage (modelChart_isOpen_target hg hp a)
    (modelChart_isOpen_source hg hp b)

lemma modelChartSystem_isSmoothAtlas {I : Context} {g : G I} (hg : g.Good) {p : g.D.P}
    (hp : p ∈ g.D.Ω) :
    (modelChartSystem hg hp).IsSmoothAtlas := by
  intro m a b
  exact modelChart_contDiffOn_change hg hp m a b

lemma modelChartSystem_isSeparatedAtlas {I : Context} {g : G I} (hg : g.Good) {p : g.D.P}
    (hp : p ∈ g.D.Ω) :
    (modelChartSystem hg hp).IsSeparatedAtlas := by
  intro a b
  have hcont_a : Continuous (fun q : (modelChart hg hp a).target => (modelChart hg hp a).symm q.1) :=
    (modelChart_contMDiffOn_symm hg hp a).continuousOn.restrict
  have hcont_b : Continuous (fun q : (modelChart hg hp b).target => (modelChart hg hp b).symm q.1) :=
    (modelChart_contMDiffOn_symm hg hp b).continuousOn.restrict
  exact isClosed_eq (hcont_a.comp continuous_fst) (hcont_b.comp continuous_snd)

end ImplicitAtlas.Impl.Full.GW.AtlasRegularity.GeometricFamily.Fredholm.NearbyIndex.Weighted.Model.Atlas
