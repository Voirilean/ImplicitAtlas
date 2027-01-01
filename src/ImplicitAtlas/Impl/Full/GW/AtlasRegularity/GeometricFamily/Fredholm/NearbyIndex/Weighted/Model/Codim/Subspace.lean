import Mathlib
import ImplicitAtlas.Impl.Full.GW.AtlasRegularity.GeometricFamily.Fredholm.NearbyIndex.Weighted.Model.Codim.Eval
import ImplicitAtlas.Impl.Full.GW.AtlasRegularity.GeometricFamily.Fredholm.NearbyIndex.Weighted.Frozen.Basic
import ImplicitAtlas.Impl.Full.GW.AtlasRegularity.GeometricFamily.Fibres.Pieces.Ordered
import ImplicitAtlas.Impl.Full.GW.AtlasRegularity.GeometricFamily.Fibres.Spaces.Source.Assemble.Basic
import ImplicitAtlas.Impl.Full.EL.CylindricalFredholm.Bounded.Chart

/-!
# Source Section Submodule, Core Point Evaluation, and `CompactSq` Transfer

Defines `srcSectionsSubmodule`, locates the marked points `w.pts p 0 i` in core disks,
builds bounded linear core point evaluation `corePointEval_exists`, and transfers
`CompactSq` to `IsChartSobolevVec` on punctured core disks.
-/

noncomputable section

open scoped Manifold ContDiff Topology ENNReal BigOperators
open MeasureTheory Set Metric Topology Filter
open ImplicitAtlas.Full ImplicitAtlas.Full.GW ImplicitAtlas.Full.GW.AtlasFamily
open ImplicitAtlas.Full.GW.AtlasFamily.FredholmParts.Index.Weighted
open ImplicitAtlas.Full.GW.AtlasFamily.FredholmParts.Index.Weighted.Model
open ImplicitAtlas.Full.AN ImplicitAtlas.Full.EL
open ImplicitAtlas.Impl.Full.XP.TerminalAnalysis.RecoveredFredholm.SectionPoint
  (pointValue_add pointValue_smul)
open ImplicitAtlas.Impl.Full.EL.CylindricalFredholm.Bounded
  (sobolevVec_zero sobolevVec_add sobolevVec_smul
   endVec_zero endVec_add endVec_smul srcEndExpr_zero srcEndExpr_add srcEndExpr_smul)
open ImplicitAtlas.Impl.Full.GW.AtlasRegularity.GeometricFamily.Fredholm.NearbyIndex.Weighted.Model.Atlas
open ImplicitAtlas.Impl.Full.GW.AtlasRegularity.GeometricFamily.Fredholm.NearbyIndex.Weighted.Model.Atlas.Basic
open ImplicitAtlas.Impl.Full.GW.AtlasRegularity.GeometricFamily.Fredholm.NearbyIndex.Weighted.Frozen.Basic
  (core_subset_compl_middle)
open ImplicitAtlas.Impl.Full.GW.AtlasRegularity.GeometricFamily.Fibres.Pieces (canonicalJet)
open ImplicitAtlas.Impl.Full.GW.AtlasRegularity.GeometricFamily.Fibres.Spaces.Source.Assemble
  (restrictWord)

namespace ImplicitAtlas.Impl.Full.GW.AtlasRegularity.GeometricFamily.Fredholm.NearbyIndex.Weighted.Model.Codim

set_option maxHeartbeats 4000000
set_option maxRecDepth 4000

variable {I : Context} {g : G I} {p : g.D.P}

/-! ### 1. `srcSections` as a submodule -/

def srcSectionsSubmodule (hg : g.Good) (hp : p ∈ g.D.Ω) :
    Submodule ℝ (SrcTuple (modelWeightedAtlasData hg hp).dummyData) where
  carrier := srcSections (modelWeightedAtlasData hg hp).dummyData g.D.k g.D.δ (1 / 2)
  zero_mem' := by
    let A := modelWeightedAtlasData hg hp
    let D := A.dummyData
    refine ⟨⟨fun a b => Eventually.of_forall fun _ => by simp, fun a => ?_⟩,
      fun _ _ => rfl, fun _ => endVec_zero, fun e => Eventually.of_forall fun y => ?_⟩
    · exact sobolevVec_zero
    · rw [srcEndExpr_zero, Matrix.mulVec_zero]; rfl
  add_mem' {s t} hs ht := by
    let A := modelWeightedAtlasData hg hp
    let D := A.dummyData
    have hk1 : 1 ≤ g.D.k := by have := hg.1.2.2.2.2.2.2.2.2.1; omega
    refine ⟨⟨fun a b => ?_, fun a => ?_⟩, fun e he => ?_,
      fun e => endVec_add hk1 (hs.2.2.1 e) (ht.2.2.1 e), fun e => ?_⟩
    · filter_upwards [hs.1.1 a b, ht.1.1 a b] with y h1 h2
      change s.1 b _ + t.1 b _ =
        (D.src.trans a b ((D.S.chart a).symm y)).mulVec (s.1 a y + t.1 a y)
      rw [h1, h2, Matrix.mulVec_add]
    · exact sobolevVec_add (isOpen_puncturedCore_model hg hp a) (hs.1.2 a) (ht.1.2 a)
    · show s.2.1 e + t.2.1 e = 0
      rw [hs.2.1 e he, ht.2.1 e he, add_zero]
    · filter_upwards [hs.2.2.2 e, ht.2.2.2 e] with y h1 h2
      show s.1 _ _ + t.1 _ _ = _
      rw [h1, h2, srcEndExpr_add, Matrix.mulVec_add]
  smul_mem' c {s} hs := by
    let A := modelWeightedAtlasData hg hp
    let D := A.dummyData
    have hk1 : 1 ≤ g.D.k := by have := hg.1.2.2.2.2.2.2.2.2.1; omega
    refine ⟨⟨fun a b => ?_, fun a => ?_⟩, fun e he => ?_,
      fun e => endVec_smul hk1 c (hs.2.2.1 e), fun e => ?_⟩
    · filter_upwards [hs.1.1 a b] with y h1
      change c • s.1 b _ =
        (D.src.trans a b ((D.S.chart a).symm y)).mulVec (c • s.1 a y)
      rw [h1, Matrix.mulVec_smul]
    · exact sobolevVec_smul c (hs.1.2 a)
    · show c • s.2.1 e = 0
      rw [hs.2.1 e he, smul_zero]
    · filter_upwards [hs.2.2.2 e] with y h1
      show c • s.1 _ _ = _
      rw [h1, srcEndExpr_smul, Matrix.mulVec_smul]

/-! ### 2. Core disk locations for marked points -/

lemma pts_mem_core_disk {w : W g} (hg : g.Good) (hp : p ∈ g.D.Ω)
    (heq : w.EquationAt p) (h0 : (0 : (w.f p).X) ∈ w.dom p) (i : Fin I.r) :
    ∃ l : Fin g.c.m, ∃ z ∈ (modelWeightedAtlasData hg hp).dummyData.puncturedCore (.inl l),
      g.c.pos p l z = w.pts p 0 i := by
  obtain ⟨_, h0pts, _⟩ := heq.1 0 h0
  have hmem : (w.pts p 0 i).val ∈ g.branch i := (h0pts i).1
  have hcore : w.pts p 0 i ∈ g.c.core p :=
    ((hg.2.2.2.2.2.2 p hp).1 i _ (subset_closure hmem)).1
  have hdisk : w.pts p 0 i ∈ g.c.disks p 1 :=
    (hg.2.1.2 p hp).2.1 (core_subset_compl_middle p hcore)
  obtain ⟨l, z, hz, hzq⟩ := hdisk
  refine ⟨l, z, ⟨hz, ?_⟩, hzq⟩
  change g.c.patch p l z ∈ (modelWeightedAtlasData hg hp).dummyData.coreSurf
  apply mem_coreSurf_of_mem_core hg hp
  change g.c.pos p l z ∈ g.c.core p
  rwa [hzq]

/-! ### 3. Bounded linear core point evaluation on `srcSections` -/

lemma corePointEval_exists (hg : g.Good) (hp : p ∈ g.D.Ω)
    (l : Fin g.c.m) (z : PlaneCoord)
    (hz : z ∈ (modelWeightedAtlasData hg hp).dummyData.puncturedCore (.inl l)) :
    ∃ (ev : ↥(srcSectionsSubmodule hg hp) →ₗ[ℝ] I.V) (K : ℝ), 0 ≤ K ∧
      (∀ s : ↥(srcSectionsSubmodule hg hp),
        IsPointValue (modelWeightedAtlasData hg hp).S s.1.1 (.inl l) (g.c.patch p l z)
          (g.frame l z (ev s))) ∧
      (∀ s : ↥(srcSectionsSubmodule hg hp),
        ‖ev s‖ ≤ K * srcNorm (modelWeightedAtlasData hg hp).dummyData g.D.k s.1) := by
  haveI : FiniteDimensional ℝ I.V := I.J.ac.finite
  let A := modelWeightedAtlasData hg hp
  let D := A.dummyData
  have hz_disk : z ∈ disk 1 := hz.1
  have hz_src : g.c.patch p l z ∈ (A.S.chart (.inl l)).source := by
    have hz2 : z ∈ disk 2 := Metric.ball_subset_ball (by norm_num) hz_disk
    exact ⟨z, hz2, rfl⟩
  have hz_core : g.c.patch p l z ∈ D.coreSurf := by
    have hsymm : (A.S.chart (.inl l)).symm z = g.c.patch p l z := rfl
    simpa [hsymm] using hz.2
  obtain ⟨K₀, hK₀, hval⟩ := exists_core_value_model hg hp (.inl l) (g.c.patch p l z) hz_src hz_core
  choose v hv hvb using fun s : ↥(srcSectionsSubmodule hg hp) => hval s.1.1 s.2.1
  let B : I.R →L[ℝ] I.V := LinearMap.toContinuousLinearMap (g.frame l z).symm.toLinearMap
  have hadd : ∀ s t : ↥(srcSectionsSubmodule hg hp), v (s + t) = v s + v t := by
    intro s t
    have hsum : IsPointValue A.S (s.1.1 + t.1.1) (.inl l) (g.c.patch p l z) (v s + v t) :=
      pointValue_add A.S (hv s) (hv t)
    exact pointValue_unique (hv (s + t)) hsum
  have hsmul : ∀ (c : ℝ) (s : ↥(srcSectionsSubmodule hg hp)), v (c • s) = c • v s := by
    intro c s
    have hsc : IsPointValue A.S (c • s.1.1) (.inl l) (g.c.patch p l z) (c • v s) :=
      pointValue_smul A.S c (hv s)
    exact pointValue_unique (hv (c • s)) hsc
  let evR : ↥(srcSectionsSubmodule hg hp) →ₗ[ℝ] I.R :=
    { toFun := v, map_add' := hadd, map_smul' := hsmul }
  let ev : ↥(srcSectionsSubmodule hg hp) →ₗ[ℝ] I.V := (g.frame l z).symm.toLinearMap.comp evR
  refine ⟨ev, ‖B‖ * K₀, mul_nonneg (norm_nonneg _) hK₀, fun s => ?_, fun s => ?_⟩
  · change IsPointValue A.S s.1.1 (.inl l) (g.c.patch p l z)
      (g.frame l z ((g.frame l z).symm (v s)))
    rw [(g.frame l z).apply_symm_apply]
    exact hv s
  · have hle : D.puncturedSobolevNorm g.D.k 2 s.1.1 ≤ srcNorm D g.D.k s.1 := by
      unfold srcNorm
      refine le_add_of_nonneg_right (Finset.sum_nonneg fun e _ => add_nonneg
        (Finset.sum_nonneg fun _ _ => abs_nonneg _)
        (Finset.sum_nonneg fun _ _ => ENNReal.toReal_nonneg))
    calc ‖ev s‖ = ‖B (v s)‖ := rfl
      _ ≤ ‖B‖ * ‖v s‖ := B.le_opNorm _
      _ ≤ ‖B‖ * (K₀ * D.puncturedSobolevNorm g.D.k 2 s.1.1) :=
        mul_le_mul_of_nonneg_left (hvb s) (norm_nonneg _)
      _ ≤ ‖B‖ * (K₀ * srcNorm D g.D.k s.1) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hle hK₀) (norm_nonneg _)
      _ = ‖B‖ * K₀ * srcNorm D g.D.k s.1 := (mul_assoc _ _ _).symm

/-! ### 4. `CompactSq` gives `IsChartSobolevVec` on `D.puncturedCore (.inl l)` -/

lemma isChartSobolevVec_of_compactSq (hg : g.Good) (hp : p ∈ g.D.Ω)
    (l : Fin g.c.m) {f : PlaneCoord → I.R} {r : ℝ} (hf : CompactSq g.D.k f r) :
    IsChartSobolevVec ((modelWeightedAtlasData hg hp).dummyData.puncturedCore (.inl l))
      g.D.k 2 f := by
  let U := (modelWeightedAtlasData hg hp).dummyData.puncturedCore (.inl l)
  have hU_open : IsOpen U := isOpen_puncturedCore_model hg hp (.inl l)
  have hU_sub1 : U ⊆ disk 1 := fun _ hy => hy.1
  have hU_sub2 : U ⊆ disk 2 := hU_sub1.trans (Metric.ball_subset_ball (by norm_num))
  obtain ⟨hfc, J, hJ, hN⟩ := hf
  have hJU : HasCovJet U 0 g.D.k f J := fun w hw =>
    restrictWord hU_open Metric.isOpen_ball hU_sub2 (hJ w hw)
  have hdom : IntegrableOn
      (fun y => ∑ j ∈ Finset.range (g.D.k + 1), (pieceJets (0 : I.R) f J y j) ^ 2) U volume := by
    have h0 : IntegrableOn
        (fun y => (∑ j ∈ Finset.range (g.D.k + 1), (pieceJets (0 : I.R) f J y j) ^ 2) *
          Real.exp (2 * 0 * (0 : ℝ))) (disk 1) volume := hN.1
    have h1 := h0.mono_set hU_sub1
    simpa only [mul_zero, Real.exp_zero, mul_one] using h1
  intro i
  refine ⟨_, canonicalJet hJU i fun w hw => ?_⟩
  have hmem_j : ∀ y, (pieceJets (0 : I.R) f J y w.length) ^ 2 ≤
      ∑ j ∈ Finset.range (g.D.k + 1), (pieceJets (0 : I.R) f J y j) ^ 2 := fun y =>
    Finset.single_le_sum (f := fun j => (pieceJets (0 : I.R) f J y j) ^ 2)
      (fun _ _ => sq_nonneg _) (Finset.mem_range.mpr (Nat.lt_succ_of_le hw))
  cases hw_eq : w with
  | nil =>
    have hae : f =ᵐ[volume.restrict U] J [] := hJU [] (Nat.zero_le _)
    have hf_meas : AEStronglyMeasurable (fun y => f y i) (volume.restrict U) :=
      ((continuousOn_pi.mp (hfc.mono hU_sub2) i).aestronglyMeasurable hU_open.measurableSet)
    have hJ_meas : AEStronglyMeasurable (fun y => J [] y i) (volume.restrict U) :=
      hf_meas.congr (hae.mono fun y hy => congrFun hy i)
    rw [memℒp_two_iff_integrable_sq_norm hJ_meas]
    refine hdom.mono' (hJ_meas.norm.pow 2) ?_
    filter_upwards [hae] with y hy
    have h1 : ‖J [] y i‖ ^ 2 = (f y i) ^ 2 := by
      rw [← congrFun hy i, Real.norm_eq_abs, sq_abs]
    rw [Real.norm_of_nonneg (sq_nonneg _), h1]
    have hle0 : (f y i) ^ 2 ≤ (pieceJets (0 : I.R) f J y 0) ^ 2 := by
      simp only [pieceJets, Pi.zero_apply, sub_zero, frameNormSq,
        Real.sq_sqrt (Finset.sum_nonneg fun _ _ => sq_nonneg _)]
      exact Finset.single_le_sum (f := fun j => (f y j) ^ 2)
        (fun _ _ => sq_nonneg _) (Finset.mem_univ i)
    exact hle0.trans (by simpa [hw_eq] using hmem_j y)
  | cons d w' =>
    have hcov := hJU (d :: w') (hw_eq ▸ hw)
    obtain ⟨_, _, _, hl, hcov_ae⟩ := hcov
    have hJ_meas : AEStronglyMeasurable (fun y => J (d :: w') y i) (volume.restrict U) :=
      ((hl i).2.1.aestronglyMeasurable).congr (hcov_ae.mono fun y hy => by
        simp only [Pi.zero_apply, Matrix.zero_mulVec, add_zero] at hy
        exact (congrFun hy i).symm)
    rw [memℒp_two_iff_integrable_sq_norm hJ_meas]
    refine hdom.mono' (hJ_meas.norm.pow 2) (Eventually.of_forall fun y => ?_)
    rw [Real.norm_of_nonneg (sq_nonneg _), Real.norm_eq_abs, sq_abs]
    have hle1 : (J (d :: w') y i) ^ 2 ≤ (pieceJets (0 : I.R) f J y (w'.length + 1)) ^ 2 := by
      simp only [pieceJets, covTensorNormSq, frameNormSq,
        Real.sq_sqrt (Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _)]
      let a : Fin (w'.length + 1) → Fin 2 := fun t => (d :: w').get t
      have ha : List.ofFn a = d :: w' := List.ofFn_get (d :: w')
      calc (J (d :: w') y i) ^ 2
          ≤ ∑ j : G.UnitFrame (I := I), (J (d :: w') y j) ^ 2 :=
            Finset.single_le_sum (f := fun j => (J (d :: w') y j) ^ 2)
              (fun _ _ => sq_nonneg _) (Finset.mem_univ i)
        _ = ∑ j : G.UnitFrame (I := I), (J (List.ofFn a) y j) ^ 2 := by rw [ha]
        _ ≤ ∑ a' : Fin (w'.length + 1) → Fin 2, ∑ j : G.UnitFrame (I := I),
              (J (List.ofFn a') y j) ^ 2 :=
            Finset.single_le_sum
              (f := fun a' : Fin (w'.length + 1) → Fin 2 =>
                ∑ j : G.UnitFrame (I := I), (J (List.ofFn a') y j) ^ 2)
              (fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _)
              (Finset.mem_univ a)
    exact hle1.trans (by simpa [hw_eq] using hmem_j y)

end ImplicitAtlas.Impl.Full.GW.AtlasRegularity.GeometricFamily.Fredholm.NearbyIndex.Weighted.Model.Codim
