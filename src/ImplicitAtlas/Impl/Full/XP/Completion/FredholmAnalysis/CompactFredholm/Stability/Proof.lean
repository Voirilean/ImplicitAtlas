import Mathlib
import ImplicitAtlas.Specs.Full.EL.NormalizedElliptic
import ImplicitAtlas.Impl.Full.XP.TerminalAnalysis.RecoveredFredholm.DeterminantFamily.Chart.Basic
import ImplicitAtlas.Impl.Full.XP.TerminalAnalysis.RecoveredFredholm.DeterminantFamily.Correction.Basic
import ImplicitAtlas.Impl.Full.XP.TerminalAnalysis.RecoveredFredholm.Elliptic.Cylindrical.FredholmTools.Basic

/-!
# Stability of the Fredholm index

Compact perturbations preserve the index: the index is locally constant on the line
`t ↦ D + t K`, because near each Fredholm operator there is a finite stabilization.
Finite dimensional extensions of the domain and restrictions to closed subspaces of finite
codimension reduce to compact perturbations.
-/

open ImplicitAtlas.Full.EL ImplicitAtlas.Full.EL.FamilyDet
open ImplicitAtlas.Impl.Full.XP.TerminalAnalysis.RecoveredFredholm

noncomputable section

namespace ImplicitAtlas.Impl.Full.XP.Completion.FredholmAnalysis.CompactFredholm.Stability

theorem compact_stable {W Y : Type} [NormedAddCommGroup W] [NormedSpace ℝ W] [CompleteSpace W]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y] [CompleteSpace Y] (D K : W →L[ℝ] Y)
    (hD : fredholmCondition D) (hK : IsCompactOperator (fun x : W => K x)) :
    fredholmCondition (D + K) ∧ operatorIndex (D + K) = operatorIndex D := by
  have hfred : ∀ t : ℝ, fredholmCondition (D + t • K) := fun t =>
    Elliptic.Cylindrical.FredholmTools.fredholmCondition_add_compact D (t • K) hD (hK.smul t)
  have hloc : IsLocallyConstant (fun t : ℝ => operatorIndex (D + t • K)) := by
    rw [IsLocallyConstant.iff_eventually_eq]
    intro t₀
    obtain ⟨c⟩ := DeterminantFamily.Chart.nonempty_centre
      DeterminantFamily.Correction.correctionAnalysis ⟨D + t₀ • K, hfred t₀⟩
    have hopen : IsOpen c.domain :=
      DeterminantFamily.Chart.domain_open DeterminantFamily.Correction.correctionAnalysis c
    have hcont : Continuous (fun t : ℝ => D + t • K) :=
      continuous_const.add (continuous_id.smul continuous_const)
    filter_upwards [(hopen.preimage hcont).mem_nhds c.mem] with t ht
    exact c.index_eq (hfred t₀) (hfred t) ht
  have h01 := hloc.apply_eq_of_preconnectedSpace 1 0
  refine ⟨?_, ?_⟩
  · simpa only [one_smul] using hfred 1
  · simpa only [one_smul, zero_smul, add_zero] using h01

section Extension

variable {W Y F : Type} [NormedAddCommGroup W] [NormedSpace ℝ W]
  [NormedAddCommGroup Y] [NormedSpace ℝ Y] [NormedAddCommGroup F] [NormedSpace ℝ F]
  [FiniteDimensional ℝ F] (D : W →L[ℝ] Y)

def kerEquiv : LinearMap.ker (D.coprod (0 : F →L[ℝ] Y)).toLinearMap ≃ₗ[ℝ]
    LinearMap.ker D.toLinearMap × F where
  toFun z := (⟨z.1.1, by
    have h := z.2
    rw [LinearMap.mem_ker] at h ⊢
    change D z.1.1 + 0 = 0 at h
    simpa using h⟩, z.1.2)
  invFun p := ⟨(p.1.1, p.2), by
    rw [LinearMap.mem_ker]
    change D p.1.1 + 0 = 0
    rw [add_zero]
    exact p.1.2⟩
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  left_inv _ := rfl
  right_inv _ := rfl

theorem range_coprod_zero :
    LinearMap.range (D.coprod (0 : F →L[ℝ] Y)).toLinearMap = LinearMap.range D.toLinearMap := by
  apply le_antisymm
  · rintro _ ⟨z, rfl⟩
    exact ⟨z.1, by change D z.1 = D z.1 + 0; rw [add_zero]⟩
  · rintro _ ⟨w, rfl⟩
    exact ⟨(w, 0), by change D w + 0 = D w; rw [add_zero]⟩

theorem set_range_coprod_zero :
    Set.range (D.coprod (0 : F →L[ℝ] Y)) = Set.range D := by
  have h := congrArg (fun S : Submodule ℝ Y => (S : Set Y)) (range_coprod_zero (F := F) D)
  exact h

theorem fredholm_coprod_zero :
    fredholmCondition (D.coprod (0 : F →L[ℝ] Y)) ↔ fredholmCondition D := by
  unfold fredholmCondition
  rw [set_range_coprod_zero]
  refine and_congr Iff.rfl (and_congr ?_ ?_)
  · constructor
    · intro h
      have : FiniteDimensional ℝ (LinearMap.ker D.toLinearMap × F) := (kerEquiv D).finiteDimensional
      exact FiniteDimensional.of_injective
        (LinearMap.inl ℝ (LinearMap.ker D.toLinearMap) F) LinearMap.inl_injective
    · intro h
      exact (kerEquiv D).symm.finiteDimensional
  · have e := Submodule.quotEquivOfEq _ _ (range_coprod_zero (F := F) D)
    exact ⟨fun _ => e.finiteDimensional, fun _ => e.symm.finiteDimensional⟩

theorem index_coprod_zero (hD : fredholmCondition D) :
    operatorIndex (D.coprod (0 : F →L[ℝ] Y)) = operatorIndex D + (Module.finrank ℝ F : ℤ) := by
  have := hD.2.1
  unfold operatorIndex
  rw [(kerEquiv D).finrank_eq, Module.finrank_prod,
    (Submodule.quotEquivOfEq _ _ (range_coprod_zero (F := F) D)).finrank_eq]
  push_cast
  ring

theorem compact_snd (A : F →L[ℝ] Y) :
    IsCompactOperator (fun z : W × F => (0 : W →L[ℝ] Y).coprod A z) := by
  have hA : IsCompactOperator A := by
    have : ProperSpace F := FiniteDimensional.proper ℝ F
    refine ⟨A '' Metric.closedBall 0 1, (isCompact_closedBall 0 1).image A.continuous, ?_⟩
    exact Filter.mem_of_superset (Metric.closedBall_mem_nhds (0 : F) one_pos)
      (Set.subset_preimage_image _ _)
  have h := hA.comp_clm (ContinuousLinearMap.snd ℝ W F)
  have e : (fun z : W × F => (0 : W →L[ℝ] Y).coprod A z) =
      A ∘ (ContinuousLinearMap.snd ℝ W F) := by
    funext z
    change 0 + A z.2 = A z.2
    rw [zero_add]
  rw [e]
  exact h

end Extension

theorem extension_stable : FiniteDimensionalExtensionStable := by
  intro W Y F _ _ _ _ _ _ _ _ _ D A hD
  have h0 : fredholmCondition (D.coprod (0 : F →L[ℝ] Y)) := (fredholm_coprod_zero D).2 hD
  have : CompleteSpace F := FiniteDimensional.complete ℝ F
  have h := compact_stable (D.coprod (0 : F →L[ℝ] Y)) ((0 : W →L[ℝ] Y).coprod A) h0
    (compact_snd A)
  have e : D.coprod (0 : F →L[ℝ] Y) + (0 : W →L[ℝ] Y).coprod A = D.coprod A := by
    apply ContinuousLinearMap.ext
    intro z
    change (D z.1 + 0) + (0 + A z.2) = D z.1 + A z.2
    rw [add_zero, zero_add]
  rw [e] at h
  exact ⟨h.1, h.2.trans (index_coprod_zero D hD)⟩

theorem restriction_stable : ClosedFiniteCodimRestrictionStable := by
  intro W Y _ _ _ _ _ _ D W₀ hW₀ hfin hD
  obtain ⟨G, hG⟩ := Submodule.exists_isCompl W₀
  have hGfin : FiniteDimensional ℝ G :=
    (Submodule.quotientEquivOfIsCompl W₀ G hG).finiteDimensional
  have hdim : Module.finrank ℝ G = Module.finrank ℝ (W ⧸ W₀) :=
    (Submodule.quotientEquivOfIsCompl W₀ G hG).finrank_eq.symm
  have hGc : IsClosed (G : Set W) := Submodule.closed_of_finiteDimensional G
  have : CompleteSpace W₀ := hW₀.completeSpace_coe
  have : CompleteSpace G := FiniteDimensional.complete ℝ G
  let e : (W₀ × G) ≃L[ℝ] W := Submodule.prodEquivOfClosedCompl W₀ G hG hW₀ hGc
  let T : (W₀ × G) →L[ℝ] Y := D.comp (e : (W₀ × G) →L[ℝ] W)
  have hsurj : LinearMap.range (e.toLinearEquiv : (W₀ × G) →ₗ[ℝ] W) = ⊤ :=
    LinearEquiv.range e.toLinearEquiv
  have hrange : LinearMap.range T.toLinearMap = LinearMap.range D.toLinearMap := by
    change LinearMap.range (D.toLinearMap.comp (e.toLinearEquiv : (W₀ × G) →ₗ[ℝ] W)) = _
    exact LinearMap.range_comp_of_range_eq_top _ hsurj
  have hsrange : Set.range T = Set.range D := by
    exact congrArg (fun S : Submodule ℝ Y => (S : Set Y)) hrange
  have hker : LinearMap.ker T.toLinearMap =
      (LinearMap.ker D.toLinearMap).map (e.toLinearEquiv.symm : W →ₗ[ℝ] (W₀ × G)) := by
    ext z
    constructor
    · intro hz
      exact ⟨e z, hz, e.symm_apply_apply z⟩
    · rintro ⟨w, hw, rfl⟩
      change D (e (e.symm w)) = 0
      rw [e.apply_symm_apply]
      exact hw
  have ek : LinearMap.ker D.toLinearMap ≃ₗ[ℝ] LinearMap.ker T.toLinearMap :=
    (e.toLinearEquiv.symm.submoduleMap (LinearMap.ker D.toLinearMap)).trans
      (LinearEquiv.ofEq _ _ hker.symm)
  have eq : (Y ⧸ LinearMap.range T.toLinearMap) ≃ₗ[ℝ] (Y ⧸ LinearMap.range D.toLinearMap) :=
    Submodule.quotEquivOfEq _ _ hrange
  have hT : fredholmCondition T := by
    have := hD.2.1
    have := hD.2.2
    refine ⟨?_, ek.finiteDimensional, eq.symm.finiteDimensional⟩
    rw [hsrange]
    exact hD.1
  have hTi : operatorIndex T = operatorIndex D := by
    unfold operatorIndex
    rw [← ek.finrank_eq, eq.finrank_eq]
  let D₀ : W₀ →L[ℝ] Y := D.comp W₀.subtypeL
  let A : G →L[ℝ] Y := D.comp G.subtypeL
  have hsum : T + -((0 : W₀ →L[ℝ] Y).coprod A) = D₀.coprod (0 : G →L[ℝ] Y) := by
    apply ContinuousLinearMap.ext
    intro z
    have hez : e z = (z.1 : W) + (z.2 : W) := rfl
    change D (e z) + -(0 + D (z.2 : W)) = D (z.1 : W) + 0
    rw [hez, map_add, zero_add, add_zero, add_neg_cancel_right]
  have hcomp : IsCompactOperator (fun z : W₀ × G => (-((0 : W₀ →L[ℝ] Y).coprod A)) z) :=
    (compact_snd (W := W₀) A).neg
  have h := compact_stable T _ hT hcomp
  rw [hsum] at h
  have hD₀ : fredholmCondition D₀ := (fredholm_coprod_zero D₀).1 h.1
  refine ⟨hD₀, ?_⟩
  have h2 := index_coprod_zero (F := G) D₀ hD₀
  have h3 : operatorIndex D₀ + (Module.finrank ℝ G : ℤ) = operatorIndex D :=
    h2.symm.trans (h.2.trans hTi)
  change operatorIndex D₀ = operatorIndex D - (Module.finrank ℝ (W ⧸ W₀) : ℤ)
  rw [← h3, ← hdim]
  ring

theorem proved :
    CompactPerturbationStable ∧ FiniteDimensionalExtensionStable ∧
      ClosedFiniteCodimRestrictionStable :=
  ⟨fun _ _ _ _ _ _ _ _ D K hD hK => compact_stable D K hD hK,
    extension_stable, restriction_stable⟩

end ImplicitAtlas.Impl.Full.XP.Completion.FredholmAnalysis.CompactFredholm.Stability

end
