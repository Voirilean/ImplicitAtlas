import ImplicitAtlas.Impl.Full.XP.TerminalAnalysis.RecoveredFredholm.Elliptic.Cylindrical.FredholmTools.Basic

/-!
# Transferring the Fredholm condition

Two abstract steps for `INDEX_WEIGHTED` (Pardon, Lemma B.5.2):

* `fredholmCondition_of_square`: if `op ∘ S = T ∘ D` with `S`, `T`, `op` Fredholm, then `D` is
  Fredholm (identification of the weighted nodal spaces with finite codimension parts of the
  cylindrical Sobolev spaces);
* `fredholmCondition_of_restrict`: a bounded operator whose restriction to a closed subspace of
  finite codimension is Fredholm is Fredholm (freezing the marked points and the obstruction
  coefficient).
-/

noncomputable section

open ImplicitAtlas.Full.EL
open
  ImplicitAtlas.Impl.Full.XP.TerminalAnalysis.RecoveredFredholm.Elliptic.Cylindrical.FredholmTools

namespace ImplicitAtlas.Impl.Full.GW.AtlasRegularity.GeometricFamily.Fredholm.NearbyIndex.Weighted

section

variable {X H A B : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
  [NormedAddCommGroup H] [NormedSpace ℝ H] [NormedAddCommGroup A] [NormedSpace ℝ A]
  [NormedAddCommGroup B] [NormedSpace ℝ B] [CompleteSpace X] [CompleteSpace H]
  [CompleteSpace A] [CompleteSpace B]

theorem fredholmCondition_of_square (D : X →L[ℝ] H) (op : A →L[ℝ] B) (S : X →L[ℝ] A)
    (T : H →L[ℝ] B) (hS : fredholmCondition S) (hT : fredholmCondition T)
    (hop : fredholmCondition op) (h : ∀ x, op (S x) = T (D x)) : fredholmCondition D := by
  obtain ⟨SL, SR, hSL, hSR⟩ := exists_parametrix S hS
  obtain ⟨TL, TR, hTL, hTR⟩ := exists_parametrix T hT
  obtain ⟨PL, PR, hPL, hPR⟩ := exists_parametrix op hop
  refine fredholmCondition_of_parametrix D (SL.comp (PL.comp T)) (SR.comp (PR.comp T)) ?_ ?_
  · have heq : (fun x : X => (SL.comp (PL.comp T)) (D x) - x) =
        (fun x : X => SL (S x) - x) + (fun x : X => SL (PL (op (S x)) - S x)) := by
      funext x
      simp only [ContinuousLinearMap.comp_apply, Pi.add_apply, ← h, map_sub]
      abel
    rw [heq]
    exact hSL.add ((hPL.comp_clm S).clm_comp SL)
  · have heq : (fun η : H => D ((SR.comp (PR.comp T)) η) - η) =
        (fun η : H => TL (T η) - η) + (fun η : H => TL (op (PR (T η)) - T η))
          + (fun η : H => TL (op (S (SR (PR (T η))) - PR (T η))))
          - (fun η : H => TL (T (D (SR (PR (T η))))) - D (SR (PR (T η)))) := by
      funext η
      simp only [ContinuousLinearMap.comp_apply, Pi.add_apply, Pi.sub_apply, ← h, map_sub]
      abel
    rw [heq]
    exact ((hTL.add ((hPR.comp_clm T).clm_comp TL)).add
      ((hSR.comp_clm (PR.comp T)).clm_comp (TL.comp op))).sub
        (hTL.comp_clm (D.comp (SR.comp (PR.comp T))))

end

section

variable {X H : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
  [NormedAddCommGroup H] [NormedSpace ℝ H] [CompleteSpace X] [CompleteSpace H]

theorem fredholmCondition_of_restrict (D : X →L[ℝ] H) (V : Submodule ℝ X)
    (hV : IsClosed (V : Set X)) [FiniteDimensional ℝ (X ⧸ V)]
    (h : fredholmCondition (D.comp V.subtypeL)) : fredholmCondition D := by
  haveI : CompleteSpace V := hV.completeSpace_coe
  obtain ⟨P, hP⟩ := Submodule.ClosedComplemented.of_quotient_finiteDimensional hV
  let R : X →L[ℝ] X := ContinuousLinearMap.id ℝ X - V.subtypeL.comp P
  have hRapply : ∀ x, R x = x - (P x : X) := fun x => rfl
  have hRV : V ≤ LinearMap.ker R.toLinearMap := by
    intro x hx
    have hPx : (P x : X) = x := congrArg Subtype.val (hP ⟨x, hx⟩)
    change R x = 0
    rw [hRapply, hPx, sub_self]
  haveI hRfin : FiniteDimensional ℝ (LinearMap.range R.toLinearMap) := by
    rw [← V.liftQ_mkQ R.toLinearMap hRV, LinearMap.range_comp_of_range_eq_top _ V.range_mkQ]
    infer_instance
  have hsurj : Function.Surjective P := fun v => ⟨v, hP v⟩
  have hAP : fredholmCondition ((D.comp V.subtypeL).comp P) := by
    refine ⟨?_, ?_, ?_⟩
    · have hr : Set.range ((D.comp V.subtypeL).comp P) = Set.range (D.comp V.subtypeL) :=
        hsurj.range_comp (D.comp V.subtypeL)
      rw [hr]
      exact h.1
    · haveI := h.2.1
      refine Submodule.finiteDimensional_of_le (S₂ := LinearMap.range R.toLinearMap ⊔
        (LinearMap.ker (D.comp V.subtypeL).toLinearMap).map V.subtype) ?_
      intro x hx
      refine Submodule.mem_sup.2 ⟨R x, ⟨x, rfl⟩, (P x : X), ⟨P x, hx, rfl⟩, ?_⟩
      rw [hRapply, sub_add_cancel]
    · have hr : LinearMap.range ((D.comp V.subtypeL).comp P).toLinearMap
          = LinearMap.range (D.comp V.subtypeL).toLinearMap :=
        LinearMap.range_comp_of_range_eq_top _ (LinearMap.range_eq_top.2 hsurj)
      rw [hr]
      exact h.2.2
  have hDR : IsCompactOperator (fun x : X => (D.comp R) x) := by
    refine isCompactOperator_of_finiteDimensional_range (D.comp R) ?_
    have hr : LinearMap.range (D.comp R).toLinearMap
        = (LinearMap.range R.toLinearMap).map D.toLinearMap :=
      LinearMap.range_comp R.toLinearMap D.toLinearMap
    rw [hr]
    infer_instance
  have hsum : (D.comp V.subtypeL).comp P + D.comp R = D := by
    ext x
    change D (P x : X) + D (R x) = D x
    rw [← map_add, hRapply, add_sub_cancel]
  rw [← hsum]
  exact fredholmCondition_add_compact _ _ hAP hDR

end

end ImplicitAtlas.Impl.Full.GW.AtlasRegularity.GeometricFamily.Fredholm.NearbyIndex.Weighted
