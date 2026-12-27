import ImplicitAtlas.Impl.Full.FA.RegularMatrixCoefficient.Count.Main

/-!
Pardon, *Implicit atlases and integral virtual fundamental classes* (arXiv:1309.2370v6),
equation (7.8.2): in the everywhere regular case with finite zero dimensional flow spaces the
twisted resolution matrix coefficient is the signed count of the points of the flow space.

Outside virtual dimension zero, and over an empty flow space, both sides vanish.  Otherwise the
coefficient of `s_* λ` against the fundamental cycle is computed twice: it is the matrix
coefficient (first step) and it is the signed count (second step).
-/

noncomputable section

namespace ImplicitAtlas.Full.FA.RegularMatrixCoefficient

open CategoryTheory CategoryTheory.Limits
open ImplicitAtlas ImplicitAtlas.Full ImplicitAtlas.Full.VA
open scoped Classical

set_option maxHeartbeats 1000000
set_option synthInstance.maxHeartbeats 400000

/-- **(7.8.2)**: the matrix coefficient of an everywhere regular flow category is the signed
count. -/
theorem exists_matrixCoefficient :
    ∀ (X : SimpBase.{0}) (P : Generators.{0, 0} X.toSemiBase) (H : Type) [Group H]
      (E : EquivariantFlowCategoryDiagram X.toSemiBase P H)
      (A : EquivariantCornerAtlas E) (ω : CornerAtlas.EquivariantCoherentOrientation E A)
      (R : Type) [CommRing R] (Γ : GradedActionGroup H)
      (hΓ : Γ.gr = E.gen.gr ∧ Γ.a = E.gen.a),
      Nonempty (X.cell 0) →
      ∀ (hfin : ZeroVirtualDimensionFinite E), IsEverywhereRegular A.toCornerAtlas →
        ∃ orientEval : ∀ (t : FlowTriple P) (h : E.X.Supp t)
            (x : CornerSpace E.toFlowCategoryDiagram t (FModule.Strata.top E.X t h)),
            ↥((ω.O t (FModule.Strata.top E.X t h)).fiber x) →ₗ[ℤ] ℤ,
          MatrixCoefficientStatement E A ω orientEval hfin R := by
  intro X P H _ E A ω R _ Γ _ _ hfin hreg
  obtain ⟨orientEval, h⟩ := starDegree_eq_count X P H E A ω R hfin hreg
  refine ⟨orientEval, fun _ {n} ρ t => ?_⟩
  by_cases ht : t.vdim = 0
  · by_cases hs : ρ.pullbackDiagram.toFlowCategoryDiagram.X.Supp t
    · obtain ⟨c, y, hy, hc⟩ := starDegree_reduction X P H E A ω R hreg ρ t ht
      rw [hc]
      exact h ρ t ht hs c y hy
    · have hzero : IsInitialObj (ρ.pullbackDiagram.toFlowCategoryDiagram.X.obj t) := by
        by_contra hc
        exact hs (FModule.Supp.nonzero t hc)
      obtain ⟨hI⟩ := hzero
      have hem : IsEmpty (ρ.pullbackDiagram.toFlowCategoryDiagram.X.obj t) :=
        ⟨fun x => ((hI.to (TopCat.of PEmpty.{1})) x).elim⟩
      have h1 : twistedCoefficient ρ t = 0 := twistedCoefficient_eq_zero_of_isEmpty ρ t hem
      obtain ⟨pid⟩ := ρ.pullback_pinned
      have h2 : ¬ E.X.Supp (t.along ρ.toSemiMap.toHom) := fun hE => by
        obtain ⟨s⟩ := (FModule.Strata.nonempty_iff E.X _).2 hE
        exact hs ((FModule.Strata.nonempty_iff ρ.pullbackDiagram.toFlowCategoryDiagram.X t).1
          ⟨(pid.κ t).symm s⟩)
      rw [h1]
      unfold regularTripleCount
      rw [dif_neg h2, Int.cast_zero]
  · have h1 : twistedCoefficient ρ t = 0 := by
      unfold twistedCoefficient
      rw [dif_neg ht]
    have h2 : regularTripleCount E ω orientEval hfin (t.along ρ.toSemiMap.toHom) = 0 := by
      have htE : ¬ (t.along ρ.toSemiMap.toHom).vdim = 0 := by
        rwa [vdim_along]
      unfold regularTripleCount
      split
      · unfold regularFlowCountOfZeroDim
        rw [dif_neg]
        intro hd
        exact htE (by unfold FlowTriple.vdim; omega)
      · rfl
    rw [h1, h2, Int.cast_zero]

end ImplicitAtlas.Full.FA.RegularMatrixCoefficient

end
