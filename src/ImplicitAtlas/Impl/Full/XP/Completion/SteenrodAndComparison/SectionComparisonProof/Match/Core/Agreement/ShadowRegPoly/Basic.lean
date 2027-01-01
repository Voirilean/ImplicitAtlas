import ImplicitAtlas.Specs.Full.XP.Completion.SectionMatchShadowRegParts
import ImplicitAtlas.Impl.Full.XP.Completion.SteenrodAndComparison.SectionComparisonProof.Match.Core.Agreement.ShadowRegPoly.Charts
import ImplicitAtlas.Impl.Full.XP.Completion.SteenrodAndComparison.NeighborhoodShadow.Cofinal.WhitneyEmbed.Basic
import ImplicitAtlas.Impl.Full.XP.Completion.SteenrodAndComparison.NeighborhoodShadow.Cofinal.TubularProj.Basic
import ImplicitAtlas.Impl.Full.XP.Completion.SteenrodAndComparison.NeighborhoodShadow.Cofinal.TriangFromTube.Basic

open CategoryTheory TopologicalSpace Opposite Bundle
open scoped Manifold ContDiff Topology TensorProduct
open ImplicitAtlas ImplicitAtlas.Full ImplicitAtlas.Full.SA
open ImplicitAtlas.Impl.Full.XP.Completion.SteenrodAndComparison.NeighborhoodShadow.Cofinal

noncomputable section

namespace ImplicitAtlas.Impl.Full.XP.Completion.SteenrodAndComparison.SectionComparisonProof.Match.Core.Agreement.ShadowRegPoly

/-- An empty space is a finite polyhedron. -/
private lemma finitePolyhedron_empty {X : Type} [TopologicalSpace X] [IsEmpty X] :
    FinitePolyhedron X := by
  refine ⟨0, ∅, fun _ h => False.elim h, ⟨?_⟩⟩
  haveI : IsEmpty {w : Fin 0 → ℝ //
      (∀ i, 0 ≤ w i) ∧ (∑ i, w i) = 1 ∧ {i | w i ≠ 0} ∈ (∅ : Set (Set (Fin 0)))} :=
    ⟨fun w => w.2.2.2⟩
  exact
    { toFun := isEmptyElim
      invFun := isEmptyElim
      left_inv := fun x => isEmptyElim x
      right_inv := fun y => isEmptyElim y
      continuous_toFun := continuous_of_discreteTopology
      continuous_invFun := continuous_of_discreteTopology }

theorem proved : AgreementParts.RegularZeroPolyhedral := by
  intro B _ _ _ n r _ _ E _ _ _ _ _ _ _ s hc hreg d hd
  haveI : CompactSpace ↥(VFC.zeros s) := isCompact_iff_compactSpace.1 hc
  by_cases hZ : Nonempty ↥(VFC.zeros s)
  swap
  · haveI : IsEmpty ↥(VFC.zeros s) := not_nonempty_iff.1 hZ
    exact finitePolyhedron_empty
  have p : ∀ x : ↥(VFC.zeros s), Param (Subtype.val : ↥(VFC.zeros s) → B) n d x :=
    fun x => Classical.choice (exists_param s hd hc hreg x)
  letI cs : ChartedSpace (VFC.Rn d) ↥(VFC.zeros s) :=
    { atlas := Set.range fun x : ↥(VFC.zeros s) => (p x).φ.symm
      chartAt := fun x => (p x).φ.symm
      mem_chart_source := fun x => by
        have h := (p x).φ.map_source (p x).zero_mem
        rwa [(p x).zero] at h
      chart_mem_atlas := fun x => ⟨x, rfl⟩ }
  haveI : IsManifold 𝓘(ℝ, VFC.Rn d) ∞ ↥(VFC.zeros s) := by
    refine isManifold_of_contDiffOn _ _ _ ?_
    rintro _ _ ⟨x, rfl⟩ ⟨y, rfl⟩
    intro w hw
    have hw1 : w ∈ ((p x).φ.symm.symm.trans (p y).φ.symm).source := by
      simpa using hw.1
    rw [PartialHomeomorph.trans_source] at hw1
    have h := contDiffAt_transition (p x) (p y) w hw1.1 hw1.2
    exact h.contDiffWithinAt
  haveI : SecondCountableTopology ↥(VFC.zeros s) :=
    ChartedSpace.secondCountable_of_sigmaCompact (VFC.Rn d) ↥(VFC.zeros s)
  obtain ⟨N, f, hf_sm, hf_inj, hf_imm⟩ := WhitneyEmbed.proved ↥(VFC.zeros s) d
  obtain ⟨ε, proj, hε, hret, hproj_sm, hproj_min, hproj_orth⟩ :=
    TubularProj.proved ↥(VFC.zeros s) d N f hf_sm hf_inj hf_imm
  exact TriangFromTube.proved ↥(VFC.zeros s) d N f ε proj hf_sm hf_inj hf_imm hε hret hproj_sm
    hproj_min hproj_orth

end ImplicitAtlas.Impl.Full.XP.Completion.SteenrodAndComparison.SectionComparisonProof.Match.Core.Agreement.ShadowRegPoly
