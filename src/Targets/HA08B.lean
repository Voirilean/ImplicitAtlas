import Mathlib
import ImplicitAtlas.Specs.PhaseOne
import ImplicitAtlas.Specs.Full.HA.HomotopyDescent
import ImplicitAtlas.Specs.Full.HA.CompactCechComparison
import ImplicitAtlas.Specs.Full.HA.RelativeDuality
import ImplicitAtlas.Specs.Full.HA.IntervalTotalization
import ImplicitAtlas.Specs.Full.HA.PureGluingDescent

open CategoryTheory CategoryTheory.Limits

noncomputable section
namespace ImplicitAtlas.Full.HA

variable {X ι : Type} [TopologicalSpace X] [DecidableEq ι] [Fintype ι]

omit [DecidableEq ι] [Fintype ι] in
/-- Reflexivity of the Finset subset order (the diagonal isomorphisms `G_{II} ≅ H⁰F_{II}`). -/
theorem finsetSubsetSelfAux (I : Finset ι) : I ⊆ I := by simp

/-- A.8.2 cover axioms (i) and (ii). -/
example (U : Finset ι → Set X) : gluingCover U ↔
    (∀ I, IsOpen (U I)) ∧ (∀ x : X, ∃ I, x ∈ U I) ∧
    (∀ I J K : Finset ι, I ⊆ J → J ⊆ K → U I ∩ U K ⊆ U J) ∧
    (∀ I J : Finset ι, U I ∩ U J ⊆ U (I ∪ J)) := Iff.rfl

/-- Lemma A.8.2: purity of the totalization and the unique global isomorphism
`G ≅ H⁰F•` induced by the diagonal vertex inclusions (compositions written
with `CategoryStruct.comp`, the elaboration of `≫`). -/
example (R : Type) [CommRing R] (X ι : Type) [TopologicalSpace X] [T2Space X] [DecidableEq ι] [Fintype ι] :
    PureGluingStatement R X ι ↔
    ∀ (U : Finset ι → Set X) (hU : gluingCover U),
    ∀ (G : OpenModule R X), OpenSheafCondition G →
    ∀ (F : KDiagram R X (Finset ι)), homKDiagram F → pureKDiagram F →
    ∀ e : GluingIsos G U hU F,
      pureK (totalKDiagram F) ∧
      ∃! φ : (alphaToCompact G).diagram ⟶ (homologyModuleK (totalKDiagram F) 0).diagram,
        IsIso φ ∧ ∀ I : Finset ι,
          CategoryTheory.CategoryStruct.comp (gluingCounit G U hU I) φ =
            CategoryTheory.CategoryStruct.comp (e.iso I I (finsetSubsetSelfAux I)).hom
              (homologyModuleMap (vertexInclK F I) 0) := Iff.rfl

end ImplicitAtlas.Full.HA
end
