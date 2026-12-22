import ImplicitAtlas.Specs.Full.VA.ExteriorDualLine

open CategoryTheory
open scoped TensorProduct
noncomputable section
namespace ImplicitAtlas.Full.VA
set_option maxHeartbeats 4200000
set_option synthInstance.maxHeartbeats 1000000
variable {X : Type} [TopologicalSpace X] [CompactSpace X] [T2Space X]
  {ι : Type} [DecidableEq ι] [Fintype ι] {d : ℤ}
example (L : GA.Labels.{0,0} ι) (R : Type) [CommRing R] (S : Set ι) [Fintype ↥S] :
    (Module.Dual R (GA.ObsLine (L.restrict S) Finset.univ R)) →ₗ[R] (Module.Dual R (GA.ObsLine L (Finset.univ \ GA.upSet S Finset.univ : Finset ι) R)) →ₗ[R] (Module.Dual R (GA.ObsLine L Finset.univ R)) := by
  exact adjoinDual L R S
example (L : GA.Labels.{0,0} ι) (R : Type) [CommRing R] (S : Set ι) [Fintype ↥S] :
    ∀ (γ : GA.Gamma L Finset.univ) (u : (Module.Dual R (GA.ObsLine (L.restrict S) Finset.univ R))) (v : (Module.Dual R (GA.ObsLine L (Finset.univ \ GA.upSet S Finset.univ : Finset ι) R))),
      dualObs R L Finset.univ γ (adjoinDual L R S u v) =
        adjoinDual L R S (dualObs R (L.restrict S) Finset.univ (Adjoin.oldGroup S L γ) u)
          (dualObs R L (Finset.univ \ GA.upSet S Finset.univ : Finset ι) (GA.gammaCompl L (Finset.subset_univ (GA.upSet S Finset.univ)) γ) v) := by
  exact adjoinDual_action L R S
example (L : GA.Labels.{0,0} ι) (R : Type) [CommRing R] (S : Set ι) [Fintype ↥S] :
    ∃ (h : (GA.dimE (L.restrict S) Finset.univ) + (GA.dimE L (Finset.univ \ GA.upSet S Finset.univ : Finset ι)) = (GA.dimE L Finset.univ))
        (hf : Set.MapsTo (fun z : (GA.E (L.restrict S) Finset.univ) × (GA.E L (Finset.univ \ GA.upSet S Finset.univ : Finset ι)) => Adjoin.vec S L z.1 z.2)
          (HA.relativeShuffleSet ({0}ᶜ : Set (GA.E (L.restrict S) Finset.univ)) ({0}ᶜ : Set (GA.E L (Finset.univ \ GA.upSet S Finset.univ : Finset ι)))) ({0}ᶜ : Set (GA.E L Finset.univ))),
      ∀ (x : (vectorPair R (L.restrict S) Finset.univ).cycles (GA.dimE (L.restrict S) Finset.univ)) (y : (vectorPair R L (Finset.univ \ GA.upSet S Finset.univ : Finset ι)).cycles (GA.dimE L (Finset.univ \ GA.upSet S Finset.univ : Finset ι))),
        ∃ z : (vectorPair R L Finset.univ).cycles (GA.dimE L Finset.univ),
          (vectorPair R L Finset.univ).iCycles (GA.dimE L Finset.univ) z =
            HA.relCast R (congrArg (vectorPair R L Finset.univ).X h)
              ((HA.pairMap R _ _ ⟨_, Adjoin.vec_continuous S L⟩ hf).f ((GA.dimE (L.restrict S) Finset.univ)+(GA.dimE L (Finset.univ \ GA.upSet S Finset.univ : Finset ι)))
               (((-1:R)^((GA.dimE (L.restrict S) Finset.univ)*(GA.dimE L (Finset.univ \ GA.upSet S Finset.univ : Finset ι)))) • HA.relativeShuffle R _ _ (GA.dimE (L.restrict S) Finset.univ) (GA.dimE L (Finset.univ \ GA.upSet S Finset.univ : Finset ι))
                 ((vectorPair R (L.restrict S) Finset.univ).iCycles (GA.dimE (L.restrict S) Finset.univ) x) ((vectorPair R L (Finset.univ \ GA.upSet S Finset.univ : Finset ι)).iCycles (GA.dimE L (Finset.univ \ GA.upSet S Finset.univ : Finset ι)) y))) ∧
          ∀ (u : (Module.Dual R (GA.ObsLine (L.restrict S) Finset.univ R))) (v : (Module.Dual R (GA.ObsLine L (Finset.univ \ GA.upSet S Finset.univ : Finset ι) R))),
            adjoinDual L R S u v ((vectorPair R L Finset.univ).homologyπ (GA.dimE L Finset.univ) z) =
              u ((vectorPair R (L.restrict S) Finset.univ).homologyπ (GA.dimE (L.restrict S) Finset.univ) x) * v ((vectorPair R L (Finset.univ \ GA.upSet S Finset.univ : Finset ι)).homologyπ (GA.dimE L (Finset.univ \ GA.upSet S Finset.univ : Finset ι)) y) := by
  exact adjoinDual_eval L R S

end ImplicitAtlas.Full.VA
end
