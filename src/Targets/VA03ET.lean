import ImplicitAtlas.Specs.Full.VA.ExteriorTwistedShuffle

open CategoryTheory
open scoped TensorProduct
noncomputable section
namespace ImplicitAtlas.Full.VA
set_option maxHeartbeats 4200000
set_option synthInstance.maxHeartbeats 1000000
variable {X : Type} [TopologicalSpace X] [CompactSpace X] [T2Space X]
  {ι : Type} [DecidableEq ι] [Fintype ι] {d : ℤ}
example (L : GA.Labels.{0,0} ι) (R : Type) [CommRing R] (S : Set ι) [Fintype ↥S] {Y : Type} [TopologicalSpace Y] (Z : Set Y) (p q : ℕ) :
    ((HA.singularPair R Z).X p ⊗[R] (Module.Dual R (GA.ObsLine (L.restrict S) Finset.univ R))) →ₗ[R]
      ((vectorPair R L (Finset.univ \ GA.upSet S Finset.univ : Finset ι)).X q ⊗[R] (Module.Dual R (GA.ObsLine L (Finset.univ \ GA.upSet S Finset.univ : Finset ι) R))) →ₗ[R]
      ((HA.singularPair R (HA.relativeShuffleSet Z ({0}ᶜ : Set (GA.E L (Finset.univ \ GA.upSet S Finset.univ : Finset ι))))).X (p+q) ⊗[R] (Module.Dual R (GA.ObsLine L Finset.univ R))) := by
  exact adjoinRaw L R S Z p q
example (L : GA.Labels.{0,0} ι) (R : Type) [CommRing R] (S : Set ι) [Fintype ↥S] {Y : Type} [TopologicalSpace Y] (Z : Set Y) (p q : ℕ) :
    ∀ (x : (HA.singularPair R Z).X p) (y : (vectorPair R L (Finset.univ \ GA.upSet S Finset.univ : Finset ι)).X q) (u : (Module.Dual R (GA.ObsLine (L.restrict S) Finset.univ R))) (v : (Module.Dual R (GA.ObsLine L (Finset.univ \ GA.upSet S Finset.univ : Finset ι) R))),
      adjoinRaw L R S Z p q (x ⊗ₜ[R] u) (y ⊗ₜ[R] v) =
        (((-1 : R)^(p*q)) • HA.relativeShuffle R Z ({0}ᶜ : Set (GA.E L (Finset.univ \ GA.upSet S Finset.univ : Finset ι))) p q x y) ⊗ₜ[R] adjoinDual L R S u v := by
  exact adjoinRaw_tmul L R S Z p q

end ImplicitAtlas.Full.VA
end
