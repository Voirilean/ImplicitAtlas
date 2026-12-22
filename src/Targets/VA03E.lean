import ImplicitAtlas.Specs.Full.VA.PartialExtension

open CategoryTheory
noncomputable section
namespace ImplicitAtlas.Full.VA
set_option maxHeartbeats 2200000
set_option synthInstance.maxHeartbeats 1000000
variable {X : Type} [TopologicalSpace X] [CompactSpace X] [T2Space X]
  {ι : Type} [DecidableEq ι] [Fintype ι] {d : ℤ}
example (A : GA.Atlas X ι d) (R : Type) [CommRing R] (S : Set ι) [Fintype ↥S] (g : GA.RestrictionValid A S) (I J : Finset ↥S) (e : I ⊆ J) (K : KSet X) (L : KSet X) (u : L.1 ⊆ K.1) :
    HA.tensorMap ((partialRel (A.restrict S g) R I J).res K L u) (𝟙 (vectorMinus R A.lab (Finset.univ \ GA.upSet S Finset.univ))) ≫
      adjoinRel A R S g I J e L = adjoinRel A R S g I J e K ≫
      (partialRel A R (GA.upSet S I) (GA.upSet S J)).res K L u := by
  exact adjoinRel_res A R S g I J e K L u
example (A : GA.Atlas X ι d) (R : Type) [CommRing R] (S : Set ι) [Fintype ↥S] (g : GA.RestrictionValid A S) (I J : Finset ↥S) (e : I ⊆ J) (K : KSet X) (L : KSet X) (u : L.1 ⊆ K.1) :
    HA.tensorMap ((partialAbs (A.restrict S g) R I J).res K L u) (𝟙 (vectorMinus R A.lab (Finset.univ \ GA.upSet S Finset.univ))) ≫
      adjoinAbs A R S g I J e L = adjoinAbs A R S g I J e K ≫
      (partialAbs A R (GA.upSet S I) (GA.upSet S J)).res K L u := by
  exact adjoinAbs_res A R S g I J e K L u
example (A : GA.Atlas X ι d) (R : Type) [CommRing R] (S : Set ι) [Fintype ↥S] (g : GA.RestrictionValid A S) (I J : Finset ↥S) (e : I ⊆ J) (K : KSet X) :
    HA.tensorMap ((partialIncl (A.restrict S g) R I J).app K) (𝟙 (vectorMinus R A.lab (Finset.univ \ GA.upSet S Finset.univ))) ≫
      adjoinAbs A R S g I J e K = adjoinRel A R S g I J e K ≫
      (partialIncl A R (GA.upSet S I) (GA.upSet S J)).app K := by
  exact adjoin_incl A R S g I J e K

end ImplicitAtlas.Full.VA
end
