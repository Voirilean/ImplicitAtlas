import ImplicitAtlas.Impl.Full.FA.AugmentedCoherence.Prod.Natural.ExteriorFlag
import ImplicitAtlas.Impl.Full.FA.AugmentedCoherence.Prod.Natural.Vertex
open CategoryTheory
open scoped TensorProduct DirectSum Classical
noncomputable section
namespace ImplicitAtlas.Full.FA.AugmentedCoherence.ProdNatural
open ImplicitAtlas.Full ImplicitAtlas.Full.HA ImplicitAtlas.Full.VA
open ImplicitAtlas.Full.VA.ExteriorDual ImplicitAtlas.Full.FA.CycleProduct
open ImplicitAtlas.Full.FA.AugmentedFlow
open ImplicitAtlas.Full.FA.AugmentedCoherence Enlarge FaceObs

set_option maxHeartbeats 750000
set_option synthInstance.maxHeartbeats 1000000
variable (R : Type) [CommRing R]

section
variable {X Y : Type} [TopologicalSpace X] [CompactSpace X] [T2Space X]
  [TopologicalSpace Y] [CompactSpace Y] [T2Space Y]
  {ι κ : Type} [DecidableEq ι] [Fintype ι] [DecidableEq κ] [Fintype κ] {d e : ℤ}
  {P : GA.Atlas X ι d} {Q : GA.Atlas Y κ e} {S : Set κ} [Fintype ↥S]
  {g : GA.RestrictionValid Q S} (φ : AtlasMap P (Q.restrict S g))

theorem grow_place (hP : GA.UnitsAt P.lab R) (hQ : GA.UnitsAt Q.lab R)
    (z : (vectorMinus R Q.lab (Finset.univ \ GA.upSet S Finset.univ : Finset κ)).X 0)
    (hz : ((vectorMinus R Q.lab (Finset.univ \ GA.upSet S Finset.univ : Finset κ)).d 0 1).hom z=0)
    {p : ℕ} (σ : HA.BarFlag (Finset ι) p) {I J : Finset ι} (hi : σ 0=I)
    (hj : σ (Fin.last p)=J) (hij : I ⊆ J) (n : ℤ) (x : (partialCx R P I J).X (n+p)) :
    ((faceComponent P Q hP hQ S g (adjoinUnits Q R S g hQ) φ z hz).f n).hom
      (place P hP σ hi hj n x) =
    place Q hQ (enlFlag φ σ) (congrArg (enlI φ) hi) (congrArg (enlI φ) hj) n
      (enlMap R φ z I J hij (n+p) x) := by
  subst I J
  exact enl_flag R φ z hP hQ hz p n σ x
end
end ImplicitAtlas.Full.FA.AugmentedCoherence.ProdNatural
end
