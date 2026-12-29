import ImplicitAtlas.Impl.Full.FA.AugmentedCoherence.Prod.Natural.CrossAt
open CategoryTheory
open scoped TensorProduct DirectSum Classical
noncomputable section
namespace ImplicitAtlas.Full.FA.AugmentedCoherence.ProdNatural
open ImplicitAtlas.Full ImplicitAtlas.Full.HA ImplicitAtlas.Full.VA
open ImplicitAtlas.Full.VA.ExteriorDual ImplicitAtlas.Full.FA.CycleProduct
open ImplicitAtlas.Full.FA.AugmentedFlow
open ImplicitAtlas.Full.FA.AugmentedCoherence Enlarge FaceObs

set_option maxHeartbeats 360000
set_option synthInstance.maxHeartbeats 70000
variable (R : Type) [CommRing R]
open ImplicitAtlas.Impl.Full.XP.Completion.VirtualCycle.Product.PartialAssoc
  (rv rin rin_rv rv_rin)
variable {X Y : Type} [TopologicalSpace X] [CompactSpace X] [T2Space X]
  [TopologicalSpace Y] [CompactSpace Y] [T2Space Y]
  {ι κ : Type} [DecidableEq ι] [DecidableEq κ] [Fintype ι] [Fintype κ] {d e : ℤ}

variable {A : GA.Atlas X ι d} {B : GA.Atlas Y κ e}
  {P : GA.Atlas (X × Y) (ι ⊕ κ) (d+e)}
  {hA : GA.UnitsAt A.lab R} {hB : GA.UnitsAt B.lab R} {hP : GA.UnitsAt P.lab R}
  (ext : RelativeExteriorProduct A B P hA hB hP)

theorem from_support (I J : Finset ι) (K L : Finset κ)
    (f : HA.tensorCx (partialCx R A I J) (partialCx R B K L) ⟶
      partialCx R P (productIndex I K) (productIndex J L))
    (hf : AtSupport R ext I J K L (fullSupport (X × Y)) f) : CrossAt R ext I J K L f := by
  obtain ⟨Φ,ψ,hψ,hd,hΦ,hm,H⟩ := hf
  let g : crossPair A B P I J K L := ⟨ψ,hψ,Φ⟩
  refine ⟨g,⟨fun x y a => hΦ.1 (x,y) a,fun x y b => hΦ.2 (x,y) b⟩,hm,?_⟩
  intro i j n hij p q hi hj hn x y
  have hxy := H p q
    (rv R (d+(rank A.lab:ℤ)) (twistedChains A R I J (fullSupport X)) i p hi.symm x)
    (rv R (e+(rank B.lab:ℤ)) (twistedChains B R K L (fullSupport Y)) j q hj.symm y)
    n i j hi.symm hj.symm hij hn.symm
  rw [rin_rv R (d+(rank A.lab:ℤ)) (twistedChains A R I J (fullSupport X)) i p hi.symm x,
      rin_rv R (e+(rank B.lab:ℤ)) (twistedChains B R K L (fullSupport Y)) j q hj.symm y] at hxy
  exact hxy

theorem cross_eval (I J : Finset ι) (K L : Finset κ) :
    CrossAt R ext I J K L (ext.partialProduct I J K L (fullSupport X) (fullSupport Y) ≫
        eqToHom (congrArg (partialRel P R (productIndex I K) (productIndex J L)).obj
          productSupport_fullSupport)) :=
  from_support R ext I J K L _ (at_full R ext I J K L)
end ImplicitAtlas.Full.FA.AugmentedCoherence.ProdNatural
end
