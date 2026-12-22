import Mathlib
import ImplicitAtlas.Specs.PhaseOne
import ImplicitAtlas.Specs.Full.GA.StabilizerOrientation
import ImplicitAtlas.Specs.Full.VA.EquivariantDeformation
import ImplicitAtlas.Specs.Full.HA.PureDiagramGluing
import ImplicitAtlas.Specs.Full.HA.RelativeShuffle
import ImplicitAtlas.Specs.Full.VA.RelativePartial

open CategoryTheory
open scoped TensorProduct
noncomputable section
namespace ImplicitAtlas.Full.VA
set_option maxHeartbeats 1800000
set_option synthInstance.maxHeartbeats 1000000
variable {X : Type} [TopologicalSpace X] [CompactSpace X] [T2Space X]
  {ι : Type} [DecidableEq ι] [Fintype ι] {d : ℤ} (A : GA.Atlas X ι d)
  (R : Type) [CommRing R] (I J : Finset ι)
example (I J : Finset ι) (K : KSet X) (n : ℕ) :
    rawChains A R I J K n = (HA.singularPair R (supp A I J K)ᶜ).X n := rfl
example (I J : Finset ι) (K : KSet X) (n : ℕ) :
    (twistedChains A R I J K).X n = asModule R
      (fixedTerm R (rawChains A R I J K n) (GA.ObsLine A.lab Finset.univ R)
        (GA.Gamma A.lab Finset.univ) (twistAction A R I J K n)) :=
  twistedChains_obj A R I J K n
example (I J : Finset ι) (K : KSet X) :
    (partialRel A R I J).obj K =
      ((chainIndex (d + (GA.dimE A.lab Finset.univ : ℤ))).extendFunctor (ModuleCat.{0} R)).obj
        (twistedChains A R I J K) := partialRel_obj A R I J K


example (K : KSet X) (g : GA.Gamma A.lab Finset.univ) :
    deformChainAct A R I J K g =
    HA.pairMap R (supp A I J K)ᶜ (supp A I J K)ᶜ
      ⟨deformAct A I J g, continuous_deformAct A I J g⟩
      (fun p hp h => hp ((deformAct_mem_supp_iff A I J g K p).mp h)) := rfl
example (K : KSet X) :
    twistedChains A R I J K = fixedChains R A.lab Finset.univ
      (HA.singularPair R (supp A I J K)ᶜ) (deformChainAct A R I J K) := rfl
example (h : I ⊆ J) :
    relTransfer A R I J (Finset.Subset.refl I) h (Finset.Subset.refl J) =
      HA.KArrow.id (partialRel A R I J) := relTransfer_id A R I J h
example {I' J' : Finset ι} (a : I ⊆ I') (b : I' ⊆ J') (c : J' ⊆ J) (K : KSet X) :
    (relTransfer A R I J a b c).app K = (HA.regradeFunctor R (d + (GA.dimE A.lab Finset.univ : ℤ))).map
      (fixedMap R A.lab Finset.univ _ (deformChainAct A R I J K) _ (deformChainAct A R I' J' K)
        (HA.pairMap R (supp A I J K)ᶜ (supp A I' J' K)ᶜ (deformMap A I J a b c)
       (fun p hp hx => hp ((deformMap_mem_supp_iff A I J a b c K p).mp hx))) (deformChain_natural A R I J a b c K)) := relTransfer_app A R I J a b c K

end ImplicitAtlas.Full.VA
end
