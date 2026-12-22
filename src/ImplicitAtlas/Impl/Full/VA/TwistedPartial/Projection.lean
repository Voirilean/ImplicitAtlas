import ImplicitAtlas.Specs.Full.VA.BoundaryPartial
import ImplicitAtlas.Specs.Full.VA.VectorFundamental
import ImplicitAtlas.Specs.Full.VA.ShuffleComparison

/-! The map of pairs behind Pardon (4.2.7), before regrading. -/
open CategoryTheory
open scoped TensorProduct
noncomputable section
namespace ImplicitAtlas.Full.VA
set_option maxHeartbeats 1800000
set_option synthInstance.maxHeartbeats 1000000
variable {X : Type} [TopologicalSpace X] [CompactSpace X] [T2Space X]
  {ι : Type} [DecidableEq ι] [Fintype ι] {d : ℤ} (A : GA.Atlas X ι d)
  (R : Type) [CommRing R] (I J : Finset ι)

/-- Only the relative theory with full support carries the obstruction projection. -/
abbrev fullSupport (X : Type) [TopologicalSpace X] [CompactSpace X] : KSet X :=
  ⟨Set.univ, isCompact_univ⟩

def obstructionProj : C(↥(deform A I J), GA.E A.lab Finset.univ) :=
  ⟨fun p => p.val.1, continuous_fst.comp continuous_subtype_val⟩

theorem supp_full_iff (p : ↥(deform A I J)) :
    p ∈ supp A I J (fullSupport X) ↔ obstructionProj A I J p = 0 := by
  refine ⟨fun hx => hx.1, fun h => ?_⟩
  change p.val.1 = 0 at h
  have hz : p.val.2.2 ∈ GA.extraZero A.charts ∅ J := by
    intro a _
    rw [deform_coord A I J p a, h]
    exact smul_zero _
  let y := (A.transitions.psi ∅ J (Finset.empty_subset _) ⟨p.val.2.2, hz⟩).val
  refine ⟨h, A.base.symm y, Set.mem_univ _, ?_⟩
  rw [A.base.apply_symm_apply]
  exact ⟨Finset.empty_subset _, hz, rfl⟩

theorem obstructionProj_mapsTo :
    Set.MapsTo (obstructionProj A I J) (supp A I J (fullSupport X))ᶜ ({0}ᶜ) :=
  fun {p} hp h => hp ((supp_full_iff A I J p).mpr h)

def rawObstruction :
    HA.singularPair R (supp A I J (fullSupport X))ᶜ ⟶ vectorPair R A.lab Finset.univ :=
  HA.pairMap R _ _ (obstructionProj A I J) (obstructionProj_mapsTo A I J)

theorem obstruction_equivariant (g : GA.Gamma A.lab Finset.univ) :
    deformChainAct A R I J (fullSupport X) g ≫ rawObstruction A R I J =
      rawObstruction A R I J ≫ vectorAction R A.lab Finset.univ g := by
  unfold rawObstruction deformChainAct vectorAction
  rw [HA.pairMap_comp, HA.pairMap_comp]
  exact RelativePartial.pairCongr (deformAct_vec A I J g)

/-- The first projection tensored with the identity on the dual orientation
line, restricted to the diagonal fixed subcomplexes. -/
def twistedObstruction :
    twistedChains A R I J (fullSupport X) ⟶ vectorChains R A.lab Finset.univ :=
  fixedMap R A.lab Finset.univ _ (deformChainAct A R I J (fullSupport X)) _
    (vectorAction R A.lab Finset.univ) (rawObstruction A R I J) (obstruction_equivariant A R I J)

theorem twistedObstruction_apply (n : ℕ) (z : (twistedChains A R I J (fullSupport X)).X n) :
    fixedVal R A.lab Finset.univ _ (vectorAction R A.lab Finset.univ) n
      (((twistedObstruction A R I J).f n).hom z) =
    TensorProduct.map ((rawObstruction A R I J).f n).hom
      (LinearMap.id (M := Module.Dual R (GA.ObsLine A.lab Finset.univ R)))
      (fixedVal R A.lab Finset.univ _ (deformChainAct A R I J (fullSupport X)) n z) := rfl

variable {I' J' : Finset ι} (a : I ⊆ I') (b : I' ⊆ J') (c : J' ⊆ J)

theorem transfer_obstruction :
    twistedTransfer A R I J a b c (fullSupport X) ≫ twistedObstruction A R I' J' =
      twistedObstruction A R I J := by
  unfold twistedTransfer twistedObstruction
  rw [fixedMap_comp]
  apply RelativePartial.fixedCongr
  unfold rawTransfer rawObstruction
  rw [HA.pairMap_comp]
  exact RelativePartial.pairCongr (deformMap_vec A I J a b c)

end ImplicitAtlas.Full.VA
end
