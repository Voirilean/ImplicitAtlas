import ImplicitAtlas.Impl.Full.FA.AugmentedCoherence.Prod.Natural.RawCross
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
variable {X Y : Type} [TopologicalSpace X] [CompactSpace X] [T2Space X]
  [TopologicalSpace Y] [CompactSpace Y] [T2Space Y]
  {ι κ : Type} [DecidableEq ι] [Fintype ι] [DecidableEq κ] [Fintype κ] {d e : ℤ}
  {P : GA.Atlas X ι d} {Q : GA.Atlas Y κ e} {r : ι → κ}
  {g : GA.RestrictionValid Q (Set.range r)} (φ : AtlasMap P (Q.restrict (Set.range r) g))

def grow (I J : Finset ι) (h : I ⊆ J) :
    Pairing (based P.lab (baseOf P I J)) (newPair Q.lab r)
      (based Q.lab (baseOf Q (enlI φ I) (enlI φ J))) :=
  ⟨enlG φ I J h,enlG_mapsTo φ I J h,enlΦ φ⟩

theorem grow_pcv (s : Seeds R Q.lab) (I J : Finset ι) (ee : I ⊆ J)
    (m : ℤ) (p p' : ℕ) (h : d+(rank P.lab : ℤ)-p=m) (h' : e+(rank Q.lab : ℤ)-p'=m)
    (hp : p+added Q.lab r=p') (y : (partialCx R P I J).X m) :
    pcv R Q (enlI φ I) (enlI φ J) m p' h'
      (enlMap R φ (cycleProd R Q.lab s (extra r)) I J ee m y) =
      (grow φ I J ee).mul R hp (pcv R P I J m p h y) (seedTop R Q.lab s (extra r)) :=
  pcv_enlMap R φ _ I J ee m p p' h h' hp (grow φ I J ee).dim y

theorem grow_extends (idx : ∀ c, (φ.idx c).val = r c) (obs : ∀ c v, HEq (φ.obs c v) v)
    (I J : Finset ι) (h : I ⊆ J) :
    Extends r P.lab Q.lab (grow φ I J h).obs := by
  let u := φ.fin _ _ φ.mem_univ
  constructor
  · intro x z c
    have h1 : enlΦ φ (x,z) ⟨r c, Finset.mem_univ _⟩ =
        obsEq u x ⟨⟨r c, ⟨c, rfl⟩⟩, Finset.mem_univ _⟩ :=
      Adjoin.vec_in (Set.range r) Q.lab (obsEq u x) z ⟨r c, Finset.mem_univ _⟩ ⟨c, rfl⟩
    have h2 : (⟨⟨r c, ⟨c, rfl⟩⟩, Finset.mem_univ _⟩ :
        (Finset.univ : Finset (Set.range r))) = u.idx ⟨c, Finset.mem_univ _⟩ :=
      Subtype.ext (Subtype.ext (idx c).symm)
    have h3 : HEq (obsEq u x ⟨⟨r c,⟨c,rfl⟩⟩,Finset.mem_univ _⟩)
        (obsEq u x (u.idx ⟨c,Finset.mem_univ _⟩)) := by rw [h2]
    exact (heq_of_eq h1).trans (h3.trans ((heq_of_eq
      (obsEq_apply u x ⟨c,Finset.mem_univ _⟩)).trans (obs c _)))
  · intro x z a ha
    exact Adjoin.vec_out (Set.range r) Q.lab (obsEq u x) z ⟨a, Finset.mem_univ _⟩
      ((mem_compl_up _ a).1 ha)

theorem grow_time (idx : ∀ c, (φ.idx c).val = r c)
    (I J : Finset ι) (h : I ⊆ J) (x : ↥(deform P I J)) (z : GA.E Q.lab (extra r)) (c : ι) :
    (enlG φ I J h (x,z)).val.2.1 (r c) = x.val.2.1 c := by
  have hc : r c ∈ Set.range r := ⟨c,rfl⟩
  refine (Adjoin.times_in _ _ hc).trans ?_
  exact congrArg x.val.2.1 ((Equiv.symm_apply_eq φ.idx).2 (Subtype.ext (idx c).symm))

theorem grow_zero (I J : Finset ι) (h : I ⊆ J) (x : ↥(deform P I J))
    (z : GA.E Q.lab (extra r)) (c : κ) (hc : c ∉ Set.range r) :
    (enlG φ I J h (x,z)).val.2.1 c = 0 := Adjoin.times_out _ _ hc
end ImplicitAtlas.Full.FA.AugmentedCoherence.ProdNatural
end
