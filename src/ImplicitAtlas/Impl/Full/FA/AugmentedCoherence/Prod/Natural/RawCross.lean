import ImplicitAtlas.Impl.Full.FA.AugmentedCoherence.Prod.Natural.ObsQ
import ImplicitAtlas.Impl.Full.FA.AugmentedCoherence.ActProd.Rel
open CategoryTheory
open scoped TensorProduct DirectSum Classical
noncomputable section
namespace ImplicitAtlas.Full.FA.AugmentedCoherence.ProdNatural
open ImplicitAtlas.Full ImplicitAtlas.Full.HA ImplicitAtlas.Full.VA
open ImplicitAtlas.Full.VA.ExteriorDual ImplicitAtlas.Full.FA.CycleProduct
open ImplicitAtlas.Full.FA.AugmentedFlow
open ImplicitAtlas.Full.FA.AugmentedCoherence Enlarge FaceObs

set_option maxHeartbeats 600000
set_option synthInstance.maxHeartbeats 1000000
variable (R : Type) [CommRing R]
open ImplicitAtlas.Impl.Full.XP.Completion.VirtualCycle.Product.PartialAssoc
  (rv rin rin_rv rv_rin)
variable {X Y : Type} [TopologicalSpace X] [CompactSpace X] [T2Space X]
  [TopologicalSpace Y] [CompactSpace Y] [T2Space Y]
  {ι κ : Type} [DecidableEq ι] [DecidableEq κ] [Fintype ι] [Fintype κ] {d e : ℤ}

abbrev baseOf (A : GA.Atlas X ι d) (I J : Finset ι) : Base where
  X := ↥(deform A I J)
  Z := (supp A I J (fullSupport X))ᶜ

abbrev partialCx (A : GA.Atlas X ι d) (I J : Finset ι) :=
  (partialRel A R I J).obj (fullSupport X)

theorem rv_pcv (A : GA.Atlas X ι d) (I J : Finset ι) (m : ℤ) (p : ℕ)
    (h : m=d+(GA.dimE A.lab Finset.univ:ℤ)-p) (x : (partialCx R A I J).X m) :
    fixedVal R A.lab Finset.univ (singularPair R (supp A I J (fullSupport X))ᶜ)
      (deformChainAct A R I J (fullSupport X)) p
      (rv R (d+(GA.dimE A.lab Finset.univ:ℤ)) (twistedChains A R I J (fullSupport X)) m p h x) =
      pcv R A I J m p h.symm x := by
  subst m
  rfl

variable {A : GA.Atlas X ι d} {B : GA.Atlas Y κ e}
  {P : GA.Atlas (X × Y) (ι ⊕ κ) (d+e)}
  {hA : GA.UnitsAt A.lab R} {hB : GA.UnitsAt B.lab R} {hP : GA.UnitsAt P.lab R}
  (ext : RelativeExteriorProduct A B P hA hB hP)

abbrev crossPair (A : GA.Atlas X ι d) (B : GA.Atlas Y κ e)
    (P : GA.Atlas (X × Y) (ι ⊕ κ) (d+e)) (I J : Finset ι) (K L : Finset κ) :=
  Pairing (based A.lab (baseOf A I J)) (based B.lab (baseOf B K L))
    (based P.lab (baseOf P (productIndex I K) (productIndex J L)))

def partialArrow (I J : Finset ι) (K L : Finset κ) :=
  ext.partialProduct I J K L (fullSupport X) (fullSupport Y) ≫
    eqToHom (congrArg (partialRel P R (productIndex I K) (productIndex J L)).obj
      productSupport_fullSupport)

def pp (I J : Finset ι) (K L : Finset κ) (i j n : ℤ) (h : i+j=n)
    (x : (partialCx R A I J).X i) (y : (partialCx R B K L).X j) :
    (partialCx R P (productIndex I K) (productIndex J L)).X n :=
  ((partialArrow R ext I J K L).f n).hom
    (HA.tensorIn (partialCx R A I J) (partialCx R B K L) n i j h (x ⊗ₜ[R] y))

theorem pp_zero_left (I J : Finset ι) (K L : Finset κ) (i j n : ℤ) (h : i+j=n)
    (y : (partialCx R B K L).X j) : pp R ext I J K L i j n h 0 y = 0 := by
  unfold pp
  rw [TensorProduct.zero_tmul,map_zero,map_zero]

theorem pp_zero_right (I J : Finset ι) (K L : Finset κ) (i j n : ℤ) (h : i+j=n)
    (x : (partialCx R A I J).X i) : pp R ext I J K L i j n h x 0 = 0 := by
  unfold pp
  rw [TensorProduct.tmul_zero,map_zero,map_zero]

theorem pair_formula {I J : Finset ι} {K L : Finset κ} (g : crossPair A B P I J K L)
    (p q : ℕ) (x : Chains R (based A.lab (baseOf A I J)) p)
    (y : Chains R (based B.lab (baseOf B K L)) q) :
    TensorProduct.map ((pairMap R _ _ g.f g.hf).f (p+q)).hom' LinearMap.id
      (TwistedShuffle.tensorPair
        (relativeShuffle R (supp A I J (fullSupport X))ᶜ (supp B K L (fullSupport Y))ᶜ p q)
        (prodDual R g.obs _ _ _ g.dim (finrank_obstruction _ _) (finrank_obstruction _ _)) x y) =
      g.mul R rfl x y := by
  induction x using TensorProduct.induction_on with
  | zero => simp only [map_zero,LinearMap.zero_apply]
  | add a b ha hb => simp only [map_add,LinearMap.add_apply,ha,hb]
  | tmul a b =>
    induction y using TensorProduct.induction_on with
    | zero => simp only [map_zero]
    | add a b ha hb => simp only [map_add,ha,hb]
    | tmul c d =>
      rw [TwistedShuffle.tensorPair_tmul,TensorProduct.map_tmul,Pairing.mul_tmul]
      rfl

end ImplicitAtlas.Full.FA.AugmentedCoherence.ProdNatural
end
