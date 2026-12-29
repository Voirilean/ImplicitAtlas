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

def pp (I J : Finset ι) (K L : Finset κ) (i j n : ℤ) (h : i+j=n)
    (x : (partialCx R A I J).X i) (y : (partialCx R B K L).X j) :
    (partialCx R P (productIndex I K) (productIndex J L)).X n :=
  ((ext.partialProduct I J K L (fullSupport X) (fullSupport Y) ≫
    eqToHom (congrArg (partialRel P R (productIndex I K) (productIndex J L)).obj
      productSupport_fullSupport)).f n).hom (tensorIn _ _ n i j h (x ⊗ₜ[R] y))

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

theorem partial_formula (I J : Finset ι) (K L : Finset κ) :
    ∃ g : crossPair A B P I J K L,
      Combines A.lab B.lab P.lab g.obs ∧
      IsProductDeformMap A B P ext.chart g.obs I J K L g.f ∧
      ∀ (i j n : ℤ) (h : i+j=n) (p q : ℕ) (hi : d+(rank A.lab : ℤ)-p=i)
        (hj : e+(rank B.lab : ℤ)-q=j) (hn : d+e+(rank P.lab : ℤ)-(p+q : ℕ)=n)
        (x : (partialCx R A I J).X i) (y : (partialCx R B K L).X j),
        pcv R P (productIndex I K) (productIndex J L) n (p+q) hn (pp R ext I J K L i j n h x y) =
          HA.shiftSign R ((d+(rank A.lab : ℤ))*j+(rank A.lab : ℤ)*e) •
            g.mul R rfl (pcv R A I J i p hi x) (pcv R B K L j q hj y) := by
  obtain ⟨Φ,ψ,hψ,hd,hΦ,hm,H⟩ := ActProd.formula_pq R A B P ext.chart ext.partialProduct
    ext.partialProduct_formula I J K L (fullSupport X) (fullSupport Y)
  unfold pp
  generalize ext.partialProduct I J K L (fullSupport X) (fullSupport Y) = f at H ⊢
  suffices ∀ hs : productSupport (fullSupport X) (fullSupport Y) = fullSupport (X × Y),
    ∃ g : crossPair A B P I J K L,
      Combines A.lab B.lab P.lab g.obs ∧
      IsProductDeformMap A B P ext.chart g.obs I J K L g.f ∧
      ∀ (i j n : ℤ) (h : i+j=n) (p q : ℕ) (hi : d+(rank A.lab : ℤ)-p=i)
        (hj : e+(rank B.lab : ℤ)-q=j) (hn : d+e+(rank P.lab : ℤ)-(p+q : ℕ)=n)
        (x : (partialCx R A I J).X i) (y : (partialCx R B K L).X j),
        pcv R P (productIndex I K) (productIndex J L) n (p+q) hn (((f ≫
          eqToHom (congrArg (partialRel P R (productIndex I K) (productIndex J L)).obj
            hs)).f n).hom (tensorIn _ _ n i j h (x ⊗ₜ[R] y))) =
          HA.shiftSign R ((d+(rank A.lab : ℤ))*j+(rank A.lab : ℤ)*e) •
            g.mul R rfl (pcv R A I J i p hi x) (pcv R B K L j q hj y) by
    exact this productSupport_fullSupport
  intro hs
  generalize productSupport (fullSupport X) (fullSupport Y) = Z at hs hψ f H ⊢
  subst Z
  let g : crossPair A B P I J K L := ⟨ψ,hψ,Φ⟩
  refine ⟨g,⟨fun x y a => hΦ.1 (x,y) a,fun x y b => hΦ.2 (x,y) b⟩,hm,?_⟩
  intro i j n hij p q hi hj hn x y
  rw [eqToHom_refl,Category.comp_id]
  have hxy := H p q (rv R _ _ i p hi.symm x) (rv R _ _ j q hj.symm y)
    n i j hi.symm hj.symm hij hn.symm
  rw [rin_rv,rin_rv] at hxy
  have hh := congrArg (fun k => HA.shiftSign R ((d+(rank A.lab : ℤ))*k+(rank A.lab : ℤ)*e)) hj
  dsimp only [rank] at hh
  rw [hh,rv_pcv,rv_pcv,rv_pcv] at hxy
  exact hxy.trans (congrArg (fun z => HA.shiftSign R ((d+(rank A.lab : ℤ))*j+(rank A.lab : ℤ)*e) • z)
    (pair_formula R g p q (pcv R A I J i p hi x) (pcv R B K L j q hj y)))
end ImplicitAtlas.Full.FA.AugmentedCoherence.ProdNatural
end
