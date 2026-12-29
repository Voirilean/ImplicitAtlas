import ImplicitAtlas.Impl.Full.FA.AugmentedCoherence.Prod.Natural.Support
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

theorem cross_eval (I J : Finset ι) (K L : Finset κ) :
    ∃ g : crossPair A B P I J K L,
      Combines A.lab B.lab P.lab g.obs ∧
      IsProductDeformMap A B P ext.chart g.obs I J K L g.f ∧
      ∀ (i j n : ℤ) (h : i+j=n) (p q : ℕ) (hi : d+(rank A.lab : ℤ)-p=i)
        (hj : e+(rank B.lab : ℤ)-q=j) (hn : d+e+(rank P.lab : ℤ)-(p+q : ℕ)=n)
        (x : (partialCx R A I J).X i) (y : (partialCx R B K L).X j),
        fixedVal R P.lab Finset.univ _ _ (p+q)
          (rv R (d+e+(rank P.lab:ℤ))
            (twistedChains P R (productIndex I K) (productIndex J L) (fullSupport (X × Y)))
            n (p+q) hn.symm (pp R ext I J K L i j n h x y)) =
        HA.shiftSign R ((d + (GA.dimE A.lab Finset.univ : ℤ)) *
              (e + (GA.dimE B.lab Finset.univ : ℤ) - (q : ℤ)) +
            (GA.dimE A.lab Finset.univ : ℤ) * e) •
          TensorProduct.map (((pairMap R _ _ g.f g.hf).f (p + q)).hom') LinearMap.id
            (TwistedShuffle.tensorPair
              (relativeShuffle R (supp A I J (fullSupport X))ᶜ (supp B K L (fullSupport Y))ᶜ p q)
              (ExteriorDual.prodDual R g.obs (GA.dimE A.lab Finset.univ) (GA.dimE B.lab Finset.univ)
                (GA.dimE P.lab Finset.univ) g.dim (finrank_obstruction _ _) (finrank_obstruction _ _))
              (fixedVal R A.lab Finset.univ _ _ p
                (rv R (d+(rank A.lab:ℤ)) (twistedChains A R I J (fullSupport X)) i p hi.symm x))
              (fixedVal R B.lab Finset.univ _ _ q
                (rv R (e+(rank B.lab:ℤ)) (twistedChains B R K L (fullSupport Y)) j q hj.symm y))) := by
  obtain ⟨Φ,ψ,hψ,hd,hΦ,hm,H⟩ := at_full R ext I J K L
  let g : crossPair A B P I J K L := ⟨ψ,hψ,Φ⟩
  refine ⟨g,⟨fun x y a => hΦ.1 (x,y) a,fun x y b => hΦ.2 (x,y) b⟩,hm,?_⟩
  intro i j n hij p q hi hj hn x y
  have hxy := H p q
    (rv R (d+(rank A.lab:ℤ)) (twistedChains A R I J (fullSupport X)) i p hi.symm x)
    (rv R (e+(rank B.lab:ℤ)) (twistedChains B R K L (fullSupport Y)) j q hj.symm y)
    n i j hi.symm hj.symm hij hn.symm
  rw [rin_rv,rin_rv] at hxy
  exact hxy
end ImplicitAtlas.Full.FA.AugmentedCoherence.ProdNatural
end
