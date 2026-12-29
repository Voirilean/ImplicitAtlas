import ImplicitAtlas.Impl.Full.FA.AugmentedCoherence.Prod.Natural.RawCross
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

variable {A : GA.Atlas X ι d} {B : GA.Atlas Y κ e}
  {P : GA.Atlas (X × Y) (ι ⊕ κ) (d+e)}
  {hA : GA.UnitsAt A.lab R} {hB : GA.UnitsAt B.lab R} {hP : GA.UnitsAt P.lab R}
  (ext : RelativeExteriorProduct A B P hA hB hP)

def AtSupport (I J : Finset ι) (K L : Finset κ)
    (Z : KSet (X × Y)) (f : HA.tensorCx (partialCx R A I J) (partialCx R B K L) ⟶
      (partialRel P R (productIndex I K) (productIndex J L)).obj Z) : Prop :=
    ∃ (Φ : (GA.E A.lab Finset.univ × GA.E B.lab Finset.univ) ≃L[ℝ] GA.E P.lab Finset.univ)
      (ψ : C(↥(deform A I J) × ↥(deform B K L),
        ↥(deform P (productIndex I K) (productIndex J L))))
      (hψ : Set.MapsTo ψ
        (relativeShuffleSet (supp A I J (fullSupport X))ᶜ (supp B K L (fullSupport Y))ᶜ)
        (supp P (productIndex I K) (productIndex J L) Z)ᶜ)
      (hdim : GA.dimE A.lab Finset.univ + GA.dimE B.lab Finset.univ = GA.dimE P.lab Finset.univ),
      IsProductObsEquiv Φ ∧ IsProductDeformMap A B P ext.chart Φ I J K L ψ ∧
      ∀ (p q : ℕ) (x : (twistedChains A R I J (fullSupport X)).X p) (y : (twistedChains B R K L (fullSupport Y)).X q)
        (D i j : ℤ) (hi : i = d + (GA.dimE A.lab Finset.univ : ℤ) - (p : ℤ))
        (hj : j = e + (GA.dimE B.lab Finset.univ : ℤ) - (q : ℤ)) (hij : i + j = D)
        (hD : D = d + e + (GA.dimE P.lab Finset.univ : ℤ) - ((p + q : ℕ) : ℤ)),
        fixedVal R P.lab Finset.univ _ _ (p + q)
          (rv R (d + e + (GA.dimE P.lab Finset.univ : ℤ))
            (twistedChains P R (productIndex I K) (productIndex J L) Z)
            D (p + q) hD
            ((f).f D
              (HA.tensorIn ((partialRel A R I J).obj (fullSupport X)) ((partialRel B R K L).obj (fullSupport Y)) D i j hij
                (rin R (d + (GA.dimE A.lab Finset.univ : ℤ)) (twistedChains A R I J (fullSupport X)) i p hi x
                  ⊗ₜ[R]
                 rin R (e + (GA.dimE B.lab Finset.univ : ℤ)) (twistedChains B R K L (fullSupport Y)) j q hj y)))) =
        HA.shiftSign R ((d + (GA.dimE A.lab Finset.univ : ℤ)) *
              (e + (GA.dimE B.lab Finset.univ : ℤ) - (q : ℤ)) +
            (GA.dimE A.lab Finset.univ : ℤ) * e) •
          TensorProduct.map (((pairMap R _ _ ψ hψ).f (p + q)).hom') LinearMap.id
            (TwistedShuffle.tensorPair
              (relativeShuffle R (supp A I J (fullSupport X))ᶜ (supp B K L (fullSupport Y))ᶜ p q)
              (ExteriorDual.prodDual R Φ (GA.dimE A.lab Finset.univ) (GA.dimE B.lab Finset.univ)
                (GA.dimE P.lab Finset.univ) hdim (finrank_obstruction _ _) (finrank_obstruction _ _))
              (fixedVal R A.lab Finset.univ _ _ p x) (fixedVal R B.lab Finset.univ _ _ q y))

theorem to_full (I J : Finset ι) (K L : Finset κ)
    (Z : KSet (X × Y)) (f : HA.tensorCx (partialCx R A I J) (partialCx R B K L) ⟶
      (partialRel P R (productIndex I K) (productIndex J L)).obj Z)
    (hs : Z = fullSupport (X × Y)) (hf : AtSupport R ext I J K L Z f) :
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
            g.mul R rfl (pcv R A I J i p hi x) (pcv R B K L j q hj y) := by
  subst Z
  obtain ⟨Φ,ψ,hψ,hd,hΦ,hm,H⟩ := hf
  let g : crossPair A B P I J K L := ⟨ψ,hψ,Φ⟩
  refine ⟨g,⟨fun x y a => hΦ.1 (x,y) a,fun x y b => hΦ.2 (x,y) b⟩,hm,?_⟩
  intro i j n hij p q hi hj hn x y
  rw [eqToHom_refl,Category.comp_id]
  have hxy := H p q (rv R _ _ i p hi.symm x) (rv R _ _ j q hj.symm y)
    n i j hi.symm hj.symm hij hn.symm
  rw [rin_rv,rin_rv] at hxy
  rw [rv_pcv,rv_pcv,rv_pcv] at hxy
  have hs : HA.shiftSign R ((d+(rank A.lab : ℤ))*j+(rank A.lab : ℤ)*e) =
      HA.shiftSign R ((d+(rank A.lab : ℤ))*(e+(rank B.lab : ℤ)-q)+(rank A.lab : ℤ)*e) :=
    congrArg (fun k => HA.shiftSign R ((d+(rank A.lab : ℤ))*k+(rank A.lab : ℤ)*e)) hj.symm
  rw [hs]
  exact hxy.trans (congrArg (fun z => HA.shiftSign R ((d+(rank A.lab : ℤ))*
    (e+(rank B.lab : ℤ)-q)+(rank A.lab : ℤ)*e) • z)
    (pair_formula R g p q (pcv R A I J i p hi x) (pcv R B K L j q hj y)))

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
  exact to_full R ext I J K L _ _ productSupport_fullSupport
    (ActProd.formula_pq R A B P ext.chart ext.partialProduct
      ext.partialProduct_formula I J K L (fullSupport X) (fullSupport Y))
end ImplicitAtlas.Full.FA.AugmentedCoherence.ProdNatural
end
