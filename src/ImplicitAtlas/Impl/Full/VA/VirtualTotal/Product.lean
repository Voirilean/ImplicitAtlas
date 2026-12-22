import Mathlib
import ImplicitAtlas.Specs.Full.VA.TwistedPartial
import ImplicitAtlas.Specs.Full.VA.ExteriorDeformationProduct
import ImplicitAtlas.Specs.Full.VA.ExteriorDualLine

/-! The Eilenberg–Zilber product of the obstruction chains and its compatibility with
enlargement and the obstruction pushforward (Pardon (4.2.7), (4.2.13), (4.2.14)). -/
open CategoryTheory
open scoped TensorProduct
noncomputable section
namespace ImplicitAtlas.Full.VA
set_option maxHeartbeats 2200000
set_option synthInstance.maxHeartbeats 1000000

section Product
variable (R : Type) [CommRing R] {ι : Type} [DecidableEq ι] [Fintype ι]
  (L : GA.Labels.{0,0} ι) (S : Set ι) [Fintype ↥S]

/-- The product of the twisted chains of the old and of the new obstruction coordinates,
in arbitrary reverse gradings. -/
def adjoinVectorAt (m n k : ℤ) (hk : k = m + n) :
    HA.tensorCx
        ((HA.regradeFunctor R m).obj (vectorChains R (L.restrict S) Finset.univ))
        ((HA.regradeFunctor R n).obj
          (vectorChains R L (Finset.univ \ GA.upSet S Finset.univ : Finset ι))) ⟶
      (HA.regradeFunctor R k).obj (vectorChains R L Finset.univ) :=
  DeformationProduct.productMap R L S ({0}ᶜ : Set (GA.E (L.restrict S) Finset.univ))
    (fun γ => GA.rhoMap (L.restrict S) Finset.univ γ)
    (fun γ => GA.rhoMap_mapsTo (L.restrict S) Finset.univ γ)
    ({0}ᶜ : Set (GA.E L Finset.univ))
    (fun γ => GA.rhoMap L Finset.univ γ) (fun γ => GA.rhoMap_mapsTo L Finset.univ γ)
    ⟨adjoinEquiv L S, (adjoinEquiv L S).continuous⟩
    (ExteriorDual.prod_mapsTo (adjoinEquiv L S))
    (fun γ y v => Adjoin.vec_action S L y v γ) m n k hk

/-- The Eilenberg–Zilber product `C(E_old) ⊗ C(E_new) → C(E)` in the gradings of (4.2.7). -/
def vectorProduct :
    HA.tensorCx (vectorMinus R (L.restrict S) Finset.univ)
        (vectorMinus R L (Finset.univ \ GA.upSet S Finset.univ : Finset ι)) ⟶
      vectorMinus R L Finset.univ :=
  adjoinVectorAt R L S (GA.dimE (L.restrict S) Finset.univ : ℤ)
    (GA.dimE L (Finset.univ \ GA.upSet S Finset.univ : Finset ι) : ℤ)
    (GA.dimE L Finset.univ : ℤ) (by exact_mod_cast (adjoin_dimE L S).symm)

/-- Shifting the first factor by `d` changes the product by the Koszul sign. -/
theorem adjoinVectorAt_shift (d : ℤ)
    (hk : (d + (GA.dimE L Finset.univ : ℤ)) =
      (d + (GA.dimE (L.restrict S) Finset.univ : ℤ)) +
        (GA.dimE L (Finset.univ \ GA.upSet S Finset.univ : Finset ι) : ℤ))
    (hk' : (GA.dimE L Finset.univ : ℤ) =
      (GA.dimE (L.restrict S) Finset.univ : ℤ) +
        (GA.dimE L (Finset.univ \ GA.upSet S Finset.univ : Finset ι) : ℤ))
    (p q : ℕ) (x : (vectorChains R (L.restrict S) Finset.univ).X p)
    (y : (vectorChains R L (Finset.univ \ GA.upSet S Finset.univ : Finset ι)).X q) :
    (HA.regradeIso R (d + (GA.dimE L Finset.univ : ℤ))
        (vectorChains R L Finset.univ) (p+q)).hom
      (((adjoinVectorAt R L S _ _ _ hk).f
          (d + (GA.dimE L Finset.univ : ℤ) - ((p+q : ℕ) : ℤ))).hom
        (HA.tensorIn
          ((HA.regradeFunctor R (d + (GA.dimE (L.restrict S) Finset.univ : ℤ))).obj
            (vectorChains R (L.restrict S) Finset.univ))
          ((HA.regradeFunctor R
              (GA.dimE L (Finset.univ \ GA.upSet S Finset.univ : Finset ι) : ℤ)).obj
            (vectorChains R L (Finset.univ \ GA.upSet S Finset.univ : Finset ι)))
          (d + (GA.dimE L Finset.univ : ℤ) - ((p+q : ℕ) : ℤ))
          (d + (GA.dimE (L.restrict S) Finset.univ : ℤ) - (p : ℤ))
          ((GA.dimE L (Finset.univ \ GA.upSet S Finset.univ : Finset ι) : ℤ) - (q : ℤ))
          (by omega)
          ((HA.regradeIso R (d + (GA.dimE (L.restrict S) Finset.univ : ℤ))
              (vectorChains R (L.restrict S) Finset.univ) p).inv x ⊗ₜ[R]
            (HA.regradeIso R
              (GA.dimE L (Finset.univ \ GA.upSet S Finset.univ : Finset ι) : ℤ)
              (vectorChains R L (Finset.univ \ GA.upSet S Finset.univ : Finset ι)) q).inv
              y))) =
    HA.shiftSign R (d *
        ((GA.dimE L (Finset.univ \ GA.upSet S Finset.univ : Finset ι) : ℤ) - (q : ℤ))) •
      (HA.regradeIso R (GA.dimE L Finset.univ : ℤ) (vectorChains R L Finset.univ)
          (p+q)).hom
        (((vectorProduct R L S).f
            ((GA.dimE L Finset.univ : ℤ) - ((p+q : ℕ) : ℤ))).hom
          (HA.tensorIn (vectorMinus R (L.restrict S) Finset.univ)
            (vectorMinus R L (Finset.univ \ GA.upSet S Finset.univ : Finset ι))
            ((GA.dimE L Finset.univ : ℤ) - ((p+q : ℕ) : ℤ))
            ((GA.dimE (L.restrict S) Finset.univ : ℤ) - (p : ℤ))
            ((GA.dimE L (Finset.univ \ GA.upSet S Finset.univ : Finset ι) : ℤ) - (q : ℤ))
            (by omega)
            ((HA.regradeIso R (GA.dimE (L.restrict S) Finset.univ : ℤ)
                (vectorChains R (L.restrict S) Finset.univ) p).inv x ⊗ₜ[R]
              (HA.regradeIso R
                (GA.dimE L (Finset.univ \ GA.upSet S Finset.univ : Finset ι) : ℤ)
                (vectorChains R L (Finset.univ \ GA.upSet S Finset.univ : Finset ι))
                q).inv y))) := by
  have sign : ∀ a b : ℤ, HA.shiftSign R (a + b) = HA.shiftSign R a * HA.shiftSign R b := by
    intro a b
    have par : ∀ z : ℤ, HA.parityOf z = (z : ZMod 2) := fun _ => rfl
    unfold HA.shiftSign
    simp only [par, Int.cast_add]
    have two : ∀ z : ZMod 2, z = 0 ∨ z = 1 := by decide
    have h11 : (1 : ZMod 2) + 1 = 0 := by decide
    have h10 : ¬ ((1 : ZMod 2) = 0) := by decide
    rcases two (a : ZMod 2) with ha | ha <;> rcases two (b : ZMod 2) with hb | hb <;>
      simp [ha, hb, h11, h10]
  apply fixedVal_injective R L Finset.univ (vectorPair R L Finset.univ)
    (vectorAction R L Finset.univ) (p+q)
  rw [map_smul]
  refine (DeformationProduct.productMap_component R L S _ _ _ _ _ _ _ _ _ _ _ _ hk
    p q x y).trans ?_
  refine Eq.trans ?_ (congrArg (fun w => HA.shiftSign R (d *
      ((GA.dimE L (Finset.univ \ GA.upSet S Finset.univ : Finset ι) : ℤ) - (q : ℤ))) • w)
    (DeformationProduct.productMap_component R L S _ _ _ _ _ _ _ _ _ _ _ _ hk'
      p q x y).symm)
  refine Eq.trans ?_ (smul_smul _ _ _).symm
  rw [← sign, ← add_mul]

/-- Product of representatives of the obstruction chains. -/
def vectorChainProduct (p q : ℕ) (x : (vectorChains R (L.restrict S) Finset.univ).X p)
    (y : (vectorChains R L (Finset.univ \ GA.upSet S Finset.univ : Finset ι)).X q) :
    (vectorChains R L Finset.univ).X (p+q) :=
  (HA.regradeIso R (GA.dimE L Finset.univ : ℤ) (vectorChains R L Finset.univ) (p+q)).hom
    (((vectorProduct R L S).f ((GA.dimE L Finset.univ : ℤ) - ((p+q : ℕ) : ℤ))).hom
      (HA.tensorIn (vectorMinus R (L.restrict S) Finset.univ)
        (vectorMinus R L (Finset.univ \ GA.upSet S Finset.univ : Finset ι))
        ((GA.dimE L Finset.univ : ℤ) - ((p+q : ℕ) : ℤ))
        ((GA.dimE (L.restrict S) Finset.univ : ℤ) - (p : ℤ))
        ((GA.dimE L (Finset.univ \ GA.upSet S Finset.univ : Finset ι) : ℤ) - (q : ℤ))
        (by have := adjoin_dimE L S; omega)
        ((HA.regradeIso R (GA.dimE (L.restrict S) Finset.univ : ℤ)
            (vectorChains R (L.restrict S) Finset.univ) p).inv x ⊗ₜ[R]
          (HA.regradeIso R
            (GA.dimE L (Finset.univ \ GA.upSet S Finset.univ : Finset ι) : ℤ)
            (vectorChains R L (Finset.univ \ GA.upSet S Finset.univ : Finset ι)) q).inv y)))

end Product

section Push
variable {X : Type} [TopologicalSpace X] [CompactSpace X] [T2Space X]
  {ι : Type} [DecidableEq ι] [Fintype ι] {d : ℤ}
  (A : GA.Atlas X ι d) (R : Type) [CommRing R]
  (S : Set ι) [Fintype ↥S] (g : GA.RestrictionValid A S)

/-- On every interval the enlargement (4.2.13) commutes with the obstruction pushforward
(4.2.7), in the gradings of the partial cochains. -/
theorem adjoinRel_partialPush (I J : Finset ↥S) (e : I ⊆ J)
    (hk : (d + (GA.dimE A.lab Finset.univ : ℤ)) =
      (d + (GA.dimE (A.restrict S g).lab Finset.univ : ℤ)) +
        (GA.dimE A.lab (Finset.univ \ GA.upSet S Finset.univ : Finset ι) : ℤ)) :
    adjoinRel A R S g I J e (fullSupport X) ≫
        partialPushUnshifted A R (GA.upSet S I) (GA.upSet S J) =
      HA.tensorMap (partialPushUnshifted (A.restrict S g) R I J)
          (𝟙 (vectorMinus R A.lab (Finset.univ \ GA.upSet S Finset.univ : Finset ι))) ≫
        adjoinVectorAt R A.lab S (d + (GA.dimE (A.restrict S g).lab Finset.univ : ℤ))
          (GA.dimE A.lab (Finset.univ \ GA.upSet S Finset.univ : Finset ι) : ℤ)
          (d + (GA.dimE A.lab Finset.univ : ℤ)) hk := by
  have key := DeformationProduct.productMap_natural R A.lab S
    (supp (A.restrict S g) I J (fullSupport X))ᶜ
    (adjoinOldAct A S g I J) (adjoinOldAct_mapsTo A S g I J (fullSupport X))
    (supp A (GA.upSet S I) (GA.upSet S J) (fullSupport X))ᶜ
    (adjoinNewAct A S I J) (adjoinNewAct_mapsTo A S I J (fullSupport X))
    (extendDeformation A S g I J e) (extendDeformation_mapsTo A S g I J e (fullSupport X))
    (fun γ p v => extendDeformation_equivariant A S g I J e p v γ)
    ({0}ᶜ : Set (GA.E (A.lab.restrict S) Finset.univ))
    (fun γ => GA.rhoMap (A.lab.restrict S) Finset.univ γ)
    (fun γ => GA.rhoMap_mapsTo (A.lab.restrict S) Finset.univ γ)
    ({0}ᶜ : Set (GA.E A.lab Finset.univ))
    (fun γ => GA.rhoMap A.lab Finset.univ γ) (fun γ => GA.rhoMap_mapsTo A.lab Finset.univ γ)
    ⟨adjoinEquiv A.lab S, (adjoinEquiv A.lab S).continuous⟩
    (ExteriorDual.prod_mapsTo (adjoinEquiv A.lab S))
    (fun γ y v => Adjoin.vec_action S A.lab y v γ)
    (d + (GA.dimE (A.restrict S g).lab Finset.univ : ℤ))
    (GA.dimE A.lab (Finset.univ \ GA.upSet S Finset.univ : Finset ι) : ℤ)
    (d + (GA.dimE A.lab Finset.univ : ℤ)) hk
    (obstructionProj (A.restrict S g) I J) (obstructionProj_mapsTo (A.restrict S g) I J)
    (obstructionProj A (GA.upSet S I) (GA.upSet S J))
    (obstructionProj_mapsTo A (GA.upSet S I) (GA.upSet S J))
    (fun _ _ => rfl)
    (twistedObstruction (A.restrict S g) R I J)
    (twistedObstruction A R (GA.upSet S I) (GA.upSet S J))
    (fun _ _ => rfl) (fun _ _ => rfl)
  rw [CategoryTheory.Functor.map_id] at key
  exact key

end Push

end ImplicitAtlas.Full.VA
end
