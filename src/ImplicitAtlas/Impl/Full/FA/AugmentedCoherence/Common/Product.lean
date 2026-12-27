import ImplicitAtlas.Impl.Full.FA.AugmentedCoherence.Common.Ext

/-!
Multiplication by a top cycle of the added obstruction spaces (Pardon 4.2.4, (4.2.7)) is the
exterior product with that cycle, in every degree.
-/

open CategoryTheory
open scoped TensorProduct
noncomputable section
namespace ImplicitAtlas.Full.FA.AugmentedCoherence
open ImplicitAtlas.Full.HA
open ImplicitAtlas.Full.VA
open ImplicitAtlas.Full.VA.ExteriorDual
open ImplicitAtlas.Full.FA.CycleProduct
open ImplicitAtlas.Full.FA.AugmentedFlow

set_option maxHeartbeats 4000000
set_option synthInstance.maxHeartbeats 1000000

variable (R : Type) [CommRing R]

theorem IsExt.cast_degree {ι κ : Type} [DecidableEq ι] [DecidableEq κ]
    {L : GA.Labels.{0, 0} ι} {I : Finset ι} {M : GA.Labels.{0, 0} κ} {K : Finset κ}
    {f : vectorMinus R L I ⟶ vectorMinus R M K} {F : Type} [NormedAddCommGroup F]
    [NormedSpace ℝ F] [FiniteDimensional ℝ F] {Φ : (GA.E L I × F) ≃L[ℝ] GA.E M K} {q q' : ℕ}
    {hq : Module.finrank ℝ F = q} {w : Top R F q} (hf : IsExt R f Φ q hq w) (e : q = q') :
    IsExt R f Φ q' (hq.trans e) (castTop R e w) := by
  subst e
  exact hf

theorem isExt_product {ι : Type} [DecidableEq ι] [Fintype ι] (L : GA.Labels.{0, 0} ι)
    (S : Set ι) [Fintype ↥S]
    (z : (vectorMinus R L (Finset.univ \ GA.upSet S Finset.univ : Finset ι)).X 0)
    (hz : ((vectorMinus R L (Finset.univ \ GA.upSet S Finset.univ : Finset ι)).d 0 1).hom z = 0) :
    IsExt R (tensorCycle (vectorMinus R (L.restrict S) Finset.univ) _ z hz ≫ vectorProduct R L S)
      (adjoinEquiv L S) (GA.dimE L (Finset.univ \ GA.upSet S Finset.univ : Finset ι))
      (finrank_obstruction _ _) (topVal R L _ z) := by
  intro n p p' h h' hp hd x
  subst hp
  set a := (HA.regradeIso R (GA.dimE (L.restrict S) Finset.univ : ℤ)
    (vectorChains R (L.restrict S) Finset.univ) p).hom
      (HA.castX (vectorMinus R (L.restrict S) Finset.univ) h.symm x) with ha
  set b := topEquiv R (vectorChains R L (Finset.univ \ GA.upSet S Finset.univ : Finset ι))
    (GA.dimE L (Finset.univ \ GA.upSet S Finset.univ : Finset ι)) z with hb
  have hx : HA.castX (vectorMinus R (L.restrict S) Finset.univ) h.symm x =
      (HA.regradeIso R (GA.dimE (L.restrict S) Finset.univ : ℤ)
        (vectorChains R (L.restrict S) Finset.univ) p).inv a :=
    (Iso.hom_inv_id_apply (HA.regradeIso R (GA.dimE (L.restrict S) Finset.univ : ℤ)
      (vectorChains R (L.restrict S) Finset.univ) p) _).symm
  have hy : HA.castX (vectorMinus R L (Finset.univ \ GA.upSet S Finset.univ : Finset ι))
      (show (0 : ℤ) = (GA.dimE L (Finset.univ \ GA.upSet S Finset.univ : Finset ι) : ℤ) -
        (GA.dimE L (Finset.univ \ GA.upSet S Finset.univ : Finset ι) : ℤ) from (sub_self _).symm)
      z =
      (HA.regradeIso R (GA.dimE L (Finset.univ \ GA.upSet S Finset.univ : Finset ι) : ℤ)
        (vectorChains R L (Finset.univ \ GA.upSet S Finset.univ : Finset ι))
        (GA.dimE L (Finset.univ \ GA.upSet S Finset.univ : Finset ι))).inv b :=
    (Iso.hom_inv_id_apply (HA.regradeIso R
      (GA.dimE L (Finset.univ \ GA.upSet S Finset.univ : Finset ι) : ℤ)
      (vectorChains R L (Finset.univ \ GA.upSet S Finset.univ : Finset ι))
      (GA.dimE L (Finset.univ \ GA.upSet S Finset.univ : Finset ι))) _).symm
  have hc := tensorIn_castX R _ _ _ (vectorProduct R L S) (n := n) (i := n) (j := 0)
    h.symm
    (show (0 : ℤ) = (GA.dimE L (Finset.univ \ GA.upSet S Finset.univ : Finset ι) : ℤ) -
      (GA.dimE L (Finset.univ \ GA.upSet S Finset.univ : Finset ι) : ℤ) from (sub_self _).symm)
    h'.symm (add_zero n) (by omega) x z
  rw [hx, hy] at hc
  have hP := DeformationProduct.productMap_component R L S
    ({0}ᶜ : Set (GA.E (L.restrict S) Finset.univ))
    (fun γ => GA.rhoMap (L.restrict S) Finset.univ γ)
    (fun γ => GA.rhoMap_mapsTo (L.restrict S) Finset.univ γ)
    ({0}ᶜ : Set (GA.E L Finset.univ))
    (fun γ => GA.rhoMap L Finset.univ γ) (fun γ => GA.rhoMap_mapsTo L Finset.univ γ)
    ⟨adjoinEquiv L S, (adjoinEquiv L S).continuous⟩
    (ExteriorDual.prod_mapsTo (adjoinEquiv L S))
    (fun γ y v => Adjoin.vec_action S L y v γ) (GA.dimE (L.restrict S) Finset.univ : ℤ)
    (GA.dimE L (Finset.univ \ GA.upSet S Finset.univ : Finset ι) : ℤ)
    (GA.dimE L Finset.univ : ℤ) (by exact_mod_cast (adjoin_dimE L S).symm)
    p (GA.dimE L (Finset.univ \ GA.upSet S Finset.univ : Finset ι)) a b
  have hsign : HA.shiftSign R ((GA.dimE (L.restrict S) Finset.univ : ℤ) *
      ((GA.dimE L (Finset.univ \ GA.upSet S Finset.univ : Finset ι) : ℤ) -
        (GA.dimE L (Finset.univ \ GA.upSet S Finset.univ : Finset ι) : ℤ))) = 1 := by
    rw [sub_self, mul_zero]
    rfl
  rw [hsign, one_smul] at hP
  change fixedVal R L Finset.univ (vectorPair R L Finset.univ) (vectorAction R L Finset.univ)
    (p + GA.dimE L (Finset.univ \ GA.upSet S Finset.univ : Finset ι))
    ((HA.regradeIso R (GA.dimE L Finset.univ : ℤ) (vectorChains R L Finset.univ)
      (p + GA.dimE L (Finset.univ \ GA.upSet S Finset.univ : Finset ι))).hom
      (HA.castX (vectorMinus R L Finset.univ) h'.symm
        (((vectorProduct R L S).f n).hom (HA.tensorIn _ _ n n 0 (add_zero n) (x ⊗ₜ[R] z))))) = _
  rw [hc]
  refine hP.trans ?_
  change DeformationProduct.rawPair R L S _ _ _ _ p
      (GA.dimE L (Finset.univ \ GA.upSet S Finset.univ : Finset ι))
      (cv R (L.restrict S) Finset.univ n p h x)
      (topVal R L (Finset.univ \ GA.upSet S Finset.univ : Finset ι) z) =
    tprod R (adjoinEquiv L S) _ _ _ _ (cv R (L.restrict S) Finset.univ n p h x)
      (topVal R L (Finset.univ \ GA.upSet S Finset.univ : Finset ι) z)
  generalize cv R (L.restrict S) Finset.univ n p h x = u
  generalize topVal R L (Finset.univ \ GA.upSet S Finset.univ : Finset ι) z = v
  induction u using TensorProduct.induction_on with
  | zero => simp only [map_zero, LinearMap.zero_apply]
  | add p q hp hq => simp only [map_add, LinearMap.add_apply, hp, hq]
  | tmul c φ =>
    induction v using TensorProduct.induction_on with
    | zero => simp only [map_zero]
    | add p q hp hq => simp only [map_add, hp, hq]
    | tmul d ψ => rfl

end ImplicitAtlas.Full.FA.AugmentedCoherence
