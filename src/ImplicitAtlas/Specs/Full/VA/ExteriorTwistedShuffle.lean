import ImplicitAtlas.Impl.Full.VA.ExteriorTwistedShuffle.Basic
import ImplicitAtlas.Impl.Full.VA.ShuffleAlternatingFaces
import ImplicitAtlas.Impl.Full.VA.ShufflePairNaturality
import ImplicitAtlas.Specs.Full.VA.ExteriorDualLine
import ImplicitAtlas.Specs.Full.VA.InvariantComplex

/-!
Pardon, arXiv:1309.2370v6, (4.2.3)–(4.2.5) and (4.2.13): the twisted lattice-path product.

`adjoinRaw` multiplies a chain of an arbitrary relative pair `(Y, Z)` with a chain of the
newly added obstruction space relative to the complement of the origin, together with the
canonical product of the dual orientation lines.  It is defined on the whole tensor products,
before taking invariants.  The chain factor is `(-1)^(pq)` times `HA.relativeShuffle`, so that
the product with the left factor first obeys the standard Leibniz rule.

Here `J = univ \ upSet S univ` is the set of new labels.  Besides the pure tensor formula the
file records the Leibniz rule (including a factor of degree zero), naturality in the first
pair, equivariance for the covering group when the action on the first pair is induced by an
actual self-map of the space, and the resulting closure of invariant elements.
-/

open CategoryTheory
open scoped TensorProduct
noncomputable section
namespace ImplicitAtlas.Full.VA

set_option maxHeartbeats 4200000
set_option synthInstance.maxHeartbeats 1000000

variable {ι : Type} [DecidableEq ι] [Fintype ι]
  (L : GA.Labels.{0,0} ι) (R : Type) [CommRing R] (S : Set ι) [Fintype ↥S]
  {Y : Type} [TopologicalSpace Y] (Z : Set Y)

/-- The twisted product before taking invariants. -/
def adjoinRaw (p q : ℕ) :
    ((HA.singularPair R Z).X p ⊗[R]
        (Module.Dual R (GA.ObsLine (L.restrict S) Finset.univ R))) →ₗ[R]
      ((vectorPair R L (Finset.univ \ GA.upSet S Finset.univ : Finset ι)).X q ⊗[R]
        (Module.Dual R
          (GA.ObsLine L (Finset.univ \ GA.upSet S Finset.univ : Finset ι) R))) →ₗ[R]
      ((HA.singularPair R (HA.relativeShuffleSet Z ({0}ᶜ : Set
          (GA.E L (Finset.univ \ GA.upSet S Finset.univ : Finset ι))))).X (p+q) ⊗[R]
        (Module.Dual R (GA.ObsLine L Finset.univ R))) :=
  TwistedShuffle.tensorPair
    (((-1 : R)^(p*q)) • HA.relativeShuffle R Z ({0}ᶜ : Set
      (GA.E L (Finset.univ \ GA.upSet S Finset.univ : Finset ι))) p q)
    (adjoinDual L R S)

/-- The formula on pure tensors. -/
theorem adjoinRaw_tmul (p q : ℕ) :
    ∀ (x : (HA.singularPair R Z).X p)
      (y : (vectorPair R L (Finset.univ \ GA.upSet S Finset.univ : Finset ι)).X q)
      (u : (Module.Dual R (GA.ObsLine (L.restrict S) Finset.univ R)))
      (v : (Module.Dual R
        (GA.ObsLine L (Finset.univ \ GA.upSet S Finset.univ : Finset ι) R))),
      adjoinRaw L R S Z p q (x ⊗ₜ[R] u) (y ⊗ₜ[R] v) =
        (((-1 : R)^(p*q)) • HA.relativeShuffle R Z ({0}ᶜ : Set
            (GA.E L (Finset.univ \ GA.upSet S Finset.univ : Finset ι))) p q x y) ⊗ₜ[R]
          adjoinDual L R S u v := by
  intro x y u v
  exact TwistedShuffle.tensorPair_tmul _ _ x u y v

/-- Leibniz rule when both factors have positive degree. -/
theorem adjoinRaw_leibniz (p q : ℕ)
    (a : (HA.singularPair R Z).X (p+1) ⊗[R]
      (Module.Dual R (GA.ObsLine (L.restrict S) Finset.univ R)))
    (b : (vectorPair R L (Finset.univ \ GA.upSet S Finset.univ : Finset ι)).X (q+1) ⊗[R]
      (Module.Dual R (GA.ObsLine L (Finset.univ \ GA.upSet S Finset.univ : Finset ι) R))) :
    TensorProduct.map
        ((HA.singularPair R (HA.relativeShuffleSet Z ({0}ᶜ : Set
          (GA.E L (Finset.univ \ GA.upSet S Finset.univ : Finset ι))))).d
            (p+1+(q+1)) (p+1+q)).hom' LinearMap.id
        (adjoinRaw L R S Z (p+1) (q+1) a b) =
      TensorProduct.map
          (HA.relCast R (congrArg (HA.singularPair R (HA.relativeShuffleSet Z
            ({0}ᶜ : Set (GA.E L (Finset.univ \ GA.upSet S Finset.univ : Finset ι))))).X
            ((Nat.add_assoc p q 1).symm.trans (Nat.add_right_comm p 1 q).symm)))
          LinearMap.id
          (adjoinRaw L R S Z p (q+1)
            (TensorProduct.map ((HA.singularPair R Z).d (p+1) p).hom' LinearMap.id a) b) +
        (-1 : R)^(p+1) •
          adjoinRaw L R S Z (p+1) q a
            (TensorProduct.map
              ((vectorPair R L (Finset.univ \ GA.upSet S Finset.univ : Finset ι)).d
                (q+1) q).hom' LinearMap.id b) := by
  have h := TwistedShuffle.tensorPair_leibniz (R := R)
    (((-1 : R)^((p+1)*(q+1))) • HA.relativeShuffle R Z ({0}ᶜ : Set
      (GA.E L (Finset.univ \ GA.upSet S Finset.univ : Finset ι))) (p+1) (q+1))
    (adjoinDual L R S)
    (((-1 : R)^(p*(q+1))) • HA.relativeShuffle R Z ({0}ᶜ : Set
      (GA.E L (Finset.univ \ GA.upSet S Finset.univ : Finset ι))) p (q+1))
    (((-1 : R)^((p+1)*q)) • HA.relativeShuffle R Z ({0}ᶜ : Set
      (GA.E L (Finset.univ \ GA.upSet S Finset.univ : Finset ι))) (p+1) q)
    ((HA.singularPair R Z).d (p+1) p).hom'
    ((vectorPair R L (Finset.univ \ GA.upSet S Finset.univ : Finset ι)).d (q+1) q).hom'
    ((HA.singularPair R (HA.relativeShuffleSet Z ({0}ᶜ : Set
      (GA.E L (Finset.univ \ GA.upSet S Finset.univ : Finset ι))))).d
        (p+1+(q+1)) (p+1+q)).hom'
    (HA.relCast R (congrArg (HA.singularPair R (HA.relativeShuffleSet Z
            ({0}ᶜ : Set (GA.E L (Finset.univ \ GA.upSet S Finset.univ : Finset ι))))).X
      ((Nat.add_assoc p q 1).symm.trans (Nat.add_right_comm p 1 q).symm)))
    LinearMap.id ((-1 : R)^(p+1))
    (fun x y => (adjoin_shuffle_boundary R Z _).1 p q x y) a b
  refine h.trans ?_
  rw [TensorProduct.map_id]
  rfl

/-- Leibniz rule when the first factor has degree zero. -/
theorem adjoinRaw_leibniz_zero_left (q : ℕ)
    (a : (HA.singularPair R Z).X 0 ⊗[R]
      (Module.Dual R (GA.ObsLine (L.restrict S) Finset.univ R)))
    (b : (vectorPair R L (Finset.univ \ GA.upSet S Finset.univ : Finset ι)).X (q+1) ⊗[R]
      (Module.Dual R (GA.ObsLine L (Finset.univ \ GA.upSet S Finset.univ : Finset ι) R))) :
    TensorProduct.map
        ((HA.singularPair R (HA.relativeShuffleSet Z ({0}ᶜ : Set
          (GA.E L (Finset.univ \ GA.upSet S Finset.univ : Finset ι))))).d
            (0+(q+1)) (0+q)).hom' LinearMap.id
        (adjoinRaw L R S Z 0 (q+1) a b) =
      adjoinRaw L R S Z 0 q a
        (TensorProduct.map
          ((vectorPair R L (Finset.univ \ GA.upSet S Finset.univ : Finset ι)).d
            (q+1) q).hom' LinearMap.id b) := by
  have h := TwistedShuffle.tensorPair_map (R := R)
    (((-1 : R)^(0*(q+1))) • HA.relativeShuffle R Z ({0}ᶜ : Set
      (GA.E L (Finset.univ \ GA.upSet S Finset.univ : Finset ι))) 0 (q+1))
    (adjoinDual L R S)
    (((-1 : R)^(0*q)) • HA.relativeShuffle R Z ({0}ᶜ : Set
      (GA.E L (Finset.univ \ GA.upSet S Finset.univ : Finset ι))) 0 q)
    (adjoinDual L R S)
    LinearMap.id LinearMap.id
    ((vectorPair R L (Finset.univ \ GA.upSet S Finset.univ : Finset ι)).d (q+1) q).hom'
    LinearMap.id
    ((HA.singularPair R (HA.relativeShuffleSet Z ({0}ᶜ : Set
      (GA.E L (Finset.univ \ GA.upSet S Finset.univ : Finset ι))))).d (0+(q+1)) (0+q)).hom'
    LinearMap.id
    (fun x y => (adjoin_shuffle_boundary R Z _).2.1 q x y)
    (fun _ _ => rfl) a b
  refine h.trans ?_
  rw [TensorProduct.map_id]
  rfl

/-- Leibniz rule when the second factor has degree zero. -/
theorem adjoinRaw_leibniz_zero_right (p : ℕ)
    (a : (HA.singularPair R Z).X (p+1) ⊗[R]
      (Module.Dual R (GA.ObsLine (L.restrict S) Finset.univ R)))
    (b : (vectorPair R L (Finset.univ \ GA.upSet S Finset.univ : Finset ι)).X 0 ⊗[R]
      (Module.Dual R (GA.ObsLine L (Finset.univ \ GA.upSet S Finset.univ : Finset ι) R))) :
    TensorProduct.map
        ((HA.singularPair R (HA.relativeShuffleSet Z ({0}ᶜ : Set
          (GA.E L (Finset.univ \ GA.upSet S Finset.univ : Finset ι))))).d
            (p+1+0) p).hom' LinearMap.id
        (adjoinRaw L R S Z (p+1) 0 a b) =
      TensorProduct.map
        (HA.relCast R (congrArg (HA.singularPair R (HA.relativeShuffleSet Z
            ({0}ᶜ : Set (GA.E L (Finset.univ \ GA.upSet S Finset.univ : Finset ι))))).X
          (Nat.add_zero p))) LinearMap.id
        (adjoinRaw L R S Z p 0
          (TensorProduct.map ((HA.singularPair R Z).d (p+1) p).hom' LinearMap.id a) b) := by
  have h := TwistedShuffle.tensorPair_map (R := R)
    (((-1 : R)^((p+1)*0)) • HA.relativeShuffle R Z ({0}ᶜ : Set
      (GA.E L (Finset.univ \ GA.upSet S Finset.univ : Finset ι))) (p+1) 0)
    (adjoinDual L R S)
    ((((-1 : R)^(p*0)) • HA.relativeShuffle R Z ({0}ᶜ : Set
      (GA.E L (Finset.univ \ GA.upSet S Finset.univ : Finset ι))) p 0).compr₂
        (HA.relCast R (congrArg (HA.singularPair R (HA.relativeShuffleSet Z
            ({0}ᶜ : Set (GA.E L (Finset.univ \ GA.upSet S Finset.univ : Finset ι))))).X
          (Nat.add_zero p))))
    (adjoinDual L R S)
    ((HA.singularPair R Z).d (p+1) p).hom' LinearMap.id LinearMap.id LinearMap.id
    ((HA.singularPair R (HA.relativeShuffleSet Z ({0}ᶜ : Set
      (GA.E L (Finset.univ \ GA.upSet S Finset.univ : Finset ι))))).d (p+1+0) p).hom'
    LinearMap.id
    (fun x y => (adjoin_shuffle_boundary R Z _).2.2 p x y)
    (fun _ _ => rfl) a b
  refine h.trans ?_
  rw [TensorProduct.map_id, LinearMap.id_apply]
  have h' := TwistedShuffle.tensorPair_map (R := R)
    (((-1 : R)^(p*0)) • HA.relativeShuffle R Z ({0}ᶜ : Set
      (GA.E L (Finset.univ \ GA.upSet S Finset.univ : Finset ι))) p 0)
    (adjoinDual L R S)
    ((((-1 : R)^(p*0)) • HA.relativeShuffle R Z ({0}ᶜ : Set
      (GA.E L (Finset.univ \ GA.upSet S Finset.univ : Finset ι))) p 0).compr₂
        (HA.relCast R (congrArg (HA.singularPair R (HA.relativeShuffleSet Z
            ({0}ᶜ : Set (GA.E L (Finset.univ \ GA.upSet S Finset.univ : Finset ι))))).X
          (Nat.add_zero p))))
    (adjoinDual L R S)
    LinearMap.id LinearMap.id LinearMap.id LinearMap.id
    (HA.relCast R (congrArg (HA.singularPair R (HA.relativeShuffleSet Z
            ({0}ᶜ : Set (GA.E L (Finset.univ \ GA.upSet S Finset.univ : Finset ι))))).X
      (Nat.add_zero p)))
    LinearMap.id
    (fun _ _ => rfl) (fun _ _ => rfl)
    (TensorProduct.map ((HA.singularPair R Z).d (p+1) p).hom' LinearMap.id a) b
  rw [TensorProduct.map_id, LinearMap.id_apply, TensorProduct.map_id, LinearMap.id_apply] at h'
  exact h'.symm

/-- Naturality in the first relative pair. -/
theorem adjoinRaw_natural {Y' : Type} [TopologicalSpace Y'] (Z' : Set Y') (f : C(Y, Y'))
    (hf : Set.MapsTo f Z Z') (p q : ℕ)
    (a : (HA.singularPair R Z).X p ⊗[R]
      (Module.Dual R (GA.ObsLine (L.restrict S) Finset.univ R)))
    (b : (vectorPair R L (Finset.univ \ GA.upSet S Finset.univ : Finset ι)).X q ⊗[R]
      (Module.Dual R (GA.ObsLine L (Finset.univ \ GA.upSet S Finset.univ : Finset ι) R))) :
    TensorProduct.map
        ((HA.pairMap R _ _ (f.prodMap (ContinuousMap.id
            (GA.E L (Finset.univ \ GA.upSet S Finset.univ : Finset ι))))
          (HA.relativeShuffleSet_mapsTo (B := ({0}ᶜ : Set
              (GA.E L (Finset.univ \ GA.upSet S Finset.univ : Finset ι))))
            (B' := {0}ᶜ) f _ hf (fun _ h => h))).f (p+q)).hom' LinearMap.id
        (adjoinRaw L R S Z p q a b) =
      adjoinRaw L R S Z' p q
        (TensorProduct.map ((HA.pairMap R Z Z' f hf).f p).hom' LinearMap.id a) b := by
  have h := TwistedShuffle.tensorPair_map (R := R)
    (((-1 : R)^(p*q)) • HA.relativeShuffle R Z ({0}ᶜ : Set
      (GA.E L (Finset.univ \ GA.upSet S Finset.univ : Finset ι))) p q)
    (adjoinDual L R S)
    (((-1 : R)^(p*q)) • HA.relativeShuffle R Z' ({0}ᶜ : Set
      (GA.E L (Finset.univ \ GA.upSet S Finset.univ : Finset ι))) p q)
    (adjoinDual L R S)
    ((HA.pairMap R Z Z' f hf).f p).hom' LinearMap.id LinearMap.id LinearMap.id
    ((HA.pairMap R _ _ (f.prodMap (ContinuousMap.id
        (GA.E L (Finset.univ \ GA.upSet S Finset.univ : Finset ι))))
      (HA.relativeShuffleSet_mapsTo (B := ({0}ᶜ : Set
          (GA.E L (Finset.univ \ GA.upSet S Finset.univ : Finset ι))))
        (B' := {0}ᶜ) f _ hf (fun _ h => h))).f (p+q)).hom' LinearMap.id
    (fun x y => by
      have e := adjoin_pairMap_shuffle R Z ({0}ᶜ : Set
          (GA.E L (Finset.univ \ GA.upSet S Finset.univ : Finset ι))) Z' {0}ᶜ f
        (ContinuousMap.id _) hf (fun _ h => h) p q x y
      rw [HA.pairMap_id] at e
      rw [LinearMap.smul_apply, LinearMap.smul_apply, LinearMap.smul_apply,
        LinearMap.smul_apply, map_smul]
      exact congrArg _ e)
    (fun _ _ => rfl) a b
  rw [TensorProduct.map_id, LinearMap.id_apply] at h
  exact h

/-- Equivariance for the covering group.  The action on the first pair is induced by an actual
self-map of the space; the new coordinates and the orientation lines carry the actions of the
two parts of the group element. -/
theorem adjoinRaw_action (g : C(Y, Y)) (hg : Set.MapsTo g Z Z)
    (γ : GA.Gamma L Finset.univ) (p q : ℕ)
    (a : (HA.singularPair R Z).X p ⊗[R]
      (Module.Dual R (GA.ObsLine (L.restrict S) Finset.univ R)))
    (b : (vectorPair R L (Finset.univ \ GA.upSet S Finset.univ : Finset ι)).X q ⊗[R]
      (Module.Dual R (GA.ObsLine L (Finset.univ \ GA.upSet S Finset.univ : Finset ι) R))) :
    TensorProduct.map
        ((HA.pairMap R _ _ (g.prodMap (GA.rhoMap L
            (Finset.univ \ GA.upSet S Finset.univ : Finset ι)
            (GA.gammaCompl L (Finset.subset_univ (GA.upSet S Finset.univ)) γ)))
          (HA.relativeShuffleSet_mapsTo g _ hg (GA.rhoMap_mapsTo L _ _))).f (p+q)).hom'
        (dualObs R L Finset.univ γ) (adjoinRaw L R S Z p q a b) =
      adjoinRaw L R S Z p q
        (TensorProduct.map ((HA.pairMap R Z Z g hg).f p).hom'
          (dualObs R (L.restrict S) Finset.univ (Adjoin.oldGroup S L γ)) a)
        (diagonal R L (Finset.univ \ GA.upSet S Finset.univ : Finset ι)
          (vectorPair R L (Finset.univ \ GA.upSet S Finset.univ : Finset ι))
          (vectorAction R L (Finset.univ \ GA.upSet S Finset.univ : Finset ι)) q
          (GA.gammaCompl L (Finset.subset_univ (GA.upSet S Finset.univ)) γ) b) :=
  TwistedShuffle.tensorPair_map (R := R)
    (((-1 : R)^(p*q)) • HA.relativeShuffle R Z ({0}ᶜ : Set
      (GA.E L (Finset.univ \ GA.upSet S Finset.univ : Finset ι))) p q)
    (adjoinDual L R S)
    (((-1 : R)^(p*q)) • HA.relativeShuffle R Z ({0}ᶜ : Set
      (GA.E L (Finset.univ \ GA.upSet S Finset.univ : Finset ι))) p q)
    (adjoinDual L R S)
    _ _ _ _ _ _
    (fun x y => by
      rw [LinearMap.smul_apply, LinearMap.smul_apply, LinearMap.smul_apply,
        LinearMap.smul_apply, map_smul]
      exact congrArg _ (adjoin_pairMap_shuffle R Z _ Z _ g _ hg
        (GA.rhoMap_mapsTo L _ _) p q x y))
    (fun u v => adjoinDual_action L R S γ u v) a b

/-- Products of invariant elements are invariant.  The hypotheses are about the whole tensor
elements, which need not be sums of invariant pure tensors. -/
theorem adjoinRaw_invariant (g : C(Y, Y)) (hg : Set.MapsTo g Z Z)
    (γ : GA.Gamma L Finset.univ) (p q : ℕ)
    (a : (HA.singularPair R Z).X p ⊗[R]
      (Module.Dual R (GA.ObsLine (L.restrict S) Finset.univ R)))
    (b : (vectorPair R L (Finset.univ \ GA.upSet S Finset.univ : Finset ι)).X q ⊗[R]
      (Module.Dual R (GA.ObsLine L (Finset.univ \ GA.upSet S Finset.univ : Finset ι) R)))
    (ha : TensorProduct.map ((HA.pairMap R Z Z g hg).f p).hom'
      (dualObs R (L.restrict S) Finset.univ (Adjoin.oldGroup S L γ)) a = a)
    (hb : diagonal R L (Finset.univ \ GA.upSet S Finset.univ : Finset ι)
      (vectorPair R L (Finset.univ \ GA.upSet S Finset.univ : Finset ι))
      (vectorAction R L (Finset.univ \ GA.upSet S Finset.univ : Finset ι)) q
      (GA.gammaCompl L (Finset.subset_univ (GA.upSet S Finset.univ)) γ) b = b) :
    TensorProduct.map
        ((HA.pairMap R _ _ (g.prodMap (GA.rhoMap L
            (Finset.univ \ GA.upSet S Finset.univ : Finset ι)
            (GA.gammaCompl L (Finset.subset_univ (GA.upSet S Finset.univ)) γ)))
          (HA.relativeShuffleSet_mapsTo g _ hg (GA.rhoMap_mapsTo L _ _))).f (p+q)).hom'
        (dualObs R L Finset.univ γ) (adjoinRaw L R S Z p q a b) =
      adjoinRaw L R S Z p q a b := by
  rw [adjoinRaw_action L R S Z g hg γ p q a b, ha, hb]

end ImplicitAtlas.Full.VA

end
