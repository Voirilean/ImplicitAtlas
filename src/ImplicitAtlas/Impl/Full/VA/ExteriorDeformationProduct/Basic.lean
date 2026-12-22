import ImplicitAtlas.Specs.Full.VA.ExteriorTwistedShuffle
import ImplicitAtlas.Specs.Full.VA.VectorFundamental
import ImplicitAtlas.Impl.Full.VA.RelativePartial.Basic
import ImplicitAtlas.Impl.Full.VA.RegradedExteriorProduct

/-!
Pardon, arXiv:1309.2370v6, (4.2.3)–(4.2.5) and (4.2.13): the exterior product on invariant
twisted chains, for an arbitrary relative pair with a group action and an equivariant map
of pairs from its product with the new obstruction coordinates.

The pairing on invariant chains is the twisted lattice-path product followed by the push
forward; its Leibniz rule gives a chain map from the tensor product of the reverse-graded
complexes.  The same construction serves the interior and the atlas boundary.
-/

open CategoryTheory
open scoped TensorProduct
noncomputable section
namespace ImplicitAtlas.Full.VA.DeformationProduct
open ImplicitAtlas.Full.VA.RegradedPairing

set_option maxHeartbeats 4200000
set_option synthInstance.maxHeartbeats 1000000

variable (R : Type) [CommRing R]

section Cast

theorem fixedVal_relCast {κ : Type} (K : GA.Labels.{0,0} κ) (I : Finset κ)
    (C : ChainComplex (ModuleCat.{0} R) ℕ) (ρ : GA.Gamma K I → (C ⟶ C)) {m n : ℕ} (e : m = n)
    (z : (fixedChains R K I C ρ).X m) :
    fixedVal R K I C ρ n (HA.relCast R (congrArg (fixedChains R K I C ρ).X e) z) =
      TensorProduct.map (HA.relCast R (congrArg C.X e)) LinearMap.id
        (fixedVal R K I C ρ m z) := by
  subst e
  have h : HA.relCast R (congrArg C.X (rfl : m = m)) = LinearMap.id := rfl
  rw [h, TensorProduct.map_id]
  rfl

theorem map_relCast {A B : ChainComplex (ModuleCat.{0} R) ℕ} (F : A ⟶ B)
    {V : Type} [AddCommGroup V] [Module R V] {m n : ℕ} (e : m = n) (a : A.X m ⊗[R] V) :
    TensorProduct.map (F.f n).hom' LinearMap.id
        (TensorProduct.map (HA.relCast R (congrArg A.X e)) LinearMap.id a) =
      TensorProduct.map (HA.relCast R (congrArg B.X e)) LinearMap.id
        (TensorProduct.map (F.f m).hom' LinearMap.id a) := by
  subst e
  have h₁ : HA.relCast R (congrArg A.X (rfl : m = m)) = LinearMap.id := rfl
  have h₂ : HA.relCast R (congrArg B.X (rfl : m = m)) = LinearMap.id := rfl
  rw [h₁, h₂, TensorProduct.map_id, TensorProduct.map_id, LinearMap.id_apply,
    LinearMap.id_apply]

/-- A chain map commutes with the differential applied to the chain factor. -/
theorem map_comm {A B : ChainComplex (ModuleCat.{0} R) ℕ} (F : A ⟶ B)
    {V : Type} [AddCommGroup V] [Module R V] (i j : ℕ) (a : A.X i ⊗[R] V) :
    TensorProduct.map (B.d i j).hom' LinearMap.id
        (TensorProduct.map (F.f i).hom' LinearMap.id a) =
      TensorProduct.map (F.f j).hom' LinearMap.id
        (TensorProduct.map (A.d i j).hom' LinearMap.id a) := by
  have h : (B.d i j).hom' ∘ₗ (F.f i).hom' = (F.f j).hom' ∘ₗ (A.d i j).hom' :=
    congrArg ModuleCat.Hom.hom (F.comm i j)
  rw [← LinearMap.comp_apply, ← TensorProduct.map_comp, ← LinearMap.comp_apply,
    ← TensorProduct.map_comp, h]

/-- A commuting square of maps of the chain factor commutes on the tensor products. -/
theorem map_square {M M' N N' V W : Type} [AddCommGroup M] [Module R M] [AddCommGroup M']
    [Module R M'] [AddCommGroup N] [Module R N] [AddCommGroup N'] [Module R N']
    [AddCommGroup V] [Module R V] [AddCommGroup W] [Module R W]
    (F₁ : M →ₗ[R] N) (F₂ : N →ₗ[R] N') (G₁ : M' →ₗ[R] N') (G₂ : M →ₗ[R] M') (h : V →ₗ[R] W)
    (e : F₂ ∘ₗ F₁ = G₁ ∘ₗ G₂) (z : M ⊗[R] V) :
    TensorProduct.map F₂ h (TensorProduct.map F₁ LinearMap.id z) =
      TensorProduct.map G₁ LinearMap.id (TensorProduct.map G₂ h z) := by
  rw [← LinearMap.comp_apply, ← TensorProduct.map_comp, ← LinearMap.comp_apply,
    ← TensorProduct.map_comp, e, LinearMap.comp_id, LinearMap.id_comp]

end Cast

variable {ι : Type} [DecidableEq ι] [Fintype ι] (L : GA.Labels.{0,0} ι) (S : Set ι) [Fintype ↥S]

section Pairing

variable {Y : Type} [TopologicalSpace Y] (Z : Set Y)
  (s : GA.Gamma (L.restrict S) Finset.univ → C(Y,Y)) (hs : ∀ γ, Set.MapsTo (s γ) Z Z)
  {Y' : Type} [TopologicalSpace Y'] (Z' : Set Y')
  (t : GA.Gamma L Finset.univ → C(Y',Y')) (ht : ∀ γ, Set.MapsTo (t γ) Z' Z')
  (f : C(Y × GA.E L (Finset.univ \ GA.upSet S Finset.univ : Finset ι), Y'))
  (hf : Set.MapsTo f (HA.relativeShuffleSet Z
    ({0}ᶜ : Set (GA.E L (Finset.univ \ GA.upSet S Finset.univ : Finset ι)))) Z')
  (heq : ∀ (γ : GA.Gamma L Finset.univ) (y : Y)
      (v : GA.E L (Finset.univ \ GA.upSet S Finset.univ : Finset ι)),
    f (s (Adjoin.oldGroup S L γ) y,
      GA.rhoMap L (Finset.univ \ GA.upSet S Finset.univ : Finset ι)
        (GA.gammaCompl L (Finset.subset_univ (GA.upSet S Finset.univ)) γ) v) = t γ (f (y,v)))

/-- Invariant twisted chains of the first factor. -/
abbrev src : ChainComplex (ModuleCat.{0} R) ℕ :=
  fixedChains R (L.restrict S) Finset.univ (HA.singularPair R Z)
    (fun γ => HA.pairMap R Z Z (s γ) (hs γ))

/-- Invariant twisted chains of the new obstruction coordinates. -/
abbrev new : ChainComplex (ModuleCat.{0} R) ℕ :=
  vectorChains R L (Finset.univ \ GA.upSet S Finset.univ : Finset ι)

/-- Invariant twisted chains of the target pair. -/
abbrev tgt : ChainComplex (ModuleCat.{0} R) ℕ :=
  fixedChains R L Finset.univ (HA.singularPair R Z')
    (fun γ => HA.pairMap R Z' Z' (t γ) (ht γ))

/-- The twisted product pushed to the target pair. -/
def rawPair (p q : ℕ) :
    ((HA.singularPair R Z).X p ⊗[R]
        Module.Dual R (GA.ObsLine (L.restrict S) Finset.univ R)) →ₗ[R]
      ((vectorPair R L (Finset.univ \ GA.upSet S Finset.univ : Finset ι)).X q ⊗[R]
        Module.Dual R
          (GA.ObsLine L (Finset.univ \ GA.upSet S Finset.univ : Finset ι) R)) →ₗ[R]
      ((HA.singularPair R Z').X (p+q) ⊗[R] Module.Dual R (GA.ObsLine L Finset.univ R)) :=
  (adjoinRaw L R S Z p q).compr₂
    (TensorProduct.map ((HA.pairMap R _ _ f hf).f (p+q)).hom' LinearMap.id)

include heq in
theorem rawPair_invariant (γ : GA.Gamma L Finset.univ) (p q : ℕ)
    (a : (HA.singularPair R Z).X p ⊗[R]
      Module.Dual R (GA.ObsLine (L.restrict S) Finset.univ R))
    (b : (vectorPair R L (Finset.univ \ GA.upSet S Finset.univ : Finset ι)).X q ⊗[R]
      Module.Dual R (GA.ObsLine L (Finset.univ \ GA.upSet S Finset.univ : Finset ι) R))
    (ha : ∀ γ', diagonal R (L.restrict S) Finset.univ (HA.singularPair R Z)
      (fun γ => HA.pairMap R Z Z (s γ) (hs γ)) p γ' a = a)
    (hb : ∀ γ', diagonal R L (Finset.univ \ GA.upSet S Finset.univ : Finset ι)
      (vectorPair R L (Finset.univ \ GA.upSet S Finset.univ : Finset ι))
      (vectorAction R L (Finset.univ \ GA.upSet S Finset.univ : Finset ι)) q γ' b = b) :
    diagonal R L Finset.univ (HA.singularPair R Z')
        (fun γ => HA.pairMap R Z' Z' (t γ) (ht γ)) (p+q) γ
        (rawPair R L S Z Z' f hf p q a b) =
      rawPair R L S Z Z' f hf p q a b := by
  have h₁ := adjoinRaw_invariant L R S Z (s (Adjoin.oldGroup S L γ)) (hs _) γ p q a b
    (ha _) (hb _)
  change TensorProduct.map ((HA.pairMap R Z' Z' (t γ) (ht γ)).f (p+q)).hom'
      (dualObs R L Finset.univ γ)
      (TensorProduct.map ((HA.pairMap R _ _ f hf).f (p+q)).hom' LinearMap.id
        (adjoinRaw L R S Z p q a b)) =
    TensorProduct.map ((HA.pairMap R _ _ f hf).f (p+q)).hom' LinearMap.id
      (adjoinRaw L R S Z p q a b)
  conv_rhs => rw [← h₁]
  have e : HA.pairMap R _ _ f hf ≫ HA.pairMap R Z' Z' (t γ) (ht γ) =
      HA.pairMap R _ _ ((s (Adjoin.oldGroup S L γ)).prodMap (GA.rhoMap L
          (Finset.univ \ GA.upSet S Finset.univ : Finset ι)
          (GA.gammaCompl L (Finset.subset_univ (GA.upSet S Finset.univ)) γ)))
        (HA.relativeShuffleSet_mapsTo (s (Adjoin.oldGroup S L γ)) _ (hs _)
          (GA.rhoMap_mapsTo L _ _)) ≫ HA.pairMap R _ _ f hf := by
    rw [HA.pairMap_comp, HA.pairMap_comp]
    apply RelativePartial.pairCongr
    rintro ⟨y, v⟩
    exact (heq γ y v).symm
  have e' : ((HA.pairMap R Z' Z' (t γ) (ht γ)).f (p+q)).hom' ∘ₗ
        ((HA.pairMap R _ _ f hf).f (p+q)).hom' =
      ((HA.pairMap R _ _ f hf).f (p+q)).hom' ∘ₗ
        ((HA.pairMap R _ _ ((s (Adjoin.oldGroup S L γ)).prodMap (GA.rhoMap L
            (Finset.univ \ GA.upSet S Finset.univ : Finset ι)
            (GA.gammaCompl L (Finset.subset_univ (GA.upSet S Finset.univ)) γ)))
          (HA.relativeShuffleSet_mapsTo (s (Adjoin.oldGroup S L γ)) _ (hs _)
            (GA.rhoMap_mapsTo L _ _))).f (p+q)).hom' :=
    congrArg (fun k => (k.f (p+q)).hom') e
  exact map_square R _ _ _ _ _ e' _

/-- The pairing of invariant chains. -/
def pairing : RegradedPairing.Pairing (src R L S Z s hs) (new R L S) (tgt R L Z' t ht) :=
  fun p q => LinearMap.mk₂ R
    (fun x y =>
      (⟨rawPair R L S Z Z' f hf p q (fixedVal R (L.restrict S) Finset.univ _ _ p x)
          (fixedVal R L (Finset.univ \ GA.upSet S Finset.univ : Finset ι) _ _ q y),
        fun γ => rawPair_invariant R L S Z s hs Z' t ht f hf heq γ p q _ _
          (fixedVal_invariant R (L.restrict S) Finset.univ _ _ p x)
          (fixedVal_invariant R L (Finset.univ \ GA.upSet S Finset.univ : Finset ι) _ _ q y)⟩ :
        fixedPart R L Finset.univ (HA.singularPair R Z')
          (fun γ => HA.pairMap R Z' Z' (t γ) (ht γ)) (p+q)))
    (fun x x' y => Subtype.ext (by
      change rawPair R L S Z Z' f hf p q
          (fixedVal R (L.restrict S) Finset.univ _ _ p (x + x'))
          (fixedVal R L (Finset.univ \ GA.upSet S Finset.univ : Finset ι) _ _ q y) =
        rawPair R L S Z Z' f hf p q (fixedVal R (L.restrict S) Finset.univ _ _ p x)
            (fixedVal R L (Finset.univ \ GA.upSet S Finset.univ : Finset ι) _ _ q y) +
          rawPair R L S Z Z' f hf p q (fixedVal R (L.restrict S) Finset.univ _ _ p x')
            (fixedVal R L (Finset.univ \ GA.upSet S Finset.univ : Finset ι) _ _ q y)
      rw [map_add, map_add, LinearMap.add_apply]))
    (fun r x y => Subtype.ext (by
      change rawPair R L S Z Z' f hf p q
          (fixedVal R (L.restrict S) Finset.univ _ _ p (r • x))
          (fixedVal R L (Finset.univ \ GA.upSet S Finset.univ : Finset ι) _ _ q y) =
        r • rawPair R L S Z Z' f hf p q (fixedVal R (L.restrict S) Finset.univ _ _ p x)
          (fixedVal R L (Finset.univ \ GA.upSet S Finset.univ : Finset ι) _ _ q y)
      rw [map_smul, map_smul, LinearMap.smul_apply]))
    (fun x y y' => Subtype.ext (by
      change rawPair R L S Z Z' f hf p q (fixedVal R (L.restrict S) Finset.univ _ _ p x)
          (fixedVal R L (Finset.univ \ GA.upSet S Finset.univ : Finset ι) _ _ q (y + y')) =
        rawPair R L S Z Z' f hf p q (fixedVal R (L.restrict S) Finset.univ _ _ p x)
            (fixedVal R L (Finset.univ \ GA.upSet S Finset.univ : Finset ι) _ _ q y) +
          rawPair R L S Z Z' f hf p q (fixedVal R (L.restrict S) Finset.univ _ _ p x)
            (fixedVal R L (Finset.univ \ GA.upSet S Finset.univ : Finset ι) _ _ q y')
      rw [map_add, map_add]))
    (fun r x y => Subtype.ext (by
      change rawPair R L S Z Z' f hf p q (fixedVal R (L.restrict S) Finset.univ _ _ p x)
          (fixedVal R L (Finset.univ \ GA.upSet S Finset.univ : Finset ι) _ _ q (r • y)) =
        r • rawPair R L S Z Z' f hf p q (fixedVal R (L.restrict S) Finset.univ _ _ p x)
          (fixedVal R L (Finset.univ \ GA.upSet S Finset.univ : Finset ι) _ _ q y)
      rw [map_smul, map_smul]))

theorem pairing_leibniz (p q : ℕ) (x : (src R L S Z s hs).X (p+1)) (y : (new R L S).X (q+1)) :
    (tgt R L Z' t ht).d (p+1+(q+1)) (p+1+q)
        (pairing R L S Z s hs Z' t ht f hf heq (p+1) (q+1) x y) =
      HA.relCast R (congrArg (tgt R L Z' t ht).X (show p+(q+1) = p+1+q by omega))
          (pairing R L S Z s hs Z' t ht f hf heq p (q+1)
            ((src R L S Z s hs).d (p+1) p x) y) +
        (-1:R)^(p+1) • pairing R L S Z s hs Z' t ht f hf heq (p+1) q x
          ((new R L S).d (q+1) q y) := by
  apply fixedVal_injective R L Finset.univ (HA.singularPair R Z')
    (fun γ => HA.pairMap R Z' Z' (t γ) (ht γ)) (p+1+q)
  rw [map_add, map_smul, fixedVal_relCast (R := R) (e := show p+(q+1) = p+1+q by omega)]
  change TensorProduct.map ((HA.singularPair R Z').d (p+1+(q+1)) (p+1+q)).hom' LinearMap.id
      (TensorProduct.map ((HA.pairMap R _ _ f hf).f (p+1+(q+1))).hom' LinearMap.id
        (adjoinRaw L R S Z (p+1) (q+1)
          (fixedVal R (L.restrict S) Finset.univ _ _ (p+1) x)
          (fixedVal R L (Finset.univ \ GA.upSet S Finset.univ : Finset ι) _ _ (q+1) y))) =
    TensorProduct.map (HA.relCast R (congrArg (HA.singularPair R Z').X
          (show p+(q+1) = p+1+q by omega))) LinearMap.id
        (TensorProduct.map ((HA.pairMap R _ _ f hf).f (p+(q+1))).hom' LinearMap.id
          (adjoinRaw L R S Z p (q+1)
            (TensorProduct.map ((HA.singularPair R Z).d (p+1) p).hom' LinearMap.id
              (fixedVal R (L.restrict S) Finset.univ _ _ (p+1) x))
            (fixedVal R L (Finset.univ \ GA.upSet S Finset.univ : Finset ι) _ _ (q+1) y))) +
      (-1:R)^(p+1) • TensorProduct.map ((HA.pairMap R _ _ f hf).f (p+1+q)).hom' LinearMap.id
        (adjoinRaw L R S Z (p+1) q
          (fixedVal R (L.restrict S) Finset.univ _ _ (p+1) x)
          (TensorProduct.map
            ((vectorPair R L (Finset.univ \ GA.upSet S Finset.univ : Finset ι)).d (q+1) q).hom'
            LinearMap.id
            (fixedVal R L (Finset.univ \ GA.upSet S Finset.univ : Finset ι) _ _ (q+1) y)))
  rw [map_comm, adjoinRaw_leibniz, map_add, map_smul,
    map_relCast (R := R) (e := show p+(q+1) = p+1+q by omega)]

theorem pairing_leibniz_zero_left (q : ℕ) (x : (src R L S Z s hs).X 0)
    (y : (new R L S).X (q+1)) :
    (tgt R L Z' t ht).d (0+(q+1)) (0+q)
        (pairing R L S Z s hs Z' t ht f hf heq 0 (q+1) x y) =
      pairing R L S Z s hs Z' t ht f hf heq 0 q x ((new R L S).d (q+1) q y) := by
  apply fixedVal_injective R L Finset.univ (HA.singularPair R Z')
    (fun γ => HA.pairMap R Z' Z' (t γ) (ht γ)) (0+q)
  change TensorProduct.map ((HA.singularPair R Z').d (0+(q+1)) (0+q)).hom' LinearMap.id
      (TensorProduct.map ((HA.pairMap R _ _ f hf).f (0+(q+1))).hom' LinearMap.id
        (adjoinRaw L R S Z 0 (q+1)
          (fixedVal R (L.restrict S) Finset.univ _ _ 0 x)
          (fixedVal R L (Finset.univ \ GA.upSet S Finset.univ : Finset ι) _ _ (q+1) y))) =
    TensorProduct.map ((HA.pairMap R _ _ f hf).f (0+q)).hom' LinearMap.id
      (adjoinRaw L R S Z 0 q
        (fixedVal R (L.restrict S) Finset.univ _ _ 0 x)
        (TensorProduct.map
          ((vectorPair R L (Finset.univ \ GA.upSet S Finset.univ : Finset ι)).d (q+1) q).hom'
          LinearMap.id
          (fixedVal R L (Finset.univ \ GA.upSet S Finset.univ : Finset ι) _ _ (q+1) y)))
  rw [map_comm, adjoinRaw_leibniz_zero_left]

theorem pairing_leibniz_zero_right (p : ℕ) (x : (src R L S Z s hs).X (p+1))
    (y : (new R L S).X 0) :
    (tgt R L Z' t ht).d (p+1+0) (p+0)
        (pairing R L S Z s hs Z' t ht f hf heq (p+1) 0 x y) =
      pairing R L S Z s hs Z' t ht f hf heq p 0 ((src R L S Z s hs).d (p+1) p x) y := by
  apply fixedVal_injective R L Finset.univ (HA.singularPair R Z')
    (fun γ => HA.pairMap R Z' Z' (t γ) (ht γ)) (p+0)
  change TensorProduct.map ((HA.singularPair R Z').d (p+1+0) (p+0)).hom' LinearMap.id
      (TensorProduct.map ((HA.pairMap R _ _ f hf).f (p+1+0)).hom' LinearMap.id
        (adjoinRaw L R S Z (p+1) 0
          (fixedVal R (L.restrict S) Finset.univ _ _ (p+1) x)
          (fixedVal R L (Finset.univ \ GA.upSet S Finset.univ : Finset ι) _ _ 0 y))) =
    TensorProduct.map ((HA.pairMap R _ _ f hf).f (p+0)).hom' LinearMap.id
      (adjoinRaw L R S Z p 0
        (TensorProduct.map ((HA.singularPair R Z).d (p+1) p).hom' LinearMap.id
          (fixedVal R (L.restrict S) Finset.univ _ _ (p+1) x))
        (fixedVal R L (Finset.univ \ GA.upSet S Finset.univ : Finset ι) _ _ 0 y))
  refine (map_comm R (HA.pairMap R _ _ f hf) (p+1+0) (p+0) _).trans ?_
  refine (congrArg _ (adjoinRaw_leibniz_zero_right L R S Z p _ _)).trans ?_
  have e : HA.relCast R (congrArg (HA.singularPair R (HA.relativeShuffleSet Z
      ({0}ᶜ : Set (GA.E L (Finset.univ \ GA.upSet S Finset.univ : Finset ι))))).X
        (Nat.add_zero p)) = LinearMap.id := rfl
  rw [e, TensorProduct.map_id]
  rfl

/-- The chain map on the reverse-graded complexes. -/
def productMap (m n k : ℤ) (hk : k = m + n) :
    HA.tensorCx ((HA.regradeFunctor R m).obj (src R L S Z s hs))
        ((HA.regradeFunctor R n).obj (new R L S)) ⟶
      (HA.regradeFunctor R k).obj (tgt R L Z' t ht) :=
  RegradedPairing.build hk (pairing R L S Z s hs Z' t ht f hf heq)
    (pairing_leibniz R L S Z s hs Z' t ht f hf heq)
    (pairing_leibniz_zero_left R L S Z s hs Z' t ht f hf heq)
    (pairing_leibniz_zero_right R L S Z s hs Z' t ht f hf heq)

theorem productMap_component (m n k : ℤ) (hk : k = m + n) (p q : ℕ)
    (x : (src R L S Z s hs).X p) (y : (new R L S).X q) :
    fixedVal R L Finset.univ (HA.singularPair R Z')
        (fun γ => HA.pairMap R Z' Z' (t γ) (ht γ)) (p+q)
        ((HA.regradeIso R k (tgt R L Z' t ht) (p+q)).hom
          ((productMap R L S Z s hs Z' t ht f hf heq m n k hk).f (k - ((p+q : ℕ) : ℤ))
            (HA.tensorIn ((HA.regradeFunctor R m).obj (src R L S Z s hs))
              ((HA.regradeFunctor R n).obj (new R L S)) (k - ((p+q : ℕ) : ℤ)) (m - (p:ℤ))
              (n - (q:ℤ)) (by omega)
              ((HA.regradeIso R m (src R L S Z s hs) p).inv x ⊗ₜ[R]
                (HA.regradeIso R n (new R L S) q).inv y)))) =
      HA.shiftSign R (m * (n - (q:ℤ))) •
        rawPair R L S Z Z' f hf p q (fixedVal R (L.restrict S) Finset.univ _ _ p x)
          (fixedVal R L (Finset.univ \ GA.upSet S Finset.univ : Finset ι) _ _ q y) := by
  have h := RegradedPairing.total_in hk (pairing R L S Z s hs Z' t ht f hf heq)
    (i := m - (p:ℤ)) (j := n - (q:ℤ)) (t := k - ((p+q : ℕ) : ℤ)) (by omega) p q rfl rfl x y
  refine (congrArg (fun z => fixedVal R L Finset.univ (HA.singularPair R Z')
    (fun γ => HA.pairMap R Z' Z' (t γ) (ht γ)) (p+q)
    ((HA.regradeIso R k (tgt R L Z' t ht) (p+q)).hom z)) h).trans ?_
  rw [map_smul, map_smul]
  refine congrArg (fun z => HA.shiftSign R (m * (n - (q:ℤ))) • z) ?_
  exact congrArg (fixedVal R L Finset.univ (HA.singularPair R Z')
    (fun γ => HA.pairMap R Z' Z' (t γ) (ht γ)) (p+q))
    (RegradedPairing.unpack (tgt R L Z' t ht) (p+q) (by omega) _)

end Pairing

section Natural

variable {Y₁ : Type} [TopologicalSpace Y₁] (Z₁ : Set Y₁)
  (s₁ : GA.Gamma (L.restrict S) Finset.univ → C(Y₁,Y₁)) (hs₁ : ∀ γ, Set.MapsTo (s₁ γ) Z₁ Z₁)
  {Y₁' : Type} [TopologicalSpace Y₁'] (Z₁' : Set Y₁')
  (t₁ : GA.Gamma L Finset.univ → C(Y₁',Y₁')) (ht₁ : ∀ γ, Set.MapsTo (t₁ γ) Z₁' Z₁')
  (f₁ : C(Y₁ × GA.E L (Finset.univ \ GA.upSet S Finset.univ : Finset ι), Y₁'))
  (hf₁ : Set.MapsTo f₁ (HA.relativeShuffleSet Z₁
    ({0}ᶜ : Set (GA.E L (Finset.univ \ GA.upSet S Finset.univ : Finset ι)))) Z₁')
  (heq₁ : ∀ (γ : GA.Gamma L Finset.univ) (y : Y₁)
      (v : GA.E L (Finset.univ \ GA.upSet S Finset.univ : Finset ι)),
    f₁ (s₁ (Adjoin.oldGroup S L γ) y,
      GA.rhoMap L (Finset.univ \ GA.upSet S Finset.univ : Finset ι)
        (GA.gammaCompl L (Finset.subset_univ (GA.upSet S Finset.univ)) γ) v) = t₁ γ (f₁ (y,v)))
  {Y₂ : Type} [TopologicalSpace Y₂] (Z₂ : Set Y₂)
  (s₂ : GA.Gamma (L.restrict S) Finset.univ → C(Y₂,Y₂)) (hs₂ : ∀ γ, Set.MapsTo (s₂ γ) Z₂ Z₂)
  {Y₂' : Type} [TopologicalSpace Y₂'] (Z₂' : Set Y₂')
  (t₂ : GA.Gamma L Finset.univ → C(Y₂',Y₂')) (ht₂ : ∀ γ, Set.MapsTo (t₂ γ) Z₂' Z₂')
  (f₂ : C(Y₂ × GA.E L (Finset.univ \ GA.upSet S Finset.univ : Finset ι), Y₂'))
  (hf₂ : Set.MapsTo f₂ (HA.relativeShuffleSet Z₂
    ({0}ᶜ : Set (GA.E L (Finset.univ \ GA.upSet S Finset.univ : Finset ι)))) Z₂')
  (heq₂ : ∀ (γ : GA.Gamma L Finset.univ) (y : Y₂)
      (v : GA.E L (Finset.univ \ GA.upSet S Finset.univ : Finset ι)),
    f₂ (s₂ (Adjoin.oldGroup S L γ) y,
      GA.rhoMap L (Finset.univ \ GA.upSet S Finset.univ : Finset ι)
        (GA.gammaCompl L (Finset.subset_univ (GA.upSet S Finset.univ)) γ) v) = t₂ γ (f₂ (y,v)))

/-- Naturality for maps of the pairs commuting with the joining maps. -/
theorem productMap_natural (m n k : ℤ) (hk : k = m + n)
    (φ : C(Y₁,Y₂)) (hφ : Set.MapsTo φ Z₁ Z₂) (ψ : C(Y₁',Y₂')) (hψ : Set.MapsTo ψ Z₁' Z₂')
    (hψf : ∀ (y : Y₁) (v : GA.E L (Finset.univ \ GA.upSet S Finset.univ : Finset ι)),
      ψ (f₁ (y,v)) = f₂ (φ y, v))
    (F : src R L S Z₁ s₁ hs₁ ⟶ src R L S Z₂ s₂ hs₂)
    (H : tgt R L Z₁' t₁ ht₁ ⟶ tgt R L Z₂' t₂ ht₂)
    (hF : ∀ (p : ℕ) (x : (src R L S Z₁ s₁ hs₁).X p),
      fixedVal R (L.restrict S) Finset.univ _ _ p (F.f p x) =
        TensorProduct.map ((HA.pairMap R Z₁ Z₂ φ hφ).f p).hom' LinearMap.id
          (fixedVal R (L.restrict S) Finset.univ _ _ p x))
    (hH : ∀ (p : ℕ) (x : (tgt R L Z₁' t₁ ht₁).X p),
      fixedVal R L Finset.univ _ _ p (H.f p x) =
        TensorProduct.map ((HA.pairMap R Z₁' Z₂' ψ hψ).f p).hom' LinearMap.id
          (fixedVal R L Finset.univ _ _ p x)) :
    productMap R L S Z₁ s₁ hs₁ Z₁' t₁ ht₁ f₁ hf₁ heq₁ m n k hk ≫
        (HA.regradeFunctor R k).map H =
      HA.tensorMap ((HA.regradeFunctor R m).map F)
          ((HA.regradeFunctor R n).map (𝟙 (new R L S))) ≫
        productMap R L S Z₂ s₂ hs₂ Z₂' t₂ ht₂ f₂ hf₂ heq₂ m n k hk := by
  refine RegradedPairing.natural hk (pairing R L S Z₁ s₁ hs₁ Z₁' t₁ ht₁ f₁ hf₁ heq₁)
    (pairing R L S Z₂ s₂ hs₂ Z₂' t₂ ht₂ f₂ hf₂ heq₂) F (𝟙 _) H ?_ _ _
    (fun _ => rfl) (fun _ => rfl)
  intro p q x y
  apply fixedVal_injective R L Finset.univ (HA.singularPair R Z₂')
    (fun γ => HA.pairMap R Z₂' Z₂' (t₂ γ) (ht₂ γ)) (p+q)
  rw [hH]
  change TensorProduct.map ((HA.pairMap R Z₁' Z₂' ψ hψ).f (p+q)).hom' LinearMap.id
      (TensorProduct.map ((HA.pairMap R _ _ f₁ hf₁).f (p+q)).hom' LinearMap.id
        (adjoinRaw L R S Z₁ p q (fixedVal R (L.restrict S) Finset.univ _ _ p x)
          (fixedVal R L (Finset.univ \ GA.upSet S Finset.univ : Finset ι) _ _ q y))) =
    TensorProduct.map ((HA.pairMap R _ _ f₂ hf₂).f (p+q)).hom' LinearMap.id
      (adjoinRaw L R S Z₂ p q (fixedVal R (L.restrict S) Finset.univ _ _ p (F.f p x))
        (fixedVal R L (Finset.univ \ GA.upSet S Finset.univ : Finset ι) _ _ q y))
  rw [hF, ← adjoinRaw_natural L R S Z₁ Z₂ φ hφ p q]
  have e : HA.pairMap R _ _ f₁ hf₁ ≫ HA.pairMap R Z₁' Z₂' ψ hψ =
      HA.pairMap R _ _ (φ.prodMap (ContinuousMap.id
          (GA.E L (Finset.univ \ GA.upSet S Finset.univ : Finset ι))))
        (HA.relativeShuffleSet_mapsTo (B := ({0}ᶜ : Set
            (GA.E L (Finset.univ \ GA.upSet S Finset.univ : Finset ι))))
          (B' := {0}ᶜ) φ _ hφ (fun _ h => h)) ≫ HA.pairMap R _ _ f₂ hf₂ := by
    rw [HA.pairMap_comp, HA.pairMap_comp]
    apply RelativePartial.pairCongr
    rintro ⟨y, v⟩
    exact hψf y v
  have e' : ((HA.pairMap R Z₁' Z₂' ψ hψ).f (p+q)).hom' ∘ₗ
        ((HA.pairMap R _ _ f₁ hf₁).f (p+q)).hom' =
      ((HA.pairMap R _ _ f₂ hf₂).f (p+q)).hom' ∘ₗ
        ((HA.pairMap R _ _ (φ.prodMap (ContinuousMap.id
            (GA.E L (Finset.univ \ GA.upSet S Finset.univ : Finset ι))))
          (HA.relativeShuffleSet_mapsTo (B := ({0}ᶜ : Set
              (GA.E L (Finset.univ \ GA.upSet S Finset.univ : Finset ι))))
            (B' := {0}ᶜ) φ _ hφ (fun _ h => h))).f (p+q)).hom' :=
    congrArg (fun k => (k.f (p+q)).hom') e
  exact map_square R _ _ _ _ _ e' _

end Natural

end ImplicitAtlas.Full.VA.DeformationProduct
end
