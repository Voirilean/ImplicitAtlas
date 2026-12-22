import Mathlib
import VirtualFundamentalClass.Specs.BundleOrientation

/-!
# Covering groups and real obstruction representations (card GA01)

Pardon, *Implicit atlases and virtual fundamental cycles*, arXiv:1309.2370v6:
p. 31, Definition 3.1.1 (i)–(ii), and p. 33, Convention 4.0.1.

* Definition 3.1.1 (i) (covering groups): a finite group `Γ α` for every index `α ∈ A`; for a
  finite `I ⊆ A` one sets `Γ I := ∏_{α ∈ I} Γ α`.
* Definition 3.1.1 (ii) (obstruction spaces): a finitely generated `ℝ[Γ α]`-module `E α` for
  every `α ∈ A`; for finite `I` one sets `E I := ⊕_{α ∈ I} E α`.
* Convention 4.0.1: the VFC package of §4 works over a fixed ground ring `R` and assumes that
  `#Γ α` is invertible in `R` for every `α ∈ A`.

The index set `ι` is arbitrary; only the sets `I : Finset ι` are finite.

## Main definitions

* `Labels ι`: for each index `a : ι` a finite group `Γ a` (fields `group`, `finiteGroup`), a
  finite-dimensional real normed space `E a` (the norm only provides the canonical topology of
  a finite-dimensional real vector space; no basis is part of the data) and a continuous
  linear representation `ρ a : Γ a →* (E a →L[ℝ] E a)`.  Nothing requires the action to
  preserve an orientation.
* `Labels.dim`, `dimE`: `dimE L I = ∑ a ∈ I, L.dim a`.
* `Gamma L I`, `E L I`: coordinate models of the product group and of the finite direct sum
  (functions on `↥I`).
* `rhoI`, `obsAction`: the diagonal continuous linear action of `Γ I` on `E I` and its
  coordinates.
* `gammaRes`, `gammaCompl`, `gammaExtend`, `eRes`, `eCompl`, `eExtend`: restriction to
  `I ⊆ J`, projection onto the complement `J \ I`, and extension by the unit (resp. `0`) on
  the complement.
* `UnitsAt L R`: Convention 4.0.1 as a predicate on the coefficient ring `R`, kept separate
  from the real representation data of `Labels` (so geometric orientation data over the
  integers is retained and no coefficient ring is built into the atlas).

## Statements (stated, not proved)

`cardGamma`, `unitsAtGamma`, `gammaSplit`, `gammaExtendRes`, `eRes_equivariant`, `eSplit`,
`dimEDecomposition`, `EDirectSum`, `coordinateModel`.

## Coordinate conventions

The model space is `VFC.Rn d = EuclideanSpace ℝ (Fin d)` (card D01 of the project
`virtual-fundamental-class`); it appears only as the coordinate model (`coordinateModel`).
-/

noncomputable section

-- The `Monoid` structure on `E a →L[ℝ] E a` (composition, via `MonoidWithZero.toMonoid`) is
-- found by a long instance search; give typeclass synthesis room inside the `Labels` context.
set_option synthInstance.maxHeartbeats 1000000

namespace ImplicitAtlas.Full.GA

universe u v

/-- Covering groups and real obstruction representations, Pardon 3.1.1 (i)–(ii).
The index set `ι` is arbitrary. -/
structure Labels (ι : Type u) where
  /-- The finite covering group `Γ a` attached to the index `a`. -/
  Γ : ι → Type u
  [group : ∀ a : ι, Group (Γ a)]
  [finiteGroup : ∀ a : ι, Fintype (Γ a)]
  /-- The real obstruction space `E a` attached to the index `a`, with its canonical
  (finite-dimensional) topology. -/
  E : ι → Type v
  [normed : ∀ a : ι, NormedAddCommGroup (E a)]
  [normedSpace : ∀ a : ι, NormedSpace ℝ (E a)]
  [finiteDimensional : ∀ a : ι, FiniteDimensional ℝ (E a)]
  /-- The continuous linear representation `ρ a` of `Γ a` on `E a`. -/
  ρ : ∀ a : ι, Γ a →* (E a →L[ℝ] E a)

namespace Labels

variable {ι : Type u} (L : Labels ι) (a : ι)

instance : Group (L.Γ a) := L.group a
instance : Fintype (L.Γ a) := L.finiteGroup a
instance : NormedAddCommGroup (L.E a) := L.normed a
instance : NormedSpace ℝ (L.E a) := L.normedSpace a
instance : FiniteDimensional ℝ (L.E a) := L.finiteDimensional a

/-- The dimension of the obstruction space `E a`. -/
def dim (L : Labels ι) (a : ι) : ℕ := Module.finrank ℝ (L.E a)

end Labels

variable {ι : Type u}

/-- The product covering group `Γ I = ∏_{a ∈ I} Γ a` in its coordinate model. -/
abbrev Gamma (L : Labels ι) (I : Finset ι) : Type u := (a : ↥I) → L.Γ a.val

/-- The obstruction space `E I = ⊕_{a ∈ I} E a` over the finite set `I`, modelled by the
space of functions on `I` (a finite direct sum). -/
-- The finite direct sum lives in `Type (max u v)`: the Pi type over `↥I : Type u`.
abbrev E (L : Labels.{u, v} ι) (I : Finset ι) : Type (max u v) := (a : ↥I) → L.E a.val

/-- The dimension of `E I`: the sum of the dimensions `dim a` over `a ∈ I`. -/
def dimE (L : Labels ι) (I : Finset ι) : ℕ := ∑ a ∈ I, L.dim a

/-- The diagonal continuous linear action of the product group `Γ I` on `E I`. -/
def rhoI (L : Labels ι) (I : Finset ι) : Gamma L I →* (E L I →L[ℝ] E L I) where
  toFun g :=
    { toFun := fun e a => L.ρ a.val (g a) (e a)
      map_add' := by
        intro e₁ e₂
        ext a
        simp
      map_smul' := by
        intro c e
        ext a
        simp
      cont := by
        fun_prop }
  map_one' := by
    ext e a
    simp [ContinuousLinearMap.one_apply]
  map_mul' g k := by
    ext e a
    have h := (L.ρ a.val).map_mul (g a) (k a)
    exact congrArg (fun v : L.E a.val →L[ℝ] L.E a.val => v (e a)) h

/-- The `a`-th coordinate of the action of `Γ I` on `E I`. -/
def obsAction (L : Labels ι) (I : Finset ι) (g : Gamma L I) (e : E L I) (a : ↥I) : L.E a.val :=
  L.ρ a.val (g a) (e a)

/-- The diagonal action acts coordinatewise through `obsAction`. -/
theorem rhoI_apply (L : Labels ι) (I : Finset ι) (g : Gamma L I) (e : E L I) (a : ↥I) :
    rhoI L I g e a = obsAction L I g e a := rfl

/-- Restriction of a product-group element from `J` to `I`, for `I ⊆ J` (a group
homomorphism `Γ J →* Γ I`). -/
def gammaRes (L : Labels ι) {I J : Finset ι} (h : I ⊆ J) : Gamma L J →* Gamma L I where
  toFun g a := g ⟨a.val, h a.property⟩
  map_one' := rfl
  map_mul' _ _ := rfl

/-- The component of `g : Γ J` along the complement `J \ I`. -/
def gammaCompl (L : Labels ι) {I J : Finset ι} (h : I ⊆ J) [DecidableEq ι] (g : Gamma L J) :
    Gamma L (J \ I) :=
  fun b => g ⟨b.val, (Finset.mem_sdiff.1 b.property).1⟩

section Classical
open Classical

/-- Extension of `g : Γ I` to `Γ J` by the unit on the complement, for `I ⊆ J`. -/
def gammaExtend (L : Labels ι) {I J : Finset ι} (h : I ⊆ J) (g : Gamma L I) : Gamma L J :=
  fun b => if hb : b.val ∈ I then g ⟨b.val, hb⟩ else 1

/-- Restriction of an obstruction vector from `E J` to `E I`, for `I ⊆ J` (a continuous
linear map). -/
def eRes (L : Labels ι) {I J : Finset ι} (h : I ⊆ J) : E L J →L[ℝ] E L I where
  toFun e a := e ⟨a.val, h a.property⟩
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  cont := by fun_prop

/-- The component of `e : E J` along the complement `J \ I`. -/
def eCompl (L : Labels ι) {I J : Finset ι} (h : I ⊆ J) [DecidableEq ι] (e : E L J) :
    E L (J \ I) :=
  fun b => e ⟨b.val, (Finset.mem_sdiff.1 b.property).1⟩

/-- Extension of `e : E I` to `E J` by `0` on the complement, for `I ⊆ J`. -/
def eExtend (L : Labels ι) {I J : Finset ι} (h : I ⊆ J) (e : E L I) : E L J :=
  fun b => if hb : b.val ∈ I then e ⟨b.val, hb⟩ else 0

end Classical

/-! ### Convention 4.0.1: invertibility of the group orders -/

/-- Convention 4.0.1: the order `#Γ a` of every covering group is invertible in the
coefficient ring `R`.  This is a condition separate from the real representation data. -/
def UnitsAt (L : Labels ι) (R : Type*) [CommRing R] : Prop :=
  ∀ a : ι, IsUnit ((@Fintype.card (L.Γ a) (L.finiteGroup a) : ℕ) : R)

/-- Statement: the order of the product group `Γ I` is the product of the orders `#Γ a`. -/
def cardGamma (L : Labels ι) (I : Finset ι) [DecidableEq ι] : Prop :=
  Fintype.card (Gamma L I) = ∏ a ∈ I, Fintype.card (L.Γ a)

/-- Statement: under Convention 4.0.1 the order of every product group `Γ I` is invertible
in `R`. -/
def unitsAtGamma (L : Labels ι) (I : Finset ι) [DecidableEq ι] (R : Type*) [CommRing R] : Prop :=
  UnitsAt L R → IsUnit ((Fintype.card (Gamma L I) : ℕ) : R)

/-! ### Block and coordinate decompositions (statements) -/

/-- Statement: `Γ J` splits as `Γ I × Γ (J \ I)` through the restriction and complement maps. -/
def gammaSplit (L : Labels ι) {I J : Finset ι} (h : I ⊆ J) [DecidableEq ι] : Prop :=
  ∃ e : Gamma L J ≃* Gamma L I × Gamma L (J \ I),
    ∀ g : Gamma L J, e g = (gammaRes L h g, gammaCompl L h g)

/-- Statement: restriction after extension by units is the identity. -/
def gammaExtendRes (L : Labels ι) {I J : Finset ι} (h : I ⊆ J) : Prop :=
  ∀ g : Gamma L I, gammaRes L h (gammaExtend L h g) = g

/-- Statement: restriction of obstruction vectors is equivariant for the actions. -/
def eRes_equivariant (L : Labels ι) {I J : Finset ι} (h : I ⊆ J) : Prop :=
  ∀ (g : Gamma L J) (e : E L J),
    eRes L h (rhoI L J g e) = rhoI L I (gammaRes L h g) (eRes L h e)

/-- Statement: `E J` splits as `E I × E (J \ I)` through the restriction and complement maps. -/
def eSplit (L : Labels ι) {I J : Finset ι} (h : I ⊆ J) [DecidableEq ι] : Prop :=
  ∃ e : E L J ≃ₗ[ℝ] E L I × E L (J \ I),
    ∀ x : E L J, e x = (eRes L h x, eCompl L h x)

/-- Statement: the dimension of `E I` is the sum of the dimensions `dim a`, `a ∈ I`. -/
def dimEDecomposition (L : Labels ι) (I : Finset ι) [FiniteDimensional ℝ (E L I)] : Prop :=
  Module.finrank ℝ (E L I) = dimE L I

/-- Statement: `E I` is the finite direct sum of the spaces `E a`, `a ∈ I`. -/
def EDirectSum (L : Labels ι) (I : Finset ι) : Prop :=
  ∀ e : E L I,
    ∑ a ∈ I.attach,
        eExtend L (Finset.singleton_subset_iff.mpr a.property)
          (eRes L (Finset.singleton_subset_iff.mpr a.property) e) = e

/-- Statement: the coordinate model of `E a` is `ℝ^{dim a}` (`VFC.Rn`, card D01). -/
def coordinateModel (L : Labels ι) (a : ι) : Prop :=
  Nonempty (L.E a ≃ₗ[ℝ] VFC.Rn (L.dim a))

end ImplicitAtlas.Full.GA

end
