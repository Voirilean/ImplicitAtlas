import Mathlib

/-!
# Face systems and the columns of the Čech double complex (Pardon, Def. A.9.2–3)

Pardon, arXiv:1309.2370v6, Appendix A.9, pp. 130–131: Definition A.9.3, formula (A.9.2),
before passing to the direct limit over rigid open covers. Compare Definition A.4.10 and
(A.4.6) (mainline `ImplicitAtlas.CechHorizontal`, `ImplicitAtlas.CechTotal`).

A `FaceSystem R I` is a family `S ↦ F(⋂_{x∈S} U_x)` of cochain complexes of `R`-modules
indexed by the finite subsets `S ⊆ I`, with face maps for the inclusions `S ⊆ T`
(restriction to the smaller intersection). Here `I` is an arbitrary linearly ordered type
(possibly infinite or empty) and `R` an arbitrary commutative ring: no division by `2`,
no topology.

The column `Column p i` of internal degree `i` is the dependent product over all `(p+1)`-element
subsets `T` of `(A.obj T).X i`; this is `∏_{|S|=p+1} F^{i}(⋂_{x∈S} U_x)` in (A.9.2).
* `horizontal p i` is the alternating sum of face maps, the sign of the face deleting `a` being
  `(-1)^{#{b ∈ T | b < a}}`;
* `hStep` is `horizontal` transported along an equality of internal degrees;
* `vertical p i j` is the internal differential times `(-1)^p`.

Proved here: `vertical_sq` and the anticommutation `mixed`. The identity
`horizontal ∘ horizontal = 0` is the content of SA01BH.
-/

open CategoryTheory

noncomputable section
namespace ImplicitAtlas.Full.SA

/-- A system of cochain complexes of `R`-modules over the finite subsets of `I`, functorial for
inclusions of finite subsets. -/
structure FaceSystem (R : Type) [CommRing R] (I : Type) where
  obj : Finset I → CochainComplex (ModuleCat.{0} R) ℤ
  map : ∀ S T : Finset I, S ⊆ T → (obj S ⟶ obj T)
  map_id : ∀ S, map S S (Finset.Subset.refl S) = 𝟙 (obj S)
  map_comp : ∀ S T U (h : S ⊆ T) (g : T ⊆ U), map S T h ≫ map T U g = map S U (h.trans g)

section Sign
variable (R : Type) [CommRing R] {I : Type} [LinearOrder I]

/-- The sign `(-1)^{#{b ∈ T | b < a}}` of the face of `T` deleting `a`. -/
def faceSign (T : Finset I) (a : I) : R := (-1 : R) ^ (T.filter (fun b => b < a)).card

end Sign

namespace FaceSystem

variable {R : Type} [CommRing R] {I : Type} (A : FaceSystem R I)

/-- The column of bidegree `(p, i)`: the dependent product over all `(p+1)`-element subsets. -/
abbrev Column (p : ℕ) (i : ℤ) : Type :=
  (T : {T : Finset I // T.card = p + 1}) → (A.obj T.val).X i

/-- The face maps commute with the internal differentials. -/
theorem map_d_comm (S T : Finset I) (h : S ⊆ T) (i j : ℤ) (z : (A.obj S).X i) :
    (A.obj T).d i j ((A.map S T h).f i z) = (A.map S T h).f j ((A.obj S).d i j z) := by
  rw [← ModuleCat.comp_apply, HomologicalComplex.Hom.comm, ModuleCat.comp_apply]

/-- Internal differential on a column, carrying the sign `(-1)^p`. -/
def vertical (p : ℕ) (i j : ℤ) : A.Column p i →ₗ[R] A.Column p j where
  toFun x T := ((-1 : R) ^ p) • (A.obj T.val).d i j (x T)
  map_add' x y := by
    funext T
    simp only [Pi.add_apply, map_add, smul_add]
  map_smul' c x := by
    funext T
    simp only [RingHom.id_apply, Pi.smul_apply, map_smul]
    exact smul_comm _ _ _

theorem vertical_apply (p : ℕ) (i j : ℤ) (x : A.Column p i)
    (T : {T : Finset I // T.card = p + 1}) :
    A.vertical p i j x T = ((-1 : R) ^ p) • (A.obj T.val).d i j (x T) := rfl

/-- The sign-twisted internal differential squares to zero. -/
theorem vertical_sq (p : ℕ) (i j k : ℤ) (x : A.Column p i) :
    A.vertical p j k (A.vertical p i j x) = 0 := by
  funext T
  simp only [vertical, LinearMap.coe_mk, AddHom.coe_mk, Pi.zero_apply, map_smul,
    ← ModuleCat.comp_apply, HomologicalComplex.d_comp_d]
  change ((-1 : R) ^ p) • (((-1 : R) ^ p) • (0 : (A.obj T.val).X k)) = 0
  rw [smul_zero, smul_zero]

section Horizontal
variable [LinearOrder I]

/-- The horizontal (Čech) differential: the alternating sum of the face maps. -/
def horizontal (p : ℕ) (i : ℤ) : A.Column p i →ₗ[R] A.Column (p + 1) i where
  toFun x T := ∑ a : ↥T.val, faceSign R T.val a.val •
    (A.map (T.val.erase a.val) T.val (Finset.erase_subset _ _)).f i
      (x ⟨T.val.erase a.val, by rw [Finset.card_erase_of_mem a.property, T.property]; rfl⟩)
  map_add' x y := by
    funext T
    simp only [Pi.add_apply, map_add, smul_add, Finset.sum_add_distrib]
  map_smul' c x := by
    funext T
    simp only [RingHom.id_apply, Pi.smul_apply, map_smul, Finset.smul_sum]
    exact Finset.sum_congr rfl fun _ _ => smul_comm _ _ _

theorem horizontal_apply (p : ℕ) (i : ℤ) (x : A.Column p i)
    (T : {T : Finset I // T.card = p + 1 + 1}) :
    A.horizontal p i x T = ∑ a : ↥T.val,
      ((-1 : R) ^ (T.val.filter (fun b => b < a.val)).card) •
        (A.map (T.val.erase a.val) T.val (Finset.erase_subset _ _)).f i
          (x ⟨T.val.erase a.val, by
            rw [Finset.card_erase_of_mem a.property, T.property]; rfl⟩) := rfl

/-- The horizontal differential transported along an equality of internal degrees. -/
def hStep (p : ℕ) {i j : ℤ} (e : i = j) : A.Column p i →ₗ[R] A.Column (p + 1) j := by
  subst j
  exact A.horizontal p i

theorem hStep_rfl (p : ℕ) (i : ℤ) : A.hStep p (rfl : i = i) = A.horizontal p i := rfl

theorem hStep_apply (p : ℕ) {i j : ℤ} (e : i = j) (x : A.Column p i) :
    A.hStep p e x = cast (congrArg (A.Column (p + 1)) e) (A.horizontal p i x) := by
  subst j
  rfl

/-- Anticommutation of the horizontal and the internal differential. -/
theorem mixed (p : ℕ) (i j : ℤ) (x : A.Column p i) :
    A.vertical (p + 1) i j (A.horizontal p i x) + A.horizontal p j (A.vertical p i j x) = 0 := by
  funext T
  simp only [Pi.add_apply, Pi.zero_apply, vertical, horizontal, faceSign, LinearMap.coe_mk,
    AddHom.coe_mk, map_sum, map_smul, Finset.smul_sum, A.map_d_comm, ← Finset.sum_add_distrib]
  apply Finset.sum_eq_zero
  intro a _
  rw [smul_smul, smul_smul, ← add_smul, pow_succ]
  ring_nf
  simp

/-- Anticommutation, with the internal degrees transported along equalities. -/
theorem mixed_hStep (p : ℕ) {i i' j j' : ℤ} (e : i = i') (e' : j = j') (x : A.Column p i) :
    A.vertical (p + 1) i' j' (A.hStep p e x) + A.hStep p e' (A.vertical p i j x) = 0 := by
  subst i'
  subst j'
  exact A.mixed p i j x

end Horizontal

end FaceSystem

end ImplicitAtlas.Full.SA
end
