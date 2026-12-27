/-
FA04 support: the pinned orientation signs of the face and product maps (7.3.6)–(7.3.7) and of
the obstruction maps of Definition 7.3.3, the parity identities they satisfy, and the unsigned
components of the face and product maps.

Pardon, arXiv:1309.2370v6, §7.3 asserts that the augmented complexes form F-modules and that
`s_*` is a map of F-modules.  With the maps constructed here this determines the signs below:
`s_*(x · y) = (-1)^{d |y|} s_* x · s_* y` for the exterior product (`d` the virtual dimension of
the first factor) and the naturality of the product under the pushforward between closed strata
force `ProductInput.obsSign = 1` and `ProductInput.sign = (-1)^{vdim X · codim s'}`; the face
signs are `1`.
-/
import Mathlib
import ImplicitAtlas.Specs.Full.VA.VirtualExtension
import ImplicitAtlas.Specs.Full.VA.AtlasProduct
import ImplicitAtlas.Impl.Full.FA.AugmentedFlow.AtlasTransport
import ImplicitAtlas.Impl.Full.FA.AugmentedFlow.Shift

open CategoryTheory
open scoped TensorProduct DirectSum Classical

noncomputable section

namespace ImplicitAtlas.Full.FA.AugmentedFlow

open ImplicitAtlas.Full.VA

set_option maxHeartbeats 2000000
set_option synthInstance.maxHeartbeats 1000000

/-! ### The signs -/

/-- The orientation sign `(-1)^{vdim X · codim s'}` of the product (7.3.6) on the terms
`(s,u)`, `(s',u')`, where `X` is the first factor. -/
def prodSignValue (V c' : ℤ) : ℤˣ := (V * c').negOnePow

/-- The orientation sign of the face maps (7.3.7) on the terms. -/
def faceSignValue : ℤˣ := 1

/-- The orientation sign of the face maps of the obstruction diagrams. -/
def obsFaceSignValue : ℤˣ := 1

/-- The orientation sign of the product of the obstruction diagrams. -/
def obsProdSignValue : ℤˣ := 1

/-! ### Parity identities

Notation for a factor: `V` the virtual dimension of its triple, `i` the total degree in the
augmented complex, `r` the length of the flag, `c` the codimension of the first stratum of the
flag; the cochain degree on that stratum is `i + r - c`. -/

/-- The sign of the pinned product on one shuffle, apart from `(-1)^{inv π}`: the shift sign
`(-1)^{V i'}` of `shiftedProd`, the Eilenberg–Zilber sign `(-1)^{i r'}`, the shift sign
`(-1)^{c (i' + r' - c')}` of `prodComp`, and `prodSignValue`.  Unprimed letters belong to the
first factor, primed ones to the second. -/
def prodTermSign (V i c i' r' c' : ℤ) : ℤˣ :=
  (V * i').negOnePow * (i * r').negOnePow * (c * (i' + r' - c')).negOnePow * prodSignValue V c'

theorem prodTermSign_eq (V i c i' r' c' : ℤ) :
    prodTermSign V i c i' r' c' =
      (V * i' + i * r' + c * (i' + r' - c') + V * c').negOnePow := by
  unfold prodTermSign prodSignValue
  simp only [Int.negOnePow_add]

/-- Associativity: `(x y) w` and `x (y w)` carry the same sign.  The product has virtual
dimension `Vx + Vy + 1`, total degree `ix + iy + 1`, flag length `rx + ry` and codimension
`cx + cy + 1`. -/
theorem prodTermSign_assoc (Vx Vy ix iy iw ry rw cx cy cw : ℤ) :
    prodTermSign Vx ix cx iy ry cy *
        prodTermSign (Vx + Vy + 1) (ix + iy + 1) (cx + cy + 1) iw rw cw =
      prodTermSign Vy iy cy iw rw cw *
        prodTermSign Vx ix cx (iy + iw + 1) (ry + rw) (cy + cw + 1) := by
  simp only [prodTermSign_eq, ← Int.negOnePow_add]
  rw [Int.negOnePow_eq_iff]
  exact ⟨iw + rw - Vx, by ring⟩

/-- A face of the first factor: `(F x) y = F (x y)`.  A face raises the virtual dimension, the
total degree and the codimension by one. -/
theorem prodTermSign_face_left (V i c i' r' c' : ℤ) :
    prodTermSign (V + 1) (i + 1) (c + 1) i' r' c' * faceSignValue =
      prodTermSign V i c i' r' c' * faceSignValue := by
  simp only [prodTermSign_eq, faceSignValue, mul_one]
  rw [Int.negOnePow_eq_iff]
  exact ⟨i' + r', by ring⟩

/-- A face of the second factor: `x (F y) = F (x y)`. -/
theorem prodTermSign_face_right (V i c i' r' c' : ℤ) :
    prodTermSign V i c (i' + 1) r' (c' + 1) * faceSignValue =
      prodTermSign V i c i' r' c' * faceSignValue := by
  simp only [prodTermSign_eq, faceSignValue, mul_one]
  rw [Int.negOnePow_eq_iff]
  exact ⟨V, by ring⟩

/-- `s_*` is multiplicative: on the left the Eilenberg–Zilber sign of the obstruction diagrams
(total degree `i - V` for `s_* x`), the sign of `s_*(x · y) = (-1)^{d |y|} s_* x · s_* y` with
`d = V - c`, and `obsProdSignValue`; on the right the sign of the pinned product. -/
theorem prodTermSign_sStar (V i c i' r' c' : ℤ) :
    ((i - V) * r').negOnePow * ((V - c) * (i' + r' - c')).negOnePow * obsProdSignValue =
      prodTermSign V i c i' r' c' := by
  simp only [prodTermSign_eq, obsProdSignValue, mul_one, ← Int.negOnePow_add]
  rw [Int.negOnePow_eq_iff]
  exact ⟨c * c' - V * c' - c * i' - c * r', by ring⟩

/-- The pushforwards between closed strata: the codimensions drop by `δ` and `δ'`, and the
exterior product satisfies `s_* x · s_* y = (-1)^{δ |s_* y| + d δ'} s_* (x · y)`, `d = V - c`. -/
theorem prodTermSign_push (V i c i' r' c' δ δ' : ℤ) :
    prodTermSign V i (c - δ) i' r' (c' - δ') *
        (δ * (i' + r' - (c' - δ')) + (V - c) * δ').negOnePow =
      prodTermSign V i c i' r' c' := by
  simp only [prodTermSign_eq, ← Int.negOnePow_add]
  rw [Int.negOnePow_eq_iff]
  exact ⟨0, by ring⟩

/-! ### The unsigned components of the face and product maps -/

theorem productSupport_fullSupport {Y₁ Y₂ : Type} [TopologicalSpace Y₁] [CompactSpace Y₁]
    [TopologicalSpace Y₂] [CompactSpace Y₂] :
    productSupport (fullSupport Y₁) (fullSupport Y₂) = fullSupport (Y₁ × Y₂) :=
  Subtype.ext Set.univ_prod_univ

variable {R : Type} [CommRing R]

section Face

variable {X Y ι κ : Type} [TopologicalSpace X] [CompactSpace X] [T2Space X]
  [TopologicalSpace Y] [CompactSpace Y] [T2Space Y] [DecidableEq ι] [Fintype ι] [DecidableEq κ]
  [Fintype κ] {d e : ℤ}

/-- The identification `φ` of `P` with a subatlas of `Q`, followed by the enlargement (4.2.14)
with the cycle `z` of the new obstruction space. -/
def faceComponent (P : GA.Atlas X ι d) (Q : GA.Atlas Y κ e) (hP : GA.UnitsAt P.lab R)
    (hQ : GA.UnitsAt Q.lab R) (S : Set κ) [Fintype ↥S] (hS : GA.RestrictionValid Q S)
    (hQS : GA.UnitsAt (Q.restrict S hS).lab R) (φ : AtlasMap P (Q.restrict S hS))
    (z : (vectorMinus R Q.lab (Finset.univ \ GA.upSet S Finset.univ : Finset κ)).X 0)
    (hz : ((vectorMinus R Q.lab (Finset.univ \ GA.upSet S Finset.univ : Finset κ)).d 0 1).hom
      z = 0) :
    (virtualRel P R hP).obj (fullSupport X) ⟶ (virtualRel Q R hQ).obj (fullSupport Y) :=
  virtualTransport φ R hP hQS ≫ tensorCycle _ _ z hz ≫
    extendVirtualRel Q R hQ S hS hQS (fullSupport Y)

end Face

section Product

variable {X₁ X₂ Y ι κ μ : Type} [TopologicalSpace X₁] [CompactSpace X₁] [T2Space X₁]
  [TopologicalSpace X₂] [CompactSpace X₂] [T2Space X₂] [TopologicalSpace Y] [CompactSpace Y]
  [T2Space Y] [DecidableEq ι] [Fintype ι] [DecidableEq κ] [Fintype κ] [DecidableEq μ] [Fintype μ]
  {d e f : ℤ}

/-- The exterior product of Definition 6.3.2 followed by `faceComponent` for the identification of
the product atlas. -/
def prodComponent (PA : GA.Atlas X₁ ι d) (PB : GA.Atlas X₂ κ e)
    (P : GA.Atlas (X₁ × X₂) (ι ⊕ κ) (d + e)) (hA : GA.UnitsAt PA.lab R)
    (hB : GA.UnitsAt PB.lab R) (hP : GA.UnitsAt P.lab R)
    (ext : RelativeExteriorProduct PA PB P hA hB hP) (Q : GA.Atlas Y μ f)
    (hQ : GA.UnitsAt Q.lab R) (S : Set μ) [Fintype ↥S] (hS : GA.RestrictionValid Q S)
    (hQS : GA.UnitsAt (Q.restrict S hS).lab R) (φ : AtlasMap P (Q.restrict S hS))
    (z : (vectorMinus R Q.lab (Finset.univ \ GA.upSet S Finset.univ : Finset μ)).X 0)
    (hz : ((vectorMinus R Q.lab (Finset.univ \ GA.upSet S Finset.univ : Finset μ)).d 0 1).hom
      z = 0) :
    HA.tensorCx ((virtualRel PA R hA).obj (fullSupport X₁))
        ((virtualRel PB R hB).obj (fullSupport X₂)) ⟶
      (virtualRel Q R hQ).obj (fullSupport Y) :=
  ext.rel (fullSupport X₁) (fullSupport X₂) ≫
    eqToHom (congrArg (virtualRel P R hP).obj productSupport_fullSupport) ≫
    faceComponent P Q hP hQ S hS hQS φ z hz

end Product

end ImplicitAtlas.Full.FA.AugmentedFlow
end
