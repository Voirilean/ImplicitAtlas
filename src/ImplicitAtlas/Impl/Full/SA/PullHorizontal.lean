import Mathlib
import ImplicitAtlas.Specs.Full.SA.PullColumns
import ImplicitAtlas.Impl.Full.SA.PullFaces

/-!
# The signed pullback commutes with the Čech horizontal differential

Pardon, arXiv:1309.2370v6, Remark A.4.1 and footnote 42 (p. 119); Definitions A.9.2–4
(pp. 130–131), formulas (A.9.1)–(A.9.2).  For an arbitrary map `g : I → J` of linearly ordered
index types, arbitrary commutative coefficients `R`, and a `PullDatum g A B` (coefficient maps
`B(g S) → A(S)` natural in `S`), the signed pullback `column` of `PullColumns` commutes with the
horizontal differential:

`D.column (p+1) i (B.horizontal p i x) = A.horizontal p i (D.column p i x)`  (`column_horizontal`).

No monotonicity, no injectivity of `g`, no finiteness of the index types, and no invertibility
of `2` is used.  The proof follows `cechHorizontal_refineCol` of `Specs.CechRefinement`
(the rational, `Fin n` case):

* `pullAtom D p i x T S`: the component `x_S` (for `S ⊆ g(T)`, `|S| = p+1`) first restricted
  to `B(g T)` and then mapped by `D.app T`; zero otherwise;
* `face_left`: the face of `T` deleting `a`, pulled back, equals a sum of atoms
  (naturality of `D.app` and `B.map_comp`);
* `face_right`: the horizontal differential of `B` at `g(T)`, followed by `D.app T`, equals a sum
  of atoms with the signs `faceSign ℤ (g T) b`;
* the coefficients agree by `pullSign_face` (`PullFaces`).

The signs `faceSign R` of an arbitrary commutative ring are integer signs acting through `ℤ`
(`faceSign_smul`, `neg_one_pow_smul`), so all counting is done in `ℤ`.
-/

open CategoryTheory

noncomputable section
namespace ImplicitAtlas.Full.SA

section Signs

variable {R : Type} [CommRing R] {M : Type} [AddCommGroup M] [Module R M]

/-- A sign `(-1)^n` of `R` acts as the integer sign `(-1)^n`. -/
theorem neg_one_pow_smul (n : ℕ) (m : M) : ((-1 : R) ^ n) • m = ((-1 : ℤ) ^ n) • m := by
  rw [← Int.cast_smul_eq_zsmul R]
  push_cast
  rfl

/-- The face sign over `R` acts as the integer face sign. -/
theorem faceSign_smul {I : Type} [LinearOrder I] (T : Finset I) (a : I) (m : M) :
    faceSign R T a • m = faceSign ℤ T a • m := by
  unfold faceSign
  exact neg_one_pow_smul _ _

end Signs

/-- Grouping a family of integer multiples by the value of a map. -/
theorem sum_fiber_int {α β M : Type*} [DecidableEq β] [AddCommGroup M]
    (B : Finset α) (S : Finset β) (φ : α → β) (hφ : ∀ b ∈ B, φ b ∈ S) (s : α → ℤ)
    (atom : β → M) :
    ∑ b ∈ B, s b • atom (φ b) = ∑ R ∈ S, (∑ b ∈ B, if φ b = R then s b else 0) • atom R := by
  simp_rw [Finset.sum_smul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun b hb => ?_
  simp_rw [ite_smul, zero_smul]
  rw [Finset.sum_ite_eq, if_pos (hφ b hb)]

namespace PullDatum

variable {I J : Type} [LinearOrder I] [LinearOrder J]
    {R : Type} [CommRing R] {g : I → J}
    {A : FaceSystem R I} {B : FaceSystem R J} (D : PullDatum g A B)

omit [LinearOrder I] in
/-- Naturality of `D.app` on elements: restricting after `D.app S` is `D.app T` after
restricting. -/
theorem app_natural_apply {S T : Finset I} (h : S ⊆ T) (i : ℤ)
    (z : (B.obj (S.image g)).X i) :
    (A.map S T h).f i ((D.app S).f i z) =
      (D.app T).f i ((B.map _ _ (Finset.image_subset_image h)).f i z) := by
  have h1 := congrArg (fun φ => (φ.f i) z) (D.naturality S T h)
  simp only [HomologicalComplex.comp_f, ModuleCat.comp_apply] at h1
  exact h1.symm

/-- The component `x_S` (for `S ⊆ g T` of the right size) restricted to `B(g T)` and mapped by
`D.app T` into `A(T)`; zero for the other `S`. -/
def pullAtom (p : ℕ) (i : ℤ) (x : B.Column p i) (T : Finset I) (S : Finset J) :
    (A.obj T).X i :=
  if hS : S.card = p + 1 ∧ S ⊆ T.image g then
    (D.app T).f i ((B.map S (T.image g) hS.2).f i (x ⟨S, hS.1⟩))
  else 0

omit [LinearOrder I] in
theorem pullAtom_eq {p : ℕ} {i : ℤ} (x : B.Column p i) (T : Finset I) {S : Finset J}
    (hS : S.card = p + 1) (hST : S ⊆ T.image g) :
    D.pullAtom p i x T S = (D.app T).f i ((B.map S (T.image g) hST).f i (x ⟨S, hS⟩)) := by
  unfold pullAtom
  rw [dif_pos ⟨hS, hST⟩]

/-- The faces of `T` deleting a point, weighted by an integer, grouped by the image face. -/
theorem face_left (p : ℕ) (i : ℤ) (x : B.Column p i) (T U : Finset I) (hUT : U ⊆ T)
    (hU : U.card = p + 1) (c : ℤ) :
    c • (A.map U T hUT).f i (D.column p i x ⟨U, hU⟩) =
      ∑ S ∈ (T.image g).powersetCard (p + 1),
        (if U.image g = S then c * pullSign g U else 0) • D.pullAtom p i x T S := by
  rw [column_apply]
  by_cases e : (U.image g).card = p + 1
  · rw [dif_pos e]
    have hsub : U.image g ⊆ T.image g := Finset.image_subset_image hUT
    have hmem : U.image g ∈ (T.image g).powersetCard (p + 1) :=
      Finset.mem_powersetCard.mpr ⟨hsub, e⟩
    simp_rw [ite_smul, zero_smul]
    rw [Finset.sum_ite_eq, if_pos hmem, map_zsmul, smul_smul, pullAtom_eq D x T e hsub,
      app_natural_apply D hUT i]
  · rw [dif_neg e, map_zero, smul_zero]
    symm
    refine Finset.sum_eq_zero fun S hS => ?_
    have : U.image g ≠ S := fun h' => e (by rw [h']; exact (Finset.mem_powersetCard.mp hS).2)
    rw [if_neg this, zero_smul]

omit [LinearOrder I] in
/-- The horizontal differential of `B` at the simplex `g T`, mapped by `D.app T`. -/
theorem face_right (p : ℕ) (i : ℤ) (x : B.Column p i) (T : Finset I)
    (e' : (T.image g).card = p + 1 + 1) :
    (D.app T).f i (B.horizontal p i x ⟨T.image g, e'⟩) =
      ∑ S ∈ (T.image g).powersetCard (p + 1),
        (∑ b ∈ T.image g, if (T.image g).erase b = S then faceSign ℤ (T.image g) b else 0) •
          D.pullAtom p i x T S := by
  rw [FaceSystem.horizontal_apply, map_sum]
  have hterm : ∀ b : ↥(T.image g),
      (D.app T).f i (((-1 : R) ^ ((T.image g).filter (fun c => c < b.val)).card) •
        (B.map ((T.image g).erase b.val) (T.image g) (Finset.erase_subset _ _)).f i
          (x ⟨(T.image g).erase b.val, by
            rw [Finset.card_erase_of_mem b.property, e']; rfl⟩)) =
      faceSign ℤ (T.image g) b.val • D.pullAtom p i x T ((T.image g).erase b.val) := by
    intro b
    have hc : ((T.image g).erase b.val).card = p + 1 := by
      rw [Finset.card_erase_of_mem b.property, e']; rfl
    rw [neg_one_pow_smul, map_zsmul, pullAtom_eq D x T hc (Finset.erase_subset _ _)]
    rfl
  rw [Finset.sum_congr rfl fun b _ => hterm b]
  rw [Finset.sum_coe_sort (T.image g) (fun b => faceSign ℤ (T.image g) b •
    D.pullAtom p i x T ((T.image g).erase b))]
  exact sum_fiber_int (T.image g) ((T.image g).powersetCard (p + 1)) (fun b => (T.image g).erase b)
    (fun b hb => Finset.mem_powersetCard.mpr ⟨Finset.erase_subset _ _, by
      rw [Finset.card_erase_of_mem hb, e']; rfl⟩)
    (fun b => faceSign ℤ (T.image g) b) (D.pullAtom p i x T)

/-- **The signed pullback commutes with the horizontal (Čech) differential** (Pardon A.4
footnote 42, Definition A.9.4): `g` is arbitrary, the coefficients are an arbitrary commutative
ring, the index types are arbitrary linear orders. -/
theorem column_horizontal (p : ℕ) (i : ℤ) (x : B.Column p i) :
    D.column (p + 1) i (B.horizontal p i x) = A.horizontal p i (D.column p i x) := by
  funext T
  have hr : ∀ S ∈ (T.val.image g).powersetCard (p + 1), S.card + 1 = T.val.card := by
    intro S hS
    rw [(Finset.mem_powersetCard.mp hS).2, T.property]
  have hR : A.horizontal p i (D.column p i x) T =
      ∑ S ∈ (T.val.image g).powersetCard (p + 1),
        (∑ a ∈ T.val, if (T.val.erase a).image g = S then
          faceSign ℤ T.val a * pullSign g (T.val.erase a) else 0) • D.pullAtom p i x T.val S := by
    rw [FaceSystem.horizontal_apply]
    calc _ = ∑ a : ↥T.val, ∑ S ∈ (T.val.image g).powersetCard (p + 1),
          (if (T.val.erase a.val).image g = S then
            faceSign ℤ T.val a.val * pullSign g (T.val.erase a.val) else 0) •
            D.pullAtom p i x T.val S :=
          Finset.sum_congr rfl fun a _ => by
            rw [neg_one_pow_smul]
            exact D.face_left p i x T.val (T.val.erase a.val) (Finset.erase_subset _ _) _ _
      _ = ∑ S ∈ (T.val.image g).powersetCard (p + 1), ∑ a : ↥T.val,
          (if (T.val.erase a.val).image g = S then
            faceSign ℤ T.val a.val * pullSign g (T.val.erase a.val) else 0) •
            D.pullAtom p i x T.val S := Finset.sum_comm
      _ = _ := by
          refine Finset.sum_congr rfl fun S _ => ?_
          rw [← Finset.sum_smul]
          congr 1
          exact Finset.sum_coe_sort T.val (fun a => if (T.val.erase a).image g = S then
            faceSign ℤ T.val a * pullSign g (T.val.erase a) else 0)
  rw [hR, column_apply]
  by_cases e' : (T.val.image g).card = p + 1 + 1
  · rw [dif_pos e', face_right D p i x T.val e', Finset.smul_sum]
    refine Finset.sum_congr rfl fun S hS => ?_
    rw [smul_smul]
    congr 1
    rw [pullSign_face g T.val S (hr S hS), if_pos (by rw [e', T.property]), Finset.mul_sum]
    refine Finset.sum_congr rfl fun b _ => ?_
    split_ifs <;> simp
  · rw [dif_neg e']
    symm
    refine Finset.sum_eq_zero fun S hS => ?_
    rw [pullSign_face g T.val S (hr S hS), if_neg (by rw [T.property]; exact e'), zero_smul]

end PullDatum

end ImplicitAtlas.Full.SA
end
