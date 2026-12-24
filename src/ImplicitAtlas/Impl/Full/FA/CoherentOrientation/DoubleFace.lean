import ImplicitAtlas.Impl.Full.FA.CoherentOrientation.Basic

noncomputable section
namespace ImplicitAtlas.Full.FA
open scoped Classical
set_option maxHeartbeats 1000000

/-- Changing the parity by one exchanges two ordered normal factors. -/
theorem paritySign_opposite {a b : ℤ} (h : (a - b) % 2 = 1) :
    paritySign a = -paritySign b := by
  unfold paritySign
  split <;> split <;> omega

/-- (7.2.6): product-product. The Koszul contribution of the
leftmost factor is its virtual dimension k + gr(p') - gr(p) - 1. -/
theorem product_product_sign (k l g h : ℤ) :
    paritySign (k + g) * paritySign (l - k + h) * paritySign (k + h - g - 1) =
      -(paritySign (l + g) * paritySign (k + g)) := by
  rw [← paritySign_mul, ← paritySign_mul, ← paritySign_mul]
  apply paritySign_opposite
  omega

/-- (7.2.7): deletion in the left factor before or after splitting.
The index of the split after deletion is l - 1. -/
theorem face_product_sign (k l g : ℤ) :
    paritySign (l + g) * paritySign (k + g + 1) =
      -(paritySign (k + g + 1) * paritySign (l - 1 + g)) := by
  rw [← paritySign_mul, ← paritySign_mul]
  apply paritySign_opposite
  omega

/-- (7.2.8): deletion in the right factor carries the Koszul factor
of the left virtual dimension and the single face minus sign. -/
theorem product_face_sign (k l g h : ℤ) :
    paritySign (k + g) * paritySign (l - k + h + 1) * paritySign (k + h - g - 1) =
      -(paritySign (l + g + 1) * paritySign (k + g)) := by
  rw [← paritySign_mul, ← paritySign_mul, ← paritySign_mul]
  apply paritySign_opposite
  omega

/-- (7.2.9): both orders of deleting two distinct actual vertices. -/
theorem face_face_sign (k l g : ℤ) :
    paritySign (k + g + 1) * paritySign (l - 1 + g + 1) =
      -(paritySign (l + g + 1) * paritySign (k + g + 1)) := by
  rw [← paritySign_mul, ← paritySign_mul]
  apply paritySign_opposite
  omega

namespace CornerAtlas
variable {Z : SemiBase.{0}} {P : Generators.{0, 0} Z}
  {D : FlowCategoryDiagram Z P} {A : CornerAtlas D}

theorem same_path_not_diamond (t : FlowTriple P) (s s₁ s₂ : D.X.Strata t) :
    ¬ BoundaryDiamond t s s₁ s₁ s₂ := fun h => h.2.2.2.2 rfl

theorem self_not_face (t : FlowTriple P) (s : D.X.Strata t) :
    ¬ FaceIncidence t s s := by
  intro h
  have hc := h.2.2
  omega

theorem diamond_codimension (t : FlowTriple P) {s s₁ s₁' s₂ : D.X.Strata t}
    (h : BoundaryDiamond t s s₁ s₁' s₂) : s₂.codim = s.codim + 2 := by
  have h1 := h.1.2.2
  have h2 := h.2.2.1.2.2
  omega

/-- This is the genuine sign for the ordered elementary operations,
with the actual left triple's virtual dimension as the Koszul exponent. -/
theorem left_virtualDimension (t : FlowTriple P) (k : Fin (t.n + 1))
    (q : P.gen (Z.vertexAt t.σ k))
    (hl : 0 < k.val ∨ P.action _ t.p < P.action _ q) :
    (t.left k q hl).vdim =
      (k.val : ℤ) + P.grade (Z.vertexAt t.σ k) q - P.grade (Z.vertex t.σ) t.p - 1 := by
  have hp := congrArg (fun u : P.total => P.grade u.1 u.2) (t.left_p_total k q hl)
  have hq := congrArg (fun u : P.total => P.grade u.1 u.2) (t.left_q_total k q hl)
  have hn := t.left_n k q hl
  change P.grade _ (t.left k q hl).p = P.grade _ t.p at hp
  change P.grade _ (t.left k q hl).q = P.grade _ q at hq
  unfold FlowTriple.vdim
  rw [hp,hq]
  omega

/-- Product-product with the actual split point and the actual
left triple, not a freely chosen Koszul exponent. -/
theorem product_product_actual (t : FlowTriple P) (k l : Fin (t.n + 1))
    (q : P.gen (Z.vertexAt t.σ k))
    (hl : 0 < k.val ∨ P.action _ t.p < P.action _ q) :
    paritySign ((k.val : ℤ) + P.grade _ t.p) *
      paritySign ((l.val : ℤ) - k.val + P.grade _ q) *
      paritySign (t.left k q hl).vdim =
        -(paritySign ((l.val : ℤ) + P.grade _ t.p) *
          paritySign ((k.val : ℤ) + P.grade _ t.p)) := by
  rw [left_virtualDimension]
  exact product_product_sign _ _ _ _

/-- Product-face in the right factor with the same actual dimension
and split generators as the MF flow triple. -/
theorem product_face_actual (t : FlowTriple P) (k l : Fin (t.n + 1))
    (q : P.gen (Z.vertexAt t.σ k))
    (hl : 0 < k.val ∨ P.action _ t.p < P.action _ q) :
    paritySign ((k.val : ℤ) + P.grade _ t.p) *
      paritySign ((l.val : ℤ) - k.val + P.grade _ q + 1) *
      paritySign (t.left k q hl).vdim =
        -(paritySign ((l.val : ℤ) + P.grade _ t.p + 1) *
          paritySign ((k.val : ℤ) + P.grade _ t.p)) := by
  rw [left_virtualDimension]
  exact product_face_sign _ _ _ _

/-- Two ordered outward-normal removals on an integral oriented
quadrant can be nonzero and opposite. This is the elementary
orientation-line model, not a constructed Floer moduli space. -/
theorem integral_normal_square_regression :
    ∃ (a b c d : ℤ ≃ₗ[ℤ] ℤ),
      b (a 1) ≠ 0 ∧ d (c 1) ≠ 0 ∧ b (a 1) = -(d (c 1)) := by
  refine ⟨LinearEquiv.refl ℤ ℤ, LinearEquiv.refl ℤ ℤ,
    LinearEquiv.refl ℤ ℤ, LinearEquiv.neg ℤ, ?_⟩
  norm_num

variable (c : CoherentOrientation A)

/-- The actual fibrewise boundary map is invertible, so a nonzero
orientation stays nonzero along one genuine face. -/
theorem boundary_ne_zero (t : FlowTriple P) (s s₁ : D.X.Strata t)
    (h : FaceIncidence t s₁ s) (ν : ∀ x : CornerSpace D t s, ↥((c.O t s).fiber x))
    (x : D.X.obj t) (hx : (D.stratification t).level x ≤ s₁)
    (hn : ν ⟨x,hx.trans h.1⟩ ≠ 0) :
    c.d t s ν s₁ h.1 x hx ≠ 0 := by
  rw [c.boundaryReadout t s s₁ h ν x hx]
  intro he
  apply hn
  apply (c.boundaryIso t s s₁ h x hx).injective
  simpa only [map_zero] using he

/-- Regression of the old impossible same-path condition: each genuine
two-step path preserves nonzero orientations; it is the other order
that receives the opposite sign, not the same path. -/
theorem same_path_nonzero (t : FlowTriple P) (s s₁ s₂ : D.X.Strata t)
    (h₁ : FaceIncidence t s₁ s) (h₂ : FaceIncidence t s₂ s₁)
    (ν : ∀ x : CornerSpace D t s, ↥((c.O t s).fiber x))
    (x : D.X.obj t) (hx : (D.stratification t).level x ≤ s₂)
    (hn : ν ⟨x,(hx.trans h₂.1).trans h₁.1⟩ ≠ 0) :
    c.d t s₁ (fun y : CornerSpace D t s₁ => c.d t s ν s₁ h₁.1 y.val y.property) s₂ h₂.1 x hx ≠ 0 := by
  apply boundary_ne_zero c t s₁ s₂ h₂
  exact boundary_ne_zero c t s s₁ h₁ ν x (hx.trans h₂.1) hn

/-- On a real diamond both orders are precisely the two compositions of
the actual fibre isomorphisms. Exchange of the normals is the sign. -/
theorem paired_boundary_isos (t : FlowTriple P) (s s₁ s₁' s₂ : D.X.Strata t)
    (h : BoundaryDiamond t s s₁ s₁' s₂)
    (ν : ∀ x : CornerSpace D t s, ↥((c.O t s).fiber x))
    (x : D.X.obj t) (hx : (D.stratification t).level x ≤ s₂) :
    c.boundaryIso t s₁ s₂ h.2.2.1 x hx
      (c.boundaryIso t s s₁ h.1 x (hx.trans h.2.2.1.1)
        (ν ⟨x,(hx.trans h.2.2.1.1).trans h.1.1⟩)) =
    -(c.boundaryIso t s₁' s₂ h.2.2.2.1 x hx
      (c.boundaryIso t s s₁' h.2.1 x (hx.trans h.2.2.2.1.1)
        (ν ⟨x,(hx.trans h.2.2.2.1.1).trans h.2.1.1⟩))) := by
  have he := c.doubleFace t s ν s₁ s₁' s₂ h.1.1 h.2.1.1 h.2.2.1.1 h.2.2.2.1.1 h x hx
  rw [c.boundaryReadout t s₁ s₂ h.2.2.1, c.boundaryReadout t s₁' s₂ h.2.2.2.1,
    c.boundaryReadout t s s₁ h.1, c.boundaryReadout t s s₁' h.2.1] at he
  exact he

end CornerAtlas
end ImplicitAtlas.Full.FA
end
