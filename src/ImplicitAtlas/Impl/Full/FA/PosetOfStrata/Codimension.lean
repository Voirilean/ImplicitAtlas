import ImplicitAtlas.Specs.Full.FA.PosetOfStrata

/-! # Codimension and top strata (Pardon, Definition 7.1.7)
The product adds a break. An inner face adds one omitted vertex.
Both operations therefore send top inputs to codimension one.
-/

noncomputable section
namespace ImplicitAtlas.Full.FA.FModule.Strata
open CategoryTheory MonoidalCategory

universe v u w w'
variable {Z : SemiBase.{w}} {P : Generators.{w', w} Z} {C : Type u}
  [Category.{v} C] [MonoidalCategory C] (W : FModule C P)
  (t : FlowTriple P) (k : Fin (t.n+1))

section Product
variable (q : P.gen (Z.vertexAt t.σ k))
    (hl : 0 < k.val ∨ P.action _ t.p < P.action _ q)
    (hr : k.val < t.n ∨ P.action _ q < P.action _ t.q)
    (a : Strata W (t.left k q hl)) (b : Strata W (t.right k q hr))

/-- Evaluation of the categorical multiplication on a pair of strata. -/
theorem product_apply :
    PartOrd.asOrderHom (W.strataModule.prod t k q hl hr)
      ((PartOrd.tensorEquiv (W.strataModule.obj (t.left k q hl))
        (W.strataModule.obj (t.right k q hr))).symm (a,b)) =
    product W t k q hl hr a b := by
  let e := PartOrd.tensorEquiv (W.strataModule.obj (t.left k q hl))
    (W.strataModule.obj (t.right k q hr))
  change product W t k q hl hr (e (e.symm (a,b))).1 (e (e.symm (a,b))).2 = _
  rw [e.apply_symm_apply]

theorem codim_product :
    (product W t k q hl hr a b).codim = a.codim + b.codim + 1 := by
  have ha := a.1.ell_le
  have hb := b.1.ell_le
  rw [FlowTriple.left_n] at ha
  rw [FlowTriple.right_n] at hb
  have := a.1.m_pos
  have := b.1.m_pos
  change (a.1.m + b.1.m - 1) + (t.n - (a.1.ell + b.1.ell)) =
    (a.1.m - 1 + (k.val - a.1.ell)) + (b.1.m - 1 + (t.n - k.val - b.1.ell)) + 1
  omega

/-- At the top pair exactly one multiplication merges the two factors.
No positivity of the two simplex dimensions is needed. -/
theorem product_top_step (ha : W.Supp (t.left k q hl)) (hb : W.Supp (t.right k q hr)) :
    (FlowFactors.toTop (product W t k q hl hr
      (top W _ ha) (top W _ hb)).1).IsProd := by
  constructor
  · rfl
  · change t.n = k.val + (t.n - k.val)
    omega

end Product

section Face
variable (h0 : 0 < k.val) (hn : k.val < t.n) (a : Strata W (t.omit k h0 hn))

theorem innerFace_apply :
    PartOrd.asOrderHom (W.strataModule.face t k h0 hn) a = innerFace W t k h0 hn a := rfl

theorem codim_innerFace : (innerFace W t k h0 hn a).codim = a.codim + 1 := by
  have ha := a.1.ell_le
  rw [FlowTriple.omit_n] at ha
  change (a.1.m - 1) + (t.n - a.1.ell) =
    (a.1.m - 1) + (t.n - 1 - a.1.ell) + 1
  omega

/-- The image of the top face has precisely the specified missing vertex. -/
theorem innerFace_top_step (ha : W.Supp (t.omit k h0 hn)) :
    (FlowFactors.toTop (innerFace W t k h0 hn (top W _ ha)).1).IsFace := by
  constructor
  · rfl
  · change t.n = t.n - 1 + 1
    omega

end Face
end ImplicitAtlas.Full.FA.FModule.Strata
end
