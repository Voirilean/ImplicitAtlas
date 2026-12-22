import ImplicitAtlas.Specs.TwoChart


noncomputable section
namespace ImplicitAtlas

variable {Z : Type} [TopologicalSpace Z] {a b : ℕ}
  (f : C(Z, VFC.Rn a)) (g : C(Z, VFC.Rn b))


theorem verify_d04_dnc (p : (VFC.Rn a × VFC.Rn b) × unitInterval × Z) :
    p ∈ doubleDeformation f g ↔
  f p.2.2 = (p.2.1 : ℝ) • p.1.1 ∧
  g p.2.2 = (1 - (p.2.1 : ℝ)) • p.1.2 := Iff.rfl

theorem verify_d04_proj (p : ↥(doubleDeformation f g)) :
    obstruction f g p = p.val.1 := rfl

theorem verify_d04_One (p : (↥{z : Z | g z = 0} × VFC.Rn b)) :
    (atOne f g p).val = ((f p.1.val, p.2), 1, p.1.val) := rfl

theorem verify_d04_Zero (p : (VFC.Rn a × ↥{z : Z | f z = 0})) :
    (atZero f g p).val = ((p.1, g p.2.val), 0, p.2.val) := rfl

end ImplicitAtlas
end
