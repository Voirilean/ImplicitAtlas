import VirtualFundamentalClass.Specs.BundleOrientation

/-!
# Deformation to the normal cone for two charts

Pardon, §2.3.4, (2.3.11), (2.3.14) and (2.3.15). The overlap is `Z`.
We keep its two zero sets as subspaces, before identifying them with
footprints by Definition 3.1.1, compatibility (v), for trivial groups.
-/

noncomputable section
namespace ImplicitAtlas

variable {Z : Type} [TopologicalSpace Z] {a b : ℕ}
  (f : C(Z, VFC.Rn a)) (g : C(Z, VFC.Rn b))

/-- The subspace of obstruction vectors, interval parameter and overlap point
satisfying the two equations of (2.3.11). -/
def doubleDeformation : Set ((VFC.Rn a × VFC.Rn b) × unitInterval × Z) :=
  {p | f p.2.2 = (p.2.1 : ℝ) • p.1.1 ∧
       g p.2.2 = (1 - (p.2.1 : ℝ)) • p.1.2}

/-- Projection to the two obstruction vectors. -/
def obstruction : C(↥(doubleDeformation f g), VFC.Rn a × VFC.Rn b) where
  toFun p := p.val.1
  continuous_toFun := continuous_subtype_val.fst

/-- Inclusion (2.3.14) of the fibre at one. The second vector is free. -/
def atOne : C(↥{z : Z | g z = 0} × VFC.Rn b, ↥(doubleDeformation f g)) where
  toFun p := ⟨((f p.1.val, p.2), 1, p.1.val), by
    have hg : g p.1.val = 0 := p.1.property
    simp [doubleDeformation, hg]⟩
  continuous_toFun := by fun_prop

/-- Inclusion (2.3.15) of the fibre at zero. The first vector is free. -/
def atZero : C(VFC.Rn a × ↥{z : Z | f z = 0}, ↥(doubleDeformation f g)) where
  toFun p := ⟨((p.1, g p.2.val), 0, p.2.val), by
    have hf : f p.2.val = 0 := p.2.property
    simp [doubleDeformation, hf]⟩
  continuous_toFun := by fun_prop

end ImplicitAtlas
end
