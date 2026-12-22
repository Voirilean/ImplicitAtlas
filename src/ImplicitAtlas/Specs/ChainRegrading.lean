import Mathlib

/-! Regrading for Pardon (2.3.12) and (4.2.4). The chain degree is
nonnegative, but neither the virtual dimension nor the cochain degree
is restricted to be nonnegative. -/

open CategoryTheory CategoryTheory.Limits
noncomputable section
namespace ImplicitAtlas

/-- The chain arrow from n+1 to n becomes a cochain arrow of degree one. -/
def chainIndex (m : ℤ) : (ComplexShape.down ℕ).Embedding (ComplexShape.up ℤ) where
  f n := m - (n : ℤ)
  injective_f := by
    intro i j h
    change m - (i : ℤ) = m - (j : ℤ) at h
    omega
  rel := by
    intro i j h
    rw [ComplexShape.down_Rel] at h
    rw [ComplexShape.up_Rel]
    change m - (i : ℤ) + 1 = m - (j : ℤ)
    omega

/-- Place the rational chain complex in cochain degrees at most m,
extending by zero beyond m. -/
def chainRegrade (m : ℤ) :
    ChainComplex (ModuleCat.{0} ℚ) ℕ ⥤ CochainComplex (ModuleCat.{0} ℚ) ℤ :=
  (chainIndex m).extendFunctor (ModuleCat.{0} ℚ)

variable (m : ℤ)

/-- At a degree in the image we recover the original chain group. -/
def chainRegradeIso (K : ChainComplex (ModuleCat.{0} ℚ) ℕ) (n : ℕ) :
    ((chainRegrade m).obj K).X (m - (n : ℤ)) ≅ K.X n :=
  K.extendXIso (chainIndex m) (i := n) rfl

/-- Under these identifications the differential is the original boundary. -/
theorem chainRegrade_d (K : ChainComplex (ModuleCat.{0} ℚ) ℕ) (i j : ℕ) :
    ((chainRegrade m).obj K).d (m - (i : ℤ)) (m - (j : ℤ)) =
      (chainRegradeIso m K i).hom ≫ K.d i j ≫ (chainRegradeIso m K j).inv :=
  K.extend_d_eq (chainIndex m) (i := i) (j := j) rfl rfl

/-- A negative chain degree gives the zero object, even if m is negative. -/
theorem chainRegrade_high (q : ℤ) (K : ChainComplex (ModuleCat.{0} ℚ) ℕ)
    (h : m < q) : IsZero (((chainRegrade m).obj K).X q) := by
  apply K.isZero_extend_X (chainIndex m) q
  intro n
  change m - (n : ℤ) ≠ q
  omega

instance (m : ℤ) : (chainRegrade m).PreservesZeroMorphisms := by
  unfold chainRegrade
  infer_instance

end ImplicitAtlas
end
