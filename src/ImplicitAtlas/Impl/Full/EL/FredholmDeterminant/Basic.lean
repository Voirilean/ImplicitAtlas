import ImplicitAtlas.Specs.Full.EL.FredholmDeterminant

/-!
# Basic lemmas for the Fredholm determinant model and the stabilization `Λ ⊕ D`

Placeholder module of card EL05 (Pardon, arXiv:1309.2370v6, B.13 pp. 163–164, C.13.2–3
pp. 192–199, (C.13.4–5), (C.13.21)).  It is the import entry of the implementation directory
of the card and records the definitional unfolding of the two objects that the card re-exports
from `FredholmLine.lean`, together with the projections of the statement `FredholmAnalysis`
onto the statement blocks of the analytic group.  The determinant line is the *real* line
`Hom(Λ^max ker D, Λ^max coker D)`; the *integer* orientation line `fredholmOrientation D` is a
distinct object read from it, and the stabilization acts through `stabilizedValue`.
-/

noncomputable section
namespace ImplicitAtlas.Full.EL

variable {W Y : Type} [NormedAddCommGroup W] [NormedSpace ℝ W] [NormedAddCommGroup Y]
  [NormedSpace ℝ Y]

/-- The real determinant line of `D` is the space of linear maps from the top forms of the
kernel to the top forms of the cokernel, `det ker D ⊗ (det coker D)*` (B.13, C.13.2); this is
the definition of `determinantModel`, by `rfl`. -/
theorem determinantModel_eq_hom (D : W →L[ℝ] Y) :
    determinantModel D =
      (AlternatingMap ℝ (operatorKernel D) ℝ (Fin (Module.finrank ℝ (operatorKernel D))) →ₗ[ℝ]
        AlternatingMap ℝ (operatorCokernel D) ℝ (Fin (Module.finrank ℝ (operatorCokernel D)))) :=
  rfl

/-- The parity carried by the determinant line is the Fredholm index modulo two (B.13). -/
theorem determinantParity_eq (D : W →L[ℝ] Y) : determinantParity D = (operatorIndex D : ZMod 2) :=
  rfl

/-- The stabilized operator `Λ ⊕ D` of (C.13.21), auxiliary directions first, evaluates on
`(a, w)` as `L a + D w`; this is the definition of `stabilizedValue`, by `rfl`. -/
theorem stabilizedValue_apply {F : Type} [AddCommGroup F] [Module ℝ F] (D : W →L[ℝ] Y)
    (L : F →ₗ[ℝ] Y) (a : F) (w : W) : stabilizedValue D L (a, w) = L a + D w :=
  rfl

/-- On the auxiliary summand the stabilization `Λ ⊕ D` is `L`. -/
theorem stabilizedValue_comp_inl {F : Type} [AddCommGroup F] [Module ℝ F] (D : W →L[ℝ] Y)
    (L : F →ₗ[ℝ] Y) : (stabilizedValue D L).comp (LinearMap.inl ℝ F W) = L := by
  ext a
  simp [stabilizedValue_apply]

/-- On the original summand the stabilization `Λ ⊕ D` is `D`. -/
theorem stabilizedValue_comp_inr {F : Type} [AddCommGroup F] [Module ℝ F] (D : W →L[ℝ] Y)
    (L : F →ₗ[ℝ] Y) : (stabilizedValue D L).comp (LinearMap.inr ℝ F W) = D.toLinearMap := by
  ext w
  simp [stabilizedValue_apply]

/-! ### Projections of `FredholmAnalysis` onto the statement blocks of the group -/

/-- Sobolev legality of the geometric inputs (B.1, B.4–B.5, C.1). -/
theorem FredholmAnalysis.sobolev (h : FredholmAnalysis) : SobolevLegalityAnalysis := h.1

/-- End spectrum and decay (B.5, C.11). -/
theorem FredholmAnalysis.asymptotic (h : FredholmAnalysis) : AsymptoticAnalysis := h.2.1

/-- Elliptic regularity, Fredholm indices, weighted comparison (B.5.2, C.4–C.5, C.11). -/
theorem FredholmAnalysis.elliptic (h : FredholmAnalysis) : EllipticFredholmAnalysis := h.2.2.1

/-- Finite dimensional stabilization and determinant charts (C.13.2–3, (C.13.21)). -/
theorem FredholmAnalysis.stabilization (h : FredholmAnalysis) : StabilizationAnalysis :=
  h.2.2.2.1

/-- Integer orientation lines and their tensor interchange (B.13, C.13.2). -/
theorem FredholmAnalysis.integralOrientation (h : FredholmAnalysis) : IntegralOrientationAnalysis :=
  h.2.2.2.2.1

/-- Determinant families over an interval and the transport laws (C.13.3, (C.13.19–22)). -/
theorem FredholmAnalysis.determinantFamilies (h : FredholmAnalysis) : DeterminantFamilyAnalysis :=
  h.2.2.2.2.2.1

/-- Floer linearizations (C.13.2–5). -/
theorem FredholmAnalysis.floerLinearization (h : FredholmAnalysis) : FloerLinearizationAnalysis :=
  h.2.2.2.2.2.2.1

theorem FredholmAnalysis.floerDerivative (h : FredholmAnalysis) : FloerDerivativeAnalysis :=
  h.2.2.2.2.2.2.2.1

theorem FredholmAnalysis.floerSection (h : FredholmAnalysis) : FloerSectionAnalysis :=
  h.2.2.2.2.2.2.2.2.1

theorem FredholmAnalysis.floerEnd (h : FredholmAnalysis) : FloerEndAnalysis :=
  h.2.2.2.2.2.2.2.2.2.1

theorem FredholmAnalysis.floerConnection (h : FredholmAnalysis) : FloerConnectionAnalysis :=
  h.2.2.2.2.2.2.2.2.2.2.1

theorem FredholmAnalysis.floerCoordinate (h : FredholmAnalysis) : FloerCoordinateAnalysis :=
  h.2.2.2.2.2.2.2.2.2.2.2.1

theorem FredholmAnalysis.floerMap (h : FredholmAnalysis) : FloerMapAnalysis :=
  h.2.2.2.2.2.2.2.2.2.2.2.2.1

/-- Floer relative class; this block is already proved on the main line
(`floerRelativeAnalysis`). -/
theorem FredholmAnalysis.floerRelative (h : FredholmAnalysis) : FloerRelativeAnalysis :=
  h.2.2.2.2.2.2.2.2.2.2.2.2.2.1

theorem FredholmAnalysis.floerThickening (h : FredholmAnalysis) : FloerThickeningAnalysis :=
  h.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1

theorem FredholmAnalysis.floerTopology (h : FredholmAnalysis) : FloerTopologyAnalysis :=
  h.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1

theorem FredholmAnalysis.floerTube (h : FredholmAnalysis) : FloerTubeAnalysis :=
  h.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1

/-- Floer–Hofer kernel gluing with coherent orientations (C.13.2–5, (C.13.21)–(C.13.24)). -/
theorem FredholmAnalysis.floerHofer (h : FredholmAnalysis) : FloerHoferAnalysis :=
  h.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2

/-- The conjuncts of `FredholmAnalysis` collected in the order of the definition. -/
theorem fredholmAnalysis_iff :
    FredholmAnalysis ↔
      SobolevLegalityAnalysis ∧
        AsymptoticAnalysis ∧
        EllipticFredholmAnalysis ∧
        StabilizationAnalysis ∧
        IntegralOrientationAnalysis ∧
        DeterminantFamilyAnalysis ∧
        FloerLinearizationAnalysis ∧
        FloerDerivativeAnalysis ∧
        FloerSectionAnalysis ∧
        FloerEndAnalysis ∧
        FloerConnectionAnalysis ∧
        FloerCoordinateAnalysis ∧
        FloerMapAnalysis ∧
        FloerRelativeAnalysis ∧
        FloerThickeningAnalysis ∧
        FloerTopologyAnalysis ∧
        FloerTubeAnalysis ∧
        FloerHoferAnalysis :=
  Iff.rfl

end ImplicitAtlas.Full.EL
end
