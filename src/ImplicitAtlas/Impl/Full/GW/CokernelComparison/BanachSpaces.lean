import ImplicitAtlas.Impl.Full.GW.CokernelComparison.OperatorExt

/-!
# Bounded CLM extension `sobolevOp` and `IsSobolevValue` characterization

Wraps `Source H k p hp` and `FormSpace H k p hp` as Banach spaces `SourceBanach` and `FormBanach`,
extends `linearizedDbar c` uniquely from smooth directions to a bounded linear operator
`sobolevOp : SourceBanach H k p hadm →L[ℝ] FormBanach H k p hp`, characterizes `IsSobolevValue`,
and proves parts 1 and 2 of `SobolevFredholm`.
-/

noncomputable section

open scoped Manifold ContDiff ENNReal BigOperators Topology
open Set Filter MeasureTheory
open ImplicitAtlas.Full ImplicitAtlas.Full.EL ImplicitAtlas.Full.GW ImplicitAtlas.Full.GW.Vertical
open ImplicitAtlas.Full.GW.Vertical.Impl
open ImplicitAtlas.Full.EL.Impl.SobolevChartBanach
open ImplicitAtlas.Full.EL.Impl.SobolevChartCalculus

namespace ImplicitAtlas.Impl.Full.GW.CokernelComparison

variable {g n : ℕ} {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V]
  {X : Type} [TopologicalSpace X] [ChartedSpace V X] {W : ClosedSymplectic V X}
  {atlas : ThickeningAtlas} {J : TameJ W} {β : H₂ X}
  {ι : Type} [Fintype ι] {α : ι → ThickeningDatum g n atlas J}
  {a : ThickenedMap J β α}

/-- Banach space wrapper for `Source H k p hp` when `AdmissibleExponents k p`. -/
def SourceBanach (H : Cover a) (k : ℕ) (p : ℝ) (hadm : AdmissibleExponents k p) : Type :=
  Source H k p (admissible_isSobolevExponent hadm)

instance instNormedAddCommGroupSourceBanach (H : Cover a) (k : ℕ) (p : ℝ)
    (hadm : AdmissibleExponents k p) : NormedAddCommGroup (SourceBanach H k p hadm) :=
  letI : FiniteDimensional ℝ V := W.symp.finite
  (sourceFamily H k p (admissible_isSobolevExponent hadm)).group

instance instNormedSpaceSourceBanach (H : Cover a) (k : ℕ) (p : ℝ)
    (hadm : AdmissibleExponents k p) : NormedSpace ℝ (SourceBanach H k p hadm) :=
  letI : FiniteDimensional ℝ V := W.symp.finite
  (sourceFamily H k p (admissible_isSobolevExponent hadm)).space

instance instCompleteSpaceSourceBanach (H : Cover a) (k : ℕ) (p : ℝ)
    (hadm : AdmissibleExponents k p) : CompleteSpace (SourceBanach H k p hadm) :=
  letI : FiniteDimensional ℝ V := W.symp.finite
  (sourceFamily H k p (admissible_isSobolevExponent hadm)).complete (admissible_pointwise hadm)

def sourceBanachVal (H : Cover a) (k : ℕ) (p : ℝ) (hadm : AdmissibleExponents k p) :
    SourceBanach H k p hadm →ₗ[ℝ] Directions a :=
  sourceVal H k p (admissible_isSobolevExponent hadm)

def sourceBanachMk (H : Cover a) (k : ℕ) (p : ℝ) (hadm : AdmissibleExponents k p)
    (v : Directions a) (hv : SobolevDirection H k p v) : SourceBanach H k p hadm :=
  sourceMk H k p (admissible_isSobolevExponent hadm) v hv

theorem sourceBanachVal_mem (H : Cover a) (k : ℕ) (p : ℝ) (hadm : AdmissibleExponents k p)
    (v : SourceBanach H k p hadm) : SobolevDirection H k p (sourceBanachVal H k p hadm v) :=
  sourceVal_mem H k p (admissible_isSobolevExponent hadm) v

theorem norm_sourceBanach (H : Cover a) (k : ℕ) (p : ℝ) (hadm : AdmissibleExponents k p)
    (v : SourceBanach H k p hadm) :
    ‖v‖ = directionNorm H k p (sourceBanachVal H k p hadm v) := by
  letI : FiniteDimensional ℝ V := W.symp.finite
  exact Fintype.sum_prod_type (fun c : Fin H.count × Fin H.dim =>
    chartSobolevNorm (H.core c.1) k (ENNReal.ofReal p)
      (H.source (sourceBanachVal H k p hadm v) c.1 c.2))

/-- Banach space wrapper for `FormSpace H k p hp`. -/
def FormBanach (H : Cover a) (k : ℕ) (p : ℝ) (hp : IsSobolevExponent (ENNReal.ofReal p)) : Type :=
  letI := formAmbientGroup H k p hp
  letI := formAmbientSpace H k p hp
  ↥(FormSpace H k p hp)

instance instNormedAddCommGroupFormBanach (H : Cover a) (k : ℕ) (p : ℝ)
    (hp : IsSobolevExponent (ENNReal.ofReal p)) : NormedAddCommGroup (FormBanach H k p hp) :=
  letI := formAmbientGroup H k p hp
  letI := formAmbientSpace H k p hp
  inferInstanceAs (NormedAddCommGroup ↥(FormSpace H k p hp))

instance instNormedSpaceFormBanach (H : Cover a) (k : ℕ) (p : ℝ)
    (hp : IsSobolevExponent (ENNReal.ofReal p)) : NormedSpace ℝ (FormBanach H k p hp) :=
  letI := formAmbientGroup H k p hp
  letI := formAmbientSpace H k p hp
  inferInstanceAs (NormedSpace ℝ ↥(FormSpace H k p hp))

instance instCompleteSpaceFormBanach (H : Cover a) (k : ℕ) (p : ℝ)
    (hp : IsSobolevExponent (ENNReal.ofReal p)) : CompleteSpace (FormBanach H k p hp) :=
  letI := formAmbientGroup H k p hp
  letI := formAmbientSpace H k p hp
  letI := formAmbientComplete H k p hp
  (isClosed_formSpace H k hp).completeSpace_coe

/-- Embed a `SobolevForm` into `FormBanach H k p hp`. -/
def toFormBanach (H : Cover a) (k : ℕ) {p : ℝ} (hp : IsSobolevExponent (ENNReal.ofReal p))
    (ζ : NormalizedSections J a.domain a.u) (hζ : SobolevForm H k p ζ) : FormBanach H k p hp :=
  letI := formAmbientGroup H k p hp
  letI := formAmbientSpace H k p hp
  ⟨toFormAmbient H k hp ζ hζ, ⟨ζ, hζ, rfl⟩⟩

theorem formBanach_repr (H : Cover a) (k : ℕ) {p : ℝ} (hp : IsSobolevExponent (ENNReal.ofReal p))
    (y : FormBanach H k p hp) :
    ∃ (ζ : NormalizedSections J a.domain a.u) (hζ : SobolevForm H k p ζ),
      y = toFormBanach H k hp ζ hζ := by
  letI := formAmbientGroup H k p hp
  letI := formAmbientSpace H k p hp
  obtain ⟨ζ, hζ, heq⟩ := y.property
  exact ⟨ζ, hζ, Subtype.ext heq.symm⟩

theorem norm_toFormBanach_le (H : Cover a) (k : ℕ) {p : ℝ}
    (hp : IsSobolevExponent (ENNReal.ofReal p))
    (ζ : NormalizedSections J a.domain a.u) (hζ : SobolevForm H k p ζ) :
    ‖toFormBanach H k hp ζ hζ‖ ≤ formNorm H k p ζ :=
  norm_toFormAmbient_le H k hp ζ hζ

theorem formNorm_le_norm_toFormBanach (H : Cover a) (k : ℕ) {p : ℝ}
    (hp : IsSobolevExponent (ENNReal.ofReal p))
    (ζ : NormalizedSections J a.domain a.u) (hζ : SobolevForm H k p ζ) :
    formNorm H k p ζ ≤ (2 * H.count * H.dim : ℝ) * ‖toFormBanach H k hp ζ hζ‖ :=
  formNorm_le_norm_toFormAmbient H k hp ζ hζ

theorem toFormBanach_add (H : Cover a) (k : ℕ) {p : ℝ}
    (hp : IsSobolevExponent (ENNReal.ofReal p))
    {η ζ : NormalizedSections J a.domain a.u}
    (hη : SobolevForm H k p η) (hζ : SobolevForm H k p ζ) (hsum : SobolevForm H k p (η + ζ)) :
    toFormBanach H k hp (η + ζ) hsum = toFormBanach H k hp η hη + toFormBanach H k hp ζ hζ := by
  letI := formAmbientGroup H k p hp
  letI := formAmbientSpace H k p hp
  exact Subtype.ext (toFormAmbient_add H k hp hη hζ hsum)

theorem toFormBanach_smul (H : Cover a) (k : ℕ) {p : ℝ}
    (hp : IsSobolevExponent (ENNReal.ofReal p)) (r : ℝ)
    {ζ : NormalizedSections J a.domain a.u} (hζ : SobolevForm H k p ζ) (hr : SobolevForm H k p (r • ζ)) :
    toFormBanach H k hp (r • ζ) hr = r • toFormBanach H k hp ζ hζ := by
  letI := formAmbientGroup H k p hp
  letI := formAmbientSpace H k p hp
  exact Subtype.ext (toFormAmbient_smul H k hp r hζ hr)

theorem toFormBanach_sub (H : Cover a) (k : ℕ) {p : ℝ}
    (hp : IsSobolevExponent (ENNReal.ofReal p))
    {η ζ : NormalizedSections J a.domain a.u}
    (hη : SobolevForm H k p η) (hζ : SobolevForm H k p ζ) (hsub : SobolevForm H k p (η - ζ)) :
    toFormBanach H k hp (η - ζ) hsub = toFormBanach H k hp η hη - toFormBanach H k hp ζ hζ := by
  have h1 := toFormBanach_add H k hp hsub hζ (by rwa [sub_add_cancel])
  exact eq_sub_of_add_eq (by simpa [sub_add_cancel] using h1.symm)

theorem toFormBanach_zero (H : Cover a) (k : ℕ) {p : ℝ}
    (hp : IsSobolevExponent (ENNReal.ofReal p)) (h0 : SobolevForm H k p 0) :
    toFormBanach H k hp 0 h0 = 0 := by
  have h1 := toFormBanach_smul H k hp (0 : ℝ) h0 (by simpa using h0)
  simpa using h1

end ImplicitAtlas.Impl.Full.GW.CokernelComparison

end
