import Mathlib
import ImplicitAtlas.Specs.Full.EL.WeakDerivatives

/-!
# Uniqueness of weak derivatives (Pardon B.1)

On an open chart domain `U` the weak derivative `g` of `f` in the direction `v` is unique up to
almost everywhere equality on `U`.  This is the fundamental lemma of the calculus of variations
(`IsOpen.ae_eq_zero_of_integral_contDiff_smul_eq_zero` in Mathlib) applied to the difference of
two weak derivatives; it is what makes the chart norm `chartSobolevNorm` independent of the
choice of jet.  Nothing here is used by the definitions in `Specs.Full.EL.WeakDerivatives`.
-/

noncomputable section
namespace ImplicitAtlas.Full.EL

open MeasureTheory

/-- A test function times a locally integrable function is integrable over the domain. -/
theorem IsChartTestFunction.integrableOn_mul {U : Set PlaneCoord} (hU : IsOpen U)
    {φ : PlaneCoord → ℝ} (hφ : IsChartTestFunction U φ) {g : PlaneCoord → ℝ}
    (hg : LocallyIntegrableOn g U volume) :
    IntegrableOn (fun x => g x * φ x) U volume := by
  have hK : IsCompact (tsupport φ) := hφ.2.1
  have h1 : IntegrableOn g (tsupport φ) volume := hg.integrableOn_compact_subset hφ.2.2 hK
  have hcont : Continuous φ := (hφ.1 0).continuous
  have h2 : IntegrableOn (fun x => g x * φ x) (tsupport φ) volume :=
    h1.mul_continuousOn hcont.continuousOn hK
  refine h2.of_forall_diff_eq_zero hU.measurableSet ?_
  intro x hx
  have : φ x = 0 := image_eq_zero_of_nmem_tsupport (fun h => hx.2 h)
  simp [this]

/-- **Uniqueness of the weak derivative.** On an open domain two weak derivatives of the same
function in the same direction agree almost everywhere. -/
theorem chartWeakDeriv.ae_unique {U : Set PlaneCoord} (hU : IsOpen U) {v : PlaneCoord}
    {f g g' : PlaneCoord → ℝ} (h : chartWeakDeriv U v f g) (h' : chartWeakDeriv U v f g') :
    g =ᵐ[volume.restrict U] g' := by
  have hloc : LocallyIntegrableOn (fun x => g x - g' x) U volume := h.2.1.sub h'.2.1
  have key : ∀ ψ : PlaneCoord → ℝ, ContDiff ℝ (↑(⊤ : ℕ∞)) ψ → HasCompactSupport ψ →
      tsupport ψ ⊆ U → ∫ x, ψ x • (g x - g' x) ∂volume = 0 := by
    intro ψ hψ hc hs
    have htest : IsChartTestFunction U ψ := ⟨contDiff_infty.mp hψ, hc, hs⟩
    have e1 := h.2.2 ψ htest
    have e2 := h'.2.2 ψ htest
    have i1 := htest.integrableOn_mul hU h.2.1
    have i2 := htest.integrableOn_mul hU h'.2.1
    have hz : ∀ x ∉ U, ψ x • (g x - g' x) = 0 := by
      intro x hx
      have : ψ x = 0 := image_eq_zero_of_nmem_tsupport (fun hh => hx (hs hh))
      simp [this]
    rw [← setIntegral_eq_integral_of_forall_compl_eq_zero hz]
    have : ∀ x, ψ x • (g x - g' x) = g x * ψ x - g' x * ψ x := by
      intro x; simp only [smul_eq_mul]; ring
    simp_rw [this]
    rw [integral_sub i1 i2]
    linarith
  have hae := hU.ae_eq_zero_of_integral_contDiff_smul_eq_zero hloc key
  have hae' : ∀ᵐ x ∂(volume.restrict U), g x - g' x = 0 :=
    (ae_restrict_iff' hU.measurableSet).mpr hae
  filter_upwards [hae'] with x hx
  exact sub_eq_zero.mp hx

end ImplicitAtlas.Full.EL
end
