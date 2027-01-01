import ImplicitAtlas.Impl.Full.GW.CokernelComparison.OperatorExtLimit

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

theorem sobolevOp_tendsto {k₀ : ℕ} {p₀ : ℝ} (M : Model a k₀ p₀) (c : Coordinates M)
    (H : Cover a) (k : ℕ) (p : ℝ) (hadm : AdmissibleExponents k p)
    (v : SourceBanach H k p hadm) (w : ℕ → Directions a) (hw : ∀ m, SmoothDirection a (w m))
    (hlim : Tendsto (fun m => directionNorm H k p (w m - sourceBanachVal H k p hadm v)) atTop (𝓝 0)) :
    Tendsto (fun m => toFormBanach H k (admissible_isSobolevExponent hadm) (linearizedDbar c (w m))
      (smoothForm_sobolev (linearizedDbar_smoothForm M c (hw m)) H k hadm.2.1)) atTop
      (𝓝 (sobolevOp M c H k p hadm v)) :=
  (exists_sobolevOp_limit M c H k p hadm v).choose_spec.1 w hw hlim

theorem sobolevOp_smooth {k₀ : ℕ} {p₀ : ℝ} (M : Model a k₀ p₀) (c : Coordinates M)
    (H : Cover a) (k : ℕ) (p : ℝ) (hadm : AdmissibleExponents k p)
    {w : Directions a} (hw : SmoothDirection a w) :
    sobolevOp M c H k p hadm (sourceBanachMk H k p hadm w (smoothDirection_sobolev hw H k hadm.2.1)) =
      toFormBanach H k (admissible_isSobolevExponent hadm) (linearizedDbar c w)
        (smoothForm_sobolev (linearizedDbar_smoothForm M c hw) H k hadm.2.1) := by
  have h0 : Tendsto (fun _ : ℕ => directionNorm H k p (w - w)) atTop (𝓝 0) := by
    have hz : directionNorm H k p (w - w) = 0 := by
      have h := norm_sourceBanach H k p hadm (0 : SourceBanach H k p hadm)
      rw [norm_zero, map_zero] at h
      simpa [sub_self] using h.symm
    rw [show (fun _ : ℕ => directionNorm H k p (w - w)) = fun _ => (0 : ℝ) from funext fun _ => hz]
    exact tendsto_const_nhds
  exact tendsto_nhds_unique
    (sobolevOp_tendsto M c H k p hadm (sourceBanachMk H k p hadm w (smoothDirection_sobolev hw H k hadm.2.1))
      (fun _ => w) (fun _ => hw) h0)
    tendsto_const_nhds

/-- Exact equivalence between `IsSobolevValue` and `sobolevOp` on Sobolev forms. -/
theorem isSobolevValue_iff {k₀ : ℕ} {p₀ : ℝ} (M : Model a k₀ p₀) (c : Coordinates M)
    (H : Cover a) (k : ℕ) (p : ℝ) (hadm : AdmissibleExponents k p)
    (v : SourceBanach H k p hadm) {ζ : NormalizedSections J a.domain a.u}
    (hζ : SobolevForm H k p ζ) :
    IsSobolevValue H k p c (sourceBanachVal H k p hadm v) ζ ↔
      sobolevOp M c H k p hadm v = toFormBanach H k (admissible_isSobolevExponent hadm) ζ hζ := by
  set hp := admissible_isSobolevExponent hadm
  constructor
  · rintro ⟨w, hw, hdir, hform⟩
    have h1 := sobolevOp_tendsto M c H k p hadm v w hw hdir
    have h2 : Tendsto (fun m => toFormBanach H k hp (linearizedDbar c (w m))
        (smoothForm_sobolev (linearizedDbar_smoothForm M c (hw m)) H k hadm.2.1)) atTop
        (𝓝 (toFormBanach H k hp ζ hζ)) := by
      rw [tendsto_iff_norm_sub_tendsto_zero]
      refine squeeze_zero (fun _ => norm_nonneg _) (fun m => ?_) hform
      have hsub_sob := sobolevForm_sub H k hadm.2.1
        (smoothForm_sobolev (linearizedDbar_smoothForm M c (hw m)) H k hadm.2.1) hζ
      rw [← toFormBanach_sub H k hp _ _ hsub_sob]
      exact norm_toFormBanach_le H k hp _ hsub_sob
    exact tendsto_nhds_unique h1 h2
  · intro heq
    have happrox : ∀ m : ℕ, ∃ w, SmoothDirection a w ∧
        directionNorm H k p (w - sourceBanachVal H k p hadm v) < 1 / ((m : ℝ) + 1) := fun m =>
      smooth_dense_direction H k hadm (sourceBanachVal_mem H k p hadm v) (by positivity)
    choose w hw hlt using happrox
    have hdir : Tendsto (fun m => directionNorm H k p (w m - sourceBanachVal H k p hadm v)) atTop (𝓝 0) :=
      squeeze_zero (fun _ => by unfold directionNorm Cover.norm; exact Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => ENNReal.toReal_nonneg)
        (fun m => (hlt m).le) tendsto_one_div_add_atTop_nhds_zero_nat
    have hconv := sobolevOp_tendsto M c H k p hadm v w hw hdir
    rw [heq, tendsto_iff_norm_sub_tendsto_zero] at hconv
    refine ⟨w, hw, hdir, squeeze_zero
      (fun _ => by unfold formNorm Cover.norm; exact Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => ENNReal.toReal_nonneg)
      (fun m => ?_) (by simpa using hconv.const_mul (2 * H.count * H.dim : ℝ))⟩
    have hsub_sob := sobolevForm_sub H k hadm.2.1
      (smoothForm_sobolev (linearizedDbar_smoothForm M c (hw m)) H k hadm.2.1) hζ
    have hle := formNorm_le_norm_toFormBanach H k hp _ hsub_sob
    rwa [toFormBanach_sub H k hp _ _ hsub_sob] at hle

/-- First two conjuncts of `SobolevFredholm H k p c`: everywhere defined and bounded. -/
theorem sobolevFredholm_defined_and_bounded {k₀ : ℕ} {p₀ : ℝ} (M : Model a k₀ p₀)
    (c : Coordinates M) (H : Cover a) (k : ℕ) (p : ℝ) (hadm : AdmissibleExponents k p) :
    (∀ v, SobolevDirection H k p v → ∃ ζ, SobolevForm H k p ζ ∧ IsSobolevValue H k p c v ζ) ∧
    (∃ C : ℝ, ∀ v ζ, SobolevDirection H k p v → IsSobolevValue H k p c v ζ →
      formNorm H k p ζ ≤ C * directionNorm H k p v) := by
  set hp := admissible_isSobolevExponent hadm
  refine ⟨fun v hv => ?_, ?_⟩
  · obtain ⟨ζ, hζ, heq⟩ := formBanach_repr H k hp (sobolevOp M c H k p hadm (sourceBanachMk H k p hadm v hv))
    exact ⟨ζ, hζ, (isSobolevValue_iff M c H k p hadm (sourceBanachMk H k p hadm v hv) hζ).2 heq⟩
  · obtain ⟨C, hC, hbd⟩ := linearizedDbar_bound M c H k hadm.1 hadm.2.1
    refine ⟨C, fun v ζ hv ⟨w, hw, hdir, hform⟩ => ?_⟩
    have hle : ∀ m, formNorm H k p ζ ≤
        C * (directionNorm H k p (w m - v) + directionNorm H k p v) +
        formNorm H k p (linearizedDbar c (w m) - ζ) := fun m => by
      have h1 := formNorm_le_add_sub H k hadm.2.1
        (smoothForm_sobolev (linearizedDbar_smoothForm M c (hw m)) H k hadm.2.1) ζ
      have h2 := hbd (w m) (hw m)
      have h3 : directionNorm H k p (w m) ≤ directionNorm H k p (w m - v) + directionNorm H k p v := by
        let wm := sourceBanachMk H k p hadm (w m) (smoothDirection_sobolev (hw m) H k hadm.2.1)
        let vm := sourceBanachMk H k p hadm v hv
        have e1 : directionNorm H k p (w m) = ‖wm‖ := (norm_sourceBanach H k p hadm wm).symm
        have e2 : directionNorm H k p (w m - v) = ‖wm - vm‖ := by
          rw [norm_sourceBanach, map_sub]; rfl
        have e3 : directionNorm H k p v = ‖vm‖ := (norm_sourceBanach H k p hadm vm).symm
        rw [e1, e2, e3]
        calc ‖wm‖ = ‖(wm - vm) + vm‖ := by rw [sub_add_cancel]
          _ ≤ ‖wm - vm‖ + ‖vm‖ := norm_add_le _ _
      linarith [mul_le_mul_of_nonneg_left h3 hC.le]
    have hlim : Tendsto (fun m => C * (directionNorm H k p (w m - v) + directionNorm H k p v) +
        formNorm H k p (linearizedDbar c (w m) - ζ)) atTop (𝓝 (C * directionNorm H k p v)) := by
      simpa using ((hdir.add tendsto_const_nhds).const_mul C).add hform
    exact ge_of_tendsto hlim (Eventually.of_forall hle)

end ImplicitAtlas.Impl.Full.GW.CokernelComparison

end
