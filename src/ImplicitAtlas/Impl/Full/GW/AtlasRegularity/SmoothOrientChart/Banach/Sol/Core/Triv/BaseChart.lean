import ImplicitAtlas.Specs.Full.GW.SmoothOrientBanachCoreStages

/-!
# Local Base Chart for `SmoothFibreTriv`

Constructs a local `C^∞` (hence `C^1`) parametrization `b₀ : BaseModel g (n + ℓ) → P.B`
centered at `b₀ 0 = s` with injective (in fact identity) differential `mfderiv b₀ 0`,
mapping an open neighborhood `Ω_B` of `0` into any given open neighborhood `V_B` of `s`.
-/

noncomputable section
open scoped Manifold ContDiff Topology
open Set Filter

namespace ImplicitAtlas.Impl.Full.GW.AtlasRegularity.SmoothOrientChart.Banach.Sol.Core.Triv

open ImplicitAtlas.Full.DM

/-- Any complex analytic manifold over `ℂ` is a smooth real manifold over `ℝ`. -/
theorem isManifold_real_of_complex {E M : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℂ, E) ω M] :
    IsManifold 𝓘(ℝ, E) ∞ M :=
  { compatible := fun {e₁ e₂} he₁ he₂ => by
      have h := HasGroupoid.compatible (G := contDiffGroupoid ω 𝓘(ℂ, E)) he₁ he₂
      rw [contDiffGroupoid, mem_groupoid_of_pregroupoid] at h ⊢
      refine ⟨?_, ?_⟩
      · have h1 : ContDiffOn ℂ ω (e₁.symm.trans e₂) (e₁.symm.trans e₂).source := by
          simpa [contDiffPregroupoid, Function.comp_def] using h.1
        simpa [contDiffPregroupoid, Function.comp_def] using (h1.restrict_scalars ℝ).of_le le_top
      · have h2 : ContDiffOn ℂ ω (e₁.symm.trans e₂).symm (e₁.symm.trans e₂).target := by
          simpa [contDiffPregroupoid, Function.comp_def] using h.2
        simpa [contDiffPregroupoid, Function.comp_def] using (h2.restrict_scalars ℝ).of_le le_top }

/-- Local base chart data mapping `Ω_B ⊆ BaseModel g m` into an open neighborhood `V_B ∋ s`. -/
structure LocalBaseChart {g m : ℕ} (P : CurvePatch g m) (s : P.B) (V_B : Set P.B) where
  Ω_B : Set (BaseModel g m)
  isOpen_Ω_B : IsOpen Ω_B
  zero_mem_Ω_B : (0 : BaseModel g m) ∈ Ω_B
  b₀ : BaseModel g m → P.B
  b₀_zero : b₀ 0 = s
  b₀_mem : ∀ t ∈ Ω_B, b₀ t ∈ V_B
  contMDiffOn_b₀ : ContMDiffOn 𝓘(ℝ, BaseModel g m) 𝓘(ℝ, BaseModel g m) 1 b₀ Ω_B
  mfderiv_b₀_inj : Function.Injective
    (mfderiv 𝓘(ℝ, BaseModel g m) 𝓘(ℝ, BaseModel g m) b₀ 0)

/-- Construct a local base chart around `s : P.B` landing inside an open neighborhood `V_B ∋ s`. -/
def buildLocalBaseChart {g m : ℕ} (P : CurvePatch g m) (s : P.B)
    {V_B : Set P.B} (hV_open : IsOpen V_B) (hs_V : s ∈ V_B) :
    LocalBaseChart P s V_B := by
  haveI : IsManifold 𝓘(ℝ, BaseModel g m) ∞ P.B := isManifold_real_of_complex
  let χ := chartAt (BaseModel g m) s
  let x₀ : BaseModel g m := χ s
  let shift : BaseModel g m → BaseModel g m := fun t => x₀ + t
  let b₀ : BaseModel g m → P.B := fun t => χ.symm (shift t)
  let Ω_B : Set (BaseModel g m) := shift ⁻¹' (χ.target ∩ χ.symm ⁻¹' V_B)
  have hshift_cont : Continuous shift := continuous_const.add continuous_id
  have hΩ_open : IsOpen Ω_B :=
    (χ.continuousOn_symm.isOpen_inter_preimage χ.open_target hV_open).preimage hshift_cont
  have hb₀_zero : b₀ 0 = s := by
    simp [b₀, shift, x₀, χ.left_inv (mem_chart_source _ s)]
  have hzero_mem : (0 : BaseModel g m) ∈ Ω_B := by
    refine ⟨?_, ?_⟩
    · change x₀ + 0 ∈ χ.target
      rw [add_zero]
      exact mem_chart_target (BaseModel g m) s
    · show b₀ 0 ∈ V_B
      rw [hb₀_zero]
      exact hs_V
  have hcont : ContMDiffOn 𝓘(ℝ, BaseModel g m) 𝓘(ℝ, BaseModel g m) 1 b₀ Ω_B := by
    have hshift_sm : ContMDiffOn 𝓘(ℝ, BaseModel g m) 𝓘(ℝ, BaseModel g m) ∞ shift Ω_B :=
      (contDiff_const.add contDiff_id).contMDiff.contMDiffOn
    have hsymm_sm : ContMDiffOn 𝓘(ℝ, BaseModel g m) 𝓘(ℝ, BaseModel g m) ∞ χ.symm χ.target :=
      contMDiffOn_chart_symm
    have hmaps : MapsTo shift Ω_B χ.target := fun t ht => ht.1
    exact (hsymm_sm.comp hshift_sm hmaps).of_le (by norm_num)
  have hmfderiv : mfderiv 𝓘(ℝ, BaseModel g m) 𝓘(ℝ, BaseModel g m) b₀ 0 =
      ContinuousLinearMap.id ℝ (BaseModel g m) := by
    have hdiff : MDifferentiableAt 𝓘(ℝ, BaseModel g m) 𝓘(ℝ, BaseModel g m) b₀ 0 :=
      (hcont.contMDiffAt (hΩ_open.mem_nhds hzero_mem)).mdifferentiableAt (by norm_num)
    rw [mfderiv, if_pos hdiff]
    simp only [modelWithCornersSelf_coe, range_id, fderivWithin_univ, extChartAt_self_apply, id_eq]
    have hev : writtenInExtChartAt 𝓘(ℝ, BaseModel g m) 𝓘(ℝ, BaseModel g m) 0 b₀ =ᶠ[𝓝 0]
        shift := by
      filter_upwards [hΩ_open.mem_nhds hzero_mem] with t ht
      change (extChartAt 𝓘(ℝ, BaseModel g m) (b₀ 0)) (χ.symm (shift t)) = shift t
      rw [hb₀_zero]
      change χ (χ.symm (shift t)) = shift t
      exact χ.right_inv ht.1
    have hfeq : fderiv ℝ (writtenInExtChartAt 𝓘(ℝ, BaseModel g m) 𝓘(ℝ, BaseModel g m) 0 b₀) 0 =
        fderiv ℝ shift 0 := hev.fderiv_eq
    rw [hfeq]
    have hhas : HasFDerivAt shift (ContinuousLinearMap.id ℝ (BaseModel g m)) 0 := by
      simpa [shift] using (hasFDerivAt_const (𝕜 := ℝ) x₀ (0 : BaseModel g m)).add
        (hasFDerivAt_id (𝕜 := ℝ) (0 : BaseModel g m))
    exact hhas.fderiv
  exact {
    Ω_B := Ω_B
    isOpen_Ω_B := hΩ_open
    zero_mem_Ω_B := hzero_mem
    b₀ := b₀
    b₀_zero := hb₀_zero
    b₀_mem := fun t ht => ht.2
    contMDiffOn_b₀ := hcont
    mfderiv_b₀_inj := by rw [hmfderiv]; exact fun _ _ h => h
  }

end ImplicitAtlas.Impl.Full.GW.AtlasRegularity.SmoothOrientChart.Banach.Sol.Core.Triv
