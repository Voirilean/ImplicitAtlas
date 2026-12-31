import ImplicitAtlas.Impl.Full.XP.Completion.HamiltonianFloer.TrajCompactEnergyBound.TameBounds
import ImplicitAtlas.Impl.Full.XP.Completion.HamiltonianFloer.TrajCompactEnergyBound.FloerIntegral
import ImplicitAtlas.Impl.Full.XP.Completion.HamiltonianFloer.TrajCompactEnergyBound.CylinderStokes

/-!
# Low-Energy Slice Selection from Finite Cylinder Energy

Proves `continuous_floerEnergyDensity` and `exists_low_energy_slices`: from
`a.building.finite_energy i < ⊤`, extracts arbitrarily far slices `R₁ ≤ -M₀`, `R₂ ≥ M₀`
with `∫_0^{2π} ‖deriv (R.embed ∘ u(·, R_±))‖ ≤ 2 * K_E + 2π + M_X`.
-/

set_option synthInstance.maxHeartbeats 300000
set_option maxHeartbeats 800000

noncomputable section

open scoped Classical Topology Manifold ContDiff ENNReal
open Filter Set MeasureTheory intervalIntegral

namespace ImplicitAtlas.Impl.Full.XP.Completion.HamiltonianFloer.TrajCompactEnergyBound.SliceSelect

open ImplicitAtlas.Full ImplicitAtlas.Full.HF
open ImplicitAtlas.Impl.Full.XP.Completion.HamiltonianFloer.CappedGeometry.AreaAction.DiskIntegral
open ImplicitAtlas.Impl.Full.XP.Completion.HamiltonianFloer.TrajCompactEnergyBound.SmoothRetract
open ImplicitAtlas.Impl.Full.XP.Completion.HamiltonianFloer.TrajCompactEnergyBound.FloerIdentity
open ImplicitAtlas.Impl.Full.XP.Completion.HamiltonianFloer.TrajCompactEnergyBound.FloerDeriv
open ImplicitAtlas.Impl.Full.XP.Completion.HamiltonianFloer.TrajCompactEnergyBound.CylinderStokes

variable {E X : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MetricSpace X] [ChartedSpace E X]

/-- Continuity of `floerEnergyDensity` along any main cylinder of a Floer trajectory. -/
theorem continuous_floerEnergyDensity {M : GW.ClosedSymplectic E X}
    {n k : ℕ} {σ : AN.FloerHamiltonianSimplex M.symp n}
    {γm : σ.Orbit 0} {γp : σ.Orbit (Fin.last n)}
    (a : FloerTrajectory σ γm γp k) (i : Fin k) :
    Continuous (fun q : ℝ × ℝ =>
      AN.floerEnergyDensity σ (a.line.line i) (mainCylR a i) q.1 q.2) := by
  haveI : IsManifold 𝓘(ℝ, E) ∞ X := M.symp.manifold
  obtain ⟨F, _, hF, hFeq, _, _⟩ := exists_hamiltonian_rep_and_bound (M := M) σ
  have h1 := (continuous_dH_and_dpH hF hFeq a i).1
  have h2 : Continuous (fun q : ℝ × ℝ =>
      diskDensity M (mainCylC a i) ((q.2 : ℂ) + (q.1 : ℂ) * Complex.I)) := by
    have hd : Continuous (diskDensity M (mainCylC a i)) := continuous_iff_continuousAt.mpr fun z =>
      (diskDensity_contDiffAt M ((mainCylC_smooth a i z).of_le
        (WithTop.coe_le_coe.2 (le_top : (2 : ℕ∞) ≤ ⊤)))).continuousAt
    exact hd.comp ((Complex.continuous_ofReal.comp continuous_snd).add
      ((Complex.continuous_ofReal.comp continuous_fst).mul continuous_const))
  have heq : (fun q : ℝ × ℝ => AN.floerEnergyDensity σ (a.line.line i) (mainCylR a i) q.1 q.2) =
      fun q : ℝ × ℝ =>
        diskDensity M (mainCylC a i) ((q.2 : ℂ) + (q.1 : ℂ) * Complex.I) +
        (1 / (2 * Real.pi)) * dHAlongCyl a i q := by
    ext ⟨t, s⟩; exact floerEnergyDensity_eq_symp_add_dH a i t s
  rw [heq]; exact h2.add (continuous_const.mul h1)

/-- From finite energy `a.building.finite_energy i < ⊤`, extract slices `R₁ ≤ -M₀` and `R₂ ≥ M₀`
where the embedded loop length `∫_0^{2π} ‖deriv (R.embed ∘ u(·, s))‖` is bounded by
`2 * K_E + 2π + M_X`. -/
theorem exists_low_energy_slices {M : GW.ClosedSymplectic E X} (R : SmoothRetractData E X)
    {n k : ℕ} {σ : AN.FloerHamiltonianSimplex M.symp n}
    {γm : σ.Orbit 0} {γp : σ.Orbit (Fin.last n)}
    {K_E M_X : ℝ} (hKE : 0 ≤ K_E)
    (htame : ∀ (p : AN.FloerSimplex n) (x : X) (v : TangentSpace 𝓘(ℝ, E) x),
      @norm (EuclideanSpace ℝ (Fin R.dim)) _
        (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, EuclideanSpace ℝ (Fin R.dim)) R.embed x v) ^ 2 ≤
        K_E * M.symp.omega x v ((σ.almostComplex p).endo x v))
    (hham : ∀ (p : AN.FloerSimplex n) (x : X) (τ : ℝ),
      @norm (EuclideanSpace ℝ (Fin R.dim)) _
        (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, EuclideanSpace ℝ (Fin R.dim)) R.embed x
          (AN.hamiltonianField M.symp (fun y => σ.hamiltonian p y (τ : AN.FloerTime)) x)) ≤ M_X)
    (a : FloerTrajectory σ γm γp k) (i : Fin k) (M₀ : ℝ) :
    (∃ R₁ ≤ -M₀, ∫ t in (0 : ℝ)..(2 * Real.pi),
        ‖deriv (fun τ => R.embed (mainCylR a i (τ, R₁))) t‖ ≤ 2 * K_E + 2 * Real.pi + M_X) ∧
    (∃ R₂ ≥ M₀, ∫ t in (0 : ℝ)..(2 * Real.pi),
        ‖deriv (fun τ => R.embed (mainCylR a i (τ, R₂))) t‖ ≤ 2 * K_E + 2 * Real.pi + M_X) := by
  haveI : IsManifold 𝓘(ℝ, E) ∞ X := M.symp.manifold
  let ρ : ℝ × ℝ → ℝ := fun q => AN.floerEnergyDensity σ (a.line.line i) (mainCylR a i) q.1 q.2
  have hρ_cont : Continuous ρ := continuous_floerEnergyDensity a i
  have hfin : ∫⁻ q in Set.Ico (0 : ℝ) (2 * Real.pi) ×ˢ (Set.univ : Set ℝ), ENNReal.ofReal (ρ q) < ⊤ := by
    have hfe := a.building.finite_energy i
    change ∫⁻ q in _, ENNReal.ofReal (ρ q) < ⊤ at hfe
    exact hfe
  have hslice_bound : ∀ s : ℝ,
      (∫⁻ t in Set.Ico (0 : ℝ) (2 * Real.pi), ENNReal.ofReal (ρ (t, s))) ≤ 1 →
      ∫ t in (0 : ℝ)..(2 * Real.pi),
        ‖deriv (fun τ => R.embed (mainCylR a i (τ, s))) t‖ ≤ 2 * K_E + 2 * Real.pi + M_X := by
    intro s hs1
    have hu_sm : ContMDiff 𝓘(ℝ, ℝ) 𝓘(ℝ, E) ∞ (fun τ : ℝ => mainCylR a i (τ, s)) :=
      (mainCylR_smooth a i).comp ((contDiff_id.prod contDiff_const).contMDiff :
        ContMDiff 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ × ℝ) ∞ (fun τ : ℝ => (τ, s)))
    have he_cd : ContDiff ℝ ∞ (fun τ : ℝ => R.embed (mainCylR a i (τ, s))) :=
      contMDiff_iff_contDiff.mp (R.smooth_embed.comp hu_sm)
    have hρ_nn : ∀ t : ℝ, 0 ≤ ρ (t, s) := fun t => floerEnergyDensity_nonneg a i t s
    have hpt : ∀ t : ℝ, ‖deriv (fun τ => R.embed (mainCylR a i (τ, s))) t‖ ≤
        2 * K_E * ρ (t, s) + 1 + M_X / (2 * Real.pi) := fun t => by
      let x := mainCylR a i (t, s)
      let dE : TangentSpace 𝓘(ℝ, E) x →L[ℝ] EuclideanSpace ℝ (Fin R.dim) :=
        mfderiv 𝓘(ℝ, E) 𝓘(ℝ, EuclideanSpace ℝ (Fin R.dim)) R.embed x
      let ut : TangentSpace 𝓘(ℝ, E) x := mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, E) (fun τ => mainCylR a i (τ, s)) t (1 : ℝ)
      let XH : TangentSpace 𝓘(ℝ, E) x := AN.hamiltonianField M.symp
        (fun y => σ.hamiltonian (a.line.line i s) y ((t / (2 * Real.pi) : ℝ) : AN.FloerTime)) x
      let vt := ut - (1 / (2 * Real.pi)) • XH
      have hderiv_eq : deriv (fun τ => R.embed (mainCylR a i (τ, s))) t = dE ut := by
        have h2 := mfderiv_comp t (R.smooth_embed.mdifferentiable (by simp) x)
          (hu_sm.mdifferentiable (by simp) t)
        have h3 : deriv (fun τ => R.embed (mainCylR a i (τ, s))) t =
            mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, EuclideanSpace ℝ (Fin R.dim)) (R.embed ∘ fun τ => mainCylR a i (τ, s)) t (1 : ℝ) := by
          rw [mfderiv_eq_fderiv]; rfl
        rw [h3, h2]; rfl
      have hsplit : dE ut = dE vt + (1 / (2 * Real.pi)) • dE XH := by simp [vt, map_sub, _root_.map_smul]
      have hvt_sq : ‖dE vt‖ ^ 2 ≤ 2 * K_E * ρ (t, s) := by
        have h1 := htame (a.line.line i s) x vt
        have h2 : M.symp.omega x vt ((σ.almostComplex (a.line.line i s)).endo x vt) ≤ 2 * ρ (t, s) := by
          dsimp only [ρ, AN.floerEnergyDensity]
          have hvs : 0 ≤ M.symp.omega x
              (mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, E) (fun s' => mainCylR a i (t, s')) s (1 : ℝ))
              ((σ.almostComplex (a.line.line i s)).endo x
                (mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, E) (fun s' => mainCylR a i (t, s')) s (1 : ℝ))) :=
            if hv : mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, E) (fun s' => mainCylR a i (t, s')) s (1 : ℝ) = 0 then by simp [hv]
            else (σ.tame _ _ _ hv).le
          linarith
        calc ‖dE vt‖ ^ 2 ≤ K_E * M.symp.omega x vt ((σ.almostComplex (a.line.line i s)).endo x vt) := h1
          _ ≤ K_E * (2 * ρ (t, s)) := by gcongr
          _ = 2 * K_E * ρ (t, s) := by ring
      have hlin : ‖dE vt‖ ≤ ‖dE vt‖ ^ 2 + 1 := by nlinarith [sq_nonneg (‖dE vt‖ - 1 / 2)]
      have hXH : ‖(1 / (2 * Real.pi)) • dE XH‖ ≤ M_X / (2 * Real.pi) := by
        rw [norm_smul, Real.norm_eq_abs, abs_of_pos (by positivity : (0 : ℝ) < 1 / (2 * Real.pi)),
          one_div, inv_mul_eq_div]
        exact div_le_div_of_nonneg_right (hham _ _ _) (by positivity)
      rw [hderiv_eq, hsplit]
      calc ‖dE vt + (1 / (2 * Real.pi)) • dE XH‖
          ≤ ‖dE vt‖ + ‖(1 / (2 * Real.pi)) • dE XH‖ := norm_add_le _ _
        _ ≤ (‖dE vt‖ ^ 2 + 1) + M_X / (2 * Real.pi) := add_le_add hlin hXH
        _ ≤ 2 * K_E * ρ (t, s) + 1 + M_X / (2 * Real.pi) := by linarith
    have hρ_cont_s : Continuous (fun t => ρ (t, s)) :=
      hρ_cont.comp (continuous_id.prod_mk continuous_const)
    have hρ_le1 : ∫ t in (0 : ℝ)..(2 * Real.pi), ρ (t, s) ≤ 1 := by
      rw [intervalIntegral.integral_of_le (by positivity),
        MeasureTheory.integral_Ioc_eq_integral_Ioo, ← MeasureTheory.integral_Ico_eq_integral_Ioo]
      rw [integral_eq_lintegral_of_nonneg_ae (Eventually.of_forall fun t => hρ_nn t)
        hρ_cont_s.aestronglyMeasurable]
      exact ENNReal.toReal_le_of_le_ofReal zero_le_one (by simpa using hs1)
    have hpi : (0 : ℝ) ≤ 2 * Real.pi := by positivity
    calc ∫ t in (0 : ℝ)..(2 * Real.pi), ‖deriv (fun τ => R.embed (mainCylR a i (τ, s))) t‖
        ≤ ∫ t in (0 : ℝ)..(2 * Real.pi), (2 * K_E * ρ (t, s) + 1 + M_X / (2 * Real.pi)) :=
          intervalIntegral.integral_mono_on hpi
            ((he_cd.continuous_deriv (by simp)).norm.intervalIntegrable _ _)
            ((((continuous_const.mul hρ_cont_s).add continuous_const).add continuous_const).intervalIntegrable _ _)
            (fun t _ => hpt t)
      _ = 2 * K_E * (∫ t in (0 : ℝ)..(2 * Real.pi), ρ (t, s)) +
            (2 * Real.pi) * (1 + M_X / (2 * Real.pi)) := by
          rw [intervalIntegral.integral_add, intervalIntegral.integral_add,
            intervalIntegral.integral_const_mul, intervalIntegral.integral_const,
            intervalIntegral.integral_const, smul_eq_mul, smul_eq_mul, sub_zero]
          · ring
          · exact (continuous_const.mul hρ_cont_s).intervalIntegrable _ _
          · exact intervalIntegrable_const
          · exact ((continuous_const.mul hρ_cont_s).add continuous_const).intervalIntegrable _ _
          · exact intervalIntegrable_const
      _ ≤ 2 * K_E * 1 + (2 * Real.pi) * (1 + M_X / (2 * Real.pi)) := by gcongr
      _ = 2 * K_E + 2 * Real.pi + M_X := by field_simp [Real.pi_ne_zero]; ring
  have hex_set : ∀ (S : Set ℝ), MeasurableSet S → volume S = ⊤ →
      ∃ s ∈ S, (∫⁻ t in Set.Ico (0 : ℝ) (2 * Real.pi), ENNReal.ofReal (ρ (t, s))) ≤ 1 := by
    intro S hS_meas hvol
    by_contra h
    push_neg at h
    have hge : ∫⁻ s in S, ∫⁻ t in Set.Ico (0 : ℝ) (2 * Real.pi), ENNReal.ofReal (ρ (t, s)) = ⊤ := by
      have h1 : (⊤ : ℝ≥0∞) = ∫⁻ _s in S, (1 : ℝ≥0∞) := by rw [setLIntegral_const, one_mul, hvol]
      rw [eq_top_iff, h1]
      exact lintegral_mono_ae ((ae_restrict_iff' hS_meas).mpr (Eventually.of_forall fun s hs => (h s hs).le))
    have hprod : ∫⁻ q in Set.Ico (0 : ℝ) (2 * Real.pi) ×ˢ S, ENNReal.ofReal (ρ q) ≤
        ∫⁻ q in Set.Ico (0 : ℝ) (2 * Real.pi) ×ˢ (Set.univ : Set ℝ), ENNReal.ofReal (ρ q) :=
      lintegral_mono_set (Set.prod_mono Subset.rfl (subset_univ _))
    have hfub : ∫⁻ s in S, ∫⁻ t in Set.Ico (0 : ℝ) (2 * Real.pi), ENNReal.ofReal (ρ (t, s)) =
        ∫⁻ q in Set.Ico (0 : ℝ) (2 * Real.pi) ×ˢ S, ENNReal.ofReal (ρ q) :=
      RectIntegral.lintegral_prod_symm_Ico (ENNReal.continuous_ofReal.comp hρ_cont).measurable
    exact lt_irrefl ⊤ (lt_of_le_of_lt (hge ▸ hfub ▸ hprod) hfin)
  exact ⟨by obtain ⟨R₁, hR₁, hle⟩ := hex_set (Set.Iic (-M₀)) measurableSet_Iic Real.volume_Iic
            exact ⟨R₁, hR₁, hslice_bound R₁ hle⟩,
         by obtain ⟨R₂, hR₂, hle⟩ := hex_set (Set.Ici M₀) measurableSet_Ici Real.volume_Ici
            exact ⟨R₂, hR₂, hslice_bound R₂ hle⟩⟩

end ImplicitAtlas.Impl.Full.XP.Completion.HamiltonianFloer.TrajCompactEnergyBound.SliceSelect
end
