import Mathlib
import ImplicitAtlas.Specs.Full.EL.NormalizedSobolev
noncomputable section
open ImplicitAtlas.Full.EL MeasureTheory Filter Set Metric
open scoped ContDiff Topology Interval
namespace ImplicitAtlas.Impl.Full.XP.TerminalAnalysis.RecoveredFredholm.FloerEndMap.Tube.Comp

private theorem smoothIntegralNat (k : ℕ) {H : Type} [NormedAddCommGroup H]
    [NormedSpace ℝ H] [FiniteDimensional ℝ H] {E : Type} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [CompleteSpace E] (F : H → ℝ → E)
    (hF : ContDiff ℝ (k : WithTop ℕ∞) (Function.uncurry F)) :
    ContDiff ℝ (k : WithTop ℕ∞) (fun x => ∫ s in (0:ℝ)..1, F x s) := by
  induction k generalizing E with
  | zero =>
      rw [Nat.cast_zero, contDiff_zero]
      exact intervalIntegral.continuous_parametric_intervalIntegral_of_continuous hF.continuous continuous_const
  | succ k ih =>
      have hs : ContDiff ℝ ((k : WithTop ℕ∞) + 1) (Function.uncurry F) := by
        simpa only [Nat.cast_succ] using hF
      let G : H → ℝ → H →L[ℝ] E := fun x s => fderiv ℝ (fun z => F z s) x
      have hG : ContDiff ℝ (k : WithTop ℕ∞) (Function.uncurry G) := by
        have hswap : ContDiff ℝ ((k : WithTop ℕ∞) + 1) (Function.uncurry (fun (p : H × ℝ) (z : H) => F z p.2)) := by
          exact hs.comp (contDiff_snd.prod (contDiff_snd.comp contDiff_fst))
        exact hswap.fderiv contDiff_fst le_rfl
      have hder (x : H) : HasFDerivAt (fun x => ∫ s in (0:ℝ)..1, F x s) (∫ s in (0:ℝ)..1, G x s) x := by
        obtain ⟨C,hC⟩ := (isCompact_closedBall x 1 |>.prod isCompact_Icc).exists_bound_of_continuousOn hG.continuous.continuousOn
        have hsec (y : H) : Continuous (F y) := hs.continuous.comp (continuous_const.prod_mk continuous_id)
        have hgsec (y : H) : Continuous (G y) := hG.continuous.comp (continuous_const.prod_mk continuous_id)
        apply hasFDerivAt_integral_of_dominated_of_fderiv_le'' (ε := 1) (bound := fun _ => C) (by norm_num)
        · exact Filter.Eventually.of_forall fun y => (hsec y).aestronglyMeasurable
        · exact (hsec x).intervalIntegrable _ _
        · exact (hgsec x).aestronglyMeasurable
        · filter_upwards [ae_restrict_mem (μ := volume) (s := Set.uIoc (0:ℝ) 1) measurableSet_uIoc] with s hs'
          intro y hy
          apply hC (y,s)
          refine ⟨ball_subset_closedBall hy, ?_⟩
          simpa [Set.uIoc_of_le (by norm_num : (0:ℝ) ≤ 1)] using (show s ∈ Set.Icc (0:ℝ) 1 from by
            have hmem : s ∈ Set.Ioc (0:ℝ) 1 := by simpa [Set.uIoc_of_le (by norm_num : (0:ℝ) ≤ 1)] using hs'
            exact Set.Ioc_subset_Icc_self hmem)
        · exact intervalIntegrable_const
        · exact Filter.Eventually.of_forall fun s y hy => by
            have hdy : Differentiable ℝ (fun z => F z s) := (hs.comp (contDiff_id.prod contDiff_const)).differentiable (by simp)
            exact hdy.differentiableAt.hasFDerivAt
      rw [Nat.cast_succ, contDiff_succ_iff_fderiv]
      refine ⟨fun x => (hder x).differentiableAt, by simp, ?_⟩
      have heq : fderiv ℝ (fun x => ∫ s in (0:ℝ)..1, F x s) = fun x => ∫ s in (0:ℝ)..1, G x s :=
        funext fun x => (hder x).fderiv
      rw [heq]
      exact ih G hG

 theorem compositionHadamard (n m : ℕ) (Φ : ℝ × (Fin n → ℝ) → Fin m → ℝ) (hΦ : ContDiff ℝ ∞ Φ) :
    ∃ Ψ : ℝ × ((Fin n → ℝ) × ℝ) → Fin m → ℝ,
      ContDiff ℝ ∞ Ψ ∧ ∀ (t : ℝ) (v : Fin n → ℝ) (a : ℝ),
        Φ (t,a • v) - Φ (t,0) = a • Ψ (t,v,a) := by
  let F : (ℝ × ((Fin n → ℝ) × ℝ)) → ℝ → Fin m → ℝ := fun p s =>
    fderiv ℝ Φ (p.1,(s*p.2.2) • p.2.1) (0,p.2.1)
  have hF : ContDiff ℝ ∞ (Function.uncurry F) := by
    apply ContDiff.clm_apply
    · exact (hΦ.fderiv_right (by simp : ∞ + 1 ≤ ∞)).comp
        ((contDiff_fst.comp contDiff_fst).prod
          ((contDiff_snd.mul (contDiff_snd.comp (contDiff_snd.comp contDiff_fst))).smul
            (contDiff_fst.comp (contDiff_snd.comp contDiff_fst))))
    · exact contDiff_const.prod (contDiff_fst.comp (contDiff_snd.comp contDiff_fst))
  refine ⟨fun p => ∫ s in (0:ℝ)..1, F p s, contDiff_infty.mpr fun k => smoothIntegralNat k F (contDiff_infty.mp hF k), ?_⟩
  intro t v a
  let γ : ℝ → ℝ × (Fin n → ℝ) := fun s => (t,(s*a) • v)
  have hc (s : ℝ) : HasDerivAt γ (0,a • v) s := by
    have h1 : HasDerivAt (fun s : ℝ => s*a) a s := by simpa using (hasDerivAt_id s).mul_const a
    exact (hasDerivAt_const s t).prod (h1.smul_const v)
  have hd (s : ℝ) : HasDerivAt (Φ ∘ γ) (a • F (t,v,a) s) s := by
    have hh := (hΦ.differentiable (by simp)).differentiableAt.hasFDerivAt.comp_hasDerivAt s (hc s)
    convert hh using 1
    change a • (fderiv ℝ Φ (t, (s*a) • v)) (0,v) = _
    rw [← _root_.map_smul]
    simp [γ]
  have hcont : Continuous (fun s : ℝ => a • F (t,v,a) s) := continuous_const.smul
    (hF.continuous.comp (continuous_const.prod_mk continuous_id))
  have hf := intervalIntegral.integral_deriv_eq_sub' (Φ ∘ γ) (funext fun s => (hd s).deriv)
    (fun s _ => (hd s).differentiableAt) hcont.continuousOn (a := (0:ℝ)) (b := 1)
  rw [intervalIntegral.integral_smul] at hf
  simpa [γ, Function.comp_def] using hf.symm
end ImplicitAtlas.Impl.Full.XP.TerminalAnalysis.RecoveredFredholm.FloerEndMap.Tube.Comp
