import Mathlib
import ImplicitAtlas.Impl.Full.XP.TerminalAnalysis.RecoveredFredholm.Asymptotic.Decay.Energy.Inequality.VelocityStep
import ImplicitAtlas.Impl.Full.XP.TerminalAnalysis.RecoveredFredholm.Asymptotic.Decay.Energy.Inequality.PeriodicIBP

/-!
# Second order energy inequality (Pardon (C.11.8)–(C.11.9), p. 189)

On one orbit period, `⟪f, ∂ₛ∂ₛ f⟫` integrates to at least `(1 - κ ε) ‖T f‖²`.  The operator family
`L` is only assumed to be a family of isometries, so `⟪f, T g⟫` need not be integrable; in that case
symmetry and the velocity estimate already force the right hand side to be nonpositive.
-/

noncomputable section
set_option maxHeartbeats 2000000
open MeasureTheory Set
open ImplicitAtlas.Full.AN ImplicitAtlas.Full.EL
open scoped ContDiff Manifold RealInnerProductSpace

namespace ImplicitAtlas.Impl.Full.XP.TerminalAnalysis.RecoveredFredholm.Asymptotic.Decay.EnergyIneq

private theorem accel_integrable {E : Type} [NormedAddCommGroup E] {u : ℝ → E}
    (hu : Continuous u) : Integrable u orbitMeasure :=
  (hu.integrableOn_Icc (μ := volume) (a := 0) (b := 1)).mono_set fun _ ht => ⟨ht.1.le, ht.2⟩

private theorem accel_ae {P : ℝ → Prop} (h : ∀ t ∈ Icc (0 : ℝ) 1, P t) :
    ∀ᵐ t ∂orbitMeasure, P t := by
  unfold orbitMeasure
  exact (ae_restrict_mem measurableSet_Ioc).mono fun t ht => h t ⟨ht.1.le, ht.2⟩

/-- (C.11.8)–(C.11.9) of Pardon, p. 189: the second `s`-derivative controls `‖T f‖²` from below. -/
theorem c1189_acceleration {V : Type} [NormedAddCommGroup V]
    [InnerProductSpace ℝ V] [FiniteDimensional ℝ V] (L K : ℝ → V →L[ℝ] V)
    (B : ℝ × V → V →L[ℝ] V) (Q : ℝ × V → V) (gap r₀ c : ℝ) (hr₀ : 0 < r₀) (hg : 0 < gap)
    (hc : RemainderBounds B Q r₀ c) (hL : ∀ t : ℝ, ∀ v : V, ‖L t v‖ = ‖v‖)
    (hK : Continuous K)
    (hspec : ∀ f : ℝ → V, ContDiff ℝ ∞ f → Function.Periodic f 1 →
      gap ^ 2 * orbitEnergy f ≤ orbitEnergy (orbitT L K f))
    (hsymm : ∀ f g : ℝ → V, ContDiff ℝ ∞ f → Function.Periodic f 1 →
      ContDiff ℝ ∞ g → Function.Periodic g 1 →
      (∫ t : ℝ, ⟪f t, orbitT L K g t⟫ ∂orbitMeasure) =
        (∫ t : ℝ, ⟪orbitT L K f t, g t⟫ ∂orbitMeasure))
    (hB : ContDiffOn ℝ ∞ B {p : ℝ × V | ‖p.2‖ < r₀} ∧
      ∀ v : V, ‖v‖ < r₀ → Function.Periodic (fun t : ℝ => B (t,v)) 1)
    (hQ : ContDiffOn ℝ ∞ Q {p : ℝ × V | ‖p.2‖ < r₀}) :
    ∃ κ : ℝ, 0 ≤ κ ∧ ∀ ε : ℝ, 0 < ε → ε ≤ r₀ / 2 → ∀ f g w : ℝ → V,
      ContDiff ℝ ∞ f → Function.Periodic f 1 → ContDiff ℝ ∞ g → Function.Periodic g 1 →
      (∀ t : ℝ, g t + orbitT L K f t + B (t, f t) (deriv f t) + Q (t, f t) = 0) →
      (∀ t : ℝ, w t + orbitT L K g t + (fderiv ℝ B (t, f t) (0, g t)) (deriv f t) +
        B (t, f t) (deriv g t) + fderiv ℝ Q (t, f t) (0, g t) = 0) →
      (∀ t : ℝ, ‖f t‖ < ε) →
      (1 - κ * ε) * orbitEnergy (orbitT L K f) ≤ ∫ t : ℝ, ⟪f t, w t⟫ ∂orbitMeasure := by
  obtain ⟨κ₁, hκ₁, hvel⟩ := c117_velocity L K B Q gap r₀ c hg hc hL hK hspec
  obtain ⟨C₀, hC₀⟩ := (isCompact_Icc (a := (0 : ℝ)) (b := 1)).exists_bound_of_continuousOn
    (f := K) hK.continuousOn
  set C : ℝ := max C₀ 0 with hCdef
  have hC0 : 0 ≤ C := le_max_right _ _
  have hCK : ∀ t ∈ Icc (0 : ℝ) 1, ‖K t‖ ≤ C := fun t ht => (hC₀ t ht).trans (le_max_left _ _)
  set M : ℝ := (1 + κ₁ * (r₀ / 2)) ^ 2 / 2 + 1 + (C + 1) ^ 2 / gap ^ 2 with hMdef
  have hM0 : 0 ≤ M := by positivity
  have hcn := hc.nonneg
  refine ⟨2 * κ₁ + 4 * c * M, by positivity, ?_⟩
  intro ε hε0 hε f g w hfs hfp hgs hgp heq1 heq2 hfε
  have h1 : (1 : WithTop ℕ∞) ≤ ∞ := by exact_mod_cast le_top
  have hfC : Continuous f := hfs.continuous
  have hgC : Continuous g := hgs.continuous
  have hf'C : Continuous (deriv f) := hfs.continuous_deriv h1
  have hg'C : Continuous (deriv g) := hgs.continuous_deriv h1
  have hr : ∀ t, ‖f t‖ < r₀ := fun t => lt_of_lt_of_le (hfε t) (hε.trans (by linarith))
  have hhalf : ∀ t, ‖f t‖ ≤ r₀ / 2 := fun t => (hfε t).le.trans hε
  have hopen : IsOpen {p : ℝ × V | ‖p.2‖ < r₀} :=
    isOpen_lt (continuous_norm.comp continuous_snd) continuous_const
  have hpath : Continuous fun t : ℝ => (t, f t) := continuous_id.prod_mk hfC
  have hBc : Continuous fun t => B (t, f t) :=
    hB.1.continuousOn.comp_continuous hpath fun t => hr t
  have hQc : Continuous fun t => Q (t, f t) :=
    hQ.continuousOn.comp_continuous hpath fun t => hr t
  have hDBc : Continuous fun t => fderiv ℝ B (t, f t) :=
    (hB.1.continuousOn_fderiv_of_isOpen hopen h1).comp_continuous hpath fun t => hr t
  have hDQc : Continuous fun t => fderiv ℝ Q (t, f t) :=
    (hQ.continuousOn_fderiv_of_isOpen hopen h1).comp_continuous hpath fun t => hr t
  -- the remainder and the operator on `f`
  set R : ℝ → V := fun t => B (t, f t) (deriv f t) + Q (t, f t) with hRdef
  have hRc : Continuous R := (hBc.clm_apply hf'C).add hQc
  have hT : ∀ t, orbitT L K f t = -g t - R t := by
    intro t
    have h := heq1 t
    have e : orbitT L K f t - (-g t - R t) =
        g t + orbitT L K f t + B (t, f t) (deriv f t) + Q (t, f t) := by
      simp only [hRdef]
      abel
    exact sub_eq_zero.1 (e.trans h)
  have hTc : Continuous (orbitT L K f) := by
    rw [show orbitT L K f = fun t => -g t - R t from funext hT]
    exact hgC.neg.sub hRc
  set ET : ℝ := orbitEnergy (orbitT L K f) with hET
  set Eg : ℝ := orbitEnergy g with hEg
  have hET0 : 0 ≤ ET := integral_nonneg fun t => sq_nonneg _
  have hvel' := hvel ε hε0 hε f g hfs hfp hgs hgp heq1 hfε
  have hEg_up : Eg ≤ (1 + κ₁ * (r₀ / 2)) ^ 2 * ET := by
    refine hvel'.1.trans (mul_le_mul_of_nonneg_right ?_ hET0)
    have h2 : 0 ≤ 1 + κ₁ * ε := by positivity
    have h3 : 1 + κ₁ * ε ≤ 1 + κ₁ * (r₀ / 2) := by
      have := mul_le_mul_of_nonneg_left hε hκ₁
      linarith
    exact pow_le_pow_left h2 h3 2
  have hEg_low : (1 - 2 * κ₁ * ε) * ET ≤ Eg := by
    refine le_trans (mul_le_mul_of_nonneg_right ?_ hET0) hvel'.2
    have h2 : 0 ≤ κ₁ * ε := mul_nonneg hκ₁ hε0.le
    by_cases h : 0 ≤ 1 - κ₁ * ε
    · rw [max_eq_right h]
      nlinarith [sq_nonneg (κ₁ * ε)]
    · rw [max_eq_left (le_of_lt (not_le.1 h))]
      nlinarith
  -- `‖f'‖ ≤ ‖T f‖ + C ‖f‖`
  have hf' : ∀ t ∈ Icc (0 : ℝ) 1, ‖deriv f t‖ ≤ ‖orbitT L K f t‖ + C * ‖f t‖ := by
    intro t ht
    have hSt : L t (deriv f t) = orbitT L K f t - K t (f t) := by
      show L t (deriv f t) = (L t (deriv f t) + K t (f t)) - K t (f t)
      abel
    calc ‖deriv f t‖ = ‖L t (deriv f t)‖ := (hL t (deriv f t)).symm
      _ = ‖orbitT L K f t - K t (f t)‖ := by rw [hSt]
      _ ≤ ‖orbitT L K f t‖ + ‖K t (f t)‖ := norm_sub_le _ _
      _ ≤ ‖orbitT L K f t‖ + C * ‖f t‖ :=
          add_le_add_left (le_trans (ContinuousLinearMap.le_opNorm _ _)
            (mul_le_mul_of_nonneg_right (hCK t ht) (norm_nonneg _))) _
  -- the basic product integral
  set N : ℝ → ℝ := fun t => ‖g t‖ * (‖deriv f t‖ + ‖f t‖) with hNdef
  have hNc : Continuous N := hgC.norm.mul (hf'C.norm.add hfC.norm)
  have hN : ∫ t, N t ∂orbitMeasure ≤ M * ET := by
    have hg2 : Integrable (fun t => ‖g t‖ ^ 2 / 2) orbitMeasure :=
      accel_integrable ((hgC.norm.pow 2).div_const 2)
    have hT2 : Integrable (fun t => ‖orbitT L K f t‖ ^ 2) orbitMeasure :=
      accel_integrable (hTc.norm.pow 2)
    have hf2 : Integrable (fun t => (C + 1) ^ 2 * ‖f t‖ ^ 2) orbitMeasure :=
      accel_integrable (continuous_const.mul (hfC.norm.pow 2))
    have hsum : Integrable (fun t => ‖orbitT L K f t‖ ^ 2 + (C + 1) ^ 2 * ‖f t‖ ^ 2)
        orbitMeasure := hT2.add hf2
    have hle : ∫ t, N t ∂orbitMeasure ≤ ∫ t, (‖g t‖ ^ 2 / 2 +
        (‖orbitT L K f t‖ ^ 2 + (C + 1) ^ 2 * ‖f t‖ ^ 2)) ∂orbitMeasure := by
      refine integral_mono_ae (accel_integrable hNc) (hg2.add hsum) (accel_ae fun t ht => ?_)
      have hb := hf' t ht
      have h3 : ‖deriv f t‖ + ‖f t‖ ≤ ‖orbitT L K f t‖ + (C + 1) * ‖f t‖ := by
        linarith
      have h4 : 0 ≤ ‖deriv f t‖ + ‖f t‖ := add_nonneg (norm_nonneg _) (norm_nonneg _)
      have h5 : (‖deriv f t‖ + ‖f t‖) ^ 2 ≤
          2 * (‖orbitT L K f t‖ ^ 2 + (C + 1) ^ 2 * ‖f t‖ ^ 2) := by
        refine le_trans (pow_le_pow_left h4 h3 2) ?_
        nlinarith [sq_nonneg (‖orbitT L K f t‖ - (C + 1) * ‖f t‖)]
      change ‖g t‖ * (‖deriv f t‖ + ‖f t‖) ≤
        ‖g t‖ ^ 2 / 2 + (‖orbitT L K f t‖ ^ 2 + (C + 1) ^ 2 * ‖f t‖ ^ 2)
      nlinarith [sq_nonneg (‖g t‖ - (‖deriv f t‖ + ‖f t‖))]
    rw [integral_add hg2 hsum, integral_add hT2 hf2, integral_div, integral_mul_left] at hle
    have hf3 : orbitEnergy f ≤ ET / gap ^ 2 := by
      rw [le_div_iff₀ (pow_pos hg 2), mul_comm]
      exact hspec f hfs hfp
    have hf4 : (C + 1) ^ 2 * orbitEnergy f ≤ (C + 1) ^ 2 / gap ^ 2 * ET := by
      refine (mul_le_mul_of_nonneg_left hf3 (sq_nonneg _)).trans (le_of_eq ?_)
      ring
    refine hle.trans ?_
    change Eg / 2 + (ET + (C + 1) ^ 2 * orbitEnergy f) ≤ M * ET
    rw [hMdef]
    nlinarith
  -- pointwise bounds of the error terms
  have hRN : ∀ t ∈ Icc (0 : ℝ) 1, |⟪R t, g t⟫| ≤ c * ε * N t := by
    intro t ht
    have h3 : ‖B (t, f t)‖ ≤ c * ε :=
      (hc.B_bound t ht (f t) (hhalf t)).trans (mul_le_mul_of_nonneg_left (hfε t).le hcn)
    have h4 : ‖Q (t, f t)‖ ≤ c * ε * ‖f t‖ := by
      refine (hc.Q_bound t ht (f t) (hhalf t)).trans ?_
      rw [pow_two, ← mul_assoc]
      exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (hfε t).le hcn) (norm_nonneg _)
    have h5 : ‖R t‖ ≤ c * ε * (‖deriv f t‖ + ‖f t‖) := by
      refine (norm_add_le _ _).trans ?_
      rw [mul_add]
      exact add_le_add (((B (t, f t)).le_opNorm _).trans
        (mul_le_mul_of_nonneg_right h3 (norm_nonneg _))) h4
    refine (abs_real_inner_le_norm _ _).trans ?_
    refine (mul_le_mul_of_nonneg_right h5 (norm_nonneg _)).trans (le_of_eq ?_)
    simp only [hNdef]
    ring
  -- generic bound for a pairing with one small factor
  have hpair : ∀ (a b : V) (α β : ℝ), ‖a‖ ≤ α → ‖b‖ ≤ β → 0 ≤ α → |⟪a, b⟫| ≤ α * β :=
    fun a b α β ha hb hα =>
      (abs_real_inner_le_norm a b).trans (mul_le_mul ha hb (norm_nonneg _) hα)
  set A1 : ℝ → ℝ := fun t => ⟪f t, (fderiv ℝ B (t, f t) (0, g t)) (deriv f t)⟫ with hA1
  set A3 : ℝ → ℝ := fun t => ⟪f t, fderiv ℝ Q (t, f t) (0, g t)⟫ with hA3
  set D1 : ℝ → ℝ := fun t => ⟪deriv f t, B (t, f t) (g t)⟫ with hD1
  set D2 : ℝ → ℝ := fun t => ⟪f t, fderiv ℝ B (t, f t) (1, deriv f t) (g t)⟫ with hD2
  set A2 : ℝ → ℝ := fun t => ⟪f t, B (t, f t) (deriv g t)⟫ with hA2
  have hvg : Continuous fun t : ℝ => (((0 : ℝ), g t) : ℝ × V) := continuous_const.prod_mk hgC
  have hA1c : Continuous A1 := hfC.inner ((hDBc.clm_apply hvg).clm_apply hf'C)
  have hA3c : Continuous A3 := hfC.inner (hDQc.clm_apply hvg)
  have hD1c : Continuous D1 := hf'C.inner (hBc.clm_apply hgC)
  have hD2c : Continuous D2 :=
    hfC.inner ((hDBc.clm_apply (continuous_const.prod_mk hf'C)).clm_apply hgC)
  have hA2c : Continuous A2 := hfC.inner (hBc.clm_apply hg'C)
  have hibp : ∫ t, A2 t ∂orbitMeasure =
      -(∫ t, D1 t ∂orbitMeasure) - ∫ t, D2 t ∂orbitMeasure :=
    periodic_integrationByParts B r₀ hr₀ hB f g ⟨hfs, hfp⟩ ⟨hgs, hgp⟩ hr
  set h : ℝ → ℝ := fun t => ⟪R t, g t⟫ - A1 t + D1 t + D2 t - A3 t with hhdef
  have hRgc : Continuous fun t => ⟪R t, g t⟫ := hRc.inner hgC
  have hhc : Continuous h := (((hRgc.sub hA1c).add hD1c).add hD2c).sub hA3c
  have hhb : ∀ t ∈ Icc (0 : ℝ) 1, |h t| ≤ 4 * c * ε * N t := by
    intro t ht
    have hf0 : 0 ≤ ‖f t‖ := norm_nonneg _
    have hg0 : 0 ≤ ‖g t‖ := norm_nonneg _
    have hf'0 : 0 ≤ ‖deriv f t‖ := norm_nonneg _
    have hfe := (hfε t).le
    have b1 : |A1 t| ≤ ε * (c * ‖g t‖ * ‖deriv f t‖) :=
      hpair _ _ _ _ hfe (((fderiv ℝ B (t, f t) (0, g t)).le_opNorm _).trans
        (mul_le_mul_of_nonneg_right (hc.DvB_bound t ht (f t) (hhalf t) (g t)) hf'0)) hε0.le
    have hBn : ‖B (t, f t)‖ ≤ c * ε :=
      (hc.B_bound t ht (f t) (hhalf t)).trans (mul_le_mul_of_nonneg_left hfe hcn)
    have b2 : |D1 t| ≤ ‖deriv f t‖ * (c * ε * ‖g t‖) :=
      hpair _ _ _ _ le_rfl (((B (t, f t)).le_opNorm _).trans
        (mul_le_mul_of_nonneg_right hBn hg0)) hf'0
    have hDB : ‖fderiv ℝ B (t, f t) (1, deriv f t)‖ ≤ c * ε + c * ‖deriv f t‖ := by
      have e : ((1, deriv f t) : ℝ × V) = (1, 0) + (0, deriv f t) := by simp
      rw [e, map_add]
      refine (norm_add_le _ _).trans (add_le_add ?_ ?_)
      · exact (hc.DtB_bound t ht (f t) (hhalf t)).trans (mul_le_mul_of_nonneg_left hfe hcn)
      · exact hc.DvB_bound t ht (f t) (hhalf t) (deriv f t)
    have b3 : |D2 t| ≤ ε * ((c * ε + c * ‖deriv f t‖) * ‖g t‖) :=
      hpair _ _ _ _ hfe (((fderiv ℝ B (t, f t) (1, deriv f t)).le_opNorm _).trans
        (mul_le_mul_of_nonneg_right hDB hg0)) hε0.le
    have b4 : |A3 t| ≤ ε * (c * ‖f t‖ * ‖g t‖) :=
      hpair _ _ _ _ hfe (hc.DvQ_bound t ht (f t) (hhalf t) (g t)) hε0.le
    have b0 := hRN t ht
    -- in the `∂ₜ B` term the small factor is kept as `‖f t‖`
    have b3' : |D2 t| ≤ c * ε * ‖f t‖ * ‖g t‖ + c * ε * ‖deriv f t‖ * ‖g t‖ := by
      have hDt : ‖fderiv ℝ B (t, f t) (1, deriv f t)‖ ≤ c * ‖f t‖ + c * ‖deriv f t‖ := by
        have e : ((1, deriv f t) : ℝ × V) = (1, 0) + (0, deriv f t) := by simp
        rw [e, map_add]
        exact (norm_add_le _ _).trans (add_le_add (hc.DtB_bound t ht (f t) (hhalf t))
          (hc.DvB_bound t ht (f t) (hhalf t) (deriv f t)))
      refine (hpair _ _ (‖f t‖) ((c * ‖f t‖ + c * ‖deriv f t‖) * ‖g t‖) le_rfl
        (((fderiv ℝ B (t, f t) (1, deriv f t)).le_opNorm _).trans
          (mul_le_mul_of_nonneg_right hDt hg0)) hf0).trans ?_
      have e1 : ‖f t‖ * (c * ‖f t‖) ≤ ε * (c * ‖f t‖) :=
        mul_le_mul_of_nonneg_right hfe (mul_nonneg hcn hf0)
      have e2 : ‖f t‖ * (c * ‖deriv f t‖) ≤ ε * (c * ‖deriv f t‖) :=
        mul_le_mul_of_nonneg_right hfe (mul_nonneg hcn hf'0)
      have e3 := mul_le_mul_of_nonneg_right (add_le_add e1 e2) hg0
      nlinarith [e3]
    have b4' : |A3 t| ≤ c * ε * ‖f t‖ * ‖g t‖ := b4.trans (le_of_eq (by ring))
    have b1' : |A1 t| ≤ c * ε * ‖deriv f t‖ * ‖g t‖ := b1.trans (le_of_eq (by ring))
    have b2' : |D1 t| ≤ c * ε * ‖deriv f t‖ * ‖g t‖ := b2.trans (le_of_eq (by ring))
    have htri : |h t| ≤ |⟪R t, g t⟫| + |A1 t| + |D1 t| + |D2 t| + |A3 t| := by
      simp only [hhdef]
      refine (abs_sub _ _).trans (add_le_add_right ?_ _)
      refine (abs_add _ _).trans (add_le_add_right ?_ _)
      refine (abs_add _ _).trans (add_le_add_right ?_ _)
      exact abs_sub _ _
    have hcε : 0 ≤ c * ε := mul_nonneg hcn hε0.le
    have hx : 0 ≤ c * ε * ‖f t‖ * ‖g t‖ := mul_nonneg (mul_nonneg hcε hf0) hg0
    have hy : 0 ≤ c * ε * ‖deriv f t‖ * ‖g t‖ := mul_nonneg (mul_nonneg hcε hf'0) hg0
    have htot : 4 * c * ε * N t =
        4 * (c * ε * ‖f t‖ * ‖g t‖) + 4 * (c * ε * ‖deriv f t‖ * ‖g t‖) := by
      simp only [hNdef]
      ring
    have b0' : |⟪R t, g t⟫| ≤ c * ε * ‖f t‖ * ‖g t‖ + c * ε * ‖deriv f t‖ * ‖g t‖ := by
      refine b0.trans (le_of_eq ?_)
      simp only [hNdef]
      ring
    rw [htot]
    linarith
  -- the pairing with `T g`
  have hfw : ∀ t, ⟪f t, w t⟫ = -⟪f t, orbitT L K g t⟫ - A1 t - A2 t - A3 t := by
    intro t
    have e : w t = -orbitT L K g t - (fderiv ℝ B (t, f t) (0, g t)) (deriv f t) -
        B (t, f t) (deriv g t) - fderiv ℝ Q (t, f t) (0, g t) := by
      rw [← sub_eq_zero]
      refine Eq.trans ?_ (heq2 t)
      abel
    rw [e, inner_sub_right, inner_sub_right, inner_sub_right, inner_neg_right]
  have hsym := hsymm f g hfs hfp hgs hgp
  have hTg : ∫ t, ⟪orbitT L K f t, g t⟫ ∂orbitMeasure =
      -Eg - ∫ t, ⟪R t, g t⟫ ∂orbitMeasure := by
    have e : ∀ t, ⟪orbitT L K f t, g t⟫ = -(‖g t‖ ^ 2) - ⟪R t, g t⟫ := by
      intro t
      rw [hT, inner_sub_left, inner_neg_left, real_inner_self_eq_norm_sq]
    rw [integral_congr_ae (Filter.Eventually.of_forall e),
      integral_sub (accel_integrable (u := fun t => -(‖g t‖ ^ 2)) (hgC.norm.pow 2).neg)
        (accel_integrable hRgc), integral_neg]
    rfl
  have hcε : 0 ≤ c * ε := mul_nonneg hcn hε0.le
  have hfinal : (1 - (2 * κ₁ + 4 * c * M) * ε) * ET = (1 - 2 * κ₁ * ε) * ET -
      4 * c * ε * (M * ET) := by ring
  by_cases hI : Integrable (fun t => ⟪f t, orbitT L K g t⟫) orbitMeasure
  · have hI1 : Integrable (fun t => -⟪f t, orbitT L K g t⟫) orbitMeasure := hI.neg
    have hI2 : Integrable (fun t => -⟪f t, orbitT L K g t⟫ - A1 t) orbitMeasure :=
      hI1.sub (accel_integrable hA1c)
    have hI3 : Integrable (fun t => -⟪f t, orbitT L K g t⟫ - A1 t - A2 t) orbitMeasure :=
      hI2.sub (accel_integrable hA2c)
    have hsplit : ∫ t, ⟪f t, w t⟫ ∂orbitMeasure =
        -(∫ t, ⟪f t, orbitT L K g t⟫ ∂orbitMeasure) - (∫ t, A1 t ∂orbitMeasure) -
          (∫ t, A2 t ∂orbitMeasure) - ∫ t, A3 t ∂orbitMeasure := by
      rw [integral_congr_ae (Filter.Eventually.of_forall hfw),
        integral_sub hI3 (accel_integrable hA3c), integral_sub hI2 (accel_integrable hA2c),
        integral_sub hI1 (accel_integrable hA1c), integral_neg]
    have hhint : ∫ t, h t ∂orbitMeasure = (∫ t, ⟪R t, g t⟫ ∂orbitMeasure) -
        (∫ t, A1 t ∂orbitMeasure) + (∫ t, D1 t ∂orbitMeasure) + (∫ t, D2 t ∂orbitMeasure) -
          ∫ t, A3 t ∂orbitMeasure := by
      have J0 := accel_integrable hRgc
      have J1 : Integrable (fun t => ⟪R t, g t⟫ - A1 t) orbitMeasure :=
        J0.sub (accel_integrable hA1c)
      have J2 : Integrable (fun t => ⟪R t, g t⟫ - A1 t + D1 t) orbitMeasure :=
        J1.add (accel_integrable hD1c)
      have J3 : Integrable (fun t => ⟪R t, g t⟫ - A1 t + D1 t + D2 t) orbitMeasure :=
        J2.add (accel_integrable hD2c)
      simp only [hhdef]
      rw [integral_sub J3 (accel_integrable hA3c), integral_add J2 (accel_integrable hD2c),
        integral_add J1 (accel_integrable hD1c), integral_sub J0 (accel_integrable hA1c)]
    have htot : ∫ t, ⟪f t, w t⟫ ∂orbitMeasure = Eg + ∫ t, h t ∂orbitMeasure := by
      rw [hsplit, hsym, hTg, hibp, hhint]
      ring
    have hlow : -(4 * c * ε * (M * ET)) ≤ ∫ t, h t ∂orbitMeasure := by
      have hNI : Integrable (fun t => 4 * c * ε * N t) orbitMeasure :=
        accel_integrable (continuous_const.mul hNc)
      have h2 : ∫ t, -(4 * c * ε * N t) ∂orbitMeasure ≤ ∫ t, h t ∂orbitMeasure :=
        integral_mono_ae hNI.neg (accel_integrable hhc)
          (accel_ae fun t ht => (abs_le.1 (hhb t ht)).1)
      rw [integral_neg, integral_mul_left] at h2
      refine le_trans (neg_le_neg ?_) h2
      exact mul_le_mul_of_nonneg_left hN (mul_nonneg (mul_nonneg (by norm_num) hcn) hε0.le)
    rw [htot, hfinal]
    linarith
  · have hfw_int : ¬ Integrable (fun t => ⟪f t, w t⟫) orbitMeasure := by
      intro hw
      apply hI
      have hrest : Continuous fun t => -A1 t - A2 t - A3 t := (hA1c.neg.sub hA2c).sub hA3c
      have e : (fun t => ⟪f t, orbitT L K g t⟫) =
          fun t => (-A1 t - A2 t - A3 t) - ⟪f t, w t⟫ := by
        funext t
        rw [hfw t]
        ring
      rw [e]
      exact (accel_integrable hrest).sub hw
    rw [integral_undef hfw_int]
    have h0 : ∫ t, ⟪f t, orbitT L K g t⟫ ∂orbitMeasure = 0 := integral_undef hI
    rw [hsym, hTg] at h0
    have hRg : -(c * ε * (M * ET)) ≤ ∫ t, ⟪R t, g t⟫ ∂orbitMeasure := by
      have hNI : Integrable (fun t => c * ε * N t) orbitMeasure :=
        accel_integrable (continuous_const.mul hNc)
      have h2 : ∫ t, -(c * ε * N t) ∂orbitMeasure ≤ ∫ t, ⟪R t, g t⟫ ∂orbitMeasure :=
        integral_mono_ae hNI.neg (accel_integrable hRgc)
          (accel_ae fun t ht => (abs_le.1 (hRN t ht)).1)
      rw [integral_neg, integral_mul_left] at h2
      exact le_trans (neg_le_neg (mul_le_mul_of_nonneg_left hN hcε)) h2
    have hkey : (1 - 2 * κ₁ * ε) * ET - c * ε * (M * ET) ≤ 0 := by linarith
    have hMET : 0 ≤ c * ε * (M * ET) := mul_nonneg hcε (mul_nonneg hM0 hET0)
    have h4 : (1 - (2 * κ₁ + 4 * c * M) * ε) * ET ≤
        (1 - 2 * κ₁ * ε) * ET - c * ε * (M * ET) := by
      have e : (1 - (2 * κ₁ + 4 * c * M) * ε) * ET =
          (1 - 2 * κ₁ * ε) * ET - c * ε * (M * ET) - 3 * (c * ε * (M * ET)) := by ring
      linarith
    exact h4.trans hkey

end ImplicitAtlas.Impl.Full.XP.TerminalAnalysis.RecoveredFredholm.Asymptotic.Decay.EnergyIneq
