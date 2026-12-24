import ImplicitAtlas.Impl.Full.DM.AutomorphismFlow.Equicontinuity

noncomputable section
open Set Metric MeasureTheory Complex ImplicitAtlas.Full.DM.Impl.TerminalAnalysis
open scoped Manifold ContDiff Topology ENNReal Real
open ImplicitAtlas.Full.DM.Impl.AutomorphismFlow
open ImplicitAtlas.Full ImplicitAtlas.Full.DM ImplicitAtlas.Full.GW
namespace ImplicitAtlas.Impl.Full.XP.TerminalAnalysis.RecoveredCurveFamilies.Charts.Smooth.Assembly.IsomProper

section
variable {N N' : Type} [TopologicalSpace N] [T2Space N] [CompactSpace N] [ChartedSpace ℂ N]
  [IsManifold 𝓘(ℂ, ℂ) ω N] [TopologicalSpace N'] [T2Space N'] [CompactSpace N']
  [ChartedSpace ℂ N'] [IsManifold 𝓘(ℂ, ℂ) ω N']

namespace Cross
variable (A : HoloAtlas N) (A' : HoloAtlas N')
variable (φ : N ≃ₘ^ω⟮𝓘(ℂ, ℂ), 𝓘(ℂ, ℂ)⟯ N') (j : A.J) (a : ℂ)

/-- The local representative in chart `i`, in logarithmic coordinates about `a`. -/
def rep (i : A'.J) (z : ℂ) : ℂ := A'.κ i (φ (A.ψ j (a + exp z)))

/-- Where the local representative is defined. -/
def dom (i : A'.J) : Set ℂ :=
  {z | a + exp z ∈ ball (0:ℂ) 4 ∧ φ (A.ψ j (a + exp z)) ∈ A'.ψ i '' ball 0 4}

/-- The sum over charts of the squared derivatives. -/
def density (z : ℂ) : ℝ≥0∞ :=
  ∑ i : A'.J, (dom A A' φ j a i).indicator (fun u => ENNReal.ofReal (‖deriv (rep A A' φ j a i) u‖ ^ 2)) z

theorem isOpen_dom_exp (i : A'.J) : IsOpen (dom A A' φ j a i) :=
  ((φ.continuous.comp_continuousOn (A.cont j)).isOpen_inter_preimage
    isOpen_ball (A'.openImage i _ isOpen_ball Subset.rfl)).preimage
      (continuous_const.add continuous_exp)

theorem differentiableOn_rep (i : A'.J) : DifferentiableOn ℂ (rep A A' φ j a i) (dom A A' φ j a i) := by
  intro z hz
  have ho := isOpen_dom_exp A A' φ j a i
  have hp : ContMDiffOn 𝓘(ℂ, ℂ) 𝓘(ℂ, ℂ) ω
      (fun u => A.ψ j (a + exp u)) (dom A A' φ j a i) :=
    (A.ψ_smooth j).comp ((contDiff_const.add contDiff_exp).contMDiff.contMDiffOn) (fun u hu => hu.1)
  have hk := (A'.κ_smooth i).comp (φ.contMDiff.comp_contMDiffOn hp) (fun u hu => hu.2)
  have hkat := hk z hz
  have hcat := hkat.contMDiffAt (ho.mem_nhds hz)
  exact hcat.contDiffAt.differentiableAt le_top |>.differentiableWithinAt

theorem measurable_density : Measurable (density A A' φ j a) :=
  Finset.measurable_sum _ fun i _ =>
    (((measurable_deriv _).norm.pow_const 2).ennreal_ofReal).indicator
      (isOpen_dom_exp A A' φ j a i).measurableSet

/-- The area of the image of a strip is bounded independently of the automorphism. -/
theorem lintegral_density_le (s1 s2 : ℝ) :
    ∫⁻ z in {z : ℂ | z.re ∈ Ioo s1 s2 ∧ z.im ∈ Ioo (-π) π}, density A A' φ j a z ≤
      Fintype.card A'.J * volume (ball (0:ℂ) 4) := by
  set R := {z : ℂ | z.re ∈ Ioo s1 s2 ∧ z.im ∈ Ioo (-π) π} with hR
  have hRo : IsOpen R :=
    (isOpen_Ioo.preimage continuous_re).inter (isOpen_Ioo.preimage continuous_im)
  have hi : ∀ i, ∫⁻ z in R, (dom A A' φ j a i).indicator
      (fun u => ENNReal.ofReal (‖deriv (rep A A' φ j a i) u‖ ^ 2)) z ≤ volume (ball (0:ℂ) 4) := by
    intro i
    have hE := isOpen_dom_exp A A' φ j a i
    rw [lintegral_indicator hE.measurableSet, Measure.restrict_restrict hE.measurableSet]
    set E := dom A A' φ j a i ∩ R with hEdef
    have hEo : IsOpen E := hE.inter hRo
    have hinj : InjOn (rep A A' φ j a i) E := by
      intro z hz z' hz' h
      have e1 := (A'.eq_ψ_κ hz.1.2).2
      have e2 := (A'.eq_ψ_κ hz'.1.2).2
      have h' : φ (A.ψ j (a + exp z)) = φ (A.ψ j (a + exp z')) := by
        rw [← e1, ← e2]
        exact congrArg (A'.ψ i) h
      have h'' := A.injOn j hz.1.1 hz'.1.1 (φ.injective h')
      exact exp_inj_of_neg_pi_lt_of_le_pi hz.2.2.1 hz.2.2.2.le hz'.2.2.1 hz'.2.2.2.le
        (add_left_cancel h'')
    have hderiv : ∀ z ∈ E, HasFDerivWithinAt (rep A A' φ j a i)
        (ContinuousLinearMap.restrictScalars ℝ
          (ContinuousLinearMap.smulRight (1 : ℂ →L[ℂ] ℂ) (deriv (rep A A' φ j a i) z))) E z := by
      intro z hz
      have hd := ((differentiableOn_rep A A' φ j a i) z hz.1).differentiableAt (hE.mem_nhds hz.1)
      exact (hd.hasDerivAt.hasFDerivAt.restrictScalars ℝ).hasFDerivWithinAt
    have hcv := lintegral_abs_det_fderiv_eq_addHaar_image volume hEo.measurableSet hderiv hinj
    have habs : ∀ c : ℂ, |Complex.normSq c| = ‖c‖ ^ 2 := fun c => by
      rw [_root_.abs_of_nonneg (Complex.normSq_nonneg c), Complex.normSq_eq_abs,
        Complex.norm_eq_abs]
    simp only [DiscAtlas.det_mul_complex, habs] at hcv
    rw [hcv]
    refine measure_mono ?_
    rintro _ ⟨z, hz, rfl⟩
    exact (A'.eq_ψ_κ hz.1.2).1
  unfold density
  rw [lintegral_finset_sum _ fun i _ => (((measurable_deriv _).norm.pow_const 2).ennreal_ofReal).indicator
    (isOpen_dom_exp A A' φ j a i).measurableSet]
  refine (Finset.sum_le_sum fun i _ => hi i).trans ?_
  rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]

/-- Some circle about `a` has a short image. -/
theorem exists_short_circle (s1 s2 ε : ℝ) (hε : 0 < ε)
    (hL : (Fintype.card A'.J : ℝ≥0∞) * volume (ball (0:ℂ) 4) <
      ENNReal.ofReal (ε ^ 2 * (s2 - s1))) :
    ∃ s ∈ Ioo s1 s2,
      ∫⁻ θ in Ioo (-π) π, density A A' φ j a ((s:ℂ) + (θ:ℂ) * I) ≤ ENNReal.ofReal (ε ^ 2) := by
  by_contra h
  push_neg at h
  apply absurd (lintegral_density_le A A' φ j a s1 s2) (not_le.mpr ?_)
  refine lt_of_lt_of_le hL ?_
  have hF : ∫⁻ z in {z : ℂ | z.re ∈ Ioo s1 s2 ∧ z.im ∈ Ioo (-π) π}, density A A' φ j a z =
      ∫⁻ s in Ioo s1 s2, ∫⁻ θ in Ioo (-π) π, density A A' φ j a ((s:ℂ) + (θ:ℂ) * I) := by
    have hm := (measurable_density A A' φ j a)
    have hmp := Complex.volume_preserving_equiv_real_prod.symm
    rw [← hmp.setLIntegral_comp_preimage_emb
      Complex.measurableEquivRealProd.symm.measurableEmbedding]
    have hpre : Complex.measurableEquivRealProd.symm ⁻¹'
        {z : ℂ | z.re ∈ Ioo s1 s2 ∧ z.im ∈ Ioo (-π) π} = Ioo s1 s2 ×ˢ Ioo (-π) π := by
      ext p
      rfl
    have he : ∀ p : ℝ × ℝ, Complex.measurableEquivRealProd.symm p = (p.1:ℂ) + (p.2:ℂ) * I := by
      intro p
      apply Complex.ext <;> simp [Complex.measurableEquivRealProd]
    rw [hpre, Measure.volume_eq_prod, ← Measure.prod_restrict]
    simp only [he]
    have hm2 : Measurable fun p : ℝ × ℝ => density A A' φ j a ((p.1:ℂ) + (p.2:ℂ) * I) :=
      hm.comp (by fun_prop)
    exact lintegral_prod _ hm2.aemeasurable
  rw [hF]
  have hc : ∫⁻ _ in Ioo s1 s2, ENNReal.ofReal (ε ^ 2) = ENNReal.ofReal (ε ^ 2 * (s2 - s1)) := by
    rw [setLIntegral_const, Real.volume_Ioo, ← ENNReal.ofReal_mul (by positivity)]
  rw [← hc]
  exact setLIntegral_mono' measurableSet_Ioo fun s hs => (h s hs).le

/-- A circle with short image lies in a small coordinate disc. -/
theorem loop_mem (s ε : ℝ) (hε : 0 < ε) (hε1 : 4 * ε ≤ 1)
    (hball : ∀ θ : ℝ, a + exp ((s:ℂ) + (θ:ℂ) * I) ∈ ball (0:ℂ) 4)
    (hI : ∫⁻ θ in Ioo (-π) π, density A A' φ j a ((s:ℂ) + (θ:ℂ) * I) ≤ ENNReal.ofReal (ε ^ 2))
    (i : A'.J) (z0 : ℂ) (hz0 : z0 ∈ ball (0:ℂ) 1)
    (h0 : φ (A.ψ j (a + exp ((s:ℂ) + ((0:ℝ):ℂ) * I))) = A'.ψ i z0) :
    ∀ θ ∈ Icc (-π) π,
      φ (A.ψ j (a + exp ((s:ℂ) + (θ:ℂ) * I))) ∈ A'.ψ i '' closedBall z0 (4 * ε) := by
  set γ : ℝ → N' := fun θ => φ (A.ψ j (a + exp ((s:ℂ) + (θ:ℂ) * I))) with hγ
  have hγc : Continuous γ :=
    φ.continuous.comp ((A.cont j).comp_continuous (by fun_prop) hball)
  set K := A'.ψ i '' closedBall z0 (4 * ε) with hKdef
  have hz04 : closedBall z0 (4 * ε) ⊆ ball (0:ℂ) 4 := by
    intro w hw
    rw [mem_closedBall, dist_eq_norm] at hw
    rw [mem_ball_zero_iff] at hz0 ⊢
    have := norm_le_norm_add_norm_sub' w z0
    linarith
  have hKc : IsClosed K := (A'.isCompact_image i (isCompact_closedBall _ _) hz04).isClosed
  have hKV : K ⊆ A'.ψ i '' ball 0 4 := image_mono hz04
  have hz04' : z0 ∈ ball (0:ℂ) 4 := ball_subset_ball (by norm_num) hz0
  have hγ0 : γ 0 = A'.ψ i z0 := h0
  have hπ : π < 3.15 := Real.pi_lt_d2
  have key : ∀ t ∈ Ioo (-π) π, (∀ u ∈ uIcc 0 t, γ u ∈ A'.ψ i '' ball 0 4) → γ t ∈ K := by
    intro t ht hV
    set g := rep A A' φ j a i with hg
    set d : ℝ → ℂ := fun u => deriv g ((s:ℂ) + (u:ℂ) * I) with hd
    have hdom : ∀ u ∈ uIcc 0 t, (s:ℂ) + (u:ℂ) * I ∈ dom A A' φ j a i := fun u hu =>
      ⟨hball u, hV u hu⟩
    have hder : ∀ u ∈ uIcc 0 t, HasDerivAt (fun v : ℝ => g ((s:ℂ) + (v:ℂ) * I)) (d u * I) u := by
      intro u hu
      have h1 := (((differentiableOn_rep A A' φ j a i) _ (hdom u hu)).differentiableAt
        ((isOpen_dom_exp A A' φ j a i).mem_nhds (hdom u hu))).hasDerivAt
      have h2 : HasDerivAt (fun v : ℂ => (s:ℂ) + v * I) I (u:ℂ) := by
        simpa using ((hasDerivAt_id (u:ℂ)).mul_const I).const_add (s:ℂ)
      exact (h1.comp (u:ℂ) h2).comp_ofReal
    have hdc : ContinuousOn d (uIcc 0 t) := by
      refine (((differentiableOn_rep A A' φ j a i).analyticOnNhd
        (isOpen_dom_exp A A' φ j a i)).deriv.continuousOn).comp
        (Continuous.continuousOn (by fun_prop)) hdom
    have hint : ∫ u in (0:ℝ)..t, d u * I = g ((s:ℂ) + (t:ℂ) * I) - g ((s:ℂ) + ((0:ℝ):ℂ) * I) :=
      intervalIntegral.integral_eq_sub_of_hasDerivAt hder
        ((hdc.mul continuousOn_const).intervalIntegrable)
    have hsub : uIoc (0:ℝ) t ⊆ Ioo (-π) π := by
      intro u hu
      have hπ0 := Real.pi_pos
      rcases le_total 0 t with h | h
      · rw [uIoc_of_le h] at hu
        exact ⟨by linarith [hu.1], lt_of_le_of_lt hu.2 ht.2⟩
      · rw [uIoc_of_ge h] at hu
        exact ⟨lt_trans ht.1 hu.1, by linarith [hu.2]⟩
    have hi1 : IntegrableOn (fun u => ‖d u‖) (uIoc 0 t) :=
      (hdc.norm.integrableOn_compact isCompact_uIcc).mono_set uIoc_subset_uIcc
    have hi2 : IntegrableOn (fun u => ‖d u‖ ^ 2) (uIoc 0 t) :=
      ((hdc.norm.pow 2).integrableOn_compact isCompact_uIcc).mono_set uIoc_subset_uIcc
    have hsq : ∫ u in uIoc 0 t, ‖d u‖ ^ 2 ≤ ε ^ 2 := by
      have h1 : ENNReal.ofReal (∫ u in uIoc 0 t, ‖d u‖ ^ 2) ≤ ENNReal.ofReal (ε ^ 2) := by
        rw [ofReal_integral_eq_lintegral_ofReal hi2 (Filter.Eventually.of_forall fun u => by positivity)]
        refine le_trans (setLIntegral_mono' measurableSet_uIoc fun u hu => ?_)
          (le_trans (lintegral_mono_set hsub) hI)
        have hm : (s:ℂ) + (u:ℂ) * I ∈ dom A A' φ j a i := hdom u (uIoc_subset_uIcc hu)
        refine le_trans ?_ (Finset.single_le_sum (fun _ _ => zero_le _) (Finset.mem_univ i))
        rw [indicator_of_mem hm]
      exact (ENNReal.ofReal_le_ofReal_iff (by positivity)).mp h1
    have hbound : ‖g ((s:ℂ) + (t:ℂ) * I) - g ((s:ℂ) + ((0:ℝ):ℂ) * I)‖ ≤ 4 * ε := by
      rw [← hint]
      refine intervalIntegral.norm_integral_le_integral_norm_Ioc.trans ?_
      have hle : ∫ u in uIoc 0 t, ‖d u * I‖ ≤
          ∫ u in uIoc 0 t, (‖d u‖ ^ 2 / (2 * ε) + ε / 2) := by
        simp only [norm_mul, Complex.norm_I, mul_one]
        refine setIntegral_mono_on hi1 ((hi2.div_const _).add (integrableOn_const.mpr
          (Or.inr measure_Ioc_lt_top))) measurableSet_uIoc fun u _ => ?_
        have h2 : 0 ≤ (‖d u‖ - ε) ^ 2 / (2 * ε) := by positivity
        have h3 : (‖d u‖ - ε) ^ 2 / (2 * ε) = ‖d u‖ ^ 2 / (2 * ε) + ε / 2 - ‖d u‖ := by
          field_simp
          ring
        linarith
      refine hle.trans ?_
      have hvol : (volume (uIoc (0:ℝ) t)).toReal = |t| := by
        rw [uIoc, Real.volume_Ioc, max_sub_min_eq_abs, sub_zero,
          ENNReal.toReal_ofReal (abs_nonneg _)]
      rw [integral_add (hi2.div_const _) (integrableOn_const.mpr (Or.inr measure_Ioc_lt_top)),
        integral_div, setIntegral_const, hvol, smul_eq_mul]
      have htπ : |t| ≤ 3.15 := by
        rw [abs_le]
        exact ⟨by linarith [ht.1], by linarith [ht.2]⟩
      have h4 : (∫ u in uIoc 0 t, ‖d u‖ ^ 2) / (2 * ε) ≤ ε / 2 := by
        rw [div_le_iff₀ (by positivity)]
        nlinarith [hsq]
      have h5 : |t| * (ε / 2) ≤ 3.15 * (ε / 2) := by
        exact mul_le_mul_of_nonneg_right htπ (by positivity)
      linarith
    obtain ⟨w, hw, e⟩ := hV t right_mem_uIcc
    have hgt : g ((s:ℂ) + (t:ℂ) * I) = w := by
      show A'.κ i (γ t) = w
      rw [← e, A'.κψ i w hw]
    have hg0 : g ((s:ℂ) + ((0:ℝ):ℂ) * I) = z0 := by
      show A'.κ i (γ 0) = z0
      rw [hγ0, A'.κψ i z0 hz04']
    rw [hgt, hg0] at hbound
    exact ⟨w, by rwa [mem_closedBall, dist_eq_norm], e⟩
  have hV : ∀ t ∈ Ioo (-π) π, ∀ u ∈ uIcc 0 t, γ u ∈ A'.ψ i '' ball 0 4 := by
    intro t ht u0 hu0
    by_contra hbad
    set Bad := uIcc 0 t ∩ γ ⁻¹' (A'.ψ i '' ball 0 4)ᶜ with hBad
    have hBc : IsCompact Bad := isCompact_uIcc.inter_right
      ((A'.openImage i _ isOpen_ball Subset.rfl).isClosed_compl.preimage hγc)
    obtain ⟨m, hm, hmin⟩ := hBc.exists_isMinOn ⟨u0, hu0, hbad⟩ continuous_abs.continuousOn
    have h0V : γ 0 ∈ A'.ψ i '' ball 0 4 := ⟨z0, hz04', hγ0.symm⟩
    have hm0 : m ≠ 0 := fun h => hm.2 (h ▸ h0V)
    have htI : uIcc 0 t ⊆ Ioo (-π) π :=
      ordConnected_Ioo.uIcc_subset ⟨by linarith [Real.pi_pos], Real.pi_pos⟩ ht
    have hbefore : ∀ u ∈ uIcc 0 m, |u| < |m| → γ u ∈ K := by
      intro u hu hlt
      have hut : uIcc 0 u ⊆ uIcc 0 t :=
        uIcc_subset_uIcc left_mem_uIcc (uIcc_subset_uIcc left_mem_uIcc hm.1 hu)
      refine key u (htI (hut right_mem_uIcc)) fun v hv => ?_
      by_contra hvb
      have h1 : |m| ≤ |v| := hmin ⟨hut hv, hvb⟩
      have h2 : |v| ≤ |u| := by
        have := abs_sub_left_of_mem_uIcc hv
        simpa using this
      exact absurd (lt_of_le_of_lt h2 hlt) (not_lt.mpr h1)
    have hmK : γ m ∈ K := by
      have hsubK : ∀ S : Set ℝ, S ⊆ γ ⁻¹' K → m ∈ closure S → γ m ∈ K := fun S hS hc =>
        closure_minimal hS (hKc.preimage hγc) hc
      rcases lt_or_gt_of_ne hm0 with h | h
      · refine hsubK (Ioc m 0) (fun u hu => hbefore u ?_ ?_) ?_
        · rw [uIcc_of_ge h.le]
          exact ⟨hu.1.le, hu.2⟩
        · rw [abs_of_nonpos hu.2, abs_of_neg h]
          linarith [hu.1]
        · rw [closure_Ioc h.ne]
          exact left_mem_Icc.mpr h.le
      · refine hsubK (Ico 0 m) (fun u hu => hbefore u ?_ ?_) ?_
        · rw [uIcc_of_le h.le]
          exact ⟨hu.1, hu.2.le⟩
        · rw [_root_.abs_of_nonneg hu.1, abs_of_pos h]
          exact hu.2
        · rw [closure_Ico h.ne]
          exact right_mem_Icc.mpr h.le
    exact hm.2 (hKV hmK)
  intro θ hθ
  have hIoo : Ioo (-π) π ⊆ γ ⁻¹' K := fun t ht => key t ht (hV t ht)
  have hcl := closure_minimal hIoo (hKc.preimage hγc)
  rw [closure_Ioo (by linarith [Real.pi_pos] : -π ≠ π)] at hcl
  exact hcl hθ


end Cross

variable [ConnectedSpace N] [ConnectedSpace N']
private lemma image_disc_subset (A : DiscAtlas N) (A' : DiscAtlas N')
    (n : ℕ) (p : Fin n → N) (p' : Fin n → N')
    (hS : 3 ≤ n ∨ Module.finrank ℚ (VFC.HQ 1 N') ≠ 0)
    (φ : N ≃ₘ^ω⟮𝓘(ℂ, ℂ), 𝓘(ℂ, ℂ)⟯ N') (hφ : ∀ s, φ (p s) = p' s)
    (d : ℝ) (hsep : ∀ j (c : ℂ), ‖c‖ ≤ 2 → ∀ s t,
      p s ∈ A.ψ j '' closedBall c d → p t ∈ A.ψ j '' closedBall c d → s = t)
    (hsep' : ∀ j (c : ℂ), ‖c‖ ≤ 2 → ∀ s t,
      p' s ∈ A'.ψ j '' closedBall c d → p' t ∈ A'.ψ j '' closedBall c d → s = t)
    (hd1 : d ≤ 1)
    (j : A.J) (i : A'.J) (a z0 : ℂ) (ha : ‖a‖ ≤ 2) (hz0 : z0 ∈ ball (0:ℂ) 1)
    (r η : ℝ) (hr : 0 < r) (hrd : r ≤ d) (hη : 0 < η) (hηd : η ≤ d) (hη8 : η ≤ 1/8)
    (hsph : ∀ w ∈ sphere a r, φ (A.ψ j w) ∈ A'.ψ i '' closedBall z0 η) :
    ∀ w ∈ ball a r, φ (A.ψ j w) ∈ A'.ψ i '' closedBall z0 η := by
  haveI : LocallyConnectedSpace N' := ChartedSpace.locallyConnectedSpace ℂ N'
  haveI : LocPathConnectedSpace N' := ChartedSpace.locPathConnectedSpace ℂ N'
  have hz01 : ‖z0‖ < 1 := mem_ball_zero_iff.mp hz0
  have hz02 : ‖z0‖ ≤ 2 := by linarith
  have har : closedBall a r ⊆ ball (0:ℂ) 4 := fun w hw => mem_ball_four ha (hrd.trans hd1) hw
  have hη' : ball z0 (2 * η) ⊆ ball (0:ℂ) 4 := fun w hw =>
    mem_ball_four hz02 (by linarith : 2 * η ≤ 1) (ball_subset_closedBall hw)
  have hηcl : closedBall z0 η ⊆ ball z0 (2 * η) := closedBall_subset_ball (by linarith)
  obtain ⟨B, hBdef⟩ : ∃ B, B = A'.ψ i '' closedBall z0 η := ⟨_, rfl⟩
  obtain ⟨O, hOdef⟩ : ∃ O, O = φ '' (A.ψ j '' ball a r) := ⟨_, rfl⟩
  have hBc : IsClosed B := by
    rw [hBdef]
    exact (A'.isCompact_image i (isCompact_closedBall _ _) (hηcl.trans hη')).isClosed
  have hOo : IsOpen O := by
    rw [hOdef]
    exact φ.toHomeomorph.isOpenMap _
      (A.openImage j _ isOpen_ball (ball_subset_closedBall.trans har))
  suffices hsub : O ⊆ B by
    intro w hw
    rw [← hBdef]
    exact hsub (hOdef ▸ ⟨_, ⟨w, hw, rfl⟩, rfl⟩)
  by_contra hcon
  obtain ⟨x0, hx0O, hx0B⟩ := not_subset.mp hcon
  have hcl : closure O ⊆ O ∪ B := by
    have hc : IsClosed (φ '' (A.ψ j '' closedBall a r)) :=
      ((A.isCompact_image j (isCompact_closedBall _ _) har).image φ.continuous).isClosed
    rw [hOdef]
    refine (closure_minimal (image_mono (image_mono ball_subset_closedBall)) hc).trans ?_
    rintro _ ⟨_, ⟨w, hw, rfl⟩, rfl⟩
    rw [← ball_union_sphere] at hw
    rcases hw with hw | hw
    · exact Or.inl ⟨_, ⟨w, hw, rfl⟩, rfl⟩
    · exact Or.inr (hBdef ▸ hsph w hw)
  have hBcO : Bᶜ ⊆ O := by
    have hpre : IsPreconnected Bᶜ := by
      have h := A'.isPreconnected_diff_disc i z0 hz0 η hη.le (by linarith)
      rwa [PreconnectedSpace.connectedComponent_eq_univ, ← compl_eq_univ_diff, ← hBdef] at h
    refine hpre.subset_left_of_subset_union hOo isClosed_closure.isOpen_compl
      (disjoint_compl_right.mono_left subset_closure) (fun y hy => ?_) ⟨x0, hx0B, hx0O⟩
    by_cases h : y ∈ closure O
    · exact Or.inl ((hcl h).resolve_right hy)
    · exact Or.inr h
  rcases hS with hS | hS
  · classical
    let S : Finset (Fin n) := Finset.univ
    have h1 : (S.filter (fun s => p' s ∈ B)).card ≤ 1 := by
      refine Finset.card_le_one.mpr fun s hs t ht => ?_
      rw [Finset.mem_filter, hBdef] at hs ht
      exact hsep' i z0 hz02 s t (image_mono (closedBall_subset_closedBall hηd) hs.2)
        (image_mono (closedBall_subset_closedBall hηd) ht.2)
    have h2 : 1 < (S.filter (fun s => p' s ∉ B)).card := by
      have hh := Finset.filter_card_add_filter_neg_card_eq_card (s := S) (fun s => p' s ∈ B)
      have hc : S.card = n := by simp [S]
      omega
    obtain ⟨s, hs, t, ht, hst⟩ := Finset.one_lt_card.mp h2
    have key : ∀ u ∈ S.filter (fun s => p' s ∉ B), p u ∈ A.ψ j '' closedBall a d := by
      intro u hu
      rw [Finset.mem_filter] at hu
      have huO := hBcO hu.2
      rw [hOdef] at huO
      obtain ⟨y, hy, e⟩ := huO
      have hyu : y = p u := φ.injective (e.trans (hφ u).symm)
      rw [← hyu]
      exact image_mono (ball_subset_closedBall.trans (closedBall_subset_closedBall hrd)) hy
    exact hst (hsep j a ha s t (key s hs) (key t ht))
  · apply hS
    obtain ⟨V, hVdef⟩ : ∃ V, V = A'.ψ i '' ball z0 (2 * η) := ⟨_, rfl⟩
    have hVo : IsOpen V := by
      rw [hVdef]
      exact A'.openImage i _ isOpen_ball hη'
    have hBV : B ⊆ V := by
      rw [hBdef, hVdef]
      exact image_mono hηcl
    have hcov : O ∪ V = univ := by
      refine eq_univ_of_forall fun y => ?_
      by_cases h : y ∈ B
      · exact Or.inr (hBV h)
      · exact Or.inl (hBcO h)
    haveI : ContractibleSpace O := by
      haveI := contractible_disc A j a r hr (ball_subset_closedBall.trans har)
      rw [hOdef]
      exact (φ.toHomeomorph.image (A.ψ j '' ball a r)).symm.contractibleSpace
    haveI : ContractibleSpace V := by
      rw [hVdef]
      exact contractible_disc A' i z0 (2 * η) (by linarith) hη'
    have hOpre : IsPreconnected O := by
      rw [hOdef]
      exact ((A.isPreconnected_image j (convex_ball _ _).isPreconnected
        (ball_subset_closedBall.trans har)).image _ φ.continuous.continuousOn)
    have hW : IsOpen (O ∩ V) := hOo.inter hVo
    have hann : IsPreconnected (V \ B) := by
      have e : V \ B = A'.ψ i '' (ball z0 (2 * η) \ closedBall z0 η) := by
        rw [hVdef, hBdef]
        exact (((A'.injOn i).mono hη').image_diff_subset hηcl).symm
      rw [e]
      exact A'.isPreconnected_image i (annulus_preconnected _ _ _ hη.le)
        (diff_subset.trans hη')
    have hannW : V \ B ⊆ O ∩ V := fun y hy => ⟨hBcO hy.2, hy.1⟩
    obtain ⟨p0, hp0⟩ : (V \ B).Nonempty := by
      have hm : z0 + ((3/2 * η : ℝ) : ℂ) ∈ ball z0 (2 * η) \ closedBall z0 η := by
        have hn : ‖((3/2 * η : ℝ) : ℂ)‖ = 3/2 * η := by
          rw [Complex.norm_real, Real.norm_of_nonneg (by linarith)]
        constructor
        · rw [mem_ball, dist_eq_norm, add_sub_cancel_left, hn]
          linarith
        · rw [mem_closedBall, dist_eq_norm, add_sub_cancel_left, hn, not_le]
          linarith
      refine ⟨A'.ψ i (z0 + ((3/2 * η : ℝ) : ℂ)), ?_, ?_⟩
      · rw [hVdef]
        exact ⟨_, hm.1, rfl⟩
      · rw [hBdef]
        rintro ⟨w, hw, e⟩
        have := A'.injOn i (hη' (hηcl hw)) (hη' hm.1) e
        exact hm.2 (this ▸ hw)
    have hconn : O ∩ V ⊆ connectedComponentIn (O ∩ V) p0 := by
      intro y hy
      by_contra hyc
      obtain ⟨Z, hZdef⟩ : ∃ Z, Z = connectedComponentIn (O ∩ V) y := ⟨_, rfl⟩
      have hyZ : y ∈ Z := by
        rw [hZdef]
        exact mem_connectedComponentIn hy
      have hZW : Z ⊆ O ∩ V := by
        rw [hZdef]
        exact connectedComponentIn_subset _ _
      have hZB : Z ⊆ B := by
        intro q hq
        by_contra hqB
        have hqV : q ∈ V \ B := ⟨(hZW hq).2, hqB⟩
        have h1 : q ∈ connectedComponentIn (O ∩ V) p0 :=
          hann.subset_connectedComponentIn hp0 hannW hqV
        rw [hZdef] at hq
        have h2 := connectedComponentIn_eq h1
        have h3 := connectedComponentIn_eq hq
        apply hyc
        rw [h2, ← h3, ← hZdef]
        exact hyZ
      have hZo : IsOpen Z := by
        rw [hZdef]
        exact hW.connectedComponentIn
      have hZcl : closure Z ∩ O ⊆ Z := by
        rintro q ⟨hq, hqO⟩
        have hqV : q ∈ V := hBV (closure_minimal hZB hBc hq)
        have hpre : IsPreconnected (insert q Z) := by
          have hZpre : IsPreconnected Z := by
            rw [hZdef]
            exact isPreconnected_connectedComponentIn
          exact hZpre.subset_closure (subset_insert _ _) (insert_subset hq subset_closure)
        have h := hpre.subset_connectedComponentIn (F := O ∩ V) (mem_insert_of_mem _ hyZ)
          (insert_subset ⟨hqO, hqV⟩ hZW)
        rw [← hZdef] at h
        exact h (mem_insert _ _)
      have hOZ : O ⊆ Z := by
        refine hOpre.subset_left_of_subset_union hZo isClosed_closure.isOpen_compl
          (disjoint_compl_right.mono_left subset_closure) (fun q hq => ?_)
          ⟨y, (hZW hyZ).1, hyZ⟩
        by_cases h : q ∈ closure Z
        · exact Or.inl (hZcl ⟨h, hq⟩)
        · exact Or.inr h
      exact hx0B (hZB (hOZ hx0O))
    have hpc : IsPathConnected (O ∩ V) := by
      have e : O ∩ V = connectedComponentIn (O ∩ V) p0 :=
        Subset.antisymm hconn (connectedComponentIn_subset _ _)
      refine hW.isConnected_iff_isPathConnected.mp ⟨⟨p0, hannW hp0⟩, ?_⟩
      rw [e]
      exact isPreconnected_connectedComponentIn
    exact finrank_HQ_one_of_cover O V hOo hVo hcov hpc


end

theorem uniform_equicontinuity :
  ∀ (m : ℕ) (d η : ℝ), 0 < d → 0 < η → ∃ r > (0 : ℝ), r ≤ 1 ∧
    ∀ (N N' : Type) [TopologicalSpace N] [T2Space N] [CompactSpace N] [ConnectedSpace N]
      [ChartedSpace ℂ N] [IsManifold 𝓘(ℂ, ℂ) ω N]
      [TopologicalSpace N'] [T2Space N'] [CompactSpace N'] [ConnectedSpace N']
      [ChartedSpace ℂ N'] [IsManifold 𝓘(ℂ, ℂ) ω N']
      (A : HoloAtlas N) (A' : HoloAtlas N'), Fintype.card A'.J ≤ m →
      ∀ (n : ℕ) (p : Fin n → N) (p' : Fin n → N'),
      (3 ≤ n ∨ Module.finrank ℚ (VFC.HQ 1 N') ≠ 0) →
      (∀ j (c : ℂ), ‖c‖ ≤ 2 → ∀ s t, p s ∈ A.ψ j '' closedBall c d →
        p t ∈ A.ψ j '' closedBall c d → s = t) →
      (∀ j (c : ℂ), ‖c‖ ≤ 2 → ∀ s t, p' s ∈ A'.ψ j '' closedBall c d →
        p' t ∈ A'.ψ j '' closedBall c d → s = t) →
      ∀ φ : N ≃ₘ^ω⟮𝓘(ℂ, ℂ), 𝓘(ℂ, ℂ)⟯ N', (∀ s, φ (p s) = p' s) →
      ∀ j (a : ℂ), ‖a‖ ≤ 2 → ∃ i, ∃ z0 ∈ ball (0 : ℂ) 1,
        ∀ w ∈ ball a r, φ (A.ψ j w) ∈ A'.ψ i '' closedBall z0 η := by
  intro m D η hD hη
  let d : ℝ := min D 1
  have hd : 0 < d := lt_min hD one_pos
  have hd1 : d ≤ 1 := min_le_right _ _
  set η1 : ℝ := min η (min d (1/16)) with hη1
  have hη10 : 0 < η1 := lt_min hη (lt_min hd (by norm_num))
  have hη1d : η1 ≤ d := (min_le_right _ _).trans (min_le_left _ _)
  have hη116 : η1 ≤ 1/16 := (min_le_right _ _).trans (min_le_right _ _)
  set r2 : ℝ := min d (1/16) with hr2
  have hr20 : 0 < r2 := lt_min hd (by norm_num)
  have hr2d : r2 ≤ d := min_le_left _ _
  have hr216 : r2 ≤ 1/16 := min_le_right _ _
  set ε0 : ℝ := η1 / 4 with hε0
  have hε00 : 0 < ε0 := by positivity
  set T : ℝ≥0∞ := (m : ℝ≥0∞) * volume (ball (0:ℂ) 4) with hT
  have hTtop : T ≠ ⊤ := ENNReal.mul_ne_top (ENNReal.natCast_ne_top _) measure_ball_lt_top.ne
  set s2 : ℝ := Real.log r2 with hs2
  set s1 : ℝ := s2 - (T.toReal + 1) / ε0 ^ 2 with hs1
  set r1 : ℝ := Real.exp s1 with hr1
  have hr10 : 0 < r1 := Real.exp_pos _
  have hr12 : r1 ≤ r2 := by
    have : 0 ≤ (T.toReal + 1) / ε0 ^ 2 := div_nonneg (by positivity) (by positivity)
    calc r1 ≤ Real.exp s2 := Real.exp_le_exp.mpr (sub_le_self s2 this)
      _ = r2 := Real.exp_log hr20
  refine ⟨r1, hr10, hr12.trans (hr216.trans (by norm_num)), ?_⟩
  intro N N' _ _ _ _ _ _ _ _ _ _ _ _ A A' hm n p p' hS hsep hsep' φ hφ j a ha
  have hsd : ∀ j (c : ℂ), ‖c‖ ≤ 2 → ∀ s t, p s ∈ A.ψ j '' closedBall c d →
      p t ∈ A.ψ j '' closedBall c d → s = t := fun j c hc s t hs ht =>
    hsep j c hc s t (image_mono (closedBall_subset_closedBall (min_le_left _ _)) hs)
      (image_mono (closedBall_subset_closedBall (min_le_left _ _)) ht)
  have hsd' : ∀ j (c : ℂ), ‖c‖ ≤ 2 → ∀ s t, p' s ∈ A'.ψ j '' closedBall c d →
      p' t ∈ A'.ψ j '' closedBall c d → s = t := fun j c hc s t hs ht =>
    hsep' j c hc s t (image_mono (closedBall_subset_closedBall (min_le_left _ _)) hs)
      (image_mono (closedBall_subset_closedBall (min_le_left _ _)) ht)
  have hL : T < ENNReal.ofReal (ε0 ^ 2 * (s2 - s1)) := by
    have e : ε0 ^ 2 * (s2 - s1) = T.toReal + 1 := by
      rw [hs1]
      field_simp
    rw [e]
    conv_lhs => rw [← ENNReal.ofReal_toReal hTtop]
    exact (ENNReal.ofReal_lt_ofReal_iff (by positivity)).mpr (lt_add_one _)
  obtain ⟨s, hs, hI⟩ := Cross.exists_short_circle A A' φ j a s1 s2 ε0 hε00
    (lt_of_le_of_lt (mul_le_mul' (by exact_mod_cast hm) le_rfl) hL)
  set r : ℝ := Real.exp s with hr
  have hr1r : r1 < r := Real.exp_lt_exp.mpr hs.1
  have hrr2 : r < r2 := by
    rw [hr, ← Real.exp_log hr20]
    exact Real.exp_lt_exp.mpr hs.2
  have hr0 : 0 < r := Real.exp_pos _
  have hcirc : ∀ θ : ℝ, a + exp ((s:ℂ) + (θ:ℂ) * I) ∈ ball (0:ℂ) 4 := by
    intro θ
    rw [mem_ball_zero_iff]
    refine lt_of_le_of_lt (norm_add_le _ _) ?_
    have e : ‖exp ((s:ℂ) + (θ:ℂ) * I)‖ = r := by
      rw [Complex.norm_eq_abs, abs_exp]
      simp [hr]
    rw [e]
    linarith
  obtain ⟨i, z0, hz0, h0⟩ := A'.cover (φ (A.ψ j (a + exp ((s:ℂ) + ((0:ℝ):ℂ) * I))))
  have h4ε : 4 * ε0 = η1 := by rw [hε0]; ring
  have hloop := Cross.loop_mem A A' φ j a s ε0 hε00 (by rw [h4ε]; linarith) hcirc hI i z0 hz0 h0.symm
  rw [h4ε] at hloop
  have hsph : ∀ w ∈ sphere a r, φ (A.ψ j w) ∈ A'.ψ i '' closedBall z0 η1 := by
    intro w hw
    rw [mem_sphere, dist_eq_norm] at hw
    have h := hloop (arg (w - a)) ⟨(neg_pi_lt_arg _).le, arg_le_pi _⟩
    have e : a + exp ((s:ℂ) + (arg (w - a) : ℂ) * I) = w := by
      have e1 : exp (s:ℂ) = (Complex.abs (w - a) : ℂ) := by
        rw [← Complex.ofReal_exp, ← Complex.norm_eq_abs, hw]
      rw [exp_add, e1, abs_mul_exp_arg_mul_I]
      ring
    rwa [e] at h
  have hmain := image_disc_subset A.toDiscAtlas A'.toDiscAtlas n p p' hS φ hφ d hsd hsd' hd1 j i a z0 ha hz0 r η1 hr0
    (hrr2.le.trans hr2d) hη10 hη1d (hη116.trans (by norm_num)) hsph
  refine ⟨i, z0, hz0, fun w hw => ?_⟩
  exact image_mono (closedBall_subset_closedBall (min_le_left _ _))
    (hmain w (ball_subset_ball hr1r.le hw))


end ImplicitAtlas.Impl.Full.XP.TerminalAnalysis.RecoveredCurveFamilies.Charts.Smooth.Assembly.IsomProper
