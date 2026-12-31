import ImplicitAtlas.Specs.Full.GW.SliceHomeoBwdStages
import ImplicitAtlas.Impl.Full.GW.AtlasRegularity.SliceComparison.Comp.Bwd.Nonempty.Track.ThickenedChartPDE

/-!
# Rescaled Perturbed `C¹` Stability and Uniform `C¹`-Closeness of `rhsChart`

1. `rescaled_perturbed_c1_close`: rescales `PerturbedC1Close` from `ball 0 R₁` to `ball 0 1`
   with general inhomogeneous perturbations `F, F₀`.
2. `pertTerm_c1_close_single`: uniform `C¹`-closeness of a single chart-level perturbation
   term `pertTerm pd i triv c e (β_b, g z, deriv g z, y)` on compact sets as `(e, β_b, g)` varies.
-/

noncomputable section
open Set Filter Metric
open scoped Topology Manifold ContDiff Classical Real
open ImplicitAtlas.Full ImplicitAtlas.Full.DM ImplicitAtlas.Full.GW
open ImplicitAtlas.Full.GW.SliceHomeoBwdStages
open ImplicitAtlas.Impl.Full.GW.AtlasRegularity.SliceComparison.Comp.Bwd.Empty.FibreChart
open ImplicitAtlas.Impl.Full.GW.AtlasRegularity.SliceComparison.Comp.Bwd.Empty.ChartPDE
open ImplicitAtlas.Impl.Full.GW.AtlasRegularity.SliceComparison.Comp.Bwd.Nonempty.Track.PatchPullback
open ImplicitAtlas.Impl.Full.GW.AtlasRegularity.SliceComparison.Comp.Bwd.Nonempty.Track.PertTermSmooth

namespace ImplicitAtlas.Impl.Full.GW.AtlasRegularity.SliceComparison.Comp.Bwd.Nonempty.Track.RhsCloseness

section Rescale

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]

/-- Rescaling `PerturbedC1Close` from `ball 0 R₁` to `ball 0 1` with general smooth perturbations
`F, F₀ : ℂ × E → E`. -/
lemma rescaled_perturbed_c1_close (hC1 : PerturbedC1Close)
    (A : E → E →L[ℝ] E) (V : Set E) (hV_open : IsOpen V)
    (hA_smooth : ContDiffOn ℝ ∞ A V)
    (hA_sq : ∀ y ∈ V, ∀ w : E, A y (A y w) = -w)
    (v₀ : ℂ → E) (F₀ : ℂ × E → E) {R₁ R₂ : ℝ} (hR₁ : 0 < R₁) (hR₂ : 0 < R₂) (hR₂_lt : R₂ < R₁)
    (hv₀_maps : Set.MapsTo v₀ (ball 0 R₁) V)
    (hv₀_smooth : ContDiffOn ℝ ∞ v₀ (ball 0 R₁))
    (hF₀_smooth : ContDiffOn ℝ ∞ F₀ (ball 0 R₁ ×ˢ V))
    (hv₀_pde : ∀ z ∈ ball (0 : ℂ) R₁,
      fderiv ℝ v₀ z Complex.I - A (v₀ z) (fderiv ℝ v₀ z 1) = F₀ (z, v₀ z))
    {ε : ℝ} (hε : 0 < ε) :
    ∃ δ : ℝ, 0 < δ ∧
      ∀ (v : ℂ → E) (F : ℂ × E → E),
        Set.MapsTo v (ball 0 R₁) V → ContDiffOn ℝ ∞ v (ball 0 R₁) →
        ContDiffOn ℝ ∞ F (ball 0 R₁ ×ˢ V) →
        (∀ z ∈ ball (0 : ℂ) R₁, fderiv ℝ v z Complex.I - A (v z) (fderiv ℝ v z 1) = F (z, v z)) →
        (∀ z ∈ ball (0 : ℂ) R₁, ‖v z - v₀ z‖ < δ) →
        (∀ z ∈ ball (0 : ℂ) R₁, ∀ p ∈ V,
          ‖F (z, p) - F₀ (z, p)‖ < δ ∧ ‖fderiv ℝ F (z, p) - fderiv ℝ F₀ (z, p)‖ < δ) →
        ∀ z ∈ ball (0 : ℂ) R₂, ‖fderiv ℝ v z - fderiv ℝ v₀ z‖ < ε := by
  let s : ℂ →L[ℝ] ℂ := R₁ • ContinuousLinearMap.id ℝ ℂ
  let S : ℂ × E →L[ℝ] ℂ × E := s.prodMap (ContinuousLinearMap.id ℝ E)
  have hs_apply : ∀ w : ℂ, s w = R₁ • w := fun _ => rfl
  have hS_apply : ∀ q : ℂ × E, S q = (R₁ • q.1, q.2) := fun _ => rfl
  have hs_maps : Set.MapsTo s (ball (0 : ℂ) 1) (ball (0 : ℂ) R₁) := by
    intro w hw
    rw [mem_ball_zero_iff] at hw ⊢
    rw [hs_apply, norm_smul, Real.norm_of_nonneg (le_of_lt hR₁)]
    nlinarith
  have hS_maps : Set.MapsTo S (ball (0 : ℂ) 1 ×ˢ V) (ball (0 : ℂ) R₁ ×ˢ V) :=
    fun q hq => ⟨hs_maps hq.1, hq.2⟩
  have hfderiv_comp : ∀ (v : ℂ → E), ContDiffOn ℝ ∞ v (ball 0 R₁) →
      ∀ w ∈ ball (0 : ℂ) 1, fderiv ℝ (v ∘ s) w = R₁ • fderiv ℝ v (s w) := by
    intro v hv w hw
    have hdv : DifferentiableAt ℝ v (s w) :=
      (hv.differentiableOn (by simp) (s w) (hs_maps hw)).differentiableAt
        (isOpen_ball.mem_nhds (hs_maps hw))
    have h1 := (hdv.hasFDerivAt.comp w s.hasFDerivAt).fderiv
    rw [h1]
    ext u
    simp [s, map_smul]
  let rescaleF : (ℂ × E → E) → (ℂ × E → E) := fun F q => R₁ • F (S q)
  have hresF_sm : ∀ (F : ℂ × E → E), ContDiffOn ℝ ∞ F (ball 0 R₁ ×ˢ V) →
      ContDiffOn ℝ ∞ (rescaleF F) (ball (0 : ℂ) 1 ×ˢ V) := fun F hF =>
    contDiffOn_const.smul (hF.comp S.contDiff.contDiffOn hS_maps)
  have hresF_fderiv : ∀ (F : ℂ × E → E), ContDiffOn ℝ ∞ F (ball 0 R₁ ×ˢ V) →
      ∀ q ∈ ball (0 : ℂ) 1 ×ˢ V,
        fderiv ℝ (rescaleF F) q = R₁ • (fderiv ℝ F (S q)).comp S := by
    intro F hF q hq
    have hdF : DifferentiableAt ℝ F (S q) :=
      (hF.differentiableOn (by simp) (S q) (hS_maps hq)).differentiableAt
        ((isOpen_ball.prod hV_open).mem_nhds (hS_maps hq))
    have h1 : HasFDerivAt (rescaleF F) (R₁ • (fderiv ℝ F (S q)).comp S) q :=
      (hdF.hasFDerivAt.comp q S.hasFDerivAt).const_smul R₁
    exact h1.fderiv
  have hpde_rescale : ∀ (v : ℂ → E) (F : ℂ × E → E),
      ContDiffOn ℝ ∞ v (ball 0 R₁) →
      (∀ z ∈ ball (0 : ℂ) R₁, fderiv ℝ v z Complex.I - A (v z) (fderiv ℝ v z 1) = F (z, v z)) →
      ∀ w ∈ ball (0 : ℂ) 1,
        fderiv ℝ (v ∘ s) w Complex.I - A ((v ∘ s) w) (fderiv ℝ (v ∘ s) w 1) =
          rescaleF F (w, (v ∘ s) w) := by
    intro v F hv hpde w hw
    rw [hfderiv_comp v hv w hw]
    simp only [ContinuousLinearMap.smul_apply, map_smul, ← smul_sub, Function.comp_apply,
      rescaleF, hS_apply]
    rw [hpde (s w) (hs_maps hw)]
    rfl
  obtain ⟨δ₀, hδ₀_pos, hδ₀⟩ := hC1 E A V hV_open hA_smooth hA_sq (v₀ ∘ s) (rescaleF F₀)
    (fun w hw => hv₀_maps (hs_maps hw))
    (hv₀_smooth.comp s.contDiff.contDiffOn hs_maps)
    (hresF_sm F₀ hF₀_smooth)
    (hpde_rescale v₀ F₀ hv₀_smooth hv₀_pde)
    (R₂ / R₁) (div_pos hR₂ hR₁) ((div_lt_one hR₁).mpr hR₂_lt)
    (R₁ * ε) (mul_pos hR₁ hε)
  let C_scale : ℝ := R₁ * (‖S‖ + 1) + 1
  have hC_pos : 0 < C_scale := by positivity
  let δ : ℝ := min δ₀ (δ₀ / C_scale)
  have hδ_pos : 0 < δ := lt_min hδ₀_pos (div_pos hδ₀_pos hC_pos)
  refine ⟨δ, hδ_pos, fun v F hv_maps hv_smooth hF_smooth hv_pde hC0 hF_close z hz => ?_⟩
  let w : ℂ := R₁⁻¹ • z
  have hw_ball : w ∈ ball (0 : ℂ) (R₂ / R₁) := by
    rw [mem_ball_zero_iff] at hz ⊢
    rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr (le_of_lt hR₁))]
    calc R₁⁻¹ * ‖z‖ < R₁⁻¹ * R₂ := mul_lt_mul_of_pos_left hz (inv_pos.mpr hR₁)
      _ = R₂ / R₁ := by rw [div_eq_inv_mul]
  have hw_unit : w ∈ ball (0 : ℂ) 1 :=
    Metric.ball_subset_ball ((div_lt_one hR₁).mpr hR₂_lt).le hw_ball
  have hsw : s w = z := by
    rw [hs_apply]; simp only [w, smul_smul]; rw [mul_inv_cancel₀ (ne_of_gt hR₁), one_smul]
  have hδ_le_div : δ ≤ δ₀ / C_scale := min_le_right _ _
  have hbound := hδ₀ (v ∘ s) (rescaleF F)
    (fun u hu => hv_maps (hs_maps hu))
    (hv_smooth.comp s.contDiff.contDiffOn hs_maps)
    (hresF_sm F hF_smooth)
    (hpde_rescale v F hv_smooth hv_pde)
    (fun u hu => lt_of_lt_of_le (hC0 (s u) (hs_maps hu)) (min_le_left _ _))
    (fun u hu p hp _ => by
      have hsu : s u ∈ ball (0 : ℂ) R₁ := hs_maps hu
      obtain ⟨hF0, hF1⟩ := hF_close (s u) hsu p hp
      constructor
      · dsimp only [rescaleF, hS_apply]
        rw [← smul_sub, norm_smul, Real.norm_of_nonneg (le_of_lt hR₁)]
        have hR1_le : R₁ ≤ C_scale := by
          have : 0 ≤ R₁ * ‖S‖ := mul_nonneg (le_of_lt hR₁) (norm_nonneg S)
          dsimp only [C_scale]; linarith
        calc R₁ * ‖F (s u, p) - F₀ (s u, p)‖
            < R₁ * δ := mul_lt_mul_of_pos_left hF0 hR₁
          _ ≤ C_scale * (δ₀ / C_scale) :=
              mul_le_mul hR1_le hδ_le_div (le_of_lt hδ_pos) (le_of_lt hC_pos)
          _ = δ₀ := mul_div_cancel₀ δ₀ (ne_of_gt hC_pos)
      · rw [hresF_fderiv F hF_smooth (u, p) ⟨hu, hp⟩,
            hresF_fderiv F₀ hF₀_smooth (u, p) ⟨hu, hp⟩]
        have hsub : R₁ • (fderiv ℝ F (S (u, p))).comp S - R₁ • (fderiv ℝ F₀ (S (u, p))).comp S =
            R₁ • ((fderiv ℝ F (S (u, p)) - fderiv ℝ F₀ (S (u, p))).comp S) := by
          apply ContinuousLinearMap.ext; intro q
          change R₁ • fderiv ℝ F (S (u, p)) (S q) - R₁ • fderiv ℝ F₀ (S (u, p)) (S q) =
            R₁ • (fderiv ℝ F (S (u, p)) (S q) - fderiv ℝ F₀ (S (u, p)) (S q))
          rw [smul_sub]
        rw [hsub]
        have hsmul_le : ‖R₁ • ((fderiv ℝ F (S (u, p)) - fderiv ℝ F₀ (S (u, p))).comp S)‖ ≤
            R₁ * ‖(fderiv ℝ F (S (u, p)) - fderiv ℝ F₀ (S (u, p))).comp S‖ :=
          ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun q => by
            change ‖R₁ • ((fderiv ℝ F (S (u, p)) - fderiv ℝ F₀ (S (u, p))).comp S) q‖ ≤ _
            rw [norm_smul, Real.norm_of_nonneg (le_of_lt hR₁), mul_assoc]
            exact mul_le_mul_of_nonneg_left (ContinuousLinearMap.le_opNorm _ q) (le_of_lt hR₁)
        have hcomp_le : ‖(fderiv ℝ F (S (u, p)) - fderiv ℝ F₀ (S (u, p))).comp S‖ ≤
            ‖fderiv ℝ F (S (u, p)) - fderiv ℝ F₀ (S (u, p))‖ * ‖S‖ :=
          ContinuousLinearMap.opNorm_comp_le _ _
        calc ‖R₁ • ((fderiv ℝ F (S (u, p)) - fderiv ℝ F₀ (S (u, p))).comp S)‖
            ≤ R₁ * ‖(fderiv ℝ F (S (u, p)) - fderiv ℝ F₀ (S (u, p))).comp S‖ := hsmul_le
          _ ≤ R₁ * (‖fderiv ℝ F (s u, p) - fderiv ℝ F₀ (s u, p)‖ * ‖S‖) :=
              mul_le_mul_of_nonneg_left hcomp_le (le_of_lt hR₁)
          _ ≤ R₁ * (‖fderiv ℝ F (s u, p) - fderiv ℝ F₀ (s u, p)‖ * (‖S‖ + 1)) := by
              refine mul_le_mul_of_nonneg_left ?_ (le_of_lt hR₁)
              exact mul_le_mul_of_nonneg_left (le_add_of_nonneg_right zero_le_one) (norm_nonneg _)
          _ < R₁ * (δ * (‖S‖ + 1)) := by
              refine mul_lt_mul_of_pos_left ?_ hR₁
              exact mul_lt_mul_of_pos_right hF1 (by positivity)
          _ ≤ C_scale * (δ₀ / C_scale) := by
              have h1 : R₁ * (δ * (‖S‖ + 1)) = (R₁ * (‖S‖ + 1)) * δ := by ring
              rw [h1]
              exact mul_le_mul (by dsimp only [C_scale]; linarith) hδ_le_div
                (le_of_lt hδ_pos) (le_of_lt hC_pos)
          _ = δ₀ := mul_div_cancel₀ δ₀ (ne_of_gt hC_pos))
    w hw_ball
  rw [hfderiv_comp v hv_smooth w hw_unit, hfderiv_comp v₀ hv₀_smooth w hw_unit, hsw,
    ← smul_sub, norm_smul, Real.norm_of_nonneg (le_of_lt hR₁)] at hbound
  exact lt_of_mul_lt_mul_left hbound (le_of_lt hR₁)

end Rescale

section PertTermClose

variable {g n : ℕ} {E X : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace X] [ChartedSpace E X] {M : ClosedSymplectic E X}
  {atlas : ThickeningAtlas} {J : TameJ M} {β : H₂ X}
  {ι : Type} [Fintype ι] {α : ι → ThickeningDatum g n atlas J}

/-- Derivative of the argument map `(z, y) ↦ (β_b, g z, deriv g z, y)` for holomorphic `g`. -/
private def argDeriv {B_mod : Type} [NormedAddCommGroup B_mod] [NormedSpace ℝ B_mod]
    (a b : ℂ) : ℂ × E →L[ℝ] B_mod × ℂ × ℂ × E :=
  (0 : ℂ × E →L[ℝ] B_mod).prod
    ((((ContinuousLinearMap.mul ℝ ℂ a).comp (ContinuousLinearMap.fst ℝ ℂ E))).prod
      (((ContinuousLinearMap.mul ℝ ℂ b).comp (ContinuousLinearMap.fst ℝ ℂ E)).prod
        (ContinuousLinearMap.snd ℝ ℂ E)))

private lemma hasFDerivAt_arg {B_mod : Type} [NormedAddCommGroup B_mod] [NormedSpace ℝ B_mod]
    (β_b : B_mod) {g : ℂ → ℂ} {R₁ : ℝ} (hg : DifferentiableOn ℂ g (ball 0 R₁))
    {z : ℂ} (hz : z ∈ ball (0 : ℂ) R₁) (y : E) :
    HasFDerivAt (fun p : ℂ × E => (β_b, g p.1, deriv g p.1, p.2))
      (argDeriv (deriv g z) (deriv (deriv g) z)) (z, y) := by
  have hdg : DifferentiableAt ℂ g z := hg.differentiableAt (isOpen_ball.mem_nhds hz)
  have hddg : DifferentiableAt ℂ (deriv g) z :=
    (hg.analyticOnNhd isOpen_ball).deriv.differentiableOn.differentiableAt (isOpen_ball.mem_nhds hz)
  have h1 : HasFDerivAt (fun p : ℂ × E => g p.1)
      ((ContinuousLinearMap.mul ℝ ℂ (deriv g z)).comp (ContinuousLinearMap.fst ℝ ℂ E)) (z, y) := by
    have h := (hdg.hasDerivAt.hasFDerivAt.restrictScalars ℝ).comp (z, y) (hasFDerivAt_fst (𝕜 := ℝ))
    convert h using 1
    apply ContinuousLinearMap.ext
    rintro ⟨u, _⟩
    change deriv g z * u = u * deriv g z
    exact mul_comm _ _
  have h2 : HasFDerivAt (fun p : ℂ × E => deriv g p.1)
      ((ContinuousLinearMap.mul ℝ ℂ (deriv (deriv g) z)).comp (ContinuousLinearMap.fst ℝ ℂ E)) (z, y) := by
    have h := (hddg.hasDerivAt.hasFDerivAt.restrictScalars ℝ).comp (z, y) (hasFDerivAt_fst (𝕜 := ℝ))
    convert h using 1
    apply ContinuousLinearMap.ext
    rintro ⟨u, _⟩
    change deriv (deriv g) z * u = u * deriv (deriv g) z
    exact mul_comm _ _
  exact (hasFDerivAt_const β_b (z, y)).prod (h1.prod (h2.prod (hasFDerivAt_snd (𝕜 := ℝ))))

private lemma opNorm_argDeriv_le {B_mod : Type} [NormedAddCommGroup B_mod] [NormedSpace ℝ B_mod]
    (a b : ℂ) : ‖(argDeriv (B_mod := B_mod) (E := E) a b)‖ ≤ 1 + ‖a‖ + ‖b‖ := by
  refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun ⟨u, v⟩ => ?_
  have hu : ‖u‖ ≤ ‖(u, v)‖ := le_max_left _ _
  have hv : ‖v‖ ≤ ‖(u, v)‖ := le_max_right _ _
  change max ‖(0 : B_mod)‖ (max ‖a * u‖ (max ‖b * u‖ ‖v‖)) ≤ (1 + ‖a‖ + ‖b‖) * ‖(u, v)‖
  simp only [norm_zero, norm_mul]
  have h1 : ‖a‖ * ‖u‖ ≤ (1 + ‖a‖ + ‖b‖) * ‖(u, v)‖ := by
    calc ‖a‖ * ‖u‖ ≤ ‖a‖ * ‖(u, v)‖ := mul_le_mul_of_nonneg_left hu (norm_nonneg a)
      _ ≤ (1 + ‖a‖ + ‖b‖) * ‖(u, v)‖ :=
          mul_le_mul_of_nonneg_right (by linarith [norm_nonneg b]) (norm_nonneg _)
  have h2 : ‖b‖ * ‖u‖ ≤ (1 + ‖a‖ + ‖b‖) * ‖(u, v)‖ := by
    calc ‖b‖ * ‖u‖ ≤ ‖b‖ * ‖(u, v)‖ := mul_le_mul_of_nonneg_left hu (norm_nonneg b)
      _ ≤ (1 + ‖a‖ + ‖b‖) * ‖(u, v)‖ :=
          mul_le_mul_of_nonneg_right (by linarith [norm_nonneg a]) (norm_nonneg _)
  have h3 : ‖v‖ ≤ (1 + ‖a‖ + ‖b‖) * ‖(u, v)‖ := by
    calc ‖v‖ = 1 * ‖v‖ := (one_mul _).symm
      _ ≤ (1 + ‖a‖ + ‖b‖) * ‖(u, v)‖ :=
          mul_le_mul (by linarith [norm_nonneg a, norm_nonneg b]) hv (norm_nonneg v) (by positivity)
  exact max_le (by positivity) (max_le h1 (max_le h2 h3))

private lemma opNorm_argDeriv_sub_le {B_mod : Type} [NormedAddCommGroup B_mod] [NormedSpace ℝ B_mod]
    (a b a₀ b₀ : ℂ) :
    ‖(argDeriv (B_mod := B_mod) (E := E) a b) - (argDeriv a₀ b₀)‖ ≤ ‖a - a₀‖ + ‖b - b₀‖ := by
  refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun ⟨u, v⟩ => ?_
  have hu : ‖u‖ ≤ ‖(u, v)‖ := le_max_left _ _
  change max ‖(0 : B_mod) - 0‖ (max ‖a * u - a₀ * u‖ (max ‖b * u - b₀ * u‖ ‖v - v‖)) ≤
    (‖a - a₀‖ + ‖b - b₀‖) * ‖(u, v)‖
  simp only [sub_self, norm_zero, ← sub_mul, norm_mul]
  have h1 : ‖a - a₀‖ * ‖u‖ ≤ (‖a - a₀‖ + ‖b - b₀‖) * ‖(u, v)‖ := by
    calc ‖a - a₀‖ * ‖u‖ ≤ ‖a - a₀‖ * ‖(u, v)‖ := mul_le_mul_of_nonneg_left hu (norm_nonneg _)
      _ ≤ (‖a - a₀‖ + ‖b - b₀‖) * ‖(u, v)‖ :=
          mul_le_mul_of_nonneg_right (le_add_of_nonneg_right (norm_nonneg _)) (norm_nonneg _)
  have h2 : ‖b - b₀‖ * ‖u‖ ≤ (‖a - a₀‖ + ‖b - b₀‖) * ‖(u, v)‖ := by
    calc ‖b - b₀‖ * ‖u‖ ≤ ‖b - b₀‖ * ‖(u, v)‖ := mul_le_mul_of_nonneg_left hu (norm_nonneg _)
      _ ≤ (‖a - a₀‖ + ‖b - b₀‖) * ‖(u, v)‖ :=
          mul_le_mul_of_nonneg_right (le_add_of_nonneg_left (norm_nonneg _)) (norm_nonneg _)
  exact max_le (by positivity) (max_le h1 (max_le h2 (by positivity)))

set_option maxHeartbeats 600000 in
/-- Uniform `C¹`-closeness of a single chart-level perturbation term `pertTerm pd i triv c e`
on compact sets `K_β × K_w × K_dw × K_y ⊆ Dom`. -/
lemma pertTerm_c1_close_single
    {a : StableThickened J β α} (pd : ∀ i : ι, PatchData α a i) (i : ι)
    {p_i : (pd i).Q.T} (triv : LocalFibreTriv (pd i).Q (pd i).b₀ p_i)
    (c : PartialHomeomorph X E)
    (hc : letI := J.ac.manifold; c ∈ IsManifold.maximalAtlas 𝓘(ℝ, E) ∞ X)
    (K_β : Set (BaseModel g (n + (α i).r))) (hKβ_comp : IsCompact K_β)
    (hKβ_sub : K_β ⊆ (chartAt (BaseModel g (n + (α i).r)) (pd i).b₀).target ∩
      (chartAt (BaseModel g (n + (α i).r)) (pd i).b₀).symm ⁻¹' (triv.U_B ∩ (pd i).f.target))
    (K_w K_dw : Set ℂ) (hKw_comp : IsCompact K_w) (hKw_sub : K_w ⊆ ball (0 : ℂ) triv.R)
    (hKdw_comp : IsCompact K_dw)
    (K_y : Set E) (hKy_comp : IsCompact K_y) (hKy_sub : K_y ⊆ c.target)
    (M_dw M_ddw : ℝ) (hM_dw : 0 ≤ M_dw) (hM_ddw : 0 ≤ M_ddw)
    (e₀ : (α i).E) {ε : ℝ} (hε : 0 < ε) :
    ∃ (δ_q : ℝ) (W_e : Set (α i).E),
      0 < δ_q ∧ @IsOpen _ (moduleTopology ℝ (α i).E) W_e ∧ e₀ ∈ W_e ∧
      ∀ (e : (α i).E), e ∈ W_e →
      ∀ (β_b β₀ : BaseModel g (n + (α i).r)), β_b ∈ K_β → β₀ ∈ K_β → ‖β_b - β₀‖ < δ_q →
      ∀ {R₁ : ℝ} (g_f g₀ : ℂ → ℂ),
        DifferentiableOn ℂ g_f (ball 0 R₁) → DifferentiableOn ℂ g₀ (ball 0 R₁) →
        ∀ z ∈ ball (0 : ℂ) R₁,
          g_f z ∈ K_w → g₀ z ∈ K_w → deriv g_f z ∈ K_dw → deriv g₀ z ∈ K_dw →
          ‖deriv g₀ z‖ ≤ M_dw → ‖deriv (deriv g₀) z‖ ≤ M_ddw →
          ‖g_f z - g₀ z‖ < δ_q → ‖deriv g_f z - deriv g₀ z‖ < δ_q →
          ‖deriv (deriv g_f) z - deriv (deriv g₀) z‖ < δ_q →
          ∀ y ∈ K_y,
            let F_i : ℂ × E → E := fun p => pertTerm pd i triv c e (β_b, g_f p.1, deriv g_f p.1, p.2)
            let F₀_i : ℂ × E → E := fun p => pertTerm pd i triv c e₀ (β₀, g₀ p.1, deriv g₀ p.1, p.2)
            ‖F_i (z, y) - F₀_i (z, y)‖ < ε ∧
            ‖fderiv ℝ F_i (z, y) - fderiv ℝ F₀_i (z, y)‖ < ε := by
  letI := J.ac.manifold
  letI : FiniteDimensional ℝ E := J.ac.finite
  letI : TopologicalSpace (α i).E := moduleTopology ℝ (α i).E
  haveI : IsModuleTopology ℝ (α i).E := ⟨rfl⟩
  haveI : Finite (α i).Γ := (α i).family.fin
  haveI : Module.Finite (MonoidAlgebra ℝ (α i).Γ) (α i).E := (α i).obstruction.finite
  haveI : Module.Finite ℝ (MonoidAlgebra ℝ (α i).Γ) :=
    Module.Finite.of_basis (Finsupp.basisSingleOne : Basis (α i).Γ ℝ (MonoidAlgebra ℝ (α i).Γ))
  haveI : FiniteDimensional ℝ (α i).E := Module.Finite.trans (MonoidAlgebra ℝ (α i).Γ) (α i).E
  let B := Module.finBasis ℝ (α i).E
  let d := Module.finrank ℝ (α i).E
  let cb := chartAt (BaseModel g (n + (α i).r)) (pd i).b₀
  let U_β : Set (BaseModel g (n + (α i).r)) := cb.target ∩ cb.symm ⁻¹' (triv.U_B ∩ (pd i).f.target)
  let Dom := U_β ×ˢ ball (0 : ℂ) triv.R ×ˢ (Set.univ : Set ℂ) ×ˢ c.target
  have hUβ_open : IsOpen U_β :=
    cb.continuousOn_symm.isOpen_inter_preimage cb.open_target (triv.U_B_open.inter (pd i).f.open_target)
  have hDom_open : IsOpen Dom := hUβ_open.prod (isOpen_ball.prod (isOpen_univ.prod c.open_target))
  let K := K_β ×ˢ K_w ×ˢ K_dw ×ˢ K_y
  have hK_comp : IsCompact K := hKβ_comp.prod (hKw_comp.prod (hKdw_comp.prod hKy_comp))
  have hK_sub : K ⊆ Dom := fun q hq => ⟨hKβ_sub hq.1, hKw_sub hq.2.1, trivial, hKy_sub hq.2.2.2⟩
  -- Basis expansion of pertTerm
  have hexp : ∀ (e : (α i).E) (q),
      pertTerm pd i triv c e q = ∑ k : Fin d, (B.repr e k) • pertTerm pd i triv c (B k) q := by
    intro e q
    have hsum : e = ∑ k : Fin d, (B.repr e k) • B k := (B.sum_repr e).symm
    conv_lhs => rw [hsum]
    clear hsum
    induction (Finset.univ : Finset (Fin d)) using Finset.induction_on with
    | empty =>
      simp only [Finset.sum_empty]
      have h0 := pertTerm_smul pd i triv c 0 (0 : (α i).E) q
      simpa using h0
    | @insert a s ha ih =>
      rw [Finset.sum_insert ha, Finset.sum_insert ha, pertTerm_add, pertTerm_smul, ih]
  -- Bounds and uniform continuity for each basis element k : Fin d
  let f_k : Fin d → BaseModel g (n + (α i).r) × ℂ × ℂ × E → E :=
    fun k => pertTerm pd i triv c (B k)
  have hf_cd : ∀ k, ContDiffOn ℝ ∞ (f_k k) Dom :=
    fun k => pertTerm_contDiffOn pd i triv c hc (B k)
  have hf_cont : ∀ k, ContinuousOn (f_k k) K := fun k => (hf_cd k).continuousOn.mono hK_sub
  have hdf_cont : ∀ k, ContinuousOn (fderiv ℝ (f_k k)) K := fun k =>
    ((hf_cd k).continuousOn_fderiv_of_isOpen hDom_open (by simp)).mono hK_sub
  -- Choose uniform bounds M0, M1 across all k : Fin d
  have hM0_ex : ∀ k : Fin d, ∃ C : ℝ, 0 ≤ C ∧ ∀ q ∈ K, ‖f_k k q‖ ≤ C := fun k => by
    obtain ⟨C, hC⟩ := hK_comp.exists_bound_of_continuousOn (hf_cont k)
    exact ⟨max C 0, le_max_right _ _, fun q hq => le_trans (hC q hq) (le_max_left _ _)⟩
  have hM1_ex : ∀ k : Fin d, ∃ C : ℝ, 0 ≤ C ∧ ∀ q ∈ K, ‖fderiv ℝ (f_k k) q‖ ≤ C := fun k => by
    obtain ⟨C, hC⟩ := hK_comp.exists_bound_of_continuousOn (hdf_cont k)
    exact ⟨max C 0, le_max_right _ _, fun q hq => le_trans (hC q hq) (le_max_left _ _)⟩
  let M0 : ℝ := 1 + ∑ k : Fin d, (hM0_ex k).choose
  let M1 : ℝ := 1 + ∑ k : Fin d, (hM1_ex k).choose
  have hM0_pos : 0 < M0 := by
    have : 0 ≤ ∑ k : Fin d, (hM0_ex k).choose := Finset.sum_nonneg fun k _ => (hM0_ex k).choose_spec.1
    dsimp only [M0]; linarith
  have hM1_pos : 0 < M1 := by
    have : 0 ≤ ∑ k : Fin d, (hM1_ex k).choose := Finset.sum_nonneg fun k _ => (hM1_ex k).choose_spec.1
    dsimp only [M1]; linarith
  have hM0_bound : ∀ k q, q ∈ K → ‖f_k k q‖ ≤ M0 := fun k q hq => by
    calc ‖f_k k q‖ ≤ (hM0_ex k).choose := (hM0_ex k).choose_spec.2 q hq
      _ ≤ ∑ j : Fin d, (hM0_ex j).choose :=
          Finset.single_le_sum (fun j _ => (hM0_ex j).choose_spec.1) (Finset.mem_univ k)
      _ ≤ M0 := by dsimp only [M0]; linarith
  have hM1_bound : ∀ k q, q ∈ K → ‖fderiv ℝ (f_k k) q‖ ≤ M1 := fun k q hq => by
    calc ‖fderiv ℝ (f_k k) q‖ ≤ (hM1_ex k).choose := (hM1_ex k).choose_spec.2 q hq
      _ ≤ ∑ j : Fin d, (hM1_ex j).choose :=
          Finset.single_le_sum (fun j _ => (hM1_ex j).choose_spec.1) (Finset.mem_univ k)
      _ ≤ M1 := by dsimp only [M1]; linarith
  let C_e0 : ℝ := 1 + ∑ k : Fin d, ‖B.repr e₀ k‖
  have hCe0_pos : 0 < C_e0 := by
    have : 0 ≤ ∑ k : Fin d, ‖B.repr e₀ k‖ := Finset.sum_nonneg fun k _ => norm_nonneg _
    dsimp only [C_e0]; linarith
  let C_D : ℝ := 1 + (M_dw + 1) + (M_ddw + 1)
  have hCD_pos : 0 < C_D := by positivity
  let N_d : ℝ := (d : ℝ) + 1
  have hNd_pos : 0 < N_d := by positivity
  let η_f : ℝ := ε / (4 * N_d * C_e0 * C_D)
  have hηf_pos : 0 < η_f := by positivity
  let η_e : ℝ := ε / (4 * N_d * (M0 + M1 * C_D))
  have hηe_pos : 0 < η_e := by positivity
  -- Uniform continuity of f_k and fderiv f_k on K
  have huc : ∀ k : Fin d, ∃ δ_k : ℝ, 0 < δ_k ∧
      ∀ q₁ ∈ K, ∀ q₂ ∈ K, ‖q₁ - q₂‖ < δ_k →
        ‖f_k k q₁ - f_k k q₂‖ < η_f ∧ ‖fderiv ℝ (f_k k) q₁ - fderiv ℝ (f_k k) q₂‖ < η_f := fun k => by
    obtain ⟨δ1, hδ1_pos, hδ1⟩ := Metric.uniformContinuousOn_iff.mp
      (hK_comp.uniformContinuousOn_of_continuous (hf_cont k)) η_f hηf_pos
    obtain ⟨δ2, hδ2_pos, hδ2⟩ := Metric.uniformContinuousOn_iff.mp
      (hK_comp.uniformContinuousOn_of_continuous (hdf_cont k)) η_f hηf_pos
    refine ⟨min δ1 δ2, lt_min hδ1_pos hδ2_pos, fun q₁ hq₁ q₂ hq₂ hdist => ?_⟩
    rw [← dist_eq_norm] at hdist
    exact ⟨by simpa [dist_eq_norm] using hδ1 q₁ hq₁ q₂ hq₂ (lt_of_lt_of_le hdist (min_le_left _ _)),
      by simpa [dist_eq_norm] using hδ2 q₁ hq₁ q₂ hq₂ (lt_of_lt_of_le hdist (min_le_right _ _))⟩
  let δ_uc : ℝ :=
    if h : (Finset.univ : Finset (Fin d)).Nonempty then
      (Finset.univ : Finset (Fin d)).inf' h (fun k => (huc k).choose)
    else 1
  have hδuc_pos : 0 < δ_uc := by
    dsimp only [δ_uc]
    split_ifs with h
    · exact (Finset.lt_inf'_iff h).mpr fun k _ => (huc k).choose_spec.1
    · exact zero_lt_one
  have hδuc_le : ∀ k : Fin d, δ_uc ≤ (huc k).choose := fun k => by
    dsimp only [δ_uc]
    rw [dif_pos ⟨k, Finset.mem_univ k⟩]
    exact Finset.inf'_le _ (Finset.mem_univ k)
  let δ_q : ℝ := min (min δ_uc 1) (ε / (8 * N_d * C_e0 * M1))
  have hδq_pos : 0 < δ_q := lt_min (lt_min hδuc_pos zero_lt_one) (by positivity)
  let W_e : Set (α i).E := ⋂ k : Fin d, (fun e : (α i).E => B.repr e k) ⁻¹' ball (B.repr e₀ k) η_e
  have hWe_open : IsOpen W_e := by
    refine isOpen_iInter_of_finite fun k => ?_
    have hcont : Continuous (fun e : (α i).E => B.repr e k) :=
      IsModuleTopology.continuous_of_linearMap (B.coord k)
    exact isOpen_ball.preimage hcont
  have he₀_We : e₀ ∈ W_e := Set.mem_iInter.mpr fun k => mem_ball_self hηe_pos
  refine ⟨δ_q, W_e, hδq_pos, hWe_open, he₀_We, ?_⟩
  intro e he β_b β₀ hβ hβ₀ hβ_dist R₁ g_f g₀ hg hg₀ z hz hgw hg₀w hdgw hdg₀w
    hMdg₀ hMddg₀ hg_dist hdg_dist hddg_dist y hy
  let q₁ : BaseModel g (n + (α i).r) × ℂ × ℂ × E := (β_b, g_f z, deriv g_f z, y)
  let q₀ : BaseModel g (n + (α i).r) × ℂ × ℂ × E := (β₀, g₀ z, deriv g₀ z, y)
  have hq₁_K : q₁ ∈ K := ⟨hβ, hgw, hdgw, hy⟩
  have hq₀_K : q₀ ∈ K := ⟨hβ₀, hg₀w, hdg₀w, hy⟩
  have hq_dist : ‖q₁ - q₀‖ < δ_uc := by
    have hlt : ‖q₁ - q₀‖ < δ_q := by
      simp only [q₁, q₀, Prod.mk_sub_mk, sub_self, Prod.norm_def, norm_zero]
      exact max_lt hβ_dist (max_lt hg_dist (max_lt hdg_dist hδq_pos))
    exact lt_of_lt_of_le hlt (le_trans (min_le_left _ _) (min_le_left _ _))
  have he_diff : ∀ k : Fin d, ‖B.repr e k - B.repr e₀ k‖ < η_e := fun k => by
    have hk := Set.mem_iInter.mp he k
    simpa [mem_ball, dist_eq_norm] using hk
  have hCe0_ge : ∀ k : Fin d, ‖B.repr e₀ k‖ ≤ C_e0 := fun k => by
    calc ‖B.repr e₀ k‖ ≤ ∑ j : Fin d, ‖B.repr e₀ j‖ :=
          Finset.single_le_sum (fun j _ => norm_nonneg _) (Finset.mem_univ k)
      _ ≤ C_e0 := by dsimp only [C_e0]; linarith
  have hD₁_le : ‖(argDeriv (B_mod := BaseModel g (n + (α i).r)) (E := E)
      (deriv g_f z) (deriv (deriv g_f) z))‖ ≤ C_D := by
    have h1 : ‖deriv g_f z‖ ≤ M_dw + 1 := by
      calc ‖deriv g_f z‖ ≤ ‖deriv g₀ z‖ + ‖deriv g_f z - deriv g₀ z‖ := norm_le_insert' _ _
        _ ≤ M_dw + 1 := add_le_add hMdg₀ (le_of_lt (lt_of_lt_of_le hdg_dist (le_trans (min_le_left _ _) (min_le_right _ _))))
    have h2 : ‖deriv (deriv g_f) z‖ ≤ M_ddw + 1 := by
      calc ‖deriv (deriv g_f) z‖ ≤ ‖deriv (deriv g₀) z‖ + ‖deriv (deriv g_f) z - deriv (deriv g₀) z‖ :=
            norm_le_insert' _ _
        _ ≤ M_ddw + 1 := add_le_add hMddg₀ (le_of_lt (lt_of_lt_of_le hddg_dist (le_trans (min_le_left _ _) (min_le_right _ _))))
    calc ‖(argDeriv (B_mod := BaseModel g (n + (α i).r)) (E := E)
            (deriv g_f z) (deriv (deriv g_f) z))‖
        ≤ 1 + ‖deriv g_f z‖ + ‖deriv (deriv g_f) z‖ := opNorm_argDeriv_le _ _
      _ ≤ C_D := by dsimp only [C_D]; linarith
  have hD_diff : ‖(argDeriv (B_mod := BaseModel g (n + (α i).r)) (E := E)
      (deriv g_f z) (deriv (deriv g_f) z)) - argDeriv (deriv g₀ z) (deriv (deriv g₀) z)‖ <
      2 * δ_q := by
    calc ‖(argDeriv (B_mod := BaseModel g (n + (α i).r)) (E := E)
            (deriv g_f z) (deriv (deriv g_f) z)) - argDeriv (deriv g₀ z) (deriv (deriv g₀) z)‖
        ≤ ‖deriv g_f z - deriv g₀ z‖ + ‖deriv (deriv g_f) z - deriv (deriv g₀) z‖ :=
          opNorm_argDeriv_sub_le _ _ _ _
      _ < δ_q + δ_q := add_lt_add hdg_dist hddg_dist
      _ = 2 * δ_q := by ring
  -- C⁰ bound
  constructor
  · dsimp only
    rw [hexp e q₁, hexp e₀ q₀, ← Finset.sum_sub_distrib]
    calc ‖∑ k : Fin d, (B.repr e k • f_k k q₁ - B.repr e₀ k • f_k k q₀)‖
        ≤ ∑ k : Fin d, ‖B.repr e k • f_k k q₁ - B.repr e₀ k • f_k k q₀‖ := norm_sum_le _ _
      _ ≤ ∑ _k : Fin d, (ε / (2 * N_d)) := by
          refine Finset.sum_le_sum fun k _ => ?_
          have hsplit : B.repr e k • f_k k q₁ - B.repr e₀ k • f_k k q₀ =
              (B.repr e k - B.repr e₀ k) • f_k k q₁ + B.repr e₀ k • (f_k k q₁ - f_k k q₀) := by
            rw [sub_smul, smul_sub]; abel
          rw [hsplit]
          have huc_k := (huc k).choose_spec.2 q₁ hq₁_K q₀ hq₀_K (lt_of_lt_of_le hq_dist (hδuc_le k))
          have hterm1 : ‖(B.repr e k - B.repr e₀ k) • f_k k q₁‖ ≤ ε / (4 * N_d) := by
            rw [norm_smul]
            calc ‖B.repr e k - B.repr e₀ k‖ * ‖f_k k q₁‖
                ≤ η_e * M0 := mul_le_mul (le_of_lt (he_diff k)) (hM0_bound k q₁ hq₁_K)
                  (norm_nonneg _) (le_of_lt hηe_pos)
              _ ≤ η_e * (M0 + M1 * C_D) :=
                  mul_le_mul_of_nonneg_left (le_add_of_nonneg_right (by positivity)) (le_of_lt hηe_pos)
              _ = ε / (4 * N_d) := by dsimp only [η_e]; field_simp; ring
          have hterm2 : ‖B.repr e₀ k • (f_k k q₁ - f_k k q₀)‖ ≤ ε / (4 * N_d) := by
            rw [norm_smul]
            calc ‖B.repr e₀ k‖ * ‖f_k k q₁ - f_k k q₀‖
                ≤ C_e0 * η_f := mul_le_mul (hCe0_ge k) (le_of_lt huc_k.1)
                  (norm_nonneg _) (le_of_lt hCe0_pos)
              _ ≤ C_e0 * (η_f * C_D) := by
                  have hCD1 : 1 ≤ C_D := by dsimp only [C_D]; linarith
                  exact mul_le_mul_of_nonneg_left (le_mul_of_one_le_right (le_of_lt hηf_pos) hCD1)
                    (le_of_lt hCe0_pos)
              _ = ε / (4 * N_d) := by dsimp only [η_f]; field_simp; ring
          calc ‖(B.repr e k - B.repr e₀ k) • f_k k q₁ + B.repr e₀ k • (f_k k q₁ - f_k k q₀)‖
              ≤ ‖(B.repr e k - B.repr e₀ k) • f_k k q₁‖ + ‖B.repr e₀ k • (f_k k q₁ - f_k k q₀)‖ :=
                norm_add_le _ _
            _ ≤ ε / (4 * N_d) + ε / (4 * N_d) := add_le_add hterm1 hterm2
            _ = ε / (2 * N_d) := by field_simp; ring
      _ = (d : ℝ) * (ε / (2 * N_d)) := by simp
      _ < ε := by
          have hlt : (d : ℝ) < 2 * N_d := by dsimp only [N_d]; linarith
          calc (d : ℝ) * (ε / (2 * N_d)) < (2 * N_d) * (ε / (2 * N_d)) :=
                mul_lt_mul_of_pos_right hlt (by positivity)
            _ = ε := mul_div_cancel₀ ε (by positivity)
  -- C¹ bound via HasFDerivAt
  · let D₁ := argDeriv (B_mod := BaseModel g (n + (α i).r)) (E := E) (deriv g_f z) (deriv (deriv g_f) z)
    let D₀ := argDeriv (B_mod := BaseModel g (n + (α i).r)) (E := E) (deriv g₀ z) (deriv (deriv g₀) z)
    have hfd_F : fderiv ℝ (fun p : ℂ × E => pertTerm pd i triv c e (β_b, g_f p.1, deriv g_f p.1, p.2)) (z, y) =
        ∑ k : Fin d, (B.repr e k) • (fderiv ℝ (f_k k) q₁).comp D₁ := by
      have hhas : HasFDerivAt (fun p : ℂ × E =>
          ∑ k : Fin d, (B.repr e k) • f_k k (β_b, g_f p.1, deriv g_f p.1, p.2))
          (∑ k : Fin d, (B.repr e k) • (fderiv ℝ (f_k k) q₁).comp D₁) (z, y) := by
        refine HasFDerivAt.sum fun k _ => ?_
        have hdk : HasFDerivAt (f_k k) (fderiv ℝ (f_k k) q₁) q₁ :=
          (((hf_cd k).differentiableOn (by simp) q₁ (hK_sub hq₁_K)).differentiableAt
            (hDom_open.mem_nhds (hK_sub hq₁_K))).hasFDerivAt
        exact (hdk.comp (z, y) (hasFDerivAt_arg β_b hg hz y)).const_smul (B.repr e k)
      have heq : (fun p : ℂ × E => pertTerm pd i triv c e (β_b, g_f p.1, deriv g_f p.1, p.2)) =
          (fun p : ℂ × E => ∑ k : Fin d, (B.repr e k) • f_k k (β_b, g_f p.1, deriv g_f p.1, p.2)) :=
        funext fun p => hexp e _
      rw [heq]
      exact hhas.fderiv
    have hfd_F₀ : fderiv ℝ (fun p : ℂ × E => pertTerm pd i triv c e₀ (β₀, g₀ p.1, deriv g₀ p.1, p.2)) (z, y) =
        ∑ k : Fin d, (B.repr e₀ k) • (fderiv ℝ (f_k k) q₀).comp D₀ := by
      have hhas : HasFDerivAt (fun p : ℂ × E =>
          ∑ k : Fin d, (B.repr e₀ k) • f_k k (β₀, g₀ p.1, deriv g₀ p.1, p.2))
          (∑ k : Fin d, (B.repr e₀ k) • (fderiv ℝ (f_k k) q₀).comp D₀) (z, y) := by
        refine HasFDerivAt.sum fun k _ => ?_
        have hdk : HasFDerivAt (f_k k) (fderiv ℝ (f_k k) q₀) q₀ :=
          (((hf_cd k).differentiableOn (by simp) q₀ (hK_sub hq₀_K)).differentiableAt
            (hDom_open.mem_nhds (hK_sub hq₀_K))).hasFDerivAt
        exact (hdk.comp (z, y) (hasFDerivAt_arg β₀ hg₀ hz y)).const_smul (B.repr e₀ k)
      have heq : (fun p : ℂ × E => pertTerm pd i triv c e₀ (β₀, g₀ p.1, deriv g₀ p.1, p.2)) =
          (fun p : ℂ × E => ∑ k : Fin d, (B.repr e₀ k) • f_k k (β₀, g₀ p.1, deriv g₀ p.1, p.2)) :=
        funext fun p => hexp e₀ _
      rw [heq]
      exact hhas.fderiv
    rw [hfd_F, hfd_F₀, ← Finset.sum_sub_distrib]
    calc ‖∑ k : Fin d, ((B.repr e k) • (fderiv ℝ (f_k k) q₁).comp D₁ -
            (B.repr e₀ k) • (fderiv ℝ (f_k k) q₀).comp D₀)‖
        ≤ ∑ k : Fin d, ‖(B.repr e k) • (fderiv ℝ (f_k k) q₁).comp D₁ -
            (B.repr e₀ k) • (fderiv ℝ (f_k k) q₀).comp D₀‖ := norm_sum_le _ _
      _ ≤ ∑ _k : Fin d, (3 * ε / (4 * N_d)) := by
          refine Finset.sum_le_sum fun k _ => ?_
          have hnorm_smul_clm : ∀ (r : ℝ) (L : ℂ × E →L[ℝ] E), ‖r • L‖ ≤ ‖r‖ * ‖L‖ := fun r L =>
            ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun v => by
              change ‖r • L v‖ ≤ _
              rw [norm_smul, mul_assoc]
              exact mul_le_mul_of_nonneg_left (L.le_opNorm v) (norm_nonneg r)
          have hsplit : (B.repr e k) • (fderiv ℝ (f_k k) q₁).comp D₁ -
              (B.repr e₀ k) • (fderiv ℝ (f_k k) q₀).comp D₀ =
              (B.repr e k - B.repr e₀ k) • (fderiv ℝ (f_k k) q₁).comp D₁ +
              (B.repr e₀ k) • ((fderiv ℝ (f_k k) q₁ - fderiv ℝ (f_k k) q₀).comp D₁) +
              (B.repr e₀ k) • ((fderiv ℝ (f_k k) q₀).comp (D₁ - D₀)) := by
            apply ContinuousLinearMap.ext; intro v
            simp only [ContinuousLinearMap.sub_apply, ContinuousLinearMap.add_apply,
              ContinuousLinearMap.smul_apply, ContinuousLinearMap.comp_apply, map_sub]
            rw [sub_smul, smul_sub, smul_sub]
            abel
          rw [hsplit]
          have huc_k := (huc k).choose_spec.2 q₁ hq₁_K q₀ hq₀_K (lt_of_lt_of_le hq_dist (hδuc_le k))
          have ht1 : ‖(B.repr e k - B.repr e₀ k) • (fderiv ℝ (f_k k) q₁).comp D₁‖ ≤ ε / (4 * N_d) := by
            have hcomp : ‖(fderiv ℝ (f_k k) q₁).comp D₁‖ ≤ M1 * C_D :=
              le_trans (ContinuousLinearMap.opNorm_comp_le _ _)
                (mul_le_mul (hM1_bound k q₁ hq₁_K) hD₁_le (norm_nonneg _) (le_of_lt hM1_pos))
            calc ‖(B.repr e k - B.repr e₀ k) • (fderiv ℝ (f_k k) q₁).comp D₁‖
                ≤ ‖B.repr e k - B.repr e₀ k‖ * ‖(fderiv ℝ (f_k k) q₁).comp D₁‖ := hnorm_smul_clm _ _
              _ ≤ η_e * (M1 * C_D) := mul_le_mul (le_of_lt (he_diff k)) hcomp
                  (norm_nonneg _) (le_of_lt hηe_pos)
              _ ≤ η_e * (M0 + M1 * C_D) :=
                  mul_le_mul_of_nonneg_left (le_add_of_nonneg_left (le_of_lt hM0_pos)) (le_of_lt hηe_pos)
              _ = ε / (4 * N_d) := by dsimp only [η_e]; field_simp; ring
          have ht2 : ‖(B.repr e₀ k) • ((fderiv ℝ (f_k k) q₁ - fderiv ℝ (f_k k) q₀).comp D₁)‖ ≤
              ε / (4 * N_d) := by
            have hcomp : ‖(fderiv ℝ (f_k k) q₁ - fderiv ℝ (f_k k) q₀).comp D₁‖ ≤ η_f * C_D :=
              le_trans (ContinuousLinearMap.opNorm_comp_le _ _)
                (mul_le_mul (le_of_lt huc_k.2) hD₁_le (norm_nonneg _) (le_of_lt hηf_pos))
            calc ‖(B.repr e₀ k) • ((fderiv ℝ (f_k k) q₁ - fderiv ℝ (f_k k) q₀).comp D₁)‖
                ≤ ‖B.repr e₀ k‖ * ‖(fderiv ℝ (f_k k) q₁ - fderiv ℝ (f_k k) q₀).comp D₁‖ := hnorm_smul_clm _ _
              _ ≤ C_e0 * (η_f * C_D) := mul_le_mul (hCe0_ge k) hcomp (norm_nonneg _) (le_of_lt hCe0_pos)
              _ = ε / (4 * N_d) := by dsimp only [η_f]; field_simp; ring
          have ht3 : ‖(B.repr e₀ k) • ((fderiv ℝ (f_k k) q₀).comp (D₁ - D₀))‖ ≤ ε / (4 * N_d) := by
            have hcomp : ‖(fderiv ℝ (f_k k) q₀).comp (D₁ - D₀)‖ ≤ M1 * (2 * δ_q) :=
              le_trans (ContinuousLinearMap.opNorm_comp_le _ _)
                (mul_le_mul (hM1_bound k q₀ hq₀_K) (le_of_lt hD_diff) (norm_nonneg _) (le_of_lt hM1_pos))
            calc ‖(B.repr e₀ k) • ((fderiv ℝ (f_k k) q₀).comp (D₁ - D₀))‖
                ≤ ‖B.repr e₀ k‖ * ‖(fderiv ℝ (f_k k) q₀).comp (D₁ - D₀)‖ := hnorm_smul_clm _ _
              _ ≤ C_e0 * (M1 * (2 * δ_q)) := mul_le_mul (hCe0_ge k) hcomp (norm_nonneg _) (le_of_lt hCe0_pos)
              _ ≤ C_e0 * (M1 * (2 * (ε / (8 * N_d * C_e0 * M1)))) := by
                  refine mul_le_mul_of_nonneg_left ?_ (le_of_lt hCe0_pos)
                  refine mul_le_mul_of_nonneg_left ?_ (le_of_lt hM1_pos)
                  exact mul_le_mul_of_nonneg_left (min_le_right _ _) (by norm_num)
              _ = ε / (4 * N_d) := by field_simp; ring
          calc ‖(B.repr e k - B.repr e₀ k) • (fderiv ℝ (f_k k) q₁).comp D₁ +
                  (B.repr e₀ k) • ((fderiv ℝ (f_k k) q₁ - fderiv ℝ (f_k k) q₀).comp D₁) +
                  (B.repr e₀ k) • ((fderiv ℝ (f_k k) q₀).comp (D₁ - D₀))‖
              ≤ ‖(B.repr e k - B.repr e₀ k) • (fderiv ℝ (f_k k) q₁).comp D₁‖ +
                  ‖(B.repr e₀ k) • ((fderiv ℝ (f_k k) q₁ - fderiv ℝ (f_k k) q₀).comp D₁)‖ +
                  ‖(B.repr e₀ k) • ((fderiv ℝ (f_k k) q₀).comp (D₁ - D₀))‖ :=
                le_trans (norm_add_le _ _) (add_le_add_right (norm_add_le _ _) _)
            _ ≤ ε / (4 * N_d) + ε / (4 * N_d) + ε / (4 * N_d) :=
                add_le_add (add_le_add ht1 ht2) ht3
            _ = 3 * ε / (4 * N_d) := by ring
      _ = (d : ℝ) * (3 * ε / (4 * N_d)) := by simp
      _ < ε := by
          have hlt : (d : ℝ) < 4 * N_d / 3 := by dsimp only [N_d]; linarith
          calc (d : ℝ) * (3 * ε / (4 * N_d)) < (4 * N_d / 3) * (3 * ε / (4 * N_d)) :=
                mul_lt_mul_of_pos_right hlt (by positivity)
            _ = ε := by field_simp; ring

end PertTermClose

end ImplicitAtlas.Impl.Full.GW.AtlasRegularity.SliceComparison.Comp.Bwd.Nonempty.Track.RhsCloseness
end
