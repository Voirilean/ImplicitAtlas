import ImplicitAtlas.Impl.Full.XP.Completion.HamiltonianFloer.TrajCompactEnergyBound.SmoothRetract
import ImplicitAtlas.Impl.Full.XP.Completion.HamiltonianFloer.TrajCompactEnergyBound.CylinderStokes

/-!
# Uniform Symplectic Area Bound for Smooth Collars

Proves `exists_pullback_omega_bound` on the compact closed tube `cthickening (eps/2)` and
`exists_collar_area_const` bounding the symplectic integral of `collarMap R g₀ g₁`.
-/

set_option maxHeartbeats 800000

noncomputable section

open scoped Classical Topology Manifold ContDiff
open Filter Set

namespace ImplicitAtlas.Impl.Full.XP.Completion.HamiltonianFloer.TrajCompactEnergyBound.CollarArea

open ImplicitAtlas.Full
open ImplicitAtlas.Impl.Full.GW.GromovEnergyBound.Target
open ImplicitAtlas.Impl.Full.XP.Completion.HamiltonianFloer.CappedGeometry.AreaAction.DiskIntegral
open ImplicitAtlas.Impl.Full.XP.Completion.HamiltonianFloer.TrajCompactEnergyBound.SmoothRetract
open ImplicitAtlas.Impl.Full.XP.Completion.HamiltonianFloer.TrajCompactEnergyBound.CylinderStokes

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
variable {X : Type} [MetricSpace X] [ChartedSpace E X]

/-- Uniform pointwise bound on `R.proj^* ω` over the compact closed tube `cthickening (eps/2)`. -/
theorem exists_pullback_omega_bound (M : GW.ClosedSymplectic E X) (R : SmoothRetractData E X) :
    ∃ C₀ : ℝ, 0 ≤ C₀ ∧ ∀ y ∈ Metric.cthickening (R.eps / 2) (Set.range R.embed),
      ∀ v w : EuclideanSpace ℝ (Fin R.dim),
        |M.symp.omega (R.proj y)
          (mfderiv 𝓘(ℝ, EuclideanSpace ℝ (Fin R.dim)) 𝓘(ℝ, E) R.proj y v)
          (mfderiv 𝓘(ℝ, EuclideanSpace ℝ (Fin R.dim)) 𝓘(ℝ, E) R.proj y w)| ≤
          C₀ * ‖v‖ * ‖w‖ := by
  haveI : CompactSpace X := M.compact
  haveI : IsManifold 𝓘(ℝ, E) ∞ X := M.symp.manifold
  let K : Set (EuclideanSpace ℝ (Fin R.dim)) := Metric.cthickening (R.eps / 2) (Set.range R.embed)
  have hK_cpt : IsCompact K := (isCompact_range R.smooth_embed.continuous).cthickening
  have hK_sub : K ⊆ Metric.thickening R.eps (Set.range R.embed) :=
    Metric.cthickening_subset_thickening' (by linarith [R.eps_pos]) (by linarith [R.eps_pos]) _
  have hloc : ∀ y₀ ∈ K, ∃ (U : Set (EuclideanSpace ℝ (Fin R.dim))) (C : ℝ),
      IsOpen U ∧ y₀ ∈ U ∧ 0 ≤ C ∧ ∀ y ∈ U, ∀ v w : EuclideanSpace ℝ (Fin R.dim),
        |M.symp.omega (R.proj y)
          (mfderiv 𝓘(ℝ, EuclideanSpace ℝ (Fin R.dim)) 𝓘(ℝ, E) R.proj y v)
          (mfderiv 𝓘(ℝ, EuclideanSpace ℝ (Fin R.dim)) 𝓘(ℝ, E) R.proj y w)| ≤
          C * ‖v‖ * ‖w‖ := by
    intro y₀ hy₀
    let p : X := R.proj y₀
    let W : Set (EuclideanSpace ℝ (Fin R.dim)) :=
      Metric.thickening R.eps (Set.range R.embed) ∩ R.proj ⁻¹' (chartAt E p).source
    have hW_open : IsOpen W :=
      R.smoothOn_proj.continuousOn.isOpen_inter_preimage Metric.isOpen_thickening (chartAt E p).open_source
    have hy₀W : y₀ ∈ W := ⟨hK_sub hy₀, mem_chart_source E p⟩
    let g : EuclideanSpace ℝ (Fin R.dim) → E := fun y => chartAt E p (R.proj y)
    have hg_cd : ContDiffOn ℝ ∞ g W := by
      have h1 : ContMDiffOn 𝓘(ℝ, EuclideanSpace ℝ (Fin R.dim)) 𝓘(ℝ, E) ∞ R.proj W :=
        R.smoothOn_proj.mono inter_subset_left
      have h2 : ContMDiffOn 𝓘(ℝ, E) 𝓘(ℝ, E) ∞ (chartAt E p) (chartAt E p).source :=
        contMDiffOn_chart
      exact contMDiffOn_iff_contDiffOn.mp (h2.comp h1 (fun _ hy => hy.2))
    have hcont_fn : ContinuousAt (fun y => ‖form M p (g y)‖ * ‖fderiv ℝ g y‖ ^ 2) y₀ := by
      have hg_at : ContDiffAt ℝ ∞ g y₀ := hg_cd.contDiffAt (hW_open.mem_nhds hy₀W)
      have hfp : ContinuousAt (form M p) (g y₀) :=
        (form_contDiffAt M p ((chartAt E p).map_source (mem_chart_source E p))).continuousAt
      have hf_at : ContinuousAt (fun y => form M p (g y)) y₀ := hfp.comp hg_at.continuousAt
      have hd_at : ContinuousAt (fderiv ℝ g) y₀ := (hg_at.fderiv_right (by simp : (0 : ℕ∞) + 1 ≤ ∞)).continuousAt
      exact ((continuous_norm (E := E →L[ℝ] E →L[ℝ] ℝ)).continuousAt.comp hf_at).mul
        (((continuous_norm (E := EuclideanSpace ℝ (Fin R.dim) →L[ℝ] E)).continuousAt.comp hd_at).pow 2)
    let C : ℝ := ‖form M p (g y₀)‖ * ‖fderiv ℝ g y₀‖ ^ 2 + 1
    have hC0 : 0 ≤ C := by positivity
    have hev : ∀ᶠ y in 𝓝 y₀, y ∈ W ∧ ‖form M p (g y)‖ * ‖fderiv ℝ g y‖ ^ 2 ≤ C :=
      Filter.Eventually.and (hW_open.mem_nhds hy₀W) (hcont_fn.eventually (ge_mem_nhds (lt_add_one _)))
    obtain ⟨U, hU_sub, hU_open, hy₀U⟩ := eventually_nhds_iff.mp hev
    refine ⟨U, C, hU_open, hy₀U, hC0, fun y hy v w => ?_⟩
    obtain ⟨hyW, hle⟩ := hU_sub y hy
    have hgy : g y ∈ (chartAt E p).target := (chartAt E p).map_source hyW.2
    have hproj_eq : R.proj =ᶠ[𝓝 y] (chartAt E p).symm ∘ g := by
      filter_upwards [hW_open.mem_nhds hyW] with z hz
      simp [Function.comp_apply, g, (chartAt E p).left_inv hz.2]
    have hmf : mfderiv 𝓘(ℝ, EuclideanSpace ℝ (Fin R.dim)) 𝓘(ℝ, E) R.proj y =
        (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) (chartAt E p).symm (g y)).comp (fderiv ℝ g y) := by
      rw [hproj_eq.mfderiv_eq]
      have hd1 : MDifferentiableAt 𝓘(ℝ, E) 𝓘(ℝ, E) (chartAt E p).symm (g y) :=
        symm_mdiff p hgy
      have hd2 : DifferentiableAt ℝ g y :=
        (hg_cd.contDiffAt (hW_open.mem_nhds hyW)).differentiableAt (by simp)
      rw [mfderiv_comp y hd1 hd2.mdifferentiableAt, mfderiv_eq_fderiv]
    have hpt : (chartAt E p).symm (g y) = R.proj y := by
      simpa [Function.comp_apply] using hproj_eq.self_of_nhds.symm
    have hval : M.symp.omega (R.proj y)
        (mfderiv 𝓘(ℝ, EuclideanSpace ℝ (Fin R.dim)) 𝓘(ℝ, E) R.proj y v)
        (mfderiv 𝓘(ℝ, EuclideanSpace ℝ (Fin R.dim)) 𝓘(ℝ, E) R.proj y w) =
        form M p (g y) (fderiv ℝ g y v) (fderiv ℝ g y w) := by
      rw [hmf, form_apply, chart_form M p hgy, hpt]
      rfl
    rw [hval]
    calc |form M p (g y) (fderiv ℝ g y v) (fderiv ℝ g y w)|
        ≤ ‖form M p (g y)‖ * ‖fderiv ℝ g y v‖ * ‖fderiv ℝ g y w‖ := by
          rw [← Real.norm_eq_abs]; exact (form M p (g y)).le_opNorm₂ _ _
      _ ≤ ‖form M p (g y)‖ * (‖fderiv ℝ g y‖ * ‖v‖) * (‖fderiv ℝ g y‖ * ‖w‖) := by
          gcongr <;> exact ContinuousLinearMap.le_opNorm _ _
      _ = (‖form M p (g y)‖ * ‖fderiv ℝ g y‖ ^ 2) * ‖v‖ * ‖w‖ := by ring
      _ ≤ C * ‖v‖ * ‖w‖ := by gcongr
  choose U C hU_open hyU hC0 hU_bd using hloc
  obtain ⟨s, hs⟩ := hK_cpt.elim_finite_subcover (fun y : K => U y.1 y.2)
    (fun y => hU_open y.1 y.2) (fun y hy => Set.mem_iUnion.2 ⟨⟨y, hy⟩, hyU y hy⟩)
  refine ⟨∑ y ∈ s, C y.1 y.2, Finset.sum_nonneg fun y _ => hC0 y.1 y.2, fun y hy v w => ?_⟩
  have hmem := hs hy
  simp only [Set.mem_iUnion, exists_prop] at hmem
  obtain ⟨y₀, hy₀s, hyU₀⟩ := hmem
  have hle : C y₀.1 y₀.2 ≤ ∑ z ∈ s, C z.1 z.2 :=
    Finset.single_le_sum (fun z _ => hC0 z.1 z.2) hy₀s
  exact le_trans (hU_bd y₀.1 y₀.2 y hyU₀ v w) (by gcongr)

/-- Uniform symplectic area bound for `collarMap R g₀ g₁` on `[0, 1] × [0, 2π]`. -/
theorem exists_collar_area_const (M : GW.ClosedSymplectic E X) (R : SmoothRetractData E X) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (g₀ g₁ : ℝ → X) (δ : ℝ),
      ContMDiff 𝓘(ℝ, ℝ) 𝓘(ℝ, E) ∞ g₀ → ContMDiff 𝓘(ℝ, ℝ) 𝓘(ℝ, E) ∞ g₁ →
      0 ≤ δ → δ ≤ R.eps / 2 →
      (∀ t, dist (R.embed (g₀ t)) (R.embed (g₁ t)) ≤ δ) →
      |∫ s in (0 : ℝ)..1, ∫ t in (0 : ℝ)..(2 * Real.pi),
        diskDensity M (fun z : ℂ => collarMap R g₀ g₁ (z.im, z.re)) ⟨s, t⟩| ≤
        C * δ * ∫ t in (0 : ℝ)..(2 * Real.pi),
          (‖deriv (R.embed ∘ g₀) t‖ + ‖deriv (R.embed ∘ g₁) t‖) := by
  haveI : IsManifold 𝓘(ℝ, E) ∞ X := M.symp.manifold
  obtain ⟨C₀, hC₀, hbd⟩ := exists_pullback_omega_bound M R
  refine ⟨C₀ * Real.pi, by positivity, fun g₀ g₁ δ hg₀ hg₁ hδ0 hδeps hd => ?_⟩
  have hde : ∀ t, dist (R.embed (g₀ t)) (R.embed (g₁ t)) < R.eps :=
    fun t => lt_of_le_of_lt (hd t) (by linarith [R.eps_pos])
  let e₀ := R.embed ∘ g₀
  let e₁ := R.embed ∘ g₁
  have he₀ : ContDiff ℝ ∞ e₀ := contMDiff_iff_contDiff.mp (R.smooth_embed.comp hg₀)
  have he₁ : ContDiff ℝ ∞ e₁ := contMDiff_iff_contDiff.mp (R.smooth_embed.comp hg₁)
  let G : ℂ → EuclideanSpace ℝ (Fin R.dim) := fun z => collarSeg R g₀ g₁ (z.im, z.re)
  have hG_cd : ContDiff ℝ ∞ G := by
    have hsin : ContDiff ℝ ∞ (fun z : ℂ => Real.sin (Real.pi / 2 * z.re)) :=
      Real.contDiff_sin.comp (contDiff_const.mul Complex.reCLM.contDiff)
    exact ((contDiff_const.sub hsin).smul (he₀.comp Complex.imCLM.contDiff)).add
      (hsin.smul (he₁.comp Complex.imCLM.contDiff))
  have hpt : ∀ s t : ℝ,
      |diskDensity M (fun z : ℂ => collarMap R g₀ g₁ (z.im, z.re)) ⟨s, t⟩| ≤
        C₀ * Real.pi * δ * (‖deriv e₀ t‖ + ‖deriv e₁ t‖) := fun s t => by
    let z : ℂ := ⟨s, t⟩
    have hGmem : G z ∈ Metric.cthickening (R.eps / 2) (Set.range R.embed) :=
      collarSeg_mem_cthickening R (fun τ => le_trans (hd τ) hδeps) (t, s)
    have hGth : G z ∈ Metric.thickening R.eps (Set.range R.embed) :=
      Metric.cthickening_subset_thickening' (by linarith [R.eps_pos]) (by linarith [R.eps_pos]) _ hGmem
    have hdp : MDifferentiableAt 𝓘(ℝ, EuclideanSpace ℝ (Fin R.dim)) 𝓘(ℝ, E) R.proj (G z) :=
      (R.smoothOn_proj.contMDiffAt (Metric.isOpen_thickening.mem_nhds hGth)).mdifferentiableAt (by simp)
    have hdG : DifferentiableAt ℝ G z := hG_cd.differentiable (by simp) z
    have hcomp : mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, E) (fun w : ℂ => collarMap R g₀ g₁ (w.im, w.re)) z =
        (mfderiv 𝓘(ℝ, EuclideanSpace ℝ (Fin R.dim)) 𝓘(ℝ, E) R.proj (G z)).comp (fderiv ℝ G z) := by
      change mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, E) (R.proj ∘ G) z = _
      rw [mfderiv_comp z hdp hdG.mdifferentiableAt, mfderiv_eq_fderiv]
    have hD1 : fderiv ℝ G z 1 = (Real.pi / 2 * Real.cos (Real.pi / 2 * s)) • (e₁ t - e₀ t) := by
      have h1 : HasDerivAt (fun x : ℝ => G ((x : ℂ) + Complex.I * t))
          ((Real.pi / 2 * Real.cos (Real.pi / 2 * s)) • (e₁ t - e₀ t)) s := by
        have hs : HasDerivAt (fun x : ℝ => Real.sin (Real.pi / 2 * x))
            (Real.cos (Real.pi / 2 * s) * (Real.pi / 2)) s := by
          simpa [mul_one] using (Real.hasDerivAt_sin (Real.pi / 2 * s)).comp s
            ((hasDerivAt_id s).const_mul (Real.pi / 2))
        have hcomb := ((hasDerivAt_const s (1 : ℝ)).sub hs).smul_const (e₀ t) |>.add
          (hs.smul_const (e₁ t))
        have hcomb' : HasDerivAt (fun x : ℝ => (1 - Real.sin (Real.pi / 2 * x)) • e₀ t +
            Real.sin (Real.pi / 2 * x) • e₁ t)
            ((Real.pi / 2 * Real.cos (Real.pi / 2 * s)) • (e₁ t - e₀ t)) s := by
          convert hcomb using 1
          rw [zero_sub, neg_smul, ← sub_eq_neg_add, ← smul_sub, mul_comm]
        simpa [G, collarSeg, e₀, e₁] using hcomb'
      have hline : HasDerivAt (fun x : ℝ => G ((x : ℂ) + Complex.I * t)) (fderiv ℝ G z 1) s := by
        have hc : HasDerivAt (fun x : ℝ => (x : ℂ) + Complex.I * t) (1 : ℂ) s := by
          simpa using (Complex.ofRealCLM.hasDerivAt (x := s)).add_const (Complex.I * t)
        have hz_eq : (s : ℂ) + Complex.I * t = z := by apply Complex.ext <;> simp [z]
        have hdG' : HasFDerivAt G (fderiv ℝ G z) ((s : ℂ) + Complex.I * t) := by
          rw [hz_eq]; exact hdG.hasFDerivAt
        exact hdG'.comp_hasDerivAt s hc
      exact hline.unique h1
    have hDI : fderiv ℝ G z Complex.I =
        (1 - Real.sin (Real.pi / 2 * s)) • deriv e₀ t + Real.sin (Real.pi / 2 * s) • deriv e₁ t := by
      have h1 : HasDerivAt (fun y : ℝ => G ((s : ℂ) + (y : ℂ) * Complex.I))
          ((1 - Real.sin (Real.pi / 2 * s)) • deriv e₀ t + Real.sin (Real.pi / 2 * s) • deriv e₁ t) t := by
        simpa [G, collarSeg, e₀, e₁] using
          ((he₀.differentiable (by simp) t).hasDerivAt.const_smul (1 - Real.sin (Real.pi / 2 * s))).add
            ((he₁.differentiable (by simp) t).hasDerivAt.const_smul (Real.sin (Real.pi / 2 * s)))
      have hline : HasDerivAt (fun y : ℝ => G ((s : ℂ) + (y : ℂ) * Complex.I))
          (fderiv ℝ G z Complex.I) t := by
        have hc : HasDerivAt (fun y : ℝ => (s : ℂ) + (y : ℂ) * Complex.I) Complex.I t := by
          simpa [one_mul] using ((Complex.ofRealCLM.hasDerivAt (x := t)).mul_const Complex.I).const_add (s : ℂ)
        have hz_eq : (s : ℂ) + (t : ℂ) * Complex.I = z := by apply Complex.ext <;> simp [z]
        have hdG' : HasFDerivAt G (fderiv ℝ G z) ((s : ℂ) + (t : ℂ) * Complex.I) := by
          rw [hz_eq]; exact hdG.hasFDerivAt
        exact hdG'.comp_hasDerivAt t hc
      exact hline.unique h1
    have hn1 : ‖fderiv ℝ G z 1‖ ≤ (Real.pi / 2) * δ := by
      rw [hD1, norm_smul, Real.norm_eq_abs, abs_mul, abs_of_pos (by positivity : (0 : ℝ) < Real.pi / 2),
        ← dist_eq_norm, dist_comm]
      calc Real.pi / 2 * |Real.cos (Real.pi / 2 * s)| * dist (e₀ t) (e₁ t)
          ≤ Real.pi / 2 * 1 * δ := by gcongr; exact Real.abs_cos_le_one _; exact hd t
        _ = Real.pi / 2 * δ := by ring
    have hnI : ‖fderiv ℝ G z Complex.I‖ ≤ 2 * (‖deriv e₀ t‖ + ‖deriv e₁ t‖) := by
      rw [hDI]
      have h1 : |1 - Real.sin (Real.pi / 2 * s)| ≤ 2 := by
        have := Real.abs_sin_le_one (Real.pi / 2 * s)
        rw [abs_le] at this ⊢; constructor <;> linarith
      have h2 : |Real.sin (Real.pi / 2 * s)| ≤ 2 := le_trans (Real.abs_sin_le_one _) (by norm_num)
      calc ‖(1 - Real.sin (Real.pi / 2 * s)) • deriv e₀ t + Real.sin (Real.pi / 2 * s) • deriv e₁ t‖
          ≤ ‖(1 - Real.sin (Real.pi / 2 * s)) • deriv e₀ t‖ + ‖Real.sin (Real.pi / 2 * s) • deriv e₁ t‖ :=
            norm_add_le _ _
        _ = |1 - Real.sin (Real.pi / 2 * s)| * ‖deriv e₀ t‖ + |Real.sin (Real.pi / 2 * s)| * ‖deriv e₁ t‖ := by
            rw [norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs]
        _ ≤ 2 * ‖deriv e₀ t‖ + 2 * ‖deriv e₁ t‖ := by gcongr
        _ = 2 * (‖deriv e₀ t‖ + ‖deriv e₁ t‖) := by ring
    change |M.symp.omega (R.proj (G z))
      (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, E) (fun w : ℂ => collarMap R g₀ g₁ (w.im, w.re)) z (1 : ℂ))
      (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, E) (fun w : ℂ => collarMap R g₀ g₁ (w.im, w.re)) z Complex.I)| ≤ _
    rw [hcomp]
    calc |M.symp.omega (R.proj (G z)) _ _|
        ≤ C₀ * ‖fderiv ℝ G z 1‖ * ‖fderiv ℝ G z Complex.I‖ := hbd (G z) hGmem _ _
      _ ≤ C₀ * (Real.pi / 2 * δ) * (2 * (‖deriv e₀ t‖ + ‖deriv e₁ t‖)) := by gcongr
      _ = C₀ * Real.pi * δ * (‖deriv e₀ t‖ + ‖deriv e₁ t‖) := by ring
  have hcont_t : Continuous (fun t => ‖deriv e₀ t‖ + ‖deriv e₁ t‖) :=
    ((he₀.continuous_deriv (by simp)).norm).add ((he₁.continuous_deriv (by simp)).norm)
  have hcont_dens : Continuous (fun p : ℝ × ℝ =>
      diskDensity M (fun z : ℂ => collarMap R g₀ g₁ (z.im, z.re)) ⟨p.1, p.2⟩) := by
    let F : ℂ → X := fun z => collarMap R g₀ g₁ (z.im, z.re)
    have hF : ContMDiff 𝓘(ℝ, ℂ) 𝓘(ℝ, E) ∞ F :=
      (collarMap_smooth R hg₀ hg₁ hde).comp
        ((Complex.imCLM.contDiff.prod Complex.reCLM.contDiff).contMDiff)
    have hF_dens : Continuous (diskDensity M F) :=
      continuous_iff_continuousAt.mpr fun w =>
        (diskDensity_contDiffAt M
          (hF.contMDiffAt.of_le (WithTop.coe_le_coe.2 (le_top : (2 : ℕ∞) ≤ ⊤)))).continuousAt
    exact hF_dens.comp
      ((Complex.continuous_ofReal.comp continuous_fst |>.add
        ((Complex.continuous_ofReal.comp continuous_snd).mul
          (continuous_const : Continuous (fun _ : ℝ × ℝ => Complex.I)))).congr fun p => by
          apply Complex.ext <;> simp)
  have hinner : ∀ s : ℝ, |∫ t in (0 : ℝ)..(2 * Real.pi),
      diskDensity M (fun z : ℂ => collarMap R g₀ g₁ (z.im, z.re)) ⟨s, t⟩| ≤
      C₀ * Real.pi * δ * ∫ t in (0 : ℝ)..(2 * Real.pi), (‖deriv e₀ t‖ + ‖deriv e₁ t‖) := fun s => by
    rw [← intervalIntegral.integral_const_mul]
    calc |∫ t in (0 : ℝ)..(2 * Real.pi),
            diskDensity M (fun z : ℂ => collarMap R g₀ g₁ (z.im, z.re)) ⟨s, t⟩|
        ≤ ∫ t in (0 : ℝ)..(2 * Real.pi),
            |diskDensity M (fun z : ℂ => collarMap R g₀ g₁ (z.im, z.re)) ⟨s, t⟩| :=
          intervalIntegral.abs_integral_le_integral_abs (by positivity)
      _ ≤ ∫ t in (0 : ℝ)..(2 * Real.pi),
            C₀ * Real.pi * δ * (‖deriv e₀ t‖ + ‖deriv e₁ t‖) :=
          intervalIntegral.integral_mono_on (by positivity)
            ((hcont_dens.comp (continuous_const.prod_mk continuous_id)).abs.intervalIntegrable _ _)
            ((continuous_const.mul hcont_t).intervalIntegrable _ _)
            (fun t _ => hpt s t)
  calc |∫ s in (0 : ℝ)..1, ∫ t in (0 : ℝ)..(2 * Real.pi),
          diskDensity M (fun z : ℂ => collarMap R g₀ g₁ (z.im, z.re)) ⟨s, t⟩|
      ≤ ∫ s in (0 : ℝ)..1, |∫ t in (0 : ℝ)..(2 * Real.pi),
          diskDensity M (fun z : ℂ => collarMap R g₀ g₁ (z.im, z.re)) ⟨s, t⟩| :=
        intervalIntegral.abs_integral_le_integral_abs zero_le_one
    _ ≤ ∫ _s in (0 : ℝ)..1, (C₀ * Real.pi * δ *
          ∫ t in (0 : ℝ)..(2 * Real.pi), (‖deriv e₀ t‖ + ‖deriv e₁ t‖)) := by
        refine intervalIntegral.integral_mono_on zero_le_one ?_ intervalIntegrable_const (fun s _ => hinner s)
        exact ((intervalIntegral.continuous_parametric_intervalIntegral_of_continuous'
          hcont_dens 0 (2 * Real.pi)).abs).intervalIntegrable _ _
    _ = C₀ * Real.pi * δ * ∫ t in (0 : ℝ)..(2 * Real.pi), (‖deriv e₀ t‖ + ‖deriv e₁ t‖) := by
        simp [intervalIntegral.integral_const]

end ImplicitAtlas.Impl.Full.XP.Completion.HamiltonianFloer.TrajCompactEnergyBound.CollarArea
end
