import ImplicitAtlas.Specs.Full.HF.MorseFixedBranch

/-!
# Positive scaling of autonomous Morse functions and gradient flows

For `ε > 0` and a smooth Morse–Smale pair `(J, H₀)` with gradient flow `F`, the scaled function
`smallMorse H₀ ε = ε • H₀` has the exact same critical locus and Morse indices as `H₀`, and the
time-rescaled flow `(t, p) ↦ F.act (ε * t) p` is a Morse–Smale gradient flow for `smallMorse H₀ ε`.
-/

noncomputable section
open scoped Classical Manifold Topology ContDiff
open Filter

namespace ImplicitAtlas.Impl.Full.XP.Completion.HamiltonianFloer.ConnectedCalculation

open ImplicitAtlas.Full ImplicitAtlas.Full.MC ImplicitAtlas.Full.HF

section Scaling

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {X : Type} [TopologicalSpace X] [ChartedSpace E X] {M : GW.ClosedSymplectic E X}

private lemma contDiffAt_chart_comp {f : X → ℝ} (hf : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, ℝ) ∞ f) (p : X) :
    ContDiffAt ℝ ∞ (fun v : E => f ((chartAt E p).symm v)) (chartAt E p p) := by
  have h1 : ContMDiffAt 𝓘(ℝ, E) 𝓘(ℝ, ℝ) ∞ f p := hf p
  rw [contMDiffAt_iff] at h1
  have hcd := h1.2.contDiffAt (by
    change Set.range (id : E → E) ∈ 𝓝 (chartAt E p p)
    simp only [Set.range_id, Filter.univ_mem])
  exact hcd

private lemma fderiv_smallMorse_chart {f : X → ℝ} (hf : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, ℝ) ∞ f)
    {ε : ℝ} (p : X) :
    ∀ᶠ y in 𝓝 (chartAt E p p),
      fderiv ℝ (fun v : E => smallMorse f ε ((chartAt E p).symm v)) y =
        ε • fderiv ℝ (fun v : E => f ((chartAt E p).symm v)) y := by
  have hcd : ContDiffAt ℝ 1 (fun v : E => f ((chartAt E p).symm v)) (chartAt E p p) :=
    (contDiffAt_chart_comp hf p).of_le (by simp)
  have hdiff : ∀ᶠ y in 𝓝 (chartAt E p p),
      DifferentiableAt ℝ (fun v : E => f ((chartAt E p).symm v)) y :=
    (hcd.eventually (by simp)).mono fun y hy => hy.differentiableAt le_rfl
  refine hdiff.mono fun y hy => ?_
  change fderiv ℝ (fun v : E => ε * f ((chartAt E p).symm v)) y = _
  exact fderiv_const_mul hy ε

theorem criticalLocus_smallMorse {f : X → ℝ} (hf : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, ℝ) ∞ f)
    {ε : ℝ} (hε : 0 < ε) :
    MC.criticalLocus E (smallMorse f ε) = MC.criticalLocus E f := by
  ext p
  simp only [MC.criticalLocus, Set.mem_setOf_eq]
  rw [(fderiv_smallMorse_chart hf p).self_of_nhds]
  constructor
  · intro h
    ext v
    have hv := congrArg (fun L : E →L[ℝ] ℝ => L v) h
    simp only [ContinuousLinearMap.smul_apply, ContinuousLinearMap.zero_apply, smul_eq_mul,
      mul_eq_zero, ne_of_gt hε, false_or] at hv
    exact hv
  · intro h
    rw [h, smul_zero]

theorem hessian_smallMorse {f : X → ℝ} (hf : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, ℝ) ∞ f)
    {ε : ℝ} (p : X) :
    MC.hessian E (smallMorse f ε) p = ε • MC.hessian E f p := by
  unfold MC.hessian
  rw [Filter.EventuallyEq.fderiv_eq (fderiv_smallMorse_chart hf p)]
  have h2 : ContDiffAt ℝ 2 (fun v : E => f ((chartAt E p).symm v)) (chartAt E p p) :=
    (contDiffAt_chart_comp hf p).of_le (WithTop.coe_le_coe.mpr le_top)
  have hd2 : DifferentiableAt ℝ (fderiv ℝ (fun v : E => f ((chartAt E p).symm v)))
      (chartAt E p p) :=
    (h2.fderiv_right (m := 1) (by norm_num)).differentiableAt le_rfl
  exact fderiv_const_smul hd2 ε

theorem morseIndex_smallMorse {f : X → ℝ} (hf : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, ℝ) ∞ f)
    {ε : ℝ} (hε : 0 < ε) (p : X) :
    MC.morseIndex E (smallMorse f ε) p = MC.morseIndex E f p := by
  unfold MC.morseIndex MC.negativeDimensions
  congr 1
  ext k
  simp only [Set.mem_setOf_eq, hessian_smallMorse hf p, ContinuousLinearMap.smul_apply,
    smul_eq_mul, mul_neg_iff, hε, not_lt_of_gt hε, true_and, false_and, or_false]

theorem isMorse_smallMorse {f : X → ℝ} (hm : MC.IsMorse E f) {ε : ℝ} (hε : 0 < ε) :
    MC.IsMorse E (smallMorse f ε) := by
  refine ⟨contMDiff_const.mul hm.1, ?_⟩
  intro p hp
  rw [criticalLocus_smallMorse hm.1 hε] at hp
  intro v w hvw
  rw [hessian_smallMorse hm.1 p, ContinuousLinearMap.smul_apply,
    ContinuousLinearMap.smul_apply] at hvw
  apply hm.2 p hp
  ext u
  have hu := congrArg (fun L : E →L[ℝ] ℝ => L u) hvw
  simp only [ContinuousLinearMap.smul_apply, smul_eq_mul] at hu
  exact mul_left_cancel₀ (ne_of_gt hε) hu

theorem mfderiv_smallMorse {f : X → ℝ} (hf : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, ℝ) ∞ f)
    (ε : ℝ) (x : X) :
    mfderiv 𝓘(ℝ, E) 𝓘(ℝ, ℝ) (smallMorse f ε) x =
      ε • mfderiv 𝓘(ℝ, E) 𝓘(ℝ, ℝ) f x := by
  have hd : MDifferentiableAt 𝓘(ℝ, E) 𝓘(ℝ, ℝ) f x := hf.mdifferentiable (by simp) x
  have hmul_d : MDifferentiableAt 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) (fun r : ℝ => ε * r) (f x) :=
    ((differentiableAt_const ε).mul differentiableAt_id).mdifferentiableAt
  ext v
  change mfderiv 𝓘(ℝ, E) 𝓘(ℝ, ℝ) ((fun r : ℝ => ε * r) ∘ f) x v =
    ε • mfderiv 𝓘(ℝ, E) 𝓘(ℝ, ℝ) f x v
  rw [mfderiv_comp x hmul_d hd]
  simp only [ContinuousLinearMap.comp_apply, mfderiv_eq_fderiv]
  have hfd : HasFDerivAt (fun r : ℝ => ε * r) (ε • ContinuousLinearMap.id ℝ ℝ) (f x) :=
    (hasFDerivAt_id (f x)).const_mul ε
  rw [hfd.fderiv]
  change (ε • ContinuousLinearMap.id ℝ ℝ) (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, ℝ) f x v) = _
  rfl

theorem gradient_smallMorse (J : MC.CompatibleJ M) {f : X → ℝ}
    (hf : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, ℝ) ∞ f) (ε : ℝ) (x : X) :
    MC.gradient J (smallMorse f ε) x = ε • MC.gradient J f x := by
  have hham : AN.hamiltonianField M.symp (smallMorse f ε) x =
      ε • AN.hamiltonianField M.symp f x := by
    unfold AN.hamiltonianField
    rw [mfderiv_smallMorse hf ε x]
    change (M.symp.flat x).symm (ε • (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, ℝ) f x).toLinearMap) = _
    rw [map_smul]
  unfold MC.gradient
  rw [hham, map_smul]

/-- Time-rescaled gradient flow `(t, p) ↦ F.act (ε * t) p` for `smallMorse H₀ ε`. -/
def scaledGradientFlow {J : MC.CompatibleJ M} {H₀ : X → ℝ}
    (hH₀ : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, ℝ) ∞ H₀) (F : MC.GradientFlow J H₀) (ε : ℝ) :
    MC.GradientFlow J (smallMorse H₀ ε) where
  act t p := F.act (ε * t) p
  initial p := by simp only [mul_zero, F.initial]
  compose s t p := by
    change F.act (ε * (s + t)) p = F.act (ε * s) (F.act (ε * t) p)
    rw [mul_add, F.compose]
  smooth :=
    letI := M.symp.manifold
    F.smooth.comp ((contMDiff_const.mul contMDiff_fst).prod_mk contMDiff_snd)
  solves x s := by
    have hmul : MDifferentiableAt 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) (fun t : ℝ => ε * t) s :=
      ((differentiableAt_const ε).mul differentiableAt_id).mdifferentiableAt
    have hF := (F.solves x (ε * s)).1
    have hcomp : (fun t : ℝ => F.act (ε * t) x) = (fun u : ℝ => F.act u x) ∘ (fun t : ℝ => ε * t) := rfl
    refine ⟨hcomp ▸ hF.comp s hmul, ?_⟩
    rw [hcomp, mfderiv_comp s hF hmul]
    simp only [ContinuousLinearMap.comp_apply, mfderiv_eq_fderiv]
    have hfd : HasFDerivAt (fun t : ℝ => ε * t) (ε • ContinuousLinearMap.id ℝ ℝ) s :=
      (hasFDerivAt_id s).const_mul ε
    rw [hfd.fderiv]
    change mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, E) (fun u => F.act u x) (ε * s) (ε • (1 : ℝ)) = _
    rw [map_smul, (F.solves x (ε * s)).2, gradient_smallMorse J hH₀ ε]
    rfl

theorem isMorseSmale_scaledGradientFlow {J : MC.CompatibleJ M} {H₀ : X → ℝ}
    {F : MC.GradientFlow J H₀} (hF : MC.IsMorseSmale F) {ε : ℝ} (hε : 0 < ε) :
    MC.IsMorseSmale (scaledGradientFlow hF.1.1 F ε) := by
  have htop : Tendsto (fun t : ℝ => ε * t) atTop atTop :=
    Tendsto.const_mul_atTop hε tendsto_id
  have hbot : Tendsto (fun t : ℝ => ε * t) atBot atBot :=
    Tendsto.const_mul_atBot hε tendsto_id
  have htop_iff : ∀ {Y : Type} {l : Filter Y} (g : ℝ → Y),
      Tendsto (fun t => g (ε * t)) atTop l ↔ Tendsto g atTop l := by
    intro Y l g
    constructor
    · intro h
      have hinv : Tendsto (fun t : ℝ => ε⁻¹ * t) atTop atTop :=
        Tendsto.const_mul_atTop (inv_pos.mpr hε) tendsto_id
      have h' := h.comp hinv
      refine h'.congr fun t => ?_
      simp only [Function.comp_apply, ← mul_assoc, mul_inv_cancel₀ (ne_of_gt hε), one_mul]
    · intro h
      exact h.comp htop
  have hbot_iff : ∀ {Y : Type} {l : Filter Y} (g : ℝ → Y),
      Tendsto (fun t => g (ε * t)) atBot l ↔ Tendsto g atBot l := by
    intro Y l g
    constructor
    · intro h
      have hinv : Tendsto (fun t : ℝ => ε⁻¹ * t) atBot atBot :=
        Tendsto.const_mul_atBot (inv_pos.mpr hε) tendsto_id
      have h' := h.comp hinv
      refine h'.congr fun t => ?_
      simp only [Function.comp_apply, ← mul_assoc, mul_inv_cancel₀ (ne_of_gt hε), one_mul]
    · intro h
      exact h.comp hbot
  refine ⟨isMorse_smallMorse hF.1 hε, ?_⟩
  intro p hp q hq x hx
  rw [criticalLocus_smallMorse hF.1.1 hε] at hp hq
  have hx' : x ∈ MC.unstable F p ∩ MC.stable F q :=
    ⟨(hbot_iff (fun t => F.act t x)).mp hx.1, (htop_iff (fun t => F.act t x)).mp hx.2⟩
  have hdec_top : MC.decaying (scaledGradientFlow hF.1.1 F ε) atTop x = MC.decaying F atTop x := by
    ext v
    exact htop_iff (fun t =>
      let w := mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) (F.act t) x v
      MC.metric J (F.act t x) w w)
  have hdec_bot : MC.decaying (scaledGradientFlow hF.1.1 F ε) atBot x = MC.decaying F atBot x := by
    ext v
    exact hbot_iff (fun t =>
      let w := mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) (F.act t) x v
      MC.metric J (F.act t x) w w)
  change MC.transverseTangents
    (Submodule.span ℝ (MC.decaying (scaledGradientFlow hF.1.1 F ε) atBot x))
    (Submodule.span ℝ (MC.decaying (scaledGradientFlow hF.1.1 F ε) atTop x))
  rw [hdec_bot, hdec_top]
  exact hF.2 p hp q hq x hx'

end Scaling
end ImplicitAtlas.Impl.Full.XP.Completion.HamiltonianFloer.ConnectedCalculation
end
