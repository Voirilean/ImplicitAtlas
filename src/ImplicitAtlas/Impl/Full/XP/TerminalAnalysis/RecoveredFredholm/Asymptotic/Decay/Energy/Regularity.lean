import ImplicitAtlas.Specs.Full.EL.AsymptoticAnalysis
import ImplicitAtlas.Impl.Full.XP.TerminalAnalysis.RecoveredFredholm.Asymptotic.Angular.Basic
noncomputable section
open MeasureTheory Filter Set ImplicitAtlas.Full.AN ImplicitAtlas.Full.EL
open scoped Topology ContDiff Manifold RealInnerProductSpace
namespace ImplicitAtlas.Impl.Full.XP.TerminalAnalysis.RecoveredFredholm.Asymptotic.Decay

private theorem orbitMeasure_univ : orbitMeasure univ = 1 := by
  simp [orbitMeasure, Measure.restrict_apply, Real.volume_Ioc]

private theorem orbit_integrable {f : ℝ → ℝ} (hc : Continuous f) :
    Integrable f orbitMeasure :=
  (Angular.memL2_of_continuous hc).integrable one_le_two

private theorem orbit_ae_period : ∀ᵐ t ∂orbitMeasure, t ∈ Icc (0 : ℝ) 1 := by
  filter_upwards [ae_restrict_mem (μ := volume) (s := Ioc (0 : ℝ) 1) measurableSet_Ioc]
    with t ht using Ioc_subset_Icc_self ht

private theorem orbit_joint_slice {S : Set ℝ} {F : ℝ → ℝ → ℝ}
    (hF : ContinuousOn (fun p : ℝ × ℝ => F p.1 p.2) (S ×ˢ univ)) {s : ℝ} (hs : s ∈ S) :
    Continuous (F s) := by
  have hc : ContinuousOn (F s) univ :=
    hF.comp (continuous_const.prod_mk continuous_id).continuousOn
      (fun t _ => ⟨hs, mem_univ t⟩)
  exact continuous_iff_continuousAt.mpr fun t => hc.continuousAt (by simp)

private theorem orbit_joint_bound {S : Set ℝ} {F : ℝ → ℝ → ℝ}
    (hS : IsOpen S) (hF : ContinuousOn (fun p : ℝ × ℝ => F p.1 p.2) (S ×ˢ univ))
    {s : ℝ} (hs : s ∈ S) :
    ∃ δ : ℝ, 0 < δ ∧ Metric.ball s δ ⊆ S ∧
      ∃ C : ℝ, ∀ y ∈ Metric.ball s δ, ∀ t ∈ Icc (0 : ℝ) 1, ‖F y t‖ ≤ C := by
  obtain ⟨d, hd, hball⟩ := Metric.isOpen_iff.mp hS s hs
  have hsub : Metric.closedBall s (d / 2) ⊆ S := by
    intro y hy
    apply hball
    rw [Metric.mem_ball]
    have h := Metric.mem_closedBall.mp hy
    linarith
  have hK : IsCompact (Metric.closedBall s (d/2) ×ˢ Icc (0 : ℝ) 1) :=
    (isCompact_closedBall s (d/2)).prod isCompact_Icc
  obtain ⟨C, hC⟩ := hK.exists_bound_of_continuousOn
    (hF.mono fun p hp => ⟨hsub hp.1, mem_univ _⟩)
  refine ⟨d/2, by linarith, Metric.ball_subset_closedBall.trans hsub, C, ?_⟩
  intro y hy t ht
  exact hC (y,t) ⟨Metric.ball_subset_closedBall hy, ht⟩

private theorem orbit_integral_continuousOn_of_bound {S : Set ℝ} {F : ℝ → ℝ → ℝ}
    (hF : ContinuousOn (fun p : ℝ × ℝ => F p.1 p.2) (S ×ˢ univ))
    (C : ℝ) (hC : ∀ y ∈ S, ∀ t ∈ Icc (0 : ℝ) 1, ‖F y t‖ ≤ C) :
    ContinuousOn (fun s => ∫ t, F s t ∂orbitMeasure) S := by
  intro s hs
  apply tendsto_integral_filter_of_dominated_convergence (fun _ => C)
  · filter_upwards [self_mem_nhdsWithin] with y hy
    exact (orbit_integrable (orbit_joint_slice hF hy)).aestronglyMeasurable
  · filter_upwards [self_mem_nhdsWithin] with y hy
    filter_upwards [orbit_ae_period] with t ht
    exact hC y hy t ht
  · exact integrable_const C
  · apply Eventually.of_forall
    intro t
    have hc : ContinuousOn (fun y : ℝ => F y t) S :=
      hF.comp (continuous_id.prod_mk continuous_const).continuousOn
        (fun y hy => ⟨hy, mem_univ t⟩)
    exact hc s hs

private theorem orbit_integral_continuousOn_open {S : Set ℝ} {F : ℝ → ℝ → ℝ}
    (hS : IsOpen S) (hF : ContinuousOn (fun p : ℝ × ℝ => F p.1 p.2) (S ×ˢ univ)) :
    ContinuousOn (fun s => ∫ t, F s t ∂orbitMeasure) S := by
  intro s hs
  obtain ⟨d, hd, hsub, C, hC⟩ := orbit_joint_bound hS hF hs
  have hc := orbit_integral_continuousOn_of_bound
    (hF.mono (fun p hp => ⟨hsub hp.1, hp.2⟩)) C hC
  have hb : Metric.ball s d ∈ 𝓝 s := Metric.ball_mem_nhds s hd
  exact (hc.continuousAt hb).continuousWithinAt

private theorem orbit_integral_hasDerivAt {S : Set ℝ} {F F' : ℝ → ℝ → ℝ}
    (hS : IsOpen S)
    (hF : ContinuousOn (fun p : ℝ × ℝ => F p.1 p.2) (S ×ˢ univ))
    (hF' : ContinuousOn (fun p : ℝ × ℝ => F' p.1 p.2) (S ×ˢ univ))
    (hdiff : ∀ s ∈ S, ∀ t, HasDerivAt (fun y => F y t) (F' s t) s)
    {s : ℝ} (hs : s ∈ S) :
    HasDerivAt (fun s => ∫ t, F s t ∂orbitMeasure) (∫ t, F' s t ∂orbitMeasure) s := by
  obtain ⟨d, hd, hsub, C, hC⟩ := orbit_joint_bound hS hF' hs
  refine (hasDerivAt_integral_of_dominated_loc_of_deriv_le (μ := orbitMeasure)
    (F := F) (F' := F') (ε := d) (bound := fun _ => C) hd ?_
    (orbit_integrable (orbit_joint_slice hF hs))
    (orbit_integrable (orbit_joint_slice hF' hs)).aestronglyMeasurable ?_
    (integrable_const C) ?_).2
  · filter_upwards [hS.mem_nhds hs] with y hy
    exact (orbit_integrable (orbit_joint_slice hF hy)).aestronglyMeasurable
  · filter_upwards [orbit_ae_period] with t ht
    exact fun y hy => hC y hy t ht
  · exact Eventually.of_forall fun t y hy => hdiff y (hsub hy) t

private def longSet (r : CylinderRegion) : Set ℝ := {s | !₂[0,s] ∈ cylinderDomain r}
private def circleSlice (p : ℝ × ℝ) : PlaneCoord := !₂[p.2,p.1]

private theorem circleSlice_continuous : Continuous circleSlice := by
  apply continuous_pi
  intro i
  fin_cases i
  · exact continuous_snd
  · exact continuous_fst

private theorem slice_mem (r : CylinderRegion) (s t : ℝ) :
    !₂[t,s] ∈ cylinderDomain r ↔ s ∈ longSet r := by
  cases r <;> rfl

private theorem slice_interior (r : CylinderRegion) (s t : ℝ) (hs : s ∈ interior (longSet r)) :
    !₂[t,s] ∈ interior (cylinderDomain r) := by
  have h : (fun x : PlaneCoord => x 1) ⁻¹' interior (longSet r) ⊆ cylinderDomain r := by
    intro x hx
    have hmem : x 1 ∈ longSet r := interior_subset hx
    cases r <;> exact hmem
  apply interior_maximal h (isOpen_interior.preimage (continuous_apply 1))
  exact hs

private theorem slice_hasDerivAt (t s : ℝ) :
    HasDerivAt (fun y : ℝ => (!₂[t,y] : PlaneCoord)) (planeDir 1) s := by
  apply hasDerivAt_pi.mpr
  intro i
  fin_cases i
  · simpa [planeDir] using hasDerivAt_const s t
  · simpa [planeDir] using hasDerivAt_id s

theorem cylinderEnergyRegularity {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    [FiniteDimensional ℝ V]
    (r : CylinderRegion) (hr : ∀ a b, r = .finite a b → a < b) (ε : ℝ) (hε : 0 < ε)
    (ξ : PlaneCoord → V) (hξ : ContinuousOn ξ (cylinderDomain r) ∧
      ContDiffOn ℝ ∞ ξ (interior (cylinderDomain r)) ∧
      (∀ x ∈ cylinderDomain r, ξ (x + planeDir 0) = ξ x ∧ ‖ξ x‖ < ε)) :
    ContinuousOn (fun s : ℝ => (circleNorm ξ s)^2) ({s : ℝ | !₂[0,s] ∈ cylinderDomain r}) ∧
        ContDiffOn ℝ 2 (fun s : ℝ => (circleNorm ξ s)^2) (interior ({s : ℝ | !₂[0,s] ∈ cylinderDomain r})) ∧
        (∃ B : ℝ, ∀ s ∈ ({s : ℝ | !₂[0,s] ∈ cylinderDomain r}), circleNorm ξ s ≤ B) ∧
      (∀ s ∈ interior ({s : ℝ | !₂[0,s] ∈ cylinderDomain r}), deriv (deriv (fun s : ℝ => (circleNorm ξ s)^2)) s = (2 * (∫ t : ℝ, ‖fderiv ℝ ξ !₂[t,s] (planeDir 1)‖^2 ∂orbitMeasure) +
        2 * (∫ t : ℝ, ⟪ξ !₂[t,s], fderiv ℝ (fun x : PlaneCoord =>
          fderiv ℝ ξ x (planeDir 1)) !₂[t,s] (planeDir 1)⟫ ∂orbitMeasure))) := by
  let S := longSet r
  let T := interior S
  let D₁ : PlaneCoord → V := fun x => fderiv ℝ ξ x (planeDir 1)
  let D₂ : PlaneCoord → V := fun x => fderiv ℝ D₁ x (planeDir 1)
  let F₀ : ℝ → ℝ → ℝ := fun s t => ‖ξ !₂[t,s]‖^2
  let F₁ : ℝ → ℝ → ℝ := fun s t => 2 * ⟪ξ !₂[t,s], D₁ !₂[t,s]⟫
  let F₂ : ℝ → ℝ → ℝ := fun s t => 2 * ‖D₁ !₂[t,s]‖^2 + 2 * ⟪ξ !₂[t,s], D₂ !₂[t,s]⟫
  let E : ℝ → ℝ := fun s => (circleNorm ξ s)^2
  have heq : E = fun s => ∫ t, F₀ s t ∂orbitMeasure := by
    funext s
    exact Real.sq_sqrt (integral_nonneg fun t => sq_nonneg _)
  have hslice : MapsTo circleSlice (S ×ˢ (univ : Set ℝ)) (cylinderDomain r) :=
    fun p hp => (slice_mem r p.1 p.2).mpr hp.1
  have hsliceT : MapsTo circleSlice (T ×ˢ (univ : Set ℝ)) (interior (cylinderDomain r)) :=
    fun p hp => slice_interior r p.1 p.2 hp.1
  have hF₀ : ContinuousOn (fun p : ℝ × ℝ => F₀ p.1 p.2) (S ×ˢ univ) :=
    ((hξ.1.comp circleSlice_continuous.continuousOn hslice).norm.pow 2)
  have hbound : ∀ s ∈ S, ∀ t ∈ Icc (0 : ℝ) 1, ‖F₀ s t‖ ≤ ε^2 := by
    intro s hs t ht
    change ‖‖ξ !₂[t,s]‖^2‖ ≤ ε^2
    rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
    have h := (hξ.2.2 _ ((slice_mem r s t).mpr hs)).2
    nlinarith [norm_nonneg (ξ !₂[t,s])]
  have hcont : ContinuousOn E S := by
    rw [heq]
    exact orbit_integral_continuousOn_of_bound hF₀ (ε^2) hbound
  have hD₁ : ContDiffOn ℝ ∞ D₁ (interior (cylinderDomain r)) :=
    (hξ.2.1.fderiv_of_isOpen isOpen_interior (by simp)).clm_apply contDiffOn_const
  have hD₂ : ContDiffOn ℝ ∞ D₂ (interior (cylinderDomain r)) :=
    (hD₁.fderiv_of_isOpen isOpen_interior (by simp)).clm_apply contDiffOn_const
  have hξT : ContinuousOn (fun p : ℝ × ℝ => ξ (circleSlice p)) (T ×ˢ univ) :=
    hξ.2.1.continuousOn.comp circleSlice_continuous.continuousOn hsliceT
  have hD₁T : ContinuousOn (fun p : ℝ × ℝ => D₁ (circleSlice p)) (T ×ˢ univ) :=
    hD₁.continuousOn.comp circleSlice_continuous.continuousOn hsliceT
  have hD₂T : ContinuousOn (fun p : ℝ × ℝ => D₂ (circleSlice p)) (T ×ˢ univ) :=
    hD₂.continuousOn.comp circleSlice_continuous.continuousOn hsliceT
  have hF₁ : ContinuousOn (fun p : ℝ × ℝ => F₁ p.1 p.2) (T ×ˢ univ) :=
    continuousOn_const.mul (hξT.inner hD₁T)
  have hF₂ : ContinuousOn (fun p : ℝ × ℝ => F₂ p.1 p.2) (T ×ˢ univ) :=
    (continuousOn_const.mul (hD₁T.norm.pow 2)).add
      (continuousOn_const.mul (hξT.inner hD₂T))
  have hd₀ : ∀ s ∈ T, ∀ t, HasDerivAt (fun y => ξ !₂[t,y]) (D₁ !₂[t,s]) s := by
    intro s hs t
    have h := (hξ.2.1.contDiffAt (isOpen_interior.mem_nhds
      (slice_interior r s t hs))).differentiableAt (by simp)
    exact h.hasFDerivAt.comp_hasDerivAt s (slice_hasDerivAt t s)
  have hd₁ : ∀ s ∈ T, ∀ t, HasDerivAt (fun y => D₁ !₂[t,y]) (D₂ !₂[t,s]) s := by
    intro s hs t
    have h := (hD₁.contDiffAt (isOpen_interior.mem_nhds
      (slice_interior r s t hs))).differentiableAt (by simp)
    exact h.hasFDerivAt.comp_hasDerivAt s (slice_hasDerivAt t s)
  have hf₀d : ∀ s ∈ T, ∀ t, HasDerivAt (fun y => F₀ y t) (F₁ s t) s :=
    fun s hs t => (hd₀ s hs t).norm_sq
  have hf₁d : ∀ s ∈ T, ∀ t, HasDerivAt (fun y => F₁ y t) (F₂ s t) s := by
    intro s hs t
    have h := ((hd₀ s hs t).inner ℝ (hd₁ s hs t)).const_mul 2
    convert h using 1
    simp only [F₂, real_inner_self_eq_norm_sq]
    ring
  have hsub : T ×ˢ (univ : Set ℝ) ⊆ S ×ˢ univ :=
    fun p hp => ⟨interior_subset hp.1, hp.2⟩
  have hF₀T := hF₀.mono hsub
  have hdE : ∀ s ∈ T, HasDerivAt E (∫ t, F₁ s t ∂orbitMeasure) s := by
    intro s hs
    rw [heq]
    exact orbit_integral_hasDerivAt isOpen_interior hF₀T hF₁ hf₀d hs
  have hde : ∀ s ∈ T, HasDerivAt (deriv E) (∫ t, F₂ s t ∂orbitMeasure) s := by
    intro s hs
    apply (orbit_integral_hasDerivAt isOpen_interior hF₁ hF₂ hf₁d hs).congr_of_eventuallyEq
    filter_upwards [isOpen_interior.mem_nhds hs] with y hy
    exact (hdE y hy).deriv
  have hc₂ : ContinuousOn (fun s => ∫ t, F₂ s t ∂orbitMeasure) T :=
    orbit_integral_continuousOn_open isOpen_interior hF₂
  have hc₁ : ContDiffOn ℝ 1 (deriv E) T := by
    rw [show (1 : WithTop ℕ∞) = 0 + 1 by norm_num,
      contDiffOn_succ_iff_derivWithin isOpen_interior.uniqueDiffOn]
    refine ⟨fun s hs => (hde s hs).differentiableAt.differentiableWithinAt, by simp, ?_⟩
    apply (contDiffOn_zero.mpr hc₂).congr
    intro s hs
    rw [derivWithin_of_isOpen isOpen_interior hs, (hde s hs).deriv]
  have hcE : ContDiffOn ℝ 2 E T := by
    rw [show (2 : WithTop ℕ∞) = 1 + 1 by norm_num,
      contDiffOn_succ_iff_derivWithin isOpen_interior.uniqueDiffOn]
    refine ⟨fun s hs => (hdE s hs).differentiableAt.differentiableWithinAt, by simp, ?_⟩
    exact hc₁.congr (fun s hs => derivWithin_of_isOpen isOpen_interior hs)
  refine ⟨hcont, hcE, ⟨ε, ?_⟩, ?_⟩
  · intro s hs
    have hh : (∫ t, F₀ s t ∂orbitMeasure) ≤ ∫ _ : ℝ, ε^2 ∂orbitMeasure := by
      apply integral_mono_ae (orbit_integrable (orbit_joint_slice hF₀ hs)) (integrable_const _)
      filter_upwards [orbit_ae_period] with t ht
      exact le_trans (le_abs_self _) (hbound s hs t ht)
    rw [integral_const, orbitMeasure_univ] at hh
    have hsq : (circleNorm ξ s)^2 ≤ ε^2 := by
      change E s ≤ ε^2
      rw [heq]
      simpa using hh
    have hnn : 0 ≤ circleNorm ξ s := Real.sqrt_nonneg _
    nlinarith
  · intro s hs
    change deriv (deriv E) s = _
    rw [(hde s hs).deriv]
    have h1 : Integrable (fun t : ℝ => ‖D₁ !₂[t,s]‖^2) orbitMeasure :=
      orbit_integrable (orbit_joint_slice (F := fun s t => ‖D₁ !₂[t,s]‖^2) (hD₁T.norm.pow 2) hs)
    have h2 : Integrable (fun t : ℝ => ⟪ξ !₂[t,s], D₂ !₂[t,s]⟫) orbitMeasure :=
      orbit_integrable (orbit_joint_slice (F := fun s t => ⟪ξ !₂[t,s], D₂ !₂[t,s]⟫) (hξT.inner hD₂T) hs)
    dsimp [F₂]
    rw [integral_add (h1.const_mul 2) (h2.const_mul 2)]
    change (∫ t : ℝ, (2 : ℝ) • ‖D₁ !₂[t,s]‖^2 ∂orbitMeasure) +
      (∫ t : ℝ, (2 : ℝ) • ⟪ξ !₂[t,s], D₂ !₂[t,s]⟫ ∂orbitMeasure) = _
    rw [integral_smul, integral_smul]
    rfl
end ImplicitAtlas.Impl.Full.XP.TerminalAnalysis.RecoveredFredholm.Asymptotic.Decay
