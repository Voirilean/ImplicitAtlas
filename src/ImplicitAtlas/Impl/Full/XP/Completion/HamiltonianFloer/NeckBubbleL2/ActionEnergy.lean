import ImplicitAtlas.Impl.Full.XP.Completion.HamiltonianFloer.NeckBubbleL2.Euclidean

/-!
# Symplectic action, energy density, and Stokes' identity on finite bubble necks

For a map `u : ℝ × ℝ → NeckTarget n` satisfying `AN.HolomorphicOnBubbleNeck n J R u`
with `1 ≤ R`, we define the slice action
`bubbleAction n u s = (1 / 2) ∫_0^1 ⟨J_std (u (s, t)), u_t (s, t)⟩_E dt`
and the symplectic energy density
`bubbleEnergyDensity n u s = ∫_0^1 ⟨J_std (u_s (s, t)), u_t (s, t)⟩_E dt`.

We prove:
1. `bubbleAction n u`, `bubbleEnergyDensity n u`, and the full sup-norm energy slice
   `bubbleSupEnergyDensity n u` are continuous on `[-R, R]`.
2. For every interior slice `s₀ ∈ (-R, R)`,
   `HasDerivAt (bubbleAction n u) (bubbleEnergyDensity n u s₀) s₀`.
3. By the fundamental theorem of calculus, for every `0 ≤ r ≤ R`,
   `∫ s in [-r, r], bubbleEnergyDensity n u s = bubbleAction n u r - bubbleAction n u (-r)`.
-/

noncomputable section

namespace ImplicitAtlas.Impl.Full.XP.Completion.HamiltonianFloer.NeckBubbleL2

open MeasureTheory Filter Topology
open ImplicitAtlas.Full

/-- Symplectic action of the slice loop `t ↦ u (s, t)`:
`A(s) = (1 / 2) ∫_0^1 ⟨J_std (u (s, t)), u_t (s, t)⟩_E dt`. -/
def bubbleAction (n : ℕ) (u : ℝ × ℝ → AN.NeckTarget n) (s : ℝ) : ℝ :=
  (1 / 2 : ℝ) * ∫ t in Set.Icc (0 : ℝ) 1,
    eInner (AN.Jstd n (u (s, t))) (fderiv ℝ u (s, t) (0, 1))

/-- Symplectic energy density on the slice `{s} × [0, 1]`:
`D(s) = ∫_0^1 ⟨J_std (u_s (s, t)), u_t (s, t)⟩_E dt`. -/
def bubbleEnergyDensity (n : ℕ) (u : ℝ × ℝ → AN.NeckTarget n) (s : ℝ) : ℝ :=
  ∫ t in Set.Icc (0 : ℝ) 1,
    eInner (AN.Jstd n (fderiv ℝ u (s, t) (1, 0))) (fderiv ℝ u (s, t) (0, 1))

/-- Sup-norm Dirichlet energy density on the slice `{s} × [0, 1]`:
`∫_0^1 (‖u_s (s, t)‖² + ‖u_t (s, t)‖²) dt`. -/
def bubbleSupEnergyDensity (n : ℕ) (u : ℝ × ℝ → AN.NeckTarget n) (s : ℝ) : ℝ :=
  ∫ t in Set.Icc (0 : ℝ) 1,
    (‖fderiv ℝ u (s, t) (1, 0)‖ ^ 2 + ‖fderiv ℝ u (s, t) (0, 1)‖ ^ 2)

lemma continuousOn_eInner {n : ℕ} {α : Type*} [TopologicalSpace α] {s : Set α}
    {f g : α → AN.NeckTarget n} (hf : ContinuousOn f s) (hg : ContinuousOn g s) :
    ContinuousOn (fun x => eInner (f x) (g x)) s :=
  ((continuous_fst.comp_continuousOn hf).inner (continuous_fst.comp_continuousOn hg)).add
    ((continuous_snd.comp_continuousOn hf).inner (continuous_snd.comp_continuousOn hg))

/-! ### Local `C²` regularity along slices -/

private lemma exists_strip_contDiffAt_two {n : ℕ} {R : ℝ} {u : ℝ × ℝ → AN.NeckTarget n}
    (hu_cd : ∀ z ∈ AN.bubbleNeckDomain R, ContDiffAt ℝ ⊤ u z)
    {s₀ : ℝ} (hs₀ : |s₀| ≤ R) :
    ∃ δ : ℝ, 0 < δ ∧
      ∀ p ∈ Set.Icc (s₀ - δ) (s₀ + δ) ×ˢ Set.Icc (0 : ℝ) 1, ContDiffAt ℝ 2 u p := by
  let S : Set (ℝ × ℝ) := {p | ContDiffAt ℝ 2 u p}
  have hsub : ({s₀} : Set ℝ) ×ˢ Set.Icc (0 : ℝ) 1 ⊆ interior S := by
    intro p hp
    rcases hp with ⟨hps, _⟩
    have hps_eq : p.1 = s₀ := Set.mem_singleton_iff.mp hps
    have hp_dom : p ∈ AN.bubbleNeckDomain R := by
      show |p.1| ≤ R
      rw [hps_eq]
      exact hs₀
    have h2 : ContDiffAt ℝ 2 u p := (hu_cd p hp_dom).of_le le_top
    rw [mem_interior_iff_mem_nhds]
    exact h2.eventually (by simp)
  obtain ⟨U, V, hU, _hV, hsU, hIV, hUV⟩ :=
    generalized_tube_lemma isCompact_singleton isCompact_Icc isOpen_interior hsub
  have hs₀U : s₀ ∈ U := hsU (Set.mem_singleton s₀)
  obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.mp hU s₀ hs₀U
  refine ⟨r / 2, half_pos hr, fun p hp => ?_⟩
  have hpU : p.1 ∈ U := hball (by
    rw [Metric.mem_ball, Real.dist_eq, abs_lt]
    exact ⟨by linarith only [hp.1.1, hr], by linarith only [hp.1.2, hr]⟩)
  exact interior_subset (hUV ⟨hpU, hIV hp.2⟩)

private lemma continuousAt_integral_Icc_of_continuousOn {F : ℝ → ℝ → ℝ} {s₀ δ : ℝ} (hδ : 0 < δ)
    (hF : ContinuousOn (Function.uncurry F) (Set.Icc (s₀ - δ) (s₀ + δ) ×ˢ Set.Icc (0 : ℝ) 1)) :
    ContinuousAt (fun s => ∫ t in Set.Icc (0 : ℝ) 1, F s t) s₀ := by
  have hcomp : IsCompact (Set.Icc (s₀ - δ) (s₀ + δ) ×ˢ Set.Icc (0 : ℝ) 1) :=
    isCompact_Icc.prod isCompact_Icc
  obtain ⟨M, hM⟩ := hcomp.exists_bound_of_continuousOn hF
  have hmem_nhds : Set.Icc (s₀ - δ) (s₀ + δ) ∈ 𝓝 s₀ :=
    Icc_mem_nhds (by linarith only [hδ]) (by linarith only [hδ])
  refine MeasureTheory.continuousAt_of_dominated (bound := fun _ => M) ?_ ?_ ?_ ?_
  · refine Filter.Eventually.mono hmem_nhds fun s hs => ?_
    have hcont_t : ContinuousOn (F s) (Set.Icc (0 : ℝ) 1) := by
      have hmap : ContinuousOn (fun t : ℝ => (s, t)) (Set.Icc (0 : ℝ) 1) :=
        continuousOn_const.prod continuousOn_id
      exact hF.comp hmap fun t ht => ⟨hs, ht⟩
    exact hcont_t.aestronglyMeasurable measurableSet_Icc
  · refine Filter.Eventually.mono hmem_nhds fun s hs => ?_
    exact (ae_restrict_mem measurableSet_Icc).mono fun t ht => hM (s, t) ⟨hs, ht⟩
  · exact MeasureTheory.integrableOn_const.mpr (Or.inr measure_Icc_lt_top)
  · refine (ae_restrict_mem measurableSet_Icc).mono fun t ht => ?_
    have hcont_s : ContinuousOn (fun s => F s t) (Set.Icc (s₀ - δ) (s₀ + δ)) := by
      have hmap : ContinuousOn (fun s : ℝ => (s, t)) (Set.Icc (s₀ - δ) (s₀ + δ)) :=
        continuousOn_id.prod continuousOn_const
      exact hF.comp hmap fun s hs => ⟨hs, ht⟩
    exact hcont_s.continuousAt hmem_nhds

private lemma hasDerivAt_slice_s_of_contDiffAt {n : ℕ} {u : ℝ × ℝ → AN.NeckTarget n} {s t : ℝ}
    (hu : ContDiffAt ℝ 2 u (s, t)) :
    HasDerivAt (fun σ => u (σ, t)) (fderiv ℝ u (s, t) (1, 0)) s := by
  have h1 : HasFDerivAt u (fderiv ℝ u (s, t)) (s, t) :=
    (hu.differentiableAt (by norm_num)).hasFDerivAt
  have h2 : HasDerivAt (fun σ : ℝ => (σ, t)) (1, 0) s :=
    (hasDerivAt_id s).prod (hasDerivAt_const s t)
  exact h1.comp_hasDerivAt s h2

lemma hasDerivAt_slice_t_of_contDiffAt {n : ℕ} {u : ℝ × ℝ → AN.NeckTarget n} {s t : ℝ}
    (hu : ContDiffAt ℝ 2 u (s, t)) :
    HasDerivAt (fun τ => u (s, τ)) (fderiv ℝ u (s, t) (0, 1)) t := by
  have h1 : HasFDerivAt u (fderiv ℝ u (s, t)) (s, t) :=
    (hu.differentiableAt (by norm_num)).hasFDerivAt
  have h2 : HasDerivAt (fun τ : ℝ => (s, τ)) (0, 1) t :=
    (hasDerivAt_const t s).prod (hasDerivAt_id t)
  exact h1.comp_hasDerivAt t h2

private lemma hasDerivAt_fderiv_dir_s_of_contDiffAt {n : ℕ} {u : ℝ × ℝ → AN.NeckTarget n}
    {v : ℝ × ℝ} {s t : ℝ} (hu : ContDiffAt ℝ 2 u (s, t)) :
    HasDerivAt (fun σ => fderiv ℝ u (σ, t) v)
      (fderiv ℝ (fderiv ℝ u) (s, t) (1, 0) v) s := by
  have hfd : ContDiffAt ℝ 1 (fderiv ℝ u) (s, t) := hu.fderiv_right (m := 1) (by norm_num)
  have h1 : HasFDerivAt (fun p => fderiv ℝ u p v)
      ((ContinuousLinearMap.apply ℝ (AN.NeckTarget n) v).comp (fderiv ℝ (fderiv ℝ u) (s, t)))
      (s, t) :=
    ((ContinuousLinearMap.apply ℝ (AN.NeckTarget n) v).hasFDerivAt).comp (s, t)
      (hfd.differentiableAt (by norm_num)).hasFDerivAt
  have h2 : HasDerivAt (fun σ : ℝ => (σ, t)) (1, 0) s :=
    (hasDerivAt_id s).prod (hasDerivAt_const s t)
  exact h1.comp_hasDerivAt s h2

private lemma hasDerivAt_fderiv_dir_t_of_contDiffAt {n : ℕ} {u : ℝ × ℝ → AN.NeckTarget n}
    {v : ℝ × ℝ} {s t : ℝ} (hu : ContDiffAt ℝ 2 u (s, t)) :
    HasDerivAt (fun τ => fderiv ℝ u (s, τ) v)
      (fderiv ℝ (fderiv ℝ u) (s, t) (0, 1) v) t := by
  have hfd : ContDiffAt ℝ 1 (fderiv ℝ u) (s, t) := hu.fderiv_right (m := 1) (by norm_num)
  have h1 : HasFDerivAt (fun p => fderiv ℝ u p v)
      ((ContinuousLinearMap.apply ℝ (AN.NeckTarget n) v).comp (fderiv ℝ (fderiv ℝ u) (s, t)))
      (s, t) :=
    ((ContinuousLinearMap.apply ℝ (AN.NeckTarget n) v).hasFDerivAt).comp (s, t)
      (hfd.differentiableAt (by norm_num)).hasFDerivAt
  have h2 : HasDerivAt (fun τ : ℝ => (s, τ)) (0, 1) t :=
    (hasDerivAt_const t s).prod (hasDerivAt_id t)
  exact h1.comp_hasDerivAt t h2

private lemma fderiv_periodic_t_interior {n : ℕ} {R : ℝ} {u : ℝ × ℝ → AN.NeckTarget n}
    (hu_per : ∀ s t : ℝ, |s| ≤ R → u (s, t + 1) = u (s, t))
    {s : ℝ} (hs : |s| < R) (t : ℝ) :
    fderiv ℝ u (s, t + 1) = fderiv ℝ u (s, t) := by
  have hopen : IsOpen {p : ℝ × ℝ | |p.1| < R} :=
    isOpen_lt (continuous_abs.comp continuous_fst) continuous_const
  have hmem : (s, t) ∈ {p : ℝ × ℝ | |p.1| < R} := hs
  have hev : (fun p : ℝ × ℝ => u (p + (0, 1))) =ᶠ[𝓝 (s, t)] u := by
    refine Filter.Eventually.mono (hopen.mem_nhds hmem) fun p hp => ?_
    change u (p.1 + 0, p.2 + 1) = u (p.1, p.2)
    rw [add_zero]
    exact hu_per p.1 p.2 hp.le
  have h1 := hev.fderiv_eq (𝕜 := ℝ)
  rw [fderiv_comp_add_right (𝕜 := ℝ) (f := u) (0, 1) (x := (s, t))] at h1
  change fderiv ℝ u (s + 0, t + 1) = fderiv ℝ u (s, t) at h1
  rwa [add_zero] at h1

/-! ### Continuity of action and energy densities on `[-R, R]` -/

lemma continuousOn_bubbleAction {n : ℕ} {R : ℝ} {u : ℝ × ℝ → AN.NeckTarget n}
    (hu_cd : ∀ z ∈ AN.bubbleNeckDomain R, ContDiffAt ℝ ⊤ u z) :
    ContinuousOn (bubbleAction n u) (Set.Icc (-R) R) := by
  intro s₀ hs₀
  obtain ⟨δ, hδ, hstrip⟩ := exists_strip_contDiffAt_two hu_cd (abs_le.mpr hs₀)
  let rect := Set.Icc (s₀ - δ) (s₀ + δ) ×ˢ Set.Icc (0 : ℝ) 1
  have hu_c : ContinuousOn u rect := fun p hp => (hstrip p hp).continuousAt.continuousWithinAt
  have hfd_c : ContinuousOn (fderiv ℝ u) rect := fun p hp =>
    ((hstrip p hp).fderiv_right (m := 0) (by norm_num)).continuousAt.continuousWithinAt
  have hF_c : ContinuousOn
      (Function.uncurry fun s t => eInner (AN.Jstd n (u (s, t))) (fderiv ℝ u (s, t) (0, 1))) rect :=
    continuousOn_eInner ((AN.Jstd n).continuous.comp_continuousOn hu_c)
      ((ContinuousLinearMap.apply ℝ (AN.NeckTarget n) (0, 1)).continuous.comp_continuousOn hfd_c)
  exact (continuousAt_const.mul (continuousAt_integral_Icc_of_continuousOn hδ hF_c)).continuousWithinAt

lemma continuousOn_bubbleEnergyDensity {n : ℕ} {R : ℝ} {u : ℝ × ℝ → AN.NeckTarget n}
    (hu_cd : ∀ z ∈ AN.bubbleNeckDomain R, ContDiffAt ℝ ⊤ u z) :
    ContinuousOn (bubbleEnergyDensity n u) (Set.Icc (-R) R) := by
  intro s₀ hs₀
  obtain ⟨δ, hδ, hstrip⟩ := exists_strip_contDiffAt_two hu_cd (abs_le.mpr hs₀)
  let rect := Set.Icc (s₀ - δ) (s₀ + δ) ×ˢ Set.Icc (0 : ℝ) 1
  have hfd_c : ContinuousOn (fderiv ℝ u) rect := fun p hp =>
    ((hstrip p hp).fderiv_right (m := 0) (by norm_num)).continuousAt.continuousWithinAt
  have hF_c : ContinuousOn
      (Function.uncurry fun s t =>
        eInner (AN.Jstd n (fderiv ℝ u (s, t) (1, 0))) (fderiv ℝ u (s, t) (0, 1))) rect :=
    continuousOn_eInner
      ((AN.Jstd n).continuous.comp_continuousOn
        ((ContinuousLinearMap.apply ℝ (AN.NeckTarget n) (1, 0)).continuous.comp_continuousOn hfd_c))
      ((ContinuousLinearMap.apply ℝ (AN.NeckTarget n) (0, 1)).continuous.comp_continuousOn hfd_c)
  exact (continuousAt_integral_Icc_of_continuousOn hδ hF_c).continuousWithinAt

lemma continuousOn_bubbleSupEnergyDensity {n : ℕ} {R : ℝ} {u : ℝ × ℝ → AN.NeckTarget n}
    (hu_cd : ∀ z ∈ AN.bubbleNeckDomain R, ContDiffAt ℝ ⊤ u z) :
    ContinuousOn (bubbleSupEnergyDensity n u) (Set.Icc (-R) R) := by
  intro s₀ hs₀
  obtain ⟨δ, hδ, hstrip⟩ := exists_strip_contDiffAt_two hu_cd (abs_le.mpr hs₀)
  let rect := Set.Icc (s₀ - δ) (s₀ + δ) ×ˢ Set.Icc (0 : ℝ) 1
  have hfd_c : ContinuousOn (fderiv ℝ u) rect := fun p hp =>
    ((hstrip p hp).fderiv_right (m := 0) (by norm_num)).continuousAt.continuousWithinAt
  have hF_c : ContinuousOn
      (Function.uncurry fun s t =>
        ‖fderiv ℝ u (s, t) (1, 0)‖ ^ 2 + ‖fderiv ℝ u (s, t) (0, 1)‖ ^ 2) rect := by
    have h1 : ContinuousOn (fun p : ℝ × ℝ => fderiv ℝ u p (1, 0)) rect :=
      (ContinuousLinearMap.apply ℝ (AN.NeckTarget n) (1, 0)).continuous.comp_continuousOn hfd_c
    have h2 : ContinuousOn (fun p : ℝ × ℝ => fderiv ℝ u p (0, 1)) rect :=
      (ContinuousLinearMap.apply ℝ (AN.NeckTarget n) (0, 1)).continuous.comp_continuousOn hfd_c
    exact (h1.norm.pow 2).add (h2.norm.pow 2)
  exact (continuousAt_integral_Icc_of_continuousOn hδ hF_c).continuousWithinAt

/-! ### Derivative of the symplectic action and Stokes' identity -/

private lemma hasDerivAt_integral_Icc_of_continuousOn {F F' : ℝ → ℝ → ℝ} {s₀ δ : ℝ} (hδ : 0 < δ)
    (hF_cont : ContinuousOn (Function.uncurry F) (Set.Icc (s₀ - δ) (s₀ + δ) ×ˢ Set.Icc (0 : ℝ) 1))
    (hF'_cont : ContinuousOn (Function.uncurry F') (Set.Icc (s₀ - δ) (s₀ + δ) ×ˢ Set.Icc (0 : ℝ) 1))
    (hF_deriv : ∀ t ∈ Set.Icc (0 : ℝ) 1, ∀ s ∈ Metric.ball s₀ δ,
      HasDerivAt (fun σ => F σ t) (F' s t) s) :
    HasDerivAt (fun s => ∫ t in Set.Icc (0 : ℝ) 1, F s t)
      (∫ t in Set.Icc (0 : ℝ) 1, F' s₀ t) s₀ := by
  obtain ⟨M, hM⟩ := (isCompact_Icc.prod isCompact_Icc).exists_bound_of_continuousOn hF'_cont
  have hs₀_icc : s₀ ∈ Set.Icc (s₀ - δ) (s₀ + δ) := ⟨by linarith only [hδ], by linarith only [hδ]⟩
  have hF_s_cont : ∀ s ∈ Set.Icc (s₀ - δ) (s₀ + δ), ContinuousOn (F s) (Set.Icc (0 : ℝ) 1) :=
    fun s hs => hF_cont.comp ((continuousOn_const (c := s)).prod continuousOn_id) fun t ht => ⟨hs, ht⟩
  have hF'_s₀_cont : ContinuousOn (F' s₀) (Set.Icc (0 : ℝ) 1) :=
    hF'_cont.comp ((continuousOn_const (c := s₀)).prod continuousOn_id) fun t ht => ⟨hs₀_icc, ht⟩
  exact (hasDerivAt_integral_of_dominated_loc_of_deriv_le (F := F) (F' := F')
    (bound := fun _ => M) (ε := δ) hδ
    (Filter.Eventually.mono (Icc_mem_nhds (by linarith only [hδ]) (by linarith only [hδ]))
      fun s hs => (hF_s_cont s hs).aestronglyMeasurable measurableSet_Icc)
    ((hF_s_cont s₀ hs₀_icc).integrableOn_Icc)
    (hF'_s₀_cont.aestronglyMeasurable measurableSet_Icc)
    ((ae_restrict_mem measurableSet_Icc).mono fun t ht s hs => by
      have hs' : s ∈ Set.Icc (s₀ - δ) (s₀ + δ) := by
        rw [Metric.mem_ball, Real.dist_eq, abs_lt] at hs
        exact ⟨by linarith only [hs.1], by linarith only [hs.2]⟩
      exact hM (s, t) ⟨hs', ht⟩)
    (MeasureTheory.integrableOn_const.mpr (Or.inr measure_Icc_lt_top))
    ((ae_restrict_mem measurableSet_Icc).mono fun t ht => fun s hs => hF_deriv t ht s hs)).2

private lemma hasDerivAt_integral_action_raw {n : ℕ} {u : ℝ × ℝ → AN.NeckTarget n}
    {s₀ δ : ℝ} (hδ : 0 < δ)
    (hstrip : ∀ p ∈ Set.Icc (s₀ - δ) (s₀ + δ) ×ˢ Set.Icc (0 : ℝ) 1, ContDiffAt ℝ 2 u p) :
    HasDerivAt
      (fun s => ∫ t in Set.Icc (0 : ℝ) 1,
        eInner (AN.Jstd n (u (s, t))) (fderiv ℝ u (s, t) (0, 1)))
      (∫ t in Set.Icc (0 : ℝ) 1,
        (eInner (AN.Jstd n (fderiv ℝ u (s₀, t) (1, 0))) (fderiv ℝ u (s₀, t) (0, 1)) +
          eInner (AN.Jstd n (u (s₀, t))) (fderiv ℝ (fderiv ℝ u) (s₀, t) (1, 0) (0, 1))))
      s₀ := by
  let rect := Set.Icc (s₀ - δ) (s₀ + δ) ×ˢ Set.Icc (0 : ℝ) 1
  let F : ℝ → ℝ → ℝ := fun s t =>
    eInner (AN.Jstd n (u (s, t))) (fderiv ℝ u (s, t) (0, 1))
  let F' : ℝ → ℝ → ℝ := fun s t =>
    eInner (AN.Jstd n (fderiv ℝ u (s, t) (1, 0))) (fderiv ℝ u (s, t) (0, 1)) +
      eInner (AN.Jstd n (u (s, t))) (fderiv ℝ (fderiv ℝ u) (s, t) (1, 0) (0, 1))
  have hF_deriv : ∀ t ∈ Set.Icc (0 : ℝ) 1, ∀ s ∈ Metric.ball s₀ δ,
      HasDerivAt (fun σ => F σ t) (F' s t) s := by
    intro t ht s hs
    have hs_icc : s ∈ Set.Icc (s₀ - δ) (s₀ + δ) := by
      rw [Metric.mem_ball, Real.dist_eq, abs_lt] at hs
      exact ⟨by linarith only [hs.1], by linarith only [hs.2]⟩
    have h2 : ContDiffAt ℝ 2 u (s, t) := hstrip (s, t) ⟨hs_icc, ht⟩
    have h1 : HasDerivAt (fun σ => AN.Jstd n (u (σ, t)))
        (AN.Jstd n (fderiv ℝ u (s, t) (1, 0))) s :=
      (AN.Jstd n).hasFDerivAt.comp_hasDerivAt s (hasDerivAt_slice_s_of_contDiffAt h2)
    have h2' : HasDerivAt (fun σ => fderiv ℝ u (σ, t) (0, 1))
        (fderiv ℝ (fderiv ℝ u) (s, t) (1, 0) (0, 1)) s :=
      hasDerivAt_fderiv_dir_s_of_contDiffAt h2
    exact hasDerivAt_eInner h1 h2'
  have hu_c : ContinuousOn u rect := fun p hp => (hstrip p hp).continuousAt.continuousWithinAt
  have hfd_c : ContinuousOn (fderiv ℝ u) rect := fun p hp =>
    ((hstrip p hp).fderiv_right (m := 0) (by norm_num)).continuousAt.continuousWithinAt
  have hfd2_c : ContinuousOn (fderiv ℝ (fderiv ℝ u)) rect := fun p hp =>
    (((hstrip p hp).fderiv_right (m := 1) (by norm_num)).fderiv_right (m := 0)
      (by norm_num)).continuousAt.continuousWithinAt
  have hF_cont : ContinuousOn (Function.uncurry F) rect :=
    continuousOn_eInner ((AN.Jstd n).continuous.comp_continuousOn hu_c)
      ((ContinuousLinearMap.apply ℝ (AN.NeckTarget n) (0, 1)).continuous.comp_continuousOn hfd_c)
  have hF'_cont : ContinuousOn (Function.uncurry F') rect := by
    have ht1 := continuousOn_eInner
      ((AN.Jstd n).continuous.comp_continuousOn
        ((ContinuousLinearMap.apply ℝ (AN.NeckTarget n) (1, 0)).continuous.comp_continuousOn hfd_c))
      ((ContinuousLinearMap.apply ℝ (AN.NeckTarget n) (0, 1)).continuous.comp_continuousOn hfd_c)
    have ht2 := continuousOn_eInner
      ((AN.Jstd n).continuous.comp_continuousOn hu_c)
      ((ContinuousLinearMap.apply ℝ (AN.NeckTarget n) (0, 1)).continuous.comp_continuousOn
        ((ContinuousLinearMap.apply ℝ (ℝ × ℝ →L[ℝ] AN.NeckTarget n) (1, 0)).continuous.comp_continuousOn hfd2_c))
    exact ht1.add ht2
  exact hasDerivAt_integral_Icc_of_continuousOn hδ hF_cont hF'_cont hF_deriv

private lemma integral_t_deriv_zero {n : ℕ} {R : ℝ} {u : ℝ × ℝ → AN.NeckTarget n}
    (hu_per : ∀ s t : ℝ, |s| ≤ R → u (s, t + 1) = u (s, t))
    {s₀ : ℝ} (habs_lt : |s₀| < R)
    (hslice : ∀ t ∈ Set.Icc (0 : ℝ) 1, ContDiffAt ℝ 2 u (s₀, t)) :
    (∫ t in Set.Icc (0 : ℝ) 1,
      (eInner (AN.Jstd n (fderiv ℝ u (s₀, t) (0, 1))) (fderiv ℝ u (s₀, t) (1, 0)) +
        eInner (AN.Jstd n (u (s₀, t))) (fderiv ℝ (fderiv ℝ u) (s₀, t) (0, 1) (1, 0)))) = 0 := by
  let G : ℝ → ℝ := fun t => eInner (AN.Jstd n (u (s₀, t))) (fderiv ℝ u (s₀, t) (1, 0))
  let G' : ℝ → ℝ := fun t =>
    eInner (AN.Jstd n (fderiv ℝ u (s₀, t) (0, 1))) (fderiv ℝ u (s₀, t) (1, 0)) +
      eInner (AN.Jstd n (u (s₀, t))) (fderiv ℝ (fderiv ℝ u) (s₀, t) (0, 1) (1, 0))
  have hG_deriv : ∀ t ∈ Set.Icc (0 : ℝ) 1, HasDerivAt G (G' t) t := by
    intro t ht
    have h2 : ContDiffAt ℝ 2 u (s₀, t) := hslice t ht
    have h1 : HasDerivAt (fun τ => AN.Jstd n (u (s₀, τ)))
        (AN.Jstd n (fderiv ℝ u (s₀, t) (0, 1))) t :=
      (AN.Jstd n).hasFDerivAt.comp_hasDerivAt t (hasDerivAt_slice_t_of_contDiffAt h2)
    have h2' : HasDerivAt (fun τ => fderiv ℝ u (s₀, τ) (1, 0))
        (fderiv ℝ (fderiv ℝ u) (s₀, t) (0, 1) (1, 0)) t :=
      hasDerivAt_fderiv_dir_t_of_contDiffAt h2
    exact hasDerivAt_eInner h1 h2'
  have hu_s : ContinuousOn (fun t => u (s₀, t)) (Set.Icc (0 : ℝ) 1) := fun t ht =>
    ((hslice t ht).continuousAt.comp (continuousAt_const.prod continuousAt_id)).continuousWithinAt
  have hfd_s : ContinuousOn (fun t => fderiv ℝ u (s₀, t)) (Set.Icc (0 : ℝ) 1) := fun t ht =>
    (((hslice t ht).fderiv_right (m := 0) (by norm_num)).continuousAt.comp
      (continuousAt_const.prod continuousAt_id)).continuousWithinAt
  have hfd2_s : ContinuousOn (fun t => fderiv ℝ (fderiv ℝ u) (s₀, t)) (Set.Icc (0 : ℝ) 1) := fun t ht =>
    ((((hslice t ht).fderiv_right (m := 1) (by norm_num)).fderiv_right (m := 0)
      (by norm_num)).continuousAt.comp (continuousAt_const.prod continuousAt_id)).continuousWithinAt
  have hG'_cont : ContinuousOn G' (Set.Icc (0 : ℝ) 1) := by
    have ht1 := continuousOn_eInner
      ((AN.Jstd n).continuous.comp_continuousOn
        ((ContinuousLinearMap.apply ℝ (AN.NeckTarget n) (0, 1)).continuous.comp_continuousOn hfd_s))
      ((ContinuousLinearMap.apply ℝ (AN.NeckTarget n) (1, 0)).continuous.comp_continuousOn hfd_s)
    have ht2 := continuousOn_eInner
      ((AN.Jstd n).continuous.comp_continuousOn hu_s)
      ((ContinuousLinearMap.apply ℝ (AN.NeckTarget n) (1, 0)).continuous.comp_continuousOn
        ((ContinuousLinearMap.apply ℝ (ℝ × ℝ →L[ℝ] AN.NeckTarget n) (0, 1)).continuous.comp_continuousOn hfd2_s))
    exact ht1.add ht2
  rw [MeasureTheory.integral_Icc_eq_integral_Ioc,
    ← intervalIntegral.integral_of_le (by norm_num : (0 : ℝ) ≤ 1)]
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt
    (fun t ht => hG_deriv t (by rwa [Set.uIcc_of_le (by norm_num : (0 : ℝ) ≤ 1)] at ht))
    (hG'_cont.intervalIntegrable_of_Icc (by norm_num : (0 : ℝ) ≤ 1))]
  have hG1 : G 1 = G 0 := by
    simp only [G]
    have hu1 : u (s₀, 1) = u (s₀, 0) := by simpa using hu_per s₀ 0 habs_lt.le
    have hfd1 : fderiv ℝ u (s₀, 1) = fderiv ℝ u (s₀, 0) := by
      simpa using fderiv_periodic_t_interior hu_per habs_lt 0
    rw [hu1, hfd1]
  linarith only [hG1]

/-- For every interior slice `s₀ ∈ (-R, R)`, `A'(s₀) = D(s₀)`. -/
lemma hasDerivAt_bubbleAction {n : ℕ} {R : ℝ} {u : ℝ × ℝ → AN.NeckTarget n}
    (hu_cd : ∀ z ∈ AN.bubbleNeckDomain R, ContDiffAt ℝ ⊤ u z)
    (hu_per : ∀ s t : ℝ, |s| ≤ R → u (s, t + 1) = u (s, t))
    {s₀ : ℝ} (hs₀ : s₀ ∈ Set.Ioo (-R) R) :
    HasDerivAt (bubbleAction n u) (bubbleEnergyDensity n u s₀) s₀ := by
  have habs_lt : |s₀| < R := abs_lt.mpr hs₀
  obtain ⟨δ, hδ, hstrip⟩ := exists_strip_contDiffAt_two hu_cd habs_lt.le
  have hs₀_icc : s₀ ∈ Set.Icc (s₀ - δ) (s₀ + δ) := ⟨by linarith only [hδ], by linarith only [hδ]⟩
  have hslice : ∀ t ∈ Set.Icc (0 : ℝ) 1, ContDiffAt ℝ 2 u (s₀, t) :=
    fun t ht => hstrip (s₀, t) ⟨hs₀_icc, ht⟩
  have h_half := (hasDerivAt_integral_action_raw hδ hstrip).const_mul (1 / 2 : ℝ)
  have hG_int_zero := integral_t_deriv_zero hu_per habs_lt hslice
  let F' : ℝ → ℝ := fun t =>
    eInner (AN.Jstd n (fderiv ℝ u (s₀, t) (1, 0))) (fderiv ℝ u (s₀, t) (0, 1)) +
      eInner (AN.Jstd n (u (s₀, t))) (fderiv ℝ (fderiv ℝ u) (s₀, t) (1, 0) (0, 1))
  let G' : ℝ → ℝ := fun t =>
    eInner (AN.Jstd n (fderiv ℝ u (s₀, t) (0, 1))) (fderiv ℝ u (s₀, t) (1, 0)) +
      eInner (AN.Jstd n (u (s₀, t))) (fderiv ℝ (fderiv ℝ u) (s₀, t) (0, 1) (1, 0))
  have hu_s : ContinuousOn (fun t => u (s₀, t)) (Set.Icc (0 : ℝ) 1) := fun t ht =>
    ((hslice t ht).continuousAt.comp (continuousAt_const.prod continuousAt_id)).continuousWithinAt
  have hfd_s : ContinuousOn (fun t => fderiv ℝ u (s₀, t)) (Set.Icc (0 : ℝ) 1) := fun t ht =>
    (((hslice t ht).fderiv_right (m := 0) (by norm_num)).continuousAt.comp
      (continuousAt_const.prod continuousAt_id)).continuousWithinAt
  have hfd2_s : ContinuousOn (fun t => fderiv ℝ (fderiv ℝ u) (s₀, t)) (Set.Icc (0 : ℝ) 1) := fun t ht =>
    ((((hslice t ht).fderiv_right (m := 1) (by norm_num)).fderiv_right (m := 0)
      (by norm_num)).continuousAt.comp (continuousAt_const.prod continuousAt_id)).continuousWithinAt
  have hF'_c : ContinuousOn F' (Set.Icc (0 : ℝ) 1) :=
    (continuousOn_eInner
      ((AN.Jstd n).continuous.comp_continuousOn
        ((ContinuousLinearMap.apply ℝ (AN.NeckTarget n) (1, 0)).continuous.comp_continuousOn hfd_s))
      ((ContinuousLinearMap.apply ℝ (AN.NeckTarget n) (0, 1)).continuous.comp_continuousOn hfd_s)).add
    (continuousOn_eInner ((AN.Jstd n).continuous.comp_continuousOn hu_s)
      ((ContinuousLinearMap.apply ℝ (AN.NeckTarget n) (0, 1)).continuous.comp_continuousOn
        ((ContinuousLinearMap.apply ℝ (ℝ × ℝ →L[ℝ] AN.NeckTarget n) (1, 0)).continuous.comp_continuousOn hfd2_s)))
  have hG'_c : ContinuousOn G' (Set.Icc (0 : ℝ) 1) :=
    (continuousOn_eInner
      ((AN.Jstd n).continuous.comp_continuousOn
        ((ContinuousLinearMap.apply ℝ (AN.NeckTarget n) (0, 1)).continuous.comp_continuousOn hfd_s))
      ((ContinuousLinearMap.apply ℝ (AN.NeckTarget n) (1, 0)).continuous.comp_continuousOn hfd_s)).add
    (continuousOn_eInner ((AN.Jstd n).continuous.comp_continuousOn hu_s)
      ((ContinuousLinearMap.apply ℝ (AN.NeckTarget n) (1, 0)).continuous.comp_continuousOn
        ((ContinuousLinearMap.apply ℝ (ℝ × ℝ →L[ℝ] AN.NeckTarget n) (0, 1)).continuous.comp_continuousOn hfd2_s)))
  have hdiff_eq : ∀ t ∈ Set.Icc (0 : ℝ) 1, F' t - G' t =
      2 * eInner (AN.Jstd n (fderiv ℝ u (s₀, t) (1, 0))) (fderiv ℝ u (s₀, t) (0, 1)) := by
    intro t ht
    simp only [F', G']
    have hsymm : fderiv ℝ (fderiv ℝ u) (s₀, t) (1, 0) (0, 1) =
        fderiv ℝ (fderiv ℝ u) (s₀, t) (0, 1) (1, 0) :=
      (hslice t ht).isSymmSndFDerivAt (by norm_num) (1, 0) (0, 1)
    rw [hsymm]
    have hskew : eInner (AN.Jstd n (fderiv ℝ u (s₀, t) (0, 1))) (fderiv ℝ u (s₀, t) (1, 0)) =
        -eInner (AN.Jstd n (fderiv ℝ u (s₀, t) (1, 0))) (fderiv ℝ u (s₀, t) (0, 1)) := by
      rw [eInner_Jstd_skew, eInner_comm]
    linarith only [hskew]
  have hsub : (∫ t in Set.Icc (0 : ℝ) 1, (F' t - G' t)) =
      (∫ t in Set.Icc (0 : ℝ) 1, F' t) - (∫ t in Set.Icc (0 : ℝ) 1, G' t) :=
    MeasureTheory.integral_sub hF'_c.integrableOn_Icc hG'_c.integrableOn_Icc
  have h2 : (∫ t in Set.Icc (0 : ℝ) 1, (F' t - G' t)) = 2 * bubbleEnergyDensity n u s₀ := by
    rw [bubbleEnergyDensity, ← integral_mul_left]
    exact MeasureTheory.setIntegral_congr_fun measurableSet_Icc hdiff_eq
  have hval : (1 / 2 : ℝ) * (∫ t in Set.Icc (0 : ℝ) 1, F' t) = bubbleEnergyDensity n u s₀ := by
    linarith only [hsub, h2, hG_int_zero]
  change HasDerivAt (bubbleAction n u) ((1 / 2 : ℝ) * ∫ t in Set.Icc (0 : ℝ) 1, F' t) s₀ at h_half
  rwa [hval] at h_half

/-- Stokes' identity on the finite cylinder `[-r, r] × S¹`:
`∫_{-r}^r D(s) ds = A(r) - A(-r)`. -/
lemma integral_bubbleEnergyDensity_eq_sub {n : ℕ} {R : ℝ} {u : ℝ × ℝ → AN.NeckTarget n}
    (hu_cd : ∀ z ∈ AN.bubbleNeckDomain R, ContDiffAt ℝ ⊤ u z)
    (hu_per : ∀ s t : ℝ, |s| ≤ R → u (s, t + 1) = u (s, t))
    {r : ℝ} (hr0 : 0 ≤ r) (hrR : r ≤ R) :
    (∫ s in Set.Icc (-r) r, bubbleEnergyDensity n u s) =
      bubbleAction n u r - bubbleAction n u (-r) := by
  have hsub : Set.Icc (-r) r ⊆ Set.Icc (-R) R := fun s hs =>
    ⟨by linarith only [hs.1, hrR], by linarith only [hs.2, hrR]⟩
  have hle : -r ≤ r := by linarith only [hr0]
  rw [MeasureTheory.integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le hle]
  refine intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hle
    ((continuousOn_bubbleAction hu_cd).mono hsub)
    (fun s hs => hasDerivAt_bubbleAction hu_cd hu_per
      ⟨by linarith only [hs.1, hrR], by linarith only [hs.2, hrR]⟩)
    (((continuousOn_bubbleEnergyDensity hu_cd).mono hsub).intervalIntegrable_of_Icc hle)

end ImplicitAtlas.Impl.Full.XP.Completion.HamiltonianFloer.NeckBubbleL2
