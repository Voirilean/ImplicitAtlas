import ImplicitAtlas.Impl.Full.XP.Completion.FredholmAnalysis.HoferGluing.ChoiceIndep.Tube.Ctrl.Anal.TailHelpers
import ImplicitAtlas.Impl.Full.XP.Completion.FredholmAnalysis.FloerLinearization.Continuity.Trivialization.Basic
import ImplicitAtlas.Impl.Full.XP.Completion.FredholmAnalysis.HoferGluing.Preglue.SectionPreglue
import ImplicitAtlas.Impl.Full.XP.Completion.FredholmAnalysis.FloerOperatorFredholm.Approximation.Perturbation.Models.Local
import ImplicitAtlas.Specs.Full.EL.FloerGluingTubeIndepCtrlSplit

/-!
# Closed-graph linear maps and cutoff/shift transfers between Floer section models

Provides reusable primitives for building bounded linear maps between `FloerSourceModel` and
`FloerTargetModel` spaces directly from representative formulas:
1. `exists_clm_of_carrier_map`: closed-graph theorem for any carrier-preserving linear map
   `Φ : (PlaneCoord → F₁) →ₗ[ℝ] (PlaneCoord → F₂)` preserving a.e. zero and a.e. limits.
2. `alongSet_smul_axis_const_ends`: axial smooth cutoff multiplication (`φ(y 1) • f y`) preserves
   `alongCarrier` for any `φ` smooth and constant outside a compact interval.
3. `alongSet_transfer_compact_supp`: transfers a compactly-supported-in-`s` section between any
   two `FloerOperatorDatum`s whose maps agree on a neighborhood of its support.
4. `alongSet_transfer_half_pos` / `alongSet_transfer_half_neg`: transfers a half-cylinder-supported
   shifted section `y ↦ φ(y 1) • f (y + s₀ • planeDir 1)` between matching ends.
-/

noncomputable section

set_option autoImplicit false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unusedSectionVars false
set_option maxHeartbeats 1500000
set_option synthInstance.maxHeartbeats 160000

namespace ImplicitAtlas.Impl.Full.XP.Completion.FredholmAnalysis.HoferGluing.ChoiceIndep.Tube.Ctrl.Anal

open Set Filter Topology MeasureTheory Metric
open ImplicitAtlas.Full.EL ImplicitAtlas.Full.AN
open ImplicitAtlas.Impl.Full.XP.Completion.FredholmAnalysis
open ImplicitAtlas.Impl.Full.XP.Completion.FredholmAnalysis.FloerModels
open ImplicitAtlas.Impl.Full.XP.Completion.FredholmAnalysis.FloerLinearization.Continuity.Trivialization
  (AEControlled source_controlled target_controlled)
open ImplicitAtlas.Impl.Full.XP.Completion.FredholmAnalysis.HoferGluing.Preglue
open ImplicitAtlas.Impl.Full.XP.Completion.FredholmAnalysis.FloerOperatorFredholm.Approximation.Perturbation.Models
  (isChartSobolev_of_compact_local)
open ImplicitAtlas.Impl.Full.XP.Completion.FredholmAnalysis.CompactFredholm.Cokernel
  (isChartSobolevVec_zero)
open scoped Manifold ContDiff ENNReal

/-! ### 1. Closed-graph theorem for carrier-preserving maps on representatives -/

section ClosedGraphCarrier

private theorem eq_zero_of_const_tendsto_zero {E : Type} [NormedAddCommGroup E] {v : E}
    (hv : Tendsto (fun _ : ℕ => v) atTop (𝓝 0)) : v = 0 := by
  by_contra hne
  obtain ⟨N, hN⟩ := (Metric.tendsto_atTop.1 hv) ‖v‖ (norm_pos_iff.mpr hne)
  have h1 := hN N le_rfl
  rw [dist_zero_right] at h1
  exact lt_irrefl _ h1

/-- A carrier-preserving linear map on representatives that preserves a.e. zero and a.e.
convergence to `0` induces a unique bounded linear map between complete realizations. -/
theorem exists_clm_of_carrier_map
    {F₁ F₂ : Type} [NormedAddCommGroup F₁] [NormedSpace ℝ F₁]
    [NormedAddCommGroup F₂] [NormedSpace ℝ F₂]
    {S₁ : Carrier (PlaneCoord → F₁)} {S₂ : Carrier (PlaneCoord → F₂)}
    (c₁ : AEControlled S₁) (c₂ : AEControlled S₂)
    {W₁ W₂ : Type} [NormedAddCommGroup W₁] [NormedSpace ℝ W₁] [CompleteSpace W₁]
    [NormedAddCommGroup W₂] [NormedSpace ℝ W₂] [CompleteSpace W₂]
    {rel₁ : W₁ → (PlaneCoord → F₁) → Prop} {rel₂ : W₂ → (PlaneCoord → F₂) → Prop}
    (r₁ : IsClassRealization W₁ rel₁ (S₁.sub : Set (PlaneCoord → F₁)) S₁.nrm)
    (r₂ : IsClassRealization W₂ rel₂ (S₂.sub : Set (PlaneCoord → F₂)) S₂.nrm)
    (huniq₁ : ∀ f ∈ S₁.sub, S₁.nrm f = 0 → ∀ᵐ y : PlaneCoord, f y = 0)
    (Φ : (PlaneCoord → F₁) →ₗ[ℝ] (PlaneCoord → F₂))
    (hmap : ∀ f ∈ S₁.sub, Φ f ∈ S₂.sub)
    (hnull : ∀ f ∈ S₁.sub, (∀ᵐ y : PlaneCoord, f y = 0) → (∀ᵐ y : PlaneCoord, Φ f y = 0))
    (hlim : ∀ (f : ℕ → PlaneCoord → F₁), (∀ n, f n ∈ S₁.sub) →
      (∀ᵐ y : PlaneCoord, Tendsto (fun n => f n y) atTop (𝓝 0)) →
      (∀ᵐ y : PlaneCoord, Tendsto (fun n => Φ (f n) y) atTop (𝓝 0))) :
    ∃ T : W₁ →L[ℝ] W₂, ∀ w f, rel₁ w f → rel₂ (T w) (Φ f) := by
  let toFun : W₁ → W₂ := fun w =>
    let f := Classical.choose (r₁.exists_rep w)
    let hf := r₁.rep_mem w f (Classical.choose_spec (r₁.exists_rep w))
    Classical.choose (r₂.surj (Φ f) (hmap f hf))
  have hrel : ∀ w f, rel₁ w f → rel₂ (toFun w) (Φ f) := by
    intro w f hf
    let f₀ := Classical.choose (r₁.exists_rep w)
    have hf₀ : rel₁ w f₀ := Classical.choose_spec (r₁.exists_rep w)
    have hmem₀ : f₀ ∈ S₁.sub := r₁.rep_mem w f₀ hf₀
    have hmem : f ∈ S₁.sub := r₁.rep_mem w f hf
    have hsub_rel : rel₁ (w + (-1 : ℝ) • w) (f + (-1 : ℝ) • f₀) :=
      r₁.rel_add _ _ _ _ hf (r₁.rel_smul (-1) _ _ hf₀)
    have hzero_nrm : S₁.nrm (f + (-1 : ℝ) • f₀) = 0 := by
      have hn := r₁.norm_rep _ _ hsub_rel
      rw [neg_one_smul, add_neg_cancel, norm_zero] at hn
      exact hn.symm
    have hae_sub : ∀ᵐ y : PlaneCoord, (f + (-1 : ℝ) • f₀) y = 0 :=
      huniq₁ _ (add_mem hmem (S₁.sub.smul_mem (-1) hmem₀)) hzero_nrm
    have hae_Φ : ∀ᵐ y : PlaneCoord, Φ (f + (-1 : ℝ) • f₀) y = 0 :=
      hnull _ (add_mem hmem (S₁.sub.smul_mem (-1) hmem₀)) hae_sub
    have hrel0 : rel₂ (toFun w) (Φ f₀) := Classical.choose_spec (r₂.surj (Φ f₀) (hmap f₀ hmem₀))
    obtain ⟨u, hu⟩ := r₂.surj (Φ f) (hmap f hmem)
    have hdiff : rel₂ (u + (-1 : ℝ) • toFun w) (Φ f + (-1 : ℝ) • Φ f₀) :=
      r₂.rel_add _ _ _ _ hu (r₂.rel_smul (-1) _ _ hrel0)
    have hu_eq : u = toFun w := by
      have hn := r₂.norm_rep _ _ hdiff
      have hlin : Φ f + (-1 : ℝ) • Φ f₀ = Φ (f + (-1 : ℝ) • f₀) := by rw [map_add, _root_.map_smul]
      rw [hlin, c₂.null _ hae_Φ] at hn
      have h0 : u + (-1 : ℝ) • toFun w = 0 := norm_eq_zero.1 hn
      rw [neg_one_smul, ← sub_eq_add_neg, sub_eq_zero] at h0
      exact h0
    rwa [← hu_eq]
  let Tlin : W₁ →ₗ[ℝ] W₂ :=
    { toFun := toFun
      map_add' := fun u v => by
        obtain ⟨fu, hfu⟩ := r₁.exists_rep u
        obtain ⟨fv, hfv⟩ := r₁.exists_rep v
        have h1 : rel₂ (toFun (u + v)) (Φ (fu + fv)) := hrel _ _ (r₁.rel_add _ _ _ _ hfu hfv)
        have h2 : rel₂ (toFun u + toFun v) (Φ fu + Φ fv) :=
          r₂.rel_add _ _ _ _ (hrel _ _ hfu) (hrel _ _ hfv)
        rw [map_add] at h1
        exact r₂.unique _ _ _ h1 h2
      map_smul' := fun c u => by
        obtain ⟨fu, hfu⟩ := r₁.exists_rep u
        have h1 : rel₂ (toFun (c • u)) (Φ (c • fu)) := hrel _ _ (r₁.rel_smul c _ _ hfu)
        have h2 : rel₂ (c • toFun u) (c • Φ fu) := r₂.rel_smul c _ _ (hrel _ _ hfu)
        rw [_root_.map_smul] at h1
        exact r₂.unique _ _ _ h1 h2 }
  have hcont : Continuous Tlin := by
    refine Tlin.continuous_of_seq_closed_graph fun u w y hu hy => ?_
    have hv : Tendsto (fun n => u n - w) atTop (𝓝 0) := by simpa only [sub_self] using hu.sub_const w
    set z : W₂ := y - Tlin w with hz
    have hTv : Tendsto (fun n => Tlin (u n - w)) atTop (𝓝 z) := by
      simp only [map_sub]; exact hy.sub_const (Tlin w)
    have hex : ∀ n : ℕ, ∃ k : ℕ, ‖u k - w‖ ≤ (1 / 2 : ℝ) ^ n ∧ ‖Tlin (u k - w) - z‖ ≤ (1 / 2 : ℝ) ^ n := by
      intro n
      have hpos : (0 : ℝ) < (1 / 2 : ℝ) ^ n := by positivity
      obtain ⟨N₁, hN₁⟩ := (Metric.tendsto_atTop.1 hv) ((1 / 2 : ℝ) ^ n) hpos
      obtain ⟨N₂, hN₂⟩ := (Metric.tendsto_atTop.1 hTv) ((1 / 2 : ℝ) ^ n) hpos
      refine ⟨max N₁ N₂, ?_, ?_⟩
      · have := hN₁ (max N₁ N₂) (le_max_left _ _)
        simpa only [dist_zero_right] using this.le
      · have := hN₂ (max N₁ N₂) (le_max_right _ _)
        simpa only [dist_eq_norm] using this.le
    choose idx hidx1 hidx2 using hex
    choose f hf using fun n => r₁.exists_rep (u (idx n) - w)
    obtain ⟨g, hg⟩ := r₂.exists_rep z
    have hf_mem : ∀ n, f n ∈ S₁.sub := fun n => r₁.rep_mem _ _ (hf n)
    have hf_nrm : ∀ n, S₁.nrm (f n) ≤ (1 / 2 : ℝ) ^ n := fun n => by
      rw [← r₁.norm_rep _ _ (hf n)]; exact hidx1 n
    have hΦ_rel : ∀ n, rel₂ (Tlin (u (idx n) - w)) (Φ (f n)) := fun n => hrel _ _ (hf n)
    have hsub_rel : ∀ n, rel₂ (Tlin (u (idx n) - w) + (-1 : ℝ) • z) (Φ (f n) + (-1 : ℝ) • g) :=
      fun n => r₂.rel_add _ _ _ _ (hΦ_rel n) (r₂.rel_smul (-1) _ _ hg)
    have hsub_mem : ∀ n, Φ (f n) - g ∈ S₂.sub := fun n => sub_mem (hmap _ (hf_mem n)) (r₂.rep_mem _ _ hg)
    have hsub_nrm : ∀ n, S₂.nrm (Φ (f n) - g) ≤ (1 / 2 : ℝ) ^ n := fun n => by
      have hn := r₂.norm_rep _ _ (hsub_rel n)
      have heq1 : Tlin (u (idx n) - w) + (-1 : ℝ) • z = Tlin (u (idx n) - w) - z := by rw [neg_one_smul, ← sub_eq_add_neg]
      have heq2 : Φ (f n) + (-1 : ℝ) • g = Φ (f n) - g := by rw [neg_one_smul, ← sub_eq_add_neg]
      rw [heq1, heq2] at hn
      rw [← hn]; exact hidx2 n
    have hae1 : ∀ᵐ x : PlaneCoord, Tendsto (fun n => f n x) atTop (𝓝 0) := c₁.limit f hf_mem hf_nrm
    have haeΦ : ∀ᵐ x : PlaneCoord, Tendsto (fun n => Φ (f n) x) atTop (𝓝 0) := hlim f hf_mem hae1
    have hae2 : ∀ᵐ x : PlaneCoord, Tendsto (fun n => (Φ (f n) - g) x) atTop (𝓝 0) :=
      c₂.limit (fun n => Φ (f n) - g) hsub_mem hsub_nrm
    have hg0 : ∀ᵐ x : PlaneCoord, g x = 0 := by
      filter_upwards [haeΦ, hae2] with x h1 h2
      have h := h1.sub h2
      simp only [Pi.sub_apply, sub_sub_cancel, sub_zero] at h
      exact eq_zero_of_const_tendsto_zero h
    have hz0 : z = 0 := by
      rw [← norm_eq_zero, r₂.norm_rep z g hg]
      exact c₂.null g hg0
    exact sub_eq_zero.1 hz0
  exact ⟨⟨Tlin, hcont⟩, hrel⟩

/-- If `S₁.nrm f = 0` for `f ∈ (sourceSpace c).sub`, then `f =ᵐ 0`. -/
theorem sourceSpace_ae_zero_of_nrm_zero {x : FloerOperatorDatum} (c : FloerNormChoice x.raw)
    {f : FloerAlong x.raw} (hf : f ∈ (sourceSpace c).sub) (h0 : (sourceSpace c).nrm f = 0) :
    ∀ᵐ y : PlaneCoord, f y = 0 := by
  have hlim := (source_controlled c).limit (fun _ => f) (fun _ => hf)
    (fun n => by rw [h0]; positivity)
  filter_upwards [hlim] with y hy
  exact eq_zero_of_const_tendsto_zero hy

/-- If `(targetSpace c).nrm η = 0` for `η ∈ (targetSpace c).sub`, then `η =ᵐ 0`. -/
theorem targetSpace_ae_zero_of_nrm_zero {x : FloerOperatorDatum} (c : FloerNormChoice x.raw)
    {η : FloerForms x.raw} (hη : η ∈ (targetSpace c).sub) (h0 : (targetSpace c).nrm η = 0) :
    ∀ᵐ y : PlaneCoord, η y = 0 := by
  have hlim := (target_controlled c).limit (fun _ => η) (fun _ => hη)
    (fun n => by rw [h0]; positivity)
  filter_upwards [hlim] with y hy
  exact eq_zero_of_const_tendsto_zero hy

/-- Source-model equality from a.e. equality of representatives. -/
theorem src_eq_of_rep_ae {x : FloerOperatorDatum} {W : Type}
    [NormedAddCommGroup W] [NormedSpace ℝ W]
    (ms : FloerSourceModel x W) {w₁ w₂ : W} {ξ₁ ξ₂ : FloerAlong x.raw}
    (h₁ : ms.rel w₁ ξ₁) (h₂ : ms.rel w₂ ξ₂) (hae : ∀ᵐ y : PlaneCoord, ξ₁ y = ξ₂ y) :
    w₁ = w₂ :=
  ms.isRealization.unique w₁ w₂ ξ₂ (ms.ae_rep w₁ ξ₁ ξ₂ h₁ hae (ms.isRealization.rep_mem w₂ ξ₂ h₂)) h₂

/-- Target-model equality from a.e. equality of representatives. -/
theorem tgt_eq_of_rep_ae {x : FloerOperatorDatum} {Y : Type}
    [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    (mt : FloerTargetModel x Y) {y₁ y₂ : Y} {η₁ η₂ : FloerForms x.raw}
    (h₁ : mt.rel y₁ η₁) (h₂ : mt.rel y₂ η₂) (hae : ∀ᵐ y : PlaneCoord, η₁ y = η₂ y) :
    y₁ = y₂ :=
  mt.isRealization.unique y₁ y₂ η₂ (mt.ae_rep y₁ η₁ η₂ h₁ hae (mt.isRealization.rep_mem y₂ η₂ h₂)) h₂

end ClosedGraphCarrier

/-! ### 2. Smooth axial cutoff multiplication and support-based transfers on `alongCarrier` -/

section AlongTransfer

/-- Derivative bound for any smooth `φ : ℝ → ℝ` constant outside `[-R, R]`. -/
theorem exists_deriv_bound_of_const_outside {φ : ℝ → ℝ} (hφ : ContDiff ℝ ∞ φ)
    {R cPos cNeg : ℝ} (hpos : ∀ s, R ≤ s → φ s = cPos) (hneg : ∀ s, s ≤ -R → φ s = cNeg) (k : ℕ) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ j ≤ k, ∀ s : ℝ, |iteratedDeriv j φ s| ≤ M := by
  let B : ℝ := max |R| 0 + 1
  have hB : 0 < B := by dsimp [B]; positivity
  have hsupp : ∀ j : ℕ, ∃ Mj : ℝ, 0 ≤ Mj ∧ ∀ s : ℝ, |iteratedDeriv j φ s| ≤ Mj := fun j => by
    have hc := (contDiff_iteratedDeriv_axis hφ j).continuous
    obtain ⟨C, hC⟩ := (isCompact_Icc (a := -B) (b := B)).exists_bound_of_continuousOn hc.continuousOn
    refine ⟨max (max C |cPos|) |cNeg|, by positivity, fun s => ?_⟩
    by_cases hs : s ∈ Set.Icc (-B) B
    · have h1 : |iteratedDeriv j φ s| ≤ C := by simpa only [Real.norm_eq_abs] using hC s hs
      exact h1.trans ((le_max_left _ _).trans (le_max_left _ _))
    · simp only [Set.mem_Icc, not_and_or, not_le] at hs
      cases j with
      | zero =>
        simp only [iteratedDeriv_zero]
        rcases hs with hlt | hgt
        · rw [hneg s (by dsimp [B] at hlt; linarith [le_abs_self R, le_max_left |R| 0])]
          exact le_max_right _ _
        · rw [hpos s (by dsimp [B] at hgt; linarith [le_abs_self R, le_max_left |R| 0])]
          exact (le_max_right _ _).trans (le_max_left _ _)
      | succ j' =>
        have hzero : iteratedDeriv (j' + 1) φ s = 0 := by
          rcases hs with hlt | hgt
          · have hloc : φ =ᶠ[𝓝 s] fun _ => cNeg := by
              filter_upwards [Iio_mem_nhds (show s < -R by dsimp [B] at hlt; linarith [le_abs_self R, le_max_left |R| 0])]
                with y hy
              exact hneg y (show y < -R from hy).le
            rw [hloc.iteratedDeriv_eq]
            clear hloc hlt C hC hc
            induction j' generalizing s with
            | zero => simp [iteratedDeriv_succ, iteratedDeriv_zero, deriv_const]
            | succ j ih =>
              rw [iteratedDeriv_succ]
              have hf : iteratedDeriv (j + 1) (fun _ : ℝ => cNeg) = fun _ => (0 : ℝ) := funext ih
              rw [hf, deriv_const]
          · have hloc : φ =ᶠ[𝓝 s] fun _ => cPos := by
              filter_upwards [Ioi_mem_nhds (show R < s by dsimp [B] at hgt; linarith [le_abs_self R, le_max_left |R| 0])]
                with y hy
              exact hpos y (show R < y from hy).le
            rw [hloc.iteratedDeriv_eq]
            clear hloc hgt C hC hc
            induction j' generalizing s with
            | zero => simp [iteratedDeriv_succ, iteratedDeriv_zero, deriv_const]
            | succ j ih =>
              rw [iteratedDeriv_succ]
              have hf : iteratedDeriv (j + 1) (fun _ : ℝ => cPos) = fun _ => (0 : ℝ) := funext ih
              rw [hf, deriv_const]
        rw [hzero, abs_zero]; positivity
  choose Mj hMj0 hMj using hsupp
  refine ⟨∑ j ∈ Finset.range (k + 1), Mj j, Finset.sum_nonneg fun j _ => hMj0 j, fun j hj s => ?_⟩
  exact (hMj j s).trans (Finset.single_le_sum (fun i _ => hMj0 i) (Finset.mem_range.2 (by omega)))

/-- Multiplying a section in `(alongCarrier c m ...).sub` by a smooth 1D axial function `φ(y 1)`
that is constant outside `[-R, R]` stays in `(alongCarrier c m ...).sub`. -/
theorem alongSet_smul_axis_const_ends {x : FloerOperatorDatum} (c : FloerNormChoice x.raw)
    {m : ℕ} (hm : 4 ≤ m) (hmk : m ≤ x.raw.k)
    {φ : ℝ → ℝ} (hφ : ContDiff ℝ ∞ φ)
    {R cPos cNeg : ℝ} (hpos : ∀ s, R ≤ s → φ s = cPos) (hneg : ∀ s, s ≤ -R → φ s = cNeg)
    {f : FloerAlong x.raw} (hf : f ∈ (alongCarrier c m hm hmk).sub) :
    (fun y => φ (y 1) • f y) ∈ (alongCarrier c m hm hmk).sub := by
  refine ⟨?_, ?_, ?_⟩
  · filter_upwards [hf.1] with y hy
    have h1 : (y + planeDir 0) 1 = y 1 := by simp [planeDir]
    rw [h1, hy]
  · intro P
    have hsm : ContDiff ℝ ∞ (fun y : PlaneCoord => φ (y 1)) :=
      hφ.comp (EuclideanSpace.proj (1 : Fin 2) : PlaneCoord →L[ℝ] ℝ).contDiff
    have hmul := isChartSobolevVec_smul_smooth P.isOpen_region P.isCompact_closure hsm (hf.2.1 P)
    intro i
    obtain ⟨G, hG⟩ := hmul i
    refine ⟨G, fun ab hab => ⟨(chartWeakDerivWord_congr _ _ ?_ _).2 (hG ab hab).1, (hG ab hab).2⟩⟩
    exact Filter.Eventually.of_forall fun y => by simp [FloerPatch.expr, _root_.map_smul]
  · intro b
    obtain ⟨M, hM0, hM⟩ := exists_deriv_bound_of_const_outside hφ hpos hneg m
    cases b with
    | true =>
      have hmul := (floerTailNorm_smul_axis_le hM0 hφ hM (hf.2.2 true)).1
      obtain ⟨G, hG, hlt⟩ := hmul
      refine ⟨G, fun i ab hab => ⟨(chartWeakDerivWord_congr _ _ ?_ _).2 (hG i ab hab).1, (hG i ab hab).2⟩, hlt⟩
      exact Filter.Eventually.of_forall fun y => by simp only [FloerCylinderInput.tubeExpr, reflectAt, _root_.map_smul]; rfl
    | false =>
      have hφn : ContDiff ℝ ∞ (fun s : ℝ => φ (-s)) := hφ.comp contDiff_neg
      have hMn : ∀ j ≤ m, ∀ s : ℝ, |iteratedDeriv j (fun t => φ (-t)) s| ≤ M := fun j hj s => by
        have hneg_d : ∀ (r : ℕ) (t : ℝ), iteratedDeriv r (fun u => φ (-u)) t = (-1 : ℝ) ^ r * iteratedDeriv r φ (-t) := by
          intro r
          induction r with
          | zero => intro t; simp [iteratedDeriv_zero]
          | succ r ih =>
            intro t
            rw [iteratedDeriv_succ, show iteratedDeriv r (fun u => φ (-u)) =
                fun u => (-1 : ℝ) ^ r * iteratedDeriv r φ (-u) from funext ih]
            have hd : HasDerivAt (fun u => (-1 : ℝ) ^ r * iteratedDeriv r φ (-u))
                ((-1 : ℝ) ^ r * (deriv (iteratedDeriv r φ) (-t) * (-1))) t :=
              (((contDiff_iteratedDeriv_axis hφ r).differentiable (by simp) (-t)).hasDerivAt.comp t
                (hasDerivAt_id t).neg).const_mul _
            rw [hd.deriv, ← iteratedDeriv_succ]
            ring
        rw [hneg_d, abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul]
        exact hM j hj (-s)
      have hmul := (floerTailNorm_smul_axis_le hM0 hφn hMn (hf.2.2 false)).1
      obtain ⟨G, hG, hlt⟩ := hmul
      refine ⟨G, fun i ab hab => ⟨(chartWeakDerivWord_congr _ _ ?_ _).2 (hG i ab hab).1, (hG i ab hab).2⟩, hlt⟩
      exact Filter.Eventually.of_forall fun y => by
        have hr1 : (reflectAt false y) 1 = -(y 1) := by simp [reflectAt, planeDir]; ring
        simp only [FloerCylinderInput.tubeExpr, hr1, _root_.map_smul]

/-- Transfer a compactly-supported-in-`s` section between two `FloerOperatorDatum`s on the same
`(T, k, δ)` whose maps agree on `|y 1| < B'` (with `0 ≤ B < B'`). -/
theorem alongSet_transfer_compact_supp {T : FloerTarget} {k : ℕ} {δ : ℝ}
    {p₁ q₁ p₂ q₂ : FloerEnd T} {R₁ R₂ : ℕ}
    {s₁ : FloerStage T p₁ q₁ k δ R₁} {s₂ : FloerStage T p₂ q₂ k δ R₂}
    (c₁ : FloerNormChoice s₁.includeData.1.raw) (c₂ : FloerNormChoice s₂.includeData.1.raw)
    {m : ℕ} (hm : 4 ≤ m) (hmk : m ≤ k)
    {B B' : ℝ} (hB : 0 ≤ B) (hBB' : B < B')
    (hu : ∀ y : PlaneCoord, |y 1| < B' → s₂.map.outward true y = s₁.map.outward true y)
    {f : PlaneCoord → T.E} (hf : f ∈ (alongCarrier (x := s₁.includeData.1) c₁ m hm hmk).sub)
    (hsupp : ∀ y : PlaneCoord, B ≤ |y 1| → f y = 0) :
    f ∈ (alongCarrier (x := s₂.includeData.1) c₂ m hm hmk).sub := by
  letI := T.σ.manifold
  let x₁ := s₁.includeData.1
  let x₂ := s₂.includeData.1
  have hmem_M : ∀ c₂' : FloerNormChoice x₂.raw, max c₂.cut B' ≤ c₂'.cut →
      f ∈ (alongCarrier (x := x₂) c₂' m hm hmk).sub := by
    intro c₂' hM
    refine ⟨hf.1, ?_, ?_⟩
    · intro P i
      refine isChartSobolev_of_compact_local P.isOpen_region P.isCompact_closure fun y₀ hy₀ => ?_
      by_cases hyB : B < |y₀ 1|
      · have hO : IsOpen {y : PlaneCoord | B < |y 1|} :=
          isOpen_lt continuous_const (EuclideanSpace.proj (1 : Fin 2) : PlaneCoord →L[ℝ] ℝ).continuous.abs
        obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.1 hO y₀ hyB
        refine ⟨ball y₀ r, isOpen_ball, mem_ball_self hr, ?_⟩
        obtain ⟨G, hG⟩ := isChartSobolevVec_zero (ι := Fin P.dim) (ball y₀ r) m i
        refine ⟨G, fun ab hab => ⟨(chartWeakDerivWord_congr _ _ ?_ _).2 (hG ab hab).1, (hG ab hab).2⟩⟩
        filter_upwards [ae_restrict_mem isOpen_ball.measurableSet] with y hy
        simp only [FloerPatch.expr, hsupp y (show B < |y 1| from hball hy).le, map_zero, Pi.zero_apply]
      · have hlt : |y₀ 1| < B' := lt_of_le_of_lt (not_lt.1 hyB) hBB'
        have hO : IsOpen {y : PlaneCoord | |y 1| < B'} :=
          isOpen_lt (EuclideanSpace.proj (1 : Fin 2) : PlaneCoord →L[ℝ] ℝ).continuous.abs continuous_const
        let b : T.M := P.base
        have hO_src : IsOpen {y : PlaneCoord | s₂.map.outward true y ∈ (extChartAt T.I b).source} :=
          (isOpen_extChartAt_source (I := T.I) b).preimage
            (ImplicitAtlas.Impl.Full.XP.TerminalAnalysis.RecoveredFredholm.FloerConnectionSection.Norm.continuous_liftMap
              (⟨T, p₂, q₂, s₂.path, s₂.map, k, δ, s₂.small⟩ : FloerCylinderInput))
        have hO2 : IsOpen ({y : PlaneCoord | |y 1| < B'} ∩
            {y : PlaneCoord | s₂.map.outward true y ∈ (extChartAt T.I b).source}) :=
          hO.inter hO_src
        obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.1 hO2 y₀ ⟨hlt, P.inPatch hy₀⟩
        let B₀ : Set PlaneCoord := ball y₀ (r / 2)
        have hcl : closure B₀ ⊆ {y : PlaneCoord | |y 1| < B'} ∩
            {y : PlaneCoord | s₂.map.outward true y ∈ (extChartAt T.I b).source} := fun y hy => by
          rw [closure_ball y₀ (by positivity)] at hy
          exact hball (mem_ball.2 ((mem_closedBall.1 hy).trans_lt (by linarith)))
        let P₁ : FloerPatch x₁.raw :=
          { base := b
            dim := P.dim
            frame := P.frame
            region := B₀
            isOpen_region := isOpen_ball
            isCompact_closure := by rw [closure_ball y₀ (by positivity)]; exact isCompact_closedBall _ _
            inPatch := fun y hy => by
              change s₁.map.outward true y ∈ (extChartAt T.I b).source
              rw [← hu y (hcl hy).1]; exact (hcl hy).2 }
        obtain ⟨G, hG⟩ := hf.2.1 P₁ i
        refine ⟨B₀, isOpen_ball, mem_ball_self (by positivity), G, fun ab hab =>
          ⟨(chartWeakDerivWord_congr _ _ ?_ _).2 (hG ab hab).1, (hG ab hab).2⟩⟩
        filter_upwards [ae_restrict_mem isOpen_ball.measurableSet] with y hy
        change P.frame (mfderiv T.I 𝓘(ℝ, T.E) (extChartAt T.I b) (s₂.map.outward true y) (f y)) i =
          P.frame (mfderiv T.I 𝓘(ℝ, T.E) (extChartAt T.I b) (s₁.map.outward true y) (f y)) i
        rw [hu y (hcl (subset_closure hy)).1]
    · intro b
      refine ⟨fun _ _ _ => 0, fun i ab _ => ⟨?_, fun _ => rfl, aestronglyMeasurable_const⟩,
        by simp only [floerTailJetPow, zero_pow (by norm_num : 2 ≠ 0), zero_mul, ENNReal.ofReal_zero,
          lintegral_zero, Finset.sum_const_zero, ENNReal.zero_lt_top]⟩
      have h0 : (fun y => x₂.raw.tubeExpr b (c₂'.tube b) f y i) =ᵐ[volume.restrict (endStrip c₂'.cut)] fun _ => (0 : ℝ) := by
        filter_upwards [ae_restrict_mem (isOpen_endStrip' c₂'.cut).measurableSet] with y hy
        have hyB : B ≤ |(reflectAt b y) 1| := by
          have h1 : B' ≤ y 1 := ((le_max_right _ _).trans hM).trans (show c₂'.cut < y 1 from hy).le
          cases b with
          | true =>
            have hr : (reflectAt true y) 1 = y 1 := rfl
            rw [hr, abs_of_nonneg (by linarith)]; linarith
          | false =>
            have hr : (reflectAt false y) 1 = -(y 1) := by simp [reflectAt, planeDir]; ring
            rw [hr, abs_neg, abs_of_nonneg (by linarith)]; linarith
        simp only [FloerCylinderInput.tubeExpr, hsupp _ hyB, map_zero, Pi.zero_apply]; rfl
      refine (chartWeakDerivWord_congr _ _ h0 _).2 ?_
      change chartWeakDerivWord (endStrip c₂'.cut) (chartDirectionWord ab) (fun _ => 0) (fun _ => 0)
      induction (chartDirectionWord ab) with
      | nil => exact EventuallyEq.rfl
      | cons _ _ ih =>
        exact ⟨fun _ => 0, ih,
          fun _ _ => ⟨endStrip c₂'.cut, self_mem_nhdsWithin, integrableOn_zero⟩,
          fun _ _ => ⟨endStrip c₂'.cut, self_mem_nhdsWithin, integrableOn_zero⟩,
          fun _ _ => by simp⟩
  let M : ℝ := max c₂.cut B'
  have hM0 : 0 ≤ M := le_trans c₂.zero_le_cut (le_max_left _ _)
  let K : Set PlaneCoord := {y : PlaneCoord | 0 ≤ y 0 ∧ y 0 ≤ 1 ∧ |y 1| ≤ M}
  have hKc : IsCompact K := by
    let e : PlaneCoord ≃L[ℝ] (ℝ × ℝ) :=
      { toFun := fun y => (y 0, y 1)
        invFun := fun z => z.1 • planeDir 0 + z.2 • planeDir 1
        left_inv := fun y => by ext i; fin_cases i <;> simp [planeDir]
        right_inv := fun z => by ext <;> simp [planeDir]
        map_add' := fun _ _ => rfl
        map_smul' := fun _ _ => rfl
        continuous_toFun := (EuclideanSpace.proj (0 : Fin 2)).continuous.prod_mk
          (EuclideanSpace.proj (1 : Fin 2)).continuous
        continuous_invFun := (continuous_fst.smul continuous_const).add (continuous_snd.smul continuous_const) }
    have hKeq : K = e.symm '' (Set.Icc (0 : ℝ) 1 ×ˢ Set.Icc (-M) M) := by
      ext y; constructor
      · intro hy; exact ⟨(y 0, y 1), ⟨⟨hy.1, hy.2.1⟩, abs_le.mp hy.2.2⟩, e.left_inv y⟩
      · rintro ⟨z, ⟨⟨h0, h1⟩, h2, h3⟩, rfl⟩
        have hz0 : (e.symm z) 0 = z.1 := by change (z.1 • planeDir 0 + z.2 • planeDir 1) 0 = z.1; simp [planeDir]
        have hz1 : (e.symm z) 1 = z.2 := by change (z.1 • planeDir 0 + z.2 • planeDir 1) 1 = z.2; simp [planeDir]
        exact ⟨by linarith, by linarith, abs_le.mpr ⟨by linarith, by linarith⟩⟩
    rw [hKeq]; exact (isCompact_Icc.prod isCompact_Icc).image e.symm.continuous
  open ImplicitAtlas.Impl.Full.XP.Completion.FredholmAnalysis.HoferLocal.PathIndependence.UnitaryLoop.UnitaryReplacement.SameStage in
  have hcov := hKc.elim_finite_subcover (fun y : PlaneCoord => (canonicalPatch x₂ y).1.region)
    (fun y => (canonicalPatch x₂ y).1.isOpen_region)
    (fun y _ => Set.mem_iUnion.mpr ⟨y, (canonicalPatch x₂ y).2⟩)
  let t := Classical.choose hcov
  have ht := Classical.choose_spec hcov
  let eqv := t.equivFin
  let c₂' : FloerNormChoice x₂.raw :=
    { cut := M
      zero_le_cut := hM0
      tube := c₂.tube
      inTube := fun b y hy => c₂.inTube b y ((le_max_left _ _).trans hy)
      m := t.card
      patch := fun j => (ImplicitAtlas.Impl.Full.XP.Completion.FredholmAnalysis.HoferLocal.PathIndependence.UnitaryLoop.UnitaryReplacement.SameStage.canonicalPatch x₂ (eqv.symm j).1).1
      covers := fun y hy => by
        obtain ⟨a, ha, hmem⟩ := Set.mem_iUnion₂.1 (ht hy)
        refine Set.mem_iUnion.2 ⟨eqv ⟨a, ha⟩, ?_⟩
        have heq : (eqv.symm (eqv ⟨a, ha⟩)).1 = a := congrArg Subtype.val (eqv.symm_apply_apply ⟨a, ha⟩)
        dsimp only; rw [heq]; exact hmem }
  exact alongSet_change c₂' c₂ m hm hmk (hmem_M c₂' le_rfl)

/-- Transfer an exterior-supported section (`f y = 0` for `|y 1| ≤ B`) between two `FloerStage`s
with the SAME ends `(p, r)` whose maps agree for `B' < |y 1|` (with `0 ≤ B' < B`). -/
theorem alongSet_transfer_exterior {T : FloerTarget} {p r : FloerEnd T} {k : ℕ} {δ : ℝ}
    {R₁ R₂ : ℕ} {s₁ : FloerStage T p r k δ R₁} {s₂ : FloerStage T p r k δ R₂}
    (c₁ : FloerNormChoice s₁.includeData.1.raw) (c₂ : FloerNormChoice s₂.includeData.1.raw)
    {m : ℕ} (hm : 4 ≤ m) (hmk : m ≤ k)
    {B' B : ℝ} (hB' : 0 ≤ B') (hB'B : B' < B)
    (hu : ∀ y : PlaneCoord, B' < |y 1| → s₂.map.outward true y = s₁.map.outward true y)
    {f : PlaneCoord → T.E} (hf : f ∈ (alongCarrier (x := s₁.includeData.1) c₁ m hm hmk).sub)
    (hsupp : ∀ y : PlaneCoord, |y 1| ≤ B → f y = 0) :
    f ∈ (alongCarrier (x := s₂.includeData.1) c₂ m hm hmk).sub := by
  letI := T.σ.manifold
  let x₁ := s₁.includeData.1
  let x₂ := s₂.includeData.1
  let M : ℝ := max (max c₁.cut c₂.cut) (B + 1)
  have hM0 : 0 ≤ M := le_trans c₁.zero_le_cut ((le_max_left _ _).trans (le_max_left _ _))
  have hM_c1 : c₁.cut ≤ M := (le_max_left _ _).trans (le_max_left _ _)
  have hM_B : B + 1 ≤ M := le_max_right _ _
  have hu_out : ∀ (b : Bool) (y : PlaneCoord), B < y 1 → s₂.map.outward b y = s₁.map.outward b y := by
    intro b y hy
    cases b with
    | true => exact hu y (by rw [abs_of_pos (by linarith)]; linarith)
    | false =>
      have h1 := hu !₂[y 0, -(y 1)] (by
        change B' < |-(y 1)|; rw [abs_neg, abs_of_pos (by linarith)]; linarith)
      simpa only [FloerCylinderMap.outward, Bool.false_eq_true, ↓reduceIte,
        Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons] using h1
  let K : Set PlaneCoord := {y : PlaneCoord | 0 ≤ y 0 ∧ y 0 ≤ 1 ∧ |y 1| ≤ M}
  have hKc : IsCompact K := by
    let e : PlaneCoord ≃L[ℝ] (ℝ × ℝ) :=
      { toFun := fun y => (y 0, y 1)
        invFun := fun z => z.1 • planeDir 0 + z.2 • planeDir 1
        left_inv := fun y => by ext i; fin_cases i <;> simp [planeDir]
        right_inv := fun z => by ext <;> simp [planeDir]
        map_add' := fun _ _ => rfl
        map_smul' := fun _ _ => rfl
        continuous_toFun := (EuclideanSpace.proj (0 : Fin 2)).continuous.prod_mk
          (EuclideanSpace.proj (1 : Fin 2)).continuous
        continuous_invFun := (continuous_fst.smul continuous_const).add (continuous_snd.smul continuous_const) }
    have hKeq : K = e.symm '' (Set.Icc (0 : ℝ) 1 ×ˢ Set.Icc (-M) M) := by
      ext y; constructor
      · intro hy; exact ⟨(y 0, y 1), ⟨⟨hy.1, hy.2.1⟩, abs_le.mp hy.2.2⟩, e.left_inv y⟩
      · rintro ⟨z, ⟨⟨h0, h1⟩, h2, h3⟩, rfl⟩
        have hz0 : (e.symm z) 0 = z.1 := by change (z.1 • planeDir 0 + z.2 • planeDir 1) 0 = z.1; simp [planeDir]
        have hz1 : (e.symm z) 1 = z.2 := by change (z.1 • planeDir 0 + z.2 • planeDir 1) 1 = z.2; simp [planeDir]
        exact ⟨by linarith, by linarith, abs_le.mpr ⟨by linarith, by linarith⟩⟩
    rw [hKeq]; exact (isCompact_Icc.prod isCompact_Icc).image e.symm.continuous
  open ImplicitAtlas.Impl.Full.XP.Completion.FredholmAnalysis.HoferLocal.PathIndependence.UnitaryLoop.UnitaryReplacement.SameStage in
  have hcov := hKc.elim_finite_subcover (fun y : PlaneCoord => (canonicalPatch x₂ y).1.region)
    (fun y => (canonicalPatch x₂ y).1.isOpen_region)
    (fun y _ => Set.mem_iUnion.mpr ⟨y, (canonicalPatch x₂ y).2⟩)
  let t := Classical.choose hcov
  have ht := Classical.choose_spec hcov
  let eqv := t.equivFin
  let c₂' : FloerNormChoice x₂.raw :=
    { cut := M
      zero_le_cut := hM0
      tube := c₁.tube
      inTube := fun b y hy => by
        change s₂.map.outward b y ∈ (c₁.tube b).image (y 0 : FloerTime)
        rw [hu_out b y (by linarith)]
        exact c₁.inTube b y (hM_c1.trans hy)
      m := t.card
      patch := fun j => (ImplicitAtlas.Impl.Full.XP.Completion.FredholmAnalysis.HoferLocal.PathIndependence.UnitaryLoop.UnitaryReplacement.SameStage.canonicalPatch x₂ (eqv.symm j).1).1
      covers := fun y hy => by
        obtain ⟨a, ha, hmem⟩ := Set.mem_iUnion₂.1 (ht hy)
        refine Set.mem_iUnion.2 ⟨eqv ⟨a, ha⟩, ?_⟩
        have heq : (eqv.symm (eqv ⟨a, ha⟩)).1 = a := congrArg Subtype.val (eqv.symm_apply_apply ⟨a, ha⟩)
        dsimp only; rw [heq]; exact hmem }
  have hmem_c2' : f ∈ (alongCarrier (x := x₂) c₂' m hm hmk).sub := by
    refine ⟨hf.1, ?_, ?_⟩
    · intro P i
      refine isChartSobolev_of_compact_local P.isOpen_region P.isCompact_closure fun y₀ hy₀ => ?_
      by_cases hyB : |y₀ 1| < B
      · have hO : IsOpen {y : PlaneCoord | |y 1| < B} :=
          isOpen_lt (EuclideanSpace.proj (1 : Fin 2) : PlaneCoord →L[ℝ] ℝ).continuous.abs continuous_const
        obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.1 hO y₀ hyB
        refine ⟨ball y₀ r, isOpen_ball, mem_ball_self hr, ?_⟩
        obtain ⟨G, hG⟩ := isChartSobolevVec_zero (ι := Fin P.dim) (ball y₀ r) m i
        refine ⟨G, fun ab hab => ⟨(chartWeakDerivWord_congr _ _ ?_ _).2 (hG ab hab).1, (hG ab hab).2⟩⟩
        filter_upwards [ae_restrict_mem isOpen_ball.measurableSet] with y hy
        simp only [FloerPatch.expr, hsupp y (show |y 1| < B from hball hy).le, map_zero, Pi.zero_apply]
      · have hgt : B' < |y₀ 1| := lt_of_lt_of_le hB'B (not_lt.1 hyB)
        have hO : IsOpen {y : PlaneCoord | B' < |y 1|} :=
          isOpen_lt continuous_const (EuclideanSpace.proj (1 : Fin 2) : PlaneCoord →L[ℝ] ℝ).continuous.abs
        let b : T.M := P.base
        have hO_src : IsOpen {y : PlaneCoord | s₂.map.outward true y ∈ (extChartAt T.I b).source} :=
          (isOpen_extChartAt_source (I := T.I) b).preimage
            (ImplicitAtlas.Impl.Full.XP.TerminalAnalysis.RecoveredFredholm.FloerConnectionSection.Norm.continuous_liftMap
              (⟨T, p, r, s₂.path, s₂.map, k, δ, s₂.small⟩ : FloerCylinderInput))
        have hO2 : IsOpen ({y : PlaneCoord | B' < |y 1|} ∩
            {y : PlaneCoord | s₂.map.outward true y ∈ (extChartAt T.I b).source}) :=
          hO.inter hO_src
        obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.1 hO2 y₀ ⟨hgt, P.inPatch hy₀⟩
        let B₀ : Set PlaneCoord := ball y₀ (r / 2)
        have hcl : closure B₀ ⊆ {y : PlaneCoord | B' < |y 1|} ∩
            {y : PlaneCoord | s₂.map.outward true y ∈ (extChartAt T.I b).source} := fun y hy => by
          rw [closure_ball y₀ (by positivity)] at hy
          exact hball (mem_ball.2 ((mem_closedBall.1 hy).trans_lt (by linarith)))
        let P₁ : FloerPatch x₁.raw :=
          { base := b
            dim := P.dim
            frame := P.frame
            region := B₀
            isOpen_region := isOpen_ball
            isCompact_closure := by rw [closure_ball y₀ (by positivity)]; exact isCompact_closedBall _ _
            inPatch := fun y hy => by
              change s₁.map.outward true y ∈ (extChartAt T.I b).source
              rw [← hu y (hcl hy).1]; exact (hcl hy).2 }
        obtain ⟨G, hG⟩ := hf.2.1 P₁ i
        refine ⟨B₀, isOpen_ball, mem_ball_self (by positivity), G, fun ab hab =>
          ⟨(chartWeakDerivWord_congr _ _ ?_ _).2 (hG ab hab).1, (hG ab hab).2⟩⟩
        filter_upwards [ae_restrict_mem isOpen_ball.measurableSet] with y hy
        change P.frame (mfderiv T.I 𝓘(ℝ, T.E) (extChartAt T.I b) (s₂.map.outward true y) (f y)) i =
          P.frame (mfderiv T.I 𝓘(ℝ, T.E) (extChartAt T.I b) (s₁.map.outward true y) (f y)) i
        rw [hu y (hcl (subset_closure hy)).1]
    · intro b
      obtain ⟨G, hG, hlt⟩ := hf.2.2 b
      have hsub_s : endStrip M ⊆ endStrip c₁.cut := fun y hy => lt_of_le_of_lt hM_c1 hy
      have hsub_p : endPeriod M ⊆ endPeriod c₁.cut := fun y hy => ⟨hy.1, hy.2.1, hM_c1.trans hy.2.2⟩
      refine ⟨G, fun i ab hab => ?_, lt_of_le_of_lt (Finset.sum_le_sum fun _ _ => Finset.sum_le_sum fun _ _ => lintegral_mono_set hsub_p) hlt⟩
      have hres := ImplicitAtlas.Impl.Full.XP.TerminalAnalysis.RecoveredFredholm.Elliptic.Local.Regularity.Bootstrap.word_restrict
        (isOpen_endStrip' M) (isOpen_endStrip' c₁.cut) hsub_s _ _ _ (hG i ab hab).1
      refine ⟨(chartWeakDerivWord_congr _ _ ?_ _).2 hres, (hG i ab hab).2.1,
        (hG i ab hab).2.2.mono_measure (Measure.restrict_mono hsub_s le_rfl)⟩
      filter_upwards [ae_restrict_mem (isOpen_endStrip' M).measurableSet] with y hy
      show x₂.raw.tubeExpr b (c₂'.tube b) f y i = x₁.raw.tubeExpr b (c₁.tube b) f y i
      dsimp only [FloerCylinderInput.tubeExpr, x₁, x₂, FloerStage.includeData, c₂']
      rw [hu_out b y (by linarith [show M < y 1 from hy])]
  exact alongSet_change c₂' c₂ m hm hmk hmem_c2'

end AlongTransfer

end ImplicitAtlas.Impl.Full.XP.Completion.FredholmAnalysis.HoferGluing.ChoiceIndep.Tube.Ctrl.Anal

end
