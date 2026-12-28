import ImplicitAtlas.Specs.Full.EL.FloerDerivative
import ImplicitAtlas.Specs.Full.XP.HoferLocalUnitaryReplacement
import ImplicitAtlas.Impl.Full.EL.SobolevChartCalculus.Locality.Basic
import ImplicitAtlas.Impl.Full.EL.SobolevChartCalculus.AE
import ImplicitAtlas.Impl.Full.EL.SobolevSectionsBanach.Algebra
import ImplicitAtlas.Impl.Full.XP.TerminalAnalysis.RecoveredFredholm.FloerEndMap.Topology.Diff
import ImplicitAtlas.Impl.Full.XP.TerminalAnalysis.RecoveredFredholm.FloerConnectionSection.Model.Multiplier.Basic
import ImplicitAtlas.Impl.Full.XP.TerminalAnalysis.RecoveredFredholm.FloerConnectionSection.Model.Bound.Compact.Cover
import ImplicitAtlas.Impl.Full.XP.TerminalAnalysis.RecoveredFredholm.FloerConnectionSection.Connection.Corrected.JSmooth.Basic
import ImplicitAtlas.Impl.Full.XP.Completion.FredholmAnalysis.SectionExp.Mult.Basic
import ImplicitAtlas.Impl.Full.XP.Completion.FredholmAnalysis.HoferLocal.PathIndependence.UnitaryLoop.UnitaryReplacement.SameStage.Stabilization
import ImplicitAtlas.Impl.Full.XP.Completion.FredholmAnalysis.HoferLocal.PathIndependence.UnitaryLoop.UnitaryReplacement.SameStage.EllipticBootstrapCore

/-!
# Local `W^{k-1,2}` continuity of target fibre comparisons via elliptic bootstrapping

Given a `SameStageComparison t₁ t₂ F₁ F₂` with equal stages `(F₁.stage s).path = (F₂.stage s).path`,
`(F₁.stage s).map = (F₂.stage s).map` and fixed `s₀ ∈ [0, 1]`, we prove that on every
`FloerPatch P` of `(F₁.stage s₀).includeData.1.raw`, the re-centered target fibre comparison
`C.bAt s₀ s` converges to `id` in `W^{k-1,2}(P.region)` as `s → s₀`.

Proof outline:
1. `W^{m,2}` (`m ≥ 4`) matrix multiplication and matrix inversion continuity on relatively compact
   subdomains (`matrix_mul_tendsto`, `matrix_inv_tendsto`), via `SectionExp.Mult.product_local` and
   `FloerEndMap.Topo.compositionDiffBound`.
2. Smooth `1`-periodic bump test sections in `F₁.Ws s₀` matching `e_j`, `(y 0 - y₀ 0) e_j`,
   `(y 1 - y₀ 1) e_j` on `ball y₀ (2r)` (`exists_local_test_sections`).
3. Local `W^{k,2}` linear-combination Leibniz rule for `FloerWeakEquation`
   (`floerWeakEquation_local_leibniz`).
4. Extraction of the symbol identity `R₂(s) = b_P(s) R₁(s) u_s` and the elliptic PDE for
   `u_s = a_P(s)⁻¹`, bootstrapped via `nonlinear_elliptic_bootstrap` to get `b_P(s) → I` in
   `W^{k-1,2}` on a small ball around each `y₀ ∈ closure P.region` (`bAt_ball_tendsto`).
5. Compact covering of `closure P.region` and `SobolevChartCalculus.finiteCover` to conclude
   `bAt_patch_tendsto`.
-/

noncomputable section

namespace ImplicitAtlas.Impl.Full.XP.Completion.FredholmAnalysis.HoferLocal.PathIndependence.UnitaryLoop.UnitaryReplacement.SameStage

open MeasureTheory Filter Metric Set Topology
open scoped ENNReal ContDiff Manifold

set_option synthInstance.maxHeartbeats 100000
set_option maxHeartbeats 800000

open ImplicitAtlas.Full.EL ImplicitAtlas.Full.EL.FamilyDet ImplicitAtlas.Full.AN
open ImplicitAtlas.Full.EL.Impl.SobolevChartCalculus
open ImplicitAtlas.Full.EL.Impl.SobolevChartBanach
open ImplicitAtlas.Full.EL.Impl.SobolevSectionsBanach.Algebra
open ImplicitAtlas.Impl.Full.XP.TerminalAnalysis.RecoveredFredholm.LocalChart.Representative
  (representativeEmbedding)
open ImplicitAtlas.Impl.Full.XP.TerminalAnalysis.RecoveredFredholm.FloerEndMap
open ImplicitAtlas.Impl.Full.XP.TerminalAnalysis.RecoveredFredholm.FloerConnectionSection.Model
open ImplicitAtlas.Impl.Full.XP.Completion.FredholmAnalysis.SectionExp.Mult (product_local)
open ImplicitAtlas.Impl.Full.XP.Completion.FredholmAnalysis.HoferLocal.Coherence
open ImplicitAtlas.Impl.Full.XP.Completion.FredholmAnalysis.FloerLinearization
open ImplicitAtlas.Impl.Full.XP.Completion.FredholmAnalysis.FloerModels
open ImplicitAtlas.Impl.Full.XP.Completion.FredholmAnalysis.FloerLinearization.Continuity.Norms.Mult
  (entries)

attribute [local instance] FloerDataFamily.normedWs FloerDataFamily.spaceWs
  FloerDataFamily.normedYs FloerDataFamily.spaceYs

/-! ### Section 1: `W^{m,2}` matrix multiplication and inversion continuity -/

section MatrixSobolev

private theorem two_exp_eb : IsSobolevExponent (2 : ℝ≥0∞) := ⟨by norm_num, by norm_num⟩

private theorem ptwise_cond_zero {m : ℕ} (hm : 4 ≤ m) :
    ChartSobolevPointwiseCondition m 0 2 := by
  unfold ChartSobolevPointwiseCondition
  rw [show (2 : ℝ≥0∞).toReal = 2 by norm_num]
  have hm' : (4 : ℝ) ≤ m := by exact_mod_cast hm
  norm_num; linarith

private theorem sobolev_norm_const {U : Set PlaneCoord} (hU : IsOpen U) (hfin : volume U ≠ ⊤)
    (m : ℕ) (c : ℝ) : IsChartSobolev U m 2 (fun _ => c) := by
  refine ⟨fun ab _ => if ab = (0, 0) then c else 0, fun ab hab => ?_⟩
  by_cases h0 : ab = (0, 0)
  · subst h0
    refine ⟨EventuallyEq.rfl, ?_⟩
    haveI : IsFiniteMeasure (volume.restrict U) := ⟨by rw [Measure.restrict_apply_univ]; exact hfin.lt_top⟩
    exact memℒp_const c
  · simp only [h0, ↓reduceIte]
    refine ⟨?_, Memℒp.zero⟩
    -- Any non-zero derivative of a constant function is `0`
    have hword : ∀ (w : List PlaneCoord), w ≠ [] →
        chartWeakDerivWord U w (fun _ => c) (fun _ => 0) := by
      intro w
      induction w with
      | nil => intro h; exact absurd rfl h
      | cons v w ih =>
        intro _
        cases w with
        | nil =>
          refine ⟨fun _ => c, EventuallyEq.rfl, ?_⟩
          have hcd : ContDiffOn ℝ (1 : ℕ) (fun _ : PlaneCoord => c) U := contDiffOn_const
          have hcl := ImplicitAtlas.Impl.Full.XP.TerminalAnalysis.RecoveredFredholm.Elliptic.Normalization.extClassical_weak
            (v := v) hU hcd
          simpa only [fderiv_const, ContinuousLinearMap.zero_apply] using hcl
        | cons v' w' =>
          refine ⟨fun _ => 0, ih (List.cons_ne_nil v' w'), ?_⟩
          have hcd : ContDiffOn ℝ (1 : ℕ) (fun _ : PlaneCoord => (0 : ℝ)) U := contDiffOn_const
          have hcl := ImplicitAtlas.Impl.Full.XP.TerminalAnalysis.RecoveredFredholm.Elliptic.Normalization.extClassical_weak
            (v := v) hU hcd
          simpa only [fderiv_const, ContinuousLinearMap.zero_apply] using hcl
    unfold chartWeakDerivMulti
    refine hword (chartDirectionWord ab) ?_
    intro hemp
    have hlen := congrArg List.length hemp
    simp only [chartDirectionWord, List.length_append, List.length_replicate, List.length_nil] at hlen
    exact h0 (Prod.ext (by omega) (by omega))

private theorem chartSobolev_add (U : Set PlaneCoord) (hU : IsOpen U) (m : ℕ) (p : ℝ≥0∞)
    (hp : IsSobolevExponent p) (f g : PlaneCoord → ℝ)
    (hf : IsChartSobolev U m p f) (hg : IsChartSobolev U m p g) :
    IsChartSobolev U m p (fun y => f y + g y) := by
  obtain ⟨F, hF⟩ := hf
  obtain ⟨G, hG⟩ := hg
  exact ⟨fun ab y => F ab y + G ab y, addJet U hU m p hp f g F G hF hG⟩

private theorem chartSobolev_smul (U : Set PlaneCoord) (_hU : IsOpen U) (m : ℕ) (p : ℝ≥0∞)
    (_hp : IsSobolevExponent p) (c : ℝ) (f : PlaneCoord → ℝ)
    (hf : IsChartSobolev U m p f) :
    IsChartSobolev U m p (fun y => c * f y) := by
  obtain ⟨F, hF⟩ := hf
  exact ⟨fun ab y => c * F ab y, smulJet U m p c f F hF⟩

private theorem chartSobolevNorm_add_le (U : Set PlaneCoord) (hU : IsOpen U) (m : ℕ) (p : ℝ≥0∞)
    (hp : IsSobolevExponent p) (f g : PlaneCoord → ℝ)
    (hf : IsChartSobolev U m p f) (hg : IsChartSobolev U m p g) :
    chartSobolevNorm U m p (fun y => f y + g y) ≤
      chartSobolevNorm U m p f + chartSobolevNorm U m p g := by
  obtain ⟨F, hF⟩ := hf
  obtain ⟨G, hG⟩ := hg
  have hFG := addJet U hU m p hp f g F G hF hG
  unfold chartSobolevNorm chartSobolevENorm
  rw [weakJetNormAgreement_ae U hU m p _ _ hFG,
    weakJetNormAgreement_ae U hU m p _ _ hF,
    weakJetNormAgreement_ae U hU m p _ _ hG]
  exact jetNormAdd U hU m p hp F G (fun ab hab => (hF ab hab).2) (fun ab hab => (hG ab hab).2)

private theorem chartSobolevNorm_smul (U : Set PlaneCoord) (hU : IsOpen U) (m : ℕ) (p : ℝ≥0∞)
    (hp : IsSobolevExponent p) (c : ℝ) (f : PlaneCoord → ℝ)
    (hf : IsChartSobolev U m p f) :
    chartSobolevNorm U m p (fun y => c * f y) = |c| * chartSobolevNorm U m p f := by
  obtain ⟨F, hF⟩ := hf
  have hcF := smulJet U m p c f F hF
  unfold chartSobolevNorm chartSobolevENorm
  rw [weakJetNormAgreement_ae U hU m p _ _ hcF, weakJetNormAgreement_ae U hU m p _ _ hF]
  exact jetNormSmul U hU m p hp c F (fun ab hab => (hF ab hab).2)

private theorem sobolev_sub {U : Set PlaneCoord} (hU : IsOpen U) {m : ℕ}
    {f g : PlaneCoord → ℝ} (hf : IsChartSobolev U m 2 f) (hg : IsChartSobolev U m 2 g) :
    IsChartSobolev U m 2 (fun y => f y - g y) := by
  have hneg : IsChartSobolev U m 2 (fun y => -g y) := by
    simpa only [neg_one_mul] using chartSobolev_smul U hU m 2 two_exp_eb (-1) g hg
  simpa only [sub_eq_add_neg] using chartSobolev_add U hU m 2 two_exp_eb f (fun y => -g y) hf hneg

private theorem sobolev_norm_sub_le {U : Set PlaneCoord} (hU : IsOpen U) {m : ℕ}
    {f g : PlaneCoord → ℝ} (hf : IsChartSobolev U m 2 f) (hg : IsChartSobolev U m 2 g) :
    chartSobolevNorm U m 2 (fun y => f y - g y) ≤
      chartSobolevNorm U m 2 f + chartSobolevNorm U m 2 g := by
  have hneg : IsChartSobolev U m 2 (fun y => -g y) := by
    simpa only [neg_one_mul] using chartSobolev_smul U hU m 2 two_exp_eb (-1) g hg
  have h1 := chartSobolevNorm_add_le U hU m 2 two_exp_eb f (fun y => -g y) hf hneg
  have h2 : chartSobolevNorm U m 2 (fun y => -g y) = chartSobolevNorm U m 2 g := by
    have := chartSobolevNorm_smul U hU m 2 two_exp_eb (-1) g hg
    simpa only [neg_one_mul, abs_neg, abs_one, one_mul] using this
  simpa only [sub_eq_add_neg, h2] using h1

/-- Matrix product continuity in `W^{m,2}` (`4 ≤ m`) from `U` to `V ⋐ U`. -/
theorem matrix_mul_tendsto {d m : ℕ} (hm : 4 ≤ m)
    {X : Type*} [TopologicalSpace X] {s₀ : X}
    {U V : Set PlaneCoord} (hU : IsOpen U) (hV : IsOpen V) (hVU : IsChartRelCompact V U)
    (A B : X → PlaneCoord → Matrix (Fin d) (Fin d) ℝ)
    (A₀ B₀ : PlaneCoord → Matrix (Fin d) (Fin d) ℝ)
    (hA_sob : ∀ s i j, IsChartSobolev U m 2 (fun y => A s y i j))
    (hB_sob : ∀ s i j, IsChartSobolev U m 2 (fun y => B s y i j))
    (hA₀_sob : ∀ i j, IsChartSobolev U m 2 (fun y => A₀ y i j))
    (hB₀_sob : ∀ i j, IsChartSobolev U m 2 (fun y => B₀ y i j))
    (hA_tend : ∀ i j, Tendsto (fun s => chartSobolevNorm U m 2 (fun y => A s y i j - A₀ y i j)) (𝓝 s₀) (𝓝 0))
    (hB_tend : ∀ i j, Tendsto (fun s => chartSobolevNorm U m 2 (fun y => B s y i j - B₀ y i j)) (𝓝 s₀) (𝓝 0)) :
    (∀ s i j, IsChartSobolev V m 2 (fun y => (A s y * B s y) i j)) ∧
    (∀ i j, IsChartSobolev V m 2 (fun y => (A₀ y * B₀ y) i j)) ∧
    (∀ i j, Tendsto (fun s => chartSobolevNorm V m 2
      (fun y => (A s y * B s y) i j - (A₀ y * B₀ y) i j)) (𝓝 s₀) (𝓝 0)) := by
  obtain ⟨C, hC, hprod⟩ := product_local hU hV hVU m 2 two_exp_eb (ptwise_cond_zero hm)
  have hAB_sob : ∀ (M N : PlaneCoord → Matrix (Fin d) (Fin d) ℝ),
      (∀ i j, IsChartSobolev U m 2 (fun y => M y i j)) →
      (∀ i j, IsChartSobolev U m 2 (fun y => N y i j)) →
      ∀ i j, IsChartSobolev V m 2 (fun y => (M y * N y) i j) := by
    intro M N hM hN i j
    simp only [Matrix.mul_apply]
    have hsum : ∀ (S : Finset (Fin d)), IsChartSobolev V m 2 (fun y => ∑ l ∈ S, M y i l * N y l j) := by
      intro S
      classical
      induction S using Finset.induction_on with
      | empty =>
        simp only [Finset.sum_empty]
        exact ⟨fun _ _ => 0, ImplicitAtlas.Full.EL.Impl.SobolevChartBanach.zeroJet V m 2⟩
      | @insert a S ha ih =>
        simp only [Finset.sum_insert ha]
        exact chartSobolev_add V hV m 2 two_exp_eb _ _ (hprod _ _ (hM i a) (hN a j)).1 ih
    exact hsum Finset.univ
  refine ⟨fun s => hAB_sob (A s) (B s) (hA_sob s) (hB_sob s), hAB_sob A₀ B₀ hA₀_sob hB₀_sob, ?_⟩
  intro i j
  -- Write `(A s * B s - A₀ * B₀) i j = ∑ l, (A s i l * (B s l j - B₀ l j) + (A s i l - A₀ i l) * B₀ l j)`
  have hsplit : ∀ s y, (A s y * B s y) i j - (A₀ y * B₀ y) i j =
      ∑ l : Fin d, (A s y i l * (B s y l j - B₀ y l j) + (A s y i l - A₀ y i l) * B₀ y l j) := by
    intro s y
    simp only [Matrix.mul_apply, ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun l _ => by ring
  have hsum_sob : ∀ (S : Finset (Fin d)) (f : Fin d → PlaneCoord → ℝ),
      (∀ l ∈ S, IsChartSobolev V m 2 (f l)) →
      IsChartSobolev V m 2 (fun y => ∑ l ∈ S, f l y) := by
    intro S f hf
    classical
    induction S using Finset.induction_on with
    | empty =>
      simp only [Finset.sum_empty]
      exact ⟨fun _ _ => 0, ImplicitAtlas.Full.EL.Impl.SobolevChartBanach.zeroJet V m 2⟩
    | @insert a S ha ih =>
      simp only [Finset.sum_insert ha]
      exact chartSobolev_add V hV m 2 two_exp_eb _ _
        (hf a (Finset.mem_insert_self a S)) (ih fun l hl => hf l (Finset.mem_insert_of_mem hl))
  have hnorm_sum_le : ∀ (S : Finset (Fin d)) (f : Fin d → PlaneCoord → ℝ),
      (∀ l ∈ S, IsChartSobolev V m 2 (f l)) →
      chartSobolevNorm V m 2 (fun y => ∑ l ∈ S, f l y) ≤ ∑ l ∈ S, chartSobolevNorm V m 2 (f l) := by
    intro S f hf
    classical
    induction S using Finset.induction_on with
    | empty =>
      simp only [Finset.sum_empty]
      have hz : chartSobolevNorm V m 2 (fun _ => (0 : ℝ)) = 0 := by
        have := chartSobolevNorm_smul V hV m 2 two_exp_eb 0 (fun _ => (0 : ℝ))
          ⟨fun _ _ => 0, ImplicitAtlas.Full.EL.Impl.SobolevChartBanach.zeroJet V m 2⟩
        simpa only [zero_mul, abs_zero] using this
      rw [hz]
    | @insert a S ha ih =>
      simp only [Finset.sum_insert ha]
      have hS_sob := hsum_sob S f fun l hl => hf l (Finset.mem_insert_of_mem hl)
      exact (chartSobolevNorm_add_le V hV m 2 two_exp_eb _ _ (hf a (Finset.mem_insert_self a S)) hS_sob).trans
        (add_le_add_left (ih fun l hl => hf l (Finset.mem_insert_of_mem hl)) _)
  have hA_le : ∀ s l, chartSobolevNorm U m 2 (fun y => A s y i l) ≤
      chartSobolevNorm U m 2 (fun y => A s y i l - A₀ y i l) + chartSobolevNorm U m 2 (fun y => A₀ y i l) := by
    intro s l
    have h1 := chartSobolevNorm_add_le U hU m 2 two_exp_eb
      (fun y => A s y i l - A₀ y i l) (fun y => A₀ y i l) (sobolev_sub hU (hA_sob s i l) (hA₀_sob i l)) (hA₀_sob i l)
    simpa only [sub_add_cancel] using h1
  have hle : ∀ s, chartSobolevNorm V m 2 (fun y => (A s y * B s y) i j - (A₀ y * B₀ y) i j) ≤
      ∑ l : Fin d,
        (C * (chartSobolevNorm U m 2 (fun y => A s y i l - A₀ y i l) +
              chartSobolevNorm U m 2 (fun y => A₀ y i l)) *
            chartSobolevNorm U m 2 (fun y => B s y l j - B₀ y l j) +
         C * chartSobolevNorm U m 2 (fun y => A s y i l - A₀ y i l) *
            chartSobolevNorm U m 2 (fun y => B₀ y l j)) := by
    intro s
    simp_rw [hsplit s]
    have hterm_sob : ∀ l : Fin d, IsChartSobolev V m 2
        (fun y => A s y i l * (B s y l j - B₀ y l j) + (A s y i l - A₀ y i l) * B₀ y l j) := fun l =>
      chartSobolev_add V hV m 2 two_exp_eb _ _
        (hprod _ _ (hA_sob s i l) (sobolev_sub hU (hB_sob s l j) (hB₀_sob l j))).1
        (hprod _ _ (sobolev_sub hU (hA_sob s i l) (hA₀_sob i l)) (hB₀_sob l j)).1
    refine (hnorm_sum_le Finset.univ _ fun l _ => hterm_sob l).trans (Finset.sum_le_sum fun l _ => ?_)
    have hp1 := hprod _ _ (hA_sob s i l) (sobolev_sub hU (hB_sob s l j) (hB₀_sob l j))
    have hp2 := hprod _ _ (sobolev_sub hU (hA_sob s i l) (hA₀_sob i l)) (hB₀_sob l j)
    refine (chartSobolevNorm_add_le V hV m 2 two_exp_eb _ _ hp1.1 hp2.1).trans (add_le_add ?_ hp2.2)
    exact hp1.2.trans (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left (hA_le s l) hC) ENNReal.toReal_nonneg)
  refine squeeze_zero (fun _ => ENNReal.toReal_nonneg) hle ?_
  have hterm_t : ∀ l : Fin d, Tendsto (fun s =>
      C * (chartSobolevNorm U m 2 (fun y => A s y i l - A₀ y i l) +
            chartSobolevNorm U m 2 (fun y => A₀ y i l)) *
          chartSobolevNorm U m 2 (fun y => B s y l j - B₀ y l j) +
       C * chartSobolevNorm U m 2 (fun y => A s y i l - A₀ y i l) *
          chartSobolevNorm U m 2 (fun y => B₀ y l j)) (𝓝 s₀) (𝓝 0) := fun l => by
    have h1 := ((tendsto_const_nhds (x := C)).mul
      ((hA_tend i l).add (tendsto_const_nhds (x := chartSobolevNorm U m 2 (fun y => A₀ y i l))))).mul (hB_tend l j)
    have h2 := ((tendsto_const_nhds (x := C)).mul (hA_tend i l)).mul
      (tendsto_const_nhds (x := chartSobolevNorm U m 2 (fun y => B₀ y l j)))
    simpa only [zero_add, mul_zero, zero_mul, add_zero] using h1.add h2
  have hsum : Tendsto (fun s => ∑ l : Fin d,
      (C * (chartSobolevNorm U m 2 (fun y => A s y i l - A₀ y i l) +
            chartSobolevNorm U m 2 (fun y => A₀ y i l)) *
          chartSobolevNorm U m 2 (fun y => B s y l j - B₀ y l j) +
       C * chartSobolevNorm U m 2 (fun y => A s y i l - A₀ y i l) *
          chartSobolevNorm U m 2 (fun y => B₀ y l j))) (𝓝 s₀) (𝓝 0) := by
    simpa only [Finset.sum_const_zero] using tendsto_finset_sum Finset.univ fun l _ => hterm_t l
  exact hsum

private theorem contDiff_finset_prod' {ι E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (S : Finset ι) (f : ι → E → ℝ) (hf : ∀ i ∈ S, ContDiff ℝ ∞ (f i)) :
    ContDiff ℝ ∞ (fun x => ∏ i ∈ S, f i x) := by
  classical
  induction S using Finset.induction_on with
  | empty => simpa only [Finset.prod_empty] using contDiff_const
  | @insert a S ha ih =>
    simpa only [Finset.prod_insert ha] using
      (hf a (Finset.mem_insert_self a S)).mul (ih fun i hi => hf i (Finset.mem_insert_of_mem hi))

/-- Smooth packing/unpacking between `Matrix (Fin d) (Fin d) ℝ` and `Fin (d * d) → ℝ`. -/
private def matPack {d : ℕ} (M : Matrix (Fin d) (Fin d) ℝ) : Fin (d * d) → ℝ :=
  fun p => M ((finProdFinEquiv.symm p).1) ((finProdFinEquiv.symm p).2)

private def matUnpack {d : ℕ} (v : Fin (d * d) → ℝ) : Matrix (Fin d) (Fin d) ℝ :=
  fun i j => v (finProdFinEquiv (i, j))

private theorem matUnpack_pack {d : ℕ} (M : Matrix (Fin d) (Fin d) ℝ) :
    matUnpack (matPack M) = M := by
  ext i j; simp [matUnpack, matPack]

private theorem matPack_unpack {d : ℕ} (v : Fin (d * d) → ℝ) :
    matPack (matUnpack v) = v := by
  funext p; dsimp only [matUnpack, matPack]; rw [Equiv.apply_symm_apply]

/-- Smoothness of `v ↦ matPack (matUnpack v)⁻¹` on the open set `{v | (matUnpack v).det ≠ 0}`. -/
private theorem contDiffOn_matInv (d : ℕ) :
    IsOpen {p : ℝ × (Fin (d * d) → ℝ) | (matUnpack p.2).det ≠ 0} ∧
    ContDiffOn ℝ ∞ (fun p : ℝ × (Fin (d * d) → ℝ) => matPack (matUnpack p.2)⁻¹)
      {p : ℝ × (Fin (d * d) → ℝ) | (matUnpack p.2).det ≠ 0} := by
  have hdet_smooth : ContDiff ℝ ∞ (fun v : Fin (d * d) → ℝ => (matUnpack v).det) := by
    have hform : (fun v : Fin (d * d) → ℝ => (matUnpack v).det) =
        fun v => ∑ σ : Equiv.Perm (Fin d), (Equiv.Perm.sign σ : ℝ) * ∏ i : Fin d, v (finProdFinEquiv (σ i, i)) := by
      funext v
      simp only [Matrix.det_apply, matUnpack, Units.smul_def, zsmul_eq_mul, Int.cast_id]
    rw [hform]
    refine ContDiff.sum fun σ _ => contDiff_const.mul (contDiff_finset_prod' Finset.univ _ fun i _ => ?_)
    exact contDiff_apply ℝ ℝ (finProdFinEquiv (σ i, i))
  have hadj_smooth : ∀ i j : Fin d, ContDiff ℝ ∞ (fun v : Fin (d * d) → ℝ => (matUnpack v).adjugate i j) := by
    intro i j
    have hform : (fun v : Fin (d * d) → ℝ => (matUnpack v).adjugate i j) =
        fun v => (Matrix.updateRow (matUnpack v) j (Pi.single i 1)).det := by
      funext v; rw [Matrix.adjugate_apply]
    rw [hform]
    have hdet2 : (fun v : Fin (d * d) → ℝ => (Matrix.updateRow (matUnpack v) j (Pi.single i 1)).det) =
        fun v => ∑ σ : Equiv.Perm (Fin d), (Equiv.Perm.sign σ : ℝ) *
          ∏ k : Fin d, if σ k = j then (Pi.single i (1 : ℝ) k) else v (finProdFinEquiv (σ k, k)) := by
      funext v
      simp only [Matrix.det_apply, Matrix.updateRow_apply, matUnpack, Units.smul_def, zsmul_eq_mul, Int.cast_id]
    rw [hdet2]
    refine ContDiff.sum fun σ _ => contDiff_const.mul (contDiff_finset_prod' Finset.univ _ fun k _ => ?_)
    by_cases h : σ k = j
    · simp only [h, ↓reduceIte]; exact contDiff_const
    · simp only [h, ↓reduceIte]; exact contDiff_apply ℝ ℝ (finProdFinEquiv (σ k, k))
  have hopen : IsOpen {p : ℝ × (Fin (d * d) → ℝ) | (matUnpack p.2).det ≠ 0} :=
    isOpen_ne.preimage (hdet_smooth.continuous.comp continuous_snd)
  refine ⟨hopen, ?_⟩
  rw [contDiffOn_pi]
  intro p
  have hentry : ∀ q : ℝ × (Fin (d * d) → ℝ),
      matPack (matUnpack q.2)⁻¹ p =
        ((matUnpack q.2).det)⁻¹ *
          (matUnpack q.2).adjugate (finProdFinEquiv.symm p).1 (finProdFinEquiv.symm p).2 := by
    intro q
    simp only [matPack, Matrix.inv_def, Matrix.smul_apply, smul_eq_mul, Ring.inverse_eq_inv']
  simp_rw [hentry]
  refine ((hdet_smooth.comp contDiff_snd).contDiffOn.inv fun q hq => hq).mul
    ((hadj_smooth _ _).comp contDiff_snd).contDiffOn

/-- Matrix inversion continuity near the identity in `W^{m,2}` (`4 ≤ m`) from `U` to `V ⋐ U`. -/
theorem matrix_inv_tendsto {d m : ℕ} (hm : 4 ≤ m)
    {X : Type*} [TopologicalSpace X] {s₀ : X}
    {U V : Set PlaneCoord} (hU : IsOpen U) (hV : IsOpen V) (hVU : IsChartRelCompact V U)
    (hU_fin : volume U ≠ ⊤)
    (A : X → PlaneCoord → Matrix (Fin d) (Fin d) ℝ)
    (hA_sob : ∀ s i j, IsChartSobolev U m 2 (fun y => A s y i j))
    (hA_tend : ∀ i j, Tendsto (fun s => chartSobolevNorm U m 2
      (fun y => A s y i j - (1 : Matrix (Fin d) (Fin d) ℝ) i j)) (𝓝 s₀) (𝓝 0)) :
    (∀ᶠ s in 𝓝 s₀, ∀ i j, IsChartSobolev V m 2 (fun y => (A s y)⁻¹ i j)) ∧
    (∀ i j, Tendsto (fun s => chartSobolevNorm V m 2
      (fun y => (A s y)⁻¹ i j - (1 : Matrix (Fin d) (Fin d) ℝ) i j)) (𝓝 s₀) (𝓝 0)) := by
  -- Shrink `U` slightly to `U0` (`V ⋐ U0 ⋐ U`) so `closure U0` is compact!
  obtain ⟨δ_t, hδ_t, hthick_sub⟩ := hVU.1.exists_cthickening_subset_open hU hVU.2
  set U0 : Set PlaneCoord := thickening (δ_t / 2) (closure V) with hU0def
  have hU0 : IsOpen U0 := isOpen_thickening
  have hU0c : IsCompact (closure U0) :=
    hVU.1.cthickening.of_isClosed_subset isClosed_closure (closure_thickening_subset_cthickening _ _)
  have hU0U : IsChartRelCompact U0 U :=
    ⟨hU0c, (closure_thickening_subset_cthickening _ _).trans
      ((cthickening_mono (by linarith) _).trans hthick_sub)⟩
  have hVU0 : IsChartRelCompact V U0 := ⟨hVU.1, self_subset_thickening (half_pos hδ_t) (closure V)⟩
  have hU0sub : U0 ⊆ U := subset_closure.trans hU0U.2
  have hVsubU0 : V ⊆ U0 := subset_closure.trans hVU0.2
  have hfinU0 : volume U0 ≠ ⊤ :=
    (lt_of_le_of_lt (measure_mono subset_closure) hU0c.measure_lt_top).ne
  have hfinV : volume V ≠ ⊤ :=
    (lt_of_le_of_lt (measure_mono subset_closure) hVU.1.measure_lt_top).ne
  -- Choose continuous representatives `A' s` of `A s` on `U` via `representativeEmbedding`!
  have hrep : ∀ s i j, ∃ F : PlaneCoord → ℝ, ContDiffOn ℝ (0 : ℕ) F U ∧
      (fun y => A s y i j) =ᵐ[volume.restrict U] F := fun s i j =>
    representativeEmbedding U hU m 0 2 two_exp_eb (ptwise_cond_zero hm) _ (hA_sob s i j)
  choose A' hA'_cd hA'_ae using hrep
  have hA'_cont : ∀ s, ContinuousOn (fun y => matPack (fun i j => A' s i j y)) U0 := fun s =>
    continuousOn_pi.mpr fun p => ((hA'_cd s _ _).continuousOn).mono hU0sub
  have hA'_ae_V : ∀ s, (fun y => A s y) =ᵐ[volume.restrict V] fun y i j => A' s i j y := by
    intro s
    have hall : ∀ᵐ y ∂(volume.restrict V), ∀ i j, A s y i j = A' s i j y :=
      ae_all_iff.mpr fun i => ae_all_iff.mpr fun j =>
        ae_restrict_of_ae_restrict_of_subset (hVsubU0.trans hU0sub) (hA'_ae s i j)
    filter_upwards [hall] with y hy
    ext i j; exact hy i j
  -- Apply `FloerEndMap.Topo.compositionDiffBound` to `Φ(t, v) = matPack (matUnpack v)⁻¹`!
  obtain ⟨hWopen, hΦsmooth⟩ := contDiffOn_matInv d
  let Wset : Set (ℝ × (Fin (d * d) → ℝ)) := {p | (matUnpack p.2).det ≠ 0}
  let Kset : Set (ℝ × (Fin (d * d) → ℝ)) :=
    ((fun y : PlaneCoord => y 0) '' closure U0) ×ˢ {matPack (1 : Matrix (Fin d) (Fin d) ℝ)}
  have hKcompact : IsCompact Kset :=
    (hU0c.image (EuclideanSpace.proj (0 : Fin 2)).continuous).prod isCompact_singleton
  have hKsub : Kset ⊆ Wset := by
    rintro ⟨t, v⟩ ⟨_, hv⟩
    rw [Set.mem_singleton_iff] at hv
    dsimp only at hv
    rw [hv]
    simp [Wset, matUnpack_pack]
  have h1_sob_U0 : ∀ p : Fin (d * d), IsChartSobolev U0 m 2 (fun _ => matPack (1 : Matrix (Fin d) (Fin d) ℝ) p) :=
    fun p => sobolev_norm_const hU0 hfinU0 m _
  let R : ℝ≥0∞ := ∑ p : Fin (d * d), chartSobolevENorm U0 m 2 (fun _ => matPack (1 : Matrix (Fin d) (Fin d) ℝ) p)
  have hR : R ≠ ⊤ := ENNReal.sum_ne_top.mpr fun p _ =>
    (aeInvariant U0 hU0 m 2 two_exp_eb _ _ EventuallyEq.rfl (h1_sob_U0 p)).2.1
  obtain ⟨η, hη, C, hCne, hdiff⟩ :=
    Topo.compositionDiffBound (d * d) (d * d) m hm U0 V hU0 hV hVU0 Wset Kset hWopen hKcompact hKsub
      (fun p => matPack (matUnpack p.2)⁻¹) hΦsmooth R hR
  -- Show `∑ p, chartSobolevENorm U0 m 2 (A' s p - I p) → 0`
  have hdiff_U0_enorm : ∀ p : Fin (d * d),
      Tendsto (fun s => chartSobolevENorm U0 m 2
        (fun y => matPack (fun i j => A' s i j y) p - matPack (1 : Matrix (Fin d) (Fin d) ℝ) p))
        (𝓝 s₀) (𝓝 0) := by
    intro p
    let i := (finProdFinEquiv.symm p).1
    let j := (finProdFinEquiv.symm p).2
    have heq : ∀ s, chartSobolevENorm U0 m 2
        (fun y => matPack (fun a b => A' s a b y) p - matPack (1 : Matrix (Fin d) (Fin d) ℝ) p) =
        ENNReal.ofReal (chartSobolevNorm U0 m 2 (fun y => A s y i j - (1 : Matrix (Fin d) (Fin d) ℝ) i j)) := by
      intro s
      have hcongr : (fun y => matPack (fun a b => A' s a b y) p - matPack (1 : Matrix (Fin d) (Fin d) ℝ) p) =ᵐ[volume.restrict U0]
          fun y => A s y i j - (1 : Matrix (Fin d) (Fin d) ℝ) i j := by
        filter_upwards [ae_restrict_of_ae_restrict_of_subset hU0sub (hA'_ae s i j)] with y hy
        dsimp only [matPack, i, j]
        rw [hy]
      rw [Topo.enorm_congr hcongr]
      have hsob := sobolev_sub hU0 (isChartSobolevVec_restrict (ι := Unit) U U0 hU0 hU0sub m 2
        (f := fun y _ => A s y i j) (fun _ => hA_sob s i j) ())
        (sobolev_norm_const hU0 hfinU0 m ((1 : Matrix (Fin d) (Fin d) ℝ) i j))
      exact (ENNReal.ofReal_toReal (aeInvariant U0 hU0 m 2 two_exp_eb _ _ EventuallyEq.rfl hsob).2.1).symm
    simp_rw [heq]
    have hreal : Tendsto (fun s => chartSobolevNorm U0 m 2
        (fun y => A s y i j - (1 : Matrix (Fin d) (Fin d) ℝ) i j)) (𝓝 s₀) (𝓝 0) :=
      squeeze_zero (fun _ => ENNReal.toReal_nonneg)
        (fun s => chartSobolevNorm_restrict hU0sub (sobolev_sub hU (hA_sob s i j) (sobolev_norm_const hU hU_fin m _)))
        (hA_tend i j)
    simpa only [ENNReal.ofReal_zero] using (ENNReal.continuous_ofReal.tendsto 0).comp hreal
  have hsum_tend : Tendsto (fun s => ∑ p : Fin (d * d), chartSobolevENorm U0 m 2
      (fun y => matPack (fun i j => A' s i j y) p - matPack (1 : Matrix (Fin d) (Fin d) ℝ) p))
      (𝓝 s₀) (𝓝 0) := by
    simpa only [Finset.sum_const_zero] using tendsto_finset_sum Finset.univ fun p _ => hdiff_U0_enorm p
  have hsmall : ∀ᶠ s in 𝓝 s₀, ∑ p : Fin (d * d), chartSobolevENorm U0 m 2
      (fun y => matPack (fun i j => A' s i j y) p - matPack (1 : Matrix (Fin d) (Fin d) ℝ) p) ≤
      ENNReal.ofReal η :=
    (hsum_tend.eventually (Iio_mem_nhds (ENNReal.ofReal_pos.mpr hη))).mono fun _ h => h.le
  have hbound : ∀ᶠ s in 𝓝 s₀,
      ∑ p : Fin (d * d), chartSobolevENorm V m 2
        (fun y => (A s y)⁻¹ (finProdFinEquiv.symm p).1 (finProdFinEquiv.symm p).2 -
          (1 : Matrix (Fin d) (Fin d) ℝ) (finProdFinEquiv.symm p).1 (finProdFinEquiv.symm p).2) ≤
      C * ∑ p : Fin (d * d), chartSobolevENorm U0 m 2
        (fun y => matPack (fun i j => A' s i j y) p - matPack (1 : Matrix (Fin d) (Fin d) ℝ) p) := by
    filter_upwards [hsmall] with s hs
    have hcomp := hdiff (fun _ => matPack (1 : Matrix (Fin d) (Fin d) ℝ))
      (fun y => matPack (fun i j => A' s i j y))
      continuousOn_const (hA'_cont s)
      (fun y hy => ⟨⟨y, subset_closure hy, rfl⟩, Set.mem_singleton _⟩) le_rfl hs
    have hcongr : ∀ p : Fin (d * d),
        chartSobolevENorm V m 2
          (fun y => (A s y)⁻¹ (finProdFinEquiv.symm p).1 (finProdFinEquiv.symm p).2 -
            (1 : Matrix (Fin d) (Fin d) ℝ) (finProdFinEquiv.symm p).1 (finProdFinEquiv.symm p).2) =
        chartSobolevENorm V m 2
          (fun y => matPack (matUnpack (matPack (fun i j => A' s i j y)))⁻¹ p -
            matPack (matUnpack (matPack (1 : Matrix (Fin d) (Fin d) ℝ)))⁻¹ p) := by
      intro p
      refine Topo.enorm_congr ?_
      have hinv1 : (1 : Matrix (Fin d) (Fin d) ℝ)⁻¹ = 1 := Matrix.inv_eq_left_inv (Matrix.one_mul 1)
      filter_upwards [hA'_ae_V s] with y hy
      rw [matUnpack_pack, matUnpack_pack, hinv1, hy]
      rfl
    simp_rw [hcongr]
    exact hcomp
  constructor
  · filter_upwards [hbound, hsmall] with s hbd hs
    intro i j
    let p : Fin (d * d) := finProdFinEquiv (i, j)
    have hlt : chartSobolevENorm V m 2
        (fun y => (A s y)⁻¹ i j - (1 : Matrix (Fin d) (Fin d) ℝ) i j) ≠ ⊤ := by
      have hp_eq : (finProdFinEquiv.symm p).1 = i ∧ (finProdFinEquiv.symm p).2 = j := by
        simp [p]
      have hle1 : chartSobolevENorm V m 2
          (fun y => (A s y)⁻¹ i j - (1 : Matrix (Fin d) (Fin d) ℝ) i j) ≤
          ∑ q : Fin (d * d), chartSobolevENorm V m 2
            (fun y => (A s y)⁻¹ (finProdFinEquiv.symm q).1 (finProdFinEquiv.symm q).2 -
              (1 : Matrix (Fin d) (Fin d) ℝ) (finProdFinEquiv.symm q).1 (finProdFinEquiv.symm q).2) := by
        have hsing := Finset.single_le_sum (f := fun q : Fin (d * d) => chartSobolevENorm V m 2
            (fun y => (A s y)⁻¹ (finProdFinEquiv.symm q).1 (finProdFinEquiv.symm q).2 -
              (1 : Matrix (Fin d) (Fin d) ℝ) (finProdFinEquiv.symm q).1 (finProdFinEquiv.symm q).2))
          (fun _ _ => zero_le _) (Finset.mem_univ p)
        refine le_trans (le_of_eq ?_) hsing
        congr 1; funext y; rw [hp_eq.1, hp_eq.2]
      exact ne_top_of_le_ne_top (ENNReal.mul_ne_top hCne ENNReal.ofReal_ne_top)
        (hle1.trans (hbd.trans (mul_le_mul_left' hs C)))
    have hdiff_sob := Topo.exists_jet hlt
    have hadd := chartSobolev_add V hV m 2 two_exp_eb
      (fun y => (A s y)⁻¹ i j - (1 : Matrix (Fin d) (Fin d) ℝ) i j)
      (fun _ => (1 : Matrix (Fin d) (Fin d) ℝ) i j)
      hdiff_sob (sobolev_norm_const hV hfinV m _)
    simpa only [sub_add_cancel] using hadd
  · intro i j
    let p : Fin (d * d) := finProdFinEquiv (i, j)
    have hRHS_tend : Tendsto (fun s =>
        (C * ∑ q : Fin (d * d), chartSobolevENorm U0 m 2
          (fun y => matPack (fun a b => A' s a b y) q - matPack (1 : Matrix (Fin d) (Fin d) ℝ) q)).toReal)
        (𝓝 s₀) (𝓝 0) := by
      have h1 : Tendsto (fun s => C * ∑ q : Fin (d * d), chartSobolevENorm U0 m 2
          (fun y => matPack (fun a b => A' s a b y) q - matPack (1 : Matrix (Fin d) (Fin d) ℝ) q))
          (𝓝 s₀) (𝓝 0) := by
        simpa only [mul_zero] using ENNReal.Tendsto.const_mul hsum_tend (Or.inr hCne)
      simpa only [ENNReal.zero_toReal] using (ENNReal.continuousAt_toReal ENNReal.zero_ne_top).tendsto.comp h1
    refine squeeze_zero' (Eventually.of_forall fun _ => ENNReal.toReal_nonneg) ?_ hRHS_tend
    filter_upwards [hbound, hsmall] with s hbd hs
    have hp_eq : (finProdFinEquiv.symm p).1 = i ∧ (finProdFinEquiv.symm p).2 = j := by simp [p]
    have hle1 : chartSobolevENorm V m 2
        (fun y => (A s y)⁻¹ i j - (1 : Matrix (Fin d) (Fin d) ℝ) i j) ≤
        C * ∑ q : Fin (d * d), chartSobolevENorm U0 m 2
          (fun y => matPack (fun a b => A' s a b y) q - matPack (1 : Matrix (Fin d) (Fin d) ℝ) q) := by
      have hsing := Finset.single_le_sum (f := fun q : Fin (d * d) => chartSobolevENorm V m 2
          (fun y => (A s y)⁻¹ (finProdFinEquiv.symm q).1 (finProdFinEquiv.symm q).2 -
            (1 : Matrix (Fin d) (Fin d) ℝ) (finProdFinEquiv.symm q).1 (finProdFinEquiv.symm q).2))
        (fun _ _ => zero_le _) (Finset.mem_univ p)
      refine (le_of_eq ?_).trans (hsing.trans hbd)
      congr 1; funext y; rw [hp_eq.1, hp_eq.2]
    exact ENNReal.toReal_mono (ENNReal.mul_ne_top hCne
      (ne_top_of_le_ne_top ENNReal.ofReal_ne_top hs)) hle1

end MatrixSobolev

/-! ### Section 2: Smooth `1`-periodic local bump test sections -/

section LocalTestSections

private theorem abs_coord_le_norm (v : PlaneCoord) (i : Fin 2) : |v i| ≤ ‖v‖ := by
  have hsq : |v i| ^ 2 ≤ ‖v‖ ^ 2 := by
    rw [sq_abs, EuclideanSpace.norm_eq, Real.sq_sqrt (Finset.sum_nonneg fun _ _ => sq_nonneg _)]
    have hle := Finset.single_le_sum (f := fun j : Fin 2 => ‖v j‖ ^ 2)
      (fun _ _ => sq_nonneg _) (Finset.mem_univ i)
    simpa only [Real.norm_eq_abs, sq_abs] using hle
  nlinarith [abs_nonneg (v i), norm_nonneg v]

private def localBump (y₀ : PlaneCoord) (r : ℝ) (y : PlaneCoord) : ℝ :=
  1 - Real.smoothTransition ((‖y - y₀‖ ^ 2 - (2 * r) ^ 2) / ((3 * r) ^ 2 - (2 * r) ^ 2))

private theorem contDiff_localBump (y₀ : PlaneCoord) (r : ℝ) :
    ContDiff ℝ ∞ (localBump y₀ r) := by
  have hsub : ContDiff ℝ ∞ (fun y : PlaneCoord => y - y₀) := contDiff_id.sub contDiff_const
  have hsq : ContDiff ℝ ∞ (fun y : PlaneCoord => ‖y - y₀‖ ^ 2) := by
    simpa only [real_inner_self_eq_norm_sq] using hsub.inner ℝ hsub
  exact contDiff_const.sub
    (Real.smoothTransition.contDiff.comp ((hsq.sub contDiff_const).div_const _))

private theorem localBump_eq_one {y₀ : PlaneCoord} {r : ℝ} (hr : 0 < r)
    {y : PlaneCoord} (hy : y ∈ closedBall y₀ (2 * r)) :
    localBump y₀ r y = 1 := by
  unfold localBump
  have hdist : ‖y - y₀‖ ≤ 2 * r := by rwa [← dist_eq_norm, ← mem_closedBall]
  have hden : 0 < (3 * r) ^ 2 - (2 * r) ^ 2 := by nlinarith
  have hnum : ‖y - y₀‖ ^ 2 - (2 * r) ^ 2 ≤ 0 := by nlinarith [norm_nonneg (y - y₀)]
  have hle : (‖y - y₀‖ ^ 2 - (2 * r) ^ 2) / ((3 * r) ^ 2 - (2 * r) ^ 2) ≤ 0 :=
    div_nonpos_of_nonpos_of_nonneg hnum hden.le
  rw [Real.smoothTransition.zero_of_nonpos hle, sub_zero]

private theorem localBump_eq_zero {y₀ : PlaneCoord} {r : ℝ} (hr : 0 < r)
    {y : PlaneCoord} (hy : 3 * r ≤ dist y y₀) :
    localBump y₀ r y = 0 := by
  unfold localBump
  rw [dist_eq_norm] at hy
  have hden : 0 < (3 * r) ^ 2 - (2 * r) ^ 2 := by nlinarith
  have hge : 1 ≤ (‖y - y₀‖ ^ 2 - (2 * r) ^ 2) / ((3 * r) ^ 2 - (2 * r) ^ 2) := by
    rw [one_le_div hden]; nlinarith [norm_nonneg (y - y₀)]
  rw [Real.smoothTransition.one_of_one_le hge, sub_self]

open Classical in
/-- Smooth `1`-periodic section supported in `ℤ × {0} + ball y₀ (3 * r)` whose expression in `P`
equals `(localBump y₀ r y * φ y) • e_j` on `ball y₀ (4 * r)` and `φ y • e_j` on `ball y₀ (2 * r)`. -/
def periodicBumpSection (X : FloerCylinderInput) (P : FloerPatch X) (y₀ : PlaneCoord) (r : ℝ)
    (φ : PlaneCoord → ℝ) (j : Fin P.dim) : FloerAlong X :=
  fun y =>
    let k : ℤ := ⌊y 0 - y₀ 0 + 1 / 2⌋
    let z : PlaneCoord := y - (k : ℝ) • planeDir 0
    if z ∈ ball y₀ (4 * r) then
      (localBump y₀ r z * φ z) •
        X.fromCoords P.base (X.localMap P.base (floerTS z)) (P.frame.symm (Pi.single j (1 : ℝ)))
    else 0

private theorem periodicBumpSection_periodic (X : FloerCylinderInput) (P : FloerPatch X)
    (y₀ : PlaneCoord) (r : ℝ) (φ : PlaneCoord → ℝ) (j : Fin P.dim) (y : PlaneCoord) :
    periodicBumpSection X P y₀ r φ j (y + planeDir 0) = periodicBumpSection X P y₀ r φ j y := by
  unfold periodicBumpSection
  dsimp only
  have h0 : (y + planeDir 0) 0 - y₀ 0 + 1 / 2 = (y 0 - y₀ 0 + 1 / 2) + 1 := by
    simp [planeDir, EuclideanSpace.single_apply]; ring
  have hfl : ⌊(y + planeDir 0) 0 - y₀ 0 + 1 / 2⌋ = ⌊y 0 - y₀ 0 + 1 / 2⌋ + 1 := by
    rw [h0, Int.floor_add_one]
  have hz : (y + planeDir 0) - ((⌊(y + planeDir 0) 0 - y₀ 0 + 1 / 2⌋ : ℤ) : ℝ) • planeDir 0 =
      y - ((⌊y 0 - y₀ 0 + 1 / 2⌋ : ℤ) : ℝ) • planeDir 0 := by
    rw [hfl, Int.cast_add, Int.cast_one, add_smul, one_smul]; abel
  rw [hz]

private theorem periodicBumpSection_eq_on_ball {X : FloerCylinderInput} {P : FloerPatch X}
    {y₀ : PlaneCoord} {r : ℝ} (hr4 : 4 * r < 1 / 2) (φ : PlaneCoord → ℝ) (j : Fin P.dim)
    {y : PlaneCoord} (hy : y ∈ ball y₀ (4 * r)) :
    periodicBumpSection X P y₀ r φ j y =
      (localBump y₀ r y * φ y) •
        X.fromCoords P.base (X.localMap P.base (floerTS y)) (P.frame.symm (Pi.single j (1 : ℝ))) := by
  have hdist0 : |y 0 - y₀ 0| < 4 * r := by
    have h1 : |y 0 - y₀ 0| ≤ ‖y - y₀‖ := abs_coord_le_norm (y - y₀) 0
    exact h1.trans_lt (by rwa [← dist_eq_norm, ← mem_ball])
  have hfl : ⌊y 0 - y₀ 0 + 1 / 2⌋ = 0 := by
    rw [Int.floor_eq_iff, Int.cast_zero, zero_add]
    have hab := abs_lt.mp hdist0
    constructor <;> linarith
  unfold periodicBumpSection
  dsimp only
  rw [hfl, Int.cast_zero, zero_smul, sub_zero, if_pos hy]

private theorem periodicBumpSection_expr_on_ball {X : FloerCylinderInput} {P : FloerPatch X}
    {y₀ : PlaneCoord} {r : ℝ} (hr4 : 4 * r < 1 / 2) (hsub : ball y₀ (4 * r) ⊆ P.region)
    (φ : PlaneCoord → ℝ) (j : Fin P.dim) {y : PlaneCoord} (hy : y ∈ ball y₀ (4 * r)) :
    P.expr (periodicBumpSection X P y₀ r φ j) y =
      (localBump y₀ r y * φ y) • (Pi.single j (1 : ℝ) : Fin P.dim → ℝ) := by
  change P.frame (X.toCoords P.base (X.liftMap y) (periodicBumpSection X P y₀ r φ j y)) = _
  rw [periodicBumpSection_eq_on_ball hr4 φ j hy]
  have hmem : X.liftMap y ∈ (extChartAt X.target.I P.base).source :=
    P.inPatch (subset_closure (hsub hy))
  have hloc : X.localMap P.base (floerTS y) = extChartAt X.target.I P.base (X.liftMap y) := rfl
  have hcomp := mfderiv_extChartAt_comp_symm' P.base (X.liftMap y) hmem
  have happ : X.toCoords P.base (X.liftMap y)
      (X.fromCoords P.base (X.localMap P.base (floerTS y)) (P.frame.symm (Pi.single j (1 : ℝ)))) =
      P.frame.symm (Pi.single j (1 : ℝ)) := by
    rw [hloc]
    exact DFunLike.congr_fun hcomp (P.frame.symm (Pi.single j (1 : ℝ)))
  rw [_root_.map_smul, _root_.map_smul, happ, P.frame.apply_symm_apply]

/-- Shifted patch `P` translated by `(k, 0)` along the periodic direction. -/
private def shiftPatch {X : FloerCylinderInput} (P : FloerPatch X) (k : ℤ) : FloerPatch X where
  base := P.base
  dim := P.dim
  frame := P.frame
  region := (fun y : PlaneCoord => y - (k : ℝ) • planeDir 0) ⁻¹' P.region
  isOpen_region := P.isOpen_region.preimage (continuous_id.sub continuous_const)
  isCompact_closure := by
    have heq : (fun y : PlaneCoord => y - (k : ℝ) • planeDir 0) ⁻¹' P.region =
        ⇑(Homeomorph.addRight ((k : ℝ) • planeDir 0)) '' P.region := by
      ext y; constructor
      · intro hy; exact ⟨y - (k : ℝ) • planeDir 0, hy, sub_add_cancel _ _⟩
      · rintro ⟨z, hz, rfl⟩; change z + (k : ℝ) • planeDir 0 - (k : ℝ) • planeDir 0 ∈ P.region
        rwa [add_sub_cancel_right]
    rw [heq, ← (Homeomorph.addRight ((k : ℝ) • planeDir 0)).image_closure]
    exact P.isCompact_closure.image (Homeomorph.addRight _).continuous
  inPatch := by
    intro y hy
    have heq : (fun y : PlaneCoord => y - (k : ℝ) • planeDir 0) ⁻¹' P.region =
        ⇑(Homeomorph.addRight ((k : ℝ) • planeDir 0)) '' P.region := by
      ext z; constructor
      · intro hz; exact ⟨z - (k : ℝ) • planeDir 0, hz, sub_add_cancel _ _⟩
      · rintro ⟨w, hw, rfl⟩; change w + (k : ℝ) • planeDir 0 - (k : ℝ) • planeDir 0 ∈ P.region
        rwa [add_sub_cancel_right]
    rw [heq, ← (Homeomorph.addRight ((k : ℝ) • planeDir 0)).image_closure] at hy
    obtain ⟨z, hz, rfl⟩ := hy
    change X.liftMap (z + (k : ℝ) • planeDir 0) ∈ _
    have hper : X.liftMap (z + (k : ℝ) • planeDir 0) = X.liftMap z := by
      change X.map.u (↑((z + (k : ℝ) • planeDir 0) 0), (z + (k : ℝ) • planeDir 0) 1) =
        X.map.u (↑(z 0), z 1)
      have h0 : (z + (k : ℝ) • planeDir 0) 0 = z 0 + (k : ℝ) := by simp [planeDir, EuclideanSpace.single_apply]
      have h1 : (z + (k : ℝ) • planeDir 0) 1 = z 1 := by simp [planeDir, EuclideanSpace.single_apply]
      have hq : ((z 0 + (k : ℝ) : ℝ) : AddCircle (1 : ℝ)) = (z 0 : AddCircle (1 : ℝ)) := by
        rw [QuotientAddGroup.eq_iff_sub_mem]
        exact ⟨k, by simp [zsmul_eq_mul]⟩
      rw [h0, h1, hq]
    rw [hper]
    exact P.inPatch hz

/-- Smooth functions on an open set `U` with finite measure belong to `W^{m,2}(U)` when bounded
together with all derivatives up to order `m` on `U` (in particular, when smooth on all of `PlaneCoord`
and `closure U` is compact). -/
private theorem contDiff_isChartSobolev_of_compact_closure {U : Set PlaneCoord} (hU : IsOpen U)
    (hc : IsCompact (closure U)) (m : ℕ) {f : PlaneCoord → ℝ} (hf : ContDiff ℝ ∞ f) :
    IsChartSobolev U m 2 f := by
  let G : ℕ × ℕ → PlaneCoord → ℝ := fun ab x =>
    iteratedFDeriv ℝ (ab.1 + ab.2) f x (fun i => if i.val < ab.1 then planeDir 0 else planeDir 1)
  refine ⟨G, fun ab _ => ⟨?_, ?_⟩⟩
  · -- Classical derivative = weak derivative by induction on `n = ab.1 + ab.2`
    have hcl : ∀ (n : ℕ) (v : Fin n → PlaneCoord),
        chartWeakDerivWord U (List.ofFn v) f (fun x => iteratedFDeriv ℝ n f x v) := by
      intro n
      induction n with
      | zero => intro _; simp [List.ofFn_zero]; exact EventuallyEq.rfl
      | succ n ih =>
        intro v
        rw [List.ofFn_succ]
        refine ⟨fun x => iteratedFDeriv ℝ n f x (fun i => v i.succ), ih _, ?_⟩
        have hle_inf : ((1 : ℕ) : WithTop ℕ∞) + (n : ℕ) ≤ (∞ : WithTop ℕ∞) := by
          rw [← Nat.cast_add]; exact WithTop.coe_le_coe.mpr le_top
        have hcd1 : ContDiff ℝ (1 : ℕ) (fun x => iteratedFDeriv ℝ n f x (fun i => v i.succ)) :=
          (ContinuousMultilinearMap.apply ℝ (fun _ : Fin n => PlaneCoord) ℝ (fun i => v i.succ)
            ).contDiff.comp (hf.iteratedFDeriv_right (m := (1 : ℕ)) (i := n) hle_inf)
        have hcw := ImplicitAtlas.Impl.Full.XP.TerminalAnalysis.RecoveredFredholm.Elliptic.Normalization.extClassical_weak
          (v := v 0) hU hcd1.contDiffOn
        refine ImplicitAtlas.Impl.Full.XP.TerminalAnalysis.RecoveredFredholm.Elliptic.Local.Regularity.Bootstrap.deriv_congr
          hcw EventuallyEq.rfl (EventuallyEq.of_eq ?_)
        funext x
        have hdiff : DifferentiableAt ℝ (iteratedFDeriv ℝ n f) x :=
          (hf.iteratedFDeriv_right (m := (1 : ℕ)) (i := n) hle_inf).differentiable le_rfl x
        rw [iteratedFDeriv_succ_apply_left, fderiv_continuousMultilinear_apply_const_apply hdiff]
        rfl
    let n := ab.1 + ab.2
    let v : Fin n → PlaneCoord := fun i => if i.val < ab.1 then planeDir 0 else planeDir 1
    have hword : chartDirectionWord ab = List.ofFn v := by
      apply List.ext_getElem
      · simp [chartDirectionWord, n]
      · intro i hi1 hi2
        simp only [chartDirectionWord, List.getElem_append, List.length_replicate,
          List.getElem_replicate, List.getElem_ofFn, v]
        split_ifs <;> rfl
    unfold chartWeakDerivMulti
    rw [hword]
    exact hcl n v
  · -- Bounded continuous function on finite-measure `U` is in `L²(U)`!
    have hcont : Continuous (G ab) :=
      (ContinuousMultilinearMap.apply ℝ (fun _ : Fin (ab.1 + ab.2) => PlaneCoord) ℝ
        (fun i => if i.val < ab.1 then planeDir 0 else planeDir 1)).continuous.comp
        (hf.continuous_iteratedFDeriv (WithTop.coe_le_coe.mpr le_top))
    obtain ⟨M, hM⟩ := hc.exists_bound_of_continuousOn hcont.continuousOn
    haveI : IsFiniteMeasure (volume.restrict U) :=
      ⟨by rw [Measure.restrict_apply_univ]; exact lt_of_le_of_lt (measure_mono subset_closure) hc.measure_lt_top⟩
    exact Memℒp.of_bound hcont.aestronglyMeasurable M
      (by filter_upwards [ae_restrict_mem hU.measurableSet] with y hy; exact hM y (subset_closure hy))

/-- Membership of `periodicBumpSection` in `sourceCarrier`. -/
theorem periodicBumpSection_mem_sourceCarrier (x : FloerOperatorDatum)
    (c : FloerNormChoice x.raw) (P : FloerPatch x.raw) {y₀ : PlaneCoord} {r : ℝ}
    (hr : 0 < r) (hr4 : 4 * r < 1 / 2) (hsub : closedBall y₀ (4 * r) ⊆ P.region)
    {φ : PlaneCoord → ℝ} (hφ : ContDiff ℝ ∞ φ) (j : Fin P.dim) :
    periodicBumpSection x.raw P y₀ r φ j ∈ c.sourceCarrier := by
  let ξ := periodicBumpSection x.raw P y₀ r φ j
  -- Step 1: Pass to a large-cut `FloerNormChoice c'` where `ξ` vanishes on both tails!
  obtain ⟨c', hc'⟩ := exists_largeCut_choice c (|y₀ 1| + 4 * r + 1)
  suffices hmem' : ξ ∈ c'.sourceCarrier by
    have hsub_eq := FloerModels.sourceSpace_sub c' c
    exact SetLike.ext_iff.mp hsub_eq ξ |>.mp hmem'
  refine ⟨Filter.Eventually.of_forall (periodicBumpSection_periodic x.raw P y₀ r φ j), ?_, ?_⟩
  · -- Step 2: `IsLocalSobolev x.raw.k ξ` on every `FloerPatch Q`!
    intro Q
    let Q' := enlargePatch Q
    have hQQ' : IsChartRelCompact Q.region Q'.region := enlargePatch_relCompact Q
    -- Around every `q ∈ closure Q.region`, find an open neighborhood `Vq` on which `Q'.expr ξ` is `W^{k,2}`!
    have hloc : ∀ q ∈ closure Q.region, ∃ Vq : Set PlaneCoord, IsOpen Vq ∧ q ∈ Vq ∧
        IsChartSobolevVec Vq x.raw.k 2 (Q'.expr ξ) := by
      intro q hq
      have hqQ' : q ∈ Q'.region := hQQ'.2 hq
      let kq : ℤ := ⌊q 0 - y₀ 0 + 1 / 2⌋
      let zq : PlaneCoord := q - (kq : ℝ) • planeDir 0
      by_cases hnear : dist zq y₀ < 4 * r
      · -- Case 1: `zq ∈ ball y₀ (4 * r)` — use `Multiplier.linearMultiplier` for transition `shiftPatch P kq → Q'`!
        let Pk : FloerPatch x.raw := shiftPatch P kq
        have hqPk : q ∈ Pk.region := hsub (ball_subset_closedBall hnear)
        have hopen_int : IsOpen (Q'.region ∩ Pk.region ∩
            {y : PlaneCoord | dist (y - (kq : ℝ) • planeDir 0) y₀ < 4 * r}) :=
          (Q'.isOpen_region.inter Pk.isOpen_region).inter
            (isOpen_lt ((continuous_id.sub continuous_const).dist continuous_const) continuous_const)
        have hq_int : q ∈ Q'.region ∩ Pk.region ∩
            {y : PlaneCoord | dist (y - (kq : ℝ) • planeDir 0) y₀ < 4 * r} := ⟨⟨hqQ', hqPk⟩, hnear⟩
        obtain ⟨ρ, hρ, hρsub⟩ := Metric.isOpen_iff.mp hopen_int q hq_int
        set U : Set PlaneCoord := ball q (ρ / 2) with hUdef
        set V : Set PlaneCoord := ball q (ρ / 4) with hVdef
        have hU : IsOpen U := isOpen_ball
        have hV : IsOpen V := isOpen_ball
        have hVU : IsChartRelCompact V U := by
          rw [IsChartRelCompact, hVdef, closure_ball q (by positivity)]
          exact ⟨isCompact_closedBall _ _, closedBall_subset_ball (by linarith)⟩
        have hUcl : closure U ⊆ Q'.region ∩ Pk.region ∩
            {y : PlaneCoord | dist (y - (kq : ℝ) • planeDir 0) y₀ < 4 * r} := by
          rw [hUdef, closure_ball q (by positivity)]
          exact (closedBall_subset_ball (by linarith)).trans hρsub
        -- Smooth transition map `v ↦ Q'.frame (extChartAt Q'.base ((extChartAt Pk.base).symm (Pk.frame.symm v)))`
        letI := x.raw.target.σ.manifold
        haveI : x.raw.target.I.Boundaryless := ⟨x.raw.target.boundaryless⟩
        let dom : Set (Fin Pk.dim → ℝ) :=
          {v | Pk.frame.symm v ∈ (extChartAt x.raw.target.I Pk.base).target ∧
            (extChartAt x.raw.target.I Pk.base).symm (Pk.frame.symm v) ∈
              (extChartAt x.raw.target.I Q'.base).source}
        let τMap : (Fin Pk.dim → ℝ) → (Fin Q'.dim → ℝ) := fun v =>
          Q'.frame (extChartAt x.raw.target.I Q'.base
            ((extChartAt x.raw.target.I Pk.base).symm (Pk.frame.symm v)))
        have hdom_open : IsOpen dom := by
          rw [isOpen_iff_mem_nhds]
          intro v hv
          have h1 : Pk.frame.symm ⁻¹' (extChartAt x.raw.target.I Pk.base).target ∈ 𝓝 v :=
            Pk.frame.symm.continuous.continuousAt.preimage_mem_nhds
              ((isOpen_extChartAt_target Pk.base).mem_nhds hv.1)
          have hsymm : ContinuousAt (extChartAt x.raw.target.I Pk.base).symm (Pk.frame.symm v) :=
            ((contMDiffOn_extChartAt_symm (I := x.raw.target.I) (n := ∞) Pk.base).contMDiffAt
              ((isOpen_extChartAt_target Pk.base).mem_nhds hv.1)).continuousAt
          have h2 : (fun w => (extChartAt x.raw.target.I Pk.base).symm (Pk.frame.symm w)) ⁻¹'
              (extChartAt x.raw.target.I Q'.base).source ∈ 𝓝 v :=
            (hsymm.comp Pk.frame.symm.continuous.continuousAt).preimage_mem_nhds
              ((isOpen_extChartAt_source Q'.base).mem_nhds hv.2)
          exact Filter.inter_mem h1 h2
        have hτ_smooth : ContDiffOn ℝ ∞ τMap dom := by
          intro v hv
          have h1 : ContMDiffAt 𝓘(ℝ, Fin Pk.dim → ℝ) 𝓘(ℝ, x.raw.target.E) ∞
              (Pk.frame.symm : (Fin Pk.dim → ℝ) →L[ℝ] x.raw.target.E) v :=
            (ContinuousLinearMap.contMDiff _).contMDiffAt
          have h2 : ContMDiffAt 𝓘(ℝ, x.raw.target.E) x.raw.target.I ∞
              (extChartAt x.raw.target.I Pk.base).symm (Pk.frame.symm v) :=
            (contMDiffOn_extChartAt_symm (I := x.raw.target.I) (n := ∞) Pk.base).contMDiffAt
              ((isOpen_extChartAt_target Pk.base).mem_nhds hv.1)
          have h3 : ContMDiffAt x.raw.target.I 𝓘(ℝ, x.raw.target.E) ∞
              (extChartAt x.raw.target.I Q'.base)
              ((extChartAt x.raw.target.I Pk.base).symm (Pk.frame.symm v)) := by
            have hmem : (extChartAt x.raw.target.I Pk.base).symm (Pk.frame.symm v) ∈
                (chartAt x.raw.target.B Q'.base).source := by
              rw [← extChartAt_source (I := x.raw.target.I)]; exact hv.2
            exact (contMDiffOn_extChartAt (I := x.raw.target.I) (n := ∞) (x := Q'.base)).contMDiffAt
              ((chartAt x.raw.target.B Q'.base).open_source.mem_nhds hmem)
          have h4 : ContMDiffAt 𝓘(ℝ, x.raw.target.E) 𝓘(ℝ, Fin Q'.dim → ℝ) ∞
              (Q'.frame : x.raw.target.E →L[ℝ] (Fin Q'.dim → ℝ))
              (extChartAt x.raw.target.I Q'.base ((extChartAt x.raw.target.I Pk.base).symm (Pk.frame.symm v))) :=
            (ContinuousLinearMap.contMDiff _).contMDiffAt
          exact (h4.comp v (h3.comp v (h2.comp v h1))).contDiffAt.contDiffWithinAt
        let Φ : ℝ × (Fin Pk.dim → ℝ) → ((Fin Pk.dim → ℝ) →L[ℝ] (Fin Q'.dim → ℝ)) :=
          fun p => fderiv ℝ τMap p.2
        have hW : IsOpen (Set.univ ×ˢ dom) := (isOpen_univ : IsOpen (Set.univ : Set ℝ)).prod hdom_open
        have hΦ : ContDiffOn ℝ ∞ Φ (Set.univ ×ˢ dom) := by
          have hd : ContDiffOn ℝ ∞ (fderiv ℝ τMap) dom := by
            have h1 := hτ_smooth.fderivWithin hdom_open.uniqueDiffOn (m := (∞ : WithTop ℕ∞)) (by simp)
            exact h1.congr fun v hv => (fderivWithin_of_isOpen hdom_open hv).symm
          exact hd.comp (ContinuousLinearMap.snd ℝ ℝ (Fin Pk.dim → ℝ)).contDiff.contDiffOn (fun p hp => hp.2)
        -- `h y = Pk.frame (extChartAt Pk.base (x.raw.liftMap y))` is continuous & `W^{k,2}` on `U`!
        let h : PlaneCoord → (Fin Pk.dim → ℝ) := fun y => x.raw.map.coord Pk.base Pk.frame y
        have hcont_h : ContinuousOn h (closure U) := by
          have huc : Continuous x.raw.liftMap := Tube.outward_cont x.raw.map true
          intro y hy
          have hyP : x.raw.liftMap y ∈ (extChartAt x.raw.target.I Pk.base).source :=
            Pk.inPatch (subset_closure (hUcl hy).1.2)
          have hc1 : ContinuousAt (extChartAt x.raw.target.I Pk.base) (x.raw.liftMap y) := by
            have hmem : x.raw.liftMap y ∈ (chartAt x.raw.target.B Pk.base).source := by
              rw [← extChartAt_source (I := x.raw.target.I)]; exact hyP
            exact ((contMDiffOn_extChartAt (I := x.raw.target.I) (n := ∞) (x := Pk.base)).contMDiffAt
              ((chartAt x.raw.target.B Pk.base).open_source.mem_nhds hmem)).continuousAt
          exact (Pk.frame.continuous.continuousAt.comp (hc1.comp huc.continuousAt)).continuousWithinAt
        let K : Set (ℝ × (Fin Pk.dim → ℝ)) := (fun y => (y 0, h y)) '' closure U
        have hKc : IsCompact K :=
          ((isCompact_closedBall q (ρ / 2)).of_isClosed_subset isClosed_closure
            (by rw [hUdef, closure_ball q (by positivity)])).image_of_continuousOn
            (((EuclideanSpace.proj (0 : Fin 2)).continuous.continuousOn).prod hcont_h)
        have hKsub : K ⊆ Set.univ ×ˢ dom := by
          rintro _ ⟨y, hy, rfl⟩
          refine ⟨Set.mem_univ _, ?_, ?_⟩
          · have hyP := Pk.inPatch (subset_closure (hUcl hy).1.2)
            change Pk.frame.symm (Pk.frame (extChartAt x.raw.target.I Pk.base (x.raw.liftMap y))) ∈ _
            rw [Pk.frame.symm_apply_apply]
            exact (extChartAt x.raw.target.I Pk.base).map_source hyP
          · have hyP : x.raw.liftMap y ∈ (extChartAt x.raw.target.I Pk.base).source :=
              Pk.inPatch (subset_closure (hUcl hy).1.2)
            have hyQ : x.raw.liftMap y ∈ (extChartAt x.raw.target.I Q'.base).source :=
              Q'.inPatch (subset_closure (hUcl hy).1.1)
            change (extChartAt x.raw.target.I Pk.base).symm
              (Pk.frame.symm (Pk.frame (extChartAt x.raw.target.I Pk.base (x.raw.liftMap y)))) ∈ _
            rw [Pk.frame.symm_apply_apply, (extChartAt x.raw.target.I Pk.base).left_inv hyP]
            exact hyQ
        have hh_sob_Pk : IsChartSobolevVec Pk.region x.raw.k 2 h :=
          x.weighted.1 Pk.base Pk.region Pk.isOpen_region Pk.isCompact_closure
            Pk.inPatch Pk.dim Pk.frame
        have hh_sob_U : ∀ i : Fin Pk.dim, IsChartSobolev U x.raw.k 2 (fun y => h y i) := fun i =>
          isChartSobolevVec_restrict (ι := Unit) Pk.region U hU
            (subset_closure.trans (fun y hy => (hUcl hy).1.2)) x.raw.k 2
            (f := fun y _ => h y i) (fun _ => hh_sob_Pk i) ()
        let Rcap : ℝ≥0∞ := ∑ i : Fin Pk.dim, chartSobolevENorm U x.raw.k 2 (fun y => h y i)
        have hRcap : Rcap ≠ ⊤ := ENNReal.sum_ne_top.mpr fun i _ =>
          (aeInvariant U hU x.raw.k 2 two_exp_eb _ _ EventuallyEq.rfl (hh_sob_U i)).2.1
        obtain ⟨_, _, hLM⟩ := Multiplier.linearMultiplier Pk.dim Pk.dim Q'.dim x.raw.k
          (four_le_order x) U V hU hV hVU (Set.univ ×ˢ dom) K hW hKc hKsub Φ hΦ Rcap hRcap
        -- Smooth `g y = (localBump y₀ r (y - kq • e₀) * φ (y - kq • e₀)) • e_j` on `U`
        let g : PlaneCoord → (Fin Pk.dim → ℝ) := fun y =>
          (localBump y₀ r (y - (kq : ℝ) • planeDir 0) * φ (y - (kq : ℝ) • planeDir 0)) •
            (Pi.single j (1 : ℝ) : Fin Pk.dim → ℝ)
        have hg_sob : ∀ i : Fin Pk.dim, IsChartSobolev U x.raw.k 2 (fun y => g y i) := by
          intro i
          have hsmooth_i : ContDiff ℝ ∞ (fun y : PlaneCoord => g y i) := by
            have hs : ContDiff ℝ ∞ (fun y : PlaneCoord =>
                localBump y₀ r (y - (kq : ℝ) • planeDir 0) * φ (y - (kq : ℝ) • planeDir 0)) :=
              ((contDiff_localBump y₀ r).comp (contDiff_id.sub contDiff_const)).mul
                (hφ.comp (contDiff_id.sub contDiff_const))
            simpa only [g, Pi.smul_apply, smul_eq_mul] using hs.mul contDiff_const
          exact contDiff_isChartSobolev_of_compact_closure hU
            (by rw [hUdef, closure_ball q (by positivity)]; exact isCompact_closedBall _ _)
            x.raw.k hsmooth_i
        obtain ⟨hΦsob, _⟩ := hLM h g (hcont_h.mono subset_closure)
          (fun y hy => ⟨y, subset_closure hy, rfl⟩) le_rfl hg_sob
        -- Show `Q'.expr ξ y = Φ (y 0, h y) (g y)` on `V`!
        have hpt : ∀ y ∈ V, Q'.expr ξ y = Φ (y 0, h y) (g y) := by
          intro y hy
          have hyU : y ∈ closure U := subset_closure (hVU.2 (subset_closure hy))
          have hyP : x.raw.liftMap y ∈ (extChartAt x.raw.target.I Pk.base).source :=
            Pk.inPatch (subset_closure (hUcl hyU).1.2)
          have hyQ : x.raw.liftMap y ∈ (extChartAt x.raw.target.I Q'.base).source :=
            Q'.inPatch (subset_closure (hUcl hyU).1.1)
          have hzball : y - (kq : ℝ) • planeDir 0 ∈ ball y₀ (4 * r) := (hUcl hyU).2
          have hPk_expr : Pk.expr ξ y = g y := by
            have hper1 : ∀ w, ξ (w + planeDir 0) = ξ w :=
              periodicBumpSection_periodic x.raw P y₀ r φ j
            have hper_ξ : ξ y = ξ (y - (kq : ℝ) • planeDir 0) := by
              have hstep : ∀ (n : ℤ) (w : PlaneCoord), ξ (w + (n : ℝ) • planeDir 0) = ξ w := by
                intro n
                induction n using Int.induction_on with
                | hz => intro w; simp
                | hp n ih =>
                  intro w
                  have hrew : w + (((n : ℤ) + 1 : ℤ) : ℝ) • planeDir 0 =
                      (w + ((n : ℤ) : ℝ) • planeDir 0) + planeDir 0 := by
                    push_cast; rw [add_smul, one_smul, add_assoc]
                  rw [hrew, hper1]
                  exact ih w
                | hn n ih =>
                  intro w
                  have hrew : (w + ((-(n : ℤ) - 1 : ℤ) : ℝ) • planeDir 0) + planeDir 0 =
                      w + ((-(n : ℤ) : ℤ) : ℝ) • planeDir 0 := by
                    calc (w + ((-(n : ℤ) - 1 : ℤ) : ℝ) • planeDir 0) + planeDir 0
                        = w + (((-(n : ℤ) - 1 : ℤ) : ℝ) • planeDir 0 + (1 : ℝ) • planeDir 0) := by
                          rw [add_assoc, one_smul]
                      _ = w + ((((-(n : ℤ) - 1 : ℤ) : ℝ) + 1) • planeDir 0) := by rw [← add_smul]
                      _ = w + ((-(n : ℤ) : ℤ) : ℝ) • planeDir 0 := by congr 2; push_cast; ring
                  rw [← hper1 (w + ((-(n : ℤ) - 1 : ℤ) : ℝ) • planeDir 0), hrew]
                  exact ih w
              have := hstep kq (y - (kq : ℝ) • planeDir 0)
              rwa [sub_add_cancel] at this
            have hper_u : x.raw.liftMap y = x.raw.liftMap (y - (kq : ℝ) • planeDir 0) := by
              change x.raw.map.u (↑(y 0), y 1) =
                x.raw.map.u (↑((y - (kq : ℝ) • planeDir 0) 0), (y - (kq : ℝ) • planeDir 0) 1)
              have h0 : (y - (kq : ℝ) • planeDir 0) 0 = y 0 - (kq : ℝ) := by
                simp [planeDir, EuclideanSpace.single_apply]
              have h1 : (y - (kq : ℝ) • planeDir 0) 1 = y 1 := by
                simp [planeDir, EuclideanSpace.single_apply]
              have hq : ((y 0 : ℝ) : AddCircle (1 : ℝ)) = ((y 0 - (kq : ℝ) : ℝ) : AddCircle (1 : ℝ)) := by
                rw [QuotientAddGroup.eq_iff_sub_mem]
                exact ⟨kq, by simp [zsmul_eq_mul]⟩
              rw [h0, h1, hq]
            change P.frame (x.raw.toCoords P.base (x.raw.liftMap y) (ξ y)) = g y
            rw [hper_ξ, hper_u]
            exact periodicBumpSection_expr_on_ball hr4 (ball_subset_closedBall.trans hsub) φ j hzball
          -- Apply chain rule for `τMap` at `h y`!
          have hchain : Φ (y 0, h y) (Pk.expr ξ y) = Q'.expr ξ y := by
            have hhy_dom : h y ∈ dom := by
              have hKmem : (y 0, h y) ∈ K := ⟨y, hyU, rfl⟩
              exact (hKsub hKmem).2
            have h1 : MDifferentiableAt 𝓘(ℝ, Fin Pk.dim → ℝ) 𝓘(ℝ, x.raw.target.E)
                (Pk.frame.symm : (Fin Pk.dim → ℝ) →L[ℝ] x.raw.target.E) (h y) :=
              (ContinuousLinearMap.contMDiff _).mdifferentiable le_top (h y)
            have h2 : MDifferentiableAt 𝓘(ℝ, x.raw.target.E) x.raw.target.I
                (extChartAt x.raw.target.I Pk.base).symm (Pk.frame.symm (h y)) :=
              ((contMDiffOn_extChartAt_symm (I := x.raw.target.I) (n := ∞) Pk.base).contMDiffAt
                ((isOpen_extChartAt_target Pk.base).mem_nhds hhy_dom.1)).mdifferentiableAt (by simp)
            have h3 : MDifferentiableAt x.raw.target.I 𝓘(ℝ, x.raw.target.E)
                (extChartAt x.raw.target.I Q'.base)
                ((extChartAt x.raw.target.I Pk.base).symm (Pk.frame.symm (h y))) := by
              have hmem : (extChartAt x.raw.target.I Pk.base).symm (Pk.frame.symm (h y)) ∈
                  (chartAt x.raw.target.B Q'.base).source := by
                rw [← extChartAt_source (I := x.raw.target.I)]; exact hhy_dom.2
              exact ((contMDiffOn_extChartAt (I := x.raw.target.I) (n := ∞) (x := Q'.base)).contMDiffAt
                ((chartAt x.raw.target.B Q'.base).open_source.mem_nhds hmem)).mdifferentiableAt (by simp)
            have h4 : MDifferentiableAt 𝓘(ℝ, x.raw.target.E) 𝓘(ℝ, Fin Q'.dim → ℝ)
                (Q'.frame : x.raw.target.E →L[ℝ] (Fin Q'.dim → ℝ))
                (extChartAt x.raw.target.I Q'.base ((extChartAt x.raw.target.I Pk.base).symm (Pk.frame.symm (h y)))) :=
              (ContinuousLinearMap.contMDiff _).mdifferentiable le_top _
            have hmf : mfderiv 𝓘(ℝ, Fin Pk.dim → ℝ) 𝓘(ℝ, Fin Q'.dim → ℝ) τMap (h y) =
                fderiv ℝ τMap (h y) := mfderiv_eq_fderiv
            have hcomp1 := mfderiv_comp (h y) (h4.comp _ h3) (h2.comp _ h1)
            have hcomp2 := mfderiv_comp (h y) h2 h1
            have hcomp3 := mfderiv_comp ((extChartAt x.raw.target.I Pk.base).symm (Pk.frame.symm (h y))) h4 h3
            have hhy_eq : Pk.frame.symm (h y) = extChartAt x.raw.target.I Pk.base (x.raw.liftMap y) := by
              change Pk.frame.symm (Pk.frame (extChartAt x.raw.target.I Pk.base (x.raw.liftMap y))) = _
              exact Pk.frame.symm_apply_apply _
            have hsymm_eq : (extChartAt x.raw.target.I Pk.base).symm (Pk.frame.symm (h y)) = x.raw.liftMap y := by
              rw [hhy_eq, (extChartAt x.raw.target.I Pk.base).left_inv hyP]
            have hfd : fderiv ℝ τMap (h y) =
                Q'.frame.toContinuousLinearMap.comp
                  ((x.raw.toCoords Q'.base (x.raw.liftMap y)).comp
                    ((mfderiv 𝓘(ℝ, x.raw.target.E) x.raw.target.I (extChartAt x.raw.target.I Pk.base).symm
                      (extChartAt x.raw.target.I Pk.base (x.raw.liftMap y))).comp
                      Pk.frame.symm.toContinuousLinearMap)) := by
              rw [← hmf]
              change mfderiv 𝓘(ℝ, Fin Pk.dim → ℝ) 𝓘(ℝ, Fin Q'.dim → ℝ)
                (((Q'.frame : x.raw.target.E →L[ℝ] (Fin Q'.dim → ℝ)) ∘ extChartAt x.raw.target.I Q'.base) ∘
                  ((extChartAt x.raw.target.I Pk.base).symm ∘ Pk.frame.symm)) (h y) = _
              rw [hcomp1, hcomp2]
              erw [hcomp3]
              rw [hsymm_eq, hhy_eq]
              have hmQ : mfderiv 𝓘(ℝ, x.raw.target.E) 𝓘(ℝ, Fin Q'.dim → ℝ)
                  (Q'.frame : x.raw.target.E →L[ℝ] (Fin Q'.dim → ℝ))
                  (extChartAt x.raw.target.I Q'.base (x.raw.liftMap y)) =
                  Q'.frame.toContinuousLinearMap := by
                rw [mfderiv_eq_fderiv]; exact Q'.frame.toContinuousLinearMap.fderiv
              have hmP : mfderiv 𝓘(ℝ, Fin Pk.dim → ℝ) 𝓘(ℝ, x.raw.target.E) Pk.frame.symm (h y) =
                  Pk.frame.symm.toContinuousLinearMap := by
                rw [mfderiv_eq_fderiv]; exact Pk.frame.symm.toContinuousLinearMap.fderiv
              rw [hmQ, hmP]
              rfl
            change fderiv ℝ τMap (h y) (Pk.frame (x.raw.toCoords Pk.base (x.raw.liftMap y) (ξ y))) =
              Q'.frame (x.raw.toCoords Q'.base (x.raw.liftMap y) (ξ y))
            rw [hfd]
            have hinv := DFunLike.congr_fun (mfderiv_extChartAt_symm_comp' Pk.base (x.raw.liftMap y) hyP) (ξ y)
            have hinv' : mfderiv 𝓘(ℝ, x.raw.target.E) x.raw.target.I (extChartAt x.raw.target.I Pk.base).symm
                (extChartAt x.raw.target.I Pk.base (x.raw.liftMap y))
                (x.raw.toCoords Pk.base (x.raw.liftMap y) (ξ y)) = ξ y := by
              simpa only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.id_apply] using hinv
            change Q'.frame (x.raw.toCoords Q'.base (x.raw.liftMap y)
              (mfderiv 𝓘(ℝ, x.raw.target.E) x.raw.target.I (extChartAt x.raw.target.I Pk.base).symm
                (extChartAt x.raw.target.I Pk.base (x.raw.liftMap y))
                (Pk.frame.symm (Pk.frame (x.raw.toCoords Pk.base (x.raw.liftMap y) (ξ y)))))) =
              Q'.frame (x.raw.toCoords Q'.base (x.raw.liftMap y) (ξ y))
            rw [Pk.frame.symm_apply_apply, hinv']
          rw [← hPk_expr, hchain]
        refine ⟨V, hV, mem_ball_self (by positivity), fun i => ?_⟩
        exact (aeInvariant V hV x.raw.k 2 two_exp_eb _ _
          (by filter_upwards [ae_restrict_mem hV.measurableSet] with y hy; exact (congrFun (hpt y hy) i).symm)
          (hΦsob i)).1
      · -- Case 2: `dist zq y₀ ≥ 4 * r` — on `ball q (r / 4)`, `ξ` vanishes identically!
        push_neg at hnear
        refine ⟨ball q (r / 4), isOpen_ball, mem_ball_self (by positivity), fun i => ?_⟩
        have hzero : (fun y => Q'.expr ξ y i) =ᵐ[volume.restrict (ball q (r / 4))] fun _ => (0 : ℝ) := by
          filter_upwards [ae_restrict_mem isOpen_ball.measurableSet] with y hy
          have hyq : dist y q < r / 4 := Metric.mem_ball.mp hy
          -- For EVERY `k : ℤ`, `dist (y - k • e₀) y₀ ≥ 3 * r`!
          have hall_k : ∀ k : ℤ, 3 * r ≤ dist (y - (k : ℝ) • planeDir 0) y₀ := by
            intro k
            by_cases hk : k = kq
            · rw [hk]
              have htri : dist zq y₀ ≤ dist zq (y - (kq : ℝ) • planeDir 0) + dist (y - (kq : ℝ) • planeDir 0) y₀ :=
                dist_triangle _ _ _
              have hd : dist zq (y - (kq : ℝ) • planeDir 0) = dist q y := by
                simp only [zq, dist_eq_norm, sub_sub_sub_cancel_right]
              rw [hd, dist_comm q y] at htri
              linarith
            · -- `|((y - k • e₀) - y₀) 0| ≥ 1 / 2 - r / 4 > 3 * r`!
              have hzq_bd : -(1 / 2 : ℝ) ≤ zq 0 - y₀ 0 ∧ zq 0 - y₀ 0 < 1 / 2 := by
                have hfl1 := Int.floor_le (q 0 - y₀ 0 + 1 / 2)
                have hfl2 := Int.lt_floor_add_one (q 0 - y₀ 0 + 1 / 2)
                have hz0 : zq 0 = q 0 - (kq : ℝ) := by simp [zq, planeDir, EuclideanSpace.single_apply]
                rw [hz0]; constructor <;> linarith
              have hy0 : |y 0 - q 0| < r / 4 :=
                (abs_coord_le_norm (y - q) 0).trans_lt (by rwa [← dist_eq_norm])
              have hdiff_int : (1 : ℝ) ≤ |(kq - k : ℝ)| := by
                have hne : kq - k ≠ 0 := sub_ne_zero.mpr (Ne.symm hk)
                have h1 : (1 : ℤ) ≤ |kq - k| := Int.one_le_abs hne
                exact_mod_cast h1
              have hcoord : (y - (k : ℝ) • planeDir 0) 0 - y₀ 0 =
                  (y 0 - q 0) + (zq 0 - y₀ 0) + ((kq : ℝ) - k) := by
                simp [zq, planeDir, EuclideanSpace.single_apply]; ring
              have habs : 1 / 2 - r / 4 ≤ |(y - (k : ℝ) • planeDir 0) 0 - y₀ 0| := by
                rw [hcoord]
                have h1 : |(kq : ℝ) - k| - (|y 0 - q 0| + |zq 0 - y₀ 0|) ≤
                    |(y 0 - q 0) + (zq 0 - y₀ 0) + ((kq : ℝ) - k)| := by
                  have := abs_sub_abs_le_abs_sub ((kq : ℝ) - k) (-((y 0 - q 0) + (zq 0 - y₀ 0)))
                  rw [sub_neg_eq_add, add_comm ((kq : ℝ) - k), abs_neg] at this
                  have htri := abs_add_le (y 0 - q 0) (zq 0 - y₀ 0)
                  linarith
                have hzabs : |zq 0 - y₀ 0| ≤ 1 / 2 := abs_le.mpr ⟨hzq_bd.1, hzq_bd.2.le⟩
                linarith
              have hle_dist : |(y - (k : ℝ) • planeDir 0) 0 - y₀ 0| ≤ dist (y - (k : ℝ) • planeDir 0) y₀ := by
                rw [dist_eq_norm]
                exact abs_coord_le_norm ((y - (k : ℝ) • planeDir 0) - y₀) 0
              linarith
          have hξ0 : ξ y = 0 := by
            unfold ξ periodicBumpSection
            dsimp only
            split_ifs with hmem
            · rw [localBump_eq_zero hr (hall_k _), zero_mul, zero_smul]
            · rfl
          simp [FloerPatch.expr, hξ0]
        exact (aeInvariant (ball q (r / 4)) isOpen_ball x.raw.k 2 two_exp_eb _ _ hzero.symm
          ⟨fun _ _ => 0, ImplicitAtlas.Full.EL.Impl.SobolevChartBanach.zeroJet _ _ _⟩).1
    -- Cover compact `closure Q.region` by finitely many `Vq` and glue via `finiteCover`!
    choose Vq hVq_open hVq_mem hVq_sob using hloc
    obtain ⟨t, ht⟩ := Q.isCompact_closure.elim_finite_subcover
      (fun q : closure Q.region => Vq q.val q.property)
      (fun q => hVq_open q.val q.property)
      (fun q hq => Set.mem_iUnion.mpr ⟨⟨q, hq⟩, hVq_mem q hq⟩)
    intro i
    have hcov : Q.region ⊆ ⋃ q : t, Vq q.val.val q.val.property := by
      intro y hy
      obtain ⟨q, hqt, hyq⟩ := Set.mem_iUnion₂.mp (ht (subset_closure hy))
      exact Set.mem_iUnion.mpr ⟨⟨q, hqt⟩, hyq⟩
    have hres := finiteCover t Q.region Q.isOpen_region
      (fun q => Vq q.val.val q.val.property) (fun q => hVq_open q.val.val q.val.property)
      hcov x.raw.k 2 two_exp_eb (fun _ y => Q'.expr ξ y i) (fun q => hVq_sob q.val.val q.val.property i)
      (fun y => Q.expr ξ y i) (fun _ => Filter.Eventually.of_forall fun _ => rfl)
    exact hres.1
  · -- Step 3: `IsFloerTail` on `c'` (identically `0` on `endStrip c'.cut`!)
    intro b
    have hzero : ∀ i, (fun y => x.raw.tubeExpr b (c'.tube b) ξ y i) =ᵐ[volume.restrict (endStrip c'.cut)]
        fun _ => (0 : ℝ) := by
      intro i
      have hmeas_strip : MeasurableSet (endStrip c'.cut) :=
        (isOpen_lt continuous_const (EuclideanSpace.proj (1 : Fin 2)).continuous).measurableSet
      filter_upwards [ae_restrict_mem hmeas_strip] with y hy
      have hy1 : |y₀ 1| + 4 * r + 1 ≤ |(reflectAt b y) 1| := by
        have hcut : |y₀ 1| + 4 * r + 1 ≤ c'.cut := (le_max_right c.cut _).trans hc'
        cases b with
        | true =>
          change |y₀ 1| + 4 * r + 1 ≤ |y 1|
          exact (hcut.trans (le_of_lt hy)).trans (le_abs_self _)
        | false =>
          have hr1 : (reflectAt false y) 1 = -(y 1) := by simp [reflectAt, planeDir]; ring
          rw [hr1, abs_neg]
          exact (hcut.trans (le_of_lt hy)).trans (le_abs_self _)
      have hξ0 : ξ (reflectAt b y) = 0 := by
        unfold ξ periodicBumpSection
        dsimp only
        split_ifs with hmem
        · exfalso
          have hd : |(reflectAt b y) 1 - y₀ 1| < 4 * r := by
            have h1 : |((reflectAt b y) - ((⌊(reflectAt b y) 0 - y₀ 0 + 1 / 2⌋ : ℤ) : ℝ) • planeDir 0) 1 - y₀ 1| ≤
                ‖((reflectAt b y) - ((⌊(reflectAt b y) 0 - y₀ 0 + 1 / 2⌋ : ℤ) : ℝ) • planeDir 0) - y₀‖ :=
              abs_coord_le_norm
                (((reflectAt b y) - ((⌊(reflectAt b y) 0 - y₀ 0 + 1 / 2⌋ : ℤ) : ℝ) • planeDir 0) - y₀) 1
            have h2 : ((reflectAt b y) - ((⌊(reflectAt b y) 0 - y₀ 0 + 1 / 2⌋ : ℤ) : ℝ) • planeDir 0) 1 =
                (reflectAt b y) 1 := by simp [planeDir, EuclideanSpace.single_apply]
            rw [h2] at h1
            exact h1.trans_lt (by rwa [← dist_eq_norm, ← mem_ball])
          have htri : |(reflectAt b y) 1| - |y₀ 1| ≤ |(reflectAt b y) 1 - y₀ 1| :=
            abs_sub_abs_le_abs_sub _ _
          linarith
        · rfl
      simp only [FloerCylinderInput.tubeExpr, hξ0, map_zero]
      rfl
    have hword_zero : ∀ (w : List PlaneCoord) (f : PlaneCoord → ℝ),
        f =ᵐ[volume.restrict (endStrip c'.cut)] (fun _ => (0 : ℝ)) →
        chartWeakDerivWord (endStrip c'.cut) w f (fun _ => 0) := by
      intro w
      induction w with
      | nil => intro f hf; exact hf
      | cons v w ih =>
        intro f hf
        have hloc0 : LocallyIntegrableOn (fun _ : PlaneCoord => (0 : ℝ)) (endStrip c'.cut) volume :=
          fun _ _ => ⟨Set.univ, Filter.univ_mem, integrableOn_zero⟩
        refine ⟨fun _ => 0, ih f hf, hloc0, hloc0, fun φ _ => ?_⟩
        simp only [zero_mul, integral_zero, neg_zero]
    refine ⟨fun _ _ _ => 0, fun i ab _ =>
      ⟨hword_zero _ _ (hzero i), fun _ => rfl, aestronglyMeasurable_const⟩, ?_⟩
    unfold floerTailJetPow
    simp only [sq, zero_mul, ENNReal.ofReal_zero, lintegral_zero, Finset.sum_const_zero,
      ENNReal.zero_lt_top]

/-- Local test sections in `W` realizing `e_j`, `(y 0 - y₀ 0) e_j`, `(y 1 - y₀ 1) e_j` on `ball y₀ (2 * r)`. -/
theorem exists_local_test_sections {x : FloerOperatorDatum} {W : Type}
    [NormedAddCommGroup W] [NormedSpace ℝ W] (ms : FloerSourceModel x W)
    (P : FloerPatch x.raw) {y₀ : PlaneCoord} (hy₀ : y₀ ∈ closure P.region) :
    ∃ (r : ℝ),
      0 < r ∧ 4 * r < 1 / 2 ∧ closedBall y₀ (4 * r) ⊆ (enlargePatch P).region ∧
      ∀ (φ : PlaneCoord → ℝ), ContDiff ℝ ∞ φ → ∀ j : Fin P.dim,
        ∃ (w : W) (ξ : FloerAlong x.raw), ms.rel w ξ ∧
          ∀ y ∈ ball y₀ (2 * r), (enlargePatch P).expr ξ y = φ y • (Pi.single j (1 : ℝ) : Fin P.dim → ℝ) := by
  let P' := enlargePatch P
  have hrel : IsChartRelCompact P.region P'.region := enlargePatch_relCompact P
  have hy₀' : y₀ ∈ P'.region := hrel.2 hy₀
  obtain ⟨ρ, hρ, hρsub⟩ := Metric.isOpen_iff.mp P'.isOpen_region y₀ hy₀'
  set r : ℝ := min (ρ / 5) (1 / 10) with hr_def
  have hr : 0 < r := lt_min (by positivity) (by norm_num)
  have hr4 : 4 * r < 1 / 2 := by
    have : r ≤ 1 / 10 := min_le_right _ _
    linarith
  have hcb : closedBall y₀ (4 * r) ⊆ P'.region := by
    have : r ≤ ρ / 5 := min_le_left _ _
    exact (closedBall_subset_ball (by linarith)).trans hρsub
  refine ⟨r, hr, hr4, hcb, fun φ hφ j => ?_⟩
  let ξ := periodicBumpSection x.raw P' y₀ r φ j
  have hmem := periodicBumpSection_mem_sourceCarrier x ms.choice P' hr hr4 hcb hφ j
  obtain ⟨w, hw⟩ := ms.isRealization.surj ξ hmem
  refine ⟨w, ξ, hw, fun y hy => ?_⟩
  rw [periodicBumpSection_expr_on_ball hr4 (ball_subset_closedBall.trans hcb) φ j
    (ball_subset_ball (by linarith) hy), localBump_eq_one hr (ball_subset_closedBall hy), one_mul]

end LocalTestSections

/-! ### Section 3: Local `W^{k,2}` Leibniz rule for `FloerWeakEquation` -/

section WeakLeibniz

private theorem weakDerivUnique_ae' {U : Set PlaneCoord} (hU : IsOpen U) (v : PlaneCoord)
    {f₁ f₂ g₁ g₂ : PlaneCoord → ℝ} (hf : f₁ =ᵐ[volume.restrict U] f₂)
    (h1 : chartWeakDeriv U v f₁ g₁) (h2 : chartWeakDeriv U v f₂ g₂) :
    g₁ =ᵐ[volume.restrict U] g₂ :=
  weakWordUnique_ae U hU [v] f₁ f₂ g₁ g₂ hf ⟨f₁, EventuallyEq.rfl, h1⟩ ⟨f₂, EventuallyEq.rfl, h2⟩

/-- Local linear-combination Leibniz rule for `FloerWeakEquation C .trajectory` on nested balls
`B' = ball y₀ r₁ ⋐ B = ball y₀ r₂ ⊆ P.region`. -/
theorem floerWeakEquation_local_leibniz {X : FloerCylinderInput} (hk : 4 ≤ X.k)
    (C : FloerConnectionData X) (P : FloerPatch X)
    {y₀ : PlaneCoord} {r₁ r₂ : ℝ} (hr₁ : 0 < r₁) (hr₁₂ : r₁ < r₂)
    (hBsub : closedBall y₀ r₂ ⊆ P.region)
    {ι : Type*} [Fintype ι]
    (ξ : ι → FloerAlong X) (η : ι → FloerForms X)
    (ξ' : FloerAlong X) (η' : FloerForms X)
    (g : ι → PlaneCoord → ℝ) (Gg : ι → ℕ × ℕ → PlaneCoord → ℝ)
    (hξ_eq : ∀ l, FloerWeakEquation C .trajectory (ξ l) (η l))
    (hξ'_eq : FloerWeakEquation C .trajectory ξ' η')
    (hξ_sob : ∀ l, IsChartSobolevVec P.region X.k 2 (P.expr (ξ l)))
    (hg_jet : ∀ l, HasChartWeakJet (ball y₀ r₂) X.k 2 (g l) (Gg l))
    (hcomb : ξ' =ᵐ[volume.restrict (ball y₀ r₂)] fun y => ∑ l, g l y • ξ l y) :
    ∀ᵐ y ∂(volume.restrict (ball y₀ r₁)),
      (2 : ℝ) • X.toCoords P.base (X.liftMap y) (η' y (planeDir 1)) =
        (∑ l, g l y • ((2 : ℝ) • X.toCoords P.base (X.liftMap y) (η l y (planeDir 1)))) +
        (∑ l, Gg l (0, 1) y • P.vCoord (ξ l) y) +
        (∑ l, Gg l (1, 0) y • X.complexAt (floerTS y).2 P.base (P.uCoord y) (P.vCoord (ξ l) y)) := by
  let B := ball y₀ r₂
  let B' := ball y₀ r₁
  have hB'B : B' ⊆ B := ball_subset_ball hr₁₂.le
  have hBP : B ⊆ P.region := ball_subset_closedBall.trans hBsub
  have hrel : IsChartRelCompact B' B := by
    rw [IsChartRelCompact, closure_ball y₀ hr₁.ne']
    exact ⟨isCompact_closedBall _ _, closedBall_subset_ball hr₁₂⟩
  -- Build the restricted patch `P'` on `B'`
  let P' : FloerPatch X :=
    { base := P.base
      dim := P.dim
      frame := P.frame
      region := B'
      isOpen_region := isOpen_ball
      isCompact_closure := by rw [closure_ball y₀ hr₁.ne']; exact isCompact_closedBall _ _
      inPatch := fun y hy => P.inPatch (subset_closure (hBsub (by
        rw [closure_ball y₀ hr₁.ne'] at hy; exact closedBall_subset_closedBall hr₁₂.le hy))) }
  -- Extract first jets `U, V_l` on `P'` (using the common `U` from `hξ'_eq P'`)
  obtain ⟨U, V'₀, hU_wc, _⟩ := (hξ'_eq P').1
  have hVl_ex : ∀ l, ∃ V : FloerColumns X, P'.IsFirstJet (ξ l) U V := by
    intro l
    obtain ⟨_, V, _, hV⟩ := (hξ_eq l P').1
    exact ⟨V, hU_wc, hV⟩
  choose V hV_jet using hVl_ex
  -- Extract weak `W^{k,2}` jets of `P.expr (ξ l)` on `B`
  have hGξ_ex : ∀ l i, ∃ G, HasChartWeakJet B X.k 2 (fun y => P.expr (ξ l) y i) G := fun l i =>
    isChartSobolevVec_restrict (ι := Unit) P.region B isOpen_ball hBP X.k 2
      (f := fun y _ => P.expr (ξ l) y i) (fun _ => hξ_sob l i) ()
  choose Gξ hGξ using hGξ_ex
  -- Show `P.frame (V l d y) i =ᵐ[B'] Gξ l i (if d = 0 then (1, 0) else (0, 1)) y`
  have hV_eq_G : ∀ l (d : Fin 2) (i : Fin P.dim),
      (fun y => P.frame (V l d y) i) =ᵐ[volume.restrict B']
        Gξ l i (if d = 0 then (1, 0) else (0, 1)) := by
    intro l d i
    have hmem1 : (0, 0) ∈ chartMultiIndices X.k := by simp [chartMultiIndices]
    have hGξ' : HasChartWeakJet B ((X.k - 1) + 1) 2 (fun y => P.expr (ξ l) y i) (Gξ l i) := by
      rw [Nat.sub_add_cancel (by omega)]; exact hGξ l i
    have hstep := weakJet_deriv_step isOpen_ball (k := X.k - 1) hGξ' 0 0 (by omega)
    have h0_ae : (fun y => P.expr (ξ l) y i) =ᵐ[volume.restrict B'] Gξ l i (0, 0) :=
      ae_restrict_of_ae_restrict_of_subset hB'B (hGξ l i (0, 0) hmem1).1
    have hd_G : chartWeakDeriv B' (planeDir d) (fun y => P.expr (ξ l) y i)
        (Gξ l i (if d = 0 then (1, 0) else (0, 1))) := by
      fin_cases d
      · exact ImplicitAtlas.Impl.Full.XP.TerminalAnalysis.RecoveredFredholm.Elliptic.Local.Regularity.Bootstrap.deriv_congr
          (ImplicitAtlas.Impl.Full.XP.TerminalAnalysis.RecoveredFredholm.Elliptic.Local.Regularity.Base.weakDeriv_mono
            hB'B hstep.1) h0_ae.symm EventuallyEq.rfl
      · exact ImplicitAtlas.Impl.Full.XP.TerminalAnalysis.RecoveredFredholm.Elliptic.Local.Regularity.Bootstrap.deriv_congr
          (ImplicitAtlas.Impl.Full.XP.TerminalAnalysis.RecoveredFredholm.Elliptic.Local.Regularity.Base.weakDeriv_mono
            hB'B hstep.2) h0_ae.symm EventuallyEq.rfl
    have hd_V : chartWeakDeriv B' (planeDir d) (fun y => P.expr (ξ l) y i) (fun y => P.frame (V l d y) i) :=
      (hV_jet l).2 d i
    exact weakDerivUnique_ae' isOpen_ball (planeDir d) EventuallyEq.rfl hd_V hd_G
  -- Construct the Leibniz weak first jet `V'` of `ξ'` on `P'`!
  let V' : FloerColumns X := fun d y =>
    ∑ l, (g l y • V l d y + Gg l (if d = 0 then (1, 0) else (0, 1)) y • P.vCoord (ξ l) y)
  have hV'_wc : P'.WeakColumns (P'.vCoord ξ') V' := by
    intro d i
    -- Use `chartWeakLeibnizMultiAllocated` for each `l` and sum over `l`!
    have hterm : ∀ l : ι, chartWeakDeriv B' (planeDir d)
        (fun y => g l y * P.expr (ξ l) y i)
        (fun y => g l y * P.frame (V l d y) i +
          Gg l (if d = 0 then (1, 0) else (0, 1)) y * P.expr (ξ l) y i) := by
      intro l
      let α : ℕ × ℕ := if d = 0 then (1, 0) else (0, 1)
      have hα_le : α.1 + α.2 ≤ X.k - 1 := by fin_cases d <;> simp [α] <;> omega
      have halloc := allocatedHolder_two isOpen_ball isOpen_ball hrel X.k hk
        (g l) (fun y => P.expr (ξ l) y i) (Gg l) (Gξ l i) (hg_jet l) (hGξ l i) α hα_le
      have hleib := (ImplicitAtlas.Impl.Full.XP.TerminalAnalysis.RecoveredFredholm.SectionExp.Product.Leibniz.chartWeakLeibnizMultiAllocated
        B B' isOpen_ball isOpen_ball hrel 2 (by norm_num) 2 two_exp_eb (fun _ => X.k)
        ![g l, fun y => P.expr (ξ l) y i] ![Gg l, Gξ l i]
        (fun k => by fin_cases k; exact hg_jet l; exact hGξ l i) α (fun _ => by fin_cases d <;> simp [α] <;> omega)
        _ halloc).1
      have hprod : (fun y => ∏ k : Fin 2, ![g l, fun y => P.expr (ξ l) y i] k y) =
          fun y => g l y * P.expr (ξ l) y i := by funext y; simp [Fin.prod_univ_two]
      rw [hprod] at hleib
      -- Unpack `chartWeakDerivMulti B' α` (order 1) into `chartWeakDeriv B' (planeDir d)`!
      have hword_d : chartDirectionWord α = [planeDir d] := by fin_cases d <;> rfl
      unfold chartWeakDerivMulti at hleib
      rw [hword_d] at hleib
      rcases hleib with ⟨k', hk', hd'⟩
      have hdw : chartWeakDeriv B' (planeDir d) (fun y => g l y * P.expr (ξ l) y i)
          (ImplicitAtlas.Impl.Full.XP.TerminalAnalysis.RecoveredFredholm.SectionExp.Product.Leibniz.multiLeibnizJet
            2 ![Gg l, Gξ l i] α) :=
        ImplicitAtlas.Impl.Full.XP.TerminalAnalysis.RecoveredFredholm.Elliptic.Local.Regularity.Bootstrap.deriv_congr
          hd' hk'.symm EventuallyEq.rfl
      -- Compute `multiLeibnizJet 2 ![Gg l, Gξ l i] α` explicitly for `α = (1, 0)` or `(0, 1)`!
      have hmem0 : (0, 0) ∈ chartMultiIndices X.k := by simp [chartMultiIndices]
      have hg0 : g l =ᵐ[volume.restrict B'] Gg l (0, 0) :=
        ae_restrict_of_ae_restrict_of_subset hB'B (hg_jet l (0, 0) hmem0).1
      have hξ0 : (fun y => P.expr (ξ l) y i) =ᵐ[volume.restrict B'] Gξ l i (0, 0) :=
        ae_restrict_of_ae_restrict_of_subset hB'B (hGξ l i (0, 0) hmem0).1
      have hml_ae : ImplicitAtlas.Impl.Full.XP.TerminalAnalysis.RecoveredFredholm.SectionExp.Product.Leibniz.multiLeibnizJet
          2 ![Gg l, Gξ l i] α =ᵐ[volume.restrict B']
          fun y => g l y * P.frame (V l d y) i + Gg l α y * P.expr (ξ l) y i := by
        filter_upwards [hg0, hξ0, hV_eq_G l d i] with y hyg hyξ hyV
        have hcalc : ImplicitAtlas.Impl.Full.XP.TerminalAnalysis.RecoveredFredholm.SectionExp.Product.Leibniz.multiLeibnizJet
            2 ![Gg l, Gξ l i] α y =
            Gg l α y * Gξ l i (0, 0) y + Gg l (0, 0) y * Gξ l i α y := by
          fin_cases d <;>
            simp [α, ImplicitAtlas.Impl.Full.XP.TerminalAnalysis.RecoveredFredholm.SectionExp.Product.Leibniz.multiLeibnizJet,
              ImplicitAtlas.Impl.Full.XP.TerminalAnalysis.RecoveredFredholm.SectionExp.Product.Leibniz.leibnizAllocations,
              ImplicitAtlas.Impl.Full.XP.TerminalAnalysis.RecoveredFredholm.SectionExp.Product.Leibniz.onesAllocations,
              ImplicitAtlas.Impl.Full.XP.TerminalAnalysis.RecoveredFredholm.SectionExp.Product.Leibniz.extendAllocations,
              ImplicitAtlas.Impl.Full.XP.TerminalAnalysis.RecoveredFredholm.SectionExp.Product.Leibniz.bumpAllocation,
              Fin.prod_univ_two, List.ofFn_succ, Fin.succ_zero_eq_one, List.ofFn_zero]
        rw [hcalc, ← hyg, ← hyξ, ← hyV]; ring
      exact ImplicitAtlas.Impl.Full.XP.TerminalAnalysis.RecoveredFredholm.Elliptic.Local.Regularity.Bootstrap.deriv_congr
        hdw EventuallyEq.rfl hml_ae
    have hsum := chartWeakDeriv_finset_sum Finset.univ isOpen_ball _ _ fun l _ => hterm l
    have hcomb_expr : (fun y => P'.frame (P'.vCoord ξ' y) i) =ᵐ[volume.restrict B']
        fun y => ∑ l, g l y * P.expr (ξ l) y i := by
      filter_upwards [ae_restrict_of_ae_restrict_of_subset hB'B hcomb] with y hy
      simp only [FloerPatch.vCoord, FloerPatch.expr, P']
      rw [hy]
      simp only [map_sum, _root_.map_smul, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
      rfl
    have hV'_expr : (fun y => P'.frame (V' d y) i) =
        fun y => ∑ l, (g l y * P.frame (V l d y) i +
          Gg l (if d = 0 then (1, 0) else (0, 1)) y * P.expr (ξ l) y i) := by
      funext y
      simp only [V', P', map_sum, map_add, _root_.map_smul, Finset.sum_apply, Pi.add_apply,
        Pi.smul_apply, smul_eq_mul, FloerPatch.vCoord_frame]
    rw [hV'_expr]
    exact ImplicitAtlas.Impl.Full.XP.TerminalAnalysis.RecoveredFredholm.Elliptic.Local.Regularity.Bootstrap.deriv_congr
      hsum hcomb_expr.symm EventuallyEq.rfl
  -- Now apply `FloerPatch.DerivativeFormula.axis` to `ξ'` and each `ξ l` on `P'`!
  have hax' := ((hξ'_eq P').2 U V' ⟨hU_wc, hV'_wc⟩).axis
  have hax_l : ∀ l, ∀ᵐ y ∂(volume.restrict B'),
      let L := floerPrincipalTensor C .trajectory P.base (floerTS y) (P.uCoord y)
        (P.vCoord (ξ l) y) (FloerColumns.atPoint (F := X) U y) (FloerColumns.atPoint (F := X) (V l) y)
      (2 : ℝ) • X.toCoords P.base (X.liftMap y) (η l y (planeDir 1)) =
        L (0, 1) + X.complexAt (floerTS y).2 P.base (P.uCoord y) (L (1, 0)) := fun l =>
    ((hξ_eq l P').2 U (V l) (hV_jet l)).axis
  filter_upwards [hax', ae_all_iff.mpr hax_l, ae_restrict_of_ae_restrict_of_subset hB'B hcomb] with y hy' hyl hyc
  -- Compute `L' v` using `floerPrincipalTensor_apply`!
  have hv_comb : P.vCoord ξ' y = ∑ l, g l y • P.vCoord (ξ l) y := by
    simp only [FloerPatch.vCoord, hyc, map_sum, _root_.map_smul]
  have hV'_at : ∀ v : ℝ × ℝ, FloerColumns.atPoint (F := X) V' y v =
      (∑ l, g l y • FloerColumns.atPoint (F := X) (V l) y v) +
      (∑ l, (v.1 * Gg l (1, 0) y + v.2 * Gg l (0, 1) y) • P.vCoord (ξ l) y) := by
    intro v
    change v.1 • V' 0 y + v.2 • V' 1 y =
      (∑ l, g l y • (v.1 • V l 0 y + v.2 • V l 1 y)) +
      (∑ l, (v.1 * Gg l (1, 0) y + v.2 * Gg l (0, 1) y) • P.vCoord (ξ l) y)
    simp only [V', Fin.isValue, ↓reduceIte, one_ne_zero, Finset.smul_sum, smul_add,
      Finset.sum_add_distrib, add_smul, smul_smul, mul_comm v.1, mul_comm v.2]
    abel
  have hL'_eq : ∀ v : ℝ × ℝ,
      floerPrincipalTensor C .trajectory P.base (floerTS y) (P.uCoord y)
        (P.vCoord ξ' y) (FloerColumns.atPoint (F := X) U y) (FloerColumns.atPoint (F := X) V' y) v =
      (∑ l, g l y • floerPrincipalTensor C .trajectory P.base (floerTS y) (P.uCoord y)
        (P.vCoord (ξ l) y) (FloerColumns.atPoint (F := X) U y) (FloerColumns.atPoint (F := X) (V l) y) v) +
      (∑ l, (v.1 * Gg l (1, 0) y + v.2 * Gg l (0, 1) y) • P.vCoord (ξ l) y) := by
    intro v
    simp only [floerPrincipalTensor_apply, hv_comb, hV'_at, map_sum, _root_.map_smul,
      ContinuousLinearMap.sum_apply, ContinuousLinearMap.smul_apply,
      Finset.smul_sum, smul_add, Finset.sum_add_distrib]
    have hcomm : ∀ (a b : ℝ) (z : X.target.E), a • (b • z) = b • (a • z) := fun a b z => by
      rw [smul_smul, smul_smul, mul_comm]
    simp_rw [hcomm v.1 (g _ y), hcomm (FloerHamiltonianConvention.coeff .trajectory) (g _ y)]
    abel
  change (2 : ℝ) • X.toCoords P.base (X.liftMap y) (η' y (planeDir 1)) =
    floerPrincipalTensor C .trajectory P.base (floerTS y) (P.uCoord y) (P.vCoord ξ' y)
      (FloerColumns.atPoint (F := X) U y) (FloerColumns.atPoint (F := X) V' y) (0, 1) +
    X.complexAt (floerTS y).2 P.base (P.uCoord y)
      (floerPrincipalTensor C .trajectory P.base (floerTS y) (P.uCoord y) (P.vCoord ξ' y)
        (FloerColumns.atPoint (F := X) U y) (FloerColumns.atPoint (F := X) V' y) (1, 0)) at hy'
  rw [hy', hL'_eq (0, 1), hL'_eq (1, 0)]
  simp only [zero_mul, one_mul, zero_add, add_zero, map_add, map_sum, _root_.map_smul,
    Finset.smul_sum, smul_add, Finset.sum_add_distrib]
  have hyl' : ∀ l, (2 : ℝ) • X.toCoords P.base (X.liftMap y) (η l y (planeDir 1)) =
      floerPrincipalTensor C .trajectory P.base (floerTS y) (P.uCoord y)
        (P.vCoord (ξ l) y) (FloerColumns.atPoint (F := X) U y) (FloerColumns.atPoint (F := X) (V l) y) (0, 1) +
      X.complexAt (floerTS y).2 P.base (P.uCoord y)
        (floerPrincipalTensor C .trajectory P.base (floerTS y) (P.uCoord y)
          (P.vCoord (ξ l) y) (FloerColumns.atPoint (F := X) U y) (FloerColumns.atPoint (F := X) (V l) y) (1, 0)) :=
    fun l => hyl l
  simp_rw [hyl', smul_add, Finset.sum_add_distrib]
  abel

end WeakLeibniz

/-! ### Section 4: Local PDE extraction and bootstrap on a ball around `y₀ ∈ closure P.region` -/

section LocalBallBootstrap

/-- Uniform patch norm bound for `FloerTargetModel` on any `FloerPatch`. -/
private theorem targetModel_patch_norm_bound {x : FloerOperatorDatum} {Y : Type}
    [NormedAddCommGroup Y] [NormedSpace ℝ Y] (mt : FloerTargetModel x Y) (P : FloerPatch x.raw) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (v : Y) (η : FloerForms x.raw), mt.rel v η →
      chartSobolevNormVec P.region (x.raw.k - 1) 2 (P.expr (fun y => η y (planeDir 1))) ≤ C * ‖v‖ := by
  let c' := addPatchChoice mt.choice P
  have hsec : FloerSectionAnalysis := FloerLinearization.proved.2.2.2.2.1
  obtain ⟨Y', _, _, _, m', hm'⟩ := hsec.2.2.1 x c'
  obtain ⟨e, he, _⟩ := hsec.2.2.2.2.1 x Y Y' mt m'
  refine ⟨‖e.toContinuousLinearMap‖, norm_nonneg _, fun v η hη => ?_⟩
  have hn' := m'.isRealization.norm_rep (e v) η (he v η hη)
  rw [hm'] at hn'
  have hle_sum : chartSobolevNormVec P.region (x.raw.k - 1) 2
      (P.expr (fun y => η y (planeDir 1))) ≤ c'.targetNorm η := by
    have h1 : chartSobolevNormVec P.region (x.raw.k - 1) 2
        (P.expr (fun y => η y (planeDir 1))) ≤
        ∑ j : Fin c'.m, chartSobolevNormVec (c'.patch j).region (x.raw.k - 1) 2
          ((c'.patch j).expr (fun y => η y (planeDir 1))) := by
      have hsing := Finset.single_le_sum (f := fun j : Fin c'.m =>
          chartSobolevNormVec (c'.patch j).region (x.raw.k - 1) 2
            ((c'.patch j).expr (fun y => η y (planeDir 1))))
        (fun _ _ => Finset.sum_nonneg fun _ _ => ENNReal.toReal_nonneg)
        (Finset.mem_univ (Fin.last mt.choice.m))
      have hlast : Fin.snoc (α := fun _ => FloerPatch x.raw) mt.choice.patch P (Fin.last mt.choice.m) = P :=
        by simp [Fin.snoc_last]
      dsimp only [c', addPatchChoice] at hsing
      rw [hlast] at hsing
      exact hsing
    have h2 : (∑ j : Fin c'.m, chartSobolevNormVec (c'.patch j).region (x.raw.k - 1) 2
          ((c'.patch j).expr (fun y => η y (planeDir 1)))) ≤
        c'.alongNorm (x.raw.k - 1) x.raw.δ (fun y => η y (planeDir 1)) := by
      unfold FloerNormChoice.alongNorm
      exact le_add_of_nonneg_right (Finset.sum_nonneg fun _ _ => ENNReal.toReal_nonneg)
    exact (h1.trans h2).trans (FloerModels.targetNorm_component c' η 1)
  calc chartSobolevNormVec P.region (x.raw.k - 1) 2 (P.expr (fun y => η y (planeDir 1)))
      ≤ c'.targetNorm η := hle_sum
    _ = ‖e v‖ := hn'.symm
    _ ≤ ‖e.toContinuousLinearMap‖ * ‖v‖ := e.toContinuousLinearMap.le_opNorm v

/-- Matrix entry accessor for a `PatchFibreMatrix`. -/
private def matOfCLM {d : ℕ} (L : (Fin d → ℝ) →L[ℝ] (Fin d → ℝ)) : Matrix (Fin d) (Fin d) ℝ :=
  fun i j => L (Pi.single j 1) i

private theorem matOfCLM_mulVec {d : ℕ} (L : (Fin d → ℝ) →L[ℝ] (Fin d → ℝ)) (v : Fin d → ℝ) :
    (matOfCLM L).mulVec v = L v := by
  ext i
  have hv : v = ∑ j : Fin d, v j • (Pi.single j (1 : ℝ) : Fin d → ℝ) := by
    ext k; simp [Finset.sum_apply, Pi.single_apply]
  conv_rhs => rw [hv]
  simp only [Matrix.mulVec, dotProduct, matOfCLM, map_sum, _root_.map_smul, Finset.sum_apply,
    Pi.smul_apply, smul_eq_mul, mul_comm]

private theorem matOfCLM_comp {d : ℕ} (L₁ L₂ : (Fin d → ℝ) →L[ℝ] (Fin d → ℝ)) :
    matOfCLM (L₁.comp L₂) = matOfCLM L₁ * matOfCLM L₂ := by
  ext i j
  have h := congrFun (matOfCLM_mulVec L₁ (L₂ (Pi.single j 1))) i
  simpa only [matOfCLM, ContinuousLinearMap.comp_apply, Matrix.mul_apply, Matrix.mulVec, dotProduct] using h.symm

private theorem matOfCLM_id (d : ℕ) :
    matOfCLM (ContinuousLinearMap.id ℝ (Fin d → ℝ)) = (1 : Matrix (Fin d) (Fin d) ℝ) := by
  ext i j; simp [matOfCLM, Pi.single_apply, Matrix.one_apply, eq_comm]

private theorem matOfCLM_inv {d : ℕ} (L : (Fin d → ℝ) ≃L[ℝ] (Fin d → ℝ)) :
    matOfCLM (L.symm : (Fin d → ℝ) →L[ℝ] (Fin d → ℝ)) = (matOfCLM (L : (Fin d → ℝ) →L[ℝ] (Fin d → ℝ)))⁻¹ := by
  have h1 : matOfCLM (L : (Fin d → ℝ) →L[ℝ] (Fin d → ℝ)) *
      matOfCLM (L.symm : (Fin d → ℝ) →L[ℝ] (Fin d → ℝ)) = 1 := by
    rw [← matOfCLM_comp]
    have hc : (L : (Fin d → ℝ) →L[ℝ] (Fin d → ℝ)).comp (L.symm : (Fin d → ℝ) →L[ℝ] (Fin d → ℝ)) =
        ContinuousLinearMap.id ℝ (Fin d → ℝ) := by ext v; simp
    rw [hc, matOfCLM_id]
  exact (Matrix.inv_eq_right_inv h1).symm

/-- Helper: `patchFibreMatrix P` as a `Matrix (Fin P.dim) (Fin P.dim) ℝ`. -/
private def patchMat {X : FloerCylinderInput} (P : FloerPatch X)
    (σ : PlaneCoord → (X.target.E →L[ℝ] X.target.E)) (y : PlaneCoord) :
    Matrix (Fin P.dim) (Fin P.dim) ℝ :=
  matOfCLM (patchFibreMatrix P σ y)

private theorem patchMat_mulVec_expr {X : FloerCylinderInput} (P : FloerPatch X)
    (σ : PlaneCoord → (X.target.E →L[ℝ] X.target.E)) (ξ : FloerAlong X)
    {y : PlaneCoord} (hy : X.liftMap y ∈ (extChartAt X.target.I P.base).source) :
    (patchMat P σ y).mulVec (P.expr ξ y) = P.expr (fun z => σ z (ξ z)) y := by
  rw [patchMat, matOfCLM_mulVec]
  unfold patchFibreMatrix FloerPatch.expr floerFibreCoord
  simp only [ContinuousLinearMap.comp_apply, ContinuousLinearEquiv.coe_coe,
    ContinuousLinearEquiv.symm_apply_apply]
  have hinv := DFunLike.congr_fun
    (mfderiv_extChartAt_symm_comp' P.base (X.liftMap y) hy) (ξ y)
  change P.frame (X.toCoords P.base (X.liftMap y) (σ y
    ((mfderiv 𝓘(ℝ, X.target.E) X.target.I (extChartAt X.target.I P.base).symm
      (extChartAt X.target.I P.base (X.liftMap y))).comp
      (mfderiv X.target.I 𝓘(ℝ, X.target.E) (extChartAt X.target.I P.base) (X.liftMap y)) (ξ y)))) = _
  rw [hinv]
  rfl

/-- Weak jet for an affine coordinate function `y ↦ y dir - y₀ dir` on a ball, with exact
first derivatives `(1, 0)` and `(0, 1)`. -/
private theorem hasChartWeakJet_coord_sub {y₀ : PlaneCoord} {r : ℝ} (hr : 0 < r) (k : ℕ) (hk : 4 ≤ k)
    (dir : Fin 2) :
    ∃ G : ℕ × ℕ → PlaneCoord → ℝ,
      HasChartWeakJet (ball y₀ r) k 2 (fun y => y dir - y₀ dir) G ∧
      G (1, 0) =ᵐ[volume.restrict (ball y₀ r)] (fun _ => if dir = 0 then 1 else 0) ∧
      G (0, 1) =ᵐ[volume.restrict (ball y₀ r)] (fun _ => if dir = 1 then 1 else 0) := by
  have hcd : ContDiff ℝ ∞ (fun y : PlaneCoord => y dir - y₀ dir) :=
    ((EuclideanSpace.proj dir : PlaneCoord →L[ℝ] ℝ).contDiff).sub contDiff_const
  obtain ⟨G, hG⟩ := contDiff_isChartSobolev_of_compact_closure isOpen_ball
    (by rw [closure_ball y₀ hr.ne']; exact isCompact_closedBall _ _) k hcd
  have h00 : (fun y : PlaneCoord => y dir - y₀ dir) =ᵐ[volume.restrict (ball y₀ r)] G (0, 0) :=
    (hG (0, 0) (by simp [chartMultiIndices])).1
  have hG' : HasChartWeakJet (ball y₀ r) ((k - 1) + 1) 2 (fun y => y dir - y₀ dir) G := by
    rw [Nat.sub_add_cancel (by omega)]; exact hG
  have hstep := weakJet_deriv_step isOpen_ball (k := k - 1) hG' 0 0 (by omega)
  have hcd1 : ContDiffOn ℝ (1 : ℕ) (fun y : PlaneCoord => y dir - y₀ dir) (ball y₀ r) :=
    (hcd.of_le (by simp)).contDiffOn
  have hcl : ∀ d' : Fin 2, chartWeakDeriv (ball y₀ r) (planeDir d')
      (fun y => y dir - y₀ dir) (fun _ => if dir = d' then 1 else 0) := by
    intro d'
    have h1 := ImplicitAtlas.Impl.Full.XP.TerminalAnalysis.RecoveredFredholm.Elliptic.Normalization.extClassical_weak
      (v := planeDir d') isOpen_ball hcd1
    have hfd : (fun y : PlaneCoord => fderiv ℝ (fun z : PlaneCoord => z dir - y₀ dir) y (planeDir d')) =
        fun _ => if dir = d' then 1 else 0 := by
      funext y
      change fderiv ℝ (fun z : PlaneCoord => (EuclideanSpace.proj dir : PlaneCoord →L[ℝ] ℝ) z - y₀ dir) y (planeDir d') = _
      have hd := ((EuclideanSpace.proj dir : PlaneCoord →L[ℝ] ℝ).hasFDerivAt.sub
        (hasFDerivAt_const (y₀ dir) y)).fderiv
      rw [hd]
      show (planeDir d') dir - 0 = if dir = d' then 1 else 0
      simp only [sub_zero, planeDir, EuclideanSpace.single_apply, eq_comm]
    rwa [hfd] at h1
  refine ⟨G, hG, ?_, ?_⟩
  · exact weakDerivUnique_ae' isOpen_ball (planeDir 0) h00.symm hstep.1 (hcl 0)
  · exact weakDerivUnique_ae' isOpen_ball (planeDir 1) h00.symm hstep.2 (hcl 1)

/-- Local `J_P` matrix in a patch frame satisfies `J_P(y₀)² = -1`. -/
private theorem local_J_P_sq {X₀ : FloerCylinderInput} (P' : FloerPatch X₀)
    {y₀ : PlaneCoord} {r : ℝ} (hr : 0 < r) (hcb : closedBall y₀ (4 * r) ⊆ P'.region) :
    let J_P : PlaneCoord → Matrix (Fin P'.dim) (Fin P'.dim) ℝ := fun y =>
      matOfCLM (P'.frame.toContinuousLinearMap.comp
        ((X₀.complexAt (floerTS y).2 P'.base (P'.uCoord y)).comp P'.frame.symm.toContinuousLinearMap))
    J_P y₀ * J_P y₀ = -1 := by
  intro J_P
  have hy₀_mem : X₀.liftMap y₀ ∈ (extChartAt X₀.target.I P'.base).source :=
    P'.inPatch (subset_closure (hcb (mem_closedBall_self (by positivity))))
  have hcsq : (X₀.complexAt (floerTS y₀).2 P'.base (P'.uCoord y₀)).comp
      (X₀.complexAt (floerTS y₀).2 P'.base (P'.uCoord y₀)) = -(ContinuousLinearMap.id ℝ X₀.target.E) := by
    ext v
    unfold FloerCylinderInput.complexAt FloerPatch.uCoord FloerCylinderInput.localMap
    simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.neg_apply, ContinuousLinearMap.id_apply]
    have hleft : (X₀.localChart P'.base).symm (X₀.localChart P'.base (X₀.liftMap y₀)) = X₀.liftMap y₀ :=
      (extChartAt X₀.target.I P'.base).left_inv hy₀_mem
    have h1 := DFunLike.congr_fun
      (mfderiv_extChartAt_symm_comp' P'.base (X₀.liftMap y₀) hy₀_mem)
      (((X₀.path.J (floerTS y₀).2).endo (X₀.liftMap y₀))
        (X₀.fromCoords P'.base (extChartAt X₀.target.I P'.base (X₀.liftMap y₀)) v))
    have h2 := DFunLike.congr_fun
      (mfderiv_extChartAt_comp_symm' P'.base (X₀.liftMap y₀) hy₀_mem) v
    change X₀.toCoords P'.base _ (((X₀.path.J (floerTS y₀).2).endo _)
      (X₀.fromCoords P'.base (extChartAt X₀.target.I P'.base (X₀.liftMap y₀))
        (X₀.toCoords P'.base _ (((X₀.path.J (floerTS y₀).2).endo _)
          (X₀.fromCoords P'.base (extChartAt X₀.target.I P'.base (X₀.liftMap y₀)) v))))) = -v
    rw [hleft]
    change X₀.toCoords P'.base (X₀.liftMap y₀) (((X₀.path.J (floerTS y₀).2).endo (X₀.liftMap y₀))
      (((mfderiv 𝓘(ℝ, X₀.target.E) X₀.target.I (extChartAt X₀.target.I P'.base).symm (extChartAt X₀.target.I P'.base (X₀.liftMap y₀))).comp
        (mfderiv X₀.target.I 𝓘(ℝ, X₀.target.E) (extChartAt X₀.target.I P'.base) (X₀.liftMap y₀)))
        (((X₀.path.J (floerTS y₀).2).endo (X₀.liftMap y₀))
          (X₀.fromCoords P'.base (extChartAt X₀.target.I P'.base (X₀.liftMap y₀)) v)))) = -v
    have h1' : ((mfderiv 𝓘(ℝ, X₀.target.E) X₀.target.I (extChartAt X₀.target.I P'.base).symm
          (extChartAt X₀.target.I P'.base (X₀.liftMap y₀))).comp
        (mfderiv X₀.target.I 𝓘(ℝ, X₀.target.E) (extChartAt X₀.target.I P'.base) (X₀.liftMap y₀)))
        (((X₀.path.J (floerTS y₀).2).endo (X₀.liftMap y₀))
          (X₀.fromCoords P'.base (extChartAt X₀.target.I P'.base (X₀.liftMap y₀)) v)) =
        ((X₀.path.J (floerTS y₀).2).endo (X₀.liftMap y₀))
          (X₀.fromCoords P'.base (extChartAt X₀.target.I P'.base (X₀.liftMap y₀)) v) := by
      simpa only [ContinuousLinearMap.id_apply] using h1
    rw [h1', (X₀.path.J (floerTS y₀).2).sq, map_neg]
    exact congrArg Neg.neg h2
  rw [← matOfCLM_comp]
  have hcc : (P'.frame.toContinuousLinearMap.comp
      ((X₀.complexAt (floerTS y₀).2 P'.base (P'.uCoord y₀)).comp P'.frame.symm.toContinuousLinearMap)).comp
      (P'.frame.toContinuousLinearMap.comp
      ((X₀.complexAt (floerTS y₀).2 P'.base (P'.uCoord y₀)).comp P'.frame.symm.toContinuousLinearMap)) =
      -(ContinuousLinearMap.id ℝ (Fin P'.dim → ℝ)) := by
    ext v
    have hv := DFunLike.congr_fun hcsq (P'.frame.symm v)
    simp only [ContinuousLinearMap.comp_apply, ContinuousLinearEquiv.coe_coe,
      ContinuousLinearEquiv.symm_apply_apply, ContinuousLinearMap.neg_apply,
      ContinuousLinearMap.id_apply] at hv ⊢
    rw [hv, map_neg, P'.frame.apply_symm_apply]
  rw [hcc]
  ext i j; simp [matOfCLM, Pi.single_apply, Matrix.one_apply, eq_comm]

set_option maxHeartbeats 1200000 in
/-- Local `J_P` matrix in a patch frame is continuous on `ball y₀ (7 * r / 4)`. -/
private theorem local_J_P_cont {X₀ : FloerCylinderInput} (P' : FloerPatch X₀)
    {y₀ : PlaneCoord} {r : ℝ} (hr : 0 < r) (hcb : closedBall y₀ (4 * r) ⊆ P'.region) :
    let J_P : PlaneCoord → Matrix (Fin P'.dim) (Fin P'.dim) ℝ := fun y =>
      matOfCLM (P'.frame.toContinuousLinearMap.comp
        ((X₀.complexAt (floerTS y).2 P'.base (P'.uCoord y)).comp P'.frame.symm.toContinuousLinearMap))
    ∀ i j, ContinuousOn (fun y => J_P y i j) (ball y₀ (7 * r / 4)) := by
  intro J_P
  have hsm := ImplicitAtlas.Impl.Full.XP.TerminalAnalysis.RecoveredFredholm.FloerConnectionSection.Connection.corrected_complex_joint_smooth
    X₀ P'.base
  have huc : Continuous X₀.liftMap := Tube.outward_cont X₀.map true
  have hu_cont_u : ContinuousOn P'.uCoord (ball y₀ (7 * r / 4)) := by
    intro y hy
    have hyP : X₀.liftMap y ∈ (extChartAt X₀.target.I P'.base).source :=
      P'.inPatch (subset_closure (hcb (ball_subset_closedBall (ball_subset_ball (by linarith) hy))))
    have hmem : X₀.liftMap y ∈ (chartAt X₀.target.B P'.base).source := by
      rw [← extChartAt_source (I := X₀.target.I)]; exact hyP
    letI := X₀.target.σ.manifold
    have hc1 : ContinuousAt (extChartAt X₀.target.I P'.base) (X₀.liftMap y) :=
      ((contMDiffOn_extChartAt (I := X₀.target.I) (n := ∞) (x := P'.base)).contMDiffAt
        ((chartAt X₀.target.B P'.base).open_source.mem_nhds hmem)).continuousAt
    exact (hc1.comp huc.continuousAt).continuousWithinAt
  let F : PlaneCoord → ℝ × X₀.target.E := fun y => ((floerTS y).2, P'.uCoord y)
  have hu_cont : ContinuousOn F (ball y₀ (7 * r / 4)) := by
    rw [Metric.continuousOn_iff]
    intro y hy ε hε
    obtain ⟨δ₁, hδ₁, h1⟩ := Metric.continuousOn_iff.mp
      (EuclideanSpace.proj (1 : Fin 2)).continuous.continuousOn y hy ε hε
    obtain ⟨δ₂, hδ₂, h2⟩ := Metric.continuousOn_iff.mp hu_cont_u y hy ε hε
    refine ⟨min δ₁ δ₂, lt_min hδ₁ hδ₂, fun z hz hdz => ?_⟩
    rw [Prod.dist_eq]
    exact max_lt (h1 z hz (lt_of_lt_of_le hdz (min_le_left _ _)))
      (h2 z hz (lt_of_lt_of_le hdz (min_le_right _ _)))
  have hmap_in : MapsTo F (ball y₀ (7 * r / 4))
      (Set.univ ×ˢ (X₀.localChart P'.base).target) := fun y hy =>
    ⟨Set.mem_univ _, (extChartAt X₀.target.I P'.base).map_source
      (P'.inPatch (subset_closure (hcb (ball_subset_closedBall (ball_subset_ball (by linarith) hy)))))⟩
  intro i j
  have hsm_cont : ContinuousOn
      (fun p : ℝ × X₀.target.E => X₀.complexAt p.1 P'.base p.2 (P'.frame.symm (Pi.single j (1 : ℝ))))
      (Set.univ ×ˢ (X₀.localChart P'.base).target) :=
    (ContinuousLinearMap.apply ℝ X₀.target.E (P'.frame.symm (Pi.single j (1 : ℝ)))).continuous.comp_continuousOn
      hsm.continuousOn
  have hv : ContinuousOn (fun y => X₀.complexAt (F y).1 P'.base (F y).2
      (P'.frame.symm (Pi.single j (1 : ℝ)))) (ball y₀ (7 * r / 4)) := by
    rw [Metric.continuousOn_iff]
    intro y hy ε hε
    obtain ⟨δ₁, hδ₁, h1⟩ := Metric.continuousOn_iff.mp hsm_cont (F y) (hmap_in hy) ε hε
    obtain ⟨δ₂, hδ₂, h2⟩ := Metric.continuousOn_iff.mp hu_cont y hy δ₁ hδ₁
    exact ⟨δ₂, hδ₂, fun z hz hdz => h1 (F z) (hmap_in hz) (h2 z hz hdz)⟩
  change ContinuousOn (fun y => P'.frame (X₀.complexAt (F y).1 P'.base (F y).2
      (P'.frame.symm (Pi.single j (1 : ℝ)))) i) (ball y₀ (7 * r / 4))
  exact ((continuous_apply i).comp P'.frame.continuous).comp_continuousOn hv

/-- Neighborhood of `s₀` on which `(F₁.stage s).map` maps a compact ball into `(extChartAt T.I baseT).source`. -/
private theorem eventually_ball_in_extChartAt {T : FloerTarget} {p q : FloerEnd T} {k : ℕ} {δ : ℝ}
    {m₁ m₂ : FloerModelledDatum T p q k δ}
    {W Y : Type} [NormedAddCommGroup W] [NormedSpace ℝ W] [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    {entry : m₁.W ≃L[ℝ] W} {exit : m₁.Y ≃L[ℝ] Y} {entry' : m₂.W ≃L[ℝ] W} {exit' : m₂.Y ≃L[ℝ] Y}
    {op : Interval → (W →L[ℝ] Y)}
    (F₁ : FloerDataFamily m₁ m₂ W Y entry exit entry' exit' op)
    (s₀ : unitInterval) (baseT : T.M) {y₀ : PlaneCoord} {ρ : ℝ}
    (h0 : ∀ y ∈ closedBall y₀ ρ, floerPoint (F₁.stage s₀).map y ∈ (extChartAt T.I baseT).source) :
    ∀ᶠ s in 𝓝 s₀, ∀ y ∈ closedBall y₀ ρ,
      floerPoint (F₁.stage s).map y ∈ (extChartAt T.I baseT).source := by
  have hcont := continuous_stage_floerPoint F₁
  have hopen : IsOpen {z : unitInterval × PlaneCoord |
      floerPoint (F₁.stage z.1).map z.2 ∈ (extChartAt T.I baseT).source} :=
    (isOpen_extChartAt_source baseT).preimage hcont
  have hpt : ∀ y ∈ closedBall y₀ ρ, ∃ (Us : Set unitInterval) (Vy : Set PlaneCoord),
      IsOpen Us ∧ IsOpen Vy ∧ s₀ ∈ Us ∧ y ∈ Vy ∧
        ∀ s ∈ Us, ∀ z ∈ Vy, floerPoint (F₁.stage s).map z ∈ (extChartAt T.I baseT).source := by
    intro y hy
    have hmem : {z : unitInterval × PlaneCoord |
        floerPoint (F₁.stage z.1).map z.2 ∈ (extChartAt T.I baseT).source} ∈ 𝓝 (s₀, y) :=
      hopen.mem_nhds (h0 y hy)
    rw [nhds_prod_eq, Filter.mem_prod_iff] at hmem
    obtain ⟨Us', hUs', Vy', hVy', hprod⟩ := hmem
    obtain ⟨Us, hUs_sub, hUs_open, hs₀_Us⟩ := _root_.mem_nhds_iff.mp hUs'
    obtain ⟨Vy, hVy_sub, hVy_open, hy_Vy⟩ := _root_.mem_nhds_iff.mp hVy'
    exact ⟨Us, Vy, hUs_open, hVy_open, hs₀_Us, hy_Vy, fun s hs z hz =>
      hprod (show (s, z) ∈ Us' ×ˢ Vy' from ⟨hUs_sub hs, hVy_sub hz⟩)⟩
  choose Us Vy hUs_open hVy_open hs₀_Us hy_Vy hbd using hpt
  obtain ⟨t, ht⟩ := (isCompact_closedBall y₀ ρ).elim_finite_subcover
    (fun y : closedBall y₀ ρ => Vy y.val y.property)
    (fun y => hVy_open y.val y.property)
    (fun y hy => Set.mem_iUnion.mpr ⟨⟨y, hy⟩, hy_Vy y hy⟩)
  have hU_nhds : (⋂ y ∈ t, Us y.val y.property) ∈ 𝓝 s₀ :=
    (Filter.biInter_mem t.finite_toSet).mpr fun y _ =>
      (hUs_open y.val y.property).mem_nhds (hs₀_Us y.val y.property)
  filter_upwards [hU_nhds] with s hs y hy
  obtain ⟨q, hqt, hyq⟩ := Set.mem_iUnion₂.mp (ht hy)
  exact hbd q.val q.property s (Set.mem_iInter₂.mp hs q hqt) y hyq

set_option maxHeartbeats 1600000 in
/-- Standalone Step 7 helper: for a parameter `s` where `R₁ s`, `R₂ s` are a.e. invertible on
`ball y₀ (3r/2)` and `(F₁.stage s).map` maps `closedBall y₀ (7r/4)` into chart `P'.base`,
extract the symbol identity `R₂ s = b_s s * R₁ s * u_s s` and the elliptic PDE for `u_s s - 1`
on `ball y₀ (5r/4)`. -/
private theorem extract_symbol_and_pde {T : FloerTarget} {p q : FloerEnd T} {k : ℕ} {δ : ℝ}
    {m₁ m₂ : FloerModelledDatum T p q k δ}
    {t₁ t₂ : FloerTransport m₁ m₂}
    {F₁ : FloerDataFamily m₁ m₂ t₁.W t₁.Y t₁.entry t₁.exit t₁.entry' t₁.exit'
      (fun s => (t₁.path s).1)}
    {F₂ : FloerDataFamily m₁ m₂ t₂.W t₂.Y t₂.entry t₂.exit t₂.entry' t₂.exit'
      (fun s => (t₂.path s).1)}
    (C : SameStageComparison t₁ t₂ F₁ F₂)
    (s₀ : unitInterval)
    (P : FloerPatch (F₁.stage s₀).includeData.1.raw)
    {y₀ : PlaneCoord} {r : ℝ} (hr : 0 < r)
    (hcb : closedBall y₀ (4 * r) ⊆ (enlargePatch P).region)
    (wc w0 w1 : Fin P.dim → F₁.Ws s₀)
    (ξc ξ0 ξ1 : Fin P.dim → FloerAlong (F₁.stage s₀).includeData.1.raw)
    (hwc_rel : ∀ j, (F₁.src s₀).rel (wc j) (ξc j))
    (hw0_rel : ∀ j, (F₁.src s₀).rel (w0 j) (ξ0 j))
    (hw1_rel : ∀ j, (F₁.src s₀).rel (w1 j) (ξ1 j))
    (hwc_expr : ∀ j, ∀ y ∈ ball y₀ (2 * r), (enlargePatch P).expr (ξc j) y = (1 : ℝ) • (Pi.single j (1 : ℝ) : Fin P.dim → ℝ))
    (hcomb_aff : ∀ (dir : Fin 2) (j : Fin P.dim),
      (if dir = 0 then ξ0 j else ξ1 j) =ᵐ[volume.restrict (ball y₀ (2 * r))]
        fun y => ∑ _ : Unit, (y dir - y₀ dir) • ξc j y)
    (η1c η10 η11 η2c η21 : unitInterval → Fin P.dim → FloerForms (F₁.stage s₀).includeData.1.raw)
    (s : unitInterval)
    (hη1c : ∀ j, (F₁.tgt s₀).rel
      ((F₁.Ψ s₀).toContinuousLinearMap.comp ((t₁.path s).val.comp (F₁.Φ s₀).symm.toContinuousLinearMap) (wc j))
      (η1c s j))
    (hη10 : ∀ j, (F₁.tgt s₀).rel
      ((F₁.Ψ s₀).toContinuousLinearMap.comp ((t₁.path s).val.comp (F₁.Φ s₀).symm.toContinuousLinearMap) (w0 j))
      (η10 s j))
    (hη11 : ∀ j, (F₁.tgt s₀).rel
      ((F₁.Ψ s₀).toContinuousLinearMap.comp ((t₁.path s).val.comp (F₁.Φ s₀).symm.toContinuousLinearMap) (w1 j))
      (η11 s j))
    (hη2c : ∀ j, (F₁.tgt s₀).rel
      (C.B_at s₀ s ((F₁.Ψ s₀).toContinuousLinearMap.comp
        ((t₁.path s).val.comp (F₁.Φ s₀).symm.toContinuousLinearMap) ((C.A_at s₀ s).symm (wc j))))
      (η2c s j))
    (hη21 : ∀ j, (F₁.tgt s₀).rel
      (C.B_at s₀ s ((F₁.Ψ s₀).toContinuousLinearMap.comp
        ((t₁.path s).val.comp (F₁.Φ s₀).symm.toContinuousLinearMap) ((C.A_at s₀ s).symm (w1 j))))
      (η21 s j))
    (hu_rep : ∀ j, (F₁.src s₀).rel ((C.A_at s₀ s).symm (wc j))
      (fun y => (C.aAt s₀ s y).symm (ξc j y)))
    (hu_sob : ∀ i j, IsChartSobolev (ball y₀ (2 * r))
      (((F₁.stage s₀).includeData.1.raw.k - 1) + 1) 2
      (fun y => patchMat (enlargePatch P) (fun z => ((C.aAt s₀ s z).symm : T.E →L[ℝ] T.E)) y i j))
    (hbb_inv : ∀ y ∈ ball y₀ (2 * r),
      patchMat (enlargePatch P) (fun z => ((C.bAt s₀ s z).symm : T.E →L[ℝ] T.E)) y *
        patchMat (enlargePatch P) (fun z => (C.bAt s₀ s z : T.E →L[ℝ] T.E)) y = 1)
    (hdet_s : ∀ᵐ y ∂(volume.restrict (ball y₀ (3 * r / 2))),
      IsUnit (Matrix.det (fun i j => 2 * (enlargePatch P).expr (fun z => η11 s j z (planeDir 1)) y i -
        (y 1 - y₀ 1) * (2 * (enlargePatch P).expr (fun z => η1c s j z (planeDir 1)) y i) :
          Matrix (Fin (enlargePatch P).dim) (Fin (enlargePatch P).dim) ℝ)) ∧
      IsUnit (Matrix.det (fun i j => 2 * (enlargePatch P).expr (fun z => η21 s j z (planeDir 1)) y i -
        (y 1 - y₀ 1) * (2 * (enlargePatch P).expr (fun z => η2c s j z (planeDir 1)) y i) :
          Matrix (Fin (enlargePatch P).dim) (Fin (enlargePatch P).dim) ℝ)))
    (hpatch_s : ∀ y ∈ closedBall y₀ (7 * r / 4),
      (F₁.stage s).includeData.1.raw.liftMap y ∈
        (extChartAt (F₁.stage s₀).includeData.1.raw.target.I (enlargePatch P).base).source) :
    let P' := enlargePatch P
    let m : ℕ := (F₁.stage s₀).includeData.1.raw.k - 1
    let T₁ : PlaneCoord → Matrix (Fin P'.dim) (Fin P'.dim) ℝ :=
      fun y i j => 2 * P'.expr (fun z => η1c s j z (planeDir 1)) y i
    let T₂ : PlaneCoord → Matrix (Fin P'.dim) (Fin P'.dim) ℝ :=
      fun y i j => 2 * P'.expr (fun z => η2c s j z (planeDir 1)) y i
    let R₁ : PlaneCoord → Matrix (Fin P'.dim) (Fin P'.dim) ℝ :=
      fun y i j => 2 * P'.expr (fun z => η11 s j z (planeDir 1)) y i - (y 1 - y₀ 1) * T₁ y i j
    let S₁ : PlaneCoord → Matrix (Fin P'.dim) (Fin P'.dim) ℝ :=
      fun y i j => 2 * P'.expr (fun z => η10 s j z (planeDir 1)) y i - (y 0 - y₀ 0) * T₁ y i j
    let R₂ : PlaneCoord → Matrix (Fin P'.dim) (Fin P'.dim) ℝ :=
      fun y i j => 2 * P'.expr (fun z => η21 s j z (planeDir 1)) y i - (y 1 - y₀ 1) * T₂ y i j
    let u_s : PlaneCoord → Matrix (Fin P'.dim) (Fin P'.dim) ℝ :=
      patchMat P' (fun z => ((C.aAt s₀ s z).symm : T.E →L[ℝ] T.E))
    let b_s : PlaneCoord → Matrix (Fin P'.dim) (Fin P'.dim) ℝ :=
      patchMat P' (fun z => (C.bAt s₀ s z : T.E →L[ℝ] T.E))
    (∀ᵐ y ∂(volume.restrict (ball y₀ (5 * r / 4))), R₂ y = b_s y * R₁ y * u_s y) ∧
    ∃ (Gw : Fin P'.dim → Fin P'.dim → ℕ × ℕ → PlaneCoord → ℝ),
      (∀ i j, HasChartWeakJet (ball y₀ (5 * r / 4)) (m + 1) 2
        (fun y => u_s y i j - (1 : Matrix (Fin P'.dim) (Fin P'.dim) ℝ) i j) (Gw i j)) ∧
      ∀ i j, ∀ᵐ y ∂(volume.restrict (ball y₀ (5 * r / 4))),
        Gw i j (0, 1) y + ∑ l : Fin P'.dim, ((R₁ y)⁻¹ * S₁ y) i l * Gw l j (1, 0) y =
          (∑ l : Fin P'.dim, (u_s y i l - (1 : Matrix (Fin P'.dim) (Fin P'.dim) ℝ) i l) * ((R₂ y)⁻¹ * T₂ y) l j) -
          (∑ l : Fin P'.dim, ((R₁ y)⁻¹ * T₁ y) i l * (u_s y l j - (1 : Matrix (Fin P'.dim) (Fin P'.dim) ℝ) l j)) +
          (((R₂ y)⁻¹ * T₂ y) i j - ((R₁ y)⁻¹ * T₁ y) i j) := by
  intro P' m T₁ T₂ R₁ S₁ R₂ u_s b_s
  let x₀ : FloerOperatorDatum := (F₁.stage s₀).includeData.1
  let X₀ : FloerCylinderInput := x₀.raw
  have hmk : m + 1 = X₀.k := by
    have hk4 : 4 ≤ (F₁.stage s₀).includeData.1.raw.k := four_le_order (F₁.stage s₀).includeData.1
    exact Nat.sub_add_cancel (by omega)
  let B2r : Set PlaneCoord := ball y₀ (2 * r)
  let B74 : Set PlaneCoord := ball y₀ (7 * r / 4)
  let B32 : Set PlaneCoord := ball y₀ (3 * r / 2)
  let B54 : Set PlaneCoord := ball y₀ (5 * r / 4)
  have hB2r_P' : B2r ⊆ P'.region := (ball_subset_closedBall.trans (closedBall_subset_closedBall (by linarith))).trans hcb
  have hB2r_fin : volume B2r ≠ ⊤ := measure_ball_lt_top.ne
  have hB32_fin : volume B32 ≠ ⊤ := measure_ball_lt_top.ne
  have hB54_32 : B54 ⊆ B32 := ball_subset_ball (by linarith)
  have hB54_2 : B54 ⊆ B2r := ball_subset_ball (by linarith)
  let Q₁s : F₁.Ws s₀ →L[ℝ] F₁.Ys s₀ :=
    (F₁.Ψ s₀).toContinuousLinearMap.comp ((t₁.path s).val.comp (F₁.Φ s₀).symm.toContinuousLinearMap)
  let xs : FloerOperatorDatum := (F₁.stage s).includeData.1
  let Xs : FloerCylinderInput := xs.raw
  have hk_eq : Xs.k = X₀.k := rfl
  obtain ⟨Cs⟩ := (F₁.models s).1
  let Ps : FloerPatch Xs :=
    { base := P'.base
      dim := P'.dim
      frame := P'.frame
      region := B74
      isOpen_region := isOpen_ball
      isCompact_closure := by rw [closure_ball y₀ (by positivity)]; exact isCompact_closedBall _ _
      inPatch := fun y hy => by
        rw [closure_ball y₀ (by positivity)] at hy
        exact hpatch_s y hy }
  let σs : PlaneCoord → (T.E ≃L[ℝ] T.E) := fun y =>
    (F₁.srcTransport s₀ y).symm.trans (F₁.srcTransport s y)
  let τs : PlaneCoord → (T.E ≃L[ℝ] T.E) := fun y =>
    (F₁.tgtTransport s₀ y).symm.trans (F₁.tgtTransport s y)
  have hweak_s : ∀ (w : F₁.Ws s₀) (ξ : FloerAlong X₀) (η : FloerForms X₀),
      (F₁.src s₀).rel w ξ → (F₁.tgt s₀).rel (Q₁s w) η →
      FloerWeakEquation Cs .trajectory (fun y => σs y (ξ y))
        (fun y => (τs y : T.E →L[ℝ] T.E).comp (η y)) ∧
      IsChartSobolevVec Ps.region Xs.k 2 (Ps.expr (fun y => σs y (ξ y))) := by
    intro w ξ η hξ hη
    let w0' : t₁.W := (F₁.Φ s₀).symm w
    obtain ⟨ξ0', hξ0'⟩ := (F₁.src 0).isRealization.exists_rep (F₁.Φ 0 w0')
    have hrel_s₀ := F₁.src_rep s₀ w0' ξ0' hξ0'
    rw [(F₁.Φ s₀).apply_symm_apply] at hrel_s₀
    have hae_ξ := sourceModel_rel_ae_eq (F₁.src s₀) hrel_s₀ hξ
    have hrel_s : (F₁.src s).rel (F₁.Φ s w0') (fun y => σs y (ξ y)) := by
      refine sourceModel_rel_of_ae (F₁.src s) (F₁.src_rep s w0' ξ0' hξ0') ?_
      filter_upwards [hae_ξ] with y hy
      simp only [σs, ContinuousLinearEquiv.trans_apply, ← hy, ContinuousLinearEquiv.symm_apply_apply]
    let v0 : t₁.Y := (F₁.Ψ s₀).symm (Q₁s w)
    have hv0_eq : F₁.Ψ s v0 = F₁.op s (F₁.Φ s w0') := by
      simp only [v0, Q₁s, w0', ContinuousLinearMap.comp_apply, ContinuousLinearEquiv.coe_coe,
        (F₁.Ψ s₀).symm_apply_apply, F₁.path_eq s, conjugated_apply, ContinuousLinearEquiv.symm_symm,
        (F₁.Ψ s).apply_symm_apply]
    obtain ⟨η0', hη0'⟩ := (F₁.tgt 0).isRealization.exists_rep (F₁.Ψ 0 v0)
    have hrel_ts₀ := F₁.tgt_rep s₀ v0 η0' hη0'
    rw [(F₁.Ψ s₀).apply_symm_apply] at hrel_ts₀
    have hae_η := targetModel_rel_ae_eq (F₁.tgt s₀) hrel_ts₀ hη
    have hrel_ts : (F₁.tgt s).rel (F₁.op s (F₁.Φ s w0'))
        (fun y => (τs y : T.E →L[ℝ] T.E).comp (η y)) := by
      rw [← hv0_eq]
      refine targetModel_rel_of_ae (F₁.tgt s) (F₁.tgt_rep s v0 η0' hη0') ?_
      filter_upwards [hae_η] with y hy
      ext u
      simp only [τs, ContinuousLinearMap.comp_apply, ContinuousLinearEquiv.coe_coe,
        ContinuousLinearEquiv.trans_apply]
      have := congrArg (fun L : PlaneCoord →L[ℝ] T.E => L u) hy
      simp only [ContinuousLinearMap.comp_apply, ContinuousLinearEquiv.coe_coe] at this
      rw [← this, ContinuousLinearEquiv.symm_apply_apply]
    exact ⟨(F₁.models s).weak Cs hrel_s hrel_ts,
      ((F₁.src s).isRealization.rep_mem _ _ hrel_s).2.1 Ps⟩
  let back : PlaneCoord → T.E →L[ℝ] (Fin P'.dim → ℝ) := fun y =>
    P'.frame.toContinuousLinearMap.comp
      ((X₀.toCoords P'.base (X₀.liftMap y)).comp
        (((τs y).symm : T.E →L[ℝ] T.E).comp
          (Xs.fromCoords P'.base (Ps.uCoord y))))
  have hback_eta : ∀ (η : FloerForms X₀) {y : PlaneCoord}, y ∈ B54 →
      back y (xs.raw.toCoords Ps.base (xs.raw.liftMap y)
        (((τs y : T.E →L[ℝ] T.E).comp (η y)) (planeDir 1))) =
        P'.expr (fun z => η z (planeDir 1)) y := by
    intro η y hy
    have hyPs : Xs.liftMap y ∈ (extChartAt X₀.target.I P'.base).source :=
      hpatch_s y (ball_subset_closedBall (ball_subset_ball (by linarith) hy))
    have hinv := DFunLike.congr_fun
      (mfderiv_extChartAt_symm_comp' (T := X₀.target) P'.base (Xs.liftMap y) hyPs) (τs y (η y (planeDir 1)))
    have hfc : Xs.fromCoords P'.base (Ps.uCoord y)
        (xs.raw.toCoords Ps.base (xs.raw.liftMap y) (τs y (η y (planeDir 1)))) =
        τs y (η y (planeDir 1)) := by
      simpa only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.id_apply] using hinv
    change P'.frame (X₀.toCoords P'.base (X₀.liftMap y)
      ((τs y).symm (Xs.fromCoords P'.base (Ps.uCoord y)
        (xs.raw.toCoords Ps.base (xs.raw.liftMap y) (τs y (η y (planeDir 1))))))) =
      P'.frame (X₀.toCoords P'.base (X₀.liftMap y) (η y (planeDir 1)))
    rw [hfc, (τs y).symm_apply_apply]
  obtain ⟨G0_32, hG0_32, hG0_10, hG0_01⟩ :=
    hasChartWeakJet_coord_sub (y₀ := y₀) (by positivity : 0 < 3 * r / 2) Xs.k (four_le_order xs) 0
  obtain ⟨G1_32, hG1_32, hG1_10, hG1_01⟩ :=
    hasChartWeakJet_coord_sub (y₀ := y₀) (by positivity : 0 < 3 * r / 2) Xs.k (four_le_order xs) 1
  have hR₁_formula : ∀ j : Fin P'.dim, ∀ᵐ y ∂(volume.restrict B54),
      (fun i => R₁ y i j) = back y (Ps.vCoord (fun z => σs z (ξc j z)) y) := by
    intro j
    have hc := hweak_s (wc j) (ξc j) (η1c s j) (hwc_rel j) (hη1c j)
    have h1 := hweak_s (w1 j) (ξ1 j) (η11 s j) (hw1_rel j) (hη11 j)
    have hcomb : (fun y => σs y (ξ1 j y)) =ᵐ[volume.restrict B32]
        fun y => ∑ _ : Unit, (y 1 - y₀ 1) • σs y (ξc j y) := by
      filter_upwards [ae_restrict_of_ae_restrict_of_subset (ball_subset_ball (by linarith)) (hcomb_aff 1 j)] with y hy
      simp only [Finset.univ_unique, Finset.sum_singleton, ↓reduceIte, one_ne_zero] at hy ⊢
      rw [hy, _root_.map_smul]
    have hleib := floerWeakEquation_local_leibniz (four_le_order xs) Cs Ps (by positivity)
      (by linarith : 5 * r / 4 < 3 * r / 2) (closedBall_subset_ball (by linarith))
      (fun _ : Unit => fun y => σs y (ξc j y))
      (fun _ : Unit => fun y => (τs y : T.E →L[ℝ] T.E).comp (η1c s j y))
      (fun y => σs y (ξ1 j y))
      (fun y => (τs y : T.E →L[ℝ] T.E).comp (η11 s j y))
      (fun _ : Unit => fun y => y 1 - y₀ 1) (fun _ : Unit => G1_32)
      (fun _ => hc.1) h1.1 (fun _ => hc.2) (fun _ => hG1_32) hcomb
    filter_upwards [hleib, ae_restrict_of_ae_restrict_of_subset hB54_32 hG1_10,
      ae_restrict_of_ae_restrict_of_subset hB54_32 hG1_01,
      ae_restrict_mem isOpen_ball.measurableSet] with y hy hg10 hg01 hyB54
    have hb := congrArg (back y) hy
    simp only [Finset.univ_unique, Finset.sum_singleton, hg10, hg01, ↓reduceIte, one_ne_zero,
      zero_smul, one_smul, add_zero, map_add, _root_.map_smul] at hb
    erw [hback_eta (η11 s j) hyB54, hback_eta (η1c s j) hyB54] at hb
    ext i
    have hbi := congrFun hb i
    simp only [R₁, T₁, Pi.add_apply, Pi.smul_apply, smul_eq_mul] at hbi ⊢
    linarith
  have hS₁_formula : ∀ j : Fin P'.dim, ∀ᵐ y ∂(volume.restrict B54),
      (fun i => S₁ y i j) =
        back y (Xs.complexAt (floerTS y).2 P'.base (Ps.uCoord y) (Ps.vCoord (fun z => σs z (ξc j z)) y)) := by
    intro j
    have hc := hweak_s (wc j) (ξc j) (η1c s j) (hwc_rel j) (hη1c j)
    have h0 := hweak_s (w0 j) (ξ0 j) (η10 s j) (hw0_rel j) (hη10 j)
    have hcomb : (fun y => σs y (ξ0 j y)) =ᵐ[volume.restrict B32]
        fun y => ∑ _ : Unit, (y 0 - y₀ 0) • σs y (ξc j y) := by
      filter_upwards [ae_restrict_of_ae_restrict_of_subset (ball_subset_ball (by linarith)) (hcomb_aff 0 j)] with y hy
      simp only [Finset.univ_unique, Finset.sum_singleton, ↓reduceIte] at hy ⊢
      rw [hy, _root_.map_smul]
    have hleib := floerWeakEquation_local_leibniz (four_le_order xs) Cs Ps (by positivity)
      (by linarith : 5 * r / 4 < 3 * r / 2) (closedBall_subset_ball (by linarith))
      (fun _ : Unit => fun y => σs y (ξc j y))
      (fun _ : Unit => fun y => (τs y : T.E →L[ℝ] T.E).comp (η1c s j y))
      (fun y => σs y (ξ0 j y))
      (fun y => (τs y : T.E →L[ℝ] T.E).comp (η10 s j y))
      (fun _ : Unit => fun y => y 0 - y₀ 0) (fun _ : Unit => G0_32)
      (fun _ => hc.1) h0.1 (fun _ => hc.2) (fun _ => hG0_32) hcomb
    filter_upwards [hleib, ae_restrict_of_ae_restrict_of_subset hB54_32 hG0_10,
      ae_restrict_of_ae_restrict_of_subset hB54_32 hG0_01,
      ae_restrict_mem isOpen_ball.measurableSet] with y hy hg10 hg01 hyB54
    have hb := congrArg (back y) hy
    simp only [Finset.univ_unique, Finset.sum_singleton, hg10, hg01, ↓reduceIte, zero_ne_one,
      zero_smul, one_smul, add_zero, map_add, _root_.map_smul] at hb
    erw [hback_eta (η10 s j) hyB54, hback_eta (η1c s j) hyB54] at hb
    ext i
    have hbi := congrFun hb i
    simp only [S₁, T₁, Pi.add_apply, Pi.smul_apply, smul_eq_mul] at hbi ⊢
    linarith
  have hη_uc : ∀ j, (F₁.tgt s₀).rel (Q₁s ((C.A_at s₀ s).symm (wc j)))
      (fun y => ((C.bAt s₀ s y).symm : T.E →L[ℝ] T.E).comp (η2c s j y)) := by
    intro j
    obtain ⟨ζ, hζ⟩ := (F₁.tgt s₀).isRealization.exists_rep (Q₁s ((C.A_at s₀ s).symm (wc j)))
    have h1 := C.B_at_rep s₀ s _ ζ hζ
    have hae := targetModel_rel_ae_eq (F₁.tgt s₀) h1 (hη2c j)
    refine targetModel_rel_of_ae (F₁.tgt s₀) hζ ?_
    filter_upwards [hae] with y hy
    ext u
    have := congrArg (fun L : PlaneCoord →L[ℝ] T.E => (C.bAt s₀ s y).symm (L u)) hy
    simpa only [ContinuousLinearMap.comp_apply, ContinuousLinearEquiv.coe_coe,
      ContinuousLinearEquiv.symm_apply_apply] using this
  have hη_u1 : ∀ j, (F₁.tgt s₀).rel (Q₁s ((C.A_at s₀ s).symm (w1 j)))
      (fun y => ((C.bAt s₀ s y).symm : T.E →L[ℝ] T.E).comp (η21 s j y)) := by
    intro j
    obtain ⟨ζ, hζ⟩ := (F₁.tgt s₀).isRealization.exists_rep (Q₁s ((C.A_at s₀ s).symm (w1 j)))
    have h1 := C.B_at_rep s₀ s _ ζ hζ
    have hae := targetModel_rel_ae_eq (F₁.tgt s₀) h1 (hη21 j)
    refine targetModel_rel_of_ae (F₁.tgt s₀) hζ ?_
    filter_upwards [hae] with y hy
    ext u
    have := congrArg (fun L : PlaneCoord →L[ℝ] T.E => (C.bAt s₀ s y).symm (L u)) hy
    simpa only [ContinuousLinearMap.comp_apply, ContinuousLinearEquiv.coe_coe,
      ContinuousLinearEquiv.symm_apply_apply] using this
  have hu1_rep : ∀ j, (F₁.src s₀).rel ((C.A_at s₀ s).symm (w1 j))
      (fun y => (C.aAt s₀ s y).symm (ξ1 j y)) := by
    intro j
    obtain ⟨ξ', hξ'⟩ := (F₁.src s₀).isRealization.exists_rep ((C.A_at s₀ s).symm (w1 j))
    have h1 := C.A_at_rep s₀ s ((C.A_at s₀ s).symm (w1 j)) ξ' hξ'
    rw [(C.A_at s₀ s).apply_symm_apply] at h1
    have hae := sourceModel_rel_ae_eq (F₁.src s₀) h1 (hw1_rel j)
    refine sourceModel_rel_of_ae (F₁.src s₀) hξ' ?_
    filter_upwards [hae] with y hy
    have := congrArg (C.aAt s₀ s y).symm hy
    simpa only [ContinuousLinearEquiv.symm_apply_apply] using this
  have hcomb_u : ∀ j : Fin P'.dim,
      (fun y => (C.aAt s₀ s y).symm (ξc j y)) =ᵐ[volume.restrict B2r]
        fun y => ∑ l : Fin P'.dim, u_s y l j • ξc l y := by
    intro j
    filter_upwards [ae_restrict_mem isOpen_ball.measurableSet] with y hy
    have hyP := P'.inPatch (subset_closure (hB2r_P' hy))
    have hcoord : X₀.toCoords P'.base (X₀.liftMap y) ((C.aAt s₀ s y).symm (ξc j y)) =
        X₀.toCoords P'.base (X₀.liftMap y) (∑ l : Fin P'.dim, u_s y l j • ξc l y) := by
      apply P'.frame.injective
      have hL := patchMat_mulVec_expr P' (fun z => ((C.aAt s₀ s z).symm : T.E →L[ℝ] T.E))
        (ξc j) hyP
      change P'.expr (fun z => (C.aAt s₀ s z).symm (ξc j z)) y = _
      erw [← hL, hwc_expr j y hy, one_smul]
      ext i
      simp only [u_s, map_sum, _root_.map_smul, Finset.sum_apply, Pi.smul_apply, smul_eq_mul,
        Matrix.mulVec, dotProduct, Pi.single_apply]
      have hR : ∀ l : Fin P'.dim, P'.frame (X₀.toCoords P'.base (X₀.liftMap y) (ξc l y)) i =
          (Pi.single l (1 : ℝ) : Fin P'.dim → ℝ) i := fun l => by
        simpa only [FloerPatch.expr, one_smul] using congrFun (hwc_expr l y hy) i
      simp_rw [hR, Pi.single_apply]
      simp
    have h1 := DFunLike.congr_fun (mfderiv_extChartAt_symm_comp' P'.base (X₀.liftMap y) hyP)
      ((C.aAt s₀ s y).symm (ξc j y))
    have h2 := DFunLike.congr_fun (mfderiv_extChartAt_symm_comp' P'.base (X₀.liftMap y) hyP)
      (∑ l : Fin P'.dim, u_s y l j • ξc l y)
    have h3 := congrArg (mfderiv 𝓘(ℝ, X₀.target.E) X₀.target.I (extChartAt X₀.target.I P'.base).symm
      (extChartAt X₀.target.I P'.base (X₀.liftMap y))) hcoord
    exact h1.symm.trans (h3.trans h2)
  have hsym_col : ∀ j : Fin P'.dim, ∀ᵐ y ∂(volume.restrict B54),
      ∀ i : Fin P'.dim, R₂ y i j = (b_s y * R₁ y * u_s y) i j := by
    intro j
    have huc := hweak_s _ _ _ (hu_rep j) (hη_uc j)
    have hu1 := hweak_s _ _ _ (hu1_rep j) (hη_u1 j)
    have hcomb : (fun y => σs y ((C.aAt s₀ s y).symm (ξ1 j y))) =ᵐ[volume.restrict B32]
        fun y => ∑ _ : Unit, (y 1 - y₀ 1) • σs y ((C.aAt s₀ s y).symm (ξc j y)) := by
      filter_upwards [ae_restrict_of_ae_restrict_of_subset (ball_subset_ball (by linarith)) (hcomb_aff 1 j)] with y hy
      simp only [Finset.univ_unique, Finset.sum_singleton, ↓reduceIte, one_ne_zero] at hy ⊢
      rw [hy, _root_.map_smul, _root_.map_smul]
    have hleib := floerWeakEquation_local_leibniz (four_le_order xs) Cs Ps (by positivity)
      (by linarith : 5 * r / 4 < 3 * r / 2) (closedBall_subset_ball (by linarith))
      (fun _ : Unit => fun y => σs y ((C.aAt s₀ s y).symm (ξc j y)))
      (fun _ : Unit => fun y => (τs y : T.E →L[ℝ] T.E).comp
        (((C.bAt s₀ s y).symm : T.E →L[ℝ] T.E).comp (η2c s j y)))
      (fun y => σs y ((C.aAt s₀ s y).symm (ξ1 j y)))
      (fun y => (τs y : T.E →L[ℝ] T.E).comp
        (((C.bAt s₀ s y).symm : T.E →L[ℝ] T.E).comp (η21 s j y)))
      (fun _ : Unit => fun y => y 1 - y₀ 1) (fun _ : Unit => G1_32)
      (fun _ => huc.1) hu1.1 (fun _ => huc.2) (fun _ => hG1_32) hcomb
    filter_upwards [hleib, ae_restrict_of_ae_restrict_of_subset hB54_32 hG1_10,
      ae_restrict_of_ae_restrict_of_subset hB54_32 hG1_01,
      ae_restrict_of_ae_restrict_of_subset hB54_2 (hcomb_u j),
      ae_all_iff.mpr hR₁_formula, ae_restrict_mem isOpen_ball.measurableSet] with y hy hg10 hg01 hcu hR1f hyB54
    have hyP := P'.inPatch (subset_closure (hB2r_P' (hB54_2 hyB54)))
    have hb := congrArg (back y) hy
    simp only [Finset.univ_unique, Finset.sum_singleton, hg10, hg01, ↓reduceIte, one_ne_zero,
      zero_smul, one_smul, add_zero, map_add, _root_.map_smul] at hb
    erw [hback_eta (fun z => ((C.bAt s₀ s z).symm : T.E →L[ℝ] T.E).comp (η21 s j z)) hyB54,
      hback_eta (fun z => ((C.bAt s₀ s z).symm : T.E →L[ℝ] T.E).comp (η2c s j z)) hyB54] at hb
    have hterm : back y (Ps.vCoord (fun z => σs z ((C.aAt s₀ s z).symm (ξc j z))) y) =
        (R₁ y).mulVec (fun l => u_s y l j) := by
      have hvc : Ps.vCoord (fun z => σs z ((C.aAt s₀ s z).symm (ξc j z))) y =
          ∑ l : Fin P'.dim, u_s y l j • Ps.vCoord (fun z => σs z (ξc l z)) y := by
        simp only [FloerPatch.vCoord, hcu, map_sum, _root_.map_smul]
      rw [hvc, map_sum]
      ext i
      simp only [_root_.map_smul, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Matrix.mulVec, dotProduct]
      refine Finset.sum_congr rfl fun l _ => ?_
      rw [← congrFun (hR1f l) i, mul_comm]
    rw [hterm] at hb
    have hbmul := congrArg (b_s y).mulVec hb
    have hb_inv_L : ∀ (η : FloerForms X₀),
        (b_s y).mulVec ((2 : ℝ) • P'.expr (fun z => (((C.bAt s₀ s z).symm : T.E →L[ℝ] T.E).comp (η z)) (planeDir 1)) y) =
          (2 : ℝ) • P'.expr (fun z => η z (planeDir 1)) y := by
      intro η
      rw [Matrix.mulVec_smul]
      congr 1
      dsimp only [b_s]
      rw [patchMat_mulVec_expr P' _ _ hyP]
      simp only [FloerPatch.expr, ContinuousLinearMap.comp_apply, ContinuousLinearEquiv.coe_coe]
      congr 2
      exact (C.bAt s₀ s y).apply_symm_apply _
    erw [hb_inv_L (η21 s j), Matrix.mulVec_add, Matrix.mulVec_smul, hb_inv_L (η2c s j)] at hbmul
    intro i
    have hi := congrFun hbmul i
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Matrix.mulVec_mulVec] at hi
    have hmul_entry : ((b_s y * R₁ y).mulVec (fun l => u_s y l j)) i =
        (b_s y * R₁ y * u_s y) i j := by
      simp [Matrix.mulVec, dotProduct, Matrix.mul_apply]
    rw [hmul_entry] at hi
    simp only [R₂, T₂]
    linarith
  have hsym_ae : ∀ᵐ y ∂(volume.restrict B54), R₂ y = b_s y * R₁ y * u_s y := by
    filter_upwards [ae_all_iff.mpr hsym_col] with y hy
    ext i j; exact hy j i
  have hw_sob_B2r : ∀ i j, IsChartSobolev B2r (m + 1) 2
      (fun y => u_s y i j - (1 : Matrix (Fin P'.dim) (Fin P'.dim) ℝ) i j) := fun i j =>
    sobolev_sub isOpen_ball (hu_sob i j) (sobolev_norm_const isOpen_ball hB2r_fin (m + 1) _)
  choose Gw hGw using hw_sob_B2r
  let Gu : Fin P'.dim → Fin P'.dim → ℕ × ℕ → PlaneCoord → ℝ := fun i j ab y =>
    if ab = (0, 0) then Gw i j (0, 0) y + (1 : Matrix (Fin P'.dim) (Fin P'.dim) ℝ) i j else Gw i j ab y
  have hGu_jet : ∀ i j, HasChartWeakJet B32 Xs.k 2 (fun y => u_s y i j) (Gu i j) := by
    intro i j
    have hconst := sobolev_norm_const (U := B32) isOpen_ball hB32_fin (m + 1)
      ((1 : Matrix (Fin P'.dim) (Fin P'.dim) ℝ) i j)
    have hcj : HasChartWeakJet B32 (m + 1) 2 (fun _ => (1 : Matrix (Fin P'.dim) (Fin P'.dim) ℝ) i j)
        (fun ab _ => if ab = (0, 0) then (1 : Matrix (Fin P'.dim) (Fin P'.dim) ℝ) i j else 0) := by
      obtain ⟨Gc, hGc⟩ := hconst
      intro ab hab
      by_cases h0 : ab = (0, 0)
      · subst h0
        haveI : IsFiniteMeasure (volume.restrict B32) :=
          ⟨by rw [Measure.restrict_apply_univ]; exact measure_ball_lt_top⟩
        exact ⟨EventuallyEq.rfl, memℒp_const _⟩
      · simp only [h0, ↓reduceIte]
        refine ⟨?_, Memℒp.zero⟩
        have hword : ∀ (w : List PlaneCoord), w ≠ [] →
            chartWeakDerivWord B32 w (fun _ => (1 : Matrix (Fin P'.dim) (Fin P'.dim) ℝ) i j) (fun _ => 0) := by
          intro w; induction w with
          | nil => intro h; exact absurd rfl h
          | cons v w ih =>
            intro _; cases w with
            | nil =>
              refine ⟨fun _ => _, EventuallyEq.rfl, ?_⟩
              simpa using ImplicitAtlas.Impl.Full.XP.TerminalAnalysis.RecoveredFredholm.Elliptic.Normalization.extClassical_weak
                (v := v) isOpen_ball (contDiffOn_const : ContDiffOn ℝ (1 : ℕ) (fun _ : PlaneCoord =>
                  (1 : Matrix (Fin P'.dim) (Fin P'.dim) ℝ) i j) B32)
            | cons v' w' =>
              refine ⟨fun _ => 0, ih (List.cons_ne_nil v' w'), ?_⟩
              simpa using ImplicitAtlas.Impl.Full.XP.TerminalAnalysis.RecoveredFredholm.Elliptic.Normalization.extClassical_weak
                (v := v) isOpen_ball (contDiffOn_const : ContDiffOn ℝ (1 : ℕ) (fun _ : PlaneCoord => (0 : ℝ)) B32)
        unfold chartWeakDerivMulti
        refine hword _ fun hemp => ?_
        have hlen := congrArg List.length hemp
        simp only [chartDirectionWord, List.length_append, List.length_replicate, List.length_nil] at hlen
        exact h0 (Prod.ext (by omega) (by omega))
    have hGw_32 : HasChartWeakJet B32 (m + 1) 2
        (fun y => u_s y i j - (1 : Matrix (Fin P'.dim) (Fin P'.dim) ℝ) i j) (Gw i j) := fun ab hab =>
      ⟨ImplicitAtlas.Impl.Full.XP.TerminalAnalysis.RecoveredFredholm.Elliptic.Local.Regularity.Base.weakWord_mono
        (ball_subset_ball (by linarith)) _ _ _ (hGw i j ab hab).1,
        (hGw i j ab hab).2.mono_measure (Measure.restrict_mono (ball_subset_ball (by linarith)) le_rfl)⟩
    have hadd := ImplicitAtlas.Full.EL.Impl.SobolevChartBanach.addJet B32 isOpen_ball (m + 1) 2 two_exp_eb
      (fun y => u_s y i j - (1 : Matrix (Fin P'.dim) (Fin P'.dim) ℝ) i j)
      (fun _ => (1 : Matrix (Fin P'.dim) (Fin P'.dim) ℝ) i j) (Gw i j) _ hGw_32 hcj
    rw [hk_eq, ← hmk]
    have hfeq : (fun y => (u_s y i j - (1 : Matrix (Fin P'.dim) (Fin P'.dim) ℝ) i j) +
        (1 : Matrix (Fin P'.dim) (Fin P'.dim) ℝ) i j) = fun y => u_s y i j := by funext y; ring
    have hjeq : (fun ab y => Gw i j ab y + if ab = (0, 0) then (1 : Matrix (Fin P'.dim) (Fin P'.dim) ℝ) i j else 0) =
        Gu i j := by
      funext ab y; dsimp only [Gu]; by_cases h : ab = (0, 0)
      · subst h; simp only [↓reduceIte]
      · simp only [h, ↓reduceIte, add_zero]
    rwa [hfeq, hjeq] at hadd
  have hGw_54 : ∀ i j, HasChartWeakJet B54 (m + 1) 2
      (fun y => u_s y i j - (1 : Matrix (Fin P'.dim) (Fin P'.dim) ℝ) i j) (Gw i j) := fun i j ab hab =>
    ⟨ImplicitAtlas.Impl.Full.XP.TerminalAnalysis.RecoveredFredholm.Elliptic.Local.Regularity.Base.weakWord_mono
      hB54_2 _ _ _ (hGw i j ab hab).1,
      (hGw i j ab hab).2.mono_measure (Measure.restrict_mono hB54_2 le_rfl)⟩
  refine ⟨hsym_ae, Gw, hGw_54, fun i j => ?_⟩
  have huc := hweak_s _ _ _ (hu_rep j) (hη_uc j)
  have hcs := fun l => hweak_s (wc l) (ξc l) (η1c s l) (hwc_rel l) (hη1c l)
  have hcomb_s : (fun y => σs y ((C.aAt s₀ s y).symm (ξc j y))) =ᵐ[volume.restrict B32]
      fun y => ∑ l : Fin P'.dim, u_s y l j • σs y (ξc l y) := by
    filter_upwards [ae_restrict_of_ae_restrict_of_subset (ball_subset_ball (by linarith)) (hcomb_u j)] with y hy
    rw [hy, map_sum]
    exact Finset.sum_congr rfl fun l _ => _root_.map_smul _ _ _
  have hleib := floerWeakEquation_local_leibniz (four_le_order xs) Cs Ps (by positivity)
    (by linarith : 5 * r / 4 < 3 * r / 2) (closedBall_subset_ball (by linarith))
    (fun l => fun y => σs y (ξc l y))
    (fun l => fun y => (τs y : T.E →L[ℝ] T.E).comp (η1c s l y))
    (fun y => σs y ((C.aAt s₀ s y).symm (ξc j y)))
    (fun y => (τs y : T.E →L[ℝ] T.E).comp (((C.bAt s₀ s y).symm : T.E →L[ℝ] T.E).comp (η2c s j y)))
    (fun l => fun y => u_s y l j) (fun l => Gu l j)
    (fun l => (hcs l).1) huc.1 (fun l => (hcs l).2) (fun l => hGu_jet l j) hcomb_s
  filter_upwards [hleib, hsym_ae, ae_restrict_of_ae_restrict_of_subset hB54_32 hdet_s,
    ae_all_iff.mpr hR₁_formula, ae_all_iff.mpr hS₁_formula,
    ae_restrict_mem isOpen_ball.measurableSet] with y hy hsym hdet hR1f hS1f hyB54
  have hyP := P'.inPatch (subset_closure (hB2r_P' (hB54_2 hyB54)))
  have hb := congrArg (back y) hy
  simp only [map_add, map_sum, _root_.map_smul] at hb
  have hsum_back : (∑ l : Fin P'.dim, u_s y l j • (2 : ℝ) •
      back y (xs.raw.toCoords Ps.base (xs.raw.liftMap y) (((τs y : T.E →L[ℝ] T.E).comp (η1c s l y)) (planeDir 1)))) =
      ∑ l : Fin P'.dim, u_s y l j • (2 : ℝ) • P'.expr (fun z => η1c s l z (planeDir 1)) y :=
    Finset.sum_congr rfl fun l _ => by congr 2; exact hback_eta (η1c s l) hyB54
  erw [hback_eta (fun z => ((C.bAt s₀ s z).symm : T.E →L[ℝ] T.E).comp (η2c s j z)) hyB54, hsum_back] at hb
  have hLHS : (2 : ℝ) • P'.expr (fun z => (((C.bAt s₀ s z).symm : T.E →L[ℝ] T.E).comp (η2c s j z)) (planeDir 1)) y =
      (R₁ y * u_s y * (R₂ y)⁻¹).mulVec (fun l => T₂ y l j) := by
    have h1 : (2 : ℝ) • P'.expr (fun z => (((C.bAt s₀ s z).symm : T.E →L[ℝ] T.E).comp (η2c s j z)) (planeDir 1)) y =
        (patchMat P' (fun z => ((C.bAt s₀ s z).symm : T.E →L[ℝ] T.E)) y).mulVec (fun l => T₂ y l j) := by
      have := patchMat_mulVec_expr P' (fun z => ((C.bAt s₀ s z).symm : T.E →L[ℝ] T.E))
        (fun z => η2c s j z (planeDir 1)) hyP
      erw [← this, ← Matrix.mulVec_smul]
      rfl
    rw [h1]
    have hbinv : patchMat P' (fun z => ((C.bAt s₀ s z).symm : T.E →L[ℝ] T.E)) y =
        R₁ y * u_s y * (R₂ y)⁻¹ := by
      have hR2inv : R₂ y * (R₂ y)⁻¹ = 1 := Matrix.mul_nonsing_inv (R₂ y) hdet.2
      calc patchMat P' (fun z => ((C.bAt s₀ s z).symm : T.E →L[ℝ] T.E)) y
          = patchMat P' (fun z => ((C.bAt s₀ s z).symm : T.E →L[ℝ] T.E)) y * (R₂ y * (R₂ y)⁻¹) := by
            rw [hR2inv, Matrix.mul_one]
        _ = (patchMat P' (fun z => ((C.bAt s₀ s z).symm : T.E →L[ℝ] T.E)) y * b_s y) *
              (R₁ y * u_s y) * (R₂ y)⁻¹ := by
            rw [hsym]; simp only [Matrix.mul_assoc]
        _ = R₁ y * u_s y * (R₂ y)⁻¹ := by
            rw [hbb_inv y (hB54_2 hyB54), Matrix.one_mul]
    rw [hbinv]
  have hRHS : (∑ l, u_s y l j • (2 : ℝ) • P'.expr (fun z => η1c s l z (planeDir 1)) y) +
      (∑ l, Gu l j (0, 1) y • back y (Ps.vCoord (fun z => σs z (ξc l z)) y)) +
      (∑ l, Gu l j (1, 0) y • back y (Xs.complexAt (floerTS y).2 P'.base (Ps.uCoord y)
        (Ps.vCoord (fun z => σs z (ξc l z)) y))) =
      (T₁ y).mulVec (fun l => u_s y l j) +
      (R₁ y).mulVec (fun l => Gw l j (0, 1) y) +
      (S₁ y).mulVec (fun l => Gw l j (1, 0) y) := by
    ext k
    simp only [Pi.add_apply, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Matrix.mulVec, dotProduct]
    congr 1
    · congr 1
      · refine Finset.sum_congr rfl fun l _ => by simp only [T₁]; ring
      · refine Finset.sum_congr rfl fun l _ => by
          have h01 : Gu l j (0, 1) y = Gw l j (0, 1) y := by simp [Gu]
          rw [h01, ← congrFun (hR1f l) k, mul_comm]
    · refine Finset.sum_congr rfl fun l _ => by
        have h10 : Gu l j (1, 0) y = Gw l j (1, 0) y := by simp [Gu]
        rw [h10, ← congrFun (hS1f l) k, mul_comm]
  erw [hLHS, hRHS] at hb
  have hmul := congrArg ((R₁ y)⁻¹).mulVec hb
  have hR1inv : (R₁ y)⁻¹ * R₁ y = 1 := Matrix.nonsing_inv_mul (R₁ y) hdet.1
  simp only [Matrix.mulVec_add, Matrix.mulVec_mulVec] at hmul
  rw [show (R₁ y)⁻¹ * (R₁ y * u_s y * (R₂ y)⁻¹) = u_s y * (R₂ y)⁻¹ by
    simp only [← Matrix.mul_assoc, hR1inv, Matrix.one_mul], hR1inv, Matrix.one_mulVec] at hmul
  have hi := congrFun hmul i
  simp only [Pi.add_apply, Matrix.mulVec, dotProduct, Matrix.mul_apply, Finset.sum_mul,
    Finset.mul_sum] at hi
  have h1_term : ∑ l : Fin P'.dim, (∑ k : Fin P'.dim, u_s y i k * (R₂ y)⁻¹ k l) * T₂ y l j =
      (∑ l : Fin P'.dim, (u_s y i l - (1 : Matrix (Fin P'.dim) (Fin P'.dim) ℝ) i l) *
        ((R₂ y)⁻¹ * T₂ y) l j) + ((R₂ y)⁻¹ * T₂ y) i j := by
    have hrew : ∑ l : Fin P'.dim, (∑ k : Fin P'.dim, u_s y i k * (R₂ y)⁻¹ k l) * T₂ y l j =
        ∑ k : Fin P'.dim, u_s y i k * ((R₂ y)⁻¹ * T₂ y) k j := by
      simp only [Matrix.mul_apply, Finset.sum_mul, Finset.mul_sum]
      rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun l _ => by ring
    rw [hrew]
    have hsplit : ∑ k : Fin P'.dim, u_s y i k * ((R₂ y)⁻¹ * T₂ y) k j =
        (∑ k : Fin P'.dim, (u_s y i k - (1 : Matrix (Fin P'.dim) (Fin P'.dim) ℝ) i k) *
          ((R₂ y)⁻¹ * T₂ y) k j) +
        ∑ k : Fin P'.dim, (1 : Matrix (Fin P'.dim) (Fin P'.dim) ℝ) i k * ((R₂ y)⁻¹ * T₂ y) k j := by
      rw [← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun k _ => by ring
    rw [hsplit]
    congr 1
    simp [Matrix.one_apply]
  have h2_term : ∑ l : Fin P'.dim, (∑ k : Fin P'.dim, (R₁ y)⁻¹ i k * T₁ y k l) * u_s y l j =
      (∑ l : Fin P'.dim, ((R₁ y)⁻¹ * T₁ y) i l *
        (u_s y l j - (1 : Matrix (Fin P'.dim) (Fin P'.dim) ℝ) l j)) + ((R₁ y)⁻¹ * T₁ y) i j := by
    have hrew : ∑ l : Fin P'.dim, (∑ k : Fin P'.dim, (R₁ y)⁻¹ i k * T₁ y k l) * u_s y l j =
        ∑ l : Fin P'.dim, ((R₁ y)⁻¹ * T₁ y) i l * u_s y l j := by
      simp only [Matrix.mul_apply]
    rw [hrew]
    have hsplit : ∑ l : Fin P'.dim, ((R₁ y)⁻¹ * T₁ y) i l * u_s y l j =
        (∑ l : Fin P'.dim, ((R₁ y)⁻¹ * T₁ y) i l *
          (u_s y l j - (1 : Matrix (Fin P'.dim) (Fin P'.dim) ℝ) l j)) +
        ∑ l : Fin P'.dim, ((R₁ y)⁻¹ * T₁ y) i l * (1 : Matrix (Fin P'.dim) (Fin P'.dim) ℝ) l j := by
      rw [← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun l _ => by ring
    rw [hsplit]
    congr 1
    simp [Matrix.one_apply]
  have h3_term : ∑ l : Fin P'.dim, (∑ k : Fin P'.dim, (R₁ y)⁻¹ i k * S₁ y k l) * Gw l j (1, 0) y =
      ∑ l : Fin P'.dim, ((R₁ y)⁻¹ * S₁ y) i l * Gw l j (1, 0) y := by
    simp only [Matrix.mul_apply]
  simp only [Finset.sum_mul] at h1_term h2_term h3_term
  rw [h1_term, h2_term, h3_term] at hi
  linarith

set_option maxHeartbeats 1200000 in
/-- Uniform convergence `patchMat P' (aAt s₀ s)⁻¹ → 1` on `ball y₀ (5 * r / 4)`. -/
private theorem aAt_inv_unif_tendsto {T : FloerTarget} {p q : FloerEnd T} {k : ℕ} {δ : ℝ}
    {m₁ m₂ : FloerModelledDatum T p q k δ}
    {t₁ t₂ : FloerTransport m₁ m₂}
    {F₁ : FloerDataFamily m₁ m₂ t₁.W t₁.Y t₁.entry t₁.exit t₁.entry' t₁.exit'
      (fun s => (t₁.path s).1)}
    {F₂ : FloerDataFamily m₁ m₂ t₂.W t₂.Y t₂.entry t₂.exit t₂.entry' t₂.exit'
      (fun s => (t₂.path s).1)}
    (C : SameStageComparison t₁ t₂ F₁ F₂)
    (hmap : ∀ s : unitInterval, (F₁.stage s).map = (F₂.stage s).map)
    (s₀ : unitInterval)
    (P' : FloerPatch (F₁.stage s₀).includeData.1.raw)
    {y₀ : PlaneCoord} {r : ℝ} (hr : 0 < r)
    (hcb : closedBall y₀ (4 * r) ⊆ P'.region)
    (hua_inv : ∀ s, ∀ y ∈ ball y₀ (2 * r),
      patchMat P' (fun z => ((C.aAt s₀ s z).symm : T.E →L[ℝ] T.E)) y *
        patchMat P' (fun z => (C.aAt s₀ s z : T.E →L[ℝ] T.E)) y = 1 ∧
      patchMat P' (fun z => (C.aAt s₀ s z : T.E →L[ℝ] T.E)) y *
        patchMat P' (fun z => ((C.aAt s₀ s z).symm : T.E →L[ℝ] T.E)) y = 1) :
    ∀ ε > 0, ∀ᶠ s in 𝓝 s₀, ∀ y ∈ ball y₀ (5 * r / 4), ∀ i j,
      |patchMat P' (fun z => ((C.aAt s₀ s z).symm : T.E →L[ℝ] T.E)) y i j -
        (1 : Matrix (Fin P'.dim) (Fin P'.dim) ℝ) i j| ≤ ε := by
  let x₀ : FloerOperatorDatum := (F₁.stage s₀).includeData.1
  let X₀ : FloerCylinderInput := x₀.raw
  let baseT : T.M := P'.base
  have hP'_in : ∀ y ∈ closedBall y₀ (7 * r / 4),
      floerPoint (F₁.stage s₀).map y ∈ (extChartAt T.I baseT).source := by
    intro y hy
    have h := P'.inPatch (subset_closure (hcb (closedBall_subset_closedBall (by linarith) hy)))
    dsimp only [X₀, x₀, FloerStage.includeData, FloerCylinderInput.liftMap] at h
    exact h
  haveI := T.σ.finite
  haveI : T2Space T.E := t2Space_of_normed
  haveI : CompleteSpace T.E := completeSpace_of_finDim
  have hca := C.continuousOn_aAt hmap s₀ baseT
  let g : unitInterval × PlaneCoord → ((Fin P'.dim → ℝ) →L[ℝ] (Fin P'.dim → ℝ)) :=
    fun z => patchFibreMatrix P' (fun w => (C.aAt s₀ z.1 w : T.E →L[ℝ] T.E)) z.2
  let g_inv : unitInterval × PlaneCoord → ((Fin P'.dim → ℝ) →L[ℝ] (Fin P'.dim → ℝ)) :=
    fun z => patchFibreMatrix P' (fun w => ((C.aAt s₀ z.1 w).symm : T.E →L[ℝ] T.E)) z.2
  have hcont_a : ContinuousOn g (Set.univ ×ˢ closedBall y₀ (5 * r / 4)) := by
    have hsub : (Set.univ ×ˢ closedBall y₀ (5 * r / 4)) ⊆
        {z : unitInterval × PlaneCoord |
          floerPoint (F₁.stage s₀).map z.2 ∈ (extChartAt T.I baseT).source} := fun z hz =>
      hP'_in z.2 (closedBall_subset_closedBall (by linarith) hz.2)
    have hc1 := hca.mono hsub
    have hlin : Continuous (fun L : T.E →L[ℝ] T.E =>
        P'.frame.toContinuousLinearMap.comp (L.comp P'.frame.symm.toContinuousLinearMap)) :=
      (LipschitzWith.of_dist_le_mul (K := ‖P'.frame.toContinuousLinearMap‖₊ * ‖P'.frame.symm.toContinuousLinearMap‖₊)
        fun L₁ L₂ => by
          rw [dist_eq_norm, dist_eq_norm, ← ContinuousLinearMap.comp_sub, ← ContinuousLinearMap.sub_comp,
            NNReal.coe_mul, coe_nnnorm, coe_nnnorm]
          calc ‖P'.frame.toContinuousLinearMap.comp ((L₁ - L₂).comp P'.frame.symm.toContinuousLinearMap)‖
              ≤ ‖P'.frame.toContinuousLinearMap‖ * ‖(L₁ - L₂).comp P'.frame.symm.toContinuousLinearMap‖ :=
                ContinuousLinearMap.opNorm_comp_le _ _
            _ ≤ ‖P'.frame.toContinuousLinearMap‖ * (‖L₁ - L₂‖ * ‖P'.frame.symm.toContinuousLinearMap‖) :=
                mul_le_mul_of_nonneg_left (ContinuousLinearMap.opNorm_comp_le _ _) (norm_nonneg _)
            _ = (‖P'.frame.toContinuousLinearMap‖ * ‖P'.frame.symm.toContinuousLinearMap‖) * ‖L₁ - L₂‖ := by ring).continuous
    exact hlin.comp_continuousOn hc1
  have hcont_u : ∀ y ∈ closedBall y₀ (5 * r / 4),
      ContinuousWithinAt g_inv (Set.univ ×ˢ closedBall y₀ (5 * r / 4)) (s₀, y) := by
    intro y hy
    have hyP : X₀.liftMap y ∈ (extChartAt X₀.target.I P'.base).source :=
      P'.inPatch (subset_closure (hcb (closedBall_subset_closedBall (by linarith) hy)))
    have ha_s₀ : g (s₀, y) = ContinuousLinearMap.id ℝ (Fin P'.dim → ℝ) := by
      ext v
      have h2 := DFunLike.congr_fun (mfderiv_extChartAt_comp_symm' (T := X₀.target) P'.base (X₀.liftMap y) hyP)
        (P'.frame.symm v)
      have h2' : mfderiv X₀.target.I 𝓘(ℝ, X₀.target.E) (extChartAt X₀.target.I P'.base) (X₀.liftMap y)
          (mfderiv 𝓘(ℝ, X₀.target.E) X₀.target.I (extChartAt X₀.target.I P'.base).symm
            (extChartAt X₀.target.I P'.base (X₀.liftMap y)) (P'.frame.symm v)) = P'.frame.symm v := by
        simpa only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.id_apply] using h2
      simp only [g, patchFibreMatrix, floerFibreCoord, ContinuousLinearMap.comp_apply,
        ContinuousLinearEquiv.coe_coe, C.aAt_self, ContinuousLinearEquiv.refl_apply,
        ContinuousLinearMap.id_apply]
      erw [h2', P'.frame.apply_symm_apply]
    have hinv := (show ContinuousAt Ring.inverse (ContinuousLinearMap.id ℝ (Fin P'.dim → ℝ)) from
      NormedRing.inverse_continuousAt (1 : ((Fin P'.dim → ℝ) →L[ℝ] (Fin P'.dim → ℝ))ˣ))
    have hinv' : ContinuousAt Ring.inverse (g (s₀, y)) := by rw [ha_s₀]; exact hinv
    have hcomp : ContinuousWithinAt (Ring.inverse ∘ g) (Set.univ ×ˢ closedBall y₀ (5 * r / 4)) (s₀, y) :=
      hinv'.comp_continuousWithinAt (hcont_a (s₀, y) ⟨Set.mem_univ _, hy⟩)
    have heq_on : ∀ z ∈ (Set.univ ×ˢ closedBall y₀ (5 * r / 4)),
        (Ring.inverse ∘ g) z = g_inv z := by
      rintro ⟨s, z⟩ ⟨_, hz⟩
      have hzB : z ∈ ball y₀ (2 * r) := closedBall_subset_ball (by linarith) hz
      have hmul := hua_inv s z hzB
      have hclm1 : (g (s, z)).comp (g_inv (s, z)) = 1 := by
        refine ContinuousLinearMap.ext fun v => ?_
        have h := congrFun (congrArg Matrix.mulVec hmul.2) v
        rw [← Matrix.mulVec_mulVec, Matrix.one_mulVec] at h
        simpa only [g, g_inv, patchMat, matOfCLM_mulVec, ContinuousLinearMap.comp_apply,
          ContinuousLinearMap.one_apply] using h
      have hclm2 : (g_inv (s, z)).comp (g (s, z)) = 1 := by
        refine ContinuousLinearMap.ext fun v => ?_
        have h := congrFun (congrArg Matrix.mulVec hmul.1) v
        rw [← Matrix.mulVec_mulVec, Matrix.one_mulVec] at h
        simpa only [g, g_inv, patchMat, matOfCLM_mulVec, ContinuousLinearMap.comp_apply,
          ContinuousLinearMap.one_apply] using h
      let u : ((Fin P'.dim → ℝ) →L[ℝ] (Fin P'.dim → ℝ))ˣ := ⟨g (s, z), g_inv (s, z), hclm1, hclm2⟩
      exact Ring.inverse_unit u
    exact hcomp.congr (fun z hz => (heq_on z hz).symm) (heq_on (s₀, y) ⟨Set.mem_univ _, hy⟩).symm
  intro ε hε
  have hpt : ∀ y ∈ closedBall y₀ (5 * r / 4),
      ∃ (Us : Set unitInterval) (Vy : Set PlaneCoord), IsOpen Us ∧ IsOpen Vy ∧
        s₀ ∈ Us ∧ y ∈ Vy ∧ ∀ s ∈ Us, ∀ z ∈ Vy ∩ closedBall y₀ (5 * r / 4),
          ∀ i j, |patchMat P' (fun w => ((C.aAt s₀ s w).symm : T.E →L[ℝ] T.E)) z i j -
            (1 : Matrix (Fin P'.dim) (Fin P'.dim) ℝ) i j| ≤ ε := by
    intro y hy
    have hu_s₀ : g_inv (s₀, y) = ContinuousLinearMap.id ℝ (Fin P'.dim → ℝ) := by
      have hyP := P'.inPatch (subset_closure (hcb (closedBall_subset_closedBall (by linarith) hy)))
      ext v
      have h2 := DFunLike.congr_fun (mfderiv_extChartAt_comp_symm' (T := X₀.target) P'.base (X₀.liftMap y) hyP)
        (P'.frame.symm v)
      have h2' : mfderiv X₀.target.I 𝓘(ℝ, X₀.target.E) (extChartAt X₀.target.I P'.base) (X₀.liftMap y)
          (mfderiv 𝓘(ℝ, X₀.target.E) X₀.target.I (extChartAt X₀.target.I P'.base).symm
            (extChartAt X₀.target.I P'.base (X₀.liftMap y)) (P'.frame.symm v)) = P'.frame.symm v := by
        simpa only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.id_apply] using h2
      simp only [g_inv, patchFibreMatrix, floerFibreCoord, ContinuousLinearMap.comp_apply,
        ContinuousLinearEquiv.coe_coe, C.aAt_self, ContinuousLinearEquiv.refl_symm,
        ContinuousLinearEquiv.refl_apply, ContinuousLinearMap.id_apply]
      erw [h2', P'.frame.apply_symm_apply]
    have hnh := (Metric.tendsto_nhds.mp (hcont_u y hy) ε hε)
    rw [Filter.Eventually, mem_nhdsWithin_iff_exists_mem_nhds_inter] at hnh
    obtain ⟨W, hW, hWsub⟩ := hnh
    rw [nhds_prod_eq, Filter.mem_prod_iff] at hW
    obtain ⟨Us', hUs', Vy', hVy', hprod⟩ := hW
    obtain ⟨Us, hUs_sub, hUs_open, hs₀_Us⟩ := _root_.mem_nhds_iff.mp hUs'
    obtain ⟨Vy, hVy_sub, hVy_open, hy_Vy⟩ := _root_.mem_nhds_iff.mp hVy'
    refine ⟨Us, Vy, hUs_open, hVy_open, hs₀_Us, hy_Vy, fun s hs z hz i j => ?_⟩
    have hdist : ‖g_inv (s, z) - ContinuousLinearMap.id ℝ (Fin P'.dim → ℝ)‖ < ε := by
      have hm : dist (g_inv (s, z)) (g_inv (s₀, y)) < ε :=
        hWsub (a := (s, z)) ⟨hprod (show (s, z) ∈ Us' ×ˢ Vy' from ⟨hUs_sub hs, hVy_sub hz.1⟩), ⟨Set.mem_univ s, hz.2⟩⟩
      rw [hu_s₀, dist_eq_norm] at hm
      exact hm
    have hle : |patchMat P' (fun w => ((C.aAt s₀ s w).symm : T.E →L[ℝ] T.E)) z i j -
        (1 : Matrix (Fin P'.dim) (Fin P'.dim) ℝ) i j| ≤
        ‖g_inv (s, z) - ContinuousLinearMap.id ℝ (Fin P'.dim → ℝ)‖ := by
      have h1 : patchMat P' (fun w => ((C.aAt s₀ s w).symm : T.E →L[ℝ] T.E)) z i j -
          (1 : Matrix (Fin P'.dim) (Fin P'.dim) ℝ) i j =
          ((g_inv (s, z) - ContinuousLinearMap.id ℝ (Fin P'.dim → ℝ)) (Pi.single j 1)) i := by
        simp [g_inv, patchMat, matOfCLM, Pi.single_apply, Matrix.one_apply, eq_comm]
      rw [h1, ← Real.norm_eq_abs]
      have h2 := norm_le_pi_norm ((g_inv (s, z) - ContinuousLinearMap.id ℝ (Fin P'.dim → ℝ)) (Pi.single j 1)) i
      have h3 := ContinuousLinearMap.le_opNorm (g_inv (s, z) - ContinuousLinearMap.id ℝ (Fin P'.dim → ℝ))
        (Pi.single j (1 : ℝ))
      have h4 : ‖(Pi.single j (1 : ℝ) : Fin P'.dim → ℝ)‖ ≤ 1 := by
        rw [pi_norm_le_iff_of_nonneg zero_le_one]
        intro k; by_cases hk : k = j <;> simp [Pi.single_apply, hk]
      exact h2.trans (h3.trans (mul_le_of_le_one_right (norm_nonneg _) h4))
    exact hle.trans hdist.le
  choose Us Vy hUs_open hVy_open hs₀_Us hy_Vy hbd using hpt
  obtain ⟨t, ht⟩ := (isCompact_closedBall y₀ (5 * r / 4)).elim_finite_subcover
    (fun y : closedBall y₀ (5 * r / 4) => Vy y.val y.property)
    (fun y => hVy_open y.val y.property)
    (fun y hy => Set.mem_iUnion.mpr ⟨⟨y, hy⟩, hy_Vy y hy⟩)
  have hU_nhds : (⋂ y ∈ t, Us y.val y.property) ∈ 𝓝 s₀ :=
    (Filter.biInter_mem t.finite_toSet).mpr fun y _ => (hUs_open y.val y.property).mem_nhds (hs₀_Us y.val y.property)
  filter_upwards [hU_nhds] with s hs y hy i j
  have hyc : y ∈ closedBall y₀ (5 * r / 4) := ball_subset_closedBall hy
  obtain ⟨q, hqt, hyq⟩ := Set.mem_iUnion₂.mp (ht hyc)
  exact hbd q.val q.property s (Set.mem_iInter₂.mp hs q hqt) y ⟨hyq, hyc⟩ i j

set_option maxHeartbeats 2400000 in
/-- Local `W^{k-1,2}` convergence of `C.bAt s₀ s` to `1` on a small ball around any
`y₀ ∈ closure P.region`. -/
theorem bAt_ball_tendsto {T : FloerTarget} {p q : FloerEnd T} {k : ℕ} {δ : ℝ}
    {m₁ m₂ : FloerModelledDatum T p q k δ}
    {t₁ t₂ : FloerTransport m₁ m₂}
    {F₁ : FloerDataFamily m₁ m₂ t₁.W t₁.Y t₁.entry t₁.exit t₁.entry' t₁.exit'
      (fun s => (t₁.path s).1)}
    {F₂ : FloerDataFamily m₁ m₂ t₂.W t₂.Y t₂.entry t₂.exit t₂.entry' t₂.exit'
      (fun s => (t₂.path s).1)}
    (C : SameStageComparison t₁ t₂ F₁ F₂)
    (hmap : ∀ s : unitInterval, (F₁.stage s).map = (F₂.stage s).map)
    (s₀ : unitInterval)
    (P : FloerPatch (F₁.stage s₀).includeData.1.raw)
    {y₀ : PlaneCoord} (hy₀ : y₀ ∈ closure P.region) :
    ∃ r_out : ℝ, 0 < r_out ∧
      (∀ᶠ s in 𝓝 s₀, ∀ i j : Fin P.dim,
        IsChartSobolev (ball y₀ r_out) ((F₁.stage s₀).includeData.1.raw.k - 1) 2
          (fun y => patchMat P (fun z => (C.bAt s₀ s z : T.E →L[ℝ] T.E)) y i j -
            (1 : Matrix (Fin P.dim) (Fin P.dim) ℝ) i j)) ∧
      ∀ i j : Fin P.dim,
        Tendsto (fun s => chartSobolevNorm (ball y₀ r_out)
          ((F₁.stage s₀).includeData.1.raw.k - 1) 2
          (fun y => patchMat P (fun z => (C.bAt s₀ s z : T.E →L[ℝ] T.E)) y i j -
            (1 : Matrix (Fin P.dim) (Fin P.dim) ℝ) i j))
          (𝓝 s₀) (𝓝 0) := by
  let x₀ : FloerOperatorDatum := (F₁.stage s₀).includeData.1
  let X₀ : FloerCylinderInput := x₀.raw
  let m : ℕ := X₀.k - 1
  have hm : 4 ≤ m := four_le_pred_order x₀
  have hmk : m + 1 = X₀.k := Nat.sub_add_cancel (by have := four_le_order x₀; omega)
  let d : ℕ := P.dim
  -- Step 1: Enlarge `P` to `P'` and build local test sections `w_c, w_0, w_1` on `ball y₀ (2 * r)`!
  let P' := enlargePatch P
  have hPP' : IsChartRelCompact P.region P'.region := enlargePatch_relCompact P
  obtain ⟨r, hr, hr4, hcb, htest⟩ :=
    exists_local_test_sections (F₁.src s₀) P hy₀
  have hφc_cd : ContDiff ℝ ∞ (fun _ : PlaneCoord => (1 : ℝ)) := contDiff_const
  have hφ0_cd : ContDiff ℝ ∞ (fun y : PlaneCoord => y 0 - y₀ 0) :=
    ((EuclideanSpace.proj (0 : Fin 2) : PlaneCoord →L[ℝ] ℝ).contDiff).sub contDiff_const
  have hφ1_cd : ContDiff ℝ ∞ (fun y : PlaneCoord => y 1 - y₀ 1) :=
    ((EuclideanSpace.proj (1 : Fin 2) : PlaneCoord →L[ℝ] ℝ).contDiff).sub contDiff_const
  choose wc ξc hwc_rel hwc_expr using fun j => htest _ hφc_cd j
  choose w0 ξ0 hw0_rel hw0_expr using fun j => htest _ hφ0_cd j
  choose w1 ξ1 hw1_rel hw1_expr using fun j => htest _ hφ1_cd j
  -- Step 2: Re-centered operators `Q₁ s` and `Q₂ s` on `(F₁.Ws s₀, F₁.Ys s₀)`!
  let Q₁ : unitInterval → (F₁.Ws s₀ →L[ℝ] F₁.Ys s₀) := fun s =>
    (F₁.Ψ s₀).toContinuousLinearMap.comp
      ((t₁.path s).val.comp (F₁.Φ s₀).symm.toContinuousLinearMap)
  let Q₂ : unitInterval → (F₁.Ws s₀ →L[ℝ] F₁.Ys s₀) := fun s =>
    ((C.f s₀).symm.toContinuousLinearMap.comp (F₂.Ψ s₀).toContinuousLinearMap).comp
      ((t₂.path s).val.comp ((F₂.Φ s₀).symm.toContinuousLinearMap.comp (C.e s₀).toContinuousLinearMap))
  have hQ₁_self : Q₁ s₀ = F₁.op s₀ := by
    ext w
    simp only [Q₁, ContinuousLinearMap.comp_apply, ContinuousLinearEquiv.coe_coe, F₁.path_eq s₀,
      conjugated_apply, ContinuousLinearEquiv.symm_symm, ContinuousLinearEquiv.apply_symm_apply]
  have hQ₂_self : Q₂ s₀ = F₁.op s₀ := by
    ext w
    simp only [Q₂, ContinuousLinearMap.comp_apply, ContinuousLinearEquiv.coe_coe, F₂.path_eq s₀,
      conjugated_apply, ContinuousLinearEquiv.symm_symm, ContinuousLinearEquiv.apply_symm_apply]
    have hconj := DFunLike.congr_fun (C.op_conj s₀) (C.e s₀ w)
    simp only [conjugated_apply, ContinuousLinearEquiv.symm_apply_apply] at hconj
    rw [hconj, ContinuousLinearEquiv.symm_apply_apply]
  have hQ₂_conj : ∀ s w, Q₂ s w = C.B_at s₀ s (Q₁ s ((C.A_at s₀ s).symm w)) := by
    intro s w
    have hpath := DFunLike.congr_fun (C.path_conj s)
      ((F₂.Φ s₀).symm (C.e s₀ w))
    simp only [Q₂, Q₁, SameStageComparison.B_at, SameStageComparison.A_at,
      ContinuousLinearMap.comp_apply, ContinuousLinearEquiv.coe_coe,
      ContinuousLinearEquiv.trans_apply, ContinuousLinearEquiv.symm_trans_apply,
      ContinuousLinearEquiv.symm_symm, conjugated_apply] at hpath ⊢
    rw [hpath, (F₁.Ψ s₀).symm_apply_apply, (F₁.Φ s₀).symm_apply_apply]
  have hQ₁_cont : Continuous Q₁ := by
    have hlin : Continuous (fun D : t₁.W →L[ℝ] t₁.Y =>
        (F₁.Ψ s₀).toContinuousLinearMap.comp (D.comp (F₁.Φ s₀).symm.toContinuousLinearMap)) :=
      (LipschitzWith.of_dist_le_mul (K := ‖(F₁.Ψ s₀).toContinuousLinearMap‖₊ * ‖(F₁.Φ s₀).symm.toContinuousLinearMap‖₊)
        fun D₁ D₂ => by
          rw [dist_eq_norm, dist_eq_norm, ← ContinuousLinearMap.comp_sub, ← ContinuousLinearMap.sub_comp,
            NNReal.coe_mul, coe_nnnorm, coe_nnnorm]
          calc ‖(F₁.Ψ s₀).toContinuousLinearMap.comp ((D₁ - D₂).comp (F₁.Φ s₀).symm.toContinuousLinearMap)‖
              ≤ ‖(F₁.Ψ s₀).toContinuousLinearMap‖ * ‖(D₁ - D₂).comp (F₁.Φ s₀).symm.toContinuousLinearMap‖ :=
                ContinuousLinearMap.opNorm_comp_le _ _
            _ ≤ ‖(F₁.Ψ s₀).toContinuousLinearMap‖ * (‖D₁ - D₂‖ * ‖(F₁.Φ s₀).symm.toContinuousLinearMap‖) :=
                mul_le_mul_of_nonneg_left (ContinuousLinearMap.opNorm_comp_le _ _) (norm_nonneg _)
            _ = (‖(F₁.Ψ s₀).toContinuousLinearMap‖ * ‖(F₁.Φ s₀).symm.toContinuousLinearMap‖) * ‖D₁ - D₂‖ := by ring).continuous
    exact hlin.comp (continuous_subtype_val.comp t₁.path.continuous)
  have hQ₂_cont : Continuous Q₂ := by
    let L₂ : t₂.Y →L[ℝ] F₁.Ys s₀ := (C.f s₀).symm.toContinuousLinearMap.comp (F₂.Ψ s₀).toContinuousLinearMap
    let R₂ : F₁.Ws s₀ →L[ℝ] t₂.W := (F₂.Φ s₀).symm.toContinuousLinearMap.comp (C.e s₀).toContinuousLinearMap
    have hlin : Continuous (fun D : t₂.W →L[ℝ] t₂.Y => L₂.comp (D.comp R₂)) :=
      (LipschitzWith.of_dist_le_mul (K := ‖L₂‖₊ * ‖R₂‖₊) fun D₁ D₂ => by
        rw [dist_eq_norm, dist_eq_norm, ← ContinuousLinearMap.comp_sub, ← ContinuousLinearMap.sub_comp,
          NNReal.coe_mul, coe_nnnorm, coe_nnnorm]
        calc ‖L₂.comp ((D₁ - D₂).comp R₂)‖
            ≤ ‖L₂‖ * ‖(D₁ - D₂).comp R₂‖ := ContinuousLinearMap.opNorm_comp_le _ _
          _ ≤ ‖L₂‖ * (‖D₁ - D₂‖ * ‖R₂‖) :=
              mul_le_mul_of_nonneg_left (ContinuousLinearMap.opNorm_comp_le _ _) (norm_nonneg _)
          _ = (‖L₂‖ * ‖R₂‖) * ‖D₁ - D₂‖ := by ring).continuous
    exact hlin.comp (continuous_subtype_val.comp t₂.path.continuous)
  -- Pick representatives of `Q₁ s` and `Q₂ s` applied to the test sections `wc j, w0 j, w1 j`!
  choose η1c hη1c using fun s j => (F₁.tgt s₀).isRealization.exists_rep (Q₁ s (wc j))
  choose η10 hη10 using fun s j => (F₁.tgt s₀).isRealization.exists_rep (Q₁ s (w0 j))
  choose η11 hη11 using fun s j => (F₁.tgt s₀).isRealization.exists_rep (Q₁ s (w1 j))
  choose η2c hη2c using fun s j => (F₁.tgt s₀).isRealization.exists_rep (Q₂ s (wc j))
  choose η21 hη21 using fun s j => (F₁.tgt s₀).isRealization.exists_rep (Q₂ s (w1 j))
  -- Define matrices `T₁, R₁, S₁, T₂, R₂` on `PlaneCoord`!
  let T₁ : unitInterval → PlaneCoord → Matrix (Fin P'.dim) (Fin P'.dim) ℝ :=
    fun s y i j => 2 * P'.expr (fun z => η1c s j z (planeDir 1)) y i
  let T₂ : unitInterval → PlaneCoord → Matrix (Fin P'.dim) (Fin P'.dim) ℝ :=
    fun s y i j => 2 * P'.expr (fun z => η2c s j z (planeDir 1)) y i
  let R₁ : unitInterval → PlaneCoord → Matrix (Fin P'.dim) (Fin P'.dim) ℝ :=
    fun s y i j => 2 * P'.expr (fun z => η11 s j z (planeDir 1)) y i - (y 1 - y₀ 1) * T₁ s y i j
  let S₁ : unitInterval → PlaneCoord → Matrix (Fin P'.dim) (Fin P'.dim) ℝ :=
    fun s y i j => 2 * P'.expr (fun z => η10 s j z (planeDir 1)) y i - (y 0 - y₀ 0) * T₁ s y i j
  let R₂ : unitInterval → PlaneCoord → Matrix (Fin P'.dim) (Fin P'.dim) ℝ :=
    fun s y i j => 2 * P'.expr (fun z => η21 s j z (planeDir 1)) y i - (y 1 - y₀ 1) * T₂ s y i j
  -- Helper: from `Q s w → Q s₀ w` in `F₁.Ys s₀`, get `W^{m,2}(ball y₀ (2 * r))` convergence of `2 * P'.expr (η s · (∂_1))`!
  obtain ⟨Ct, hCt0, hCt⟩ := targetModel_patch_norm_bound (F₁.tgt s₀) P'
  let B2r : Set PlaneCoord := ball y₀ (2 * r)
  have hB2r_P' : B2r ⊆ P'.region := (ball_subset_ball (by linarith)).trans (ball_subset_closedBall.trans hcb)
  have hB2r_fin : volume B2r ≠ ⊤ := measure_ball_lt_top.ne
  have hrel_74_2 : IsChartRelCompact (ball y₀ (7 * r / 4)) B2r := by
    rw [IsChartRelCompact, closure_ball y₀ (by positivity)]
    exact ⟨isCompact_closedBall _ _, closedBall_subset_ball (by linarith)⟩
  have hrel_32_74 : IsChartRelCompact (ball y₀ (3 * r / 2)) (ball y₀ (7 * r / 4)) := by
    rw [IsChartRelCompact, closure_ball y₀ (by positivity)]
    exact ⟨isCompact_closedBall _ _, closedBall_subset_ball (by linarith)⟩
  have hQ_expr_tend : ∀ (Q : unitInterval → (F₁.Ws s₀ →L[ℝ] F₁.Ys s₀)), Continuous Q →
      ∀ (w : F₁.Ws s₀) (η : unitInterval → FloerForms X₀),
      (∀ s, (F₁.tgt s₀).rel (Q s w) (η s)) →
      (∀ s i, IsChartSobolev B2r m 2 (fun y => 2 * P'.expr (fun z => η s z (planeDir 1)) y i)) ∧
      ∀ i, Tendsto (fun s => chartSobolevNorm B2r m 2
        (fun y => 2 * P'.expr (fun z => η s z (planeDir 1)) y i -
          2 * P'.expr (fun z => η s₀ z (planeDir 1)) y i)) (𝓝 s₀) (𝓝 0) := by
    intro Q hQc w η hη
    have hsob_P' : ∀ s i, IsChartSobolev P'.region m 2 (fun y => P'.expr (fun z => η s z (planeDir 1)) y i) :=
      fun s i => (((F₁.tgt s₀).isRealization.rep_mem _ _ (hη s)).2.2 1).1 P' i
    have hsob_B2r : ∀ s i, IsChartSobolev B2r m 2 (fun y => 2 * P'.expr (fun z => η s z (planeDir 1)) y i) :=
      fun s i => chartSobolev_smul B2r isOpen_ball m 2 two_exp_eb 2 _
        (isChartSobolevVec_restrict (ι := Unit) P'.region B2r isOpen_ball hB2r_P' m 2
          (f := fun y _ => P'.expr (fun z => η s z (planeDir 1)) y i) (fun _ => hsob_P' s i) ())
    refine ⟨hsob_B2r, fun i => ?_⟩
    have hdiff_rel : ∀ s, (F₁.tgt s₀).rel (Q s w - Q s₀ w) (fun z => η s z - η s₀ z) := by
      intro s
      have h1 := (F₁.tgt s₀).isRealization.rel_add (Q s w) ((-1 : ℝ) • Q s₀ w)
        (η s) ((-1 : ℝ) • η s₀) (hη s) ((F₁.tgt s₀).isRealization.rel_smul (-1) (Q s₀ w) (η s₀) (hη s₀))
      simpa only [neg_one_smul, sub_eq_add_neg] using h1
    have hle : ∀ s, chartSobolevNorm B2r m 2
        (fun y => 2 * P'.expr (fun z => η s z (planeDir 1)) y i -
          2 * P'.expr (fun z => η s₀ z (planeDir 1)) y i) ≤
        2 * Ct * ‖Q s w - Q s₀ w‖ := by
      intro s
      have hsub_eq : (fun y => 2 * P'.expr (fun z => η s z (planeDir 1)) y i -
          2 * P'.expr (fun z => η s₀ z (planeDir 1)) y i) =
          fun y => 2 * P'.expr (fun z => (η s z - η s₀ z) (planeDir 1)) y i := by
        funext y
        simp only [FloerPatch.expr, ContinuousLinearMap.sub_apply, map_sub, Pi.sub_apply]
        ring
      rw [hsub_eq]
      have hds : IsChartSobolev P'.region m 2
          (fun y => P'.expr (fun z => (η s z - η s₀ z) (planeDir 1)) y i) :=
        (((F₁.tgt s₀).isRealization.rep_mem _ _ (hdiff_rel s)).2.2 1).1 P' i
      have hds_B : IsChartSobolev B2r m 2
          (fun y => P'.expr (fun z => (η s z - η s₀ z) (planeDir 1)) y i) :=
        isChartSobolevVec_restrict (ι := Unit) P'.region B2r isOpen_ball hB2r_P' m 2
          (f := fun y _ => P'.expr (fun z => (η s z - η s₀ z) (planeDir 1)) y i) (fun _ => hds) ()
      rw [chartSobolevNorm_smul B2r isOpen_ball m 2 two_exp_eb 2 _ hds_B, abs_of_pos two_pos]
      have hr1 := chartSobolevNorm_restrict hB2r_P' hds
      have hr2 : chartSobolevNorm P'.region m 2
          (fun y => P'.expr (fun z => (η s z - η s₀ z) (planeDir 1)) y i) ≤
          chartSobolevNormVec P'.region m 2 (P'.expr (fun z => (η s z - η s₀ z) (planeDir 1))) :=
        Finset.single_le_sum (f := fun j => chartSobolevNorm P'.region m 2
            (fun y => P'.expr (fun z => (η s z - η s₀ z) (planeDir 1)) y j))
          (fun _ _ => ENNReal.toReal_nonneg) (Finset.mem_univ i)
      have hr3 := hCt (Q s w - Q s₀ w) (fun z => η s z - η s₀ z) (hdiff_rel s)
      calc 2 * chartSobolevNorm B2r m 2 _ ≤ 2 * (Ct * ‖Q s w - Q s₀ w‖) :=
            mul_le_mul_of_nonneg_left (hr1.trans (hr2.trans hr3)) (by norm_num)
        _ = 2 * Ct * ‖Q s w - Q s₀ w‖ := by ring
    have hnorm_t : Tendsto (fun s => ‖Q s w - Q s₀ w‖) (𝓝 s₀) (𝓝 0) :=
      tendsto_iff_norm_sub_tendsto_zero.mp ((hQc.clm_apply continuous_const).continuousAt)
    exact squeeze_zero (fun _ => ENNReal.toReal_nonneg) hle
      (by simpa only [mul_zero] using hnorm_t.const_mul (2 * Ct))
  -- From `hQ_expr_tend` and `product_local`, get `W^{m,2}(ball y₀ (7 * r / 4))` convergence of `T₁, T₂, R₁, S₁, R₂`!
  let B74 : Set PlaneCoord := ball y₀ (7 * r / 4)
  let B32 : Set PlaneCoord := ball y₀ (3 * r / 2)
  have hB74_fin : volume B74 ≠ ⊤ := measure_ball_lt_top.ne
  have hB32_fin : volume B32 ≠ ⊤ := measure_ball_lt_top.ne
  have hT₁_sob : ∀ s i j, IsChartSobolev B2r m 2 (fun y => T₁ s y i j) :=
    fun s i j => (hQ_expr_tend Q₁ hQ₁_cont (wc j) (fun s' => η1c s' j) (fun s' => hη1c s' j)).1 s i
  have hT₁_tend : ∀ i j, Tendsto (fun s => chartSobolevNorm B2r m 2 (fun y => T₁ s y i j - T₁ s₀ y i j))
      (𝓝 s₀) (𝓝 0) :=
    fun i j => (hQ_expr_tend Q₁ hQ₁_cont (wc j) (fun s' => η1c s' j) (fun s' => hη1c s' j)).2 i
  have hT₂_sob : ∀ s i j, IsChartSobolev B2r m 2 (fun y => T₂ s y i j) :=
    fun s i j => (hQ_expr_tend Q₂ hQ₂_cont (wc j) (fun s' => η2c s' j) (fun s' => hη2c s' j)).1 s i
  have hT₂_tend : ∀ i j, Tendsto (fun s => chartSobolevNorm B2r m 2 (fun y => T₂ s y i j - T₂ s₀ y i j))
      (𝓝 s₀) (𝓝 0) :=
    fun i j => (hQ_expr_tend Q₂ hQ₂_cont (wc j) (fun s' => η2c s' j) (fun s' => hη2c s' j)).2 i
  have hT₂_eq_T₁_s₀ : ∀ i j, (fun y => T₂ s₀ y i j) =ᵐ[volume.restrict B2r] fun y => T₁ s₀ y i j := by
    intro i j
    have heq_v : Q₂ s₀ (wc j) = Q₁ s₀ (wc j) := by rw [hQ₁_self, hQ₂_self]
    have hae := targetModel_rel_ae_eq (F₁.tgt s₀) (heq_v ▸ hη2c s₀ j) (hη1c s₀ j)
    filter_upwards [ae_restrict_of_ae hae] with y hy
    simp [T₂, T₁, FloerPatch.expr, hy]
  -- Helper for `R₁, S₁, R₂`: subtracting smooth linear function `(y d - y₀ d) * T s` preserves `W^{m,2}` and convergence on `B74 ⋐ B2r`!
  obtain ⟨Cp, hCp0, hCp⟩ := product_local isOpen_ball isOpen_ball hrel_74_2 m 2 two_exp_eb (ptwise_cond_zero hm)
  have hlin_sob : ∀ (dir : Fin 2), IsChartSobolev B2r m 2 (fun y => y dir - y₀ dir) := fun dir =>
    contDiff_isChartSobolev_of_compact_closure isOpen_ball
      (by rw [closure_ball y₀ (by positivity)]; exact isCompact_closedBall _ _) m
      (((EuclideanSpace.proj dir : PlaneCoord →L[ℝ] ℝ).contDiff).sub contDiff_const)
  have hsub_lin_tend : ∀ (F G : unitInterval → PlaneCoord → ℝ) (dir : Fin 2),
      (∀ s, IsChartSobolev B2r m 2 (F s)) →
      (∀ s, IsChartSobolev B2r m 2 (G s)) →
      Tendsto (fun s => chartSobolevNorm B2r m 2 (fun y => F s y - F s₀ y)) (𝓝 s₀) (𝓝 0) →
      Tendsto (fun s => chartSobolevNorm B2r m 2 (fun y => G s y - G s₀ y)) (𝓝 s₀) (𝓝 0) →
      (∀ s, IsChartSobolev B74 m 2 (fun y => F s y - (y dir - y₀ dir) * G s y)) ∧
      Tendsto (fun s => chartSobolevNorm B74 m 2
        (fun y => (F s y - (y dir - y₀ dir) * G s y) - (F s₀ y - (y dir - y₀ dir) * G s₀ y)))
        (𝓝 s₀) (𝓝 0) := by
    intro F G dir hF hG hFt hGt
    have h74_2 : B74 ⊆ B2r := ball_subset_ball (by linarith)
    refine ⟨fun s => sobolev_sub isOpen_ball
      (isChartSobolevVec_restrict (ι := Unit) B2r B74 isOpen_ball h74_2 m 2
        (f := fun y _ => F s y) (fun _ => hF s) ())
      (hCp _ _ (hlin_sob dir) (hG s)).1, ?_⟩
    have hle : ∀ s, chartSobolevNorm B74 m 2
        (fun y => (F s y - (y dir - y₀ dir) * G s y) - (F s₀ y - (y dir - y₀ dir) * G s₀ y)) ≤
        chartSobolevNorm B2r m 2 (fun y => F s y - F s₀ y) +
        Cp * chartSobolevNorm B2r m 2 (fun y => y dir - y₀ dir) *
          chartSobolevNorm B2r m 2 (fun y => G s y - G s₀ y) := by
      intro s
      have heq : (fun y => (F s y - (y dir - y₀ dir) * G s y) - (F s₀ y - (y dir - y₀ dir) * G s₀ y)) =
          fun y => (F s y - F s₀ y) - (y dir - y₀ dir) * (G s y - G s₀ y) := by funext y; ring
      rw [heq]
      have h1 := sobolev_sub isOpen_ball (hF s) (hF s₀)
      have h2 := sobolev_sub isOpen_ball (hG s) (hG s₀)
      have h1r := isChartSobolevVec_restrict (ι := Unit) B2r B74 isOpen_ball h74_2 m 2
        (f := fun y _ => F s y - F s₀ y) (fun _ => h1) ()
      have hp := hCp _ _ (hlin_sob dir) h2
      exact (sobolev_norm_sub_le isOpen_ball h1r hp.1).trans
        (add_le_add (chartSobolevNorm_restrict h74_2 h1) hp.2)
    exact squeeze_zero (fun _ => ENNReal.toReal_nonneg) hle
      (by simpa only [mul_zero, add_zero] using
        hFt.add (hGt.const_mul (Cp * chartSobolevNorm B2r m 2 (fun y => y dir - y₀ dir))))
  have hR₁_prop := fun i j => hsub_lin_tend
    (fun s y => 2 * P'.expr (fun z => η11 s j z (planeDir 1)) y i) (fun s y => T₁ s y i j) 1
    (fun s => (hQ_expr_tend Q₁ hQ₁_cont (w1 j) (fun s' => η11 s' j) (fun s' => hη11 s' j)).1 s i)
    (fun s => hT₁_sob s i j)
    ((hQ_expr_tend Q₁ hQ₁_cont (w1 j) (fun s' => η11 s' j) (fun s' => hη11 s' j)).2 i)
    (hT₁_tend i j)
  have hS₁_prop := fun i j => hsub_lin_tend
    (fun s y => 2 * P'.expr (fun z => η10 s j z (planeDir 1)) y i) (fun s y => T₁ s y i j) 0
    (fun s => (hQ_expr_tend Q₁ hQ₁_cont (w0 j) (fun s' => η10 s' j) (fun s' => hη10 s' j)).1 s i)
    (fun s => hT₁_sob s i j)
    ((hQ_expr_tend Q₁ hQ₁_cont (w0 j) (fun s' => η10 s' j) (fun s' => hη10 s' j)).2 i)
    (hT₁_tend i j)
  have hR₂_prop := fun i j => hsub_lin_tend
    (fun s y => 2 * P'.expr (fun z => η21 s j z (planeDir 1)) y i) (fun s y => T₂ s y i j) 1
    (fun s => (hQ_expr_tend Q₂ hQ₂_cont (w1 j) (fun s' => η21 s' j) (fun s' => hη21 s' j)).1 s i)
    (fun s => hT₂_sob s i j)
    ((hQ_expr_tend Q₂ hQ₂_cont (w1 j) (fun s' => η21 s' j) (fun s' => hη21 s' j)).2 i)
    (hT₂_tend i j)
  -- Step 3: Compute `R₁ s₀ = 1`, `R₂ s₀ = 1`, `S₁ s₀ = J_P` a.e. on `B74` using `floerWeakEquation_local_leibniz`!
  let J_P : PlaneCoord → Matrix (Fin P'.dim) (Fin P'.dim) ℝ := fun y =>
    matOfCLM (P'.frame.toContinuousLinearMap.comp
      ((X₀.complexAt (floerTS y).2 P'.base (P'.uCoord y)).comp P'.frame.symm.toContinuousLinearMap))
  have hJ_P_sq : J_P y₀ * J_P y₀ = -1 := local_J_P_sq P' hr hcb
  have hJ_P_cont : ∀ i j, ContinuousOn (fun y => J_P y i j) (ball y₀ (7 * r / 4)) :=
    local_J_P_cont P' hr hcb
  -- Evaluate `R₁ s₀`, `R₂ s₀`, `S₁ s₀` a.e. on `B74` via `floerWeakEquation_local_leibniz`!
  obtain ⟨C₀⟩ := (F₁.models s₀).1
  obtain ⟨Gaff0, hGaff0, hGaff0_10, hGaff0_01⟩ :=
    hasChartWeakJet_coord_sub (y₀ := y₀) (by positivity : 0 < 2 * r) X₀.k (four_le_order x₀) 0
  obtain ⟨Gaff1, hGaff1, hGaff1_10, hGaff1_01⟩ :=
    hasChartWeakJet_coord_sub (y₀ := y₀) (by positivity : 0 < 2 * r) X₀.k (four_le_order x₀) 1
  have hcomb_aff : ∀ (dir : Fin 2) (j : Fin P'.dim),
      (if dir = 0 then ξ0 j else ξ1 j) =ᵐ[volume.restrict B2r]
        fun y => ∑ _ : Unit, (y dir - y₀ dir) • ξc j y := by
    intro dir j
    filter_upwards [ae_restrict_mem isOpen_ball.measurableSet] with y hy
    have hyP : X₀.liftMap y ∈ (extChartAt X₀.target.I P'.base).source :=
      P'.inPatch (subset_closure (hcb (ball_subset_closedBall (ball_subset_ball (by linarith) hy))))
    have hec := hwc_expr j y hy
    simp only [Finset.univ_unique, Finset.sum_singleton]
    have hcoord : X₀.toCoords P'.base (X₀.liftMap y) ((if dir = 0 then ξ0 j else ξ1 j) y) =
        X₀.toCoords P'.base (X₀.liftMap y) ((y dir - y₀ dir) • ξc j y) := by
      apply P'.frame.injective
      rw [_root_.map_smul, _root_.map_smul]
      change P'.expr (if dir = 0 then ξ0 j else ξ1 j) y = (y dir - y₀ dir) • P'.expr (ξc j) y
      rw [hec, one_smul]
      fin_cases dir
      · simpa using hw0_expr j y hy
      · simpa using hw1_expr j y hy
    have h1 := DFunLike.congr_fun (mfderiv_extChartAt_symm_comp' P'.base (X₀.liftMap y) hyP)
      ((if dir = 0 then ξ0 j else ξ1 j) y)
    have h2 := DFunLike.congr_fun (mfderiv_extChartAt_symm_comp' P'.base (X₀.liftMap y) hyP)
      ((y dir - y₀ dir) • ξc j y)
    have h3 := congrArg (mfderiv 𝓘(ℝ, X₀.target.E) X₀.target.I (extChartAt X₀.target.I P'.base).symm
      (extChartAt X₀.target.I P'.base (X₀.liftMap y))) hcoord
    exact h1.symm.trans (h3.trans h2)
  have hR₁_s₀ : ∀ i j, (fun y => R₁ s₀ y i j) =ᵐ[volume.restrict B74]
      fun _ => (1 : Matrix (Fin P'.dim) (Fin P'.dim) ℝ) i j := by
    intro i j
    have hleib := floerWeakEquation_local_leibniz (four_le_order x₀) C₀ P'
      (r₁ := 7 * r / 4) (r₂ := 2 * r) (by positivity)
      (by linarith) ((closedBall_subset_closedBall (by linarith)).trans hcb)
      (fun _ : Unit => ξc j) (fun _ : Unit => η1c s₀ j) (ξ1 j) (η11 s₀ j)
      (fun _ : Unit => fun y => y 1 - y₀ 1) (fun _ : Unit => Gaff1)
      (fun _ => (F₁.models s₀).weak C₀ (hwc_rel j) (hQ₁_self ▸ hη1c s₀ j))
      ((F₁.models s₀).weak C₀ (hw1_rel j) (hQ₁_self ▸ hη11 s₀ j))
      (fun _ => ((F₁.src s₀).isRealization.rep_mem _ _ (hwc_rel j)).2.1 P')
      (fun _ => hGaff1) (by simpa using hcomb_aff 1 j)
    have h74_2 : B74 ⊆ B2r := ball_subset_ball (by linarith)
    filter_upwards [hleib, ae_restrict_of_ae_restrict_of_subset h74_2 hGaff1_10,
      ae_restrict_of_ae_restrict_of_subset h74_2 hGaff1_01,
      ae_restrict_mem isOpen_ball.measurableSet] with y hy hg10 hg01 hyB74
    have hfr := congrArg (fun v => P'.frame v i) hy
    simp only [Finset.univ_unique, Finset.sum_singleton, hg10, hg01, ↓reduceIte, one_ne_zero,
      zero_smul, one_smul, add_zero, map_add, _root_.map_smul, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
      FloerPatch.vCoord_frame] at hfr
    have hec := congrFun (hwc_expr j y (ball_subset_ball (by linarith) hyB74)) i
    simp only [one_smul, Pi.single_apply] at hec
    change 2 * P'.expr (fun z => η11 s₀ j z (planeDir 1)) y i -
      (y 1 - y₀ 1) * (2 * P'.expr (fun z => η1c s₀ j z (planeDir 1)) y i) = _
    simp only [FloerPatch.expr, FloerCylinderInput.toCoords, FloerCylinderInput.localChart,
      X₀, x₀, P'] at hfr hec ⊢
    rw [hec] at hfr
    have hsub := sub_eq_iff_eq_add'.mpr hfr
    exact hsub.trans (by by_cases hij : i = j <;> simp [Matrix.one_apply, hij])
  have hR₂_s₀ : ∀ i j, (fun y => R₂ s₀ y i j) =ᵐ[volume.restrict B74]
      fun _ => (1 : Matrix (Fin P'.dim) (Fin P'.dim) ℝ) i j := by
    intro i j
    have heq1 : Q₂ s₀ (w1 j) = Q₁ s₀ (w1 j) := by rw [hQ₁_self, hQ₂_self]
    have hae1 := targetModel_rel_ae_eq (F₁.tgt s₀) (heq1 ▸ hη21 s₀ j) (hη11 s₀ j)
    filter_upwards [hR₁_s₀ i j, ae_restrict_of_ae hae1,
      ae_restrict_of_ae_restrict_of_subset (ball_subset_ball (by linarith)) (hT₂_eq_T₁_s₀ i j)] with y hy1 hyη hyT
    simp only [R₂, R₁, FloerPatch.expr] at hy1 ⊢
    rw [hyη, hyT]; exact hy1
  have hS₁_s₀ : ∀ i j, (fun y => S₁ s₀ y i j) =ᵐ[volume.restrict B74] fun y => J_P y i j := by
    intro i j
    have hleib := floerWeakEquation_local_leibniz (four_le_order x₀) C₀ P'
      (r₁ := 7 * r / 4) (r₂ := 2 * r) (by positivity)
      (by linarith) ((closedBall_subset_closedBall (by linarith)).trans hcb)
      (fun _ : Unit => ξc j) (fun _ : Unit => η1c s₀ j) (ξ0 j) (η10 s₀ j)
      (fun _ : Unit => fun y => y 0 - y₀ 0) (fun _ : Unit => Gaff0)
      (fun _ => (F₁.models s₀).weak C₀ (hwc_rel j) (hQ₁_self ▸ hη1c s₀ j))
      ((F₁.models s₀).weak C₀ (hw0_rel j) (hQ₁_self ▸ hη10 s₀ j))
      (fun _ => ((F₁.src s₀).isRealization.rep_mem _ _ (hwc_rel j)).2.1 P')
      (fun _ => hGaff0) (by simpa using hcomb_aff 0 j)
    have h74_2 : B74 ⊆ B2r := ball_subset_ball (by linarith)
    filter_upwards [hleib, ae_restrict_of_ae_restrict_of_subset h74_2 hGaff0_10,
      ae_restrict_of_ae_restrict_of_subset h74_2 hGaff0_01,
      ae_restrict_mem isOpen_ball.measurableSet] with y hy hg10 hg01 hyB74
    have hfr := congrArg (fun v => P'.frame v i) hy
    simp only [Finset.univ_unique, Finset.sum_singleton, hg10, hg01, ↓reduceIte, zero_ne_one,
      zero_smul, one_smul, add_zero, map_add, _root_.map_smul, Pi.add_apply, Pi.smul_apply, smul_eq_mul] at hfr
    have hv_eq : P'.vCoord (ξc j) y = P'.frame.symm (Pi.single j 1) := by
      apply P'.frame.injective
      rw [P'.frame.apply_symm_apply, FloerPatch.vCoord_frame]
      simpa only [one_smul] using hwc_expr j y (ball_subset_ball (by linarith) hyB74)
    rw [hv_eq] at hfr
    change 2 * P'.expr (fun z => η10 s₀ j z (planeDir 1)) y i -
      (y 0 - y₀ 0) * (2 * P'.expr (fun z => η1c s₀ j z (planeDir 1)) y i) =
      P'.frame (X₀.complexAt (floerTS y).2 P'.base (P'.uCoord y) (P'.frame.symm (Pi.single j (1 : ℝ)))) i
    simp only [FloerPatch.expr, FloerCylinderInput.toCoords, FloerCylinderInput.localChart,
      X₀, x₀] at hfr ⊢
    exact sub_eq_iff_eq_add'.mpr hfr
  -- Re-express `R₁ s → 1`, `R₂ s → 1`, `S₁ s → J_P` in `W^{m,2}(B74)`!
  have hR₁_tend_1 : ∀ i j, Tendsto (fun s => chartSobolevNorm B74 m 2
      (fun y => R₁ s y i j - (1 : Matrix (Fin P'.dim) (Fin P'.dim) ℝ) i j)) (𝓝 s₀) (𝓝 0) := by
    intro i j
    refine (hR₁_prop i j).2.congr fun s => ?_
    exact congrArg ENNReal.toReal (Topo.enorm_congr (by
      filter_upwards [hR₁_s₀ i j] with y hy; change R₁ s y i j - R₁ s₀ y i j = _; rw [hy]))
  have hR₂_tend_1 : ∀ i j, Tendsto (fun s => chartSobolevNorm B74 m 2
      (fun y => R₂ s y i j - (1 : Matrix (Fin P'.dim) (Fin P'.dim) ℝ) i j)) (𝓝 s₀) (𝓝 0) := by
    intro i j
    refine (hR₂_prop i j).2.congr fun s => ?_
    exact congrArg ENNReal.toReal (Topo.enorm_congr (by
      filter_upwards [hR₂_s₀ i j] with y hy; change R₂ s y i j - R₂ s₀ y i j = _; rw [hy]))
  have hJ_P_sob_B74 : ∀ i j, IsChartSobolev B74 m 2 (fun y => J_P y i j) := fun i j =>
    (aeInvariant B74 isOpen_ball m 2 two_exp_eb _ _ (hS₁_s₀ i j) ((hS₁_prop i j).1 s₀)).1
  have hS₁_tend_J : ∀ i j, Tendsto (fun s => chartSobolevNorm B74 m 2
      (fun y => S₁ s y i j - J_P y i j)) (𝓝 s₀) (𝓝 0) := by
    intro i j
    refine (hS₁_prop i j).2.congr fun s => ?_
    exact congrArg ENNReal.toReal (Topo.enorm_congr (by
      filter_upwards [hS₁_s₀ i j] with y hy; change S₁ s y i j - S₁ s₀ y i j = _; rw [hy]))
  -- Step 4: Invert `R₁ s` and `R₂ s` on `B32 ⋐ B74` via `matrix_inv_tendsto`!
  obtain ⟨hR₁inv_sob, hR₁inv_tend⟩ := matrix_inv_tendsto hm isOpen_ball isOpen_ball hrel_32_74 hB74_fin
    R₁ (fun s i j => (hR₁_prop i j).1 s) hR₁_tend_1
  obtain ⟨hR₂inv_sob, hR₂inv_tend⟩ := matrix_inv_tendsto hm isOpen_ball isOpen_ball hrel_32_74 hB74_fin
    R₂ (fun s i j => (hR₂_prop i j).1 s) hR₂_tend_1
  -- Also note `R₁ s y` and `R₂ s y` are invertible (nonzero det) a.e. on `B32` eventually!
  have hR_inv_ae : ∀ᶠ s in 𝓝 s₀, ∀ᵐ y ∂(volume.restrict B32),
      IsUnit (R₁ s y).det ∧ IsUnit (R₂ s y).det := by
    obtain ⟨C0, hC0, hbd0⟩ := exists_ae_deriv_bound isOpen_ball isOpen_ball hrel_32_74 m 0 (ptwise_cond_zero hm)
    let δm : ℝ := 1 / (2 * ((P'.dim : ℝ) + 1) * C0)
    have hδm : 0 < δm := by positivity
    have h1 : ∀ i j, ∀ᶠ s in 𝓝 s₀, chartSobolevNorm B74 m 2
        (fun y => R₁ s y i j - (1 : Matrix (Fin P'.dim) (Fin P'.dim) ℝ) i j) < δm := fun i j =>
      (hR₁_tend_1 i j).eventually (Iio_mem_nhds hδm)
    have h2 : ∀ i j, ∀ᶠ s in 𝓝 s₀, chartSobolevNorm B74 m 2
        (fun y => R₂ s y i j - (1 : Matrix (Fin P'.dim) (Fin P'.dim) ℝ) i j) < δm := fun i j =>
      (hR₂_tend_1 i j).eventually (Iio_mem_nhds hδm)
    have hall1 := Filter.eventually_all.mpr fun i => Filter.eventually_all.mpr fun j => h1 i j
    have hall2 := Filter.eventually_all.mpr fun i => Filter.eventually_all.mpr fun j => h2 i j
    have hdet_open : ∀ (M : Matrix (Fin P'.dim) (Fin P'.dim) ℝ),
        (∀ i j, |M i j - (1 : Matrix (Fin P'.dim) (Fin P'.dim) ℝ) i j| ≤ 1 / (2 * ((P'.dim : ℝ) + 1))) →
        IsUnit M.det := by
      intro M hM
      rw [isUnit_iff_ne_zero]
      -- Strictly diagonally dominant / operator norm `‖1 - M‖_∞ ≤ 1/2 < 1` implies `M` is injective!
      intro hdet0
      have hker : ∃ v : Fin P'.dim → ℝ, v ≠ 0 ∧ M.mulVec v = 0 :=
        Matrix.exists_mulVec_eq_zero_iff.mpr hdet0
      obtain ⟨v, hv0, hMv⟩ := hker
      have hne_univ : (Finset.univ : Finset (Fin P'.dim)).Nonempty := by
        by_contra hemp
        rw [Finset.not_nonempty_iff_eq_empty] at hemp
        apply hv0; ext i; exact absurd (Finset.mem_univ i) (by rw [hemp]; simp)
      obtain ⟨i₀, _, hi₀⟩ := Finset.exists_max_image Finset.univ (fun i => |v i|) hne_univ
      have hv_pos : 0 < |v i₀| := by
        by_contra hle; push_neg at hle
        apply hv0; ext i
        have := hi₀ i (Finset.mem_univ i)
        exact abs_eq_zero.mp (le_antisymm (this.trans hle) (abs_nonneg _))
      have hMv0 : (M.mulVec v) i₀ = 0 := congrFun hMv i₀
      have hsplit : v i₀ = ∑ j : Fin P'.dim, ((1 : Matrix (Fin P'.dim) (Fin P'.dim) ℝ) i₀ j - M i₀ j) * v j := by
        have h1v : ((1 : Matrix (Fin P'.dim) (Fin P'.dim) ℝ).mulVec v) i₀ = v i₀ := by simp
        rw [← h1v, ← sub_zero (((1 : Matrix (Fin P'.dim) (Fin P'.dim) ℝ).mulVec v) i₀), ← hMv0]
        simp [Matrix.mulVec, dotProduct, Finset.sum_sub_distrib, sub_mul]
      have hab : |v i₀| ≤ ∑ j : Fin P'.dim, |(1 : Matrix (Fin P'.dim) (Fin P'.dim) ℝ) i₀ j - M i₀ j| * |v j| := by
        rw [hsplit]
        refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun j _ => ?_)
        rw [abs_mul]
      have hle2 : ∑ j : Fin P'.dim, |(1 : Matrix (Fin P'.dim) (Fin P'.dim) ℝ) i₀ j - M i₀ j| * |v j| ≤
          (P'.dim : ℝ) * (1 / (2 * ((P'.dim : ℝ) + 1))) * |v i₀| := by
        calc ∑ j : Fin P'.dim, |(1 : Matrix (Fin P'.dim) (Fin P'.dim) ℝ) i₀ j - M i₀ j| * |v j|
            ≤ ∑ _j : Fin P'.dim, (1 / (2 * ((P'.dim : ℝ) + 1))) * |v i₀| :=
              Finset.sum_le_sum fun j _ => by
                rw [abs_sub_comm]
                exact mul_le_mul (hM i₀ j) (hi₀ j (Finset.mem_univ j)) (abs_nonneg _) (by positivity)
          _ = (P'.dim : ℝ) * (1 / (2 * ((P'.dim : ℝ) + 1))) * |v i₀| := by
              simp [Finset.sum_const, nsmul_eq_mul, mul_assoc]
      have hlt1 : (P'.dim : ℝ) * (1 / (2 * ((P'.dim : ℝ) + 1))) < 1 := by
        have hd1 : (0 : ℝ) < (P'.dim : ℝ) + 1 := by positivity
        rw [mul_one_div, div_lt_one (by positivity)]
        linarith
      nlinarith
    have h32_74 : B32 ⊆ B74 := ball_subset_ball (by linarith)
    filter_upwards [hall1, hall2] with s hs1 hs2
    have hpair1 : ∀ i j, ∀ᵐ y ∂(volume.restrict B32),
        |R₁ s y i j - (1 : Matrix (Fin P'.dim) (Fin P'.dim) ℝ) i j| ≤ 1 / (2 * ((P'.dim : ℝ) + 1)) := by
      intro i j
      obtain ⟨G, hG⟩ := sobolev_sub isOpen_ball ((hR₁_prop i j).1 s)
        (sobolev_norm_const isOpen_ball hB74_fin m ((1 : Matrix (Fin P'.dim) (Fin P'.dim) ℝ) i j))
      have h00 := ae_restrict_of_ae_restrict_of_subset h32_74
        (hG (0, 0) (by simp [chartMultiIndices])).1
      filter_upwards [hbd0 _ G hG (0, 0) le_rfl, h00] with y hybd hy0
      rw [← hy0] at hybd
      have hlt : C0 * chartSobolevNorm B74 m 2 (fun y => R₁ s y i j - (1 : Matrix (Fin P'.dim) (Fin P'.dim) ℝ) i j) <
          1 / (2 * ((P'.dim : ℝ) + 1)) := by
        calc C0 * _ < C0 * δm := mul_lt_mul_of_pos_left (hs1 i j) hC0
          _ = 1 / (2 * ((P'.dim : ℝ) + 1)) := by simp only [δm]; field_simp [hC0.ne']; ring
      linarith
    have hpair2 : ∀ i j, ∀ᵐ y ∂(volume.restrict B32),
        |R₂ s y i j - (1 : Matrix (Fin P'.dim) (Fin P'.dim) ℝ) i j| ≤ 1 / (2 * ((P'.dim : ℝ) + 1)) := by
      intro i j
      obtain ⟨G, hG⟩ := sobolev_sub isOpen_ball ((hR₂_prop i j).1 s)
        (sobolev_norm_const isOpen_ball hB74_fin m ((1 : Matrix (Fin P'.dim) (Fin P'.dim) ℝ) i j))
      have h00 := ae_restrict_of_ae_restrict_of_subset h32_74
        (hG (0, 0) (by simp [chartMultiIndices])).1
      filter_upwards [hbd0 _ G hG (0, 0) le_rfl, h00] with y hybd hy0
      rw [← hy0] at hybd
      have hlt : C0 * chartSobolevNorm B74 m 2 (fun y => R₂ s y i j - (1 : Matrix (Fin P'.dim) (Fin P'.dim) ℝ) i j) <
          1 / (2 * ((P'.dim : ℝ) + 1)) := by
        calc C0 * _ < C0 * δm := mul_lt_mul_of_pos_left (hs2 i j) hC0
          _ = 1 / (2 * ((P'.dim : ℝ) + 1)) := by simp only [δm]; field_simp [hC0.ne']; ring
      linarith
    filter_upwards [ae_all_iff.mpr fun i => ae_all_iff.mpr fun j => hpair1 i j,
      ae_all_iff.mpr fun i => ae_all_iff.mpr fun j => hpair2 i j] with y hy1 hy2
    exact ⟨hdet_open (R₁ s y) hy1, hdet_open (R₂ s y) hy2⟩
  -- Step 5: Neighborhood `N_patch ∈ 𝓝 s₀` where `(F₁.stage s).map` maps `closedBall y₀ (7 * r / 4)` into chart `P'.base`!
  let baseT : T.M := P'.base
  have hP'_in : ∀ y ∈ closedBall y₀ (7 * r / 4),
      floerPoint (F₁.stage s₀).map y ∈ (extChartAt T.I baseT).source := by
    intro y hy
    have h := P'.inPatch (subset_closure (hcb (closedBall_subset_closedBall (by linarith) hy)))
    dsimp only [X₀, x₀, FloerStage.includeData, FloerCylinderInput.liftMap] at h
    exact h
  have hN_patch : ∀ᶠ s in 𝓝 s₀, ∀ y ∈ closedBall y₀ (7 * r / 4),
      floerPoint (F₁.stage s).map y ∈ (extChartAt T.I baseT).source :=
    eventually_ball_in_extChartAt F₁ s₀ baseT hP'_in
  -- Combine all "eventually in `𝓝 s₀`" conditions into a single set `N_good ∈ 𝓝 s₀` containing `s₀`!
  let N_good : Set unitInterval :=
    {s | (∀ i j, IsChartSobolev B32 m 2 (fun y => (R₁ s y)⁻¹ i j)) ∧
      (∀ i j, IsChartSobolev B32 m 2 (fun y => (R₂ s y)⁻¹ i j)) ∧
      (∀ᵐ y ∂(volume.restrict B32), IsUnit (R₁ s y).det ∧ IsUnit (R₂ s y).det) ∧
      (∀ y ∈ closedBall y₀ (7 * r / 4), floerPoint (F₁.stage s).map y ∈ (extChartAt T.I baseT).source)}
  have hN_good : N_good ∈ 𝓝 s₀ :=
    hR₁inv_sob.and (hR₂inv_sob.and (hR_inv_ae.and hN_patch))
  have hs₀_N : s₀ ∈ N_good := mem_of_mem_nhds hN_good
  -- Step 6: Define `u_s = patchMat P' (aAt s₀ s)⁻¹`, `b_s = patchMat P' (bAt s₀ s)`, `w_s = u_s - 1`!
  let u_s : unitInterval → PlaneCoord → Matrix (Fin P'.dim) (Fin P'.dim) ℝ := fun s =>
    patchMat P' (fun z => ((C.aAt s₀ s z).symm : T.E →L[ℝ] T.E))
  let b_s : unitInterval → PlaneCoord → Matrix (Fin P'.dim) (Fin P'.dim) ℝ := fun s =>
    patchMat P' (fun z => (C.bAt s₀ s z : T.E →L[ℝ] T.E))
  let a_s : unitInterval → PlaneCoord → Matrix (Fin P'.dim) (Fin P'.dim) ℝ := fun s =>
    patchMat P' (fun z => (C.aAt s₀ s z : T.E →L[ℝ] T.E))
  have hua_inv : ∀ s, ∀ y ∈ B2r, u_s s y * a_s s y = 1 ∧ a_s s y * u_s s y = 1 := by
    intro s y hy
    have hyP : X₀.liftMap y ∈ (extChartAt X₀.target.I P'.base).source :=
      P'.inPatch (subset_closure (hB2r_P' hy))
    have hcomp1 : (patchFibreMatrix P' (fun z => ((C.aAt s₀ s z).symm : T.E →L[ℝ] T.E)) y).comp
        (patchFibreMatrix P' (fun z => (C.aAt s₀ s z : T.E →L[ℝ] T.E)) y) =
        ContinuousLinearMap.id ℝ (Fin P'.dim → ℝ) := by
      ext v
      have h1 := DFunLike.congr_fun (mfderiv_extChartAt_symm_comp' (T := X₀.target) P'.base (X₀.liftMap y) hyP)
        (C.aAt s₀ s y (mfderiv 𝓘(ℝ, X₀.target.E) X₀.target.I (extChartAt X₀.target.I P'.base).symm
          (extChartAt X₀.target.I P'.base (X₀.liftMap y)) (P'.frame.symm v)))
      have h2 := DFunLike.congr_fun (mfderiv_extChartAt_comp_symm' (T := X₀.target) P'.base (X₀.liftMap y) hyP)
        (P'.frame.symm v)
      have h1' : mfderiv 𝓘(ℝ, X₀.target.E) X₀.target.I (extChartAt X₀.target.I P'.base).symm
          (extChartAt X₀.target.I P'.base (X₀.liftMap y))
          (mfderiv X₀.target.I 𝓘(ℝ, X₀.target.E) (extChartAt X₀.target.I P'.base) (X₀.liftMap y)
            (C.aAt s₀ s y (mfderiv 𝓘(ℝ, X₀.target.E) X₀.target.I (extChartAt X₀.target.I P'.base).symm
              (extChartAt X₀.target.I P'.base (X₀.liftMap y)) (P'.frame.symm v)))) =
          C.aAt s₀ s y (mfderiv 𝓘(ℝ, X₀.target.E) X₀.target.I (extChartAt X₀.target.I P'.base).symm
            (extChartAt X₀.target.I P'.base (X₀.liftMap y)) (P'.frame.symm v)) := by
        simpa only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.id_apply] using h1
      have h2' : mfderiv X₀.target.I 𝓘(ℝ, X₀.target.E) (extChartAt X₀.target.I P'.base) (X₀.liftMap y)
          (mfderiv 𝓘(ℝ, X₀.target.E) X₀.target.I (extChartAt X₀.target.I P'.base).symm
            (extChartAt X₀.target.I P'.base (X₀.liftMap y)) (P'.frame.symm v)) = P'.frame.symm v := by
        simpa only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.id_apply] using h2
      simp only [patchFibreMatrix, floerFibreCoord, ContinuousLinearMap.comp_apply,
        ContinuousLinearEquiv.coe_coe, ContinuousLinearEquiv.symm_apply_apply,
        ContinuousLinearMap.id_apply]
      erw [h1', (C.aAt s₀ s y).symm_apply_apply, h2', P'.frame.apply_symm_apply]
    have hcomp2 : (patchFibreMatrix P' (fun z => (C.aAt s₀ s z : T.E →L[ℝ] T.E)) y).comp
        (patchFibreMatrix P' (fun z => ((C.aAt s₀ s z).symm : T.E →L[ℝ] T.E)) y) =
        ContinuousLinearMap.id ℝ (Fin P'.dim → ℝ) := by
      ext v
      have h1 := DFunLike.congr_fun (mfderiv_extChartAt_symm_comp' (T := X₀.target) P'.base (X₀.liftMap y) hyP)
        ((C.aAt s₀ s y).symm (mfderiv 𝓘(ℝ, X₀.target.E) X₀.target.I (extChartAt X₀.target.I P'.base).symm
          (extChartAt X₀.target.I P'.base (X₀.liftMap y)) (P'.frame.symm v)))
      have h2 := DFunLike.congr_fun (mfderiv_extChartAt_comp_symm' (T := X₀.target) P'.base (X₀.liftMap y) hyP)
        (P'.frame.symm v)
      have h1' : mfderiv 𝓘(ℝ, X₀.target.E) X₀.target.I (extChartAt X₀.target.I P'.base).symm
          (extChartAt X₀.target.I P'.base (X₀.liftMap y))
          (mfderiv X₀.target.I 𝓘(ℝ, X₀.target.E) (extChartAt X₀.target.I P'.base) (X₀.liftMap y)
            ((C.aAt s₀ s y).symm (mfderiv 𝓘(ℝ, X₀.target.E) X₀.target.I (extChartAt X₀.target.I P'.base).symm
              (extChartAt X₀.target.I P'.base (X₀.liftMap y)) (P'.frame.symm v)))) =
          (C.aAt s₀ s y).symm (mfderiv 𝓘(ℝ, X₀.target.E) X₀.target.I (extChartAt X₀.target.I P'.base).symm
            (extChartAt X₀.target.I P'.base (X₀.liftMap y)) (P'.frame.symm v)) := by
        simpa only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.id_apply] using h1
      have h2' : mfderiv X₀.target.I 𝓘(ℝ, X₀.target.E) (extChartAt X₀.target.I P'.base) (X₀.liftMap y)
          (mfderiv 𝓘(ℝ, X₀.target.E) X₀.target.I (extChartAt X₀.target.I P'.base).symm
            (extChartAt X₀.target.I P'.base (X₀.liftMap y)) (P'.frame.symm v)) = P'.frame.symm v := by
        simpa only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.id_apply] using h2
      simp only [patchFibreMatrix, floerFibreCoord, ContinuousLinearMap.comp_apply,
        ContinuousLinearEquiv.coe_coe, ContinuousLinearEquiv.symm_apply_apply,
        ContinuousLinearMap.id_apply]
      erw [h1', (C.aAt s₀ s y).apply_symm_apply, h2', P'.frame.apply_symm_apply]
    exact ⟨by dsimp only [u_s, a_s, patchMat]; rw [← matOfCLM_comp, hcomp1, matOfCLM_id],
      by dsimp only [u_s, a_s, patchMat]; rw [← matOfCLM_comp, hcomp2, matOfCLM_id]⟩
  have hbb_inv : ∀ s, ∀ y ∈ B2r,
      patchMat P' (fun z => ((C.bAt s₀ s z).symm : T.E →L[ℝ] T.E)) y * b_s s y = 1 := by
    intro s y hy
    have hyP : X₀.liftMap y ∈ (extChartAt X₀.target.I P'.base).source :=
      P'.inPatch (subset_closure (hB2r_P' hy))
    have hcomp1 : (patchFibreMatrix P' (fun z => ((C.bAt s₀ s z).symm : T.E →L[ℝ] T.E)) y).comp
        (patchFibreMatrix P' (fun z => (C.bAt s₀ s z : T.E →L[ℝ] T.E)) y) =
        ContinuousLinearMap.id ℝ (Fin P'.dim → ℝ) := by
      ext v
      have h1 := DFunLike.congr_fun (mfderiv_extChartAt_symm_comp' (T := X₀.target) P'.base (X₀.liftMap y) hyP)
        (C.bAt s₀ s y (mfderiv 𝓘(ℝ, X₀.target.E) X₀.target.I (extChartAt X₀.target.I P'.base).symm
          (extChartAt X₀.target.I P'.base (X₀.liftMap y)) (P'.frame.symm v)))
      have h2 := DFunLike.congr_fun (mfderiv_extChartAt_comp_symm' (T := X₀.target) P'.base (X₀.liftMap y) hyP)
        (P'.frame.symm v)
      have h1' : mfderiv 𝓘(ℝ, X₀.target.E) X₀.target.I (extChartAt X₀.target.I P'.base).symm
          (extChartAt X₀.target.I P'.base (X₀.liftMap y))
          (mfderiv X₀.target.I 𝓘(ℝ, X₀.target.E) (extChartAt X₀.target.I P'.base) (X₀.liftMap y)
            (C.bAt s₀ s y (mfderiv 𝓘(ℝ, X₀.target.E) X₀.target.I (extChartAt X₀.target.I P'.base).symm
              (extChartAt X₀.target.I P'.base (X₀.liftMap y)) (P'.frame.symm v)))) =
          C.bAt s₀ s y (mfderiv 𝓘(ℝ, X₀.target.E) X₀.target.I (extChartAt X₀.target.I P'.base).symm
            (extChartAt X₀.target.I P'.base (X₀.liftMap y)) (P'.frame.symm v)) := by
        simpa only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.id_apply] using h1
      have h2' : mfderiv X₀.target.I 𝓘(ℝ, X₀.target.E) (extChartAt X₀.target.I P'.base) (X₀.liftMap y)
          (mfderiv 𝓘(ℝ, X₀.target.E) X₀.target.I (extChartAt X₀.target.I P'.base).symm
            (extChartAt X₀.target.I P'.base (X₀.liftMap y)) (P'.frame.symm v)) = P'.frame.symm v := by
        simpa only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.id_apply] using h2
      simp only [patchFibreMatrix, floerFibreCoord, ContinuousLinearMap.comp_apply,
        ContinuousLinearEquiv.coe_coe, ContinuousLinearEquiv.symm_apply_apply,
        ContinuousLinearMap.id_apply]
      erw [h1', (C.bAt s₀ s y).symm_apply_apply, h2', P'.frame.apply_symm_apply]
    dsimp only [b_s, patchMat]
    rw [← matOfCLM_comp, hcomp1, matOfCLM_id]
  -- `u_s s · i j ∈ W^{m+1,2}(B2r)` (`m + 1 = X₀.k`) from `(C.A_at s₀ s).symm (wc j) ∈ F₁.Ws s₀`!
  have hu_rep : ∀ s j, (F₁.src s₀).rel ((C.A_at s₀ s).symm (wc j))
      (fun y => (C.aAt s₀ s y).symm (ξc j y)) := by
    intro s j
    obtain ⟨ξ', hξ'⟩ := (F₁.src s₀).isRealization.exists_rep ((C.A_at s₀ s).symm (wc j))
    have h1 := C.A_at_rep s₀ s ((C.A_at s₀ s).symm (wc j)) ξ' hξ'
    rw [(C.A_at s₀ s).apply_symm_apply] at h1
    have hae := sourceModel_rel_ae_eq (F₁.src s₀) h1 (hwc_rel j)
    refine sourceModel_rel_of_ae (F₁.src s₀) hξ' ?_
    filter_upwards [hae] with y hy
    have := congrArg (C.aAt s₀ s y).symm hy
    simpa only [ContinuousLinearEquiv.symm_apply_apply] using this
  have hu_sob : ∀ s i j, IsChartSobolev B2r (m + 1) 2 (fun y => u_s s y i j) := by
    intro s i j
    have hsob_P' : IsChartSobolev P'.region (m + 1) 2
        (fun y => P'.expr (fun z => (C.aAt s₀ s z).symm (ξc j z)) y i) := by
      rw [hmk]
      exact ((F₁.src s₀).isRealization.rep_mem _ _ (hu_rep s j)).2.1 P' i
    have hsob_B2r := isChartSobolevVec_restrict (ι := Unit) P'.region B2r isOpen_ball hB2r_P' (m + 1) 2
      (f := fun y _ => P'.expr (fun z => (C.aAt s₀ s z).symm (ξc j z)) y i) (fun _ => hsob_P') ()
    have hae : (fun y => P'.expr (fun z => (C.aAt s₀ s z).symm (ξc j z)) y i) =ᵐ[volume.restrict B2r]
        fun y => u_s s y i j := by
      filter_upwards [ae_restrict_mem isOpen_ball.measurableSet] with y hy
      have hyP := P'.inPatch (subset_closure (hB2r_P' hy))
      have h1 := congrFun (patchMat_mulVec_expr P' (fun z => ((C.aAt s₀ s z).symm : T.E →L[ℝ] T.E))
        (ξc j) hyP) i
      erw [← h1, hwc_expr j y hy, one_smul]
      simp [u_s, Matrix.mulVec, dotProduct, Pi.single_apply]
    exact (aeInvariant B2r isOpen_ball (m + 1) 2 two_exp_eb _ _ hae hsob_B2r).1
  -- Uniform convergence `u_s s → 1` on `B54 = ball y₀ (5 * r / 4)`!
  let B54 : Set PlaneCoord := ball y₀ (5 * r / 4)
  have hB54_32 : B54 ⊆ B32 := ball_subset_ball (by linarith)
  have hB54_2 : B54 ⊆ B2r := ball_subset_ball (by linarith)
  have hrel_54_32 : IsChartRelCompact B54 B32 := by
    rw [IsChartRelCompact, closure_ball y₀ (by positivity)]
    exact ⟨isCompact_closedBall _ _, closedBall_subset_ball (by linarith)⟩
  have hu_unif : ∀ ε > 0, ∀ᶠ s in 𝓝 s₀, ∀ y ∈ B54, ∀ i j,
      |u_s s y i j - (1 : Matrix (Fin P'.dim) (Fin P'.dim) ℝ) i j| ≤ ε :=
    aAt_inv_unif_tendsto C hmap s₀ P' hr hcb hua_inv
  -- Step 7: Derive the symbol identity `R₂ s = b_s s * R₁ s * u_s s` and the PDE on `B54` for every `s ∈ N_good`!
  have hsym_and_pde : ∀ s ∈ N_good,
      (∀ᵐ y ∂(volume.restrict B54), R₂ s y = b_s s y * R₁ s y * u_s s y) ∧
      ∃ (Gw : Fin P'.dim → Fin P'.dim → ℕ × ℕ → PlaneCoord → ℝ),
        (∀ i j, HasChartWeakJet B54 (m + 1) 2 (fun y => u_s s y i j - (1 : Matrix (Fin P'.dim) (Fin P'.dim) ℝ) i j) (Gw i j)) ∧
        ∀ i j, ∀ᵐ y ∂(volume.restrict B54),
          Gw i j (0, 1) y + ∑ l : Fin P'.dim, ((R₁ s y)⁻¹ * S₁ s y) i l * Gw l j (1, 0) y =
            (∑ l : Fin P'.dim, (u_s s y i l - (1 : Matrix (Fin P'.dim) (Fin P'.dim) ℝ) i l) * ((R₂ s y)⁻¹ * T₂ s y) l j) -
            (∑ l : Fin P'.dim, ((R₁ s y)⁻¹ * T₁ s y) i l * (u_s s y l j - (1 : Matrix (Fin P'.dim) (Fin P'.dim) ℝ) l j)) +
            (((R₂ s y)⁻¹ * T₂ s y) i j - ((R₁ s y)⁻¹ * T₁ s y) i j) := fun s hs =>
    extract_symbol_and_pde C s₀ P hr hcb wc w0 w1 ξc ξ0 ξ1 hwc_rel hw0_rel hw1_rel hwc_expr
      hcomb_aff η1c η10 η11 η2c η21 s (hη1c s) (hη10 s) (hη11 s)
      (fun j => hQ₂_conj s (wc j) ▸ hη2c s j) (fun j => hQ₂_conj s (w1 j) ▸ hη21 s j)
      (hu_rep s) (hu_sob s) (hbb_inv s) hs.2.2.1 hs.2.2.2
  -- Step 8: Extend `A_s, B₁_s, B₂_s, w_s` outside `N_good` by their `s₀` values and apply `nonlinear_elliptic_bootstrap`!
  letI : DecidablePred (· ∈ N_good) := fun _ => Classical.propDecidable _
  letI : DecidablePred (fun s => s ∈ N_good ∧ s ≠ s₀) := fun _ => Classical.propDecidable _
  let R₁inv_ext : unitInterval → PlaneCoord → Matrix (Fin P'.dim) (Fin P'.dim) ℝ :=
    fun s y => if s ∈ N_good then (R₁ s y)⁻¹ else 1
  let R₂inv_ext : unitInterval → PlaneCoord → Matrix (Fin P'.dim) (Fin P'.dim) ℝ :=
    fun s y => if s ∈ N_good then (R₂ s y)⁻¹ else 1
  let A_ext : unitInterval → PlaneCoord → Matrix (Fin P'.dim) (Fin P'.dim) ℝ :=
    fun s y => if s ∈ N_good then (R₁ s y)⁻¹ * S₁ s y else J_P y
  let B₁_ext : unitInterval → PlaneCoord → Matrix (Fin P'.dim) (Fin P'.dim) ℝ :=
    fun s y => if s ∈ N_good then (R₁ s y)⁻¹ * T₁ s y else T₁ s₀ y
  let B₂_ext : unitInterval → PlaneCoord → Matrix (Fin P'.dim) (Fin P'.dim) ℝ :=
    fun s y => if s ∈ N_good then (R₂ s y)⁻¹ * T₂ s y else T₁ s₀ y
  let w_ext : unitInterval → PlaneCoord → Matrix (Fin P'.dim) (Fin P'.dim) ℝ :=
    fun s y => if s ∈ N_good then u_s s y - 1 else 0
  have hA_mul := matrix_mul_tendsto hm isOpen_ball isOpen_ball hrel_54_32 R₁inv_ext S₁
    (fun _ => 1) J_P
    (fun s i j => by
      dsimp only [R₁inv_ext]; split_ifs with h
      · exact h.1 i j
      · exact sobolev_norm_const isOpen_ball hB32_fin m _)
    (fun s i j => isChartSobolevVec_restrict (ι := Unit) B74 B32 isOpen_ball (ball_subset_ball (by linarith)) m 2
      (f := fun y _ => S₁ s y i j) (fun _ => (hS₁_prop i j).1 s) ())
    (fun i j => sobolev_norm_const isOpen_ball hB32_fin m _)
    (fun i j => isChartSobolevVec_restrict (ι := Unit) B74 B32 isOpen_ball (ball_subset_ball (by linarith)) m 2
      (f := fun y _ => J_P y i j) (fun _ => hJ_P_sob_B74 i j) ())
    (fun i j => (hR₁inv_tend i j).congr' (by filter_upwards [hN_good] with s hs; simp [R₁inv_ext, hs]))
    (fun i j => squeeze_zero (fun _ => ENNReal.toReal_nonneg)
      (fun s => chartSobolevNorm_restrict (ball_subset_ball (by linarith))
        (sobolev_sub isOpen_ball ((hS₁_prop i j).1 s) (hJ_P_sob_B74 i j))) (hS₁_tend_J i j))
  have hB₁_mul := matrix_mul_tendsto hm isOpen_ball isOpen_ball hrel_54_32 R₁inv_ext T₁
    (fun _ => 1) (T₁ s₀)
    (fun s i j => by
      dsimp only [R₁inv_ext]; split_ifs with h
      · exact h.1 i j
      · exact sobolev_norm_const isOpen_ball hB32_fin m _)
    (fun s i j => isChartSobolevVec_restrict (ι := Unit) B2r B32 isOpen_ball (ball_subset_ball (by linarith)) m 2
      (f := fun y _ => T₁ s y i j) (fun _ => hT₁_sob s i j) ())
    (fun i j => sobolev_norm_const isOpen_ball hB32_fin m _)
    (fun i j => isChartSobolevVec_restrict (ι := Unit) B2r B32 isOpen_ball (ball_subset_ball (by linarith)) m 2
      (f := fun y _ => T₁ s₀ y i j) (fun _ => hT₁_sob s₀ i j) ())
    (fun i j => (hR₁inv_tend i j).congr' (by filter_upwards [hN_good] with s hs; simp [R₁inv_ext, hs]))
    (fun i j => squeeze_zero (fun _ => ENNReal.toReal_nonneg)
      (fun s => chartSobolevNorm_restrict (ball_subset_ball (by linarith))
        (sobolev_sub isOpen_ball (hT₁_sob s i j) (hT₁_sob s₀ i j))) (hT₁_tend i j))
  have hB₂_mul := matrix_mul_tendsto hm isOpen_ball isOpen_ball hrel_54_32 R₂inv_ext T₂
    (fun _ => 1) (T₁ s₀)
    (fun s i j => by
      dsimp only [R₂inv_ext]; split_ifs with h
      · exact h.2.1 i j
      · exact sobolev_norm_const isOpen_ball hB32_fin m _)
    (fun s i j => isChartSobolevVec_restrict (ι := Unit) B2r B32 isOpen_ball (ball_subset_ball (by linarith)) m 2
      (f := fun y _ => T₂ s y i j) (fun _ => hT₂_sob s i j) ())
    (fun i j => sobolev_norm_const isOpen_ball hB32_fin m _)
    (fun i j => isChartSobolevVec_restrict (ι := Unit) B2r B32 isOpen_ball (ball_subset_ball (by linarith)) m 2
      (f := fun y _ => T₁ s₀ y i j) (fun _ => hT₁_sob s₀ i j) ())
    (fun i j => (hR₂inv_tend i j).congr' (by filter_upwards [hN_good] with s hs; simp [R₂inv_ext, hs]))
    (fun i j => squeeze_zero (fun _ => ENNReal.toReal_nonneg)
      (fun s => chartSobolevNorm_restrict (ball_subset_ball (by linarith))
        (sobolev_sub isOpen_ball (hT₂_sob s i j) (hT₁_sob s₀ i j)))
      ((hT₂_tend i j).congr fun s => congrArg ENNReal.toReal (Topo.enorm_congr (by
        filter_upwards [hT₂_eq_T₁_s₀ i j] with y hy; rw [hy]))))
  -- Apply `nonlinear_elliptic_bootstrap` to `(A_ext, B₁_ext, B₂_ext, w_ext)` (using `A_ext s₀ = J_P` cleanly!)
  -- Even cleaner: define `A_boot s := if s ∈ N_good \ {s₀} then (R₁ s)⁻¹ * S₁ s else J_P`, so `A_boot s₀ = J_P` EXACTLY!
  let A_boot : unitInterval → PlaneCoord → Matrix (Fin P'.dim) (Fin P'.dim) ℝ :=
    fun s y => if s ∈ N_good ∧ s ≠ s₀ then (R₁ s y)⁻¹ * S₁ s y else J_P y
  let B₁_boot : unitInterval → PlaneCoord → Matrix (Fin P'.dim) (Fin P'.dim) ℝ :=
    fun s y => if s ∈ N_good ∧ s ≠ s₀ then (R₁ s y)⁻¹ * T₁ s y else T₁ s₀ y
  let B₂_boot : unitInterval → PlaneCoord → Matrix (Fin P'.dim) (Fin P'.dim) ℝ :=
    fun s y => if s ∈ N_good ∧ s ≠ s₀ then (R₂ s y)⁻¹ * T₂ s y else T₁ s₀ y
  let w_boot : unitInterval → PlaneCoord → Matrix (Fin P'.dim) (Fin P'.dim) ℝ :=
    fun s y => if s ∈ N_good ∧ s ≠ s₀ then u_s s y - 1 else 0
  have hboot := nonlinear_elliptic_bootstrap hm (s₀ := s₀) (y₀ := y₀) (R₀ := 5 * r / 4) (by positivity)
    A_boot B₁_boot B₂_boot w_boot
    (by simp [A_boot, hJ_P_sq])
    (fun i j => by simpa [A_boot] using (hJ_P_cont i j).mono (ball_subset_ball (by linarith)))
    (fun s i j => by
      dsimp only [A_boot]; split_ifs with h
      · simpa [R₁inv_ext, h.1] using hA_mul.1 s i j
      · simpa using hA_mul.2.1 i j)
    (fun s i j => by
      dsimp only [B₁_boot]; split_ifs with h
      · simpa [R₁inv_ext, h.1] using hB₁_mul.1 s i j
      · simpa using hB₁_mul.2.1 i j)
    (fun s i j => by
      dsimp only [B₂_boot]; split_ifs with h
      · simpa [R₂inv_ext, h.1] using hB₂_mul.1 s i j
      · simpa using hB₂_mul.2.1 i j)
    (fun s i j => by
      dsimp only [w_boot]; split_ifs with h
      · exact isChartSobolevVec_restrict (ι := Unit) B2r B54 isOpen_ball hB54_2 (m + 1) 2
          (f := fun y _ => u_s s y i j - (1 : Matrix (Fin P'.dim) (Fin P'.dim) ℝ) i j)
          (fun _ => sobolev_sub isOpen_ball (hu_sob s i j) (sobolev_norm_const isOpen_ball hB2r_fin (m + 1) _)) ()
      · exact ⟨fun _ _ => 0, ImplicitAtlas.Full.EL.Impl.SobolevChartBanach.zeroJet _ _ _⟩)
    (fun i j => by
      refine (hA_mul.2.2 i j).congr' ?_
      filter_upwards [hN_good] with s hs
      by_cases hne : s = s₀
      · subst hne
        have heq : (fun y => (R₁inv_ext s y * S₁ s y) i j - ((1 : Matrix (Fin P'.dim) (Fin P'.dim) ℝ) * J_P y) i j) =ᵐ[volume.restrict B54]
            fun _ => (0 : ℝ) := by
          filter_upwards [ae_restrict_of_ae_restrict_of_subset (ball_subset_ball (by linarith)) (hR₁_s₀ i j),
            ae_all_iff.mpr fun a => ae_all_iff.mpr fun b =>
              ae_restrict_of_ae_restrict_of_subset (ball_subset_ball (by linarith)) (hR₁_s₀ a b),
            ae_all_iff.mpr fun a => ae_all_iff.mpr fun b =>
              ae_restrict_of_ae_restrict_of_subset (ball_subset_ball (by linarith)) (hS₁_s₀ a b)] with y _ hR1 hS1
          have hR1m : R₁ s y = 1 := by ext a b; exact hR1 a b
          have hS1m : S₁ s y = J_P y := by ext a b; exact hS1 a b
          simp [R₁inv_ext, hs, hR1m, hS1m]
        have hz : chartSobolevNorm (ball y₀ (5 * r / 4)) m 2 (fun _ => (0 : ℝ)) = 0 := by
          have := chartSobolevNorm_smul B54 isOpen_ball m 2 two_exp_eb 0 (fun _ => (0 : ℝ))
            ⟨fun _ _ => 0, ImplicitAtlas.Full.EL.Impl.SobolevChartBanach.zeroJet _ _ _⟩
          simpa using this
        have h1 : chartSobolevNorm (ball y₀ (5 * r / 4)) m 2
            (fun y => (R₁inv_ext s y * S₁ s y) i j - ((1 : Matrix (Fin P'.dim) (Fin P'.dim) ℝ) * J_P y) i j) = 0 := by
          rw [← hz]; exact congrArg ENNReal.toReal (Topo.enorm_congr heq)
        simp only [A_boot, ne_eq, not_true_eq_false, and_false, ↓reduceIte, sub_self, h1, hz]
      · simp [A_boot, R₁inv_ext, hs, hne])
    (fun i j => by
      refine (hB₁_mul.2.2 i j).congr' ?_
      filter_upwards [hN_good] with s hs
      by_cases hne : s = s₀
      · subst hne
        have heq : (fun y => (R₁inv_ext s y * T₁ s y) i j - ((1 : Matrix (Fin P'.dim) (Fin P'.dim) ℝ) * T₁ s y) i j) =ᵐ[volume.restrict B54]
            fun _ => (0 : ℝ) := by
          filter_upwards [ae_all_iff.mpr fun a => ae_all_iff.mpr fun b =>
            ae_restrict_of_ae_restrict_of_subset (ball_subset_ball (by linarith)) (hR₁_s₀ a b)] with y hR1
          have hR1m : R₁ s y = 1 := by ext a b; exact hR1 a b
          simp [R₁inv_ext, hs, hR1m]
        have hz : chartSobolevNorm (ball y₀ (5 * r / 4)) m 2 (fun _ => (0 : ℝ)) = 0 := by
          have := chartSobolevNorm_smul B54 isOpen_ball m 2 two_exp_eb 0 (fun _ => (0 : ℝ))
            ⟨fun _ _ => 0, ImplicitAtlas.Full.EL.Impl.SobolevChartBanach.zeroJet _ _ _⟩
          simpa using this
        have h1 : chartSobolevNorm (ball y₀ (5 * r / 4)) m 2
            (fun y => (R₁inv_ext s y * T₁ s y) i j - ((1 : Matrix (Fin P'.dim) (Fin P'.dim) ℝ) * T₁ s y) i j) = 0 := by
          rw [← hz]; exact congrArg ENNReal.toReal (Topo.enorm_congr heq)
        simp only [B₁_boot, ne_eq, not_true_eq_false, and_false, ↓reduceIte, sub_self, h1, hz]
      · simp [B₁_boot, R₁inv_ext, hs, hne])
    (fun i j => by
      refine (hB₂_mul.2.2 i j).congr' ?_
      filter_upwards [hN_good] with s hs
      by_cases hne : s = s₀
      · subst hne
        have heq : (fun y => (R₂inv_ext s y * T₂ s y) i j - ((1 : Matrix (Fin P'.dim) (Fin P'.dim) ℝ) * T₁ s y) i j) =ᵐ[volume.restrict B54]
            fun _ => (0 : ℝ) := by
          filter_upwards [ae_all_iff.mpr fun a => ae_all_iff.mpr fun b =>
              ae_restrict_of_ae_restrict_of_subset (ball_subset_ball (by linarith)) (hR₂_s₀ a b),
            ae_restrict_of_ae_restrict_of_subset hB54_2 (hT₂_eq_T₁_s₀ i j)] with y hR2 hT2
          have hR2m : R₂ s y = 1 := by ext a b; exact hR2 a b
          simp [R₂inv_ext, hs, hR2m, hT2]
        have hz : chartSobolevNorm (ball y₀ (5 * r / 4)) m 2 (fun _ => (0 : ℝ)) = 0 := by
          have := chartSobolevNorm_smul B54 isOpen_ball m 2 two_exp_eb 0 (fun _ => (0 : ℝ))
            ⟨fun _ _ => 0, ImplicitAtlas.Full.EL.Impl.SobolevChartBanach.zeroJet _ _ _⟩
          simpa using this
        have h1 : chartSobolevNorm (ball y₀ (5 * r / 4)) m 2
            (fun y => (R₂inv_ext s y * T₂ s y) i j - ((1 : Matrix (Fin P'.dim) (Fin P'.dim) ℝ) * T₁ s y) i j) = 0 := by
          rw [← hz]; exact congrArg ENNReal.toReal (Topo.enorm_congr heq)
        simp only [B₂_boot, B₁_boot, ne_eq, not_true_eq_false, and_false, ↓reduceIte, sub_self, h1, hz]
      · simp [B₂_boot, B₁_boot, R₂inv_ext, hs, hne])
    (fun ε hε => by
      filter_upwards [hu_unif ε hε] with s hs y hy i j
      dsimp only [w_boot]; split_ifs
      · exact hs y hy i j
      · simp [hε.le])
    (fun s => by
      by_cases h : s ∈ N_good ∧ s ≠ s₀
      · obtain ⟨_, Gw, hGw, hPDE⟩ := hsym_and_pde s h.1
        refine ⟨Gw, fun i j => ?_, fun i j => ?_⟩
        · simpa [w_boot, h] using hGw i j
        · simpa [A_boot, B₁_boot, B₂_boot, w_boot, h] using hPDE i j
      · refine ⟨fun _ _ _ _ => 0, fun i j => ?_, fun i j => ?_⟩
        · simpa [w_boot, h] using ImplicitAtlas.Full.EL.Impl.SobolevChartBanach.zeroJet B54 (m + 1) 2
        · filter_upwards with y; simp [A_boot, B₁_boot, B₂_boot, w_boot, h])
  obtain ⟨r₁, hr₁, hr₁_le, hw_tend⟩ := hboot
  -- Transfer `w_boot → 0` back to `u_s - 1 → 0` on `ball y₀ r₁`!
  have hu_tend_r1 : ∀ i j, Tendsto (fun s => chartSobolevNorm (ball y₀ r₁) m 2
      (fun y => u_s s y i j - (1 : Matrix (Fin P'.dim) (Fin P'.dim) ℝ) i j)) (𝓝 s₀) (𝓝 0) := by
    intro i j
    refine (hw_tend i j).congr' ?_
    filter_upwards [hN_good] with s hs
    by_cases hne : s = s₀
    · subst hne
      have hu0 : ∀ y ∈ ball y₀ r₁, u_s s y i j - (1 : Matrix (Fin P'.dim) (Fin P'.dim) ℝ) i j = 0 := by
        intro y hy
        have hyP := P'.inPatch (subset_closure (hB2r_P' (ball_subset_ball (by linarith) hy)))
        have h1 : u_s s y = 1 := by
          have hclm : patchFibreMatrix P' (fun w => ((C.aAt s s w).symm : T.E →L[ℝ] T.E)) y =
              ContinuousLinearMap.id ℝ (Fin P'.dim → ℝ) := by
            ext v
            have h2 := DFunLike.congr_fun (mfderiv_extChartAt_comp_symm' (T := X₀.target) P'.base (X₀.liftMap y) hyP)
              (P'.frame.symm v)
            have h2' : mfderiv X₀.target.I 𝓘(ℝ, X₀.target.E) (extChartAt X₀.target.I P'.base) (X₀.liftMap y)
                (mfderiv 𝓘(ℝ, X₀.target.E) X₀.target.I (extChartAt X₀.target.I P'.base).symm
                  (extChartAt X₀.target.I P'.base (X₀.liftMap y)) (P'.frame.symm v)) = P'.frame.symm v := by
              simpa only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.id_apply] using h2
            simp only [patchFibreMatrix, floerFibreCoord, ContinuousLinearMap.comp_apply,
              ContinuousLinearEquiv.coe_coe, C.aAt_self, ContinuousLinearEquiv.refl_symm,
              ContinuousLinearEquiv.refl_apply, ContinuousLinearMap.id_apply]
            erw [h2', P'.frame.apply_symm_apply]
          dsimp only [u_s, patchMat]
          rw [hclm, matOfCLM_id]
        simp [h1]
      have hae : (fun y => u_s s y i j - (1 : Matrix (Fin P'.dim) (Fin P'.dim) ℝ) i j) =ᵐ[volume.restrict (ball y₀ r₁)]
          fun _ => (0 : ℝ) := by
        filter_upwards [ae_restrict_mem isOpen_ball.measurableSet] with y hy; exact hu0 y hy
      simp only [w_boot, ne_eq, not_true_eq_false, and_false, ↓reduceIte, Matrix.zero_apply]
      exact (congrArg ENNReal.toReal (Topo.enorm_congr hae)).symm
    · simp [w_boot, hs, hne]
  -- Step 9: Invert `u_s → 1` on `ball y₀ (r₁ / 2) ⋐ ball y₀ r₁` to get `a_s = u_s⁻¹ → 1`!
  have hrel_r1_2 : IsChartRelCompact (ball y₀ (r₁ / 2)) (ball y₀ r₁) := by
    rw [IsChartRelCompact, closure_ball y₀ (by positivity)]
    exact ⟨isCompact_closedBall _ _, closedBall_subset_ball (by linarith)⟩
  have hu_sob_r1 : ∀ s i j, IsChartSobolev (ball y₀ r₁) m 2 (fun y => u_s s y i j) := by
    intro s i j
    have h1 := isChartSobolevVec_restrict (ι := Unit) B2r (ball y₀ r₁) isOpen_ball
      (ball_subset_ball (by linarith)) (m + 1) 2 (f := fun y _ => u_s s y i j) (fun _ => hu_sob s i j) ()
    obtain ⟨G, hG⟩ := h1
    refine ⟨G, fun ab hab => hG ab ?_⟩
    simp only [chartMultiIndices, Finset.mem_filter, Finset.mem_product, Finset.mem_range] at hab ⊢; omega
  obtain ⟨ha_sob_ev, ha_tend_r12⟩ := matrix_inv_tendsto hm isOpen_ball isOpen_ball hrel_r1_2
    measure_ball_lt_top.ne u_s hu_sob_r1 hu_tend_r1
  -- Identify `(u_s s y)⁻¹ = a_s s y` on `ball y₀ (r₁ / 2)`!
  have hu_inv_eq_a : ∀ s y, y ∈ ball y₀ (r₁ / 2) → (u_s s y)⁻¹ = a_s s y := fun s y hy =>
    Matrix.inv_eq_right_inv (hua_inv s y (ball_subset_ball (by linarith) hy)).1
  -- Step 10: Multiply `b_s = R₂ * a_s * R₁⁻¹` on `ball y₀ (r₁ / 4) ⋐ ball y₀ (r₁ / 3) ⋐ ball y₀ (r₁ / 2)`!
  have hrel_r1_3 : IsChartRelCompact (ball y₀ (r₁ / 3)) (ball y₀ (r₁ / 2)) := by
    rw [IsChartRelCompact, closure_ball y₀ (by positivity)]
    exact ⟨isCompact_closedBall _ _, closedBall_subset_ball (by linarith)⟩
  have hrel_r1_4 : IsChartRelCompact (ball y₀ (r₁ / 4)) (ball y₀ (r₁ / 3)) := by
    rw [IsChartRelCompact, closure_ball y₀ (by positivity)]
    exact ⟨isCompact_closedBall _ _, closedBall_subset_ball (by linarith)⟩
  let N_fin : Set unitInterval := N_good ∩ {s | ∀ i j, IsChartSobolev (ball y₀ (r₁ / 2)) m 2 (fun y => (u_s s y)⁻¹ i j)}
  have hN_fin : N_fin ∈ 𝓝 s₀ := Filter.inter_mem hN_good ha_sob_ev
  letI : DecidablePred (· ∈ N_fin) := fun _ => Classical.propDecidable _
  let a_ext : unitInterval → PlaneCoord → Matrix (Fin P'.dim) (Fin P'.dim) ℝ :=
    fun s y => if s ∈ N_fin then (u_s s y)⁻¹ else 1
  have hR₂a := matrix_mul_tendsto hm isOpen_ball isOpen_ball hrel_r1_3 R₂ a_ext (fun _ => 1) (fun _ => 1)
    (fun s i j => isChartSobolevVec_restrict (ι := Unit) B74 (ball y₀ (r₁ / 2)) isOpen_ball
      (ball_subset_ball (by linarith)) m 2 (f := fun y _ => R₂ s y i j) (fun _ => (hR₂_prop i j).1 s) ())
    (fun s i j => by dsimp only [a_ext]; split_ifs with h; exact h.2 i j; exact sobolev_norm_const isOpen_ball measure_ball_lt_top.ne m _)
    (fun i j => sobolev_norm_const isOpen_ball measure_ball_lt_top.ne m _)
    (fun i j => sobolev_norm_const isOpen_ball measure_ball_lt_top.ne m _)
    (fun i j => squeeze_zero (fun _ => ENNReal.toReal_nonneg)
      (fun s => chartSobolevNorm_restrict (ball_subset_ball (by linarith))
        (sobolev_sub isOpen_ball ((hR₂_prop i j).1 s) (sobolev_norm_const isOpen_ball hB74_fin m _)))
      (hR₂_tend_1 i j))
    (fun i j => (ha_tend_r12 i j).congr' (by filter_upwards [hN_fin] with s hs; simp [a_ext, hs]))
  have hb_prod := matrix_mul_tendsto hm isOpen_ball isOpen_ball hrel_r1_4
    (fun s y => R₂ s y * a_ext s y) R₁inv_ext (fun _ => 1) (fun _ => 1)
    hR₂a.1
    (fun s i j => isChartSobolevVec_restrict (ι := Unit) B32 (ball y₀ (r₁ / 3)) isOpen_ball
      (ball_subset_ball (by linarith)) m 2 (f := fun y _ => R₁inv_ext s y i j)
      (fun _ => by dsimp only [R₁inv_ext]; split_ifs with h; exact h.1 i j; exact sobolev_norm_const isOpen_ball hB32_fin m _) ())
    (fun i j => sobolev_norm_const isOpen_ball measure_ball_lt_top.ne m _)
    (fun i j => sobolev_norm_const isOpen_ball measure_ball_lt_top.ne m _)
    (fun i j => by simpa only [Matrix.one_mul] using hR₂a.2.2 i j)
    (fun i j => squeeze_zero (fun _ => ENNReal.toReal_nonneg)
      (fun s => chartSobolevNorm_restrict (ball_subset_ball (by linarith))
        (sobolev_sub isOpen_ball
          (by dsimp only [R₁inv_ext]; split_ifs with h; exact h.1 i j; exact sobolev_norm_const isOpen_ball hB32_fin m _)
          (sobolev_norm_const isOpen_ball hB32_fin m _)))
      ((hR₁inv_tend i j).congr' (by filter_upwards [hN_good] with s hs; simp [R₁inv_ext, hs])))
  -- Identify `R₂ s y * a_ext s y * R₁inv_ext s y = b_s s y` a.e. on `ball y₀ (r₁ / 4)` for `s ∈ N_fin`!
  have hae_b_all : ∀ s ∈ N_fin, ∀ (i j : Fin P.dim),
      (fun y => (R₂ s y * a_ext s y * R₁inv_ext s y) i j -
        ((1 : Matrix (Fin P.dim) (Fin P.dim) ℝ) * (1 : Matrix (Fin P.dim) (Fin P.dim) ℝ)) i j) =ᵐ[volume.restrict (ball y₀ (r₁ / 4))]
      fun y => patchMat P (fun z => (C.bAt s₀ s z : T.E →L[ℝ] T.E)) y i j -
        (1 : Matrix (Fin P.dim) (Fin P.dim) ℝ) i j := by
    intro s hs i j
    filter_upwards [ae_restrict_of_ae_restrict_of_subset (ball_subset_ball (by linarith)) (hsym_and_pde s hs.1).1,
      ae_restrict_of_ae_restrict_of_subset (ball_subset_ball (by linarith)) hs.1.2.2.1,
      ae_restrict_mem isOpen_ball.measurableSet] with y hsym hdet hy
    have heq_m : R₂ s y * a_ext s y * R₁inv_ext s y = b_s s y := by
      simp only [a_ext, R₁inv_ext, hs, hs.1, ↓reduceIte]
      rw [hsym, hu_inv_eq_a s y (ball_subset_ball (by linarith) hy)]
      have hua : u_s s y * a_s s y = 1 := (hua_inv s y (ball_subset_ball (by linarith) hy)).1
      have hR1r : R₁ s y * (R₁ s y)⁻¹ = 1 := Matrix.mul_nonsing_inv (R₁ s y) hdet.1
      calc b_s s y * R₁ s y * u_s s y * a_s s y * (R₁ s y)⁻¹
          = b_s s y * (R₁ s y * (u_s s y * a_s s y)) * (R₁ s y)⁻¹ := by simp only [Matrix.mul_assoc]
        _ = b_s s y * (R₁ s y * (R₁ s y)⁻¹) := by rw [hua, Matrix.mul_one, Matrix.mul_assoc]
        _ = b_s s y := by rw [hR1r, Matrix.mul_one]
    rw [heq_m, Matrix.one_mul]
    rfl
  refine ⟨r₁ / 4, by positivity, ?_, fun i j => ?_⟩
  · filter_upwards [hN_fin] with s hs i j
    have hprod_sub : IsChartSobolev (ball y₀ (r₁ / 4)) m 2
        (fun y => (R₂ s y * a_ext s y * R₁inv_ext s y) i j -
          ((1 : Matrix (Fin P.dim) (Fin P.dim) ℝ) * (1 : Matrix (Fin P.dim) (Fin P.dim) ℝ)) i j) :=
      sobolev_sub isOpen_ball (hb_prod.1 s i j) (hb_prod.2.1 i j)
    exact (aeInvariant (ball y₀ (r₁ / 4)) isOpen_ball m 2 two_exp_eb _ _ (hae_b_all s hs i j) hprod_sub).1
  · refine (hb_prod.2.2 i j).congr' ?_
    filter_upwards [hN_fin] with s hs
    exact congrArg ENNReal.toReal (Topo.enorm_congr (hae_b_all s hs i j))

end LocalBallBootstrap

/-! ### Section 5: Compact covering and global `FloerPatch` convergence -/

section PatchConvergence

/-- Global `W^{k-1,2}` convergence of `C.bAt s₀ s` to `id` on every `FloerPatch P`, matching the
exact `hb_tendsto` hypothesis of `Stabilization.tendsto_target_of_local_matrix_tendsto`. -/
theorem bAt_patch_tendsto {T : FloerTarget} {p q : FloerEnd T} {k : ℕ} {δ : ℝ}
    {m₁ m₂ : FloerModelledDatum T p q k δ}
    {t₁ t₂ : FloerTransport m₁ m₂}
    {F₁ : FloerDataFamily m₁ m₂ t₁.W t₁.Y t₁.entry t₁.exit t₁.entry' t₁.exit'
      (fun s => (t₁.path s).1)}
    {F₂ : FloerDataFamily m₁ m₂ t₂.W t₂.Y t₂.entry t₂.exit t₂.entry' t₂.exit'
      (fun s => (t₂.path s).1)}
    (C : SameStageComparison t₁ t₂ F₁ F₂)
    (hmap : ∀ s : unitInterval, (F₁.stage s).map = (F₂.stage s).map)
    (s₀ : unitInterval)
    (P : FloerPatch (F₁.stage s₀).includeData.1.raw) :
    Tendsto (fun s => ∑ p : Fin (P.dim * P.dim),
      chartSobolevENorm P.region ((F₁.stage s₀).includeData.1.raw.k - 1) 2
        (fun y => entries P.dim P.dim
            (patchFibreMatrix P (fun z => (C.bAt s₀ s z : T.E →L[ℝ] T.E)) y) p -
          entries P.dim P.dim (ContinuousLinearMap.id ℝ (Fin P.dim → ℝ)) p))
      (𝓝 s₀) (𝓝 0) := by
  let x₀ := (F₁.stage s₀).includeData.1
  let m := x₀.raw.k - 1
  -- Around each `y ∈ closure P.region`, `bAt_ball_tendsto` gives a ball `ball y (r y)` with `W^{m,2}` convergence!
  choose r hr hsob_b hball using fun (y : closure P.region) => bAt_ball_tendsto C hmap s₀ P y.property
  obtain ⟨t, ht⟩ := P.isCompact_closure.elim_finite_subcover
    (fun y : closure P.region => ball y.val (r y))
    (fun _ => isOpen_ball)
    (fun y hy => Set.mem_iUnion.mpr ⟨⟨y, hy⟩, mem_ball_self (hr ⟨y, hy⟩)⟩)
  haveI : Fintype { x // x ∈ t } := Finset.fintypeCoeSort t
  haveI : Finite { x // x ∈ t } := Finite.of_fintype _
  have hcov : P.region ⊆ ⋃ y : t, ball y.val.val (r y.val) := by
    intro z hz
    obtain ⟨y, hyt, hzy⟩ := Set.mem_iUnion₂.mp (ht (subset_closure hz))
    exact Set.mem_iUnion.mpr ⟨⟨y, hyt⟩, hzy⟩
  -- Show each entry `p : Fin (P.dim * P.dim)` tends to `0` in `chartSobolevENorm P.region m 2`!
  suffices hent : ∀ p : Fin (P.dim * P.dim),
      Tendsto (fun s => chartSobolevENorm P.region m 2
        (fun y => entries P.dim P.dim
            (patchFibreMatrix P (fun z => (C.bAt s₀ s z : T.E →L[ℝ] T.E)) y) p -
          entries P.dim P.dim (ContinuousLinearMap.id ℝ (Fin P.dim → ℝ)) p))
        (𝓝 s₀) (𝓝 0) by
    simpa only [Finset.sum_const_zero] using tendsto_finset_sum Finset.univ fun p _ => hent p
  intro p
  let i : Fin P.dim := (finProdFinEquiv.symm p).2
  let j : Fin P.dim := (finProdFinEquiv.symm p).1
  have hentry_eq : ∀ s y,
      entries P.dim P.dim (patchFibreMatrix P (fun z => (C.bAt s₀ s z : T.E →L[ℝ] T.E)) y) p -
        entries P.dim P.dim (ContinuousLinearMap.id ℝ (Fin P.dim → ℝ)) p =
      patchMat P (fun z => (C.bAt s₀ s z : T.E →L[ℝ] T.E)) y i j -
        (1 : Matrix (Fin P.dim) (Fin P.dim) ℝ) i j := by
    intro s y
    simp only [entries, patchMat, matOfCLM, i, j, ContinuousLinearMap.id_apply,
      Pi.single_apply, Matrix.one_apply]
  simp_rw [hentry_eq]
  -- Simultaneously on all finitely many balls `y : t`, `IsChartSobolev` holds eventually, so `finiteCover` applies!
  have hall_sob : ∀ᶠ s in 𝓝 s₀, ∀ y : t,
      IsChartSobolev (ball y.val.val (r y.val)) m 2
        (fun z => patchMat P (fun w => (C.bAt s₀ s w : T.E →L[ℝ] T.E)) z i j -
          (1 : Matrix (Fin P.dim) (Fin P.dim) ℝ) i j) :=
    Filter.eventually_all.mpr fun y => (hsob_b y.val).mono fun s hs => hs i j
  -- Note `finiteCover` gives `chartSobolevNorm P.region m 2 f ≤ ∑ y : t, ((chartMultiIndices m).card + 1) * chartSobolevNorm (ball y) m 2 f`!
  -- Actually `finiteCover` produces existential `C : t → ℝ` per `s` — wait: `finiteCover` can depend on `f`, so check!
  -- Even simpler: prove `chartSobolevENorm P.region m 2 f ≤ ENNReal.ofReal K * ∑ y : t, chartSobolevENorm (ball y) m 2 f` OR use `finiteCover` with `K = ((chartMultiIndices m).card : ℝ) + 1`?
  -- Wait: let's check `finiteCover`'s exact conclusion: `∃ C : ι → ℝ, ...`, which depends on `g`!
  -- Instead, we can bound `chartSobolevNorm P.region m 2 f` directly using `finiteCover` for EACH `s`? NO, `C` would depend on `s`!
  -- Look at `SobolevChartCalculus/Locality/Basic.lean` line 284: in `finiteCover`, `C` was literally `fun _ => ((chartMultiIndices k).card : ℝ) + 1`, OR use `FloerConnectionSection.Model.Bound.Compact.Cover.finiteCoverNorm` which has CONSTANT `1`!!
  have hreal_tend : Tendsto (fun s => chartSobolevNorm P.region m 2
      (fun z => patchMat P (fun w => (C.bAt s₀ s w : T.E →L[ℝ] T.E)) z i j -
        (1 : Matrix (Fin P.dim) (Fin P.dim) ℝ) i j)) (𝓝 s₀) (𝓝 0) := by
    have hsum_ball : Tendsto (fun s => ∑ y : t, chartSobolevNorm (ball y.val.val (r y.val)) m 2
        (fun z => patchMat P (fun w => (C.bAt s₀ s w : T.E →L[ℝ] T.E)) z i j -
          (1 : Matrix (Fin P.dim) (Fin P.dim) ℝ) i j)) (𝓝 s₀) (𝓝 0) := by
      simpa only [Finset.sum_const_zero] using tendsto_finset_sum Finset.univ fun (y : t) _ => hball y.val i j
    refine squeeze_zero' (Eventually.of_forall fun _ => ENNReal.toReal_nonneg) ?_ hsum_ball
    filter_upwards [hall_sob] with s hs
    have hfc := finiteCover t P.region P.isOpen_region
      (fun y => ball y.val.val (r y.val)) (fun _ => isOpen_ball) hcov m 2 two_exp_eb
      (fun _ z => patchMat P (fun w => (C.bAt s₀ s w : T.E →L[ℝ] T.E)) z i j -
        (1 : Matrix (Fin P.dim) (Fin P.dim) ℝ) i j) hs
      (fun z => patchMat P (fun w => (C.bAt s₀ s w : T.E →L[ℝ] T.E)) z i j -
        (1 : Matrix (Fin P.dim) (Fin P.dim) ℝ) i j) (fun _ => EventuallyEq.rfl)
    -- Now apply `FloerConnectionSection.Model.Bound.Compact.Cover.finiteCoverNorm` (which has constant 1!) on `V y = P.region ∩ ball y`!
    let eqv := (Finset.univ : Finset t).equivFin
    let V : Fin (Fintype.card t) → Set PlaneCoord := fun k =>
      P.region ∩ ball (eqv.symm k).val.val.val (r (eqv.symm k).val.val)
    have hV_open : ∀ k, IsOpen (V k) := fun _ => P.isOpen_region.inter isOpen_ball
    have hV_sub : ∀ k, V k ⊆ P.region := fun _ => Set.inter_subset_left
    have hV_cov : P.region ⊆ ⋃ k, V k := by
      intro z hz
      obtain ⟨y, hy⟩ := Set.mem_iUnion.mp (hcov hz)
      refine Set.mem_iUnion.mpr ⟨eqv ⟨y, Finset.mem_univ y⟩, hz, ?_⟩
      simpa only [Equiv.symm_apply_apply] using hy
    have hvec := ImplicitAtlas.Impl.Full.XP.TerminalAnalysis.RecoveredFredholm.FloerConnectionSection.Model.Bound.Compact.Cover.finiteCoverNorm
      1 m (Fintype.card t) P.region V P.isOpen_region hV_open hV_sub hV_cov
      (fun z (_ : Fin 1) => patchMat P (fun w => (C.bAt s₀ s w : T.E →L[ℝ] T.E)) z i j -
        (1 : Matrix (Fin P.dim) (Fin P.dim) ℝ) i j) (fun _ => hfc.1)
    simp only [chartSobolevNormVec, Fin.sum_univ_one] at hvec
    refine hvec.trans ?_
    calc ∑ k : Fin (Fintype.card t), chartSobolevNorm (V k) m 2 _
        ≤ ∑ k : Fin (Fintype.card t), chartSobolevNorm (ball (eqv.symm k).val.val.val (r (eqv.symm k).val.val)) m 2 _ :=
          Finset.sum_le_sum fun k _ => chartSobolevNorm_restrict Set.inter_subset_right (hs (eqv.symm k).val)
      _ = ∑ y : t, chartSobolevNorm (ball y.val.val (r y.val)) m 2 _ := by
          refine Fintype.sum_equiv (eqv.symm.trans (Equiv.subtypeUnivEquiv Finset.mem_univ)) _ _ fun k => rfl
  have hconv_enorm : Tendsto (fun s => ENNReal.ofReal (chartSobolevNorm P.region m 2
      (fun z => patchMat P (fun w => (C.bAt s₀ s w : T.E →L[ℝ] T.E)) z i j -
        (1 : Matrix (Fin P.dim) (Fin P.dim) ℝ) i j))) (𝓝 s₀) (𝓝 0) := by
    simpa only [ENNReal.ofReal_zero] using (ENNReal.continuous_ofReal.tendsto 0).comp hreal_tend
  refine hconv_enorm.congr' ?_
  filter_upwards [hall_sob] with s hs
  have hfc := finiteCover t P.region P.isOpen_region
    (fun y => ball y.val.val (r y.val)) (fun _ => isOpen_ball) hcov m 2 two_exp_eb
    (fun _ z => patchMat P (fun w => (C.bAt s₀ s w : T.E →L[ℝ] T.E)) z i j -
      (1 : Matrix (Fin P.dim) (Fin P.dim) ℝ) i j) hs
    (fun z => patchMat P (fun w => (C.bAt s₀ s w : T.E →L[ℝ] T.E)) z i j -
      (1 : Matrix (Fin P.dim) (Fin P.dim) ℝ) i j) (fun _ => EventuallyEq.rfl)
  exact ENNReal.ofReal_toReal (aeInvariant P.region P.isOpen_region m 2 two_exp_eb _ _ EventuallyEq.rfl hfc.1).2.1

end PatchConvergence

end ImplicitAtlas.Impl.Full.XP.Completion.FredholmAnalysis.HoferLocal.PathIndependence.UnitaryLoop.UnitaryReplacement.SameStage
end
