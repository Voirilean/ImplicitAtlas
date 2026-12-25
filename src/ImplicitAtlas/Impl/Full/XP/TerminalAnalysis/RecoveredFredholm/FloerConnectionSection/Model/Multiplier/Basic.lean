import Mathlib
import ImplicitAtlas.Specs.Full.EL.FloerSectionModels
import ImplicitAtlas.Impl.Full.XP.TerminalAnalysis.RecoveredFredholm.FloerEndMap.Tube.Comp.Basic
import ImplicitAtlas.Impl.Full.XP.TerminalAnalysis.RecoveredFredholm.FloerEndMap.Topology.Basic
import ImplicitAtlas.Impl.Full.XP.TerminalAnalysis.RecoveredFredholm.LocalChart.Representative.Basic
import ImplicitAtlas.Impl.Full.EL.SobolevSectionsBanach.Algebra
import ImplicitAtlas.Impl.Full.EL.SobolevChartCalculus.AE

/-!
Pardon, arXiv:1309.2370, C.1.6, C.4 and B.4: multiplication by a coefficient depending smoothly
on a `W^{k,2}` function (`k ≥ 4`, dimension two) is a bounded operator `W^{k,2}(U) → W^{k,2}(V)`
for `V ⋐ U`, with a constant depending only on the data and the radius of the coefficient.

The input is normalised to unit norm, its continuous representative is bounded on an intermediate
open set by the interior Sobolev embedding, and the pair formed by the coefficient argument and
the normalised input is inserted into the composition estimate.
-/

noncomputable section

namespace ImplicitAtlas.Impl.Full.XP.TerminalAnalysis.RecoveredFredholm.FloerConnectionSection.Model.Multiplier

open MeasureTheory Set Filter Metric ImplicitAtlas.Full.EL
open ImplicitAtlas.Impl.Full.XP.TerminalAnalysis.RecoveredFredholm
open scoped ContDiff ENNReal Topology

private theorem two_exponent : IsSobolevExponent (2 : ℝ≥0∞) := ⟨by norm_num, by norm_num⟩

private theorem enorm_eq_ofReal {U : Set PlaneCoord} (hU : IsOpen U) {k : ℕ}
    {f : PlaneCoord → ℝ} (hf : IsChartSobolev U k 2 f) :
    chartSobolevENorm U k 2 f = ENNReal.ofReal (chartSobolevNorm U k 2 f) :=
  (ENNReal.ofReal_toReal (ImplicitAtlas.Full.EL.Impl.SobolevChartCalculus.aeInvariant
    U hU k 2 two_exponent f f EventuallyEq.rfl hf).2.1).symm

private theorem sobolev_restrict {U V : Set PlaneCoord} (hV : IsOpen V) (hVU : V ⊆ U) {k : ℕ}
    {f : PlaneCoord → ℝ} (hf : IsChartSobolev U k 2 f) : IsChartSobolev V k 2 f :=
  ImplicitAtlas.Full.EL.Impl.SobolevSectionsBanach.Algebra.isChartSobolevVec_restrict
    (ι := Unit) U V hV hVU k 2 (f := fun x _ => f x) (fun _ => hf) ()

private theorem enorm_restrict {U V : Set PlaneCoord} (hU : IsOpen U) (hV : IsOpen V)
    (hVU : V ⊆ U) {k : ℕ} {f : PlaneCoord → ℝ} (hf : IsChartSobolev U k 2 f) :
    chartSobolevENorm V k 2 f ≤ chartSobolevENorm U k 2 f := by
  rw [enorm_eq_ofReal hV (sobolev_restrict hV hVU hf), enorm_eq_ofReal hU hf]
  exact ENNReal.ofReal_le_ofReal
    (ImplicitAtlas.Full.EL.Impl.SobolevSectionsBanach.Algebra.chartSobolevNorm_restrict hVU hf)

private theorem sobolev_const_mul {U : Set PlaneCoord} {k : ℕ} (c : ℝ) {f : PlaneCoord → ℝ}
    (hf : IsChartSobolev U k 2 f) : IsChartSobolev U k 2 (fun x => c * f x) := by
  obtain ⟨F, hF⟩ := hf
  exact ⟨_, ImplicitAtlas.Full.EL.Impl.SobolevChartBanach.smulJet U k 2 c f F hF⟩

private theorem enorm_const_mul {U : Set PlaneCoord} (hU : IsOpen U) {k : ℕ} (c : ℝ)
    {f : PlaneCoord → ℝ} (hf : IsChartSobolev U k 2 f) :
    chartSobolevENorm U k 2 (fun x => c * f x) =
      ENNReal.ofReal |c| * chartSobolevENorm U k 2 f := by
  rw [enorm_eq_ofReal hU (sobolev_const_mul c hf), enorm_eq_ofReal hU hf,
    ImplicitAtlas.Full.EL.Impl.SobolevSectionsBanach.Algebra.chartNorm_smul U hU k 2
      two_exponent c f hf,
    ENNReal.ofReal_mul (abs_nonneg c)]

/-- Multiplication by `Φ(y₀, f y)` is bounded from `W^{k,2}(U)` to `W^{k,2}(V)`, uniformly in
the coefficient arguments `f` with values in `K` and norm at most `R`. -/
theorem linearMultiplier :
    ∀ (n m l k : ℕ), 4 ≤ k → ∀ (U V : Set PlaneCoord), IsOpen U → IsOpen V →
    IsChartRelCompact V U →
    ∀ (W K : Set (ℝ × (Fin n → ℝ))), IsOpen W → IsCompact K → K ⊆ W →
    ∀ Φ : ℝ × (Fin n → ℝ) → (Fin m → ℝ) →L[ℝ] (Fin l → ℝ), ContDiffOn ℝ ∞ Φ W →
    ∀ R : ℝ≥0∞, R ≠ ⊤ → ∃ C : ℝ≥0∞, C ≠ ⊤ ∧
      ∀ (f : PlaneCoord → Fin n → ℝ) (g : PlaneCoord → Fin m → ℝ),
        ContinuousOn f U → (∀ y ∈ U, (y 0, f y) ∈ K) →
        (∑ i, chartSobolevENorm U k 2 (fun y => f y i)) ≤ R →
        (∀ i, IsChartSobolev U k 2 (fun y => g y i)) →
        (∀ j, IsChartSobolev V k 2 (fun y => Φ (y 0, f y) (g y) j)) ∧
        (∑ j, chartSobolevENorm V k 2 (fun y => Φ (y 0, f y) (g y) j)) ≤
          C * ∑ i, chartSobolevENorm U k 2 (fun y => g y i) := by
  intro n m l k hk U V hU hV hVU W K hW hK hKW Φ hΦ R hR
  have hVsubU : V ⊆ U := subset_closure.trans hVU.2
  obtain ⟨δ, hδ, hsub⟩ := hVU.1.exists_cthickening_subset_open hU hVU.2
  set V' : Set PlaneCoord := thickening δ (closure V) with hV'
  have hV'o : IsOpen V' := isOpen_thickening
  have hV'U : V' ⊆ U := (thickening_subset_cthickening _ _).trans hsub
  have hVV' : IsChartRelCompact V V' := ⟨hVU.1, self_subset_thickening hδ _⟩
  have hV'rel : IsChartRelCompact V' U :=
    ⟨hVU.1.cthickening.of_isClosed_subset isClosed_closure
        (closure_thickening_subset_cthickening _ _),
      (closure_thickening_subset_cthickening _ _).trans hsub⟩
  obtain ⟨Ce, hCe, hemb⟩ := FloerEndMap.Topo.embed (k := k) hU hV'o hV'rel hk
  let lin : (ℝ × (Fin n → ℝ)) × (Fin m → ℝ) → ℝ × (Fin (n + m) → ℝ) :=
    fun p => (p.1.1, Fin.append p.1.2 p.2)
  have hlin : Continuous lin := by
    refine (continuous_fst.comp continuous_fst).prod_mk (continuous_pi fun i => ?_)
    refine Fin.addCases (fun a => ?_) (fun b => ?_) i
    · simp only [Fin.append_left]
      exact (continuous_apply a).comp (continuous_snd.comp continuous_fst)
    · simp only [Fin.append_right]
      exact (continuous_apply b).comp continuous_snd
  set K' : Set (ℝ × (Fin (n + m) → ℝ)) := lin '' (K ×ˢ closedBall (0 : Fin m → ℝ) Ce) with hK'
  set W' : Set (ℝ × (Fin (n + m) → ℝ)) := {z | (z.1, z.2 ∘ Fin.castAdd m) ∈ W} with hW'
  have hproj : ContDiff ℝ ∞ (fun z : ℝ × (Fin (n + m) → ℝ) => (z.1, z.2 ∘ Fin.castAdd m)) :=
    contDiff_fst.prod (contDiff_pi.2 fun i => (contDiff_apply ℝ ℝ _).comp contDiff_snd)
  have hproj2 : ContDiff ℝ ∞ (fun z : ℝ × (Fin (n + m) → ℝ) => z.2 ∘ Fin.natAdd n) :=
    contDiff_pi.2 fun i => (contDiff_apply ℝ ℝ _).comp contDiff_snd
  have hW'o : IsOpen W' := hW.preimage hproj.continuous
  have hK'c : IsCompact K' := (hK.prod (isCompact_closedBall _ _)).image hlin
  have happ1 : ∀ (a : Fin n → ℝ) (w : Fin m → ℝ), Fin.append a w ∘ Fin.castAdd m = a :=
    fun a w => funext fun i => Fin.append_left a w i
  have happ2 : ∀ (a : Fin n → ℝ) (w : Fin m → ℝ), Fin.append a w ∘ Fin.natAdd n = w :=
    fun a w => funext fun i => Fin.append_right a w i
  have hK'W' : K' ⊆ W' := by
    rintro _ ⟨⟨a, w⟩, ⟨ha, -⟩, rfl⟩
    change (a.1, Fin.append a.2 w ∘ Fin.castAdd m) ∈ W
    rw [happ1]
    exact hKW ha
  let Φ' : ℝ × (Fin (n + m) → ℝ) → Fin l → ℝ :=
    fun z => Φ (z.1, z.2 ∘ Fin.castAdd m) (z.2 ∘ Fin.natAdd n)
  have hΦ' : ContDiffOn ℝ ∞ Φ' W' :=
    (hΦ.comp hproj.contDiffOn fun z hz => hz).clm_apply hproj2.contDiffOn
  obtain ⟨C, hC, hcomp⟩ := FloerEndMap.Tube.Comp.sobolevComposition (n + m) l k hk V' V hV'o
    hV hVV' W' K' hW'o hK'c hK'W' Φ' hΦ' (R + m)
    (ENNReal.add_ne_top.2 ⟨hR, ENNReal.natCast_ne_top m⟩)
  refine ⟨C, hC, fun f g hf hfK hfR hg => ?_⟩
  set N : ℝ := ∑ i, chartSobolevNorm U k 2 (fun y => g y i) with hN
  have hn0 : ∀ i : Fin m, 0 ≤ chartSobolevNorm U k 2 (fun y => g y i) := fun _ =>
    ENNReal.toReal_nonneg
  have hN0 : 0 ≤ N := Finset.sum_nonneg fun i _ => hn0 i
  have hsum : ∑ i, chartSobolevENorm U k 2 (fun y => g y i) = ENNReal.ofReal N := by
    rw [hN, ENNReal.ofReal_sum_of_nonneg fun i _ => hn0 i]
    exact Finset.sum_congr rfl fun i _ => enorm_eq_ofReal hU (hg i)
  have hcond : ChartSobolevPointwiseCondition k 0 (2 : ℝ≥0∞) := by
    unfold ChartSobolevPointwiseCondition
    have h2 : (2 : ℝ≥0∞).toReal = 2 := by norm_num
    have h4 : (4 : ℝ) ≤ k := by exact_mod_cast hk
    rw [h2]
    push_cast
    linarith
  rcases hN0.eq_or_lt with hzero | hpos
  · have hg0 : ∀ᵐ y ∂volume.restrict U, ∀ i, g y i = 0 := by
      refine ae_all_iff.2 fun i => ?_
      have hi : chartSobolevNorm U k 2 (fun y => g y i) = 0 :=
        (Finset.sum_eq_zero_iff_of_nonneg fun i _ => hn0 i).1 hzero.symm i (Finset.mem_univ i)
      exact (ImplicitAtlas.Full.EL.Impl.SobolevSectionsBanach.Algebra.chartNorm_eq_zero_iff
        U hU k 2 two_exponent _ (hg i)).1 hi
    have h0 : ∀ j : Fin l, chartSobolevENorm V k 2 (fun y => Φ (y 0, f y) (g y) j) = 0 := by
      intro j
      have hae : (fun y => Φ (y 0, f y) (g y) j) =ᵐ[volume.restrict V] fun _ => (0 : ℝ) := by
        filter_upwards [ae_restrict_of_ae_restrict_of_subset hVsubU hg0] with y hy
        have : g y = 0 := funext hy
        rw [this, map_zero, Pi.zero_apply]
      rw [FloerEndMap.Topo.enorm_congr hae, FloerEndMap.Topo.enorm_zero]
    refine ⟨fun j => FloerEndMap.Topo.exists_jet (by rw [h0 j]; exact ENNReal.zero_ne_top), ?_⟩
    rw [Finset.sum_eq_zero fun j _ => h0 j]
    exact zero_le _
  · choose G hGc hGae using fun i : Fin m =>
      LocalChart.Representative.representativeEmbedding U hU k 0 2 two_exponent hcond
        (fun y => g y i) (hg i)
    let h : Fin m → PlaneCoord → ℝ := fun i y => N⁻¹ * G i y
    have hGs : ∀ i, IsChartSobolev U k 2 (G i) := fun i =>
      (ImplicitAtlas.Full.EL.Impl.SobolevChartCalculus.aeInvariant U hU k 2 two_exponent
        _ _ (hGae i) (hg i)).1
    have hhs : ∀ i, IsChartSobolev U k 2 (h i) := fun i => sobolev_const_mul N⁻¹ (hGs i)
    have hhc : ∀ i, ContinuousOn (h i) U := fun i =>
      continuousOn_const.mul (hGc i).continuousOn
    have hh1 : ∀ i, chartSobolevENorm U k 2 (h i) ≤ 1 := by
      intro i
      change chartSobolevENorm U k 2 (fun y => N⁻¹ * G i y) ≤ 1
      rw [enorm_const_mul hU N⁻¹ (hGs i), ← FloerEndMap.Topo.enorm_congr (hGae i),
        enorm_eq_ofReal hU (hg i), ← ENNReal.ofReal_mul (abs_nonneg _),
        abs_of_nonneg (inv_nonneg.2 hN0), ← ENNReal.ofReal_one]
      refine ENNReal.ofReal_le_ofReal ?_
      rw [inv_mul_le_iff₀ hpos, mul_one]
      exact Finset.single_le_sum (fun i _ => hn0 i) (Finset.mem_univ i)
    have hsup : ∀ i, ∀ y ∈ V', |h i y| ≤ Ce := by
      intro i y hy
      have := hemb (h i) (hhc i) 1 zero_le_one (by rw [ENNReal.ofReal_one]; exact hh1 i) y hy
      rwa [mul_one] at this
    let F : PlaneCoord → Fin (n + m) → ℝ := fun y => Fin.append (f y) (fun i => h i y)
    have hF1 : ∀ a : Fin n, (fun y => F y (Fin.castAdd m a)) = fun y => f y a := fun a =>
      funext fun y => Fin.append_left _ _ a
    have hF2 : ∀ b : Fin m, (fun y => F y (Fin.natAdd n b)) = h b := fun b =>
      funext fun y => Fin.append_right _ _ b
    have hFc : ContinuousOn F V' := by
      refine continuousOn_pi.2 fun i => ?_
      refine Fin.addCases (fun a => ?_) (fun b => ?_) i
      · rw [hF1]
        exact (continuousOn_pi.1 hf a).mono hV'U
      · rw [hF2]
        exact (hhc b).mono hV'U
    have hFK : ∀ y ∈ V', (y 0, F y) ∈ K' := by
      intro y hy
      refine ⟨((y 0, f y), fun i => h i y), ⟨hfK y (hV'U hy), ?_⟩, rfl⟩
      rw [mem_closedBall_zero_iff, pi_norm_le_iff_of_nonneg hCe.le]
      intro i
      rw [Real.norm_eq_abs]
      exact hsup i y hy
    have hfs : ∀ a : Fin n, IsChartSobolev U k 2 (fun y => f y a) := fun a =>
      FloerEndMap.Topo.exists_jet (ne_top_of_le_ne_top hR
        ((Finset.single_le_sum (f := fun a => chartSobolevENorm U k 2 (fun y => f y a))
          (fun _ _ => zero_le _) (Finset.mem_univ a)).trans hfR))
    have hFR : ∑ i, chartSobolevENorm V' k 2 (fun y => F y i) ≤ R + m := by
      rw [Fin.sum_univ_add]
      refine add_le_add ?_ ?_
      · refine le_trans (Finset.sum_le_sum fun a _ => ?_) hfR
        rw [hF1]
        exact enorm_restrict hU hV'o hV'U (hfs a)
      · refine (Finset.sum_le_sum (g := fun _ : Fin m => (1 : ℝ≥0∞)) fun b _ => ?_).trans
          (by simp)
        rw [hF2]
        exact (enorm_restrict hU hV'o hV'U (hhs b)).trans (hh1 b)
    obtain ⟨hmem, hbound, -⟩ := hcomp F hFc hFK hFR
    have hval : ∀ (j : Fin l), (fun y => Φ' (y 0, F y) j) =
        fun y => Φ (y 0, f y) (fun i => h i y) j := by
      intro j
      funext y
      change Φ (y 0, Fin.append (f y) (fun i => h i y) ∘ Fin.castAdd m)
        (Fin.append (f y) (fun i => h i y) ∘ Fin.natAdd n) j = _
      rw [happ1, happ2]
    have hae : ∀ j : Fin l, (fun y => N * Φ' (y 0, F y) j) =ᵐ[volume.restrict V]
        fun y => Φ (y 0, f y) (g y) j := by
      intro j
      have hgG : ∀ᵐ y ∂volume.restrict U, ∀ i, g y i = G i y := ae_all_iff.2 hGae
      filter_upwards [ae_restrict_of_ae_restrict_of_subset hVsubU hgG] with y hy
      have hgy : g y = N • fun i => h i y := by
        funext i
        rw [hy i, Pi.smul_apply, smul_eq_mul]
        change G i y = N * (N⁻¹ * G i y)
        rw [← mul_assoc, mul_inv_cancel₀ hpos.ne', one_mul]
      rw [congrFun (hval j) y, hgy, ContinuousLinearMap.map_smul, Pi.smul_apply, smul_eq_mul]
    have huS : ∀ j : Fin l, IsChartSobolev V k 2 (fun y => N * Φ' (y 0, F y) j) := fun j =>
      sobolev_const_mul N (hmem j)
    refine ⟨fun j => (ImplicitAtlas.Full.EL.Impl.SobolevChartCalculus.aeInvariant V hV k 2
      two_exponent _ _ (hae j) (huS j)).1, ?_⟩
    have hj : ∀ j : Fin l, chartSobolevENorm V k 2 (fun y => Φ (y 0, f y) (g y) j) =
        ENNReal.ofReal N * chartSobolevENorm V k 2 (fun y => Φ' (y 0, F y) j) := by
      intro j
      rw [← FloerEndMap.Topo.enorm_congr (hae j), enorm_const_mul hV N (hmem j),
        abs_of_nonneg hN0]
    rw [Finset.sum_congr rfl fun j _ => hj j, ← Finset.mul_sum, hsum, mul_comm C]
    exact mul_le_mul_left' hbound _

end ImplicitAtlas.Impl.Full.XP.TerminalAnalysis.RecoveredFredholm.FloerConnectionSection.Model.Multiplier
