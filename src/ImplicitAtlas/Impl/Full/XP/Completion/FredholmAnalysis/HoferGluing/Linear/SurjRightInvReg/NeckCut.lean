import ImplicitAtlas.Impl.Full.XP.Completion.FredholmAnalysis.HoferGluing.Linear.SurjRightInvReg.Neumann
import ImplicitAtlas.Impl.Full.XP.Completion.FredholmAnalysis.HoferGluing.Linear.SurjRightInvReg.MixedSpace
import ImplicitAtlas.Impl.Full.XP.Completion.FredholmAnalysis.FloerModels.Basic
import ImplicitAtlas.Impl.Full.XP.Completion.FredholmAnalysis.FloerBridge.Basic
import ImplicitAtlas.Impl.Full.XP.Completion.FredholmAnalysis.HoferGluing.Associativity.TripleLinear.TailEst
import ImplicitAtlas.Impl.Full.XP.Completion.FredholmAnalysis.HoferGluing.Associativity.TripleLinear.PieceOps

/-!
# Uniform neck cut-off bound (`hNeck`) for `SurjRightInvReg`

Proves that for fixed mixed-weight realizations `P₁ : MixedWeightPiece m₁ false A C₁` and
`P₂ : MixedWeightPiece m₂ true A C₂`, there exist `C_neck > 0` and `L₀` (depending only on
`(m₁, m₂, A, C₁, C₂, P₁, P₂)`) such that for every pregluing `d` of neck length `L ≥ L₀` and
every neck-supported `(0, 1)`-form `η` with `IsChartSobolevVec gluingNeckBox k 2 (gluingNeckTubeExpr d A η)`,
the neck cut-off pair `(y₁, y₂)` satisfies
`‖(y₁, y₂)‖ ≤ C_neck * gluingNeckFormNorm d A η`.
-/

noncomputable section

set_option maxHeartbeats 1200000
set_option synthInstance.maxHeartbeats 200000

namespace ImplicitAtlas.Impl.Full.XP.Completion.FredholmAnalysis.HoferGluing.Linear.SurjRightInvReg

open MeasureTheory Set Filter Topology Metric
open ImplicitAtlas.Full.EL ImplicitAtlas.Full.AN
open ImplicitAtlas.Impl.Full.XP.Completion.FredholmAnalysis
open ImplicitAtlas.Impl.Full.XP.Completion.FredholmAnalysis.FloerModels
open ImplicitAtlas.Impl.Full.XP.Completion.FredholmAnalysis.FloerBridge
open ImplicitAtlas.Impl.Full.XP.Completion.FredholmAnalysis.FloerThickening.Bridge (weak_unique)
open ImplicitAtlas.Impl.Full.XP.Completion.FredholmAnalysis.HoferGluing.Associativity.TripleLinear
  (axisMulJet axisMulJet_weak weakDeriv_congr_both' refShift refShift_zero refShift_one
    refShift_invol refShiftIso refShift_measurePreserving refShift_measurableEmbedding
    iteratedDeriv_comp_sub_const iteratedDeriv_comp_neg)
open ImplicitAtlas.Impl.Full.XP.TerminalAnalysis.RecoveredFredholm.FloerConnectionSection.Model
open ImplicitAtlas.Impl.Full.XP.TerminalAnalysis.RecoveredFredholm.FloerEndMap
open scoped Manifold ContDiff ENNReal

/-! ### 1. AE-congruence, support, and weight-comparison helpers -/

section TailAndSobolevHelpers

private theorem mem_multiIndices_iff'' {m : ℕ} {ab : ℕ × ℕ} :
    ab ∈ chartMultiIndices m ↔ ab.1 + ab.2 ≤ m := by
  simp only [chartMultiIndices, Finset.mem_filter, Finset.mem_product, Finset.mem_range]
  omega

private theorem chartWeakDerivWord_congr_left' {U : Set PlaneCoord} (hU : IsOpen U) :
    ∀ (w : List PlaneCoord) {f₁ f₂ g : PlaneCoord → ℝ},
      f₁ =ᵐ[volume.restrict U] f₂ →
      chartWeakDerivWord U w f₁ g → chartWeakDerivWord U w f₂ g
  | [], _, _, _, hEq, h => hEq.symm.trans h
  | _ :: w, _, _, _, hEq, ⟨h', hh', hd⟩ => ⟨h', chartWeakDerivWord_congr_left' hU w hEq hh', hd⟩

private theorem chartWeakDerivWord_zero' (U : Set PlaneCoord) :
    ∀ (w : List PlaneCoord), chartWeakDerivWord U w (fun _ => 0) (fun _ => 0)
  | [] => EventuallyEq.rfl
  | v :: w => ⟨fun _ => 0, chartWeakDerivWord_zero' U w, Seminorm.weakDeriv_zero U v⟩

private theorem word_unique'' {U : Set PlaneCoord} (hU : IsOpen U) :
    ∀ (w : List PlaneCoord) {f g₁ g₂ : PlaneCoord → ℝ},
      chartWeakDerivWord U w f g₁ → chartWeakDerivWord U w f g₂ →
      g₁ =ᵐ[volume.restrict U] g₂
  | [], _, _, _, h₁, h₂ => h₁.symm.trans h₂
  | _ :: w, _, _, _, ⟨a₁, ha₁, hd₁⟩, ⟨a₂, ha₂, hd₂⟩ => by
    have ha := word_unique'' hU w ha₁ ha₂
    exact weak_unique hU (weakDeriv_congr_both' hU ha EventuallyEq.rfl hd₁) hd₂

private theorem weakDeriv_mono_set' {U S : Set PlaneCoord} (hU : IsOpen U) (hUS : U ⊆ S)
    {v : PlaneCoord} {f g : PlaneCoord → ℝ} (h : chartWeakDeriv S v f g) :
    chartWeakDeriv U v f g := by
  refine ⟨h.1.mono_set hUS, h.2.1.mono_set hUS, fun φ hφ => ?_⟩
  have hφS : IsChartTestFunction S φ := ⟨hφ.1, hφ.2.1, hφ.2.2.trans hUS⟩
  have hstep := h.2.2 φ hφS
  have h1 : (∫ y in S, f y * fderiv ℝ φ y v) = ∫ y in U, f y * fderiv ℝ φ y v := by
    have hzero : ∀ y ∉ U, f y * fderiv ℝ φ y v = 0 := fun y hy => by
      have hnot : y ∉ tsupport φ := fun hmem => hy (hφ.2.2 hmem)
      have hev : φ =ᶠ[𝓝 y] fun _ => (0 : ℝ) := by
        filter_upwards [isClosed_closure.isOpen_compl.mem_nhds hnot] with z hz
        exact image_eq_zero_of_nmem_tsupport hz
      rw [hev.fderiv_eq, fderiv_const_apply, ContinuousLinearMap.zero_apply, mul_zero]
    exact (setIntegral_eq_integral_of_forall_compl_eq_zero fun y hy =>
      hzero y fun hyU => hy (hUS hyU)).trans
      (setIntegral_eq_integral_of_forall_compl_eq_zero hzero).symm
  have h2 : (∫ y in S, g y * φ y) = ∫ y in U, g y * φ y := by
    have hzero : ∀ y ∉ U, g y * φ y = 0 := fun y hy => by
      rw [image_eq_zero_of_nmem_tsupport (fun hmem => hy (hφ.2.2 hmem)), mul_zero]
    exact (setIntegral_eq_integral_of_forall_compl_eq_zero fun y hy =>
      hzero y fun hyU => hy (hUS hyU)).trans
      (setIntegral_eq_integral_of_forall_compl_eq_zero hzero).symm
  rw [← h1, ← h2]
  exact hstep

private theorem chartWeakDerivWord_mono_set' {U S : Set PlaneCoord} (hU : IsOpen U) (hUS : U ⊆ S) :
    ∀ (w : List PlaneCoord) {f g : PlaneCoord → ℝ},
      chartWeakDerivWord S w f g → chartWeakDerivWord U w f g
  | [], _, _, h => ae_mono (Measure.restrict_mono hUS le_rfl) h
  | _ :: w, _, _, ⟨h', hh', hd⟩ =>
    ⟨h', chartWeakDerivWord_mono_set' hU hUS w hh', weakDeriv_mono_set' hU hUS hd⟩

private theorem chartWeakDerivMulti_mono_set' {U S : Set PlaneCoord} (hU : IsOpen U) (hUS : U ⊆ S)
    (ab : ℕ × ℕ) {f g : PlaneCoord → ℝ} (h : chartWeakDerivMulti S ab f g) :
    chartWeakDerivMulti U ab f g :=
  chartWeakDerivWord_mono_set' hU hUS (chartDirectionWord ab) h

private theorem chartSobolevNormVec_zero_of_ae_zero {ι : Type*} [Fintype ι] {U : Set PlaneCoord}
    (hU : IsOpen U) (m : ℕ) {f : PlaneCoord → ι → ℝ}
    (hf0 : f =ᵐ[volume.restrict U] fun _ => 0) :
    chartSobolevNormVec U m 2 f = 0 := by
  unfold chartSobolevNormVec chartSobolevNorm chartSobolevENorm chartSobolevNormPow
  refine Finset.sum_eq_zero fun i _ => ?_
  have hae : (fun y => (0 : ℝ)) =ᵐ[volume.restrict U] fun y => f y i := by
    filter_upwards [hf0] with y hy
    exact (congrFun hy i).symm
  have h0jet : HasChartWeakJet U m 2 (fun y => f y i) (fun _ _ => 0) := fun ab _ =>
    ⟨chartWeakDerivWord_congr_left' hU _ hae (chartWeakDerivWord_zero' U _),
      aestronglyMeasurable_const, by
      show eLpNorm (0 : PlaneCoord → ℝ) 2 (volume.restrict U) < ⊤
      rw [eLpNorm_zero]
      exact ENNReal.zero_lt_top⟩
  have hpow0 : chartJetNormPow U m 2 (fun _ _ => (0 : ℝ)) = 0 := by
    unfold chartJetNormPow
    simp only [nnnorm_zero, ENNReal.coe_zero,
      ENNReal.zero_rpow_of_pos (by norm_num : (0 : ℝ) < ENNReal.toReal 2),
      lintegral_zero, Finset.sum_const_zero]
  have hle : (⨅ G, ⨅ (_ : HasChartWeakJet U m 2 (fun y => f y i) G),
      chartJetNormPow U m 2 G) ≤ 0 :=
    (iInf₂_le (fun _ _ => (0 : ℝ)) h0jet).trans_eq hpow0
  change ((⨅ G, ⨅ (_ : HasChartWeakJet U m 2 (fun y => f y i) G),
      chartJetNormPow U m 2 G) ^ (1 / ENNReal.toReal 2)).toReal = 0
  rw [le_antisymm hle (zero_le _)]
  simp

private theorem floerTailNorm_congr_ae' {n m : ℕ} {δ N : ℝ} {f g : PlaneCoord → Fin n → ℝ}
    (hfg : f =ᵐ[volume.restrict (endStrip N)] g) :
    (IsFloerTail m δ N f ↔ IsFloerTail m δ N g) ∧
    floerTailNorm m δ N f = floerTailNorm m δ N g := by
  have hU := Seminorm.isOpen_endStrip' N
  have hiff : ∀ G, FloerTailJet m N f G ↔ FloerTailJet m N g G := fun G => by
    constructor <;> intro h i ab hab
    · have hae : (fun y => f y i) =ᵐ[volume.restrict (endStrip N)] fun y => g y i :=
        hfg.mono fun y hy => congrFun hy i
      exact ⟨chartWeakDerivWord_congr_left' hU _ hae (h i ab hab).1, (h i ab hab).2⟩
    · have hae : (fun y => g y i) =ᵐ[volume.restrict (endStrip N)] fun y => f y i :=
        hfg.mono fun y hy => (congrFun hy i).symm
      exact ⟨chartWeakDerivWord_congr_left' hU _ hae (h i ab hab).1, (h i ab hab).2⟩
  refine ⟨⟨fun ⟨G, hG, hf⟩ => ⟨G, (hiff G).mp hG, hf⟩,
           fun ⟨G, hG, hf⟩ => ⟨G, (hiff G).mpr hG, hf⟩⟩, ?_⟩
  unfold floerTailNorm
  simp_rw [hiff]

private theorem floerTailNorm_zero_of_ae_zero' {n m : ℕ} {δ N : ℝ} {f : PlaneCoord → Fin n → ℝ}
    (hf0 : f =ᵐ[volume.restrict (endStrip N)] fun _ => 0) :
    IsFloerTail m δ N f ∧ floerTailNorm m δ N f = 0 := by
  have hcongr := floerTailNorm_congr_ae' (m := m) (δ := δ) (N := N) hf0
  have h0 := Associativity.TripleLinear.floerTailNorm_zero_of_eq_zero
    (n := n) (m := m) (δ := δ) (N := N) (f := fun _ => 0) (fun _ _ => rfl)
  exact ⟨hcongr.1.mpr h0.1, hcongr.2.trans h0.2⟩

private theorem volume_slice1_eq_zero (c : ℝ) : volume {y : PlaneCoord | y 1 = c} = 0 := by
  let K : Submodule ℝ PlaneCoord :=
    LinearMap.ker (EuclideanSpace.proj (1 : Fin 2) : PlaneCoord →L[ℝ] ℝ).toLinearMap
  have hKne : K ≠ ⊤ := by
    intro h
    have hmem : planeDir 1 ∈ K := by rw [h]; trivial
    change (planeDir 1) 1 = 0 at hmem
    simp [planeDir] at hmem
  have hK0 : volume (K : Set PlaneCoord) = 0 := Measure.addHaar_submodule volume K hKne
  have hpre : {y : PlaneCoord | y 1 = c} = (fun y : PlaneCoord => y + !₂[0, -c]) ⁻¹' (K : Set PlaneCoord) := by
    ext y
    change y 1 = c ↔ (y + !₂[0, -c]) 1 = 0
    have h1 : (y + !₂[0, -c]) 1 = y 1 + (-c) := rfl
    rw [h1]
    constructor <;> intro h <;> linarith
  have hmeas : MeasurableSet (K : Set PlaneCoord) := by
    have heq : (K : Set PlaneCoord) = (EuclideanSpace.proj (1 : Fin 2)) ⁻¹' {0} := by ext y; rfl
    rw [heq]
    exact isClosed_singleton.measurableSet.preimage (EuclideanSpace.proj (1 : Fin 2)).continuous.measurable
  rw [hpre, (measurePreserving_add_right volume !₂[0, -c]).measure_preimage hmeas.nullMeasurableSet, hK0]

private theorem volume_slice0_eq_zero (c : ℝ) : volume {y : PlaneCoord | y 0 = c} = 0 := by
  let K : Submodule ℝ PlaneCoord :=
    LinearMap.ker (EuclideanSpace.proj (0 : Fin 2) : PlaneCoord →L[ℝ] ℝ).toLinearMap
  have hKne : K ≠ ⊤ := by
    intro h
    have hmem : planeDir 0 ∈ K := by rw [h]; trivial
    change (planeDir 0) 0 = 0 at hmem
    simp [planeDir] at hmem
  have hK0 : volume (K : Set PlaneCoord) = 0 := Measure.addHaar_submodule volume K hKne
  have hpre : {y : PlaneCoord | y 0 = c} = (fun y : PlaneCoord => y + !₂[-c, 0]) ⁻¹' (K : Set PlaneCoord) := by
    ext y
    change y 0 = c ↔ (y + !₂[-c, 0]) 0 = 0
    have h0 : (y + !₂[-c, 0]) 0 = y 0 + (-c) := rfl
    rw [h0]
    constructor <;> intro h <;> linarith
  have hmeas : MeasurableSet (K : Set PlaneCoord) := by
    have heq : (K : Set PlaneCoord) = (EuclideanSpace.proj (0 : Fin 2)) ⁻¹' {0} := by ext y; rfl
    rw [heq]
    exact isClosed_singleton.measurableSet.preimage (EuclideanSpace.proj (0 : Fin 2)).continuous.measurable
  rw [hpre, (measurePreserving_add_right volume !₂[-c, 0]).measure_preimage hmeas.nullMeasurableSet, hK0]

private theorem restrict_endPeriod_le_endStrip' (N : ℝ) :
    volume.restrict (endPeriod N) ≤ volume.restrict (endStrip N) := by
  refine Measure.le_iff.mpr fun s hs => ?_
  have hdiff : endPeriod N \ endStrip N ⊆ {y : PlaneCoord | y 1 = N} := by
    intro y ⟨hy1, hy2⟩
    change ¬ N < y 1 at hy2
    exact le_antisymm (not_lt.mp hy2) hy1.2.2
  have hmeas0 : volume (s ∩ (endPeriod N \ endStrip N)) = 0 :=
    measure_mono_null (Set.inter_subset_right.trans hdiff) (volume_slice1_eq_zero N)
  rw [Measure.restrict_apply hs, Measure.restrict_apply hs]
  calc volume (s ∩ endPeriod N)
      ≤ volume ((s ∩ endStrip N) ∪ (s ∩ (endPeriod N \ endStrip N))) :=
        measure_mono fun y ⟨hys, hyp⟩ => by
          by_cases hst : y ∈ endStrip N
          · exact Or.inl ⟨hys, hst⟩
          · exact Or.inr ⟨hys, hyp, hst⟩
    _ ≤ volume (s ∩ endStrip N) + volume (s ∩ (endPeriod N \ endStrip N)) :=
        measure_union_le _ _
    _ = volume (s ∩ endStrip N) := by rw [hmeas0, add_zero]

private theorem floerTailNorm_eq_jet' {n m : ℕ} {δ N : ℝ} {f : PlaneCoord → Fin n → ℝ}
    {G : Fin n → ℕ × ℕ → PlaneCoord → ℝ} (hG : FloerTailJet m N f G) :
    floerTailNorm m δ N f = ((floerTailJetPow m δ N G) ^ (1 / 2 : ℝ)).toReal := by
  have hU := Seminorm.isOpen_endStrip' N
  have hsub := restrict_endPeriod_le_endStrip' N
  have hpow_eq : ∀ H, FloerTailJet m N f H → floerTailJetPow m δ N H = floerTailJetPow m δ N G := by
    intro H hH
    unfold floerTailJetPow
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun ab hab => ?_
    have hae : H i ab =ᵐ[volume.restrict (endStrip N)] G i ab :=
      word_unique'' hU (chartDirectionWord ab) (hH i ab hab).1 (hG i ab hab).1
    refine lintegral_congr_ae ?_
    filter_upwards [ae_mono hsub hae] with y hy
    rw [hy]
  unfold floerTailNorm
  have hiInf : (⨅ H, ⨅ (_ : FloerTailJet m N f H), floerTailJetPow m δ N H) =
      floerTailJetPow m δ N G := by
    refine le_antisymm (iInf₂_le G hG) ?_
    exact le_iInf fun H => le_iInf fun hH => le_of_eq (hpow_eq H hH).symm
  rw [hiInf]

/-- If `f` vanishes a.e. outside `[a, b]` on `endStrip N` (with `N < a ≤ b`), then any
`FloerTailJet m N f G` also vanishes a.e. outside `[a, b]` on `endPeriod N`. -/
private theorem floerTailJet_ae_zero_outside {n m : ℕ} {N a b : ℝ} (hNa : N < a)
    {f : PlaneCoord → Fin n → ℝ} (hf0 : ∀ᵐ y : PlaneCoord, y 1 < a ∨ b < y 1 → f y = 0)
    {G : Fin n → ℕ × ℕ → PlaneCoord → ℝ} (hG : FloerTailJet m N f G)
    (i : Fin n) {ab : ℕ × ℕ} (hab : ab ∈ chartMultiIndices m) :
    ∀ᵐ y ∂volume.restrict (endPeriod N), y 1 < a ∨ b < y 1 → G i ab y = 0 := by
  let S₁ : Set PlaneCoord := {y | N < y 1 ∧ y 1 < a}
  let S₂ : Set PlaneCoord := {y | b < y 1}
  have hS₁ : IsOpen S₁ :=
    (isOpen_lt continuous_const (EuclideanSpace.proj (1 : Fin 2)).continuous).inter
      (isOpen_lt (EuclideanSpace.proj (1 : Fin 2)).continuous continuous_const)
  have hS₂ : IsOpen S₂ := isOpen_lt continuous_const (EuclideanSpace.proj (1 : Fin 2)).continuous
  have hS₁_sub : S₁ ⊆ endStrip N := fun y hy => hy.1
  have h1 : ∀ᵐ y ∂volume.restrict S₁, G i ab y = 0 := by
    have hf1 : (fun y => f y i) =ᵐ[volume.restrict S₁] fun _ => 0 := by
      rw [Filter.EventuallyEq, ae_restrict_iff' hS₁.measurableSet]
      filter_upwards [hf0] with y hy hyS
      exact congrFun (hy (Or.inl hyS.2)) i
    have hw1 : chartWeakDerivMulti S₁ ab (fun _ => 0) (G i ab) :=
      chartWeakDerivWord_congr_left' hS₁ _ hf1
        (chartWeakDerivMulti_mono_set' hS₁ hS₁_sub ab (hG i ab hab).1)
    exact word_unique'' hS₁ _ hw1 (chartWeakDerivWord_zero' S₁ _)
  have h2 : ∀ᵐ y ∂volume.restrict (S₂ ∩ endStrip N), G i ab y = 0 := by
    have hSo : IsOpen (S₂ ∩ endStrip N) := hS₂.inter (Seminorm.isOpen_endStrip' N)
    have hf2 : (fun y => f y i) =ᵐ[volume.restrict (S₂ ∩ endStrip N)] fun _ => 0 := by
      rw [Filter.EventuallyEq, ae_restrict_iff' hSo.measurableSet]
      filter_upwards [hf0] with y hy hyS
      exact congrFun (hy (Or.inr hyS.1)) i
    have hw2 : chartWeakDerivMulti (S₂ ∩ endStrip N) ab (fun _ => 0) (G i ab) :=
      chartWeakDerivWord_congr_left' hSo _ hf2
        (chartWeakDerivMulti_mono_set' hSo inter_subset_right ab (hG i ab hab).1)
    exact word_unique'' hSo _ hw2 (chartWeakDerivWord_zero' (S₂ ∩ endStrip N) _)
  have h1' : ∀ᵐ y : PlaneCoord, y ∈ S₁ → G i ab y = 0 :=
    (ae_restrict_iff' hS₁.measurableSet).mp h1
  have h2' : ∀ᵐ y : PlaneCoord, y ∈ S₂ ∩ endStrip N → G i ab y = 0 :=
    (ae_restrict_iff' (hS₂.inter (Seminorm.isOpen_endStrip' N)).measurableSet).mp h2
  have hneN : ∀ᵐ y : PlaneCoord, y 1 ≠ N := by
    change volume {y : PlaneCoord | ¬ y 1 ≠ N} = 0
    simp only [not_not]
    exact volume_slice1_eq_zero N
  have hper : ∀ᵐ y ∂volume.restrict (endPeriod N), y ∈ endPeriod N :=
    ae_restrict_mem
      ((isClosed_le continuous_const (EuclideanSpace.proj (0 : Fin 2)).continuous).measurableSet.inter
        ((isOpen_lt (EuclideanSpace.proj (0 : Fin 2)).continuous continuous_const).measurableSet.inter
          (isClosed_le continuous_const (EuclideanSpace.proj (1 : Fin 2)).continuous).measurableSet))
  filter_upwards [hper, ae_restrict_of_ae h1', ae_restrict_of_ae h2', ae_restrict_of_ae hneN]
    with y hyp hy1 hy2 hyN hor
  have hygt : N < y 1 := lt_of_le_of_ne hyp.2.2 hyN.symm
  rcases hor with hlt | hgt
  · exact hy1 ⟨hygt, hlt⟩
  · exact hy2 ⟨hgt, hygt⟩

/-- Comparison between weight `0` and weight `δ ≥ 0` on `endStrip N` for a tail vanishing a.e.
outside `[a, b]` with `N < a ≤ b`. -/
private theorem floerTailNorm_zero_vs_delta {n m : ℕ} {δ N a b : ℝ}
    (hδ : 0 ≤ δ) (hNa : N < a) (hab_le : a ≤ b)
    {f : PlaneCoord → Fin n → ℝ} (hf0 : ∀ᵐ y : PlaneCoord, y 1 < a ∨ b < y 1 → f y = 0) :
    (IsFloerTail m 0 N f ↔ IsFloerTail m δ N f) ∧
    Real.exp (δ * a) * floerTailNorm m 0 N f ≤ floerTailNorm m δ N f ∧
    floerTailNorm m δ N f ≤ Real.exp (δ * b) * floerTailNorm m 0 N f := by
  have hpow_le : ∀ (G : Fin n → ℕ × ℕ → PlaneCoord → ℝ) (hG : FloerTailJet m N f G),
      ENNReal.ofReal (Real.exp (2 * δ * a)) * floerTailJetPow m 0 N G ≤ floerTailJetPow m δ N G ∧
      floerTailJetPow m δ N G ≤ ENNReal.ofReal (Real.exp (2 * δ * b)) * floerTailJetPow m 0 N G := by
    intro G hG
    have hlow : ENNReal.ofReal (Real.exp (2 * δ * a)) * floerTailJetPow m 0 N G ≤
        floerTailJetPow m δ N G := by
      unfold floerTailJetPow
      simp_rw [Finset.mul_sum]
      refine Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun ab hab => ?_
      rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
      refine lintegral_mono_ae ?_
      filter_upwards [floerTailJet_ae_zero_outside hNa hf0 hG i hab] with y hy
      by_cases hyab : a ≤ y 1 ∧ y 1 ≤ b
      · rw [mul_zero, zero_mul, Real.exp_zero, mul_one,
          ← ENNReal.ofReal_mul (Real.exp_pos _).le]
        refine ENNReal.ofReal_le_ofReal ?_
        have hexp : Real.exp (2 * δ * a) ≤ Real.exp (2 * δ * y 1) :=
          Real.exp_le_exp.mpr (by nlinarith [hyab.1])
        calc Real.exp (2 * δ * a) * G i ab y ^ 2
            = G i ab y ^ 2 * Real.exp (2 * δ * a) := mul_comm _ _
          _ ≤ G i ab y ^ 2 * Real.exp (2 * δ * y 1) :=
              mul_le_mul_of_nonneg_left hexp (sq_nonneg _)
      · have hor : y 1 < a ∨ b < y 1 := by by_contra h; push_neg at h; exact hyab h
        rw [hy hor]
        simp
    have hhi : floerTailJetPow m δ N G ≤
        ENNReal.ofReal (Real.exp (2 * δ * b)) * floerTailJetPow m 0 N G := by
      unfold floerTailJetPow
      simp_rw [Finset.mul_sum]
      refine Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun ab hab => ?_
      rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
      refine lintegral_mono_ae ?_
      filter_upwards [floerTailJet_ae_zero_outside hNa hf0 hG i hab] with y hy
      by_cases hyab : a ≤ y 1 ∧ y 1 ≤ b
      · rw [mul_zero, zero_mul, Real.exp_zero, mul_one,
          ← ENNReal.ofReal_mul (Real.exp_pos _).le]
        refine ENNReal.ofReal_le_ofReal ?_
        have hexp : Real.exp (2 * δ * y 1) ≤ Real.exp (2 * δ * b) :=
          Real.exp_le_exp.mpr (by nlinarith [hyab.2])
        calc G i ab y ^ 2 * Real.exp (2 * δ * y 1)
            ≤ G i ab y ^ 2 * Real.exp (2 * δ * b) :=
              mul_le_mul_of_nonneg_left hexp (sq_nonneg _)
          _ = Real.exp (2 * δ * b) * G i ab y ^ 2 := mul_comm _ _
      · have hor : y 1 < a ∨ b < y 1 := by by_contra h; push_neg at h; exact hyab h
        rw [hy hor]
        simp
    exact ⟨hlow, hhi⟩
  have hiff : IsFloerTail m 0 N f ↔ IsFloerTail m δ N f := by
    constructor
    · rintro ⟨G, hG, hfin⟩
      refine ⟨G, hG, lt_of_le_of_lt (hpow_le G hG).2 ?_⟩
      exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top hfin
    · rintro ⟨G, hG, hfin⟩
      refine ⟨G, hG, ?_⟩
      have hpos : ENNReal.ofReal (Real.exp (2 * δ * a)) ≠ 0 :=
        (ENNReal.ofReal_pos.mpr (Real.exp_pos _)).ne'
      have hmul_lt := lt_of_le_of_lt (hpow_le G hG).1 hfin
      by_contra htop
      rw [not_lt, top_le_iff] at htop
      rw [htop, ENNReal.mul_top hpos] at hmul_lt
      exact lt_irrefl ⊤ hmul_lt
  refine ⟨hiff, ?_, ?_⟩
  · by_cases htail : IsFloerTail m δ N f
    · obtain ⟨G, hG, hfin⟩ := htail
      rw [floerTailNorm_eq_jet' (δ := 0) hG, floerTailNorm_eq_jet' (δ := δ) hG]
      have h1 := ENNReal.rpow_le_rpow (hpow_le G hG).1 (by norm_num : (0 : ℝ) ≤ 1 / 2)
      rw [ENNReal.mul_rpow_of_nonneg _ _ (by norm_num)] at h1
      have hexp : (ENNReal.ofReal (Real.exp (2 * δ * a))) ^ (1 / 2 : ℝ) =
          ENNReal.ofReal (Real.exp (δ * a)) := by
        rw [ENNReal.ofReal_rpow_of_pos (Real.exp_pos _), ← Real.exp_mul]
        congr 2; ring
      rw [hexp] at h1
      have hfin_rhs : (floerTailJetPow m δ N G) ^ (1 / 2 : ℝ) ≠ ⊤ :=
        ENNReal.rpow_ne_top_of_nonneg (by norm_num) hfin.ne
      have hto := ENNReal.toReal_mono hfin_rhs h1
      rwa [ENNReal.toReal_mul, ENNReal.toReal_ofReal (Real.exp_pos _).le] at hto
    · have h0 : ¬ IsFloerTail m 0 N f := fun h => htail (hiff.mp h)
      have hnorm0 : floerTailNorm m 0 N f = 0 := by
        unfold floerTailNorm
        have htop : (⨅ G, ⨅ (_ : FloerTailJet m N f G), floerTailJetPow m 0 N G) = ⊤ := by
          rw [eq_top_iff]
          refine le_iInf fun G => le_iInf fun hG => ?_
          by_contra hlt
          rw [not_le] at hlt
          exact h0 ⟨G, hG, hlt⟩
        rw [htop, ENNReal.top_rpow_of_pos (by norm_num), ENNReal.top_toReal]
      rw [hnorm0, mul_zero]
      exact ENNReal.toReal_nonneg
  · by_cases htail : IsFloerTail m 0 N f
    · obtain ⟨G, hG, hfin⟩ := htail
      rw [floerTailNorm_eq_jet' (δ := 0) hG, floerTailNorm_eq_jet' (δ := δ) hG]
      have h1 := ENNReal.rpow_le_rpow (hpow_le G hG).2 (by norm_num : (0 : ℝ) ≤ 1 / 2)
      rw [ENNReal.mul_rpow_of_nonneg _ _ (by norm_num)] at h1
      have hexp : (ENNReal.ofReal (Real.exp (2 * δ * b))) ^ (1 / 2 : ℝ) =
          ENNReal.ofReal (Real.exp (δ * b)) := by
        rw [ENNReal.ofReal_rpow_of_pos (Real.exp_pos _), ← Real.exp_mul]
        congr 2; ring
      rw [hexp] at h1
      have hfin_rhs : ENNReal.ofReal (Real.exp (δ * b)) *
          (floerTailJetPow m 0 N G) ^ (1 / 2 : ℝ) ≠ ⊤ :=
        ENNReal.mul_ne_top ENNReal.ofReal_ne_top
          (ENNReal.rpow_ne_top_of_nonneg (by norm_num) hfin.ne)
      have hto := ENNReal.toReal_mono hfin_rhs h1
      rwa [ENNReal.toReal_mul, ENNReal.toReal_ofReal (Real.exp_pos _).le] at hto
    · have h0 : ¬ IsFloerTail m δ N f := fun h => htail (hiff.mpr h)
      have hnormδ : floerTailNorm m δ N f = 0 := by
        unfold floerTailNorm
        have htop : (⨅ G, ⨅ (_ : FloerTailJet m N f G), floerTailJetPow m δ N G) = ⊤ := by
          rw [eq_top_iff]
          refine le_iInf fun G => le_iInf fun hG => ?_
          by_contra hlt
          rw [not_le] at hlt
          exact h0 ⟨G, hG, hlt⟩
        rw [htop, ENNReal.top_rpow_of_pos (by norm_num), ENNReal.top_toReal]
      rw [hnormδ]
      exact mul_nonneg (Real.exp_pos _).le ENNReal.toReal_nonneg

/-- If `N₁ ≤ N₂ < a` and `f` vanishes a.e. for `y 1 < a`, then the tail norm at `N₁` equals the
tail norm at `N₂` whenever `IsFloerTail m δ N₁ f`. -/
private theorem floerTailNorm_cut_eq_of_supp {n m : ℕ} {δ N₁ N₂ a : ℝ}
    (hN : N₁ ≤ N₂) (hN₂a : N₂ < a) {f : PlaneCoord → Fin n → ℝ}
    (hf0 : ∀ᵐ y : PlaneCoord, y 1 < a → f y = 0)
    (hft : IsFloerTail m δ N₁ f) :
    IsFloerTail m δ N₂ f ∧ floerTailNorm m δ N₁ f = floerTailNorm m δ N₂ f := by
  obtain ⟨G, hG, hfin⟩ := hft
  have hsub_strip : endStrip N₂ ⊆ endStrip N₁ := fun y hy => lt_of_le_of_lt hN hy
  have hG₂ : FloerTailJet m N₂ f G := fun i ab hab =>
    ⟨chartWeakDerivMulti_mono_set' (Seminorm.isOpen_endStrip' N₂) hsub_strip ab (hG i ab hab).1,
      (hG i ab hab).2.1,
      (hG i ab hab).2.2.mono_measure (Measure.restrict_mono hsub_strip le_rfl)⟩
  have hpow_eq : floerTailJetPow m δ N₁ G = floerTailJetPow m δ N₂ G := by
    unfold floerTailJetPow
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun ab hab => ?_
    have hsub_per : endPeriod N₂ ⊆ endPeriod N₁ := fun y hy => ⟨hy.1, hy.2.1, le_trans hN hy.2.2⟩
    have hdiff_zero : ∀ᵐ y ∂volume.restrict (endPeriod N₁ \ endPeriod N₂), G i ab y = 0 := by
      have hNa : N₁ < a := lt_of_le_of_lt hN hN₂a
      have hS₁ : IsOpen {y : PlaneCoord | N₁ < y 1 ∧ y 1 < a} :=
        (isOpen_lt continuous_const (EuclideanSpace.proj (1 : Fin 2)).continuous).inter
          (isOpen_lt (EuclideanSpace.proj (1 : Fin 2)).continuous continuous_const)
      have hf1 : (fun y => f y i) =ᵐ[volume.restrict {y | N₁ < y 1 ∧ y 1 < a}] fun _ => 0 := by
        rw [Filter.EventuallyEq, ae_restrict_iff' hS₁.measurableSet]
        filter_upwards [hf0] with y hy hyS
        exact congrFun (hy hyS.2) i
      have hG1 : ∀ᵐ y ∂volume.restrict {y | N₁ < y 1 ∧ y 1 < a}, G i ab y = 0 :=
        word_unique'' hS₁ _
          (chartWeakDerivWord_congr_left' hS₁ _ hf1
            (chartWeakDerivMulti_mono_set' hS₁ (fun y hy => hy.1) ab (hG i ab hab).1))
          (chartWeakDerivWord_zero' _ _)
      have hG1' : ∀ᵐ y : PlaneCoord, N₁ < y 1 ∧ y 1 < a → G i ab y = 0 :=
        (ae_restrict_iff' hS₁.measurableSet).mp hG1
      have hneN₁ : ∀ᵐ y : PlaneCoord, y 1 ≠ N₁ := by
        change volume {y : PlaneCoord | ¬ y 1 ≠ N₁} = 0
        simp only [not_not]
        exact volume_slice1_eq_zero N₁
      have hmeas_per : ∀ N : ℝ, MeasurableSet (endPeriod N) := fun N =>
        (isClosed_le continuous_const (EuclideanSpace.proj (0 : Fin 2)).continuous).measurableSet.inter
          ((isOpen_lt (EuclideanSpace.proj (0 : Fin 2)).continuous continuous_const).measurableSet.inter
            (isClosed_le continuous_const (EuclideanSpace.proj (1 : Fin 2)).continuous).measurableSet)
      filter_upwards [ae_restrict_mem ((hmeas_per N₁).diff (hmeas_per N₂)),
        ae_restrict_of_ae hG1', ae_restrict_of_ae hneN₁] with y hy hG1y hyN₁
      have hltN₂ : y 1 < N₂ := by
        by_contra hge
        push_neg at hge
        exact hy.2 ⟨hy.1.1, hy.1.2.1, hge⟩
      exact hG1y ⟨lt_of_le_of_ne hy.1.2.2 hyN₁.symm, lt_trans hltN₂ hN₂a⟩
    have hmeas_per : ∀ N : ℝ, MeasurableSet (endPeriod N) := fun N =>
      (isClosed_le continuous_const (EuclideanSpace.proj (0 : Fin 2)).continuous).measurableSet.inter
        ((isOpen_lt (EuclideanSpace.proj (0 : Fin 2)).continuous continuous_const).measurableSet.inter
          (isClosed_le continuous_const (EuclideanSpace.proj (1 : Fin 2)).continuous).measurableSet)
    have hunion : endPeriod N₁ = endPeriod N₂ ∪ (endPeriod N₁ \ endPeriod N₂) :=
      (Set.union_diff_cancel hsub_per).symm
    rw [hunion, lintegral_union ((hmeas_per N₁).diff (hmeas_per N₂)) disjoint_sdiff_self_right]
    have hz : (∫⁻ y in endPeriod N₁ \ endPeriod N₂,
        ENNReal.ofReal (G i ab y ^ 2 * Real.exp (2 * δ * y 1))) = 0 := by
      refine lintegral_eq_zero_iff' ?_ |>.mpr ?_
      · exact ENNReal.measurable_ofReal.comp_aemeasurable
          ((((hG i ab hab).2.2.mono_measure
            ((Measure.restrict_mono Set.diff_subset le_rfl).trans
              (restrict_endPeriod_le_endStrip' N₁))).aemeasurable.pow_const 2).mul
            (Real.continuous_exp.comp
              (continuous_const.mul (EuclideanSpace.proj (1 : Fin 2)).continuous)).measurable.aemeasurable)
      · filter_upwards [hdiff_zero] with y hy
        simp [hy]
    rw [hz, add_zero]
  refine ⟨⟨G, hG₂, hpow_eq ▸ hfin⟩, ?_⟩
  rw [floerTailNorm_eq_jet' hG, floerTailNorm_eq_jet' hG₂, hpow_eq]

end TailAndSobolevHelpers

/-! ### 2. Open Mapping Theorem bound for `AntiLinearForm` -/

section AntiLinearBound

private theorem exists_periodic_ae_eq {α : Type*} (v : PlaneCoord → α) (hv : IsPeriodicAE v) :
    ∃ v' : PlaneCoord → α, Function.Periodic v' (planeDir 0) ∧ AEEqOnPlane v v' := by
  let v' : PlaneCoord → α := fun y => v !₂[Int.fract (y 0), y 1]
  have hper : Function.Periodic v' (planeDir 0) := by
    intro y
    change v !₂[Int.fract ((y + planeDir 0) 0), (y + planeDir 0) 1] = v !₂[Int.fract (y 0), y 1]
    have h0 : (y + planeDir 0) 0 = y 0 + 1 := by simp [planeDir]
    have h1 : (y + planeDir 0) 1 = y 1 := by simp [planeDir]
    rw [h0, h1, Int.fract_add_one]
  have hshift : ∀ n : ℤ, ∀ᵐ y : PlaneCoord, v (y + (n : ℝ) • planeDir 0) = v y := by
    intro n
    induction n using Int.induction_on with
    | hz => simp
    | hp k ih =>
      have h1 : ∀ᵐ y : PlaneCoord, v ((y + ((k : ℤ) : ℝ) • planeDir 0) + planeDir 0) =
          v (y + ((k : ℤ) : ℝ) • planeDir 0) :=
        (measurePreserving_add_right volume (((k : ℤ) : ℝ) • planeDir 0)).quasiMeasurePreserving.ae hv
      filter_upwards [ih, h1] with y hy1 hy2
      have hadd : y + (((k : ℤ) + 1 : ℤ) : ℝ) • planeDir 0 = (y + ((k : ℤ) : ℝ) • planeDir 0) + planeDir 0 := by
        push_cast; rw [add_smul, one_smul, add_assoc]
      rw [hadd, hy2, hy1]
    | hn k ih =>
      have h1 : ∀ᵐ y : PlaneCoord, v ((y - ((k : ℝ) + 1) • planeDir 0) + planeDir 0) =
          v (y - ((k : ℝ) + 1) • planeDir 0) :=
        (measurePreserving_add_right volume (-(((k : ℝ) + 1) • planeDir 0))).quasiMeasurePreserving.ae hv
      filter_upwards [ih, h1] with y hy1 hy2
      have hsub1 : (y - ((k : ℝ) + 1) • planeDir 0) + planeDir 0 = y + ((-k : ℤ) : ℝ) • planeDir 0 := by
        push_cast; ext i; fin_cases i <;> simp [planeDir] <;> ring
      have hsub2 : y + (((-k : ℤ) - 1 : ℤ) : ℝ) • planeDir 0 = y - ((k : ℝ) + 1) • planeDir 0 := by
        push_cast; ext i; fin_cases i <;> simp [planeDir] <;> ring
      rw [hsub2, ← hy2, hsub1, hy1]
  have hall : ∀ᵐ y : PlaneCoord, ∀ n : ℤ, v (y + (n : ℝ) • planeDir 0) = v y :=
    ae_all_iff.mpr hshift
  refine ⟨v', hper, ?_⟩
  filter_upwards [hall] with y hy
  have hcoord : !₂[Int.fract (y 0), y 1] = y + ((-(⌊y 0⌋ : ℤ) : ℤ) : ℝ) • planeDir 0 := by
    ext i; fin_cases i
    · change !₂[Int.fract (y 0), y 1] 0 = (y + ((-(⌊y 0⌋ : ℤ) : ℤ) : ℝ) • planeDir 0) 0
      have h0 : (!₂[Int.fract (y 0), y 1] : PlaneCoord) 0 = Int.fract (y 0) := rfl
      have hp0 : planeDir 0 0 = 1 := by simp [planeDir]
      rw [h0, Pi.add_apply, Pi.smul_apply, smul_eq_mul, hp0, mul_one, Int.fract]
      push_cast; ring
    · simp [planeDir]
  change v y = v !₂[Int.fract (y 0), y 1]
  rw [hcoord, hy (-(⌊y 0⌋ : ℤ))]

/-- Build a large `FloerNormChoice` with prescribed tube `A` on `b₀`, `c.cut ≤ c_big.cut`,
and `J` constant + `u` inside tube on `y 1 ≥ c_big.cut - 1/2`. -/
private theorem exists_large_choice_with_tube {T : FloerTarget} {p q : FloerEnd T} {k : ℕ} {δ : ℝ}
    (m : FloerModelledDatum T p q k δ) (b₀ : Bool)
    (A : FloerTube (floerOrbitAt p q b₀))
    (c : FloerNormChoice m.stage.includeData.1.raw) :
    ∃ c_big : FloerNormChoice m.stage.includeData.1.raw,
      c.cut ≤ c_big.cut ∧
      c_big.tube b₀ = A ∧
      (∀ s : ℝ, c_big.cut ≤ s → m.stage.path.J s = m.stage.path.plus) ∧
      (∀ s : ℝ, s ≤ -c_big.cut → m.stage.path.J s = m.stage.path.minus) ∧
      (∀ (b : Bool) (y : PlaneCoord), c_big.cut - 1 / 2 ≤ y 1 →
        m.stage.map.outward b y ∈ (c_big.tube b).image (y 0 : FloerTime)) := by
  let X := m.stage.includeData.1.raw
  let tubes : ∀ b : Bool, FloerTube (floerOrbitAt X.p X.q b) := fun b =>
    if h : b = b₀ then h ▸ A else c.tube b
  have h1 := eventually_inTube X.map b₀ (tubes b₀)
  have h2 := eventually_inTube X.map (!b₀) (tubes (!b₀))
  obtain ⟨Rp, hRp⟩ := Filter.eventually_atTop.mp X.path.atPlus
  obtain ⟨Rm, hRm⟩ := Filter.eventually_atBot.mp X.path.atMinus
  obtain ⟨N₀, hN₀_1, hN₀_2⟩ := (h1.and h2).exists
  let N : ℝ := max (max (max c.cut 2) (max Rp (-Rm))) (max N₀ 0) + 1
  have hN0 : 0 ≤ N := by
    dsimp only [N]
    have : (0 : ℝ) ≤ max N₀ 0 := le_max_right _ _
    linarith [le_max_right (max (max c.cut 2) (max Rp (-Rm))) (max N₀ 0)]
  have hN_c : c.cut ≤ N := by
    dsimp only [N]
    have : c.cut ≤ max (max c.cut 2) (max Rp (-Rm)) :=
      (le_max_left _ _).trans (le_max_left _ _)
    linarith [le_max_left (max (max c.cut 2) (max Rp (-Rm))) (max N₀ 0)]
  have hN_in : ∀ (b : Bool) (y : PlaneCoord), N - 1 / 2 ≤ y 1 →
      X.map.outward b y ∈ (tubes b).image (y 0 : FloerTime) := by
    intro b y hy
    have hyN₀ : N₀ ≤ y 1 := by
      dsimp only [N] at hy
      have : N₀ ≤ max N₀ 0 := le_max_left _ _
      linarith [le_max_right (max (max c.cut 2) (max Rp (-Rm))) (max N₀ 0)]
    by_cases hb : b = b₀
    · subst hb; exact hN₀_1 y hyN₀
    · have hbn : b = !b₀ := by cases b <;> cases b₀ <;> simp_all
      subst hbn; exact hN₀_2 y hyN₀
  have hin : ∀ b : Bool, X.map.inTube b (tubes b) N := fun b y hy =>
    hN_in b y ((sub_le_self N (by norm_num)).trans hy)
  let c_big : FloerNormChoice X := IndexAdd.mkNormChoice X N hN0 tubes hin
  refine ⟨c_big, hN_c, ?_, ?_, ?_, hN_in⟩
  · change tubes b₀ = A; simp [tubes]
  · intro s hs
    change N ≤ s at hs
    have : Rp ≤ s := by
      have h1' : Rp ≤ max (max c.cut 2) (max Rp (-Rm)) :=
        (le_max_left _ _).trans (le_max_right _ _)
      have h2' : max (max c.cut 2) (max Rp (-Rm)) ≤ N := by
        dsimp only [N]
        linarith [le_max_left (max (max c.cut 2) (max Rp (-Rm))) (max N₀ 0)]
      exact h1'.trans (h2'.trans hs)
    exact (hRp s this).2
  · intro s hs
    change s ≤ -N at hs
    have : s ≤ Rm := by
      have h1' : -Rm ≤ max (max c.cut 2) (max Rp (-Rm)) :=
        (le_max_right _ _).trans (le_max_right _ _)
      have h2' : max (max c.cut 2) (max Rp (-Rm)) ≤ N := by
        dsimp only [N]
        linarith [le_max_left (max (max c.cut 2) (max Rp (-Rm))) (max N₀ 0)]
      linarith
    exact (hRm s this).2

/-- On a large `FloerNormChoice` where `J` is constant on the ends and `u` lies in the tubes,
`c_big.targetNorm η` is uniformly bounded by a constant multiple of the `∂_s`-component norm. -/
private theorem exists_targetNorm_le_component1 {T : FloerTarget} {p q : FloerEnd T} {k : ℕ} {δ : ℝ}
    (m : FloerModelledDatum T p q k δ) (c_big : FloerNormChoice m.stage.includeData.1.raw)
    (hJp : ∀ s : ℝ, c_big.cut ≤ s → m.stage.path.J s = m.stage.path.plus)
    (hJm : ∀ s : ℝ, s ≤ -c_big.cut → m.stage.path.J s = m.stage.path.minus)
    (hin : ∀ (b : Bool) (y : PlaneCoord), c_big.cut - 1 / 2 ≤ y 1 →
      m.stage.map.outward b y ∈ (c_big.tube b).image (y 0 : FloerTime)) :
    ∃ C_std : ℝ, 0 ≤ C_std ∧ ∀ η : FloerForms m.stage.includeData.1.raw,
      η ∈ c_big.targetCarrier →
      c_big.targetNorm η ≤
        C_std * c_big.alongNorm (k - 1) δ (fun z => η z (planeDir 1)) := by
  let x := m.stage.includeData.1
  obtain ⟨Y_std, _, _, _, mt, hmt⟩ := FloerModels.proved.2.1 x c_big
  obtain ⟨S_std, _, _, sRel, sReal⟩ := (FloerModels.componentSpace c_big).exists_realization
  haveI : CompleteSpace S_std := FloerModels.Carrier.completeSpace sReal
  -- Build the continuous linear projection `proj₁ : Y_std →L[ℝ] S_std`
  have hproj_ex : ∀ y : Y_std, ∃ s : S_std, ∀ η, mt.rel y η → sRel s (fun z => η z (planeDir 1)) := by
    intro y
    obtain ⟨η₀, hη₀⟩ := mt.isRealization.exists_rep y
    have hmem₀ : (fun z => η₀ z (planeDir 1)) ∈ (componentSpace c_big).sub :=
      (mem_targetCarrier_iff.mp (hmt ▸ mt.isRealization.rep_mem _ _ hη₀)).2.2 1
    obtain ⟨s, hs⟩ := sReal.surj _ hmem₀
    refine ⟨s, fun η hη => ?_⟩
    have hmem : (fun z => η z (planeDir 1)) ∈ (componentSpace c_big).sub :=
      (mem_targetCarrier_iff.mp (hmt ▸ mt.isRealization.rep_mem _ _ hη)).2.2 1
    obtain ⟨s', hs'⟩ := sReal.surj _ hmem
    have hsub := mt.isRealization.rel_add _ _ _ _ hη₀ (mt.isRealization.rel_smul (-1) _ _ hη)
    have h0 : c_big.targetNorm (η₀ + (-1 : ℝ) • η) = 0 := by
      have := mt.isRealization.norm_rep _ _ hsub
      rw [neg_one_smul, add_neg_cancel, norm_zero, hmt] at this
      exact this.symm
    have hs_sub := sReal.rel_add _ _ _ _ hs (sReal.rel_smul (-1) _ _ hs')
    have hseq : s + (-1 : ℝ) • s' = 0 := by
      rw [← norm_eq_zero, sReal.norm_rep _ _ hs_sub]
      have hle : (componentSpace c_big).nrm
          ((fun z => η₀ z (planeDir 1)) + (-1 : ℝ) • (fun z => η z (planeDir 1))) ≤
          c_big.targetNorm (η₀ + (-1 : ℝ) • η) :=
        targetNorm_component c_big (η₀ + (-1 : ℝ) • η) 1
      rw [h0] at hle
      exact le_antisymm hle (FloerModels.alongNorm_nonneg _)
    rw [neg_one_smul, ← sub_eq_add_neg, sub_eq_zero] at hseq
    rwa [hseq]
  choose projFun hproj using hproj_ex
  let projLin : Y_std →ₗ[ℝ] S_std :=
    { toFun := projFun
      map_add' := fun u v => by
        obtain ⟨η, hη⟩ := mt.isRealization.exists_rep u
        obtain ⟨θ, hθ⟩ := mt.isRealization.exists_rep v
        exact sReal.unique _ _ _
          (hproj _ _ (mt.isRealization.rel_add _ _ _ _ hη hθ))
          (sReal.rel_add _ _ _ _ (hproj _ _ hη) (hproj _ _ hθ))
      map_smul' := fun r u => by
        obtain ⟨η, hη⟩ := mt.isRealization.exists_rep u
        exact sReal.unique _ _ _
          (hproj _ _ (mt.isRealization.rel_smul r _ _ hη))
          (sReal.rel_smul r _ _ (hproj _ _ hη)) }
  let projCLM : Y_std →L[ℝ] S_std :=
    projLin.mkContinuous 1 fun u => by
      obtain ⟨η, hη⟩ := mt.isRealization.exists_rep u
      rw [one_mul]
      change ‖projFun u‖ ≤ ‖u‖
      rw [sReal.norm_rep _ _ (hproj _ _ hη), mt.isRealization.norm_rep _ _ hη, hmt]
      exact targetNorm_component c_big η 1
  -- Injectivity of `projCLM`
  have hinj : Function.Injective projCLM := by
    rw [injective_iff_map_eq_zero]
    intro y hy
    obtain ⟨η, hη⟩ := mt.isRealization.exists_rep y
    have hη_mem : η ∈ c_big.targetCarrier := hmt ▸ mt.isRealization.rep_mem _ _ hη
    have hs0 : sRel 0 (fun z => η z (planeDir 1)) := by
      have := hproj y η hη
      rwa [show projFun y = 0 from hy] at this
    have hnorm1 : c_big.alongNorm (x.raw.k - 1) x.raw.δ (fun z => η z (planeDir 1)) = 0 := by
      have := sReal.norm_rep _ _ hs0
      rw [norm_zero] at this
      exact this.symm
    have hae1 : ∀ᵐ z : PlaneCoord, η z (planeDir 1) = 0 := by
      have hseq := (Seminorm.alongSeminorm x c_big (x.raw.k - 1)).2.2.2
        (fun _ => fun z => η z (planeDir 1))
        (fun _ => (mem_targetCarrier_iff.mp hη_mem).2.2 1)
        (fun _ => by rw [hnorm1]; positivity)
      filter_upwards [hseq] with z hz
      rw [Metric.tendsto_atTop] at hz
      by_contra hne
      obtain ⟨N, hN⟩ := hz (dist (η z (planeDir 1)) 0) (dist_pos.mpr hne)
      exact lt_irrefl _ (hN N le_rfl)
    have hae0 : ∀ᵐ z : PlaneCoord, η z (planeDir 0) = 0 := by
      filter_upwards [hη_mem.2.1, hae1] with z hanti hz1
      have hrot : planeRot (planeDir 1) = planeDir 0 := by
        ext i; fin_cases i <;> simp [planeRot, planeDir]
      have h := hanti (planeDir 1)
      rw [hrot, hz1, map_zero, neg_zero] at h
      exact h
    have hae_all : ∀ᵐ z : PlaneCoord, η z = 0 := by
      filter_upwards [hae0, hae1] with z hz0 hz1
      ext v
      have hv : v = v 0 • planeDir 0 + v 1 • planeDir 1 := by
        ext i; fin_cases i <;> simp [planeDir]
      rw [hv, map_add, _root_.map_smul, _root_.map_smul, hz0, hz1, smul_zero, smul_zero, add_zero]
      rfl
    have h0rel : mt.rel 0 (0 : FloerForms x.raw) := by
      have := mt.isRealization.rel_smul (0 : ℝ) y η hη
      simpa using this
    have hη_zero_rel : mt.rel 0 η :=
      mt.ae_rep 0 0 η h0rel (hae_all.mono fun z hz => hz.symm) (hmt ▸ hη_mem)
    exact mt.isRealization.unique y 0 η hη hη_zero_rel
  -- Surjectivity of `projCLM`
  have hsurj : Function.Surjective projCLM := by
    intro s
    obtain ⟨v, hv⟩ := sReal.exists_rep s
    have hv_mem : v ∈ (componentSpace c_big).sub := sReal.rep_mem _ _ hv
    obtain ⟨v', hv'_per, hv'_ae⟩ := exists_periodic_ae_eq v hv_mem.1
    have hv'_mem : v' ∈ (componentSpace c_big).sub := by
      have hdiff_zero : c_big.alongNorm (x.raw.k - 1) x.raw.δ (v' - v) = 0 :=
        alongNorm_eq_zero (hv'_ae.mono fun z hz => by simp [hz])
      have hloc : x.raw.IsLocalSobolev (x.raw.k - 1) v' := by
        intro P i
        have hae : (fun z => P.expr v z i) =ᵐ[volume.restrict P.region] fun z => P.expr v' z i :=
          (ae_restrict_of_ae hv'_ae).mono fun z hz => by simp [FloerPatch.expr, hz]
        exact (Impl.SobolevChartCalculus.chartCalculus.1 P.region P.isOpen_region
          (x.raw.k - 1) 2 ⟨by norm_num, by norm_num⟩ _ _ hae (hv_mem.2.1 P i)).1
      have htail : ∀ b, IsFloerTail (x.raw.k - 1) x.raw.δ c_big.cut
          (x.raw.tubeExpr b (c_big.tube b) v') := by
        intro b
        have hae : x.raw.tubeExpr b (c_big.tube b) v =ᵐ[volume.restrict (endStrip c_big.cut)]
            x.raw.tubeExpr b (c_big.tube b) v' := by
          have hmp : MeasurePreserving (reflectAt b) volume volume := by
            cases b
            · have : reflectAt false = refShift 0 := by
                ext z i; fin_cases i <;> simp [reflectAt, refShift, planeDir] <;> ring
              rw [this]; exact refShift_measurePreserving 0
            · exact MeasurePreserving.id volume
          have hae_ref := hmp.quasiMeasurePreserving.ae hv'_ae
          exact (ae_restrict_of_ae hae_ref).mono fun z hz => by
            simp [FloerCylinderInput.tubeExpr, hz]
        exact (floerTailNorm_congr_ae' hae).1.mp (hv_mem.2.2 b)
      exact ⟨Eventually.of_forall hv'_per, hloc, htail⟩
    have h4 : 4 ≤ x.raw.k - 1 := four_le_pred_order x
    have hmk : x.raw.k - 1 ≤ x.raw.k := Nat.sub_le _ _
    let w : FloerAlong x.raw := fun z => -jField x.raw v' z
    have hw_per : Function.Periodic w (planeDir 0) := fun z => by
      simp only [w, jField_periodic x.raw hv'_per z]
    have hw_loc : x.raw.IsLocalSobolev (x.raw.k - 1) w := by
      have hj := jField_local x h4 hmk v' hv'_mem.2.1
      have hsub := ((Seminorm.alongSeminorm x c_big (x.raw.k - 1)).2.2.1 (-1) (jField x.raw v')
        ⟨Eventually.of_forall (jField_periodic x.raw hv'_per), hj, fun b =>
          jField_tail x c_big h4 hmk hJp hJm hin v' hv'_per hv'_mem.2.1 b (hv'_mem.2.2 b)⟩).1
      simpa only [w, neg_one_smul, Pi.neg_apply] using hsub.2.1
    have hw_tail : ∀ b, IsFloerTail (x.raw.k - 1) x.raw.δ c_big.cut
        (x.raw.tubeExpr b (c_big.tube b) w) := by
      have hj := jField_local x h4 hmk v' hv'_mem.2.1
      have hsub := ((Seminorm.alongSeminorm x c_big (x.raw.k - 1)).2.2.1 (-1) (jField x.raw v')
        ⟨Eventually.of_forall (jField_periodic x.raw hv'_per), hj, fun b =>
          jField_tail x c_big h4 hmk hJp hJm hin v' hv'_per hv'_mem.2.1 b (hv'_mem.2.2 b)⟩).1
      simpa only [w, neg_one_smul, Pi.neg_apply] using hsub.2.2
    let η : FloerForms x.raw := antiForm x w
    have hη_one : ∀ z : PlaneCoord, η z (planeDir 1) = v' z := by
      intro z
      rw [antiForm_one]
      simp only [w, jField, map_neg]
      rw [(x.raw.path.J (z 1)).sq (x.raw.liftMap z) (v' z), neg_neg]
    have hη_zero : ∀ z : PlaneCoord, η z (planeDir 0) = w z := fun z => antiForm_zero w z
    have hη_mem : η ∈ c_big.targetCarrier := by
      refine mem_targetCarrier_iff.mpr ⟨Eventually.of_forall (antiForm_periodic hw_per),
        antiForm_antilinear w, fun d => ?_⟩
      fin_cases d
      · show (fun z => η z (planeDir 0)) ∈ (componentSpace c_big).sub
        simp_rw [hη_zero]
        exact ⟨Eventually.of_forall hw_per, hw_loc, hw_tail⟩
      · show (fun z => η z (planeDir 1)) ∈ (componentSpace c_big).sub
        simp_rw [hη_one]
        exact hv'_mem
    obtain ⟨y, hy⟩ := mt.isRealization.surj η (hmt ▸ hη_mem)
    refine ⟨y, ?_⟩
    have hs1 : sRel (projCLM y) v' := by
      have h := hproj y η hy
      simpa only [hη_one] using h
    have hs2 : sRel s v' := by
      obtain ⟨s', hs'⟩ := sReal.surj v' hv'_mem
      have hsub := sReal.rel_add _ _ _ _ hv (sReal.rel_smul (-1) _ _ hs')
      have h0 : s + (-1 : ℝ) • s' = 0 := by
        rw [← norm_eq_zero, sReal.norm_rep _ _ hsub]
        exact alongNorm_eq_zero (hv'_ae.mono fun z hz => by simp [hz])
      rw [neg_one_smul, ← sub_eq_add_neg, sub_eq_zero] at h0
      rwa [h0]
    exact sReal.unique _ _ _ hs1 hs2
  -- Apply the Open Mapping Theorem
  let e : Y_std ≃L[ℝ] S_std :=
    ContinuousLinearEquiv.ofBijective projCLM (LinearMap.ker_eq_bot.mpr hinj)
      (LinearMap.range_eq_top.mpr hsurj)
  refine ⟨‖(e.symm : S_std →L[ℝ] Y_std)‖, norm_nonneg _, fun η hη => ?_⟩
  obtain ⟨y, hy⟩ := mt.isRealization.surj η (hmt ▸ hη)
  have h1 : ‖y‖ ≤ ‖(e.symm : S_std →L[ℝ] Y_std)‖ * ‖projCLM y‖ := by
    have heq : y = (e.symm : S_std →L[ℝ] Y_std) (projCLM y) := (e.symm_apply_apply y).symm
    conv_lhs => rw [heq]
    exact ContinuousLinearMap.le_opNorm (e.symm : S_std →L[ℝ] Y_std) (projCLM y)
  have hproj_eq : projCLM y = projFun y := rfl
  rw [mt.isRealization.norm_rep _ _ hy, hmt, hproj_eq, sReal.norm_rep _ _ (hproj y η hy)] at h1
  exact h1

/-- Uniform `mixedTargetNorm` bound in terms of the single gluing-end `d = 1` tail norm for
forms supported in the neck strip `|z 1 ± L| ≤ 2`. -/
private theorem exists_mixedTargetNorm_le_neckTail {T : FloerTarget} {p q : FloerEnd T}
    {k : ℕ} {δ : ℝ} (m : FloerModelledDatum T p q k δ) (b₀ : Bool)
    (A : FloerTube (floerOrbitAt p q b₀))
    (c : FloerNormChoice m.stage.includeData.1.raw) (htube : c.tube b₀ = A) :
    ∃ C_anti : ℝ, 0 < C_anti ∧ ∃ L_anti : ℝ, ∀ (L : ℝ), L_anti ≤ L →
      ∀ (η : FloerForms m.stage.includeData.1.raw),
        η ∈ mixedTargetCarrier c b₀ →
        (∀ᵐ z : PlaneCoord,
          (if b₀ then z 1 < L - 2 ∨ L + 2 < z 1 else z 1 < -(L + 2) ∨ -(L - 2) < z 1) →
          η z = 0) →
        mixedTargetNorm c b₀ η ≤
          C_anti * floerTailNorm (k - 1) 0 c.cut
            (m.stage.includeData.1.raw.tubeExpr b₀ A (fun z => η z (planeDir 1))) := by
  let X := m.stage.includeData.1.raw
  obtain ⟨c_big, hcut_le, hbig_tube, hJp, hJm, hin⟩ := exists_large_choice_with_tube m b₀ A c
  obtain ⟨C_std, hC_std0, hStd⟩ := exists_targetNorm_le_component1 m c_big hJp hJm hin
  -- Compact bound on all patch regions of `c` and `c_big`
  have hpatch_bd : ∀ (ch : FloerNormChoice X), ∃ M : ℝ, 0 ≤ M ∧
      ∀ (j : Fin ch.m) (z : PlaneCoord), z ∈ (ch.patch j).region → |z 1| ≤ M := by
    intro ch
    have hj : ∀ j : Fin ch.m, ∃ Mj : ℝ, 0 ≤ Mj ∧
        ∀ z ∈ (ch.patch j).region, |z 1| ≤ Mj := by
      intro j
      obtain ⟨Mj, hMj⟩ := (ch.patch j).isCompact_closure.exists_bound_of_continuousOn
        ((EuclideanSpace.proj (1 : Fin 2)).continuous.abs.continuousOn)
      refine ⟨max Mj 0, le_max_right _ _, fun z hz => ?_⟩
      have h := hMj z (subset_closure hz)
      rw [Real.norm_eq_abs, abs_abs] at h
      exact h.trans (le_max_left _ _)
    choose Mj hMj0 hMj using hj
    refine ⟨∑ j : Fin ch.m, Mj j, Finset.sum_nonneg fun j _ => hMj0 j, fun j z hz =>
      (hMj j z hz).trans (Finset.single_le_sum (fun i _ => hMj0 i) (Finset.mem_univ j))⟩
  obtain ⟨M₁, hM₁0, hM₁⟩ := hpatch_bd c
  obtain ⟨M₂, hM₂0, hM₂⟩ := hpatch_bd c_big
  have hδ0 : 0 ≤ δ := le_of_lt m.stage.includeData.1.raw.small.2.1
  let C_anti : ℝ := 1 + C_std * Real.exp (4 * δ)
  let L_anti : ℝ := max (max M₁ M₂) c_big.cut + 5
  refine ⟨C_anti, by positivity, L_anti, fun L hL η hη hsupp => ?_⟩
  dsimp only [L_anti] at hL
  have hL_gt_M₁ : M₁ < L - 2 := by
    have : M₁ ≤ max (max M₁ M₂) c_big.cut := (le_max_left _ _).trans (le_max_left _ _)
    linarith
  have hL_gt_M₂ : M₂ < L - 2 := by
    have : M₂ ≤ max (max M₁ M₂) c_big.cut := (le_max_right _ _).trans (le_max_left _ _)
    linarith
  have hL_gt_cbig : c_big.cut < L - 2 := by
    have : c_big.cut ≤ max (max M₁ M₂) c_big.cut := le_max_right _ _
    linarith
  have hL_gt_c : c.cut < L - 2 := lt_of_le_of_lt hcut_le hL_gt_cbig
  -- Helper: outside `[L - 2, L + 2]` on `b₀`, `η (reflectAt b₀ y) = 0` a.e.
  have hsupp_ref : ∀ᵐ y : PlaneCoord, y 1 < L - 2 ∨ L + 2 < y 1 → η (reflectAt b₀ y) = 0 := by
    cases b₀
    · have hmp := refShift_measurePreserving 0
      have hae := hmp.quasiMeasurePreserving.ae hsupp
      filter_upwards [hae] with y hy hor
      have href : reflectAt false y = refShift 0 y := by
        ext i; fin_cases i <;> simp [reflectAt, refShift, planeDir] <;> ring
      rw [href]
      apply hy
      simp only [Bool.false_eq_true, ↓reduceIte, refShift_one, mul_zero, zero_sub]
      rcases hor with hlt | hgt
      · exact Or.inr (by linarith)
      · exact Or.inl (by linarith)
    · filter_upwards [hsupp] with y hy hor
      simpa only [reflectAt, ↓reduceIte] using hy hor
  -- Helper: on the outer end `!b₀`, `η (reflectAt (!b₀) y) = 0` a.e. on `endStrip N` (for `N ≥ 0`)
  have hsupp_outer : ∀ (N : ℝ), 0 ≤ N →
      ∀ᵐ y ∂volume.restrict (endStrip N), η (reflectAt (!b₀) y) = 0 := by
    intro N hN
    rw [ae_restrict_iff' (Seminorm.isOpen_endStrip' N).measurableSet]
    cases b₀
    · filter_upwards [hsupp] with y hy hyN
      have hy1 : N < y 1 := hyN
      simp only [Bool.not_false, reflectAt, ↓reduceIte]
      apply hy
      simp only [Bool.false_eq_true, ↓reduceIte]
      exact Or.inr (by linarith [c_big.zero_le_cut])
    · have hmp := refShift_measurePreserving 0
      have hae := hmp.quasiMeasurePreserving.ae hsupp
      filter_upwards [hae] with y hy hyN
      have hy1 : N < y 1 := hyN
      have href : reflectAt (!true) y = refShift 0 y := by
        ext i; fin_cases i <;> simp [reflectAt, refShift, planeDir] <;> ring
      rw [href]
      apply hy
      simp only [↓reduceIte, refShift_one, mul_zero, zero_sub]
      exact Or.inl (by linarith [c_big.zero_le_cut])
  -- Helper: on every patch of `c` or `c_big`, `η z = 0` a.e.
  have hpatch_zero : ∀ (ch : FloerNormChoice X) (M : ℝ), M < L - 2 →
      (∀ (j : Fin ch.m) (z : PlaneCoord), z ∈ (ch.patch j).region → |z 1| ≤ M) →
      ∀ (d : Fin 2) (j : Fin ch.m),
        chartSobolevNormVec (ch.patch j).region (k - 1) 2
          ((ch.patch j).expr (fun z => η z (planeDir d))) = 0 := by
    intro ch M hML hM d j
    refine chartSobolevNormVec_zero_of_ae_zero (ch.patch j).isOpen_region (k - 1) ?_
    rw [Filter.EventuallyEq, ae_restrict_iff' (ch.patch j).isOpen_region.measurableSet]
    filter_upwards [hsupp] with z hz hzj
    have habs : |z 1| ≤ M := hM j z hzj
    have hcond : (if b₀ then z 1 < L - 2 ∨ L + 2 < z 1 else z 1 < -(L + 2) ∨ -(L - 2) < z 1) := by
      cases b₀
      · simp only [Bool.false_eq_true, ↓reduceIte]
        exact Or.inr (by linarith [(abs_le.mp habs).1])
      · simp only [↓reduceIte]
        exact Or.inl (by linarith [(abs_le.mp habs).2])
    have h0 := hz hcond
    simp [FloerPatch.expr, h0]
  -- Helper: `tubeExpr b₀ A (η · d)` vanishes a.e. outside `[L - 2, L + 2]`
  have htube_supp : ∀ d : Fin 2, ∀ᵐ y : PlaneCoord, y 1 < L - 2 ∨ L + 2 < y 1 →
      X.tubeExpr b₀ A (fun z => η z (planeDir d)) y = 0 := by
    intro d
    filter_upwards [hsupp_ref] with y hy hor
    simp [FloerCylinderInput.tubeExpr, hy hor]
  -- Outer end tail norm is 0 for any `ch`
  have houter_zero : ∀ (ch : FloerNormChoice X) (d : Fin 2) (δ' : ℝ),
      IsFloerTail (k - 1) δ' ch.cut
        (X.tubeExpr (!b₀) (ch.tube (!b₀)) (fun z => η z (planeDir d))) ∧
      floerTailNorm (k - 1) δ' ch.cut
        (X.tubeExpr (!b₀) (ch.tube (!b₀)) (fun z => η z (planeDir d))) = 0 := by
    intro ch d δ'
    refine floerTailNorm_zero_of_ae_zero' ?_
    filter_upwards [hsupp_outer ch.cut ch.zero_le_cut] with y hy
    simp [FloerCylinderInput.tubeExpr, hy]
  -- Show `η ∈ c_big.targetCarrier`
  have hη_big : η ∈ c_big.targetCarrier := by
    refine ⟨hη.1, hη.2.1, fun d => ⟨(hη.2.2 d).1, fun b => ?_⟩⟩
    rcases eq_or_ne b b₀ with rfl | hb
    · rw [hbig_tube]
      have h0 := (hη.2.2 d).2 b
      simp only [mixedEndWeight, ↓reduceIte] at h0
      rw [htube] at h0
      have hcut_eq := floerTailNorm_cut_eq_of_supp hcut_le hL_gt_cbig
        ((htube_supp d).mono fun y hy hlt => hy (Or.inl hlt)) h0
      exact (floerTailNorm_zero_vs_delta hδ0 hL_gt_cbig (by linarith) (htube_supp d)).1.mp hcut_eq.1
    · have hbn : b = !b₀ := by cases b <;> cases b₀ <;> simp_all
      subst hbn
      exact (houter_zero c_big d δ).1
  -- Evaluate `c_big.alongNorm (k - 1) δ (η · d)` = `floerTailNorm (k - 1) δ c_big.cut (tubeExpr b₀ A (η · d))`
  have hbig_along : ∀ d : Fin 2,
      c_big.alongNorm (k - 1) δ (fun z => η z (planeDir d)) =
        floerTailNorm (k - 1) δ c_big.cut (X.tubeExpr b₀ A (fun z => η z (planeDir d))) := by
    intro d
    unfold FloerNormChoice.alongNorm
    have hp : (∑ j : Fin c_big.m, chartSobolevNormVec (c_big.patch j).region (k - 1) 2
        ((c_big.patch j).expr (fun z => η z (planeDir d)))) = 0 :=
      Finset.sum_eq_zero fun j _ => hpatch_zero c_big M₂ hL_gt_M₂ hM₂ d j
    rw [hp, zero_add]
    have hsum : (∑ b : Bool, floerTailNorm (k - 1) δ c_big.cut
        (X.tubeExpr b (c_big.tube b) (fun z => η z (planeDir d)))) =
        floerTailNorm (k - 1) δ c_big.cut
          (X.tubeExpr b₀ (c_big.tube b₀) (fun z => η z (planeDir d))) +
        floerTailNorm (k - 1) δ c_big.cut
          (X.tubeExpr (!b₀) (c_big.tube (!b₀)) (fun z => η z (planeDir d))) := by
      rw [Fintype.sum_bool]
      cases b₀
      · exact add_comm _ _
      · rfl
    rw [hsum, hbig_tube, (houter_zero c_big d δ).2, add_zero]
  -- Evaluate `mixedAlongNorm c (k - 1) δ b₀ (η · d)` = `floerTailNorm (k - 1) 0 c.cut (tubeExpr b₀ A (η · d))`
  have hmix_along : ∀ d : Fin 2,
      mixedAlongNorm c (k - 1) δ b₀ (fun z => η z (planeDir d)) =
        floerTailNorm (k - 1) 0 c.cut (X.tubeExpr b₀ A (fun z => η z (planeDir d))) := by
    intro d
    unfold mixedAlongNorm
    have hp : (∑ j : Fin c.m, chartSobolevNormVec (c.patch j).region (k - 1) 2
        ((c.patch j).expr (fun z => η z (planeDir d)))) = 0 :=
      Finset.sum_eq_zero fun j _ => hpatch_zero c M₁ hL_gt_M₁ hM₁ d j
    rw [hp, zero_add]
    have hsum : (∑ b : Bool, floerTailNorm (k - 1) (mixedEndWeight δ b₀ b) c.cut
        (X.tubeExpr b (c.tube b) (fun z => η z (planeDir d)))) =
        floerTailNorm (k - 1) (mixedEndWeight δ b₀ b₀) c.cut
          (X.tubeExpr b₀ (c.tube b₀) (fun z => η z (planeDir d))) +
        floerTailNorm (k - 1) (mixedEndWeight δ b₀ (!b₀)) c.cut
          (X.tubeExpr (!b₀) (c.tube (!b₀)) (fun z => η z (planeDir d))) := by
      rw [Fintype.sum_bool]
      cases b₀
      · exact add_comm _ _
      · rfl
    rw [hsum, htube]
    simp only [mixedEndWeight, ↓reduceIte, Bool.not_eq_self]
    rw [(houter_zero c d δ).2, add_zero]
  -- Compare `d = 0` and `d = 1` via `hStd` and `floerTailNorm_zero_vs_delta`
  have hstd_apply := hStd η hη_big
  unfold FloerNormChoice.targetNorm at hstd_apply
  rw [Fin.sum_univ_two] at hstd_apply
  change c_big.alongNorm (k - 1) δ (fun z => η z (planeDir 0)) +
      c_big.alongNorm (k - 1) δ (fun z => η z (planeDir 1)) ≤
      C_std * c_big.alongNorm (k - 1) δ (fun z => η z (planeDir 1)) at hstd_apply
  rw [hbig_along 0, hbig_along 1] at hstd_apply
  have h0_cut : floerTailNorm (k - 1) 0 c.cut (X.tubeExpr b₀ A (fun z => η z (planeDir 0))) =
      floerTailNorm (k - 1) 0 c_big.cut (X.tubeExpr b₀ A (fun z => η z (planeDir 0))) := by
    have h0 := (hη.2.2 0).2 b₀
    simp only [mixedEndWeight, ↓reduceIte] at h0
    rw [htube] at h0
    exact (floerTailNorm_cut_eq_of_supp hcut_le hL_gt_cbig
      ((htube_supp 0).mono fun y hy hlt => hy (Or.inl hlt)) h0).2
  have h1_cut : floerTailNorm (k - 1) 0 c.cut (X.tubeExpr b₀ A (fun z => η z (planeDir 1))) =
      floerTailNorm (k - 1) 0 c_big.cut (X.tubeExpr b₀ A (fun z => η z (planeDir 1))) := by
    have h1 := (hη.2.2 1).2 b₀
    simp only [mixedEndWeight, ↓reduceIte] at h1
    rw [htube] at h1
    exact (floerTailNorm_cut_eq_of_supp hcut_le hL_gt_cbig
      ((htube_supp 1).mono fun y hy hlt => hy (Or.inl hlt)) h1).2
  have h0_vs := floerTailNorm_zero_vs_delta (m := k - 1) hδ0 hL_gt_cbig (by linarith) (htube_supp 0)
  have h1_vs := floerTailNorm_zero_vs_delta (m := k - 1) hδ0 hL_gt_cbig (by linarith) (htube_supp 1)
  have h0_le : Real.exp (δ * (L - 2)) *
      floerTailNorm (k - 1) 0 c_big.cut (X.tubeExpr b₀ A (fun z => η z (planeDir 0))) ≤
      C_std * Real.exp (δ * (L + 2)) *
      floerTailNorm (k - 1) 0 c_big.cut (X.tubeExpr b₀ A (fun z => η z (planeDir 1))) := by
    calc Real.exp (δ * (L - 2)) *
          floerTailNorm (k - 1) 0 c_big.cut (X.tubeExpr b₀ A (fun z => η z (planeDir 0)))
        ≤ floerTailNorm (k - 1) δ c_big.cut (X.tubeExpr b₀ A (fun z => η z (planeDir 0))) :=
          h0_vs.2.1
      _ ≤ floerTailNorm (k - 1) δ c_big.cut (X.tubeExpr b₀ A (fun z => η z (planeDir 0))) +
          floerTailNorm (k - 1) δ c_big.cut (X.tubeExpr b₀ A (fun z => η z (planeDir 1))) :=
          le_add_of_nonneg_right ENNReal.toReal_nonneg
      _ ≤ C_std * floerTailNorm (k - 1) δ c_big.cut (X.tubeExpr b₀ A (fun z => η z (planeDir 1))) :=
          hstd_apply
      _ ≤ C_std * (Real.exp (δ * (L + 2)) *
          floerTailNorm (k - 1) 0 c_big.cut (X.tubeExpr b₀ A (fun z => η z (planeDir 1)))) :=
          mul_le_mul_of_nonneg_left h1_vs.2.2 hC_std0
      _ = C_std * Real.exp (δ * (L + 2)) *
          floerTailNorm (k - 1) 0 c_big.cut (X.tubeExpr b₀ A (fun z => η z (planeDir 1))) := by
          ring
  have h0_bound : floerTailNorm (k - 1) 0 c.cut (X.tubeExpr b₀ A (fun z => η z (planeDir 0))) ≤
      C_std * Real.exp (4 * δ) *
        floerTailNorm (k - 1) 0 c.cut (X.tubeExpr b₀ A (fun z => η z (planeDir 1))) := by
    rw [h0_cut, h1_cut]
    have hpos : 0 < Real.exp (δ * (L - 2)) := Real.exp_pos _
    have hexp_eq : Real.exp (δ * (L + 2)) = Real.exp (δ * (L - 2)) * Real.exp (4 * δ) := by
      rw [← Real.exp_add]; congr 1; ring
    rw [hexp_eq] at h0_le
    nlinarith
  unfold mixedTargetNorm
  rw [Fin.sum_univ_two]
  change mixedAlongNorm c (k - 1) δ b₀ (fun z => η z (planeDir 0)) +
      mixedAlongNorm c (k - 1) δ b₀ (fun z => η z (planeDir 1)) ≤
      C_anti * floerTailNorm (k - 1) 0 c.cut (X.tubeExpr b₀ A (fun z => η z (planeDir 1)))
  rw [hmix_along 0, hmix_along 1]
  dsimp only [C_anti]
  linarith

end AntiLinearBound

/-! ### 3. Pullback of weak derivatives on open rectangles & neck Sobolev bound -/

section NeckSobolevBound

private theorem locallyIntegrableOn_continuous_mul'' {U : Set PlaneCoord}
    {a f : PlaneCoord → ℝ} (ha : Continuous a) (hf : LocallyIntegrableOn f U volume) :
    LocallyIntegrableOn (fun y => a y * f y) U volume := by
  intro x hx
  obtain ⟨s, hs, hint⟩ := hf x hx
  let t : Set PlaneCoord := {y | ‖a y‖ ≤ ‖a x‖ + 1}
  have ht : t ∈ 𝓝 x :=
    ha.norm.continuousAt.preimage_mem_nhds (Iic_mem_nhds (by linarith : ‖a x‖ < ‖a x‖ + 1))
  refine ⟨s ∩ t, Filter.inter_mem hs (nhdsWithin_le_nhds ht), ?_⟩
  have hmeas : MeasurableSet t := (isClosed_le ha.norm continuous_const).measurableSet
  have hbdd : ∀ᵐ y ∂volume.restrict (s ∩ t), ‖a y‖ ≤ ‖a x‖ + 1 :=
    ae_mono (Measure.restrict_mono inter_subset_right le_rfl)
      ((ae_restrict_mem hmeas).mono fun y hy => hy)
  exact (hint.mono_set inter_subset_left).bdd_mul' ha.aestronglyMeasurable hbdd

private theorem fderiv_refShift' (g : ℝ) (φ : PlaneCoord → ℝ) (y : PlaneCoord) (d : Fin 2) :
    fderiv ℝ (fun x => φ (refShift g x)) y (planeDir d) =
      (if d = 0 then (1 : ℝ) else -1) * fderiv ℝ φ (refShift g y) (planeDir d) := by
  let L : PlaneCoord →L[ℝ] PlaneCoord :=
    (EuclideanSpace.proj (0 : Fin 2)).smulRight (planeDir 0) -
      (EuclideanSpace.proj (1 : Fin 2)).smulRight (planeDir 1)
  have hhas : ∀ z, HasFDerivAt (refShift g) L z := fun z => by
    have heq : refShift g = fun w => L w + !₂[0, 2 * g] := by
      ext w i; fin_cases i
      · simp [refShift, L, planeDir]
      · simp [refShift, L, planeDir]; ring
    rw [heq]
    exact L.hasFDerivAt.add_const _
  have hLd : L (planeDir d) = (if d = 0 then (1 : ℝ) else -1) • planeDir d := by
    fin_cases d <;> (ext i; fin_cases i <;> simp [L, planeDir])
  by_cases hdiff : DifferentiableAt ℝ φ (refShift g y)
  · have hcomp := hdiff.hasFDerivAt.comp y (hhas y)
    change fderiv ℝ (φ ∘ refShift g) y (planeDir d) = _
    rw [hcomp.fderiv, ContinuousLinearMap.comp_apply, hLd, _root_.map_smul, smul_eq_mul]
  · have hnd : ¬ DifferentiableAt ℝ (fun x => φ (refShift g x)) y := by
      intro h
      apply hdiff
      have h' : DifferentiableAt ℝ (fun x => φ (refShift g x)) (refShift g (refShift g y)) := by
        simpa only [refShift_invol] using h
      have hcomp := h'.comp (refShift g y) (hhas (refShift g y)).differentiableAt
      have heq' : (fun x => φ (refShift g x)) ∘ refShift g = φ :=
        funext fun x => by simp [refShift_invol]
      rwa [heq'] at hcomp
    rw [fderiv_zero_of_not_differentiableAt hdiff, fderiv_zero_of_not_differentiableAt hnd]
    simp

private theorem chartWeakDeriv_refShift' {U : Set PlaneCoord} (hU : IsOpen U) (g : ℝ) (d : Fin 2)
    {f h : PlaneCoord → ℝ} (hfh : chartWeakDeriv (refShift g '' U) (planeDir d) f h) :
    chartWeakDeriv U (planeDir d) (fun y => f (refShift g y))
      (fun y => (if d = 0 then (1 : ℝ) else -1) * h (refShift g y)) := by
  have hmp := refShift_measurePreserving g
  have hme := refShift_measurableEmbedding g
  have hloc : ∀ {p : PlaneCoord → ℝ}, LocallyIntegrableOn p (refShift g '' U) volume →
      LocallyIntegrableOn (fun y => p (refShift g y)) U volume := by
    intro p hp x hx
    obtain ⟨s, hs, hint⟩ := hp (refShift g x) ⟨x, hx, rfl⟩
    refine ⟨refShift g ⁻¹' s, ?_, (hmp.integrableOn_comp_preimage hme).mpr hint⟩
    exact (refShiftIso g).continuous.continuousWithinAt.tendsto_nhdsWithin (mapsTo_image _ U) hs
  refine ⟨hloc hfh.1, locallyIntegrableOn_continuous_mul'' continuous_const (hloc hfh.2.1),
    fun φ hφ => ?_⟩
  let ψ : PlaneCoord → ℝ := fun x => φ (refShift g x)
  have hψ : IsChartTestFunction (refShift g '' U) ψ := by
    let L : PlaneCoord →L[ℝ] PlaneCoord :=
      (EuclideanSpace.proj (0 : Fin 2)).smulRight (planeDir 0) -
        (EuclideanSpace.proj (1 : Fin 2)).smulRight (planeDir 1)
    have hcd : ContDiff ℝ ∞ (refShift g) := by
      have heq : refShift g = fun z => L z + !₂[0, 2 * g] := by
        ext z i; fin_cases i
        · simp [refShift, L, planeDir]
        · simp [refShift, L, planeDir]; ring
      rw [heq]; exact L.contDiff.add contDiff_const
    refine ⟨fun m => (hφ.1 m).comp (hcd.of_le (mod_cast le_top)),
      hφ.2.1.comp_homeomorph (refShiftIso g).toHomeomorph, fun x hx => ?_⟩
    have hts : tsupport ψ = (refShiftIso g).toHomeomorph ⁻¹' tsupport φ := by
      simp only [tsupport, Homeomorph.preimage_closure]; rfl
    rw [hts] at hx
    exact ⟨refShift g x, hφ.2.2 hx, refShift_invol g x⟩
  have hstep := hfh.2.2 ψ hψ
  have hpre : refShift g ⁻¹' (refShift g '' U) = U :=
    Set.preimage_image_eq U (refShiftIso g).injective
  have h1 : (∫ x in refShift g '' U, f x * fderiv ℝ ψ x (planeDir d)) =
      ∫ y in U, f (refShift g y) *
        ((if d = 0 then (1 : ℝ) else -1) * fderiv ℝ φ y (planeDir d)) := by
    rw [← hmp.setIntegral_preimage_emb hme (fun x => f x * fderiv ℝ ψ x (planeDir d)) (refShift g '' U),
      hpre]
    refine setIntegral_congr_fun hU.measurableSet fun y _ => ?_
    dsimp only [ψ]
    rw [fderiv_refShift' g φ (refShift g y) d, refShift_invol]
  have h2 : (∫ x in refShift g '' U, h x * ψ x) = ∫ y in U, h (refShift g y) * φ y := by
    rw [← hmp.setIntegral_preimage_emb hme (fun x => h x * ψ x) (refShift g '' U), hpre]
    refine setIntegral_congr_fun hU.measurableSet fun y _ => ?_
    simp only [ψ, refShift_invol]
  rw [h1, h2] at hstep
  have hsign : (if d = 0 then (1 : ℝ) else -1) * (if d = 0 then (1 : ℝ) else -1) = (1 : ℝ) := by
    fin_cases d <;> norm_num
  have h3 : (∫ y in U, f (refShift g y) *
      ((if d = 0 then (1 : ℝ) else -1) * fderiv ℝ φ y (planeDir d))) =
      (if d = 0 then (1 : ℝ) else -1) * ∫ y in U, f (refShift g y) * fderiv ℝ φ y (planeDir d) := by
    rw [← integral_mul_left]
    refine setIntegral_congr_fun hU.measurableSet fun y _ => by ring
  have h4 : (∫ y in U, ((if d = 0 then (1 : ℝ) else -1) * h (refShift g y)) * φ y) =
      (if d = 0 then (1 : ℝ) else -1) * ∫ y in U, h (refShift g y) * φ y := by
    rw [← integral_mul_left]
    refine setIntegral_congr_fun hU.measurableSet fun y _ => by ring
  rw [h3] at hstep
  rw [h4]
  have hmul := congrArg (fun t => (if d = 0 then (1 : ℝ) else -1) * t) hstep
  dsimp only at hmul
  rw [← mul_assoc, hsign, one_mul] at hmul
  linarith

private theorem chartWeakDerivMulti_refShift' {U : Set PlaneCoord} (hU : IsOpen U) (g : ℝ)
    (ab : ℕ × ℕ) {f h : PlaneCoord → ℝ}
    (hfh : chartWeakDerivMulti (refShift g '' U) ab f h) :
    chartWeakDerivMulti U ab (fun y => f (refShift g y))
      (fun y => (-1 : ℝ) ^ ab.2 * h (refShift g y)) := by
  have hmp := refShift_measurePreserving g
  have hme := refShift_measurableEmbedding g
  have hpre : refShift g ⁻¹' (refShift g '' U) = U :=
    Set.preimage_image_eq U (refShiftIso g).injective
  rcases ab with ⟨a, b⟩
  induction a generalizing h with
  | zero =>
    induction b generalizing h with
    | zero =>
      have hres : MeasurePreserving (refShift g) (volume.restrict U)
          (volume.restrict (refShift g '' U)) := by
        have := hmp.restrict_preimage_emb hme (refShift g '' U)
        rwa [hpre] at this
      filter_upwards [hres.quasiMeasurePreserving.ae hfh] with y hy
      simp only [pow_zero, one_mul, hy]
    | succ b ih =>
      obtain ⟨h', hh', hd⟩ := hfh
      refine ⟨fun y => (-1 : ℝ) ^ b * h' (refShift g y), ih hh', ?_⟩
      have hstep := Seminorm.weakDeriv_smul ((-1 : ℝ) ^ b) (chartWeakDeriv_refShift' hU g 1 hd)
      refine weakDeriv_congr_both' hU EventuallyEq.rfl (Eventually.of_forall fun y => ?_) hstep
      simp only [Fin.reduceEq, ↓reduceIte, pow_succ]
      ring
  | succ a ih =>
    obtain ⟨h', hh', hd⟩ := hfh
    refine ⟨fun y => (-1 : ℝ) ^ b * h' (refShift g y), ih hh', ?_⟩
    have hstep := Seminorm.weakDeriv_smul ((-1 : ℝ) ^ b) (chartWeakDeriv_refShift' hU g 0 hd)
    refine weakDeriv_congr_both' hU EventuallyEq.rfl (Eventually.of_forall fun y => ?_) hstep
    simp only [↓reduceIte, one_mul]

private theorem chartWeakDeriv_shift' {U : Set PlaneCoord} (hU : IsOpen U) (c : PlaneCoord)
    (v : PlaneCoord) {f h : PlaneCoord → ℝ}
    (hfh : chartWeakDeriv ((fun y => y + c) '' U) v f h) :
    chartWeakDeriv U v (fun y => f (y + c)) (fun y => h (y + c)) := by
  have hmp : MeasurePreserving (fun y : PlaneCoord => y + c) volume volume :=
    measurePreserving_add_right volume c
  have hme : MeasurableEmbedding (fun y : PlaneCoord => y + c) :=
    (Homeomorph.addRight c).measurableEmbedding
  have hpre : (fun y : PlaneCoord => y + c) ⁻¹' ((fun y => y + c) '' U) = U :=
    Set.preimage_image_eq U (add_left_injective c)
  have hloc : ∀ {p : PlaneCoord → ℝ}, LocallyIntegrableOn p ((fun y => y + c) '' U) volume →
      LocallyIntegrableOn (fun y => p (y + c)) U volume := by
    intro p hp x hx
    obtain ⟨s, hs, hint⟩ := hp (x + c) ⟨x, hx, rfl⟩
    refine ⟨(fun y => y + c) ⁻¹' s, ?_, (hmp.integrableOn_comp_preimage hme).mpr hint⟩
    exact (continuous_id.add continuous_const).continuousWithinAt.tendsto_nhdsWithin
      (mapsTo_image _ U) hs
  refine ⟨hloc hfh.1, hloc hfh.2.1, fun φ hφ => ?_⟩
  let ψ : PlaneCoord → ℝ := fun x => φ (x - c)
  have hψ : IsChartTestFunction ((fun y => y + c) '' U) ψ := by
    refine ⟨fun m => (hφ.1 m).comp (contDiff_id.sub contDiff_const),
      hφ.2.1.comp_homeomorph (Homeomorph.subRight c), fun x hx => ?_⟩
    have hts : tsupport ψ = (Homeomorph.subRight c) ⁻¹' tsupport φ := by
      simp only [tsupport, Homeomorph.preimage_closure]; rfl
    rw [hts] at hx
    exact ⟨x - c, hφ.2.2 hx, sub_add_cancel x c⟩
  have hstep := hfh.2.2 ψ hψ
  have h1 : (∫ x in (fun y => y + c) '' U, f x * fderiv ℝ ψ x v) =
      ∫ y in U, f (y + c) * fderiv ℝ φ y v := by
    rw [← hmp.setIntegral_preimage_emb hme (fun x => f x * fderiv ℝ ψ x v)
      ((fun y => y + c) '' U), hpre]
    refine setIntegral_congr_fun hU.measurableSet fun y _ => ?_
    congr 1
    have hfd : fderiv ℝ ψ (y + c) = fderiv ℝ φ y := by
      change fderiv ℝ (fun x => φ (x + (-c))) (y + c) = fderiv ℝ φ y
      rw [fderiv_comp_add_right (-c), add_neg_cancel_right]
    rw [hfd]
  have h2 : (∫ x in (fun y => y + c) '' U, h x * ψ x) = ∫ y in U, h (y + c) * φ y := by
    rw [← hmp.setIntegral_preimage_emb hme (fun x => h x * ψ x) ((fun y => y + c) '' U), hpre]
    refine setIntegral_congr_fun hU.measurableSet fun y _ => ?_
    simp only [ψ, add_sub_cancel_right]
  rw [h1, h2] at hstep
  exact hstep

private theorem chartWeakDerivMulti_shift' {U : Set PlaneCoord} (hU : IsOpen U) (c : PlaneCoord)
    (ab : ℕ × ℕ) {f h : PlaneCoord → ℝ}
    (hfh : chartWeakDerivMulti ((fun y => y + c) '' U) ab f h) :
    chartWeakDerivMulti U ab (fun y => f (y + c)) (fun y => h (y + c)) := by
  have hmp : MeasurePreserving (fun y : PlaneCoord => y + c) volume volume :=
    measurePreserving_add_right volume c
  have hme : MeasurableEmbedding (fun y : PlaneCoord => y + c) :=
    (Homeomorph.addRight c).measurableEmbedding
  have hpre : (fun y : PlaneCoord => y + c) ⁻¹' ((fun y => y + c) '' U) = U :=
    Set.preimage_image_eq U (add_left_injective c)
  unfold chartWeakDerivMulti at hfh ⊢
  generalize chartDirectionWord ab = w at hfh ⊢
  induction w generalizing h with
  | nil =>
    have hres : MeasurePreserving (fun y : PlaneCoord => y + c) (volume.restrict U)
        (volume.restrict ((fun y => y + c) '' U)) := by
      have := hmp.restrict_preimage_emb hme ((fun y => y + c) '' U)
      rwa [hpre] at this
    exact hres.quasiMeasurePreserving.ae hfh
  | cons v w ih =>
    obtain ⟨h', hh', hd⟩ := hfh
    exact ⟨fun y => h' (y + c), ih hh', chartWeakDeriv_shift' hU c v hd⟩

/-- Universal derivative bound for `floerStep` and `1 - floerStep`. -/
private theorem exists_floerStep_deriv_bound (m : ℕ) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ r ≤ m, ∀ s : ℝ,
      |iteratedDeriv r floerStep s| ≤ B ∧ |iteratedDeriv r (fun t => 1 - floerStep t) s| ≤ B := by
  have hcd : ContDiff ℝ ∞ floerStep := by
    unfold floerStep
    exact Real.smoothTransition.contDiff.comp ((contDiff_id.add contDiff_const).div_const 2)
  have hbd : ∀ r : ℕ, ∃ C : ℝ, 0 ≤ C ∧ ∀ s : ℝ, |iteratedDeriv r floerStep s| ≤ C := by
    intro r
    have hcont : Continuous (iteratedDeriv r floerStep) := by
      have hcd_r : ContDiff ℝ ∞ (iteratedDeriv r floerStep) := by
        induction r with
        | zero => simpa using hcd
        | succ r ih =>
          rw [iteratedDeriv_succ, contDiff_infty]
          intro n
          have h1 : ContDiff ℝ ((n : ℕ∞) + 1) (iteratedDeriv r floerStep) := by
            simpa only [Nat.cast_succ] using contDiff_infty.mp ih (n + 1)
          exact (contDiff_succ_iff_deriv.mp h1).2.2
      exact hcd_r.continuous
    obtain ⟨C, hC⟩ := (isCompact_Icc : IsCompact (Set.Icc (-1 : ℝ) 1)).exists_bound_of_continuousOn
      hcont.continuousOn
    refine ⟨max (max C 0) 1, le_trans zero_le_one (le_max_right _ _), fun s => ?_⟩
    by_cases hs : s ∈ Set.Icc (-1 : ℝ) 1
    · have h := hC s hs
      rw [Real.norm_eq_abs] at h
      exact h.trans ((le_max_left C 0).trans (le_max_left _ 1))
    · cases r with
      | zero =>
        rw [iteratedDeriv_zero]
        unfold floerStep
        rw [abs_of_nonneg (Real.smoothTransition.nonneg _)]
        exact (Real.smoothTransition.le_one _).trans (le_max_right _ 1)
      | succ r =>
        have hor : s < -1 ∨ 1 < s := by by_contra h; push_neg at h; exact hs h
        have hz : iteratedDeriv (r + 1) floerStep s = 0 := by
          rcases hor with hlt | hgt
          · have hev : floerStep =ᶠ[𝓝 s] fun _ => (0 : ℝ) := by
              filter_upwards [isOpen_Iio.mem_nhds hlt] with t ht
              change t < -1 at ht
              unfold floerStep
              exact Real.smoothTransition.zero_of_nonpos (by linarith)
            rw [hev.iteratedDeriv_eq (r + 1), iteratedDeriv_succ']
            have h0 : deriv (fun _ : ℝ => (0 : ℝ)) = fun _ => 0 := funext fun _ => deriv_const _ _
            rw [h0]
            clear hev h0 hlt hs hC hcont C hcd
            induction r generalizing s with
            | zero => rfl
            | succ r ih =>
              rw [iteratedDeriv_succ]
              have : iteratedDeriv r (fun _ : ℝ => (0 : ℝ)) = fun _ => 0 := funext ih
              rw [this, deriv_const]
          · have hev : floerStep =ᶠ[𝓝 s] fun _ => (1 : ℝ) := by
              filter_upwards [isOpen_Ioi.mem_nhds hgt] with t ht
              change 1 < t at ht
              unfold floerStep
              exact Real.smoothTransition.one_of_one_le (by linarith)
            rw [hev.iteratedDeriv_eq (r + 1), iteratedDeriv_succ']
            have h0 : deriv (fun _ : ℝ => (1 : ℝ)) = fun _ => 0 := funext fun _ => deriv_const _ _
            rw [h0]
            clear hev h0 hgt hs hC hcont C hcd
            induction r generalizing s with
            | zero => rfl
            | succ r ih =>
              rw [iteratedDeriv_succ]
              have : iteratedDeriv r (fun _ : ℝ => (0 : ℝ)) = fun _ => 0 := funext ih
              rw [this, deriv_const]
        rw [hz, abs_zero]
        exact le_trans zero_le_one (le_max_right _ 1)
  choose Cr hCr0 hCr using hbd
  refine ⟨1 + ∑ r ∈ Finset.range (m + 1), Cr r,
    add_nonneg zero_le_one (Finset.sum_nonneg fun j _ => hCr0 j), fun r hr s => ?_⟩
  have h1 : |iteratedDeriv r floerStep s| ≤ ∑ j ∈ Finset.range (m + 1), Cr j :=
    (hCr r s).trans
      (Finset.single_le_sum (fun j _ => hCr0 j) (Finset.mem_range.mpr (Nat.lt_succ_of_le hr)))
  refine ⟨by linarith, ?_⟩
  cases r with
  | zero =>
    rw [iteratedDeriv_zero]
    unfold floerStep
    have hnn : 0 ≤ 1 - Real.smoothTransition ((s + 1) / 2) :=
      sub_nonneg.mpr (Real.smoothTransition.le_one _)
    have hle1 : 1 - Real.smoothTransition ((s + 1) / 2) ≤ 1 := by
      linarith [Real.smoothTransition.nonneg ((s + 1) / 2)]
    rw [abs_of_nonneg hnn]
    linarith [Finset.sum_nonneg fun j (_ : j ∈ Finset.range (m + 1)) => hCr0 j]
  | succ r =>
    have hderiv : deriv (fun t => 1 - floerStep t) = fun t => -deriv floerStep t := by
      ext t
      have hd1 : HasDerivAt floerStep (deriv floerStep t) t :=
        (hcd.differentiable (by simp) t).hasDerivAt
      rw [((hasDerivAt_const t (1 : ℝ)).sub hd1).deriv, zero_sub]
    rw [iteratedDeriv_succ', hderiv, iteratedDeriv_neg, abs_neg, ← iteratedDeriv_succ']
    linarith

/-- Core `L²` bound on `endPeriod c_cut` for a weight-`0` tail supported on `[L - 2, L + 2]`
that equals `ψ(y 1) • f(T y)` on the open rectangle `(0, 1) × (L - 2, L + 2)` where `T` is a
measure-preserving affine bijection onto `V_rect := (0, 1) × (-2, 2) ⊆ gluingNeckBox`. -/
private theorem floerTailNorm_zero_neck_le {n k : ℕ} {c_cut L B : ℝ}
    (hk : 1 ≤ k) (hcL : c_cut < L - 2) (hB : 0 ≤ B)
    (Tmap : PlaneCoord → PlaneCoord) (s : ℝ) (hs : s = 1 ∨ s = -1)
    (hT_mp : MeasurePreserving Tmap volume volume)
    (hT_me : MeasurableEmbedding Tmap)
    (hT_img : Tmap '' {y : PlaneCoord | 0 < y 0 ∧ y 0 < 1 ∧ L - 2 < y 1 ∧ y 1 < L + 2} =
      {w : PlaneCoord | 0 < w 0 ∧ w 0 < 1 ∧ -2 < w 1 ∧ w 1 < 2})
    (hT_weak : ∀ (ab : ℕ × ℕ) (f h : PlaneCoord → ℝ),
      chartWeakDerivMulti {w : PlaneCoord | 0 < w 0 ∧ w 0 < 1 ∧ -2 < w 1 ∧ w 1 < 2} ab f h →
      chartWeakDerivMulti {y : PlaneCoord | 0 < y 0 ∧ y 0 < 1 ∧ L - 2 < y 1 ∧ y 1 < L + 2} ab
        (fun y => f (Tmap y)) (fun y => s ^ ab.2 * h (Tmap y)))
    (ψ : ℝ → ℝ) (hψ : ContDiff ℝ ∞ ψ)
    (hψB : ∀ r ≤ k - 1, ∀ t : ℝ, |iteratedDeriv r ψ t| ≤ B)
    {g f : PlaneCoord → Fin n → ℝ}
    (hg_tail : IsFloerTail (k - 1) 0 c_cut g)
    (hg_supp : ∀ᵐ y : PlaneCoord, y 1 < L - 2 ∨ L + 2 < y 1 → g y = 0)
    (hg_eq : ∀ᵐ y ∂volume.restrict {y : PlaneCoord | 0 < y 0 ∧ y 0 < 1 ∧ L - 2 < y 1 ∧ y 1 < L + 2},
      g y = ψ (y 1) • f (Tmap y))
    (hf : IsChartSobolevVec gluingNeckBox k 2 f) :
    floerTailNorm (k - 1) 0 c_cut g ≤
      ((k : ℝ) * ((2 : ℝ) ^ (k - 1) * B)) * chartSobolevNormVec gluingNeckBox k 2 f := by
  let U_rect : Set PlaneCoord := {y : PlaneCoord | 0 < y 0 ∧ y 0 < 1 ∧ L - 2 < y 1 ∧ y 1 < L + 2}
  let V_rect : Set PlaneCoord := {w : PlaneCoord | 0 < w 0 ∧ w 0 < 1 ∧ -2 < w 1 ∧ w 1 < 2}
  have hUo : IsOpen U_rect :=
    (isOpen_lt continuous_const (EuclideanSpace.proj (0 : Fin 2)).continuous).inter
      ((isOpen_lt (EuclideanSpace.proj (0 : Fin 2)).continuous continuous_const).inter
        ((isOpen_lt continuous_const (EuclideanSpace.proj (1 : Fin 2)).continuous).inter
          (isOpen_lt (EuclideanSpace.proj (1 : Fin 2)).continuous continuous_const)))
  have hVo : IsOpen V_rect :=
    (isOpen_lt continuous_const (EuclideanSpace.proj (0 : Fin 2)).continuous).inter
      ((isOpen_lt (EuclideanSpace.proj (0 : Fin 2)).continuous continuous_const).inter
        ((isOpen_lt continuous_const (EuclideanSpace.proj (1 : Fin 2)).continuous).inter
          (isOpen_lt (EuclideanSpace.proj (1 : Fin 2)).continuous continuous_const)))
  have hVsub : V_rect ⊆ gluingNeckBox := fun w hw =>
    ⟨hw.1.le, hw.2.1.le, abs_le.mpr ⟨hw.2.2.1.le, hw.2.2.2.le⟩⟩
  have hUsub : U_rect ⊆ endStrip c_cut := fun y hy => lt_trans hcL hy.2.2.1
  have hUper : U_rect ⊆ endPeriod c_cut := fun y hy =>
    ⟨hy.1.le, hy.2.1, (lt_trans hcL hy.2.2.1).le⟩
  obtain ⟨H, hH, hHfin⟩ := hg_tail
  rw [floerTailNorm_eq_jet' hH]
  let C : ℝ := (k : ℝ) * ((2 : ℝ) ^ (k - 1) * B)
  have hC0 : 0 ≤ C := by positivity
  -- Bound each coordinate `i : Fin n`
  have hcoord : ∀ i : Fin n,
      (∑ ab ∈ chartMultiIndices (k - 1),
        ∫⁻ y in endPeriod c_cut, ENNReal.ofReal ((H i ab y) ^ 2 * Real.exp (2 * 0 * y 1))) ≤
      ENNReal.ofReal (C ^ 2) *
        (⨅ G, ⨅ (_ : HasChartWeakJet gluingNeckBox k 2 (fun w => f w i) G),
          chartJetNormPow gluingNeckBox k 2 G) := by
    intro i
    -- Reduce `endPeriod c_cut` integral to `U_rect`
    have hred : ∀ ab ∈ chartMultiIndices (k - 1),
        (∫⁻ y in endPeriod c_cut, ENNReal.ofReal ((H i ab y) ^ 2 * Real.exp (2 * 0 * y 1))) =
        ∫⁻ y in U_rect, ENNReal.ofReal ((H i ab y) ^ 2) := by
      intro ab hab
      have hmeas_per : MeasurableSet (endPeriod c_cut) :=
        (isClosed_le continuous_const (EuclideanSpace.proj (0 : Fin 2)).continuous).measurableSet.inter
          ((isOpen_lt (EuclideanSpace.proj (0 : Fin 2)).continuous continuous_const).measurableSet.inter
            (isClosed_le continuous_const (EuclideanSpace.proj (1 : Fin 2)).continuous).measurableSet)
      have hunion : endPeriod c_cut = U_rect ∪ (endPeriod c_cut \ U_rect) :=
        (Set.union_diff_cancel hUper).symm
      rw [hunion, lintegral_union (hmeas_per.diff hUo.measurableSet) disjoint_sdiff_self_right]
      have hz : (∫⁻ y in endPeriod c_cut \ U_rect,
          ENNReal.ofReal ((H i ab y) ^ 2 * Real.exp (2 * 0 * y 1))) = 0 := by
        have hzero_ae : ∀ᵐ y ∂volume.restrict (endPeriod c_cut \ U_rect), H i ab y = 0 := by
          have hout := floerTailJet_ae_zero_outside hcL hg_supp hH i hab
          have hout' := ae_mono
            (Measure.restrict_mono (Set.diff_subset : endPeriod c_cut \ U_rect ⊆ endPeriod c_cut) le_rfl)
            hout
          have hne0 : ∀ᵐ y : PlaneCoord, y 0 ≠ 0 := by
            change volume {y : PlaneCoord | ¬ y 0 ≠ 0} = 0
            simp only [not_not]; exact volume_slice0_eq_zero 0
          have hneA : ∀ᵐ y : PlaneCoord, y 1 ≠ L - 2 := by
            change volume {y : PlaneCoord | ¬ y 1 ≠ L - 2} = 0
            simp only [not_not]; exact volume_slice1_eq_zero (L - 2)
          have hneB : ∀ᵐ y : PlaneCoord, y 1 ≠ L + 2 := by
            change volume {y : PlaneCoord | ¬ y 1 ≠ L + 2} = 0
            simp only [not_not]; exact volume_slice1_eq_zero (L + 2)
          filter_upwards [ae_restrict_mem (hmeas_per.diff hUo.measurableSet), hout',
            ae_restrict_of_ae hne0, ae_restrict_of_ae hneA, ae_restrict_of_ae hneB]
            with y hy houty h0 hA hB
          apply houty
          by_contra hnot
          push_neg at hnot
          exact hy.2 ⟨lt_of_le_of_ne hy.1.1 h0.symm, hy.1.2.1,
            lt_of_le_of_ne hnot.1 hA.symm, lt_of_le_of_ne hnot.2 hB⟩
        have hm : AEMeasurable (fun y => ENNReal.ofReal ((H i ab y) ^ 2 * Real.exp (2 * 0 * y 1)))
            (volume.restrict (endPeriod c_cut \ U_rect)) :=
          ENNReal.measurable_ofReal.comp_aemeasurable
            ((((hH i ab hab).2.2.mono_measure
              ((Measure.restrict_mono Set.diff_subset le_rfl).trans
                (restrict_endPeriod_le_endStrip' c_cut))).aemeasurable.pow_const 2).mul
              (Real.continuous_exp.comp
                (continuous_const.mul (EuclideanSpace.proj (1 : Fin 2)).continuous)).measurable.aemeasurable)
        refine (lintegral_eq_zero_iff' hm).mpr ?_
        filter_upwards [hzero_ae] with y hy
        simp [hy]
      rw [hz, add_zero]
      refine lintegral_congr_ae (Eventually.of_forall fun y => by simp [mul_zero, zero_mul, Real.exp_zero])
    rw [Finset.sum_congr rfl fun ab hab => hred ab hab]
    -- Now bound against any `HasChartWeakJet gluingNeckBox k 2 (fun w => f w i) G`
    have hstep : ∀ G, HasChartWeakJet gluingNeckBox k 2 (fun w => f w i) G →
        (∑ ab ∈ chartMultiIndices (k - 1), ∫⁻ y in U_rect, ENNReal.ofReal ((H i ab y) ^ 2)) ≤
        ENNReal.ofReal (C ^ 2) * chartJetNormPow gluingNeckBox k 2 G := by
      intro G hG
      let G' : ℕ × ℕ → PlaneCoord → ℝ := fun ab y => s ^ ab.2 * G ab (Tmap y)
      have hG'_weak : ∀ ab ∈ chartMultiIndices (k - 1),
          chartWeakDerivMulti U_rect ab (fun y => f (Tmap y) i) (G' ab) := by
        intro ab hab
        have habk : ab ∈ chartMultiIndices k := by
          rw [mem_multiIndices_iff''] at hab ⊢; omega
        exact hT_weak ab (fun w => f w i) (G ab)
          (chartWeakDerivMulti_mono_set' hVo hVsub ab (hG ab habk).1)
      have hH_ae : ∀ ab ∈ chartMultiIndices (k - 1),
          H i ab =ᵐ[volume.restrict U_rect] axisMulJet ψ G' ab := by
        intro ab hab
        have hmul : chartWeakDerivMulti U_rect ab (fun y => ψ (y 1) * f (Tmap y) i)
            (axisMulJet ψ G' ab) := by
          rcases ab with ⟨a, b⟩
          exact axisMulJet_weak hUo hψ hG'_weak (mem_multiIndices_iff''.mp hab)
        have hg_i : (fun y => ψ (y 1) * f (Tmap y) i) =ᵐ[volume.restrict U_rect] fun y => g y i :=
          hg_eq.mono fun y hy => (congrFun hy i).symm
        have hmul' : chartWeakDerivMulti U_rect ab (fun y => g y i) (axisMulJet ψ G' ab) :=
          chartWeakDerivWord_congr_left' hUo _ hg_i hmul
        have hH' := chartWeakDerivMulti_mono_set' hUo hUsub ab (hH i ab hab).1
        exact word_unique'' hUo _ hH' hmul'
      -- Pointwise Cauchy-Schwarz bound on `axisMulJet ψ G' ab`
      have hpre : Tmap ⁻¹' V_rect = U_rect := by
        dsimp only [V_rect, U_rect]
        rw [← hT_img]; exact Set.preimage_image_eq _ hT_me.injective
      have hmeas_G' : ∀ ab ∈ chartMultiIndices (k - 1),
          AEMeasurable (fun y => ENNReal.ofReal ((G ab (Tmap y)) ^ 2)) (volume.restrict U_rect) := by
        intro ab hab
        have habk : ab ∈ chartMultiIndices k := by
          rw [mem_multiIndices_iff''] at hab ⊢; omega
        have hres : MeasurePreserving Tmap (volume.restrict U_rect) (volume.restrict V_rect) := by
          have := hT_mp.restrict_preimage_emb hT_me V_rect
          rwa [hpre] at this
        have hmV : AEStronglyMeasurable (G ab) (volume.restrict V_rect) :=
          (hG ab habk).2.1.mono_measure (Measure.restrict_mono hVsub le_rfl)
        exact ENNReal.measurable_ofReal.comp_aemeasurable
          ((hmV.comp_quasiMeasurePreserving hres.quasiMeasurePreserving).aemeasurable.pow_const 2)
      have hsum_bd : (∑ ab ∈ chartMultiIndices (k - 1),
          ∫⁻ y in U_rect, ENNReal.ofReal ((H i ab y) ^ 2)) ≤
          ENNReal.ofReal ((k : ℝ) * ((2 : ℝ) ^ (k - 1) * B) ^ 2) *
            ∑ ab ∈ chartMultiIndices (k - 1),
              ∫⁻ y in U_rect, ENNReal.ofReal ((G ab (Tmap y)) ^ 2) := by
        have heach : ∀ ab ∈ chartMultiIndices (k - 1),
            (∫⁻ y in U_rect, ENNReal.ofReal ((H i ab y) ^ 2)) ≤
            ENNReal.ofReal (((2 : ℝ) ^ (k - 1) * B) ^ 2) *
              ∑ j ∈ Finset.range (ab.2 + 1),
                ∫⁻ y in U_rect, ENNReal.ofReal ((G (ab.1, j) (Tmap y)) ^ 2) := by
          intro ab hab
          have hab' : ab.1 + ab.2 ≤ k - 1 := mem_multiIndices_iff''.mp hab
          have hcongr : (∫⁻ y in U_rect, ENNReal.ofReal ((H i ab y) ^ 2)) =
              ∫⁻ y in U_rect, ENNReal.ofReal ((axisMulJet ψ G' ab y) ^ 2) :=
            lintegral_congr_ae ((hH_ae ab hab).mono fun y hy => by dsimp only; rw [hy])
          rw [hcongr]
          have hpt : ∀ y, ENNReal.ofReal ((axisMulJet ψ G' ab y) ^ 2) ≤
              ENNReal.ofReal (((2 : ℝ) ^ (k - 1) * B) ^ 2) *
                ∑ j ∈ Finset.range (ab.2 + 1), ENNReal.ofReal ((G (ab.1, j) (Tmap y)) ^ 2) := by
            intro y
            have hs_abs : ∀ j : ℕ, |s ^ j| = 1 := fun j => by
              rcases hs with rfl | rfl <;> simp
            have habs_le : |axisMulJet ψ G' ab y| ≤
                ∑ j ∈ Finset.range (ab.2 + 1),
                  ((Nat.choose ab.2 j : ℝ) * B) * |G (ab.1, j) (Tmap y)| := by
              unfold axisMulJet
              refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun j hj => ?_)
              have hjb : j ≤ ab.2 := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
              rw [abs_mul, abs_mul, abs_of_nonneg (Nat.cast_nonneg _)]
              dsimp only [G']
              rw [abs_mul, hs_abs j, one_mul]
              have hder := hψB (ab.2 - j) (by omega) (y 1)
              have hmul := mul_le_mul_of_nonneg_left hder (Nat.cast_nonneg (Nat.choose ab.2 j))
              exact (mul_le_mul_of_nonneg_right hmul (abs_nonneg _))
            have hcs : (∑ j ∈ Finset.range (ab.2 + 1),
                ((Nat.choose ab.2 j : ℝ) * B) * |G (ab.1, j) (Tmap y)|) ^ 2 ≤
                (∑ j ∈ Finset.range (ab.2 + 1), ((Nat.choose ab.2 j : ℝ) * B) ^ 2) *
                  (∑ j ∈ Finset.range (ab.2 + 1), |G (ab.1, j) (Tmap y)| ^ 2) :=
              Finset.sum_mul_sq_le_sq_mul_sq _ _ _
            have hcoeff : (∑ j ∈ Finset.range (ab.2 + 1), ((Nat.choose ab.2 j : ℝ) * B) ^ 2) ≤
                ((2 : ℝ) ^ (k - 1) * B) ^ 2 := by
              have hsum_ch : (∑ j ∈ Finset.range (ab.2 + 1), (Nat.choose ab.2 j : ℝ)) =
                  (2 : ℝ) ^ ab.2 := by
                exact_mod_cast Nat.sum_range_choose ab.2
              have hle_pow : (2 : ℝ) ^ ab.2 ≤ (2 : ℝ) ^ (k - 1) :=
                pow_le_pow_right₀ (by norm_num) (by omega)
              have hsq_sum : (∑ j ∈ Finset.range (ab.2 + 1), ((Nat.choose ab.2 j : ℝ) * B) ^ 2) ≤
                  (∑ j ∈ Finset.range (ab.2 + 1), (Nat.choose ab.2 j : ℝ) * B) ^ 2 :=
                Finset.sum_sq_le_sq_sum_of_nonneg fun j _ => mul_nonneg (Nat.cast_nonneg _) hB
              have hlin : (∑ j ∈ Finset.range (ab.2 + 1), (Nat.choose ab.2 j : ℝ) * B) =
                  (2 : ℝ) ^ ab.2 * B := by rw [← Finset.sum_mul, hsum_ch]
              rw [hlin] at hsq_sum
              exact hsq_sum.trans (pow_le_pow_left₀ (by positivity)
                (mul_le_mul_of_nonneg_right hle_pow hB) 2)
            have hsq : (axisMulJet ψ G' ab y) ^ 2 ≤
                ((2 : ℝ) ^ (k - 1) * B) ^ 2 *
                  ∑ j ∈ Finset.range (ab.2 + 1), (G (ab.1, j) (Tmap y)) ^ 2 := by
              calc (axisMulJet ψ G' ab y) ^ 2
                  = |axisMulJet ψ G' ab y| ^ 2 := (sq_abs _).symm
                _ ≤ (∑ j ∈ Finset.range (ab.2 + 1),
                      ((Nat.choose ab.2 j : ℝ) * B) * |G (ab.1, j) (Tmap y)|) ^ 2 :=
                    pow_le_pow_left₀ (abs_nonneg _) habs_le 2
                _ ≤ (∑ j ∈ Finset.range (ab.2 + 1), ((Nat.choose ab.2 j : ℝ) * B) ^ 2) *
                      (∑ j ∈ Finset.range (ab.2 + 1), |G (ab.1, j) (Tmap y)| ^ 2) := hcs
                _ ≤ ((2 : ℝ) ^ (k - 1) * B) ^ 2 *
                      ∑ j ∈ Finset.range (ab.2 + 1), (G (ab.1, j) (Tmap y)) ^ 2 := by
                    simp_rw [sq_abs]
                    exact mul_le_mul_of_nonneg_right hcoeff
                      (Finset.sum_nonneg fun _ _ => sq_nonneg _)
            calc ENNReal.ofReal ((axisMulJet ψ G' ab y) ^ 2)
                ≤ ENNReal.ofReal (((2 : ℝ) ^ (k - 1) * B) ^ 2 *
                    ∑ j ∈ Finset.range (ab.2 + 1), (G (ab.1, j) (Tmap y)) ^ 2) :=
                  ENNReal.ofReal_le_ofReal hsq
              _ = ENNReal.ofReal (((2 : ℝ) ^ (k - 1) * B) ^ 2) *
                    ∑ j ∈ Finset.range (ab.2 + 1), ENNReal.ofReal ((G (ab.1, j) (Tmap y)) ^ 2) := by
                  rw [ENNReal.ofReal_mul (sq_nonneg _),
                    ENNReal.ofReal_sum_of_nonneg fun _ _ => sq_nonneg _]
          refine (lintegral_mono hpt).trans ?_
          rw [lintegral_const_mul'' _ (Finset.aemeasurable_sum _ fun j hj =>
            hmeas_G' (ab.1, j) (mem_multiIndices_iff''.mpr (by
              have := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj); omega))),
            lintegral_finset_sum' _ fun j hj =>
              hmeas_G' (ab.1, j) (mem_multiIndices_iff''.mpr (by
                have := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj); omega))]
        calc (∑ ab ∈ chartMultiIndices (k - 1), ∫⁻ y in U_rect, ENNReal.ofReal ((H i ab y) ^ 2))
            ≤ ∑ ab ∈ chartMultiIndices (k - 1),
                ENNReal.ofReal (((2 : ℝ) ^ (k - 1) * B) ^ 2) *
                  ∑ j ∈ Finset.range (ab.2 + 1),
                    ∫⁻ y in U_rect, ENNReal.ofReal ((G (ab.1, j) (Tmap y)) ^ 2) :=
              Finset.sum_le_sum heach
          _ = ENNReal.ofReal (((2 : ℝ) ^ (k - 1) * B) ^ 2) *
                ∑ ab ∈ chartMultiIndices (k - 1), ∑ j ∈ Finset.range (ab.2 + 1),
                  ∫⁻ y in U_rect, ENNReal.ofReal ((G (ab.1, j) (Tmap y)) ^ 2) := by
              rw [Finset.mul_sum]
          _ ≤ ENNReal.ofReal (((2 : ℝ) ^ (k - 1) * B) ^ 2) *
                (ENNReal.ofReal (k : ℝ) *
                  ∑ pq ∈ chartMultiIndices (k - 1),
                    ∫⁻ y in U_rect, ENNReal.ofReal ((G pq (Tmap y)) ^ 2)) := by
              refine mul_le_mul_left' ?_ _
              -- Each `(p, q)` appears at most `k` times (for `b = q, q+1, ..., k-1-p`)
              let val : ℕ × ℕ → ℝ≥0∞ := fun pq =>
                ∫⁻ y in U_rect, ENNReal.ofReal ((G pq (Tmap y)) ^ 2)
              calc (∑ ab ∈ chartMultiIndices (k - 1), ∑ j ∈ Finset.range (ab.2 + 1), val (ab.1, j))
                  ≤ ∑ ab ∈ chartMultiIndices (k - 1),
                      ∑ pq ∈ chartMultiIndices (k - 1), if pq.1 = ab.1 ∧ pq.2 ≤ ab.2 then val pq else 0 := by
                    refine Finset.sum_le_sum fun ab hab => ?_
                    have hab' := mem_multiIndices_iff''.mp hab
                    rw [← Finset.sum_filter]
                    refine le_of_eq ?_
                    refine Finset.sum_nbij (fun j => (ab.1, j)) ?_ ?_ ?_ ?_
                    · intro j hj
                      rw [Finset.mem_filter]
                      have hjb := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
                      exact ⟨mem_multiIndices_iff''.mpr (by dsimp only; omega), rfl, hjb⟩
                    · intro j₁ _ j₂ _ heq; exact (Prod.mk.inj heq).2
                    · intro pq hpq
                      rw [Finset.mem_coe, Finset.mem_filter] at hpq
                      exact ⟨pq.2, Finset.mem_range.mpr (Nat.lt_succ_of_le hpq.2.2),
                        Prod.ext hpq.2.1.symm rfl⟩
                    · intro _ _; rfl
                _ = ∑ pq ∈ chartMultiIndices (k - 1),
                      ∑ ab ∈ chartMultiIndices (k - 1), if pq.1 = ab.1 ∧ pq.2 ≤ ab.2 then val pq else 0 :=
                    Finset.sum_comm
                _ ≤ ∑ pq ∈ chartMultiIndices (k - 1), ENNReal.ofReal (k : ℝ) * val pq := by
                    refine Finset.sum_le_sum fun pq _ => ?_
                    rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
                    refine mul_le_mul_right' ?_ _
                    have hcard : (chartMultiIndices (k - 1) |>.filter (fun ab => pq.1 = ab.1 ∧ pq.2 ≤ ab.2)).card ≤ k := by
                      have hsub : (chartMultiIndices (k - 1) |>.filter (fun ab => pq.1 = ab.1 ∧ pq.2 ≤ ab.2)) ⊆
                          (Finset.range k).image (fun b => (pq.1, b)) := by
                        intro ab hab
                        rw [Finset.mem_filter] at hab
                        have hab' := mem_multiIndices_iff''.mp hab.1
                        rw [Finset.mem_image]
                        refine ⟨ab.2, Finset.mem_range.mpr (by omega), Prod.ext hab.2.1 rfl⟩
                      exact (Finset.card_le_card hsub).trans
                        (Finset.card_image_le.trans (by simp))
                    rw [ENNReal.ofReal_natCast]
                    exact_mod_cast hcard
                _ = ENNReal.ofReal (k : ℝ) * ∑ pq ∈ chartMultiIndices (k - 1), val pq := by
                    rw [Finset.mul_sum]
          _ = ENNReal.ofReal ((k : ℝ) * ((2 : ℝ) ^ (k - 1) * B) ^ 2) *
                ∑ pq ∈ chartMultiIndices (k - 1),
                  ∫⁻ y in U_rect, ENNReal.ofReal ((G pq (Tmap y)) ^ 2) := by
              rw [← mul_assoc, ← ENNReal.ofReal_mul (sq_nonneg _), mul_comm ((k : ℝ))]
      -- Change variables `U_rect → V_rect ⊆ gluingNeckBox`
      have hchg : (∑ pq ∈ chartMultiIndices (k - 1),
          ∫⁻ y in U_rect, ENNReal.ofReal ((G pq (Tmap y)) ^ 2)) ≤
          chartJetNormPow gluingNeckBox k 2 G := by
        have hsub_idx : chartMultiIndices (k - 1) ⊆ chartMultiIndices k := fun pq hpq => by
          rw [mem_multiIndices_iff''] at hpq ⊢; omega
        refine (Finset.sum_le_sum fun pq _ => ?_).trans
          (Finset.sum_le_sum_of_subset hsub_idx)
        rw [← hpre, hT_mp.setLIntegral_comp_preimage_emb hT_me (fun w => ENNReal.ofReal ((G pq w) ^ 2)) V_rect]
        refine (lintegral_mono_set hVsub).trans (le_of_eq ?_)
        refine lintegral_congr fun w => ?_
        have h2 : ENNReal.toReal (2 : ℝ≥0∞) = 2 := by norm_num
        rw [h2, ENNReal.rpow_two]
        have hnorm : (‖G pq w‖₊ : ℝ≥0∞) = ENNReal.ofReal |G pq w| := by
          rw [← Real.norm_eq_abs, ENNReal.ofReal_eq_coe_nnreal (norm_nonneg _)]
          rfl
        rw [hnorm, ← ENNReal.ofReal_pow (abs_nonneg _), sq_abs]
      have hC_le : (k : ℝ) * ((2 : ℝ) ^ (k - 1) * B) ^ 2 ≤ C ^ 2 := by
        dsimp only [C]
        have hk1 : (k : ℝ) ≤ (k : ℝ) ^ 2 := by
          have : (k : ℕ) ≤ k * k := Nat.le_mul_self k
          simpa [sq] using (Nat.cast_le (α := ℝ)).mpr this
        calc (k : ℝ) * ((2 : ℝ) ^ (k - 1) * B) ^ 2
            ≤ (k : ℝ) ^ 2 * ((2 : ℝ) ^ (k - 1) * B) ^ 2 :=
              mul_le_mul_of_nonneg_right hk1 (sq_nonneg _)
          _ = ((k : ℝ) * ((2 : ℝ) ^ (k - 1) * B)) ^ 2 := by ring
      exact hsum_bd.trans ((mul_le_mul_right' (ENNReal.ofReal_le_ofReal hC_le) _).trans
        (mul_le_mul_left' hchg _))
    -- Take infimum over `G`
    by_cases hCzero : C = 0
    · obtain ⟨G₀, hG₀⟩ := hf i
      have h0 := hstep G₀ hG₀
      rw [hCzero, zero_pow (by norm_num), ENNReal.ofReal_zero, zero_mul] at h0
      exact h0.trans (zero_le _)
    · have hne0 : ENNReal.ofReal (C ^ 2) ≠ 0 := (ENNReal.ofReal_pos.mpr (sq_pos_of_ne_zero hCzero)).ne'
      have hnetop : ENNReal.ofReal (C ^ 2) ≠ ⊤ := ENNReal.ofReal_ne_top
      rw [mul_comm, ← ENNReal.div_le_iff_le_mul (Or.inl hne0) (Or.inl hnetop)]
      refine le_iInf fun G => le_iInf fun hG => ?_
      rw [ENNReal.div_le_iff_le_mul (Or.inl hne0) (Or.inl hnetop), mul_comm]
      exact hstep G hG
  -- Combine over `i : Fin n` using `√(∑ aᵢ²) ≤ ∑ aᵢ`
  let a : Fin n → ℝ≥0∞ := fun i =>
    (⨅ G, ⨅ (_ : HasChartWeakJet gluingNeckBox k 2 (fun w => f w i) G),
      chartJetNormPow gluingNeckBox k 2 G) ^ (1 / 2 : ℝ)
  have ha_fin : ∀ i : Fin n, a i ≠ ⊤ := by
    intro i
    obtain ⟨G₀, hG₀⟩ := hf i
    have hpow_fin : chartJetNormPow gluingNeckBox k 2 G₀ < ⊤ := by
      unfold chartJetNormPow
      refine ENNReal.sum_lt_top.mpr fun ab hab => ?_
      have hlp := (hG₀ ab hab).2.2
      rw [eLpNorm_eq_lintegral_rpow_nnnorm (by norm_num) (by norm_num)] at hlp
      have hpow := ENNReal.rpow_lt_top_of_nonneg (by norm_num : (0 : ℝ) ≤ (2 : ℝ≥0∞).toReal) hlp.ne
      rw [one_div, ← ENNReal.rpow_mul, inv_mul_cancel₀ (by norm_num), ENNReal.rpow_one] at hpow
      exact hpow
    exact ENNReal.rpow_ne_top_of_nonneg (by norm_num)
      (lt_of_le_of_lt ((iInf_le _ G₀).trans (iInf_le _ hG₀)) hpow_fin).ne
  have hsum_pow : floerTailJetPow (k - 1) 0 c_cut H ≤
      ENNReal.ofReal (C ^ 2) * (∑ i : Fin n, a i) ^ 2 := by
    unfold floerTailJetPow
    calc (∑ i : Fin n, ∑ ab ∈ chartMultiIndices (k - 1),
            ∫⁻ y in endPeriod c_cut, ENNReal.ofReal ((H i ab y) ^ 2 * Real.exp (2 * 0 * y 1)))
        ≤ ∑ i : Fin n, ENNReal.ofReal (C ^ 2) * (a i) ^ 2 := by
          refine Finset.sum_le_sum fun i _ => (hcoord i).trans (le_of_eq ?_)
          congr 1
          dsimp only [a]
          rw [← ENNReal.rpow_natCast, ← ENNReal.rpow_mul,
            show (1 / 2 : ℝ) * (2 : ℕ) = 1 by norm_num, ENNReal.rpow_one]
      _ = ENNReal.ofReal (C ^ 2) * ∑ i : Fin n, (a i) ^ 2 := by rw [← Finset.mul_sum]
      _ ≤ ENNReal.ofReal (C ^ 2) * (∑ i : Fin n, a i) ^ 2 := by
          refine mul_le_mul_left' ?_ _
          have hsq : ∀ (s : Finset (Fin n)), (∑ i ∈ s, (a i) ^ 2) ≤ (∑ i ∈ s, a i) ^ 2 := by
            intro s
            induction s using Finset.induction_on with
            | empty => simp
            | insert hi ih =>
              rename_i j s
              rw [Finset.sum_insert hi, Finset.sum_insert hi, add_sq]
              calc (a j) ^ 2 + ∑ i ∈ s, (a i) ^ 2
                  ≤ (a j) ^ 2 + (∑ i ∈ s, a i) ^ 2 := add_le_add_left ih _
                _ ≤ (a j) ^ 2 + 2 * a j * (∑ i ∈ s, a i) + (∑ i ∈ s, a i) ^ 2 := by
                    rw [add_assoc]; exact add_le_add_left (le_add_self) _
          exact hsq Finset.univ
  have hrpow := ENNReal.rpow_le_rpow hsum_pow (by norm_num : (0 : ℝ) ≤ 1 / 2)
  rw [ENNReal.mul_rpow_of_nonneg _ _ (by norm_num),
    ENNReal.ofReal_pow hC0, ← ENNReal.rpow_natCast, ← ENNReal.rpow_mul,
    ← ENNReal.rpow_natCast, ← ENNReal.rpow_mul] at hrpow
  norm_num at hrpow
  have hsum_fin : (∑ i : Fin n, a i) ≠ ⊤ := ENNReal.sum_ne_top.mpr fun i _ => ha_fin i
  have hto := ENNReal.toReal_mono (ENNReal.mul_ne_top ENNReal.ofReal_ne_top hsum_fin) hrpow
  rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal hC0,
    ENNReal.toReal_sum fun i _ => ha_fin i] at hto
  exact hto

end NeckSobolevBound

/-! ### 4. Main uniform neck cut-off estimate (`hNeck`) -/

/-- Uniform neck cut-off bound (`hNeck` for `floerGluingRightInvReg_of_pieces`). -/
theorem neck_cut_bound
    {T : FloerTarget} {p q r : FloerEnd T} {k : ℕ} {δ : ℝ}
    (m₁ : FloerModelledDatum T p q k δ) (m₂ : FloerModelledDatum T q r k δ)
    (_hm : m₁.stage.path.matches m₂.stage.path)
    (A : FloerTube q)
    (C₁ : FloerCompactStabilization m₁) (C₂ : FloerCompactStabilization m₂)
    (P₁ : MixedWeightPiece m₁ false A C₁) (P₂ : MixedWeightPiece m₂ true A C₂) :
    ∃ C_neck : ℝ, 0 < C_neck ∧ ∃ L₀ : ℝ, ∀ (L : ℝ) (d : FloerGluingDiagram m₁ m₂),
      d.IsPregluing A L → L₀ ≤ L →
      ∀ (y : d.glued.Y) (η : PlaneCoord → (PlaneCoord →L[ℝ] T.E))
        (y₁ : P₁.Y₀) (y₂ : P₂.Y₀),
        d.glued.tgt.rel y η →
        (∀ z : PlaneCoord, 2 < |z 1| → η z = 0) →
        IsChartSobolevVec gluingNeckBox k 2 (gluingNeckTubeExpr d A η) →
        IsNeckCutRep d A L P₁ P₂ η y₁ y₂ →
        ‖(y₁, y₂)‖ ≤ C_neck * gluingNeckFormNorm d A η := by
  obtain ⟨C_anti₁, hCa₁, L_anti₁, hAnti₁⟩ :=
    exists_mixedTargetNorm_le_neckTail m₁ false A P₁.choice P₁.tube_eq
  obtain ⟨C_anti₂, hCa₂, L_anti₂, hAnti₂⟩ :=
    exists_mixedTargetNorm_le_neckTail m₂ true A P₂.choice P₂.tube_eq
  obtain ⟨B_step, hB_step0, hB_step⟩ := exists_floerStep_deriv_bound (k - 1)
  let C_step : ℝ := (k : ℝ) * ((2 : ℝ) ^ (k - 1) * B_step)
  let C_neck : ℝ := max (C_anti₁ * C_step) (C_anti₂ * C_step) + 1
  let L₀ : ℝ := max (max L_anti₁ L_anti₂) (max P₁.choice.cut P₂.choice.cut + 4)
  refine ⟨C_neck, by positivity, L₀, fun L d hd hL y η y₁ y₂ _hrel hsupp hreg hcut => ?_⟩
  obtain ⟨η₁, η₂, hη₁, hη₂, h1_zero, h1_eq, h1_mid, h2_zero, h2_eq, h2_mid⟩ := hcut
  have hL_anti₁ : L_anti₁ ≤ L :=
    ((le_max_left _ _).trans (le_max_left _ _)).trans hL
  have hL_anti₂ : L_anti₂ ≤ L :=
    ((le_max_right _ _).trans (le_max_left _ _)).trans hL
  have hL_cut₁ : P₁.choice.cut < L - 2 := by
    have : P₁.choice.cut + 4 ≤ L :=
      (add_le_add_right (le_max_left _ _) 4).trans ((le_max_right _ _).trans hL)
    linarith
  have hL_cut₂ : P₂.choice.cut < L - 2 := by
    have : P₂.choice.cut + 4 ≤ L :=
      (add_le_add_right (le_max_right _ _) 4).trans ((le_max_right _ _).trans hL)
    linarith
  -- Bound `‖y₁‖`
  have hy₁_le : ‖y₁‖ ≤ C_anti₁ * C_step * gluingNeckFormNorm d A η := by
    rw [P₁.tgtReal.norm_rep y₁ η₁ hη₁]
    have hη₁_mem : η₁ ∈ mixedTargetCarrier P₁.choice false := P₁.tgtReal.rep_mem _ _ hη₁
    have hη₁_supp : ∀ᵐ z : PlaneCoord, z 1 < -(L + 2) ∨ -(L - 2) < z 1 → η₁ z = 0 := by
      filter_upwards [h1_zero, h1_eq] with z hz0 hzeq hor
      rcases hor with hlt | hgt
      · exact hz0 (by linarith)
      · rw [hzeq (by linarith)]
        apply hsupp
        have h1 : (z + !₂[0, L]) 1 = z 1 + L := rfl
        rw [h1, abs_of_pos (by linarith)]
        linarith
    have hanti := hAnti₁ L hL_anti₁ η₁ hη₁_mem
      (by simpa only [Bool.false_eq_true, ↓reduceIte] using hη₁_supp)
    -- Bound the `d = 1` tail of `η₁` on end `false`
    let g₁ := m₁.stage.includeData.1.raw.tubeExpr false A (fun z => η₁ z (planeDir 1))
    have hg₁_tail : IsFloerTail (k - 1) 0 P₁.choice.cut g₁ := by
      have h := (hη₁_mem.2.2 1).2 false
      simp only [mixedEndWeight, ↓reduceIte] at h
      rw [P₁.tube_eq] at h
      exact h
    have hg₁_supp : ∀ᵐ w : PlaneCoord, w 1 < L - 2 ∨ L + 2 < w 1 → g₁ w = 0 := by
      have hae := (refShift_measurePreserving 0).quasiMeasurePreserving.ae hη₁_supp
      filter_upwards [hae] with w hw hor
      have href : reflectAt false w = refShift 0 w := by
        ext i; fin_cases i <;> simp [reflectAt, refShift, planeDir] <;> ring
      have hz0 : η₁ (reflectAt false w) = 0 := by
        rw [href]
        apply hw
        simp only [refShift_one, mul_zero, zero_sub]
        rcases hor with hlt | hgt
        · exact Or.inr (by linarith)
        · exact Or.inl (by linarith)
      simp [g₁, FloerCylinderInput.tubeExpr, hz0]
    have hg₁_eq : ∀ᵐ w ∂volume.restrict
        {w : PlaneCoord | 0 < w 0 ∧ w 0 < 1 ∧ L - 2 < w 1 ∧ w 1 < L + 2},
        g₁ w = floerStep (L - w 1) • gluingNeckTubeExpr d A η (refShift (L / 2) w) := by
      have hmp0 := refShift_measurePreserving 0
      have h1z := hmp0.quasiMeasurePreserving.ae h1_zero
      have h1e := hmp0.quasiMeasurePreserving.ae h1_eq
      have h1m := hmp0.quasiMeasurePreserving.ae h1_mid
      filter_upwards [ae_restrict_of_ae h1z, ae_restrict_of_ae h1e, ae_restrict_of_ae h1m]
        with w hwz hwe hwm
      have href : reflectAt false w = refShift 0 w := by
        ext i; fin_cases i <;> simp [reflectAt, refShift, planeDir] <;> ring
      have hcoord0 : (refShift 0 w) 0 = w 0 := rfl
      have hcoord1 : (refShift 0 w) 1 = -w 1 := by simp [refShift]
      have hplus : refShift 0 w + !₂[0, L] = refShift (L / 2) w := by
        ext i; fin_cases i
        · simp [refShift]
        · simp [refShift]; ring
      have hout : m₁.stage.map.outward false w = floerPoint m₁.stage.map (refShift 0 w) := by
        unfold FloerCylinderMap.outward floerPoint; simp [refShift]
      by_cases hle : L - w 1 ≤ -1
      · have hz : η₁ (refShift 0 w) = 0 := hwz (by rw [hcoord1]; linarith)
        have hst : floerStep (L - w 1) = 0 := by
          unfold floerStep; exact Real.smoothTransition.zero_of_nonpos (by linarith)
        simp [g₁, FloerCylinderInput.tubeExpr, href, hz, hst]
      · by_cases hge : 1 ≤ L - w 1
        · have heq : η₁ (refShift 0 w) = η (refShift (L / 2) w) := by
            rw [← hplus]; exact hwe (by rw [hcoord1]; linarith)
          have hst : floerStep (L - w 1) = 1 := by
            unfold floerStep; exact Real.smoothTransition.one_of_one_le (by linarith)
          have hu : floerPoint d.glued.stage.map (refShift (L / 2) w) =
              floerPoint m₁.stage.map (refShift 0 w) := by
            unfold floerPoint
            have hs1 : (refShift (L / 2) w) 1 = L - w 1 := by simp [refShift]; ring
            have h0 : (refShift (L / 2) w) 0 = w 0 := rfl
            rw [h0, hs1, hcoord0, hcoord1]
            have := hd.2.2.2.2.2.1 (w 0 : FloerTime) (L - w 1) hge
            convert this using 2; ring
          simp only [g₁, FloerCylinderInput.tubeExpr, href, heq, hst, one_smul,
            gluingNeckTubeExpr, refShift_zero]
          exact congrArg (fun p => mfderiv T.I 𝓘(ℝ, Fin A.n → ℝ) (A.log (w 0 : FloerTime)) p
            (η (refShift (L / 2) w) (planeDir 1))) (hout.trans hu.symm)
        · have habs : |(refShift 0 w) 1 + L| ≤ 1 := by
            rw [hcoord1]; exact abs_le.mpr ⟨by linarith, by linarith⟩
          have hm := hwm habs
          rw [hcoord0, hcoord1, hplus] at hm
          have hsub : -w 1 + L = L - w 1 := by ring
          rw [hsub] at hm
          change (mfderiv T.I 𝓘(ℝ, Fin A.n → ℝ) (A.log (w 0 : FloerTime))
            (m₁.stage.map.outward false w)) (η₁ (reflectAt false w) (planeDir 1)) = _
          rw [href, hout]
          exact hm
    have hT_img₁ : refShift (L / 2) ''
        {w : PlaneCoord | 0 < w 0 ∧ w 0 < 1 ∧ L - 2 < w 1 ∧ w 1 < L + 2} =
        {w : PlaneCoord | 0 < w 0 ∧ w 0 < 1 ∧ -2 < w 1 ∧ w 1 < 2} := by
      ext w; constructor
      · rintro ⟨u, hu, rfl⟩
        refine ⟨hu.1, hu.2.1, ?_, ?_⟩ <;> simp only [refShift_one] <;> linarith [hu.2.2.1, hu.2.2.2]
      · intro hw
        refine ⟨refShift (L / 2) w, ⟨hw.1, hw.2.1, ?_, ?_⟩, refShift_invol (L / 2) w⟩ <;>
          simp only [refShift_one] <;> linarith [hw.2.2.1, hw.2.2.2]
    have hU₁_open : IsOpen {w : PlaneCoord | 0 < w 0 ∧ w 0 < 1 ∧ L - 2 < w 1 ∧ w 1 < L + 2} :=
      (isOpen_lt continuous_const (EuclideanSpace.proj (0 : Fin 2)).continuous).inter
        ((isOpen_lt (EuclideanSpace.proj (0 : Fin 2)).continuous continuous_const).inter
          ((isOpen_lt continuous_const (EuclideanSpace.proj (1 : Fin 2)).continuous).inter
            (isOpen_lt (EuclideanSpace.proj (1 : Fin 2)).continuous continuous_const)))
    have hψ₁_cd : ContDiff ℝ ∞ (fun t : ℝ => floerStep (L - t)) := by
      unfold floerStep
      exact Real.smoothTransition.contDiff.comp
        (((contDiff_const.sub contDiff_id).add contDiff_const).div_const 2)
    have hψ₁_bd : ∀ r ≤ k - 1, ∀ t : ℝ, |iteratedDeriv r (fun s => floerStep (L - s)) t| ≤ B_step := by
      intro r hr t
      have heq : (fun s => floerStep (L - s)) = fun s => (fun u => floerStep (-u)) (s - L) := by
        ext s; congr 1; ring
      rw [heq, iteratedDeriv_comp_sub_const (fun u => floerStep (-u)) L r t,
        Associativity.TripleLinear.iteratedDeriv_comp_neg, abs_mul, abs_pow, abs_neg,
        abs_one, one_pow, one_mul]
      have hsub : -(t - L) = L - t := by ring
      rw [hsub]
      exact (hB_step r hr (L - t)).1
    have htail₁ := floerTailNorm_zero_neck_le (k := k)
      (by have : 4 ≤ k := four_le_order m₁.stage.includeData.1; omega) hL_cut₁ hB_step0
      (refShift (L / 2)) (-1) (Or.inr rfl)
      (refShift_measurePreserving (L / 2)) (refShift_measurableEmbedding (L / 2))
      hT_img₁ (fun ab f h hfh => chartWeakDerivMulti_refShift' hU₁_open (L / 2) ab
        (by rwa [hT_img₁]))
      (fun t => floerStep (L - t)) hψ₁_cd hψ₁_bd hg₁_tail hg₁_supp hg₁_eq hreg
    exact hanti.trans ((mul_le_mul_of_nonneg_left htail₁ hCa₁.le).trans_eq (by unfold gluingNeckFormNorm; ring))
  -- Bound `‖y₂‖`
  have hy₂_le : ‖y₂‖ ≤ C_anti₂ * C_step * gluingNeckFormNorm d A η := by
    rw [P₂.tgtReal.norm_rep y₂ η₂ hη₂]
    have hη₂_mem : η₂ ∈ mixedTargetCarrier P₂.choice true := P₂.tgtReal.rep_mem _ _ hη₂
    have hη₂_supp : ∀ᵐ z : PlaneCoord, z 1 < L - 2 ∨ L + 2 < z 1 → η₂ z = 0 := by
      filter_upwards [h2_zero, h2_eq] with z hz0 hzeq hor
      rcases hor with hlt | hgt
      · rw [hzeq (by linarith)]
        apply hsupp
        have h1 : (z - !₂[0, L]) 1 = z 1 - L := rfl
        rw [h1, abs_of_neg (by linarith)]
        linarith
      · exact hz0 (by linarith)
    have hanti := hAnti₂ L hL_anti₂ η₂ hη₂_mem
      (by simpa only [↓reduceIte] using hη₂_supp)
    let g₂ := m₂.stage.includeData.1.raw.tubeExpr true A (fun z => η₂ z (planeDir 1))
    have hg₂_tail : IsFloerTail (k - 1) 0 P₂.choice.cut g₂ := by
      have h := (hη₂_mem.2.2 1).2 true
      simp only [mixedEndWeight, ↓reduceIte] at h
      rw [P₂.tube_eq] at h
      exact h
    have hg₂_supp : ∀ᵐ w : PlaneCoord, w 1 < L - 2 ∨ L + 2 < w 1 → g₂ w = 0 := by
      filter_upwards [hη₂_supp] with w hw hor
      simp [g₂, FloerCylinderInput.tubeExpr, reflectAt, hw hor]
    let T₂ : PlaneCoord → PlaneCoord := fun w => w + !₂[0, -L]
    have hT₂_sub : ∀ w : PlaneCoord, T₂ w = w - !₂[0, L] := fun w => by
      ext i; fin_cases i <;> simp [T₂] <;> ring
    have hg₂_eq : ∀ᵐ w ∂volume.restrict
        {w : PlaneCoord | 0 < w 0 ∧ w 0 < 1 ∧ L - 2 < w 1 ∧ w 1 < L + 2},
        g₂ w = (1 - floerStep (w 1 - L)) • gluingNeckTubeExpr d A η (T₂ w) := by
      filter_upwards [ae_restrict_of_ae h2_zero, ae_restrict_of_ae h2_eq, ae_restrict_of_ae h2_mid]
        with w hwz hwe hwm
      rw [hT₂_sub]
      by_cases hge : 1 ≤ w 1 - L
      · have hz : η₂ w = 0 := hwz hge
        have hst : 1 - floerStep (w 1 - L) = 0 := by
          rw [show floerStep (w 1 - L) = 1 from by unfold floerStep; exact Real.smoothTransition.one_of_one_le (by linarith),
            sub_self]
        simp [g₂, FloerCylinderInput.tubeExpr, reflectAt, hz, hst]
      · by_cases hle : w 1 - L ≤ -1
        · have heq : η₂ w = η (w - !₂[0, L]) := hwe hle
          have hst : 1 - floerStep (w 1 - L) = 1 := by
            rw [show floerStep (w 1 - L) = 0 from by unfold floerStep; exact Real.smoothTransition.zero_of_nonpos (by linarith),
              sub_zero]
          have hu : floerPoint d.glued.stage.map (w - !₂[0, L]) =
              floerPoint m₂.stage.map w := by
            unfold floerPoint
            have h0 : (w - !₂[0, L]) 0 = w 0 := by simp
            have h1 : (w - !₂[0, L]) 1 = w 1 - L := rfl
            rw [h0, h1]
            have := hd.2.2.2.2.2.2.1 (w 0 : FloerTime) (w 1 - L) hle
            convert this using 2; ring
          have hout : m₂.stage.map.outward true w = floerPoint m₂.stage.map w := rfl
          have h0 : (w - !₂[0, L]) 0 = w 0 := by simp
          simp only [g₂, FloerCylinderInput.tubeExpr, reflectAt, ↓reduceIte, heq, hst,
            one_smul, gluingNeckTubeExpr]
          rw [h0]
          exact congrArg (fun p => mfderiv T.I 𝓘(ℝ, Fin A.n → ℝ) (A.log (w 0 : FloerTime)) p
            (η (w - !₂[0, L]) (planeDir 1))) (hout.trans hu.symm)
        · have habs : |w 1 - L| ≤ 1 := abs_le.mpr ⟨by linarith, by linarith⟩
          simpa only [g₂, FloerCylinderInput.tubeExpr, reflectAt, ↓reduceIte] using hwm habs
    have hT_img₂ : T₂ '' {w : PlaneCoord | 0 < w 0 ∧ w 0 < 1 ∧ L - 2 < w 1 ∧ w 1 < L + 2} =
        {w : PlaneCoord | 0 < w 0 ∧ w 0 < 1 ∧ -2 < w 1 ∧ w 1 < 2} := by
      ext w; constructor
      · rintro ⟨u, ⟨h1, h2, h3, h4⟩, rfl⟩
        have hT0 : (T₂ u) 0 = u 0 := by simp [T₂]
        have hT1 : (T₂ u) 1 = u 1 - L := by simp [T₂, sub_eq_add_neg]
        exact ⟨by linarith, by linarith, by linarith, by linarith⟩
      · rintro ⟨h1, h2, h3, h4⟩
        refine ⟨w + !₂[0, L], ?_, by ext i; fin_cases i <;> simp [T₂]⟩
        have h0 : (w + !₂[0, L]) 0 = w 0 := by simp
        have h1' : (w + !₂[0, L]) 1 = w 1 + L := by simp
        exact ⟨by linarith, by linarith, by linarith, by linarith⟩
    have hU₂_open : IsOpen {w : PlaneCoord | 0 < w 0 ∧ w 0 < 1 ∧ L - 2 < w 1 ∧ w 1 < L + 2} :=
      (isOpen_lt continuous_const (EuclideanSpace.proj (0 : Fin 2)).continuous).inter
        ((isOpen_lt (EuclideanSpace.proj (0 : Fin 2)).continuous continuous_const).inter
          ((isOpen_lt continuous_const (EuclideanSpace.proj (1 : Fin 2)).continuous).inter
            (isOpen_lt (EuclideanSpace.proj (1 : Fin 2)).continuous continuous_const)))
    have hψ₂_cd : ContDiff ℝ ∞ (fun t : ℝ => 1 - floerStep (t - L)) := by
      unfold floerStep
      exact contDiff_const.sub
        (Real.smoothTransition.contDiff.comp (((contDiff_id.sub contDiff_const).add contDiff_const).div_const 2))
    have hψ₂_bd : ∀ r ≤ k - 1, ∀ t : ℝ,
        |iteratedDeriv r (fun s => 1 - floerStep (s - L)) t| ≤ B_step := by
      intro r hr t
      have heq : (fun s => 1 - floerStep (s - L)) = fun s => (fun u => 1 - floerStep u) (s - L) := rfl
      rw [heq, iteratedDeriv_comp_sub_const (fun u => 1 - floerStep u) L r t]
      exact (hB_step r hr (t - L)).2
    have htail₂ := floerTailNorm_zero_neck_le (k := k)
      (by have : 4 ≤ k := four_le_order m₂.stage.includeData.1; omega) hL_cut₂ hB_step0
      T₂ 1 (Or.inl rfl)
      (measurePreserving_add_right volume !₂[0, -L]) (Homeomorph.addRight !₂[0, -L]).measurableEmbedding
      hT_img₂ (fun ab f h hfh => by
        simpa only [one_pow, one_mul] using
          chartWeakDerivMulti_shift' hU₂_open !₂[0, -L] ab (by rwa [hT_img₂]))
      (fun t => 1 - floerStep (t - L)) hψ₂_cd hψ₂_bd hg₂_tail hg₂_supp hg₂_eq hreg
    exact hanti.trans ((mul_le_mul_of_nonneg_left htail₂ hCa₂.le).trans_eq (by unfold gluingNeckFormNorm; ring))
  -- Combine `‖y₁‖` and `‖y₂‖`
  have hgnn : 0 ≤ gluingNeckFormNorm d A η := by
    unfold gluingNeckFormNorm chartSobolevNormVec
    exact Finset.sum_nonneg fun _ _ => ENNReal.toReal_nonneg
  rw [Prod.norm_def]
  exact max_le
    (hy₁_le.trans (mul_le_mul_of_nonneg_right
      ((le_max_left _ _).trans (le_add_of_nonneg_right zero_le_one)) hgnn))
    (hy₂_le.trans (mul_le_mul_of_nonneg_right
      ((le_max_right _ _).trans (le_add_of_nonneg_right zero_le_one)) hgnn))

end ImplicitAtlas.Impl.Full.XP.Completion.FredholmAnalysis.HoferGluing.Linear.SurjRightInvReg
end
