import ImplicitAtlas.Impl.Full.XP.Completion.FredholmAnalysis.HoferGluing.Linear.SurjRightInvReg.Neumann
import ImplicitAtlas.Impl.Full.XP.Completion.FredholmAnalysis.HoferGluing.Linear.SurjRightInvReg.MixedSpace
import ImplicitAtlas.Impl.Full.XP.Completion.FredholmAnalysis.FloerModels.Transfer
import ImplicitAtlas.Impl.Full.XP.Completion.FredholmAnalysis.FloerBridge.Basic
import ImplicitAtlas.Impl.Full.XP.Completion.FredholmAnalysis.FloerBridge.Target
import ImplicitAtlas.Impl.Full.XP.Completion.FredholmAnalysis.HoferGluing.Associativity.TripleLinear.ShiftComm
import ImplicitAtlas.Impl.Full.XP.Completion.FredholmAnalysis.FloerOperatorBound.RegularityTail.Basic
import ImplicitAtlas.Impl.Full.XP.TerminalAnalysis.RecoveredFredholm.FloerEndMap.Tube.Comp.Basic
import ImplicitAtlas.Impl.Full.XP.TerminalAnalysis.RecoveredFredholm.FloerEndMap.Topology.Basic
import ImplicitAtlas.Impl.Full.XP.TerminalAnalysis.RecoveredFredholm.FloerConnectionSection.Model.Multiplier.Basic
import ImplicitAtlas.Impl.Full.XP.TerminalAnalysis.RecoveredFredholm.FloerConnectionSection.Model.Bound.FarWeight

/-!
# Analytic error tools for the glued approximate right inverse (`GluingError`)

Provides four modular ingredients for `GluingApprox.lean`:
1. `linearMultiplier_zero_diff`: bilinear `W^{k,2}(U) → W^{k,2}(V)` bound for
   `(Φ(y 0, f y) - Φ(y 0, 0)) (g y)` via `sobolevComposition` (zero-preserving) + `linearMultiplier`.
2. `openStrip_local_identity` and `exists_glued_neck_coef`: open-strip local tube identity on
   `{y | a_s < y 1 ∧ y 1 < b_s}` (`σ = 1`) producing a single `L`-independent smooth `1`-periodic
   coefficient `Φ_neck` shared by `m₁`, `m₂`, and `d.glued` on the neck.
3. `exists_mixedTargetNorm_le_zero_tail`: for any `η ∈ mixedTargetCarrier c b₀` supported on
   `R_supp < (reflectAt b₀ z) 1` (arbitrarily wide support), bounds `mixedTargetNorm c (k-1) δ b₀ η`
   by `C * floerTailNorm (k-1) 0 c.cut (tubeExpr b₀ A (η · 1))` using `farWeightedMultiplier` at `δ = 0`.
4. Unit-box `L²`-summed `W^{m,2}` bounds relating `floerTailNorm m 0 c_cut` and unit-box Sobolev norms.
-/

noncomputable section

set_option maxHeartbeats 1500000
set_option synthInstance.maxHeartbeats 400000

namespace ImplicitAtlas.Impl.Full.XP.Completion.FredholmAnalysis.HoferGluing.Linear.SurjRightInvReg

open MeasureTheory Set Filter Topology Metric
open ImplicitAtlas.Full.EL ImplicitAtlas.Full.EL.FamilyDet ImplicitAtlas.Full.AN
open ImplicitAtlas.Impl.Full.XP.Completion.FredholmAnalysis
open ImplicitAtlas.Impl.Full.XP.Completion.FredholmAnalysis.FloerModels
  (four_le_order four_le_pred_order)
open ImplicitAtlas.Impl.Full.XP.Completion.FredholmAnalysis.FloerBridge
  (antiForm antiForm_zero antiForm_one antiForm_antilinear snd_of_antilinear)
open ImplicitAtlas.Impl.Full.XP.Completion.FredholmAnalysis.FloerOperatorBound.RegularityTail
  (coef coef_apply contDiffOn_coef coef_add_one exists_cover tubeDom isOpen_tubeDom
    baseOf w0Of w1Of pchi pchi0 pchi1 expC contDiffOn_expC mM contDiffOn_mM gG mfderiv_log
    mM_gG valT timeT axisT complexAt_const corrected_const fieldAt_const ae_restrict_of_locally)
open ImplicitAtlas.Impl.Full.XP.Completion.FredholmAnalysis.HoferGluing.Associativity.TripleLinear
  (isFloerTail_of_zero_far)
open ImplicitAtlas.Impl.Full.XP.TerminalAnalysis.RecoveredFredholm.FloerConnectionSection
open ImplicitAtlas.Impl.Full.XP.TerminalAnalysis.RecoveredFredholm.FloerConnectionSection.Model
open ImplicitAtlas.Impl.Full.XP.TerminalAnalysis.RecoveredFredholm.FloerEndMap
open ImplicitAtlas.Impl.Full.XP.TerminalAnalysis.RecoveredFredholm.FloerEndMap.Tube
open scoped Manifold ContDiff ENNReal

private theorem two_exp : IsSobolevExponent (2 : ℝ≥0∞) := ⟨by norm_num, by norm_num⟩

private theorem pt_cond {k l : ℕ} (h : l + 2 ≤ k) :
    ChartSobolevPointwiseCondition k l 2 := by
  unfold ChartSobolevPointwiseCondition
  have h2 : (2 : ℝ≥0∞).toReal = 2 := by norm_num
  have h' : (l : ℝ) + 2 ≤ k := by exact_mod_cast h
  rw [h2]; linarith

/-! ### 1. Bilinear zero-difference multiplier (`linearMultiplier_zero_diff`) -/

section BilinearZeroDiff

private theorem chartSobolevENorm_lt_top' {U : Set PlaneCoord} {k : ℕ}
    {f : PlaneCoord → ℝ} (hf : IsChartSobolev U k 2 f) :
    chartSobolevENorm U k 2 f < ⊤ := by
  obtain ⟨F, hF⟩ := hf
  unfold chartSobolevENorm
  have h2 : (2 : ℝ≥0∞).toReal = 2 := by norm_num
  rw [h2]
  refine ENNReal.rpow_lt_top_of_nonneg (by norm_num) ?_
  have hpow : chartSobolevNormPow U k 2 f ≤ chartJetNormPow U k 2 F := by
    unfold chartSobolevNormPow
    exact iInf_le_of_le F (iInf_le _ hF)
  have hfin : chartJetNormPow U k 2 F < ⊤ := by
    unfold chartJetNormPow
    rw [ENNReal.sum_lt_top]
    intro ab hab
    rw [h2]
    have hlt := (hF ab hab).2.2
    rw [eLpNorm_eq_lintegral_rpow_enorm (by norm_num) (by norm_num), h2] at hlt
    have hpow2 := ENNReal.rpow_lt_top_of_nonneg (by norm_num : (0 : ℝ) ≤ 2) hlt.ne
    rw [← ENNReal.rpow_mul, one_div_mul_cancel (by norm_num), ENNReal.rpow_one] at hpow2
    exact hpow2
  exact (lt_of_le_of_lt hpow hfin).ne

private theorem word_restrict' {U V : Set PlaneCoord} (hU : IsOpen U) (hV : IsOpen V)
    (hUV : U ⊆ V) (w : List PlaneCoord) (f g : PlaneCoord → ℝ)
    (h : chartWeakDerivWord V w f g) : chartWeakDerivWord U w f g :=
  ImplicitAtlas.Impl.Full.XP.TerminalAnalysis.RecoveredFredholm.FloerEndMap.Tube.word_restrict
    hU hV hUV w f g h

private theorem word_unique' {U : Set PlaneCoord} (hU : IsOpen U) :
    ∀ (w : List PlaneCoord) {f g₁ g₂ : PlaneCoord → ℝ},
      chartWeakDerivWord U w f g₁ → chartWeakDerivWord U w f g₂ →
      g₁ =ᵐ[volume.restrict U] g₂
  | [], _, _, _, h1, h2 => h1.symm.trans h2
  | _ :: w, _, _, _, ⟨_, hm₁, hd₁⟩, ⟨_, hm₂, hd₂⟩ =>
    chartWeakDeriv.ae_unique hU hd₁
      (ImplicitAtlas.Impl.Full.XP.TerminalAnalysis.RecoveredFredholm.Elliptic.Local.Regularity.Bootstrap.deriv_congr
        hd₂ (word_unique' hU w hm₁ hm₂).symm EventuallyEq.rfl)

private theorem ae_coord_ne (j : Fin 2) (r : ℝ) : ∀ᵐ y : PlaneCoord, y j ≠ r := by
  rw [ae_iff]
  have hsub' : ({y : PlaneCoord | ¬ y j ≠ r} : Set PlaneCoord) =
      AffineSubspace.mk' (r • planeDir j)
        (LinearMap.ker (EuclideanSpace.proj j : PlaneCoord →L[ℝ] ℝ).toLinearMap) := by
    ext y
    simp only [Set.mem_setOf_eq, not_not, SetLike.mem_coe, AffineSubspace.mem_mk'_iff_vsub_mem,
      vsub_eq_sub, LinearMap.mem_ker, ContinuousLinearMap.coe_coe]
    change y j = r ↔ (y - r • planeDir j) j = 0
    simp [planeDir, EuclideanSpace.single_apply, sub_eq_zero]
  rw [hsub']
  refine MeasureTheory.Measure.addHaar_affineSubspace volume _ fun htop => ?_
  have hmem : ((r + 1) • planeDir j : PlaneCoord) ∈ (⊤ : AffineSubspace ℝ PlaneCoord) := trivial
  rw [← htop] at hmem
  rw [AffineSubspace.mem_mk'_iff_vsub_mem, vsub_eq_sub, LinearMap.mem_ker,
    ContinuousLinearMap.coe_coe] at hmem
  change (((r + 1) • planeDir j - r • planeDir j : PlaneCoord) j) = 0 at hmem
  simp [planeDir, EuclideanSpace.single_apply] at hmem

private theorem isOpen_endStrip' (N : ℝ) : IsOpen (endStrip N) :=
  isOpen_lt continuous_const (EuclideanSpace.proj (1 : Fin 2)).continuous

private theorem word_congr' {U : Set PlaneCoord} {f₁ f₂ g : PlaneCoord → ℝ}
    (heq : f₁ =ᵐ[volume.restrict U] f₂) (w : List PlaneCoord)
    (hw : chartWeakDerivWord U w f₁ g) : chartWeakDerivWord U w f₂ g := by
  induction w generalizing g with
  | nil => exact heq.symm.trans hw
  | cons v w ih =>
    obtain ⟨a, ha, hd⟩ := hw
    exact ⟨a, ih ha, hd⟩

private theorem hasChartWeakJet_congr' {U : Set PlaneCoord} {k : ℕ}
    {f g : PlaneCoord → ℝ} (h : f =ᵐ[volume.restrict U] g) (F : ℕ × ℕ → PlaneCoord → ℝ) :
    HasChartWeakJet U k 2 f F ↔ HasChartWeakJet U k 2 g F :=
  ⟨fun hF ab hab => ⟨word_congr' h (chartDirectionWord ab) (hF ab hab).1, (hF ab hab).2⟩,
   fun hF ab hab => ⟨word_congr' h.symm (chartDirectionWord ab) (hF ab hab).1, (hF ab hab).2⟩⟩

private theorem isChartSobolev_congr' {U : Set PlaneCoord} {k : ℕ}
    {f g : PlaneCoord → ℝ} (h : f =ᵐ[volume.restrict U] g) :
    IsChartSobolev U k 2 f ↔ IsChartSobolev U k 2 g :=
  ⟨fun ⟨F, hF⟩ => ⟨F, (hasChartWeakJet_congr' h F).1 hF⟩,
   fun ⟨F, hF⟩ => ⟨F, (hasChartWeakJet_congr' h F).2 hF⟩⟩

private theorem enorm_eq_ofReal' {U : Set PlaneCoord} (_hU : IsOpen U) {k : ℕ}
    {f : PlaneCoord → ℝ} (hf : IsChartSobolev U k 2 f) :
    chartSobolevENorm U k 2 f = ENNReal.ofReal (chartSobolevNorm U k 2 f) := by
  unfold chartSobolevNorm
  exact (ENNReal.ofReal_toReal (chartSobolevENorm_lt_top' hf).ne).symm

private theorem sobolev_restrict' {U V : Set PlaneCoord} (hV : IsOpen V) (hVU : V ⊆ U) {k : ℕ}
    {f : PlaneCoord → ℝ} (hf : IsChartSobolev U k 2 f) : IsChartSobolev V k 2 f :=
  ImplicitAtlas.Full.EL.Impl.SobolevSectionsBanach.Algebra.isChartSobolevVec_restrict
    (ι := Unit) U V hV hVU k 2 (f := fun x _ => f x) (fun _ => hf) ()

private theorem enorm_restrict' {U V : Set PlaneCoord} (hU : IsOpen U) (hV : IsOpen V)
    (hVU : V ⊆ U) {k : ℕ} {f : PlaneCoord → ℝ} (hf : IsChartSobolev U k 2 f) :
    chartSobolevENorm V k 2 f ≤ chartSobolevENorm U k 2 f := by
  rw [enorm_eq_ofReal' hV (sobolev_restrict' hV hVU hf), enorm_eq_ofReal' hU hf]
  exact ENNReal.ofReal_le_ofReal
    (ImplicitAtlas.Full.EL.Impl.SobolevSectionsBanach.Algebra.chartSobolevNorm_restrict hVU hf)

private theorem sobolev_const_mul' {U : Set PlaneCoord} {k : ℕ} (c : ℝ) {f : PlaneCoord → ℝ}
    (hf : IsChartSobolev U k 2 f) : IsChartSobolev U k 2 (fun x => c * f x) := by
  obtain ⟨F, hF⟩ := hf
  exact ⟨_, ImplicitAtlas.Full.EL.Impl.SobolevChartBanach.smulJet U k 2 c f F hF⟩

private theorem enorm_const_mul' {U : Set PlaneCoord} (hU : IsOpen U) {k : ℕ} (c : ℝ)
    {f : PlaneCoord → ℝ} (hf : IsChartSobolev U k 2 f) :
    chartSobolevENorm U k 2 (fun x => c * f x) =
      ENNReal.ofReal |c| * chartSobolevENorm U k 2 f := by
  rw [enorm_eq_ofReal' hU (sobolev_const_mul' c hf), enorm_eq_ofReal' hU hf,
    ImplicitAtlas.Full.EL.Impl.SobolevSectionsBanach.Algebra.chartNorm_smul U hU k 2
      two_exp c f hf,
    ENNReal.ofReal_mul (abs_nonneg c)]

private theorem chartSobolev_zero' {U : Set PlaneCoord} {k : ℕ} :
    IsChartSobolev U k 2 (fun _ => (0 : ℝ)) := by
  refine ⟨fun _ _ => 0, fun ab _ => ⟨?_, aestronglyMeasurable_const, ?_⟩⟩
  · unfold chartWeakDerivMulti
    generalize chartDirectionWord ab = w
    induction w with
    | nil => exact EventuallyEq.rfl
    | cons v w ih => exact ⟨fun _ => 0, ih, Seminorm.weakDeriv_zero U v⟩
  · show eLpNorm (0 : PlaneCoord → ℝ) 2 (volume.restrict U) < ⊤
    rw [eLpNorm_zero]; exact ENNReal.zero_lt_top

private theorem chartSobolevENorm_zero' {U : Set PlaneCoord} (hU : IsOpen U) {k : ℕ} :
    chartSobolevENorm U k 2 (fun _ => (0 : ℝ)) = 0 := by
  rw [enorm_eq_ofReal' hU chartSobolev_zero']
  have h0 : chartSobolevNorm U k 2 (fun _ => (0 : ℝ)) = 0 := by
    have := ImplicitAtlas.Full.EL.Impl.SobolevSectionsBanach.Algebra.chartNorm_smul U hU k 2
      two_exp 0 (fun _ => (0 : ℝ)) chartSobolev_zero'
    simpa using this
  rw [h0, ENNReal.ofReal_zero]

private theorem chartSobolevENorm_congr' {U : Set PlaneCoord} (_hU : IsOpen U) {k : ℕ}
    {f g : PlaneCoord → ℝ} (h : f =ᵐ[volume.restrict U] g) :
    chartSobolevENorm U k 2 f = chartSobolevENorm U k 2 g := by
  unfold chartSobolevENorm chartSobolevNormPow
  congr 1
  exact iInf_congr fun F => iInf_congr_Prop (hasChartWeakJet_congr' h F) fun _ => rfl

/-- Bilinear zero-difference multiplier: for smooth `Φ(t, v) : (Fin m → ℝ) →L[ℝ] (Fin l → ℝ)`,
`(Φ(y 0, f y) - Φ(y 0, 0)) (g y)` satisfies a `W^{k,2}(V)` bound proportional to
`‖f‖_{W^{k,2}(U)} * ‖g‖_{W^{k,2}(U)}`. -/
theorem linearMultiplier_zero_diff
    (n m l k : ℕ) (hk : 4 ≤ k) (U V : Set PlaneCoord) (hU : IsOpen U) (hV : IsOpen V)
    (hVU : IsChartRelCompact V U)
    (W K : Set (ℝ × (Fin n → ℝ))) (hW : IsOpen W) (hK : IsCompact K) (hKW : K ⊆ W)
    (hK0 : ∀ q ∈ K, (q.1, (0 : Fin n → ℝ)) ∈ K)
    (Φ : ℝ × (Fin n → ℝ) → (Fin m → ℝ) →L[ℝ] (Fin l → ℝ)) (hΦ : ContDiffOn ℝ ∞ Φ W)
    (R : ℝ≥0∞) (hR : R ≠ ⊤) :
    ∃ C : ℝ≥0∞, C ≠ ⊤ ∧
      ∀ (f : PlaneCoord → Fin n → ℝ) (g : PlaneCoord → Fin m → ℝ),
        ContinuousOn f U →
        (∀ y ∈ U, ∀ s ∈ Set.Icc (0 : ℝ) 1, (y 0, s • f y) ∈ K) →
        (∑ i, chartSobolevENorm U k 2 (fun y => f y i)) ≤ R →
        (∀ i, IsChartSobolev U k 2 (fun y => g y i)) →
        (∀ j, IsChartSobolev V k 2 (fun y => (Φ (y 0, f y) - Φ (y 0, 0)) (g y) j)) ∧
        (∑ j, chartSobolevENorm V k 2 (fun y => (Φ (y 0, f y) - Φ (y 0, 0)) (g y) j)) ≤
          C * (∑ i, chartSobolevENorm U k 2 (fun y => f y i)) *
            (∑ i, chartSobolevENorm U k 2 (fun y => g y i)) := by
  -- Two nested intermediate open sets `V ⋐ V'' ⋐ V' ⋐ U`
  obtain ⟨δ₁, hδ₁, hsub₁⟩ := hVU.1.exists_cthickening_subset_open hU hVU.2
  set V' : Set PlaneCoord := thickening δ₁ (closure V) with hV'def
  have hV'o : IsOpen V' := isOpen_thickening
  have hV'U : V' ⊆ U := (thickening_subset_cthickening _ _).trans hsub₁
  have hVV' : IsChartRelCompact V V' := ⟨hVU.1, self_subset_thickening hδ₁ _⟩
  have hV'rel : IsChartRelCompact V' U :=
    ⟨hVU.1.cthickening.of_isClosed_subset isClosed_closure
        (closure_thickening_subset_cthickening _ _),
      (closure_thickening_subset_cthickening _ _).trans hsub₁⟩
  obtain ⟨δ₂, hδ₂, hsub₂⟩ := hVV'.1.exists_cthickening_subset_open hV'o hVV'.2
  set V'' : Set PlaneCoord := thickening δ₂ (closure V) with hV''def
  have hV''o : IsOpen V'' := isOpen_thickening
  have hV''V' : V'' ⊆ V' := (thickening_subset_cthickening _ _).trans hsub₂
  have hV''U : V'' ⊆ U := hV''V'.trans hV'U
  have hVV'' : IsChartRelCompact V V'' := ⟨hVV'.1, self_subset_thickening hδ₂ _⟩
  have hV''rel : IsChartRelCompact V'' V' :=
    ⟨hVV'.1.cthickening.of_isClosed_subset isClosed_closure
        (closure_thickening_subset_cthickening _ _),
      (closure_thickening_subset_cthickening _ _).trans hsub₂⟩
  -- Flatten `Φ(t, v) - Φ(t, 0)` into `Fin (l * m) → ℝ`
  let Ψ : ℝ × (Fin n → ℝ) → Fin (l * m) → ℝ := fun q p =>
    let ji := finProdFinEquiv.symm p
    (Φ q - Φ (q.1, 0)) (Pi.single ji.2 1) ji.1
  have hW₀ : IsOpen (W ∩ (fun q : ℝ × (Fin n → ℝ) => (q.1, (0 : Fin n → ℝ))) ⁻¹' W) :=
    hW.inter (hW.preimage (continuous_fst.prod_mk continuous_const))
  have hΨ_cd : ContDiffOn ℝ ∞ Ψ
      (W ∩ (fun q : ℝ × (Fin n → ℝ) => (q.1, (0 : Fin n → ℝ))) ⁻¹' W) := by
    refine contDiffOn_pi.2 fun p => ?_
    set ji := finProdFinEquiv.symm p
    have h1 : ContDiffOn ℝ ∞ (fun q : ℝ × (Fin n → ℝ) => Φ q)
        (W ∩ (fun q : ℝ × (Fin n → ℝ) => (q.1, (0 : Fin n → ℝ))) ⁻¹' W) :=
      hΦ.mono inter_subset_left
    have h2 : ContDiffOn ℝ ∞ (fun q : ℝ × (Fin n → ℝ) => Φ (q.1, 0))
        (W ∩ (fun q : ℝ × (Fin n → ℝ) => (q.1, (0 : Fin n → ℝ))) ⁻¹' W) :=
      hΦ.comp (contDiff_fst.prod contDiff_const).contDiffOn fun _ hq => hq.2
    exact ((ContinuousLinearMap.proj ji.1).comp
      (ContinuousLinearMap.apply ℝ (Fin l → ℝ) (Pi.single ji.2 (1 : ℝ)))).contDiff.comp_contDiffOn
      (h1.sub h2)
  have hKW₀ : K ⊆ W ∩ (fun q : ℝ × (Fin n → ℝ) => (q.1, (0 : Fin n → ℝ))) ⁻¹' W :=
    fun q hq => ⟨hKW hq, hKW (hK0 q hq)⟩
  -- Step A: zero-preserving `sobolevComposition` for `Ψ` on `U → V'`
  obtain ⟨C₁, hC₁_top, hcomp⟩ := Comp.sobolevComposition n (l * m) k hk
    U V' hU hV'o hV'rel _ K hW₀ hK hKW₀ Ψ hΨ_cd R hR
  -- Step B: Sobolev embedding on `V' → V''`
  obtain ⟨Ce, hCe_pos, hemb⟩ :=
    ImplicitAtlas.Impl.Full.XP.TerminalAnalysis.RecoveredFredholm.FloerEndMap.Topo.embed
      (k := k) hV'o hV''o hV''rel hk
  -- Step C: `linearMultiplier` for the bilinear matrix-vector product on `V'' → V`
  let B : ℝ × (Fin (l * m) → ℝ) → (Fin m → ℝ) →L[ℝ] (Fin l → ℝ) := fun q =>
    { toFun := fun v j => ∑ i : Fin m, q.2 (finProdFinEquiv (j, i)) * v i
      map_add' := fun v w => by
        ext j; simp only [Pi.add_apply, mul_add, Finset.sum_add_distrib]
      map_smul' := fun r v => by
        ext j; simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply, Finset.mul_sum]
        refine Finset.sum_congr rfl fun i _ => by ring
      cont := by
        refine continuous_pi fun j => ?_
        dsimp only
        exact continuous_finset_sum _ fun i _ => continuous_const.mul (continuous_apply i) }
  have hB_cd : ContDiffOn ℝ ∞ B Set.univ := by
    refine contDiffOn_clm_apply.2 fun v => contDiffOn_pi.2 fun j => ?_
    change ContDiffOn ℝ ∞ (fun q : ℝ × (Fin (l * m) → ℝ) =>
      ∑ i : Fin m, q.2 (finProdFinEquiv (j, i)) * v i) Set.univ
    exact ContDiffOn.sum fun i _ =>
      (((contDiff_apply ℝ ℝ (finProdFinEquiv (j, i))).comp contDiff_snd).contDiffOn).mul
        contDiffOn_const
  -- Compact set `K_B` for `V''`
  have hK_fst : IsCompact ((fun y : PlaneCoord => y 0) '' closure V'') :=
    hV''rel.1.image (EuclideanSpace.proj (0 : Fin 2) : PlaneCoord →L[ℝ] ℝ).continuous
  set K_B : Set (ℝ × (Fin (l * m) → ℝ)) :=
    ((fun y : PlaneCoord => y 0) '' closure V'') ×ˢ closedBall (0 : Fin (l * m) → ℝ) Ce with hKB
  have hK_Bc : IsCompact K_B := hK_fst.prod (isCompact_closedBall _ _)
  obtain ⟨C₂, hC₂_top, hmul⟩ := Multiplier.linearMultiplier (l * m) m l k hk
    V'' V hV''o hV hVV'' Set.univ K_B isOpen_univ hK_Bc (subset_univ _) B hB_cd 1
    ENNReal.one_ne_top
  refine ⟨C₂ * C₁, ENNReal.mul_ne_top hC₂_top hC₁_top, fun f g hf hKf hfn hg => ?_⟩
  have hKf₀ : ∀ y ∈ U, (y 0, f y) ∈ K := fun y hy => by
    simpa using hKf y hy 1 ⟨zero_le_one, le_rfl⟩
  obtain ⟨hM_sob, hM_leC₁, hM_zero⟩ := hcomp f hf hKf₀ hfn
  have hΨ0 : ∀ y ∈ U, Ψ (y 0, 0) = 0 := fun y _ => by
    ext p; simp [Ψ]
  have hM_bound : (∑ p, chartSobolevENorm V' k 2 (fun y => Ψ (y 0, f y) p)) ≤
      C₁ * ∑ i, chartSobolevENorm U k 2 (fun y => f y i) := hM_zero hΨ0 hKf
  -- Matrix representation identity: `B (y 0, Ψ (y 0, f y)) (g y) = (Φ (y 0, f y) - Φ (y 0, 0)) (g y)`
  have hB_eq : ∀ y, B (y 0, Ψ (y 0, f y)) (g y) = (Φ (y 0, f y) - Φ (y 0, 0)) (g y) := by
    intro y
    have hgv : g y = ∑ i : Fin m, g y i • (Pi.single i 1 : Fin m → ℝ) := by
      ext i; simp [Finset.sum_apply, Pi.single_apply]
    ext j
    conv_rhs => rw [hgv]
    simp only [map_sum, _root_.map_smul, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, B,
      ContinuousLinearMap.coe_mk', LinearMap.coe_mk, AddHom.coe_mk, Ψ,
      Equiv.symm_apply_apply]
    refine Finset.sum_congr rfl fun i _ => by ring
  set S : ℝ≥0∞ := ∑ p, chartSobolevENorm V' k 2 (fun y => Ψ (y 0, f y) p) with hSdef
  have hS_ne_top : S ≠ ⊤ := (lt_of_le_of_lt hM_leC₁ (lt_top_iff_ne_top.2 hC₁_top)).ne
  have hM_cont : ContinuousOn (fun y => Ψ (y 0, f y)) V' := by
    refine hΨ_cd.continuousOn.comp
      ((EuclideanSpace.proj (0 : Fin 2) : PlaneCoord →L[ℝ] ℝ).continuous.continuousOn.prod
        (hf.mono hV'U))
      fun y hy => hKW₀ (hKf₀ y (hV'U hy))
  by_cases hS0 : S = 0
  · -- `S = 0` ⇒ `Ψ (y 0, f y) = 0` everywhere on `V''` (by `Topo.embed`), hence on `V`
    have hM_zero_V : ∀ y ∈ V, Ψ (y 0, f y) = 0 := by
      intro y hy
      have hyV'' : y ∈ V'' := subset_closure.trans hVV''.2 <| hy
      ext p
      have hp0 : chartSobolevENorm V' k 2 (fun z => Ψ (z 0, f z) p) ≤ ENNReal.ofReal 0 := by
        rw [ENNReal.ofReal_zero]
        have := Finset.single_le_sum (f := fun p => chartSobolevENorm V' k 2 (fun z => Ψ (z 0, f z) p))
          (fun _ _ => zero_le _) (Finset.mem_univ p)
        exact this.trans hS0.le
      have hbd := hemb (fun z => Ψ (z 0, f z) p)
        ((continuous_apply p).comp_continuousOn hM_cont) 0 le_rfl hp0 y hyV''
      simp only [mul_zero, abs_nonpos_iff] at hbd
      exact hbd
    have hzero_V : ∀ j, (fun y => (Φ (y 0, f y) - Φ (y 0, 0)) (g y) j) =ᵐ[volume.restrict V]
        fun _ => (0 : ℝ) := fun j => by
      filter_upwards [ae_restrict_mem hV.measurableSet] with y hy
      rw [← hB_eq y, hM_zero_V y hy]
      simp [B]
    refine ⟨fun j => ?_, ?_⟩
    · exact (isChartSobolev_congr' (hzero_V j)).2 chartSobolev_zero'
    · have hsum0 : (∑ j, chartSobolevENorm V k 2
          (fun y => (Φ (y 0, f y) - Φ (y 0, 0)) (g y) j)) = 0 :=
        Finset.sum_eq_zero fun j _ => by
          rw [chartSobolevENorm_congr' hV (hzero_V j), chartSobolevENorm_zero' hV]
      rw [hsum0]; exact zero_le _
  · -- `0 < S < ⊤`: normalize `M̃ := S.toReal⁻¹ • (Ψ ∘ f)`
    have hSpos : 0 < S.toReal := ENNReal.toReal_pos hS0 hS_ne_top
    set c : ℝ := S.toReal with hc
    set Mtilde : PlaneCoord → Fin (l * m) → ℝ := fun y => c⁻¹ • Ψ (y 0, f y) with hMt
    have hMt_cont : ContinuousOn Mtilde V'' :=
      continuousOn_const.smul (hM_cont.mono hV''V')
    have hMt_enorm : ∀ p, chartSobolevENorm V' k 2 (fun y => Mtilde y p) =
        ENNReal.ofReal |c⁻¹| * chartSobolevENorm V' k 2 (fun y => Ψ (y 0, f y) p) := fun p =>
      enorm_const_mul' hV'o c⁻¹ (hM_sob p)
    have hMt_sum_V' : (∑ p, chartSobolevENorm V' k 2 (fun y => Mtilde y p)) = 1 := by
      simp_rw [hMt_enorm, ← Finset.mul_sum]
      rw [abs_of_pos (inv_pos.2 hSpos), ← hSdef, ← ENNReal.ofReal_toReal hS_ne_top,
        ← ENNReal.ofReal_mul (inv_nonneg.2 hSpos.le), inv_mul_cancel₀ hSpos.ne', ENNReal.ofReal_one]
    have hMt_sum_V'' : (∑ p, chartSobolevENorm V'' k 2 (fun y => Mtilde y p)) ≤ 1 := by
      rw [← hMt_sum_V']
      exact Finset.sum_le_sum fun p _ =>
        enorm_restrict' hV'o hV''o hV''V' (sobolev_const_mul' c⁻¹ (hM_sob p))
    have hMt_K : ∀ y ∈ V'', (y 0, Mtilde y) ∈ K_B := by
      intro y hy
      refine ⟨⟨y, subset_closure hy, rfl⟩, ?_⟩
      rw [mem_closedBall_zero_iff, pi_norm_le_iff_of_nonneg hCe_pos.le]
      intro p
      have hp1 : chartSobolevENorm V' k 2 (fun z => Mtilde z p) ≤ ENNReal.ofReal 1 := by
        rw [ENNReal.ofReal_one, ← hMt_sum_V']
        exact Finset.single_le_sum (f := fun p => chartSobolevENorm V' k 2 (fun z => Mtilde z p))
          (fun _ _ => zero_le _) (Finset.mem_univ p)
      have hbd := hemb (fun z => Mtilde z p)
        ((continuous_apply p).comp_continuousOn (continuousOn_const.smul hM_cont)) 1 zero_le_one hp1 y hy
      simpa only [mul_one, Real.norm_eq_abs] using hbd
    have hg_V'' : ∀ i, IsChartSobolev V'' k 2 (fun y => g y i) := fun i =>
      sobolev_restrict' hV''o hV''U (hg i)
    obtain ⟨hB_sob, hB_bd⟩ := hmul Mtilde g hMt_cont hMt_K hMt_sum_V'' hg_V''
    have hscale : ∀ y j, (Φ (y 0, f y) - Φ (y 0, 0)) (g y) j =
        c * B (y 0, Mtilde y) (g y) j := by
      intro y j
      rw [← hB_eq y]
      change (∑ i : Fin m, Ψ (y 0, f y) (finProdFinEquiv (j, i)) * g y i) =
        c * ∑ i : Fin m, (c⁻¹ * Ψ (y 0, f y) (finProdFinEquiv (j, i))) * g y i
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [← mul_assoc, ← mul_assoc, mul_inv_cancel₀ hSpos.ne', one_mul]
    refine ⟨fun j => ?_, ?_⟩
    · simp_rw [hscale]
      exact sobolev_const_mul' c (hB_sob j)
    · simp_rw [hscale, enorm_const_mul' hV c (hB_sob _), ← Finset.mul_sum]
      rw [abs_of_pos hSpos, ENNReal.ofReal_toReal hS_ne_top]
      calc S * ∑ j, chartSobolevENorm V k 2 (fun y => B (y 0, Mtilde y) (g y) j)
          ≤ S * (C₂ * ∑ i, chartSobolevENorm V'' k 2 (fun y => g y i)) :=
            mul_le_mul_left' hB_bd S
        _ ≤ S * (C₂ * ∑ i, chartSobolevENorm U k 2 (fun y => g y i)) :=
            mul_le_mul_left' (mul_le_mul_left'
              (Finset.sum_le_sum fun i _ => enorm_restrict' hU hV''o hV''U (hg i)) C₂) S
        _ = C₂ * S * ∑ i, chartSobolevENorm U k 2 (fun y => g y i) := by ring
        _ ≤ C₂ * (C₁ * ∑ i, chartSobolevENorm U k 2 (fun y => f y i)) *
              ∑ i, chartSobolevENorm U k 2 (fun y => g y i) :=
            mul_le_mul_right' (mul_le_mul_left' hM_bound C₂) _
        _ = C₂ * C₁ * (∑ i, chartSobolevENorm U k 2 (fun y => f y i)) *
              ∑ i, chartSobolevENorm U k 2 (fun y => g y i) := by ring

end BilinearZeroDiff

/-! ### 2. Open-strip local tube identity and `L`-independent glued neck coefficient -/

section OpenStripIdentity

/-- Cross-input equality of `FloerConnectionData.corrected` when two `FloerCylinderInput`s share
the same target manifold `T` and have equal almost complex structure at `s₁` and `s₂`. -/
theorem corrected_eq_of_J_eq {T : FloerTarget}
    {F₁ F₂ : FloerCylinderInput} (hT₁ : F₁.target = T) (hT₂ : F₂.target = T)
    (C₁ : FloerConnectionData F₁) (C₂ : FloerConnectionData F₂)
    {s₁ s₂ : ℝ} (hJ : HEq (F₁.path.J s₁) (F₂.path.J s₂))
    (a : T.M) {y : T.E}
    (hy₁ : (hT₁ ▸ y : F₁.target.E) ∈ (F₁.localChart (hT₁ ▸ a)).target) :
    HEq (C₁.corrected s₁ (hT₁ ▸ a) (hT₁ ▸ y)) (C₂.corrected s₂ (hT₂ ▸ a) (hT₂ ▸ y)) := by
  cases F₁ with | mk T₁ p₁ q₁ path₁ map₁ k₁ δ₁ sm₁ =>
  cases F₂ with | mk T₂ p₂ q₂ path₂ map₂ k₂ δ₂ sm₂ =>
  dsimp only at hT₁ hT₂ hJ hy₁ ⊢
  cases hT₁; cases hT₂
  have hJ' : path₁.J s₁ = path₂.J s₂ := eq_of_heq hJ
  let X₁ : FloerCylinderInput := ⟨T, p₁, q₁, path₁, map₁, k₁, δ₁, sm₁⟩
  let X₂ : FloerCylinderInput := ⟨T, p₂, q₂, path₂, map₂, k₂, δ₂, sm₂⟩
  haveI : FiniteDimensional ℝ T.E := T.σ.finite
  have hcomp : X₁.complexAt s₁ a = X₂.complexAt s₂ a := by
    funext z; simp only [FloerCylinderInput.complexAt, FloerCylinderInput.localChart,
      FloerCylinderInput.toCoords, FloerCylinderInput.fromCoords, X₁, X₂, hJ']
  have hmet : X₁.metricAt s₁ a = X₂.metricAt s₂ a := by
    funext z v w; simp only [FloerCylinderInput.metricAt, FloerCylinderInput.floerMetric,
      FloerCylinderInput.localChart, FloerCylinderInput.fromCoords, X₁, X₂, hJ']
  have hlc : C₁.lc s₁ a y = C₂.lc s₂ a y := by
    ext u v
    refine Connection.connection_unique X₁ (Connection.gAt X₁ s₁ a y) (Connection.gAt_symm X₁ s₁ a hy₁)
      (fun _ hv => Connection.gAt_pos X₁ s₁ a hy₁ hv) (fun u v => C₁.lc s₁ a y u v)
      (fun u v => C₂.lc s₂ a y u v) (C₁.symmetric s₁ a y hy₁) (C₂.symmetric s₂ a y hy₁)
      (fun u p q => ?_) u v
    simp only [← Connection.metricAt_eq X₁ s₁ a hy₁]
    rw [← C₁.metric s₁ a y hy₁, hmet, ← C₂.metric s₂ a y hy₁]
  refine heq_of_eq (ContinuousLinearMap.ext fun v => ContinuousLinearMap.ext fun w => ?_)
  change (C₁.corrected s₁ a y v) w = (C₂.corrected s₂ a y v) w
  rw [FloerConnectionData.corrected_apply, FloerConnectionData.corrected_apply]
  change (1 / 2 : ℝ) • (C₁.lc s₁ a y v w - X₁.complexAt s₁ a y
      (fderiv ℝ (X₁.complexAt s₁ a) y v w + C₁.lc s₁ a y v (X₁.complexAt s₁ a y w))) =
    (1 / 2 : ℝ) • (C₂.lc s₂ a y v w - X₂.complexAt s₂ a y
      (fderiv ℝ (X₂.complexAt s₂ a) y v w + C₂.lc s₂ a y v (X₂.complexAt s₂ a y w)))
  rw [hcomp, hlc]

/-- Open-strip local tube identity (with `σ = 1`, no reflection) expressing the tube coordinates of
`η y (planeDir d)` via `RegularityTail.coef C_ref a A s0 1 d`, where `m_ref` is any reference
`FloerModelledDatum` with the same target manifold `T` and matching `(J, H)` on the strip. -/
theorem openStrip_local_identity
    {T : FloerTarget} {q_end : FloerEnd T}
    {p_r q_r : FloerEnd T} {k_r : ℕ} {δ_r : ℝ}
    (m_ref : FloerModelledDatum T p_r q_r k_r δ_r)
    (C_ref : FloerConnectionData m_ref.stage.includeData.1.raw) (s0 : ℝ)
    {p_x q_x : FloerEnd T} {k_x : ℕ} {δ_x : ℝ}
    (m_x : FloerModelledDatum T p_x q_x k_x δ_x)
    (C : FloerConnectionData m_x.stage.includeData.1.raw)
    (A : FloerTube q_end)
    (ξ : FloerAlong m_x.stage.includeData.1.raw) (η : FloerForms m_x.stage.includeData.1.raw)
    (hw : FloerWeakEquation C .trajectory ξ η) (d : Fin 2)
    (S : Set PlaneCoord) (hS_open : IsOpen S)
    (hS_in : ∀ y ∈ S, m_x.stage.includeData.1.raw.map.u ((y 0 : FloerTime), y 1) ∈ A.image (y 0 : FloerTime))
    (hS_J : ∀ y ∈ S, m_x.stage.includeData.1.raw.path.J (y 1) = m_ref.stage.includeData.1.raw.path.J s0)
    (hS_H : ∀ y ∈ S, m_x.stage.includeData.1.raw.path.H (y 1) = m_ref.stage.includeData.1.raw.path.H s0)
    (ξ' : FloerAlong m_x.stage.includeData.1.raw) (hξξ' : ∀ᵐ y ∂(volume.restrict S), ξ' y = ξ y)
    (hξ'loc : m_x.stage.includeData.1.raw.IsLocalSobolev m_x.stage.includeData.1.raw.k ξ')
    (G : Fin A.n → ℕ × ℕ → PlaneCoord → ℝ)
    (hG : ∀ i, ∀ ab ∈ chartMultiIndices m_x.stage.includeData.1.raw.k,
      chartWeakDerivMulti S ab
        (fun y => mfderiv T.I 𝓘(ℝ, Fin A.n → ℝ)
          (A.log (y 0 : FloerTime)) (m_x.stage.includeData.1.raw.liftMap y) (ξ' y) i)
        (G i ab))
    (hwC : ContDiffOn ℝ 2 (fun y : PlaneCoord =>
      A.log (y 0 : FloerTime) (m_x.stage.includeData.1.raw.liftMap y)) S)
    (a : T.M) (O : Set PlaneCoord) (hO : IsOpen O) (hOS : O ⊆ S)
    (hOW : ∀ y ∈ O,
      (y 0, A.log (y 0 : FloerTime) (m_x.stage.includeData.1.raw.liftMap y)) ∈
        tubeDom (F := m_ref.stage.includeData.1.raw) a A)
    (y1 : PlaneCoord) (hy1 : y1 ∈ O) :
    ∃ r > 0, ∀ᵐ y ∂(volume.restrict (ball y1 r)),
      (mfderiv T.I 𝓘(ℝ, Fin A.n → ℝ)
        (A.log (y 0 : FloerTime))
        (m_x.stage.includeData.1.raw.liftMap y) (η y (planeDir d)) : Fin A.n → ℝ) =
      coef C_ref a A s0 1 d
        (y 0, Fin.append
          (A.log (y 0 : FloerTime) (m_x.stage.includeData.1.raw.liftMap y))
          (Fin.append
            (fderiv ℝ (fun z => A.log (z 0 : FloerTime)
              (m_x.stage.includeData.1.raw.liftMap z)) y (planeDir 0))
            (fderiv ℝ (fun z => A.log (z 0 : FloerTime)
              (m_x.stage.includeData.1.raw.liftMap z)) y (planeDir 1))))
        (Fin.append (fun i => G i (0, 0) y)
          (Fin.append (fun i => G i (1, 0) y) (fun i => G i (0, 1) y))) := by
  let X : FloerCylinderInput := m_x.stage.includeData.1.raw
  let X_r : FloerCylinderInput := m_ref.stage.includeData.1.raw
  have hk : 6 ≤ X.k := X.small.1
  haveI := T.σ.manifold
  haveI := T.σ.finite
  haveI : T.I.Boundaryless := ⟨T.boundaryless⟩
  set w : PlaneCoord → Fin A.n → ℝ := fun y => A.log (y 0 : FloerTime) (X.liftMap y) with hwdef
  set χ : PlaneCoord → Fin A.n → ℝ := fun y =>
    mfderiv T.I 𝓘(ℝ, Fin A.n → ℝ) (A.log (y 0 : FloerTime)) (X.liftMap y) (ξ' y) with hχdef
  -- Find a small ball `B = ball y1 r' ⊆ O` on which `X.liftMap` stays in `localChart a` and `χ` is `W^{k,2}`
  have hmem_y1 : (y1 0, w y1) ∈ tubeDom (F := X_r) a A := hOW y1 hy1
  obtain ⟨r, hr, hsub⟩ := Metric.isOpen_iff.1 hO y1 hy1
  set r' : ℝ := r / 2 with hr'
  have hr'0 : 0 < r' := by positivity
  have hcl : closedBall y1 r' ⊆ O := (closedBall_subset_ball (by rw [hr']; linarith)).trans hsub
  set B : Set PlaneCoord := ball y1 r' with hBdef
  have hBO : B ⊆ O := ball_subset_closedBall.trans hcl
  have hBS : B ⊆ S := hBO.trans hOS
  have hBo : IsOpen B := isOpen_ball
  have hexp : ∀ y ∈ S, A.exp (y 0 : FloerTime) (w y) = X.liftMap y := fun y hy =>
    (A.exp_log (y 0 : FloerTime) (X.liftMap y) (hS_in y hy)).2
  have hin : X.map.inPatch a B := fun z hz => by
    have hO' := hOW z (hcl (closure_ball_subset_closedBall hz))
    have h2 : A.exp (z 0 : FloerTime) (w z) ∈ (extChartAt T.I a).source := hO'.2
    rwa [hexp z (hOS (hcl (closure_ball_subset_closedBall hz)))] at h2
  set e : T.E ≃L[ℝ] (Fin A.n → ℝ) := (A.frame 0).symm with he
  let P : FloerPatch X := ⟨a, A.n, e, B, isOpen_ball,
    (isCompact_closedBall _ _).of_isClosed_subset isClosed_closure closure_ball_subset_closedBall, hin⟩
  have hξP_sob : ∀ j, IsChartSobolev B X.k 2 (fun y => P.expr ξ' y j) := hξ'loc P
  have hrepP : ∀ j : Fin A.n, ∃ R : PlaneCoord → ℝ, ContDiffOn ℝ (1 : ℕ) R B ∧
      (fun y => P.expr ξ' y j) =ᵐ[volume.restrict B] R := fun j =>
    ImplicitAtlas.Impl.Full.XP.TerminalAnalysis.RecoveredFredholm.LocalChart.Representative.representativeEmbedding
      B hBo X.k 1 2 two_exp (pt_cond (by omega)) _ (hξP_sob j)
  choose RP hRPc hRPae using hrepP
  set vt : PlaneCoord → T.E := fun y => e.symm (fun j => RP j y) with hvtdef
  have hvtC : ContDiffOn ℝ 1 vt B :=
    e.symm.contDiff.comp_contDiffOn (contDiffOn_pi.2 fun j => (hRPc j).of_le (by norm_num))
  have hvB : ∀ᵐ y ∂(volume.restrict B), ξ y = ξ' y :=
    (ae_restrict_of_ae_restrict_of_subset hBS hξξ').mono fun y hy => hy.symm
  have hvBeq : ∀ᵐ y ∂(volume.restrict B), P.vCoord ξ y = vt y := by
    filter_upwards [hvB, ae_all_iff.2 hRPae] with y h1 h2
    have h3 : (fun j => e (X.toCoords a (X.liftMap y) (ξ' y)) j) = fun j => RP j y := funext h2
    have h4 : X.toCoords a (X.liftMap y) (ξ' y) = vt y := by
      dsimp only [vt]; rw [← h3, e.symm_apply_apply]
    show X.toCoords a (X.liftMap y) (ξ y) = vt y
    rw [h1, h4]
  set bs : PlaneCoord → ℝ × (Fin A.n → ℝ) := fun y => (y 0, w y) with hbs
  have hbsC : ContDiffOn ℝ 2 bs B :=
    (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).contDiff.contDiffOn.prod (hwC.mono hBS)
  have hbsm : MapsTo bs B (tubeDom (F := X_r) a A) := fun y hy => hOW y (hBO hy)
  set uc : PlaneCoord → T.E := fun y => expC (F := X_r) a A (bs y) with huc
  set χt : PlaneCoord → Fin A.n → ℝ := fun y => gG (F := X_r) a A (bs y) (vt y) with hχtdef
  have hucC : ContDiffOn ℝ 1 uc B :=
    (((contDiffOn_expC (F := X_r) a A).of_le (m := 2) (WithTop.coe_le_coe.2 le_top)).comp
      hbsC hbsm).of_le (by norm_num)
  have hMC : ContDiffOn ℝ 1 (fun y => mM (F := X_r) a A (bs y)) B :=
    (((contDiffOn_mM (F := X_r) a A).of_le (m := 2) (WithTop.coe_le_coe.2 le_top)).comp
      hbsC hbsm).of_le (by norm_num)
  have hGC : ContDiffOn ℝ 1 (fun y => gG (F := X_r) a A (bs y)) B :=
    (((FloerOperatorBound.RegularityTail.contDiffOn_gG (F := X_r) a A).of_le (m := 2)
      (WithTop.coe_le_coe.2 le_top)).comp hbsC hbsm).of_le (by norm_num)
  have hχtC : ContDiffOn ℝ 1 χt B := hGC.clm_apply hvtC
  have hvt_mM : ∀ y ∈ B, vt y = mM (F := X_r) a A (bs y) (χt y) := fun y hy =>
    (mM_gG (F := X_r) a A (hOW y (hBO hy)) (vt y)).symm
  have hχG : ∀ y ∈ B, ∀ v : T.E,
      (mfderiv T.I 𝓘(ℝ, Fin A.n → ℝ) (A.log (y 0 : FloerTime)) (X.liftMap y) v : Fin A.n → ℝ) =
      gG (F := X_r) a A (bs y) (X.toCoords a (X.liftMap y) v) := by
    intro y hy v
    have h := mfderiv_log (F := X_r) a A (hOW y (hBO hy))
    change ∀ v : T.E, (mfderiv T.I 𝓘(ℝ, Fin A.n → ℝ) (A.log (y 0 : FloerTime))
      (A.exp (y 0 : FloerTime) (w y)) v : Fin A.n → ℝ) =
      gG (F := X_r) a A (y 0, w y) (X_r.toCoords a (A.exp (y 0 : FloerTime) (w y)) v) at h
    rw [hexp y (hBS hy)] at h
    exact h v
  have hχae : ∀ᵐ y ∂(volume.restrict B), χ y = χt y := by
    filter_upwards [hvB, hvBeq, ae_restrict_mem hBo.measurableSet] with y h1 h2 hy
    dsimp only [χ, χt]
    rw [hχG y hy, ← h1]
    exact congrArg (gG (F := X_r) a A (bs y)) h2
  have huB : ∀ y ∈ B, P.uCoord y = uc y := fun y hy => by
    show extChartAt T.I a (X.liftMap y) = extChartAt T.I a (A.exp (y 0 : FloerTime) (w y))
    rw [hexp y (hBS hy)]
  -- Weak equation on `P`
  obtain ⟨⟨U, V, hjet⟩, hform⟩ := hw P
  have hf := hform U V hjet
  have key : ∀ (f : PlaneCoord → T.E), ContDiffOn ℝ 1 f B →
      ∀ (g : PlaneCoord → T.E) (W : FloerColumns X),
        P.WeakColumns g W → (∀ᵐ z ∂(volume.restrict B), g z = f z) →
        ∀ d' : Fin 2, ∀ᵐ z ∂(volume.restrict B), W d' z = fderiv ℝ f z (planeDir d') := by
    intro f hfC g W hW hgf d'
    have hi : ∀ i : Fin A.n, ∀ᵐ z ∂(volume.restrict B),
        e (W d' z) i = e (fderiv ℝ f z (planeDir d')) i := by
      intro i
      set fz : PlaneCoord → ℝ := fun z => e (f z) i
      have hfzC : ContDiffOn ℝ 1 fz B :=
        ((ContinuousLinearMap.proj i).comp (e : T.E →L[ℝ] (Fin A.n → ℝ))).contDiff.comp_contDiffOn hfC
      have h1 := ImplicitAtlas.Impl.Full.XP.TerminalAnalysis.RecoveredFredholm.Elliptic.Normalization.extClassical_weak
        (U := B) (v := planeDir d') hBo hfzC
      have h2 : fz =ᵐ[volume.restrict B] fun z => e (g z) i :=
        hgf.mono fun z hz => by simp only [fz, hz]
      have h3 := ImplicitAtlas.Impl.Full.XP.TerminalAnalysis.RecoveredFredholm.Elliptic.Local.Regularity.Bootstrap.deriv_congr
        h1 h2 EventuallyEq.rfl
      have h4 := chartWeakDeriv.ae_unique hBo (hW d' i) h3
      filter_upwards [h4, ae_restrict_mem hBo.measurableSet] with z hz hzB
      change P.frame (W d' z) i = _
      rw [hz]
      have hfd : HasFDerivAt f (fderiv ℝ f z) z :=
        ((hfC.contDiffAt (hBo.mem_nhds hzB)).differentiableAt le_rfl).hasFDerivAt
      have hchain : HasFDerivAt fz (((ContinuousLinearMap.proj i).comp
          (e : T.E →L[ℝ] (Fin A.n → ℝ))).comp (fderiv ℝ f z)) z :=
        ((ContinuousLinearMap.proj i).comp (e : T.E →L[ℝ] (Fin A.n → ℝ))).hasFDerivAt.comp z hfd
      rw [hchain.fderiv]; rfl
    filter_upwards [ae_all_iff.2 hi] with z hz
    exact e.injective (funext hz)
  have hU := key uc hucC P.uCoord U hjet.1
    (by filter_upwards [ae_restrict_mem hBo.measurableSet] with z hz; exact huB z hz)
  have hV := key vt hvtC (P.vCoord ξ) V hjet.2 hvBeq
  -- Weak derivatives of `χ` match `G`
  have h00 : ((0, 0) : ℕ × ℕ) ∈ chartMultiIndices X.k := by simp [chartMultiIndices]
  have h10 : ((1, 0) : ℕ × ℕ) ∈ chartMultiIndices X.k := by simp [chartMultiIndices]; omega
  have h01 : ((0, 1) : ℕ × ℕ) ∈ chartMultiIndices X.k := by simp [chartMultiIndices]; omega
  have hG0 : ∀ᵐ y ∂(volume.restrict B), ∀ i, χt y i = G i (0, 0) y := by
    refine ae_all_iff.2 fun i => ?_
    have h : (fun y => χ y i) =ᵐ[volume.restrict S] G i (0, 0) := hG i (0, 0) h00
    filter_upwards [ae_restrict_of_ae_restrict_of_subset hBS h, hχae] with y h1 h2
    rw [← h2]; exact h1
  have hGd : ∀ (ab : ℕ × ℕ) (d' : Fin 2), ab ∈ chartMultiIndices X.k →
      chartDirectionWord ab = [planeDir d'] →
      ∀ᵐ y ∂(volume.restrict B), ∀ i, fderiv ℝ χt y (planeDir d') i = G i ab y := by
    intro ab d' hab hword
    refine ae_all_iff.2 fun i => ?_
    have h := hG i ab hab
    unfold chartWeakDerivMulti at h
    rw [hword] at h
    have hB := word_restrict' hBo hS_open hBS [planeDir d'] _ _ h
    obtain ⟨h0, hh0, hdB⟩ := hB
    have hh0B : h0 =ᵐ[volume.restrict B] fun y => χt y i :=
      hh0.symm.trans (hχae.mono fun y hy => congrFun hy i)
    have h2 := ImplicitAtlas.Impl.Full.XP.TerminalAnalysis.RecoveredFredholm.Elliptic.Local.Regularity.Bootstrap.deriv_congr
      hdB hh0B EventuallyEq.rfl
    have h3 := ImplicitAtlas.Impl.Full.XP.TerminalAnalysis.RecoveredFredholm.Elliptic.Normalization.extClassical_weak
      (U := B) (v := planeDir d') hBo ((contDiffOn_pi.1 hχtC i).of_le (m := 1) le_rfl)
    have h4 := chartWeakDeriv.ae_unique hBo h3 h2
    filter_upwards [h4, ae_restrict_mem hBo.measurableSet] with y hy hyB
    have hdi : ∀ j, DifferentiableAt ℝ (fun z => χt z j) y := fun j =>
      (((contDiffOn_pi.1 hχtC j).contDiffAt (hBo.mem_nhds hyB)).differentiableAt le_rfl)
    have e1 : fderiv ℝ χt y = ContinuousLinearMap.pi fun j => fderiv ℝ (fun z => χt z j) y :=
      fderiv_pi hdi
    rw [e1]; exact hy
  have hG1 := hGd (1, 0) 0 h10 (by simp [chartDirectionWord])
  have hG2 := hGd (0, 1) 1 h01 (by simp [chartDirectionWord])
  refine ⟨r', hr'0, ?_⟩
  filter_upwards [ae_all_iff.2 hU, ae_all_iff.2 hV, hf, hvBeq, hG0, hG1, hG2,
    ae_restrict_mem hBo.measurableSet] with y hUy hVy hfy hvy h0y h1y h2y hy
  have hyO := hBO hy
  have hyS := hBS hy
  have hmem := hOW y hyO
  have hwd : DifferentiableAt ℝ w y :=
    (hwC.contDiffAt (hS_open.mem_nhds hyS)).differentiableAt (by norm_num)
  have hbsd : HasFDerivAt bs (ContinuousLinearMap.prod
      (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)) (fderiv ℝ w y)) y :=
    (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).hasFDerivAt.prod hwd.hasFDerivAt
  have hEd : DifferentiableAt ℝ (expC (F := X_r) a A) (bs y) :=
    ((contDiffOn_expC (F := X_r) a A).contDiffAt
      ((isOpen_tubeDom (F := X_r) a A).mem_nhds hmem)).differentiableAt (by exact_mod_cast le_top)
  have hMd : DifferentiableAt ℝ (mM (F := X_r) a A) (bs y) :=
    ((contDiffOn_mM (F := X_r) a A).contDiffAt
      ((isOpen_tubeDom (F := X_r) a A).mem_nhds hmem)).differentiableAt (by exact_mod_cast le_top)
  have hχd : DifferentiableAt ℝ χt y :=
    (hχtC.contDiffAt (hBo.mem_nhds hy)).differentiableAt le_rfl
  have hDu : ∀ v : PlaneCoord, fderiv ℝ uc y v =
      fderiv ℝ (expC (F := X_r) a A) (bs y) (v 0, fderiv ℝ w y v) := fun v => by
    have h : HasFDerivAt uc ((fderiv ℝ (expC (F := X_r) a A) (bs y)).comp (ContinuousLinearMap.prod
        (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)) (fderiv ℝ w y))) y :=
      hEd.hasFDerivAt.comp y hbsd
    rw [h.fderiv]; rfl
  have hDv : ∀ v : PlaneCoord, fderiv ℝ vt y v =
      fderiv ℝ (mM (F := X_r) a A) (bs y) (v 0, fderiv ℝ w y v) (χt y) +
        mM (F := X_r) a A (bs y) (fderiv ℝ χt y v) := fun v => by
    have hev : vt =ᶠ[𝓝 y] fun z => mM (F := X_r) a A (bs z) (χt z) :=
      Filter.eventuallyEq_of_mem (hBo.mem_nhds hy) fun z hz => hvt_mM z hz
    have h : HasFDerivAt (fun z => mM (F := X_r) a A (bs z))
        ((fderiv ℝ (mM (F := X_r) a A) (bs y)).comp
          (ContinuousLinearMap.prod (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)) (fderiv ℝ w y))) y :=
      hMd.hasFDerivAt.comp y hbsd
    have h' := ((h.clm_apply hχd.hasFDerivAt).congr_of_eventuallyEq hev).fderiv
    rw [h']
    simp only [ContinuousLinearMap.add_apply, ContinuousLinearMap.comp_apply,
      ContinuousLinearMap.flip_apply]
    exact add_comm _ _
  set hh : Fin (A.n + (A.n + A.n)) → ℝ := Fin.append (w y)
    (Fin.append (fderiv ℝ w y (planeDir 0)) (fderiv ℝ w y (planeDir 1)))
  set gg : Fin (A.n + (A.n + A.n)) → ℝ := Fin.append (fun i => G i (0, 0) y)
    (Fin.append (fun i => G i (1, 0) y) (fun i => G i (0, 1) y))
  have hbq : baseOf (F := X_r) A (y 0, hh) = bs y := by
    simp only [baseOf, hh, FloerOperatorBound.RegularityLocal.leftCLM_append]; rfl
  have hw0 : w0Of (F := X_r) A (y 0, hh) = fderiv ℝ w y (planeDir 0) := by
    simp only [w0Of, hh, FloerOperatorBound.RegularityLocal.rightCLM_append,
      FloerOperatorBound.RegularityLocal.leftCLM_append]
  have hw1 : w1Of (F := X_r) A (y 0, hh) = fderiv ℝ w y (planeDir 1) := by
    simp only [w1Of, hh, FloerOperatorBound.RegularityLocal.rightCLM_append]
  have hp : pchi (F := X_r) A gg = χt y := by
    simp only [pchi, gg, FloerOperatorBound.RegularityLocal.leftCLM_append]
    exact funext fun i => (h0y i).symm
  have hp0 : pchi0 (F := X_r) A gg = fderiv ℝ χt y (planeDir 0) := by
    simp only [pchi0, ContinuousLinearMap.comp_apply, gg,
      FloerOperatorBound.RegularityLocal.rightCLM_append,
      FloerOperatorBound.RegularityLocal.leftCLM_append]
    exact funext fun i => (h1y i).symm
  have hp1 : pchi1 (F := X_r) A gg = fderiv ℝ χt y (planeDir 1) := by
    simp only [pchi1, ContinuousLinearMap.comp_apply, gg,
      FloerOperatorBound.RegularityLocal.rightCLM_append]
    exact funext fun i => (h2y i).symm
  have hd00 : (planeDir 0 : PlaneCoord) 0 = 1 := by simp [planeDir]
  have hd10 : (planeDir 1 : PlaneCoord) 0 = 0 := by simp [planeDir]
  have hU0 : U 0 y = fderiv ℝ (expC (F := X_r) a A) (bs y) (1, fderiv ℝ w y (planeDir 0)) := by
    rw [hUy 0, hDu, hd00]
  have hU1 : U 1 y = fderiv ℝ (expC (F := X_r) a A) (bs y) (0, fderiv ℝ w y (planeDir 1)) := by
    rw [hUy 1, hDu, hd10]
  have hV0 : V 0 y = fderiv ℝ (mM (F := X_r) a A) (bs y) (1, fderiv ℝ w y (planeDir 0)) (χt y) +
      mM (F := X_r) a A (bs y) (fderiv ℝ χt y (planeDir 0)) := by
    rw [hVy 0, hDv, hd00]
  have hV1 : V 1 y = fderiv ℝ (mM (F := X_r) a A) (bs y) (0, fderiv ℝ w y (planeDir 1)) (χt y) +
      mM (F := X_r) a A (bs y) (fderiv ℝ χt y (planeDir 1)) := by
    rw [hVy 1, hDv, hd10]
  have hytar : expC (F := X_r) a A (bs y) ∈ (X.localChart a).target :=
    (X.localChart a).map_source hmem.2
  have hJ_eq : X.path.J (y 1) = X_r.path.J s0 := hS_J y hyS
  have hH_eq : X.path.H (y 1) = X_r.path.H s0 := hS_H y hyS
  have hJ : X.complexAt (y 1) a = X_r.complexAt s0 a := by
    funext z; simp only [FloerCylinderInput.complexAt, hJ_eq]; rfl
  have hCr : C.corrected (y 1) a (expC (F := X_r) a A (bs y)) =
      C_ref.corrected s0 a (expC (F := X_r) a A (bs y)) :=
    eq_of_heq (corrected_eq_of_J_eq (F₁ := X) (F₂ := X_r) rfl rfl C C_ref (heq_of_eq hJ_eq) a hytar)
  have hXc : X.fieldAt (y 0, y 1) a = X_r.fieldAt (y 0, s0) a := by
    funext z; simp only [FloerCylinderInput.fieldAt, hH_eq]; rfl
  have hyM : X.localMap a (floerTS y) = expC (F := X_r) a A (bs y) := huB y hy
  have hvy' : P.vCoord ξ y = mM (F := X_r) a A (bs y) (χt y) := hvy.trans (hvt_mM y hy)
  have hat : ∀ (W : FloerColumns X), FloerColumns.atPoint (F := X) W y (1, 0) = W 0 y ∧
      FloerColumns.atPoint (F := X) W y (0, 1) = W 1 y := fun W => by
    constructor <;> simp [FloerColumns.atPoint]
  have htr : ∀ u v z : T.E,
      C.corrected (y 1) a z u v + C.torsion (y 1) a z v u = C.corrected (y 1) a z v u :=
    fun u v z => by rw [FloerConnectionData.torsion_apply]; abel
  have hval : X.toCoords a (X.liftMap y) (η y (planeDir d)) =
      valT C_ref a A s0 1 d (y 0, hh) gg := by
    rw [hfy (planeDir d)]
    have hcase : d = 0 ∨ d = 1 := by omega
    rcases hcase with rfl | rfl
    · rw [floerTS_time, FloerOperatorBound.RegularityLocal.value_time]
      simp only [valT, if_true, timeT, axisT, hbq, hw0, hw1, hp, hp0, hp1, one_smul]
      rw [(hat U).1, (hat U).2, (hat V).1, (hat V).2, hU0, hU1, hV0, hV1, hyM, hvy']
      dsimp only [floerTS]
      have e0 := eq_sub_of_add_eq (htr (fderiv ℝ (expC (F := X_r) a A) (bs y) (1, fderiv ℝ w y (planeDir 0)))
        (mM (F := X_r) a A (bs y) (χt y)) (expC (F := X_r) a A (bs y)))
      have e1 := eq_sub_of_add_eq (htr (fderiv ℝ (expC (F := X_r) a A) (bs y) (0, fderiv ℝ w y (planeDir 1)))
        (mM (F := X_r) a A (bs y) (χt y)) (expC (F := X_r) a A (bs y)))
      rw [e0, e1, hJ, hCr, hXc]
      simp only [map_add, map_sub, _root_.map_smul, ContinuousLinearMap.smul_apply, smul_add, smul_sub]
      module
    · rw [floerTS_axis, FloerOperatorBound.RegularityLocal.value_axis]
      simp only [valT, if_neg (show (1 : Fin 2) ≠ 0 by decide), timeT, axisT, hbq, hw0, hw1, hp,
        hp0, hp1, one_smul]
      rw [(hat U).1, (hat U).2, (hat V).1, (hat V).2, hU0, hU1, hV0, hV1, hyM, hvy']
      dsimp only [floerTS]
      have e0 := eq_sub_of_add_eq (htr (fderiv ℝ (expC (F := X_r) a A) (bs y) (1, fderiv ℝ w y (planeDir 0)))
        (mM (F := X_r) a A (bs y) (χt y)) (expC (F := X_r) a A (bs y)))
      have e1 := eq_sub_of_add_eq (htr (fderiv ℝ (expC (F := X_r) a A) (bs y) (0, fderiv ℝ w y (planeDir 1)))
        (mM (F := X_r) a A (bs y) (χt y)) (expC (F := X_r) a A (bs y)))
      rw [e0, e1, hJ, hCr, hXc]
      simp only [map_add, map_sub, _root_.map_smul, ContinuousLinearMap.smul_apply, smul_add, smul_sub]
      module
  rw [hχG y hy, coef_apply, hbq, hval]

/-- Constructs the single `L`-independent glued smooth `1`-periodic coefficient `Φ_neck` for `d = 1`
on the neck tube `A : FloerTube q_end`, valid for any `FloerModelledDatum` whose `(J, H)` matches
`m_ref` at `s0` on an open strip `S` where `‖A.log t (u(t, s))‖ ≤ ρ`. -/
theorem exists_glued_neck_coef
    {T : FloerTarget} {q_end : FloerEnd T}
    {p_r q_r : FloerEnd T} {k_r : ℕ} {δ_r : ℝ}
    (m_ref : FloerModelledDatum T p_r q_r k_r δ_r)
    (C_ref : FloerConnectionData m_ref.stage.includeData.1.raw) (s0 : ℝ) (A : FloerTube q_end) :
    ∃ (ρ : ℝ) (W_neck : Set (ℝ × (Fin (A.n + (A.n + A.n)) → ℝ)))
      (Φ_neck : ℝ × (Fin (A.n + (A.n + A.n)) → ℝ) →
        (Fin (A.n + (A.n + A.n)) → ℝ) →L[ℝ] (Fin A.n → ℝ)),
      0 < ρ ∧ IsOpen W_neck ∧ ContDiffOn ℝ ∞ Φ_neck W_neck ∧
      (∀ t v, Φ_neck (t + 1, v) = Φ_neck (t, v)) ∧
      (∀ q : ℝ × (Fin (A.n + (A.n + A.n)) → ℝ),
        ‖FloerOperatorBound.RegularityLocal.leftCLM A.n (A.n + A.n) q.2‖ ≤ ρ → q ∈ W_neck) ∧
      (∀ {p_x q_x : FloerEnd T} {k_x : ℕ} {δ_x : ℝ}
        (m_x : FloerModelledDatum T p_x q_x k_x δ_x)
        (C : FloerConnectionData m_x.stage.includeData.1.raw)
        (ξ : FloerAlong m_x.stage.includeData.1.raw)
        (η : FloerForms m_x.stage.includeData.1.raw),
        FloerWeakEquation C .trajectory ξ η →
        ∀ (S : Set PlaneCoord), IsOpen S →
        (∀ y ∈ S, m_x.stage.includeData.1.raw.map.u ((y 0 : FloerTime), y 1) ∈
          A.image (y 0 : FloerTime)) →
        (∀ y ∈ S, ‖A.log (y 0 : FloerTime) (m_x.stage.includeData.1.raw.liftMap y)‖ ≤ ρ) →
        (∀ y ∈ S, m_x.stage.includeData.1.raw.path.J (y 1) = m_ref.stage.includeData.1.raw.path.J s0) →
        (∀ y ∈ S, m_x.stage.includeData.1.raw.path.H (y 1) = m_ref.stage.includeData.1.raw.path.H s0) →
        ∀ (ξ' : FloerAlong m_x.stage.includeData.1.raw),
          (∀ᵐ y ∂(volume.restrict S), ξ' y = ξ y) →
          m_x.stage.includeData.1.raw.IsLocalSobolev m_x.stage.includeData.1.raw.k ξ' →
        ∀ (G : Fin A.n → ℕ × ℕ → PlaneCoord → ℝ),
          (∀ i, ∀ ab ∈ chartMultiIndices m_x.stage.includeData.1.raw.k,
            chartWeakDerivMulti S ab
              (fun y => mfderiv T.I 𝓘(ℝ, Fin A.n → ℝ)
                (A.log (y 0 : FloerTime))
                (m_x.stage.includeData.1.raw.liftMap y) (ξ' y) i) (G i ab)) →
          ContDiffOn ℝ 2 (fun y : PlaneCoord =>
            A.log (y 0 : FloerTime) (m_x.stage.includeData.1.raw.liftMap y)) S →
          ∀ᵐ y ∂(volume.restrict S),
            (mfderiv T.I 𝓘(ℝ, Fin A.n → ℝ)
              (A.log (y 0 : FloerTime))
              (m_x.stage.includeData.1.raw.liftMap y) (η y (planeDir 1)) : Fin A.n → ℝ) =
            Φ_neck
              (y 0, Fin.append
                (A.log (y 0 : FloerTime) (m_x.stage.includeData.1.raw.liftMap y))
                (Fin.append
                  (fderiv ℝ (fun z => A.log (z 0 : FloerTime)
                    (m_x.stage.includeData.1.raw.liftMap z)) y (planeDir 0))
                  (fderiv ℝ (fun z => A.log (z 0 : FloerTime)
                    (m_x.stage.includeData.1.raw.liftMap z)) y (planeDir 1))))
              (Fin.append (fun i => G i (0, 0) y)
                (Fin.append (fun i => G i (1, 0) y) (fun i => G i (0, 1) y)))) := by
  let X_r : FloerCylinderInput := m_ref.stage.includeData.1.raw
  obtain ⟨Tc, ε, ρ, φ, hρ, hφs, hφp, hφ1, hφsupp, hφdom⟩ := exists_cover X_r A
  let a : ℝ → T.M := fun s => q_end.loop (s : FloerTime)
  let Φ_neck : ℝ × (Fin (A.n + (A.n + A.n)) → ℝ) →
      (Fin (A.n + (A.n + A.n)) → ℝ) →L[ℝ] (Fin A.n → ℝ) := fun q =>
    ∑ s ∈ Tc, φ s q.1 • coef C_ref (a s) A s0 1 1 q
  let W_neck : Set (ℝ × (Fin (A.n + (A.n + A.n)) → ℝ)) :=
    {q | ∀ s ∈ Tc, Real.cos (2 * Real.pi * ε s) ≤ Real.cos (2 * Real.pi * (q.1 - s)) →
      baseOf (F := X_r) A q ∈ tubeDom (F := X_r) (a s) A}
  have hbaseC : Continuous (baseOf (F := X_r) A) :=
    continuous_fst.prod_mk ((FloerOperatorBound.RegularityLocal.leftCLM _ _).continuous.comp continuous_snd)
  have hcosC : ∀ s : ℝ, Continuous (fun t : ℝ => Real.cos (2 * Real.pi * (t - s))) := fun s =>
    Real.continuous_cos.comp (continuous_const.mul (continuous_id.sub continuous_const))
  have hWo : IsOpen W_neck := by
    have e : W_neck = ⋂ s ∈ Tc, ({q | Real.cos (2 * Real.pi * (q.1 - s)) <
        Real.cos (2 * Real.pi * ε s)} ∪ baseOf (F := X_r) A ⁻¹' tubeDom (F := X_r) (a s) A) := by
      ext q
      simp only [W_neck, mem_setOf_eq, mem_iInter, mem_union, mem_preimage, ← not_le, ← imp_iff_not_or]
    rw [e]
    exact isOpen_biInter_finset fun s _ =>
      (isOpen_lt ((hcosC s).comp continuous_fst) continuous_const).union
        ((isOpen_tubeDom (F := X_r) (a s) A).preimage hbaseC)
  have hΦC : ContDiffOn ℝ ∞ Φ_neck W_neck := by
    refine ContDiffOn.sum fun s hs => ?_
    intro q hq
    by_cases hc : Real.cos (2 * Real.pi * ε s) ≤ Real.cos (2 * Real.pi * (q.1 - s))
    · have h1 : ContDiffAt ℝ ∞ (coef C_ref (a s) A s0 1 1) q :=
        (contDiffOn_coef C_ref (a s) A s0 1 1).contDiffAt
          (((isOpen_tubeDom (F := X_r) (a s) A).preimage hbaseC).mem_nhds (hq s hs hc))
      exact ((((hφs s).comp contDiff_fst).contDiffAt).smul h1).contDiffWithinAt
    · have h0 : (fun q' => φ s q'.1 • coef C_ref (a s) A s0 1 1 q') =ᶠ[𝓝 q] fun _ => 0 := by
        have ho : IsOpen {q' : ℝ × (Fin (A.n + (A.n + A.n)) → ℝ) |
            Real.cos (2 * Real.pi * (q'.1 - s)) < Real.cos (2 * Real.pi * ε s)} :=
          isOpen_lt ((hcosC s).comp continuous_fst) continuous_const
        filter_upwards [ho.mem_nhds (not_le.1 hc)] with q' hq'
        have e : φ s q'.1 = 0 := by by_contra hne; exact lt_asymm hq' (hφsupp s _ hne)
        rw [e, zero_smul]
      exact (contDiffAt_const.congr_of_eventuallyEq h0).contDiffWithinAt
  have hΦp : ∀ t v, Φ_neck (t + 1, v) = Φ_neck (t, v) := fun t v =>
    Finset.sum_congr rfl fun s _ => by rw [hφp s t, coef_add_one]
  refine ⟨ρ, W_neck, Φ_neck, hρ, hWo, hΦC, hΦp, fun q hq s hs hc => hφdom s hs q.1 hc _ hq, ?_⟩
  intro p_x q_x k_x δ_x m_x C ξ η hw S hSo hSin hSρ hSJ hSH ξ' hξξ' hξ'loc G hG hwC
  refine ae_restrict_of_locally hSo fun y1 hy1 => ?_
  have hloc_s : ∀ s ∈ Tc, ∃ r > 0, ∀ᵐ y ∂(volume.restrict (ball y1 r)),
      φ s (y 0) • (mfderiv T.I 𝓘(ℝ, Fin A.n → ℝ)
        (A.log (y 0 : FloerTime))
        (m_x.stage.includeData.1.raw.liftMap y) (η y (planeDir 1)) : Fin A.n → ℝ) =
      φ s (y 0) • coef C_ref (a s) A s0 1 1
        (y 0, Fin.append
          (A.log (y 0 : FloerTime) (m_x.stage.includeData.1.raw.liftMap y))
          (Fin.append
            (fderiv ℝ (fun z => A.log (z 0 : FloerTime)
              (m_x.stage.includeData.1.raw.liftMap z)) y (planeDir 0))
            (fderiv ℝ (fun z => A.log (z 0 : FloerTime)
              (m_x.stage.includeData.1.raw.liftMap z)) y (planeDir 1))))
        (Fin.append (fun i => G i (0, 0) y)
          (Fin.append (fun i => G i (1, 0) y) (fun i => G i (0, 1) y))) := by
    intro s hs
    by_cases hc : Real.cos (2 * Real.pi * ε s) ≤ Real.cos (2 * Real.pi * (y1 0 - s))
    · set Os : Set PlaneCoord := S ∩ (fun y : PlaneCoord =>
        (y 0, A.log (y 0 : FloerTime) (m_x.stage.includeData.1.raw.liftMap y))) ⁻¹'
        tubeDom (F := X_r) (a s) A
      have hOs_open : IsOpen Os :=
        ((EuclideanSpace.proj (0 : Fin 2) : PlaneCoord →L[ℝ] ℝ).continuous.continuousOn.prod
          hwC.continuousOn).isOpen_inter_preimage hSo (isOpen_tubeDom (F := X_r) (a s) A)
      have hy1_Os : y1 ∈ Os := ⟨hy1, hφdom s hs (y1 0) hc _ (hSρ y1 hy1)⟩
      obtain ⟨r, hr, hae⟩ := openStrip_local_identity m_ref C_ref s0 m_x C A ξ η
        hw 1 S hSo hSin hSJ hSH ξ' hξξ' hξ'loc G hG hwC (a s) Os hOs_open inter_subset_left
        (fun y hy => hy.2) y1 hy1_Os
      exact ⟨r, hr, hae.mono fun y hy => congrArg (fun v => φ s (y 0) • v) hy⟩
    · have ho : IsOpen {y : PlaneCoord |
          Real.cos (2 * Real.pi * (y 0 - s)) < Real.cos (2 * Real.pi * ε s)} :=
        isOpen_lt ((hcosC s).comp (EuclideanSpace.proj (0 : Fin 2)).continuous) continuous_const
      obtain ⟨r, hr, hsub⟩ := Metric.isOpen_iff.1 ho y1 (not_le.1 hc)
      refine ⟨r, hr, ?_⟩
      filter_upwards [ae_restrict_mem measurableSet_ball] with y hy
      have e0 : φ s (y 0) = 0 := by by_contra hne; exact lt_asymm (hsub hy) (hφsupp s _ hne)
      simp only [e0, zero_smul]
  choose rs hrs_pos hrs_ae using fun s : {s // s ∈ Tc} => hloc_s s.1 s.2
  have hne : Tc.Nonempty := by
    by_contra hemp
    rw [Finset.not_nonempty_iff_eq_empty] at hemp
    have := hφ1 0; rw [hemp, Finset.sum_empty] at this; norm_num at this
  set r0 : ℝ := (Tc.attach).inf' (Finset.attach_nonempty_iff.2 hne) rs
  have hr0_pos : 0 < r0 := (Finset.lt_inf'_iff _).2 fun s _ => hrs_pos s
  refine ⟨r0, hr0_pos, ?_⟩
  have hall : ∀ᵐ y ∂(volume.restrict (ball y1 r0)), ∀ s ∈ Tc.attach,
      φ s.1 (y 0) • (mfderiv T.I 𝓘(ℝ, Fin A.n → ℝ)
        (A.log (y 0 : FloerTime))
        (m_x.stage.includeData.1.raw.liftMap y) (η y (planeDir 1)) : Fin A.n → ℝ) =
      φ s.1 (y 0) • coef C_ref (a s.1) A s0 1 1
        (y 0, Fin.append
          (A.log (y 0 : FloerTime) (m_x.stage.includeData.1.raw.liftMap y))
          (Fin.append
            (fderiv ℝ (fun z => A.log (z 0 : FloerTime)
              (m_x.stage.includeData.1.raw.liftMap z)) y (planeDir 0))
            (fderiv ℝ (fun z => A.log (z 0 : FloerTime)
              (m_x.stage.includeData.1.raw.liftMap z)) y (planeDir 1))))
        (Fin.append (fun i => G i (0, 0) y)
          (Fin.append (fun i => G i (1, 0) y) (fun i => G i (0, 1) y))) :=
    (Filter.eventually_all_finset Tc.attach).2 fun s _ =>
      ae_restrict_of_ae_restrict_of_subset
        (Metric.ball_subset_ball (Finset.inf'_le rs (Finset.mem_attach _ s))) (hrs_ae s)
  filter_upwards [hall] with y hy
  have hsum : (∑ s ∈ Tc, φ s (y 0) • (mfderiv T.I 𝓘(ℝ, Fin A.n → ℝ)
        (A.log (y 0 : FloerTime))
        (m_x.stage.includeData.1.raw.liftMap y) (η y (planeDir 1)) : Fin A.n → ℝ)) =
      (mfderiv T.I 𝓘(ℝ, Fin A.n → ℝ)
        (A.log (y 0 : FloerTime))
        (m_x.stage.includeData.1.raw.liftMap y) (η y (planeDir 1)) : Fin A.n → ℝ) := by
    rw [← Finset.sum_smul, hφ1 (y 0), one_smul]
  rw [← hsum]
  simp only [Φ_neck, ContinuousLinearMap.coe_sum', Finset.sum_apply, ContinuousLinearMap.smul_apply]
  exact Finset.sum_congr rfl fun s hs => hy ⟨s, hs⟩ (Finset.mem_attach _ _)

end OpenStripIdentity

/-! ### 3. Weight-`0` antilinear target norm bound for arbitrary-width far support -/

section ZeroTailAntiLinear

private theorem mem_multiIndices_iff''' {m : ℕ} {ab : ℕ × ℕ} :
    ab ∈ chartMultiIndices m ↔ ab.1 + ab.2 ≤ m := by
  simp only [chartMultiIndices, Finset.mem_filter, Finset.mem_product, Finset.mem_range]
  omega

private theorem isFloerTail_zero_of_delta {n m : ℕ} {δ N : ℝ} (hδ : 0 ≤ δ) (hN : 0 ≤ N)
    {f : PlaneCoord → Fin n → ℝ} (hf : IsFloerTail m δ N f) :
    IsFloerTail m 0 N f := by
  obtain ⟨G, hG, hfin⟩ := hf
  refine ⟨G, hG, lt_of_le_of_lt ?_ hfin⟩
  refine Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun ab _ => ?_
  refine setLIntegral_mono_ae (by
    exact (((hG i ab (by assumption)).2.2.mono_measure (Seminorm.restrict_endPeriod_le N)).aemeasurable.pow_const 2 |>.mul
      (Real.continuous_exp.comp (continuous_const.mul (EuclideanSpace.proj (1 : Fin 2)).continuous)).aemeasurable).ennreal_ofReal)
    (Eventually.of_forall fun y hy => ?_)
  refine ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left ?_ (sq_nonneg _))
  exact Real.exp_le_exp.mpr (by nlinarith [hy.2.2])

private theorem isFloerTail_mono_cut {n m : ℕ} {δ N₁ N₂ : ℝ} (hN : N₁ ≤ N₂)
    {f : PlaneCoord → Fin n → ℝ} (hf : IsFloerTail m δ N₁ f) :
    IsFloerTail m δ N₂ f := by
  obtain ⟨G, hG, hfin⟩ := hf
  have hsub : endStrip N₂ ⊆ endStrip N₁ := fun y hy => lt_of_le_of_lt hN hy
  have hper : endPeriod N₂ ⊆ endPeriod N₁ := fun y hy => ⟨hy.1, hy.2.1, hN.trans hy.2.2⟩
  refine ⟨G, fun i ab hab => ⟨?_, (hG i ab hab).2.1,
      (hG i ab hab).2.2.mono_measure (Measure.restrict_mono hsub le_rfl)⟩,
    lt_of_le_of_lt (Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun ab _ =>
      lintegral_mono_set hper) hfin⟩
  exact word_restrict' (isOpen_endStrip' N₂) (isOpen_endStrip' N₁) hsub _ _ _ (hG i ab hab).1

/-- For any `η ∈ mixedTargetCarrier c b₀` supported on `R_supp < (reflectAt b₀ z) 1` (with NO
upper bound on `(reflectAt b₀ z) 1`), `mixedTargetNorm c b₀ η` is bounded by
`C * floerTailNorm (k - 1) 0 c.cut (tubeExpr b₀ A (η · 1))`. -/
theorem exists_mixedTargetNorm_le_zero_tail
    {T : FloerTarget} {p q : FloerEnd T} {k : ℕ} {δ : ℝ}
    (m : FloerModelledDatum T p q k δ) (b₀ : Bool)
    (A : FloerTube (floerOrbitAt p q b₀))
    (c : FloerNormChoice m.stage.includeData.1.raw) (htube : c.tube b₀ = A) :
    ∃ C : ℝ, 0 < C ∧ ∃ R_supp : ℝ, c.cut + 2 ≤ R_supp ∧
      ∀ (η : FloerForms m.stage.includeData.1.raw),
        η ∈ mixedTargetCarrier c b₀ →
        (∀ᵐ z : PlaneCoord, (reflectAt b₀ z) 1 ≤ R_supp → η z = 0) →
        mixedTargetNorm c b₀ η ≤
          C * floerTailNorm (k - 1) 0 c.cut
            (m.stage.includeData.1.raw.tubeExpr b₀ A (fun z => η z (planeDir 1))) := by
  let x := m.stage.includeData.1
  let X := x.raw
  have hk : 6 ≤ k := X.small.1
  have hm4 : 4 ≤ k - 1 := by omega
  have hδ0 : 0 ≤ δ := X.small.2.1.le
  haveI := T.σ.manifold
  haveI := T.σ.finite
  haveI : T.I.Boundaryless := ⟨T.boundaryless⟩
  -- 1. Finite bound `M₁` covering all patches of `c`
  have hpatch_bd : ∀ j : Fin c.m, ∃ M : ℝ, ∀ z ∈ (c.patch j).region, |z 1| ≤ M := fun j => by
    obtain ⟨R, hR⟩ := (c.patch j).isCompact_closure.isBounded.subset_closedBall (0 : PlaneCoord)
    refine ⟨max R 0, fun z hz => ?_⟩
    have h1 := mem_closedBall_zero_iff.mp (hR (subset_closure hz))
    exact (FloerOperatorBound.RegularityTail.abs_coord_le z 1).trans (h1.trans (le_max_left _ _))
  choose Mj hMj using hpatch_bd
  let M₁ : ℝ := (∑ j : Fin c.m, max (Mj j) 0) + 1
  have hM₁ : ∀ j : Fin c.m, ∀ z ∈ (c.patch j).region, |z 1| ≤ M₁ := fun j z hz =>
    (hMj j z hz).trans ((le_max_left _ _).trans
      ((Finset.single_le_sum (f := fun i => max (Mj i) 0) (fun _ _ => le_max_right _ _)
        (Finset.mem_univ j)).trans (by dsimp only [M₁]; linarith)))
  -- 2. Constant `J` on the `b₀` end
  obtain ⟨s0, σ, R_J, hσ, hσ_abs, hJ_const⟩ : ∃ s0 σ R_J : ℝ,
      (∀ y : PlaneCoord, (reflectAt b₀ y) 1 = σ * y 1) ∧ |σ| = 1 ∧
      ∀ y : PlaneCoord, R_J ≤ y 1 → X.path.J (σ * y 1) = X.path.J s0 := by
    cases b₀ with
    | true =>
      obtain ⟨S, hS⟩ := eventually_atTop.1 X.path.atPlus
      exact ⟨S, 1, S, fun y => by simp [reflectAt], by norm_num,
        fun y hy => by rw [one_mul]; exact (hS _ hy).2.trans (hS S le_rfl).2.symm⟩
    | false =>
      obtain ⟨S, hS⟩ := eventually_atBot.1 X.path.atMinus
      refine ⟨S, -1, -S, fun y => ?_, by norm_num, fun y hy => ?_⟩
      · show (y - (2 * y 1) • planeDir 1 : PlaneCoord) 1 = -1 * y 1
        simp [planeDir]; ring
      · exact (hS _ (by linarith)).2.trans (hS S le_rfl).2.symm
  -- 3. Smooth `1`-periodic `J`-multiplier `Φ_J(t, v) : (Fin A.n → ℝ) →L[ℝ] (Fin A.n → ℝ)`
  obtain ⟨Tc, ε, ρ, φ, hρ, hφs, hφp, hφ1, hφsupp, hφdom⟩ := exists_cover X A
  let a : ℝ → T.M := fun s => (floerOrbitAt p q b₀).loop (s : FloerTime)
  let jCoef : ℝ → ℝ × (Fin A.n → ℝ) → (Fin A.n → ℝ) →L[ℝ] (Fin A.n → ℝ) := fun s q =>
    -((gG (F := X) (a s) A q).comp
      ((X.complexAt s0 (a s) (expC (F := X) (a s) A q)).comp (mM (F := X) (a s) A q)))
  have hjCoef_cd : ∀ s, ContDiffOn ℝ ∞ (jCoef s) (tubeDom (F := X) (a s) A) := fun s => by
    have hE := contDiffOn_expC (F := X) (a s) A
    have hM := contDiffOn_mM (F := X) (a s) A
    have hG := FloerOperatorBound.RegularityTail.contDiffOn_gG (F := X) (a s) A
    have hJ : ContDiffOn ℝ ∞ (fun q => X.complexAt s0 (a s) (expC (F := X) (a s) A q))
        (tubeDom (F := X) (a s) A) :=
      (contDiffOn_clm_apply.2 fun w => Connection.contDiffOn_complexAt_apply X (a s) w).comp
        (contDiffOn_const.prod hE) fun q hq => ⟨trivial, (X.localChart (a s)).map_source hq.2⟩
    exact (hG.clm_comp (hJ.clm_comp hM)).neg
  have hjCoef_per : ∀ s t v, jCoef s (t + 1, v) = jCoef s (t, v) := fun s t v => by
    have hgG_per : gG (F := X) (a s) A (t + 1, v) = gG (F := X) (a s) A (t, v) := by
      unfold gG
      dsimp only
      rw [FloerOperatorBound.RegularityTail.expC_add_one (F := X) (a := a s) (A := A) t v,
        FloerOperatorBound.RegularityTail.fderiv_logC_add_one (a := a s) (A := A)
          (t, expC (F := X) (a s) A (t, v))]
    have hmM_per := FloerOperatorBound.RegularityTail.mM_add_one (F := X) (a := a s) (A := A) (t, v)
    dsimp only at hmM_per
    dsimp only [jCoef]
    rw [hgG_per, FloerOperatorBound.RegularityTail.expC_add_one (F := X) (a := a s) (A := A) t v,
      hmM_per]
  let Φ_J : ℝ × (Fin A.n → ℝ) → (Fin A.n → ℝ) →L[ℝ] (Fin A.n → ℝ) := fun q =>
    ∑ s ∈ Tc, φ s q.1 • jCoef s q
  let W_J : Set (ℝ × (Fin A.n → ℝ)) :=
    {q | ∀ s ∈ Tc, Real.cos (2 * Real.pi * ε s) ≤ Real.cos (2 * Real.pi * (q.1 - s)) →
      q ∈ tubeDom (F := X) (a s) A}
  have hcosC : ∀ s : ℝ, Continuous (fun t : ℝ => Real.cos (2 * Real.pi * (t - s))) := fun s =>
    Real.continuous_cos.comp (continuous_const.mul (continuous_id.sub continuous_const))
  have hWJ_open : IsOpen W_J := by
    have e : W_J = ⋂ s ∈ Tc, ({q | Real.cos (2 * Real.pi * (q.1 - s)) <
        Real.cos (2 * Real.pi * ε s)} ∪ tubeDom (F := X) (a s) A) := by
      ext q; simp only [W_J, mem_setOf_eq, mem_iInter, mem_union, ← not_le, ← imp_iff_not_or]
    rw [e]
    exact isOpen_biInter_finset fun s _ =>
      (isOpen_lt ((hcosC s).comp continuous_fst) continuous_const).union
        (isOpen_tubeDom (F := X) (a s) A)
  have hΦJ_cd : ContDiffOn ℝ ∞ Φ_J W_J := by
    refine ContDiffOn.sum fun s hs => ?_
    intro q hq
    by_cases hc : Real.cos (2 * Real.pi * ε s) ≤ Real.cos (2 * Real.pi * (q.1 - s))
    · have h1 := (hjCoef_cd s).contDiffAt ((isOpen_tubeDom (F := X) (a s) A).mem_nhds (hq s hs hc))
      exact ((((hφs s).comp contDiff_fst).contDiffAt).smul h1).contDiffWithinAt
    · have h0 : (fun q' => φ s q'.1 • jCoef s q') =ᶠ[𝓝 q] fun _ => 0 := by
        have ho : IsOpen {q' : ℝ × (Fin A.n → ℝ) |
            Real.cos (2 * Real.pi * (q'.1 - s)) < Real.cos (2 * Real.pi * ε s)} :=
          isOpen_lt ((hcosC s).comp continuous_fst) continuous_const
        filter_upwards [ho.mem_nhds (not_le.1 hc)] with q' hq'
        have e : φ s q'.1 = 0 := by by_contra hne; exact lt_asymm hq' (hφsupp s _ hne)
        rw [e, zero_smul]
      exact (contDiffAt_const.congr_of_eventuallyEq h0).contDiffWithinAt
  have hΦJ_per : ∀ t v, Φ_J (t + 1, v) = Φ_J (t, v) := fun t v =>
    Finset.sum_congr rfl fun s _ => by rw [hφp s t, hjCoef_per]
  -- 4. Log map `w := X.map.logAt b₀ A` is a weight-`0` `IsFloerTail (k - 1)` and `‖w y‖ ≤ ρ` far out
  obtain ⟨R_log, -, -, -, -, -, -, -, -, -, hlog_tail, -, -, -, -⟩ :=
    Model.Bound.farGeometry x c c (k - 1) hm4 (Nat.sub_le k 1) b₀
  have hlog_tailA : IsFloerTail (k - 1) δ c.cut (X.map.logAt b₀ A) := by
    rw [← htube]; exact hlog_tail
  have hlog_tail0 : IsFloerTail (k - 1) 0 c.cut (X.map.logAt b₀ A) :=
    isFloerTail_zero_of_delta hδ0 c.zero_le_cut hlog_tailA
  have hlog_cont : ContinuousOn (X.map.logAt b₀ A) (endStrip c.cut) := by
    have h := FloerOperatorBound.RegularityTail.contDiffOn_logAt x c b₀
    rw [htube] at h
    exact h.continuousOn
  obtain ⟨R_ρ, hR_ρ⟩ := eventually_atTop.1 (Tube.logAt_small X b₀ A hρ)
  set R_far : ℝ := max (max c.cut (max M₁ R_J)) (max R_ρ R_log) with hRfar
  have hcut_le_Rfar : c.cut ≤ R_far := (le_max_left _ _).trans (le_max_left _ _)
  have hK_J : IsCompact (Icc (-1 : ℝ) 2 ×ˢ closedBall (0 : Fin A.n → ℝ) ρ) :=
    isCompact_Icc.prod (isCompact_closedBall _ _)
  have hK_J_sub : Icc (-1 : ℝ) 2 ×ˢ closedBall (0 : Fin A.n → ℝ) ρ ⊆ W_J := fun q hq s hs hc =>
    hφdom s hs q.1 hc _ (mem_closedBall_zero_iff.mp hq.2)
  have hw_K : ∀ y ∈ endStrip R_far, -1 ≤ y 0 → y 0 ≤ 2 →
      (y 0, X.map.logAt b₀ A y) ∈ Icc (-1 : ℝ) 2 ×ˢ closedBall (0 : Fin A.n → ℝ) ρ := by
    intro y hy h0 h2
    refine ⟨⟨h0, h2⟩, mem_closedBall_zero_iff.mpr ?_⟩
    have hyR : R_ρ ≤ y 1 := by
      have : R_ρ ≤ R_far := (le_max_left _ _).trans (le_max_right _ _)
      exact this.trans (le_of_lt hy)
    exact (hR_ρ R_ρ le_rfl y hyR).le
  have hΦw_per : Function.Periodic (fun y => Φ_J (y 0, X.map.logAt b₀ A y)) (planeDir 0) := by
    intro y
    have h0 : (y + planeDir 0) 0 = y 0 + 1 := by simp [planeDir]
    have hw_p : X.map.logAt b₀ A (y + planeDir 0) = X.map.logAt b₀ A y :=
      funext fun i => Tube.logAt_periodic X b₀ A i y
    show Φ_J ((y + planeDir 0) 0, X.map.logAt b₀ A (y + planeDir 0)) =
      Φ_J (y 0, X.map.logAt b₀ A y)
    rw [h0, hw_p, hΦJ_per]
  obtain ⟨C_J, hCJ0, hmulJ⟩ := Model.Bound.farWeightedMultiplier A.n A.n A.n (k - 1) hm4
    0 c.cut R_far le_rfl c.zero_le_cut hcut_le_Rfar (X.map.logAt b₀ A) W_J
    (Icc (-1 : ℝ) 2 ×ˢ closedBall (0 : Fin A.n → ℝ) ρ) hWJ_open hK_J hK_J_sub Φ_J hΦJ_cd
    hlog_tail0 (hlog_cont.mono fun y hy => lt_of_le_of_lt hcut_le_Rfar hy) hw_K hΦw_per
  -- 5. Choose `R_supp := max (c.cut + 2) (R_far + 2)`
  set R_supp : ℝ := max (c.cut + 2) (R_far + 2) with hRsupp
  refine ⟨C_J + 2, by linarith, R_supp, le_max_left _ _, fun η hη hsupp => ?_⟩
  have hR_far1_lt : R_far + 1 < R_supp := by linarith [le_max_right (c.cut + 2) (R_far + 2)]
  have hM₁_lt : M₁ < R_supp := by
    have : M₁ ≤ R_far := ((le_max_left _ _).trans (le_max_right _ _)).trans (le_max_left _ _)
    linarith
  have hcut_lt : c.cut < R_supp := by linarith [le_max_left (c.cut + 2) (R_far + 2)]
  -- Patch norms vanish
  have hpatch_zero : ∀ (d : Fin 2) (j : Fin c.m),
      chartSobolevNormVec (c.patch j).region (k - 1) 2
        ((c.patch j).expr (fun z => η z (planeDir d))) = 0 := by
    intro d j
    have hae : (c.patch j).expr (fun z => η z (planeDir d)) =ᵐ[volume.restrict (c.patch j).region]
        fun _ => 0 := by
      filter_upwards [ae_restrict_of_ae hsupp, ae_restrict_mem (c.patch j).isOpen_region.measurableSet]
        with z hz hzj
      have h1 : |z 1| ≤ M₁ := hM₁ j z hzj
      have href : (reflectAt b₀ z) 1 ≤ R_supp := by
        rw [hσ z]
        have habs : |σ * z 1| = |z 1| := by rw [abs_mul, hσ_abs, one_mul]
        linarith [(le_abs_self _).trans (habs.le.trans h1)]
      simp [FloerPatch.expr, hz href]
    unfold chartSobolevNormVec chartSobolevNorm
    refine Finset.sum_eq_zero fun i _ => ?_
    change (chartSobolevENorm (c.patch j).region (k - 1) 2
      (fun z => (c.patch j).expr (fun w => η w (planeDir d)) z i)).toReal = 0
    rw [chartSobolevENorm_congr' (c.patch j).isOpen_region (hae.mono fun z hz => congrFun hz i)]
    simp only [Pi.zero_apply]
    rw [chartSobolevENorm_zero' (c.patch j).isOpen_region, ENNReal.zero_toReal]
  -- Opposite end `!b₀` tail norm vanishes
  have houter_zero : ∀ d : Fin 2,
      floerTailNorm (k - 1) δ c.cut
        (X.tubeExpr (!b₀) (c.tube (!b₀)) (fun z => η z (planeDir d))) = 0 := by
    intro d
    have htail := (hη.2.2 d).2 (!b₀)
    simp only [mixedEndWeight, Bool.not_eq_self, ↓reduceIte] at htail
    have hae0 : ∀ᵐ y ∂(volume.restrict (endStrip c.cut)),
        X.tubeExpr (!b₀) (c.tube (!b₀)) (fun z => η z (planeDir d)) y = 0 := by
      have href_ae := (FloerBridge.reflIso (!b₀)).measurePreserving.quasiMeasurePreserving.ae hsupp
      filter_upwards [ae_restrict_of_ae href_ae,
        ae_restrict_mem (isOpen_endStrip' c.cut).measurableSet] with y hy hyS
      rw [FloerBridge.reflIso_apply] at hy
      have hneg : (reflectAt b₀ (reflectAt (!b₀) y)) 1 = -(y 1) := by
        cases b₀ <;> simp [reflectAt, planeDir] <;> ring
      have h0c : 0 ≤ c.cut := c.zero_le_cut
      have h1y : c.cut < y 1 := hyS
      have hy_le : (reflectAt b₀ (reflectAt (!b₀) y)) 1 ≤ R_supp := by
        rw [hneg]; linarith
      have hη0 : η (reflectAt (!b₀) y) = 0 := hy hy_le
      simp [FloerCylinderInput.tubeExpr, hη0]
    obtain ⟨G, hG, _⟩ := htail
    change floerTailNorm (k - 1) δ c.cut _ = 0
    have hG' : FloerTailJet (k - 1) c.cut
        (X.tubeExpr (!b₀) (c.tube (!b₀)) (fun z => η z (planeDir d))) G := hG
    rw [Seminorm.floerTailNorm_eq hG']
    have hG0 : ∀ i, ∀ ab ∈ chartMultiIndices (k - 1),
        G i ab =ᵐ[volume.restrict (endStrip c.cut)] fun _ => 0 := fun i ab hab => by
      have h0 : chartWeakDerivMulti (endStrip c.cut) ab
          (fun y => X.tubeExpr (!b₀) (c.tube (!b₀)) (fun z => η z (planeDir d)) y i)
          (fun _ => 0) := by
        unfold chartWeakDerivMulti
        clear * - hae0
        have : ∀ w : List PlaneCoord, ∀ {f : PlaneCoord → ℝ},
            f =ᵐ[volume.restrict (endStrip c.cut)] (fun _ => 0) →
            chartWeakDerivWord (endStrip c.cut) w f (fun _ => 0) := by
          intro w
          induction w with
          | nil => intro f hf; exact hf
          | cons v w ih => intro f hf; exact ⟨fun _ => 0, ih hf, Seminorm.weakDeriv_zero _ v⟩
        exact this (chartDirectionWord ab) (hae0.mono fun y hy => congrFun hy i)
      exact word_unique' (isOpen_endStrip' c.cut) _ (hG' i ab hab).1 h0
    have hq0 : Seminorm.jetQ (k - 1) δ c.cut G = 0 := by
      have hpow0 : Seminorm.jetQ (k - 1) δ c.cut G ^ 2 = 0 := by
        rw [← Seminorm.floerTailJetPow_eq hG']
        refine Finset.sum_eq_zero fun i _ => Finset.sum_eq_zero fun ab hab => ?_
        have hper_ae := ae_mono (Seminorm.restrict_endPeriod_le c.cut) (hG0 i ab hab)
        rw [lintegral_congr_ae (Filter.Eventually.mono hper_ae fun y hy => by
          show ENNReal.ofReal ((G i ab y) ^ 2 * Real.exp (2 * δ * y 1)) = 0; simp [hy]), lintegral_zero]
      exact (pow_eq_zero_iff (by norm_num : 2 ≠ 0)).1 hpow0
    rw [hq0, ENNReal.zero_toReal]
  -- Pointwise relation `tubeExpr b₀ A (η · 0) y = Φ_J (y 0, w y) (tubeExpr b₀ A (η · 1) y)` on `endStrip R_far`
  have hanti_eq : ∀ᵐ y ∂(volume.restrict (endStrip R_far)),
      X.tubeExpr b₀ A (fun z => η z (planeDir 0)) y =
      Φ_J (y 0, X.map.logAt b₀ A y) (X.tubeExpr b₀ A (fun z => η z (planeDir 1)) y) := by
    have hanti_ae := (FloerBridge.reflIso b₀).measurePreserving.quasiMeasurePreserving.ae hη.2.1
    filter_upwards [ae_restrict_of_ae hanti_ae,
      ae_restrict_mem (isOpen_endStrip' R_far).measurableSet] with y ha_y hy
    have hyR : R_far < y 1 := hy
    have hyc : c.cut ≤ y 1 := hcut_le_Rfar.trans hyR.le
    have hy_in : X.map.outward b₀ y ∈ A.image (y 0 : FloerTime) := by
      rw [← htube]; exact c.inTube b₀ y hyc
    have hexp_y : A.exp (y 0 : FloerTime) (X.map.logAt b₀ A y) = X.map.outward b₀ y :=
      (A.exp_log (y 0 : FloerTime) (X.map.outward b₀ y) hy_in).2
    have hρy : ‖X.map.logAt b₀ A y‖ ≤ ρ := by
      have : R_ρ ≤ y 1 := ((le_max_left _ _).trans (le_max_right _ _)).trans hyR.le
      exact (hR_ρ R_ρ le_rfl y this).le
    have hJy : X.path.J (σ * y 1) = X.path.J s0 :=
      hJ_const y (((le_max_right _ _).trans (le_max_right _ _)).trans (le_max_left _ _) |>.trans hyR.le)
    -- Antilinearity of `η` at `reflectAt b₀ y`
    have hη_anti : η (reflectAt b₀ y) (planeDir 0) =
        -((X.path.J ((reflectAt b₀ y) 1)).endo (X.liftMap (reflectAt b₀ y))
          (η (reflectAt b₀ y) (planeDir 1))) := by
      have hrot : planeRot (planeDir 1) = planeDir 0 := by
        have h0 : (planeDir 1 : PlaneCoord) 0 = 0 := by simp [planeDir]
        have h1 : (planeDir 1 : PlaneCoord) 1 = 1 := by simp [planeDir]
        rw [planeRot, h0, h1, one_smul, zero_smul, sub_zero]
      have ha := ha_y (planeDir 1)
      rw [FloerBridge.reflIso_apply, hrot] at ha
      exact ha
    have hlift : X.liftMap (reflectAt b₀ y) = X.map.outward b₀ y := by
      cases b₀ with
      | true => rfl
      | false =>
        have e0 : (reflectAt false y) 0 = y 0 := by simp [reflectAt, planeDir]
        have e1 : (reflectAt false y) 1 = -(y 1) := by simp [reflectAt, planeDir]; ring
        show X.map.u (((reflectAt false y) 0 : FloerTime), (reflectAt false y) 1) =
          X.map.u ((y 0 : FloerTime), -(y 1))
        rw [e0, e1]
    have hterm : ∀ s ∈ Tc,
        φ s (y 0) • X.tubeExpr b₀ A (fun z => η z (planeDir 0)) y =
        φ s (y 0) • jCoef s (y 0, X.map.logAt b₀ A y)
          (X.tubeExpr b₀ A (fun z => η z (planeDir 1)) y) := by
      intro s hs
      by_cases hc : Real.cos (2 * Real.pi * ε s) ≤ Real.cos (2 * Real.pi * (y 0 - s))
      · congr 1
        have hmem := hφdom s hs (y 0) hc _ hρy
        have hlog_eq := mfderiv_log (F := X) (a s) A hmem
        change ∀ v : T.E, (mfderiv T.I 𝓘(ℝ, Fin A.n → ℝ) (A.log (y 0 : FloerTime))
          (A.exp (y 0 : FloerTime) (X.map.logAt b₀ A y)) v : Fin A.n → ℝ) =
          gG (F := X) (a s) A (y 0, X.map.logAt b₀ A y)
            (X.toCoords (a s) (A.exp (y 0 : FloerTime) (X.map.logAt b₀ A y)) v) at hlog_eq
        rw [hexp_y] at hlog_eq
        have h1 := hlog_eq (η (reflectAt b₀ y) (planeDir 0))
        have h2 := hlog_eq (η (reflectAt b₀ y) (planeDir 1))
        have hmM_eq := mM_gG (F := X) (a s) A hmem
          (X.toCoords (a s) (X.map.outward b₀ y) (η (reflectAt b₀ y) (planeDir 1)))
        have hsrc : X.map.outward b₀ y ∈ (X.localChart (a s)).source := by
          rw [← hexp_y]; exact hmem.2
        have hJ_chart : X.toCoords (a s) (X.map.outward b₀ y)
            ((X.path.J s0).endo (X.map.outward b₀ y) (η (reflectAt b₀ y) (planeDir 1))) =
            X.complexAt s0 (a s) (expC (F := X) (a s) A (y 0, X.map.logAt b₀ A y))
              (X.toCoords (a s) (X.map.outward b₀ y) (η (reflectAt b₀ y) (planeDir 1))) := by
          have hinv : (X.localChart (a s)).symm (X.localChart (a s) (X.map.outward b₀ y)) =
              X.map.outward b₀ y := (X.localChart (a s)).left_inv hsrc
          have hft : X.fromCoords (a s) (X.localChart (a s) (X.map.outward b₀ y))
              (X.toCoords (a s) (X.map.outward b₀ y) (η (reflectAt b₀ y) (planeDir 1))) =
              η (reflectAt b₀ y) (planeDir 1) := by
            have hsrc' : X.map.outward b₀ y ∈ (chartAt T.B (a s)).source := by
              simpa only [FloerCylinderInput.localChart, extChartAt_source] using hsrc
            exact Connection.fromCoords_toCoords (F := X) (a s) hsrc' (η (reflectAt b₀ y) (planeDir 1))
          simp only [FloerCylinderInput.complexAt, expC, ContinuousLinearMap.comp_apply]
          rw [hexp_y, hft, hinv]
        change (mfderiv T.I 𝓘(ℝ, Fin A.n → ℝ) (A.log (y 0 : FloerTime)) (X.map.outward b₀ y)
            (η (reflectAt b₀ y) (planeDir 0)) : Fin A.n → ℝ) = _
        rw [h1, hη_anti, hσ y, hJy, hlift, map_neg, map_neg, hJ_chart]
        simp only [jCoef, ContinuousLinearMap.neg_apply, ContinuousLinearMap.comp_apply]
        congr 1; congr 1; congr 1
        rw [← hmM_eq, ← h2]; rfl
      · have e0 : φ s (y 0) = 0 := by by_contra hne; exact lt_asymm (not_le.1 hc) (hφsupp s _ hne)
        simp [e0]
    have hsum1 : (∑ s ∈ Tc, φ s (y 0) • X.tubeExpr b₀ A (fun z => η z (planeDir 0)) y) =
        X.tubeExpr b₀ A (fun z => η z (planeDir 0)) y := by
      rw [← Finset.sum_smul, hφ1 (y 0), one_smul]
    rw [← hsum1]
    simp only [Φ_J, ContinuousLinearMap.coe_sum', Finset.sum_apply, ContinuousLinearMap.smul_apply]
    exact Finset.sum_congr rfl hterm
  -- Apply `hmulJ` to `g := tubeExpr b₀ A (η · 1)` and `q := fun y => Φ_J (y 0, w y) (g y)`
  have hg1_tail : IsFloerTail (k - 1) 0 c.cut (X.tubeExpr b₀ A (fun z => η z (planeDir 1))) := by
    have h := (hη.2.2 1).2 b₀
    simp only [mixedEndWeight, ↓reduceIte] at h
    rwa [htube] at h
  have hg0_tail : IsFloerTail (k - 1) 0 c.cut (X.tubeExpr b₀ A (fun z => η z (planeDir 0))) := by
    have h := (hη.2.2 0).2 b₀
    simp only [mixedEndWeight, ↓reduceIte] at h
    rwa [htube] at h
  have hmul_res := hmulJ (X.tubeExpr b₀ A (fun z => η z (planeDir 1)))
    (fun y => Φ_J (y 0, X.map.logAt b₀ A y) (X.tubeExpr b₀ A (fun z => η z (planeDir 1)) y))
    hg1_tail (fun _ _ => rfl)
  -- Since `η` vanishes for `(reflectAt b₀ z) 1 ≤ R_supp` and `R_far + 1 < R_supp`,
  -- `floerTailNorm (k - 1) 0 c.cut (tubeExpr b₀ A (η · 0)) = floerTailNorm (k - 1) 0 (R_far + 1) ...`
  have h0_supp : ∀ᵐ y : PlaneCoord, y 1 ≤ R_supp →
      X.tubeExpr b₀ A (fun z => η z (planeDir 0)) y = 0 := by
    have href_ae := (FloerBridge.reflIso b₀).measurePreserving.quasiMeasurePreserving.ae hsupp
    filter_upwards [href_ae] with y hy hyR
    rw [FloerBridge.reflIso_apply] at hy
    have hrr : (reflectAt b₀ (reflectAt b₀ y)) 1 = y 1 := by
      cases b₀ with
      | true => simp [reflectAt]
      | false => simp [reflectAt, planeDir]; ring
    have hη0 : η (reflectAt b₀ y) = 0 := hy (by rw [hrr]; exact hyR)
    simp [FloerCylinderInput.tubeExpr, hη0]
  have h0_cut_eq : floerTailNorm (k - 1) 0 c.cut (X.tubeExpr b₀ A (fun z => η z (planeDir 0))) =
      floerTailNorm (k - 1) 0 (R_far + 1) (X.tubeExpr b₀ A (fun z => η z (planeDir 0))) := by
    obtain ⟨G0, hG0, _⟩ := hg0_tail
    have hG0_R : FloerTailJet (k - 1) (R_far + 1)
        (X.tubeExpr b₀ A (fun z => η z (planeDir 0))) G0 := fun i ab hab =>
      ⟨word_restrict' (isOpen_endStrip' (R_far + 1)) (isOpen_endStrip' c.cut)
        (fun y hy => by have hy' : R_far + 1 < y 1 := hy; show c.cut < y 1; linarith)
        _ _ _ (hG0 i ab hab).1, (hG0 i ab hab).2.1,
       (hG0 i ab hab).2.2.mono_measure (Measure.restrict_mono
         (fun y hy => by have hy' : R_far + 1 < y 1 := hy; show c.cut < y 1; linarith) le_rfl)⟩
    rw [Seminorm.floerTailNorm_eq hG0, Seminorm.floerTailNorm_eq hG0_R]
    have hsq_eq : Seminorm.jetQ (k - 1) 0 c.cut G0 ^ 2 = Seminorm.jetQ (k - 1) 0 (R_far + 1) G0 ^ 2 := by
      rw [← Seminorm.floerTailJetPow_eq hG0, ← Seminorm.floerTailJetPow_eq hG0_R]
      refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun ab hab => ?_
      have hG0_zero : ∀ᵐ y ∂(volume.restrict {y : PlaneCoord | c.cut < y 1 ∧ y 1 < R_supp}),
          G0 i ab y = 0 := by
        have ho : IsOpen {y : PlaneCoord | c.cut < y 1 ∧ y 1 < R_supp} :=
          (isOpen_lt continuous_const (EuclideanSpace.proj (1 : Fin 2)).continuous).inter
            (isOpen_lt (EuclideanSpace.proj (1 : Fin 2)).continuous continuous_const)
        have hsub : {y : PlaneCoord | c.cut < y 1 ∧ y 1 < R_supp} ⊆ endStrip c.cut := fun _ hy => hy.1
        have h1 := word_restrict' ho (isOpen_endStrip' c.cut) hsub _ _ _ (hG0 i ab hab).1
        have h0 : chartWeakDerivMulti {y : PlaneCoord | c.cut < y 1 ∧ y 1 < R_supp} ab
            (fun y => X.tubeExpr b₀ A (fun z => η z (planeDir 0)) y i) (fun _ => 0) := by
          unfold chartWeakDerivMulti
          have hae : (fun y => X.tubeExpr b₀ A (fun z => η z (planeDir 0)) y i) =ᵐ[volume.restrict
              {y : PlaneCoord | c.cut < y 1 ∧ y 1 < R_supp}] fun _ => 0 := by
            filter_upwards [ae_restrict_of_ae h0_supp, ae_restrict_mem ho.measurableSet] with y hy hyS
            exact congrFun (hy hyS.2.le) i
          clear * - hae
          have : ∀ w : List PlaneCoord, ∀ {f : PlaneCoord → ℝ},
              f =ᵐ[volume.restrict {y : PlaneCoord | c.cut < y 1 ∧ y 1 < R_supp}] (fun _ => 0) →
              chartWeakDerivWord {y : PlaneCoord | c.cut < y 1 ∧ y 1 < R_supp} w f (fun _ => 0) := by
            intro w
            induction w with
            | nil => intro f hf; exact hf
            | cons v w ih => intro f hf; exact ⟨fun _ => 0, ih hf, Seminorm.weakDeriv_zero _ v⟩
          exact this (chartDirectionWord ab) hae
        exact word_unique' ho _ h1 h0
      have hper_sub : endPeriod (R_far + 1) ⊆ endPeriod c.cut :=
        fun y hy => ⟨hy.1, hy.2.1, by linarith [hy.2.2, hcut_le_Rfar]⟩
      have hmeas : MeasurableSet (endPeriod (R_far + 1)) :=
        (isClosed_le continuous_const (EuclideanSpace.proj (0 : Fin 2)).continuous).measurableSet.inter
          ((isOpen_lt (EuclideanSpace.proj (0 : Fin 2)).continuous continuous_const).measurableSet.inter
            (isClosed_le continuous_const (EuclideanSpace.proj (1 : Fin 2)).continuous).measurableSet)
      have hmeas_c : MeasurableSet (endPeriod c.cut) :=
        (isClosed_le continuous_const (EuclideanSpace.proj (0 : Fin 2)).continuous).measurableSet.inter
          ((isOpen_lt (EuclideanSpace.proj (0 : Fin 2)).continuous continuous_const).measurableSet.inter
            (isClosed_le continuous_const (EuclideanSpace.proj (1 : Fin 2)).continuous).measurableSet)
      rw [← Set.union_diff_cancel hper_sub, lintegral_union (hmeas_c.diff hmeas) disjoint_sdiff_self_right]
      have hdiff0 : (∫⁻ y in endPeriod c.cut \ endPeriod (R_far + 1),
          ENNReal.ofReal ((G0 i ab y) ^ 2 * Real.exp (2 * 0 * y 1))) = 0 := by
        have hae_d : ∀ᵐ y ∂(volume.restrict (endPeriod c.cut \ endPeriod (R_far + 1))), G0 i ab y = 0 := by
          have hsub_ae : ∀ᵐ y ∂(volume.restrict (endPeriod c.cut \ endPeriod (R_far + 1))),
              y ∈ {y : PlaneCoord | c.cut < y 1 ∧ y 1 < R_supp} := by
            filter_upwards [ae_restrict_of_ae (ae_coord_ne 1 c.cut),
              ae_restrict_mem (hmeas_c.diff hmeas)]
              with y hyne ⟨hy1, hy2⟩
            refine ⟨lt_of_le_of_ne hy1.2.2 hyne.symm, ?_⟩
            have hlt : y 1 < R_far + 1 := by
              by_contra hge; exact hy2 ⟨hy1.1, hy1.2.1, not_lt.1 hge⟩
            linarith
          have hmeas_strip : MeasurableSet {y : PlaneCoord | c.cut < y 1 ∧ y 1 < R_supp} :=
            ((isOpen_lt continuous_const (EuclideanSpace.proj (1 : Fin 2)).continuous).inter
              (isOpen_lt (EuclideanSpace.proj (1 : Fin 2)).continuous continuous_const)).measurableSet
          have h0' : ∀ᵐ y : PlaneCoord, y ∈ {y : PlaneCoord | c.cut < y 1 ∧ y 1 < R_supp} → G0 i ab y = 0 := by
            rwa [ae_restrict_iff' hmeas_strip] at hG0_zero
          filter_upwards [hsub_ae, ae_restrict_of_ae h0'] with y hy1 hy2
          exact hy2 hy1
        rw [lintegral_congr_ae (hae_d.mono fun y hy => by
          show ENNReal.ofReal ((G0 i ab y) ^ 2 * Real.exp (2 * 0 * y 1)) = 0; simp [hy]), lintegral_zero]
      rw [hdiff0, add_zero]
    have hq_eq : Seminorm.jetQ (k - 1) 0 c.cut G0 = Seminorm.jetQ (k - 1) 0 (R_far + 1) G0 := by
      calc Seminorm.jetQ (k - 1) 0 c.cut G0
          = (Seminorm.jetQ (k - 1) 0 c.cut G0 ^ (2 : ℝ)) ^ (1 / 2 : ℝ) := by
            rw [← ENNReal.rpow_mul]; norm_num
        _ = (Seminorm.jetQ (k - 1) 0 (R_far + 1) G0 ^ (2 : ℝ)) ^ (1 / 2 : ℝ) := by
            rw [ENNReal.rpow_two, ENNReal.rpow_two, hsq_eq]
        _ = Seminorm.jetQ (k - 1) 0 (R_far + 1) G0 := by
            rw [← ENNReal.rpow_mul]; norm_num
    rw [hq_eq]
  have h0_congr : floerTailNorm (k - 1) 0 (R_far + 1) (X.tubeExpr b₀ A (fun z => η z (planeDir 0))) =
      floerTailNorm (k - 1) 0 (R_far + 1)
        (fun y => Φ_J (y 0, X.map.logAt b₀ A y) (X.tubeExpr b₀ A (fun z => η z (planeDir 1)) y)) := by
    have hae_R1 : (X.tubeExpr b₀ A (fun z => η z (planeDir 0))) =ᵐ[volume.restrict (endStrip (R_far + 1))]
        fun y => Φ_J (y 0, X.map.logAt b₀ A y) (X.tubeExpr b₀ A (fun z => η z (planeDir 1)) y) :=
      ae_restrict_of_ae_restrict_of_subset
        (fun y hy => by have hy' : R_far + 1 < y 1 := hy; show R_far < y 1; linarith) hanti_eq
    obtain ⟨G0, hG0, _⟩ := hg0_tail
    have hG0_R : FloerTailJet (k - 1) (R_far + 1)
        (X.tubeExpr b₀ A (fun z => η z (planeDir 0))) G0 := fun i ab hab =>
      ⟨word_restrict' (isOpen_endStrip' (R_far + 1)) (isOpen_endStrip' c.cut)
        (fun y hy => by have hy' : R_far + 1 < y 1 := hy; show c.cut < y 1; linarith)
        _ _ _ (hG0 i ab hab).1, (hG0 i ab hab).2.1,
       (hG0 i ab hab).2.2.mono_measure (Measure.restrict_mono
         (fun y hy => by have hy' : R_far + 1 < y 1 := hy; show c.cut < y 1; linarith) le_rfl)⟩
    have hG0_Φ : FloerTailJet (k - 1) (R_far + 1)
        (fun y => Φ_J (y 0, X.map.logAt b₀ A y) (X.tubeExpr b₀ A (fun z => η z (planeDir 1)) y)) G0 :=
      fun i ab hab =>
        ⟨word_congr' (hae_R1.mono fun y hy => congrFun hy i) _ (hG0_R i ab hab).1, (hG0_R i ab hab).2⟩
    rw [Seminorm.floerTailNorm_eq hG0_R, Seminorm.floerTailNorm_eq hG0_Φ]
  -- Assemble `mixedTargetNorm`
  unfold mixedTargetNorm
  rw [Fin.sum_univ_two]
  have hmix_d : ∀ d : Fin 2,
      mixedAlongNorm c (k - 1) δ b₀ (fun z => η z (planeDir d)) =
        floerTailNorm (k - 1) 0 c.cut (X.tubeExpr b₀ A (fun z => η z (planeDir d))) := fun d => by
    unfold mixedAlongNorm
    rw [Finset.sum_eq_zero fun j _ => hpatch_zero d j, zero_add]
    have hsum : (∑ b : Bool, floerTailNorm (k - 1) (mixedEndWeight δ b₀ b) c.cut
        (X.tubeExpr b (c.tube b) (fun z => η z (planeDir d)))) =
        floerTailNorm (k - 1) (mixedEndWeight δ b₀ b₀) c.cut
          (X.tubeExpr b₀ (c.tube b₀) (fun z => η z (planeDir d))) +
        floerTailNorm (k - 1) (mixedEndWeight δ b₀ (!b₀)) c.cut
          (X.tubeExpr (!b₀) (c.tube (!b₀)) (fun z => η z (planeDir d))) := by
      rw [Fintype.sum_bool]; cases b₀; exact add_comm _ _; rfl
    rw [hsum, htube]
    simp only [mixedEndWeight, ↓reduceIte, Bool.not_eq_self]
    rw [houter_zero d, add_zero]
  change mixedAlongNorm c (k - 1) δ b₀ (fun y => η y (planeDir 0)) +
      mixedAlongNorm c (k - 1) δ b₀ (fun y => η y (planeDir 1)) ≤ _
  rw [hmix_d 0, hmix_d 1, h0_cut_eq, h0_congr]
  have hnn : 0 ≤ floerTailNorm (k - 1) 0 c.cut (X.tubeExpr b₀ A (fun z => η z (planeDir 1))) :=
    ENNReal.toReal_nonneg
  linarith [hmul_res.2]

end ZeroTailAntiLinear

/-! ### 4. Unit-box `L²`-summed `W^{m,2}` bounds -/

section UnitBoxTools

/-- Reference open unit box `V0_u = (0, 1) × (0, 1)`. -/
def V0_u : Set PlaneCoord := {y : PlaneCoord | 0 < y 0 ∧ y 0 < 1 ∧ 0 < y 1 ∧ y 1 < 1}

/-- Enlarged open box `U0_u = (-1/2, 3/2) × (-1/2, 3/2)` containing `closure V0_u`. -/
def U0_u : Set PlaneCoord :=
  {y : PlaneCoord | -(1 / 2) < y 0 ∧ y 0 < 3 / 2 ∧ -(1 / 2) < y 1 ∧ y 1 < 3 / 2}

theorem isOpen_V0_u : IsOpen V0_u :=
  (isOpen_lt continuous_const (EuclideanSpace.proj (0 : Fin 2)).continuous).inter
    ((isOpen_lt (EuclideanSpace.proj (0 : Fin 2)).continuous continuous_const).inter
      ((isOpen_lt continuous_const (EuclideanSpace.proj (1 : Fin 2)).continuous).inter
        (isOpen_lt (EuclideanSpace.proj (1 : Fin 2)).continuous continuous_const)))

theorem isOpen_U0_u : IsOpen U0_u :=
  (isOpen_lt continuous_const (EuclideanSpace.proj (0 : Fin 2)).continuous).inter
    ((isOpen_lt (EuclideanSpace.proj (0 : Fin 2)).continuous continuous_const).inter
      ((isOpen_lt continuous_const (EuclideanSpace.proj (1 : Fin 2)).continuous).inter
        (isOpen_lt (EuclideanSpace.proj (1 : Fin 2)).continuous continuous_const)))

theorem isChartRelCompact_V0_U0_u : IsChartRelCompact V0_u U0_u := by
  have hcl : closure V0_u ⊆ {y : PlaneCoord | 0 ≤ y 0 ∧ y 0 ≤ 1 ∧ 0 ≤ y 1 ∧ y 1 ≤ 1} := by
    refine closure_minimal (fun y hy => ⟨hy.1.le, hy.2.1.le, hy.2.2.1.le, hy.2.2.2.le⟩) ?_
    exact (isClosed_le continuous_const (EuclideanSpace.proj (0 : Fin 2)).continuous).inter
      ((isClosed_le (EuclideanSpace.proj (0 : Fin 2)).continuous continuous_const).inter
        ((isClosed_le continuous_const (EuclideanSpace.proj (1 : Fin 2)).continuous).inter
          (isClosed_le (EuclideanSpace.proj (1 : Fin 2)).continuous continuous_const)))
  have hbd : closure V0_u ⊆ closedBall (0 : PlaneCoord) 2 := fun y hy => by
    have h := hcl hy
    rw [mem_closedBall_zero_iff, EuclideanSpace.norm_eq]
    have hsq : ∑ i : Fin 2, ‖y i‖ ^ 2 ≤ 4 := by
      rw [Fin.sum_univ_two]; simp only [Real.norm_eq_abs, sq_abs]
      nlinarith [h.1, h.2.1, h.2.2.1, h.2.2.2]
    exact (Real.sqrt_le_sqrt hsq).trans
      (by rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)])
  exact ⟨(isCompact_closedBall _ _).of_isClosed_subset isClosed_closure hbd,
    fun y hy => by
      have h := hcl hy; dsimp only [Set.mem_setOf_eq] at h
      exact ⟨by linarith, by linarith, by linarith, by linarith⟩⟩

/-- Translating a weak derivative along a constant vector `c : PlaneCoord`. -/
theorem chartWeakDerivMulti_translate {U : Set PlaneCoord} (hU : IsOpen U) (c : PlaneCoord)
    (ab : ℕ × ℕ) {f g : PlaneCoord → ℝ}
    (h : chartWeakDerivMulti ((fun y => y + c) '' U) ab f g) :
    chartWeakDerivMulti U ab (fun y => f (y + c)) (fun y => g (y + c)) := by
  have h1 : ∀ v : PlaneCoord, ∀ {f' g' : PlaneCoord → ℝ},
      chartWeakDeriv ((fun y => y + c) '' U) v f' g' →
      chartWeakDeriv U v (fun y => f' (y + c)) (fun y => g' (y + c)) := by
    intro v f' g' hfg
    have hmp := measurePreserving_add_right volume c
    have hme := (Homeomorph.addRight c).measurableEmbedding
    have hpre : (fun y => y + c) ⁻¹' ((fun y => y + c) '' U) = U :=
      Set.preimage_image_eq U (add_left_injective c)
    have hloc : ∀ {p : PlaneCoord → ℝ}, LocallyIntegrableOn p ((fun y => y + c) '' U) volume →
        LocallyIntegrableOn (fun y => p (y + c)) U volume := fun hp x hx => by
      obtain ⟨s, hs, hint⟩ := hp (x + c) ⟨x, hx, rfl⟩
      exact ⟨(fun y => y + c) ⁻¹' s,
        (continuous_id.add continuous_const).continuousWithinAt.tendsto_nhdsWithin
          (mapsTo_image _ U) hs, (hmp.integrableOn_comp_preimage hme).mpr hint⟩
    refine ⟨hloc hfg.1, hloc hfg.2.1, fun φ hφ => ?_⟩
    let ψ : PlaneCoord → ℝ := fun x => φ (x - c)
    have hψ : IsChartTestFunction ((fun y => y + c) '' U) ψ :=
      ⟨fun m => (hφ.1 m).comp (contDiff_id.sub contDiff_const),
       hφ.2.1.comp_homeomorph (Homeomorph.subRight c), fun x hx => by
         have hts : tsupport ψ = (Homeomorph.subRight c) ⁻¹' tsupport φ := by
           simp only [tsupport, Homeomorph.preimage_closure]; rfl
         rw [hts] at hx; exact ⟨x - c, hφ.2.2 hx, sub_add_cancel x c⟩⟩
    have hstep := hfg.2.2 ψ hψ
    have he1 : (∫ x in (fun y => y + c) '' U, f' x * fderiv ℝ ψ x v) =
        ∫ y in U, f' (y + c) * fderiv ℝ φ y v := by
      rw [← hmp.setIntegral_preimage_emb hme (fun x => f' x * fderiv ℝ ψ x v) _, hpre]
      refine setIntegral_congr_fun hU.measurableSet fun y _ => ?_
      congr 1
      have : fderiv ℝ ψ (y + c) = fderiv ℝ φ y := by
        have hfd : HasFDerivAt ψ (fderiv ℝ φ y) (y + c) := by
          have hφd := ((hφ.1 1).differentiable (by simp) y).hasFDerivAt
          have hsub : HasFDerivAt (fun x : PlaneCoord => x - c) (ContinuousLinearMap.id ℝ PlaneCoord) (y + c) :=
            (hasFDerivAt_id (y + c)).sub_const c
          have hφd' : HasFDerivAt φ (fderiv ℝ φ y) (y + c - c) := by
            simpa [add_sub_cancel_right] using hφd
          simpa [ψ] using hφd'.comp (y + c) hsub
        exact hfd.fderiv
      rw [this]
    have he2 : (∫ x in (fun y => y + c) '' U, g' x * φ (x - c)) =
        ∫ y in U, g' (y + c) * φ y := by
      rw [← hmp.setIntegral_preimage_emb hme (fun x => g' x * φ (x - c)) _, hpre]
      refine setIntegral_congr_fun hU.measurableSet fun y _ => by simp [add_sub_cancel_right]
    rw [← he1, ← he2]; exact hstep
  have hmp : MeasurePreserving (fun y : PlaneCoord => y + c) (volume.restrict U)
      (volume.restrict ((fun y => y + c) '' U)) := by
    have := (measurePreserving_add_right volume c).restrict_preimage_emb
      (Homeomorph.addRight c).measurableEmbedding ((fun y => y + c) '' U)
    rwa [Set.preimage_image_eq U (add_left_injective c)] at this
  clear * - h1 hmp h
  unfold chartWeakDerivMulti at h ⊢
  generalize chartDirectionWord ab = w at h ⊢
  induction w generalizing g with
  | nil => exact hmp.quasiMeasurePreserving.ae h
  | cons v w ih =>
    obtain ⟨h', hh', hd⟩ := h
    exact ⟨fun y => h' (y + c), ih hh', h1 v hd⟩

/-- For a `0`-weighted tail `f` supported on `a_s < y 1 < b_s` (`c_cut + 1 < a_s`), its squared
`floerTailNorm m 0 c_cut` is bounded by the sum over `n ∈ Icc ⌊a_s⌋ ⌈b_s⌉` of squared unit-box
`W^{m,2}(V0_u)` norms. -/
theorem floerTailNorm_zero_sq_le_unitBox_sum {n m : ℕ} {c_cut a_s b_s : ℝ}
    (hc : c_cut + 1 < a_s) {f : PlaneCoord → Fin n → ℝ}
    (hf : IsFloerTail m 0 c_cut f)
    (hsupp : ∀ᵐ y : PlaneCoord, y 1 ≤ a_s ∨ b_s ≤ y 1 → f y = 0) :
    (floerTailNorm m 0 c_cut f) ^ 2 ≤
      ∑ k_z ∈ Finset.Icc ⌊a_s⌋ ⌈b_s⌉,
        (∑ i : Fin n, (chartSobolevENorm V0_u m 2 (fun y => f (y + !₂[0, (k_z : ℝ)]) i)).toReal) ^ 2 := by
  obtain ⟨G, hG, hfin⟩ := hf
  rw [Seminorm.floerTailNorm_eq hG]
  have hQ_ne_top : Seminorm.jetQ m 0 c_cut G ≠ ⊤ := by
    rw [Seminorm.floerTailJetPow_eq hG] at hfin
    exact fun h => by rw [h, ENNReal.top_pow (by norm_num)] at hfin; exact lt_irrefl ⊤ hfin
  have hsq_eq : (Seminorm.jetQ m 0 c_cut G).toReal ^ 2 =
      (∑ i : Fin n, ∑ ab ∈ chartMultiIndices m,
        ∫⁻ y in endPeriod c_cut, ENNReal.ofReal ((G i ab y) ^ 2 * Real.exp (2 * 0 * y 1))).toReal := by
    rw [← ENNReal.toReal_pow, ← Seminorm.floerTailJetPow_eq hG]
    rfl
  rw [hsq_eq]
  have hG_out : ∀ i, ∀ ab ∈ chartMultiIndices m,
      ∀ᵐ y ∂(volume.restrict (endPeriod c_cut)), y 1 ≤ a_s ∨ b_s ≤ y 1 → G i ab y = 0 := by
    intro i ab hab
    have hlow : ∀ᵐ y ∂(volume.restrict {y : PlaneCoord | c_cut < y 1 ∧ y 1 < a_s}), G i ab y = 0 := by
      have ho : IsOpen {y : PlaneCoord | c_cut < y 1 ∧ y 1 < a_s} :=
        (isOpen_lt continuous_const (EuclideanSpace.proj (1 : Fin 2)).continuous).inter
          (isOpen_lt (EuclideanSpace.proj (1 : Fin 2)).continuous continuous_const)
      have h1 := word_restrict' ho (isOpen_endStrip' c_cut) (fun _ hy => hy.1) _ _ _ (hG i ab hab).1
      have h0 : chartWeakDerivMulti {y : PlaneCoord | c_cut < y 1 ∧ y 1 < a_s} ab
          (fun y => f y i) (fun _ => 0) := by
        unfold chartWeakDerivMulti
        have hae : (fun y => f y i) =ᵐ[volume.restrict {y : PlaneCoord | c_cut < y 1 ∧ y 1 < a_s}]
            fun _ => 0 := by
          filter_upwards [ae_restrict_of_ae hsupp, ae_restrict_mem ho.measurableSet] with y hy hyS
          exact congrFun (hy (Or.inl hyS.2.le)) i
        clear * - hae
        have : ∀ w : List PlaneCoord, ∀ {g : PlaneCoord → ℝ},
            g =ᵐ[volume.restrict {y : PlaneCoord | c_cut < y 1 ∧ y 1 < a_s}] (fun _ => 0) →
            chartWeakDerivWord {y : PlaneCoord | c_cut < y 1 ∧ y 1 < a_s} w g (fun _ => 0) := by
          intro w; induction w with
          | nil => intro g hg; exact hg
          | cons v w ih => intro g hg; exact ⟨fun _ => 0, ih hg, Seminorm.weakDeriv_zero _ v⟩
        exact this (chartDirectionWord ab) hae
      exact word_unique' ho _ h1 h0
    have hhi : ∀ᵐ y ∂(volume.restrict {y : PlaneCoord | max c_cut b_s < y 1}), G i ab y = 0 := by
      have ho : IsOpen {y : PlaneCoord | max c_cut b_s < y 1} :=
        isOpen_lt continuous_const (EuclideanSpace.proj (1 : Fin 2)).continuous
      have h1 := word_restrict' ho (isOpen_endStrip' c_cut)
        (fun _ hy => show c_cut < _ from lt_of_le_of_lt (le_max_left _ _) hy) _ _ _ (hG i ab hab).1
      have h0 : chartWeakDerivMulti {y : PlaneCoord | max c_cut b_s < y 1} ab
          (fun y => f y i) (fun _ => 0) := by
        unfold chartWeakDerivMulti
        have hae : (fun y => f y i) =ᵐ[volume.restrict {y : PlaneCoord | max c_cut b_s < y 1}]
            fun _ => 0 := by
          filter_upwards [ae_restrict_of_ae hsupp, ae_restrict_mem ho.measurableSet] with y hy hyS
          exact congrFun (hy (Or.inr (lt_of_le_of_lt (le_max_right _ _) hyS).le)) i
        clear * - hae
        have : ∀ w : List PlaneCoord, ∀ {g : PlaneCoord → ℝ},
            g =ᵐ[volume.restrict {y : PlaneCoord | max c_cut b_s < y 1}] (fun _ => 0) →
            chartWeakDerivWord {y : PlaneCoord | max c_cut b_s < y 1} w g (fun _ => 0) := by
          intro w; induction w with
          | nil => intro g hg; exact hg
          | cons v w ih => intro g hg; exact ⟨fun _ => 0, ih hg, Seminorm.weakDeriv_zero _ v⟩
        exact this (chartDirectionWord ab) hae
      exact word_unique' ho _ h1 h0
    have hline : ∀ r : ℝ, ∀ᵐ y : PlaneCoord, y 1 ≠ r := fun r => ae_coord_ne 1 r
    have hmeas_low : MeasurableSet {y : PlaneCoord | c_cut < y 1 ∧ y 1 < a_s} :=
      ((isOpen_lt continuous_const (EuclideanSpace.proj (1 : Fin 2)).continuous).inter
        (isOpen_lt (EuclideanSpace.proj (1 : Fin 2)).continuous continuous_const)).measurableSet
    have hlow' : ∀ᵐ y : PlaneCoord, c_cut < y 1 ∧ y 1 < a_s → G i ab y = 0 := by
      rwa [ae_restrict_iff' hmeas_low] at hlow
    have hmeas_hi : MeasurableSet {y : PlaneCoord | max c_cut b_s < y 1} :=
      (isOpen_lt continuous_const (EuclideanSpace.proj (1 : Fin 2)).continuous).measurableSet
    have hhi' : ∀ᵐ y : PlaneCoord, max c_cut b_s < y 1 → G i ab y = 0 := by
      rwa [ae_restrict_iff' hmeas_hi] at hhi
    filter_upwards [ae_restrict_of_ae hlow', ae_restrict_of_ae hhi',
      ae_restrict_of_ae (hline c_cut), ae_restrict_of_ae (hline a_s), ae_restrict_of_ae (hline b_s),
      ae_restrict_mem ((isClosed_le continuous_const (EuclideanSpace.proj (0 : Fin 2)).continuous).measurableSet.inter
        ((isOpen_lt (EuclideanSpace.proj (0 : Fin 2)).continuous continuous_const).measurableSet.inter
          (isClosed_le continuous_const (EuclideanSpace.proj (1 : Fin 2)).continuous).measurableSet))]
      with y h1 h2 hnc hna hnb hy hor
    rcases hor with hle | hge
    · exact h1 ⟨lt_of_le_of_ne hy.2.2 hnc.symm, lt_of_le_of_ne hle hna⟩
    · exact h2 (max_lt (lt_of_le_of_ne hy.2.2 hnc.symm) (lt_of_le_of_ne hge hnb.symm))
  let S_Z : Finset ℤ := Finset.Icc ⌊a_s⌋ ⌈b_s⌉
  have hcov : ∀ i, ∀ ab ∈ chartMultiIndices m,
      (∫⁻ y in endPeriod c_cut, ENNReal.ofReal ((G i ab y) ^ 2 * Real.exp (2 * 0 * y 1))) ≤
      ∑ k_z ∈ S_Z, ∫⁻ y in V0_u, ENNReal.ofReal ((G i ab (y + !₂[0, (k_z : ℝ)])) ^ 2) := by
    intro i ab hab
    let B_cov : Set PlaneCoord := ⋃ k_z ∈ S_Z, (fun y => y + !₂[0, (k_z : ℝ)]) '' V0_u
    have hB_meas : MeasurableSet B_cov :=
      Finset.measurableSet_biUnion S_Z fun _ _ =>
        ((Homeomorph.addRight _).measurableEmbedding.measurableSet_image).mpr isOpen_V0_u.measurableSet
    have hdiff_zero : ∀ᵐ y ∂(volume.restrict (endPeriod c_cut \ B_cov)), G i ab y = 0 := by
      have hline0 : ∀ᵐ y : PlaneCoord, y 0 ≠ 0 := ae_coord_ne 0 0
      have hlineZ : ∀ᵐ y : PlaneCoord, ∀ n : ℤ, y 1 ≠ (n : ℝ) := ae_all_iff.2 fun n => ae_coord_ne 1 (n : ℝ)
      have hGout' := ae_mono (Measure.restrict_mono (Set.diff_subset (s := endPeriod c_cut) (t := B_cov)) le_rfl) (hG_out i ab hab)
      filter_upwards [hGout', ae_restrict_of_ae hline0, ae_restrict_of_ae hlineZ,
        ae_restrict_mem (MeasurableSet.diff
          ((isClosed_le continuous_const (EuclideanSpace.proj (0 : Fin 2)).continuous).measurableSet.inter
            ((isOpen_lt (EuclideanSpace.proj (0 : Fin 2)).continuous continuous_const).measurableSet.inter
              (isClosed_le continuous_const (EuclideanSpace.proj (1 : Fin 2)).continuous).measurableSet)) hB_meas)]
        with y hyG hy0 hyZ ⟨hyP, hyNotB⟩
      by_contra hne
      have hab_in : a_s < y 1 ∧ y 1 < b_s := by
        by_contra h; push_neg at h
        by_cases h1 : y 1 ≤ a_s
        · exact hne (hyG (Or.inl h1))
        · exact hne (hyG (Or.inr (h (lt_of_not_ge h1))))
      have hk_mem : ⌊y 1⌋ ∈ S_Z := Finset.mem_Icc.2
        ⟨Int.floor_mono hab_in.1.le, (Int.floor_le_ceil (y 1)).trans (Int.ceil_mono hab_in.2.le)⟩
      have hy_in_B : y ∈ B_cov := by
        refine mem_iUnion₂.2 ⟨⌊y 1⌋, hk_mem, y - !₂[0, (⌊y 1⌋ : ℝ)], ?_, sub_add_cancel _ _⟩
        refine ⟨by simp [lt_of_le_of_ne hyP.1 hy0.symm], by simp [hyP.2.1], ?_, ?_⟩
        · have : (y - !₂[0, (⌊y 1⌋ : ℝ)]) 1 = y 1 - (⌊y 1⌋ : ℝ) := rfl
          rw [this]; exact sub_pos.2 (lt_of_le_of_ne (Int.floor_le (y 1)) (hyZ ⌊y 1⌋).symm)
        · have : (y - !₂[0, (⌊y 1⌋ : ℝ)]) 1 = y 1 - (⌊y 1⌋ : ℝ) := rfl
          rw [this]; linarith [Int.lt_floor_add_one (y 1)]
      exact hyNotB hy_in_B
    have hsplit : (∫⁻ y in endPeriod c_cut, ENNReal.ofReal ((G i ab y) ^ 2 * Real.exp (2 * 0 * y 1))) ≤
        ∫⁻ y in B_cov, ENNReal.ofReal ((G i ab y) ^ 2) := by
      have h1 : endPeriod c_cut ⊆ B_cov ∪ (endPeriod c_cut \ B_cov) := fun y hy =>
        by by_cases h : y ∈ B_cov; exact Or.inl h; exact Or.inr ⟨hy, h⟩
      calc (∫⁻ y in endPeriod c_cut, ENNReal.ofReal ((G i ab y) ^ 2 * Real.exp (2 * 0 * y 1)))
          = ∫⁻ y in endPeriod c_cut, ENNReal.ofReal ((G i ab y) ^ 2) := by
            simp only [mul_zero, zero_mul, Real.exp_zero, mul_one]
        _ ≤ ∫⁻ y in B_cov ∪ (endPeriod c_cut \ B_cov), ENNReal.ofReal ((G i ab y) ^ 2) :=
            lintegral_mono_set h1
        _ ≤ (∫⁻ y in B_cov, ENNReal.ofReal ((G i ab y) ^ 2)) +
            ∫⁻ y in endPeriod c_cut \ B_cov, ENNReal.ofReal ((G i ab y) ^ 2) :=
            lintegral_union_le _ _ _
        _ = ∫⁻ y in B_cov, ENNReal.ofReal ((G i ab y) ^ 2) := by
            rw [lintegral_congr_ae (hdiff_zero.mono fun y hy => by
              show ENNReal.ofReal ((G i ab y) ^ 2) = 0; simp [hy]), lintegral_zero, add_zero]
    refine hsplit.trans ?_
    have hbiUnion : (∫⁻ y in B_cov, ENNReal.ofReal ((G i ab y) ^ 2)) ≤
        ∑ k_z ∈ S_Z, ∫⁻ y in (fun y => y + !₂[0, (k_z : ℝ)]) '' V0_u,
          ENNReal.ofReal ((G i ab y) ^ 2) := by
      change (∫⁻ y in ⋃ k_z ∈ S_Z, (fun y => y + !₂[0, (k_z : ℝ)]) '' V0_u, _) ≤ _
      generalize S_Z = S
      induction S using Finset.induction_on with
      | empty => simp
      | @insert a s ha ih =>
        rw [Finset.set_biUnion_insert, Finset.sum_insert ha]
        exact (lintegral_union_le _ _ _).trans (add_le_add_left ih _)
    calc (∫⁻ y in B_cov, ENNReal.ofReal ((G i ab y) ^ 2))
        ≤ ∑ k_z ∈ S_Z, ∫⁻ y in (fun y => y + !₂[0, (k_z : ℝ)]) '' V0_u,
            ENNReal.ofReal ((G i ab y) ^ 2) := hbiUnion
      _ = ∑ k_z ∈ S_Z, ∫⁻ y in V0_u, ENNReal.ofReal ((G i ab (y + !₂[0, (k_z : ℝ)])) ^ 2) := by
          refine Finset.sum_congr rfl fun k_z _ => ?_
          have hmp := measurePreserving_add_right volume !₂[0, (k_z : ℝ)]
          have hme := (Homeomorph.addRight !₂[0, (k_z : ℝ)]).measurableEmbedding
          rw [← hmp.setLIntegral_comp_preimage_emb hme (fun y => ENNReal.ofReal ((G i ab y) ^ 2)) _,
            Set.preimage_image_eq V0_u (add_left_injective _)]
  -- Because `c_cut + 1 < a_s`, every `k_z ∈ S_Z` satisfies `(· + !₂[0, k_z]) '' V0_u ⊆ endStrip c_cut`!
  have hbox_sub : ∀ k_z ∈ S_Z, (fun y => y + !₂[0, (k_z : ℝ)]) '' V0_u ⊆ endStrip c_cut := by
    rintro k_z hk_z _ ⟨y, hy, rfl⟩
    have hfl : a_s - 1 < (⌊a_s⌋ : ℝ) := Int.sub_one_lt_floor a_s
    have hle : (⌊a_s⌋ : ℝ) ≤ (k_z : ℝ) := Int.cast_le.mpr (Finset.mem_Icc.mp hk_z).1
    show c_cut < (y + !₂[0, (k_z : ℝ)]) 1
    have : (y + !₂[0, (k_z : ℝ)]) 1 = y 1 + (k_z : ℝ) := rfl
    rw [this]; linarith [hy.2.2.1]
  have hbox_le : ∀ k_z ∈ S_Z, ∀ i : Fin n,
      (∑ ab ∈ chartMultiIndices m,
        ∫⁻ y in V0_u, ENNReal.ofReal ((G i ab (y + !₂[0, (k_z : ℝ)])) ^ 2)) ≤
      (chartSobolevENorm V0_u m 2 (fun y => f (y + !₂[0, (k_z : ℝ)]) i)) ^ 2 := by
    intro k_z hk_z i
    have himg_open : IsOpen ((fun y => y + !₂[0, (k_z : ℝ)]) '' V0_u) :=
      (Homeomorph.addRight !₂[0, (k_z : ℝ)]).isOpenMap _ isOpen_V0_u
    have hF_eq : ∀ F, HasChartWeakJet V0_u m 2 (fun y => f (y + !₂[0, (k_z : ℝ)]) i) F →
        ∑ ab ∈ chartMultiIndices m,
          ∫⁻ y in V0_u, ENNReal.ofReal ((G i ab (y + !₂[0, (k_z : ℝ)])) ^ 2) ≤
        chartJetNormPow V0_u m 2 F := by
      intro F hF
      unfold chartJetNormPow
      refine Finset.sum_le_sum fun ab hab => ?_
      have hG_box := chartWeakDerivMulti_translate isOpen_V0_u !₂[0, (k_z : ℝ)] ab
        (word_restrict' himg_open (isOpen_endStrip' c_cut) (hbox_sub k_z hk_z) _ _ _ (hG i ab hab).1)
      have hae := word_unique' isOpen_V0_u _ hG_box (hF ab hab).1
      have h2 : (2 : ℝ≥0∞).toReal = 2 := by norm_num
      rw [h2]
      refine le_of_eq (lintegral_congr_ae (hae.mono fun y hy => ?_))
      dsimp only at hy ⊢
      change ENNReal.ofReal ((G i ab (y + !₂[0, (k_z : ℝ)])) ^ 2) = ‖F ab y‖ₑ ^ (2 : ℝ)
      rw [hy, Real.enorm_eq_ofReal_abs,
        ENNReal.ofReal_rpow_of_nonneg (abs_nonneg _) (by norm_num : (0 : ℝ) ≤ 2),
        Real.rpow_two, sq_abs]
    have hpow_le : (∑ ab ∈ chartMultiIndices m,
        ∫⁻ y in V0_u, ENNReal.ofReal ((G i ab (y + !₂[0, (k_z : ℝ)])) ^ 2)) ≤
        chartSobolevNormPow V0_u m 2 (fun y => f (y + !₂[0, (k_z : ℝ)]) i) := by
      unfold chartSobolevNormPow
      exact le_iInf fun F => le_iInf fun hF => hF_eq F hF
    unfold chartSobolevENorm
    rw [← ENNReal.rpow_natCast, ← ENNReal.rpow_mul]
    have h2 : (2 : ℝ≥0∞).toReal = 2 := by norm_num
    rw [h2]; norm_num
    exact hpow_le
  -- Note every `chartSobolevENorm V0_u m 2 (f (· + k_z) i)` is finite!
  have hbox_fin : ∀ k_z ∈ S_Z, ∀ i : Fin n,
      chartSobolevENorm V0_u m 2 (fun y => f (y + !₂[0, (k_z : ℝ)]) i) ≠ ⊤ := by
    intro k_z hk_z i
    have himg_open : IsOpen ((fun y => y + !₂[0, (k_z : ℝ)]) '' V0_u) :=
      (Homeomorph.addRight !₂[0, (k_z : ℝ)]).isOpenMap _ isOpen_V0_u
    have hjet : HasChartWeakJet V0_u m 2 (fun y => f (y + !₂[0, (k_z : ℝ)]) i)
        (fun ab y => G i ab (y + !₂[0, (k_z : ℝ)])) := fun ab hab => by
      have hG_box := chartWeakDerivMulti_translate isOpen_V0_u !₂[0, (k_z : ℝ)] ab
        (word_restrict' himg_open (isOpen_endStrip' c_cut) (hbox_sub k_z hk_z) _ _ _ (hG i ab hab).1)
      have hmp : MeasurePreserving (fun y : PlaneCoord => y + !₂[0, (k_z : ℝ)])
          (volume.restrict V0_u) (volume.restrict ((fun y => y + !₂[0, (k_z : ℝ)]) '' V0_u)) := by
        have := (measurePreserving_add_right volume !₂[0, (k_z : ℝ)]).restrict_preimage_emb
          (Homeomorph.addRight !₂[0, (k_z : ℝ)]).measurableEmbedding
          ((fun y : PlaneCoord => y + !₂[0, (k_z : ℝ)]) '' V0_u)
        rwa [Set.preimage_image_eq V0_u (add_left_injective _)] at this
      have hsub_per : (fun y => y + !₂[0, (k_z : ℝ)]) '' V0_u ⊆ endPeriod c_cut := by
        rintro _ ⟨y, hy, rfl⟩
        have h1 := hbox_sub k_z hk_z ⟨y, hy, rfl⟩
        exact ⟨by simp [hy.1.le], by simp [hy.2.1], le_of_lt h1⟩
      refine ⟨hG_box,
        ((hG i ab hab).2.2.mono_measure (Measure.restrict_mono (hbox_sub k_z hk_z) le_rfl)).comp_measurePreserving hmp, ?_⟩
      rw [eLpNorm_eq_lintegral_rpow_enorm (by norm_num) (by norm_num)]
      have h2 : (2 : ℝ≥0∞).toReal = 2 := by norm_num
      rw [h2]
      refine ENNReal.rpow_lt_top_of_nonneg (by norm_num) ?_
      have hlt : (∫⁻ y in V0_u, ENNReal.ofReal ((G i ab (y + !₂[0, (k_z : ℝ)])) ^ 2)) < ⊤ := by
        have heq : (∫⁻ y in V0_u, ENNReal.ofReal ((G i ab (y + !₂[0, (k_z : ℝ)])) ^ 2)) =
            ∫⁻ y in (fun y => y + !₂[0, (k_z : ℝ)]) '' V0_u, ENNReal.ofReal ((G i ab y) ^ 2) := by
          have hmp' := measurePreserving_add_right volume !₂[0, (k_z : ℝ)]
          have hme' := (Homeomorph.addRight !₂[0, (k_z : ℝ)]).measurableEmbedding
          rw [← hmp'.setLIntegral_comp_preimage_emb hme' (fun y => ENNReal.ofReal ((G i ab y) ^ 2)) _,
            Set.preimage_image_eq V0_u (add_left_injective _)]
        rw [heq]
        refine lt_of_le_of_lt ((lintegral_mono_set hsub_per).trans ?_) hfin
        have hterm : (∫⁻ y in endPeriod c_cut, ENNReal.ofReal ((G i ab y) ^ 2)) =
            ∫⁻ y in endPeriod c_cut, ENNReal.ofReal ((G i ab y) ^ 2 * Real.exp (2 * 0 * y 1)) := by
          simp only [mul_zero, zero_mul, Real.exp_zero, mul_one]
        rw [hterm]
        exact (Finset.single_le_sum (fun _ _ => zero_le _) hab).trans
          (Finset.single_le_sum
            (f := fun j : Fin n => ∑ ab ∈ chartMultiIndices m,
              ∫⁻ y in endPeriod c_cut, ENNReal.ofReal ((G j ab y) ^ 2 * Real.exp (2 * 0 * y 1)))
            (fun _ _ => zero_le _) (Finset.mem_univ i))
      have hrew : (∫⁻ y in V0_u, ‖G i ab (y + !₂[0, (k_z : ℝ)])‖ₑ ^ (2 : ℝ)) =
          ∫⁻ y in V0_u, ENNReal.ofReal ((G i ab (y + !₂[0, (k_z : ℝ)])) ^ 2) := by
        refine lintegral_congr fun y => ?_
        rw [Real.enorm_eq_ofReal_abs, ENNReal.ofReal_rpow_of_nonneg (abs_nonneg _) (by norm_num : (0 : ℝ) ≤ 2),
          Real.rpow_two, sq_abs]
      rw [hrew]; exact hlt.ne
    exact (chartSobolevENorm_lt_top' ⟨_, hjet⟩).ne
  -- Combine `hcov` and `hbox_le`
  have hsum_enn : (∑ i : Fin n, ∑ ab ∈ chartMultiIndices m,
      ∫⁻ y in endPeriod c_cut, ENNReal.ofReal ((G i ab y) ^ 2 * Real.exp (2 * 0 * y 1))) ≤
      ∑ k_z ∈ S_Z, ∑ i : Fin n,
        (chartSobolevENorm V0_u m 2 (fun y => f (y + !₂[0, (k_z : ℝ)]) i)) ^ 2 := by
    calc (∑ i : Fin n, ∑ ab ∈ chartMultiIndices m,
            ∫⁻ y in endPeriod c_cut, ENNReal.ofReal ((G i ab y) ^ 2 * Real.exp (2 * 0 * y 1)))
        ≤ ∑ i : Fin n, ∑ ab ∈ chartMultiIndices m,
            ∑ k_z ∈ S_Z, ∫⁻ y in V0_u, ENNReal.ofReal ((G i ab (y + !₂[0, (k_z : ℝ)])) ^ 2) :=
          Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun ab hab => hcov i ab hab
      _ = ∑ k_z ∈ S_Z, ∑ i : Fin n, ∑ ab ∈ chartMultiIndices m,
            ∫⁻ y in V0_u, ENNReal.ofReal ((G i ab (y + !₂[0, (k_z : ℝ)])) ^ 2) := by
          trans (∑ i : Fin n, ∑ k_z ∈ S_Z, ∑ ab ∈ chartMultiIndices m,
            ∫⁻ y in V0_u, ENNReal.ofReal ((G i ab (y + !₂[0, (k_z : ℝ)])) ^ 2))
          · exact Finset.sum_congr rfl fun i _ => Finset.sum_comm
          · exact Finset.sum_comm
      _ ≤ ∑ k_z ∈ S_Z, ∑ i : Fin n,
            (chartSobolevENorm V0_u m 2 (fun y => f (y + !₂[0, (k_z : ℝ)]) i)) ^ 2 :=
          Finset.sum_le_sum fun k_z hk_z => Finset.sum_le_sum fun i _ => hbox_le k_z hk_z i
  have hrhs_ne_top : (∑ k_z ∈ S_Z, ∑ i : Fin n,
      (chartSobolevENorm V0_u m 2 (fun y => f (y + !₂[0, (k_z : ℝ)]) i)) ^ 2) ≠ ⊤ :=
    ENNReal.sum_ne_top.2 fun k_z hk_z => ENNReal.sum_ne_top.2 fun i _ =>
      ENNReal.pow_ne_top (hbox_fin k_z hk_z i)
  calc (∑ i : Fin n, ∑ ab ∈ chartMultiIndices m,
          ∫⁻ y in endPeriod c_cut, ENNReal.ofReal ((G i ab y) ^ 2 * Real.exp (2 * 0 * y 1))).toReal
      ≤ (∑ k_z ∈ S_Z, ∑ i : Fin n,
          (chartSobolevENorm V0_u m 2 (fun y => f (y + !₂[0, (k_z : ℝ)]) i)) ^ 2).toReal :=
        ENNReal.toReal_mono hrhs_ne_top hsum_enn
    _ = ∑ k_z ∈ S_Z, ∑ i : Fin n,
          (chartSobolevENorm V0_u m 2 (fun y => f (y + !₂[0, (k_z : ℝ)]) i)).toReal ^ 2 := by
        rw [ENNReal.toReal_sum fun k_z hk_z => ENNReal.sum_ne_top.2 fun i _ =>
          ENNReal.pow_ne_top (hbox_fin k_z hk_z i)]
        refine Finset.sum_congr rfl fun k_z hk_z => ?_
        rw [ENNReal.toReal_sum fun i _ => ENNReal.pow_ne_top (hbox_fin k_z hk_z i)]
        refine Finset.sum_congr rfl fun i _ => ENNReal.toReal_pow _ _
    _ ≤ ∑ k_z ∈ S_Z,
          (∑ i : Fin n, (chartSobolevENorm V0_u m 2 (fun y => f (y + !₂[0, (k_z : ℝ)]) i)).toReal) ^ 2 := by
        refine Finset.sum_le_sum fun k_z _ => ?_
        have hsq : ∀ (s : Finset (Fin n)), (∑ i ∈ s,
            (chartSobolevENorm V0_u m 2 (fun y => f (y + !₂[0, (k_z : ℝ)]) i)).toReal ^ 2) ≤
            (∑ i ∈ s, (chartSobolevENorm V0_u m 2 (fun y => f (y + !₂[0, (k_z : ℝ)]) i)).toReal) ^ 2 := by
          intro s; induction s using Finset.induction_on with
          | empty => simp
          | insert hi ih =>
            rename_i j s
            rw [Finset.sum_insert hi, Finset.sum_insert hi, add_sq]
            have hnn1 : 0 ≤ (chartSobolevENorm V0_u m 2 (fun y => f (y + !₂[0, (k_z : ℝ)]) j)).toReal :=
              ENNReal.toReal_nonneg
            have hnn2 : 0 ≤ ∑ i ∈ s, (chartSobolevENorm V0_u m 2 (fun y => f (y + !₂[0, (k_z : ℝ)]) i)).toReal :=
              Finset.sum_nonneg fun _ _ => ENNReal.toReal_nonneg
            nlinarith
        exact hsq Finset.univ

/-- Helper: integrating a `1`-periodic nonnegative function over `U0_u + (0, k_z)` is at most `3`
times the integral over the band `(0, 1) × (k_z - 1/2, k_z + 3/2)` (in fact `2` times). -/
private theorem lintegral_U0_u_shift_le_band {g : PlaneCoord → ℝ≥0∞}
    (hg_per : Function.Periodic g (planeDir 0)) (k_z : ℤ) :
    (∫⁻ y in U0_u, g (y + !₂[0, (k_z : ℝ)])) ≤
      3 * ∫⁻ y in {y : PlaneCoord | 0 ≤ y 0 ∧ y 0 < 1 ∧ (k_z : ℝ) - 1 < y 1 ∧ y 1 < (k_z : ℝ) + 2},
        g y := by
  have hmp := measurePreserving_add_right volume !₂[0, (k_z : ℝ)]
  have hme := (Homeomorph.addRight !₂[0, (k_z : ℝ)]).measurableEmbedding
  have h1 : (∫⁻ y in U0_u, g (y + !₂[0, (k_z : ℝ)])) =
      ∫⁻ y in (fun y => y + !₂[0, (k_z : ℝ)]) '' U0_u, g y := by
    rw [← hmp.setLIntegral_comp_preimage_emb hme g _, Set.preimage_image_eq U0_u (add_left_injective _)]
  rw [h1]
  let B : Set PlaneCoord :=
    {y : PlaneCoord | 0 ≤ y 0 ∧ y 0 < 1 ∧ (k_z : ℝ) - 1 < y 1 ∧ y 1 < (k_z : ℝ) + 2}
  let B_m1 : Set PlaneCoord := (fun y => y + (-planeDir 0)) '' B
  let B_p1 : Set PlaneCoord := (fun y => y + planeDir 0) '' B
  have hsub : (fun y => y + !₂[0, (k_z : ℝ)]) '' U0_u ⊆ B_m1 ∪ (B ∪ B_p1) := by
    rintro _ ⟨y, hy, rfl⟩
    have hy0 : (y + !₂[0, (k_z : ℝ)]) 0 = y 0 := by simp
    have hy1 : (y + !₂[0, (k_z : ℝ)]) 1 = y 1 + (k_z : ℝ) := rfl
    have hy1_lo : (k_z : ℝ) - 1 < y 1 + (k_z : ℝ) := by linarith [hy.2.2.1]
    have hy1_hi : y 1 + (k_z : ℝ) < (k_z : ℝ) + 2 := by linarith [hy.2.2.2]
    by_cases hlt0 : y 0 < 0
    · left
      refine ⟨(y + !₂[0, (k_z : ℝ)]) + planeDir 0, ?_, by abel⟩
      refine ⟨?_, ?_, ?_, ?_⟩
      · simp [planeDir]; linarith [hy.1]
      · simp [planeDir]; linarith
      · simp [planeDir, hy1]; exact hy1_lo
      · simp [planeDir, hy1]; exact hy1_hi
    · by_cases hlt1 : y 0 < 1
      · right; left
        exact ⟨by dsimp only; rw [hy0]; exact not_lt.1 hlt0,
          by dsimp only; rw [hy0]; exact hlt1,
          by dsimp only; rw [hy1]; exact hy1_lo,
          by dsimp only; rw [hy1]; exact hy1_hi⟩
      · right; right
        refine ⟨(y + !₂[0, (k_z : ℝ)]) - planeDir 0, ?_, by abel⟩
        refine ⟨?_, ?_, ?_, ?_⟩
        · simp [planeDir]; linarith [not_lt.1 hlt1]
        · simp [planeDir]; linarith [hy.2.1]
        · simp [planeDir, hy1]; exact hy1_lo
        · simp [planeDir, hy1]; exact hy1_hi
  have hm1 : (∫⁻ y in B_m1, g y) = ∫⁻ y in B, g y := by
    have hmp0 := measurePreserving_add_right volume (-planeDir 0)
    have hme0 := (Homeomorph.addRight (-planeDir 0)).measurableEmbedding
    rw [← hmp0.setLIntegral_comp_preimage_emb hme0 g _, Set.preimage_image_eq B (add_left_injective _)]
    refine lintegral_congr fun y => ?_
    have := hg_per (y + (-planeDir 0))
    simpa [add_assoc] using this.symm
  have hp1 : (∫⁻ y in B_p1, g y) = ∫⁻ y in B, g y := by
    have hmp0 := measurePreserving_add_right volume (planeDir 0)
    have hme0 := (Homeomorph.addRight (planeDir 0)).measurableEmbedding
    rw [← hmp0.setLIntegral_comp_preimage_emb hme0 g _, Set.preimage_image_eq B (add_left_injective _)]
    exact lintegral_congr fun y => hg_per y
  calc (∫⁻ y in (fun y => y + !₂[0, (k_z : ℝ)]) '' U0_u, g y)
      ≤ ∫⁻ y in B_m1 ∪ (B ∪ B_p1), g y := lintegral_mono_set hsub
    _ ≤ (∫⁻ y in B_m1, g y) + ((∫⁻ y in B, g y) + ∫⁻ y in B_p1, g y) :=
        (lintegral_union_le _ _ _).trans (add_le_add_left (lintegral_union_le _ _ _) _)
    _ = 3 * ∫⁻ y in B, g y := by rw [hm1, hp1]; ring

/-- Exponential decay of unit-box `W^{m,2}(U0_u)` norm for a `δ`-weighted tail `h` (`0 ≤ δ`). -/
theorem unitBox_enorm_le_exp_floerTailNorm {n m : ℕ} {δ c_cut : ℝ} (hδ : 0 ≤ δ)
    {h : PlaneCoord → Fin n → ℝ} (hh : IsFloerTail m δ c_cut h)
    (k_z : ℤ) (hk_z : c_cut + 1 ≤ (k_z : ℝ)) :
    (∀ i : Fin n, IsChartSobolev U0_u m 2 (fun y => h (y + !₂[0, (k_z : ℝ)]) i)) ∧
    (∑ i : Fin n, chartSobolevENorm U0_u m 2 (fun y => h (y + !₂[0, (k_z : ℝ)]) i)) ≤
      ENNReal.ofReal (Real.sqrt 3 * (n : ℝ) * Real.exp (-δ * ((k_z : ℝ) - 1)) *
        floerTailNorm m δ c_cut h) := by
  obtain ⟨G, hG, hfin⟩ := hh
  have hU_sub : (fun y => y + !₂[0, (k_z : ℝ)]) '' U0_u ⊆ endStrip c_cut := by
    rintro _ ⟨y, hy, rfl⟩
    show c_cut < (y + !₂[0, (k_z : ℝ)]) 1
    have : (y + !₂[0, (k_z : ℝ)]) 1 = y 1 + (k_z : ℝ) := rfl
    rw [this]; linarith [hy.2.2.1]
  have hU_open : IsOpen ((fun y => y + !₂[0, (k_z : ℝ)]) '' U0_u) :=
    (Homeomorph.addRight !₂[0, (k_z : ℝ)]).isOpenMap _ isOpen_U0_u
  have hB_sub : {y : PlaneCoord | 0 ≤ y 0 ∧ y 0 < 1 ∧ (k_z : ℝ) - 1 < y 1 ∧ y 1 < (k_z : ℝ) + 2} ⊆
      endPeriod c_cut := fun y hy => ⟨hy.1, hy.2.1, by linarith [hy.2.2.1]⟩
  have hcoord_pow : ∀ i : Fin n,
      (∑ ab ∈ chartMultiIndices m,
        ∫⁻ y in U0_u, ENNReal.ofReal ((G i ab (y + !₂[0, (k_z : ℝ)])) ^ 2)) ≤
      ENNReal.ofReal (3 * Real.exp (-(2 * δ * ((k_z : ℝ) - 1)))) *
        (Seminorm.jetQ m δ c_cut G) ^ 2 := by
    intro i
    have hterm : ∀ ab ∈ chartMultiIndices m,
        (∫⁻ y in U0_u, ENNReal.ofReal ((G i ab (y + !₂[0, (k_z : ℝ)])) ^ 2)) ≤
        ENNReal.ofReal (3 * Real.exp (-(2 * δ * ((k_z : ℝ) - 1)))) *
          ∫⁻ y in endPeriod c_cut, ENNReal.ofReal ((G i ab y) ^ 2 * Real.exp (2 * δ * y 1)) := by
      intro ab hab
      have hper_g : Function.Periodic (fun y => ENNReal.ofReal ((G i ab y) ^ 2)) (planeDir 0) :=
        fun y => by simp only [(hG i ab hab).2.1 y]
      have h1 := lintegral_U0_u_shift_le_band hper_g k_z
      refine h1.trans ?_
      rw [ENNReal.ofReal_mul (by norm_num), mul_assoc]
      have h3 : (3 : ℝ≥0∞) = ENNReal.ofReal 3 := by norm_num
      rw [← h3]
      refine mul_le_mul_left' ?_ 3
      rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
      refine (lintegral_mono_ae ?_).trans (lintegral_mono_set hB_sub)
      have hB_meas : MeasurableSet
          {y : PlaneCoord | 0 ≤ y 0 ∧ y 0 < 1 ∧ (k_z : ℝ) - 1 < y 1 ∧ y 1 < (k_z : ℝ) + 2} :=
        (isClosed_le continuous_const (EuclideanSpace.proj (0 : Fin 2)).continuous).measurableSet.inter
          ((isOpen_lt (EuclideanSpace.proj (0 : Fin 2)).continuous continuous_const).measurableSet.inter
            ((isOpen_lt continuous_const (EuclideanSpace.proj (1 : Fin 2)).continuous).measurableSet.inter
              (isOpen_lt (EuclideanSpace.proj (1 : Fin 2)).continuous continuous_const).measurableSet))
      filter_upwards [ae_restrict_mem hB_meas] with y hy
      rw [← ENNReal.ofReal_mul (Real.exp_pos _).le]
      refine ENNReal.ofReal_le_ofReal ?_
      have hexp : 1 ≤ Real.exp (-(2 * δ * ((k_z : ℝ) - 1))) * Real.exp (2 * δ * y 1) := by
        rw [← Real.exp_add]
        exact Real.one_le_exp (by nlinarith [hy.2.2.1])
      nlinarith [sq_nonneg (G i ab y)]
    calc (∑ ab ∈ chartMultiIndices m,
            ∫⁻ y in U0_u, ENNReal.ofReal ((G i ab (y + !₂[0, (k_z : ℝ)])) ^ 2))
        ≤ ∑ ab ∈ chartMultiIndices m,
            ENNReal.ofReal (3 * Real.exp (-(2 * δ * ((k_z : ℝ) - 1)))) *
              ∫⁻ y in endPeriod c_cut, ENNReal.ofReal ((G i ab y) ^ 2 * Real.exp (2 * δ * y 1)) :=
          Finset.sum_le_sum hterm
      _ = ENNReal.ofReal (3 * Real.exp (-(2 * δ * ((k_z : ℝ) - 1)))) *
            ∑ ab ∈ chartMultiIndices m,
              ∫⁻ y in endPeriod c_cut, ENNReal.ofReal ((G i ab y) ^ 2 * Real.exp (2 * δ * y 1)) := by
          rw [← Finset.mul_sum]
      _ ≤ ENNReal.ofReal (3 * Real.exp (-(2 * δ * ((k_z : ℝ) - 1)))) *
            (Seminorm.jetQ m δ c_cut G) ^ 2 := by
          refine mul_le_mul_left' ?_ _
          rw [← Seminorm.floerTailJetPow_eq hG]
          exact Finset.single_le_sum
            (f := fun j : Fin n => ∑ ab ∈ chartMultiIndices m,
              ∫⁻ y in endPeriod c_cut, ENNReal.ofReal ((G j ab y) ^ 2 * Real.exp (2 * δ * y 1)))
            (fun _ _ => zero_le _) (Finset.mem_univ i)
  have hQ_ne_top : Seminorm.jetQ m δ c_cut G ≠ ⊤ := by
    rw [Seminorm.floerTailJetPow_eq hG] at hfin
    exact fun h => by rw [h, ENNReal.top_pow (by norm_num)] at hfin; exact lt_irrefl ⊤ hfin
  have hsob : ∀ i : Fin n, IsChartSobolev U0_u m 2 (fun y => h (y + !₂[0, (k_z : ℝ)]) i) ∧
      chartSobolevENorm U0_u m 2 (fun y => h (y + !₂[0, (k_z : ℝ)]) i) ≤
        ENNReal.ofReal (Real.sqrt 3 * Real.exp (-δ * ((k_z : ℝ) - 1))) * Seminorm.jetQ m δ c_cut G := by
    intro i
    have hjet : HasChartWeakJet U0_u m 2 (fun y => h (y + !₂[0, (k_z : ℝ)]) i)
        (fun ab y => G i ab (y + !₂[0, (k_z : ℝ)])) := fun ab hab => by
      have hG_box := chartWeakDerivMulti_translate isOpen_U0_u !₂[0, (k_z : ℝ)] ab
        (word_restrict' hU_open (isOpen_endStrip' c_cut) hU_sub _ _ _ (hG i ab hab).1)
      have hmp : MeasurePreserving (fun y : PlaneCoord => y + !₂[0, (k_z : ℝ)])
          (volume.restrict U0_u) (volume.restrict ((fun y => y + !₂[0, (k_z : ℝ)]) '' U0_u)) := by
        have := (measurePreserving_add_right volume !₂[0, (k_z : ℝ)]).restrict_preimage_emb
          (Homeomorph.addRight !₂[0, (k_z : ℝ)]).measurableEmbedding
          ((fun y => y + !₂[0, (k_z : ℝ)]) '' U0_u)
        rwa [Set.preimage_image_eq U0_u (add_left_injective _)] at this
      refine ⟨hG_box,
        ((hG i ab hab).2.2.mono_measure (Measure.restrict_mono hU_sub le_rfl)).comp_measurePreserving hmp, ?_⟩
      rw [eLpNorm_eq_lintegral_rpow_enorm (by norm_num) (by norm_num)]
      have h2 : (2 : ℝ≥0∞).toReal = 2 := by norm_num
      rw [h2]
      refine ENNReal.rpow_lt_top_of_nonneg (by norm_num) ?_
      have hrew : (∫⁻ y in U0_u, ‖G i ab (y + !₂[0, (k_z : ℝ)])‖ₑ ^ (2 : ℝ)) =
          ∫⁻ y in U0_u, ENNReal.ofReal ((G i ab (y + !₂[0, (k_z : ℝ)])) ^ 2) := by
        refine lintegral_congr fun y => ?_
        rw [Real.enorm_eq_ofReal_abs, ENNReal.ofReal_rpow_of_nonneg (abs_nonneg _) (by norm_num : (0 : ℝ) ≤ 2),
          Real.rpow_two, sq_abs]
      rw [hrew]
      exact (lt_of_le_of_lt ((Finset.single_le_sum (fun _ _ => zero_le _) hab).trans (hcoord_pow i))
        (ENNReal.mul_lt_top ENNReal.ofReal_lt_top (ENNReal.pow_lt_top hQ_ne_top.lt_top 2))).ne
    refine ⟨⟨_, hjet⟩, ?_⟩
    have hpow_le : chartSobolevNormPow U0_u m 2 (fun y => h (y + !₂[0, (k_z : ℝ)]) i) ≤
        ENNReal.ofReal (3 * Real.exp (-(2 * δ * ((k_z : ℝ) - 1)))) * (Seminorm.jetQ m δ c_cut G) ^ 2 := by
      unfold chartSobolevNormPow
      refine (iInf_le_of_le (fun ab y => G i ab (y + !₂[0, (k_z : ℝ)])) (iInf_le _ hjet)).trans ?_
      unfold chartJetNormPow
      have hrew : ∀ ab ∈ chartMultiIndices m,
          (∫⁻ x in U0_u, ((‖(fun ab y => G i ab (y + !₂[0, (k_z : ℝ)])) ab x‖₊ : ℝ≥0∞) ^ (2 : ℝ≥0∞).toReal)) =
          ∫⁻ y in U0_u, ENNReal.ofReal ((G i ab (y + !₂[0, (k_z : ℝ)])) ^ 2) := fun ab _ => by
        have h2 : (2 : ℝ≥0∞).toReal = 2 := by norm_num
        dsimp only
        rw [h2]
        refine lintegral_congr fun y => ?_
        change ‖G i ab (y + !₂[0, (k_z : ℝ)])‖ₑ ^ (2 : ℝ) = _
        rw [Real.enorm_eq_ofReal_abs,
          ENNReal.ofReal_rpow_of_nonneg (abs_nonneg _) (by norm_num : (0 : ℝ) ≤ 2),
          Real.rpow_two, sq_abs]
      rw [Finset.sum_congr rfl hrew]
      exact hcoord_pow i
    unfold chartSobolevENorm
    have h2 : (2 : ℝ≥0∞).toReal = 2 := by norm_num
    rw [h2]
    have hr := ENNReal.rpow_le_rpow hpow_le (by norm_num : (0 : ℝ) ≤ 1 / 2)
    rw [ENNReal.mul_rpow_of_nonneg _ _ (by norm_num), ← ENNReal.rpow_natCast, ← ENNReal.rpow_mul] at hr
    norm_num at hr
    have hsq : ENNReal.ofReal (3 * Real.exp (-(2 * δ * ((k_z : ℝ) - 1)))) ^ (1 / 2 : ℝ) =
        ENNReal.ofReal (Real.sqrt 3 * Real.exp (-δ * ((k_z : ℝ) - 1))) := by
      rw [ENNReal.ofReal_rpow_of_nonneg (mul_nonneg (by norm_num) (Real.exp_pos _).le) (by norm_num)]
      congr 1
      rw [← Real.sqrt_eq_rpow, Real.sqrt_mul (by norm_num), ← Real.exp_half]
      congr 2; ring
    rwa [hsq] at hr
  refine ⟨fun i => (hsob i).1, ?_⟩
  rw [Seminorm.floerTailNorm_eq hG]
  calc (∑ i : Fin n, chartSobolevENorm U0_u m 2 (fun y => h (y + !₂[0, (k_z : ℝ)]) i))
      ≤ ∑ _i : Fin n, ENNReal.ofReal (Real.sqrt 3 * Real.exp (-δ * ((k_z : ℝ) - 1))) *
          Seminorm.jetQ m δ c_cut G := Finset.sum_le_sum fun i _ => (hsob i).2
    _ = (n : ℝ≥0∞) * (ENNReal.ofReal (Real.sqrt 3 * Real.exp (-δ * ((k_z : ℝ) - 1))) *
          Seminorm.jetQ m δ c_cut G) := by simp
    _ = ENNReal.ofReal (Real.sqrt 3 * (n : ℝ) * Real.exp (-δ * ((k_z : ℝ) - 1)) *
          (Seminorm.jetQ m δ c_cut G).toReal) := by
        rw [← ENNReal.ofReal_toReal hQ_ne_top, ENNReal.toReal_ofReal ENNReal.toReal_nonneg,
          ← ENNReal.ofReal_natCast n,
          ← ENNReal.ofReal_mul (mul_nonneg (Real.sqrt_nonneg _) (Real.exp_pos _).le),
          ← ENNReal.ofReal_mul (Nat.cast_nonneg n)]
        congr 1; ring

/-- Overlap bound: for a `0`-weighted tail `g` and any finite set `S_Z : Finset ℤ` with
`∀ k_z ∈ S_Z, c_cut + 1 ≤ k_z`, the sum of squared `W^{m,2}(U0_u)` norms over `S_Z` is at most
`9 * n * (floerTailNorm m 0 c_cut g) ^ 2`. -/
theorem unitBox_sum_le_floerTailNorm_zero {n m : ℕ} {c_cut : ℝ}
    {g : PlaneCoord → Fin n → ℝ} (hg : IsFloerTail m 0 c_cut g)
    (S_Z : Finset ℤ) (hS : ∀ k_z ∈ S_Z, c_cut + 1 ≤ (k_z : ℝ)) :
    (∑ k_z ∈ S_Z,
      (∑ i : Fin n, (chartSobolevENorm U0_u m 2 (fun y => g (y + !₂[0, (k_z : ℝ)]) i)).toReal) ^ 2) ≤
      9 * (n : ℝ) * (floerTailNorm m 0 c_cut g) ^ 2 := by
  obtain ⟨G, hG, hfin⟩ := hg
  rw [Seminorm.floerTailNorm_eq hG]
  have hQ_ne_top : Seminorm.jetQ m 0 c_cut G ≠ ⊤ := by
    rw [Seminorm.floerTailJetPow_eq hG] at hfin
    exact fun h => by rw [h, ENNReal.top_pow (by norm_num)] at hfin; exact lt_irrefl ⊤ hfin
  have hbox_i : ∀ k_z ∈ S_Z, ∀ i : Fin n,
      (chartSobolevENorm U0_u m 2 (fun y => g (y + !₂[0, (k_z : ℝ)]) i)) ^ 2 ≤
      3 * ∑ ab ∈ chartMultiIndices m,
        ∫⁻ y in {y : PlaneCoord | 0 ≤ y 0 ∧ y 0 < 1 ∧ (k_z : ℝ) - 1 < y 1 ∧ y 1 < (k_z : ℝ) + 2},
          ENNReal.ofReal ((G i ab y) ^ 2) := by
    intro k_z hk_z i
    have hU_sub : (fun y => y + !₂[0, (k_z : ℝ)]) '' U0_u ⊆ endStrip c_cut := by
      rintro _ ⟨y, hy, rfl⟩
      show c_cut < (y + !₂[0, (k_z : ℝ)]) 1
      have : (y + !₂[0, (k_z : ℝ)]) 1 = y 1 + (k_z : ℝ) := rfl
      rw [this]; linarith [hy.2.2.1, hS k_z hk_z]
    have hU_open : IsOpen ((fun y => y + !₂[0, (k_z : ℝ)]) '' U0_u) :=
      (Homeomorph.addRight !₂[0, (k_z : ℝ)]).isOpenMap _ isOpen_U0_u
    have hB_sub : {y : PlaneCoord | 0 ≤ y 0 ∧ y 0 < 1 ∧ (k_z : ℝ) - 1 < y 1 ∧ y 1 < (k_z : ℝ) + 2} ⊆
        endPeriod c_cut := fun y hy => ⟨hy.1, hy.2.1, by linarith [hy.2.2.1, hS k_z hk_z]⟩
    have hjet : HasChartWeakJet U0_u m 2 (fun y => g (y + !₂[0, (k_z : ℝ)]) i)
        (fun ab y => G i ab (y + !₂[0, (k_z : ℝ)])) := fun ab hab => by
      have hG_box := chartWeakDerivMulti_translate isOpen_U0_u !₂[0, (k_z : ℝ)] ab
        (word_restrict' hU_open (isOpen_endStrip' c_cut) hU_sub _ _ _ (hG i ab hab).1)
      have hmp : MeasurePreserving (fun y : PlaneCoord => y + !₂[0, (k_z : ℝ)])
          (volume.restrict U0_u) (volume.restrict ((fun y => y + !₂[0, (k_z : ℝ)]) '' U0_u)) := by
        have := (measurePreserving_add_right volume !₂[0, (k_z : ℝ)]).restrict_preimage_emb
          (Homeomorph.addRight !₂[0, (k_z : ℝ)]).measurableEmbedding
          ((fun y => y + !₂[0, (k_z : ℝ)]) '' U0_u)
        rwa [Set.preimage_image_eq U0_u (add_left_injective _)] at this
      refine ⟨hG_box,
        ((hG i ab hab).2.2.mono_measure (Measure.restrict_mono hU_sub le_rfl)).comp_measurePreserving hmp, ?_⟩
      rw [eLpNorm_eq_lintegral_rpow_enorm (by norm_num) (by norm_num)]
      have h2 : (2 : ℝ≥0∞).toReal = 2 := by norm_num
      rw [h2]
      refine ENNReal.rpow_lt_top_of_nonneg (by norm_num) ?_
      have hrew : (∫⁻ y in U0_u, ‖G i ab (y + !₂[0, (k_z : ℝ)])‖ₑ ^ (2 : ℝ)) =
          ∫⁻ y in U0_u, ENNReal.ofReal ((G i ab (y + !₂[0, (k_z : ℝ)])) ^ 2) := by
        refine lintegral_congr fun y => ?_
        rw [Real.enorm_eq_ofReal_abs, ENNReal.ofReal_rpow_of_nonneg (abs_nonneg _) (by norm_num : (0 : ℝ) ≤ 2),
          Real.rpow_two, sq_abs]
      rw [hrew]
      have hper_g : Function.Periodic (fun y => ENNReal.ofReal ((G i ab y) ^ 2)) (planeDir 0) :=
        fun y => by simp only [(hG i ab hab).2.1 y]
      have hlt : (∫⁻ y in endPeriod c_cut, ENNReal.ofReal ((G i ab y) ^ 2)) < ⊤ := by
        have : (∫⁻ y in endPeriod c_cut, ENNReal.ofReal ((G i ab y) ^ 2)) =
            ∫⁻ y in endPeriod c_cut, ENNReal.ofReal ((G i ab y) ^ 2 * Real.exp (2 * 0 * y 1)) := by
          simp only [mul_zero, zero_mul, Real.exp_zero, mul_one]
        rw [this]
        exact lt_of_le_of_lt ((Finset.single_le_sum (fun _ _ => zero_le _) hab).trans
          (Finset.single_le_sum
            (f := fun j : Fin n => ∑ ab ∈ chartMultiIndices m,
              ∫⁻ y in endPeriod c_cut, ENNReal.ofReal ((G j ab y) ^ 2 * Real.exp (2 * 0 * y 1)))
            (fun _ _ => zero_le _) (Finset.mem_univ i))) hfin
      exact (lt_of_le_of_lt ((lintegral_U0_u_shift_le_band hper_g k_z).trans
        (mul_le_mul_left' (lintegral_mono_set hB_sub) 3))
        (ENNReal.mul_lt_top (by norm_num) hlt)).ne
    unfold chartSobolevENorm
    rw [← ENNReal.rpow_natCast, ← ENNReal.rpow_mul]
    have h2 : (2 : ℝ≥0∞).toReal = 2 := by norm_num
    rw [h2]; norm_num
    unfold chartSobolevNormPow
    refine (iInf_le_of_le (fun ab y => G i ab (y + !₂[0, (k_z : ℝ)])) (iInf_le _ hjet)).trans ?_
    unfold chartJetNormPow
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun ab hab => ?_
    dsimp only
    rw [h2]
    have hrew : (∫⁻ y in U0_u, ((‖G i ab (y + !₂[0, (k_z : ℝ)])‖₊ : ℝ≥0∞) ^ (2 : ℝ))) =
        ∫⁻ y in U0_u, ENNReal.ofReal ((G i ab (y + !₂[0, (k_z : ℝ)])) ^ 2) := by
      refine lintegral_congr fun y => ?_
      change ‖G i ab (y + !₂[0, (k_z : ℝ)])‖ₑ ^ (2 : ℝ) = _
      rw [Real.enorm_eq_ofReal_abs, ENNReal.ofReal_rpow_of_nonneg (abs_nonneg _) (by norm_num : (0 : ℝ) ≤ 2),
        Real.rpow_two, sq_abs]
    rw [hrew]
    exact lintegral_U0_u_shift_le_band (fun y => by simp only [(hG i ab hab).2.1 y]) k_z
  -- Overlap: each point `y` lies in at most `3` bands `(k_z - 1, k_z + 2)` (`k_z ∈ ℤ`)!
  have hoverlap : ∀ i : Fin n, ∀ ab ∈ chartMultiIndices m,
      (∑ k_z ∈ S_Z,
        ∫⁻ y in {y : PlaneCoord | 0 ≤ y 0 ∧ y 0 < 1 ∧ (k_z : ℝ) - 1 < y 1 ∧ y 1 < (k_z : ℝ) + 2},
          ENNReal.ofReal ((G i ab y) ^ 2)) ≤
      3 * ∫⁻ y in endPeriod c_cut, ENNReal.ofReal ((G i ab y) ^ 2 * Real.exp (2 * 0 * y 1)) := by
    intro i ab hab
    have hind : ∀ k_z ∈ S_Z,
        (∫⁻ y in {y : PlaneCoord | 0 ≤ y 0 ∧ y 0 < 1 ∧ (k_z : ℝ) - 1 < y 1 ∧ y 1 < (k_z : ℝ) + 2},
          ENNReal.ofReal ((G i ab y) ^ 2)) =
        ∫⁻ y in endPeriod c_cut,
          ({y : PlaneCoord | (k_z : ℝ) - 1 < y 1 ∧ y 1 < (k_z : ℝ) + 2}).indicator
            (fun y => ENNReal.ofReal ((G i ab y) ^ 2)) y := fun k_z hk_z => by
      have hm_band : MeasurableSet {y : PlaneCoord | (k_z : ℝ) - 1 < y 1 ∧ y 1 < (k_z : ℝ) + 2} :=
        ((isOpen_lt continuous_const (EuclideanSpace.proj (1 : Fin 2)).continuous).inter
          (isOpen_lt (EuclideanSpace.proj (1 : Fin 2)).continuous continuous_const)).measurableSet
      rw [lintegral_indicator hm_band, Measure.restrict_restrict hm_band]
      congr 1; congr 1; ext y; simp only [Set.mem_inter_iff, Set.mem_setOf_eq, endPeriod]
      constructor
      · rintro ⟨h1, h2, h3, h4⟩; exact ⟨⟨h3, h4⟩, h1, h2, by linarith [hS k_z hk_z]⟩
      · rintro ⟨⟨h1, h2⟩, h3, h4, _⟩; exact ⟨h3, h4, h1, h2⟩
    rw [Finset.sum_congr rfl hind, ← lintegral_finset_sum' _ fun k_z hk_z => ?_]
    swap
    · have hm_band : MeasurableSet {y : PlaneCoord | (k_z : ℝ) - 1 < y 1 ∧ y 1 < (k_z : ℝ) + 2} :=
        ((isOpen_lt continuous_const (EuclideanSpace.proj (1 : Fin 2)).continuous).inter
          (isOpen_lt (EuclideanSpace.proj (1 : Fin 2)).continuous continuous_const)).measurableSet
      exact ((((hG i ab hab).2.2.mono_measure (Seminorm.restrict_endPeriod_le c_cut)).aemeasurable.pow_const 2).ennreal_ofReal).indicator hm_band
    rw [← lintegral_const_mul' 3 _ (by norm_num)]
    refine lintegral_mono fun y => ?_
    simp only [mul_zero, zero_mul, Real.exp_zero, mul_one]
    have hcard : (S_Z.filter fun k_z : ℤ => (k_z : ℝ) - 1 < y 1 ∧ y 1 < (k_z : ℝ) + 2).card ≤ 3 := by
      have hsub : (S_Z.filter fun k_z : ℤ => (k_z : ℝ) - 1 < y 1 ∧ y 1 < (k_z : ℝ) + 2) ⊆
          Finset.Icc (⌊y 1⌋ - 1) (⌊y 1⌋ + 1) := by
        intro k_z hk_z
        have h := (Finset.mem_filter.mp hk_z).2
        have hfl1 : (⌊y 1⌋ : ℝ) ≤ y 1 := Int.floor_le (y 1)
        have hfl2 : y 1 < (⌊y 1⌋ : ℝ) + 1 := Int.lt_floor_add_one (y 1)
        refine Finset.mem_Icc.mpr ⟨?_, ?_⟩
        · have : ((⌊y 1⌋ - 1 : ℤ) : ℝ) < (k_z : ℝ) + 1 := by push_cast; linarith
          exact_mod_cast (show (⌊y 1⌋ - 1 : ℤ) ≤ k_z by
            have : (⌊y 1⌋ - 2 : ℤ) < k_z := by
              rw [← Int.cast_lt (R := ℝ)]; push_cast; linarith
            omega)
        · have : (k_z : ℝ) < ((⌊y 1⌋ + 2 : ℤ) : ℝ) := by push_cast; linarith
          exact_mod_cast (show k_z ≤ ⌊y 1⌋ + 1 by
            have : k_z < (⌊y 1⌋ + 2 : ℤ) := by
              rw [← Int.cast_lt (R := ℝ)]; push_cast; linarith
            omega)
      calc (S_Z.filter fun k_z : ℤ => (k_z : ℝ) - 1 < y 1 ∧ y 1 < (k_z : ℝ) + 2).card
          ≤ (Finset.Icc (⌊y 1⌋ - 1) (⌊y 1⌋ + 1)).card := Finset.card_le_card hsub
        _ = 3 := by rw [Int.card_Icc]; omega
    have hsum_ind : (∑ k_z ∈ S_Z,
        ({z : PlaneCoord | (k_z : ℝ) - 1 < z 1 ∧ z 1 < (k_z : ℝ) + 2}).indicator
          (fun z => ENNReal.ofReal ((G i ab z) ^ 2)) y) =
        ((S_Z.filter fun k_z : ℤ => (k_z : ℝ) - 1 < y 1 ∧ y 1 < (k_z : ℝ) + 2).card : ℝ≥0∞) *
          ENNReal.ofReal ((G i ab y) ^ 2) := by
      rw [← Finset.sum_filter_add_sum_filter_not S_Z (fun k_z : ℤ => (k_z : ℝ) - 1 < y 1 ∧ y 1 < (k_z : ℝ) + 2)]
      have h0 : (∑ k_z ∈ S_Z.filter (fun k_z : ℤ => ¬((k_z : ℝ) - 1 < y 1 ∧ y 1 < (k_z : ℝ) + 2)),
          ({z : PlaneCoord | (k_z : ℝ) - 1 < z 1 ∧ z 1 < (k_z : ℝ) + 2}).indicator
            (fun z => ENNReal.ofReal ((G i ab z) ^ 2)) y) = 0 :=
        Finset.sum_eq_zero fun k_z hk_z =>
          Set.indicator_of_not_mem (show y ∉ {z : PlaneCoord | (k_z : ℝ) - 1 < z 1 ∧ z 1 < (k_z : ℝ) + 2}
            from (Finset.mem_filter.mp hk_z).2) _
      have h1 : (∑ k_z ∈ S_Z.filter (fun k_z : ℤ => (k_z : ℝ) - 1 < y 1 ∧ y 1 < (k_z : ℝ) + 2),
          ({z : PlaneCoord | (k_z : ℝ) - 1 < z 1 ∧ z 1 < (k_z : ℝ) + 2}).indicator
            (fun z => ENNReal.ofReal ((G i ab z) ^ 2)) y) =
          ∑ _k_z ∈ S_Z.filter (fun k_z : ℤ => (k_z : ℝ) - 1 < y 1 ∧ y 1 < (k_z : ℝ) + 2),
            ENNReal.ofReal ((G i ab y) ^ 2) :=
        Finset.sum_congr rfl fun k_z hk_z =>
          Set.indicator_of_mem (show y ∈ {z : PlaneCoord | (k_z : ℝ) - 1 < z 1 ∧ z 1 < (k_z : ℝ) + 2}
            from (Finset.mem_filter.mp hk_z).2) _
      rw [h0, add_zero, h1, Finset.sum_const, nsmul_eq_mul]
    rw [hsum_ind]
    exact mul_le_mul_right' (by exact_mod_cast hcard) _
  -- Sum over `k_z ∈ S_Z` and `i : Fin n` using Cauchy-Schwarz `(∑ i : Fin n, a i)^2 ≤ n * ∑ i, (a i)^2`
  have hsum_enn : (∑ k_z ∈ S_Z, ∑ i : Fin n,
      (chartSobolevENorm U0_u m 2 (fun y => g (y + !₂[0, (k_z : ℝ)]) i)) ^ 2) ≤
      9 * (Seminorm.jetQ m 0 c_cut G) ^ 2 := by
    calc (∑ k_z ∈ S_Z, ∑ i : Fin n,
            (chartSobolevENorm U0_u m 2 (fun y => g (y + !₂[0, (k_z : ℝ)]) i)) ^ 2)
        ≤ ∑ k_z ∈ S_Z, ∑ i : Fin n,
            3 * ∑ ab ∈ chartMultiIndices m,
              ∫⁻ y in {y : PlaneCoord | 0 ≤ y 0 ∧ y 0 < 1 ∧ (k_z : ℝ) - 1 < y 1 ∧ y 1 < (k_z : ℝ) + 2},
                ENNReal.ofReal ((G i ab y) ^ 2) :=
          Finset.sum_le_sum fun k_z hk_z => Finset.sum_le_sum fun i _ => hbox_i k_z hk_z i
      _ = 3 * ∑ i : Fin n, ∑ ab ∈ chartMultiIndices m, ∑ k_z ∈ S_Z,
            ∫⁻ y in {y : PlaneCoord | 0 ≤ y 0 ∧ y 0 < 1 ∧ (k_z : ℝ) - 1 < y 1 ∧ y 1 < (k_z : ℝ) + 2},
              ENNReal.ofReal ((G i ab y) ^ 2) := by
          simp_rw [← Finset.mul_sum]; congr 1
          rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun i _ => Finset.sum_comm
      _ ≤ 3 * ∑ i : Fin n, ∑ ab ∈ chartMultiIndices m,
            3 * ∫⁻ y in endPeriod c_cut, ENNReal.ofReal ((G i ab y) ^ 2 * Real.exp (2 * 0 * y 1)) :=
          mul_le_mul_left' (Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun ab hab => hoverlap i ab hab) 3
      _ = 9 * ∑ i : Fin n, ∑ ab ∈ chartMultiIndices m,
            ∫⁻ y in endPeriod c_cut, ENNReal.ofReal ((G i ab y) ^ 2 * Real.exp (2 * 0 * y 1)) := by
          simp_rw [← Finset.mul_sum]; rw [← mul_assoc]; norm_num
      _ = 9 * (Seminorm.jetQ m 0 c_cut G) ^ 2 := by
          rw [← Seminorm.floerTailJetPow_eq hG]; rfl
  have hfin_box : ∀ k_z ∈ S_Z, ∀ i : Fin n,
      (chartSobolevENorm U0_u m 2 (fun y => g (y + !₂[0, (k_z : ℝ)]) i)) ^ 2 ≠ ⊤ := fun k_z hk_z i => by
    have hle : (chartSobolevENorm U0_u m 2 (fun y => g (y + !₂[0, (k_z : ℝ)]) i)) ^ 2 ≤
        9 * (Seminorm.jetQ m 0 c_cut G) ^ 2 :=
      ((Finset.single_le_sum (fun _ _ => zero_le _) (Finset.mem_univ i)).trans
        (Finset.single_le_sum (s := S_Z)
          (f := fun k_z : ℤ => ∑ i : Fin n,
            (chartSobolevENorm U0_u m 2 (fun y => g (y + !₂[0, (k_z : ℝ)]) i)) ^ 2)
          (fun _ _ => zero_le _) hk_z)).trans hsum_enn
    exact (lt_of_le_of_lt hle (ENNReal.mul_lt_top (by norm_num) (ENNReal.pow_lt_top hQ_ne_top.lt_top 2))).ne
  have hcs : ∀ k_z ∈ S_Z,
      (∑ i : Fin n, (chartSobolevENorm U0_u m 2 (fun y => g (y + !₂[0, (k_z : ℝ)]) i)).toReal) ^ 2 ≤
      (n : ℝ) * ∑ i : Fin n, (chartSobolevENorm U0_u m 2 (fun y => g (y + !₂[0, (k_z : ℝ)]) i)).toReal ^ 2 := by
    intro k_z _
    have h := Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset (Fin n))
      (fun _ => (1 : ℝ)) (fun i => (chartSobolevENorm U0_u m 2 (fun y => g (y + !₂[0, (k_z : ℝ)]) i)).toReal)
    simpa only [one_mul, one_pow, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
      mul_one] using h
  calc (∑ k_z ∈ S_Z,
          (∑ i : Fin n, (chartSobolevENorm U0_u m 2 (fun y => g (y + !₂[0, (k_z : ℝ)]) i)).toReal) ^ 2)
      ≤ ∑ k_z ∈ S_Z,
          (n : ℝ) * ∑ i : Fin n,
            (chartSobolevENorm U0_u m 2 (fun y => g (y + !₂[0, (k_z : ℝ)]) i)).toReal ^ 2 :=
        Finset.sum_le_sum hcs
    _ = (n : ℝ) * ∑ k_z ∈ S_Z, ∑ i : Fin n,
          (chartSobolevENorm U0_u m 2 (fun y => g (y + !₂[0, (k_z : ℝ)]) i)).toReal ^ 2 := by
        rw [← Finset.mul_sum]
    _ = (n : ℝ) * (∑ k_z ∈ S_Z, ∑ i : Fin n,
          (chartSobolevENorm U0_u m 2 (fun y => g (y + !₂[0, (k_z : ℝ)]) i)) ^ 2).toReal := by
        congr 1
        rw [ENNReal.toReal_sum fun k_z hk_z => ENNReal.sum_ne_top.2 fun i _ => hfin_box k_z hk_z i]
        refine Finset.sum_congr rfl fun k_z hk_z => ?_
        rw [ENNReal.toReal_sum fun i _ => hfin_box k_z hk_z i]
        exact Finset.sum_congr rfl fun i _ => (ENNReal.toReal_pow _ _).symm
    _ ≤ (n : ℝ) * (9 * (Seminorm.jetQ m 0 c_cut G) ^ 2).toReal :=
        mul_le_mul_of_nonneg_left
          (ENNReal.toReal_mono (ENNReal.mul_ne_top (by norm_num) (ENNReal.pow_ne_top hQ_ne_top)) hsum_enn)
          (Nat.cast_nonneg n)
    _ = 9 * (n : ℝ) * (Seminorm.jetQ m 0 c_cut G).toReal ^ 2 := by
        rw [ENNReal.toReal_mul, ENNReal.toReal_pow]; norm_num; ring

end UnitBoxTools

end ImplicitAtlas.Impl.Full.XP.Completion.FredholmAnalysis.HoferGluing.Linear.SurjRightInvReg
end
