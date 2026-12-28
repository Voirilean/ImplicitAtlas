import Mathlib
import ImplicitAtlas.Specs.Full.EL.FloerNormContinuityPieces
import ImplicitAtlas.Impl.Full.XP.Completion.FredholmAnalysis.FloerLinearization.Continuity.Norms.TgtPatch.Core
import ImplicitAtlas.Impl.Full.XP.Completion.FredholmAnalysis.FloerOperatorBound.RegularityLocal.Basic

/-! A multiplier estimate for a coefficient `Ψ (f, Θ (Λ f))` when both the data `f` and the
function `Θ` are close to reference ones.  Nothing here refers to Floer data. -/

noncomputable section

set_option autoImplicit false
set_option maxHeartbeats 2000000
set_option maxSynthPendingDepth 3

namespace ImplicitAtlas.Impl.Full.XP.Completion.FredholmAnalysis.FloerLinearization.Continuity.Operator.CoreEst

open MeasureTheory Set Filter Metric ImplicitAtlas.Full.EL
open ImplicitAtlas.Impl.Full.XP.TerminalAnalysis.RecoveredFredholm
open ImplicitAtlas.Impl.Full.XP.Completion.FredholmAnalysis.FloerLinearization.Continuity.Norms.TgtPatch
open ImplicitAtlas.Impl.Full.XP.Completion.FredholmAnalysis.FloerOperatorBound.RegularityLocal
open scoped ENNReal ContDiff Topology

theorem coeff_close (hl : FloerLocalMultiplierContinuity) (hc : FloerUniformCompositionBound)
    {N M a l m : ℕ} (hm : 4 ≤ m) {G : Type} [NormedAddCommGroup G] [NormedSpace ℝ G]
    (V U1 U2 U3 : Set PlaneCoord) (hV : IsOpen V) (h1o : IsOpen U1) (h2o : IsOpen U2)
    (h3o : IsOpen U3)
    (h1 : IsChartRelCompact V U1) (h2 : IsChartRelCompact U1 U2) (h3 : IsChartRelCompact U2 U3)
    (fa : PlaneCoord → Fin N → ℝ) (hfa : ContinuousOn fa U3)
    (hfas : ∀ i, IsChartSobolev U3 m 2 (fun y => fa y i))
    (W : Set (Fin N → ℝ)) (hW : IsOpen W) (hfaW : ∀ y ∈ closure U2, fa y ∈ W)
    (Λ : (Fin N → ℝ) →L[ℝ] G) (Ω : Set G) (hΩ : IsOpen Ω) (hWΩ : ∀ F ∈ W, Λ F ∈ Ω)
    (Θ₁ : G → Fin M → ℝ) (hΘ₁ : ContDiffOn ℝ ∞ Θ₁ Ω)
    (Z : Set ((Fin N → ℝ) × (Fin M → ℝ))) (hZ : IsOpen Z) (hfaZ : ∀ F ∈ W, (F, Θ₁ (Λ F)) ∈ Z)
    (Ψ : (Fin N → ℝ) × (Fin M → ℝ) → (Fin a → ℝ) →L[ℝ] (Fin l → ℝ)) (hΨ : ContDiffOn ℝ ∞ Ψ Z)
    (ε : ℝ) (hε : 0 < ε) :
    ∃ (η δ : ℝ) (K : Set G), 0 < η ∧ 0 < δ ∧ IsCompact K ∧ K ⊆ Ω ∧
      ∀ (f : PlaneCoord → Fin N → ℝ) (Θ : G → Fin M → ℝ),
        ContinuousOn f U3 →
        (∀ i, IsChartSobolev U3 m 2 (fun y => f y i - fa y i)) →
        (∑ i, chartSobolevENorm U3 m 2 (fun y => f y i - fa y i)) ≤ ENNReal.ofReal η →
        ContDiffOn ℝ ∞ Θ Ω →
        (∀ j : Fin M, ∀ n ≤ m, ∀ z ∈ K,
          ‖iteratedFDeriv ℝ n (fun z => Θ z j - Θ₁ z j) z‖ ≤ δ) →
        ∀ g : PlaneCoord → Fin a → ℝ, (∀ i, IsChartSobolev U1 m 2 (fun y => g y i)) →
          (∀ i, IsChartSobolev V m 2 (fun y =>
              (Ψ (f y, Θ (Λ (f y))) (g y) - Ψ (fa y, Θ₁ (Λ (fa y))) (g y)) i)) ∧
          (∑ i, chartSobolevENorm V m 2 (fun y =>
              (Ψ (f y, Θ (Λ (f y))) (g y) - Ψ (fa y, Θ₁ (Λ (fa y))) (g y)) i)) ≤
            ENNReal.ofReal ε * ∑ i, chartSobolevENorm U1 m 2 (fun y => g y i) := by
  have hU23 : U2 ⊆ U3 := subset_closure.trans h3.2
  have hU12 : U1 ⊆ U2 := subset_closure.trans h2.2
  have hU13 : U1 ⊆ U3 := hU12.trans hU23
  have himg : IsCompact (fa '' closure U2) := h3.1.image_of_continuousOn (hfa.mono h3.2)
  obtain ⟨ρ, hρ, hρW⟩ := himg.exists_cthickening_subset_open hW (image_subset_iff.2 hfaW)
  set KF : Set (Fin N → ℝ) := cthickening ρ (fa '' closure U2) with hKF
  have hKFc : IsCompact KF := himg.cthickening
  have hy0 : Continuous fun y : PlaneCoord => y 0 :=
    (EuclideanSpace.proj (0 : Fin 2) : PlaneCoord →L[ℝ] ℝ).continuous
  set I : Set ℝ := (fun y : PlaneCoord => y 0) '' closure U2 with hI
  have hIc : IsCompact I := h3.1.image hy0
  have hy0I : ∀ y ∈ U2, y 0 ∈ I := fun y hy => mem_image_of_mem _ (subset_closure hy)
  set K1 : Set (ℝ × (Fin N → ℝ)) := I ×ˢ KF with hK1
  have hK1c : IsCompact K1 := hIc.prod hKFc
  have hsW : IsOpen (univ ×ˢ W : Set (ℝ × (Fin N → ℝ))) := isOpen_univ.prod hW
  have hK1W : K1 ⊆ univ ×ˢ W := fun p hp => ⟨mem_univ _, hρW hp.2⟩
  -- the open set for the perturbed coefficient
  set T : Set ((Fin N → ℝ) × (Fin M → ℝ)) :=
    {p | p.1 ∈ W ∧ (p.1, Θ₁ (Λ p.1) + p.2) ∈ Z} with hT
  have hmid : ContinuousOn (fun p : (Fin N → ℝ) × (Fin M → ℝ) => (p.1, Θ₁ (Λ p.1) + p.2))
      (W ×ˢ univ) := by
    refine continuousOn_fst.prod ?_
    exact (hΘ₁.continuousOn.comp (Λ.continuous.comp_continuousOn continuousOn_fst)
      fun p hp => hWΩ _ hp.1).add continuousOn_snd
  have hTo : IsOpen T := by
    have e : T = (W ×ˢ univ) ∩ (fun p : (Fin N → ℝ) × (Fin M → ℝ) =>
        (p.1, Θ₁ (Λ p.1) + p.2)) ⁻¹' Z := by
      ext p
      simp [hT]
    rw [e]
    exact hmid.isOpen_inter_preimage (hW.prod isOpen_univ) hZ
  have hKT : KF ×ˢ ({0} : Set (Fin M → ℝ)) ⊆ T := by
    rintro ⟨F, e⟩ ⟨hF, he⟩
    rw [mem_singleton_iff] at he
    have he' : e = 0 := he
    have hFW : F ∈ W := hρW hF
    refine ⟨hFW, ?_⟩
    change (F, Θ₁ (Λ F) + e) ∈ Z
    rw [he', add_zero]
    exact hfaZ F hFW
  obtain ⟨ρ', hρ', hρ'T⟩ := (hKFc.prod isCompact_singleton).exists_cthickening_subset_open hTo hKT
  set E2 : Set ((Fin N → ℝ) × (Fin M → ℝ)) := KF ×ˢ closedBall 0 ρ' with hE2
  have hE2c : IsCompact E2 := hKFc.prod (isCompact_closedBall _ _)
  have hE2T : E2 ⊆ T := by
    rintro ⟨F, e⟩ ⟨hF, he⟩
    refine hρ'T (mem_cthickening_of_dist_le (F, e) (F, 0) ρ' _ ⟨hF, mem_singleton _⟩ ?_)
    rw [Prod.dist_eq]
    exact max_le (by rw [dist_self]; exact hρ'.le) (mem_closedBall.1 he)
  set app : (Fin N → ℝ) × (Fin M → ℝ) → (Fin (N + M) → ℝ) := fun p => Fin.append p.1 p.2 with happ
  have happc : Continuous app := by
    refine continuous_pi fun i => ?_
    refine Fin.addCases (fun j => ?_) (fun j => ?_) i
    · simp only [happ, Fin.append_left]
      exact (continuous_apply j).comp continuous_fst
    · simp only [happ, Fin.append_right]
      exact (continuous_apply j).comp continuous_snd
  set K2 : Set (ℝ × (Fin (N + M) → ℝ)) := I ×ˢ (app '' E2) with hK2
  have hK2c : IsCompact K2 := hIc.prod (hE2c.image happc)
  set W2 : Set (Fin (N + M) → ℝ) := {h | (leftCLM N M h, rightCLM N M h) ∈ T} with hW2
  have hW2o : IsOpen W2 := hTo.preimage ((leftCLM N M).continuous.prod_mk (rightCLM N M).continuous)
  have hsW2 : IsOpen (univ ×ˢ W2 : Set (ℝ × (Fin (N + M) → ℝ))) := isOpen_univ.prod hW2o
  have hK2W : K2 ⊆ univ ×ˢ W2 := by
    rintro ⟨t, h⟩ ⟨-, q, hq, rfl⟩
    refine ⟨mem_univ _, ?_⟩
    change (leftCLM N M (Fin.append q.1 q.2), rightCLM N M (Fin.append q.1 q.2)) ∈ T
    rw [leftCLM_append, rightCLM_append]
    exact hE2T hq
  set G1 : ℝ × (Fin N → ℝ) → (Fin a → ℝ) →L[ℝ] (Fin l → ℝ) :=
    fun p => Ψ (p.2, Θ₁ (Λ p.2)) with hG1d
  have hG1 : ContDiffOn ℝ ∞ G1 (univ ×ˢ W) := by
    refine hΨ.comp (contDiffOn_snd.prod ?_) fun p hp => hfaZ _ hp.2
    exact hΘ₁.comp (Λ.contDiff.comp contDiff_snd).contDiffOn fun p hp => hWΩ _ hp.2
  set G2 : ℝ × (Fin (N + M) → ℝ) → (Fin a → ℝ) →L[ℝ] (Fin l → ℝ) :=
    fun p => Ψ (leftCLM N M p.2, Θ₁ (Λ (leftCLM N M p.2)) + rightCLM N M p.2) with hG2d
  have hG2 : ContDiffOn ℝ ∞ G2 (univ ×ˢ W2) := by
    have hL : ContDiffOn ℝ ∞ (fun p : ℝ × (Fin (N + M) → ℝ) => leftCLM N M p.2) (univ ×ˢ W2) :=
      ((leftCLM N M).contDiff.comp contDiff_snd).contDiffOn
    have hR : ContDiffOn ℝ ∞ (fun p : ℝ × (Fin (N + M) → ℝ) => rightCLM N M p.2) (univ ×ˢ W2) :=
      ((rightCLM N M).contDiff.comp contDiff_snd).contDiffOn
    refine hΨ.comp (hL.prod ?_) fun p hp => (hp.2 : (leftCLM N M p.2, rightCLM N M p.2) ∈ T).2
    refine ContDiffOn.add ?_ hR
    exact hΘ₁.comp (Λ.contDiff.comp_contDiffOn hL) fun p hp =>
      hWΩ _ (hp.2 : (leftCLM N M p.2, rightCLM N M p.2) ∈ T).1
  have hfin3 : ∀ i, chartSobolevENorm U3 m 2 (fun y => fa y i) ≠ ⊤ := fun i => enorm_ne h3o (hfas i)
  set R : ℝ≥0∞ := (∑ i, chartSobolevENorm U3 m 2 (fun y => fa y i)) + 1 with hR
  have hRtop : R ≠ ⊤ :=
    ENNReal.add_ne_top.2 ⟨ENNReal.sum_ne_top.2 fun i _ => hfin3 i, ENNReal.one_ne_top⟩
  obtain ⟨η1, hη1, hm1⟩ := hl N a l m hm U1 V h1o hV h1 (univ ×ˢ W) K1 hsW hK1c hK1W G1 hG1
    R hRtop (ε / 2) (by linarith)
  obtain ⟨η2, hη2, hm2⟩ := hl (N + M) a l m hm U1 V h1o hV h1 (univ ×ˢ W2) K2 hsW2 hK2c hK2W
    G2 hG2 R hRtop (ε / 2) (by linarith)
  obtain ⟨Cc, hCc, hcomp⟩ := hc N m hm U2 U1 h2o h1o h2 K1 hK1c R hRtop
  obtain ⟨Ce, hCe, hemb⟩ := FloerEndMap.Topo.embed (k := m) (U := U3) (V := U2) h3o h2o h3 hm
  set L2 : ℝ × (Fin N → ℝ) →L[ℝ] G := Λ.comp (ContinuousLinearMap.snd ℝ ℝ (Fin N → ℝ)) with hL2
  set B : ℝ := (max 1 ‖L2‖) ^ m with hB
  have hB0 : 0 ≤ B := pow_nonneg (le_trans zero_le_one (le_max_left _ _)) _
  set Q : ℝ := (M : ℝ) * Cc * B with hQ
  have hQ0 : 0 ≤ Q := by positivity
  set δ : ℝ := min ρ' (η2 / (Q + 1)) with hδd
  have hδ : 0 < δ := lt_min hρ' (div_pos hη2 (by linarith))
  have hQδ : Q * δ ≤ η2 := by
    refine (mul_le_mul_of_nonneg_left (min_le_right _ _) hQ0).trans ?_
    rw [mul_div_assoc', div_le_iff₀ (by linarith)]
    nlinarith [hη2.le]
  set η : ℝ := min (min η1 1) (ρ / (Ce + 1)) with hηd
  have hη : 0 < η := lt_min (lt_min hη1 one_pos) (div_pos hρ (by linarith))
  refine ⟨η, δ, L2 '' K1, hη, hδ, hK1c.image L2.continuous, ?_, ?_⟩
  · rintro z ⟨p, hp, rfl⟩
    exact hWΩ _ (hρW hp.2)
  intro f Θ hf hfs hfsm hΘ hΘb g hg
  have hsup : ∀ y ∈ U2, f y ∈ KF := by
    intro y hy
    refine mem_cthickening_of_dist_le (f y) (fa y) ρ _
      (mem_image_of_mem _ (subset_closure hy)) ?_
    rw [dist_eq_norm, pi_norm_le_iff_of_nonneg hρ.le]
    intro i
    have h4 : chartSobolevENorm U3 m 2 (fun y => f y i - fa y i) ≤ ENNReal.ofReal η :=
      (Finset.single_le_sum (f := fun i => chartSobolevENorm U3 m 2 (fun y => f y i - fa y i))
        (fun _ _ => zero_le _) (Finset.mem_univ i)).trans hfsm
    have h5 := hemb (fun y => f y i - fa y i)
      (((continuous_apply i).comp_continuousOn hf).sub
        ((continuous_apply i).comp_continuousOn hfa)) η hη.le h4 y hy
    rw [Pi.sub_apply, Real.norm_eq_abs]
    refine h5.trans ?_
    have h6 : η ≤ ρ / (Ce + 1) := min_le_right _ _
    have h7 : Ce * (ρ / (Ce + 1)) ≤ ρ := by
      rw [mul_div_assoc', div_le_iff₀ (by linarith)]
      nlinarith
    exact (mul_le_mul_of_nonneg_left h6 hCe.le).trans h7
  have hfsob : ∀ i, IsChartSobolev U3 m 2 (fun y => f y i) := by
    intro i
    have h4 := sob_add h3o (hfas i) (hfs i)
    simpa only [add_sub_cancel] using h4
  have hsmall : ∀ (O : Set PlaneCoord), IsOpen O → O ⊆ U3 →
      (∑ i, chartSobolevENorm O m 2 (fun y => f y i - fa y i)) ≤ ENNReal.ofReal η := by
    intro O hO hsub
    exact (Finset.sum_le_sum fun i _ => enorm_res h3o hO hsub (hfs i)).trans hfsm
  have hfR : ∀ (O : Set PlaneCoord), IsOpen O → O ⊆ U3 →
      (∑ i, chartSobolevENorm O m 2 (fun y => f y i)) ≤ R := by
    intro O hO hsub
    have h4 : ∀ i, chartSobolevENorm O m 2 (fun y => f y i) ≤
        chartSobolevENorm O m 2 (fun y => fa y i) +
          chartSobolevENorm O m 2 (fun y => f y i - fa y i) := by
      intro i
      have h5 := enorm_add hO (sob_res hO hsub (hfas i)) (sob_res hO hsub (hfs i))
      simpa only [add_sub_cancel] using h5
    refine (Finset.sum_le_sum fun i _ => h4 i).trans ?_
    rw [Finset.sum_add_distrib]
    refine add_le_add (Finset.sum_le_sum fun i _ => enorm_res h3o hO hsub (hfas i))
      ((hsmall O hO hsub).trans ?_)
    rw [← ENNReal.ofReal_one]
    exact ENNReal.ofReal_le_ofReal ((min_le_left _ _).trans (min_le_right _ _))
  have hfaR : ∀ (O : Set PlaneCoord), IsOpen O → O ⊆ U3 →
      (∑ i, chartSobolevENorm O m 2 (fun y => fa y i)) ≤ R := fun O hO hsub =>
    (Finset.sum_le_sum fun i _ => enorm_res h3o hO hsub (hfas i)).trans le_self_add
  have hyK1 : ∀ y ∈ U2, (y 0, f y) ∈ K1 := fun y hy => ⟨hy0I y hy, hsup y hy⟩
  have hL2mem : ∀ y ∈ U2, Λ (f y) ∈ L2 '' K1 := fun y hy => ⟨(y 0, f y), hyK1 y hy, rfl⟩
  -- the composition with the difference of the two functions
  set D : Fin M → ℝ × (Fin N → ℝ) → ℝ :=
    fun j p => Θ (Λ p.2) j - Θ₁ (Λ p.2) j with hDd
  have hDΩ : ∀ j : Fin M, ContDiffOn ℝ ∞ (fun z => Θ z j - Θ₁ z j) Ω := fun j =>
    (contDiffOn_pi.1 hΘ j).sub (contDiffOn_pi.1 hΘ₁ j)
  have hDs : ∀ j, ContDiffOn ℝ ∞ (D j) (univ ×ˢ W) := fun j =>
    (hDΩ j).comp L2.contDiff.contDiffOn fun p hp => hWΩ _ hp.2
  have hDb : ∀ j, ∀ n ≤ m, ∀ z ∈ K1, ‖iteratedFDeriv ℝ n (D j) z‖ ≤ B * δ := by
    intro j n hn z hz
    exact comp_deriv_bound (u := fun z => Θ z j - Θ₁ z j) hΩ L2 (hDΩ j) hn
      (hWΩ _ (hρW hz.2)) (hΘb j n hn (L2 z) (mem_image_of_mem _ hz))
  have hDc : ∀ j, IsChartSobolev U1 m 2 (fun y => D j (y 0, f y)) ∧
      chartSobolevENorm U1 m 2 (fun y => D j (y 0, f y)) ≤ ENNReal.ofReal (Cc * (B * δ)) := by
    intro j
    exact hcomp (univ ×ˢ W) hsW hK1W (D j) (hDs j) (B * δ) (mul_nonneg hB0 hδ.le) (hDb j)
      f (hf.mono hU23) hyK1 (hfR U2 h2o hU23)
  set E : PlaneCoord → Fin M → ℝ := fun y j => D j (y 0, f y) with hEd
  have hEc : ContinuousOn E U1 := by
    refine continuousOn_pi.2 fun j => ?_
    refine (hDs j).continuousOn.comp (f := fun y : PlaneCoord => (y 0, f y))
      (hy0.continuousOn.prod (hf.mono hU13)) fun y hy => ?_
    exact hK1W (hyK1 y (hU12 hy))
  have hEsmall : ∀ y ∈ U1, E y ∈ closedBall (0 : Fin M → ℝ) ρ' := by
    intro y hy
    rw [mem_closedBall_zero_iff, pi_norm_le_iff_of_nonneg hρ'.le]
    intro j
    have h4 := hΘb j 0 (Nat.zero_le _) (Λ (f y)) (hL2mem y (hU12 hy))
    rw [norm_iteratedFDeriv_zero] at h4
    exact h4.trans (min_le_left _ _)
  set h : PlaneCoord → Fin (N + M) → ℝ := fun y => Fin.append (f y) (E y) with hhd
  set h₁ : PlaneCoord → Fin (N + M) → ℝ := fun y => Fin.append (f y) 0 with hh1d
  have hhc : ContinuousOn h U1 := continuousOn_append (hf.mono hU13) hEc
  have hh1c : ContinuousOn h₁ U1 := continuousOn_append (hf.mono hU13) continuousOn_const
  have hhK : ∀ y ∈ U1, (y 0, h y) ∈ K2 := fun y hy =>
    ⟨hy0I y (hU12 hy), (f y, E y), ⟨hsup y (hU12 hy), hEsmall y hy⟩, rfl⟩
  have hh1K : ∀ y ∈ U1, (y 0, h₁ y) ∈ K2 := fun y hy =>
    ⟨hy0I y (hU12 hy), (f y, 0), ⟨hsup y (hU12 hy), mem_closedBall_self hρ'.le⟩, rfl⟩
  have hh1R : (∑ i, chartSobolevENorm U1 m 2 (fun y => h₁ y i)) ≤ R := by
    rw [Fin.sum_univ_add]
    simp only [hh1d, Fin.append_left, Fin.append_right, Pi.zero_apply]
    rw [Finset.sum_eq_zero (s := Finset.univ) (f := fun _ : Fin M =>
      chartSobolevENorm U1 m 2 (fun _ : PlaneCoord => (0 : ℝ)))
      (fun _ _ => FloerEndMap.Topo.enorm_zero _), add_zero]
    exact hfR U1 h1o hU13
  have hhdiff : (∑ i, chartSobolevENorm U1 m 2 (fun y => h y i - h₁ y i)) ≤
      ENNReal.ofReal η2 := by
    rw [Fin.sum_univ_add]
    simp only [hhd, hh1d, Fin.append_left, Fin.append_right, Pi.zero_apply, sub_self, sub_zero]
    rw [Finset.sum_eq_zero (s := Finset.univ) (f := fun _ : Fin N =>
      chartSobolevENorm U1 m 2 (fun _ : PlaneCoord => (0 : ℝ)))
      (fun _ _ => FloerEndMap.Topo.enorm_zero _), zero_add]
    refine (Finset.sum_le_sum fun j _ => (hDc j).2).trans ?_
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
      ← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (Nat.cast_nonneg _)]
    refine ENNReal.ofReal_le_ofReal (le_trans (le_of_eq ?_) hQδ)
    rw [hQ]
    ring
  have hterm2 := hm2 h h₁ g hhc hh1c hhK hh1K hh1R hhdiff hg
  have hterm1 := hm1 f fa g (hf.mono hU13) (hfa.mono hU13) (fun y hy => hyK1 y (hU12 hy))
    (fun y hy => ⟨hy0I y (hU12 hy), self_subset_cthickening _
      (mem_image_of_mem _ (subset_closure (hU12 hy)))⟩)
    (hfaR U1 h1o hU13)
    ((hsmall U1 h1o hU13).trans
      (ENNReal.ofReal_le_ofReal ((min_le_left _ _).trans (min_le_left _ _)))) hg
  have hsum : ∀ i : Fin l, (fun y => (Ψ (f y, Θ (Λ (f y))) (g y) -
        Ψ (fa y, Θ₁ (Λ (fa y))) (g y)) i) =
      fun y => ((G2 (y 0, h y) - G2 (y 0, h₁ y)) (g y)) i +
        ((G1 (y 0, f y) - G1 (y 0, fa y)) (g y)) i := by
    intro i
    funext y
    have e1 : G2 (y 0, h y) = Ψ (f y, Θ (Λ (f y))) := by
      change Ψ (leftCLM N M (Fin.append (f y) (E y)),
        Θ₁ (Λ (leftCLM N M (Fin.append (f y) (E y)))) + rightCLM N M (Fin.append (f y) (E y))) = _
      rw [leftCLM_append, rightCLM_append]
      have : Θ₁ (Λ (f y)) + E y = Θ (Λ (f y)) := by
        funext j
        change Θ₁ (Λ (f y)) j + (Θ (Λ (f y)) j - Θ₁ (Λ (f y)) j) = _
        ring
      rw [this]
    have e2 : G2 (y 0, h₁ y) = G1 (y 0, f y) := by
      change Ψ (leftCLM N M (Fin.append (f y) 0),
        Θ₁ (Λ (leftCLM N M (Fin.append (f y) 0))) + rightCLM N M (Fin.append (f y) 0)) =
          Ψ (f y, Θ₁ (Λ (f y)))
      rw [leftCLM_append, rightCLM_append, add_zero]
    have e3 : G1 (y 0, fa y) = Ψ (fa y, Θ₁ (Λ (fa y))) := rfl
    rw [e1, e2, e3]
    simp only [ContinuousLinearMap.sub_apply, Pi.sub_apply]
    ring
  refine ⟨fun i => ?_, ?_⟩
  · rw [hsum i]
    exact sob_add hV (hterm2.1 i) (hterm1.1 i)
  · have h4 : ∀ i : Fin l, chartSobolevENorm V m 2 (fun y => (Ψ (f y, Θ (Λ (f y))) (g y) -
          Ψ (fa y, Θ₁ (Λ (fa y))) (g y)) i) ≤
        chartSobolevENorm V m 2 (fun y => ((G2 (y 0, h y) - G2 (y 0, h₁ y)) (g y)) i) +
          chartSobolevENorm V m 2 (fun y => ((G1 (y 0, f y) - G1 (y 0, fa y)) (g y)) i) := by
      intro i
      rw [hsum i]
      exact enorm_add hV (hterm2.1 i) (hterm1.1 i)
    refine (Finset.sum_le_sum fun i _ => h4 i).trans ?_
    rw [Finset.sum_add_distrib]
    refine (add_le_add hterm2.2 hterm1.2).trans (le_of_eq ?_)
    rw [← add_mul, ← ENNReal.ofReal_add (by linarith) (by linarith), add_halves]

end ImplicitAtlas.Impl.Full.XP.Completion.FredholmAnalysis.FloerLinearization.Continuity.Operator.CoreEst
