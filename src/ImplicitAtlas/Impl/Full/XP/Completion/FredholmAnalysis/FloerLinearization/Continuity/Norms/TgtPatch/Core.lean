import Mathlib
import ImplicitAtlas.Specs.Full.EL.FloerNormContinuityPieces
import ImplicitAtlas.Impl.Full.XP.TerminalAnalysis.RecoveredFredholm.FloerEndMap.Topology.Basic
import ImplicitAtlas.Impl.Full.XP.TerminalAnalysis.RecoveredFredholm.FloerConnectionSection.Model.Multiplier.Basic

/-! A local estimate for a perturbed coefficient on a disc, from multiplier continuity and the
uniform composition bound.  Nothing here refers to Floer data. -/

open private enorm_eq_ofReal sobolev_restrict enorm_restrict from
  ImplicitAtlas.Impl.Full.XP.TerminalAnalysis.RecoveredFredholm.FloerConnectionSection.Model.Multiplier.Basic

noncomputable section

set_option autoImplicit false

namespace ImplicitAtlas.Impl.Full.XP.Completion.FredholmAnalysis.FloerLinearization.Continuity.Norms.TgtPatch

open MeasureTheory Set Filter Metric ImplicitAtlas.Full.EL
open ImplicitAtlas.Impl.Full.XP.TerminalAnalysis.RecoveredFredholm
open scoped ENNReal ContDiff Topology

theorem two_exp : IsSobolevExponent (2 : ℝ≥0∞) := ⟨by norm_num, by norm_num⟩

theorem nat_le_smooth (n : ℕ) : (n : WithTop ℕ∞) ≤ ((⊤ : ℕ∞) : WithTop ℕ∞) := by
  exact_mod_cast (le_top : (n : ℕ∞) ≤ ⊤)

theorem sob_add {U : Set PlaneCoord} (hU : IsOpen U) {k : ℕ} {f g : PlaneCoord → ℝ}
    (hf : IsChartSobolev U k 2 f) (hg : IsChartSobolev U k 2 g) :
    IsChartSobolev U k 2 (fun y => f y + g y) := by
  obtain ⟨F, hF⟩ := hf
  obtain ⟨G, hG⟩ := hg
  exact ⟨fun ab y => F ab y + G ab y, fun ab hab =>
    ⟨FloerEndMap.Topo.word_add hU _ _ _ _ _ (hF ab hab).1 (hG ab hab).1,
      (hF ab hab).2.add (hG ab hab).2⟩⟩

theorem sob_sub {U : Set PlaneCoord} (hU : IsOpen U) {k : ℕ} {f g : PlaneCoord → ℝ}
    (hf : IsChartSobolev U k 2 f) (hg : IsChartSobolev U k 2 g) :
    IsChartSobolev U k 2 (fun y => f y - g y) := by
  obtain ⟨F, hF⟩ := hf
  obtain ⟨G, hG⟩ := hg
  exact ⟨fun ab y => F ab y - G ab y, fun ab hab =>
    ⟨FloerEndMap.Topo.word_sub hU _ _ _ _ _ (hF ab hab).1 (hG ab hab).1,
      (hF ab hab).2.sub (hG ab hab).2⟩⟩

theorem sob_res {U V : Set PlaneCoord} (hV : IsOpen V) (hVU : V ⊆ U) {k : ℕ}
    {f : PlaneCoord → ℝ} (hf : IsChartSobolev U k 2 f) : IsChartSobolev V k 2 f :=
  sobolev_restrict hV hVU hf

theorem enorm_res {U V : Set PlaneCoord} (hU : IsOpen U) (hV : IsOpen V) (hVU : V ⊆ U) {k : ℕ}
    {f : PlaneCoord → ℝ} (hf : IsChartSobolev U k 2 f) :
    chartSobolevENorm V k 2 f ≤ chartSobolevENorm U k 2 f :=
  enorm_restrict hU hV hVU hf

theorem enorm_real {U : Set PlaneCoord} (hU : IsOpen U) {k : ℕ} {f : PlaneCoord → ℝ}
    (hf : IsChartSobolev U k 2 f) :
    chartSobolevENorm U k 2 f = ENNReal.ofReal (chartSobolevNorm U k 2 f) :=
  enorm_eq_ofReal hU hf

theorem enorm_ne {U : Set PlaneCoord} (hU : IsOpen U) {k : ℕ} {f : PlaneCoord → ℝ}
    (hf : IsChartSobolev U k 2 f) : chartSobolevENorm U k 2 f ≠ ⊤ := by
  rw [enorm_real hU hf]
  exact ENNReal.ofReal_ne_top

theorem enorm_add {U : Set PlaneCoord} (hU : IsOpen U) {k : ℕ} {f g : PlaneCoord → ℝ}
    (hf : IsChartSobolev U k 2 f) (hg : IsChartSobolev U k 2 g) :
    chartSobolevENorm U k 2 (fun y => f y + g y) ≤
      chartSobolevENorm U k 2 f + chartSobolevENorm U k 2 g := by
  have h0 : ∀ u : PlaneCoord → ℝ, 0 ≤ chartSobolevNorm U k 2 u := fun _ => ENNReal.toReal_nonneg
  rw [enorm_real hU (sob_add hU hf hg), enorm_real hU hf, enorm_real hU hg,
    ← ENNReal.ofReal_add (h0 f) (h0 g)]
  exact ENNReal.ofReal_le_ofReal
    (ImplicitAtlas.Full.EL.Impl.SobolevSectionsBanach.Algebra.chartNorm_add_le U hU k 2 two_exp
      f g hf hg)

/-- Derivatives of a finite sum of products. -/
theorem sum_mul_deriv_bound {X : Type} [NormedAddCommGroup X] [NormedSpace ℝ X] {s K : Set X}
    (hs : IsOpen s) (hK : K ⊆ s) {d m : ℕ} {c h : Fin d → X → ℝ}
    (hc : ∀ l, ContDiffOn ℝ ∞ (c l) s) (hh : ∀ l, ContDiffOn ℝ ∞ (h l) s) {B H : ℝ}
    (hB0 : 0 ≤ B) (hB : ∀ l, ∀ n ≤ m, ∀ z ∈ K, ‖iteratedFDeriv ℝ n (c l) z‖ ≤ B)
    (hH : ∀ l, ∀ n ≤ m, ∀ z ∈ K, ‖iteratedFDeriv ℝ n (h l) z‖ ≤ H) :
    ∀ n ≤ m, ∀ z ∈ K,
      ‖iteratedFDeriv ℝ n (fun x => ∑ l, c l x * h l x) z‖ ≤ d * 2 ^ m * B * H := by
  intro n hn z hz
  have hzs := hK hz
  have hsum : iteratedFDeriv ℝ n (fun x => ∑ l, c l x * h l x) z =
      ∑ l, iteratedFDeriv ℝ n (fun x => c l x * h l x) z := by
    have h1 := iteratedFDerivWithin_sum_apply (𝕜 := ℝ) (i := n) (f := fun l x => c l x * h l x)
      (u := Finset.univ) (x := z) (s := s) hs.uniqueDiffOn hzs
      (fun l _ => ((hc l).mul (hh l)).of_le (nat_le_smooth _))
    rw [iteratedFDerivWithin_of_isOpen n hs hzs] at h1
    rw [h1]
    exact Finset.sum_congr rfl fun l _ => iteratedFDerivWithin_of_isOpen n hs hzs
  rw [hsum]
  refine (norm_sum_le _ _).trans ?_
  have hterm : ∀ l, ‖iteratedFDeriv ℝ n (fun x => c l x * h l x) z‖ ≤ 2 ^ m * B * H := by
    intro l
    have h1 := norm_iteratedFDerivWithin_mul_le (𝕜 := ℝ) (N := (n : ℕ)) (f := c l) (g := h l)
      (s := s) (x := z) (n := n) ((hc l).of_le (nat_le_smooth _))
      ((hh l).of_le (nat_le_smooth _)) hs.uniqueDiffOn hzs le_rfl
    simp only [iteratedFDerivWithin_of_isOpen _ hs hzs] at h1
    refine h1.trans ?_
    have hH0 : 0 ≤ H := (norm_nonneg _).trans (hH l 0 (Nat.zero_le _) z hz)
    calc (∑ i ∈ Finset.range (n + 1), (n.choose i : ℝ) * ‖iteratedFDeriv ℝ i (c l) z‖ *
            ‖iteratedFDeriv ℝ (n - i) (h l) z‖)
        ≤ ∑ i ∈ Finset.range (n + 1), (n.choose i : ℝ) * B * H := by
          refine Finset.sum_le_sum fun i hi => ?_
          have hi' : i ≤ n := Nat.lt_succ_iff.1 (Finset.mem_range.1 hi)
          exact mul_le_mul (mul_le_mul_of_nonneg_left (hB l i (hi'.trans hn) z hz)
            (Nat.cast_nonneg _)) (hH l (n - i) ((Nat.sub_le _ _).trans hn) z hz)
            (norm_nonneg _) (mul_nonneg (Nat.cast_nonneg _) hB0)
      _ = 2 ^ n * B * H := by
          rw [← Finset.sum_mul, ← Finset.sum_mul, ← Nat.cast_sum, Nat.sum_range_choose]
          norm_num
      _ ≤ 2 ^ m * B * H := by
          refine mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right ?_ hB0) hH0
          exact pow_le_pow_right₀ (by norm_num) hn
  refine (Finset.sum_le_sum fun l _ => hterm l).trans (le_of_eq ?_)
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  ring

/-- Derivatives after a bounded linear substitution. -/
theorem comp_deriv_bound {X G : Type} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup G] [NormedSpace ℝ G] {s : Set G} (hs : IsOpen s) (L : X →L[ℝ] G)
    {u : G → ℝ} (hu : ContDiffOn ℝ ∞ u s) {m n : ℕ} (hn : n ≤ m) {z : X} (hz : L z ∈ s)
    {δ : ℝ} (hδ : ‖iteratedFDeriv ℝ n u (L z)‖ ≤ δ) :
    ‖iteratedFDeriv ℝ n (fun x => u (L x)) z‖ ≤ (max 1 ‖L‖) ^ m * δ := by
  have hs' : IsOpen (L ⁻¹' s) := hs.preimage L.continuous
  have h1 := L.iteratedFDerivWithin_comp_right (f := u) (s := s) (n := (∞ : WithTop ℕ∞)) hu
    hs.uniqueDiffOn hs'.uniqueDiffOn (x := z) hz (i := n) (nat_le_smooth _)
  rw [iteratedFDerivWithin_of_isOpen n hs' hz, iteratedFDerivWithin_of_isOpen n hs hz] at h1
  change iteratedFDeriv ℝ n (u ∘ L) z = _ at h1
  change ‖iteratedFDeriv ℝ n (u ∘ L) z‖ ≤ _
  rw [h1]
  refine (ContinuousMultilinearMap.norm_compContinuousLinearMap_le _ _).trans ?_
  rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin, mul_comm]
  have h0 : 0 ≤ δ := (norm_nonneg _).trans hδ
  refine mul_le_mul ?_ hδ (norm_nonneg _) (pow_nonneg (le_trans zero_le_one (le_max_left _ _)) _)
  exact (pow_le_pow_left₀ (norm_nonneg _) (le_max_right _ _) n).trans
    (pow_le_pow_right₀ (le_max_left _ _) hn)

/-- The matrix with the given entries, as a linear map depending linearly on the entries. -/
def entryLin (d : ℕ) : (Fin (d * d) → ℝ) →L[ℝ] (Fin d → ℝ) →L[ℝ] (Fin d → ℝ) :=
  ∑ i : Fin d, ∑ j : Fin d,
    (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin (d * d) => ℝ)
      (finProdFinEquiv (i, j))).smulRight
      ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin d => ℝ) j).smulRight (Pi.single i 1))

theorem entryLin_apply (d : ℕ) (G : Fin (d * d) → ℝ) (v : Fin d → ℝ) (i : Fin d) :
    entryLin d G v i = ∑ j, G (finProdFinEquiv (i, j)) * v j := by
  unfold entryLin
  simp only [ContinuousLinearMap.sum_apply, ContinuousLinearMap.smulRight_apply,
    ContinuousLinearMap.smul_apply, ContinuousLinearMap.proj_apply, Finset.sum_apply,
    Pi.smul_apply, smul_eq_mul]
  rw [Finset.sum_eq_single i]
  · exact Finset.sum_congr rfl fun j _ => by rw [Pi.single_eq_same, mul_one]
  · intro i' _ hi'
    exact Finset.sum_eq_zero fun j _ => by
      rw [Pi.single_eq_of_ne (Ne.symm hi'), mul_zero, mul_zero]
  · intro h
    exact absurd (Finset.mem_univ i) h

theorem clm_apply_eq_sum {d : ℕ} (M : (Fin d → ℝ) →L[ℝ] (Fin d → ℝ)) (v : Fin d → ℝ) (i : Fin d) :
    M v i = ∑ j, v j * M (Pi.single j 1) i := by
  have h : v = ∑ j, v j • (Pi.single j 1 : Fin d → ℝ) := by
    conv_lhs => rw [pi_eq_sum_univ v]
    refine Finset.sum_congr rfl fun j _ => ?_
    congr 1
    funext i
    simp [Pi.single_apply, eq_comm]
  conv_lhs => rw [h]
  rw [map_sum, Finset.sum_apply]
  exact Finset.sum_congr rfl fun j _ => by
    rw [_root_.map_smul, Pi.smul_apply, smul_eq_mul]

theorem relCompact_ball (y0 : PlaneCoord) {a b : ℝ} (ha : 0 < a) (hab : a < b) :
    IsChartRelCompact (ball y0 a) (ball y0 b) := by
  have h : closure (ball y0 a) = closedBall y0 a := closure_ball _ ha.ne'
  exact ⟨by rw [h]; exact isCompact_closedBall _ _, by rw [h]; exact closedBall_subset_ball hab⟩

set_option maxHeartbeats 2000000 in
/-- The perturbed coefficient `A (f y) + D (Λ (f y)) ∘ P (f y)` is close to `A (fa y)` as a
multiplier from the disc of radius `r/2` to the disc of radius `r/4`, when `f` is close to `fa` on
the disc of radius `r` and `D` is small in `C^m` on a compact set. -/
theorem core (hl : FloerLocalMultiplierContinuity) (hc : FloerUniformCompositionBound)
    {N d m : ℕ} (hm : 4 ≤ m) {G : Type} [NormedAddCommGroup G] [NormedSpace ℝ G]
    (y0 : PlaneCoord) {r : ℝ} (hr : 0 < r)
    (fa : PlaneCoord → Fin N → ℝ) (hfa : ContinuousOn fa (ball y0 r))
    (hfas : ∀ i, IsChartSobolev (ball y0 r) m 2 (fun y => fa y i))
    (W : Set (Fin N → ℝ)) (hW : IsOpen W) (hfaW : ∀ y ∈ closedBall y0 (3 * r / 4), fa y ∈ W)
    (A : (Fin N → ℝ) → (Fin d → ℝ) →L[ℝ] (Fin d → ℝ)) (hA : ContDiffOn ℝ ∞ A W)
    (P : (Fin N → ℝ) → (Fin d → ℝ) →L[ℝ] (Fin d → ℝ)) (hP : ContDiffOn ℝ ∞ P W)
    (Λ : (Fin N → ℝ) →L[ℝ] G) (Ω : Set G) (hΩ : IsOpen Ω) (hWΩ : ∀ F ∈ W, Λ F ∈ Ω)
    (ε : ℝ) (hε : 0 < ε) :
    ∃ (η δ : ℝ) (K : Set G), 0 < η ∧ 0 < δ ∧ IsCompact K ∧ K ⊆ Ω ∧
      ∀ (f : PlaneCoord → Fin N → ℝ) (D : G → (Fin d → ℝ) →L[ℝ] (Fin d → ℝ)),
        ContinuousOn f (ball y0 r) →
        (∀ i, IsChartSobolev (ball y0 r) m 2 (fun y => f y i - fa y i)) →
        (∑ i, chartSobolevENorm (ball y0 r) m 2 (fun y => f y i - fa y i)) ≤ ENNReal.ofReal η →
        ContDiffOn ℝ ∞ D Ω →
        (∀ j : Fin d, ∀ n ≤ m, ∀ z ∈ K,
          ‖iteratedFDeriv ℝ n (fun z => D z (Pi.single j 1)) z‖ ≤ δ) →
        ∀ g : PlaneCoord → Fin d → ℝ, (∀ i, IsChartSobolev (ball y0 (r / 2)) m 2 (fun y => g y i)) →
          (∀ i, IsChartSobolev (ball y0 (r / 4)) m 2 (fun y =>
            (A (f y) (g y) + D (Λ (f y)) (P (f y) (g y)) - A (fa y) (g y)) i)) ∧
          (∑ i, chartSobolevENorm (ball y0 (r / 4)) m 2 (fun y =>
            (A (f y) (g y) + D (Λ (f y)) (P (f y) (g y)) - A (fa y) (g y)) i)) ≤
            ENNReal.ofReal ε * ∑ i, chartSobolevENorm (ball y0 (r / 2)) m 2 (fun y => g y i) := by
  have hB78 : closedBall y0 (3 * r / 4) ⊆ ball y0 (7 * r / 8) :=
    closedBall_subset_ball (by linarith)
  have h78 : ball y0 (7 * r / 8) ⊆ ball y0 r := ball_subset_ball (by linarith)
  have h34 : ball y0 (3 * r / 4) ⊆ ball y0 r := ball_subset_ball (by linarith)
  have h2 : ball y0 (r / 2) ⊆ ball y0 r := ball_subset_ball (by linarith)
  have h23 : ball y0 (r / 2) ⊆ ball y0 (3 * r / 4) := ball_subset_ball (by linarith)
  have hcb : closedBall y0 (3 * r / 4) ⊆ ball y0 r := closedBall_subset_ball (by linarith)
  have himg : IsCompact (fa '' closedBall y0 (3 * r / 4)) :=
    (isCompact_closedBall _ _).image_of_continuousOn (hfa.mono hcb)
  obtain ⟨ρ, hρ, hρW⟩ := himg.exists_cthickening_subset_open hW
    (image_subset_iff.2 fun y hy => hfaW y hy)
  set KF : Set (Fin N → ℝ) := cthickening ρ (fa '' closedBall y0 (3 * r / 4)) with hKF
  have hKFc : IsCompact KF := himg.cthickening
  set I : Set ℝ := Icc (y0 0 - r) (y0 0 + r) with hI
  set K1 : Set (ℝ × (Fin N → ℝ)) := I ×ˢ KF with hK1
  have hK1c : IsCompact K1 := isCompact_Icc.prod hKFc
  have hsW : IsOpen (univ ×ˢ W : Set (ℝ × (Fin N → ℝ))) := isOpen_univ.prod hW
  have hK1W : K1 ⊆ univ ×ˢ W := fun p hp => ⟨mem_univ _, hρW hp.2⟩
  have hy0I : ∀ y ∈ ball y0 r, y 0 ∈ I := by
    intro y hy
    have h1 : |y 0 - y0 0| ≤ r := by
      have h2 : |(y - y0) 0| ≤ ‖y - y0‖ := by
        rw [EuclideanSpace.norm_eq]
        refine Real.abs_le_sqrt ?_
        simpa only [Real.norm_eq_abs, sq_abs] using Finset.single_le_sum
          (f := fun i : Fin 2 => ‖(y - y0) i‖ ^ 2) (fun _ _ => sq_nonneg _) (Finset.mem_univ 0)
      rw [mem_ball, dist_eq_norm] at hy
      rw [PiLp.sub_apply] at h2
      exact h2.trans hy.le
    have h3 := abs_le.1 h1
    exact ⟨by linarith [h3.1], by linarith [h3.2]⟩
  -- the Sobolev embedding
  obtain ⟨Ce, hCe, hemb⟩ := FloerEndMap.Topo.embed (k := m) (U := ball y0 r)
    (V := ball y0 (7 * r / 8)) isOpen_ball isOpen_ball
    (relCompact_ball y0 (by linarith) (by linarith)) hm
  have hfin : ∀ (V : Set PlaneCoord), IsOpen V → V ⊆ ball y0 r →
      (∑ i, chartSobolevENorm V m 2 (fun y => fa y i)) ≠ ⊤ := fun V hV hsub =>
    ENNReal.sum_ne_top.2 fun i _ => enorm_ne hV (sob_res hV hsub (hfas i))
  -- the fixed part of the coefficient
  have hA1 : ContDiffOn ℝ ∞ (fun p : ℝ × (Fin N → ℝ) => A p.2) (univ ×ˢ W) :=
    hA.comp contDiffOn_snd fun p hp => hp.2
  obtain ⟨η1, hη1, h1⟩ := hl N d d m hm (ball y0 (r / 2)) (ball y0 (r / 4)) isOpen_ball
    isOpen_ball (relCompact_ball y0 (by linarith) (by linarith)) (univ ×ˢ W) K1 hsW hK1c hK1W _ hA1
    _ (hfin _ isOpen_ball h2) (ε / 2) (by linarith)
  -- the composition bound
  set R' : ℝ≥0∞ := (∑ i, chartSobolevENorm (ball y0 (3 * r / 4)) m 2 (fun y => fa y i)) + 1
    with hR'
  have hR'top : R' ≠ ⊤ :=
    ENNReal.add_ne_top.2 ⟨hfin _ isOpen_ball h34, ENNReal.one_ne_top⟩
  obtain ⟨Cc, hCc, hcomp⟩ := hc N m hm (ball y0 (3 * r / 4)) (ball y0 (r / 2)) isOpen_ball
    isOpen_ball (relCompact_ball y0 (by linarith) (by linarith)) K1 hK1c R' hR'top
  -- the linear multiplier
  have hΛ : ContDiffOn ℝ ∞ (fun p : ℝ × (Fin (d * d) → ℝ) => entryLin d p.2) univ :=
    ((entryLin d).contDiff.comp contDiff_snd).contDiffOn
  set K2 : Set (ℝ × (Fin (d * d) → ℝ)) := I ×ˢ closedBall 0 1 with hK2
  have hK2c : IsCompact K2 := isCompact_Icc.prod (isCompact_closedBall _ _)
  obtain ⟨η2, hη2, h3⟩ := hl (d * d) d d m hm (ball y0 (r / 2)) (ball y0 (r / 4)) isOpen_ball
    isOpen_ball (relCompact_ball y0 (by linarith) (by linarith)) univ K2 isOpen_univ hK2c
    (subset_univ _) _ hΛ 0 ENNReal.zero_ne_top (ε / 2) (by linarith)
  -- bounds for the fixed factor
  have hcs : ∀ l j : Fin d,
      ContDiffOn ℝ ∞ (fun p : ℝ × (Fin N → ℝ) => P p.2 (Pi.single j 1) l) (univ ×ˢ W) := by
    intro l j
    have h4 : ContDiffOn ℝ ∞ (fun p : ℝ × (Fin N → ℝ) => P p.2 (Pi.single j 1)) (univ ×ˢ W) :=
      (hP.comp contDiffOn_snd fun p hp => hp.2).clm_apply contDiffOn_const
    exact contDiffOn_pi.1 h4 l
  have hbd : ∀ (l j : Fin d) (n : ℕ), ∃ B : ℝ, ∀ z ∈ K1,
      ‖iteratedFDeriv ℝ n (fun p : ℝ × (Fin N → ℝ) => P p.2 (Pi.single j 1) l) z‖ ≤ B := by
    intro l j n
    have h4 : ContinuousOn (iteratedFDerivWithin ℝ n
        (fun p : ℝ × (Fin N → ℝ) => P p.2 (Pi.single j 1) l) (univ ×ˢ W)) (univ ×ˢ W) :=
      (hcs l j).continuousOn_iteratedFDerivWithin (nat_le_smooth _) hsW.uniqueDiffOn
    obtain ⟨B, hB⟩ := hK1c.exists_bound_of_continuousOn (h4.mono hK1W)
    exact ⟨B, fun z hz => by
      rw [← iteratedFDerivWithin_of_isOpen n hsW (hK1W hz)]
      exact hB z hz⟩
  choose Bf hBf using hbd
  set B : ℝ := ∑ l : Fin d, ∑ j : Fin d, ∑ n ∈ Finset.range (m + 1), |Bf l j n| with hBdef
  have hB0 : 0 ≤ B := Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ =>
    Finset.sum_nonneg fun _ _ => abs_nonneg _
  have hBle : ∀ (l j : Fin d), ∀ n ≤ m, ∀ z ∈ K1,
      ‖iteratedFDeriv ℝ n (fun p : ℝ × (Fin N → ℝ) => P p.2 (Pi.single j 1) l) z‖ ≤ B := by
    intro l j n hn z hz
    refine (hBf l j n z hz).trans ((le_abs_self _).trans ?_)
    refine le_trans ?_ (Finset.single_le_sum
      (f := fun l => ∑ j : Fin d, ∑ n ∈ Finset.range (m + 1), |Bf l j n|)
      (fun _ _ => Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => abs_nonneg _)
      (Finset.mem_univ l))
    refine le_trans ?_ (Finset.single_le_sum
      (f := fun j => ∑ n ∈ Finset.range (m + 1), |Bf l j n|)
      (fun _ _ => Finset.sum_nonneg fun _ _ => abs_nonneg _) (Finset.mem_univ j))
    exact Finset.single_le_sum (f := fun n => |Bf l j n|) (fun _ _ => abs_nonneg _)
      (Finset.mem_range.2 (Nat.lt_succ_of_le hn))
  set L2 : ℝ × (Fin N → ℝ) →L[ℝ] G := Λ.comp (ContinuousLinearMap.snd ℝ ℝ (Fin N → ℝ)) with hL2
  set E : ℝ := d * 2 ^ m * B * (max 1 ‖L2‖) ^ m with hE
  have hE0 : 0 ≤ E := by
    have : 0 ≤ max 1 ‖L2‖ := le_trans zero_le_one (le_max_left _ _)
    positivity
  set Q : ℝ := (d : ℝ) * d * Cc * E with hQ
  have hQ0 : 0 ≤ Q := by positivity
  set δ : ℝ := min (1 / (E + 1)) (η2 / (Q + 1)) with hδdef
  have hδ : 0 < δ := lt_min (by positivity) (div_pos hη2 (by linarith))
  have hEδ : E * δ ≤ 1 := by
    refine (mul_le_mul_of_nonneg_left (min_le_left _ _) hE0).trans ?_
    rw [mul_one_div, div_le_one (by linarith)]
    linarith
  have hQδ : Q * δ ≤ η2 := by
    refine (mul_le_mul_of_nonneg_left (min_le_right _ _) hQ0).trans ?_
    rw [mul_div_assoc', div_le_iff₀ (by linarith)]
    nlinarith [hη2.le]
  set η : ℝ := min (min η1 1) (ρ / (Ce + 1)) with hηdef
  have hη : 0 < η := lt_min (lt_min hη1 one_pos) (div_pos hρ (by linarith))
  refine ⟨η, δ, L2 '' K1, hη, hδ, hK1c.image L2.continuous, ?_, ?_⟩
  · rintro z ⟨p, hp, rfl⟩
    exact hWΩ _ (hρW hp.2)
  intro f D hf hfs hfsm hD hDsm g hg
  -- `f` stays in the compact set
  have hfK : ∀ y ∈ ball y0 (3 * r / 4), f y ∈ KF := by
    intro y hy
    have hycb : y ∈ closedBall y0 (3 * r / 4) := ball_subset_closedBall hy
    refine mem_cthickening_of_dist_le (f y) (fa y) ρ _ (mem_image_of_mem _ hycb) ?_
    rw [dist_eq_norm, pi_norm_le_iff_of_nonneg hρ.le]
    intro i
    have h4 : chartSobolevENorm (ball y0 r) m 2 (fun y => f y i - fa y i) ≤
        ENNReal.ofReal η :=
      (Finset.single_le_sum (f := fun i => chartSobolevENorm (ball y0 r) m 2
        (fun y => f y i - fa y i)) (fun _ _ => zero_le _) (Finset.mem_univ i)).trans hfsm
    have h5 := hemb (fun y => f y i - fa y i)
      (((continuous_apply i).comp_continuousOn hf).sub
        ((continuous_apply i).comp_continuousOn hfa)) η hη.le h4 y (hB78 hycb)
    rw [Pi.sub_apply, Real.norm_eq_abs]
    refine h5.trans ?_
    have h6 : η ≤ ρ / (Ce + 1) := min_le_right _ _
    have h7 : Ce * (ρ / (Ce + 1)) ≤ ρ := by
      rw [mul_div_assoc', div_le_iff₀ (by linarith)]
      nlinarith
    exact (mul_le_mul_of_nonneg_left h6 hCe.le).trans h7
  have hfsob : ∀ i, IsChartSobolev (ball y0 r) m 2 (fun y => f y i) := by
    intro i
    have h4 := sob_add isOpen_ball (hfas i) (hfs i)
    simpa only [add_sub_cancel] using h4
  have hsmall : ∀ (V : Set PlaneCoord), IsOpen V → V ⊆ ball y0 r →
      (∑ i, chartSobolevENorm V m 2 (fun y => f y i - fa y i)) ≤ ENNReal.ofReal η := by
    intro V hV hsub
    exact (Finset.sum_le_sum fun i _ => enorm_res isOpen_ball hV hsub (hfs i)).trans hfsm
  have hR'f : (∑ i, chartSobolevENorm (ball y0 (3 * r / 4)) m 2 (fun y => f y i)) ≤ R' := by
    have h4 : ∀ i, chartSobolevENorm (ball y0 (3 * r / 4)) m 2 (fun y => f y i) ≤
        chartSobolevENorm (ball y0 (3 * r / 4)) m 2 (fun y => fa y i) +
          chartSobolevENorm (ball y0 (3 * r / 4)) m 2 (fun y => f y i - fa y i) := by
      intro i
      have h5 := enorm_add isOpen_ball (sob_res isOpen_ball h34 (hfas i))
        (sob_res isOpen_ball h34 (hfs i))
      simpa only [add_sub_cancel] using h5
    refine (Finset.sum_le_sum fun i _ => h4 i).trans ?_
    rw [Finset.sum_add_distrib]
    refine add_le_add le_rfl ((hsmall _ isOpen_ball h34).trans ?_)
    rw [← ENNReal.ofReal_one]
    exact ENNReal.ofReal_le_ofReal ((min_le_left _ _).trans (min_le_right _ _))
  -- the entries of the perturbation
  set H : Fin d → Fin d → ℝ × (Fin N → ℝ) → ℝ :=
    fun i j p => D (Λ p.2) (P p.2 (Pi.single j 1)) i with hHdef
  have hHs : ∀ i j, ContDiffOn ℝ ∞ (H i j) (univ ×ˢ W) := by
    intro i j
    have h4 : ContDiffOn ℝ ∞ (fun p : ℝ × (Fin N → ℝ) => D (Λ p.2)) (univ ×ˢ W) :=
      hD.comp L2.contDiff.contDiffOn fun p hp => hWΩ _ hp.2
    have h5 : ContDiffOn ℝ ∞ (fun p : ℝ × (Fin N → ℝ) => P p.2 (Pi.single j 1)) (univ ×ˢ W) :=
      (hP.comp contDiffOn_snd fun p hp => hp.2).clm_apply contDiffOn_const
    exact contDiffOn_pi.1 (h4.clm_apply h5) i
  have hDl : ∀ i l : Fin d, ContDiffOn ℝ ∞ (fun z => D z (Pi.single l 1) i) Ω := fun i l =>
    contDiffOn_pi.1 (hD.clm_apply contDiffOn_const) i
  have hHb : ∀ i j, ∀ n ≤ m, ∀ z ∈ K1, ‖iteratedFDeriv ℝ n (H i j) z‖ ≤ E * δ := by
    intro i j n hn z hz
    have hsplit : H i j = fun p => ∑ l, P p.2 (Pi.single j 1) l * D (L2 p) (Pi.single l 1) i := by
      funext p
      exact clm_apply_eq_sum (D (Λ p.2)) (P p.2 (Pi.single j 1)) i
    rw [hsplit]
    have h4 := sum_mul_deriv_bound (d := d) (m := m) (B := B) (H := (max 1 ‖L2‖) ^ m * δ)
      (c := fun l p => P p.2 (Pi.single j 1) l) (h := fun l p => D (L2 p) (Pi.single l 1) i)
      hsW hK1W (fun l => hcs l j)
      (fun l => (hDl i l).comp L2.contDiff.contDiffOn fun p hp => hWΩ _ hp.2) hB0
      (fun l => hBle l j) (fun l k hk w hw => by
        have hw' : L2 w ∈ Ω := hWΩ _ (hρW hw.2)
        refine comp_deriv_bound (u := fun z => D z (Pi.single l 1) i) hΩ L2 (hDl i l) hk hw' ?_
        have h5 := hDsm l k hk (L2 w) (mem_image_of_mem _ hw)
        have h6 : ContDiffAt ℝ k (fun z => D z (Pi.single l 1)) (L2 w) :=
          ((hD.clm_apply contDiffOn_const).contDiffAt (hΩ.mem_nhds hw')).of_le
            (nat_le_smooth _)
        have h7 : iteratedFDeriv ℝ k (fun z => D z (Pi.single l 1) i) (L2 w) =
            (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin d => ℝ) i).compContinuousMultilinearMap
              (iteratedFDeriv ℝ k (fun z => D z (Pi.single l 1)) (L2 w)) :=
          (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin d => ℝ) i).iteratedFDeriv_comp_left
            h6 le_rfl
        rw [h7]
        refine (ContinuousLinearMap.norm_compContinuousMultilinearMap_le _ _).trans ?_
        have h8 : ‖ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin d => ℝ) i‖ ≤ 1 :=
          ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun v => by
            rw [one_mul]; exact norm_le_pi_norm v i
        exact (mul_le_mul h8 h5 (norm_nonneg _) zero_le_one).trans (one_mul _).le) n hn z hz
    refine h4.trans (le_of_eq ?_)
    rw [hE]
    ring
  have hyK1 : ∀ y ∈ ball y0 (3 * r / 4), (y 0, f y) ∈ K1 := fun y hy =>
    ⟨hy0I y (h34 hy), hfK y hy⟩
  have hHcomp : ∀ i j, IsChartSobolev (ball y0 (r / 2)) m 2 (fun y => H i j (y 0, f y)) ∧
      chartSobolevENorm (ball y0 (r / 2)) m 2 (fun y => H i j (y 0, f y)) ≤
        ENNReal.ofReal (Cc * (E * δ)) := by
    intro i j
    exact hcomp (univ ×ˢ W) hsW hK1W (H i j) (hHs i j) (E * δ) (mul_nonneg hE0 hδ.le) (hHb i j)
      f (hf.mono h34) hyK1 hR'f
  -- the linear multiplier applied to the entries
  set C : PlaneCoord → Fin (d * d) → ℝ :=
    fun y k => H (finProdFinEquiv.symm k).1 (finProdFinEquiv.symm k).2 (y 0, f y) with hCdef
  have hy01 : ∀ y : PlaneCoord, Continuous fun y : PlaneCoord => y 0 := fun _ =>
    FloerEndMap.Tube.cont0
  have hCc' : ContinuousOn C (ball y0 (r / 2)) := by
    refine continuousOn_pi.2 fun k => ?_
    refine (hHs _ _).continuousOn.comp (f := fun y : PlaneCoord => (y 0, f y))
      (FloerEndMap.Tube.cont0.continuousOn.prod (hf.mono h2)) fun y hy => ?_
    exact hK1W (hyK1 y (h23 hy))
  have hCK : ∀ y ∈ ball y0 (r / 2), (y 0, C y) ∈ K2 := by
    intro y hy
    refine ⟨hy0I y (h2 hy), ?_⟩
    rw [mem_closedBall_zero_iff, pi_norm_le_iff_of_nonneg zero_le_one]
    intro k
    have h4 := hHb (finProdFinEquiv.symm k).1 (finProdFinEquiv.symm k).2 0 (Nat.zero_le _)
      (y 0, f y) (hyK1 y (h23 hy))
    rw [norm_iteratedFDeriv_zero] at h4
    exact h4.trans hEδ
  have hCsob : ∀ k, IsChartSobolev (ball y0 (r / 2)) m 2 (fun y => C y k) := fun k =>
    (hHcomp _ _).1
  have hCsum : (∑ k, chartSobolevENorm (ball y0 (r / 2)) m 2 (fun y => C y k - 0)) ≤
      ENNReal.ofReal η2 := by
    simp only [sub_zero]
    refine (Finset.sum_le_sum fun k _ => (hHcomp (finProdFinEquiv.symm k).1
      (finProdFinEquiv.symm k).2).2).trans ?_
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
      ← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (Nat.cast_nonneg _)]
    refine ENNReal.ofReal_le_ofReal (le_trans (le_of_eq ?_) hQδ)
    rw [hQ]
    push_cast
    ring
  have hterm2 := h3 C (fun _ _ => 0) g hCc' continuousOn_const hCK
    (fun y hy => ⟨hy0I y (h2 hy), mem_closedBall_self zero_le_one⟩)
    (le_of_eq (Finset.sum_eq_zero fun _ _ => FloerEndMap.Topo.enorm_zero _)) hCsum hg
  -- the fixed part
  have hterm1 := h1 f fa g (hf.mono h2) (hfa.mono h2) (fun y hy => hyK1 y (h23 hy))
    (fun y hy => ⟨hy0I y (h2 hy), self_subset_cthickening _
      (mem_image_of_mem _ (ball_subset_closedBall (h23 hy)))⟩)
    le_rfl ((hsmall _ isOpen_ball h2).trans
      (ENNReal.ofReal_le_ofReal ((min_le_left _ _).trans (min_le_left _ _)))) hg
  have hsum : ∀ i : Fin d, (fun y => (A (f y) (g y) + D (Λ (f y)) (P (f y) (g y)) -
        A (fa y) (g y)) i) =
      fun y => ((A (f y) - A (fa y)) (g y)) i + ((entryLin d (C y) - entryLin d 0) (g y)) i := by
    intro i
    funext y
    have h4 : D (Λ (f y)) (P (f y) (g y)) i = entryLin d (C y) (g y) i := by
      rw [entryLin_apply]
      have h5 : D (Λ (f y)) (P (f y) (g y)) i =
          ((D (Λ (f y))).comp (P (f y))) (g y) i := rfl
      rw [h5, clm_apply_eq_sum]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [mul_comm]
      simp only [hCdef, Equiv.symm_apply_apply]
      rfl
    have h6 : entryLin d (0 : Fin (d * d) → ℝ) = 0 := _root_.map_zero _
    rw [h6, sub_zero, ContinuousLinearMap.sub_apply, Pi.sub_apply, Pi.sub_apply, Pi.add_apply,
      h4]
    ring
  refine ⟨fun i => ?_, ?_⟩
  · rw [hsum i]
    exact sob_add isOpen_ball (hterm1.1 i) (hterm2.1 i)
  · have h4 : ∀ i : Fin d, chartSobolevENorm (ball y0 (r / 4)) m 2 (fun y =>
          (A (f y) (g y) + D (Λ (f y)) (P (f y) (g y)) - A (fa y) (g y)) i) ≤
        chartSobolevENorm (ball y0 (r / 4)) m 2 (fun y => ((A (f y) - A (fa y)) (g y)) i) +
          chartSobolevENorm (ball y0 (r / 4)) m 2
            (fun y => ((entryLin d (C y) - entryLin d 0) (g y)) i) := by
      intro i
      rw [hsum i]
      exact enorm_add isOpen_ball (hterm1.1 i) (hterm2.1 i)
    refine (Finset.sum_le_sum fun i _ => h4 i).trans ?_
    rw [Finset.sum_add_distrib]
    refine (add_le_add hterm1.2 hterm2.2).trans (le_of_eq ?_)
    rw [← add_mul, ← ENNReal.ofReal_add (by linarith) (by linarith), add_halves]

end ImplicitAtlas.Impl.Full.XP.Completion.FredholmAnalysis.FloerLinearization.Continuity.Norms.TgtPatch
