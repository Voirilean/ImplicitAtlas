import Mathlib

/-!
# Linear in one variable, `C^l` in the other

Pardon, arXiv:1309.2370v6, (B.1.7)–(B.1.8): a map `g (ξ, y)` which is linear in `ξ`, of class
`C^l` in `y`, with derivative bounds in `y` locally uniform in `ξ`, is jointly of class `C^l`.

The operator `A y = (ξ ↦ g (ξ, y))` is of class `C^l` when the bounds are available up to order
`l + 1`, and the joint derivative of `g` is `(δ, h) ↦ A y δ + D_y g (ξ, y) h`.
-/

noncomputable section
namespace ImplicitAtlas.Impl.Full.XP.TerminalAnalysis.RecoveredFredholm.SectionMoving.LinearParameter

open Set Metric Filter Asymptotics
open scoped Topology

universe u v w

variable {E₁ : Type u} {E₂ : Type v} [NormedAddCommGroup E₁] [NormedSpace ℝ E₁]
  [NormedAddCommGroup E₂] [NormedSpace ℝ E₂]

/-- The hypotheses of the lemma, at order `l`. -/
structure Hyp {G : Type w} [NormedAddCommGroup G] [NormedSpace ℝ G] (U : Set E₂) (l : ℕ)
    (g : E₁ × E₂ → G) : Prop where
  add : ∀ y ∈ U, ∀ ξ η : E₁, g (ξ + η, y) = g (ξ, y) + g (η, y)
  smul : ∀ y ∈ U, ∀ (c : ℝ) (ξ : E₁), g (c • ξ, y) = c • g (ξ, y)
  smooth : ∀ ξ : E₁, ContDiffOn ℝ l (fun y => g (ξ, y)) U
  bound : ∀ y₀ ∈ U, ∃ ε > 0, ∃ C > 0, closedBall y₀ ε ⊆ U ∧
    ∀ ξ : E₁, ∀ j ≤ l, ∀ y ∈ closedBall y₀ ε,
      ‖iteratedFDeriv ℝ j (fun y => g (ξ, y)) y‖ ≤ C * ‖ξ‖

section Basic

variable {G : Type w} [NormedAddCommGroup G] [NormedSpace ℝ G]

/-- The derivative in the second variable. -/
def dSnd (g : E₁ × E₂ → G) : E₁ × E₂ → (E₂ →L[ℝ] G) :=
  fun p => fderiv ℝ (fun y => g (p.1, y)) p.2

open Classical in
/-- The operator `ξ ↦ g (ξ, y)`, when it is a bounded linear map. -/
def op (g : E₁ × E₂ → G) (y : E₂) : E₁ →L[ℝ] G :=
  if h : ∃ f : E₁ →L[ℝ] G, ∀ ξ, f ξ = g (ξ, y) then h.choose else 0

variable {U : Set E₂} {l : ℕ} {g : E₁ × E₂ → G}

theorem op_apply (h : Hyp U l g) {y : E₂} (hy : y ∈ U) (ξ : E₁) : op g y ξ = g (ξ, y) := by
  have hex : ∃ f : E₁ →L[ℝ] G, ∀ ξ, f ξ = g (ξ, y) := by
    obtain ⟨ε, hε, C, _, _, hB⟩ := h.bound y hy
    let f : E₁ →ₗ[ℝ] G :=
      { toFun := fun ξ => g (ξ, y)
        map_add' := fun a b => h.add y hy a b
        map_smul' := fun c a => h.smul y hy c a }
    refine ⟨f.mkContinuous C fun ξ => ?_, fun ξ => rfl⟩
    have h0 := hB ξ 0 (Nat.zero_le _) y (mem_closedBall_self hε.le)
    rwa [norm_iteratedFDeriv_zero] at h0
  unfold op
  rw [dif_pos hex]
  exact hex.choose_spec ξ

theorem differentiableAt_snd (h : Hyp U l g) (hU : IsOpen U) (hl : 1 ≤ l) (ξ : E₁) {y : E₂}
    (hy : y ∈ U) : DifferentiableAt ℝ (fun y => g (ξ, y)) y :=
  ((h.smooth ξ).contDiffAt (hU.mem_nhds hy)).differentiableAt (by exact_mod_cast hl)

omit [NormedAddCommGroup E₁] [NormedSpace ℝ E₁] in
/-- The derivative bounds of `dSnd g` are those of `g`, one order higher. -/
theorem norm_iteratedFDeriv_dSnd (ξ : E₁) (j : ℕ) (y : E₂) :
    ‖iteratedFDeriv ℝ j (fun y => dSnd g (ξ, y)) y‖ =
      ‖iteratedFDeriv ℝ (j + 1) (fun y => g (ξ, y)) y‖ := by
  have e : (fun y => dSnd g (ξ, y)) = fderiv ℝ (fun y => g (ξ, y)) := rfl
  rw [e]
  exact norm_iteratedFDeriv_fderiv

/-- The mean value estimate on a ball carrying first order bounds. -/
theorem lipschitz_ball (h : Hyp U l g) (hU : IsOpen U) (hl : 1 ≤ l) {y₀ : E₂} {ε C : ℝ}
    (hsub : closedBall y₀ ε ⊆ U)
    (hB : ∀ ξ : E₁, ∀ j ≤ l, ∀ y ∈ closedBall y₀ ε,
      ‖iteratedFDeriv ℝ j (fun y => g (ξ, y)) y‖ ≤ C * ‖ξ‖)
    (ξ : E₁) {y y' : E₂} (hy : y ∈ closedBall y₀ ε) (hy' : y' ∈ closedBall y₀ ε) :
    ‖g (ξ, y') - g (ξ, y)‖ ≤ C * ‖ξ‖ * ‖y' - y‖ := by
  refine (convex_closedBall y₀ ε).norm_image_sub_le_of_norm_fderiv_le (𝕜 := ℝ)
    (f := fun y => g (ξ, y)) (fun x hx => differentiableAt_snd h hU hl ξ (hsub hx))
    (fun x hx => ?_) hy hy'
  have h1 := hB ξ 1 hl x hx
  rwa [← norm_iteratedFDeriv_fderiv, norm_iteratedFDeriv_zero] at h1

end Basic

section Step

variable {G : Type w} [NormedAddCommGroup G] [NormedSpace ℝ G]
variable {U : Set E₂} {l : ℕ} {g : E₁ × E₂ → G}

theorem hyp_dSnd (h : Hyp U (l + 1) g) (hU : IsOpen U) : Hyp U l (dSnd g) := by
  have hd : ∀ ξ : E₁, ∀ y ∈ U, DifferentiableAt ℝ (fun y => g (ξ, y)) y := fun ξ y hy =>
    differentiableAt_snd h hU (Nat.succ_le_succ (Nat.zero_le _)) ξ hy
  refine ⟨fun y hy ξ η => ?_, fun y hy c ξ => ?_, fun ξ => ?_, fun y₀ hy₀ => ?_⟩
  · have e : (fun y => g (ξ + η, y)) =ᶠ[𝓝 y] fun y => g (ξ, y) + g (η, y) :=
      Filter.eventually_of_mem (hU.mem_nhds hy) fun z hz => h.add z hz ξ η
    show fderiv ℝ (fun y => g (ξ + η, y)) y =
      fderiv ℝ (fun y => g (ξ, y)) y + fderiv ℝ (fun y => g (η, y)) y
    rw [e.fderiv_eq]
    exact fderiv_add (hd ξ y hy) (hd η y hy)
  · have e : (fun y => g (c • ξ, y)) =ᶠ[𝓝 y] fun y => c • g (ξ, y) :=
      Filter.eventually_of_mem (hU.mem_nhds hy) fun z hz => h.smul z hz c ξ
    show fderiv ℝ (fun y => g (c • ξ, y)) y = c • fderiv ℝ (fun y => g (ξ, y)) y
    rw [e.fderiv_eq]
    exact fderiv_const_smul (hd ξ y hy) c
  · exact (h.smooth ξ).fderiv_of_isOpen hU (by push_cast; exact le_rfl)
  · obtain ⟨ε, hε, C, hC, hsub, hB⟩ := h.bound y₀ hy₀
    refine ⟨ε, hε, C, hC, hsub, fun ξ j hj y hy => ?_⟩
    rw [norm_iteratedFDeriv_dSnd]
    exact hB ξ (j + 1) (Nat.succ_le_succ hj) y hy

end Step

/-- Exchanging the two arguments of a family of bilinear operators preserves smoothness. -/
theorem contDiffOn_flip {E F H K : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [NormedAddCommGroup H] [NormedSpace ℝ H]
    [NormedAddCommGroup K] [NormedSpace ℝ K] {n : WithTop ℕ∞} {s : Set K}
    (f : K → (E →L[ℝ] F →L[ℝ] H)) (hf : ContDiffOn ℝ n f s) :
    ContDiffOn ℝ n (fun x => (f x).flip) s := by
  have hb : IsBoundedLinearMap ℝ (fun g : E →L[ℝ] F →L[ℝ] H => g.flip) :=
    IsLinearMap.with_bound ⟨fun _ _ => rfl, fun _ _ => rfl⟩ 1 (fun g => by
      rw [one_mul]; exact (ContinuousLinearMap.opNorm_flip g).le)
  have h1 : ContDiff ℝ n (fun g : E →L[ℝ] F →L[ℝ] H => g.flip) := hb.contDiff
  exact ContDiff.comp_contDiffOn (g := fun g : E →L[ℝ] F →L[ℝ] H => g.flip) (f := f) h1 hf

/-- With bounds up to order `l + 1`, the operator `y ↦ (ξ ↦ g (ξ, y))` is `C^l`. -/
theorem contDiffOn_op {U : Set E₂} (hU : IsOpen U) (l : ℕ) :
    ∀ {G : Type (max v w)} [NormedAddCommGroup G] [NormedSpace ℝ G] (g : E₁ × E₂ → G),
      Hyp U (l + 1) g → ContDiffOn ℝ l (op g) U := by
  induction l with
  | zero =>
    intro G _ _ g h
    rw [Nat.cast_zero, contDiffOn_zero]
    intro y₀ hy₀
    obtain ⟨ε, hε, C, hC, hsub, hB⟩ := h.bound y₀ hy₀
    have hlip : LipschitzOnWith C.toNNReal (op g) (closedBall y₀ ε) := by
      refine LipschitzOnWith.of_dist_le_mul fun y hy y' hy' => ?_
      rw [dist_eq_norm, dist_eq_norm, Real.coe_toNNReal C hC.le]
      refine ContinuousLinearMap.opNorm_le_bound _ (mul_nonneg hC.le (norm_nonneg _))
        fun ξ => ?_
      rw [ContinuousLinearMap.sub_apply, op_apply h (hsub hy), op_apply h (hsub hy')]
      refine (lipschitz_ball h hU le_rfl hsub hB ξ hy' hy).trans_eq ?_
      ring
    exact (hlip.continuousOn.continuousAt (closedBall_mem_nhds y₀ hε)).continuousWithinAt
  | succ l ih =>
    intro G _ _ g h
    have hd := hyp_dSnd h hU
    have hder : ∀ y ∈ U, HasFDerivAt (op g) (op (dSnd g) y).flip y := by
      intro y hy
      obtain ⟨ε, hε, C, hC, hsub, hB⟩ := h.bound y hy
      have hB' : ∀ ξ : E₁, ∀ j ≤ l + 1, ∀ z ∈ closedBall y ε,
          ‖iteratedFDeriv ℝ j (fun y => dSnd g (ξ, y)) z‖ ≤ C * ‖ξ‖ := by
        intro ξ j hj z hz
        rw [norm_iteratedFDeriv_dSnd]
        exact hB ξ (j + 1) (Nat.succ_le_succ hj) z hz
      refine ⟨isLittleOTVS_iff_isLittleO.mpr (isLittleO_iff.mpr fun c hc => ?_)⟩
      have hr : 0 < min ε (c / C) := lt_min hε (div_pos hc hC)
      refine Filter.eventually_of_mem (closedBall_mem_nhds y hr) fun y' hy' => ?_
      rw [mem_closedBall, dist_eq_norm] at hy'
      have hyε : y' ∈ closedBall y ε := by
        rw [mem_closedBall, dist_eq_norm]
        exact hy'.trans (min_le_left _ _)
      have hsmall : C * ‖y' - y‖ ≤ c := by
        have := hy'.trans (min_le_right _ _)
        rwa [le_div_iff₀ hC, mul_comm] at this
      refine ContinuousLinearMap.opNorm_le_bound _ (mul_nonneg hc.le (norm_nonneg _))
        fun ξ => ?_
      rw [ContinuousLinearMap.sub_apply, ContinuousLinearMap.sub_apply,
        ContinuousLinearMap.flip_apply, op_apply h (hsub hyε), op_apply h hy, op_apply hd hy]
      have hsmallball : closedBall y ‖y' - y‖ ⊆ closedBall y ε :=
        closedBall_subset_closedBall (hy'.trans (min_le_left _ _))
      have hmv : ‖g (ξ, y') - g (ξ, y) - dSnd g (ξ, y) (y' - y)‖ ≤
          (C * ‖ξ‖ * ‖y' - y‖) * ‖y' - y‖ := by
        refine (convex_closedBall y ‖y' - y‖).norm_image_sub_le_of_norm_fderiv_le' (𝕜 := ℝ)
          (f := fun y => g (ξ, y)) (φ := dSnd g (ξ, y))
          (fun z hz => differentiableAt_snd h hU (Nat.succ_le_succ (Nat.zero_le _)) ξ
            (hsub (hsmallball hz)))
          (fun z hz => ?_) (mem_closedBall_self (norm_nonneg _))
          (by rw [mem_closedBall, dist_eq_norm])
        have h1 := lipschitz_ball hd hU (Nat.succ_le_succ (Nat.zero_le _)) hsub hB' ξ
          (mem_closedBall_self hε.le) (hsmallball hz)
        refine h1.trans (mul_le_mul_of_nonneg_left ?_ (mul_nonneg hC.le (norm_nonneg _)))
        rwa [mem_closedBall, dist_eq_norm] at hz
      refine hmv.trans ?_
      calc (C * ‖ξ‖ * ‖y' - y‖) * ‖y' - y‖ = (C * ‖y' - y‖) * ‖y' - y‖ * ‖ξ‖ := by ring
        _ ≤ c * ‖y' - y‖ * ‖ξ‖ :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hsmall (norm_nonneg _))
            (norm_nonneg _)
    rw [Nat.cast_add, Nat.cast_one, contDiffOn_succ_iff_fderiv_of_isOpen hU]
    refine ⟨fun y hy => (hder y hy).differentiableAt.differentiableWithinAt,
      fun hω => by simp at hω, ?_⟩
    have hflip : ContDiffOn ℝ l (fun y => (op (dSnd g) y).flip) U := by
      have h1 := ih (dSnd g) hd
      exact contDiffOn_flip (op (dSnd g)) h1
    exact hflip.congr fun y hy => (hder y hy).fderiv

/-- The joint statement, for codomains in the universe stable under `E₂ →L[ℝ] ·`. -/
theorem contDiffOn_joint {U : Set E₂} (hU : IsOpen U) (l : ℕ) :
    ∀ {G : Type (max v w)} [NormedAddCommGroup G] [NormedSpace ℝ G] (g : E₁ × E₂ → G),
      Hyp U l g → ContDiffOn ℝ l g (Set.univ ×ˢ U) := by
  have hopen : IsOpen ((Set.univ : Set E₁) ×ˢ U) := isOpen_univ.prod hU
  induction l with
  | zero =>
    intro G _ _ g h
    rw [Nat.cast_zero, contDiffOn_zero]
    rintro ⟨ξ₀, y₀⟩ ⟨_, hy₀⟩
    refine ContinuousAt.continuousWithinAt ?_
    obtain ⟨ε, hε, C, hC, hsub, hB⟩ := h.bound y₀ hy₀
    have hnhds : ∀ᶠ p in 𝓝 (ξ₀, y₀), p.2 ∈ closedBall y₀ ε :=
      continuous_snd.continuousAt.preimage_mem_nhds (closedBall_mem_nhds y₀ hε)
    have h1 : Tendsto (fun p : E₁ × E₂ => g (p.1 - ξ₀, p.2)) (𝓝 (ξ₀, y₀)) (𝓝 0) := by
      refine squeeze_zero_norm' (a := fun p : E₁ × E₂ => C * ‖p.1 - ξ₀‖) ?_ ?_
      · refine hnhds.mono fun p hp => ?_
        have h0 := hB (p.1 - ξ₀) 0 (Nat.zero_le _) p.2 hp
        rwa [norm_iteratedFDeriv_zero] at h0
      · have : Continuous fun p : E₁ × E₂ => C * ‖p.1 - ξ₀‖ :=
          continuous_const.mul (continuous_fst.sub continuous_const).norm
        simpa using this.tendsto (ξ₀, y₀)
    have h2 : Tendsto (fun p : E₁ × E₂ => g (ξ₀, p.2)) (𝓝 (ξ₀, y₀)) (𝓝 (g (ξ₀, y₀))) := by
      have hc : ContinuousAt (fun y => g (ξ₀, y)) y₀ :=
        (h.smooth ξ₀).continuousOn.continuousAt (hU.mem_nhds hy₀)
      exact hc.tendsto.comp continuous_snd.continuousAt
    have h3 := h1.add h2
    rw [zero_add] at h3
    refine h3.congr' (hnhds.mono fun p hp => ?_)
    have h4 := h.add p.2 (hsub hp) (p.1 - ξ₀) ξ₀
    rw [sub_add_cancel] at h4
    exact h4.symm
  | succ l ih =>
    intro G _ _ g h
    have hd := hyp_dSnd h hU
    have hder : ∀ p ∈ (Set.univ : Set E₁) ×ˢ U, HasFDerivAt g
        ((op g p.2).comp (ContinuousLinearMap.fst ℝ E₁ E₂) +
          (dSnd g p).comp (ContinuousLinearMap.snd ℝ E₁ E₂)) p := by
      rintro ⟨ξ, y⟩ ⟨_, hy⟩
      obtain ⟨ε, hε, C, hC, hsub, hB⟩ := h.bound y hy
      refine ⟨isLittleOTVS_iff_isLittleO.mpr (isLittleO_iff.mpr fun c hc => ?_)⟩
      have hc2 : 0 < c / 2 := half_pos hc
      have hr : 0 < min ε (c / 2 / C) := lt_min hε (div_pos hc2 hC)
      have hy1 : ∀ᶠ p in 𝓝 (ξ, y), p.2 ∈ closedBall y (min ε (c / 2 / C)) :=
        continuous_snd.continuousAt.preimage_mem_nhds (closedBall_mem_nhds y hr)
      have hdiff : HasFDerivAt (fun y => g (ξ, y)) (dSnd g (ξ, y)) y :=
        (differentiableAt_snd h hU (Nat.succ_le_succ (Nat.zero_le _)) ξ hy).hasFDerivAt
      have ho := isLittleO_iff.mp (isLittleOTVS_iff_isLittleO.mp hdiff.1) hc2
      have hy2 : ∀ᶠ p in 𝓝 (ξ, y), ‖g (ξ, p.2) - g (ξ, y) - dSnd g (ξ, y) (p.2 - y)‖ ≤
          c / 2 * ‖p.2 - y‖ :=
        continuous_snd.continuousAt.eventually (p := fun z =>
          ‖g (ξ, z) - g (ξ, y) - dSnd g (ξ, y) (z - y)‖ ≤ c / 2 * ‖z - y‖) ho
      filter_upwards [hy1, hy2] with p hp1 hp2
      obtain ⟨ξ', y'⟩ := p
      dsimp only at hp1 hp2
      rw [mem_closedBall, dist_eq_norm] at hp1
      have hyε : y' ∈ closedBall y ε := by
        rw [mem_closedBall, dist_eq_norm]
        exact hp1.trans (min_le_left _ _)
      have hsmall : C * ‖y' - y‖ ≤ c / 2 := by
        have := hp1.trans (min_le_right _ _)
        rwa [le_div_iff₀ hC, mul_comm] at this
      have hsplit : g (ξ', y') = g (ξ' - ξ, y') + g (ξ, y') := by
        have h4 := h.add y' (hsub hyε) (ξ' - ξ) ξ
        rwa [sub_add_cancel] at h4
      have h1 : ‖g (ξ' - ξ, y') - g (ξ' - ξ, y)‖ ≤ c / 2 * ‖ξ' - ξ‖ := by
        refine (lipschitz_ball h hU (Nat.succ_le_succ (Nat.zero_le _)) hsub hB (ξ' - ξ)
          (mem_closedBall_self hε.le) hyε).trans ?_
        calc C * ‖ξ' - ξ‖ * ‖y' - y‖ = (C * ‖y' - y‖) * ‖ξ' - ξ‖ := by ring
          _ ≤ c / 2 * ‖ξ' - ξ‖ := mul_le_mul_of_nonneg_right hsmall (norm_nonneg _)
      have e : g (ξ', y') - g (ξ, y) -
            ((op g y).comp (ContinuousLinearMap.fst ℝ E₁ E₂) +
              (dSnd g (ξ, y)).comp (ContinuousLinearMap.snd ℝ E₁ E₂)) ((ξ', y') - (ξ, y)) =
          (g (ξ' - ξ, y') - g (ξ' - ξ, y)) +
            (g (ξ, y') - g (ξ, y) - dSnd g (ξ, y) (y' - y)) := by
        rw [ContinuousLinearMap.add_apply, ContinuousLinearMap.comp_apply,
          ContinuousLinearMap.comp_apply, Prod.mk_sub_mk, ContinuousLinearMap.coe_fst',
          ContinuousLinearMap.coe_snd', op_apply h hy, hsplit]
        abel
      rw [e]
      have hn1 : ‖ξ' - ξ‖ ≤ ‖((ξ', y') : E₁ × E₂) - (ξ, y)‖ := by
        rw [Prod.mk_sub_mk, Prod.norm_mk]
        exact le_max_left _ _
      have hn2 : ‖y' - y‖ ≤ ‖((ξ', y') : E₁ × E₂) - (ξ, y)‖ := by
        rw [Prod.mk_sub_mk, Prod.norm_mk]
        exact le_max_right _ _
      refine (norm_add_le _ _).trans ?_
      calc ‖g (ξ' - ξ, y') - g (ξ' - ξ, y)‖ +
            ‖g (ξ, y') - g (ξ, y) - dSnd g (ξ, y) (y' - y)‖
          ≤ c / 2 * ‖ξ' - ξ‖ + c / 2 * ‖y' - y‖ := add_le_add h1 hp2
        _ ≤ c / 2 * ‖((ξ', y') : E₁ × E₂) - (ξ, y)‖ +
              c / 2 * ‖((ξ', y') : E₁ × E₂) - (ξ, y)‖ :=
          add_le_add (mul_le_mul_of_nonneg_left hn1 hc2.le)
            (mul_le_mul_of_nonneg_left hn2 hc2.le)
        _ = c * ‖((ξ', y') : E₁ × E₂) - (ξ, y)‖ := by ring
    rw [Nat.cast_add, Nat.cast_one, contDiffOn_succ_iff_fderiv_of_isOpen hopen]
    refine ⟨fun p hp => (hder p hp).differentiableAt.differentiableWithinAt,
      fun hω => by simp at hω, ?_⟩
    have hA : ContDiffOn ℝ l (fun p : E₁ × E₂ => op g p.2) (Set.univ ×ˢ U) :=
      (contDiffOn_op.{u, v, w} hU l g h).comp contDiffOn_snd fun p hp => hp.2
    have hBc : ContDiffOn ℝ l (dSnd g) (Set.univ ×ˢ U) := ih (dSnd g) hd
    have hsum : ContDiffOn ℝ l (fun p : E₁ × E₂ =>
        (op g p.2).comp (ContinuousLinearMap.fst ℝ E₁ E₂) +
          (dSnd g p).comp (ContinuousLinearMap.snd ℝ E₁ E₂)) (Set.univ ×ˢ U) :=
      (hA.clm_comp contDiffOn_const).add (hBc.clm_comp contDiffOn_const)
    exact hsum.congr fun p hp => (hder p hp).fderiv

/-- **Linear in the first variable and `C^l` in the second, with bounds uniform in the first,
implies jointly `C^l`** (Pardon (B.1.7)–(B.1.8)). -/
theorem contDiffOn_of_linear_first {E₁ : Type u} {E₂ : Type v} {G : Type w}
    [NormedAddCommGroup E₁] [NormedSpace ℝ E₁] [NormedAddCommGroup E₂] [NormedSpace ℝ E₂]
    [NormedAddCommGroup G] [NormedSpace ℝ G] (U : Set E₂) (hU : IsOpen U) (l : ℕ)
    (g : E₁ × E₂ → G)
    (hadd : ∀ y ∈ U, ∀ ξ η : E₁, g (ξ + η, y) = g (ξ, y) + g (η, y))
    (hsmul : ∀ y ∈ U, ∀ (c : ℝ) (ξ : E₁), g (c • ξ, y) = c • g (ξ, y))
    (hsmooth : ∀ ξ : E₁, ContDiffOn ℝ l (fun y => g (ξ, y)) U)
    (hbound : ∀ y₀ ∈ U, ∃ ε > 0, ∃ C > 0, closedBall y₀ ε ⊆ U ∧
      ∀ ξ : E₁, ∀ j ≤ l, ∀ y ∈ closedBall y₀ ε,
        ‖iteratedFDeriv ℝ j (fun y => g (ξ, y)) y‖ ≤ C * ‖ξ‖) :
    ContDiffOn ℝ l g (Set.univ ×ˢ U) := by
  let e : ULift.{v} G ≃ₗᵢ[ℝ] G := LinearIsometryEquiv.ulift ℝ G
  set g' : E₁ × E₂ → ULift.{v} G := fun p => e.symm (g p) with hg'
  have h : Hyp U l g' := by
    refine ⟨fun y hy ξ η => ?_, fun y hy c ξ => ?_, fun ξ => ?_, fun y₀ hy₀ => ?_⟩
    · show e.symm (g (ξ + η, y)) = e.symm (g (ξ, y)) + e.symm (g (η, y))
      rw [hadd y hy, map_add]
    · show e.symm (g (c • ξ, y)) = c • e.symm (g (ξ, y))
      rw [hsmul y hy, _root_.map_smul]
    · exact e.symm.toContinuousLinearEquiv.contDiff.comp_contDiffOn (hsmooth ξ)
    · obtain ⟨ε, hε, C, hC, hsub, hB⟩ := hbound y₀ hy₀
      refine ⟨ε, hε, C, hC, hsub, fun ξ j hj y hy => ?_⟩
      have h1 : ‖iteratedFDeriv ℝ j (fun y => g' (ξ, y)) y‖ =
          ‖iteratedFDeriv ℝ j (fun y => g (ξ, y)) y‖ :=
        e.symm.norm_iteratedFDeriv_comp_left (fun y => g (ξ, y)) y j
      rw [h1]
      exact hB ξ j hj y hy
  have h2 := contDiffOn_joint.{u, v, w} hU l g' h
  have h3 := e.toContinuousLinearEquiv.contDiff.comp_contDiffOn h2
  refine h3.congr fun p _ => ?_
  exact (e.apply_symm_apply (g p)).symm

end ImplicitAtlas.Impl.Full.XP.TerminalAnalysis.RecoveredFredholm.SectionMoving.LinearParameter

end
