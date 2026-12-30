import ImplicitAtlas.Impl.Full.XP.Completion.HamiltonianFloer.NeckGap.AnalyticODE
import ImplicitAtlas.Specs.Full.AN.NeckDecay

/-!
# Global real-analytic fundamental matrix pair for periodic linear ODEs

For a finite-dimensional real normed space `V` and a globally real-analytic coefficient family
`Γ : ℝ → (V →L[ℝ] V)` (`ContDiff ℝ ⊤ Γ`), we establish:
1. Uniqueness of linear ODE solutions on open intervals via Gronwall's inequality.
2. Existence of a global real-analytic pair `Φ, Ψ : ℝ → (V →L[ℝ] V)` with
   `Φ' = -Γ ∘ Φ`, `Ψ' = Ψ ∘ Γ`, `Φ 0 = Ψ 0 = 1`, and `Ψ(t) ∘ Φ(t) = Φ(t) ∘ Ψ(t) = 1`.
3. When `Γ` is `1`-periodic, any `v ∈ V` with `Φ 1 v = v` generates a `1`-periodic real-analytic
   section `ξ(t) = Φ(t) v` in the kernel of `AN.asymptoticOperator J Γ`.
-/

noncomputable section

namespace ImplicitAtlas.Impl.Full.XP.Completion.HamiltonianFloer.NeckGap

open Filter Metric Set Topology
open scoped ContDiff

section Uniqueness

/-- Forward uniqueness for `w'(t) = L(t)(w(t))` on a closed interval `[c, d]`. -/
theorem linear_ode_zero_Icc {W : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W]
    {L : ℝ → (W →L[ℝ] W)} (hL : Continuous L) {c d : ℝ}
    {w : ℝ → W} (hw0 : w c = 0)
    (hw : ∀ t ∈ Icc c d, HasDerivAt w (L t (w t)) t) :
    ∀ t ∈ Icc c d, w t = 0 := by
  obtain ⟨K, hK⟩ := isCompact_Icc.exists_bound_of_continuousOn (hL.continuousOn (s := Icc c d))
  have hcont : ContinuousOn w (Icc c d) := fun t ht => (hw t ht).continuousAt.continuousWithinAt
  have hderiv : ∀ t ∈ Ico c d, HasDerivWithinAt w (L t (w t)) (Ici t) t :=
    fun t ht => (hw t (Ico_subset_Icc_self ht)).hasDerivWithinAt
  have h0 : ‖w c‖ ≤ 0 := by rw [hw0, norm_zero]
  have hbound : ∀ t ∈ Ico c d, ‖L t (w t)‖ ≤ max K 0 * ‖w t‖ + 0 := by
    intro t ht
    rw [add_zero]
    have hLt : ‖L t‖ ≤ K := hK t (Ico_subset_Icc_self ht)
    calc
      ‖L t (w t)‖ ≤ ‖L t‖ * ‖w t‖ := (L t).le_opNorm _
      _ ≤ K * ‖w t‖ := by gcongr
      _ ≤ max K 0 * ‖w t‖ := by gcongr; exact le_max_left K 0
  intro t ht
  have hgron := norm_le_gronwallBound_of_norm_deriv_right_le hcont hderiv h0 hbound t ht
  have hzero : gronwallBound 0 (max K 0) 0 (t - c) = 0 := by
    simp only [gronwallBound, zero_mul, add_zero, zero_add, zero_div, ite_self]
  rw [hzero] at hgron
  exact norm_le_zero_iff.mp hgron

/-- Uniqueness of solutions to `u'(t) = L(t)(u(t))` on an open interval `Ioo a b`. -/
theorem linear_ode_unique_Ioo {W : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W]
    {L : ℝ → (W →L[ℝ] W)} (hL : Continuous L) {a b t₀ : ℝ} (ht₀ : t₀ ∈ Ioo a b)
    {u v : ℝ → W} (huv0 : u t₀ = v t₀)
    (hu : ∀ t ∈ Ioo a b, HasDerivAt u (L t (u t)) t)
    (hv : ∀ t ∈ Ioo a b, HasDerivAt v (L t (v t)) t) :
    ∀ t ∈ Ioo a b, u t = v t := by
  let w : ℝ → W := fun t => u t - v t
  have hw0 : w t₀ = 0 := sub_eq_zero.mpr huv0
  have hw : ∀ t ∈ Ioo a b, HasDerivAt w (L t (w t)) t := by
    intro t ht
    have h1 := (hu t ht).sub (hv t ht)
    simpa only [w, map_sub] using h1
  intro t ht
  suffices hwt : w t = 0 from sub_eq_zero.mp hwt
  rcases le_total t₀ t with hle | hle
  · have hsub : Icc t₀ t ⊆ Ioo a b := fun s hs => ⟨lt_of_lt_of_le ht₀.1 hs.1, lt_of_le_of_lt hs.2 ht.2⟩
    exact linear_ode_zero_Icc hL hw0 (fun s hs => hw s (hsub hs)) t ⟨hle, le_rfl⟩
  · let wRev : ℝ → W := fun s => w (t₀ - s)
    let LRev : ℝ → (W →L[ℝ] W) := fun s => -L (t₀ - s)
    have hLRev : Continuous LRev := (hL.comp (continuous_const.sub continuous_id)).neg
    have hwRev0 : wRev 0 = 0 := by simp only [wRev, sub_zero, hw0]
    have hsub : Icc 0 (t₀ - t) ⊆ (fun s => t₀ - s) ⁻¹' Ioo a b := by
      intro s hs
      change a < t₀ - s ∧ t₀ - s < b
      exact ⟨by linarith only [ht.1, hs.2], by linarith only [ht₀.2, hs.1]⟩
    have hwRev : ∀ s ∈ Icc 0 (t₀ - t), HasDerivAt wRev (LRev s (wRev s)) s := by
      intro s hs
      have hsub_deriv : HasDerivAt (fun x : ℝ => t₀ - x) (-1) s := by
        simpa using (hasDerivAt_const s t₀).sub (hasDerivAt_id s)
      have hcomp := (hw (t₀ - s) (hsub hs)).scomp s hsub_deriv
      simpa only [wRev, LRev, Function.comp_def, neg_one_smul, ContinuousLinearMap.neg_apply] using
        hcomp
    have hzero := linear_ode_zero_Icc hLRev hwRev0 hwRev (t₀ - t) ⟨sub_nonneg.mpr hle, le_rfl⟩
    simpa only [wRev, sub_sub_cancel] using hzero

end Uniqueness

section FundamentalPair

variable {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V]

/-- On a finite-dimensional real normed space, a left-inverse continuous linear endomorphism is
also a right inverse. -/
theorem clm_comp_eq_one_comm [FiniteDimensional ℝ V] {A B : V →L[ℝ] V} (hBA : B.comp A = 1) :
    A.comp B = 1 := by
  have hinj : Function.Injective A := by
    intro x y hxy
    have h1 : (B.comp A) x = (B.comp A) y := by
      simp only [ContinuousLinearMap.comp_apply, hxy]
    simpa only [hBA, ContinuousLinearMap.one_apply] using h1
  have hsurj : Function.Surjective A :=
    (LinearMap.injective_iff_surjective (f := A.toLinearMap)).mp hinj
  ext v
  obtain ⟨w, rfl⟩ := hsurj v
  have hBw : B (A w) = w := by
    have := ContinuousLinearMap.ext_iff.mp hBA w
    simpa only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.one_apply] using this
  simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.one_apply, hBw]

/-- Left composition with `-Γ(t)` as a continuous linear operator on `V →L[ℝ] V`. -/
def leftNegComp (Γ : ℝ → (V →L[ℝ] V)) (t : ℝ) : (V →L[ℝ] V) →L[ℝ] (V →L[ℝ] V) :=
  ((ContinuousLinearMap.compL ℝ V V V).flip).flip (-Γ t)

/-- Right composition with `Γ(t)` as a continuous linear operator on `V →L[ℝ] V`. -/
def rightComp (Γ : ℝ → (V →L[ℝ] V)) (t : ℝ) : (V →L[ℝ] V) →L[ℝ] (V →L[ℝ] V) :=
  (ContinuousLinearMap.compL ℝ V V V).flip (Γ t)

private theorem contDiff_leftNegComp {Γ : ℝ → (V →L[ℝ] V)} (hΓ : ContDiff ℝ ⊤ Γ) :
    ContDiff ℝ ⊤ (leftNegComp Γ) :=
  (((ContinuousLinearMap.compL ℝ V V V).flip).flip).contDiff.comp hΓ.neg

private theorem contDiff_rightComp {Γ : ℝ → (V →L[ℝ] V)} (hΓ : ContDiff ℝ ⊤ Γ) :
    ContDiff ℝ ⊤ (rightComp Γ) :=
  ((ContinuousLinearMap.compL ℝ V V V).flip).contDiff.comp hΓ

/-- A fundamental pair `(Φ, Ψ)` on an open interval `Ioo a b` containing `0`. -/
private def IsFundPairOn (Γ : ℝ → (V →L[ℝ] V)) (a b : ℝ) (Φ Ψ : ℝ → (V →L[ℝ] V)) : Prop :=
  a < 0 ∧ 0 < b ∧ Φ 0 = 1 ∧ Ψ 0 = 1 ∧
    ∀ t ∈ Ioo a b,
      HasDerivAt Φ ((-Γ t).comp (Φ t)) t ∧
      HasDerivAt Ψ ((Ψ t).comp (Γ t)) t ∧
      AnalyticAt ℝ Φ t ∧
      AnalyticAt ℝ Ψ t

private theorem local_fund_pair_at [FiniteDimensional ℝ V] {Γ : ℝ → (V →L[ℝ] V)}
    (hΓ : ContDiff ℝ ⊤ Γ) (x : ℝ) :
    ∃ δ : ℝ, 0 < δ ∧
      ∃ Φx Ψx : ℝ → (V →L[ℝ] V),
        Φx x = 1 ∧ Ψx x = 1 ∧
        (∀ t ∈ Metric.ball x δ,
          HasDerivAt Φx ((-Γ t).comp (Φx t)) t ∧
          HasDerivAt Ψx ((Ψx t).comp (Γ t)) t ∧
          AnalyticAt ℝ Φx t ∧
          AnalyticAt ℝ Ψx t ∧
          (Ψx t).comp (Φx t) = 1 ∧
          (Φx t).comp (Ψx t) = 1) := by
  have hL1 : AnalyticAt ℝ (leftNegComp Γ) x :=
    (contDiff_leftNegComp hΓ).analyticOnNhd (s := Set.univ) x (mem_univ x)
  have hL2 : AnalyticAt ℝ (rightComp Γ) x :=
    (contDiff_rightComp hΓ).analyticOnNhd (s := Set.univ) x (mem_univ x)
  obtain ⟨δ₁, hδ₁, hsol₁⟩ := local_analytic_linear_ode hL1
  obtain ⟨δ₂, hδ₂, hsol₂⟩ := local_analytic_linear_ode hL2
  obtain ⟨Φx, hΦ0, hΦd, hΦa⟩ := hsol₁ 1
  obtain ⟨Ψx, hΨ0, hΨd, hΨa⟩ := hsol₂ 1
  set δ : ℝ := min δ₁ δ₂
  have hδ : 0 < δ := lt_min hδ₁ hδ₂
  have hsub₁ : Metric.ball x δ ⊆ Metric.ball x δ₁ := Metric.ball_subset_ball (min_le_left _ _)
  have hsub₂ : Metric.ball x δ ⊆ Metric.ball x δ₂ := Metric.ball_subset_ball (min_le_right _ _)
  have hball_eq : Metric.ball x δ = Ioo (x - δ) (x + δ) := Real.ball_eq_Ioo x δ
  have hprod_one : ∀ t ∈ Metric.ball x δ, (Ψx t).comp (Φx t) = 1 := by
    have huniq := linear_ode_unique_Ioo (L := fun _ : ℝ => (0 : (V →L[ℝ] V) →L[ℝ] (V →L[ℝ] V)))
      continuous_const (a := x - δ) (b := x + δ) (t₀ := x)
      (by constructor <;> linarith only [hδ])
      (u := fun t => (Ψx t).comp (Φx t)) (v := fun _ => (1 : V →L[ℝ] V))
      (by dsimp only; rw [hΨ0, hΦ0]; ext v; rfl)
      (fun t ht => by
        have ht' : t ∈ Metric.ball x δ := by rwa [hball_eq]
        have hdΦ : HasDerivAt Φx ((-Γ t).comp (Φx t)) t := by
          simpa only [leftNegComp, ContinuousLinearMap.flip_apply, ContinuousLinearMap.compL_apply]
            using hΦd t (hsub₁ ht')
        have hdΨ : HasDerivAt Ψx ((Ψx t).comp (Γ t)) t := by
          simpa only [rightComp, ContinuousLinearMap.flip_apply, ContinuousLinearMap.compL_apply]
            using hΨd t (hsub₂ ht')
        have hc := hdΨ.clm_comp hdΦ
        have hzero : ((Ψx t).comp (Γ t)).comp (Φx t) + (Ψx t).comp ((-Γ t).comp (Φx t)) = 0 := by
          ext v
          simp only [ContinuousLinearMap.add_apply, ContinuousLinearMap.comp_apply,
            ContinuousLinearMap.neg_apply, ContinuousLinearMap.zero_apply, map_neg, add_neg_cancel]
        simpa only [hzero, ContinuousLinearMap.zero_apply] using hc)
      (fun t _ => by simpa only [ContinuousLinearMap.zero_apply] using hasDerivAt_const t (1 : V →L[ℝ] V))
    intro t ht
    rw [hball_eq] at ht
    exact huniq t ht
  refine ⟨δ, hδ, Φx, Ψx, hΦ0, hΨ0, fun t ht => ?_⟩
  have h1 : (Ψx t).comp (Φx t) = 1 := hprod_one t ht
  refine ⟨?_, ?_, hΦa t (hsub₁ ht), hΨa t (hsub₂ ht), h1, clm_comp_eq_one_comm h1⟩
  · simpa only [leftNegComp, ContinuousLinearMap.flip_apply, ContinuousLinearMap.compL_apply]
      using hΦd t (hsub₁ ht)
  · simpa only [rightComp, ContinuousLinearMap.flip_apply, ContinuousLinearMap.compL_apply]
      using hΨd t (hsub₂ ht)

/-- Global existence and real-analyticity of the fundamental matrix pair `(Φ, Ψ)` on `ℝ`. -/
theorem exists_global_fundamental_pair [FiniteDimensional ℝ V] {Γ : ℝ → (V →L[ℝ] V)}
    (hΓ : ContDiff ℝ ⊤ Γ) :
    ∃ Φ Ψ : ℝ → (V →L[ℝ] V),
      ContDiff ℝ ⊤ Φ ∧ ContDiff ℝ ⊤ Ψ ∧
      Φ 0 = 1 ∧ Ψ 0 = 1 ∧
      (∀ t, HasDerivAt Φ ((-Γ t).comp (Φ t)) t) ∧
      (∀ t, HasDerivAt Ψ ((Ψ t).comp (Γ t)) t) ∧
      (∀ t, (Ψ t).comp (Φ t) = 1) ∧
      (∀ t, (Φ t).comp (Ψ t) = 1) := by
  have hL1_cont : Continuous (leftNegComp Γ) := (contDiff_leftNegComp hΓ).continuous
  have hL2_cont : Continuous (rightComp Γ) := (contDiff_rightComp hΓ).continuous
  let S : Set ℝ := {x : ℝ | ∃ a b Φ Ψ, x ∈ Ioo a b ∧ IsFundPairOn Γ a b Φ Ψ}
  have h0S : (0 : ℝ) ∈ S := by
    obtain ⟨δ, hδ, Φ₀, Ψ₀, hΦ0, hΨ0, hall⟩ := local_fund_pair_at hΓ 0
    refine ⟨-δ, δ, Φ₀, Ψ₀, ⟨by linarith only [hδ], hδ⟩, by linarith only [hδ], hδ, hΦ0, hΨ0, ?_⟩
    intro t ht
    have htb : t ∈ Metric.ball (0 : ℝ) δ := by
      rw [Real.ball_eq_Ioo, zero_sub, zero_add]
      exact ht
    obtain ⟨h1, h2, h3, h4, _, _⟩ := hall t htb
    exact ⟨h1, h2, h3, h4⟩
  have hS_open : IsOpen S := by
    rw [isOpen_iff_forall_mem_open]
    intro x ⟨a, b, Φ, Ψ, hx, hpair⟩
    exact ⟨Ioo a b, fun y hy => ⟨a, b, Φ, Ψ, hy, hpair⟩, isOpen_Ioo, hx⟩
  have hS_closed : IsClosed S := by
    rw [← closure_subset_iff_isClosed]
    intro x hx
    obtain ⟨δ, hδ, Φx, Ψx, _, _, hall⟩ := local_fund_pair_at hΓ x
    obtain ⟨t₁, ht₁S, ht₁_ball⟩ := Metric.mem_closure_iff.mp hx δ hδ
    rcases ht₁S with ⟨a, b, u, v, ht₁_ab, ha0, hb0, hu0, hv0, huv⟩
    have ht₁_b : t₁ ∈ Metric.ball x δ := by
      rwa [Metric.mem_ball, dist_comm]
    let C₁ : V →L[ℝ] V := (Ψx t₁).comp (u t₁)
    let C₂ : V →L[ℝ] V := (v t₁).comp (Φx t₁)
    let uLoc : ℝ → (V →L[ℝ] V) := fun t => (Φx t).comp C₁
    let vLoc : ℝ → (V →L[ℝ] V) := fun t => C₂.comp (Ψx t)
    have huLoc_t₁ : uLoc t₁ = u t₁ := by
      have hinv := (hall t₁ ht₁_b).2.2.2.2.2
      change (Φx t₁).comp ((Ψx t₁).comp (u t₁)) = u t₁
      rw [← ContinuousLinearMap.comp_assoc, hinv]
      ext w; rfl
    have hvLoc_t₁ : vLoc t₁ = v t₁ := by
      have hinv := (hall t₁ ht₁_b).2.2.2.2.2
      change ((v t₁).comp (Φx t₁)).comp (Ψx t₁) = v t₁
      rw [ContinuousLinearMap.comp_assoc, hinv]
      ext w; rfl
    have huLoc_deriv : ∀ t ∈ Metric.ball x δ, HasDerivAt uLoc ((-Γ t).comp (uLoc t)) t := by
      intro t ht
      have hd := ((hall t ht).1).clm_comp (hasDerivAt_const t C₁)
      simpa only [uLoc, ContinuousLinearMap.comp_zero, add_zero, ContinuousLinearMap.comp_assoc]
        using hd
    have hvLoc_deriv : ∀ t ∈ Metric.ball x δ, HasDerivAt vLoc ((vLoc t).comp (Γ t)) t := by
      intro t ht
      have hd := (hasDerivAt_const t C₂).clm_comp (hall t ht).2.1
      simpa only [vLoc, ContinuousLinearMap.zero_comp, zero_add, ContinuousLinearMap.comp_assoc]
        using hd
    have huLoc_ana : ∀ t ∈ Metric.ball x δ, AnalyticAt ℝ uLoc t := by
      intro t ht
      let Rmap : (V →L[ℝ] V) →L[ℝ] (V →L[ℝ] V) :=
        (ContinuousLinearMap.compL ℝ V V V).flip C₁
      have hR : AnalyticAt ℝ Rmap (Φx t) :=
        Rmap.contDiff.analyticOnNhd (s := Set.univ) (Φx t) (mem_univ _)
      exact hR.comp (hall t ht).2.2.1
    have hvLoc_ana : ∀ t ∈ Metric.ball x δ, AnalyticAt ℝ vLoc t := by
      intro t ht
      let Lmap : (V →L[ℝ] V) →L[ℝ] (V →L[ℝ] V) :=
        ((ContinuousLinearMap.compL ℝ V V V).flip).flip C₂
      have hL : AnalyticAt ℝ Lmap (Ψx t) :=
        Lmap.contDiff.analyticOnNhd (s := Set.univ) (Ψx t) (mem_univ _)
      exact hL.comp (hall t ht).2.2.2.1
    -- Agreement on the intersection `Ioo (max a (x - δ)) (min b (x + δ))`.
    have ht₁_Ioo : t₁ ∈ Ioo (x - δ) (x + δ) := by
      rwa [← Real.ball_eq_Ioo]
    have ht₁_inter : t₁ ∈ Ioo (max a (x - δ)) (min b (x + δ)) :=
      ⟨max_lt ht₁_ab.1 ht₁_Ioo.1, lt_min ht₁_ab.2 ht₁_Ioo.2⟩
    have hu_agree : ∀ t ∈ Ioo a b, t ∈ Metric.ball x δ → u t = uLoc t := by
      intro t ht1 ht2
      rw [Real.ball_eq_Ioo] at ht2
      have hmem : t ∈ Ioo (max a (x - δ)) (min b (x + δ)) :=
        ⟨max_lt ht1.1 ht2.1, lt_min ht1.2 ht2.2⟩
      exact linear_ode_unique_Ioo hL1_cont ht₁_inter huLoc_t₁.symm
        (fun s hs => by
          have hs1 : s ∈ Ioo a b := ⟨lt_of_le_of_lt (le_max_left _ _) hs.1,
            lt_of_lt_of_le hs.2 (min_le_left _ _)⟩
          simpa only [leftNegComp, ContinuousLinearMap.flip_apply, ContinuousLinearMap.compL_apply]
            using (huv s hs1).1)
        (fun s hs => by
          have hs2 : s ∈ Metric.ball x δ := by
            rw [Real.ball_eq_Ioo]
            exact ⟨lt_of_le_of_lt (le_max_right _ _) hs.1, lt_of_lt_of_le hs.2 (min_le_right _ _)⟩
          simpa only [leftNegComp, ContinuousLinearMap.flip_apply, ContinuousLinearMap.compL_apply]
            using huLoc_deriv s hs2)
        t hmem
    have hv_agree : ∀ t ∈ Ioo a b, t ∈ Metric.ball x δ → v t = vLoc t := by
      intro t ht1 ht2
      rw [Real.ball_eq_Ioo] at ht2
      have hmem : t ∈ Ioo (max a (x - δ)) (min b (x + δ)) :=
        ⟨max_lt ht1.1 ht2.1, lt_min ht1.2 ht2.2⟩
      exact linear_ode_unique_Ioo hL2_cont ht₁_inter hvLoc_t₁.symm
        (fun s hs => by
          have hs1 : s ∈ Ioo a b := ⟨lt_of_le_of_lt (le_max_left _ _) hs.1,
            lt_of_lt_of_le hs.2 (min_le_left _ _)⟩
          simpa only [rightComp, ContinuousLinearMap.flip_apply, ContinuousLinearMap.compL_apply]
            using (huv s hs1).2.1)
        (fun s hs => by
          have hs2 : s ∈ Metric.ball x δ := by
            rw [Real.ball_eq_Ioo]
            exact ⟨lt_of_le_of_lt (le_max_right _ _) hs.1, lt_of_lt_of_le hs.2 (min_le_right _ _)⟩
          simpa only [rightComp, ContinuousLinearMap.flip_apply, ContinuousLinearMap.compL_apply]
            using hvLoc_deriv s hs2)
        t hmem
    -- Glue on `Ioo (min a (x - δ)) (max b (x + δ))`.
    let uNew : ℝ → (V →L[ℝ] V) := fun t => if t ∈ Ioo a b then u t else uLoc t
    let vNew : ℝ → (V →L[ℝ] V) := fun t => if t ∈ Ioo a b then v t else vLoc t
    have h0_ab : (0 : ℝ) ∈ Ioo a b := ⟨ha0, hb0⟩
    have hx_union : x ∈ Ioo (min a (x - δ)) (max b (x + δ)) :=
      ⟨lt_of_le_of_lt (min_le_right _ _) (by linarith only [hδ]),
       lt_of_lt_of_le (by linarith only [hδ]) (le_max_right _ _)⟩
    have hunion_sub : Ioo (min a (x - δ)) (max b (x + δ)) ⊆ Ioo a b ∪ Metric.ball x δ := by
      intro t ht
      rw [Real.ball_eq_Ioo]
      by_cases hta : a < t
      · by_cases htb : t < b
        · exact Or.inl ⟨hta, htb⟩
        · push_neg at htb
          refine Or.inr ⟨?_, ?_⟩
          · linarith only [ht₁_ab.2, ht₁_Ioo.1, htb]
          · rcases lt_max_iff.mp ht.2 with h1 | h2
            · linarith only [h1, htb]
            · exact h2
      · push_neg at hta
        refine Or.inr ⟨?_, ?_⟩
        · rcases min_lt_iff.mp ht.1 with h1 | h2
          · linarith only [h1, hta]
          · exact h2
        · linarith only [ht₁_ab.1, ht₁_Ioo.2, hta]
    refine ⟨min a (x - δ), max b (x + δ), uNew, vNew, hx_union,
      lt_of_le_of_lt (min_le_left _ _) ha0,
      lt_of_lt_of_le hb0 (le_max_left _ _),
      by simp only [uNew, h0_ab, if_true, hu0],
      by simp only [vNew, h0_ab, if_true, hv0], ?_⟩
    intro t ht
    rcases hunion_sub ht with ht_ab | ht_ball
    · have hu_ev : uNew =ᶠ[𝓝 t] u :=
        Filter.eventuallyEq_iff_exists_mem.mpr
          ⟨Ioo a b, isOpen_Ioo.mem_nhds ht_ab, fun s hs => by simp only [uNew, hs, if_true]⟩
      have hv_ev : vNew =ᶠ[𝓝 t] v :=
        Filter.eventuallyEq_iff_exists_mem.mpr
          ⟨Ioo a b, isOpen_Ioo.mem_nhds ht_ab, fun s hs => by simp only [vNew, hs, if_true]⟩
      have hu_eq : uNew t = u t := by simp only [uNew, ht_ab, if_true]
      have hv_eq : vNew t = v t := by simp only [vNew, ht_ab, if_true]
      exact ⟨by rw [hu_eq]; exact (huv t ht_ab).1.congr_of_eventuallyEq hu_ev,
             by rw [hv_eq]; exact (huv t ht_ab).2.1.congr_of_eventuallyEq hv_ev,
             (huv t ht_ab).2.2.1.congr hu_ev.symm,
             (huv t ht_ab).2.2.2.congr hv_ev.symm⟩
    · have hu_ev : uNew =ᶠ[𝓝 t] uLoc :=
        Filter.eventuallyEq_iff_exists_mem.mpr
          ⟨Metric.ball x δ, Metric.isOpen_ball.mem_nhds ht_ball, fun s hs => by
            dsimp only [uNew]
            split_ifs with hs_ab
            · exact hu_agree s hs_ab hs
            · rfl⟩
      have hv_ev : vNew =ᶠ[𝓝 t] vLoc :=
        Filter.eventuallyEq_iff_exists_mem.mpr
          ⟨Metric.ball x δ, Metric.isOpen_ball.mem_nhds ht_ball, fun s hs => by
            dsimp only [vNew]
            split_ifs with hs_ab
            · exact hv_agree s hs_ab hs
            · rfl⟩
      have hu_eq : uNew t = uLoc t := hu_ev.self_of_nhds
      have hv_eq : vNew t = vLoc t := hv_ev.self_of_nhds
      exact ⟨by rw [hu_eq]; exact (huLoc_deriv t ht_ball).congr_of_eventuallyEq hu_ev,
             by rw [hv_eq]; exact (hvLoc_deriv t ht_ball).congr_of_eventuallyEq hv_ev,
             (huLoc_ana t ht_ball).congr hu_ev.symm,
             (hvLoc_ana t ht_ball).congr hv_ev.symm⟩
  have hS_univ : S = Set.univ := by
    rcases isClopen_iff.mp ⟨hS_closed, hS_open⟩ with hemp | huniv
    · exfalso
      rw [hemp] at h0S
      exact h0S
    · exact huniv
  have hS_all : ∀ t : ℝ, ∃ a b Φ Ψ, t ∈ Ioo a b ∧ IsFundPairOn Γ a b Φ Ψ := by
    intro t
    have : t ∈ S := by rw [hS_univ]; exact mem_univ t
    exact this
  -- Global uniqueness between any two local witnesses.
  have hwit_agree : ∀ {a₁ b₁ a₂ b₂ : ℝ} {Φ₁ Ψ₁ Φ₂ Ψ₂ : ℝ → (V →L[ℝ] V)},
      IsFundPairOn Γ a₁ b₁ Φ₁ Ψ₁ → IsFundPairOn Γ a₂ b₂ Φ₂ Ψ₂ →
      ∀ t ∈ Ioo a₁ b₁, t ∈ Ioo a₂ b₂ → Φ₁ t = Φ₂ t ∧ Ψ₁ t = Ψ₂ t := by
    intro a₁ b₁ a₂ b₂ Φ₁ Ψ₁ Φ₂ Ψ₂ h1 h2 t ht1 ht2
    have h0_inter : (0 : ℝ) ∈ Ioo (max a₁ a₂) (min b₁ b₂) :=
      ⟨max_lt h1.1 h2.1, lt_min h1.2.1 h2.2.1⟩
    have ht_inter : t ∈ Ioo (max a₁ a₂) (min b₁ b₂) :=
      ⟨max_lt ht1.1 ht2.1, lt_min ht1.2 ht2.2⟩
    refine ⟨?_, ?_⟩
    · exact linear_ode_unique_Ioo hL1_cont h0_inter (h1.2.2.1.trans h2.2.2.1.symm)
        (fun s hs => by
          have hs1 : s ∈ Ioo a₁ b₁ := ⟨lt_of_le_of_lt (le_max_left _ _) hs.1,
            lt_of_lt_of_le hs.2 (min_le_left _ _)⟩
          simpa only [leftNegComp, ContinuousLinearMap.flip_apply, ContinuousLinearMap.compL_apply]
            using (h1.2.2.2.2 s hs1).1)
        (fun s hs => by
          have hs2 : s ∈ Ioo a₂ b₂ := ⟨lt_of_le_of_lt (le_max_right _ _) hs.1,
            lt_of_lt_of_le hs.2 (min_le_right _ _)⟩
          simpa only [leftNegComp, ContinuousLinearMap.flip_apply, ContinuousLinearMap.compL_apply]
            using (h2.2.2.2.2 s hs2).1)
        t ht_inter
    · exact linear_ode_unique_Ioo hL2_cont h0_inter (h1.2.2.2.1.trans h2.2.2.2.1.symm)
        (fun s hs => by
          have hs1 : s ∈ Ioo a₁ b₁ := ⟨lt_of_le_of_lt (le_max_left _ _) hs.1,
            lt_of_lt_of_le hs.2 (min_le_left _ _)⟩
          simpa only [rightComp, ContinuousLinearMap.flip_apply, ContinuousLinearMap.compL_apply]
            using (h1.2.2.2.2 s hs1).2.1)
        (fun s hs => by
          have hs2 : s ∈ Ioo a₂ b₂ := ⟨lt_of_le_of_lt (le_max_right _ _) hs.1,
            lt_of_lt_of_le hs.2 (min_le_right _ _)⟩
          simpa only [rightComp, ContinuousLinearMap.flip_apply, ContinuousLinearMap.compL_apply]
            using (h2.2.2.2.2 s hs2).2.1)
        t ht_inter
  choose a b Φloc Ψloc hmem hpair using hS_all
  let Φ : ℝ → (V →L[ℝ] V) := fun t => Φloc t t
  let Ψ : ℝ → (V →L[ℝ] V) := fun t => Ψloc t t
  have hΦ_eq_loc : ∀ t₀ : ℝ, ∀ s ∈ Ioo (a t₀) (b t₀), Φ s = Φloc t₀ s := fun t₀ s hs =>
    (hwit_agree (hpair s) (hpair t₀) s (hmem s) hs).1
  have hΨ_eq_loc : ∀ t₀ : ℝ, ∀ s ∈ Ioo (a t₀) (b t₀), Ψ s = Ψloc t₀ s := fun t₀ s hs =>
    (hwit_agree (hpair s) (hpair t₀) s (hmem s) hs).2
  have hΦ_ev : ∀ t₀ : ℝ, Φ =ᶠ[𝓝 t₀] Φloc t₀ := fun t₀ =>
    Filter.eventuallyEq_iff_exists_mem.mpr
      ⟨Ioo (a t₀) (b t₀), isOpen_Ioo.mem_nhds (hmem t₀), hΦ_eq_loc t₀⟩
  have hΨ_ev : ∀ t₀ : ℝ, Ψ =ᶠ[𝓝 t₀] Ψloc t₀ := fun t₀ =>
    Filter.eventuallyEq_iff_exists_mem.mpr
      ⟨Ioo (a t₀) (b t₀), isOpen_Ioo.mem_nhds (hmem t₀), hΨ_eq_loc t₀⟩
  have hΦ_deriv : ∀ t, HasDerivAt Φ ((-Γ t).comp (Φ t)) t := fun t =>
    ((hpair t).2.2.2.2 t (hmem t)).1.congr_of_eventuallyEq (hΦ_ev t)
  have hΨ_deriv : ∀ t, HasDerivAt Ψ ((Ψ t).comp (Γ t)) t := fun t =>
    ((hpair t).2.2.2.2 t (hmem t)).2.1.congr_of_eventuallyEq (hΨ_ev t)
  have hΦ_ana : AnalyticOnNhd ℝ Φ Set.univ := fun t _ =>
    ((hpair t).2.2.2.2 t (hmem t)).2.2.1.congr (hΦ_ev t).symm
  have hΨ_ana : AnalyticOnNhd ℝ Ψ Set.univ := fun t _ =>
    ((hpair t).2.2.2.2 t (hmem t)).2.2.2.congr (hΨ_ev t).symm
  have hΦ0 : Φ 0 = 1 := (hpair 0).2.2.1
  have hΨ0 : Ψ 0 = 1 := (hpair 0).2.2.2.1
  have hprod : ∀ t, (Ψ t).comp (Φ t) = 1 := by
    intro t
    have ht_mem : t ∈ Ioo (min 0 t - 1) (max 0 t + 1) :=
      ⟨by linarith only [min_le_right 0 t], by linarith only [le_max_right 0 t]⟩
    have h0_mem : (0 : ℝ) ∈ Ioo (min 0 t - 1) (max 0 t + 1) :=
      ⟨by linarith only [min_le_left 0 t], by linarith only [le_max_left 0 t]⟩
    exact linear_ode_unique_Ioo (L := fun _ : ℝ => (0 : (V →L[ℝ] V) →L[ℝ] (V →L[ℝ] V)))
      continuous_const h0_mem
      (u := fun s => (Ψ s).comp (Φ s)) (v := fun _ => (1 : V →L[ℝ] V))
      (by dsimp only; rw [hΨ0, hΦ0]; ext v; rfl)
      (fun s _ => by
        have hc := (hΨ_deriv s).clm_comp (hΦ_deriv s)
        have hzero : ((Ψ s).comp (Γ s)).comp (Φ s) + (Ψ s).comp ((-Γ s).comp (Φ s)) = 0 := by
          ext v
          simp only [ContinuousLinearMap.add_apply, ContinuousLinearMap.comp_apply,
            ContinuousLinearMap.neg_apply, ContinuousLinearMap.zero_apply, map_neg, add_neg_cancel]
        simpa only [hzero, ContinuousLinearMap.zero_apply] using hc)
      (fun s _ => by simpa only [ContinuousLinearMap.zero_apply] using hasDerivAt_const s (1 : V →L[ℝ] V))
      t ht_mem
  refine ⟨Φ, Ψ, hΦ_ana.contDiff, hΨ_ana.contDiff, hΦ0, hΨ0, hΦ_deriv, hΨ_deriv, hprod,
    fun t => clm_comp_eq_one_comm (hprod t)⟩

/-- If `Γ` is `1`-periodic and `Φ 1 v = v`, then `ξ(t) = Φ(t) v` is `PeriodicSmooth` and lies in
the kernel of `AN.asymptoticOperator J Γ`. -/
theorem fundamental_periodic_kernel {J Γ : ℝ → (V →L[ℝ] V)} {Φ : ℝ → (V →L[ℝ] V)}
    (hΓ_per : ∀ t, Γ (t + 1) = Γ t)
    (hΓ_cont : Continuous Γ)
    (hΦ_cd : ContDiff ℝ ⊤ Φ)
    (hΦ0 : Φ 0 = 1)
    (hΦ_deriv : ∀ t, HasDerivAt Φ ((-Γ t).comp (Φ t)) t)
    {v : V} (hv : Φ 1 v = v) :
    ImplicitAtlas.Full.AN.PeriodicSmooth (fun t => Φ t v) ∧
      ImplicitAtlas.Full.AN.asymptoticOperator J Γ (fun t => Φ t v) = 0 := by
  let ξ : ℝ → V := fun t => Φ t v
  have hξ_cd : ContDiff ℝ ⊤ ξ := hΦ_cd.clm_apply contDiff_const
  have hξ_deriv : ∀ t, HasDerivAt ξ (-(Γ t (ξ t))) t := by
    intro t
    have h1 := (hΦ_deriv t).clm_apply (hasDerivAt_const t v)
    simpa only [ξ, ContinuousLinearMap.comp_apply, ContinuousLinearMap.neg_apply, map_zero,
      add_zero] using h1
  have hξ_per : ∀ t, ξ (t + 1) = ξ t := by
    intro t
    have ht_mem : t ∈ Ioo (min 0 t - 1) (max 0 t + 1) :=
      ⟨by linarith only [min_le_right 0 t], by linarith only [le_max_right 0 t]⟩
    have h0_mem : (0 : ℝ) ∈ Ioo (min 0 t - 1) (max 0 t + 1) :=
      ⟨by linarith only [min_le_left 0 t], by linarith only [le_max_left 0 t]⟩
    refine linear_ode_unique_Ioo (L := fun s => -Γ s) hΓ_cont.neg h0_mem
      (u := fun s => ξ (s + 1)) (v := ξ) ?_ ?_ ?_ t ht_mem
    · simp only [ξ, zero_add, hv, hΦ0, ContinuousLinearMap.one_apply]
    · intro s _
      have hshift : HasDerivAt (fun x : ℝ => x + 1) 1 s := by
        simpa using (hasDerivAt_id s).add_const (1 : ℝ)
      have hcomp := (hξ_deriv (s + 1)).scomp s hshift
      simpa only [Function.comp_def, one_smul, hΓ_per s, ContinuousLinearMap.neg_apply] using hcomp
    · intro s _
      simpa only [ContinuousLinearMap.neg_apply] using hξ_deriv s
  refine ⟨⟨hξ_cd, hξ_per⟩, ?_⟩
  funext t
  simp only [ImplicitAtlas.Full.AN.asymptoticOperator, Pi.zero_apply]
  rw [(hξ_deriv t).deriv, neg_add_cancel, map_zero]

end FundamentalPair

end ImplicitAtlas.Impl.Full.XP.Completion.HamiltonianFloer.NeckGap
