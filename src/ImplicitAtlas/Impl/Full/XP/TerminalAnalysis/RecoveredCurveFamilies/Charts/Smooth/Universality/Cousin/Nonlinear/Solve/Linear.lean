import ImplicitAtlas.Specs.Full.DM.CousinDatum
import ImplicitAtlas.Impl.Full.XP.TerminalAnalysis.RecoveredCurveFamilies.Charts.Smooth.Universality.Cousin.Nonlinear.Solve.Series

/-!
# The linearised Cousin problem

The linear solution on radius `3/4` given by the hypothesis is extended to radius `7/8` by means
of the cover property, and shown to depend holomorphically on parameters.
-/

noncomputable section
open Set Metric Filter
open scoped Topology

namespace ImplicitAtlas.Impl.Full.XP.TerminalAnalysis.RecoveredCurveFamilies.Charts.Smooth.Universality.Cousin

open ImplicitAtlas.Full.DM

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E] {m : ℕ}
  (D : CousinDatum E m)

/-- A transition function as a function of the pair `(z, s)`. -/
def Gm (i j : Fin m) (x : ℂ × E) : ℂ := D.g i j x.1 x.2

/-- The transition function of the second family. -/
def Gm' (i j : Fin m) (x : ℂ × E) : ℂ := D.g' i j x.1 x.2

/-- The central transition. -/
def sig (i j : Fin m) (z : ℂ) : ℂ := D.g i j z 0

/-- Its derivative. -/
def da (i j : Fin m) (z : ℂ) : ℂ := deriv (fun x => D.g i j x 0) z

/-- The derivative of the transition function in the base direction. -/
def Ds (i j : Fin m) (z : ℂ) : E →L[ℂ] ℂ :=
  (fderiv ℂ (Gm D i j) (z, 0)).comp (ContinuousLinearMap.inr ℂ ℂ E)

/-- The open disc on which the unknown vector fields live. -/
def Vd : Set ℂ := ball 0 (7 / 8)

/-- The domain of the compatibility equation. -/
def Wd (i j : Fin m) : Set ℂ :=
  {z | z ∈ ball (0 : ℂ) (7 / 8) ∧ z ∈ D.Ω i j ∧ D.g i j z 0 ∈ ball (0 : ℂ) (13 / 16)}

theorem G_analytic (i j : Fin m) {z : ℂ} (hz : z ∈ D.Ω i j) : AnalyticAt ℂ (Gm D i j) (z, 0) :=
  D.analytic i j z hz

theorem G'_analytic (i j : Fin m) {z : ℂ} (hz : z ∈ D.Ω i j) : AnalyticAt ℂ (Gm' D i j) (z, 0) :=
  D.analytic' i j z hz

theorem sig_analytic (i j : Fin m) {z : ℂ} (hz : z ∈ D.Ω i j) : AnalyticAt ℂ (sig D i j) z :=
  (G_analytic D i j hz).comp (f := fun x : ℂ => (x, (0 : E)))
    (analyticAt_id.prod analyticAt_const)

theorem hasDerivAt_sig (i j : Fin m) {z : ℂ} (hz : z ∈ D.Ω i j) :
    HasDerivAt (sig D i j) (fderiv ℂ (Gm D i j) (z, 0) (1, 0)) z := by
  have h1 : HasDerivAt (fun x : ℂ => (x, (0 : E))) (1, 0) z :=
    (hasDerivAt_id z).prod (hasDerivAt_const z 0)
  exact (G_analytic D i j hz).differentiableAt.hasFDerivAt.comp_hasDerivAt z h1

theorem da_eq (i j : Fin m) {z : ℂ} (hz : z ∈ D.Ω i j) :
    da D i j z = fderiv ℂ (Gm D i j) (z, 0) (1, 0) :=
  (hasDerivAt_sig D i j hz).deriv

theorem hasDerivAt_sig' (i j : Fin m) {z : ℂ} (hz : z ∈ D.Ω i j) :
    HasDerivAt (sig D i j) (da D i j z) z := by
  rw [da_eq D i j hz]; exact hasDerivAt_sig D i j hz

theorem fderiv_G_apply (i j : Fin m) {z : ℂ} (hz : z ∈ D.Ω i j) (α : ℂ) (v : E) :
    fderiv ℂ (Gm D i j) (z, 0) (α, v) = α * da D i j z + Ds D i j z v := by
  have e : ((α, v) : ℂ × E) = α • (1, 0) + (0, v) := by simp
  rw [e, map_add, map_smul, ← da_eq D i j hz, smul_eq_mul]
  rfl

theorem KS_eq (i j : Fin m) {z : ℂ} (hz : z ∈ D.Ω i j) (v : E) :
    D.KS i j v z = Ds D i j z v / da D i j z := by
  have h1 : HasFDerivAt (fun s : E => (z, s)) (ContinuousLinearMap.inr ℂ ℂ E) 0 := by
    have h2 := (hasFDerivAt_const z (0 : E)).prod (hasFDerivAt_id (𝕜 := ℂ) (0 : E))
    exact h2
  have h3 : HasFDerivAt (fun s => D.g i j z s) (Ds D i j z) 0 :=
    (G_analytic D i j hz).differentiableAt.hasFDerivAt.comp (f := fun s : E => (z, s)) 0 h1
  simp only [CousinDatum.KS, h3.fderiv, da]

theorem sig_central {i j : Fin m} {z : ℂ} (hz : z ∈ D.Ω i j) :
    sig D i j z ∈ D.Ω j i ∧ sig D j i (sig D i j z) = z :=
  ⟨(D.central i j z hz).2.1, (D.central i j z hz).2.2⟩

theorem g'_central {i j : Fin m} {z : ℂ} (hz : z ∈ D.Ω i j) : D.g' i j z 0 = sig D i j z :=
  (D.central i j z hz).1

theorem da_ne_zero {i j : Fin m} {z : ℂ} (hz : z ∈ D.Ω i j) : da D i j z ≠ 0 := by
  have h1 := hasDerivAt_sig' D i j hz
  have h2 := hasDerivAt_sig' D j i (sig_central D hz).1
  have h3 := h2.comp z h1
  have h4 : HasDerivAt (sig D j i ∘ sig D i j) 1 z := by
    refine (hasDerivAt_id z).congr_of_eventuallyEq ?_
    filter_upwards [(D.isOpen i j).mem_nhds hz] with x hx
    exact (sig_central D hx).2
  intro h
  have := h3.unique h4
  rw [h, mul_zero] at this
  exact zero_ne_one this

theorem sig_triple {i j k : Fin m} {z : ℂ} (h1 : z ∈ D.Ω i j) (h2 : z ∈ D.Ω i k) :
    sig D i j z ∈ D.Ω j k ∧ sig D j k (sig D i j z) = sig D i k z := by
  obtain ⟨hy, hyz⟩ := sig_central D h1
  have h3 : D.g j i (sig D i j z) 0 ∈ D.Ω i k := by
    show sig D j i (sig D i j z) ∈ D.Ω i k
    rw [hyz]; exact h2
  obtain ⟨h4, h5⟩ := D.cocycle j i k (sig D i j z) hy h3
  refine ⟨h4, ?_⟩
  have h6 := h5.self_of_nhds.1
  change sig D j k (sig D i j z) = sig D i k (sig D j i (sig D i j z)) at h6
  rwa [hyz] at h6

theorem g_cocycle_ev {i j k : Fin m} {z : ℂ} (h1 : z ∈ D.Ω i j) (h2 : sig D i j z ∈ D.Ω j k) :
    ∀ᶠ p in 𝓝 (z, (0 : E)), D.g i k p.1 p.2 = D.g j k (D.g i j p.1 p.2) p.2 ∧
      D.g' i k p.1 p.2 = D.g' j k (D.g' i j p.1 p.2) p.2 :=
  (D.cocycle i j k z h1 h2).2

theorem cocycle_deriv {i j k : Fin m} {z : ℂ} (h1 : z ∈ D.Ω i j) (h2 : sig D i j z ∈ D.Ω j k)
    (α : ℂ) (v : E) :
    fderiv ℂ (Gm D i k) (z, 0) (α, v)
      = fderiv ℂ (Gm D j k) (sig D i j z, 0) (fderiv ℂ (Gm D i j) (z, 0) (α, v), v) := by
  have hev : Gm D i k =ᶠ[𝓝 (z, (0 : E))] fun p => Gm D j k (Gm D i j p, p.2) :=
    (g_cocycle_ev D h1 h2).mono fun p hp => hp.1
  have hin : HasFDerivAt (fun p : ℂ × E => (Gm D i j p, p.2))
      ((fderiv ℂ (Gm D i j) (z, 0)).prod (ContinuousLinearMap.snd ℂ ℂ E)) (z, 0) :=
    (G_analytic D i j h1).differentiableAt.hasFDerivAt.prod hasFDerivAt_snd
  have hout : HasFDerivAt (Gm D j k) (fderiv ℂ (Gm D j k) (sig D i j z, 0))
      ((fun p : ℂ × E => (Gm D i j p, p.2)) (z, 0)) :=
    (G_analytic D j k h2).differentiableAt.hasFDerivAt
  have h3 := (hout.comp (z, 0) hin).congr_of_eventuallyEq hev
  rw [h3.fderiv]
  rfl

theorem da_cocycle {i j k : Fin m} {z : ℂ} (h1 : z ∈ D.Ω i j) (h2 : sig D i j z ∈ D.Ω j k) :
    da D i k z = da D j k (sig D i j z) * da D i j z := by
  have hik := (D.cocycle i j k z h1 h2).1
  have h := cocycle_deriv D h1 h2 1 0
  rw [fderiv_G_apply D i k hik, fderiv_G_apply D i j h1, fderiv_G_apply D j k h2] at h
  simpa [mul_comm] using h

theorem Ds_cocycle {i j k : Fin m} {z : ℂ} (h1 : z ∈ D.Ω i j) (h2 : sig D i j z ∈ D.Ω j k)
    (v : E) :
    Ds D i k z v = Ds D i j z v * da D j k (sig D i j z) + Ds D j k (sig D i j z) v := by
  have hik := (D.cocycle i j k z h1 h2).1
  have h := cocycle_deriv D h1 h2 0 v
  rw [fderiv_G_apply D i k hik, fderiv_G_apply D i j h1, fderiv_G_apply D j k h2] at h
  simpa using h

theorem KS_cocycle {i j k : Fin m} {z : ℂ} (h1 : z ∈ D.Ω i j) (h2 : sig D i j z ∈ D.Ω j k)
    (v : E) :
    D.KS i k v z = D.KS i j v z + D.KS j k v (sig D i j z) / da D i j z := by
  have hik := (D.cocycle i j k z h1 h2).1
  rw [KS_eq D i k hik, KS_eq D i j h1, KS_eq D j k h2, Ds_cocycle D h1 h2, da_cocycle D h1 h2]
  have e1 := da_ne_zero D h1
  have e2 := da_ne_zero D h2
  field_simp
  ring

theorem isOpen_Wd (i j : Fin m) : IsOpen (Wd D i j) := by
  have h : IsOpen (D.Ω i j ∩ sig D i j ⁻¹' ball 0 (13 / 16)) :=
    ContinuousOn.isOpen_inter_preimage
      (fun z hz => (sig_analytic D i j hz).continuousAt.continuousWithinAt) (D.isOpen i j)
      isOpen_ball
  have e : Wd D i j = ball 0 (7 / 8) ∩ (D.Ω i j ∩ sig D i j ⁻¹' ball 0 (13 / 16)) := rfl
  rw [e]
  exact isOpen_ball.inter h

/-- The compact set containing the closure of the equation domain. -/
def Kc (i j : Fin m) : Set ℂ :=
  {z | z ∈ closedBall (0 : ℂ) (7 / 8) ∧ z ∈ D.Ω i j ∧ D.g i j z 0 ∈ closedBall (0 : ℂ) (7 / 8)}

theorem isCompact_Kc (i j : Fin m) : IsCompact (Kc D i j) :=
  D.compact i j (7 / 8) (by norm_num)

theorem Wd_sub_Kc (i j : Fin m) : Wd D i j ⊆ Kc D i j := fun z hz =>
  ⟨ball_subset_closedBall hz.1, hz.2.1,
    closedBall_subset_closedBall (by norm_num) (ball_subset_closedBall hz.2.2)⟩

theorem exists_bounds : ∃ A : ℝ, 1 ≤ A ∧ ∀ i j, ∀ z ∈ Kc D i j,
    ‖(da D i j z)⁻¹‖ ≤ A ∧ ‖Ds D i j z‖ ≤ A := by
  have h : ∀ q : Fin m × Fin m, ∃ A : ℝ, ∀ z ∈ Kc D q.1 q.2,
      ‖(da D q.1 q.2 z)⁻¹‖ ≤ A ∧ ‖Ds D q.1 q.2 z‖ ≤ A := by
    intro ⟨i, j⟩
    have hcont : ∀ z ∈ D.Ω i j, ContinuousAt (fun z => fderiv ℂ (Gm D i j) (z, 0)) z := by
      intro z hz
      refine ContinuousAt.comp (g := fderiv ℂ (Gm D i j)) (f := fun z : ℂ => (z, (0 : E)))
        (G_analytic D i j hz).fderiv.continuousAt ?_
      exact (continuous_id.prod_mk continuous_const).continuousAt
    have h1 : ContinuousOn (fun z => (da D i j z)⁻¹) (Kc D i j) := by
      intro z hz
      refine ContinuousAt.continuousWithinAt (ContinuousAt.inv₀ ?_ (da_ne_zero D hz.2.1))
      have h2 : ContinuousAt (fun z => fderiv ℂ (Gm D i j) (z, 0) (1, 0)) z :=
        (ContinuousLinearMap.apply ℂ ℂ ((1, 0) : ℂ × E)).continuous.continuousAt.comp
          (hcont z hz.2.1)
      refine h2.congr_of_eventuallyEq ?_
      filter_upwards [(D.isOpen i j).mem_nhds hz.2.1] with x hx using da_eq D i j hx
    have h3 : ContinuousOn (fun z => Ds D i j z) (Kc D i j) := by
      intro z hz
      exact (((ContinuousLinearMap.compL ℂ E (ℂ × E) ℂ).flip
        (ContinuousLinearMap.inr ℂ ℂ E)).continuous.continuousAt.comp
          (hcont z hz.2.1)).continuousWithinAt
    obtain ⟨A1, hA1⟩ := (isCompact_Kc D i j).exists_bound_of_continuousOn h1
    obtain ⟨A2, hA2⟩ := (isCompact_Kc D i j).exists_bound_of_continuousOn h3
    exact ⟨max A1 A2, fun z hz => ⟨(hA1 z hz).trans (le_max_left _ _),
      (hA2 z hz).trans (le_max_right _ _)⟩⟩
  choose A hA using h
  refine ⟨1 + ∑ q, |A q|, le_add_of_nonneg_right (Finset.sum_nonneg fun _ _ => abs_nonneg _),
    fun i j z hz => ?_⟩
  have hle : A (i, j) ≤ 1 + ∑ q, |A q| :=
    (le_abs_self _).trans ((Finset.single_le_sum (f := fun q => |A q|)
      (fun _ _ => abs_nonneg _) (Finset.mem_univ (i, j))).trans (le_add_of_nonneg_left zero_le_one))
  exact ⟨(hA (i, j) z hz).1.trans hle, (hA (i, j) z hz).2.trans hle⟩

/-! ### The extended linear solution -/

/-- A bounded holomorphic twisted cocycle on the equation domains. -/
def IsCoc (θ : Fin m → Fin m → ℂ → ℂ) (M : ℝ) : Prop :=
  (∀ i j, DifferentiableOn ℂ (θ i j) (Wd D i j)) ∧ (∀ i j, ∀ z ∈ Wd D i j, ‖θ i j z‖ ≤ M) ∧
    ∀ i j k, ∀ z ∈ Wd D i j, z ∈ Wd D i k →
      θ i k z = θ i j z + θ j k (sig D i j z) / da D i j z

/-- A solution of the linearised equation on the large discs. -/
def IsSol (θ : Fin m → Fin m → ℂ → ℂ) (v : E) (w : Fin m → ℂ → ℂ) : Prop :=
  (∀ i, DifferentiableOn ℂ (w i) Vd) ∧ (∀ i, D.marked i → w i 0 = 0) ∧
    ∀ i j, ∀ z ∈ Wd D i j, θ i j z = D.KS i j v z + D.δ w i j z

theorem Wd_triple {i j k : Fin m} {z : ℂ} (h1 : z ∈ Wd D i j) (h2 : z ∈ Wd D i k) :
    sig D i j z ∈ Wd D j k ∧ sig D j k (sig D i j z) = sig D i k z := by
  obtain ⟨h3, h4⟩ := sig_triple D h1.2.1 h2.2.1
  refine ⟨⟨ball_subset_ball (by norm_num) h1.2.2, h3, ?_⟩, h4⟩
  show sig D j k (sig D i j z) ∈ ball (0 : ℂ) (13 / 16)
  rw [h4]; exact h2.2.2

theorem overlap_sub_Wd (i j : Fin m) : D.overlap (3 / 4) i j ⊆ Wd D i j := fun z hz =>
  ⟨ball_subset_ball (by norm_num) hz.1, hz.2.1, ball_subset_ball (by norm_num) hz.2.2⟩

theorem exists_sol (hL : D.LinearSolvable) : ∃ C : ℝ, 0 < C ∧ ∀ (M : ℝ)
    (θ : Fin m → Fin m → ℂ → ℂ), 0 ≤ M → IsCoc D θ M → ∃ v w, IsSol D θ v w ∧ ‖v‖ ≤ C * M ∧
      ∀ i, ∀ z ∈ Vd, ‖w i z‖ ≤ C * M := by
  classical
  obtain ⟨C, hC, hsolve, -⟩ := hL (3 / 4) le_rfl (by norm_num)
  obtain ⟨A, hA, hAb⟩ := exists_bounds D
  have hA0 : 0 ≤ A := zero_le_one.trans hA
  refine ⟨C + A * A * C + A * C + 1, by positivity, fun M θ hM hθ => ?_⟩
  obtain ⟨hθd, hθb, hθc⟩ := hθ
  obtain ⟨v, w, ⟨hwd, hwm⟩, hv, hw, heq⟩ := hsolve M θ
    (fun i j => (hθd i j).mono (overlap_sub_Wd D i j))
    (fun i j z hz => hθb i j z (overlap_sub_Wd D i j hz))
    (fun i j k z hz hz' => hθc i j k z (overlap_sub_Wd D i j hz) (overlap_sub_Wd D i k hz'))
  -- the extension formula and its independence of the chosen chart
  obtain ⟨F, hF⟩ : ∃ F : Fin m → Fin m → ℂ → ℂ, F = fun i j z =>
      D.KS i j v z + w j (sig D i j z) / da D i j z - θ i j z := ⟨_, rfl⟩
  have good : ∀ (i j : Fin m) (z : ℂ), z ∈ Vd → z ∈ D.Ω i j → sig D i j z ∈ ball (0 : ℂ) (1 / 2) →
      z ∈ Wd D i j := fun i j z hz h1 h2 => ⟨hz, h1, ball_subset_ball (by norm_num) h2⟩
  have indep : ∀ (i j k : Fin m) (z : ℂ), z ∈ Vd → z ∈ D.Ω i j → sig D i j z ∈ ball (0 : ℂ) (1 / 2) →
      z ∈ D.Ω i k → sig D i k z ∈ ball (0 : ℂ) (1 / 2) → F i j z = F i k z := by
    intro i j k z hz h1 h2 h3 h4
    have hj := good i j z hz h1 h2
    have hk := good i k z hz h3 h4
    obtain ⟨-, h6⟩ := Wd_triple D hj hk
    have h7 := (sig_triple D h1 h3).1
    have hy : sig D i j z ∈ D.overlap (3 / 4) j k := by
      refine ⟨ball_subset_ball (by norm_num) h2, h7, ?_⟩
      show sig D j k (sig D i j z) ∈ ball (0 : ℂ) (3 / 4)
      rw [h6]; exact ball_subset_ball (by norm_num) h4
    have h8 := heq j k _ hy
    have e1 := hθc i j k z hj hk
    have e2 := KS_cocycle D h1 h7 v
    have e3 := da_cocycle D h1 h7
    have e4 : D.g j k (sig D i j z) 0 = sig D i k z := h6
    have n1 := da_ne_zero D h1
    have n2 := da_ne_zero D h7
    rw [hF]
    dsimp only
    rw [e1, h8]
    simp only [CousinDatum.δ, e4]
    rw [e2, e3]
    change _ = D.KS i j v z + D.KS j k v (sig D i j z) / da D i j z + _ - _
    simp only [da] at n1 n2 ⊢
    field_simp
    ring
  obtain ⟨wt, hwt⟩ : ∃ wt : Fin m → ℂ → ℂ, wt = fun i z =>
      if h : ∃ j, z ∈ D.Ω i j ∧ sig D i j z ∈ ball (0 : ℂ) (1 / 2) then F i h.choose z else 0 :=
    ⟨_, rfl⟩
  have cov : ∀ (i : Fin m) (z : ℂ), z ∈ Vd → ∃ j, z ∈ D.Ω i j ∧ sig D i j z ∈ ball (0 : ℂ) (1 / 2) :=
    fun i z hz => D.cover i z (ball_subset_ball (by norm_num) hz)
  have wt_eq : ∀ (i j : Fin m) (z : ℂ), z ∈ Vd → z ∈ D.Ω i j →
      sig D i j z ∈ ball (0 : ℂ) (1 / 2) → wt i z = F i j z := by
    intro i j z hz h1 h2
    have h : ∃ j, z ∈ D.Ω i j ∧ sig D i j z ∈ ball (0 : ℂ) (1 / 2) := ⟨j, h1, h2⟩
    rw [hwt]
    simp only [dif_pos h]
    exact indep i _ j z hz h.choose_spec.1 h.choose_spec.2 h1 h2
  have agree : ∀ (i : Fin m) (z : ℂ), z ∈ ball (0 : ℂ) (3 / 4) → wt i z = w i z := by
    intro i z hz
    have hzV : z ∈ Vd := ball_subset_ball (by norm_num) hz
    obtain ⟨j, h1, h2⟩ := cov i z hzV
    have hy : z ∈ D.overlap (3 / 4) i j := ⟨hz, h1, ball_subset_ball (by norm_num) h2⟩
    rw [wt_eq i j z hzV h1 h2, hF]
    have h3 := heq i j z hy
    simp only [CousinDatum.δ] at h3
    change D.KS i j v z + w j (sig D i j z) / da D i j z - θ i j z = w i z
    rw [h3]
    simp only [sig, da]
    ring
  have hwtd : ∀ i, DifferentiableOn ℂ (wt i) Vd := by
    intro i z hz
    obtain ⟨j, h1, h2⟩ := cov i z hz
    have hzW := good i j z hz h1 h2
    have hev : ∀ᶠ x in 𝓝 z, x ∈ Vd ∧ x ∈ D.Ω i j ∧ sig D i j x ∈ ball (0 : ℂ) (1 / 2) := by
      filter_upwards [isOpen_ball.mem_nhds hz, (D.isOpen i j).mem_nhds h1,
        (sig_analytic D i j h1).continuousAt.preimage_mem_nhds (isOpen_ball.mem_nhds h2)]
        with x a b c using ⟨a, b, c⟩
    refine (DifferentiableAt.congr_of_eventuallyEq ?_
      (hev.mono fun x hx => wt_eq i j x hx.1 hx.2.1 hx.2.2)).differentiableWithinAt
    rw [hF]
    have hda : DifferentiableAt ℂ (da D i j) z := by
      have := (Uniq.analyticAt_deriv (sig_analytic D i j h1)).differentiableAt
      exact this
    have hKS : DifferentiableAt ℂ (fun x => D.KS i j v x) z := by
      have h3 : DifferentiableAt ℂ (fun x => fderiv ℂ (Gm D i j) (x, 0) (0, v) / da D i j x) z := by
        refine DifferentiableAt.div ?_ hda (da_ne_zero D h1)
        have h4 : DifferentiableAt ℂ (fun x : ℂ => fderiv ℂ (Gm D i j) (x, 0)) z :=
          (G_analytic D i j h1).fderiv.differentiableAt.comp (f := fun x : ℂ => (x, (0 : E))) z
            (differentiableAt_id.prod (differentiableAt_const _))
        exact h4.clm_apply (differentiableAt_const _)
      refine h3.congr_of_eventuallyEq ?_
      filter_upwards [(D.isOpen i j).mem_nhds h1] with x hx
      rw [KS_eq D i j hx]
      rfl
    have hws : DifferentiableAt ℂ (fun x => w j (sig D i j x)) z :=
      ((hwd j).differentiableAt (isOpen_ball.mem_nhds
        (ball_subset_ball (by norm_num) h2))).comp z (sig_analytic D i j h1).differentiableAt
    have hθz : DifferentiableAt ℂ (θ i j) z :=
      (hθd i j).differentiableAt ((isOpen_Wd D i j).mem_nhds hzW)
    exact (hKS.add (hws.div hda (da_ne_zero D h1))).sub hθz
  have hmark : ∀ i, D.marked i → wt i 0 = 0 := fun i hi => by
    rw [agree i 0 (mem_ball_self (by norm_num))]; exact hwm i hi
  have heqW : ∀ i k, ∀ z ∈ Wd D i k, θ i k z = D.KS i k v z + D.δ wt i k z := by
    intro i k z hz
    obtain ⟨j, h1, h2⟩ := cov i z hz.1
    have hj := good i j z hz.1 h1 h2
    have hyV : sig D i k z ∈ Vd := ball_subset_ball (by norm_num) hz.2.2
    obtain ⟨hyW, h6⟩ := Wd_triple D hz hj
    have h7 := (sig_triple D hz.2.1 h1).1
    have h2' : sig D k j (sig D i k z) ∈ ball (0 : ℂ) (1 / 2) := by rw [h6]; exact h2
    have e0 : D.g i k z 0 = sig D i k z := rfl
    have e1 := hθc i k j z hz hj
    have e2 := KS_cocycle D hz.2.1 h7 v
    have e3 := da_cocycle D hz.2.1 h7
    have n1 := da_ne_zero D hz.2.1
    have n2 := da_ne_zero D h7
    have n3 := da_ne_zero D h1
    simp only [CousinDatum.δ, e0]
    rw [wt_eq k j _ hyV h7 h2', wt_eq i j z hz.1 h1 h2, hF]
    simp only [h6]
    have e4 : deriv (fun x => D.g i k x 0) z = da D i k z := rfl
    rw [e4, e2, e1, e3]
    rw [e3] at n3
    field_simp
    ring
  refine ⟨v, wt, ⟨hwtd, hmark, heqW⟩, hv.trans ?_, fun i z hz => ?_⟩
  · refine mul_le_mul_of_nonneg_right ?_ hM
    have : 0 ≤ A * A * C + A * C := by positivity
    linarith
  · obtain ⟨j, h1, h2⟩ := cov i z hz
    have hzW := good i j z hz h1 h2
    have hK := hAb i j z (Wd_sub_Kc D i j hzW)
    rw [wt_eq i j z hz h1 h2, hF]
    have b1 : ‖D.KS i j v z‖ ≤ A * A * C * M := by
      rw [KS_eq D i j h1, div_eq_mul_inv, norm_mul]
      have h3 : ‖Ds D i j z v‖ ≤ A * (C * M) :=
        ((Ds D i j z).le_opNorm v).trans (mul_le_mul hK.2 hv (norm_nonneg _) hA0)
      exact (mul_le_mul h3 hK.1 (norm_nonneg _) (by positivity)).trans_eq (by ring)
    have b2 : ‖w j (sig D i j z) / da D i j z‖ ≤ A * C * M := by
      rw [div_eq_mul_inv, norm_mul]
      have h3 := hw j (sig D i j z) (ball_subset_ball (by norm_num) h2)
      exact (mul_le_mul h3 hK.1 (norm_nonneg _) (by positivity)).trans_eq (by ring)
    have b3 := hθb i j z hzW
    refine (norm_sub_le _ _).trans ((add_le_add ((norm_add_le _ _).trans (add_le_add b1 b2))
      b3).trans ?_)
    have : 0 ≤ C * M := mul_nonneg hC.le hM
    nlinarith

theorem sol_unique (hL : D.LinearSolvable) {v : E} {w : Fin m → ℂ → ℂ}
    (h : IsSol D (fun _ _ _ => 0) v w) : v = 0 ∧ ∀ i, ∀ z ∈ Vd, w i z = 0 := by
  obtain ⟨C, -, -, huniq⟩ := hL (3 / 4) le_rfl (by norm_num)
  obtain ⟨hwd, hwm, heq⟩ := h
  have hsub : ball (0 : ℂ) (3 / 4) ⊆ Vd := ball_subset_ball (by norm_num)
  obtain ⟨hv, hw⟩ := huniq v w ⟨fun i => (hwd i).mono hsub, hwm⟩
    (fun i j z hz => (heq i j z (overlap_sub_Wd D i j hz)).symm)
  refine ⟨hv, fun i z hz => ?_⟩
  obtain ⟨j, h1, h2⟩ := D.cover i z (ball_subset_ball (by norm_num) hz)
  have hzW : z ∈ Wd D i j := ⟨hz, h1, ball_subset_ball (by norm_num) h2⟩
  have h3 := heq i j z hzW
  have h4 : w j (D.g i j z 0) = 0 := hw j _ (ball_subset_ball (by norm_num) h2)
  have h5 : D.KS i j v z = 0 := by
    rw [KS_eq D i j h1, hv, map_zero, zero_div]
  simp only [CousinDatum.δ, h4, h5, zero_div, zero_sub, zero_add] at h3
  exact neg_eq_zero.1 h3.symm

theorem IsSol.sub {θ θ' : Fin m → Fin m → ℂ → ℂ} {v v' : E} {w w' : Fin m → ℂ → ℂ}
    (h : IsSol D θ v w) (h' : IsSol D θ' v' w') :
    IsSol D (fun i j z => θ i j z - θ' i j z) (v - v') (fun i z => w i z - w' i z) := by
  refine ⟨fun i => (h.1 i).sub (h'.1 i), fun i hi => by
    show w i 0 - w' i 0 = 0
    rw [h.2.1 i hi, h'.2.1 i hi, sub_zero], fun i j z hz => ?_⟩
  show θ i j z - θ' i j z = _
  rw [h.2.2 i j z hz, h'.2.2 i j z hz]
  simp only [CousinDatum.δ, KS_eq D i j hz.2.1, map_sub]
  ring

theorem IsSol.smul {θ : Fin m → Fin m → ℂ → ℂ} {v : E} {w : Fin m → ℂ → ℂ} (h : IsSol D θ v w)
    (c : ℂ) : IsSol D (fun i j z => c * θ i j z) (c • v) (fun i z => c * w i z) := by
  refine ⟨fun i => (h.1 i).const_mul c, fun i hi => by
    show c * w i 0 = 0
    rw [h.2.1 i hi, mul_zero], fun i j z hz => ?_⟩
  show c * θ i j z = _
  rw [h.2.2 i j z hz]
  simp only [CousinDatum.δ, KS_eq D i j hz.2.1, map_smul, smul_eq_mul]
  ring

theorem IsSol.congr {θ θ' : Fin m → Fin m → ℂ → ℂ} {v : E} {w : Fin m → ℂ → ℂ} (h : IsSol D θ v w)
    (e : ∀ i j, ∀ z ∈ Wd D i j, θ i j z = θ' i j z) : IsSol D θ' v w :=
  ⟨h.1, h.2.1, fun i j z hz => (e i j z hz).symm.trans (h.2.2 i j z hz)⟩

theorem IsSol.eq (hL : D.LinearSolvable) {θ : Fin m → Fin m → ℂ → ℂ} {v v' : E}
    {w w' : Fin m → ℂ → ℂ} (h : IsSol D θ v w) (h' : IsSol D θ v' w') :
    v = v' ∧ ∀ i, ∀ z ∈ Vd, w i z = w' i z := by
  have h1 := (h.sub D h').congr D (θ' := fun _ _ _ => 0) (fun i j z _ => sub_self _)
  obtain ⟨a, b⟩ := sol_unique D hL h1
  exact ⟨sub_eq_zero.1 a, fun i z hz => sub_eq_zero.1 (b i z hz)⟩

/-! ### Holomorphic dependence on parameters -/

theorem hasFDerivAt_of_sq {X Y : Type*} [NormedAddCommGroup X] [NormedSpace ℂ X]
    [NormedAddCommGroup Y] [NormedSpace ℂ Y] {f : X → Y} {L : X →L[ℂ] Y} {x : X} {C r : ℝ}
    (hr : 0 < r) (h : ∀ h : X, ‖h‖ ≤ r → ‖f (x + h) - f x - L h‖ ≤ C * ‖h‖ ^ 2) :
    HasFDerivAt f L x := by
  rw [hasFDerivAt_iff_isLittleO_nhds_zero]
  have h1 : (fun h : X => f (x + h) - f x - L h) =O[𝓝 0] fun h => ‖h‖ ^ 2 := by
    refine Asymptotics.IsBigO.of_bound C ?_
    filter_upwards [closedBall_mem_nhds (0 : X) hr] with y hy
    rw [norm_pow, norm_norm]
    exact h y (mem_closedBall_zero_iff.1 hy)
  exact h1.trans_isLittleO (Asymptotics.isLittleO_norm_pow_id one_lt_two)

theorem taylor_two {f : ℂ → ℂ} {δ M : ℝ} (hδ : 0 < δ) (hf : DifferentiableOn ℂ f (ball 0 (2 * δ)))
    (hM : ∀ t ∈ ball (0 : ℂ) (2 * δ), ‖f t‖ ≤ M) {t : ℂ} (ht : ‖t‖ ≤ δ / 2) :
    ‖f t - f 0 - t * deriv f 0‖ ≤ 2 * M * (‖t‖ / δ) ^ 2 ∧ ‖deriv f 0‖ ≤ M / δ := by
  have hM0 : 0 ≤ M := (norm_nonneg _).trans (hM 0 (mem_ball_self (by positivity)))
  have hsub : closedBall (0 : ℂ) δ ⊆ ball 0 (2 * δ) := closedBall_subset_ball (by linarith)
  have hcl : DiffContOnCl ℂ f (ball 0 δ) := by
    refine DifferentiableOn.diffContOnCl (hf.mono ?_)
    rw [closure_ball (0 : ℂ) hδ.ne']; exact hsub
  have hsph : ∀ z ∈ sphere (0 : ℂ) δ, ‖f z‖ ≤ M := fun z hz =>
    hM z (hsub (sphere_subset_closedBall hz))
  refine ⟨?_, Complex.norm_deriv_le_of_forall_mem_sphere_norm_le hδ hcl hsph⟩
  have htb : t ∈ ball (0 : ℂ) (2 * δ) := mem_ball_zero_iff.2 (by linarith)
  have hs := hasSum_cf hf htb
  have h2 := (hasSum_nat_add_iff' (f := fun n => t ^ n • cf n f) 2).2 hs
  have e : ∑ i ∈ Finset.range 2, t ^ i • cf i f = f 0 + t * deriv f 0 := by
    rw [Finset.sum_range_succ, Finset.sum_range_one]
    simp [cf, iteratedDeriv_one]
  rw [e] at h2
  have hq : ‖t‖ / δ ≤ 1 / 2 := by rw [div_le_iff₀ hδ]; linarith
  have hq0 : 0 ≤ ‖t‖ / δ := div_nonneg (norm_nonneg _) hδ.le
  have hb : ∀ n, ‖t ^ (n + 2) • cf (n + 2) f‖ ≤ M * (‖t‖ / δ) ^ 2 * (1 / 2) ^ n := by
    intro n
    rw [norm_smul, norm_pow]
    refine (mul_le_mul_of_nonneg_left (norm_cf_le hδ hcl hsph _)
      (pow_nonneg (norm_nonneg _) _)).trans ?_
    have e2 : ‖t‖ ^ (n + 2) * (M / δ ^ (n + 2)) = M * (‖t‖ / δ) ^ 2 * (‖t‖ / δ) ^ n := by
      rw [div_pow, div_pow, pow_add]; field_simp; ring
    rw [e2]
    exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hq0 hq n)
      (mul_nonneg hM0 (pow_nonneg hq0 _))
  have hg : HasSum (fun n : ℕ => M * (‖t‖ / δ) ^ 2 * (1 / 2 : ℝ) ^ n)
      (M * (‖t‖ / δ) ^ 2 * 2) := hasSum_geometric_two.mul_left _
  have e3 : f t - f 0 - t * deriv f 0 = f t - (f 0 + t * deriv f 0) := by ring
  rw [e3, ← h2.tsum_eq]
  exact (tsum_of_norm_bounded hg hb).trans_eq (by ring)

theorem differentiableOn_line {θ : ℂ → E → ℂ} {W : Set ℂ} (hW : IsOpen W)
    (hθ : DifferentiableOn ℂ (fun p : ℂ × E => θ p.1 p.2) (W ×ˢ ball 0 1)) {z : ℂ} (hz : z ∈ W)
    {τ0 e : E} {r : ℝ} (hline : ∀ t : ℂ, ‖t‖ < r → τ0 + t • e ∈ ball (0 : E) 1) :
    DifferentiableOn ℂ (fun t : ℂ => θ z (τ0 + t • e)) (ball 0 r) := by
  intro t ht
  have hm := hline t (mem_ball_zero_iff.1 ht)
  have h1 : DifferentiableAt ℂ (fun t : ℂ => ((z, τ0 + t • e) : ℂ × E)) t :=
    (differentiableAt_const z).prod
      ((differentiableAt_const τ0).add (differentiableAt_id.smul_const e))
  have h2 : DifferentiableAt ℂ (fun p : ℂ × E => θ p.1 p.2)
      ((fun t : ℂ => ((z, τ0 + t • e) : ℂ × E)) t) :=
    hθ.differentiableAt ((hW.prod isOpen_ball).mem_nhds ⟨hz, hm⟩)
  exact (h2.comp t h1).differentiableWithinAt

set_option maxHeartbeats 1600000 in
theorem exists_sol_param (hL : D.LinearSolvable) : ∃ C : ℝ, 0 < C ∧ ∀ (M : ℝ)
    (θ : Fin m → Fin m → ℂ → E → ℂ), 0 ≤ M →
    (∀ i j, DifferentiableOn ℂ (fun p : ℂ × E => θ i j p.1 p.2) (Wd D i j ×ˢ ball 0 1)) →
    (∀ τ ∈ ball (0 : E) 1, IsCoc D (fun i j z => θ i j z τ) M) →
    ∃ (v : E → E) (w : Fin m → ℂ → E → ℂ),
      (∀ τ ∈ ball (0 : E) 1, IsSol D (fun i j z => θ i j z τ) (v τ) (fun i z => w i z τ) ∧
        ‖v τ‖ ≤ C * M ∧ ∀ i, ∀ z ∈ Vd, ‖w i z τ‖ ≤ C * M) ∧
      DifferentiableOn ℂ v (ball 0 1) ∧
      ∀ i, DifferentiableOn ℂ (fun p : ℂ × E => w i p.1 p.2) (Vd ×ˢ ball 0 1) := by
  classical
  obtain ⟨C, hC, hsol⟩ := exists_sol D hL
  refine ⟨C, hC, fun M θ hM hθd hθ => ?_⟩
  have hex : ∀ τ : E, ∃ (v : E) (w : Fin m → ℂ → ℂ), τ ∈ ball (0 : E) 1 →
      IsSol D (fun i j z => θ i j z τ) v w ∧ ‖v‖ ≤ C * M ∧ ∀ i, ∀ z ∈ Vd, ‖w i z‖ ≤ C * M := by
    intro τ
    by_cases h : τ ∈ ball (0 : E) 1
    · obtain ⟨v, w, h1⟩ := hsol M _ hM (hθ τ h)
      exact ⟨v, w, fun _ => h1⟩
    · exact ⟨0, 0, fun h' => absurd h' h⟩
  choose v w0 hvw using hex
  obtain ⟨w, hw⟩ : ∃ w : Fin m → ℂ → E → ℂ, w = fun i z τ => w0 τ i z := ⟨_, rfl⟩
  have hw' : ∀ τ i z, w i z τ = w0 τ i z := fun τ i z => by rw [hw]
  have main : ∀ τ0 ∈ ball (0 : E) 1, DifferentiableAt ℂ v τ0 ∧ ∀ i, ∀ z0 ∈ Vd,
      DifferentiableAt ℂ (fun p : ℂ × E => w i p.1 p.2) (z0, τ0) := by
    intro τ0 hτ0
    have hτ0' : ‖τ0‖ < 1 := mem_ball_zero_iff.1 hτ0
    obtain ⟨δ, hδdef⟩ : ∃ δ : ℝ, δ = (1 - ‖τ0‖) / 4 := ⟨_, rfl⟩
    have hδ : 0 < δ := by rw [hδdef]; linarith
    have hline : ∀ (e : E), ‖e‖ ≤ 1 → ∀ t : ℂ, ‖t‖ < 2 * δ → τ0 + t • e ∈ ball (0 : E) 1 := by
      intro e he t ht
      rw [mem_ball_zero_iff]
      have h1 : ‖t • e‖ ≤ ‖t‖ := by
        rw [norm_smul]; exact mul_le_of_le_one_right (norm_nonneg _) he
      exact (norm_add_le _ _).trans_lt (by linarith)
    have hopen : ∀ i j, IsOpen (Wd D i j ×ˢ ball (0 : E) 1) := fun i j =>
      (isOpen_Wd D i j).prod isOpen_ball
    have han : ∀ i j, ∀ z ∈ Wd D i j, AnalyticAt ℂ (fun p : ℂ × E => θ i j p.1 p.2) (z, τ0) :=
      fun i j z hz => analyticAt_of_differentiableOn (hopen i j) (hθd i j) ⟨hz, hτ0⟩
    obtain ⟨dθ, hdθ⟩ : ∃ dθ : Fin m → Fin m → ℂ → (E →L[ℂ] ℂ), dθ = fun i j z =>
        (fderiv ℂ (fun p : ℂ × E => θ i j p.1 p.2) (z, τ0)).comp
          (ContinuousLinearMap.inr ℂ ℂ E) := ⟨_, rfl⟩
    have hpart : ∀ i j, ∀ z ∈ Wd D i j, HasFDerivAt (fun τ => θ i j z τ) (dθ i j z) τ0 := by
      intro i j z hz
      have h1 : HasFDerivAt (fun τ : E => (z, τ)) (ContinuousLinearMap.inr ℂ ℂ E) τ0 :=
        (hasFDerivAt_const z τ0).prod (hasFDerivAt_id (𝕜 := ℂ) τ0)
      rw [hdθ]
      exact (han i j z hz).differentiableAt.hasFDerivAt.comp (f := fun τ : E => (z, τ)) τ0 h1
    have hlinefun : ∀ i j, ∀ z ∈ Wd D i j, ∀ e : E, ‖e‖ ≤ 1 →
        DifferentiableOn ℂ (fun t : ℂ => θ i j z (τ0 + t • e)) (ball 0 (2 * δ)) ∧
        (∀ t ∈ ball (0 : ℂ) (2 * δ), ‖θ i j z (τ0 + t • e)‖ ≤ M) ∧
        deriv (fun t : ℂ => θ i j z (τ0 + t • e)) 0 = dθ i j z e := by
      intro i j z hz e he
      refine ⟨differentiableOn_line (isOpen_Wd D i j) (hθd i j) hz (hline e he),
        fun t ht => ?_, ?_⟩
      · exact (hθ _ (hline e he t (mem_ball_zero_iff.1 ht))).2.1 i j z hz
      · have h1 : HasDerivAt (fun t : ℂ => τ0 + t • e) e 0 := by
          simpa using ((hasDerivAt_id (0 : ℂ)).smul_const e).const_add τ0
        have h2 : HasFDerivAt (fun τ => θ i j z τ) (dθ i j z) (τ0 + (0 : ℂ) • e) := by
          rw [zero_smul, add_zero]; exact hpart i j z hz
        exact (h2.comp_hasDerivAt (0 : ℂ) h1).deriv
    have hdb : ∀ i j, ∀ z ∈ Wd D i j, ∀ e : E, ‖dθ i j z e‖ ≤ M / δ * ‖e‖ := by
      intro i j z hz e
      have unit : ∀ e : E, ‖e‖ ≤ 1 → ‖dθ i j z e‖ ≤ M / δ := by
        intro e he
        obtain ⟨h1, h2, h3⟩ := hlinefun i j z hz e he
        rw [← h3]
        exact (taylor_two hδ h1 h2 (t := 0) (by simp; positivity)).2
      rcases eq_or_ne e 0 with rfl | he
      · simp
      have hn : 0 < ‖e‖ := norm_pos_iff.2 he
      have h1 := unit ((‖e‖ : ℂ)⁻¹ • e) (by
        rw [norm_smul, norm_inv, Complex.norm_real, norm_norm, inv_mul_cancel₀ hn.ne'])
      rw [map_smul, norm_smul, norm_inv, Complex.norm_real, norm_norm, inv_mul_le_iff₀ hn] at h1
      exact h1.trans_eq (mul_comm _ _)
    have hdcoc : ∀ e : E, IsCoc D (fun i j z => dθ i j z e) (M / δ * ‖e‖) := by
      intro e
      refine ⟨fun i j => ?_, fun i j z hz => hdb i j z hz e, fun i j k z hij hik => ?_⟩
      · intro z hz
        have h1 : DifferentiableAt ℂ (fun x : ℂ => fderiv ℂ (fun p : ℂ × E => θ i j p.1 p.2) (x, τ0)) z :=
          (han i j z hz).fderiv.differentiableAt.comp (f := fun x : ℂ => (x, τ0)) z
            (differentiableAt_id.prod (differentiableAt_const _))
        have h2 := h1.clm_apply (differentiableAt_const ((0, e) : ℂ × E))
        rw [hdθ]
        exact h2.differentiableWithinAt
      · have hy := (Wd_triple D hij hik).1
        have h1 := hpart i k z hik
        have h2 := (hpart i j z hij).add
          ((hpart j k _ hy).mul_const (da D i j z)⁻¹)
        have h3 : (fun τ => θ i k z τ) =ᶠ[𝓝 τ0]
            fun τ => θ i j z τ + θ j k (sig D i j z) τ * (da D i j z)⁻¹ := by
          filter_upwards [isOpen_ball.mem_nhds hτ0] with τ hτ
          rw [← div_eq_mul_inv]
          exact (hθ τ hτ).2.2 i j k z hij hik
        have h4 := h1.unique (h2.congr_of_eventuallyEq h3)
        show dθ i k z e = dθ i j z e + dθ j k (sig D i j z) e / da D i j z
        rw [h4, ContinuousLinearMap.add_apply, ContinuousLinearMap.smul_apply, smul_eq_mul,
          div_eq_inv_mul]
    have hdex : ∀ e : E, ∃ (v' : E) (w' : Fin m → ℂ → ℂ), IsSol D (fun i j z => dθ i j z e) v' w' ∧
        ‖v'‖ ≤ C * (M / δ * ‖e‖) ∧ ∀ i, ∀ z ∈ Vd, ‖w' i z‖ ≤ C * (M / δ * ‖e‖) := fun e =>
      hsol _ _ (mul_nonneg (div_nonneg hM hδ.le) (norm_nonneg _)) (hdcoc e)
    choose v' w' hs' hv' hw1 using hdex
    have hadd : ∀ e e', v' (e + e') = v' e + v' e' ∧
        ∀ i, ∀ z ∈ Vd, w' (e + e') i z = w' e i z + w' e' i z := by
      intro e e'
      have h1 := ((hs' e).sub D ((hs' e').smul D (-1))).congr D
        (θ' := fun i j z => dθ i j z (e + e')) (fun i j z _ => by simp only [map_add]; ring)
      obtain ⟨a, b⟩ := (hs' (e + e')).eq D hL h1
      refine ⟨by rw [a]; module, fun i z hz => by rw [b i z hz]; ring⟩
    have hsmul : ∀ (c : ℂ) e, v' (c • e) = c • v' e ∧
        ∀ i, ∀ z ∈ Vd, w' (c • e) i z = c * w' e i z := by
      intro c e
      have h1 := ((hs' e).smul D c).congr D (θ' := fun i j z => dθ i j z (c • e))
        (fun i j z _ => by simp only [map_smul, smul_eq_mul])
      obtain ⟨a, b⟩ := (hs' (c • e)).eq D hL h1
      exact ⟨a, b⟩
    obtain ⟨Lv, hLv⟩ : ∃ Lv : E →L[ℂ] E, ∀ e, Lv e = v' e := by
      refine ⟨LinearMap.mkContinuous
        { toFun := v', map_add' := fun a b => (hadd a b).1, map_smul' := fun c e => (hsmul c e).1 }
        (C * (M / δ)) (fun e => ?_), fun e => rfl⟩
      exact (hv' e).trans_eq (by ring)
    have hrem : ∀ h : E, ‖h‖ ≤ δ / 2 →
        ‖v (τ0 + h) - v τ0 - v' h‖ ≤ C * (2 * M * (‖h‖ / δ) ^ 2) ∧
        ∀ i, ∀ z ∈ Vd, ‖w i z (τ0 + h) - w i z τ0 - w' h i z‖ ≤ C * (2 * M * (‖h‖ / δ) ^ 2) := by
      intro h hh
      have hτh : τ0 + h ∈ ball (0 : E) 1 := by
        rw [mem_ball_zero_iff]
        exact (norm_add_le _ _).trans_lt (by linarith)
      have hRb : ∀ i j, ∀ z ∈ Wd D i j,
          ‖θ i j z (τ0 + h) - θ i j z τ0 - dθ i j z h‖ ≤ 2 * M * (‖h‖ / δ) ^ 2 := by
        intro i j z hz
        rcases eq_or_ne h 0 with rfl | h0
        · simp
        have hn : 0 < ‖h‖ := norm_pos_iff.2 h0
        obtain ⟨e, he⟩ : ∃ e : E, e = (‖h‖ : ℂ)⁻¹ • h := ⟨_, rfl⟩
        have he1 : ‖e‖ ≤ 1 := by
          rw [he, norm_smul, norm_inv, Complex.norm_real, norm_norm, inv_mul_cancel₀ hn.ne']
        have hhe : ((‖h‖ : ℂ)) • e = h := by
          rw [he, smul_inv_smul₀]; exact_mod_cast hn.ne'
        obtain ⟨h1, h2, h3⟩ := hlinefun i j z hz e he1
        have h4 := (taylor_two hδ h1 h2 (t := (‖h‖ : ℂ)) (by simpa using hh)).1
        have h5 : (‖h‖ : ℂ) * dθ i j z e = dθ i j z h := by
          rw [← smul_eq_mul, ← map_smul, hhe]
        rw [h3, h5, hhe, zero_smul, add_zero, Complex.norm_real, norm_norm] at h4
        exact h4
      have hsR : IsSol D (fun i j z => θ i j z (τ0 + h) - θ i j z τ0 - dθ i j z h)
          (v (τ0 + h) - v τ0 - v' h) (fun i z => w0 (τ0 + h) i z - w0 τ0 i z - w' h i z) :=
        (((hvw _ hτh).1).sub D (hvw τ0 hτ0).1).sub D (hs' h)
      have hRc : IsCoc D (fun i j z => θ i j z (τ0 + h) - θ i j z τ0 - dθ i j z h)
          (2 * M * (‖h‖ / δ) ^ 2) := by
        refine ⟨fun i j => ?_, hRb, fun i j k z hij hik => ?_⟩
        · exact (((hθ _ hτh).1 i j).sub ((hθ _ hτ0).1 i j)).sub ((hdcoc h).1 i j)
        · have e1 := (hθ _ hτh).2.2 i j k z hij hik
          have e2 := (hθ _ hτ0).2.2 i j k z hij hik
          have e3 := (hdcoc h).2.2 i j k z hij hik
          dsimp only at e1 e2 e3 ⊢
          rw [e1, e2, e3]
          ring
      obtain ⟨v2, w2, hs2, hv2, hw2⟩ := hsol _ _
        (mul_nonneg (mul_nonneg zero_le_two hM) (sq_nonneg _)) hRc
      obtain ⟨a, b⟩ := hsR.eq D hL hs2
      refine ⟨a ▸ hv2, fun i z hz => ?_⟩
      rw [hw', hw', b i z hz]
      exact hw2 i z hz
    have hsq : ∀ h : E, C * (2 * M * (‖h‖ / δ) ^ 2) = (C * 2 * M / δ ^ 2) * ‖h‖ ^ 2 := by
      intro h; rw [div_pow]; ring
    have hδ2 : 0 < δ / 2 := half_pos hδ
    refine ⟨(hasFDerivAt_of_sq (L := Lv) (C := C * 2 * M / δ ^ 2) hδ2 fun h hh => ?_).differentiableAt, fun i z0 hz0 => ?_⟩
    · rw [hLv, ← hsq]; exact (hrem h hh).1
    -- joint differentiability
    obtain ⟨ρ, hρ, hρsub⟩ := Metric.isOpen_iff.1 (isOpen_ball (x := (0 : ℂ)) (ε := 7 / 8)) z0 hz0
    have hwz : DifferentiableAt ℂ (fun z => w i z τ0) z0 := by
      have h1 : (fun z => w i z τ0) = w0 τ0 i := by funext z; rw [hw']
      rw [h1]
      exact ((hvw τ0 hτ0).1.1 i).differentiableAt (isOpen_ball.mem_nhds hz0)
    obtain ⟨Lw, hLw⟩ : ∃ Lw : E →L[ℂ] ℂ, ∀ e, Lw e = w' e i z0 := by
      refine ⟨LinearMap.mkContinuous
        { toFun := fun e => w' e i z0, map_add' := fun a b => (hadd a b).2 i z0 hz0,
          map_smul' := fun c e => (hsmul c e).2 i z0 hz0 } (C * (M / δ)) (fun e => ?_),
        fun e => rfl⟩
      exact (hw1 e i z0 hz0).trans_eq (by ring)
    have hρ2 : 0 < ρ / 2 := half_pos hρ
    have hlip : ∀ (e : E) (z : ℂ), ‖z - z0‖ < ρ / 4 →
        ‖w' e i z - w' e i z0‖ ≤ (C * (M / δ * ‖e‖)) / (ρ / 4) * ‖z - z0‖ := by
      intro e z hz
      have hB : 0 ≤ C * (M / δ * ‖e‖) :=
        mul_nonneg hC.le (mul_nonneg (div_nonneg hM hδ.le) (norm_nonneg _))
      have hin : ∀ x ∈ ball z0 (ρ / 2), x ∈ Vd := fun x hx =>
        hρsub (ball_subset_ball (by linarith) hx)
      have hd : ∀ x ∈ ball z0 (ρ / 4), DifferentiableAt ℂ (w' e i) x := fun x hx =>
        ((hs' e).1 i).differentiableAt (isOpen_ball.mem_nhds
          (hin x (ball_subset_ball (by linarith) hx)))
      have hder : ∀ x ∈ ball z0 (ρ / 4), ‖deriv (w' e i) x‖ ≤ (C * (M / δ * ‖e‖)) / (ρ / 4) := by
        intro x hx
        have hsub : closedBall x (ρ / 4) ⊆ ball z0 (ρ / 2 + ρ / 8) := by
          intro y hy
          have h1 := mem_closedBall.1 hy
          have h2 := mem_ball.1 hx
          have h3 := dist_triangle y x z0
          rw [mem_ball]; linarith
        have hin' : closedBall x (ρ / 4) ⊆ Vd := fun y hy =>
          hρsub (ball_subset_ball (by linarith) (hsub hy))
        refine Complex.norm_deriv_le_of_forall_mem_sphere_norm_le (by positivity) ?_
          (fun y hy => hw1 e i y (hin' (sphere_subset_closedBall hy)))
        refine DifferentiableOn.diffContOnCl (((hs' e).1 i).mono ?_)
        rw [closure_ball x (by positivity : ρ / 4 ≠ 0)]; exact hin'
      exact (convex_ball z0 (ρ / 4)).norm_image_sub_le_of_norm_deriv_le hd hder
        (mem_ball_self (by positivity)) (mem_ball_iff_norm.2 hz)
    obtain ⟨A, hA⟩ : ∃ A : ℂ, A = deriv (fun z => w i z τ0) z0 := ⟨_, rfl⟩
    refine (HasFDerivAt.differentiableAt (f' := A • ContinuousLinearMap.fst ℂ ℂ E
      + Lw.comp (ContinuousLinearMap.snd ℂ ℂ E)) ?_)
    rw [hasFDerivAt_iff_isLittleO_nhds_zero]
    have t1 : (fun p : ℂ × E => w i (z0 + p.1) τ0 - w i z0 τ0 - p.1 * A) =o[𝓝 0] fun p => p := by
      have h1 := hasDerivAt_iff_isLittleO_nhds_zero.1 (hA ▸ hwz.hasDerivAt)
      have h2 : Tendsto (fun p : ℂ × E => p.1) (𝓝 0) (𝓝 0) := continuous_fst.tendsto 0
      refine (h1.comp_tendsto h2).trans_isBigO (Asymptotics.isBigO_of_le _ fun p => norm_fst_le p)
        |>.congr_left fun p => ?_
      simp [smul_eq_mul]
    have t2 : (fun p : ℂ × E => (w i (z0 + p.1) (τ0 + p.2) - w i (z0 + p.1) τ0 - w' p.2 i (z0 + p.1))
        + (w' p.2 i (z0 + p.1) - w' p.2 i z0)) =O[𝓝 0] fun p => ‖p‖ ^ 2 := by
      refine Asymptotics.IsBigO.of_bound (C * 2 * M / δ ^ 2 + C * (M / δ) / (ρ / 4)) ?_
      have hsmall : ball (0 : ℂ × E) (min (ρ / 4) (δ / 2)) ∈ 𝓝 (0 : ℂ × E) :=
        ball_mem_nhds _ (lt_min (by positivity) hδ2)
      filter_upwards [hsmall] with p hp
      rw [mem_ball_zero_iff, lt_min_iff] at hp
      have hp1 : ‖p.1‖ < ρ / 4 := (norm_fst_le p).trans_lt hp.1
      have hp2 : ‖p.2‖ ≤ δ / 2 := ((norm_snd_le p).trans_lt hp.2).le
      have hz : z0 + p.1 ∈ Vd := by
        refine hρsub (mem_ball_iff_norm.2 ?_)
        rw [add_sub_cancel_left]; linarith
      have a := (hrem p.2 hp2).2 i _ hz
      rw [hsq] at a
      have b := hlip p.2 (z0 + p.1) (by rwa [add_sub_cancel_left])
      rw [add_sub_cancel_left] at b
      rw [norm_pow, norm_norm, add_mul]
      refine (norm_add_le _ _).trans (add_le_add (a.trans ?_) (b.trans ?_))
      · exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) (norm_snd_le p) 2)
          (div_nonneg (mul_nonneg (mul_nonneg hC.le zero_le_two) hM) (sq_nonneg _))
      · have e : C * (M / δ * ‖p.2‖) / (ρ / 4) * ‖p.1‖
            = C * (M / δ) / (ρ / 4) * (‖p.2‖ * ‖p.1‖) := by ring
        rw [e, sq]
        exact mul_le_mul_of_nonneg_left (mul_le_mul (norm_snd_le p) (norm_fst_le p)
          (norm_nonneg _) (norm_nonneg _))
          (div_nonneg (mul_nonneg hC.le (div_nonneg hM hδ.le)) (by positivity))
    have t3 := t1.add (t2.trans_isLittleO (Asymptotics.isLittleO_norm_pow_id one_lt_two))
    refine t3.congr_left fun p => ?_
    simp only [Prod.fst_add, Prod.snd_add, ContinuousLinearMap.add_apply,
      ContinuousLinearMap.smul_apply, ContinuousLinearMap.coe_fst', ContinuousLinearMap.comp_apply,
      ContinuousLinearMap.coe_snd', hLw, smul_eq_mul]
    ring
  refine ⟨v, w, fun τ hτ => ?_, fun τ hτ => (main τ hτ).1.differentiableWithinAt,
    fun i p hp => ((main p.2 hp.2).2 i p.1 hp.1).differentiableWithinAt⟩
  have e : (fun i z => w i z τ) = w0 τ := by funext i z; exact hw' τ i z
  obtain ⟨h1, h2, h3⟩ := hvw τ hτ
  refine ⟨e ▸ h1, h2, fun i z hz => ?_⟩
  rw [hw']; exact h3 i z hz

end ImplicitAtlas.Impl.Full.XP.TerminalAnalysis.RecoveredCurveFamilies.Charts.Smooth.Universality.Cousin
