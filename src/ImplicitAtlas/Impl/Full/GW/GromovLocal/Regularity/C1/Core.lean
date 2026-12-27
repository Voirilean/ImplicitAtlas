import Mathlib
import ImplicitAtlas.Specs.Full.GW.GromovRegularitySteps

/-!
# `C¹` regularity at a puncture, given the planar singular integral operators

The equation is rewritten as `∂̄u = Q(u) ∂u` with `Q 0 = 0`. The localisation `f = χu`
satisfies `∂̄f = M ∂f + k` with `M` small and Hölder and `k` smooth. A Hölder solution of
`w = M (S w) + k` is found by iteration, and an `L²` identity shows `f = T w`.
-/

noncomputable section
set_option maxSynthPendingDepth 3

open MeasureTheory Metric Set Filter Complex
open scoped ContDiff Topology

namespace ImplicitAtlas.Impl.Full.GW.GromovLocal.Regularity.C1.Core

abbrev Cn (n : ℕ) := EuclideanSpace ℂ (Fin n)

def pd {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] (e : ℂ) (f : ℂ → F) (z : ℂ) : F :=
  fderiv ℝ f z e

variable {n : ℕ}

/-- Bounded Hölder data supported in the unit disc. -/
structure Adm (α : ℝ) (w : ℂ → Cn n) (D : ℝ) : Prop where
  bound : ∀ z, ‖w z‖ ≤ D
  holder : ∀ z z', ‖w z - w z'‖ ≤ D * ‖z - z'‖ ^ α
  supp : ∀ z, 1 < ‖z‖ → w z = 0

/-- The properties of the Cauchy transform `T` and the Beurling transform `S` used here. -/
structure Ops (n : ℕ) where
  T : (ℂ → Cn n) → ℂ → Cn n
  S : (ℂ → Cn n) → ℂ → Cn n
  deriv : ∀ α : ℝ, 0 < α → α < 1 → ∀ w D, Adm α w D → ContDiff ℝ 1 (T w) ∧
    (∀ z, pd 1 (T w) z = S w z + w z) ∧ (∀ z, pd I (T w) z = I • (S w z - w z))
  holder : ∀ α : ℝ, 0 < α → α < 1 → ∃ K : ℝ, 0 ≤ K ∧ ∀ w D, Adm α w D →
    (∀ z, ‖S w z‖ ≤ K * D) ∧ (∀ z z', ‖S w z - S w z'‖ ≤ K * D * ‖z - z'‖ ^ α)
  add : ∀ α : ℝ, 0 < α → α < 1 → ∀ w w' D D', Adm α w D → Adm α w' D' →
    ∀ z, S (fun y => w y + w' y) z = S w z + S w' z
  decay : ∀ α : ℝ, 0 < α → α < 1 → ∀ w D, Adm α w D → ∃ K : ℝ, ∀ z, 2 ≤ ‖z‖ →
    ‖T w z‖ ≤ K / ‖z‖ ∧ ‖S w z‖ ≤ K / ‖z‖ ^ 2
  energy : ∀ d : ℂ → Cn n, ContDiff ℝ 1 d → HasCompactSupport d →
    ∫ z, ‖pd 1 d z + I • pd I d z‖ ^ 2 = ∫ z, ‖pd 1 d z - I • pd I d z‖ ^ 2

theorem Adm.nonneg {α D : ℝ} {w : ℂ → Cn n} (h : Adm α w D) : 0 ≤ D :=
  (norm_nonneg _).trans (h.bound 0)

theorem Adm.zero (α : ℝ) : Adm α (fun _ => (0 : Cn n)) 0 :=
  ⟨fun _ => by simp, fun _ _ => by simp, fun _ _ => rfl⟩

theorem Adm.add {α D D' : ℝ} {w w' : ℂ → Cn n} (h : Adm α w D) (h' : Adm α w' D') :
    Adm α (fun z => w z + w' z) (D + D') := by
  refine ⟨fun z => (norm_add_le _ _).trans (add_le_add (h.bound z) (h'.bound z)),
    fun z z' => ?_, fun z hz => by simp [h.supp z hz, h'.supp z hz]⟩
  have e : w z + w' z - (w z' + w' z') = (w z - w z') + (w' z - w' z') := by abel
  rw [e, add_mul]
  exact (norm_add_le _ _).trans (add_le_add (h.holder z z') (h'.holder z z'))

theorem Adm.sum {α : ℝ} {w : ℕ → ℂ → Cn n} {D : ℕ → ℝ} (h : ∀ i, Adm α (w i) (D i)) (N : ℕ) :
    Adm α (fun z => ∑ i ∈ Finset.range N, w i z) (∑ i ∈ Finset.range N, D i) := by
  induction N with
  | zero => simpa using Adm.zero (n := n) α
  | succ N ih =>
    simp only [Finset.sum_range_succ]
    exact ih.add (h N)

/-- A contraction: `w = M (S w) + k` has a Hölder solution when `M` is small. -/
theorem fixed (ops : Ops n) {α : ℝ} (hα : 0 < α) (hα1 : α < 1)
    (M : ℂ → Cn n →L[ℝ] Cn n) (k : ℂ → Cn n) {m μ K D : ℝ} (hK0 : 0 ≤ K)
    (hK : ∀ w D, Adm α w D → (∀ z, ‖ops.S w z‖ ≤ K * D) ∧
      (∀ z z', ‖ops.S w z - ops.S w z'‖ ≤ K * D * ‖z - z'‖ ^ α))
    (hm : 0 ≤ m) (hμ : 0 ≤ μ) (hMb : ∀ z, ‖M z‖ ≤ m)
    (hMh : ∀ z z', ‖M z - M z'‖ ≤ μ * ‖z - z'‖ ^ α) (hMs : ∀ z, 1 < ‖z‖ → M z = 0)
    (hq : (m + μ) * K ≤ 1 / 2) (hk : Adm α k D) :
    ∃ w D', Adm α w D' ∧ ∀ z, w z = M z (ops.S w z) + k z := by
  have hD : 0 ≤ D := hk.nonneg
  set δ : ℕ → ℂ → Cn n := fun i =>
    Nat.rec (motive := fun _ => ℂ → Cn n) k (fun _ prev z => M z (ops.S prev z)) i with hδdef
  have hδ0 : δ 0 = k := rfl
  have hδs : ∀ i z, δ (i + 1) z = M z (ops.S (δ i) z) := fun i z => rfl
  have hδ : ∀ i, Adm α (δ i) (D * (1 / 2) ^ i) := by
    intro i
    induction i with
    | zero => simpa [hδ0] using hk
    | succ i ih =>
      set E := D * (1 / 2 : ℝ) ^ i with hE
      have hE0 : 0 ≤ E := by positivity
      have hstep : (m + μ) * (K * E) ≤ D * (1 / 2) ^ (i + 1) := by
        have := mul_le_mul_of_nonneg_right hq hE0
        calc (m + μ) * (K * E) = (m + μ) * K * E := by ring
          _ ≤ 1 / 2 * E := this
          _ = D * (1 / 2) ^ (i + 1) := by rw [hE, pow_succ]; ring
      obtain ⟨hS, hSh⟩ := hK _ _ ih
      refine ⟨fun z => ?_, fun z z' => ?_, fun z hz => by rw [hδs, hMs z hz]; rfl⟩
      · rw [hδs]
        refine le_trans ((M z).le_opNorm _) (le_trans ?_ hstep)
        refine mul_le_mul ?_ (hS z) (norm_nonneg _) (by positivity)
        exact (hMb z).trans (le_add_of_nonneg_right hμ)
      · rw [hδs, hδs]
        have e : M z (ops.S (δ i) z) - M z' (ops.S (δ i) z')
            = M z (ops.S (δ i) z - ops.S (δ i) z') + (M z - M z') (ops.S (δ i) z') := by
          rw [map_sub, ContinuousLinearMap.sub_apply]
          abel
        have hp : 0 ≤ ‖z - z'‖ ^ α := Real.rpow_nonneg (norm_nonneg _) _
        have h1 : ‖M z (ops.S (δ i) z - ops.S (δ i) z')‖ ≤ m * (K * E * ‖z - z'‖ ^ α) :=
          le_trans ((M z).le_opNorm _) (mul_le_mul (hMb z) (hSh z z') (norm_nonneg _) hm)
        have h2 : ‖(M z - M z') (ops.S (δ i) z')‖ ≤ μ * ‖z - z'‖ ^ α * (K * E) :=
          le_trans ((M z - M z').le_opNorm _)
            (mul_le_mul (hMh z z') (hS z') (norm_nonneg _) (mul_nonneg hμ hp))
        rw [e]
        refine le_trans (norm_add_le _ _) (le_trans (add_le_add h1 h2) ?_)
        calc m * (K * E * ‖z - z'‖ ^ α) + μ * ‖z - z'‖ ^ α * (K * E)
            = (m + μ) * (K * E) * ‖z - z'‖ ^ α := by ring
          _ ≤ D * (1 / 2) ^ (i + 1) * ‖z - z'‖ ^ α := mul_le_mul_of_nonneg_right hstep hp
  have hgeo : ∀ N : ℕ, HasSum (fun i => D * (1 / 2 : ℝ) ^ (i + N)) (2 * D * (1 / 2) ^ N) := by
    intro N
    have h := hasSum_geometric_two.mul_left (D * (1 / 2 : ℝ) ^ N)
    have e1 : (fun i => D * (1 / 2 : ℝ) ^ N * (1 / 2) ^ i) = fun i => D * (1 / 2) ^ (i + N) := by
      funext i; rw [pow_add]; ring
    have e2 : D * (1 / 2 : ℝ) ^ N * 2 = 2 * D * (1 / 2) ^ N := by ring
    rwa [e1, e2] at h
  have hsum : ∀ N z, Summable (fun i => δ (i + N) z) := fun N z =>
    Summable.of_norm_bounded _ (hgeo N).summable (fun i => (hδ (i + N)).bound z)
  set τ : ℕ → ℂ → Cn n := fun N z => ∑' i, δ (i + N) z with hτ
  have hτA : ∀ N, Adm α (τ N) (2 * D * (1 / 2) ^ N) := by
    intro N
    refine ⟨fun z => ?_, fun z z' => ?_, fun z hz => ?_⟩
    · exact tsum_of_norm_bounded (hgeo N) (fun i => (hδ (i + N)).bound z)
    · have e : τ N z - τ N z' = ∑' i, (δ (i + N) z - δ (i + N) z') :=
        (tsum_sub (hsum N z) (hsum N z')).symm
      rw [e]
      refine tsum_of_norm_bounded ((hgeo N).mul_right (‖z - z'‖ ^ α)) (fun i => ?_)
      exact (hδ (i + N)).holder z z'
    · show ∑' i, δ (i + N) z = 0
      have : (fun i => δ (i + N) z) = fun _ => (0 : Cn n) :=
        funext fun i => (hδ (i + N)).supp z hz
      rw [this, tsum_zero]
  set w : ℂ → Cn n := τ 0 with hwdef
  have hsum0 : ∀ z, Summable (fun i => δ i z) := fun z => by simpa using hsum 0 z
  have hwz : ∀ z, w z = ∑' i, δ i z := fun z => by
    show ∑' i, δ (i + 0) z = _
    simp
  have hsplit : ∀ N, w = fun z => (∑ i ∈ Finset.range N, δ i z) + τ N z := by
    intro N
    funext z
    rw [hwz z]
    exact (sum_add_tsum_nat_add N (hsum0 z)).symm
  have hS0 : ∀ z, ops.S (fun _ => (0 : Cn n)) z = 0 := by
    intro z
    have h := (hK _ _ (Adm.zero α)).1 z
    rw [mul_zero] at h
    exact norm_le_zero_iff.1 h
  have hSfin : ∀ N z, ops.S (fun y => ∑ i ∈ Finset.range N, δ i y) z
      = ∑ i ∈ Finset.range N, ops.S (δ i) z := by
    intro N z
    induction N with
    | zero => simpa using hS0 z
    | succ N ih =>
      simp only [Finset.sum_range_succ]
      rw [ops.add α hα hα1 _ _ _ _ (Adm.sum hδ N) (hδ N), ih]
  have hSsum : ∀ z, HasSum (fun i => ops.S (δ i) z) (ops.S w z) := by
    intro z
    have hs : Summable (fun i => ops.S (δ i) z) := by
      refine Summable.of_norm_bounded _ (((hgeo 0).summable).mul_left K) (fun i => ?_)
      simpa using (hK _ _ (hδ i)).1 z
    have h1 := hs.hasSum.tendsto_sum_nat
    have h2 : Tendsto (fun N => ∑ i ∈ Finset.range N, ops.S (δ i) z) atTop (𝓝 (ops.S w z)) := by
      rw [tendsto_iff_norm_sub_tendsto_zero]
      have hb : ∀ N, ‖(∑ i ∈ Finset.range N, ops.S (δ i) z) - ops.S w z‖
          ≤ K * (2 * D * (1 / 2) ^ N) := by
        intro N
        have e : ops.S w z = (∑ i ∈ Finset.range N, ops.S (δ i) z) + ops.S (τ N) z := by
          conv_lhs => rw [hsplit N]
          rw [ops.add α hα hα1 _ _ _ _ (Adm.sum hδ N) (hτA N), hSfin]
        rw [e, sub_add_cancel_left, norm_neg]
        exact (hK _ _ (hτA N)).1 z
      refine squeeze_zero (fun _ => norm_nonneg _) hb ?_
      have := ((tendsto_pow_atTop_nhds_zero_of_lt_one (r := (1 / 2 : ℝ)) (by norm_num)
        (by norm_num)).const_mul (2 * D)).const_mul K
      simpa using this
    have e := tendsto_nhds_unique h1 h2
    rw [← e]
    exact hs.hasSum
  refine ⟨w, _, hτA 0, fun z => ?_⟩
  have h1 : M z (ops.S w z) = ∑' i, δ (i + 1) z := by
    have := (hSsum z).mapL (M z)
    exact this.tsum_eq.symm
  rw [h1, hwz z, tsum_eq_zero_add (hsum0 z), hδ0, add_comm]

/-! ### Wirtinger derivatives and cut-offs -/

def dbar (g : ℂ → Cn n) (z : ℂ) : Cn n := (2⁻¹ : ℂ) • (pd 1 g z + I • pd I g z)

def del (g : ℂ → Cn n) (z : ℂ) : Cn n := (2⁻¹ : ℂ) • (pd 1 g z - I • pd I g z)

def cbar (c : ℂ → ℝ) (z : ℂ) : ℂ := (((pd 1 c z : ℝ) : ℂ) + I * ((pd I c z : ℝ) : ℂ)) / 2

def cdel (c : ℂ → ℝ) (z : ℂ) : ℂ := (((pd 1 c z : ℝ) : ℂ) - I * ((pd I c z : ℝ) : ℂ)) / 2

theorem pd_smul {c : ℂ → ℝ} {g : ℂ → Cn n} {c' : ℂ →L[ℝ] ℝ} {g' : ℂ →L[ℝ] Cn n} {z : ℂ}
    (hc : HasFDerivAt c c' z) (hg : HasFDerivAt g g' z) (e : ℂ) :
    pd e (fun y => c y • g y) z = c z • g' e + c' e • g z := by
  have h := hc.smul hg
  unfold pd
  rw [h.fderiv]
  rfl

theorem wirt_smul {c : ℂ → ℝ} {g : ℂ → Cn n} {z : ℂ} (hc : DifferentiableAt ℝ c z)
    (hg : DifferentiableAt ℝ g z) :
    dbar (fun y => c y • g y) z = c z • dbar g z + cbar c z • g z ∧
      del (fun y => c y • g y) z = c z • del g z + cdel c z • g z := by
  have h := fun e => pd_smul hc.hasFDerivAt hg.hasFDerivAt e
  have e1 : ∀ e, fderiv ℝ g z e = pd e g z := fun _ => rfl
  have e2 : ∀ e, fderiv ℝ c z e = pd e c z := fun _ => rfl
  simp only [e1, e2] at h
  constructor
  · simp only [dbar, cbar, h, ← Complex.coe_smul (c z), ← Complex.coe_smul (pd 1 c z),
      ← Complex.coe_smul (pd I c z)]
    module
  · simp only [del, cdel, h, ← Complex.coe_smul (c z), ← Complex.coe_smul (pd 1 c z),
      ← Complex.coe_smul (pd I c z)]
    module

theorem wirt_sub {g h : ℂ → Cn n} {z : ℂ} (hg : DifferentiableAt ℝ g z)
    (hh : DifferentiableAt ℝ h z) :
    dbar (fun y => g y - h y) z = dbar g z - dbar h z ∧
      del (fun y => g y - h y) z = del g z - del h z := by
  have e : ∀ e, pd e (fun y => g y - h y) z = pd e g z - pd e h z := by
    intro e
    unfold pd
    rw [fderiv_sub hg hh]
    rfl
  constructor
  · simp only [dbar, e]
    module
  · simp only [del, e]
    module

theorem norm_cbar_le (c : ℂ → ℝ) (z : ℂ) :
    ‖cbar c z‖ ≤ ‖fderiv ℝ c z‖ ∧ ‖cdel c z‖ ≤ ‖fderiv ℝ c z‖ := by
  have h1 : ‖((pd 1 c z : ℝ) : ℂ)‖ ≤ ‖fderiv ℝ c z‖ := by
    rw [Complex.norm_real]
    have := (fderiv ℝ c z).le_opNorm (1 : ℂ)
    simpa [pd] using this
  have h2 : ‖I * ((pd I c z : ℝ) : ℂ)‖ ≤ ‖fderiv ℝ c z‖ := by
    rw [norm_mul, Complex.norm_real, Complex.norm_eq_abs I, Complex.abs_I, one_mul]
    have := (fderiv ℝ c z).le_opNorm I
    rwa [Complex.norm_eq_abs I, Complex.abs_I, mul_one] at this
  have h2' : ‖(2 : ℂ)‖ = 2 := by simp
  constructor
  · rw [cbar, norm_div, h2']
    have := norm_add_le ((pd 1 c z : ℝ) : ℂ) (I * ((pd I c z : ℝ) : ℂ))
    linarith
  · rw [cdel, norm_div, h2']
    have := norm_sub_le ((pd 1 c z : ℝ) : ℂ) (I * ((pd I c z : ℝ) : ℂ))
    linarith

/-- The standard cut-off with radii `1` and `2`. -/
def bump : ContDiffBump (0 : ℂ) := ⟨1, 2, one_pos, one_lt_two⟩

def bump' : ContDiffBump (0 : ℂ) := ⟨2, 3, two_pos, by norm_num⟩

def scaled (b : ContDiffBump (0 : ℂ)) (r : ℝ) (z : ℂ) : ℝ := b (r⁻¹ • z)

theorem scaled_smooth (b : ContDiffBump (0 : ℂ)) (r : ℝ) : ContDiff ℝ ∞ (scaled b r) :=
  b.contDiff.comp (contDiff_const_smul _)

theorem scaled_nonneg (b : ContDiffBump (0 : ℂ)) (r : ℝ) (z : ℂ) : 0 ≤ scaled b r z := b.nonneg

theorem scaled_le_one (b : ContDiffBump (0 : ℂ)) (r : ℝ) (z : ℂ) : scaled b r z ≤ 1 := b.le_one

theorem norm_inv_smul {r : ℝ} (hr : 0 < r) (z : ℂ) : ‖r⁻¹ • z‖ = ‖z‖ / r := by
  rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.2 hr.le), inv_mul_eq_div]

theorem scaled_one (b : ContDiffBump (0 : ℂ)) {r : ℝ} (hr : 0 < r) {z : ℂ}
    (hz : ‖z‖ ≤ b.rIn * r) : scaled b r z = 1 := by
  refine b.one_of_mem_closedBall ?_
  rw [mem_closedBall_zero_iff, norm_inv_smul hr, div_le_iff₀ hr]
  exact hz

theorem scaled_zero (b : ContDiffBump (0 : ℂ)) {r : ℝ} (hr : 0 < r) {z : ℂ}
    (hz : b.rOut * r ≤ ‖z‖) : scaled b r z = 0 := by
  refine b.zero_of_le_dist ?_
  rw [dist_zero_right, norm_inv_smul hr, le_div_iff₀ hr]
  exact hz

theorem scaled_fderiv_zero (b : ContDiffBump (0 : ℂ)) {r : ℝ} (hr : 0 < r) {z : ℂ}
    (hz : ‖z‖ < b.rIn * r ∨ b.rOut * r ≤ ‖z‖) : fderiv ℝ (scaled b r) z = 0 := by
  rcases hz with hz | hz
  · have : IsLocalMax (scaled b r) z := by
      refine Eventually.of_forall fun y => ?_
      rw [scaled_one b hr hz.le]
      exact scaled_le_one b r y
    exact this.fderiv_eq_zero
  · have : IsLocalMin (scaled b r) z := by
      refine Eventually.of_forall fun y => ?_
      rw [scaled_zero b hr hz]
      exact scaled_nonneg b r y
    exact this.fderiv_eq_zero

theorem bump_lip (b : ContDiffBump (0 : ℂ)) :
    ∃ L : ℝ, 0 ≤ L ∧ (∀ x, ‖fderiv ℝ b x‖ ≤ L) ∧ ∀ x y : ℂ, ‖b x - b y‖ ≤ L * ‖x - y‖ := by
  have hb : ContDiff ℝ 1 (b : ℂ → ℝ) := b.contDiff
  obtain ⟨L, hL⟩ := (b.hasCompactSupport.fderiv ℝ).exists_bound_of_continuous
    (hb.continuous_fderiv le_rfl)
  refine ⟨L, (norm_nonneg _).trans (hL 0), hL, fun x y => ?_⟩
  exact convex_univ.norm_image_sub_le_of_norm_fderiv_le
    (fun z _ => hb.differentiable le_rfl z) (fun z _ => hL z) (mem_univ y) (mem_univ x)

theorem scaled_fderiv_le (b : ContDiffBump (0 : ℂ)) {L r : ℝ} (hr : 0 < r)
    (hL : ∀ x, ‖fderiv ℝ b x‖ ≤ L) (z : ℂ) : ‖fderiv ℝ (scaled b r) z‖ ≤ L / r := by
  have hb : ContDiff ℝ 1 (b : ℂ → ℝ) := b.contDiff
  have h1 : HasFDerivAt (fun z : ℂ => r⁻¹ • z) (r⁻¹ • ContinuousLinearMap.id ℝ ℂ) z :=
    (hasFDerivAt_id z).const_smul r⁻¹
  have h2 := (hb.differentiable le_rfl (r⁻¹ • z)).hasFDerivAt.comp z h1
  have h3 : fderiv ℝ (scaled b r) z
      = (fderiv ℝ b (r⁻¹ • z)).comp (r⁻¹ • ContinuousLinearMap.id ℝ ℂ) := h2.fderiv
  rw [h3]
  have hL0 : 0 ≤ L := (norm_nonneg _).trans (hL 0)
  refine le_trans (ContinuousLinearMap.opNorm_comp_le _ _) ?_
  rw [div_eq_mul_inv]
  refine mul_le_mul (hL _) ?_ (norm_nonneg _) hL0
  refine le_trans (norm_smul_le _ _) ?_
  rw [Real.norm_of_nonneg (inv_nonneg.2 hr.le)]
  refine le_trans (mul_le_mul_of_nonneg_left ContinuousLinearMap.norm_id_le
    (inv_nonneg.2 hr.le)) ?_
  rw [mul_one]

/-! ### Uniqueness -/

theorem norm_sq_split (a b : Cn n) : ‖a + b‖ ^ 2 ≤ 5 / 4 * ‖a‖ ^ 2 + 5 * ‖b‖ ^ 2 := by
  have h := norm_add_le a b
  have h0 := norm_nonneg (a + b)
  nlinarith [sq_nonneg (‖a‖ - 4 * ‖b‖), norm_nonneg a, norm_nonneg b]

theorem integral_le_ball {g : ℂ → ℝ} (hg : Continuous g) {c ρ : ℝ} (hρ : 0 ≤ ρ)
    (h0 : ∀ z, 0 ≤ g z) (hc : ∀ z, g z ≤ c) (hs : ∀ z, ρ < ‖z‖ → g z = 0) :
    ∫ z, g z ≤ c * (Real.pi * ρ ^ 2) := by
  have hsupp : ∀ z ∉ closedBall (0 : ℂ) ρ, g z = 0 := fun z hz =>
    hs z (by simpa [mem_closedBall_zero_iff, not_le] using hz)
  rw [← setIntegral_eq_integral_of_forall_compl_eq_zero hsupp]
  have hv : (volume (closedBall (0 : ℂ) ρ)).toReal = Real.pi * ρ ^ 2 := by
    rw [Complex.volume_closedBall, ENNReal.toReal_mul, ENNReal.toReal_pow,
      ENNReal.toReal_ofReal hρ, ENNReal.coe_toReal, NNReal.coe_real_pi, mul_comm]
  have h := norm_setIntegral_le_of_norm_le_const (μ := volume) (s := closedBall (0 : ℂ) ρ)
    (f := g) (C := c) (measure_closedBall_lt_top)
    (fun z _ => by rw [Real.norm_of_nonneg (h0 z)]; exact hc z) hg.aestronglyMeasurable
  rw [hv] at h
  exact (le_abs_self _).trans h

set_option maxHeartbeats 2000000 in
/-- A solution of `∂̄d = M ∂d` with `‖M‖ ≤ 1/2`, smooth off the origin, Hölder there and
decaying at infinity, vanishes. -/
theorem vanish (ops : Ops n) {d : ℂ → Cn n} (hc : Continuous d)
    (hd : ContDiffOn ℝ 1 d {(0 : ℂ)}ᶜ) (M : ℂ → Cn n →L[ℝ] Cn n) (hM : ∀ z, ‖M z‖ ≤ 1 / 2)
    (heq : ∀ z, z ≠ 0 → dbar d z = M z (del d z)) {β Cd K : ℝ} (hβ : 0 < β)
    (hold : ∀ z, ‖z‖ ≤ 1 → ‖d z - d 0‖ ≤ Cd * ‖z‖ ^ β)
    (hdec : ∀ z, 2 ≤ ‖z‖ → ‖d z‖ ≤ K / ‖z‖) : ∀ z, d z = 0 := by
  have hdat : ∀ z : ℂ, z ≠ 0 → ContDiffAt ℝ 1 d z := fun z hz =>
    hd.contDiffAt (isOpen_compl_singleton.mem_nhds hz)
  have hdcont : ContinuousOn (del d) {(0 : ℂ)}ᶜ := by
    have h := hd.continuousOn_fderiv_of_isOpen isOpen_compl_singleton le_rfl
    exact ((h.clm_apply continuousOn_const).sub
      ((h.clm_apply continuousOn_const).const_smul I)).const_smul _
  have hCd : 0 ≤ Cd := by
    have := (norm_nonneg _).trans (hold 1 (by simp))
    simpa using this
  have hK : 0 ≤ K := by
    have h := (norm_nonneg _).trans (hdec 2 (by simp))
    have h2 : ‖(2 : ℂ)‖ = 2 := by simp
    rw [h2] at h
    linarith
  obtain ⟨L, hL0, hL, -⟩ := bump_lip bump
  have key : ∀ z0 : ℂ, z0 ≠ 0 → del d z0 = 0 := by
    intro z0 hz0
    by_contra hne
    have hz0' : 0 < ‖z0‖ := norm_pos_iff.2 hz0
    set c := ‖del d z0‖ ^ 2 / 2 with hcdef
    have hc0 : 0 < c := by
      have : 0 < ‖del d z0‖ := norm_pos_iff.2 hne
      positivity
    have hcat : ContinuousAt (fun z => ‖del d z‖ ^ 2) z0 :=
      ((hdcont.continuousAt (isOpen_compl_singleton.mem_nhds hz0)).norm).pow 2
    have hev : ∀ᶠ z in 𝓝 z0, c < ‖del d z‖ ^ 2 := by
      refine hcat.eventually (lt_mem_nhds ?_)
      have : 0 < ‖del d z0‖ ^ 2 := pow_pos (norm_pos_iff.2 hne) 2
      rw [hcdef]
      linarith
    obtain ⟨ρ0, hρ0, hball⟩ := Metric.eventually_nhds_iff.1 hev
    set ρ := min (ρ0 / 2) (‖z0‖ / 2) with hρdef
    have hρ : 0 < ρ := lt_min (by positivity) (by positivity)
    set A := closedBall z0 ρ with hA
    have hAsub : ∀ z ∈ A, ‖z0‖ / 2 ≤ ‖z‖ ∧ ‖z‖ ≤ 2 * ‖z0‖ ∧ c ≤ ‖del d z‖ ^ 2 := by
      intro z hz
      have h1 : ‖z - z0‖ ≤ ρ := by rw [← dist_eq_norm]; exact hz
      have h2 : ρ ≤ ‖z0‖ / 2 := min_le_right _ _
      have h3 := norm_sub_norm_le z0 z
      rw [norm_sub_rev] at h3
      have h4 := norm_sub_norm_le z z0
      refine ⟨by linarith, by linarith, (hball ?_).le⟩
      refine lt_of_le_of_lt hz (lt_of_le_of_lt (min_le_left _ _) (by linarith))
    set bnd : ℝ → ℝ → ℝ := fun ε R =>
      40 * (8 * Real.pi * (L * Cd * (2 * ε) ^ β) ^ 2 + 8 * Real.pi * (L * K / R) ^ 2) with hbnd
    have hmain : ∀ ε R : ℝ, 0 < ε → ε ≤ 1 / 2 → ε ≤ ‖z0‖ / 4 → 2 ≤ R → 2 * ‖z0‖ ≤ R →
        c * (Real.pi * ρ ^ 2) ≤ bnd ε R := by
      intro ε R hε hε2 hεz hR2 hRz
      have hR : 0 < R := by linarith
      set φ := scaled bump R with hφ
      set ψ : ℂ → ℝ := fun z => 1 - scaled bump ε z with hψ
      have hφs : ContDiff ℝ 1 φ := (scaled_smooth bump R).of_le (by exact_mod_cast le_top)
      have hψs : ContDiff ℝ 1 ψ :=
        contDiff_const.sub ((scaled_smooth bump ε).of_le (by exact_mod_cast le_top))
      have hφ0 : ∀ z, 0 ≤ φ z := scaled_nonneg bump R
      have hφ1 : ∀ z, φ z ≤ 1 := scaled_le_one bump R
      have hψ0 : ∀ z, 0 ≤ ψ z := fun z => sub_nonneg.2 (scaled_le_one bump ε z)
      have hψ1 : ∀ z, ψ z ≤ 1 := fun z => sub_le_self _ (scaled_nonneg bump ε z)
      have hψz : ∀ z : ℂ, ‖z‖ ≤ ε → ψ z = 0 := by
        intro z hz
        have : scaled bump ε z = 1 := scaled_one bump hε (by simpa [bump] using hz)
        simp [hψ, this]
      have hψo : ∀ z : ℂ, 2 * ε ≤ ‖z‖ → ψ z = 1 := by
        intro z hz
        have : scaled bump ε z = 0 := scaled_zero bump hε (by simpa [bump] using hz)
        simp [hψ, this]
      have hψd : ∀ z : ℂ, fderiv ℝ ψ z = -fderiv ℝ (scaled bump ε) z := by
        intro z
        simp only [hψ]
        rw [fderiv_const_sub]
      set h : ℂ → Cn n := fun z => d 0 + ψ z • (d z - d 0) with hh
      set p : ℂ → Cn n := fun z => ψ z • (d z - d 0) with hp
      have hp0 : ∀ z : ℂ, ‖z‖ < ε → p =ᶠ[𝓝 z] fun _ => 0 := by
        intro z hz
        have : ∀ᶠ y in 𝓝 z, ‖y‖ < ε := (continuous_norm.continuousAt).eventually (gt_mem_nhds hz)
        refine this.mono fun y hy => ?_
        simp [hp, hψz y hy.le]
      have hps : ContDiff ℝ 1 p := by
        refine contDiff_iff_contDiffAt.2 fun z => ?_
        rcases lt_or_le ‖z‖ ε with hz | hz
        · exact contDiffAt_const.congr_of_eventuallyEq (hp0 z hz)
        · have hz0 : z ≠ 0 := norm_pos_iff.1 (lt_of_lt_of_le hε hz)
          exact hψs.contDiffAt.smul ((hdat z hz0).sub contDiffAt_const)
      have hhs : ContDiff ℝ 1 h := contDiff_const.add hps
      set g : ℂ → Cn n := fun z => φ z • h z with hg
      have hgs : ContDiff ℝ 1 g := hφs.smul hhs
      have hφsupp : ∀ z : ℂ, 2 * R ≤ ‖z‖ → φ z = 0 := fun z hz =>
        scaled_zero bump hR (by simpa [bump] using hz)
      have hgc : HasCompactSupport g := by
        refine HasCompactSupport.intro (isCompact_closedBall (0 : ℂ) (2 * R)) fun z hz => ?_
        rw [mem_closedBall_zero_iff, not_le] at hz
        simp [hg, hφsupp z hz.le]
      have hph : ∀ z, dbar h z = ψ z • dbar d z + cbar ψ z • (d z - d 0) ∧
          del h z = ψ z • del d z + cdel ψ z • (d z - d 0) := by
        intro z
        have hhp : dbar h z = dbar p z ∧ del h z = del p z := by
          have : ∀ e, pd e h z = pd e p z := by
            intro e
            unfold pd
            have : fderiv ℝ h z = fderiv ℝ p z := by
              simp only [hh]
              rw [fderiv_const_add]
            rw [this]
          simp only [dbar, del, this, and_self]
        rw [hhp.1, hhp.2]
        rcases eq_or_ne z 0 with rfl | hz
        · have h0 := hp0 0 (by simpa using hε)
          have : ∀ e, pd e p 0 = 0 := by
            intro e
            unfold pd
            rw [h0.fderiv_eq]
            simp
          simp [dbar, del, this, hψz 0 (by simpa using hε.le)]
        · have hsub : DifferentiableAt ℝ (fun y => d y - d 0) z :=
            ((hdat z hz).differentiableAt le_rfl).sub_const _
          have hw := wirt_smul (g := fun y => d y - d 0) (hψs.differentiable le_rfl z) hsub
          have e1 : ∀ e, pd e (fun y => d y - d 0) z = pd e d z := by
            intro e
            unfold pd
            rw [fderiv_sub_const]
          have e2 : dbar (fun y => d y - d 0) z = dbar d z ∧
              del (fun y => d y - d 0) z = del d z := by simp only [dbar, del, e1, and_self]
          rw [e2.1, e2.2] at hw
          exact hw
      set G : ℂ → Cn n := fun z => (φ z * ψ z) • del d z with hG
      set H : ℂ → Cn n := fun z => (φ z * ψ z) • dbar d z with hH
      set E1 : ℂ → Cn n := fun z => φ z • (cbar ψ z • (d z - d 0)) + cbar φ z • h z with hE1
      set E2 : ℂ → Cn n := fun z => φ z • (cdel ψ z • (d z - d 0)) + cdel φ z • h z with hE2
      have hgb : ∀ z, dbar g z = H z + E1 z ∧ del g z = G z + E2 z := by
        intro z
        have hw := wirt_smul (g := h) (hφs.differentiable le_rfl z) (hhs.differentiable le_rfl z)
        constructor
        · rw [hw.1, (hph z).1, smul_add, smul_smul, add_assoc]
        · rw [hw.2, (hph z).2, smul_add, smul_smul, add_assoc]
      have hcb : ∀ c : ℂ → ℝ, ContDiff ℝ 1 c → Continuous (cbar c) ∧ Continuous (cdel c) := by
        intro c hc
        have h := hc.continuous_fderiv le_rfl
        have h1 : Continuous fun z => ((pd 1 c z : ℝ) : ℂ) :=
          continuous_ofReal.comp (h.clm_apply continuous_const)
        have h2 : Continuous fun z => ((pd I c z : ℝ) : ℂ) :=
          continuous_ofReal.comp (h.clm_apply continuous_const)
        exact ⟨(h1.add (continuous_const.mul h2)).div_const _,
          (h1.sub (continuous_const.mul h2)).div_const _⟩
      have hE1c : Continuous E1 :=
        (hφs.continuous.smul ((hcb ψ hψs).1.smul (hc.sub continuous_const))).add
          ((hcb φ hφs).1.smul hhs.continuous)
      have hE2c : Continuous E2 :=
        (hφs.continuous.smul ((hcb ψ hψs).2.smul (hc.sub continuous_const))).add
          ((hcb φ hφs).2.smul hhs.continuous)
      have hgd : Continuous (dbar g) ∧ Continuous (del g) := by
        have h := hgs.continuous_fderiv le_rfl
        have h1 : Continuous fun z => pd 1 g z := h.clm_apply continuous_const
        have h2 : Continuous fun z => pd I g z := h.clm_apply continuous_const
        exact ⟨(h1.add (h2.const_smul I)).const_smul _, (h1.sub (h2.const_smul I)).const_smul _⟩
      have hGc : Continuous G := by
        have : G = fun z => del g z - E2 z := funext fun z => by
          rw [(hgb z).2, add_sub_cancel_right]
        rw [this]
        exact hgd.2.sub hE2c
      have hHc : Continuous H := by
        have : H = fun z => dbar g z - E1 z := funext fun z => by
          rw [(hgb z).1, add_sub_cancel_right]
        rw [this]
        exact hgd.1.sub hE1c
      -- vanishing outside a large ball
      have hout : ∀ z : ℂ, 2 * R < ‖z‖ → G z = 0 ∧ H z = 0 ∧ E1 z = 0 ∧ E2 z = 0 := by
        intro z hz
        have h0 : φ z = 0 := hφsupp z hz.le
        have h1 : fderiv ℝ φ z = 0 :=
          scaled_fderiv_zero bump hR (Or.inr (by simpa [bump] using hz.le))
        have h2 : cbar φ z = 0 ∧ cdel φ z = 0 := by simp [cbar, cdel, pd, h1]
        simp [hG, hH, hE1, hE2, h0, h2.1, h2.2]
      have hsq : ∀ F : ℂ → Cn n, Continuous F → (∀ z : ℂ, 2 * R < ‖z‖ → F z = 0) →
          Integrable (fun z => ‖F z‖ ^ 2) := by
        intro F hF hF0
        refine (hF.norm.pow 2).integrable_of_hasCompactSupport ?_
        refine HasCompactSupport.intro (isCompact_closedBall (0 : ℂ) (2 * R)) fun z hz => ?_
        rw [mem_closedBall_zero_iff, not_le] at hz
        simp [hF0 z hz]
      have iG := hsq G hGc fun z hz => (hout z hz).1
      have iH := hsq H hHc fun z hz => (hout z hz).2.1
      have iE1 := hsq E1 hE1c fun z hz => (hout z hz).2.2.1
      have iE2 := hsq E2 hE2c fun z hz => (hout z hz).2.2.2
      have iGE := hsq (fun z => G z + E2 z) (hGc.add hE2c) fun z hz => by
        simp [(hout z hz).1, (hout z hz).2.2.2]
      have iHE := hsq (fun z => H z + E1 z) (hHc.add hE1c) fun z hz => by
        simp [(hout z hz).2.1, (hout z hz).2.2.1]
      have hen : ∫ z, ‖G z + E2 z‖ ^ 2 = ∫ z, ‖H z + E1 z‖ ^ 2 := by
        have h := ops.energy g hgs hgc
        have h1 : ∀ z, ‖pd 1 g z + I • pd I g z‖ ^ 2 = 4 * ‖H z + E1 z‖ ^ 2 := by
          intro z
          have : pd 1 g z + I • pd I g z = (2 : ℂ) • dbar g z := by
            rw [dbar, smul_smul]; norm_num
          rw [this, (hgb z).1, norm_smul]
          norm_num
          ring
        have h2 : ∀ z, ‖pd 1 g z - I • pd I g z‖ ^ 2 = 4 * ‖G z + E2 z‖ ^ 2 := by
          intro z
          have : pd 1 g z - I • pd I g z = (2 : ℂ) • del g z := by
            rw [del, smul_smul]; norm_num
          rw [this, (hgb z).2, norm_smul]
          norm_num
          ring
        simp only [h1, h2, integral_mul_left] at h
        linarith
      have hHG : ∀ z, ‖H z‖ ^ 2 ≤ 1 / 4 * ‖G z‖ ^ 2 := by
        intro z
        have : ‖H z‖ ≤ 1 / 2 * ‖G z‖ := by
          rcases eq_or_ne z 0 with rfl | hz
          · have h0 : ψ 0 = 0 := hψz 0 (by simpa using hε.le)
            simp [hG, hH, h0]
          · have e : H z = M z (G z) := by
              simp only [hH, hG]
              rw [heq z hz, _root_.map_smul]
            rw [e]
            exact le_trans ((M z).le_opNorm _) (mul_le_mul_of_nonneg_right (hM z) (norm_nonneg _))
        nlinarith [norm_nonneg (H z), norm_nonneg (G z)]
      have hGE : ∫ z, ‖G z‖ ^ 2 ≤ 20 * ((∫ z, ‖E1 z‖ ^ 2) + ∫ z, ‖E2 z‖ ^ 2) := by
        have a1 : ∫ z, ‖G z‖ ^ 2
            ≤ 5 / 4 * (∫ z, ‖G z + E2 z‖ ^ 2) + 5 * ∫ z, ‖E2 z‖ ^ 2 := by
          rw [← integral_mul_left, ← integral_mul_left, ← integral_add (iGE.const_mul _)
            (iE2.const_mul _)]
          refine integral_mono iG ((iGE.const_mul _).add (iE2.const_mul _)) fun z => ?_
          have := norm_sq_split (G z + E2 z) (-E2 z)
          rwa [add_neg_cancel_right, norm_neg] at this
        have a2 : ∫ z, ‖H z + E1 z‖ ^ 2
            ≤ 5 / 4 * (∫ z, ‖H z‖ ^ 2) + 5 * ∫ z, ‖E1 z‖ ^ 2 := by
          rw [← integral_mul_left, ← integral_mul_left, ← integral_add (iH.const_mul _)
            (iE1.const_mul _)]
          exact integral_mono iHE ((iH.const_mul _).add (iE1.const_mul _)) fun z =>
            norm_sq_split (H z) (E1 z)
        have a3 : ∫ z, ‖H z‖ ^ 2 ≤ 1 / 4 * ∫ z, ‖G z‖ ^ 2 := by
          rw [← integral_mul_left]
          exact integral_mono iH (iG.const_mul _) hHG
        have p1 : 0 ≤ ∫ z, ‖E1 z‖ ^ 2 := integral_nonneg fun z => sq_nonneg _
        have p2 : 0 ≤ ∫ z, ‖E2 z‖ ^ 2 := integral_nonneg fun z => sq_nonneg _
        have p3 : 0 ≤ ∫ z, ‖G z‖ ^ 2 := integral_nonneg fun z => sq_nonneg _
        rw [hen] at a1
        linarith
      -- the two error terms
      set a := L / ε * (Cd * (2 * ε) ^ β) with ha
      set b := L / R * (K / R) with hb
      have ha0 : 0 ≤ a := by
        have : 0 ≤ (2 * ε) ^ β := Real.rpow_nonneg (by linarith) _
        positivity
      have hb0 : 0 ≤ b := by positivity
      have herr : ∀ (E : ℂ → Cn n) (cψ cφ : ℂ → ℂ), Continuous E →
          (∀ z, E z = φ z • (cψ z • (d z - d 0)) + cφ z • h z) →
          (∀ z, ‖cψ z‖ ≤ ‖fderiv ℝ ψ z‖) → (∀ z, ‖cφ z‖ ≤ ‖fderiv ℝ φ z‖) →
          Integrable (fun z => ‖E z‖ ^ 2) →
          ∫ z, ‖E z‖ ^ 2 ≤ 2 * (a ^ 2 * (Real.pi * (2 * ε) ^ 2))
            + 2 * (b ^ 2 * (Real.pi * (2 * R) ^ 2)) := by
        intro E cψ cφ _ hE hψc hφc iE
        set A1 : ℂ → ℝ := fun z => ‖fderiv ℝ ψ z‖ * ‖d z - d 0‖ with hA1
        set B1 : ℂ → ℝ := fun z => ‖fderiv ℝ φ z‖ * ‖h z‖ with hB1
        have hψ0d : ∀ z : ℂ, 2 * ε < ‖z‖ → fderiv ℝ ψ z = 0 := by
          intro z hz
          rw [hψd, scaled_fderiv_zero bump hε (Or.inr (by simpa [bump] using hz.le)), neg_zero]
        have hA1le : ∀ z, A1 z ≤ a := by
          intro z
          rcases lt_or_le (2 * ε) ‖z‖ with hz | hz
          · simp only [hA1, hψ0d z hz, norm_zero, zero_mul]
            exact ha0
          · have h1 : ‖fderiv ℝ ψ z‖ ≤ L / ε := by
              rw [hψd, norm_neg]
              exact scaled_fderiv_le bump hε hL z
            have h2 : ‖d z - d 0‖ ≤ Cd * (2 * ε) ^ β :=
              le_trans (hold z (by linarith))
                (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow (norm_nonneg _) hz hβ.le) hCd)
            exact mul_le_mul h1 h2 (norm_nonneg _) (by positivity)
        have hB1le : ∀ z, B1 z ≤ b := by
          intro z
          rcases lt_or_le ‖z‖ R with hz | hz
          · have : fderiv ℝ φ z = 0 :=
              scaled_fderiv_zero bump hR (Or.inl (by simpa [bump] using hz))
            simp only [hB1, this, norm_zero, zero_mul]
            exact hb0
          · have h1 : ‖fderiv ℝ φ z‖ ≤ L / R := scaled_fderiv_le bump hR hL z
            have h2 : h z = d z := by
              simp only [hh]
              rw [hψo z (by linarith), one_smul, add_sub_cancel]
            have h3 : ‖h z‖ ≤ K / R := by
              rw [h2]
              refine le_trans (hdec z (by linarith)) ?_
              exact div_le_div_of_nonneg_left hK hR hz
            exact mul_le_mul h1 h3 (norm_nonneg _) (by positivity)
        have hA1c : Continuous A1 :=
          ((hψs.continuous_fderiv le_rfl).norm).mul (hc.sub continuous_const).norm
        have hB1c : Continuous B1 :=
          ((hφs.continuous_fderiv le_rfl).norm).mul hhs.continuous.norm
        have hA1n : ∀ z, 0 ≤ A1 z := fun z => mul_nonneg (norm_nonneg _) (norm_nonneg _)
        have hB1n : ∀ z, 0 ≤ B1 z := fun z => mul_nonneg (norm_nonneg _) (norm_nonneg _)
        have hA1s : ∀ z : ℂ, 2 * ε < ‖z‖ → A1 z ^ 2 = 0 := fun z hz => by
          simp [hA1, hψ0d z hz]
        have hB1s : ∀ z : ℂ, 2 * R < ‖z‖ → B1 z ^ 2 = 0 := fun z hz => by
          have : fderiv ℝ φ z = 0 :=
            scaled_fderiv_zero bump hR (Or.inr (by simpa [bump] using hz.le))
          simp [hB1, this]
        have iA : Integrable (fun z => A1 z ^ 2) := by
          refine (hA1c.pow 2).integrable_of_hasCompactSupport
            (HasCompactSupport.intro (isCompact_closedBall (0 : ℂ) (2 * ε)) fun z hz => ?_)
          rw [mem_closedBall_zero_iff, not_le] at hz
          exact hA1s z hz
        have iB : Integrable (fun z => B1 z ^ 2) := by
          refine (hB1c.pow 2).integrable_of_hasCompactSupport
            (HasCompactSupport.intro (isCompact_closedBall (0 : ℂ) (2 * R)) fun z hz => ?_)
          rw [mem_closedBall_zero_iff, not_le] at hz
          exact hB1s z hz
        have hpt : ∀ z, ‖E z‖ ^ 2 ≤ 2 * A1 z ^ 2 + 2 * B1 z ^ 2 := by
          intro z
          have h1 : ‖E z‖ ≤ A1 z + B1 z := by
            rw [hE]
            refine le_trans (norm_add_le _ _) (add_le_add ?_ ?_)
            · rw [norm_smul, Real.norm_of_nonneg (hφ0 z), norm_smul]
              refine le_trans (mul_le_of_le_one_left (by positivity) (hφ1 z)) ?_
              exact mul_le_mul_of_nonneg_right (hψc z) (norm_nonneg _)
            · rw [norm_smul]
              exact mul_le_mul_of_nonneg_right (hφc z) (norm_nonneg _)
          nlinarith [norm_nonneg (E z), sq_nonneg (A1 z - B1 z), hA1n z, hB1n z]
        have h1 := integral_le_ball (hA1c.pow 2) (c := a ^ 2) (ρ := 2 * ε) (by linarith)
          (fun z => sq_nonneg _) (fun z => pow_le_pow_left₀ (hA1n z) (hA1le z) 2) hA1s
        have h2 := integral_le_ball (hB1c.pow 2) (c := b ^ 2) (ρ := 2 * R) (by linarith)
          (fun z => sq_nonneg _) (fun z => pow_le_pow_left₀ (hB1n z) (hB1le z) 2) hB1s
        calc ∫ z, ‖E z‖ ^ 2 ≤ ∫ z, (2 * A1 z ^ 2 + 2 * B1 z ^ 2) :=
              integral_mono iE ((iA.const_mul _).add (iB.const_mul _)) hpt
          _ = 2 * (∫ z, A1 z ^ 2) + 2 * ∫ z, B1 z ^ 2 := by
              rw [integral_add (iA.const_mul _) (iB.const_mul _), integral_mul_left,
                integral_mul_left]
          _ ≤ _ := by
              exact add_le_add (mul_le_mul_of_nonneg_left h1 (by norm_num))
                (mul_le_mul_of_nonneg_left h2 (by norm_num))
      have h1 := herr E1 (cbar ψ) (cbar φ) hE1c (fun _ => rfl) (fun z => (norm_cbar_le ψ z).1)
        (fun z => (norm_cbar_le φ z).1) iE1
      have h2 := herr E2 (cdel ψ) (cdel φ) hE2c (fun _ => rfl) (fun z => (norm_cbar_le ψ z).2)
        (fun z => (norm_cbar_le φ z).2) iE2
      have hval : 2 * (a ^ 2 * (Real.pi * (2 * ε) ^ 2)) + 2 * (b ^ 2 * (Real.pi * (2 * R) ^ 2))
          = 8 * Real.pi * (L * Cd * (2 * ε) ^ β) ^ 2 + 8 * Real.pi * (L * K / R) ^ 2 := by
        have hε' : ε ≠ 0 := hε.ne'
        have hR' : R ≠ 0 := hR.ne'
        rw [ha, hb]
        field_simp
        ring
      rw [hval] at h1 h2
      -- the lower bound on the ball
      have hlow : c * (Real.pi * ρ ^ 2) ≤ ∫ z, ‖G z‖ ^ 2 := by
        have hv : (volume A).toReal = Real.pi * ρ ^ 2 := by
          rw [hA, Complex.volume_closedBall, ENNReal.toReal_mul, ENNReal.toReal_pow,
            ENNReal.toReal_ofReal hρ.le, ENNReal.coe_toReal, NNReal.coe_real_pi, mul_comm]
        have hGA : ∀ z ∈ A, c ≤ ‖G z‖ ^ 2 := by
          intro z hz
          obtain ⟨z1, z2, z3⟩ := hAsub z hz
          have e1 : φ z = 1 := scaled_one bump hR (by show ‖z‖ ≤ 1 * R; rw [one_mul]; linarith)
          have e2 : ψ z = 1 := hψo z (by linarith)
          simpa [hG, e1, e2] using z3
        have h3 : ∫ _ in A, c ≤ ∫ z in A, ‖G z‖ ^ 2 :=
          setIntegral_mono_on (integrableOn_const.2 (Or.inr measure_closedBall_lt_top))
            iG.integrableOn measurableSet_closedBall hGA
        rw [setIntegral_const, hv, smul_eq_mul, mul_comm] at h3
        exact le_trans h3 (setIntegral_le_integral iG
          (Eventually.of_forall fun z => sq_nonneg _))
      refine le_trans hlow (le_trans hGE ?_)
      simp only [hbnd]
      linarith
    -- pass to the limit
    have hlim : Tendsto (fun N : ℕ => bnd (1 / ((N : ℝ) + 1)) ((N : ℝ) + 1)) atTop (𝓝 0) := by
      have t1 : Tendsto (fun N : ℕ => 1 / ((N : ℝ) + 1)) atTop (𝓝 0) :=
        tendsto_one_div_add_atTop_nhds_zero_nat
      have t2 : Tendsto (fun N : ℕ => (2 * (1 / ((N : ℝ) + 1))) ^ β) atTop (𝓝 0) := by
        have h := (t1.const_mul 2).rpow_const (p := β) (Or.inr hβ.le)
        rwa [mul_zero, Real.zero_rpow hβ.ne'] at h
      have t3 : Tendsto (fun N : ℕ => L * K / ((N : ℝ) + 1)) atTop (𝓝 0) := by
        have h := t1.const_mul (L * K)
        rw [mul_zero] at h
        refine h.congr fun N => ?_
        rw [mul_one_div]
      have h := ((((t2.const_mul (L * Cd)).pow 2).const_mul (8 * Real.pi)).add
        ((t3.pow 2).const_mul (8 * Real.pi))).const_mul 40
      simpa [hbnd] using h
    have hle : c * (Real.pi * ρ ^ 2) ≤ 0 := by
      refine ge_of_tendsto hlim ?_
      have t1 : Tendsto (fun N : ℕ => 1 / ((N : ℝ) + 1)) atTop (𝓝 0) :=
        tendsto_one_div_add_atTop_nhds_zero_nat
      have e1 : ∀ᶠ N : ℕ in atTop, 1 / ((N : ℝ) + 1) ≤ 1 / 2 :=
        t1.eventually_le_const (by norm_num)
      have e2 : ∀ᶠ N : ℕ in atTop, 1 / ((N : ℝ) + 1) ≤ ‖z0‖ / 4 :=
        t1.eventually_le_const (by positivity)
      have t4 : Tendsto (fun N : ℕ => (N : ℝ) + 1) atTop atTop :=
        tendsto_atTop_add_const_right _ _ tendsto_natCast_atTop_atTop
      filter_upwards [e1, e2, t4.eventually_ge_atTop 2, t4.eventually_ge_atTop (2 * ‖z0‖)]
        with N h1 h2 h3 h4
      exact hmain _ _ (by positivity) h1 h2 h3 h4
    have : 0 < c * (Real.pi * ρ ^ 2) := by
      have := Real.pi_pos
      positivity
    linarith
  -- the derivative vanishes off the origin
  have hfd : ∀ z : ℂ, z ≠ 0 → fderiv ℝ d z = 0 := by
    intro z hz
    have h1 := key z hz
    have h2 : dbar d z = 0 := by rw [heq z hz, h1, map_zero]
    have a1 : pd 1 d z = dbar d z + del d z := by
      simp only [dbar, del]; module
    have a2 : I • pd I d z = dbar d z - del d z := by
      simp only [dbar, del]; module
    rw [h1, h2, add_zero] at a1
    rw [h1, h2, sub_zero, smul_eq_zero] at a2
    have a3 : pd I d z = 0 := a2.resolve_left I_ne_zero
    refine ContinuousLinearMap.ext fun e => ?_
    have he : e = e.re • (1 : ℂ) + e.im • I := by
      rw [Complex.real_smul, Complex.real_smul, mul_one, Complex.re_add_im]
    rw [he, map_add, _root_.map_smul, _root_.map_smul]
    have b1 : fderiv ℝ d z 1 = 0 := a1
    have b3 : fderiv ℝ d z I = 0 := a3
    simp [b1, b3]
  have hconn : IsPreconnected ({(0 : ℂ)}ᶜ : Set ℂ) := by
    refine (isConnected_compl_singleton_of_one_lt_rank ?_ (0 : ℂ)).isPreconnected
    rw [Complex.rank_real_complex]
    exact Nat.one_lt_ofNat
  have hloc : ∀ z : ℂ, z ≠ 0 → ∀ᶠ y in 𝓝 z, d y = d z := by
    intro z hz
    have hz' : 0 < ‖z‖ := norm_pos_iff.2 hz
    have hsub : ∀ y ∈ ball z ‖z‖, y ≠ 0 := by
      rintro y hy rfl
      rw [mem_ball, dist_zero_left] at hy
      exact lt_irrefl _ hy
    filter_upwards [ball_mem_nhds z hz'] with y hy
    have h := (convex_ball z ‖z‖).norm_image_sub_le_of_norm_fderiv_le (C := 0)
      (fun x hx => (hdat x (hsub x hx)).differentiableAt le_rfl)
      (fun x hx => by rw [hfd x (hsub x hx), norm_zero]) (mem_ball_self hz') hy
    rw [zero_mul, norm_le_zero_iff, sub_eq_zero] at h
    exact h
  have hconst : ∀ z z' : ℂ, z ≠ 0 → z' ≠ 0 → d z = d z' := by
    intro z z' hz hz'
    set U : Set ℂ := {y | y ≠ 0 ∧ d y = d z} with hU
    set V : Set ℂ := {(0 : ℂ)}ᶜ ∩ d ⁻¹' {d z}ᶜ with hV
    have hUo : IsOpen U := by
      refine isOpen_iff_mem_nhds.2 fun y hy => ?_
      filter_upwards [hloc y hy.1, isOpen_compl_singleton.mem_nhds hy.1] with w hw hw0
      exact ⟨hw0, hw.trans hy.2⟩
    have hVo : IsOpen V :=
      isOpen_compl_singleton.inter (isOpen_compl_singleton.preimage hc)
    have hsub : ({(0 : ℂ)}ᶜ : Set ℂ) ⊆ U := by
      refine hconn.subset_left_of_subset_union hUo hVo ?_ ?_ ⟨z, hz, hz, rfl⟩
      · exact disjoint_left.2 fun y hy hy' => hy'.2 hy.2
      · intro y hy
        rcases eq_or_ne (d y) (d z) with h | h
        · exact Or.inl ⟨hy, h⟩
        · exact Or.inr ⟨hy, h⟩
    exact (hsub hz').2.symm
  have h2 : d 2 = 0 := by
    have htop : Tendsto (fun N : ℕ => K / ((N : ℝ) + 2)) atTop (𝓝 0) := by
      refine Tendsto.div_atTop tendsto_const_nhds ?_
      exact tendsto_atTop_add_const_right _ _ tendsto_natCast_atTop_atTop
    have hle : ‖d 2‖ ≤ 0 := by
      refine ge_of_tendsto htop (Eventually.of_forall fun N => ?_)
      have hpos : (0 : ℝ) < (N : ℝ) + 2 := by positivity
      have hn : ‖(((N : ℝ) + 2 : ℝ) : ℂ)‖ = (N : ℝ) + 2 := by
        rw [Complex.norm_real, Real.norm_of_nonneg hpos.le]
      have hne : (((N : ℝ) + 2 : ℝ) : ℂ) ≠ 0 := by
        rw [← norm_pos_iff, hn]; exact hpos
      rw [hconst 2 _ two_ne_zero hne]
      have h := hdec (((N : ℝ) + 2 : ℝ) : ℂ) (by rw [hn]; linarith [Nat.cast_nonneg (α := ℝ) N])
      rwa [hn] at h
    exact norm_le_zero_iff.1 hle
  have hoff : ∀ z : ℂ, z ≠ 0 → d z = 0 := fun z hz => (hconst z 2 hz two_ne_zero).trans h2
  intro z
  have : d = fun _ => 0 :=
    hc.ext_on (dense_compl_singleton (0 : ℂ)) continuous_const (fun y hy => hoff y hy)
  rw [this]

end ImplicitAtlas.Impl.Full.GW.GromovLocal.Regularity.C1.Core
