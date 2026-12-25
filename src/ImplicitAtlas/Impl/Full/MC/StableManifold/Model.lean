import ImplicitAtlas.Impl.Full.MC.StableLocal.Basic
import ImplicitAtlas.Impl.Full.MC.Dichotomy.Basic

/-!
# The global stable manifold of a hyperbolic rest point of a smooth flow

Pardon §10.5, pp.106–108.  Given a complete smooth flow and a chart around a rest point in which
the generator is a smooth field with diagonal hyperbolic linear part, the stable set is the image
of a smooth injective immersion of `ℝ^k`, and its tangent spaces are the spaces of tangent vectors
which decay under the linearised flow.

The local graph is `StableLocal.proved`.  It is globalised by
`q ↦ F (-|q|²) (σ (μ q))`, where `σ` is the local graph and `μ` is a radial diffeomorphism of
`ℝ^k` onto a small ball; the decay of `|y|²` along the reduced flow gives injectivity and
surjectivity.  The decaying vectors are counted with `Dichotomy.proved`.
-/

noncomputable section
open scoped Manifold ContDiff Topology
open Set Filter

set_option synthInstance.maxHeartbeats 200000
set_option maxHeartbeats 1600000

namespace ImplicitAtlas.Impl.Full.MC.StableManifold

/-- Coordinates adapted to the splitting into stable and unstable directions. -/
abbrev Ph (k m : ℕ) : Type := (Fin k → ℝ) × (Fin m → ℝ)

/-! ### The Euclidean square norm -/

/-- The Euclidean square norm. -/
def en {k : ℕ} (y : Fin k → ℝ) : ℝ := ∑ i, y i ^ 2

theorem en_nonneg {k : ℕ} (y : Fin k → ℝ) : 0 ≤ en y := Finset.sum_nonneg fun _ _ => sq_nonneg _

theorem en_zero {k : ℕ} : en (0 : Fin k → ℝ) = 0 := by simp [en]

theorem en_smul {k : ℕ} (t : ℝ) (y : Fin k → ℝ) : en (t • y) = t ^ 2 * en y := by
  simp [en, mul_pow, Finset.mul_sum]

theorem contDiff_en {k : ℕ} : ContDiff ℝ ∞ (en : (Fin k → ℝ) → ℝ) :=
  ContDiff.sum fun i _ => (contDiff_apply ℝ ℝ i).pow 2

theorem norm_sq_le_en {k : ℕ} (y : Fin k → ℝ) : ‖y‖ ^ 2 ≤ en y := by
  have h : ‖y‖ ≤ Real.sqrt (en y) := by
    rw [pi_norm_le_iff_of_nonneg (Real.sqrt_nonneg _)]
    intro i
    rw [Real.norm_eq_abs, ← Real.sqrt_sq_eq_abs]
    exact Real.sqrt_le_sqrt
      (Finset.single_le_sum (fun j _ => sq_nonneg (y j)) (Finset.mem_univ i))
  calc ‖y‖ ^ 2 ≤ (Real.sqrt (en y)) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) h 2
    _ = en y := Real.sq_sqrt (en_nonneg y)

theorem tendsto_zero_of_en {k : ℕ} {α : Type} {l : Filter α} (g : α → Fin k → ℝ)
    (h : Tendsto (fun t => en (g t)) l (𝓝 0)) : Tendsto g l (𝓝 0) := by
  rw [tendsto_zero_iff_norm_tendsto_zero]
  have h' : Tendsto (fun t => Real.sqrt (en (g t))) l (𝓝 0) := by
    have := (Real.continuous_sqrt.tendsto 0).comp h
    rwa [Real.sqrt_zero] at this
  refine squeeze_zero (fun t => norm_nonneg _) (fun t => ?_) h'
  exact Real.le_sqrt_of_sq_le (norm_sq_le_en _)

theorem hasDerivWithinAt_en {k : ℕ} {g : ℝ → Fin k → ℝ} {v : Fin k → ℝ} {s : Set ℝ} {t : ℝ}
    (h : HasDerivWithinAt g v s t) :
    HasDerivWithinAt (fun t => en (g t)) (2 * ∑ i, g t i * v i) s t := by
  have hi : ∀ i, HasDerivWithinAt (fun t => g t i ^ 2) (2 * (g t i * v i)) s t := by
    intro i
    refine ((hasDerivWithinAt_pi.mp h i).pow 2).congr_deriv ?_
    simp
    ring
  rw [Finset.mul_sum]
  exact HasDerivWithinAt.sum (u := Finset.univ) fun i _ => hi i

/-- Exponential decay of the square norm, as long as it starts in the region of the estimate. -/
theorem en_decay {k : ℕ} {g v : ℝ → Fin k → ℝ} {T c ρ : ℝ} (hc : 0 ≤ c)
    (hg : ∀ t ∈ Ici T, HasDerivWithinAt g (v t) (Ici T) t)
    (hd : ∀ t ∈ Ici T, en (g t) < ρ → ∑ i, g t i * v t i ≤ -(c / 2) * en (g t))
    (h0 : en (g T) < ρ) :
    ∀ t ∈ Ici T, en (g t) < ρ ∧ en (g t) ≤ en (g T) * Real.exp (-(c * (t - T))) := by
  have hcont : ContinuousOn (fun t => en (g t)) (Ici T) := fun t ht =>
    (hasDerivWithinAt_en (hg t ht)).continuousWithinAt
  have hder : ∀ t, T < t → HasDerivAt (fun t => en (g t)) (2 * ∑ i, g t i * v t i) t :=
    fun t ht => (hasDerivWithinAt_en (hg t (le_of_lt ht))).hasDerivAt (Ici_mem_nhds ht)
  have hlt : ∀ t ∈ Ici T, en (g t) < ρ := by
    intro t ht
    by_contra hcon
    push_neg at hcon
    set A := Icc T t ∩ (fun s => en (g s)) ⁻¹' Ici ρ with hA
    have hAc : IsClosed A :=
      (hcont.mono Icc_subset_Ici_self).preimage_isClosed_of_isClosed isClosed_Icc isClosed_Ici
    have hne : A.Nonempty := ⟨t, ⟨ht, le_rfl⟩, hcon⟩
    have hbdd : BddBelow A := ⟨T, fun s hs => hs.1.1⟩
    have hmem := hAc.csInf_mem hne hbdd
    set t1 := sInf A with ht1def
    have ht1 : T < t1 := by
      rcases lt_or_eq_of_le hmem.1.1 with h | h
      · exact h
      · have h2 : ρ ≤ en (g t1) := hmem.2
        rw [← h] at h2
        exact absurd h2 (not_le.mpr h0)
    have hanti : AntitoneOn (fun s => en (g s)) (Icc T t1) := by
      refine antitoneOn_of_deriv_nonpos (convex_Icc _ _) (hcont.mono Icc_subset_Ici_self) ?_ ?_
      · intro s hs
        rw [interior_Icc] at hs
        exact (hder s hs.1).differentiableAt.differentiableWithinAt
      · intro s hs
        rw [interior_Icc] at hs
        rw [(hder s hs.1).deriv]
        have hsρ : en (g s) < ρ := by
          by_contra h
          push_neg at h
          have : t1 ≤ s := csInf_le hbdd ⟨⟨le_of_lt hs.1, (le_of_lt hs.2).trans hmem.1.2⟩, h⟩
          linarith [hs.2]
        have h1 := hd s (le_of_lt hs.1) hsρ
        have h2 := mul_nonneg (by linarith : 0 ≤ c / 2) (en_nonneg (g s))
        linarith [neg_mul (c / 2) (en (g s))]
    have h3 : en (g t1) ≤ en (g T) :=
      hanti (left_mem_Icc.mpr (le_of_lt ht1)) (right_mem_Icc.mpr (le_of_lt ht1)) (le_of_lt ht1)
    have h4 : ρ ≤ en (g t1) := hmem.2
    linarith
  intro t ht
  refine ⟨hlt t ht, ?_⟩
  have hD : ∀ s, T < s → HasDerivAt (fun s => en (g s) * Real.exp (c * (s - T)))
      ((2 * ∑ i, g s i * v s i) * Real.exp (c * (s - T)) +
        en (g s) * (Real.exp (c * (s - T)) * (c * 1))) s := fun s hs =>
    (hder s hs).mul (((hasDerivAt_id s).sub_const T).const_mul c).exp
  have hanti : AntitoneOn (fun s => en (g s) * Real.exp (c * (s - T))) (Ici T) := by
    refine antitoneOn_of_deriv_nonpos (convex_Ici _)
      (hcont.mul (by fun_prop : Continuous fun s : ℝ => Real.exp (c * (s - T))).continuousOn) ?_ ?_
    · intro s hs
      rw [interior_Ici] at hs
      exact (hD s hs).differentiableAt.differentiableWithinAt
    · intro s hs
      rw [interior_Ici] at hs
      rw [(hD s hs).deriv]
      have h1 := hd s (Ioi_subset_Ici_self hs) (hlt s (Ioi_subset_Ici_self hs))
      have h2 : 2 * ∑ i, g s i * v s i + c * en (g s) ≤ 0 := by linarith [neg_mul (c / 2) (en (g s))]
      have h3 := mul_nonpos_of_nonpos_of_nonneg h2 (Real.exp_pos (c * (s - T))).le
      nlinarith [h3]
  have h := hanti left_mem_Ici ht ht
  simp only [sub_self, mul_zero, Real.exp_zero, mul_one] at h
  rw [Real.exp_neg, ← div_eq_mul_inv, le_div_iff₀ (Real.exp_pos _)]
  exact h

/-- A perturbation of the diagonal contraction is still a contraction. -/
theorem quad_bound {k : ℕ} (a z e : Fin k → ℝ) {c : ℝ} (hc : 0 < c) (hca : ∀ i, c ≤ a i)
    (he : ‖e‖ ≤ c / (2 * (k + 1)) * ‖z‖) :
    ∑ i, z i * (-(a i) * z i + e i) ≤ -(c / 2) * en z := by
  have hzi : ∀ i, |z i| ≤ ‖z‖ := fun i => by simpa using norm_le_pi_norm z i
  have hei : ∀ i, |e i| ≤ c / (2 * (k + 1)) * ‖z‖ := fun i =>
    le_trans (by simpa using norm_le_pi_norm e i) he
  have hterm : ∀ i, z i * (-(a i) * z i + e i) ≤
      -c * z i ^ 2 + c / (2 * (k + 1)) * ‖z‖ ^ 2 := by
    intro i
    have h1 : z i * e i ≤ ‖z‖ * (c / (2 * (k + 1)) * ‖z‖) :=
      (le_abs_self _).trans (by
        rw [abs_mul]
        exact mul_le_mul (hzi i) (hei i) (abs_nonneg _) (norm_nonneg _))
    have h2 : c * z i ^ 2 ≤ a i * z i ^ 2 := mul_le_mul_of_nonneg_right (hca i) (sq_nonneg _)
    nlinarith [h1, h2]
  have h1 : (k : ℝ) * (c / (2 * (k + 1))) ≤ c / 2 := by
    have hk : (0 : ℝ) < 2 * (k + 1) := by positivity
    rw [mul_div_assoc', div_le_div_iff₀ hk (by norm_num)]
    nlinarith
  have h3 : (k : ℝ) * (c / (2 * (k + 1)) * ‖z‖ ^ 2) ≤ c / 2 * en z := by
    rw [← mul_assoc]
    exact mul_le_mul h1 (norm_sq_le_en z) (sq_nonneg _) (by linarith)
  calc ∑ i, z i * (-(a i) * z i + e i)
      ≤ ∑ i, (-c * z i ^ 2 + c / (2 * (k + 1)) * ‖z‖ ^ 2) :=
        Finset.sum_le_sum fun i _ => hterm i
    _ = -c * en z + k * (c / (2 * (k + 1)) * ‖z‖ ^ 2) := by
        rw [Finset.sum_add_distrib, ← Finset.mul_sum]
        simp [en]
    _ ≤ -(c / 2) * en z := by linarith

/-! ### The variational equation -/

/-- The derivative in the initial value of a solution of `∂ₜΘ = W Θ` solves the linearised
equation. -/
theorem mixed_partials {n P : Type} [NormedAddCommGroup n] [NormedSpace ℝ n]
    [NormedAddCommGroup P] [NormedSpace ℝ P] (Θ : ℝ × n → P) (V : Set (ℝ × n)) (hV : IsOpen V)
    (hΘ : ContDiffOn ℝ ∞ Θ V) (W : P → P) (hW : ContDiff ℝ ∞ W)
    (hode : ∀ q ∈ V, fderiv ℝ Θ q (1, 0) = W (Θ q)) (t : ℝ) (e : n) (h : (t, e) ∈ V) (u : n) :
    HasDerivAt (fun t => fderiv ℝ Θ (t, e) (0, u))
      (fderiv ℝ W (Θ (t, e)) (fderiv ℝ Θ (t, e) (0, u))) t := by
  have hd1 : (1 : WithTop ℕ∞) ≤ ∞ := by exact_mod_cast le_top
  have hΘat : ∀ q ∈ V, ContDiffAt ℝ ∞ Θ q := fun q hq => hΘ.contDiffAt (hV.mem_nhds hq)
  have h1 : ∀ᶠ q in 𝓝 (t, e), HasFDerivAt Θ (fderiv ℝ Θ q) q :=
    Filter.Eventually.mono (hV.mem_nhds h) fun q hq =>
      ((hΘat q hq).differentiableAt hd1).hasFDerivAt
  have h2 : DifferentiableAt ℝ (fderiv ℝ Θ) (t, e) :=
    ((hΘat _ h).fderiv_right (m := ∞) (by exact_mod_cast le_refl _)).differentiableAt hd1
  have hsym := second_derivative_symmetric_of_eventually h1 h2.hasFDerivAt (1, 0) (0, u)
  have hline : HasDerivAt (fun s : ℝ => (s, e)) ((1 : ℝ), (0 : n)) t :=
    (hasDerivAt_id t).prod (hasDerivAt_const t e)
  have hB : HasDerivAt (fun s => fderiv ℝ Θ (s, e))
      (fderiv ℝ (fderiv ℝ Θ) (t, e) (1, 0)) t := by
    have h2' : HasFDerivAt (fderiv ℝ Θ) (fderiv ℝ (fderiv ℝ Θ) (t, e))
        ((fun s : ℝ => (s, e)) t) := h2.hasFDerivAt
    exact h2'.comp_hasDerivAt t hline
  have hC := hB.clm_apply (hasDerivAt_const t ((0 : ℝ), u))
  simp only [map_zero, add_zero] at hC
  refine hC.congr_deriv ?_
  rw [hsym]
  have h3 : HasFDerivAt (fun q => fderiv ℝ Θ q (1, 0))
      ((fderiv ℝ (fderiv ℝ Θ) (t, e)).flip (1, 0)) (t, e) := by
    have := h2.hasFDerivAt.clm_apply (hasFDerivAt_const ((1 : ℝ), (0 : n)) (t, e))
    simpa using this
  have h4 : HasFDerivAt (fun q => W (Θ q))
      ((fderiv ℝ W (Θ (t, e))).comp (fderiv ℝ Θ (t, e))) (t, e) :=
    ((hW.differentiable hd1) _).hasFDerivAt.comp (t, e)
      ((hΘat _ h).differentiableAt hd1).hasFDerivAt
  have h5 : HasFDerivAt (fun q => fderiv ℝ Θ q (1, 0))
      ((fderiv ℝ W (Θ (t, e))).comp (fderiv ℝ Θ (t, e))) (t, e) :=
    h4.congr_of_eventuallyEq (Filter.Eventually.mono (hV.mem_nhds h) fun q hq => hode q hq)
  exact DFunLike.congr_fun (h3.unique h5) (0, u)

/-! ### The global leaf -/

theorem leaf_of_model
    {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {X : Type} [TopologicalSpace X] [ChartedSpace E X] [IsManifold 𝓘(ℝ, E) ∞ X] [T2Space X]
    (F : ℝ → X → X) (h0 : ∀ x, F 0 x = x) (hgrp : ∀ s t x, F (s + t) x = F s (F t x))
    (hF : ContMDiff (𝓘(ℝ, ℝ).prod 𝓘(ℝ, E)) 𝓘(ℝ, E) ∞ (fun z : ℝ × X => F z.1 z.2))
    (V : ∀ x : X, TangentSpace 𝓘(ℝ, E) x)
    (hV : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, E).tangent ∞
      (fun x => (⟨x, V x⟩ : TangentBundle 𝓘(ℝ, E) X)))
    [CompleteSpace E]
    (hFV : ∀ x s, HasMFDerivAt 𝓘(ℝ, ℝ) 𝓘(ℝ, E) (fun t => F t x) s
      ((1 : ℝ →L[ℝ] ℝ).smulRight (V (F s x))))
    (k m : ℕ) (a : Fin k → ℝ) (b : Fin m → ℝ) (ha : ∀ i, 0 < a i) (hb : ∀ j, 0 < b j)
    (U : Set (Ph k m)) (hU : IsOpen U) (hU0 : (0 : Ph k m) ∈ U) (O : Set X) (hO : IsOpen O)
    (φ : Ph k m → X) (κ : X → Ph k m)
    (hφ : ContMDiffOn 𝓘(ℝ, Ph k m) 𝓘(ℝ, E) ∞ φ U)
    (hκ : ContMDiffOn 𝓘(ℝ, E) 𝓘(ℝ, Ph k m) ∞ κ O)
    (hφO : MapsTo φ U O) (hκU : MapsTo κ O U) (hκφ : ∀ u ∈ U, κ (φ u) = u)
    (hφκ : ∀ x ∈ O, φ (κ x) = x)
    (W : Ph k m → Ph k m) (hW : ContDiff ℝ ∞ W) (hW0 : W 0 = 0)
    (hDW : ∀ z : Ph k m, fderiv ℝ W 0 z = (fun i => -(a i) * z.1 i, fun j => b j * z.2 j))
    (hVW : ∀ u ∈ U, V (φ u) = mfderiv 𝓘(ℝ, Ph k m) 𝓘(ℝ, E) φ u (W u))
    (Q : ∀ x : X, TangentSpace 𝓘(ℝ, E) x → ℝ)
    (hQ : ∀ (u ℓ : ℝ → Ph k m), Tendsto u atTop (𝓝 0) →
      (Tendsto (fun t => Q (φ (u t)) (mfderiv 𝓘(ℝ, Ph k m) 𝓘(ℝ, E) φ (u t) (ℓ t)))
        atTop (𝓝 0) ↔ Tendsto ℓ atTop (𝓝 0))) :
    ∃ ι : (Fin k → ℝ) → X, ContMDiff 𝓘(ℝ, Fin k → ℝ) 𝓘(ℝ, E) ∞ ι ∧ Function.Injective ι ∧
      Set.range ι = {x | Tendsto (fun t => F t x) atTop (𝓝 (φ 0))} ∧
      (∀ q, Function.Injective (mfderiv 𝓘(ℝ, Fin k → ℝ) 𝓘(ℝ, E) ι q) ∧
        Set.range (mfderiv 𝓘(ℝ, Fin k → ℝ) 𝓘(ℝ, E) ι q) =
          {v | Tendsto (fun t => Q (F t (ι q)) (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) (F t) (ι q) v))
            atTop (𝓝 0)}) ∧
      ι 0 = φ 0 ∧
      Set.range (mfderiv 𝓘(ℝ, Fin k → ℝ) 𝓘(ℝ, E) ι 0) =
        Set.range (fun x : Fin k → ℝ => mfderiv 𝓘(ℝ, Ph k m) 𝓘(ℝ, E) φ 0 (x, 0)) := by
  have hd1 : (1 : WithTop ℕ∞) ≤ ∞ := by exact_mod_cast le_top
  -- the flow
  have hFc : ∀ t, ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, E) ∞ (F t) := fun t =>
    hF.comp (contMDiff_const.prod_mk contMDiff_id)
  have hFd : ∀ t z, MDifferentiableAt 𝓘(ℝ, E) 𝓘(ℝ, E) (F t) z := fun t z =>
    (hFc t z).mdifferentiableAt hd1
  have hFcurve : ∀ z : X, Continuous fun t => F t z := fun z =>
    continuous_iff_continuousAt.mpr fun t => (hFV z t).continuousAt
  have hcomp : ∀ s t z (v : E), mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) (F s) (F t z)
      (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) (F t) z v) = mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) (F (s + t)) z v := by
    intro s t z v
    have e : F (s + t) = F s ∘ F t := funext fun x => hgrp s t x
    rw [e, mfderiv_comp z (hFd s _) (hFd t z)]
    rfl
  have hF0 : F 0 = id := funext h0
  have hid : ∀ z (v : E), mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) (F 0) z v = v := by
    intro z v
    rw [hF0, mfderiv_id]
    rfl
  have hVinv : ∀ τ z, mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) (F τ) z (V z) = V (F τ z) := by
    intro τ z
    have h1 : HasMFDerivAt 𝓘(ℝ, ℝ) 𝓘(ℝ, E) (F τ ∘ fun t => F t z) 0
        ((mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) (F τ) (F 0 z)).comp
          ((1 : ℝ →L[ℝ] ℝ).smulRight (V (F 0 z)))) :=
      HasMFDerivAt.comp 0 (hFd τ _).hasMFDerivAt (hFV z 0)
    have e : (F τ ∘ fun t => F t z) = fun t => F t (F τ z) := by
      funext t
      show F τ (F t z) = F t (F τ z)
      rw [← hgrp, ← hgrp, add_comm]
    rw [e] at h1
    have h3 := DFunLike.congr_fun (hasMFDerivAt_unique h1 (hFV (F τ z) 0)) (1 : ℝ)
    change mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) (F τ) (F 0 z) ((1 : ℝ) • (show E from V (F 0 z))) =
      (1 : ℝ) • (show E from V (F 0 (F τ z))) at h3
    rw [one_smul, one_smul, h0, h0] at h3
    exact h3
  -- the chart
  have hφat : ∀ u ∈ U, MDifferentiableAt 𝓘(ℝ, Ph k m) 𝓘(ℝ, E) φ u := fun u hu =>
    (hφ.contMDiffAt (hU.mem_nhds hu)).mdifferentiableAt hd1
  have hκat : ∀ x ∈ O, MDifferentiableAt 𝓘(ℝ, E) 𝓘(ℝ, Ph k m) κ x := fun x hx =>
    (hκ.contMDiffAt (hO.mem_nhds hx)).mdifferentiableAt hd1
  have hdκφ : ∀ u ∈ U, ∀ ℓ : Ph k m, mfderiv 𝓘(ℝ, E) 𝓘(ℝ, Ph k m) κ (φ u)
      (mfderiv 𝓘(ℝ, Ph k m) 𝓘(ℝ, E) φ u ℓ) = ℓ := by
    intro u hu ℓ
    have e : κ ∘ φ =ᶠ[𝓝 u] id := by
      filter_upwards [hU.mem_nhds hu] with v hv using hκφ v hv
    have h1 := mfderiv_comp u (hκat _ (hφO hu)) (hφat u hu)
    rw [e.mfderiv_eq, mfderiv_id] at h1
    exact (DFunLike.congr_fun h1 ℓ).symm
  have hdφκ : ∀ x ∈ O, ∀ v : E, mfderiv 𝓘(ℝ, Ph k m) 𝓘(ℝ, E) φ (κ x)
      (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, Ph k m) κ x v) = v := by
    intro x hx v
    have e : φ ∘ κ =ᶠ[𝓝 x] id := by
      filter_upwards [hO.mem_nhds hx] with y hy using hφκ y hy
    have h1 := mfderiv_comp x (hφat _ (hκU hx)) (hκat x hx)
    rw [e.mfderiv_eq, mfderiv_id] at h1
    exact (DFunLike.congr_fun h1 v).symm
  have hκF : ∀ z s, F s z ∈ O → HasDerivAt (fun t => κ (F t z)) (W (κ (F s z))) s := by
    intro z s hs
    have h1 : HasMFDerivAt 𝓘(ℝ, ℝ) 𝓘(ℝ, Ph k m) (κ ∘ fun t => F t z) s
        ((mfderiv 𝓘(ℝ, E) 𝓘(ℝ, Ph k m) κ (F s z)).comp
          ((1 : ℝ →L[ℝ] ℝ).smulRight (V (F s z)))) :=
      HasMFDerivAt.comp s (hκat _ hs).hasMFDerivAt (hFV z s)
    have hv : mfderiv 𝓘(ℝ, E) 𝓘(ℝ, Ph k m) κ (F s z) (V (F s z)) = W (κ (F s z)) := by
      have hu := hκU hs
      have e := hdκφ (κ (F s z)) hu (W (κ (F s z)))
      rw [← hVW _ hu, hφκ _ hs] at e
      exact e
    refine (hasMFDerivAt_iff_hasFDerivAt.mp h1).hasDerivAt.congr_deriv ?_
    change mfderiv 𝓘(ℝ, E) 𝓘(ℝ, Ph k m) κ (F s z) ((1 : ℝ) • (show E from V (F s z))) = _
    rw [one_smul]
    exact hv
  -- the local stable manifold
  obtain ⟨Dl, hDl⟩ : ∃ Dl : Ph k m →L[ℝ] Ph k m, Dl = fderiv ℝ W 0 := ⟨_, rfl⟩
  have hDlz : ∀ z : Ph k m, Dl z = (fun i => -(a i) * z.1 i, fun j => b j * z.2 j) := fun z => by
    rw [hDl]
    exact hDW z
  have hR : ContDiff ℝ ∞ fun z => W z - Dl z := hW.sub Dl.contDiff
  have hR0 : (fun z => W z - Dl z) 0 = 0 := by simp [hW0]
  have hDR : fderiv ℝ (fun z => W z - Dl z) 0 = 0 := by
    have : HasFDerivAt (fun z => W z - Dl z) (Dl - Dl) 0 := by
      have h1 : HasFDerivAt W Dl 0 := by
        rw [hDl]
        exact ((hW.differentiable hd1) 0).hasFDerivAt
      exact h1.sub Dl.hasFDerivAt
    rw [this.fderiv, sub_self]
  obtain ⟨r, hr, h, hh, hh0, hDh, hfwd, ε, hε, hchar⟩ :=
    StableLocal.proved k m a b ha hb (fun z => W z - Dl z) hR hR0 hDR W (fun z => by
      rw [← hDlz z]
      simp)
  obtain ⟨σ, hσdef⟩ : ∃ σ : (Fin k → ℝ) → Ph k m, σ = fun y => (y, h y) := ⟨_, rfl⟩
  have hσv : ∀ y, σ y = (y, h y) := fun y => by rw [hσdef]
  obtain ⟨w, hwdef⟩ : ∃ w : (Fin k → ℝ) → (Fin k → ℝ), w = fun y => (W (σ y)).1 := ⟨_, rfl⟩
  have hwv : ∀ y, w y = (W (σ y)).1 := fun y => by rw [hwdef]
  have hσ : ContDiff ℝ ∞ σ := by
    rw [hσdef]
    exact contDiff_id.prod hh
  have hσ0 : σ 0 = 0 := by
    rw [hσv, hh0]
    rfl
  have hDσ : ∀ y, HasFDerivAt σ
      ((ContinuousLinearMap.id ℝ (Fin k → ℝ)).prod (fderiv ℝ h y)) y := fun y => by
    rw [hσdef]
    exact (hasFDerivAt_id y).prod ((hh.differentiable hd1) y).hasFDerivAt
  have hinv : ∀ y, ‖y‖ < r → (W (σ y)).2 = fderiv ℝ h y (w y) := by
    intro y hy
    obtain ⟨γ, hγ0, hγd, hγg, -⟩ := hfwd y hy
    have h0m : (0 : ℝ) ∈ Ici (0 : ℝ) := left_mem_Ici
    have hd := hγd 0 h0m
    rw [hγ0, ← hσv] at hd
    have h1 : HasDerivWithinAt (fun t => (γ t).1) (w y) (Ici 0) 0 := by
      rw [hwv]
      exact (ContinuousLinearMap.fst ℝ (Fin k → ℝ) (Fin m → ℝ)).hasFDerivAt.comp_hasDerivWithinAt
        0 hd
    have h2 : HasDerivWithinAt (fun t => (γ t).2) (W (σ y)).2 (Ici 0) 0 :=
      (ContinuousLinearMap.snd ℝ (Fin k → ℝ) (Fin m → ℝ)).hasFDerivAt.comp_hasDerivWithinAt 0 hd
    have h3 : HasDerivWithinAt (fun t => h ((γ t).1)) (fderiv ℝ h y (w y)) (Ici 0) 0 := by
      have e : (γ 0).1 = y := by rw [hγ0]
      have hh' : HasFDerivAt h (fderiv ℝ h y) ((γ 0).1) := by
        rw [e]
        exact ((hh.differentiable hd1) y).hasFDerivAt
      exact hh'.comp_hasDerivWithinAt 0 h1
    have h4 : HasDerivWithinAt (fun t => (γ t).2) (fderiv ℝ h y (w y)) (Ici 0) 0 :=
      h3.congr (fun t ht => (hγg t ht).1) (hγg 0 h0m).1
    exact (uniqueDiffOn_Ici (0 : ℝ) 0 h0m).eq_deriv _ h2 h4
  obtain ⟨c, hc, hca, -⟩ := StableLocal.exists_lower a b ha hb
  have hk1 : (0 : ℝ) < c / (2 * (k + 1)) := by positivity
  have hDwsplit : ∀ y : Fin k → ℝ, (Dl (y, 0)).1 = fun i => -(a i) * y i := fun y => by
    rw [hDlz]
  have hDsnd : ∀ v : Fin m → ℝ, (Dl (0, v)).1 = 0 := fun v => by
    rw [hDlz]
    funext i
    simp
  have hDw0 : HasFDerivAt w ((ContinuousLinearMap.fst ℝ (Fin k → ℝ) (Fin m → ℝ)).comp
      (Dl.comp (ContinuousLinearMap.inl ℝ (Fin k → ℝ) (Fin m → ℝ)))) 0 := by
    have hWd : HasFDerivAt W Dl (σ 0) := by
      rw [hσ0, hDl]
      exact ((hW.differentiable hd1) 0).hasFDerivAt
    have hσd : HasFDerivAt σ (ContinuousLinearMap.inl ℝ (Fin k → ℝ) (Fin m → ℝ)) 0 := by
      have := hDσ 0
      rw [hDh] at this
      exact this
    rw [hwdef]
    exact (ContinuousLinearMap.fst ℝ (Fin k → ℝ) (Fin m → ℝ)).hasFDerivAt.comp 0
      (hWd.comp 0 hσd)
  have hev : ∀ᶠ y in 𝓝 (0 : Fin k → ℝ),
      ‖y‖ < r ∧ σ y ∈ U ∧ ∑ i, y i * w y i ≤ -(c / 2) * en y ∧ ‖σ y‖ < ε := by
    have h1 : ∀ᶠ y in 𝓝 (0 : Fin k → ℝ), ‖y‖ < r := by
      filter_upwards [Metric.ball_mem_nhds (0 : Fin k → ℝ) hr] with y hy
      simpa using hy
    have h2 : ∀ᶠ y in 𝓝 (0 : Fin k → ℝ), σ y ∈ U := by
      have := hσ.continuous.tendsto 0
      rw [hσ0] at this
      exact this (hU.mem_nhds hU0)
    have h3 : ∀ᶠ y in 𝓝 (0 : Fin k → ℝ), ‖σ y‖ < ε := by
      have := hσ.continuous.norm.tendsto 0
      rw [hσ0, norm_zero] at this
      exact this (gt_mem_nhds hε)
    have h4 : ∀ᶠ y in 𝓝 (0 : Fin k → ℝ), ∑ i, y i * w y i ≤ -(c / 2) * en y := by
      have hw0 : w 0 = 0 := by
        rw [hwv, hσ0, hW0]
        rfl
      filter_upwards [hDw0.isLittleO.def hk1] with y hy
      rw [hw0, sub_zero, sub_zero] at hy
      have e : ((ContinuousLinearMap.fst ℝ (Fin k → ℝ) (Fin m → ℝ)).comp
          (Dl.comp (ContinuousLinearMap.inl ℝ (Fin k → ℝ) (Fin m → ℝ)))) y =
          fun i => -(a i) * y i := hDwsplit y
      rw [e] at hy
      have := quad_bound a y (w y - fun i => -(a i) * y i) hc hca hy
      refine le_of_eq_of_le (Finset.sum_congr rfl fun i _ => ?_) this
      simp
    filter_upwards [h1, h2, h3, h4] with y a1 a2 a3 a4 using ⟨a1, a2, a4, a3⟩
  obtain ⟨δ, hδ, hball⟩ := Metric.eventually_nhds_iff.mp hev
  have hP : ∀ y : Fin k → ℝ, en y < δ ^ 2 →
      ‖y‖ < r ∧ σ y ∈ U ∧ ∑ i, y i * w y i ≤ -(c / 2) * en y ∧ ‖σ y‖ < ε := by
    intro y hy
    apply hball
    rw [dist_zero_right]
    exact lt_of_pow_lt_pow_left₀ 2 hδ.le (lt_of_le_of_lt (norm_sq_le_en y) hy)
  have hBopen : IsOpen {y : Fin k → ℝ | en y < δ ^ 2} :=
    isOpen_lt contDiff_en.continuous continuous_const
  obtain ⟨P, hPdef⟩ : ∃ P : (Fin k → ℝ) → X, P = fun y => φ (σ y) := ⟨_, rfl⟩
  have hPv : ∀ y, P y = φ (σ y) := fun y => by rw [hPdef]
  have hPB : ∀ y, en y < δ ^ 2 → κ (P y) = σ y := fun y hy => by
    rw [hPv]
    exact hκφ _ (hP y hy).2.1
  have hPO : ∀ y, en y < δ ^ 2 → P y ∈ O := fun y hy => by
    rw [hPv]
    exact hφO (hP y hy).2.1
  have hPd : ∀ y, en y < δ ^ 2 → HasMFDerivAt 𝓘(ℝ, Fin k → ℝ) 𝓘(ℝ, E) P y
      ((mfderiv 𝓘(ℝ, Ph k m) 𝓘(ℝ, E) φ (σ y)).comp
        ((ContinuousLinearMap.id ℝ (Fin k → ℝ)).prod (fderiv ℝ h y))) := by
    intro y hy
    rw [hPdef]
    exact HasMFDerivAt.comp y (hφat _ (hP y hy).2.1).hasMFDerivAt (hDσ y).hasMFDerivAt
  have hPdu : ∀ y, en y < δ ^ 2 → ∀ u : Fin k → ℝ, mfderiv 𝓘(ℝ, Fin k → ℝ) 𝓘(ℝ, E) P y u =
      mfderiv 𝓘(ℝ, Ph k m) 𝓘(ℝ, E) φ (σ y) (u, fderiv ℝ h y u) := by
    intro y hy u
    rw [(hPd y hy).mfderiv]
    rfl
  have hPV : ∀ y, en y < δ ^ 2 → mfderiv 𝓘(ℝ, Fin k → ℝ) 𝓘(ℝ, E) P y (w y) = V (P y) := by
    intro y hy
    have e : (w y, fderiv ℝ h y (w y)) = W (σ y) :=
      Prod.ext (hwv y) (hinv y (hP y hy).1).symm
    rw [hPdu y hy, e, hPv, hVW _ (hP y hy).2.1]
  have hPinj : ∀ y, en y < δ ^ 2 → Function.Injective
      (mfderiv 𝓘(ℝ, Fin k → ℝ) 𝓘(ℝ, E) P y) := by
    intro y hy u u' huu
    have e : ∀ u : Fin k → ℝ, mfderiv 𝓘(ℝ, E) 𝓘(ℝ, Ph k m) κ (φ (σ y))
        (mfderiv 𝓘(ℝ, Fin k → ℝ) 𝓘(ℝ, E) P y u) = (u, fderiv ℝ h y u) := fun u => by
      rw [hPdu y hy]
      exact hdκφ _ (hP y hy).2.1 _
    have := congrArg (fun v => mfderiv 𝓘(ℝ, E) 𝓘(ℝ, Ph k m) κ (φ (σ y)) v) huu
    simp only [e] at this
    exact congrArg Prod.fst this
  -- forward trajectories of the local leaf
  have hflow : ∀ y, en y < δ ^ 2 → ∀ t, 0 ≤ t →
      F t (P y) = P ((κ (F t (P y))).1) ∧
        en ((κ (F t (P y))).1) ≤ en y * Real.exp (-(c * t)) ∧
        en ((κ (F t (P y))).1) < δ ^ 2 := by
    intro y hy t ht
    obtain ⟨γ, hγ0, hγd, hγg, -⟩ := hfwd y (hP y hy).1
    have hγσ : ∀ s ∈ Ici (0 : ℝ), γ s = σ ((γ s).1) := fun s hs => by
      rw [hσv]
      exact Prod.ext rfl (hγg s hs).1
    have hη0 : (γ 0).1 = y := by rw [hγ0]
    have hdec := en_decay (g := fun s => (γ s).1) (v := fun s => w ((γ s).1)) (T := 0)
      (ρ := δ ^ 2) hc.le
      (fun s hs => by
        have := (ContinuousLinearMap.fst ℝ (Fin k → ℝ) (Fin m → ℝ)).hasFDerivAt.comp_hasDerivWithinAt
          s (hγd s hs)
        refine this.congr_deriv ?_
        show (W (γ s)).1 = w ((γ s).1)
        rw [hwv, ← hγσ s hs])
      (fun s _ hlt => (hP _ hlt).2.2.1)
      (by
        show en (γ 0).1 < δ ^ 2
        rw [hη0]
        exact hy)
    have hU' : ∀ s, 0 ≤ s → γ s ∈ U := fun s hs => by
      rw [hγσ s hs]
      exact (hP _ (hdec s hs).1).2.1
    have hshift : ∀ s, 0 < s → F t (φ (γ s)) = φ (γ (s + t)) := by
      intro s hs
      have hα : IsIntegralCurveOn (fun u => F u (φ (γ s))) V (Ioo (-s) (t + 1)) :=
        fun u _ => hFV _ u
      have hβ : IsIntegralCurveOn (fun u => φ (γ (s + u))) V (Ioo (-s) (t + 1)) := by
        intro u hu
        have hsu : 0 < s + u := by linarith [hu.1]
        have hmem := hU' (s + u) hsu.le
        have h1 : HasDerivAt γ (W (γ (s + u))) (s + u) :=
          (hγd _ hsu.le).hasDerivAt (Ici_mem_nhds hsu)
        have h2 : HasDerivAt (fun u => γ (s + u)) (W (γ (s + u))) u :=
          HasDerivAt.comp_const_add s u h1
        have h3 : HasMFDerivAt 𝓘(ℝ, ℝ) 𝓘(ℝ, E) (φ ∘ fun u => γ (s + u)) u
            ((mfderiv 𝓘(ℝ, Ph k m) 𝓘(ℝ, E) φ (γ (s + u))).comp
              ((1 : ℝ →L[ℝ] ℝ).smulRight (W (γ (s + u))))) :=
          HasMFDerivAt.comp u (hφat _ hmem).hasMFDerivAt h2.hasFDerivAt.hasMFDerivAt
        have e : (mfderiv 𝓘(ℝ, Ph k m) 𝓘(ℝ, E) φ (γ (s + u))).comp
              ((1 : ℝ →L[ℝ] ℝ).smulRight (W (γ (s + u)))) =
            (1 : ℝ →L[ℝ] ℝ).smulRight (V (φ (γ (s + u)))) := by
          refine ContinuousLinearMap.ext_ring ?_
          rw [hVW _ hmem]
          change mfderiv 𝓘(ℝ, Ph k m) 𝓘(ℝ, E) φ (γ (s + u)) ((1 : ℝ) • W (γ (s + u))) =
            (1 : ℝ) • (show E from mfderiv 𝓘(ℝ, Ph k m) 𝓘(ℝ, E) φ (γ (s + u)) (W (γ (s + u))))
          rw [one_smul, one_smul]
        rw [e] at h3
        exact h3
      have h00 : (0 : ℝ) ∈ Ioo (-s) (t + 1) := ⟨by linarith, by linarith⟩
      have := isIntegralCurveOn_Ioo_eqOn_of_contMDiff_boundaryless (t₀ := 0) h00 (hV.of_le hd1)
        hα hβ (by
          show F 0 (φ (γ s)) = φ (γ (s + 0))
          rw [h0, add_zero])
      exact this ⟨by linarith, by linarith⟩
    have hγc : ContinuousOn γ (Ici 0) := fun s hs => (hγd s hs).continuousWithinAt
    have hlim0 : Tendsto γ (𝓝[>] 0) (𝓝 (γ 0)) :=
      (hγc 0 left_mem_Ici).mono Ioi_subset_Ici_self
    have hlimt : Tendsto (fun s => γ (s + t)) (𝓝[>] 0) (𝓝 (γ t)) := by
      refine (hγc t ht).tendsto.comp ?_
      refine tendsto_nhdsWithin_iff.mpr ⟨?_, ?_⟩
      · have : Tendsto (fun s : ℝ => s + t) (𝓝 0) (𝓝 (0 + t)) :=
          (continuous_id.add continuous_const).tendsto 0
        rw [zero_add] at this
        exact this.mono_left nhdsWithin_le_nhds
      · filter_upwards [self_mem_nhdsWithin] with s hs
        exact add_nonneg (le_of_lt hs) ht
    have h1 : Tendsto (fun s => F t (φ (γ s))) (𝓝[>] 0) (𝓝 (F t (φ (γ 0)))) :=
      ((hFc t).continuous.tendsto _).comp
        (((hφat _ (hU' 0 le_rfl)).continuousAt.tendsto).comp hlim0)
    have h2 : Tendsto (fun s => F t (φ (γ s))) (𝓝[>] 0) (𝓝 (φ (γ t))) := by
      refine (((hφat _ (hU' t ht)).continuousAt.tendsto).comp hlimt).congr' ?_
      filter_upwards [self_mem_nhdsWithin] with s hs
      exact (hshift s hs).symm
    have h3 := tendsto_nhds_unique h1 h2
    have h4 : F t (P y) = P ((γ t).1) := by
      have e0 : γ 0 = σ y := by rw [hγ0, hσv]
      rw [hPv, hPv, ← e0, ← hγσ t ht]
      exact h3
    have h5 : (κ (F t (P y))).1 = (γ t).1 := by
      rw [h4, hPB _ (hdec t ht).1, hσv]
    rw [h5]
    refine ⟨h4, ?_, (hdec t ht).1⟩
    have := (hdec t ht).2
    simp only [sub_zero] at this
    rwa [hη0] at this
  have htend : ∀ y, en y < δ ^ 2 → Tendsto (fun t => (κ (F t (P y))).1) atTop (𝓝 0) := by
    intro y hy
    apply tendsto_zero_of_en
    have hexp : Tendsto (fun t => en y * Real.exp (-(c * t))) atTop (𝓝 0) := by
      have : Tendsto (fun t => Real.exp (-(c * t))) atTop (𝓝 0) :=
        Real.tendsto_exp_neg_atTop_nhds_zero.comp (tendsto_id.const_mul_atTop hc)
      simpa using this.const_mul (en y)
    refine squeeze_zero' (Eventually.of_forall fun t => en_nonneg _) ?_ hexp
    filter_upwards [eventually_ge_atTop 0] with t ht using (hflow y hy t ht).2.1
  -- the set of times spent in the local leaf
  obtain ⟨I, hIdef⟩ : ∃ I : X → Set ℝ, I = fun x => {s | ∃ y, en y < δ ^ 2 ∧ F s x = P y} :=
    ⟨_, rfl⟩
  have hImem : ∀ x s, s ∈ I x ↔ ∃ y, en y < δ ^ 2 ∧ F s x = P y := fun x s => by
    rw [hIdef]
    rfl
  have hup : ∀ x s t, s ∈ I x → s ≤ t → t ∈ I x := by
    intro x s t hs hst
    obtain ⟨y, hy, e⟩ := (hImem x s).mp hs
    have hτ : 0 ≤ t - s := sub_nonneg.mpr hst
    have h1 := hflow y hy (t - s) hτ
    refine (hImem x t).mpr ⟨_, h1.2.2, ?_⟩
    rw [← h1.1, ← e, ← hgrp, sub_add_cancel]
  have hIopen : ∀ x, IsOpen (I x) := by
    intro x
    rw [Metric.isOpen_iff]
    intro s1 hs1
    obtain ⟨y1, hy1, e1⟩ := (hImem x s1).mp hs1
    have hwc : ContDiff ℝ ∞ w := by
      rw [hwdef]
      exact (hW.comp hσ).fst
    obtain ⟨ζ, hζ0, τ, hτ, hζ⟩ :=
      exists_forall_hasDerivAt_Ioo_eq_of_contDiffAt 0 ((hwc.of_le hd1).contDiffAt (x := y1))
    have hnear : ∀ᶠ t in 𝓝 (0 : ℝ), en (ζ t) < δ ^ 2 ∧ t ∈ Ioo (0 - τ) (0 + τ) := by
      have h00 : (0 : ℝ) ∈ Ioo (0 - τ) (0 + τ) := ⟨by linarith, by linarith⟩
      have hζc : ContinuousAt (fun t => en (ζ t)) 0 :=
        contDiff_en.continuous.continuousAt.comp (hζ 0 h00).continuousAt
      have : en (ζ 0) < δ ^ 2 := by rw [hζ0]; exact hy1
      exact (hζc.eventually_lt_const this).and (isOpen_Ioo.mem_nhds h00)
    obtain ⟨τ', hτ', hsub⟩ := Metric.eventually_nhds_iff.mp hnear
    refine ⟨τ', hτ', fun s hs => ?_⟩
    have hsub' : ∀ t ∈ Ioo (-τ') τ', en (ζ t) < δ ^ 2 ∧ t ∈ Ioo (0 - τ) (0 + τ) := by
      intro t ht
      refine hsub ?_
      rw [Real.dist_eq, sub_zero, abs_lt]
      exact ht
    have hα : IsIntegralCurveOn (fun u => F u (P y1)) V (Ioo (-τ') τ') := fun u _ => hFV _ u
    have hβ : IsIntegralCurveOn (fun u => P (ζ u)) V (Ioo (-τ') τ') := by
      intro u hu
      obtain ⟨hu1, hu2⟩ := hsub' u hu
      have h3 : HasMFDerivAt 𝓘(ℝ, ℝ) 𝓘(ℝ, E) (P ∘ ζ) u
          ((mfderiv 𝓘(ℝ, Fin k → ℝ) 𝓘(ℝ, E) P (ζ u)).comp
            ((1 : ℝ →L[ℝ] ℝ).smulRight (w (ζ u)))) :=
        HasMFDerivAt.comp u (hPd _ hu1).mdifferentiableAt.hasMFDerivAt
          (hζ u hu2).hasFDerivAt.hasMFDerivAt
      have e : (mfderiv 𝓘(ℝ, Fin k → ℝ) 𝓘(ℝ, E) P (ζ u)).comp
            ((1 : ℝ →L[ℝ] ℝ).smulRight (w (ζ u))) =
          (1 : ℝ →L[ℝ] ℝ).smulRight (V (P (ζ u))) := by
        refine ContinuousLinearMap.ext_ring ?_
        rw [← hPV _ hu1]
        change mfderiv 𝓘(ℝ, Fin k → ℝ) 𝓘(ℝ, E) P (ζ u) ((1 : ℝ) • w (ζ u)) =
          (1 : ℝ) • (show E from mfderiv 𝓘(ℝ, Fin k → ℝ) 𝓘(ℝ, E) P (ζ u) (w (ζ u)))
        rw [one_smul, one_smul]
      rw [e] at h3
      exact h3
    have h00 : (0 : ℝ) ∈ Ioo (-τ') τ' := ⟨by linarith, by linarith⟩
    have heq := isIntegralCurveOn_Ioo_eqOn_of_contMDiff_boundaryless (t₀ := 0) h00 (hV.of_le hd1)
      hα hβ (by
        show F 0 (P y1) = P (ζ 0)
        rw [h0, hζ0])
    have ht : s - s1 ∈ Ioo (-τ') τ' := by
      rw [Metric.mem_ball, Real.dist_eq, abs_lt] at hs
      exact hs
    refine (hImem x s).mpr ⟨_, (hsub' _ ht).1, ?_⟩
    have h1 : F (s - s1) (P y1) = P (ζ (s - s1)) := heq ht
    rw [← h1, ← e1, ← hgrp, sub_add_cancel]
  -- the radial parametrization
  obtain ⟨μ, hμdef⟩ : ∃ μ : (Fin k → ℝ) → (Fin k → ℝ),
      μ = fun q => (δ / Real.sqrt (1 + en q)) • q := ⟨_, rfl⟩
  obtain ⟨ν, hνdef⟩ : ∃ ν : (Fin k → ℝ) → (Fin k → ℝ),
      ν = fun y => (Real.sqrt (δ ^ 2 - en y))⁻¹ • y := ⟨_, rfl⟩
  have h1en : ∀ q : Fin k → ℝ, 0 < 1 + en q := fun q => by linarith [en_nonneg q]
  have hsq : ∀ q, en (μ q) = δ ^ 2 - δ ^ 2 / (1 + en q) := by
    intro q
    have h1 := h1en q
    rw [hμdef]
    show en ((δ / Real.sqrt (1 + en q)) • q) = _
    rw [en_smul, div_pow, Real.sq_sqrt h1.le]
    field_simp
    ring
  have hμB : ∀ q, en (μ q) < δ ^ 2 := fun q => by
    rw [hsq]
    have : 0 < δ ^ 2 / (1 + en q) := div_pos (pow_pos hδ 2) (h1en q)
    linarith
  have hνμ : ∀ q, ν (μ q) = q := by
    intro q
    have h1 := h1en q
    have e : δ ^ 2 - en (μ q) = δ ^ 2 / (1 + en q) := by rw [hsq]; ring
    rw [hνdef]
    show (Real.sqrt (δ ^ 2 - en (μ q)))⁻¹ • μ q = q
    rw [e, Real.sqrt_div' _ h1.le, Real.sqrt_sq hδ.le, hμdef]
    show (δ / Real.sqrt (1 + en q))⁻¹ • ((δ / Real.sqrt (1 + en q)) • q) = q
    exact inv_smul_smul₀ (div_pos hδ (Real.sqrt_pos.mpr h1)).ne' q
  have hμν : ∀ y, en y < δ ^ 2 → μ (ν y) = y ∧ en (ν y) = en y / (δ ^ 2 - en y) := by
    intro y hy
    have h1 : 0 < δ ^ 2 - en y := by linarith
    have hs : 0 < Real.sqrt (δ ^ 2 - en y) := Real.sqrt_pos.mpr h1
    have h2 : en (ν y) = en y / (δ ^ 2 - en y) := by
      rw [hνdef]
      show en ((Real.sqrt (δ ^ 2 - en y))⁻¹ • y) = _
      rw [en_smul, inv_pow, Real.sq_sqrt h1.le, inv_mul_eq_div]
    refine ⟨?_, h2⟩
    have h3 : 1 + en (ν y) = δ ^ 2 / (δ ^ 2 - en y) := by
      rw [h2]
      field_simp
    have h4 : δ / Real.sqrt (1 + en (ν y)) = Real.sqrt (δ ^ 2 - en y) := by
      rw [h3, Real.sqrt_div' _ h1.le, Real.sqrt_sq hδ.le]
      field_simp
    rw [hμdef]
    show (δ / Real.sqrt (1 + en (ν y))) • ν y = y
    rw [h4, hνdef]
    show Real.sqrt (δ ^ 2 - en y) • ((Real.sqrt (δ ^ 2 - en y))⁻¹ • y) = y
    exact smul_inv_smul₀ hs.ne' y
  have hμC : ContDiff ℝ ∞ μ := by
    rw [hμdef]
    exact (contDiff_const.div ((contDiff_const.add contDiff_en).sqrt fun q => (h1en q).ne')
      fun q => (Real.sqrt_pos.mpr (h1en q)).ne').smul contDiff_id
  have hμd : ∀ q, DifferentiableAt ℝ μ q := fun q => (hμC.differentiable hd1) q
  have hSd : ∀ q : Fin k → ℝ, DifferentiableAt ℝ (en : (Fin k → ℝ) → ℝ) q := fun q =>
    (contDiff_en.differentiable hd1) q
  obtain ⟨ι, hιdef⟩ : ∃ ι : (Fin k → ℝ) → X, ι = fun q => F (-(en q)) (P (μ q)) := ⟨_, rfl⟩
  have hιv : ∀ q, ι q = F (-(en q)) (P (μ q)) := fun q => by rw [hιdef]
  have hPμ : ContMDiff 𝓘(ℝ, Fin k → ℝ) 𝓘(ℝ, E) ∞ (fun q => P (μ q)) := by
    have h1 : ContMDiff 𝓘(ℝ, Fin k → ℝ) 𝓘(ℝ, Ph k m) ∞ (σ ∘ μ) := (hσ.comp hμC).contMDiff
    have h2 := hφ.comp_contMDiff h1 (fun q => (hP _ (hμB q)).2.1)
    have e : (fun q => P (μ q)) = φ ∘ (σ ∘ μ) := funext fun q => hPv _
    rw [e]
    exact h2
  have hιC : ContMDiff 𝓘(ℝ, Fin k → ℝ) 𝓘(ℝ, E) ∞ ι := by
    rw [hιdef]
    exact hF.comp ((contDiff_en.neg.contMDiff).prod_mk hPμ)
  have hιF : ∀ q t, F t (ι q) = F (t - en q) (P (μ q)) := fun q t => by
    rw [hιv, ← hgrp, ← sub_eq_add_neg]
  have hinj : Function.Injective ι := by
    have key : ∀ q q', en q ≤ en q' → ι q = ι q' → q = q' := by
      intro q q' hle heq
      have h1 := congrArg (F (en q')) heq
      rw [hιF, hιF, sub_self, h0] at h1
      have hτ : 0 ≤ en q' - en q := by linarith
      have h2 := (hflow (μ q) (hμB q) _ hτ).2.1
      rw [h1, hPB _ (hμB q'), hσv] at h2
      have h3 : en (μ q) * Real.exp (-(c * (en q' - en q))) ≤ en (μ q) := by
        refine mul_le_of_le_one_right (en_nonneg _) (Real.exp_le_one_iff.mpr ?_)
        have := mul_nonneg hc.le hτ
        linarith
      have h4 : en (μ q) ≤ en (μ q') := by
        rw [hsq, hsq]
        have : δ ^ 2 / (1 + en q') ≤ δ ^ 2 / (1 + en q) :=
          div_le_div_of_nonneg_left (sq_nonneg _) (h1en q) (by linarith)
        linarith
      have h5 : en (μ q) = en (μ q') := le_antisymm h4 (le_trans h2 h3)
      have h6 : en q = en q' := by
        rw [hsq, hsq] at h5
        have h7 : δ ^ 2 / (1 + en q) = δ ^ 2 / (1 + en q') := by linarith
        rw [div_eq_div_iff (h1en q).ne' (h1en q').ne'] at h7
        have h8 := mul_left_cancel₀ (pow_pos hδ 2).ne' h7
        linarith
      rw [h6, sub_self, h0] at h1
      have h7 := congrArg κ h1
      rw [hPB _ (hμB q), hPB _ (hμB q'), hσv, hσv] at h7
      have h8 : μ q = μ q' := congrArg Prod.fst h7
      rw [← hνμ q, ← hνμ q', h8]
    intro q q' h
    rcases le_total (en q) (en q') with hle | hle
    · exact key q q' hle h
    · exact (key q' q hle h.symm).symm
  have hlocal : ∀ y, en y < δ ^ 2 → Tendsto (fun t => F t (P y)) atTop (𝓝 (φ 0)) := by
    intro y hy
    have h2 : Tendsto (fun t => σ ((κ (F t (P y))).1)) atTop (𝓝 0) := by
      have := (hσ.continuous.tendsto 0).comp (htend y hy)
      rwa [hσ0] at this
    have h3 : Tendsto (fun t => φ (σ ((κ (F t (P y))).1))) atTop (𝓝 (φ 0)) :=
      ((hφat 0 hU0).continuousAt.tendsto).comp h2
    refine h3.congr' ?_
    filter_upwards [eventually_ge_atTop 0] with t ht
    rw [← hPv]
    exact ((hflow y hy t ht).1).symm
  have hrange : Set.range ι = {x | Tendsto (fun t => F t x) atTop (𝓝 (φ 0))} := by
    refine Set.Subset.antisymm ?_ ?_
    · rintro _ ⟨q, rfl⟩
      have := (hlocal (μ q) (hμB q)).comp
        (tendsto_atTop_add_const_right atTop (-(en q)) tendsto_id)
      refine this.congr fun t => ?_
      show F (t + -(en q)) (P (μ q)) = F t (ι q)
      rw [hιF, sub_eq_add_neg]
    · intro x hx
      have hpO : φ 0 ∈ O := hφO hU0
      have h1 : ∀ᶠ t in atTop, F t x ∈ O := Tendsto.eventually hx (hO.mem_nhds hpO)
      have h2 : Tendsto (fun t => κ (F t x)) atTop (𝓝 0) := by
        have := ((hκat _ hpO).continuousAt.tendsto).comp hx
        rwa [hκφ 0 hU0] at this
      have a1 : ∀ᶠ t in atTop, ‖κ (F t x)‖ < ε := by
        have := h2.norm
        rw [norm_zero] at this
        exact this (gt_mem_nhds hε)
      have a2 : ∀ᶠ t in atTop, en (κ (F t x)).1 < δ ^ 2 := by
        have hc1 : Continuous fun z : Ph k m => en z.1 := contDiff_en.continuous.comp continuous_fst
        have := (hc1.tendsto 0).comp h2
        have e0 : en (0 : Ph k m).1 = 0 := en_zero
        rw [e0] at this
        exact this (gt_mem_nhds (pow_pos hδ 2))
      obtain ⟨T, hT⟩ := eventually_atTop.mp (h1.and (a1.and a2))
      have hmemI : T ∈ I x := by
        have hγ : ∀ t ∈ Ici (0 : ℝ), HasDerivWithinAt (fun t => κ (F (T + t) x))
            (W (κ (F (T + t) x))) (Ici 0) t := by
          intro t ht
          have hmem := (hT (T + t) (le_add_of_nonneg_right ht)).1
          exact (HasDerivAt.comp_const_add T t (hκF x (T + t) hmem)).hasDerivWithinAt
        have h5 := (hchar (fun t => κ (F (T + t) x)) hγ
          (fun t ht => (hT (T + t) (le_add_of_nonneg_right ht)).2.1)).2
        simp only [add_zero] at h5
        refine (hImem x T).mpr ⟨(κ (F T x)).1, (hT T le_rfl).2.2, ?_⟩
        have e : κ (F T x) = σ ((κ (F T x)).1) := by
          rw [hσv]
          exact Prod.ext rfl h5
        rw [hPv, ← e, hφκ _ (hT T le_rfl).1]
      have hη : ∀ s ∈ I x, en (κ (F s x)).1 < δ ^ 2 ∧ F s x = P ((κ (F s x)).1) := by
        intro s hs
        obtain ⟨y, hy, e⟩ := (hImem x s).mp hs
        have : (κ (F s x)).1 = y := by rw [e, hPB y hy, hσv]
        rw [this]
        exact ⟨hy, e⟩
      have hηc : ContinuousOn (fun s => (κ (F s x)).1) (I x) := by
        intro s hs
        have hmem : F s x ∈ O := by
          rw [(hη s hs).2]
          exact hPO _ (hη s hs).1
        have h3 : ContinuousAt (fun s => κ (F s x)) s :=
          ContinuousAt.comp (g := κ) (hκat _ hmem).continuousAt (hFcurve x).continuousAt
        exact (continuous_fst.continuousAt.comp h3).continuousWithinAt
      have hstart : ∃ s1 ∈ I x, 0 ≤ s1 ∧ δ ^ 2 - δ ^ 2 / (1 + s1) ≤ en (κ (F s1 x)).1 := by
        by_cases h00 : (0 : ℝ) ∈ I x
        · refine ⟨0, h00, le_rfl, ?_⟩
          rw [add_zero, div_one, sub_self]
          exact en_nonneg _
        have hpos : ∀ s ∈ I x, 0 < s := fun s hs => by
          by_contra h
          push_neg at h
          exact h00 (hup x s 0 hs h)
        by_contra hcon
        push_neg at hcon
        have hbd : BddBelow (I x) := ⟨0, fun s hs => (hpos s hs).le⟩
        have hne : (I x).Nonempty := ⟨T, hmemI⟩
        obtain ⟨s0, hs0⟩ : ∃ s0, s0 = sInf (I x) := ⟨_, rfl⟩
        have hs00 : 0 ≤ s0 := by
          rw [hs0]
          exact le_csInf hne fun s hs => (hpos s hs).le
        have hs0I : s0 ∉ I x := by
          intro hmem
          obtain ⟨e, he, hsub⟩ := Metric.isOpen_iff.mp (hIopen x) s0 hmem
          have : s0 - e / 2 ∈ I x := hsub (by
            rw [Metric.mem_ball, Real.dist_eq]
            have : s0 - e / 2 - s0 = -(e / 2) := by ring
            rw [this, abs_neg, abs_of_pos (by linarith : (0 : ℝ) < e / 2)]
            linarith)
          have h2 := csInf_le hbd this
          rw [← hs0] at h2
          linarith
        have hn : ∀ n : ℕ, s0 + 1 / ((n : ℝ) + 1) ∈ I x := by
          intro n
          have hp : (0 : ℝ) < 1 / ((n : ℝ) + 1) := by positivity
          obtain ⟨s, hs, hlt⟩ := exists_lt_of_csInf_lt hne
            (show sInf (I x) < s0 + 1 / ((n : ℝ) + 1) by rw [← hs0]; linarith)
          exact hup x s _ hs hlt.le
        obtain ⟨q, hq⟩ : ∃ q, q = δ ^ 2 - δ ^ 2 / (1 + (s0 + 1)) := ⟨_, rfl⟩
        have hqδ : q < δ ^ 2 := by
          have : 0 < δ ^ 2 / (1 + (s0 + 1)) := div_pos (pow_pos hδ 2) (by linarith)
          rw [hq]
          linarith
        have hmemK : ∀ n : ℕ, (κ (F (s0 + 1 / ((n : ℝ) + 1)) x)).1 ∈
            {y : Fin k → ℝ | en y ≤ q} := by
          intro n
          have h1 : 1 / ((n : ℝ) + 1) ≤ 1 := by
            rw [div_le_one (by positivity)]
            linarith [Nat.cast_nonneg (α := ℝ) n]
          have hp : (0 : ℝ) < 1 / ((n : ℝ) + 1) := by positivity
          have h2 := hcon _ (hn n) (by linarith)
          refine le_trans h2.le ?_
          rw [hq]
          have : δ ^ 2 / (1 + (s0 + 1)) ≤ δ ^ 2 / (1 + (s0 + 1 / ((n : ℝ) + 1))) :=
            div_le_div_of_nonneg_left (sq_nonneg _) (by linarith) (by linarith)
          linarith
        have hK : IsCompact {y : Fin k → ℝ | en y ≤ q} := by
          refine Metric.isCompact_of_isClosed_isBounded
            (isClosed_le contDiff_en.continuous continuous_const) ?_
          refine (Metric.isBounded_closedBall (x := (0 : Fin k → ℝ)) (r := δ)).subset
            fun y hy => ?_
          rw [mem_closedBall_zero_iff]
          refine le_of_pow_le_pow_left₀ two_ne_zero hδ.le
            (le_trans (norm_sq_le_en y) (le_of_lt (lt_of_le_of_lt hy hqδ)))
        obtain ⟨ys, hys, ψ, hψ, hlim⟩ := hK.tendsto_subseq hmemK
        have hysB : en ys < δ ^ 2 := lt_of_le_of_lt hys hqδ
        have hsn : Tendsto (fun n => s0 + 1 / ((ψ n : ℝ) + 1)) atTop (𝓝 s0) := by
          have := (tendsto_one_div_add_atTop_nhds_zero_nat).comp hψ.tendsto_atTop
          simpa using this.const_add s0
        have h1 : Tendsto (fun n => F (s0 + 1 / ((ψ n : ℝ) + 1)) x) atTop (𝓝 (F s0 x)) :=
          ((hFcurve x).tendsto s0).comp hsn
        have h2 : Tendsto (fun n => F (s0 + 1 / ((ψ n : ℝ) + 1)) x) atTop (𝓝 (P ys)) := by
          refine (((hPd ys hysB).continuousAt.tendsto).comp hlim).congr fun n => ?_
          exact ((hη _ (hn (ψ n))).2).symm
        exact hs0I ((hImem x s0).mpr ⟨ys, hysB, tendsto_nhds_unique h1 h2⟩)
      obtain ⟨s1, hs1, hs10, hge⟩ := hstart
      have hlarge : ∃ s2, s1 ≤ s2 ∧ en (κ (F s2 x)).1 ≤ δ ^ 2 - δ ^ 2 / (1 + s2) := by
        have h3 : ∀ᶠ s in atTop, en (κ (F s x)).1 < δ ^ 2 / 2 := by
          have hc1 : Continuous fun z : Ph k m => en z.1 :=
            contDiff_en.continuous.comp continuous_fst
          have := (hc1.tendsto 0).comp h2
          have e0 : en (0 : Ph k m).1 = 0 := en_zero
          rw [e0] at this
          exact this (gt_mem_nhds (by have := pow_pos hδ 2; linarith))
        obtain ⟨s2, hs2, hs2'⟩ := (h3.and (eventually_ge_atTop (max s1 1))).exists
        refine ⟨s2, le_trans (le_max_left _ _) hs2', ?_⟩
        have : δ ^ 2 / (1 + s2) ≤ δ ^ 2 / 2 :=
          div_le_div_of_nonneg_left (sq_nonneg _) (by norm_num)
            (by linarith [le_trans (le_max_right s1 1) hs2'])
        linarith
      obtain ⟨s2, hs12, hle⟩ := hlarge
      have hG : ContinuousOn (fun s => en (κ (F s x)).1 - (δ ^ 2 - δ ^ 2 / (1 + s)))
          (Icc s1 s2) := by
        refine (contDiff_en.continuous.comp_continuousOn
          (hηc.mono fun s hs => hup x s1 s hs1 hs.1)).sub ?_
        refine continuousOn_const.sub (continuousOn_const.div
          (continuousOn_const.add continuousOn_id) fun s hs => ?_)
        have h1 := hs.1
        have h2 : (0 : ℝ) < 1 + s := by linarith
        exact h2.ne'
      have h0m : (0 : ℝ) ∈ Icc (en (κ (F s2 x)).1 - (δ ^ 2 - δ ^ 2 / (1 + s2)))
          (en (κ (F s1 x)).1 - (δ ^ 2 - δ ^ 2 / (1 + s1))) := ⟨by linarith, by linarith⟩
      obtain ⟨s, hs, hzero⟩ := intermediate_value_Icc' hs12 hG h0m
      have hsI : s ∈ I x := hup x s1 s hs1 hs.1
      have hs0' : 0 ≤ s := hs10.trans hs.1
      obtain ⟨hηB, hFs⟩ := hη s hsI
      have heq : en (κ (F s x)).1 = δ ^ 2 - δ ^ 2 / (1 + s) := by
        have : en (κ (F s x)).1 - (δ ^ 2 - δ ^ 2 / (1 + s)) = 0 := hzero
        linarith
      obtain ⟨hμ1, hν1⟩ := hμν _ hηB
      have henq : en (ν (κ (F s x)).1) = s := by
        rw [hν1, heq]
        have h1s : (1 : ℝ) + s ≠ 0 := by linarith
        have hδ0 : δ ≠ 0 := hδ.ne'
        have e : δ ^ 2 - (δ ^ 2 - δ ^ 2 / (1 + s)) = δ ^ 2 / (1 + s) := by ring
        rw [e]
        field_simp
        ring
      refine ⟨ν (κ (F s x)).1, ?_⟩
      rw [hιv, henq, hμ1, ← hFs, ← hgrp, neg_add_cancel, h0]
  -- the derivative of the parametrization
  have hH : ∀ (t : ℝ) (z : X) (τ : ℝ) (v : E),
      mfderiv (𝓘(ℝ, ℝ).prod 𝓘(ℝ, E)) 𝓘(ℝ, E) (fun p : ℝ × X => F p.1 p.2) (t, z) (τ, v) =
        τ • (show E from V (F t z)) +
          (show E from mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) (F t) z v) := by
    intro t z τ v
    have hHd : MDifferentiableAt (𝓘(ℝ, ℝ).prod 𝓘(ℝ, E)) 𝓘(ℝ, E)
        (fun p : ℝ × X => F p.1 p.2) (t, z) := (hF (t, z)).mdifferentiableAt hd1
    have h1 : mfderiv (𝓘(ℝ, ℝ).prod 𝓘(ℝ, E)) 𝓘(ℝ, E) (fun p : ℝ × X => F p.1 p.2) (t, z)
        (τ, (0 : E)) = τ • (show E from V (F t z)) := by
      have hi : MDifferentiableAt 𝓘(ℝ, ℝ) (𝓘(ℝ, ℝ).prod 𝓘(ℝ, E)) (fun s : ℝ => (s, z)) t :=
        mdifferentiableAt_id.prod_mk mdifferentiableAt_const
      have h := mfderiv_comp (I := 𝓘(ℝ, ℝ)) t (g := fun p : ℝ × X => F p.1 p.2)
        (f := fun s : ℝ => (s, z)) hHd hi
      rw [mfderiv_prod_left] at h
      have e : mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, E) ((fun p : ℝ × X => F p.1 p.2) ∘ fun s => (s, z)) t =
          (1 : ℝ →L[ℝ] ℝ).smulRight (V (F t z)) := (hFV z t).mfderiv
      rw [e] at h
      exact (DFunLike.congr_fun h τ).symm
    have h2 : mfderiv (𝓘(ℝ, ℝ).prod 𝓘(ℝ, E)) 𝓘(ℝ, E) (fun p : ℝ × X => F p.1 p.2) (t, z)
        ((0 : ℝ), v) = mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) (F t) z v := by
      have hi : MDifferentiableAt 𝓘(ℝ, E) (𝓘(ℝ, ℝ).prod 𝓘(ℝ, E)) (fun y : X => (t, y)) z :=
        mdifferentiableAt_const.prod_mk mdifferentiableAt_id
      have h := mfderiv_comp (I := 𝓘(ℝ, E)) z (g := fun p : ℝ × X => F p.1 p.2)
        (f := fun y : X => (t, y)) hHd hi
      rw [mfderiv_prod_right] at h
      exact (DFunLike.congr_fun h v).symm
    have h3 := map_add (mfderiv (𝓘(ℝ, ℝ).prod 𝓘(ℝ, E)) 𝓘(ℝ, E)
      (fun p : ℝ × X => F p.1 p.2) (t, z)) (τ, (0 : E)) ((0 : ℝ), v)
    have e : ((τ, (0 : E)) + ((0 : ℝ), v) : ℝ × E) = (τ, v) := by simp
    exact (congrArg _ e.symm).trans (h3.trans (congrArg₂ (· + ·) h1 h2))
  obtain ⟨M, hMdef⟩ : ∃ M : (Fin k → ℝ) → ((Fin k → ℝ) →L[ℝ] (Fin k → ℝ)),
      M = fun q => fderiv ℝ μ q - (fderiv ℝ en q).smulRight (w (μ q)) := ⟨_, rfl⟩
  have hMv : ∀ q u, M q u = fderiv ℝ μ q u - fderiv ℝ en q u • w (μ q) := fun q u => by
    rw [hMdef]
    rfl
  have hdι : ∀ q (u : Fin k → ℝ), mfderiv 𝓘(ℝ, Fin k → ℝ) 𝓘(ℝ, E) ι q u =
      mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) (F (-(en q))) (P (μ q))
        (mfderiv 𝓘(ℝ, Fin k → ℝ) 𝓘(ℝ, E) P (μ q) (M q u)) := by
    intro q u
    have hPμd : HasMFDerivAt 𝓘(ℝ, Fin k → ℝ) 𝓘(ℝ, E) (P ∘ μ) q
        ((mfderiv 𝓘(ℝ, Fin k → ℝ) 𝓘(ℝ, E) P (μ q)).comp (fderiv ℝ μ q)) :=
      HasMFDerivAt.comp q (hPd _ (hμB q)).mdifferentiableAt.hasMFDerivAt
        (hμd q).hasFDerivAt.hasMFDerivAt
    have hm1 : MDifferentiableAt 𝓘(ℝ, Fin k → ℝ) 𝓘(ℝ, ℝ) (fun q => -(en q)) q :=
      ((hSd q).neg).mdifferentiableAt
    have hm2 : MDifferentiableAt 𝓘(ℝ, Fin k → ℝ) 𝓘(ℝ, E) (P ∘ μ) q := hPμd.mdifferentiableAt
    have hHd : MDifferentiableAt (𝓘(ℝ, ℝ).prod 𝓘(ℝ, E)) 𝓘(ℝ, E)
        (fun p : ℝ × X => F p.1 p.2) (-(en q), (P ∘ μ) q) := (hF _).mdifferentiableAt hd1
    have hcom := HasMFDerivAt.comp (g := fun p : ℝ × X => F p.1 p.2)
      (f := fun q => (-(en q), (P ∘ μ) q)) q hHd.hasMFDerivAt (hm1.prod_mk hm2).hasMFDerivAt
    have e : ((fun p : ℝ × X => F p.1 p.2) ∘ fun q => (-(en q), (P ∘ μ) q)) = ι := by
      rw [hιdef]
      rfl
    rw [e] at hcom
    have e1 : (show ℝ from mfderiv 𝓘(ℝ, Fin k → ℝ) 𝓘(ℝ, ℝ) (fun q => -(en q)) q u) =
        -(fderiv ℝ en q u) := by
      rw [mfderiv_eq_fderiv, fderiv_neg]
      rfl
    have e2 : (show E from mfderiv 𝓘(ℝ, Fin k → ℝ) 𝓘(ℝ, E) (P ∘ μ) q u) =
        mfderiv 𝓘(ℝ, Fin k → ℝ) 𝓘(ℝ, E) P (μ q) (fderiv ℝ μ q u) := by
      rw [hPμd.mfderiv]
      rfl
    have e3 : (show ℝ × E from mfderiv 𝓘(ℝ, Fin k → ℝ) (𝓘(ℝ, ℝ).prod 𝓘(ℝ, E))
          (fun q => (-(en q), (P ∘ μ) q)) q u) =
        (-(fderiv ℝ en q u),
          (show E from mfderiv 𝓘(ℝ, Fin k → ℝ) 𝓘(ℝ, E) P (μ q) (fderiv ℝ μ q u))) := by
      rw [hm1.mfderiv_prod hm2]
      exact Prod.ext e1 e2
    rw [hcom.mfderiv]
    change mfderiv (𝓘(ℝ, ℝ).prod 𝓘(ℝ, E)) 𝓘(ℝ, E) (fun p : ℝ × X => F p.1 p.2)
      (-(en q), P (μ q)) (show ℝ × E from mfderiv 𝓘(ℝ, Fin k → ℝ) (𝓘(ℝ, ℝ).prod 𝓘(ℝ, E))
        (fun q => (-(en q), (P ∘ μ) q)) q u) = _
    rw [e3]
    have h1 := hH (-(en q)) (P (μ q)) (-(fderiv ℝ en q u))
      (mfderiv 𝓘(ℝ, Fin k → ℝ) 𝓘(ℝ, E) P (μ q) (fderiv ℝ μ q u))
    refine h1.trans ?_
    have h2 : (show E from V (F (-(en q)) (P (μ q)))) =
        mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) (F (-(en q))) (P (μ q))
          (mfderiv 𝓘(ℝ, Fin k → ℝ) 𝓘(ℝ, E) P (μ q) (w (μ q))) := by
      rw [hPV _ (hμB q), hVinv]
    rw [h2, hMv]
    refine Eq.symm ?_
    change (show E →L[ℝ] E from mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) (F (-(en q))) (P (μ q)))
        ((show (Fin k → ℝ) →L[ℝ] E from mfderiv 𝓘(ℝ, Fin k → ℝ) 𝓘(ℝ, E) P (μ q))
          (fderiv ℝ μ q u - fderiv ℝ en q u • w (μ q))) =
      (-(fderiv ℝ en q u)) •
        (show E →L[ℝ] E from mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) (F (-(en q))) (P (μ q)))
          ((show (Fin k → ℝ) →L[ℝ] E from mfderiv 𝓘(ℝ, Fin k → ℝ) 𝓘(ℝ, E) P (μ q)) (w (μ q))) +
      (show E →L[ℝ] E from mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) (F (-(en q))) (P (μ q)))
        ((show (Fin k → ℝ) →L[ℝ] E from mfderiv 𝓘(ℝ, Fin k → ℝ) 𝓘(ℝ, E) P (μ q))
          (fderiv ℝ μ q u))
    rw [map_sub, map_sub, map_smul, map_smul, neg_smul, sub_eq_neg_add]
  have hMinj : ∀ q, Function.Injective (M q) := by
    intro q
    rw [injective_iff_map_eq_zero]
    intro u hu
    have hμu : fderiv ℝ μ q u = fderiv ℝ en q u • w (μ q) := by
      rw [hMv] at hu
      exact sub_eq_zero.mp hu
    have hline : HasDerivAt (fun τ : ℝ => q + τ • u) u 0 := by
      simpa using ((hasDerivAt_id (0 : ℝ)).smul_const u).const_add q
    have hg : HasDerivAt (fun τ : ℝ => μ (q + τ • u)) (fderiv ℝ μ q u) 0 := by
      have h' : HasFDerivAt μ (fderiv ℝ μ q) ((fun τ : ℝ => q + τ • u) 0) := by
        simpa using (hμd q).hasFDerivAt
      exact HasFDerivAt.comp_hasDerivAt (l := μ) (f := fun τ : ℝ => q + τ • u) 0 h' hline
    have hs : HasDerivAt (fun τ : ℝ => en (q + τ • u)) (fderiv ℝ en q u) 0 := by
      have h' : HasFDerivAt (en : (Fin k → ℝ) → ℝ) (fderiv ℝ en q)
          ((fun τ : ℝ => q + τ • u) 0) := by
        simpa using (hSd q).hasFDerivAt
      exact HasFDerivAt.comp_hasDerivAt (l := (en : (Fin k → ℝ) → ℝ))
        (f := fun τ : ℝ => q + τ • u) 0 h' hline
    have h1 : HasDerivAt (fun τ : ℝ => en (μ (q + τ • u)))
        (2 * ∑ i, μ q i * fderiv ℝ μ q u i) 0 := by
      have := (hasDerivWithinAt_en (hg.hasDerivWithinAt (s := univ))).hasDerivAt univ_mem
      simpa using this
    have h2 : HasDerivAt (fun τ : ℝ => en (μ (q + τ • u)))
        (δ ^ 2 * fderiv ℝ en q u / (1 + en q) ^ 2) 0 := by
      have e : (fun τ : ℝ => en (μ (q + τ • u))) =
          fun τ => δ ^ 2 - δ ^ 2 / (1 + en (q + τ • u)) := funext fun τ => hsq _
      rw [e]
      have hpos : (1 : ℝ) + en (q + (0 : ℝ) • u) ≠ 0 := (h1en _).ne'
      have := ((hasDerivAt_const (0 : ℝ) (δ ^ 2)).div (hs.const_add 1) hpos).const_sub (δ ^ 2)
      refine this.congr_deriv ?_
      simp only [zero_smul, add_zero]
      ring
    have h3 := h1.unique h2
    have h4 : ∑ i, μ q i * fderiv ℝ μ q u i =
        fderiv ℝ en q u * ∑ i, μ q i * w (μ q) i := by
      rw [hμu, Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      simp only [Pi.smul_apply, smul_eq_mul]
      ring
    rw [h4] at h3
    have h5 : ∑ i, μ q i * w (μ q) i ≤ 0 := by
      refine le_trans (hP _ (hμB q)).2.2.1 ?_
      have := mul_nonneg (by linarith : 0 ≤ c / 2) (en_nonneg (μ q))
      linarith [neg_mul (c / 2) (en (μ q))]
    have hdS : fderiv ℝ en q u = 0 := by
      by_contra hne
      have hpos : 0 < δ ^ 2 / (1 + en q) ^ 2 := div_pos (pow_pos hδ 2) (pow_pos (h1en q) 2)
      have h6 : fderiv ℝ en q u * (δ ^ 2 / (1 + en q) ^ 2) =
          fderiv ℝ en q u * (2 * ∑ i, μ q i * w (μ q) i) := by
        have e : fderiv ℝ en q u * (δ ^ 2 / (1 + en q) ^ 2) =
            δ ^ 2 * fderiv ℝ en q u / (1 + en q) ^ 2 := by ring
        rw [e, ← h3]
        ring
      have h7 := mul_left_cancel₀ hne h6
      linarith
    have hμ0 : fderiv ℝ μ q u = 0 := by rw [hμu, hdS, zero_smul]
    have hνd : DifferentiableAt ℝ ν (μ q) := by
      have hpos : 0 < δ ^ 2 - en (μ q) := by linarith [hμB q]
      rw [hνdef]
      exact ((((hSd _).const_sub (δ ^ 2)).sqrt hpos.ne').inv
        (Real.sqrt_pos.mpr hpos).ne').smul differentiableAt_id
    have h7 : (fderiv ℝ ν (μ q)).comp (fderiv ℝ μ q) = ContinuousLinearMap.id ℝ _ := by
      rw [← fderiv_comp q hνd (hμd q), show ν ∘ μ = id from funext hνμ, fderiv_id]
    have h8 := DFunLike.congr_fun h7 u
    rw [ContinuousLinearMap.comp_apply, hμ0, map_zero] at h8
    exact h8.symm
  have hMsurj : ∀ q, Function.Surjective (M q) := fun q =>
    LinearMap.injective_iff_surjective.mp
      (show Function.Injective (M q : (Fin k → ℝ) →ₗ[ℝ] (Fin k → ℝ)) from hMinj q)
  have hFinj : ∀ τ z, Function.Injective (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) (F τ) z) := by
    intro τ z u u' huu
    have e : ∀ u : E, mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) (F (-τ)) (F τ z)
        (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) (F τ) z u) = u := fun u => by
      rw [hcomp, neg_add_cancel, hid]
    have := congrArg (fun v => mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) (F (-τ)) (F τ z) v) huu
    exact (e u).symm.trans (this.trans (e u'))
  have hrangeD : ∀ q, Set.range (mfderiv 𝓘(ℝ, Fin k → ℝ) 𝓘(ℝ, E) ι q) =
      Set.range (fun u : Fin k → ℝ => mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) (F (-(en q))) (P (μ q))
        (mfderiv 𝓘(ℝ, Fin k → ℝ) 𝓘(ℝ, E) P (μ q) u)) := by
    intro q
    refine Set.Subset.antisymm ?_ ?_
    · rintro _ ⟨u, rfl⟩
      exact ⟨M q u, (hdι q u).symm⟩
    · rintro _ ⟨u, rfl⟩
      obtain ⟨u', hu'⟩ := hMsurj q u
      refine ⟨u', (hdι q u').trans ?_⟩
      rw [hu']
  -- variational equations
  have hvar : ∀ (n : Type) [NormedAddCommGroup n] [NormedSpace ℝ n] (Φ0 : n → X) (V0 : Set n),
      IsOpen V0 → ContMDiffOn 𝓘(ℝ, n) 𝓘(ℝ, E) ∞ Φ0 V0 → ∀ e ∈ V0, ∀ t,
      F t (Φ0 e) ∈ O → ∀ u : n,
      HasDerivAt (fun t => fderiv ℝ (fun e' => κ (F t (Φ0 e'))) e u)
        (fderiv ℝ W (κ (F t (Φ0 e))) (fderiv ℝ (fun e' => κ (F t (Φ0 e'))) e u)) t ∧
      mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) (F t) (Φ0 e) (mfderiv 𝓘(ℝ, n) 𝓘(ℝ, E) Φ0 e u) =
        mfderiv 𝓘(ℝ, Ph k m) 𝓘(ℝ, E) φ (κ (F t (Φ0 e)))
          (fderiv ℝ (fun e' => κ (F t (Φ0 e'))) e u) := by
    intro n _ _ Φ0 V0 hV0 hΦ0 e he t ht u
    have hΨ : ContMDiffOn 𝓘(ℝ, ℝ × n) 𝓘(ℝ, E) ∞ (fun q : ℝ × n => F q.1 (Φ0 q.2))
        (univ ×ˢ V0) := by
      have h1 : ContMDiffOn 𝓘(ℝ, ℝ × n) (𝓘(ℝ, ℝ).prod 𝓘(ℝ, E)) ∞
          (fun q : ℝ × n => (q.1, Φ0 q.2)) (univ ×ˢ V0) :=
        (contDiff_fst.contMDiff.contMDiffOn).prod_mk
          (hΦ0.comp (contDiff_snd.contMDiff.contMDiffOn) fun q hq => hq.2)
      exact hF.comp_contMDiffOn h1
    obtain ⟨T, hTdef⟩ : ∃ T : Set (ℝ × n),
        T = (univ ×ˢ V0) ∩ (fun q : ℝ × n => F q.1 (Φ0 q.2)) ⁻¹' O := ⟨_, rfl⟩
    have hTmem : ∀ q : ℝ × n, q ∈ T ↔ q.2 ∈ V0 ∧ F q.1 (Φ0 q.2) ∈ O := fun q => by
      rw [hTdef]
      constructor
      · intro h
        exact ⟨h.1.2, h.2⟩
      · intro h
        exact ⟨⟨trivial, h.1⟩, h.2⟩
    have hT : IsOpen T := by
      rw [hTdef]
      exact hΨ.continuousOn.isOpen_inter_preimage (isOpen_univ.prod hV0) hO
    have hΘ : ContDiffOn ℝ ∞ (fun q : ℝ × n => κ (F q.1 (Φ0 q.2))) T := by
      refine contMDiffOn_iff_contDiffOn.mp (hκ.comp (hΨ.mono ?_) fun q hq => ((hTmem q).mp hq).2)
      intro q hq
      exact ⟨trivial, ((hTmem q).mp hq).1⟩
    have hode : ∀ q ∈ T, fderiv ℝ (fun q : ℝ × n => κ (F q.1 (Φ0 q.2))) q (1, 0) =
        W (κ (F q.1 (Φ0 q.2))) := by
      intro q hq
      have hd : HasFDerivAt (fun q : ℝ × n => κ (F q.1 (Φ0 q.2)))
          (fderiv ℝ (fun q : ℝ × n => κ (F q.1 (Φ0 q.2))) q) q :=
        ((hΘ.contDiffAt (hT.mem_nhds hq)).differentiableAt hd1).hasFDerivAt
      have hline : HasDerivAt (fun s : ℝ => (s, q.2)) ((1 : ℝ), (0 : n)) q.1 :=
        (hasDerivAt_id q.1).prod (hasDerivAt_const q.1 q.2)
      have h1 : HasDerivAt (fun s => κ (F s (Φ0 q.2)))
          (fderiv ℝ (fun q : ℝ × n => κ (F q.1 (Φ0 q.2))) q (1, 0)) q.1 := by
        have hd' : HasFDerivAt (fun q : ℝ × n => κ (F q.1 (Φ0 q.2)))
            (fderiv ℝ (fun q : ℝ × n => κ (F q.1 (Φ0 q.2))) q)
            ((fun s : ℝ => (s, q.2)) q.1) := hd
        exact hd'.comp_hasDerivAt q.1 hline
      exact h1.unique (hκF (Φ0 q.2) q.1 ((hTmem q).mp hq).2)
    have hmem : (t, e) ∈ T := (hTmem _).mpr ⟨he, ht⟩
    have hfd : ∀ t', (t', e) ∈ T → fderiv ℝ (fun e' => κ (F t' (Φ0 e'))) e u =
        fderiv ℝ (fun q : ℝ × n => κ (F q.1 (Φ0 q.2))) (t', e) (0, u) := by
      intro t' h
      have hd := ((hΘ.contDiffAt (hT.mem_nhds h)).differentiableAt hd1).hasFDerivAt
      have hline : HasFDerivAt (fun e' : n => (t', e')) (ContinuousLinearMap.inr ℝ ℝ n) e :=
        (hasFDerivAt_const t' e).prod (hasFDerivAt_id e)
      have h1 : HasFDerivAt (fun e' => κ (F t' (Φ0 e')))
          ((fderiv ℝ (fun q : ℝ × n => κ (F q.1 (Φ0 q.2))) (t', e)).comp
            (ContinuousLinearMap.inr ℝ ℝ n)) e :=
        HasFDerivAt.comp (g := fun q : ℝ × n => κ (F q.1 (Φ0 q.2)))
          (f := fun e' : n => (t', e')) e hd hline
      rw [h1.fderiv]
      rfl
    constructor
    · have h1 := mixed_partials (fun q : ℝ × n => κ (F q.1 (Φ0 q.2))) T hT hΘ W hW hode t e hmem u
      rw [← hfd t hmem] at h1
      refine h1.congr_of_eventuallyEq ?_
      have h2 : ∀ᶠ t' in 𝓝 t, (t', e) ∈ T :=
        (continuous_id.prod_mk continuous_const).continuousAt.preimage_mem_nhds
          (hT.mem_nhds hmem)
      filter_upwards [h2] with t' ht' using hfd t' ht'
    · have h2 : ∀ᶠ e' in 𝓝 e, (t, e') ∈ T :=
        (continuous_const.prod_mk continuous_id).continuousAt.preimage_mem_nhds
          (hT.mem_nhds hmem)
      have heq : (F t ∘ Φ0) =ᶠ[𝓝 e] (φ ∘ fun e' => κ (F t (Φ0 e'))) :=
        Filter.Eventually.mono h2 fun e' h => (hφκ _ ((hTmem _).mp h).2).symm
      have hline : ContDiffAt ℝ ∞ (fun e' : n => (t, e')) e :=
        contDiffAt_const.prod contDiffAt_id
      have hΘe : DifferentiableAt ℝ (fun e' => κ (F t (Φ0 e'))) e :=
        (ContDiffAt.comp (g := fun q : ℝ × n => κ (F q.1 (Φ0 q.2))) (f := fun e' : n => (t, e')) e
          (hΘ.contDiffAt (hT.mem_nhds hmem)) hline).differentiableAt hd1
      have hΦ0d : MDifferentiableAt 𝓘(ℝ, n) 𝓘(ℝ, E) Φ0 e :=
        (hΦ0.contMDiffAt (hV0.mem_nhds he)).mdifferentiableAt hd1
      have h3 := mfderiv_comp e (hFd t (Φ0 e)) hΦ0d
      have h4 := mfderiv_comp (I' := 𝓘(ℝ, Ph k m)) e (g := φ)
        (f := fun e' => κ (F t (Φ0 e'))) (hφat _ (hκU ht)) hΘe.mdifferentiableAt
      rw [heq.mfderiv_eq, h4, mfderiv_eq_fderiv] at h3
      exact (DFunLike.congr_fun h3 u).symm
  -- the linearised flow along a local trajectory
  have hdecay : ∀ q : Fin k → ℝ, ∀ v : E,
      v ∈ Set.range (fun u : Fin k → ℝ => mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) (F (-(en q))) (P (μ q))
        (mfderiv 𝓘(ℝ, Fin k → ℝ) 𝓘(ℝ, E) P (μ q) u)) ↔
      Tendsto (fun t => Q (F t (ι q)) (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) (F t) (ι q) v)) atTop (𝓝 0) := by
    intro q
    obtain ⟨y, hydef⟩ : ∃ y, y = μ q := ⟨_, rfl⟩
    obtain ⟨s, hsdef⟩ : ∃ s, s = en q := ⟨_, rfl⟩
    have hy : en y < δ ^ 2 := by
      rw [hydef]
      exact hμB q
    have hs0 : 0 ≤ s := by
      rw [hsdef]
      exact en_nonneg q
    have hιq : ι q = F (-s) (P y) := by rw [hιv, hydef, hsdef]
    rw [← hydef, ← hsdef]
    obtain ⟨η, hηdef⟩ : ∃ η : ℝ → (Fin k → ℝ), η = fun t => (κ (F t (P y))).1 := ⟨_, rfl⟩
    have hηv : ∀ t, η t = (κ (F t (P y))).1 := fun t => by rw [hηdef]
    have hηB : ∀ t, 0 ≤ t → en (η t) < δ ^ 2 := fun t ht => by
      rw [hηv]
      exact (hflow y hy t ht).2.2
    have hFP : ∀ t, 0 ≤ t → F t (P y) = P (η t) := fun t ht => by
      rw [hηv]
      exact (hflow y hy t ht).1
    have hFO : ∀ t, 0 ≤ t → F t (P y) ∈ O := fun t ht => by
      rw [hFP t ht]
      exact hPO _ (hηB t ht)
    have hκP : ∀ t, 0 ≤ t → κ (F t (P y)) = σ (η t) := fun t ht => by
      conv_lhs => rw [hFP t ht]
      exact hPB _ (hηB t ht)
    have hηlim : Tendsto η atTop (𝓝 0) := by
      rw [hηdef]
      exact htend y hy
    have hηc : ContinuousOn η (Ici 0) := by
      intro t ht
      have h3 : ContinuousAt (fun t => κ (F t (P y))) t :=
        ContinuousAt.comp (g := κ) (hκat _ (hFO t ht)).continuousAt (hFcurve _).continuousAt
      rw [hηdef]
      exact (continuous_fst.continuousAt.comp h3).continuousWithinAt
    obtain ⟨B, hBdef⟩ : ∃ B : ℝ → Ph k m →L[ℝ] Ph k m,
        B = fun t => fderiv ℝ W (σ (η (max t 0))) := ⟨_, rfl⟩
    have hDWc : Continuous (fderiv ℝ W) := hW.continuous_fderiv hd1
    have hBc : Continuous B := by
      rw [hBdef]
      refine hDWc.comp (hσ.continuous.comp ?_)
      exact hηc.comp_continuous (continuous_id.max continuous_const)
        fun t => mem_Ici.mpr (le_max_right _ _)
    have hBt : ∀ t, 0 ≤ t → B t = fderiv ℝ W (σ (η t)) := fun t ht => by
      rw [hBdef]
      simp only [max_eq_left ht]
    have hDWlim : Tendsto (fun t => fderiv ℝ W (σ (η t))) atTop (𝓝 Dl) := by
      have h1 : Tendsto (fun t => σ (η t)) atTop (𝓝 0) := by
        have := (hσ.continuous.tendsto 0).comp hηlim
        rwa [hσ0] at this
      rw [hDl]
      exact (hDWc.tendsto 0).comp h1
    have hBlim : ∀ z : Ph k m, Tendsto (fun t => B t z) atTop
        (𝓝 (fun i => -(a i) * z.1 i, fun j => b j * z.2 j)) := by
      intro z
      have h1 : Tendsto (fun t => fderiv ℝ W (σ (η t)) z) atTop (𝓝 (Dl z)) :=
        ((ContinuousLinearMap.apply ℝ (Ph k m) z).continuous.tendsto _).comp hDWlim
      rw [← hDlz]
      refine h1.congr' ?_
      filter_upwards [eventually_ge_atTop 0] with t ht
      rw [hBt t ht]
    obtain ⟨S, hSdim, hSmem⟩ := Dichotomy.proved k m a b ha hb B hBc hBlim
    have hmemS : ∀ Y : ℝ → Ph k m, (∀ t, 0 ≤ t → HasDerivAt Y (B t (Y t)) t) →
        Tendsto Y atTop (𝓝 0) → Y 0 ∈ S := by
      intro Y hY hYlim
      refine (hSmem _).mpr ⟨Dichotomy.sol B (Y 0), Dichotomy.sol_zero hBc _,
        Dichotomy.hasDerivAt_sol hBc _, ?_⟩
      refine hYlim.congr' ?_
      filter_upwards [eventually_ge_atTop 0] with T hT
      obtain ⟨K, hK0, hK⟩ := Dichotomy.bound_B hBc T
      have hlip : ∀ t ∈ Ico (0 : ℝ) T, LipschitzOnWith ⟨K, hK0⟩ (fun z => B t z) univ := by
        intro t ht
        refine ((B t).lipschitz.weaken ?_).lipschitzOnWith
        refine NNReal.coe_le_coe.mp ?_
        exact hK t (by rw [abs_of_nonneg ht.1]; exact ht.2.le)
      have := ODE_solution_unique_of_mem_Icc_right (v := fun t z => B t z) (s := fun _ => univ)
        (f := Y) (g := Dichotomy.sol B (Y 0)) (a := 0) (b := T) hlip
        (fun t ht => (hY t ht.1).continuousAt.continuousWithinAt)
        (fun t ht => (hY t ht.1).hasDerivWithinAt) (fun _ _ => trivial)
        (fun t _ => (Dichotomy.hasDerivAt_sol hBc (Y 0) t).continuousAt.continuousWithinAt)
        (fun t _ => (Dichotomy.hasDerivAt_sol hBc (Y 0) t).hasDerivWithinAt)
        (fun _ _ => trivial) (Dichotomy.sol_zero hBc (Y 0)).symm
      exact this (right_mem_Icc.mpr hT)
    have hPC : ContMDiffOn 𝓘(ℝ, Fin k → ℝ) 𝓘(ℝ, E) ∞ P {y : Fin k → ℝ | en y < δ ^ 2} := by
      have h1 : ContMDiffOn 𝓘(ℝ, Fin k → ℝ) 𝓘(ℝ, Ph k m) ∞ σ {y : Fin k → ℝ | en y < δ ^ 2} :=
        hσ.contMDiff.contMDiffOn
      have h2 := hφ.comp h1 fun y hy => (hP y hy).2.1
      have e : P = φ ∘ σ := funext hPv
      rw [e]
      exact h2
    have hZ : ∀ u : Fin k → ℝ,
        (∀ t, 0 ≤ t → HasDerivAt (fun t => fderiv ℝ (fun y' => κ (F t (P y'))) y u)
          (B t (fderiv ℝ (fun y' => κ (F t (P y'))) y u)) t) ∧
        fderiv ℝ (fun y' => κ (F 0 (P y'))) y u = (u, fderiv ℝ h y u) ∧
        Tendsto (fun t => fderiv ℝ (fun y' => κ (F t (P y'))) y u) atTop (𝓝 0) := by
      intro u
      obtain ⟨Z, hZdef⟩ : ∃ Z : ℝ → Ph k m,
          Z = fun t => fderiv ℝ (fun y' => κ (F t (P y'))) y u := ⟨_, rfl⟩
      have hZv : ∀ t, Z t = fderiv ℝ (fun y' => κ (F t (P y'))) y u := fun t => by rw [hZdef]
      have hZode : ∀ t, 0 ≤ t → HasDerivAt Z (B t (Z t)) t := by
        intro t ht
        have h1 := (hvar (Fin k → ℝ) P _ hBopen hPC y hy t (hFO t ht) u).1
        rw [hBt t ht, hZv, ← hκP t ht, hZdef]
        exact h1
      have hZ0 : Z 0 = (u, fderiv ℝ h y u) := by
        have heq : (fun y' => κ (F 0 (P y'))) =ᶠ[𝓝 y] σ := by
          filter_upwards [hBopen.mem_nhds hy] with y' hy'
          rw [h0, hPB _ hy']
        rw [hZv, heq.fderiv_eq, (hDσ y).fderiv]
        rfl
      have hZ2 : ∀ t, 0 ≤ t → (Z t).2 = fderiv ℝ h (η t) (Z t).1 := by
        intro t ht
        have hΘd : DifferentiableAt ℝ (fun y' => κ (F t (P y'))) y := by
          have h1 : MDifferentiableAt 𝓘(ℝ, Fin k → ℝ) 𝓘(ℝ, Ph k m) (κ ∘ (F t ∘ P)) y :=
            MDifferentiableAt.comp (g := κ) (f := F t ∘ P) y (hκat _ (hFO t ht))
              (MDifferentiableAt.comp y (hFd t _) (hPd y hy).mdifferentiableAt)
          exact mdifferentiableAt_iff_differentiableAt.mp h1
        have heq : (fun y' => κ (F t (P y'))) =ᶠ[𝓝 y]
            (σ ∘ fun y' => (κ (F t (P y'))).1) := by
          filter_upwards [hBopen.mem_nhds hy] with y' hy'
          have h1 := hflow y' hy' t ht
          show κ (F t (P y')) = σ ((κ (F t (P y'))).1)
          conv_lhs => rw [h1.1]
          exact hPB _ h1.2.2
        have h1 : HasFDerivAt (σ ∘ fun y' => (κ (F t (P y'))).1)
            (((ContinuousLinearMap.id ℝ (Fin k → ℝ)).prod (fderiv ℝ h (η t))).comp
              ((ContinuousLinearMap.fst ℝ (Fin k → ℝ) (Fin m → ℝ)).comp
                (fderiv ℝ (fun y' => κ (F t (P y'))) y))) y := by
          have h2 : HasFDerivAt σ ((ContinuousLinearMap.id ℝ (Fin k → ℝ)).prod
              (fderiv ℝ h (η t))) ((fun y' => (κ (F t (P y'))).1) y) := by
            have := hDσ (η t)
            rwa [hηv] at this ⊢
          have h3 : HasFDerivAt (fun y' => (κ (F t (P y'))).1)
              ((ContinuousLinearMap.fst ℝ (Fin k → ℝ) (Fin m → ℝ)).comp
                (fderiv ℝ (fun y' => κ (F t (P y'))) y)) y :=
            (ContinuousLinearMap.fst ℝ (Fin k → ℝ) (Fin m → ℝ)).hasFDerivAt.comp y
              hΘd.hasFDerivAt
          exact h2.comp y h3
        have h4 := (h1.congr_of_eventuallyEq heq).fderiv
        have h5 := DFunLike.congr_fun h4 u
        rw [hZv, h5]
        rfl
      have hZlim : Tendsto Z atTop (𝓝 0) := by
        have hDhlim : Tendsto (fun t => fderiv ℝ h (η t)) atTop (𝓝 0) := by
          have := ((hh.continuous_fderiv hd1).tendsto 0).comp hηlim
          rwa [hDh] at this
        have hev1 : ∀ᶠ t in atTop, ‖fderiv ℝ h (η t)‖ ≤ 1 := by
          have := hDhlim.norm
          rw [norm_zero] at this
          exact Filter.Eventually.mono (this (gt_mem_nhds one_pos)) fun t ht => le_of_lt ht
        have hev2 : ∀ᶠ t in atTop, ‖fderiv ℝ W (σ (η t)) - Dl‖ ≤ c / (2 * (k + 1)) := by
          have := (tendsto_iff_norm_sub_tendsto_zero.mp hDWlim)
          exact Filter.Eventually.mono (this (gt_mem_nhds hk1)) fun t ht => le_of_lt ht
        obtain ⟨T, hT⟩ := eventually_atTop.mp ((eventually_ge_atTop (0 : ℝ)).and (hev1.and hev2))
        have hT0 : 0 ≤ T := (hT T le_rfl).1
        have hd' : ∀ t ∈ Ici T, HasDerivWithinAt (fun t => (Z t).1) ((B t (Z t)).1) (Ici T) t :=
          fun t ht =>
            ((ContinuousLinearMap.fst ℝ (Fin k → ℝ) (Fin m → ℝ)).hasFDerivAt.comp_hasDerivAt t
              (hZode t (hT0.trans ht))).hasDerivWithinAt
        have hest : ∀ t ∈ Ici T, ∑ i, (Z t).1 i * (B t (Z t)).1 i ≤ -(c / 2) * en (Z t).1 := by
          intro t ht
          obtain ⟨ht0, ht1, ht2⟩ := hT t ht
          have hZt : Z t = ((Z t).1, fderiv ℝ h (η t) (Z t).1) := Prod.ext rfl (hZ2 t ht0)
          have hnorm : ‖Z t‖ ≤ ‖(Z t).1‖ := by
            have h1 : ‖(Z t).2‖ ≤ ‖(Z t).1‖ := by
              rw [hZ2 t ht0]
              refine le_trans ((fderiv ℝ h (η t)).le_opNorm _) ?_
              exact mul_le_of_le_one_left (norm_nonneg _) ht1
            rw [Prod.norm_def]
            exact max_le le_rfl h1
          have hsplit : (B t (Z t)).1 = (fun i => -(a i) * (Z t).1 i) +
              ((fderiv ℝ W (σ (η t)) - Dl) (Z t)).1 := by
            have h1 : (Dl (Z t)).1 = fun i => -(a i) * (Z t).1 i := by rw [hDlz]
            rw [hBt t ht0, ← h1, ContinuousLinearMap.sub_apply, Prod.fst_sub]
            abel
          have he : ‖((fderiv ℝ W (σ (η t)) - Dl) (Z t)).1‖ ≤
              c / (2 * (k + 1)) * ‖(Z t).1‖ := by
            refine le_trans (norm_fst_le _) (le_trans
              ((fderiv ℝ W (σ (η t)) - Dl).le_opNorm _) ?_)
            exact mul_le_mul ht2 hnorm (norm_nonneg _) hk1.le
          have := quad_bound a (Z t).1 _ hc hca he
          rw [hsplit]
          exact this
        have hdec := en_decay (g := fun t => (Z t).1) (v := fun t => (B t (Z t)).1) (T := T)
          (ρ := en (Z T).1 + 1) hc.le hd' (fun t ht _ => hest t ht) (by linarith)
        have h1 : Tendsto (fun t => (Z t).1) atTop (𝓝 0) := by
          apply tendsto_zero_of_en
          have hexp : Tendsto (fun t => en (Z T).1 * Real.exp (-(c * (t - T)))) atTop (𝓝 0) := by
            have h2 : Tendsto (fun t : ℝ => c * (t - T)) atTop atTop :=
              (tendsto_atTop_add_const_right atTop (-T) tendsto_id).const_mul_atTop hc
            have h3 := Real.tendsto_exp_neg_atTop_nhds_zero.comp h2
            simpa using h3.const_mul (en (Z T).1)
          refine squeeze_zero' (Eventually.of_forall fun t => en_nonneg _) ?_ hexp
          filter_upwards [eventually_ge_atTop T] with t ht using (hdec t ht).2
        have h2 : Tendsto (fun t => (Z t).2) atTop (𝓝 0) := by
          have h3 : Tendsto (fun t => fderiv ℝ h (η t) (Z t).1) atTop (𝓝 0) := by
            have := (isBoundedBilinearMap_apply.continuous.tendsto
              ((0 : (Fin k → ℝ) →L[ℝ] (Fin m → ℝ)), (0 : Fin k → ℝ))).comp
              (hDhlim.prod_mk_nhds h1)
            simpa using this
          refine h3.congr' ?_
          filter_upwards [eventually_ge_atTop 0] with t ht using (hZ2 t ht).symm
        exact h1.prod_mk_nhds h2
      rw [hZdef] at hZode hZ0 hZlim
      exact ⟨hZode, hZ0, hZlim⟩
    have hFt : ∀ t, F t (ι q) = F (t - s) (P y) := fun t => by
      rw [hιq, ← hgrp, ← sub_eq_add_neg]
    have hsub : Tendsto (fun t => t - s) atTop atTop :=
      tendsto_atTop_add_const_right atTop (-s) tendsto_id
    have huT : Tendsto (fun t => σ (η (t - s))) atTop (𝓝 0) := by
      have := (hσ.continuous.tendsto 0).comp (hηlim.comp hsub)
      rwa [hσ0] at this
    have hpt : ∀ t, s ≤ t → F t (ι q) = φ (σ (η (t - s))) := fun t ht => by
      rw [hFt, hFP _ (sub_nonneg.mpr ht), hPv]
    have hQt : ∀ (Y : ℝ → Ph k m) (v : E),
        (∀ t, s ≤ t → mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) (F t) (ι q) v =
          mfderiv 𝓘(ℝ, Ph k m) 𝓘(ℝ, E) φ (σ (η (t - s))) (Y (t - s))) →
        (Tendsto (fun t => Q (F t (ι q)) (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) (F t) (ι q) v)) atTop (𝓝 0) ↔
          Tendsto Y atTop (𝓝 0)) := by
      intro Y v hv
      have h1 := hQ (fun t => σ (η (t - s))) (fun t => Y (t - s)) huT
      have heq : (fun t => Q (F t (ι q)) (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) (F t) (ι q) v)) =ᶠ[atTop]
          fun t => Q (φ (σ (η (t - s))))
            (mfderiv 𝓘(ℝ, Ph k m) 𝓘(ℝ, E) φ (σ (η (t - s))) (Y (t - s))) := by
        filter_upwards [eventually_ge_atTop s] with t ht
        have key : ∀ (z z' : X) (w w' : E), z = z' → w = w' → Q z w = Q z' w' := by
          rintro z _ w _ rfl rfl
          rfl
        exact key _ _ _ _ (hpt t ht) (hv t ht)
      refine (tendsto_congr' heq).trans (h1.trans ⟨fun h2 => ?_, fun h2 => h2.comp hsub⟩)
      have := h2.comp (tendsto_atTop_add_const_right atTop s tendsto_id)
      refine this.congr fun t => ?_
      show Y (t + s - s) = Y t
      rw [add_sub_cancel_right]
    intro v
    constructor
    · rintro ⟨u, rfl⟩
      refine (hQt _ _ fun t ht => ?_).mpr (hZ u).2.2
      have hτ : 0 ≤ t - s := sub_nonneg.mpr ht
      have h1 := hcomp t (-s) (P y) (mfderiv 𝓘(ℝ, Fin k → ℝ) 𝓘(ℝ, E) P y u)
      rw [← hιq, ← sub_eq_add_neg] at h1
      refine h1.trans ?_
      have h2 := (hvar (Fin k → ℝ) P _ hBopen hPC y hy (t - s) (hFO _ hτ) u).2
      rw [← hκP _ hτ]
      exact h2
    · intro hv
      obtain ⟨v0, hv0def⟩ : ∃ v0 : E, v0 = mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) (F s) (ι q) v := ⟨_, rfl⟩
      have hFsx : F s (ι q) = P y := by rw [hFt, sub_self, h0]
      obtain ⟨ζ, hζdef⟩ : ∃ ζ : Ph k m,
          ζ = mfderiv 𝓘(ℝ, E) 𝓘(ℝ, Ph k m) κ (P y) v0 := ⟨_, rfl⟩
      have hζ : mfderiv 𝓘(ℝ, Ph k m) 𝓘(ℝ, E) φ (σ y) ζ = v0 := by
        have h1 := hdφκ (P y) (hPO _ hy) v0
        rw [← hζdef, hPB _ hy] at h1
        exact h1
      have hσU : σ y ∈ U := (hP y hy).2.1
      have hFφ : ∀ t, F t (φ (σ y)) = F t (P y) := fun t => by rw [hPv]
      obtain ⟨Y, hYdef⟩ : ∃ Y : ℝ → Ph k m,
          Y = fun t => fderiv ℝ (fun e => κ (F t (φ e))) (σ y) ζ := ⟨_, rfl⟩
      have hYv : ∀ t, Y t = fderiv ℝ (fun e => κ (F t (φ e))) (σ y) ζ := fun t => by rw [hYdef]
      have hYode : ∀ t, 0 ≤ t → HasDerivAt Y (B t (Y t)) t := by
        intro t ht
        have h1 := (hvar (Ph k m) φ U hU hφ (σ y) hσU t (by rw [hFφ]; exact hFO t ht) ζ).1
        rw [hFφ, hκP t ht] at h1
        rw [hBt t ht, hYv, hYdef]
        exact h1
      have hY0 : Y 0 = ζ := by
        have heq : (fun e => κ (F 0 (φ e))) =ᶠ[𝓝 (σ y)] id := by
          filter_upwards [hU.mem_nhds hσU] with e he
          rw [h0, hκφ _ he]
          rfl
        rw [hYv, heq.fderiv_eq, fderiv_id]
        rfl
      have hYlim : Tendsto Y atTop (𝓝 0) := by
        refine (hQt Y v fun t ht => ?_).mp hv
        have hτ : 0 ≤ t - s := sub_nonneg.mpr ht
        have h1 := hcomp (t - s) s (ι q) v
        rw [sub_add_cancel, ← hv0def, hFsx, ← hζ, ← hFφ] at h1
        have h2 := (hvar (Ph k m) φ U hU hφ (σ y) hσU (t - s) (by rw [hFφ]; exact hFO _ hτ) ζ).2
        rw [← hκP _ hτ, ← hFφ, hYv]
        conv at h2 => lhs; rw [← hPv]
        exact h1.symm.trans h2
      have hζS : ζ ∈ S := by
        rw [← hY0]
        exact hmemS Y hYode hYlim
      have hDσS : ∀ u : Fin k → ℝ, (u, fderiv ℝ h y u) ∈ S := by
        intro u
        obtain ⟨z1, z2, z3⟩ := hZ u
        rw [← z2]
        exact hmemS _ z1 z3
      have hsurj : ∃ u : Fin k → ℝ, (u, fderiv ℝ h y u) = ζ := by
        let T : (Fin k → ℝ) →ₗ[ℝ] S := LinearMap.codRestrict S
          ((LinearMap.id).prod (fderiv ℝ h y).toLinearMap) hDσS
        have hTinj : Function.Injective T := by
          intro u u' huu
          exact congrArg Prod.fst (congrArg Subtype.val huu)
        have hTsurj := (LinearMap.injective_iff_surjective_of_finrank_eq_finrank
          (by rw [hSdim]; simp)).mp hTinj
        obtain ⟨u, hu⟩ := hTsurj ⟨ζ, hζS⟩
        exact ⟨u, congrArg Subtype.val hu⟩
      obtain ⟨u, hu⟩ := hsurj
      refine ⟨u, ?_⟩
      have h1 : mfderiv 𝓘(ℝ, Fin k → ℝ) 𝓘(ℝ, E) P y u = v0 := by
        rw [hPdu y hy, hu]
        exact hζ
      show mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) (F (-s)) (P y)
        (mfderiv 𝓘(ℝ, Fin k → ℝ) 𝓘(ℝ, E) P y u) = v
      have h2 := hcomp (-s) s (ι q) v
      rw [neg_add_cancel, hid, ← hv0def, hFsx, ← h1] at h2
      exact h2
  have hι0 : ι 0 = φ 0 := by
    have e1 : μ 0 = 0 := by
      rw [hμdef]
      exact smul_zero _
    rw [hιv, en_zero, neg_zero, h0, e1, hPv, hσ0]
  refine ⟨ι, hιC, hinj, hrange, fun q => ⟨?_, ?_⟩, hι0, ?_⟩
  · intro u u' huu
    rw [hdι, hdι] at huu
    exact hMinj q (hPinj _ (hμB q) (hFinj _ _ huu))
  · rw [hrangeD]
    ext v
    exact hdecay q v
  · rw [hrangeD]
    have e1 : μ 0 = 0 := by
      rw [hμdef]
      exact smul_zero _
    have h00 : en (0 : Fin k → ℝ) < δ ^ 2 := by
      rw [en_zero]
      exact pow_pos hδ 2
    refine congrArg Set.range (funext fun x => ?_)
    rw [en_zero, neg_zero, e1]
    refine (hid _ _).trans ?_
    rw [hPdu 0 h00, hσ0, hDh]
    rfl

end ImplicitAtlas.Impl.Full.MC.StableManifold
end
