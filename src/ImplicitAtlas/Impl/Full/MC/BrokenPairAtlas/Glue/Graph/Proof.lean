import Mathlib
import ImplicitAtlas.Impl.Full.MC.BrokenPairAtlas.Glue.Incline.Proof
import ImplicitAtlas.Impl.Full.MC.BrokenPairAtlas.Glue.Local.Proof

/-!
# The graph form of the λ-lemma

A disk transverse to the stable manifold, flowed for a long time, covers a `1`-Lipschitz graph over
the unstable directions (Palis–de Melo; Weber, arXiv:math/0411465, §3.3 Step 2).

Proof: the linearised λ-lemma (`Incline`) puts the tangent space of `Φ_{t₀} ∘ σ` into a narrow cone,
the inverse function theorem makes that disk a graph `G₁`, and the boundary value problem of
`Local` between `G₁` and the flat disks `{x₁ = y}` produces the graph `G` as the end values.
-/

noncomputable section
open Set Filter Topology MeasureTheory
open scoped NNReal RealInnerProductSpace

set_option maxHeartbeats 800000

namespace ImplicitAtlas.Impl.Full.MC.BrokenPairAtlas.Glue.Graph

/-! ### Gronwall and linear equations -/

theorem gron_le {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {y y' : ℝ → E}
    {K c d T : ℝ} (hc : ContinuousOn y (Icc 0 T))
    (hy : ∀ t ∈ Ico 0 T, HasDerivWithinAt y (y' t) (Ici t) t) (h0 : ‖y 0‖ ≤ d)
    (hb : ∀ t ∈ Ico 0 T, ‖y' t‖ ≤ K * ‖y t‖ + c) :
    ∀ t ∈ Icc 0 T, ‖y t‖ ≤ gronwallBound d K c t := by
  intro t ht
  have h := norm_le_gronwallBound_of_norm_deriv_right_le hc hy h0 hb t ht
  rwa [sub_zero] at h

theorem gron_zero {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {y y' : ℝ → E}
    {K T : ℝ} (hc : ContinuousOn y (Icc 0 T))
    (hy : ∀ t ∈ Ico 0 T, HasDerivWithinAt y (y' t) (Ici t) t) (h0 : y 0 = 0)
    (hb : ∀ t ∈ Ico 0 T, ‖y' t‖ ≤ K * ‖y t‖) : ∀ t ∈ Icc 0 T, y t = 0 := by
  intro t ht
  have h := gron_le (c := 0) (d := 0) hc hy (by rw [h0, norm_zero])
    (fun s hs => by rw [add_zero]; exact hb s hs) t ht
  rw [gronwallBound_ε0_δ0] at h
  exact norm_le_zero_iff.1 h

section Linear

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- `w` solves `w' = L t w` for all nonnegative times. -/
def LSol (L : ℝ → E →L[ℝ] E) (w : ℝ → E) : Prop :=
  ∀ t ∈ Ici (0 : ℝ), HasDerivWithinAt w (L t (w t)) (Ici 0) t

theorem LSol.continuousOn {L : ℝ → E →L[ℝ] E} {w : ℝ → E} (hw : LSol L w) (T : ℝ) :
    ContinuousOn w (Icc 0 T) := fun t ht =>
  ((hw t ht.1).continuousWithinAt).mono fun _ hs => hs.1

theorem LSol.sub {L : ℝ → E →L[ℝ] E} {w v : ℝ → E} (hw : LSol L w) (hv : LSol L v) :
    LSol L (fun t => w t - v t) := fun t ht => by
  rw [map_sub]
  exact (hw t ht).sub (hv t ht)

theorem LSol.eq_of_zero {L : ℝ → E →L[ℝ] E} {K : ℝ} (hLK : ∀ t, ∀ x, ‖L t x‖ ≤ K * ‖x‖)
    {w v : ℝ → E} (hw : LSol L w) (hv : LSol L v) (h0 : w 0 = v 0) :
    ∀ t, 0 ≤ t → w t = v t := by
  intro t ht
  have hd := hw.sub hv
  have h := gron_zero (K := K) (T := t) (hd.continuousOn t)
    (fun s hs => (hd s hs.1).mono (Ici_subset_Ici.2 hs.1)) (sub_eq_zero.2 h0)
    (fun s _ => hLK s _) t (right_mem_Icc.2 ht)
  exact sub_eq_zero.1 h

/-- A solution vanishing at a later time vanishes initially. -/
theorem LSol.zero_back {L : ℝ → E →L[ℝ] E} {K : ℝ} (hLK : ∀ t, ∀ x, ‖L t x‖ ≤ K * ‖x‖)
    {w : ℝ → E} (hw : LSol L w) {T : ℝ} (hT : 0 ≤ T) (h : w T = 0) : w 0 = 0 := by
  have hc : ContinuousOn (fun s => w (T - s)) (Icc 0 T) := by
    refine (hw.continuousOn T).comp (continuous_const.sub continuous_id).continuousOn ?_
    intro s hs
    refine ⟨?_, ?_⟩
    · change 0 ≤ T - s
      linarith [hs.2]
    · change T - s ≤ T
      linarith [hs.1]
  have hd : ∀ s ∈ Ico 0 T, HasDerivWithinAt (fun s => w (T - s))
      (-(L (T - s) (w (T - s)))) (Ici s) s := by
    intro s hs
    have hp : 0 < T - s := by linarith [hs.2]
    have h1 := (hw (T - s) hp.le).hasDerivAt (Ici_mem_nhds hp)
    have h2 : HasDerivAt (fun s : ℝ => T - s) (-1) s := (hasDerivAt_id s).const_sub T
    have h3 := h1.scomp s h2
    rw [neg_one_smul] at h3
    exact h3.hasDerivWithinAt
  have h0 := gron_zero (K := K) (T := T) hc hd (by simpa using h)
    (fun s _ => by rw [norm_neg]; exact hLK _ _) T (right_mem_Icc.2 hT)
  simpa using h0

variable [CompleteSpace E]

theorem exists_linear (L : ℝ → E →L[ℝ] E) (hL : Continuous L) (K : ℝ) (hK : 0 ≤ K)
    (hLK : ∀ t, ∀ x, ‖L t x‖ ≤ K * ‖x‖) (v : E) : ∃ w : ℝ → E, w 0 = v ∧ LSol L w := by
  set c : ℝ := 2 * K + 1 with hcdef
  have hc : 0 < c := by positivity
  let τ : ℝ → ℝ := fun t => max t 0
  have hτ : Continuous τ := continuous_id.max continuous_const
  have hτ0 : ∀ t, 0 ≤ τ t := fun t => le_max_right _ _
  -- the integrand
  let f : BoundedContinuousFunction ℝ E → ℝ → E := fun u s => Real.exp (c * s) • L s (u s)
  have hfc : ∀ u, Continuous (f u) := fun u =>
    (Real.continuous_exp.comp (continuous_const.mul continuous_id)).smul
      (hL.clm_apply u.continuous)
  let F : BoundedContinuousFunction ℝ E → ℝ → E := fun u t =>
    Real.exp (-(c * τ t)) • (v + ∫ s in (0 : ℝ)..τ t, f u s)
  have hFc : ∀ u, Continuous (F u) := by
    intro u
    refine (Real.continuous_exp.comp (continuous_const.mul hτ).neg).smul
      (continuous_const.add ?_)
    exact (intervalIntegral.continuous_primitive
      (fun a b => (hfc u).intervalIntegrable a b) 0).comp hτ
  have hexpint : ∀ x : ℝ, ∫ s in (0 : ℝ)..x, Real.exp (c * s) = (Real.exp (c * x) - 1) / c := by
    intro x
    have hd : ∀ s ∈ uIcc (0 : ℝ) x, HasDerivAt (fun s => Real.exp (c * s) / c)
        (Real.exp (c * s)) s := by
      intro s _
      have h1 := (((hasDerivAt_id s).const_mul c).exp).div_const c
      simp only [id_eq, mul_one] at h1
      rwa [mul_div_assoc, div_self hc.ne', mul_one] at h1
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd
      ((Real.continuous_exp.comp (continuous_const.mul continuous_id)).intervalIntegrable _ _),
      mul_zero, Real.exp_zero, sub_div]
  have hint : ∀ (h : ℝ → E) (hh : Continuous h) (B x : ℝ), 0 ≤ B → 0 ≤ x →
      (∀ s, ‖h s‖ ≤ B * Real.exp (c * s)) →
      Real.exp (-(c * x)) * ‖∫ s in (0 : ℝ)..x, h s‖ ≤ B / c := by
    intro h hh B x hB hx hb
    have h1 : ‖∫ s in (0 : ℝ)..x, h s‖ ≤ B * ((Real.exp (c * x) - 1) / c) := by
      refine (intervalIntegral.norm_integral_le_integral_norm hx).trans ?_
      rw [← hexpint, ← intervalIntegral.integral_const_mul]
      refine intervalIntegral.integral_mono_on hx (hh.norm.intervalIntegrable _ _)
        ((continuous_const.mul (Real.continuous_exp.comp
          (continuous_const.mul continuous_id))).intervalIntegrable _ _) fun s _ => hb s
    refine (mul_le_mul_of_nonneg_left h1 (Real.exp_pos _).le).trans ?_
    have h2 : Real.exp (-(c * x)) * Real.exp (c * x) = 1 := by
      rw [← Real.exp_add, neg_add_cancel, Real.exp_zero]
    have h3 : Real.exp (-(c * x)) * (B * ((Real.exp (c * x) - 1) / c)) =
        B / c * (1 - Real.exp (-(c * x))) := by
      calc _ = B / c * (Real.exp (-(c * x)) * Real.exp (c * x) - Real.exp (-(c * x))) := by ring
        _ = _ := by rw [h2]
    rw [h3]
    refine mul_le_of_le_one_right (div_nonneg hB hc.le) ?_
    linarith [Real.exp_pos (-(c * x))]
  have hfb : ∀ u : BoundedContinuousFunction ℝ E, ∀ s, ‖f u s‖ ≤ K * ‖u‖ * Real.exp (c * s) := by
    intro u s
    change ‖Real.exp (c * s) • L s (u s)‖ ≤ _
    rw [norm_smul, Real.norm_of_nonneg (Real.exp_pos _).le, mul_comm]
    exact mul_le_mul_of_nonneg_right ((hLK s _).trans
      (mul_le_mul_of_nonneg_left (u.norm_coe_le_norm s) hK)) (Real.exp_pos _).le
  have hFb : ∀ u t, ‖F u t‖ ≤ ‖v‖ + K * ‖u‖ / c := by
    intro u t
    change ‖Real.exp (-(c * τ t)) • (v + ∫ s in (0 : ℝ)..τ t, f u s)‖ ≤ _
    rw [norm_smul, Real.norm_of_nonneg (Real.exp_pos _).le]
    refine (mul_le_mul_of_nonneg_left (norm_add_le _ _) (Real.exp_pos _).le).trans ?_
    rw [mul_add]
    refine add_le_add ?_ (hint _ (hfc u) _ _ (by positivity) (hτ0 t) (hfb u))
    refine mul_le_of_le_one_left (norm_nonneg _) (Real.exp_le_one_iff.2 ?_)
    have := mul_nonneg hc.le (hτ0 t)
    linarith
  let T : BoundedContinuousFunction ℝ E → BoundedContinuousFunction ℝ E := fun u =>
    BoundedContinuousFunction.ofNormedAddCommGroup (F u) (hFc u) _ (hFb u)
  have hTc : ContractingWith (1 / 2 : ℝ≥0) T := by
    refine ⟨by exact_mod_cast (show (1 / 2 : ℝ) < 1 by norm_num),
      LipschitzWith.of_dist_le_mul fun u u' => ?_⟩
    rw [BoundedContinuousFunction.dist_le (by positivity)]
    intro t
    change dist (F u t) (F u' t) ≤ _
    have hsub : F u t - F u' t =
        Real.exp (-(c * τ t)) • ∫ s in (0 : ℝ)..τ t, (f u s - f u' s) := by
      change Real.exp (-(c * τ t)) • (v + ∫ s in (0 : ℝ)..τ t, f u s) -
        Real.exp (-(c * τ t)) • (v + ∫ s in (0 : ℝ)..τ t, f u' s) = _
      rw [← smul_sub, add_sub_add_left_eq_sub,
        intervalIntegral.integral_sub ((hfc u).intervalIntegrable _ _)
          ((hfc u').intervalIntegrable _ _)]
    have hd : ∀ s, ‖f u s - f u' s‖ ≤ K * dist u u' * Real.exp (c * s) := by
      intro s
      change ‖Real.exp (c * s) • L s (u s) - Real.exp (c * s) • L s (u' s)‖ ≤ _
      rw [← smul_sub, ← map_sub, norm_smul, Real.norm_of_nonneg (Real.exp_pos _).le, mul_comm]
      refine mul_le_mul_of_nonneg_right ((hLK s _).trans
        (mul_le_mul_of_nonneg_left ?_ hK)) (Real.exp_pos _).le
      rw [← dist_eq_norm]
      exact BoundedContinuousFunction.dist_coe_le_dist s
    rw [dist_eq_norm, hsub, norm_smul, Real.norm_of_nonneg (Real.exp_pos _).le]
    refine (hint (fun s => f u s - f u' s) ((hfc u).sub (hfc u')) _ _
      (mul_nonneg hK dist_nonneg) (hτ0 t) hd).trans ?_
    have h1 : K / c ≤ 1 / 2 := by
      rw [div_le_div_iff₀ hc two_pos, hcdef]
      linarith
    have h2 := mul_le_mul_of_nonneg_right h1 (dist_nonneg (x := u) (y := u'))
    rw [div_mul_eq_mul_div] at h2
    refine h2.trans (le_of_eq ?_)
    norm_num
  set u := ContractingWith.fixedPoint T hTc with hu
  have hfix : ∀ t, u t = F u t := by
    intro t
    have h := ContractingWith.fixedPoint_isFixedPt hTc
    exact (DFunLike.congr_fun h t).symm
  let w : ℝ → E := fun t => Real.exp (c * t) • u t
  have hwc : Continuous w :=
    (Real.continuous_exp.comp (continuous_const.mul continuous_id)).smul u.continuous
  have hg : Continuous fun s => L s (w s) := hL.clm_apply hwc
  have hW : ∀ t, 0 ≤ t → w t = v + ∫ s in (0 : ℝ)..t, L s (w s) := by
    intro t ht
    have hτt : τ t = t := max_eq_left ht
    have h1 : (∫ s in (0 : ℝ)..t, f u s) = ∫ s in (0 : ℝ)..t, L s (w s) := by
      refine intervalIntegral.integral_congr fun s _ => ?_
      change Real.exp (c * s) • L s (u s) = L s (Real.exp (c * s) • u s)
      rw [ContinuousLinearMap.map_smul]
    change Real.exp (c * t) • u t = _
    rw [hfix t]
    change Real.exp (c * t) • (Real.exp (-(c * τ t)) • (v + ∫ s in (0 : ℝ)..τ t, f u s)) = _
    rw [hτt, smul_smul, ← Real.exp_add, add_neg_cancel, Real.exp_zero, one_smul, h1]
  refine ⟨w, ?_, fun t ht => ?_⟩
  · rw [hW 0 le_rfl, intervalIntegral.integral_same, add_zero]
  · have h1 : HasDerivAt (fun t => v + ∫ s in (0 : ℝ)..t, L s (w s)) (L t (w t)) t :=
      (hg.integral_hasStrictDerivAt 0 t).hasDerivAt.const_add v
    exact h1.hasDerivWithinAt.congr (fun s hs => hW s hs) (hW t ht)

end Linear

/-! ### The time `t` map is strictly differentiable along an orbit -/

theorem flow_strict {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    (A : E →L[ℝ] E) (g : E → E) (hg1 : ContDiff ℝ 1 g) (Φ : ℝ → E → E)
    (hΦ0 : ∀ z, Φ 0 z = z) (hflow : ∀ z t, HasDerivAt (fun s => Φ s z) (A (Φ t z) + g (Φ t z)) t)
    (hflowc : ∀ z, Continuous fun s => Φ s z) (K : ℝ) (hK : 0 < K)
    (hdep : ∀ z z' t, 0 ≤ t → ‖Φ t z - Φ t z'‖ ≤ ‖z - z'‖ * Real.exp (K * t))
    (z0 : E) (hLK : ∀ (t : ℝ) (x : E), ‖(A + fderiv ℝ g (Φ t z0)) x‖ ≤ K * ‖x‖)
    (W : E → ℝ → E) (hW0 : ∀ v, W v 0 = v)
    (hW : ∀ v, LSol (fun t => A + fderiv ℝ g (Φ t z0)) (W v)) (t0 : ℝ) (ht0 : 0 ≤ t0)
    (M : E →L[ℝ] E) (hM : ∀ v, M v = W v t0) :
    HasStrictFDerivAt (fun z => Φ t0 z) M z0 := by
  haveI : CompleteSpace E := FiniteDimensional.complete ℝ E
  set B : ℝ → (E →L[ℝ] E) := fun t => fderiv ℝ g (Φ t z0) with hBdef
  set L : ℝ → (E →L[ℝ] E) := fun t => A + B t with hLdef
  have hDgc : Continuous (fderiv ℝ g) := hg1.continuous_fderiv le_rfl
  rw [hasStrictFDerivAt_iff_isLittleO, Asymptotics.isLittleO_iff]
  intro c hc
  set C : ℝ := Real.exp (K * t0) * ((Real.exp (K * t0) - 1) / K) with hCdef
  have hC : 0 ≤ C := by
    refine mul_nonneg (Real.exp_pos _).le (div_nonneg ?_ hK.le)
    linarith [Real.one_le_exp (mul_nonneg hK.le ht0)]
  set ε : ℝ := c / (C + 1) with hεdef
  have hε : 0 < ε := div_pos hc (by linarith)
  have hS : IsCompact ((fun t => Φ t z0) '' Icc 0 t0) :=
    isCompact_Icc.image (hflowc _)
  have hS1 : IsCompact (Metric.cthickening 1 ((fun t => Φ t z0) '' Icc 0 t0)) :=
    hS.cthickening
  have huc := hS1.uniformContinuousOn_of_continuous hDgc.continuousOn
  obtain ⟨δ1, hδ1, huc'⟩ := (Metric.uniformContinuousOn_iff_le (α := E)
    (β := E →L[ℝ] E)).1 huc ε hε
  set δ : ℝ := min δ1 1 with hδdef
  have hδ : 0 < δ := lt_min hδ1 one_pos
  have hstrict : ∀ t ∈ Icc 0 t0, ∀ x x', x ∈ Metric.ball (Φ t z0) δ →
      x' ∈ Metric.ball (Φ t z0) δ → ‖g x - g x' - B t (x - x')‖ ≤ ε * ‖x - x'‖ := by
    intro t ht x x' hx hx'
    have hmem : Φ t z0 ∈ (fun t => Φ t z0) '' Icc 0 t0 := mem_image_of_mem _ ht
    refine (convex_ball (Φ t z0) δ).norm_image_sub_le_of_norm_fderiv_le'
      (fun y _ => (hg1.differentiable le_rfl).differentiableAt) (fun y hy => ?_) hx' hx
    rw [← dist_eq_norm]
    rw [Metric.mem_ball] at hy
    refine huc' y ?_ _ (Metric.self_subset_cthickening _ hmem)
      (hy.le.trans (min_le_left _ _))
    exact Metric.mem_cthickening_of_dist_le y _ 1 _ hmem (hy.le.trans (min_le_right _ _))
  have hnear : ∀ᶠ p : E × E in 𝓝 (z0, z0),
      ‖p.1 - z0‖ * Real.exp (K * t0) < δ ∧ ‖p.2 - z0‖ * Real.exp (K * t0) < δ := by
    have h1 : Continuous fun p : E × E =>
        ‖p.1 - z0‖ * Real.exp (K * t0) :=
      (continuous_fst.sub continuous_const).norm.mul continuous_const
    have h2 : Continuous fun p : E × E =>
        ‖p.2 - z0‖ * Real.exp (K * t0) :=
      (continuous_snd.sub continuous_const).norm.mul continuous_const
    refine ((h1.tendsto _).eventually (gt_mem_nhds ?_)).and
      ((h2.tendsto _).eventually (gt_mem_nhds ?_))
    · simpa using hδ
    · simpa using hδ
  filter_upwards [hnear] with p hp
  obtain ⟨z, z'⟩ := p
  dsimp only at hp ⊢
  set h := z - z' with hh
  have hball : ∀ y, ‖y - z0‖ * Real.exp (K * t0) < δ → ∀ t ∈ Icc 0 t0,
      Φ t y ∈ Metric.ball (Φ t z0) δ := by
    intro y hy t ht
    rw [Metric.mem_ball, dist_eq_norm]
    refine lt_of_le_of_lt ((hdep y z0 t ht.1).trans ?_) hy
    exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.2
      (mul_le_mul_of_nonneg_left ht.2 hK.le)) (norm_nonneg _)
  set u : ℝ → E := fun t => Φ t z - Φ t z' with hu
  set y : ℝ → E := fun t => u t - W h t with hy
  have hyc : ContinuousOn y (Icc 0 t0) :=
    ((hflowc z).sub (hflowc z')).continuousOn.sub ((hW h).continuousOn t0)
  have hyd : ∀ t ∈ Ico 0 t0, HasDerivWithinAt y
      (L t (y t) + (g (Φ t z) - g (Φ t z') - B t (u t))) (Ici t) t := by
    intro t ht
    have h1 : HasDerivWithinAt u
        ((A (Φ t z) + g (Φ t z)) - (A (Φ t z') + g (Φ t z'))) (Ici t) t :=
      ((hflow z t).sub (hflow z' t)).hasDerivWithinAt
    have h2 : HasDerivWithinAt (W h) (L t (W h t)) (Ici t) t :=
      (hW h t ht.1).mono (Ici_subset_Ici.2 ht.1)
    refine (h1.sub h2).congr_deriv ?_
    have eV : (A (Φ t z) + g (Φ t z)) - (A (Φ t z') + g (Φ t z')) =
        A (u t) + (g (Φ t z) - g (Φ t z')) := by
      simp only [hu, map_sub]
      abel
    have eL : L t (y t) = A (u t) + B t (u t) - L t (W h t) := by
      change L t (u t - W h t) = _
      rw [map_sub]
      rfl
    rw [eV, eL]
    abel
  have hy0 : ‖y 0‖ ≤ 0 := by
    have e : y 0 = 0 := by
      simp only [hy, hu, hW0, hΦ0, hh, sub_self]
    rw [e, norm_zero]
  have hyb : ∀ t ∈ Ico 0 t0, ‖L t (y t) + (g (Φ t z) - g (Φ t z') - B t (u t))‖ ≤
      K * ‖y t‖ + ε * (‖h‖ * Real.exp (K * t0)) := by
    intro t ht
    refine (norm_add_le _ _).trans (add_le_add (hLK t _) ?_)
    have htI := Ico_subset_Icc_self ht
    have h1 := hstrict t htI _ _ (hball z hp.1 t htI) (hball z' hp.2 t htI)
    refine h1.trans (mul_le_mul_of_nonneg_left ?_ hε.le)
    exact (hdep z z' t ht.1).trans (mul_le_mul_of_nonneg_left (Real.exp_le_exp.2
      (mul_le_mul_of_nonneg_left ht.2.le hK.le)) (norm_nonneg _))
  have hfin := gron_le (K := K) (c := ε * (‖h‖ * Real.exp (K * t0))) (d := 0) hyc hyd hy0 hyb
    t0 (right_mem_Icc.2 ht0)
  rw [gronwallBound_of_K_ne_0 hK.ne'] at hfin
  simp only [zero_mul, zero_add] at hfin
  have eM : M h = W h t0 := hM h
  have e1 : Φ t0 z - Φ t0 z' - M h = y t0 := by
    rw [eM]
  rw [e1]
  refine hfin.trans ?_
  have e2 : ε * (‖h‖ * Real.exp (K * t0)) / K * (Real.exp (K * t0) - 1) = ε * C * ‖h‖ := by
    rw [hCdef]
    ring
  rw [e2]
  refine mul_le_mul_of_nonneg_right ?_ (norm_nonneg _)
  rw [hεdef, div_mul_eq_mul_div, div_le_iff₀ (by linarith : (0 : ℝ) < C + 1)]
  exact mul_le_mul_of_nonneg_left (by linarith) hc.le

/-! ### The cone condition -/

theorem cone_alg (μ a b δ P Q : ℝ) (hμ : 0 < μ) (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hδ : δ ≤ μ / 16 * (a + b)) (h1 : Q ≤ -(μ * b ^ 2) + b * δ)
    (h2 : μ * a ^ 2 - a * δ ≤ P) : 2 * Q - 2 * P ≤ 0 := by
  have h3 := mul_le_mul_of_nonneg_left hδ (add_nonneg ha hb)
  nlinarith [mul_nonneg hμ.le (sq_nonneg (a - b)), mul_nonneg hμ.le (sq_nonneg a),
    mul_nonneg hμ.le (sq_nonneg b)]

theorem cone_forward {E1 E2 : Type*} [NormedAddCommGroup E1] [InnerProductSpace ℝ E1]
    [NormedAddCommGroup E2] [InnerProductSpace ℝ E2]
    (A1 : E1 →L[ℝ] E1) (A2 : E2 →L[ℝ] E2) (g : E1 × E2 → E1 × E2) (μ : ℝ) (hμ : 0 < μ)
    (hA1 : ∀ v, μ * ‖v‖ ^ 2 ≤ inner (𝕜 := ℝ) (A1 v) v)
    (hA2 : ∀ w, inner (𝕜 := ℝ) (A2 w) w ≤ -(μ * ‖w‖ ^ 2))
    (hgL' : ∀ x y, ‖g x - g y‖ ≤ μ / 16 * ‖x - y‖) (T : ℝ) (hT0 : 0 ≤ T)
    (x x' : ℝ → E1 × E2)
    (hx : ∀ t ∈ Icc 0 T, HasDerivWithinAt x
      ((A1 (x t).1, A2 (x t).2) + g (x t)) (Icc 0 T) t)
    (hx' : ∀ t ∈ Icc 0 T, HasDerivWithinAt x'
      ((A1 (x' t).1, A2 (x' t).2) + g (x' t)) (Icc 0 T) t)
    (h0 : ‖(x 0 - x' 0).2‖ ≤ ‖(x 0 - x' 0).1‖) :
    ‖(x T - x' T).2‖ ≤ ‖(x T - x' T).1‖ := by
  set Δ : ℝ → E1 × E2 := fun t => x t - x' t with hΔ
  set D : ℝ → E1 × E2 := fun t =>
    ((A1 (x t).1, A2 (x t).2) + g (x t)) - ((A1 (x' t).1, A2 (x' t).2) + g (x' t)) with hD
  set φ : ℝ → ℝ := fun t => ‖(Δ t).2‖ ^ 2 - ‖(Δ t).1‖ ^ 2 with hφ
  have hΔc : ContinuousOn Δ (Icc 0 T) := fun t ht =>
    (hx t ht).continuousWithinAt.sub (hx' t ht).continuousWithinAt
  have hφc : ContinuousOn φ (Icc 0 T) :=
    (hΔc.snd.norm.pow 2).sub (hΔc.fst.norm.pow 2)
  have hφd : ∀ t ∈ interior (Icc 0 T), HasDerivAt φ
      (2 * inner (𝕜 := ℝ) (Δ t).2 (D t).2 - 2 * inner (𝕜 := ℝ) (Δ t).1 (D t).1) t := by
    intro t ht
    rw [interior_Icc] at ht
    have hn : Icc 0 T ∈ 𝓝 t := Icc_mem_nhds ht.1 ht.2
    have hd : HasDerivAt Δ (D t) t :=
      ((hx t (Ioo_subset_Icc_self ht)).hasDerivAt hn).sub
        ((hx' t (Ioo_subset_Icc_self ht)).hasDerivAt hn)
    have hd1 : HasDerivAt (fun s => (Δ s).1) (D t).1 t :=
      (ContinuousLinearMap.fst ℝ E1 E2).hasFDerivAt.comp_hasDerivAt t hd
    have hd2 : HasDerivAt (fun s => (Δ s).2) (D t).2 t :=
      (ContinuousLinearMap.snd ℝ E1 E2).hasFDerivAt.comp_hasDerivAt t hd
    exact hd2.norm_sq.sub hd1.norm_sq
  have hanti : AntitoneOn φ (Icc 0 T) := by
    refine antitoneOn_of_deriv_nonpos (convex_Icc 0 T) hφc
      (fun t ht => (hφd t ht).differentiableAt.differentiableWithinAt) fun t ht => ?_
    rw [(hφd t ht).deriv]
    have e1 : (D t).1 = A1 (Δ t).1 + (g (x t) - g (x' t)).1 := by
      change (A1 (x t).1 + (g (x t)).1) - (A1 (x' t).1 + (g (x' t)).1) =
        A1 ((x t).1 - (x' t).1) + ((g (x t)).1 - (g (x' t)).1)
      rw [map_sub]
      abel
    have e2 : (D t).2 = A2 (Δ t).2 + (g (x t) - g (x' t)).2 := by
      change (A2 (x t).2 + (g (x t)).2) - (A2 (x' t).2 + (g (x' t)).2) =
        A2 ((x t).2 - (x' t).2) + ((g (x t)).2 - (g (x' t)).2)
      rw [map_sub]
      abel
    have hδ : ‖g (x t) - g (x' t)‖ ≤ μ / 16 * (‖(Δ t).1‖ + ‖(Δ t).2‖) := by
      refine (hgL' _ _).trans (mul_le_mul_of_nonneg_left ?_ (by positivity))
      change ‖Δ t‖ ≤ _
      rw [Prod.norm_def]
      exact max_le (le_add_of_nonneg_right (norm_nonneg _))
        (le_add_of_nonneg_left (norm_nonneg _))
    rw [e1, e2]
    refine cone_alg μ ‖(Δ t).1‖ ‖(Δ t).2‖ ‖g (x t) - g (x' t)‖ _ _ hμ (norm_nonneg _)
      (norm_nonneg _) hδ ?_ ?_
    · rw [inner_add_right, real_inner_comm (A2 (Δ t).2)]
      exact add_le_add (hA2 _) ((real_inner_le_norm _ _).trans
        (mul_le_mul_of_nonneg_left (norm_snd_le _) (norm_nonneg _)))
    · rw [inner_add_right, real_inner_comm (A1 (Δ t).1), sub_eq_add_neg]
      refine add_le_add (hA1 _) ?_
      have h := (abs_le.1 (abs_real_inner_le_norm (Δ t).1 (g (x t) - g (x' t)).1)).1
      exact (neg_le_neg (mul_le_mul_of_nonneg_left (norm_fst_le _) (norm_nonneg _))).trans h
  have h := hanti (left_mem_Icc.2 hT0) (right_mem_Icc.2 hT0) hT0
  have h00 : φ 0 ≤ 0 := by
    have := pow_le_pow_left₀ (norm_nonneg _) h0 2
    change ‖(Δ 0).2‖ ^ 2 ≤ ‖(Δ 0).1‖ ^ 2 at this
    exact sub_nonpos.2 this
  have h4 : ‖(Δ T).2‖ ^ 2 ≤ ‖(Δ T).1‖ ^ 2 := sub_nonpos.1 (h.trans h00)
  exact le_of_pow_le_pow_left₀ two_ne_zero (norm_nonneg _) h4

/-! ### The radial retraction -/

theorem exists_retraction {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] (r : ℝ)
    (hr : 0 < r) : ∃ π : F → F, LipschitzWith 2 π ∧ (∀ y, ‖π y‖ ≤ r) ∧
      ∀ y, ‖y‖ ≤ r → π y = y := by
  set π : F → F := fun y => (r / max r ‖y‖) • y with hπ
  have hm : ∀ y : F, 0 < max r ‖y‖ := fun y => hr.trans_le (le_max_left _ _)
  have hle : ∀ y : F, r / max r ‖y‖ ≤ 1 := fun y => (div_le_one (hm y)).2 (le_max_left _ _)
  have h0 : ∀ y : F, 0 ≤ r / max r ‖y‖ := fun y => div_nonneg hr.le (hm y).le
  refine ⟨π, LipschitzWith.of_dist_le_mul fun y z => ?_, fun y => ?_, fun y hy => ?_⟩
  · rw [dist_eq_norm, dist_eq_norm]
    have e : π y - π z = (r / max r ‖y‖) • (y - z) +
        (r / max r ‖y‖ - r / max r ‖z‖) • z := by
      simp only [hπ, smul_sub, sub_smul]
      abel
    have h1 : ‖(r / max r ‖y‖) • (y - z)‖ ≤ ‖y - z‖ := by
      rw [norm_smul, Real.norm_of_nonneg (h0 y)]
      exact mul_le_of_le_one_left (norm_nonneg _) (hle y)
    have h2 : ‖(r / max r ‖y‖ - r / max r ‖z‖) • z‖ ≤ ‖y - z‖ := by
      have hd : r / max r ‖y‖ - r / max r ‖z‖ =
          (r / max r ‖y‖) * ((max r ‖z‖ - max r ‖y‖) / max r ‖z‖) := by
        have := (hm y).ne'
        have := (hm z).ne'
        field_simp
        ring
      have hmm : |max r ‖z‖ - max r ‖y‖| ≤ ‖y - z‖ := by
        rw [max_comm r, max_comm r]
        refine (abs_max_sub_max_le_abs _ _ _).trans ?_
        rw [abs_sub_comm]
        exact abs_norm_sub_norm_le _ _
      have hz : ‖z‖ / max r ‖z‖ ≤ 1 := (div_le_one (hm z)).2 (le_max_right _ _)
      rw [norm_smul, hd, norm_mul, Real.norm_of_nonneg (h0 y), norm_div,
        Real.norm_of_nonneg (hm z).le, Real.norm_eq_abs]
      have e2 : r / max r ‖y‖ * (|max r ‖z‖ - max r ‖y‖| / max r ‖z‖) * ‖z‖ =
          (r / max r ‖y‖) * |max r ‖z‖ - max r ‖y‖| * (‖z‖ / max r ‖z‖) := by ring
      rw [e2]
      calc r / max r ‖y‖ * |max r ‖z‖ - max r ‖y‖| * (‖z‖ / max r ‖z‖)
          ≤ 1 * ‖y - z‖ * 1 := by
            refine mul_le_mul (mul_le_mul (hle y) hmm (abs_nonneg _) zero_le_one) hz
              (div_nonneg (norm_nonneg _) (hm z).le) ?_
            positivity
        _ = ‖y - z‖ := by ring
    rw [e]
    refine (norm_add_le _ _).trans ?_
    push_cast
    linarith
  · simp only [hπ]
    rw [norm_smul, Real.norm_of_nonneg (h0 y), div_mul_eq_mul_div, div_le_iff₀ (hm y)]
    exact mul_le_mul_of_nonneg_left (le_max_right _ _) hr.le
  · simp only [hπ]
    rw [max_eq_left hy, div_self hr.ne', one_smul]

/-! ### The λ-lemma -/

set_option maxHeartbeats 3200000 in
theorem proved :
    ∀ (E1 E2 : Type) [NormedAddCommGroup E1] [InnerProductSpace ℝ E1] [FiniteDimensional ℝ E1]
      [NormedAddCommGroup E2] [InnerProductSpace ℝ E2] [FiniteDimensional ℝ E2]
      (A1 : E1 →L[ℝ] E1) (A2 : E2 →L[ℝ] E2) (μ : ℝ), 0 < μ →
      (∀ v, μ * ‖v‖ ^ 2 ≤ inner (𝕜 := ℝ) (A1 v) v) →
      (∀ w, inner (𝕜 := ℝ) (A2 w) w ≤ -(μ * ‖w‖ ^ 2)) →
      ∀ (g : E1 × E2 → E1 × E2), ContDiff ℝ 1 g → g 0 = 0 → fderiv ℝ g 0 = 0 →
        LipschitzWith (μ / 16).toNNReal g →
      ∀ (Φ : ℝ → E1 × E2 → E1 × E2), (∀ z, Φ 0 z = z) →
        (∀ z t, HasDerivAt (fun s => Φ s z)
          ((A1 (Φ t z).1, A2 (Φ t z).2) + g (Φ t z)) t) →
      ∀ (σ : E1 → E1 × E2) (U : Set E1), IsOpen U → (0 : E1) ∈ U → ContDiffOn ℝ 1 σ U →
        Tendsto (fun t => Φ t (σ 0)) atTop (𝓝 0) →
        (∀ (v : E1) (w : ℝ → E1 × E2), (∀ t ∈ Ici (0 : ℝ), HasDerivWithinAt w
            ((A1 (w t).1, A2 (w t).2) + fderiv ℝ g (Φ t (σ 0)) (w t)) (Ici 0) t) →
          w 0 = fderiv ℝ σ 0 v → Tendsto w atTop (𝓝 0) → v = 0) →
      ∀ ρ η κ : ℝ, 0 < η → 2 * η ≤ ρ → 0 < κ →
      ∃ (t κ' : ℝ) (G : E1 → E2), 0 ≤ t ∧ 0 < κ' ∧ κ' ≤ κ ∧ LipschitzWith 1 G ∧
        ‖Φ t (σ 0)‖ ≤ η ∧ ‖G 0‖ ≤ η ∧
        (∀ y : E1, ‖y‖ ≤ ρ → ∃ a ∈ U, ‖a‖ ≤ κ ∧ Φ t (σ a) = (y, G y)) ∧
        ∀ a : E1, ‖a‖ ≤ κ' → a ∈ U ∧ ‖(Φ t (σ a)).1‖ ≤ ρ ∧
          (Φ t (σ a)).2 = G (Φ t (σ a)).1 := by
  intro E1 E2 _ _ _ _ _ _ A1 A2 μ hμ hA1 hA2 g hg1 hg0 hDg0 hgL Φ hΦ0 hΦ σ U hUo h0U hσ
    hlim htr ρ η κ hη hηρ hκ
  haveI : CompleteSpace E1 := FiniteDimensional.complete ℝ E1
  haveI : CompleteSpace E2 := FiniteDimensional.complete ℝ E2
  have hρ : 0 < ρ := by linarith
  have hgL' : ∀ x y, ‖g x - g y‖ ≤ μ / 16 * ‖x - y‖ := by
    intro x y
    have h := hgL.dist_le_mul x y
    rwa [dist_eq_norm, dist_eq_norm, Real.coe_toNNReal _ (by positivity)] at h
  let V : E1 × E2 → E1 × E2 := fun y => (A1 y.1, A2 y.2) + g y
  let A : E1 × E2 →L[ℝ] E1 × E2 := A1.prodMap A2
  set K : ℝ := ‖A1‖ + ‖A2‖ + μ / 16 with hKdef
  have hK : 0 < K := by
    have h1 := norm_nonneg A1
    have h2 := norm_nonneg A2
    rw [hKdef]
    linarith
  have hA : ∀ x, ‖A x‖ ≤ (‖A1‖ + ‖A2‖) * ‖x‖ := by
    intro x
    change ‖(A1 x.1, A2 x.2)‖ ≤ _
    rw [Prod.norm_def]
    refine max_le ?_ ?_
    · refine (A1.le_opNorm _).trans (mul_le_mul (le_add_of_nonneg_right (norm_nonneg _))
        (norm_fst_le _) (norm_nonneg _) (add_nonneg (norm_nonneg _) (norm_nonneg _)))
    · refine (A2.le_opNorm _).trans (mul_le_mul (le_add_of_nonneg_left (norm_nonneg _))
        (norm_snd_le _) (norm_nonneg _) (add_nonneg (norm_nonneg _) (norm_nonneg _)))
  have hVL : ∀ x y, ‖V x - V y‖ ≤ K * ‖x - y‖ := by
    intro x y
    have e : V x - V y = A (x - y) + (g x - g y) := by
      change (A x + g x) - (A y + g y) = _
      rw [map_sub]
      abel
    rw [e, hKdef, add_mul]
    exact (norm_add_le _ _).trans (add_le_add (hA _) (hgL' x y))
  have hflow : ∀ z t, HasDerivAt (fun s => Φ s z) (V (Φ t z)) t := hΦ
  have hflowc : ∀ z, Continuous fun s => Φ s z := fun z =>
    continuous_iff_continuousAt.2 fun t => (hflow z t).continuousAt
  -- dependence on the initial value
  have hdep : ∀ z z' t, 0 ≤ t → ‖Φ t z - Φ t z'‖ ≤ ‖z - z'‖ * Real.exp (K * t) := by
    intro z z' t ht
    have h := gron_le (y := fun s => Φ s z - Φ s z') (y' := fun s => V (Φ s z) - V (Φ s z'))
      (K := K) (c := 0) (d := ‖z - z'‖) (T := t)
      ((hflowc z).sub (hflowc z')).continuousOn
      (fun s _ => ((hflow z s).sub (hflow z' s)).hasDerivWithinAt)
      (by change ‖Φ 0 z - Φ 0 z'‖ ≤ _; simp only [hΦ0, le_refl])
      (fun s _ => by rw [add_zero]; exact hVL _ _) t (right_mem_Icc.2 ht)
    rwa [gronwallBound_ε0] at h
  have huniq : ∀ (x : ℝ → E1 × E2) (T : ℝ), (∀ t ∈ Icc 0 T, HasDerivWithinAt x (V (x t))
      (Icc 0 T) t) → ∀ t ∈ Icc 0 T, x t = Φ t (x 0) := by
    intro x T hx t ht
    have h := gron_zero (y := fun s => x s - Φ s (x 0)) (y' := fun s => V (x s) - V (Φ s (x 0)))
      (K := K) (T := T)
      (fun s hs => (hx s hs).continuousWithinAt.sub (hflowc _).continuousWithinAt)
      (fun s hs => ((hx s (Ico_subset_Icc_self hs)).mono_of_mem_nhdsWithin
        (Icc_mem_nhdsWithin_Ici hs)).sub (hflow (x 0) s).hasDerivWithinAt)
      (by change x 0 - Φ 0 (x 0) = 0; rw [hΦ0, sub_self]) (fun s _ => hVL _ _) t ht
    exact sub_eq_zero.1 h
  have hsemi : ∀ z a b, 0 ≤ b → Φ (b + a) z = Φ b (Φ a z) := by
    intro z a b hb
    have h := huniq (fun s => Φ (s + a) z) b (fun s _ => by
      have h1 := (hflow z (s + a)).comp_add_const s a
      exact h1.hasDerivWithinAt) b (right_mem_Icc.2 hb)
    simpa using h
  -- the linearised equation along the orbit of `σ 0`
  let B : ℝ → (E1 × E2 →L[ℝ] E1 × E2) := fun t => fderiv ℝ g (Φ t (σ 0))
  have hDgc : Continuous (fderiv ℝ g) := hg1.continuous_fderiv le_rfl
  have hBc : Continuous B := hDgc.comp (hflowc _)
  have hB0 : Tendsto B atTop (𝓝 0) := by
    have h := (hDgc.tendsto 0).comp hlim
    rwa [hDg0] at h
  have hBn : ∀ t, ‖B t‖ ≤ μ / 16 := by
    intro t
    have h := norm_fderiv_le_of_lipschitz ℝ (x₀ := Φ t (σ 0)) hgL
    rwa [Real.coe_toNNReal _ (by positivity)] at h
  let L : ℝ → (E1 × E2 →L[ℝ] E1 × E2) := fun t => A + B t
  have hLc : Continuous L := continuous_const.add hBc
  have hLK : ∀ t x, ‖L t x‖ ≤ K * ‖x‖ := by
    intro t x
    change ‖A x + B t x‖ ≤ _
    rw [hKdef, add_mul]
    refine (norm_add_le _ _).trans (add_le_add (hA _) ?_)
    exact ((B t).le_opNorm x).trans (mul_le_mul_of_nonneg_right (hBn t) (norm_nonneg _))
  have hexist : ∀ v, ∃ w : ℝ → E1 × E2, w 0 = v ∧ LSol L w :=
    fun v => exists_linear L hLc K hK.le hLK v
  choose W hW0 hW using hexist
  -- the narrow cone
  set Dσ : E1 →L[ℝ] E1 × E2 := fderiv ℝ σ 0 with hDσ
  obtain ⟨t0, ht0, hcone⟩ := Incline.proved E1 E2 μ hμ A1 A2 hA1 hA2 B hBc hB0
    (LinearMap.range (Dσ : E1 →ₗ[ℝ] E1 × E2)) (by
      intro w hw hm hw0
      obtain ⟨v, hv⟩ := hm
      have h := htr v w hw hv.symm hw0
      rw [← hv, h, map_zero]) (1 / 4) (by norm_num)
  -- the propagator
  let Mt : E1 × E2 →ₗ[ℝ] E1 × E2 :=
    { toFun := fun v => W v t0
      map_add' := fun a b => by
        have hs : LSol L (fun t => W a t + W b t) := fun t ht => by
          rw [map_add]
          exact (hW a t ht).add (hW b t ht)
        exact LSol.eq_of_zero hLK (hW (a + b)) hs (by rw [hW0, hW0, hW0]) t0 ht0
      map_smul' := fun r a => by
        have hs : LSol L (fun t => r • W a t) := fun t ht => by
          rw [ContinuousLinearMap.map_smul]
          exact (hW a t ht).const_smul r
        exact LSol.eq_of_zero hLK (hW (r • a)) hs (by rw [hW0, hW0]) t0 ht0 }
  let M : E1 × E2 →L[ℝ] E1 × E2 := LinearMap.toContinuousLinearMap Mt
  -- strict differentiability of the time `t0` map at `σ 0`
  have hGd : HasStrictFDerivAt (fun z => Φ t0 z) M (σ 0) :=
    flow_strict A g hg1 Φ hΦ0 hflow hflowc K hK hdep (σ 0) hLK W hW0 hW t0 ht0 M
      (fun _ => rfl)
  -- the disk `F = Φ t0 ∘ σ`
  set F : E1 → E1 × E2 := fun a => Φ t0 (σ a) with hFdef
  have hσ0 : HasStrictFDerivAt σ Dσ 0 :=
    (hσ.contDiffAt (hUo.mem_nhds h0U)).hasStrictFDerivAt le_rfl
  set D : E1 →L[ℝ] E1 × E2 := M.comp Dσ with hDdef
  have hF : HasStrictFDerivAt F D 0 := hGd.comp (0 : E1) hσ0
  set D1 : E1 →L[ℝ] E1 := (ContinuousLinearMap.fst ℝ E1 E2).comp D with hD1def
  have hDcone : ∀ v, ‖(D v).2‖ ≤ 1 / 4 * ‖(D v).1‖ := by
    intro v
    have h := hcone (W (Dσ v)) (hW (Dσ v)) (by rw [hW0]; exact ⟨v, rfl⟩) t0 le_rfl
    exact h
  have hD1inj : Function.Injective D1 := by
    refine (injective_iff_map_eq_zero D1).2 fun v hv => ?_
    have h1 : (D v).1 = 0 := hv
    have h2 : (D v).2 = 0 := by
      have h := hDcone v
      rw [h1, norm_zero, mul_zero] at h
      exact norm_le_zero_iff.1 h
    have h3 : W (Dσ v) t0 = 0 := by
      change D v = 0
      exact Prod.ext h1 h2
    have h4 := LSol.zero_back hLK (hW (Dσ v)) ht0 h3
    rw [hW0] at h4
    refine htr v (fun _ => 0) (fun t _ => ?_) h4.symm tendsto_const_nhds
    exact (hasDerivWithinAt_const t (Ici (0 : ℝ)) (0 : E1 × E2)).congr_deriv (by simp)
  let e1 : E1 ≃L[ℝ] E1 :=
    (LinearEquiv.ofInjectiveEndo (D1 : E1 →ₗ[ℝ] E1) hD1inj).toContinuousLinearEquiv
  have he1 : (e1 : E1 →L[ℝ] E1) = D1 := by
    ext v
    rfl
  set F1 : E1 → E1 := fun a => (F a).1 with hF1def
  have hF1 : HasStrictFDerivAt F1 (e1 : E1 →L[ℝ] E1) 0 := by
    rw [he1]
    exact (ContinuousLinearMap.fst ℝ E1 E2).hasStrictFDerivAt.comp (0 : E1) hF
  set inv : E1 → E1 := hF1.localInverse F1 e1 0 with hinvdef
  set q : E1 := F1 0 with hqdef
  have hinvq : inv q = 0 := hF1.localInverse_apply_image
  have hinvd : HasStrictFDerivAt inv (e1.symm : E1 →L[ℝ] E1) q := hF1.to_localInverse
  set h : E1 → E2 := fun x => (F (inv x)).2 with hhdef
  have hhd : HasStrictFDerivAt h
      (((ContinuousLinearMap.snd ℝ E1 E2).comp D).comp (e1.symm : E1 →L[ℝ] E1)) q := by
    have h1 : HasStrictFDerivAt F D (inv q) := by
      rw [hinvq]
      exact hF
    exact ((ContinuousLinearMap.snd ℝ E1 E2).hasStrictFDerivAt.comp (inv q) h1).comp q hinvd
  have hhn : ‖((ContinuousLinearMap.snd ℝ E1 E2).comp D).comp (e1.symm : E1 →L[ℝ] E1)‖₊ <
      (1 / 2 : ℝ≥0) := by
    have h1 : ‖((ContinuousLinearMap.snd ℝ E1 E2).comp D).comp (e1.symm : E1 →L[ℝ] E1)‖ ≤
        1 / 4 := by
      refine ContinuousLinearMap.opNorm_le_bound _ (by norm_num) fun x => ?_
      change ‖(D (e1.symm x)).2‖ ≤ _
      have h2 : (D (e1.symm x)).1 = x := e1.apply_symm_apply x
      have h3 := hDcone (e1.symm x)
      rwa [h2] at h3
    rw [← NNReal.coe_lt_coe, coe_nnnorm]
    refine h1.trans_lt ?_
    push_cast
    norm_num
  obtain ⟨s, hs, hlip⟩ := hhd.exists_lipschitzOnWith_of_nnnorm_lt _ hhn
  have hinvt : Tendsto inv (𝓝 q) (𝓝 0) := hF1.localInverse_tendsto
  have hgood : ∀ᶠ x in 𝓝 q, x ∈ s ∧ F1 (inv x) = x ∧ inv x ∈ U ∧ ‖inv x‖ ≤ κ := by
    have h1 : ∀ᶠ x in 𝓝 q, F1 (inv x) = x := hF1.eventually_right_inverse
    have h2 : ∀ᶠ x in 𝓝 q, inv x ∈ U := hinvt.eventually (hUo.mem_nhds h0U)
    have h3 : ∀ᶠ x in 𝓝 q, ‖inv x‖ ≤ κ := by
      have h4 := hinvt.eventually (Metric.closedBall_mem_nhds (0 : E1) hκ)
      exact h4.mono fun x hx => mem_closedBall_zero_iff.1 hx
    have h5 : ∀ᶠ x in 𝓝 q, x ∈ s := hs
    filter_upwards [h5, h1, h2, h3] with x a b c d using ⟨a, b, c, d⟩
  obtain ⟨r, hr, hball⟩ := Metric.nhds_basis_closedBall.mem_iff.1 hgood
  have hsmall : ∀ᶠ a in 𝓝 (0 : E1), a ∈ U ∧ F1 a ∈ Metric.closedBall q r ∧ inv (F1 a) = a ∧
      ‖a‖ ≤ κ := by
    have h1 : ∀ᶠ a in 𝓝 (0 : E1), a ∈ U := hUo.mem_nhds h0U
    have h2 : ∀ᶠ a in 𝓝 (0 : E1), F1 a ∈ Metric.closedBall q r :=
      (hF1.hasFDerivAt.continuousAt.tendsto).eventually (Metric.closedBall_mem_nhds q hr)
    have h3 : ∀ᶠ a in 𝓝 (0 : E1), inv (F1 a) = a := hF1.eventually_left_inverse
    have h4 : ∀ᶠ a in 𝓝 (0 : E1), ‖a‖ ≤ κ := by
      have h5 := Metric.closedBall_mem_nhds (0 : E1) hκ
      exact Filter.mem_of_superset h5 fun a ha => mem_closedBall_zero_iff.1 ha
    filter_upwards [h1, h2, h3, h4] with a b c d e using ⟨b, c, d, e⟩
  obtain ⟨κ0, hκ0, hsm⟩ := Metric.nhds_basis_closedBall.mem_iff.1 hsmall
  -- the disk as a global graph
  obtain ⟨π, hπL, hπr, hπid⟩ := exists_retraction (F := E1) r hr
  have hmemq : ∀ x, q + π (x - q) ∈ Metric.closedBall q r := by
    intro x
    rw [Metric.mem_closedBall, dist_eq_norm, add_sub_cancel_left]
    exact hπr _
  set G1 : E1 → E2 := fun x => h (q + π (x - q)) with hG1def
  have hG1 : ∀ x x', ‖G1 x - G1 x'‖ ≤ ‖x - x'‖ := by
    intro x x'
    have h1 := hlip.dist_le_mul _ (hball (hmemq x)).1 _ (hball (hmemq x')).1
    have h2 := hπL.dist_le_mul (x - q) (x' - q)
    rw [dist_eq_norm, dist_eq_norm] at h1 h2
    rw [add_sub_add_left_eq_sub] at h1
    rw [sub_sub_sub_cancel_right] at h2
    push_cast at h1 h2
    change ‖h (q + π (x - q)) - h (q + π (x' - q))‖ ≤ _
    linarith
  have hG1h : ∀ x ∈ Metric.closedBall q r, G1 x = h x := by
    intro x hx
    rw [Metric.mem_closedBall, dist_eq_norm] at hx
    change h (q + π (x - q)) = h x
    rw [hπid _ hx, add_sub_cancel]
  have hdisk : ∀ a, ‖a‖ ≤ κ0 → a ∈ U ∧ F1 a ∈ Metric.closedBall q r ∧ (F a).2 = G1 (F1 a) ∧
      ‖a‖ ≤ κ := by
    intro a ha
    obtain ⟨b, c, d, e⟩ := hsm (mem_closedBall_zero_iff.2 ha)
    refine ⟨b, c, ?_, e⟩
    rw [hG1h _ c]
    change (F a).2 = (F (inv (F1 a))).2
    rw [d]
  set p : E1 × E2 := F 0 with hpdef
  have hpG : p.2 = G1 p.1 := (hdisk 0 (by rw [norm_zero]; exact hκ0.le)).2.2.1
  -- the orbit of `p`
  have hpT : ∀ T, 0 ≤ T → Φ T p = Φ (T + t0) (σ 0) := fun T hT => (hsemi (σ 0) t0 T hT).symm
  have hplim : Tendsto (fun T => ‖Φ T p‖) atTop (𝓝 0) := by
    have h1 : Tendsto (fun T => Φ (T + t0) (σ 0)) atTop (𝓝 0) :=
      hlim.comp (tendsto_atTop_add_const_right _ t0 tendsto_id)
    have h2 := h1.norm
    rw [norm_zero] at h2
    refine h2.congr' ?_
    filter_upwards [eventually_ge_atTop (0 : ℝ)] with T hT
    rw [hpT T hT]
  have hexp : Tendsto (fun T : ℝ => 2 * (ρ + 1) * Real.exp (-(μ / 2) * T)) atTop (𝓝 0) := by
    have h1 : Tendsto (fun T : ℝ => -(μ / 2) * T) atTop atBot :=
      tendsto_id.const_mul_atTop_of_neg (by linarith : -(μ / 2) < 0)
    have h2 := (Real.tendsto_exp_atBot.comp h1).const_mul (2 * (ρ + 1))
    rw [mul_zero] at h2
    exact h2
  obtain ⟨T, hT2, hTp, hTe⟩ : ∃ T, 2 / μ ≤ T ∧ ‖Φ T p‖ ≤ min 1 (η / 3) ∧
      2 * (ρ + 1) * Real.exp (-(μ / 2) * T) ≤ r := by
    have h1 := hplim.eventually (ge_mem_nhds (lt_min one_pos (by positivity : 0 < η / 3)))
    have h2 := hexp.eventually (ge_mem_nhds hr)
    exact ((eventually_ge_atTop (2 / μ)).and (h1.and h2)).exists
  have hT0 : 0 ≤ T := le_trans (by positivity) hT2
  -- the boundary value problems
  let S : E1 → Local.Sys E1 E2 := fun y => ⟨A1, A2, g, G1, fun _ => y⟩
  have hS : ∀ y, (S y).Hyp μ := fun y =>
    { pos := hμ
      hA1 := hA1
      hA2 := hA2
      hg := hgL'
      hg0 := hg0
      hG1 := hG1
      hG2 := fun x x' => by
        change ‖y - y‖ ≤ ‖x - x'‖
        rw [sub_self, norm_zero]
        exact norm_nonneg _ }
  choose z hz hz0 hz1 using fun y => Local.Sys.exists_bvp (hS y) hT2
  set G : E1 → E2 := fun y => (z y T).2 with hGdef
  have horb : ∀ y x, (S y).Sol (fun s => Φ s x) (Icc 0 T) := fun y x s _ =>
    (hflow x s).hasDerivWithinAt
  -- the cone condition
  have hcone2 : ∀ x x' : ℝ → E1 × E2,
      (∀ t ∈ Icc 0 T, HasDerivWithinAt x (V (x t)) (Icc 0 T) t) →
      (∀ t ∈ Icc 0 T, HasDerivWithinAt x' (V (x' t)) (Icc 0 T) t) →
      ‖(x 0 - x' 0).2‖ ≤ ‖(x 0 - x' 0).1‖ → ‖(x T - x' T).2‖ ≤ ‖(x T - x' T).1‖ :=
    fun x x' hx hx' h0 => cone_forward A1 A2 g μ hμ hA1 hA2 hgL' T hT0 x x' hx hx' h0
  have hGL : LipschitzWith 1 G := by
    refine LipschitzWith.of_dist_le_mul fun y y' => ?_
    rw [dist_eq_norm, dist_eq_norm, NNReal.coe_one, one_mul]
    have h := hcone2 (z y) (z y') (hz y) (hz y') (by
      change ‖(z y 0).2 - (z y' 0).2‖ ≤ ‖(z y 0).1 - (z y' 0).1‖
      rw [hz0 y, hz0 y']
      exact hG1 _ _)
    have h1 : (z y T - z y' T).1 = y - y' := by
      change (z y T).1 - (z y' T).1 = _
      rw [hz1 y, hz1 y']
    rwa [h1] at h
  have hTt : 0 ≤ T + t0 := add_nonneg hT0 ht0
  have hσT : ‖Φ (T + t0) (σ 0)‖ ≤ η / 3 := by
    rw [← hpT T hT0]
    exact hTp.trans (min_le_right _ _)
  -- the graph over the ball
  have hcover : ∀ y : E1, ‖y‖ ≤ ρ → ∃ a ∈ U, ‖a‖ ≤ κ ∧ Φ (T + t0) (σ a) = (y, G y) := by
    intro y hy
    have hw := Local.Sys.weighted (hS y) hT0 (hz y) (horb y p) (hz0 y)
      (by rw [hΦ0]; exact hpG) 0 (left_mem_Icc.2 hT0)
    rw [hΦ0, sub_zero] at hw
    have h1 : ‖(z y T - Φ T p).1‖ ≤ ρ + 1 := by
      change ‖(z y T).1 - (Φ T p).1‖ ≤ _
      rw [hz1 y]
      refine (norm_sub_le _ _).trans (add_le_add hy ?_)
      exact (norm_fst_le _).trans (hTp.trans (min_le_left _ _))
    have h2 : ‖z y 0 - p‖ ≤ r := by
      refine hw.trans (le_trans ?_ hTe)
      exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left h1 zero_le_two)
        (Real.exp_pos _).le
    have h3 : (z y 0).1 ∈ Metric.closedBall q r := by
      rw [Metric.mem_closedBall, dist_eq_norm]
      exact (norm_fst_le (z y 0 - p)).trans h2
    obtain ⟨-, h4, h5, h6⟩ := hball h3
    set a := inv (z y 0).1 with ha
    have h7 : F a = z y 0 := by
      refine Prod.ext h4 ?_
      rw [hz0 y]
      change (F a).2 = G1 (z y 0).1
      rw [hG1h _ h3]
    refine ⟨a, h5, h6, ?_⟩
    have h8 := huniq (z y) T (hz y) T (right_mem_Icc.2 hT0)
    rw [← h7] at h8
    rw [hsemi (σ a) t0 T hT0]
    change Φ T (F a) = _
    rw [← h8]
    exact Prod.ext (hz1 y) rfl
  -- the flowed small parameters
  have hcont : ContinuousAt (fun a => Φ (T + t0) (σ a)) 0 := by
    have h1 : Continuous fun x : E1 × E2 => Φ (T + t0) x := by
      refine (LipschitzWith.of_dist_le_mul (K := (Real.exp (K * (T + t0))).toNNReal)
        fun x x' => ?_).continuous
      rw [dist_eq_norm, dist_eq_norm, Real.coe_toNNReal _ (Real.exp_pos _).le, mul_comm]
      exact hdep x x' _ hTt
    exact h1.continuousAt.comp hσ0.hasFDerivAt.continuousAt
  have hev : ∀ᶠ a in 𝓝 (0 : E1), ‖Φ (T + t0) (σ a)‖ ≤ ρ := by
    have h1 : ‖Φ (T + t0) (σ 0)‖ < ρ := by
      refine hσT.trans_lt ?_
      linarith
    exact hcont.norm.eventually (ge_mem_nhds h1)
  obtain ⟨κ1, hκ1, hsm1⟩ := Metric.nhds_basis_closedBall.mem_iff.1 hev
  refine ⟨T + t0, min κ (min κ0 κ1), G, hTt, lt_min hκ (lt_min hκ0 hκ1), min_le_left _ _, hGL,
    hσT.trans (by linarith), ?_, hcover, fun a ha => ?_⟩
  · have hw := Local.Sys.weighted (hS 0) hT0 (hz 0) (horb 0 p) (hz0 0)
      (by rw [hΦ0]; exact hpG) T (right_mem_Icc.2 hT0)
    rw [sub_self, mul_zero, Real.exp_zero, mul_one] at hw
    have h1 : ‖(z 0 T - Φ T p).1‖ ≤ ‖Φ T p‖ := by
      change ‖(z 0 T).1 - (Φ T p).1‖ ≤ _
      rw [hz1 0]
      change ‖(0 : E1) - (Φ T p).1‖ ≤ _
      rw [zero_sub, norm_neg]
      exact norm_fst_le _
    have h2 : ‖z 0 T‖ ≤ 3 * ‖Φ T p‖ := by
      have h3 := norm_sub_norm_le (z 0 T) (Φ T p)
      linarith
    have h4 := hTp.trans (min_le_right _ _)
    change ‖(z 0 T).2‖ ≤ η
    exact (norm_snd_le _).trans (h2.trans (by linarith))
  · have ha0 : ‖a‖ ≤ κ0 := ha.trans ((min_le_right _ _).trans (min_le_left _ _))
    have ha1 : ‖a‖ ≤ κ1 := ha.trans ((min_le_right _ _).trans (min_le_right _ _))
    obtain ⟨h1, h2, h3, -⟩ := hdisk a ha0
    refine ⟨h1, (norm_fst_le _).trans (hsm1 (mem_closedBall_zero_iff.2 ha1)), ?_⟩
    set x : ℝ → E1 × E2 := fun s => Φ s (F a) with hx
    have hxT : x T = Φ (T + t0) (σ a) := (hsemi (σ a) t0 T hT0).symm
    set y := (x T).1 with hy
    have htp := Local.Sys.two_point (hS y) hT2 (horb y (F a)) (hz y) T (right_mem_Icc.2 hT0)
    have e0 : ((Φ 0 (F a)).2 - (S y).G1 (Φ 0 (F a)).1) = 0 := by
      rw [hΦ0]
      exact sub_eq_zero.2 h3
    have e0' : (z y 0).2 - (S y).G1 (z y 0).1 = 0 := sub_eq_zero.2 (hz0 y)
    have e1 : (Φ T (F a)).1 - (S y).G2 (Φ T (F a)).2 = 0 := by
      change (Φ T (F a)).1 - y = 0
      exact sub_eq_zero.2 rfl
    have e1' : (z y T).1 - (S y).G2 (z y T).2 = 0 := sub_eq_zero.2 (hz1 y)
    rw [e0, e0', e1, e1'] at htp
    simp only [sub_self, norm_zero, add_zero, mul_zero, norm_le_zero_iff, sub_eq_zero] at htp
    rw [← hxT]
    change (x T).2 = (z (x T).1 T).2
    rw [← hy]
    exact congrArg Prod.snd htp

end ImplicitAtlas.Impl.Full.MC.BrokenPairAtlas.Glue.Graph
