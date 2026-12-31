import Mathlib

/-!
# Composition of a small perturbation with a fixed smooth map

If `g` stays close to a point of the domain of `Ψ` and the jets of `g - z` of order at most `m`
are small, then the `m`-th derivative of `Ψ ∘ g - Ψ z` is small, linearly in the size of the
jets.
-/

namespace ImplicitAtlas.Impl.Full.GW.AtlasRegularity.GeometricFamily.Tails

open Set Metric
open scoped ContDiff Topology Nat

variable {E F H G W : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [NormedAddCommGroup H] [NormedSpace ℝ H]
  [NormedAddCommGroup G] [NormedSpace ℝ G] [NormedAddCommGroup W] [NormedSpace ℝ W]

lemma norm_iteratedFDeriv_prodMk_le {f : E → F} {g : E → H} {s : Set E} (hs : IsOpen s)
    (hf : ContDiffOn ℝ ∞ f s) (hg : ContDiffOn ℝ ∞ g s) {x : E} (hx : x ∈ s) (n : ℕ) :
    ‖iteratedFDeriv ℝ n (fun y => (f y, g y)) x‖ ≤
      max ‖iteratedFDeriv ℝ n f x‖ ‖iteratedFDeriv ℝ n g x‖ := by
  have hp : ContDiffOn ℝ ∞ (fun y => (f y, g y)) s := hf.prod hg
  have h1 := (ContinuousLinearMap.fst ℝ F H).iteratedFDerivWithin_comp_left (hp x hx)
    hs.uniqueDiffOn hx (i := n) (by exact_mod_cast le_top)
  have h2 := (ContinuousLinearMap.snd ℝ F H).iteratedFDerivWithin_comp_left (hp x hx)
    hs.uniqueDiffOn hx (i := n) (by exact_mod_cast le_top)
  have e1 : (ContinuousLinearMap.fst ℝ F H ∘ fun y => (f y, g y)) = f := rfl
  have e2 : (ContinuousLinearMap.snd ℝ F H ∘ fun y => (f y, g y)) = g := rfl
  rw [e1, iteratedFDerivWithin_of_isOpen n hs hx, iteratedFDerivWithin_of_isOpen n hs hx] at h1
  rw [e2, iteratedFDerivWithin_of_isOpen n hs hx, iteratedFDerivWithin_of_isOpen n hs hx] at h2
  refine ContinuousMultilinearMap.opNorm_le_bound (le_max_of_le_left (norm_nonneg _))
    fun v => ?_
  have a1 : (iteratedFDeriv ℝ n (fun y => (f y, g y)) x v).1 = iteratedFDeriv ℝ n f x v := by
    rw [h1]; rfl
  have a2 : (iteratedFDeriv ℝ n (fun y => (f y, g y)) x v).2 = iteratedFDeriv ℝ n g x v := by
    rw [h2]; rfl
  rw [Prod.norm_def, a1, a2]
  have hv : 0 ≤ ∏ i, ‖v i‖ := Finset.prod_nonneg fun _ _ => norm_nonneg _
  exact max_le
    ((ContinuousMultilinearMap.le_opNorm _ _).trans
      (mul_le_mul_of_nonneg_right (le_max_left _ _) hv))
    ((ContinuousMultilinearMap.le_opNorm _ _).trans
      (mul_le_mul_of_nonneg_right (le_max_right _ _) hv))

lemma iteratedFDeriv_succ_sub_const (g : E → W) (c : W) (k : ℕ) :
    iteratedFDeriv ℝ (k+1) (fun y => g y - c) = iteratedFDeriv ℝ (k+1) g := by
  have h : fderiv ℝ (fun y => g y - c) = fderiv ℝ g := funext fun y => fderiv_sub_const c
  funext x
  rw [iteratedFDeriv_succ_eq_comp_right, iteratedFDeriv_succ_eq_comp_right, Function.comp_apply,
    Function.comp_apply, h]

/-- A fixed smooth map turns small jets into small jets, linearly. -/
theorem compose_small [FiniteDimensional ℝ G] {Ψ : G → W} {O : Set G} (hO : IsOpen O)
    (hΨ : ContDiffOn ℝ ∞ Ψ O) {z0 : G} (hz0 : z0 ∈ O) (m : ℕ) :
    ∃ r > (0:ℝ), ∃ C ≥ (0:ℝ), ∀ (g : E → G) (s : Set E) (x : E) (z : G) (ε : ℝ),
      IsOpen s → ContDiffOn ℝ ∞ g s → x ∈ s → ‖z - z0‖ ≤ r → ‖g x - z0‖ ≤ r → 0 ≤ ε → ε ≤ r →
      (∀ j ≤ m, ‖iteratedFDeriv ℝ j (fun y => g y - z) x‖ ≤ ε) →
      ‖iteratedFDeriv ℝ m (fun y => Ψ (g y) - Ψ z) x‖ ≤ C * ε := by
  obtain ⟨r0, hr0, hb⟩ := Metric.isOpen_iff.1 hO z0 hz0
  set r : ℝ := min (r0 / 2) 1 with hr
  have hr' : 0 < r := lt_min (by linarith) zero_lt_one
  have hr1 : r ≤ 1 := min_le_right _ _
  have hK : closedBall z0 r ⊆ O := by
    intro w hw
    apply hb
    rw [mem_closedBall] at hw
    rw [mem_ball]
    have : r ≤ r0 / 2 := min_le_left _ _
    linarith
  have hcpt : IsCompact (closedBall z0 r) := isCompact_closedBall _ _
  have hbd : ∀ k : ℕ, ∃ B : ℝ, ∀ w ∈ closedBall z0 r, ‖iteratedFDeriv ℝ k Ψ w‖ ≤ B := by
    intro k
    have hc : ContinuousOn (iteratedFDeriv ℝ k Ψ) O :=
      (hΨ.continuousOn_iteratedFDerivWithin (m := k) (by exact_mod_cast le_top)
        hO.uniqueDiffOn).congr fun w hw => (iteratedFDerivWithin_of_isOpen k hO hw).symm
    exact hcpt.exists_bound_of_continuousOn (hc.mono hK)
  choose Bf hBf using hbd
  set B : ℝ := ∑ k ∈ Finset.range (m + 2), |Bf k| with hBdef
  have hB0 : 0 ≤ B := Finset.sum_nonneg fun _ _ => abs_nonneg _
  have hB : ∀ k ≤ m + 1, ∀ w ∈ closedBall z0 r, ‖iteratedFDeriv ℝ k Ψ w‖ ≤ B := by
    intro k hk w hw
    have hk' : k ∈ Finset.range (m + 2) := Finset.mem_range.2 (by omega)
    exact (hBf k w hw).trans ((le_abs_self _).trans
      (Finset.single_le_sum (f := fun k => |Bf k|) (fun _ _ => abs_nonneg _) hk'))
  refine ⟨r, hr', (m ! : ℝ) * B + B, by positivity, ?_⟩
  intro g s x z ε hs hg hx hz hgx hε hεr hj
  have hzK : z ∈ closedBall z0 r := by rwa [mem_closedBall, dist_eq_norm]
  have hgK : g x ∈ closedBall z0 r := by rwa [mem_closedBall, dist_eq_norm]
  have hfact : (0:ℝ) ≤ (m ! : ℝ) * B := by positivity
  cases m with
  | zero =>
    rw [norm_iteratedFDeriv_zero]
    have h0 : ‖g x - z‖ ≤ ε := by
      have := hj 0 le_rfl
      rwa [norm_iteratedFDeriv_zero] at this
    have hd : ∀ w ∈ closedBall z0 r, DifferentiableAt ℝ Ψ w := fun w hw =>
      (hΨ.contDiffAt (hO.mem_nhds (hK hw))).differentiableAt (by exact_mod_cast le_top)
    have hf' : ∀ w ∈ closedBall z0 r, ‖fderiv ℝ Ψ w‖ ≤ B := by
      intro w hw
      rw [← norm_iteratedFDeriv_zero (𝕜 := ℝ) (f := fderiv ℝ Ψ), norm_iteratedFDeriv_fderiv]
      exact hB 1 (by omega) w hw
    have hmv := Convex.norm_image_sub_le_of_norm_fderiv_le hd hf' (convex_closedBall z0 r)
      hzK hgK
    refine hmv.trans ?_
    refine (mul_le_mul_of_nonneg_left h0 hB0).trans ?_
    exact mul_le_mul_of_nonneg_right (le_add_of_nonneg_left hfact) hε
  | succ k =>
    set s' : Set E := s ∩ g ⁻¹' O with hs'
    have hso : IsOpen s' := hg.continuousOn.isOpen_inter_preimage hs hO
    have hxs' : x ∈ s' := ⟨hx, hK hgK⟩
    have hg' : ContDiffOn ℝ ∞ g s' := hg.mono inter_subset_left
    have hmaps : MapsTo g s' O := fun y hy => hy.2
    set D : ℝ := ε ^ (((k+1 : ℕ) : ℝ)⁻¹) with hD
    have hD0 : 0 ≤ D := Real.rpow_nonneg hε _
    have hD1 : D ≤ 1 := Real.rpow_le_one hε (hεr.trans hr1) (by positivity)
    have hDm : D ^ (k+1) = ε := Real.rpow_inv_natCast_pow hε (Nat.succ_ne_zero k)
    have h1 := norm_iteratedFDerivWithin_comp_le (𝕜 := ℝ) (N := (∞ : WithTop ℕ∞)) (n := k+1)
      hΨ hg' (by exact_mod_cast le_top) hO.uniqueDiffOn hso.uniqueDiffOn hmaps hxs'
      (C := B) (D := D)
      (fun i hi => by
        rw [iteratedFDerivWithin_of_isOpen i hO (hmaps hxs')]
        exact hB i (by omega) _ hgK)
      (fun i hi1 hi => by
        rw [iteratedFDerivWithin_of_isOpen i hso hxs']
        have hie := hj i hi
        have hsub : iteratedFDeriv ℝ i (fun y => g y - z) x = iteratedFDeriv ℝ i g x := by
          cases i with
          | zero => omega
          | succ i => rw [iteratedFDeriv_succ_sub_const]
        rw [hsub] at hie
        refine hie.trans ?_
        calc ε = D ^ (k+1) := hDm.symm
          _ ≤ D ^ i := pow_le_pow_of_le_one hD0 hD1 hi)
    rw [iteratedFDerivWithin_of_isOpen (k+1) hso hxs', hDm] at h1
    rw [iteratedFDeriv_succ_sub_const (fun y => Ψ (g y))]
    refine h1.trans ?_
    exact mul_le_mul_of_nonneg_right (le_add_of_nonneg_right hB0) hε

end ImplicitAtlas.Impl.Full.GW.AtlasRegularity.GeometricFamily.Tails
