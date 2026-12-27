import Mathlib

/-!
# Limits of maps with uniformly bounded derivatives

A uniformly convergent sequence of smooth maps on a disc with uniform bounds on
all derivatives has a smooth limit on the smaller discs, and the first
derivatives converge. The derivatives are shown to be uniformly Cauchy by an
interpolation inequality.
-/

noncomputable section
open scoped ContDiff Topology
open Filter Metric Set

namespace ImplicitAtlas.Impl.Full.GW.GromovLocal.Interior

theorem norm_fderiv_le_interpolation {F V : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    [NormedAddCommGroup V] [NormedSpace ℝ V] {G : F → V} {w : F} {δ a L : ℝ} (hδ : 0 < δ)
    (hL : 0 ≤ L) (hG : ∀ y ∈ closedBall w δ, DifferentiableAt ℝ G y)
    (hGa : ∀ y ∈ closedBall w δ, ‖G y‖ ≤ a)
    (hlip : ∀ y ∈ closedBall w δ, ‖fderiv ℝ G y - fderiv ℝ G w‖ ≤ L * ‖y - w‖) :
    ‖fderiv ℝ G w‖ ≤ 2 * a / δ + L * δ := by
  have hw : w ∈ closedBall w δ := mem_closedBall_self hδ.le
  have ha : 0 ≤ a := (norm_nonneg _).trans (hGa w hw)
  set D := fderiv ℝ G w with hD
  have hH : ∀ y ∈ closedBall w δ,
      HasFDerivAt (fun y => G y - D y) (fderiv ℝ G y - D) y := fun y hy =>
    (hG y hy).hasFDerivAt.sub D.hasFDerivAt
  have hmv : ∀ y ∈ closedBall w δ, ‖(G y - D y) - (G w - D w)‖ ≤ L * δ * ‖y - w‖ := by
    intro y hy
    refine Convex.norm_image_sub_le_of_norm_fderiv_le (f := fun y => G y - D y)
      (fun x hx => (hH x hx).differentiableAt) (fun x hx => ?_) (convex_closedBall w δ) hw hy
    rw [(hH x hx).fderiv]
    refine (hlip x hx).trans (mul_le_mul_of_nonneg_left ?_ hL)
    rwa [← dist_eq_norm]
  refine D.opNorm_le_bound (add_nonneg (div_nonneg (by linarith) hδ.le)
    (mul_nonneg hL hδ.le)) fun v => ?_
  rcases eq_or_ne v 0 with rfl | hv
  · simp
  have hv0 : 0 < ‖v‖ := norm_pos_iff.mpr hv
  set t : ℝ := δ / ‖v‖ with ht
  have ht0 : 0 < t := div_pos hδ hv0
  set y := w + t • v with hy
  have hyw : ‖y - w‖ = δ := by
    rw [hy, add_sub_cancel_left, norm_smul, Real.norm_of_nonneg ht0.le, ht,
      div_mul_cancel₀ _ hv0.ne']
  have hym : y ∈ closedBall w δ := by
    rw [mem_closedBall, dist_eq_norm, hyw]
  have e : t • D v = (G y - G w) - ((G y - D y) - (G w - D w)) := by
    have h1 : D y = D w + t • D v := by rw [hy, map_add, map_smul]
    rw [h1]; abel
  have h2 : t * ‖D v‖ ≤ 2 * a + L * δ * δ := by
    have h3 : ‖t • D v‖ = t * ‖D v‖ := by rw [norm_smul, Real.norm_of_nonneg ht0.le]
    rw [← h3, e]
    refine (norm_sub_le _ _).trans (add_le_add ?_ ?_)
    · exact (norm_sub_le _ _).trans (by linarith [hGa y hym, hGa w hw])
    · exact (hmv y hym).trans_eq (by rw [hyw])
  have h4 : ‖D v‖ ≤ (2 * a + L * δ * δ) / t := by
    rw [le_div_iff₀ ht0, mul_comm]; exact h2
  refine h4.trans_eq ?_
  rw [ht]
  field_simp

theorem smooth_limit {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V] [CompleteSpace V]
    (f : ℕ → ℂ → V) (g : ℂ → V) (z : ℂ) (R : ℝ) (hR : 0 < R)
    (hf : ∀ k, ContDiffOn ℝ ∞ (f k) (ball z R))
    (hb : ∀ m : ℕ, ∃ B : ℝ, ∀ k, ∀ w ∈ ball z R, ‖iteratedFDeriv ℝ m (f k) w‖ ≤ B)
    (hg : TendstoUniformlyOn f g atTop (ball z R)) :
    ContDiffOn ℝ ∞ g (ball z (R / 2)) ∧ ∀ w ∈ ball z (R / 2),
      Tendsto (fun k => fderiv ℝ (f k) w) atTop (𝓝 (fderiv ℝ g w)) := by
  have hat : ∀ k, ∀ w ∈ ball z R, ContDiffAt ℝ ∞ (f k) w := fun k w hw =>
    (hf k).contDiffAt (isOpen_ball.mem_nhds hw)
  have hdiff : ∀ (k m : ℕ), ∀ w ∈ ball z R,
      DifferentiableAt ℝ (iteratedFDeriv ℝ m (f k)) w := by
    intro k m w hw
    have h := (hat k w hw).iteratedFDeriv_right (m := 1) (i := m)
      (by exact_mod_cast le_top)
    exact h.differentiableAt le_rfl
  have hsucc : ∀ (k m : ℕ) (w : ℂ), fderiv ℝ (iteratedFDeriv ℝ m (f k)) w =
      continuousMultilinearCurryLeftEquiv ℝ (fun _ : Fin (m + 1) => ℂ) V
        (iteratedFDeriv ℝ (m + 1) (f k) w) := by
    intro k m w
    rw [iteratedFDeriv_succ_eq_comp_left]
    exact (LinearIsometryEquiv.apply_symm_apply _ _).symm
  have hcauchy : ∀ m : ℕ, ∀ r < R,
      UniformCauchySeqOn (fun k => iteratedFDeriv ℝ m (f k)) atTop (ball z r) := by
    intro m
    induction m with
    | zero =>
      intro r hr
      rw [Metric.uniformCauchySeqOn_iff]
      intro ε hε
      obtain ⟨N, hN⟩ := Metric.uniformCauchySeqOn_iff.mp hg.uniformCauchySeqOn ε hε
      refine ⟨N, fun a ha b hb w hw => ?_⟩
      rw [iteratedFDeriv_zero_eq_comp, iteratedFDeriv_zero_eq_comp]
      show dist ((continuousMultilinearCurryFin0 ℝ ℂ V).symm (f a w))
        ((continuousMultilinearCurryFin0 ℝ ℂ V).symm (f b w)) < ε
      rw [LinearIsometryEquiv.dist_map]
      exact hN a ha b hb w (ball_subset_ball hr.le hw)
    | succ m ih =>
      intro r hr
      rw [Metric.uniformCauchySeqOn_iff]
      intro ε hε
      obtain ⟨B, hB⟩ := hb (m + 2)
      set B' := max B 0 with hB'
      have hB'0 : 0 ≤ B' := le_max_right _ _
      set r' := (max r 0 + R) / 2 with hr'
      have hmax : max r 0 < R := max_lt hr hR
      have hr'R : r' < R := by rw [hr']; linarith
      have hrr' : r < r' := by rw [hr']; linarith [le_max_left r 0]
      set δ : ℝ := min ((r' - r) / 2) (ε / (4 * (2 * B' + 1))) with hδ
      have hδ0 : 0 < δ := lt_min (by linarith) (div_pos hε (by positivity))
      have hδ1 : δ ≤ (r' - r) / 2 := min_le_left _ _
      have hδ2 : δ ≤ ε / (4 * (2 * B' + 1)) := min_le_right _ _
      obtain ⟨N, hN⟩ := Metric.uniformCauchySeqOn_iff.mp (ih r' hr'R) (ε * δ / 8)
        (by positivity)
      refine ⟨N, fun a ha b hb' w hw => ?_⟩
      have hsub : closedBall w δ ⊆ ball z r' := by
        intro y hy
        rw [mem_ball]
        rw [mem_closedBall] at hy
        rw [mem_ball] at hw
        linarith [dist_triangle y w z]
      have hsubR : closedBall w δ ⊆ ball z R := hsub.trans (ball_subset_ball hr'R.le)
      set G := fun y => iteratedFDeriv ℝ m (f a) y - iteratedFDeriv ℝ m (f b) y with hG
      have hGf : ∀ y ∈ closedBall w δ, fderiv ℝ G y =
          continuousMultilinearCurryLeftEquiv ℝ (fun _ : Fin (m + 1) => ℂ) V
            (iteratedFDeriv ℝ (m + 1) (f a) y - iteratedFDeriv ℝ (m + 1) (f b) y) := by
        intro y hy
        rw [hG, fderiv_sub (hdiff a m y (hsubR hy)) (hdiff b m y (hsubR hy)), hsucc, hsucc,
          LinearIsometryEquiv.map_sub]
      have hwm : w ∈ closedBall w δ := mem_closedBall_self hδ0.le
      have hlipD : ∀ k, ∀ y ∈ closedBall w δ,
          ‖iteratedFDeriv ℝ (m + 1) (f k) y - iteratedFDeriv ℝ (m + 1) (f k) w‖ ≤
            B' * ‖y - w‖ := by
        intro k y hy
        refine Convex.norm_image_sub_le_of_norm_fderiv_le
          (fun x hx => hdiff k (m + 1) x (hsubR hx)) (fun x hx => ?_) (convex_closedBall w δ)
          hwm hy
        rw [norm_fderiv_iteratedFDeriv]
        exact (hB k x (hsubR hx)).trans (le_max_left _ _)
      have hmain := norm_fderiv_le_interpolation (G := G) (w := w) (δ := δ) (a := ε * δ / 8)
        (L := 2 * B') hδ0 (by positivity)
        (fun y hy => (hdiff a m y (hsubR hy)).sub (hdiff b m y (hsubR hy)))
        (fun y hy => by
          have h := hN a ha b hb' y (hsub hy)
          rw [dist_eq_norm] at h
          exact h.le)
        (fun y hy => by
          rw [hGf y hy, hGf w hwm, ← LinearIsometryEquiv.map_sub, LinearIsometryEquiv.norm_map]
          have h1 := hlipD a y hy
          have h2 := hlipD b y hy
          have e : (iteratedFDeriv ℝ (m + 1) (f a) y - iteratedFDeriv ℝ (m + 1) (f b) y) -
              (iteratedFDeriv ℝ (m + 1) (f a) w - iteratedFDeriv ℝ (m + 1) (f b) w) =
              (iteratedFDeriv ℝ (m + 1) (f a) y - iteratedFDeriv ℝ (m + 1) (f a) w) -
              (iteratedFDeriv ℝ (m + 1) (f b) y - iteratedFDeriv ℝ (m + 1) (f b) w) := by abel
          rw [e]
          exact (norm_sub_le _ _).trans (by linarith))
      rw [hGf w hwm, LinearIsometryEquiv.norm_map, ← dist_eq_norm] at hmain
      refine hmain.trans_lt ?_
      have h1 : 2 * (ε * δ / 8) / δ = ε / 4 := by field_simp; ring
      have h2 : 2 * B' * δ ≤ ε / 4 := by
        calc 2 * B' * δ ≤ (2 * B' + 1) * (ε / (4 * (2 * B' + 1))) :=
              mul_le_mul (by linarith) hδ2 hδ0.le (by positivity)
          _ = ε / 4 := by
              have : 2 * B' + 1 ≠ 0 := by positivity
              field_simp; ring
      rw [h1]; linarith
  set r : ℝ := 3 * R / 4 with hr
  have hrR : r < R := by rw [hr]; linarith
  have h2r : ball z (R / 2) ⊆ ball z r := ball_subset_ball (by rw [hr]; linarith)
  have hrsub : ball z r ⊆ ball z R := ball_subset_ball hrR.le
  set P : (m : ℕ) → ℂ → ContinuousMultilinearMap ℝ (fun _ : Fin m => ℂ) V := fun m w =>
    limUnder atTop (fun k => iteratedFDeriv ℝ m (f k) w) with hP
  have hPt : ∀ m, ∀ w ∈ ball z r,
      Tendsto (fun k => iteratedFDeriv ℝ m (f k) w) atTop (𝓝 (P m w)) := fun m w hw =>
    ((hcauchy m r hrR).cauchySeq hw).tendsto_limUnder
  have hPu : ∀ m, TendstoUniformlyOn (fun k => iteratedFDeriv ℝ m (f k)) (P m) atTop
      (ball z r) := fun m => (hcauchy m r hrR).tendstoUniformlyOn_of_tendsto (hPt m)
  have hPd : ∀ m, ∀ w ∈ ball z r, HasFDerivAt (P m)
      (continuousMultilinearCurryLeftEquiv ℝ (fun _ : Fin (m + 1) => ℂ) V (P (m + 1) w)) w := by
    intro m w hw
    refine hasFDerivAt_of_tendstoUniformlyOn (l := atTop) (s := ball z r)
      (f := fun k => iteratedFDeriv ℝ m (f k))
      (f' := fun k x => continuousMultilinearCurryLeftEquiv ℝ (fun _ : Fin (m + 1) => ℂ) V
        (iteratedFDeriv ℝ (m + 1) (f k) x))
      (g' := fun x => continuousMultilinearCurryLeftEquiv ℝ (fun _ : Fin (m + 1) => ℂ) V
        (P (m + 1) x))
      isOpen_ball ?_ (fun k x hx => ?_) (fun x hx => hPt m x hx) hw
    · exact (continuousMultilinearCurryLeftEquiv ℝ
        (fun _ : Fin (m + 1) => ℂ) V).isometry.uniformContinuous.comp_tendstoUniformlyOn (hPu (m + 1))
    · have h := (hdiff k m x (hrsub hx)).hasFDerivAt
      rwa [hsucc] at h
  have hg' : ∀ w ∈ ball z r, Tendsto (fun k => f k w) atTop (𝓝 (g w)) := fun w hw =>
    hg.tendsto_at (hrsub hw)
  have h0 : ∀ w ∈ ball z r, P 0 w = (continuousMultilinearCurryFin0 ℝ ℂ V).symm (g w) := by
    intro w hw
    refine tendsto_nhds_unique (hPt 0 w hw) ?_
    have h := ((continuousMultilinearCurryFin0 ℝ ℂ V).symm.continuous.tendsto (g w)).comp
      (hg' w hw)
    exact h.congr fun k => by rw [iteratedFDeriv_zero_eq_comp]; rfl
  have htaylor : HasFTaylorSeriesUpToOn ∞ g (fun x m => P m x) (ball z r) := by
    refine ⟨fun x hx => ?_, fun m _ x hx => ?_, fun m _ x hx => ?_⟩
    · show (P 0 x).curry0 = g x
      rw [h0 x hx]; rfl
    · exact (hPd m x hx).hasFDerivWithinAt
    · exact (hPd m x hx).continuousAt.continuousWithinAt
  refine ⟨(htaylor.contDiffOn).mono h2r, fun w hw => ?_⟩
  have hw' := h2r hw
  have hder : HasFDerivAt g (continuousMultilinearCurryFin1 ℝ ℂ V (P 1 w)) w := by
    refine hasFDerivAt_of_tendstoUniformlyOn (l := atTop) (s := ball z r) (f := f)
      (f' := fun k x => continuousMultilinearCurryFin1 ℝ ℂ V (iteratedFDeriv ℝ 1 (f k) x))
      (g' := fun x => continuousMultilinearCurryFin1 ℝ ℂ V (P 1 x))
      isOpen_ball ?_ (fun k x hx => ?_) hg' hw'
    · exact (continuousMultilinearCurryFin1 ℝ ℂ V).isometry.uniformContinuous.comp_tendstoUniformlyOn
        (hPu 1)
    · have e : continuousMultilinearCurryFin1 ℝ ℂ V (iteratedFDeriv ℝ 1 (f k) x) =
          fderiv ℝ (f k) x := by
        ext v
        simp [iteratedFDeriv_one_apply] <;> rfl
      dsimp only
      rw [e]
      exact ((hat k x (hrsub hx)).differentiableAt (by exact_mod_cast le_top)).hasFDerivAt
  rw [hder.fderiv]
  have h := ((continuousMultilinearCurryFin1 ℝ ℂ V).continuous.tendsto (P 1 w)).comp
    (hPt 1 w hw')
  refine h.congr fun k => ?_
  ext v
  simp [iteratedFDeriv_one_apply] <;> rfl

end ImplicitAtlas.Impl.Full.GW.GromovLocal.Interior
