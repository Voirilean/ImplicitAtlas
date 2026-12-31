import Mathlib
import ImplicitAtlas.Impl.Full.GW.GromovLocal.Interior.Smooth

/-!
# Uniform jet estimates for the tails

Uniform bounds of all iterated derivatives are stable under pairing and composition.
A sequence with bounded jets whose values tend uniformly to zero has all jets tending
to zero on smaller balls.
-/

noncomputable section
open scoped ContDiff Topology Nat
open Filter Metric Set

namespace ImplicitAtlas.Impl.Full.GW.AtlasRegularity.GeometricFamily.Tails

variable {ι E F V : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F]
  [NormedSpace ℝ F] [NormedAddCommGroup V] [NormedSpace ℝ V] {l : Filter ι}

/-- Every iterated derivative is uniformly bounded on `s`, eventually along `l`. -/
def JetBounded (l : Filter ι) (f : ι → E → V) (s : Set E) : Prop :=
  ∀ m : ℕ, ∃ B : ℝ, ∀ᶠ i in l, ∀ w ∈ s, ‖iteratedFDeriv ℝ m (f i) w‖ ≤ B

/-- Every iterated derivative tends to zero uniformly on `s` along `l`. -/
def JetNull (l : Filter ι) (f : ι → E → V) (s : Set E) : Prop :=
  ∀ m : ℕ, ∀ ε > (0:ℝ), ∀ᶠ i in l, ∀ w ∈ s, ‖iteratedFDeriv ℝ m (f i) w‖ ≤ ε

theorem JetBounded.mono {f : ι → E → V} {s t : Set E} (h : JetBounded l f s) (ht : t ⊆ s) :
    JetBounded l f t := fun m => by
  obtain ⟨B, hB⟩ := h m
  exact ⟨B, hB.mono fun _ hi w hw => hi w (ht hw)⟩

theorem jetNull_of_bounded {f : ι → E → V} {z0 : E} {R r : ℝ} (hr : r < R)
    (hf : ∀ᶠ i in l, ContDiffOn ℝ ∞ (f i) (ball z0 R)) (hb : JetBounded l f (ball z0 R))
    (h0 : ∀ ε > (0:ℝ), ∀ᶠ i in l, ∀ w ∈ ball z0 R, ‖f i w‖ ≤ ε) :
    JetNull l f (ball z0 r) := by
  intro k
  revert r
  induction k with
  | zero =>
    intro r hr ε hε
    filter_upwards [h0 ε hε] with i hi w hw
    rw [norm_iteratedFDeriv_zero]
    exact hi w (ball_subset_ball hr.le hw)
  | succ m ih =>
    intro r hr ε hε
    obtain ⟨B, hB⟩ := hb (m + 2)
    set B' := max B 0 with hB'
    have hB'0 : 0 ≤ B' := le_max_right _ _
    set r' := (r + R) / 2 with hr'
    have hrr' : r < r' := by rw [hr']; linarith
    have hr'R : r' < R := by rw [hr']; linarith
    set δ : ℝ := min ((r' - r) / 2) (ε / (2 * (2 * B' + 1))) with hδ
    have hδ0 : 0 < δ := lt_min (by linarith) (div_pos hε (by positivity))
    have hδ1 : δ ≤ (r' - r) / 2 := min_le_left _ _
    have hδ2 : δ ≤ ε / (2 * (2 * B' + 1)) := min_le_right _ _
    filter_upwards [hf, hB, ih hr'R (ε * δ / 4) (by positivity)] with i hfi hBi hai w hw
    have hsub : closedBall w δ ⊆ ball z0 r' := by
      intro y hy
      rw [mem_ball]
      rw [mem_closedBall] at hy
      rw [mem_ball] at hw
      linarith [dist_triangle y w z0]
    have hsubR : closedBall w δ ⊆ ball z0 R := hsub.trans (ball_subset_ball hr'R.le)
    have hdiff : ∀ (n : ℕ), ∀ y ∈ ball z0 R, DifferentiableAt ℝ (iteratedFDeriv ℝ n (f i)) y := by
      intro n y hy
      have h := (hfi.contDiffAt (isOpen_ball.mem_nhds hy)).iteratedFDeriv_right (m := 1) (i := n)
        (by exact_mod_cast le_top)
      exact h.differentiableAt le_rfl
    have hsucc : ∀ y : E, fderiv ℝ (iteratedFDeriv ℝ m (f i)) y =
        continuousMultilinearCurryLeftEquiv ℝ (fun _ : Fin (m + 1) => E) V
          (iteratedFDeriv ℝ (m + 1) (f i) y) := by
      intro y
      rw [iteratedFDeriv_succ_eq_comp_left]
      exact (LinearIsometryEquiv.apply_symm_apply _ _).symm
    have hwm : w ∈ closedBall w δ := mem_closedBall_self hδ0.le
    have hmain := GromovLocal.Interior.norm_fderiv_le_interpolation
      (G := iteratedFDeriv ℝ m (f i)) (w := w) (δ := δ) (a := ε * δ / 4) (L := B') hδ0 hB'0
      (fun y hy => hdiff m y (hsubR hy))
      (fun y hy => hai y (hsub hy))
      (fun y hy => by
        rw [hsucc, hsucc, ← LinearIsometryEquiv.map_sub, LinearIsometryEquiv.norm_map]
        refine Convex.norm_image_sub_le_of_norm_fderiv_le
          (fun x hx => hdiff (m + 1) x (hsubR hx)) (fun x hx => ?_) (convex_closedBall w δ)
          hwm hy
        rw [norm_fderiv_iteratedFDeriv]
        exact (hBi x (hsubR hx)).trans (le_max_left _ _))
    rw [norm_fderiv_iteratedFDeriv] at hmain
    refine hmain.trans ?_
    have h1 : 2 * (ε * δ / 4) / δ = ε / 2 := by field_simp; ring
    have h2 : B' * δ ≤ ε / 2 := by
      calc B' * δ ≤ (2 * B' + 1) * (ε / (2 * (2 * B' + 1))) :=
            mul_le_mul (by linarith) hδ2 hδ0.le (by positivity)
        _ = ε / 2 := by
            have : 2 * B' + 1 ≠ 0 := by positivity
            field_simp; ring
    rw [h1]; linarith

theorem JetBounded.comp {G : ι → F → V} {h : ι → E → F} {s : Set E} {t : Set F} (hs : IsOpen s)
    (ht : IsOpen t) (hG : ∀ᶠ i in l, ContDiffOn ℝ ∞ (G i) t) (hGb : JetBounded l G t)
    (hh : ∀ᶠ i in l, ContDiffOn ℝ ∞ (h i) s) (hm : ∀ᶠ i in l, MapsTo (h i) s t)
    (hb : JetBounded l h s) : JetBounded l (fun i w => G i (h i w)) s := by
  intro n
  choose C hC using hGb
  choose B hB using hb
  set C' : ℝ := ∑ k ∈ Finset.range (n + 1), |C k| with hC'
  set D : ℝ := 1 + ∑ k ∈ Finset.range (n + 1), |B k| with hD
  have hCe : ∀ᶠ i in l, ∀ k ∈ Finset.range (n + 1), ∀ y ∈ t, ‖iteratedFDeriv ℝ k (G i) y‖ ≤ C k :=
    (Finset.eventually_all _).2 fun k _ => hC k
  have hBe : ∀ᶠ i in l, ∀ k ∈ Finset.range (n + 1), ∀ w ∈ s, ‖iteratedFDeriv ℝ k (h i) w‖ ≤ B k :=
    (Finset.eventually_all _).2 fun k _ => hB k
  refine ⟨n ! * C' * D ^ n, ?_⟩
  filter_upwards [hG, hh, hm, hCe, hBe] with i hGi hhi hmi hCi hBi w hw
  have hD1 : 1 ≤ D := by
    have := Finset.sum_nonneg (s := Finset.range (n + 1)) fun k _ => abs_nonneg (B k)
    rw [hD]; linarith
  have h1 := norm_iteratedFDerivWithin_comp_le (𝕜 := ℝ) (N := (∞ : WithTop ℕ∞)) (n := n)
    hGi hhi (by exact_mod_cast le_top) ht.uniqueDiffOn hs.uniqueDiffOn hmi hw
    (C := C') (D := D)
    (fun k hk => by
      rw [iteratedFDerivWithin_of_isOpen k ht (hmi hw)]
      have hk' : k ∈ Finset.range (n + 1) := Finset.mem_range.2 (by omega)
      refine (hCi k hk' _ (hmi hw)).trans ((le_abs_self _).trans ?_)
      exact Finset.single_le_sum (f := fun k => |C k|) (fun _ _ => abs_nonneg _) hk')
    (fun k hk1 hk => by
      rw [iteratedFDerivWithin_of_isOpen k hs hw]
      have hk' : k ∈ Finset.range (n + 1) := Finset.mem_range.2 (by omega)
      have hle : |B k| ≤ D := by
        have := Finset.single_le_sum (f := fun k => |B k|) (fun _ _ => abs_nonneg _) hk'
        rw [hD]; linarith
      exact (hBi k hk' w hw).trans
        ((le_abs_self _).trans (hle.trans (le_self_pow₀ hD1 (by omega)))))
  have h2 : ‖iteratedFDeriv ℝ n (G i ∘ h i) w‖ ≤ n ! * C' * D ^ n := by
    rw [← iteratedFDerivWithin_of_isOpen n hs hw]; exact h1
  exact h2

theorem JetBounded.prodMk {f : ι → E → F} {g : ι → E → V} {s : Set E} (hs : IsOpen s)
    (hf : ∀ᶠ i in l, ContDiffOn ℝ ∞ (f i) s) (hg : ∀ᶠ i in l, ContDiffOn ℝ ∞ (g i) s)
    (hfb : JetBounded l f s) (hgb : JetBounded l g s) :
    JetBounded l (fun i w => (f i w, g i w)) s := by
  intro n
  obtain ⟨A, hA⟩ := hfb n
  obtain ⟨B, hB⟩ := hgb n
  refine ⟨A + B, ?_⟩
  filter_upwards [hf, hg, hA, hB] with i hfi hgi hAi hBi w hw
  have e : (fun w => (f i w, g i w)) =
      (ContinuousLinearMap.inl ℝ F V ∘ f i) + (ContinuousLinearMap.inr ℝ F V ∘ g i) := by
    funext y; simp
  have h1 : ContDiffOn ℝ n (ContinuousLinearMap.inl ℝ F V ∘ f i) s :=
    (ContinuousLinearMap.inl ℝ F V).contDiff.comp_contDiffOn
      (hfi.of_le (by exact_mod_cast le_top))
  have h2 : ContDiffOn ℝ n (ContinuousLinearMap.inr ℝ F V ∘ g i) s :=
    (ContinuousLinearMap.inr ℝ F V).contDiff.comp_contDiffOn
      (hgi.of_le (by exact_mod_cast le_top))
  have hinl : ‖ContinuousLinearMap.inl ℝ F V‖ ≤ 1 :=
    ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun x => by simp [Prod.norm_def]
  have hinr : ‖ContinuousLinearMap.inr ℝ F V‖ ≤ 1 :=
    ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun x => by simp [Prod.norm_def]
  rw [← iteratedFDerivWithin_of_isOpen n hs hw, e,
    iteratedFDerivWithin_add_apply h1 h2 hs.uniqueDiffOn hw,
    (ContinuousLinearMap.inl ℝ F V).iteratedFDerivWithin_comp_left (hfi w hw) hs.uniqueDiffOn hw
      (i := n) (by exact_mod_cast le_top),
    (ContinuousLinearMap.inr ℝ F V).iteratedFDerivWithin_comp_left (hgi w hw) hs.uniqueDiffOn hw
      (i := n) (by exact_mod_cast le_top)]
  refine (norm_add_le _ _).trans (add_le_add ?_ ?_)
  · refine (ContinuousLinearMap.norm_compContinuousMultilinearMap_le _ _).trans ?_
    rw [iteratedFDerivWithin_of_isOpen n hs hw]
    exact (mul_le_mul hinl (hAi w hw) (norm_nonneg _) zero_le_one).trans_eq (one_mul _)
  · refine (ContinuousLinearMap.norm_compContinuousMultilinearMap_le _ _).trans ?_
    rw [iteratedFDerivWithin_of_isOpen n hs hw]
    exact (mul_le_mul hinr (hBi w hw) (norm_nonneg _) zero_le_one).trans_eq (one_mul _)

theorem jetBounded_id (z0 : E) (R : ℝ) : JetBounded l (fun (_ : ι) (w : E) => w) (ball z0 R) := by
  intro n
  refine ⟨‖z0‖ + R + 1, Eventually.of_forall fun i w hw => ?_⟩
  have hR : 0 < R := pos_of_mem_ball hw
  have hz := norm_nonneg z0
  cases n with
  | zero =>
    rw [norm_iteratedFDeriv_zero]
    have := norm_le_of_mem_closedBall (ball_subset_closedBall hw)
    linarith
  | succ n =>
    rw [← norm_iteratedFDeriv_fderiv]
    have e : fderiv ℝ (fun w : E => w) = fun _ => ContinuousLinearMap.id ℝ E := by
      funext y; exact fderiv_id'
    rw [e]
    cases n with
    | zero =>
      rw [norm_iteratedFDeriv_zero]
      have := ContinuousLinearMap.norm_id_le (𝕜 := ℝ) (E := E)
      linarith
    | succ n =>
      rw [iteratedFDeriv_succ_const, Pi.zero_apply, norm_zero]
      linarith

theorem jetBounded_const {p : ι → F} {p0 : F} (hp : Tendsto p l (𝓝 p0)) (s : Set E) :
    JetBounded l (fun i (_ : E) => p i) s := by
  intro n
  refine ⟨‖p0‖ + 1, ?_⟩
  filter_upwards [hp.eventually (closedBall_mem_nhds p0 one_pos)] with i hi w _
  cases n with
  | zero =>
    rw [norm_iteratedFDeriv_zero]
    exact norm_le_of_mem_closedBall hi
  | succ n =>
    rw [iteratedFDeriv_succ_const, Pi.zero_apply, norm_zero]
    positivity

theorem jetBounded_fixed {G : F → V} {U K : Set F} (hU : IsOpen U) (hG : ContDiffOn ℝ ∞ G U)
    (hK : IsCompact K) (hKU : K ⊆ U) : JetBounded l (fun _ : ι => G) K := by
  intro n
  have hc : ContinuousOn (iteratedFDeriv ℝ n G) U :=
    (hG.continuousOn_iteratedFDerivWithin (m := n) (by exact_mod_cast le_top) hU.uniqueDiffOn).congr
      (fun y hy => (iteratedFDerivWithin_of_isOpen n hU hy).symm)
  obtain ⟨C, hC⟩ := hK.exists_bound_of_continuousOn (hc.mono hKU)
  exact ⟨C, Eventually.of_forall fun _ => hC⟩

theorem eventually_forall_mem_of_isCompact {X : Type*} [PseudoMetricSpace X] {K : Set X}
    (hK : IsCompact K) {P : ι → X → Prop}
    (h : ∀ z ∈ K, ∃ r > (0:ℝ), ∀ᶠ i in l, ∀ w ∈ ball z r, P i w) :
    ∀ᶠ i in l, ∀ w ∈ K, P i w := by
  choose! r hr hP using h
  obtain ⟨T, hTK, hT⟩ := hK.elim_nhds_subcover (fun z => ball z (r z))
    (fun z hz => ball_mem_nhds z (hr z hz))
  filter_upwards [(Finset.eventually_all T).2 fun z hz => hP z (hTK z hz)] with i hi w hw
  obtain ⟨z, hz, hwz⟩ := mem_iUnion₂.1 (hT hw)
  exact hi z hz w hwz

/-- If `h i → h0` uniformly with bounded jets and `G (w, h0 w) = 0`, then all jets of
`w ↦ G (w, h i w)` tend to zero near `z0`. -/
theorem jetNull_graph [FiniteDimensional ℝ E] [FiniteDimensional ℝ F] {G : E × F → V}
    {U : Set (E × F)} (hU : IsOpen U) (hG : ContDiffOn ℝ ∞ G U) {z0 : E} {h0 : E → F}
    (hh0 : ContinuousAt h0 z0) (hmem : (z0, h0 z0) ∈ U)
    (hzero : ∀ᶠ w in 𝓝 z0, G (w, h0 w) = 0) {h : ι → E → F} {R : ℝ} (hR : 0 < R)
    (hh : ∀ᶠ i in l, ContDiffOn ℝ ∞ (h i) (ball z0 R)) (hb : JetBounded l h (ball z0 R))
    (hc : ∀ ε > (0:ℝ), ∀ᶠ i in l, ∀ w ∈ ball z0 R, ‖h i w - h0 w‖ ≤ ε) :
    ∃ r > (0:ℝ), JetNull l (fun i w => G (w, h i w)) (ball z0 r) := by
  haveI := FiniteDimensional.proper_real (E × F)
  obtain ⟨ρ0, hρ0, hρU⟩ := Metric.isOpen_iff.1 hU _ hmem
  set ρ := ρ0 / 2 with hρ
  have hρ1 : 0 < ρ := by rw [hρ]; linarith
  have hK : closedBall (z0, h0 z0) ρ ⊆ U :=
    (closedBall_subset_ball (by rw [hρ]; linarith)).trans hρU
  have hnear : ∀ᶠ w in 𝓝 z0, dist (h0 w) (h0 z0) < ρ / 2 ∧ G (w, h0 w) = 0 :=
    (hh0.eventually (ball_mem_nhds _ (by linarith : (0:ℝ) < ρ / 2))).and hzero
  obtain ⟨r0, hr0, hr0P⟩ := Metric.eventually_nhds_iff_ball.1 hnear
  set r := min (min r0 R) ρ with hr
  have hr1 : 0 < r := lt_min (lt_min hr0 hR) hρ1
  have hrR : ball z0 r ⊆ ball z0 R := ball_subset_ball ((min_le_left _ _).trans (min_le_right _ _))
  have hrr0 : ball z0 r ⊆ ball z0 r0 := ball_subset_ball ((min_le_left _ _).trans (min_le_left _ _))
  have hrρ : r ≤ ρ := min_le_right _ _
  have hpair : ∀ᶠ i in l, ∀ w ∈ ball z0 r, (w, h i w) ∈ ball (z0, h0 z0) ρ := by
    filter_upwards [hc (ρ / 4) (by linarith)] with i hi w hw
    rw [mem_ball, Prod.dist_eq]
    refine max_lt ((mem_ball.1 hw).trans_le hrρ) ?_
    have h1 := hi w (hrR hw)
    rw [← dist_eq_norm] at h1
    have h2 := (hr0P w (hrr0 hw)).1
    exact (dist_triangle _ (h0 w) _).trans_lt (by linarith)
  have hsm : ∀ᶠ i in l, ContDiffOn ℝ ∞ (fun w => (w, h i w)) (ball z0 r) := by
    filter_upwards [hh] with i hi
    exact contDiffOn_id.prod (hi.mono hrR)
  have hsmG : ∀ᶠ i in l, ContDiffOn ℝ ∞ (fun w => G (w, h i w)) (ball z0 r) := by
    filter_upwards [hsm, hpair] with i hi hp
    exact (hG.mono (ball_subset_closedBall.trans hK)).comp hi hp
  have hbG : JetBounded l (fun i w => G (w, h i w)) (ball z0 r) := by
    refine JetBounded.comp (G := fun _ : ι => G) (h := fun i w => (w, h i w)) (t := ball (z0, h0 z0) ρ)
      isOpen_ball isOpen_ball (Eventually.of_forall fun _ => hG.mono (ball_subset_closedBall.trans hK))
      ((jetBounded_fixed hU hG (isCompact_closedBall _ _) hK).mono ball_subset_closedBall)
      hsm (hpair.mono fun _ hi w hw => hi w hw) ?_
    exact JetBounded.prodMk (f := fun _ w => w) isOpen_ball
      (Eventually.of_forall fun _ => contDiffOn_id) (hh.mono fun _ hi => hi.mono hrR)
      (jetBounded_id z0 r) (hb.mono hrR)
  refine ⟨r / 2, by linarith, jetNull_of_bounded (R := r) (by linarith) hsmG hbG fun ε hε => ?_⟩
  have huc : UniformContinuousOn G (closedBall (z0, h0 z0) ρ) :=
    (isCompact_closedBall _ _).uniformContinuousOn_of_continuous (hG.continuousOn.mono hK)
  obtain ⟨δ, hδ, hδP⟩ := Metric.uniformContinuousOn_iff.1 huc ε hε
  filter_upwards [hpair, hc (δ / 2) (by linarith)] with i hi hci w hw
  have h1 := ball_subset_closedBall (hi w hw)
  have h2 : (w, h0 w) ∈ closedBall (z0, h0 z0) ρ := by
    rw [mem_closedBall, Prod.dist_eq]
    refine max_le ((mem_ball.1 hw).le.trans hrρ) ?_
    exact (hr0P w (hrr0 hw)).1.le.trans (by linarith)
  have h3 := hδP _ h1 _ h2 (by
    rw [Prod.dist_eq]
    refine max_lt (by simpa using hδ) ?_
    have h4 := hci w (hrR hw)
    rw [← dist_eq_norm] at h4
    exact h4.trans_lt (by linarith))
  rw [(hr0P w (hrr0 hw)).2, dist_zero_right] at h3
  exact h3.le

end ImplicitAtlas.Impl.Full.GW.AtlasRegularity.GeometricFamily.Tails
