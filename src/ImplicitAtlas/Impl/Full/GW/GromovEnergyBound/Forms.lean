import Mathlib

/-! Closed one- and two-forms on convex open sets: potentials, primitives, path integrals,
pullbacks and Green's formula on a triangle. -/

set_option maxSynthPendingDepth 3

noncomputable section
open scoped ContDiff Topology
open MeasureTheory Set Filter intervalIntegral

namespace ImplicitAtlas.Impl.Full.GW.GromovEnergyBound.Forms

variable {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V]

theorem ca_apply {X G : Type} [TopologicalSpace X] [NormedAddCommGroup G] [NormedSpace ℝ G]
    {f : X → V →L[ℝ] G} {g : X → V} {x : X} (hf : ContinuousAt f x) (hg : ContinuousAt g x) :
    ContinuousAt (fun y => f y (g y)) x :=
  ContinuousAt.comp (g := fun q : (V →L[ℝ] G) × V => q.1 q.2)
    isBoundedBilinearMap_apply.continuous.continuousAt (hf.prod hg)

theorem ca_comp {X G H : Type} [TopologicalSpace X] [NormedAddCommGroup G] [NormedSpace ℝ G]
    [NormedAddCommGroup H] [NormedSpace ℝ H] {f : X → G →L[ℝ] H} {g : X → V →L[ℝ] G} {x : X}
    (hf : ContinuousAt f x) (hg : ContinuousAt g x) :
    ContinuousAt (fun y => (f y).comp (g y)) x :=
  ContinuousAt.comp (g := fun q : (G →L[ℝ] H) × (V →L[ℝ] G) => q.1.comp q.2)
    isBoundedBilinearMap_comp.continuous.continuousAt (hf.prod hg)

/-! ### Path integrals -/

def pathInt (a : V → V →L[ℝ] ℝ) (z : ℝ → V) : ℝ := ∫ t in (0 : ℝ)..1, a (z t) (deriv z t)

/-- A path which is `C¹` around the unit interval and stays in `W` on it. -/
structure GoodPath (W : Set V) (z : ℝ → V) : Prop where
  mem : ∀ t ∈ Icc (0 : ℝ) 1, z t ∈ W
  smooth : ∀ t ∈ Icc (0 : ℝ) 1, ContDiffAt ℝ 1 z t

theorem GoodPath.cont {W : Set V} {z : ℝ → V} (h : GoodPath W z) : ContinuousOn z (Icc 0 1) :=
  fun t ht => (h.smooth t ht).continuousAt.continuousWithinAt

theorem GoodPath.hasDerivAt {W : Set V} {z : ℝ → V} (h : GoodPath W z) {t : ℝ}
    (ht : t ∈ Icc (0 : ℝ) 1) : HasDerivAt z (deriv z t) t :=
  ((h.smooth t ht).differentiableAt le_rfl).hasDerivAt

theorem GoodPath.cont_deriv {W : Set V} {z : ℝ → V} (h : GoodPath W z) :
    ContinuousOn (deriv z) (Icc 0 1) := by
  intro t ht
  have h1 : ContinuousAt (fderiv ℝ z) t :=
    ((h.smooth t ht).fderiv_right (m := 0) (by norm_num)).continuousAt
  exact (ca_apply h1 continuousAt_const : ContinuousAt (fun s => fderiv ℝ z s 1) t).continuousWithinAt

theorem GoodPath.integrable {W : Set V} {z : ℝ → V} (h : GoodPath W z) {a : V → V →L[ℝ] ℝ}
    (ha : ContinuousOn a W) :
    IntervalIntegrable (fun t => a (z t) (deriv z t)) volume 0 1 := by
  refine ContinuousOn.intervalIntegrable ?_
  rw [uIcc_of_le zero_le_one]
  exact (ha.comp h.cont fun t ht => h.mem t ht).clm_apply h.cont_deriv

theorem pathInt_sub {W : Set V} {z : ℝ → V} (h : GoodPath W z) {a b : V → V →L[ℝ] ℝ}
    (ha : ContinuousOn a W) (hb : ContinuousOn b W) :
    pathInt (fun x => a x - b x) z = pathInt a z - pathInt b z := by
  unfold pathInt
  rw [← intervalIntegral.integral_sub (h.integrable ha) (h.integrable hb)]
  rfl

theorem pathInt_sum {W : Set V} {z : ℝ → V} (h : GoodPath W z) {ι : Type} (s : Finset ι)
    (a : ι → V → V →L[ℝ] ℝ) (ha : ∀ i ∈ s, ContinuousOn (a i) W) :
    pathInt (fun x => ∑ i ∈ s, a i x) z = ∑ i ∈ s, pathInt (a i) z := by
  unfold pathInt
  rw [← intervalIntegral.integral_finset_sum fun i hi => h.integrable (ha i hi)]
  simp only [ContinuousLinearMap.sum_apply]

theorem pathInt_congr {z z' : ℝ → V} (a : V → V →L[ℝ] ℝ)
    (h : ∀ t ∈ Icc (0 : ℝ) 1, z =ᶠ[𝓝 t] z') : pathInt a z = pathInt a z' := by
  refine intervalIntegral.integral_congr fun t ht => ?_
  rw [uIcc_of_le zero_le_one] at ht
  simp only [(h t ht).eq_of_nhds, (h t ht).deriv_eq]

/-! ### Closed one-forms -/

structure Closed (θ : V → V →L[ℝ] ℝ) (W : Set V) : Prop where
  smooth : ∀ x ∈ W, ContDiffAt ℝ 1 θ x
  symm : ∀ x ∈ W, ∀ u v, fderiv ℝ θ x u v = fderiv ℝ θ x v u

theorem Closed.cont {θ : V → V →L[ℝ] ℝ} {W : Set V} (h : Closed θ W) : ContinuousOn θ W :=
  fun x hx => (h.smooth x hx).continuousAt.continuousWithinAt

theorem Closed.diff {θ : V → V →L[ℝ] ℝ} {W : Set V} (h : Closed θ W) {x : V} (hx : x ∈ W) :
    HasFDerivAt θ (fderiv ℝ θ x) x := ((h.smooth x hx).differentiableAt le_rfl).hasFDerivAt

theorem Closed.cont_fderiv {θ : V → V →L[ℝ] ℝ} {W : Set V} (h : Closed θ W) :
    ContinuousOn (fderiv ℝ θ) W :=
  fun x hx => ((h.smooth x hx).fderiv_right (m := 0) (by norm_num)).continuousAt.continuousWithinAt

theorem seg_mem {W : Set V} (hW : Convex ℝ W) {p x : V} (hp : p ∈ W) (hx : x ∈ W) {t : ℝ}
    (ht : t ∈ Icc (0 : ℝ) 1) : p + t • (x - p) ∈ W :=
  hW.add_smul_sub_mem hp hx ht

/-- A compact convex cone over a small ball, used to dominate derivatives. -/
theorem cone_compact [FiniteDimensional ℝ V] {W : Set V} (hW : Convex ℝ W) (hWo : IsOpen W)
    {p x : V} (hp : p ∈ W) (hx : x ∈ W) :
    ∃ r > 0, ∃ K : Set V, IsCompact K ∧ K ⊆ W ∧ Metric.closedBall x r ⊆ W ∧
      ∀ y ∈ Metric.ball x r, ∀ t ∈ Icc (0 : ℝ) 1, p + t • (y - p) ∈ K := by
  haveI := FiniteDimensional.proper ℝ V
  obtain ⟨r, hr, hsub⟩ := Metric.nhds_basis_closedBall.mem_iff.1 (hWo.mem_nhds hx)
  refine ⟨r, hr, (fun q : V × ℝ => p + q.2 • (q.1 - p)) '' (Metric.closedBall x r ×ˢ Icc 0 1),
    ((isCompact_closedBall x r).prod isCompact_Icc).image (by fun_prop), ?_, hsub, ?_⟩
  · rintro _ ⟨⟨y, t⟩, ⟨hy, ht⟩, rfl⟩
    exact seg_mem hW hp (hsub hy) ht
  · intro y hy t ht
    exact ⟨(y, t), ⟨Metric.ball_subset_closedBall hy, ht⟩, rfl⟩

theorem Closed.potential [FiniteDimensional ℝ V] {θ : V → V →L[ℝ] ℝ} {W : Set V}
    (h : Closed θ W) (hW : Convex ℝ W) (hWo : IsOpen W) {p : V} (hp : p ∈ W) {x : V}
    (hx : x ∈ W) :
    HasFDerivAt (fun y => ∫ t in (0 : ℝ)..1, θ (p + t • (y - p)) (y - p)) (θ x) x := by
  obtain ⟨r, hr, K, hK, hKW, hball, hcone⟩ := cone_compact hW hWo hp hx
  obtain ⟨B0, hB0⟩ := hK.exists_bound_of_continuousOn (h.cont.mono hKW)
  have hc1 : ContinuousOn (fun y => (fderiv ℝ θ y : V →L[ℝ] V →L[ℝ] ℝ)) K :=
    h.cont_fderiv.mono hKW
  obtain ⟨B1, hB1⟩ := IsCompact.exists_bound_of_continuousOn (E := V →L[ℝ] V →L[ℝ] ℝ) hK hc1
  set F' : V → ℝ → V →L[ℝ] ℝ := fun y t =>
    (θ (p + t • (y - p))).comp (ContinuousLinearMap.id ℝ V) +
      (t • fderiv ℝ θ (p + t • (y - p))).flip (y - p) with hF'
  have hz : ∀ y ∈ W, ContinuousOn (fun t : ℝ => p + t • (y - p)) (Icc 0 1) := fun y _ => by
    fun_prop
  have hFc : ∀ y ∈ W, ContinuousOn (fun t : ℝ => θ (p + t • (y - p)) (y - p))
      (uIcc (0 : ℝ) 1) := by
    intro y hy
    rw [uIcc_of_le zero_le_one]
    exact (h.cont.comp (hz y hy) fun t ht => seg_mem hW hp hy ht).clm_apply continuousOn_const
  have hF'c : ContinuousOn (F' x) (uIcc (0 : ℝ) 1) := by
    rw [uIcc_of_le zero_le_one]
    have a1 : ContinuousOn (fun t : ℝ => θ (p + t • (x - p))) (Icc 0 1) :=
      h.cont.comp (hz x hx) fun t ht => seg_mem hW hp hx ht
    have a2 : ContinuousOn (fun t : ℝ => fderiv ℝ θ (p + t • (x - p))) (Icc 0 1) :=
      h.cont_fderiv.comp (hz x hx) fun t ht => seg_mem hW hp hx ht
    have a3 := (ContinuousLinearMap.flipₗᵢ ℝ V V ℝ).continuous.comp_continuousOn
      (continuousOn_id.smul a2)
    exact (a1.clm_comp continuousOn_const).add (a3.clm_apply continuousOn_const)
  have hFd : ∀ t ∈ Icc (0 : ℝ) 1, ∀ y ∈ Metric.ball x r,
      HasFDerivAt (fun y => θ (p + t • (y - p)) (y - p)) (F' y t) y := by
    intro t ht y hy
    have hyW : y ∈ W := hball (Metric.ball_subset_closedBall hy)
    have h1 : HasFDerivAt (fun y => p + t • (y - p)) (t • ContinuousLinearMap.id ℝ V) y :=
      (((hasFDerivAt_id y).sub_const p).const_smul t).const_add p
    have h2 := (h.diff (seg_mem hW hp hyW ht)).comp y h1
    have h3 := h2.clm_apply ((hasFDerivAt_id y).sub_const p)
    refine h3.congr_fderiv ?_
    refine ContinuousLinearMap.ext fun v => ?_
    simp only [hF', ContinuousLinearMap.add_apply, ContinuousLinearMap.comp_apply,
      ContinuousLinearMap.flip_apply, ContinuousLinearMap.coe_smul', Pi.smul_apply,
      ContinuousLinearMap.id_apply, ContinuousLinearMap.smul_apply, _root_.map_smul,
      Function.comp_apply, id_eq]
  have key := intervalIntegral.hasFDerivAt_integral_of_dominated_of_fderiv_le
    (μ := volume) (a := (0 : ℝ)) (b := 1) (F := fun y t => θ (p + t • (y - p)) (y - p))
    (F' := F') (x₀ := x) (bound := fun _ => max B0 0 + max B1 0 * (r + ‖x - p‖)) hr
    (by
      filter_upwards [hWo.mem_nhds hx] with y hy
      exact ((hFc y hy).mono uIoc_subset_uIcc).aestronglyMeasurable measurableSet_uIoc)
    ((hFc x hx).intervalIntegrable)
    ((hF'c.mono uIoc_subset_uIcc).aestronglyMeasurable measurableSet_uIoc)
    (by
      refine Eventually.of_forall fun t ht y hy => ?_
      rw [uIoc_of_le zero_le_one] at ht
      have ht' : t ∈ Icc (0 : ℝ) 1 := Ioc_subset_Icc_self ht
      have hm := hcone y hy t ht'
      have hyp : ‖y - p‖ ≤ r + ‖x - p‖ := by
        have h1 : ‖y - x‖ ≤ r := by
          rw [← dist_eq_norm]; exact (Metric.mem_ball.1 hy).le
        have h2 : y - p = (y - x) + (x - p) := by abel
        rw [h2]
        exact (norm_add_le _ _).trans (add_le_add_right h1 _)
      simp only [hF']
      refine (norm_add_le _ _).trans (add_le_add ?_ ?_)
      · rw [ContinuousLinearMap.comp_id]
        exact (hB0 _ hm).trans (le_max_left _ _)
      · refine ((ContinuousLinearMap.le_opNorm _ _).trans ?_)
        refine mul_le_mul ?_ hyp (norm_nonneg _) (le_max_right _ _)
        rw [ContinuousLinearMap.opNorm_flip]
        refine (ContinuousLinearMap.opNorm_smul_le _ _).trans ?_
        rw [Real.norm_eq_abs, abs_of_nonneg ht'.1]
        exact (mul_le_of_le_one_left (ContinuousLinearMap.opNorm_nonneg _) ht'.2).trans
          ((hB1 _ hm).trans (le_max_left _ _)))
    intervalIntegrable_const
    (by
      refine Eventually.of_forall fun t ht y hy => ?_
      rw [uIoc_of_le zero_le_one] at ht
      exact hFd t (Ioc_subset_Icc_self ht) y hy)
  refine key.congr_fderiv ?_
  refine ContinuousLinearMap.ext fun v => ?_
  rw [ContinuousLinearMap.intervalIntegral_apply (hF'c.intervalIntegrable)]
  have hd : ∀ t ∈ uIcc (0 : ℝ) 1,
      HasDerivAt (fun s => s * θ (p + s • (x - p)) v) (F' x t v) t := by
    intro t ht
    rw [uIcc_of_le zero_le_one] at ht
    have h1 : HasDerivAt (fun s : ℝ => p + s • (x - p)) (x - p) t := by
      have := ((hasDerivAt_id t).smul_const (x - p)).const_add p
      simpa using this
    have h2 := (h.diff (seg_mem hW hp hx ht)).comp_hasDerivAt t h1
    have h3 := h2.clm_apply (hasDerivAt_const t v)
    have h4 := (hasDerivAt_id t).mul h3
    refine h4.congr_deriv ?_
    simp only [hF', ContinuousLinearMap.add_apply, ContinuousLinearMap.comp_apply,
      ContinuousLinearMap.flip_apply, ContinuousLinearMap.coe_smul', Pi.smul_apply,
      ContinuousLinearMap.id_apply, ContinuousLinearMap.smul_apply, map_zero, add_zero,
      Function.comp_apply, id_eq, one_mul, smul_eq_mul]
    rw [h.symm _ (seg_mem hW hp hx ht) (x - p) v]
  have hint : IntervalIntegrable (fun t => F' x t v) volume 0 1 :=
    (hF'c.clm_apply continuousOn_const).intervalIntegrable
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd hint]
  simp

/-- On a convex open set a closed one-form is exact: path integrals only see the endpoints. -/
theorem Closed.exists_potential [FiniteDimensional ℝ V] {θ : V → V →L[ℝ] ℝ} {W : Set V}
    (h : Closed θ W) (hW : Convex ℝ W) (hWo : IsOpen W) :
    ∃ H : V → ℝ, ∀ z, GoodPath W z → pathInt θ z = H (z 1) - H (z 0) := by
  rcases W.eq_empty_or_nonempty with he | ⟨p, hp⟩
  · refine ⟨fun _ => 0, fun z hz => ?_⟩
    exact absurd (hz.mem 0 (left_mem_Icc.2 zero_le_one)) (by rw [he]; exact not_mem_empty _)
  refine ⟨fun y => ∫ t in (0 : ℝ)..1, θ (p + t • (y - p)) (y - p), fun z hz => ?_⟩
  refine intervalIntegral.integral_eq_sub_of_hasDerivAt
    (f := fun s => ∫ t in (0 : ℝ)..1, θ (p + t • (z s - p)) (z s - p)) (fun t ht => ?_)
    (hz.integrable h.cont)
  rw [uIcc_of_le zero_le_one] at ht
  exact (h.potential hW hWo hp (hz.mem t ht)).comp_hasDerivAt t (hz.hasDerivAt ht)

/-! ### Primitives of closed two-forms -/

structure Closed2 (w : V → V →L[ℝ] V →L[ℝ] ℝ) (W : Set V) : Prop where
  smooth : ∀ x ∈ W, ContDiffAt ℝ 1 w x
  skew : ∀ x ∈ W, ∀ u v, w x u v = -w x v u
  cyclic : ∀ x ∈ W, ∀ a b c, fderiv ℝ w x a b c + fderiv ℝ w x b c a + fderiv ℝ w x c a b = 0

def prim (w : V → V →L[ℝ] V →L[ℝ] ℝ) (p : V) (x : V) : V →L[ℝ] ℝ :=
  ∫ t in (0 : ℝ)..1, t • w (p + t • (x - p)) (x - p)

def primD (w : V → V →L[ℝ] V →L[ℝ] ℝ) (p x : V) (t : ℝ) : V →L[ℝ] V →L[ℝ] ℝ :=
  t • ((w (p + t • (x - p))).comp (ContinuousLinearMap.id ℝ V) +
    (t • fderiv ℝ w (p + t • (x - p))).flip (x - p))

variable {w : V → V →L[ℝ] V →L[ℝ] ℝ} {W : Set V}

theorem Closed2.cont (h : Closed2 w W) : ContinuousOn w W :=
  fun x hx => (h.smooth x hx).continuousAt.continuousWithinAt

theorem Closed2.cont_fderiv (h : Closed2 w W) : ContinuousOn (fderiv ℝ w) W :=
  fun x hx => ((h.smooth x hx).fderiv_right (m := 0) (by norm_num)).continuousAt.continuousWithinAt

theorem Closed2.diff (h : Closed2 w W) {x : V} (hx : x ∈ W) :
    HasFDerivAt w (fderiv ℝ w x) x := ((h.smooth x hx).differentiableAt le_rfl).hasFDerivAt

theorem primD_cont_t (h : Closed2 w W) (hW : Convex ℝ W) {p x : V} (hp : p ∈ W) (hx : x ∈ W) :
    ContinuousOn (primD w p x) (Icc 0 1) := by
  have hz : ContinuousOn (fun t : ℝ => p + t • (x - p)) (Icc 0 1) := by fun_prop
  have a1 : ContinuousOn (fun t : ℝ => w (p + t • (x - p))) (Icc 0 1) :=
    h.cont.comp hz fun t ht => seg_mem hW hp hx ht
  have a2 : ContinuousOn (fun t : ℝ => fderiv ℝ w (p + t • (x - p))) (Icc 0 1) :=
    h.cont_fderiv.comp hz fun t ht => seg_mem hW hp hx ht
  have a3 := (ContinuousLinearMap.flipₗᵢ ℝ V V (V →L[ℝ] ℝ)).continuous.comp_continuousOn
    (continuousOn_id.smul a2)
  exact continuousOn_id.smul ((a1.clm_comp continuousOn_const).add
    (a3.clm_apply continuousOn_const))

theorem primD_cont_x (h : Closed2 w W) (hW : Convex ℝ W) (hWo : IsOpen W) {p x : V}
    (hp : p ∈ W) (hx : x ∈ W) {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) :
    ContinuousAt (fun y => primD w p y t) x := by
  have hz : ContinuousAt (fun y : V => p + t • (y - p)) x := by fun_prop
  have hm := seg_mem hW hp hx ht
  have a1 : ContinuousAt (fun y : V => w (p + t • (y - p))) x :=
    ContinuousAt.comp (g := w) (h.smooth _ hm).continuousAt hz
  have a2 : ContinuousAt (fun y : V => fderiv ℝ w (p + t • (y - p))) x :=
    ContinuousAt.comp (g := fderiv ℝ w)
      ((h.smooth _ hm).fderiv_right (m := 0) (by norm_num)).continuousAt hz
  have a3 := (ContinuousLinearMap.flipₗᵢ ℝ V V (V →L[ℝ] ℝ)).continuous.continuousAt.comp
    (a2.const_smul t)
  exact ((ca_comp a1 continuousAt_const).add
    (ca_apply a3 (continuousAt_id.sub continuousAt_const))).const_smul t

theorem prim_fderiv [FiniteDimensional ℝ V] (h : Closed2 w W) (hW : Convex ℝ W) (hWo : IsOpen W)
    {p : V} (hp : p ∈ W) {x : V} (hx : x ∈ W) :
    HasFDerivAt (prim w p) (∫ t in (0 : ℝ)..1, primD w p x t) x ∧
      ContinuousAt (fun y => ∫ t in (0 : ℝ)..1, primD w p y t) x := by
  obtain ⟨r, hr, K, hK, hKW, hball, hcone⟩ := cone_compact hW hWo hp hx
  have hc0 : ContinuousOn (fun y => (w y : V →L[ℝ] V →L[ℝ] ℝ)) K := h.cont.mono hKW
  obtain ⟨B0, hB0⟩ := IsCompact.exists_bound_of_continuousOn (E := V →L[ℝ] V →L[ℝ] ℝ) hK hc0
  have hc1 : ContinuousOn (fun y => (fderiv ℝ w y : V →L[ℝ] V →L[ℝ] V →L[ℝ] ℝ)) K :=
    h.cont_fderiv.mono hKW
  obtain ⟨B1, hB1⟩ := IsCompact.exists_bound_of_continuousOn
    (E := V →L[ℝ] V →L[ℝ] V →L[ℝ] ℝ) hK hc1
  have hbound : ∀ y ∈ Metric.ball x r, ∀ t ∈ Icc (0 : ℝ) 1,
      ‖primD w p y t‖ ≤ max B0 0 + max B1 0 * (r + ‖x - p‖) := by
    intro y hy t ht
    have hm := hcone y hy t ht
    have hyp : ‖y - p‖ ≤ r + ‖x - p‖ := by
      have h1 : ‖y - x‖ ≤ r := by
        rw [← dist_eq_norm]; exact (Metric.mem_ball.1 hy).le
      have h2 : y - p = (y - x) + (x - p) := by abel
      rw [h2]
      exact (norm_add_le _ _).trans (add_le_add_right h1 _)
    unfold primD
    rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg ht.1]
    refine (mul_le_of_le_one_left (norm_nonneg _) ht.2).trans ?_
    refine (norm_add_le _ _).trans (add_le_add ?_ ?_)
    · rw [ContinuousLinearMap.comp_id]
      exact (hB0 _ hm).trans (le_max_left _ _)
    · refine ((ContinuousLinearMap.le_opNorm _ _).trans ?_)
      refine mul_le_mul ?_ hyp (norm_nonneg _) (le_max_right _ _)
      rw [ContinuousLinearMap.opNorm_flip]
      refine (ContinuousLinearMap.opNorm_smul_le _ _).trans ?_
      rw [Real.norm_eq_abs, abs_of_nonneg ht.1]
      exact (mul_le_of_le_one_left (ContinuousLinearMap.opNorm_nonneg _) ht.2).trans
        ((hB1 _ hm).trans (le_max_left _ _))
  have hGc : ∀ y ∈ W, ContinuousOn (fun t : ℝ => t • w (p + t • (y - p)) (y - p))
      (uIcc (0 : ℝ) 1) := by
    intro y hy
    rw [uIcc_of_le zero_le_one]
    have hz : ContinuousOn (fun t : ℝ => p + t • (y - p)) (Icc 0 1) := by fun_prop
    exact continuousOn_id.smul
      ((h.cont.comp hz fun t ht => seg_mem hW hp hy ht).clm_apply continuousOn_const)
  have hDc : ∀ y ∈ W, ContinuousOn (primD w p y) (uIcc (0 : ℝ) 1) := by
    intro y hy
    rw [uIcc_of_le zero_le_one]
    exact primD_cont_t h hW hp hy
  have hmeas : ∀ᶠ y in 𝓝 x, AEStronglyMeasurable (primD w p y)
      (volume.restrict (uIoc (0 : ℝ) 1)) := by
    filter_upwards [hWo.mem_nhds hx] with y hy
    exact ((hDc y hy).mono uIoc_subset_uIcc).aestronglyMeasurable measurableSet_uIoc
  have hb' : ∀ y ∈ Metric.ball x r, ∀ᵐ t ∂volume, t ∈ uIoc (0 : ℝ) 1 →
      ‖primD w p y t‖ ≤ max B0 0 + max B1 0 * (r + ‖x - p‖) := by
    intro y hy
    refine Eventually.of_forall fun t ht => ?_
    rw [uIoc_of_le zero_le_one] at ht
    exact hbound y hy t (Ioc_subset_Icc_self ht)
  constructor
  · refine intervalIntegral.hasFDerivAt_integral_of_dominated_of_fderiv_le
      (μ := volume) (a := (0 : ℝ)) (b := 1) (F := fun y t => t • w (p + t • (y - p)) (y - p))
      (F' := primD w p) (x₀ := x) (bound := fun _ => max B0 0 + max B1 0 * (r + ‖x - p‖)) hr
      ?_ (hGc x hx).intervalIntegrable hmeas.self_of_nhds ?_ intervalIntegrable_const ?_
    · filter_upwards [hWo.mem_nhds hx] with y hy
      exact ((hGc y hy).mono uIoc_subset_uIcc).aestronglyMeasurable measurableSet_uIoc
    · refine Eventually.of_forall fun t ht y hy => ?_
      rw [uIoc_of_le zero_le_one] at ht
      exact hbound y hy t (Ioc_subset_Icc_self ht)
    · refine Eventually.of_forall fun t ht y hy => ?_
      rw [uIoc_of_le zero_le_one] at ht
      have ht' : t ∈ Icc (0 : ℝ) 1 := Ioc_subset_Icc_self ht
      have hyW : y ∈ W := hball (Metric.ball_subset_closedBall hy)
      have h1 : HasFDerivAt (fun y => p + t • (y - p)) (t • ContinuousLinearMap.id ℝ V) y :=
        (((hasFDerivAt_id y).sub_const p).const_smul t).const_add p
      have h2 := (h.diff (seg_mem hW hp hyW ht')).comp y h1
      have h3 := (h2.clm_apply ((hasFDerivAt_id y).sub_const p)).const_smul t
      refine h3.congr_fderiv ?_
      refine ContinuousLinearMap.ext fun v => ContinuousLinearMap.ext fun u => ?_
      simp only [primD, ContinuousLinearMap.add_apply, ContinuousLinearMap.comp_apply,
        ContinuousLinearMap.flip_apply, ContinuousLinearMap.coe_smul', Pi.smul_apply,
        ContinuousLinearMap.id_apply, ContinuousLinearMap.smul_apply, _root_.map_smul,
        Function.comp_apply, id_eq]
  · refine intervalIntegral.continuousAt_of_dominated_interval
      (bound := fun _ => max B0 0 + max B1 0 * (r + ‖x - p‖)) hmeas ?_ intervalIntegrable_const ?_
    · filter_upwards [Metric.ball_mem_nhds x hr] with y hy
      exact hb' y hy
    · refine Eventually.of_forall fun t ht => ?_
      rw [uIoc_of_le zero_le_one] at ht
      exact primD_cont_x h hW hWo hp hx (Ioc_subset_Icc_self ht)

theorem prim_smooth [FiniteDimensional ℝ V] (h : Closed2 w W) (hW : Convex ℝ W) (hWo : IsOpen W)
    {p : V} (hp : p ∈ W) {x : V} (hx : x ∈ W) : ContDiffAt ℝ 1 (prim w p) x := by
  refine contDiffAt_one_iff.2 ⟨fun y => ∫ t in (0 : ℝ)..1, primD w p y t, W, hWo.mem_nhds hx,
    ?_, ?_⟩
  · intro y hy
    exact (prim_fderiv h hW hWo hp hy).2.continuousWithinAt
  · intro y hy
    exact (prim_fderiv h hW hWo hp hy).1

set_option maxHeartbeats 1000000 in
theorem prim_d [FiniteDimensional ℝ V] (h : Closed2 w W) (hW : Convex ℝ W) (hWo : IsOpen W)
    {p : V} (hp : p ∈ W) {x : V} (hx : x ∈ W) (a b : V) :
    fderiv ℝ (prim w p) x a b - fderiv ℝ (prim w p) x b a = w x a b := by
  rw [(prim_fderiv h hW hWo hp hx).1.fderiv]
  have hD : IntervalIntegrable (primD w p x) volume 0 1 := by
    refine ContinuousOn.intervalIntegrable ?_
    rw [uIcc_of_le zero_le_one]
    exact primD_cont_t h hW hp hx
  have happ : ∀ a b : V, (∫ t in (0 : ℝ)..1, primD w p x t) a b =
      ∫ t in (0 : ℝ)..1, primD w p x t a b := by
    intro a b
    have := ContinuousLinearMap.intervalIntegral_comp_comm
      (𝕜 := ℝ) (E := V →L[ℝ] V →L[ℝ] ℝ) (F := ℝ)
      ((ContinuousLinearMap.apply ℝ ℝ b).comp (ContinuousLinearMap.apply ℝ (V →L[ℝ] ℝ) a)) hD
    exact this.symm
  have hint : ∀ a b : V, IntervalIntegrable (fun t => primD w p x t a b) volume 0 1 := by
    intro a b
    refine ContinuousOn.intervalIntegrable ?_
    rw [uIcc_of_le zero_le_one]
    exact ((primD_cont_t h hW hp hx).clm_apply continuousOn_const).clm_apply continuousOn_const
  rw [happ, happ, ← intervalIntegral.integral_sub (hint a b) (hint b a)]
  have hskewD : ∀ y ∈ W, ∀ c u v, fderiv ℝ w y c u v = -fderiv ℝ w y c v u := by
    intro y hy c u v
    have h1 := (((h.diff hy).clm_apply (hasFDerivAt_const u y)).clm_apply
      (hasFDerivAt_const v y)).add
      (((h.diff hy).clm_apply (hasFDerivAt_const v y)).clm_apply (hasFDerivAt_const u y))
    have h2 : (fun z => w z u v + w z v u) =ᶠ[𝓝 y] fun _ => 0 := by
      filter_upwards [hWo.mem_nhds hy] with z hz
      rw [h.skew z hz u v, neg_add_cancel]
    have h3 := h1.unique ((hasFDerivAt_const (0 : ℝ) y).congr_of_eventuallyEq h2)
    have h4 := DFunLike.congr_fun h3 c
    simp only [ContinuousLinearMap.add_apply, ContinuousLinearMap.comp_apply,
      ContinuousLinearMap.flip_apply, ContinuousLinearMap.zero_apply, map_zero, zero_add,
      add_zero] at h4
    exact eq_neg_of_add_eq_zero_left h4
  have hd : ∀ t ∈ uIcc (0 : ℝ) 1, HasDerivAt (fun s => s ^ 2 * w (p + s • (x - p)) a b)
      (primD w p x t a b - primD w p x t b a) t := by
    intro t ht
    rw [uIcc_of_le zero_le_one] at ht
    have hm := seg_mem hW hp hx ht
    have h1 : HasDerivAt (fun s : ℝ => p + s • (x - p)) (x - p) t := by
      have := ((hasDerivAt_id t).smul_const (x - p)).const_add p
      simpa using this
    have h3 := (((h.diff hm).clm_apply (hasFDerivAt_const a _)).clm_apply
      (hasFDerivAt_const b _)).comp_hasDerivAt t h1
    have h4 := (hasDerivAt_pow 2 t).mul h3
    refine h4.congr_deriv ?_
    simp only [primD, ContinuousLinearMap.add_apply, ContinuousLinearMap.comp_apply,
      ContinuousLinearMap.flip_apply, ContinuousLinearMap.coe_smul', Pi.smul_apply,
      ContinuousLinearMap.id_apply, ContinuousLinearMap.smul_apply, map_zero, add_zero,
      Function.comp_apply, smul_eq_mul]
    have c1 := h.cyclic _ hm a (x - p) b
    have c2 := hskewD _ hm (x - p) b a
    have c3 := hskewD _ hm b a (x - p)
    have c4 := h.skew _ hm b a
    rw [c4]
    norm_num
    simp only [_root_.map_sub, ContinuousLinearMap.sub_apply] at c1 c2 c3 ⊢
    linear_combination (t ^ 2) * (c2 + c3 - c1)
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd ((hint a b).sub (hint b a))]
  simp

/-! ### Pullbacks -/

variable {U : Type} [NormedAddCommGroup U] [NormedSpace ℝ U]

def pull (F : U → V) (a : V → V →L[ℝ] ℝ) (x : U) : U →L[ℝ] ℝ := (a (F x)).comp (fderiv ℝ F x)

theorem pathInt_pull {F : U → V} {a : V → V →L[ℝ] ℝ} {z : ℝ → U}
    (hF : ∀ t ∈ Icc (0 : ℝ) 1, DifferentiableAt ℝ F (z t))
    (hz : ∀ t ∈ Icc (0 : ℝ) 1, DifferentiableAt ℝ z t) :
    pathInt a (F ∘ z) = pathInt (pull F a) z := by
  refine intervalIntegral.integral_congr fun t ht => ?_
  rw [uIcc_of_le zero_le_one] at ht
  have h := ((hF t ht).hasFDerivAt.comp_hasDerivAt t (hz t ht).hasDerivAt).deriv
  simp only [pull, Function.comp_apply, ContinuousLinearMap.comp_apply]
  rw [h]

theorem pull_smooth {F : U → V} {a : V → V →L[ℝ] ℝ} {x : U} (hF : ContDiffAt ℝ 2 F x)
    (ha : ContDiffAt ℝ 1 a (F x)) : ContDiffAt ℝ 1 (pull F a) x :=
  (ha.comp x (hF.of_le (by norm_num))).clm_comp (hF.fderiv_right (m := 1) (by norm_num))

theorem pull_d {F : U → V} {a : V → V →L[ℝ] ℝ} {x : U} (hF : ContDiffAt ℝ 2 F x)
    (ha : ContDiffAt ℝ 1 a (F x)) (u v : U) :
    fderiv ℝ (pull F a) x u v - fderiv ℝ (pull F a) x v u =
      fderiv ℝ a (F x) (fderiv ℝ F x u) (fderiv ℝ F x v) -
        fderiv ℝ a (F x) (fderiv ℝ F x v) (fderiv ℝ F x u) := by
  have h1 : HasFDerivAt F (fderiv ℝ F x) x := (hF.differentiableAt (by norm_num)).hasFDerivAt
  have h2 : HasFDerivAt (fderiv ℝ F) (fderiv ℝ (fderiv ℝ F) x) x :=
    ((hF.fderiv_right (m := 1) (by norm_num)).differentiableAt le_rfl).hasFDerivAt
  have h3 := (ha.differentiableAt le_rfl).hasFDerivAt.comp x h1
  have h4 := h3.clm_comp h2
  have h5 : fderiv ℝ (pull F a) x = _ := h4.fderiv
  have hsym : fderiv ℝ (fderiv ℝ F) x u v = fderiv ℝ (fderiv ℝ F) x v u :=
    second_derivative_symmetric_of_eventually (f := F) (f' := fderiv ℝ F)
      ((hF.eventually (by simp)).mono fun y hy => (hy.differentiableAt (by norm_num)).hasFDerivAt)
      h2 u v
  rw [h5]
  simp only [ContinuousLinearMap.add_apply, ContinuousLinearMap.comp_apply,
    ContinuousLinearMap.compL_apply, ContinuousLinearMap.flip_apply, Function.comp_apply]
  rw [hsym]
  abel

/-! ### Segments, and Green's formula on a triangle -/

def seg (x y : V) (t : ℝ) : V := x + t • (y - x)

def segInt (a : V → V →L[ℝ] ℝ) (x y : V) : ℝ := ∫ t in (0 : ℝ)..1, a (seg x y t) (y - x)

def loop (a : V → V →L[ℝ] ℝ) (x y z : V) : ℝ := segInt a x y + segInt a y z - segInt a x z

theorem seg_zero (x y : V) : seg x y 0 = x := by simp [seg]

theorem seg_one (x y : V) : seg x y 1 = y := by simp [seg]

theorem seg_deriv (x y : V) (t : ℝ) : HasDerivAt (seg x y) (y - x) t := by
  have := ((hasDerivAt_id t).smul_const (y - x)).const_add x
  rw [one_smul] at this
  exact this

theorem seg_contDiff (x y : V) : ContDiff ℝ ∞ (seg x y) :=
  contDiff_const.add (contDiff_id.smul contDiff_const)

theorem segInt_eq (a : V → V →L[ℝ] ℝ) (x y : V) : segInt a x y = pathInt a (seg x y) := by
  unfold segInt pathInt
  simp only [(seg_deriv x y _).deriv]

theorem good_seg {W : Set V} (hW : Convex ℝ W) {x y : V} (hx : x ∈ W) (hy : y ∈ W) :
    GoodPath W (seg x y) :=
  ⟨fun _ ht => seg_mem hW hx hy ht,
    fun _ _ => (seg_contDiff x y).contDiffAt.of_le (by exact_mod_cast le_top)⟩

theorem loop_closed [FiniteDimensional ℝ V] {a : V → V →L[ℝ] ℝ} {W : Set V} (h : Closed a W)
    (hW : Convex ℝ W) (hWo : IsOpen W) {x y z : V} (hx : x ∈ W) (hy : y ∈ W) (hz : z ∈ W) :
    loop a x y z = 0 := by
  obtain ⟨H, hH⟩ := h.exists_potential hW hWo
  unfold loop
  rw [segInt_eq, segInt_eq, segInt_eq, hH _ (good_seg hW hx hy), hH _ (good_seg hW hy hz),
    hH _ (good_seg hW hx hz)]
  simp only [seg_zero, seg_one]
  ring

/-- The alternating sum of loops around the faces of a tetrahedron cancels. -/
theorem loop_tetra (a : V → V →L[ℝ] ℝ) (x y z u : V) :
    loop a y z u - loop a x z u + loop a x y u - loop a x y z = 0 := by
  unfold loop; ring

def Tri : Set (ℝ × ℝ) := {p | 0 ≤ p.1 ∧ 0 ≤ p.2 ∧ p.1 + p.2 ≤ 1}

theorem Tri_compact : IsCompact Tri := by
  refine (isCompact_Icc (a := ((0 : ℝ), (0 : ℝ))) (b := (1, 1))).of_isClosed_subset ?_ ?_
  · exact (isClosed_le continuous_const continuous_fst).inter
      ((isClosed_le continuous_const continuous_snd).inter
        (isClosed_le (continuous_fst.add continuous_snd) continuous_const))
  · rintro ⟨s, t⟩ ⟨h1, h2, h3⟩
    simp only at h1 h2 h3
    exact ⟨⟨h1, h2⟩, ⟨by show s ≤ 1; linarith, by show t ≤ 1; linarith⟩⟩

theorem Tri_meas : MeasurableSet Tri := Tri_compact.isClosed.measurableSet

theorem Tri_integrable {f : ℝ × ℝ → ℝ} (hf : Continuous f) : Integrable (Tri.indicator f) :=
  (hf.continuousOn.integrableOn_compact Tri_compact).integrable_indicator Tri_meas

theorem Tri_iter_first {f : ℝ × ℝ → ℝ} (hf : Continuous f) :
    ∫ p in Tri, f p = ∫ t in (0 : ℝ)..1, ∫ s in (0 : ℝ)..(1 - t), f (s, t) := by
  rw [← MeasureTheory.integral_indicator Tri_meas, Measure.volume_eq_prod,
    integral_prod_symm _ (by rw [← Measure.volume_eq_prod]; exact Tri_integrable hf),
    intervalIntegral.integral_of_le zero_le_one, ← integral_Icc_eq_integral_Ioc,
    ← MeasureTheory.integral_indicator measurableSet_Icc]
  refine integral_congr_ae (Eventually.of_forall fun t => ?_)
  by_cases ht : t ∈ Icc (0 : ℝ) 1
  · have h1 : (fun s => Tri.indicator f (s, t)) = (Icc 0 (1 - t)).indicator (fun s => f (s, t)) := by
      funext s
      have : (s, t) ∈ Tri ↔ s ∈ Icc 0 (1 - t) := by
        refine ⟨fun h => ⟨h.1, le_sub_iff_add_le.2 h.2.2⟩,
          fun h => ⟨h.1, ht.1, le_sub_iff_add_le.1 h.2⟩⟩
      by_cases hs : s ∈ Icc 0 (1 - t)
      · rw [indicator_of_mem hs, indicator_of_mem (this.2 hs)]
      · rw [indicator_of_not_mem hs, indicator_of_not_mem fun h => hs (this.1 h)]
    simp only [h1, indicator_of_mem ht]
    rw [MeasureTheory.integral_indicator measurableSet_Icc, integral_Icc_eq_integral_Ioc,
      ← intervalIntegral.integral_of_le (by linarith [ht.2])]
  · have h1 : (fun s => Tri.indicator f (s, t)) = fun _ => 0 := by
      funext s
      refine indicator_of_not_mem (fun h => ht ⟨h.2.1, ?_⟩) _
      have h2 := h.2.2
      have h3 := h.1
      simp only at h2 h3
      linarith
    simp only [h1, MeasureTheory.integral_zero, indicator_of_not_mem ht]

theorem Tri_iter_second {f : ℝ × ℝ → ℝ} (hf : Continuous f) :
    ∫ p in Tri, f p = ∫ s in (0 : ℝ)..1, ∫ t in (0 : ℝ)..(1 - s), f (s, t) := by
  have hsw : ∫ p in Tri, f p = ∫ p in Tri, f p.swap := by
    have h := Measure.measurePreserving_swap (μ := (volume : Measure ℝ)) (ν := (volume : Measure ℝ))
    have himg : Prod.swap ⁻¹' Tri = Tri := by
      ext ⟨s, t⟩
      simp only [Tri, mem_preimage, Prod.swap_prod_mk, mem_setOf_eq]
      constructor
      · rintro ⟨a, b, c⟩; exact ⟨b, a, by linarith⟩
      · rintro ⟨a, b, c⟩; exact ⟨b, a, by linarith⟩
    have h2 := h.setIntegral_preimage_emb MeasurableEquiv.prodComm.measurableEmbedding f Tri
    rw [himg] at h2
    rw [Measure.volume_eq_prod]
    exact h2.symm
  rw [hsw, Tri_iter_first (show Continuous fun p : ℝ × ℝ => f p.swap from
    hf.comp continuous_swap)]
  rfl

def det2 (u v : ℂ) : ℝ := u.re * v.im - u.im * v.re

set_option maxHeartbeats 1000000 in
theorem green_triangle {β : ℂ → ℂ →L[ℝ] ℝ} (hβ : ContDiff ℝ 1 β) {g : ℂ → ℝ}
    (hg : Continuous g) (hd : ∀ y u v, fderiv ℝ β y u v - fderiv ℝ β y v u = g y * det2 u v)
    (a b c : ℂ) :
    loop β a b c = ∫ p in Tri, g (a + p.1 • (b - a) + p.2 • (c - a)) * det2 (b - a) (c - a) := by
  set A : ℝ × ℝ → ℂ := fun p => a + p.1 • (b - a) + p.2 • (c - a) with hA
  have hAc : Continuous A := by fun_prop
  set P : ℝ → ℝ → ℝ := fun s t => β (A (s, t)) (b - a) with hP
  set Q : ℝ → ℝ → ℝ := fun s t => β (A (s, t)) (c - a) with hQ
  have hβc : Continuous β := hβ.continuous
  have hβd : Continuous (fderiv ℝ β) := hβ.continuous_fderiv le_rfl
  have hQs : ∀ s t, HasDerivAt (fun s => Q s t) (fderiv ℝ β (A (s, t)) (b - a) (c - a)) s := by
    intro s t
    have h1 : HasDerivAt (fun s => A (s, t)) (b - a) s := by
      have := (((hasDerivAt_id s).smul_const (b - a)).const_add a).add_const (t • (c - a))
      rw [one_smul] at this
      exact this
    have h2 := (hβ.differentiable le_rfl (A (s, t))).hasFDerivAt.comp_hasDerivAt s h1
    have h3 := h2.clm_apply (hasDerivAt_const s (c - a))
    rw [map_zero, add_zero] at h3
    exact h3
  have hPt : ∀ s t, HasDerivAt (fun t => P s t) (fderiv ℝ β (A (s, t)) (c - a) (b - a)) t := by
    intro s t
    have h1 : HasDerivAt (fun t => A (s, t)) (c - a) t := by
      have := ((hasDerivAt_id t).smul_const (c - a)).const_add (a + s • (b - a))
      rw [one_smul] at this
      exact this
    have h2 := (hβ.differentiable le_rfl (A (s, t))).hasFDerivAt.comp_hasDerivAt t h1
    have h3 := h2.clm_apply (hasDerivAt_const t (b - a))
    rw [map_zero, add_zero] at h3
    exact h3
  set fQ : ℝ × ℝ → ℝ := fun p => fderiv ℝ β (A p) (b - a) (c - a) with hfQ
  set fP : ℝ × ℝ → ℝ := fun p => fderiv ℝ β (A p) (c - a) (b - a) with hfP
  have hfQc : Continuous fQ := ((hβd.comp hAc).clm_apply continuous_const).clm_apply
    continuous_const
  have hfPc : Continuous fP := ((hβd.comp hAc).clm_apply continuous_const).clm_apply
    continuous_const
  have hPc : Continuous fun p : ℝ × ℝ => P p.1 p.2 := (hβc.comp hAc).clm_apply continuous_const
  have hQc : Continuous fun p : ℝ × ℝ => Q p.1 p.2 := (hβc.comp hAc).clm_apply continuous_const
  have hIQ : ∫ p in Tri, fQ p = ∫ t in (0 : ℝ)..1, (Q (1 - t) t - Q 0 t) := by
    rw [Tri_iter_first hfQc]
    refine intervalIntegral.integral_congr fun t _ => ?_
    exact intervalIntegral.integral_eq_sub_of_hasDerivAt (fun s _ => hQs s t)
      ((hfQc.comp (continuous_id.prod_mk continuous_const)).intervalIntegrable _ _)
  have hIP : ∫ p in Tri, fP p = ∫ s in (0 : ℝ)..1, (P s (1 - s) - P s 0) := by
    rw [Tri_iter_second hfPc]
    refine intervalIntegral.integral_congr fun s _ => ?_
    exact intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t _ => hPt s t)
      ((hfPc.comp (continuous_const.prod_mk continuous_id)).intervalIntegrable _ _)
  have hR : ∫ p in Tri, g (A p) * det2 (b - a) (c - a) = ∫ p in Tri, (fQ p - fP p) := by
    refine setIntegral_congr_fun Tri_meas fun p _ => ?_
    exact (hd (A p) (b - a) (c - a)).symm
  have hcQ1 : Continuous fun t : ℝ => Q (1 - t) t :=
    hQc.comp ((continuous_const.sub continuous_id).prod_mk continuous_id)
  have hcQ0 : Continuous fun t : ℝ => Q 0 t := hQc.comp (continuous_const.prod_mk continuous_id)
  have hcP1 : Continuous fun s : ℝ => P s (1 - s) :=
    hPc.comp (continuous_id.prod_mk (continuous_const.sub continuous_id))
  have hcP1' : Continuous fun t : ℝ => P (1 - t) t :=
    hPc.comp ((continuous_const.sub continuous_id).prod_mk continuous_id)
  have hcP0 : Continuous fun s : ℝ => P s 0 := hPc.comp (continuous_id.prod_mk continuous_const)
  have hflip : ∫ s in (0 : ℝ)..1, P s (1 - s) = ∫ t in (0 : ℝ)..1, P (1 - t) t := by
    have h := intervalIntegral.integral_comp_sub_left (a := (0 : ℝ)) (b := 1)
      (fun s => P s (1 - s)) 1
    simp only [sub_self, sub_zero, sub_sub_cancel] at h
    exact h.symm
  have h1 : segInt β a b = ∫ s in (0 : ℝ)..1, P s 0 := by
    refine intervalIntegral.integral_congr fun s _ => ?_
    simp only [hP, hA, seg, zero_smul, add_zero]
  have h2 : segInt β a c = ∫ t in (0 : ℝ)..1, Q 0 t := by
    refine intervalIntegral.integral_congr fun t _ => ?_
    simp only [hQ, hA, seg, zero_smul, add_zero]
  have h3 : segInt β b c = ∫ t in (0 : ℝ)..1, (Q (1 - t) t - P (1 - t) t) := by
    refine intervalIntegral.integral_congr fun t _ => ?_
    have e1 : seg b c t = A (1 - t, t) := by
      simp only [seg, hA]
      module
    have e2 : c - b = (c - a) - (b - a) := by abel
    simp only [hP, hQ, e1]
    rw [e2, map_sub]
  show loop β a b c = ∫ p in Tri, g (A p) * det2 (b - a) (c - a)
  rw [hR, integral_sub
    (hfQc.continuousOn.integrableOn_compact Tri_compact)
    (hfPc.continuousOn.integrableOn_compact Tri_compact), hIQ, hIP]
  unfold loop
  rw [h1, h2, h3,
    intervalIntegral.integral_sub (hcQ1.intervalIntegrable _ _) (hcQ0.intervalIntegrable _ _),
    intervalIntegral.integral_sub (hcP1.intervalIntegrable _ _) (hcP0.intervalIntegrable _ _),
    intervalIntegral.integral_sub (hcQ1.intervalIntegrable _ _) (hcP1'.intervalIntegrable _ _),
    hflip]
  ring

/-- If the density is supported inside a positively oriented triangle, the loop around it is the
total integral. -/
theorem loop_eq_integral {β : ℂ → ℂ →L[ℝ] ℝ} (hβ : ContDiff ℝ 1 β) {g : ℂ → ℝ}
    (hg : Continuous g) (hd : ∀ y u v, fderiv ℝ β y u v - fderiv ℝ β y v u = g y * det2 u v)
    (a b c : ℂ) (hpos : 0 < det2 (b - a) (c - a))
    (hsupp : ∀ y, y ∉ convexHull ℝ {a, b, c} → g y = 0) :
    loop β a b c = ∫ y, g y := by
  rw [green_triangle hβ hg hd]
  set A : ℝ × ℝ → ℂ := fun p => a + p.1 • (b - a) + p.2 • (c - a) with hA
  have hAim : convexHull ℝ {a, b, c} ⊆ A '' Tri := by
    refine convexHull_min ?_ ?_
    · rintro y (rfl | rfl | rfl)
      · exact ⟨(0, 0), ⟨le_rfl, le_rfl, by norm_num⟩, by simp [hA]⟩
      · exact ⟨(1, 0), ⟨zero_le_one, le_rfl, by norm_num⟩, by simp [hA]⟩
      · exact ⟨(0, 1), ⟨le_rfl, zero_le_one, by norm_num⟩, by simp [hA]⟩
    · rintro _ ⟨p, hp, rfl⟩ _ ⟨q, hq, rfl⟩ s t hs ht hst
      refine ⟨s • p + t • q, ?_, ?_⟩
      · refine ⟨?_, ?_, ?_⟩
        · exact add_nonneg (mul_nonneg hs hp.1) (mul_nonneg ht hq.1)
        · exact add_nonneg (mul_nonneg hs hp.2.1) (mul_nonneg ht hq.2.1)
        · have h1 := mul_le_mul_of_nonneg_left hp.2.2 hs
          have h2 := mul_le_mul_of_nonneg_left hq.2.2 ht
          simp only [Prod.fst_add, Prod.smul_fst, Prod.snd_add, Prod.smul_snd, smul_eq_mul]
          linarith
      · simp only [hA, Prod.fst_add, Prod.smul_fst, Prod.snd_add, Prod.smul_snd, smul_eq_mul]
        have : s = 1 - t := by linarith
        subst this
        module
  set e := Complex.measurableEquivRealProd with he
  set L : ℝ × ℝ →L[ℝ] ℝ × ℝ :=
    ((b - a).re • ContinuousLinearMap.fst ℝ ℝ ℝ +
      (c - a).re • ContinuousLinearMap.snd ℝ ℝ ℝ).prod
    ((b - a).im • ContinuousLinearMap.fst ℝ ℝ ℝ +
      (c - a).im • ContinuousLinearMap.snd ℝ ℝ ℝ) with hL
  set F : ℝ × ℝ → ℝ × ℝ := fun p => e (A p) with hF
  have hFL : F = fun p => (a.re, a.im) + L p := by
    funext p
    refine Prod.ext ?_ ?_
    · show (A p).re = a.re + ((b - a).re * p.1 + (c - a).re * p.2)
      simp only [hA, Complex.add_re, Complex.real_smul, Complex.mul_re, Complex.ofReal_re,
        Complex.ofReal_im, zero_mul, sub_zero]
      ring
    · show (A p).im = a.im + ((b - a).im * p.1 + (c - a).im * p.2)
      simp only [hA, Complex.add_im, Complex.real_smul, Complex.mul_im, Complex.ofReal_re,
        Complex.ofReal_im, zero_mul, add_zero]
      ring
  have hFd : ∀ p, HasFDerivAt F L p := by
    intro p
    rw [hFL]
    exact L.hasFDerivAt.const_add _
  have hdet : L.det = det2 (b - a) (c - a) := by
    show LinearMap.det (L : ℝ × ℝ →ₗ[ℝ] ℝ × ℝ) = _
    rw [← LinearMap.det_toMatrix (Basis.finTwoProd ℝ), Matrix.det_fin_two]
    simp only [LinearMap.toMatrix_apply, Basis.finTwoProd_zero, Basis.finTwoProd_one,
      Basis.coe_finTwoProd_repr, hL, ContinuousLinearMap.coe_coe, ContinuousLinearMap.prod_apply,
      ContinuousLinearMap.add_apply, ContinuousLinearMap.coe_smul', ContinuousLinearMap.coe_fst',
      ContinuousLinearMap.coe_snd', Pi.smul_apply, smul_eq_mul, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.head_cons, mul_one, mul_zero, add_zero, zero_add, det2]
    ring
  have hinj : InjOn F Tri := by
    intro p _ q _ hpq
    rw [hFL] at hpq
    have h := add_left_cancel hpq
    have h1 : (b - a).re * p.1 + (c - a).re * p.2 = (b - a).re * q.1 + (c - a).re * q.2 :=
      congrArg Prod.fst h
    have h2 : (b - a).im * p.1 + (c - a).im * p.2 = (b - a).im * q.1 + (c - a).im * q.2 :=
      congrArg Prod.snd h
    have hD : det2 (b - a) (c - a) ≠ 0 := hpos.ne'
    unfold det2 at hD
    refine Prod.ext ?_ ?_
    · refine mul_left_cancel₀ hD ?_
      linear_combination (c - a).im * h1 - (c - a).re * h2
    · refine mul_left_cancel₀ hD ?_
      linear_combination (b - a).re * h2 - (b - a).im * h1
  have hcv := integral_image_eq_integral_abs_det_fderiv_smul (volume : Measure (ℝ × ℝ))
    Tri_meas (fun p _ => (hFd p).hasFDerivWithinAt) hinj (fun q => g (e.symm q))
  have hmp := Complex.volume_preserving_equiv_real_prod.setIntegral_image_emb
    e.measurableEmbedding (fun q => g (e.symm q)) (A '' Tri)
  have himg : e '' (A '' Tri) = F '' Tri := by
    rw [image_image]
  rw [← he] at hmp
  rw [himg] at hmp
  simp only [MeasurableEquiv.symm_apply_apply] at hmp
  have hsupp' : ∫ y in A '' Tri, g y = ∫ y, g y :=
    setIntegral_eq_integral_of_forall_compl_eq_zero
      fun y hy => hsupp y fun h => hy (hAim h)
  rw [← hsupp', ← hmp, hcv]
  refine setIntegral_congr_fun Tri_meas fun p _ => ?_
  simp only [hF, MeasurableEquiv.symm_apply_apply, hdet, abs_of_pos hpos, smul_eq_mul]
  ring

end ImplicitAtlas.Impl.Full.GW.GromovEnergyBound.Forms
