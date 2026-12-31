import ImplicitAtlas.Impl.Full.GW.AtlasRegularity.GeometricFamily.Limits.Extract

/-!
Solutions have smooth fields, with first and second derivative bounds on the
compact disks and on the necks. A pointwise limit of fields with such bounds
is differentiable and the derivatives converge (Pardon arXiv:1309.2370v6,
B.7, B.10.4).
-/

noncomputable section

open MeasureTheory Filter Metric Set
open scoped Manifold Topology ContDiff
open ImplicitAtlas.Full ImplicitAtlas.Full.GW ImplicitAtlas.Full.GW.Vertical
open ImplicitAtlas.Full.AN ImplicitAtlas.Full.EL
open ImplicitAtlas.Full.GW.AtlasFamily

namespace ImplicitAtlas.Impl.Full.GW.AtlasRegularity.GeometricFamily.Limits

variable {I : Context} {g : G I} {w : W g}

local instance vfinSmooth (I : Context) : FiniteDimensional ℝ I.V := I.J.ac.finite

/-! ### Calculus -/

section Calculus

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]

/-- Two derivatives, bounded by `M` at every point of `s`. -/
def Bounded2 (G : E → F) (s : Set E) (M : ℝ) : Prop :=
  (∀ y ∈ s, ContDiffAt ℝ 2 G y) ∧ (∀ y ∈ s, ‖fderiv ℝ G y‖ ≤ M) ∧
    ∀ y ∈ s, ‖fderiv ℝ (fderiv ℝ G) y‖ ≤ M

theorem Bounded2.mono {G : E → F} {s t : Set E} {M N : ℝ} (h : Bounded2 G s M) (hs : t ⊆ s)
    (hM : M ≤ N) : Bounded2 G t N :=
  ⟨fun y hy => h.1 y (hs hy), fun y hy => (h.2.1 y (hs hy)).trans hM,
    fun y hy => (h.2.2 y (hs hy)).trans hM⟩

theorem Bounded2.lipschitz {G : E → F} {s : Set E} {M : ℝ} (h : Bounded2 G s M)
    (hs : Convex ℝ s) {y z : E} (hy : y ∈ s) (hz : z ∈ s) : ‖G y - G z‖ ≤ M * ‖y - z‖ :=
  hs.norm_image_sub_le_of_norm_fderiv_le
    (fun x hx => (h.1 x hx).differentiableAt (by norm_num)) h.2.1 hz hy

theorem Bounded2.fderiv_lipschitz {G : E → F} {s : Set E} {M : ℝ} (h : Bounded2 G s M)
    (hs : Convex ℝ s) {y z : E} (hy : y ∈ s) (hz : z ∈ s) :
    ‖fderiv ℝ G y - fderiv ℝ G z‖ ≤ M * ‖y - z‖ :=
  hs.norm_image_sub_le_of_norm_fderiv_le
    (fun x hx => ((h.1 x hx).fderiv_right (m := 1) (by norm_num)).differentiableAt le_rfl)
    h.2.2 hz hy

/-- A uniform Lipschitz bound lets the evaluation point move. -/
theorem tendsto_lipschitz_apply {f : ℕ → E → F} {s : Set E} {K : ℝ} {x : ℕ → E} {a : E} {L : F}
    (hf : ∀ᶠ n in atTop, ∀ y ∈ s, ∀ z ∈ s, ‖f n y - f n z‖ ≤ K * ‖y - z‖)
    (ha : a ∈ s) (hx : ∀ᶠ n in atTop, x n ∈ s) (hxa : Tendsto x atTop (𝓝 a))
    (h : Tendsto (fun n => f n a) atTop (𝓝 L)) :
    Tendsto (fun n => f n (x n)) atTop (𝓝 L) := by
  have h0 : Tendsto (fun n => f n (x n) - f n a) atTop (𝓝 0) := by
    refine squeeze_zero_norm' (a := fun n => K * ‖x n - a‖) ?_ ?_
    · filter_upwards [hf, hx] with n hn hxn
      exact hn _ hxn _ ha
    · have := (tendsto_iff_norm_sub_tendsto_zero.1 hxa).const_mul K
      simpa using this
  simpa using h0.add h

theorem tendsto_clm_of_apply [FiniteDimensional ℝ E] {A : ℕ → E →L[ℝ] F} {B : E →L[ℝ] F}
    (h : ∀ v, Tendsto (fun n => A n v) atTop (𝓝 (B v))) : Tendsto A atTop (𝓝 B) := by
  obtain ⟨C, hC, hb⟩ := (Module.finBasis ℝ E).exists_opNorm_le (F := F)
  rw [tendsto_iff_norm_sub_tendsto_zero]
  have hs : Tendsto (fun n => ∑ i, ‖(A n - B) (Module.finBasis ℝ E i)‖) atTop (𝓝 0) := by
    have : Tendsto (fun n => ∑ i, ‖(A n - B) (Module.finBasis ℝ E i)‖) atTop
        (𝓝 (∑ i : Fin (Module.finrank ℝ E), (0 : ℝ))) := by
      refine tendsto_finset_sum _ (fun i _ => ?_)
      have := tendsto_iff_norm_sub_tendsto_zero.1 (h (Module.finBasis ℝ E i))
      simpa using this
    simpa using this
  refine squeeze_zero (fun n => norm_nonneg _) (fun n => ?_)
    (by simpa using hs.const_mul C)
  refine hb (Finset.sum_nonneg (fun i _ => norm_nonneg _)) (fun i => ?_)
  exact Finset.single_le_sum (f := fun i => ‖(A n - B) (Module.finBasis ℝ E i)‖)
    (fun i _ => norm_nonneg _) (Finset.mem_univ i)

/-- Pointwise convergence with a uniform Lipschitz bound on the derivative
gives convergence of the derivative and differentiability of the limit. -/
theorem hasFDerivAt_of_tendsto_bounded [FiniteDimensional ℝ E] [CompleteSpace F]
    {f : ℕ → E → F} {G : E → F} {y0 : E} {r K : ℝ} (hr : 0 < r) (hK : 0 ≤ K)
    (hd : ∀ᶠ n in atTop, ∀ y ∈ ball y0 r, DifferentiableAt ℝ (f n) y)
    (hL : ∀ᶠ n in atTop, ∀ y ∈ ball y0 r, ‖fderiv ℝ (f n) y - fderiv ℝ (f n) y0‖ ≤ K * ‖y - y0‖)
    (hp : ∀ y ∈ ball y0 r, Tendsto (fun n => f n y) atTop (𝓝 (G y))) :
    ∃ L : E →L[ℝ] F, Tendsto (fun n => fderiv ℝ (f n) y0) atTop (𝓝 L) ∧ HasFDerivAt G L y0 := by
  have taylor : ∀ᶠ n in atTop, ∀ y ∈ ball y0 r,
      ‖f n y - f n y0 - fderiv ℝ (f n) y0 (y - y0)‖ ≤ K * ‖y - y0‖ ^ 2 := by
    filter_upwards [hd, hL] with n hdn hLn y hy
    have hsub : closedBall y0 ‖y - y0‖ ⊆ ball y0 r :=
      closedBall_subset_ball (by rwa [mem_ball, dist_eq_norm] at hy)
    have h := (convex_closedBall y0 ‖y - y0‖).norm_image_sub_le_of_norm_fderiv_le'
      (f := f n) (φ := fderiv ℝ (f n) y0) (C := K * ‖y - y0‖)
      (fun x hx => hdn x (hsub hx))
      (fun x hx => (hLn x (hsub hx)).trans
        (mul_le_mul_of_nonneg_left (by rwa [mem_closedBall, dist_eq_norm] at hx) hK))
      (mem_closedBall_self (norm_nonneg _))
      (by rw [mem_closedBall, dist_eq_norm] : y ∈ closedBall y0 ‖y - y0‖)
    rwa [pow_two, ← mul_assoc]
  have conv : ∀ v : E, ∃ l, Tendsto (fun n => fderiv ℝ (f n) y0 v) atTop (𝓝 l) := by
    intro v
    refine cauchySeq_tendsto_of_complete (Metric.cauchySeq_iff'.2 (fun ε hε => ?_))
    obtain ⟨t, ht0, htr, hte⟩ : ∃ t : ℝ, 0 < t ∧ t * ‖v‖ < r ∧ 2 * (K * t * ‖v‖ ^ 2) < ε / 2 := by
      have h1 : Tendsto (fun t : ℝ => t * ‖v‖) (𝓝[>] 0) (𝓝 0) := by
        have : Tendsto (fun t : ℝ => t * ‖v‖) (𝓝 0) (𝓝 (0 * ‖v‖)) :=
          tendsto_id.mul tendsto_const_nhds
        rw [zero_mul] at this
        exact this.mono_left nhdsWithin_le_nhds
      have h2 : Tendsto (fun t : ℝ => 2 * (K * t * ‖v‖ ^ 2)) (𝓝[>] 0) (𝓝 0) := by
        have : Tendsto (fun t : ℝ => 2 * (K * t * ‖v‖ ^ 2)) (𝓝 0)
            (𝓝 (2 * (K * 0 * ‖v‖ ^ 2))) :=
          tendsto_const_nhds.mul ((tendsto_const_nhds.mul tendsto_id).mul tendsto_const_nhds)
        rw [mul_zero, zero_mul, mul_zero] at this
        exact this.mono_left nhdsWithin_le_nhds
      obtain ⟨t, ⟨ht1, ht2⟩, ht3⟩ := ((h1.eventually_lt_const hr).and
        (h2.eventually_lt_const (half_pos hε))).and self_mem_nhdsWithin |>.exists
      exact ⟨t, ht3, ht1, ht2⟩
    have hmem : y0 + t • v ∈ ball y0 r := by
      rw [mem_ball, dist_eq_norm, add_sub_cancel_left, norm_smul, Real.norm_of_nonneg ht0.le]
      exact htr
    set Q : ℕ → F := fun n => t⁻¹ • (f n (y0 + t • v) - f n y0) with hQ
    have hQc : CauchySeq Q :=
      ((hp _ hmem).sub (hp _ (mem_ball_self hr))).const_smul t⁻¹ |>.cauchySeq
    have near : ∀ᶠ n in atTop, ‖fderiv ℝ (f n) y0 v - Q n‖ ≤ K * t * ‖v‖ ^ 2 := by
      filter_upwards [taylor] with n hn
      have h := hn _ hmem
      rw [add_sub_cancel_left, _root_.map_smul, norm_smul, Real.norm_of_nonneg ht0.le] at h
      have e : fderiv ℝ (f n) y0 v - Q n =
          -(t⁻¹ • (f n (y0 + t • v) - f n y0 - t • fderiv ℝ (f n) y0 v)) := by
        rw [hQ, smul_sub t⁻¹ (f n (y0 + t • v) - f n y0), smul_smul,
          inv_mul_cancel₀ ht0.ne', one_smul, neg_sub]
      rw [e, norm_neg, norm_smul, norm_inv, Real.norm_of_nonneg ht0.le, inv_mul_le_iff₀ ht0]
      calc _ ≤ K * (t * ‖v‖) ^ 2 := h
        _ = t * (K * t * ‖v‖ ^ 2) := by ring
    obtain ⟨N1, hN1⟩ := Metric.cauchySeq_iff'.1 hQc (ε / 4) (div_pos hε (by norm_num))
    obtain ⟨N2, hN2⟩ := eventually_atTop.1 near
    refine ⟨max N1 N2, fun n hn => ?_⟩
    have a := hN2 n (le_trans (le_max_right _ _) hn)
    have b := hN2 (max N1 N2) (le_max_right _ _)
    have c1 := hN1 n (le_trans (le_max_left _ _) hn)
    have c2 := hN1 (max N1 N2) (le_max_left _ _)
    rw [← dist_eq_norm] at a b
    have t1 := dist_triangle4 (fderiv ℝ (f n) y0 v) (Q n) (Q N1) (Q (max N1 N2))
    have t2 := dist_triangle (fderiv ℝ (f n) y0 v) (Q (max N1 N2))
      (fderiv ℝ (f (max N1 N2)) y0 v)
    rw [dist_comm (Q N1) (Q (max N1 N2))] at t1
    rw [dist_comm (Q (max N1 N2))] at t2
    linarith
  choose L hLim using conv
  let Llin : E →ₗ[ℝ] F :=
    { toFun := L
      map_add' := fun u v => tendsto_nhds_unique (hLim (u + v))
        (by simpa only [map_add] using (hLim u).add (hLim v))
      map_smul' := fun c v => tendsto_nhds_unique (hLim (c • v))
        (by simpa only [_root_.map_smul, RingHom.id_apply] using (hLim v).const_smul c) }
  let Lc : E →L[ℝ] F := LinearMap.toContinuousLinearMap Llin
  have hc : Tendsto (fun n => fderiv ℝ (f n) y0) atTop (𝓝 Lc) := tendsto_clm_of_apply hLim
  refine ⟨Lc, hc, ?_⟩
  have bound : ∀ y ∈ ball y0 r, ‖G y - G y0 - Lc (y - y0)‖ ≤ K * ‖y - y0‖ ^ 2 := by
    intro y hy
    refine le_of_tendsto (((hp y hy).sub (hp _ (mem_ball_self hr))).sub (hLim (y - y0))).norm ?_
    filter_upwards [taylor] with n hn
    exact hn y hy
  refine HasFDerivAtFilter.of_isLittleO (Asymptotics.isLittleO_iff.2 (fun c hc => ?_))
  have h1 : ∀ᶠ y in 𝓝 y0, y ∈ ball y0 r := ball_mem_nhds _ hr
  have h2 : ∀ᶠ y in 𝓝 y0, K * ‖y - y0‖ < c := by
    have : Tendsto (fun y => K * ‖y - y0‖) (𝓝 y0) (𝓝 (K * ‖y0 - y0‖)) :=
      tendsto_const_nhds.mul ((tendsto_id.sub tendsto_const_nhds).norm)
    rw [sub_self, norm_zero, mul_zero] at this
    exact this.eventually_lt_const hc
  filter_upwards [h1, h2] with y hy1 hy2
  refine (bound y hy1).trans ?_
  rw [pow_two, ← mul_assoc]
  exact mul_le_mul_of_nonneg_right hy2.le (norm_nonneg _)

end Calculus

/-! ### Smoothness of the maps of solutions -/

/-- A solution identified with a point of the slice is smooth on the
normalization. -/
theorem smooth_map {p : g.D.P} {ξ : (w.f p).X} (h : (w.read p ξ).val.val = w.tuple p ξ) :
    letI := I.J.ac.manifold
    ContMDiff 𝓘(ℝ,ℂ) 𝓘(ℝ,I.V) ∞ (fun z => g.tube.exp (g.u p ((g.D.norm p).ν z))
      (w.fld p ξ ((g.D.norm p).ν z))) := by
  letI := I.J.ac.manifold
  have hm := (w.read p ξ).val.property
  rw [h] at hm
  exact hm.2.1

/-- Along a smooth plane parametrization the field is a smooth tangent
vector over the pre-glued map. -/
theorem smooth_section (hg : g.Good) {p : g.D.P} (hp : p ∈ g.D.Ω) {ξ : (w.f p).X}
    (hsrc : ∀ c, (⟨g.u p c, w.fld p ξ c⟩ : I.TX) ∈ g.tube.source)
    (h : (w.read p ξ).val.val = w.tuple p ξ)
    {P : PlaneCoord → g.D.Riem p} {y0 : PlaneCoord}
    (hP : ContMDiffAt 𝓘(ℝ,PlaneCoord) 𝓘(ℝ,ℂ) ∞ P y0) :
    letI := I.J.ac.manifold
    ContMDiffAt 𝓘(ℝ,PlaneCoord) 𝓘(ℝ,I.V).tangent ∞
      (fun y => (⟨g.u p ((g.D.norm p).ν (P y)), w.fld p ξ ((g.D.norm p).ν (P y))⟩ : I.TX)) y0 := by
  letI := I.J.ac.manifold
  have hT := hg.2.2.2.1
  have hu := (hg.2.2.2.2.1.2.2 p hp).1
  have hm := smooth_map h
  have key : ∀ c, (g.u p c, g.tube.exp (g.u p c) (w.fld p ξ c)) ∈ g.tube.target ∧
      g.tube.log (g.u p c) (g.tube.exp (g.u p c) (w.fld p ξ c)) = w.fld p ξ c :=
    fun c => hT.2.2.2.2.2.2.1 _ (hsrc c)
  have hlog := (hT.2.2.2.1.contMDiffAt (hT.2.1.mem_nhds (key ((g.D.norm p).ν (P y0))).1))
  have hpair : ContMDiffAt 𝓘(ℝ,PlaneCoord) (𝓘(ℝ,I.V).prod 𝓘(ℝ,I.V)) ∞
      (fun y => (g.u p ((g.D.norm p).ν (P y)),
        g.tube.exp (g.u p ((g.D.norm p).ν (P y))) (w.fld p ξ ((g.D.norm p).ν (P y))))) y0 :=
    ((hu.contMDiffAt).comp y0 hP).prod_mk ((hm.contMDiffAt).comp y0 hP)
  refine (hlog.comp y0 hpair).congr_of_eventuallyEq (Eventually.of_forall (fun y => ?_))
  show (⟨_, _⟩ : I.TX) = ⟨_, _⟩
  rw [(key _).2]

/-! ### The fields of a solution -/

theorem smooth_coreField (hg : g.Good) {p : g.D.P} (hp : p ∈ g.D.Ω) {ξ : (w.f p).X}
    (hsrc : ∀ c, (⟨g.u p c, w.fld p ξ c⟩ : I.TX) ∈ g.tube.source)
    (h : (w.read p ξ).val.val = w.tuple p ξ) (i : Fin g.c.m) {y0 : PlaneCoord}
    (hy : y0 ∈ disk 2) : ContDiffAt ℝ ∞ (g.coreField p (w.fld p ξ) i) y0 := by
  letI := I.J.ac.manifold
  have hopen : IsOpen (disk 2) := isOpen_ball
  have hpatch : ContMDiffAt 𝓘(ℝ,PlaneCoord) 𝓘(ℝ,ℂ) ∞ (g.c.patch p i) y0 :=
    ((hg.2.1.2 p hp).2.2.2.1 i).1.contMDiffAt (hopen.mem_nhds hy)
  have hu : ∀ y ∈ disk 2, g.u p (g.c.pos p i y) = g.u 0 (g.c.pos 0 i y) :=
    fun y hy => (hg.2.2.2.2.1.2.2 p hp).2.1 i y hy
  set x0 := g.u 0 (g.c.pos 0 i y0) with hx0
  set e := trivializationAt I.V (TangentSpace 𝓘(ℝ,I.V)) x0 with he
  have hΦ := hg.2.2.2.2.1.2.1 i
  set Φ : PlaneCoord × I.R → I.TX := fun t =>
    (⟨g.u 0 (g.c.pos 0 i t.1), (g.frame i t.1).symm t.2⟩ : I.TX) with hΦdef
  have hΦat : ∀ r : I.R, ContMDiffAt 𝓘(ℝ,PlaneCoord × I.R) 𝓘(ℝ,I.V).tangent ∞ Φ (y0, r) :=
    fun r => hΦ.contMDiffAt ((hopen.prod isOpen_univ).mem_nhds ⟨hy, mem_univ _⟩)
  have hbase : ContinuousAt (fun y => g.u 0 (g.c.pos 0 i y)) y0 := by
    have hc : ContinuousAt (fun y : PlaneCoord => (Φ (y, (0 : I.R))).proj) y0 :=
      (FiberBundle.continuous_proj I.V (TangentSpace 𝓘(ℝ,I.V))).continuousAt.comp
        ((hΦat 0).continuousAt.comp (f := fun y : PlaneCoord => (y, (0 : I.R)))
          (continuousAt_id.prod continuousAt_const))
    exact hc
  have hnear : ∀ᶠ y in 𝓝 y0, y ∈ disk 2 ∧ g.u 0 (g.c.pos 0 i y) ∈ e.baseSet :=
    (hopen.eventually_mem hy).and (hbase.preimage_mem_nhds
      (e.open_baseSet.mem_nhds (mem_baseSet_trivializationAt I.V (TangentSpace 𝓘(ℝ,I.V)) x0)))
  let A : PlaneCoord → (I.R →L[ℝ] I.V) := fun y =>
    LinearMap.toContinuousLinearMap
      (((e.continuousLinearMapAt ℝ (g.u 0 (g.c.pos 0 i y))).toLinearMap).comp
        ((g.frame i y).symm.toLinearMap : I.R →ₗ[ℝ] I.V))
  have hA : ∀ y r, g.u 0 (g.c.pos 0 i y) ∈ e.baseSet → A y r = (e (Φ (y, r))).2 := by
    intro y r hb
    show e.linearMapAt ℝ _ ((g.frame i y).symm r) = _
    rw [e.coe_linearMapAt_of_mem hb]
  have hAs : ContDiffAt ℝ ∞ A y0 := by
    have hr : ∀ r : I.R, ContDiffAt ℝ ∞ (fun y => A y r) y0 := by
      intro r
      have h1 : ContMDiffAt 𝓘(ℝ,PlaneCoord) 𝓘(ℝ,I.V).tangent ∞ (fun y => Φ (y, r)) y0 :=
        (hΦat r).comp y0 (f := fun y : PlaneCoord => (y, r))
          ((contDiffAt_id.prod contDiffAt_const).contMDiffAt)
      have h2 := ((Bundle.contMDiffAt_totalSpace _ _).1 h1).2
      refine (contMDiffAt_iff_contDiffAt.1 h2).congr_of_eventuallyEq ?_
      filter_upwards [hnear] with y hy'
      exact hA y r hy'.2
    have hbasis : ∀ y, A y = ∑ k, (LinearMap.toContinuousLinearMap
        ((Module.finBasis ℝ I.R).coord k)).smulRight (A y (Module.finBasis ℝ I.R k)) := by
      intro y
      refine ContinuousLinearMap.ext (fun r => ?_)
      rw [ContinuousLinearMap.sum_apply]
      conv_lhs => rw [← (Module.finBasis ℝ I.R).sum_repr r]
      rw [map_sum]
      refine Finset.sum_congr rfl (fun k _ => ?_)
      rw [_root_.map_smul]
      rfl
    have hsum : ContDiffAt ℝ ∞ (fun y => ∑ k, (LinearMap.toContinuousLinearMap
        ((Module.finBasis ℝ I.R).coord k)).smulRight (A y (Module.finBasis ℝ I.R k))) y0 :=
      ContDiffAt.sum (fun k _ => contDiffAt_const.smulRight (hr _))
    exact hsum.congr_of_eventuallyEq (Eventually.of_forall hbasis)
  have hinv : ∀ y, g.u 0 (g.c.pos 0 i y) ∈ e.baseSet →
      ∃ L : I.R ≃L[ℝ] I.V, (L : I.R →L[ℝ] I.V) = A y := by
    intro y hb
    let L1 : I.R ≃ₗ[ℝ] I.V := (g.frame i y).symm.trans
      (e.continuousLinearEquivAt ℝ _ hb).toLinearEquiv
    refine ⟨L1.toContinuousLinearEquiv, ContinuousLinearMap.ext (fun r => ?_)⟩
    show e.continuousLinearEquivAt ℝ _ hb ((g.frame i y).symm r) =
      e.continuousLinearMapAt ℝ _ ((g.frame i y).symm r)
    rw [e.coe_continuousLinearEquivAt_eq hb]
  have hy0b : g.u 0 (g.c.pos 0 i y0) ∈ e.baseSet :=
    mem_baseSet_trivializationAt I.V (TangentSpace 𝓘(ℝ,I.V)) x0
  have hBs : ContDiffAt ℝ ∞ (fun y => ContinuousLinearMap.inverse (A y)) y0 := by
    obtain ⟨L, hL⟩ := hinv y0 hy0b
    exact ContDiffAt.comp y0 (hL ▸ contDiffAt_map_inverse L) hAs
  have hsec := smooth_section hg hp hsrc h hpatch
  have hfld : ContDiffAt ℝ ∞ (fun y =>
      (e (⟨g.u p (g.c.pos p i y), w.fld p ξ (g.c.pos p i y)⟩ : I.TX)).2) y0 := by
    have h2 := ((Bundle.contMDiffAt_totalSpace _ _).1 hsec).2
    have e0 : (⟨g.u p (g.c.pos p i y0), w.fld p ξ (g.c.pos p i y0)⟩ : I.TX).proj = x0 := hu y0 hy
    change ContMDiffAt _ _ _ (fun y => (trivializationAt I.V (TangentSpace 𝓘(ℝ,I.V))
      (g.u p (g.c.pos p i y0))
      (⟨g.u p (g.c.pos p i y), w.fld p ξ (g.c.pos p i y)⟩ : I.TX)).2) y0 at h2
    have e1 : g.u p (g.c.pos p i y0) = x0 := e0
    rw [e1] at h2
    exact contMDiffAt_iff_contDiffAt.1 h2
  refine (hBs.clm_apply hfld).congr_of_eventuallyEq ?_
  filter_upwards [hnear] with y hy'
  obtain ⟨L, hL⟩ := hinv y hy'.2
  have eu := hu y hy'.1
  have eA : A y (g.coreField p (w.fld p ξ) i y) =
      (e (⟨g.u p (g.c.pos p i y), w.fld p ξ (g.c.pos p i y)⟩ : I.TX)).2 := by
    rw [hA y _ hy'.2]
    refine congrArg (fun t : I.TX => (e t).2) ?_
    show (⟨g.u 0 (g.c.pos 0 i y), (g.frame i y).symm (g.frame i y (w.fld p ξ (g.c.pos p i y)))⟩
      : I.TX) = _
    rw [LinearEquiv.symm_apply_apply, eu]
  show g.coreField p (w.fld p ξ) i y = ContinuousLinearMap.inverse (A y)
    (e (⟨g.u p (g.c.pos p i y), w.fld p ξ (g.c.pos p i y)⟩ : I.TX)).2
  rw [← eA, ← hL, ContinuousLinearMap.inverse_equiv]
  exact (L.symm_apply_apply _).symm

theorem smooth_neckField (hg : g.Good) {p : g.D.P} (hp : p ∈ g.D.Ω) {ξ : (w.f p).X}
    (hsrc : ∀ c, (⟨g.u p c, w.fld p ξ c⟩ : I.TX) ∈ g.tube.source)
    (h : (w.read p ξ).val.val = w.tuple p ξ) (j : Fin g.D.N) (b : Bool) {y0 : PlaneCoord}
    (hy : valid (p.1 j) (y0 1)) : ContDiffAt ℝ ∞ (g.neckField p (w.fld p ξ) j b) y0 := by
  letI := I.J.ac.manifold
  have hT := hg.2.2.2.1
  have hw : y0 ∈ wide (p.1 j) := valid_mem_wide hy
  have hcyl : ContMDiffAt 𝓘(ℝ,PlaneCoord) 𝓘(ℝ,ℂ) ∞ (g.c.cyl p j b) y0 :=
    (((hg.2.2.1.2 p hp).2.2 j).2.2.2 b).1.contMDiffAt ((isOpen_wide _).mem_nhds hw)
  have hsec := smooth_section hg hp hsrc h hcyl
  have htar : (g.u p (g.c.endPt p j b y0), g.node j) ∈ g.tube.target := by
    obtain ⟨e1, e2, -⟩ := ((hg.2.2.2.2.1.2.2 p hp).2.2.2 j).2 b y0 hy
    have h6 := (hT.2.2.2.2.2.2.1 _ e2).1
    have h7 := (hT.2.2.2.2.2.2.2 _ _ h6).1
    rw [← e1] at h7
    exact h7
  have hx : ContMDiffAt 𝓘(ℝ,PlaneCoord) 𝓘(ℝ,I.V) ∞
      (fun y => g.u p (g.c.endPt p j b y)) y0 :=
    ((hg.2.2.2.2.1.2.2 p hp).1.contMDiffAt).comp y0 hcyl
  have hev : ∀ᶠ y in 𝓝 y0, (g.u p (g.c.endPt p j b y), g.node j) ∈ g.tube.target :=
    (hx.continuousAt.prod continuousAt_const).preimage_mem_nhds (hT.2.1.mem_nhds htar)
  set e := trivializationAt I.V (TangentSpace 𝓘(ℝ,I.V)) (g.node j) with he
  have hb : g.node j ∈ e.baseSet := mem_baseSet_trivializationAt I.V _ _
  have hpt : ContMDiffAt 𝓘(ℝ,PlaneCoord) 𝓘(ℝ,I.V).tangent ∞
      (fun y => (⟨g.node j, g.tube.pt (g.u p (g.c.endPt p j b y)) (g.node j)
        (w.fld p ξ (g.c.endPt p j b y))⟩ : I.TX)) y0 := by
    have hopen : IsOpen {t : I.TX × I.X | (t.1.1, t.2) ∈ g.tube.target} :=
      hT.2.1.preimage (((FiberBundle.continuous_proj I.V (TangentSpace 𝓘(ℝ,I.V))).comp
        continuous_fst).prod_mk continuous_snd)
    have h1 := hT.2.2.2.2.1.contMDiffAt
      (x := ((⟨g.u p (g.c.endPt p j b y0), w.fld p ξ (g.c.endPt p j b y0)⟩ : I.TX), g.node j))
      (hopen.mem_nhds htar)
    have h4 : ContMDiffAt 𝓘(ℝ,PlaneCoord) (𝓘(ℝ,I.V).tangent.prod 𝓘(ℝ,I.V)) ∞
        (fun y => ((⟨g.u p (g.c.endPt p j b y), w.fld p ξ (g.c.endPt p j b y)⟩ : I.TX),
          g.node j)) y0 := hsec.prod_mk contMDiffAt_const
    have h5 := h1.comp y0 h4
    exact h5
  have h2 := ((Bundle.contMDiffAt_totalSpace (IB := 𝓘(ℝ,I.V)) (F := I.V)
    (E := (TangentSpace 𝓘(ℝ,I.V) : I.X → Type _)) _ _).1 hpt).2
  change ContMDiffAt _ _ _ (fun y => (e (⟨g.node j, g.tube.pt (g.u p (g.c.endPt p j b y))
    (g.node j) (w.fld p ξ (g.c.endPt p j b y))⟩ : I.TX)).2) y0 at h2
  have h3 := contMDiffAt_iff_contDiffAt.1 h2
  let L := e.continuousLinearEquivAt ℝ (g.node j) hb
  let N := LinearMap.toContinuousLinearMap (g.nodeFrame j).toLinearMap
  have h4 := (N.comp (L.symm : I.V →L[ℝ] TangentSpace 𝓘(ℝ,I.V) (g.node j))).contDiff.contDiffAt
    |>.comp y0 h3
  refine h4.congr_of_eventuallyEq (Eventually.of_forall (fun y => ?_))
  show g.neckField p (w.fld p ξ) j b y = N (L.symm (L (g.tube.pt (g.u p (g.c.endPt p j b y))
    (g.node j) (w.fld p ξ (g.c.endPt p j b y)))))
  rw [L.symm_apply_apply]
  rfl

/-! ### Uniform bounds -/

theorem convex_valid (a : ℂ) : Convex ℝ {y : PlaneCoord | valid a (y 1)} := by
  have h1 : IsLinearMap ℝ (fun y : PlaneCoord => y 1) :=
    ⟨fun _ _ => rfl, fun _ _ => rfl⟩
  by_cases ha : a = 0
  · have : {y : PlaneCoord | valid a (y 1)} = {y | 0 ≤ y 1} := by
      ext y
      exact ⟨fun h => h.1, fun h => ⟨h, Or.inl ha⟩⟩
    rw [this]
    exact convex_halfSpace_ge h1 0
  · have : {y : PlaneCoord | valid a (y 1)} = {y | 0 ≤ y 1} ∩ {y | y 1 ≤ 6 * length a} := by
      ext y
      exact ⟨fun h => ⟨h.1, h.2.resolve_left ha⟩, fun h => ⟨h.1, Or.inr h.2⟩⟩
    rw [this]
    exact (convex_halfSpace_ge h1 0).inter (convex_halfSpace_le h1 _)

theorem norm_iteratedFDeriv_one' {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] (f : E → F) (x : E) :
    ‖iteratedFDeriv ℝ 1 f x‖ = ‖fderiv ℝ f x‖ := by
  rw [← norm_iteratedFDeriv_zero (𝕜 := ℝ) (f := fderiv ℝ f), norm_iteratedFDeriv_fderiv]

theorem norm_iteratedFDeriv_two' {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] (f : E → F) (x : E) :
    ‖iteratedFDeriv ℝ 2 f x‖ = ‖fderiv ℝ (fderiv ℝ f) x‖ := by
  rw [← norm_iteratedFDeriv_fderiv, norm_iteratedFDeriv_one']

/-- The embedding estimate turns into derivative bounds for solutions. -/
theorem bounded_fields (hg : g.Good) {p : g.D.P} (hp : p ∈ g.D.Ω) {ξ : (w.f p).X} {C : ℝ}
    (hC : 0 ≤ C)
    (hsrc : ∀ c, (⟨g.u p c, w.fld p ξ c⟩ : I.TX) ∈ g.tube.source)
    (h : (w.read p ξ).val.val = w.tuple p ξ)
    (hcore : ∀ i z, z ∈ disk 1 → ∀ l : ℕ, l + 2 ≤ g.D.k →
      ‖iteratedFDeriv ℝ l (g.coreField p (w.fld p ξ) i) z‖ ≤ C * ‖ξ‖)
    (hneck : ∀ j, ∃ c, (pieceOf p j).IsConstant (g.neckField p (w.fld p ξ) j true) c ∧
      ‖c‖ ≤ C * ‖ξ‖ ∧ ∀ b (y : PlaneCoord), valid (p.1 j) (y 1) → ∀ l : ℕ, l + 2 ≤ g.D.k →
        ‖iteratedFDeriv ℝ l (fun z => g.neckField p (w.fld p ξ) j b z - c) y‖ ≤
          C * Real.exp (-g.D.δ * (pieceOf p j).region.distance y) * ‖ξ‖) :
    (∀ i, Bounded2 (g.coreField p (w.fld p ξ) i) (disk 1) (C * ‖ξ‖)) ∧
      ∀ j b, Bounded2 (g.neckField p (w.fld p ξ) j b) {y | valid (p.1 j) (y 1)} (C * ‖ξ‖) := by
  have hk : 6 ≤ g.D.k := hg.1.2.2.2.2.2.2.2.2.1
  have two : (2 : WithTop ℕ∞) ≤ ∞ := WithTop.coe_le_coe.2 (le_top : (2 : ℕ∞) ≤ ⊤)
  refine ⟨fun i => ⟨fun y hy => ?_, fun y hy => ?_, fun y hy => ?_⟩,
    fun j b => ⟨fun y hy => ?_, fun y hy => ?_, fun y hy => ?_⟩⟩
  · exact (smooth_coreField hg hp hsrc h i (disk_one_subset_two hy)).of_le two
  · rw [← norm_iteratedFDeriv_one']
    exact hcore i y hy 1 (by omega)
  · rw [← norm_iteratedFDeriv_two']
    exact hcore i y hy 2 (by omega)
  · exact (smooth_neckField hg hp hsrc h j b hy).of_le two
  all_goals
    obtain ⟨c, -, -, hb⟩ := hneck j
    have hexp : C * Real.exp (-g.D.δ * (pieceOf p j).region.distance y) * ‖ξ‖ ≤ C * ‖ξ‖ := by
      refine mul_le_mul_of_nonneg_right (mul_le_of_le_one_right hC ?_) (norm_nonneg _)
      rw [Real.exp_le_one_iff, neg_mul, neg_nonpos]
      exact mul_nonneg (delta_pos hg).le (distance_nonneg hy)
    have hfd : fderiv ℝ (fun z => g.neckField p (w.fld p ξ) j b z - c) =
        fderiv ℝ (g.neckField p (w.fld p ξ) j b) := by
      funext z
      exact fderiv_sub_const c
  · have := (hb b y hy 1 (by omega)).trans hexp
    rwa [norm_iteratedFDeriv_one', hfd] at this
  · have := (hb b y hy 2 (by omega)).trans hexp
    rwa [norm_iteratedFDeriv_two', hfd] at this

end ImplicitAtlas.Impl.Full.GW.AtlasRegularity.GeometricFamily.Limits
