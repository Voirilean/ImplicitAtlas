import ImplicitAtlas.Impl.Full.XP.TerminalAnalysis.RecoveredCurveFamilies.Charts.Smooth.Universality.VectorCohomology.Duality
import ImplicitAtlas.Specs.Full.DM.ForgetStabilize

/-!
# `h¹(T(-S)) ≤ 3g - 3 + n` on a compact Riemann surface

Forster, *Lectures on Riemann Surfaces*, §12 and §15–17.  A Čech `1`-cocycle of holomorphic vector
fields vanishing at the marks is multiplied by a meromorphic `1`-form, split smoothly by a partition
of unity, and paired with the dual bundle.  The kernel of the pairing consists of coboundaries.
-/

set_option maxHeartbeats 800000

noncomputable section
open scoped Manifold ContDiff Topology
open Filter Set Metric MeasureTheory
open ImplicitAtlas.Full ImplicitAtlas.Full.DM ImplicitAtlas.Full.DM.Impl.Deformation
  ImplicitAtlas.Full.DM.Impl.Deformation.RiemannRoch
  ImplicitAtlas.Full.DM.Impl.Deformation.RiemannRoch.ResidueAux
  ImplicitAtlas.Full.DM.Impl.Deformation.RiemannRoch.MittagLeffler
  ImplicitAtlas.Full.DM.Impl.Deformation.RiemannRoch.MittagLeffler.SolveAux

namespace ImplicitAtlas.Full.DM.Impl.Universality.VectorH1

variable {M : Type} [TopologicalSpace M] [ChartedSpace ℂ M] {ι : Type} {n : ℕ}

/-! ## Cocycles -/

/-- Čech `1`-cocycles of holomorphic vector fields vanishing at the marks. -/
def IsCocycle (s : Fin n → M) (U : ι → Set M) (θ : ι → ι → M → ℂ) : Prop :=
  (∀ i j, ((∀ p ∈ (U i ∩ U j), ∃ h : ℂ → ℂ, AnalyticAt ℂ h (chartAt ℂ p p) ∧
      ∀ᶠ z in 𝓝 (chartAt ℂ p p), θ i j ((chartAt ℂ p).symm z) = h z * chartFactor M p z) ∧
    (∀ k, s k ∈ (U i ∩ U j) → θ i j (s k) = 0))) ∧
  (∀ i j k, ∀ x ∈ U i ∩ U j ∩ U k, θ i k x = θ i j x + θ j k x)

def cocycles (s : Fin n → M) (U : ι → Set M) : Submodule ℂ (ι → ι → M → ℂ) where
  carrier := {θ | IsCocycle s U θ}
  zero_mem' := ⟨fun _ _ => ⟨fun _ _ => ⟨fun _ => 0, analyticAt_const, by simp⟩, fun _ _ => rfl⟩,
    fun _ _ _ _ _ => by simp⟩
  add_mem' {θ θ'} h h' := by
    refine ⟨fun i j => ⟨fun p hp => ?_, fun k hk => ?_⟩, fun i j k x hx => ?_⟩
    · obtain ⟨a, ha, e⟩ := (h.1 i j).1 p hp
      obtain ⟨a', ha', e'⟩ := (h'.1 i j).1 p hp
      refine ⟨fun z => a z + a' z, ha.add ha', ?_⟩
      filter_upwards [e, e'] with z b b'
      show θ i j _ + θ' i j _ = _
      rw [b, b', add_mul]
    · show θ i j (s k) + θ' i j (s k) = 0
      rw [(h.1 i j).2 k hk, (h'.1 i j).2 k hk, add_zero]
    · show θ i k x + θ' i k x = (θ i j x + θ' i j x) + (θ j k x + θ' j k x)
      rw [h.2 i j k x hx, h'.2 i j k x hx]
      ring
  smul_mem' a θ h := by
    refine ⟨fun i j => ⟨fun p hp => ?_, fun k hk => ?_⟩, fun i j k x hx => ?_⟩
    · obtain ⟨b, hb, e⟩ := (h.1 i j).1 p hp
      refine ⟨fun z => a * b z, analyticAt_const.mul hb, ?_⟩
      filter_upwards [e] with z c
      show a * θ i j _ = _
      rw [c, mul_assoc]
    · show a * θ i j (s k) = 0
      rw [(h.1 i j).2 k hk, mul_zero]
    · show a * θ i k x = a * θ i j x + a * θ j k x
      rw [h.2 i j k x hx, mul_add]

open Classical in
/-- The indicator of the marked points. -/
def mark (s : Fin n → M) (p : M) : ℤ := if p ∈ range s then 1 else 0

omit [TopologicalSpace M] [ChartedSpace ℂ M] in
theorem mark_nonneg (s : Fin n → M) (p : M) : 0 ≤ mark s p := by
  unfold mark
  split_ifs <;> norm_num

omit [TopologicalSpace M] [ChartedSpace ℂ M] in
theorem mark_finite (s : Fin n → M) : (Function.support (mark s)).Finite := by
  classical
  refine (finite_range s).subset fun p hp => ?_
  by_contra h
  exact hp (if_neg h)

theorem deg_mark [T2Space M] [CompactSpace M] [ConnectedSpace M] (s : Fin n → M)
    (hs : Function.Injective s) (hS : (Function.support (mark s)).Finite) :
    deg (mark s) hS = n := by
  classical
  have h : Finsupp.ofSupportFinite (mark s) hS = ∑ k : Fin n, Finsupp.single (s k) (1 : ℤ) := by
    ext p
    rw [Finsupp.ofSupportFinite_coe, Finsupp.finset_sum_apply]
    unfold mark
    split_ifs with h
    · obtain ⟨k0, rfl⟩ := h
      rw [Finset.sum_eq_single k0]
      · rw [Finsupp.single_eq_same]
      · intro k _ hk
        rw [Finsupp.single_eq_of_ne (fun h => hk (hs h))]
      · exact fun h => absurd (Finset.mem_univ _) h
    · exact (Finset.sum_eq_zero fun k _ =>
        Finsupp.single_eq_of_ne fun h' => h ⟨k, h'⟩).symm
  unfold deg
  rw [h, ← Finsupp.sum_finset_sum_index (fun _ => rfl) (fun _ _ _ => rfl)]
  simp [Finsupp.sum_single_index]

/-! ## A finite spanning family modulo the kernel -/

theorem exists_spanning {E F : Type*} [AddCommGroup E] [Module ℂ E] [AddCommGroup F]
    [Module ℂ F] [FiniteDimensional ℂ F] (L : E →ₗ[ℂ] F) (d : ℕ)
    (hd : Module.finrank ℂ F ≤ d) :
    ∃ κ : Fin d → E, ∀ θ : E, ∃ t : Fin d → ℂ, L θ = L (∑ a, t a • κ a) := by
  have hr : Module.finrank ℂ (LinearMap.range L) ≤ d :=
    (Submodule.finrank_le (LinearMap.range L)).trans hd
  obtain ⟨m, hm⟩ : ∃ m, m = Module.finrank ℂ (LinearMap.range L) := ⟨_, rfl⟩
  have hmd : m ≤ d := hm ▸ hr
  obtain ⟨b⟩ : Nonempty (Basis (Fin m) ℂ (LinearMap.range L)) := by
    rw [hm]
    exact ⟨Module.finBasis ℂ (LinearMap.range L)⟩
  have hlift : ∀ a : Fin m, ∃ v : E, L v = (b a).1 := fun a => (b a).2
  choose κ0 hκ0 using hlift
  refine ⟨fun a => if h : a.1 < m then κ0 ⟨a.1, h⟩ else 0, fun θ => ?_⟩
  obtain ⟨c, hc⟩ : ∃ c : Fin m → ℂ, ∀ a, c a = b.repr ⟨L θ, LinearMap.mem_range_self L θ⟩ a :=
    ⟨_, fun _ => rfl⟩
  refine ⟨fun a => if h : a.1 < m then c ⟨a.1, h⟩ else 0, ?_⟩
  have e : ∑ a : Fin d, (if h : a.1 < m then c ⟨a.1, h⟩ else 0)
      • (if h : a.1 < m then κ0 ⟨a.1, h⟩ else 0) = ∑ a : Fin m, c a • κ0 a := by
    obtain ⟨f, hf⟩ : ∃ f : ℕ → E,
        f = fun k => if h : k < m then c ⟨k, h⟩ • κ0 ⟨k, h⟩ else 0 := ⟨_, rfl⟩
    have e1 : ∀ a : Fin d, (if h : a.1 < m then c ⟨a.1, h⟩ else 0)
        • (if h : a.1 < m then κ0 ⟨a.1, h⟩ else 0) = f a.1 := by
      intro a
      rw [hf]
      dsimp only
      split_ifs
      · rfl
      · rw [zero_smul]
    rw [Finset.sum_congr rfl fun a _ => e1 a, Fin.sum_univ_eq_sum_range f,
      ← Finset.sum_subset (Finset.range_subset.2 hmd) (fun k _ hk => by
        rw [hf]
        exact dif_neg (by simpa using hk)),
      ← Fin.sum_univ_eq_sum_range f]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [hf]
    exact dif_pos a.2
  rw [e, map_sum]
  have h2 := congrArg (fun v : LinearMap.range L => v.1)
    (b.sum_repr ⟨L θ, LinearMap.mem_range_self L θ⟩)
  simp only [Submodule.coe_sum, Submodule.coe_smul] at h2
  exact h2.symm.trans (Finset.sum_congr rfl fun a _ => by rw [_root_.map_smul, hκ0, hc])

/-! ## Adapted coordinate discs -/

/-- Coordinate discs adapted to a meromorphic `1`-form, the marks and the cover. -/
structure Setup (s : Fin n → M) (U : ι → Set M) where
  hU : ∀ i, IsOpen (U i)
  Dw : M → ℤ
  w : M → ℂ
  hw : w ∈ diffSpace M 1 Dw
  μ : Mero M
  hm : μ.m = 1
  hΦ : ∀ p z, μ.Φ p z = rep 1 w p z
  R : M → ℝ
  D : M → ℤ
  hD : ∀ p, D p = -(μ.Q p + mark s p)
  hR : Radii D R
  clean : ∀ x y, InDisc R x y → y ≠ x → μ.Q y = 0 ∧ y ∉ range s ∧ Dw y = 0
  α : M → ι
  hα : ∀ x y, InDisc R x y → y ∈ U (α x)
  N : ℕ
  z : Fin N → M
  hcov : ∀ y, ∃ k, y ∈ (chartAt ℂ (z k)).source ∧
    ‖chartAt ℂ (z k) y - chartAt ℂ (z k) (z k)‖ < R (z k) / 8

theorem exists_setup [T2Space M] [CompactSpace M] [ConnectedSpace M]
    [IsManifold 𝓘(ℂ, ℂ) ω M] (s : Fin n → M) (U : ι → Set M) (hU : ∀ i, IsOpen (U i))
    (hUc : ∀ x, ∃ i, x ∈ U i) : Nonempty (Setup s U) := by
  classical
  obtain ⟨Dw, w, hDw, hw, hw0⟩ := exists_form (M := M)
  obtain ⟨μ, hm, hΦ, -⟩ := exists_mero 1 Dw hDw hw hw0
  obtain ⟨D, hD⟩ : ∃ D : M → ℤ, D = fun p => -(μ.Q p + mark s p) := ⟨_, rfl⟩
  obtain ⟨bad, hbad⟩ : ∃ bad : M → ℤ,
      bad = fun p => if μ.Q p ≠ 0 ∨ p ∈ range s ∨ Dw p ≠ 0 then 1 else 0 := ⟨_, rfl⟩
  have hbadf : (Function.support bad).Finite := by
    refine ((μ.fin.union (finite_range s)).union hDw).subset fun p hp => ?_
    by_contra h
    simp only [mem_union, not_or] at h
    refine hp ?_
    rw [hbad]
    refine if_neg ?_
    rintro (h1 | h1 | h1)
    · exact h.1.1 h1
    · exact h.1.2 h1
    · exact h.2 h1
  have hB : ∀ x, Nonempty (PoleChart bad x) := exists_poleChart bad hbadf
  choose α hα using hUc
  have hε : ∀ x, ∃ ε > 0, ball (chartAt ℂ x x) ε ⊆
      (chartAt ℂ x).target ∩ (chartAt ℂ x).symm ⁻¹' U (α x) := by
    intro x
    refine Metric.isOpen_iff.1 ((chartAt ℂ x).isOpen_inter_preimage_symm (hU (α x))) _
      ⟨mem_chart_target ℂ x, ?_⟩
    rw [mem_preimage, (chartAt ℂ x).left_inv (mem_chart_source ℂ x)]
    exact hα x
  choose ε hε0 hε using hε
  obtain ⟨R, hRdef⟩ : ∃ R : M → ℝ,
      R = fun x => min (2 * (Classical.choice (hB x)).r) (ε x) := ⟨_, rfl⟩
  have hle1 : ∀ x, R x ≤ 2 * (Classical.choice (hB x)).r := fun x => by
    rw [hRdef]; exact min_le_left _ _
  have hle2 : ∀ x, R x ≤ ε x := fun x => by
    rw [hRdef]; exact min_le_right _ _
  have hclean : ∀ x y, InDisc R x y → y ≠ x → μ.Q y = 0 ∧ y ∉ range s ∧ Dw y = 0 := by
    intro x y h hyx
    have h2 : chartAt ℂ x y ∈ closedBall (chartAt ℂ x x) (2 * (Classical.choice (hB x)).r) :=
      ball_subset_closedBall (ball_subset_ball (hle1 x) h.2)
    have h3 := (Classical.choice (hB x)).avoids _ h2
    rw [(chartAt ℂ x).left_inv h.1] at h3
    have h4 := h3 hyx
    have h5 : ¬ (μ.Q y ≠ 0 ∨ y ∈ range s ∨ Dw y ≠ 0) := by
      intro hc
      rw [hbad] at h4
      dsimp only at h4
      rw [if_pos hc] at h4
      exact one_ne_zero h4
    simp only [not_or, not_not] at h5
    exact h5
  have hR : Radii D R := by
    refine ⟨fun x => ?_, fun x => ?_, fun x y h hyx => ?_⟩
    · rw [hRdef]
      exact lt_min (mul_pos two_pos (Classical.choice (hB x)).pos) (hε0 x)
    · exact (closedBall_subset_closedBall (hle1 x)).trans (Classical.choice (hB x)).chart_sub
    · obtain ⟨h1, h2, -⟩ := hclean x y h hyx
      have h3 : mark s y = 0 := if_neg h2
      rw [hD]
      show -(μ.Q y + mark s y) = 0
      rw [h1, h3, add_zero, neg_zero]
  have hα' : ∀ x y, InDisc R x y → y ∈ U (α x) := by
    intro x y h
    have h2 := (hε x (ball_subset_ball (hle2 x) h.2)).2
    rwa [mem_preimage, (chartAt ℂ x).left_inv h.1] at h2
  obtain ⟨N, z, hcov⟩ : ∃ (N : ℕ) (z : Fin N → M), ∀ y, ∃ k, y ∈ (chartAt ℂ (z k)).source ∧
      ‖chartAt ℂ (z k) y - chartAt ℂ (z k) (z k)‖ < R (z k) / 8 := by
    set W : M → Set M := fun x => (chartAt ℂ x).source ∩
      chartAt ℂ x ⁻¹' ball (chartAt ℂ x x) (R x / 8) with hW
    have hWo : ∀ x, IsOpen (W x) := fun x => (chartAt ℂ x).isOpen_inter_preimage isOpen_ball
    have hWc : univ ⊆ ⋃ x, W x := fun x _ => mem_iUnion.2
      ⟨x, mem_chart_source ℂ x, mem_ball_self (by have := hR.pos x; linarith)⟩
    obtain ⟨t, ht⟩ := isCompact_univ.elim_finite_subcover W hWo hWc
    refine ⟨t.card, fun k => (t.equivFin.symm k : M), fun y => ?_⟩
    obtain ⟨x, hx, hy⟩ := mem_iUnion₂.1 (ht (mem_univ y))
    refine ⟨t.equivFin ⟨x, hx⟩, ?_⟩
    simp only [Equiv.symm_apply_apply]
    exact ⟨hy.1, mem_ball_iff_norm.1 hy.2⟩
  exact ⟨⟨hU, Dw, w, hw, μ, by simpa using hm, hΦ, R, D, fun p => by rw [hD], hR, hclean, α, hα',
    N, z, hcov⟩⟩

/-! ## The coefficients of a cocycle -/

/-- The coefficient of the vector field `θ i j` in the chart at `x`. -/
def V (θ : ι → ι → M → ℂ) (i j : ι) (x : M) (ζ : ℂ) : ℂ :=
  θ i j ((chartAt ℂ x).symm ζ) / chartFactor M x ζ

theorem V_center (θ : ι → ι → M → ℂ) (i j : ι) (x : M) :
    V θ i j x (chartAt ℂ x x) = θ i j x := by
  unfold V
  rw [chartFactor_center, div_one, (chartAt ℂ x).left_inv (mem_chart_source ℂ x)]

open Classical in
/-- At a marked point the coefficient is divided by the coordinate. -/
def A (s : Fin n → M) (θ : ι → ι → M → ℂ) (i j : ι) (x : M) (ζ : ℂ) : ℂ :=
  if x ∈ range s then
    (if ζ = chartAt ℂ x x then deriv (V θ i j x) (chartAt ℂ x x)
      else V θ i j x ζ / (ζ - chartAt ℂ x x))
  else V θ i j x ζ

variable [IsManifold 𝓘(ℂ, ℂ) ω M] {s : Fin n → M} {U : ι → Set M}

theorem V_analytic {θ : ι → ι → M → ℂ} (hθ : IsCocycle s U θ) {i j : ι} {x : M} {ζ : ℂ}
    (ht : ζ ∈ (chartAt ℂ x).target) (hy : (chartAt ℂ x).symm ζ ∈ U i ∩ U j) :
    AnalyticAt ℂ (V θ i j x) ζ := by
  obtain ⟨y, hy'⟩ : ∃ y, y = (chartAt ℂ x).symm ζ := ⟨_, rfl⟩
  rw [← hy'] at hy
  obtain ⟨h, hh, e⟩ := (hθ.1 i j).1 y hy
  have hdom : ζ ∈ dom y x := ⟨ht, by rw [mem_preimage, ← hy']; exact mem_chart_source ℂ y⟩
  have htr : tr y x ζ = chartAt ℂ y y := by
    show chartAt ℂ y ((chartAt ℂ x).symm ζ) = _
    rw [← hy']
  have han := tr_analytic y x hdom
  have hA : AnalyticAt ℂ (fun ξ => h (tr y x ξ) / deriv (tr y x) ξ) ζ :=
    ((show AnalyticAt ℂ h (tr y x ζ) by rwa [htr]).comp han).div (analyticAt_deriv han)
      (deriv_tr_ne hdom)
  refine hA.congr ?_
  have h2 : ∀ᶠ ξ in 𝓝 ζ, θ i j ((chartAt ℂ y).symm (tr y x ξ))
      = h (tr y x ξ) * chartFactor M y (tr y x ξ) :=
    han.continuousAt.tendsto.eventually
      (p := fun v => θ i j ((chartAt ℂ y).symm v) = h v * chartFactor M y v)
      (show ∀ᶠ v in 𝓝 (tr y x ζ), _ by rw [htr]; exact e)
  have h3 : ∀ᶠ ξ in 𝓝 ζ, tr y x ξ ∈ (chartAt ℂ y).target :=
    han.continuousAt.tendsto.eventually (p := fun v => v ∈ (chartAt ℂ y).target)
      (show ∀ᶠ v in 𝓝 (tr y x ζ), _ by
        rw [htr]; exact (chartAt ℂ y).open_target.mem_nhds (mem_chart_target ℂ y))
  filter_upwards [(isOpen_dom y x).mem_nhds hdom, h2, h3] with ξ h1 h2 h3
  unfold V
  rw [tr_symm y x h1] at h2
  rw [h2, factor_comp y x h1, mul_comm (h _), mul_div_mul_left _ _ (chartFactor_ne h3)]

theorem A_analytic {θ : ι → ι → M → ℂ} (hθ : IsCocycle s U θ) {i j : ι} {x : M} {ζ : ℂ}
    (ht : ζ ∈ (chartAt ℂ x).target) (hy : (chartAt ℂ x).symm ζ ∈ U i ∩ U j) :
    AnalyticAt ℂ (A s θ i j x) ζ := by
  classical
  by_cases hx : x ∈ range s
  swap
  · have e : A s θ i j x = V θ i j x := by
      funext ξ
      unfold A
      rw [if_neg hx]
    rw [e]
    exact V_analytic hθ ht hy
  by_cases hc : ζ = chartAt ℂ x x
  · subst hc
    have hxU : x ∈ U i ∩ U j := by rwa [(chartAt ℂ x).left_inv (mem_chart_source ℂ x)] at hy
    have hV0 : V θ i j x (chartAt ℂ x x) = 0 := by
      rw [V_center]
      obtain ⟨k, hk⟩ := hx
      rw [← hk] at hxU ⊢
      exact (hθ.1 i j).2 k hxU
    have hV := V_analytic hθ (mem_chart_target ℂ x) hy
    obtain ⟨r, hr, hVr⟩ := hV.exists_ball_analyticOnNhd
    have hds := (Complex.differentiableOn_dslope (ball_mem_nhds (chartAt ℂ x x) hr)).2
      hVr.differentiableOn
    refine (hds.analyticAt (ball_mem_nhds (chartAt ℂ x x) hr)).congr
      (Eventually.of_forall fun ξ => ?_)
    unfold A
    rw [if_pos hx]
    by_cases h : ξ = chartAt ℂ x x
    · rw [if_pos h, h, dslope_same]
    · rw [if_neg h, dslope_of_ne _ h, slope_def_field, hV0, sub_zero]
  · have h : AnalyticAt ℂ (fun ξ => V θ i j x ξ / (ξ - chartAt ℂ x x)) ζ :=
      (V_analytic hθ ht hy).div (analyticAt_id.sub analyticAt_const) (sub_ne_zero.2 hc)
    refine h.congr ?_
    filter_upwards [eventually_ne_nhds hc] with ξ hξ
    unfold A
    rw [if_pos hx, if_neg hξ]

namespace Setup

variable (S : Setup s U)

/-! ## The unit factor of the `1`-form -/

def unit (x : M) : ℂ → ℂ := Classical.choose (S.μ.normal x)

theorem unit_spec (x : M) : AnalyticAt ℂ (S.unit x) (chartAt ℂ x x) ∧
    S.unit x (chartAt ℂ x x) ≠ 0 ∧ ∀ᶠ z in 𝓝[≠] (chartAt ℂ x x),
      rep 1 S.w x z = (z - chartAt ℂ x x) ^ (S.μ.Q x) * S.unit x z := by
  obtain ⟨h1, h2, h3⟩ := Classical.choose_spec (S.μ.normal x)
  refine ⟨h1, h2, ?_⟩
  filter_upwards [h3] with z hz
  rw [← S.hΦ]
  exact hz

open Classical in
/-- The coefficient of the `1`-form with its zero or pole at the centre removed. -/
def W (x : M) (ζ : ℂ) : ℂ :=
  if ζ = chartAt ℂ x x then S.unit x ζ
  else rep 1 S.w x ζ * (ζ - chartAt ℂ x x) ^ (-S.μ.Q x)

theorem W_center_eq (x : M) : S.W x (chartAt ℂ x x) = S.unit x (chartAt ℂ x x) := by
  unfold W
  rw [if_pos rfl]

theorem W_near_center (x : M) : ∀ᶠ ζ in 𝓝 (chartAt ℂ x x), S.W x ζ = S.unit x ζ := by
  refine eventually_punctured_and_center ?_ (S.W_center_eq x)
  filter_upwards [(S.unit_spec x).2.2, self_mem_nhdsWithin] with ζ h1 h2
  have h3 : ζ ≠ chartAt ℂ x x := h2
  have h0 : ζ - chartAt ℂ x x ≠ 0 := sub_ne_zero.2 h3
  unfold W
  rw [if_neg h3, h1, mul_comm ((ζ - chartAt ℂ x x) ^ (S.μ.Q x)), mul_assoc, ← zpow_add₀ h0,
    add_neg_cancel, zpow_zero, mul_one]

theorem unit_center (y : M) (hQ : S.μ.Q y = 0) (hDw : S.Dw y = 0) :
    S.unit y (chartAt ℂ y y) = S.w y := by
  obtain ⟨h, hh, e⟩ := S.hw y
  have e1 : ∀ᶠ z in 𝓝 (chartAt ℂ y y), rep 1 S.w y z = h z := by
    filter_upwards [e] with z hz
    unfold rep
    rw [hz, hDw, neg_zero, zpow_zero, one_mul]
  have e2 : ∀ᶠ z in 𝓝[≠] (chartAt ℂ y y), h z = S.unit y z := by
    filter_upwards [(S.unit_spec y).2.2, nhdsWithin_le_nhds e1] with z a b
    rw [← b, a, hQ, zpow_zero, one_mul]
  have h3 : S.unit y (chartAt ℂ y y) = h (chartAt ℂ y y) :=
    tendsto_nhds_unique ((S.unit_spec y).1.continuousAt.tendsto.mono_left nhdsWithin_le_nhds)
      ((hh.continuousAt.tendsto.mono_left nhdsWithin_le_nhds).congr' e2)
  rw [h3, ← e1.self_of_nhds, rep_center]

theorem W_spec (x : M) {ζ : ℂ} (hζ : ζ ∈ disc S.R x) :
    AnalyticAt ℂ (S.W x) ζ ∧ S.W x ζ ≠ 0 := by
  by_cases hc : ζ = chartAt ℂ x x
  · subst hc
    refine ⟨(S.unit_spec x).1.congr ((S.W_near_center x).mono fun _ h => h.symm), ?_⟩
    rw [S.W_center_eq]
    exact (S.unit_spec x).2.1
  have ht := disc_target S.hR hζ
  obtain ⟨y, hy⟩ : ∃ y, y = (chartAt ℂ x).symm ζ := ⟨_, rfl⟩
  have hyx : y ≠ x := fun h' => hc (by rw [← (chartAt ℂ x).right_inv ht, ← hy, h'])
  obtain ⟨hQ, -, hDw⟩ := S.clean x y (hy ▸ disc_symm S.hR hζ) hyx
  have hdom : ζ ∈ dom y x := ⟨ht, by rw [mem_preimage, ← hy]; exact mem_chart_source ℂ y⟩
  have htr : tr y x ζ = chartAt ℂ y y := by
    show chartAt ℂ y ((chartAt ℂ x).symm ζ) = _
    rw [← hy]
  have han := tr_analytic y x hdom
  obtain ⟨h, hh, e⟩ := S.hw y
  have e1 : ∀ᶠ v in 𝓝 (chartAt ℂ y y), rep 1 S.w y v = h v := by
    filter_upwards [e] with v hv
    unfold rep
    rw [hv, hDw, neg_zero, zpow_zero, one_mul]
  have hh0 : h (chartAt ℂ y y) ≠ 0 := by
    rw [← e1.self_of_nhds, rep_center, ← S.unit_center y hQ hDw]
    exact (S.unit_spec y).2.1
  have e3 : (fun ξ => h (tr y x ξ) * deriv (tr y x) ξ
      * (ξ - chartAt ℂ x x) ^ (-S.μ.Q x)) =ᶠ[𝓝 ζ] S.W x := by
    have h2 : ∀ᶠ ξ in 𝓝 ζ, rep 1 S.w y (tr y x ξ) = h (tr y x ξ) :=
      han.continuousAt.tendsto.eventually (p := fun v => rep 1 S.w y v = h v)
        (show ∀ᶠ v in 𝓝 (tr y x ζ), _ by rw [htr]; exact e1)
    filter_upwards [(isOpen_dom y x).mem_nhds hdom, h2, eventually_ne_nhds hc] with ξ h1 h2 h3
    unfold W
    rw [if_neg h3, ← h2]
    have h4 := rep_trans 1 S.w (p := y) (y := x) h1
    rw [pow_one] at h4
    rw [← h4]
  have hA : AnalyticAt ℂ (fun ξ => h (tr y x ξ) * deriv (tr y x) ξ
      * (ξ - chartAt ℂ x x) ^ (-S.μ.Q x)) ζ :=
    (((show AnalyticAt ℂ h (tr y x ζ) by rwa [htr]).comp han).mul (analyticAt_deriv han)).mul
      (analyticAt_zpow' (analyticAt_id.sub analyticAt_const)
        (zpow_ne_zero _ (sub_ne_zero.2 hc)))
  refine ⟨hA.congr e3, ?_⟩
  rw [← e3.self_of_nhds]
  exact mul_ne_zero (mul_ne_zero (by rw [htr]; exact hh0) (deriv_tr_ne hdom))
    (zpow_ne_zero _ (sub_ne_zero.2 hc))

/-! ## The scalar cochain -/

/-- The product of the vector field cochain and the `1`-form in the frame at `x`. -/
def F (θ : ι → ι → M → ℂ) (i j : ι) (x : M) (ζ : ℂ) : ℂ := A s θ i j x ζ * S.W x ζ

theorem F_analytic {θ : ι → ι → M → ℂ} (hθ : IsCocycle s U θ) {i j : ι} {x : M} {ζ : ℂ}
    (hζ : ζ ∈ disc S.R x) (hy : (chartAt ℂ x).symm ζ ∈ U i ∩ U j) :
    AnalyticAt ℂ (S.F θ i j x) ζ :=
  (A_analytic hθ (disc_target S.hR hζ) hy).mul (S.W_spec x hζ).1

theorem F_split {θ : ι → ι → M → ℂ} (hθ : IsCocycle s U θ) {i j k : ι} {x : M} {ζ : ℂ}
    (hζ : ζ ∈ disc S.R x) (hy : (chartAt ℂ x).symm ζ ∈ U i ∩ U j ∩ U k) :
    S.F θ i k x ζ = S.F θ i j x ζ + S.F θ j k x ζ := by
  classical
  have ht := disc_target S.hR hζ
  have hV : (V θ i k x) =ᶠ[𝓝 ζ] fun ξ => V θ i j x ξ + V θ j k x ξ := by
    have hO : IsOpen ((chartAt ℂ x).target ∩ (chartAt ℂ x).symm ⁻¹' (U i ∩ U j ∩ U k)) :=
      (chartAt ℂ x).isOpen_inter_preimage_symm (((S.hU i).inter (S.hU j)).inter (S.hU k))
    filter_upwards [hO.mem_nhds ⟨ht, hy⟩] with ξ hξ
    unfold V
    rw [hθ.2 i j k _ hξ.2, add_div]
  have hij : (chartAt ℂ x).symm ζ ∈ U i ∩ U j := ⟨hy.1.1, hy.1.2⟩
  have hjk : (chartAt ℂ x).symm ζ ∈ U j ∩ U k := ⟨hy.1.2, hy.2⟩
  have hA : A s θ i k x ζ = A s θ i j x ζ + A s θ j k x ζ := by
    unfold A
    split_ifs with hx hc
    · rw [hc] at hV hij hjk
      have h1 := (V_analytic hθ (mem_chart_target ℂ x) hij).differentiableAt
      have h2 := (V_analytic hθ (mem_chart_target ℂ x) hjk).differentiableAt
      exact hV.deriv_eq.trans (deriv_add h1 h2)
    · rw [hV.self_of_nhds, add_div]
    · exact hV.self_of_nhds
  unfold F
  rw [hA, add_mul]

theorem F_add {θ θ' : ι → ι → M → ℂ} (hθ : IsCocycle s U θ) (hθ' : IsCocycle s U θ') {i j : ι}
    {x : M} {ζ : ℂ} (hy : (chartAt ℂ x).symm ζ ∈ U i ∩ U j) :
    S.F (θ + θ') i j x ζ = S.F θ i j x ζ + S.F θ' i j x ζ := by
  classical
  have hV : ∀ ξ, V (θ + θ') i j x ξ = V θ i j x ξ + V θ' i j x ξ := fun ξ => by
    unfold V
    rw [← add_div]
    rfl
  have hA : A s (θ + θ') i j x ζ = A s θ i j x ζ + A s θ' i j x ζ := by
    unfold A
    split_ifs with hx hc
    · rw [hc] at hy
      have h1 := (V_analytic hθ (mem_chart_target ℂ x) hy).differentiableAt
      have h2 := (V_analytic hθ' (mem_chart_target ℂ x) hy).differentiableAt
      rw [show V (θ + θ') i j x = fun ξ => V θ i j x ξ + V θ' i j x ξ from funext hV,
        deriv_add h1 h2]
    · rw [hV, add_div]
    · exact hV ζ
  unfold F
  rw [hA, add_mul]

theorem F_smul (a : ℂ) (θ : ι → ι → M → ℂ) (i j : ι) (x : M) (ζ : ℂ) :
    S.F (a • θ) i j x ζ = a * S.F θ i j x ζ := by
  classical
  have hV : V (a • θ) i j x = fun ξ => a * V θ i j x ξ := funext fun ξ => by
    unfold V
    rw [← mul_div_assoc]
    rfl
  unfold F A
  rw [hV]
  split_ifs
  · rw [deriv_const_mul_field]
    ring
  · ring
  · ring

theorem F_value (θ : ι → ι → M → ℂ) {x y : M} (hy : InDisc S.R x y) (i j : ι)
    (h : y ≠ x ∨ (S.μ.Q x = 0 ∧ x ∉ range s ∧ S.Dw x = 0)) :
    S.F θ i j x (chartAt ℂ x y) = θ i j y * S.w y / fr S.D x y := by
  classical
  by_cases hyx : y = x
  · subst hyx
    obtain ⟨hQ, hx, hDw⟩ := h.resolve_left (fun h => h rfl)
    have hm : mark s y = 0 := if_neg hx
    have hD0 : S.D y = 0 := by rw [S.hD, hQ, hm, add_zero, neg_zero]
    have hfr : fr S.D y y = 1 := by
      unfold fr
      rw [hD0, neg_zero, zpow_zero]
    unfold F A
    rw [if_neg hx, V_center, S.W_center_eq, S.unit_center y hQ hDw, hfr, div_one]
  have hsy : (chartAt ℂ x).symm (chartAt ℂ x y) = y := (chartAt ℂ x).left_inv hy.1
  have hζc : chartAt ℂ x y ≠ chartAt ℂ x x := fun h =>
    hyx ((chartAt ℂ x).injOn hy.1 (mem_chart_source ℂ x) h)
  have h0 : chartAt ℂ x y - chartAt ℂ x x ≠ 0 := sub_ne_zero.2 hζc
  have hcf := chartFactor_ne (M := M) ((chartAt ℂ x).map_source hy.1)
  have hW : S.W x (chartAt ℂ x y) = S.w y * chartFactor M x (chartAt ℂ x y)
      * (chartAt ℂ x y - chartAt ℂ x x) ^ (-S.μ.Q x) := by
    unfold W
    rw [if_neg hζc]
    unfold rep
    rw [hsy, pow_one]
  have hVv : V θ i j x (chartAt ℂ x y) = θ i j y / chartFactor M x (chartAt ℂ x y) := by
    unfold V
    rw [hsy]
  have hfr : fr S.D x y = (chartAt ℂ x y - chartAt ℂ x x) ^ (S.μ.Q x + mark s x) := by
    unfold fr
    rw [S.hD, neg_neg]
  have hp : (chartAt ℂ x y - chartAt ℂ x x) ^ (S.μ.Q x) ≠ 0 := zpow_ne_zero _ h0
  unfold F A
  rw [hfr, zpow_add₀ h0, hW]
  by_cases hx : x ∈ range s
  · have hm : mark s x = 1 := if_pos hx
    rw [if_pos hx, if_neg hζc, hVv, hm, zpow_one, zpow_neg]
    generalize (chartAt ℂ x y - chartAt ℂ x x) ^ (S.μ.Q x) = P at hp ⊢
    field_simp
    ring
  · have hm : mark s x = 0 := if_neg hx
    rw [if_neg hx, hVv, hm, zpow_zero, mul_one, zpow_neg]
    generalize (chartAt ℂ x y - chartAt ℂ x x) ^ (S.μ.Q x) = P at hp ⊢
    field_simp
    ring

theorem F_trans (θ : ι → ι → M → ℂ) {x x' : M} {ζ : ℂ} (hζ : ζ ∈ ovl S.R x x') (i j : ι) :
    S.F θ i j x ζ = tf S.D x x' ((chartAt ℂ x).symm ζ) * S.F θ i j x' (tr x' x ζ) := by
  by_cases hxx : x = x'
  · subst hxx
    have e : tr x x ζ = ζ := (chartAt ℂ x).right_inv (disc_target S.hR hζ.1)
    rw [e, tf_self, one_mul]
  obtain ⟨hζx, hd'⟩ := of_ovl hζ
  obtain ⟨y, hy⟩ : ∃ y, y = (chartAt ℂ x).symm ζ := ⟨_, rfl⟩
  have hd : InDisc S.R x y := hy ▸ disc_symm S.hR hζx
  rw [← hy] at hd' ⊢
  have key : ∀ a b : M, InDisc S.R b y → a ≠ b →
      y ≠ a ∨ (S.μ.Q a = 0 ∧ a ∉ range s ∧ S.Dw a = 0) := by
    intro a b hb hab
    by_cases h : y = a
    · refine Or.inr ?_
      rw [← h]
      exact S.clean b y hb (by rw [h]; exact hab)
    · exact Or.inl h
  have h1 := S.F_value θ hd i j (key x x' hd' hxx)
  have h2 := S.F_value θ hd' i j (key x' x hd (Ne.symm hxx))
  have e1 : chartAt ℂ x y = ζ := by
    rw [hy]
    exact (chartAt ℂ x).right_inv (disc_target S.hR hζx)
  have e2 : chartAt ℂ x' y = tr x' x ζ := by
    rw [hy]
    rfl
  rw [e1] at h1
  rw [e2] at h2
  rw [h1, h2]
  unfold tf
  rw [if_neg hxx]
  have a := fr_ne S.hR hd hd' hxx
  have b := fr_ne S.hR hd' hd (Ne.symm hxx)
  field_simp
  ring

/-! ## The `(0,1)`-form of a cocycle -/

/-- The `∂̄` of the smooth splitting of the cochain. -/
def eta (θ : ι → ι → M → ℂ) (x : M) (ζ : ℂ) : ℂ :=
  ∑ k : Fin S.N, dbar (fun v => rho S.R S.z k ((chartAt ℂ x).symm v)) ζ
    * S.F θ (S.α (S.z k)) (S.α x) x ζ

variable [T2Space M]

theorem rho_alt (k : Fin S.N) (x : M) {ζ : ℂ} (hζ : ζ ∈ (chartAt ℂ x).target) :
    InDisc S.R (S.z k) ((chartAt ℂ x).symm ζ) ∨
      ∀ᶠ ξ in 𝓝 ζ, rho S.R S.z k ((chartAt ℂ x).symm ξ) = 0 := by
  by_cases h : (chartAt ℂ x).symm ζ ∈ (chartAt ℂ (S.z k)).symm '' Qd S.R S.z k
  · obtain ⟨v, hv, e⟩ := h
    exact Or.inl (e ▸ disc_symm S.hR (Qd_disc S.hR k hv))
  right
  have hK : IsCompact ((chartAt ℂ (S.z k)).symm '' Qd S.R S.z k) :=
    isClosed_disc_image (b := S.R (S.z k) / 4) (Qd_target S.hR k) (isCompact_closedBall _ _)
      subset_rfl
  filter_upwards [((chartAt ℂ x).continuousAt_symm hζ).tendsto.eventually
    (hK.isClosed.isOpen_compl.mem_nhds h)] with ξ hξ
  by_contra h0
  obtain ⟨h1, h2⟩ := rho_supp S.hR h0
  exact hξ ⟨_, mem_closedBall_iff_norm.2 h2.le, (chartAt ℂ (S.z k)).left_inv h1⟩

theorem sum_dbar_rho (x : M) {ζ : ℂ} (hζ : ζ ∈ (chartAt ℂ x).target) :
    ∑ k : Fin S.N, dbar (fun v => rho S.R S.z k ((chartAt ℂ x).symm v)) ζ = 0 := by
  have hd : ∀ k : Fin S.N,
      DifferentiableAt ℝ (fun v => rho S.R S.z k ((chartAt ℂ x).symm v)) ζ := fun k =>
    diffAt_of_disc (chartAt ℂ x).open_target (rho_smooth S.hR S.hcov k x) hζ
  have h1 : dbar (fun v => ∑ k : Fin S.N, rho S.R S.z k ((chartAt ℂ x).symm v)) ζ
      = ∑ k : Fin S.N, dbar (fun v => rho S.R S.z k ((chartAt ℂ x).symm v)) ζ := by
    unfold dbar
    rw [fderiv_sum fun k _ => hd k]
    simp only [ContinuousLinearMap.sum_apply]
    rw [Finset.mul_sum, Finset.sum_add_distrib]
  have h2 : (fun v => ∑ k : Fin S.N, rho S.R S.z k ((chartAt ℂ x).symm v)) = fun _ => 1 :=
    funext fun v => rho_sum S.hR S.hcov _
  rw [← h1, h2]
  simp [dbar]

theorem eta_form {θ : ι → ι → M → ℂ} (hθ : IsCocycle s U θ) : IsForm S.D S.R (S.eta θ) := by
  refine ⟨fun x => ?_, fun x x' ζ hζ => ?_⟩
  · show ContDiffOn ℝ ∞ (fun ζ => ∑ k : Fin S.N,
      dbar (fun v => rho S.R S.z k ((chartAt ℂ x).symm v)) ζ
        * S.F θ (S.α (S.z k)) (S.α x) x ζ) (disc S.R x)
    refine ContDiffOn.sum fun k _ => fun ζ hζ => ContDiffAt.contDiffWithinAt ?_
    have ht := disc_target S.hR hζ
    rcases S.rho_alt k x ht with h | h
    · have hy : (chartAt ℂ x).symm ζ ∈ U (S.α (S.z k)) ∩ U (S.α x) :=
        ⟨S.hα _ _ h, S.hα _ _ (disc_symm S.hR hζ)⟩
      have h1 := (contDiffOn_dbar (chartAt ℂ x).open_target
        (rho_smooth S.hR S.hcov k x)).contDiffAt ((chartAt ℂ x).open_target.mem_nhds ht)
      have h2 : ContDiffAt ℝ ∞ (S.F θ (S.α (S.z k)) (S.α x) x) ζ :=
        ((S.F_analytic hθ hζ hy).contDiffAt (n := ∞)).restrict_scalars ℝ
      exact h1.mul h2
    · refine (contDiffAt_const (c := (0:ℂ))).congr_of_eventuallyEq ?_
      filter_upwards [h.eventually_nhds] with ξ hξ
      rw [dbar_of_zero hξ, zero_mul]
  obtain ⟨hζx, hd'⟩ := of_ovl hζ
  have htx := disc_target S.hR hζx
  have htx' : tr x' x ζ ∈ (chartAt ℂ x').target := disc_target S.hR hζ.2.2
  obtain ⟨y, hy⟩ : ∃ y, y = (chartAt ℂ x).symm ζ := ⟨_, rfl⟩
  have hys : (chartAt ℂ x').symm (tr x' x ζ) = y := by
    rw [hy]
    exact ovl_symm x x' hζ
  have hd : InDisc S.R x y := hy ▸ disc_symm S.hR hζx
  rw [← hy] at hd' ⊢
  have hτ := (tr_analytic x' x hζ.2.1).differentiableAt
  have hterm : ∀ k : Fin S.N, dbar (fun v => rho S.R S.z k ((chartAt ℂ x).symm v)) ζ
      * S.F θ (S.α (S.z k)) (S.α x) x ζ
      = tf S.D x x' y * (starRingEnd ℂ) (deriv (tr x' x) ζ)
        * (dbar (fun v => rho S.R S.z k ((chartAt ℂ x').symm v)) (tr x' x ζ)
            * S.F θ (S.α (S.z k)) (S.α x') x' (tr x' x ζ)
          + dbar (fun v => rho S.R S.z k ((chartAt ℂ x').symm v)) (tr x' x ζ)
            * S.F θ (S.α x') (S.α x) x' (tr x' x ζ)) := by
    intro k
    have hch : dbar (fun v => rho S.R S.z k ((chartAt ℂ x).symm v)) ζ
        = dbar (fun v => rho S.R S.z k ((chartAt ℂ x').symm v)) (tr x' x ζ)
          * (starRingEnd ℂ) (deriv (tr x' x) ζ) := by
      have e : (fun v => rho S.R S.z k ((chartAt ℂ x).symm v)) =ᶠ[𝓝 ζ]
          fun ξ => (fun v => rho S.R S.z k ((chartAt ℂ x').symm v)) (tr x' x ξ) := by
        filter_upwards [(isOpen_dom x' x).mem_nhds hζ.2.1] with ξ hξ
        show rho S.R S.z k _ = rho S.R S.z k _
        rw [tr_symm x' x hξ]
      have hg' : DifferentiableAt ℝ (fun v => rho S.R S.z k ((chartAt ℂ x').symm v))
          (tr x' x ζ) :=
        diffAt_of_disc (chartAt ℂ x').open_target (rho_smooth S.hR S.hcov k x') htx'
      rw [dbar_congr e, dbar_comp hg' hτ]
    rcases S.rho_alt k x htx with h | h
    · have hk : y ∈ U (S.α (S.z k)) := S.hα _ _ (hy ▸ h)
      have hx' : y ∈ U (S.α x') := S.hα _ _ hd'
      have hx : y ∈ U (S.α x) := S.hα _ _ hd
      have h1 := S.F_trans θ hζ (S.α (S.z k)) (S.α x)
      rw [← hy] at h1
      have h2 := S.F_split hθ (i := S.α (S.z k)) (j := S.α x') (k := S.α x) (x := x')
        (ζ := tr x' x ζ) hζ.2.2 (by rw [hys]; exact ⟨⟨hk, hx'⟩, hx⟩)
      rw [h1, h2, hch]
      ring
    · have h0 : dbar (fun v => rho S.R S.z k ((chartAt ℂ x).symm v)) ζ = 0 := dbar_of_zero h
      have h0' : dbar (fun v => rho S.R S.z k ((chartAt ℂ x').symm v)) (tr x' x ζ)
          * (starRingEnd ℂ) (deriv (tr x' x) ζ) = 0 := by rw [← hch]; exact h0
      rcases mul_eq_zero.1 h0' with h3 | h3
      · rw [h0, h3]; ring
      · rw [h0, h3]; ring
  unfold eta
  rw [Finset.sum_congr rfl fun k _ => hterm k, ← Finset.mul_sum, Finset.sum_add_distrib,
    ← Finset.sum_mul, S.sum_dbar_rho x' htx', zero_mul, add_zero]

theorem eta_add {θ θ' : ι → ι → M → ℂ} (hθ : IsCocycle s U θ) (hθ' : IsCocycle s U θ') (x : M)
    {ζ : ℂ} (hζ : ζ ∈ disc S.R x) : S.eta (θ + θ') x ζ = S.eta θ x ζ + S.eta θ' x ζ := by
  unfold eta
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun k _ => ?_
  rcases S.rho_alt k x (disc_target S.hR hζ) with h | h
  · have hy : (chartAt ℂ x).symm ζ ∈ U (S.α (S.z k)) ∩ U (S.α x) :=
      ⟨S.hα _ _ h, S.hα _ _ (disc_symm S.hR hζ)⟩
    rw [S.F_add hθ hθ' hy, mul_add]
  · rw [dbar_of_zero h]
    ring

omit [T2Space M] in
theorem eta_smul (a : ℂ) (θ : ι → ι → M → ℂ) (x : M) (ζ : ℂ) :
    S.eta (a • θ) x ζ = a * S.eta θ x ζ := by
  unfold eta
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [S.F_smul]
  ring

/-- The pairing of the form of a cocycle with the dual bundle. -/
def L [CompactSpace M] [ConnectedSpace M] :
    cocycles s U →ₗ[ℂ] Module.Dual ℂ (diffSpace M 1 (fun x => -S.D x)) where
  toFun θ := pairDual S.hR S.hcov (S.eta_form θ.2)
  map_add' θ θ' := LinearMap.ext fun g =>
    pair_add S.hR S.hcov g.2 (S.eta_form θ.2) (S.eta_form θ'.2)
      fun x _ hζ => S.eta_add θ.2 θ'.2 x hζ
  map_smul' a θ := LinearMap.ext fun _ =>
    pair_smul a fun x ζ _ => S.eta_smul a θ.1 x ζ

/-! ## Exact forms come from coboundaries -/

/-- The holomorphic splitting of the cochain on `U i`. -/
def G (θ : ι → ι → M → ℂ) (J : M → ℂ → ℂ) (i : ι) (x : M) (ζ : ℂ) : ℂ :=
  (∑ k : Fin S.N, rho S.R S.z k ((chartAt ℂ x).symm ζ) * S.F θ (S.α (S.z k)) i x ζ) - J x ζ

theorem G_analytic {θ : ι → ι → M → ℂ} (hθ : IsCocycle s U θ) {J : M → ℂ → ℂ}
    (hJ : IsSec S.D S.R J) (hJe : ∀ x, ∀ ζ ∈ disc S.R x, dbar (J x) ζ = S.eta θ x ζ)
    (i : ι) (x : M) {ζ : ℂ} (hζ : ζ ∈ disc S.R x) (hy : (chartAt ℂ x).symm ζ ∈ U i) :
    AnalyticAt ℂ (S.G θ J i x) ζ := by
  have hO : IsOpen (disc S.R x ∩ (chartAt ℂ x).symm ⁻¹' U i) :=
    ((chartAt ℂ x).continuousOn_symm.mono fun _ h => disc_target S.hR h).isOpen_inter_preimage
      isOpen_ball (S.hU i)
  suffices h : DifferentiableOn ℂ (S.G θ J i x) (disc S.R x ∩ (chartAt ℂ x).symm ⁻¹' U i) from
    h.analyticAt (hO.mem_nhds ⟨hζ, hy⟩)
  rintro ξ ⟨hξ, hyξ⟩
  refine DifferentiableAt.differentiableWithinAt ?_
  have ht := disc_target S.hR hξ
  have key : ∀ k : Fin S.N, DifferentiableAt ℝ
      (fun v => rho S.R S.z k ((chartAt ℂ x).symm v) * S.F θ (S.α (S.z k)) i x v) ξ ∧
      dbar (fun v => rho S.R S.z k ((chartAt ℂ x).symm v) * S.F θ (S.α (S.z k)) i x v) ξ
        = dbar (fun v => rho S.R S.z k ((chartAt ℂ x).symm v)) ξ
            * S.F θ (S.α (S.z k)) (S.α x) x ξ
          + dbar (fun v => rho S.R S.z k ((chartAt ℂ x).symm v)) ξ * S.F θ (S.α x) i x ξ := by
    intro k
    rcases S.rho_alt k x ht with h | h
    · have hk : (chartAt ℂ x).symm ξ ∈ U (S.α (S.z k)) := S.hα _ _ h
      have hF := S.F_analytic hθ (i := S.α (S.z k)) (j := i) (x := x) hξ ⟨hk, hyξ⟩
      have h1 : DifferentiableAt ℝ (fun v => rho S.R S.z k ((chartAt ℂ x).symm v)) ξ :=
        diffAt_of_disc (chartAt ℂ x).open_target (rho_smooth S.hR S.hcov k x) ht
      have h2 : DifferentiableAt ℝ (S.F θ (S.α (S.z k)) i x) ξ :=
        hF.differentiableAt.restrictScalars ℝ
      refine ⟨h1.mul h2, ?_⟩
      rw [dbar_mul h1 h2, dbar_holo hF.differentiableAt, mul_zero, add_zero,
        S.F_split hθ (j := S.α x) hξ ⟨⟨hk, S.hα _ _ (disc_symm S.hR hξ)⟩, hyξ⟩, mul_add]
    · have h0 : (fun v => rho S.R S.z k ((chartAt ℂ x).symm v) * S.F θ (S.α (S.z k)) i x v)
          =ᶠ[𝓝 ξ] fun _ => 0 := by
        filter_upwards [h] with v hv
        rw [hv, zero_mul]
      refine ⟨(differentiableAt_const (0:ℂ)).congr_of_eventuallyEq h0, ?_⟩
      rw [dbar_of_zero h0, dbar_of_zero h]
      ring
  have hJd : DifferentiableAt ℝ (J x) ξ := diffAt_of_disc isOpen_ball (hJ.1 x) hξ
  have hsd : DifferentiableAt ℝ (fun v => ∑ k : Fin S.N,
      rho S.R S.z k ((chartAt ℂ x).symm v) * S.F θ (S.α (S.z k)) i x v) ξ :=
    DifferentiableAt.sum fun k _ => (key k).1
  refine differentiableAt_of_dbar_eq_zero (show DifferentiableAt ℝ (S.G θ J i x) ξ from
    hsd.sub hJd) ?_
  have h3 : dbar (S.G θ J i x) ξ = (∑ k : Fin S.N, dbar (fun v =>
      rho S.R S.z k ((chartAt ℂ x).symm v) * S.F θ (S.α (S.z k)) i x v) ξ) - dbar (J x) ξ := by
    have e : S.G θ J i x = fun v => (∑ k : Fin S.N,
        rho S.R S.z k ((chartAt ℂ x).symm v) * S.F θ (S.α (S.z k)) i x v) - J x v := rfl
    rw [e]
    unfold dbar
    rw [fderiv_sub hsd hJd, fderiv_sum fun k _ => (key k).1]
    simp only [ContinuousLinearMap.sub_apply, ContinuousLinearMap.sum_apply]
    rw [Finset.sum_add_distrib, ← Finset.mul_sum]
    ring
  rw [h3, Finset.sum_congr rfl fun k _ => (key k).2, Finset.sum_add_distrib,
    ← Finset.sum_mul, S.sum_dbar_rho x ht, zero_mul, add_zero, hJe x ξ hξ]
  unfold eta
  rw [sub_self]

theorem G_trans (θ : ι → ι → M → ℂ) {J : M → ℂ → ℂ} (hJ : IsSec S.D S.R J) (i : ι) {x x' : M}
    {ζ : ℂ} (hζ : ζ ∈ ovl S.R x x') :
    S.G θ J i x ζ = tf S.D x x' ((chartAt ℂ x).symm ζ) * S.G θ J i x' (tr x' x ζ) := by
  unfold G
  have hs : (chartAt ℂ x').symm (tr x' x ζ) = (chartAt ℂ x).symm ζ := ovl_symm x x' hζ
  rw [mul_sub, ← hJ.2 x x' ζ hζ, Finset.mul_sum]
  congr 1
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [hs, S.F_trans θ hζ (S.α (S.z k)) i]
  ring

open Classical in
/-- The vector field on `U i`. -/
def wv (θ : ι → ι → M → ℂ) (J : M → ℂ → ℂ) (i : ι) (y : M) : ℂ :=
  if y ∈ range s then 0 else S.G θ J i y (chartAt ℂ y y) / S.W y (chartAt ℂ y y)

omit [T2Space M] in
theorem wv_mark (θ : ι → ι → M → ℂ) (J : M → ℂ → ℂ) (i : ι) (k : Fin n) :
    S.wv θ J i (s k) = 0 := by
  unfold wv
  rw [if_pos (mem_range_self k)]

theorem wv_holo {θ : ι → ι → M → ℂ} (hθ : IsCocycle s U θ) {J : M → ℂ → ℂ}
    (hJ : IsSec S.D S.R J) (hJe : ∀ x, ∀ ζ ∈ disc S.R x, dbar (J x) ζ = S.eta θ x ζ)
    (i : ι) (p : M) (hp : p ∈ U i) :
    ∃ h : ℂ → ℂ, AnalyticAt ℂ h (chartAt ℂ p p) ∧ ∀ᶠ z in 𝓝 (chartAt ℂ p p),
      S.wv θ J i ((chartAt ℂ p).symm z) = h z * chartFactor M p z := by
  classical
  have hc : chartAt ℂ p p ∈ disc S.R p := center_disc S.hR p
  have hpp : (chartAt ℂ p).symm (chartAt ℂ p p) = p :=
    (chartAt ℂ p).left_inv (mem_chart_source ℂ p)
  have hGa := S.G_analytic hθ hJ hJe i p hc (by rw [hpp]; exact hp)
  have hWa := S.W_spec p hc
  obtain ⟨e, he⟩ : ∃ e : ℕ, e = if p ∈ range s then 1 else 0 := ⟨_, rfl⟩
  have hm : mark s p = (e : ℤ) := by
    unfold mark
    rw [he]
    split_ifs <;> rfl
  refine ⟨fun z => S.G θ J i p z / S.W p z * (z - chartAt ℂ p p) ^ e,
    (hGa.div hWa.1 hWa.2).mul ((analyticAt_id.sub analyticAt_const).pow e), ?_⟩
  refine eventually_punctured_and_center ?_ ?_
  swap
  · show S.wv θ J i ((chartAt ℂ p).symm (chartAt ℂ p p))
      = S.G θ J i p (chartAt ℂ p p) / S.W p (chartAt ℂ p p)
        * (chartAt ℂ p p - chartAt ℂ p p) ^ e * chartFactor M p (chartAt ℂ p p)
    rw [hpp, sub_self, chartFactor_center, mul_one, he]
    unfold wv
    split_ifs with h
    · rw [pow_one, mul_zero]
    · rw [pow_zero, mul_one]
  have h1 : ∀ᶠ z in 𝓝[≠] (chartAt ℂ p p),
      z ∈ disc S.R p ∧ (chartAt ℂ p).symm z ∈ U i := by
    refine nhdsWithin_le_nhds (Filter.inter_mem (isOpen_ball.mem_nhds hc) ?_)
    exact ((chartAt ℂ p).continuousAt_symm (mem_chart_target ℂ p)).preimage_mem_nhds
      ((S.hU i).mem_nhds (by rwa [hpp]))
  filter_upwards [h1, self_mem_nhdsWithin] with z hz hzc
  obtain ⟨hzd, hzU⟩ := hz
  replace hzc : z ≠ chartAt ℂ p p := hzc
  have ht := disc_target S.hR hzd
  obtain ⟨y, hy⟩ : ∃ y, y = (chartAt ℂ p).symm z := ⟨_, rfl⟩
  have hyp : y ≠ p := fun h => hzc (by rw [← (chartAt ℂ p).right_inv ht, ← hy, h])
  have hd : InDisc S.R p y := hy ▸ disc_symm S.hR hzd
  obtain ⟨hQ, hys, hDw⟩ := S.clean p y hd hyp
  have hov : z ∈ ovl S.R p y := mem_ovl S.hR hzd (by
    rw [← hy]
    exact ⟨mem_chart_source ℂ y, center_disc S.hR y⟩)
  have htr : tr y p z = chartAt ℂ y y := by
    show chartAt ℂ y ((chartAt ℂ p).symm z) = _
    rw [← hy]
  have hG := S.G_trans θ hJ i hov
  rw [← hy, htr] at hG
  have htf : tf S.D p y y = (z - chartAt ℂ p p) ^ (S.D p) := by
    unfold tf
    rw [if_neg (Ne.symm hyp)]
    have h2 : fr S.D y y = 1 := by
      have h0 : mark s y = 0 := if_neg hys
      unfold fr
      rw [S.hD y, hQ, h0, add_zero, neg_zero, neg_zero, zpow_zero]
    have h3 : fr S.D p y = (z - chartAt ℂ p p) ^ (-S.D p) := by
      unfold fr
      rw [hy, (chartAt ℂ p).right_inv ht]
    rw [h2, h3, one_div, zpow_neg, inv_inv]
  have hWy : S.W y (chartAt ℂ y y) = S.w y := by
    rw [S.W_center_eq, S.unit_center y hQ hDw]
  have hWp : S.W p z = S.w y * chartFactor M p z * (z - chartAt ℂ p p) ^ (-S.μ.Q p) := by
    unfold W
    rw [if_neg hzc]
    unfold rep
    rw [← hy, pow_one]
  have hw0 : S.w y ≠ 0 := hWy ▸ (S.W_spec y (center_disc S.hR y)).2
  have h0 : z - chartAt ℂ p p ≠ 0 := sub_ne_zero.2 hzc
  have hDp : S.D p = -(S.μ.Q p) + -(e : ℤ) := by rw [S.hD, hm, neg_add]
  show S.wv θ J i ((chartAt ℂ p).symm z)
    = S.G θ J i p z / S.W p z * (z - chartAt ℂ p p) ^ e * chartFactor M p z
  rw [← hy]
  unfold wv
  rw [if_neg hys, hWy, hG, htf, hWp, hDp, zpow_add₀ h0, zpow_neg, zpow_neg, zpow_natCast]
  have hP : (z - chartAt ℂ p p) ^ (S.μ.Q p) ≠ 0 := zpow_ne_zero _ h0
  have hE : (z - chartAt ℂ p p) ^ e ≠ 0 := pow_ne_zero _ h0
  have hcf := chartFactor_ne ht
  generalize (z - chartAt ℂ p p) ^ (S.μ.Q p) = P at hP ⊢
  generalize (z - chartAt ℂ p p) ^ e = E at hE ⊢
  field_simp
  ring

theorem wv_diff {θ : ι → ι → M → ℂ} (hθ : IsCocycle s U θ) (J : M → ℂ → ℂ) (i j : ι) (x : M)
    (hx : x ∈ U i ∩ U j) : θ i j x = S.wv θ J j x - S.wv θ J i x := by
  classical
  by_cases h : x ∈ range s
  · obtain ⟨k, rfl⟩ := h
    rw [S.wv_mark, S.wv_mark, sub_zero]
    exact (hθ.1 i j).2 k hx
  have hc : chartAt ℂ x x ∈ disc S.R x := center_disc S.hR x
  have hxx : (chartAt ℂ x).symm (chartAt ℂ x x) = x :=
    (chartAt ℂ x).left_inv (mem_chart_source ℂ x)
  have hG : S.G θ J j x (chartAt ℂ x x) - S.G θ J i x (chartAt ℂ x x)
      = S.F θ i j x (chartAt ℂ x x) := by
    unfold G
    rw [sub_sub_sub_cancel_right, ← Finset.sum_sub_distrib]
    have hk : ∀ k : Fin S.N,
        rho S.R S.z k ((chartAt ℂ x).symm (chartAt ℂ x x))
            * S.F θ (S.α (S.z k)) j x (chartAt ℂ x x)
          - rho S.R S.z k ((chartAt ℂ x).symm (chartAt ℂ x x))
            * S.F θ (S.α (S.z k)) i x (chartAt ℂ x x)
        = rho S.R S.z k ((chartAt ℂ x).symm (chartAt ℂ x x))
            * S.F θ i j x (chartAt ℂ x x) := by
      intro k
      by_cases h0 : rho S.R S.z k ((chartAt ℂ x).symm (chartAt ℂ x x)) = 0
      · rw [h0]; ring
      have hkU : (chartAt ℂ x).symm (chartAt ℂ x x) ∈ U (S.α (S.z k)) := by
        obtain ⟨h1, h2⟩ := rho_supp S.hR h0
        refine S.hα _ _ ⟨h1, mem_ball_iff_norm.2 (h2.trans ?_)⟩
        linarith [S.hR.pos (S.z k)]
      rw [S.F_split hθ (i := S.α (S.z k)) (j := i) (k := j) hc
        ⟨⟨hkU, by rw [hxx]; exact hx.1⟩, by rw [hxx]; exact hx.2⟩]
      ring
    rw [Finset.sum_congr rfl fun k _ => hk k, ← Finset.sum_mul, rho_sum S.hR S.hcov, one_mul]
  unfold wv
  rw [if_neg h, if_neg h, ← sub_div, hG]
  unfold F A
  rw [if_neg h, V_center, mul_div_cancel_right₀ _ (S.W_spec x hc).2]

end Setup

end ImplicitAtlas.Full.DM.Impl.Universality.VectorH1

namespace ImplicitAtlas.Impl.Full.XP.TerminalAnalysis.RecoveredCurveFamilies.Charts.Smooth.Universality

open ImplicitAtlas.Full ImplicitAtlas.Full.DM ImplicitAtlas.Full.GW
open ImplicitAtlas.Full.DM.Impl.Universality.VectorH1

theorem vector_h1_bound :
    ∀ (M : Type) [TopologicalSpace M] [T2Space M] [CompactSpace M] [ConnectedSpace M]
      [ChartedSpace ℂ M] [IsManifold 𝓘(ℂ, ℂ) ω M] (g n : ℕ), stableRange g n →
    Module.finrank ℂ (diffSpace M 1 0) = g →
    ∀ (s : Fin n → M), Function.Injective s →
    ∀ (ι : Type) [Finite ι] (U : ι → Set M), (∀ i, IsOpen (U i)) → (∀ x, ∃ i, x ∈ U i) →
    let Cocycle : (ι → ι → M → ℂ) → Prop := fun θ =>
      (∀ i j, ((∀ p ∈ (U i ∩ U j), ∃ h : ℂ → ℂ, AnalyticAt ℂ h (chartAt ℂ p p) ∧
          ∀ᶠ z in 𝓝 (chartAt ℂ p p), θ i j ((chartAt ℂ p).symm z) = h z * chartFactor M p z) ∧
        (∀ k, s k ∈ (U i ∩ U j) → θ i j (s k) = 0))) ∧
      (∀ i j k, ∀ x ∈ U i ∩ U j ∩ U k, θ i k x = θ i j x + θ j k x)
    ∃ κ : Fin (3*g+n-3) → ι → ι → M → ℂ, (∀ a, Cocycle (κ a)) ∧
      ∀ θ, Cocycle θ → ∃ (t : Fin (3*g+n-3) → ℂ) (w : ι → M → ℂ),
        (∀ i, ((∀ p ∈ (U i), ∃ h : ℂ → ℂ, AnalyticAt ℂ h (chartAt ℂ p p) ∧
          ∀ᶠ z in 𝓝 (chartAt ℂ p p), w i ((chartAt ℂ p).symm z) = h z * chartFactor M p z) ∧
        (∀ k, s k ∈ (U i) → w i (s k) = 0))) ∧
        ∀ i j, ∀ x ∈ U i ∩ U j, θ i j x = (∑ a, t a * κ a i j x) + (w j x - w i x) := by
  intro M _ _ _ _ _ _ g n hst hg s hs ι _ U hU hUc Cocycle
  classical
  obtain ⟨S⟩ := exists_setup s U hU hUc
  have hst' : 2 * g + n > 2 := hst
  have hS := mark_finite (M := M) s
  have hdeg : deg (mark s) hS = n := deg_mark s hs hS
  have hDf : (Function.support S.D).Finite := by
    refine (S.μ.fin.union hS).subset fun p hp => ?_
    by_contra h
    rw [mem_union, not_or] at h
    have h1 : S.μ.Q p = 0 := by by_contra h1; exact h.1 h1
    have h2 : mark s p = 0 := by by_contra h2; exact h.2 h2
    exact hp (by rw [S.hD, h1, h2, add_zero, neg_zero])
  have hpos : 0 < 2 * (Module.finrank ℂ (diffSpace M 1 (0 : M → ℤ)) : ℤ) - 2
      + deg (mark s) hS := by
    rw [hdeg, hg]
    omega
  obtain ⟨hfd, hdim⟩ := finrank_dual S.μ S.hm (mark s) hS (mark_nonneg s) hpos S.D S.hD hDf
  rw [hg, hdeg] at hdim
  have hdim' : Module.finrank ℂ (diffSpace M 1 (fun p => -S.D p)) = 3 * g + n - 3 := by omega
  have := hfd
  obtain ⟨κ, hκ⟩ := exists_spanning S.L (3 * g + n - 3)
    (by rw [Subspace.dual_finrank_eq, hdim'])
  refine ⟨fun a => (κ a).1, fun a => (κ a).2, fun θ hθ => ?_⟩
  obtain ⟨Θ, hΘ⟩ : ∃ Θ : cocycles s U, Θ.1 = θ := ⟨⟨θ, hθ⟩, rfl⟩
  obtain ⟨t, ht⟩ := hκ Θ
  obtain ⟨κs, hκs⟩ : ∃ κs : cocycles s U, κs = ∑ a, t a • κ a := ⟨_, rfl⟩
  have h0 : S.L (Θ - κs) = 0 := by
    rw [map_sub, ht, hκs, sub_self]
  obtain ⟨J, hJ, hJe⟩ := exact_of_pair S.hR S.hcov (S.eta_form (Θ - κs).2) (fun g' hg' => by
    have h := congrArg (fun φ : Module.Dual ℂ (diffSpace M 1 (fun x => -S.D x)) => φ ⟨g', hg'⟩) h0
    exact h)
  refine ⟨t, fun i y => S.wv (Θ - κs).1 J i y, fun i =>
    ⟨fun p hp => S.wv_holo (Θ - κs).2 hJ hJe i p hp, fun k _ => S.wv_mark _ J i k⟩,
    fun i j x hx => ?_⟩
  have h3 := S.wv_diff (Θ - κs).2 J i j x hx
  have h4 : (Θ - κs).1 i j x = θ i j x - ∑ a, t a * (κ a).1 i j x := by
    have e : κs.1 = ∑ a, t a • (κ a).1 := by
      rw [hκs]
      simp only [Submodule.coe_sum, Submodule.coe_smul]
    show Θ.1 i j x - κs.1 i j x = _
    rw [hΘ, e]
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
  show θ i j x = (∑ a, t a * (κ a).1 i j x)
    + (S.wv (Θ - κs).1 J j x - S.wv (Θ - κs).1 J i x)
  linear_combination h3 - h4

end ImplicitAtlas.Impl.Full.XP.TerminalAnalysis.RecoveredCurveFamilies.Charts.Smooth.Universality
