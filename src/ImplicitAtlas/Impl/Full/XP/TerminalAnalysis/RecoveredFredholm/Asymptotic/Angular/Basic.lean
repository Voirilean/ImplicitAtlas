import Mathlib
import ImplicitAtlas.Specs.Full.EL.AsymptoticAnalysis

/-! The angular operator `(2π)⁻¹ J d/dt` on the period-one orbit space (Pardon, Lemma B.5.2):
density of the weak `H¹` domain, its integer spectrum, its constant kernel and, for orthogonal
`J`, self-adjointness. -/

noncomputable section

open MeasureTheory Filter Set
open scoped ContDiff RealInnerProductSpace Topology

namespace ImplicitAtlas.Impl.Full.XP.TerminalAnalysis.RecoveredFredholm.Asymptotic.Angular

open ImplicitAtlas.Full.EL

instance orbitMeasure_probability : IsProbabilityMeasure orbitMeasure :=
  ⟨by simp [orbitMeasure]⟩

variable {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]

/-- Smooth one-periodic functions, the test functions of the weak derivative. -/
def IsPeriodicTest (f : ℝ → V) : Prop := ContDiff ℝ ∞ f ∧ Function.Periodic f 1

theorem memL2_of_continuous {f : ℝ → V} (hf : Continuous f) : Memℒp f 2 orbitMeasure := by
  obtain ⟨C, hC⟩ := (isCompact_Icc (a := (0 : ℝ)) (b := 1)).exists_bound_of_continuousOn
    hf.continuousOn
  refine Memℒp.of_bound hf.aestronglyMeasurable C ?_
  exact (ae_restrict_iff' measurableSet_Ioc).mpr
    (Eventually.of_forall fun t ht => hC t (Set.Ioc_subset_Icc_self ht))

/-- The `L²` class of a continuous function. -/
def toL {f : ℝ → V} (hf : Continuous f) : OrbitL2 V := (memL2_of_continuous hf).toLp f

theorem coe_toL {f : ℝ → V} (hf : Continuous f) : (toL hf : ℝ → V) =ᵐ[orbitMeasure] f :=
  (memL2_of_continuous hf).coeFn_toLp

theorem inner_toL (z : OrbitL2 V) {f : ℝ → V} (hf : Continuous f) :
    ⟪z, toL hf⟫ = ∫ t, ⟪z t, f t⟫ ∂orbitMeasure := by
  rw [L2.inner_def]
  refine integral_congr_ae ?_
  filter_upwards [coe_toL hf] with t ht
  rw [ht]

theorem inner_toL_toL {f g : ℝ → V} (hf : Continuous f) (hg : Continuous g) :
    ⟪toL hf, toL hg⟫ = ∫ t, ⟪f t, g t⟫ ∂orbitMeasure := by
  rw [inner_toL]
  refine integral_congr_ae ?_
  filter_upwards [coe_toL hf] with t ht
  rw [ht]

theorem one_le_smooth : (1 : WithTop ℕ∞) ≤ ∞ := by exact_mod_cast le_top

theorem continuous_deriv_test {f : ℝ → V} (hf : IsPeriodicTest f) : Continuous (deriv f) :=
  hf.1.continuous_deriv one_le_smooth

theorem integral_orbit (F : ℝ → V) : ∫ t, F t ∂orbitMeasure = ∫ t in (0 : ℝ)..1, F t := by
  rw [intervalIntegral.integral_of_le zero_le_one]
  rfl

theorem integral_inner_deriv {f g : ℝ → V} (hf : IsPeriodicTest f) (hg : IsPeriodicTest g) :
    ∫ t, ⟪deriv f t, g t⟫ ∂orbitMeasure = -∫ t, ⟪f t, deriv g t⟫ ∂orbitMeasure := by
  have hd : ∀ t, HasDerivAt (fun s => ⟪f s, g s⟫)
      (⟪f t, deriv g t⟫ + ⟪deriv f t, g t⟫) t := fun t =>
    (hf.1.differentiable one_le_smooth t).hasDerivAt.inner ℝ
      (hg.1.differentiable one_le_smooth t).hasDerivAt
  have c1 : Continuous fun t => ⟪f t, deriv g t⟫ := hf.1.continuous.inner (continuous_deriv_test hg)
  have c2 : Continuous fun t => ⟪deriv f t, g t⟫ := (continuous_deriv_test hf).inner hg.1.continuous
  have h := intervalIntegral.integral_eq_sub_of_hasDerivAt (a := (0 : ℝ)) (b := 1)
    (fun t _ => hd t) ((c1.add c2).intervalIntegrable 0 1)
  have hf1 : f 1 = f 0 := by simpa using hf.2 0
  have hg1 : g 1 = g 0 := by simpa using hg.2 0
  rw [intervalIntegral.integral_add (c1.intervalIntegrable 0 1) (c2.intervalIntegrable 0 1),
    hf1, hg1, sub_self] at h
  have e : ∀ F : ℝ → ℝ, ∫ t, F t ∂orbitMeasure = ∫ t in (0 : ℝ)..1, F t := fun F => by
    rw [intervalIntegral.integral_of_le zero_le_one]
    rfl
  rw [e, e]
  linarith

/-- The weak derivative tested against smooth periodic functions. -/
theorem isOrbitDerivative_iff (u w : OrbitL2 V) :
    IsOrbitDerivative u w ↔ ∀ (g : ℝ → V) (hg : IsPeriodicTest g),
      ⟪w, toL hg.1.continuous⟫ = -⟪u, toL (continuous_deriv_test hg)⟫ := by
  constructor
  · intro h g hg
    exact h _ _ ⟨g, hg.1, hg.2, coe_toL _, coe_toL _⟩
  · rintro h φ dφ ⟨g, hg1, hg2, hφ, hdφ⟩
    have hg : IsPeriodicTest g := ⟨hg1, hg2⟩
    have e1 : φ = toL hg.1.continuous := Lp.ext (EventuallyEq.trans hφ (coe_toL _).symm)
    have e2 : dφ = toL (continuous_deriv_test hg) :=
      Lp.ext (EventuallyEq.trans hdφ (coe_toL _).symm)
    unfold orbitInner
    rw [e1, e2]
    exact h g hg

theorem isOrbitDerivative_test {f : ℝ → V} (hf : IsPeriodicTest f) :
    IsOrbitDerivative (toL hf.1.continuous) (toL (continuous_deriv_test hf)) := by
  refine (isOrbitDerivative_iff _ _).mpr fun g hg => ?_
  rw [inner_toL_toL, inner_toL_toL]
  exact integral_inner_deriv hf hg

/-! ### Periodic test functions separate `L²` -/

theorem isPeriodicTest_periodize (g : ℝ → ℝ) (hg : ContDiff ℝ ∞ g)
    (hs : tsupport g ⊆ Set.Ioo (0 : ℝ) 1) : IsPeriodicTest (fun t => g (Int.fract t)) := by
  refine ⟨contDiff_iff_contDiffAt.mpr fun x => ?_, fun t => by simp [Int.fract_add_one]⟩
  by_cases hx : Int.fract x = 0
  · have h0 : g =ᶠ[𝓝 (0 : ℝ)] 0 := not_mem_tsupport_iff_eventuallyEq.mp fun h =>
      lt_irrefl (0 : ℝ) (hs h).1
    have h1 : g =ᶠ[𝓝 (1 : ℝ)] 0 := not_mem_tsupport_iff_eventuallyEq.mp fun h =>
      lt_irrefl (1 : ℝ) (hs h).2
    obtain ⟨ε0, hε0, H0⟩ := Metric.eventually_nhds_iff.mp h0
    obtain ⟨ε1, hε1, H1⟩ := Metric.eventually_nhds_iff.mp h1
    have hz : (fun t => g (Int.fract t)) =ᶠ[𝓝 x] fun _ => (0 : ℝ) := by
      refine Metric.eventually_nhds_iff.mpr
        ⟨min (min ε0 ε1) (1 / 2), lt_min (lt_min hε0 hε1) (by norm_num), fun t ht => ?_⟩
      have hxn : x = (⌊x⌋ : ℝ) := by
        rw [Int.fract] at hx
        linarith
      have ht' : |t - (⌊x⌋ : ℝ)| < min (min ε0 ε1) (1 / 2) := by
        rw [Real.dist_eq] at ht
        rwa [← hxn]
      have h3 := abs_lt.mp (lt_of_lt_of_le ht' (min_le_right _ _))
      have ht0 := abs_lt.mp (lt_of_lt_of_le ht' ((min_le_left _ _).trans (min_le_left _ _)))
      have ht1 := abs_lt.mp (lt_of_lt_of_le ht' ((min_le_left _ _).trans (min_le_right _ _)))
      rcases le_or_lt (⌊x⌋ : ℝ) t with h | h
      · have hf : Int.fract t = t - ⌊x⌋ := by
          have : ⌊t⌋ = ⌊x⌋ := Int.floor_eq_iff.mpr ⟨h, by linarith [h3.2]⟩
          rw [Int.fract, this]
        refine H0 ?_
        rw [Real.dist_eq, hf, sub_zero, abs_lt]
        exact ⟨by linarith [ht0.1], by linarith [ht0.2]⟩
      · have hf : Int.fract t = t - ⌊x⌋ + 1 := by
          have : ⌊t⌋ = ⌊x⌋ - 1 := by
            refine Int.floor_eq_iff.mpr ⟨?_, ?_⟩
            · push_cast
              linarith [h3.1]
            · push_cast
              linarith
          rw [Int.fract, this]
          push_cast
          ring
        refine H1 ?_
        rw [Real.dist_eq, hf, abs_lt]
        exact ⟨by linarith [ht1.1], by linarith [ht1.2]⟩
    exact (contDiffAt_const (c := (0 : ℝ))).congr_of_eventuallyEq hz
  · have hfr : (fun t => g (Int.fract t)) =ᶠ[𝓝 x] fun t => g (t - ⌊x⌋) := by
      have h1 : (⌊x⌋ : ℝ) < x :=
        (Int.floor_le x).lt_of_ne fun h => hx (by rw [Int.fract, h, sub_self])
      have h2 : x < ⌊x⌋ + 1 := Int.lt_floor_add_one x
      filter_upwards [Ioo_mem_nhds h1 h2] with t ht
      have : ⌊t⌋ = ⌊x⌋ := Int.floor_eq_iff.mpr ⟨ht.1.le, ht.2⟩
      rw [Int.fract, this]
    have hc : ContDiffAt ℝ ∞ (fun t => g (t - ⌊x⌋)) x :=
      (hg.comp (contDiff_id.sub contDiff_const)).contDiffAt
    exact hc.congr_of_eventuallyEq hfr

theorem integrable_orbit (z : OrbitL2 V) : Integrable (z : ℝ → V) orbitMeasure :=
  (Lp.memℒp z).integrable one_le_two

/-- An `L²` class orthogonal to every periodic test function vanishes. -/
theorem eq_zero_of_inner_test (z : OrbitL2 V)
    (h : ∀ (f : ℝ → V) (hf : IsPeriodicTest f), ⟪z, toL hf.1.continuous⟫ = 0) : z = 0 := by
  have hcoord : ∀ e : V, ∀ᵐ t ∂(volume : Measure ℝ), t ∈ Set.Ioo (0 : ℝ) 1 → ⟪z t, e⟫ = 0 := by
    intro e
    have hi : IntegrableOn (fun t => ⟪z t, e⟫) (Set.Ioc (0 : ℝ) 1) volume :=
      (integrable_orbit z).inner_const e
    refine isOpen_Ioo.ae_eq_zero_of_integral_contDiff_smul_eq_zero
      (hi.mono_set Set.Ioo_subset_Ioc_self).locallyIntegrableOn fun g hg _ hs => ?_
    have hG := isPeriodicTest_periodize g hg hs
    have hGe : IsPeriodicTest (fun t => g (Int.fract t) • e) :=
      ⟨hG.1.smul contDiff_const, fun t => by
        have := hG.2 t
        simp only at this ⊢
        rw [this]⟩
    have h0 := h _ hGe
    rw [inner_toL] at h0
    have hout : ∀ t, t ∉ Set.Ioc (0 : ℝ) 1 → g t • ⟪z t, e⟫ = 0 := by
      intro t ht
      have : g t = 0 := image_eq_zero_of_nmem_tsupport fun c =>
        ht (Set.Ioo_subset_Ioc_self (hs c))
      rw [this, zero_smul]
    rw [← setIntegral_eq_integral_of_forall_compl_eq_zero (μ := volume) (s := Set.Ioc (0 : ℝ) 1)
      (f := fun t => g t • ⟪z t, e⟫) hout]
    refine Eq.trans ?_ h0
    unfold orbitMeasure
    refine integral_congr_ae ((ae_restrict_mem measurableSet_Ioc).mono fun t ht => ?_)
    have hg1 : g 1 = 0 := image_eq_zero_of_nmem_tsupport fun c => lt_irrefl (1 : ℝ) (hs c).2
    have hg0 : g 0 = 0 := image_eq_zero_of_nmem_tsupport fun c => lt_irrefl (0 : ℝ) (hs c).1
    have hgt : g (Int.fract t) = g t := by
      rcases ht.2.lt_or_eq with h1 | h1
      · rw [Int.fract_eq_self.mpr ⟨ht.1.le, h1⟩]
      · rw [h1, Int.fract_one, hg0, hg1]
    simp only [real_inner_smul_right, hgt, smul_eq_mul]
  set b := stdOrthonormalBasis ℝ V with hb
  refine (Lp.eq_zero_iff_ae_eq_zero).mpr ?_
  have hall : ∀ᵐ t ∂(volume : Measure ℝ), ∀ i, t ∈ Set.Ioo (0 : ℝ) 1 → ⟪z t, b i⟫ = 0 :=
    ae_all_iff.mpr fun i => hcoord (b i)
  have hne : ∀ᵐ t ∂(volume : Measure ℝ), t ≠ 1 := by
    rw [ae_iff]
    simp
  refine (ae_restrict_iff' measurableSet_Ioc).mpr ?_
  filter_upwards [hall, hne] with t ht h1 hm
  have h2 : ∀ i, ⟪z t, b i⟫ = 0 := fun i => ht i ⟨hm.1, lt_of_le_of_ne hm.2 h1⟩
  have h3 := b.sum_repr' (z t)
  rw [Finset.sum_eq_zero fun i _ => by rw [real_inner_comm, h2 i, zero_smul]] at h3
  exact h3.symm

/-- The classes of the periodic test functions. -/
def testSpace (V : Type) [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    [FiniteDimensional ℝ V] : Submodule ℝ (OrbitL2 V) where
  carrier := {z | ∃ (f : ℝ → V) (hf : IsPeriodicTest f), toL hf.1.continuous = z}
  zero_mem' := by
    refine ⟨fun _ => 0, ⟨contDiff_const, fun _ => rfl⟩, Lp.ext ?_⟩
    filter_upwards [coe_toL (V := V) (continuous_const (y := (0 : V))),
      Lp.coeFn_zero V 2 orbitMeasure] with t h1 h2
    rw [h1, h2]
    rfl
  add_mem' := by
    rintro a b ⟨f, hf, rfl⟩ ⟨g, hg, rfl⟩
    have hfg : IsPeriodicTest (fun t => f t + g t) :=
      ⟨hf.1.add hg.1, fun t => by simp only [hf.2 t, hg.2 t]⟩
    refine ⟨_, hfg, Lp.ext ?_⟩
    filter_upwards [coe_toL hfg.1.continuous, coe_toL hf.1.continuous, coe_toL hg.1.continuous,
      Lp.coeFn_add (toL hf.1.continuous) (toL hg.1.continuous)] with t h1 h2 h3 h4
    rw [h1, h4, Pi.add_apply, h2, h3]
  smul_mem' := by
    rintro c a ⟨f, hf, rfl⟩
    have hcf : IsPeriodicTest (fun t => c • f t) :=
      ⟨hf.1.const_smul c, fun t => by simp only [hf.2 t]⟩
    refine ⟨_, hcf, Lp.ext ?_⟩
    filter_upwards [coe_toL hcf.1.continuous, coe_toL hf.1.continuous,
      Lp.coeFn_smul c (toL hf.1.continuous)] with t h1 h2 h3
    rw [h1, h3, Pi.smul_apply, h2]

theorem testSpace_dense : Dense (testSpace V : Set (OrbitL2 V)) := by
  haveI : CompleteSpace V := FiniteDimensional.complete ℝ V
  rw [Submodule.dense_iff_topologicalClosure_eq_top, Submodule.topologicalClosure_eq_top_iff,
    Submodule.eq_bot_iff]
  intro z hz
  refine eq_zero_of_inner_test z fun f hf => ?_
  exact (Submodule.mem_orthogonal' _ _).mp hz _ ⟨f, hf, rfl⟩

theorem orbitDomainDense (V : Type) [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    [FiniteDimensional ℝ V] : OrbitDomainDense V := by
  refine (testSpace_dense (V := V)).mono ?_
  rintro z ⟨f, hf, rfl⟩
  exact ⟨_, isOrbitDerivative_test hf⟩

/-! ### Constants, means and primitives -/

/-- The constant classes. -/
def constL : V →ₗ[ℝ] OrbitL2 V where
  toFun m := toL (continuous_const (y := m))
  map_add' a b := by
    refine Lp.ext ?_
    filter_upwards [coe_toL (continuous_const (y := a + b) : Continuous fun _ : ℝ => a + b),
      coe_toL (continuous_const (y := a) : Continuous fun _ : ℝ => a),
      coe_toL (continuous_const (y := b) : Continuous fun _ : ℝ => b),
      Lp.coeFn_add (toL (continuous_const (y := a) : Continuous fun _ : ℝ => a))
        (toL (continuous_const (y := b) : Continuous fun _ : ℝ => b))] with t h1 h2 h3 h4
    rw [h1, h4, Pi.add_apply, h2, h3]
  map_smul' c a := by
    refine Lp.ext ?_
    filter_upwards [coe_toL (continuous_const (y := c • a) : Continuous fun _ : ℝ => c • a),
      coe_toL (continuous_const (y := a) : Continuous fun _ : ℝ => a),
      Lp.coeFn_smul c (toL (continuous_const (y := a) : Continuous fun _ : ℝ => a))]
      with t h1 h2 h3
    rw [h1, RingHom.id_apply, h3, Pi.smul_apply, h2]

theorem coe_constL (m : V) : (constL m : ℝ → V) =ᵐ[orbitMeasure] fun _ => m :=
  coe_toL (V := V) (f := fun _ => m) continuous_const

theorem inner_constL (z : OrbitL2 V) (m : V) :
    ⟪z, constL m⟫ = ⟪∫ t, z t ∂orbitMeasure, m⟫ := by
  haveI : CompleteSpace V := FiniteDimensional.complete ℝ V
  change ⟪z, toL (continuous_const (y := m))⟫ = _
  rw [inner_toL, real_inner_comm, ← integral_inner (integrable_orbit z) m]
  exact integral_congr_ae (Eventually.of_forall fun t => real_inner_comm _ _)

theorem integral_eq_sum (z : OrbitL2 V) :
    ∫ t, z t ∂orbitMeasure =
      ∑ i, ⟪z, constL (stdOrthonormalBasis ℝ V i)⟫ • stdOrthonormalBasis ℝ V i := by
  conv_lhs => rw [← (stdOrthonormalBasis ℝ V).sum_repr' (∫ t, z t ∂orbitMeasure)]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [inner_constL, real_inner_comm]

theorem isPeriodicTest_const (m : V) : IsPeriodicTest (fun _ : ℝ => m) :=
  ⟨contDiff_const, fun _ => rfl⟩

theorem isOrbitDerivative_const (m : V) : IsOrbitDerivative (constL m) 0 := by
  have h := isOrbitDerivative_test (isPeriodicTest_const m)
  have h0 : toL (continuous_deriv_test (isPeriodicTest_const m)) = (0 : OrbitL2 V) := by
    refine Lp.ext ?_
    filter_upwards [coe_toL (continuous_deriv_test (isPeriodicTest_const m)),
      Lp.coeFn_zero V 2 orbitMeasure] with t h1 h2
    rw [h1, h2, deriv_const]
    rfl
  rwa [h0] at h

theorem integral_eq_zero_of_isOrbitDerivative {u w : OrbitL2 V} (h : IsOrbitDerivative u w) :
    ∫ t, w t ∂orbitMeasure = 0 := by
  rw [integral_eq_sum]
  refine Finset.sum_eq_zero fun i _ => ?_
  have hc := isPeriodicTest_const (stdOrthonormalBasis ℝ V i)
  have h1 := (isOrbitDerivative_iff u w).mp h _ hc
  have h0 : toL (continuous_deriv_test hc) = (0 : OrbitL2 V) := by
    refine Lp.ext ?_
    filter_upwards [coe_toL (continuous_deriv_test hc), Lp.coeFn_zero V 2 orbitMeasure]
      with t h1 h2
    rw [h1, h2, deriv_const]
    rfl
  rw [h0, inner_zero_right, neg_zero] at h1
  change ⟪w, toL hc.1.continuous⟫ • stdOrthonormalBasis ℝ V i = 0
  rw [h1, zero_smul]

theorem hasDerivAt_primitive {g : ℝ → V} (hg : Continuous g) (t : ℝ) :
    HasDerivAt (fun t => ∫ s in (0 : ℝ)..t, g s) (g t) t := by
  haveI : CompleteSpace V := FiniteDimensional.complete ℝ V
  exact (hg.integral_hasStrictDerivAt 0 t).hasDerivAt

theorem deriv_primitive {g : ℝ → V} (hg : Continuous g) :
    deriv (fun t => ∫ s in (0 : ℝ)..t, g s) = g :=
  funext fun t => (hasDerivAt_primitive hg t).deriv

theorem isPeriodicTest_primitive {g : ℝ → V} (hg : IsPeriodicTest g)
    (h0 : ∫ t, g t ∂orbitMeasure = 0) :
    IsPeriodicTest (fun t => ∫ s in (0 : ℝ)..t, g s) := by
  have hc := hg.1.continuous
  refine ⟨contDiff_infty_iff_deriv.mpr
    ⟨fun t => (hasDerivAt_primitive hc t).differentiableAt, ?_⟩, fun t => ?_⟩
  · rw [deriv_primitive hc]
    exact hg.1
  · have h1 : ∫ s in t..t + 1, g s = 0 := by
      rw [hg.2.intervalIntegral_add_eq t 0, zero_add, ← integral_orbit]
      exact h0
    have h2 := intervalIntegral.integral_add_adjacent_intervals (μ := volume)
      (hc.intervalIntegrable 0 t) (hc.intervalIntegrable t (t + 1))
    rw [h1, add_zero] at h2
    exact h2.symm

theorem exists_test_tendsto (z : OrbitL2 V) :
    ∃ (f : ℕ → ℝ → V) (hf : ∀ n, IsPeriodicTest (f n)),
      Tendsto (fun n => toL (hf n).1.continuous) atTop (𝓝 z) := by
  obtain ⟨x, hx, hlim⟩ := mem_closure_iff_seq_limit.mp (testSpace_dense (V := V) z)
  choose f hf hfx using hx
  refine ⟨f, hf, ?_⟩
  simpa only [hfx] using hlim

theorem exists_meanZero_tendsto (w : OrbitL2 V) (hw : ∫ t, w t ∂orbitMeasure = 0) :
    ∃ (g : ℕ → ℝ → V) (hg : ∀ n, IsPeriodicTest (g n)),
      (∀ n, ∫ t, g n t ∂orbitMeasure = 0) ∧
        Tendsto (fun n => toL (hg n).1.continuous) atTop (𝓝 w) := by
  haveI : CompleteSpace V := FiniteDimensional.complete ℝ V
  obtain ⟨f, hf, hlim⟩ := exists_test_tendsto w
  set m : ℕ → V := fun n => ∫ t, toL (hf n).1.continuous t ∂orbitMeasure with hm
  have hmf : ∀ n, m n = ∫ t, f n t ∂orbitMeasure := fun n =>
    integral_congr_ae (coe_toL _)
  have hg : ∀ n, IsPeriodicTest (fun t => f n t - m n) := fun n =>
    ⟨(hf n).1.sub contDiff_const, fun t => by simp only [(hf n).2 t]⟩
  refine ⟨_, hg, fun n => ?_, ?_⟩
  · rw [integral_sub ((memL2_of_continuous (hf n).1.continuous).integrable one_le_two)
      (integrable_const _), integral_const, ← hmf]
    simp
  · have hm0 : Tendsto m atTop (𝓝 0) := by
      have h1 : Tendsto (fun n => ∑ i, ⟪toL (hf n).1.continuous,
            constL (stdOrthonormalBasis ℝ V i)⟫ • stdOrthonormalBasis ℝ V i) atTop
          (𝓝 (∑ i, ⟪w, constL (stdOrthonormalBasis ℝ V i)⟫ • stdOrthonormalBasis ℝ V i)) :=
        tendsto_finset_sum _ fun i _ => (hlim.inner tendsto_const_nhds).smul_const _
      rw [← integral_eq_sum w, hw] at h1
      exact h1.congr fun n => (integral_eq_sum _).symm
    have hc : Tendsto (fun n => constL (m n)) atTop (𝓝 (constL (0 : V))) :=
      ((LinearMap.continuous_of_finiteDimensional (constL (V := V))).tendsto 0).comp hm0
    rw [map_zero] at hc
    have h2 := hlim.sub hc
    rw [sub_zero] at h2
    refine h2.congr fun n => Lp.ext ?_
    filter_upwards [Lp.coeFn_sub (toL (hf n).1.continuous) (constL (m n)),
      coe_toL (hf n).1.continuous, coe_constL (m n), coe_toL (hg n).1.continuous]
      with t h1 h2 h3 h4
    rw [h1, Pi.sub_apply, h2, h3, h4]

theorem isOrbitDerivative_of_tendsto {u w : ℕ → OrbitL2 V} {u₀ w₀ : OrbitL2 V}
    (h : ∀ n, IsOrbitDerivative (u n) (w n)) (hu : Tendsto u atTop (𝓝 u₀))
    (hw : Tendsto w atTop (𝓝 w₀)) : IsOrbitDerivative u₀ w₀ := by
  intro φ dφ ht
  have a : Tendsto (fun n => orbitInner (w n) φ) atTop (𝓝 (orbitInner w₀ φ)) :=
    hw.inner tendsto_const_nhds
  have b : Tendsto (fun n => -orbitInner (u n) dφ) atTop (𝓝 (-orbitInner u₀ dφ)) :=
    (hu.inner tendsto_const_nhds).neg
  exact tendsto_nhds_unique a (b.congr fun n => (h n φ dφ ht).symm)

/-- The primitive of an `L²` class on the period. -/
def prim (w : OrbitL2 V) (t : ℝ) : V :=
  ∫ s in (0 : ℝ)..t, (Set.Ioc (0 : ℝ) 1).indicator (w : ℝ → V) s

theorem integrable_indicator_orbit (w : OrbitL2 V) :
    Integrable ((Set.Ioc (0 : ℝ) 1).indicator (w : ℝ → V)) volume :=
  (integrable_indicator_iff measurableSet_Ioc).mpr (integrable_orbit w)

theorem continuous_prim (w : OrbitL2 V) : Continuous (prim w) :=
  intervalIntegral.continuous_primitive
    (fun _ _ => (integrable_indicator_orbit w).intervalIntegrable) 0

theorem prim_zero (w : OrbitL2 V) : prim w 0 = 0 := by
  rw [prim, intervalIntegral.integral_same]

theorem prim_one (w : OrbitL2 V) : prim w 1 = ∫ t, w t ∂orbitMeasure := by
  rw [prim, intervalIntegral.integral_of_le zero_le_one,
    setIntegral_indicator measurableSet_Ioc, Set.inter_self]
  rfl

theorem integral_norm_le_norm (h : OrbitL2 V) : ∫ t, ‖h t‖ ∂orbitMeasure ≤ ‖h‖ := by
  rw [integral_norm_eq_lintegral_enorm (Lp.aestronglyMeasurable h),
    ← eLpNorm_one_eq_lintegral_enorm, Lp.norm_def]
  exact ENNReal.toReal_mono (Lp.eLpNorm_ne_top h)
    (eLpNorm_le_eLpNorm_of_exponent_le one_le_two (Lp.aestronglyMeasurable h))

theorem norm_toL_sub_prim_le {g : ℝ → V} (hg : Continuous g) (w : OrbitL2 V) :
    ‖toL (continuous_iff_continuousAt.mpr fun t => (hasDerivAt_primitive hg t).continuousAt) -
      toL (continuous_prim w)‖ ≤ ‖toL hg - w‖ := by
  set C := ‖toL hg - w‖ with hC
  have hG : Continuous fun t => ∫ s in (0 : ℝ)..t, g s :=
    continuous_iff_continuousAt.mpr fun t => (hasDerivAt_primitive hg t).continuousAt
  have hL1 : ∫ s, ‖g s - w s‖ ∂orbitMeasure ≤ C := by
    refine le_trans (le_of_eq (integral_congr_ae ?_)) (integral_norm_le_norm (toL hg - w))
    filter_upwards [Lp.coeFn_sub (toL hg) w, coe_toL hg] with t h1 h2
    rw [h1, Pi.sub_apply, h2]
  have hbound : ∀ t ∈ Set.Icc (0 : ℝ) 1, ‖(∫ s in (0 : ℝ)..t, g s) - prim w t‖ ≤ C := by
    intro t ht
    have hiw := integrable_indicator_orbit w
    rw [prim, ← intervalIntegral.integral_sub (hg.intervalIntegrable 0 t) hiw.intervalIntegrable,
      intervalIntegral.integral_of_le ht.1]
    have hsub : Set.Ioc (0 : ℝ) t ⊆ Set.Ioc 0 1 := Set.Ioc_subset_Ioc_right ht.2
    have e : ∫ s in Set.Ioc 0 t, (g s - (Set.Ioc (0 : ℝ) 1).indicator (w : ℝ → V) s) =
        ∫ s in Set.Ioc 0 t, (g s - w s) :=
      setIntegral_congr_fun measurableSet_Ioc fun s hs => by
        rw [Set.indicator_of_mem (hsub hs)]
    rw [e]
    refine (norm_integral_le_integral_norm _).trans (le_trans ?_ hL1)
    have hi : IntegrableOn (fun s => ‖g s - w s‖) (Set.Ioc (0 : ℝ) 1) volume :=
      (((memL2_of_continuous hg).integrable one_le_two).sub (integrable_orbit w)).norm
    exact setIntegral_mono_set hi (Eventually.of_forall fun s => norm_nonneg _)
      (Eventually.of_forall hsub)
  have h := Lp.norm_le_of_ae_bound (f := toL hG - toL (continuous_prim w)) (C := C)
    (norm_nonneg _) (by
      filter_upwards [Lp.coeFn_sub (toL hG) (toL (continuous_prim w)), coe_toL hG,
        coe_toL (continuous_prim w),
        ae_restrict_mem (μ := volume) (measurableSet_Ioc (a := (0 : ℝ)) (b := 1))] with t a b c d
      rw [a, Pi.sub_apply, b, c]
      exact hbound t (Set.Ioc_subset_Icc_self d))
  simpa [measureUnivNNReal] using h

theorem isOrbitDerivative_prim (w : OrbitL2 V) (hw : ∫ t, w t ∂orbitMeasure = 0) :
    IsOrbitDerivative (toL (continuous_prim w)) w := by
  obtain ⟨g, hg, h0, hlim⟩ := exists_meanZero_tendsto w hw
  have hF : ∀ n, IsPeriodicTest (fun t => ∫ s in (0 : ℝ)..t, g n s) := fun n =>
    isPeriodicTest_primitive (hg n) (h0 n)
  refine isOrbitDerivative_of_tendsto (fun n => isOrbitDerivative_test (hF n)) ?_ ?_
  · refine tendsto_iff_norm_sub_tendsto_zero.mpr ?_
    refine squeeze_zero (fun _ => norm_nonneg _)
      (fun n => norm_toL_sub_prim_le (hg n).1.continuous w) ?_
    exact tendsto_iff_norm_sub_tendsto_zero.mp hlim
  · refine hlim.congr fun n => Lp.ext ?_
    filter_upwards [coe_toL (hg n).1.continuous, coe_toL (continuous_deriv_test (hF n))]
      with t h1 h2
    rw [h1, h2, deriv_primitive (hg n).1.continuous]

/-! ### Structure of the weak derivative -/

theorem isOrbitDerivative_add {u v a b : OrbitL2 V} (h : IsOrbitDerivative u a)
    (k : IsOrbitDerivative v b) : IsOrbitDerivative (u + v) (a + b) := by
  refine (isOrbitDerivative_iff _ _).mpr fun g hg => ?_
  rw [inner_add_left, inner_add_left, (isOrbitDerivative_iff _ _).mp h g hg,
    (isOrbitDerivative_iff _ _).mp k g hg, neg_add]

theorem isOrbitDerivative_smul (c : ℝ) {u a : OrbitL2 V} (h : IsOrbitDerivative u a) :
    IsOrbitDerivative (c • u) (c • a) := by
  refine (isOrbitDerivative_iff _ _).mpr fun g hg => ?_
  rw [real_inner_smul_left, real_inner_smul_left, (isOrbitDerivative_iff _ _).mp h g hg, mul_neg]

theorem isOrbitDerivative_unique {u a b : OrbitL2 V} (h : IsOrbitDerivative u a)
    (k : IsOrbitDerivative u b) : a = b := by
  refine sub_eq_zero.mp (eq_zero_of_inner_test _ fun f hf => ?_)
  rw [inner_sub_left, (isOrbitDerivative_iff _ _).mp h f hf,
    (isOrbitDerivative_iff _ _).mp k f hf, sub_self]

theorem ae_const_of_isOrbitDerivative_zero {z : OrbitL2 V} (h : IsOrbitDerivative z 0) :
    ∃ c : V, (z : ℝ → V) =ᵐ[orbitMeasure] fun _ => c := by
  haveI : CompleteSpace V := FiniteDimensional.complete ℝ V
  refine ⟨∫ t, z t ∂orbitMeasure, ?_⟩
  set c := ∫ t, z t ∂orbitMeasure with hc
  have hz : z - constL c = 0 := by
    refine eq_zero_of_inner_test _ fun f hf => ?_
    set m := ∫ t, f t ∂orbitMeasure with hm
    have hg : IsPeriodicTest (fun t => f t - m) :=
      ⟨hf.1.sub contDiff_const, fun t => by simp only [hf.2 t]⟩
    have hg0 : ∫ t, (f t - m) ∂orbitMeasure = 0 := by
      rw [integral_sub ((memL2_of_continuous hf.1.continuous).integrable one_le_two)
        (integrable_const _), integral_const, ← hm]
      simp
    have hF := isPeriodicTest_primitive hg hg0
    have h1 := (isOrbitDerivative_iff _ _).mp h _ hF
    rw [inner_zero_left, eq_comm, neg_eq_zero] at h1
    have h2 : toL (continuous_deriv_test hF) = toL hg.1.continuous := by
      refine Lp.ext ?_
      filter_upwards [coe_toL (continuous_deriv_test hF), coe_toL hg.1.continuous] with t a b
      rw [a, b, deriv_primitive hg.1.continuous]
    rw [h2] at h1
    have hsplit : toL hf.1.continuous = toL hg.1.continuous + constL m := by
      refine Lp.ext ?_
      filter_upwards [coe_toL hf.1.continuous, coe_toL hg.1.continuous, coe_constL m,
        Lp.coeFn_add (toL hg.1.continuous) (constL m)] with t a b d e
      rw [a, e, Pi.add_apply, b, d, sub_add_cancel]
    have h3 : ⟪constL c, toL hg.1.continuous⟫ = 0 := by
      rw [real_inner_comm]
      change ⟪toL hg.1.continuous, constL c⟫ = 0
      rw [inner_constL, show (∫ t, toL hg.1.continuous t ∂orbitMeasure) = 0 from
        (integral_congr_ae (coe_toL _)).trans hg0, inner_zero_left]
    have h4 : ⟪z - constL c, constL m⟫ = 0 := by
      rw [inner_sub_left, inner_constL, inner_constL,
        show (∫ t, constL c t ∂orbitMeasure) = c from
          (integral_congr_ae (coe_constL c)).trans (by simp), ← hc, sub_self]
    rw [hsplit, inner_add_right, h4, add_zero, inner_sub_left, h1, h3, sub_self]
  rw [sub_eq_zero] at hz
  rw [hz]
  exact coe_constL c

theorem exists_const_add_prim {u w : OrbitL2 V} (h : IsOrbitDerivative u w) :
    ∃ c : V, ∀ᵐ t ∂orbitMeasure, u t = c + prim w t := by
  have h0 := integral_eq_zero_of_isOrbitDerivative h
  have h1 := isOrbitDerivative_prim w h0
  have h2 : IsOrbitDerivative (u - toL (continuous_prim w)) 0 := by
    have := isOrbitDerivative_add h (isOrbitDerivative_smul (-1) h1)
    simpa only [neg_one_smul, ← sub_eq_add_neg, sub_self] using this
  obtain ⟨c, hc⟩ := ae_const_of_isOrbitDerivative_zero h2
  refine ⟨c, ?_⟩
  filter_upwards [hc, Lp.coeFn_sub u (toL (continuous_prim w)), coe_toL (continuous_prim w)]
    with t a b d
  rw [b, Pi.sub_apply, d, sub_eq_iff_eq_add] at a
  exact a

/-- Integration by parts for two weakly differentiable classes. -/
theorem inner_derivative_left {u v a b : OrbitL2 V} (h : IsOrbitDerivative u a)
    (k : IsOrbitDerivative v b) : ⟪a, v⟫ = -⟪u, b⟫ := by
  obtain ⟨c, hc⟩ := exists_const_add_prim k
  have hb := integral_eq_zero_of_isOrbitDerivative k
  obtain ⟨g, hg, h0, hlim⟩ := exists_meanZero_tendsto b hb
  have hF : ∀ n, IsPeriodicTest (fun t => c + ∫ s in (0 : ℝ)..t, g n s) := fun n => by
    have := isPeriodicTest_primitive (hg n) (h0 n)
    exact ⟨contDiff_const.add this.1, fun t => by
      have h2 := this.2 t
      simp only at h2 ⊢
      rw [h2]⟩
  have heq : ∀ n, ⟪a, toL (hF n).1.continuous⟫ = -⟪u, toL (hg n).1.continuous⟫ := fun n => by
    rw [(isOrbitDerivative_iff _ _).mp h _ (hF n)]
    congr 2
    refine Lp.ext ?_
    filter_upwards [coe_toL (continuous_deriv_test (hF n)), coe_toL (hg n).1.continuous]
      with t p q
    rw [p, q, deriv_const_add, deriv_primitive (hg n).1.continuous]
  have hv : Tendsto (fun n => toL (hF n).1.continuous) atTop (𝓝 v) := by
    have hv' : v = constL c + toL (continuous_prim b) := by
      refine Lp.ext ?_
      filter_upwards [hc, coe_constL c, coe_toL (continuous_prim b),
        Lp.coeFn_add (constL c) (toL (continuous_prim b))] with t p q r s
      rw [p, s, Pi.add_apply, q, r]
    have hP : Tendsto (fun n => toL (continuous_iff_continuousAt.mpr fun t =>
          (hasDerivAt_primitive (hg n).1.continuous t).continuousAt)) atTop
        (𝓝 (toL (continuous_prim b))) := by
      refine tendsto_iff_norm_sub_tendsto_zero.mpr ?_
      refine squeeze_zero (fun _ => norm_nonneg _)
        (fun n => norm_toL_sub_prim_le (hg n).1.continuous b) ?_
      exact tendsto_iff_norm_sub_tendsto_zero.mp hlim
    rw [hv']
    refine (tendsto_const_nhds.add hP).congr fun n => Lp.ext ?_
    have hPc : Continuous fun t => ∫ s in (0 : ℝ)..t, g n s :=
      continuous_iff_continuousAt.mpr fun t =>
        (hasDerivAt_primitive (hg n).1.continuous t).continuousAt
    filter_upwards [Lp.coeFn_add (constL c) (toL hPc), coe_constL c, coe_toL hPc,
      coe_toL (hF n).1.continuous] with t p q r s
    rw [p, Pi.add_apply, q, r, s]
  have l1 : Tendsto (fun n => ⟪a, toL (hF n).1.continuous⟫) atTop (𝓝 ⟪a, v⟫) :=
    tendsto_const_nhds.inner hv
  have l2 : Tendsto (fun n => -⟪u, toL (hg n).1.continuous⟫) atTop (𝓝 (-⟪u, b⟫)) :=
    (tendsto_const_nhds.inner hlim).neg
  exact tendsto_nhds_unique l1 (l2.congr fun n => (heq n).symm)

/-! ### The angular operator -/

/-- The weak derivative on its domain. -/
def der (u : ↥(orbitH1 V)) : OrbitL2 V := Classical.choose u.2

theorem der_spec (u : ↥(orbitH1 V)) : IsOrbitDerivative u.val (der u) :=
  Classical.choose_spec u.2

def derLin : ↥(orbitH1 V) →ₗ[ℝ] OrbitL2 V where
  toFun := der
  map_add' u v := isOrbitDerivative_unique (der_spec (u + v))
    (isOrbitDerivative_add (der_spec u) (der_spec v))
  map_smul' c u := isOrbitDerivative_unique (der_spec (c • u))
    (isOrbitDerivative_smul c (der_spec u))

/-- `J` acting on `L²`. -/
def JL (J : V →ₗ[ℝ] V) : OrbitL2 V →L[ℝ] OrbitL2 V :=
  (LinearMap.toContinuousLinearMap J).compLpL 2 orbitMeasure

theorem coe_JL (J : V →ₗ[ℝ] V) (z : OrbitL2 V) :
    (JL J z : ℝ → V) =ᵐ[orbitMeasure] fun t => J (z t) :=
  (LinearMap.toContinuousLinearMap J).coeFn_compLp z

/-- `(2π)⁻¹ J d/dt`. -/
def angOp (J : V →ₗ[ℝ] V) : OrbitOperator V :=
  (2 * Real.pi)⁻¹ • ((JL J).toLinearMap ∘ₗ derLin)

theorem angOp_apply (J : V →ₗ[ℝ] V) (u : ↥(orbitH1 V)) :
    angOp J u = (2 * Real.pi)⁻¹ • JL J (der u) := rfl

theorem coe_angOp (J : V →ₗ[ℝ] V) (u : ↥(orbitH1 V)) :
    ∀ᵐ t ∂orbitMeasure, angOp J u t = (2 * Real.pi)⁻¹ • J (der u t) := by
  rw [angOp_apply]
  filter_upwards [Lp.coeFn_smul (2 * Real.pi)⁻¹ (JL J (der u)), coe_JL J (der u)] with t a b
  rw [a, Pi.smul_apply, b]

theorem isAngularOperator_angOp (J : V →ₗ[ℝ] V) : IsAngularOperator J (angOp J) := by
  intro u z
  constructor
  · rintro rfl
    exact ⟨der u, der_spec u, coe_angOp J u⟩
  · rintro ⟨w, hw, hz⟩
    obtain rfl := isOrbitDerivative_unique (der_spec u) hw
    refine Lp.ext ?_
    filter_upwards [coe_angOp J u, hz] with t a b
    rw [a, b]

/-- The Fourier mode `cos(2πnt) v + sin(2πnt) J v`. -/
def mode (J : V →ₗ[ℝ] V) (n : ℤ) (v : V) (t : ℝ) : V :=
  Real.cos (2 * Real.pi * n * t) • v + Real.sin (2 * Real.pi * n * t) • J v

theorem isPeriodicTest_mode (J : V →ₗ[ℝ] V) (n : ℤ) (v : V) : IsPeriodicTest (mode J n v) := by
  have hl : ContDiff ℝ ∞ fun t : ℝ => 2 * Real.pi * n * t := contDiff_const.mul contDiff_id
  refine ⟨((Real.contDiff_cos.comp hl).smul contDiff_const).add
    ((Real.contDiff_sin.comp hl).smul contDiff_const), fun t => ?_⟩
  have e : 2 * Real.pi * n * (t + 1) = 2 * Real.pi * n * t + n * (2 * Real.pi) := by ring
  simp only [mode, e, Real.cos_add_int_mul_two_pi, Real.sin_add_int_mul_two_pi]

theorem deriv_mode (J : V →ₗ[ℝ] V) (n : ℤ) (v : V) (t : ℝ) :
    deriv (mode J n v) t =
      (-Real.sin (2 * Real.pi * n * t) * (2 * Real.pi * n)) • v +
        (Real.cos (2 * Real.pi * n * t) * (2 * Real.pi * n)) • J v := by
  have hl : HasDerivAt (fun t : ℝ => 2 * Real.pi * n * t) (2 * Real.pi * n) t := by
    simpa using (hasDerivAt_id t).const_mul (2 * Real.pi * n)
  exact (((Real.hasDerivAt_cos _).comp t hl).smul_const v |>.add
    (((Real.hasDerivAt_sin _).comp t hl).smul_const (J v))).deriv

theorem mode_mem_spectrum [Nontrivial V] {J : V →ₗ[ℝ] V} (hJ : ∀ v, J (J v) = -v) (n : ℤ) :
    (n : ℝ) ∈ endEigenvalues (orbitH1 V) (angOp J) := by
  obtain ⟨v, hv⟩ := exists_ne (0 : V)
  have hm := isPeriodicTest_mode J (-n) v
  refine ⟨⟨toL hm.1.continuous, _, isOrbitDerivative_test hm⟩, ?_, ?_⟩
  · intro h
    refine hv ?_
    have h1 : mode J (-n) v =ᵐ[volume.restrict (Set.Ioo (0 : ℝ) 1)] fun _ => (0 : V) := by
      have h2 : mode J (-n) v =ᵐ[orbitMeasure] fun _ => (0 : V) := by
        have h3 : toL hm.1.continuous = (0 : OrbitL2 V) := h
        filter_upwards [coe_toL hm.1.continuous, Lp.coeFn_zero V 2 orbitMeasure] with t a b
        rw [← a, h3, b]
        rfl
      exact ae_restrict_of_ae_restrict_of_subset Set.Ioo_subset_Ioc_self h2
    have h4 := Measure.eqOn_open_of_ae_eq h1 isOpen_Ioo hm.1.continuous.continuousOn
      continuousOn_const
    have h5 := h4.closure hm.1.continuous continuous_const
    rw [closure_Ioo (zero_ne_one' ℝ)] at h5
    have h6 := h5 (Set.left_mem_Icc.mpr zero_le_one)
    simpa [mode] using h6
  · set u : ↥(orbitH1 V) := ⟨toL hm.1.continuous, _, isOrbitDerivative_test hm⟩ with hu
    have hd : der u = toL (continuous_deriv_test hm) :=
      isOrbitDerivative_unique (der_spec u) (isOrbitDerivative_test hm)
    refine Lp.ext ?_
    filter_upwards [coe_angOp J u, Lp.coeFn_smul (n : ℝ) u.val, coe_toL hm.1.continuous,
      coe_toL (continuous_deriv_test hm)] with t a b c d
    have huv : (u.val : ℝ → V) t = mode J (-n) v t := c
    rw [a, b, Pi.smul_apply, huv, hd, d, deriv_mode]
    have hp : (2 * Real.pi) ≠ 0 := by positivity
    simp only [mode, map_add, _root_.map_smul, hJ, Int.cast_neg, smul_add, smul_smul, smul_neg]
    set θ := 2 * Real.pi * -(n : ℝ) * t
    have e1 : (2 * Real.pi)⁻¹ * (-Real.sin θ * (2 * Real.pi * -(n : ℝ))) = n * Real.sin θ := by
      field_simp
      ring
    have e2 : (2 * Real.pi)⁻¹ * (Real.cos θ * (2 * Real.pi * -(n : ℝ))) = -(n * Real.cos θ) := by
      field_simp
      ring
    rw [e1, e2, neg_smul, neg_neg, add_comm]

theorem spectrum_subset {J : V →ₗ[ℝ] V} (hJ : ∀ v, J (J v) = -v) {a : ℝ}
    (ha : a ∈ endEigenvalues (orbitH1 V) (angOp J)) : a ∈ Set.range (fun n : ℤ => (n : ℝ)) := by
  haveI : CompleteSpace V := FiniteDimensional.complete ℝ V
  obtain ⟨u, hu, he⟩ := ha
  set w := der u with hw
  set θ : ℝ := -(2 * Real.pi * a) with hθ
  set Jc := LinearMap.toContinuousLinearMap J with hJc
  have hJc' : ∀ v, Jc v = J v := fun _ => rfl
  obtain ⟨c, hc⟩ := exists_const_add_prim (der_spec u)
  have hp : (2 * Real.pi) ≠ 0 := by positivity
  have hwu : ∀ᵐ t ∂orbitMeasure, w t = θ • J (c + prim w t) := by
    filter_upwards [coe_angOp J u, Lp.coeFn_smul a u.val, hc] with t p q r
    rw [he, q, Pi.smul_apply, r] at p
    have h1 := congrArg (fun z => (2 * Real.pi) • J z) p
    simp only [_root_.map_smul, hJ, smul_neg, smul_smul] at h1
    rw [mul_inv_cancel₀ hp, one_smul] at h1
    rw [hθ, neg_smul, h1, neg_neg]
  set K : ℝ → V := fun t => θ • Jc (c + prim w t) with hK
  have hKc : Continuous K :=
    (Jc.continuous.comp (continuous_const.add (continuous_prim w))).const_smul θ
  set F : ℝ → V := fun t => c + ∫ s in (0 : ℝ)..t, K s with hF
  have hFU : ∀ t ∈ Set.Icc (0 : ℝ) 1, F t = c + prim w t := by
    intro t ht
    have h1 : ∀ᵐ s ∂(volume : Measure ℝ), s ∈ Set.Ioc (0 : ℝ) 1 → w s = K s :=
      (ae_restrict_iff' measurableSet_Ioc).mp hwu
    simp only [hF]
    rw [prim]
    congr 1
    refine intervalIntegral.integral_congr_ae ?_
    filter_upwards [h1] with s hs hst
    rw [Set.uIoc_of_le ht.1] at hst
    have hs1 : s ∈ Set.Ioc (0 : ℝ) 1 := Set.Ioc_subset_Ioc_right ht.2 hst
    rw [Set.indicator_of_mem hs1, hs hs1]
  have hF' : ∀ t ∈ Set.Icc (0 : ℝ) 1, HasDerivAt F (θ • Jc (F t)) t := by
    intro t ht
    have h1 := (hasDerivAt_primitive hKc t).const_add c
    rw [hFU t ht]
    exact h1
  set G : ℝ → V := fun t => Real.cos (θ * t) • F t - Real.sin (θ * t) • Jc (F t) with hG
  have hG' : ∀ t ∈ Set.Icc (0 : ℝ) 1, HasDerivAt G 0 t := by
    intro t ht
    have hl : HasDerivAt (fun t : ℝ => θ * t) θ t := by
      simpa using (hasDerivAt_id t).const_mul θ
    have h1 := ((Real.hasDerivAt_cos _).comp t hl).smul (hF' t ht)
    have h2 := ((Real.hasDerivAt_sin _).comp t hl).smul (Jc.hasFDerivAt.comp_hasDerivAt t (hF' t ht))
    have h3 := h1.sub h2
    have e : Jc (θ • Jc (F t)) = -(θ • F t) := by
      rw [_root_.map_smul, hJc', hJc', hJ, smul_neg]
    refine h3.congr_deriv ?_
    simp only [Function.comp_apply, e]
    module
  have hGc : ∀ t ∈ Set.Icc (0 : ℝ) 1, G t = G 0 := by
    intro t ht
    have h1 := intervalIntegral.integral_eq_sub_of_hasDerivAt (a := (0 : ℝ)) (b := t)
      (f := G) (f' := fun _ => (0 : V)) (fun s hs => by
        rw [Set.uIcc_of_le ht.1] at hs
        exact hG' s ⟨hs.1, hs.2.trans ht.2⟩) intervalIntegrable_const
    rw [intervalIntegral.integral_zero] at h1
    exact sub_eq_zero.mp h1.symm
  have hF0 : F 0 = c := by simp [hF]
  have hF1 : F 1 = c := by
    rw [hFU 1 (Set.right_mem_Icc.mpr zero_le_one), prim_one,
      integral_eq_zero_of_isOrbitDerivative (der_spec u), add_zero]
  have hG0 : G 0 = c := by simp [hG, hF0]
  have hinv : ∀ t, F t = Real.cos (θ * t) • G t + Real.sin (θ * t) • Jc (G t) := by
    intro t
    have e : Jc (G t) = Real.cos (θ * t) • Jc (F t) + Real.sin (θ * t) • F t := by
      simp only [hG, map_sub, _root_.map_smul]
      rw [hJc' (Jc (F t)), hJc' (F t), hJ, smul_neg, sub_neg_eq_add]
    rw [e]
    simp only [hG]
    have h1 := Real.sin_sq_add_cos_sq (θ * t)
    calc F t = (Real.sin (θ * t) ^ 2 + Real.cos (θ * t) ^ 2) • F t := by rw [h1, one_smul]
      _ = _ := by module
  have hc0 : c ≠ 0 := by
    intro h0
    refine hu (Lp.ext ?_)
    filter_upwards [hc, Lp.coeFn_zero V 2 orbitMeasure,
      ae_restrict_mem (μ := volume) (measurableSet_Ioc (a := (0 : ℝ)) (b := 1))] with t p q r
    have hr : t ∈ Set.Icc (0 : ℝ) 1 := Set.Ioc_subset_Icc_self r
    rw [p, q, ← hFU t hr, hinv t, hGc t hr, hG0, h0]
    simp
  have h1 : Real.cos θ • c - Real.sin θ • J c = c := by
    have := hGc 1 (Set.right_mem_Icc.mpr zero_le_one)
    rw [hG0] at this
    simpa [hG, hF1, hJc'] using this
  have h2 : (Real.cos θ - 1) • c - Real.sin θ • J c = 0 := by
    rw [sub_smul, one_smul, sub_right_comm, h1, sub_self]
  have h3 : (Real.cos θ - 1) • J c + Real.sin θ • c = 0 := by
    have := congrArg J h2
    rwa [map_sub, _root_.map_smul, _root_.map_smul, hJ, smul_neg, sub_neg_eq_add, map_zero] at this
  have h4 : ((Real.cos θ - 1) ^ 2 + Real.sin θ ^ 2) • c = 0 := by
    have e : ((Real.cos θ - 1) ^ 2 + Real.sin θ ^ 2) • c =
        (Real.cos θ - 1) • ((Real.cos θ - 1) • c - Real.sin θ • J c) +
          Real.sin θ • ((Real.cos θ - 1) • J c + Real.sin θ • c) := by module
    rw [e, h2, h3, smul_zero, smul_zero, add_zero]
  have h5 : Real.cos θ = 1 := by
    have h6 := (smul_eq_zero.mp h4).resolve_right hc0
    have h7 : (Real.cos θ - 1) ^ 2 = 0 := by
      nlinarith [sq_nonneg (Real.cos θ - 1), sq_nonneg (Real.sin θ)]
    exact sub_eq_zero.mp (pow_eq_zero_iff two_ne_zero |>.mp h7)
  obtain ⟨k, hk⟩ := (Real.cos_eq_one_iff θ).mp h5
  refine ⟨-k, ?_⟩
  have h8 : (-(k : ℝ)) * (2 * Real.pi) = a * (2 * Real.pi) := by
    rw [neg_mul, hk, hθ]
    ring
  have h9 := mul_right_cancel₀ hp h8
  simpa using h9

theorem angOp_eq_zero_iff {J : V →ₗ[ℝ] V} (hJ : ∀ v, J (J v) = -v) (u : ↥(orbitH1 V)) :
    angOp J u = 0 ↔ ∃ c : V, ∀ᵐ t ∂orbitMeasure, u.val t = c := by
  constructor
  · intro h
    have h0 : der u = 0 := by
      refine Lp.ext ?_
      have hp : (2 * Real.pi)⁻¹ ≠ 0 := inv_ne_zero (by positivity)
      filter_upwards [coe_angOp J u, Lp.coeFn_zero V 2 orbitMeasure] with t a b
      rw [h, b, Pi.zero_apply, eq_comm, smul_eq_zero] at a
      have h1 := congrArg J (a.resolve_left hp)
      rw [hJ, map_zero, neg_eq_zero] at h1
      rw [h1, b]
      rfl
    exact ae_const_of_isOrbitDerivative_zero (h0 ▸ der_spec u)
  · rintro ⟨c, hc⟩
    have e : u.val = constL c := by
      refine Lp.ext ?_
      filter_upwards [hc, coe_constL c] with t a b
      rw [a, b]
    have h0 : der u = 0 :=
      isOrbitDerivative_unique (der_spec u) (by rw [e]; exact isOrbitDerivative_const c)
    rw [angOp_apply, h0, map_zero, smul_zero]

theorem orbitSelfAdjoint_angOp {J : V →ₗ[ℝ] V} (hJ : ∀ v, J (J v) = -v)
    (ho : ∀ v w, ⟪J v, J w⟫ = ⟪v, w⟫) : OrbitSelfAdjoint (angOp J) := by
  have hskew : ∀ a b : V, ⟪J a, b⟫ = -⟪a, J b⟫ := fun a b => by
    rw [← ho (J a) b, hJ, inner_neg_left]
  have hskewL : ∀ x y : OrbitL2 V, ⟪JL J x, y⟫ = -⟪x, JL J y⟫ := fun x y => by
    rw [L2.inner_def, L2.inner_def, ← integral_neg]
    refine integral_congr_ae ?_
    filter_upwards [coe_JL J x, coe_JL J y] with t a b
    rw [a, b, hskew]
  have hJJ : ∀ x : OrbitL2 V, JL J (JL J x) = -x := fun x => by
    refine Lp.ext ?_
    filter_upwards [coe_JL J (JL J x), coe_JL J x, Lp.coeFn_neg x] with t a b c
    rw [a, b, c, hJ]
    rfl
  have hder : ∀ u a : OrbitL2 V, IsOrbitDerivative u a → IsOrbitDerivative (JL J u) (JL J a) := by
    intro u a h
    refine (isOrbitDerivative_iff _ _).mpr fun g hg => ?_
    have hJg : IsPeriodicTest (fun t => J (g t)) :=
      ⟨(LinearMap.toContinuousLinearMap J).contDiff.comp hg.1, fun t => by simp only [hg.2 t]⟩
    have e1 : JL J (toL hg.1.continuous) = toL hJg.1.continuous := by
      refine Lp.ext ?_
      filter_upwards [coe_JL J (toL hg.1.continuous), coe_toL hg.1.continuous,
        coe_toL hJg.1.continuous] with t p q r
      rw [p, q, r]
    have e2 : JL J (toL (continuous_deriv_test hg)) = toL (continuous_deriv_test hJg) := by
      refine Lp.ext ?_
      filter_upwards [coe_JL J (toL (continuous_deriv_test hg)),
        coe_toL (continuous_deriv_test hg), coe_toL (continuous_deriv_test hJg)] with t p q r
      rw [p, q, r]
      have hd := ((LinearMap.toContinuousLinearMap J).hasFDerivAt.comp_hasDerivAt t
        (hg.1.differentiable one_le_smooth t).hasDerivAt).deriv
      exact hd.symm
    rw [hskewL, e1, (isOrbitDerivative_iff _ _).mp h _ hJg, ← e2, hskewL, neg_neg]
  refine ⟨orbitDomainDense V, fun y z => ?_⟩
  have hp : (2 * Real.pi) ≠ 0 := by positivity
  constructor
  · intro h
    have h1 : IsOrbitDerivative (JL J y) ((2 * Real.pi) • z) := by
      refine (isOrbitDerivative_iff _ _).mpr fun g hg => ?_
      have h2 := (h ⟨toL hg.1.continuous, _, isOrbitDerivative_test hg⟩ :)
      have hd : der ⟨toL hg.1.continuous, _, isOrbitDerivative_test hg⟩ =
          toL (continuous_deriv_test hg) :=
        isOrbitDerivative_unique (der_spec _) (isOrbitDerivative_test hg)
      unfold orbitInner at h2
      have h4 : ⟪angOp J ⟨toL hg.1.continuous, _, isOrbitDerivative_test hg⟩, y⟫ =
          ⟪toL hg.1.continuous, z⟫ := h2
      rw [angOp_apply, hd, real_inner_smul_left, hskewL] at h4
      rw [real_inner_smul_left, real_inner_comm _ z, ← h4, real_inner_comm (JL J y),
        mul_inv_cancel_left₀ hp]
    have h3 := hder _ _ h1
    rw [hJJ] at h3
    have h4 : IsOrbitDerivative y (-(JL J ((2 * Real.pi) • z))) := by
      have := isOrbitDerivative_smul (-1) h3
      simpa only [neg_one_smul, neg_neg] using this
    refine ⟨⟨_, h4⟩, ?_⟩
    have hd : der ⟨y, _, h4⟩ = -(JL J ((2 * Real.pi) • z)) :=
      isOrbitDerivative_unique (der_spec _) h4
    rw [angOp_apply, hd, map_neg, hJJ, neg_neg, smul_smul, inv_mul_cancel₀ hp, one_smul]
  · rintro ⟨hy, rfl⟩ u
    unfold orbitInner
    rw [angOp_apply, angOp_apply, real_inner_smul_left, real_inner_smul_right, hskewL,
      inner_derivative_left (der_spec u) (hder _ _ (der_spec ⟨y, hy⟩)), neg_neg]

theorem angularModes {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    [FiniteDimensional ℝ V] [Nontrivial V] (J : V →ₗ[ℝ] V) : AngularModes J := by
  intro hJ
  refine ⟨angOp J, isAngularOperator_angOp J, ?_, angOp_eq_zero_iff hJ,
    orbitSelfAdjoint_angOp hJ⟩
  ext a
  constructor
  · exact spectrum_subset hJ
  · rintro ⟨n, rfl⟩
    exact mode_mem_spectrum hJ n

end ImplicitAtlas.Impl.Full.XP.TerminalAnalysis.RecoveredFredholm.Asymptotic.Angular
