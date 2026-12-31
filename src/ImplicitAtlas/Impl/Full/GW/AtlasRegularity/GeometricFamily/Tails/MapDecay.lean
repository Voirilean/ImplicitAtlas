import ImplicitAtlas.Impl.Full.GW.AtlasRegularity.GeometricFamily.Tails.Collar
import ImplicitAtlas.Impl.Full.GW.AtlasRegularity.GeometricFamily.Tails.Decay
import ImplicitAtlas.Impl.Full.GW.AtlasRegularity.GeometricFamily.Tails.Compose

/-!
# Uniform decay of the maps on the necks

For a sequence of moduli points converging to the centre, the chart representation of the maps on
the near half of a neck converges exponentially, with all derivatives, to a constant: the value at
the node if the neck is closed, the mean over the middle circle if it is open.
-/

noncomputable section

open Set Filter Metric Bundle MeasureTheory
open scoped Topology Manifold ContDiff
open ImplicitAtlas.Full ImplicitAtlas.Full.DM ImplicitAtlas.Full.GW ImplicitAtlas.Full.GW.Vertical
open ImplicitAtlas.Full.AN ImplicitAtlas.Full.EL ImplicitAtlas.Full.GW.AtlasFamily
open ImplicitAtlas.Impl.Full.GW.AtlasRegularity.SliceComparison.Comp.Bwd.Empty.FibreChart
open ImplicitAtlas.Impl.Full.GW.AtlasRegularity.SliceComparison.Comp.Bwd.Empty.ChartPDE

namespace ImplicitAtlas.Impl.Full.GW.AtlasRegularity.GeometricFamily.Tails

local instance mapDecayManifold (I : Context) : IsManifold 𝓘(ℝ, I.V) ∞ I.X := I.J.ac.manifold

local instance mapDecayFinite (I : Context) : FiniteDimensional ℝ I.V := I.J.ac.finite

theorem planeDir_zero_one (y : PlaneCoord) : (y + planeDir 0) 1 = y 1 := by
  simp [planeDir, EuclideanSpace.single_apply]

theorem planeDir_zero_zero (y : PlaneCoord) : (y + planeDir 0) 0 = y 0 + 1 := by
  simp [planeDir, EuclideanSpace.single_apply]

theorem disc_periodic (y : PlaneCoord) : disc (y + planeDir 0) = disc y := by
  rw [disc_eq, disc_eq, planeDir_zero_one, planeDir_zero_zero, mul_add, mul_one,
    Real.cos_add_two_pi, Real.sin_add_two_pi]

theorem box_periodic (a : ℂ) (b : Bool) (y : PlaneCoord) :
    box a b (y + planeDir 0) = box a b y := by
  simp only [box, disc_periodic]

theorem circle_point (t s : ℝ) : (!₂[t, s] : PlaneCoord) = t • planeDir 0 + s • planeDir 1 := by
  ext i
  fin_cases i <;> simp [planeDir, EuclideanSpace.single_apply]

theorem continuous_circle (s : ℝ) : Continuous fun t : ℝ => (!₂[t, s] : PlaneCoord) := by
  have h : (fun t : ℝ => (!₂[t, s] : PlaneCoord)) =
      fun t : ℝ => t • planeDir 0 + s • planeDir 1 := funext fun t => circle_point t s
  rw [h]
  exact (continuous_id.smul continuous_const).add continuous_const

theorem neBot_height : (comap (fun y : PlaneCoord => y 1) atTop).NeBot :=
  atTop_neBot.comap_of_surj fun s => ⟨!₂[0, s], rfl⟩

theorem norm_mean_sub_le {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [CompleteSpace V]
    {f : ℝ → V} {c : V} {C : ℝ} (hf : Continuous f) (h : ∀ t, ‖f t - c‖ ≤ C) :
    ‖(∫ t in Ioc (0:ℝ) 1, f t) - c‖ ≤ C := by
  rw [← intervalIntegral.integral_of_le zero_le_one]
  have e : (∫ t in (0:ℝ)..1, f t) - c = ∫ t in (0:ℝ)..1, (f t - c) := by
    rw [intervalIntegral.integral_sub (hf.intervalIntegrable _ _) intervalIntegrable_const]
    simp
  rw [e]
  have := intervalIntegral.norm_integral_le_of_norm_le_const (a := (0:ℝ)) (b := 1) (C := C)
    (f := fun t => f t - c) (fun t _ => h t)
  simpa using this

theorem endPt_eq_pair {I : Context} {g : G I} (hg : g.Good) {p : g.D.P} (hp : p ∈ g.D.Ω)
    (j : Fin g.D.N) (b : Bool) {y : PlaneCoord} (hy : y ∈ wide (p.1 j)) :
    g.c.endPt p j b y = g.c.pair p j (box (p.1 j) b y) :=
  (((((hg.2.2.1.2 p hp).2.2 j).2.2.2 b).2 y hy).1)

theorem endPt_periodic {I : Context} {g : G I} (hg : g.Good) {p : g.D.P} (hp : p ∈ g.D.Ω)
    (j : Fin g.D.N) (b : Bool) {y : PlaneCoord} (hy : y ∈ wide (p.1 j)) :
    g.c.endPt p j b (y + planeDir 0) = g.c.endPt p j b y := by
  have hy' : y + planeDir 0 ∈ wide (p.1 j) := by
    change -1/4 < (y + planeDir 0) 1 ∧
      (p.1 j = 0 ∨ (y + planeDir 0) 1 < 6 * length (p.1 j) + 1/4)
    rw [planeDir_zero_one]
    exact hy
  rw [endPt_eq_pair hg hp j b hy', endPt_eq_pair hg hp j b hy, box_periodic]

theorem continuousOn_pair {I : Context} {g : G I} (hg : g.Good) {p : g.D.P} (hp : p ∈ g.D.Ω)
    (j : Fin g.D.N) : ContinuousOn (g.c.pair p j) (ann (p.1 j) 2) := by
  have h := (hg.2.2.1.1 j).2.continuousOn
  have h1 : ContinuousOn (fun z : ℂ × ℂ => (g.c.pair p j z).val) (ann (p.1 j) 2) :=
    h.comp (continuous_const.prod_mk continuous_id).continuousOn (fun z hz => ⟨hp, hz⟩)
  exact Topology.IsInducing.subtypeVal.continuousOn_iff.2 h1

theorem tendsto_box_zero (b : Bool) :
    Tendsto (box 0 b) (comap (fun y : PlaneCoord => y 1) atTop) (𝓝[ann 0 2] (0 : ℂ × ℂ)) := by
  refine tendsto_nhdsWithin_iff.2 ⟨?_, ?_⟩
  · rw [tendsto_zero_iff_norm_tendsto_zero]
    have h : (fun y => ‖box 0 b y‖) = fun y : PlaneCoord => Real.exp (-y 1) := by
      funext y
      have h1 : box 0 b y = side b (disc y) := by cases b <;> simp [box, side]
      have h2 : ‖side b (disc y)‖ = ‖disc y‖ := by
        cases b <;> simp only [side, Bool.false_eq_true, if_true, if_false, Prod.norm_def,
          norm_zero, norm_nonneg, max_eq_left, max_eq_right]
      rw [h1, h2, norm_disc]
    rw [h]
    exact Real.tendsto_exp_neg_atTop_nhds_zero.comp tendsto_comap
  · have h0 : ∀ᶠ y in comap (fun y : PlaneCoord => y 1) atTop, 0 ≤ y 1 :=
      tendsto_comap.eventually (eventually_ge_atTop (0:ℝ))
    filter_upwards [h0] with y hy
    have h : box 0 b y = side b (disc y) := by cases b <;> simp [box, side]
    rw [h]
    exact side_mem b (by rw [norm_disc]; exact Real.exp_le_one_iff.2 (by linarith))

/-- The constant to which the maps converge on the neck `j`, seen from the side `b`. -/
def mapLimit {I : Context} (g : G I) (σ : Seq g) (j : Fin g.D.N) (b : Bool) (i : ℕ) : I.V :=
  if (σ.p i).1 j = 0 then chartAt I.V (g.node j) (σ.map i (g.c.pair (σ.p i) j 0))
  else ∫ t in Ioc (0:ℝ) 1, chartAt I.V (g.node j)
    (σ.map i (g.c.endPt (σ.p i) j b !₂[t, 3 * length ((σ.p i).1 j)]))

set_option maxHeartbeats 1600000 in
theorem map_decay {I : Context} {g : G I} (hg : g.Good) (σ : Seq g)
    (hconv : Tendsto σ.tuple atTop (𝓝 g.D.S.center))
    (hmod : ∀ᶠ i in atTop, (σ.tuple i).IsModuliPoint g.D.S.input) (j : Fin g.D.N) (b : Bool)
    {ν : ℝ} (hν0 : 0 ≤ ν) (hν1 : ν < 1) :
    ∃ T0 : ℝ, 4 ≤ T0 ∧
      (∀ η > (0:ℝ), ∀ᶠ i in atTop,
        ‖mapLimit g σ j b i - chartAt I.V (g.node j) (g.node j)‖ ≤ η) ∧
      (∀ᶠ i in atTop,
        ContDiffOn ℝ ∞ (fun z => chartAt I.V (g.node j)
          (σ.map i (g.c.endPt (σ.p i) j b z))) (neckReg ((σ.p i).1 j) (T0 - 3)) ∧
        ∀ y ∈ neckReg ((σ.p i).1 j) (T0 - 3),
          σ.map i (g.c.endPt (σ.p i) j b y) ∈ (chartAt I.V (g.node j)).source) ∧
      ∀ m : ℕ, ∃ C ≥ (0:ℝ), ∀ᶠ i in atTop, ∀ y : PlaneCoord, T0 ≤ y 1 →
        ((σ.p i).1 j = 0 ∨ y 1 ≤ 3 * length ((σ.p i).1 j)) →
        ‖iteratedFDeriv ℝ m (fun z => chartAt I.V (g.node j)
          (σ.map i (g.c.endPt (σ.p i) j b z)) - mapLimit g σ j b i) y‖ ≤
          C * Real.exp (-ν * y 1) := by
  have : T2Space I.X := I.M.hausdorff
  have : CompleteSpace I.V := FiniteDimensional.complete ℝ I.V
  have := neBot_height
  obtain ⟨φ, hφdef⟩ : ∃ φ : PartialHomeomorph I.X I.V, φ = chartAt I.V (g.node j) := ⟨_, rfl⟩
  have hφ : φ ∈ IsManifold.maximalAtlas 𝓘(ℝ, I.V) ∞ I.X := by
    rw [hφdef]
    exact IsManifold.subset_maximalAtlas (chart_mem_atlas I.V (g.node j))
  have hn : g.node j ∈ φ.source := by
    rw [hφdef]
    exact mem_chart_source I.V (g.node j)
  have hdata : ∀ η : ℝ, 0 < η → ∃ T0 : ℝ, 1 ≤ T0 ∧ ∀ᶠ i in atTop,
      ContDiffOn ℝ ∞ (fun y => φ (σ.map i (g.c.endPt (σ.p i) j b y)))
        (neckReg ((σ.p i).1 j) T0) ∧
      (∀ y ∈ neckReg ((σ.p i).1 j) T0, σ.map i (g.c.endPt (σ.p i) j b y) ∈ φ.source ∧
        ‖φ (σ.map i (g.c.endPt (σ.p i) j b y)) - φ (g.node j)‖ < η) ∧
      ∀ y ∈ neckReg ((σ.p i).1 j) T0,
        fderiv ℝ (fun y => φ (σ.map i (g.c.endPt (σ.p i) j b y))) y (planeDir 0) =
        (2 * Real.pi) • chartJ I.J φ (φ (σ.map i (g.c.endPt (σ.p i) j b y)))
          (fderiv ℝ (fun y => φ (σ.map i (g.c.endPt (σ.p i) j b y))) y (planeDir 1)) := by
    intro η hη
    rw [hφdef]
    exact neck_data hg σ hconv hmod j (b := b) hη
  have hnode : ∀ᶠ i in atTop, (σ.p i).1 j = 0 →
      Tendsto (fun y => φ (σ.map i (g.c.endPt (σ.p i) j b y)))
        (comap (fun y : PlaneCoord => y 1) atTop)
        (𝓝 (φ (σ.map i (g.c.pair (σ.p i) j 0)))) := by
    have hO : IsOpen (({g.node j}ᶜ : Set I.X) ×ˢ (univ : Set I.X) ∪
        (univ : Set I.X) ×ˢ φ.source) :=
      (isOpen_compl_singleton.prod isOpen_univ).union (isOpen_univ.prod φ.open_source)
    have hdiag : ∀ x : I.X, (x, x) ∈ (({g.node j}ᶜ : Set I.X) ×ˢ (univ : Set I.X) ∪
        (univ : Set I.X) ×ˢ φ.source) := by
      intro x
      by_cases hx : x = g.node j
      · exact Or.inr ⟨mem_univ _, hx ▸ hn⟩
      · exact Or.inl ⟨hx, mem_univ _⟩
    filter_upwards [eventually_close hg σ hconv hO hdiag, hmod, σ.hΩ] with i hi hm hΩ ha
    have hu : g.u (σ.p i) (g.c.pair (σ.p i) j 0) = g.node j :=
      (((hg.2.2.2.2.1.2.2 _ hΩ).2.2.2 j).1) ha
    have hsrc : σ.map i (g.c.pair (σ.p i) j 0) ∈ φ.source := by
      rcases hi (g.c.pair (σ.p i) j 0) with h | h
      · exact absurd hu h.1
      · exact h.2
    obtain ⟨-, hsm, -⟩ := hm
    have hcont : Continuous (σ.map i) :=
      ImplicitAtlas.Impl.Full.GW.AtlasRegularity.SliceTrivialAut.Graph.continuous_map
        (σ.tuple i) hsm
    have h0 : (0 : ℂ × ℂ) ∈ ann ((σ.p i).1 j) 2 := by
      rw [ha]
      have h := side_mem true (c := 0) (by rw [norm_zero]; exact zero_le_one)
      rwa [side_zero] at h
    have hpc := continuousOn_pair hg hΩ j 0 h0
    rw [ha] at hpc
    have h1 : Tendsto (fun y => g.c.pair (σ.p i) j (box 0 b y))
        (comap (fun y : PlaneCoord => y 1) atTop) (𝓝 (g.c.pair (σ.p i) j 0)) :=
      hpc.tendsto.comp (tendsto_box_zero b)
    have h2 : Tendsto (fun y => φ (σ.map i (g.c.pair (σ.p i) j (box 0 b y))))
        (comap (fun y : PlaneCoord => y 1) atTop)
        (𝓝 (φ (σ.map i (g.c.pair (σ.p i) j 0)))) :=
      (φ.continuousAt hsrc).tendsto.comp ((hcont.tendsto _).comp h1)
    refine h2.congr' ?_
    have h3 : ∀ᶠ y in comap (fun y : PlaneCoord => y 1) atTop, 0 ≤ y 1 :=
      tendsto_comap.eventually (eventually_ge_atTop (0:ℝ))
    filter_upwards [h3] with y hy
    have hw : y ∈ wide ((σ.p i).1 j) := ⟨by linarith, Or.inl ha⟩
    rw [endPt_eq_pair hg hΩ j b hw, ha]
  have hmean : ∀ η > (0:ℝ), ∀ᶠ i in atTop, ‖mapLimit g σ j b i - φ (g.node j)‖ ≤ η := by
    intro η hη
    obtain ⟨T2, hT2, h⟩ := hdata η hη
    filter_upwards [h, hnode, σ.hp.eventually (length_large g j T2)] with i hi hnd hlen
    obtain ⟨hs, hb, -⟩ := hi
    unfold mapLimit
    rw [← hφdef]
    split_ifs with ha
    · refine le_of_tendsto ((hnd ha).sub_const (φ (g.node j))).norm ?_
      have h3 : ∀ᶠ y in comap (fun y : PlaneCoord => y 1) atTop, T2 < y 1 :=
        tendsto_comap.eventually (eventually_gt_atTop T2)
      filter_upwards [h3] with y hy
      exact (hb y ⟨hy, Or.inl ha⟩).2.le
    · have hl : T2 < length ((σ.p i).1 j) := hlen.resolve_left ha
      have hmem : ∀ t : ℝ, (!₂[t, 3 * length ((σ.p i).1 j)] : PlaneCoord) ∈
          neckReg ((σ.p i).1 j) T2 := by
        intro t
        refine ⟨?_, Or.inr ?_⟩
        · change T2 < 3 * length ((σ.p i).1 j)
          linarith
        · change 3 * length ((σ.p i).1 j) < 6 * length ((σ.p i).1 j) - T2
          linarith
      refine norm_mean_sub_le ?_ (fun t => (hb _ (hmem t)).2.le)
      exact hs.continuousOn.comp_continuous (continuous_circle _) hmem
  obtain ⟨η, hη, hdec⟩ := neck_decay (chartJ I.J φ) φ.open_target (chartJ_contDiffOn I.J φ hφ)
    (fun y hy v => chartJ_sq I.J φ hφ hy v) (φ.map_source hn) hν0 hν1
  obtain ⟨T1, hT1, hd⟩ := hdata η hη
  have hT13 : T1 + 3 - 3 = T1 := by ring
  refine ⟨T1 + 3, by linarith, ?_, ?_, fun m => ?_⟩
  · rw [← hφdef]
    exact hmean
  · rw [hT13, ← hφdef]
    filter_upwards [hd] with i hi
    exact ⟨hi.1, fun y hy => (hi.2.1 y hy).1⟩
  obtain ⟨C, hC, hdc⟩ := hdec m
  refine ⟨C * Real.exp (ν * T1), mul_nonneg hC (Real.exp_pos _).le, ?_⟩
  filter_upwards [hd, hnode, σ.hΩ, σ.hp.eventually (length_large g j (T1 + 3))]
    with i hi hnd hΩ hlen y hy hya
  obtain ⟨hs, hb, heq⟩ := hi
  rw [← hφdef]
  have hexp : C * Real.exp (-ν * (y 1 - T1)) = C * Real.exp (ν * T1) * Real.exp (-ν * y 1) := by
    rw [mul_assoc, ← Real.exp_add]
    congr 2
    ring
  rw [← hexp]
  obtain ⟨β, hβ⟩ : ∃ β : PlaneCoord → I.V,
      β = fun z => φ (σ.map i (g.c.endPt (σ.p i) j b z)) := ⟨_, rfl⟩
  have hβy : ∀ z, φ (σ.map i (g.c.endPt (σ.p i) j b z)) = β z := fun z => by rw [hβ]
  simp only [hβy]
  have hsub : ∀ T3 : ℝ, ((σ.p i).1 j = 0 ∨ T3 ≤ 6 * length ((σ.p i).1 j) - T1) →
      ∀ z : PlaneCoord, T1 < z 1 → z 1 < T3 → z ∈ neckReg ((σ.p i).1 j) T1 := by
    intro T3 hT3 z h1 h2
    refine ⟨h1, ?_⟩
    rcases hT3 with h | h
    · exact Or.inl h
    · exact Or.inr (lt_of_lt_of_le h2 h)
  have key : ∀ T3 : ℝ, ((σ.p i).1 j = 0 ∨ T3 ≤ 6 * length ((σ.p i).1 j) - T1) →
      y 1 - T1 ≤ T3 - y 1 → y 1 ≤ T3 - 3 →
      ‖iteratedFDeriv ℝ m (fun z => β z - ∫ t in Ioc (0:ℝ) 1, β !₂[t, (T1 + T3) / 2]) y‖ ≤
        C * Real.exp (-ν * (y 1 - T1)) := by
    intro T3 hT3 h1 h2
    have h := hdc β T1 T3 ?_ ?_ ?_ ?_ y hy h2
    · rwa [min_eq_left h1] at h
    · rw [hβ]
      exact hs.mono fun z hz => hsub T3 hT3 z hz.1 hz.2
    · intro z h1 h2
      have hz := hsub T3 hT3 z h1 h2
      have hw : z ∈ wide ((σ.p i).1 j) := neckReg_subset_wide (by linarith) hz
      simp only [hβ]
      rw [endPt_periodic hg hΩ j b hw]
    · intro z h1 h2
      rw [hβ]
      exact (hb z (hsub T3 hT3 z h1 h2)).2
    · intro z h1 h2
      rw [hβ]
      exact heq z (hsub T3 hT3 z h1 h2)
  by_cases ha : (σ.p i).1 j = 0
  · have hlim : mapLimit g σ j b i = φ (σ.map i (g.c.pair (σ.p i) j 0)) := by
      rw [hφdef]
      exact if_pos ha
    obtain ⟨T3, hT3⟩ : ∃ T3, T3 = max (2 * y 1 - T1) (y 1 + 3) := ⟨_, rfl⟩
    have hbig : ∀ S : ℝ, T3 ≤ S → y 1 - T1 ≤ S - y 1 ∧ y 1 ≤ S - 3 := by
      intro S hS
      have h1 : 2 * y 1 - T1 ≤ T3 := hT3 ▸ le_max_left _ _
      have h2 : y 1 + 3 ≤ T3 := hT3 ▸ le_max_right _ _
      constructor <;> linarith
    cases m with
    | zero =>
      rw [norm_iteratedFDeriv_zero]
      have htend : Tendsto (fun S : ℝ => ∫ t in Ioc (0:ℝ) 1, β !₂[t, (T1 + S) / 2]) atTop
          (𝓝 (mapLimit g σ j b i)) := by
        rw [Metric.tendsto_nhds]
        intro ε hε
        have h := hnd ha
        rw [← hβ, ← hlim] at h
        have h' : ∀ᶠ z in comap (fun y : PlaneCoord => y 1) atTop,
            β z ∈ closedBall (mapLimit g σ j b i) (ε / 2) :=
          h (closedBall_mem_nhds (mapLimit g σ j b i) (half_pos hε))
        obtain ⟨S0, hS0⟩ := eventually_atTop.1 (eventually_comap.1 h')
        filter_upwards [eventually_ge_atTop (2 * S0 - T1), eventually_gt_atTop T1] with S hS hS1
        have hmem : ∀ t : ℝ, (!₂[t, (T1 + S) / 2] : PlaneCoord) ∈ neckReg ((σ.p i).1 j) T1 := by
          intro t
          refine ⟨?_, Or.inl ha⟩
          change T1 < (T1 + S) / 2
          linarith
        have hcont : Continuous fun t : ℝ => β !₂[t, (T1 + S) / 2] := by
          rw [hβ]
          exact hs.continuousOn.comp_continuous (continuous_circle _) hmem
        have hbound : ∀ t : ℝ, ‖β !₂[t, (T1 + S) / 2] - mapLimit g σ j b i‖ ≤ ε / 2 := by
          intro t
          have := hS0 ((T1 + S) / 2) (by linarith) !₂[t, (T1 + S) / 2] rfl
          rwa [mem_closedBall, dist_eq_norm] at this
        rw [dist_eq_norm]
        exact lt_of_le_of_lt (norm_mean_sub_le hcont hbound) (half_lt_self hε)
      refine le_of_tendsto (tendsto_const_nhds.sub htend).norm ?_
      filter_upwards [eventually_ge_atTop T3] with S hS
      have h := key S (Or.inl ha) (hbig S hS).1 (hbig S hS).2
      rwa [norm_iteratedFDeriv_zero] at h
    | succ k =>
      have h := key T3 (Or.inl ha) (hbig T3 le_rfl).1 (hbig T3 le_rfl).2
      rw [iteratedFDeriv_succ_sub_const] at h ⊢
      exact h
  · have hl : T1 + 3 < length ((σ.p i).1 j) := hlen.resolve_left ha
    have h3 : y 1 ≤ 3 * length ((σ.p i).1 j) := hya.resolve_left ha
    have h := key (6 * length ((σ.p i).1 j) - T1) (Or.inr le_rfl) (by linarith) (by linarith)
    have hmid : (T1 + (6 * length ((σ.p i).1 j) - T1)) / 2 = 3 * length ((σ.p i).1 j) := by ring
    have hlim : mapLimit g σ j b i =
        ∫ t in Ioc (0:ℝ) 1, β !₂[t, 3 * length ((σ.p i).1 j)] := by
      rw [hβ, hφdef]
      exact if_neg ha
    rw [hmid, ← hlim] at h
    exact h

end ImplicitAtlas.Impl.Full.GW.AtlasRegularity.GeometricFamily.Tails
