import ImplicitAtlas.Impl.Full.GW.AtlasRegularity.GeometricFamily.Tails.Preglued
import ImplicitAtlas.Impl.Full.GW.AtlasRegularity.GeometricFamily.Tails.Weighted

/-!
# The vertical field on the necks is small

The field relating the preglued map to the nearby map is, on each neck, a fixed smooth function of
the chart representations of the two maps. Both decay exponentially towards constants, hence so
does the field. Together with its smallness on the collar this gives smallness of the weighted
neck norm.
-/

noncomputable section

open Set Filter Metric Bundle MeasureTheory
open scoped Topology Manifold ContDiff
open ImplicitAtlas.Full ImplicitAtlas.Full.DM ImplicitAtlas.Full.GW ImplicitAtlas.Full.GW.Vertical
open ImplicitAtlas.Full.AN ImplicitAtlas.Full.EL ImplicitAtlas.Full.GW.AtlasFamily
open ImplicitAtlas.Impl.Full.GW.AtlasRegularity.SliceComparison.Comp.Bwd.Empty.FibreChart
open ImplicitAtlas.Impl.Full.GW.AtlasRegularity.SliceComparison.Comp.Bwd.Empty.ChartPDE

namespace ImplicitAtlas.Impl.Full.GW.AtlasRegularity.GeometricFamily.Tails

local instance neckFileManifold (I : Context) : IsManifold 𝓘(ℝ, I.V) ∞ I.X := I.J.ac.manifold

local instance neckFileFinite (I : Context) : FiniteDimensional ℝ I.V := I.J.ac.finite

section Jets

variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]

theorem norm_iteratedFDeriv_sub_le_add (f : PlaneCoord → F) (c : F) (m : ℕ) (y : PlaneCoord) :
    ‖iteratedFDeriv ℝ m (fun z => f z - c) y‖ ≤ ‖iteratedFDeriv ℝ m f y‖ + ‖c‖ := by
  cases m with
  | zero =>
    rw [norm_iteratedFDeriv_zero, norm_iteratedFDeriv_zero]
    exact norm_sub_le _ _
  | succ k =>
    rw [iteratedFDeriv_succ_sub_const]
    exact le_add_of_nonneg_right (norm_nonneg _)

theorem norm_iteratedFDeriv_sub_change (f : PlaneCoord → F) (c c' : F) (m : ℕ) (y : PlaneCoord) :
    ‖iteratedFDeriv ℝ m (fun z => f z - c) y‖ ≤
      ‖iteratedFDeriv ℝ m (fun z => f z - c') y‖ + ‖c' - c‖ := by
  have h := norm_iteratedFDeriv_sub_le_add (fun z => f z - c') (c - c') m y
  have e : (fun z => f z - c' - (c - c')) = fun z => f z - c := by
    funext z
    abel
  rw [e, norm_sub_rev c c'] at h
  exact h

theorem norm_iteratedFDeriv_reflect (f : PlaneCoord → F) (w y : PlaneCoord) (m : ℕ) :
    ‖iteratedFDeriv ℝ m (fun z => f (w - z)) y‖ = ‖iteratedFDeriv ℝ m f (w - y)‖ := by
  have e : (fun z => f (w - z)) = (fun u => f (w + u)) ∘ (LinearIsometryEquiv.neg ℝ (E := PlaneCoord)) := by
    funext z
    show f (w - z) = f (w + -z)
    rw [sub_eq_add_neg]
  rw [e, LinearIsometryEquiv.norm_iteratedFDeriv_comp_right, iteratedFDeriv_comp_add_left]
  show ‖iteratedFDeriv ℝ m f (w + -y)‖ = _
  rw [← sub_eq_add_neg]

end Jets

theorem disc_zsmul (n : ℤ) (y : PlaneCoord) : disc (y + n • planeDir 0) = disc y :=
  (show Function.Periodic disc (planeDir 0) from disc_periodic).zsmul n y

theorem zsmul_dir_one (n : ℤ) (y : PlaneCoord) : (y + n • planeDir 0) 1 = y 1 := by
  rw [← Int.cast_smul_eq_zsmul ℝ n]
  simp [planeDir, EuclideanSpace.single_apply]

theorem zsmul_dir_zero (n : ℤ) (y : PlaneCoord) : (y + n • planeDir 0) 0 = y 0 + n := by
  rw [← Int.cast_smul_eq_zsmul ℝ n]
  simp [planeDir, EuclideanSpace.single_apply]

theorem mem_wide_zsmul {a : ℂ} {y : PlaneCoord} (hy : y ∈ wide a) (n : ℤ) :
    y + n • planeDir 0 ∈ wide a := by
  change -1/4 < (y + n • planeDir 0) 1 ∧ (a = 0 ∨ (y + n • planeDir 0) 1 < 6 * length a + 1/4)
  rw [zsmul_dir_one]
  exact hy

theorem neckField_zsmul {I : Context} {g : G I} (hg : g.Good) {p : g.D.P} (hp : p ∈ g.D.Ω)
    (w : g.Field p) (j : Fin g.D.N) (b : Bool) {y : PlaneCoord} (hy : y ∈ wide (p.1 j))
    (n : ℤ) : g.neckField p w j b (y + n • planeDir 0) = g.neckField p w j b y := by
  have e : g.c.endPt p j b (y + n • planeDir 0) = g.c.endPt p j b y := by
    rw [endPt_eq_pair hg hp j b (mem_wide_zsmul hy n), endPt_eq_pair hg hp j b hy]
    simp only [box, disc_zsmul]
  unfold G.neckField G.anchored
  rw [e]

theorem neckJet_zsmul {I : Context} {g : G I} (hg : g.Good) {p : g.D.P} (hp : p ∈ g.D.Ω)
    (w : g.Field p) (j : Fin g.D.N) (b : Bool) {y : PlaneCoord} (hy : y ∈ wide (p.1 j))
    (n : ℤ) (m : ℕ) :
    iteratedFDeriv ℝ m (g.neckField p w j b) (y + n • planeDir 0) =
      iteratedFDeriv ℝ m (g.neckField p w j b) y := by
  have h : iteratedFDeriv ℝ m (fun z => g.neckField p w j b (n • planeDir 0 + z)) y =
      iteratedFDeriv ℝ m (g.neckField p w j b) y := by
    refine iteratedFDeriv_congr_open (isOpen_wide (p.1 j)) hy (fun z hz => ?_) m
    show g.neckField p w j b (n • planeDir 0 + z) = g.neckField p w j b z
    rw [add_comm]
    exact neckField_zsmul hg hp w j b hz n
  rw [iteratedFDeriv_comp_add_left, add_comm] at h
  exact h

theorem endPt_seam {I : Context} {g : G I} (hg : g.Good) {p : g.D.P} (hp : p ∈ g.D.Ω)
    (j : Fin g.D.N) (b : Bool) (ha : p.1 j ≠ 0) {y : PlaneCoord} (hy : y ∈ wide (p.1 j)) :
    g.c.endPt p j b y = g.c.endPt p j (!b) (seam (p.1 j) y) := by
  have h := ((((hg.2.2.1.2 p hp).2.2 j).2.2.2 b).2 y hy).2.2.2.2 ha
  exact congrArg (g.D.norm p).ν h

theorem neckField_seam {I : Context} {g : G I} (hg : g.Good) {p : g.D.P} (hp : p ∈ g.D.Ω)
    (w : g.Field p) (j : Fin g.D.N) (b : Bool) (ha : p.1 j ≠ 0) {y : PlaneCoord}
    (hy : y ∈ wide (p.1 j)) :
    g.neckField p w j b y = g.neckField p w j (!b) (seam (p.1 j) y) := by
  unfold G.neckField G.anchored
  rw [endPt_seam hg hp j b ha hy]

theorem seam_eq (a : ℂ) (y : PlaneCoord) : seam a y = !₂[twist a, 6 * length a] - y := by
  ext i
  fin_cases i <;> simp [seam, plane]

/-- The field is uniformly small, with all derivatives, at bounded distance from the collar. -/
theorem collar_small {I : Context} {g : G I} (hg : g.Good) (σ : Seq g)
    (hconv : Tendsto σ.tuple atTop (𝓝 g.D.S.center))
    (hmod : ∀ᶠ i in atTop, (σ.tuple i).IsModuliPoint g.D.S.input) (j : Fin g.D.N) (b : Bool)
    (T : ℝ) (k : ℕ) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ i in atTop, ∀ n ≤ k, ∀ y : PlaneCoord, 0 ≤ y 1 → y 1 ≤ T →
      ‖iteratedFDeriv ℝ n (g.neckField (σ.p i) (sfield σ i) j b) y‖ ≤ ε := by
  set K : Set PlaneCoord :=
    (fun q : ℝ × ℝ => (!₂[q.1, q.2] : PlaneCoord)) '' (Icc (0:ℝ) 1 ×ˢ Icc (0:ℝ) T) with hK
  have hKc : IsCompact K := by
    refine (isCompact_Icc.prod isCompact_Icc).image ?_
    have e : (fun q : ℝ × ℝ => (!₂[q.1, q.2] : PlaneCoord)) =
        fun q : ℝ × ℝ => q.1 • planeDir 0 + q.2 • planeDir 1 :=
      funext fun q => circle_point q.1 q.2
    rw [e]
    exact (continuous_fst.smul continuous_const).add (continuous_snd.smul continuous_const)
  have hK1 : ∀ z ∈ K, 0 ≤ z 1 := by
    rintro z ⟨q, hq, rfl⟩
    exact hq.2.1
  have h := fun z (hz : z ∈ K) => collar_jetNull hg σ hconv hmod j b (hK1 z hz)
  choose r hr hnull using h
  obtain ⟨t, ht⟩ := hKc.elim_nhds_subcover' (fun z hz => ball z (r z hz))
    (fun z hz => ball_mem_nhds z (hr z hz))
  have hsmall : ∀ᶠ i in atTop, ∀ z ∈ t, ∀ n ∈ Finset.range (k+1),
      ∀ y ∈ ball (z : PlaneCoord) (r z z.2),
        ‖iteratedFDeriv ℝ n (g.neckField (σ.p i) (sfield σ i) j b) y‖ ≤ ε := by
    refine (Finset.eventually_all t).2 fun z _ => ?_
    exact (Finset.eventually_all _).2 fun n _ => hnull z z.2 n ε hε
  filter_upwards [hsmall, σ.hΩ, σ.hp.eventually (length_large g j (|T| + 1))]
    with i hi hΩ hlen n hn y hy0 hyT
  obtain ⟨y', hy'⟩ : ∃ y' : PlaneCoord, y' = y + (-⌊y 0⌋) • planeDir 0 := ⟨_, rfl⟩
  have h1 : y' 1 = y 1 := by rw [hy', zsmul_dir_one]
  have h0 : y' 0 = Int.fract (y 0) := by
    rw [hy', zsmul_dir_zero, Int.cast_neg, ← sub_eq_add_neg]
    rfl
  have hyK : y' ∈ K := by
    refine ⟨(y' 0, y' 1), ⟨?_, ?_⟩, ?_⟩
    · rw [h0]
      exact ⟨Int.fract_nonneg _, (Int.fract_lt_one _).le⟩
    · rw [h1]
      exact ⟨hy0, hyT⟩
    · ext i
      fin_cases i <;> rfl
  have hyw : y ∈ wide ((σ.p i).1 j) := by
    refine ⟨by linarith, ?_⟩
    rcases hlen with h | h
    · exact Or.inl h
    · refine Or.inr ?_
      have := le_abs_self T
      have := abs_nonneg T
      linarith
  have hjet : iteratedFDeriv ℝ n (g.neckField (σ.p i) (sfield σ i) j b) y' =
      iteratedFDeriv ℝ n (g.neckField (σ.p i) (sfield σ i) j b) y := by
    rw [hy']
    exact neckJet_zsmul hg hΩ (sfield σ i) j b hyw _ n
  rw [← hjet]
  obtain ⟨z, hz, hzb⟩ := mem_iUnion₂.1 (ht hyK)
  exact hi z hz n (Finset.mem_range.2 (Nat.lt_succ_of_le hn)) y' hzb

/-- The field in the neck as a function of the chart values of the two maps. -/
def neckPsi {I : Context} (g : G I) (j : Fin g.D.N) (q : I.V × I.V) : I.R :=
  g.nodeFrame j (g.tube.pt ((chartAt I.V (g.node j)).symm q.1) (g.node j)
    (g.tube.log ((chartAt I.V (g.node j)).symm q.1) ((chartAt I.V (g.node j)).symm q.2)))

/-- The constant to which the field converges on the neck `j`, seen from the side `b`. -/
def midConst {I : Context} (g : G I) (σ : Seq g) (j : Fin g.D.N) (b : Bool) (i : ℕ) : I.R :=
  neckPsi g j (chartAt I.V (g.node j) (g.node j), mapLimit g σ j b i)

def neckDom {I : Context} (g : G I) (j : Fin g.D.N) : Set (I.V × I.V) :=
  ((chartAt I.V (g.node j)).target ×ˢ (chartAt I.V (g.node j)).target) ∩
    (fun q : I.V × I.V =>
      ((chartAt I.V (g.node j)).symm q.1, (chartAt I.V (g.node j)).symm q.2)) ⁻¹'
      (g.tube.target ∩ (fun x : I.X × I.X => (x.1, g.node j)) ⁻¹' g.tube.target)

theorem isOpen_neckDom {I : Context} {g : G I} (hg : g.Good) (j : Fin g.D.N) :
    IsOpen (neckDom g j) := by
  have hto := tube_open g.tube hg.2.2.2.1
  have hc := (chartAt I.V (g.node j)).continuousOn_symm
  refine ContinuousOn.isOpen_inter_preimage ?_
    ((chartAt I.V (g.node j)).open_target.prod (chartAt I.V (g.node j)).open_target)
    (hto.inter (hto.preimage (continuous_fst.prod_mk continuous_const)))
  exact (hc.comp continuous_fst.continuousOn fun q hq => hq.1).prod
    (hc.comp continuous_snd.continuousOn fun q hq => hq.2)

theorem contDiffOn_neckPsi {I : Context} {g : G I} (hg : g.Good) (j : Fin g.D.N) :
    ContDiffOn ℝ ∞ (neckPsi g j) (neckDom g j) := by
  have hc : chartAt I.V (g.node j) ∈ IsManifold.maximalAtlas 𝓘(ℝ, I.V) ∞ I.X :=
    IsManifold.subset_maximalAtlas (chart_mem_atlas I.V (g.node j))
  have h1 : ContMDiffOn 𝓘(ℝ, I.V × I.V) 𝓘(ℝ, I.V) ∞
      (fun q : I.V × I.V => (chartAt I.V (g.node j)).symm q.1) (neckDom g j) :=
    (contMDiffOn_symm_of_mem_maximalAtlas hc).comp
      (ContinuousLinearMap.fst ℝ I.V I.V).contDiff.contMDiff.contMDiffOn (fun q hq => hq.1.1)
  have h2 : ContMDiffOn 𝓘(ℝ, I.V × I.V) 𝓘(ℝ, I.V) ∞
      (fun q : I.V × I.V => (chartAt I.V (g.node j)).symm q.2) (neckDom g j) :=
    (contMDiffOn_symm_of_mem_maximalAtlas hc).comp
      (ContinuousLinearMap.snd ℝ I.V I.V).contDiff.contMDiff.contMDiffOn (fun q hq => hq.1.2)
  exact contDiffOn_ptLog hg j (isOpen_neckDom hg j) h1 h2 (fun q hq => hq.2.1)
    (fun q hq => hq.2.2)

theorem node_mem_neckDom {I : Context} {g : G I} (hg : g.Good) (j : Fin g.D.N) :
    (chartAt I.V (g.node j) (g.node j), chartAt I.V (g.node j) (g.node j)) ∈ neckDom g j := by
  have hn : g.node j ∈ (chartAt I.V (g.node j)).source := mem_chart_source I.V (g.node j)
  have hz := tube_zero g.tube hg.2.2.2.1 (g.node j)
  refine ⟨⟨(chartAt I.V (g.node j)).map_source hn, (chartAt I.V (g.node j)).map_source hn⟩, ?_⟩
  show ((chartAt I.V (g.node j)).symm (chartAt I.V (g.node j) (g.node j)),
    (chartAt I.V (g.node j)).symm (chartAt I.V (g.node j) (g.node j))) ∈
    g.tube.target ∩ (fun x : I.X × I.X => (x.1, g.node j)) ⁻¹' g.tube.target
  rw [(chartAt I.V (g.node j)).left_inv hn]
  exact ⟨hz.2.1, hz.2.1⟩

theorem neckPsi_node {I : Context} {g : G I} (hg : g.Good) (j : Fin g.D.N) :
    neckPsi g j (chartAt I.V (g.node j) (g.node j), chartAt I.V (g.node j) (g.node j)) = 0 := by
  have hn : g.node j ∈ (chartAt I.V (g.node j)).source := mem_chart_source I.V (g.node j)
  have hz := tube_zero g.tube hg.2.2.2.1 (g.node j)
  unfold neckPsi
  rw [(chartAt I.V (g.node j)).left_inv hn]
  rw [show g.tube.log (g.node j) (g.node j) = 0 from hz.2.2]
  rw [map_zero, map_zero]

theorem midConst_small {I : Context} {g : G I} (hg : g.Good) (σ : Seq g)
    (hconv : Tendsto σ.tuple atTop (𝓝 g.D.S.center))
    (hmod : ∀ᶠ i in atTop, (σ.tuple i).IsModuliPoint g.D.S.input) (j : Fin g.D.N) (b : Bool)
    {η : ℝ} (hη : 0 < η) : ∀ᶠ i in atTop, ‖midConst g σ j b i‖ ≤ η := by
  have hc : ContinuousAt (neckPsi g j)
      (chartAt I.V (g.node j) (g.node j), chartAt I.V (g.node j) (g.node j)) :=
    (contDiffOn_neckPsi hg j).continuousOn.continuousAt
      ((isOpen_neckDom hg j).mem_nhds (node_mem_neckDom hg j))
  obtain ⟨ρ, hρ, h⟩ := Metric.continuousAt_iff.1 hc η hη
  obtain ⟨-, -, hmean, -⟩ := map_decay hg σ hconv hmod j b (ν := 0) le_rfl zero_lt_one
  filter_upwards [hmean (ρ / 2) (half_pos hρ)] with i hi
  have hd : dist (chartAt I.V (g.node j) (g.node j), mapLimit g σ j b i)
      (chartAt I.V (g.node j) (g.node j), chartAt I.V (g.node j) (g.node j)) < ρ := by
    rw [Prod.dist_eq]
    refine max_lt (by rw [dist_self]; exact hρ) ?_
    rw [dist_eq_norm]
    exact lt_of_le_of_lt hi (half_lt_self hρ)
  have h2 := h hd
  rw [neckPsi_node hg j, dist_zero_right] at h2
  exact h2.le

theorem midConst_closed {I : Context} {g : G I} (hg : g.Good) (σ : Seq g)
    (hconv : Tendsto σ.tuple atTop (𝓝 g.D.S.center)) (j : Fin g.D.N) :
    ∀ᶠ i in atTop, (σ.p i).1 j = 0 → ∀ b,
      midConst g σ j b i = g.nodeFrame j (sfield σ i (g.c.pair (σ.p i) j 0)) := by
  have : T2Space I.X := I.M.hausdorff
  have hn : g.node j ∈ (chartAt I.V (g.node j)).source := mem_chart_source I.V (g.node j)
  have hz := tube_zero g.tube hg.2.2.2.1 (g.node j)
  have hO : IsOpen (({g.node j}ᶜ : Set I.X) ×ˢ (univ : Set I.X) ∪
      (univ : Set I.X) ×ˢ (chartAt I.V (g.node j)).source) :=
    (isOpen_compl_singleton.prod isOpen_univ).union
      (isOpen_univ.prod (chartAt I.V (g.node j)).open_source)
  have hdiag : ∀ x : I.X, (x, x) ∈ (({g.node j}ᶜ : Set I.X) ×ˢ (univ : Set I.X) ∪
      (univ : Set I.X) ×ˢ (chartAt I.V (g.node j)).source) := by
    intro x
    by_cases hx : x = g.node j
    · exact Or.inr ⟨mem_univ _, hx ▸ hn⟩
    · exact Or.inl ⟨hx, mem_univ _⟩
  filter_upwards [eventually_close hg σ hconv hO hdiag, σ.hΩ] with i hi hΩ ha b
  have hu : g.u (σ.p i) (g.c.pair (σ.p i) j 0) = g.node j :=
    (((hg.2.2.2.2.1.2.2 _ hΩ).2.2.2 j).1) ha
  have hsrc : σ.map i (g.c.pair (σ.p i) j 0) ∈ (chartAt I.V (g.node j)).source := by
    rcases hi (g.c.pair (σ.p i) j 0) with h | h
    · exact absurd hu h.1
    · exact h.2
  have e : mapLimit g σ j b i =
      chartAt I.V (g.node j) (σ.map i (g.c.pair (σ.p i) j 0)) := if_pos ha
  unfold midConst neckPsi sfield
  rw [e, hu]
  simp only [(chartAt I.V (g.node j)).left_inv hn, (chartAt I.V (g.node j)).left_inv hsrc]
  have hpt : ∀ v : I.V, g.tube.pt (g.node j) (g.node j) v = v := by
    obtain ⟨-, -, -, -, -, hzero, -, -⟩ := hg.2.2.2.1
    exact (hzero (g.node j)).2.2.2
  rw [hpt]

/-- Away from the collar the field decays exponentially towards a constant. -/
theorem middle_small {I : Context} {g : G I} (hg : g.Good) (σ : Seq g)
    (hconv : Tendsto σ.tuple atTop (𝓝 g.D.S.center))
    (hmod : ∀ᶠ i in atTop, (σ.tuple i).IsModuliPoint g.D.S.input) (j : Fin g.D.N) (b : Bool)
    {ν : ℝ} (hν0 : 0 < ν) (hν1 : ν < 1) (k : ℕ) :
    ∃ C ≥ (0:ℝ), ∃ T ≥ (4:ℝ), ∀ᶠ i in atTop, ∀ n ≤ k, ∀ y : PlaneCoord, T < y 1 →
      ((σ.p i).1 j = 0 ∨ y 1 ≤ 3 * length ((σ.p i).1 j)) →
      ‖iteratedFDeriv ℝ n (fun z => g.neckField (σ.p i) (sfield σ i) j b z -
        midConst g σ j b i) y‖ ≤ C * Real.exp (-ν * y 1) := by
  have : T2Space I.X := I.M.hausdorff
  obtain ⟨Cα, hCα, Tα, hTα, hα⟩ := preglued_decay hg σ j b hν0 hν1 k
  obtain ⟨T0, hT0, hmean, hβsm, hβbd⟩ := map_decay hg σ hconv hmod j b hν0.le hν1
  obtain ⟨φ, hφdef⟩ : ∃ φ : PartialHomeomorph I.X I.V, φ = chartAt I.V (g.node j) := ⟨_, rfl⟩
  obtain ⟨A0, hA0⟩ : ∃ A0 : I.V, A0 = φ (g.node j) := ⟨_, rfl⟩
  have hPsi0 : (A0, A0) ∈ neckDom g j := by
    rw [hA0, hφdef]
    exact node_mem_neckDom hg j
  have hβbd' : ∀ n : ℕ, ∃ C ≥ (0:ℝ), ∀ᶠ i in atTop, ∀ y : PlaneCoord, T0 ≤ y 1 →
      ((σ.p i).1 j = 0 ∨ y 1 ≤ 3 * length ((σ.p i).1 j)) →
      ‖iteratedFDeriv ℝ n (fun z => chartAt I.V (g.node j)
        (σ.map i (g.c.endPt (σ.p i) j b z)) - mapLimit g σ j b i) y‖ ≤
        C * Real.exp (-ν * y 1) := hβbd
  obtain ⟨Cβ, hCβ, hβ⟩ := exists_uniform
    (P := fun n C => ∀ᶠ i in atTop, ∀ y : PlaneCoord, T0 ≤ y 1 →
      ((σ.p i).1 j = 0 ∨ y 1 ≤ 3 * length ((σ.p i).1 j)) →
      ‖iteratedFDeriv ℝ n (fun z => chartAt I.V (g.node j)
        (σ.map i (g.c.endPt (σ.p i) j b z)) - mapLimit g σ j b i) y‖ ≤
        C * Real.exp (-ν * y 1))
    (fun n C C' hCC h => h.mono fun i hi y hy hya => (hi y hy hya).trans
      (mul_le_mul_of_nonneg_right hCC (Real.exp_pos _).le)) hβbd' k
  have hβall : ∀ᶠ i in atTop, ∀ n ∈ Finset.range (k+1), ∀ y : PlaneCoord, T0 ≤ y 1 →
      ((σ.p i).1 j = 0 ∨ y 1 ≤ 3 * length ((σ.p i).1 j)) →
      ‖iteratedFDeriv ℝ n (fun z => chartAt I.V (g.node j)
        (σ.map i (g.c.endPt (σ.p i) j b z)) - mapLimit g σ j b i) y‖ ≤
        Cβ * Real.exp (-ν * y 1) :=
    (Finset.eventually_all _).2 fun n hn => hβ n (Nat.lt_succ_iff.1 (Finset.mem_range.1 hn))
  obtain ⟨r, hr, C, hC, hcomp⟩ := compose_small_le (E := PlaneCoord) (isOpen_neckDom hg j)
    (contDiffOn_neckPsi hg j) hPsi0 k
  set M : ℝ := max Cα Cβ with hM
  have hM0 : 0 ≤ M := le_max_of_le_left hCα
  have hev : ∀ᶠ t in atTop, M * Real.exp (-ν * t) ≤ r / 2 ∧ T0 ≤ t :=
    (eventually_exp_small hν0 M (half_pos hr)).and (eventually_ge_atTop T0)
  obtain ⟨T1, hT1⟩ := eventually_atTop.1 hev
  obtain ⟨T, hT⟩ : ∃ T : ℝ, T = max (max T1 Tα) T0 := ⟨_, rfl⟩
  have hTT1 : T1 ≤ T := hT ▸ (le_max_left _ _).trans (le_max_left _ _)
  have hTTα : Tα ≤ T := hT ▸ (le_max_right _ _).trans (le_max_left _ _)
  have hTT0 : T0 ≤ T := hT ▸ le_max_right _ _
  refine ⟨C * M, mul_nonneg hC hM0, T, hT0.trans hTT0, ?_⟩
  filter_upwards [hα, hβall, hβsm, hmean (r / 2) (half_pos hr), σ.hΩ,
    σ.hp.eventually (length_large g j (T0 + T))] with i hαi hβi hsmi hmeani hΩ hlen
  intro n hn y hy hya
  obtain ⟨hαs, hαsrc, hαb⟩ := hαi
  obtain ⟨hβs, hβsrc⟩ := hsmi
  obtain ⟨a, ha⟩ : ∃ a : ℂ, a = (σ.p i).1 j := ⟨_, rfl⟩
  rw [← ha] at hya hlen hαs hαsrc hαb hβs hβsrc
  obtain ⟨α, hαdef⟩ : ∃ α : PlaneCoord → I.V,
      α = fun z => φ (g.u (σ.p i) (g.c.endPt (σ.p i) j b z)) := ⟨_, rfl⟩
  obtain ⟨β, hβdef⟩ : ∃ β : PlaneCoord → I.V,
      β = fun z => φ (σ.map i (g.c.endPt (σ.p i) j b z)) := ⟨_, rfl⟩
  obtain ⟨c, hcdef⟩ : ∃ c : I.V, c = mapLimit g σ j b i := ⟨_, rfl⟩
  rw [← hφdef] at hαs hαsrc hβs hβsrc
  have hαs' : ContDiffOn ℝ ∞ α (nearReg a T) := by
    rw [hαdef]
    exact hαs.mono fun z hz => ⟨lt_of_le_of_lt hTTα hz.1, hz.2⟩
  have hsub : nearReg a T ⊆ neckReg a (T0 - 3) := by
    intro z hz
    refine ⟨by linarith [hz.1], ?_⟩
    rcases hz.2 with h | h
    · exact Or.inl h
    · by_cases ha0 : a = 0
      · exact Or.inl ha0
      · have hl : T0 + T < length a := hlen.resolve_left ha0
        refine Or.inr ?_
        have : (4:ℝ) ≤ T0 := hT0
        have : T0 ≤ T := hTT0
        linarith
  have hβs' : ContDiffOn ℝ ∞ β (nearReg a T) := by
    rw [hβdef]
    exact hβs.mono hsub
  have hys : y ∈ nearReg a T := by
    refine ⟨hy, ?_⟩
    rcases hya with h | h
    · exact Or.inl h
    · by_cases ha0 : a = 0
      · exact Or.inl ha0
      · have hl : T0 + T < length a := hlen.resolve_left ha0
        refine Or.inr ?_
        have : (4:ℝ) ≤ T0 := hT0
        have : T0 ≤ T := hTT0
        linarith
  have hmemα : ∀ z ∈ nearReg a T,
      g.u (σ.p i) (g.c.endPt (σ.p i) j b z) ∈ φ.source :=
    fun z hz => hαsrc z ⟨lt_of_le_of_lt hTTα hz.1, hz.2⟩
  have hmemβ : ∀ z ∈ nearReg a T, σ.map i (g.c.endPt (σ.p i) j b z) ∈ φ.source :=
    fun z hz => hβsrc z (hsub hz)
  have hT1y := hT1 (y 1) (hTT1.trans hy.le)
  have hT0y : T0 ≤ y 1 := hTT0.trans hy.le
  have hexp0 : 0 ≤ Real.exp (-ν * y 1) := (Real.exp_pos _).le
  have hMe : M * Real.exp (-ν * y 1) ≤ r / 2 := hT1y.1
  have hαA : ∀ m ≤ k, ‖iteratedFDeriv ℝ m (fun z => α z - A0) y‖ ≤ M * Real.exp (-ν * y 1) := by
    intro m hm
    have h := hαb m hm y ⟨lt_of_le_of_lt hTTα hys.1, hys.2⟩
    rw [hαdef, hA0]
    rw [← hφdef] at h
    exact h.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) hexp0)
  have hβc : ∀ m ≤ k, ‖iteratedFDeriv ℝ m (fun z => β z - c) y‖ ≤ M * Real.exp (-ν * y 1) := by
    intro m hm
    have h := hβi m (Finset.mem_range.2 (Nat.lt_succ_of_le hm)) y hT0y (ha ▸ hya)
    rw [← hφdef, ← hcdef] at h
    rw [hβdef]
    exact h.trans (mul_le_mul_of_nonneg_right (le_max_right _ _) hexp0)
  have hcA : ‖c - A0‖ ≤ r / 2 := by
    rw [hcdef, hA0, hφdef]
    exact hmeani
  obtain ⟨gg, hgg⟩ : ∃ gg : PlaneCoord → I.V × I.V, gg = fun z => (α z, β z) := ⟨_, rfl⟩
  have hggs : ContDiffOn ℝ ∞ gg (nearReg a T) := by
    rw [hgg]
    exact hαs'.prod hβs'
  have h1 : ‖(A0, c) - (A0, A0)‖ ≤ r := by
    rw [Prod.mk_sub_mk, sub_self, Prod.norm_def, norm_zero]
    exact max_le hr.le (hcA.trans (half_le_self hr.le))
  have h2 : ‖gg y - (A0, A0)‖ ≤ r := by
    have hα0 := hαA 0 (Nat.zero_le _)
    have hβ0 := hβc 0 (Nat.zero_le _)
    rw [norm_iteratedFDeriv_zero] at hα0 hβ0
    have e : gg y - (A0, A0) = (α y - A0, β y - A0) := by
      rw [hgg]
      rfl
    rw [e, Prod.norm_def]
    refine max_le (hα0.trans (hMe.trans (half_le_self hr.le))) ?_
    have e' : β y - A0 = (β y - c) + (c - A0) := by abel
    rw [e']
    refine (norm_add_le _ _).trans ?_
    linarith [hβ0.trans hMe]
  have h3 : ∀ m ≤ k, ‖iteratedFDeriv ℝ m (fun z => gg z - (A0, c)) y‖ ≤
      M * Real.exp (-ν * y 1) := by
    intro m hm
    have e : (fun z => gg z - (A0, c)) = fun z => (α z - A0, β z - c) := by
      rw [hgg]
      rfl
    rw [e]
    exact (norm_iteratedFDeriv_prodMk_le (isOpen_nearReg a T) (hαs'.sub contDiffOn_const)
      (hβs'.sub contDiffOn_const) hys m).trans (max_le (hαA m hm) (hβc m hm))
  have h4 := hcomp gg (nearReg a T) y (A0, c) (M * Real.exp (-ν * y 1)) (isOpen_nearReg a T) hggs
    hys h1 h2 (mul_nonneg hM0 hexp0) (hMe.trans (half_le_self hr.le)) h3 n hn
  have hfield : EqOn (fun z => g.neckField (σ.p i) (sfield σ i) j b z - midConst g σ j b i)
      (fun z => neckPsi g j (gg z) - neckPsi g j (A0, c)) (nearReg a T) := by
    intro z hz
    have e1 : midConst g σ j b i = neckPsi g j (A0, c) := by
      unfold midConst
      rw [hA0, hcdef, hφdef]
    have e2 : g.neckField (σ.p i) (sfield σ i) j b z = neckPsi g j (gg z) := by
      rw [hgg]
      unfold neckPsi G.neckField G.anchored sfield
      simp only [hαdef, hβdef, ← hφdef, φ.left_inv (hmemα z hz), φ.left_inv (hmemβ z hz)]
    show g.neckField (σ.p i) (sfield σ i) j b z - midConst g σ j b i =
      neckPsi g j (gg z) - neckPsi g j (A0, c)
    rw [e1, e2]
  rw [iteratedFDeriv_congr_open (isOpen_nearReg a T) hys hfield n, mul_assoc]
  exact h4

/-- The weighted neck norm of the field tends to zero. -/
theorem neck_small {I : Context} {g : G I} (hg : g.Good) (σ : Seq g)
    (hconv : Tendsto σ.tuple atTop (𝓝 g.D.S.center))
    (hmod : ∀ᶠ i in atTop, (σ.tuple i).IsModuliPoint g.D.S.input) (j : Fin g.D.N)
    {η : ℝ} (hη : 0 < η) :
    ∀ᶠ i in atTop, ∃ r ≤ η, CylSq true g.D.k g.D.δ ((σ.p i).1 j)
      (g.neckField (σ.p i) (sfield σ i) j)
      (g.nodeFrame j (sfield σ i (g.c.pair (σ.p i) j 0))) r := by
  obtain ⟨-, -, -, -, -, -, -, -, -, hδ0, hδ1, -⟩ := hg.1
  obtain ⟨δ', hδ'⟩ : ∃ δ' : ℝ, δ' = (g.D.δ + 1) / 2 := ⟨_, rfl⟩
  obtain ⟨ν, hν⟩ : ∃ ν : ℝ, ν = (δ' + 1) / 2 := ⟨_, rfl⟩
  have hδδ' : g.D.δ < δ' := by rw [hδ']; linarith
  have hδ'1 : δ' < 1 := by rw [hδ']; linarith
  have hδ'0 : 0 < δ' := hδ0.trans hδδ'
  have hδ'ν : δ' < ν := by rw [hν]; linarith
  have hν1 : ν < 1 := by rw [hν]; linarith
  have hν0 : 0 < ν := hδ'0.trans hδ'ν
  obtain ⟨ε, hε, hsmall⟩ := cylSq_small (ι := Fin (Module.finrank ℝ I.V)) g.D.k hδ0.le hδδ' hη
  obtain ⟨Ct, hCt, Tt, hTt, hmidt⟩ := middle_small hg σ hconv hmod j true hν0 hν1 g.D.k
  obtain ⟨Cf, hCf, Tf, hTf, hmidf⟩ := middle_small hg σ hconv hmod j false hν0 hν1 g.D.k
  obtain ⟨K, hK⟩ : ∃ K : ℝ, K = max Ct Cf := ⟨_, rfl⟩
  have hK0 : 0 ≤ K := hK ▸ le_max_of_le_left hCt
  have hev : ∀ᶠ t in atTop, (4 * K) * Real.exp (-(ν - δ') * t) ≤ ε ∧ max Tt Tf ≤ t :=
    (eventually_exp_small (sub_pos.2 hδ'ν) (4 * K) hε).and (eventually_ge_atTop (max Tt Tf))
  obtain ⟨T, hT⟩ := hev.exists
  have hTTt : Tt ≤ T := (le_max_left _ _).trans hT.2
  have hTTf : Tf ≤ T := (le_max_right _ _).trans hT.2
  have hT4 : 4 ≤ T := hTt.trans hTTt
  obtain ⟨E, hE⟩ : ∃ E : ℝ, E = ε * Real.exp (-δ' * (T + 1)) := ⟨_, rfl⟩
  have hE0 : 0 < E := hE ▸ mul_pos hε (Real.exp_pos _)
  have hEε : E ≤ ε := by
    rw [hE]
    refine mul_le_of_le_one_right hε.le (Real.exp_le_one_iff.2 ?_)
    have := mul_nonneg hδ'0.le (show (0:ℝ) ≤ T + 1 by linarith)
    linarith
  have hlenev : ∀ᶠ t in atTop, K * Real.exp (-ν * (3 * t)) ≤ E / 4 ∧ T + 1 ≤ t := by
    refine Eventually.and ?_ (eventually_ge_atTop (T + 1))
    have h := eventually_exp_small hν0 K (show 0 < E / 4 by linarith)
    have h3 : Tendsto (fun t : ℝ => 3 * t) atTop atTop :=
      tendsto_id.const_mul_atTop (by norm_num : (0:ℝ) < 3)
    exact h3.eventually h
  obtain ⟨L, hL⟩ := eventually_atTop.1 hlenev
  filter_upwards [hmidt, hmidf,
    collar_small hg σ hconv hmod j true (T + 1) g.D.k (half_pos hE0),
    collar_small hg σ hconv hmod j false (T + 1) g.D.k (half_pos hE0),
    midConst_small hg σ hconv hmod j true (show 0 < E / 4 by linarith),
    midConst_closed hg σ hconv j, neck_smooth hg σ hconv hmod j, σ.hΩ,
    σ.hp.eventually (length_large g j L)]
    with i hmt hmf hct hcf hmc hclosed hsm hΩ hlen
  obtain ⟨a, ha⟩ : ∃ a : ℂ, a = (σ.p i).1 j := ⟨_, rfl⟩
  obtain ⟨f, hf⟩ : ∃ f : Bool → PlaneCoord → I.R,
      f = g.neckField (σ.p i) (sfield σ i) j := ⟨_, rfl⟩
  obtain ⟨v, hv⟩ : ∃ v : I.R, v = g.nodeFrame j (sfield σ i (g.c.pair (σ.p i) j 0)) := ⟨_, rfl⟩
  rw [← ha, ← hf, ← hv]
  rw [← ha] at hmt hmf hclosed hsm hlen
  rw [← hf] at hct hcf
  rw [← hv] at hclosed
  have hmid : ∀ b, ∀ n ≤ g.D.k, ∀ y : PlaneCoord, T < y 1 →
      (a = 0 ∨ y 1 ≤ 3 * length a) →
      ‖iteratedFDeriv ℝ n (fun z => f b z - midConst g σ j b i) y‖ ≤ K * Real.exp (-ν * y 1) := by
    intro b n hn y hy hya
    rw [hf]
    cases b
    · exact (hmf n hn y (lt_of_le_of_lt hTTf hy) hya).trans
        (mul_le_mul_of_nonneg_right (hK ▸ le_max_right _ _) (Real.exp_pos _).le)
    · exact (hmt n hn y (lt_of_le_of_lt hTTt hy) hya).trans
        (mul_le_mul_of_nonneg_right (hK ▸ le_max_left _ _) (Real.exp_pos _).le)
  have hcollar : ∀ b, ∀ n ≤ g.D.k, ∀ y : PlaneCoord, 0 ≤ y 1 → y 1 ≤ T + 1 →
      ‖iteratedFDeriv ℝ n (f b) y‖ ≤ E / 2 := by
    intro b
    cases b
    · exact hcf
    · exact hct
  have hsmooth : ∀ b, ∃ W : Set PlaneCoord, IsOpen W ∧ {y | valid a (y 1)} ⊆ W ∧ W ⊆ wide a ∧
      ContDiffOn ℝ ∞ (f b) W := by
    intro b
    rw [hf]
    exact hsm b
  have hper : ∀ b, ∀ y ∈ wide a, f b (y + planeDir 0) = f b y := by
    intro b y hy
    rw [hf]
    have h := neckField_zsmul hg hΩ (sfield σ i) j b (ha ▸ hy) 1
    rwa [one_zsmul] at h
  have hlong : a ≠ 0 → K * Real.exp (-ν * (3 * length a)) ≤ E / 4 ∧ T + 1 ≤ length a := by
    intro ha0
    exact hL (length a) (hlen.resolve_left ha0).le
  -- the estimate on the near half, relative to any constant close to the mean
  have hR : ∀ (c : I.R), ‖c‖ ≤ E / 2 → ∀ b, ∀ n ≤ g.D.k, ∀ y : PlaneCoord, 0 ≤ y 1 →
      (a = 0 ∨ y 1 ≤ 3 * length a) →
      (T < y 1 → ‖midConst g σ j b i - c‖ ≤ 3 * K * Real.exp (-ν * y 1)) →
      ‖iteratedFDeriv ℝ n (fun z => f b z - c) y‖ ≤ ε * Real.exp (-δ' * y 1) := by
    intro c hc b n hn y hy0 hya hcc
    rcases le_or_lt (y 1) (T + 1) with h | h
    · have h1 := hcollar b n hn y hy0 h
      have h2 : ‖iteratedFDeriv ℝ n (fun z => f b z - c) y‖ ≤ E :=
        (norm_iteratedFDeriv_sub_le_add (f b) c n y).trans (by linarith)
      refine h2.trans ?_
      rw [hE]
      refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 ?_) hε.le
      have := mul_le_mul_of_nonneg_left h hδ'0.le
      linarith
    · have hTy : T < y 1 := by linarith
      have h1 := hmid b n hn y hTy hya
      have h2 := (norm_iteratedFDeriv_sub_change (f b) c (midConst g σ j b i) n y).trans
        (add_le_add h1 (hcc hTy))
      refine h2.trans ?_
      have e : K * Real.exp (-ν * y 1) + 3 * K * Real.exp (-ν * y 1) =
          (4 * K * Real.exp (-(ν - δ') * y 1)) * Real.exp (-δ' * y 1) := by
        have : Real.exp (-ν * y 1) =
            Real.exp (-(ν - δ') * y 1) * Real.exp (-δ' * y 1) := by
          rw [← Real.exp_add]
          congr 1
          ring
        rw [this]
        ring
      rw [e]
      refine mul_le_mul_of_nonneg_right (le_trans ?_ hT.1) (Real.exp_pos _).le
      refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 ?_) (mul_nonneg (by norm_num) hK0)
      have := mul_le_mul_of_nonneg_left hTy.le (sub_nonneg.2 hδ'ν.le)
      linarith
  refine hsmall a f v (fun ha0 => ?_) (fun ha0 => ?_)
  · -- an open neck
    obtain ⟨hKe, hlenT⟩ := hlong ha0
    have hl0 : 0 < length a := by linarith
    obtain ⟨W, hWo, hWv, hWw, hWs⟩ := hsmooth true
    obtain ⟨c, hc⟩ : ∃ c : I.R, c = ∫ t in Ioc (0:ℝ) 1, f true !₂[t, 3 * length a] := ⟨_, rfl⟩
    have hmidpt : ∀ t : ℝ, T < (!₂[t, 3 * length a] : PlaneCoord) 1 ∧
        (a = 0 ∨ (!₂[t, 3 * length a] : PlaneCoord) 1 ≤ 3 * length a) := by
      intro t
      refine ⟨?_, Or.inr le_rfl⟩
      change T < 3 * length a
      linarith
    have hmidv : ∀ t : ℝ, (!₂[t, 3 * length a] : PlaneCoord) ∈ W := by
      intro t
      apply hWv
      refine ⟨?_, Or.inr ?_⟩
      · change 0 ≤ 3 * length a
        linarith
      · change 3 * length a ≤ 6 * length a
        linarith
    have hat : ∀ b, ∀ t : ℝ, ‖f b !₂[t, 3 * length a] - midConst g σ j b i‖ ≤
        K * Real.exp (-ν * (3 * length a)) := by
      intro b t
      have h := hmid b 0 (Nat.zero_le _) _ (hmidpt t).1 (hmidpt t).2
      rwa [norm_iteratedFDeriv_zero] at h
    have hcmid : ‖c - midConst g σ j true i‖ ≤ K * Real.exp (-ν * (3 * length a)) := by
      rw [hc]
      exact norm_mean_sub_le (hWs.continuousOn.comp_continuous (continuous_circle _) hmidv)
        (hat true)
    have hsides : ‖midConst g σ j false i - midConst g σ j true i‖ ≤
        2 * (K * Real.exp (-ν * (3 * length a))) := by
      have hw : (!₂[0, 3 * length a] : PlaneCoord) ∈ wide a := hWw (hmidv 0)
      have hs : f true !₂[0, 3 * length a] = f false !₂[twist a, 3 * length a] := by
        have h := neckField_seam hg hΩ (sfield σ i) j true (ha ▸ ha0) (ha ▸ hw)
        rw [← hf, ← ha] at h
        have e : seam a !₂[0, 3 * length a] = !₂[twist a, 3 * length a] := by
          rw [seam_eq]
          ext k
          fin_cases k <;> simp
          ring
        rw [e] at h
        exact h
      have h1 := hat true 0
      have h2 := hat false (twist a)
      rw [← hs] at h2
      rw [norm_sub_rev] at h2
      have e : midConst g σ j false i - midConst g σ j true i =
          (midConst g σ j false i - f true !₂[0, 3 * length a]) +
            (f true !₂[0, 3 * length a] - midConst g σ j true i) := by abel
      rw [e]
      refine (norm_add_le _ _).trans ?_
      linarith
    have hcE : ‖c‖ ≤ E / 2 := by
      have e : c = (c - midConst g σ j true i) + midConst g σ j true i := by abel
      rw [e]
      refine (norm_add_le _ _).trans ?_
      linarith [hcmid.trans hKe]
    have hcc : ∀ b (y : PlaneCoord), y 1 ≤ 3 * length a →
        ‖midConst g σ j b i - c‖ ≤ 3 * K * Real.exp (-ν * y 1) := by
      intro b y hy
      have hmono : K * Real.exp (-ν * (3 * length a)) ≤ K * Real.exp (-ν * y 1) := by
        refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 ?_) hK0
        have := mul_le_mul_of_nonneg_left hy hν0.le
        linarith
      have h3 : ‖midConst g σ j b i - c‖ ≤ 3 * (K * Real.exp (-ν * (3 * length a))) := by
        have e : midConst g σ j b i - c = (midConst g σ j b i - midConst g σ j true i) +
            (midConst g σ j true i - c) := by abel
        rw [e]
        refine (norm_add_le _ _).trans ?_
        rw [norm_sub_rev (midConst g σ j true i) c]
        have h0 : 0 ≤ K * Real.exp (-ν * (3 * length a)) := mul_nonneg hK0 (Real.exp_pos _).le
        cases b
        · linarith
        · rw [sub_self, norm_zero]
          linarith
      linarith
    have hstrip : (CylinderRegion.finite 0 (6 * length a)).strip ⊆
        {y : PlaneCoord | valid a (y 1)} := by
      intro y hy
      exact ⟨hy.1.le, Or.inr hy.2.le⟩
    refine ⟨hl0, hWs.continuousOn.mono hWv, hWs.mono (hstrip.trans hWv),
      fun y hy => hper true y (hWw (hWv (hstrip hy))), c, hc, hcE.trans (by linarith), ?_⟩
    intro m hm y hy
    have hdist : (CylinderRegion.finite 0 (6 * length a)).distance y =
        min (y 1 - 0) (6 * length a - y 1) := rfl
    rw [hdist, sub_zero]
    have hy0 : 0 < y 1 := hy.1
    have hy6 : y 1 < 6 * length a := hy.2
    rcases le_or_lt (y 1) (3 * length a) with h | h
    · rw [min_eq_left (by linarith)]
      exact hR c hcE true m hm y hy0.le (Or.inr h) (fun _ => hcc true y h)
    · rw [min_eq_right (by linarith)]
      have hyw : y ∈ wide a := hWw (hWv (hstrip hy))
      have heq : EqOn (fun z => f true z - c)
          (fun z => (fun u => f false u - c) (!₂[twist a, 6 * length a] - z)) (wide a) := by
        intro z hz
        have h := neckField_seam hg hΩ (sfield σ i) j true (ha ▸ ha0) (ha ▸ hz)
        rw [← hf, ← ha, seam_eq] at h
        show f true z - c = f false (!₂[twist a, 6 * length a] - z) - c
        rw [h]
        rfl
      rw [iteratedFDeriv_congr_open (isOpen_wide a) hyw heq m,
        norm_iteratedFDeriv_reflect (fun u => f false u - c)]
      have h1 : (!₂[twist a, 6 * length a] - y) 1 = 6 * length a - y 1 := rfl
      have h2 := hR c hcE false m hm (!₂[twist a, 6 * length a] - y)
        (by rw [h1]; linarith) (Or.inr (by rw [h1]; linarith))
        (fun _ => hcc false _ (by rw [h1]; linarith))
      rwa [h1] at h2
  · -- a closed neck
    have hvm : ∀ b, midConst g σ j b i = v := hclosed ha0
    have hvE : ‖v‖ ≤ E / 4 := hvm true ▸ hmc
    refine ⟨hvE.trans (by linarith), fun b => ?_⟩
    obtain ⟨W, hWo, hWv, hWw, hWs⟩ := hsmooth b
    have hpos : {y : PlaneCoord | 0 ≤ y 1} ⊆ W := fun y hy => hWv ⟨hy, Or.inl ha0⟩
    have hstrip : (CylinderRegion.positive 0).strip ⊆ {y : PlaneCoord | 0 ≤ y 1} := by
      intro y hy
      exact le_of_lt (show 0 < y 1 from hy)
    refine ⟨hWs.continuousOn.mono hpos, hWs.mono (hstrip.trans hpos),
      fun y hy => hper b y (hWw (hpos (hstrip hy))), fun m hm y hy => ?_⟩
    have hy0 : 0 ≤ y 1 := hstrip hy
    refine hR v (hvE.trans (by linarith)) b m hm y hy0 (Or.inl ha0) (fun _ => ?_)
    rw [hvm b, sub_self, norm_zero]
    exact mul_nonneg (mul_nonneg (by norm_num) hK0) (Real.exp_pos _).le

end ImplicitAtlas.Impl.Full.GW.AtlasRegularity.GeometricFamily.Tails
