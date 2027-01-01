import ImplicitAtlas.Impl.Full.GW.AtlasRegularity.SmoothOrientChart.Banach.Sol.Core.NhdsIndex.BundleFrame

/-! Finite holomorphic atlas, cocycle, and fibre complex structure for the pullback bundle
`u^* TX` over the normalization `Γ.N`. -/

noncomputable section
open scoped Manifold ContDiff Topology Bundle
open Set Filter
open ImplicitAtlas.Full ImplicitAtlas.Full.EL ImplicitAtlas.Full.GW

namespace ImplicitAtlas.Impl.Full.GW.AtlasRegularity.SmoothOrientChart.Banach.Sol.Core.NhdsIndex

/-- The finite cover data: points whose restricted charts carry relatively compact cores. -/
structure FrameCover {X : Type} (V : Type) [NormedAddCommGroup V] [NormedSpace ℝ V]
    [TopologicalSpace X] [ChartedSpace V X] (Γ : NodalCurve) (f : Γ.N → X) where
  pts : Finset Γ.N
  rad : pts → ℝ
  rad_pos : ∀ a, 0 < rad a
  compact : ∀ a : pts, Metric.closedBall (plane (chartAt ℂ a.1 a.1)) (rad a) ⊆
    (planeChart a.1 (f ⁻¹' (chartAt V (f a.1)).source)).target
  covers : ∀ z : Γ.N, ∃ a : pts,
    z ∈ (planeChart a.1 (f ⁻¹' (chartAt V (f a.1)).source)).source ∧
    planeChart a.1 (f ⁻¹' (chartAt V (f a.1)).source) z ∈
      Metric.ball (plane (chartAt ℂ a.1 a.1)) (rad a)

theorem exists_frameCover {V X : Type} [NormedAddCommGroup V] [NormedSpace ℝ V]
    [TopologicalSpace X] [ChartedSpace V X] (Γ : NodalCurve) (f : Γ.N → X) (hf : Continuous f) :
    Nonempty (FrameCover V Γ f) := by
  classical
  let O : Γ.N → Set Γ.N := fun x => f ⁻¹' (chartAt V (f x)).source
  have hO : ∀ x, IsOpen (O x) := fun x => (chartAt V (f x)).open_source.preimage hf
  let e : Γ.N → PartialHomeomorph Γ.N PlaneCoord := fun x => planeChart x (O x)
  have hx : ∀ x, x ∈ (e x).source := fun x => by
    show x ∈ (planeChart x (O x)).source
    rw [planeChart_source x (hO x)]
    exact ⟨mem_chart_source ℂ x, mem_chart_source V (f x)⟩
  have hr : ∀ x, ∃ r > 0, Metric.closedBall (e x x) r ⊆ (e x).target := fun x =>
    Metric.nhds_basis_closedBall.mem_iff.1 ((e x).open_target.mem_nhds ((e x).map_source (hx x)))
  choose r hr0 hr1 using hr
  let W : Γ.N → Set Γ.N := fun x => (e x).source ∩ e x ⁻¹' Metric.ball (e x x) (r x)
  have hW : ∀ x, IsOpen (W x) := fun x =>
    (e x).continuousOn.isOpen_inter_preimage (e x).open_source Metric.isOpen_ball
  obtain ⟨s, hs⟩ := isCompact_univ.elim_finite_subcover W hW fun x _ =>
    mem_iUnion.2 ⟨x, hx x, Metric.mem_ball_self (hr0 x)⟩
  refine ⟨⟨s, fun a => r a.1, fun a => hr0 a.1, fun a => hr1 a.1, fun z => ?_⟩⟩
  obtain ⟨x, hxs, hz⟩ := mem_iUnion₂.1 (hs (mem_univ z))
  exact ⟨⟨x, hxs⟩, hz.1, hz.2⟩

namespace FrameCover

section Atlas
variable {V X : Type} [NormedAddCommGroup V] [NormedSpace ℝ V] [TopologicalSpace X]
  [ChartedSpace V X] {Γ : NodalCurve} {f : Γ.N → X} (C : FrameCover V Γ f)

/-- The chart of index `a`. -/
def e (a : C.pts) : PartialHomeomorph Γ.N PlaneCoord :=
  planeChart a.1 (f ⁻¹' (chartAt V (f a.1)).source)

theorem source_eq (hf : Continuous f) (a : C.pts) :
    (C.e a).source = (chartAt ℂ a.1).source ∩ f ⁻¹' (chartAt V (f a.1)).source :=
  planeChart_source _ ((chartAt V (f a.1)).open_source.preimage hf)

theorem mem_chart (hf : Continuous f) (a : C.pts) {z : Γ.N} (hz : z ∈ (C.e a).source) :
    z ∈ (chartAt ℂ a.1).source := by
  rw [C.source_eq hf a] at hz
  exact hz.1

theorem mem_target_chart (hf : Continuous f) (a : C.pts) {z : Γ.N} (hz : z ∈ (C.e a).source) :
    f z ∈ (chartAt V (f a.1)).source := by
  rw [C.source_eq hf a] at hz
  exact hz.2

theorem chart_symm_eq (a : C.pts) (y : PlaneCoord) (hy : y ∈ (C.e a).target) :
    chartAt ℂ a.1 ((C.e a).symm y) = plane.symm y :=
  (chartAt ℂ a.1).right_inv (planeChart_target_subset _ _ hy)

/-- The overlap of two charts in the coordinates of the first. -/
abbrev ov (a b : C.pts) : Set PlaneCoord := ((C.e a).symm.trans (C.e b)).source

theorem isOpen_ov (a b : C.pts) : IsOpen (C.ov a b) :=
  ((C.e a).symm.trans (C.e b)).open_source

theorem ov_domain (hf : Continuous f) {a b : C.pts} {y : PlaneCoord} (hy : y ∈ C.ov a b) :
    plane.symm y ∈
      (chartAt ℂ a.1).target ∩ (chartAt ℂ a.1).symm ⁻¹' (chartAt ℂ b.1).source :=
  ⟨planeChart_target_subset _ _ hy.1, C.mem_chart hf b (z := (C.e a).symm y) hy.2⟩

theorem chg_contDiffOn (hf : Continuous f) (a b : C.pts) :
    ContDiffOn ℝ ∞ (chg (C.e a) (C.e b)) (C.ov a b) := by
  have h : ContDiffOn ℝ ∞ (ht a.1 b.1)
      ((chartAt ℂ a.1).target ∩ (chartAt ℂ a.1).symm ⁻¹' (chartAt ℂ b.1).source) :=
    ((ht_contDiffOn a.1 b.1).restrict_scalars ℝ).of_le le_top
  have hm : MapsTo plane.symm (C.ov a b)
      ((chartAt ℂ a.1).target ∩ (chartAt ℂ a.1).symm ⁻¹' (chartAt ℂ b.1).source) :=
    fun y hy => C.ov_domain hf hy
  exact plane.contDiff.comp_contDiffOn (h.comp plane.symm.contDiff.contDiffOn hm)

theorem fderiv_chg (hf : Continuous f) (a b : C.pts) {y : PlaneCoord} (hy : y ∈ C.ov a b)
    (v : PlaneCoord) :
    fderiv ℝ (chg (C.e a) (C.e b)) y v =
      plane (deriv (ht a.1 b.1) (plane.symm y) * plane.symm v) := by
  have hz := C.ov_domain hf hy
  have hd := ht_hasDerivAt a.1 b.1 hz.1 hz.2
  have hR := hd.hasFDerivAt.restrictScalars ℝ
  have h := (plane.hasFDerivAt (x := ht a.1 b.1 (plane.symm y))).comp y
    (hR.comp y plane.symm.hasFDerivAt)
  have he : chg (C.e a) (C.e b) = plane ∘ (ht a.1 b.1 ∘ plane.symm) := rfl
  rw [he, h.fderiv]
  simp [mul_comm]

/-- The chart system on the normalization. -/
def system (hf : Continuous f) : ChartSystem Γ.N C.pts where
  chart a := (C.e a).toPartialEquiv
  isOpen_target a := (C.e a).open_target
  cover z := by
    obtain ⟨a, ha, -⟩ := C.covers z
    exact ⟨a, ha⟩
  core a := Metric.ball (plane (chartAt ℂ a.1 a.1)) (C.rad a)
  isOpen_core a := Metric.isOpen_ball
  relCompact_core a := by
    have h : closure (Metric.ball (plane (chartAt ℂ a.1 a.1)) (C.rad a)) ⊆
        Metric.closedBall (plane (chartAt ℂ a.1 a.1)) (C.rad a) :=
      Metric.closure_ball_subset_closedBall
    exact ⟨(isCompact_closedBall _ _).of_isClosed_subset isClosed_closure h,
      h.trans (C.compact a)⟩
  core_cover z := by
    obtain ⟨a, ha, hc⟩ := C.covers z
    exact ⟨a, ha, hc⟩
  regularity := 0
  contDiffOn_change a b := (C.chg_contDiffOn hf a b).of_le (by exact_mod_cast le_top)

theorem hasOpenOverlaps (hf : Continuous f) : (C.system hf).HasOpenOverlaps :=
  fun a b => C.isOpen_ov a b

theorem isSmoothAtlas (hf : Continuous f) : (C.system hf).IsSmoothAtlas :=
  fun m a b => (C.chg_contDiffOn hf a b).of_le (by exact_mod_cast le_top)

theorem isHolomorphicAtlas (hf : Continuous f) : (C.system hf).IsHolomorphicAtlas := by
  intro a b y hy
  have hy' : y ∈ C.ov a b := hy
  have h0 : plane.symm (planeDir 0) = 1 := by
    rw [plane_symm_apply]; simp [planeDir]
  have h1 : plane.symm (planeDir 1) = Complex.I := by
    rw [plane_symm_apply]; simp [planeDir]
  have e : (C.system hf).change a b = chg (C.e a) (C.e b) := rfl
  rw [e, C.fderiv_chg hf a b hy', C.fderiv_chg hf a b hy', h0, h1, mul_one]
  simp [plane_apply]

theorem isSeparatedAtlas (hf : Continuous f) : (C.system hf).IsSeparatedAtlas := by
  intro a b
  have ha : Continuous fun p : (C.e a).target × (C.e b).target => (C.e a).symm p.1.1 :=
    ((C.e a).continuousOn_symm.restrict).comp continuous_fst
  have hb : Continuous fun p : (C.e a).target × (C.e b).target => (C.e b).symm p.2.1 :=
    ((C.e b).continuousOn_symm.restrict).comp continuous_snd
  exact isClosed_eq ha hb

/-- Coordinates of the chart are smooth into the normalization. -/
theorem symm_contMDiffOn (a : C.pts) :
    ContMDiffOn 𝓘(ℝ,PlaneCoord) 𝓘(ℝ,ℂ) ∞ (C.e a).symm (C.e a).target := by
  haveI : IsManifold 𝓘(ℝ,ℂ) ∞ Γ.N := Γ.surface.smooth
  have h : ContMDiffOn 𝓘(ℝ,PlaneCoord) 𝓘(ℝ,ℂ) ∞ plane.symm (C.e a).target :=
    plane.symm.contDiff.contMDiff.contMDiffOn
  exact (contMDiffOn_chart_symm (I := 𝓘(ℝ,ℂ)) (x := a.1) (n := ∞)).comp h
    fun y hy => planeChart_target_subset _ _ hy

end Atlas

section CocycleComplex
variable {V X : Type} [NormedAddCommGroup V] [NormedSpace ℝ V] [TopologicalSpace X]
  [ChartedSpace V X] {Γ : NodalCurve} {f : Γ.N → X} (C : FrameCover V Γ f)
  [FiniteDimensional ℝ V] [IsManifold 𝓘(ℝ,V) ∞ X]

/-- The transition of the pullback bundle. -/
def g (a b : C.pts) (z : Γ.N) : Mx V := gm (V := V) (f a.1) (f b.1) (f z)

theorem g_self (hf : Continuous f) (a : C.pts) {z : Γ.N} (hz : z ∈ (C.e a).source) :
    C.g a a z = 1 := gm_self (C.mem_target_chart hf a hz)

theorem g_comp (hf : Continuous f) (a b c : C.pts) {z : Γ.N} (ha : z ∈ (C.e a).source)
    (hb : z ∈ (C.e b).source) (hc : z ∈ (C.e c).source) : C.g b c z * C.g a b z = C.g a c z :=
  gm_comp (C.mem_target_chart hf a ha) (C.mem_target_chart hf b hb) (C.mem_target_chart hf c hc)

theorem g_contDiffOn (hf : ContMDiff 𝓘(ℝ,ℂ) 𝓘(ℝ,V) ∞ f) (a b d : C.pts) :
    ContDiffOn ℝ ∞ (fun y => fun i j => C.g b d ((C.e a).symm y) i j)
      (C.ov a b ∩ C.ov a d) := by
  refine contMDiffOn_iff_contDiffOn.1 ?_
  refine (gm_contMDiffOn (V := V) (f b.1) (f d.1)).comp
    (hf.comp_contMDiffOn ((C.symm_contMDiffOn a).mono fun y hy => hy.1.1)) ?_
  intro y hy
  exact ⟨C.mem_target_chart hf.continuous b hy.1.2, C.mem_target_chart hf.continuous d hy.2.2⟩

theorem self_mem_ov {a : C.pts} {y : PlaneCoord} (hy : y ∈ (C.e a).target) : y ∈ C.ov a a :=
  ⟨hy, (C.e a).map_target hy⟩

theorem g_differentiableAt (hf : ContMDiff 𝓘(ℝ,ℂ) 𝓘(ℝ,V) ∞ f) (a b d : C.pts) {y : PlaneCoord}
    (hy : y ∈ C.ov a b ∩ C.ov a d) (i j : Fin (Module.finrank ℝ V)) :
    DifferentiableAt ℝ (fun w => C.g b d ((C.e a).symm w) i j) y := by
  have h := ((C.g_contDiffOn hf a b d).differentiableOn (by exact_mod_cast le_top)).differentiableAt
    (((C.isOpen_ov a b).inter (C.isOpen_ov a d)).mem_nhds hy)
  exact differentiableAt_pi.1 (differentiableAt_pi.1 h i) j

def cocycle (hf : ContMDiff 𝓘(ℝ,ℂ) 𝓘(ℝ,V) ∞ f) :
    BundleCocycle (C.system hf.continuous) (Fin (Module.finrank ℝ V)) where
  trans := C.g
  trans_self a z hz := C.g_self hf.continuous a hz
  trans_comp a b c z ha hb hc := C.g_comp hf.continuous a b c ha hb hc
  contDiffOn_trans a b :=
    ((C.g_contDiffOn hf a a b).of_le (by exact_mod_cast le_top)).mono fun y hy =>
      have hy' : y ∈ C.ov a b := hy
      ⟨C.self_mem_ov hy'.1, hy'⟩

theorem cocycle_smooth (hf : ContMDiff 𝓘(ℝ,ℂ) 𝓘(ℝ,V) ∞ f) : (C.cocycle hf).IsSmooth := by
  intro m a b
  refine ((C.g_contDiffOn hf a a b).of_le (by exact_mod_cast le_top)).mono fun y hy => ?_
  have hy' : y ∈ C.ov a b := hy
  exact ⟨C.self_mem_ov hy'.1, hy'⟩

/-! #### The complex structure -/

def jm (endo : X → V →L[ℝ] V) (a : C.pts) (z : Γ.N) : Mx V := mat (jl endo (f a.1) (f z))

theorem jm_sq (hf : Continuous f) (endo : X → V →L[ℝ] V) (sq : ∀ x v, endo x (endo x v) = -v)
    (a : C.pts) {z : Γ.N} (hz : z ∈ (C.e a).source) : C.jm endo a z * C.jm endo a z = -1 := by
  unfold jm
  rw [← mat_comp, jl_sq endo sq (C.mem_target_chart hf a hz), mat_neg,
    mat_eq_one (ContinuousLinearMap.id ℝ V) fun _ => rfl]

theorem jm_commute (hf : Continuous f) (endo : X → V →L[ℝ] V) (a b : C.pts) {z : Γ.N}
    (ha : z ∈ (C.e a).source) (hb : z ∈ (C.e b).source) :
    C.g a b z * C.jm endo a z = C.jm endo b z * C.g a b z := by
  unfold g jm gm
  rw [← mat_comp, ← mat_comp,
    jl_cc endo (C.mem_target_chart hf a ha) (C.mem_target_chart hf b hb)]

theorem jm_contDiffOn (hf : ContMDiff 𝓘(ℝ,ℂ) 𝓘(ℝ,V) ∞ f) (endo : X → V →L[ℝ] V)
    (sm : ContMDiff 𝓘(ℝ,V).tangent 𝓘(ℝ,V).tangent ∞
      (fun v : TangentBundle 𝓘(ℝ,V) X => (⟨v.1, endo v.1 v.2⟩ : TangentBundle 𝓘(ℝ,V) X)))
    (a b : C.pts) :
    ContDiffOn ℝ ∞ (fun y => fun i j => C.jm endo b ((C.e a).symm y) i j) (C.ov a b) := by
  refine contMDiffOn_iff_contDiffOn.1 ?_
  refine (jm_contMDiffOn endo sm (f b.1)).comp
    (hf.comp_contMDiffOn ((C.symm_contMDiffOn a).mono fun y hy => hy.1)) ?_
  intro y hy
  exact C.mem_target_chart hf.continuous b hy.2

def complex (hf : ContMDiff 𝓘(ℝ,ℂ) 𝓘(ℝ,V) ∞ f) (endo : X → V →L[ℝ] V)
    (sq : ∀ x v, endo x (endo x v) = -v)
    (sm : ContMDiff 𝓘(ℝ,V).tangent 𝓘(ℝ,V).tangent ∞
      (fun v : TangentBundle 𝓘(ℝ,V) X => (⟨v.1, endo v.1 v.2⟩ : TangentBundle 𝓘(ℝ,V) X))) :
    FibreComplexStructure (C.system hf.continuous) (C.cocycle hf) where
  J a y := C.jm endo a ((C.e a).symm y)
  sq a y hy := C.jm_sq hf.continuous endo sq a ((C.e a).map_target hy)
  smooth m a :=
    ((C.jm_contDiffOn hf endo sm a a).of_le (by exact_mod_cast le_top)).mono
      fun y hy => C.self_mem_ov hy
  commute a b y hy := by
    have hy' : y ∈ C.ov a b := hy
    show C.g a b ((C.e a).symm y) * C.jm endo a ((C.e a).symm y) =
      C.jm endo b ((C.e b).symm (C.e b ((C.e a).symm y))) * C.g a b ((C.e a).symm y)
    have hinv : (C.e b).symm (C.e b ((C.e a).symm y)) = (C.e a).symm y := (C.e b).left_inv hy'.2
    rw [hinv]
    exact C.jm_commute hf.continuous endo a b ((C.e a).map_target hy'.1) hy'.2

end CocycleComplex

end FrameCover

end ImplicitAtlas.Impl.Full.GW.AtlasRegularity.SmoothOrientChart.Banach.Sol.Core.NhdsIndex
end
