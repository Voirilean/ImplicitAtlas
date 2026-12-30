import Mathlib

/-!
# Connected-component topology and open submanifold structure

For a compact topological manifold `X` modeled on a real normed space `E`, every connected
component is clopen, `ConnectedComponents X` is finite, and each component inherits the open
submanifold structure, compactness, Hausdorffness, and connectedness.
-/

noncomputable section
open scoped Classical Manifold Topology ContDiff
open Set Filter TopologicalSpace

namespace ImplicitAtlas.Impl.Full.XP.Completion.HamiltonianFloer.Components

section LocalConnectedness

variable {X : Type} [TopologicalSpace X]

/-- Any manifold modeled on a real normed space is locally connected. -/
theorem locallyConnectedSpace_of_chartedSpace (E : Type) [NormedAddCommGroup E] [NormedSpace ℝ E]
    [ChartedSpace E X] : LocallyConnectedSpace X := by
  refine ⟨fun x => Filter.hasBasis_iff.mpr fun u => ⟨fun hu => ?_, ?_⟩⟩
  · let e := chartAt E x
    have hx : x ∈ e.source := mem_chart_source E x
    have hex : e x ∈ e.target := mem_chart_target E x
    have h1 : u ∩ e.source ∈ 𝓝 x := Filter.inter_mem hu (e.open_source.mem_nhds hx)
    have h2 : e.symm ⁻¹' (u ∩ e.source) ∈ 𝓝 (e x) := by
      have hc : ContinuousAt e.symm (e x) := e.continuousAt_symm hex
      rw [← e.left_inv hx] at h1
      exact hc.preimage_mem_nhds h1
    have h3 : e.symm ⁻¹' (u ∩ e.source) ∩ e.target ∈ 𝓝 (e x) :=
      Filter.inter_mem h2 (e.open_target.mem_nhds hex)
    obtain ⟨r, hr, hball⟩ := Metric.mem_nhds_iff.mp h3
    have hBsub : Metric.ball (e x) r ⊆ e.target := hball.trans Set.inter_subset_right
    refine ⟨e.symm '' Metric.ball (e x) r, ⟨?_, ?_, ?_⟩, ?_⟩
    · have heq : e.symm '' Metric.ball (e x) r = e.source ∩ e ⁻¹' Metric.ball (e x) r := by
        ext y
        constructor
        · rintro ⟨z, hz, rfl⟩
          refine ⟨e.map_target (hBsub hz), ?_⟩
          simpa only [Set.mem_preimage, e.right_inv (hBsub hz)] using hz
        · rintro ⟨hy, hye⟩
          exact ⟨e y, hye, e.left_inv hy⟩
      rw [heq]
      exact e.continuousOn_toFun.isOpen_inter_preimage e.open_source Metric.isOpen_ball
    · exact ⟨e x, Metric.mem_ball_self hr, e.left_inv hx⟩
    · exact ((convex_ball (e x) r).isConnected (Metric.nonempty_ball.mpr hr)).image
        e.symm (e.continuousOn_symm.mono hBsub)
    · rintro y ⟨z, hz, rfl⟩
      exact (hball hz).1.1
  · rintro ⟨v, ⟨hv_open, hxv, _⟩, hvu⟩
    exact Filter.mem_of_superset (hv_open.mem_nhds hxv) hvu

/-- Underlying set of a connected component indexed by `ConnectedComponents X`. -/
def compSet (c : ConnectedComponents X) : Set X :=
  (fun x : X => (x : ConnectedComponents X)) ⁻¹' {c}

theorem compSet_mk (x : X) : compSet (x : ConnectedComponents X) = connectedComponent x :=
  connectedComponents_preimage_singleton

theorem compSet_isClosed (c : ConnectedComponents X) : IsClosed (compSet c) := by
  obtain ⟨x, rfl⟩ := ConnectedComponents.surjective_coe c
  rw [compSet_mk]
  exact isClosed_connectedComponent

theorem compSet_isOpen (E : Type) [NormedAddCommGroup E] [NormedSpace ℝ E] [ChartedSpace E X]
    (c : ConnectedComponents X) : IsOpen (compSet c) := by
  haveI : LocallyConnectedSpace X := locallyConnectedSpace_of_chartedSpace E
  obtain ⟨x, rfl⟩ := ConnectedComponents.surjective_coe c
  rw [compSet_mk]
  exact isOpen_connectedComponent

theorem compSet_isConnected (c : ConnectedComponents X) : IsConnected (compSet c) := by
  obtain ⟨x, rfl⟩ := ConnectedComponents.surjective_coe c
  rw [compSet_mk]
  exact isConnected_connectedComponent

theorem compSet_pairwise_disjoint :
    Pairwise (fun i j : ConnectedComponents X => Disjoint (compSet i) (compSet j)) := by
  intro i j hij
  rw [Set.disjoint_left]
  intro x hi hj
  exact hij (hi.symm.trans hj)

theorem compSet_iUnion : (⋃ c : ConnectedComponents X, compSet c) = Set.univ :=
  Set.eq_univ_of_forall fun x => Set.mem_iUnion.mpr ⟨(x : ConnectedComponents X), rfl⟩

/-- A compact manifold modeled on a real normed space has finitely many connected components. -/
theorem finite_connectedComponents (E : Type) [NormedAddCommGroup E] [NormedSpace ℝ E]
    [ChartedSpace E X] [CompactSpace X] : Finite (ConnectedComponents X) := by
  obtain ⟨s, hs⟩ := isCompact_univ.elim_finite_subcover (compSet (X := X))
    (compSet_isOpen E) (by rw [compSet_iUnion])
  have hall : ∀ c : ConnectedComponents X, c ∈ s := by
    intro c
    obtain ⟨x, hx⟩ := (compSet_isConnected c).nonempty
    have hmem : x ∈ ⋃ d ∈ s, compSet d := hs (Set.mem_univ x)
    rcases Set.mem_iUnion₂.mp hmem with ⟨d, hds, hxd⟩
    have hcd : c = d := by
      change (x : ConnectedComponents X) = c at hx
      change (x : ConnectedComponents X) = d at hxd
      exact hx.symm.trans hxd
    exact hcd ▸ hds
  exact Set.finite_univ_iff.mp (s.finite_toSet.subset fun c _ => hall c)

/-- Each connected component as an open set of `X`. -/
def compOpen (E : Type) [NormedAddCommGroup E] [NormedSpace ℝ E] [ChartedSpace E X]
    (c : ConnectedComponents X) : Opens X :=
  ⟨compSet c, compSet_isOpen E c⟩

/-- The carrier type of component `c`, inheriting the open-submanifold structure. -/
abbrev Piece (E : Type) [NormedAddCommGroup E] [NormedSpace ℝ E] [ChartedSpace E X]
    (c : ConnectedComponents X) : Type :=
  ↥(compOpen E c)

theorem piece_connected (E : Type) [NormedAddCommGroup E] [NormedSpace ℝ E] [ChartedSpace E X]
    (c : ConnectedComponents X) : ConnectedSpace (Piece E c) :=
  isConnected_iff_connectedSpace.mp (compSet_isConnected c)

theorem piece_compact (E : Type) [NormedAddCommGroup E] [NormedSpace ℝ E] [ChartedSpace E X]
    [CompactSpace X] (c : ConnectedComponents X) :
    CompactSpace (Piece E c) :=
  isCompact_iff_compactSpace.mp (compSet_isClosed c).isCompact

/-- Continuous inclusion of a connected component into `X`. -/
def compIncl (E : Type) [NormedAddCommGroup E] [NormedSpace ℝ E] [ChartedSpace E X]
    (c : ConnectedComponents X) : C(Piece E c, X) :=
  ⟨Subtype.val, continuous_subtype_val⟩

/-- Topological homeomorphism between `X` and the disjoint union of its connected components. -/
def compDecomposition (E : Type) [NormedAddCommGroup E] [NormedSpace ℝ E] [ChartedSpace E X] :
    X ≃ₜ Σ c : ConnectedComponents X, Piece E c where
  toFun x := ⟨(x : ConnectedComponents X), ⟨x, rfl⟩⟩
  invFun p := p.2.val
  left_inv _ := rfl
  right_inv := by
    rintro ⟨c, ⟨x, hx⟩⟩
    change (x : ConnectedComponents X) = c at hx
    subst hx
    rfl
  continuous_toFun := by
    rw [continuous_iff_continuousAt]
    intro x
    let c : ConnectedComponents X := (x : ConnectedComponents X)
    have hU : compSet c ∈ 𝓝 x := (compSet_isOpen E c).mem_nhds rfl
    have hev : (fun y : X => (⟨(y : ConnectedComponents X), ⟨y, rfl⟩⟩ :
        Σ d : ConnectedComponents X, Piece E d)) =ᶠ[𝓝 x]
        fun y => if hy : y ∈ compSet c then ⟨c, ⟨y, hy⟩⟩ else ⟨c, ⟨x, rfl⟩⟩ := by
      filter_upwards [hU] with y hy
      rw [dif_pos hy]
      have hmk : ∀ (d : ConnectedComponents X) (hd : (y : ConnectedComponents X) = d),
          (⟨(y : ConnectedComponents X), ⟨y, rfl⟩⟩ :
            Σ e : ConnectedComponents X, Piece E e) = ⟨d, ⟨y, hd⟩⟩ := by
        rintro _ rfl
        rfl
      exact hmk c hy
    have hcont : ContinuousAt
        (fun y : X => if hy : y ∈ compSet c then (⟨c, ⟨y, hy⟩⟩ :
          Σ d : ConnectedComponents X, Piece E d) else ⟨c, ⟨x, rfl⟩⟩) x := by
      have hsub : ContinuousOn
          (fun y : X => if hy : y ∈ compSet c then (⟨c, ⟨y, hy⟩⟩ :
            Σ d : ConnectedComponents X, Piece E d) else ⟨c, ⟨x, rfl⟩⟩) (compSet c) := by
        rw [continuousOn_iff_continuous_restrict]
        have h1 : Continuous (fun p : Piece E c =>
            (⟨c, p⟩ : Σ d : ConnectedComponents X, Piece E d)) := continuous_sigmaMk
        refine h1.congr ?_
        rintro ⟨y, hy⟩
        change y ∈ compSet c at hy
        simp only [Set.restrict_apply, dif_pos hy]
      exact hsub.continuousAt hU
    exact hcont.congr hev.symm
  continuous_invFun := continuous_sigma fun _ => continuous_subtype_val

theorem compIncl_actual (E : Type) [NormedAddCommGroup E] [NormedSpace ℝ E] [ChartedSpace E X]
    (c : ConnectedComponents X) (p : Piece E c) :
    compIncl E c p = (compDecomposition E).symm ⟨c, p⟩ := rfl

theorem compIncl_range (E : Type) [NormedAddCommGroup E] [NormedSpace ℝ E] [ChartedSpace E X]
    (c : ConnectedComponents X) (p : Piece E c) :
    Set.range (compIncl E c) = connectedComponent (compIncl E c p) := by
  have hp : ((p.val : X) : ConnectedComponents X) = c := p.property
  change Set.range (compIncl E c) = connectedComponent p.val
  rw [← compSet_mk, hp]
  ext x
  constructor
  · rintro ⟨q, rfl⟩
    exact q.property
  · intro hx
    exact ⟨⟨x, hx⟩, rfl⟩

end LocalConnectedness

section OpenSubmanifold

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {X : Type} [TopologicalSpace X] [ChartedSpace E X]

/-- Smoothness of the open component inclusion. -/
theorem compIncl_smooth [IsManifold 𝓘(ℝ, E) ∞ X] (c : ConnectedComponents X) :
    ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, E) ∞ (compIncl E c) :=
  contMDiff_subtype_val

/-- The extended chart target on an open component is contained in the ambient target. -/
theorem extChartAt_piece_target_subset (c : ConnectedComponents X) (p : Piece E c) :
    (extChartAt 𝓘(ℝ, E) p).target ⊆ (extChartAt 𝓘(ℝ, E) p.val).target := by
  intro y hy
  have hmem : y ∈ (chartAt E p).target := by
    simpa only [extChartAt, PartialHomeomorph.extend_target, modelWithCornersSelf_coe_symm,
      Set.preimage_id, modelWithCornersSelf_coe, Set.range_id, Set.inter_univ] using hy
  have hne : Nonempty (Piece E c) := ⟨p⟩
  have hmem' : y ∈ ((chartAt E p.val).subtypeRestr hne).target := hmem
  unfold PartialHomeomorph.subtypeRestr at hmem'
  have hsub : y ∈ (chartAt E p.val).target := hmem'.1
  simpa only [extChartAt, PartialHomeomorph.extend_target, modelWithCornersSelf_coe_symm,
    Set.preimage_id, modelWithCornersSelf_coe, Set.range_id, Set.inter_univ] using hsub

theorem extChartAt_piece_isOpen_target (c : ConnectedComponents X) (p : Piece E c) :
    IsOpen (extChartAt 𝓘(ℝ, E) p).target :=
  isOpen_extChartAt_target p

theorem extChartAt_ambient_isOpen_target (x : X) :
    IsOpen (extChartAt 𝓘(ℝ, E) x).target :=
  isOpen_extChartAt_target x

theorem extChartAt_piece_symm_val (c : ConnectedComponents X) (p : Piece E c)
    {y : E} (hy : y ∈ (extChartAt 𝓘(ℝ, E) p).target) :
    ((extChartAt 𝓘(ℝ, E) p).symm y : X) = (extChartAt 𝓘(ℝ, E) p.val).symm y := by
  have hy' : y ∈ (chartAt E p).target := by
    simpa only [extChartAt, PartialHomeomorph.extend_target, modelWithCornersSelf_coe_symm,
      Set.preimage_id, modelWithCornersSelf_coe, Set.range_id, Set.inter_univ] using hy
  let q : Piece E c := (chartAt E p).symm y
  have hq_src : q ∈ (chartAt E p).source := (chartAt E p).map_target hy'
  have hne : Nonempty (Piece E c) := ⟨p⟩
  have hq_src' : q ∈ ((chartAt E p.val).subtypeRestr hne).source := hq_src
  unfold PartialHomeomorph.subtypeRestr at hq_src'
  have hq_val_src : q.val ∈ (chartAt E p.val).source := hq_src'.2
  have hq_eq : (chartAt E p.val) q.val = y := (chartAt E p).right_inv hy'
  change q.val = (chartAt E p.val).symm y
  exact ((chartAt E p.val).left_inv hq_val_src).symm.trans
    (congrArg (chartAt E p.val).symm hq_eq)

theorem extChartAt_piece_toFun (c : ConnectedComponents X) (p : Piece E c)
    (q : Piece E c) :
    extChartAt 𝓘(ℝ, E) p q = extChartAt 𝓘(ℝ, E) p.val q.val := rfl

/-- The derivative of the open component inclusion is the identity on the model tangent space. -/
theorem mfderiv_compIncl [IsManifold 𝓘(ℝ, E) ∞ X] (c : ConnectedComponents X)
    (p : Piece E c) :
    mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) (compIncl E c) p = ContinuousLinearMap.id ℝ E := by
  have hd : MDifferentiableAt 𝓘(ℝ, E) 𝓘(ℝ, E) (compIncl E c) p :=
    (compIncl_smooth c).mdifferentiableAt (by simp)
  have hev : writtenInExtChartAt 𝓘(ℝ, E) 𝓘(ℝ, E) p (compIncl E c) =ᶠ[𝓝 (extChartAt 𝓘(ℝ, E) p p)]
      id := by
    have hmem : (extChartAt 𝓘(ℝ, E) p).target ∈ 𝓝 (extChartAt 𝓘(ℝ, E) p p) :=
      (extChartAt_piece_isOpen_target c p).mem_nhds (mem_extChartAt_target p)
    filter_upwards [hmem] with y hy
    change extChartAt 𝓘(ℝ, E) p.val ((extChartAt 𝓘(ℝ, E) p).symm y : X) = y
    rw [extChartAt_piece_symm_val c p hy]
    exact (extChartAt 𝓘(ℝ, E) p.val).right_inv (extChartAt_piece_target_subset c p hy)
  rw [mfderiv, if_pos hd]
  simp only [modelWithCornersSelf_coe, Set.range_id, fderivWithin_univ]
  rw [hev.fderiv_eq, fderiv_id]

/-- Pullback of `MDifferentiableAt` into an open component. -/
theorem mdifferentiableAt_piece_iff {E' : Type} [NormedAddCommGroup E'] [NormedSpace ℝ E']
    {H' : Type} [TopologicalSpace H'] {I' : ModelWithCorners ℝ E' H'}
    {Y : Type} [TopologicalSpace Y] [ChartedSpace H' Y]
    (c : ConnectedComponents X) {f : Y → Piece E c} {y : Y} :
    MDifferentiableAt I' 𝓘(ℝ, E) f y ↔
      MDifferentiableAt I' 𝓘(ℝ, E) (fun z => (f z : X)) y := by
  constructor
  · intro h
    exact ⟨tendsto_subtype_rng.mp h.1, h.2⟩
  · intro h
    exact ⟨tendsto_subtype_rng.mpr h.1, h.2⟩

/-- Pullback of `ContMDiffOn` into an open component. -/
theorem contMDiffOn_piece_iff {E' : Type} [NormedAddCommGroup E'] [NormedSpace ℝ E']
    {H' : Type} [TopologicalSpace H'] {I' : ModelWithCorners ℝ E' H'}
    {Y : Type} [TopologicalSpace Y] [ChartedSpace H' Y]
    (c : ConnectedComponents X) {f : Y → Piece E c} {s : Set Y} :
    ContMDiffOn I' 𝓘(ℝ, E) ∞ f s ↔
      ContMDiffOn I' 𝓘(ℝ, E) ∞ (fun z => (f z : X)) s := by
  constructor
  · intro h y hy
    have hy' := h y hy
    rw [contMDiffWithinAt_iff] at hy' ⊢
    exact ⟨tendsto_subtype_rng.mp hy'.1, hy'.2⟩
  · intro h y hy
    have hy' := h y hy
    rw [contMDiffWithinAt_iff] at hy' ⊢
    exact ⟨tendsto_subtype_rng.mpr hy'.1, hy'.2⟩

/-- Pullback of `ContMDiff` into an open component. -/
theorem contMDiff_piece_iff {E' : Type} [NormedAddCommGroup E'] [NormedSpace ℝ E']
    {H' : Type} [TopologicalSpace H'] {I' : ModelWithCorners ℝ E' H'}
    {Y : Type} [TopologicalSpace Y] [ChartedSpace H' Y]
    (c : ConnectedComponents X) {f : Y → Piece E c} :
    ContMDiff I' 𝓘(ℝ, E) ∞ f ↔
      ContMDiff I' 𝓘(ℝ, E) ∞ (fun z => (f z : X)) := by
  simp only [← contMDiffOn_univ, contMDiffOn_piece_iff]

end OpenSubmanifold

end ImplicitAtlas.Impl.Full.XP.Completion.HamiltonianFloer.Components
end
