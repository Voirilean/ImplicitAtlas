import Mathlib
import VirtualFundamentalClass.Impl.Homology.CompactChartCover
import VirtualFundamentalClass.Impl.Homology.ConvexPointRestriction
import VirtualFundamentalClass.Impl.Homology.RelativeChainNeighborhood

noncomputable section
open CategoryTheory TopCat Bundle AlgebraicTopology Set Filter
open scoped Manifold ContDiff Topology
namespace ImplicitAtlas.Impl.Homology.SurfaceTop

private theorem centeredChart (M : Type) [TopologicalSpace M] [ChartedSpace ℂ M] (x : M) :
    ∃ φ : PartialHomeomorph (VFC.Rn 2) M, 0 ∈ φ.source ∧ φ 0 = x := by
  let e : VFC.Rn 2 ≃L[ℝ] ℂ :=
    (LinearEquiv.ofFinrankEq (R := ℝ) (VFC.Rn 2) ℂ (by simp [VFC.Rn, Complex.finrank_real_complex])).toContinuousLinearEquiv
  let h : VFC.Rn 2 ≃ₜ ℂ := e.toHomeomorph.trans (Homeomorph.addRight ((chartAt ℂ x) x))
  have h0 : h 0 = (chartAt ℂ x) x := by
    change e 0 + (chartAt ℂ x) x = _
    rw [map_zero,zero_add]
  have hx := mem_chart_source ℂ x
  let φ : PartialHomeomorph (VFC.Rn 2) M := h.toPartialHomeomorph.trans (chartAt ℂ x).symm
  refine ⟨φ, ?_, ?_⟩
  · change (0 : VFC.Rn 2) ∈ h.toPartialHomeomorph.source ∩
      h.toPartialHomeomorph ⁻¹' (chartAt ℂ x).target
    refine ⟨mem_univ _, ?_⟩
    change h 0 ∈ (chartAt ℂ x).target
    rw [h0]
    exact (chartAt ℂ x).map_source hx
  · change (chartAt ℂ x).symm (h 0) = x
    rw [h0]
    exact (chartAt ℂ x).left_inv hx

private theorem compactOrientation (M : Type) [TopologicalSpace M] [T2Space M]
    [SecondCountableTopology M] [ChartedSpace ℂ M] (A : Set M) (hA : IsCompact A) :
    VFC.orientationOver 2 A := by
  classical
  have hX := centeredChart M
  choose φ h0 hφ using hX
  have hr : ∀ x : M, ∃ r : ℝ, 0 < r ∧ Metric.closedBall (0 : VFC.Rn 2) r ⊆ (φ x).source := by
    intro x
    obtain ⟨ε,hε,hball⟩ := Metric.isOpen_iff.1 (φ x).open_source 0 (h0 x)
    exact ⟨ε/2,by positivity,(Metric.closedBall_subset_ball (by linarith)).trans hball⟩
  choose r hr0 hrS using hr
  let U : M → Set M := fun x => φ x '' Metric.closedBall (0 : VFC.Rn 2) (r x)
  have hUc : ∀ x, IsCompact (U x) := fun x =>
    (isCompact_closedBall (0 : VFC.Rn 2) (r x)).image_of_continuousOn
      ((φ x).continuousOn.mono (hrS x))
  have hUt : ∀ x, U x ⊆ (φ x).target := by
    rintro x _ ⟨v,hv,rfl⟩
    exact (φ x).map_source (hrS x hv)
  have hUn : ∀ x, U x ∈ 𝓝 x := by
    intro x
    have hopen : IsOpen ((φ x) '' Metric.ball (0 : VFC.Rn 2) (r x)) :=
      (φ x).isOpen_image_of_subset_source Metric.isOpen_ball
        (Metric.ball_subset_closedBall.trans (hrS x))
    refine Filter.mem_of_superset (hopen.mem_nhds ⟨0,Metric.mem_ball_self (hr0 x),hφ x⟩) ?_
    exact Set.image_subset _ Metric.ball_subset_closedBall
  obtain ⟨t, -, hcov⟩ := hA.elim_nhds_subcover U (fun x _ => hUn x)
  let D : M → Set M := fun x => A ∩ U x
  have heq : (⋃ x ∈ t, D x) = A := by
    ext y
    simp only [Set.mem_iUnion,D,Set.mem_inter_iff]
    constructor
    · rintro ⟨x,hx,hy,_⟩
      exact hy
    · intro hy
      obtain ⟨x,hx,he⟩ := Set.mem_iUnion₂.mp (hcov hy)
      exact ⟨x,hx,hy,he⟩
  rw [← heq]
  exact VFC.orientationOver_biUnion_chart 2 (centeredChart M) t D
    (fun x => ⟨hA.inter_right (hUc x).isClosed,φ x,Set.inter_subset_right.trans (hUt x)⟩)

/-- On a small chart ball, equality of germs at any point propagates to every
point of that ball by excision and the convex relative restriction theorem. -/
private theorem localBackward (M : Type) [TopologicalSpace M] [T2Space M]
    [ChartedSpace ℂ M] (z w : (VFC.CQ M).X 2) (hz : VFC.cycleOver Set.univ z)
    (hw : VFC.cycleOver Set.univ w) (x : M) :
    ∃ U : Set M, IsOpen U ∧ x ∈ U ∧
      ∀ y ∈ U, VFC.sameOver {y} z w → VFC.sameOver {x} z w := by
  obtain ⟨φ,h₀,hφ⟩ := centeredChart M x
  obtain ⟨ε,hε,hball⟩ := Metric.isOpen_iff.1 φ.open_source 0 h₀
  let r := ε/2
  have hr : 0 < r := by unfold r; positivity
  let A := Metric.closedBall (0 : VFC.Rn 2) r
  let U := φ '' Metric.ball (0 : VFC.Rn 2) r
  let B := φ '' A
  have hAs : A ⊆ φ.source := (Metric.closedBall_subset_ball (by dsimp [r]; linarith)).trans hball
  have hAc : IsCompact A := isCompact_closedBall _ _
  have hBc : IsClosed B := (hAc.image_of_continuousOn (φ.continuousOn.mono hAs)).isClosed
  have hUo : IsOpen U := φ.isOpen_image_of_subset_source Metric.isOpen_ball
    (Metric.ball_subset_closedBall.trans hAs)
  have hxU : x ∈ U := ⟨0,Metric.mem_ball_self hr,hφ⟩
  have hUB : U ⊆ B := Set.image_subset _ Metric.ball_subset_closedBall
  let i : C(↥φ.source, VFC.Rn 2) := ⟨Subtype.val,continuous_subtype_val⟩
  have hi : Topology.IsOpenEmbedding i := φ.open_source.isOpenEmbedding_subtypeVal
  let f : C(↥φ.source, M) :=
    ⟨fun v => φ v.1,φ.continuousOn.comp_continuous continuous_subtype_val (fun v => v.2)⟩
  have hf : Topology.IsOpenEmbedding f :=
    φ.open_target.isOpenEmbedding_subtypeVal.comp φ.toHomeomorphSourceTarget.isOpenEmbedding
  have hBr : B ⊆ Set.range f := by
    rintro y ⟨v,hv,rfl⟩
    exact ⟨⟨v,hAs hv⟩,rfl⟩
  have hAr : A ⊆ Set.range i := fun v hv => ⟨⟨v,hAs hv⟩,rfl⟩
  have hpre : i ⁻¹' A = f ⁻¹' B := by
    ext v
    constructor
    · intro hv
      exact ⟨v.val,hv,rfl⟩
    · rintro ⟨a,ha,he⟩
      have h := φ.injOn (hAs ha) v.property he
      change v.val ∈ A
      rwa [← h]
  obtain ⟨z',hz',hsz⟩ := VFC.ChartExc.excise hf hBc hBr (Set.subset_univ _) z hz
  obtain ⟨w',hw',hsw⟩ := VFC.ChartExc.excise hf hBc hBr (Set.subset_univ _) w hw
  have hzA : VFC.cycleOver A (VFC.onChains 2 i z') := by
    apply (VFC.ChartExc.cycleOver_map_iff hi.injective A z').2
    rwa [hpre]
  have hwA : VFC.cycleOver A (VFC.onChains 2 i w') := by
    apply (VFC.ChartExc.cycleOver_map_iff hi.injective A w').2
    rwa [hpre]
  refine ⟨U,hUo,hxU,?_⟩
  intro y hy hsame
  obtain ⟨v,hv,rfl⟩ := hy
  have hvA : v ∈ A := Metric.ball_subset_closedBall hv
  let v' : ↥φ.source := ⟨v,hAs hvA⟩
  have hyB : f v' ∈ B := ⟨v,hvA,rfl⟩
  have hyEq : VFC.sameOver {f v'} z w := hsame
  have hzpt := VFC.sameOver_restrict_subset (Set.singleton_subset_iff.2 hyB) _ _ hsz
  have hwpt := VFC.sameOver_restrict_subset (Set.singleton_subset_iff.2 hyB) _ _ hsw
  let eqy := VFC.sameOver_equiv_rel (q := 2) {f v'}
  have hloc : VFC.sameOver {v'} z' w' :=
    (VFC.ChartExc.sameOver_pt_iff hf v' z' w').mp
      (eqy.trans hzpt (eqy.trans hyEq (eqy.symm hwpt)))
  have hlocA : VFC.sameOver {v} (VFC.onChains 2 i z') (VFC.onChains 2 i w') :=
    (VFC.ChartExc.sameOver_pt_iff hi v' z' w').mpr hloc
  have hAA := (VFC.convex_point_restriction 2 A hAc (convex_closedBall _ _) v hvA 2).1
      _ _ hzA hwA hlocA
  have hpreA := VFC.ChartExc.inject hi hAc.isClosed hAr z' w' hAA
  rw [hpre] at hpreA
  have hB := VFC.ChartExc.sameOver_map hf.injective B hpreA
  let eqB := VFC.sameOver_equiv_rel (q := 2) B
  have hzw := eqB.trans (eqB.symm hsz) (eqB.trans hB hsw)
  exact VFC.sameOver_restrict_subset (Set.singleton_subset_iff.2 (hUB hxU)) z w hzw

theorem surface_relative_geometry :
    ∀ (M : Type) [TopologicalSpace M] [T2Space M] [SecondCountableTopology M] [ChartedSpace ℂ M]
      [IsManifold 𝓘(ℂ, ℂ) ω M],
    (∀ A : Set M, IsCompact A → VFC.orientationOver 2 A) ∧
    (ConnectedSpace M →
      ∀ z w : (VFC.CQ M).X 2, VFC.cycleOver Set.univ z → VFC.cycleOver Set.univ w →
        ∀ x : M, VFC.sameOver {x} z w → ∀ y : M, VFC.sameOver {y} z w) := by
  intro M _ _ _ _ _
  refine ⟨compactOrientation M,?_⟩
  intro hconn z w hz hw x hx
  letI : ConnectedSpace M := hconn
  let P : Set M := {y | VFC.sameOver {y} z w}
  have hPo : IsOpen P := isOpen_iff_mem_nhds.mpr fun y hy => by
    obtain ⟨U,hU,hyU,hstep⟩ := (VFC.relativeChain_neighborhood {y} isCompact_singleton 2 z w).2 hy
    have hy' : y ∈ U := hyU (mem_singleton y)
    exact Filter.mem_of_superset (hU.mem_nhds hy') fun t ht =>
      hstep {t} (Set.singleton_subset_iff.2 ht)
  have hPco : IsOpen Pᶜ := isOpen_iff_mem_nhds.mpr fun y hy => by
    obtain ⟨U,hU,hyU,hstep⟩ := localBackward M z w hz hw y
    exact Filter.mem_of_superset (hU.mem_nhds hyU) fun t ht h' => hy (hstep t ht h')
  have hPc : IsClosed P := by simpa only [compl_compl] using isClosed_compl_iff.mpr hPco
  have hP : IsClopen P := ⟨hPc,hPo⟩
  have hPuniv : P = Set.univ := hP.eq_univ ⟨x,hx⟩
  intro y
  show y ∈ P
  rw [hPuniv]
  exact mem_univ _

end ImplicitAtlas.Impl.Homology.SurfaceTop
