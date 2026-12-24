import ImplicitAtlas.Impl.Full.EL.SobolevChartCalculus.ChartChange

/-!
# Geometry of the chart changes between two smooth normalized atlases

Pardon, arXiv:1309.2370v6, §B.4 and Remark C.4.2: the Sobolev spaces do not depend on the chosen
charts and trivializations.  This file collects the point-set and measure-theoretic facts about
the changes of charts which that comparison uses; no norm estimate is made here.
-/

noncomputable section

namespace ImplicitAtlas.Impl.Full.XP.TerminalAnalysis.RecoveredFredholm.SectionAtlas.ChartGeometry

open ImplicitAtlas.Full.EL ImplicitAtlas.Full.EL.Impl.SobolevChartCalculus
open MeasureTheory
open scoped ENNReal Topology

variable {Surf A B ι : Type*} [TopologicalSpace Surf]

/-- The change from the chart `a` of `S` to the chart `b` of `R` and its inverse are smooth. -/
structure IsSmoothChange (S : ChartSystem Surf A) (R : ChartSystem Surf B) (a : A) (b : B) :
    Prop where
  change_smooth : ∀ r : ℕ, ContDiffOn ℝ r (fun y => R.chart b ((S.chart a).symm y))
    ((S.chart a).symm.trans (R.chart b)).source
  inv_smooth : ∀ r : ℕ, ContDiffOn ℝ r (fun z => S.chart a ((R.chart b).symm z))
    ((R.chart b).symm.trans (S.chart a)).source

/-- The coordinates for the chart `b` of `R` of the points whose `a`-coordinates lie in the core
of the chart `a` of `S`. -/
def coreChangeSet (S : ChartSystem Surf A) (R : ChartSystem Surf B) (a : A) (b : B) :
    Set PlaneCoord :=
  {z | z ∈ (R.chart b).target ∧ (R.chart b).symm z ∈ (S.chart a).source ∧
    S.chart a ((R.chart b).symm z) ∈ S.core a}

theorem isSmoothChange_swap {S : ChartSystem Surf A} {R : ChartSystem Surf B} {a : A} {b : B}
    (h : IsSmoothChange S R a b) : IsSmoothChange R S b a :=
  ⟨h.inv_smooth, h.change_smooth⟩

theorem isSmoothChange_self [Fintype ι] [DecidableEq ι] (S : ChartSystem Surf A)
    (T : BundleCocycle S ι) (hS : SmoothNormalizedAtlas S T) (a b : A) :
    IsSmoothChange S S a b :=
  ⟨(hS.2 a b).1, (hS.2 b a).1⟩

theorem chartChange_inv (S : ChartSystem Surf A) (R : ChartSystem Surf B) (a : A) (b : B)
    {y : PlaneCoord} (hy : y ∈ ((S.chart a).symm.trans (R.chart b)).source) :
    S.chart a ((R.chart b).symm (R.chart b ((S.chart a).symm y))) = y ∧
      R.chart b ((S.chart a).symm y) ∈ ((R.chart b).symm.trans (S.chart a)).source := by
  simp only [PartialEquiv.trans_source, PartialEquiv.symm_source, Set.mem_inter_iff,
    Set.mem_preimage] at hy ⊢
  obtain ⟨h1, h2⟩ := hy
  have e : (R.chart b).symm (R.chart b ((S.chart a).symm y)) = (S.chart a).symm y :=
    (R.chart b).left_inv h2
  refine ⟨?_, (R.chart b).map_source h2, ?_⟩
  · rw [e]
    exact (S.chart a).right_inv h1
  · rw [e]
    exact (S.chart a).map_target h1

theorem isOpen_changeDomain [Fintype ι] [DecidableEq ι] (S : ChartSystem Surf A)
    (T : BundleCocycle S ι) (hS : SmoothNormalizedAtlas S T) (R : ChartSystem Surf B)
    (U : BundleCocycle R ι) (hR : SmoothNormalizedAtlas R U) (a : A) (b : B) :
    IsOpen ((S.chart a).symm.trans (R.chart b)).source := by
  rw [PartialEquiv.trans_source, PartialEquiv.symm_source]
  exact (hS.1 a).2.2.isOpen_inter_preimage (S.isOpen_target a) (hR.1 b).1

theorem exists_changeIntoCore (S : ChartSystem Surf A) (a : A) {y : PlaneCoord}
    (hy : y ∈ (S.chart a).target) :
    ∃ b : A, y ∈ ((S.chart a).symm.trans (S.chart b)).source ∧
      S.chart b ((S.chart a).symm y) ∈ S.core b := by
  obtain ⟨b, hb, hc⟩ := S.core_cover ((S.chart a).symm y)
  refine ⟨b, ?_, hc⟩
  rw [PartialEquiv.trans_source, PartialEquiv.symm_source]
  exact ⟨hy, hb⟩

theorem change_hasSmoothChartInverse [Fintype ι] [DecidableEq ι] (S : ChartSystem Surf A)
    (T : BundleCocycle S ι) (hS : SmoothNormalizedAtlas S T) (R : ChartSystem Surf B)
    (U : BundleCocycle R ι) (hR : SmoothNormalizedAtlas R U) {a : A} {b : B}
    (h : IsSmoothChange S R a b) (O : Set PlaneCoord) (hO : IsOpen O)
    (hOsub : O ⊆ ((S.chart a).symm.trans (R.chart b)).source) :
    HasSmoothChartInverse O (fun y => R.chart b ((S.chart a).symm y)) := by
  have himage : (fun y => R.chart b ((S.chart a).symm y)) '' O =
      ((R.chart b).symm.trans (S.chart a)).source ∩
        (fun z => S.chart a ((R.chart b).symm z)) ⁻¹' O := by
    ext z
    constructor
    · rintro ⟨y, hy, rfl⟩
      have h' := chartChange_inv S R a b (hOsub hy)
      refine ⟨h'.2, ?_⟩
      rw [Set.mem_preimage, h'.1]
      exact hy
    · rintro ⟨hz, hzO⟩
      exact ⟨_, hzO, (chartChange_inv R S b a hz).1⟩
  have hsub : (fun y => R.chart b ((S.chart a).symm y)) '' O ⊆
      ((R.chart b).symm.trans (S.chart a)).source := by
    rw [himage]
    exact Set.inter_subset_left
  refine ⟨?_, fun z => S.chart a ((R.chart b).symm z), fun r => (h.inv_smooth r).mono hsub, ?_⟩
  · rw [himage]
    exact (h.inv_smooth 0).continuousOn.isOpen_inter_preimage
      (isOpen_changeDomain R U hR S T hS b a) hO
  · intro y hy
    exact (chartChange_inv S R a b (hOsub hy)).1

theorem change_ae (S : ChartSystem Surf A) (R : ChartSystem Surf B) {a : A} {b : B}
    (h : IsSmoothChange S R a b) {α : Type*} (V W : Set PlaneCoord) (hW : IsOpen W)
    (hWsub : W ⊆ ((S.chart a).symm.trans (R.chart b)).source)
    (hm : Set.MapsTo (fun y => R.chart b ((S.chart a).symm y)) W V) (f g : PlaneCoord → α)
    (hfg : f =ᵐ[volume.restrict V] g) :
    (fun y => f (R.chart b ((S.chart a).symm y))) =ᵐ[volume.restrict W]
      (fun y => g (R.chart b ((S.chart a).symm y))) := by
  obtain ⟨N, hN, hNm, hN0⟩ := exists_measurable_superset_of_null (ae_iff.mp hfg)
  rw [Measure.restrict_apply hNm] at hN0
  let E := N ∩ V ∩ ((R.chart b).symm.trans (S.chart a)).source
  have hE : volume E = 0 := measure_mono_null Set.inter_subset_left hN0
  have hd : DifferentiableOn ℝ (fun z => S.chart a ((R.chart b).symm z)) E :=
    ((h.inv_smooth 1).differentiableOn (by norm_num)).mono Set.inter_subset_right
  have h0 := addHaar_image_eq_zero_of_differentiableOn_of_addHaar_eq_zero volume hd hE
  rw [Filter.EventuallyEq, ae_iff, Measure.restrict_apply' hW.measurableSet]
  refine measure_mono_null ?_ h0
  rintro y ⟨hne, hy⟩
  have h' := chartChange_inv S R a b (hWsub hy)
  exact ⟨R.chart b ((S.chart a).symm y), ⟨⟨hN hne, hm hy⟩, h'.2⟩, h'.1⟩

theorem isOpen_coreChangeSet [Fintype ι] [DecidableEq ι] (S : ChartSystem Surf A)
    (T : BundleCocycle S ι) (hS : SmoothNormalizedAtlas S T) (R : ChartSystem Surf B)
    (U : BundleCocycle R ι) (hR : SmoothNormalizedAtlas R U) (a : A) (b : B) :
    IsOpen (coreChangeSet S R a b) := by
  have e : coreChangeSet S R a b = ((R.chart b).symm.trans (S.chart a)).source ∩
      (fun z => S.chart a ((R.chart b).symm z)) ⁻¹' S.core a := by
    ext z
    simp only [coreChangeSet, PartialEquiv.trans_source, PartialEquiv.symm_source,
      Set.mem_setOf_eq, Set.mem_inter_iff, Set.mem_preimage, and_assoc]
  have hc : ContinuousOn (fun z => S.chart a ((R.chart b).symm z))
      ((R.chart b).symm.trans (S.chart a)).source := by
    refine (hS.1 a).2.1.comp ((hR.1 b).2.2.mono fun z hz => ?_) fun z hz => ?_
    · rw [PartialEquiv.trans_source] at hz
      exact hz.1
    · rw [PartialEquiv.trans_source] at hz
      exact hz.2
  rw [e]
  exact hc.isOpen_inter_preimage (isOpen_changeDomain R U hR S T hS b a) (S.isOpen_core a)

theorem target_subset_iUnion_coreChangeSet (S : ChartSystem Surf A) (R : ChartSystem Surf B)
    (b : B) : (R.chart b).target ⊆ ⋃ a, coreChangeSet S R a b := by
  intro z hz
  obtain ⟨a, ha, hc⟩ := S.core_cover ((R.chart b).symm z)
  exact Set.mem_iUnion.mpr ⟨a, hz, ha, hc⟩

theorem smooth_matrix_change [Fintype ι] (S : ChartSystem Surf A) (R : ChartSystem Surf B) {a : A} {b : B}
    (h : IsSmoothChange S R a b) (M : A → B → Surf → Matrix ι ι ℝ)
    (hM : ∀ r : ℕ, ContDiffOn ℝ r (fun y i j => M a b ((S.chart a).symm y) i j)
      ((S.chart a).symm.trans (R.chart b)).source) (r : ℕ) :
    ContDiffOn ℝ r (fun z i j => M a b ((R.chart b).symm z) i j)
      ((R.chart b).symm.trans (S.chart a)).source := by
  have hc := (hM r).comp (h.inv_smooth r) fun z hz => (chartChange_inv R S b a hz).2
  refine hc.congr fun z hz => ?_
  have e : (S.chart a).symm (S.chart a ((R.chart b).symm z)) = (R.chart b).symm z := by
    refine (S.chart a).left_inv ?_
    rw [PartialEquiv.trans_source] at hz
    exact hz.2
  funext i j
  simp only [Function.comp_apply, e]

theorem exists_ball_refinement {κ : Type*} [Fintype κ] (V : Set PlaneCoord) (hV : IsOpen V)
    (W : κ → Set PlaneCoord) (hW : ∀ i, IsOpen (W i)) (K : Set PlaneCoord) (hK : IsCompact K)
    (hKV : K ⊆ V) (hcov : K ⊆ ⋃ i, W i) :
    ∃ (n : ℕ) (Bv : Fin n → Set PlaneCoord) (a : Fin n → κ),
      (∀ j, IsOpen (Bv j) ∧ IsCompact (closure (Bv j)) ∧ closure (Bv j) ⊆ V ∩ W (a j)) ∧
        K ⊆ ⋃ j, Bv j := by
  have h : ∀ x : K, ∃ i : κ, ∃ ε : ℝ, 0 < ε ∧
      Metric.closedBall (x : PlaneCoord) ε ⊆ V ∩ W i := by
    rintro ⟨x, hx⟩
    obtain ⟨i, hi⟩ := Set.mem_iUnion.mp (hcov hx)
    obtain ⟨ε, hε, hsub⟩ := Metric.nhds_basis_closedBall.mem_iff.mp
      ((hV.inter (hW i)).mem_nhds ⟨hKV hx, hi⟩)
    exact ⟨i, ε, hε, hsub⟩
  choose i ε hε hsub using h
  obtain ⟨t, ht⟩ := hK.elim_nhds_subcover' (fun x hx => Metric.ball x (ε ⟨x, hx⟩))
    (fun x hx => Metric.ball_mem_nhds x (hε ⟨x, hx⟩))
  refine ⟨t.card,
    fun j => Metric.ball ((t.equivFin.symm j).1 : PlaneCoord) (ε (t.equivFin.symm j).1),
    fun j => i (t.equivFin.symm j).1, fun j => ?_, fun x hx => ?_⟩
  · have hc : closure (Metric.ball ((t.equivFin.symm j).1 : PlaneCoord)
          (ε (t.equivFin.symm j).1)) ⊆
        Metric.closedBall ((t.equivFin.symm j).1 : PlaneCoord) (ε (t.equivFin.symm j).1) :=
      Metric.closure_ball_subset_closedBall
    exact ⟨Metric.isOpen_ball, (isCompact_closedBall _ _).of_isClosed_subset isClosed_closure hc,
      hc.trans (hsub _)⟩
  · obtain ⟨y, hy, hxy⟩ := Set.mem_iUnion₂.mp (ht hx)
    refine Set.mem_iUnion.mpr ⟨t.equivFin ⟨y, hy⟩, ?_⟩
    simpa only [Equiv.symm_apply_apply] using hxy

theorem ae_of_ae_of_cover {κ : Type*} [Fintype κ] {α : Type*} (U : Set PlaneCoord)
    (W : κ → Set PlaneCoord) (hW : ∀ i, IsOpen (W i)) (hcov : U ⊆ ⋃ i, W i)
    (f g : PlaneCoord → α) (h : ∀ i, f =ᵐ[volume.restrict (W i)] g) :
    f =ᵐ[volume.restrict U] g := by
  have h2 : ∀ᵐ x ∂(volume.restrict (⋃ i, W i)), f x = g x :=
    (ae_restrict_iUnion_iff W _).mpr h
  exact ae_restrict_of_ae_restrict_of_subset hcov h2

end ImplicitAtlas.Impl.Full.XP.TerminalAnalysis.RecoveredFredholm.SectionAtlas.ChartGeometry
