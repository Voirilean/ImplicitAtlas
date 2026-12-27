import ImplicitAtlas.Specs.Full.SA.SteenrodAndComparisonStatement
import ImplicitAtlas.Impl.Full.XP.Completion.SteenrodAndComparison.NeighborhoodShadow.Comparison.Triangulation
import ImplicitAtlas.Impl.Full.XP.Completion.SteenrodAndComparison.NeighborhoodShadow.Cofinal.TriangFromTube.Local.Basic

/-!
# The chart affine simplex as a finite triangulation

For a chart affine `n`-simplex `s : ChartSimplex B n`, we equip its closed image
`s.closedImage` with the triangulation whose vertices are the `n + 1` chart vertices and
whose faces are all subsets (the full combinatorial `n`-simplex).  The homeomorphism to
`realSet (univ.powerset)` is obtained by pulling the barycentric coordinate map of the
affine simplex back along the chart.  Under this triangulation, the relative interior
image `s.openImage` is exactly the locus where all barycentric coordinates are nonzero.
-/

noncomputable section

open scoped Classical
open Finset

namespace ImplicitAtlas.Impl.Full.XP.Completion.SteenrodAndComparison.NeighborhoodShadow.Cofinal.TriangFromTube.Glue.Simplex

open ImplicitAtlas.Impl.Full.XP.Completion.SteenrodAndComparison.NeighborhoodShadow.Comparison
open ImplicitAtlas.Impl.Full.XP.Completion.SteenrodAndComparison.NeighborhoodShadow.Cofinal.TriangFromTube.Local

section Barycentric

variable {n : ℕ}

/-- The barycentric parametrization is continuous. -/
private lemma continuous_baryMap (v : Fin (n + 1) → VFC.Rn n) :
    Continuous (baryMap v) := by
  unfold baryMap
  exact continuous_finset_sum _ fun i _ => (continuous_apply i).smul continuous_const

/-- For affinely independent vertices, the barycentric parametrization is injective on the
closed standard simplex. -/
private theorem baryMap_injOn {v : Fin (n + 1) → VFC.Rn n} (hv : AffineIndependent ℝ v) :
    Set.InjOn (baryMap v) (stdSimplex ℝ (Fin (n + 1))) := by
  intro w₁ hw₁ w₂ hw₂ heq
  have hsum : ∑ i, (w₁ i - w₂ i) = 0 := by
    rw [Finset.sum_sub_distrib, hw₁.2, hw₂.2, sub_self]
  have hvec : ∑ i, (w₁ i - w₂ i) • v i = 0 := by
    rw [Finset.sum_congr rfl (fun i _ => sub_smul (w₁ i) (w₂ i) (v i)),
      Finset.sum_sub_distrib]
    unfold baryMap at heq
    rw [heq, sub_self]
  have hzero := (affineIndependent_iff.1 hv) Finset.univ
    (fun i => w₁ i - w₂ i) hsum hvec
  funext i
  have hi := hzero i (Finset.mem_univ i)
  exact sub_eq_zero.1 hi

/-- The barycentric parametrization identifies the closed standard simplex with the closed
affine simplex spanned by affinely independent vertices. -/
private def baryHomeo (v : Fin (n + 1) → VFC.Rn n) (hv : AffineIndependent ℝ v) :
    ↥(stdSimplex ℝ (Fin (n + 1))) ≃ₜ ↥(closedAffineSimplex v) := by
  classical
  let f : ↥(stdSimplex ℝ (Fin (n + 1))) → ↥(closedAffineSimplex v) :=
    fun w => ⟨baryMap v w.1, ⟨w.1, w.2, rfl⟩⟩
  have hbij : Function.Bijective f := by
    constructor
    · intro w₁ w₂ h
      apply Subtype.ext
      exact baryMap_injOn hv w₁.2 w₂.2 (congrArg Subtype.val h)
    · rintro ⟨y, hmem⟩
      rcases hmem with ⟨w, hw, rfl⟩
      exact ⟨⟨w, hw⟩, rfl⟩
  let e : ↥(stdSimplex ℝ (Fin (n + 1))) ≃ ↥(closedAffineSimplex v) := Equiv.ofBijective f hbij
  have hcont_f : Continuous f :=
    Continuous.subtype_mk (f := fun w : ↥(stdSimplex ℝ (Fin (n + 1))) => baryMap v w.1)
      ((continuous_baryMap v).comp continuous_subtype_val)
      (fun w => ⟨w.1, w.2, rfl⟩)
  have hcont : Continuous e := hcont_f
  haveI : CompactSpace ↥(stdSimplex ℝ (Fin (n + 1))) :=
    isCompact_iff_compactSpace.1 (isCompact_stdSimplex (Fin (n + 1)))
  exact Continuous.homeoOfEquivCompactToT2 (f := e) hcont

/-- The homeomorphism from the closed image of a chart affine simplex to the closed affine
simplex in chart coordinates. -/
private def chartHomeo {B : Type} [TopologicalSpace B] [ChartedSpace (VFC.Rn n) B]
    (s : ChartSimplex B n) :
    ↥s.closedImage ≃ₜ ↥(closedAffineSimplex s.vertices) where
  toFun x := ⟨s.chart x.1, by
    rcases x with ⟨x, hx⟩
    rcases hx with ⟨y, hy, rfl⟩
    have hyt : y ∈ s.chart.target := s.closed_subset_target hy
    simpa [s.chart.right_inv hyt] using hy⟩
  invFun y := ⟨s.chart.symm y.1, ⟨y.1, y.2, rfl⟩⟩
  left_inv x := by
    apply Subtype.ext
    exact s.chart.left_inv (s.closedImage_subset_source x.2)
  right_inv y := by
    apply Subtype.ext
    exact s.chart.right_inv (s.closed_subset_target y.2)
  continuous_toFun :=
    Continuous.subtype_mk
      ((s.chart.continuousOn.mono s.closedImage_subset_source).restrict)
      (fun x => by
        rcases x with ⟨x, hx⟩
        rcases hx with ⟨y, hy, rfl⟩
        have hyt : y ∈ s.chart.target := s.closed_subset_target hy
        simpa [s.chart.right_inv hyt] using hy)
  continuous_invFun :=
    Continuous.subtype_mk
      ((s.chart.continuousOn_symm.mono s.closed_subset_target).restrict)
      (fun y => ⟨y.1, y.2, rfl⟩)

/-- The standard closed simplex is the realization of the full simplicial complex. -/
private lemma realSet_univ_powerset :
    realSet (Finset.univ.powerset : Finset (Finset (Fin (n + 1)))) =
      stdSimplex ℝ (Fin (n + 1)) := by
  ext w
  simp [realSet, stdSimplex]

/-- The triangulation of the closed image of a chart affine simplex by its `n + 1` vertices. -/
private def simplexTri {B : Type} [TopologicalSpace B] [ChartedSpace (VFC.Rn n) B]
    (s : ChartSimplex B n) : Tri ↥s.closedImage where
  V := Fin (n + 1)
  fin := inferInstance
  dec := inferInstance
  F := Finset.univ.powerset
  down := by
    intro A hA B hB
    simp [Finset.mem_powerset]
  e := by
    let bh := baryHomeo s.vertices s.affineIndependent
    let ch := chartHomeo s
    exact (ch.trans bh.symm).trans
      (Homeomorph.setCongr (realSet_univ_powerset (n := n))).symm

/-- The barycentric coordinates induced by `simplexTri s` are the inverse barycentric
coordinates of the chart coordinates. -/
private lemma lam_simplexTri {B : Type} [TopologicalSpace B] [ChartedSpace (VFC.Rn n) B]
    (s : ChartSimplex B n) (x : ↥s.closedImage) :
    lam (simplexTri s) x =
      ((baryHomeo s.vertices s.affineIndependent).symm (chartHomeo s x)).1 := by
  rfl

/-- Membership in the open image is equivalent to membership of the chart coordinate in the
open affine simplex. -/
private lemma mem_openImage_iff_chart {B : Type} [TopologicalSpace B]
    [ChartedSpace (VFC.Rn n) B] (s : ChartSimplex B n) {x : B} (hx : x ∈ s.closedImage) :
    x ∈ s.openImage ↔ s.chart x ∈ openAffineSimplex s.vertices := by
  constructor
  · rintro ⟨y, hy, rfl⟩
    have hyt : y ∈ s.chart.target :=
      s.closed_subset_target (openAffineSimplex_subset_closedAffineSimplex s.vertices hy)
    simpa [s.chart.right_inv hyt] using hy
  · intro h
    exact ⟨s.chart x, h, s.chart.left_inv (s.closedImage_subset_source hx)⟩

/-- For an element of the closed standard simplex, being in the open standard simplex is
equivalent to having full support. -/
private lemma mem_openStdSimplex_iff_supp {w : Fin (n + 1) → ℝ}
    (hw : w ∈ stdSimplex ℝ (Fin (n + 1))) :
    w ∈ openStdSimplex n ↔ supp w = Finset.univ := by
  constructor
  · rintro ⟨hpos, _⟩
    ext i
    simp only [supp, Finset.mem_filter, Finset.mem_univ, true_and]
    exact ⟨fun _ => trivial, fun _ => (hpos i).ne'⟩
  · intro hsupp
    refine ⟨fun i => ?_, hw.2⟩
    have hi : i ∈ supp w := by rw [hsupp]; exact Finset.mem_univ i
    have hne : w i ≠ 0 := mem_supp.1 hi
    exact lt_of_le_of_ne (hw.1 i) (Ne.symm hne)

end Barycentric

theorem proved :
    ∀ (B : Type) [TopologicalSpace B] (n : ℕ) [ChartedSpace (VFC.Rn n) B]
      (s : ChartSimplex B n),
      ∃ T : Tri ↥(s.closedImage),
        (Fintype.card T.V = n + 1) ∧
          ∀ x : ↥(s.closedImage),
            ((x : B) ∈ s.openImage ↔ supp (lam T x) = Finset.univ) := by
  intro B _ n _ s
  refine ⟨simplexTri s, ?_, ?_⟩
  · simp [simplexTri]
  · intro x
    let bh := baryHomeo s.vertices s.affineIndependent
    let w := bh.symm (chartHomeo s x)
    have hlam : lam (simplexTri s) x = w.1 := lam_simplexTri s x
    have hbary : baryMap s.vertices w.1 = s.chart x.1 := by
      have h1 : bh w = chartHomeo s x := bh.apply_symm_apply (chartHomeo s x)
      exact congrArg Subtype.val h1
    have hopen : s.chart x.1 ∈ openAffineSimplex s.vertices ↔ w.1 ∈ openStdSimplex n := by
      constructor
      · rintro ⟨u, hu, hbu⟩
        have hu_std : u ∈ stdSimplex ℝ (Fin (n + 1)) := openStdSimplex_subset_stdSimplex n hu
        have heq : u = w.1 := baryMap_injOn s.affineIndependent hu_std w.2
          (by rw [hbu, hbary])
        rw [← heq]
        exact hu
      · intro hw
        exact ⟨w.1, hw, hbary⟩
    rw [mem_openImage_iff_chart s x.2, hopen, mem_openStdSimplex_iff_supp w.2, hlam]

end ImplicitAtlas.Impl.Full.XP.Completion.SteenrodAndComparison.NeighborhoodShadow.Cofinal.TriangFromTube.Glue.Simplex
