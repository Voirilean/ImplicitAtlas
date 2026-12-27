import ImplicitAtlas.Specs.Full.XP.TrfFitting
import ImplicitAtlas.Impl.Full.XP.Completion.SteenrodAndComparison.NeighborhoodShadow.Comparison.Triangulation
import ImplicitAtlas.Impl.Full.XP.Completion.SteenrodAndComparison.NeighborhoodShadow.Cofinal.TriangFromTube.Glue.Normal.Basic
import ImplicitAtlas.Impl.Full.XP.Completion.SteenrodAndComparison.NeighborhoodShadow.Cofinal.TriangFromTube.Glue.Main.Fit.Assembly.Subdivision.Basic
import ImplicitAtlas.Impl.Full.XP.Completion.SteenrodAndComparison.NeighborhoodShadow.Cofinal.TriangFromTube.Glue.Main.Fit.Assembly.Pushout.Basic
import ImplicitAtlas.Impl.Full.XP.Completion.SteenrodAndComparison.NeighborhoodShadow.Cofinal.TriangFromTube.Glue.Main.Fit.Assembly.Linearization.Basic
import ImplicitAtlas.Impl.Full.XP.Completion.SteenrodAndComparison.NeighborhoodShadow.Cofinal.TriangFromTube.Glue.Main.Fit.Assembly.Gluing.Basic

/-!
# Inductive fitting of chart simplices: assembly

The four steps are glued by induction over the chart simplices of a normal cover; see
`notes/XT3_TRF_FIT_ASSEMBLY.tex`.
-/

open scoped Classical Manifold ContDiff Topology BigOperators

noncomputable section

open ImplicitAtlas.Specs.Full.XP.TrfFitting
open ImplicitAtlas.Impl.Full.XP.Completion.SteenrodAndComparison.NeighborhoodShadow.Cofinal.TriangFromTube.Local
open ImplicitAtlas.Impl.Full.XP.Completion.SteenrodAndComparison.NeighborhoodShadow.Comparison

namespace ImplicitAtlas.Impl.Full.XP.Completion.SteenrodAndComparison.NeighborhoodShadow.Cofinal.TriangFromTube.Glue.Main.Fit.Assembly

private theorem isClosed_face {V : Type} [Fintype V] (A : Finset V) : IsClosed (face A) := by
  have h : face A = (⋂ v, {w : V → ℝ | 0 ≤ w v}) ∩ {w | ∑ v, w v = 1} ∩
      ⋂ v, ⋂ _ : v ∉ A, {w : V → ℝ | w v = 0} := by
    ext w
    simp only [face, Set.mem_setOf_eq, Set.mem_inter_iff, Set.mem_iInter]
    constructor
    · rintro ⟨h0, h1, h2⟩
      exact ⟨⟨h0, h1⟩, fun v hv => by_contra fun h => hv (h2 v h)⟩
    · rintro ⟨⟨h0, h1⟩, h2⟩
      exact ⟨h0, h1, fun v hv => by_contra fun h => hv (h2 v h)⟩
  rw [h]
  refine ((isClosed_iInter fun v => isClosed_le continuous_const (continuous_apply v)).inter
    (isClosed_eq (continuous_finset_sum _ fun v _ => continuous_apply v) continuous_const)).inter
    (isClosed_iInter fun v => isClosed_iInter fun _ => isClosed_eq (continuous_apply v)
      continuous_const)

private theorem isCompact_face {V : Type} [Fintype V] (A : Finset V) : IsCompact (face A) :=
  (isCompact_stdSimplex V).of_isClosed_subset (isClosed_face A) fun _ h => ⟨h.1, h.2.1⟩

private theorem isCompact_real {V : Type} [Fintype V] (F : Finset (Finset V)) :
    IsCompact (real F) :=
  F.finite_toSet.isCompact_biUnion fun A _ => isCompact_face A

private theorem real_eq_realSet {V : Type} [Fintype V] [DecidableEq V] {F : Finset (Finset V)}
    (hF : IsComplex F) : real F = realSet F := by
  ext w
  constructor
  · intro hw
    simp only [real, Set.mem_iUnion] at hw
    obtain ⟨A, hA, h0, h1, h2⟩ := hw
    exact ⟨h0, h1, hF A hA _ fun v hv => h2 v (mem_supp.1 hv)⟩
  · rintro ⟨h0, h1, h2⟩
    simp only [real, Set.mem_iUnion]
    exact ⟨supp w, h2, h0, h1, fun v hv => mem_supp.2 hv⟩

private theorem tri_of_good (B : Type) [TopologicalSpace B] [T2Space B] (n : ℕ)
    [ChartedSpace (VFC.Rn n) B] {V : Type} [Fintype V] (F : Finset (Finset V))
    (g : (V → ℝ) → B) (hg : Good B n F g) (hsurj : Set.univ ⊆ g '' real F) :
    Nonempty (Tri B) := by
  classical
  have hcont : ContinuousOn g (real F) := by
    have h : real F = ⋃ A : {A // A ∈ F}, face A.1 := by
      ext w
      simp [real]
    rw [h]
    refine (locallyFinite_of_finite _).continuousOn_iUnion (fun A => isClosed_face A.1)
      fun A x hx => ?_
    obtain ⟨Φ, hΦ⟩ := hg.smooth A.1 A.2
    exact (hΦ x hx).1.continuousAt.continuousWithinAt.congr (fun y hy => (hΦ y hy).2.symm)
      (hΦ x hx).2.symm
  haveI : CompactSpace (real F) := isCompact_iff_compactSpace.1 (isCompact_real F)
  let f : real F → B := fun x => g x.1
  have hf : Function.Bijective f := by
    refine ⟨fun a b h => Subtype.ext (hg.injOn a.2 b.2 h), fun y => ?_⟩
    obtain ⟨x, hx, hxy⟩ := hsurj (Set.mem_univ y)
    exact ⟨⟨x, hx⟩, hxy⟩
  have hfc : Continuous (Equiv.ofBijective f hf) := continuousOn_iff_continuous_restrict.1 hcont
  let h := Continuous.homeoOfEquivCompactToT2 hfc
  exact ⟨{ V := V, F := F, down := hg.complex
           e := h.symm.trans (Homeomorph.setCongr (real_eq_realSet hg.complex)) }⟩

theorem of_steps (hS : ThickSubdivision) (hP : PLPushout)
    (hL : ThickSubdivision → Linearize) (hG : PLPushout → GlueStep) :
    ∀ (B : Type) [TopologicalSpace B] [T2Space B] [SecondCountableTopology B] [CompactSpace B]
      [Nonempty B] (n : ℕ) [ChartedSpace (VFC.Rn n) B] [IsManifold 𝓘(ℝ, VFC.Rn n) ∞ B],
      LocalSimplexCover B n → Nonempty (Tri B) := by
  intro B _ _ _ _ _ n _ _ C₀
  obtain ⟨C, hC⟩ :=
    ImplicitAtlas.Impl.Full.XP.Completion.SteenrodAndComparison.NeighborhoodShadow.Cofinal.TriangFromTube.Glue.Normal.proved
      B n C₀
  have hcompact : ∀ i : Fin C.card, IsCompact (C.simplices i).closedImage := by
    intro i
    have h1 : IsCompact (closedAffineSimplex (C.simplices i).vertices) :=
      (isCompact_stdSimplex (Fin (n + 1))).image
        (continuous_finset_sum _ fun k _ => (continuous_apply k).smul continuous_const)
    exact h1.image_of_continuousOn
      ((C.simplices i).chart.continuousOn_symm.mono (C.simplices i).closed_subset_target)
  have step : ∀ k ≤ C.card, ∃ (V : Type) (_ : Fintype V) (F : Finset (Finset V))
      (g : (V → ℝ) → B), Good B n F g ∧
      (⋃ i ∈ {i : Fin C.card | (i : ℕ) < k}, (C.simplices i).closedImage) ⊆
        interior (g '' real F) := by
    intro k
    induction k with
    | zero =>
      intro _
      obtain ⟨b⟩ := ‹Nonempty B›
      refine ⟨Empty, inferInstance, ∅, fun _ => b, ⟨?_, ?_, ?_, ?_⟩, ?_⟩
      · intro A hA
        simp at hA
      · intro x hx
        simp [real] at hx
      · intro A hA
        simp at hA
      · intro x hx
        simp [real] at hx
      · simp
    | succ k ih =>
      intro hk
      obtain ⟨V, _, F, g, hg, hcov⟩ := ih (by omega)
      let i : Fin C.card := ⟨k, by omega⟩
      have hCov : IsCompact
          (⋃ i ∈ {i : Fin C.card | (i : ℕ) < k}, (C.simplices i).closedImage) :=
        (Set.toFinite _).isCompact_biUnion fun i _ => hcompact i
      obtain ⟨j, hj⟩ := hC i
      let s := C₀.simplices j
      have hK : IsCompact (lin s.vertices '' stdSimplex ℝ (Fin (n + 1))) :=
        (isCompact_stdSimplex (Fin (n + 1))).image
          (continuous_finset_sum _ fun k _ => (continuous_apply k).smul continuous_const)
      obtain ⟨W, _, G, g', p, G₁, hg', hcov', hG₁, hsub, hlin, hface⟩ :=
        hL hS B n V F g hg _ hCov hcov s.chart s.chart_mem
          _ hK s.closed_subset_target
      obtain ⟨W', _, G', g'', hg'', hcov''⟩ :=
        hG hP B n W G g' hg' _ hCov hcov' s.chart s.chart_mem s.vertices
          s.affineIndependent s.closed_subset_target p G₁ hG₁ hsub hlin hface
          (C.simplices i).closedImage (hcompact i) hj
      refine ⟨W', inferInstance, G', g'', hg'', fun x hx => hcov'' ?_⟩
      simp only [Set.mem_iUnion, Set.mem_setOf_eq] at hx
      obtain ⟨i', hi', hx⟩ := hx
      rcases Nat.lt_succ_iff_lt_or_eq.1 hi' with h | h
      · exact Or.inl (Set.mem_biUnion h hx)
      · have : i' = i := Fin.ext h
        exact Or.inr (this ▸ hx)
  obtain ⟨V, _, F, g, hg, hcov⟩ := step C.card le_rfl
  refine tri_of_good B n F g hg fun x _ => ?_
  obtain ⟨i, hi⟩ := C.cover x
  refine interior_subset (hcov ?_)
  exact Set.mem_biUnion (x := i) i.2 ((C.simplices i).openImage_subset_closedImage hi)

/-- A compact smooth manifold with a finite chart simplex cover is triangulable. -/
theorem proved :
    ∀ (B : Type) [TopologicalSpace B] [T2Space B] [SecondCountableTopology B] [CompactSpace B]
      [Nonempty B] (n : ℕ) [ChartedSpace (VFC.Rn n) B] [IsManifold 𝓘(ℝ, VFC.Rn n) ∞ B],
      LocalSimplexCover B n → Nonempty (Tri B) :=
  of_steps Subdivision.proved Pushout.proved Linearization.proved Gluing.proved

end ImplicitAtlas.Impl.Full.XP.Completion.SteenrodAndComparison.NeighborhoodShadow.Cofinal.TriangFromTube.Glue.Main.Fit.Assembly

end
