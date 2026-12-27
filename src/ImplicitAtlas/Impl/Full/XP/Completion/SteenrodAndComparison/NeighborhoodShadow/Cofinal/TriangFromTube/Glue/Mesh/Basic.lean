import ImplicitAtlas.Impl.Full.XP.Completion.SteenrodAndComparison.NeighborhoodShadow.Comparison.Triangulation

/-!
# Subordinate barycentric subdivision for finite open covers

Given a finite triangulation `T : Tri X` of a nonempty topological space `X`, a finite open cover
`U : Fin m → Set X`, and any `ε > 0`, repeated barycentric subdivision produces a triangulation
`T' : Tri X` with `Fine T T' ε N` such that every closed simplex `{x | supp (lam T' x) ⊆ A}`
(`A ∈ T'.F`) is contained in some `U i`.
-/

noncomputable section

namespace ImplicitAtlas.Impl.Full.XP.Completion.SteenrodAndComparison.NeighborhoodShadow.Cofinal.TriangFromTube.Glue.Mesh

open Finset
open ImplicitAtlas.Impl.Full.XP.Completion.SteenrodAndComparison.NeighborhoodShadow.Comparison

private theorem fine_mono {X : Type} [TopologicalSpace X] {T0 T : Tri X} {ε₁ ε₂ : ℝ} {N : ℕ}
    (h : Fine T0 T ε₁ N) (hε : ε₁ ≤ ε₂) : Fine T0 T ε₂ N := by
  obtain ⟨p, hp, hd, hc⟩ := h
  exact ⟨p, hp, fun A hA v hv w hw => (hd A hA v hv w hw).trans hε, hc⟩

theorem proved :
    ∀ (X : Type) [TopologicalSpace X] [Nonempty X]
      (T : Tri X) (m : ℕ) (U : Fin m → Set X),
      (∀ i, IsOpen (U i)) → (∀ x : X, ∃ i, x ∈ U i) →
      ∀ ε : ℝ, 0 < ε →
      ∃ (T' : Tri X) (N : ℕ),
        Fine T T' ε N ∧
          ∀ A ∈ T'.F, ∃ i, {x : X | supp (lam T' x) ⊆ A} ⊆ U i := by
  intro X _ hne T m U hUopen hUcov ε hε
  haveI : CompactSpace (realSet T.F) :=
    isCompact_iff_compactSpace.1 (isCompact_realSet T.F T.down)
  let V : Fin m → Set (realSet T.F) := fun i => T.e.symm ⁻¹' U i
  have hVopen : ∀ i, IsOpen (V i) := fun i => (hUopen i).preimage T.e.symm.continuous
  have hVcov : (Set.univ : Set (realSet T.F)) ⊆ ⋃ i, V i := by
    intro w _
    obtain ⟨i, hi⟩ := hUcov (T.e.symm w)
    exact Set.mem_iUnion.2 ⟨i, hi⟩
  obtain ⟨δ, hδpos, hLeb⟩ :=
    lebesgue_number_lemma_of_metric isCompact_univ hVopen hVcov
  let δ' : ℝ := min ε (δ / 2)
  have hδ'pos : 0 < δ' := lt_min hε (half_pos hδpos)
  obtain ⟨T', ε', N, hε'le, hFine⟩ := exists_fine T δ' hδ'pos
  have hε'le_ε : ε' ≤ ε := hε'le.trans (min_le_left _ _)
  have hε'lt_δ : ε' < δ :=
    lt_of_le_of_lt (hε'le.trans (min_le_right _ _)) (half_lt_self hδpos)
  refine ⟨T', N, fine_mono hFine hε'le_ε, fun A hA => ?_⟩
  by_cases hS : ({x : X | supp (lam T' x) ⊆ A}).Nonempty
  · obtain ⟨x₀, hx₀⟩ := hS
    obtain ⟨i, hi⟩ := hLeb (T.e x₀) (Set.mem_univ _)
    refine ⟨i, fun x hx => ?_⟩
    have hzero : ∀ z : X, supp (lam T' z) ⊆ A → ∀ v ∉ A, lam T' z v = 0 := by
      intro z hz v hv
      by_contra hnz
      exact hv (hz (mem_supp.2 hnz))
    have hdist : dist (T.e x) (T.e x₀) ≤ ε' :=
      hFine.dist_le x x₀ A hA (hzero x hx) (hzero x₀ hx₀)
    have hmem : T.e x ∈ Metric.ball (T.e x₀) δ := by
      rw [Metric.mem_ball]
      exact lt_of_le_of_lt hdist hε'lt_δ
    have hpre : T.e x ∈ V i := hi hmem
    simpa [V] using hpre
  · obtain ⟨x₀⟩ := hne
    obtain ⟨i, _⟩ := hUcov x₀
    refine ⟨i, fun x hx => False.elim (hS ⟨x, hx⟩)⟩

end ImplicitAtlas.Impl.Full.XP.Completion.SteenrodAndComparison.NeighborhoodShadow.Cofinal.TriangFromTube.Glue.Mesh
