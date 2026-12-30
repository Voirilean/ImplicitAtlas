import ImplicitAtlas.Specs.Full.HF.CappedOrbits
import ImplicitAtlas.Impl.Full.XP.Completion.SteenrodAndComparison.NeighborhoodShadow.Cofinal.WhitneyEmbed.Basic
import ImplicitAtlas.Impl.Full.XP.Completion.SteenrodAndComparison.NeighborhoodShadow.Cofinal.TubularProj.Basic

/-!
# Diagonal neighborhood interpolation on closed symplectic manifolds

For any nonempty closed symplectic manifold `M : GW.ClosedSymplectic E X`, we transport the smooth
atlas along a linear equivalence `E ≃L[ℝ] VFC.Rn n`, apply `WhitneyEmbed.proved` and
`TubularProj.proved`, and obtain a continuous embedding `f : X → EuclideanSpace ℝ (Fin N)` together
with a continuous retraction `proj` on `Metric.thickening ε (Set.range f)`.

This supplies a canonical continuous interpolation `interp y₁ y₂ t` for pairs `(y₁, y₂)` with
`dist (f y₁) (f y₂) < ε`, satisfying `interp y₁ y₂ 0 = y₁`, `interp y₁ y₂ 1 = y₂`, and
`interp y y t = y`.
-/

noncomputable section

open scoped Classical Manifold ContDiff Topology unitInterval
open ImplicitAtlas.Full ImplicitAtlas.Full.HF

namespace ImplicitAtlas.Impl.Full.XP.Completion.HamiltonianFloer.CappedGeometry.Cover

/-- Continuous embedding of `X` into a Euclidean space together with a continuous tubular
retraction on an `ε`-thickening of its image. -/
structure DiagonalRetractData (X : Type) [TopologicalSpace X] where
  dim : ℕ
  embed : X → EuclideanSpace ℝ (Fin dim)
  eps : ℝ
  proj : EuclideanSpace ℝ (Fin dim) → X
  eps_pos : 0 < eps
  continuous_embed : Continuous embed
  proj_embed : ∀ y : X, proj (embed y) = y
  continuousOn_proj : ContinuousOn proj (Metric.thickening eps (Set.range embed))

namespace DiagonalRetractData

variable {X : Type} [TopologicalSpace X] (R : DiagonalRetractData X)

/-- Straight-line segment in ambient Euclidean space between `R.embed y₁` and `R.embed y₂`. -/
def seg (y₁ y₂ : X) (t : unitInterval) : EuclideanSpace ℝ (Fin R.dim) :=
  (1 - (t : ℝ)) • R.embed y₁ + (t : ℝ) • R.embed y₂

/-- Projected interpolation path between `y₁` and `y₂` in `X`. -/
def interp (y₁ y₂ : X) (t : unitInterval) : X :=
  R.proj (R.seg y₁ y₂ t)

theorem seg_zero (y₁ y₂ : X) : R.seg y₁ y₂ 0 = R.embed y₁ := by
  simp only [seg, Set.Icc.coe_zero, sub_zero, one_smul, zero_smul, add_zero]

theorem seg_one (y₁ y₂ : X) : R.seg y₁ y₂ 1 = R.embed y₂ := by
  simp only [seg, Set.Icc.coe_one, sub_self, zero_smul, one_smul, zero_add]

theorem seg_self (y : X) (t : unitInterval) : R.seg y y t = R.embed y := by
  simp only [seg, ← add_smul, sub_add_cancel, one_smul]

theorem interp_zero (y₁ y₂ : X) : R.interp y₁ y₂ 0 = y₁ := by
  rw [interp, seg_zero, R.proj_embed]

theorem interp_one (y₁ y₂ : X) : R.interp y₁ y₂ 1 = y₂ := by
  rw [interp, seg_one, R.proj_embed]

theorem interp_self (y : X) (t : unitInterval) : R.interp y y t = y := by
  rw [interp, seg_self, R.proj_embed]

theorem dist_seg_le (y₁ y₂ : X) (t : unitInterval) :
    dist (R.seg y₁ y₂ t) (R.embed y₁) ≤ dist (R.embed y₁) (R.embed y₂) := by
  rw [dist_eq_norm, dist_eq_norm]
  have hdiff : R.seg y₁ y₂ t - R.embed y₁ = (t : ℝ) • (R.embed y₂ - R.embed y₁) := by
    simp only [seg, sub_smul, one_smul, smul_sub]
    abel
  rw [hdiff, norm_smul, Real.norm_eq_abs, abs_of_nonneg t.2.1, norm_sub_rev]
  exact mul_le_of_le_one_left (norm_nonneg _) t.2.2

theorem seg_mem_thickening {y₁ y₂ : X} (h : dist (R.embed y₁) (R.embed y₂) < R.eps)
    (t : unitInterval) :
    R.seg y₁ y₂ t ∈ Metric.thickening R.eps (Set.range R.embed) := by
  rw [Metric.mem_thickening_iff]
  exact ⟨R.embed y₁, Set.mem_range_self y₁, lt_of_le_of_lt (R.dist_seg_le y₁ y₂ t) h⟩

theorem continuous_interp {Z : Type*} [TopologicalSpace Z] {g₁ g₂ : Z → X}
    (hg₁ : Continuous g₁) (hg₂ : Continuous g₂)
    (hdist : ∀ z : Z, dist (R.embed (g₁ z)) (R.embed (g₂ z)) < R.eps) :
    Continuous (fun p : unitInterval × Z => R.interp (g₁ p.2) (g₂ p.2) p.1) := by
  have hseg : Continuous (fun p : unitInterval × Z => R.seg (g₁ p.2) (g₂ p.2) p.1) := by
    refine Continuous.add ?_ ?_
    · exact (continuous_const.sub (continuous_subtype_val.comp continuous_fst)).smul
        (R.continuous_embed.comp (hg₁.comp continuous_snd))
    · exact (continuous_subtype_val.comp continuous_fst).smul
        (R.continuous_embed.comp (hg₂.comp continuous_snd))
  exact R.continuousOn_proj.comp_continuous hseg fun p => R.seg_mem_thickening (hdist p.2) p.1

end DiagonalRetractData

private lemma secondCountable_of_compact_charted
    {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {X : Type} [TopologicalSpace X] [CompactSpace X] [ChartedSpace E X] :
    SecondCountableTopology X := by
  have hcov : (Set.univ : Set X) ⊆ ⋃ y : X, (chartAt E y).source :=
    fun x _ => Set.mem_iUnion.mpr ⟨x, mem_chart_source E x⟩
  obtain ⟨s, hs⟩ := isCompact_univ.elim_finite_subcover
    (fun y : X => (chartAt E y).source) (fun y => (chartAt E y).open_source) hcov
  have hsc_sub : ∀ y : X, SecondCountableTopology (chartAt E y).source := by
    intro y
    exact (chartAt E y).toHomeomorphSourceTarget.secondCountableTopology
  choose B hB_cnt hB_basis using fun y : X =>
    @TopologicalSpace.exists_countable_basis _ _ (hsc_sub y)
  let Φ : ∀ y : X, Set ((chartAt E y).source) → Set X := fun _ V => Subtype.val '' V
  let Btot : Set (Set X) := ⋃ y ∈ s, Φ y '' B y
  have hBtot_cnt : Btot.Countable :=
    s.countable_toSet.biUnion fun y _ => (hB_cnt y).image (Φ y)
  have hBtot_basis : TopologicalSpace.IsTopologicalBasis Btot := by
    refine TopologicalSpace.isTopologicalBasis_of_isOpen_of_nhds ?_ ?_
    · rintro U hU
      simp only [Btot, Set.mem_iUnion, Set.mem_image, exists_prop] at hU
      obtain ⟨y, _, V, hV, rfl⟩ := hU
      exact (chartAt E y).open_source.isOpenMap_subtype_val V ((hB_basis y).2.isOpen hV)
    · intro x U hxU hU_open
      have hx_cov := hs (Set.mem_univ x)
      simp only [Set.mem_iUnion, exists_prop] at hx_cov
      obtain ⟨y, hys, hxy⟩ := hx_cov
      let V₀ : Set ((chartAt E y).source) := Subtype.val ⁻¹' U
      have hV₀_open : IsOpen V₀ := hU_open.preimage continuous_subtype_val
      have hxV₀ : (⟨x, hxy⟩ : (chartAt E y).source) ∈ V₀ := hxU
      obtain ⟨V, hVB, hxV, hVU⟩ := (hB_basis y).2.exists_subset_of_mem_open hxV₀ hV₀_open
      refine ⟨Φ y V, ?_, ⟨⟨x, hxy⟩, hxV, rfl⟩, ?_⟩
      · simp only [Btot, Set.mem_iUnion, Set.mem_image, exists_prop]
        exact ⟨y, hys, V, hVB, rfl⟩
      · rintro _ ⟨z, hzV, rfl⟩
        exact hVU hzV
  exact ⟨⟨Btot, hBtot_cnt, hBtot_basis.eq_generateFrom⟩⟩

/-- Construct a `DiagonalRetractData X` on any nonempty closed symplectic manifold `M`. -/
theorem exists_diagonalRetract
    (E : Type) [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    (X : Type) [TopologicalSpace X] [ChartedSpace E X]
    (M : GW.ClosedSymplectic E X) [Nonempty X] :
    Nonempty (DiagonalRetractData X) := by
  haveI : CompactSpace X := M.compact
  haveI : T2Space X := M.hausdorff
  haveI : IsManifold 𝓘(ℝ, E) ∞ X := M.symp.manifold
  haveI : SecondCountableTopology X := secondCountable_of_compact_charted (E := E)
  let n : ℕ := Module.finrank ℝ E
  let φ : E ≃L[ℝ] VFC.Rn n :=
    (((Module.finBasis ℝ E).equivFun).trans
      (EuclideanSpace.equiv (Fin n) ℝ).symm.toLinearEquiv).toContinuousLinearEquiv
  let cs : ChartedSpace (VFC.Rn n) X :=
    { atlas := (fun e : PartialHomeomorph X E => e.trans φ.toHomeomorph.toPartialHomeomorph) ''
        atlas E X
      chartAt := fun y => (chartAt E y).trans φ.toHomeomorph.toPartialHomeomorph
      mem_chart_source := fun y => by
        change y ∈ (chartAt E y).source ∩ (chartAt E y) ⁻¹' Set.univ
        exact ⟨mem_chart_source E y, Set.mem_univ _⟩
      chart_mem_atlas := fun y => ⟨chartAt E y, chart_mem_atlas E y, rfl⟩ }
  have hman : @IsManifold ℝ _ (VFC.Rn n) _ _ (VFC.Rn n) _ 𝓘(ℝ, VFC.Rn n) ∞ X _ cs := by
    letI : ChartedSpace (VFC.Rn n) X := cs
    haveI : HasGroupoid X (contDiffGroupoid ∞ 𝓘(ℝ, VFC.Rn n)) := by
      refine ⟨?_⟩
      rintro e₁' e₂' ⟨e₁, he₁, rfl⟩ ⟨e₂, he₂, rfl⟩
      have htr : ∀ (a b : PartialHomeomorph X E),
          a ∈ atlas E X → b ∈ atlas E X →
          ContDiffOn ℝ ∞
            ((a.trans φ.toHomeomorph.toPartialHomeomorph).symm.trans
              (b.trans φ.toHomeomorph.toPartialHomeomorph))
            ((a.trans φ.toHomeomorph.toPartialHomeomorph).symm.trans
              (b.trans φ.toHomeomorph.toPartialHomeomorph)).source := by
        intro a b ha hb
        have hab : a.symm.trans b ∈ contDiffGroupoid ∞ 𝓘(ℝ, E) :=
          StructureGroupoid.compatible (contDiffGroupoid ∞ 𝓘(ℝ, E)) ha hb
        have hcd : ContDiffOn ℝ ∞ (a.symm.trans b) (a.symm.trans b).source := by
          simpa [contDiffGroupoid, contDiffPregroupoid, modelWithCornersSelf_coe,
            modelWithCornersSelf_coe_symm] using hab.1
        have hmaps : Set.MapsTo φ.symm
            ((a.trans φ.toHomeomorph.toPartialHomeomorph).symm.trans
              (b.trans φ.toHomeomorph.toPartialHomeomorph)).source
            (a.symm.trans b).source := by
          intro v hv
          rcases hv with ⟨⟨_, hv₁⟩, hv₂, _⟩
          exact ⟨hv₁, hv₂⟩
        have hcomp : ContDiffOn ℝ ∞ (fun v => φ ((a.symm.trans b) (φ.symm v)))
            ((a.trans φ.toHomeomorph.toPartialHomeomorph).symm.trans
              (b.trans φ.toHomeomorph.toPartialHomeomorph)).source :=
          (φ.contDiff.contDiffOn).comp (hcd.comp φ.symm.contDiff.contDiffOn hmaps)
            (fun _ _ => Set.mem_univ _)
        exact hcomp.congr fun _ _ => rfl
      refine ⟨?_, ?_⟩
      · simpa [contDiffPregroupoid, modelWithCornersSelf_coe, modelWithCornersSelf_coe_symm] using
          htr e₁ e₂ he₁ he₂
      · have h21 := htr e₂ e₁ he₂ he₁
        simpa [contDiffPregroupoid, modelWithCornersSelf_coe, modelWithCornersSelf_coe_symm] using
          h21
    exact ⟨⟩
  letI : ChartedSpace (VFC.Rn n) X := cs
  letI : IsManifold 𝓘(ℝ, VFC.Rn n) ∞ X := hman
  obtain ⟨N, f, hf_smooth, hf_inj, hf_imm⟩ :=
    ImplicitAtlas.Impl.Full.XP.Completion.SteenrodAndComparison.NeighborhoodShadow.Cofinal.WhitneyEmbed.proved
      X n
  obtain ⟨ε, proj, hε_pos, hproj_left, hproj_smooth, _, _⟩ :=
    ImplicitAtlas.Impl.Full.XP.Completion.SteenrodAndComparison.NeighborhoodShadow.Cofinal.TubularProj.proved
      X n N f hf_smooth hf_inj hf_imm
  exact ⟨{
    dim := N
    embed := f
    eps := ε
    proj := proj
    eps_pos := hε_pos
    continuous_embed := hf_smooth.continuous
    proj_embed := hproj_left
    continuousOn_proj := hproj_smooth.continuousOn
  }⟩

end ImplicitAtlas.Impl.Full.XP.Completion.HamiltonianFloer.CappedGeometry.Cover
end
