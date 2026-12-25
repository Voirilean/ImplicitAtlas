import ImplicitAtlas.Impl.Full.HA.ReliefConvention.NoBoundary.Global
import ImplicitAtlas.Impl.Full.HA.ReliefConvention.NoBoundary.Sheaf

/-!
# Pardon A.6.6: the case `N = ∅` of relief duality

For `N = ∅` the source of the cone defining `F•` is the zero complex, so `H^i F•(X⁺)` is the
relative homology `H_{n-i}(M, M ∖ X)`, and the sheaf `f_! i^* j_! j^* o_M` of (A.6.5) is
`f_! i^* o_{M rel ∂M}`.
-/

open CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite
open ImplicitAtlas.Full ImplicitAtlas.Full.HA

noncomputable section


namespace ImplicitAtlas.Impl.Full.HA.ReliefConvention

open ImplicitAtlas.Full.HA.Impl.ReliefConvention

/-- **Pardon A.6.6.** -/
theorem noBoundaryRelief :
    ∀ (R : Type) [CommRing R] (n : ℕ) [NeZero n] (M : Type) [TopologicalSpace M]
      [T2Space M] [LocallyCompactSpace M] [ChartedSpace (EuclideanHalfSpace n) M],
      NoBoundaryRelief (R := R) (n := n) (M := M) := by
  intro R _ n _ M _ _ _ _ X hX
  refine ⟨fun i => NoBoundary.global_iso n X i, ?_⟩
  have htame : IsTameBoundarySubmanifold n M (∅ : Set M) :=
    ⟨Set.empty_subset _, isClosed_empty, fun x =>
      ⟨chartAt (EuclideanHalfSpace n) x, chart_mem_atlas _ x, mem_chart_source _ x,
        (chartAt (EuclideanHalfSpace n) x).source, (chartAt (EuclideanHalfSpace n) x).open_source,
        mem_chart_source _ x, subset_rfl, ∅, by simp [tameModels], fun z _ => by simp⟩⟩
  obtain ⟨e⟩ := reliefSheafComparison R n M X ∅ hX htame
  have hU : (interiorUnionOpen n M (∅ : Set M) : Set M) =
      Set.range (interiorInclusion n M) := by
    change interiorUnion n M ∅ = Set.range (Subtype.val : interiorPoints n M → M)
    rw [Subtype.range_coe]
    ext x
    simp [interiorUnion, relativeInterior]
  haveI : LocallyCompactSpace ↥(interiorPoints n M) :=
    (isOpen_interiorPoints n M).locallyCompactSpace
  have hG : OpenSheafCondition (orientationInterior R n M) :=
    orientation_sheaf (interior_charts n M)
  have Φ := NoBoundary.extIso (interiorInclusion n M) (interiorInclusion_isOpenEmbedding n M)
    (orientationInterior R n M) hG (interiorUnionOpen n M ∅) hU
    (interiorUnionOpen_isOpenEmbedding n M ∅)
  exact ⟨NoBoundary.transportIso X Φ ≪≫ e⟩

end ImplicitAtlas.Impl.Full.HA.ReliefConvention
