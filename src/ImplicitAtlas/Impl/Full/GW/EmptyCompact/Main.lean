import ImplicitAtlas.Impl.Full.GW.AtlasCoverage.Atlas
import ImplicitAtlas.Specs.Full.GW.GromovWitten
import ImplicitAtlas.Impl.Full.GW.TopologyExists.Main

/-! # Compactness of the chart at the empty index set

The `hcompact` conjunct of the GW atlas axioms: for any family of topologies
satisfying `Vertical.TopologyFor`, the unthickened chart is compact. -/

open ImplicitAtlas.Full ImplicitAtlas.Full.GW
open scoped Manifold ContDiff

namespace ImplicitAtlas.Impl.Full.GW.EmptyCompact.Main

theorem proved :
    ∀ {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V] {X : Type} [TopologicalSpace X]
      [ChartedSpace V X] (W : ClosedSymplectic V X) (D : GraphMetrics X), D.DMCompatible →
      ∀ (atlas : ThickeningAtlas) (J : TameJ W) (β : H₂ X) (g n : ℕ) (Idx : Type) [DecidableEq Idx]
        (data : Idx → ThickeningDatum g n atlas J)
        (hs : ∀ I : Finset Idx, Small.{0} (GWSpace data β I))
        (τ : ∀ I : Finset Idx, TopologicalSpace (GWSpace data β I)),
        (∀ I, Vertical.TopologyFor D (τ I)) →
        @CompactSpace _ (chartTop data β hs τ ∅) := by
  intro V _ _ X _ _ W D hD atlas J β g n Idx _ data hs τ hτ
  obtain ⟨t, -, hc, -, huniq⟩ :=
    (ImplicitAtlas.Impl.Full.GW.TopologyExists.gromovTests W D hD J β g n).realise
  have hempty : IsEmpty ↥(∅ : Finset Idx) := ⟨fun x => Finset.not_mem_empty _ x.2⟩
  -- the topology on `M_∅` is the Gromov topology transported along `emptyEquiv`
  have heq := huniq _ ((hτ ∅).2 hempty)
  let e := emptyEquiv (J := J) (β := β) (α := FinFam data (∅ : Finset Idx))
  have h1 : @Continuous _ _ t (τ ∅) e.symm := by
    refine (@continuous_def _ _ t (τ ∅) _).mpr fun U hU => ?_
    rw [← heq]
    change @IsOpen _ (τ ∅) (e ⁻¹' (e.symm ⁻¹' U))
    have hpre : e ⁻¹' (e.symm ⁻¹' U) = U := by
      ext x
      simp
    rw [hpre]
    exact hU
  have h2 : @CompactSpace _ (τ ∅) := by
    have h := @isCompact_range _ _ t (τ ∅) hc e.symm h1
    rw [e.symm.surjective.range_eq] at h
    exact @CompactSpace.mk _ (τ ∅) h
  have h3 : @Continuous _ _ (τ ∅) (chartTop data β hs τ ∅) (chartPt data β hs ∅).symm := by
    unfold chartTop
    refine continuous_induced_rng.mpr ?_
    have hid : (chartPt data β hs ∅) ∘ (chartPt data β hs ∅).symm = id := by
      funext x
      simp
    rw [hid]
    exact @continuous_id _ (τ ∅)
  have h4 := @isCompact_range _ _ (τ ∅) (chartTop data β hs τ ∅) h2 _ h3
  rw [(chartPt data β hs ∅).symm.surjective.range_eq] at h4
  exact @CompactSpace.mk _ (chartTop data β hs τ ∅) h4

end ImplicitAtlas.Impl.Full.GW.EmptyCompact.Main
