import ImplicitAtlas.Impl.Full.GW.AtlasCoverage.Atlas
import ImplicitAtlas.Specs.Full.GW.GromovWitten
import ImplicitAtlas.Impl.Full.GW.ChartSeparated.Basic

open ImplicitAtlas.Full ImplicitAtlas.Full.GW
open scoped Manifold ContDiff

/-- Pardon Def. 9.2.4 · 加厚模空间的图拓扑是 Hausdorff 的 -/
theorem verify_XT3_GW_CHART_T2 :
    (∀ {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V] {X : Type} [TopologicalSpace X]
      [ChartedSpace V X] (W : ClosedSymplectic V X) (atlas : ThickeningAtlas) (J : TameJ W)
      (β : H₂ X) (g n : ℕ) (ι : Type) [Fintype ι] [Nonempty ι]
      (α : ι → ThickeningDatum g n atlas J) (gm : AN.GraphMetric (∀ i, (α i).C) X),
      Function.Injective (fun x : ThickenedMapSpace J β α => (imageOf x, sAll x)) ∧
        @T2Space _ (thickenedTopology (β := β) (α := α) gm)) ∧
    (∀ {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V] {X : Type} [TopologicalSpace X]
      [ChartedSpace V X] (W : ClosedSymplectic V X) (D : GraphMetrics X), D.DMCompatible →
      (∀ (g n r : ℕ) (σ : Equiv.Perm (Fin r)),
        letI := D.curves.curves g (n+r)
        Continuous (DM.reorderClass (g := g) (n := n) σ)) →
      ∀ (atlas : ThickeningAtlas) (J : TameJ W) (β : H₂ X) (g n : ℕ) (Idx : Type) [DecidableEq Idx]
        (data : Idx → ThickeningDatum g n atlas J)
        (hs : ∀ I : Finset Idx, Small.{0} (GWSpace data β I))
        (τ : ∀ I : Finset Idx, TopologicalSpace (GWSpace data β I)),
        (∀ I, Vertical.TopologyFor D (τ I)) →
        ∀ I : Finset Idx, @T2Space _ (chartTop data β hs τ I)) :=
  @ImplicitAtlas.Impl.Full.GW.ChartSeparated.Basic.proved
