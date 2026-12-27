import ImplicitAtlas.Impl.Full.GW.GromovBubbling.Limit.Visible

/-!
# The limit map of a sequence of stable maps without energy concentration

McDuff–Salamon, proof of Theorem 5.3.1: once the marked domains converge to a rigid curve, no
energy concentrates and the maps are equicontinuous, a subsequence of the graphs converges to
the graph of a holomorphic map on the limit curve, and every nonconstant component is seen on a
nonconstant component of the limit.
-/

noncomputable section
open scoped Manifold ContDiff Topology

namespace ImplicitAtlas.Impl.Full.GW.GromovBubbling.Limit.Basic

open ImplicitAtlas.Full ImplicitAtlas.Full.GW

theorem proved : ∀ {E X : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace X]
      [ChartedSpace E X] (M : ClosedSymplectic E X) (D : GraphMetrics X), D.DMCompatible →
    (∀ (g n r : ℕ) (σ : Equiv.Perm (Fin r)),
      letI := D.curves.curves g (n+r)
      Continuous (DM.reorderClass (g := g) (n := n) σ)) →
    ∀ (J : TameJ M) (β : H₂ X) (g n : ℕ), EnergyFacts J → LocalFacts J →
      ∀ a : ℕ → StableMap J β g n,
      ∀ S : Bubbling.Marked D a, S.Rigid → S.NoConcentration → S.Equicontinuous →
        Nonempty (Bubbling.LimitMap S) := by
  intro E X _ _ _ _ M D hD _ J β g n hE hJ a S hr hNC heq
  obtain ⟨G⟩ := exists_graphLimit hD S hr heq
  exact ⟨{
    ψ := G.ψ
    ψmono := G.ψmono
    u := G.u
    cont := G.cont
    hol := holomorphic_limit G hE hJ hNC
    graph_tendsto := G.graph_tendsto
    visible := visible_limit G hD hE hJ hNC }⟩

end ImplicitAtlas.Impl.Full.GW.GromovBubbling.Limit.Basic

end
