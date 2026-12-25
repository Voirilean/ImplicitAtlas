import ImplicitAtlas.Specs.Full.MC.WehrheimStatements
import ImplicitAtlas.Impl.Full.MC.BrokenPairAtlas.Glue.Neigh.Proof

open Set Filter Topology
open scoped Manifold ContDiff Topology NNReal
open ImplicitAtlas.Full ImplicitAtlas.Full.MC

theorem verify_XT3_MORSE_COMPARISON_BROKENPAIR_GLUE_NEIGH :
    ∀ (E : Type) [NormedAddCommGroup E] [NormedSpace ℝ E] (X : Type) [TopologicalSpace X]
      [ChartedSpace E X] (M : GW.ClosedSymplectic E X) (J : CompatibleJ M) (f : X → ℝ)
      (F : GradientFlow J f),
      IsMorseSmale F → ∀ (Λ : Type) (p q : X × Λ), trajectoryDimension E f 0 p.1 q.1 = 1 →
      ∀ x : MorseSpace J f 0 Λ p q, x.pieces = 2 →
      ∃ r ∈ criticalLocus E f, p.1 ∈ criticalLocus E f ∧ q.1 ∈ criticalLocus E f ∧
        morseIndex E f r + 1 = morseIndex E f p.1 ∧
        morseIndex E f q.1 + 1 = morseIndex E f r ∧
      ∃ u0 u1 : ℝ → X,
        (∀ t, u0 t = F.act (-t) (u0 0)) ∧ (∀ t, u1 t = F.act (-t) (u1 0)) ∧
        Tendsto u0 atBot (𝓝 p.1) ∧ Tendsto u0 atTop (𝓝 r) ∧
        Tendsto u1 atBot (𝓝 r) ∧ Tendsto u1 atTop (𝓝 q.1) ∧
        (∀ (s1 s2 : ℝ) (ι : Type) (l : Filter ι) (T : ι → ℝ) (z : ι → X)
            (y : ι → MorseSpace J f 0 Λ p q),
          (∀ᶠ i in l, (y i).pieces = 1 ∧ (z i, AN.FloerSimplex.vertex 0) ∈ (y i).image) →
          Tendsto z l (𝓝 (u0 s1)) → Tendsto (fun i => F.act (-(T i)) (z i)) l (𝓝 (u1 s2)) →
          Tendsto T l atTop →
          (∀ B ∈ 𝓝 r, ∃ S : ℝ, ∀ᶠ i in l, ∀ t ∈ Icc S (T i - S), F.act (-t) (z i) ∈ B) →
          Tendsto y l (𝓝 x)) ∧
        ∀ (s1 s2 : ℝ) (B : Set X), B ∈ 𝓝 r → ∃ S : ℝ, 0 < S ∧
          ∀ B1 ∈ 𝓝 (u0 s1), ∀ B2 ∈ 𝓝 (u1 s2), ∀ T0 : ℝ,
          ∃ O ∈ 𝓝 x, ∀ y ∈ O, y = x ∨
            (y.pieces = 1 ∧ ∃ z ∈ B1, (z, AN.FloerSimplex.vertex 0) ∈ y.image ∧
              z ∈ stable F p.1 ∧ z ∈ unstable F q.1 ∧
              ∃ T : ℝ, T0 ≤ T ∧ F.act (-T) z ∈ B2 ∧ ∀ t ∈ Icc S (T - S), F.act (-t) z ∈ B) :=
  ImplicitAtlas.Impl.Full.MC.BrokenPairAtlas.Glue.Neigh.proved
