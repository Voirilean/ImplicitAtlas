import ImplicitAtlas.Specs.Full.HF.TrajCompactLimitSplit

/-!
# Flat 3-child split contract for `XT3_HF_TRAJ_COMPACT_LIMIT_INTERIOR` (`TrajCompactLimitInteriorStep`)

Pardon, arXiv:1309.2370v6, §§B.9, C.9, B.11; McDuff–Salamon (2nd ed.), Ch. 4–5.

Decomposes `ImplicitAtlas.Full.HF.TrajCompactLimitSplit.TrajCompactLimitInteriorStep` into three
mutually independent (`dependsOn = []`) flat `PROOF` obligations threaded through the intermediate
`C⁰` interior limit bundle `FloerInteriorC0Limit S Dom ML`:

1. `TrajCompactLimitInteriorEquicontStep` (`XT3_HF_TRAJ_COMPACT_LIMIT_INTERIOR_EQUICONT`):
   Interior and bubble-neck equicontinuity via `CurvePatch` normal forms and
   `GW.GromovLocal.Basic.proved GT.M_big GT.J_big`, extracting a continuous limit map
   `C0 : FloerInteriorC0Limit S Dom ML` along a further subsequence `ψ₃` of `ML.ψ₂` with
   bubble-node matching and `value_tendsto`.
2. `TrajCompactLimitInteriorEquationStep` (`XT3_HF_TRAJ_COMPACT_LIMIT_INTERIOR_EQUATION`):
   Elliptic regularity, removable singularities across all bubble nodes on main and bubble
   branches, and recovery of `UncappedFloerEquation σ Dom.tree ML.line C0.map` via
   `GT.floerEq_of_holomorphic`.
3. `TrajCompactLimitInteriorEnergyStep` (`XT3_HF_TRAJ_COMPACT_LIMIT_INTERIOR_ENERGY`):
   Finite cylinder Floer energy on every piece `i : Fin Dom.k` and `HasStableComponent` visibility
   from `S.NoConcentration` and the bubble/autonomous energy gaps.
-/

noncomputable section

open scoped Classical Manifold Topology ContDiff ENNReal NNReal
open Filter

namespace ImplicitAtlas.Full.HF.TrajCompactLimitInteriorSplit

open ImplicitAtlas.Full ImplicitAtlas.Full.HF ImplicitAtlas.Full.HF.HamiltonianFloerSplit
open ImplicitAtlas.Full.HF.TrajectoriesSplit ImplicitAtlas.Full.HF.TrajCompactSplit
open ImplicitAtlas.Full.HF.TrajCompactLimitSplit

section StageBundle

variable {E X : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace X] [ChartedSpace E X] {M : GW.ClosedSymplectic E X} {n : ℕ}

/-- Stage 4a bundle: continuous interior limit map on `Dom.tree` along a further subsequence `ψ₃`
of `ML.ψ₂`, with continuity on every `cylinderDomain`, bubble-node matching, and equicontinuous
interior value convergence `value_tendsto`. -/
structure FloerInteriorC0Limit {σ : AN.FloerHamiltonianSimplex M.symp n}
    {γm : σ.Orbit 0} {γp : σ.Orbit (Fin.last n)}
    {D : GraphMetric (GraphSpace X n)} {x : ℕ → FloerModuli σ γm γp}
    (S : FloerMarkedSeq D x) (Dom : FloerDomainLimit S) (ML : FloerMorseLimit S Dom) where
  ψ₃ : ℕ → ℕ
  ψ₃_mono : StrictMono ψ₃
  map : Fin Dom.k → Dom.tree.Branch → AN.RiemannSphere → X
  map_cont : ∀ i c, Dom.tree.pieceOf c = i →
    ContinuousOn (map i c)
      (AN.cylinderDomain Dom.tree.main Dom.tree.negEnd Dom.tree.posEnd i c)
  map_node : ∀ nd,
    map (Dom.tree.pieceOf (Dom.tree.bubbleNode nd 0).1)
        (Dom.tree.bubbleNode nd 0).1 (Dom.tree.bubbleNode nd 0).2 =
      map (Dom.tree.pieceOf (Dom.tree.bubbleNode nd 0).1)
        (Dom.tree.bubbleNode nd 1).1 (Dom.tree.bubbleNode nd 1).2
  value_tendsto :
    letI := D.curves.points 0 (2 + S.r)
    ∀ (i : Fin Dom.k) (q₀ : Dom.tree.Preimage), q₀ ∈ Dom.tree.puncturedNorm i →
      ∀ (φ : ℕ → ℕ), Tendsto φ atTop atTop →
      ∀ (q : ∀ m : ℕ, (S.rep (Dom.ψ₁ (ML.ψ₂ (ψ₃ (φ m))))).1.2.tree.Preimage),
        (∀ m, (q m).2 ∈ AN.cylinderDomain (S.rep (Dom.ψ₁ (ML.ψ₂ (ψ₃ (φ m))))).1.2.tree.main
          (S.rep (Dom.ψ₁ (ML.ψ₂ (ψ₃ (φ m))))).1.2.tree.negEnd
          (S.rep (Dom.ψ₁ (ML.ψ₂ (ψ₃ (φ m))))).1.2.tree.posEnd
          ((S.rep (Dom.ψ₁ (ML.ψ₂ (ψ₃ (φ m))))).1.2.tree.pieceOf (q m).1) (q m).1) →
        Tendsto (fun m => (S.L (Dom.ψ₁ (ML.ψ₂ (ψ₃ (φ m))))).point (q m)) atTop
          (𝓝 (Dom.L_lim.point q₀)) →
        Tendsto (fun m => (S.rep (Dom.ψ₁ (ML.ψ₂ (ψ₃ (φ m))))).1.2.building.value (q m))
          atTop (𝓝 (map i q₀.1 q₀.2))

end StageBundle

/-- Child 1 (`XT3_HF_TRAJ_COMPACT_LIMIT_INTERIOR_EQUICONT`): interior and bubble-neck
equicontinuity and extraction of `FloerInteriorC0Limit S Dom ML`. -/
noncomputable def TrajCompactLimitInteriorEquicontStep : Prop :=
  ∀ (C : DM.CurveMetrics) (A : DM.CurveCharts),
    Genus0DMData C A →
    GW.ContinuousFibres C →
    ∀ (E : Type) [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
      (X : Type) [TopologicalSpace X] [ChartedSpace E X] (M : GW.ClosedSymplectic E X)
      (n : ℕ) (σ : AN.FloerHamiltonianSimplex M.symp n)
      (γm : σ.Orbit 0) (γp : σ.Orbit (Fin.last n))
      (D : GraphMetric (GraphSpace X n)),
      D.curves = C →
      FloerEnergyFacts σ γm γp →
      FloerLocalFacts σ →
      ∀ (x : ℕ → FloerModuli σ γm γp) (S : FloerMarkedSeq D x),
        S.NoConcentration →
        ∀ (Dom : FloerDomainLimit S) (ML : FloerMorseLimit S Dom),
          FloerGraphTarget σ →
          Nonempty (FloerInteriorC0Limit S Dom ML)

/-- Child 2 (`XT3_HF_TRAJ_COMPACT_LIMIT_INTERIOR_EQUATION`): elliptic regularity, removable
singularities across bubble nodes, and `UncappedFloerEquation` for `C0.map`. -/
noncomputable def TrajCompactLimitInteriorEquationStep : Prop :=
  ∀ (C : DM.CurveMetrics) (A : DM.CurveCharts),
    Genus0DMData C A →
    GW.ContinuousFibres C →
    ∀ (E : Type) [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
      (X : Type) [TopologicalSpace X] [ChartedSpace E X] (M : GW.ClosedSymplectic E X)
      (n : ℕ) (σ : AN.FloerHamiltonianSimplex M.symp n)
      (γm : σ.Orbit 0) (γp : σ.Orbit (Fin.last n))
      (D : GraphMetric (GraphSpace X n)),
      D.curves = C →
      FloerEnergyFacts σ γm γp →
      FloerLocalFacts σ →
      ∀ (x : ℕ → FloerModuli σ γm γp) (S : FloerMarkedSeq D x),
        S.NoConcentration →
        ∀ (Dom : FloerDomainLimit S) (ML : FloerMorseLimit S Dom),
          FloerGraphTarget σ →
          ∀ (C0 : FloerInteriorC0Limit S Dom ML),
            (∀ i c, Dom.tree.pieceOf c = i →
              ContMDiffOn 𝓘(ℝ, ℂ) 𝓘(ℝ, E) ∞ (C0.map i c)
                (AN.cylinderDomain Dom.tree.main Dom.tree.negEnd Dom.tree.posEnd i c)) ∧
            UncappedFloerEquation σ Dom.tree ML.line C0.map

/-- Child 3 (`XT3_HF_TRAJ_COMPACT_LIMIT_INTERIOR_ENERGY`): finite cylinder Floer energy on every
piece and `HasStableComponent` visibility for the smooth solved interior limit map. -/
noncomputable def TrajCompactLimitInteriorEnergyStep : Prop :=
  ∀ (C : DM.CurveMetrics) (A : DM.CurveCharts),
    Genus0DMData C A →
    GW.ContinuousFibres C →
    ∀ (E : Type) [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
      (X : Type) [TopologicalSpace X] [ChartedSpace E X] (M : GW.ClosedSymplectic E X)
      (n : ℕ) (σ : AN.FloerHamiltonianSimplex M.symp n)
      (γm : σ.Orbit 0) (γp : σ.Orbit (Fin.last n))
      (D : GraphMetric (GraphSpace X n)),
      D.curves = C →
      FloerEnergyFacts σ γm γp →
      FloerLocalFacts σ →
      ∀ (x : ℕ → FloerModuli σ γm γp) (S : FloerMarkedSeq D x),
        S.NoConcentration →
        ∀ (Dom : FloerDomainLimit S) (ML : FloerMorseLimit S Dom),
          FloerGraphTarget σ →
          ∀ (C0 : FloerInteriorC0Limit S Dom ML),
            (∀ i c, Dom.tree.pieceOf c = i →
              ContMDiffOn 𝓘(ℝ, ℂ) 𝓘(ℝ, E) ∞ (C0.map i c)
                (AN.cylinderDomain Dom.tree.main Dom.tree.negEnd Dom.tree.posEnd i c)) →
            UncappedFloerEquation σ Dom.tree ML.line C0.map →
            (∀ i : Fin Dom.k,
              AN.floerEnergy σ (ML.line.line i)
                (fun q : ℝ × ℝ => Dom.tree.mainCylinderMap C0.map i ((q.1 : AN.AngleCircle), q.2)) < ⊤) ∧
            HasStableComponent Dom.tree ML.line C0.map

end ImplicitAtlas.Full.HF.TrajCompactLimitInteriorSplit
end
