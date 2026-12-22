import ImplicitAtlas.Impl.Full.GW.AtlasCoverage.Atlas

/-!
# Pardon Lemmas 9.2.7–9.2.9 and Theorem 9.2.10 (card GW07)

Pardon, *Implicit atlases and virtual fundamental cycles*, arXiv:1309.2370v6, pp. 98–100.

* `TransverseSliceStatement` – Lemma 9.2.7.
* `DomainStabilization` – Lemma 9.2.8.
* `SmoothDirection`, `SmoothForm`, `linearizedDbar`, `IsSobolevValue` – the operator
  (9.2.7) on node matched smooth sections, and its graph on `W^{k,p}` as the closure of the
  smooth operator.
* `IsPerturbation`, `hitsCokernel`, `CokernelComparison`, `PerturbationExists` – (9.2.8), the
  equivalences (i)–(iii) for `k ≥ 1`, `1 < p < ∞`, `kp > 2`, and the existence of `(E₀, λ̃₀)`.
  The large `k` of (9.2.3) only occurs in the chart obligations of GW06.
* `freeObstruction`, `CoveringPoint` – `E_α = E₀[Γ]` and the point wise step of Lemma 9.2.9.
* `regularImage`, `Covering`, `CoveringAxiom` – the covering axiom (9.2.6). The empty index set
  is allowed and only regular zeros are used.
* `gwLabels`, `gwCharts`, `gwFootprints`, `gwAtlas`, `AtlasAxioms` – the GA atlas built from
  the data of GW04–06 and its axioms.
* `AtlasTheorem` – the whole of §9.2 up to Theorem 9.2.10 as one statement.

All `Prop` valued definitions are still to be proved from Sard, elliptic regularity,
Fredholm theory and B.1.1. No atlas is taken as input.
-/

noncomputable section
open scoped Manifold ContDiff
namespace ImplicitAtlas.Full.GW
open DM

variable {g n : ℕ} {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V]
  {X : Type} [TopologicalSpace X] [ChartedSpace V X] {W : ClosedSymplectic V X}

/-- The covering axiom (9.2.6): some small family of thickening data covers by regular zeros. -/
def CoveringAxiom (atlas : ThickeningAtlas) (J : TameJ W) (β : H₂ X) (g n : ℕ) : Prop :=
  ∃ (Idx : Type) (_ : DecidableEq Idx) (data : Idx → ThickeningDatum g n atlas J)
    (hst : ForgetStableStatement data β), Covering data β hst

/-- The analytic and geometric steps of Lemmas 9.2.8 and 9.2.9 at every stable map. -/
def StabilizationSteps (atlas : ThickeningAtlas) (J : TameJ W) (β : H₂ X) (g n : ℕ) : Prop :=
  ∀ a : StableMap J β g n,
    DomainStabilization a ∧
      CokernelComparison (unthickened (atlas := atlas) a) ∧
      PerturbationExists (unthickened (atlas := atlas) a) ∧
      CoveringPoint (atlas := atlas) a

/-- **Pardon §9.2 through Theorem 9.2.10.** Besides the lemmas, the first Chern number and the
topologies of the thickened spaces exist, so the atlas axioms are not vacuous. -/
def AtlasTheorem (atlas : ThickeningAtlas) (J : TameJ W) (β : H₂ X) (D : GraphMetrics X)
    (g n : ℕ) : Prop :=
  TransverseSliceStatement ∧
  StabilizationSteps atlas J β g n ∧
  CoveringAxiom atlas J β g n ∧
  (∃ c, FirstChernNumber J β c) ∧
  ∀ (Idx : Type) [DecidableEq Idx] (data : Idx → ThickeningDatum g n atlas J),
    (∀ I : Finset Idx, ∃ t : TopologicalSpace (GWSpace data β I), Vertical.TopologyFor D t) ∧
      AtlasAxioms data β D

end ImplicitAtlas.Full.GW
end
