import ImplicitAtlas.Impl.Full.XP.TerminalAnalysis.RecoveredFredholm.Asymptotic.Spectral.Graph.Basic
import ImplicitAtlas.Impl.Full.XP.TerminalAnalysis.RecoveredFredholm.Asymptotic.Spectral.Adjoint.Basic
import ImplicitAtlas.Impl.Full.XP.TerminalAnalysis.RecoveredFredholm.Asymptotic.Spectral.Kernel.Basic
import ImplicitAtlas.Impl.Full.XP.TerminalAnalysis.RecoveredFredholm.Asymptotic.Spectral.CompactGraph.Basic
import ImplicitAtlas.Impl.Full.XP.TerminalAnalysis.RecoveredFredholm.Asymptotic.Spectral.Gap.SpecGap

/-!
# Spectral characterization of the asymptotic operator (Pardon, Proposition C.11.1 / §C.1.6)

Assembly of the card `PR_ANALYSIS_EL2-ASY-SPEC`.  Every analytic component was integrated by the
sibling cards and is only re-exported here; nothing is re-proved.

* `graphRealization` (`Spectral/Graph/Basic.lean`, card `…SPEC-GRAPH`): the periodic first-order
  domain `orbitH1 V` is dense in `L²` (`Angular.orbitDomainDense`), and the operator
  `A u = C (u' - P' P⁻¹ u)`, with `P` the linearized flow read in the frame and `C` the complex
  structure read in the frame, has exactly the graph `G.graph` attached to the frame
  (Pardon (C.11.1)–(C.11.2)).
* `asymptoticSelfAdjoint` (`Spectral/Adjoint/Basic.lean`, card `…SPEC-SELF`): `A` is self-adjoint
  for the inner product `⟪v, w⟫ = ω(frame v, J frame w)` (Pardon, Prop. C.11.1: "This operator is
  self-adjoint").
* `nondegenerateInjective` (`Spectral/Kernel/Basic.lean`, card `…SPEC-KER`): if the return map
  `P(1)` has no nonzero fixed vector, then `ker A = 0` ("δ is positive since the orbit is
  non-degenerate").
* `compactGraphEstimate` (`Spectral/CompactGraph/Basic.lean`, card `…SPEC-COMPACT`): a sequence
  bounded in the graph norm `‖u‖ + ‖A u‖` has an `L²`-convergent subsequence.
* `gapOfCompactGraph_spec` (`Spectral/Gap/SpecGap.lean`, card `…SPEC-GAP`): a self-adjoint,
  injective operator with compact graph embedding admits a gap `δ` which is the *least* absolute
  value of an eigenvalue (`IsLeast`) and satisfies `δ ‖u‖ ≤ ‖A u‖` (Pardon, Prop. C.11.1 and
  (C.11.7); §C.1.6: "precisely, δ_{H,J,γ} is the smallest magnitude of any eigenvalue of the
  asymptotic linearized operator").

The rank-zero case (trivial `V`) is covered: only density, the graph and self-adjointness are
asserted, the gap is conditioned on `Nontrivial V`.
-/

noncomputable section

namespace ImplicitAtlas.Impl.Full.XP.TerminalAnalysis.RecoveredFredholm.Asymptotic.Spectral

open MeasureTheory ImplicitAtlas.Full.AN
open ImplicitAtlas.Full.EL
open scoped ContDiff Manifold RealInnerProductSpace Topology

/-- Pardon, arXiv:1309.2370v6, Proposition C.11.1 and §C.1.6: for a framed periodic orbit whose
linearized flow is bijective at every time, the asymptotic operator of (C.11.1)–(C.11.2) exists on
the periodic first-order domain with exactly the frame graph, is self-adjoint, and — when the rank
is positive and the orbit is nondegenerate — has a positive least absolute eigenvalue `gap`
(`isEndGap`) which is a coercivity constant.  This is the right-hand side of the card target
`verify_PR_ANALYSIS_EL2_ASY_SPEC`. -/
theorem spectralClaim {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {F : Type} [TopologicalSpace F] (I : ModelWithCorners ℝ E F) (hI : Set.range I = Set.univ)
    {M : Type} [TopologicalSpace M] [ChartedSpace F M] [T2Space M] [SecondCountableTopology M]
    {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
    {σ : SymplecticStructure I M} {J : AlmostComplexStructure I M} {H : ℝ → M → ℝ}
    {γ : ℝ → M} (G : OrbitFrame σ J H γ V) (hb : ∀ t, Function.Bijective (G.transport t)) :
    G.spectralClaim := by
  obtain ⟨hdense, A, hA⟩ := graphRealization I hI G hb
  have hsa : OrbitSelfAdjoint A := asymptoticSelfAdjoint I hI G hb A hA
  show OrbitDomainDense V ∧ ∃ A : OrbitOperator V, G.isAsymptoticOperator A ∧
    OrbitSelfAdjoint A ∧ (Nontrivial V → G.nonDegenerate → ∃ gap : ℝ,
      isEndGap (orbitH1 V) A gap ∧ ∀ u : ↥(orbitH1 V), gap * ‖u.val‖ ≤ ‖A u‖)
  refine ⟨hdense, A, hA, hsa, fun hV hn => ?_⟩
  haveI : Nontrivial V := hV
  exact gapOfCompactGraph_spec A hsa (nondegenerateInjective I hI G hb A hA hn)
    (compactGraphEstimate I hI G hb A hA)

end ImplicitAtlas.Impl.Full.XP.TerminalAnalysis.RecoveredFredholm.Asymptotic.Spectral
