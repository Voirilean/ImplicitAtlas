import ImplicitAtlas.Specs.Full.GW.GromovWitten
import ImplicitAtlas.Impl.Full.DM.TerminalAnalysis.RigidificationExistence

/-!
# Gromov basis, part 1: existence of a rigidification of the stable-map domain

Pardon, *An algebraic approach to virtual fundamental cycles on moduli spaces of
pseudo-holomorphic curves* (arXiv:1309.2370v6), Definition 9.1.3, p. 95:
every marked nodal curve admits finitely many further marked points such that no
nontrivial automorphism fixes them.

For a stable map `a : StableMap J β g n` we only need this existence statement for
its marked domain `a.domain : MarkedCurve g n`.  The general theorem
`ImplicitAtlas.Full.DM.Impl.TerminalAnalysis.rigidificationExistence` proves
`∀ (g n : ℕ) (C : MarkedCurve g n), Nonempty (Rigidification C)` directly, with no
hypothesis on the metric data `D`.
-/

noncomputable section
open ImplicitAtlas.Full ImplicitAtlas.Full.GW

namespace ImplicitAtlas.Impl.Full.GW.GromovBasisLaws.Rigid

/-- The first conjunct of `GromovTests`: every stable map has a rigidifiable domain. -/
theorem proved :
    ∀ {E X : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace X]
      [ChartedSpace E X] (M : ClosedSymplectic E X) (D : GraphMetrics X),
      D.DMCompatible → ∀ (J : TameJ M) (β : H₂ X) (g n : ℕ),
      ∀ a : StableMap J β g n, Nonempty (DM.Rigidification a.domain) := by
  intro E X _ _ _ _ M D _ J β g n a
  exact ImplicitAtlas.Full.DM.Impl.TerminalAnalysis.rigidificationExistence g n a.domain

end ImplicitAtlas.Impl.Full.GW.GromovBasisLaws.Rigid
