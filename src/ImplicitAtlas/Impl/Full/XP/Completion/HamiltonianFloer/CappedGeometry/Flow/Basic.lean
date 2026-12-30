import ImplicitAtlas.Specs.Full.HF.CappedGeometrySplit
import ImplicitAtlas.Impl.Full.XP.Completion.HamiltonianFloer.CappedGeometry.Flow.Periodic

/-!
# Entry module for `XT3_HF_CAP_FLOW`

Proves `ImplicitAtlas.Full.HF.CappedGeometrySplit.FlowStep` (Pardon, *An algebraic approach to
virtual fundamental cycles on moduli spaces of pseudo-holomorphic curves*, arXiv:1309.2370v6,
Def. 10.1.2, p. 101): for every closed symplectic manifold `M` and smooth time-dependent
Hamiltonian `H`, there exists a unique smooth flow on `[0, 1] × X`, every `Periodic H x` agrees
with `flowLoop F`, and `fixedSet F` in the path component of `x` is in bijection with
`Periodic H x`.
-/

noncomputable section

namespace ImplicitAtlas.Impl.Full.XP.Completion.HamiltonianFloer.CappedGeometry.Flow.Basic

open ImplicitAtlas.Full.HF.CappedGeometrySplit
open ImplicitAtlas.Impl.Full.XP.Completion.HamiltonianFloer.CappedGeometry.Flow

theorem proved : FlowStep := by
  intro E _ _ _ X _ _ M H
  refine ⟨⟨canonicalFlow M H⟩, flow_unique M H, fun F x =>
    ⟨periodic_eq_flowLoop M H F x, fixedSet_joined_iff_existsUnique_periodic M H F x⟩⟩

end ImplicitAtlas.Impl.Full.XP.Completion.HamiltonianFloer.CappedGeometry.Flow.Basic
end
