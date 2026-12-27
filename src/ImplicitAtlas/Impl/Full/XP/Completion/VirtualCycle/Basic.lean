import ImplicitAtlas.Specs.Full.VA.VirtualCycleStatement
import ImplicitAtlas.Impl.Full.VA.VirtualCycleStatement.FullFixRegression
import ImplicitAtlas.Impl.Full.XP.Completion.VirtualCycle.Total.Basic
import ImplicitAtlas.Impl.Full.XP.Completion.VirtualCycle.Trivial.Basic
import ImplicitAtlas.Impl.Full.XP.Completion.VirtualCycle.Compare.Basic
import ImplicitAtlas.Impl.Full.XP.Completion.VirtualCycle.Cone.Basic
import ImplicitAtlas.Impl.Full.XP.Completion.VirtualCycle.Functional.Basic
import ImplicitAtlas.Impl.Full.XP.Completion.VirtualCycle.Boundary.Basic
import ImplicitAtlas.Impl.Full.XP.Completion.VirtualCycle.Strata.Basic
import ImplicitAtlas.Impl.Full.XP.Completion.VirtualCycle.StratumTotal.Basic
import ImplicitAtlas.Impl.Full.XP.Completion.VirtualCycle.Product.Basic
import ImplicitAtlas.Impl.Full.XP.Completion.VirtualCycle.ProductStrat.Basic

/-!
# `VA.VirtualCycle`: the acceptance statement of Pardon §§4–6

Assembly of the fifteen conjuncts of `ImplicitAtlas.Full.VA.VirtualCycle`
(`Specs/Full/VA/VirtualCycleStatement.lean`) from the completed sub-assemblies of
`Impl/Full/XP/Completion/VirtualCycle/*`:

| conjunct | Pardon | component |
|---|---|---|
| 1 | §§4.1–4.2, Def. 4.2.6–4.2.7 | `Total.proved` |
| 2 | §4.2, Def. 4.2.1 and Lemma 4.3.1 | `FullFixRegression.deformationManifold`, `.boundaryTameEmbedding`, `.extensionMap` |
| 3 | §4.2, Def. 4.2.1 (PhaseOne compatibility) | `Trivial.proved` |
| 4 | §4.3, Lemmas 4.3.1–4.3.2, Prop. 4.3.3 | `Compare.proved` |
| 5 | §4.3, Thm 4.3.4 | `Cone.proved.1` |
| 6 | §4.4, Prop. 4.4.2 | `Cone.proved.2` |
| 7 | §5.1–5.2, Def. 5.1.1, Lemmas 5.2.1–5.2.2, 5.2.6, (5.1.2) | `Functional.proved` |
| 8 | §5.2, Lemmas 5.2.4–5.2.5, Rem. 5.2.7 | `Boundary.proved.1` |
| 9 | §5.2, Lemma 5.2.3 and Lemma A.4.8 | `Boundary.proved.2` |
| 10 | §6.1, Def. 6.1.1–6.1.2, 6.1.6, Lemma 6.1.5 | `Strata.proved` |
| 11 | §6.2, Def. 6.2.2, Prop. 6.2.3 | `StratumTotal.proved` |
| 12 | §6.3, Def. 6.3.1–6.3.2 | `Product.proved.1` |
| 13 | §6.3, Def. 6.3.2 (associativity) | `Product.proved.2` |
| 14 | §6.3, Def. 6.3.1 (products of stratifications and Koszul data) | `ProductStrat.proved.1` |
| 15 | §6.3, Def. 6.3.1 (product of stratified atlases) | `ProductStrat.proved.2` |

Nothing is assumed: every conjunct quantifies the raw inputs of the quoted statement.
-/

namespace ImplicitAtlas.Impl.Full.XP.Completion.VirtualCycle

open ImplicitAtlas.Full ImplicitAtlas.Full.VA

/-- **Pardon §§4–6**: the virtual fundamental cycle theorem for implicit atlases, in the fifteen
conjuncts of `ImplicitAtlas.Full.VA.VirtualCycle`. -/
theorem proved : ImplicitAtlas.Full.VA.VirtualCycle := by
  refine ⟨Total.proved, ?_, Trivial.proved, Compare.proved, Cone.proved.1, Cone.proved.2,
    Functional.proved, Boundary.proved.1, Boundary.proved.2, Strata.proved, StratumTotal.proved,
    Product.proved.1, Product.proved.2, ProductStrat.proved.1, ProductStrat.proved.2⟩
  intro X _ _ _ ι _ _ d A
  exact ⟨fun I J =>
      ImplicitAtlas.Impl.Full.VA.VirtualCycleStatement.FullFixRegression.deformationManifold A I J,
    fun I J =>
      ImplicitAtlas.Impl.Full.VA.VirtualCycleStatement.FullFixRegression.boundaryTameEmbedding A I J,
    fun S _ hS I J I' J' hI hI' hJ K =>
      ImplicitAtlas.Impl.Full.VA.VirtualCycleStatement.FullFixRegression.extensionMap A S hS I J I' J'
        hI hI' hJ K⟩

end ImplicitAtlas.Impl.Full.XP.Completion.VirtualCycle
