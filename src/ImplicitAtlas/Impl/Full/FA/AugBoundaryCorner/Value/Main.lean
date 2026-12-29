import ImplicitAtlas.Specs.Full.FA.AugCornerValueParts
import ImplicitAtlas.Impl.Full.FA.AugBoundaryCorner.ClosedValue.Main
import ImplicitAtlas.Impl.Full.FA.AugBoundaryCorner.P1Value.Main
import ImplicitAtlas.Impl.Full.FA.AugBoundaryCorner.StepValue.Main

/-!
# The corner value lemma: assembly

`CornerValueStatement` (Pardon, arXiv:1309.2370v6, (4.3.1), §7.2 and §7.3 (7.3.3)–(7.3.5)) is
assembled from its three flat children:

* `ImplicitAtlas.Impl.Full.FA.AugBoundaryCorner.ClosedValue.proved`: the component of `β` on a
  chain `τ 0 < ⋯ < top`, enlarged to the atlas of `τ 0`, is a cycle at every interior point of
  `τ 0` (for every length `p ≥ 1`);
* `ImplicitAtlas.Impl.Full.FA.AugBoundaryCorner.P1Value.proved`: the case of chains of length
  one, i.e. of codimension one strata (7.3.3);
* `ImplicitAtlas.Impl.Full.FA.AugBoundaryCorner.StepValue.proved`: the induction step from
  chains of length `p` to chains of length `p + 1` (7.3.4)–(7.3.5).

The assembly is the induction on the length `p` of the chain of strata: the closure child is
instantiated once and for all at the fixed `W`, `β`, `κ`, the case `p = 1` is the base case, and
the step child is applied at `p - 1` for `p ≥ 2`.
-/

noncomputable section

namespace ImplicitAtlas.Impl.Full.FA.AugBoundaryCorner.Value

open ImplicitAtlas.Full.FA.AugmentedCoherence.CornerValue
open ImplicitAtlas.Full.FA.AugmentedCoherence.CornerValueParts

set_option maxHeartbeats 40000000 in
theorem proved : CornerValueStatement := by
  intro c t h u W hW β κ hκ p hp
  have hC : ClosureAt c t h u W β κ :=
    ImplicitAtlas.Impl.Full.FA.AugBoundaryCorner.ClosedValue.proved c t h u W hW β κ hκ
  have key : ∀ q : ℕ, 1 ≤ q → BodyAt c t h u W β κ q := by
    intro q
    induction q with
    | zero => intro hq; exact absurd hq (by omega)
    | succ q ih =>
        intro hq
        by_cases h1 : 1 ≤ q
        · exact ImplicitAtlas.Impl.Full.FA.AugBoundaryCorner.StepValue.proved
            c t h u W hW β κ hκ hC q h1 (ih h1)
        · have hq0 : q = 0 := by omega
          subst hq0
          exact ImplicitAtlas.Impl.Full.FA.AugBoundaryCorner.P1Value.proved
            c t h u W hW β κ hκ hC
  exact key p hp hp

end ImplicitAtlas.Impl.Full.FA.AugBoundaryCorner.Value
