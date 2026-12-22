import Mathlib
import ImplicitAtlas.Specs.Full.EQ.BorelDress

/-!
# Easy facts about the Dress model (EQ01)

Sanity lemmas for the definitions of `ImplicitAtlas.Specs.Full.EQ.BorelDress`: they check
the indexing of `equivChain` (8.4.6) and the pairing of the target statements of EQ01.
-/

namespace ImplicitAtlas.Full.EQ

open Set Filter Topology

/-- `C^{S¹}_• ⊂ C_{•+1}(π)` is closed under the differential as soon as `d² = 0`: this is the
`dγ` condition in (8.4.6) combined with `d² = 0`. -/
theorem equivSubcomplex_of_dressSquareZero {E B : Type} [TopologicalSpace E]
    [TopologicalSpace B] (π : E → B) (h : DressSquareZero π) : EquivSubcomplex π := by
  intro k z hz
  refine ⟨hz.2, ?_⟩
  have h0 : dressDiff π k (dressDiff π (k + 1) z) = 0 := by
    have := congrArg (fun f => f z) (h k)
    simpa using this
  show qZeroPart π k (dressDiff π k (dressDiff π (k + 1) z)) = 0
  rw [h0, map_zero]

/-- A chain of `q`-degree `0` only is never in `C^{S¹}` unless it vanishes. -/
theorem qZeroPart_apply_of_mem_equivChain {E B : Type} [TopologicalSpace E]
    [TopologicalSpace B] (π : E → B) {k : ℕ} {z : DressChain π (k + 1)}
    (hz : z ∈ equivChain π k) : qZeroPart π (k + 1) z = 0 :=
  hz.1

end ImplicitAtlas.Full.EQ
