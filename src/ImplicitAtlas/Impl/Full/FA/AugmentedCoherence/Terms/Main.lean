/-
Assembly of the term-level coherence laws for the augmented flow diagrams
(Pardon §7.3, (7.3.3), Definition 7.3.3, and (7.3.10)):
`Coherent`, `ObsCoherent`, and `PushCoherent`.
-/
import ImplicitAtlas.Impl.Full.FA.AugmentedCoherence.Extend.Main
import ImplicitAtlas.Impl.Full.FA.AugmentedCoherence.ExtendPush.Main
import ImplicitAtlas.Impl.Full.FA.AugmentedCoherence.Obs.Main
import ImplicitAtlas.Impl.Full.FA.AugmentedCoherence.SStar.Main

open CategoryTheory

noncomputable section

namespace ImplicitAtlas.Full.FA.AugmentedCoherence

open ImplicitAtlas.Full.FA.AugmentedFlow

variable {Z : SemiBase.{0}} {P : Generators.{0, 0} Z} {D : FlowCategoryDiagram Z P}
  {A : CornerAtlas D} [∀ t, Finite (A.index t)] {R : Type} [CommRing R]
  (data : AugmentationData A R) (t : FlowTriple P)

/-- Term-level coherence of the enlargement and pushforward maps in (7.3.3). -/
theorem coherent : Coherent data t where
  extend_self h := (extendSelfTrans data t).1 h
  extend_trans hs h' h := (extendSelfTrans data t).2 hs h' h
  extend_push h h' hu := extendPush data t h h' hu

/-- Naturality of the term-level map `s_*` (7.3.10) with respect to `relMap`. -/
theorem pushCoherent : PushCoherent data t where
  natural {_ _ _ _} _ i l r := by
    unfold relMap
    rw [shiftMap_comp, Category.assoc, (sStarTerms data t).1 l i, (sStarTerms data t).2 (l.trans i) r]

/-- All three term-level coherence predicates for `AugmentationData` at a flow triple `t`. -/
theorem terms : Coherent data t ∧ ObsCoherent data t ∧ PushCoherent data t :=
  ⟨coherent data t, obsCoherent data t, pushCoherent data t⟩

end ImplicitAtlas.Full.FA.AugmentedCoherence
