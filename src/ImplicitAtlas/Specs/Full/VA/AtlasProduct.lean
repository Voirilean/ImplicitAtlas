import Mathlib
import ImplicitAtlas.Specs.Full.VA.AtlasProductCore
import ImplicitAtlas.Specs.Full.VA.VirtualCycleStatement

/- Re-export of the three definitions locked by the target of VA08 (they live in
`ImplicitAtlas.Full.VA` already; the export keeps the short names stable for downstream
users of this file). -/
export ImplicitAtlas.Full.VA (productBoundary productSupport productRegular)

/-!
# Pardon Def. 6.3.1–2 · Product atlases, compactly supported exterior product and the
virtual fundamental cycle (card VA08, VA-group sink)

This file is the re-export point of card VA08.  The content lives in

* `Specs/Full/VA/AtlasProductCore.lean` (card VA08A): `productBoundary`, `productSupport`,
  `productRegular`, the product implicit atlas `A₁ ⊔ A₂` on `ι ⊕ κ` (Pardon Def. 6.3.1), the
  Koszul orientation lines of a product stratification, and the relative exterior product
  (6.3.1)–(6.3.3) (Pardon Def. 6.3.2);
* `Specs/Full/VA/VirtualCycleStatement.lean` (card VA08B): the parameter-free statement
  `VirtualCycle : Prop` collecting the conclusions of §§4–6 over the raw inputs.

Definitional lemmas for the three definitions used by the target are in
`Impl/Full/VA/AtlasProduct/Basic.lean`.
-/
