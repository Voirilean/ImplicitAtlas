import ImplicitAtlas.Impl.Full.GW.AtlasRegularity.Change.Up.Boot

/-!
# Target entry point for `XT3_GW_REG_CHANGE_UP`

Proves Pardon §9.2.3 / B.5.2 upward transfer of surjectivity of the vertical linearization
from a `(k, p)` model to a higher-order `(k₀, 2)` model whenever `max (k + 2) 6 ≤ k₀`.
-/

noncomputable section

namespace ImplicitAtlas.Impl.Full.GW.AtlasRegularity.Change.Up.Basic

open ImplicitAtlas.Full.GW
open ImplicitAtlas.Full.GW.Vertical
open ImplicitAtlas.Full.GW.AtlasRegularityStages

theorem proved :
    Statement (fun {_ _} _ _ _ _ {_ _ J _ _ Idx} _ data β _ =>
      Construction data β →
        ∀ A : Finset Idx, ∀ a : StableThickened J β (FinFam data A),
          ∀ k p k₀, max (k + 2) 6 ≤ k₀ →
            ∀ (M : Model a.val k p) (M₀ : Model a.val k₀ 2) (f : Chart M) (f₀ : Chart M₀),
              Function.Surjective (fderiv ℝ f.F f.center) →
                Function.Surjective (fderiv ℝ f₀.F f₀.center)) :=
  fun _ _ _ _ _ _ _ _ _ _ _ data hC A a k p k₀ hk M M₀ f f₀ hf =>
    change_up data hC A a k p k₀ hk M M₀ f f₀ hf

end ImplicitAtlas.Impl.Full.GW.AtlasRegularity.Change.Up.Basic
