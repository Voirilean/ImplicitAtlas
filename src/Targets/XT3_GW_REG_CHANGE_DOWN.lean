import ImplicitAtlas.Specs.Full.GW.AtlasRegularityStages
import ImplicitAtlas.Impl.Full.GW.AtlasRegularity.Change.Down.Basic

open ImplicitAtlas.Full.GW
open ImplicitAtlas.Full.GW.Vertical
open ImplicitAtlas.Full.GW.AtlasRegularityStages

theorem verify_XT3_GW_REG_CHANGE_DOWN :
    Statement (fun {_ _} _ _ _ _ {_ _ J _ _ Idx} _ data β _ =>
      Construction data β →
        ∀ A : Finset Idx, ∀ a : StableThickened J β (FinFam data A),
          ∀ k p k₀, max (k + 2) 6 ≤ k₀ →
            ∀ (M : Model a.val k p) (M₀ : Model a.val k₀ 2) (f : Chart M) (f₀ : Chart M₀),
              Function.Surjective (fderiv ℝ f₀.F f₀.center) →
                Function.Surjective (fderiv ℝ f.F f.center)) :=
  @ImplicitAtlas.Impl.Full.GW.AtlasRegularity.Change.Down.Basic.proved
