import ImplicitAtlas.Specs.Full.GW.AtlasRegularityStages
import ImplicitAtlas.Impl.Full.GW.AtlasRegularity.Change.Iso.Basic

open ImplicitAtlas.Full.GW
open ImplicitAtlas.Full.GW.Vertical
open ImplicitAtlas.Full.GW.AtlasRegularityStages

theorem verify_XT3_GW_REG_CHANGE_ISO :
    Statement (fun {_ _} _ _ _ _ {_ _ J _ _ Idx} _ data β _ =>
      ∀ A : Finset Idx, ∀ a b : StableThickened J β (FinFam data A), a.classOf = b.classOf →
        ∀ k' p', ∀ (N : Model b.val k' p') (h : Chart N),
          ∃ (M' : Model a.val k' p') (h' : Chart M'),
            Function.Surjective (fderiv ℝ h'.F h'.center) ↔
              Function.Surjective (fderiv ℝ h.F h.center)) :=
  @ImplicitAtlas.Impl.Full.GW.AtlasRegularity.Change.Iso.Basic.proved
