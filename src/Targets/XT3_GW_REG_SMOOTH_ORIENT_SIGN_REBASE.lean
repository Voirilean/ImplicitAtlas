import ImplicitAtlas.Specs.Full.EL.IntegralOrientation
import ImplicitAtlas.Specs.Full.GW.SmoothOrientIndexFrame
import ImplicitAtlas.Impl.Full.GW.SmoothOrientSignRebase.Main

theorem verify_XT3_GW_REG_SMOOTH_ORIENT_SIGN_REBASE :
    ∀ {m d : ℕ} (a : ImplicitAtlas.Full.GW.SmoothOrient.IndexFrame.ModelAt m d)
      (F : ImplicitAtlas.Full.GW.SmoothOrient.IndexFrame.Q m d ≃ₗ[ℝ]
        ImplicitAtlas.Full.GW.SmoothOrient.IndexFrame.Q m d),
      (a.rebase F).value =
        ImplicitAtlas.Full.EL.orientationRayValue a.value (LinearMap.det F.toLinearMap) :=
  @ImplicitAtlas.Impl.Full.GW.SmoothOrientSignRebase.Main.proved
