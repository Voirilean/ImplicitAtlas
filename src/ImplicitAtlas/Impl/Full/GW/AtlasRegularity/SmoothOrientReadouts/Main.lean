import ImplicitAtlas.Impl.Full.GW.AtlasRegularity.SmoothOrientReadouts.Move

/-! Finite observations for the comparison of two smooth-domain charts. -/
namespace ImplicitAtlas.Impl.Full.GW.AtlasRegularity.SmoothOrientReadouts.Main

theorem proved : ImplicitAtlas.Full.GW.SmoothOrient.Readouts := by
  intro E X _ _ _ _ M atlas J β D g n _ _ Idx _ data
  intro _ _ _ c _ τ _ _ I
  dsimp only
  intro _ _ _ e d z he hd
  obtain ⟨A⟩ := gauge_of_smooth he
  obtain ⟨B⟩ := gauge_of_smooth hd
  exact A.readouts_of_local B (A.local_roots A) (A.remark_of_forward A (A.forward A))
    (A.local_roots B) (A.remark_of_forward B (A.forward B))

end ImplicitAtlas.Impl.Full.GW.AtlasRegularity.SmoothOrientReadouts.Main
