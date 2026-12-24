import ImplicitAtlas.Impl.Full.DM.UniversalProjection.Surjectivity.SmoothPoint

open ImplicitAtlas.Full.DM

theorem verify_PRC05S_SMOOTH (g n : ℕ) (hg : stableRange g n) (Γ : StableMarked g n) (x : Γ.val.curve.C)
    (hx : x ∉ Γ.val.curve.nodes) (hxm : x ∉ Set.range Γ.val.mark) :
    ∃ (A : StableMarked g (n+1)) (s : Stabilization (n := n) (r := 1) A.val),
      lastImage A s = ⟨Γ, x⟩ :=
  ImplicitAtlas.Full.DM.Impl.UniversalProjection.SmoothPoint.smoothPoint_lift g n hg Γ x hx hxm