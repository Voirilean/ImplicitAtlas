import ImplicitAtlas.Impl.Full.DM.UniversalProjection.Surjectivity.SphereAttachment.Basic

open ImplicitAtlas.Full.DM

theorem verify_PRC05S_ATTACH_tail (g n : ℕ) (hg : stableRange g n) (Γ : StableMarked g n) (i : Fin n) :
    ∃ (A : StableMarked g (n+1)) (s : Stabilization (n := n) (r := 1) A.val),
      lastImage A s = ⟨Γ, Γ.val.mark i⟩ :=
  ImplicitAtlas.Full.DM.Impl.UniversalProjection.SphereAttachment.tail_lift g n hg Γ i

theorem verify_PRC05S_ATTACH_bridge (g n : ℕ) (hg : stableRange g n) (Γ : StableMarked g n)
    (x : Γ.val.curve.C) (hx : x ∈ Γ.val.curve.nodes) :
    ∃ (A : StableMarked g (n+1)) (s : Stabilization (n := n) (r := 1) A.val),
      lastImage A s = ⟨Γ, x⟩ :=
  ImplicitAtlas.Full.DM.Impl.UniversalProjection.SphereAttachment.bridge_lift g n hg Γ x hx