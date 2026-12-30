import ImplicitAtlas.Impl.Full.XP.Completion.CurveFamilies.TailSphere

/-! A node away from the new sphere comes from the original curve. On a
one-point attachment, infinity is the sole node on the new sphere. -/
noncomputable section
open Set
open ImplicitAtlas.Full.DM ImplicitAtlas.Full.GW ImplicitAtlas.Full.AN
namespace ImplicitAtlas.Impl.Full.XP.Completion.CurveFamilies.Attach.Joint
variable {g n : ℕ} {Γ : StableMarked g n} (G : Joint Γ)

theorem image_node (p : G.Glued) :
    p ∈ G.nodeSet ↔ G.code p ∈ G.code '' G.nodeSet := by
  refine ⟨fun h => ⟨p,h,rfl⟩,?_⟩
  rintro ⟨q,hq,e⟩
  exact G.code_injective e ▸ hq

theorem old_node (p : G.Glued) (hp : G.proj p ≠ G.x) :
    p ∈ G.nodeSet ↔ G.proj p ∈ Γ.val.curve.nodes := by
  have hc : G.code p = Sum.inl (G.proj p) := by
    obtain ⟨z|s,rfl⟩ := G.pt_surjective p
    · exact G.key_inl_ne hp
    exact False.elim (hp rfl)
  rw [image_node G p,G.code_nodes,hc]
  constructor
  · rintro (⟨q,hq,h⟩|⟨q,_,h⟩)
    · exact Sum.inl.inj h ▸ hq.1
    exact False.elim (Sum.inr_ne_inl h)
  exact fun h => Or.inl ⟨_,⟨h,hp⟩,rfl⟩

theorem pole_node (Γ : StableMarked g n) (i : Fin n) (s : RiemannSphere) :
    (tail Γ i).pt (Sum.inr s) ∈ (tail Γ i).nodeSet ↔ s = s0 := by
  let A := tail Γ i
  rw [image_node A _,A.code_nodes]
  change Sum.inr s ∈ Sum.inl '' (Γ.val.curve.nodes \ {A.x}) ∪
    Sum.inr '' (A.e '' (Γ.val.curve.ν ⁻¹' {A.x})) ↔ s = s0
  constructor
  · rintro (⟨q,_,h⟩|⟨q,⟨z,_,rfl⟩,h⟩)
    · exact False.elim (Sum.inl_ne_inr h)
    exact (Sum.inr.inj h).symm
  rintro rfl
  obtain ⟨z,hz,he⟩ := A.zero
  exact Or.inr ⟨s0,⟨z,hz,he⟩,rfl⟩

end ImplicitAtlas.Impl.Full.XP.Completion.CurveFamilies.Attach.Joint
