import ImplicitAtlas.Impl.Full.XP.Completion.CurveFamilies.JointStable

/-! A rational tail as the union of the old curve and a sphere meeting at infinity. -/
noncomputable section
open scoped Manifold ContDiff Topology
open Function Set
open ImplicitAtlas.Full.DM ImplicitAtlas.Full.GW ImplicitAtlas.Full.AN
open ImplicitAtlas.Full.DM.Impl.UniversalProjection
namespace ImplicitAtlas.Impl.Full.XP.Completion.CurveFamilies.Attach

namespace Joint
variable {g n : ℕ} (Γ : StableMarked g n) (i : Fin n)

def sphere (p : (tail Γ i).Glued) : RiemannSphere :=
  Sum.elim (fun _ => s0) id ((tail Γ i).code p)

theorem sphere_inr (s : RiemannSphere) : sphere Γ i ((tail Γ i).pt (Sum.inr s)) = s := rfl

theorem sphere_inl (z : Γ.val.curve.N) : sphere Γ i ((tail Γ i).pt (Sum.inl z)) = s0 := by
  let G := tail Γ i
  change Sum.elim (fun _ => s0) id (G.key (Sum.inl z)) = s0
  by_cases h : Γ.val.curve.ν z = G.x
  · rw [G.key_inl_eq h]
    rfl
  rw [G.key_inl_ne h]
  rfl

theorem sphere_continuous : Continuous (sphere Γ i) := by
  let G := tail Γ i
  have hq : Topology.IsQuotientMap G.pt := isQuotientMap_quot_mk
  rw [hq.continuous_iff]
  have h : sphere Γ i ∘ G.pt = Sum.elim (fun _ => s0) id := by
    funext z
    cases z with
    | inl z => exact sphere_inl Γ i z
    | inr s => rfl
  rw [h]
  exact continuous_const.sum_elim continuous_id

theorem sphere_ext {p q : (tail Γ i).Glued}
    (hp : (tail Γ i).proj p = (tail Γ i).proj q) (hs : sphere Γ i p = sphere Γ i q) : p = q := by
  let G := tail Γ i
  by_cases h : G.proj p = G.x
  · obtain ⟨s,rfl⟩ := (G.proj_eq_x_iff p).mp h
    obtain ⟨t,rfl⟩ := (G.proj_eq_x_iff q).mp (hp.symm.trans h)
    exact congrArg (fun u => G.pt (Sum.inr u)) (show s = t from hs)
  exact G.eq_of_proj_eq hp h

theorem covered (p : (tail Γ i).Glued) :
    (tail Γ i).proj p = Γ.val.mark i ∨ sphere Γ i p = s0 := by
  obtain ⟨z|s,rfl⟩ := (tail Γ i).pt_surjective p
  · exact Or.inr (sphere_inl Γ i z)
  exact Or.inl rfl

theorem sphere_old (j : Fin n) (hj : j ≠ i) :
    sphere Γ i ((tail Γ i).marks j.castSucc) = s0 := by
  rw [(tail Γ i).marks_old,(tail Γ i).oldPoint_ne (Γ.val.legal.1.ne hj)]
  exact sphere_inl Γ i _

theorem sphere_first : sphere Γ i ((tail Γ i).marks i.castSucc) = s1 := by
  rw [(tail Γ i).marks_old,(tail Γ i).oldPoint_eq (j := i) rfl]
  rfl

theorem sphere_last : sphere Γ i ((tail Γ i).marks (Fin.last n)) = s2 := by
  rw [(tail Γ i).marks_last]
  rfl

end Joint
end ImplicitAtlas.Impl.Full.XP.Completion.CurveFamilies.Attach
