import ImplicitAtlas.Impl.Full.XP.Completion.CurveFamilies.JointMarks
import ImplicitAtlas.Impl.Full.XP.Completion.CurveFamilies.Shadow

/-! Stability of either rational attachment follows by retaining every old special
point as a special point and counting the three special points of the inserted sphere. -/
noncomputable section
open scoped Manifold ContDiff Topology
open Function Set
open ImplicitAtlas.Full.DM ImplicitAtlas.Full.GW ImplicitAtlas.Full.AN
open ImplicitAtlas.Full.DM.Impl.UniversalProjection
namespace ImplicitAtlas.Impl.Full.XP.Completion.CurveFamilies.Attach

open ImplicitAtlas.Full.DM.Impl.StableComponents
open ImplicitAtlas.Impl.Full.GW.GromovBubbling.Marks
namespace Joint
variable {g n : ℕ} {Γ : StableMarked g n} (G : Joint Γ)

theorem retained (L : ConnectedComponents Γ.val.curve.N) :
    Sum.inl '' specialOn Γ.val L ⊆ specialOn G.marked (compMap (Sum.inl L)) := by
  rintro _ ⟨z,⟨hz,h⟩,rfl⟩
  refine ⟨?_,?_⟩
  · obtain ⟨a,rfl⟩ := ConnectedComponents.surjective_coe L
    exact mem_fibre_inl hz
  by_cases he : Γ.val.curve.ν z = G.x
  · exact Or.inl ⟨Sum.inr (G.e z),Sum.inl_ne_inr,G.pt_inl he⟩
  rcases h with ⟨w,hne,hw⟩|⟨j,hj⟩
  · refine Or.inl ⟨Sum.inl w,Sum.inl_injective.ne hne,G.pt_eq.mpr ?_⟩
    rw [G.key_inl_ne he,G.key_inl_ne (show Γ.val.curve.ν w ≠ G.x from hw ▸ he),hw]
  refine Or.inr ⟨j.castSucc,?_⟩
  change G.marks _ = G.pt _
  rw [G.marks_old]
  apply G.pt_eq.mpr
  rw [G.key_oldPoint_ne (hj.symm ▸ he),G.key_inl_ne he,hj]

theorem sphere_points :
    2 < (specialOn G.marked G.sphereComp).ncard := by
  let P := specialOn G.marked G.sphereComp
  have he (s : RiemannSphere) (hs : ∃ a, Γ.val.curve.ν a = G.x ∧ G.e a = s) :
      Sum.inr s ∈ P := by
    obtain ⟨a,ha,rfl⟩ := hs
    exact ⟨(mem_sphereComp _).mpr ⟨_,rfl⟩,Or.inl ⟨Sum.inl a,Sum.inr_ne_inl,(G.pt_inl ha).symm⟩⟩
  have h0 := he _ G.zero
  have h1 : Sum.inr s1 ∈ P := by
    rcases G.one with h|⟨j,hj⟩
    · exact he _ h
    refine ⟨(mem_sphereComp _).mpr ⟨_,rfl⟩,Or.inr ⟨j.castSucc,?_⟩⟩
    change G.marks _ = G.pt _
    rw [G.marks_old,G.oldPoint_eq hj]
  have h2 : Sum.inr s2 ∈ P :=
    ⟨(mem_sphereComp _).mpr ⟨_,rfl⟩,Or.inr ⟨Fin.last n,G.marks_last⟩⟩
  have hsub : {Sum.inr s1,Sum.inr s2} ⊆ P \ {Sum.inr s0} :=
    insert_subset ⟨h1,Sum.inr_injective.ne s01.symm⟩
      (singleton_subset_iff.mpr ⟨h2,Sum.inr_injective.ne s02.symm⟩)
  have hfin := specialOn_finite G.marked G.sphereComp
  have hcard := ncard_le_ncard hsub hfin.diff
  rw [ncard_pair (Sum.inr_injective.ne s12),ncard_diff_singleton_of_mem h0 hfin] at hcard
  change 2 < P.ncard
  omega

theorem stable (hg : stableRange g n) : IsStable (markedRelation g (n+1)) G.marked := by
  apply stableCriterion G.marked (by unfold stableRange at *; omega)
  rintro K ⟨h0,hfin,h2⟩
  obtain ⟨L|u,rfl⟩ := compMap_bijective.2 K
  · apply noUnstableRational_of_isStable g n Γ.val Γ.property L
    refine ⟨(G.genus_inl L).symm.trans h0,specialOn_finite _ _,le_trans ?_ h2⟩
    have he := ncard_le_ncard (G.retained L) hfin
    rwa [ncard_image_of_injOn Sum.inl_injective.injOn] at he
  exact (not_lt.mpr h2) G.sphere_points

def object (hg : stableRange g n) : StableMarked g (n+1) := ⟨G.marked,G.stable hg⟩

def stabilization (hg : stableRange g n) : Stabilization (n := n) (r := 1) (G.object hg).val :=
  by
    have h := Contraction.step G.contractsOne (Contraction.iso (MarkedCurve.Iso.refl Γ.val))
    exact ⟨hg,Γ,G.proj,h⟩

end Joint
end ImplicitAtlas.Impl.Full.XP.Completion.CurveFamilies.Attach
