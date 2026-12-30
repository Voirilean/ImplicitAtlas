import ImplicitAtlas.Impl.Full.XP.Completion.CurveFamilies.Density

/-! On a common neighbourhood of the central parameter, the remaining
nodes are exactly the zero coordinates of the smoothing vector. -/
noncomputable section
open ImplicitAtlas.Full ImplicitAtlas.Full.DM ImplicitAtlas.Full.GW
open ImplicitAtlas.Impl.Full.XP.TerminalAnalysis.RecoveredCurveFamilies.Charts.Node
open Set Filter
open scoped Manifold Topology ContDiff
open Universality.Existence.BufferedCousin
namespace ImplicitAtlas.Impl.Full.XP.Completion.CurveFamilies.Smoothing
variable {g n : ℕ} {F : CurveFamilyData g n} {b : F.B} (D : WorkingCover F b)

theorem tube :
    ∀ᶠ a in 𝓝 b, a ∈ D.Vn ∧ ∀ x ∈ (F.obj a).val.curve.nodes,
      ∃ j, (F.realise a x).val ∈ D.O j := by
  let G := F.F.smoothLocus 𝓘(ℝ, BaseModel g n) 𝓘(ℝ, TotalModel g n) ∪ ⋃ j, D.O j
  have ho : IsOpen G := F.geom.open_smooth.union (isOpen_iUnion D.hO)
  have hG : ∀ z, F.F.proj z = b → z ∈ G := by
    intro z hz
    obtain ⟨x,hx⟩ := (F.realise b).surjective ⟨z,hz⟩
    have he : (F.realise b x).val = z := congrArg Subtype.val hx
    rw [← he]
    refine or_iff_not_imp_left.mpr fun h => ?_
    obtain ⟨i,rfl⟩ := D.hq_all x ((singular F b x).mp h)
    exact mem_iUnion.mpr ⟨i,D.hpO i⟩
  obtain ⟨U,hU,hb,hUG⟩ := IsomRigid.Limit.Basic.fibre_tube F b G ho hG
  filter_upwards [hU.mem_nhds hb,D.hVn.mem_nhds D.hbVn] with a ha hv
  refine ⟨hv,fun x hx => ?_⟩
  have hm : (F.realise a x).val ∈ G := hUG (F.realise a x).val
    (show F.F.proj (F.realise a x).val ∈ U by rwa [(F.realise a x).property])
  exact mem_iUnion.mp (hm.resolve_left ((singular F a x).mpr hx))

theorem strata :
    ∀ᶠ a in 𝓝 b, ∃ e : {j : Fin D.δ // D.τ j a = 0} ≃ ↥(F.obj a).val.curve.nodes,
      ∀ j, (F.realise a (e j).val).val = D.Z j.val a 0 0 := by
  filter_upwards [tube D] with a ha
  let I := {j : Fin D.δ // D.τ j a = 0}
  let S := ↥(F.obj a).val.curve.nodes
  have hz : ∀ j : I, ∃ x : S, (F.realise a x.val).val = D.Z j.val a 0 0 ∧
      (F.realise a x.val).val ∈ D.Oplus j.val := by
    intro j
    have hp : ‖(0 : ℂ)‖ < D.δr := by rw [norm_zero];exact D.hδr
    obtain ⟨ho,he,hx,hy⟩ := D.work_inverse j.val a ha.1 _ _ hp hp (by rw [j.property,zero_mul])
    obtain ⟨x,h⟩ := (F.realise a).surjective ⟨_,he⟩
    have h' : (F.realise a x).val = D.Z j.val a 0 0 := congrArg Subtype.val h
    have h'' := D.O_subset j.val ho
    have hn : x ∈ (F.obj a).val.curve.nodes := by
      apply (singular F a x).mp
      rw [h']
      exact (D.hns j.val _ h'').mpr ⟨hx,hy⟩
    exact ⟨⟨x,hn⟩,h',h' ▸ h''⟩
  choose f hf hm using hz
  have hi : Function.Injective f := by
    intro i j he
    by_contra h
    exact disjoint_left.mp (D.hdisj i.val j.val (mt Subtype.ext h)) (hm i) (he ▸ hm j)
  have hs : Function.Surjective f := by
    intro x
    obtain ⟨i,ho⟩ := ha.2 _ x.property
    let z := (F.realise a x.val).val
    have he : F.F.proj z = a := (F.realise a x.val).property
    have hm := D.O_subset i ho
    obtain ⟨hx,hy⟩ := (D.hns i z hm).mp ((singular F a x.val).mpr x.property)
    have hτ : D.τ i a = 0 := by rw [← he,← D.hprod i z hm,hx,zero_mul]
    let j : I := ⟨i,hτ⟩
    refine ⟨j,Subtype.ext ((F.realise a).injective (Subtype.ext ?_))⟩
    exact (hf j).trans (by
      have hw : D.Z i (F.F.proj z) (D.X i z) (D.Y i z) = z := D.work_inverse_left ho
      rwa [he,hx,hy] at hw)
  exact ⟨Equiv.ofBijective f ⟨hi,hs⟩,hf⟩

end ImplicitAtlas.Impl.Full.XP.Completion.CurveFamilies.Smoothing
