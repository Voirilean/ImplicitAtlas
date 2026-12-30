import ImplicitAtlas.Impl.Full.XP.Completion.CurveFamilies.CoverPair

noncomputable section
open scoped Manifold ContDiff Topology
open Set Filter TopologicalSpace
namespace ImplicitAtlas.Impl.Full.XP.Completion.CurveFamilies.Covers


namespace Pairing

variable {N E : Type} [TopologicalSpace N] [LocallyConnectedSpace N]
  (br : E × Bool → N) (hi : Function.Injective br)

theorem part_open (P : ConnectedComponents N → Prop) :
    IsOpen {x : N | P (ConnectedComponents.mk x)} := by
  refine isOpen_iff_mem_nhds.mpr ?_
  intro x hx
  filter_upwards [isOpen_connectedComponent.mem_nhds (mem_connectedComponent (x := x))] with y hy
  have he : ConnectedComponents.mk y = ConnectedComponents.mk x :=
    ConnectedComponents.coe_eq_coe'.mpr hy
  exact show P (ConnectedComponents.mk y) from he.symm ▸ (show P (ConnectedComponents.mk x) from hx)

theorem color_unique (hc : ConnectedSpace (Base br hi))
    (w : ConnectedComponents N → ℚ)
    (h : ∀ e, w (ConnectedComponents.mk (br (e,true))) =
      w (ConnectedComponents.mk (br (e,false)))) (x y : N) :
    w (ConnectedComponents.mk x) = w (ConnectedComponents.mk y) := by
  haveI := hc
  let U := {z : N | w (ConnectedComponents.mk z) = w (ConnectedComponents.mk x)}
  have ho : IsOpen U := part_open (fun c => w c = w (ConnectedComponents.mk x))
  have hc' : IsClosed U := isOpen_compl_iff.mp (part_open (fun c => w c ≠ w (ConnectedComponents.mk x)))
  have he : point br hi ⁻¹' (point br hi '' U) = U := by
    ext a
    constructor
    · rintro ⟨b,hb,he⟩
      have hw : w (ConnectedComponents.mk b) = w (ConnectedComponents.mk a) := by
        rcases (point_eq br hi b a).mp he with h'|⟨e,v,v',rfl,rfl⟩
        · rw [h']
        cases v <;> cases v'
        · rfl
        · exact (h e).symm
        · exact h e
        · rfl
      exact hw.symm.trans hb
    exact fun h => ⟨a,h,rfl⟩
  have hu : IsClopen (point br hi '' U) :=
    ⟨(quotient_map br hi).isClosed_preimage.mp (he.symm ▸ hc'),
     (quotient_map br hi).isOpen_preimage.mp (he.symm ▸ ho)⟩
  have hU : point br hi '' U = univ := hu.eq_univ ⟨_,x,rfl,rfl⟩
  have hy : y ∈ U := by rw [← he,hU];exact mem_univ _
  exact Eq.symm hy

theorem component_bound [Fintype E] [Fintype (ConnectedComponents N)]
    (hc : ConnectedSpace (Base br hi)) (x : N) :
    Fintype.card (ConnectedComponents N) ≤ Fintype.card E + 1 := by
  let L : (ConnectedComponents N → ℚ) →ₗ[ℚ] (E → ℚ) × ℚ :=
    { toFun := fun w =>
        (fun e => w (ConnectedComponents.mk (br (e,true))) -
          w (ConnectedComponents.mk (br (e,false))), w (ConnectedComponents.mk x))
      map_add' := by
        intro a b
        apply Prod.ext
        · funext e
          simp only [Pi.add_apply,Prod.fst_add]
          ring
        rfl
      map_smul' := by
        intro a b
        apply Prod.ext
        · funext e
          simp [mul_sub]
        rfl }
  have hL : Function.Injective L := by
    apply (injective_iff_map_eq_zero L).mpr
    intro w hw
    have hw' : ∀ e, w (ConnectedComponents.mk (br (e,true))) =
        w (ConnectedComponents.mk (br (e,false))) :=
      fun e => sub_eq_zero.mp (congrFun (congrArg Prod.fst hw) e)
    funext K
    obtain ⟨y,rfl⟩ := ConnectedComponents.surjective_coe K
    exact (color_unique br hi hc w hw' y x).trans (congrArg Prod.snd hw)
  have h := LinearMap.finrank_le_finrank_of_injective hL
  simpa only [Module.finrank_prod,Module.finrank_pi,Module.finrank_self] using h

end Pairing

end ImplicitAtlas.Impl.Full.XP.Completion.CurveFamilies.Covers
