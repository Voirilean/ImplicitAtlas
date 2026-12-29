import ImplicitAtlas.Impl.Full.XP.Completion.SteenrodAndComparison.CanonicalOrientation.Chart.Product
import ImplicitAtlas.Specs.Full.SA.SectionEuler
import ImplicitAtlas.Impl.Full.SA.SectionEuler.Coefficients

open Bundle TopologicalSpace
open scoped Manifold ContDiff Topology
open ImplicitAtlas ImplicitAtlas.Full ImplicitAtlas.Full.SA

noncomputable section
namespace ImplicitAtlas.Impl.Full.XP.Completion.SteenrodAndComparison.EulerData.Sign.RegularCase
set_option maxHeartbeats 2200000
set_option synthInstance.maxHeartbeats 500000

section ZeroSliceChart
open TopologicalSpace
open scoped Topology
variable {B V N Z : Type} [TopologicalSpace B] [TopologicalSpace V] [TopologicalSpace N]
    [TopologicalSpace Z] [Zero N]
    (X : Set B) (P : PartialHomeomorph B (N × V))
    (hP : ∀ y ∈ P.source, (P y).1 = 0 ↔ y ∈ X)

include hP in
theorem slice_embed (g : C(Z,V)) (hg : Topology.IsOpenEmbedding g)
    (h : ∀ z, (0,g z) ∈ P.target) :
    ∃ f : C(Z,↥X), Topology.IsOpenEmbedding f ∧
      ∀ z, (f z).val ∈ P.source ∧ P (f z).val = (0,g z) := by
  have h0 (z : Z) : P.symm (0,g z) ∈ X :=
    (hP _ (P.map_target (h z))).mp (congrArg Prod.fst (P.right_inv (h z)))
  let f : C(Z,↥X) :=
    ⟨fun z => ⟨P.symm (0,g z),h0 z⟩,
      (P.symm.continuousOn.comp_continuous (continuous_const.prod_mk g.continuous) h).subtype_mk _⟩
  have hf (z : Z) : (f z).val ∈ P.source ∧ P (f z).val = (0,g z) :=
    ⟨P.map_target (h z),P.right_inv (h z)⟩
  refine ⟨f,Topology.IsOpenEmbedding.of_continuous_injective_isOpenMap f.continuous ?_ ?_,hf⟩
  · intro z w he
    exact hg.injective (congrArg Prod.snd (((hf z).2.symm.trans
      (congrArg (fun u : ↥X => P u.val) he)).trans (hf w).2))
  intro W hW
  have e : f '' W = Subtype.val ⁻¹' (P.symm '' (P.target ∩ Prod.snd ⁻¹' (g '' W))) := by
    ext y
    constructor
    · rintro ⟨z,hz,rfl⟩
      exact ⟨(0,g z),⟨h z,z,hz,rfl⟩,rfl⟩
    · rintro ⟨u,⟨hu,z,hz,he⟩,hy⟩
      have h0' := (hP _ (P.map_target hu)).mpr (hy.symm ▸ y.2)
      rw [P.right_inv hu] at h0'
      have heq : (0,g z) = u := Prod.ext h0'.symm he
      exact ⟨z,hz,Subtype.ext ((congrArg P.symm heq).trans hy)⟩
  rw [e]
  exact (P.symm.isOpen_image_of_subset_source
    (P.open_target.inter ((hg.isOpenMap W hW).preimage continuous_snd))
    Set.inter_subset_left).preimage continuous_subtype_val

include hP in
theorem zero_projection (U : Opens B) :
    ∃ (W : Opens B) (_ : W ≤ U) (ρ : C(W,↥X)),
      (∀ z ∈ U, z ∈ P.source → z ∈ X → z ∈ W) ∧
      (∀ z : ↥X, ∀ h : z.val ∈ W, ρ ⟨z.val,h⟩ = z) ∧
      ∀ z : W, z.val ∈ P.source ∧ (ρ z).val ∈ P.source ∧ P (ρ z).val = (0,(P z.val).2) := by
  let W : Opens B := ⟨(U : Set B) ∩ (P.source ∩ {z | (0,(P z).2) ∈ P.target}), by
    apply U.2.inter
    rw [isOpen_iff_mem_nhds]
    intro z hz
    have h : ContinuousAt (fun x => ((0 : N),(P x).2)) z :=
      continuousAt_const.prod ((P.continuousOn.continuousAt
        (P.open_source.mem_nhds hz.1)).snd)
    exact Filter.inter_mem (P.open_source.mem_nhds hz.1) (h (P.open_target.mem_nhds hz.2))⟩
  have ht (z : W) : (0,(P z.val).2) ∈ P.target := z.2.2.2
  have hv (z : W) : P.symm (0,(P z.val).2) ∈ X :=
    (hP _ (P.map_target (ht z))).mp (congrArg Prod.fst (P.right_inv (ht z)))
  have hc : Continuous (fun z : W => P z.val) :=
    P.continuousOn.comp_continuous continuous_subtype_val (fun z => z.2.2.1)
  let ρ : C(W,↥X) := ⟨fun z => ⟨P.symm (0,(P z.val).2),hv z⟩,
    (P.symm.continuousOn.comp_continuous (continuous_const.prod_mk hc.snd) ht).subtype_mk _⟩
  refine ⟨W,fun _ h => h.1,ρ,?_,?_,fun z => ⟨z.2.2.1,P.map_target (ht z),P.right_inv (ht z)⟩⟩
  · intro z hz hz' h
    refine ⟨hz,hz',?_⟩
    change (0,(P z).2) ∈ P.target
    rw [← (hP _ hz').mpr h]
    exact P.map_source hz'
  · intro z hz
    apply Subtype.ext
    change P.symm (0,(P z.val).2) = z.val
    rw [← (hP _ hz.2.1).mpr z.2]
    exact P.left_inv hz.2.1

end ZeroSliceChart
#print axioms slice_embed
#print axioms zero_projection
end ImplicitAtlas.Impl.Full.XP.Completion.SteenrodAndComparison.EulerData.Sign.RegularCase
end

