import ImplicitAtlas.Impl.Full.XP.Completion.CurveFamilies.JointGenus
import ImplicitAtlas.Impl.Full.XP.Completion.CurveFamilies.StableSmooth

noncomputable section
open scoped Topology
open Set Filter TopologicalSpace
open ImplicitAtlas.Full ImplicitAtlas.Full.DM ImplicitAtlas.Full.GW
namespace ImplicitAtlas.Impl.Full.XP.Completion.CurveFamilies

open ImplicitAtlas.Full.AN
open ImplicitAtlas.Full.DM.Impl.UniversalProjection
namespace Covers

def sphere : NodalCurve where
  N := RiemannSphere
  C := RiemannSphere
  ν := id
  isQuotientMap := (Homeomorph.refl RiemannSphere).isQuotientMap
  fibre_le_two _ _ _ h _ := Or.inl h
  nodes_finite := Set.finite_empty.subset (by
    rintro _ ⟨a,b,h,ha,hb⟩
    exact False.elim (h (ha.trans hb.symm)))
  connected := inferInstance

theorem sphere_no_nodes : sphere.nodes = ∅ := by
  refine Set.Subset.antisymm ?_ (Set.empty_subset _)
  rintro _ ⟨a,b,h,ha,hb⟩
  exact False.elim (h (ha.trans hb.symm))

theorem sphere_genus : sphere.arithmeticGenus = 0 := by
  haveI : ConnectedSpace sphere.N := (inferInstance : ConnectedSpace RiemannSphere)
  let K : ConnectedComponents sphere.N := ConnectedComponents.mk Attach.s0
  letI : Unique (ConnectedComponents sphere.N) :=
    { default := K
      uniq := by
        intro x
        obtain ⟨a,rfl⟩ := ConnectedComponents.surjective_coe x
        apply ConnectedComponents.coe_eq_coe.mpr
        rw [PreconnectedSpace.connectedComponent_eq_univ,
          PreconnectedSpace.connectedComponent_eq_univ] }
  have hm : ∀ a : sphere.N, ConnectedComponents.mk a = K := fun _ => Subsingleton.elim _ _
  let e : ↥(ConnectedComponents.mk ⁻¹' {K} : Set sphere.N) ≃ₜ sphere.N :=
    { toEquiv := ⟨Subtype.val,fun x => ⟨x,hm x⟩,fun x => Subtype.ext rfl,fun _ => rfl⟩
      continuous_toFun := continuous_subtype_val
      continuous_invFun := continuous_id.subtype_mk _ }
  have hK : sphere.componentGenus K = 0 := by
    unfold NodalCurve.componentGenus
    rw [Attach.finrank_H1_congr e]
    exact (congrArg (· / 2) SphereGenus.riemannSphere_genus_zero).trans (Nat.zero_div 2)
  have hsum : (∑ᶠ i : ConnectedComponents sphere.N, (sphere.componentGenus i : ℤ)) =
      (sphere.componentGenus K : ℤ) := by
    apply finsum_eq_single _ K
    exact fun _ h => False.elim (h (Subsingleton.elim _ _))
  have hc : sphere.numComponents = 1 := Nat.card_unique
  have hn : sphere.numNodes = 0 := by simp [NodalCurve.numNodes,sphere_no_nodes]
  rw [NodalCurve.arithmeticGenus,hsum,hK,hc,hn]
  norm_num

def target {n : ℕ} (q : Fin n → RiemannSphere) (hq : Function.Injective q)
    (h : 3 ≤ n) : StableMarked 0 n := by
  have hg : stableRange 0 n := by unfold stableRange;omega
  let A : MarkedCurve 0 n :=
    { curve := sphere
      mark := q
      legal := ⟨hq,by
        rintro i ⟨a,b,h,ha,hb⟩
        exact h (ha.trans hb.symm)⟩
      genus_eq := by simpa using sphere_genus }
  exact ⟨A,stable_smooth hg A sphere_no_nodes⟩

end Covers

end ImplicitAtlas.Impl.Full.XP.Completion.CurveFamilies
