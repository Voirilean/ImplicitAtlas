import Mathlib
import VirtualFundamentalClass.Specs.SingularHomology
import VirtualFundamentalClass.Specs.RelativeOrientation
import VirtualFundamentalClass.Impl.Homology.InjectiveChainMap
import ImplicitAtlas.Impl.Homology.AnnulusDisc.Basic

/-!
# The boundary map of the pair `(ℝ², ℝ² ∖ 0)` on relative two-chains

The connecting homomorphism of the pair (Hatcher §2.1, p. 117, and §2.2) at the level of
rational singular chains: the boundary of a relative two-cycle is a one-cycle of the punctured
plane, its class depends exactly on the relative class of the two-chain, and it is linear in the
chain.
-/

open CategoryTheory TopCat AlgebraicTopology
open scoped Manifold ContDiff Topology

noncomputable section

namespace ImplicitAtlas.Impl.Homology.SurfaceTop

open VFC ImplicitAtlas.Impl.Homology.MayerVietoris

/-- The plane without the origin. -/
abbrev PuncturedPlane : Type := ↥(({0} : Set (VFC.Rn 2))ᶜ)

/-- The inclusion of the punctured plane. -/
def punctureIncl : C(PuncturedPlane, VFC.Rn 2) := ⟨Subtype.val, continuous_subtype_val⟩

theorem punctureIncl_injective : Function.Injective punctureIncl := Subtype.val_injective

/-- The reference triangle around the origin. -/
def rankReferenceTriangle : C(VFC.DeltaQ 2, VFC.Rn 2) :=
  ⟨fun u => VFC.barySimplex 1 u, by
    refine (PiLp.continuous_equiv_symm 2 (fun _ : Fin 2 => ℝ)).comp (continuous_pi fun i => ?_)
    refine continuous_const.mul (Continuous.sub ?_ continuous_const)
    exact NNReal.continuous_coe.comp ((continuous_apply i.succ).comp continuous_subtype_val)⟩

/-- The reference two-chain. -/
def rankReferenceChain : (VFC.CQ (VFC.Rn 2)).X 2 := VFC.simplexChain rankReferenceTriangle 1

/-- The class of the boundary of a relative two-chain in the punctured plane. -/
def PlaneBoundaryClass (z : (VFC.CQ (VFC.Rn 2)).X 2) (c : VFC.HQ 1 PuncturedPlane) : Prop :=
  ∃ (u : (VFC.CQ PuncturedPlane).X 1) (hu : IsCyc 1 u),
    (VFC.CQ (VFC.Rn 2)).d 2 1 z = VFC.onChains 1 punctureIncl u ∧ c = cls u hu

private theorem incl_inj (q : ℕ) : Function.Injective (onChains q punctureIncl) :=
  onChains_injective_of_injective _ punctureIncl_injective q

private theorem incl_add (q : ℕ) (a b : (CQ PuncturedPlane).X q) :
    onChains q punctureIncl (a + b) = onChains q punctureIncl a + onChains q punctureIncl b := by
  unfold onChains
  exact map_add _ _ _

private theorem isCyc_of_boundary {z : (VFC.CQ (VFC.Rn 2)).X 2}
    {u : (VFC.CQ PuncturedPlane).X 1}
    (h : (VFC.CQ (VFC.Rn 2)).d 2 1 z = VFC.onChains 1 punctureIncl u) : IsCyc 1 u := by
  change (CQ PuncturedPlane).d 1 0 u = 0
  apply incl_inj 0
  rw [← d_onChains, ← h, d_d]
  unfold onChains
  exact (map_zero _).symm

private theorem eq_zero_of_plane (a : HQ 2 (VFC.Rn 2)) : a = 0 := by
  obtain ⟨y₀, h⟩ := id_nullhomotopic (VFC.Rn 2)
  exact ImplicitAtlas.Impl.Homology.AnnulusDisc.eq_zero_of_contractible y₀ h 2 (Or.inr rfl) a

private theorem boundary_of_cycle (y : (VFC.CQ (VFC.Rn 2)).X 2)
    (hy : (VFC.CQ (VFC.Rn 2)).d 2 1 y = 0) :
    ∃ b : (VFC.CQ (VFC.Rn 2)).X 3, (VFC.CQ (VFC.Rn 2)).d 3 2 b = y :=
  (cls_eq_zero_iff (n := 2) y hy).1 (eq_zero_of_plane _)

private theorem exists_class (z : (VFC.CQ (VFC.Rn 2)).X 2) (hz : VFC.cycleOver {0} z) :
    ∃! c : VFC.HQ 1 PuncturedPlane, PlaneBoundaryClass z c := by
  obtain ⟨u, hu⟩ := hz 1 rfl
  have hu' : (VFC.CQ (VFC.Rn 2)).d 2 1 z = VFC.onChains 1 punctureIncl u := hu
  have hc := isCyc_of_boundary hu'
  refine ⟨cls u hc, ⟨u, hc, hu', rfl⟩, ?_⟩
  rintro c ⟨w, hw, hzw, rfl⟩
  exact cls_congr (incl_inj 1 (hzw.symm.trans hu')) _ _

private theorem same_iff (z w : (VFC.CQ (VFC.Rn 2)).X 2) (c d : VFC.HQ 1 PuncturedPlane)
    (hc : PlaneBoundaryClass z c) (hd : PlaneBoundaryClass w d) :
    VFC.sameOver {0} z w ↔ c = d := by
  obtain ⟨u, hu, hzu, rfl⟩ := hc
  obtain ⟨v, hv, hwv, rfl⟩ := hd
  constructor
  · rintro ⟨b, e, h⟩
    have h' : w = z + (CQ (VFC.Rn 2)).d 3 2 b + onChains 2 punctureIncl e := h
    have h1 : (CQ (VFC.Rn 2)).d 2 1 w =
        onChains 1 punctureIncl (u + (CQ PuncturedPlane).d 2 1 e) := by
      rw [h', map_add, map_add, d_d, add_zero, d_onChains, hzu, ← incl_add]
    have e1 : v = u + (CQ PuncturedPlane).d 2 1 e := incl_inj 1 (hwv.symm.trans h1)
    have hb : IsCyc 1 ((CQ PuncturedPlane).d 2 1 e) := isCyc_boundary e
    rw [cls_congr e1 hv (isCyc_add hu hb), cls_add u _ hu hb, cls_boundary e hb, add_zero]
  · intro h
    have h0 : cls (v - u) (isCyc_sub hv hu) = 0 := by
      rw [cls_sub v u hv hu, h, sub_self]
    obtain ⟨e, he⟩ := (cls_eq_zero_iff _ _).1 h0
    have hy : (CQ (VFC.Rn 2)).d 2 1 (w - z - onChains 2 punctureIncl e) = 0 := by
      rw [map_sub, map_sub, d_onChains, he, onChains_sub, hwv, hzu, sub_self]
    obtain ⟨b, hb⟩ := boundary_of_cycle _ hy
    refine ⟨b, e, ?_⟩
    change w = z + (CQ (VFC.Rn 2)).d 3 2 b + onChains 2 punctureIncl e
    rw [hb]
    abel

private theorem smul_class (z : (VFC.CQ (VFC.Rn 2)).X 2) (c : VFC.HQ 1 PuncturedPlane)
    (hc : PlaneBoundaryClass z c) (a : ℚ) :
    VFC.cycleOver {0} (a • z) ∧ PlaneBoundaryClass (a • z) (a • c) := by
  obtain ⟨u, hu, hzu, rfl⟩ := hc
  have h : (CQ (VFC.Rn 2)).d 2 1 (a • z) = onChains 1 punctureIncl (a • u) := by
    rw [map_smul, hzu, onChains_smul]
  refine ⟨?_, a • u, isCyc_smul a hu, h, (cls_smul a u hu _).symm⟩
  intro k hk
  obtain rfl : k = 1 := by omega
  exact ⟨a • u, h⟩

/-- The boundary map of the pair on relative two-chains of the plane. -/
theorem plane_relative_boundary :
    (∀ z : (VFC.CQ (VFC.Rn 2)).X 2, VFC.cycleOver {0} z →
        ∃! c : VFC.HQ 1 PuncturedPlane, PlaneBoundaryClass z c) ∧
    (∀ (z w : (VFC.CQ (VFC.Rn 2)).X 2) (c d : VFC.HQ 1 PuncturedPlane),
        VFC.cycleOver {0} z → VFC.cycleOver {0} w →
        PlaneBoundaryClass z c → PlaneBoundaryClass w d →
        (VFC.sameOver {0} z w ↔ c = d)) ∧
    (∀ (z : (VFC.CQ (VFC.Rn 2)).X 2) (c : VFC.HQ 1 PuncturedPlane),
        VFC.cycleOver {0} z → PlaneBoundaryClass z c →
        ∀ a : ℚ, VFC.cycleOver {0} (a • z) ∧ PlaneBoundaryClass (a • z) (a • c)) :=
  ⟨exists_class, fun z w c d _ _ hc hd => same_iff z w c d hc hd,
    fun z c _ hc a => smul_class z c hc a⟩

end ImplicitAtlas.Impl.Homology.SurfaceTop
