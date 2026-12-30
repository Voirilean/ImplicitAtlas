import ImplicitAtlas.Impl.Full.XP.Completion.CurveFamilies.CoverPole
import ImplicitAtlas.Impl.Full.WT.StableInput.Small

/-! The normalization of a smooth fibre and the topological genus.
The same argument is used in Sphere for genus zero. -/
noncomputable section
open scoped Manifold ContDiff Topology
open Set Filter ImplicitAtlas.Full.GW
open ImplicitAtlas.Full ImplicitAtlas.Full.DM ImplicitAtlas.Full.AN
open ImplicitAtlas.Full.DM.Impl.Deformation
open ImplicitAtlas.Full.DM.Impl.Deformation.SchifferPoints
namespace ImplicitAtlas.Impl.Full.XP.Completion.CurveFamilies.Covers

variable {M : Type} [TopologicalSpace M] [T2Space M] [ChartedSpace ℂ M]
  [IsManifold 𝓘(ℂ,ℂ) ω M] [CompactSpace M] [ConnectedSpace M]

def normalizeSmooth (Γ : NodalCurve) (hn : Γ.nodes = ∅) : Γ.N ≃ₜ Γ.C := by
  classical
  have hi : Function.Injective Γ.ν := by
    intro a b h
    by_contra hab
    have hh : Γ.ν a ∈ Γ.nodes := ⟨a,b,hab,rfl,h.symm⟩
    rw [hn] at hh
    exact hh
  let e := Equiv.ofBijective Γ.ν ⟨hi, Γ.ν_surjective⟩
  refine ⟨e, Γ.isQuotientMap.continuous, ?_⟩
  apply Γ.isQuotientMap.continuous_iff.mpr
  have he : e.symm ∘ Γ.ν = id := by
    funext x
    exact e.symm_apply_apply x
  change Continuous (e.symm ∘ Γ.ν)
  rw [he]
  exact continuous_id


theorem geometricGenus {g n : ℕ} (A : StableMarked g n)
    (hn : A.val.curve.nodes = ∅) (hc : ConnectedSpace A.val.curve.N) :
    Module.finrank ℚ (VFC.HQ 1 A.val.curve.N) / 2 = g := by
  classical
  let Γ := A.val.curve
  letI : ConnectedSpace Γ.N := hc
  letI : ConnectedSpace A.val.curve.N := hc
  letI : Nonempty Γ.N := hc.toNonempty
  let K : ConnectedComponents Γ.N := ConnectedComponents.mk (Classical.choice (inferInstance : Nonempty Γ.N))
  letI : Subsingleton (ConnectedComponents Γ.N) := ⟨by
    intro x y
    obtain ⟨a,rfl⟩ := ConnectedComponents.surjective_coe x
    obtain ⟨b,rfl⟩ := ConnectedComponents.surjective_coe y
    apply ConnectedComponents.coe_eq_coe.mpr
    rw [PreconnectedSpace.connectedComponent_eq_univ, PreconnectedSpace.connectedComponent_eq_univ]⟩
  letI : Nonempty (ConnectedComponents Γ.N) := ⟨K⟩
  have hK : ∀ x : Γ.N, ConnectedComponents.mk x = K := fun _ => Subsingleton.elim _ _
  let homeo : ↥(ConnectedComponents.mk ⁻¹' {K} : Set Γ.N) ≃ₜ Γ.N :=
    { toEquiv := ⟨Subtype.val, fun x => ⟨x, hK x⟩,
        fun x => Subtype.ext rfl, fun _ => rfl⟩
      continuous_toFun := continuous_subtype_val
      continuous_invFun := continuous_id.subtype_mk _ }
  have hgen : Γ.componentGenus K =
      Module.finrank ℚ (VFC.HQ 1 Γ.N) / 2 := by
    unfold NodalCurve.componentGenus
    rw [WT.finrank_HQ_congr homeo]
  have hcomp : Γ.numComponents = 1 := by
    letI : Unique (ConnectedComponents Γ.N) := ⟨⟨K⟩, fun _ => Subsingleton.elim _ _⟩
    exact Nat.card_unique
  have hnodes : Γ.numNodes = 0 := by
    change A.val.curve.nodes.ncard = 0
    simp [hn]
  have hsum : (∑ᶠ L : ConnectedComponents Γ.N, (Γ.componentGenus L : ℤ)) =
      (Γ.componentGenus K : ℤ) := by
    apply finsum_eq_single _ K
    intro L hL
    exact (hL (Subsingleton.elim _ _)).elim
  have hg := A.val.genus_eq
  change Γ.arithmeticGenus = (g : ℤ) at hg
  rw [NodalCurve.arithmeticGenus, hsum, hcomp, hnodes, hgen] at hg
  change Module.finrank ℚ (VFC.HQ 1 Γ.N) / 2 = g
  omega

variable {g n : ℕ} (A : StableMarked g n)

theorem surface_pole (hn : A.val.curve.nodes = ∅) (p : A.val.curve.N) :
    ∃ (f : A.val.curve.N → ℂ) (d : ℕ), d ≤ g + 1 ∧ Pole f p d := by
  let e := normalizeSmooth A.val.curve hn
  haveI := A.val.curve.connected
  haveI := e.symm.surjective.connectedSpace e.symm.continuous
  have hg : Module.finrank ℂ (diffSpace A.val.curve.N 1 0) = g := by
    have hh := geometricGenus A hn inferInstance
    rw [(holDiff_finrank A.val.curve.N).2] at hh
    omega
  haveI := punct_neBot p
  have hh : ∀ᶠ q in 𝓝[≠] p, q ≠ p := self_mem_nhdsWithin
  obtain ⟨q,hq⟩ := hh.exists
  exact single_pole g hg p q (Ne.symm hq)

end ImplicitAtlas.Impl.Full.XP.Completion.CurveFamilies.Covers
