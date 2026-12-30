import ImplicitAtlas.Specs.Full.DM.GeometricCurveAtlas
import ImplicitAtlas.Impl.Full.XP.Completion.CurveFamilies.NodeBudget
import ImplicitAtlas.Impl.Full.WT.StableInput.Small

/-! The initial stable rational case. The dimension bound excludes nodes.
The genus computation follows Smooth.KSFamily.Points.Basic 14–75.
The three-point normalization is the one from UniversalProjection. -/
noncomputable section
open scoped Manifold ContDiff Topology
open Set Filter
open ImplicitAtlas.Full ImplicitAtlas.Full.DM ImplicitAtlas.Full.GW
open ImplicitAtlas.Full.DM.Impl.UniversalProjection
namespace ImplicitAtlas.Impl.Full.XP.Completion.CurveFamilies

private def smoothNormalization (Γ : NodalCurve) (hn : Γ.nodes = ∅) : Γ.N ≃ₜ Γ.C := by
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


private theorem normalizedGenus {g n : ℕ} (A : StableMarked g n)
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

theorem sphere_smooth (A : StableMarked 0 3) : A.val.curve.nodes = ∅ := by
  haveI : LocallyConnectedSpace A.val.curve.N := ChartedSpace.locallyConnectedSpace ℂ _
  haveI : Finite (ConnectedComponents A.val.curve.N) := DM.Impl.ElementaryContraction.finite_connectedComponents _
  letI : Fintype (ConnectedComponents A.val.curve.N) := Fintype.ofFinite _
  have h : A.val.curve.nodes.ncard ≤ 0 :=
    (budget A.val (by unfold stableRange; decide) A.property).1
  by_contra hne
  exact (Nat.not_lt_of_ge h) ((Set.ncard_pos A.val.curve.nodes_finite).mpr (Set.nonempty_iff_ne_empty.mpr hne))

theorem sphere_iso (A B : StableMarked 0 3) : Nonempty (MarkedCurve.Iso A.val B.val) := by
  let f := smoothNormalization A.val.curve (sphere_smooth A)
  let k := smoothNormalization B.val.curve (sphere_smooth B)
  haveI := A.val.curve.connected
  haveI := B.val.curve.connected
  haveI := f.symm.surjective.connectedSpace f.symm.continuous
  haveI := k.symm.surjective.connectedSpace k.symm.continuous
  let a := f.symm ∘ A.val.mark
  let b := k.symm ∘ B.val.mark
  have ia : Function.Injective a := f.symm.injective.comp A.val.legal.1
  have ib : Function.Injective b := k.symm.injective.comp B.val.legal.1
  obtain ⟨φ,h₀,h₁,h₂⟩ := three_points (normalizedGenus A (sphere_smooth A) inferInstance)
    (normalizedGenus B (sphere_smooth B) inferInstance)
    (a 0) (a 1) (a 2) (ia.ne (by decide)) (ia.ne (by decide)) (ia.ne (by decide))
    (b 0) (b 1) (b 2) (ib.ne (by decide)) (ib.ne (by decide)) (ib.ne (by decide))
  have hp : ∀ i, φ (a i) = b i := by
    intro i
    fin_cases i
    · exact h₀
    · exact h₁
    · exact h₂
  refine ⟨⟨φ, (f.symm.toEquiv.trans φ.toEquiv).trans k.toEquiv, ?_, ?_⟩⟩
  · intro z
    change k (φ (f.symm (f z))) = k (φ z)
    rw [Homeomorph.symm_apply_apply]
  · intro i
    change k (φ (a i)) = _
    rw [hp]
    exact k.apply_symm_apply _

theorem compact_sphere : @CompactSpace _ (WT.dmTopology 0 3) := by
  letI := WT.dmTopology 0 3
  haveI : Subsingleton (StableClasses 0 3) := by
    constructor
    intro x y
    obtain ⟨A,rfl⟩ := Quotient.exists_rep x
    obtain ⟨B,rfl⟩ := Quotient.exists_rep y
    exact (DMcoarsePoint_eq (markedRelation 0 3) A B).mpr
      (markedIso_iff_nonemptyIso.mpr (sphere_iso A B))
  infer_instance

end ImplicitAtlas.Impl.Full.XP.Completion.CurveFamilies
