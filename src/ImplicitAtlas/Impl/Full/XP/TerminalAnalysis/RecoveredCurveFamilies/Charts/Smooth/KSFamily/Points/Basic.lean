import ImplicitAtlas.Specs.Full.DM.CurveFamilyData
import ImplicitAtlas.Specs.Full.DM.ForgetStabilize
import ImplicitAtlas.Impl.Full.DM.Deformation.SchifferFamily.Points.Basic
import ImplicitAtlas.Impl.Full.DM.Deformation.Differentials.Basic
import ImplicitAtlas.Impl.Full.WT.StableInput.Small

noncomputable section
open scoped Manifold ContDiff Topology
open ImplicitAtlas.Full ImplicitAtlas.Full.DM ImplicitAtlas.Full.GW
open Set Filter

namespace ImplicitAtlas.Impl.Full.XP.TerminalAnalysis.RecoveredCurveFamilies.Charts.Smooth.KSFamily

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
    Module.finrank ℂ (diffSpace A.val.curve.N 1 0) = g := by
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
      Module.finrank ℂ (diffSpace Γ.N 1 0) := by
    unfold NodalCurve.componentGenus
    rw [WT.finrank_HQ_congr homeo, (DM.Impl.Deformation.holDiff_finrank Γ.N).2]
    omega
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
  change Module.finrank ℂ (diffSpace Γ.N 1 0) = g
  omega

theorem chooseMarkedSchifferPoints :
  ∀ (g n : ℕ), stableRange g n → ∀ (A : StableMarked g n), A.val.curve.nodes = ∅ →
    ∃ p : Fin (3*g+n-3) → A.val.curve.N, Function.Injective p ∧
      (∀ i j, A.val.curve.ν (p i) ≠ A.val.mark j) ∧
      ∀ (v : BaseModel g n) (η : A.val.curve.N → ℂ),
      (∀ x, (∀ i, p i ≠ x) → ∃ h : ℂ → ℂ,
      AnalyticAt ℂ h (chartAt ℂ x x) ∧
      (∀ᶠ z in 𝓝 (chartAt ℂ x x),
        η ((chartAt ℂ x).symm z) / chartFactor A.val.curve.N x z = h z) ∧
      ((∃ j : Fin n, A.val.curve.ν x = A.val.mark j) → h (chartAt ℂ x x) = 0)) →
      (∀ i, ∃ h : ℂ → ℂ, AnalyticAt ℂ h (chartAt ℂ (p i) (p i)) ∧
      ∀ᶠ z in 𝓝[≠] (chartAt ℂ (p i) (p i)),
        η ((chartAt ℂ (p i)).symm z) / chartFactor A.val.curve.N (p i) z =
        v i / (z - chartAt ℂ (p i) (p i)) + h z) → v = 0 := by
  classical
  intro g n hr A hn
  let e := smoothNormalization A.val.curve hn
  letI : ConnectedSpace A.val.curve.C := A.val.curve.connected
  letI : ConnectedSpace A.val.curve.N := e.symm.surjective.connectedSpace e.symm.continuous
  have hg := normalizedGenus A hn (inferInstance : ConnectedSpace A.val.curve.N)
  let m : Fin n → A.val.curve.N := fun i => e.symm (A.val.mark i)
  have hm (i : Fin n) : A.val.curve.ν (m i) = A.val.mark i := by
    change e (e.symm (A.val.mark i)) = A.val.mark i
    exact e.apply_symm_apply _
  have hmi : Function.Injective m := e.symm.injective.comp A.val.legal.1
  let S := Finset.univ.image m
  have hS : S.card = n := by rw [Finset.card_image_of_injective _ hmi]; simp
  have hmem (x : A.val.curve.N) : x ∈ S ↔ ∃ j : Fin n, A.val.curve.ν x = A.val.mark j := by
    simp only [S, Finset.mem_image, Finset.mem_univ, true_and]
    constructor
    · rintro ⟨i, rfl⟩
      exact ⟨i, hm i⟩
    · rintro ⟨i, hi⟩
      refine ⟨i, e.injective ?_⟩
      change A.val.curve.ν (m i) = A.val.curve.ν x
      exact (hm i).trans hi.symm
  have hstable : 3 ≤ 2 * Module.finrank ℂ (diffSpace A.val.curve.N 1 0) + S.card := by
    rw [hg,hS]
    unfold stableRange at hr
    omega
  have h := DM.Impl.Deformation.exists_schiffer_points A.val.curve.N S hstable
  rw [hg,hS] at h
  obtain ⟨p, hp, havoid, hind⟩ := h
  refine ⟨p, hp, ?_, ?_⟩
  · intro i j he
    exact havoid i ((hmem _).mpr ⟨j,he⟩)
  · intro v η hreg hprincipal
    apply hind v η ?_ hprincipal
    intro x hx
    obtain ⟨f,hf,he,hz⟩ := hreg x hx
    exact ⟨f,hf,he,fun hxS => hz ((hmem _).mp hxS)⟩
end ImplicitAtlas.Impl.Full.XP.TerminalAnalysis.RecoveredCurveFamilies.Charts.Smooth.KSFamily
