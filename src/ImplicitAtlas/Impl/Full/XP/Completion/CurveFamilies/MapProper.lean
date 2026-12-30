import ImplicitAtlas.Impl.Full.XP.Completion.CurveFamilies.BoxMap

/-! Properness over compact subsets survives a product with an open parameter set. -/
noncomputable section
open scoped Manifold ContDiff Topology
open Set Filter TopologicalSpace
open ImplicitAtlas.Full ImplicitAtlas.Full.DM ImplicitAtlas.Full.GW
open ImplicitAtlas.Full.DM.Impl.Deformation
open ImplicitAtlas.Impl.Full.XP.TerminalAnalysis.RecoveredCurveFamilies.Charts.Node.KSFamily.Assembly
namespace ImplicitAtlas.Impl.Full.XP.Completion.CurveFamilies.Pad

variable {E H W M : Type}
  [NormedAddCommGroup E] [NormedSpace ℂ E]
  [NormedAddCommGroup H] [NormedSpace ℂ H]
  [NormedAddCommGroup W] [NormedSpace ℂ W]
  [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℂ,E) ω M]
  (Λ : (E × W) ≃L[ℂ] H) (U : Opens W)

variable {D N : Type} [NormedAddCommGroup D] [NormedSpace ℂ D]
  [TopologicalSpace N] [ChartedSpace D N] [IsManifold 𝓘(ℂ,D) ω N]
  {K : Type} [NormedAddCommGroup K] [NormedSpace ℂ K]
  (Γ : (D × W) ≃L[ℂ] K)

theorem map_proper [T2Space N] {f : M → N} (hf : ContMDiff 𝓘(ℂ,E) 𝓘(ℂ,D) ω f)
    (hp : ∀ s : Set N, IsCompact s → IsCompact (f ⁻¹' s))
    (s : Set (Box Γ U N)) (hs : IsCompact s) : IsCompact (map Λ U Γ f ⁻¹' s) := by
  have h₁ := hp _ (hs.image (left_hol Γ U).continuous)
  have h₂ := hs.image (right_hol Γ U).continuous
  have ht : IsCompact {x : Box Λ U M | f (left Λ U x) ∈ left Γ U '' s ∧
      right Λ U x ∈ right Γ U '' s} := h₁.prod h₂
  apply ht.of_isClosed_subset (hs.isClosed.preimage (map_hol Λ U Γ hf).continuous)
  intro x hx
  exact ⟨⟨_,hx,rfl⟩,⟨_,hx,rfl⟩⟩

def fibreHomeo (f : M → N) (z : Box Γ U N) :
    ↥(f ⁻¹' {left Γ U z}) ≃ₜ ↥(map Λ U Γ f ⁻¹' {z}) where
  toFun x := ⟨join Λ U x.val (right Γ U z),
    congrArg (fun y => join Γ U y (right Γ U z)) (show f x.val = left Γ U z from x.property)⟩
  invFun x := ⟨left Λ U x.val,
    congrArg (left Γ U) (show map Λ U Γ f x.val = z from x.property)⟩
  left_inv _ := rfl
  right_inv x := Subtype.ext (congrArg (join Λ U (left Λ U x.val))
    (congrArg (right Γ U) (show map Λ U Γ f x.val = z from x.property)).symm)
  continuous_toFun := (continuous_subtype_val.prod_mk continuous_const).subtype_mk _
  continuous_invFun := (continuous_fst.comp continuous_subtype_val).subtype_mk _

end ImplicitAtlas.Impl.Full.XP.Completion.CurveFamilies.Pad
