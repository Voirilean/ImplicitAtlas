import ImplicitAtlas.Specs.Full.GW.AtlasFredholmIndexParts
import ImplicitAtlas.Specs.Full.EL.CylindricalElliptic

/-! Pardon arXiv:1309.2370v6, B.5.1–2, B.5.5–7. Flat split interface for
`FredholmParts.Index.NearbyFredholm` into three independent components:
1. `NearbyFrozenReduction`: finite-codimension reduction to `FrozenSubspace w p`.
2. `WeightedModelTransfer`: abstract Fredholm transfer from `WeightedFredholmModel w p`
   via `CylindricalEllipticAnalysis`.
3. `NearbyCylindricalModel`: geometric construction of `WeightedFredholmModel w p`
   for nearby parameters `p`. -/

noncomputable section
open scoped Manifold ContDiff
open ImplicitAtlas.Full ImplicitAtlas.Full.GW ImplicitAtlas.Full.GW.AtlasRegularityStages
open ImplicitAtlas.Full.EL Set Topology Filter

namespace ImplicitAtlas.Full.GW.AtlasFamily.FredholmParts.Index.Weighted

/-- Closed finite-codimension subspace of `(w.f p).X` where the perturbation coefficient
vanishes and the section vanishes at all `I.r` marked points `w.pts p 0 i`. -/
def FrozenSubspace {I : Context} {g : G I} (w : W g) (p : g.D.P) :
    Submodule ℝ (w.f p).X where
  carrier := {ξ | w.coeff p ξ = 0 ∧ ∀ i : Fin I.r, w.fld p ξ (w.pts p 0 i) = 0}
  add_mem' := by
    rintro x y ⟨hx1, hx2⟩ ⟨hy1, hy2⟩
    refine ⟨by rw [map_add, hx1, hy1, add_zero], fun i => ?_⟩
    rw [map_add, Pi.add_apply, hx2 i, hy2 i, add_zero]
  zero_mem' := ⟨map_zero _, fun _ => by rw [map_zero]; rfl⟩
  smul_mem' := by
    rintro c x ⟨hx1, hx2⟩
    refine ⟨by rw [map_smul, hx1, smul_zero], fun i => ?_⟩
    rw [map_smul, Pi.smul_apply, hx2 i, smul_zero]

/-- A concrete admissible `CylindricalEllipticData` realizing the frozen linearization
`(w.f p).D.comp (FrozenSubspace w p).subtypeL` up to equivalent norms and a closed
finite-codimension source constraint. -/
structure WeightedFredholmModel {I : Context} {g : G I} (w : W g) (p : g.D.P) : Type 1 where
  D : CylindricalEllipticData (G.UnitFrame (I := I))
  δm : ℝ
  admissible : D.Admissible g.D.k g.D.δ δm
  srcMap : ↥(FrozenSubspace w p) →ₗ[ℝ] SrcTuple D
  tgtMap : (w.f p).H →ₗ[ℝ] TgtTuple D
  src_mem : ∀ ξ, srcMap ξ ∈ srcSections D g.D.k g.D.δ δm
  tgt_mem : ∀ η, tgtMap η ∈ tgtSections D g.D.k g.D.δ δm
  weak_image : ∀ ξ, IsWeakImage D g.D.δ δm (srcMap ξ) (tgtMap ((w.f p).D ξ.1))
  src_norm_equiv : ∃ C₁ C₂ : ℝ, 0 < C₁ ∧ 0 < C₂ ∧ ∀ ξ,
    C₁ * ‖ξ.1‖ ≤ srcNorm D g.D.k (srcMap ξ) ∧ srcNorm D g.D.k (srcMap ξ) ≤ C₂ * ‖ξ.1‖
  tgt_norm_equiv : ∃ C₃ C₄ : ℝ, 0 < C₃ ∧ 0 < C₄ ∧ ∀ η,
    C₃ * ‖η‖ ≤ tgtNorm D g.D.k g.D.δ δm (tgtMap η) ∧
      tgtNorm D g.D.k g.D.δ δm (tgtMap η) ≤ C₄ * ‖η‖
  tgt_surj : ∀ t ∈ tgtSections D g.D.k g.D.δ δm,
    ∃ η : (w.f p).H, tgtNorm D g.D.k g.D.δ δm (t - tgtMap η) = 0
  codimSpace : Type
  [codimNorm : NormedAddCommGroup codimSpace]
  [codimModule : NormedSpace ℝ codimSpace]
  [codimFinite : FiniteDimensional ℝ codimSpace]
  codimConstraint : SrcTuple D →ₗ[ℝ] codimSpace
  codim_bound : ∃ C : ℝ, 0 ≤ C ∧ ∀ s ∈ srcSections D g.D.k g.D.δ δm,
    ‖codimConstraint s‖ ≤ C * srcNorm D g.D.k s
  codim_ker : ∀ s ∈ srcSections D g.D.k g.D.δ δm,
    codimConstraint s = 0 ↔ ∃ ξ : ↥(FrozenSubspace w p), srcNorm D g.D.k (s - srcMap ξ) = 0

attribute [instance] WeightedFredholmModel.codimNorm WeightedFredholmModel.codimModule
  WeightedFredholmModel.codimFinite

/-- Child 1: lifting the Fredholm property from `FrozenSubspace w p` to `(w.f p).X`. -/
def NearbyFrozenReduction : Prop :=
  ∀ (I : Context) (g : G I) (w : W g), g.Good → w.Good →
    ∀ᶠ p in 𝓝 (0 : g.D.P),
      IsFredholmOperator ((w.f p).D.comp (FrozenSubspace w p).subtypeL) →
        IsFredholmOperator (w.f p).D

/-- Child 2: transferring the Fredholm property from any `WeightedFredholmModel w p`
to the frozen linearization `(w.f p).D.comp (FrozenSubspace w p).subtypeL`. -/
def WeightedModelTransfer : Prop :=
  ∀ (I : Context) (g : G I) (w : W g), g.Good → w.Good →
    ∀ᶠ p in 𝓝 (0 : g.D.P),
      Nonempty (WeightedFredholmModel w p) →
        IsFredholmOperator ((w.f p).D.comp (FrozenSubspace w p).subtypeL)

/-- Child 3: existence of `WeightedFredholmModel w p` for nearby parameters `p`. -/
def NearbyCylindricalModel : Prop :=
  ∀ (I : Context) (g : G I) (w : W g), g.Good → w.Good →
    ∀ᶠ p in 𝓝 (0 : g.D.P), Nonempty (WeightedFredholmModel w p)

end ImplicitAtlas.Full.GW.AtlasFamily.FredholmParts.Index.Weighted
