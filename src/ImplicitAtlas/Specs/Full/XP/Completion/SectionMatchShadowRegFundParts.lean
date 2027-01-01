import ImplicitAtlas.Specs.Full.XP.Completion.SectionMatchShadowRegParts
import ImplicitAtlas.Impl.Full.DR.CompactDual.KProjective
import ImplicitAtlas.Impl.Full.DR.CompactDual.Resolution

/-!
# Prop. 5.3.4 regular fundamental-class match: flat split specification

Decomposes `RegularZeroFundamentalMatch` into two flat parallel subgoals:

1. `RegularZeroRigidFunctionalBridge`: for any `SectionMatchChoice D`, the derived-dual evaluation
   of the absolute local Steenrod lift `D.z_loc` on the rigid Čech projection of a relative cycle
   `a` agrees with the virtual pushforward functional `D.I'.τ (VA.virtualPushClass _ _ _ (μ_* a))`.
2. `RegularZeroFundamentalMatchOfBridge`: `RegularZeroRigidFunctionalBridge → RegularZeroFundamentalMatch`.
-/

open CategoryTheory TopologicalSpace Opposite Bundle
open scoped Manifold ContDiff Topology TensorProduct
open ImplicitAtlas ImplicitAtlas.Full ImplicitAtlas.Full.SA

noncomputable section

namespace ImplicitAtlas.Impl.Full.XP.Completion.SteenrodAndComparison.SectionComparisonProof.Match.Core.AgreementParts

/-- The K-projective model of absolute rigid Čech cochains with orientation coefficients
associated to a `VirtualResolution`. -/
def absModel {X : Type} [TopologicalSpace X] [CompactSpace X] [T2Space X]
    {ι : Type} [DecidableEq ι] [Fintype ι] {k : ℤ} {A : GA.Atlas X ι k}
    {h : GA.UnitsAt A.lab ℚ} {O : GA.OrientationSystem X ℚ} [CompactSpace ↥A.boundary]
    {I : VirtualInput A ℚ h O} (W : VirtualResolution I) :
    DR.Model (RigidCech.kCech (RigidCech.singleK (VA.orientationSections O ∅))) :=
  ⟨complex917 W.S.B W.S.frames,
    DR.CompactDual.KProjective.dualSetup_isKProjective W.S,
    W.lam ≫ alpha (RigidCech.singleK (VA.orientationSections O ∅)),
    (DR.CompactDual.Resolution.proved W.S I.sheaf).2.2 W.lam W.isLam⟩

/-- Derived-dual evaluation of an absolute local Steenrod class on absolute rigid Čech cohomology
with orientation coefficients. -/
def evalLoc {X : Type} [TopologicalSpace X] [CompactSpace X] [T2Space X]
    {ι : Type} [DecidableEq ι] [Fintype ι] {k : ℤ} {A : GA.Atlas X ι k}
    {h : GA.UnitsAt A.lab ℚ} {O : GA.OrientationSystem X ℚ} [CompactSpace ↥A.boundary]
    {I : VirtualInput A ℚ h O} (W : VirtualResolution I)
    (z_loc : ↥((localSteenrod ℚ W.S.B).homology (-k))) :
    ↥((RigidCech.kCech (RigidCech.singleK (VA.orientationSections O ∅))).homology k) →ₗ[ℚ] ℚ :=
  DR.projectDerivedDual (absModel W) (ModuleCat.of ℚ ℚ) k
    (HomologicalComplex.homologyMap W.Θ.hom (-k) z_loc)

/-- Functional bridge between the absolute local Steenrod lift `D.z_loc` and the virtual
pushforward functional `D.I'.τ ∘ VA.virtualPushClass ∘ D.W.μ_*` on relative cycles. -/
def RegularZeroRigidFunctionalBridge : Prop :=
  ∀ (B : Type) [TopologicalSpace B] [T2Space B] [MetrizableSpace B] (n r : ℕ)
    [ChartedSpace (VFC.Rn n) B] [IsManifold 𝓘(ℝ, VFC.Rn n) ∞ B]
    (E : B → Type) [∀ x, AddCommGroup (E x)] [∀ x, Module ℝ (E x)]
    [TopologicalSpace (TotalSpace (VFC.Rn r) E)] [∀ x, TopologicalSpace (E x)]
    [FiberBundle (VFC.Rn r) E] [VectorBundle ℝ (VFC.Rn r) E]
    [ContMDiffVectorBundle ∞ (VFC.Rn r) E 𝓘(ℝ, VFC.Rn n)]
    (oB : ∀ x : B, Orientation ℝ (TangentSpace 𝓘(ℝ, VFC.Rn n) x) (Fin n))
    (oE : ∀ x : B, Orientation ℝ (E x) (Fin r)) (ι : Type) [DecidableEq ι] [Fintype ι]
    (s : VFC.Sec n r E) [CompactSpace ↥(VFC.zeros s)] (A : SectionDataAtlas s ι)
    [CompactSpace ↥A.toGA.boundary]
    (D : SectionMatchChoice oB oE s A)
    (a : (DR.relativeFiber D.W.res).cycles ((n : ℤ) - r)),
    evalLoc D.W D.z_loc
        (HomologicalComplex.homologyMap
          (D.W.φ ≫ DR.fiberProj (DR.closedRestriction D.I'.pair)) ((n : ℤ) - r)
          ((DR.relativeFiber D.W.res).homologyπ ((n : ℤ) - r) a)) =
      D.I'.τ (VA.virtualPushClass A.toGA ℚ D.h'
        (HomologicalComplex.homologyMap D.W.μ ((n : ℤ) - r)
          ((DR.relativeFiber D.W.res).homologyπ ((n : ℤ) - r) a)))

/-- Curried implication from the rigid Čech functional bridge to `RegularZeroFundamentalMatch`. -/
def RegularZeroFundamentalMatchOfBridge : Prop :=
  RegularZeroRigidFunctionalBridge → RegularZeroFundamentalMatch

end ImplicitAtlas.Impl.Full.XP.Completion.SteenrodAndComparison.SectionComparisonProof.Match.Core.AgreementParts
end
