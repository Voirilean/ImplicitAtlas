/-
XP02 · Impl：提升关系 `isSectionLift` 的直接推论（不假设 `comparePerturbations`）。
-/
import ImplicitAtlas.Specs.Full.XP.PerturbationBridge

open Bundle CategoryTheory
open scoped Manifold ContDiff

namespace ImplicitAtlas.Full.XP

section RelativeImage

variable {B : Type} [TopologicalSpace B] [T2Space B] [SecondCountableTopology B] [CompactSpace B]
  {n r : ℕ} [ChartedSpace (VFC.Rn n) B] [IsManifold 𝓘(ℝ, VFC.Rn n) ∞ B]
  {E : B → Type} [∀ x, AddCommGroup (E x)] [∀ x, Module ℝ (E x)]
  [TopologicalSpace (TotalSpace (VFC.Rn r) E)] [∀ x, TopologicalSpace (E x)]
  [FiberBundle (VFC.Rn r) E] [VectorBundle ℝ (VFC.Rn r) E]
  [ContMDiffVectorBundle ∞ (VFC.Rn r) E 𝓘(ℝ, VFC.Rn n)]

/-- From the production chain of `SectionLiftAt`: the relative image (in the constant-coefficient
model) of the class `C.κ _ z_loc` is the virtual class of Def. 5.4.2 transported by `κrel`.
This is the commutative square of `SA.SectionModelComparison` evaluated on the absolute lift. -/
theorem relativeImage_of_lift {m : ℕ} (s : VFC.Sec n r E) (A : SA.SectionDataAtlas s (Fin m))
    [CompactSpace ↥(VFC.zeros s)] {h : GA.UnitsAt A.toGA.lab ℚ}
    {O : GA.OrientationSystem ↥(VFC.zeros s) ℚ} {I : SA.VirtualInput A.toGA ℚ h O}
    [CompactSpace ↥A.toGA.boundary] (W : SA.VirtualResolution I)
    (C : SA.SectionModelComparison s A h O I W)
    (z_rel : ↥(SA.relativeSteenrodH ℚ (W.T.lift.pushforward ℚ) ((n : ℤ) - r)))
    (z_loc : ↥((SA.localSteenrod ℚ W.S.B).homology (-((n : ℤ) - r))))
    (hrel : SA.steenrodToRelative ℚ (W.T.lift.pushforward ℚ) ((n : ℤ) - r) z_loc = z_rel) :
    SA.steenrodChainsToRelative ℚ A.toGA.boundary ((n : ℤ) - r) (C.κ ((n : ℤ) - r) z_loc) =
      C.κrel ((n : ℤ) - r) z_rel := by
  have h1 : (C.κ ((n : ℤ) - r) ≫ SA.steenrodChainsToRelative ℚ A.toGA.boundary ((n : ℤ) - r)) z_loc =
      SA.steenrodChainsToRelative ℚ A.toGA.boundary ((n : ℤ) - r) (C.κ ((n : ℤ) - r) z_loc) :=
    ModuleCat.comp_apply _ _ _
  have h2 : (SA.steenrodToRelative ℚ (SA.LocalLift.pushforward ℚ W.T.sub.B W.S.B I.pair.incl W.T.lift)
        ((n : ℤ) - r) ≫ C.κrel ((n : ℤ) - r)) z_loc =
      C.κrel ((n : ℤ) - r)
        (SA.steenrodToRelative ℚ (SA.LocalLift.pushforward ℚ W.T.sub.B W.S.B I.pair.incl W.T.lift)
          ((n : ℤ) - r) z_loc) :=
    ModuleCat.comp_apply _ _ _
  rw [← hrel, ← h1, ← h2, C.toRelative]

end RelativeImage

end ImplicitAtlas.Full.XP
