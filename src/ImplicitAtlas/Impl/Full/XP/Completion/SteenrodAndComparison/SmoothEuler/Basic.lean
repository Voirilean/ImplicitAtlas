import ImplicitAtlas.Specs.Full.SA.SectionEuler
import ImplicitAtlas.Impl.Full.XP.Completion.SteenrodAndComparison.SmoothEuler.ThomClass.Basic
import ImplicitAtlas.Impl.Full.XP.Completion.SteenrodAndComparison.SmoothEuler.Euler.Basic

/-!
Pardon §5.3: over a metrizable base the Thom class exists and is unique, the Euler class does not
depend on the section, and the compactly supported Euler class is a homotopy invariant.
-/

noncomputable section
open Bundle TopologicalSpace

namespace ImplicitAtlas.Impl.Full.XP.Completion.SteenrodAndComparison.SmoothEuler

open ImplicitAtlas ImplicitAtlas.Full ImplicitAtlas.Full.SA

theorem proved : ∀ (R : Type) [CommRing R] (B : Type) [TopologicalSpace B] (r : ℕ) (E : B → Type)
    [∀ x, AddCommGroup (E x)] [∀ x, Module ℝ (E x)] [TopologicalSpace (TotalSpace (VFC.Rn r) E)]
    [∀ x, TopologicalSpace (E x)] [FiberBundle (VFC.Rn r) E] [VectorBundle ℝ (VFC.Rn r) E],
    SmoothEulerClassStatement (B := B) (r := r) (E := E) R := by
  intro R _ B _ r E _ _ _ _ _ _ _
  exact ⟨ThomClass.proved R B r E, Euler.proved R B r E⟩

end ImplicitAtlas.Impl.Full.XP.Completion.SteenrodAndComparison.SmoothEuler
end
