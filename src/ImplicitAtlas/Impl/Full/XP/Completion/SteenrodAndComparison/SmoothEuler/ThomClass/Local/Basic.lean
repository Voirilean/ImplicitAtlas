import ImplicitAtlas.Impl.Full.XP.Completion.SteenrodAndComparison.SmoothEuler.ThomClass.Local.Class.Basic
import ImplicitAtlas.Impl.Full.XP.Completion.SteenrodAndComparison.SmoothEuler.ThomClass.Local.Vanish.Basic

/-!
The local computation of the Thom class (Pardon §5.3) over the domain of a trivialization of a
vector bundle on a metrizable base: the relative groups below the rank vanish, and there is a
class which restricts along every chart to the pullback of the tautological class.
-/

open CategoryTheory TopologicalSpace Opposite Bundle
open ImplicitAtlas ImplicitAtlas.Full ImplicitAtlas.Full.SA

namespace ImplicitAtlas.Impl.Full.XP.Completion.SteenrodAndComparison.SmoothEuler.ThomClass.Local

theorem proved :
    ∀ (R : Type) [CommRing R] (B : Type) [TopologicalSpace B] (r : ℕ) (E : B → Type)
    [∀ x, AddCommGroup (E x)] [∀ x, Module ℝ (E x)] [TopologicalSpace (TotalSpace (VFC.Rn r) E)]
    [∀ x, TopologicalSpace (E x)] [FiberBundle (VFC.Rn r) E] [VectorBundle ℝ (VFC.Rn r) E]
    [MetrizableSpace B], ThomLocalStatement R r B E := by
  intro R _ B _ r E _ _ _ _ _ _ _ e _ U hU
  exact ⟨Vanish.proved R B r E e U hU, (Class.proved R B r E e U hU).1,
    (Class.proved R B r E e U hU).2⟩

end ImplicitAtlas.Impl.Full.XP.Completion.SteenrodAndComparison.SmoothEuler.ThomClass.Local
