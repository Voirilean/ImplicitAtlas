import Mathlib
import ImplicitAtlas.Specs.PhaseOne
import ImplicitAtlas.Specs.Full.WT.RepresentedPush
import ImplicitAtlas.Specs.Full.WT.FamilyIndependence

noncomputable section
namespace ImplicitAtlas.Full.WT

open scoped Classical
example (P : Input) (J : Tame P.X) (c : Output P) :
    IsClass P J c ↔ ∃ (k : CompactSpace (maps P J)) (t : T2Space (maps P J)),
      @represented P J k t c := Iff.rfl
example (P : Input) (γ : Interval → Tame P.X)
    [CompactSpace (family P γ)] [T2Space (family P γ)] : orientedFamily P γ ↔
    ∃ (A : GA.Atlas (family P γ) (familyLabels P γ) (degree P + 1))
      (i : C(maps P (γ lo), family P γ)) (j : C(maps P (γ hi), family P γ))
      (f : C(family P γ, destination P)),
      familyRealization P γ A i j f ∧ A.boundary = Set.range i ∪ Set.range j ∧
      Disjoint (Set.range i) (Set.range j) ∧ f.comp i = stEval P (γ lo) ∧ f.comp j = stEval P (γ hi) :=
  Iff.rfl
example (P : Input) (J K : Tame P.X) : cobordism P J K ↔
    ∃ γ : Interval → Tame P.X, smoothPath P.X γ ∧ γ lo = J ∧ γ hi = K ∧
      ∃ (k : CompactSpace (family P γ)) (t : T2Space (family P γ)), @orientedFamily P γ k t :=
  Iff.rfl
example : GWFull ↔
    ∀ P : Input, (∀ J : Tame P.X, ∃! c : Output P, IsClass P J c) ∧
      ∀ J K : Tame P.X, cobordism P J K ∧
        ∀ a b : Output P, IsClass P J a → IsClass P K b → a = b := Iff.rfl

end ImplicitAtlas.Full.WT
end
