import ImplicitAtlas.Specs.Full.WT.FamilyIndependence

/-!
# Basic Structural Lemmas for `WT03` (`FamilyIndependence`)

Elementary consequences of `IsClass`, `orientedFamily`, `cobordism`, `GWFull`, and
`SectionNineStatement`, including reflexivity of `cobordism` under constant family realization
and fixed-`J` uniqueness from `GWFull`.
-/

noncomputable section
open scoped Classical

namespace ImplicitAtlas.Full.WT

theorem isClass_iff (P : Input) (J : Tame P.X) (c : Output P) :
    IsClass P J c ↔ ∃ (k : CompactSpace (maps P J)) (t : T2Space (maps P J)),
      @represented P J k t c :=
  Iff.rfl

theorem orientedFamily_iff (P : Input) (γ : Interval → Tame P.X)
    [CompactSpace (family P γ)] [T2Space (family P γ)] :
    orientedFamily P γ ↔
      ∃ (A : GA.Atlas (family P γ) (familyLabels P γ) (degree P + 1))
        (i : C(maps P (γ lo), family P γ)) (j : C(maps P (γ hi), family P γ))
        (f : C(family P γ, destination P)),
        familyRealization P γ A i j f ∧ A.boundary = Set.range i ∪ Set.range j ∧
        Disjoint (Set.range i) (Set.range j) ∧ f.comp i = stEval P (γ lo) ∧
        f.comp j = stEval P (γ hi) :=
  Iff.rfl

theorem cobordism_iff (P : Input) (J K : Tame P.X) :
    cobordism P J K ↔
      ∃ γ : Interval → Tame P.X, smoothPath P.X γ ∧ γ lo = J ∧ γ hi = K ∧
        ∃ (k : CompactSpace (family P γ)) (t : T2Space (family P γ)), @orientedFamily P γ k t :=
  Iff.rfl

theorem gwFull_iff :
    GWFull ↔
      ∀ P : Input, (∀ J : Tame P.X, ∃! c : Output P, IsClass P J c) ∧
        ∀ J K : Tame P.X, cobordism P J K ∧
          ∀ a b : Output P, IsClass P J a → IsClass P K b → a = b :=
  Iff.rfl

/-- Under `GWFull`, every input `P` and tame structure `J` admit an actual represented GW class. -/
theorem gwFull_exists_class (h : GWFull) (P : Input) (J : Tame P.X) :
    ∃ c : Output P, IsClass P J c :=
  ⟨(h P).1 J |>.choose, (h P).1 J |>.choose_spec.1⟩

/-- Under `GWFull`, any two represented GW classes for the same input `P` at arbitrary tame
structures `J` and `K` are equal (`J`-independence). -/
theorem gwFull_class_eq (h : GWFull) (P : Input) {J K : Tame P.X} {a b : Output P}
    (ha : IsClass P J a) (hb : IsClass P K b) : a = b :=
  ((h P).2 J K).2 a b ha hb

/-- Under `GWFull`, any two smooth tame structures `J, K` on `P.X` are connected by an oriented
parameterized implicit-atlas cobordism. -/
theorem gwFull_cobordism (h : GWFull) (P : Input) (J K : Tame P.X) :
    cobordism P J K :=
  ((h P).2 J K).1

/-- `SectionNineStatement` implies `GWFull`. -/
theorem SectionNineStatement.gwFull (h : SectionNineStatement) : GWFull :=
  h.2.2.2.2.2

end ImplicitAtlas.Full.WT
end
