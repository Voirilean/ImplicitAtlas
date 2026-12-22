import Mathlib
import ImplicitAtlas.Specs.Full.DM.CurveIsomorphismClasses

/-!
# Basic API for marked relations, coarse points and automorphism groups (DM01)

Implementation lemmas for `ImplicitAtlas.Specs.Full.DM.CurveIsomorphismClasses`
(Pardon, arXiv:1309.2370v6, Def. 9.1.1 and §9.2 footnotes 31–32).
-/

universe u

noncomputable section
namespace ImplicitAtlas.Full.DM

open ImplicitAtlas.Full.GW

variable {A : Type u} {n : ℕ}

/-! ### Coarse points -/

theorem coarsePoint_eq_of_markedIso {R : MarkedRelation A n} {a b : A} (h : MarkedIso R a b) :
    coarsePoint R a = coarsePoint R b := (coarsePoint_eq R a b).2 h

theorem markedIso_of_coarsePoint_eq {R : MarkedRelation A n} {a b : A}
    (h : coarsePoint R a = coarsePoint R b) : MarkedIso R a b := (coarsePoint_eq R a b).1 h

theorem DMcoarsePoint_eq_of_markedIso {R : MarkedRelation A n} {a b : stableCurves R}
    (h : MarkedIso R a b) : DMcoarsePoint R a = DMcoarsePoint R b := (DMcoarsePoint_eq R a b).2 h

theorem DMcoarsePoint_surjective (R : MarkedRelation A n) : Function.Surjective (DMcoarsePoint R) :=
  fun x => Quotient.inductionOn x fun a => ⟨a, rfl⟩

/-! ### The marked relation of curves of type `(g, n)` -/

theorem autToMarkedAut_surjective (g n : ℕ) (Γ : MarkedCurve g n) :
    Function.Surjective (autToMarkedAut g n Γ) := by
  rintro ⟨f, hf, hm⟩
  obtain ⟨e, he⟩ := Set.mem_range.1 hf
  exact ⟨e, Subtype.ext he⟩

theorem autToMarkedAut_injective (g n : ℕ) (Γ : MarkedCurve g n) (h : IsoLiftUniqueStatement) :
    Function.Injective (autToMarkedAut g n Γ) := by
  intro σ τ hστ
  have hhom : σ.hom = τ.hom := Subtype.ext_iff.1 hστ
  exact MarkedCurve.Iso.ext fun a => by rw [h σ τ hhom]

/-- Under GW02's `IsoLiftUniqueStatement` (a descent `ι` determines its lift), stability in the
sense of Def. 9.1.1 for the relation of type `(g, n)` is exactly GW02's `MarkedCurve.IsStable`. -/
theorem isStable_iff (g n : ℕ) (Γ : MarkedCurve g n) (h : IsoLiftUniqueStatement) :
    IsStable (markedRelation g n) Γ ↔ MarkedCurve.IsStable Γ := by
  constructor
  · intro hs
    haveI : Finite (automorphismGroup (markedRelation g n) Γ) := hs
    exact Finite.of_injective (autToMarkedAut g n Γ) (autToMarkedAut_injective g n Γ h)
  · intro hs
    haveI : Finite (MarkedCurve.Aut Γ) := hs
    exact Finite.of_surjective (autToMarkedAut g n Γ) (autToMarkedAut_surjective g n Γ)

/-! ### Families -/

/-- Isomorphic families have the same coarse map: the coarse space only sees isomorphism classes. -/
theorem Family.coarse_congr (R : MarkedRelation A n) (S : Type) {f g : Family R S}
    (h : FamilyIso R S f g) (s : S) : Family.coarse R f s = Family.coarse R g s :=
  (DMcoarsePoint_eq R (f s) (g s)).2 (h s)

theorem Family.coarse_pullback (R : MarkedRelation A n) {S S' : Type} (φ : S' → S) (f : Family R S) :
    Family.coarse R (Family.pullback R φ f) = Family.coarse R f ∘ φ := rfl

theorem FamilyIso.pullback {R : MarkedRelation A n} {S S' : Type} {f g : Family R S}
    (h : FamilyIso R S f g) (φ : S' → S) :
    FamilyIso R S' (Family.pullback R φ f) (Family.pullback R φ g) :=
  fun s => h (φ s)

theorem FamilyIso.refl (R : MarkedRelation A n) (S : Type) (f : Family R S) : FamilyIso R S f f :=
  fun s => markedIso_refl R (f s)

theorem FamilyIso.symm {R : MarkedRelation A n} {S : Type} {f g : Family R S} (h : FamilyIso R S f g) :
    FamilyIso R S g f :=
  fun s => markedIso_symm (h s)

theorem FamilyIso.trans {R : MarkedRelation A n} {S : Type} {f g k : Family R S}
    (h : FamilyIso R S f g) (h' : FamilyIso R S g k) : FamilyIso R S f k :=
  fun s => markedIso_trans (h s) (h' s)

/-- Isomorphism of families is an equivalence relation (Def. 9.1.1). -/
instance familySetoid (R : MarkedRelation A n) (S : Type) : Setoid (Family R S) where
  r := FamilyIso R S
  iseqv := ⟨FamilyIso.refl R S, fun h => FamilyIso.symm h, fun h h' => FamilyIso.trans h h'⟩

/-- If the marked curve is stable then so is any map from it.  The converse fails (an unstable
curve may carry a stable map), which is why Def. 9.1.2 must not require `IsStable` of the curve. -/
theorem IsStableMap.of_isStable (R : MarkedRelation A n) (a : A) {X : Type} (u : R.curve a → X)
    (h : IsStable R a) : IsStableMap R a u := by
  haveI : Finite (automorphismGroup R a) := h
  refine Finite.of_injective (fun x : ↥(mapAutomorphismSubgroup R a u) => (x : automorphismGroup R a)) ?_
  intro x y hxy
  exact Subtype.ext hxy

end ImplicitAtlas.Full.DM
end
