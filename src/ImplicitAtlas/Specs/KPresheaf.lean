import Mathlib

/-!
# Complexes on compact sets

Pardon, Appendix A.0–A.2 and A.5. We use cohomological degrees, rational
coefficients and restriction maps on compact sets, including the empty set.
-/

open CategoryTheory

namespace ImplicitAtlas

/-- A compact subset, with no nonemptiness requirement. -/
abbrev KSet (X : Type) [TopologicalSpace X] := { K : Set X // IsCompact K }

/-- A complex of K-presheaves (A.1.1, A.2.1), bundled objectwise. -/
structure KPresheaf (X : Type) [TopologicalSpace X] where
  obj : KSet X → CochainComplex (ModuleCat.{0} ℚ) ℤ
  res (K L : KSet X) : L.1 ⊆ K.1 → (obj K ⟶ obj L)
  res_id (K : KSet X) : res K K (Set.Subset.refl _) = 𝟙 (obj K)
  res_comp (K L M : KSet X) (h : L.1 ⊆ K.1) (g : M.1 ⊆ L.1) :
    res K L h ≫ res L M g = res K M (g.trans h)

namespace KPresheaf

variable {X : Type} [TopologicalSpace X] (F : KPresheaf X)

/-- Vanishing of degree i cohomology at K (A.0.2). -/
def vanishes (K : KSet X) (i : ℤ) : Prop :=
  ∀ z : (F.obj K).X i, (F.obj K).d i (i+1) z = 0 →
    ∃ y : (F.obj K).X (i-1), (F.obj K).d (i-1) i y = z

/-- A.2.5 (hShK2). Every cocycle in the three-column total complex
is a boundary. The internal differentials have signs +, −, +. -/
def mvDescent : Prop :=
  ∀ (A B U I : KSet X) (_ : U.1 = A.1 ∪ B.1) (_ : I.1 = A.1 ∩ B.1)
    (ha : A.1 ⊆ U.1) (hb : B.1 ⊆ U.1) (ia : I.1 ⊆ A.1) (ib : I.1 ⊆ B.1)
    (n : ℤ) (z : (F.obj U).X n) (a : (F.obj A).X (n-1))
    (b : (F.obj B).X (n-1)) (t : (F.obj I).X (n-2)),
    (F.obj U).d n (n+1) z = 0 →
    (F.res U A ha).f n z = (F.obj A).d (n-1) n a →
    (F.res U B hb).f n z = (F.obj B).d (n-1) n b →
    (F.res A I ia).f (n-1) a - (F.res B I ib).f (n-1) b +
      (F.obj I).d (n-2) (n-1) t = 0 →
    ∃ (y : (F.obj U).X (n-1)) (u : (F.obj A).X (n-2))
      (v : (F.obj B).X (n-2)) (w : (F.obj I).X (n-3)),
      (F.obj U).d (n-1) n y = z ∧
      (F.res U A ha).f (n-1) y - (F.obj A).d (n-2) (n-1) u = a ∧
      (F.res U B hb).f (n-1) y - (F.obj B).d (n-2) (n-1) v = b ∧
      (F.res A I ia).f (n-2) u - (F.res B I ib).f (n-2) v +
        (F.obj I).d (n-3) (n-2) w = t

/-- A.2.5 (hShK3) in terms of compact neighbourhoods. Classes extend
up to a boundary, and kernel classes vanish after shrinking. -/
def continuousOnCompacts : Prop :=
  ∀ (K : KSet X) (i : ℤ),
    (∀ z : (F.obj K).X i, (F.obj K).d i (i+1) z = 0 →
      ∃ (L : KSet X) (_ : K.1 ⊆ interior L.1) (h : K.1 ⊆ L.1)
        (a : (F.obj L).X i) (y : (F.obj K).X (i-1)),
        (F.obj L).d i (i+1) a = 0 ∧
        (F.res L K h).f i a - z = (F.obj K).d (i-1) i y) ∧
    (∀ (L : KSet X) (_ : K.1 ⊆ interior L.1) (h : K.1 ⊆ L.1)
      (a : (F.obj L).X i), (F.obj L).d i (i+1) a = 0 →
      (∃ y : (F.obj K).X (i-1), (F.obj K).d (i-1) i y = (F.res L K h).f i a) →
      ∃ (M : KSet X) (_ : K.1 ⊆ interior M.1) (g : M.1 ⊆ L.1)
        (b : (F.obj M).X (i-1)), (F.obj M).d (i-1) i b = (F.res L M g).f i a)

/-- The three conditions of A.2.5 on a locally compact Hausdorff space. -/
def isHomotopyKSheaf [T2Space X] [LocallyCompactSpace X] : Prop :=
  (∀ i : ℤ, F.vanishes ⟨∅, isCompact_empty⟩ i) ∧ F.mvDescent ∧ F.continuousOnCompacts

/-- A.5.1. Stalks are values at singletons (A.1.2), and the lower
vanishing threshold is uniform over compact subsets of a neighbourhood. -/
def isPure [T2Space X] [LocallyCompactSpace X] : Prop :=
  F.isHomotopyKSheaf ∧
    (∀ (x : X) (i : ℤ), i ≠ 0 → F.vanishes ⟨{x}, isCompact_singleton⟩ i) ∧
    (∀ x : X, ∃ (U : Set X) (N : ℤ), IsOpen U ∧ x ∈ U ∧
      ∀ (K : KSet X), K.1 ⊆ U → ∀ i : ℤ, i ≤ N → F.vanishes K i)

end KPresheaf

end ImplicitAtlas
