import ImplicitAtlas.Specs.KPresheaf

open CategoryTheory

noncomputable section
namespace ImplicitAtlas

variable {X : Type} [TopologicalSpace X] [T2Space X] [LocallyCompactSpace X]
variable (F : KPresheaf X)

theorem verify_d07_restrictions (K L M : KSet X) (h : L.1 ⊆ K.1) (g : M.1 ⊆ L.1) :
    F.res K K (Set.Subset.refl _) = 𝟙 (F.obj K) ∧
    F.res K L h ≫ F.res L M g = F.res K M (g.trans h) :=
  ⟨F.res_id K, F.res_comp K L M h g⟩

theorem verify_d07_vanishes (K : KSet X) (i : ℤ) :
    F.vanishes K i ↔ ∀ z : (F.obj K).X i, (F.obj K).d i (i+1) z = 0 →
      ∃ y : (F.obj K).X (i-1), (F.obj K).d (i-1) i y = z := Iff.rfl

theorem verify_d07_descent :
    F.isHomotopyKSheaf ↔
    (∀ i : ℤ, F.vanishes ⟨∅, isCompact_empty⟩ i) ∧ F.mvDescent ∧ F.continuousOnCompacts :=
  Iff.rfl

theorem verify_d07_purity :
    F.isPure ↔ F.isHomotopyKSheaf ∧
    (∀ (x : X) (i : ℤ), i ≠ 0 → F.vanishes ⟨{x}, isCompact_singleton⟩ i) ∧
    (∀ x : X, ∃ (U : Set X) (N : ℤ), IsOpen U ∧ x ∈ U ∧
      ∀ (K : KSet X), K.1 ⊆ U → ∀ i : ℤ, i ≤ N → F.vanishes K i) :=
  Iff.rfl

theorem verify_d07_mvDescent : F.mvDescent ↔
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
        (F.obj I).d (n-3) (n-2) w = t := Iff.rfl

theorem verify_d07_continuousOnCompacts : F.continuousOnCompacts ↔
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
        (b : (F.obj M).X (i-1)), (F.obj M).d (i-1) i b = (F.res L M g).f i a) := Iff.rfl

end ImplicitAtlas
end
