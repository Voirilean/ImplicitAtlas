import Mathlib

/-! Pardon (7.1.6). Left-associated finite tensor words, including the empty word,
and the canonical reassociation exposing exactly one adjacent pair. -/

noncomputable section
namespace ImplicitAtlas.Full.FA
open CategoryTheory MonoidalCategory
universe v u
variable {C : Type u} [Category.{v} C] [MonoidalCategory C]

/-- The left side of (7.1.6), with a leading tensor unit. -/
def tensorFam : (n : ℕ) → (Fin n → C) → C
  | 0, _ => 𝟙_ C
  | n+1, X => tensorFam n (fun i => X i.castSucc) ⊗ X (Fin.last n)

/-- Map each component with no change of parenthesization. -/
def tensorFamMap : (n : ℕ) → {X Y : Fin n → C} → (∀ i, X i ⟶ Y i) →
    (tensorFam n X ⟶ tensorFam n Y)
  | 0, _, _, _ => 𝟙 _
  | n+1, X, Y, f =>
    tensorFamMap n (X := fun i => X i.castSucc) (Y := fun i => Y i.castSucc)
      (fun i => f i.castSucc) ⊗ f (Fin.last n)

/-- Group entries k and k+1 together, preserving their order. -/
def pairFam {n : ℕ} (X : Fin (n+1) → C) (k i : Fin n) : C :=
  if i < k then X i.castSucc else if i = k then X i.castSucc ⊗ X i.succ else X i.succ

theorem pairFam_last (n : ℕ) (X : Fin (n+2) → C) :
    tensorFam (n+1) (pairFam X (Fin.last n)) =
      tensorFam n (fun i => X i.castSucc.castSucc) ⊗
        (X (Fin.last n).castSucc ⊗ X (Fin.last (n+1))) := by
  have e : (fun i : Fin n => pairFam X (Fin.last n) i.castSucc) =
      fun i => X i.castSucc.castSucc := by
    funext i
    exact if_pos (Fin.castSucc_lt_last i)
  rw [tensorFam, e]
  simp [pairFam]

theorem pairFam_castSucc (n : ℕ) (X : Fin (n+2) → C) (k : Fin n) :
    tensorFam (n+1) (pairFam X k.castSucc) =
      tensorFam n (pairFam (fun i => X i.castSucc) k) ⊗ X (Fin.last (n+1)) := by
  have e : (fun i : Fin n => pairFam X k.castSucc i.castSucc) =
      pairFam (fun i => X i.castSucc) k := by
    funext i
    simp [pairFam, Fin.succ_castSucc]
  rw [tensorFam, e]
  have hk := Fin.castSucc_lt_last k
  simp [pairFam, not_lt.mpr hk.le, ne_of_gt hk]

/-- Move the parentheses only. The multiplication itself is then a component
of a tensorFamMap on the shorter family. -/
def tensorPair : (n : ℕ) → (X : Fin (n+1) → C) → (k : Fin n) →
    (tensorFam (n+1) X ⟶ tensorFam n (pairFam X k))
  | 0, _, k => Fin.elim0 k
  | n+1, X, k => Fin.lastCases (motive := fun j =>
      tensorFam (n+2) X ⟶ tensorFam (n+1) (pairFam X j))
    ((α_ (tensorFam n (fun i => X i.castSucc.castSucc))
      (X (Fin.last n).castSucc) (X (Fin.last (n+1)))).hom ≫
      eqToHom (pairFam_last n X).symm)
    (fun i => (tensorPair n (fun j => X j.castSucc) i ⊗ 𝟙 (X (Fin.last (n+1)))) ≫
      eqToHom (pairFam_castSucc n X i).symm) k

end ImplicitAtlas.Full.FA
end
