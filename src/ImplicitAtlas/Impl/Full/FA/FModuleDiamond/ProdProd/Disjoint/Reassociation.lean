import ImplicitAtlas.Impl.Full.FA.FModuleStep.Slots

/-!
# Reassociation of two disjoint adjacent-pair merges (Pardon, Def. 7.1.6)

For the iterated tensor product `tensorFam`, merging the adjacent pair `(i, i+1)` and then the
pair `(l, l+1)` of the resulting family gives the same morphism as merging `(j, j+1)` first and
then `(r, r+1)`, whenever the two pairs are disjoint (`i + 1 < j`, `l + 1 = j`, `r = i`).
No symmetry, strictness or distinctness assumption on the objects is used; the proof is an
induction on the length that only uses associator naturality.
-/

noncomputable section
namespace ImplicitAtlas.Full.FA
open CategoryTheory MonoidalCategory
universe v u
variable {C : Type u} [Category.{v} C] [MonoidalCategory C]

namespace Disjoint

theorem tensor_eqToHom_eqToHom {A A' B B' : C} (h : A = A') (h' : B = B') :
    eqToHom h ⊗ eqToHom h' = eqToHom (by rw [h, h']) := by
  subst h; subst h'; simp

theorem tensor_comp_eqToHom {A B D : C} {x y : C} (f : A ⟶ B) (g : B ⟶ D) (h : x = y) :
    (f ≫ g) ⊗ eqToHom h = (f ⊗ 𝟙 x) ≫ (g ⊗ eqToHom h) := by
  subst h
  simp [← tensor_comp]

/-- `tensorPair` followed by a transport along an identification of the output family. -/
def pairMor (n : ℕ) (X : Fin (n+1) → C) (k : Fin n) (Y : Fin n → C) (h : pairFam X k = Y) :
    tensorFam (n+1) X ⟶ tensorFam n Y :=
  tensorPair n X k ≫ eqToHom (congrArg (tensorFam n) h)

theorem pairFam_castSucc_last (n : ℕ) (X : Fin (n+2) → C) (i : Fin n) :
    pairFam X i.castSucc (Fin.last n) = X (Fin.last (n+1)) := by
  have hk : i.castSucc < Fin.last n := Fin.castSucc_lt_last i
  simp [pairFam, not_lt.mpr hk.le, ne_of_gt hk]

theorem pairFam_castSucc_castSucc (n : ℕ) (X : Fin (n+2) → C) (i a : Fin n) :
    pairFam X i.castSucc a.castSucc = pairFam (fun b => X b.castSucc) i a := by
  simp [pairFam, Fin.succ_castSucc]

theorem pairMor_castSucc (n : ℕ) (X : Fin (n+2) → C) (i : Fin n) (Y : Fin (n+1) → C)
    (h : pairFam X i.castSucc = Y) :
    pairMor (n+1) X i.castSucc Y h =
      pairMor n (fun a => X a.castSucc) i (fun a => Y a.castSucc)
          (funext fun a => (pairFam_castSucc_castSucc n X i a).symm.trans (congrFun h a.castSucc)) ⊗
        eqToHom ((pairFam_castSucc_last n X i).symm.trans (congrFun h (Fin.last n))) := by
  subst h
  simp only [pairMor, tensorPair, Fin.lastCases_castSucc, eqToHom_refl, Category.comp_id]
  rw [tensor_comp_eqToHom, tensor_eqToHom_eqToHom]

theorem pairFam_last_castSucc (n : ℕ) (X : Fin (n+2) → C) (a : Fin n) :
    pairFam X (Fin.last n) a.castSucc = X a.castSucc.castSucc := by
  have hk : a.castSucc < Fin.last n := Fin.castSucc_lt_last a
  simp [pairFam, hk]

theorem pairFam_last_last (n : ℕ) (X : Fin (n+2) → C) :
    pairFam X (Fin.last n) (Fin.last n) = X (Fin.last n).castSucc ⊗ X (Fin.last (n+1)) := by
  simp [pairFam, Fin.succ_last]

theorem pairMor_last (n : ℕ) (X : Fin (n+2) → C) (Y : Fin (n+1) → C)
    (h : pairFam X (Fin.last n) = Y) :
    pairMor (n+1) X (Fin.last n) Y h =
      (α_ (tensorFam n (fun a => X a.castSucc.castSucc)) (X (Fin.last n).castSucc)
        (X (Fin.last (n+1)))).hom ≫
        (eqToHom (congrArg (tensorFam n) (funext fun a =>
            (pairFam_last_castSucc n X a).symm.trans (congrFun h a.castSucc) :
              (fun a : Fin n => X a.castSucc.castSucc) = fun a : Fin n => Y a.castSucc)) ⊗
          eqToHom ((pairFam_last_last n X).symm.trans (congrFun h (Fin.last n)) :
            X (Fin.last n).castSucc ⊗ X (Fin.last (n+1)) = Y (Fin.last n))) := by
  subst h
  rw [tensor_eqToHom_eqToHom]
  simp only [pairMor, tensorPair, Fin.lastCases_last, eqToHom_refl, Category.comp_id]

theorem pairMor_congr {n : ℕ} {X X' : Fin (n+1) → C} {k k' : Fin n} {Y : Fin n → C}
    (e : X = X') (hk : k = k') (h : pairFam X k = Y) (h' : pairFam X' k' = Y) :
    pairMor n X k Y h = eqToHom (congrArg (tensorFam (n+1)) e) ≫ pairMor n X' k' Y h' := by
  subst e hk
  simp [pairMor]

theorem pairMor_comp_eqToHom {n : ℕ} {X : Fin (n+1) → C} {k : Fin n} {Y Y' : Fin n → C}
    (h : pairFam X k = Y) (e : Y = Y') :
    pairMor n X k Y h ≫ eqToHom (congrArg (tensorFam n) e) = pairMor n X k Y' (h.trans e) := by
  subst e
  simp [pairMor]

theorem eqToHom_tensor_split {A A' B B' : C} (h : A ⊗ B = A' ⊗ B') (hA : A = A') (hB : B = B') :
    eqToHom h = eqToHom hA ⊗ eqToHom hB := by
  subst hA hB
  simp


theorem disjoint_aux : ∀ (n : ℕ) (X : Fin (n+2) → C) (i j : Fin (n+1)) (l r : Fin n)
    (Y₁ Y₂ : Fin (n+1) → C) (Z : Fin n → C)
    (hY₁ : pairFam X i = Y₁) (hY₂ : pairFam X j = Y₂)
    (hZ₁ : pairFam Y₁ l = Z) (hZ₂ : pairFam Y₂ r = Z),
    i.val + 1 < j.val → l.val + 1 = j.val → r.val = i.val →
    pairMor (n+1) X i Y₁ hY₁ ≫ pairMor n Y₁ l Z hZ₁ =
      pairMor (n+1) X j Y₂ hY₂ ≫ pairMor n Y₂ r Z hZ₂ := by
  intro n
  induction n with
  | zero =>
    intro X i j l
    exact l.elim0
  | succ n ih =>
    intro X i j l r Y₁ Y₂ Z hY₁ hY₂ hZ₁ hZ₂ ord left right
    have hjn : j.val < n + 2 := j.isLt
    obtain ⟨i0, rfl⟩ : ∃ i0 : Fin (n+1), i = i0.castSucc :=
      ⟨⟨i.val, by omega⟩, Fin.ext rfl⟩
    obtain ⟨r0, rfl⟩ : ∃ r0 : Fin n, r = r0.castSucc :=
      ⟨⟨r.val, by simp only [Fin.coe_castSucc] at right ord; omega⟩, Fin.ext rfl⟩
    rcases Fin.eq_castSucc_or_eq_last j with ⟨j0, rfl⟩ | rfl
    · -- the right pair is not at the end
      obtain ⟨l0, rfl⟩ : ∃ l0 : Fin n, l = l0.castSucc :=
        ⟨⟨l.val, by simp only [Fin.coe_castSucc] at left ord; omega⟩, Fin.ext rfl⟩
      have key := ih (fun a => X a.castSucc) i0 j0 l0 r0 (fun a => Y₁ a.castSucc)
        (fun a => Y₂ a.castSucc) (fun a => Z a.castSucc)
        (funext fun a => (pairFam_castSucc_castSucc (n+1) X i0 a).symm.trans
          (congrFun hY₁ a.castSucc))
        (funext fun a => (pairFam_castSucc_castSucc (n+1) X j0 a).symm.trans
          (congrFun hY₂ a.castSucc))
        (funext fun a => (pairFam_castSucc_castSucc n Y₁ l0 a).symm.trans
          (congrFun hZ₁ a.castSucc))
        (funext fun a => (pairFam_castSucc_castSucc n Y₂ r0 a).symm.trans
          (congrFun hZ₂ a.castSucc))
        (by simpa using ord) (by simpa using left) (by simpa using right)
      rw [pairMor_castSucc (n+1) X i0 Y₁ hY₁, pairMor_castSucc n Y₁ l0 Z hZ₁,
        pairMor_castSucc (n+1) X j0 Y₂ hY₂, pairMor_castSucc n Y₂ r0 Z hZ₂,
        ← tensor_comp, ← tensor_comp, key]
      simp only [eqToHom_trans]
    · -- the right pair is at the end
      have hl : l = Fin.last n := Fin.ext (by simp only [Fin.val_last] at left ⊢; omega)
      subst hl
      obtain ⟨i1, rfl⟩ : ∃ i1 : Fin n, i0 = i1.castSucc :=
        ⟨⟨i0.val, by simp only [Fin.coe_castSucc, Fin.val_last] at ord; omega⟩, Fin.ext rfl⟩
      have hk : i1 = r0 := Fin.ext (by simp only [Fin.coe_castSucc] at right; omega)
      rw [pairMor_castSucc (n+1) X i1.castSucc Y₁ hY₁, pairMor_castSucc n _ i1 _ _,
        pairMor_last n Y₁ Z hZ₁, pairMor_last (n+1) X Y₂ hY₂, pairMor_castSucc n Y₂ r0 Z hZ₂]
      simp only [Category.assoc]
      rw [associator_naturality_assoc]
      congr 1
      rw [← tensor_comp, ← tensor_comp]
      congr 1
      · rw [pairMor_comp_eqToHom _ (funext fun a =>
          (pairFam_last_castSucc n Y₁ a).symm.trans (congrFun hZ₁ a.castSucc))]
        exact pairMor_congr (funext fun a =>
          (pairFam_last_castSucc (n+1) X a).symm.trans (congrFun hY₂ a.castSucc)) hk _ _
      · simp only [tensor_eqToHom_eqToHom, eqToHom_trans]

set_option maxHeartbeats 1000000 in
/-- The two orders of merging two disjoint adjacent pairs give the same family. -/
theorem pairFam_disjoint {n : ℕ} (X : Fin (n+2) → C) (i j : Fin (n+1)) (l r : Fin n)
    (ord : i.val + 1 < j.val) (left : l.val + 1 = j.val) (right : r.val = i.val) :
    pairFam (pairFam X i) l = pairFam (pairFam X j) r := by
  funext x
  have hlr : r.val < l.val := by omega
  simp only [pairFam, Fin.lt_def, Fin.ext_iff, Fin.val_succ, Fin.coe_castSucc]
  split_ifs <;> first | (exfalso; omega) | rfl

theorem pair_reassociate {m k₁ k₂ n : ℕ} (X : Fin m → C)
    (h₁ : k₁ + 1 = m) (h₂ : k₂ + 1 = m) (e₁ : n + 1 = k₁) (e₂ : n + 1 = k₂)
    (i : Fin k₁) (j : Fin k₂) (l r : Fin n)
    (ord : i.val + 1 < j.val) (left : l.val + 1 = j.val) (right : r.val = i.val) :
    let X₁ := fun x : Fin (k₁+1) => X (x.cast h₁)
    let X₂ := fun x : Fin (k₂+1) => X (x.cast h₂)
    let Y₁ := pairFam X₁ i
    let Y₂ := pairFam X₂ j
    let Y₁' := fun x : Fin (n+1) => Y₁ (x.cast e₁)
    let Y₂' := fun x : Fin (n+1) => Y₂ (x.cast e₂)
    ∃ H : pairFam Y₁' l = pairFam Y₂' r,
      eqToHom (tensorFam_cast h₁ X) ≫ tensorPair k₁ X₁ i ≫
        eqToHom (tensorFam_cast e₁ Y₁) ≫ tensorPair n Y₁' l ≫ eqToHom (congrArg (tensorFam n) H) =
      eqToHom (tensorFam_cast h₂ X) ≫ tensorPair k₂ X₂ j ≫
        eqToHom (tensorFam_cast e₂ Y₂) ≫ tensorPair n Y₂' r := by
  subst h₁
  have hk : k₂ = k₁ := by omega
  subst hk
  subst e₁
  intro X₁ X₂ Y₁ Y₂ Y₁' Y₂'
  have H := pairFam_disjoint X i j l r ord left right
  refine ⟨H, ?_⟩
  have key := disjoint_aux n X i j l r (pairFam X i) (pairFam X j) (pairFam (pairFam X j) r)
    rfl rfl H rfl ord left right
  simp only [pairMor, eqToHom_refl, Category.comp_id, Category.assoc] at key
  show 𝟙 _ ≫ tensorPair (n+1) X i ≫ 𝟙 _ ≫ tensorPair n (pairFam X i) l ≫
      eqToHom (congrArg (tensorFam n) H) =
    𝟙 _ ≫ tensorPair (n+1) X j ≫ 𝟙 _ ≫ tensorPair n (pairFam X j) r
  simpa using key

end Disjoint
end ImplicitAtlas.Full.FA
end
