import ImplicitAtlas.Impl.Full.FA.FModuleStep.Slots


/-! # Natural transformations of tensor words (support for FA02DM)
Pardon §7.1, (7.1.6): componentwise maps of left-associated tensor words commute with the
reassociation `tensorPair` exposing one adjacent pair, up to the evident componentwise map
`pairMap` on the paired family. This is the interchange law used for the local confluence of a
product and a face map. -/

noncomputable section
namespace ImplicitAtlas.Full.FA.ProdFaceDiamond
open CategoryTheory MonoidalCategory
universe v u
variable {C : Type u} [Category.{v} C] [MonoidalCategory C]

theorem pairFam_lt {n : ℕ} (X : Fin (n+1) → C) {k i : Fin n} (h : i < k) :
    pairFam X k i = X i.castSucc := if_pos h

theorem pairFam_eq {n : ℕ} (X : Fin (n+1) → C) (k : Fin n) :
    pairFam X k k = X k.castSucc ⊗ X k.succ := by
  simp [pairFam]

theorem pairFam_gt {n : ℕ} (X : Fin (n+1) → C) {k i : Fin n} (h : k < i) :
    pairFam X k i = X i.succ := by
  simp [pairFam, not_lt_of_gt h, ne_of_gt h]

/-- The componentwise map on the paired family induced by a componentwise map of `X`. -/
def pairMap {n : ℕ} {X Y : Fin (n+1) → C} (f : ∀ i, X i ⟶ Y i) (k i : Fin n) :
    pairFam X k i ⟶ pairFam Y k i :=
  if h : i < k then eqToHom (pairFam_lt X h) ≫ f i.castSucc ≫ eqToHom (pairFam_lt Y h).symm
  else if h' : i = k then
    eqToHom (by subst h'; exact pairFam_eq X i) ≫ (f i.castSucc ⊗ f i.succ) ≫
      eqToHom (by subst h'; exact (pairFam_eq Y i).symm)
  else eqToHom (pairFam_gt X (lt_of_le_of_ne (not_lt.mp h) (Ne.symm h'))) ≫ f i.succ ≫
      eqToHom (pairFam_gt Y (lt_of_le_of_ne (not_lt.mp h) (Ne.symm h'))).symm

theorem pairMap_lt {n : ℕ} {X Y : Fin (n+1) → C} (f : ∀ i, X i ⟶ Y i) {k i : Fin n} (h : i < k) :
    pairMap f k i = eqToHom (pairFam_lt X h) ≫ f i.castSucc ≫ eqToHom (pairFam_lt Y h).symm := by
  simp [pairMap, h]

theorem pairMap_eq {n : ℕ} {X Y : Fin (n+1) → C} (f : ∀ i, X i ⟶ Y i) (k : Fin n) :
    pairMap f k k = eqToHom (pairFam_eq X k) ≫ (f k.castSucc ⊗ f k.succ) ≫
      eqToHom (pairFam_eq Y k).symm := by
  simp [pairMap]

theorem pairMap_gt {n : ℕ} {X Y : Fin (n+1) → C} (f : ∀ i, X i ⟶ Y i) {k i : Fin n} (h : k < i) :
    pairMap f k i = eqToHom (pairFam_gt X h) ≫ f i.succ ≫ eqToHom (pairFam_gt Y h).symm := by
  simp [pairMap, not_lt_of_gt h, ne_of_gt h]


theorem eqToHom_tensor_eqToHom {A A' B B' : C} (h1 : A = A') (h2 : B = B')
    (h : A ⊗ B = A' ⊗ B') : eqToHom h = eqToHom h1 ⊗ eqToHom h2 := by
  subst h1; subst h2; simp

/-- The family under `castSucc` of a pair family at the last slot is the shifted family. -/
theorem pairFam_last_fam {n : ℕ} (X : Fin (n+2) → C) :
    (fun i : Fin n => pairFam X (Fin.last n) i.castSucc) = fun i => X i.castSucc.castSucc :=
  funext fun i => pairFam_lt X (Fin.castSucc_lt_last i)

theorem pairFam_last_eq {n : ℕ} (X : Fin (n+2) → C) :
    eqToHom (pairFam_last n X) =
      eqToHom (congrArg (tensorFam n) (pairFam_last_fam X)) ⊗ eqToHom (pairFam_eq X (Fin.last n)) :=
  eqToHom_tensor_eqToHom _ _ _


theorem pairFam_castSucc_fam {n : ℕ} (X : Fin (n+2) → C) (k : Fin n) :
    (fun j : Fin n => pairFam X k.castSucc j.castSucc) = pairFam (fun i => X i.castSucc) k := by
  funext j
  simp [pairFam, Fin.succ_castSucc]

theorem pairFam_castSucc_last {n : ℕ} (X : Fin (n+2) → C) (k : Fin n) :
    pairFam X k.castSucc (Fin.last n) = X (Fin.last (n+1)) := by
  have hk := Fin.castSucc_lt_last k
  simp [pairFam, not_lt.mpr hk.le, ne_of_gt hk]

theorem pairFam_castSucc_eq {n : ℕ} (X : Fin (n+2) → C) (k : Fin n) :
    eqToHom (pairFam_castSucc n X k) =
      eqToHom (congrArg (tensorFam n) (pairFam_castSucc_fam X k)) ⊗
        eqToHom (pairFam_castSucc_last X k) :=
  eqToHom_tensor_eqToHom _ _ _

theorem pairMap_castSucc {n : ℕ} {X Y : Fin (n+2) → C} (f : ∀ i, X i ⟶ Y i) (k j : Fin n) :
    pairMap (fun i => f i.castSucc) k j ≫ eqToHom (congrFun (pairFam_castSucc_fam Y k).symm j) =
      eqToHom (congrFun (pairFam_castSucc_fam X k).symm j) ≫ pairMap f k.castSucc j.castSucc := by
  rcases lt_trichotomy j k with h | h | h
  · have h' : j.castSucc < k.castSucc := Fin.castSucc_lt_castSucc_iff.mpr h
    rw [pairMap_lt _ h, pairMap_lt f h']
    simp
  · subst h
    rw [pairMap_eq, pairMap_eq]
    simp [Fin.succ_castSucc]
  · have h' : k.castSucc < j.castSucc := Fin.castSucc_lt_castSucc_iff.mpr h
    rw [pairMap_gt _ h, pairMap_gt f h']
    simp [Fin.succ_castSucc]

theorem tensorPair_natural : ∀ (n : ℕ) {X Y : Fin (n+1) → C} (f : ∀ i, X i ⟶ Y i) (k : Fin n),
    tensorFamMap (n+1) f ≫ tensorPair n Y k = tensorPair n X k ≫ tensorFamMap n (pairMap f k)
  | 0, _, _, _, k => Fin.elim0 k
  | n+1, X, Y, f, k => by
    induction k using Fin.lastCases with
    | last =>
      have hX : tensorPair (n+1) X (Fin.last n) =
          (α_ (tensorFam n (fun i => X i.castSucc.castSucc)) (X (Fin.last n).castSucc)
            (X (Fin.last (n+1)))).hom ≫ eqToHom (pairFam_last n X).symm := by
        simp [tensorPair]
      have hY : tensorPair (n+1) Y (Fin.last n) =
          (α_ (tensorFam n (fun i => Y i.castSucc.castSucc)) (Y (Fin.last n).castSucc)
            (Y (Fin.last (n+1)))).hom ≫ eqToHom (pairFam_last n Y).symm := by
        simp [tensorPair]
      rw [hX, hY]
      have e1 : tensorFamMap (n+2) f =
          (tensorFamMap n (fun i => f i.castSucc.castSucc) ⊗ f (Fin.last n).castSucc) ⊗
            f (Fin.last (n+1)) := rfl
      have e2 : tensorFamMap (n+1) (pairMap f (Fin.last n)) =
          tensorFamMap n (fun i => pairMap f (Fin.last n) i.castSucc) ⊗
            pairMap f (Fin.last n) (Fin.last n) := rfl
      have sX : eqToHom (pairFam_last n X).symm =
          eqToHom (congrArg (tensorFam n) (pairFam_last_fam X)).symm ⊗
            eqToHom (pairFam_eq X (Fin.last n)).symm :=
        eqToHom_tensor_eqToHom (congrArg (tensorFam n) (pairFam_last_fam X)).symm
          (pairFam_eq X (Fin.last n)).symm _
      have sY : eqToHom (pairFam_last n Y).symm =
          eqToHom (congrArg (tensorFam n) (pairFam_last_fam Y)).symm ⊗
            eqToHom (pairFam_eq Y (Fin.last n)).symm :=
        eqToHom_tensor_eqToHom (congrArg (tensorFam n) (pairFam_last_fam Y)).symm
          (pairFam_eq Y (Fin.last n)).symm _
      rw [e1, ← Category.assoc, associator_naturality, Category.assoc, Category.assoc]
      congr 1
      rw [e2, sX, sY, ← tensor_comp, ← tensor_comp]
      congr 1
      · have := tensorFamMap_congr (n := n) (pairFam_last_fam X).symm (pairFam_last_fam Y).symm
          (fun i => f i.castSucc.castSucc) (fun i => pairMap f (Fin.last n) i.castSucc) (by
            intro i
            dsimp only
            rw [pairMap_lt f (Fin.castSucc_lt_last i)]
            simp)
        simpa using this
      · rw [pairMap_eq f (Fin.last n)]
        simp
    | cast i =>
      have hX : tensorPair (n+1) X i.castSucc =
          (tensorPair n (fun j => X j.castSucc) i ⊗ 𝟙 (X (Fin.last (n+1)))) ≫
            eqToHom (pairFam_castSucc n X i).symm := by
        simp [tensorPair]
      have hY : tensorPair (n+1) Y i.castSucc =
          (tensorPair n (fun j => Y j.castSucc) i ⊗ 𝟙 (Y (Fin.last (n+1)))) ≫
            eqToHom (pairFam_castSucc n Y i).symm := by
        simp [tensorPair]
      rw [hX, hY]
      have ih := tensorPair_natural n (X := fun j => X j.castSucc) (Y := fun j => Y j.castSucc)
        (fun j => f j.castSucc) i
      have e1 : tensorFamMap (n+2) f =
          tensorFamMap (n+1) (fun j => f j.castSucc) ⊗ f (Fin.last (n+1)) := rfl
      have e2 : tensorFamMap (n+1) (pairMap f i.castSucc) =
          tensorFamMap n (fun j => pairMap f i.castSucc j.castSucc) ⊗
            pairMap f i.castSucc (Fin.last n) := rfl
      have this1 : tensorFamMap (n+2) f ≫ (tensorPair n (fun j => Y j.castSucc) i ⊗ 𝟙 (Y (Fin.last (n+1)))) =
          (tensorPair n (fun j => X j.castSucc) i ⊗ 𝟙 (X (Fin.last (n+1)))) ≫
            (tensorFamMap n (pairMap (fun j => f j.castSucc) i) ⊗ f (Fin.last (n+1))) := by
        rw [e1, ← tensor_comp, ← tensor_comp, ih]
        simp
      have sX : eqToHom (pairFam_castSucc n X i).symm =
          eqToHom (congrArg (tensorFam n) (pairFam_castSucc_fam X i)).symm ⊗
            eqToHom (pairFam_castSucc_last X i).symm :=
        eqToHom_tensor_eqToHom (congrArg (tensorFam n) (pairFam_castSucc_fam X i)).symm
          (pairFam_castSucc_last X i).symm _
      have sY : eqToHom (pairFam_castSucc n Y i).symm =
          eqToHom (congrArg (tensorFam n) (pairFam_castSucc_fam Y i)).symm ⊗
            eqToHom (pairFam_castSucc_last Y i).symm :=
        eqToHom_tensor_eqToHom (congrArg (tensorFam n) (pairFam_castSucc_fam Y i)).symm
          (pairFam_castSucc_last Y i).symm _
      have key : (tensorFamMap n (pairMap (fun j => f j.castSucc) i) ⊗ f (Fin.last (n+1))) ≫
            eqToHom (pairFam_castSucc n Y i).symm =
          eqToHom (pairFam_castSucc n X i).symm ≫ tensorFamMap (n+1) (pairMap f i.castSucc) := by
        rw [e2, sX, sY, ← tensor_comp, ← tensor_comp]
        congr 1
        · exact tensorFamMap_congr (n := n) (pairFam_castSucc_fam X i).symm
            (pairFam_castSucc_fam Y i).symm _ _ (fun j => pairMap_castSucc f i j)
        · have hlt : i.castSucc < Fin.last n := Fin.castSucc_lt_last i
          rw [pairMap_gt f hlt]
          simp
      rw [← Category.assoc (tensorFamMap (n+2) f), this1, Category.assoc, Category.assoc, key]


/-- Naturality of the reindexing isomorphism `tensorFam_cast`. -/
theorem tensorFam_cast_natural {n m : ℕ} (e : n = m) {X Y : Fin m → C} (f : ∀ i, X i ⟶ Y i) :
    tensorFamMap m f ≫ eqToHom (tensorFam_cast e Y) =
      eqToHom (tensorFam_cast e X) ≫ tensorFamMap n (fun i => f (i.cast e)) := by
  subst e
  change tensorFamMap n f ≫ 𝟙 _ = 𝟙 _ ≫ tensorFamMap n f
  simp

/-- The abstract local-confluence square: a componentwise commuting square for the paired
families commutes after assembling the tensor words. -/
theorem diamond_pair {M : ℕ} {X Y : Fin (M+1) → C} {Z V : Fin M → C} (s : Fin M)
    (P₁ : ∀ i, pairFam X s i ⟶ Z i) (F₁ : ∀ i, Z i ⟶ V i) (F₂ : ∀ j, X j ⟶ Y j)
    (P₂ : ∀ i, pairFam Y s i ⟶ V i)
    (h : ∀ i, P₁ i ≫ F₁ i = pairMap F₂ s i ≫ P₂ i) :
    (tensorPair M X s ≫ tensorFamMap M P₁) ≫ tensorFamMap M F₁ =
      tensorFamMap (M+1) F₂ ≫ (tensorPair M Y s ≫ tensorFamMap M P₂) := by
  rw [Category.assoc, tensorFamMap_comp]
  have e : (fun i => P₁ i ≫ F₁ i) = fun i => pairMap F₂ s i ≫ P₂ i := funext h
  rw [e, ← tensorFamMap_comp, ← Category.assoc, ← tensorPair_natural M F₂ s]
  simp only [Category.assoc]

end ImplicitAtlas.Full.FA.ProdFaceDiamond
end
