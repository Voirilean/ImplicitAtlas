import ImplicitAtlas.Specs.Full.FA.FModuleStep

/-! Naturality of the reassociation in the tensor word of Pardon (7.1.6). -/

noncomputable section
namespace ImplicitAtlas.Full.FA.Disjoint
open CategoryTheory MonoidalCategory
universe v u
variable {C : Type u} [Category.{v} C] [MonoidalCategory C]

private def paired {n : ℕ} {X Y : Fin (n+1) → C} (f : ∀ i, X i ⟶ Y i)
    (k i : Fin n) : pairFam X k i ⟶ pairFam Y k i :=
  if h : i < k then
    cast (by simp [pairFam, h]) (f i.castSucc)
  else if e : i = k then
    cast (by simp [pairFam, h, e]) (f i.castSucc ⊗ f i.succ)
  else
    cast (by simp [pairFam, h, e]) (f i.succ)

private theorem paired_spec {n : ℕ} {X Y : Fin (n+1) → C} (f : ∀ i, X i ⟶ Y i)
    (k i : Fin n) :
    (i < k → HEq (paired f k i) (f i.castSucc)) ∧
    (i = k → HEq (paired f k i) (f i.castSucc ⊗ f i.succ)) ∧
    (k < i → HEq (paired f k i) (f i.succ)) := by
  rcases lt_trichotomy i k with h | h | h
  · simp [paired, cast_heq, h, h.ne, not_lt.mpr h.le]
  · subst i
    simp [paired, cast_heq]
  · simp [paired, cast_heq, h, h.ne', not_lt.mpr h.le]

/-- Move a last-factor tensor map through a change of presentation of its endpoints. -/
private theorem append_square {n : ℕ} {U V : Fin n → C} {P Q : C}
    {X Y : Fin (n+1) → C}
    (g : ∀ i, X i ⟶ Y i) (p : ∀ i, U i ⟶ V i) (q : P ⟶ Q)
    (ex : tensorFam (n+1) X = tensorFam n U ⊗ P)
    (ey : tensorFam (n+1) Y = tensorFam n V ⊗ Q)
    (xu : (fun i : Fin n => X i.castSucc) = U)
    (yv : (fun i : Fin n => Y i.castSucc) = V)
    (xp : X (Fin.last n) = P) (yq : Y (Fin.last n) = Q)
    (hp : ∀ i, HEq (g i.castSucc) (p i))
    (hq : HEq (g (Fin.last n)) q) :
    (tensorFamMap n p ⊗ q) ≫ eqToHom ey.symm =
      eqToHom ex.symm ≫ tensorFamMap (n+1) g := by
  subst U V P Q
  have ep : (fun i : Fin n => g i.castSucc) = p := funext fun i => eq_of_heq (hp i)
  have eq : g (Fin.last n) = q := eq_of_heq hq
  subst p q
  have sx : eqToHom ex.symm = 𝟙 (tensorFam (n+1) X) :=
    eqToHom_refl _ ex.symm
  have sy : eqToHom ey.symm = 𝟙 (tensorFam (n+1) Y) :=
    eqToHom_refl _ ey.symm
  rw [sx, sy]
  exact (Category.comp_id (tensorFamMap (n+1) g)).trans (Category.id_comp _).symm

private theorem paired_natural {n : ℕ} {X Y : Fin (n+1) → C} (f : ∀ i, X i ⟶ Y i)
    (k : Fin n) :
    tensorFamMap (n+1) f ≫ tensorPair n Y k =
      tensorPair n X k ≫ tensorFamMap n (paired f k) := by
  induction n with
  | zero => exact Fin.elim0 k
  | succ n ih =>
    induction k using Fin.lastCases with
    | last =>
      rw [tensorPair, tensorPair, Fin.lastCases_last, Fin.lastCases_last]
      let p := fun i : Fin n => f i.castSucc.castSucc
      have a := associator_naturality (tensorFamMap n p)
        (f (Fin.last n).castSucc) (f (Fin.last (n+1)))
      have b := append_square (paired f (Fin.last n)) p
        (f (Fin.last n).castSucc ⊗ f (Fin.last (n+1)))
        (pairFam_last n X) (pairFam_last n Y)
        (funext fun i => if_pos (Fin.castSucc_lt_last i))
        (funext fun i => if_pos (Fin.castSucc_lt_last i))
        (by simp [pairFam]) (by simp [pairFam])
        (fun i => (paired_spec f _ _).1 (Fin.castSucc_lt_last i))
        ((paired_spec f _ _).2.1 rfl)
      rw [Category.assoc, ← b, ← Category.assoc, ← Category.assoc, ← a]
      rfl
    | cast i =>
      rw [tensorPair, tensorPair, Fin.lastCases_castSucc, Fin.lastCases_castSucc]
      let f' := fun j : Fin (n+1) => f j.castSucc
      have h := Fin.castSucc_lt_last i
      have b := append_square (paired f i.castSucc) (paired f' i) (f (Fin.last (n+1)))
        (pairFam_castSucc n X i) (pairFam_castSucc n Y i)
        (by funext j; simp [pairFam, Fin.succ_castSucc])
        (by funext j; simp [pairFam, Fin.succ_castSucc])
        (by simp [pairFam, not_lt.mpr h.le, h.ne'])
        (by simp [pairFam, not_lt.mpr h.le, h.ne'])
        (by
          intro j
          have l := paired_spec f i.castSucc j.castSucc
          have r := paired_spec f' i j
          rcases lt_trichotomy j i with lt | eq | gt
          · exact (l.1 (Fin.castSucc_lt_castSucc_iff.mpr lt)).trans (r.1 lt).symm
          · exact (l.2.1 (congrArg Fin.castSucc eq)).trans (r.2.1 eq).symm
          · exact (l.2.2 (Fin.castSucc_lt_castSucc_iff.mpr gt)).trans (r.2.2 gt).symm)
        ((paired_spec f _ _).2.2 h)
      rw [Category.assoc, ← b, ← Category.assoc, ← Category.assoc]
      change ((tensorFamMap (n+1) f' ⊗ f (Fin.last (n+1))) ≫ _) ≫ _ = _
      rw [← tensor_comp, ← tensor_comp, Category.id_comp, Category.comp_id, ih f' i]

/-- Reassociate after mapping each component, or map the shorter paired word. -/
theorem pair_natural {m n : ℕ} (e : n + 1 = m)
    {X Y : Fin m → C} (f : ∀ i, X i ⟶ Y i) (k : Fin n) :
    let X' := fun i : Fin (n+1) => X (i.cast e)
    let Y' := fun i : Fin (n+1) => Y (i.cast e)
    ∃ g : ∀ i, pairFam X' k i ⟶ pairFam Y' k i,
      (∀ i : Fin n,
          (i < k → HEq (g i) (f (i.castSucc.cast e))) ∧
          (i = k → HEq (g i) (f (i.castSucc.cast e) ⊗ f (i.succ.cast e))) ∧
          (k < i → HEq (g i) (f (i.succ.cast e)))) ∧
      tensorFamMap m f ≫ eqToHom (tensorFam_cast e Y) ≫ tensorPair n Y' k =
        eqToHom (tensorFam_cast e X) ≫ tensorPair n X' k ≫
          tensorFamMap n (X := pairFam X' k) (Y := pairFam Y' k) g :=
  by
    subst m
    refine ⟨paired f k, paired_spec f k, ?_⟩
    simpa only [Fin.cast_refl, eqToHom_refl, Category.id_comp] using paired_natural f k

end ImplicitAtlas.Full.FA.Disjoint
end
