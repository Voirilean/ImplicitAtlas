import ImplicitAtlas.Impl.Full.FA.ProductSlot
import ImplicitAtlas.Impl.Full.FA.InnerFaceSlot
import ImplicitAtlas.Impl.Full.FA.ElementaryWitness
import ImplicitAtlas.Specs.Full.FA.TensorFamily

/-! # Positioned elementary operations in (7.1.6)
The embeddings determine a unique position and a unique datum there, even if
some faces of the simplex coincide or a decomposition has repeated breakpoints. -/

noncomputable section
namespace ImplicitAtlas.Full.FA
open CategoryTheory MonoidalCategory
universe v u
variable {C : Type u} [Category.{v} C] [MonoidalCategory C]

theorem tensorFam_cast {n m : ℕ} (e : n = m) (X : Fin m → C) :
    tensorFam m X = tensorFam n (fun i => X (i.cast e)) := by
  subst m
  rfl

@[simp] theorem tensorFamMap_id (n : ℕ) (X : Fin n → C) :
    tensorFamMap n (X := X) (Y := X) (fun i => 𝟙 (X i)) = 𝟙 _ := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [tensorFamMap, ih]
    simp [tensorFam]

theorem tensorFamMap_comp (n : ℕ) {X Y Z : Fin n → C}
    (f : ∀ i, X i ⟶ Y i) (g : ∀ i, Y i ⟶ Z i) :
    tensorFamMap n f ≫ tensorFamMap n g = tensorFamMap n (fun i => f i ≫ g i) := by
  induction n with
  | zero => simp [tensorFamMap]
  | succ n ih =>
    rw [tensorFamMap, tensorFamMap, tensorFamMap, ← MonoidalCategory.tensor_comp, ih]

/-- Pointwise transport through the whole tensor word. -/
theorem tensorFamMap_eqToHom {n : ℕ} {X Y : Fin n → C} (h : ∀ i, X i = Y i) :
    tensorFamMap n (X := X) (Y := Y) (fun i => eqToHom (h i)) =
      eqToHom (congrArg (tensorFam n) (funext h)) := by
  have e := funext h
  subst Y
  exact tensorFamMap_id n X

/-- Transport the input and output of a componentwise map separately. -/
theorem tensorFamMap_congr {n : ℕ} {X X' Y Y' : Fin n → C}
    (ex : X = X') (ey : Y = Y') (f : ∀ i, X i ⟶ Y i) (g : ∀ i, X' i ⟶ Y' i)
    (h : ∀ i, f i ≫ eqToHom (congrFun ey i) = eqToHom (congrFun ex i) ≫ g i) :
    tensorFamMap n f ≫ eqToHom (congrArg (tensorFam n) ey) =
      eqToHom (congrArg (tensorFam n) ex) ≫ tensorFamMap n g := by
  subst X'
  subst Y'
  simp only [eqToHom_refl, Category.comp_id, Category.id_comp] at h ⊢
  rw [funext h]

/-- Reassociation is compatible with equality transport, including a
change of presentation of the slot. -/
theorem tensorPair_congr {n : ℕ} {X Y : Fin (n + 1) → C} {i j : Fin n}
    (e : X = Y) (k : i = j) :
    tensorPair n X i ≫ eqToHom (congrArg (tensorFam n) (congr (congrArg pairFam e) k)) =
      eqToHom (congrArg (tensorFam (n+1)) e) ≫ tensorPair n Y j := by
  subst Y
  subst j
  simp

namespace FlowFactors.Coarsens
variable {Z : SemiBase} {P : Generators Z} {t : FlowTriple P} {a b : FlowFactors t}

/-- A product deletes the breakpoint immediately after the output slot. -/
structure ProductPosition (c : Coarsens a b) (h : c.IsProd) where
  slot : Fin b.m
  skip : ∀ i : Fin (b.m + 1), (c.ιa i).val = if i.val ≤ slot.val then i.val else i.val + 1
  before : ∀ i : Fin b.m, i < slot → b.factor i = a.factor (i.castSucc.cast h.1)
  after : ∀ i : Fin b.m, slot < i → b.factor i = a.factor (i.succ.cast h.1)
  datum : ProdDatum (b.factor slot) (a.factor (slot.castSucc.cast h.1))
    (a.factor (slot.succ.cast h.1))
  cut : datum.k.val = (a.factor (slot.castSucc.cast h.1)).n
  middle : (⟨_, datum.q⟩ : P.total) = ⟨_, a.label (slot.succ.cast h.1).castSucc⟩

/-- The local face coordinate retains the actual deleted index, not just its image simplex. -/
structure FacePosition (c : Coarsens a b) (h : c.IsFace) where
  gap : ℕ
  slot : Fin b.m
  pos : 0 < gap
  bound : gap < b.ell
  skip : ∀ x : Fin (a.ell + 1), (c.ιj x).val = if x.val < gap then x.val else x.val + 1
  lo : (b.a slot.castSucc).val < gap
  hi : gap < (b.a slot.succ).val
  other : ∀ j : Fin b.m, j ≠ slot → b.factor j = a.factor (j.cast h.1)
  datum : FaceDatum (b.factor slot) (a.factor (slot.cast h.1))
  index : datum.k.val = gap - (b.a slot.castSucc).val

variable {c : Coarsens a b}

instance {h : c.IsProd} : Subsingleton (ProductPosition c h) where
  allEq := by
    rintro ⟨i, fi, _, _, d, kd, qd⟩ ⟨j, fj, _, _, e, ke, qe⟩
    have ij : i = j := by
      have l := (fi i.succ).symm.trans (fj i.succ)
      have r := (fi j.succ).symm.trans (fj j.succ)
      apply Fin.ext
      simp only [Fin.val_succ] at l r
      split_ifs at l r <;> omega
    subst j
    have ed : d = e := by
      have k : d.k = e.k := Fin.ext (kd.trans ke.symm)
      have q := qd.trans qe.symm
      cases d
      cases e
      cases k
      have aux {z : Z.cell 0} {p q : P.gen z} (e : (⟨z,p⟩ : P.total) = ⟨z,q⟩) : p = q := by
        simpa using e
      cases aux q
      rfl
    subst e
    rfl

instance {h : c.IsFace} : Subsingleton (FacePosition c h) where
  allEq := by
    rintro ⟨r, i, _, br, fr, li, ui, _, d, kd⟩ ⟨s, j, _, bs, fs, lj, uj, _, e, ke⟩
    have rs : r = s := by
      have ell := h.2
      have l := (fr ⟨r, by omega⟩).symm.trans (fs _)
      have u := (fr ⟨s, by omega⟩).symm.trans (fs _)
      dsimp only at l u
      split_ifs at l u <;> omega
    subst s
    have ij : i = j := by
      rcases lt_trichotomy i j with lt | eq | gt
      · exact False.elim ((not_lt.mpr (Fin.le_def.mp
          (b.a_mono (show i.succ ≤ j.castSucc from lt)))) (lj.trans ui))
      · exact eq
      · exact False.elim ((not_lt.mpr (Fin.le_def.mp
          (b.a_mono (show j.succ ≤ i.castSucc from gt)))) (li.trans uj))
    subst j
    have ed : d = e := by
      have k : d.k = e.k := Fin.ext (kd.trans ke.symm)
      cases d
      cases e
      cases k
      rfl
    subst e
    rfl

def productPosition (c : Coarsens a b) (h : c.IsProd) : ProductPosition c h :=
  Classical.choice (by
    obtain ⟨i, fi, left, right, d, kd, qd⟩ := c.product_slot h
    exact ⟨⟨i, fi, left, right, d, kd, qd⟩⟩)

def facePosition (c : Coarsens a b) (h : c.IsFace) : FacePosition c h :=
  Classical.choice (by
    obtain ⟨r, i, pr, br, f, l, u, other, d, kd⟩ := c.inner_face_slot h
    exact ⟨⟨r, i, pr, br, f, l, u, other, d, kd⟩⟩)

end FlowFactors.Coarsens
end ImplicitAtlas.Full.FA
end
