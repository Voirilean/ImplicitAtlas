import ImplicitAtlas.Specs.CechAugmentationLimit

/-!
# Merging the first two pieces of a finite compact cover: definitions

Pardon, arXiv:1309.2370, Proposition A.4.14 (p. 122), inductive step.  `mergedCover D` fuses the
first two pieces `K₀, K₁` of `D` into `K₀ ∪ K₁`; `mergeFun n` is the refinement index map.
The *level* of a simplex counts twice the number of unmerged indices (`≥ 2` in the fine cover,
`≥ 1` in the coarse cover) and adds one when the simplex meets the merged indices.  The
filtration `coarseFil`/`fineFil` consists of the cochains vanishing on all simplices of level `< k`.
-/

open CategoryTheory
noncomputable section
namespace ImplicitAtlas.PhaseOne

/-- `0, 1 ↦ 0` and `j + 2 ↦ j + 1`. -/
def mergeFun (n : ℕ) : Fin (n + 2) → Fin (n + 1) :=
  Fin.cases 0 (Fin.cases 0 Fin.succ)

variable {X : Type} [TopologicalSpace X] [CompactSpace X] [T2Space X]

/-- The cover whose first piece is `K₀ ∪ K₁` and whose piece `i + 1` is `K_{i+2}`. -/
def mergedCover {n : ℕ} (D : CompactCover X (n + 2)) : CompactCover X (n + 1) where
  piece := Fin.cases ⟨(D.piece 0).1 ∪ (D.piece 1).1, (D.piece 0).2.union (D.piece 1).2⟩
    (fun i => D.piece i.succ.succ)
  cover x := by
    obtain ⟨i, hi⟩ := D.cover x
    refine Fin.cases ?_ (fun k => ?_) i hi
    · intro h
      exact ⟨0, Or.inl h⟩
    · refine Fin.cases ?_ (fun l => ?_) k
      · intro h
        exact ⟨0, Or.inr h⟩
      · intro h
        exact ⟨l.succ, h⟩

omit [CompactSpace X] [T2Space X] in
@[simp] theorem mergedCover_piece_zero {n : ℕ} (D : CompactCover X (n + 2)) :
    ((mergedCover D).piece 0).1 = (D.piece 0).1 ∪ (D.piece 1).1 := rfl

omit [CompactSpace X] [T2Space X] in
@[simp] theorem mergedCover_piece_succ {n : ℕ} (D : CompactCover X (n + 2)) (i : Fin n) :
    (mergedCover D).piece i.succ = D.piece i.succ.succ := rfl

@[simp] theorem mergeFun_zero (n : ℕ) : mergeFun n 0 = 0 := rfl
@[simp] theorem mergeFun_one (n : ℕ) : mergeFun n 1 = 0 := rfl
@[simp] theorem mergeFun_succ_succ (n : ℕ) (i : Fin n) : mergeFun n i.succ.succ = i.succ := rfl

omit [CompactSpace X] [T2Space X] in
theorem mergedCover_refines {n : ℕ} (D : CompactCover X (n + 2)) :
    (mergedCover D).Refines D (mergeFun n) := by
  intro j
  refine Fin.cases ?_ (fun k => ?_) j
  · intro x hx
    exact Or.inl hx
  · refine Fin.cases ?_ (fun l => ?_) k
    · intro x hx
      exact Or.inr hx
    · intro x hx
      exact hx

/-- Level of a coarse simplex: twice the number of indices `≥ 1`, plus one if it contains `0`. -/
def coarseLevel {n : ℕ} (S : Finset (Fin (n + 1))) : ℕ :=
  2 * (S.filter (fun j => 1 ≤ j.val)).card + (if (0 : Fin (n + 1)) ∈ S then 1 else 0)

/-- Level of a fine simplex: twice the number of indices `≥ 2`, plus one if it contains `0` or `1`. -/
def fineLevel {n : ℕ} (T : Finset (Fin (n + 2))) : ℕ :=
  2 * (T.filter (fun j => 2 ≤ j.val)).card + (if ∃ j ∈ T, j.val < 2 then 1 else 0)

/-- Cochains of `Tot Č(mergedCover D; F)` vanishing on all simplices of level `< k`. -/
def coarseFil (F : KPresheaf X) {n : ℕ} (D : CompactCover X (n + 2)) (k : ℕ) (q : ℤ) :
    Submodule ℚ ((cechTotal (mergedCover D) F).X q) where
  carrier := {z | ∀ (p : ℕ) (S : {S : Finset (Fin (n + 1)) // S.card = p + 1}),
    coarseLevel S.1 < k → (z : CechGraded (mergedCover D) F q) p S = 0}
  add_mem' := by
    intro a b ha hb p S hS
    have h1 := ha p S hS
    have h2 := hb p S hS
    show (a : CechGraded (mergedCover D) F q) p S + (b : CechGraded (mergedCover D) F q) p S = 0
    rw [h1, h2, add_zero]
  zero_mem' := fun p S _ => rfl
  smul_mem' := by
    intro c a ha p S hS
    have h1 := ha p S hS
    show c • (a : CechGraded (mergedCover D) F q) p S = 0
    rw [h1, smul_zero]

/-- Cochains of `Tot Č(D; F)` vanishing on all simplices of level `< k`. -/
def fineFil (F : KPresheaf X) {n : ℕ} (D : CompactCover X (n + 2)) (k : ℕ) (q : ℤ) :
    Submodule ℚ ((cechTotal D F).X q) where
  carrier := {z | ∀ (p : ℕ) (T : {T : Finset (Fin (n + 2)) // T.card = p + 1}),
    fineLevel T.1 < k → (z : CechGraded D F q) p T = 0}
  add_mem' := by
    intro a b ha hb p S hS
    have h1 := ha p S hS
    have h2 := hb p S hS
    show (a : CechGraded D F q) p S + (b : CechGraded D F q) p S = 0
    rw [h1, h2, add_zero]
  zero_mem' := fun p S _ => rfl
  smul_mem' := by
    intro c a ha p S hS
    have h1 := ha p S hS
    show c • (a : CechGraded D F q) p S = 0
    rw [h1, smul_zero]

theorem mem_coarseFil {F : KPresheaf X} {n : ℕ} {D : CompactCover X (n + 2)} {k : ℕ} {q : ℤ}
    {z : (cechTotal (mergedCover D) F).X q} :
    z ∈ coarseFil F D k q ↔
      ∀ (p : ℕ) (S : {S : Finset (Fin (n + 1)) // S.card = p + 1}),
        coarseLevel S.1 < k → (z : CechGraded (mergedCover D) F q) p S = 0 := Iff.rfl

theorem mem_fineFil {F : KPresheaf X} {n : ℕ} {D : CompactCover X (n + 2)} {k : ℕ} {q : ℤ}
    {z : (cechTotal D F).X q} :
    z ∈ fineFil F D k q ↔
      ∀ (p : ℕ) (T : {T : Finset (Fin (n + 2)) // T.card = p + 1}),
        fineLevel T.1 < k → (z : CechGraded D F q) p T = 0 := Iff.rfl

theorem mem_coarseFil_zero {F : KPresheaf X} {n : ℕ} {D : CompactCover X (n + 2)} {q : ℤ}
    (z : (cechTotal (mergedCover D) F).X q) : z ∈ coarseFil F D 0 q :=
  fun _ _ h => absurd h (Nat.not_lt_zero _)

theorem mem_fineFil_zero {F : KPresheaf X} {n : ℕ} {D : CompactCover X (n + 2)} {q : ℤ}
    (z : (cechTotal D F).X q) : z ∈ fineFil F D 0 q :=
  fun _ _ h => absurd h (Nat.not_lt_zero _)

/-- The graded step of the filtered cone of the refinement map, at filtration level `k`:
every cocycle `(z, x)` of the cone supported on levels `≥ k` has a primitive `(y, w)` modulo
level `≥ k + 1`.  Here `z ∈ K^{a+1}`, `x ∈ L^a` with `d z = 0`, `d x = φ z`. -/
def GradedStep (F : KPresheaf X) {n : ℕ} (D : CompactCover X (n + 2)) (k : ℕ) : Prop :=
  ∀ (a : ℤ) (z : (cechTotal (mergedCover D) F).X (a + 1)) (x : (cechTotal D F).X a),
    z ∈ coarseFil F D k (a + 1) → x ∈ fineFil F D k a →
    (cechTotal (mergedCover D) F).d (a + 1) (a + 1 + 1) z = 0 →
    (cechTotal D F).d a (a + 1) x =
      (cechRefine (mergedCover D) D (mergeFun n) (mergedCover_refines D) F).f (a + 1) z →
    ∃ (y : (cechTotal (mergedCover D) F).X a) (w : (cechTotal D F).X (a - 1)),
      (cechTotal (mergedCover D) F).d a (a + 1) y - z ∈ coarseFil F D (k + 1) (a + 1) ∧
      (cechRefine (mergedCover D) D (mergeFun n) (mergedCover_refines D) F).f a y +
        (cechTotal D F).d (a - 1) a w - x ∈ fineFil F D (k + 1) a

end ImplicitAtlas.PhaseOne
end
