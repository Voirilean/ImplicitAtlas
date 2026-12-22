import ImplicitAtlas.Specs.HomotopyDiagram

/-!
# The horizontal differential of the homotopy colimit

Pardon, arXiv:1309.2370, Definition A.7.2, equation (A.7.1) (p. 128): the homotopy colimit of a
homotopy diagram `A_{s,t}` over a finite poset is built from the sums over chains
`s₀ ≺ ⋯ ≺ s_p` of the complexes `A_{s₀,s_p}`, with the alternating "deleting one entry"
boundary between consecutive columns.  Strictly increasing chains are used (non-degenerate
simplices of the nerve; footnote 45), as in `HomotopyDiagram` (card D21, `BarFlag`).

## What is defined

Fix an internal degree `q : ℤ` of the complexes `A_{s,t}`.

* `BarColumn F p q`: the direct sum `⨁ σ : BarFlag S p, (A_{σ 0, σ p})_q` over the strict chains
  of length `p + 1` (the `p`-th column, internal degree `q`).
* `barIn F p q σ`: the inclusion of the summand of `σ`.
* `barHorizontal F p q : BarColumn F (p+1) q →ₗ[ℚ] BarColumn F p q`: on the summand of a chain `σ`
  it is `∑ i, (-1)^i • (inclusion of the face `σ ∖ σ_i`) ∘ (structure map of the contracted
  interval)`.  The signs are `(-1)^i`, counting the deleted position from zero.

The total cohomological degree of the column `p` at internal degree `q` is `q - p`; the totalisation
and the internal differentials are not part of this card.

## What is proved

* `barHorizontal_in`: the defining formula on a summand;
* `barHorizontal_sq`: two consecutive horizontal differentials compose to zero.  The proof pairs the
  terms of the double deletion `(i, j)`, deleting first `σ_i` and then the `j`-th remaining entry:
  for `j < i` the same pair of entries is deleted by `(j, i - 1)`, the two embeddings agree
  (`barFace_barFace_of_lt`), the two structure maps of the contracted interval agree (functoriality
  `HomDiagram.map_comp`; `barIn_map_congr` takes care of the equality of the flags) and the signs are
  opposite.

## What is not asserted

The internal differentials of the complexes, the sign twists making the total complex of the
homotopy colimit a complex, and the quasi-isomorphism statements (Lemma A.7.3) belong to later
cards.
-/

open CategoryTheory

noncomputable section
namespace ImplicitAtlas

open scoped Classical DirectSum

variable {S : Type} [PartialOrder S] [Fintype S]
variable (F : HomDiagram S) (p : ℕ) (q : ℤ)

/-- The `p`-th column of the homotopy colimit at internal degree `q`: the direct sum over strict
chains `s₀ < ⋯ < s_p` of the degree-`q` part of `A_{s₀, s_p}`. -/
abbrev BarColumn : Type := ⨁ σ : BarFlag S p, ↥((barTerm F σ).X q)

/-- The inclusion of the summand of the chain `σ`. -/
def barIn (σ : BarFlag S p) : ↥((barTerm F σ).X q) →ₗ[ℚ] BarColumn F p q :=
  DirectSum.lof ℚ (BarFlag S p) (fun τ => ↥((barTerm F τ).X q)) σ

/-- The horizontal differential from column `p + 1` to column `p`: the alternating sum, with sign
`(-1)^i` for the deleted position `i` counted from zero, of the face maps. -/
def barHorizontal : BarColumn F (p + 1) q →ₗ[ℚ] BarColumn F p q :=
  DirectSum.toModule ℚ (BarFlag S (p + 1)) (BarColumn F p q) fun σ =>
    ∑ i : Fin (p + 2), ((-1 : ℚ) ^ i.val) •
      (barIn F p q (barFace σ i)).comp ((barFaceMap F σ i).f q).hom

/-- The differential on a summand. -/
theorem barHorizontal_in (σ : BarFlag S (p + 1)) (x : (barTerm F σ).X q) :
    barHorizontal F p q (barIn F (p + 1) q σ x) =
      ∑ i : Fin (p + 2), ((-1 : ℚ) ^ i.val) •
        barIn F p q (barFace σ i) ((barFaceMap F σ i).f q x) := by
  simp only [barHorizontal, barIn, DirectSum.toModule_lof, LinearMap.coeFn_sum,
    Finset.sum_apply, LinearMap.smul_apply, LinearMap.comp_apply]

/-! ### Simplicial identity for two deletions -/

omit [Fintype S] in
theorem val_succAbove' {n : ℕ} (a : Fin (n + 1)) (k : Fin n) :
    (a.succAbove k).val = if k.val < a.val then k.val else k.val + 1 := by
  unfold Fin.succAbove
  split_ifs with h h2 h2
  · rfl
  · exact absurd (Fin.lt_def.mp h) h2
  · exact absurd (Fin.lt_def.mpr h2) h
  · rfl

omit [Fintype S] in
theorem fin_succAbove_succAbove_of_lt {n : ℕ} (i : Fin (n + 2)) (j : Fin (n + 1))
    (i' : Fin (n + 2)) (j' : Fin (n + 1)) (k : Fin n) (hj : j.val < i.val)
    (hi' : i'.val = j.val) (hj' : j'.val + 1 = i.val) :
    i.succAbove (j.succAbove k) = i'.succAbove (j'.succAbove k) := by
  apply Fin.ext
  rw [val_succAbove', val_succAbove', val_succAbove', val_succAbove']
  split_ifs <;> omega

omit [Fintype S] in
/-- Deleting `σ_i` and then the `j`-th remaining entry, for `j < i`, deletes the same two entries
as deleting `σ_j` and then the `(i-1)`-st remaining entry. -/
theorem barFace_barFace_of_lt (σ : BarFlag S (p + 2)) (i : Fin (p + 3)) (j : Fin (p + 2))
    (i' : Fin (p + 3)) (j' : Fin (p + 2)) (hj : j.val < i.val) (hi' : i'.val = j.val)
    (hj' : j'.val + 1 = i.val) :
    barFace (barFace σ i) j = barFace (barFace σ i') j' := by
  refine DFunLike.ext _ _ fun k => ?_
  show σ (i.succAbove (j.succAbove k)) = σ (i'.succAbove (j'.succAbove k))
  rw [fin_succAbove_succAbove_of_lt i j i' j' k hj hi' hj']

/-! ### Equal flags give equal terms -/

/-- Two flags that are equal contribute the same term, whichever proofs are used for the
contracted interval. -/
theorem barIn_map_congr {τ τ' : BarFlag S p} (hτ : τ = τ') {a b : S} (h0 : a ≤ b)
    (l : a ≤ τ 0) (r : τ (Fin.last p) ≤ b) (l' : a ≤ τ' 0) (r' : τ' (Fin.last p) ≤ b)
    (x : (F.obj a b h0).X q) :
    barIn F p q τ ((F.map h0 (τ.monotone (Fin.zero_le _)) l r).f q x) =
      barIn F p q τ' ((F.map h0 (τ'.monotone (Fin.zero_le _)) l' r').f q x) := by
  subst hτ
  rfl

/-- The term of the double deletion `σ ↦ σ ∖ σ_i ↦ (σ ∖ σ_i) ∖ (σ ∖ σ_i)_j`. -/
def barDoubleFace (σ : BarFlag S (p + 2)) (y : (barTerm F σ).X q) (i : Fin (p + 3))
    (j : Fin (p + 2)) : BarColumn F p q :=
  barIn F p q (barFace (barFace σ i) j)
    ((barFaceMap F (barFace σ i) j).f q ((barFaceMap F σ i).f q y))

/-- The composite of the two face maps is the structure map of the doubly contracted interval. -/
theorem barDoubleFace_eq (σ : BarFlag S (p + 2)) (y : (barTerm F σ).X q) (i : Fin (p + 3))
    (j : Fin (p + 2)) :
    barDoubleFace F p q σ y i j =
      barIn F p q (barFace (barFace σ i) j)
        ((F.map (σ.monotone (Fin.zero_le (Fin.last (p + 2))))
          ((barFace (barFace σ i) j).monotone (Fin.zero_le (Fin.last p)))
          (σ.monotone (Fin.zero_le (i.succAbove (j.succAbove 0))))
          (σ.monotone (Fin.le_last (i.succAbove (j.succAbove (Fin.last p)))))).f q y) := by
  have h := F.map_comp (σ.monotone (Fin.zero_le (Fin.last (p + 2))))
    ((barFace σ i).monotone (Fin.zero_le (Fin.last (p + 1))))
    ((barFace (barFace σ i) j).monotone (Fin.zero_le (Fin.last p)))
    (σ.monotone (Fin.zero_le (i.succAbove 0)))
    (σ.monotone (Fin.le_last (i.succAbove (Fin.last (p + 1)))))
    ((barFace σ i).monotone (Fin.zero_le (j.succAbove 0)))
    ((barFace σ i).monotone (Fin.le_last (j.succAbove (Fin.last p))))
  exact congrArg (fun m : barTerm F σ ⟶ barTerm F (barFace (barFace σ i) j) =>
    barIn F p q (barFace (barFace σ i) j) (m.f q y)) h

/-- The two deletions `(i, j)` and `(i', j')` with `j < i`, `i' = j` and `j' = i - 1` give the same
term. -/
theorem barDoubleFace_pair (σ : BarFlag S (p + 2)) (y : (barTerm F σ).X q) (i : Fin (p + 3))
    (j : Fin (p + 2)) (i' : Fin (p + 3)) (j' : Fin (p + 2)) (hj : j.val < i.val)
    (hi' : i'.val = j.val) (hj' : j'.val + 1 = i.val) :
    barDoubleFace F p q σ y i j = barDoubleFace F p q σ y i' j' := by
  rw [barDoubleFace_eq, barDoubleFace_eq]
  exact barIn_map_congr F p q (barFace_barFace_of_lt p σ i j i' j' hj hi' hj') _ _ _ _ _ y

/-! ### The square vanishes -/

/-- The signed terms of the pair `(i, j)`, `(j, i - 1)` cancel. -/
theorem barDoubleFace_cancel (σ : BarFlag S (p + 2)) (y : (barTerm F σ).X q) (i : Fin (p + 3))
    (j : Fin (p + 2)) (i' : Fin (p + 3)) (j' : Fin (p + 2)) (hj : j.val < i.val)
    (hi' : i'.val = j.val) (hj' : j'.val + 1 = i.val) :
    (((-1 : ℚ) ^ i.val) * ((-1 : ℚ) ^ j.val)) • barDoubleFace F p q σ y i j +
      (((-1 : ℚ) ^ i'.val) * ((-1 : ℚ) ^ j'.val)) • barDoubleFace F p q σ y i' j' = 0 := by
  rw [← barDoubleFace_pair F p q σ y i j i' j' hj hi' hj', ← add_smul]
  have h1 : i.val = j'.val + 1 := by omega
  have h2 : (-1 : ℚ) ^ i.val * (-1) ^ j.val + (-1) ^ i'.val * (-1) ^ j'.val = 0 := by
    rw [h1, hi']
    ring
  rw [h2, zero_smul]

/-- The involution on pairs of deleted positions `(i, j)` (delete `σ_i`, then the `j`-th remaining
entry): `(i, j) ↦ (j, i - 1)` if `j < i`, and `(i, j) ↦ (j + 1, i)` otherwise. -/
def barPairInv (a : Fin (p + 3) × Fin (p + 2)) : Fin (p + 3) × Fin (p + 2) :=
  if h : a.2.val < a.1.val then
    (⟨a.2.val, by have := a.1.isLt; have := a.2.isLt; omega⟩,
      ⟨a.1.val - 1, by have := a.1.isLt; omega⟩)
  else
    (⟨a.2.val + 1, by have := a.2.isLt; omega⟩, ⟨a.1.val, by have := a.2.isLt; omega⟩)

omit [Fintype S] in
theorem barPairInv_fst_of_lt {a : Fin (p + 3) × Fin (p + 2)} (h : a.2.val < a.1.val) :
    (barPairInv p a).1.val = a.2.val := by
  simp [barPairInv, h]

omit [Fintype S] in
theorem barPairInv_snd_of_lt {a : Fin (p + 3) × Fin (p + 2)} (h : a.2.val < a.1.val) :
    (barPairInv p a).2.val = a.1.val - 1 := by
  simp [barPairInv, h]

omit [Fintype S] in
theorem barPairInv_fst_of_ge {a : Fin (p + 3) × Fin (p + 2)} (h : ¬ a.2.val < a.1.val) :
    (barPairInv p a).1.val = a.2.val + 1 := by
  simp [barPairInv, h]

omit [Fintype S] in
theorem barPairInv_snd_of_ge {a : Fin (p + 3) × Fin (p + 2)} (h : ¬ a.2.val < a.1.val) :
    (barPairInv p a).2.val = a.1.val := by
  simp [barPairInv, h]

omit [Fintype S] in
theorem barPairInv_barPairInv (a : Fin (p + 3) × Fin (p + 2)) :
    barPairInv p (barPairInv p a) = a := by
  by_cases hij : a.2.val < a.1.val
  · have e1 := barPairInv_fst_of_lt p hij
    have e2 := barPairInv_snd_of_lt p hij
    have hij' : ¬ (barPairInv p a).2.val < (barPairInv p a).1.val := by omega
    have f1 := barPairInv_fst_of_ge p hij'
    have f2 := barPairInv_snd_of_ge p hij'
    exact Prod.ext (Fin.ext (by omega)) (Fin.ext (by omega))
  · have e1 := barPairInv_fst_of_ge p hij
    have e2 := barPairInv_snd_of_ge p hij
    have hij' : (barPairInv p a).2.val < (barPairInv p a).1.val := by omega
    have f1 := barPairInv_fst_of_lt p hij'
    have f2 := barPairInv_snd_of_lt p hij'
    exact Prod.ext (Fin.ext (by omega)) (Fin.ext (by omega))

omit [Fintype S] in
theorem barPairInv_ne (a : Fin (p + 3) × Fin (p + 2)) : barPairInv p a ≠ a := by
  intro h
  by_cases hij : a.2.val < a.1.val
  · have e1 := barPairInv_fst_of_lt p hij
    have := congrArg (fun b : Fin (p + 3) × Fin (p + 2) => b.1.val) h
    simp only at this
    omega
  · have e1 := barPairInv_fst_of_ge p hij
    have := congrArg (fun b : Fin (p + 3) × Fin (p + 2) => b.1.val) h
    simp only at this
    omega

/-- The double sum over all pairs of deleted positions vanishes. -/
theorem barDoubleFace_sum_zero (σ : BarFlag S (p + 2)) (y : (barTerm F σ).X q) :
    ∑ a : Fin (p + 3) × Fin (p + 2),
      (((-1 : ℚ) ^ a.1.val) * ((-1 : ℚ) ^ a.2.val)) • barDoubleFace F p q σ y a.1 a.2 = 0 := by
  refine Finset.sum_involution (fun a _ => barPairInv p a) ?_ ?_ ?_ ?_
  · rintro ⟨i, j⟩ _
    by_cases hij : j.val < i.val
    · have e1 := barPairInv_fst_of_lt p (a := (i, j)) hij
      have e2 := barPairInv_snd_of_lt p (a := (i, j)) hij
      exact barDoubleFace_cancel F p q σ y i j (barPairInv p (i, j)).1 (barPairInv p (i, j)).2
        hij e1 (by simp only at e2; omega)
    · have e1 := barPairInv_fst_of_ge p (a := (i, j)) hij
      have e2 := barPairInv_snd_of_ge p (a := (i, j)) hij
      rw [add_comm]
      exact barDoubleFace_cancel F p q σ y (barPairInv p (i, j)).1 (barPairInv p (i, j)).2 i j
        (by simp only at e1 e2 hij ⊢; omega) (by simp only at e2 ⊢; omega)
        (by simp only at e1 ⊢; omega)
  · intro a _ _
    exact barPairInv_ne p a
  · intro a _
    exact Finset.mem_univ _
  · intro a _
    exact barPairInv_barPairInv p a

/-- Two consecutive horizontal differentials vanish on a summand. -/
theorem barHorizontal_sq_in (σ : BarFlag S (p + 2)) (y : (barTerm F σ).X q) :
    barHorizontal F p q (barHorizontal F (p + 1) q (barIn F (p + 2) q σ y)) = 0 := by
  have h1 : barHorizontal F (p + 1) q (barIn F (p + 2) q σ y) =
      ∑ i : Fin (p + 3), ((-1 : ℚ) ^ i.val) •
        barIn F (p + 1) q (barFace σ i) ((barFaceMap F σ i).f q y) :=
    barHorizontal_in F (p + 1) q σ y
  rw [h1, map_sum]
  have h2 : ∀ i : Fin (p + 3), barHorizontal F p q (((-1 : ℚ) ^ i.val) •
        barIn F (p + 1) q (barFace σ i) ((barFaceMap F σ i).f q y)) =
      ∑ j : Fin (p + 2), (((-1 : ℚ) ^ i.val) * ((-1 : ℚ) ^ j.val)) • barDoubleFace F p q σ y i j :=
    fun i => by
      rw [map_smul, barHorizontal_in, Finset.smul_sum]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [smul_smul]
      rfl
  rw [Finset.sum_congr rfl fun i _ => h2 i]
  exact (Fintype.sum_prod_type fun a : Fin (p + 3) × Fin (p + 2) =>
    (((-1 : ℚ) ^ a.1.val) * ((-1 : ℚ) ^ a.2.val)) • barDoubleFace F p q σ y a.1 a.2).symm.trans
    (barDoubleFace_sum_zero F p q σ y)

/-- Two consecutive horizontal differentials compose to zero. -/
theorem barHorizontal_sq (x : BarColumn F (p + 2) q) :
    barHorizontal F p q (barHorizontal F (p + 1) q x) = 0 := by
  have key : (barHorizontal F p q).comp (barHorizontal F (p + 1) q) = 0 := by
    refine DirectSum.linearMap_ext ℚ fun σ => LinearMap.ext fun y => ?_
    exact barHorizontal_sq_in F p q σ y
  exact LinearMap.congr_fun key x

end ImplicitAtlas
end
