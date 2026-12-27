/-
XT3_FLOER_AUG_BDRY_ALG: witnesses for `BoolStrata`.

* a single point is a Boolean stratum poset (one boundary stratum of codimension one);
* the poset of a single corner (two boundary faces meeting in one stratum of codimension two)
  is one, with opposite incidence signs on the two faces;
* a two element chain is not: no Boolean lattice without its top has two elements.
-/
import ImplicitAtlas.Impl.Full.FA.AugBoundaryAlgebra.Defs

open scoped Classical

namespace ImplicitAtlas.Impl.Full.FA.AugBoundaryAlgebra.Witness

open ImplicitAtlas.Full.FA.AugmentedCoherence.AugBoundaryClass

/-- Build the Boolean condition at `a` once the rank of `a` has been computed. -/
theorem boolean_of_rank {S : Type} [PartialOrder S] (rank : S → ℕ) (a : S) (k : ℕ)
    (hk : rank a = k) (e : Set.Ici a ≃o {T : Finset (Fin (k + 1)) // T ≠ Finset.univ})
    (h : ∀ c : Set.Ici a, rank c.1 + (e c).1.card = k) :
    ∃ e : Set.Ici a ≃o {T : Finset (Fin (rank a + 1)) // T ≠ Finset.univ},
      ∀ c : Set.Ici a, rank c.1 + (e c).1.card = rank a := by
  subst hk
  exact ⟨e, h⟩

/-- One point: a single boundary stratum of codimension one. -/
noncomputable def unitStrata : BoolStrata Unit where
  rank _ := 0
  boolean a :=
    boolean_of_rank (fun _ => 0) a 0 rfl
      { toFun := fun _ => ⟨∅, by decide⟩
        invFun := fun _ => ⟨a, Set.mem_Ici.mpr le_rfl⟩
        left_inv := fun _ => Subtype.ext (Subsingleton.elim _ _)
        right_inv := fun T => Subtype.ext (by
          have key : ∀ T : Finset (Fin 1), T ≠ Finset.univ → ∅ = T := by decide
          exact key T.1 T.2)
        map_rel_iff' := fun {x y} =>
          iff_of_true le_rfl (le_of_eq (Subtype.ext (Subsingleton.elim x.1 y.1))) }
      (fun _ => rfl)
  ε _ _ := 1
  εTop _ := 1
  diamond a b h _ :=
    absurd h (by
      rw [Subsingleton.elim b a]
      exact lt_irrefl a)
  diamondTop _ h := (Nat.zero_ne_one h).elim

/-- The boundary strata near a single corner: the corner `∅` and the two faces `{0}`, `{1}`. -/
abbrev Corner := {T : Finset (Fin 2) // T ≠ Finset.univ}

def bottom : Corner := ⟨∅, by decide⟩
def face0 : Corner := ⟨{0}, by decide⟩
def face1 : Corner := ⟨{1}, by decide⟩

noncomputable def cornerStrata : BoolStrata Corner where
  rank a := 1 - a.1.card
  boolean a := by
    have hcard : ∀ c : Corner, c.1.card ≤ 1 := by decide
    have hcases : ∀ a : Corner, a.1 = ∅ ∨ (a.1.card = 1 ∧ ∀ c : Corner, a.1 ⊆ c.1 → c = a) := by
      decide
    rcases hcases a with h | ⟨h, hmax⟩
    · refine boolean_of_rank (fun a : Corner => 1 - a.1.card) a 1 (by simp [h])
        { toFun := fun x => x.1
          invFun := fun y => ⟨y, show a.1 ⊆ y.1 by
            rw [h]
            exact Finset.empty_subset _⟩
          left_inv := fun _ => rfl
          right_inv := fun _ => rfl
          map_rel_iff' := Iff.rfl } (fun c => ?_)
      change 1 - c.1.1.card + c.1.1.card = 1
      have := hcard c.1
      omega
    · have heq : ∀ x : Set.Ici a, x.1 = a := fun x => hmax x.1 x.2
      refine boolean_of_rank (fun a : Corner => 1 - a.1.card) a 0 (by simp [h])
        { toFun := fun _ => ⟨∅, by decide⟩
          invFun := fun _ => ⟨a, Set.mem_Ici.mpr le_rfl⟩
          left_inv := fun x => Subtype.ext (heq x).symm
          right_inv := fun T => Subtype.ext (by
            have key : ∀ T : Finset (Fin 1), T ≠ Finset.univ → ∅ = T := by decide
            exact key T.1 T.2)
          map_rel_iff' := fun {x y} =>
            iff_of_true le_rfl (le_of_eq (Subtype.ext ((heq x).trans (heq y).symm))) }
        (fun c => ?_)
      change 1 - c.1.1.card + 0 = 0
      rw [heq c, h]
  ε _ m := if (1 : Fin 2) ∈ m.1 then -1 else 1
  εTop _ := 1
  diamond a b _ hr := by
    change 1 - a.1.card = 1 - b.1.card + 2 at hr
    exact absurd hr (by omega)
  diamondTop a hr := by
    have ha : a = bottom := by
      have key : ∀ a : Corner, 1 - a.1.card = 1 → a = bottom := by decide
      exact key a hr
    subst ha
    have huniv : (Finset.univ : Finset Corner) = {bottom, face0, face1} := by decide
    have h00 : ¬ bottom < bottom := lt_irrefl _
    have h0 : bottom < face0 := by
      refine lt_of_le_of_ne (show (∅ : Finset (Fin 2)) ⊆ {0} from Finset.empty_subset _) ?_
      decide
    have h1 : bottom < face1 := by
      refine lt_of_le_of_ne (show (∅ : Finset (Fin 2)) ⊆ {1} from Finset.empty_subset _) ?_
      decide
    rw [huniv, Finset.sum_insert (by decide), Finset.sum_insert (by decide),
      Finset.sum_singleton, if_neg h00, if_pos h0, if_pos h1]
    rfl

/-- No `BoolStrata` structure exists on a two element chain. -/
theorem fin_two_empty : ¬ Nonempty (BoolStrata (Fin 2)) := by
  rintro ⟨B⟩
  obtain ⟨e, -⟩ := B.boolean 0
  have h := Fintype.card_congr e.toEquiv
  have h2 : Fintype.card (Set.Ici (0 : Fin 2)) = 2 := by
    rw [Fintype.card_eq_nat_card]
    have : Set.Ici (0 : Fin 2) = Set.univ := Set.eq_univ_of_forall fun x => Fin.zero_le x
    rw [this, Nat.card_congr (Equiv.Set.univ _), Nat.card_eq_fintype_card, Fintype.card_fin]
  rw [h2, Fintype.card_subtype_compl, Fintype.card_subtype_eq, Fintype.card_finset,
    Fintype.card_fin, pow_succ] at h
  omega

theorem proved :
    Nonempty (BoolStrata Unit) ∧
      Nonempty (BoolStrata {T : Finset (Fin 2) // T ≠ Finset.univ}) ∧
      ¬ Nonempty (BoolStrata (Fin 2)) :=
  ⟨⟨unitStrata⟩, ⟨cornerStrata⟩, fin_two_empty⟩

end ImplicitAtlas.Impl.Full.FA.AugBoundaryAlgebra.Witness
