import ImplicitAtlas.Specs.Full.EQ.FlowLocalization

/-!
# Pardon Theorem 8.7.13: Degenerate System Conditions on `E₀`

Transfers `FA.DegenerateSystemConditions` from an `S¹`-equivariant flow category diagram `E`
to any closed restriction `E₀` witnessed by `i : ClosedFlowInclusion B E₀`, with
`reg₀ = fun _ => Set.univ` and `orient₀ = fun _ _ => 1`.
-/

noncomputable section

open scoped Classical
open ImplicitAtlas.Full ImplicitAtlas.Full.EQ

namespace ImplicitAtlas.Full.EQ.CircleDegenerateRestrict

private lemma circle_not_finite_univ : ¬ (Set.univ : Set Circle).Finite := by
  intro hfin
  haveI : Finite Circle := Set.finite_univ_iff.mp hfin
  let f : ℕ → Circle := fun n =>
    let t : ℝ := 1 / ((n : ℝ) + 1)
    ⟨⟨t, Real.sqrt (1 - t ^ 2)⟩, mem_sphere_zero_iff_norm.mpr (by
      have ht0 : 0 ≤ t := by positivity
      have ht1 : t ≤ 1 := div_le_one_of_le₀ (by linarith) (by positivity)
      have hsub : 0 ≤ 1 - t ^ 2 := by nlinarith
      have hsq : ‖(⟨t, Real.sqrt (1 - t ^ 2)⟩ : ℂ)‖ ^ 2 = 1 := by
        rw [← Complex.normSq_eq_norm_sq, Complex.normSq_mk, Real.mul_self_sqrt hsub]
        ring
      nlinarith [norm_nonneg (⟨t, Real.sqrt (1 - t ^ 2)⟩ : ℂ)])⟩
  have hinj : Function.Injective f := by
    intro m n hmn
    have hre : (f m : ℂ).re = (f n : ℂ).re := congrArg (fun z : Circle => (z : ℂ).re) hmn
    simp only [f] at hre
    have h1 : ((m : ℝ) + 1)⁻¹ = ((n : ℝ) + 1)⁻¹ := by simpa [one_div] using hre
    have h2 : (m : ℝ) + 1 = (n : ℝ) + 1 := inv_injective h1
    exact Nat.cast_injective (add_right_cancel h2)
  haveI : Finite ℕ := Finite.of_injective f hinj
  exact not_finite ℕ

private lemma degenerateFlowSpace_eq_obj
    {Z : FA.SimpBase.{0}} {P : FA.Generators.{0, 0} Z.toSemiBase} {H : Type} [Group H]
    (E : FA.EquivariantFlowCategoryDiagram Z.toSemiBase P H)
    (v : Z.cell 0) (n : ℕ) (p q : P.gen v)
    (h : 0 < n ∨ P.action v p < P.action v q) :
    FA.degenerateFlowSpace E (FA.degenerateSimplex Z v)
      (FA.degenerateSimplex_vertex Z v) (FA.degenerateSimplex_lastVertex Z v) n p q =
    ↥(E.X.obj (degenerateTriple v n p q h)) := by
  unfold FA.degenerateFlowSpace FA.FModule.space
  have hadm : 0 < n ∨
      P.action (Z.toSemiBase.vertex (FA.degenerateSimplex Z v n))
        (cast (congrArg P.gen (FA.degenerateSimplex_vertex Z v n).symm) p) <
      P.action (Z.toSemiBase.lastVertex (FA.degenerateSimplex Z v n))
        (cast (congrArg P.gen (FA.degenerateSimplex_lastVertex Z v n).symm) q) := by
    rcases h with hn | hact
    · exact Or.inl hn
    · exact Or.inr (by
        simpa only [FA.action_cast P (FA.degenerateSimplex_vertex Z v n).symm,
          FA.action_cast P (FA.degenerateSimplex_lastVertex Z v n).symm] using hact)
  rw [dif_pos hadm]
  rfl

private lemma degenerateFlowSpace_eq_empty
    {Z : FA.SimpBase.{0}} {P : FA.Generators.{0, 0} Z.toSemiBase} {H : Type} [Group H]
    (E : FA.EquivariantFlowCategoryDiagram Z.toSemiBase P H)
    (v : Z.cell 0) (n : ℕ) (p q : P.gen v)
    (h : ¬ (0 < n ∨ P.action v p < P.action v q)) :
    FA.degenerateFlowSpace E (FA.degenerateSimplex Z v)
      (FA.degenerateSimplex_vertex Z v) (FA.degenerateSimplex_lastVertex Z v) n p q =
    Empty := by
  unfold FA.degenerateFlowSpace FA.FModule.space
  have hnot : ¬ (0 < n ∨
      P.action (Z.toSemiBase.vertex (FA.degenerateSimplex Z v n))
        (cast (congrArg P.gen (FA.degenerateSimplex_vertex Z v n).symm) p) <
      P.action (Z.toSemiBase.lastVertex (FA.degenerateSimplex Z v n))
        (cast (congrArg P.gen (FA.degenerateSimplex_lastVertex Z v n).symm) q)) := by
    intro hadm
    apply h
    rcases hadm with hn | hact
    · exact Or.inl hn
    · exact Or.inr (by
        simpa only [FA.action_cast P (FA.degenerateSimplex_vertex Z v n).symm,
          FA.action_cast P (FA.degenerateSimplex_lastVertex Z v n).symm] using hact)
  rw [dif_neg hnot]

/-- Pardon Theorem 8.7.13: if `E` satisfies `DegenerateSystemConditions` at vertex `v`,
then any closed restriction `E0` with `i : ClosedFlowInclusion B E0` satisfies
`DegenerateSystemConditions` at `v` with `reg = univ` and `orient = 1`. -/
theorem proved
    (Z : FA.SimpBase.{0}) (P : FA.Generators.{0, 0} Z.toSemiBase) (H : Type) [Group H]
    (E : FA.EquivariantFlowCategoryDiagram Z.toSemiBase P H) (A : FA.EquivariantCornerAtlas E)
    (C : CircleFlowStructure E A) (B : ClosedFlowPartition C)
    (E0 : FA.EquivariantFlowCategoryDiagram Z.toSemiBase P H) (i : ClosedFlowInclusion B E0)
    (R : Type) [CommRing R] (v : Z.cell 0)
    (reg : ∀ p : P.gen v,
      Set (FA.degenerateFlowSpace E (FA.degenerateSimplex Z v)
        (FA.degenerateSimplex_vertex Z v) (FA.degenerateSimplex_lastVertex Z v) 1 p p))
    (orient : ∀ p : P.gen v,
      FA.degenerateFlowSpace E (FA.degenerateSimplex Z v)
        (FA.degenerateSimplex_vertex Z v) (FA.degenerateSimplex_lastVertex Z v) 1 p p → R)
    (hdeg : FA.DegenerateSystemConditions E (FA.degenerateSimplex Z v)
      (FA.degenerateSimplex_vertex Z v) (FA.degenerateSimplex_lastVertex Z v) R reg orient) :
    FA.DegenerateSystemConditions E0 (FA.degenerateSimplex Z v)
      (FA.degenerateSimplex_vertex Z v) (FA.degenerateSimplex_lastVertex Z v) R
      (fun _ => Set.univ) (fun _ _ => 1) := by
  constructor
  · intro p
    have h1 : (0 : ℕ) < 1 ∨ P.action v p < P.action v p := Or.inl Nat.one_pos
    let t := degenerateTriple v 1 p p h1
    have hEqE := degenerateFlowSpace_eq_obj E v 1 p p h1
    have hEqE0 := degenerateFlowSpace_eq_obj E0 v 1 p p h1
    obtain ⟨hneE, hsubE, -, -⟩ := hdeg.1 p
    have hneObj : Nonempty ↥(E.X.obj t) := hEqE ▸ hneE
    haveI hsubObj : Subsingleton ↥(E.X.obj t) := hEqE ▸ hsubE
    obtain ⟨x₀⟩ := hneObj
    have hstab : ((C.rotation t).stabilizer x₀ : Set Circle) = Set.univ := by
      ext r
      simp only [Set.mem_univ, iff_true]
      exact Subsingleton.elim _ _
    have hx₀_zero : x₀ ∈ (B.pieces t).pieceZero := by
      change (B.pieces t).side x₀ = false
      cases hside : (B.pieces t).side x₀ with
      | false => rfl
      | true =>
        exfalso
        have hfin := B.almostFree t x₀ hside
        rw [hstab] at hfin
        exact circle_not_finite_univ hfin
    have hneObj0 : Nonempty ↥(E0.X.obj t) := ⟨(i.incl t).symm ⟨x₀, hx₀_zero⟩⟩
    have hsubObj0 : Subsingleton ↥(E0.X.obj t) :=
      (i.incl t).injective.subsingleton
    refine ⟨hEqE0.symm ▸ hneObj0, hEqE0.symm ▸ hsubObj0, rfl, fun _ => rfl⟩
  · intro p q hpq hempty0 n
    by_cases hn : 0 < n ∨ P.action v p < P.action v q
    · rw [degenerateFlowSpace_eq_obj E0 v n p q hn]
      refine ⟨fun y => ?_⟩
      have h0 : ∀ (h : 0 < 0 ∨ P.action v p < P.action v q)
          (x : ↥(E.X.obj (degenerateTriple v 0 p q h))),
          x ∈ (B.pieces (degenerateTriple v 0 p q h)).pieceOne := by
        intro h x
        change (B.pieces (degenerateTriple v 0 p q h)).side x = true
        cases hside : (B.pieces (degenerateTriple v 0 p q h)).side x with
        | true => rfl
        | false =>
          exfalso
          have hx0 : x ∈ (B.pieces (degenerateTriple v 0 p q h)).pieceZero := hside
          have hy0 : ↥(E0.X.obj (degenerateTriple v 0 p q h)) :=
            (i.incl (degenerateTriple v 0 p q h)).symm ⟨x, hx0⟩
          have hEq0 := degenerateFlowSpace_eq_obj E0 v 0 p q h
          exact hempty0.false (hEq0.symm ▸ hy0)
      have h1 : (i.incl (degenerateTriple v n p q hn) y).1 ∈
          (B.pieces (degenerateTriple v n p q hn)).pieceOne :=
        B.degenerate_pieceOne v hpq h0 n hn (i.incl (degenerateTriple v n p q hn) y).1
      have h0' : (i.incl (degenerateTriple v n p q hn) y).1 ∈
          (B.pieces (degenerateTriple v n p q hn)).pieceZero :=
        (i.incl (degenerateTriple v n p q hn) y).2
      exact Set.disjoint_left.mp (B.pieces (degenerateTriple v n p q hn)).pieceZero_disjoint_pieceOne
        h0' h1
    · rw [degenerateFlowSpace_eq_empty E0 v n p q hn]
      exact inferInstance

end ImplicitAtlas.Full.EQ.CircleDegenerateRestrict
