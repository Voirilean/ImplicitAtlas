/-
Expansion lemmas for `Specs/Full/AN/NodeResolution.lean` (Pardon, B.2–B.3, C.1.3, C.3):
every definition unfolds to its defining expression by `rfl`, and the elementary consequences
of the cutoff properties (B.3.1) at the two junctions of the flattening.
-/
import ImplicitAtlas.Specs.Full.AN.NodeResolution

noncomputable section
namespace ImplicitAtlas.Full.AN

/-! ### Gluing parameters and seams -/

theorem neckParameters_apply {d b : ℕ} (f : Set (Fin b)) (p : (Fin d → ℂ) × (Fin b → ℝ)) :
    (p ∈ neckParameters d b f) = ((∀ i, 0 ≤ p.2 i) ∧ ∀ i ∈ f, p.2 i = 0) := rfl

theorem bubbleSeam_apply {T : Type} [AddCommGroup T] (S s : ℝ) (θ t : T) :
    bubbleSeam S θ s t = (6 * S - s, θ - t) := rfl

theorem mainSeam_apply {T : Type} (S s : ℝ) (t : T) : mainSeam S s t = (s - 6 * S, t) := rfl

theorem bubbleSeamPoint_apply {T : Type} [AddCommGroup T] (S : ℝ) (θ : T) (q : ℝ × T) :
    bubbleSeamPoint S θ q = bubbleSeam S θ q.1 q.2 := rfl

theorem mainSeamPoint_apply {T : Type} (S : ℝ) (q : ℝ × T) :
    mainSeamPoint S q = mainSeam S q.1 q.2 := rfl

theorem bubbleSeamPoint_fst' {T : Type} [AddCommGroup T] (S : ℝ) (θ : T) (q : ℝ × T) :
    (bubbleSeamPoint S θ q).1 = 6 * S - q.1 := rfl

theorem bubbleSeamPoint_snd' {T : Type} [AddCommGroup T] (S : ℝ) (θ : T) (q : ℝ × T) :
    (bubbleSeamPoint S θ q).2 = θ - q.2 := rfl

/-- On the bubble neck the seam point of `q` is the point with the coinciding coordinate. -/
theorem bubbleSeamPoint_eq {T : Type} [AddCommGroup T] (S : ℝ) (θ : T) (s : ℝ) (t : T) :
    bubbleSeamPoint S θ (s, t) = (6 * S - s, θ - t) := rfl

theorem mainSeamPoint_eq {T : Type} (S : ℝ) (s : ℝ) (t : T) :
    mainSeamPoint S (s, t) = (s - 6 * S, t) := rfl

/-! ### The flattening profile -/

theorem flattenEnd_apply {V : Type} [AddCommGroup V] [Module ℝ V] (χ : ℝ → ℝ) (S s : ℝ) (v : V) :
    flattenEnd χ S s v = χ (S - s) • v := rfl

theorem flattenEnd_center {V : Type} [AddCommGroup V] [Module ℝ V] (χ : ℝ → ℝ) (S : ℝ) (v : V) :
    flattenEnd χ S S v = χ 0 • v := by simp [flattenEnd]

theorem flattenEnd_edge {V : Type} [AddCommGroup V] [Module ℝ V] (χ : ℝ → ℝ) (S : ℝ) (v : V) :
    flattenEnd χ S (S - 1) v = χ 1 • v := by simp only [flattenEnd, sub_sub_cancel]

/-- At the centre of the neck the flattening is the node value (B.3.2): `χ (S - s) = 0`
for `S ≤ s`. -/
theorem flattenEnd_eq_zero {V : Type} [AddCommGroup V] [Module ℝ V] (χ : PregluingCutoff) (S s : ℝ)
    (v : V) (h : S ≤ s) : flattenEnd χ.χ S s v = 0 := by
  rw [flattenEnd, χ.zero_of_nonpos _ (by linarith), zero_smul]

/-- At the inner edge of the flattening region the flattening is the original value (B.3.2). -/
theorem flattenEnd_eq_self {V : Type} [AddCommGroup V] [Module ℝ V] (χ : PregluingCutoff) (S s : ℝ)
    (v : V) (h : s ≤ S - 1) : flattenEnd χ.χ S s v = v := by
  rw [flattenEnd, χ.one_of_one_le _ (by linarith), one_smul]

/-! ### Pregluing formulas -/

theorem flattenedEndMap_apply {T V : Type} [AddCommGroup T] [NormedAddCommGroup V] [NormedSpace ℝ V]
    (χ : ℝ → ℝ) (S : ℝ) (u : ℝ × T → V) (q : ℝ × T) :
    flattenedEndMap χ S u q = if q.1 ≤ S - 1 then u q
      else if q.1 ≤ S then flattenEnd χ S q.1 (u q) else 0 := rfl

theorem flattenedNegEndMap_apply {T V : Type} [AddCommGroup T] [NormedAddCommGroup V] [NormedSpace ℝ V]
    (χ : ℝ → ℝ) (S : ℝ) (u : ℝ × T → V) (q : ℝ × T) :
    flattenedNegEndMap χ S u q = if -q.1 ≤ S - 1 then u q
      else if -q.1 ≤ S then χ (S + q.1) • u q else 0 := by
  simp only [flattenedNegEndMap, flattenEnd, sub_neg_eq_add]

theorem pregluedBubbleMap_apply {T V : Type} [AddCommGroup T] [NormedAddCommGroup V] [NormedSpace ℝ V]
    (χ : ℝ → ℝ) (S : ℝ) (θ : T) (u u' : ℝ × T → V) (q : ℝ × T) :
    pregluedBubbleMap χ S θ u u' q =
      (if q.1 ≤ S - 1 then u q
        else if q.1 ≤ S then flattenEnd χ S q.1 (u q)
        else if q.1 ≤ 5 * S then 0
        else if q.1 ≤ 5 * S + 1 then
          flattenEnd χ S (bubbleSeamPoint S θ q).1 (u' (bubbleSeamPoint S θ q))
        else u' (bubbleSeamPoint S θ q)) := rfl

theorem pregluedMainMap_apply {T V : Type} [AddCommGroup T] [NormedAddCommGroup V] [NormedSpace ℝ V]
    (χ : ℝ → ℝ) (S : ℝ) (u u' : ℝ × T → V) (q : ℝ × T) :
    pregluedMainMap χ S u u' q =
      (if q.1 ≤ S - 1 then u q
        else if q.1 ≤ S then flattenEnd χ S q.1 (u q)
        else if q.1 ≤ 5 * S then 0
        else if q.1 ≤ 5 * S + 1 then
          flattenEnd χ S (-(mainSeamPoint S q).1) (u' (mainSeamPoint S q))
        else u' (mainSeamPoint S q)) := rfl

theorem pregluedBubbleField_apply {T V : Type} [AddCommGroup T] [NormedAddCommGroup V] [NormedSpace ℝ V]
    (χ : ℝ → ℝ) (S : ℝ) (θ : T) (PT : T → V → V → V →ₗ[ℝ] V) (u u' ξ ξ' : ℝ × T → V) (ξn : V)
    (U : ℝ × T → V) (q : ℝ × T) :
    pregluedBubbleField χ S θ PT u u' ξ ξ' ξn U q =
      (if q.1 ≤ S - 1 then ξ q
        else if q.1 ≤ S then PT q.2 (u q) (U q) (ξ q)
        else if q.1 ≤ S + 1 then
          (1 - χ (q.1 - S)) • PT q.2 (u q) (U q) (ξ q) + χ (q.1 - S) • ξn
        else if q.1 ≤ 5 * S - 1 then ξn
        else if q.1 ≤ 5 * S then
          (1 - χ ((bubbleSeamPoint S θ q).1 - S)) •
              PT q.2 (u' (bubbleSeamPoint S θ q)) (U q) (ξ' (bubbleSeamPoint S θ q)) +
            χ ((bubbleSeamPoint S θ q).1 - S) • ξn
        else if q.1 ≤ 5 * S + 1 then
          PT q.2 (u' (bubbleSeamPoint S θ q)) (U q) (ξ' (bubbleSeamPoint S θ q))
        else ξ' (bubbleSeamPoint S θ q)) := rfl

theorem pregluedMainField_apply {T V : Type} [AddCommGroup T] [NormedAddCommGroup V] [NormedSpace ℝ V]
    (χ : ℝ → ℝ) (S : ℝ) (PT : T → V → V → V →ₗ[ℝ] V) (u u' ξ ξ' : ℝ × T → V) (ξn : V)
    (U : ℝ × T → V) (q : ℝ × T) :
    pregluedMainField χ S PT u u' ξ ξ' ξn U q =
      (if q.1 ≤ S - 1 then ξ q
        else if q.1 ≤ S then PT q.2 (u q) (U q) (ξ q)
        else if q.1 ≤ S + 1 then
          (1 - χ (q.1 - S)) • PT q.2 (u q) (U q) (ξ q) + χ (q.1 - S) • ξn
        else if q.1 ≤ 5 * S - 1 then ξn
        else if q.1 ≤ 5 * S then
          (1 - χ (-(mainSeamPoint S q).1 - S)) •
              PT q.2 (u' (mainSeamPoint S q)) (U q) (ξ' (mainSeamPoint S q)) +
            χ (-(mainSeamPoint S q).1 - S) • ξn
        else if q.1 ≤ 5 * S + 1 then
          PT q.2 (u' (mainSeamPoint S q)) (U q) (ξ' (mainSeamPoint S q))
        else ξ' (mainSeamPoint S q)) := rfl

/-- The preglued map over a bubble neck takes the node value `0` on the middle band
`(S, 5S] × T` (B.3.3). -/
theorem pregluedBubbleMap_center {T V : Type} [AddCommGroup T] [NormedAddCommGroup V] [NormedSpace ℝ V]
    (χ : ℝ → ℝ) (S : ℝ) (θ : T) (u u' : ℝ × T → V) :
    Set.EqOn (pregluedBubbleMap χ S θ u u') 0 {q : ℝ × T | S < q.1 ∧ q.1 ≤ 5 * S} :=
  fun _q hq => pregluedBubbleMap_eq_center hq.1 hq.2

/-- The preglued map over a main neck takes the asymptotic orbit value `0` on `(S, 5S] × T`
(C.3.5). -/
theorem pregluedMainMap_center {T V : Type} [AddCommGroup T] [NormedAddCommGroup V] [NormedSpace ℝ V]
    (χ : ℝ → ℝ) (S : ℝ) (u u' : ℝ × T → V) :
    Set.EqOn (pregluedMainMap χ S u u') 0 {q : ℝ × T | S < q.1 ∧ q.1 ≤ 5 * S} :=
  fun _q hq => pregluedMainMap_eq_center hq.1 hq.2

/-- On the flattening band of the first end the preglued map is the flattened first end. -/
theorem pregluedBubbleMap_flatten_band {T V : Type} [AddCommGroup T] [NormedAddCommGroup V] [NormedSpace ℝ V]
    (χ : PregluingCutoff) {S : ℝ} {θ : T} {u u' : ℝ × T → V} {q : ℝ × T}
    (h₁ : S - 1 < q.1) (h₂ : q.1 < S) :
    pregluedBubbleMap χ.χ S θ u u' q = flattenEnd χ.χ S q.1 (u q) := by
  have h1 : ¬ q.1 ≤ S - 1 := by linarith
  have h2 : q.1 ≤ S := by linarith
  simp only [pregluedBubbleMap, if_neg h1, if_pos h2]

/-- On the flattening band of the first end the preglued main-map is the flattened first
end. -/
theorem pregluedMainMap_flatten_band {T V : Type} [AddCommGroup T] [NormedAddCommGroup V] [NormedSpace ℝ V]
    (χ : PregluingCutoff) {S : ℝ} {u u' : ℝ × T → V} {q : ℝ × T}
    (h₁ : S - 1 < q.1) (h₂ : q.1 < S) :
    pregluedMainMap χ.χ S u u' q = flattenEnd χ.χ S q.1 (u q) := by
  have h1 : ¬ q.1 ≤ S - 1 := by linarith
  have h2 : q.1 ≤ S := by linarith
  simp only [pregluedMainMap, if_neg h1, if_pos h2]

end ImplicitAtlas.Full.AN
end
