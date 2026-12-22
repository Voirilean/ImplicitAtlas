import Mathlib
import ImplicitAtlas.Specs.Full.AN.WeightedSobolev

/-!
# Elementary facts on the weighted Sobolev norms of ends and necks (card AN03)

Consistency checks for `ImplicitAtlas.Specs.Full.AN.WeightedSobolev` (Pardon B.4, C.1.6, C.4):

* `neckDistance` is the distance function of the neck regions (`CylinderRegion.finite`) of the four
  kinds of pieces, with the negative main neck reversed; it is symmetric about the centre `3S`,
  non-negative on the neck and at most `3S - N`.
* `admissibleWeight(s)` imply the hypotheses of `AdmissibleEndWeights` of EL03.
* The `0`-th jet of `pieceJets` is `|ξ - c|` and the `(j + 1)`-st is the norm of the `(j+1)`-st
  derivative tensor, so that the weighted integrand of a piece is
  `(|ξ - c|² + ∑_{1 ≤ j ≤ k} |D^j ξ|²) e^{2δ dist}`, exactly (B.4.3), (C.4.1)–(C.4.4).
* On a region where `0 ≤ dist ≤ R` the finiteness of the weighted integrand does not depend on
  the weight `δ ≥ 0` (a fixed neck: the weighted and unweighted spaces have the same members).
-/

noncomputable section
namespace ImplicitAtlas.Full.AN

open MeasureTheory
open ImplicitAtlas.Full.EL

/-! ### Weights -/

theorem admissibleWeight.standingOrder {I : Type} {k : ℕ} {δ : ℝ} {gap : I → ℝ}
    (h : admissibleWeight k δ gap) : IsStandingOrder k := h.1

theorem admissibleWeight.toEndWeights {I : Type} {k : ℕ} {δ : ℝ} {gap : I → ℝ}
    (h : admissibleWeight k δ gap) : AdmissibleEndWeights gap δ δ :=
  ⟨⟨h.2.1, h.2.2.1⟩, ⟨h.2.1, h.2.2.1⟩, h.2.2.2⟩

theorem admissibleWeights_iff {I : Type} (k : ℕ) (δb δm : ℝ) (gap : I → ℝ) :
    admissibleWeights k δb δm gap ↔ IsStandingOrder k ∧ AdmissibleEndWeights gap δb δm := by
  constructor
  · rintro ⟨hk, ⟨h1, h2⟩, h3, h4, h5⟩
    exact ⟨hk, ⟨h1, h2⟩, ⟨h3, h4⟩, h5⟩
  · rintro ⟨hk, ⟨h1, h2⟩, ⟨h3, h4⟩, h5⟩
    exact ⟨hk, ⟨h1, h2⟩, h3, h4, h5⟩

/-- A single weight is the case `δb = δm` of the pair of weights. -/
theorem admissibleWeights_self_iff {I : Type} (k : ℕ) (δ : ℝ) (gap : I → ℝ) :
    admissibleWeights k δ δ gap ↔ admissibleWeight k δ gap := by
  constructor
  · rintro ⟨hk, -, h3, h4, h5⟩
    exact ⟨hk, h3, h4, h5⟩
  · rintro ⟨hk, h3, h4, h5⟩
    exact ⟨hk, ⟨h3, h4⟩, h3, h4, h5⟩

/-- The bubble weight need not be below any gap: with `gap` indexed by the empty type the
condition on the main weight is vacuous. -/
theorem admissibleWeights_empty_iff (k : ℕ) (δb δm : ℝ) (gap : Empty → ℝ) :
    admissibleWeights k δb δm gap ↔ 6 ≤ k ∧ (0 < δb ∧ δb < 1) ∧ 0 < δm ∧ δm < 1 := by
  constructor
  · rintro ⟨hk, hb, h3, h4, -⟩
    exact ⟨hk, hb, h3, h4⟩
  · rintro ⟨hk, hb, h3, h4⟩
    exact ⟨hk, hb, h3, h4, fun i => i.elim⟩

/-! ### The distance function of the necks -/

theorem neckDistance_finite_region (N S : ℝ) (y : PlaneCoord) :
    (CylinderRegion.finite N (6 * S - N)).distance y = neckDistance N S (y 1) := rfl

theorem bubbleNeck_distance (S : ℝ) (y : PlaneCoord) :
    (PieceKind.bubbleNeck S).region.distance y = neckDistance 0 S (y 1) := by
  simp [PieceKind.region, CylinderRegion.distance, neckDistance]

theorem mainNeck_pos_distance (N S : ℝ) (y : PlaneCoord) :
    (PieceKind.mainNeck true N S).region.distance y = neckDistance N S (y 1) := rfl

/-- The negative main neck is the reversal `s ↦ -s` of the positive one. -/
theorem mainNeck_neg_distance (N S : ℝ) (y : PlaneCoord) :
    (PieceKind.mainNeck false N S).region.distance y = neckDistance N S (-(y 1)) := by
  simp only [PieceKind.region, CylinderRegion.distance, neckDistance]
  rw [min_comm]
  congr 1 <;> ring

theorem bubbleEnd_distance (y : PlaneCoord) :
    PieceKind.bubbleEnd.region.distance y = y 1 - 0 := rfl

theorem mainEnd_pos_distance (N : ℝ) (y : PlaneCoord) :
    (PieceKind.mainEnd true N).region.distance y = y 1 - N := rfl

/-- The negative main end is the reversal of the positive one. -/
theorem mainEnd_neg_distance (N : ℝ) (y : PlaneCoord) :
    (PieceKind.mainEnd false N).region.distance y = -N - y 1 := rfl

/-- The region of a main neck is the region `neckFamily` of EL03. -/
theorem mainNeck_region_eq_neckFamily {P : Type*} (N : ℝ) (S : P → ℝ) (p : P) :
    (PieceKind.mainNeck true N (S p)).region = neckFamily N S p := rfl

theorem mainEnd_period (N : ℝ) : (PieceKind.mainEnd true N).region.period = endPeriod N :=
  CylinderRegion.positive_period N

theorem neckDistance_symm (N S s : ℝ) : neckDistance N S (6 * S - s) = neckDistance N S s := by
  unfold neckDistance
  rw [min_comm]
  congr 1 <;> ring

theorem neckDistance_nonneg {N S s : ℝ} (h1 : N ≤ s) (h2 : s ≤ 6 * S - N) :
    0 ≤ neckDistance N S s :=
  le_min (by linarith) (by linarith)

theorem neckDistance_le_half (N S s : ℝ) : neckDistance N S s ≤ 3 * S - N := by
  unfold neckDistance
  rcases le_total (s - N) (6 * S - N - s) with h | h
  · rw [min_eq_left h]; linarith
  · rw [min_eq_right h]; linarith

theorem neckDistance_center (N S : ℝ) : neckDistance N S (3 * S) = 3 * S - N := by
  unfold neckDistance
  rw [show 6 * S - N - 3 * S = 3 * S - N by ring, min_self]

/-! ### The jets of a piece -/

section Jets

variable {ι : Type*} [Fintype ι]

theorem frameNormSq_nonneg (v : ι → ℝ) : 0 ≤ frameNormSq v :=
  Finset.sum_nonneg fun i _ => sq_nonneg (v i)

theorem covTensorNormSq_nonneg (G : List (Fin 2) → PlaneCoord → ι → ℝ) (j : ℕ)
    (y : PlaneCoord) : 0 ≤ covTensorNormSq G j y :=
  Finset.sum_nonneg fun _ _ => frameNormSq_nonneg _

/-- The `0`-th jet is the norm of the zero order term with the constant mode subtracted. -/
theorem pieceJets_zero_sq (c : ι → ℝ) (ξ : PlaneCoord → ι → ℝ)
    (G : List (Fin 2) → PlaneCoord → ι → ℝ) (y : PlaneCoord) :
    (pieceJets c ξ G y 0) ^ 2 = frameNormSq (ξ y - c) :=
  Real.sq_sqrt (frameNormSq_nonneg _)

/-- The `(j+1)`-st jet is the norm of the `(j+1)`-st derivative tensor. -/
theorem pieceJets_succ_sq (c : ι → ℝ) (ξ : PlaneCoord → ι → ℝ)
    (G : List (Fin 2) → PlaneCoord → ι → ℝ) (y : PlaneCoord) (j : ℕ) :
    (pieceJets c ξ G y (j + 1)) ^ 2 = covTensorNormSq G (j + 1) y :=
  Real.sq_sqrt (covTensorNormSq_nonneg _ _ _)

/-- The weighted integrand of a piece is exactly
`(|ξ - c|² + ∑_{1 ≤ j ≤ k} |D^j ξ|²) e^{2δ dist}`, (B.4.3), (C.4.1)–(C.4.4). -/
theorem weightedIntegrand_pieceJets (k : ℕ) (δ : ℝ) (dist : PlaneCoord → ℝ) (c : ι → ℝ)
    (ξ : PlaneCoord → ι → ℝ) (G : List (Fin 2) → PlaneCoord → ι → ℝ) (y : PlaneCoord) :
    weightedIntegrand k δ dist (pieceJets c ξ G) y =
      (frameNormSq (ξ y - c) + ∑ j ∈ Finset.range k, covTensorNormSq G (j + 1) y) *
        Real.exp (2 * δ * dist y) := by
  unfold weightedIntegrand
  rw [Finset.sum_range_succ']
  simp only [pieceJets_succ_sq, pieceJets_zero_sq]
  congr 1
  exact add_comm _ _

end Jets

/-! ### The weighted integral -/

theorem weightedFinite_iff_integrable {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) (k : ℕ)
    (δ : ℝ) (dist : Ω → ℝ) (jets : Ω → ℕ → ℝ) :
    weightedFinite μ k δ dist jets ↔ Integrable (weightedIntegrand k δ dist jets) μ := Iff.rfl

/-- The finiteness is part of `HasWeightedNormSq`: it is never recovered from the value. -/
theorem HasWeightedNormSq.finite {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} {k : ℕ}
    {δ : ℝ} {dist : Ω → ℝ} {cSq : ℝ} {jets : Ω → ℕ → ℝ} {v : ℝ}
    (h : HasWeightedNormSq μ k δ dist cSq jets v) : weightedFinite μ k δ dist jets := h.1

/-- The value is determined by the data. -/
theorem HasWeightedNormSq.unique {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} {k : ℕ}
    {δ : ℝ} {dist : Ω → ℝ} {cSq : ℝ} {jets : Ω → ℕ → ℝ} {v v' : ℝ}
    (h : HasWeightedNormSq μ k δ dist cSq jets v)
    (h' : HasWeightedNormSq μ k δ dist cSq jets v') : v = v' :=
  h.2.trans h'.2.symm

/-- A non-integrable integrand is *not* given the norm squared `cSq`: `HasWeightedNormSq` fails. -/
theorem not_hasWeightedNormSq_of_not_finite {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {k : ℕ} {δ : ℝ} {dist : Ω → ℝ} {cSq : ℝ} {jets : Ω → ℕ → ℝ} {v : ℝ}
    (h : ¬ weightedFinite μ k δ dist jets) : ¬ HasWeightedNormSq μ k δ dist cSq jets v :=
  fun hv => h hv.1

/-- On a region where `0 ≤ dist ≤ R` (a fixed neck, `R = 3S - N`) the finiteness of the weighted
integral does not depend on the weight `δ ≥ 0`: the weighted and the unweighted spaces have the
same members.  (The norms differ by the factor `e^{2δR}`, which is not uniform as the neck length
`6S → ∞`.) -/
theorem weightedFinite_iff_zero_of_bounded {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {k : ℕ} {δ R : ℝ} {dist : Ω → ℝ} {jets : Ω → ℕ → ℝ} (hδ : 0 ≤ δ)
    (hd : AEMeasurable dist μ)
    (hF : AEStronglyMeasurable (fun x => ∑ j ∈ Finset.range (k + 1), (jets x j) ^ 2) μ)
    (h0 : ∀ᵐ x ∂μ, 0 ≤ dist x) (hR : ∀ᵐ x ∂μ, dist x ≤ R) :
    weightedFinite μ k δ dist jets ↔ weightedFinite μ k 0 dist jets := by
  have hexp : AEStronglyMeasurable (fun x => Real.exp (2 * δ * dist x)) μ :=
    (Real.measurable_exp.comp_aemeasurable (hd.const_mul (2 * δ))).aestronglyMeasurable
  have hF0 : ∀ x, 0 ≤ ∑ j ∈ Finset.range (k + 1), (jets x j) ^ 2 :=
    fun x => Finset.sum_nonneg fun j _ => sq_nonneg _
  unfold weightedFinite
  constructor
  · intro h
    refine Integrable.mono' h ?_ ?_
    · simpa using hF
    · filter_upwards [h0] with x hx
      have h1 : 1 ≤ Real.exp (2 * δ * dist x) := Real.one_le_exp (by positivity)
      simp only [mul_zero, zero_mul, Real.exp_zero, mul_one, Real.norm_eq_abs]
      rw [abs_of_nonneg (hF0 x)]
      calc (∑ j ∈ Finset.range (k + 1), (jets x j) ^ 2)
          = (∑ j ∈ Finset.range (k + 1), (jets x j) ^ 2) * 1 := (mul_one _).symm
        _ ≤ (∑ j ∈ Finset.range (k + 1), (jets x j) ^ 2) * Real.exp (2 * δ * dist x) :=
          mul_le_mul_of_nonneg_left h1 (hF0 x)
  · intro h
    have h' : Integrable (fun x => Real.exp (2 * δ * R) *
        ((∑ j ∈ Finset.range (k + 1), (jets x j) ^ 2) * Real.exp (2 * 0 * dist x))) μ :=
      h.const_mul _
    refine Integrable.mono' h' (hF.mul hexp) ?_
    filter_upwards [hR] with x hx
    have h2 : Real.exp (2 * δ * dist x) ≤ Real.exp (2 * δ * R) :=
      Real.exp_le_exp.2 (by nlinarith)
    simp only [mul_zero, zero_mul, Real.exp_zero, mul_one, Real.norm_eq_abs]
    rw [abs_of_nonneg (mul_nonneg (hF0 x) (Real.exp_pos _).le)]
    calc (∑ j ∈ Finset.range (k + 1), (jets x j) ^ 2) * Real.exp (2 * δ * dist x)
        ≤ (∑ j ∈ Finset.range (k + 1), (jets x j) ^ 2) * Real.exp (2 * δ * R) :=
          mul_le_mul_of_nonneg_left h2 (hF0 x)
      _ = Real.exp (2 * δ * R) * (∑ j ∈ Finset.range (k + 1), (jets x j) ^ 2) := mul_comm _ _

end ImplicitAtlas.Full.AN
end
