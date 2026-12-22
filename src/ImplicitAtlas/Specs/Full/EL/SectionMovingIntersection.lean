import ImplicitAtlas.Specs.Full.EL.NormalizedSobolev

/-! # Transversely marked intersections: the unique local intersection point and its order

Pardon, *Universally counting curves in Calabi–Yau threefolds* (Implicit Atlas, arXiv:1309.2370),
Appendix B.1, (B.1.5)–(B.1.7), pp. 137–138, and the dependence of the intersection points on the
Banach chart, p. 144.

For a marked point condition `u(p) ∈ D` with `D ⊆ ℝ^ι` an embedded codimension-two submanifold
(the true tangent space is used, `TransverseInterior` of `NormalizedSobolev`), the point of
the surface at which the map `u b` of a Banach chart `b ∈ W` meets `D` is, near a transverse
interior base intersection `z`, unique in a neighbourhood and depends differentiably on `b`.

This file contains

* **concrete definitions** only: the value `sectionValueAt` of a class of the actual quotient
  `NormalizedClasses` at a chart point (through *continuous representatives*, `IsPointValue`),
  the local map `sectionLocalMap` `(ξ, y) ↦ exp_{u₀(y)} ξ(y)` of a Banach chart;
* **proved bookkeeping**: uniqueness of point values (`isPointValue_unique`), independence of the
  representative (`isPointValue_of_sameSectionAE`), the identification of `sectionValueAt` with the
  continuous-representative value (`sectionValueAt_eq`), and the reduction of the
  order `max 1 ℓ` to the conditions "`(k-1)p > 2` for `ℓ = 0`, `(k-ℓ)p > 2` for `ℓ ≥ 1`";
* the transparent, parameter-free proposition `SectionMovingAnalysis`, a conjunction of two
  **statements to be proved** (nothing is assumed): the parametrized implicit function theorem
  `ParametricImplicitIntersection` and its application `SobolevMovingIntersection` to the
  Sobolev evaluation families on the actual quotient.  The existence, uniqueness and the
  differentiability order of the moving intersection are the *conclusions*; the intersection
  is never given as a parameter.

`sectionMovingAnalysis_spec` is the projection onto the parametrized statement. -/

noncomputable section
namespace ImplicitAtlas.Full.EL
open MeasureTheory
open scoped ENNReal

section Evaluation

variable {Surf A ι : Type*} [Fintype ι] [DecidableEq ι]
  (S : ChartSystem Surf A) (T : BundleCocycle S ι) (k : ℕ) (p : ℝ≥0∞)

omit [Fintype ι] [DecidableEq ι] in
/-- The value of a point evaluation through a continuous representative is unique: two
continuous functions which agree almost everywhere on an open set agree everywhere on it. -/
theorem isPointValue_unique {s : SectionFamily A ι} {a : A} {z : Surf} {v w : ι → ℝ}
    (hv : IsPointValue S s a z v) (hw : IsPointValue S s a z w) : v = w := by
  obtain ⟨-, F, V, hV, hzV, -, hFc, hFae, hFv⟩ := hv
  obtain ⟨-, G, V', hV', hzV', -, hGc, hGae, hGv⟩ := hw
  have h1 : s a =ᵐ[volume.restrict (V ∩ V')] F :=
    ae_restrict_of_ae_restrict_of_subset Set.inter_subset_left hFae
  have h2 : s a =ᵐ[volume.restrict (V ∩ V')] G :=
    ae_restrict_of_ae_restrict_of_subset Set.inter_subset_right hGae
  have h3 : F =ᵐ[volume.restrict (V ∩ V')] G := h1.symm.trans h2
  have h4 := Measure.eqOn_open_of_ae_eq h3 (hV.inter hV') (hFc.mono Set.inter_subset_left)
    (hGc.mono Set.inter_subset_right)
  rw [← hFv, ← hGv]
  exact h4 ⟨hzV, hzV'⟩

omit [Fintype ι] [DecidableEq ι] in
/-- A point value does not depend on the representative of the class: sections which agree
almost everywhere on the chart targets have the same point values. -/
theorem isPointValue_of_sameSectionAE {s t : SectionFamily A ι} (hst : SameSectionAE S s t)
    {a : A} {z : Surf} {v : ι → ℝ} (h : IsPointValue S t a z v) : IsPointValue S s a z v := by
  obtain ⟨hz, F, V, hV, hzV, hVt, hFc, hFae, hFv⟩ := h
  exact ⟨hz, F, V, hV, hzV, hVt, hFc,
    Filter.EventuallyEq.trans
      (ae_restrict_of_ae_restrict_of_subset hVt (hst a) : s a =ᵐ[volume.restrict V] t a) hFae,
    hFv⟩

open Classical in
/-- The **value at the chart point `y` of the chart `a`** of a class `ξ` of the actual quotient
`NormalizedClasses S T k p`: the common point value, in the sense of `IsPointValue` (continuous
representative of the local expression), of all representatives of `ξ`; the value `0` is the junk
value if no such common value exists.  It is *not* a pointwise evaluation of the arbitrary
representatives. -/
def sectionValueAt (a : A) (y : PlaneCoord) (ξ : NormalizedClasses S T k p) : ι → ℝ :=
  if h : ∃ v : ι → ℝ, ∀ s : ↥(sobolevSections S T k p), sectionClass S T k p s = ξ →
      IsPointValue S s.val a ((S.chart a).symm y) v then h.choose else 0

/-- The value of a class of a representative with a continuous representative at the point is
this continuous value. -/
theorem sectionValueAt_eq (s : ↥(sobolevSections S T k p)) (a : A) (y : PlaneCoord)
    (v : ι → ℝ) (h : IsPointValue S s.val a ((S.chart a).symm y) v) :
    sectionValueAt S T k p a y (sectionClass S T k p s) = v := by
  have hex : ∃ v : ι → ℝ, ∀ t : ↥(sobolevSections S T k p),
      sectionClass S T k p t = sectionClass S T k p s →
      IsPointValue S t.val a ((S.chart a).symm y) v :=
    ⟨v, fun t ht => isPointValue_of_sameSectionAE S
      ((sectionClass_eq_iff S T k p t s).1 ht) h⟩
  unfold sectionValueAt
  rw [dif_pos hex]
  exact isPointValue_unique S (hex.choose_spec s rfl) h

/-- **The local map of a Banach chart** (Pardon (B.1.7), B.1 p. 137 and (B.5.4)): the class `ξ`
of sections of `u₀^*TX` determines the map `exp_{u₀} ξ`, whose local expression in the chart `a` is
`y ↦ exp_{u₀ a y} (ξ(y))`, where `ξ(y) = sectionValueAt … a y ξ` is the value of the continuous
representative of `ξ`.  This is the map `(b, y) ↦ u b y` whose moving intersection with `D` is
studied. -/
def sectionLocalMap (E : ExpTransportData ι) (u₀ : SectionFamily A ι) (a : A) :
    NormalizedClasses S T k p → PlaneCoord → ι → ℝ :=
  fun ξ y => E.exp (u₀ a y) (sectionValueAt S T k p a y ξ)

omit [DecidableEq ι] in
/-- Reduction of the orders: for `ℓ ≥ 1` the transversality needs `C¹` control, which is
already implied by the order for `ℓ`. -/
theorem evaluationOrder_max_one_of_pos {l : ℕ} (hl : 1 ≤ l) (k : ℕ) (q : ℝ) :
    evaluationOrder k (max 1 l) q ↔ evaluationOrder k l q := by
  rw [max_eq_right hl]

omit [DecidableEq ι] in
/-- For `ℓ = 0` the transversality needs `C¹` control: the condition is `(k - 1) p > 2`. -/
theorem evaluationOrder_max_one_zero (k : ℕ) (q : ℝ) :
    evaluationOrder k (max 1 0) q ↔ 1 < q ∧ 2 < ((k : ℝ) - 1) * q := by
  simp [evaluationOrder]

end Evaluation

/-! ### The two statements to be proved -/

/-- **Parametrized implicit function theorem for transverse intersections** (Pardon (B.1.7)).
Let `W` be a Banach space (a Banach chart), `u : W → ℝ² → ℝ^ι` jointly `C^{max 1 ℓ}` at `(w, z)`
(for `ℓ = 0` one needs `C¹` to keep the transversality), and let `u w` meet the embedded
codimension-two submanifold `D` transversally at the interior point `z` (`TransverseInterior`).
Then in every neighbourhood `V` of `z` there is a neighbourhood of `w` on which the intersection
point `x b ∈ V'` exists, is unique in `V'` (and unique as a germ of continuous functions at `w`)
and is `C^ℓ` in `b`.  Quantification over all finite index sets `ι` and Banach spaces `W`
(`W` complete, as the inverse function theorem needs). -/
def ParametricImplicitIntersection : Prop :=
  ∀ (ι : Type) [Fintype ι] (W : Type) [NormedAddCommGroup W] [NormedSpace ℝ W]
    [CompleteSpace W] (l : ℕ) (u : W → PlaneCoord → ι → ℝ) (D : Set (ι → ℝ)) (w : W)
    (z : PlaneCoord) (V : Set PlaneCoord), IsOpen V → z ∈ V →
    ContDiffAt ℝ (max 1 l : ℕ) (fun t : W × PlaneCoord => u t.1 t.2) (w, z) →
    TransverseInterior (u w) D z (max 1 l) → MovingIntersectionGerm u D w z V l

/-- **Application to the Sobolev evaluation families** on the actual quotient
`NormalizedClasses S T k p` of Pardon B.1 and B.4.  Let `S` be a finite atlas (`Fintype A`)
on a surface `Surf` (a primitive component, a bubble, ...), `T` a bundle of finite real rank `ι`,
and `p > 1` with the evaluation order `(k - max 1 ℓ) p > 2`, i.e. `(k-1)p > 2` for `ℓ = 0` and
`(k-ℓ)p > 2` for `ℓ ≥ 1`.  For every Banach structure on the quotient realizing the Sobolev norm
(`RealizesSectionNorm`; the structure is a hypothesis of the form "any structure with the stated
properties", not an asserted existence), for every chart `a`:

1. the point evaluation of the continuous representative exists, as a unique bounded linear map,
   at every point of the core (`SectionEvaluationExists`);
2. the evaluation `(ξ, y) ↦ ξ(y)` is *jointly* of class `C^{max 1 ℓ}` on `W × core` (this is not
   assumed to follow from the embedding for fixed `y` — it is part of what is stated);
3. for every exponential/transport datum `E` of regularity `≥ max 1 ℓ` and every base map
   `u₀ ∈ W^{k,p}(C̃, X)` (given by a representative of class `C^{max 1 ℓ}` near `y₀`) with
   transverse interior intersection `u₀ a y₀ ∈ D`, the local map `exp_{u₀} ξ` has a unique moving
   intersection point near `y₀` of class `C^ℓ` in `ξ` near `0`, inside every neighbourhood
   `V ⊆ core` of `y₀` (in particular one avoiding preimages of nodes).

All of this is to be proved; nothing is assumed. -/
def SobolevMovingIntersection : Prop :=
  ∀ (Surf A ι : Type) [Fintype ι] [DecidableEq ι] [Fintype A]
    (S : ChartSystem Surf A) (T : BundleCocycle S ι) (k : ℕ) (q : ℝ)
    [NormedAddCommGroup (NormalizedClasses S T k (ENNReal.ofReal q))]
    [NormedSpace ℝ (NormalizedClasses S T k (ENNReal.ofReal q))],
    RealizesSectionNorm S T k (ENNReal.ofReal q) →
    ∀ l : ℕ, evaluationOrder k (max 1 l) q → ∀ a : A,
      (∀ y ∈ S.core a,
        SectionEvaluationExists S T k (ENNReal.ofReal q) a ((S.chart a).symm y)) ∧
      ContDiffOn ℝ (max 1 l : ℕ)
        (fun t : NormalizedClasses S T k (ENNReal.ofReal q) × PlaneCoord =>
          sectionValueAt S T k (ENNReal.ofReal q) a t.2 t.1)
        (Set.univ ×ˢ S.core a) ∧
      ∀ (E : ExpTransportData ι) (u₀ : SectionFamily A ι),
        IsSobolevMapFamily S k (ENNReal.ofReal q) u₀ → max 1 l ≤ E.regularity →
        ∀ (D : Set (ι → ℝ)) (y₀ : PlaneCoord) (V : Set PlaneCoord),
          y₀ ∈ S.core a → IsOpen V → y₀ ∈ V → V ⊆ S.core a →
          ContDiffAt ℝ (max 1 l : ℕ) (u₀ a) y₀ →
          TransverseInterior (u₀ a) D y₀ (max 1 l) →
          MovingIntersectionGerm (sectionLocalMap S T k (ENNReal.ofReal q) E u₀ a) D 0 y₀ V l

/-- **The analytic input of the transversely marked intersections** (Pardon B.1.5–7): the
parametrized implicit function theorem and its application to the Sobolev evaluation families.
A transparent proposition without parameters; it is a statement to be proved. -/
def SectionMovingAnalysis : Prop :=
  ParametricImplicitIntersection ∧ SobolevMovingIntersection

/-- The parametrized implicit function theorem is part of the analysis. -/
theorem sectionMovingAnalysis_spec {ι W : Type} [Fintype ι] [NormedAddCommGroup W]
    [NormedSpace ℝ W] [CompleteSpace W] (h : SectionMovingAnalysis) :
    ∀ (l : ℕ) (u : W → PlaneCoord → ι → ℝ) (D : Set (ι → ℝ)) (w : W) (z : PlaneCoord)
      (V : Set PlaneCoord), IsOpen V → z ∈ V →
      ContDiffAt ℝ (max 1 l : ℕ) (fun t : W × PlaneCoord => u t.1 t.2) (w, z) →
      TransverseInterior (u w) D z (max 1 l) → MovingIntersectionGerm u D w z V l :=
  fun l u D w z V => h.1 ι W l u D w z V

/-- The Sobolev application is the second part of the analysis. -/
theorem sectionMovingAnalysis_sobolev (h : SectionMovingAnalysis) : SobolevMovingIntersection :=
  h.2

end ImplicitAtlas.Full.EL
end
