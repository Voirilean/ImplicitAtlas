import Mathlib
import ImplicitAtlas.Specs.Full.EL.SectionAtlasComparison

/-!
# Section algebra of `reframe`: compatibility and representation

Pardon, arXiv:1309.2370v6, §B.4 (Def. B.4.1) and Remark C.4.2: the local expressions of a section
in the frames of two atlases are related on the chart overlaps by the transition matrices, and the
norms on the normalization only depend on the chosen frames up to commensurability.  This file is
the pure chart algebra of `reframe` (no smoothness is used): the reframed family is compatible
with the target cocycle and represents the original family.

`ChartSystem` does not require the chart-change domains `((S.chart a).symm.trans (R.chart b)).source`
to be open or measurable.  Since `IsCompatibleFamily` and `Represents` are almost-everywhere
statements for `volume.restrict` of exactly these domains, the two implications need the domains to
be measurable: on a non-measurable domain the a.e. condition constrains points outside the domain
(see `MeasurableOverlapRegression.lean` for a counterexample).  Under `SmoothNormalizedAtlas` the
domains are open (`isOpen_changeDomain`), so the hypotheses `hm` are discharged there.
-/

noncomputable section

namespace ImplicitAtlas.Impl.Full.XP.TerminalAnalysis.RecoveredFredholm.SectionAtlas.SectionAlgebra

open ImplicitAtlas.Full.EL ImplicitAtlas.Full.EL.SectionAtlas
open MeasureTheory Set

variable {Surf A B ι : Type} [Fintype A] [Fintype B] [Fintype ι] [DecidableEq ι]

omit [Fintype A] [Fintype B] in
/-- **Item 1** (`cocycle_right`).  If `M a b` transforms the frames of `S` into the frames of `R`
and `U.trans b b' * M a b = M a b'` on triple overlaps, then `reframe R M q s` is a compatible
family for the cocycle `U`, provided the overlap domains of `R` are measurable. -/
theorem reframe_compatible [TopologicalSpace Surf] (S : ChartSystem Surf A) (R : ChartSystem Surf B)
    (T : BundleCocycle S ι) (U : BundleCocycle R ι) (M : ChangeMatrix Surf A B ι) (q : Selector S)
    {s : SectionFamily A ι} (_hs : IsCompatibleFamily S T s)
    (hcoc : ∀ (a : A) (b b' : B) (x : Surf), x ∈ (S.chart a).source → x ∈ (R.chart b).source →
      x ∈ (R.chart b').source → U.trans b b' x * M a b x = M a b' x)
    (hm : ∀ b b', MeasurableSet ((R.chart b).symm.trans (R.chart b')).source) :
    IsCompatibleFamily R U (reframe R M q s) := by
  intro b b'
  filter_upwards [ae_restrict_mem (hm b b')] with y hy
  rw [PartialEquiv.trans_source] at hy
  have hb : (R.chart b).symm y ∈ (R.chart b).source := (R.chart b).map_target hy.1
  have hb' : (R.chart b).symm y ∈ (R.chart b').source := hy.2
  show (M (q ((R.chart b').symm (R.chart b' ((R.chart b).symm y)))).val b'
      ((R.chart b').symm (R.chart b' ((R.chart b).symm y)))).mulVec
        (s (q ((R.chart b').symm (R.chart b' ((R.chart b).symm y)))).val
          ((S.chart (q ((R.chart b').symm (R.chart b' ((R.chart b).symm y)))).val)
            ((R.chart b').symm (R.chart b' ((R.chart b).symm y))))) =
    (U.trans b b' ((R.chart b).symm y)).mulVec
      ((M (q ((R.chart b).symm y)).val b ((R.chart b).symm y)).mulVec
        (s (q ((R.chart b).symm y)).val
          ((S.chart (q ((R.chart b).symm y)).val) ((R.chart b).symm y))))
  rw [(R.chart b').left_inv hb', Matrix.mulVec_mulVec,
    hcoc _ b b' _ (q ((R.chart b).symm y)).property hb hb']

omit [Fintype B] in
/-- **Item 2** (`cocycle_left`).  If `s` is compatible with `T` and `M a' b * T.trans a a' = M a b`
on mixed overlaps, then `reframe R M q s` represents `s`, provided the mixed overlap domains of
`S` and `R` are measurable. -/
theorem reframe_represents [TopologicalSpace Surf] (S : ChartSystem Surf A) (R : ChartSystem Surf B)
    (T : BundleCocycle S ι) (_U : BundleCocycle R ι) (M : ChangeMatrix Surf A B ι) (q : Selector S)
    {s : SectionFamily A ι} (hs : IsCompatibleFamily S T s)
    (hcoc : ∀ (a a' : A) (b : B) (x : Surf), x ∈ (S.chart a).source → x ∈ (S.chart a').source →
      x ∈ (R.chart b).source → M a' b x * T.trans a a' x = M a b x)
    (hm : ∀ a b, MeasurableSet ((S.chart a).symm.trans (R.chart b)).source) :
    Represents S R M s (reframe R M q s) := by
  intro a b
  have hall : ∀ᵐ y ∂(volume : Measure PlaneCoord), ∀ a', y ∈
      ((S.chart a).symm.trans (S.chart a')).source →
      s a' (S.chart a' ((S.chart a).symm y)) =
        (T.trans a a' ((S.chart a).symm y)).mulVec (s a y) :=
    ae_all_iff.2 fun a' => ae_imp_of_ae_restrict (hs a a')
  filter_upwards [ae_restrict_mem (hm a b), ae_restrict_of_ae hall] with y hy h
  rw [PartialEquiv.trans_source] at hy
  have ha : (S.chart a).symm y ∈ (S.chart a).source := (S.chart a).map_target hy.1
  have hb : (S.chart a).symm y ∈ (R.chart b).source := hy.2
  have h' := h (q ((S.chart a).symm y)).val (by
    rw [PartialEquiv.trans_source]
    exact ⟨hy.1, (q ((S.chart a).symm y)).property⟩)
  show (M (q ((R.chart b).symm (R.chart b ((S.chart a).symm y)))).val b
      ((R.chart b).symm (R.chart b ((S.chart a).symm y)))).mulVec
        (s (q ((R.chart b).symm (R.chart b ((S.chart a).symm y)))).val
          ((S.chart (q ((R.chart b).symm (R.chart b ((S.chart a).symm y)))).val)
            ((R.chart b).symm (R.chart b ((S.chart a).symm y))))) =
    (M a b ((S.chart a).symm y)).mulVec (s a y)
  rw [(R.chart b).left_inv hb, h', Matrix.mulVec_mulVec,
    hcoc a _ b _ ha (q ((S.chart a).symm y)).property hb]

omit [Fintype A] [Fintype B] [DecidableEq ι] in
/-- **Item 3**.  `Represents` depends on the first family only through its a.e. class on the chart
targets.  No measurability of the overlap domains is needed: the mixed domains are contained in
the (open, hence measurable) chart targets. -/
theorem represents_congr_left [TopologicalSpace Surf] (S : ChartSystem Surf A) (R : ChartSystem Surf B)
    (M : ChangeMatrix Surf A B ι) {s s' : SectionFamily A ι} {t : SectionFamily B ι}
    (h : Represents S R M s t) (hs : SameSectionAE S s s') : Represents S R M s' t := by
  intro a b
  have hsub : ((S.chart a).symm.trans (R.chart b)).source ⊆ (S.chart a).target := by
    rw [PartialEquiv.trans_source]
    exact inter_subset_left
  filter_upwards [h a b, ae_restrict_of_ae_restrict_of_subset hsub (hs a)] with y h1 h2
  rw [h1, h2]

end ImplicitAtlas.Impl.Full.XP.TerminalAnalysis.RecoveredFredholm.SectionAtlas.SectionAlgebra
