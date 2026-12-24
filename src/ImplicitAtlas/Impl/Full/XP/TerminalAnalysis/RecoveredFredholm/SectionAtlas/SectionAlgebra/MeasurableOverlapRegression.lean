import Mathlib
import ImplicitAtlas.Specs.Full.EL.SectionAtlasComparison
import ImplicitAtlas.Impl.Full.XP.TerminalAnalysis.RecoveredFredholm.SectionAtlas.ChartGeometry.Basic
import ImplicitAtlas.Impl.Full.XP.TerminalAnalysis.RecoveredFredholm.SectionAtlas.SectionAlgebra.Basic

/-!
# Measurable chart overlaps: smooth discharge and regression for PR_ANALYSIS_EL2-SA-LIN

Pardon, arXiv:1309.2370v6, §B.4 (Def. B.4.1) and Remark C.4.2.

## The smooth case

`Basic.lean` proves the section algebra of `reframe` under the explicit hypothesis that the
chart-change domains `((S.chart a).symm.trans (R.chart b)).source` are measurable.  Under
`SmoothNormalizedAtlas` the chart sources are open and the charts are continuous, so these domains
are open (`ChartGeometry.isOpen_changeDomain`), hence Lebesgue measurable.  The results of the
section `Smooth` discharge the new measurability hypotheses from the smooth premises; this is the
form in which the downstream cards (RFR / REP and the recovery of `SectionAtlasAnalysis`), which all
assume `SmoothNormalizedAtlas S T` and `SmoothNormalizedAtlas R U`, use the section algebra.

## Regression: the old two-item statement is false

`ChartSystem` does not require the chart-change domains to be open or measurable, and
`IsCompatibleFamily` / `Represents` are almost-everywhere statements for `volume.restrict` of
exactly these domains: on a non-measurable domain the a.e. condition constrains points *outside*
the domain.  The nested namespace `SALinCounterexample` exhibits, for a Vitali-type set `Z` of the
plane that is not null-measurable, a `ChartSystem` with two charts (indiscrete topology, change maps
merely continuous, `regularity := 0`) and a compatible family `one` for the trivial cocycle such
that `reframe R M q one` is neither
compatible with the trivial cocycle nor represents `one`.  This is the counterexample that
justified adding the measurability hypotheses to the locked target of PR_ANALYSIS_EL2-SA-LIN; it is
kept here as a regression so that the hypotheses can never be dropped silently again.
-/

noncomputable section

namespace ImplicitAtlas.Impl.Full.XP.TerminalAnalysis.RecoveredFredholm.SectionAtlas.SectionAlgebra

open ImplicitAtlas.Full.EL ImplicitAtlas.Full.EL.SectionAtlas
open MeasureTheory Set

section Smooth

variable {Surf A B ι : Type} [TopologicalSpace Surf] [Fintype ι] [DecidableEq ι]

/-- Under `SmoothNormalizedAtlas` on both atlases the chart-change domain is open
(`ChartGeometry.isOpen_changeDomain`), hence Lebesgue measurable. -/
theorem measurableSet_changeDomain (S : ChartSystem Surf A) (T : BundleCocycle S ι)
    (hS : SmoothNormalizedAtlas S T) (R : ChartSystem Surf B) (U : BundleCocycle R ι)
    (hR : SmoothNormalizedAtlas R U) (a : A) (b : B) :
    MeasurableSet ((S.chart a).symm.trans (R.chart b)).source :=
  (ChartGeometry.isOpen_changeDomain S T hS R U hR a b).measurableSet

/-- The overlap domains of a single smooth normalized atlas are measurable. -/
theorem measurableSet_changeDomain_self (S : ChartSystem Surf A) (T : BundleCocycle S ι)
    (hS : SmoothNormalizedAtlas S T) (a a' : A) :
    MeasurableSet ((S.chart a).symm.trans (S.chart a')).source :=
  measurableSet_changeDomain S T hS S T hS a a'

/-- **Item 1 under smoothness.**  The measurability hypothesis of `reframe_compatible` is
discharged from `SmoothNormalizedAtlas R U` (only the target atlas has to be smooth). -/
theorem reframe_compatible_of_smooth (S : ChartSystem Surf A) (R : ChartSystem Surf B)
    (T : BundleCocycle S ι) (U : BundleCocycle R ι)
    (hR : SmoothNormalizedAtlas R U) (M : ChangeMatrix Surf A B ι) (q : Selector S)
    {s : SectionFamily A ι} (hs : IsCompatibleFamily S T s)
    (hcoc : ∀ (a : A) (b b' : B) (x : Surf), x ∈ (S.chart a).source → x ∈ (R.chart b).source →
      x ∈ (R.chart b').source → U.trans b b' x * M a b x = M a b' x) :
    IsCompatibleFamily R U (reframe R M q s) :=
  reframe_compatible S R T U M q hs hcoc fun b b' => measurableSet_changeDomain R U hR R U hR b b'

/-- **Item 2 under smoothness.**  The measurability hypothesis of `reframe_represents` is
discharged from `SmoothNormalizedAtlas S T` and `SmoothNormalizedAtlas R U`. -/
theorem reframe_represents_of_smooth [Fintype A] (S : ChartSystem Surf A) (R : ChartSystem Surf B)
    (T : BundleCocycle S ι) (U : BundleCocycle R ι) (hS : SmoothNormalizedAtlas S T)
    (hR : SmoothNormalizedAtlas R U) (M : ChangeMatrix Surf A B ι) (q : Selector S)
    {s : SectionFamily A ι} (hs : IsCompatibleFamily S T s)
    (hcoc : ∀ (a a' : A) (b : B) (x : Surf), x ∈ (S.chart a).source → x ∈ (S.chart a').source →
      x ∈ (R.chart b).source → M a' b x * T.trans a a' x = M a b x) :
    Represents S R M s (reframe R M q s) :=
  reframe_represents S R T U M q hs hcoc fun a b => measurableSet_changeDomain S T hS R U hR a b

end Smooth


/-!
Counterexample to the first two conjuncts of the locked target of PR_ANALYSIS_EL2-SA-LIN.
`ChartSystem` does not require the chart overlaps to be open or measurable.
-/


namespace SALinCounterexample

open MeasureTheory Metric Set
open ImplicitAtlas.Full.EL ImplicitAtlas.Full.EL.SectionAtlas

def center : PlaneCoord := EuclideanSpace.single 0 1

def rat : (Fin 2 → ℚ) →+ PlaneCoord where
  toFun q := (EuclideanSpace.equiv (Fin 2) ℝ).symm (fun i => (q i : ℝ))
  map_zero' := by
    ext i
    simp
  map_add' x y := by
    ext i
    simp

theorem rat_dense : DenseRange rat := by
  have h1 : DenseRange (fun q : Fin 2 → ℚ => fun i => (q i : ℝ)) := by
    refine Metric.denseRange_iff.2 fun x r hr => ?_
    choose q hq using fun i => Metric.denseRange_iff.1 (Rat.denseRange_cast (𝕜 := ℝ)) (x i) r hr
    exact ⟨q, (dist_pi_lt_iff hr).2 hq⟩
  exact (EuclideanSpace.equiv (Fin 2) ℝ).symm.surjective.denseRange.comp h1
    (EuclideanSpace.equiv (Fin 2) ℝ).symm.continuous

theorem exists_bad : ∃ Z : Set PlaneCoord, Z ⊆ ball center (1 / 8) ∧
    ¬ NullMeasurableSet Z volume := by
  have hrep : ∀ c : PlaneCoord ⧸ rat.range, ∃ v ∈ ball center (1 / 8),
      (QuotientAddGroup.mk v : PlaneCoord ⧸ rat.range) = c := by
    intro c
    obtain ⟨x, rfl⟩ := QuotientAddGroup.mk_surjective c
    obtain ⟨a, ha⟩ := rat_dense.exists_mem_open (s := ball (center - x) (1 / 8)) isOpen_ball
      ⟨center - x, mem_ball_self (by norm_num)⟩
    refine ⟨x + rat a, ?_, ?_⟩
    · rw [mem_ball, dist_eq_norm] at ha ⊢
      convert ha using 2
      abel
    · rw [QuotientAddGroup.eq_iff_sub_mem, add_sub_cancel_left]
      exact ⟨a, rfl⟩
  choose rep hrep1 hrep2 using hrep
  refine ⟨range rep, ?_, fun hV => ?_⟩
  · rintro _ ⟨c, rfl⟩
    exact hrep1 c
  have hmem : ∀ h ∈ rat.range, ∀ h' ∈ rat.range, ∀ x : PlaneCoord,
      -h + x ∈ range rep → -h' + x ∈ range rep → h = h' := by
    rintro h hh h' hh' x ⟨c, hc⟩ ⟨c', hc'⟩
    have hsub : rep c - rep c' = h' - h := by
      rw [hc, hc']
      abel
    have : (QuotientAddGroup.mk (rep c) : PlaneCoord ⧸ rat.range) =
        QuotientAddGroup.mk (rep c') := by
      rw [QuotientAddGroup.eq_iff_sub_mem, hsub]
      exact rat.range.sub_mem hh' hh
    rw [hrep2, hrep2] at this
    subst this
    have h0 : h' - h = 0 := by rw [← hsub, sub_self]
    exact (sub_eq_zero.1 h0).symm
  have htrans : ∀ h : PlaneCoord, volume ((fun x => -h + x) ⁻¹' range rep) =
      volume (range rep) := fun h => measure_preimage_add volume (-h) _
  have hpos : volume (range rep) ≠ 0 := by
    intro h0
    have hcount : (rat.range : Set PlaneCoord).Countable := by
      rw [AddMonoidHom.coe_range]
      exact countable_range _
    have hcover : (univ : Set PlaneCoord) =
        ⋃ h ∈ (rat.range : Set PlaneCoord), (fun x => -h + x) ⁻¹' range rep := by
      refine (eq_univ_of_forall fun x => ?_).symm
      have h1 : (QuotientAddGroup.mk (rep (QuotientAddGroup.mk x)) : PlaneCoord ⧸ rat.range) =
          QuotientAddGroup.mk x := hrep2 _
      have h2 : x - rep (QuotientAddGroup.mk x) ∈ rat.range := by
        have := QuotientAddGroup.eq_iff_sub_mem.1 h1.symm
        exact this
      refine mem_biUnion h2 ?_
      refine ⟨QuotientAddGroup.mk x, ?_⟩
      show _ = -(x - rep (QuotientAddGroup.mk x)) + x
      rw [neg_sub, sub_add_cancel]
    have : volume (univ : Set PlaneCoord) = 0 := by
      rw [hcover]
      exact (measure_biUnion_null_iff hcount).2 fun h _ => by rw [htrans, h0]
    exact (isOpen_univ.measure_pos volume univ_nonempty).ne' this
  let t : ℕ → PlaneCoord := fun n => EuclideanSpace.single 0 ((((n : ℚ) + 9)⁻¹ : ℚ) : ℝ)
  have htmem : ∀ n, t n ∈ rat.range := by
    intro n
    refine ⟨Pi.single 0 (((n : ℚ) + 9)⁻¹), ?_⟩
    ext i
    fin_cases i <;> simp [rat, t]
  have htinj : Function.Injective t := by
    intro m n h
    have := congrArg (fun v : PlaneCoord => v 0) h
    simpa [t] using this
  have htnorm : ∀ n, ‖t n‖ < 1 / 8 := by
    intro n
    have hn : (0 : ℝ) ≤ n := Nat.cast_nonneg n
    simp only [t, EuclideanSpace.norm_single, Rat.cast_inv, Rat.cast_add, Rat.cast_natCast,
      Rat.cast_ofNat, Real.norm_eq_abs]
    rw [abs_of_pos (inv_pos.2 (by linarith)), one_div]
    exact inv_strictAnti₀ (by norm_num) (by linarith)
  have hdisj : Pairwise (Function.onFun (AEDisjoint volume)
      fun n => (fun x => -t n + x) ⁻¹' range rep) := by
    intro m n hmn
    refine Disjoint.aedisjoint (disjoint_left.2 fun x hx hx' => hmn (htinj ?_))
    exact hmem _ (htmem m) _ (htmem n) x hx hx'
  have hnull : ∀ n, NullMeasurableSet ((fun x => -t n + x) ⁻¹' range rep) volume :=
    fun n => hV.preimage (measurePreserving_add_left volume (-t n)).quasiMeasurePreserving
  have hsub : (⋃ n, (fun x => -t n + x) ⁻¹' range rep) ⊆ ball center (1 / 4) := by
    refine iUnion_subset fun n x hx => ?_
    obtain ⟨c, hc⟩ := hx
    have hx' : x = rep c + t n := by
      have hc' : rep c = -t n + x := hc
      rw [hc', neg_add_eq_sub, sub_add_cancel]
    have h1 := hrep1 c
    rw [mem_ball, dist_eq_norm] at h1 ⊢
    have h2 : x - center = (rep c - center) + t n := by
      rw [hx']
      abel
    rw [h2]
    have h3 := norm_add_le (rep c - center) (t n)
    have h4 := htnorm n
    linarith
  have htop : volume (⋃ n, (fun x => -t n + x) ⁻¹' range rep) = ⊤ := by
    rw [measure_iUnion₀ hdisj hnull]
    simp only [htrans]
    exact ENNReal.tsum_const_eq_top_of_ne_zero hpos
  have := measure_mono (μ := volume) hsub
  rw [htop, top_le_iff] at this
  exact measure_ball_lt_top.ne this

def inv (y : PlaneCoord) : PlaneCoord := (‖y‖ ^ 2)⁻¹ • y

theorem norm_inv' (y : PlaneCoord) : ‖inv y‖ = ‖y‖⁻¹ := by
  by_cases h : y = 0
  · simp [inv, h]
  · have h' : ‖y‖ ≠ 0 := norm_ne_zero_iff.2 h
    rw [inv, norm_smul, norm_inv, norm_pow, norm_norm]
    field_simp
    ring

theorem inv_ne_zero' {y : PlaneCoord} (h : y ≠ 0) : inv y ≠ 0 := by
  rw [← norm_ne_zero_iff, norm_inv']
  exact _root_.inv_ne_zero (norm_ne_zero_iff.2 h)

theorem inv_inv' (y : PlaneCoord) : inv (inv y) = y := by
  by_cases h : y = 0
  · simp [inv, h]
  · have h' : ‖y‖ ≠ 0 := norm_ne_zero_iff.2 h
    have h1 : inv (inv y) = (‖inv y‖ ^ 2)⁻¹ • inv y := rfl
    rw [h1, norm_inv', inv, smul_smul]
    have h2 : ((‖y‖⁻¹) ^ 2)⁻¹ * (‖y‖ ^ 2)⁻¹ = 1 := by field_simp
    rw [h2, one_smul]

theorem continuousOn_inv' : ContinuousOn inv {y : PlaneCoord | y ≠ 0} := by
  refine ContinuousOn.smul (ContinuousOn.inv₀ (continuous_norm.pow 2).continuousOn ?_)
    continuousOn_id
  intro y hy
  exact pow_ne_zero _ (norm_ne_zero_iff.2 hy)

section

variable (Z : Set PlaneCoord)

abbrev Surf := Option PlaneCoord ⊕ Z

open Classical in
def chart0 : PartialEquiv (Surf Z) PlaneCoord where
  toFun x := match x with
    | .inl (some y) => y
    | _ => 0
  invFun y := .inl (some y)
  source := {x | ∃ y, x = .inl (some y)}
  target := univ
  map_source' _ _ := mem_univ _
  map_target' y _ := ⟨y, rfl⟩
  left_inv' := by
    rintro _ ⟨y, rfl⟩
    rfl
  right_inv' _ _ := rfl

variable (hZ : Z ⊆ ball center (1 / 8))

include hZ in
theorem norm_bad {z : PlaneCoord} (hz : z ∈ Z) : 7 / 8 ≤ ‖z‖ ∧ ‖z‖ ≤ 9 / 8 := by
  have h := hZ hz
  rw [mem_ball, dist_eq_norm] at h
  have hc : ‖center‖ = 1 := by simp [center]
  have h1 := norm_sub_norm_le center z
  have h2 := norm_sub_norm_le z center
  rw [norm_sub_rev] at h1
  constructor <;> linarith

include hZ in
theorem ne_zero_bad {z : PlaneCoord} (hz : z ∈ Z) : z ≠ 0 := by
  intro h
  have := (norm_bad Z hZ hz).1
  rw [h, norm_zero] at this
  linarith

open Classical in
def chart1 : PartialEquiv (Surf Z) PlaneCoord where
  toFun x := match x with
    | .inl none => 0
    | .inl (some y) => if y ∈ Z then 0 else inv y
    | .inr z => inv z.val
  invFun w := if w = 0 then .inl none
    else if h : inv w ∈ Z then .inr ⟨inv w, h⟩ else .inl (some (inv w))
  source := {x | x ≠ .inl (some 0) ∧ ∀ y ∈ Z, x ≠ .inl (some y)}
  target := univ
  map_source' _ _ := mem_univ _
  map_target' w _ := by
    by_cases hw : w = 0
    · simp only [hw, if_true]
      exact ⟨by simp, fun _ _ => by simp⟩
    · by_cases h : inv w ∈ Z
      · simp only [hw, if_false, dif_pos h]
        exact ⟨by simp, fun _ _ => by simp⟩
      · simp only [hw, if_false, dif_neg h]
        refine ⟨?_, fun y hy he => h ?_⟩
        · intro he
          exact inv_ne_zero' hw (Option.some.inj (Sum.inl.inj he))
        · rw [Option.some.inj (Sum.inl.inj he)]
          exact hy
  left_inv' := by
    rintro ((_ | y) | z) ⟨h0, h1⟩
    · simp
    · have hy0 : y ≠ 0 := fun h => h0 (by rw [h])
      have hyZ : y ∉ Z := fun h => h1 y h rfl
      simp only [if_neg hyZ, if_neg (inv_ne_zero' hy0), inv_inv', dif_neg hyZ]
    · have hz0 : z.val ≠ 0 := ne_zero_bad Z hZ z.2
      simp only [if_neg (inv_ne_zero' hz0), inv_inv', dif_pos z.2, Subtype.coe_eta]
  right_inv' w _ := by
    by_cases hw : w = 0
    · simp [hw]
    · by_cases h : inv w ∈ Z
      · simp only [if_neg hw, dif_pos h, inv_inv']
      · simp only [if_neg hw, dif_neg h, if_neg h, inv_inv']

def charts : Fin 2 → PartialEquiv (Surf Z) PlaneCoord := ![chart0 Z, chart1 Z hZ]

theorem source01 (y : PlaneCoord) (hy : y ∈ ((chart0 Z).symm.trans (chart1 Z hZ)).source) :
    y ≠ 0 ∧ y ∉ Z := by
  rw [PartialEquiv.trans_source] at hy
  have h : (Sum.inl (some y) : Surf Z) ∈ (chart1 Z hZ).source := hy.2
  exact ⟨fun h0 => h.1 (by rw [h0]), fun hz => h.2 y hz rfl⟩

theorem mem_source01 {y : PlaneCoord} (h0 : y ≠ 0) (hz : y ∉ Z) :
    y ∈ ((chart0 Z).symm.trans (chart1 Z hZ)).source := by
  rw [PartialEquiv.trans_source]
  refine ⟨mem_univ _, ?_, fun z hz' he => hz ?_⟩
  · intro he
    exact h0 (Option.some.inj (Sum.inl.inj he))
  · rw [Option.some.inj (Sum.inl.inj he)]
    exact hz'

open Classical in
theorem contChange (a b : Fin 2) :
    ContinuousOn (fun y => charts Z hZ b ((charts Z hZ a).symm y))
      ((charts Z hZ a).symm.trans (charts Z hZ b)).source := by
  fin_cases a <;> fin_cases b
  · exact continuousOn_id.congr fun y _ => rfl
  · refine (continuousOn_inv'.mono fun y hy => (source01 Z hZ y hy).1).congr fun y hy => ?_
    have h := (source01 Z hZ y hy).2
    show (if y ∈ Z then 0 else inv y) = inv y
    rw [if_neg h]
  · have key : ∀ w ∈ ((chart1 Z hZ).symm.trans (chart0 Z)).source,
        w ≠ 0 ∧ (chart1 Z hZ).symm w = .inl (some (inv w)) := by
      intro w hw
      rw [PartialEquiv.trans_source] at hw
      obtain ⟨y, hy⟩ := hw.2
      have hw' : (if w = 0 then (.inl none : Surf Z)
          else if h : inv w ∈ Z then .inr ⟨inv w, h⟩ else .inl (some (inv w))) =
          .inl (some y) := hy
      by_cases h0 : w = 0
      · rw [if_pos h0] at hw'
        simp at hw'
      · by_cases h : inv w ∈ Z
        · rw [if_neg h0, dif_pos h] at hw'
          simp at hw'
        · refine ⟨h0, ?_⟩
          show (if w = 0 then (.inl none : Surf Z)
            else if h : inv w ∈ Z then .inr ⟨inv w, h⟩ else .inl (some (inv w))) = _
          rw [if_neg h0, dif_neg h]
    refine (continuousOn_inv'.mono fun w hw => (key w hw).1).congr fun w hw => ?_
    show chart0 Z ((chart1 Z hZ).symm w) = inv w
    rw [(key w hw).2]
    rfl
  · exact continuousOn_id.congr fun y _ => (chart1 Z hZ).right_inv (mem_univ y)

def system : ChartSystem (Surf Z) (Fin 2) where
  chart := charts Z hZ
  isOpen_target a := by
    fin_cases a <;> exact isOpen_univ
  cover x := by
    rcases x with (_ | y) | z
    · exact ⟨1, show _ ∧ _ from ⟨by simp, fun _ _ => by simp⟩⟩
    · by_cases h : y ≠ 0 ∧ y ∉ Z
      · refine ⟨0, ?_⟩
        exact ⟨y, rfl⟩
      · exact ⟨0, ⟨y, rfl⟩⟩
    · exact ⟨1, show _ ∧ _ from ⟨by simp, fun _ _ => by simp⟩⟩
  core _ := ball 0 2
  isOpen_core _ := isOpen_ball
  relCompact_core a := by
    refine ⟨(isCompact_closedBall (0 : PlaneCoord) 2).of_isClosed_subset isClosed_closure
      closure_ball_subset_closedBall, ?_⟩
    fin_cases a <;> exact fun _ _ => mem_univ _
  core_cover x := by
    rcases x with (_ | y) | z
    · refine ⟨1, show _ ∧ _ from ⟨by simp, fun _ _ => by simp⟩, ?_⟩
      show (0 : PlaneCoord) ∈ ball (0 : PlaneCoord) 2
      exact mem_ball_self (by norm_num)
    · by_cases h : ‖y‖ < 2
      · refine ⟨0, ⟨y, rfl⟩, ?_⟩
        show y ∈ ball (0 : PlaneCoord) 2
        rwa [mem_ball_zero_iff]
      · have hyZ : y ∉ Z := fun hz => h (lt_of_le_of_lt (norm_bad Z hZ hz).2 (by norm_num))
        have hy0 : y ≠ 0 := fun h0 => h (by rw [h0, norm_zero]; norm_num)
        have hs : (Sum.inl (some y) : Surf Z) ∈ (chart1 Z hZ).source := by
          refine ⟨fun he => hy0 (Option.some.inj (Sum.inl.inj he)), fun z hz he => hyZ ?_⟩
          rw [Option.some.inj (Sum.inl.inj he)]
          exact hz
        refine ⟨1, hs, ?_⟩
        show (open Classical in if y ∈ Z then (0 : PlaneCoord) else inv y) ∈
          ball (0 : PlaneCoord) 2
        rw [if_neg hyZ, mem_ball_zero_iff, norm_inv']
        have : ‖y‖⁻¹ ≤ (2 : ℝ)⁻¹ := inv_anti₀ (by norm_num) (not_lt.1 h)
        linarith
    · refine ⟨1, show _ ∧ _ from ⟨by simp, fun _ _ => by simp⟩, ?_⟩
      show inv z.val ∈ ball (0 : PlaneCoord) 2
      rw [mem_ball_zero_iff, norm_inv']
      have : ‖z.val‖⁻¹ ≤ (7 / 8 : ℝ)⁻¹ := inv_anti₀ (by norm_num) (norm_bad Z hZ z.2).1
      norm_num at this
      linarith
  regularity := 0
  contDiffOn_change a b := by
    rw [Nat.cast_zero, contDiffOn_zero]
    exact contChange Z hZ a b

def trivialCocycle : BundleCocycle (system Z hZ) (Fin 1) where
  trans _ _ _ := 1
  trans_self _ _ _ := rfl
  trans_comp _ _ _ _ _ _ _ := mul_one 1
  contDiffOn_trans _ _ := contDiffOn_const

open Classical in
def mark (x : Surf Z) : ℝ := if x = .inl none then 1 else 0

def change : ChangeMatrix (Surf Z) (Fin 2) (Fin 2) (Fin 1) :=
  fun _ _ x => mark Z x • (1 : Matrix (Fin 1) (Fin 1) ℝ)

def one : SectionFamily (Fin 2) (Fin 1) := fun _ _ _ => 1

def sel : Selector (system Z hZ) := chooseChart (system Z hZ)

theorem reframe_one (b : Fin 2) (z : PlaneCoord) :
    reframe (system Z hZ) (change Z) (sel Z hZ) (one) b z =
      fun _ => mark Z (((system Z hZ).chart b).symm z) := by
  show (mark Z _ • (1 : Matrix (Fin 1) (Fin 1) ℝ)).mulVec (fun _ => (1 : ℝ)) = _
  rw [Matrix.smul_mulVec_assoc, Matrix.one_mulVec]
  funext i
  simp

theorem compatible_one : IsCompatibleFamily (system Z hZ) (trivialCocycle Z hZ) one := by
  intro a b
  refine Filter.Eventually.of_forall fun y => ?_
  show (fun _ => (1 : ℝ)) = (1 : Matrix (Fin 1) (Fin 1) ℝ).mulVec (fun _ => 1)
  rw [Matrix.one_mulVec]

theorem not_ae (hbad : ¬ NullMeasurableSet Z volume) :
    ¬ ∀ᵐ y ∂(volume.restrict ((chart0 Z).symm.trans (chart1 Z hZ)).source), y ∉ Z := by
  intro h
  rw [ae_iff] at h
  have hZ0 : volume.restrict ((chart0 Z).symm.trans (chart1 Z hZ)).source Z = 0 := by
    simpa only [not_not, setOf_mem_eq] using h
  obtain ⟨E, hZE, hE, hE0⟩ := exists_measurable_superset_of_null hZ0
  rw [Measure.restrict_apply hE] at hE0
  have hdiff : volume (E \ Z) = 0 := by
    have hsub : E \ Z ⊆ (E ∩ ((chart0 Z).symm.trans (chart1 Z hZ)).source) ∪ {0} := by
      rintro y ⟨hy, hyZ⟩
      by_cases h0 : y = 0
      · exact Or.inr h0
      · exact Or.inl ⟨hy, mem_source01 Z hZ h0 hyZ⟩
    exact measure_mono_null hsub (measure_union_null hE0 (measure_singleton 0))
  refine hbad (hE.nullMeasurableSet.congr ?_)
  exact (ae_eq_set.2 ⟨hdiff, by rw [diff_eq_empty.2 hZE, measure_empty]⟩)

theorem lhs_rhs {y : PlaneCoord} (hy : y ∈ Z) :
    mark Z ((chart1 Z hZ).symm ((chart1 Z hZ) ((chart0 Z).symm y))) = 1 ∧
      mark Z ((chart0 Z).symm y) = 0 := by
  classical
  have h1 : (chart1 Z hZ) ((chart0 Z).symm y) = 0 := by
    show (if y ∈ Z then (0 : PlaneCoord) else inv y) = 0
    rw [if_pos hy]
  have h2 : (chart1 Z hZ).symm 0 = .inl none := by
    show (if (0 : PlaneCoord) = 0 then (.inl none : Surf Z) else _) = _
    rw [if_pos rfl]
  refine ⟨?_, ?_⟩
  · rw [h1, h2]
    exact if_pos rfl
  · have h3 : (chart0 Z).symm y = .inl (some y) := rfl
    rw [h3]
    exact if_neg (by simp)

end

/-- The first conjunct of the locked target is false. -/
theorem not_reframe_compatible :
    ¬ (∀ (Surf A B ι : Type) [TopologicalSpace Surf] [Fintype A] [Fintype B] [Fintype ι]
      [DecidableEq ι] (S : ChartSystem Surf A) (R : ChartSystem Surf B) (T : BundleCocycle S ι)
      (U : BundleCocycle R ι) (M : ChangeMatrix Surf A B ι) (q : Selector S)
      {s : SectionFamily A ι} (_ : IsCompatibleFamily S T s)
      (_ : ∀ (a : A) (b b' : B) (x : Surf), x ∈ (S.chart a).source → x ∈ (R.chart b).source →
        x ∈ (R.chart b').source → U.trans b b' x * M a b x = M a b' x),
      IsCompatibleFamily R U (reframe R M q s)) := by
  intro H
  obtain ⟨Z, hZ, hbad⟩ := exists_bad
  letI : TopologicalSpace (Surf Z) := ⊥
  have h := H (Surf Z) (Fin 2) (Fin 2) (Fin 1) (system Z hZ) (system Z hZ) (trivialCocycle Z hZ)
    (trivialCocycle Z hZ) (change Z) (sel Z hZ) (compatible_one Z hZ)
    (fun _ _ _ _ _ _ _ => one_mul _) 0 1
  apply not_ae Z hZ hbad
  refine h.mono fun y hy hmem => ?_
  rw [reframe_one, reframe_one] at hy
  have hy' := congrFun hy 0
  have h' : (1 : Matrix (Fin 1) (Fin 1) ℝ).mulVec
      (fun _ => mark Z ((chart0 Z).symm y)) = fun _ => mark Z ((chart0 Z).symm y) :=
    Matrix.one_mulVec _
  have e1 := (lhs_rhs Z hZ hmem).1
  have e2 := (lhs_rhs Z hZ hmem).2
  have hy'' : mark Z ((chart1 Z hZ).symm ((chart1 Z hZ) ((chart0 Z).symm y))) =
      mark Z ((chart0 Z).symm y) := hy'.trans (congrFun h' 0)
  rw [e1, e2] at hy''
  exact one_ne_zero hy''

/-- The second conjunct of the locked target is false. -/
theorem not_reframe_represents :
    ¬ (∀ (Surf A B ι : Type) [TopologicalSpace Surf] [Fintype A] [Fintype B] [Fintype ι]
      [DecidableEq ι] (S : ChartSystem Surf A) (R : ChartSystem Surf B) (T : BundleCocycle S ι)
      (_ : BundleCocycle R ι) (M : ChangeMatrix Surf A B ι) (q : Selector S)
      {s : SectionFamily A ι} (_ : IsCompatibleFamily S T s)
      (_ : ∀ (a a' : A) (b : B) (x : Surf), x ∈ (S.chart a).source → x ∈ (S.chart a').source →
        x ∈ (R.chart b).source → M a' b x * T.trans a a' x = M a b x),
      Represents S R M s (reframe R M q s)) := by
  intro H
  obtain ⟨Z, hZ, hbad⟩ := exists_bad
  letI : TopologicalSpace (Surf Z) := ⊥
  have h := H (Surf Z) (Fin 2) (Fin 2) (Fin 1) (system Z hZ) (system Z hZ) (trivialCocycle Z hZ)
    (trivialCocycle Z hZ) (change Z) (sel Z hZ) (compatible_one Z hZ)
    (fun _ _ _ _ _ _ _ => mul_one _) 0 1
  apply not_ae Z hZ hbad
  refine h.mono fun y hy hmem => ?_
  rw [reframe_one] at hy
  have hy' := congrFun hy 0
  have h' : (mark Z ((chart0 Z).symm y) • (1 : Matrix (Fin 1) (Fin 1) ℝ)).mulVec
      (fun _ => (1 : ℝ)) = fun _ => mark Z ((chart0 Z).symm y) := by
    rw [Matrix.smul_mulVec_assoc, Matrix.one_mulVec]
    funext i
    simp
  have e1 := (lhs_rhs Z hZ hmem).1
  have e2 := (lhs_rhs Z hZ hmem).2
  have hy'' : mark Z ((chart1 Z hZ).symm ((chart1 Z hZ) ((chart0 Z).symm y))) =
      mark Z ((chart0 Z).symm y) := hy'.trans (congrFun h' 0)
  rw [e1, e2] at hy''
  exact one_ne_zero hy''

end SALinCounterexample
end ImplicitAtlas.Impl.Full.XP.TerminalAnalysis.RecoveredFredholm.SectionAtlas.SectionAlgebra
