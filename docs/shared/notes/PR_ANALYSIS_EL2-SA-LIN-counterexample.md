# PR_ANALYSIS_EL2-SA-LIN：锁定目标第 1、2 条合取项为假

原因：`ChartSystem`（Specs/Full/EL）不要求换图定义域 `((R.chart b).symm.trans (R.chart b')).source` 开或可测，
而 `IsCompatibleFamily` / `Represents` 是对 `volume.restrict` 该定义域的 a.e. 陈述。定义域不可测时，a.e. 条件会约束到定义域外的点。

反例：曲面取球面两图（core 为半径 2 的开球），在两个 core 的公共部分取一个不可测集 Z（Vitali 型），把 Z 中的点复制一份：
原点只属于图 0，副本只属于图 1。于是 0→1 的换图定义域是 ℝ² \ ({0} ∪ Z)。图 1 在定义域外的值可任取（此处取 0，即 ∞ 的像）。
取平凡 cocycle、s = 1、M a b x = g(x)·1（g 为 ∞ 处的指示函数），全部前提成立；两条结论在 (0,1) 上都要求 Z 可测，矛盾。
下面的 Lean 文件已在项目环境编译通过（`not_reframe_compatible`、`not_reframe_represents`）。

修复建议：给第 1 条加 `R` 的换图定义域可测（或 `SmoothNormalizedAtlas R U`），给第 2 条加 `S`–`R` 混合换图定义域可测
（或 `SmoothNormalizedAtlas S T` 与 `SmoothNormalizedAtlas R U`）。第 3 条原样为真。第二个 Lean 文件是修复版三条的完整证明（已编译通过），
可直接复用。下游 RFR / REP 卡需要能提供这个前提。

## 反例 (Counterexample.lean)

```lean
import Mathlib
import ImplicitAtlas.Specs.Full.EL.SectionAtlasComparison

/-!
Counterexample to the first two conjuncts of the locked target of PR_ANALYSIS_EL2-SA-LIN.
`ChartSystem` does not require the chart overlaps to be open or measurable.
-/

noncomputable section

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
```

## 修复版证明 (Corrected.lean)

```lean
import Mathlib
import ImplicitAtlas.Specs.Full.EL.SectionAtlasComparison

/-! The three statements of PR_ANALYSIS_EL2-SA-LIN with measurable chart overlaps. -/

noncomputable section

namespace SALinCorrected

open MeasureTheory Set
open ImplicitAtlas.Full.EL ImplicitAtlas.Full.EL.SectionAtlas

variable {Surf A B ι : Type} [Fintype A] [Fintype B] [Fintype ι] [DecidableEq ι]

theorem isOpen_overlap [TopologicalSpace Surf] (S : ChartSystem Surf A) (R : ChartSystem Surf B)
    (T : BundleCocycle S ι) (U : BundleCocycle R ι) (hS : SmoothNormalizedAtlas S T)
    (hR : SmoothNormalizedAtlas R U) (a : A) (b : B) :
    IsOpen ((S.chart a).symm.trans (R.chart b)).source := by
  rw [PartialEquiv.trans_source]
  exact (hS.1 a).2.2.isOpen_inter_preimage (S.isOpen_target a) (hR.1 b).1

theorem reframe_compatible (S : ChartSystem Surf A) (R : ChartSystem Surf B)
    (U : BundleCocycle R ι) (M : ChangeMatrix Surf A B ι) (q : Selector S)
    (s : SectionFamily A ι)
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

theorem reframe_represents (S : ChartSystem Surf A) (R : ChartSystem Surf B)
    (T : BundleCocycle S ι) (M : ChangeMatrix Surf A B ι) (q : Selector S)
    (s : SectionFamily A ι) (hs : IsCompatibleFamily S T s)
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

theorem represents_congr_left (S : ChartSystem Surf A) (R : ChartSystem Surf B)
    (M : ChangeMatrix Surf A B ι) {s s' : SectionFamily A ι} {t : SectionFamily B ι}
    (h : Represents S R M s t) (hs : SameSectionAE S s s') : Represents S R M s' t := by
  intro a b
  have hsub : ((S.chart a).symm.trans (R.chart b)).source ⊆ (S.chart a).target := by
    rw [PartialEquiv.trans_source]
    exact inter_subset_left
  filter_upwards [h a b, ae_restrict_of_ae_restrict_of_subset hsub (hs a)] with y h1 h2
  rw [h1, h2]

end SALinCorrected
```
