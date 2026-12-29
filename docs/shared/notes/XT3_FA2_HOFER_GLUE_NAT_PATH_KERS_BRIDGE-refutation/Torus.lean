import ImplicitAtlas.Impl.Full.XP.Completion.FredholmAnalysis.HoferGluing.Linear.IndexAdd.ConstOrbit
/- The flat torus, constant path, tube and coordinate calculus below are adapted from
   docs/shared/notes/XT3_FA2_HOFER_GLUE_NAT_PATH_KERS_RINV-refutation/Counterexample.lean
   (geometry only, lines 1–6, 32–1255, 1444–1583, 1607–1610 and 1763–1924).
   No right inverse hypothesis from that file is used. -/
import ImplicitAtlas.Specs.Full.EL.FloerGluingPathDeformKersSplit
import ImplicitAtlas.Impl.Full.XP.Completion.FredholmAnalysis.HoferGluing.Preglue.Basic
import ImplicitAtlas.Impl.Full.XP.Completion.FredholmAnalysis.HoferLocal.Coherence.FamilyOps
import ImplicitAtlas.Impl.Full.XP.TerminalAnalysis.RecoveredFredholm.FloerEndMap.Frame.Basic
import ImplicitAtlas.Impl.Full.XP.TerminalAnalysis.RecoveredFredholm.Elliptic.Normalization.Banach.Basic
open scoped Manifold ContDiff ENNReal BigOperators Topology Classical
open MeasureTheory Filter Set
open ImplicitAtlas.Full.AN ImplicitAtlas.Full.EL ImplicitAtlas.Full.EL.FamilyDet

noncomputable section

set_option maxHeartbeats 1600000
set_option synthInstance.maxHeartbeats 200000

namespace FixedNeckTorus

/-! ### 0. Short-circuit `T2Space` backtracking and small calculus helpers -/

attribute [-instance] Scott.topologicalSpace TotallySeparatedSpace.t2Space PriestleySpace.toT2Space DiscreteTopology.toT2Space

private def t2OfMetric {α : Type*} [MetricSpace α] : T2Space α :=
  ⟨fun x y hxy =>
    ⟨Metric.ball x (dist x y / 2), Metric.ball y (dist x y / 2),
      Metric.isOpen_ball, Metric.isOpen_ball,
      Metric.mem_ball_self (half_pos (dist_pos.mpr hxy)),
      Metric.mem_ball_self (half_pos (dist_pos.mpr hxy)),
      Set.disjoint_left.mpr fun z hzx hzy => by
        have htri := dist_triangle x z y
        rw [Metric.mem_ball, dist_comm] at hzx
        rw [Metric.mem_ball] at hzy
        linarith⟩⟩

local instance (priority := high) : T2Space ℝ := t2OfMetric
local instance (priority := high) : R1Space ℝ := T2Space.r1Space
local instance (priority := high) : T2Space (ℝ × ℝ) := t2OfMetric
local instance (priority := high) : R1Space (ℝ × ℝ) := T2Space.r1Space
local instance (priority := high) : T2Space PlaneCoord := t2OfMetric
local instance (priority := high) : R1Space PlaneCoord := T2Space.r1Space
local instance (priority := high) : T2Space (Fin 2 → ℝ) := t2OfMetric

private lemma planeCoord_norm_sq (y : PlaneCoord) : ‖y‖ ^ 2 = (y 0) ^ 2 + (y 1) ^ 2 := by
  rw [EuclideanSpace.norm_eq, Real.sq_sqrt (Finset.sum_nonneg fun _ _ => sq_nonneg _)]
  simp [Fin.sum_univ_two, Real.norm_eq_abs]

private lemma planeCoord_abs_le_norm (y : PlaneCoord) (i : Fin 2) : |y i| ≤ ‖y‖ := by
  have hsq : (y i) ^ 2 ≤ ‖y‖ ^ 2 := by
    rw [planeCoord_norm_sq]
    fin_cases i <;> dsimp <;> nlinarith [sq_nonneg (y 0), sq_nonneg (y 1)]
  nlinarith [sq_abs (y i), abs_nonneg (y i), norm_nonneg y]

private lemma young_sq (ε a b : ℝ) (hε : 0 < ε) :
    |a * b| ≤ ε * a ^ 2 + (1 / (4 * ε)) * b ^ 2 := by
  have h1 : 0 ≤ (2 * ε * a - b) ^ 2 := sq_nonneg _
  have h2 : 0 ≤ (2 * ε * a + b) ^ 2 := sq_nonneg _
  have h4 : (0 : ℝ) < 4 * ε := by linarith
  have hmul : (4 * ε) * (ε * a ^ 2 + (1 / (4 * ε)) * b ^ 2) = 4 * ε ^ 2 * a ^ 2 + b ^ 2 := by
    field_simp [ne_of_gt hε]; ring
  rw [abs_le]
  constructor
  · have : -((4 * ε) * (a * b)) ≤ (4 * ε) * (ε * a ^ 2 + (1 / (4 * ε)) * b ^ 2) := by linarith
    nlinarith
  · have : (4 * ε) * (a * b) ≤ (4 * ε) * (ε * a ^ 2 + (1 / (4 * ε)) * b ^ 2) := by linarith
    nlinarith

private lemma contDiff_iteratedDeriv_infty {α : ℝ → ℝ} (hα : ContDiff ℝ ∞ α) (n : ℕ) :
    ContDiff ℝ ∞ (iteratedDeriv n α) := by
  induction n with
  | zero => simpa [iteratedDeriv_zero] using hα
  | succ n ih =>
    rw [iteratedDeriv_succ]
    exact (contDiff_infty_iff_deriv.mp ih).2

private lemma iteratedDeriv_zero_fun (n : ℕ) (x : ℝ) :
    iteratedDeriv n (fun _ : ℝ => (0 : ℝ)) x = 0 := by
  induction n generalizing x with
  | zero => simp [iteratedDeriv_zero]
  | succ n ih =>
    rw [iteratedDeriv_succ]
    have hfun : iteratedDeriv n (fun _ : ℝ => (0 : ℝ)) = fun _ => 0 := funext ih
    rw [hfun, deriv_const]

private lemma iteratedDeriv_const_eq (c : ℝ) (n : ℕ) (x : ℝ) :
    iteratedDeriv n (fun _ : ℝ => c) x = iteratedDeriv n (fun _ : ℝ => c) 0 := by
  cases n with
  | zero => simp [iteratedDeriv_zero]
  | succ n =>
    rw [iteratedDeriv_succ']
    have hfun : deriv (fun _ : ℝ => c) = fun _ => 0 := funext fun _ => deriv_const _ c
    rw [hfun, iteratedDeriv_zero_fun, iteratedDeriv_zero_fun]

private lemma ae_ne_real (a : ℝ) : ∀ᵐ s : ℝ ∂volume, s ≠ a := by
  rw [ae_iff]
  simp

/-! ### 1. Flat 1-torus `S¹ = AddCircle 1` and 2-torus `T² = S¹ × S¹` with translation charts -/

private instance : Fact (0 < (1 : ℝ)) := ⟨one_pos⟩

private abbrev S1 : Type := AddCircle (1 : ℝ)
private abbrev T2 : Type := S1 × S1

private def q1 : ℝ → S1 := QuotientAddGroup.mk
private def q2 : ℝ × ℝ → T2 := fun z => (q1 z.1, q1 z.2)

private lemma q1_eq_iff (x y : ℝ) : q1 x = q1 y ↔ ∃ n : ℤ, y - x = (n : ℝ) := by
  change (x : AddCircle (1 : ℝ)) = (y : AddCircle (1 : ℝ)) ↔ _
  rw [QuotientAddGroup.eq]
  constructor
  · rintro ⟨n, hn⟩
    refine ⟨n, ?_⟩
    simpa [zsmul_eq_mul, sub_eq_add_neg, add_comm] using hn.symm
  · rintro ⟨n, hn⟩
    refine ⟨n, ?_⟩
    simpa [zsmul_eq_mul, sub_eq_add_neg, add_comm] using hn.symm

private lemma q1_add_int (x : ℝ) (n : ℤ) : q1 (x + (n : ℝ)) = q1 x := by
  symm
  rw [q1_eq_iff]
  exact ⟨n, by ring⟩

private lemma q1_injOn_Ioo (c : ℝ) : Set.InjOn q1 (Set.Ioo (c - 1 / 4) (c + 1 / 4)) := by
  intro x hx y hy hxy
  obtain ⟨n, hn⟩ := (q1_eq_iff x y).mp hxy
  have hlt1 : (-1 : ℝ) < (n : ℝ) := by linarith [hx.1, hx.2, hy.1, hy.2, hn]
  have hlt2 : (n : ℝ) < (1 : ℝ) := by linarith [hx.1, hx.2, hy.1, hy.2, hn]
  have hn1 : (-1 : ℤ) < n := by exact_mod_cast hlt1
  have hn2 : n < (1 : ℤ) := by exact_mod_cast hlt2
  have hn0 : n = 0 := by omega
  rw [hn0, Int.cast_zero] at hn
  linarith

private lemma isOpenMap_q1 : IsOpenMap q1 := by
  intro U hU
  rw [isOpen_coinduced]
  change IsOpen (q1 ⁻¹' (q1 '' U))
  have hpre : q1 ⁻¹' (q1 '' U) = ⋃ n : ℤ, (fun x : ℝ => x - (n : ℝ)) '' U := by
    ext x
    simp only [mem_preimage, mem_image, mem_iUnion]
    constructor
    · rintro ⟨y, hy, hyx⟩
      obtain ⟨n, hn⟩ := (q1_eq_iff y x).mp hyx
      exact ⟨-n, y, hy, by push_cast; linarith⟩
    · rintro ⟨n, y, hy, rfl⟩
      refine ⟨y, hy, ?_⟩
      rw [q1_eq_iff]
      exact ⟨-n, by push_cast; ring⟩
  rw [hpre]
  refine isOpen_iUnion fun n => ?_
  have heq : (fun x : ℝ => x - (n : ℝ)) '' U = (Homeomorph.subRight (n : ℝ)) '' U := rfl
  rw [heq]
  exact (Homeomorph.subRight (n : ℝ)).isOpenMap U hU

private def s1Chart (c : ℝ) : PartialHomeomorph S1 ℝ where
  toFun z := @dite ℝ (z ∈ q1 '' Set.Ioo (c - 1 / 4) (c + 1 / 4)) (Classical.propDecidable _)
    (fun hz => Classical.choose hz) (fun _ => 0)
  invFun := q1
  source := q1 '' Set.Ioo (c - 1 / 4) (c + 1 / 4)
  target := Set.Ioo (c - 1 / 4) (c + 1 / 4)
  map_source' z hz := by
    simp only [dif_pos hz]
    exact (Classical.choose_spec hz).1
  map_target' x hx := ⟨x, hx, rfl⟩
  left_inv' z hz := by
    simp only [dif_pos hz]
    exact (Classical.choose_spec hz).2
  right_inv' x hx := by
    have hmem : q1 x ∈ q1 '' Set.Ioo (c - 1 / 4) (c + 1 / 4) := ⟨x, hx, rfl⟩
    simp only [dif_pos hmem]
    exact q1_injOn_Ioo c (Classical.choose_spec hmem).1 hx (Classical.choose_spec hmem).2
  open_source := isOpenMap_q1 _ isOpen_Ioo
  open_target := isOpen_Ioo
  continuousOn_toFun := by
    rw [continuousOn_iff_continuous_restrict]
    rw [continuous_def]
    intro V hV
    rw [isOpen_induced_iff]
    refine ⟨q1 '' (Set.Ioo (c - 1 / 4) (c + 1 / 4) ∩ V),
      isOpenMap_q1 _ (isOpen_Ioo.inter hV), ?_⟩
    ext ⟨z, hz⟩
    have hz' : z ∈ q1 '' Set.Ioo (c - 1 / 4) (c + 1 / 4) := hz
    change z ∈ q1 '' (Set.Ioo (c - 1 / 4) (c + 1 / 4) ∩ V) ↔
      (if h : z ∈ q1 '' Set.Ioo (c - 1 / 4) (c + 1 / 4) then Classical.choose h else 0) ∈ V
    rw [dif_pos hz']
    simp only [mem_image, mem_inter_iff]
    constructor
    · rintro ⟨x, ⟨hx, hxV⟩, hxz⟩
      have heq : Classical.choose hz' = x :=
        q1_injOn_Ioo c (Classical.choose_spec hz').1 hx ((Classical.choose_spec hz').2.trans hxz.symm)
      rw [heq]
      exact hxV
    · intro hV'
      exact ⟨Classical.choose hz', ⟨(Classical.choose_spec hz').1, hV'⟩, (Classical.choose_spec hz').2⟩
  continuousOn_invFun := QuotientAddGroup.continuous_mk.continuousOn

private lemma t2Space_S1 : T2Space S1 := by
  constructor
  intro z w hzw
  let x : ℝ := Quotient.out z
  let y : ℝ := Quotient.out w
  have hx : q1 x = z := Quotient.out_eq z
  have hy : q1 y = w := Quotient.out_eq w
  let k : ℤ := round (y - x)
  have hne : y - x ≠ (k : ℝ) := fun heq =>
    hzw (by rw [← hx, ← hy]; exact (q1_eq_iff x y).mpr ⟨k, heq⟩)
  have hdiff : |(y - x) - (k : ℝ)| ≤ 1 / 2 := abs_sub_round (y - x)
  let δ : ℝ := min (1 / 8) (|(y - x) - (k : ℝ)| / 3)
  have hδ : 0 < δ := lt_min (by norm_num) (div_pos (abs_pos.mpr (sub_ne_zero.mpr hne)) (by norm_num))
  refine ⟨q1 '' Set.Ioo (x - δ) (x + δ), q1 '' Set.Ioo (y - δ) (y + δ),
    isOpenMap_q1 _ isOpen_Ioo, isOpenMap_q1 _ isOpen_Ioo,
    ⟨x, ⟨by linarith, by linarith⟩, hx⟩, ⟨y, ⟨by linarith, by linarith⟩, hy⟩, ?_⟩
  rw [Set.disjoint_left]
  rintro _ ⟨a, ha, rfl⟩ ⟨b, hb, hba⟩
  obtain ⟨m, hm⟩ := (q1_eq_iff a b).mp hba.symm
  have h1 : |(m : ℝ) - (y - x)| < 2 * δ := by
    rw [← hm, abs_lt]
    constructor <;> linarith [ha.1, ha.2, hb.1, hb.2]
  have h2 : δ ≤ 1 / 8 := min_le_left _ _
  have h3 : δ ≤ |(y - x) - (k : ℝ)| / 3 := min_le_right _ _
  by_cases hmk : m = k
  · rw [hmk, abs_sub_comm] at h1
    linarith
  · have hge1 : (1 : ℝ) ≤ |(m : ℝ) - (k : ℝ)| := by
      have : (1 : ℤ) ≤ |m - k| := Int.one_le_abs (sub_ne_zero.mpr hmk)
      exact_mod_cast this
    have htri : |(m : ℝ) - (k : ℝ)| ≤ |(m : ℝ) - (y - x)| + |(y - x) - (k : ℝ)| := by
      have : (m : ℝ) - (k : ℝ) = ((m : ℝ) - (y - x)) + ((y - x) - (k : ℝ)) := by ring
      rw [this]; exact abs_add_le _ _
    linarith

local instance (priority := high) : T2Space S1 := t2Space_S1
local instance (priority := high) : T2Space T2 := Prod.t2Space

private lemma s1Chart_apply_q1 (c x : ℝ) (hx : x ∈ Set.Ioo (c - 1 / 4) (c + 1 / 4)) :
    s1Chart c (q1 x) = x :=
  (s1Chart c).right_inv hx

private lemma s1Chart_trans_eventually_add (a b x : ℝ)
    (hx : x ∈ ((s1Chart a).symm.trans (s1Chart b)).source) :
    ∃ n : ℤ, ∀ᶠ t in 𝓝 x, ((s1Chart a).symm.trans (s1Chart b)) t = t + (n : ℝ) := by
  have hx_a : x ∈ Set.Ioo (a - 1 / 4) (a + 1 / 4) := hx.1
  have hqx_b : q1 x ∈ (s1Chart b).source := hx.2
  set y := s1Chart b (q1 x)
  have hy_b : y ∈ Set.Ioo (b - 1 / 4) (b + 1 / 4) := (s1Chart b).map_source hqx_b
  have hqy : q1 y = q1 x := (s1Chart b).left_inv hqx_b
  obtain ⟨n, hn⟩ := (q1_eq_iff x y).mp hqy.symm
  refine ⟨n, ?_⟩
  have hopen : IsOpen (Set.Ioo (a - 1 / 4) (a + 1 / 4) ∩
      (fun t : ℝ => t + (n : ℝ)) ⁻¹' Set.Ioo (b - 1 / 4) (b + 1 / 4)) :=
    isOpen_Ioo.inter (isOpen_Ioo.preimage (continuous_id.add continuous_const))
  have hx_mem : x ∈ Set.Ioo (a - 1 / 4) (a + 1 / 4) ∩
      (fun t : ℝ => t + (n : ℝ)) ⁻¹' Set.Ioo (b - 1 / 4) (b + 1 / 4) := by
    refine ⟨hx_a, ?_⟩
    show x + (n : ℝ) ∈ Set.Ioo (b - 1 / 4) (b + 1 / 4)
    have : x + (n : ℝ) = y := by linarith
    rwa [this]
  filter_upwards [hopen.mem_nhds hx_mem] with t ht
  change s1Chart b (q1 t) = t + (n : ℝ)
  rw [← q1_add_int t n, s1Chart_apply_q1 b (t + (n : ℝ)) ht.2]

private def t2Chart (c : ℝ × ℝ) : PartialHomeomorph T2 (ℝ × ℝ) :=
  (s1Chart c.1).prod (s1Chart c.2)

private lemma t2Chart_apply_q2 (c v : ℝ × ℝ)
    (hv1 : v.1 ∈ Set.Ioo (c.1 - 1 / 4) (c.1 + 1 / 4))
    (hv2 : v.2 ∈ Set.Ioo (c.2 - 1 / 4) (c.2 + 1 / 4)) :
    t2Chart c (q2 v) = v :=
  Prod.ext (s1Chart_apply_q1 c.1 v.1 hv1) (s1Chart_apply_q1 c.2 v.2 hv2)

private lemma t2Chart_trans_eventually_add (a b z : ℝ × ℝ)
    (hz : z ∈ ((t2Chart a).symm.trans (t2Chart b)).source) :
    ∃ n : ℤ × ℤ, ∀ᶠ w in 𝓝 z,
      ((t2Chart a).symm.trans (t2Chart b)) w = w + ((n.1 : ℝ), (n.2 : ℝ)) := by
  have hz1 : z.1 ∈ ((s1Chart a.1).symm.trans (s1Chart b.1)).source := ⟨hz.1.1, hz.2.1⟩
  have hz2 : z.2 ∈ ((s1Chart a.2).symm.trans (s1Chart b.2)).source := ⟨hz.1.2, hz.2.2⟩
  obtain ⟨n1, hn1⟩ := s1Chart_trans_eventually_add a.1 b.1 z.1 hz1
  obtain ⟨n2, hn2⟩ := s1Chart_trans_eventually_add a.2 b.2 z.2 hz2
  refine ⟨(n1, n2), ?_⟩
  have h1 : ∀ᶠ w : ℝ × ℝ in 𝓝 z, ((s1Chart a.1).symm.trans (s1Chart b.1)) w.1 = w.1 + (n1 : ℝ) :=
    continuous_fst.continuousAt.eventually hn1
  have h2 : ∀ᶠ w : ℝ × ℝ in 𝓝 z, ((s1Chart a.2).symm.trans (s1Chart b.2)) w.2 = w.2 + (n2 : ℝ) :=
    continuous_snd.continuousAt.eventually hn2
  filter_upwards [h1, h2] with w hw1 hw2
  exact Prod.ext hw1 hw2

private def t2ChartedSpace : ChartedSpace (ℝ × ℝ) T2 where
  atlas := Set.range t2Chart
  chartAt p := t2Chart (Quotient.out p.1, Quotient.out p.2)
  mem_chart_source p := by
    refine ⟨⟨Quotient.out p.1, ⟨by linarith, by linarith⟩, Quotient.out_eq p.1⟩,
            ⟨Quotient.out p.2, ⟨by linarith, by linarith⟩, Quotient.out_eq p.2⟩⟩
  chart_mem_atlas p := ⟨(Quotient.out p.1, Quotient.out p.2), rfl⟩

attribute [local instance] t2ChartedSpace

private lemma t2_hasGroupoid : HasGroupoid T2 (contDiffGroupoid ∞ 𝓘(ℝ, ℝ × ℝ)) where
  compatible := by
    rintro e e' ⟨a, rfl⟩ ⟨b, rfl⟩
    refine ⟨?_, ?_⟩
    · intro z hz
      have hz' : z ∈ ((t2Chart a).symm.trans (t2Chart b)).source := by
        simpa [modelWithCornersSelf_coe] using hz
      obtain ⟨n, hn⟩ := t2Chart_trans_eventually_add a b z hz'
      exact ((contDiffAt_id.add contDiffAt_const).congr_of_eventuallyEq hn).contDiffWithinAt
    · intro z hz
      have hz' : z ∈ ((t2Chart b).symm.trans (t2Chart a)).source := by
        simpa [modelWithCornersSelf_coe] using hz
      obtain ⟨n, hn⟩ := t2Chart_trans_eventually_add b a z hz'
      exact ((contDiffAt_id.add contDiffAt_const).congr_of_eventuallyEq hn).contDiffWithinAt

private lemma t2_isManifold : IsManifold 𝓘(ℝ, ℝ × ℝ) ∞ T2 :=
  @IsManifold.mk _ _ _ _ _ _ _ _ _ _ _ _ t2_hasGroupoid

private lemma t2_trans_fderivWithin_id (a b z : ℝ × ℝ)
    (hz : z ∈ ((t2Chart a).symm.trans (t2Chart b)).source) :
    fderivWithin ℝ ((t2Chart a).symm.trans (t2Chart b)) Set.univ z =
      ContinuousLinearMap.id ℝ (ℝ × ℝ) := by
  obtain ⟨n, hn⟩ := t2Chart_trans_eventually_add a b z hz
  rw [fderivWithin_univ, Filter.EventuallyEq.fderiv_eq hn]
  have hadd : HasFDerivAt (fun w : ℝ × ℝ => w + ((n.1 : ℝ), (n.2 : ℝ)))
      (ContinuousLinearMap.id ℝ (ℝ × ℝ)) z := by
    simpa using (hasFDerivAt_id z).add (hasFDerivAt_const ((n.1 : ℝ), (n.2 : ℝ)) z)
  exact hadd.fderiv

private lemma t2_chartAt_trans_fderivWithin_id (x y : T2) (z : ℝ × ℝ)
    (hz : z ∈ ((chartAt (ℝ × ℝ) x).symm.trans (chartAt (ℝ × ℝ) y)).source) :
    fderivWithin ℝ ((chartAt (ℝ × ℝ) x).symm.trans (chartAt (ℝ × ℝ) y)) Set.univ z =
      ContinuousLinearMap.id ℝ (ℝ × ℝ) :=
  t2_trans_fderivWithin_id _ _ z hz

private lemma t2_mfderivWithin_extChartAt_symm (x : T2) {y : ℝ × ℝ}
    (hy : y ∈ (extChartAt 𝓘(ℝ, ℝ × ℝ) x).target) :
    mfderivWithin 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, ℝ × ℝ) (extChartAt 𝓘(ℝ, ℝ × ℝ) x).symm
      (extChartAt 𝓘(ℝ, ℝ × ℝ) x).target y = ContinuousLinearMap.id ℝ (ℝ × ℝ) := by
  haveI := t2_isManifold
  let a : ℝ × ℝ := (Quotient.out x.1, Quotient.out x.2)
  have htgt : (extChartAt 𝓘(ℝ, ℝ × ℝ) x).target = (t2Chart a).target := by
    rw [extChartAt_target]
    ext w
    simp only [modelWithCornersSelf_coe, modelWithCornersSelf_coe_symm, Set.preimage_id,
      Set.range_id, Set.inter_univ]
    rfl
  have hy_a : y ∈ (t2Chart a).target := htgt ▸ hy
  let p : T2 := (extChartAt 𝓘(ℝ, ℝ × ℝ) x).symm y
  let b : ℝ × ℝ := (Quotient.out p.1, Quotient.out p.2)
  have hz : y ∈ ((t2Chart a).symm.trans (t2Chart b)).source :=
    ⟨hy_a, mem_chart_source (ℝ × ℝ) p⟩
  obtain ⟨n, hn⟩ := t2Chart_trans_eventually_add a b y hz
  have hopen : IsOpen (extChartAt 𝓘(ℝ, ℝ × ℝ) x).target := htgt ▸ (t2Chart a).open_target
  have hwr : writtenInExtChartAt 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, ℝ × ℝ) y
      (extChartAt 𝓘(ℝ, ℝ × ℝ) x).symm =ᶠ[𝓝 y]
      fun w : ℝ × ℝ => w + ((n.1 : ℝ), (n.2 : ℝ)) := hn
  have hdiff : MDifferentiableWithinAt 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, ℝ × ℝ)
      (extChartAt 𝓘(ℝ, ℝ × ℝ) x).symm (extChartAt 𝓘(ℝ, ℝ × ℝ) x).target y := by
    rw [mdifferentiableWithinAt_iff]
    refine ⟨?_, ?_⟩
    · simpa [extChartAt, chartAt, a] using (t2Chart a).continuousOn_invFun.continuousWithinAt hy_a
    · exact ((differentiableAt_id.add (differentiableAt_const _)).congr_of_eventuallyEq
        hwr).differentiableWithinAt
  rw [mfderivWithin, if_pos hdiff]
  have hpre : (extChartAt 𝓘(ℝ, ℝ × ℝ) y).symm ⁻¹' (extChartAt 𝓘(ℝ, ℝ × ℝ) x).target ∩
      Set.range (𝓘(ℝ, ℝ × ℝ)) = (extChartAt 𝓘(ℝ, ℝ × ℝ) x).target := by
    ext w; simp [extChartAt]
  change fderivWithin ℝ (writtenInExtChartAt 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, ℝ × ℝ) y
      (extChartAt 𝓘(ℝ, ℝ × ℝ) x).symm)
    ((extChartAt 𝓘(ℝ, ℝ × ℝ) y).symm ⁻¹' (extChartAt 𝓘(ℝ, ℝ × ℝ) x).target ∩
      Set.range (𝓘(ℝ, ℝ × ℝ))) y = ContinuousLinearMap.id ℝ (ℝ × ℝ)
  rw [hpre, fderivWithin_of_isOpen hopen hy, Filter.EventuallyEq.fderiv_eq hwr]
  have hadd : HasFDerivAt (fun w : ℝ × ℝ => w + ((n.1 : ℝ), (n.2 : ℝ)))
      (ContinuousLinearMap.id ℝ (ℝ × ℝ)) y := by
    simpa using (hasFDerivAt_id y).add (hasFDerivAt_const ((n.1 : ℝ), (n.2 : ℝ)) y)
  exact hadd.fderiv

/-! ### 2. Standard symplectic structure, almost complex structure, and `FloerTarget` on `T²` -/

private def stdOmegaBilin : LinearMap.BilinForm ℝ (ℝ × ℝ) :=
  LinearMap.mk₂ ℝ (fun v w : ℝ × ℝ => v.1 * w.2 - v.2 * w.1)
    (fun v₁ v₂ w => by simp only [Prod.fst_add, Prod.snd_add]; ring)
    (fun c v w => by simp only [Prod.smul_fst, Prod.smul_snd, smul_eq_mul]; ring)
    (fun v w₁ w₂ => by simp only [Prod.fst_add, Prod.snd_add]; ring)
    (fun c v w => by simp only [Prod.smul_fst, Prod.smul_snd, smul_eq_mul]; ring)

private def torusSymplectic : SymplecticStructure 𝓘(ℝ, ℝ × ℝ) T2 where
  manifold := t2_isManifold
  finite := inferInstance
  omega _ := stdOmegaBilin
  skew _ v w := by
    change v.1 * w.2 - v.2 * w.1 = -(w.1 * v.2 - w.2 * v.1)
    ring
  nondegenerate _ v hv := by
    have h1 := hv ((0 : ℝ), (1 : ℝ))
    have h2 := hv ((1 : ℝ), (0 : ℝ))
    change v.1 * 1 - v.2 * 0 = 0 at h1
    change v.1 * 0 - v.2 * 1 = 0 at h2
    have hv1 : v.1 = 0 := by linarith
    have hv2 : v.2 = 0 := by linarith
    exact Prod.ext hv1 hv2
  smooth x v w := by
    have hconst : ∀ y ∈ (extChartAt 𝓘(ℝ, ℝ × ℝ) x).target,
        chartTwoForm 𝓘(ℝ, ℝ × ℝ) T2 (fun _ => stdOmegaBilin) x y v w =
          v.1 * w.2 - v.2 * w.1 := by
      intro y hy
      simp only [chartTwoForm, t2_mfderivWithin_extChartAt_symm x hy,
        ContinuousLinearMap.id_apply]
      rfl
    exact contDiffOn_const.congr hconst
  closed x y hy u v w := by
    have hconst : ∀ a b : ℝ × ℝ,
        EqOn (fun z => chartTwoForm 𝓘(ℝ, ℝ × ℝ) T2 (fun _ => stdOmegaBilin) x z a b)
          (fun _ => a.1 * b.2 - a.2 * b.1) (extChartAt 𝓘(ℝ, ℝ × ℝ) x).target := by
      intro a b z hz
      simp only [chartTwoForm, t2_mfderivWithin_extChartAt_symm x hz,
        ContinuousLinearMap.id_apply]
      rfl
    have hfd : ∀ a b c : ℝ × ℝ,
        fderivWithin ℝ (fun z => chartTwoForm 𝓘(ℝ, ℝ × ℝ) T2 (fun _ => stdOmegaBilin) x z a b)
          (extChartAt 𝓘(ℝ, ℝ × ℝ) x).target y c = 0 := by
      intro a b c
      rw [fderivWithin_congr (hconst a b) (hconst a b hy),
        fderivWithin_const_apply, ContinuousLinearMap.zero_apply]
    simp only [extDeriv, hfd, add_zero]

private abbrev torusTarget : FloerTarget where
  E := ℝ × ℝ
  B := ℝ × ℝ
  I := 𝓘(ℝ, ℝ × ℝ)
  boundaryless := by ext x; simp
  M := T2
  hausdorff := Prod.t2Space
  compact := inferInstance
  σ := torusSymplectic

private def j0CLM : (ℝ × ℝ) →L[ℝ] (ℝ × ℝ) :=
  (-ContinuousLinearMap.snd ℝ ℝ ℝ).prod (ContinuousLinearMap.fst ℝ ℝ ℝ)

private def torusJ : AlmostComplexStructure torusTarget.I torusTarget.M where
  manifold := torusTarget.σ.manifold
  finite := torusTarget.σ.finite
  endo _ := j0CLM
  sq _ v := by
    change j0CLM (j0CLM v) = -v
    rcases v with ⟨v1, v2⟩
    change (-v1, -v2) = -(v1, v2)
    rfl
  smooth Y hY := by
    haveI := t2_isManifold
    change ContMDiff 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, ℝ × ℝ).tangent ∞
      (fun x : T2 => (⟨x, j0CLM (Y x)⟩ : TangentBundle 𝓘(ℝ, ℝ × ℝ) T2))
    intro x₀
    have hY0 : ContMDiffAt 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, ℝ × ℝ).tangent ∞
        (fun x : T2 => (⟨x, Y x⟩ : TangentBundle 𝓘(ℝ, ℝ × ℝ) T2)) x₀ :=
      hY.contMDiffAt
    rw [contMDiffAt_iff] at hY0 ⊢
    refine ⟨?_, ?_⟩
    · let e := trivializationAt (ℝ × ℝ) (TangentSpace 𝓘(ℝ, ℝ × ℝ)) x₀
      have hopen : IsOpen e.baseSet := e.open_baseSet
      have hx₀ : x₀ ∈ e.baseSet := mem_baseSet_trivializationAt _ _ x₀
      have he_eq : ∀ x ∈ e.baseSet,
          e ⟨x, j0CLM (Y x)⟩ = (x, j0CLM (e ⟨x, Y x⟩).2) := by
        intro x hx
        have hsrc : chartAt (ℝ × ℝ) x x ∈
            ((chartAt (ℝ × ℝ) x).symm.trans (chartAt (ℝ × ℝ) x₀)).source := by
          refine ⟨(chartAt (ℝ × ℝ) x).map_source (mem_chart_source _ x), ?_⟩
          simpa [PartialHomeomorph.left_inv _ (mem_chart_source _ x)] using hx
        refine Prod.ext rfl ?_
        change (fderivWithin ℝ ((chartAt (ℝ × ℝ) x).symm.trans (chartAt (ℝ × ℝ) x₀))
          (Set.range 𝓘(ℝ, ℝ × ℝ)) (chartAt (ℝ × ℝ) x x)) (j0CLM (Y x)) =
          j0CLM ((fderivWithin ℝ ((chartAt (ℝ × ℝ) x).symm.trans (chartAt (ℝ × ℝ) x₀))
            (Set.range 𝓘(ℝ, ℝ × ℝ)) (chartAt (ℝ × ℝ) x x)) (Y x))
        rw [show Set.range 𝓘(ℝ, ℝ × ℝ) = Set.univ by ext; simp,
          t2_chartAt_trans_fderivWithin_id _ _ _ hsrc]
        simp
      have h1 : ContinuousAt (fun x : T2 => e ⟨x, Y x⟩) x₀ :=
        (e.continuousOn.continuousAt (e.open_source.mem_nhds
          (by simpa [e.source_eq] using hx₀))).comp hY0.1
      have h2 : ContinuousAt (fun x : T2 => (x, j0CLM (e ⟨x, Y x⟩).2)) x₀ :=
        continuousAt_id.prod (j0CLM.continuous.continuousAt.comp
          (continuous_snd.continuousAt.comp h1))
      have h3 : (fun x : T2 => e ⟨x, j0CLM (Y x)⟩) =ᶠ[𝓝 x₀]
          fun x : T2 => (x, j0CLM (e ⟨x, Y x⟩).2) := by
        filter_upwards [hopen.mem_nhds hx₀] with x hx using he_eq x hx
      have h4 : ContinuousAt (fun x : T2 => e ⟨x, j0CLM (Y x)⟩) x₀ := h2.congr h3.symm
      have hinv : ContinuousAt e.toPartialHomeomorph.symm
          ((fun x : T2 => e ⟨x, j0CLM (Y x)⟩) x₀) :=
        e.toPartialHomeomorph.continuousOn_symm.continuousAt (e.open_target.mem_nhds
          (e.map_source (x := (⟨x₀, j0CLM (Y x₀)⟩ : TangentBundle 𝓘(ℝ, ℝ × ℝ) T2))
            (by simpa [e.source_eq] using hx₀)))
      refine (ContinuousAt.comp (f := fun x : T2 => e ⟨x, j0CLM (Y x)⟩) hinv h4).congr ?_
      filter_upwards [hopen.mem_nhds hx₀] with x hx
      exact e.toPartialHomeomorph.left_inv (by simpa [e.source_eq] using hx)
    · have hmap : ContDiff ℝ ∞ (fun p : (ℝ × ℝ) × (ℝ × ℝ) => (p.1, j0CLM p.2)) :=
        contDiff_fst.prod (j0CLM.contDiff.comp contDiff_snd)
      have hcomp := (hmap.contDiffWithinAt (s := Set.univ)).comp _ hY0.2 (Set.mapsTo_univ _ _)
      have htgt_eq : (extChartAt 𝓘(ℝ, ℝ × ℝ) x₀).target = (chartAt (ℝ × ℝ) x₀).target := by
        rw [extChartAt_target]; ext w; simp
      have hopen : IsOpen (extChartAt 𝓘(ℝ, ℝ × ℝ) x₀).target :=
        htgt_eq ▸ (chartAt (ℝ × ℝ) x₀).open_target
      have hx₀_t : extChartAt 𝓘(ℝ, ℝ × ℝ) x₀ x₀ ∈ (extChartAt 𝓘(ℝ, ℝ × ℝ) x₀).target :=
        mem_extChartAt_target x₀
      have hpt : ∀ z ∈ (extChartAt 𝓘(ℝ, ℝ × ℝ) x₀).target,
          ((extChartAt 𝓘(ℝ, ℝ × ℝ).tangent ⟨x₀, j0CLM (Y x₀)⟩) ∘
            (fun x : T2 => (⟨x, j0CLM (Y x)⟩ : TangentBundle 𝓘(ℝ, ℝ × ℝ) T2)) ∘
            (extChartAt 𝓘(ℝ, ℝ × ℝ) x₀).symm) z =
          ((fun p : (ℝ × ℝ) × (ℝ × ℝ) => (p.1, j0CLM p.2)) ∘
            (extChartAt 𝓘(ℝ, ℝ × ℝ).tangent ⟨x₀, Y x₀⟩) ∘
            (fun x : T2 => (⟨x, Y x⟩ : TangentBundle 𝓘(ℝ, ℝ × ℝ) T2)) ∘
            (extChartAt 𝓘(ℝ, ℝ × ℝ) x₀).symm) z := by
        intro z hz
        let x := (extChartAt 𝓘(ℝ, ℝ × ℝ) x₀).symm z
        have hz' : z ∈ (chartAt (ℝ × ℝ) x₀).target := htgt_eq ▸ hz
        have hx : x ∈ (chartAt (ℝ × ℝ) x₀).source := (chartAt (ℝ × ℝ) x₀).map_target hz'
        have hsrc : chartAt (ℝ × ℝ) x x ∈
            ((chartAt (ℝ × ℝ) x).symm.trans (chartAt (ℝ × ℝ) x₀)).source := by
          refine ⟨(chartAt (ℝ × ℝ) x).map_source (mem_chart_source _ x), ?_⟩
          simpa [PartialHomeomorph.left_inv _ (mem_chart_source _ x)] using hx
        change (extChartAt 𝓘(ℝ, ℝ × ℝ) x₀ x,
          (fderivWithin ℝ ((chartAt (ℝ × ℝ) x).symm.trans (chartAt (ℝ × ℝ) x₀))
            (Set.range 𝓘(ℝ, ℝ × ℝ)) (chartAt (ℝ × ℝ) x x)) (j0CLM (Y x))) =
          (extChartAt 𝓘(ℝ, ℝ × ℝ) x₀ x,
            j0CLM ((fderivWithin ℝ ((chartAt (ℝ × ℝ) x).symm.trans (chartAt (ℝ × ℝ) x₀))
              (Set.range 𝓘(ℝ, ℝ × ℝ)) (chartAt (ℝ × ℝ) x x)) (Y x)))
        rw [show Set.range 𝓘(ℝ, ℝ × ℝ) = Set.univ by ext; simp,
          t2_chartAt_trans_fderivWithin_id _ _ _ hsrc]
        simp
      refine hcomp.congr_of_eventuallyEq ?_ (hpt _ hx₀_t)
      filter_upwards [nhdsWithin_le_nhds (hopen.mem_nhds hx₀_t)] with z hz using hpt z hz

private lemma torusJ_compatible : torusTarget.σ.IsCompatibleWith torusJ := by
  refine ⟨?_, ?_⟩
  · intro _ v hv
    have hv' : (v : ℝ × ℝ) ≠ (0, 0) := hv
    change (v : ℝ × ℝ).1 * (v : ℝ × ℝ).1 - (v : ℝ × ℝ).2 * (-(v : ℝ × ℝ).2) > 0
    have : (v : ℝ × ℝ).1 ≠ 0 ∨ (v : ℝ × ℝ).2 ≠ 0 := by
      by_contra h; push_neg at h; exact hv' (Prod.ext h.1 h.2)
    rcases this with h1 | h2
    · nlinarith [sq_pos_of_ne_zero h1, sq_nonneg (v : ℝ × ℝ).2]
    · nlinarith [sq_pos_of_ne_zero h2, sq_nonneg (v : ℝ × ℝ).1]
  · intro _ v w
    change (-(v : ℝ × ℝ).2) * (w : ℝ × ℝ).1 - (v : ℝ × ℝ).1 * (-(w : ℝ × ℝ).2) =
      (v : ℝ × ℝ).1 * (w : ℝ × ℝ).2 - (v : ℝ × ℝ).2 * (w : ℝ × ℝ).1
    ring

/-! ### 3. Constant nondegenerate orbit `torusEnd : FloerEnd torusTarget` -/

private def z0 : T2 := (0, 0)

private def bump1D (x : ℝ) : ℝ :=
  Real.smoothTransition (6 - 30 * x) * Real.smoothTransition (6 + 30 * x)

private lemma contDiff_bump1D : ContDiff ℝ ∞ bump1D :=
  (Real.smoothTransition.contDiff.comp (contDiff_const.sub (contDiff_const.mul contDiff_id))).mul
    (Real.smoothTransition.contDiff.comp (contDiff_const.add (contDiff_const.mul contDiff_id)))

private lemma bump1D_eq_one {x : ℝ} (hx : |x| ≤ 1 / 6) : bump1D x = 1 := by
  rw [abs_le] at hx
  simp only [bump1D,
    Real.smoothTransition.one_of_one_le (by linarith : (1 : ℝ) ≤ 6 - 30 * x),
    Real.smoothTransition.one_of_one_le (by linarith : (1 : ℝ) ≤ 6 + 30 * x), mul_one]

private lemma bump1D_eq_zero {x : ℝ} (hx : 1 / 5 ≤ |x|) : bump1D x = 0 := by
  rcases le_abs.mp hx with h | h
  · simp only [bump1D,
      Real.smoothTransition.zero_of_nonpos (by linarith : 6 - 30 * x ≤ 0), zero_mul]
  · simp only [bump1D,
      Real.smoothTransition.zero_of_nonpos (by linarith : 6 + 30 * x ≤ 0), mul_zero]

private def H_local (v : ℝ × ℝ) : ℝ :=
  (Real.pi / 4) * bump1D v.1 * bump1D v.2 * (v.1 ^ 2 + v.2 ^ 2)

private lemma contDiff_H_local : ContDiff ℝ ∞ H_local :=
  (((contDiff_const.mul (contDiff_bump1D.comp contDiff_fst)).mul
    (contDiff_bump1D.comp contDiff_snd)).mul
    ((contDiff_fst.pow 2).add (contDiff_snd.pow 2)))

private def H_T2 (z : T2) : ℝ :=
  if z ∈ (t2Chart (0, 0)).source then H_local (t2Chart (0, 0) z) else 0

private lemma H_T2_eq_on_q2 (v : ℝ × ℝ) (hv1 : |v.1| < 1 / 4) (hv2 : |v.2| < 1 / 4) :
    H_T2 (q2 v) = H_local v := by
  have h1 : v.1 ∈ Set.Ioo ((0 : ℝ) - 1 / 4) ((0 : ℝ) + 1 / 4) := by
    rw [abs_lt] at hv1; constructor <;> linarith
  have h2 : v.2 ∈ Set.Ioo ((0 : ℝ) - 1 / 4) ((0 : ℝ) + 1 / 4) := by
    rw [abs_lt] at hv2; constructor <;> linarith
  have hmem : q2 v ∈ (t2Chart (0, 0)).source := ⟨⟨v.1, h1, rfl⟩, ⟨v.2, h2, rfl⟩⟩
  simp only [H_T2, if_pos hmem, t2Chart_apply_q2 (0, 0) v h1 h2]

private lemma H_T2_eq_quad_on_q2 (v : ℝ × ℝ) (hv1 : |v.1| ≤ 1 / 6) (hv2 : |v.2| ≤ 1 / 6) :
    H_T2 (q2 v) = (Real.pi / 4) * (v.1 ^ 2 + v.2 ^ 2) := by
  rw [H_T2_eq_on_q2 v (by linarith) (by linarith)]
  simp only [H_local, bump1D_eq_one hv1, bump1D_eq_one hv2, mul_one]

private lemma contMDiff_H_T2 : ContMDiff torusTarget.I 𝓘(ℝ, ℝ) ∞ H_T2 := by
  haveI := t2_isManifold
  intro z
  by_cases hz : z ∈ (t2Chart (0, 0)).source
  · have hopen : IsOpen (t2Chart (0, 0)).source := (t2Chart (0, 0)).open_source
    have hcd : ContMDiffAt 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, ℝ) ∞ (fun x : T2 => H_local (t2Chart (0, 0) x)) z := by
      rw [contMDiffAt_iff]
      refine ⟨contDiff_H_local.continuous.continuousAt.comp
        ((t2Chart (0, 0)).continuousOn_toFun.continuousAt (hopen.mem_nhds hz)), ?_⟩
      let a : ℝ × ℝ := (Quotient.out z.1, Quotient.out z.2)
      let y := extChartAt 𝓘(ℝ, ℝ × ℝ) z z
      have hy : y ∈ ((t2Chart a).symm.trans (t2Chart (0, 0))).source := by
        refine ⟨(t2Chart a).map_source (mem_chart_source _ z), ?_⟩
        have hinv : (t2Chart a).symm y = z := (t2Chart a).left_inv (mem_chart_source (ℝ × ℝ) z)
        change (t2Chart a).symm y ∈ (t2Chart (0, 0)).source
        exact hinv.symm ▸ hz
      obtain ⟨n, hn⟩ := t2Chart_trans_eventually_add a (0, 0) y hy
      have hwr : writtenInExtChartAt 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, ℝ) z
          (fun x : T2 => H_local (t2Chart (0, 0) x)) =ᶠ[𝓝 y]
          fun w : ℝ × ℝ => H_local (w + ((n.1 : ℝ), (n.2 : ℝ))) := by
        filter_upwards [hn] with w hw
        change H_local (((t2Chart a).symm.trans (t2Chart (0, 0))) w) = _
        rw [hw]
      exact ((contDiff_H_local.comp (contDiff_id.add contDiff_const)).contDiffAt.congr_of_eventuallyEq
        hwr).contDiffWithinAt
    refine hcd.congr_of_eventuallyEq ?_
    filter_upwards [hopen.mem_nhds hz] with x hx
    simp only [H_T2, if_pos hx]
  · let K : Set T2 := q2 '' (Set.Icc (-1 / 5 : ℝ) (1 / 5) ×ˢ Set.Icc (-1 / 5 : ℝ) (1 / 5))
    have hK_comp : IsCompact K :=
      (isCompact_Icc.prod isCompact_Icc).image
        ((QuotientAddGroup.continuous_mk.comp continuous_fst).prod_mk
          (QuotientAddGroup.continuous_mk.comp continuous_snd))
    have hzK : z ∉ K := by
      rintro ⟨v, ⟨⟨hv1a, hv1b⟩, ⟨hv2a, hv2b⟩⟩, rfl⟩
      apply hz
      refine ⟨⟨v.1, ⟨by linarith, by linarith⟩, rfl⟩, ⟨v.2, ⟨by linarith, by linarith⟩, rfl⟩⟩
    have hzero : H_T2 =ᶠ[𝓝 z] fun _ => (0 : ℝ) := by
      filter_upwards [hK_comp.isClosed.isOpen_compl.mem_nhds hzK] with x hx
      by_cases hx' : x ∈ (t2Chart (0, 0)).source
      · simp only [H_T2, if_pos hx', H_local]
        set v := t2Chart (0, 0) x
        have hv_not : ¬ (|v.1| ≤ 1 / 5 ∧ |v.2| ≤ 1 / 5) := by
          intro ⟨h1, h2⟩
          apply hx
          exact ⟨v, ⟨⟨by linarith [(abs_le.mp h1).1], (abs_le.mp h1).2⟩,
            ⟨by linarith [(abs_le.mp h2).1], (abs_le.mp h2).2⟩⟩, (t2Chart (0, 0)).left_inv hx'⟩
        rw [not_and_or] at hv_not
        rcases hv_not with h1 | h2
        · rw [bump1D_eq_zero (le_of_not_ge h1)]; ring
        · rw [bump1D_eq_zero (le_of_not_ge h2)]; ring
      · simp only [H_T2, if_neg hx']
    exact contMDiffAt_const.congr_of_eventuallyEq hzero

private def rotFlow (t : ℝ) (v : ℝ × ℝ) : ℝ × ℝ :=
  (v.1 * Real.cos ((Real.pi / 2) * t) + v.2 * Real.sin ((Real.pi / 2) * t),
   -v.1 * Real.sin ((Real.pi / 2) * t) + v.2 * Real.cos ((Real.pi / 2) * t))

private lemma rotFlow_norm_sq (t : ℝ) (v : ℝ × ℝ) :
    (rotFlow t v).1 ^ 2 + (rotFlow t v).2 ^ 2 = v.1 ^ 2 + v.2 ^ 2 := by
  simp only [rotFlow]
  have hsc := Real.sin_sq_add_cos_sq ((Real.pi / 2) * t)
  nlinarith [sq_nonneg v.1, sq_nonneg v.2]

private lemma t2_mfderiv_q2 (v : ℝ × ℝ) :
    mfderiv 𝓘(ℝ, ℝ × ℝ) torusTarget.I q2 v = ContinuousLinearMap.id ℝ (ℝ × ℝ) := by
  haveI := t2_isManifold
  let p := q2 v
  let b : ℝ × ℝ := (Quotient.out p.1, Quotient.out p.2)
  have hvp : v ∈ ((t2Chart v).symm.trans (t2Chart b)).source :=
    ⟨⟨⟨by linarith, by linarith⟩, ⟨by linarith, by linarith⟩⟩, mem_chart_source (ℝ × ℝ) p⟩
  obtain ⟨n, hn⟩ := t2Chart_trans_eventually_add v b v hvp
  have hwr : writtenInExtChartAt 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, ℝ × ℝ) v q2 =ᶠ[𝓝 v]
      fun w : ℝ × ℝ => w + ((n.1 : ℝ), (n.2 : ℝ)) := hn
  have hdiff : MDifferentiableAt 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, ℝ × ℝ) q2 v := by
    rw [mdifferentiableAt_iff]
    refine ⟨((QuotientAddGroup.continuous_mk.comp continuous_fst).prod_mk
        (QuotientAddGroup.continuous_mk.comp continuous_snd)).continuousAt, ?_⟩
    exact ((differentiableAt_id.add (differentiableAt_const _)).congr_of_eventuallyEq
      hwr).differentiableWithinAt
  unfold mfderiv
  rw [if_pos hdiff]
  change fderivWithin ℝ (writtenInExtChartAt 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, ℝ × ℝ) v q2)
    (Set.range (𝓘(ℝ, ℝ × ℝ))) v = ContinuousLinearMap.id ℝ (ℝ × ℝ)
  rw [show Set.range (𝓘(ℝ, ℝ × ℝ)) = Set.univ by ext; simp, fderivWithin_univ,
    Filter.EventuallyEq.fderiv_eq hwr]
  have hadd : HasFDerivAt (fun w : ℝ × ℝ => w + ((n.1 : ℝ), (n.2 : ℝ)))
      (ContinuousLinearMap.id ℝ (ℝ × ℝ)) v := by
    simpa using (hasFDerivAt_id v).add (hasFDerivAt_const ((n.1 : ℝ), (n.2 : ℝ)) v)
  exact hadd.fderiv

private lemma contMDiff_q2 : ContMDiff 𝓘(ℝ, ℝ × ℝ) torusTarget.I ∞ q2 := by
  haveI := t2_isManifold
  intro v
  rw [contMDiffAt_iff]
  refine ⟨((QuotientAddGroup.continuous_mk.comp continuous_fst).prod_mk
      (QuotientAddGroup.continuous_mk.comp continuous_snd)).continuousAt, ?_⟩
  let p := q2 v
  let b : ℝ × ℝ := (Quotient.out p.1, Quotient.out p.2)
  have hvp : v ∈ ((t2Chart v).symm.trans (t2Chart b)).source :=
    ⟨⟨⟨by linarith, by linarith⟩, ⟨by linarith, by linarith⟩⟩, mem_chart_source (ℝ × ℝ) p⟩
  obtain ⟨n, hn⟩ := t2Chart_trans_eventually_add v b v hvp
  exact ((contDiffAt_id.add contDiffAt_const).congr_of_eventuallyEq hn).contDiffWithinAt

private lemma hamiltonianField_H_T2_on_sixth (v : ℝ × ℝ)
    (hv1 : |v.1| < 1 / 6) (hv2 : |v.2| < 1 / 6) :
    hamiltonianField torusTarget.σ H_T2 (q2 v) = ((Real.pi / 2) * v.2, -(Real.pi / 2) * v.1) := by
  haveI := t2_isManifold
  rw [← sub_eq_zero]
  apply torusTarget.σ.nondegenerate (q2 v)
  intro w
  rw [LinearMap.map_sub, LinearMap.sub_apply, sub_eq_zero, hamiltonianField_spec]
  have hq2_diff : MDifferentiableAt 𝓘(ℝ, ℝ × ℝ) torusTarget.I q2 v :=
    contMDiff_q2.mdifferentiable (by simp) v
  have hH_diff : MDifferentiableAt torusTarget.I 𝓘(ℝ, ℝ) H_T2 (q2 v) :=
    contMDiff_H_T2.mdifferentiable (by simp) (q2 v)
  have hcomp := mfderiv_comp v hH_diff hq2_diff
  have hcomp' : mfderiv 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, ℝ) (H_T2 ∘ q2) v =
      mfderiv torusTarget.I 𝓘(ℝ, ℝ) H_T2 (q2 v) := by
    ext u
    simpa [t2_mfderiv_q2 v] using congrArg (fun L => L u) hcomp
  rw [← hcomp']
  have hev : (H_T2 ∘ q2) =ᶠ[𝓝 v] fun u : ℝ × ℝ => (Real.pi / 4) * (u.1 ^ 2 + u.2 ^ 2) := by
    have hopen : IsOpen ({u : ℝ × ℝ | |u.1| < 1 / 6} ∩ {u : ℝ × ℝ | |u.2| < 1 / 6}) :=
      (isOpen_lt (continuous_abs.comp continuous_fst) continuous_const).inter
        (isOpen_lt (continuous_abs.comp continuous_snd) continuous_const)
    filter_upwards [hopen.mem_nhds ⟨hv1, hv2⟩] with u hu
    exact H_T2_eq_quad_on_q2 u (le_of_lt hu.1) (le_of_lt hu.2)
  have hfd : HasFDerivAt (fun u : ℝ × ℝ => (Real.pi / 4) * (u.1 ^ 2 + u.2 ^ 2))
      (((Real.pi / 2) * v.1) • ContinuousLinearMap.fst ℝ ℝ ℝ +
       ((Real.pi / 2) * v.2) • ContinuousLinearMap.snd ℝ ℝ ℝ) v := by
    have h1 : HasFDerivAt (fun u : ℝ × ℝ => u.1 ^ 2)
        ((2 * v.1) • ContinuousLinearMap.fst ℝ ℝ ℝ) v := by
      have hm := ((ContinuousLinearMap.fst ℝ ℝ ℝ).hasFDerivAt (x := v)).mul
        ((ContinuousLinearMap.fst ℝ ℝ ℝ).hasFDerivAt (x := v))
      convert hm using 1
      · funext u; simp [sq]
      · ext <;> simp; ring
    have h2 : HasFDerivAt (fun u : ℝ × ℝ => u.2 ^ 2)
        ((2 * v.2) • ContinuousLinearMap.snd ℝ ℝ ℝ) v := by
      have hm := ((ContinuousLinearMap.snd ℝ ℝ ℝ).hasFDerivAt (x := v)).mul
        ((ContinuousLinearMap.snd ℝ ℝ ℝ).hasFDerivAt (x := v))
      convert hm using 1
      · funext u; simp [sq]
      · ext <;> simp; ring
    have h3 := (h1.add h2).const_mul (Real.pi / 4)
    convert h3 using 1
    ext <;> simp <;> ring
  rw [mfderiv_eq_fderiv, Filter.EventuallyEq.fderiv_eq hev, hfd.fderiv]
  change (Real.pi / 2) * v.1 * (w : ℝ × ℝ).1 + (Real.pi / 2) * v.2 * (w : ℝ × ℝ).2 =
    ((Real.pi / 2) * v.2) * (w : ℝ × ℝ).2 - (-(Real.pi / 2) * v.1) * (w : ℝ × ℝ).1
  ring

private lemma hasDerivAt_rotFlow (v : ℝ × ℝ) (t : ℝ) :
    HasDerivAt (fun r => rotFlow r v)
      ((Real.pi / 2) * (rotFlow t v).2, -(Real.pi / 2) * (rotFlow t v).1) t := by
  have hc : HasDerivAt (fun r => Real.cos ((Real.pi / 2) * r))
      (-(Real.sin ((Real.pi / 2) * t)) * (Real.pi / 2)) t := by
    have hlin : HasDerivAt (fun r => (Real.pi / 2) * r) (Real.pi / 2) t := by
      simpa using (hasDerivAt_id t).const_mul (Real.pi / 2)
    simpa using (Real.hasDerivAt_cos ((Real.pi / 2) * t)).comp t hlin
  have hs : HasDerivAt (fun r => Real.sin ((Real.pi / 2) * r))
      (Real.cos ((Real.pi / 2) * t) * (Real.pi / 2)) t := by
    have hlin : HasDerivAt (fun r => (Real.pi / 2) * r) (Real.pi / 2) t := by
      simpa using (hasDerivAt_id t).const_mul (Real.pi / 2)
    simpa using (Real.hasDerivAt_sin ((Real.pi / 2) * t)).comp t hlin
  have h1 := (hc.const_mul v.1).add (hs.const_mul v.2)
  have h2 := (hs.const_mul (-v.1)).add (hc.const_mul v.2)
  convert h1.prod h2 using 1
  ext <;> simp [rotFlow] <;> ring

private def torusEnd : FloerEnd torusTarget where
  H z _ := H_T2 z
  smoothH := contMDiff_H_T2.comp contMDiff_snd
  loop _ := z0
  smooth := contMDiff_const
  ode t := by
    haveI := t2_isManifold
    refine ⟨(contMDiff_const (n := ∞)).mdifferentiable (by simp) t, ?_⟩
    rw [mfderiv_const, ContinuousLinearMap.zero_apply]
    change (0 : ℝ × ℝ) = hamiltonianField torusTarget.σ H_T2 (q2 (0, 0))
    rw [hamiltonianField_H_T2_on_sixth (0, 0) (by norm_num) (by norm_num)]
    ext <;> simp
  nondegenerate := by
    haveI := t2_isManifold
    let U : Set T2 := q2 '' (Set.Ioo (-1 / 12 : ℝ) (1 / 12) ×ˢ Set.Ioo (-1 / 12 : ℝ) (1 / 12))
    let φ : ℝ → T2 → T2 := fun t z => q2 (rotFlow t (t2Chart (0, 0) z))
    have hU_open : IsOpen U := by
      have h1 : IsOpen (q1 '' Set.Ioo (-1 / 12 : ℝ) (1 / 12)) := isOpenMap_q1 _ isOpen_Ioo
      have hU_eq : U = (q1 '' Set.Ioo (-1 / 12 : ℝ) (1 / 12)) ×ˢ
          (q1 '' Set.Ioo (-1 / 12 : ℝ) (1 / 12)) := by
        ext ⟨a, b⟩
        simp only [U, mem_image, mem_prod, q2, Prod.mk.injEq, Prod.exists]
        constructor
        · rintro ⟨x, y, ⟨hx, hy⟩, rfl, rfl⟩; exact ⟨⟨x, hx, rfl⟩, ⟨y, hy, rfl⟩⟩
        · rintro ⟨⟨x, hx, rfl⟩, ⟨y, hy, rfl⟩⟩; exact ⟨x, y, ⟨hx, hy⟩, rfl, rfl⟩
      rw [hU_eq]
      exact h1.prod h1
    have hU_sub : U ⊆ (t2Chart (0, 0)).source := by
      rintro z ⟨v, ⟨⟨h1a, h1b⟩, ⟨h2a, h2b⟩⟩, rfl⟩
      exact ⟨⟨v.1, ⟨by linarith, by linarith⟩, rfl⟩, ⟨v.2, ⟨by linarith, by linarith⟩, rfl⟩⟩
    have hz0U : z0 ∈ U := ⟨(0, 0), ⟨⟨by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num⟩⟩, rfl⟩
    have hrot_cd : ContDiff ℝ ∞ (fun p : ℝ × (ℝ × ℝ) => rotFlow p.1 p.2) := by
      unfold rotFlow
      have harg : ContDiff ℝ ∞ (fun p : ℝ × (ℝ × ℝ) => (Real.pi / 2) * p.1) :=
        contDiff_const.mul contDiff_fst
      have hcos : ContDiff ℝ ∞ (fun p : ℝ × (ℝ × ℝ) => Real.cos ((Real.pi / 2) * p.1)) :=
        Real.contDiff_cos.comp harg
      have hsin : ContDiff ℝ ∞ (fun p : ℝ × (ℝ × ℝ) => Real.sin ((Real.pi / 2) * p.1)) :=
        Real.contDiff_sin.comp harg
      have hv1 : ContDiff ℝ ∞ (fun p : ℝ × (ℝ × ℝ) => p.2.1) := contDiff_fst.comp contDiff_snd
      have hv2 : ContDiff ℝ ∞ (fun p : ℝ × (ℝ × ℝ) => p.2.2) := contDiff_snd.comp contDiff_snd
      exact ((hv1.mul hcos).add (hv2.mul hsin)).prod
        (((hv1.neg).mul hsin).add (hv2.mul hcos))
    have ht2Chart_cd : ContMDiffOn torusTarget.I 𝓘(ℝ, ℝ × ℝ) ∞ (t2Chart (0, 0)) U := by
      intro x hx
      have hx' : x ∈ (t2Chart (0, 0)).source := hU_sub hx
      have hopen : IsOpen (t2Chart (0, 0)).source := (t2Chart (0, 0)).open_source
      refine ContMDiffAt.contMDiffWithinAt ?_
      rw [contMDiffAt_iff]
      refine ⟨(t2Chart (0, 0)).continuousOn_toFun.continuousAt (hopen.mem_nhds hx'), ?_⟩
      let a : ℝ × ℝ := (Quotient.out x.1, Quotient.out x.2)
      let y := extChartAt 𝓘(ℝ, ℝ × ℝ) x x
      have hy : y ∈ ((t2Chart a).symm.trans (t2Chart (0, 0))).source := by
        refine ⟨(t2Chart a).map_source (mem_chart_source _ x), ?_⟩
        have hinv : (t2Chart a).symm y = x := (t2Chart a).left_inv (mem_chart_source (ℝ × ℝ) x)
        change (t2Chart a).symm y ∈ (t2Chart (0, 0)).source
        exact hinv.symm ▸ hx'
      obtain ⟨n, hn⟩ := t2Chart_trans_eventually_add a (0, 0) y hy
      exact ((contDiffAt_id.add contDiffAt_const).congr_of_eventuallyEq hn).contDiffWithinAt
    refine ⟨U, φ, hU_open, hz0U, ?_, ?_, ?_, ?_⟩
    · have hpair : ContMDiffOn (𝓘(ℝ, ℝ).prod torusTarget.I) (𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℝ × ℝ)) ∞
          (fun p : ℝ × T2 => (p.1, t2Chart (0, 0) p.2)) (Set.Icc 0 1 ×ˢ U) :=
        contMDiffOn_fst.prod_mk (ht2Chart_cd.comp contMDiffOn_snd (fun _ hp => hp.2))
      have hrot_m : ContMDiff (𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℝ × ℝ)) 𝓘(ℝ, ℝ × ℝ) ∞
          (fun p : ℝ × (ℝ × ℝ) => rotFlow p.1 p.2) := by
        intro p
        rw [contMDiffAt_iff]
        refine ⟨hrot_cd.continuous.continuousAt, ?_⟩
        exact hrot_cd.contDiffAt.contDiffWithinAt
      exact contMDiff_q2.comp_contMDiffOn (hrot_m.comp_contMDiffOn hpair)
    · intro x hx
      obtain ⟨v, ⟨⟨hv1a, hv1b⟩, ⟨hv2a, hv2b⟩⟩, rfl⟩ := hx
      have hv1 : |v.1| < 1 / 12 := abs_lt.mpr ⟨by linarith, by linarith⟩
      have hv2 : |v.2| < 1 / 12 := abs_lt.mpr ⟨by linarith, by linarith⟩
      have hchart : t2Chart (0, 0) (q2 v) = v :=
        t2Chart_apply_q2 (0, 0) v ⟨by linarith, by linarith⟩ ⟨by linarith, by linarith⟩
      refine ⟨?_, ?_⟩
      · simp only [φ, hchart, rotFlow, mul_zero, Real.cos_zero, Real.sin_zero, mul_one,
          add_zero, zero_add]
      · intro t _
        have hfun : (fun r => φ r (q2 v)) = q2 ∘ (fun r => rotFlow r v) :=
          funext fun r => by simp only [φ, hchart, Function.comp_apply]
        have hrot_diff : MDifferentiableAt 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ × ℝ) (fun r => rotFlow r v) t :=
          (hasDerivAt_rotFlow v t).differentiableAt.mdifferentiableAt
        have hq2_diff : MDifferentiableAt 𝓘(ℝ, ℝ × ℝ) torusTarget.I q2 (rotFlow t v) :=
          contMDiff_q2.mdifferentiable (by simp) _
        refine ⟨by rw [hfun]; exact hq2_diff.comp t hrot_diff, ?_⟩
        have hcomp' : mfderiv 𝓘(ℝ, ℝ) torusTarget.I (q2 ∘ fun r => rotFlow r v) t (1 : ℝ) =
            mfderiv 𝓘(ℝ, ℝ × ℝ) torusTarget.I q2 (rotFlow t v)
              (mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ × ℝ) (fun r => rotFlow r v) t (1 : ℝ)) :=
          congrArg (fun L => L (1 : ℝ)) (mfderiv_comp t hq2_diff hrot_diff)
        rw [t2_mfderiv_q2] at hcomp'
        change mfderiv 𝓘(ℝ, ℝ) torusTarget.I (q2 ∘ fun r => rotFlow r v) t (1 : ℝ) =
          mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ × ℝ) (fun r => rotFlow r v) t (1 : ℝ) at hcomp'
        rw [hfun, hcomp']
        have hmf : mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ × ℝ) (fun r => rotFlow r v) t (1 : ℝ) =
            deriv (fun r => rotFlow r v) t := by
          rw [mfderiv_eq_fderiv, ← fderiv_deriv]
          rfl
        rw [hmf, (hasDerivAt_rotFlow v t).deriv]
        have h6' : |(rotFlow t v).1| < 1 / 6 ∧ |(rotFlow t v).2| < 1 / 6 := by
          have hsq : (rotFlow t v).1 ^ 2 + (rotFlow t v).2 ^ 2 < (1 / 6 : ℝ) ^ 2 := by
            rw [rotFlow_norm_sq]
            have h1 : v.1 ^ 2 < (1 / 12 : ℝ) ^ 2 := by nlinarith [abs_lt.mp hv1]
            have h2 : v.2 ^ 2 < (1 / 12 : ℝ) ^ 2 := by nlinarith [abs_lt.mp hv2]
            nlinarith
          exact ⟨abs_lt.mpr ⟨by nlinarith [sq_nonneg (rotFlow t v).2],
              by nlinarith [sq_nonneg (rotFlow t v).2]⟩,
            abs_lt.mpr ⟨by nlinarith [sq_nonneg (rotFlow t v).1],
              by nlinarith [sq_nonneg (rotFlow t v).1]⟩⟩
        rw [Function.comp_apply, hamiltonianField_H_T2_on_sixth (rotFlow t v) h6'.1 h6'.2]
    · intro t _
      have h0 : t2Chart (0, 0) z0 = (0, 0) :=
        t2Chart_apply_q2 (0, 0) (0, 0) ⟨by norm_num, by norm_num⟩ ⟨by norm_num, by norm_num⟩
      simp only [φ, h0, rotFlow, zero_mul, neg_zero, add_zero]
      rfl
    · have h0 : t2Chart (0, 0) z0 = (0, 0) :=
        t2Chart_apply_q2 (0, 0) (0, 0) ⟨by norm_num, by norm_num⟩ ⟨by norm_num, by norm_num⟩
      have hfix : φ 1 z0 = z0 := by
        simp only [φ, h0, rotFlow, zero_mul, neg_zero, add_zero]; rfl
      refine ⟨hfix, ?_⟩
      intro v hv
      have hq2_diff : MDifferentiableAt 𝓘(ℝ, ℝ × ℝ) torusTarget.I q2 (0, 0) :=
        contMDiff_q2.mdifferentiable (by simp) _
      have hφ1_diff : MDifferentiableAt torusTarget.I torusTarget.I (φ 1) z0 := by
        have hcd1 : ContMDiffAt torusTarget.I 𝓘(ℝ, ℝ × ℝ) ∞ (t2Chart (0, 0)) z0 :=
          ht2Chart_cd.contMDiffAt (hU_open.mem_nhds hz0U)
        have hcd2 : ContMDiff 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, ℝ × ℝ) ∞ (rotFlow 1) :=
          (hrot_cd.comp (contDiff_const.prod contDiff_id)).contMDiff
        exact (contMDiff_q2.contMDiffAt.comp z0 (hcd2.contMDiffAt.comp z0 hcd1)).mdifferentiableAt
          (by simp)
      have hcomp := mfderiv_comp (0, 0) hφ1_diff hq2_diff
      have hcomp' : mfderiv 𝓘(ℝ, ℝ × ℝ) torusTarget.I (φ 1 ∘ q2) (0, 0) =
          mfderiv torusTarget.I torusTarget.I (φ 1) z0 := by
        ext u
        have hu : mfderiv 𝓘(ℝ, ℝ × ℝ) torusTarget.I (φ 1 ∘ q2) (0, 0) u =
            mfderiv torusTarget.I torusTarget.I (φ 1) (q2 (0, 0))
              (mfderiv 𝓘(ℝ, ℝ × ℝ) torusTarget.I q2 (0, 0) u) :=
          congrArg (fun L => L u) hcomp
        rw [t2_mfderiv_q2 (0, 0)] at hu
        exact hu
      have hev : (φ 1 ∘ q2) =ᶠ[𝓝 (0, 0)] fun w : ℝ × ℝ => q2 (w.2, -w.1) := by
        have hopen : IsOpen ({w : ℝ × ℝ | |w.1| < 1 / 4} ∩ {w : ℝ × ℝ | |w.2| < 1 / 4}) :=
          (isOpen_lt (continuous_abs.comp continuous_fst) continuous_const).inter
            (isOpen_lt (continuous_abs.comp continuous_snd) continuous_const)
        filter_upwards [hopen.mem_nhds ⟨by norm_num, by norm_num⟩] with w hw
        have hw1 : w.1 ∈ Set.Ioo ((0 : ℝ) - 1 / 4) ((0 : ℝ) + 1 / 4) := by
          have := abs_lt.mp (show |w.1| < 1 / 4 from hw.1); constructor <;> linarith
        have hw2 : w.2 ∈ Set.Ioo ((0 : ℝ) - 1 / 4) ((0 : ℝ) + 1 / 4) := by
          have := abs_lt.mp (show |w.2| < 1 / 4 from hw.2); constructor <;> linarith
        simp only [Function.comp_apply, φ, t2Chart_apply_q2 (0, 0) w hw1 hw2,
          rotFlow, mul_one, Real.cos_pi_div_two, Real.sin_pi_div_two, mul_zero, zero_add, add_zero]
      let hswap_clm : (ℝ × ℝ) →L[ℝ] (ℝ × ℝ) :=
        (ContinuousLinearMap.snd ℝ ℝ ℝ).prod (-ContinuousLinearMap.fst ℝ ℝ ℝ)
      have hmf_eq : mfderiv torusTarget.I torusTarget.I (φ 1) z0 = hswap_clm := by
        rw [← hcomp', Filter.EventuallyEq.mfderiv_eq hev]
        have hsw : (fun w : ℝ × ℝ => q2 (w.2, -w.1)) = q2 ∘ hswap_clm := by funext w; rfl
        rw [hsw, mfderiv_comp (0, 0) (by simpa [hswap_clm] using hq2_diff)
          hswap_clm.differentiableAt.mdifferentiableAt]
        rw [show hswap_clm (0, 0) = (0, 0) by simp [hswap_clm], t2_mfderiv_q2 (0, 0),
          mfderiv_eq_fderiv, hswap_clm.hasFDerivAt.fderiv]
        ext u
        rfl
      have hv' : mfderiv torusTarget.I torusTarget.I (φ 1) z0 v = v := by
        simpa [hfix] using hv
      rw [hmf_eq] at hv'
      have h1 : (v : ℝ × ℝ).2 = (v : ℝ × ℝ).1 := by simpa [hswap_clm] using congrArg Prod.fst hv'
      have h2 : -(v : ℝ × ℝ).1 = (v : ℝ × ℝ).2 := by simpa [hswap_clm] using congrArg Prod.snd hv'
      exact Prod.ext (show (v : ℝ × ℝ).1 = (0 : ℝ) by linarith)
        (show (v : ℝ × ℝ).2 = (0 : ℝ) by linarith)

/-! ### 4. Flat tube `torusTube : FloerTube torusEnd`, constant path, and constant map -/

private def fin2EquivProd : (Fin 2 → ℝ) ≃L[ℝ] (ℝ × ℝ) :=
  { toFun := fun v => (v 0, v 1)
    invFun := fun v => ![v.1, v.2]
    left_inv := fun v => by ext i; fin_cases i <;> rfl
    right_inv := fun v => by ext <;> rfl
    map_add' := fun a b => by ext <;> rfl
    map_smul' := fun c a => by ext <;> rfl
    continuous_toFun := (continuous_apply 0).prod_mk (continuous_apply 1)
    continuous_invFun := continuous_pi fun i => by fin_cases i; exact continuous_fst; exact continuous_snd }

private def torusTube : FloerTube torusEnd where
  n := 2
  frame _ := fin2EquivProd
  smoothFrame := by
    haveI := t2_isManifold
    change ContMDiff (𝓘(ℝ, ℝ).prod 𝓘(ℝ, Fin 2 → ℝ)) 𝓘(ℝ, ℝ × ℝ).tangent ∞
      (fun z : ℝ × (Fin 2 → ℝ) => (⟨z0, fin2EquivProd z.2⟩ : TangentBundle 𝓘(ℝ, ℝ × ℝ) T2))
    intro z
    rw [contMDiffAt_iff]
    refine ⟨?_, ?_⟩
    · let e := trivializationAt (ℝ × ℝ) (TangentSpace 𝓘(ℝ, ℝ × ℝ)) z0
      have hz0 : z0 ∈ e.baseSet := mem_baseSet_trivializationAt _ _ z0
      have hsrc : chartAt (ℝ × ℝ) z0 z0 ∈
          ((chartAt (ℝ × ℝ) z0).symm.trans (chartAt (ℝ × ℝ) z0)).source := by
        refine ⟨(chartAt (ℝ × ℝ) z0).map_source (mem_chart_source _ z0), ?_⟩
        simp [PartialHomeomorph.left_inv _ (mem_chart_source _ z0)]
      have hfd : fderivWithin ℝ ((chartAt (ℝ × ℝ) z0).symm.trans (chartAt (ℝ × ℝ) z0))
          (Set.range 𝓘(ℝ, ℝ × ℝ)) (chartAt (ℝ × ℝ) z0 z0) = ContinuousLinearMap.id ℝ (ℝ × ℝ) := by
        rw [show Set.range 𝓘(ℝ, ℝ × ℝ) = Set.univ by ext; simp]
        exact t2_chartAt_trans_fderivWithin_id _ _ _ hsrc
      have he_eq : (fun w : ℝ × (Fin 2 → ℝ) => e ⟨z0, fin2EquivProd w.2⟩) =
          fun w : ℝ × (Fin 2 → ℝ) => (z0, fin2EquivProd w.2) := by
        funext w
        refine Prod.ext rfl ?_
        change (fderivWithin ℝ ((chartAt (ℝ × ℝ) z0).symm.trans (chartAt (ℝ × ℝ) z0))
          (Set.range 𝓘(ℝ, ℝ × ℝ)) (chartAt (ℝ × ℝ) z0 z0)) (fin2EquivProd w.2) =
          fin2EquivProd w.2
        rw [hfd]; rfl
      have he_cont : Continuous (fun w : ℝ × (Fin 2 → ℝ) => e ⟨z0, fin2EquivProd w.2⟩) := by
        rw [he_eq]
        exact continuous_const.prod_mk (fin2EquivProd.continuous.comp continuous_snd)
      have hinv : ContinuousAt e.toPartialHomeomorph.symm
          ((fun w : ℝ × (Fin 2 → ℝ) => e ⟨z0, fin2EquivProd w.2⟩) z) :=
        e.toPartialHomeomorph.continuousOn_symm.continuousAt (e.open_target.mem_nhds
          (e.map_source (x := (⟨z0, fin2EquivProd z.2⟩ : TangentBundle 𝓘(ℝ, ℝ × ℝ) T2))
            (by simpa [e.source_eq] using hz0)))
      exact (ContinuousAt.comp
          (f := fun w : ℝ × (Fin 2 → ℝ) => e ⟨z0, fin2EquivProd w.2⟩)
          hinv he_cont.continuousAt).congr (Eventually.of_forall fun (w : ℝ × (Fin 2 → ℝ)) =>
        e.toPartialHomeomorph.left_inv
          (x := (⟨z0, fin2EquivProd w.2⟩ : TangentBundle 𝓘(ℝ, ℝ × ℝ) T2))
          (by simpa [e.source_eq] using hz0))
    · have hsrc : chartAt (ℝ × ℝ) z0 z0 ∈
          ((chartAt (ℝ × ℝ) z0).symm.trans (chartAt (ℝ × ℝ) z0)).source := by
        refine ⟨(chartAt (ℝ × ℝ) z0).map_source (mem_chart_source _ z0), ?_⟩
        simp [PartialHomeomorph.left_inv _ (mem_chart_source _ z0)]
      have hfd : fderivWithin ℝ ((chartAt (ℝ × ℝ) z0).symm.trans (chartAt (ℝ × ℝ) z0))
          (Set.range 𝓘(ℝ, ℝ × ℝ)) (chartAt (ℝ × ℝ) z0 z0) = ContinuousLinearMap.id ℝ (ℝ × ℝ) := by
        rw [show Set.range 𝓘(ℝ, ℝ × ℝ) = Set.univ by ext; simp]
        exact t2_chartAt_trans_fderivWithin_id _ _ _ hsrc
      have hcd : ContDiff ℝ ∞ (fun w : ℝ × (Fin 2 → ℝ) =>
          (extChartAt 𝓘(ℝ, ℝ × ℝ) z0 z0, fin2EquivProd w.2)) :=
        contDiff_const.prod (fin2EquivProd.contDiff.comp contDiff_snd)
      refine hcd.contDiffWithinAt.congr ?_ ?_
      · intro w _
        change (extChartAt 𝓘(ℝ, ℝ × ℝ) z0 z0,
          (fderivWithin ℝ ((chartAt (ℝ × ℝ) z0).symm.trans (chartAt (ℝ × ℝ) z0))
            (Set.range 𝓘(ℝ, ℝ × ℝ)) (chartAt (ℝ × ℝ) z0 z0)) (fin2EquivProd w.2)) = _
        rw [hfd]; rfl
      · change (extChartAt 𝓘(ℝ, ℝ × ℝ) z0 z0,
          (fderivWithin ℝ ((chartAt (ℝ × ℝ) z0).symm.trans (chartAt (ℝ × ℝ) z0))
            (Set.range 𝓘(ℝ, ℝ × ℝ)) (chartAt (ℝ × ℝ) z0 z0)) (fin2EquivProd z.2)) = _
        rw [hfd]; rfl
  dom _ := {v : Fin 2 → ℝ | |v 0| < 1 / 4 ∧ |v 1| < 1 / 4}
  image _ := (t2Chart (0, 0)).source
  exp _ v := q2 (fin2EquivProd v)
  log _ x := fin2EquivProd.symm (t2Chart (0, 0) x)
  openDom :=
    (isOpen_lt (continuous_abs.comp ((continuous_apply 0).comp continuous_snd)) continuous_const).inter
      (isOpen_lt (continuous_abs.comp ((continuous_apply 1).comp continuous_snd)) continuous_const)
  openImage := (t2Chart (0, 0)).open_source.preimage continuous_snd
  zero _ := ⟨by norm_num, by norm_num⟩
  center _ := by
    change q2 (fin2EquivProd 0) = z0
    rfl
  exp_log _ x hx := by
    have hmap := (t2Chart (0, 0)).map_source hx
    refine ⟨⟨?_, ?_⟩, ?_⟩
    · change |(t2Chart (0, 0) x).1| < 1 / 4
      exact abs_lt.mpr ⟨by linarith [hmap.1.1], by linarith [hmap.1.2]⟩
    · change |(t2Chart (0, 0) x).2| < 1 / 4
      exact abs_lt.mpr ⟨by linarith [hmap.2.1], by linarith [hmap.2.2]⟩
    · simpa [fin2EquivProd] using (t2Chart (0, 0)).left_inv hx
  log_exp _ v hv := by
    have hv' : |v 0| < 1 / 4 ∧ |v 1| < 1 / 4 := hv
    have h1 : v 0 ∈ Set.Ioo ((0 : ℝ) - 1 / 4) ((0 : ℝ) + 1 / 4) := by
      have := abs_lt.mp hv'.1; constructor <;> linarith
    have h2 : v 1 ∈ Set.Ioo ((0 : ℝ) - 1 / 4) ((0 : ℝ) + 1 / 4) := by
      have := abs_lt.mp hv'.2; constructor <;> linarith
    refine ⟨⟨⟨v 0, h1, rfl⟩, ⟨v 1, h2, rfl⟩⟩, ?_⟩
    have h := t2Chart_apply_q2 (0, 0) (fin2EquivProd v) h1 h2
    change fin2EquivProd.symm (t2Chart (0, 0) (q2 (fin2EquivProd v))) = v
    rw [h, fin2EquivProd.symm_apply_apply]
  smoothExp := by
    haveI := t2_isManifold
    exact (contMDiff_q2.comp (fin2EquivProd.contDiff.contMDiff.comp contMDiff_snd)).contMDiffOn
  smoothLog := by
    haveI := t2_isManifold
    intro ⟨t, x⟩ hx
    have hx' : x ∈ (t2Chart (0, 0)).source := hx
    have hopen : IsOpen (t2Chart (0, 0)).source := (t2Chart (0, 0)).open_source
    have hchart_cd : ContMDiffAt torusTarget.I 𝓘(ℝ, ℝ × ℝ) ∞ (t2Chart (0, 0)) x := by
      rw [contMDiffAt_iff]
      refine ⟨(t2Chart (0, 0)).continuousOn_toFun.continuousAt (hopen.mem_nhds hx'), ?_⟩
      let a : ℝ × ℝ := (Quotient.out x.1, Quotient.out x.2)
      let y := extChartAt 𝓘(ℝ, ℝ × ℝ) x x
      have hy : y ∈ ((t2Chart a).symm.trans (t2Chart (0, 0))).source := by
        refine ⟨(t2Chart a).map_source (mem_chart_source _ x), ?_⟩
        have hinv : (t2Chart a).symm y = x := (t2Chart a).left_inv (mem_chart_source (ℝ × ℝ) x)
        change (t2Chart a).symm y ∈ (t2Chart (0, 0)).source
        exact hinv.symm ▸ hx'
      obtain ⟨n, hn⟩ := t2Chart_trans_eventually_add a (0, 0) y hy
      exact ((contDiffAt_id.add contDiffAt_const).congr_of_eventuallyEq hn).contDiffWithinAt
    exact (fin2EquivProd.symm.contDiff.contMDiff.contMDiffAt.comp (t, x)
      (hchart_cd.comp (t, x) contMDiffAt_snd)).contMDiffWithinAt
  derivative t v := by
    haveI := t2_isManifold
    have hq2_diff : MDifferentiableAt 𝓘(ℝ, ℝ × ℝ) torusTarget.I q2 (0, 0) :=
      contMDiff_q2.mdifferentiable (by simp) _
    have hlog_diff : MDifferentiableAt torusTarget.I 𝓘(ℝ, Fin 2 → ℝ)
        (fun x => fin2EquivProd.symm (t2Chart (0, 0) x)) z0 := by
      have hopen : IsOpen (t2Chart (0, 0)).source := (t2Chart (0, 0)).open_source
      have hz0s : z0 ∈ (t2Chart (0, 0)).source :=
        ⟨⟨0, ⟨by norm_num, by norm_num⟩, rfl⟩, ⟨0, ⟨by norm_num, by norm_num⟩, rfl⟩⟩
      have hchart_cd : ContMDiffAt torusTarget.I 𝓘(ℝ, ℝ × ℝ) ∞ (t2Chart (0, 0)) z0 := by
        rw [contMDiffAt_iff]
        refine ⟨(t2Chart (0, 0)).continuousOn_toFun.continuousAt (hopen.mem_nhds hz0s), ?_⟩
        let a : ℝ × ℝ := (Quotient.out z0.1, Quotient.out z0.2)
        let y := extChartAt 𝓘(ℝ, ℝ × ℝ) z0 z0
        have hy : y ∈ ((t2Chart a).symm.trans (t2Chart (0, 0))).source := by
          refine ⟨(t2Chart a).map_source (mem_chart_source _ z0), ?_⟩
          have hinv : (t2Chart a).symm y = z0 := (t2Chart a).left_inv (mem_chart_source (ℝ × ℝ) z0)
          change (t2Chart a).symm y ∈ (t2Chart (0, 0)).source
          exact hinv.symm ▸ hz0s
        obtain ⟨n, hn⟩ := t2Chart_trans_eventually_add a (0, 0) y hy
        exact ((contDiffAt_id.add contDiffAt_const).congr_of_eventuallyEq hn).contDiffWithinAt
      exact (fin2EquivProd.symm.contDiff.contMDiff.contMDiffAt.comp z0 hchart_cd).mdifferentiableAt
        (by simp)
    have hcomp := mfderiv_comp (0, 0) hlog_diff hq2_diff
    have hcomp' : mfderiv 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, Fin 2 → ℝ)
        ((fun x => fin2EquivProd.symm (t2Chart (0, 0) x)) ∘ q2) (0, 0) (fin2EquivProd v) =
        mfderiv torusTarget.I 𝓘(ℝ, Fin 2 → ℝ)
          (fun x => fin2EquivProd.symm (t2Chart (0, 0) x)) (q2 (0, 0))
          (mfderiv 𝓘(ℝ, ℝ × ℝ) torusTarget.I q2 (0, 0) (fin2EquivProd v)) :=
      congrArg (fun L => L (fin2EquivProd v)) hcomp
    rw [t2_mfderiv_q2 (0, 0)] at hcomp'
    change mfderiv 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, Fin 2 → ℝ)
        ((fun x => fin2EquivProd.symm (t2Chart (0, 0) x)) ∘ q2) (0, 0) (fin2EquivProd v) =
        mfderiv torusTarget.I 𝓘(ℝ, Fin 2 → ℝ)
          (fun x => fin2EquivProd.symm (t2Chart (0, 0) x)) z0 (fin2EquivProd v) at hcomp'
    change mfderiv torusTarget.I 𝓘(ℝ, Fin 2 → ℝ)
      (fun x => fin2EquivProd.symm (t2Chart (0, 0) x)) z0 (fin2EquivProd v) = v
    rw [← hcomp']
    have hev : ((fun x => fin2EquivProd.symm (t2Chart (0, 0) x)) ∘ q2) =ᶠ[𝓝 (0, 0)]
        fun w : ℝ × ℝ => fin2EquivProd.symm w := by
      have hopen : IsOpen ({w : ℝ × ℝ | |w.1| < 1 / 4} ∩ {w : ℝ × ℝ | |w.2| < 1 / 4}) :=
        (isOpen_lt (continuous_abs.comp continuous_fst) continuous_const).inter
          (isOpen_lt (continuous_abs.comp continuous_snd) continuous_const)
      filter_upwards [hopen.mem_nhds ⟨by norm_num, by norm_num⟩] with w hw
      have h1 : w.1 ∈ Set.Ioo ((0 : ℝ) - 1 / 4) ((0 : ℝ) + 1 / 4) := by
        have := abs_lt.mp (show |w.1| < 1 / 4 from hw.1); constructor <;> linarith
      have h2 : w.2 ∈ Set.Ioo ((0 : ℝ) - 1 / 4) ((0 : ℝ) + 1 / 4) := by
        have := abs_lt.mp (show |w.2| < 1 / 4 from hw.2); constructor <;> linarith
      simp only [Function.comp_apply, t2Chart_apply_q2 (0, 0) w h1 h2]
    rw [mfderiv_eq_fderiv, Filter.EventuallyEq.fderiv_eq hev, fin2EquivProd.symm.hasFDerivAt.fderiv]
    exact fin2EquivProd.symm_apply_apply v

private lemma torusTube_mfderiv_log (t : FloerTime) (w : ℝ × ℝ) :
    mfderiv torusTarget.I 𝓘(ℝ, Fin torusTube.n → ℝ) (torusTube.log t) z0 w =
      (show Fin torusTube.n → ℝ from fin2EquivProd.symm w) := by
  have h := torusTube.derivative t (show Fin torusTube.n → ℝ from fin2EquivProd.symm w)
  change mfderiv torusTarget.I 𝓘(ℝ, Fin torusTube.n → ℝ) (torusTube.log t) z0
    (fin2EquivProd (fin2EquivProd.symm w)) =
    (show Fin torusTube.n → ℝ from fin2EquivProd.symm w) at h
  simpa only [ContinuousLinearEquiv.apply_symm_apply] using h

private def constPath : FloerCylinderPath torusTarget torusEnd torusEnd where
  H _ := torusEnd.H
  smoothH := contMDiff_H_T2.comp contMDiff_snd
  J _ := torusJ
  smoothJ := by
    haveI := t2_isManifold
    intro ⟨s₀, ⟨x₀, v₀⟩⟩
    rw [contMDiffAt_iff]
    refine ⟨?_, ?_⟩
    · let e := trivializationAt (ℝ × ℝ) (TangentSpace 𝓘(ℝ, ℝ × ℝ)) x₀
      have hx₀ : x₀ ∈ e.baseSet := mem_baseSet_trivializationAt _ _ x₀
      have hopen : IsOpen ((Set.univ : Set ℝ) ×ˢ e.source) := isOpen_univ.prod e.open_source
      have he_eq : ∀ z : ℝ × TangentBundle 𝓘(ℝ, ℝ × ℝ) T2, z.2 ∈ e.source →
          e ⟨z.2.1, j0CLM z.2.2⟩ = ((e z.2).1, j0CLM (e z.2).2) := by
        intro z hz
        have hx : z.2.1 ∈ (chartAt (ℝ × ℝ) x₀).source := by
          simpa [e.source_eq, e] using hz
        have hsrc : chartAt (ℝ × ℝ) z.2.1 z.2.1 ∈
            ((chartAt (ℝ × ℝ) z.2.1).symm.trans (chartAt (ℝ × ℝ) x₀)).source := by
          refine ⟨(chartAt (ℝ × ℝ) z.2.1).map_source (mem_chart_source _ _), ?_⟩
          simpa [PartialHomeomorph.left_inv _ (mem_chart_source _ _)] using hx
        refine Prod.ext rfl ?_
        change (fderivWithin ℝ ((chartAt (ℝ × ℝ) z.2.1).symm.trans (chartAt (ℝ × ℝ) x₀))
          (Set.range 𝓘(ℝ, ℝ × ℝ)) (chartAt (ℝ × ℝ) z.2.1 z.2.1)) (j0CLM z.2.2) =
          j0CLM ((fderivWithin ℝ ((chartAt (ℝ × ℝ) z.2.1).symm.trans (chartAt (ℝ × ℝ) x₀))
            (Set.range 𝓘(ℝ, ℝ × ℝ)) (chartAt (ℝ × ℝ) z.2.1 z.2.1)) z.2.2)
        rw [show Set.range 𝓘(ℝ, ℝ × ℝ) = Set.univ by ext; simp,
          t2_chartAt_trans_fderivWithin_id _ _ _ hsrc]
        simp
      have he_cont : ContinuousAt (fun z : ℝ × TangentBundle 𝓘(ℝ, ℝ × ℝ) T2 => e z.2)
          (s₀, ⟨x₀, v₀⟩) :=
        (e.continuousOn.continuousAt (e.open_source.mem_nhds
          (by simpa [e.source_eq] using hx₀))).comp continuousAt_snd
      have h3 : (fun z : ℝ × TangentBundle 𝓘(ℝ, ℝ × ℝ) T2 => e ⟨z.2.1, j0CLM z.2.2⟩) =ᶠ[𝓝 (s₀, ⟨x₀, v₀⟩)]
          fun z => ((e z.2).1, j0CLM (e z.2).2) := by
        filter_upwards [hopen.mem_nhds ⟨trivial, by simpa [e.source_eq] using hx₀⟩] with z hz
        exact he_eq z hz.2
      have h4 : ContinuousAt (fun z : ℝ × TangentBundle 𝓘(ℝ, ℝ × ℝ) T2 =>
          e ⟨z.2.1, j0CLM z.2.2⟩) (s₀, ⟨x₀, v₀⟩) :=
        ((continuous_fst.continuousAt.comp he_cont).prod
          (j0CLM.continuous.continuousAt.comp (continuous_snd.continuousAt.comp he_cont))).congr
            h3.symm
      have hinv : ContinuousAt e.toPartialHomeomorph.symm
          ((fun z : ℝ × TangentBundle 𝓘(ℝ, ℝ × ℝ) T2 => e ⟨z.2.1, j0CLM z.2.2⟩) (s₀, ⟨x₀, v₀⟩)) :=
        e.toPartialHomeomorph.continuousOn_symm.continuousAt (e.open_target.mem_nhds
          (e.map_source (x := (⟨x₀, j0CLM v₀⟩ : TangentBundle 𝓘(ℝ, ℝ × ℝ) T2))
            (by simpa [e.source_eq] using hx₀)))
      refine (ContinuousAt.comp
          (f := fun z : ℝ × TangentBundle 𝓘(ℝ, ℝ × ℝ) T2 => e ⟨z.2.1, j0CLM z.2.2⟩)
          hinv h4).congr ?_
      filter_upwards [hopen.mem_nhds ⟨trivial, by simpa [e.source_eq] using hx₀⟩] with z hz
      exact e.toPartialHomeomorph.left_inv (by simpa [e.source_eq] using (show z.2.1 ∈ e.baseSet from
        by simpa [e.source_eq] using hz.2))
    · have hcd : ContDiff ℝ ∞ (fun p : ℝ × ((ℝ × ℝ) × (ℝ × ℝ)) => (p.2.1, j0CLM p.2.2)) :=
        (contDiff_fst.comp contDiff_snd).prod (j0CLM.contDiff.comp (contDiff_snd.comp contDiff_snd))
      have hopen : IsOpen ((Set.univ : Set ℝ) ×ˢ
          ((chartAt (ℝ × ℝ) x₀).target ×ˢ (Set.univ : Set (ℝ × ℝ)))) :=
        isOpen_univ.prod ((chartAt (ℝ × ℝ) x₀).open_target.prod isOpen_univ)
      have hmem : extChartAt (𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℝ × ℝ).tangent)
          (s₀, (⟨x₀, v₀⟩ : TangentBundle 𝓘(ℝ, ℝ × ℝ) T2))
          (s₀, (⟨x₀, v₀⟩ : TangentBundle 𝓘(ℝ, ℝ × ℝ) T2)) ∈
          ((Set.univ : Set ℝ) ×ˢ ((chartAt (ℝ × ℝ) x₀).target ×ˢ (Set.univ : Set (ℝ × ℝ)))) :=
        ⟨trivial, (chartAt (ℝ × ℝ) x₀).map_source (mem_chart_source _ x₀), trivial⟩
      have hpt : ∀ p ∈ ((Set.univ : Set ℝ) ×ˢ
          ((chartAt (ℝ × ℝ) x₀).target ×ˢ (Set.univ : Set (ℝ × ℝ)))),
          ((extChartAt 𝓘(ℝ, ℝ × ℝ).tangent (⟨x₀, j0CLM v₀⟩ : TangentBundle 𝓘(ℝ, ℝ × ℝ) T2)) ∘
            (fun z : ℝ × TangentBundle 𝓘(ℝ, ℝ × ℝ) T2 =>
              (⟨z.2.1, j0CLM z.2.2⟩ : TangentBundle 𝓘(ℝ, ℝ × ℝ) T2)) ∘
            (extChartAt (𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℝ × ℝ).tangent)
              (s₀, (⟨x₀, v₀⟩ : TangentBundle 𝓘(ℝ, ℝ × ℝ) T2))).symm) p =
          (p.2.1, j0CLM p.2.2) := by
        intro p hp
        let x := (chartAt (ℝ × ℝ) x₀).symm p.2.1
        have hx : x ∈ (chartAt (ℝ × ℝ) x₀).source := (chartAt (ℝ × ℝ) x₀).map_target hp.2.1
        have hrx : chartAt (ℝ × ℝ) x₀ x = p.2.1 := (chartAt (ℝ × ℝ) x₀).right_inv hp.2.1
        have hsrc1 : chartAt (ℝ × ℝ) x x ∈
            ((chartAt (ℝ × ℝ) x).symm.trans (chartAt (ℝ × ℝ) x₀)).source := by
          refine ⟨(chartAt (ℝ × ℝ) x).map_source (mem_chart_source _ x), ?_⟩
          simpa [PartialHomeomorph.left_inv _ (mem_chart_source _ x)] using hx
        have hsrc2 : chartAt (ℝ × ℝ) x₀ x ∈
            ((chartAt (ℝ × ℝ) x₀).symm.trans (chartAt (ℝ × ℝ) x)).source := by
          rw [hrx]; exact ⟨hp.2.1, mem_chart_source (ℝ × ℝ) x⟩
        change (chartAt (ℝ × ℝ) x₀ x,
          (fderivWithin ℝ ((chartAt (ℝ × ℝ) x).symm.trans (chartAt (ℝ × ℝ) x₀))
            (Set.range 𝓘(ℝ, ℝ × ℝ)) (chartAt (ℝ × ℝ) x x))
            (j0CLM ((fderivWithin ℝ ((chartAt (ℝ × ℝ) x₀).symm.trans (chartAt (ℝ × ℝ) x))
              (Set.range 𝓘(ℝ, ℝ × ℝ)) (chartAt (ℝ × ℝ) x₀ x)) p.2.2))) = (p.2.1, j0CLM p.2.2)
        rw [show Set.range 𝓘(ℝ, ℝ × ℝ) = Set.univ by ext; simp,
          t2_chartAt_trans_fderivWithin_id _ _ _ hsrc1,
          t2_chartAt_trans_fderivWithin_id _ _ _ hsrc2, hrx]
        simp
      refine hcd.contDiffWithinAt.congr_of_eventuallyEq ?_ (hpt _ hmem)
      filter_upwards [nhdsWithin_le_nhds (hopen.mem_nhds hmem)] with p hp using hpt p hp
  compatible _ := torusJ_compatible
  minus := torusJ
  plus := torusJ
  atMinus := Eventually.of_forall fun _ => ⟨rfl, rfl⟩
  atPlus := Eventually.of_forall fun _ => ⟨rfl, rfl⟩

private def constCylMap : FloerCylinderMap torusTarget torusEnd torusEnd where
  u := ContinuousMap.const _ z0
  negative _ _ hmem := Eventually.of_forall fun _ t => hmem t
  positive _ _ hmem := Eventually.of_forall fun _ t => hmem t

private lemma constCylMap_smoothEndConst : IsSmoothEndConstantMap constCylMap :=
  ⟨contMDiff_const, ⟨0, fun _ _ => by simp [FloerCylinderMap.outward, constCylMap, torusEnd]⟩⟩

private lemma ibp_1d_smooth {α φ : ℝ → ℝ}
    (hα : ContDiff ℝ ∞ α) (hφ_cd : ContDiff ℝ 1 φ) (hφ_cs : HasCompactSupport φ) :
    (∫ t : ℝ, α t * deriv φ t) = -(∫ t : ℝ, deriv α t * φ t) := by
  obtain ⟨R, hR⟩ := hφ_cs.isCompact.isBounded.subset_closedBall (0 : ℝ)
  let M : ℝ := max R 1 + 1
  have hM0 : (0 : ℝ) ≤ M := by
    have : (1 : ℝ) ≤ max R 1 := le_max_right R 1
    dsimp [M]; linarith
  have hRM : R < M := by
    have : R ≤ max R 1 := le_max_left R 1
    dsimp [M]; linarith
  have hφ_out : ∀ t : ℝ, R < |t| → φ t = 0 := by
    intro t ht
    by_contra hne
    have hmem := hR (subset_tsupport φ hne)
    rw [Metric.mem_closedBall, dist_zero_right, Real.norm_eq_abs] at hmem
    linarith
  have hdφ_out : ∀ t : ℝ, R < |t| → deriv φ t = 0 := by
    intro t ht
    have hev : φ =ᶠ[𝓝 t] 0 := by
      filter_upwards [(isOpen_lt continuous_const continuous_abs).mem_nhds ht] with r hr
      exact hφ_out r hr
    rw [hev.deriv_eq]; exact deriv_const t 0
  have hLHS : (∫ t : ℝ, α t * deriv φ t) = ∫ t in (-M)..M, α t * deriv φ t := by
    rw [intervalIntegral.integral_of_le (by linarith), ← integral_indicator measurableSet_Ioc]
    congr 1; ext t
    by_cases ht : t ∈ Set.Ioc (-M) M
    · simp [Set.indicator_of_mem ht]
    · simp only [Set.indicator_of_not_mem ht]
      have : R < |t| := by
        rw [Set.mem_Ioc, not_and_or, not_lt, not_le] at ht
        rcases ht with h1 | h2
        · rw [abs_of_nonpos (by linarith)]; linarith
        · rw [abs_of_pos (by linarith)]; linarith
      rw [hdφ_out t this, mul_zero]
  have hRHS : (∫ t : ℝ, deriv α t * φ t) = ∫ t in (-M)..M, deriv α t * φ t := by
    rw [intervalIntegral.integral_of_le (by linarith), ← integral_indicator measurableSet_Ioc]
    congr 1; ext t
    by_cases ht : t ∈ Set.Ioc (-M) M
    · simp [Set.indicator_of_mem ht]
    · simp only [Set.indicator_of_not_mem ht]
      have : R < |t| := by
        rw [Set.mem_Ioc, not_and_or, not_lt, not_le] at ht
        rcases ht with h1 | h2
        · rw [abs_of_nonpos (by linarith)]; linarith
        · rw [abs_of_pos (by linarith)]; linarith
      rw [hφ_out t this, mul_zero]
  rw [hLHS, hRHS]
  have hibp := intervalIntegral.integral_mul_deriv_eq_deriv_mul
    (a := -M) (b := M) (u := α) (v := φ) (u' := deriv α) (v' := deriv φ)
    (fun t _ => (hα.differentiable (by simp) t).hasDerivAt)
    (fun t _ => (hφ_cd.differentiable le_rfl t).hasDerivAt)
    ((hα.continuous_deriv (by simp)).intervalIntegrable (-M) M)
    ((hφ_cd.continuous_deriv le_rfl).intervalIntegrable (-M) M)
  rw [hibp, hφ_out M (by rw [abs_of_nonneg hM0]; exact hRM),
    hφ_out (-M) (by rw [abs_neg, abs_of_nonneg hM0]; exact hRM)]
  ring

/-! ### 6. 2D Fubini weak-derivative lifting -/

private def planeToProd : PlaneCoord ≃ᵐ ℝ × ℝ :=
  (EuclideanSpace.measurableEquiv (Fin 2)).trans (MeasurableEquiv.finTwoArrow)

private lemma planeToProd_symm_apply (p : ℝ × ℝ) :
    planeToProd.symm p = !₂[p.1, p.2] := by
  ext i; fin_cases i <;> rfl

private lemma volume_preserving_planeToProd :
    MeasurePreserving planeToProd volume (volume.prod volume) := by
  rw [← Measure.volume_eq_prod]
  exact (MeasureTheory.volume_preserving_finTwoArrow ℝ).comp
    (EuclideanSpace.volume_preserving_measurableEquiv (Fin 2))

private lemma integral_planeCoord_eq_prod (F : PlaneCoord → ℝ) :
    (∫ y : PlaneCoord, F y) = ∫ p : ℝ × ℝ, F !₂[p.1, p.2] ∂(volume.prod volume) := by
  have h := (MeasurePreserving.symm planeToProd volume_preserving_planeToProd).integral_comp
    planeToProd.symm.measurableEmbedding F
  simpa [planeToProd_symm_apply] using h.symm

private lemma fderiv_planeDir0 {φ : PlaneCoord → ℝ} {y : PlaneCoord} (hφ : DifferentiableAt ℝ φ y) :
    fderiv ℝ φ y (planeDir 0) = deriv (fun t : ℝ => φ !₂[t, y 1]) (y 0) := by
  let t0 : ℝ := y 0
  have hy : !₂[t0, y 1] = y := by ext i; fin_cases i <;> rfl
  have hline : HasDerivAt (fun t : ℝ => !₂[t, y 1]) (planeDir 0) t0 := by
    have heq : (fun t : ℝ => !₂[t, y 1]) = fun t => y + (t - t0) • planeDir 0 := by
      ext t i; fin_cases i <;> simp [planeDir, t0]
    rw [heq]
    have h1 : HasDerivAt (fun t : ℝ => t - t0) (1 : ℝ) t0 := (hasDerivAt_id t0).sub_const t0
    have h2 : HasDerivAt (fun t : ℝ => (t - t0) • planeDir 0) ((1 : ℝ) • planeDir 0) t0 :=
      h1.smul_const (planeDir 0)
    simpa using h2.const_add y
  have hφ' : HasFDerivAt φ (fderiv ℝ φ y) !₂[t0, y 1] := hy.symm ▸ hφ.hasFDerivAt
  exact (hφ'.comp_hasDerivAt t0 hline).deriv.symm

private lemma fderiv_planeDir1 {φ : PlaneCoord → ℝ} {y : PlaneCoord} (hφ : DifferentiableAt ℝ φ y) :
    fderiv ℝ φ y (planeDir 1) = deriv (fun s : ℝ => φ !₂[y 0, s]) (y 1) := by
  let s0 : ℝ := y 1
  have hy : !₂[y 0, s0] = y := by ext i; fin_cases i <;> rfl
  have hline : HasDerivAt (fun s : ℝ => !₂[y 0, s]) (planeDir 1) s0 := by
    have heq : (fun s : ℝ => !₂[y 0, s]) = fun s => y + (s - s0) • planeDir 1 := by
      ext s i; fin_cases i <;> simp [planeDir, s0]
    rw [heq]
    have h1 : HasDerivAt (fun s : ℝ => s - s0) (1 : ℝ) s0 := (hasDerivAt_id s0).sub_const s0
    have h2 : HasDerivAt (fun s : ℝ => (s - s0) • planeDir 1) ((1 : ℝ) • planeDir 1) s0 :=
      h1.smul_const (planeDir 1)
    simpa using h2.const_add y
  have hφ' : HasFDerivAt φ (fderiv ℝ φ y) !₂[y 0, s0] := hy.symm ▸ hφ.hasFDerivAt
  exact (hφ'.comp_hasDerivAt s0 hline).deriv.symm

private lemma test_fderiv_isTest {U : Set PlaneCoord} {φ : PlaneCoord → ℝ}
    (hφ : IsChartTestFunction U φ) (v : PlaneCoord) :
    IsChartTestFunction U (fun y => fderiv ℝ φ y v) := by
  have hsub : Function.support (fun y => fderiv ℝ φ y v) ⊆ tsupport φ := by
    intro y hy
    by_contra hy'
    have hev : φ =ᶠ[𝓝 y] 0 := by
      filter_upwards [(isClosed_tsupport φ).isOpen_compl.mem_nhds hy'] with z hz
      by_contra hne; exact hz (subset_tsupport φ hne)
    have h0 : fderiv ℝ φ y v = 0 := by
      rw [hev.fderiv_eq]
      change fderiv ℝ (fun _ : PlaneCoord => (0 : ℝ)) y v = 0
      rw [fderiv_const]; simp
    exact hy h0
  refine ⟨fun m => ?_, ?_, (closure_minimal hsub (isClosed_tsupport φ)).trans hφ.2.2⟩
  · have hfd : ContDiff ℝ m (fderiv ℝ φ) := (hφ.1 (m + 1)).fderiv_right (by norm_cast)
    exact hfd.clm_apply contDiff_const
  · exact IsCompact.of_isClosed_subset hφ.2.1.isCompact (isClosed_tsupport _)
      (closure_minimal hsub (isClosed_tsupport φ))

private lemma setIntegral_eq_full_of_tsupport {U : Set PlaneCoord} (hU : MeasurableSet U)
    {F ψ : PlaneCoord → ℝ} (hsub : tsupport ψ ⊆ U) :
    (∫ y in U, F y * ψ y) = ∫ y : PlaneCoord, F y * ψ y := by
  rw [← integral_indicator hU]
  congr 1; ext y
  by_cases hy : y ∈ U
  · simp [Set.indicator_of_mem hy]
  · simp only [Set.indicator_of_not_mem hy]
    have h0 : ψ y = 0 := by by_contra hne; exact hy (hsub (subset_tsupport ψ hne))
    simp [h0]

private lemma continuous_vec2 : Continuous (fun p : ℝ × ℝ => (!₂[p.1, p.2] : PlaneCoord)) := by
  refine (EuclideanSpace.equiv (Fin 2) ℝ).symm.continuous.comp ?_
  exact continuous_pi fun i => by fin_cases i; exact continuous_fst; exact continuous_snd

private lemma chartWeakDeriv_const_coord {U : Set PlaneCoord} (hU : MeasurableSet U)
    (c : ℝ) (dir : Fin 2) :
    chartWeakDeriv U (planeDir dir) (fun _ => c) (fun _ => 0) := by
  refine ⟨locallyIntegrableOn_const c, locallyIntegrableOn_const 0, fun φ hφ => ?_⟩
  have hdφ := test_fderiv_isTest hφ (planeDir dir)
  have h0 : (∫ y in U, (0 : ℝ) * φ y) = 0 := by simp
  rw [h0, neg_zero, setIntegral_eq_full_of_tsupport hU hdφ.2.2, integral_planeCoord_eq_prod]
  have hint : Integrable (fun p : ℝ × ℝ => c * fderiv ℝ φ !₂[p.1, p.2] (planeDir dir))
      (volume.prod volume) := by
    rw [← Measure.volume_eq_prod]
    have hcont : Continuous (fun p : ℝ × ℝ => c * fderiv ℝ φ !₂[p.1, p.2] (planeDir dir)) :=
      continuous_const.mul ((hdφ.1 0).continuous.comp continuous_vec2)
    obtain ⟨R, hR⟩ := hdφ.2.1.isCompact.isBounded.subset_closedBall (0 : PlaneCoord)
    have hcs : HasCompactSupport (fun p : ℝ × ℝ => c * fderiv ℝ φ !₂[p.1, p.2] (planeDir dir)) := by
      refine HasCompactSupport.of_support_subset_isCompact
        (isCompact_Icc (a := -max R 1) (b := max R 1) |>.prod
          (isCompact_Icc (a := -max R 1) (b := max R 1))) ?_
      intro p hp
      have hne : fderiv ℝ φ !₂[p.1, p.2] (planeDir dir) ≠ 0 := right_ne_zero_of_mul hp
      have hmem := hR (subset_tsupport _ hne)
      rw [Metric.mem_closedBall, dist_zero_right] at hmem
      have hp1 : |p.1| ≤ R := (planeCoord_abs_le_norm !₂[p.1, p.2] 0).trans hmem
      have hp2 : |p.2| ≤ R := (planeCoord_abs_le_norm !₂[p.1, p.2] 1).trans hmem
      exact ⟨abs_le.mp (hp1.trans (le_max_left _ _)), abs_le.mp (hp2.trans (le_max_left _ _))⟩
    exact hcont.integrable_of_hasCompactSupport hcs
  fin_cases dir
  · rw [integral_prod_symm _ hint]
    refine integral_eq_zero_of_ae (Eventually.of_forall fun s => ?_)
    have hslice_cd : ContDiff ℝ 1 (fun t : ℝ => φ !₂[t, s]) := by
      have hline : ContDiff ℝ 1 (fun t : ℝ => (!₂[t, s] : PlaneCoord)) := by
        have : (fun t : ℝ => (!₂[t, s] : PlaneCoord)) = fun t => !₂[0, s] + t • planeDir 0 := by
          ext t i; fin_cases i <;> simp [planeDir]
        rw [this]; exact contDiff_const.add (contDiff_id.smul contDiff_const)
      exact (hφ.1 1).comp hline
    have hslice_cs : HasCompactSupport (fun t : ℝ => φ !₂[t, s]) := by
      obtain ⟨R, hR⟩ := hφ.2.1.isCompact.isBounded.subset_closedBall (0 : PlaneCoord)
      refine HasCompactSupport.of_support_subset_isCompact (isCompact_Icc (a := -max R 0) (b := max R 0)) ?_
      intro t ht
      have hmem := hR (subset_tsupport φ ht)
      rw [Metric.mem_closedBall, dist_zero_right] at hmem
      have ht1 : |t| ≤ R := (planeCoord_abs_le_norm !₂[t, s] 0).trans hmem
      exact abs_le.mp (ht1.trans (le_max_left _ _))
    have hfd_eq : ∀ t : ℝ, fderiv ℝ φ !₂[t, s] (planeDir 0) = deriv (fun r : ℝ => φ !₂[r, s]) t :=
      fun t => fderiv_planeDir0 ((hφ.1 1).differentiable le_rfl !₂[t, s])
    change (∫ t : ℝ, c * fderiv ℝ φ !₂[t, s] (planeDir 0)) = 0
    simp_rw [hfd_eq]
    rw [ibp_1d_smooth (α := fun _ => c) contDiff_const hslice_cd hslice_cs]
    have h0' : (∫ t : ℝ, deriv (fun _ : ℝ => c) t * φ !₂[t, s]) = 0 :=
      integral_eq_zero_of_ae (Eventually.of_forall fun t => by dsimp only; rw [deriv_const, zero_mul]; rfl)
    rw [h0', neg_zero]
  · rw [integral_prod _ hint]
    refine integral_eq_zero_of_ae (Eventually.of_forall fun t => ?_)
    have hslice_cd : ContDiff ℝ 1 (fun s : ℝ => φ !₂[t, s]) := by
      have hline : ContDiff ℝ 1 (fun s : ℝ => (!₂[t, s] : PlaneCoord)) := by
        have : (fun s : ℝ => (!₂[t, s] : PlaneCoord)) = fun s => !₂[t, 0] + s • planeDir 1 := by
          ext s i; fin_cases i <;> simp [planeDir]
        rw [this]; exact contDiff_const.add (contDiff_id.smul contDiff_const)
      exact (hφ.1 1).comp hline
    have hslice_cs : HasCompactSupport (fun s : ℝ => φ !₂[t, s]) := by
      obtain ⟨R, hR⟩ := hφ.2.1.isCompact.isBounded.subset_closedBall (0 : PlaneCoord)
      refine HasCompactSupport.of_support_subset_isCompact (isCompact_Icc (a := -max R 0) (b := max R 0)) ?_
      intro s hs
      have hmem := hR (subset_tsupport φ hs)
      rw [Metric.mem_closedBall, dist_zero_right] at hmem
      have hs1 : |s| ≤ R := (planeCoord_abs_le_norm !₂[t, s] 1).trans hmem
      exact abs_le.mp (hs1.trans (le_max_left _ _))
    have hfd_eq : ∀ s : ℝ, fderiv ℝ φ !₂[t, s] (planeDir 1) = deriv (fun r : ℝ => φ !₂[t, r]) s :=
      fun s => fderiv_planeDir1 ((hφ.1 1).differentiable le_rfl !₂[t, s])
    change (∫ s : ℝ, c * fderiv ℝ φ !₂[t, s] (planeDir 1)) = 0
    simp_rw [hfd_eq]
    rw [ibp_1d_smooth (α := fun _ => c) contDiff_const hslice_cd hslice_cs]
    have h0' : (∫ s : ℝ, deriv (fun _ : ℝ => c) s * φ !₂[t, s]) = 0 :=
      integral_eq_zero_of_ae (Eventually.of_forall fun s => by dsimp only; rw [deriv_const, zero_mul]; rfl)
    rw [h0', neg_zero]

private lemma constCylMap_weighted (δ : ℝ) : constCylMap.weighted 6 δ := by
  refine ⟨?_, ?_⟩
  · intro x V hV hVc _ n e i
    have hconst : (fun y : PlaneCoord => constCylMap.coord x e y i) =
        fun _ => e (extChartAt torusTarget.I x z0) i := rfl
    rw [hconst]
    set c : ℝ := e (extChartAt torusTarget.I x z0) i
    refine ⟨fun ab => if ab = (0, 0) then (fun _ => c) else (fun _ => 0), ?_⟩
    intro ab _
    have hzero_word : ∀ (w : List PlaneCoord), (∀ v ∈ w, ∃ d : Fin 2, v = planeDir d) →
        w ≠ [] → chartWeakDerivWord V w (fun _ => c) (fun _ => 0) := by
      intro w hmem hw
      induction w with
      | nil => exact (hw rfl).elim
      | cons v ws ih =>
        cases ws with
        | nil =>
          obtain ⟨d, rfl⟩ := hmem v (List.mem_cons_self _ _)
          exact ⟨fun _ => c, EventuallyEq.rfl, chartWeakDeriv_const_coord hV.measurableSet c d⟩
        | cons v' ws' =>
          refine ⟨fun _ => 0, ih (fun u hu => hmem u (List.mem_cons_of_mem _ hu))
            (List.cons_ne_nil v' ws'), locallyIntegrableOn_const 0,
            locallyIntegrableOn_const 0, fun _ _ => by simp⟩
    dsimp only
    by_cases h : ab = (0, 0)
    · rw [if_pos h, h]
      refine ⟨EventuallyEq.rfl, ?_⟩
      have hfin : volume V < ⊤ := lt_of_le_of_lt (measure_mono subset_closure) hVc.measure_lt_top
      haveI : IsFiniteMeasure (volume.restrict V) := ⟨by simpa using hfin⟩
      exact memℒp_const c
    · rw [if_neg h]
      have hne : chartDirectionWord ab ≠ [] := by
        intro hemp
        simp only [chartDirectionWord, List.append_eq_nil_iff, List.replicate_eq_nil_iff] at hemp
        exact h (Prod.ext hemp.1 hemp.2)
      have hmem : ∀ v ∈ chartDirectionWord ab, ∃ d : Fin 2, v = planeDir d := by
        intro v hv
        simp only [chartDirectionWord, List.mem_append, List.mem_replicate] at hv
        rcases hv with ⟨_, rfl⟩ | ⟨_, rfl⟩
        · exact ⟨0, rfl⟩
        · exact ⟨1, rfl⟩
      exact ⟨hzero_word _ hmem hne, Memℒp.zero⟩
  · intro b
    cases b with
    | false =>
      refine ⟨torusTube, 0, le_rfl, ?_, ?_⟩
      · intro _ _
        change z0 ∈ (t2Chart (0, 0)).source
        exact ⟨⟨0, ⟨by norm_num, by norm_num⟩, rfl⟩, ⟨0, ⟨by norm_num, by norm_num⟩, rfl⟩⟩
      · refine ⟨fun _ _ _ => 0, ?_, ?_⟩
        · intro i ab _
          have hlog0 : (fun y : PlaneCoord => constCylMap.logAt false torusTube y i) = fun _ => 0 := by
            ext y
            change (torusTube.log (y 0 : FloerTime) z0) i = 0
            exact congrFun (torusTube.log_center (y 0 : FloerTime)) i
          rw [hlog0]
          refine ⟨?_, fun _ => rfl, aestronglyMeasurable_const⟩
          unfold chartWeakDerivMulti
          induction (chartDirectionWord ab) with
          | nil => exact EventuallyEq.rfl
          | cons v ws ih =>
            exact ⟨fun _ => 0, ih, locallyIntegrableOn_const 0, locallyIntegrableOn_const 0,
              fun _ _ => by simp⟩
        · refine ENNReal.sum_lt_top.mpr fun i _ => ENNReal.sum_lt_top.mpr fun ab _ => ?_
          simp
    | true =>
      refine ⟨torusTube, 0, le_rfl, ?_, ?_⟩
      · intro _ _
        change z0 ∈ (t2Chart (0, 0)).source
        exact ⟨⟨0, ⟨by norm_num, by norm_num⟩, rfl⟩, ⟨0, ⟨by norm_num, by norm_num⟩, rfl⟩⟩
      · refine ⟨fun _ _ _ => 0, ?_, ?_⟩
        · intro i ab _
          have hlog0 : (fun y : PlaneCoord => constCylMap.logAt true torusTube y i) = fun _ => 0 := by
            ext y
            change (torusTube.log (y 0 : FloerTime) z0) i = 0
            exact congrFun (torusTube.log_center (y 0 : FloerTime)) i
          rw [hlog0]
          refine ⟨?_, fun _ => rfl, aestronglyMeasurable_const⟩
          unfold chartWeakDerivMulti
          induction (chartDirectionWord ab) with
          | nil => exact EventuallyEq.rfl
          | cons v ws ih =>
            exact ⟨fun _ => 0, ih, locallyIntegrableOn_const 0, locallyIntegrableOn_const 0,
              fun _ _ => by simp⟩
        · refine ENNReal.sum_lt_top.mpr fun i _ => ENNReal.sum_lt_top.mpr fun ab _ => ?_
          simp

open ImplicitAtlas.Impl.Full.XP.Completion.FredholmAnalysis.HoferGluing.Linear.IndexAdd

theorem orbit_bijective {T : FloerTarget} {p q r : FloerEnd T} {k : ℕ} {δ : ℝ}
    (hnt : Nontrivial T.E) (nd : NeckGluingData T p q r k δ) (rs : RotationSystem nd) :
    Function.Bijective rs.Dq := by
  obtain ⟨⟨Cn0⟩, hreal⟩ := rs.hDq
  obtain ⟨cp⟩ := constOrbitPack_exists hnt nd Cn0
  have hCn : ∀ w ξ η, rs.msq.rel w ξ → rs.mtq.rel (rs.Dq w) η →
      FloerWeakEquation cp.Cn .trajectory ξ η := fun w ξ η hξ hη =>
    (hreal cp.Cn w ξ hξ η (rs.mtq.isRealization.rep_mem _ _ hη)).1 hη
  have hinj : Function.Injective rs.Dq := constOrbit_inj nd rs cp hCn
  have hker : Subsingleton ↥(LinearMap.ker rs.Dq.toLinearMap) := by
    refine ⟨fun ⟨a, ha⟩ ⟨b, hb⟩ => Subtype.ext ?_⟩
    exact hinj ((LinearMap.mem_ker.1 ha).trans (LinearMap.mem_ker.1 hb).symm)
  have hidx := constOrbit_operatorIndex_eq_zero hnt nd rs
  unfold operatorIndex at hidx
  rw [Module.finrank_zero_of_subsingleton] at hidx
  haveI : FiniteDimensional ℝ (rs.Yq ⧸ LinearMap.range rs.Dq.toLinearMap) := rs.fredq.2.2
  have hd : Module.finrank ℝ (rs.Yq ⧸ LinearMap.range rs.Dq.toLinearMap) = 0 := by omega
  haveI : Subsingleton (rs.Yq ⧸ LinearMap.range rs.Dq.toLinearMap) :=
    Module.finrank_zero_iff.mp hd
  refine ⟨hinj, fun y => ?_⟩
  change y ∈ LinearMap.range rs.Dq.toLinearMap
  rw [← Submodule.Quotient.mk_eq_zero]
  exact Subsingleton.elim _ _

theorem torus_model :
    ∃ (δ : ℝ) (m : FloerModelledDatum torusTarget torusEnd torusEnd 6 δ),
      0 < δ ∧ δ < 1 ∧ m.stage.path = constPath ∧ m.stage.map = constCylMap ∧
      m.stage.path.matches m.stage.path ∧ IsSmoothEndConstantMap m.stage.map ∧
      Function.Bijective m.op ∧
      ∃ L₀ : ℝ, ∀ L : ℝ, L₀ ≤ L → ∃ d : FloerGluingDiagram m m,
        d.IsPregluing torusTube L ∧ d.L2Sub = ⊤ := by
  obtain ⟨_, δ, hδ0, hδ1, havoids⟩ :=
    ImplicitAtlas.Impl.Full.XP.TerminalAnalysis.RecoveredFredholm.FloerEndMap.floerEndAnalysis
      torusTarget torusEnd torusJ torusJ_compatible
  let s : FloerStage torusTarget torusEnd torusEnd 6 δ 4 :=
    { path := constPath
      small := ⟨le_rfl, hδ0, hδ1, havoids, havoids⟩
      map := constCylMap
      weighted := constCylMap_weighted δ
      left := fun _ _ => ⟨rfl, rfl⟩
      right := fun _ _ => ⟨rfl, rfl⟩ }
  let nd : NeckGluingData torusTarget torusEnd torusEnd torusEnd 6 δ :=
    { R := 4, hR := le_rfl, Jq := torusJ
      s₁ := s, s₂ := s, s₃ := s, sq := s
      smooth₁ := contMDiff_const, smooth₂ := contMDiff_const
      smooth₃ := contMDiff_const, smoothq := contMDiff_const
      sq_H := fun _ => rfl, sq_J := fun _ => rfl, sq_map := fun _ => rfl
      s₁_neck_H := fun _ _ => rfl, s₁_neck_J := fun _ _ => rfl, s₁_neck_map := fun _ _ => rfl
      s₂_neck_H := fun _ _ => rfl, s₂_neck_J := fun _ _ => rfl, s₂_neck_map := fun _ _ => rfl
      s₃_pos_H := fun _ _ => rfl, s₃_pos_J := fun _ _ => rfl, s₃_pos_map := fun _ _ => rfl
      s₃_neg_H := fun _ _ => rfl, s₃_neg_J := fun _ _ => rfl, s₃_neg_map := fun _ _ => rfl
      s₁_ends := fun _ _ => by rw [ite_self]; rfl
      s₂_ends := fun _ _ => by rw [ite_self]; rfl
      s₃_ends := fun _ _ => by rw [ite_self]; rfl }
  obtain ⟨rs⟩ := RotationSystem.exists nd
  let m : FloerModelledDatum torusTarget torusEnd torusEnd 6 δ :=
    { R := 4, stage := s, W := rs.Wq, Y := rs.Yq
      completeW := rs.cWq, completeY := rs.cYq
      op := rs.Dq, src := rs.msq, tgt := rs.mtq, models := rs.hDq, fredholm := rs.fredq }
  have hm : m.stage.path.matches m.stage.path := by
    change constPath.matches constPath
    simp [FloerCylinderPath.matches, constPath]
  have hnt : Nontrivial torusTarget.E := inferInstanceAs (Nontrivial (ℝ × ℝ))
  refine ⟨δ, m, hδ0, hδ1, rfl, rfl, hm, constCylMap_smoothEndConst,
    orbit_bijective hnt nd rs, ?_⟩
  exact ImplicitAtlas.Impl.Full.XP.Completion.FredholmAnalysis.HoferGluing.Preglue.proved.1
    m m hm torusTube

#print axioms orbit_bijective
#print axioms torus_model
end FixedNeckTorus
end
