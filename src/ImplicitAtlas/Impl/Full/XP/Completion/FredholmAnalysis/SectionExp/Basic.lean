import Mathlib
import ImplicitAtlas.Specs.Full.EL.SectionExpTransport
import ImplicitAtlas.Specs.Full.EL.SectionBanach
import ImplicitAtlas.Impl.Full.EL.SobolevSectionsBanach.Algebra
import ImplicitAtlas.Impl.Full.EL.TangentGeometryExp.Basic
import ImplicitAtlas.Impl.Full.XP.TerminalAnalysis.RecoveredFredholm.SectionBanach.Basic
import ImplicitAtlas.Impl.Full.XP.TerminalAnalysis.RecoveredFredholm.Elliptic.Cylindrical.Rellich.Order
import ImplicitAtlas.Impl.Full.XP.Completion.FredholmAnalysis.SectionExp.Comp.Basic
import ImplicitAtlas.Impl.Full.XP.Completion.FredholmAnalysis.SectionExp.Mult.Basic
import ImplicitAtlas.Impl.Full.XP.Completion.FredholmAnalysis.SectionExp.Nem.Basic

/-!
# Exponential charts on the Banach spaces of sections

Pardon, arXiv:1309.2370v6, B.1, B.5 and §C.3.  On the compact normalization the map
`ξ ↦ exp_u ξ` and its inverse `v ↦ log_u v` are smooth between the Sobolev spaces of sections and
maps, they respect the node and mark constraints in both directions, and fibrewise parallel
transport is a smooth family of isomorphisms of the spaces of order `k - 1`.

The smooth centre `u` and the unknown `ξ` are glued into one map with values in `ℝ^ι × ℝ^ι`, so
that all compositions are Nemytskii operators.
-/

noncomputable section

namespace ImplicitAtlas.Impl.Full.XP.Completion.FredholmAnalysis.SectionExp

open MeasureTheory Set Filter Metric
open scoped ENNReal Topology ContDiff
open ImplicitAtlas.Full.EL ImplicitAtlas.Full.EL.ExpSections
open ImplicitAtlas.Impl.Full.XP.Completion.FredholmAnalysis.SectionExp.Nem
open ImplicitAtlas.Full.EL.Impl.SobolevSectionsBanach.Algebra
  (sectionAlgebraFacts chartNorm_zero chartNorm_add_le chartNorm_smul)
open ImplicitAtlas.Full.EL.Impl.SobolevChartBanach
open ImplicitAtlas.Full.EL.Impl.TangentGeometryExp (trueTangentSpaceIsKernel localGeodesicConverse)
open ImplicitAtlas.Impl.Full.XP.TerminalAnalysis.RecoveredFredholm.LocalChart (localChartAnalysis)
open ImplicitAtlas.Impl.Full.XP.TerminalAnalysis.RecoveredFredholm.SectionBanach
  (sectionBanachAnalysis)
open ImplicitAtlas.Impl.Full.XP.TerminalAnalysis.RecoveredFredholm.Elliptic.Cylindrical.Rellich
  (isChartSobolev_mono_order chartSobolevNorm_mono_order)

set_option synthInstance.maxHeartbeats 400000
set_option maxHeartbeats 1000000

/-- Finite linear combinations in `W^{k,p}`. -/
theorem lin_comb {U : Set PlaneCoord} (hU : IsOpen U) (k : ℕ) (p : ℝ≥0∞) (hp : IsSobolevExponent p)
    {σ : Type*} (s : Finset σ) (c : σ → ℝ) (f : σ → PlaneCoord → ℝ)
    (hf : ∀ i, IsChartSobolev U k p (f i)) :
    IsChartSobolev U k p (fun x => ∑ i ∈ s, c i * f i x) ∧
      chartSobolevNorm U k p (fun x => ∑ i ∈ s, c i * f i x) ≤
        ∑ i ∈ s, |c i| * chartSobolevNorm U k p (f i) := by
  classical
  have hsmul : ∀ i, IsChartSobolev U k p (fun x => c i * f i x) := fun i => by
    obtain ⟨F, hF⟩ := hf i
    exact ⟨_, smulJet U k p (c i) _ F hF⟩
  induction s using Finset.induction with
  | empty =>
    simp only [Finset.sum_empty]
    exact ⟨⟨_, zeroJet U k p⟩, (chartNorm_zero U hU k p hp).le⟩
  | @insert j s hj ih =>
    simp only [Finset.sum_insert hj]
    refine ⟨?_, ?_⟩
    · obtain ⟨F, hF⟩ := hsmul j
      obtain ⟨G, hG⟩ := ih.1
      exact ⟨_, addJet U hU k p hp _ _ F G hF hG⟩
    · refine (chartNorm_add_le U hU k p hp _ _ (hsmul j) ih.1).trans ?_
      rw [chartNorm_smul U hU k p hp _ _ (hf j)]
      exact add_le_add le_rfl ih.2

theorem contOn_mulVec {ι : Type} [Fintype ι] {s : Set PlaneCoord} {M : PlaneCoord → Matrix ι ι ℝ}
    {v : PlaneCoord → ι → ℝ} (hM : ContinuousOn (fun y => fun i j => M y i j) s)
    (hv : ContinuousOn v s) : ContinuousOn (fun y => (M y).mulVec (v y)) s :=
  continuousOn_pi.mpr fun i => continuousOn_finset_sum _ fun j _ =>
    (continuousOn_pi.mp (continuousOn_pi.mp hM i) j).mul (continuousOn_pi.mp hv j)

variable {Surf A ι : Type} [TopologicalSpace Surf] [T2Space Surf] [CompactSpace Surf]
  [Fintype A] [Fintype ι] [DecidableEq ι] {S : ChartSystem Surf A}

/-- The coordinate bundle has a smooth atlas as soon as some bundle does. -/
theorem atlas_coord {ρ : Type} [Fintype ρ] [DecidableEq ρ] {T : BundleCocycle S ρ}
    (hT : SmoothNormalizedAtlas S T) (κ : Type) [Fintype κ] [DecidableEq κ] :
    SmoothNormalizedAtlas S (coordBundle S κ) :=
  ⟨hT.1, fun a b => ⟨(hT.2 a b).1, fun r => by
    show ContDiffOn ℝ r (fun _ : PlaneCoord => fun i j => (1 : Matrix κ κ ℝ) i j) _
    exact contDiffOn_const⟩⟩

/-- Membership in `W^{k,p}` only depends on the values on the chart targets. -/
theorem mem_of_eqOn (R : BundleCocycle S ι) (hR : SmoothNormalizedAtlas S R) {k : ℕ} {p : ℝ≥0∞}
    (hp : IsSobolevExponent p) {t t' : SectionFamily A ι} (ht : t ∈ sobolevSections S R k p)
    (h : ∀ a, ∀ y ∈ (S.chart a).target, t' a y = t a y) : t' ∈ sobolevSections S R k p := by
  refine ⟨fun a b => ?_, fun a i => ?_⟩
  · filter_upwards [ht.1 a b,
      ae_restrict_mem (isOpen_dom (atlas_coord hR ι) a b).measurableSet] with y h1 hy
    show t' b (phi S a b y) = (R.trans a b ((S.chart a).symm y)).mulVec (t' a y)
    rw [h b _ (phi_mem hy), h a y (mem_dom hy).1]
    exact h1
  · have h1 : (fun y => t a y i) =ᵐ[volume.restrict (S.core a)] (fun y => t' a y i) := by
      filter_upwards [ae_restrict_mem (S.isOpen_core a).measurableSet] with y hy
      rw [h a y ((subset_closure.trans (S.relCompact_core a).2) hy)]
    exact (((localChartAnalysis.2.2.2.1 (S.core a) (S.isOpen_core a) k p hp).2.1 _ _ h1)
      (ht.2 a i)).1

/-- Multiplication by a smooth frame matrix is a bounded operator. -/
theorem exists_frameOp {R1 R2 : BundleCocycle S ι}
    (hS : SmoothNormalizedAtlas S (coordBundle S ι)) (M : A → PlaneCoord → Matrix ι ι ℝ)
    (hM : ∀ a (r : ℕ), ContDiffOn ℝ r (fun y => fun i j => M a y i j) (S.chart a).target)
    (hov : ∀ a b x, x ∈ (S.chart a).source → x ∈ (S.chart b).source →
      M b (S.chart b x) * R1.trans a b x = R2.trans a b x * M a (S.chart a x))
    {k : ℕ} {p : ℝ≥0∞} (hp : IsSobolevExponent p)
    [NormedAddCommGroup (NormalizedClasses S R1 k p)]
    [NormedSpace ℝ (NormalizedClasses S R1 k p)]
    [NormedAddCommGroup (NormalizedClasses S R2 k p)]
    [NormedSpace ℝ (NormalizedClasses S R2 k p)]
    (h1 : RealizesSectionNorm S R1 k p) (h2 : RealizesSectionNorm S R2 k p) :
    ∃ B : NormalizedClasses S R1 k p →L[ℝ] NormalizedClasses S R2 k p,
      ∀ s : ↥(sobolevSections S R1 k p),
        ∃ h : (fun a y => (M a y).mulVec (s.val a y)) ∈ sobolevSections S R2 k p,
          B (sectionClass S R1 k p s) = sectionClass S R2 k p ⟨_, h⟩ := by
  have hmm := fun a => ImplicitAtlas.Full.EL.Impl.SobolevChartCalculus.matrixMultiplier ι
    (S.chart a).target (S.isOpen_target a) (M a) (hM a) k p hp (S.core a) (S.isOpen_core a)
    (S.relCompact_core a)
  choose C hC0 hC using hmm
  have hmem : ∀ s ∈ sobolevSections S R1 k p,
      (fun a y => (M a y).mulVec (s a y)) ∈ sobolevSections S R2 k p := by
    intro s hs
    refine ⟨fun a b => ?_, fun a => (hC a (s a) (hs.2 a)).1⟩
    filter_upwards [hs.1 a b, ae_restrict_mem (isOpen_dom hS a b).measurableSet] with y h1' hy
    obtain ⟨hya, hyb⟩ := mem_dom hy
    have h1'' : s b (phi S a b y) = (R1.trans a b ((S.chart a).symm y)).mulVec (s a y) := h1'
    show (M b (phi S a b y)).mulVec (s b (phi S a b y)) =
      (R2.trans a b ((S.chart a).symm y)).mulVec ((M a y).mulVec (s a y))
    have h := hov a b ((S.chart a).symm y) ((S.chart a).map_target hya) hyb
    rw [(S.chart a).right_inv hya] at h
    rw [h1'', Matrix.mulVec_mulVec, Matrix.mulVec_mulVec]
    exact congrArg (fun N : Matrix ι ι ℝ => N.mulVec (s a y)) h
  let f : NormalizedClasses S R1 k p → NormalizedClasses S R2 k p :=
    Quotient.lift (fun s : ↥(sobolevSections S R1 k p) =>
      sectionClass S R2 k p ⟨_, hmem s.val s.2⟩) (fun s t hst => by
        have h : SameSectionAE S s.val t.val := hst
        refine (sectionClass_eq_iff S R2 k p _ _).mpr fun a => ?_
        filter_upwards [h a] with y hy
        show (M a y).mulVec (s.val a y) = (M a y).mulVec (t.val a y)
        rw [hy])
  have hf : ∀ s : ↥(sobolevSections S R1 k p),
      f (sectionClass S R1 k p s) = sectionClass S R2 k p ⟨_, hmem s.val s.2⟩ := fun s => rfl
  have hlin := (sectionAlgebraFacts S R1 k p hp).1
  have hadd : ∀ x y, f (x + y) = f x + f y := by
    intro x y
    obtain ⟨s, rfl⟩ := exists_sectionClass x
    obtain ⟨t, rfl⟩ := exists_sectionClass y
    let u : ↥(sobolevSections S R1 k p) := ⟨s.val + t.val, hlin.2.1 _ s.2 _ t.2⟩
    rw [h1.2.2.1 s t u rfl, hf, hf, hf]
    refine (h2.2.2.1 _ _ _ ?_).symm
    funext a y
    show (M a y).mulVec (s.val a y) + (M a y).mulVec (t.val a y) =
      (M a y).mulVec (s.val a y + t.val a y)
    exact (Matrix.mulVec_add _ _ _).symm
  have hsmul : ∀ (c : ℝ) x, f (c • x) = c • f x := by
    intro c x
    obtain ⟨s, rfl⟩ := exists_sectionClass x
    let u : ↥(sobolevSections S R1 k p) := ⟨c • s.val, hlin.2.2 c _ s.2⟩
    rw [h1.2.2.2 c s u rfl, hf, hf]
    refine (h2.2.2.2 c _ _ ?_).symm
    funext a y
    show c • (M a y).mulVec (s.val a y) = (M a y).mulVec (c • s.val a y)
    exact (Matrix.mulVec_smul _ _ _).symm
  have hb : ∀ x, ‖f x‖ ≤ (∑ a, C a) * ‖x‖ := by
    intro x
    obtain ⟨s, rfl⟩ := exists_sectionClass x
    rw [hf, h2.2.1, h1.2.1]
    unfold sobolevNorm
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun a _ => ?_
    refine (hC a (s.val a) (s.2.2 a)).2.trans ?_
    exact mul_le_mul_of_nonneg_right
      (Finset.single_le_sum (fun b _ => (hC0 b).le) (Finset.mem_univ a))
      (Finset.sum_nonneg fun _ _ => ENNReal.toReal_nonneg)
  exact ⟨LinearMap.mkContinuous { toFun := f, map_add' := hadd, map_smul' := hsmul } (∑ a, C a) hb,
    fun s => ⟨hmem s.val s.2, hf s⟩⟩

/-- Lowering the order of differentiability is bounded. -/
theorem exists_down {ρ : Type} [Fintype ρ] [DecidableEq ρ] (R : BundleCocycle S ρ) {j k : ℕ}
    (hjk : j ≤ k) {p : ℝ≥0∞} (hp : IsSobolevExponent p)
    [NormedAddCommGroup (NormalizedClasses S R k p)] [NormedSpace ℝ (NormalizedClasses S R k p)]
    [NormedAddCommGroup (NormalizedClasses S R j p)] [NormedSpace ℝ (NormalizedClasses S R j p)]
    (h1 : RealizesSectionNorm S R k p) (h2 : RealizesSectionNorm S R j p) :
    ∃ D : NormalizedClasses S R k p →L[ℝ] NormalizedClasses S R j p,
      ∀ s : ↥(sobolevSections S R k p), ∃ h : s.val ∈ sobolevSections S R j p,
        D (sectionClass S R k p s) = sectionClass S R j p ⟨s.val, h⟩ := by
  have hmem : ∀ s ∈ sobolevSections S R k p, s ∈ sobolevSections S R j p :=
    fun s hs => ⟨hs.1, fun a i => isChartSobolev_mono_order hjk (hs.2 a i)⟩
  let f : NormalizedClasses S R k p → NormalizedClasses S R j p :=
    Quotient.lift (fun s : ↥(sobolevSections S R k p) =>
      sectionClass S R j p ⟨_, hmem s.val s.2⟩) (fun s t hst => by
        have h : SameSectionAE S s.val t.val := hst
        exact (sectionClass_eq_iff S R j p _ _).mpr h)
  have hf : ∀ s : ↥(sobolevSections S R k p),
      f (sectionClass S R k p s) = sectionClass S R j p ⟨_, hmem s.val s.2⟩ := fun s => rfl
  have hlin := (sectionAlgebraFacts S R k p hp).1
  have hadd : ∀ x y, f (x + y) = f x + f y := by
    intro x y
    obtain ⟨s, rfl⟩ := exists_sectionClass x
    obtain ⟨t, rfl⟩ := exists_sectionClass y
    let u : ↥(sobolevSections S R k p) := ⟨s.val + t.val, hlin.2.1 _ s.2 _ t.2⟩
    rw [h1.2.2.1 s t u rfl, hf, hf, hf]
    exact (h2.2.2.1 _ _ _ rfl).symm
  have hsmul : ∀ (c : ℝ) x, f (c • x) = c • f x := by
    intro c x
    obtain ⟨s, rfl⟩ := exists_sectionClass x
    let u : ↥(sobolevSections S R k p) := ⟨c • s.val, hlin.2.2 c _ s.2⟩
    rw [h1.2.2.2 c s u rfl, hf, hf]
    exact (h2.2.2.2 c _ _ rfl).symm
  have hb : ∀ x, ‖f x‖ ≤ 1 * ‖x‖ := by
    intro x
    obtain ⟨s, rfl⟩ := exists_sectionClass x
    rw [hf, h2.2.1, h1.2.1, one_mul]
    refine Finset.sum_le_sum fun a _ => Finset.sum_le_sum fun i _ => ?_
    exact (chartSobolevNorm_mono_order (S.isOpen_core a) hjk hp (s.2.2 a i)).2
  exact ⟨LinearMap.mkContinuous { toFun := f, map_add' := hadd, map_smul' := hsmul } 1 hb,
    fun s => ⟨hmem s.val s.2, hf s⟩⟩

/-- Multiplication by matrices whose coefficients are maps of order `j`, after the projection `π`
onto a space of matrices commuting with the transition functions. -/
theorem exists_matMul {R : BundleCocycle S ι}
    (hS : SmoothNormalizedAtlas S (coordBundle S (ι × ι))) (hR : SmoothNormalizedAtlas S R)
    (π : Matrix ι ι ℝ →ₗ[ℝ] Matrix ι ι ℝ)
    (hπ : ∀ a b x, x ∈ (S.chart a).source → x ∈ (S.chart b).source →
      ∀ N, π N * R.trans a b x = R.trans a b x * π N)
    {j : ℕ} {p : ℝ≥0∞} (hp : IsSobolevExponent p) (hj : ChartSobolevPointwiseCondition j 0 p)
    [NormedAddCommGroup (MapSpace S (ι × ι) j p)] [NormedSpace ℝ (MapSpace S (ι × ι) j p)]
    [NormedAddCommGroup (NormalizedClasses S R j p)] [NormedSpace ℝ (NormalizedClasses S R j p)]
    (hRm : RealizesSectionNorm S (coordBundle S (ι × ι)) j p)
    (hRY : RealizesSectionNorm S R j p) :
    ∃ B : MapSpace S (ι × ι) j p →L[ℝ]
        NormalizedClasses S R j p →L[ℝ] NormalizedClasses S R j p,
      ∀ m (t : ↥(sobolevSections S R j p)),
        ∃ h : (fun a y => (π (Matrix.of fun i i' => rep hS hp hj m a y (i, i'))).mulVec
            (t.val a y)) ∈ sobolevSections S R j p,
          B m (sectionClass S R j p t) = sectionClass S R j p ⟨_, h⟩ := by
  obtain ⟨C, hC, hm⟩ :=
    ImplicitAtlas.Impl.Full.XP.Completion.FredholmAnalysis.SectionExp.Mult.mult_bound
      Surf A (ι × ι) ι S R hR j p hp hj
  let N : (ι × ι → ℝ) → Matrix ι ι ℝ := fun w => π (Matrix.of fun i i' => w (i, i'))
  let E : ι × ι → Matrix ι ι ℝ := fun c =>
    π (Matrix.of fun i i' => if (i, i') = c then 1 else 0)
  have hNE : ∀ w, N w = ∑ c, w c • E c := by
    intro w
    have h : (Matrix.of fun i i' => w (i, i')) =
        ∑ c : ι × ι, w c • Matrix.of (fun i i' => if (i, i') = c then (1 : ℝ) else 0) := by
      ext i i'
      simp [Matrix.sum_apply, Finset.sum_ite_eq]
    show π _ = _
    rw [h, map_sum]
    exact Finset.sum_congr rfl fun c _ => LinearMap.map_smul π _ _
  have hNadd : ∀ w w', N (w + w') = N w + N w' := fun w w' =>
    LinearMap.map_add π (Matrix.of fun i i' => w (i, i')) (Matrix.of fun i i' => w' (i, i'))
  have hNsmul : ∀ (c : ℝ) w, N (c • w) = c • N w := fun c w =>
    LinearMap.map_smul π c (Matrix.of fun i i' => w (i, i'))
  have hcomp : ∀ (w : ι × ι → ℝ) (v : ι → ℝ) (i : ι),
      (N w).mulVec v i = ∑ x : (ι × ι) × ι, E x.1 i x.2 * (w x.1 * v x.2) := by
    intro w v i
    rw [Fintype.sum_prod_type, hNE]
    show (∑ i', (∑ c, w c • E c) i i' * v i') = _
    simp only [Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, Finset.sum_mul]
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun c _ => Finset.sum_congr rfl fun i' _ => by ring
  set K : ℝ := ∑ _a : A, ∑ i : ι, ∑ x : (ι × ι) × ι, |E x.1 i x.2| * C with hKdef
  have hmem : ∀ (w : SectionFamily A (ι × ι)) (t : SectionFamily A ι), IsRep S (ι × ι) j p w →
      t ∈ sobolevSections S R j p →
      (fun a y => (N (w a y)).mulVec (t a y)) ∈ sobolevSections S R j p ∧
        sobolevNorm S j p (fun a y => (N (w a y)).mulVec (t a y)) ≤
          K * sobolevNorm S j p w * sobolevNorm S j p t := by
    intro w t hw ht
    have hprod := fun (a : A) (x : (ι × ι) × ι) => hm w t hw.1 ht a x.1 x.2
    have e : ∀ a i, (fun y => (N (w a y)).mulVec (t a y) i) =
        fun y => ∑ x : (ι × ι) × ι, E x.1 i x.2 * (w a y x.1 * t a y x.2) :=
      fun a i => funext fun y => hcomp _ _ _
    have hlc := fun (a : A) (i : ι) => lin_comb (S.isOpen_core a) j p hp Finset.univ
      (fun x : (ι × ι) × ι => E x.1 i x.2) (fun x y => w a y x.1 * t a y x.2)
      (fun x => (hprod a x).1)
    refine ⟨⟨fun a b => ?_, fun a i => ?_⟩, ?_⟩
    · filter_upwards [ht.1 a b, ae_restrict_mem (isOpen_dom hS a b).measurableSet] with y h1 hy
      obtain ⟨hya, hyb⟩ := mem_dom hy
      have hw' : w b (phi S a b y) = w a y := Nem.compat hS hw a b y hy
      have h1' : t b (phi S a b y) = (R.trans a b ((S.chart a).symm y)).mulVec (t a y) := h1
      show (N (w b (phi S a b y))).mulVec (t b (phi S a b y)) =
        (R.trans a b ((S.chart a).symm y)).mulVec ((N (w a y)).mulVec (t a y))
      rw [hw', h1', Matrix.mulVec_mulVec, Matrix.mulVec_mulVec]
      exact congrArg (fun B : Matrix ι ι ℝ => B.mulVec (t a y))
        (hπ a b _ ((S.chart a).map_target hya) hyb _)
    · show IsChartSobolev (S.core a) j p (fun y => (N (w a y)).mulVec (t a y) i)
      rw [e a i]
      exact (hlc a i).1
    · have hterm : ∀ a i, chartSobolevNorm (S.core a) j p (fun y => (N (w a y)).mulVec (t a y) i) ≤
          (∑ x : (ι × ι) × ι, |E x.1 i x.2| * C) *
            (sobolevNorm S j p w * sobolevNorm S j p t) := by
        intro a i
        rw [e a i, Finset.sum_mul]
        refine (hlc a i).2.trans (Finset.sum_le_sum fun x _ => ?_)
        rw [mul_assoc]
        refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg _)
        rw [← mul_assoc]
        exact (hprod a x).2
      refine (Finset.sum_le_sum fun a _ => Finset.sum_le_sum fun i _ => hterm a i).trans_eq ?_
      rw [hKdef, mul_assoc]
      simp only [Finset.sum_mul]
  choose T hT using fun η : NormalizedClasses S R j p => exists_sectionClass η
  let B0 : MapSpace S (ι × ι) j p → NormalizedClasses S R j p → NormalizedClasses S R j p :=
    fun m η => sectionClass S R j p ⟨_, (hmem _ _ (rep_isRep hS hp hj m) (T η).2).1⟩
  have hB : ∀ m (t : ↥(sobolevSections S R j p)), B0 m (sectionClass S R j p t) =
      sectionClass S R j p ⟨_, (hmem _ _ (rep_isRep hS hp hj m) t.2).1⟩ := by
    intro m t
    refine (sectionClass_eq_iff S R j p _ _).mpr fun a => ?_
    filter_upwards [(sectionClass_eq_iff S R j p _ _).mp (hT (sectionClass S R j p t)) a]
      with y hy
    show (N (rep hS hp hj m a y)).mulVec ((T (sectionClass S R j p t)).val a y) =
      (N (rep hS hp hj m a y)).mulVec (t.val a y)
    rw [hy]
  have hlin := (sectionAlgebraFacts S R j p hp).1
  have key : ∀ (u v w : ↥(sobolevSections S R j p)),
      (∀ a, ∀ y ∈ (S.chart a).target, w.val a y = u.val a y + v.val a y) →
      sectionClass S R j p u + sectionClass S R j p v = sectionClass S R j p w := by
    intro u v w h
    rw [hRY.2.2.1 u v ⟨_, hlin.2.1 _ u.2 _ v.2⟩ rfl]
    refine (sectionClass_eq_iff S R j p _ _).mpr fun a => ?_
    filter_upwards [ae_restrict_mem (S.isOpen_target a).measurableSet] with y hy
    exact (h a y hy).symm
  have keys : ∀ (c : ℝ) (u w : ↥(sobolevSections S R j p)),
      (∀ a, ∀ y ∈ (S.chart a).target, w.val a y = c • u.val a y) →
      c • sectionClass S R j p u = sectionClass S R j p w := by
    intro c u w h
    rw [hRY.2.2.2 c u ⟨_, hlin.2.2 c _ u.2⟩ rfl]
    refine (sectionClass_eq_iff S R j p _ _).mpr fun a => ?_
    filter_upwards [ae_restrict_mem (S.isOpen_target a).measurableSet] with y hy
    exact (h a y hy).symm
  have add_left : ∀ m m' η, B0 (m + m') η = B0 m η + B0 m' η := by
    intro m m' η
    refine (key _ _ _ fun a y hy => ?_).symm
    show (N (rep hS hp hj (m + m') a y)).mulVec ((T η).val a y) =
      (N (rep hS hp hj m a y)).mulVec ((T η).val a y) +
        (N (rep hS hp hj m' a y)).mulVec ((T η).val a y)
    rw [rep_add hS hp hj hRm m m' a y hy, hNadd, Matrix.add_mulVec]
  have smul_left : ∀ (c : ℝ) m η, B0 (c • m) η = c • B0 m η := by
    intro c m η
    refine (keys c _ _ fun a y hy => ?_).symm
    show (N (rep hS hp hj (c • m) a y)).mulVec ((T η).val a y) =
      c • (N (rep hS hp hj m a y)).mulVec ((T η).val a y)
    rw [rep_smul hS hp hj hRm c m a y hy, hNsmul, Matrix.smul_mulVec_assoc]
  have add_right : ∀ m η η', B0 m (η + η') = B0 m η + B0 m η' := by
    intro m η η'
    have e : B0 m (η + η') =
        B0 m (sectionClass S R j p ⟨_, hlin.2.1 _ (T η).2 _ (T η').2⟩) := by
      rw [← hRY.2.2.1 (T η) (T η') ⟨_, hlin.2.1 _ (T η).2 _ (T η').2⟩ rfl, hT, hT]
    rw [e, hB]
    refine (key _ _ _ fun a y _ => ?_).symm
    exact Matrix.mulVec_add _ _ _
  have smul_right : ∀ (c : ℝ) m η, B0 m (c • η) = c • B0 m η := by
    intro c m η
    have e : B0 m (c • η) = B0 m (sectionClass S R j p ⟨_, hlin.2.2 c _ (T η).2⟩) := by
      rw [← hRY.2.2.2 c (T η) ⟨_, hlin.2.2 c _ (T η).2⟩ rfl, hT]
    rw [e, hB]
    refine (keys c _ _ fun a y _ => ?_).symm
    show (N (rep hS hp hj m a y)).mulVec (c • (T η).val a y) =
      c • (N (rep hS hp hj m a y)).mulVec ((T η).val a y)
    exact Matrix.mulVec_smul _ _ _
  refine ⟨LinearMap.mkContinuous₂ (LinearMap.mk₂ ℝ B0 add_left smul_left add_right smul_right) K
    (fun m η => ?_), fun m t => ⟨(hmem _ _ (rep_isRep hS hp hj m) t.2).1, hB m t⟩⟩
  show ‖B0 m η‖ ≤ K * ‖m‖ * ‖η‖
  have e : ‖η‖ = sobolevNorm S j p (T η).val := by rw [← hRY.2.1, hT]
  rw [e, norm_rep hS hp hj hRm m]
  exact (le_of_eq (hRY.2.1 _)).trans (hmem _ _ (rep_isRep hS hp hj m) (T η).2).2

/-- Two maps glued into one with values in the product. -/
theorem pair_isRep {k : ℕ} {p : ℝ≥0∞} {v w : SectionFamily A ι} (hv : IsRep S ι k p v)
    (hw : IsRep S ι k p w) : IsRep S (ι ⊕ ι) k p (fun a y => Sum.elim (v a y) (w a y)) := by
  refine ⟨⟨fun a b => ?_, fun a c => ?_⟩, fun a => continuousOn_pi.mpr fun c => ?_⟩
  · filter_upwards [hv.1.1 a b, hw.1.1 a b] with y h1 h2
    have e1 : v b (phi S a b y) = v a y := h1.trans (Matrix.one_mulVec _)
    have e2 : w b (phi S a b y) = w a y := h2.trans (Matrix.one_mulVec _)
    show Sum.elim (v b (phi S a b y)) (w b (phi S a b y)) =
      Matrix.mulVec (1 : Matrix (ι ⊕ ι) (ι ⊕ ι) ℝ) (Sum.elim (v a y) (w a y))
    rw [Matrix.one_mulVec, e1, e2]
  · cases c with
    | inl i => exact hv.1.2 a i
    | inr i => exact hw.1.2 a i
  · cases c with
    | inl i => exact (continuous_apply i).comp_continuousOn (hv.2 a)
    | inr i => exact (continuous_apply i).comp_continuousOn (hw.2 a)

omit [T2Space Surf] [CompactSpace Surf] in
/-- Point values of a continuous representative. -/
theorem pointValue_iff {s : SectionFamily A ι} {a : A}
    (hs : ContinuousOn (s a) (S.chart a).target) (z : Surf) (v : ι → ℝ) :
    IsPointValue S s a z v ↔ z ∈ (S.chart a).source ∧ v = s a (S.chart a z) := by
  constructor
  · rintro ⟨hz, G, V, hV, hzV, hVt, hG, hae, rfl⟩
    exact ⟨hz, (eqOn_of_ae hV hae (hs.mono hVt) hG hzV).symm⟩
  · rintro ⟨hz, rfl⟩
    exact ⟨hz, s a, (S.chart a).target, S.isOpen_target a, (S.chart a).map_source hz,
      Subset.rfl, hs, EventuallyEq.rfl, rfl⟩

omit [T2Space Surf] [CompactSpace Surf] [Fintype A] in
theorem matchedMap_congr {I J : Type} (n : I → NodePair S ι) (q : J → MarkedPoint S)
    (D : J → Set (ι → ℝ)) {v w : SectionFamily A ι}
    (h : ∀ a, ∀ z ∈ (S.chart a).target, v a z = w a z) :
    MatchedMap n q D v ↔ MatchedMap n q D w := by
  unfold MatchedMap atMark
  refine and_congr (forall_congr' fun i => ?_) (forall_congr' fun j => ?_)
  · rw [h _ _ ((S.chart _).map_source (n i).mem_plus),
      h _ _ ((S.chart _).map_source (n i).mem_minus)]
  · rw [h _ _ ((S.chart _).map_source (q j).mem)]

theorem contRep_of_eqOn {κ : Type} [Fintype κ] [DecidableEq κ]
    (hS : SmoothNormalizedAtlas S (coordBundle S κ)) {k : ℕ} {p : ℝ≥0∞}
    (hp : IsSobolevExponent p) (hk : ChartSobolevPointwiseCondition k 0 p)
    (x : MapSpace S ι k p) (t : SectionFamily A ι)
    (h : ∀ a, ∀ y ∈ (S.chart a).target, t a y = rep hS hp hk x a y) : ContinuousRep x t := by
  have ht : t ∈ sobolevSections S (coordBundle S ι) k p :=
    mem_of_eqOn (coordBundle S ι) (atlas_coord hS ι) hp (rep_isRep hS hp hk x).1 h
  refine ⟨⟨ht, ?_⟩, fun a => ((rep_isRep hS hp hk x).2 a).congr (h a)⟩
  refine Eq.trans ((sectionClass_eq_iff S _ k p _ _).mpr fun a => ?_) (rep_class hS hp hk x)
  filter_upwards [ae_restrict_mem (S.isOpen_target a).measurableSet] with y hy
  exact h a y hy

/-- A smooth centre is a Sobolev map. -/
theorem center_isRep {T : BundleCocycle S ι} (hT : SmoothNormalizedAtlas S T)
    {u : SectionFamily A ι} (hu : SmoothCenter S u) {k : ℕ} {p : ℝ≥0∞}
    (hp : IsSobolevExponent p) (hk : ChartSobolevPointwiseCondition k 0 p) :
    IsRep S ι k p u := by
  have hcore : ∀ a i, IsChartSobolev (S.core a) k p (fun y => u a y i) := by
    intro a i
    obtain ⟨δ, hδ, hδs⟩ := (S.relCompact_core a).1.exists_cthickening_subset_open
      (S.isOpen_target a) (S.relCompact_core a).2
    have hVc : closure (thickening δ (closure (S.core a))) ⊆
        cthickening δ (closure (S.core a)) := closure_thickening_subset_cthickening _ _
    have hVcpt : IsCompact (closure (thickening δ (closure (S.core a)))) :=
      ((S.relCompact_core a).1.cthickening).of_isClosed_subset isClosed_closure hVc
    obtain ⟨C, hC⟩ :=
      ImplicitAtlas.Impl.Full.XP.Completion.FredholmAnalysis.SectionExp.Comp.comp_bound
        (thickening δ (closure (S.core a))) (S.core a) isOpen_thickening (S.isOpen_core a)
        ⟨(S.relCompact_core a).1, self_subset_thickening hδ _⟩ (Fin 0)
        ((S.chart a).target ×ˢ Set.univ) ((S.isOpen_target a).prod isOpen_univ)
        (fun w => u a w.1 i)
        (fun r => (contDiffOn_pi.mp (hu.1 a r) i).comp contDiff_fst.contDiffOn (fun w hw => hw.1))
        (closure (thickening δ (closure (S.core a))) ×ˢ {0}) (hVcpt.prod isCompact_singleton)
        (prod_mono (hVc.trans hδs) (subset_univ _)) k p hp hk 0
    exact (hC (fun _ => 0) continuousOn_const (fun y hy => ⟨subset_closure hy, rfl⟩)
      (fun c => c.elim0) (fun c => c.elim0)).1
  refine ⟨⟨fun a b => ?_, hcore⟩, fun a => (hu.1 a 1).continuousOn⟩
  filter_upwards [ae_restrict_mem (isOpen_dom (atlas_coord hT ι) a b).measurableSet] with y hy
  obtain ⟨hya, hyb⟩ := mem_dom hy
  show u b (phi S a b y) = Matrix.mulVec (1 : Matrix ι ι ℝ) (u a y)
  rw [Matrix.one_mulVec]
  have h := hu.2 a b ((S.chart a).symm y) ((S.chart a).map_target hya) hyb
  rw [(S.chart a).right_inv hya] at h
  exact h.symm

/-- The exponential charts and the transport on the compact normalization. -/
theorem chart_analysis (E : ExpTransportData ι) (hE : SmoothExpTransport E) {I J : Type}
    [Fintype I] [Fintype J] (T : BundleCocycle S ι) (F : Frame S T) (u : SectionFamily A ι)
    (n : I → NodePair S ι) (q : J → MarkedPoint S) (D : J → Set (ι → ℝ)) (k : ℕ) (p : ℝ≥0∞) :
    CompactChartAnalysis E F u n q D k p := by
  intro hS hc hp hk
  have hSι : SmoothNormalizedAtlas S (coordBundle S ι) := atlas_coord hS ι
  have hSσ : SmoothNormalizedAtlas S (coordBundle S (ι ⊕ ι)) := atlas_coord hS (ι ⊕ ι)
  have hSπ : SmoothNormalizedAtlas S (coordBundle S (ι × ι)) := atlas_coord hS (ι × ι)
  refine ⟨sectionBanachAnalysis_spec sectionBanachAnalysis S T hS k p hp,
    sectionBanachAnalysis_spec sectionBanachAnalysis S (coordBundle S ι) hSι k p hp, ?_⟩
  intro _ _ _ _ hRX hRM
  intro O W hO hW _ _ hOu hWu
  obtain ⟨nP, mP, hRP⟩ :=
    sectionBanachAnalysis_spec sectionBanachAnalysis S (coordBundle S (ι ⊕ ι)) hSσ k p hp
  letI := nP
  letI := mP
  -- the frame
  have hinv_ov : ∀ a b x, x ∈ (S.chart a).source → x ∈ (S.chart b).source →
      F.inMat b (S.chart b x) * (coordBundle S ι).trans a b x =
        T.trans a b x * F.inMat a (S.chart a x) := by
    intro a b x ha hb
    show F.inMat b (S.chart b x) * (1 : Matrix ι ι ℝ) = _
    rw [Matrix.mul_one]
    have hat := (S.chart a).map_source ha
    have hbt := (S.chart b).map_source hb
    have h := F.overlap a b x ha hb
    calc F.inMat b (S.chart b x)
        = F.inMat b (S.chart b x) * (F.outMat a (S.chart a x) * F.inMat a (S.chart a x)) := by
          rw [(F.inv a _ hat).1, Matrix.mul_one]
      _ = F.inMat b (S.chart b x) * F.outMat b (S.chart b x) * T.trans a b x *
            F.inMat a (S.chart a x) := by
          rw [← h]
          simp only [Matrix.mul_assoc]
      _ = T.trans a b x * F.inMat a (S.chart a x) := by
          rw [(F.inv b _ hbt).2, Matrix.one_mul]
  obtain ⟨Θ, hΘ⟩ := exists_frameOp (R1 := T) (R2 := coordBundle S ι) hSι F.outMat
    (fun a r => (F.smooth a r).1)
    (fun a b x ha hb => (F.overlap a b x ha hb).trans (Matrix.one_mul _).symm) hp hRX hRM
  obtain ⟨Θi, hΘi⟩ := exists_frameOp (R1 := coordBundle S ι) (R2 := T) hSι F.inMat
    (fun a r => (F.smooth a r).2) hinv_ov hp hRM hRX
  have hΘΘi : ∀ y : MapSpace S ι k p, Θ (Θi y) = y := by
    intro y
    obtain ⟨s, rfl⟩ := exists_sectionClass y
    obtain ⟨h1, e1⟩ := hΘi s
    obtain ⟨h2, e2⟩ := hΘ ⟨_, h1⟩
    rw [e1, e2]
    refine (sectionClass_eq_iff S _ k p _ _).mpr fun a => ?_
    filter_upwards [ae_restrict_mem (S.isOpen_target a).measurableSet] with z hz
    show (F.outMat a z).mulVec ((F.inMat a z).mulVec (s.val a z)) = s.val a z
    rw [Matrix.mulVec_mulVec, (F.inv a z hz).1, Matrix.one_mulVec]
  have hΘiΘ : ∀ x : NormalizedClasses S T k p, Θi (Θ x) = x := by
    intro x
    obtain ⟨s, rfl⟩ := exists_sectionClass x
    obtain ⟨h1, e1⟩ := hΘ s
    obtain ⟨h2, e2⟩ := hΘi ⟨_, h1⟩
    rw [e1, e2]
    refine (sectionClass_eq_iff S _ k p _ _).mpr fun a => ?_
    filter_upwards [ae_restrict_mem (S.isOpen_target a).measurableSet] with z hz
    show (F.inMat a z).mulVec ((F.outMat a z).mulVec (s.val a z)) = s.val a z
    rw [Matrix.mulVec_mulVec, (F.inv a z hz).2, Matrix.one_mulVec]
  -- the pairing with the centre
  have hu : IsRep S ι k p u := center_isRep hS hc.1 hp hk
  have hu0 : IsRep S ι k p (0 : SectionFamily A ι) :=
    ⟨(sectionAlgebraFacts S (coordBundle S ι) k p hp).1.1, fun a => continuousOn_const⟩
  have hz0 : sectionClass S (coordBundle S ι) k p ⟨0, hu0.1⟩ = 0 := by
    have h := hRM.2.2.2 0 ⟨0, hu0.1⟩ ⟨0, hu0.1⟩ (zero_smul _ _)
    rw [zero_smul] at h
    exact h.symm
  have h0' : ∀ a, ∀ z ∈ (S.chart a).target,
      rep hSι hp hk (0 : MapSpace S ι k p) a z = 0 :=
    fun a z hz => rep_eqOn hSι hp hk hu0 hz0 a hz
  let ΦJ : (ι → ℝ) → (ι ⊕ ι → ℝ) := fun w => Sum.elim 0 w
  have hΦJ : ∀ r : ℕ, ContDiffOn ℝ r ΦJ Set.univ := fun r => by
    refine (contDiff_pi.mpr fun c => ?_).contDiffOn
    cases c with
    | inl i => exact contDiff_const
    | inr i => exact (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : ι => ℝ) i).contDiff
  have hvu : valSet hSι hp hk (Set.univ : Set (ι → ℝ)) = Set.univ :=
    eq_univ_of_forall fun x a y _ => mem_univ _
  set w₀ : MapSpace S (ι ⊕ ι) k p :=
    sectionClass S (coordBundle S (ι ⊕ ι)) k p ⟨_, (pair_isRep hu hu0).1⟩ with hw₀
  set Af : MapSpace S ι k p → MapSpace S (ι ⊕ ι) k p :=
    fun v => w₀ + nem hSι hp hk (μ := ι ⊕ ι) ΦJ v with hAf
  have rep_A : ∀ v a, ∀ y ∈ (S.chart a).target,
      rep hSι hp hk (Af v) a y = Sum.elim (u a y) (rep hSι hp hk v a y) := by
    intro v a y hy
    have h0 : rep hSι hp hk w₀ a y = Sum.elim (u a y) 0 :=
      rep_eqOn hSι hp hk (pair_isRep hu hu0) rfl a hy
    have hJ : rep hSι hp hk (nem hSι hp hk (μ := ι ⊕ ι) ΦJ v) a y = ΦJ (rep hSι hp hk v a y) :=
      rep_nem hSι hp hk isOpen_univ ΦJ hΦJ (by rw [hvu]; trivial) a y hy
    show rep hSι hp hk (w₀ + nem hSι hp hk (μ := ι ⊕ ι) ΦJ v) a y = _
    rw [rep_add hSι hp hk hRP _ _ a y hy, h0, hJ]
    funext c
    cases c <;> simp [ΦJ]
  have hA : ∀ r : ℕ, ContDiff ℝ r Af := fun r => by
    have h := contDiffOn_nem hSι hp hk hRM hRP isOpen_univ ΦJ hΦJ r
    rw [hvu] at h
    exact contDiff_const.add (contDiffOn_univ.mp h)
  -- the domains
  obtain ⟨K0, hK0, hK0v, hK0s⟩ := compact_values hSσ (pair_isRep hu hu0)
  let sp : (ι ⊕ ι → ℝ) → (ι → ℝ) × (ι → ℝ) :=
    fun w => (fun i => w (Sum.inl i), fun i => w (Sum.inr i))
  have hsp : ∀ r : ℕ, ContDiff ℝ r sp := fun r =>
    (contDiff_pi.mpr fun i =>
      (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : ι ⊕ ι => ℝ) (Sum.inl i)).contDiff).prod
    (contDiff_pi.mpr fun i =>
      (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : ι ⊕ ι => ℝ) (Sum.inr i)).contDiff)
  have hspc : Continuous sp := (hsp 0).continuous
  let ex : (ι → ℝ) × (ι → ℝ) → (ι → ℝ) × (ι → ℝ) := fun r => (r.1, E.exp r.1 r.2)
  let lg : (ι → ℝ) × (ι → ℝ) → (ι → ℝ) × (ι → ℝ) := fun r => (r.1, E.log r.1 r.2)
  have hexc : ContinuousOn ex E.expDom := continuousOn_fst.prod (hE.2.2 0).1.continuousOn
  have hlgc : ContinuousOn lg E.logDom := continuousOn_fst.prod (hE.2.2 0).2.1.continuousOn
  have marks := fun j => localGeodesicConverse ι E hE (D j) (atMark u (q j)) (hc.2.2.2 j)
  choose ε hε hmark using marks
  set G1 : Set ((ι → ℝ) × (ι → ℝ)) :=
    (E.expDom ∩ O ∩ ex ⁻¹' W) ∩ ⋂ j, {r | ‖r.2‖ < ε j} with hG1def
  have hG1 : IsOpen G1 :=
    ((hexc.mono inter_subset_left).isOpen_inter_preimage (E.isOpen_expDom.inter hO) hW).inter
      (isOpen_iInter_of_finite fun j =>
        isOpen_lt (continuous_norm.comp continuous_snd) continuous_const)
  have hC0G : sp '' K0 ⊆ G1 := by
    rintro _ ⟨w, hw, rfl⟩
    obtain ⟨a, y, hy, rfl⟩ := hK0s w hw
    show (u a y, (0 : ι → ℝ)) ∈ G1
    refine ⟨⟨⟨E.zero_mem _, hOu a y hy⟩, ?_⟩, mem_iInter.mpr fun j => ?_⟩
    · show (u a y, E.exp (u a y) 0) ∈ W
      rw [E.exp_zero]
      exact hWu a y hy
    · show ‖(0 : ι → ℝ)‖ < ε j
      rw [norm_zero]
      exact hε j
  obtain ⟨δ, hδ, hδG⟩ := (hK0.image hspc).exists_cthickening_subset_open hG1 hC0G
  set T0 : Set ((ι → ℝ) × (ι → ℝ)) := thickening δ (sp '' K0) with hT0
  set KK : Set ((ι → ℝ) × (ι → ℝ)) := cthickening δ (sp '' K0) with hKK
  have hT0K : T0 ⊆ KK := thickening_subset_cthickening _ _
  have hKKc : IsCompact KK := (hK0.image hspc).cthickening
  have T0G : ∀ {r}, r ∈ T0 → r ∈ G1 := fun h => hδG (hT0K h)
  have T0exp : ∀ {r}, r ∈ T0 → r ∈ E.expDom := fun h => (T0G h).1.1.1
  have T0ε : ∀ {r}, r ∈ T0 → ∀ j, ‖r.2‖ < ε j := fun h j => mem_iInter.mp (T0G h).2 j
  set LL : Set ((ι → ℝ) × (ι → ℝ)) := ex '' KK with hLL
  have hLLc : IsCompact LL :=
    hKKc.image_of_continuousOn (hexc.mono fun r hr => (hδG hr).1.1.1)
  have hKKO : KK ⊆ O := fun r hr => (hδG hr).1.1.2
  have hLLW : LL ⊆ W := by
    rintro _ ⟨r, hr, rfl⟩
    exact (hδG hr).1.2
  set R0 : Set ((ι → ℝ) × (ι → ℝ)) := E.logDom ∩ lg ⁻¹' T0 with hR0
  have hR0o : IsOpen R0 := hlgc.isOpen_inter_preimage E.isOpen_logDom isOpen_thickening
  set Ωe : Set (ι ⊕ ι → ℝ) := sp ⁻¹' T0 with hΩedef
  set Ωl : Set (ι ⊕ ι → ℝ) := sp ⁻¹' R0 with hΩldef
  have hΩe : IsOpen Ωe := isOpen_thickening.preimage hspc
  have hΩl : IsOpen Ωl := hR0o.preimage hspc
  let Φe : (ι ⊕ ι → ℝ) → (ι → ℝ) := fun w => E.exp (sp w).1 (sp w).2
  let Φl : (ι ⊕ ι → ℝ) → (ι → ℝ) := fun w => E.log (sp w).1 (sp w).2
  have hΦe : ∀ r : ℕ, ContDiffOn ℝ r Φe Ωe := fun r =>
    (hE.2.2 r).1.comp (hsp r).contDiffOn (fun w hw => T0exp hw)
  have hΦl : ∀ r : ℕ, ContDiffOn ℝ r Φl Ωl := fun r =>
    (hE.2.2 r).2.1.comp (hsp r).contDiffOn (fun w hw => hw.1)
  set U : Set (NormalizedClasses S T k p) := {x | Af (Θ x) ∈ valSet hSσ hp hk Ωe} with hUdef
  set V : Set (MapSpace S ι k p) := {y | Af y ∈ valSet hSσ hp hk Ωl} with hVdef
  set f : NormalizedClasses S T k p → MapSpace S ι k p :=
    fun x => nem hSσ hp hk (μ := ι) Φe (Af (Θ x)) with hfdef
  set g : MapSpace S ι k p → NormalizedClasses S T k p :=
    fun y => Θi (nem hSσ hp hk (μ := ι) Φl (Af y)) with hgdef
  have memU : ∀ x ∈ U, ∀ a, ∀ y ∈ (S.chart a).target,
      (u a y, rep hSι hp hk (Θ x) a y) ∈ T0 := by
    intro x hx a y hy
    have h : sp (rep hSι hp hk (Af (Θ x)) a y) ∈ T0 := hx a y hy
    rw [rep_A _ a y hy] at h
    exact h
  have memV : ∀ x ∈ V, ∀ a, ∀ y ∈ (S.chart a).target, (u a y, rep hSι hp hk x a y) ∈ R0 := by
    intro x hx a y hy
    have h : sp (rep hSι hp hk (Af x) a y) ∈ R0 := hx a y hy
    rw [rep_A _ a y hy] at h
    exact h
  have rep_f : ∀ x ∈ U, ∀ a, ∀ y ∈ (S.chart a).target,
      rep hSι hp hk (f x) a y = E.exp (u a y) (rep hSι hp hk (Θ x) a y) := by
    intro x hx a y hy
    have h : rep hSι hp hk (f x) a y = Φe (rep hSι hp hk (Af (Θ x)) a y) :=
      rep_nem hSσ hp hk hΩe Φe hΦe hx a y hy
    exact h.trans (congrArg Φe (rep_A _ a y hy))
  have rep_l : ∀ x ∈ V, ∀ a, ∀ y ∈ (S.chart a).target,
      rep hSι hp hk (nem hSσ hp hk (μ := ι) Φl (Af x)) a y =
        E.log (u a y) (rep hSι hp hk x a y) := by
    intro x hx a y hy
    have h : rep hSι hp hk (nem hSσ hp hk (μ := ι) Φl (Af x)) a y =
        Φl (rep hSι hp hk (Af x) a y) :=
      rep_nem hSσ hp hk hΩl Φl hΦl hx a y hy
    exact h.trans (congrArg Φl (rep_A _ a y hy))
  have hfV : MapsTo f U V := by
    intro x hx
    show ∀ a, ∀ y ∈ (S.chart a).target, sp (rep hSι hp hk (Af (f x)) a y) ∈ R0
    intro a y hy
    rw [rep_A _ a y hy, rep_f x hx a y hy]
    have h := memU x hx a y hy
    refine ⟨hE.1 _ _ (T0exp h), ?_⟩
    show (u a y, E.log (u a y) (E.exp (u a y) (rep hSι hp hk (Θ x) a y))) ∈ T0
    rw [E.log_exp _ _ (T0exp h)]
    exact h
  have hΘg : ∀ y, Θ (g y) = nem hSσ hp hk (μ := ι) Φl (Af y) := fun y => hΘΘi _
  have hgU : MapsTo g V U := by
    intro y hy
    show ∀ a, ∀ z ∈ (S.chart a).target, sp (rep hSι hp hk (Af (Θ (g y))) a z) ∈ T0
    intro a z hz
    rw [hΘg, rep_A _ a z hz, rep_l y hy a z hz]
    exact (memV y hy a z hz).2
  have hgf : LeftInvOn g f U := by
    intro x hx
    have h : nem hSσ hp hk (μ := ι) Φl (Af (f x)) = Θ x := by
      refine ext_rep hSι hp hk fun a y hy => ?_
      rw [rep_l (f x) (hfV hx) a y hy, rep_f x hx a y hy]
      exact E.log_exp _ _ (T0exp (memU x hx a y hy))
    show Θi (nem hSσ hp hk (μ := ι) Φl (Af (f x))) = x
    rw [h, hΘiΘ]
  have hfg : LeftInvOn f g V := by
    intro y hy
    refine ext_rep hSι hp hk fun a z hz => ?_
    rw [rep_f (g y) (hgU hy) a z hz, hΘg, rep_l y hy a z hz]
    exact (E.exp_log _ _ (memV y hy a z hz).1).2
  have hfC : ∀ r : ℕ, ContDiffOn ℝ r f U := fun r =>
    (contDiffOn_nem hSσ hp hk hRP hRM hΩe Φe hΦe r).comp ((hA r).comp Θ.contDiff).contDiffOn
      (fun x hx => hx)
  have hgC : ∀ r : ℕ, ContDiffOn ℝ r g V := fun r =>
    Θi.contDiff.comp_contDiffOn ((contDiffOn_nem hSσ hp hk hRP hRM hΩl Φl hΦl r).comp
      (hA r).contDiffOn (fun y hy => hy))
  have hUo : IsOpen U :=
    (isOpen_valSet hSσ hp hk hRP hΩe).preimage ((hA 0).continuous.comp Θ.continuous)
  have hVo : IsOpen V := (isOpen_valSet hSσ hp hk hRP hΩl).preimage (hA 0).continuous
  have h0U : (0 : NormalizedClasses S T k p) ∈ U := by
    show ∀ a, ∀ z ∈ (S.chart a).target, sp (rep hSι hp hk (Af (Θ 0)) a z) ∈ T0
    intro a z hz
    rw [map_zero, rep_A _ a z hz, h0' a z hz]
    exact self_subset_thickening hδ _ ⟨_, hK0v a z hz, rfl⟩
  have hcr0 : ContinuousRep (f 0) u := by
    refine contRep_of_eqOn hSι hp hk (f 0) u fun a z hz => ?_
    have h : rep hSι hp hk (Θ (0 : NormalizedClasses S T k p)) a z = 0 := by
      rw [map_zero]
      exact h0' a z hz
    exact ((rep_f 0 h0U a z hz).trans
      ((congrArg (E.exp (u a z)) h).trans (E.exp_zero _))).symm
  have hlift : ∀ x : NormalizedClasses S T k p,
      ContinuousRep x (fromCoord F (rep hSι hp hk (Θ x))) := by
    intro x
    obtain ⟨h, e⟩ := hΘi ⟨_, (rep_isRep hSι hp hk (Θ x)).1⟩
    refine ⟨⟨h, e.symm.trans (by rw [rep_class, hΘiΘ])⟩, fun a => ?_⟩
    exact contOn_mulVec (F.smooth a 0).2.continuousOn ((rep_isRep hSι hp hk (Θ x)).2 a)
  have hcoord : ∀ (x : NormalizedClasses S T k p) s, ContinuousRep x s →
      ∀ a, ∀ z ∈ (S.chart a).target, rep hSι hp hk (Θ x) a z = toCoord F s a z := by
    intro x s hs a z hz
    obtain ⟨⟨hsm, hsx⟩, hsc⟩ := hs
    obtain ⟨h, e⟩ := hΘ ⟨s, hsm⟩
    rw [hsx] at e
    have ht : IsRep S ι k p (toCoord F s) :=
      ⟨h, fun a => contOn_mulVec (F.smooth a 0).1.continuousOn (hsc a)⟩
    exact rep_eqOn hSι hp hk ht e.symm a hz
  have hmatch : ∀ s : SectionFamily A ι, (∀ a, ContinuousOn (s a) (S.chart a).target) →
      (∀ a, ∀ z ∈ (S.chart a).target, (u a z, toCoord F s a z) ∈ T0) →
      (MatchedTangent F u n q D s ↔ MatchedMap n q D (expChart E u (toCoord F s))) := by
    intro s hsc hsm
    unfold MatchedTangent MatchedMap
    refine and_congr (forall_congr' fun i => ?_) (forall_congr' fun j => ?_)
    · have hpt := (S.chart (n i).plusChart).map_source (n i).mem_plus
      have hmt := (S.chart (n i).minusChart).map_source (n i).mem_minus
      have h1 : SatisfiesNodeMatching S s (n i) ↔
          s (n i).minusChart (S.chart (n i).minusChart (n i).minus) =
            (n i).glue.mulVec (s (n i).plusChart (S.chart (n i).plusChart (n i).plus)) := by
        constructor
        · rintro ⟨v, hv1, hv2⟩
          rw [pointValue_iff (hsc _)] at hv1 hv2
          rw [← hv2.2, hv1.2]
        · intro h
          exact ⟨_, (pointValue_iff (hsc _) _ _).mpr ⟨(n i).mem_plus, rfl⟩,
            (pointValue_iff (hsc _) _ _).mpr ⟨(n i).mem_minus, h.symm⟩⟩
      rw [h1]
      have hu12 : u (n i).plusChart (S.chart (n i).plusChart (n i).plus) =
          u (n i).minusChart (S.chart (n i).minusChart (n i).minus) := hc.2.1.1 i
      have hg : F.outMat (n i).minusChart (S.chart (n i).minusChart (n i).minus) * (n i).glue =
          F.outMat (n i).plusChart (S.chart (n i).plusChart (n i).plus) := hc.2.2.1 i
      have hmp := hsm (n i).plusChart _ hpt
      have hmm := hsm (n i).minusChart _ hmt
      show _ ↔ E.exp (u (n i).plusChart (S.chart (n i).plusChart (n i).plus))
          (toCoord F s (n i).plusChart (S.chart (n i).plusChart (n i).plus)) =
        E.exp (u (n i).minusChart (S.chart (n i).minusChart (n i).minus))
          (toCoord F s (n i).minusChart (S.chart (n i).minusChart (n i).minus))
      constructor
      · intro h
        have e : toCoord F s (n i).minusChart (S.chart (n i).minusChart (n i).minus) =
            toCoord F s (n i).plusChart (S.chart (n i).plusChart (n i).plus) := by
          unfold toCoord
          rw [h, Matrix.mulVec_mulVec, hg]
        rw [e, hu12]
      · intro h
        rw [← hu12] at h hmm
        have h2 := congrArg (E.log (u (n i).plusChart (S.chart (n i).plusChart (n i).plus))) h
        rw [E.log_exp _ _ (T0exp hmp), E.log_exp _ _ (T0exp hmm)] at h2
        have h3 := congrArg (fun w =>
          (F.inMat (n i).minusChart (S.chart (n i).minusChart (n i).minus)).mulVec w) h2
        unfold toCoord at h3
        rw [← hg] at h3
        simp only [Matrix.mulVec_mulVec] at h3
        rw [← Matrix.mul_assoc, (F.inv _ _ hmt).2, Matrix.one_mul, Matrix.one_mulVec] at h3
        exact h3.symm
    · have hzt := (S.chart (q j).chart).map_source (q j).mem
      have h1 : SatisfiesTangentCondition S s (q j) (tangentSubspaceAt (D j) (atMark u (q j))
            (F.inMat (q j).chart (S.chart (q j).chart (q j).pt))) ↔
          s (q j).chart (S.chart (q j).chart (q j).pt) ∈ tangentSubspaceAt (D j) (atMark u (q j))
            (F.inMat (q j).chart (S.chart (q j).chart (q j).pt)) := by
        constructor
        · rintro ⟨v, hv, hvT⟩
          rw [pointValue_iff (hsc _)] at hv
          rwa [← hv.2]
        · intro h
          exact ⟨_, (pointValue_iff (hsc _) _ _).mpr ⟨(q j).mem, rfl⟩, h⟩
      have h2 : s (q j).chart (S.chart (q j).chart (q j).pt) ∈
            tangentSubspaceAt (D j) (atMark u (q j))
              (F.inMat (q j).chart (S.chart (q j).chart (q j).pt)) ↔
          toCoord F s (q j).chart (S.chart (q j).chart (q j).pt) ∈
            trueTangentSpace (D j) (atMark u (q j)) := by
        unfold tangentSubspaceAt toCoord
        rw [Submodule.mem_map]
        constructor
        · rintro ⟨w, hw, e⟩
          rw [← e, Matrix.mulVecLin_apply, Matrix.mulVec_mulVec, (F.inv _ _ hzt).1,
            Matrix.one_mulVec]
          exact hw
        · intro h
          refine ⟨_, h, ?_⟩
          rw [Matrix.mulVecLin_apply, Matrix.mulVec_mulVec, (F.inv _ _ hzt).2, Matrix.one_mulVec]
      rw [h1, h2]
      have hball : toCoord F s (q j).chart (S.chart (q j).chart (q j).pt) ∈
          ball (0 : ι → ℝ) (ε j) := by
        rw [mem_ball_zero_iff]
        exact T0ε (hsm (q j).chart _ hzt) j
      exact (hmark j _ hball).2.symm
  refine ⟨U, V, f, g, KK, LL, hKKc, hKKO, hLLc, hLLW, h0U, hcr0,
    ⟨hUo, hVo, hfV, hgU, hgf, hfg, fun r => ⟨hfC r, hgC r⟩⟩, ?_, ?_, ?_⟩
  · intro x hx
    refine ⟨⟨_, hlift x⟩, fun s hs => ?_⟩
    have hsm : ∀ a, ∀ z ∈ (S.chart a).target, (u a z, toCoord F s a z) ∈ T0 := fun a z hz => by
      rw [← hcoord x s hs a z hz]
      exact memU x hx a z hz
    refine ⟨fun a z hz => hT0K (hsm a z hz), ?_, hmatch s hs.2 hsm⟩
    refine contRep_of_eqOn hSι hp hk (f x) _ fun a z hz => ?_
    exact ((rep_f x hx a z hz).trans
      (congrArg (E.exp (u a z)) (hcoord x s hs a z hz))).symm
  · intro y hy
    refine ⟨⟨_, continuousRep_rep hSι hp hk y⟩, fun v hv => ?_⟩
    have hvr : ∀ a, ∀ z ∈ (S.chart a).target, rep hSι hp hk y a z = v a z := by
      obtain ⟨h, e⟩ := continuousRep_iff.mp hv
      exact fun a z hz => rep_eqOn hSι hp hk h e a hz
    have hlg : ∀ a, ∀ z ∈ (S.chart a).target, (u a z, v a z) ∈ R0 := fun a z hz => by
      rw [← hvr a z hz]
      exact memV y hy a z hz
    have hlog : ContinuousRep (nem hSσ hp hk (μ := ι) Φl (Af y)) (logChart E u v) :=
      contRep_of_eqOn hSι hp hk _ _ fun a z hz =>
        ((rep_l y hy a z hz).trans (congrArg (E.log (u a z)) (hvr a z hz))).symm
    have hg' : ContinuousRep (g y) (fromCoord F (logChart E u v)) := by
      obtain ⟨⟨h1, e1⟩, hc1⟩ := hlog
      obtain ⟨h2, e2⟩ := hΘi ⟨_, h1⟩
      exact ⟨⟨h2, e2.symm.trans (congrArg Θi e1)⟩,
        fun a => contOn_mulVec (F.smooth a 0).2.continuousOn (hc1 a)⟩
    refine ⟨fun a z hz => ?_, hg', ?_⟩
    · exact ⟨(u a z, E.log (u a z) (v a z)), hT0K (hlg a z hz).2,
        Prod.ext rfl (E.exp_log _ _ (hlg a z hz).1).2⟩
    · have hto : ∀ a, ∀ z ∈ (S.chart a).target,
          toCoord F (fromCoord F (logChart E u v)) a z = logChart E u v a z := by
        intro a z hz
        unfold toCoord fromCoord
        rw [Matrix.mulVec_mulVec, (F.inv _ _ hz).1, Matrix.one_mulVec]
      have hsm : ∀ a, ∀ z ∈ (S.chart a).target,
          (u a z, toCoord F (fromCoord F (logChart E u v)) a z) ∈ T0 := fun a z hz => by
        rw [hto a z hz]
        exact (hlg a z hz).2
      rw [hmatch _ hg'.2 hsm]
      refine matchedMap_congr n q D fun a z hz => ?_
      show v a z = E.exp (u a z) (toCoord F (fromCoord F (logChart E u v)) a z)
      rw [hto a z hz]
      exact ((E.exp_log _ _ (hlg a z hz).1).2).symm
  · intro hk6 R hR hAd
    refine ⟨sectionBanachAnalysis_spec sectionBanachAnalysis S R hR (k - 1) p hp, ?_⟩
    intro _ _ hRY
    have hk1 : ChartSobolevPointwiseCondition (k - 1) 0 p := by
      have h5 : (5 : ℝ) ≤ ((k - 1 : ℕ) : ℝ) := by
        have : 5 ≤ k - 1 := by
          unfold IsStandingOrder at hk6
          omega
        exact_mod_cast this
      have hp1 : (1 : ℝ) ≤ p.toReal := by
        have h := ENNReal.toReal_mono hp.2.ne hp.1.le
        simpa using h
      unfold ChartSobolevPointwiseCondition
      rw [Nat.cast_zero, sub_zero]
      calc (2 : ℝ) < 5 * 1 := by norm_num
        _ ≤ _ := mul_le_mul h5 hp1 zero_le_one (Nat.cast_nonneg _)
    obtain ⟨nK, mK, hRK⟩ :=
      sectionBanachAnalysis_spec sectionBanachAnalysis S (coordBundle S (ι × ι)) hSπ k p hp
    letI := nK
    letI := mK
    obtain ⟨nK1, mK1, hRK1⟩ :=
      sectionBanachAnalysis_spec sectionBanachAnalysis S (coordBundle S (ι × ι)) hSπ (k - 1) p hp
    letI := nK1
    letI := mK1
    obtain ⟨Dn, hDn⟩ := exists_down (coordBundle S (ι × ι)) (Nat.sub_le k 1) hp hRK hRK1
    -- the projection onto the span of the transport matrices
    set Vt : Submodule ℝ (Matrix ι ι ℝ) :=
      Submodule.span ℝ {M | ∃ x y, (x, y) ∈ E.logDom ∧ M = E.pt x y} with hVt
    obtain ⟨πV, hπV⟩ := LinearMap.exists_extend (p := Vt) (LinearMap.id : Vt →ₗ[ℝ] Vt)
    set π : Matrix ι ι ℝ →ₗ[ℝ] Matrix ι ι ℝ := Vt.subtype.comp πV with hπdef
    have hπid : ∀ x y, (x, y) ∈ E.logDom → π (E.pt x y) = E.pt x y := by
      intro x y h
      have hm : E.pt x y ∈ Vt := Submodule.subset_span ⟨x, y, h, rfl⟩
      exact congrArg Subtype.val (LinearMap.congr_fun hπV ⟨_, hm⟩)
    have hπcomm : ∀ a b z, z ∈ (S.chart a).source → z ∈ (S.chart b).source →
        ∀ M, π M * R.trans a b z = R.trans a b z * π M := by
      intro a b z ha hb M
      have key : ∀ N ∈ Vt, N * R.trans a b z = R.trans a b z * N := by
        intro N hN
        induction hN using Submodule.span_induction with
        | mem N h =>
          obtain ⟨x, y, hxy, rfl⟩ := h
          exact hAd a b z ha hb x y hxy
        | zero => rw [Matrix.zero_mul, Matrix.mul_zero]
        | add N N' _ _ h h' => rw [Matrix.add_mul, Matrix.mul_add, h, h']
        | smul c N _ h => rw [Matrix.smul_mul, Matrix.mul_smul, h]
      exact key _ (πV M).2
    obtain ⟨B, hB⟩ := exists_matMul hSπ hR π hπcomm hp hk1 hRK1 hRY
    have act : ∀ (m : MapSpace S (ι × ι) k p) (N : A → PlaneCoord → Matrix ι ι ℝ),
        (∀ a, ∀ y ∈ (S.chart a).target, rep hSι hp hk m a y = fun c => N a y c.1 c.2) →
        (∀ a, ∀ y ∈ (S.chart a).target, π (N a y) = N a y) →
        ∀ t : ↥(sobolevSections S R (k - 1) p),
          ∃ h : (fun a y => (N a y).mulVec (t.val a y)) ∈ sobolevSections S R (k - 1) p,
            B (Dn m) (sectionClass S R (k - 1) p t) = sectionClass S R (k - 1) p ⟨_, h⟩ := by
      intro m N hm hN t
      have hrep : ∀ a, ∀ y ∈ (S.chart a).target,
          rep hSπ hp hk1 (Dn m) a y = fun c => N a y c.1 c.2 := by
        intro a y hy
        obtain ⟨h1, e1⟩ := hDn ⟨_, (rep_isRep hSι hp hk m).1⟩
        rw [rep_class] at e1
        have ht : IsRep S (ι × ι) (k - 1) p (rep hSι hp hk m) :=
          ⟨h1, (rep_isRep hSι hp hk m).2⟩
        exact (rep_eqOn hSπ hp hk1 ht e1.symm a hy).trans (hm a y hy)
      obtain ⟨h2, e2⟩ := hB (Dn m) t
      have hae : ∀ a, ∀ y ∈ (S.chart a).target,
          (π (Matrix.of fun i i' => rep hSπ hp hk1 (Dn m) a y (i, i'))).mulVec (t.val a y) =
            (N a y).mulVec (t.val a y) := by
        intro a y hy
        rw [hrep a y hy]
        show (π (N a y)).mulVec (t.val a y) = _
        rw [hN a y hy]
      have h3 := mem_of_eqOn R hR hp h2 (fun a y hy => (hae a y hy).symm)
      refine ⟨h3, e2.trans ((sectionClass_eq_iff S R (k - 1) p _ _).mpr fun a => ?_)⟩
      filter_upwards [ae_restrict_mem (S.isOpen_target a).measurableSet] with y hy
      exact hae a y hy
    let Φt : (ι ⊕ ι → ℝ) → (ι × ι → ℝ) := fun w c =>
      E.pt (E.exp (sp w).1 (sp w).2) (sp w).1 c.1 c.2
    let Φf : (ι ⊕ ι → ℝ) → (ι × ι → ℝ) := fun w c =>
      E.pt (sp w).1 (E.exp (sp w).1 (sp w).2) c.1 c.2
    have hfst : ∀ r : ℕ, ContDiffOn ℝ r (fun w => (sp w).1) Ωe :=
      fun r => (contDiff_fst.comp (hsp r)).contDiffOn
    have hΦt : ∀ r : ℕ, ContDiffOn ℝ r Φt Ωe := fun r => by
      have h := (hE.2.2 r).2.2.comp ((hΦe r).prod (hfst r))
        (fun w hw => (hE.2.1 _ _ (hE.1 _ _ (T0exp hw))).1)
      exact contDiffOn_pi.mpr fun c => contDiffOn_pi.mp (contDiffOn_pi.mp h c.1) c.2
    have hΦf : ∀ r : ℕ, ContDiffOn ℝ r Φf Ωe := fun r => by
      have h := (hE.2.2 r).2.2.comp ((hfst r).prod (hΦe r))
        (fun w hw => hE.1 _ _ (T0exp hw))
      exact contDiffOn_pi.mpr fun c => contDiffOn_pi.mp (contDiffOn_pi.mp h c.1) c.2
    set mt : NormalizedClasses S T k p → MapSpace S (ι × ι) k p :=
      fun x => nem hSσ hp hk (μ := ι × ι) Φt (Af (Θ x)) with hmtdef
    set mf : NormalizedClasses S T k p → MapSpace S (ι × ι) k p :=
      fun x => nem hSσ hp hk (μ := ι × ι) Φf (Af (Θ x)) with hmfdef
    have hmt : ∀ r : ℕ, ContDiffOn ℝ r mt U := fun r =>
      (contDiffOn_nem hSσ hp hk hRP hRK hΩe Φt hΦt r).comp ((hA r).comp Θ.contDiff).contDiffOn
        (fun x hx => hx)
    have hmf : ∀ r : ℕ, ContDiffOn ℝ r mf U := fun r =>
      (contDiffOn_nem hSσ hp hk hRP hRK hΩe Φf hΦf r).comp ((hA r).comp Θ.contDiff).contDiffOn
        (fun x hx => hx)
    have hlogm : ∀ x ∈ U, ∀ a, ∀ y ∈ (S.chart a).target,
        (u a y, E.exp (u a y) (rep hSι hp hk (Θ x) a y)) ∈ E.logDom :=
      fun x hx a y hy => hE.1 _ _ (T0exp (memU x hx a y hy))
    have rep_mt : ∀ x ∈ U, ∀ a, ∀ y ∈ (S.chart a).target, rep hSι hp hk (mt x) a y =
        fun c => E.pt (E.exp (u a y) (rep hSι hp hk (Θ x) a y)) (u a y) c.1 c.2 := by
      intro x hx a y hy
      have h : rep hSι hp hk (mt x) a y = Φt (rep hSι hp hk (Af (Θ x)) a y) :=
        rep_nem hSσ hp hk hΩe Φt hΦt hx a y hy
      exact h.trans (congrArg Φt (rep_A _ a y hy))
    have rep_mf : ∀ x ∈ U, ∀ a, ∀ y ∈ (S.chart a).target, rep hSι hp hk (mf x) a y =
        fun c => E.pt (u a y) (E.exp (u a y) (rep hSι hp hk (Θ x) a y)) c.1 c.2 := by
      intro x hx a y hy
      have h : rep hSι hp hk (mf x) a y = Φf (rep hSι hp hk (Af (Θ x)) a y) :=
        rep_nem hSσ hp hk hΩe Φf hΦf hx a y hy
      exact h.trans (congrArg Φf (rep_A _ a y hy))
    have hQt := fun x (hx : x ∈ U) => act (mt x)
      (fun a y => E.pt (E.exp (u a y) (rep hSι hp hk (Θ x) a y)) (u a y)) (rep_mt x hx)
      (fun a y hy => hπid _ _ (hE.2.1 _ _ (hlogm x hx a y hy)).1)
    have hQf := fun x (hx : x ∈ U) => act (mf x)
      (fun a y => E.pt (u a y) (E.exp (u a y) (rep hSι hp hk (Θ x) a y))) (rep_mf x hx)
      (fun a y hy => hπid _ _ (hlogm x hx a y hy))
    have hinv1 : ∀ x ∈ U, ∀ η, B (Dn (mf x)) (B (Dn (mt x)) η) = η := by
      intro x hx η
      obtain ⟨t, rfl⟩ := exists_sectionClass η
      obtain ⟨h1, e1⟩ := hQt x hx t
      obtain ⟨h2, e2⟩ := hQf x hx ⟨_, h1⟩
      rw [e1, e2]
      refine (sectionClass_eq_iff S R (k - 1) p _ _).mpr fun a => ?_
      filter_upwards [ae_restrict_mem (S.isOpen_target a).measurableSet] with y hy
      show (E.pt (u a y) (E.exp (u a y) (rep hSι hp hk (Θ x) a y))).mulVec
        ((E.pt (E.exp (u a y) (rep hSι hp hk (Θ x) a y)) (u a y)).mulVec (t.val a y)) = t.val a y
      rw [Matrix.mulVec_mulVec, (hE.2.1 _ _ (hlogm x hx a y hy)).2.1, Matrix.one_mulVec]
    have hinv2 : ∀ x ∈ U, ∀ η, B (Dn (mt x)) (B (Dn (mf x)) η) = η := by
      intro x hx η
      obtain ⟨t, rfl⟩ := exists_sectionClass η
      obtain ⟨h1, e1⟩ := hQf x hx t
      obtain ⟨h2, e2⟩ := hQt x hx ⟨_, h1⟩
      rw [e1, e2]
      refine (sectionClass_eq_iff S R (k - 1) p _ _).mpr fun a => ?_
      filter_upwards [ae_restrict_mem (S.isOpen_target a).measurableSet] with y hy
      show (E.pt (E.exp (u a y) (rep hSι hp hk (Θ x) a y)) (u a y)).mulVec
        ((E.pt (u a y) (E.exp (u a y) (rep hSι hp hk (Θ x) a y))).mulVec (t.val a y)) = t.val a y
      rw [Matrix.mulVec_mulVec, (hE.2.1 _ _ (hlogm x hx a y hy)).2.2, Matrix.one_mulVec]
    classical
    let P : NormalizedClasses S T k p →
        (NormalizedClasses S R (k - 1) p ≃L[ℝ] NormalizedClasses S R (k - 1) p) := fun x =>
      if hx : x ∈ U then
        ContinuousLinearEquiv.equivOfInverse (B (Dn (mt x))) (B (Dn (mf x)))
          (hinv1 x hx) (hinv2 x hx)
      else ContinuousLinearEquiv.refl ℝ _
    have hP : ∀ x ∈ U, ∀ η, P x η = B (Dn (mt x)) η ∧ (P x).symm η = B (Dn (mf x)) η := by
      intro x hx η
      have e : P x = ContinuousLinearEquiv.equivOfInverse (B (Dn (mt x))) (B (Dn (mf x)))
          (hinv1 x hx) (hinv2 x hx) := dif_pos hx
      rw [e]
      exact ⟨rfl, rfl⟩
    refine ⟨P, fun x hx s hs η t ht => ?_, fun r => ⟨?_, ?_⟩⟩
    · obtain ⟨htm, hte⟩ := ht
      obtain ⟨h1, e1⟩ := hQt x hx ⟨t, htm⟩
      obtain ⟨h2, e2⟩ := hQf x hx ⟨t, htm⟩
      rw [hte] at e1 e2
      have q1 : ∀ a, ∀ y ∈ (S.chart a).target, ptToBase E u (toCoord F s) t a y =
          (E.pt (E.exp (u a y) (rep hSι hp hk (Θ x) a y)) (u a y)).mulVec (t a y) :=
        fun a y hy => congrArg (fun w => (E.pt (E.exp (u a y) w) (u a y)).mulVec (t a y))
          (hcoord x s hs a y hy).symm
      have q2 : ∀ a, ∀ y ∈ (S.chart a).target, ptFromBase E u (toCoord F s) t a y =
          (E.pt (u a y) (E.exp (u a y) (rep hSι hp hk (Θ x) a y))).mulVec (t a y) :=
        fun a y hy => congrArg (fun w => (E.pt (u a y) (E.exp (u a y) w)).mulVec (t a y))
          (hcoord x s hs a y hy).symm
      have m1 := mem_of_eqOn R hR hp h1 q1
      have m2 := mem_of_eqOn R hR hp h2 q2
      rw [(hP x hx η).1, (hP x hx η).2]
      refine ⟨⟨m1, ((sectionClass_eq_iff S R (k - 1) p ⟨_, m1⟩ ⟨_, h1⟩).mpr
          fun a => ?_).trans e1.symm⟩,
        ⟨m2, ((sectionClass_eq_iff S R (k - 1) p ⟨_, m2⟩ ⟨_, h2⟩).mpr
          fun a => ?_).trans e2.symm⟩⟩
      · filter_upwards [ae_restrict_mem (S.isOpen_target a).measurableSet] with y hy
        exact q1 a y hy
      · filter_upwards [ae_restrict_mem (S.isOpen_target a).measurableSet] with y hy
        exact q2 a y hy
    · have h : ContDiffOn ℝ r (fun z : NormalizedClasses S T k p × NormalizedClasses S R (k - 1) p =>
          B (Dn (mt z.1)) z.2) (U ×ˢ Set.univ) :=
        (B.contDiff.comp_contDiffOn (Dn.contDiff.comp_contDiffOn
          ((hmt r).comp contDiffOn_fst (fun z hz => hz.1)))).clm_apply contDiffOn_snd
      exact h.congr fun z hz => (hP z.1 hz.1 z.2).1
    · have h : ContDiffOn ℝ r (fun z : NormalizedClasses S T k p × NormalizedClasses S R (k - 1) p =>
          B (Dn (mf z.1)) z.2) (U ×ˢ Set.univ) :=
        (B.contDiff.comp_contDiffOn (Dn.contDiff.comp_contDiffOn
          ((hmf r).comp contDiffOn_fst (fun z hz => hz.1)))).clm_apply contDiffOn_snd
      exact h.congr fun z hz => (hP z.1 hz.1 z.2).2

/-- The statement of `Targets.XT3_FA_SECEXP`. -/
theorem proved : ImplicitAtlas.Full.EL.SectionExpAnalysis := by
  refine ⟨fun ι _ r κ _ D x => trueTangentSpaceIsKernel ι r κ D x,
    fun ι _ _ E hE => ⟨localGeodesicConverse ι E hE, ?_⟩⟩
  intro Surf _ _ _ A I J _ _ _ S T F u n q D k p
  exact chart_analysis E hE T F u n q D k p

end ImplicitAtlas.Impl.Full.XP.Completion.FredholmAnalysis.SectionExp
