import ImplicitAtlas.Impl.Full.XP.Completion.FredholmAnalysis.HoferGluing.ChoiceIndep.StabHom.RightInvBase
import ImplicitAtlas.Impl.Full.XP.Completion.FredholmAnalysis.FloerModels.Basic
import ImplicitAtlas.Impl.Full.XP.Completion.FredholmAnalysis.FloerOperatorBound.Basic
import ImplicitAtlas.Impl.Full.XP.Completion.FredholmAnalysis.HoferGluing.Preglue.SectionPreglue

/-!
# Target Splitting, Equivalent Neck Norm, and Uniform Neck-Support Bound (`StabHom.RightInvSplit`)

Builds the infrastructure for the scaled glued right inverse:
1. Smooth cutoff properties for `floerStep` and `floerCut`.
2. Adapted `FloerNormChoice`s `c₁` (for `m₁` with negative tube `A`) and `c₂` (for `m₂` with
   positive tube `A`), together with norm-equivalence constants against `m₁.tgt`, `m₁.src`,
   `m₂.tgt`, `m₂.src`.
3. Sequential a.e. convergence extraction (`target_subseq_ae_tendsto`, `source_subseq_ae_tendsto`)
   for Closed Graph Theorem continuity proofs.
4. Target splitting maps `split₁ : d.glued.Y →L[ℝ] m₁.Y`, `split₂ : d.glued.Y →L[ℝ] m₂.Y`, and
   `recombine : m₁.Y × m₂.Y →L[ℝ] d.glued.Y` satisfying `recombine (split₁ y, split₂ y) = y`,
   and the uniform neck-support bound
   `‖split₁ y‖ + ‖split₂ y‖ ≤ C * Real.exp (δ * L) * Defect.neckFormNorm d A η`.
-/

noncomputable section

namespace ImplicitAtlas.Impl.Full.XP.Completion.FredholmAnalysis.HoferGluing.ChoiceIndep.StabHom.RightInvSplit

open Filter Topology Set MeasureTheory Metric
open ImplicitAtlas.Full.AN ImplicitAtlas.Full.EL ImplicitAtlas.Full.EL.FamilyDet
open ImplicitAtlas.Impl.Full.XP.Completion.FredholmAnalysis
open ImplicitAtlas.Impl.Full.XP.Completion.FredholmAnalysis.FloerModels
  (sourceSpace targetSpace sourceSpace_sub targetSpace_sub)
open ImplicitAtlas.Impl.Full.XP.Completion.FredholmAnalysis.FloerOperatorBound
  (source_sub target_sub source_rep_ae target_rep_ae)
open ImplicitAtlas.Impl.Full.XP.Completion.FredholmAnalysis.HoferGluing.Preglue
open ImplicitAtlas.Impl.Full.XP.Completion.FredholmAnalysis.HoferLocal.PathIndependence.UnitaryLoop.UnitaryReplacement.SameStage
  (canonicalPatch)
open ImplicitAtlas.Impl.Full.XP.TerminalAnalysis.RecoveredFredholm
open ImplicitAtlas.Impl.Full.XP.TerminalAnalysis.RecoveredFredholm.FloerConnectionSection.Model
open ImplicitAtlas.Impl.Full.XP.Completion.FredholmAnalysis.HoferGluing.ChoiceIndep.StabHom.RightInvBase
open scoped Manifold ContDiff ENNReal

set_option maxHeartbeats 2000000
set_option synthInstance.maxHeartbeats 120000

/-! ### 1. Cutoff helpers (`floerStep`, `floerCut`) -/

section Cutoffs

theorem contDiff_floerStep : ContDiff ℝ ∞ floerStep :=
  Real.smoothTransition.contDiff.comp ((contDiff_id.add contDiff_const).div_const 2)

theorem floerStep_zero_of_le_neg_one {s : ℝ} (hs : s ≤ -1) : floerStep s = 0 :=
  Real.smoothTransition.zero_of_nonpos (by linarith)

theorem floerStep_one_of_one_le {s : ℝ} (hs : 1 ≤ s) : floerStep s = 1 :=
  Real.smoothTransition.one_of_one_le (by linarith)

theorem floerStep_nonneg (s : ℝ) : 0 ≤ floerStep s :=
  Real.smoothTransition.nonneg _

theorem floerStep_le_one (s : ℝ) : floerStep s ≤ 1 :=
  Real.smoothTransition.le_one _

theorem floerCut_nonneg (s : ℝ) : 0 ≤ floerCut s :=
  Real.smoothTransition.nonneg _

theorem floerCut_le_one (s : ℝ) : floerCut s ≤ 1 :=
  Real.smoothTransition.le_one _

end Cutoffs

/-! ### 2. Adapted `FloerNormChoice` using tube `A` at the intermediate orbit `q` -/

section AdaptedNormChoice

variable {T : FloerTarget} {p q r : FloerEnd T} {k : ℕ} {δ : ℝ}

/-- Compactness of the fundamental rectangle `[0, 1] × [-M, M]` in `PlaneCoord`. -/
private theorem isCompact_fundRect (M : ℝ) :
    IsCompact {y : PlaneCoord | 0 ≤ y 0 ∧ y 0 ≤ 1 ∧ |y 1| ≤ M} := by
  let e : PlaneCoord ≃L[ℝ] (ℝ × ℝ) :=
    { toFun := fun y => (y 0, y 1)
      invFun := fun z => z.1 • planeDir 0 + z.2 • planeDir 1
      left_inv := fun y => by ext i; fin_cases i <;> simp [planeDir]
      right_inv := fun z => by ext <;> simp [planeDir]
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl
      continuous_toFun := (EuclideanSpace.proj (0 : Fin 2)).continuous.prod_mk
        (EuclideanSpace.proj (1 : Fin 2)).continuous
      continuous_invFun := (continuous_fst.smul continuous_const).add
        (continuous_snd.smul continuous_const) }
  have hKeq : {y : PlaneCoord | 0 ≤ y 0 ∧ y 0 ≤ 1 ∧ |y 1| ≤ M} =
      e.symm '' (Set.Icc (0 : ℝ) 1 ×ˢ Set.Icc (-M) M) := by
    ext y
    constructor
    · intro hy
      refine ⟨(y 0, y 1), ⟨⟨hy.1, hy.2.1⟩, abs_le.mp hy.2.2⟩, e.left_inv y⟩
    · rintro ⟨z, ⟨⟨h0, h1⟩, h2, h3⟩, rfl⟩
      have hz0 : (e.symm z) 0 = z.1 := by
        change (z.1 • planeDir 0 + z.2 • planeDir 1) 0 = z.1; simp [planeDir]
      have hz1 : (e.symm z) 1 = z.2 := by
        change (z.1 • planeDir 0 + z.2 • planeDir 1) 1 = z.2; simp [planeDir]
      exact ⟨by linarith, by linarith, abs_le.mpr ⟨by linarith, by linarith⟩⟩
  rw [hKeq]
  exact (isCompact_Icc.prod isCompact_Icc).image e.symm.continuous

/-- Build a `FloerNormChoice` for `x` with prescribed tubes `tube` and cut `M ≥ 0`. -/
def mkAdaptedNormChoice (x : FloerOperatorDatum) (M : ℝ) (hM : 0 ≤ M)
    (tube : ∀ b : Bool, FloerTube (floerOrbitAt x.raw.p x.raw.q b))
    (hinTube : ∀ b : Bool, x.raw.map.inTube b (tube b) M) :
    { c : FloerNormChoice x.raw // c.cut = M ∧ c.tube = tube } := by
  let K : Set PlaneCoord := {y : PlaneCoord | 0 ≤ y 0 ∧ y 0 ≤ 1 ∧ |y 1| ≤ M}
  have hcov := (isCompact_fundRect M).elim_finite_subcover
    (fun y : PlaneCoord => (canonicalPatch x y).1.region)
    (fun y => (canonicalPatch x y).1.isOpen_region)
    (fun y _ => Set.mem_iUnion.mpr ⟨y, (canonicalPatch x y).2⟩)
  let t := Classical.choose hcov
  have ht := Classical.choose_spec hcov
  let eqv := t.equivFin
  refine ⟨{
    cut := M
    zero_le_cut := hM
    tube := tube
    inTube := hinTube
    m := t.card
    patch := fun j => (canonicalPatch x (eqv.symm j).val).1
    covers := fun y hy => by
      obtain ⟨z, hz, hyz⟩ := Set.mem_iUnion₂.mp (ht hy)
      refine Set.mem_iUnion.mpr ⟨eqv ⟨z, hz⟩, ?_⟩
      have hsub : (eqv.symm (eqv ⟨z, hz⟩)).val = z := congrArg Subtype.val (eqv.symm_apply_apply ⟨z, hz⟩)
      change y ∈ (canonicalPatch x (eqv.symm (eqv ⟨z, hz⟩)).val).1.region
      rw [hsub]
      exact hyz }, rfl, rfl⟩

/-- Any `FloerNormChoice` `c` for `m.stage` yields equivalent source and target norms to
`m.src.choice` and `m.tgt.choice`. -/
theorem normChoice_equiv_source (m : FloerModelledDatum T p q k δ)
    (c : FloerNormChoice m.stage.includeData.1.raw) :
    ∃ K₁ K₂ : ℝ, 0 < K₁ ∧ 0 < K₂ ∧
      ∀ (w : m.W) (ξ : FloerAlong m.stage.includeData.1.raw), m.src.rel w ξ →
        ‖w‖ ≤ K₁ * c.sourceNorm ξ ∧ c.sourceNorm ξ ≤ K₂ * ‖w‖ := by
  obtain ⟨W', _, _, _, ms', hms'⟩ := FloerModels.proved.1 m.stage.includeData.1 c
  obtain ⟨e, he, _⟩ := FloerModels.proved.2.2.1 m.stage.includeData.1 m.W W' m.src ms'
  refine ⟨‖e.symm.toContinuousLinearMap‖ + 1, ‖e.toContinuousLinearMap‖ + 1,
    by linarith [norm_nonneg e.symm.toContinuousLinearMap],
    by linarith [norm_nonneg e.toContinuousLinearMap], fun w ξ hw => ?_⟩
  have hw' : ms'.rel (e w) ξ := he w ξ hw
  have hnorm' : ‖e w‖ = c.sourceNorm ξ := by
    rw [← hms']
    exact ms'.isRealization.norm_rep (e w) ξ hw'
  constructor
  · calc
      ‖w‖ = ‖e.symm (e w)‖ := by rw [e.symm_apply_apply]
      _ ≤ ‖e.symm.toContinuousLinearMap‖ * ‖e w‖ := e.symm.toContinuousLinearMap.le_opNorm (e w)
      _ ≤ (‖e.symm.toContinuousLinearMap‖ + 1) * ‖e w‖ :=
            mul_le_mul_of_nonneg_right (le_add_of_nonneg_right zero_le_one) (norm_nonneg _)
      _ = (‖e.symm.toContinuousLinearMap‖ + 1) * c.sourceNorm ξ := by rw [hnorm']
  · calc
      c.sourceNorm ξ = ‖e w‖ := hnorm'.symm
      _ ≤ ‖e.toContinuousLinearMap‖ * ‖w‖ := e.toContinuousLinearMap.le_opNorm w
      _ ≤ (‖e.toContinuousLinearMap‖ + 1) * ‖w‖ :=
            mul_le_mul_of_nonneg_right (le_add_of_nonneg_right zero_le_one) (norm_nonneg _)

theorem normChoice_equiv_target (m : FloerModelledDatum T p q k δ)
    (c : FloerNormChoice m.stage.includeData.1.raw) :
    ∃ K₁ K₂ : ℝ, 0 < K₁ ∧ 0 < K₂ ∧
      ∀ (y : m.Y) (η : FloerForms m.stage.includeData.1.raw), m.tgt.rel y η →
        ‖y‖ ≤ K₁ * c.targetNorm η ∧ c.targetNorm η ≤ K₂ * ‖y‖ := by
  obtain ⟨Y', _, _, _, mt', hmt'⟩ := FloerModels.proved.2.1 m.stage.includeData.1 c
  obtain ⟨e, he, _⟩ := FloerModels.proved.2.2.2 m.stage.includeData.1 m.Y Y' m.tgt mt'
  refine ⟨‖e.symm.toContinuousLinearMap‖ + 1, ‖e.toContinuousLinearMap‖ + 1,
    by linarith [norm_nonneg e.symm.toContinuousLinearMap],
    by linarith [norm_nonneg e.toContinuousLinearMap], fun y η hy => ?_⟩
  have hy' : mt'.rel (e y) η := he y η hy
  have hnorm' : ‖e y‖ = c.targetNorm η := by
    rw [← hmt']
    exact mt'.isRealization.norm_rep (e y) η hy'
  constructor
  · calc
      ‖y‖ = ‖e.symm (e y)‖ := by rw [e.symm_apply_apply]
      _ ≤ ‖e.symm.toContinuousLinearMap‖ * ‖e y‖ := e.symm.toContinuousLinearMap.le_opNorm (e y)
      _ ≤ (‖e.symm.toContinuousLinearMap‖ + 1) * ‖e y‖ :=
            mul_le_mul_of_nonneg_right (le_add_of_nonneg_right zero_le_one) (norm_nonneg _)
      _ = (‖e.symm.toContinuousLinearMap‖ + 1) * c.targetNorm η := by rw [hnorm']
  · calc
      c.targetNorm η = ‖e y‖ := hnorm'.symm
      _ ≤ ‖e.toContinuousLinearMap‖ * ‖y‖ := e.toContinuousLinearMap.le_opNorm y
      _ ≤ (‖e.toContinuousLinearMap‖ + 1) * ‖y‖ :=
            mul_le_mul_of_nonneg_right (le_add_of_nonneg_right zero_le_one) (norm_nonneg _)

/-- Adapted `FloerNormChoice` on `m₁` whose negative-end tube is `A` and cut is `≥ m₁.R + 2`. -/
theorem exists_tube_normChoice_left (m₁ : FloerModelledDatum T p q k δ) (A : FloerTube q) :
    ∃ c₁ : FloerNormChoice m₁.stage.includeData.1.raw,
      (m₁.R : ℝ) + 2 ≤ c₁.cut ∧ c₁.tube false = A := by
  have hin : ∃ N_A : ℝ, 0 ≤ N_A ∧ m₁.stage.map.inTube false A N_A := by
    obtain ⟨N_A, hN_A⟩ := Filter.eventually_atTop.mp (FloerEndMap.eventually_inTube m₁.stage.map false A)
    exact ⟨max N_A 0, le_max_right _ _, hN_A (max N_A 0) (le_max_left _ _)⟩
  obtain ⟨N_A, hN_A0, hinA⟩ := hin
  let M : ℝ := max ((m₁.R : ℝ) + 2) (max m₁.tgt.choice.cut N_A)
  have hM0 : 0 ≤ M := le_trans (by positivity) (le_max_left _ _)
  let tube : ∀ b : Bool, FloerTube (floerOrbitAt p q b) := fun b =>
    match b with
    | true => m₁.tgt.choice.tube true
    | false => A
  have hinTube : ∀ b : Bool, m₁.stage.map.inTube b (tube b) M := by
    intro b y hy
    cases b with
    | true =>
      exact m₁.tgt.choice.inTube true y
        (((le_max_left _ _).trans (le_max_right _ _)).trans hy)
    | false =>
      exact hinA y (((le_max_right _ _).trans (le_max_right _ _)).trans hy)
  obtain ⟨c₁, hcut, htube⟩ := mkAdaptedNormChoice m₁.stage.includeData.1 M hM0 tube hinTube
  refine ⟨c₁, ?_, ?_⟩
  · rw [hcut]; exact le_max_left _ _
  · rw [htube]

/-- Adapted `FloerNormChoice` on `m₂` whose positive-end tube is `A` and cut is `≥ m₂.R + 2`. -/
theorem exists_tube_normChoice_right (m₂ : FloerModelledDatum T q r k δ) (A : FloerTube q) :
    ∃ c₂ : FloerNormChoice m₂.stage.includeData.1.raw,
      (m₂.R : ℝ) + 2 ≤ c₂.cut ∧ c₂.tube true = A := by
  have hin : ∃ N_A : ℝ, 0 ≤ N_A ∧ m₂.stage.map.inTube true A N_A := by
    obtain ⟨N_A, hN_A⟩ := Filter.eventually_atTop.mp (FloerEndMap.eventually_inTube m₂.stage.map true A)
    exact ⟨max N_A 0, le_max_right _ _, hN_A (max N_A 0) (le_max_left _ _)⟩
  obtain ⟨N_A, hN_A0, hinA⟩ := hin
  let M : ℝ := max ((m₂.R : ℝ) + 2) (max m₂.tgt.choice.cut N_A)
  have hM0 : 0 ≤ M := le_trans (by positivity) (le_max_left _ _)
  let tube : ∀ b : Bool, FloerTube (floerOrbitAt q r b) := fun b =>
    match b with
    | true => A
    | false => m₂.tgt.choice.tube false
  have hinTube : ∀ b : Bool, m₂.stage.map.inTube b (tube b) M := by
    intro b y hy
    cases b with
    | true =>
      exact hinA y (((le_max_right _ _).trans (le_max_right _ _)).trans hy)
    | false =>
      exact m₂.tgt.choice.inTube false y
        (((le_max_left _ _).trans (le_max_right _ _)).trans hy)
  obtain ⟨c₂, hcut, htube⟩ := mkAdaptedNormChoice m₂.stage.includeData.1 M hM0 tube hinTube
  refine ⟨c₂, ?_, ?_⟩
  · rw [hcut]; exact le_max_left _ _
  · rw [htube]

end AdaptedNormChoice

/-! ### 3. Sequential a.e. convergence extraction for Closed Graph Theorem -/

section SeqAE

/-- Extract a strictly increasing subsequence along which `‖u (φ n) - w‖ ≤ (1 / 2) ^ n`. -/
private theorem exists_fast_subseq {E : Type*} [NormedAddCommGroup E]
    {u : ℕ → E} {w : E} (hu : Tendsto u atTop (𝓝 w)) :
    ∃ φ : ℕ → ℕ, StrictMono φ ∧ ∀ n : ℕ, ‖u (φ n) - w‖ ≤ (1 / 2 : ℝ) ^ n := by
  have hball : ∀ n : ℕ, ∃ N : ℕ, ∀ m ≥ N, ‖u m - w‖ ≤ (1 / 2 : ℝ) ^ n := by
    intro n
    have hpos : (0 : ℝ) < (1 / 2 : ℝ) ^ n := by positivity
    have hev := (tendsto_iff_norm_sub_tendsto_zero.1 hu).eventually (Iic_mem_nhds hpos)
    exact Filter.eventually_atTop.1 hev
  choose N hN using hball
  let φ : ℕ → ℕ := Nat.rec (N 0) (fun n prev => max (prev + 1) (N (n + 1)))
  have hstrict : StrictMono φ := strictMono_nat_of_lt_succ fun n => by
    change φ n < max (φ n + 1) (N (n + 1))
    exact lt_of_lt_of_le (Nat.lt_succ_self (φ n)) (le_max_left _ _)
  have hge : ∀ n : ℕ, N n ≤ φ n := by
    intro n
    cases n with
    | zero => exact le_rfl
    | succ n => exact le_max_right _ _
  exact ⟨φ, hstrict, fun n => hN n (φ n) (hge n)⟩

/-- If `u n → w` in a `FloerSourceModel`, some strictly increasing subsequence of representatives
converges pointwise a.e. to a representative of `w`. -/
theorem source_subseq_ae_tendsto {x : FloerOperatorDatum} {W : Type}
    [NormedAddCommGroup W] [NormedSpace ℝ W] (ms : FloerSourceModel x W)
    {u : ℕ → W} {w : W} (hu : Tendsto u atTop (𝓝 w))
    {ξs : ℕ → FloerAlong x.raw} {ξ : FloerAlong x.raw}
    (hξs : ∀ n, ms.rel (u n) (ξs n)) (hξ : ms.rel w ξ) :
    ∃ φ : ℕ → ℕ, StrictMono φ ∧
      ∀ᵐ y : PlaneCoord, Tendsto (fun n => ξs (φ n) y) atTop (𝓝 (ξ y)) := by
  obtain ⟨φ, hφ, hfast⟩ := exists_fast_subseq hu
  have hsemi := Seminorm.alongSeminorm x ms.choice x.raw.k
  have hmem : ∀ n, (ξs (φ n) - ξ) ∈ (sourceSpace ms.choice).sub := fun n =>
    ms.isRealization.rep_mem _ _ (source_sub ms (hξs (φ n)) hξ)
  have hbd : ∀ n, ms.choice.alongNorm x.raw.k x.raw.δ (ξs (φ n) - ξ) ≤ (1 / 2 : ℝ) ^ n := by
    intro n
    have hnorm := ms.isRealization.norm_rep _ _ (source_sub ms (hξs (φ n)) hξ)
    exact hnorm.symm.trans_le (hfast n)
  have h0 := hsemi.2.2.2 (fun n => ξs (φ n) - ξ) hmem hbd
  refine ⟨φ, hφ, ?_⟩
  filter_upwards [h0] with y hy
  have h := hy.add (tendsto_const_nhds (x := ξ y))
  have hfun : (fun n => (ξs (φ n) - ξ) y + ξ y) = fun n => ξs (φ n) y := by
    funext n; simp [Pi.sub_apply]
  rw [hfun, zero_add] at h
  exact h

/-- If `u n → w` in a `FloerTargetModel`, some strictly increasing subsequence of representatives
converges pointwise a.e. to a representative of `w`. -/
theorem target_subseq_ae_tendsto {x : FloerOperatorDatum} {Y : Type}
    [NormedAddCommGroup Y] [NormedSpace ℝ Y] (mt : FloerTargetModel x Y)
    {u : ℕ → Y} {w : Y} (hu : Tendsto u atTop (𝓝 w))
    {ηs : ℕ → FloerForms x.raw} {η : FloerForms x.raw}
    (hηs : ∀ n, mt.rel (u n) (ηs n)) (hη : mt.rel w η) :
    ∃ φ : ℕ → ℕ, StrictMono φ ∧
      ∀ᵐ y : PlaneCoord, Tendsto (fun n => ηs (φ n) y) atTop (𝓝 (η y)) := by
  obtain ⟨φ, hφ, hfast⟩ := exists_fast_subseq hu
  have hsemi := Seminorm.alongSeminorm x mt.choice (x.raw.k - 1)
  have hcomp : ∀ d : Fin 2, ∀ᵐ y : PlaneCoord,
      Tendsto (fun n => (ηs (φ n) - η) y (planeDir d)) atTop (𝓝 (0 : x.raw.target.E)) := by
    intro d
    have hmem : ∀ n, (fun y => (ηs (φ n) - η) y (planeDir d)) ∈
        {f : FloerAlong x.raw | IsPeriodicAE f ∧ x.raw.IsLocalSobolev (x.raw.k - 1) f ∧
          ∀ b, IsFloerTail (x.raw.k - 1) x.raw.δ mt.choice.cut
            (x.raw.tubeExpr b (mt.choice.tube b) f)} := by
      intro n
      have hm := mt.isRealization.rep_mem _ _ (target_sub mt (hηs (φ n)) hη)
      refine ⟨?_, (hm.2.2 d).1, (hm.2.2 d).2⟩
      filter_upwards [hm.1] with y hy
      change ((ηs (φ n) - η) (y + planeDir 0)) (planeDir d) = ((ηs (φ n) - η) y) (planeDir d)
      rw [hy]
    have hbd : ∀ n, mt.choice.alongNorm (x.raw.k - 1) x.raw.δ
        (fun y => (ηs (φ n) - η) y (planeDir d)) ≤ (1 / 2 : ℝ) ^ n := by
      intro n
      have hnonneg : ∀ d' : Fin 2, 0 ≤ mt.choice.alongNorm (x.raw.k - 1) x.raw.δ
          (fun y => (ηs (φ n) - η) y (planeDir d')) := fun d' =>
        FloerModels.alongNorm_nonneg (x := x) (c := mt.choice) (m := x.raw.k - 1)
          (fun y => (ηs (φ n) - η) y (planeDir d'))
      have h1 : mt.choice.alongNorm (x.raw.k - 1) x.raw.δ
          (fun y => (ηs (φ n) - η) y (planeDir d)) ≤ mt.choice.targetNorm (ηs (φ n) - η) := by
        unfold FloerNormChoice.targetNorm
        exact Finset.single_le_sum (fun d' _ => hnonneg d') (Finset.mem_univ d)
      have hnorm := mt.isRealization.norm_rep _ _ (target_sub mt (hηs (φ n)) hη)
      exact h1.trans (hnorm.symm.trans_le (hfast n))
    exact hsemi.2.2.2 _ hmem hbd
  refine ⟨φ, hφ, ?_⟩
  filter_upwards [hcomp 0, hcomp 1] with y h0 h1
  have hdiff : Tendsto (fun n => ηs (φ n) y - η y) atTop (𝓝 (0 : PlaneCoord →L[ℝ] x.raw.target.E)) := by
    rw [tendsto_iff_norm_sub_tendsto_zero]
    have hle : ∀ n, ‖(ηs (φ n) y - η y) - 0‖ ≤
        ‖(ηs (φ n) - η) y (planeDir 0)‖ + ‖(ηs (φ n) - η) y (planeDir 1)‖ := by
      intro n
      rw [sub_zero]
      refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun v => ?_
      have hv : v = v 0 • planeDir 0 + v 1 • planeDir 1 := by
        ext i; fin_cases i <;> simp [planeDir]
      have hv0 : |v 0| ≤ ‖v‖ := by
        have := abs_real_inner_le_norm (EuclideanSpace.single (0 : Fin 2) (1 : ℝ)) v
        simpa [EuclideanSpace.inner_single_left] using this
      have hv1 : |v 1| ≤ ‖v‖ := by
        have := abs_real_inner_le_norm (EuclideanSpace.single (1 : Fin 2) (1 : ℝ)) v
        simpa [EuclideanSpace.inner_single_left] using this
      calc
        ‖(ηs (φ n) y - η y) v‖
            = ‖v 0 • (ηs (φ n) y - η y) (planeDir 0) + v 1 • (ηs (φ n) y - η y) (planeDir 1)‖ := by
                conv_lhs => rw [hv]
                rw [map_add, _root_.map_smul, _root_.map_smul]
        _ ≤ ‖v 0 • (ηs (φ n) y - η y) (planeDir 0)‖ + ‖v 1 • (ηs (φ n) y - η y) (planeDir 1)‖ :=
              norm_add_le _ _
        _ = |v 0| * ‖(ηs (φ n) - η) y (planeDir 0)‖ + |v 1| * ‖(ηs (φ n) - η) y (planeDir 1)‖ := by
              simp [norm_smul, Real.norm_eq_abs, Pi.sub_apply]
        _ ≤ ‖v‖ * ‖(ηs (φ n) - η) y (planeDir 0)‖ + ‖v‖ * ‖(ηs (φ n) - η) y (planeDir 1)‖ := by
              gcongr
        _ = (‖(ηs (φ n) - η) y (planeDir 0)‖ + ‖(ηs (φ n) - η) y (planeDir 1)‖) * ‖v‖ := by ring
    have hsum : Tendsto (fun n => ‖(ηs (φ n) - η) y (planeDir 0)‖ +
        ‖(ηs (φ n) - η) y (planeDir 1)‖) atTop (𝓝 (0 : ℝ)) := by
      have ha := h0.norm; rw [norm_zero] at ha
      have hb := h1.norm; rw [norm_zero] at hb
      have hc := ha.add hb; rwa [add_zero] at hc
    exact squeeze_zero (fun _ => norm_nonneg _) hle hsum
  have h := hdiff.add (tendsto_const_nhds (x := η y))
  have hfun : (fun n => (ηs (φ n) y - η y) + η y) = fun n => ηs (φ n) y := by
    funext n; abel
  rw [hfun, zero_add] at h
  exact h

end SeqAE

end ImplicitAtlas.Impl.Full.XP.Completion.FredholmAnalysis.HoferGluing.ChoiceIndep.StabHom.RightInvSplit

end
