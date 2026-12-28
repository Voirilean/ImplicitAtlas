import ImplicitAtlas.Specs.Full.EL.FloerLinearization
import ImplicitAtlas.Impl.Full.XP.Completion.FredholmAnalysis.FloerDerivative.Basic
import ImplicitAtlas.Impl.Full.XP.Completion.FredholmAnalysis.FloerOperatorFredholm.Basic
import ImplicitAtlas.Impl.Full.XP.Completion.FredholmAnalysis.CompactFredholm.Stability.Proof
import ImplicitAtlas.Impl.Full.XP.TerminalAnalysis.RecoveredFredholm.DeterminantFamily.Chart.Basic
import ImplicitAtlas.Impl.Full.XP.TerminalAnalysis.RecoveredFredholm.DeterminantFamily.Correction.Basic

/-! # Local constancy, path invariance, and smooth-map reduction for the Floer Fredholm index

This module provides the foundational index-invariance infrastructure for Pardon C.13.5:
1. `weighted_shrink`: shrinking `δ` preserves weighted Sobolev membership of a cylinder map;
2. `operatorIndex_eq_of_conj` / `operatorIndex_eq_of_same_datum`: conjugation and model invariance;
3. `operatorIndex_eq_of_subsingleton`: trivial target fibres give index `0`;
4. `fiberIndex`, `isLocallyConstant_fiberIndex`, `fiberIndex_eq_of_path`: under
   `FloerLinearizationContinuity`, the Fredholm index is constant along continuous paths in
   `FloerParameterFiber`;
5. `exists_smooth_same_index`: for any datum `x` with nontrivial target fibre, there exists a
   smooth cylinder map `U` constant at both ends, arbitrarily close to `x.raw.map` in any open
   neighbourhood `O` of the diagonal, whose linearization has the same Fredholm index as `x`.
-/

noncomputable section

namespace ImplicitAtlas.Impl.Full.XP.Completion.FredholmAnalysis.FloerLinearization.Index

open Set Filter Topology MeasureTheory
open ImplicitAtlas.Full.EL ImplicitAtlas.Full.AN
open ImplicitAtlas.Impl.Full.XP.Completion.FredholmAnalysis
open ImplicitAtlas.Impl.Full.XP.TerminalAnalysis.RecoveredFredholm
open scoped Manifold ContDiff

/-- Shrinking the exponential weight `δ` preserves weighted Sobolev membership of a cylinder map. -/
theorem weighted_shrink {T : FloerTarget} {p q : FloerEnd T} {k : ℕ} {δ δ' : ℝ}
    {u : FloerCylinderMap T p q} (hu : u.weighted k δ) (hle : δ' ≤ δ) :
    u.weighted k δ' := by
  refine ⟨hu.1, fun b => ?_⟩
  obtain ⟨A, N, hN, hin, G, hG, hlt⟩ := hu.2 b
  refine ⟨A, N, hN, hin, G, hG, lt_of_le_of_lt ?_ hlt⟩
  have hmeas : MeasurableSet (endPeriod N) := by
    have h1 : MeasurableSet {y : PlaneCoord | (0 : ℝ) ≤ y 0} :=
      (isClosed_le continuous_const (continuous_apply 0)).measurableSet
    have h2 : MeasurableSet {y : PlaneCoord | y 0 < (1 : ℝ)} :=
      (isOpen_lt (continuous_apply 0) continuous_const).measurableSet
    have h3 : MeasurableSet {y : PlaneCoord | N ≤ y 1} :=
      (isClosed_le continuous_const (continuous_apply 1)).measurableSet
    exact h1.inter (h2.inter h3)
  refine Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun ab _ => ?_
  refine setLIntegral_mono_ae' hmeas (Eventually.of_forall fun y hy => ?_)
  have hy1 : 0 ≤ y 1 := le_trans hN hy.2.2
  have hexp : Real.exp (2 * δ' * y 1) ≤ Real.exp (2 * δ * y 1) :=
    Real.exp_le_exp.mpr (by nlinarith)
  exact ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left hexp (sq_nonneg _))

/-- Conjugate bounded operators have the same Fredholm index. -/
theorem operatorIndex_eq_of_conj {W Y V Z : Type}
    [NormedAddCommGroup W] [NormedSpace ℝ W] [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    [NormedAddCommGroup V] [NormedSpace ℝ V] [NormedAddCommGroup Z] [NormedSpace ℝ Z]
    (D : W →L[ℝ] Y) (D' : V →L[ℝ] Z) (e : W ≃L[ℝ] V) (f : Y ≃L[ℝ] Z)
    (hc : ∀ w, f (D w) = D' (e w)) :
    operatorIndex D = operatorIndex D' := by
  have hcomm : ∀ w, D' ((e : W →L[ℝ] V) w) = (f : Y →L[ℝ] Z) (D w) := fun w => (hc w).symm
  refine operatorIndex_eq_of_squareMaps_bijective D D' (e : W →L[ℝ] V) (f : Y →L[ℝ] Z) hcomm ?_ ?_
  · refine ⟨?_, ?_⟩
    · rintro ⟨w₁, hw₁⟩ ⟨w₂, hw₂⟩ h
      exact Subtype.ext (e.injective (congrArg Subtype.val h))
    · rintro ⟨v, hv⟩
      have hw : D (e.symm v) = 0 := by
        apply f.injective
        rw [map_zero, hc, e.apply_symm_apply]
        exact hv
      refine ⟨⟨e.symm v, hw⟩, Subtype.ext ?_⟩
      exact e.apply_symm_apply v
  · refine ⟨?_, ?_⟩
    · intro q₁ q₂ hq
      obtain ⟨y₁, rfl⟩ := Submodule.Quotient.mk_surjective _ q₁
      obtain ⟨y₂, rfl⟩ := Submodule.Quotient.mk_surjective _ q₂
      change Submodule.Quotient.mk (f y₁) = Submodule.Quotient.mk (f y₂) at hq
      rw [Submodule.Quotient.eq] at hq ⊢
      rw [← map_sub] at hq
      obtain ⟨v, hv⟩ := hq
      refine ⟨e.symm v, ?_⟩
      apply f.injective
      change f (D (e.symm v)) = f (y₁ - y₂)
      rw [hc, e.apply_symm_apply]
      exact hv
    · intro q
      obtain ⟨z, rfl⟩ := Submodule.Quotient.mk_surjective _ q
      refine ⟨Submodule.Quotient.mk (f.symm z), ?_⟩
      change Submodule.Quotient.mk (f (f.symm z)) = Submodule.Quotient.mk z
      rw [f.apply_symm_apply]

/-- Two linearizations of the same datum have the same Fredholm index. -/
theorem operatorIndex_eq_of_same_datum {x : FloerOperatorDatum}
    {W Y V Z : Type}
    [NormedAddCommGroup W] [NormedSpace ℝ W] [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    [NormedAddCommGroup V] [NormedSpace ℝ V] [NormedAddCommGroup Z] [NormedSpace ℝ Z]
    {D : W →L[ℝ] Y} {D' : V →L[ℝ] Z}
    (hD : IsFloerLinearization x D) (hD' : IsFloerLinearization x D') :
    operatorIndex D = operatorIndex D' := by
  obtain ⟨_, _, ms, mt, hms⟩ := hD
  obtain ⟨_, _, ns, nt, hns⟩ := hD'
  obtain ⟨e, f, _, _, hc⟩ := FloerDerivative.comparison x W Y V Z ms mt ns nt D D' hms hns
  exact operatorIndex_eq_of_conj D D' e f hc

/-- Any operator between subsingleton normed spaces has Fredholm index `0`. -/
theorem operatorIndex_eq_zero_of_subsingleton {W Y : Type}
    [NormedAddCommGroup W] [NormedSpace ℝ W] [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    [Subsingleton W] [Subsingleton Y] (D : W →L[ℝ] Y) :
    operatorIndex D = 0 := by
  haveI : Subsingleton (LinearMap.ker D.toLinearMap) := ⟨fun a b => Subtype.ext (Subsingleton.elim _ _)⟩
  haveI : Subsingleton (Y ⧸ LinearMap.range D.toLinearMap) := by
    refine ⟨fun a b => ?_⟩
    obtain ⟨y₁, rfl⟩ := Submodule.Quotient.mk_surjective _ a
    obtain ⟨y₂, rfl⟩ := Submodule.Quotient.mk_surjective _ b
    rw [Subsingleton.elim y₁ y₂]
  unfold operatorIndex
  simp [Module.finrank_zero_of_subsingleton]

/-- Every Floer datum has a well-defined canonical Fredholm index independent of model choice. -/
theorem exists_index (x : FloerOperatorDatum) :
    ∃ n : ℤ, ∀ (W Y : Type) [NormedAddCommGroup W] [NormedSpace ℝ W]
      [NormedAddCommGroup Y] [NormedSpace ℝ Y] (D : W →L[ℝ] Y),
      IsFloerLinearization x D → operatorIndex D = n := by
  obtain ⟨W, Y, _, _, _, _, D, hD⟩ := FloerDerivative.existence x
  exact ⟨operatorIndex D, fun _ _ _ _ _ _ D' hD' => operatorIndex_eq_of_same_datum hD' hD⟩

/-- Canonical Fredholm index attached to a point of `FloerParameterFiber`. -/
def fiberIndex {T : FloerTarget} {p q : FloerEnd T} {k : ℕ} {δ : ℝ}
    (x : FloerParameterFiber T p q k δ) : ℤ :=
  (exists_index x.1).choose

theorem fiberIndex_eq {T : FloerTarget} {p q : FloerEnd T} {k : ℕ} {δ : ℝ}
    (x : FloerParameterFiber T p q k δ)
    {W Y : Type} [NormedAddCommGroup W] [NormedSpace ℝ W]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    {D : W →L[ℝ] Y} (hD : IsFloerLinearization x.1 D) :
    operatorIndex D = fiberIndex x :=
  (exists_index x.1).choose_spec W Y D hD

/-- Under `FloerLinearizationContinuity`, the fiberwise Fredholm index is locally constant. -/
theorem isLocallyConstant_fiberIndex (hCont : FloerLinearizationContinuity)
    (T : FloerTarget) (p q : FloerEnd T) (k : ℕ) (δ : ℝ) :
    @IsLocallyConstant _ _ (FloerOperatorTopology T p q k δ)
      (fiberIndex (T := T) (p := p) (q := q) (k := k) (δ := δ)) := by
  letI : TopologicalSpace (FloerParameterFiber T p q k δ) := FloerOperatorTopology T p q k δ
  rw [IsLocallyConstant.iff_eventually_eq]
  intro x₀
  obtain ⟨U, W, Y, instWg, instWs, instYg, instYs, hUopen, hx₀U, hWcomp, hYcomp,
    τ, _, D, hDlin, hDcont, hDfred⟩ := hCont T p q k δ x₀
  letI := instWg
  letI := instWs
  letI := instYg
  letI := instYs
  letI := hWcomp
  letI := hYcomp
  let x₀U : U := ⟨x₀, hx₀U⟩
  obtain ⟨c⟩ := DeterminantFamily.Chart.nonempty_centre
    DeterminantFamily.Correction.correctionAnalysis ⟨τ.pull D x₀U, hDfred x₀U⟩
  have hopen : IsOpen c.domain :=
    DeterminantFamily.Chart.domain_open DeterminantFamily.Correction.correctionAnalysis c
  have hVsub : IsOpen ((fun x : U => τ.pull D x) ⁻¹' c.domain) :=
    hopen.preimage hDcont
  let V : Set (FloerParameterFiber T p q k δ) :=
    Subtype.val '' ((fun x : U => τ.pull D x) ⁻¹' c.domain)
  have hVopen : IsOpen V := hUopen.isOpenMap_subtype_val _ hVsub
  have hx₀V : x₀ ∈ V := ⟨x₀U, c.mem, rfl⟩
  have hpull_idx : ∀ x : U, operatorIndex (τ.pull D x) = fiberIndex x.1 := by
    intro x
    have hcomp := FloerDerivative.onModels x.1.1 (τ.Ws x) (τ.Ys x) (τ.srcModel x) (τ.tgtModel x)
    letI : CompleteSpace (τ.Ws x) := hcomp.1
    letI : CompleteSpace (τ.Ys x) := hcomp.2.1
    have hlin : IsFloerLinearization x.1.1 (D x) := (hDlin x).isFloerLinearization
    have hconj : operatorIndex (τ.pull D x) = operatorIndex (D x) :=
      operatorIndex_eq_of_conj (τ.pull D x) (D x) (τ.srcIso x) (τ.tgtIso x) fun w => by
        change (τ.tgtIso x) ((τ.tgtIso x).symm (D x (τ.srcIso x w))) = D x (τ.srcIso x w)
        exact (τ.tgtIso x).apply_symm_apply _
    exact hconj.trans (fiberIndex_eq x.1 hlin)
  filter_upwards [hVopen.mem_nhds hx₀V] with x hxV
  rcases hxV with ⟨xU, hxdom, rfl⟩
  have hidx := c.index_eq (hDfred x₀U) (hDfred xU) hxdom
  rw [← hpull_idx xU, ← hpull_idx x₀U]
  exact hidx

/-- A continuous path in `FloerParameterFiber` preserves `fiberIndex`. -/
theorem fiberIndex_eq_of_path (hCont : FloerLinearizationContinuity)
    {T : FloerTarget} {p q : FloerEnd T} {k : ℕ} {δ : ℝ}
    {γ : Set.Icc (0 : ℝ) 1 → FloerParameterFiber T p q k δ}
    (hγ : @Continuous _ _ inferInstance (FloerOperatorTopology T p q k δ) γ) :
    fiberIndex (γ ⟨0, left_mem_Icc.mpr zero_le_one⟩) =
      fiberIndex (γ ⟨1, right_mem_Icc.mpr zero_le_one⟩) := by
  letI : TopologicalSpace (FloerParameterFiber T p q k δ) := FloerOperatorTopology T p q k δ
  have hlc : IsLocallyConstant (fun t => fiberIndex (γ t)) :=
    (isLocallyConstant_fiberIndex hCont T p q k δ).comp_continuous hγ
  haveI : PreconnectedSpace (Set.Icc (0 : ℝ) 1) :=
    Subtype.preconnectedSpace isPreconnected_Icc
  exact hlc.apply_eq_of_isPreconnected isPreconnected_univ (mem_univ _) (mem_univ _)

/-- A norm-continuous family of Fredholm operators on fixed Banach spaces over `[0, 1]`
has constant Fredholm index. -/
theorem operatorIndex_eq_of_continuous_family {W Y : Type}
    [NormedAddCommGroup W] [NormedSpace ℝ W] [CompleteSpace W]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y] [CompleteSpace Y]
    {B : Set.Icc (0 : ℝ) 1 → W →L[ℝ] Y}
    (hBcont : Continuous B) (hBfred : ∀ t, fredholmCondition (B t)) :
    operatorIndex (B ⟨0, left_mem_Icc.mpr zero_le_one⟩) =
      operatorIndex (B ⟨1, right_mem_Icc.mpr zero_le_one⟩) := by
  have hlc : IsLocallyConstant (fun t => operatorIndex (B t)) := by
    rw [IsLocallyConstant.iff_eventually_eq]
    intro t₀
    obtain ⟨c⟩ := DeterminantFamily.Chart.nonempty_centre
      DeterminantFamily.Correction.correctionAnalysis ⟨B t₀, hBfred t₀⟩
    have hopen : IsOpen c.domain :=
      DeterminantFamily.Chart.domain_open DeterminantFamily.Correction.correctionAnalysis c
    filter_upwards [(hopen.preimage hBcont).mem_nhds c.mem] with t ht
    exact c.index_eq (hBfred t₀) (hBfred t) ht
  haveI : PreconnectedSpace (Set.Icc (0 : ℝ) 1) :=
    Subtype.preconnectedSpace isPreconnected_Icc
  exact hlc.apply_eq_of_isPreconnected isPreconnected_univ (mem_univ _) (mem_univ _)

/-- For any datum `x` with nontrivial target fibre and any open neighbourhood `O` of the diagonal,
there is a smooth cylinder map `U` constant at both ends with `(x.raw.liftMap y, U.outward true y) ∈ O`
for all `y`, whose linearization has the same Fredholm index as `x`. -/
theorem exists_smooth_same_index (x : FloerOperatorDatum) (hnt : Nontrivial x.raw.target.E)
    (O : Set (x.raw.target.M × x.raw.target.M)) (hOopen : IsOpen O)
    (hOdiag : ∀ m : x.raw.target.M, (m, m) ∈ O) :
    ∃ (U : FloerCylinderMap x.raw.target x.raw.p x.raw.q)
      (hU : U.weighted x.raw.k x.raw.δ),
      ContMDiff 𝓘(ℝ, PlaneCoord) x.raw.target.I ∞ (U.outward true) ∧
      (∃ R : ℝ, ∀ y : PlaneCoord, R ≤ |y 1| →
        U.outward true y = if 0 ≤ y 1 then x.raw.p.loop (y 0 : FloerTime)
          else x.raw.q.loop (y 0 : FloerTime)) ∧
      (∀ y : PlaneCoord, (x.raw.liftMap y, U.outward true y) ∈ O) ∧
      ∀ (W Y W₀ Y₀ : Type)
        [NormedAddCommGroup W] [NormedSpace ℝ W] [NormedAddCommGroup Y] [NormedSpace ℝ Y]
        [NormedAddCommGroup W₀] [NormedSpace ℝ W₀] [NormedAddCommGroup Y₀] [NormedSpace ℝ Y₀]
        (D : W →L[ℝ] Y) (D₀ : W₀ →L[ℝ] Y₀),
        IsFloerLinearization x D →
        IsFloerLinearization ⟨{ x.raw with map := U }, hU⟩ D₀ →
        operatorIndex D = operatorIndex D₀ := by
  obtain ⟨O₁, hO₁open, hO₁diag, hPert⟩ := FloerOperatorFredholm.Approximation.Perturbation.proved x hnt
  obtain ⟨U, hU, hUsmooth, hUconst, hUO⟩ :=
    FloerOperatorFredholm.Approximation.SmoothMap.proved x hnt (O ∩ O₁)
      (hOopen.inter hO₁open) (fun m => ⟨hOdiag m, hO₁diag m⟩)
  refine ⟨U, hU, hUsmooth, hUconst, fun y => (hUO y).1, ?_⟩
  intro W Y W₀ Y₀ _ _ _ _ _ _ _ _ D D₀ hD hD₀
  obtain ⟨hW, hY, ms, mt, hms⟩ := hD
  obtain ⟨hW₀, hY₀, ms₀, mt₀, hms₀⟩ := hD₀
  letI := hW
  letI := hY
  letI := hW₀
  letI := hY₀
  obtain ⟨e, f, hdecomp⟩ :=
    hPert U hU hUsmooth hUconst (fun y => (hUO y).2) W Y ms mt D hms W₀ Y₀ ms₀ mt₀ D₀ hms₀
  have hFred₀ : fredholmCondition D₀ :=
    FloerOperatorFredholm.proved ⟨{ x.raw with map := U }, hU⟩ W₀ Y₀ ms₀ mt₀ D₀ hms₀
  obtain ⟨c⟩ := DeterminantFamily.Chart.nonempty_centre
    DeterminantFamily.Correction.correctionAnalysis ⟨D₀, hFred₀⟩
  have hc_open : IsOpen c.domain :=
    DeterminantFamily.Chart.domain_open DeterminantFamily.Correction.correctionAnalysis c
  obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.mp hc_open D₀ c.mem
  obtain ⟨K, E, hK, hE, hEq⟩ := hdecomp ε hε
  have hmem : D₀ + E ∈ c.domain := by
    apply hball
    rw [Metric.mem_ball, dist_eq_norm, add_sub_cancel_left]
    exact hE
  obtain ⟨ε₁, hε₁, hSmall⟩ :=
    Elliptic.Cylindrical.FredholmTools.fredholmCondition_add_small D₀ hFred₀
  obtain ⟨K', E', hK', hE', hEq'⟩ := hdecomp (min ε ε₁) (lt_min hε hε₁)
  have hmem' : D₀ + E' ∈ c.domain := by
    apply hball
    rw [Metric.mem_ball, dist_eq_norm, add_sub_cancel_left]
    exact lt_of_lt_of_le hE' (min_le_left _ _)
  have hFredE' : fredholmCondition (D₀ + E') :=
    hSmall E' (lt_of_lt_of_le hE' (min_le_right _ _))
  have hIdxE' : operatorIndex (D₀ + E') = operatorIndex D₀ :=
    c.index_eq hFred₀ hFredE' hmem'
  have hIdxK' : operatorIndex (D₀ + E' + K') = operatorIndex (D₀ + E') :=
    (CompactFredholm.Stability.compact_stable (D₀ + E') K' hFredE' hK').2
  have hConj : operatorIndex D =
      operatorIndex ((f : Y →L[ℝ] Y₀).comp (D.comp (e.symm : W₀ →L[ℝ] W))) := by
    refine operatorIndex_eq_of_conj D ((f : Y →L[ℝ] Y₀).comp (D.comp (e.symm : W₀ →L[ℝ] W))) e f ?_
    intro w
    simp
  rw [hConj, hEq', hIdxK', hIdxE']

end ImplicitAtlas.Impl.Full.XP.Completion.FredholmAnalysis.FloerLinearization.Index
