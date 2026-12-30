import ImplicitAtlas.Specs.Full.EL.FloerGluingTubeIndepCtrlSplit
import ImplicitAtlas.Impl.Full.XP.Completion.FredholmAnalysis.HoferGluing.ChoiceIndep.Tube.Ctrl.Anal.TailHelpers
import ImplicitAtlas.Impl.Full.XP.Completion.FredholmAnalysis.HoferGluing.ChoiceIndep.Tube.Geom.StageCont
import ImplicitAtlas.Impl.Full.XP.Completion.FredholmAnalysis.FloerLinearization.Continuity.Trivialization.Basic
import ImplicitAtlas.Impl.Full.XP.Completion.FredholmAnalysis.FloerLinearization.Continuity.Norms.Basic
import ImplicitAtlas.Impl.Full.XP.Completion.FredholmAnalysis.FloerLinearization.Continuity.Operator.Basic
import ImplicitAtlas.Impl.Full.XP.Completion.FredholmAnalysis.FloerDerivative.Basic
import ImplicitAtlas.Impl.Full.XP.Completion.FredholmAnalysis.Rows.Evaluations.Basic
import ImplicitAtlas.Impl.Full.XP.TerminalAnalysis.RecoveredFredholm.FloerEndMap.Basic

/-!
# Constant-orbit stage `sq`, its geometric trivialization `g_q`, and cutoff-stage convergence

Constructs:
1. `constOrbitPath`, `constOrbitMap`, `constOrbitStage`: the constant-orbit Floer stage
   `sq : FloerStage T q q k δ 0` at `(q.loop, q.H, m₁.stage.path.minus)`.
2. `ConstOrbitSetup`: bundles `sq`, a `FloerGeometricTrivialization sq.includeData Uq`,
   the family of linearizations `D_q`, and operator-norm continuity `op_diff_small` from
   `FloerLinearization.Continuity.Operator.proved`.
3. `neckBump` and `mkNeckStage`: builds a `FloerStage T q q k δ 0` from a periodic neck-supported
   `A₁`-log vector `v` (`v = 0` for `|y 1| ≥ 2`), with a uniform neighborhood criterion
   `mkNeckStage_mem_nhds` into `FloerStage.standard T q q k δ 0`.
4. `neckDeformStage`, `neckShift1Stage`, `neckShift2Stage`: neck cutoffs of `deformMap`,
   shifted `m₁`, and shifted `m₂`, converging to `sq` in `FloerStage.standard T q q k δ 0`
   (uniformly in `t ∈ unitInterval` for `neckDeformStage`).
5. `tail1Stage`, `tail2Stage`: tail cutoffs of `m₁` (for `s ≤ -R`) and `m₂` (for `s ≥ R`),
   converging to `sq` in `FloerStage.standard T q q k δ 0` as `R → ∞`.
-/

noncomputable section

set_option autoImplicit false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unusedSectionVars false
set_option maxHeartbeats 1500000
set_option synthInstance.maxHeartbeats 160000

namespace ImplicitAtlas.Impl.Full.XP.Completion.FredholmAnalysis.HoferGluing.ChoiceIndep.Tube.Ctrl.Anal

open Filter Topology Set MeasureTheory Metric
open ImplicitAtlas.Full.AN ImplicitAtlas.Full.EL
open ImplicitAtlas.Impl.Full.XP.Completion.FredholmAnalysis
open ImplicitAtlas.Impl.Full.XP.Completion.FredholmAnalysis.FloerLinearization.Continuity
open ImplicitAtlas.Impl.Full.XP.Completion.FredholmAnalysis.HoferGluing.Preglue
open ImplicitAtlas.Impl.Full.XP.Completion.FredholmAnalysis.HoferGluing.ChoiceIndep.Tube.Geom
open ImplicitAtlas.Impl.Full.XP.Completion.FredholmAnalysis.HoferLocal.Existence.Smooth
  (enorm_le_sum_cover comp_enorm_tendsto)
open ImplicitAtlas.Impl.Full.XP.TerminalAnalysis.RecoveredFredholm.FloerEndMap
open scoped Manifold ContDiff ENNReal

/-! ### 1. Constant-orbit stage `sq` and its geometric trivialization -/

section ConstOrbit

variable {T : FloerTarget} {p q r : FloerEnd T} {k : ℕ} {δ : ℝ}

/-- Constant coefficient path `(q.H, Jq)` on the cylinder. -/
def constOrbitPath (q : FloerEnd T) (Jq : AlmostComplexStructure T.I T.M)
    (hsmJ : letI := T.σ.manifold
      ContMDiff (𝓘(ℝ, ℝ).prod T.I.tangent) T.I.tangent ∞
        (fun z : ℝ × TangentBundle T.I T.M =>
          (⟨z.2.1, Jq.endo z.2.1 z.2.2⟩ : TangentBundle T.I T.M)))
    (hJq : T.σ.IsCompatibleWith Jq) : FloerCylinderPath T q q where
  H := fun _ => q.H
  smoothH := by
    letI := T.σ.manifold
    have hproj : ContMDiff ((𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℝ)).prod T.I) (𝓘(ℝ, ℝ).prod T.I) ∞
        (fun z : (ℝ × ℝ) × T.M => (z.1.1, z.2)) :=
      (contMDiff_fst.comp contMDiff_fst).prod_mk contMDiff_snd
    exact q.smoothH.comp hproj
  J := fun _ => Jq
  smoothJ := hsmJ
  compatible := fun _ => hJq
  minus := Jq
  plus := Jq
  atMinus := Filter.Eventually.of_forall fun _ => ⟨rfl, rfl⟩
  atPlus := Filter.Eventually.of_forall fun _ => ⟨rfl, rfl⟩

/-- Constant cylinder map `(t, s) ↦ q.loop t`. -/
def constOrbitMap (q : FloerEnd T) : FloerCylinderMap T q q where
  u := ⟨fun z => q.loop z.1, by
    letI := T.σ.manifold
    have hloop : Continuous q.loop := isQuotientMap_quotient_mk'.continuous_iff.2 q.smooth.continuous
    exact hloop.comp continuous_fst⟩
  negative := fun _ _ hW => Filter.eventually_atBot.2 ⟨0, fun _ _ t => hW t⟩
  positive := fun _ _ hW => Filter.eventually_atTop.2 ⟨0, fun _ _ t => hW t⟩

theorem constOrbitMap_weighted (q : FloerEnd T) (A : FloerTube q) (k : ℕ) (δ : ℝ) :
    (constOrbitMap q).weighted k δ := by
  letI := T.σ.manifold
  letI := T.σ.finite
  haveI : T.I.Boundaryless := ⟨T.boundaryless⟩
  have hsm : ContMDiff 𝓘(ℝ, PlaneCoord) T.I ∞ ((constOrbitMap q).outward true) :=
    q.smooth.comp (EuclideanSpace.proj (0 : Fin 2) : PlaneCoord →L[ℝ] ℝ).contDiff.contMDiff
  have hloc : (constOrbitMap q).localW k := by
    intro x V hV hVc hpatch n e' j
    set O : Set PlaneCoord := (constOrbitMap q).outward true ⁻¹' (extChartAt T.I x).source
    have hO_open : IsOpen O := (isOpen_extChartAt_source x).preimage hsm.continuous
    have hcoord_sm : ContDiffOn ℝ ∞ (fun y => (constOrbitMap q).coord x e' y j) O := by
      have h1 : ContMDiffOn 𝓘(ℝ, PlaneCoord) 𝓘(ℝ, T.E) ∞
          (fun y => extChartAt T.I x ((constOrbitMap q).outward true y)) O :=
        contMDiffOn_extChartAt.comp hsm.contMDiffOn fun _ hy => by
          simpa [O, extChartAt_source] using hy
      have h2 : ContDiffOn ℝ ∞ (fun y => extChartAt T.I x ((constOrbitMap q).outward true y)) O := by
        have h := (contMDiffOn_iff.1 h1).2 0 0
        simpa [extChartAt_model_space_eq_id] using h
      exact ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin n => ℝ) j).comp
        e'.toContinuousLinearMap).contDiff.comp_contDiffOn h2
    exact Rows.Evaluations.isChartSobolev_of_smoothOn hV hO_open hVc subset_closure hpatch
      (fun _ => hcoord_sm.of_le (by exact_mod_cast le_top)) k
  refine ⟨hloc, fun b => ?_⟩
  cases b with
  | true =>
    refine ⟨A, 0, le_rfl, fun y _ => ?_, ?_⟩
    · change q.loop (y 0 : FloerTime) ∈ A.image (y 0 : FloerTime)
      simpa only [A.center] using (A.log_exp (y 0 : FloerTime) 0 (A.zero _)).1
    · refine ⟨fun _ _ _ => 0, fun i ab _ => ⟨?_, fun _ => rfl, aestronglyMeasurable_const⟩, ?_⟩
      · have h0 : (fun y : PlaneCoord => (constOrbitMap q).logAt true A y i) = fun _ => 0 := by
          ext y; change A.log (y 0 : FloerTime) (q.loop (y 0 : FloerTime)) i = 0
          rw [A.log_center]; rfl
        rw [h0]
        clear h0
        change chartWeakDerivWord (endStrip 0) (chartDirectionWord ab) (fun _ => 0) (fun _ => 0)
        induction (chartDirectionWord ab) with
        | nil => exact EventuallyEq.rfl
        | cons d w ih =>
          exact ⟨fun _ => 0, ih,
            fun _ _ => ⟨endStrip 0, self_mem_nhdsWithin, integrableOn_zero⟩,
            fun _ _ => ⟨endStrip 0, self_mem_nhdsWithin, integrableOn_zero⟩,
            fun _ _ => by simp⟩
      · simp only [zero_pow (by norm_num : 2 ≠ 0), zero_mul, ENNReal.ofReal_zero,
          lintegral_zero, Finset.sum_const_zero, ENNReal.zero_lt_top]
  | false =>
    refine ⟨A, 0, le_rfl, fun y _ => ?_, ?_⟩
    · change q.loop (y 0 : FloerTime) ∈ A.image (y 0 : FloerTime)
      simpa only [A.center] using (A.log_exp (y 0 : FloerTime) 0 (A.zero _)).1
    · refine ⟨fun _ _ _ => 0, fun i ab _ => ⟨?_, fun _ => rfl, aestronglyMeasurable_const⟩, ?_⟩
      · have h0 : (fun y : PlaneCoord => (constOrbitMap q).logAt false A y i) = fun _ => 0 := by
          ext y; change A.log (y 0 : FloerTime) (q.loop (y 0 : FloerTime)) i = 0
          rw [A.log_center]; rfl
        rw [h0]
        clear h0
        change chartWeakDerivWord (endStrip 0) (chartDirectionWord ab) (fun _ => 0) (fun _ => 0)
        induction (chartDirectionWord ab) with
        | nil => exact EventuallyEq.rfl
        | cons d w ih =>
          exact ⟨fun _ => 0, ih,
            fun _ _ => ⟨endStrip 0, self_mem_nhdsWithin, integrableOn_zero⟩,
            fun _ _ => ⟨endStrip 0, self_mem_nhdsWithin, integrableOn_zero⟩,
            fun _ _ => by simp⟩
      · simp only [zero_pow (by norm_num : 2 ≠ 0), zero_mul, ENNReal.ofReal_zero,
          lintegral_zero, Finset.sum_const_zero, ENNReal.zero_lt_top]

/-- The constant-orbit stage `sq : FloerStage T q q k δ 0` matching the negative end of `m₁`. -/
def constOrbitStage (m₁ : FloerModelledDatum T p q k δ) (A₁ : FloerTube q) :
    FloerStage T q q k δ 0 where
  path := constOrbitPath q m₁.stage.path.minus (by
    letI := T.σ.manifold
    obtain ⟨s₀, hs₀⟩ := eventually_atBot.1 m₁.stage.path.atMinus
    have hJeq : m₁.stage.path.J s₀ = m₁.stage.path.minus := (hs₀ s₀ le_rfl).2
    have hcomp : ContMDiff (𝓘(ℝ, ℝ).prod T.I.tangent) (𝓘(ℝ, ℝ).prod T.I.tangent) ∞
        (fun z : ℝ × TangentBundle T.I T.M => (s₀, z.2)) :=
      contMDiff_const.prod_mk contMDiff_snd
    simpa only [Function.comp_def, hJeq] using m₁.stage.path.smoothJ.comp hcomp) (by
    obtain ⟨s₀, hs₀⟩ := eventually_atBot.1 m₁.stage.path.atMinus
    rw [← (hs₀ s₀ le_rfl).2]
    exact m₁.stage.path.compatible s₀)
  small := ⟨m₁.stage.small.1, m₁.stage.small.2.1, m₁.stage.small.2.2.1,
    m₁.stage.small.2.2.2.1, m₁.stage.small.2.2.2.1⟩
  map := constOrbitMap q
  weighted := constOrbitMap_weighted q A₁ k δ
  left := fun _ _ => ⟨rfl, rfl⟩
  right := fun _ _ => ⟨rfl, rfl⟩

/-- Packaged constant-orbit trivialization and operator continuity data at `sq`. -/
structure ConstOrbitSetup (m₁ : FloerModelledDatum T p q k δ) (A₁ : FloerTube q) : Type 1 where
  sq : FloerStage T q q k δ 0
  sq_eq : sq = constOrbitStage m₁ A₁
  Uq : Set (FloerParameterFiber T q q k δ)
  hUq : @IsOpen _ (FloerOperatorTopology T q q k δ) Uq
  hsq_Uq : sq.includeData ∈ Uq
  g : FloerGeometricTrivialization sq.includeData Uq
  D : ∀ x : Uq, g.toTrivialization.Ws x →L[ℝ] g.toTrivialization.Ys x
  hD : ∀ x : Uq, IsFloerLinearizationOn (g.toTrivialization.srcModel x)
    (g.toTrivialization.tgtModel x) (D x)
  hFred : ∀ x : Uq, fredholmCondition (D x)
  hnorms : g.toTrivialization.NormsContinuous
  hcont : @Continuous Uq (g.W →L[ℝ] g.Y)
    (TopologicalSpace.induced Subtype.val (FloerOperatorTopology T q q k δ)) _
    (fun x : Uq => g.toTrivialization.pull D x)

/-- Existence of `ConstOrbitSetup` from `Trivialization.proved`, `Norms.proved`,
`FloerDerivative.onModels`, and `Operator.proved`. -/
theorem exists_constOrbitSetup (m₁ : FloerModelledDatum T p q k δ) (A₁ : FloerTube q) :
    Nonempty (ConstOrbitSetup m₁ A₁) := by
  letI : TopologicalSpace (FloerParameterFiber T q q k δ) := FloerOperatorTopology T q q k δ
  let sq := constOrbitStage m₁ A₁
  obtain ⟨Uq, hUq, hsq_Uq, ⟨g⟩⟩ := Trivialization.proved T q q k δ sq.includeData
  have hnorms := Norms.proved T q q k δ sq.includeData Uq hUq hsq_Uq g
  have hD_ex : ∀ x : Uq, ∃ (D : g.toTrivialization.Ws x →L[ℝ] g.toTrivialization.Ys x),
      IsFloerLinearizationOn (g.toTrivialization.srcModel x)
        (g.toTrivialization.tgtModel x) D ∧ fredholmCondition D := fun x => by
    obtain ⟨_, _, D, hmod, hfred⟩ := FloerDerivative.onModels x.1.1
      (g.toTrivialization.Ws x) (g.toTrivialization.Ys x)
      (g.toTrivialization.srcModel x) (g.toTrivialization.tgtModel x)
    exact ⟨D, hmod, hfred⟩
  choose D hD hFred using hD_ex
  have hcont := Operator.proved T q q k δ sq.includeData Uq hUq hsq_Uq g D hD
  exact ⟨{
    sq := sq
    sq_eq := rfl
    Uq := Uq
    hUq := hUq
    hsq_Uq := hsq_Uq
    g := g
    D := D
    hD := hD
    hFred := hFred
    hnorms := hnorms
    hcont := hcont }⟩

/-- Uniform norm equivalence of `srcIso` / `tgtIso` near `sq` from `hnorms`. -/
theorem ConstOrbitSetup.iso_bounds_near_sq {m₁ : FloerModelledDatum T p q k δ} {A₁ : FloerTube q}
    (S : ConstOrbitSetup m₁ A₁) :
    ∃ (C_iso : ℝ) (V : Set (FloerStage T q q k δ 0)),
      0 < C_iso ∧ V ∈ @nhds _ (FloerStage.standard T q q k δ 0) S.sq ∧
      ∀ a ∈ V, ∃ ha : a.includeData ∈ S.Uq,
        (∀ w : S.g.W, ‖S.g.toTrivialization.srcIso ⟨a.includeData, ha⟩ w‖ ≤ C_iso * ‖w‖ ∧
          ‖w‖ ≤ C_iso * ‖S.g.toTrivialization.srcIso ⟨a.includeData, ha⟩ w‖) ∧
        (∀ y : S.g.Y, ‖S.g.toTrivialization.tgtIso ⟨a.includeData, ha⟩ y‖ ≤ C_iso * ‖y‖ ∧
          ‖y‖ ≤ C_iso * ‖S.g.toTrivialization.tgtIso ⟨a.includeData, ha⟩ y‖) := by
  letI : TopologicalSpace (FloerParameterFiber T q q k δ) := FloerOperatorTopology T q q k δ
  letI : TopologicalSpace (FloerStage T q q k δ 0) := FloerStage.standard T q q k δ 0
  let x₀ : S.Uq := ⟨S.sq.includeData, S.hsq_Uq⟩
  let a₁ : ℝ := ‖(S.g.toTrivialization.srcIso x₀ : S.g.W →L[ℝ] S.g.toTrivialization.Ws x₀)‖
  let a₂ : ℝ := ‖((S.g.toTrivialization.srcIso x₀).symm : S.g.toTrivialization.Ws x₀ →L[ℝ] S.g.W)‖
  let b₁ : ℝ := ‖(S.g.toTrivialization.tgtIso x₀ : S.g.Y →L[ℝ] S.g.toTrivialization.Ys x₀)‖
  let b₂ : ℝ := ‖((S.g.toTrivialization.tgtIso x₀).symm : S.g.toTrivialization.Ys x₀ →L[ℝ] S.g.Y)‖
  let M₀ : ℝ := max (max a₁ a₂) (max b₁ b₂) + 1
  have ha₁ : a₁ ≤ M₀ := by
    have h1 : a₁ ≤ max a₁ a₂ := le_max_left _ _
    have h2 : max a₁ a₂ ≤ max (max a₁ a₂) (max b₁ b₂) := le_max_left _ _
    change a₁ ≤ max (max a₁ a₂) (max b₁ b₂) + 1; linarith
  have ha₂ : a₂ ≤ M₀ := by
    have h1 : a₂ ≤ max a₁ a₂ := le_max_right _ _
    have h2 : max a₁ a₂ ≤ max (max a₁ a₂) (max b₁ b₂) := le_max_left _ _
    change a₂ ≤ max (max a₁ a₂) (max b₁ b₂) + 1; linarith
  have hb₁ : b₁ ≤ M₀ := by
    have h1 : b₁ ≤ max b₁ b₂ := le_max_left _ _
    have h2 : max b₁ b₂ ≤ max (max a₁ a₂) (max b₁ b₂) := le_max_right _ _
    change b₁ ≤ max (max a₁ a₂) (max b₁ b₂) + 1; linarith
  have hb₂ : b₂ ≤ M₀ := by
    have h1 : b₂ ≤ max b₁ b₂ := le_max_right _ _
    have h2 : max b₁ b₂ ≤ max (max a₁ a₂) (max b₁ b₂) := le_max_right _ _
    change b₂ ≤ max (max a₁ a₂) (max b₁ b₂) + 1; linarith
  have h1leM : 1 ≤ M₀ := by
    have h0 : (0 : ℝ) ≤ max (max a₁ a₂) (max b₁ b₂) :=
      le_trans (norm_nonneg _) (le_trans (le_max_left a₁ a₂) (le_max_left _ _))
    change 1 ≤ max (max a₁ a₂) (max b₁ b₂) + 1; linarith
  have hM₀_pos : 0 < M₀ := by linarith
  have hε_pos : 0 < (1 / (2 * M₀) : ℝ) := by positivity
  have hnh := S.hnorms x₀ (1 / (2 * M₀)) hε_pos
  rw [Filter.Eventually, _root_.mem_nhds_iff] at hnh
  obtain ⟨t, ht_sub, ht_open, hx₀_t⟩ := hnh
  rw [isOpen_induced_iff] at ht_open
  obtain ⟨W, hW_open, hW_eq⟩ := ht_open
  let U' : Set (FloerParameterFiber T q q k δ) := S.Uq ∩ W
  have hU'_open : IsOpen U' := S.hUq.inter hW_open
  have hx₀_U' : S.sq.includeData ∈ U' := by
    refine ⟨S.hsq_Uq, ?_⟩
    have : x₀ ∈ Subtype.val ⁻¹' W := by rwa [hW_eq]
    exact this
  let V : Set (FloerStage T q q k δ 0) := FloerStage.includeData ⁻¹' U'
  refine ⟨2 * M₀, V, by positivity, (hU'_open.preimage FloerStage.continuous_includeData).mem_nhds hx₀_U',
    fun a ha => ?_⟩
  refine ⟨ha.1, ?_⟩
  have ha_t : (⟨a.includeData, ha.1⟩ : S.Uq) ∈ t := by
    have : (⟨a.includeData, ha.1⟩ : S.Uq) ∈ Subtype.val ⁻¹' W := ha.2
    rwa [hW_eq] at this
  obtain ⟨hsrc, htgt⟩ := ht_sub ha_t
  have hs_up : ∀ w : S.g.W, ‖S.g.toTrivialization.srcIso x₀ w‖ ≤ M₀ * ‖w‖ := fun w => by
    have h1 : ‖S.g.toTrivialization.srcIso x₀ w‖ ≤ a₁ * ‖w‖ :=
      (S.g.toTrivialization.srcIso x₀).toContinuousLinearMap.le_opNorm w
    exact h1.trans (mul_le_mul_of_nonneg_right ha₁ (norm_nonneg w))
  have hs_lo : ∀ w : S.g.W, ‖w‖ ≤ M₀ * ‖S.g.toTrivialization.srcIso x₀ w‖ := fun w => by
    have h1 : ‖(S.g.toTrivialization.srcIso x₀).symm (S.g.toTrivialization.srcIso x₀ w)‖ ≤
        a₂ * ‖S.g.toTrivialization.srcIso x₀ w‖ :=
      (S.g.toTrivialization.srcIso x₀).symm.toContinuousLinearMap.le_opNorm _
    rw [ContinuousLinearEquiv.symm_apply_apply] at h1
    exact h1.trans (mul_le_mul_of_nonneg_right ha₂ (norm_nonneg _))
  have ht_up : ∀ y : S.g.Y, ‖S.g.toTrivialization.tgtIso x₀ y‖ ≤ M₀ * ‖y‖ := fun y => by
    have h1 : ‖S.g.toTrivialization.tgtIso x₀ y‖ ≤ b₁ * ‖y‖ :=
      (S.g.toTrivialization.tgtIso x₀).toContinuousLinearMap.le_opNorm y
    exact h1.trans (mul_le_mul_of_nonneg_right hb₁ (norm_nonneg y))
  have ht_lo : ∀ y : S.g.Y, ‖y‖ ≤ M₀ * ‖S.g.toTrivialization.tgtIso x₀ y‖ := fun y => by
    have h1 : ‖(S.g.toTrivialization.tgtIso x₀).symm (S.g.toTrivialization.tgtIso x₀ y)‖ ≤
        b₂ * ‖S.g.toTrivialization.tgtIso x₀ y‖ :=
      (S.g.toTrivialization.tgtIso x₀).symm.toContinuousLinearMap.le_opNorm _
    rw [ContinuousLinearEquiv.symm_apply_apply] at h1
    exact h1.trans (mul_le_mul_of_nonneg_right hb₂ (norm_nonneg _))
  have hinv_le : (1 / (2 * M₀) : ℝ) ≤ M₀ := by
    have : 1 ≤ 2 * M₀ * M₀ := by nlinarith
    rw [div_le_iff₀ (by positivity)]
    linarith
  refine ⟨fun w => ⟨?_, ?_⟩, fun y => ⟨?_, ?_⟩⟩
  · have hdiff : ‖S.g.toTrivialization.srcIso ⟨a.includeData, ha.1⟩ w‖ -
        ‖S.g.toTrivialization.srcIso x₀ w‖ ≤ 1 / (2 * M₀) * ‖w‖ := (abs_le.1 (hsrc w)).2
    calc ‖S.g.toTrivialization.srcIso ⟨a.includeData, ha.1⟩ w‖
        = (‖S.g.toTrivialization.srcIso ⟨a.includeData, ha.1⟩ w‖ - ‖S.g.toTrivialization.srcIso x₀ w‖) +
            ‖S.g.toTrivialization.srcIso x₀ w‖ := by ring
      _ ≤ 1 / (2 * M₀) * ‖w‖ + M₀ * ‖w‖ := add_le_add hdiff (hs_up w)
      _ ≤ M₀ * ‖w‖ + M₀ * ‖w‖ := add_le_add_right (mul_le_mul_of_nonneg_right hinv_le (norm_nonneg w)) _
      _ = 2 * M₀ * ‖w‖ := by ring
  · have hdiff : -(1 / (2 * M₀) * ‖w‖) ≤
        ‖S.g.toTrivialization.srcIso ⟨a.includeData, ha.1⟩ w‖ -
          ‖S.g.toTrivialization.srcIso x₀ w‖ := (abs_le.1 (hsrc w)).1
    have hmul : M₀ * (1 / (2 * M₀) * ‖w‖) = ‖w‖ / 2 := by field_simp [hM₀_pos.ne']; ring
    have hstep : ‖S.g.toTrivialization.srcIso x₀ w‖ - 1 / (2 * M₀) * ‖w‖ ≤
        ‖S.g.toTrivialization.srcIso ⟨a.includeData, ha.1⟩ w‖ := by linarith
    have h2 := mul_le_mul_of_nonneg_left hstep hM₀_pos.le
    rw [mul_sub, hmul] at h2
    have h3 : ‖w‖ - ‖w‖ / 2 ≤ M₀ * ‖S.g.toTrivialization.srcIso ⟨a.includeData, ha.1⟩ w‖ :=
      (sub_le_sub_right (hs_lo w) (‖w‖ / 2)).trans h2
    calc ‖w‖ = 2 * (‖w‖ - ‖w‖ / 2) := by ring
      _ ≤ 2 * (M₀ * ‖S.g.toTrivialization.srcIso ⟨a.includeData, ha.1⟩ w‖) :=
          mul_le_mul_of_nonneg_left h3 (by norm_num)
      _ = 2 * M₀ * ‖S.g.toTrivialization.srcIso ⟨a.includeData, ha.1⟩ w‖ := by ring
  · have hdiff : ‖S.g.toTrivialization.tgtIso ⟨a.includeData, ha.1⟩ y‖ -
        ‖S.g.toTrivialization.tgtIso x₀ y‖ ≤ 1 / (2 * M₀) * ‖y‖ := (abs_le.1 (htgt y)).2
    calc ‖S.g.toTrivialization.tgtIso ⟨a.includeData, ha.1⟩ y‖
        = (‖S.g.toTrivialization.tgtIso ⟨a.includeData, ha.1⟩ y‖ - ‖S.g.toTrivialization.tgtIso x₀ y‖) +
            ‖S.g.toTrivialization.tgtIso x₀ y‖ := by ring
      _ ≤ 1 / (2 * M₀) * ‖y‖ + M₀ * ‖y‖ := add_le_add hdiff (ht_up y)
      _ ≤ M₀ * ‖y‖ + M₀ * ‖y‖ := add_le_add_right (mul_le_mul_of_nonneg_right hinv_le (norm_nonneg y)) _
      _ = 2 * M₀ * ‖y‖ := by ring
  · have hdiff : -(1 / (2 * M₀) * ‖y‖) ≤
        ‖S.g.toTrivialization.tgtIso ⟨a.includeData, ha.1⟩ y‖ -
          ‖S.g.toTrivialization.tgtIso x₀ y‖ := (abs_le.1 (htgt y)).1
    have hmul : M₀ * (1 / (2 * M₀) * ‖y‖) = ‖y‖ / 2 := by field_simp [hM₀_pos.ne']; ring
    have hstep : ‖S.g.toTrivialization.tgtIso x₀ y‖ - 1 / (2 * M₀) * ‖y‖ ≤
        ‖S.g.toTrivialization.tgtIso ⟨a.includeData, ha.1⟩ y‖ := by linarith
    have h2 := mul_le_mul_of_nonneg_left hstep hM₀_pos.le
    rw [mul_sub, hmul] at h2
    have h3 : ‖y‖ - ‖y‖ / 2 ≤ M₀ * ‖S.g.toTrivialization.tgtIso ⟨a.includeData, ha.1⟩ y‖ :=
      (sub_le_sub_right (ht_lo y) (‖y‖ / 2)).trans h2
    calc ‖y‖ = 2 * (‖y‖ - ‖y‖ / 2) := by ring
      _ ≤ 2 * (M₀ * ‖S.g.toTrivialization.tgtIso ⟨a.includeData, ha.1⟩ y‖) :=
          mul_le_mul_of_nonneg_left h3 (by norm_num)
      _ = 2 * M₀ * ‖S.g.toTrivialization.tgtIso ⟨a.includeData, ha.1⟩ y‖ := by ring

/-- Operator-norm continuity at `sq`: for every `ε > 0`, there is a neighborhood `V` of `sq`
in `FloerStage.standard T q q k δ 0` mapped into `Uq` with `‖pull D a - pull D sq‖ < ε`. -/
theorem ConstOrbitSetup.op_diff_small {m₁ : FloerModelledDatum T p q k δ} {A₁ : FloerTube q}
    (S : ConstOrbitSetup m₁ A₁) {ε : ℝ} (hε : 0 < ε) :
    ∃ V : Set (FloerStage T q q k δ 0),
      V ∈ @nhds _ (FloerStage.standard T q q k δ 0) S.sq ∧
      ∀ a ∈ V, ∃ ha : a.includeData ∈ S.Uq,
        ‖S.g.toTrivialization.pull S.D ⟨a.includeData, ha⟩ -
          S.g.toTrivialization.pull S.D ⟨S.sq.includeData, S.hsq_Uq⟩‖ < ε := by
  letI : TopologicalSpace (FloerParameterFiber T q q k δ) := FloerOperatorTopology T q q k δ
  letI : TopologicalSpace (FloerStage T q q k δ 0) := FloerStage.standard T q q k δ 0
  let B : Set (S.g.W →L[ℝ] S.g.Y) :=
    Metric.ball (S.g.toTrivialization.pull S.D ⟨S.sq.includeData, S.hsq_Uq⟩) ε
  have hB : IsOpen B := Metric.isOpen_ball
  have hpre_sub : IsOpen ((fun x : S.Uq => S.g.toTrivialization.pull S.D x) ⁻¹' B) :=
    hB.preimage S.hcont
  rw [isOpen_induced_iff] at hpre_sub
  obtain ⟨W, hW_open, hW_eq⟩ := hpre_sub
  let U' : Set (FloerParameterFiber T q q k δ) := S.Uq ∩ W
  have hU'_open : IsOpen U' := S.hUq.inter hW_open
  have hsq_U' : S.sq.includeData ∈ U' := by
    refine ⟨S.hsq_Uq, ?_⟩
    have hmem : (⟨S.sq.includeData, S.hsq_Uq⟩ : S.Uq) ∈
        (fun x : S.Uq => S.g.toTrivialization.pull S.D x) ⁻¹' B :=
      Metric.mem_ball_self hε
    rw [← hW_eq] at hmem
    exact hmem
  let V : Set (FloerStage T q q k δ 0) := FloerStage.includeData ⁻¹' U'
  have hV_open : IsOpen V := hU'_open.preimage FloerStage.continuous_includeData
  refine ⟨V, hV_open.mem_nhds hsq_U', fun a ha => ?_⟩
  refine ⟨ha.1, ?_⟩
  have hmem : (⟨a.includeData, ha.1⟩ : S.Uq) ∈ Subtype.val ⁻¹' W := ha.2
  rw [hW_eq] at hmem
  simpa only [B, Metric.mem_ball, dist_eq_norm] using hmem

end ConstOrbit

/-! ### 2. Smooth neck bump function -/

section NeckBump

/-- Smooth bump function equal to `1` on `|s| ≤ 3 / 2` and `0` on `|s| ≥ 2`. -/
def neckBump (s : ℝ) : ℝ :=
  (1 - stepCutoff (3 / 2) 2 s) * (1 - stepCutoff (3 / 2) 2 (-s))

theorem neckBump_contDiff : ContDiff ℝ ∞ neckBump :=
  (contDiff_const.sub (stepCutoff_contDiff _ _)).mul
    (contDiff_const.sub ((stepCutoff_contDiff _ _).comp contDiff_neg))

theorem neckBump_eq_one {s : ℝ} (hs : |s| ≤ 3 / 2) : neckBump s = 1 := by
  unfold neckBump
  have h1 := (abs_le.1 hs).2
  have h2 : -s ≤ 3 / 2 := by linarith [(abs_le.1 hs).1]
  rw [stepCutoff_eq_zero (by norm_num) h1, stepCutoff_eq_zero (by norm_num) h2]
  norm_num

theorem neckBump_eq_zero {s : ℝ} (hs : 2 ≤ |s|) : neckBump s = 0 := by
  unfold neckBump
  rcases le_abs.1 hs with h1 | h2
  · rw [stepCutoff_eq_one (by norm_num) h1]; ring
  · rw [stepCutoff_eq_one (by norm_num) h2]; ring

theorem neckBump_mem_Icc (s : ℝ) : 0 ≤ neckBump s ∧ neckBump s ≤ 1 := by
  unfold neckBump stepCutoff
  have h10 : 0 ≤ Real.smoothTransition ((s - 3 / 2) / (2 - 3 / 2)) :=
    Real.smoothTransition.nonneg _
  have h11 : Real.smoothTransition ((s - 3 / 2) / (2 - 3 / 2)) ≤ 1 :=
    Real.smoothTransition.le_one _
  have h20 : 0 ≤ Real.smoothTransition ((-s - 3 / 2) / (2 - 3 / 2)) :=
    Real.smoothTransition.nonneg _
  have h21 : Real.smoothTransition ((-s - 3 / 2) / (2 - 3 / 2)) ≤ 1 :=
    Real.smoothTransition.le_one _
  exact ⟨mul_nonneg (by linarith) (by linarith), by nlinarith⟩

end NeckBump

end ImplicitAtlas.Impl.Full.XP.Completion.FredholmAnalysis.HoferGluing.ChoiceIndep.Tube.Ctrl.Anal

end
