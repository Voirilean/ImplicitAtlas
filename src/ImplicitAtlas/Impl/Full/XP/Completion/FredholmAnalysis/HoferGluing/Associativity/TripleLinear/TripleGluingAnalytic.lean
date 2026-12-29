import ImplicitAtlas.Specs.Full.EL.FloerGluingAssocSplit
import ImplicitAtlas.Impl.Full.XP.Completion.FredholmAnalysis.HoferGluing.Preglue.Inner
import ImplicitAtlas.Impl.Full.XP.Completion.FredholmAnalysis.HoferGluing.Associativity.TripleLinear.OrthoProjCont
import ImplicitAtlas.Impl.Full.XP.Completion.FredholmAnalysis.HoferGluing.Associativity.TripleLinear.TailEst
import ImplicitAtlas.Impl.Full.XP.Completion.FredholmAnalysis.HoferGluing.Associativity.TripleLinear.AdaptedNorm
import ImplicitAtlas.Impl.Full.XP.Completion.FredholmAnalysis.HoferGluing.Associativity.TripleLinear.ShiftComm
import ImplicitAtlas.Impl.Full.XP.Completion.FredholmAnalysis.HoferGluing.Associativity.TripleLinear.PieceOps
import ImplicitAtlas.Impl.Full.XP.Completion.FredholmAnalysis.HoferGluing.Associativity.TripleLinear.TripleOps

/-!
# Neumann-series surjectivity and uniform `1 / 4` kernel approximation for triple gluing

Given `D : SmoothTripleData T p q r s k δ`, constructs a threshold `M₂ ≥ D.R₀ + 4` depending ONLY
on `D` such that for every `TripleGluingFamily D L₁ L₂ L'₂ L'₁ gL gR` with
`M₂ ≤ L₁`, `M₂ + L₁ ≤ L₂`, `M₂ ≤ L'₂`, `M₂ + L'₂ ≤ L'₁`:
1. Every stabilized glued operator `stabilizedValue (F.path τ).val (F.M τ).toLinearMap` is
   surjective (by Neumann series inversion of `id + E_Z` on the closed subspace
   `V = ker (id - P_Z) ⊆ Z` whenever `‖E_Z‖ ≤ 1 / 2`).
2. For every `τ : Interval` and `x : D.K`, there exists
   `z : stabilizedKernel (F.path τ).val (F.M τ).toLinearMap` with
   `gluedL2Norm (F.inner τ) (F.G τ x - z.val) ≤ (1 / 4 : ℝ) * tripleL2Norm D x`
   (by bounding `‖CutY (Ψ τ ((D_τ ⊕ M_τ)(F.G τ x)))‖` on an orthonormal basis of `D.K` via
   same-piece tail truncation decay `TailEst.tendsto_floerTailJetPow_toReal_atTop`).
-/

noncomputable section

set_option maxHeartbeats 2000000
set_option synthInstance.maxHeartbeats 200000

section PureNeumannHelper

open MeasureTheory Filter Topology Set Metric

/-- Pure Banach-space Neumann series inversion of `id + EZ` on the fixed subspace `ker (id - PZ)`. -/
private theorem tripleLinear_neumann_inv_on_subspace {Z : Type*} [NormedAddCommGroup Z]
    [NormedSpace ℝ Z] [CompleteSpace Z] (PZ EZ : Z →L[ℝ] Z) (hEZ : ‖EZ‖ ≤ 1 / 2)
    (hEZ_range : ∀ u : Z, PZ (EZ u) = EZ u) (v₀ : Z) (hv₀ : PZ v₀ = v₀) :
    ∃ u : Z, PZ u = u ∧ u + EZ u = v₀ ∧ ‖u‖ ≤ 2 * ‖v₀‖ := by
  let iterEZ : ℕ → (Z →L[ℝ] Z) := Nat.rec (ContinuousLinearMap.id ℝ Z)
    (fun _ prev => (-EZ).comp prev)
  have hiter_norm : ∀ n : ℕ, ‖iterEZ n‖ ≤ (1 / 2 : ℝ) ^ n := by
    intro n
    induction n with
    | zero =>
      simp only [iterEZ, pow_zero]
      exact ContinuousLinearMap.norm_id_le
    | succ n ih =>
      calc ‖iterEZ (n + 1)‖ = ‖(-EZ).comp (iterEZ n)‖ := rfl
        _ ≤ ‖-EZ‖ * ‖iterEZ n‖ := ContinuousLinearMap.opNorm_comp_le _ _
        _ = ‖EZ‖ * ‖iterEZ n‖ := by rw [norm_neg]
        _ ≤ (1 / 2 : ℝ) * (1 / 2 : ℝ) ^ n :=
            mul_le_mul hEZ ih (ContinuousLinearMap.opNorm_nonneg _) (by norm_num)
        _ = (1 / 2 : ℝ) ^ (n + 1) := by rw [pow_succ']
  have hterm_le : ∀ n : ℕ, ‖iterEZ n v₀‖ ≤ (1 / 2 : ℝ) ^ n * ‖v₀‖ := fun n =>
    (iterEZ n).le_opNorm v₀ |>.trans (mul_le_mul_of_nonneg_right (hiter_norm n) (norm_nonneg v₀))
  have hsum_geom : Summable (fun n : ℕ => (1 / 2 : ℝ) ^ n * ‖v₀‖) :=
    (summable_geometric_two).mul_right ‖v₀‖
  have hsum_v : Summable (fun n : ℕ => iterEZ n v₀) :=
    Summable.of_norm_bounded (fun n => (1 / 2 : ℝ) ^ n * ‖v₀‖) hsum_geom hterm_le
  let u : Z := ∑' n : ℕ, iterEZ n v₀
  have hs_tendsto : Tendsto (fun N : ℕ => ∑ i ∈ Finset.range N, iterEZ i v₀) atTop (𝓝 u) :=
    hsum_v.hasSum.tendsto_sum_nat
  have hgeom_part : ∀ N : ℕ, ∑ i ∈ Finset.range N, (1 / 2 : ℝ) ^ i = 2 - 2 * (1 / 2 : ℝ) ^ N := by
    intro N
    induction N with
    | zero => simp
    | succ N ih => rw [Finset.sum_range_succ, ih, pow_succ]; ring
  have hpart_norm : ∀ N : ℕ, ‖∑ i ∈ Finset.range N, iterEZ i v₀‖ ≤ 2 * ‖v₀‖ := fun N => by
    calc ‖∑ i ∈ Finset.range N, iterEZ i v₀‖
        ≤ ∑ i ∈ Finset.range N, ‖iterEZ i v₀‖ := norm_sum_le _ _
      _ ≤ ∑ i ∈ Finset.range N, (1 / 2 : ℝ) ^ i * ‖v₀‖ :=
          Finset.sum_le_sum fun i _ => hterm_le i
      _ = (∑ i ∈ Finset.range N, (1 / 2 : ℝ) ^ i) * ‖v₀‖ := (Finset.sum_mul _ _ _).symm
      _ ≤ 2 * ‖v₀‖ := mul_le_mul_of_nonneg_right (by
          rw [hgeom_part N]
          linarith [pow_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2) N]) (norm_nonneg v₀)
  have hu_norm : ‖u‖ ≤ 2 * ‖v₀‖ :=
    le_of_tendsto hs_tendsto.norm (Eventually.of_forall hpart_norm)
  have htel : ∀ N : ℕ, (∑ i ∈ Finset.range N, iterEZ i v₀) +
      EZ (∑ i ∈ Finset.range N, iterEZ i v₀) = v₀ - iterEZ N v₀ := by
    intro N
    induction N with
    | zero =>
      change (0 : Z) + EZ 0 = v₀ - ContinuousLinearMap.id ℝ Z v₀
      simp only [map_zero, add_zero, ContinuousLinearMap.id_apply, sub_self]
    | succ N ih =>
      rw [Finset.sum_range_succ, map_add]
      have hstep : EZ (iterEZ N v₀) = -(iterEZ (N + 1) v₀) := by
        change EZ (iterEZ N v₀) = -((-EZ) (iterEZ N v₀))
        simp only [ContinuousLinearMap.neg_apply, neg_neg]
      calc (∑ i ∈ Finset.range N, iterEZ i v₀) + iterEZ N v₀ +
            (EZ (∑ i ∈ Finset.range N, iterEZ i v₀) + EZ (iterEZ N v₀))
          = ((∑ i ∈ Finset.range N, iterEZ i v₀) +
              EZ (∑ i ∈ Finset.range N, iterEZ i v₀)) +
            iterEZ N v₀ + -(iterEZ (N + 1) v₀) := by rw [hstep]; abel
        _ = (v₀ - iterEZ N v₀) + iterEZ N v₀ + -(iterEZ (N + 1) v₀) := by rw [ih]
        _ = v₀ - iterEZ (N + 1) v₀ := by abel
  have hterm_zero : Tendsto (fun N : ℕ => iterEZ N v₀) atTop (𝓝 0) :=
    tendsto_zero_iff_norm_tendsto_zero.mpr (squeeze_zero (fun _ => norm_nonneg _) hterm_le
      (by simpa only [zero_mul] using
        (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num : (0 : ℝ) ≤ 1 / 2)
          (by norm_num : (1 / 2 : ℝ) < 1)).mul_const ‖v₀‖))
  have hEZu : u + EZ u = v₀ :=
    tendsto_nhds_unique
      ((hs_tendsto.add ((EZ.continuous.tendsto u).comp hs_tendsto)).congr htel)
      (by simpa only [sub_zero] using tendsto_const_nhds.sub hterm_zero)
  have hPZ_iter : ∀ n : ℕ, PZ (iterEZ n v₀) = iterEZ n v₀ := by
    intro n
    induction n with
    | zero => exact hv₀
    | succ n _ =>
      change PZ ((-EZ) (iterEZ n v₀)) = (-EZ) (iterEZ n v₀)
      simp only [ContinuousLinearMap.neg_apply, map_neg, hEZ_range]
  have hPZs : ∀ N : ℕ, PZ (∑ i ∈ Finset.range N, iterEZ i v₀) =
      ∑ i ∈ Finset.range N, iterEZ i v₀ := fun N => by
    rw [map_sum]
    exact Finset.sum_congr rfl fun i _ => hPZ_iter i
  have hPZu : PZ u = u :=
    tendsto_nhds_unique (((PZ.continuous.tendsto u).comp hs_tendsto).congr hPZs) hs_tendsto
  exact ⟨u, hPZu, hEZu, hu_norm⟩

/-- Product-space specialization of `tripleLinear_neumann_inv_on_subspace` synthesizing
`CompleteSpace (Z₁ × (Z₂ × Z₃))` outside the `TripleLinear` namespace. -/
private theorem tripleLinear_neumann_inv_prod {Z₁ Z₂ Z₃ : Type*}
    [NormedAddCommGroup Z₁] [NormedSpace ℝ Z₁] [CompleteSpace Z₁]
    [NormedAddCommGroup Z₂] [NormedSpace ℝ Z₂] [CompleteSpace Z₂]
    [NormedAddCommGroup Z₃] [NormedSpace ℝ Z₃] [CompleteSpace Z₃]
    (PZ EZ : (Z₁ × (Z₂ × Z₃)) →L[ℝ] (Z₁ × (Z₂ × Z₃))) (hEZ : ‖EZ‖ ≤ 1 / 2)
    (hEZ_range : ∀ u, PZ (EZ u) = EZ u) (v₀ : Z₁ × (Z₂ × Z₃)) (hv₀ : PZ v₀ = v₀) :
    ∃ u : Z₁ × (Z₂ × Z₃), PZ u = u ∧ u + EZ u = v₀ ∧ ‖u‖ ≤ 2 * ‖v₀‖ :=
  tripleLinear_neumann_inv_on_subspace PZ EZ hEZ hEZ_range v₀ hv₀

end PureNeumannHelper

namespace ImplicitAtlas.Impl.Full.XP.Completion.FredholmAnalysis.HoferGluing.Associativity.TripleLinear

open MeasureTheory Filter Topology Set Metric
open ImplicitAtlas.Full.EL
open ImplicitAtlas.Full.EL.FamilyDet
open ImplicitAtlas.Full.EL.FloerGluingAssoc
open ImplicitAtlas.Full.AN (FloerTime)
open ImplicitAtlas.Impl.Full.XP.Completion.FredholmAnalysis
open ImplicitAtlas.Impl.Full.XP.Completion.FredholmAnalysis.FloerModels
open ImplicitAtlas.Impl.Full.XP.Completion.FredholmAnalysis.HoferGluing.Preglue
open ImplicitAtlas.Impl.Full.XP.Completion.FredholmAnalysis.FloerThickening.Bridge (weak_unique)
open ImplicitAtlas.Impl.Full.XP.TerminalAnalysis.RecoveredFredholm.FloerConnectionSection.Connection
  (fromCoords_toCoords)
open ImplicitAtlas.Impl.Full.XP.TerminalAnalysis.RecoveredFredholm.FloerConnectionSection.Model
open ImplicitAtlas.Impl.Full.XP.TerminalAnalysis.RecoveredFredholm.FloerEndMap
open scoped unitInterval Manifold ContDiff ENNReal

section NeumannInversion

variable {T : FloerTarget} {p q r s : FloerEnd T} {k : ℕ} {δ : ℝ}
  {D : SmoothTripleData T p q r s k δ} {L₁ L₂ L'₂ L'₁ : ℝ}
  {gL : LeftIteratedGluing D L₁ L₂} {gR : RightIteratedGluing D L'₂ L'₁}

/-- Neumann-series right inverse on the fixed closed subspace `V = ker (id - PZ) ⊆ A.Z`:
whenever `‖ops.EZ‖ ≤ 1 / 2`, every `y : F.family.Ys τ` has an exact preimage `w : Aux D.n × F.W`
with `gluedL2Norm (F.inner τ) w ≤ 2 * A.C_D * ‖ops.CutY y‖`. -/
theorem tripleOps_surj_and_sol
    (A : TripleAdapted D) (F : TripleGluingFamily D L₁ L₂ L'₂ L'₁ gL gR) (τ : Interval)
    (ops : TripleLinearOps A F τ) (hEZ : ‖ops.EZ‖ ≤ 1 / 2)
    (y : F.family.Ys τ) :
    ∃ w : Aux D.n × F.W,
      F.family.Ψ τ (stabilizedValue (F.path τ).val (F.M τ).toLinearMap w) = y ∧
      gluedL2Norm (F.inner τ) w ≤ 2 * A.C_D * ‖ops.CutY y‖ := by
  haveI : CompleteSpace A.P₁.Y := A.P₁.completeY
  haveI : CompleteSpace A.P₂.Y := A.P₂.completeY
  haveI : CompleteSpace A.P₃.Y := A.P₃.completeY
  obtain ⟨u, hPZu, hu_eq, hu_norm⟩ :=
    tripleLinear_neumann_inv_prod ops.PZ ops.EZ hEZ ops.EZ_range
      (ops.CutY y) (by rw [ops.PZ_eq, ops.glue_cut])
  refine ⟨ops.T0 u, ?_, ?_⟩
  · have hcut := ops.cut_apply_T0 u
    rw [hPZu, hu_eq] at hcut
    have hgl := congrArg ops.GlueY hcut
    rwa [ops.glue_cut, ops.glue_cut] at hgl
  · calc gluedL2Norm (F.inner τ) (ops.T0 u)
        ≤ A.C_D * ‖u‖ := ops.T0_l2_le u
      _ ≤ A.C_D * (2 * ‖ops.CutY y‖) := mul_le_mul_of_nonneg_left hu_norm A.C_D_nonneg
      _ = 2 * A.C_D * ‖ops.CutY y‖ := by ring

/-- Surjectivity of `stabilizedValue (F.path τ).val (F.M τ).toLinearMap` from `‖ops.EZ‖ ≤ 1 / 2`. -/
theorem tripleOps_surjective
    (A : TripleAdapted D) (F : TripleGluingFamily D L₁ L₂ L'₂ L'₁ gL gR) (τ : Interval)
    (ops : TripleLinearOps A F τ) (hEZ : ‖ops.EZ‖ ≤ 1 / 2) :
    Function.Surjective (stabilizedValue (F.path τ).val (F.M τ).toLinearMap) := by
  intro y₀
  obtain ⟨w, hw, _⟩ := tripleOps_surj_and_sol A F τ ops hEZ (F.family.Ψ τ y₀)
  exact ⟨w, (F.family.Ψ τ).injective hw⟩

end NeumannInversion

section WeakEqAndNormHelpers

variable {T : FloerTarget}

private theorem principalValue_add_lin {X : FloerCylinderInput} (C : FloerConnectionData X)
    (base : X.target.M) (ts : ℝ × ℝ) (v₁ v₂ : X.target.E)
    (U V₁ V₂ : (ℝ × ℝ) →L[ℝ] X.target.E) (w : ℝ × ℝ) :
    floerPrincipalValue C .trajectory base ts (v₁ + v₂) U (V₁ + V₂) w =
      floerPrincipalValue C .trajectory base ts v₁ U V₁ w +
      floerPrincipalValue C .trajectory base ts v₂ U V₂ w := by
  unfold floerPrincipalValue cylinderProject floerPrincipalTensor
  simp only [ContinuousLinearMap.add_apply, ContinuousLinearMap.sub_apply,
    ContinuousLinearMap.comp_apply, ContinuousLinearMap.smul_apply,
    ContinuousLinearMap.smulRight_apply, ContinuousLinearMap.flip_apply,
    map_add, _root_.map_smul, smul_add]
  abel

/-- Additivity of `FloerWeakEquation` in `(ξ, η)`. -/
private theorem floerWeakEquation_add {X : FloerCylinderInput} (C : FloerConnectionData X)
    {ξ₁ ξ₂ : FloerAlong X} {η₁ η₂ : FloerForms X}
    (h1 : FloerWeakEquation C .trajectory ξ₁ η₁)
    (h2 : FloerWeakEquation C .trajectory ξ₂ η₂) :
    FloerWeakEquation C .trajectory (fun y => ξ₁ y + ξ₂ y) (fun y => η₁ y + η₂ y) := by
  intro P
  obtain ⟨⟨U₁, V₁, hjet₁⟩, hform₁⟩ := h1 P
  obtain ⟨⟨U₂, V₂, hjet₂⟩, hform₂⟩ := h2 P
  have hU_eq : ∀ d : Fin 2, ∀ᵐ y ∂volume.restrict P.region, U₁ d y = U₂ d y := by
    intro d
    have hcomp : ∀ i : Fin P.dim, ∀ᵐ y ∂volume.restrict P.region,
        P.frame (U₁ d y) i = P.frame (U₂ d y) i := fun i =>
      weak_unique P.isOpen_region (hjet₁.1 d i) (hjet₂.1 d i)
    filter_upwards [ae_all_iff.mpr hcomp] with y hy
    exact P.frame.injective (funext hy)
  have hjet12 : P.IsFirstJet (fun y => ξ₁ y + ξ₂ y) U₁ (fun d y => V₁ d y + V₂ d y) := by
    refine ⟨hjet₁.1, fun d i => ?_⟩
    have hadd := Seminorm.weakDeriv_add P.isOpen_region (hjet₁.2 d i) (hjet₂.2 d i)
    refine weakDeriv_congr_both' P.isOpen_region ?_ ?_ hadd
    · filter_upwards with y
      simp only [FloerPatch.vCoord, map_add, Pi.add_apply]
    · filter_upwards with y
      simp only [map_add, Pi.add_apply]
  refine ⟨⟨U₁, fun d y => V₁ d y + V₂ d y, hjet12⟩, ?_⟩
  intro U V hUV
  have hU1 : ∀ d : Fin 2, ∀ᵐ y ∂volume.restrict P.region, U d y = U₁ d y := fun d => by
    have hcomp : ∀ i : Fin P.dim, ∀ᵐ y ∂volume.restrict P.region,
        P.frame (U d y) i = P.frame (U₁ d y) i := fun i =>
      weak_unique P.isOpen_region (hUV.1 d i) (hjet₁.1 d i)
    filter_upwards [ae_all_iff.mpr hcomp] with y hy
    exact P.frame.injective (funext hy)
  have hV12 : ∀ d : Fin 2, ∀ᵐ y ∂volume.restrict P.region, V d y = V₁ d y + V₂ d y := fun d => by
    have hcomp : ∀ i : Fin P.dim, ∀ᵐ y ∂volume.restrict P.region,
        P.frame (V d y) i = P.frame (V₁ d y + V₂ d y) i := fun i =>
      weak_unique P.isOpen_region (hUV.2 d i) (hjet12.2 d i)
    filter_upwards [ae_all_iff.mpr hcomp] with y hy
    exact P.frame.injective (funext hy)
  filter_upwards [hform₁ U₁ V₁ hjet₁, hform₂ U₂ V₂ hjet₂,
    hU_eq 0, hU_eq 1, hU1 0, hU1 1, hV12 0, hV12 1] with y hf1 hf2 hUe0 hUe1 hU10 hU11 hV0 hV1
  intro v
  have hU_at : FloerColumns.atPoint (F := X) U y = FloerColumns.atPoint (F := X) U₁ y := by
    refine ContinuousLinearMap.ext fun w => ?_
    simp only [FloerColumns.atPoint, ContinuousLinearMap.add_apply,
      ContinuousLinearMap.smulRight_apply, hU10, hU11]
  have hU2_at : FloerColumns.atPoint (F := X) U₂ y = FloerColumns.atPoint (F := X) U₁ y := by
    refine ContinuousLinearMap.ext fun w => ?_
    simp only [FloerColumns.atPoint, ContinuousLinearMap.add_apply,
      ContinuousLinearMap.smulRight_apply, hUe0, hUe1]
  have hV_at : FloerColumns.atPoint (F := X) V y =
      FloerColumns.atPoint (F := X) V₁ y + FloerColumns.atPoint (F := X) V₂ y := by
    refine ContinuousLinearMap.ext fun w => ?_
    simp only [FloerColumns.atPoint, ContinuousLinearMap.add_apply,
      ContinuousLinearMap.smulRight_apply, hV0, hV1, smul_add]; abel
  have hvc : P.vCoord (fun y => ξ₁ y + ξ₂ y) y = P.vCoord ξ₁ y + P.vCoord ξ₂ y := by
    simp only [FloerPatch.vCoord, map_add]
  rw [hvc, hU_at, hV_at, principalValue_add_lin, ← hf1 v, ← hU2_at, ← hf2 v]
  simp only [ContinuousLinearMap.add_apply, map_add]

/-- A.e. uniqueness of the right-hand side `η` in `FloerWeakEquation C .trajectory ξ η`. -/
private theorem floerWeakEquation_unique_ae {X : FloerCylinderInput} (C : FloerConnectionData X)
    {dimE : ℕ} (frE : X.target.E ≃L[ℝ] (Fin dimE → ℝ))
    {ξ₁ ξ₂ : FloerAlong X} {η₁ η₂ : FloerForms X}
    (hξ : AEEqOnPlane ξ₁ ξ₂)
    (h1 : FloerWeakEquation C .trajectory ξ₁ η₁)
    (h2 : FloerWeakEquation C .trajectory ξ₂ η₂) :
    AEEqOnPlane η₁ η₂ := by
  letI := X.target.σ.manifold
  letI := X.target.σ.finite
  have hloc : ∀ y₀ : PlaneCoord, ∃ r : ℝ, 0 < r ∧
      ∀ᵐ y ∂volume.restrict (ball y₀ r), η₁ y = η₂ y := by
    intro y₀
    let base : X.target.M := X.liftMap y₀
    have hopen : IsOpen (X.liftMap ⁻¹' (extChartAt X.target.I base).source) :=
      (isOpen_extChartAt_source base).preimage (Tube.outward_cont X.map true)
    have hmem : y₀ ∈ X.liftMap ⁻¹' (extChartAt X.target.I base).source := mem_extChartAt_source base
    obtain ⟨r₁, hr₁, hball⟩ := Metric.isOpen_iff.mp hopen y₀ hmem
    let r : ℝ := r₁ / 2
    have hr : 0 < r := by positivity
    let P : FloerPatch X :=
      { base := base
        dim := dimE
        frame := frE
        region := ball y₀ r
        isOpen_region := isOpen_ball
        isCompact_closure :=
          (isCompact_closedBall y₀ r).of_isClosed_subset isClosed_closure closure_ball_subset_closedBall
        inPatch := fun y hy => by
          have hcl : y ∈ closedBall y₀ r := closure_ball_subset_closedBall hy
          exact hball (mem_ball.mpr (lt_of_le_of_lt (mem_closedBall.mp hcl) (by dsimp only [r]; linarith))) }
    obtain ⟨⟨U₁, V₁, hjet₁⟩, hform₁⟩ := h1 P
    obtain ⟨⟨U₂, V₂, hjet₂⟩, hform₂⟩ := h2 P
    have hU_eq : ∀ d : Fin 2, ∀ᵐ y ∂volume.restrict P.region, U₁ d y = U₂ d y := fun d => by
      have hcomp : ∀ i : Fin P.dim, ∀ᵐ y ∂volume.restrict P.region,
          P.frame (U₁ d y) i = P.frame (U₂ d y) i := fun i =>
        weak_unique P.isOpen_region (hjet₁.1 d i) (hjet₂.1 d i)
      filter_upwards [ae_all_iff.mpr hcomp] with y hy
      exact P.frame.injective (funext hy)
    have hξ_P : ∀ᵐ y ∂volume.restrict P.region, ξ₁ y = ξ₂ y :=
      ae_mono Measure.restrict_le_self hξ
    have hV_eq : ∀ d : Fin 2, ∀ᵐ y ∂volume.restrict P.region, V₁ d y = V₂ d y := fun d => by
      have hcomp : ∀ i : Fin P.dim, ∀ᵐ y ∂volume.restrict P.region,
          P.frame (V₁ d y) i = P.frame (V₂ d y) i := fun i => by
        have h2' : chartWeakDeriv P.region (planeDir d) (fun y => P.frame (P.vCoord ξ₁ y) i)
            (fun y => P.frame (V₂ d y) i) :=
          weakDeriv_congr_both' P.isOpen_region
            (hξ_P.mono fun y hy => by simp only [FloerPatch.vCoord, hy])
            EventuallyEq.rfl (hjet₂.2 d i)
        exact weak_unique P.isOpen_region (hjet₁.2 d i) h2'
      filter_upwards [ae_all_iff.mpr hcomp] with y hy
      exact P.frame.injective (funext hy)
    refine ⟨r, hr, ?_⟩
    filter_upwards [hform₁ U₁ V₁ hjet₁, hform₂ U₂ V₂ hjet₂, hξ_P,
      hU_eq 0, hU_eq 1, hV_eq 0, hV_eq 1, ae_restrict_mem isOpen_ball.measurableSet] with
      y hf1 hf2 hξy hU0 hU1 hV0 hV1 hyB
    refine ContinuousLinearMap.ext fun v => ?_
    have hU_at : FloerColumns.atPoint (F := X) U₁ y = FloerColumns.atPoint (F := X) U₂ y := by
      refine ContinuousLinearMap.ext fun w => ?_
      simp only [FloerColumns.atPoint, ContinuousLinearMap.add_apply,
        ContinuousLinearMap.smulRight_apply, hU0, hU1]
    have hV_at : FloerColumns.atPoint (F := X) V₁ y = FloerColumns.atPoint (F := X) V₂ y := by
      refine ContinuousLinearMap.ext fun w => ?_
      simp only [FloerColumns.atPoint, ContinuousLinearMap.add_apply,
        ContinuousLinearMap.smulRight_apply, hV0, hV1]
    have hvc : P.vCoord ξ₁ y = P.vCoord ξ₂ y := by simp only [FloerPatch.vCoord, hξy]
    have htc : X.toCoords P.base (X.liftMap y) (η₁ y v) =
        X.toCoords P.base (X.liftMap y) (η₂ y v) := by
      rw [hf1 v, hf2 v, hvc, hU_at, hV_at]
    have hsrc : X.liftMap y ∈ (chartAt X.target.B P.base).source := by
      simpa only [FloerCylinderInput.localChart, extChartAt_source] using P.inPatch (subset_closure hyB)
    calc η₁ y v
        = X.fromCoords P.base (X.localMap P.base (floerTS y))
            (X.toCoords P.base (X.liftMap y) (η₁ y v)) :=
          (fromCoords_toCoords X P.base hsrc (η₁ y v)).symm
      _ = X.fromCoords P.base (X.localMap P.base (floerTS y))
            (X.toCoords P.base (X.liftMap y) (η₂ y v)) :=
          congrArg (X.fromCoords P.base (X.localMap P.base (floerTS y))) htc
      _ = η₂ y v := fromCoords_toCoords X P.base hsrc (η₂ y v)
  choose rad hrad hball_ae using hloc
  have hcov : (Set.univ : Set PlaneCoord) ⊆ ⋃ y₀ : PlaneCoord, ball y₀ (rad y₀) := fun y _ =>
    Set.mem_iUnion.mpr ⟨y, mem_ball_self (hrad y)⟩
  haveI : SecondCountableTopology PlaneCoord :=
    (EuclideanSpace.equiv (Fin 2) ℝ).toHomeomorph.isInducing.secondCountableTopology
  obtain ⟨s, hs_cnt, hscov⟩ :=
    TopologicalSpace.isOpen_iUnion_countable (fun y₀ => ball y₀ (rad y₀)) (fun _ => isOpen_ball)
  have h1 : ∀ y₀ ∈ s, ∀ᵐ y : PlaneCoord, y ∈ ball y₀ (rad y₀) → η₁ y = η₂ y :=
    fun y₀ _ => (ae_restrict_iff' isOpen_ball.measurableSet).mp (hball_ae y₀)
  filter_upwards [(ae_ball_iff hs_cnt).mpr h1] with y hy
  have hyU : y ∈ ⋃ y₀ ∈ s, ball y₀ (rad y₀) := (hcov.trans hscov.symm.subset) (Set.mem_univ y)
  obtain ⟨y₀, hy₀s, hyb⟩ := Set.mem_iUnion₂.mp hyU
  exact hy y₀ hy₀s hyb

/-- `floerTailNorm` depends only on the a.e. equivalence class of `f` on `endStrip N`. -/
private theorem floerTailNorm_congr_ae {n m : ℕ} {δ N : ℝ} {f g : PlaneCoord → Fin n → ℝ}
    (hfg : f =ᵐ[volume.restrict (endStrip N)] g) :
    floerTailNorm m δ N f = floerTailNorm m δ N g := by
  have hiff : ∀ G, FloerTailJet m N f G ↔ FloerTailJet m N g G := fun G => by
    constructor <;> intro h i ab hab
    · refine ⟨?_, (h i ab hab).2.1, (h i ab hab).2.2⟩
      exact chartWeakDerivWord_congr_left' (Seminorm.isOpen_endStrip' N) _
        (hfg.mono fun y hy => congrFun hy i) (h i ab hab).1
    · refine ⟨?_, (h i ab hab).2.1, (h i ab hab).2.2⟩
      exact chartWeakDerivWord_congr_left' (Seminorm.isOpen_endStrip' N) _
        (hfg.mono fun y hy => (congrFun hy i).symm) (h i ab hab).1
  unfold floerTailNorm
  simp_rw [hiff]
where
  chartWeakDerivWord_congr_left' {U : Set PlaneCoord} (hU : IsOpen U) :
      ∀ (w : List PlaneCoord) {f₁ f₂ g : PlaneCoord → ℝ},
        f₁ =ᵐ[volume.restrict U] f₂ →
        chartWeakDerivWord U w f₁ g → chartWeakDerivWord U w f₂ g
    | [], _, _, _, hEq, h => hEq.symm.trans h
    | _ :: w, _, _, _, hEq, ⟨h', hh', hd⟩ =>
        ⟨h', chartWeakDerivWord_congr_left' hU w hEq hh', hd⟩

/-- `chartSobolevNormVec` depends only on the a.e. equivalence class of `f` on `U`. -/
private theorem chartSobolevNormVec_congr_ae {ι : Type*} [Fintype ι] {U : Set PlaneCoord}
    (_hU : IsOpen U) (m : ℕ) {f g : PlaneCoord → ι → ℝ}
    (hfg : f =ᵐ[volume.restrict U] g) :
    chartSobolevNormVec U m 2 f = chartSobolevNormVec U m 2 g := by
  have hword : ∀ (w : List PlaneCoord) {f₁ f₂ h : PlaneCoord → ℝ},
      f₁ =ᵐ[volume.restrict U] f₂ →
      chartWeakDerivWord U w f₁ h → chartWeakDerivWord U w f₂ h := by
    intro w
    induction w with
    | nil => intro _ _ _ hEq h; exact hEq.symm.trans h
    | cons _ w ih => intro _ _ _ hEq ⟨h', hh', hd⟩; exact ⟨h', ih hEq hh', hd⟩
  unfold chartSobolevNormVec chartSobolevNorm chartSobolevENorm chartSobolevNormPow
  refine Finset.sum_congr rfl fun i _ => ?_
  have hae : (fun x => f x i) =ᵐ[volume.restrict U] fun x => g x i :=
    hfg.mono fun y hy => congrFun hy i
  have hiff : ∀ G, HasChartWeakJet U m 2 (fun x => f x i) G ↔
      HasChartWeakJet U m 2 (fun x => g x i) G := fun G =>
    ⟨fun h ab hab => ⟨hword _ hae (h ab hab).1, (h ab hab).2⟩,
     fun h ab hab => ⟨hword _ hae.symm (h ab hab).1, (h ab hab).2⟩⟩
  simp_rw [hiff]

/-- `targetNorm` is invariant under `AEEqOnPlane`. -/
private theorem targetNorm_congr_ae {X : FloerCylinderInput} (c : FloerNormChoice X)
    {η₁ η₂ : FloerForms X} (hae : AEEqOnPlane η₁ η₂) :
    c.targetNorm η₁ = c.targetNorm η₂ := by
  unfold FloerNormChoice.targetNorm FloerNormChoice.alongNorm
  refine Finset.sum_congr rfl fun d _ => ?_
  congr 1
  · refine Finset.sum_congr rfl fun j _ => ?_
    refine chartSobolevNormVec_congr_ae (c.patch j).isOpen_region (X.k - 1) ?_
    filter_upwards [ae_mono Measure.restrict_le_self hae] with y hy
    simp only [FloerPatch.expr, FloerPatch.vCoord, hy]
  · refine Finset.sum_congr rfl fun b _ => ?_
    refine floerTailNorm_congr_ae ?_
    have hmp : MeasurePreserving (reflectAt b) volume volume := by
      cases b with
      | true =>
        have heq : reflectAt true = id := funext fun y => by simp [reflectAt]
        rw [heq]; exact MeasurePreserving.id volume
      | false =>
        have heq : reflectAt false = refShift 0 := by
          funext y; ext j; fin_cases j <;> simp [reflectAt, refShift, planeDir]; ring
        rw [heq]; exact refShift_measurePreserving 0
    have hsh := hmp.quasiMeasurePreserving.ae hae
    filter_upwards [ae_mono Measure.restrict_le_self hsh] with y hy
    simp only [FloerCylinderInput.tubeExpr, hy]

/-- Monotonicity of `floerTailJetPow` in the lower cutoff `u`. -/
private theorem floerTailJetPow_antitone {n m : ℕ} {δ u₁ u₂ : ℝ} (h : u₁ ≤ u₂)
    (G : Fin n → ℕ × ℕ → PlaneCoord → ℝ) :
    floerTailJetPow m δ u₂ G ≤ floerTailJetPow m δ u₁ G := by
  unfold floerTailJetPow
  exact Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun ab _ =>
    lintegral_mono_set fun y hy => ⟨hy.1, hy.2.1, le_trans h hy.2.2⟩

end WeakEqAndNormHelpers

section SamePieceCommBound

variable {T : FloerTarget}

/-- Iterated derivative of a real function divided by a constant. -/
private theorem iteratedDeriv_div_const_eq (r : ℕ) (f : ℝ → ℝ) (c : ℝ) :
    iteratedDeriv r (fun t => f t / c) = fun t => iteratedDeriv r f t / c := by
  induction r generalizing f with
  | zero => funext t; simp [iteratedDeriv_zero]
  | succ r ih =>
    funext t
    rw [iteratedDeriv_succ', iteratedDeriv_succ']
    have hd : deriv (fun x => f x / c) = fun x => deriv f x / c := by
      funext x; exact deriv_div_const c
    rw [hd, ih (deriv f)]

/-- At an end-constant point `y 1 > R₀ + 1`, `outward b y` lies on the periodic orbit. -/
private theorem endConst_outward_eq {p q : FloerEnd T} {k : ℕ} {δ : ℝ}
    {m : FloerModelledDatum T p q k δ} {R₀ : ℕ}
    (hSm : IsSmoothEndConstantAt m R₀) (b : Bool) (y : PlaneCoord) (hy : (R₀ : ℝ) + 1 < y 1) :
    m.stage.includeData.1.raw.map.outward b y = (floerOrbitAt p q b).loop (y 0 : FloerTime) := by
  have hy0 : 0 ≤ y 1 := by linarith [Nat.cast_nonneg (α := ℝ) R₀]
  have h1 := hSm.2 (reflectAt b y) (by
    cases b
    · have hrc : (reflectAt false y) 1 = -y 1 := by simp [reflectAt, planeDir]; ring
      rw [hrc, abs_of_neg (by linarith)]; linarith
    · have hrc : (reflectAt true y) 1 = y 1 := rfl
      rw [hrc, abs_of_nonneg hy0]; linarith)
  cases b
  · have hneg : ¬ (0 ≤ -y 1) := by linarith
    have hrc0 : (reflectAt false y) 0 = y 0 := by simp [reflectAt, planeDir]
    have hrc1 : (reflectAt false y) 1 = -y 1 := by simp [reflectAt, planeDir]; ring
    rw [FloerCylinderMap.outward]
    simp only [Bool.false_eq_true, ↓reduceIte, floerOrbitAt]
    simpa only [FloerCylinderMap.outward, ↓reduceIte, hrc0, hrc1, hneg] using h1
  · have hrc0 : (reflectAt true y) 0 = y 0 := rfl
    have hrc1 : (reflectAt true y) 1 = y 1 := rfl
    rw [FloerCylinderMap.outward]
    simp only [↓reduceIte, floerOrbitAt]
    simpa only [FloerCylinderMap.outward, ↓reduceIte, hrc0, hrc1, hy0] using h1

/-- Uniform derivative bound for `floerCut (t - a)` and `floerCut (a - t)` independent of `a`. -/
private theorem exists_floerCut_deriv_bound (m : ℕ) :
    ∃ B : ℝ, 0 ≤ B ∧
      (∀ a : ℝ, ∀ r ≤ m, ∀ s : ℝ, |iteratedDeriv r (deriv (fun t => floerCut (t - a))) s| ≤ B) ∧
      (∀ a : ℝ, ∀ r ≤ m, ∀ s : ℝ, |iteratedDeriv r (deriv (fun t => floerCut (a - t))) s| ≤ B) := by
  obtain ⟨B, hB, hstep⟩ := exists_deriv_stepUp_bound m
  refine ⟨B, hB, ?_, ?_⟩
  · intro a r hr s
    have hfun : (fun t => floerCut (t - a)) = stepUp (a + 1) := by
      funext t; unfold floerCut stepUp; congr 1; ring
    rw [hfun]
    exact hstep (a + 1) r hr s
  · intro a r hr s
    have hder : deriv (fun t => floerCut (a - t)) =
        fun t => -(deriv (stepUp (1 - a)) (-t)) := by
      funext t
      have h1 : (fun x => floerCut (a - x)) = fun x => stepUp (1 - a) (-x) := by
        funext x; unfold floerCut stepUp; congr 1; ring
      rw [h1, deriv_comp_neg]
    rw [hder, iteratedDeriv_neg, abs_neg, iteratedDeriv_comp_neg, abs_mul, abs_pow, abs_neg,
      abs_one, one_pow, one_mul]
    exact hstep (1 - a) r hr (-s)

/-- Same-piece end commutator tail-decay bound for a fixed `w : P.W` with representative `ξ`. -/
private theorem exists_endComm_tailBound
    {p' q' : FloerEnd T} {k : ℕ} {δ : ℝ} {R₀ : ℕ}
    {m : FloerModelledDatum T p' q' k δ} {C : FloerCompactStabilization m}
    {A_pos : FloerTube p'} {A_neg : FloerTube q'}
    (P : AdaptedPiece m C R₀ A_pos A_neg)
    (hR : m.R ≤ R₀) (hSmooth : IsSmoothEndConstantAt m R₀)
    (b : Bool) (w : P.W) (ξ : PlaneCoord → T.E) (hξ : P.ms.rel w ξ)
    {B : ℝ} (hB : 0 ≤ B) :
    ∃ E : ℝ → ℝ,
      (∀ u, 0 ≤ E u) ∧
      (∀ u₁ u₂, (R₀ : ℝ) + 3 ≤ u₁ → u₁ ≤ u₂ → E u₂ ≤ E u₁) ∧
      Tendsto E atTop (𝓝 0) ∧
      ∀ (u : ℝ), (R₀ : ℝ) + 3 ≤ u →
        ∀ (φ : ℝ → ℝ), ContDiff ℝ ∞ φ →
          (∀ t : ℝ, (if b then t else -t) < u → deriv φ t = 0) →
          (∀ r ≤ k - 1, ∀ t : ℝ, |iteratedDeriv r (deriv φ) t| ≤ B) →
          P.mt.choice.targetNorm (commForm m.stage.includeData.1.raw φ ξ) ≤ E u := by
  let x := m.stage.includeData.1
  let A_end : FloerTube (floerOrbitAt p' q' b) := P.c.tube b
  let f : PlaneCoord → Fin A_end.n → ℝ := x.raw.tubeExpr b A_end ξ
  have hf_tail_k : IsFloerTail k δ P.c.cut f := by
    have hmem := P.ms.isRealization.rep_mem w ξ hξ
    rw [P.ms_choice] at hmem
    exact hmem.2.2 b
  obtain ⟨Gk, hGk_jet, hGk_fin⟩ := hf_tail_k
  -- Project `Gk` from order `k` to order `k - 1`
  have hG1_jet : FloerTailJet (k - 1) P.c.cut f Gk := fun i ab hab =>
    hGk_jet i ab (by
      simp only [chartMultiIndices, Finset.mem_filter, Finset.mem_product, Finset.mem_range] at hab ⊢
      omega)
  have hG1_fin : floerTailJetPow (k - 1) δ P.c.cut Gk < ⊤ := by
    refine lt_of_le_of_lt ?_ hGk_fin
    unfold floerTailJetPow
    refine Finset.sum_le_sum fun i _ => Finset.sum_le_sum_of_subset fun ab hab => ?_
    simp only [chartMultiIndices, Finset.mem_filter, Finset.mem_product, Finset.mem_range] at hab ⊢
    omega
  -- Build the `d = 0` jet via `tubeJMatrix` and `matTimeMul_tail`
  let s_ref : ℝ := if b then (R₀ : ℝ) + 1 else -((R₀ : ℝ) + 1)
  let Amat : ℝ → Matrix (Fin A_end.n) (Fin A_end.n) ℝ :=
    fun t => tubeJMatrix A_end (x.raw.path.J s_ref) t
  have hAmat_cd : ∀ i j, ContDiff ℝ ∞ (fun t => Amat t i j) := fun i j =>
    tubeJMatrix_contDiff x.raw.path s_ref A_end i j
  have hAmat_per : ∀ i j, Function.Periodic (fun t => Amat t i j) 1 := fun i j =>
    tubeJMatrix_periodic A_end (x.raw.path.J s_ref) i j
  obtain ⟨_, _, hmat_tail⟩ :=
    matTimeMul_tail (m := k - 1) (δ := δ) (N := P.c.cut) Amat hAmat_cd hAmat_per
  have hf_tail_km1 : IsFloerTail (k - 1) δ P.c.cut f := ⟨Gk, hG1_jet, hG1_fin⟩
  obtain ⟨G0, hG0_jet, hG0_fin⟩ := (hmat_tail f hf_tail_km1).1
  let K_mul : ℝ := (k : ℝ) * ((2 : ℝ) ^ (k - 1) * B)
  have hK_mul_nn : 0 ≤ K_mul := by positivity
  let E : ℝ → ℝ := fun u =>
    K_mul * (Real.sqrt (floerTailJetPow (k - 1) δ u G0).toReal +
             Real.sqrt (floerTailJetPow (k - 1) δ u Gk).toReal)
  have hE_nn : ∀ u, 0 ≤ E u := fun u =>
    mul_nonneg hK_mul_nn (add_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _))
  have hE_anti : ∀ u₁ u₂, (R₀ : ℝ) + 3 ≤ u₁ → u₁ ≤ u₂ → E u₂ ≤ E u₁ := fun u₁ u₂ hu₁ h12 => by
    have hcut_le : P.c.cut ≤ u₁ := by rw [P.cut_eq]; linarith
    have hfin0 : floerTailJetPow (k - 1) δ u₁ G0 < ⊤ :=
      lt_of_le_of_lt (floerTailJetPow_antitone hcut_le G0) hG0_fin
    have hfin1 : floerTailJetPow (k - 1) δ u₁ Gk < ⊤ :=
      lt_of_le_of_lt (floerTailJetPow_antitone hcut_le Gk) hG1_fin
    have hle0 : (floerTailJetPow (k - 1) δ u₂ G0).toReal ≤
        (floerTailJetPow (k - 1) δ u₁ G0).toReal :=
      ENNReal.toReal_mono hfin0.ne (floerTailJetPow_antitone h12 G0)
    have hle1 : (floerTailJetPow (k - 1) δ u₂ Gk).toReal ≤
        (floerTailJetPow (k - 1) δ u₁ Gk).toReal :=
      ENNReal.toReal_mono hfin1.ne (floerTailJetPow_antitone h12 Gk)
    exact mul_le_mul_of_nonneg_left
      (add_le_add (Real.sqrt_le_sqrt hle0) (Real.sqrt_le_sqrt hle1)) hK_mul_nn
  have hE_tendsto : Tendsto E atTop (𝓝 0) := by
    have ht0 : Tendsto (fun u => Real.sqrt (floerTailJetPow (k - 1) δ u G0).toReal) atTop (𝓝 0) := by
      simpa only [Real.sqrt_zero] using
        (Real.continuous_sqrt.tendsto 0).comp
          (tendsto_floerTailJetPow_toReal_atTop (fun i ab hab => (hG0_jet i ab hab).2.2) hG0_fin)
    have ht1 : Tendsto (fun u => Real.sqrt (floerTailJetPow (k - 1) δ u Gk).toReal) atTop (𝓝 0) := by
      simpa only [Real.sqrt_zero] using
        (Real.continuous_sqrt.tendsto 0).comp
          (tendsto_floerTailJetPow_toReal_atTop (fun i ab hab => (hG1_jet i ab hab).2.2) hG1_fin)
    simpa only [add_zero, mul_zero] using (ht0.add ht1).const_mul K_mul
  refine ⟨E, hE_nn, hE_anti, hE_tendsto, ?_⟩
  intro u hu φ hφ hφ_supp hφB
  let η : FloerForms x.raw := commForm x.raw φ ξ
  rw [P.mt_choice]
  unfold FloerNormChoice.targetNorm FloerNormChoice.alongNorm
  -- Patches vanish identically on `{|z 1| < R₀ + 2}` since `R₀ + 3 ≤ u`
  have hpatch0 : ∀ (d : Fin 2) (j : Fin P.c.m),
      chartSobolevNormVec (P.c.patch j).region (x.raw.k - 1) 2
        ((P.c.patch j).expr (fun z => η z (planeDir d))) = 0 := fun d j => by
    refine chartSobolevNormVec_zero_of_eq_zero (P.c.patch j).isOpen_region (x.raw.k - 1) fun z hz => ?_
    have hlt : (if b then z 1 else -(z 1)) < u := by
      have hb := P.patch_bound j z hz
      cases b <;> simp only [↓reduceIte, Bool.false_eq_true] <;> linarith [(abs_lt.mp hb).1, (abs_lt.mp hb).2]
    have hd0 : deriv φ (z 1) = 0 := hφ_supp (z 1) hlt
    have hη0 : η z (planeDir d) = 0 := by
      simp only [η, commForm, hd0, zero_div, zero_smul, ContinuousLinearMap.zero_apply]
    simp only [FloerPatch.expr, FloerPatch.vCoord, hη0, map_zero]
  -- Opposite tail `!b` vanishes identically on `endStrip P.c.cut`
  have hopp0 : ∀ (d : Fin 2),
      floerTailNorm (x.raw.k - 1) x.raw.δ P.c.cut
        (x.raw.tubeExpr (!b) (P.c.tube (!b)) (fun z => η z (planeDir d))) = 0 := fun d => by
    refine (floerTailNorm_zero_of_eq_zero fun y hy => ?_).2
    have hy1 : (R₀ : ℝ) + 1 < y 1 := by rw [← P.cut_eq]; exact hy
    have hlt : (if b then (reflectAt (!b) y) 1 else -((reflectAt (!b) y) 1)) < u := by
      cases b with
      | true =>
        have h1 : (reflectAt false y) 1 = -(y 1) := by simp [reflectAt, planeDir]; ring
        simp only [Bool.not_true, ↓reduceIte, h1]; linarith [Nat.cast_nonneg (α := ℝ) R₀]
      | false =>
        have h1 : (reflectAt true y) 1 = y 1 := by simp [reflectAt]
        simp only [Bool.not_false, Bool.false_eq_true, ↓reduceIte, h1]; linarith [Nat.cast_nonneg (α := ℝ) R₀]
    have hd0 : deriv φ ((reflectAt (!b) y) 1) = 0 := hφ_supp _ hlt
    have hη0 : η (reflectAt (!b) y) (planeDir d) = 0 := by
      simp only [η, commForm, hd0, zero_div, zero_smul, ContinuousLinearMap.zero_apply]
    simp only [FloerCylinderInput.tubeExpr, hη0, map_zero]
  -- Evaluate `d = 1` on end `b`
  let ψ₁ : ℝ → ℝ := fun s => deriv φ (if b then s else -s) / 2
  have hψ₁_cd : ContDiff ℝ ∞ ψ₁ := by
    have hd : ContDiff ℝ ∞ (deriv φ) := by
      rw [contDiff_infty]
      intro n
      have h1 : ContDiff ℝ ((n : ℕ∞) + 1) φ := by
        simpa only [Nat.cast_succ] using contDiff_infty.mp hφ (n + 1)
      exact (contDiff_succ_iff_deriv.mp h1).2.2
    cases b with
    | true => exact hd.div_const 2
    | false => exact (hd.comp contDiff_neg).div_const 2
  have hψ₁_supp : ∀ s : ℝ, s < u → ψ₁ s = 0 := fun s hs => by
    dsimp only [ψ₁]
    have : deriv φ (if b then s else -s) = 0 := by
      apply hφ_supp
      cases b <;> simp only [↓reduceIte, Bool.false_eq_true, neg_neg] <;> exact hs
    rw [this, zero_div]
  have hψ₁_B : ∀ r ≤ k - 1, ∀ s : ℝ, |iteratedDeriv r ψ₁ s| ≤ B := fun r hr s => by
    have hdiv : iteratedDeriv r ψ₁ s = iteratedDeriv r (fun t => deriv φ (if b then t else -t)) s / 2 :=
      congrFun (iteratedDeriv_div_const_eq r (fun t => deriv φ (if b then t else -t)) 2) s
    rw [hdiv, abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
    have hnum : |iteratedDeriv r (fun t => deriv φ (if b then t else -t)) s| ≤ B := by
      cases b with
      | true => exact hφB r hr s
      | false =>
        simp only [Bool.false_eq_true, ↓reduceIte]
        rw [iteratedDeriv_comp_neg, abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul]
        exact hφB r hr (-s)
    linarith
  have hd1_eq : x.raw.tubeExpr b A_end (fun z => η z (planeDir 1)) =
      fun y => ψ₁ (y 1) • f y := by
    funext y
    have h1 : (reflectAt b y) 1 = if b then y 1 else -(y 1) := by
      cases b <;> (simp [reflectAt, planeDir]; try ring)
    simp only [FloerCylinderInput.tubeExpr, η, commForm_apply_dir1, h1, _root_.map_smul, ψ₁, f]
  have hd1_le : floerTailNorm (k - 1) δ P.c.cut (x.raw.tubeExpr b A_end (fun z => η z (planeDir 1))) ≤
      K_mul * Real.sqrt (floerTailJetPow (k - 1) δ u Gk).toReal := by
    rw [hd1_eq]
    have hsq := (floerTailNorm_axisMul_supp_le hB (by rw [P.cut_eq]; linarith) hψ₁_cd hψ₁_supp
      hψ₁_B hG1_jet hG1_fin).2
    have hcast : ((k - 1 : ℕ) + 1 : ℝ) = (k : ℝ) := by
      have hk1 : 1 ≤ k := le_trans (by norm_num) x.raw.small.1
      exact_mod_cast Nat.sub_add_cancel hk1
    rw [hcast] at hsq
    have hle : (floerTailNorm (k - 1) δ P.c.cut (fun y => ψ₁ (y 1) • f y)) ^ 2 ≤
        (K_mul * Real.sqrt (floerTailJetPow (k - 1) δ u Gk).toReal) ^ 2 := by
      rw [mul_pow, Real.sq_sqrt ENNReal.toReal_nonneg]
      dsimp only [K_mul]; rw [mul_pow]; exact hsq
    have hnn1 : 0 ≤ floerTailNorm (k - 1) δ P.c.cut (fun y => ψ₁ (y 1) • f y) := floerTailNorm_nonneg' _
    have hnn2 : 0 ≤ K_mul * Real.sqrt (floerTailJetPow (k - 1) δ u Gk).toReal :=
      mul_nonneg hK_mul_nn (Real.sqrt_nonneg _)
    nlinarith [sq_nonneg (floerTailNorm (k - 1) δ P.c.cut (fun y => ψ₁ (y 1) • f y) -
      K_mul * Real.sqrt (floerTailJetPow (k - 1) δ u Gk).toReal)]
  -- Evaluate `d = 0` on end `b` (note `tubeJMatrix` already includes the factor `-(1 / 2)`)
  let ψ₀ : ℝ → ℝ := fun s => deriv φ (if b then s else -s)
  have hψ₀_cd : ContDiff ℝ ∞ ψ₀ := by
    have hd : ContDiff ℝ ∞ (deriv φ) := by
      rw [contDiff_infty]
      intro n
      have h1 : ContDiff ℝ ((n : ℕ∞) + 1) φ := by
        simpa only [Nat.cast_succ] using contDiff_infty.mp hφ (n + 1)
      exact (contDiff_succ_iff_deriv.mp h1).2.2
    cases b with
    | true => exact hd
    | false => exact hd.comp contDiff_neg
  have hψ₀_supp : ∀ s : ℝ, s < u → ψ₀ s = 0 := fun s hs => by
    dsimp only [ψ₀]
    apply hφ_supp
    cases b <;> simp only [↓reduceIte, Bool.false_eq_true, neg_neg] <;> exact hs
  have hψ₀_B : ∀ r ≤ k - 1, ∀ s : ℝ, |iteratedDeriv r ψ₀ s| ≤ B := fun r hr s => by
    dsimp only [ψ₀]
    cases b with
    | true => exact hφB r hr s
    | false =>
      simp only [Bool.false_eq_true, ↓reduceIte]
      rw [iteratedDeriv_comp_neg, abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul]
      exact hφB r hr (-s)
  have hd0_eq_on : ∀ y ∈ endStrip P.c.cut,
      x.raw.tubeExpr b A_end (fun z => η z (planeDir 0)) y =
      ψ₀ (y 1) • (Amat (y 0)).mulVec (f y) := by
    intro y hy
    have hy1 : (R₀ : ℝ) + 1 < y 1 := by rw [← P.cut_eq]; exact hy
    have h1 : (reflectAt b y) 1 = if b then y 1 else -(y 1) := by
      cases b <;> (simp [reflectAt, planeDir]; try ring)
    have hu_out : x.raw.map.outward b y = (floerOrbitAt p' q' b).loop (y 0 : FloerTime) :=
      endConst_outward_eq hSmooth b y hy1
    have hJ_eq : x.raw.path.J ((reflectAt b y) 1) = x.raw.path.J s_ref := by
      have hmR : (m.R : ℝ) ≤ (R₀ : ℝ) := by exact_mod_cast hR
      change m.stage.path.J ((reflectAt b y) 1) = m.stage.path.J s_ref
      dsimp only [s_ref]
      cases b with
      | true =>
        rw [h1, if_pos rfl, if_pos rfl, (m.stage.right (y 1) (by linarith)).2,
          (m.stage.right ((R₀ : ℝ) + 1) (by linarith)).2]
      | false =>
        rw [h1, if_neg Bool.false_ne_true, if_neg Bool.false_ne_true,
          (m.stage.left (-(y 1)) (by linarith)).2,
          (m.stage.left (-((R₀ : ℝ) + 1)) (by linarith)).2]
    have hlift : x.raw.liftMap (reflectAt b y) = (floerOrbitAt p' q' b).loop (y 0 : FloerTime) := by
      cases b
      · have hr0 : (reflectAt false y) 0 = y 0 := by simp [reflectAt, planeDir]
        have hr1 : (reflectAt false y) 1 = -y 1 := by simp [reflectAt, planeDir]; ring
        simpa only [FloerCylinderInput.liftMap, FloerCylinderMap.outward, Bool.false_eq_true,
          ↓reduceIte, hr0, hr1] using hu_out
      · simpa only [FloerCylinderInput.liftMap, FloerCylinderMap.outward, ↓reduceIte,
          reflectAt] using hu_out
    have hEndo : ((x.raw.path.J s_ref).endo (x.raw.liftMap (reflectAt b y))) (ξ (reflectAt b y)) =
        ((x.raw.path.J s_ref).endo ((floerOrbitAt p' q' b).loop (y 0 : FloerTime))) (ξ (reflectAt b y)) :=
      congrArg (fun m : T.M => ((x.raw.path.J s_ref).endo m) (ξ (reflectAt b y))) hlift
    have hte_η : x.raw.tubeExpr b A_end (fun z => η z (planeDir 0)) y =
        (A_end.frame (y 0 : FloerTime)).symm (η (reflectAt b y) (planeDir 0)) :=
      tubeExpr_eq_frame_symm b A_end (fun z => η z (planeDir 0)) y hu_out
    have hte_ξ : x.raw.tubeExpr b A_end ξ y =
        (A_end.frame (y 0 : FloerTime)).symm (ξ (reflectAt b y)) :=
      tubeExpr_eq_frame_symm b A_end ξ y hu_out
    dsimp only [f, Amat]
    rw [hte_η, hte_ξ, tubeJMatrix_mulVec, (A_end.frame (y 0 : FloerTime)).apply_symm_apply]
    dsimp only [η]
    rw [commForm_apply_dir0, hJ_eq, h1, _root_.map_smul]
    have hEqV : ((A_end.frame (y 0 : FloerTime)).symm
        (((x.raw.path.J s_ref).endo (x.raw.liftMap (reflectAt b y))) (ξ (reflectAt b y)))) =
        ((A_end.frame (y 0 : FloerTime)).symm
        (((x.raw.path.J s_ref).endo ((floerOrbitAt p' q' b).loop (y 0 : FloerTime))) (ξ (reflectAt b y)))) :=
      congrArg (A_end.frame (y 0 : FloerTime)).symm hEndo
    rw [hEqV]
    ext i
    simp only [Pi.smul_apply, smul_eq_mul, ψ₀, Pi.neg_apply]
    ring_nf
    rfl
  have hd0_le : floerTailNorm (k - 1) δ P.c.cut (x.raw.tubeExpr b A_end (fun z => η z (planeDir 0))) ≤
      K_mul * Real.sqrt (floerTailJetPow (k - 1) δ u G0).toReal := by
    rw [(floerTailNorm_eq_of_eq_on hd0_eq_on).2]
    have hsq := (floerTailNorm_axisMul_supp_le hB (by rw [P.cut_eq]; linarith) hψ₀_cd hψ₀_supp
      hψ₀_B hG0_jet hG0_fin).2
    have hcast : ((k - 1 : ℕ) + 1 : ℝ) = (k : ℝ) := by
      have hk1 : 1 ≤ k := le_trans (by norm_num) x.raw.small.1
      exact_mod_cast Nat.sub_add_cancel hk1
    rw [hcast] at hsq
    have hle : (floerTailNorm (k - 1) δ P.c.cut (fun y => ψ₀ (y 1) • (Amat (y 0)).mulVec (f y))) ^ 2 ≤
        (K_mul * Real.sqrt (floerTailJetPow (k - 1) δ u G0).toReal) ^ 2 := by
      rw [mul_pow, Real.sq_sqrt ENNReal.toReal_nonneg]
      dsimp only [K_mul]; rw [mul_pow]; exact hsq
    have hnn1 : 0 ≤ floerTailNorm (k - 1) δ P.c.cut (fun y => ψ₀ (y 1) • (Amat (y 0)).mulVec (f y)) :=
      floerTailNorm_nonneg' _
    have hnn2 : 0 ≤ K_mul * Real.sqrt (floerTailJetPow (k - 1) δ u G0).toReal :=
      mul_nonneg hK_mul_nn (Real.sqrt_nonneg _)
    nlinarith [sq_nonneg (floerTailNorm (k - 1) δ P.c.cut (fun y => ψ₀ (y 1) • (Amat (y 0)).mulVec (f y)) -
      K_mul * Real.sqrt (floerTailJetPow (k - 1) δ u G0).toReal)]
  -- Sum over `d : Fin 2` and `b' : Bool`
  have hsum_b : ∀ d : Fin 2,
      (∑ b' : Bool, floerTailNorm (x.raw.k - 1) x.raw.δ P.c.cut
        (x.raw.tubeExpr b' (P.c.tube b') (fun z => η z (planeDir d)))) =
      floerTailNorm (x.raw.k - 1) x.raw.δ P.c.cut
        (x.raw.tubeExpr b A_end (fun z => η z (planeDir d))) := fun d => by
    have ho := hopp0 d
    rw [Fintype.sum_bool]
    cases b with
    | true =>
      have ho' : floerTailNorm (x.raw.k - 1) x.raw.δ P.c.cut
          (x.raw.tubeExpr false (P.c.tube false) (fun z => η z (planeDir d))) = 0 := ho
      rw [ho', add_zero]
    | false =>
      have ho' : floerTailNorm (x.raw.k - 1) x.raw.δ P.c.cut
          (x.raw.tubeExpr true (P.c.tube true) (fun z => η z (planeDir d))) = 0 := ho
      rw [ho', zero_add]
  change (∑ d : Fin 2,
      ((∑ j : Fin P.c.m, chartSobolevNormVec (P.c.patch j).region (x.raw.k - 1) 2
          ((P.c.patch j).expr (fun z => η z (planeDir d)))) +
        ∑ b' : Bool, floerTailNorm (x.raw.k - 1) x.raw.δ P.c.cut
          (x.raw.tubeExpr b' (P.c.tube b') (fun z => η z (planeDir d))))) ≤ E u
  rw [Fin.sum_univ_two]
  simp only [hpatch0, Finset.sum_const_zero, zero_add, hsum_b]
  calc floerTailNorm (x.raw.k - 1) x.raw.δ P.c.cut
        (x.raw.tubeExpr b A_end (fun z => η z (planeDir 0))) +
      floerTailNorm (x.raw.k - 1) x.raw.δ P.c.cut
        (x.raw.tubeExpr b A_end (fun z => η z (planeDir 1)))
      ≤ K_mul * Real.sqrt (floerTailJetPow (k - 1) δ u G0).toReal +
        K_mul * Real.sqrt (floerTailJetPow (k - 1) δ u Gk).toReal :=
        add_le_add hd0_le hd1_le
    _ = E u := by dsimp only [E]; ring

end SamePieceCommBound

section KernelResidualAndMain

variable {T : FloerTarget} {p q r s : FloerEnd T} {k : ℕ} {δ : ℝ}

/-- Main analytic theorem of this module: existence of a threshold `M₂ ≥ D.R₀ + 4` depending only
on `D` giving surjectivity of `(D_τ ⊕ M_τ)` and `(1 / 4)` `L²` kernel approximation along every
triple-gluing family `F`. -/
theorem exists_tripleAnalytic_bound
    (D : SmoothTripleData T p q r s k δ) :
    ∃ M₂ : ℝ, (D.R₀ : ℝ) + 4 ≤ M₂ ∧
      ∀ (L₁ L₂ L'₂ L'₁ : ℝ)
        (gL : LeftIteratedGluing D L₁ L₂) (gR : RightIteratedGluing D L'₂ L'₁)
        (F : TripleGluingFamily D L₁ L₂ L'₂ L'₁ gL gR),
        M₂ ≤ L₁ → M₂ + L₁ ≤ L₂ → M₂ ≤ L'₂ → M₂ + L'₂ ≤ L'₁ →
        (∀ τ : Interval,
          Function.Surjective (stabilizedValue (F.path τ).val (F.M τ).toLinearMap)) ∧
        (∀ (τ : Interval) (x : D.K),
          ∃ z : stabilizedKernel (F.path τ).val (F.M τ).toLinearMap,
            gluedL2Norm (F.inner τ) (F.G τ x - z.val) ≤ (1 / 4 : ℝ) * tripleL2Norm D x) := by
  let A : TripleAdapted D := mkTripleAdapted D
  haveI : FiniteDimensional ℝ (stabilizedKernel D.m₁.op D.C₁.L) :=
    stabilized_finite D.m₁.op D.C₁.L D.m₁.fredholm
  haveI : FiniteDimensional ℝ (stabilizedKernel D.m₂.op D.C₂.L) :=
    stabilized_finite D.m₂.op D.C₂.L D.m₂.fredholm
  haveI : FiniteDimensional ℝ (stabilizedKernel D.m₃.op D.C₃.L) :=
    stabilized_finite D.m₃.op D.C₃.L D.m₃.fredholm
  haveI : FiniteDimensional ℝ D.K := inferInstance
  -- Build the `tripleL2Norm` orthonormal basis `b` of `D.K`
  let innerK : D.K → D.K → ℝ := fun x y =>
    (stdAuxInnerProduct D.C₁.n).inner x.1.1.1 y.1.1.1 +
      l2Inner D.m₁ ⟨x.1.1.2, Submodule.mem_top⟩ ⟨y.1.1.2, Submodule.mem_top⟩ +
    (stdAuxInnerProduct D.C₂.n).inner x.2.1.1.1 y.2.1.1.1 +
      l2Inner D.m₂ ⟨x.2.1.1.2, Submodule.mem_top⟩ ⟨y.2.1.1.2, Submodule.mem_top⟩ +
    (stdAuxInnerProduct D.C₃.n).inner x.2.2.1.1 y.2.2.1.1 +
      l2Inner D.m₃ ⟨x.2.2.1.2, Submodule.mem_top⟩ ⟨y.2.2.1.2, Submodule.mem_top⟩
  have hinnerK_self : ∀ x : D.K, innerK x x = (tripleL2Norm D x) ^ 2 := by
    intro x
    have hnn1 : 0 ≤ stabilizedL2NormSq D.m₁ D.C₁.n x.1.1 :=
      add_nonneg (Finset.sum_nonneg fun _ _ => sq_nonneg _)
        (l2Inner_nonneg D.m₁ ⟨x.1.1.2, Submodule.mem_top⟩)
    have hnn2 : 0 ≤ stabilizedL2NormSq D.m₂ D.C₂.n x.2.1.1 :=
      add_nonneg (Finset.sum_nonneg fun _ _ => sq_nonneg _)
        (l2Inner_nonneg D.m₂ ⟨x.2.1.1.2, Submodule.mem_top⟩)
    have hnn3 : 0 ≤ stabilizedL2NormSq D.m₃ D.C₃.n x.2.2.1 :=
      add_nonneg (Finset.sum_nonneg fun _ _ => sq_nonneg _)
        (l2Inner_nonneg D.m₃ ⟨x.2.2.1.2, Submodule.mem_top⟩)
    unfold tripleL2Norm
    rw [Real.sq_sqrt (by linarith)]
    unfold stabilizedL2NormSq floerL2NormSq innerK
    have hsq : ∀ {n : ℕ} (a : Aux n), (stdAuxInnerProduct n).inner a a = ∑ i : Fin n, (a i) ^ 2 :=
      fun a => by
        change ∑ i : Fin _, a i * a i = ∑ i : Fin _, (a i) ^ 2
        exact Finset.sum_congr rfl fun i _ => (sq (a i)).symm
    rw [hsq, hsq, hsq]
    dsimp only [l2Inner, LinearMap.mk₂_apply, l2InnerVal]
    unfold fundStrip
    ring
  let coreK : InnerProductSpace.Core ℝ (KerWrap D.K) :=
    { inner := fun x y => innerK x.val y.val
      conj_symm := fun x y => by
        simp only [starRingEnd_apply, star_trivial, innerK]
        rw [(stdAuxInnerProduct D.C₁.n).symm y.val.1.1.1 x.val.1.1.1,
          (stdAuxInnerProduct D.C₂.n).symm y.val.2.1.1.1 x.val.2.1.1.1,
          (stdAuxInnerProduct D.C₃.n).symm y.val.2.2.1.1 x.val.2.2.1.1,
          l2Inner_symm D.m₁, l2Inner_symm D.m₂, l2Inner_symm D.m₃]
      nonneg_re := fun x => by
        simp only [RCLike.re_to_real, hinnerK_self]; exact sq_nonneg _
      definite := fun x hx => by
        change innerK x.val x.val = 0 at hx
        rw [hinnerK_self] at hx
        have h0 : x.val = 0 := (tripleL2Norm_eq_zero_iff (D := D) x.val).mp (sq_eq_zero_iff.mp hx)
        cases x; exact congrArg KerWrap.mk h0
      add_left := fun x y z => by
        simp only [innerK]
        change (stdAuxInnerProduct D.C₁.n).inner (x.val.1.1.1 + y.val.1.1.1) z.val.1.1.1 +
          l2Inner D.m₁ (⟨x.val.1.1.2, Submodule.mem_top⟩ + ⟨y.val.1.1.2, Submodule.mem_top⟩)
            ⟨z.val.1.1.2, Submodule.mem_top⟩ +
          (stdAuxInnerProduct D.C₂.n).inner (x.val.2.1.1.1 + y.val.2.1.1.1) z.val.2.1.1.1 +
          l2Inner D.m₂ (⟨x.val.2.1.1.2, Submodule.mem_top⟩ + ⟨y.val.2.1.1.2, Submodule.mem_top⟩)
            ⟨z.val.2.1.1.2, Submodule.mem_top⟩ +
          (stdAuxInnerProduct D.C₃.n).inner (x.val.2.2.1.1 + y.val.2.2.1.1) z.val.2.2.1.1 +
          l2Inner D.m₃ (⟨x.val.2.2.1.2, Submodule.mem_top⟩ + ⟨y.val.2.2.1.2, Submodule.mem_top⟩)
            ⟨z.val.2.2.1.2, Submodule.mem_top⟩ = _
        simp only [map_add, LinearMap.add_apply]; ring
      smul_left := fun x y r => by
        simp only [starRingEnd_apply, star_trivial, innerK]
        change (stdAuxInnerProduct D.C₁.n).inner (r • x.val.1.1.1) y.val.1.1.1 +
          l2Inner D.m₁ (r • ⟨x.val.1.1.2, Submodule.mem_top⟩) ⟨y.val.1.1.2, Submodule.mem_top⟩ +
          (stdAuxInnerProduct D.C₂.n).inner (r • x.val.2.1.1.1) y.val.2.1.1.1 +
          l2Inner D.m₂ (r • ⟨x.val.2.1.1.2, Submodule.mem_top⟩) ⟨y.val.2.1.1.2, Submodule.mem_top⟩ +
          (stdAuxInnerProduct D.C₃.n).inner (r • x.val.2.2.1.1) y.val.2.2.1.1 +
          l2Inner D.m₃ (r • ⟨x.val.2.2.1.2, Submodule.mem_top⟩) ⟨y.val.2.2.1.2, Submodule.mem_top⟩ = _
        simp only [_root_.map_smul, LinearMap.smul_apply, smul_eq_mul]; ring }
  letI : NormedAddCommGroup (KerWrap D.K) := coreK.toNormedAddCommGroup
  letI : InnerProductSpace ℝ (KerWrap D.K) := InnerProductSpace.ofCore coreK
  haveI : FiniteDimensional ℝ (KerWrap D.K) := (kerWrapEquiv D.K).symm.finiteDimensional
  let b := stdOrthonormalBasis ℝ (KerWrap D.K)
  let d : ℕ := Module.finrank ℝ (KerWrap D.K)
  -- Pick source representatives and compactly supported stabilization representatives for each basis element
  choose ξ₁b_raw hξ₁b using fun i : Fin d => D.m₁.src.isRealization.exists_rep (b i).val.1.1.2
  choose ξ₂b_raw hξ₂b using fun i : Fin d => D.m₂.src.isRealization.exists_rep (b i).val.2.1.1.2
  choose ξ₃b_raw hξ₃b using fun i : Fin d => D.m₃.src.isRealization.exists_rep (b i).val.2.2.1.2
  choose η₁b_raw hη₁b hη₁b_supp using fun i : Fin d => D.hSupp₁ (b i).val.1.1.1
  choose η₂b_raw hη₂b hη₂b_supp using fun i : Fin d => D.hSupp₂ (b i).val.2.1.1.1
  choose η₃b_raw hη₃b hη₃b_supp using fun i : Fin d => D.hSupp₃ (b i).val.2.2.1.1
  let ξ₁b : Fin d → PlaneCoord → T.E := ξ₁b_raw
  let ξ₂b : Fin d → PlaneCoord → T.E := ξ₂b_raw
  let ξ₃b : Fin d → PlaneCoord → T.E := ξ₃b_raw
  let η₁b : Fin d → PlaneCoord → PlaneCoord →L[ℝ] T.E := η₁b_raw
  let η₂b : Fin d → PlaneCoord → PlaneCoord →L[ℝ] T.E := η₂b_raw
  let η₃b : Fin d → PlaneCoord → PlaneCoord →L[ℝ] T.E := η₃b_raw
  -- Uniform derivative bound for `floerCut`
  obtain ⟨B_fc, hB_fc, hfc_pos, hfc_neg⟩ := exists_floerCut_deriv_bound (k - 1)
  -- Same-piece tail decay bounds on the 4 interior ends for each basis vector
  have hE1_ex := fun i : Fin d => exists_endComm_tailBound A.P₁ D.hR₁ D.hSmooth₁ false
    (A.P₁.eW (b i).val.1.1.2) (ξ₁b i) (A.P₁.eW_comp _ _ (hξ₁b i)) hB_fc
  have hE2p_ex := fun i : Fin d => exists_endComm_tailBound A.P₂ D.hR₂ D.hSmooth₂ true
    (A.P₂.eW (b i).val.2.1.1.2) (ξ₂b i) (A.P₂.eW_comp _ _ (hξ₂b i)) hB_fc
  have hE2n_ex := fun i : Fin d => exists_endComm_tailBound A.P₂ D.hR₂ D.hSmooth₂ false
    (A.P₂.eW (b i).val.2.1.1.2) (ξ₂b i) (A.P₂.eW_comp _ _ (hξ₂b i)) hB_fc
  have hE3_ex := fun i : Fin d => exists_endComm_tailBound A.P₃ D.hR₃ D.hSmooth₃ true
    (A.P₃.eW (b i).val.2.2.1.2) (ξ₃b i) (A.P₃.eW_comp _ _ (hξ₃b i)) hB_fc
  choose E₁b hE₁b_nn hE₁b_anti hE₁b_lim hE₁b_bd using hE1_ex
  choose E₂pb hE₂pb_nn hE₂pb_anti hE₂pb_lim hE₂pb_bd using hE2p_ex
  choose E₂nb hE₂nb_nn hE₂nb_anti hE₂nb_lim hE₂nb_bd using hE2n_ex
  choose E₃b hE₃b_nn hE₃b_anti hE₃b_lim hE₃b_bd using hE3_ex
  -- Choose `M_inv ≥ 2 * R₀ + 16` so `A.C_err * exp (-δ * M_inv) ≤ 1 / 2`
  have hδ_pos : 0 < δ := D.m₁.stage.includeData.1.raw.small.2.1
  have hInv_lim : Tendsto (fun M : ℝ => A.C_err * Real.exp (-δ * M)) atTop (𝓝 0) := by
    have h1 : Tendsto (fun M : ℝ => -δ * M) atTop atBot :=
      Tendsto.const_mul_atTop_of_neg (neg_lt_zero.mpr hδ_pos) tendsto_id
    simpa only [mul_zero] using (Real.tendsto_exp_atBot.comp h1).const_mul A.C_err
  obtain ⟨M_inv₀, hM_inv₀⟩ := (Metric.tendsto_atTop.mp hInv_lim) (1 / 2 : ℝ) (by norm_num)
  let M_inv : ℝ := max (2 * (D.R₀ : ℝ) + 16) M_inv₀
  have hM_inv_ge : 2 * (D.R₀ : ℝ) + 16 ≤ M_inv := le_max_left _ _
  have hM_inv_bd : A.C_err * Real.exp (-δ * M_inv) ≤ 1 / 2 := by
    have h := hM_inv₀ M_inv (le_max_right _ _)
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (mul_nonneg A.C_err_nonneg (Real.exp_pos _).le)] at h
    exact h.le
  -- Choose `M_tail ≥ R₀ + 3` so `2 * A.C_D * E_tot M_tail ≤ 1 / 4`
  let E_tot : ℝ → ℝ := fun u =>
    ∑ i : Fin d, (E₁b i u + (E₂pb i u + E₂nb i u) + E₃b i u)
  have hEtot_lim : Tendsto (fun u => 2 * A.C_D * E_tot u) atTop (𝓝 0) := by
    have hsum : Tendsto E_tot atTop (𝓝 0) := by
      have h := tendsto_finset_sum (Finset.univ : Finset (Fin d)) fun i _ =>
        ((hE₁b_lim i).add ((hE₂pb_lim i).add (hE₂nb_lim i))).add (hE₃b_lim i)
      simpa only [add_zero, Finset.sum_const_zero] using h
    simpa only [mul_zero] using hsum.const_mul (2 * A.C_D)
  obtain ⟨M_tail₀, hM_tail₀⟩ := (Metric.tendsto_atTop.mp hEtot_lim) (1 / 4 : ℝ) (by norm_num)
  let M_tail : ℝ := max ((D.R₀ : ℝ) + 3) M_tail₀
  have hM_tail_ge : (D.R₀ : ℝ) + 3 ≤ M_tail := le_max_left _ _
  have hM_tail_bd : 2 * A.C_D * E_tot M_tail ≤ 1 / 4 := by
    have h := hM_tail₀ M_tail (le_max_right _ _)
    have hnn : 0 ≤ 2 * A.C_D * E_tot M_tail :=
      mul_nonneg (mul_nonneg (by norm_num) A.C_D_nonneg)
        (Finset.sum_nonneg fun i _ => add_nonneg (add_nonneg (hE₁b_nn i _)
          (add_nonneg (hE₂pb_nn i _) (hE₂nb_nn i _))) (hE₃b_nn i _))
    rw [Real.dist_eq, sub_zero, abs_of_nonneg hnn] at h
    exact h.le
  let M₂ : ℝ := max M_inv (M_tail + 2)
  refine ⟨M₂, by
    have h1 : (D.R₀ : ℝ) + 4 ≤ 2 * (D.R₀ : ℝ) + 16 := by linarith [Nat.cast_nonneg (α := ℝ) D.R₀]
    exact h1.trans (hM_inv_ge.trans (le_max_left _ _)), ?_⟩
  intro L₁ L₂ L'₂ L'₁ gL gR F hL₁ hL₂ hL'₂ hL'₁
  -- Build `TripleLinearOps` at every `τ : Interval` with `‖ops.EZ‖ ≤ 1 / 2`
  have hM₂_nn : 0 ≤ M₂ := by
    have h0 : (0 : ℝ) ≤ 2 * (D.R₀ : ℝ) + 16 := by positivity
    exact h0.trans (hM_inv_ge.trans (le_max_left _ _))
  have hgaps_at : ∀ τ : Interval,
      M₂ ≤ ((F.c τ).1 - (F.c τ).2.1) / 2 ∧ M₂ ≤ ((F.c τ).2.1 - (F.c τ).2.2) / 2 := fun τ => by
    have hg := F.c_gaps τ
    have h1 : 2 * M₂ ≤ (F.c τ).1 - (F.c τ).2.1 :=
      (le_min (by linarith) (by linarith)).trans hg.1
    have h2 : 2 * M₂ ≤ (F.c τ).2.1 - (F.c τ).2.2 :=
      (le_min (by linarith) (by linarith)).trans hg.2
    exact ⟨by linarith, by linarith⟩
  have hops_ex : ∀ τ : Interval, ∃ ops : TripleLinearOps A F τ, ‖ops.EZ‖ ≤ 1 / 2 := fun τ => by
    have hg := hgaps_at τ
    let ops := mkTripleLinearOps A F τ
      ((hM_inv_ge.trans (le_max_left _ _)).trans hg.1)
      ((hM_inv_ge.trans (le_max_left _ _)).trans hg.2)
    refine ⟨ops, ops.EZ_norm_le.trans ?_⟩
    have hmin : M_inv ≤ min (((F.c τ).1 - (F.c τ).2.1) / 2) (((F.c τ).2.1 - (F.c τ).2.2) / 2) :=
      le_min ((le_max_left _ _).trans hg.1) ((le_max_left _ _).trans hg.2)
    have hexp : Real.exp (-δ * min (((F.c τ).1 - (F.c τ).2.1) / 2) (((F.c τ).2.1 - (F.c τ).2.2) / 2)) ≤
        Real.exp (-δ * M_inv) :=
      Real.exp_le_exp.mpr (by nlinarith)
    exact (mul_le_mul_of_nonneg_left hexp A.C_err_nonneg).trans hM_inv_bd
  refine ⟨fun τ => ?_, fun τ x => ?_⟩
  · obtain ⟨ops, hEZ⟩ := hops_ex τ
    exact tripleOps_surjective A F τ ops hEZ
  · obtain ⟨ops, hEZ⟩ := hops_ex τ
    letI := F.family.normedWs τ
    letI := F.family.spaceWs τ
    letI := F.family.normedYs τ
    letI := F.family.spaceYs τ
    set c := F.c τ with hc_def
    set g₁₂ : ℝ := (c.1 - c.2.1) / 2
    set g₂₃ : ℝ := (c.2.1 - c.2.2) / 2
    set mid₁₂ : ℝ := (c.1 + c.2.1) / 2
    set mid₂₃ : ℝ := (c.2.1 + c.2.2) / 2
    have hg12_M : M₂ ≤ g₁₂ := (hgaps_at τ).1
    have hg23_M : M₂ ≤ g₂₃ := (hgaps_at τ).2
    have hg12_tail : M_tail + 2 ≤ g₁₂ := (le_max_right M_inv (M_tail + 2)).trans hg12_M
    have hg23_tail : M_tail + 2 ≤ g₂₃ := (le_max_right M_inv (M_tail + 2)).trans hg23_M
    have hg12_R : 2 * (D.R₀ : ℝ) + 16 ≤ g₁₂ := (hM_inv_ge.trans (le_max_left _ _)).trans hg12_M
    have hg23_R : 2 * (D.R₀ : ℝ) + 16 ≤ g₂₃ := (hM_inv_ge.trans (le_max_left _ _)).trans hg23_M
    have hgap₁₂ : 2 * ((D.R₀ : ℝ) + 2) ≤ c.1 - c.2.1 := by
      dsimp only [g₁₂] at hg12_R; linarith [Nat.cast_nonneg (α := ℝ) D.R₀]
    have hgap₂₃ : 2 * ((D.R₀ : ℝ) + 2) ≤ c.2.1 - c.2.2 := by
      dsimp only [g₂₃] at hg23_R; linarith [Nat.cast_nonneg (α := ℝ) D.R₀]
    have hAg₁ := triple_agrees_piece1 F τ hgap₁₂ hgap₂₃
    have hAg₂ := triple_agrees_piece2 F τ hgap₁₂ hgap₂₃
    have hAg₃ := triple_agrees_piece3 F τ hgap₁₂ hgap₂₃
    rw [← hc_def] at hAg₁ hAg₂ hAg₃
    let xτ := (F.family.stage τ).includeData.1
    let x₁ := D.m₁.stage.includeData.1
    let x₂ := D.m₂.stage.includeData.1
    let x₃ := D.m₃.stage.includeData.1
    obtain ⟨C₁_conn⟩ := D.m₁.models.1
    obtain ⟨C₂_conn⟩ := D.m₂.models.1
    obtain ⟨C₃_conn⟩ := D.m₃.models.1
    obtain ⟨Cτ_conn⟩ := (F.family.models τ).1
    -- Linear map `resMap : D.K →ₗ[ℝ] A.Z` sending `v ↦ ops.CutY (Ψ τ ((D_τ ⊕ M_τ)(F.G τ v)))`
    let resMap : D.K →ₗ[ℝ] A.Z :=
      ops.CutY.comp ((F.family.Ψ τ).toLinearMap.comp
        ((stabilizedValue (F.path τ).val (F.M τ).toLinearMap).comp (F.G τ).toLinearMap))
    -- Bound `‖resMap (b i).val‖` for each basis element `i : Fin d`
    have hbasis_bd : ∀ i : Fin d,
        ‖resMap (b i).val‖ ≤ E₁b i M_tail + (E₂pb i M_tail + E₂nb i M_tail) + E₃b i M_tail := by
      intro i
      let bi : D.K := (b i).val
      -- `D.mⱼ.op bi_w = - D.Cⱼ.L bi_a`, so `-ηⱼb i` represents `D.mⱼ.op bi_w`
      have hop1_rel : D.m₁.tgt.rel (D.m₁.op bi.1.1.2) (-(η₁b i)) := by
        have hker : D.m₁.op bi.1.1.2 + D.C₁.L bi.1.1.1 = 0 := by
          have h : D.m₁.op bi.1.1.2 + D.C₁.L bi.1.1.1 = 0 := by
            have h0 := bi.1.property
            rw [LinearMap.mem_ker] at h0
            exact (add_comm _ _).trans h0
          exact h
        have heq : D.m₁.op bi.1.1.2 = -(D.C₁.L bi.1.1.1) := eq_neg_of_add_eq_zero_left hker
        rw [heq]
        simpa only [neg_one_smul] using D.m₁.tgt.isRealization.rel_smul (-1) _ _ (hη₁b i)
      have hop2_rel : D.m₂.tgt.rel (D.m₂.op bi.2.1.1.2) (-(η₂b i)) := by
        have hker : D.m₂.op bi.2.1.1.2 + D.C₂.L bi.2.1.1.1 = 0 := by
          have h0 := bi.2.1.property
          rw [LinearMap.mem_ker] at h0
          exact (add_comm _ _).trans h0
        have heq : D.m₂.op bi.2.1.1.2 = -(D.C₂.L bi.2.1.1.1) := eq_neg_of_add_eq_zero_left hker
        rw [heq]
        simpa only [neg_one_smul] using D.m₂.tgt.isRealization.rel_smul (-1) _ _ (hη₂b i)
      have hop3_rel : D.m₃.tgt.rel (D.m₃.op bi.2.2.1.2) (-(η₃b i)) := by
        have hker : D.m₃.op bi.2.2.1.2 + D.C₃.L bi.2.2.1.1 = 0 := by
          have h0 := bi.2.2.property
          rw [LinearMap.mem_ker] at h0
          exact (add_comm _ _).trans h0
        have heq : D.m₃.op bi.2.2.1.2 = -(D.C₃.L bi.2.2.1.1) := eq_neg_of_add_eq_zero_left hker
        rw [heq]
        simpa only [neg_one_smul] using D.m₃.tgt.isRealization.rel_smul (-1) _ _ (hη₃b i)
      -- Cutoff profiles of `triplePreglueRep`
      let φ₁ : ℝ → ℝ := fun s => floerCut (s - mid₁₂)
      let φ₂ : ℝ → ℝ := fun s => floerCut (mid₁₂ - s) * floerCut (s - mid₂₃)
      let φ₃ : ℝ → ℝ := fun s => floerCut (mid₂₃ - s)
      have hφ₁_cd : ContDiff ℝ ∞ φ₁ :=
        Real.smoothTransition.contDiff.comp ((contDiff_id.sub contDiff_const).sub contDiff_const)
      have hφ₂_cd : ContDiff ℝ ∞ φ₂ :=
        (Real.smoothTransition.contDiff.comp ((contDiff_const.sub contDiff_id).sub contDiff_const)).mul
          (Real.smoothTransition.contDiff.comp ((contDiff_id.sub contDiff_const).sub contDiff_const))
      have hφ₃_cd : ContDiff ℝ ∞ φ₃ :=
        Real.smoothTransition.contDiff.comp ((contDiff_const.sub contDiff_id).sub contDiff_const)
      have hφ₁_supp : tsupport φ₁ ⊆ Set.Ioi (c.2.1 + (D.R₀ : ℝ) + 1) := by
        have hsub : Function.support φ₁ ⊆ Set.Ici (mid₁₂ + 1) := by
          intro s hs; by_contra hnot
          have hlt : s < mid₁₂ + 1 := not_le.mp (by simpa only [Set.mem_Ici] using hnot)
          exact hs (Real.smoothTransition.zero_of_nonpos (by linarith))
        exact (closure_minimal hsub isClosed_Ici).trans fun s hs => by
          have hs' : mid₁₂ + 1 ≤ s := by simpa only [Set.mem_Ici] using hs
          dsimp only [mid₁₂] at hs'; dsimp only [g₁₂] at hg12_R
          change c.2.1 + (D.R₀ : ℝ) + 1 < s; linarith [Nat.cast_nonneg (α := ℝ) D.R₀]
      have hφ₂_supp : tsupport φ₂ ⊆ Set.Ioo (c.2.2 + (D.R₀ : ℝ) + 1) (c.1 - (D.R₀ : ℝ) - 1) := by
        have hsub : Function.support φ₂ ⊆ Set.Icc (mid₂₃ + 1) (mid₁₂ - 1) := by
          intro s hs; by_contra hnot
          by_cases h1 : s < mid₂₃ + 1
          · exact hs (by simp [φ₂, floerCut, Real.smoothTransition.zero_of_nonpos (by linarith : (s - mid₂₃) - 1 ≤ 0)])
          · have h2 : mid₁₂ - 1 < s := by
              by_contra h2; exact hnot ⟨le_of_not_lt h1, le_of_not_lt h2⟩
            exact hs (by simp [φ₂, floerCut, Real.smoothTransition.zero_of_nonpos (by linarith : (mid₁₂ - s) - 1 ≤ 0)])
        exact (closure_minimal hsub isClosed_Icc).trans fun s hs => by
          have hs' : mid₂₃ + 1 ≤ s ∧ s ≤ mid₁₂ - 1 := by simpa only [Set.mem_Icc] using hs
          dsimp only [mid₁₂, mid₂₃] at hs'
          dsimp only [g₁₂, g₂₃] at hg12_R hg23_R
          exact ⟨by linarith [Nat.cast_nonneg (α := ℝ) D.R₀], by linarith [Nat.cast_nonneg (α := ℝ) D.R₀]⟩
      have hφ₃_supp : tsupport φ₃ ⊆ Set.Iio (c.2.1 - (D.R₀ : ℝ) - 1) := by
        have hsub : Function.support φ₃ ⊆ Set.Iic (mid₂₃ - 1) := by
          intro s hs; by_contra hnot
          have hgt : mid₂₃ - 1 < s := not_le.mp (by simpa only [Set.mem_Iic] using hnot)
          exact hs (Real.smoothTransition.zero_of_nonpos (by linarith))
        exact (closure_minimal hsub isClosed_Iic).trans fun s hs => by
          have hs' : s ≤ mid₂₃ - 1 := by simpa only [Set.mem_Iic] using hs
          dsimp only [mid₂₃] at hs'; dsimp only [g₂₃] at hg23_R
          change s < c.2.1 - (D.R₀ : ℝ) - 1; linarith [Nat.cast_nonneg (α := ℝ) D.R₀]
      -- Weak equation on each of the 3 summands of `triplePreglueRep`
      have hw1 := floerWeakEquation_shiftCutoff (x_a := x₁) (x_b := xτ) rfl C₁_conn Cτ_conn
        c.1 hφ₁_cd isOpen_Ioi hφ₁_supp
        (fun t ht => by
          have h := hAg₁ t (le_of_lt ht)
          exact ⟨heq_of_eq h.1, heq_of_eq h.2.1, fun s₀ => heq_of_eq (h.2.2 s₀)⟩)
        (D.m₁.src.isRealization.rep_mem _ _ (hξ₁b i)).2.1 le_rfl
        (D.m₁.models.weak C₁_conn (hξ₁b i) hop1_rel)
      have hw2 := floerWeakEquation_shiftCutoff (x_a := x₂) (x_b := xτ) rfl C₂_conn Cτ_conn
        c.2.1 hφ₂_cd isOpen_Ioo hφ₂_supp
        (fun t ht => by
          have h := hAg₂ t (le_of_lt ht.1) (le_of_lt ht.2)
          exact ⟨heq_of_eq h.1, heq_of_eq h.2.1, fun s₀ => heq_of_eq (h.2.2 s₀)⟩)
        (D.m₂.src.isRealization.rep_mem _ _ (hξ₂b i)).2.1 le_rfl
        (D.m₂.models.weak C₂_conn (hξ₂b i) hop2_rel)
      have hw3 := floerWeakEquation_shiftCutoff (x_a := x₃) (x_b := xτ) rfl C₃_conn Cτ_conn
        c.2.2 hφ₃_cd isOpen_Iio hφ₃_supp
        (fun t ht => by
          have h := hAg₃ t (le_of_lt ht)
          exact ⟨heq_of_eq h.1, heq_of_eq h.2.1, fun s₀ => heq_of_eq (h.2.2 s₀)⟩)
        (D.m₃.src.isRealization.rep_mem _ _ (hξ₃b i)).2.1 le_rfl
        (D.m₃.models.weak C₃_conn (hξ₃b i) hop3_rel)
      have hw_sum := floerWeakEquation_add Cτ_conn (floerWeakEquation_add Cτ_conn hw1 hw2) hw3
      -- Compare with `F.family.op τ (F.family.Φ τ (F.G τ bi).2)` via `floerWeakEquation_unique_ae`
      obtain ⟨ξG, hξG_rel, hξG_ae⟩ := F.G_rep τ bi (ξ₁b i) (ξ₂b i) (ξ₃b i) (hξ₁b i) (hξ₂b i) (hξ₃b i)
      obtain ⟨ηOp_raw, hηOp_rel⟩ := (F.family.tgt τ).isRealization.exists_rep
        (F.family.op τ (F.family.Φ τ (F.G τ bi).2))
      let ηOp : PlaneCoord → PlaneCoord →L[ℝ] T.E := ηOp_raw
      have hw_op : FloerWeakEquation Cτ_conn .trajectory ξG ηOp :=
        (F.family.models τ).weak Cτ_conn hξG_rel hηOp_rel
      let c₁_f : PlaneCoord → PlaneCoord →L[ℝ] T.E := commForm xτ.raw φ₁ (fun z => ξ₁b i (z - !₂[0, c.1]))
      let c₂_f : PlaneCoord → PlaneCoord →L[ℝ] T.E := commForm xτ.raw φ₂ (fun z => ξ₂b i (z - !₂[0, c.2.1]))
      let c₃_f : PlaneCoord → PlaneCoord →L[ℝ] T.E := commForm xτ.raw φ₃ (fun z => ξ₃b i (z - !₂[0, c.2.2]))
      have hηOp_ae : AEEqOnPlane ηOp
          (fun y =>
            (φ₁ (y 1) • (-(η₁b i (y - !₂[0, c.1]))) + c₁_f y) +
            (φ₂ (y 1) • (-(η₂b i (y - !₂[0, c.2.1]))) + c₂_f y) +
            (φ₃ (y 1) • (-(η₃b i (y - !₂[0, c.2.2]))) + c₃_f y)) := by
        refine floerWeakEquation_unique_ae Cτ_conn (A.P₁.c.tube true |>.frame (0 : FloerTime)).symm ?_ hw_op hw_sum
        filter_upwards [hξG_ae] with y hy
        rw [hy]; rfl
      -- Representative of `F.family.Ψ τ (F.M τ (F.G τ bi).1)`
      obtain ⟨ηM, hηM_rel, hηM_ae⟩ := F.M_rep τ bi.1.1.1 bi.2.1.1.1 bi.2.2.1.1
        (η₁b i) (η₂b i) (η₃b i) (hη₁b i) (hη₂b i) (hη₃b i)
      have hM_rel' : (F.family.tgt τ).rel (F.family.Ψ τ (F.M τ (F.G τ bi).1)) ηM := by
        rwa [F.G_aux τ bi]
      -- Total residual `y_res` and its representative `ηOp + ηM`
      let y_res : F.family.Ys τ :=
        F.family.Ψ τ (stabilizedValue (F.path τ).val (F.M τ).toLinearMap (F.G τ bi))
      have hy_res_eq : y_res =
          F.family.op τ (F.family.Φ τ (F.G τ bi).2) + F.family.Ψ τ (F.M τ (F.G τ bi).1) := by
        change F.family.Ψ τ (F.M τ (F.G τ bi).1 + (F.path τ).val (F.G τ bi).2) = _
        rw [map_add, F.family.path_eq τ]
        simp only [conjugated, ContinuousLinearMap.comp_apply, ContinuousLinearEquiv.coe_coe,
          ContinuousLinearEquiv.apply_symm_apply, add_comm]
        rfl
      have hη_res_rel : (F.family.tgt τ).rel y_res (ηOp + ηM) := by
        rw [hy_res_eq]
        exact (F.family.tgt τ).isRealization.rel_add _ _ _ _ hηOp_rel hM_rel'
      -- Cancellation of `η₁b, η₂b, η₃b`!
      have hη_res_ae : AEEqOnPlane (ηOp + ηM) (fun y =>
          c₁_f y + c₂_f y + c₃_f y) := by
        filter_upwards [hηOp_ae, hηM_ae] with y hop hm
        change ηOp y + ηM y = _
        rw [hop, hm]
        have hc1 : φ₁ (y 1) • (-(η₁b i (y - !₂[0, c.1]))) + η₁b i (y - !₂[0, c.1]) = 0 := by
          by_cases h : (D.R₀ : ℝ) ≤ |(y - !₂[0, c.1]) 1|
          · dsimp only [η₁b]; rw [hη₁b_supp i _ h, neg_zero, smul_zero, add_zero]
          · have hlt := abs_lt.mp (lt_of_not_ge h)
            have h1 : (y - !₂[0, c.1]) 1 = y 1 - c.1 := rfl
            rw [h1] at hlt
            have hφ : φ₁ (y 1) = 1 := Real.smoothTransition.one_of_one_le (by
              dsimp only [mid₁₂]; dsimp only [g₁₂] at hg12_R; linarith [hlt.1, Nat.cast_nonneg (α := ℝ) D.R₀])
            rw [hφ, one_smul, neg_add_cancel]
        have hc2 : φ₂ (y 1) • (-(η₂b i (y - !₂[0, c.2.1]))) + η₂b i (y - !₂[0, c.2.1]) = 0 := by
          by_cases h : (D.R₀ : ℝ) ≤ |(y - !₂[0, c.2.1]) 1|
          · dsimp only [η₂b]; rw [hη₂b_supp i _ h, neg_zero, smul_zero, add_zero]
          · have hlt := abs_lt.mp (lt_of_not_ge h)
            have h1 : (y - !₂[0, c.2.1]) 1 = y 1 - c.2.1 := rfl
            rw [h1] at hlt
            have hφ : φ₂ (y 1) = 1 := by
              unfold φ₂ floerCut
              rw [Real.smoothTransition.one_of_one_le (by
                dsimp only [mid₁₂]; dsimp only [g₁₂] at hg12_R; linarith [hlt.2, Nat.cast_nonneg (α := ℝ) D.R₀]),
                Real.smoothTransition.one_of_one_le (by
                dsimp only [mid₂₃]; dsimp only [g₂₃] at hg23_R; linarith [hlt.1, Nat.cast_nonneg (α := ℝ) D.R₀]),
                mul_one]
            rw [hφ, one_smul, neg_add_cancel]
        have hc3 : φ₃ (y 1) • (-(η₃b i (y - !₂[0, c.2.2]))) + η₃b i (y - !₂[0, c.2.2]) = 0 := by
          by_cases h : (D.R₀ : ℝ) ≤ |(y - !₂[0, c.2.2]) 1|
          · dsimp only [η₃b]; rw [hη₃b_supp i _ h, neg_zero, smul_zero, add_zero]
          · have hlt := abs_lt.mp (lt_of_not_ge h)
            have h1 : (y - !₂[0, c.2.2]) 1 = y 1 - c.2.2 := rfl
            rw [h1] at hlt
            have hφ : φ₃ (y 1) = 1 := Real.smoothTransition.one_of_one_le (by
              dsimp only [mid₂₃]; dsimp only [g₂₃] at hg23_R; linarith [hlt.2, Nat.cast_nonneg (α := ℝ) D.R₀])
            rw [hφ, one_smul, neg_add_cancel]
        have hre : ∀ (a₁ b₁ a₂ b₂ a₃ b₃ d₁ d₂ d₃ : PlaneCoord →L[ℝ] T.E),
            a₁ + d₁ = 0 → a₂ + d₂ = 0 → a₃ + d₃ = 0 →
            ((a₁ + b₁) + (a₂ + b₂) + (a₃ + b₃)) + (d₁ + d₂ + d₃) = b₁ + b₂ + b₃ := by
          intro a₁ b₁ a₂ b₂ a₃ b₃ d₁ d₂ d₃ h1 h2 h3
          calc ((a₁ + b₁) + (a₂ + b₂) + (a₃ + b₃)) + (d₁ + d₂ + d₃)
              = (a₁ + d₁) + (a₂ + d₂) + (a₃ + d₃) + (b₁ + b₂ + b₃) := by abel
            _ = b₁ + b₂ + b₃ := by rw [h1, h2, h3, zero_add, zero_add, zero_add]
        exact hre _ _ _ _ _ _ _ _ _ hc1 hc2 hc3
      -- Helper: derivatives of `φ₁, φ₂, φ₃` vanish outside their width-1 transition strips
      have hφ₁_d0 : ∀ s : ℝ, s < mid₁₂ + 1 ∨ mid₁₂ + 2 < s → deriv φ₁ s = 0 := fun s hs => by
        have heq : φ₁ = stepUp (mid₁₂ + 1) := by funext t; unfold φ₁ floerCut stepUp; congr 1; ring
        rw [heq]; exact deriv_stepUp_zero_outside (by rcases hs with h | h <;> [left; right] <;> linarith)
      have hφ₃_d0 : ∀ s : ℝ, s < mid₂₃ - 2 ∨ mid₂₃ - 1 < s → deriv φ₃ s = 0 := fun s hs => by
        have h1 : deriv φ₃ s = -(deriv (stepUp (1 - mid₂₃)) (-s)) := by
          have heq : φ₃ = fun t => stepUp (1 - mid₂₃) (-t) := by
            funext t; unfold φ₃ floerCut stepUp; congr 1; ring
          rw [heq, deriv_comp_neg]
        rw [h1, deriv_stepUp_zero_outside (by rcases hs with h | h <;> [right; left] <;> linarith), neg_zero]
      have hφ₂_d_eq : ∀ s : ℝ, deriv φ₂ s =
          deriv (fun t => floerCut (mid₁₂ - t)) s + deriv (fun t => floerCut (t - mid₂₃)) s := by
        intro s
        have hca : ContDiff ℝ ∞ (fun t => floerCut (mid₁₂ - t)) :=
          Real.smoothTransition.contDiff.comp ((contDiff_const.sub contDiff_id).sub contDiff_const)
        have hcb : ContDiff ℝ ∞ (fun t => floerCut (t - mid₂₃)) :=
          Real.smoothTransition.contDiff.comp ((contDiff_id.sub contDiff_const).sub contDiff_const)
        have hcd_a : DifferentiableAt ℝ (fun t => floerCut (mid₁₂ - t)) s :=
          (hca.differentiable (by simp)) s
        have hcd_b : DifferentiableAt ℝ (fun t => floerCut (t - mid₂₃)) s :=
          (hcb.differentiable (by simp)) s
        change deriv (fun t => floerCut (mid₁₂ - t) * floerCut (t - mid₂₃)) s = _
        rw [deriv_mul hcd_a hcd_b]
        have h1 : deriv (fun t => floerCut (mid₁₂ - t)) s * floerCut (s - mid₂₃) =
            deriv (fun t => floerCut (mid₁₂ - t)) s := by
          by_cases hs : mid₁₂ - 2 ≤ s ∧ s ≤ mid₁₂ - 1
          · have hfc : floerCut (s - mid₂₃) = 1 := Real.smoothTransition.one_of_one_le (by
              dsimp only [mid₁₂, mid₂₃] at hs ⊢; dsimp only [g₁₂, g₂₃] at hg12_R hg23_R
              linarith [Nat.cast_nonneg (α := ℝ) D.R₀])
            rw [hfc, mul_one]
          · have hd : deriv (fun t => floerCut (mid₁₂ - t)) s = 0 := by
              have h1' : deriv (fun t => floerCut (mid₁₂ - t)) s = -(deriv (stepUp (1 - mid₁₂)) (-s)) := by
                have heq : (fun t => floerCut (mid₁₂ - t)) = fun t => stepUp (1 - mid₁₂) (-t) := by
                  funext t; unfold floerCut stepUp; congr 1; ring
                rw [heq, deriv_comp_neg]
              have hor : s < mid₁₂ - 2 ∨ mid₁₂ - 1 < s := by by_contra h; push_neg at h; exact hs h
              rw [h1', deriv_stepUp_zero_outside (by rcases hor with h | h <;> [right; left] <;> linarith), neg_zero]
            rw [hd, zero_mul]
        have h2 : floerCut (mid₁₂ - s) * deriv (fun t => floerCut (t - mid₂₃)) s =
            deriv (fun t => floerCut (t - mid₂₃)) s := by
          by_cases hs : mid₂₃ + 1 ≤ s ∧ s ≤ mid₂₃ + 2
          · have hfc : floerCut (mid₁₂ - s) = 1 := Real.smoothTransition.one_of_one_le (by
              dsimp only [mid₁₂, mid₂₃] at hs ⊢; dsimp only [g₁₂, g₂₃] at hg12_R hg23_R
              linarith [Nat.cast_nonneg (α := ℝ) D.R₀])
            rw [hfc, one_mul]
          · have hd : deriv (fun t => floerCut (t - mid₂₃)) s = 0 := by
              have heq : (fun t => floerCut (t - mid₂₃)) = stepUp (mid₂₃ + 1) := by
                funext t; unfold floerCut stepUp; congr 1; ring
              have hor : s < mid₂₃ + 1 ∨ mid₂₃ + 2 < s := by by_contra h; push_neg at h; exact hs h
              rw [heq, deriv_stepUp_zero_outside (by rcases hor with h | h <;> [left; right] <;> linarith)]
            rw [hd, mul_zero]
        rw [h1, h2]
      have hφ₂_d0 : ∀ s : ℝ, (s < mid₂₃ + 1 ∨ mid₂₃ + 2 < s) → (s < mid₁₂ - 2 ∨ mid₁₂ - 1 < s) →
          deriv φ₂ s = 0 := fun s h23 h12 => by
        rw [hφ₂_d_eq s]
        have ha : deriv (fun t => floerCut (mid₁₂ - t)) s = 0 := by
          have h1' : deriv (fun t => floerCut (mid₁₂ - t)) s = -(deriv (stepUp (1 - mid₁₂)) (-s)) := by
            have heq : (fun t => floerCut (mid₁₂ - t)) = fun t => stepUp (1 - mid₁₂) (-t) := by
              funext t; unfold floerCut stepUp; congr 1; ring
            rw [heq, deriv_comp_neg]
          rw [h1', deriv_stepUp_zero_outside (by rcases h12 with h | h <;> [right; left] <;> linarith), neg_zero]
        have hb : deriv (fun t => floerCut (t - mid₂₃)) s = 0 := by
          have heq : (fun t => floerCut (t - mid₂₃)) = stepUp (mid₂₃ + 1) := by
            funext t; unfold floerCut stepUp; congr 1; ring
          rw [heq, deriv_stepUp_zero_outside (by rcases h23 with h | h <;> [left; right] <;> linarith)]
        rw [ha, hb, add_zero]
      -- Extract the three components of `ops.CutY y_res` via `ops.CutY_rep`
      obtain ⟨hcut1, hcut2, hcut3⟩ := ops.CutY_rep y_res (ηOp + ηM) hη_res_rel
      -- Component 1 norm bound
      have hnorm1 : ‖(ops.CutY y_res).1‖ ≤ E₁b i M_tail := by
        rw [A.P₁.mt.isRealization.norm_rep _ _ hcut1]
        have hae1 : AEEqOnPlane (fun z => chi1 c (z 1 + c.1) • (ηOp + ηM) (z + !₂[0, c.1]))
            (commForm x₁.raw (fun s => floerCut (s - (-g₁₂))) (ξ₁b i)) := by
          have hsh := (measurePreserving_add_right volume !₂[0, c.1]).quasiMeasurePreserving.ae hη_res_ae
          filter_upwards [hsh] with z hz
          rw [hz]
          dsimp only [c₁_f, c₂_f, c₃_f]
          have h1_c : (z + !₂[0, c.1]) 1 = z 1 + c.1 := rfl
          have hsh1 : (z + !₂[0, c.1]) - !₂[0, c.1] = z := add_sub_cancel_right z !₂[0, c.1]
          by_cases hs : mid₁₂ + 1 ≤ z 1 + c.1 ∧ z 1 + c.1 ≤ mid₁₂ + 2
          · have hchi : chi1 c (z 1 + c.1) = 1 := chi1_one_of_le c (by dsimp only [mid₁₂] at hs; linarith [hs.1])
            have hd2 : deriv φ₂ (z 1 + c.1) = 0 := hφ₂_d0 _
              (Or.inr (by dsimp only [mid₁₂, mid₂₃] at hs ⊢; dsimp only [g₁₂, g₂₃] at hg12_R hg23_R; linarith [Nat.cast_nonneg (α := ℝ) D.R₀]))
              (Or.inr (by linarith [hs.1]))
            have hd3 : deriv φ₃ (z 1 + c.1) = 0 := hφ₃_d0 _
              (Or.inr (by dsimp only [mid₁₂, mid₂₃] at hs ⊢; dsimp only [g₁₂, g₂₃] at hg12_R hg23_R; linarith [Nat.cast_nonneg (α := ℝ) D.R₀]))
            have hag := hAg₁ (z 1 + c.1) (by
              dsimp only [mid₁₂] at hs; dsimp only [g₁₂] at hg12_R; linarith [Nat.cast_nonneg (α := ℝ) D.R₀])
            have hJ : xτ.raw.path.J (z 1 + c.1) = x₁.raw.path.J (z 1) := by
              change (F.family.stage τ).path.J (z 1 + c.1) = D.m₁.stage.path.J (z 1)
              rw [hag.2.1]; congr 1; ring
            have hlift : xτ.raw.liftMap (z + !₂[0, c.1]) = x₁.raw.liftMap z := by
              change (F.family.stage τ).map.u (((z + !₂[0, c.1]) 0 : FloerTime), (z + !₂[0, c.1]) 1) =
                D.m₁.stage.map.u ((z 0 : FloerTime), z 1)
              have h0 : (z + !₂[0, c.1]) 0 = z 0 := by change z 0 + 0 = z 0; ring
              rw [h0, h1_c, hag.2.2]; congr 2; ring
            have hder : deriv φ₁ (z 1 + c.1) = deriv (fun s => floerCut (s - (-g₁₂))) (z 1) := by
              have hfun : (fun s => floerCut (s - (-g₁₂))) = fun s => φ₁ (s + c.1) := by
                funext s; unfold φ₁; congr 1; dsimp only [g₁₂, mid₁₂]; ring
              rw [hfun, deriv_comp_add_const]
            have hEndo : ((x₁.raw.path.J (z 1)).endo (xτ.raw.liftMap (z + !₂[0, c.1]))) (ξ₁b i z) =
                ((x₁.raw.path.J (z 1)).endo (x₁.raw.liftMap z)) (ξ₁b i z) :=
              congrArg (fun m : T.M => ((x₁.raw.path.J (z 1)).endo m) (ξ₁b i z)) hlift
            refine ContinuousLinearMap.ext fun v => ?_
            simp only [hchi, one_smul, ContinuousLinearMap.add_apply, commForm, h1_c, hsh1,
              hd2, hd3, hJ, hder, zero_div, zero_smul, ContinuousLinearMap.zero_apply, add_zero]
            exact congrArg (fun w : T.E =>
              ((deriv (fun s => floerCut (s - (-g₁₂))) (z 1) / 2) •
                ((EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).smulRight (ξ₁b i z) -
                  (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).smulRight w)) v) hEndo
          · have hor : z 1 + c.1 < mid₁₂ + 1 ∨ mid₁₂ + 2 < z 1 + c.1 := by
              by_contra h; push_neg at h; exact hs h
            have hd1 : deriv φ₁ (z 1 + c.1) = 0 := hφ₁_d0 _ hor
            have hd1' : deriv (fun s => floerCut (s - (-g₁₂))) (z 1) = 0 := by
              have hfun : (fun s => floerCut (s - (-g₁₂))) = fun s => φ₁ (s + c.1) := by
                funext s; unfold φ₁; congr 1; dsimp only [g₁₂, mid₁₂]; ring
              rw [hfun, deriv_comp_add_const]; exact hd1
            by_cases hchi0 : z 1 + c.1 ≤ mid₁₂ - 1 / 2
            · have hchi : chi1 c (z 1 + c.1) = 0 := chi1_zero_of_le c hchi0
              refine ContinuousLinearMap.ext fun v => ?_
              simp only [hchi, zero_smul, commForm, hd1', zero_div, ContinuousLinearMap.zero_apply]
              try exact (ContinuousLinearMap.zero_apply v).symm
            · have hgt : mid₁₂ - 1 / 2 < z 1 + c.1 := lt_of_not_ge hchi0
              have hd2 : deriv φ₂ (z 1 + c.1) = 0 := hφ₂_d0 _
                (Or.inr (by dsimp only [mid₁₂, mid₂₃] at hgt ⊢; dsimp only [g₁₂, g₂₃] at hg12_R hg23_R; linarith [Nat.cast_nonneg (α := ℝ) D.R₀]))
                (Or.inr (by linarith))
              have hd3 : deriv φ₃ (z 1 + c.1) = 0 := hφ₃_d0 _
                (Or.inr (by dsimp only [mid₁₂, mid₂₃] at hgt ⊢; dsimp only [g₁₂, g₂₃] at hg12_R hg23_R; linarith [Nat.cast_nonneg (α := ℝ) D.R₀]))
              refine ContinuousLinearMap.ext fun v => ?_
              simp only [commForm, h1_c, hd1, hd1', hd2, hd3, zero_div, zero_smul,
                ContinuousLinearMap.add_apply, ContinuousLinearMap.smul_apply,
                ContinuousLinearMap.zero_apply, add_zero, smul_zero]
              try exact (ContinuousLinearMap.zero_apply v).symm
        rw [targetNorm_congr_ae A.P₁.mt.choice hae1]
        have hu1 : (D.R₀ : ℝ) + 3 ≤ g₁₂ - 2 := by linarith [Nat.cast_nonneg (α := ℝ) D.R₀]
        have hbd1 := hE₁b_bd i (g₁₂ - 2) hu1 (fun s => floerCut (s - (-g₁₂)))
          (Real.smoothTransition.contDiff.comp ((contDiff_id.sub contDiff_const).sub contDiff_const))
          (fun t ht => by
            simp only [Bool.false_eq_true, ↓reduceIte] at ht
            have heq : (fun s => floerCut (s - (-g₁₂))) = stepUp (1 - g₁₂) := by
              funext s; unfold floerCut stepUp; congr 1; ring
            rw [heq]; exact deriv_stepUp_zero_outside (Or.inr (by linarith)))
          (hfc_pos (-g₁₂))
        exact hbd1.trans (hE₁b_anti i M_tail (g₁₂ - 2) hM_tail_ge (by linarith [hg12_tail]))
      -- Component 3 norm bound
      have hnorm3 : ‖(ops.CutY y_res).2.2‖ ≤ E₃b i M_tail := by
        rw [A.P₃.mt.isRealization.norm_rep _ _ hcut3]
        have hae3 : AEEqOnPlane (fun z => chi3 c (z 1 + c.2.2) • (ηOp + ηM) (z + !₂[0, c.2.2]))
            (commForm x₃.raw (fun s => floerCut (g₂₃ - s)) (ξ₃b i)) := by
          have hsh := (measurePreserving_add_right volume !₂[0, c.2.2]).quasiMeasurePreserving.ae hη_res_ae
          filter_upwards [hsh] with z hz
          rw [hz]
          dsimp only [c₁_f, c₂_f, c₃_f]
          have h1_c : (z + !₂[0, c.2.2]) 1 = z 1 + c.2.2 := rfl
          have hsh3 : (z + !₂[0, c.2.2]) - !₂[0, c.2.2] = z := add_sub_cancel_right z !₂[0, c.2.2]
          by_cases hs : mid₂₃ - 2 ≤ z 1 + c.2.2 ∧ z 1 + c.2.2 ≤ mid₂₃ - 1
          · have hchi : chi3 c (z 1 + c.2.2) = 1 := chi3_one_of_le c (by dsimp only [mid₂₃] at hs; linarith [hs.2])
            have hd1 : deriv φ₁ (z 1 + c.2.2) = 0 := hφ₁_d0 _
              (Or.inl (by dsimp only [mid₁₂, mid₂₃] at hs ⊢; dsimp only [g₁₂, g₂₃] at hg12_R hg23_R; linarith [Nat.cast_nonneg (α := ℝ) D.R₀]))
            have hd2 : deriv φ₂ (z 1 + c.2.2) = 0 := hφ₂_d0 _
              (Or.inl (by linarith [hs.2]))
              (Or.inl (by dsimp only [mid₁₂, mid₂₃] at hs ⊢; dsimp only [g₁₂, g₂₃] at hg12_R hg23_R; linarith [Nat.cast_nonneg (α := ℝ) D.R₀]))
            have hag := hAg₃ (z 1 + c.2.2) (by
              dsimp only [mid₂₃] at hs; dsimp only [g₂₃] at hg23_R; linarith [Nat.cast_nonneg (α := ℝ) D.R₀])
            have hJ : xτ.raw.path.J (z 1 + c.2.2) = x₃.raw.path.J (z 1) := by
              change (F.family.stage τ).path.J (z 1 + c.2.2) = D.m₃.stage.path.J (z 1)
              rw [hag.2.1]; congr 1; ring
            have hlift : xτ.raw.liftMap (z + !₂[0, c.2.2]) = x₃.raw.liftMap z := by
              change (F.family.stage τ).map.u (((z + !₂[0, c.2.2]) 0 : FloerTime), (z + !₂[0, c.2.2]) 1) =
                D.m₃.stage.map.u ((z 0 : FloerTime), z 1)
              have h0 : (z + !₂[0, c.2.2]) 0 = z 0 := by change z 0 + 0 = z 0; ring
              rw [h0, h1_c, hag.2.2]; congr 2; ring
            have hder : deriv φ₃ (z 1 + c.2.2) = deriv (fun s => floerCut (g₂₃ - s)) (z 1) := by
              have hfun : (fun s => floerCut (g₂₃ - s)) = fun s => φ₃ (s + c.2.2) := by
                funext s; unfold φ₃; congr 1; dsimp only [g₂₃, mid₂₃]; ring
              rw [hfun, deriv_comp_add_const]
            have hEndo : ((x₃.raw.path.J (z 1)).endo (xτ.raw.liftMap (z + !₂[0, c.2.2]))) (ξ₃b i z) =
                ((x₃.raw.path.J (z 1)).endo (x₃.raw.liftMap z)) (ξ₃b i z) :=
              congrArg (fun m : T.M => ((x₃.raw.path.J (z 1)).endo m) (ξ₃b i z)) hlift
            refine ContinuousLinearMap.ext fun v => ?_
            simp only [hchi, one_smul, ContinuousLinearMap.add_apply, commForm, h1_c, hsh3,
              hd1, hd2, hJ, hder, zero_div, zero_smul, ContinuousLinearMap.zero_apply, zero_add]
            exact congrArg (fun w : T.E =>
              ((deriv (fun s => floerCut (g₂₃ - s)) (z 1) / 2) •
                ((EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).smulRight (ξ₃b i z) -
                  (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).smulRight w)) v) hEndo
          · have hor : z 1 + c.2.2 < mid₂₃ - 2 ∨ mid₂₃ - 1 < z 1 + c.2.2 := by
              by_contra h; push_neg at h; exact hs h
            have hd3 : deriv φ₃ (z 1 + c.2.2) = 0 := hφ₃_d0 _ hor
            have hd3' : deriv (fun s => floerCut (g₂₃ - s)) (z 1) = 0 := by
              have hfun : (fun s => floerCut (g₂₃ - s)) = fun s => φ₃ (s + c.2.2) := by
                funext s; unfold φ₃; congr 1; dsimp only [g₂₃, mid₂₃]; ring
              rw [hfun, deriv_comp_add_const]; exact hd3
            by_cases hchi0 : mid₂₃ + 1 / 2 ≤ z 1 + c.2.2
            · have hchi : chi3 c (z 1 + c.2.2) = 0 := chi3_zero_of_le c hchi0
              refine ContinuousLinearMap.ext fun v => ?_
              simp only [hchi, zero_smul, commForm, hd3', zero_div, ContinuousLinearMap.zero_apply]
              try exact (ContinuousLinearMap.zero_apply v).symm
            · have hlt : z 1 + c.2.2 < mid₂₃ + 1 / 2 := lt_of_not_ge hchi0
              have hd1 : deriv φ₁ (z 1 + c.2.2) = 0 := hφ₁_d0 _
                (Or.inl (by dsimp only [mid₁₂, mid₂₃] at hlt ⊢; dsimp only [g₁₂, g₂₃] at hg12_R hg23_R; linarith [Nat.cast_nonneg (α := ℝ) D.R₀]))
              have hd2 : deriv φ₂ (z 1 + c.2.2) = 0 := hφ₂_d0 _
                (Or.inl (by linarith))
                (Or.inl (by dsimp only [mid₁₂, mid₂₃] at hlt ⊢; dsimp only [g₁₂, g₂₃] at hg12_R hg23_R; linarith [Nat.cast_nonneg (α := ℝ) D.R₀]))
              refine ContinuousLinearMap.ext fun v => ?_
              simp only [commForm, h1_c, hd1, hd2, hd3, hd3', zero_div, zero_smul,
                ContinuousLinearMap.add_apply, ContinuousLinearMap.smul_apply,
                ContinuousLinearMap.zero_apply, add_zero, smul_zero]
              try exact (ContinuousLinearMap.zero_apply v).symm
        rw [targetNorm_congr_ae A.P₃.mt.choice hae3]
        have hu3 : (D.R₀ : ℝ) + 3 ≤ g₂₃ - 2 := by linarith [Nat.cast_nonneg (α := ℝ) D.R₀]
        have hbd3 := hE₃b_bd i (g₂₃ - 2) hu3 (fun s => floerCut (g₂₃ - s))
          (Real.smoothTransition.contDiff.comp ((contDiff_const.sub contDiff_id).sub contDiff_const))
          (fun t ht => by
            simp only [↓reduceIte] at ht
            have h1' : deriv (fun s => floerCut (g₂₃ - s)) t = -(deriv (stepUp (1 - g₂₃)) (-t)) := by
              have heq : (fun s => floerCut (g₂₃ - s)) = fun s => stepUp (1 - g₂₃) (-s) := by
                funext s; unfold floerCut stepUp; congr 1; ring
              rw [heq, deriv_comp_neg]
            rw [h1', deriv_stepUp_zero_outside (Or.inr (by linarith)), neg_zero])
          (hfc_neg g₂₃)
        exact hbd3.trans (hE₃b_anti i M_tail (g₂₃ - 2) hM_tail_ge (by linarith [hg23_tail]))
      -- Component 2 norm bound (splits cleanly into `true` tail `[g₁₂ - 2, g₁₂ - 1]` and `false` tail `[-g₂₃ + 1, -g₂₃ + 2]`)
      have hnorm2 : ‖(ops.CutY y_res).2.1‖ ≤ E₂pb i M_tail + E₂nb i M_tail := by
        rw [A.P₂.mt.isRealization.norm_rep _ _ hcut2]
        let η₂p : FloerForms x₂.raw := commForm x₂.raw (fun s => floerCut (g₁₂ - s)) (ξ₂b i)
        let η₂n : FloerForms x₂.raw := commForm x₂.raw (fun s => floerCut (s - (-g₂₃))) (ξ₂b i)
        have hae2 : AEEqOnPlane (fun z => chi2 c (z 1 + c.2.1) • (ηOp + ηM) (z + !₂[0, c.2.1]))
            (fun z => η₂p z + η₂n z) := by
          have hsh := (measurePreserving_add_right volume !₂[0, c.2.1]).quasiMeasurePreserving.ae hη_res_ae
          filter_upwards [hsh] with z hz
          rw [hz]
          dsimp only [c₁_f, c₂_f, c₃_f]
          have h1_c : (z + !₂[0, c.2.1]) 1 = z 1 + c.2.1 := rfl
          have hsh2 : (z + !₂[0, c.2.1]) - !₂[0, c.2.1] = z := add_sub_cancel_right z !₂[0, c.2.1]
          have hder_split : deriv φ₂ (z 1 + c.2.1) =
              deriv (fun s => floerCut (g₁₂ - s)) (z 1) +
              deriv (fun s => floerCut (s - (-g₂₃))) (z 1) := by
            rw [hφ₂_d_eq (z 1 + c.2.1)]
            congr 1
            · have hfun : (fun s => floerCut (g₁₂ - s)) = fun s => floerCut (mid₁₂ - (s + c.2.1)) := by
                funext s; congr 1; dsimp only [g₁₂, mid₁₂]; ring
              rw [hfun, deriv_comp_add_const (fun t => floerCut (mid₁₂ - t)) c.2.1 (z 1)]
            · have hfun : (fun s => floerCut (s - (-g₂₃))) = fun s => floerCut ((s + c.2.1) - mid₂₃) := by
                funext s; congr 1; dsimp only [g₂₃, mid₂₃]; ring
              rw [hfun, deriv_comp_add_const (fun t => floerCut (t - mid₂₃)) c.2.1 (z 1)]
          by_cases hs : (mid₂₃ + 1 ≤ z 1 + c.2.1 ∧ z 1 + c.2.1 ≤ mid₂₃ + 2) ∨
                        (mid₁₂ - 2 ≤ z 1 + c.2.1 ∧ z 1 + c.2.1 ≤ mid₁₂ - 1)
          · have hchi : chi2 c (z 1 + c.2.1) = 1 := by
              rcases hs with h | h
              · exact chi2_one_of_mem c (by dsimp only [mid₂₃] at h; linarith [h.1]) (by
                  dsimp only [mid₁₂, mid₂₃] at h ⊢; dsimp only [g₁₂, g₂₃] at hg12_R hg23_R; linarith [Nat.cast_nonneg (α := ℝ) D.R₀])
              · exact chi2_one_of_mem c (by
                  dsimp only [mid₁₂, mid₂₃] at h ⊢; dsimp only [g₁₂, g₂₃] at hg12_R hg23_R; linarith [Nat.cast_nonneg (α := ℝ) D.R₀]) (by dsimp only [mid₁₂] at h; linarith [h.2])
            have hd1 : deriv φ₁ (z 1 + c.2.1) = 0 := hφ₁_d0 _ (Or.inl (by
              rcases hs with h | h
              · dsimp only [mid₁₂, mid₂₃] at h ⊢; dsimp only [g₁₂, g₂₃] at hg12_R hg23_R; linarith [Nat.cast_nonneg (α := ℝ) D.R₀]
              · linarith [h.2]))
            have hd3 : deriv φ₃ (z 1 + c.2.1) = 0 := hφ₃_d0 _ (Or.inr (by
              rcases hs with h | h
              · linarith [h.1]
              · dsimp only [mid₁₂, mid₂₃] at h ⊢; dsimp only [g₁₂, g₂₃] at hg12_R hg23_R; linarith [Nat.cast_nonneg (α := ℝ) D.R₀]))
            have hag := hAg₂ (z 1 + c.2.1) (by
              rcases hs with h | h
              · dsimp only [mid₂₃] at h; dsimp only [g₂₃] at hg23_R; linarith [Nat.cast_nonneg (α := ℝ) D.R₀]
              · dsimp only [mid₁₂] at h; dsimp only [g₁₂, g₂₃] at hg12_R hg23_R; linarith [Nat.cast_nonneg (α := ℝ) D.R₀]) (by
              rcases hs with h | h
              · dsimp only [mid₂₃] at h; dsimp only [g₁₂, g₂₃] at hg12_R hg23_R; linarith [Nat.cast_nonneg (α := ℝ) D.R₀]
              · dsimp only [mid₁₂] at h; dsimp only [g₁₂] at hg12_R; linarith [Nat.cast_nonneg (α := ℝ) D.R₀])
            have hJ : xτ.raw.path.J (z 1 + c.2.1) = x₂.raw.path.J (z 1) := by
              change (F.family.stage τ).path.J (z 1 + c.2.1) = D.m₂.stage.path.J (z 1)
              rw [hag.2.1]; congr 1; ring
            have hlift : xτ.raw.liftMap (z + !₂[0, c.2.1]) = x₂.raw.liftMap z := by
              change (F.family.stage τ).map.u (((z + !₂[0, c.2.1]) 0 : FloerTime), (z + !₂[0, c.2.1]) 1) =
                D.m₂.stage.map.u ((z 0 : FloerTime), z 1)
              have h0 : (z + !₂[0, c.2.1]) 0 = z 0 := by change z 0 + 0 = z 0; ring
              rw [h0, h1_c, hag.2.2]; congr 2; ring
            have hEndo : ((x₂.raw.path.J (z 1)).endo (xτ.raw.liftMap (z + !₂[0, c.2.1]))) (ξ₂b i z) =
                ((x₂.raw.path.J (z 1)).endo (x₂.raw.liftMap z)) (ξ₂b i z) :=
              congrArg (fun m : T.M => ((x₂.raw.path.J (z 1)).endo m) (ξ₂b i z)) hlift
            refine ContinuousLinearMap.ext fun v => ?_
            simp only [hchi, one_smul, ContinuousLinearMap.add_apply, η₂p, η₂n, commForm, h1_c,
              hsh2, hd1, hd3, hJ, hder_split, zero_div, zero_smul,
              ContinuousLinearMap.zero_apply, zero_add, add_zero, add_div, add_smul]
            exact congrArg (fun w : T.E =>
              ((deriv (fun s => floerCut (g₁₂ - s)) (z 1) / 2) •
                ((EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).smulRight (ξ₂b i z) -
                  (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).smulRight w)) v +
              ((deriv (fun s => floerCut (s - (-g₂₃))) (z 1) / 2) •
                ((EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).smulRight (ξ₂b i z) -
                  (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).smulRight w)) v) hEndo
          · push_neg at hs
            have h23 : z 1 + c.2.1 < mid₂₃ + 1 ∨ mid₂₃ + 2 < z 1 + c.2.1 := by
              by_cases h : z 1 + c.2.1 < mid₂₃ + 1
              · exact Or.inl h
              · exact Or.inr (hs.1 (le_of_not_lt h))
            have h12 : z 1 + c.2.1 < mid₁₂ - 2 ∨ mid₁₂ - 1 < z 1 + c.2.1 := by
              by_cases h : z 1 + c.2.1 < mid₁₂ - 2
              · exact Or.inl h
              · exact Or.inr (hs.2 (le_of_not_lt h))
            have hd2 : deriv φ₂ (z 1 + c.2.1) = 0 := hφ₂_d0 _ h23 h12
            have hd2p : deriv (fun s => floerCut (g₁₂ - s)) (z 1) = 0 := by
              have h1' : deriv (fun s => floerCut (g₁₂ - s)) (z 1) = -(deriv (stepUp (1 - g₁₂)) (-(z 1))) := by
                have heq : (fun s => floerCut (g₁₂ - s)) = fun s => stepUp (1 - g₁₂) (-s) := by
                  funext s; unfold floerCut stepUp; congr 1; ring
                rw [heq, deriv_comp_neg]
              rw [h1', deriv_stepUp_zero_outside (by
                dsimp only [mid₁₂] at h12; dsimp only [g₁₂]
                rcases h12 with h | h <;> [right; left] <;> linarith), neg_zero]
            have hd2n : deriv (fun s => floerCut (s - (-g₂₃))) (z 1) = 0 := by
              have heq : (fun s => floerCut (s - (-g₂₃))) = stepUp (1 - g₂₃) := by
                funext s; unfold floerCut stepUp; congr 1; ring
              rw [heq, deriv_stepUp_zero_outside (by
                dsimp only [mid₂₃] at h23; dsimp only [g₂₃]
                rcases h23 with h | h <;> [left; right] <;> linarith)]
            by_cases hchi0 : z 1 + c.2.1 ≤ mid₂₃ - 1 / 2 ∨ mid₁₂ + 1 / 2 ≤ z 1 + c.2.1
            · have hchi : chi2 c (z 1 + c.2.1) = 0 := by
                rcases hchi0 with h | h
                · exact chi2_zero_of_le c (by linarith [hgap₁₂, hgap₂₃, Nat.cast_nonneg (α := ℝ) D.R₀]) h
                · exact chi2_zero_of_ge c (by linarith [hgap₁₂, hgap₂₃, Nat.cast_nonneg (α := ℝ) D.R₀]) h
              refine ContinuousLinearMap.ext fun v => ?_
              simp only [hchi, zero_smul, ContinuousLinearMap.add_apply, η₂p, η₂n, commForm,
                hd2p, hd2n, zero_div, ContinuousLinearMap.zero_apply, add_zero]
              try exact (ContinuousLinearMap.zero_apply v).symm
            · push_neg at hchi0
              have hd1 : deriv φ₁ (z 1 + c.2.1) = 0 := hφ₁_d0 _ (Or.inl (by linarith [hchi0.2]))
              have hd3 : deriv φ₃ (z 1 + c.2.1) = 0 := hφ₃_d0 _ (Or.inr (by linarith [hchi0.1]))
              refine ContinuousLinearMap.ext fun v => ?_
              simp only [ContinuousLinearMap.add_apply, ContinuousLinearMap.smul_apply, η₂p, η₂n,
                commForm, h1_c, hd1, hd2, hd3, hd2p, hd2n, zero_div, zero_smul,
                ContinuousLinearMap.zero_apply, add_zero, smul_zero]
              try exact (ContinuousLinearMap.zero_apply v).symm
        rw [targetNorm_congr_ae A.P₂.mt.choice hae2]
        -- Since `η₂p` is supported in `[g₁₂ - 2, g₁₂ - 1]` and `η₂n` in `[-g₂₃ + 1, -g₂₃ + 2]`,
        -- `targetNorm (η₂p + η₂n) = targetNorm η₂p + targetNorm η₂n` directly!
        have hsplit_norm : A.P₂.mt.choice.targetNorm (fun z => η₂p z + η₂n z) =
            A.P₂.mt.choice.targetNorm η₂p + A.P₂.mt.choice.targetNorm η₂n := by
          rw [A.P₂.mt_choice]
          unfold FloerNormChoice.targetNorm FloerNormChoice.alongNorm
          have hzero_p : ∀ z : PlaneCoord, z 1 < g₁₂ - 2 → η₂p z = 0 := fun z hz => by
            have hd : deriv (fun s => floerCut (g₁₂ - s)) (z 1) = 0 := by
              have h1' : deriv (fun s => floerCut (g₁₂ - s)) (z 1) = -(deriv (stepUp (1 - g₁₂)) (-(z 1))) := by
                have heq : (fun s => floerCut (g₁₂ - s)) = fun s => stepUp (1 - g₁₂) (-s) := by
                  funext s; unfold floerCut stepUp; congr 1; ring
                rw [heq, deriv_comp_neg]
              rw [h1', deriv_stepUp_zero_outside (Or.inr (by linarith)), neg_zero]
            refine ContinuousLinearMap.ext fun v => ?_
            simp only [η₂p, commForm, hd, zero_div, zero_smul, ContinuousLinearMap.zero_apply]
          have hzero_n : ∀ z : PlaneCoord, -(g₂₃ - 2) < z 1 → η₂n z = 0 := fun z hz => by
            have hd : deriv (fun s => floerCut (s - (-g₂₃))) (z 1) = 0 := by
              have heq : (fun s => floerCut (s - (-g₂₃))) = stepUp (1 - g₂₃) := by
                funext s; unfold floerCut stepUp; congr 1; ring
              rw [heq, deriv_stepUp_zero_outside (Or.inr (by linarith))]
            refine ContinuousLinearMap.ext fun v => ?_
            simp only [η₂n, commForm, hd, zero_div, zero_smul, ContinuousLinearMap.zero_apply]
          have hp0_sum : ∀ d j, chartSobolevNormVec (A.P₂.c.patch j).region (x₂.raw.k - 1) 2
              ((A.P₂.c.patch j).expr (fun z => (η₂p z + η₂n z) (planeDir d))) = 0 := fun d j =>
            chartSobolevNormVec_zero_of_eq_zero (A.P₂.c.patch j).isOpen_region _ fun z hz => by
              have hb := abs_lt.mp (A.P₂.patch_bound j z hz)
              simp only [FloerPatch.expr, FloerPatch.vCoord]
              rw [hzero_p z (by linarith [hb.2, Nat.cast_nonneg (α := ℝ) D.R₀]),
                hzero_n z (by linarith [hb.1, Nat.cast_nonneg (α := ℝ) D.R₀])]
              simp only [ContinuousLinearMap.add_apply, ContinuousLinearMap.zero_apply, add_zero,
                map_zero]
          have hp0_p : ∀ d j, chartSobolevNormVec (A.P₂.c.patch j).region (x₂.raw.k - 1) 2
              ((A.P₂.c.patch j).expr (fun z => η₂p z (planeDir d))) = 0 := fun d j =>
            chartSobolevNormVec_zero_of_eq_zero (A.P₂.c.patch j).isOpen_region _ fun z hz => by
              have hb := abs_lt.mp (A.P₂.patch_bound j z hz)
              simp only [FloerPatch.expr, FloerPatch.vCoord]
              rw [hzero_p z (by linarith [hb.2, Nat.cast_nonneg (α := ℝ) D.R₀])]
              simp only [ContinuousLinearMap.zero_apply, map_zero]
          have hp0_n : ∀ d j, chartSobolevNormVec (A.P₂.c.patch j).region (x₂.raw.k - 1) 2
              ((A.P₂.c.patch j).expr (fun z => η₂n z (planeDir d))) = 0 := fun d j =>
            chartSobolevNormVec_zero_of_eq_zero (A.P₂.c.patch j).isOpen_region _ fun z hz => by
              have hb := abs_lt.mp (A.P₂.patch_bound j z hz)
              simp only [FloerPatch.expr, FloerPatch.vCoord]
              rw [hzero_n z (by linarith [hb.1, Nat.cast_nonneg (α := ℝ) D.R₀])]
              simp only [ContinuousLinearMap.zero_apply, map_zero]
          have ht_true : ∀ d,
              floerTailNorm (x₂.raw.k - 1) x₂.raw.δ A.P₂.c.cut
                (x₂.raw.tubeExpr true (A.P₂.c.tube true) (fun z => (η₂p z + η₂n z) (planeDir d))) =
              floerTailNorm (x₂.raw.k - 1) x₂.raw.δ A.P₂.c.cut
                (x₂.raw.tubeExpr true (A.P₂.c.tube true) (fun z => η₂p z (planeDir d))) := fun d =>
            (floerTailNorm_eq_of_eq_on fun y hy => by
              have hy1 : (D.R₀ : ℝ) + 1 < y 1 := by rw [← A.P₂.cut_eq]; exact hy
              have h1 : (reflectAt true y) 1 = y 1 := by simp [reflectAt]
              simp only [FloerCylinderInput.tubeExpr, ContinuousLinearMap.add_apply,
                hzero_n (reflectAt true y) (by rw [h1]; linarith [Nat.cast_nonneg (α := ℝ) D.R₀]),
                ContinuousLinearMap.zero_apply, add_zero]).2
          have ht_false : ∀ d,
              floerTailNorm (x₂.raw.k - 1) x₂.raw.δ A.P₂.c.cut
                (x₂.raw.tubeExpr false (A.P₂.c.tube false) (fun z => (η₂p z + η₂n z) (planeDir d))) =
              floerTailNorm (x₂.raw.k - 1) x₂.raw.δ A.P₂.c.cut
                (x₂.raw.tubeExpr false (A.P₂.c.tube false) (fun z => η₂n z (planeDir d))) := fun d =>
            (floerTailNorm_eq_of_eq_on fun y hy => by
              have hy1 : (D.R₀ : ℝ) + 1 < y 1 := by rw [← A.P₂.cut_eq]; exact hy
              have h1 : (reflectAt false y) 1 = -(y 1) := by simp [reflectAt, planeDir]; ring
              simp only [FloerCylinderInput.tubeExpr, ContinuousLinearMap.add_apply,
                hzero_p (reflectAt false y) (by rw [h1]; linarith [Nat.cast_nonneg (α := ℝ) D.R₀]),
                ContinuousLinearMap.zero_apply, zero_add]).2
          have ht_p_false : ∀ d,
              floerTailNorm (x₂.raw.k - 1) x₂.raw.δ A.P₂.c.cut
                (x₂.raw.tubeExpr false (A.P₂.c.tube false) (fun z => η₂p z (planeDir d))) = 0 := fun d =>
            (floerTailNorm_zero_of_eq_zero fun y hy => by
              have hy1 : (D.R₀ : ℝ) + 1 < y 1 := by rw [← A.P₂.cut_eq]; exact hy
              have h1 : (reflectAt false y) 1 = -(y 1) := by simp [reflectAt, planeDir]; ring
              simp only [FloerCylinderInput.tubeExpr,
                hzero_p (reflectAt false y) (by rw [h1]; linarith [Nat.cast_nonneg (α := ℝ) D.R₀]),
                ContinuousLinearMap.zero_apply, map_zero]).2
          have ht_n_true : ∀ d,
              floerTailNorm (x₂.raw.k - 1) x₂.raw.δ A.P₂.c.cut
                (x₂.raw.tubeExpr true (A.P₂.c.tube true) (fun z => η₂n z (planeDir d))) = 0 := fun d =>
            (floerTailNorm_zero_of_eq_zero fun y hy => by
              have hy1 : (D.R₀ : ℝ) + 1 < y 1 := by rw [← A.P₂.cut_eq]; exact hy
              have h1 : (reflectAt true y) 1 = y 1 := by simp [reflectAt]
              simp only [FloerCylinderInput.tubeExpr,
                hzero_n (reflectAt true y) (by rw [h1]; linarith [Nat.cast_nonneg (α := ℝ) D.R₀]),
                ContinuousLinearMap.zero_apply, map_zero]).2
          rw [← Finset.sum_add_distrib]
          refine Finset.sum_congr rfl fun d _ => ?_
          dsimp only [x₂] at hp0_sum hp0_p hp0_n ht_true ht_false ht_p_false ht_n_true
          simp only [hp0_sum, hp0_p, hp0_n, Finset.sum_const_zero, zero_add, Fintype.sum_bool,
            ht_true, ht_false, ht_p_false, ht_n_true, add_zero, zero_add]
        rw [hsplit_norm]
        have hbd2p := hE₂pb_bd i (g₁₂ - 2) (by linarith [Nat.cast_nonneg (α := ℝ) D.R₀])
          (fun s => floerCut (g₁₂ - s))
          (Real.smoothTransition.contDiff.comp ((contDiff_const.sub contDiff_id).sub contDiff_const))
          (fun t ht => by
            simp only [↓reduceIte] at ht
            have h1' : deriv (fun s => floerCut (g₁₂ - s)) t = -(deriv (stepUp (1 - g₁₂)) (-t)) := by
              have heq : (fun s => floerCut (g₁₂ - s)) = fun s => stepUp (1 - g₁₂) (-s) := by
                funext s; unfold floerCut stepUp; congr 1; ring
              rw [heq, deriv_comp_neg]
            rw [h1', deriv_stepUp_zero_outside (Or.inr (by linarith)), neg_zero])
          (hfc_neg g₁₂)
        have hbd2n := hE₂nb_bd i (g₂₃ - 2) (by linarith [Nat.cast_nonneg (α := ℝ) D.R₀])
          (fun s => floerCut (s - (-g₂₃)))
          (Real.smoothTransition.contDiff.comp ((contDiff_id.sub contDiff_const).sub contDiff_const))
          (fun t ht => by
            simp only [Bool.false_eq_true, ↓reduceIte] at ht
            have heq : (fun s => floerCut (s - (-g₂₃))) = stepUp (1 - g₂₃) := by
              funext s; unfold floerCut stepUp; congr 1; ring
            rw [heq]; exact deriv_stepUp_zero_outside (Or.inr (by linarith)))
          (hfc_pos (-g₂₃))
        exact add_le_add
          (hbd2p.trans (hE₂pb_anti i M_tail (g₁₂ - 2) hM_tail_ge (by linarith [hg12_tail])))
          (hbd2n.trans (hE₂nb_anti i M_tail (g₂₃ - 2) hM_tail_ge (by linarith [hg23_tail])))
      -- Combine the 3 component norms via the product `max` norm on `A.Z`
      change ‖ops.CutY y_res‖ ≤ _
      rw [Prod.norm_def, Prod.norm_def]
      have h1nn := hE₁b_nn i M_tail
      have h2pnn := hE₂pb_nn i M_tail
      have h2nnn := hE₂nb_nn i M_tail
      have h3nn := hE₃b_nn i M_tail
      exact max_le (by linarith) (max_le (by linarith) (by linarith))
    -- Expand `x` in the orthonormal basis `b` and bound `‖resMap x‖`
    let coeff : Fin d → ℝ := fun i => b.repr ⟨x⟩ i
    have hrepr : (⟨x⟩ : KerWrap D.K) = ∑ i : Fin d, coeff i • b i := (b.sum_repr ⟨x⟩).symm
    have hx_eq : x = ∑ i : Fin d, coeff i • (b i).val := by
      simpa only [kerWrapEquiv, LinearEquiv.coe_mk, map_sum, _root_.map_smul] using
        congrArg (kerWrapEquiv D.K) hrepr
    have hnorm_sq : (tripleL2Norm D x) ^ 2 = ∑ i : Fin d, (coeff i) ^ 2 := by
      rw [← hinnerK_self x]
      change @inner ℝ (KerWrap D.K) _ ⟨x⟩ ⟨x⟩ = _
      rw [real_inner_self_eq_norm_sq, ← b.repr.norm_map ⟨x⟩, EuclideanSpace.norm_eq,
        Real.sq_sqrt (Finset.sum_nonneg fun _ _ => sq_nonneg _)]
      refine Finset.sum_congr rfl fun i _ => ?_
      simp only [Real.norm_eq_abs, sq_abs, coeff]
    have hci_le : ∀ i : Fin d, |coeff i| ≤ tripleL2Norm D x := fun i => by
      have hsq : (coeff i) ^ 2 ≤ (tripleL2Norm D x) ^ 2 := by
        rw [hnorm_sq]
        exact Finset.single_le_sum (f := fun j => (coeff j) ^ 2)
          (fun j _ => sq_nonneg (coeff j)) (Finset.mem_univ i)
      have hnn : 0 ≤ tripleL2Norm D x := Real.sqrt_nonneg _
      nlinarith [sq_abs (coeff i), abs_nonneg (coeff i)]
    have hres_norm : ‖resMap x‖ ≤ E_tot M_tail * tripleL2Norm D x := by
      calc ‖resMap x‖ = ‖∑ i : Fin d, coeff i • resMap (b i).val‖ := by
            conv_lhs => rw [hx_eq, map_sum]
            congr 1; refine Finset.sum_congr rfl fun i _ => _root_.map_smul resMap (coeff i) (b i).val
        _ ≤ ∑ i : Fin d, ‖coeff i • resMap (b i).val‖ := norm_sum_le _ _
        _ = ∑ i : Fin d, |coeff i| * ‖resMap (b i).val‖ := by
            refine Finset.sum_congr rfl fun i _ => by rw [norm_smul, Real.norm_eq_abs]
        _ ≤ ∑ i : Fin d, tripleL2Norm D x * (E₁b i M_tail + (E₂pb i M_tail + E₂nb i M_tail) + E₃b i M_tail) :=
            Finset.sum_le_sum fun i _ => mul_le_mul (hci_le i) (hbasis_bd i) (norm_nonneg _) (Real.sqrt_nonneg _)
        _ = E_tot M_tail * tripleL2Norm D x := by
            rw [← Finset.mul_sum, mul_comm]
    -- Solve `(D_τ ⊕ M_τ) w_sol = (D_τ ⊕ M_τ) (F.G τ x)` using `tripleOps_surj_and_sol`
    obtain ⟨w_sol, hw_eq, hw_l2⟩ := tripleOps_surj_and_sol A F τ ops hEZ
      (F.family.Ψ τ (stabilizedValue (F.path τ).val (F.M τ).toLinearMap (F.G τ x)))
    have hw_val : stabilizedValue (F.path τ).val (F.M τ).toLinearMap w_sol =
        stabilizedValue (F.path τ).val (F.M τ).toLinearMap (F.G τ x) :=
      (F.family.Ψ τ).injective hw_eq
    let z : stabilizedKernel (F.path τ).val (F.M τ).toLinearMap :=
      ⟨F.G τ x - w_sol, by
        rw [LinearMap.mem_ker, map_sub, hw_val, sub_self]⟩
    refine ⟨z, ?_⟩
    have hdiff : F.G τ x - z.val = w_sol := by dsimp only [z]; abel
    rw [hdiff]
    calc gluedL2Norm (F.inner τ) w_sol
        ≤ 2 * A.C_D * ‖resMap x‖ := hw_l2
      _ ≤ 2 * A.C_D * (E_tot M_tail * tripleL2Norm D x) :=
          mul_le_mul_of_nonneg_left hres_norm (mul_nonneg (by norm_num) A.C_D_nonneg)
      _ = (2 * A.C_D * E_tot M_tail) * tripleL2Norm D x := by ring
      _ ≤ (1 / 4 : ℝ) * tripleL2Norm D x :=
          mul_le_mul_of_nonneg_right hM_tail_bd (Real.sqrt_nonneg _)

end KernelResidualAndMain

end ImplicitAtlas.Impl.Full.XP.Completion.FredholmAnalysis.HoferGluing.Associativity.TripleLinear

end
