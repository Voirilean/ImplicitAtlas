import Mathlib
import ImplicitAtlas.Specs.Full.EL.SectionExpTransport
import ImplicitAtlas.Specs.Full.EL.SectionBanach
import ImplicitAtlas.Impl.Full.EL.SobolevSectionsBanach.Algebra
import ImplicitAtlas.Impl.Full.XP.Completion.FredholmAnalysis.SectionExp.Comp.Basic
import ImplicitAtlas.Impl.Full.XP.Completion.FredholmAnalysis.SectionExp.Mult.Basic

/-!
# Smooth Nemytskii operators on the Banach spaces of maps, `kp > 2`

Palais 1968 §9 and Pardon B.1.  Every class of maps has a continuous representative, the set of
maps with values in an open set is open, and composition with a smooth map is smooth.  The
derivative of `N_Φ` at `x` is `h ↦ ∑ j, (N_{∂_j Φ} x) · h_j`, so smoothness follows by induction
on the order of differentiability, uniformly in `Φ`.
-/

noncomputable section

namespace ImplicitAtlas.Impl.Full.XP.Completion.FredholmAnalysis.SectionExp.Nem

open MeasureTheory Set Filter Metric
open scoped ENNReal Topology ContDiff
open ImplicitAtlas.Full.EL ImplicitAtlas.Full.EL.ExpSections
open ImplicitAtlas.Impl.Full.XP.TerminalAnalysis.RecoveredFredholm.LocalChart (localChartAnalysis)
open ImplicitAtlas.Impl.Full.XP.TerminalAnalysis.RecoveredFredholm.SectionAtlas.LocalTargets
  (sectionsLocalOnTargets)
open ImplicitAtlas.Full.EL.Impl.SobolevSectionsBanach.Algebra (sectionAlgebraFacts)

set_option synthInstance.maxHeartbeats 400000
set_option maxHeartbeats 1000000

/-! ### Parametric integrals and the Taylor remainder -/

section Parametric

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]

theorem contDiff_weighted (n : ℕ) : ∀ (F : Type) [NormedAddCommGroup F] [NormedSpace ℝ F]
    [CompleteSpace F] (G : E → F), ContDiff ℝ ∞ G → HasCompactSupport G →
    ∀ w : ℝ → ℝ, Continuous w →
    ContDiff ℝ n (fun z : E × E => ∫ t in (0:ℝ)..1, w t • G (z.1 + t • z.2)) := by
  have hcont : ∀ (F : Type) [NormedAddCommGroup F] [NormedSpace ℝ F]
      [CompleteSpace F] (G : E → F), Continuous G → ∀ w : ℝ → ℝ, Continuous w →
      Continuous (fun z : E × E => ∫ t in (0:ℝ)..1, w t • G (z.1 + t • z.2)) := by
    intro F _ _ _ G hG w hw
    apply intervalIntegral.continuous_parametric_intervalIntegral_of_continuous'
    have h1 : Continuous (fun q : (E × E) × ℝ => q.1.1 + q.2 • q.1.2) :=
      (continuous_fst.comp continuous_fst).add
        (continuous_snd.smul (continuous_snd.comp continuous_fst))
    exact (hw.comp continuous_snd).smul (hG.comp h1)
  induction n with
  | zero =>
    intro F _ _ _ G hG _ w hw
    rw [Nat.cast_zero, contDiff_zero]
    exact hcont F G hG.continuous w hw
  | succ n ih =>
    intro F _ _ _ G hG hGc w hw
    have hD : ContDiff ℝ ∞ (fderiv ℝ G) := hG.fderiv_right (by exact_mod_cast le_rfl)
    have hDc : HasCompactSupport (fderiv ℝ G) := hGc.fderiv ℝ
    obtain ⟨M, hM⟩ := hDc.exists_bound_of_continuous hD.continuous
    have hM0 : 0 ≤ M := (norm_nonneg _).trans (hM 0)
    set L : ℝ → (E × E) →L[ℝ] E := fun t =>
      ContinuousLinearMap.fst ℝ E E + t • ContinuousLinearMap.snd ℝ E E with hLdef
    have hLcont : Continuous L := continuous_const.add (continuous_id.smul continuous_const)
    have hLnorm : ∀ t ∈ Set.uIoc (0:ℝ) 1, ‖L t‖ ≤ 2 := by
      intro t ht
      rw [Set.uIoc_of_le (zero_le_one' ℝ)] at ht
      refine (norm_add_le _ _).trans ?_
      have h2 : ‖t • ContinuousLinearMap.snd ℝ E E‖ ≤ 1 := by
        refine (ContinuousLinearMap.opNorm_smul_le t _).trans ?_
        rw [Real.norm_eq_abs, abs_of_pos ht.1]
        exact mul_le_one₀ ht.2 (norm_nonneg _) (ContinuousLinearMap.norm_snd_le _ _ _)
      have h1 := ContinuousLinearMap.norm_fst_le ℝ E E
      linarith
    have hint : ∀ z : E × E, Continuous (fun t : ℝ => z.1 + t • z.2) := fun z =>
      continuous_const.add (continuous_id.smul continuous_const)
    have hF' : ∀ z : E × E, Continuous
        (fun t : ℝ => w t • (fderiv ℝ G (z.1 + t • z.2)).comp (L t)) := fun z =>
      hw.smul ((hD.continuous.comp (hint z)).clm_comp hLcont)
    have hfd : ∀ z₀ : E × E, HasFDerivAt
        (fun z : E × E => ∫ t in (0:ℝ)..1, w t • G (z.1 + t • z.2))
        (∫ t in (0:ℝ)..1, w t • (fderiv ℝ G (z₀.1 + t • z₀.2)).comp (L t)) z₀ := by
      intro z₀
      apply intervalIntegral.hasFDerivAt_integral_of_dominated_of_fderiv_le
        (F := fun (z : E × E) (t : ℝ) => w t • G (z.1 + t • z.2))
        (F' := fun (z : E × E) (t : ℝ) => w t • (fderiv ℝ G (z.1 + t • z.2)).comp (L t))
        (bound := fun t => |w t| * (M * 2)) (ε := 1) one_pos
      · exact Eventually.of_forall fun z =>
          (hw.smul (hG.continuous.comp (hint z))).aestronglyMeasurable
      · exact (hw.smul (hG.continuous.comp (hint z₀))).intervalIntegrable _ _
      · exact (hF' z₀).aestronglyMeasurable
      · refine Eventually.of_forall fun t ht z _ => ?_
        refine (ContinuousLinearMap.opNorm_smul_le (w t) _).trans ?_
        rw [Real.norm_eq_abs]
        refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg _)
        exact (ContinuousLinearMap.opNorm_comp_le _ _).trans
          (mul_le_mul (hM _) (hLnorm t ht) (norm_nonneg _) hM0)
      · exact (hw.abs.mul continuous_const).intervalIntegrable _ _
      · refine Eventually.of_forall fun t _ z _ => ?_
        have hA : HasFDerivAt (fun z : E × E => z.1 + t • z.2) (L t) z :=
          (hasFDerivAt_fst).add ((hasFDerivAt_snd).const_smul t)
        exact ((hG.differentiable (by exact_mod_cast le_top) _).hasFDerivAt.comp z hA).const_smul
          (w t)
    have hfderiv : fderiv ℝ (fun z : E × E => ∫ t in (0:ℝ)..1, w t • G (z.1 + t • z.2)) =
        fun z =>
          (ContinuousLinearMap.compL ℝ (E × E) E F).flip (ContinuousLinearMap.fst ℝ E E)
              (∫ t in (0:ℝ)..1, w t • fderiv ℝ G (z.1 + t • z.2)) +
          (ContinuousLinearMap.compL ℝ (E × E) E F).flip (ContinuousLinearMap.snd ℝ E E)
              (∫ t in (0:ℝ)..1, (t * w t) • fderiv ℝ G (z.1 + t • z.2)) := by
      funext z
      rw [(hfd z).fderiv]
      have i1 : IntervalIntegrable (fun t => w t • fderiv ℝ G (z.1 + t • z.2)) volume 0 1 :=
        (hw.smul (hD.continuous.comp (hint z))).intervalIntegrable _ _
      have i2 : IntervalIntegrable (fun t => (t * w t) • fderiv ℝ G (z.1 + t • z.2))
          volume 0 1 :=
        ((continuous_id.mul hw).smul (hD.continuous.comp (hint z))).intervalIntegrable _ _
      rw [← ContinuousLinearMap.intervalIntegral_comp_comm _ i1,
        ← ContinuousLinearMap.intervalIntegral_comp_comm _ i2,
        ← intervalIntegral.integral_add]
      · refine intervalIntegral.integral_congr fun t _ => ?_
        refine ContinuousLinearMap.ext fun v => ?_
        simp only [ContinuousLinearMap.flip_apply, ContinuousLinearMap.compL_apply,
          ContinuousLinearMap.smul_apply, ContinuousLinearMap.comp_apply,
          ContinuousLinearMap.add_apply, hLdef, ContinuousLinearMap.coe_fst',
          ContinuousLinearMap.coe_snd', map_add]
        rw [smul_add, ContinuousLinearMap.map_smul, smul_smul, mul_comm (w t) t]
      · exact ((ContinuousLinearMap.compL ℝ (E × E) E F).flip
          (ContinuousLinearMap.fst ℝ E E)).continuous.comp
          (hw.smul (hD.continuous.comp (hint z))) |>.intervalIntegrable _ _
      · exact ((ContinuousLinearMap.compL ℝ (E × E) E F).flip
          (ContinuousLinearMap.snd ℝ E E)).continuous.comp
          ((continuous_id.mul hw).smul (hD.continuous.comp (hint z))) |>.intervalIntegrable _ _
    rw [Nat.cast_succ, contDiff_succ_iff_fderiv]
    refine ⟨fun z => (hfd z).differentiableAt, fun h => absurd h (WithTop.natCast_ne_top n), ?_⟩
    rw [hfderiv]
    exact (((ContinuousLinearMap.compL ℝ (E × E) E F).flip
          (ContinuousLinearMap.fst ℝ E E)).contDiff.comp (ih (E →L[ℝ] F) _ hD hDc w hw)).add
      (((ContinuousLinearMap.compL ℝ (E × E) E F).flip
          (ContinuousLinearMap.snd ℝ E E)).contDiff.comp
        (ih (E →L[ℝ] F) _ hD hDc (fun t => t * w t) (continuous_id.mul hw)))

end Parametric

section Taylor

variable {κ μ : Type} [Fintype κ] [DecidableEq κ] [Fintype μ]

theorem sum_single (v : κ → ℝ) : ∑ i, v i • (Pi.single i 1 : κ → ℝ) = v := by
  conv_rhs => rw [← Finset.univ_sum_single v]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [← Pi.single_smul, smul_eq_mul, mul_one]

/-- The second partial derivative. -/
def D2 (Φ : (κ → ℝ) → (μ → ℝ)) (i j : κ) (z : κ → ℝ) : μ → ℝ :=
  fderiv ℝ (fderiv ℝ Φ) z (Pi.single i 1) (Pi.single j 1)

/-- The integral remainder coefficient. -/
def rem (Φ : (κ → ℝ) → (μ → ℝ)) (i j : κ) (q : (κ → ℝ) × (κ → ℝ)) : μ → ℝ :=
  ∫ t in (0:ℝ)..1, (1 - t) • D2 Φ i j (q.1 + t • q.2)

theorem contDiff_rem {Φ : (κ → ℝ) → (μ → ℝ)} (hΦ : ContDiff ℝ ∞ Φ) (hc : HasCompactSupport Φ)
    (i j : κ) : ContDiff ℝ ∞ (rem Φ i j) := by
  have h1 : ContDiff ℝ ∞ (fderiv ℝ Φ) := hΦ.fderiv_right (by exact_mod_cast le_rfl)
  have h2 : ContDiff ℝ ∞ (fderiv ℝ (fderiv ℝ Φ)) := h1.fderiv_right (by exact_mod_cast le_rfl)
  have hD : ContDiff ℝ ∞ (D2 Φ i j) := (h2.clm_apply contDiff_const).clm_apply contDiff_const
  have hDc : HasCompactSupport (D2 Φ i j) :=
    ((hc.fderiv ℝ).fderiv ℝ).comp_left
      (g := fun L : (κ → ℝ) →L[ℝ] (κ → ℝ) →L[ℝ] (μ → ℝ) => L (Pi.single i 1) (Pi.single j 1))
      (by simp)
  exact contDiff_infty.mpr fun n =>
    contDiff_weighted n (μ → ℝ) (D2 Φ i j) hD hDc (fun t => 1 - t)
      (continuous_const.sub continuous_id)

theorem taylor {Φ : (κ → ℝ) → (μ → ℝ)} (hΦ : ContDiff ℝ ∞ Φ) (z v : κ → ℝ) :
    Φ (z + v) - Φ z - fderiv ℝ Φ z v = ∑ i, ∑ j, (v i * v j) • rem Φ i j (z, v) := by
  have h1 : ContDiff ℝ ∞ (fderiv ℝ Φ) := hΦ.fderiv_right (by exact_mod_cast le_rfl)
  have h2 : ContDiff ℝ ∞ (fderiv ℝ (fderiv ℝ Φ)) := h1.fderiv_right (by exact_mod_cast le_rfl)
  have hline : ∀ t : ℝ, HasDerivAt (fun t : ℝ => z + t • v) v t := by
    intro t
    have h := ((hasDerivAt_id t).smul_const v).const_add z
    rwa [one_smul] at h
  have hg : ∀ t : ℝ, HasDerivAt
      (fun t : ℝ => Φ (z + t • v) + (1 - t) • fderiv ℝ Φ (z + t • v) v)
      ((1 - t) • fderiv ℝ (fderiv ℝ Φ) (z + t • v) v v) t := by
    intro t
    have a : HasDerivAt (fun t : ℝ => Φ (z + t • v)) (fderiv ℝ Φ (z + t • v) v) t :=
      (hΦ.differentiable (by exact_mod_cast le_top) _).hasFDerivAt.comp_hasDerivAt t (hline t)
    have b : HasDerivAt (fun t : ℝ => fderiv ℝ Φ (z + t • v))
        (fderiv ℝ (fderiv ℝ Φ) (z + t • v) v) t :=
      (h1.differentiable (by exact_mod_cast le_top) _).hasFDerivAt.comp_hasDerivAt t (hline t)
    have c : HasDerivAt (fun t : ℝ => fderiv ℝ Φ (z + t • v) v)
        (fderiv ℝ (fderiv ℝ Φ) (z + t • v) v v) t := by
      have h := b.clm_apply (hasDerivAt_const t v)
      simpa using h
    have d : HasDerivAt (fun t : ℝ => 1 - t) (-1) t := (hasDerivAt_id t).const_sub 1
    have e := a.add (d.smul c)
    have key : fderiv ℝ Φ (z + t • v) v +
        ((1 - t) • fderiv ℝ (fderiv ℝ Φ) (z + t • v) v v +
          (-1 : ℝ) • fderiv ℝ Φ (z + t • v) v) =
        (1 - t) • fderiv ℝ (fderiv ℝ Φ) (z + t • v) v v := by
      rw [neg_one_smul]
      abel
    rw [key] at e
    exact e
  have hcont : Continuous (fun t : ℝ => z + t • v) :=
    continuous_const.add (continuous_id.smul continuous_const)
  have hint : IntervalIntegrable
      (fun t : ℝ => (1 - t) • fderiv ℝ (fderiv ℝ Φ) (z + t • v) v v) volume 0 1 :=
    ((continuous_const.sub continuous_id).smul
      (((h2.continuous.comp hcont).clm_apply continuous_const).clm_apply
        continuous_const)).intervalIntegrable _ _
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t _ => hg t) hint
  have hlhs : Φ (z + v) - Φ z - fderiv ℝ Φ z v =
      ∫ t in (0:ℝ)..1, (1 - t) • fderiv ℝ (fderiv ℝ Φ) (z + t • v) v v := by
    rw [hftc]
    simp only [one_smul, sub_self, zero_smul, add_zero, sub_zero]
    abel
  have hexp : ∀ w : κ → ℝ, fderiv ℝ (fderiv ℝ Φ) w v v =
      ∑ i, ∑ j, (v i * v j) • D2 Φ i j w := by
    intro w
    have h : ∀ L : (κ → ℝ) →L[ℝ] (κ → ℝ) →L[ℝ] (μ → ℝ),
        L v v = ∑ i, ∑ j, (v i * v j) • L (Pi.single i 1) (Pi.single j 1) := by
      intro L
      calc L v v = L (∑ i, v i • (Pi.single i 1 : κ → ℝ))
            (∑ j, v j • (Pi.single j 1 : κ → ℝ)) := by rw [sum_single]
        _ = _ := by
          rw [map_sum L, ContinuousLinearMap.sum_apply]
          refine Finset.sum_congr rfl fun i _ => ?_
          rw [ContinuousLinearMap.map_smul L, ContinuousLinearMap.smul_apply,
            map_sum (L (Pi.single i 1)), Finset.smul_sum]
          refine Finset.sum_congr rfl fun j _ => ?_
          rw [ContinuousLinearMap.map_smul, smul_smul]
    exact h _
  have hterm : ∀ i j : κ, IntervalIntegrable
      (fun t : ℝ => (v i * v j) • ((1 - t) • D2 Φ i j (z + t • v))) volume 0 1 := by
    intro i j
    exact (continuous_const.smul ((continuous_const.sub continuous_id).smul
      (((h2.continuous.comp hcont).clm_apply continuous_const).clm_apply
        continuous_const))).intervalIntegrable _ _
  rw [hlhs]
  have hcongr : (∫ t in (0:ℝ)..1, (1 - t) • fderiv ℝ (fderiv ℝ Φ) (z + t • v) v v) =
      ∫ t in (0:ℝ)..1, ∑ i, ∑ j, (v i * v j) • ((1 - t) • D2 Φ i j (z + t • v)) := by
    refine intervalIntegral.integral_congr fun t _ => ?_
    simp only [hexp, Finset.smul_sum]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    rw [smul_comm]
  rw [hcongr, intervalIntegral.integral_finset_sum]
  · refine Finset.sum_congr rfl fun i _ => ?_
    rw [intervalIntegral.integral_finset_sum]
    · refine Finset.sum_congr rfl fun j _ => ?_
      rw [intervalIntegral.integral_smul]
      rfl
    · exact fun j _ => hterm i j
  · intro i _
    have h := IntervalIntegrable.sum (μ := volume) (a := (0:ℝ)) (b := 1) Finset.univ
      (f := fun j => fun t : ℝ => (v i * v j) • ((1 - t) • D2 Φ i j (z + t • v)))
      (fun j _ => hterm i j)
    have hfun : (∑ j : κ, fun t : ℝ => (v i * v j) • ((1 - t) • D2 Φ i j (z + t • v))) =
        fun t : ℝ => ∑ j, (v i * v j) • ((1 - t) • D2 Φ i j (z + t • v)) := by
      funext t
      rw [Finset.sum_apply]
    rwa [hfun] at h

end Taylor

/-! ### Representatives on the chart targets -/

section Charts

variable {Surf A : Type} [TopologicalSpace Surf] {S : ChartSystem Surf A}

/-- The overlap of two charts, in the coordinates of the first. -/
abbrev dom (S : ChartSystem Surf A) (a b : A) : Set PlaneCoord :=
  ((S.chart a).symm.trans (S.chart b)).source

/-- The change of coordinates. -/
abbrev phi (S : ChartSystem Surf A) (a b : A) (y : PlaneCoord) : PlaneCoord :=
  S.chart b ((S.chart a).symm y)

theorem mem_dom {a b : A} {y : PlaneCoord} (hy : y ∈ dom S a b) :
    y ∈ (S.chart a).target ∧ (S.chart a).symm y ∈ (S.chart b).source := by
  rw [dom, PartialEquiv.trans_source, PartialEquiv.symm_source] at hy
  exact hy

theorem mem_dom_iff {a b : A} {y : PlaneCoord} :
    y ∈ dom S a b ↔ y ∈ (S.chart a).target ∧ (S.chart a).symm y ∈ (S.chart b).source := by
  rw [dom, PartialEquiv.trans_source, PartialEquiv.symm_source]
  rfl

theorem phi_mem {a b : A} {y : PlaneCoord} (hy : y ∈ dom S a b) :
    phi S a b y ∈ (S.chart b).target := (S.chart b).map_source (mem_dom hy).2

theorem phi_mem_dom {a b : A} {y : PlaneCoord} (hy : y ∈ dom S a b) :
    phi S a b y ∈ dom S b a := by
  refine mem_dom_iff.mpr ⟨phi_mem hy, ?_⟩
  rw [phi, (S.chart b).left_inv (mem_dom hy).2]
  exact (S.chart a).map_target (mem_dom hy).1

theorem phi_phi {a b : A} {y : PlaneCoord} (hy : y ∈ dom S a b) :
    phi S b a (phi S a b y) = y := by
  unfold phi
  rw [(S.chart b).left_inv (mem_dom hy).2, (S.chart a).right_inv (mem_dom hy).1]

variable {κ : Type} [Fintype κ] [DecidableEq κ]

theorem atlasAny (hS : SmoothNormalizedAtlas S (coordBundle S κ)) (ι : Type) [Fintype ι]
    [DecidableEq ι] : SmoothNormalizedAtlas S (coordBundle S ι) :=
  ⟨hS.1, fun a b => ⟨(hS.2 a b).1, fun r => by
    show ContDiffOn ℝ r (fun _ : PlaneCoord => fun i j => (1 : Matrix ι ι ℝ) i j) _
    exact contDiffOn_const⟩⟩

variable {ι : Type} [Fintype ι] [DecidableEq ι] (hS : SmoothNormalizedAtlas S (coordBundle S κ))

include hS in
theorem isOpen_dom (a b : A) : IsOpen (dom S a b) := by
  have h : dom S a b = (S.chart a).target ∩ (S.chart a).symm ⁻¹' (S.chart b).source := by
    ext y
    exact mem_dom_iff
  rw [h]
  exact (hS.1 a).2.2.isOpen_inter_preimage (S.isOpen_target a) (hS.1 b).1

include hS in
theorem continuousOn_phi (a b : A) : ContinuousOn (phi S a b) (dom S a b) :=
  ((hS.2 a b).1 0).continuousOn

include hS in
theorem differentiableOn_phi (a b : A) : DifferentiableOn ℝ (phi S a b) (dom S a b) :=
  ((hS.2 a b).1 1).differentiableOn (by norm_num)

theorem core_subset_target (a : A) : S.core a ⊆ (S.chart a).target :=
  subset_closure.trans (S.relCompact_core a).2

/-- Continuous on every chart target and a Sobolev section. -/
def IsRep (S : ChartSystem Surf A) (ι : Type) [Fintype ι] [DecidableEq ι] (k : ℕ) (p : ℝ≥0∞)
    (t : SectionFamily A ι) : Prop :=
  t ∈ sobolevSections S (coordBundle S ι) k p ∧ ∀ a, ContinuousOn (t a) (S.chart a).target

variable {k : ℕ} {p : ℝ≥0∞}

theorem eqOn_of_ae {Y : Type} [TopologicalSpace Y] [T2Space Y] {f g : PlaneCoord → Y}
    {U : Set PlaneCoord} (hU : IsOpen U) (h : f =ᵐ[volume.restrict U] g) (hf : ContinuousOn f U)
    (hg : ContinuousOn g U) : EqOn f g U :=
  Measure.eqOn_open_of_ae_eq h hU hf hg

include hS in
/-- Continuous representatives are compatible at every point of the overlaps. -/
theorem compat {t : SectionFamily A ι} (ht : IsRep S ι k p t) (a b : A) (y : PlaneCoord)
    (hy : y ∈ dom S a b) : t b (phi S a b y) = t a y := by
  have h : (fun y => t b (phi S a b y)) =ᵐ[volume.restrict (dom S a b)] t a := by
    filter_upwards [ht.1.1 a b] with z hz
    rw [hz]
    exact Matrix.one_mulVec _
  refine eqOn_of_ae (isOpen_dom hS a b) h ?_ ?_ hy
  · exact (ht.2 b).comp (continuousOn_phi hS a b) (fun z hz => phi_mem hz)
  · exact (ht.2 a).mono (fun z hz => (mem_dom hz).1)

include hS in
/-- Membership in `W^{k,p}` only depends on the values on the chart targets. -/
theorem mem_congr (hp : IsSobolevExponent p) {t t' : SectionFamily A ι}
    (ht : t ∈ sobolevSections S (coordBundle S ι) k p)
    (h : ∀ a, t' a =ᵐ[volume.restrict (S.chart a).target] t a)
    (hb : ∀ a b, (fun y => t' b (phi S a b y)) =ᵐ[volume.restrict (dom S a b)]
      (fun y => t b (phi S a b y))) :
    t' ∈ sobolevSections S (coordBundle S ι) k p := by
  refine ⟨fun a b => ?_, fun a i => ?_⟩
  · have h1 : t' a =ᵐ[volume.restrict (dom S a b)] t a :=
      (h a).filter_mono (ae_mono (Measure.restrict_mono (fun z hz => (mem_dom hz).1) le_rfl))
    filter_upwards [ht.1 a b, h1, hb a b] with y hy e1 e2
    change t' b (phi S a b y) = Matrix.mulVec _ (t' a y)
    rw [e2, e1]
    exact hy
  · have h1 : (fun y => t a y i) =ᵐ[volume.restrict (S.core a)] (fun y => t' a y i) := by
      refine ((h a).filter_mono
        (ae_mono (Measure.restrict_mono (core_subset_target a) le_rfl))).mono fun y hy => ?_
      exact (congrFun hy i).symm
    exact (((localChartAnalysis.2.2.2.1 (S.core a) (S.isOpen_core a) k p hp).2.1 _ _ h1)
      (ht.2 a i)).1

include hS in
theorem mem_congr_eqOn (hp : IsSobolevExponent p) {t t' : SectionFamily A ι}
    (ht : t ∈ sobolevSections S (coordBundle S ι) k p)
    (h : ∀ a, EqOn (t' a) (t a) (S.chart a).target) :
    t' ∈ sobolevSections S (coordBundle S ι) k p := by
  refine mem_congr hS hp ht (fun a => ?_) (fun a b => ?_)
  · filter_upwards [ae_restrict_mem (S.isOpen_target a).measurableSet] with y hy
    exact h a hy
  · filter_upwards [ae_restrict_mem (isOpen_dom hS a b).measurableSet] with y hy
    exact h b (phi_mem hy)

/-- Local continuous representatives glue. -/
theorem glue {U : Set PlaneCoord} (hU : IsOpen U) (f : PlaneCoord → ℝ)
    (h : ∀ V, IsOpen V → IsChartRelCompact V U →
      ∃ g, ContinuousOn g V ∧ f =ᵐ[volume.restrict V] g) :
    ∃ F, ContinuousOn F U ∧ f =ᵐ[volume.restrict U] F := by
  classical
  have hr : ∀ y : U, ∃ r : ℝ, 0 < r ∧ closedBall (y : PlaneCoord) r ⊆ U := fun y =>
    nhds_basis_closedBall.mem_iff.mp (hU.mem_nhds y.2)
  choose r hr0 hrU using hr
  set B : U → Set PlaneCoord := fun y => ball (y : PlaneCoord) (r y) with hBdef
  have hBU : ∀ y, B y ⊆ U := fun y => ball_subset_closedBall.trans (hrU y)
  have hBrel : ∀ y, IsChartRelCompact (B y) U := fun y =>
    ⟨(isCompact_closedBall _ _).of_isClosed_subset isClosed_closure closure_ball_subset_closedBall,
      closure_ball_subset_closedBall.trans (hrU y)⟩
  have hg := fun y : U => h (B y) isOpen_ball (hBrel y)
  choose g hgc hgf using hg
  set F : PlaneCoord → ℝ := fun z => if hz : z ∈ U then g ⟨z, hz⟩ z else 0 with hFdef
  have key : ∀ y : U, EqOn F (g y) (B y) := by
    intro y z hz
    have hzU : z ∈ U := hBU y hz
    have hF : F z = g ⟨z, hzU⟩ z := dif_pos hzU
    rw [hF]
    have hzz : z ∈ B ⟨z, hzU⟩ := mem_ball_self (hr0 _)
    have h1 : f =ᵐ[volume.restrict (B ⟨z, hzU⟩ ∩ B y)] g ⟨z, hzU⟩ :=
      (hgf _).filter_mono (ae_mono (Measure.restrict_mono inter_subset_left le_rfl))
    have h2 : f =ᵐ[volume.restrict (B ⟨z, hzU⟩ ∩ B y)] g y :=
      (hgf _).filter_mono (ae_mono (Measure.restrict_mono inter_subset_right le_rfl))
    exact eqOn_of_ae (isOpen_ball.inter isOpen_ball) (h1.symm.trans h2)
      ((hgc _).mono inter_subset_left) ((hgc _).mono inter_subset_right) ⟨hzz, hz⟩
  refine ⟨F, fun z hz => ?_, ?_⟩
  · have hzz : z ∈ B ⟨z, hz⟩ := mem_ball_self (hr0 _)
    have h1 : ContinuousAt (g ⟨z, hz⟩) z := (hgc _).continuousAt (isOpen_ball.mem_nhds hzz)
    refine (h1.congr ?_).continuousWithinAt
    exact ((key ⟨z, hz⟩).eventuallyEq_of_mem (isOpen_ball.mem_nhds hzz)).symm
  · obtain ⟨T, hT, hTU⟩ := TopologicalSpace.isOpen_iUnion_countable B (fun _ => isOpen_ball)
    have hcover : U ⊆ ⋃ y ∈ T, B y := by
      rw [hTU]
      intro z hz
      exact mem_iUnion.mpr ⟨⟨z, hz⟩, mem_ball_self (hr0 _)⟩
    have hae : f =ᵐ[volume.restrict (⋃ y ∈ T, B y)] F := by
      refine (ae_restrict_biUnion_iff B hT _).mpr fun y _ => ?_
      filter_upwards [hgf y, ae_restrict_mem (isOpen_ball (x := (y : PlaneCoord)) (ε := r y)).measurableSet]
        with z e hz
      rw [e, key y hz]
    exact hae.filter_mono (ae_mono (Measure.restrict_mono hcover le_rfl))

variable [Fintype A]

include hS in
theorem exists_rep (hp : IsSobolevExponent p) (hk : ChartSobolevPointwiseCondition k 0 p)
    {s : SectionFamily A ι} (hs : s ∈ sobolevSections S (coordBundle S ι) k p) :
    ∃ t, IsRep S ι k p t ∧ SameSectionAE S s t := by
  have hcomp : ∀ (a : A) (i : ι), ∃ F, ContinuousOn F (S.chart a).target ∧
      (fun y => s a y i) =ᵐ[volume.restrict (S.chart a).target] F := by
    intro a i
    refine glue (S.isOpen_target a) _ fun V hV hVrel => ?_
    have hloc := sectionsLocalOnTargets S (coordBundle S ι) (atlasAny hS ι) k p hp hs a i V hV hVrel
    obtain ⟨g, hg, hfg⟩ := chartEmbedding_of_local localChartAnalysis V hV k 0 p hp hk _ hloc
    exact ⟨g, hg.continuousOn, hfg⟩
  choose F hF hsF using hcomp
  set t : SectionFamily A ι := fun a y i => F a i y with htdef
  have hae : ∀ a, t a =ᵐ[volume.restrict (S.chart a).target] s a := by
    intro a
    have h : ∀ᵐ y ∂volume.restrict (S.chart a).target, ∀ i, s a y i = F a i y :=
      ae_all_iff.mpr fun i => hsF a i
    filter_upwards [h] with y hy
    funext i
    exact (hy i).symm
  have hcont : ∀ a, ContinuousOn (t a) (S.chart a).target := fun a =>
    continuousOn_pi.mpr fun i => hF a i
  have hmem : t ∈ sobolevSections S (coordBundle S ι) k p := by
    refine mem_congr hS hp hs hae fun a b => ?_
    have hN : volume {z | z ∈ (S.chart b).target ∧ t b z ≠ s b z} = 0 := by
      have h := hae b
      rw [Filter.EventuallyEq, ae_restrict_iff' (S.isOpen_target b).measurableSet, ae_iff] at h
      refine measure_mono_null ?_ h
      intro z hz hc
      exact hz.2 (hc hz.1)
    have hN' : volume (dom S b a ∩ {z | z ∈ (S.chart b).target ∧ t b z ≠ s b z}) = 0 :=
      measure_mono_null inter_subset_right hN
    have himg : volume (phi S b a ''
        (dom S b a ∩ {z | z ∈ (S.chart b).target ∧ t b z ≠ s b z})) = 0 :=
      addHaar_image_eq_zero_of_differentiableOn_of_addHaar_eq_zero volume
        ((differentiableOn_phi hS b a).mono inter_subset_left) hN'
    rw [Filter.EventuallyEq, ae_restrict_iff' (isOpen_dom hS a b).measurableSet, ae_iff]
    refine measure_mono_null ?_ himg
    intro y hy
    rw [mem_setOf_eq, Classical.not_imp] at hy
    obtain ⟨hyd, hne⟩ := hy
    exact ⟨phi S a b y, ⟨phi_mem_dom hyd, phi_mem hyd, hne⟩, phi_phi hyd⟩
  exact ⟨t, ⟨hmem, hcont⟩, fun a => (hae a).symm⟩

include hS in
/-- The values on the whole chart targets are controlled by the norm. -/
theorem sup_bound (ι : Type) [Fintype ι] [DecidableEq ι] (hp : IsSobolevExponent p)
    (hk : ChartSobolevPointwiseCondition k 0 p) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ t : SectionFamily A ι, IsRep S ι k p t →
      ∀ a, ∀ y ∈ (S.chart a).target, ‖t a y‖ ≤ C * sobolevNorm S k p t := by
  have thick : ∀ a : A, ∃ δ : ℝ, 0 < δ ∧
      cthickening δ (closure (S.core a)) ⊆ (S.chart a).target := fun a =>
    (S.relCompact_core a).1.exists_cthickening_subset_open (S.isOpen_target a)
      (S.relCompact_core a).2
  choose δ hδ hδs using thick
  set U : A → Set PlaneCoord := fun a => thickening (δ a) (closure (S.core a)) with hUdef
  have hU : ∀ a, IsOpen (U a) := fun a => isOpen_thickening
  have hUc : ∀ a, closure (U a) ⊆ cthickening (δ a) (closure (S.core a)) := fun a =>
    closure_thickening_subset_cthickening _ _
  have hUrel : ∀ a, IsChartRelCompact (U a) (S.chart a).target := fun a =>
    ⟨((S.relCompact_core a).1.cthickening).of_isClosed_subset isClosed_closure (hUc a),
      (hUc a).trans (hδs a)⟩
  have hUt : ∀ a, U a ⊆ (S.chart a).target := fun a => subset_closure.trans (hUrel a).2
  have hVU : ∀ a, IsChartRelCompact (S.core a) (U a) := fun a =>
    ⟨(S.relCompact_core a).1, self_subset_thickening (hδ a) _⟩
  obtain ⟨C1, hC1, hloc⟩ :=
    ImplicitAtlas.Impl.Full.XP.Completion.FredholmAnalysis.SectionExp.Mult.local_bound
      S (coordBundle S ι) (atlasAny hS ι) k p hp U hU hUrel
  have hint : ∀ a, ∃ C : ℝ, 0 < C ∧ ∀ F : PlaneCoord → ℝ, IsChartSobolev (U a) k p F →
      ContDiffOn ℝ (0:ℕ) F (U a) → ∀ x ∈ closure (S.core a),
        ‖F x‖ ≤ C * chartSobolevNorm (U a) k p F := by
    intro a
    obtain ⟨C, hC, h⟩ := (localChartAnalysis.2.2.2.1 (U a) (hU a) k p hp).2.2 0 hk
      (S.core a) (S.isOpen_core a) (hVU a)
    exact ⟨C, hC, fun F hF hFc x hx => (h F hF hFc x hx).1⟩
  choose C2 hC2 h2 using hint
  refine ⟨∑ a, C2 a * C1, Finset.sum_nonneg fun a _ => mul_nonneg (hC2 a).le hC1.le, ?_⟩
  intro t ht a y hy
  have hN : 0 ≤ sobolevNorm S k p t :=
    Finset.sum_nonneg fun a _ => Finset.sum_nonneg fun i _ => ENNReal.toReal_nonneg
  have hcore : ∀ b, ∀ z ∈ closure (S.core b), ‖t b z‖ ≤ (∑ a, C2 a * C1) * sobolevNorm S k p t := by
    intro b z hz
    have hb : ‖t b z‖ ≤ C2 b * C1 * sobolevNorm S k p t := by
      refine (pi_norm_le_iff_of_nonneg (mul_nonneg (mul_nonneg (hC2 b).le hC1.le) hN)).mpr
        fun i => ?_
      have hcont : ContinuousOn (fun w => t b w i) (U b) :=
        ((continuous_apply i).comp_continuousOn (ht.2 b)).mono (hUt b)
      have h := h2 b _ (hloc t ht.1 b i).1 (contDiffOn_zero.mpr hcont) z hz
      refine h.trans ?_
      rw [mul_assoc]
      exact mul_le_mul_of_nonneg_left (hloc t ht.1 b i).2 (hC2 b).le
    refine hb.trans (mul_le_mul_of_nonneg_right ?_ hN)
    exact Finset.single_le_sum (f := fun a => C2 a * C1)
      (fun a _ => mul_nonneg (hC2 a).le hC1.le) (Finset.mem_univ b)
  have hx : (S.chart a).symm y ∈ (S.chart a).source := (S.chart a).map_target hy
  obtain ⟨b, hb, hbc⟩ := S.core_cover ((S.chart a).symm y)
  have hyd : y ∈ dom S a b := mem_dom_iff.mpr ⟨hy, hb⟩
  rw [← compat hS ht a b y hyd]
  exact hcore b _ (subset_closure hbc)

include hS in
/-- Composition with a globally smooth map, uniformly on bounded sets. -/
theorem comp_est {ν : Type} [Fintype ν] [DecidableEq ν] (hp : IsSobolevExponent p)
    (hk : ChartSobolevPointwiseCondition k 0 p) (Ψ : (ι → ℝ) → (ν → ℝ)) (hΨ : ContDiff ℝ ∞ Ψ)
    (R M : ℝ) :
    ∃ C : ℝ, ∀ t : SectionFamily A ι, IsRep S ι k p t →
      (∀ a, ∀ y ∈ (S.chart a).target, ‖t a y‖ ≤ R) → sobolevNorm S k p t ≤ M →
      IsRep S ν k p (fun a y => Ψ (t a y)) ∧
        sobolevNorm S k p (fun a y => Ψ (t a y)) ≤ C := by
  have thick : ∀ a : A, ∃ δ : ℝ, 0 < δ ∧
      cthickening δ (closure (S.core a)) ⊆ (S.chart a).target := fun a =>
    (S.relCompact_core a).1.exists_cthickening_subset_open (S.isOpen_target a)
      (S.relCompact_core a).2
  choose δ hδ hδs using thick
  set U : A → Set PlaneCoord := fun a => thickening (δ a) (closure (S.core a)) with hUdef
  have hU : ∀ a, IsOpen (U a) := fun a => isOpen_thickening
  have hUc : ∀ a, closure (U a) ⊆ cthickening (δ a) (closure (S.core a)) := fun a =>
    closure_thickening_subset_cthickening _ _
  have hUcpt : ∀ a, IsCompact (closure (U a)) := fun a =>
    ((S.relCompact_core a).1.cthickening).of_isClosed_subset isClosed_closure (hUc a)
  have hUrel : ∀ a, IsChartRelCompact (U a) (S.chart a).target := fun a =>
    ⟨hUcpt a, (hUc a).trans (hδs a)⟩
  have hUt : ∀ a, U a ⊆ (S.chart a).target := fun a => subset_closure.trans (hUrel a).2
  have hVU : ∀ a, IsChartRelCompact (S.core a) (U a) := fun a =>
    ⟨(S.relCompact_core a).1, self_subset_thickening (hδ a) _⟩
  obtain ⟨C1, hC1, hloc⟩ :=
    ImplicitAtlas.Impl.Full.XP.Completion.FredholmAnalysis.SectionExp.Mult.local_bound
      S (coordBundle S ι) (atlasAny hS ι) k p hp U hU hUrel
  have hcomp : ∀ (a : A) (c : ν), ∃ C : ℝ, ∀ z : PlaneCoord → ι → ℝ,
      ContinuousOn z (U a) → (∀ y ∈ U a, (y, z y) ∈ closure (U a) ×ˢ closedBall (0 : ι → ℝ) R) →
      (∀ i, IsChartSobolev (U a) k p (fun y => z y i)) →
      (∀ i, chartSobolevNorm (U a) k p (fun y => z y i) ≤ C1 * M) →
      IsChartSobolev (S.core a) k p (fun y => Ψ (z y) c) ∧
        chartSobolevNorm (S.core a) k p (fun y => Ψ (z y) c) ≤ C := by
    intro a c
    refine ImplicitAtlas.Impl.Full.XP.Completion.FredholmAnalysis.SectionExp.Comp.comp_bound
      (U a) (S.core a) (hU a) (S.isOpen_core a) (hVU a) ι Set.univ isOpen_univ
      (fun q => Ψ q.2 c) (fun r => ?_) (closure (U a) ×ˢ closedBall (0 : ι → ℝ) R)
      ((hUcpt a).prod (isCompact_closedBall _ _)) (subset_univ _) k p hp hk (C1 * M)
    exact ((contDiff_pi.mp (hΨ.of_le (by exact_mod_cast le_top) : ContDiff ℝ r Ψ) c).comp
      contDiff_snd).contDiffOn
  choose C hC using hcomp
  refine ⟨∑ a, ∑ c, C a c, fun t ht hR hM => ?_⟩
  have h : ∀ (a : A) (c : ν), IsChartSobolev (S.core a) k p (fun y => Ψ (t a y) c) ∧
      chartSobolevNorm (S.core a) k p (fun y => Ψ (t a y) c) ≤ C a c := by
    intro a c
    refine hC a c (t a) ((ht.2 a).mono (hUt a)) (fun y hy => ⟨subset_closure hy, ?_⟩)
      (fun i => (hloc t ht.1 a i).1) (fun i => (hloc t ht.1 a i).2.trans
        (mul_le_mul_of_nonneg_left hM hC1.le))
    rw [mem_closedBall_zero_iff]
    exact hR a y (hUt a hy)
  refine ⟨⟨⟨fun a b => ?_, fun a c => (h a c).1⟩, fun a => ?_⟩,
    Finset.sum_le_sum fun a _ => Finset.sum_le_sum fun c _ => (h a c).2⟩
  · filter_upwards [ae_restrict_mem (isOpen_dom hS a b).measurableSet] with y hy
    change Ψ (t b (phi S a b y)) = Matrix.mulVec (1 : Matrix ν ν ℝ) (Ψ (t a y))
    rw [Matrix.one_mulVec, compat hS ht a b y hy]
  · exact hΨ.continuous.comp_continuousOn (ht.2 a)

include hS in
/-- The product of a map with a component of another map. -/
theorem mul_est [T2Space Surf] [CompactSpace Surf] {ν : Type} [Fintype ν] [DecidableEq ν]
    (hp : IsSobolevExponent p) (hk : ChartSobolevPointwiseCondition k 0 p) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (g : SectionFamily A ν) (h : SectionFamily A κ),
      IsRep S ν k p g → IsRep S κ k p h → ∀ j : κ,
      IsRep S ν k p (fun a y c => g a y c * h a y j) ∧
        sobolevNorm S k p (fun a y c => g a y c * h a y j) ≤
          C * sobolevNorm S k p g * sobolevNorm S k p h := by
  obtain ⟨C, hC, hm⟩ :=
    ImplicitAtlas.Impl.Full.XP.Completion.FredholmAnalysis.SectionExp.Mult.mult_bound
      Surf A ν κ S (coordBundle S κ) hS k p hp hk
  refine ⟨∑ _a : A, ∑ _c : ν, C, Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => hC,
    fun g h hg hh j => ⟨⟨⟨fun a b => ?_, fun a c => (hm g h hg.1 hh.1 a c j).1⟩,
      fun a => ?_⟩, ?_⟩⟩
  · filter_upwards [ae_restrict_mem (isOpen_dom hS a b).measurableSet] with y hy
    change (fun c => g b (phi S a b y) c * h b (phi S a b y) j) =
      Matrix.mulVec (1 : Matrix ν ν ℝ) (fun c => g a y c * h a y j)
    rw [Matrix.one_mulVec, compat hS hg a b y hy, compat hS hh a b y hy]
  · exact continuousOn_pi.mpr fun c =>
      ((continuous_apply c).comp_continuousOn (hg.2 a)).mul
        ((continuous_apply j).comp_continuousOn (hh.2 a))
  · unfold sobolevNorm chartSobolevNormVec
    rw [Finset.sum_mul, Finset.sum_mul]
    refine Finset.sum_le_sum fun a _ => ?_
    rw [Finset.sum_mul, Finset.sum_mul]
    exact Finset.sum_le_sum fun c _ => (hm g h hg.1 hh.1 a c j).2

end Charts

/-! ### The Banach spaces -/

section Spaces

variable {Surf A : Type} [TopologicalSpace Surf] [Fintype A] {S : ChartSystem Surf A}
  {κ : Type} [Fintype κ] [DecidableEq κ] (hS : SmoothNormalizedAtlas S (coordBundle S κ))
  {k : ℕ} {p : ℝ≥0∞} (hp : IsSobolevExponent p) (hk : ChartSobolevPointwiseCondition k 0 p)
  {ι : Type} [Fintype ι] [DecidableEq ι]

include hS hp hk in
theorem exists_classRep (x : MapSpace S ι k p) :
    ∃ t : SectionFamily A ι, ∃ h : IsRep S ι k p t,
      sectionClass S (coordBundle S ι) k p ⟨t, h.1⟩ = x := by
  obtain ⟨s, hs⟩ := exists_sectionClass x
  obtain ⟨t, ht, hst⟩ := exists_rep hS hp hk s.2
  refine ⟨t, ht, ?_⟩
  rw [← hs]
  exact (sectionClass_eq_iff S (coordBundle S ι) k p _ _).mpr fun a => (hst a).symm

/-- A chosen continuous representative. -/
def rep (x : MapSpace S ι k p) : SectionFamily A ι := (exists_classRep hS hp hk x).choose

theorem rep_isRep (x : MapSpace S ι k p) : IsRep S ι k p (rep hS hp hk x) :=
  (exists_classRep hS hp hk x).choose_spec.choose

theorem rep_class (x : MapSpace S ι k p) :
    sectionClass S (coordBundle S ι) k p ⟨rep hS hp hk x, (rep_isRep hS hp hk x).1⟩ = x :=
  (exists_classRep hS hp hk x).choose_spec.choose_spec

include hS in
theorem rep_eqOn {x : MapSpace S ι k p} {t : SectionFamily A ι} (ht : IsRep S ι k p t)
    (h : sectionClass S (coordBundle S ι) k p ⟨t, ht.1⟩ = x) (a : A) :
    EqOn (rep hS hp hk x a) (t a) (S.chart a).target := by
  have h1 := (sectionClass_eq_iff S (coordBundle S ι) k p _ _).mp
    ((rep_class hS hp hk x).trans h.symm) a
  exact eqOn_of_ae (S.isOpen_target a) h1 ((rep_isRep hS hp hk x).2 a) (ht.2 a)

theorem continuousRep_iff {x : MapSpace S ι k p} {s : SectionFamily A ι} :
    ContinuousRep x s ↔ ∃ h : IsRep S ι k p s,
      sectionClass S (coordBundle S ι) k p ⟨s, h.1⟩ = x := by
  constructor
  · rintro ⟨⟨h, e⟩, hc⟩
    exact ⟨⟨h, hc⟩, e⟩
  · rintro ⟨h, e⟩
    exact ⟨⟨h.1, e⟩, h.2⟩

theorem continuousRep_rep (x : MapSpace S ι k p) : ContinuousRep x (rep hS hp hk x) :=
  (continuousRep_iff).mpr ⟨rep_isRep hS hp hk x, rep_class hS hp hk x⟩

variable [NormedAddCommGroup (MapSpace S ι k p)] [NormedSpace ℝ (MapSpace S ι k p)]
  (hR : RealizesSectionNorm S (coordBundle S ι) k p)

include hR in
theorem norm_rep (x : MapSpace S ι k p) : ‖x‖ = sobolevNorm S k p (rep hS hp hk x) := by
  conv_lhs => rw [← rep_class hS hp hk x]
  exact hR.2.1 _

include hR in
theorem norm_class {t : SectionFamily A ι} (ht : t ∈ sobolevSections S (coordBundle S ι) k p) :
    ‖sectionClass S (coordBundle S ι) k p ⟨t, ht⟩‖ = sobolevNorm S k p t := hR.2.1 _

include hR in
theorem rep_add (x y : MapSpace S ι k p) (a : A) (z : PlaneCoord) (hz : z ∈ (S.chart a).target) :
    rep hS hp hk (x + y) a z = rep hS hp hk x a z + rep hS hp hk y a z := by
  have hm := (sectionAlgebraFacts S (coordBundle S ι) k p hp).1.2.1 _ (rep_isRep hS hp hk x).1
    _ (rep_isRep hS hp hk y).1
  have ht : IsRep S ι k p (rep hS hp hk x + rep hS hp hk y) :=
    ⟨hm, fun b => ((rep_isRep hS hp hk x).2 b).add ((rep_isRep hS hp hk y).2 b)⟩
  have h := hR.2.2.1 ⟨_, (rep_isRep hS hp hk x).1⟩ ⟨_, (rep_isRep hS hp hk y).1⟩ ⟨_, hm⟩ rfl
  rw [rep_class, rep_class] at h
  exact rep_eqOn hS hp hk ht h.symm a hz

include hR in
theorem rep_smul (c : ℝ) (x : MapSpace S ι k p) (a : A) (z : PlaneCoord)
    (hz : z ∈ (S.chart a).target) :
    rep hS hp hk (c • x) a z = c • rep hS hp hk x a z := by
  have hm := (sectionAlgebraFacts S (coordBundle S ι) k p hp).1.2.2 c _ (rep_isRep hS hp hk x).1
  have ht : IsRep S ι k p (c • rep hS hp hk x) :=
    ⟨hm, fun b => ((rep_isRep hS hp hk x).2 b).const_smul c⟩
  have h := hR.2.2.2 c ⟨_, (rep_isRep hS hp hk x).1⟩ ⟨_, hm⟩ rfl
  rw [rep_class] at h
  exact rep_eqOn hS hp hk ht h.symm a hz

include hR in
theorem rep_sub (x y : MapSpace S ι k p) (a : A) (z : PlaneCoord) (hz : z ∈ (S.chart a).target) :
    rep hS hp hk (x - y) a z = rep hS hp hk x a z - rep hS hp hk y a z := by
  have h := rep_add hS hp hk hR (x - y) y a z hz
  rw [sub_add_cancel] at h
  rw [h, add_sub_cancel_right]

theorem ext_rep {x y : MapSpace S ι k p}
    (h : ∀ a, ∀ z ∈ (S.chart a).target, rep hS hp hk x a z = rep hS hp hk y a z) : x = y := by
  rw [← rep_class hS hp hk x, ← rep_class hS hp hk y]
  refine (sectionClass_eq_iff S (coordBundle S ι) k p _ _).mpr fun a => ?_
  filter_upwards [ae_restrict_mem (S.isOpen_target a).measurableSet] with z hz
  exact h a z hz

include hR in
theorem rep_sum {J : Type*} (s : Finset J) (f : J → MapSpace S ι k p) (a : A) (z : PlaneCoord)
    (hz : z ∈ (S.chart a).target) :
    rep hS hp hk (∑ j ∈ s, f j) a z = ∑ j ∈ s, rep hS hp hk (f j) a z := by
  classical
  induction s using Finset.induction with
  | empty =>
    have h := rep_smul hS hp hk hR 0 (0 : MapSpace S ι k p) a z hz
    rw [zero_smul, zero_smul] at h
    simpa using h
  | insert hj ih =>
    rw [Finset.sum_insert hj, Finset.sum_insert hj, rep_add hS hp hk hR _ _ a z hz, ih]

end Spaces

/-! ### The operators -/

section Operators

variable {Surf A : Type} [TopologicalSpace Surf] [T2Space Surf] [CompactSpace Surf] [Fintype A]
  {S : ChartSystem Surf A} {κ μ : Type} [Fintype κ] [DecidableEq κ] [Fintype μ] [DecidableEq μ]
  (hS : SmoothNormalizedAtlas S (coordBundle S κ))
  {k : ℕ} {p : ℝ≥0∞} (hp : IsSobolevExponent p) (hk : ChartSobolevPointwiseCondition k 0 p)
  [NormedAddCommGroup (MapSpace S κ k p)] [NormedSpace ℝ (MapSpace S κ k p)]
  [NormedAddCommGroup (MapSpace S μ k p)] [NormedSpace ℝ (MapSpace S μ k p)]
  (hRX : RealizesSectionNorm S (coordBundle S κ) k p)
  (hRY : RealizesSectionNorm S (coordBundle S μ) k p)

include hS hp hk hRX hRY in
/-- Multiplication by a component is a bounded bilinear map. -/
theorem exists_mul (j : κ) : ∃ B : MapSpace S μ k p →L[ℝ] MapSpace S κ k p →L[ℝ] MapSpace S μ k p,
    ∀ g h, ∀ a, ∀ z ∈ (S.chart a).target,
      rep hS hp hk (B g h) a z = fun c => rep hS hp hk g a z c * rep hS hp hk h a z j := by
  obtain ⟨C, hC, hm⟩ := mul_est (ν := μ) hS (k := k) (p := p) hp hk
  have hmem := fun (g : MapSpace S μ k p) (h : MapSpace S κ k p) =>
    hm _ _ (rep_isRep hS hp hk g) (rep_isRep hS hp hk h) j
  let B0 : MapSpace S μ k p → MapSpace S κ k p → MapSpace S μ k p := fun g h =>
    sectionClass S (coordBundle S μ) k p ⟨_, (hmem g h).1.1⟩
  have hB : ∀ g h, ∀ a, ∀ z ∈ (S.chart a).target,
      rep hS hp hk (B0 g h) a z = fun c => rep hS hp hk g a z c * rep hS hp hk h a z j :=
    fun g h a z hz => rep_eqOn hS hp hk (hmem g h).1 rfl a hz
  have add_left : ∀ g g' h, B0 (g + g') h = B0 g h + B0 g' h := by
    intro g g' h
    refine ext_rep hS hp hk fun a z hz => ?_
    rw [rep_add hS hp hk hRY _ _ a z hz, hB _ _ a z hz, hB _ _ a z hz, hB _ _ a z hz,
      rep_add hS hp hk hRY _ _ a z hz]
    funext c
    simp only [Pi.add_apply, add_mul]
  have smul_left : ∀ (r : ℝ) g h, B0 (r • g) h = r • B0 g h := by
    intro r g h
    refine ext_rep hS hp hk fun a z hz => ?_
    rw [rep_smul hS hp hk hRY _ _ a z hz, hB _ _ a z hz, hB _ _ a z hz,
      rep_smul hS hp hk hRY _ _ a z hz]
    funext c
    simp only [Pi.smul_apply, smul_eq_mul, mul_assoc]
  have add_right : ∀ g h h', B0 g (h + h') = B0 g h + B0 g h' := by
    intro g h h'
    refine ext_rep hS hp hk fun a z hz => ?_
    rw [rep_add hS hp hk hRY _ _ a z hz, hB _ _ a z hz, hB _ _ a z hz, hB _ _ a z hz,
      rep_add hS hp hk hRX _ _ a z hz]
    funext c
    simp only [Pi.add_apply, mul_add]
  have smul_right : ∀ (r : ℝ) g h, B0 g (r • h) = r • B0 g h := by
    intro r g h
    refine ext_rep hS hp hk fun a z hz => ?_
    rw [rep_smul hS hp hk hRY _ _ a z hz, hB _ _ a z hz, hB _ _ a z hz,
      rep_smul hS hp hk hRX _ _ a z hz]
    funext c
    simp only [Pi.smul_apply, smul_eq_mul]
    ring
  refine ⟨LinearMap.mkContinuous₂ (LinearMap.mk₂ ℝ B0 add_left smul_left add_right smul_right)
    C (fun g h => ?_), fun g h a z hz => hB g h a z hz⟩
  change ‖B0 g h‖ ≤ C * ‖g‖ * ‖h‖
  rw [norm_class hRY, norm_rep hS hp hk hRY g, norm_rep hS hp hk hRX h]
  exact (hmem g h).2

/-- The maps with values in `Ω`. -/
def valSet (Ω : Set (κ → ℝ)) : Set (MapSpace S κ k p) :=
  {x | ∀ a, ∀ y ∈ (S.chart a).target, rep hS hp hk x a y ∈ Ω}

/-- All values of a continuous representative lie in a compact set of values. -/
theorem compact_values (hS : SmoothNormalizedAtlas S (coordBundle S κ)) {t : SectionFamily A κ}
    (ht : IsRep S κ k p t) :
    ∃ K : Set (κ → ℝ), IsCompact K ∧ (∀ a, ∀ y ∈ (S.chart a).target, t a y ∈ K) ∧
      ∀ v ∈ K, ∃ a, ∃ y ∈ (S.chart a).target, t a y = v := by
  refine ⟨⋃ a, t a '' closure (S.core a), ?_, ?_, ?_⟩
  · exact isCompact_iUnion fun a => (S.relCompact_core a).1.image_of_continuousOn
      ((ht.2 a).mono (S.relCompact_core a).2)
  · intro a y hy
    obtain ⟨b, hb, hbc⟩ := S.core_cover ((S.chart a).symm y)
    have hyd : y ∈ dom S a b := mem_dom_iff.mpr ⟨hy, hb⟩
    exact mem_iUnion.mpr ⟨b, phi S a b y, subset_closure hbc, compat hS ht a b y hyd⟩
  · intro v hv
    obtain ⟨a, y, hy, rfl⟩ := mem_iUnion.mp hv
    exact ⟨a, y, (S.relCompact_core a).2 hy, rfl⟩

include hRX in
theorem isOpen_valSet {Ω : Set (κ → ℝ)} (hΩ : IsOpen Ω) :
    IsOpen (valSet hS hp hk (Ω := Ω)) := by
  obtain ⟨C, hC, hsup⟩ := sup_bound hS (k := k) (p := p) κ hp hk
  refine Metric.isOpen_iff.mpr fun x hx => ?_
  obtain ⟨K, hK, hKv, hKs⟩ := compact_values hS (rep_isRep hS hp hk x)
  have hKΩ : K ⊆ Ω := fun v hv => by
    obtain ⟨a, y, hy, rfl⟩ := hKs v hv
    exact hx a y hy
  obtain ⟨δ, hδ, hsub⟩ := hK.exists_thickening_subset_open hΩ hKΩ
  have hC1 : 0 < C + 1 := by linarith
  refine ⟨δ / (C + 1), div_pos hδ hC1, fun x' hx' a y hy => ?_⟩
  refine hsub (mem_thickening_iff.mpr ⟨_, hKv a y hy, ?_⟩)
  rw [dist_eq_norm, ← rep_sub hS hp hk hRX x' x a y hy]
  refine (hsup _ (rep_isRep hS hp hk _) a y hy).trans_lt ?_
  rw [← norm_rep hS hp hk hRX]
  have h1 : ‖x' - x‖ < δ / (C + 1) := by
    rw [← dist_eq_norm]
    exact hx'
  calc C * ‖x' - x‖ ≤ (C + 1) * ‖x' - x‖ :=
        mul_le_mul_of_nonneg_right (by linarith) (norm_nonneg _)
    _ < (C + 1) * (δ / (C + 1)) := mul_lt_mul_of_pos_left h1 hC1
    _ = δ := mul_div_cancel₀ δ hC1.ne'

open Classical in
/-- Composition with `Φ`, and zero where the composite is not a Sobolev map. -/
def nem (Φ : (κ → ℝ) → (μ → ℝ)) (x : MapSpace S κ k p) : MapSpace S μ k p :=
  if h : (fun a y => Φ (rep hS hp hk x a y)) ∈ sobolevSections S (coordBundle S μ) k p then
    sectionClass S (coordBundle S μ) k p ⟨_, h⟩
  else 0

/-- A compactly supported smooth map agreeing with `Φ` near a compact set of values. -/
theorem exists_cutoff {Ω K : Set (κ → ℝ)} (hΩ : IsOpen Ω) (hK : IsCompact K) (hKΩ : K ⊆ Ω)
    (Φ : (κ → ℝ) → (μ → ℝ)) (hΦ : ∀ r : ℕ, ContDiffOn ℝ r Φ Ω) :
    ∃ Φ' : (κ → ℝ) → (μ → ℝ), ContDiff ℝ ∞ Φ' ∧ HasCompactSupport Φ' ∧
      ∃ δ > 0, thickening δ K ⊆ Ω ∧ EqOn Φ' Φ (thickening δ K) := by
  obtain ⟨δ, hδ, hsub⟩ := hK.exists_cthickening_subset_open hΩ hKΩ
  have h := fun c : μ =>
    ImplicitAtlas.Impl.Full.XP.Completion.FredholmAnalysis.SectionExp.Comp.cutoff hΩ
      hK.cthickening hsub (fun z => Φ z c) (fun r => contDiffOn_pi.mp (hΦ r) c)
  choose f hf hfc hfe using h
  refine ⟨fun z c => f c z, contDiff_pi.mpr hf, ?_, δ, hδ,
    (thickening_subset_cthickening _ _).trans hsub,
    fun z hz => funext fun c => hfe c z (thickening_subset_cthickening _ _ hz)⟩
  have hcpt : IsCompact (⋃ c, tsupport (f c)) := isCompact_iUnion fun c => hfc c
  refine HasCompactSupport.intro hcpt fun z hz => funext fun c => ?_
  exact image_eq_zero_of_nmem_tsupport fun h => hz (mem_iUnion.mpr ⟨c, h⟩)

include hS in
theorem nem_mem {Ω : Set (κ → ℝ)} (hΩ : IsOpen Ω) (Φ : (κ → ℝ) → (μ → ℝ))
    (hΦ : ∀ r : ℕ, ContDiffOn ℝ r Φ Ω) {t : SectionFamily A κ} (ht : IsRep S κ k p t)
    (htΩ : ∀ a, ∀ y ∈ (S.chart a).target, t a y ∈ Ω)
    (hp : IsSobolevExponent p) (hk : ChartSobolevPointwiseCondition k 0 p) :
    IsRep S μ k p (fun a y => Φ (t a y)) := by
  obtain ⟨K, hK, hKv, hKs⟩ := compact_values hS ht
  have hKΩ : K ⊆ Ω := fun v hv => by
    obtain ⟨a, y, hy, rfl⟩ := hKs v hv
    exact htΩ a y hy
  obtain ⟨Φ', hΦ', _, δ, hδ, _, heq⟩ := exists_cutoff hΩ hK hKΩ Φ hΦ
  obtain ⟨R, hR⟩ := hK.isBounded.subset_closedBall 0
  obtain ⟨C, hC⟩ := comp_est (ν := μ) hS hp hk Φ' hΦ' R (sobolevNorm S k p t)
  have h := (hC t ht (fun a y hy => mem_closedBall_zero_iff.mp (hR (hKv a y hy))) le_rfl).1
  have e : ∀ a, EqOn (fun y => Φ (t a y)) (fun y => Φ' (t a y)) (S.chart a).target :=
    fun a y hy => (heq (self_subset_thickening hδ K (hKv a y hy))).symm
  exact ⟨mem_congr_eqOn (atlasAny hS κ |> fun _ => hS) hp h.1 e, fun a => (h.2 a).congr (e a)⟩

include hS in
theorem rep_nem {Ω : Set (κ → ℝ)} (hΩ : IsOpen Ω) (Φ : (κ → ℝ) → (μ → ℝ))
    (hΦ : ∀ r : ℕ, ContDiffOn ℝ r Φ Ω) {x : MapSpace S κ k p} (hx : x ∈ valSet hS hp hk Ω) :
    ∀ a, ∀ y ∈ (S.chart a).target,
      rep hS hp hk (nem hS hp hk Φ x) a y = Φ (rep hS hp hk x a y) := by
  intro a y hy
  have h := nem_mem hS hΩ Φ hΦ (rep_isRep hS hp hk x) hx hp hk
  have e : nem hS hp hk Φ x = sectionClass S (coordBundle S μ) k p ⟨_, h.1⟩ := dif_pos h.1
  rw [e]
  exact rep_eqOn hS hp hk h rfl a hy

end Operators

section Smooth

variable {Surf A : Type} [TopologicalSpace Surf] [T2Space Surf] [CompactSpace Surf] [Fintype A]
  {S : ChartSystem Surf A} {κ μ : Type} [Fintype κ] [DecidableEq κ] [Fintype μ] [DecidableEq μ]
  (hS : SmoothNormalizedAtlas S (coordBundle S κ))
  {k : ℕ} {p : ℝ≥0∞} (hp : IsSobolevExponent p) (hk : ChartSobolevPointwiseCondition k 0 p)
  [NormedAddCommGroup (MapSpace S κ k p)] [NormedSpace ℝ (MapSpace S κ k p)]
  [NormedAddCommGroup (MapSpace S μ k p)] [NormedSpace ℝ (MapSpace S μ k p)]
  (hRX : RealizesSectionNorm S (coordBundle S κ) k p)
  (hRY : RealizesSectionNorm S (coordBundle S μ) k p)

/-- The partial derivative. -/
def partialD (Φ : (κ → ℝ) → (μ → ℝ)) (j : κ) (z : κ → ℝ) : μ → ℝ := fderiv ℝ Φ z (Pi.single j 1)

theorem contDiffOn_partialD {Ω : Set (κ → ℝ)} (hΩ : IsOpen Ω) {Φ : (κ → ℝ) → (μ → ℝ)}
    (hΦ : ∀ r : ℕ, ContDiffOn ℝ r Φ Ω) (j : κ) (r : ℕ) : ContDiffOn ℝ r (partialD Φ j) Ω := by
  have h : ContDiffOn ℝ r (fderiv ℝ Φ) Ω :=
    (hΦ (r+1)).fderiv_of_isOpen hΩ (by exact_mod_cast le_rfl)
  exact h.clm_apply contDiffOn_const

include hS hp hk hRX hRY in
theorem hasFDerivAt_nem (B : κ → MapSpace S μ k p →L[ℝ] MapSpace S κ k p →L[ℝ] MapSpace S μ k p)
    (hB : ∀ j g h, ∀ a, ∀ z ∈ (S.chart a).target,
      rep hS hp hk (B j g h) a z = fun c => rep hS hp hk g a z c * rep hS hp hk h a z j)
    {Ω : Set (κ → ℝ)} (hΩ : IsOpen Ω) (Φ : (κ → ℝ) → (μ → ℝ))
    (hΦ : ∀ r : ℕ, ContDiffOn ℝ r Φ Ω) {x : MapSpace S κ k p} (hx : x ∈ valSet hS hp hk Ω) :
    HasFDerivAt (nem hS hp hk (μ := μ) Φ)
      (∑ j, B j (nem hS hp hk (partialD Φ j) x)) x := by
  classical
  obtain ⟨Cs, hCs, hsup⟩ := sup_bound hS (k := k) (p := p) κ hp hk
  obtain ⟨K, hK, hKv, hKs⟩ := compact_values hS (rep_isRep hS hp hk x)
  have hKΩ : K ⊆ Ω := fun v hv => by
    obtain ⟨a, y, hy, rfl⟩ := hKs v hv
    exact hx a y hy
  obtain ⟨Φ', hΦ', hΦ'c, δ, hδ, hδΩ, heq⟩ := exists_cutoff hΩ hK hKΩ Φ hΦ
  obtain ⟨R, hR⟩ := hK.isBounded.subset_closedBall 0
  set R' : ℝ := max R Cs
  set M' : ℝ := ‖x‖ + 1
  have hsum : ∀ (t η : SectionFamily A κ), IsRep S κ k p t → IsRep S κ k p η →
      IsRep S (κ ⊕ κ) k p (fun a y => Sum.elim (t a y) (η a y)) ∧
        sobolevNorm S k p (fun a y => Sum.elim (t a y) (η a y)) =
          sobolevNorm S k p t + sobolevNorm S k p η := by
    intro t η ht hη
    refine ⟨⟨⟨fun a b => ?_, fun a i => ?_⟩, fun a => ?_⟩, ?_⟩
    · filter_upwards [ae_restrict_mem (isOpen_dom hS a b).measurableSet] with y hy
      change Sum.elim (t b (phi S a b y)) (η b (phi S a b y)) =
        Matrix.mulVec (1 : Matrix (κ ⊕ κ) (κ ⊕ κ) ℝ) (Sum.elim (t a y) (η a y))
      rw [Matrix.one_mulVec, compat hS ht a b y hy, compat hS hη a b y hy]
    · cases i with
      | inl i => exact ht.1.2 a i
      | inr i => exact hη.1.2 a i
    · refine continuousOn_pi.mpr fun i => ?_
      cases i with
      | inl i => exact (continuous_apply i).comp_continuousOn (ht.2 a)
      | inr i => exact (continuous_apply i).comp_continuousOn (hη.2 a)
    · unfold sobolevNorm chartSobolevNormVec
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun a _ => ?_
      rw [Fintype.sum_sum_type]
      rfl
  have hW : ∀ i j : κ, ∃ C : ℝ, ∀ t : SectionFamily A (κ ⊕ κ), IsRep S (κ ⊕ κ) k p t →
      (∀ a, ∀ y ∈ (S.chart a).target, ‖t a y‖ ≤ R') → sobolevNorm S k p t ≤ M' →
      IsRep S μ k p (fun a y => rem Φ' i j (fun l => t a y (Sum.inl l), fun l => t a y (Sum.inr l)))
        ∧ sobolevNorm S k p
          (fun a y => rem Φ' i j (fun l => t a y (Sum.inl l), fun l => t a y (Sum.inr l))) ≤ C := by
    intro i j
    refine comp_est (ν := μ) hS hp hk
      (fun w => rem Φ' i j (fun l => w (Sum.inl l), fun l => w (Sum.inr l))) ?_ R' M'
    refine (contDiff_rem hΦ' hΦ'c i j).comp (ContDiff.prod ?_ ?_)
    · exact contDiff_pi.mpr fun l => contDiff_apply ℝ ℝ (Sum.inl l)
    · exact contDiff_pi.mpr fun l => contDiff_apply ℝ ℝ (Sum.inr l)
  choose CW hCW using hW
  set Cq : ℝ := ∑ i, ∑ j, ‖B j‖ * (‖B i‖ * |CW i j|) with hCq
  have hbound : ∀ h : MapSpace S κ k p, ‖h‖ < min 1 (δ / (Cs + 1)) →
      ‖nem hS hp hk (μ := μ) Φ (x + h) - nem hS hp hk (μ := μ) Φ x -
        (∑ j, B j (nem hS hp hk (partialD Φ j) x)) h‖ ≤ Cq * ‖h‖ ^ 2 := by
    intro h hh
    have hh1 : ‖h‖ ≤ 1 := (hh.trans_le (min_le_left _ _)).le
    have hCs1 : 0 < Cs + 1 := by linarith
    set t : SectionFamily A κ := rep hS hp hk x
    set η : SectionFamily A κ := rep hS hp hk h
    have htr : IsRep S κ k p t := rep_isRep hS hp hk x
    have hηr : IsRep S κ k p η := rep_isRep hS hp hk h
    have htK : ∀ a, ∀ y ∈ (S.chart a).target, t a y ∈ K := hKv
    have hηδ : ∀ a, ∀ y ∈ (S.chart a).target, ‖η a y‖ < δ := by
      intro a y hy
      refine (hsup η hηr a y hy).trans_lt ?_
      rw [← norm_rep hS hp hk hRX]
      calc Cs * ‖h‖ ≤ (Cs + 1) * ‖h‖ :=
            mul_le_mul_of_nonneg_right (by linarith) (norm_nonneg _)
        _ < (Cs + 1) * (δ / (Cs + 1)) :=
            mul_lt_mul_of_pos_left (hh.trans_le (min_le_right _ _)) hCs1
        _ = δ := mul_div_cancel₀ δ hCs1.ne'
    have hηC : ∀ a, ∀ y ∈ (S.chart a).target, ‖η a y‖ ≤ Cs := by
      intro a y hy
      refine (hsup η hηr a y hy).trans ?_
      rw [← norm_rep hS hp hk hRX]
      calc Cs * ‖h‖ ≤ Cs * 1 := mul_le_mul_of_nonneg_left hh1 hCs
        _ = Cs := mul_one _
    have hmem : ∀ a, ∀ y ∈ (S.chart a).target, ∀ v : κ → ℝ, ‖v‖ < δ →
        t a y + v ∈ thickening δ K := by
      intro a y hy v hv
      refine mem_thickening_iff.mpr ⟨t a y, htK a y hy, ?_⟩
      rwa [dist_eq_norm, add_sub_cancel_left]
    have hxh : x + h ∈ valSet hS hp hk Ω := by
      intro a y hy
      rw [rep_add hS hp hk hRX x h a y hy]
      exact hδΩ (hmem a y hy _ (hηδ a y hy))
    have hpair := hsum t η htr hηr
    have hpairR : ∀ a, ∀ y ∈ (S.chart a).target, ‖Sum.elim (t a y) (η a y)‖ ≤ R' := by
      intro a y hy
      have hR0 : 0 ≤ R' := hCs.trans (le_max_right _ _)
      refine (pi_norm_le_iff_of_nonneg hR0).mpr fun i => ?_
      cases i with
      | inl i =>
        refine (norm_le_pi_norm (t a y) i).trans ?_
        exact (mem_closedBall_zero_iff.mp (hR (htK a y hy))).trans (le_max_left _ _)
      | inr i =>
        exact (norm_le_pi_norm (η a y) i).trans ((hηC a y hy).trans (le_max_right _ _))
    have hpairM : sobolevNorm S k p (fun a y => Sum.elim (t a y) (η a y)) ≤ M' := by
      rw [hpair.2]
      have h1 : sobolevNorm S k p t = ‖x‖ := (norm_rep hS hp hk hRX x).symm
      have h2 : sobolevNorm S k p η = ‖h‖ := (norm_rep hS hp hk hRX h).symm
      rw [h1, h2]
      exact add_le_add le_rfl hh1
    have hWij := fun i j => hCW i j _ hpair.1 hpairR hpairM
    let W : κ → κ → MapSpace S μ k p := fun i j =>
      sectionClass S (coordBundle S μ) k p ⟨_, (hWij i j).1.1⟩
    have hWrep : ∀ i j, ∀ a, ∀ y ∈ (S.chart a).target,
        rep hS hp hk (W i j) a y = rem Φ' i j (t a y, η a y) :=
      fun i j a y hy => rep_eqOn hS hp hk (hWij i j).1 rfl a hy
    have hWnorm : ∀ i j, ‖W i j‖ ≤ |CW i j| := fun i j => by
      rw [norm_class hRY]
      exact (hWij i j).2.trans (le_abs_self _)
    have heqn : nem hS hp hk (μ := μ) Φ (x + h) - nem hS hp hk (μ := μ) Φ x -
        (∑ j, B j (nem hS hp hk (partialD Φ j) x)) h =
        ∑ i, ∑ j, B j (B i (W i j) h) h := by
      refine ext_rep hS hp hk fun a y hy => ?_
      have hin : t a y ∈ thickening δ K := self_subset_thickening hδ K (htK a y hy)
      have hD : fderiv ℝ Φ' (t a y) = fderiv ℝ Φ (t a y) :=
        Filter.EventuallyEq.fderiv_eq (heq.eventuallyEq_of_mem (isOpen_thickening.mem_nhds hin))
      have hl : rep hS hp hk (nem hS hp hk (μ := μ) Φ (x + h) - nem hS hp hk (μ := μ) Φ x -
            (∑ j, B j (nem hS hp hk (partialD Φ j) x)) h) a y =
          Φ (t a y + η a y) - Φ (t a y) - fderiv ℝ Φ (t a y) (η a y) := by
        rw [rep_sub hS hp hk hRY _ _ a y hy, rep_sub hS hp hk hRY _ _ a y hy,
          rep_nem hS hp hk hΩ Φ hΦ hxh a y hy, rep_nem hS hp hk hΩ Φ hΦ hx a y hy,
          rep_add hS hp hk hRX x h a y hy, ContinuousLinearMap.sum_apply,
          rep_sum hS hp hk hRY _ _ a y hy]
        congr 1
        have hv : η a y = ∑ j, η a y j • (Pi.single j 1 : κ → ℝ) := (sum_single _).symm
        conv_rhs => arg 2; rw [hv]
        rw [map_sum]
        refine Finset.sum_congr rfl fun j _ => ?_
        rw [hB j _ _ a y hy, rep_nem hS hp hk hΩ _ (contDiffOn_partialD hΩ hΦ j) hx a y hy,
          ContinuousLinearMap.map_smul]
        funext c
        simp only [Pi.smul_apply, smul_eq_mul, partialD]
        rw [mul_comm]
      have hr : rep hS hp hk (∑ i, ∑ j, B j (B i (W i j) h) h) a y =
          ∑ i, ∑ j, (η a y i * η a y j) • rem Φ' i j (t a y, η a y) := by
        rw [rep_sum hS hp hk hRY _ _ a y hy]
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [rep_sum hS hp hk hRY _ _ a y hy]
        refine Finset.sum_congr rfl fun j _ => ?_
        rw [hB j _ _ a y hy, hB i _ _ a y hy, hWrep i j a y hy]
        funext c
        simp only [Pi.smul_apply, smul_eq_mul]
        ring
      rw [hl, hr, ← taylor hΦ' (t a y) (η a y), heq (hmem a y hy _ (hηδ a y hy)), heq hin, hD]
    rw [heqn, hCq, Finset.sum_mul]
    refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun i _ => ?_)
    rw [Finset.sum_mul]
    refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun j _ => ?_)
    have h1 : ‖B i (W i j) h‖ ≤ ‖B i‖ * |CW i j| * ‖h‖ :=
      ((B i).le_opNorm₂ (W i j) h).trans (mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left (hWnorm i j) (ContinuousLinearMap.opNorm_nonneg _))
        (norm_nonneg _))
    calc ‖B j (B i (W i j) h) h‖ ≤ ‖B j‖ * ‖B i (W i j) h‖ * ‖h‖ := (B j).le_opNorm₂ _ _
      _ ≤ ‖B j‖ * (‖B i‖ * |CW i j| * ‖h‖) * ‖h‖ :=
          mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_left h1 (ContinuousLinearMap.opNorm_nonneg _))
            (norm_nonneg _)
      _ = ‖B j‖ * (‖B i‖ * |CW i j|) * ‖h‖ ^ 2 := by ring
  rw [hasFDerivAt_iff_isLittleO_nhds_zero]
  refine Asymptotics.IsBigO.trans_isLittleO (g := fun h : MapSpace S κ k p => ‖h‖ ^ 2) ?_
    (Asymptotics.isLittleO_norm_pow_id one_lt_two)
  refine Asymptotics.IsBigO.of_bound Cq ?_
  have hpos : 0 < min 1 (δ / (Cs + 1)) := lt_min one_pos (div_pos hδ (by linarith))
  filter_upwards [Metric.ball_mem_nhds (0 : MapSpace S κ k p) hpos] with h hh
  rw [mem_ball_zero_iff] at hh
  rw [Real.norm_of_nonneg (sq_nonneg _)]
  exact hbound h hh

include hS hp hk hRX hRY in
theorem contDiffOn_nem {Ω : Set (κ → ℝ)} (hΩ : IsOpen Ω) (Φ : (κ → ℝ) → (μ → ℝ))
    (hΦ : ∀ r : ℕ, ContDiffOn ℝ r Φ Ω) (r : ℕ) :
    ContDiffOn ℝ r (nem hS hp hk (μ := μ) Φ) (valSet hS hp hk Ω) := by
  choose B hB using fun j : κ => exists_mul (μ := μ) hS hp hk hRX hRY j
  have hopen := isOpen_valSet hS hp hk hRX hΩ
  induction r generalizing Φ with
  | zero =>
    rw [Nat.cast_zero, contDiffOn_zero]
    exact fun x hx => (hasFDerivAt_nem hS hp hk hRX hRY B hB hΩ Φ hΦ hx).continuousAt
      |>.continuousWithinAt
  | succ n ih =>
    rw [Nat.cast_succ, contDiffOn_succ_iff_fderiv_of_isOpen hopen]
    refine ⟨fun x hx => (hasFDerivAt_nem hS hp hk hRX hRY B hB hΩ Φ hΦ hx).differentiableAt
        |>.differentiableWithinAt, fun h => absurd h (WithTop.natCast_ne_top n), ?_⟩
    have h : ContDiffOn ℝ n (fun x => ∑ j, B j (nem hS hp hk (μ := μ) (partialD Φ j) x))
        (valSet hS hp hk Ω) :=
      ContDiffOn.sum fun j _ => (B j).contDiff.comp_contDiffOn
        (ih (partialD Φ j) (contDiffOn_partialD hΩ hΦ j))
    exact h.congr fun x hx => (hasFDerivAt_nem hS hp hk hRX hRY B hB hΩ Φ hΦ hx).fderiv

end Smooth

theorem nemytskii :
    ∀ (Surf : Type) [TopologicalSpace Surf] [T2Space Surf] [CompactSpace Surf]
      (A κ μ : Type) [Fintype A] [Fintype κ] [DecidableEq κ] [Fintype μ] [DecidableEq μ]
      (S : ChartSystem Surf A), SmoothNormalizedAtlas S (ExpSections.coordBundle S κ) →
    ∀ (k : ℕ) (p : ℝ≥0∞), IsSobolevExponent p → ChartSobolevPointwiseCondition k 0 p →
    ∀ [NormedAddCommGroup (ExpSections.MapSpace S κ k p)]
      [NormedSpace ℝ (ExpSections.MapSpace S κ k p)]
      [NormedAddCommGroup (ExpSections.MapSpace S μ k p)]
      [NormedSpace ℝ (ExpSections.MapSpace S μ k p)],
      RealizesSectionNorm S (ExpSections.coordBundle S κ) k p →
      RealizesSectionNorm S (ExpSections.coordBundle S μ) k p →
      (∀ x : ExpSections.MapSpace S κ k p, ∃ s, ExpSections.ContinuousRep x s) ∧
      ∀ (Ω : Set (κ → ℝ)), IsOpen Ω → ∀ (Φ : (κ → ℝ) → (μ → ℝ)),
        (∀ r : ℕ, ContDiffOn ℝ r Φ Ω) →
        ∃ 𝒰 : Set (ExpSections.MapSpace S κ k p),
          (∀ x, x ∈ 𝒰 ↔ ∀ s, ExpSections.ContinuousRep x s →
            ∀ a y, y ∈ (S.chart a).target → s a y ∈ Ω) ∧
          IsOpen 𝒰 ∧
          ∃ N : ExpSections.MapSpace S κ k p → ExpSections.MapSpace S μ k p,
            (∀ x ∈ 𝒰, ∀ s, ExpSections.ContinuousRep x s →
              ExpSections.ContinuousRep (N x) (fun a y => Φ (s a y))) ∧
            ∀ r : ℕ, ContDiffOn ℝ r N 𝒰 := by
  intro Surf _ _ _ A κ μ _ _ _ _ _ S hS k p hp hk _ _ _ _ hRX hRY
  refine ⟨fun x => ⟨rep hS hp hk x, continuousRep_rep hS hp hk x⟩, fun Ω hΩ Φ hΦ => ?_⟩
  have huniq : ∀ (x : ExpSections.MapSpace S κ k p) s, ExpSections.ContinuousRep x s →
      ∀ a, EqOn (rep hS hp hk x a) (s a) (S.chart a).target := by
    intro x s hs a
    obtain ⟨h, e⟩ := continuousRep_iff.mp hs
    exact rep_eqOn hS hp hk h e a
  refine ⟨valSet hS hp hk Ω, fun x => ⟨fun hx s hs a y hy => ?_, fun h a y hy => ?_⟩,
    isOpen_valSet hS hp hk hRX hΩ, nem hS hp hk Φ, fun x hx s hs => ?_,
    fun r => contDiffOn_nem hS hp hk hRX hRY hΩ Φ hΦ r⟩
  · rw [← huniq x s hs a hy]
    exact hx a y hy
  · exact h _ (continuousRep_rep hS hp hk x) a y hy
  · obtain ⟨h, e⟩ := continuousRep_iff.mp hs
    have hsΩ : ∀ a, ∀ y ∈ (S.chart a).target, s a y ∈ Ω := fun a y hy => by
      rw [← huniq x s hs a hy]
      exact hx a y hy
    have hm := nem_mem (μ := μ) hS hΩ Φ hΦ h hsΩ hp hk
    refine continuousRep_iff.mpr ⟨hm, ?_⟩
    refine ext_rep hS hp hk fun a y hy => ?_
    rw [rep_nem hS hp hk hΩ Φ hΦ hx a y hy, huniq x s hs a hy]
    exact rep_eqOn hS hp hk hm rfl a hy

end ImplicitAtlas.Impl.Full.XP.Completion.FredholmAnalysis.SectionExp.Nem
