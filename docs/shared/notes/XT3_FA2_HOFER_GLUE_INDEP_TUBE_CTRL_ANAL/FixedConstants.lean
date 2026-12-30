import ImplicitAtlas.Impl.Full.XP.Completion.FredholmAnalysis.HoferGluing.ChoiceIndep.Tube.Ctrl.Anal.ConstOrbitStage
import ImplicitAtlas.Impl.Full.XP.Completion.FredholmAnalysis.HoferGluing.ChoiceIndep.Tube.Ctrl.Anal.OperatorLocality
import ImplicitAtlas.Impl.Full.XP.Completion.FredholmAnalysis.HoferGluing.ChoiceIndep.Tube.Ctrl.Anal.ShiftOps

/-!
# `L`-independent gluing constants, `S_q` axial shifts, and tail transfers

Constructs:
1. `sq_shift_src` and `sq_shift_tgt`: exact axial translation operators
   `ξ ↦ (y ↦ ξ (y + a • planeDir 1))` on `S_q.g.W` and `S_q.g.Y`, commuting with
   `S_q.g.toTrivialization.pull S_q.D ⟨S_q.sq.includeData, S_q.hsq_Uq⟩`.
2. `FixedGluingConstants m₁ m₂ A₁ S_q`: bundles fixed `L`-independent matched norm choices
   on `m₁`, `m₂`, and `S_q.sq` (with end tubes matching `S_q.g.srcRef.choice` and
   `S_q.g.tgtRef.choice`), uniform equivalence constants, `V_iso` from `iso_bounds_near_sq`,
   and the patch bound `M_all`.
3. Sharp exponential bounds for `sq_shift_src` / `sq_shift_tgt`:
   - `sq_shift_src_neg_to_origin_le` (`e^{-δ L}`)
   - `sq_shift_src_origin_to_neg_le` (`e^{+δ L}`)
   - `sq_shift_src_pos_to_origin_le` (`e^{-δ L}`)
   - `sq_shift_src_origin_to_pos_le` (`e^{+δ L}`)
   - `sq_shift_src_neg_to_pos_le` (`e^{2 δ (B - L)}`)
   - `sq_shift_src_pos_to_neg_le` (`e^{2 δ (B - L)}`)
   and their exact target (`S_q.g.Y`) counterparts.
4. Uniform `L`-independent tail transfers between `(m₁.W, Ws xt1)`, `(m₁.Y, Ys xt1)`,
   `(m₂.W, Ws xt2)`, and `(m₂.Y, Ys xt2)` for sections supported on `z 1 ≤ -M_all` / `z 1 ≥ M_all`.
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
open ImplicitAtlas.Impl.Full.XP.Completion.FredholmAnalysis.FloerModels
open ImplicitAtlas.Impl.Full.XP.Completion.FredholmAnalysis.HoferGluing.Preglue
open ImplicitAtlas.Impl.Full.XP.Completion.FredholmAnalysis.FloerLinearization.Continuity.Trivialization
  (source_controlled target_controlled)
open ImplicitAtlas.Impl.Full.XP.TerminalAnalysis.RecoveredFredholm
open scoped Manifold ContDiff ENNReal

section SqShifts

variable {T : FloerTarget} {p q : FloerEnd T} {k : ℕ} {δ : ℝ}

private theorem sq_outward_eq {m₁ : FloerModelledDatum T p q k δ} {A₁ : FloerTube q}
    (S_q : ConstOrbitSetup m₁ A₁) (b : Bool) (y : PlaneCoord) :
    S_q.sq.includeData.1.raw.map.outward b y = q.loop (y 0 : FloerTime) := by
  change S_q.sq.map.outward b y = q.loop (y 0 : FloerTime)
  rw [S_q.sq_eq]
  cases b <;> rfl

private theorem reflectAt_false_coord1 (y : PlaneCoord) :
    (reflectAt false y) 1 = -(y 1) := by
  simp [reflectAt, planeDir]; ring

private theorem reflectAt_false_coord0 (y : PlaneCoord) :
    (reflectAt false y) 0 = y 0 := by
  simp [reflectAt, planeDir]

private theorem add_zero_planeCoord (y : PlaneCoord) :
    y + !₂[(0 : ℝ), (0 : ℝ)] = y := by
  ext j; fin_cases j <;> simp

theorem mfderiv_base_congr (T : FloerTarget) {n : ℕ} {f₁ f₂ : T.M → Fin n → ℝ}
    (hf : f₁ = f₂) {x₁ x₂ : T.M} (hx : x₁ = x₂) (v : T.E) (i : Fin n) :
    mfderiv T.I 𝓘(ℝ, Fin n → ℝ) f₁ x₁ v i = mfderiv T.I 𝓘(ℝ, Fin n → ℝ) f₂ x₂ v i := by
  subst hf; subst hx; rfl

theorem mfderiv_extChart_congr (T : FloerTarget) (b : T.M)
    {x₁ x₂ : T.M} (hx : x₁ = x₂) (v : T.E) :
    mfderiv T.I 𝓘(ℝ, T.E) (extChartAt T.I b) x₁ v = mfderiv T.I 𝓘(ℝ, T.E) (extChartAt T.I b) x₂ v := by
  subst hx; rfl

/-- Shifting a section along `S_q.sq` in the axial direction `a • planeDir 1` preserves `alongSet`. -/
theorem sq_alongSet_shift {m₁ : FloerModelledDatum T p q k δ} {A₁ : FloerTube q}
    (S_q : ConstOrbitSetup m₁ A₁) (c : FloerNormChoice S_q.sq.includeData.1.raw)
    {m : ℕ} (hm4 : 4 ≤ m) (hmk : m ≤ k) (a : ℝ)
    {f : PlaneCoord → T.E} (hf : f ∈ (alongCarrier c m hm4 hmk).sub) :
    (fun y => f (y + a • planeDir 1)) ∈ (alongCarrier c m hm4 hmk).sub := by
  have hsq_u : ∀ y : PlaneCoord, S_q.sq.includeData.1.raw.liftMap (y + a • planeDir 1) =
      S_q.sq.includeData.1.raw.liftMap y := fun y => by
    change S_q.sq.map.u (((y + a • planeDir 1) 0 : FloerTime), (y + a • planeDir 1) 1) =
      S_q.sq.map.u ((y 0 : FloerTime), y 1)
    rw [S_q.sq_eq]
    have h0 : (y + a • planeDir 1) 0 = y 0 := by simp [planeDir]
    change q.loop ((y + a • planeDir 1) 0 : FloerTime) = q.loop (y 0 : FloerTime)
    rw [h0]
  have hper : IsPeriodicAE (fun y => f (y + a • planeDir 1)) := by
    have hmp := (measurePreserving_add_right volume (a • planeDir 1)).quasiMeasurePreserving.ae hf.1
    filter_upwards [hmp] with y hy
    have heq : y + planeDir 0 + a • planeDir 1 = y + a • planeDir 1 + planeDir 0 := by abel
    rwa [heq]
  have hloc : S_q.sq.includeData.1.raw.IsLocalSobolev m (fun y => f (y + a • planeDir 1)) := by
    intro P i
    let P_sh : FloerPatch S_q.sq.includeData.1.raw :=
      { base := P.base
        dim := P.dim
        frame := P.frame
        region := (fun y => y + a • planeDir 1) '' P.region
        isOpen_region := (Homeomorph.addRight (a • planeDir 1)).isOpenMap P.region P.isOpen_region
        isCompact_closure := by
          have hcl : closure ((fun y => y + a • planeDir 1) '' P.region) =
              (fun y => y + a • planeDir 1) '' closure P.region :=
            (Homeomorph.addRight (a • planeDir 1)).image_closure P.region |>.symm
          rw [hcl]
          exact P.isCompact_closure.image (continuous_id.add continuous_const)
        inPatch := fun z hz => by
          have hcl : closure ((fun y => y + a • planeDir 1) '' P.region) =
              (fun y => y + a • planeDir 1) '' closure P.region :=
            (Homeomorph.addRight (a • planeDir 1)).image_closure P.region |>.symm
          rw [hcl] at hz
          obtain ⟨y, hy, rfl⟩ := hz
          change S_q.sq.includeData.1.raw.liftMap (y + a • planeDir 1) ∈
            (extChartAt S_q.sq.includeData.1.raw.target.I P.base).source
          rw [hsq_u y]
          exact P.inPatch hy }
    have hsob_sh : IsChartSobolev P_sh.region m 2 (fun z => P_sh.expr f z i) := hf.2.1 P_sh i
    have htr := (chartSobolev_translate P_sh.isOpen_region (a • planeDir 1) hsob_sh).1
    have hpre_reg : (fun y => y + a • planeDir 1) ⁻¹' P_sh.region = P.region := by
      ext y; exact ⟨fun ⟨z, hz, hzy⟩ => by
        have : z = y := add_right_cancel hzy; rwa [← this], fun hy => ⟨y, hy, rfl⟩⟩
    rw [hpre_reg] at htr
    have hexpr : (fun y => P_sh.expr f (y + a • planeDir 1) i) =
        fun y => P.expr (fun z => f (z + a • planeDir 1)) y i := by
      ext y
      exact congrArg (fun u => P.frame u i) (mfderiv_extChart_congr T P.base (hsq_u y) _)
    rwa [hexpr] at htr
  -- Build a `FloerNormChoice` `c_big` with `cut ≥ c.cut + |a|` and same tubes `c.tube`, then use `alongSet_change`!
  let M_big : ℝ := c.cut + |a|
  have hM_nn : 0 ≤ M_big := add_nonneg c.zero_le_cut (abs_nonneg a)
  obtain ⟨c_big, hc_big_tube, hc_big_cut⟩ :
      ∃ c_big : FloerNormChoice S_q.sq.includeData.1.raw, c_big.tube = c.tube ∧ M_big ≤ c_big.cut := by
    classical
    have hr : ∀ y : PlaneCoord, ∃ r > 0, Metric.closedBall y r ⊆
        S_q.sq.includeData.1.raw.liftMap ⁻¹' (extChartAt S_q.sq.includeData.1.raw.target.I
          (S_q.sq.includeData.1.raw.liftMap y)).source := fun y =>
      Metric.nhds_basis_closedBall.mem_iff.1
        (((isOpen_extChartAt_source (I := S_q.sq.includeData.1.raw.target.I)
          (S_q.sq.includeData.1.raw.liftMap y)).preimage
          (FloerConnectionSection.Norm.continuous_liftMap S_q.sq.includeData.1.raw)).mem_nhds
            (mem_extChartAt_source (I := S_q.sq.includeData.1.raw.target.I) _))
    choose r hr0 hrs using hr
    obtain ⟨t, -, ht⟩ := (FloerConnectionSection.Norm.isCompact_core M_big hM_nn).elim_nhds_subcover
      (fun y => Metric.ball y (r y)) (fun y _ => Metric.ball_mem_nhds y (hr0 y))
    have hcm : 0 < c.m := by
      by_contra h0
      have hm0 : c.m = 0 := Nat.eq_zero_of_not_pos h0
      have hcov := c.covers (show (0 : PlaneCoord) ∈ {y : PlaneCoord | 0 ≤ y 0 ∧ y 0 ≤ 1 ∧ |y 1| ≤ c.cut} from by
        simp [c.zero_le_cut])
      obtain ⟨j, _⟩ := mem_iUnion.1 hcov
      exact Fin.elim0 (hm0 ▸ j)
    let j0 : Fin c.m := ⟨0, hcm⟩
    let P : PlaneCoord → FloerPatch S_q.sq.includeData.1.raw := fun y =>
      { base := S_q.sq.includeData.1.raw.liftMap y
        dim := (c.patch j0).dim
        frame := (c.patch j0).frame
        region := Metric.ball y (r y)
        isOpen_region := Metric.isOpen_ball
        isCompact_closure := (isCompact_closedBall y (r y)).of_isClosed_subset isClosed_closure
          Metric.closure_ball_subset_closedBall
        inPatch := fun z hz => hrs y (Metric.closure_ball_subset_closedBall hz) }
    refine ⟨{ cut := M_big
              zero_le_cut := hM_nn
              tube := c.tube
              inTube := fun b y hy => c.inTube b y (by dsimp only [M_big] at hy; linarith [abs_nonneg a])
              m := t.card
              patch := fun j => P (t.equivFin.symm j).1
              covers := fun y hy => ?_ }, rfl, le_rfl⟩
    obtain ⟨z, hz, hyz⟩ := mem_iUnion₂.1 (ht hy)
    refine mem_iUnion.2 ⟨t.equivFin ⟨z, hz⟩, ?_⟩
    change y ∈ Metric.ball (t.equivFin.symm (t.equivFin ⟨z, hz⟩)).1
      (r (t.equivFin.symm (t.equivFin ⟨z, hz⟩)).1)
    rw [Equiv.symm_apply_apply]
    exact hyz
  have hmem_big : (fun y => f (y + a • planeDir 1)) ∈ alongSet S_q.sq.includeData.1 c_big m := by
    refine ⟨hper, hloc, fun b => ?_⟩
    rw [hc_big_tube]
    cases b with
    | true =>
      have h1 : S_q.sq.includeData.1.raw.tubeExpr true (c.tube true) (fun z => f (z + a • planeDir 1)) =
          fun y => S_q.sq.includeData.1.raw.tubeExpr true (c.tube true) f (y + !₂[0, -(-a)]) := by
        ext y i
        have h0 : (y + !₂[0, -(-a)]) 0 = y 0 := by simp
        have heq : y + a • planeDir 1 = y + !₂[0, -(-a)] := by
          ext j; fin_cases j <;> simp [planeDir]
        have hpt : S_q.sq.includeData.1.raw.map.outward true y =
            S_q.sq.includeData.1.raw.map.outward true (y + !₂[0, -(-a)]) := by
          rw [sq_outward_eq S_q, sq_outward_eq S_q, h0]
        simp only [FloerCylinderInput.tubeExpr, reflectAt, ite_true, heq]
        exact mfderiv_base_congr T (congrArg (fun t : ℝ => (c.tube true).log (t : FloerTime)) h0.symm) hpt _ i
      rw [h1]
      exact (floerTailNorm_shift_le (s₀ := -a) (M := c_big.cut)
        (by dsimp only [M_big] at hc_big_cut; linarith [neg_le_abs a]) (hf.2.2 true)).1
    | false =>
      have h1 : S_q.sq.includeData.1.raw.tubeExpr false (c.tube false) (fun z => f (z + a • planeDir 1)) =
          fun y => S_q.sq.includeData.1.raw.tubeExpr false (c.tube false) f (y + !₂[0, -a]) := by
        ext y i
        have h0 : (y + !₂[0, -a]) 0 = y 0 := by simp
        have heq : reflectAt false y + a • planeDir 1 = reflectAt false (y + !₂[0, -a]) := by
          ext j; fin_cases j <;> simp [reflectAt, planeDir]; ring
        have hpt : S_q.sq.includeData.1.raw.map.outward false y =
            S_q.sq.includeData.1.raw.map.outward false (y + !₂[0, -a]) := by
          rw [sq_outward_eq S_q, sq_outward_eq S_q, h0]
        simp only [FloerCylinderInput.tubeExpr, heq]
        exact mfderiv_base_congr T (congrArg (fun t : ℝ => (c.tube false).log (t : FloerTime)) h0.symm) hpt _ i
      rw [h1]
      exact (floerTailNorm_shift_le (s₀ := a) (M := c_big.cut)
        (by dsimp only [M_big] at hc_big_cut; linarith [le_abs_self a]) (hf.2.2 false)).1
  exact alongSet_change c_big c m hm4 hmk hmem_big

/-- Axial shift operator `ξ ↦ (y ↦ ξ (y + a • planeDir 1))` on `S_q.g.W`. -/
theorem exists_sq_shift_src {m₁ : FloerModelledDatum T p q k δ} {A₁ : FloerTube q}
    (S_q : ConstOrbitSetup m₁ A₁) (a : ℝ) :
    ∃ Sh : S_q.g.W →L[ℝ] S_q.g.W,
      ∀ (w : S_q.g.W) (ξ : PlaneCoord → T.E),
        S_q.g.toTrivialization.srcRef.rel w ξ →
        S_q.g.toTrivialization.srcRef.rel (Sh w) (fun y => ξ (y + a • planeDir 1)) := by
  let x₀ := S_q.sq.includeData.1
  let m := S_q.g.toTrivialization.srcRef
  let Llin : FloerAlong x₀.raw →ₗ[ℝ] FloerAlong x₀.raw :=
    { toFun := fun ξ y => ξ (y + a • planeDir 1)
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  exact exists_clm_of_carrier_map (source_controlled m.choice) (source_controlled m.choice)
    m.isRealization m.isRealization
    (fun ξ hξ h0 => sourceSpace_ae_zero_of_nrm_zero m.choice hξ h0) Llin
    (fun ξ hξ => sq_alongSet_shift S_q m.choice (four_le_order x₀) le_rfl a hξ)
    (fun ξ _ hae => (measurePreserving_add_right volume (a • planeDir 1)).quasiMeasurePreserving.ae hae)
    (fun f _ hf => (measurePreserving_add_right volume (a • planeDir 1)).quasiMeasurePreserving.ae hf)

/-- Axial shift operator `η ↦ (y ↦ η (y + a • planeDir 1))` on `S_q.g.Y`. -/
theorem exists_sq_shift_tgt {m₁ : FloerModelledDatum T p q k δ} {A₁ : FloerTube q}
    (S_q : ConstOrbitSetup m₁ A₁) (a : ℝ) :
    ∃ Sh : S_q.g.Y →L[ℝ] S_q.g.Y,
      ∀ (w : S_q.g.Y) (η : PlaneCoord → (PlaneCoord →L[ℝ] T.E)),
        S_q.g.toTrivialization.tgtRef.rel w η →
        S_q.g.toTrivialization.tgtRef.rel (Sh w) (fun y => η (y + a • planeDir 1)) := by
  let x₀ := S_q.sq.includeData.1
  let m := S_q.g.toTrivialization.tgtRef
  let Llin : FloerForms x₀.raw →ₗ[ℝ] FloerForms x₀.raw :=
    { toFun := fun η y => η (y + a • planeDir 1)
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  have hmem : ∀ η ∈ (targetSpace m.choice).sub, Llin η ∈ (targetSpace m.choice).sub := fun η hη => by
    obtain ⟨hper, hanti, hcomp⟩ := (mem_targetCarrier_iff (x := x₀)).1 hη
    refine (mem_targetCarrier_iff (x := x₀)).2 ⟨?_, ?_, fun d => ?_⟩
    · have hmp := (measurePreserving_add_right volume (a • planeDir 1)).quasiMeasurePreserving.ae hper
      filter_upwards [hmp] with y hy
      have heq : y + planeDir 0 + a • planeDir 1 = y + a • planeDir 1 + planeDir 0 := by abel
      simpa only [Llin, LinearMap.coe_mk, AddHom.coe_mk, heq] using hy
    · have hmp := (measurePreserving_add_right volume (a • planeDir 1)).quasiMeasurePreserving.ae hanti
      filter_upwards [hmp] with y hy v
      have hJ : x₀.raw.path.J (y 1) = x₀.raw.path.J ((y + a • planeDir 1) 1) := by
        change S_q.sq.path.J (y 1) = S_q.sq.path.J ((y + a • planeDir 1) 1)
        rw [S_q.sq_eq]; rfl
      have hpt : x₀.raw.liftMap (y + a • planeDir 1) = x₀.raw.liftMap y := by
        change S_q.sq.map.u (((y + a • planeDir 1) 0 : FloerTime), (y + a • planeDir 1) 1) =
          S_q.sq.map.u ((y 0 : FloerTime), y 1)
        rw [S_q.sq_eq]
        have h0 : (y + a • planeDir 1) 0 = y 0 := by simp [planeDir]
        change q.loop ((y + a • planeDir 1) 0 : FloerTime) = q.loop (y 0 : FloerTime)
        rw [h0]
      change η (y + a • planeDir 1) (planeRot v) =
        -((x₀.raw.path.J (y 1)).endo (x₀.raw.liftMap y) (η (y + a • planeDir 1) v))
      rw [hJ, ← hpt]; exact hy v
    · exact sq_alongSet_shift S_q m.choice (four_le_pred_order x₀) (Nat.sub_le _ _) a (hcomp d)
  exact exists_clm_of_carrier_map (target_controlled m.choice) (target_controlled m.choice)
    m.isRealization m.isRealization
    (fun η hη h0 => targetSpace_ae_zero_of_nrm_zero m.choice hη h0) Llin hmem
    (fun η _ hae => (measurePreserving_add_right volume (a • planeDir 1)).quasiMeasurePreserving.ae hae)
    (fun f _ hf => (measurePreserving_add_right volume (a • planeDir 1)).quasiMeasurePreserving.ae hf)

def sqShiftSrc {m₁ : FloerModelledDatum T p q k δ} {A₁ : FloerTube q}
    (S_q : ConstOrbitSetup m₁ A₁) (a : ℝ) : S_q.g.W →L[ℝ] S_q.g.W :=
  (exists_sq_shift_src S_q a).choose

theorem sqShiftSrc_rep {m₁ : FloerModelledDatum T p q k δ} {A₁ : FloerTube q}
    (S_q : ConstOrbitSetup m₁ A₁) (a : ℝ) (w : S_q.g.W) (ξ : PlaneCoord → T.E)
    (hξ : S_q.g.toTrivialization.srcRef.rel w ξ) :
    S_q.g.toTrivialization.srcRef.rel (sqShiftSrc S_q a w) (fun y => ξ (y + a • planeDir 1)) :=
  (exists_sq_shift_src S_q a).choose_spec w ξ hξ

def sqShiftTgt {m₁ : FloerModelledDatum T p q k δ} {A₁ : FloerTube q}
    (S_q : ConstOrbitSetup m₁ A₁) (a : ℝ) : S_q.g.Y →L[ℝ] S_q.g.Y :=
  (exists_sq_shift_tgt S_q a).choose

theorem sqShiftTgt_rep {m₁ : FloerModelledDatum T p q k δ} {A₁ : FloerTube q}
    (S_q : ConstOrbitSetup m₁ A₁) (a : ℝ) (w : S_q.g.Y) (η : PlaneCoord → (PlaneCoord →L[ℝ] T.E))
    (hη : S_q.g.toTrivialization.tgtRef.rel w η) :
    S_q.g.toTrivialization.tgtRef.rel (sqShiftTgt S_q a w) (fun y => η (y + a • planeDir 1)) :=
  (exists_sq_shift_tgt S_q a).choose_spec w η hη

theorem sqShiftSrc_comp {m₁ : FloerModelledDatum T p q k δ} {A₁ : FloerTube q}
    (S_q : ConstOrbitSetup m₁ A₁) (a b : ℝ) :
    (sqShiftSrc S_q a).comp (sqShiftSrc S_q b) = sqShiftSrc S_q (a + b) := by
  ext w
  obtain ⟨ξ, hξ⟩ := S_q.g.toTrivialization.srcRef.isRealization.exists_rep w
  have h1 := sqShiftSrc_rep S_q a _ _ (sqShiftSrc_rep S_q b w ξ hξ)
  have h2 := sqShiftSrc_rep S_q (a + b) w ξ hξ
  exact src_eq_of_rep_ae S_q.g.toTrivialization.srcRef h1 h2 (Filter.Eventually.of_forall fun y => by
    have heq : y + a • planeDir 1 + b • planeDir 1 = y + (a + b) • planeDir 1 := by
      rw [add_smul, add_assoc]
    rw [heq])

theorem sqShiftTgt_comp {m₁ : FloerModelledDatum T p q k δ} {A₁ : FloerTube q}
    (S_q : ConstOrbitSetup m₁ A₁) (a b : ℝ) :
    (sqShiftTgt S_q a).comp (sqShiftTgt S_q b) = sqShiftTgt S_q (a + b) := by
  ext w
  obtain ⟨η, hη⟩ := S_q.g.toTrivialization.tgtRef.isRealization.exists_rep w
  have h1 := sqShiftTgt_rep S_q a _ _ (sqShiftTgt_rep S_q b w η hη)
  have h2 := sqShiftTgt_rep S_q (a + b) w η hη
  exact tgt_eq_of_rep_ae S_q.g.toTrivialization.tgtRef h1 h2 (Filter.Eventually.of_forall fun y => by
    have heq : y + a • planeDir 1 + b • planeDir 1 = y + (a + b) • planeDir 1 := by
      rw [add_smul, add_assoc]
    rw [heq])

/-- `pull S_q.D sq` commutes with axial shifts `sqShiftSrc a` / `sqShiftTgt a`. -/
theorem pull_sq_comm_shift {m₁ : FloerModelledDatum T p q k δ} {A₁ : FloerTube q}
    (S_q : ConstOrbitSetup m₁ A₁) (a : ℝ) (w : S_q.g.W) :
    S_q.g.toTrivialization.pull S_q.D ⟨S_q.sq.includeData, S_q.hsq_Uq⟩ (sqShiftSrc S_q a w) =
      sqShiftTgt S_q a (S_q.g.toTrivialization.pull S_q.D ⟨S_q.sq.includeData, S_q.hsq_Uq⟩ w) := by
  let x₀ : S_q.Uq := ⟨S_q.sq.includeData, S_q.hsq_Uq⟩
  have hsrc_id : ∀ y : PlaneCoord, ∀ v : T.E,
      S_q.g.toTrivialization.srcTransport x₀ y v = v := fun y v => by
    have h1 := S_q.g.srcTransport_eq x₀ y v
    change S_q.g.toTrivialization.srcTransport x₀ y v =
      S_q.g.transport.map (S_q.sq.map.outward true y) (S_q.sq.map.outward true y) v at h1
    rw [h1, S_q.g.transport.map_diag]; rfl
  have htgt_id : ∀ y : PlaneCoord, ∀ v : T.E,
      S_q.g.toTrivialization.tgtTransport x₀ y v = v := fun y v => by
    have h1 := S_q.g.tgtTransport_eq x₀ y v
    change S_q.g.toTrivialization.tgtTransport x₀ y v =
      S_q.g.transport.complexMap (S_q.sq.path.J (y 1)) (S_q.sq.path.J (y 1))
        (S_q.sq.map.outward true y) (S_q.sq.map.outward true y) v at h1
    rw [h1]
    let p₀ : T.M := S_q.sq.map.outward true y
    let v' : TangentSpace T.I p₀ := v
    have hJsq : (S_q.sq.path.J (y 1)).endo p₀ ((S_q.sq.path.J (y 1)).endo p₀ v') = -v' :=
      (S_q.sq.path.J (y 1)).sq p₀ v'
    have hcalc : (1 / 2 : ℝ) • (v' - (S_q.sq.path.J (y 1)).endo p₀ ((S_q.sq.path.J (y 1)).endo p₀ v')) = v' := by
      rw [hJsq, sub_neg_eq_add, ← two_smul ℝ v', smul_smul]; norm_num
    simp only [FloerRealTransport.complexMap, S_q.g.transport.map_diag,
      ContinuousLinearMap.id_comp, ContinuousLinearMap.comp_id, ContinuousLinearMap.smul_apply,
      ContinuousLinearMap.sub_apply, ContinuousLinearMap.id_apply, ContinuousLinearMap.comp_apply]
    exact hcalc
  obtain ⟨ξ, hξ⟩ := S_q.g.toTrivialization.srcRef.isRealization.exists_rep w
  obtain ⟨η, hη⟩ := S_q.g.toTrivialization.tgtRef.isRealization.exists_rep
    (S_q.g.toTrivialization.pull S_q.D x₀ w)
  obtain ⟨η', hη'⟩ := S_q.g.toTrivialization.tgtRef.isRealization.exists_rep
    (S_q.g.toTrivialization.pull S_q.D x₀ (sqShiftSrc S_q a w))
  have hξ_ws : (S_q.g.toTrivialization.srcModel x₀).rel (S_q.g.toTrivialization.srcIso x₀ w) ξ := by
    have h1 := S_q.g.toTrivialization.src_rep x₀ w ξ hξ
    have heq : floerTransportSection (S_q.g.toTrivialization.srcTransport x₀) ξ = ξ :=
      funext fun y => hsrc_id y (ξ y)
    rwa [heq] at h1
  have hξ_sh_ws : (S_q.g.toTrivialization.srcModel x₀).rel
      (S_q.g.toTrivialization.srcIso x₀ (sqShiftSrc S_q a w)) (fun y => ξ (y + a • planeDir 1)) := by
    have h1 := S_q.g.toTrivialization.src_rep x₀ (sqShiftSrc S_q a w) _ (sqShiftSrc_rep S_q a w ξ hξ)
    have heq : floerTransportSection (S_q.g.toTrivialization.srcTransport x₀) (fun y => ξ (y + a • planeDir 1)) =
        fun y => ξ (y + a • planeDir 1) := funext fun y => hsrc_id y _
    rwa [heq] at h1
  have hη_ys : (S_q.g.toTrivialization.tgtModel x₀).rel
      (S_q.D x₀ (S_q.g.toTrivialization.srcIso x₀ w)) η := by
    have h1 := S_q.g.toTrivialization.tgt_rep x₀ (S_q.g.toTrivialization.pull S_q.D x₀ w) η hη
    have h2 : S_q.g.toTrivialization.tgtIso x₀ (S_q.g.toTrivialization.pull S_q.D x₀ w) =
        S_q.D x₀ (S_q.g.toTrivialization.srcIso x₀ w) := by
      dsimp only [FloerTrivialization.pull]; simp
    rw [h2] at h1
    have heq : floerTransportForm (S_q.g.toTrivialization.tgtTransport x₀) η = η := by
      ext y v; exact htgt_id y (η y v)
    rwa [heq] at h1
  have hη'_ys : (S_q.g.toTrivialization.tgtModel x₀).rel
      (S_q.D x₀ (S_q.g.toTrivialization.srcIso x₀ (sqShiftSrc S_q a w))) η' := by
    have h1 := S_q.g.toTrivialization.tgt_rep x₀ (S_q.g.toTrivialization.pull S_q.D x₀ (sqShiftSrc S_q a w)) η' hη'
    have h2 : S_q.g.toTrivialization.tgtIso x₀ (S_q.g.toTrivialization.pull S_q.D x₀ (sqShiftSrc S_q a w)) =
        S_q.D x₀ (S_q.g.toTrivialization.srcIso x₀ (sqShiftSrc S_q a w)) := by
      dsimp only [FloerTrivialization.pull]; simp
    rw [h2] at h1
    have heq : floerTransportForm (S_q.g.toTrivialization.tgtTransport x₀) η' = η' := by
      ext y v; exact htgt_id y (η' y v)
    rwa [heq] at h1
  have hleib := floerStageDeriv_shift_leibniz (s₁ := S_q.sq) (s₂ := S_q.sq) (S_q.hD x₀) (S_q.hD x₀)
    Set.univ isOpen_univ a
    (fun s _ => by rw [S_q.sq_eq]; rfl)
    (fun s _ => by rw [S_q.sq_eq]; rfl)
    (fun y _ => by
      change S_q.sq.includeData.1.raw.map.outward true y =
        S_q.sq.includeData.1.raw.map.outward true (y + a • planeDir 1)
      rw [sq_outward_eq S_q, sq_outward_eq S_q]
      have h0 : (y + a • planeDir 1) 0 = y 0 := by simp [planeDir]
      rw [h0])
    (a := fun _ => (1 : ℝ)) contDiff_const
    hξ_ws hη_ys hξ_sh_ws hη'_ys
    (Filter.Eventually.of_forall fun y => by rw [one_smul])
  have hae : ∀ᵐ y : PlaneCoord, η' y = η (y + a • planeDir 1) := by
    have h1 := hleib
    simp only [Set.mem_univ, Set.setOf_true, Measure.restrict_univ] at h1
    filter_upwards [h1] with y hy
    simpa only [one_smul, deriv_const, zero_smul, add_zero] using hy
  exact tgt_eq_of_rep_ae S_q.g.toTrivialization.tgtRef hη'
    (sqShiftTgt_rep S_q a _ η hη) hae

end SqShifts

/-! ### 2. Fixed `L`-independent matched norm choices and constants -/

section FixedConstants

variable {T : FloerTarget} {p q r : FloerEnd T} {k : ℕ} {δ : ℝ}

/-- Helper: extract norm equivalence bounds between two source models of the same datum. -/
private theorem exists_source_model_equiv_const {x : FloerOperatorDatum} {W : Type}
    [NormedAddCommGroup W] [NormedSpace ℝ W] [CompleteSpace W]
    (m : FloerSourceModel x W) (c : FloerNormChoice x.raw) :
    ∃ C : ℝ, 0 < C ∧ ∀ (w : W) (ξ : PlaneCoord → x.raw.target.E), m.rel w ξ →
      c.sourceNorm ξ ≤ C * ‖w‖ ∧ ‖w‖ ≤ C * c.sourceNorm ξ := by
  obtain ⟨W', _, _, _, m', hm'c⟩ := FloerModels.proved.1 x c
  obtain ⟨e, he, _⟩ := FloerModels.proved.2.2.1 x W W' m m'
  let C : ℝ := max ‖(e : W →L[ℝ] W')‖ ‖(e.symm : W' →L[ℝ] W)‖ + 1
  have hC0 : 0 < C := by
    have : (0 : ℝ) ≤ max ‖(e : W →L[ℝ] W')‖ ‖(e.symm : W' →L[ℝ] W)‖ :=
      le_trans (norm_nonneg _) (le_max_left _ _)
    dsimp [C]; linarith
  refine ⟨C, hC0, fun w ξ hξ => ?_⟩
  have hξ' : m'.rel (e w) ξ := he w ξ hξ
  have hn' : ‖e w‖ = c.sourceNorm ξ := by
    have h1 := m'.isRealization.norm_rep (e w) ξ hξ'
    rwa [hm'c] at h1
  refine ⟨?_, ?_⟩
  · rw [← hn']
    exact (e.toContinuousLinearMap.le_opNorm w).trans
      (mul_le_mul_of_nonneg_right (by dsimp [C]; linarith [le_max_left ‖(e : W →L[ℝ] W')‖ ‖(e.symm : W' →L[ℝ] W)‖]) (norm_nonneg w))
  · have h1 : ‖e.symm (e w)‖ ≤ ‖(e.symm : W' →L[ℝ] W)‖ * ‖e w‖ :=
      e.symm.toContinuousLinearMap.le_opNorm (e w)
    rw [ContinuousLinearEquiv.symm_apply_apply, hn'] at h1
    exact h1.trans (mul_le_mul_of_nonneg_right (by dsimp [C]; linarith [le_max_right ‖(e : W →L[ℝ] W')‖ ‖(e.symm : W' →L[ℝ] W)‖])
      (by rw [← hn']; exact norm_nonneg _))

/-- Helper: extract norm equivalence bounds between two target models of the same datum. -/
private theorem exists_target_model_equiv_const {x : FloerOperatorDatum} {Y : Type}
    [NormedAddCommGroup Y] [NormedSpace ℝ Y] [CompleteSpace Y]
    (m : FloerTargetModel x Y) (c : FloerNormChoice x.raw) :
    ∃ C : ℝ, 0 < C ∧ ∀ (w : Y) (η : PlaneCoord → (PlaneCoord →L[ℝ] x.raw.target.E)), m.rel w η →
      c.targetNorm η ≤ C * ‖w‖ ∧ ‖w‖ ≤ C * c.targetNorm η := by
  obtain ⟨Y', _, _, _, m', hm'c⟩ := FloerModels.proved.2.1 x c
  obtain ⟨e, he, _⟩ := FloerModels.proved.2.2.2 x Y Y' m m'
  let C : ℝ := max ‖(e : Y →L[ℝ] Y')‖ ‖(e.symm : Y' →L[ℝ] Y)‖ + 1
  have hC0 : 0 < C := by
    have : (0 : ℝ) ≤ max ‖(e : Y →L[ℝ] Y')‖ ‖(e.symm : Y' →L[ℝ] Y)‖ :=
      le_trans (norm_nonneg _) (le_max_left _ _)
    dsimp [C]; linarith
  refine ⟨C, hC0, fun w η hη => ?_⟩
  have hη' : m'.rel (e w) η := he w η hη
  have hn' : ‖e w‖ = c.targetNorm η := by
    have h1 := m'.isRealization.norm_rep (e w) η hη'
    rwa [hm'c] at h1
  refine ⟨?_, ?_⟩
  · rw [← hn']
    exact (e.toContinuousLinearMap.le_opNorm w).trans
      (mul_le_mul_of_nonneg_right (by dsimp [C]; linarith [le_max_left ‖(e : Y →L[ℝ] Y')‖ ‖(e.symm : Y' →L[ℝ] Y)‖]) (norm_nonneg w))
  · have h1 : ‖e.symm (e w)‖ ≤ ‖(e.symm : Y' →L[ℝ] Y)‖ * ‖e w‖ :=
      e.symm.toContinuousLinearMap.le_opNorm (e w)
    rw [ContinuousLinearEquiv.symm_apply_apply, hn'] at h1
    exact h1.trans (mul_le_mul_of_nonneg_right (by dsimp [C]; linarith [le_max_right ‖(e : Y →L[ℝ] Y')‖ ‖(e.symm : Y' →L[ℝ] Y)‖])
      (by rw [← hn']; exact norm_nonneg _))

/-- Fixed `L`-independent matched norm choices and constants for `(m₁, m₂, S_q)`. -/
structure FixedGluingConstants (m₁ : FloerModelledDatum T p q k δ)
    (m₂ : FloerModelledDatum T q r k δ) (A₁ : FloerTube q)
    (S_q : ConstOrbitSetup m₁ A₁) : Type 1 where
  c₁_src : FloerNormChoice m₁.stage.includeData.1.raw
  c₁_src_tube : c₁_src.tube false = S_q.g.toTrivialization.srcRef.choice.tube false
  c₁_tgt : FloerNormChoice m₁.stage.includeData.1.raw
  c₁_tgt_tube : c₁_tgt.tube false = S_q.g.toTrivialization.tgtRef.choice.tube false
  c₂_src : FloerNormChoice m₂.stage.includeData.1.raw
  c₂_src_tube : c₂_src.tube true = S_q.g.toTrivialization.srcRef.choice.tube true
  c₂_tgt : FloerNormChoice m₂.stage.includeData.1.raw
  c₂_tgt_tube : c₂_tgt.tube true = S_q.g.toTrivialization.tgtRef.choice.tube true
  csq_src_swap : FloerNormChoice S_q.sq.includeData.1.raw
  csq_src_swap_true : csq_src_swap.tube true = S_q.g.toTrivialization.srcRef.choice.tube false
  csq_src_swap_false : csq_src_swap.tube false = S_q.g.toTrivialization.srcRef.choice.tube true
  csq_tgt_swap : FloerNormChoice S_q.sq.includeData.1.raw
  csq_tgt_swap_true : csq_tgt_swap.tube true = S_q.g.toTrivialization.tgtRef.choice.tube false
  csq_tgt_swap_false : csq_tgt_swap.tube false = S_q.g.toTrivialization.tgtRef.choice.tube true
  M_all : ℝ
  hM_all_ge : 4 ≤ M_all
  hM_c₁_src : c₁_src.cut < M_all ∧ ∀ j y, y ∈ (c₁_src.patch j).region → |y 1| < M_all
  hM_c₁_tgt : c₁_tgt.cut < M_all ∧ ∀ j y, y ∈ (c₁_tgt.patch j).region → |y 1| < M_all
  hM_c₂_src : c₂_src.cut < M_all ∧ ∀ j y, y ∈ (c₂_src.patch j).region → |y 1| < M_all
  hM_c₂_tgt : c₂_tgt.cut < M_all ∧ ∀ j y, y ∈ (c₂_tgt.patch j).region → |y 1| < M_all
  hM_q_src : S_q.g.toTrivialization.srcRef.choice.cut < M_all ∧
    ∀ j y, y ∈ (S_q.g.toTrivialization.srcRef.choice.patch j).region → |y 1| < M_all
  hM_q_tgt : S_q.g.toTrivialization.tgtRef.choice.cut < M_all ∧
    ∀ j y, y ∈ (S_q.g.toTrivialization.tgtRef.choice.patch j).region → |y 1| < M_all
  hM_swap_src : csq_src_swap.cut < M_all ∧ ∀ j y, y ∈ (csq_src_swap.patch j).region → |y 1| < M_all
  hM_swap_tgt : csq_tgt_swap.cut < M_all ∧ ∀ j y, y ∈ (csq_tgt_swap.patch j).region → |y 1| < M_all
  C_eq : ℝ
  hC_eq_pos : 1 ≤ C_eq
  h_m1_src : ∀ (w : m₁.W) (ξ : PlaneCoord → T.E), m₁.src.rel w ξ →
    c₁_src.sourceNorm ξ ≤ C_eq * ‖w‖ ∧ ‖w‖ ≤ C_eq * c₁_src.sourceNorm ξ
  h_m1_tgt : ∀ (w : m₁.Y) (η : PlaneCoord → (PlaneCoord →L[ℝ] T.E)), m₁.tgt.rel w η →
    c₁_tgt.targetNorm η ≤ C_eq * ‖w‖ ∧ ‖w‖ ≤ C_eq * c₁_tgt.targetNorm η
  h_m2_src : ∀ (w : m₂.W) (ξ : PlaneCoord → T.E), m₂.src.rel w ξ →
    c₂_src.sourceNorm ξ ≤ C_eq * ‖w‖ ∧ ‖w‖ ≤ C_eq * c₂_src.sourceNorm ξ
  h_m2_tgt : ∀ (w : m₂.Y) (η : PlaneCoord → (PlaneCoord →L[ℝ] T.E)), m₂.tgt.rel w η →
    c₂_tgt.targetNorm η ≤ C_eq * ‖w‖ ∧ ‖w‖ ≤ C_eq * c₂_tgt.targetNorm η
  h_swap_src : ∀ (w : S_q.g.W) (ξ : PlaneCoord → T.E), S_q.g.toTrivialization.srcRef.rel w ξ →
    csq_src_swap.sourceNorm ξ ≤ C_eq * ‖w‖ ∧ ‖w‖ ≤ C_eq * csq_src_swap.sourceNorm ξ
  h_swap_tgt : ∀ (w : S_q.g.Y) (η : PlaneCoord → (PlaneCoord →L[ℝ] T.E)), S_q.g.toTrivialization.tgtRef.rel w η →
    csq_tgt_swap.targetNorm η ≤ C_eq * ‖w‖ ∧ ‖w‖ ≤ C_eq * csq_tgt_swap.targetNorm η
  C_iso : ℝ
  hC_iso_pos : 0 < C_iso
  V_iso : Set (FloerStage T q q k δ 0)
  hV_iso_nhds : V_iso ∈ @nhds _ (FloerStage.standard T q q k δ 0) S_q.sq
  hV_iso : ∀ a ∈ V_iso, ∃ ha : a.includeData ∈ S_q.Uq,
    (∀ w : S_q.g.W, ‖S_q.g.toTrivialization.srcIso ⟨a.includeData, ha⟩ w‖ ≤ C_iso * ‖w‖ ∧
      ‖w‖ ≤ C_iso * ‖S_q.g.toTrivialization.srcIso ⟨a.includeData, ha⟩ w‖) ∧
    (∀ y : S_q.g.Y, ‖S_q.g.toTrivialization.tgtIso ⟨a.includeData, ha⟩ y‖ ≤ C_iso * ‖y‖ ∧
      ‖y‖ ≤ C_iso * ‖S_q.g.toTrivialization.tgtIso ⟨a.includeData, ha⟩ y‖)
  a₀ : ℝ
  ha₀_eq : a₀ = M_all + 4
  C_a₀ : ℝ
  hC_a₀_pos : 1 ≤ C_a₀
  h_sh_a₀_src : ‖sqShiftSrc S_q a₀‖ ≤ C_a₀ ∧ ‖sqShiftSrc S_q (-a₀)‖ ≤ C_a₀
  h_sh_a₀_tgt : ‖sqShiftTgt S_q a₀‖ ≤ C_a₀ ∧ ‖sqShiftTgt S_q (-a₀)‖ ≤ C_a₀

/-- Existence of `FixedGluingConstants m₁ m₂ A₁ S_q`. -/
theorem exists_fixedGluingConstants (m₁ : FloerModelledDatum T p q k δ)
    (m₂ : FloerModelledDatum T q r k δ) (A₁ : FloerTube q)
    (S_q : ConstOrbitSetup m₁ A₁) :
    Nonempty (FixedGluingConstants m₁ m₂ A₁ S_q) := by
  let cq_s := S_q.g.toTrivialization.srcRef.choice
  let cq_t := S_q.g.toTrivialization.tgtRef.choice
  obtain ⟨c₁_src, hc₁_s⟩ := exists_normChoice_with_tubes m₁.stage.includeData.1.raw
    (fun b => match b with | true => m₁.src.choice.tube true | false => cq_s.tube false)
  obtain ⟨c₁_tgt, hc₁_t⟩ := exists_normChoice_with_tubes m₁.stage.includeData.1.raw
    (fun b => match b with | true => m₁.tgt.choice.tube true | false => cq_t.tube false)
  obtain ⟨c₂_src, hc₂_s⟩ := exists_normChoice_with_tubes m₂.stage.includeData.1.raw
    (fun b => match b with | true => cq_s.tube true | false => m₂.src.choice.tube false)
  obtain ⟨c₂_tgt, hc₂_t⟩ := exists_normChoice_with_tubes m₂.stage.includeData.1.raw
    (fun b => match b with | true => cq_t.tube true | false => m₂.tgt.choice.tube false)
  obtain ⟨csq_s, hcsq_s⟩ := exists_normChoice_with_tubes S_q.sq.includeData.1.raw
    (fun b => match b with | true => cq_s.tube false | false => cq_s.tube true)
  obtain ⟨csq_t, hcsq_t⟩ := exists_normChoice_with_tubes S_q.sq.includeData.1.raw
    (fun b => match b with | true => cq_t.tube false | false => cq_t.tube true)
  obtain ⟨M1, hM1c, hM1p⟩ := exists_normChoice_patch_bound c₁_src
  obtain ⟨M2, hM2c, hM2p⟩ := exists_normChoice_patch_bound c₁_tgt
  obtain ⟨M3, hM3c, hM3p⟩ := exists_normChoice_patch_bound c₂_src
  obtain ⟨M4, hM4c, hM4p⟩ := exists_normChoice_patch_bound c₂_tgt
  obtain ⟨M5, hM5c, hM5p⟩ := exists_normChoice_patch_bound cq_s
  obtain ⟨M6, hM6c, hM6p⟩ := exists_normChoice_patch_bound cq_t
  obtain ⟨M7, hM7c, hM7p⟩ := exists_normChoice_patch_bound csq_s
  obtain ⟨M8, hM8c, hM8p⟩ := exists_normChoice_patch_bound csq_t
  let M_all : ℝ := max 4 (max (max (max M1 M2) (max M3 M4)) (max (max M5 M6) (max M7 M8))) + 1
  have hM_all_ge : 4 ≤ M_all := by dsimp [M_all]; linarith [le_max_left 4 (max (max (max M1 M2) (max M3 M4)) (max (max M5 M6) (max M7 M8)))]
  have hM1 : M1 < M_all := by
    have h := le_trans (le_trans (le_trans (le_max_left M1 M2) (le_max_left _ _)) (le_max_left _ _))
      (le_max_right 4 (max (max (max M1 M2) (max M3 M4)) (max (max M5 M6) (max M7 M8))))
    dsimp [M_all]; linarith
  have hM2 : M2 < M_all := by
    have h := le_trans (le_trans (le_trans (le_max_right M1 M2) (le_max_left _ _)) (le_max_left _ _))
      (le_max_right 4 (max (max (max M1 M2) (max M3 M4)) (max (max M5 M6) (max M7 M8))))
    dsimp [M_all]; linarith
  have hM3 : M3 < M_all := by
    have h := le_trans (le_trans (le_trans (le_max_left M3 M4) (le_max_right _ _)) (le_max_left _ _))
      (le_max_right 4 (max (max (max M1 M2) (max M3 M4)) (max (max M5 M6) (max M7 M8))))
    dsimp [M_all]; linarith
  have hM4 : M4 < M_all := by
    have h := le_trans (le_trans (le_trans (le_max_right M3 M4) (le_max_right _ _)) (le_max_left _ _))
      (le_max_right 4 (max (max (max M1 M2) (max M3 M4)) (max (max M5 M6) (max M7 M8))))
    dsimp [M_all]; linarith
  have hM5 : M5 < M_all := by
    have h := le_trans (le_trans (le_trans (le_max_left M5 M6) (le_max_left _ _)) (le_max_right _ _))
      (le_max_right 4 (max (max (max M1 M2) (max M3 M4)) (max (max M5 M6) (max M7 M8))))
    dsimp [M_all]; linarith
  have hM6 : M6 < M_all := by
    have h := le_trans (le_trans (le_trans (le_max_right M5 M6) (le_max_left _ _)) (le_max_right _ _))
      (le_max_right 4 (max (max (max M1 M2) (max M3 M4)) (max (max M5 M6) (max M7 M8))))
    dsimp [M_all]; linarith
  have hM7 : M7 < M_all := by
    have h := le_trans (le_trans (le_trans (le_max_left M7 M8) (le_max_right _ _)) (le_max_right _ _))
      (le_max_right 4 (max (max (max M1 M2) (max M3 M4)) (max (max M5 M6) (max M7 M8))))
    dsimp [M_all]; linarith
  have hM8 : M8 < M_all := by
    have h := le_trans (le_trans (le_trans (le_max_right M7 M8) (le_max_right _ _)) (le_max_right _ _))
      (le_max_right 4 (max (max (max M1 M2) (max M3 M4)) (max (max M5 M6) (max M7 M8))))
    dsimp [M_all]; linarith
  obtain ⟨C1, _, hC1⟩ := exists_source_model_equiv_const m₁.src c₁_src
  obtain ⟨C2, _, hC2⟩ := exists_target_model_equiv_const m₁.tgt c₁_tgt
  obtain ⟨C3, _, hC3⟩ := exists_source_model_equiv_const m₂.src c₂_src
  obtain ⟨C4, _, hC4⟩ := exists_target_model_equiv_const m₂.tgt c₂_tgt
  obtain ⟨C5, _, hC5⟩ := exists_source_model_equiv_const S_q.g.toTrivialization.srcRef csq_s
  obtain ⟨C6, _, hC6⟩ := exists_target_model_equiv_const S_q.g.toTrivialization.tgtRef csq_t
  let C_eq : ℝ := max 1 (max (max (max C1 C2) (max C3 C4)) (max C5 C6))
  have hC1_le : C1 ≤ C_eq := le_trans (le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) (le_max_left _ _)) (le_max_right _ _)
  have hC2_le : C2 ≤ C_eq := le_trans (le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) (le_max_left _ _)) (le_max_right _ _)
  have hC3_le : C3 ≤ C_eq := le_trans (le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) (le_max_left _ _)) (le_max_right _ _)
  have hC4_le : C4 ≤ C_eq := le_trans (le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) (le_max_left _ _)) (le_max_right _ _)
  have hC5_le : C5 ≤ C_eq := le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) (le_max_right _ _)
  have hC6_le : C6 ≤ C_eq := le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) (le_max_right _ _)
  obtain ⟨C_iso, V_iso, hC_iso, hV_nh, hV_iso⟩ := S_q.iso_bounds_near_sq
  let a₀ : ℝ := M_all + 4
  let C_a₀ : ℝ := max 1 (max (max ‖sqShiftSrc S_q a₀‖ ‖sqShiftSrc S_q (-a₀)‖)
    (max ‖sqShiftTgt S_q a₀‖ ‖sqShiftTgt S_q (-a₀)‖))
  have h_le_c : ∀ {a b C₁ C₂ : ℝ}, 0 ≤ b → C₁ ≤ C₂ → a ≤ C₁ * b → a ≤ C₂ * b :=
    fun hb hle h => h.trans (mul_le_mul_of_nonneg_right hle hb)
  have hsn_nn : ∀ {X : FloerCylinderInput} (c : FloerNormChoice X) (m : ℕ) (δ : ℝ) (f : FloerAlong X),
      0 ≤ c.alongNorm m δ f := fun c m δ f =>
    add_nonneg (Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => ENNReal.toReal_nonneg)
      (Finset.sum_nonneg fun _ _ => floerTailNorm_nonneg)
  have htn_nn : ∀ {X : FloerCylinderInput} (c : FloerNormChoice X) (η : FloerForms X),
      0 ≤ c.targetNorm η := fun c η => Finset.sum_nonneg fun _ _ => hsn_nn c _ _ _
  refine ⟨{
    c₁_src := c₁_src
    c₁_src_tube := by rw [hc₁_s]
    c₁_tgt := c₁_tgt
    c₁_tgt_tube := by rw [hc₁_t]
    c₂_src := c₂_src
    c₂_src_tube := by rw [hc₂_s]
    c₂_tgt := c₂_tgt
    c₂_tgt_tube := by rw [hc₂_t]
    csq_src_swap := csq_s
    csq_src_swap_true := by rw [hcsq_s]
    csq_src_swap_false := by rw [hcsq_s]
    csq_tgt_swap := csq_t
    csq_tgt_swap_true := by rw [hcsq_t]
    csq_tgt_swap_false := by rw [hcsq_t]
    M_all := M_all
    hM_all_ge := hM_all_ge
    hM_c₁_src := ⟨lt_of_le_of_lt hM1c hM1, fun j y hy => (hM1p j y hy).trans hM1⟩
    hM_c₁_tgt := ⟨lt_of_le_of_lt hM2c hM2, fun j y hy => (hM2p j y hy).trans hM2⟩
    hM_c₂_src := ⟨lt_of_le_of_lt hM3c hM3, fun j y hy => (hM3p j y hy).trans hM3⟩
    hM_c₂_tgt := ⟨lt_of_le_of_lt hM4c hM4, fun j y hy => (hM4p j y hy).trans hM4⟩
    hM_q_src := ⟨lt_of_le_of_lt hM5c hM5, fun j y hy => (hM5p j y hy).trans hM5⟩
    hM_q_tgt := ⟨lt_of_le_of_lt hM6c hM6, fun j y hy => (hM6p j y hy).trans hM6⟩
    hM_swap_src := ⟨lt_of_le_of_lt hM7c hM7, fun j y hy => (hM7p j y hy).trans hM7⟩
    hM_swap_tgt := ⟨lt_of_le_of_lt hM8c hM8, fun j y hy => (hM8p j y hy).trans hM8⟩
    C_eq := C_eq
    hC_eq_pos := le_max_left _ _
    h_m1_src := fun w ξ hξ => ⟨h_le_c (norm_nonneg w) hC1_le (hC1 w ξ hξ).1,
      h_le_c (hsn_nn c₁_src _ _ _) hC1_le (hC1 w ξ hξ).2⟩
    h_m1_tgt := fun w η hη => ⟨h_le_c (norm_nonneg w) hC2_le (hC2 w η hη).1,
      h_le_c (htn_nn c₁_tgt _) hC2_le (hC2 w η hη).2⟩
    h_m2_src := fun w ξ hξ => ⟨h_le_c (norm_nonneg w) hC3_le (hC3 w ξ hξ).1,
      h_le_c (hsn_nn c₂_src _ _ _) hC3_le (hC3 w ξ hξ).2⟩
    h_m2_tgt := fun w η hη => ⟨h_le_c (norm_nonneg w) hC4_le (hC4 w η hη).1,
      h_le_c (htn_nn c₂_tgt _) hC4_le (hC4 w η hη).2⟩
    h_swap_src := fun w ξ hξ => ⟨h_le_c (norm_nonneg w) hC5_le (hC5 w ξ hξ).1,
      h_le_c (hsn_nn csq_s _ _ _) hC5_le (hC5 w ξ hξ).2⟩
    h_swap_tgt := fun w η hη => ⟨h_le_c (norm_nonneg w) hC6_le (hC6 w η hη).1,
      h_le_c (htn_nn csq_t _) hC6_le (hC6 w η hη).2⟩
    C_iso := C_iso
    hC_iso_pos := hC_iso
    V_iso := V_iso
    hV_iso_nhds := hV_nh
    hV_iso := hV_iso
    a₀ := a₀
    ha₀_eq := rfl
    C_a₀ := C_a₀
    hC_a₀_pos := le_max_left _ _
    h_sh_a₀_src := ⟨le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) (le_max_right _ _),
      le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) (le_max_right _ _)⟩
    h_sh_a₀_tgt := ⟨le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) (le_max_right _ _),
      le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) (le_max_right _ _)⟩ }⟩

/-! ### 3. Exponential bounds for `sqShiftSrc` and `sqShiftTgt` -/

/-- `S_q.g.W` shift from negative far tail `y 1 ≤ -L + 2` toward origin by `+L`
(i.e. `sqShiftSrc (-L)`): scales norm by `≤ C_a₀ * e^{δ a₀} * e^{-δ L}`. -/
theorem sqShiftSrc_neg_to_origin_le {m₁ : FloerModelledDatum T p q k δ}
    {m₂ : FloerModelledDatum T q r k δ} {A₁ : FloerTube q} {S_q : ConstOrbitSetup m₁ A₁}
    (G : FixedGluingConstants m₁ m₂ A₁ S_q) {L : ℝ} (hL : G.a₀ + 2 ≤ L)
    (w : S_q.g.W) (ξ : PlaneCoord → T.E) (hξ : S_q.g.toTrivialization.srcRef.rel w ξ)
    (hsupp : ∀ y : PlaneCoord, -L + 2 ≤ y 1 → ξ y = 0) :
    ‖sqShiftSrc S_q (-L) w‖ ≤ G.C_a₀ * Real.exp (δ * G.a₀) * Real.exp (-δ * L) * ‖w‖ := by
  have hdecomp : sqShiftSrc S_q (-L) w = sqShiftSrc S_q (-G.a₀) (sqShiftSrc S_q (-(L - G.a₀)) w) := by
    have h1 := congrArg (fun F => F w) (sqShiftSrc_comp S_q (-G.a₀) (-(L - G.a₀)))
    have h2 : -G.a₀ + -(L - G.a₀) = -L := by ring
    rw [h2] at h1; exact h1.symm
  rw [hdecomp]
  have hstep1 : ‖sqShiftSrc S_q (-G.a₀) (sqShiftSrc S_q (-(L - G.a₀)) w)‖ ≤
      G.C_a₀ * ‖sqShiftSrc S_q (-(L - G.a₀)) w‖ :=
    ((sqShiftSrc S_q (-G.a₀)).le_opNorm _).trans
      (mul_le_mul_of_nonneg_right G.h_sh_a₀_src.2 (norm_nonneg _))
  let w₁ := sqShiftSrc S_q (-(L - G.a₀)) w
  let ξ₁ : PlaneCoord → T.E := fun y => ξ (y + (-(L - G.a₀)) • planeDir 1)
  have hξ₁ : S_q.g.toTrivialization.srcRef.rel w₁ ξ₁ := sqShiftSrc_rep S_q _ w ξ hξ
  have hsupp_ξ : ∀ y : PlaneCoord, -G.M_all ≤ y 1 → ξ y = 0 := fun y hy =>
    hsupp y (by linarith [G.ha₀_eq])
  have hsupp_ξ₁ : ∀ y : PlaneCoord, -G.M_all ≤ y 1 → ξ₁ y = 0 := fun y hy => by
    apply hsupp
    have h1 : (y + (-(L - G.a₀)) • planeDir 1) 1 = y 1 - (L - G.a₀) := by simp [planeDir]; ring
    rw [h1]; linarith [G.ha₀_eq]
  have hn_w : ‖w‖ = floerTailNorm k δ S_q.g.toTrivialization.srcRef.choice.cut
      (S_q.sq.includeData.1.raw.tubeExpr false (S_q.g.toTrivialization.srcRef.choice.tube false) ξ) := by
    rw [S_q.g.toTrivialization.srcRef.isRealization.norm_rep w ξ hξ]
    exact alongNorm_eq_tail_of_supp_neg _ G.hM_q_src.1.le G.hM_q_src.2 hsupp_ξ
  have hn_w₁ : ‖w₁‖ = floerTailNorm k δ S_q.g.toTrivialization.srcRef.choice.cut
      (S_q.sq.includeData.1.raw.tubeExpr false (S_q.g.toTrivialization.srcRef.choice.tube false) ξ₁) := by
    rw [S_q.g.toTrivialization.srcRef.isRealization.norm_rep w₁ ξ₁ hξ₁]
    exact alongNorm_eq_tail_of_supp_neg _ G.hM_q_src.1.le G.hM_q_src.2 hsupp_ξ₁
  have hteq : S_q.sq.includeData.1.raw.tubeExpr false (S_q.g.toTrivialization.srcRef.choice.tube false) ξ₁ =
      fun y => S_q.sq.includeData.1.raw.tubeExpr false (S_q.g.toTrivialization.srcRef.choice.tube false) ξ
        (y + !₂[0, -(-(L - G.a₀))]) := by
    ext y i
    have h0 : (y + !₂[0, -(-(L - G.a₀))]) 0 = y 0 := by simp
    have heq : reflectAt false y + (-(L - G.a₀)) • planeDir 1 = reflectAt false (y + !₂[0, -(-(L - G.a₀))]) := by
      ext j; fin_cases j <;> simp [reflectAt, planeDir]; ring
    have hpt : S_q.sq.includeData.1.raw.map.outward false y =
        S_q.sq.includeData.1.raw.map.outward false (y + !₂[0, -(-(L - G.a₀))]) := by
      rw [sq_outward_eq S_q, sq_outward_eq S_q, h0]
    simp only [FloerCylinderInput.tubeExpr, ξ₁, heq]
    exact mfderiv_base_congr T (congrArg (fun t : ℝ => (S_q.g.toTrivialization.srcRef.choice.tube false).log (t : FloerTime)) h0.symm) hpt _ i
  have hsh : floerTailNorm k δ S_q.g.toTrivialization.srcRef.choice.cut
      (fun y => S_q.sq.includeData.1.raw.tubeExpr false (S_q.g.toTrivialization.srcRef.choice.tube false) ξ
        (y + !₂[0, -(-(L - G.a₀))])) ≤
      Real.exp (δ * -(L - G.a₀)) * floerTailNorm k δ S_q.g.toTrivialization.srcRef.choice.cut
        (S_q.sq.includeData.1.raw.tubeExpr false (S_q.g.toTrivialization.srcRef.choice.tube false) ξ) :=
    (floerTailNorm_shift_le (s₀ := -(L - G.a₀)) (M := S_q.g.toTrivialization.srcRef.choice.cut) (by linarith)
      ((S_q.g.toTrivialization.srcRef.isRealization.rep_mem w ξ hξ).2.2 false)).2
  rw [← hteq, ← hn_w₁, ← hn_w] at hsh
  have hexp : Real.exp (δ * -(L - G.a₀)) = Real.exp (δ * G.a₀) * Real.exp (-δ * L) := by
    rw [← Real.exp_add]; congr 1; ring
  rw [hexp] at hsh
  calc ‖sqShiftSrc S_q (-G.a₀) w₁‖ ≤ G.C_a₀ * ‖w₁‖ := hstep1
    _ ≤ G.C_a₀ * (Real.exp (δ * G.a₀) * Real.exp (-δ * L) * ‖w‖) :=
        mul_le_mul_of_nonneg_left hsh (by linarith only [G.hC_a₀_pos])
    _ = G.C_a₀ * Real.exp (δ * G.a₀) * Real.exp (-δ * L) * ‖w‖ := by ring

/-- `S_q.g.W` shift from positive far tail `y 1 ≥ L - 2` toward origin by `-L`
(i.e. `sqShiftSrc L`): scales norm by `≤ C_a₀ * e^{δ a₀} * e^{-δ L}`. -/
theorem sqShiftSrc_pos_to_origin_le {m₁ : FloerModelledDatum T p q k δ}
    {m₂ : FloerModelledDatum T q r k δ} {A₁ : FloerTube q} {S_q : ConstOrbitSetup m₁ A₁}
    (G : FixedGluingConstants m₁ m₂ A₁ S_q) {L : ℝ} (hL : G.a₀ + 2 ≤ L)
    (w : S_q.g.W) (ξ : PlaneCoord → T.E) (hξ : S_q.g.toTrivialization.srcRef.rel w ξ)
    (hsupp : ∀ y : PlaneCoord, y 1 ≤ L - 2 → ξ y = 0) :
    ‖sqShiftSrc S_q L w‖ ≤ G.C_a₀ * Real.exp (δ * G.a₀) * Real.exp (-δ * L) * ‖w‖ := by
  have hdecomp : sqShiftSrc S_q L w = sqShiftSrc S_q G.a₀ (sqShiftSrc S_q (L - G.a₀) w) := by
    have h1 := congrArg (fun F => F w) (sqShiftSrc_comp S_q G.a₀ (L - G.a₀))
    have h2 : G.a₀ + (L - G.a₀) = L := by ring
    rw [h2] at h1; exact h1.symm
  rw [hdecomp]
  have hstep1 : ‖sqShiftSrc S_q G.a₀ (sqShiftSrc S_q (L - G.a₀) w)‖ ≤
      G.C_a₀ * ‖sqShiftSrc S_q (L - G.a₀) w‖ :=
    ((sqShiftSrc S_q G.a₀).le_opNorm _).trans
      (mul_le_mul_of_nonneg_right G.h_sh_a₀_src.1 (norm_nonneg _))
  let w₁ := sqShiftSrc S_q (L - G.a₀) w
  let ξ₁ : PlaneCoord → T.E := fun y => ξ (y + (L - G.a₀) • planeDir 1)
  have hξ₁ : S_q.g.toTrivialization.srcRef.rel w₁ ξ₁ := sqShiftSrc_rep S_q _ w ξ hξ
  have hsupp_ξ : ∀ y : PlaneCoord, y 1 ≤ G.M_all → ξ y = 0 := fun y hy =>
    hsupp y (by linarith [G.ha₀_eq])
  have hsupp_ξ₁ : ∀ y : PlaneCoord, y 1 ≤ G.M_all → ξ₁ y = 0 := fun y hy => by
    apply hsupp
    have h1 : (y + (L - G.a₀) • planeDir 1) 1 = y 1 + (L - G.a₀) := by simp [planeDir]
    rw [h1]; linarith [G.ha₀_eq]
  have hn_w : ‖w‖ = floerTailNorm k δ S_q.g.toTrivialization.srcRef.choice.cut
      (S_q.sq.includeData.1.raw.tubeExpr true (S_q.g.toTrivialization.srcRef.choice.tube true) ξ) := by
    rw [S_q.g.toTrivialization.srcRef.isRealization.norm_rep w ξ hξ]
    exact alongNorm_eq_tail_of_supp_pos _ G.hM_q_src.1.le G.hM_q_src.2 hsupp_ξ
  have hn_w₁ : ‖w₁‖ = floerTailNorm k δ S_q.g.toTrivialization.srcRef.choice.cut
      (S_q.sq.includeData.1.raw.tubeExpr true (S_q.g.toTrivialization.srcRef.choice.tube true) ξ₁) := by
    rw [S_q.g.toTrivialization.srcRef.isRealization.norm_rep w₁ ξ₁ hξ₁]
    exact alongNorm_eq_tail_of_supp_pos _ G.hM_q_src.1.le G.hM_q_src.2 hsupp_ξ₁
  have hteq : S_q.sq.includeData.1.raw.tubeExpr true (S_q.g.toTrivialization.srcRef.choice.tube true) ξ₁ =
      fun y => S_q.sq.includeData.1.raw.tubeExpr true (S_q.g.toTrivialization.srcRef.choice.tube true) ξ
        (y + !₂[0, -(-(L - G.a₀))]) := by
    ext y i
    have h0 : (y + !₂[0, -(-(L - G.a₀))]) 0 = y 0 := by simp
    have heq : y + (L - G.a₀) • planeDir 1 = y + !₂[0, -(-(L - G.a₀))] := by
      ext j; fin_cases j <;> simp [planeDir]
    have hpt : S_q.sq.includeData.1.raw.map.outward true y =
        S_q.sq.includeData.1.raw.map.outward true (y + !₂[0, -(-(L - G.a₀))]) := by
      rw [sq_outward_eq S_q, sq_outward_eq S_q, h0]
    simp only [FloerCylinderInput.tubeExpr, reflectAt, ite_true, ξ₁, heq]
    exact mfderiv_base_congr T (congrArg (fun t : ℝ => (S_q.g.toTrivialization.srcRef.choice.tube true).log (t : FloerTime)) h0.symm) hpt _ i
  have hsh : floerTailNorm k δ S_q.g.toTrivialization.srcRef.choice.cut
      (fun y => S_q.sq.includeData.1.raw.tubeExpr true (S_q.g.toTrivialization.srcRef.choice.tube true) ξ
        (y + !₂[0, -(-(L - G.a₀))])) ≤
      Real.exp (δ * -(L - G.a₀)) * floerTailNorm k δ S_q.g.toTrivialization.srcRef.choice.cut
        (S_q.sq.includeData.1.raw.tubeExpr true (S_q.g.toTrivialization.srcRef.choice.tube true) ξ) :=
    (floerTailNorm_shift_le (s₀ := -(L - G.a₀)) (M := S_q.g.toTrivialization.srcRef.choice.cut) (by linarith)
      ((S_q.g.toTrivialization.srcRef.isRealization.rep_mem w ξ hξ).2.2 true)).2
  rw [← hteq, ← hn_w₁, ← hn_w] at hsh
  have hexp : Real.exp (δ * -(L - G.a₀)) = Real.exp (δ * G.a₀) * Real.exp (-δ * L) := by
    rw [← Real.exp_add]; congr 1; ring
  rw [hexp] at hsh
  calc ‖sqShiftSrc S_q G.a₀ w₁‖ ≤ G.C_a₀ * ‖w₁‖ := hstep1
    _ ≤ G.C_a₀ * (Real.exp (δ * G.a₀) * Real.exp (-δ * L) * ‖w‖) :=
        mul_le_mul_of_nonneg_left hsh (by linarith only [G.hC_a₀_pos])
    _ = G.C_a₀ * Real.exp (δ * G.a₀) * Real.exp (-δ * L) * ‖w‖ := by ring

/-- `S_q.g.Y` shift from origin `|y 1| ≤ 2` to negative far tail `[-L - 2, -L + 2]`
(i.e. `sqShiftTgt L`): scales norm by `≤ C_a₀ * e^{δ L}`. -/
theorem sqShiftTgt_origin_to_neg_le {m₁ : FloerModelledDatum T p q k δ}
    {m₂ : FloerModelledDatum T q r k δ} {A₁ : FloerTube q} {S_q : ConstOrbitSetup m₁ A₁}
    (G : FixedGluingConstants m₁ m₂ A₁ S_q) {L : ℝ} (hL : G.a₀ + 4 ≤ L)
    (w : S_q.g.Y) (η : PlaneCoord → (PlaneCoord →L[ℝ] T.E))
    (hη : S_q.g.toTrivialization.tgtRef.rel w η)
    (hsupp : ∀ y : PlaneCoord, 2 ≤ |y 1| → η y = 0) :
    ‖sqShiftTgt S_q L w‖ ≤ G.C_a₀ * Real.exp (δ * L) * ‖w‖ := by
  have hdecomp : sqShiftTgt S_q L w = sqShiftTgt S_q (L - G.a₀) (sqShiftTgt S_q G.a₀ w) := by
    have h1 := congrArg (fun F => F w) (sqShiftTgt_comp S_q (L - G.a₀) G.a₀)
    have h2 : L - G.a₀ + G.a₀ = L := by ring
    rw [h2] at h1; exact h1.symm
  rw [hdecomp]
  let w₁ := sqShiftTgt S_q G.a₀ w
  let η₁ : PlaneCoord → (PlaneCoord →L[ℝ] T.E) := fun y => η (y + G.a₀ • planeDir 1)
  have hη₁ : S_q.g.toTrivialization.tgtRef.rel w₁ η₁ := sqShiftTgt_rep S_q G.a₀ w η hη
  let w₂ := sqShiftTgt S_q (L - G.a₀) w₁
  let η₂ : PlaneCoord → (PlaneCoord →L[ℝ] T.E) := fun y => η₁ (y + (L - G.a₀) • planeDir 1)
  have hη₂ : S_q.g.toTrivialization.tgtRef.rel w₂ η₂ := sqShiftTgt_rep S_q (L - G.a₀) w₁ η₁ hη₁
  have hsupp₁ : ∀ y : PlaneCoord, -G.M_all ≤ y 1 → η₁ y = 0 := fun y hy => by
    apply hsupp
    have h1 : (y + G.a₀ • planeDir 1) 1 = y 1 + G.a₀ := by simp [planeDir]
    rw [h1, abs_of_nonneg (by linarith [G.ha₀_eq])]; linarith [G.ha₀_eq]
  have hsupp₂ : ∀ y : PlaneCoord, -L + 2 ≤ y 1 → η₂ y = 0 := fun y hy => by
    apply hsupp
    have h1 : (y + (L - G.a₀) • planeDir 1 + G.a₀ • planeDir 1) 1 = y 1 + L := by simp [planeDir]; ring
    rw [h1, abs_of_nonneg (by linarith)]; linarith
  have hsupp₂_M : ∀ y : PlaneCoord, -G.M_all ≤ y 1 → η₂ y = 0 := fun y hy =>
    hsupp₂ y (by linarith [G.ha₀_eq])
  have hnorm_le : ‖w₂‖ ≤ Real.exp (δ * (L - G.a₀)) * ‖w₁‖ := by
    rw [S_q.g.toTrivialization.tgtRef.isRealization.norm_rep w₂ η₂ hη₂,
      S_q.g.toTrivialization.tgtRef.isRealization.norm_rep w₁ η₁ hη₁]
    show S_q.g.toTrivialization.tgtRef.choice.targetNorm η₂ ≤
      Real.exp (δ * (L - G.a₀)) * S_q.g.toTrivialization.tgtRef.choice.targetNorm η₁
    unfold FloerNormChoice.targetNorm
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun d _ => ?_
    rw [alongNorm_eq_tail_of_supp_neg _ G.hM_q_tgt.1.le G.hM_q_tgt.2 (fun y hy => by rw [hsupp₂_M y hy]; rfl),
      alongNorm_eq_tail_of_supp_neg _ G.hM_q_tgt.1.le G.hM_q_tgt.2 (fun y hy => by rw [hsupp₁ y hy]; rfl)]
    let Nq := S_q.g.toTrivialization.tgtRef.choice.cut
    let f₁ := S_q.sq.includeData.1.raw.tubeExpr false (S_q.g.toTrivialization.tgtRef.choice.tube false)
      (fun y => η₁ y (planeDir d))
    let f₂ := S_q.sq.includeData.1.raw.tubeExpr false (S_q.g.toTrivialization.tgtRef.choice.tube false)
      (fun y => η₂ y (planeDir d))
    have hf₂_eq : f₂ = fun y => f₁ (y + !₂[0, -(L - G.a₀)]) := by
      ext y i
      have h0 : (y + !₂[0, -(L - G.a₀)]) 0 = y 0 := by simp
      have heq : reflectAt false y + (L - G.a₀) • planeDir 1 = reflectAt false (y + !₂[0, -(L - G.a₀)]) := by
        ext j; fin_cases j <;> simp [reflectAt, planeDir]; ring
      have hpt : S_q.sq.includeData.1.raw.map.outward false y =
          S_q.sq.includeData.1.raw.map.outward false (y + !₂[0, -(L - G.a₀)]) := by
        rw [sq_outward_eq S_q, sq_outward_eq S_q, h0]
      simp only [f₂, f₁, FloerCylinderInput.tubeExpr, η₂, heq]
      exact mfderiv_base_congr T (congrArg (fun t : ℝ => (S_q.g.toTrivialization.tgtRef.choice.tube false).log (t : FloerTime)) h0.symm) hpt _ i
    have hf₁_tail : IsFloerTail (k - 1) δ Nq f₁ :=
      ((mem_targetCarrier_iff.1 (S_q.g.toTrivialization.tgtRef.isRealization.rep_mem w₁ η₁ hη₁)).2.2 d).2.2 false
    have hsh := floerTailNorm_shift_le (s₀ := L - G.a₀) (M := Nq + (L - G.a₀)) le_rfl hf₁_tail
    have hext := floerTailNorm_extend_left (N := Nq) (M := Nq + (L - G.a₀)) (ε := 1)
      (by linarith) zero_lt_one (by rw [← hf₂_eq] at hsh; exact hsh.1) (fun y hy => by
        have hneg : -L + 2 ≤ (reflectAt false y) 1 := by
          rw [reflectAt_false_coord1]
          have hcut : Nq ≤ G.M_all := G.hM_q_tgt.1.le
          linarith [G.ha₀_eq]
        simp only [f₂, FloerCylinderInput.tubeExpr, hsupp₂ _ hneg, ContinuousLinearMap.zero_apply, map_zero])
    calc floerTailNorm (k - 1) δ Nq f₂ ≤ floerTailNorm (k - 1) δ (Nq + (L - G.a₀)) f₂ := hext.2
      _ ≤ Real.exp (δ * (L - G.a₀)) * floerTailNorm (k - 1) δ Nq f₁ := by rw [hf₂_eq]; exact hsh.2
  have hexp_le : Real.exp (δ * (L - G.a₀)) ≤ Real.exp (δ * L) :=
    Real.exp_le_exp.2 (by nlinarith [m₁.stage.small.2.1, G.hM_all_ge, G.ha₀_eq])
  have hw₁_le : ‖w₁‖ ≤ G.C_a₀ * ‖w‖ :=
    ((sqShiftTgt S_q G.a₀).le_opNorm w).trans (mul_le_mul_of_nonneg_right G.h_sh_a₀_tgt.1 (norm_nonneg w))
  calc ‖w₂‖ ≤ Real.exp (δ * (L - G.a₀)) * ‖w₁‖ := hnorm_le
    _ ≤ Real.exp (δ * L) * (G.C_a₀ * ‖w‖) :=
        mul_le_mul hexp_le hw₁_le (norm_nonneg _) (Real.exp_nonneg _)
    _ = G.C_a₀ * Real.exp (δ * L) * ‖w‖ := by ring

/-- `S_q.g.Y` shift from origin `|y 1| ≤ 2` to positive far tail `[L - 2, L + 2]`
(i.e. `sqShiftTgt (-L)`): scales norm by `≤ C_a₀ * e^{δ L}`. -/
theorem sqShiftTgt_origin_to_pos_le {m₁ : FloerModelledDatum T p q k δ}
    {m₂ : FloerModelledDatum T q r k δ} {A₁ : FloerTube q} {S_q : ConstOrbitSetup m₁ A₁}
    (G : FixedGluingConstants m₁ m₂ A₁ S_q) {L : ℝ} (hL : G.a₀ + 4 ≤ L)
    (w : S_q.g.Y) (η : PlaneCoord → (PlaneCoord →L[ℝ] T.E))
    (hη : S_q.g.toTrivialization.tgtRef.rel w η)
    (hsupp : ∀ y : PlaneCoord, 2 ≤ |y 1| → η y = 0) :
    ‖sqShiftTgt S_q (-L) w‖ ≤ G.C_a₀ * Real.exp (δ * L) * ‖w‖ := by
  have hdecomp : sqShiftTgt S_q (-L) w = sqShiftTgt S_q (-(L - G.a₀)) (sqShiftTgt S_q (-G.a₀) w) := by
    have h1 := congrArg (fun F => F w) (sqShiftTgt_comp S_q (-(L - G.a₀)) (-G.a₀))
    have h2 : -(L - G.a₀) + -G.a₀ = -L := by ring
    rw [h2] at h1; exact h1.symm
  rw [hdecomp]
  let w₁ := sqShiftTgt S_q (-G.a₀) w
  let η₁ : PlaneCoord → (PlaneCoord →L[ℝ] T.E) := fun y => η (y + (-G.a₀) • planeDir 1)
  have hη₁ : S_q.g.toTrivialization.tgtRef.rel w₁ η₁ := sqShiftTgt_rep S_q (-G.a₀) w η hη
  let w₂ := sqShiftTgt S_q (-(L - G.a₀)) w₁
  let η₂ : PlaneCoord → (PlaneCoord →L[ℝ] T.E) := fun y => η₁ (y + (-(L - G.a₀)) • planeDir 1)
  have hη₂ : S_q.g.toTrivialization.tgtRef.rel w₂ η₂ := sqShiftTgt_rep S_q (-(L - G.a₀)) w₁ η₁ hη₁
  have hsupp₁ : ∀ y : PlaneCoord, y 1 ≤ G.M_all → η₁ y = 0 := fun y hy => by
    apply hsupp
    have h1 : (y + (-G.a₀) • planeDir 1) 1 = y 1 - G.a₀ := by simp [planeDir]; ring
    rw [h1, abs_of_nonpos (by linarith [G.ha₀_eq])]; linarith [G.ha₀_eq]
  have hsupp₂ : ∀ y : PlaneCoord, y 1 ≤ L - 2 → η₂ y = 0 := fun y hy => by
    apply hsupp
    have h1 : (y + (-(L - G.a₀)) • planeDir 1 + (-G.a₀) • planeDir 1) 1 = y 1 - L := by simp [planeDir]; ring
    rw [h1, abs_of_nonpos (by linarith)]; linarith
  have hsupp₂_M : ∀ y : PlaneCoord, y 1 ≤ G.M_all → η₂ y = 0 := fun y hy =>
    hsupp₂ y (by linarith [G.ha₀_eq])
  have hnorm_le : ‖w₂‖ ≤ Real.exp (δ * (L - G.a₀)) * ‖w₁‖ := by
    rw [S_q.g.toTrivialization.tgtRef.isRealization.norm_rep w₂ η₂ hη₂,
      S_q.g.toTrivialization.tgtRef.isRealization.norm_rep w₁ η₁ hη₁]
    show S_q.g.toTrivialization.tgtRef.choice.targetNorm η₂ ≤
      Real.exp (δ * (L - G.a₀)) * S_q.g.toTrivialization.tgtRef.choice.targetNorm η₁
    unfold FloerNormChoice.targetNorm
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun d _ => ?_
    rw [alongNorm_eq_tail_of_supp_pos _ G.hM_q_tgt.1.le G.hM_q_tgt.2 (fun y hy => by rw [hsupp₂_M y hy]; rfl),
      alongNorm_eq_tail_of_supp_pos _ G.hM_q_tgt.1.le G.hM_q_tgt.2 (fun y hy => by rw [hsupp₁ y hy]; rfl)]
    let Nq := S_q.g.toTrivialization.tgtRef.choice.cut
    let f₁ := S_q.sq.includeData.1.raw.tubeExpr true (S_q.g.toTrivialization.tgtRef.choice.tube true)
      (fun y => η₁ y (planeDir d))
    let f₂ := S_q.sq.includeData.1.raw.tubeExpr true (S_q.g.toTrivialization.tgtRef.choice.tube true)
      (fun y => η₂ y (planeDir d))
    have hf₂_eq : f₂ = fun y => f₁ (y + !₂[0, -(L - G.a₀)]) := by
      ext y i
      have h0 : (y + !₂[0, -(L - G.a₀)]) 0 = y 0 := by simp
      have heq : y + (-(L - G.a₀)) • planeDir 1 = y + !₂[0, -(L - G.a₀)] := by
        ext j; fin_cases j <;> simp [planeDir]
      have hpt : S_q.sq.includeData.1.raw.map.outward true y =
          S_q.sq.includeData.1.raw.map.outward true (y + !₂[0, -(L - G.a₀)]) := by
        rw [sq_outward_eq S_q, sq_outward_eq S_q, h0]
      simp only [f₂, f₁, FloerCylinderInput.tubeExpr, reflectAt, ite_true, η₂, heq]
      exact mfderiv_base_congr T (congrArg (fun t : ℝ => (S_q.g.toTrivialization.tgtRef.choice.tube true).log (t : FloerTime)) h0.symm) hpt _ i
    have hf₁_tail : IsFloerTail (k - 1) δ Nq f₁ :=
      ((mem_targetCarrier_iff.1 (S_q.g.toTrivialization.tgtRef.isRealization.rep_mem w₁ η₁ hη₁)).2.2 d).2.2 true
    have hsh := floerTailNorm_shift_le (s₀ := L - G.a₀) (M := Nq + (L - G.a₀)) le_rfl hf₁_tail
    have hext := floerTailNorm_extend_left (N := Nq) (M := Nq + (L - G.a₀)) (ε := 1)
      (by linarith) zero_lt_one (by rw [← hf₂_eq] at hsh; exact hsh.1) (fun y hy => by
        have hpos : y 1 ≤ L - 2 := by linarith [G.hM_q_tgt.1.le, G.ha₀_eq]
        simp only [f₂, FloerCylinderInput.tubeExpr, reflectAt, ite_true, hsupp₂ _ hpos,
          ContinuousLinearMap.zero_apply, map_zero])
    calc floerTailNorm (k - 1) δ Nq f₂ ≤ floerTailNorm (k - 1) δ (Nq + (L - G.a₀)) f₂ := hext.2
      _ ≤ Real.exp (δ * (L - G.a₀)) * floerTailNorm (k - 1) δ Nq f₁ := by rw [hf₂_eq]; exact hsh.2
  have hexp_le : Real.exp (δ * (L - G.a₀)) ≤ Real.exp (δ * L) :=
    Real.exp_le_exp.2 (by nlinarith [m₁.stage.small.2.1, G.hM_all_ge, G.ha₀_eq])
  have hw₁_le : ‖w₁‖ ≤ G.C_a₀ * ‖w‖ :=
    ((sqShiftTgt S_q (-G.a₀)).le_opNorm w).trans (mul_le_mul_of_nonneg_right G.h_sh_a₀_tgt.2 (norm_nonneg w))
  calc ‖w₂‖ ≤ Real.exp (δ * (L - G.a₀)) * ‖w₁‖ := hnorm_le
    _ ≤ Real.exp (δ * L) * (G.C_a₀ * ‖w‖) :=
        mul_le_mul hexp_le hw₁_le (norm_nonneg _) (Real.exp_nonneg _)
    _ = G.C_a₀ * Real.exp (δ * L) * ‖w‖ := by ring

/-- Reflected shift on `S_q.g.W` from negative far tail `y 1 ∈ [M_all - 2*L, B_supp - 2*L]`
to positive far tail `[M_all, B_supp]` via `sqShiftSrc (-2 * L)`:
scales norm by `≤ C_eq * e^{2 δ (B - L)}`. -/
theorem sqShiftSrc_neg_to_pos_le {m₁ : FloerModelledDatum T p q k δ}
    {m₂ : FloerModelledDatum T q r k δ} {A₁ : FloerTube q} {S_q : ConstOrbitSetup m₁ A₁}
    (G : FixedGluingConstants m₁ m₂ A₁ S_q) {L B_supp B : ℝ}
    (hNB : G.M_all < B_supp) (hBB : B_supp < B) (hBL : G.M_all + B < 2 * L)
    (w : S_q.g.W) (ξ : PlaneCoord → T.E) (hξ : S_q.g.toTrivialization.srcRef.rel w ξ)
    (hsupp_lo : ∀ y : PlaneCoord, y 1 ≤ G.M_all - 2 * L → ξ y = 0)
    (hsupp_hi : ∀ y : PlaneCoord, B_supp - 2 * L ≤ y 1 → ξ y = 0) :
    ‖sqShiftSrc S_q (-2 * L) w‖ ≤ G.C_eq * Real.exp (2 * δ * (B - L)) * ‖w‖ := by
  let w' := sqShiftSrc S_q (-2 * L) w
  let ξ' : PlaneCoord → T.E := fun y => ξ (y + (-2 * L) • planeDir 1)
  have hξ' : S_q.g.toTrivialization.srcRef.rel w' ξ' := sqShiftSrc_rep S_q (-2 * L) w ξ hξ
  have hsupp_ξ : ∀ y : PlaneCoord, -G.M_all ≤ y 1 → ξ y = 0 := fun y hy =>
    hsupp_hi y (by linarith)
  have hsupp_ξ'_lo : ∀ y : PlaneCoord, y 1 ≤ G.M_all → ξ' y = 0 := fun y hy => by
    apply hsupp_lo
    have h1 : (y + (-2 * L) • planeDir 1) 1 = y 1 - 2 * L := by simp [planeDir]; ring
    rw [h1]; linarith
  have hsupp_ξ'_hi : ∀ y : PlaneCoord, B_supp ≤ y 1 → ξ' y = 0 := fun y hy => by
    apply hsupp_hi
    have h1 : (y + (-2 * L) • planeDir 1) 1 = y 1 - 2 * L := by simp [planeDir]; ring
    rw [h1]; linarith
  -- Measure `w'` in `csq_src_swap` (whose `true` tube is `srcRef.choice.tube false`!)
  have hw'_le : ‖w'‖ ≤ G.C_eq * G.csq_src_swap.sourceNorm ξ' := (G.h_swap_src w' ξ' hξ').2
  have hswap_eq : G.csq_src_swap.sourceNorm ξ' =
      floerTailNorm k δ G.csq_src_swap.cut
        (S_q.sq.includeData.1.raw.tubeExpr true (S_q.g.toTrivialization.srcRef.choice.tube false) ξ') := by
    rw [← G.csq_src_swap_true]
    exact alongNorm_eq_tail_of_supp_pos G.csq_src_swap G.hM_swap_src.1.le G.hM_swap_src.2 hsupp_ξ'_lo
  have hw_eq : ‖w‖ = floerTailNorm k δ S_q.g.toTrivialization.srcRef.choice.cut
      (S_q.sq.includeData.1.raw.tubeExpr false (S_q.g.toTrivialization.srcRef.choice.tube false) ξ) := by
    rw [S_q.g.toTrivialization.srcRef.isRealization.norm_rep w ξ hξ]
    exact alongNorm_eq_tail_of_supp_neg _ G.hM_q_src.1.le G.hM_q_src.2 hsupp_ξ
  let N_max : ℝ := max G.csq_src_swap.cut S_q.g.toTrivialization.srcRef.choice.cut
  have hN_lt : N_max < G.M_all := max_lt G.hM_swap_src.1 G.hM_q_src.1
  let f := S_q.sq.includeData.1.raw.tubeExpr false (S_q.g.toTrivialization.srcRef.choice.tube false) ξ
  let g := S_q.sq.includeData.1.raw.tubeExpr true (S_q.g.toTrivialization.srcRef.choice.tube false) ξ'
  have hg_eq : g = fun y => f (reflectAxis (2 * L) y) := by
    ext y i
    have h0 : (reflectAxis (2 * L) y) 0 = y 0 := by simp [reflectAxis]
    have heq : y + (-2 * L) • planeDir 1 = reflectAt false (reflectAxis (2 * L) y) := by
      ext j; fin_cases j <;> simp [reflectAxis, reflectAt, planeDir]; ring
    have hpt : S_q.sq.includeData.1.raw.map.outward true y =
        S_q.sq.includeData.1.raw.map.outward false (reflectAxis (2 * L) y) := by
      rw [sq_outward_eq S_q, sq_outward_eq S_q, h0]
    simp only [g, f, FloerCylinderInput.tubeExpr, reflectAt, ite_true, ξ', heq]
    exact mfderiv_base_congr T (congrArg (fun t : ℝ => (S_q.g.toTrivialization.srcRef.choice.tube false).log (t : FloerTime)) h0.symm) hpt _ i
  have hf_tail : IsFloerTail k δ S_q.g.toTrivialization.srcRef.choice.cut f :=
    (S_q.g.toTrivialization.srcRef.isRealization.rep_mem w ξ hξ).2.2 false
  have hf_Nmax : IsFloerTail k δ N_max f ∧
      floerTailNorm k δ N_max f ≤ floerTailNorm k δ S_q.g.toTrivialization.srcRef.choice.cut f := by
    have hsh := floerTailNorm_shift_le (s₀ := 0) (M := N_max)
      (by rw [add_zero]; exact le_max_right G.csq_src_swap.cut S_q.g.toTrivialization.srcRef.choice.cut) hf_tail
    simpa only [neg_zero, mul_zero, Real.exp_zero, one_mul, add_zero_planeCoord] using hsh
  have hrefl := floerTailNorm_reflect_shift_le (L := L) m₁.stage.small.2.1 (hN_lt.trans hNB) hBB
    (by linarith) hf_Nmax.1 (fun y hy => by
      rw [← congrFun hg_eq y]
      simp only [g, FloerCylinderInput.tubeExpr, reflectAt, ite_true, hsupp_ξ'_hi y hy, map_zero])
  have hext := floerTailNorm_extend_left (N := G.csq_src_swap.cut) (M := N_max) (ε := G.M_all - N_max)
    (le_max_left _ _) (by linarith) (by rw [← hg_eq] at hrefl; exact hrefl.1)
    (fun y hy => by
      have hle : y 1 ≤ G.M_all := by linarith
      simp only [g, FloerCylinderInput.tubeExpr, reflectAt, ite_true, hsupp_ξ'_lo y hle, map_zero])
  have htail_le : floerTailNorm k δ G.csq_src_swap.cut g ≤ Real.exp (2 * δ * (B - L)) * ‖w‖ := by
    calc floerTailNorm k δ G.csq_src_swap.cut g
        ≤ floerTailNorm k δ N_max g := hext.2
      _ ≤ Real.exp (2 * δ * (B - L)) * floerTailNorm k δ N_max f := by rw [hg_eq]; exact hrefl.2
      _ ≤ Real.exp (2 * δ * (B - L)) * floerTailNorm k δ S_q.g.toTrivialization.srcRef.choice.cut f :=
          mul_le_mul_of_nonneg_left hf_Nmax.2 (Real.exp_nonneg _)
      _ = Real.exp (2 * δ * (B - L)) * ‖w‖ := by rw [hw_eq]
  calc ‖w'‖ ≤ G.C_eq * G.csq_src_swap.sourceNorm ξ' := hw'_le
    _ = G.C_eq * floerTailNorm k δ G.csq_src_swap.cut g := by rw [hswap_eq]
    _ ≤ G.C_eq * (Real.exp (2 * δ * (B - L)) * ‖w‖) :=
        mul_le_mul_of_nonneg_left htail_le (by linarith only [G.hC_eq_pos])
    _ = G.C_eq * Real.exp (2 * δ * (B - L)) * ‖w‖ := by ring

/-- Reflected shift on `S_q.g.W` from positive far tail `y 1 ∈ [2*L - B_supp, 2*L - M_all]`
to negative far tail `[-B_supp, -M_all]` via `sqShiftSrc (2 * L)`:
scales norm by `≤ C_eq * e^{2 δ (B - L)}`. -/
theorem sqShiftSrc_pos_to_neg_le {m₁ : FloerModelledDatum T p q k δ}
    {m₂ : FloerModelledDatum T q r k δ} {A₁ : FloerTube q} {S_q : ConstOrbitSetup m₁ A₁}
    (G : FixedGluingConstants m₁ m₂ A₁ S_q) {L B_supp B : ℝ}
    (hNB : G.M_all < B_supp) (hBB : B_supp < B) (hBL : G.M_all + B < 2 * L)
    (w : S_q.g.W) (ξ : PlaneCoord → T.E) (hξ : S_q.g.toTrivialization.srcRef.rel w ξ)
    (hsupp_lo : ∀ y : PlaneCoord, y 1 ≤ 2 * L - B_supp → ξ y = 0)
    (hsupp_hi : ∀ y : PlaneCoord, 2 * L - G.M_all ≤ y 1 → ξ y = 0) :
    ‖sqShiftSrc S_q (2 * L) w‖ ≤ G.C_eq * Real.exp (2 * δ * (B - L)) * ‖w‖ := by
  let w' := sqShiftSrc S_q (2 * L) w
  let ξ' : PlaneCoord → T.E := fun y => ξ (y + (2 * L) • planeDir 1)
  have hξ' : S_q.g.toTrivialization.srcRef.rel w' ξ' := sqShiftSrc_rep S_q (2 * L) w ξ hξ
  have hsupp_ξ : ∀ y : PlaneCoord, y 1 ≤ G.M_all → ξ y = 0 := fun y hy =>
    hsupp_lo y (by linarith)
  have hsupp_ξ'_hi : ∀ y : PlaneCoord, -G.M_all ≤ y 1 → ξ' y = 0 := fun y hy => by
    apply hsupp_hi
    have h1 : (y + (2 * L) • planeDir 1) 1 = y 1 + 2 * L := by simp [planeDir]
    rw [h1]; linarith
  have hsupp_ξ'_lo : ∀ y : PlaneCoord, y 1 ≤ -B_supp → ξ' y = 0 := fun y hy => by
    apply hsupp_lo
    have h1 : (y + (2 * L) • planeDir 1) 1 = y 1 + 2 * L := by simp [planeDir]
    rw [h1]; linarith
  have hw'_le : ‖w'‖ ≤ G.C_eq * G.csq_src_swap.sourceNorm ξ' := (G.h_swap_src w' ξ' hξ').2
  have hswap_eq : G.csq_src_swap.sourceNorm ξ' =
      floerTailNorm k δ G.csq_src_swap.cut
        (S_q.sq.includeData.1.raw.tubeExpr false (S_q.g.toTrivialization.srcRef.choice.tube true) ξ') := by
    rw [← G.csq_src_swap_false]
    exact alongNorm_eq_tail_of_supp_neg G.csq_src_swap G.hM_swap_src.1.le G.hM_swap_src.2 hsupp_ξ'_hi
  have hw_eq : ‖w‖ = floerTailNorm k δ S_q.g.toTrivialization.srcRef.choice.cut
      (S_q.sq.includeData.1.raw.tubeExpr true (S_q.g.toTrivialization.srcRef.choice.tube true) ξ) := by
    rw [S_q.g.toTrivialization.srcRef.isRealization.norm_rep w ξ hξ]
    exact alongNorm_eq_tail_of_supp_pos _ G.hM_q_src.1.le G.hM_q_src.2 hsupp_ξ
  let N_max : ℝ := max G.csq_src_swap.cut S_q.g.toTrivialization.srcRef.choice.cut
  have hN_lt : N_max < G.M_all := max_lt G.hM_swap_src.1 G.hM_q_src.1
  let f := S_q.sq.includeData.1.raw.tubeExpr true (S_q.g.toTrivialization.srcRef.choice.tube true) ξ
  let g := S_q.sq.includeData.1.raw.tubeExpr false (S_q.g.toTrivialization.srcRef.choice.tube true) ξ'
  have hg_eq : g = fun y => f (reflectAxis (2 * L) y) := by
    ext y i
    have h0 : (reflectAxis (2 * L) y) 0 = y 0 := by simp [reflectAxis]
    have heq : reflectAt false y + (2 * L) • planeDir 1 = reflectAxis (2 * L) y := by
      ext j; fin_cases j <;> simp [reflectAxis, reflectAt, planeDir]; ring
    have hpt : S_q.sq.includeData.1.raw.map.outward false y =
        S_q.sq.includeData.1.raw.map.outward true (reflectAxis (2 * L) y) := by
      rw [sq_outward_eq S_q, sq_outward_eq S_q, h0]
    have hrt : reflectAt true (reflectAxis (2 * L) y) = reflectAxis (2 * L) y := rfl
    simp only [g, f, FloerCylinderInput.tubeExpr, ξ', heq, hrt]
    exact mfderiv_base_congr T (congrArg (fun t : ℝ => (S_q.g.toTrivialization.srcRef.choice.tube true).log (t : FloerTime)) h0.symm) hpt _ i
  have hf_tail : IsFloerTail k δ S_q.g.toTrivialization.srcRef.choice.cut f :=
    (S_q.g.toTrivialization.srcRef.isRealization.rep_mem w ξ hξ).2.2 true
  have hf_Nmax : IsFloerTail k δ N_max f ∧
      floerTailNorm k δ N_max f ≤ floerTailNorm k δ S_q.g.toTrivialization.srcRef.choice.cut f := by
    have hsh := floerTailNorm_shift_le (s₀ := 0) (M := N_max)
      (by rw [add_zero]; exact le_max_right G.csq_src_swap.cut S_q.g.toTrivialization.srcRef.choice.cut) hf_tail
    simpa only [neg_zero, mul_zero, Real.exp_zero, one_mul, add_zero_planeCoord] using hsh
  have hrefl := floerTailNorm_reflect_shift_le (L := L) m₁.stage.small.2.1 (hN_lt.trans hNB) hBB
    (by linarith) hf_Nmax.1 (fun y hy => by
      rw [← congrFun hg_eq y]
      have hneg : (reflectAt false y) 1 ≤ -B_supp := by rw [reflectAt_false_coord1]; linarith
      simp only [g, FloerCylinderInput.tubeExpr, hsupp_ξ'_lo _ hneg, map_zero])
  have hext := floerTailNorm_extend_left (N := G.csq_src_swap.cut) (M := N_max) (ε := G.M_all - N_max)
    (le_max_left _ _) (by linarith) (by rw [← hg_eq] at hrefl; exact hrefl.1)
    (fun y hy => by
      have hneg : -G.M_all ≤ (reflectAt false y) 1 := by rw [reflectAt_false_coord1]; linarith
      simp only [g, FloerCylinderInput.tubeExpr, hsupp_ξ'_hi _ hneg, map_zero])
  have htail_le : floerTailNorm k δ G.csq_src_swap.cut g ≤ Real.exp (2 * δ * (B - L)) * ‖w‖ := by
    calc floerTailNorm k δ G.csq_src_swap.cut g
        ≤ floerTailNorm k δ N_max g := hext.2
      _ ≤ Real.exp (2 * δ * (B - L)) * floerTailNorm k δ N_max f := by rw [hg_eq]; exact hrefl.2
      _ ≤ Real.exp (2 * δ * (B - L)) * floerTailNorm k δ S_q.g.toTrivialization.srcRef.choice.cut f :=
          mul_le_mul_of_nonneg_left hf_Nmax.2 (Real.exp_nonneg _)
      _ = Real.exp (2 * δ * (B - L)) * ‖w‖ := by rw [hw_eq]
  calc ‖w'‖ ≤ G.C_eq * G.csq_src_swap.sourceNorm ξ' := hw'_le
    _ = G.C_eq * floerTailNorm k δ G.csq_src_swap.cut g := by rw [hswap_eq]
    _ ≤ G.C_eq * (Real.exp (2 * δ * (B - L)) * ‖w‖) :=
        mul_le_mul_of_nonneg_left htail_le (by linarith only [G.hC_eq_pos])
    _ = G.C_eq * Real.exp (2 * δ * (B - L)) * ‖w‖ := by ring

/-- Reflected shift on `S_q.g.Y` from negative far tail to positive far tail via `sqShiftTgt (-2 * L)`:
scales norm by `≤ C_eq * e^{2 δ (B - L)}`. -/
theorem sqShiftTgt_neg_to_pos_le {m₁ : FloerModelledDatum T p q k δ}
    {m₂ : FloerModelledDatum T q r k δ} {A₁ : FloerTube q} {S_q : ConstOrbitSetup m₁ A₁}
    (G : FixedGluingConstants m₁ m₂ A₁ S_q) {L B_supp B : ℝ}
    (hNB : G.M_all < B_supp) (hBB : B_supp < B) (hBL : G.M_all + B < 2 * L)
    (w : S_q.g.Y) (η : PlaneCoord → (PlaneCoord →L[ℝ] T.E))
    (hη : S_q.g.toTrivialization.tgtRef.rel w η)
    (hsupp_lo : ∀ y : PlaneCoord, y 1 ≤ G.M_all - 2 * L → η y = 0)
    (hsupp_hi : ∀ y : PlaneCoord, B_supp - 2 * L ≤ y 1 → η y = 0) :
    ‖sqShiftTgt S_q (-2 * L) w‖ ≤ G.C_eq * Real.exp (2 * δ * (B - L)) * ‖w‖ := by
  let w' := sqShiftTgt S_q (-2 * L) w
  let η' : PlaneCoord → (PlaneCoord →L[ℝ] T.E) := fun y => η (y + (-2 * L) • planeDir 1)
  have hη' : S_q.g.toTrivialization.tgtRef.rel w' η' := sqShiftTgt_rep S_q (-2 * L) w η hη
  have hsupp_η : ∀ y : PlaneCoord, -G.M_all ≤ y 1 → η y = 0 := fun y hy => hsupp_hi y (by linarith)
  have hsupp_η'_lo : ∀ y : PlaneCoord, y 1 ≤ G.M_all → η' y = 0 := fun y hy => by
    apply hsupp_lo; have h1 : (y + (-2 * L) • planeDir 1) 1 = y 1 - 2 * L := by simp [planeDir]; ring
    rw [h1]; linarith
  have hsupp_η'_hi : ∀ y : PlaneCoord, B_supp ≤ y 1 → η' y = 0 := fun y hy => by
    apply hsupp_hi; have h1 : (y + (-2 * L) • planeDir 1) 1 = y 1 - 2 * L := by simp [planeDir]; ring
    rw [h1]; linarith
  have hw'_le : ‖w'‖ ≤ G.C_eq * G.csq_tgt_swap.targetNorm η' := (G.h_swap_tgt w' η' hη').2
  have hw_eq : ‖w‖ = S_q.g.toTrivialization.tgtRef.choice.targetNorm η :=
    S_q.g.toTrivialization.tgtRef.isRealization.norm_rep w η hη
  let N_max : ℝ := max G.csq_tgt_swap.cut S_q.g.toTrivialization.tgtRef.choice.cut
  have hN_lt : N_max < G.M_all := max_lt G.hM_swap_tgt.1 G.hM_q_tgt.1
  have htn_le : G.csq_tgt_swap.targetNorm η' ≤
      Real.exp (2 * δ * (B - L)) * S_q.g.toTrivialization.tgtRef.choice.targetNorm η := by
    unfold FloerNormChoice.targetNorm
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun d _ => ?_
    rw [alongNorm_eq_tail_of_supp_pos G.csq_tgt_swap G.hM_swap_tgt.1.le G.hM_swap_tgt.2
        (fun y hy => by rw [hsupp_η'_lo y hy]; rfl),
      alongNorm_eq_tail_of_supp_neg _ G.hM_q_tgt.1.le G.hM_q_tgt.2
        (fun y hy => by rw [hsupp_η y hy]; rfl),
      G.csq_tgt_swap_true]
    let f := S_q.sq.includeData.1.raw.tubeExpr false (S_q.g.toTrivialization.tgtRef.choice.tube false)
      (fun y => η y (planeDir d))
    let g := S_q.sq.includeData.1.raw.tubeExpr true (S_q.g.toTrivialization.tgtRef.choice.tube false)
      (fun y => η' y (planeDir d))
    have hg_eq : g = fun y => f (reflectAxis (2 * L) y) := by
      ext y i
      have h0 : (reflectAxis (2 * L) y) 0 = y 0 := by simp [reflectAxis]
      have heq : y + (-2 * L) • planeDir 1 = reflectAt false (reflectAxis (2 * L) y) := by
        ext j; fin_cases j <;> simp [reflectAxis, reflectAt, planeDir]; ring
      have hpt : S_q.sq.includeData.1.raw.map.outward true y =
          S_q.sq.includeData.1.raw.map.outward false (reflectAxis (2 * L) y) := by
        rw [sq_outward_eq S_q, sq_outward_eq S_q, h0]
      simp only [g, f, FloerCylinderInput.tubeExpr, reflectAt, ite_true, η', heq]
      exact mfderiv_base_congr T (congrArg (fun t : ℝ => (S_q.g.toTrivialization.tgtRef.choice.tube false).log (t : FloerTime)) h0.symm) hpt _ i
    have hf_tail : IsFloerTail (k - 1) δ S_q.g.toTrivialization.tgtRef.choice.cut f :=
      ((mem_targetCarrier_iff.1 (S_q.g.toTrivialization.tgtRef.isRealization.rep_mem w η hη)).2.2 d).2.2 false
    have hf_Nmax : IsFloerTail (k - 1) δ N_max f ∧
        floerTailNorm (k - 1) δ N_max f ≤ floerTailNorm (k - 1) δ S_q.g.toTrivialization.tgtRef.choice.cut f := by
      have hsh := floerTailNorm_shift_le (s₀ := 0) (M := N_max)
        (by rw [add_zero]; exact le_max_right G.csq_tgt_swap.cut S_q.g.toTrivialization.tgtRef.choice.cut) hf_tail
      simpa only [neg_zero, mul_zero, Real.exp_zero, one_mul, add_zero_planeCoord] using hsh
    have hrefl := floerTailNorm_reflect_shift_le (L := L) m₁.stage.small.2.1 (hN_lt.trans hNB) hBB
      (by linarith) hf_Nmax.1 (fun y hy => by
        rw [← congrFun hg_eq y]
        simp only [g, FloerCylinderInput.tubeExpr, reflectAt, ite_true, hsupp_η'_hi y hy,
          ContinuousLinearMap.zero_apply, map_zero])
    have hext := floerTailNorm_extend_left (N := G.csq_tgt_swap.cut) (M := N_max) (ε := G.M_all - N_max)
      (le_max_left _ _) (by linarith) (by rw [← hg_eq] at hrefl; exact hrefl.1)
      (fun y hy => by
        have hle : y 1 ≤ G.M_all := by linarith
        simp only [g, FloerCylinderInput.tubeExpr, reflectAt, ite_true, hsupp_η'_lo y hle,
          ContinuousLinearMap.zero_apply, map_zero])
    calc floerTailNorm (k - 1) δ G.csq_tgt_swap.cut g
        ≤ floerTailNorm (k - 1) δ N_max g := hext.2
      _ ≤ Real.exp (2 * δ * (B - L)) * floerTailNorm (k - 1) δ N_max f := by rw [hg_eq]; exact hrefl.2
      _ ≤ Real.exp (2 * δ * (B - L)) * floerTailNorm (k - 1) δ S_q.g.toTrivialization.tgtRef.choice.cut f :=
          mul_le_mul_of_nonneg_left hf_Nmax.2 (Real.exp_nonneg _)
  calc ‖w'‖ ≤ G.C_eq * G.csq_tgt_swap.targetNorm η' := hw'_le
    _ ≤ G.C_eq * (Real.exp (2 * δ * (B - L)) * S_q.g.toTrivialization.tgtRef.choice.targetNorm η) :=
        mul_le_mul_of_nonneg_left htn_le (by linarith only [G.hC_eq_pos])
    _ = G.C_eq * Real.exp (2 * δ * (B - L)) * ‖w‖ := by rw [hw_eq]; ring

/-- Reflected shift on `S_q.g.Y` from positive far tail to negative far tail via `sqShiftTgt (2 * L)`:
scales norm by `≤ C_eq * e^{2 δ (B - L)}`. -/
theorem sqShiftTgt_pos_to_neg_le {m₁ : FloerModelledDatum T p q k δ}
    {m₂ : FloerModelledDatum T q r k δ} {A₁ : FloerTube q} {S_q : ConstOrbitSetup m₁ A₁}
    (G : FixedGluingConstants m₁ m₂ A₁ S_q) {L B_supp B : ℝ}
    (hNB : G.M_all < B_supp) (hBB : B_supp < B) (hBL : G.M_all + B < 2 * L)
    (w : S_q.g.Y) (η : PlaneCoord → (PlaneCoord →L[ℝ] T.E))
    (hη : S_q.g.toTrivialization.tgtRef.rel w η)
    (hsupp_lo : ∀ y : PlaneCoord, y 1 ≤ 2 * L - B_supp → η y = 0)
    (hsupp_hi : ∀ y : PlaneCoord, 2 * L - G.M_all ≤ y 1 → η y = 0) :
    ‖sqShiftTgt S_q (2 * L) w‖ ≤ G.C_eq * Real.exp (2 * δ * (B - L)) * ‖w‖ := by
  let w' := sqShiftTgt S_q (2 * L) w
  let η' : PlaneCoord → (PlaneCoord →L[ℝ] T.E) := fun y => η (y + (2 * L) • planeDir 1)
  have hη' : S_q.g.toTrivialization.tgtRef.rel w' η' := sqShiftTgt_rep S_q (2 * L) w η hη
  have hsupp_η : ∀ y : PlaneCoord, y 1 ≤ G.M_all → η y = 0 := fun y hy => hsupp_lo y (by linarith)
  have hsupp_η'_hi : ∀ y : PlaneCoord, -G.M_all ≤ y 1 → η' y = 0 := fun y hy => by
    apply hsupp_hi; have h1 : (y + (2 * L) • planeDir 1) 1 = y 1 + 2 * L := by simp [planeDir]
    rw [h1]; linarith
  have hsupp_η'_lo : ∀ y : PlaneCoord, y 1 ≤ -B_supp → η' y = 0 := fun y hy => by
    apply hsupp_lo; have h1 : (y + (2 * L) • planeDir 1) 1 = y 1 + 2 * L := by simp [planeDir]
    rw [h1]; linarith
  have hw'_le : ‖w'‖ ≤ G.C_eq * G.csq_tgt_swap.targetNorm η' := (G.h_swap_tgt w' η' hη').2
  have hw_eq : ‖w‖ = S_q.g.toTrivialization.tgtRef.choice.targetNorm η :=
    S_q.g.toTrivialization.tgtRef.isRealization.norm_rep w η hη
  let N_max : ℝ := max G.csq_tgt_swap.cut S_q.g.toTrivialization.tgtRef.choice.cut
  have hN_lt : N_max < G.M_all := max_lt G.hM_swap_tgt.1 G.hM_q_tgt.1
  have htn_le : G.csq_tgt_swap.targetNorm η' ≤
      Real.exp (2 * δ * (B - L)) * S_q.g.toTrivialization.tgtRef.choice.targetNorm η := by
    unfold FloerNormChoice.targetNorm
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun d _ => ?_
    rw [alongNorm_eq_tail_of_supp_neg G.csq_tgt_swap G.hM_swap_tgt.1.le G.hM_swap_tgt.2
        (fun y hy => by rw [hsupp_η'_hi y hy]; rfl),
      alongNorm_eq_tail_of_supp_pos _ G.hM_q_tgt.1.le G.hM_q_tgt.2
        (fun y hy => by rw [hsupp_η y hy]; rfl),
      G.csq_tgt_swap_false]
    let f := S_q.sq.includeData.1.raw.tubeExpr true (S_q.g.toTrivialization.tgtRef.choice.tube true)
      (fun y => η y (planeDir d))
    let g := S_q.sq.includeData.1.raw.tubeExpr false (S_q.g.toTrivialization.tgtRef.choice.tube true)
      (fun y => η' y (planeDir d))
    have hg_eq : g = fun y => f (reflectAxis (2 * L) y) := by
      ext y i
      have h0 : (reflectAxis (2 * L) y) 0 = y 0 := by simp [reflectAxis]
      have heq : reflectAt false y + (2 * L) • planeDir 1 = reflectAxis (2 * L) y := by
        ext j; fin_cases j <;> simp [reflectAxis, reflectAt, planeDir]; ring
      have hpt : S_q.sq.includeData.1.raw.map.outward false y =
          S_q.sq.includeData.1.raw.map.outward true (reflectAxis (2 * L) y) := by
        rw [sq_outward_eq S_q, sq_outward_eq S_q, h0]
      have hrt : reflectAt true (reflectAxis (2 * L) y) = reflectAxis (2 * L) y := rfl
      simp only [g, f, FloerCylinderInput.tubeExpr, η', heq, hrt]
      exact mfderiv_base_congr T (congrArg (fun t : ℝ => (S_q.g.toTrivialization.tgtRef.choice.tube true).log (t : FloerTime)) h0.symm) hpt _ i
    have hf_tail : IsFloerTail (k - 1) δ S_q.g.toTrivialization.tgtRef.choice.cut f :=
      ((mem_targetCarrier_iff.1 (S_q.g.toTrivialization.tgtRef.isRealization.rep_mem w η hη)).2.2 d).2.2 true
    have hf_Nmax : IsFloerTail (k - 1) δ N_max f ∧
        floerTailNorm (k - 1) δ N_max f ≤ floerTailNorm (k - 1) δ S_q.g.toTrivialization.tgtRef.choice.cut f := by
      have hsh := floerTailNorm_shift_le (s₀ := 0) (M := N_max)
        (by rw [add_zero]; exact le_max_right G.csq_tgt_swap.cut S_q.g.toTrivialization.tgtRef.choice.cut) hf_tail
      simpa only [neg_zero, mul_zero, Real.exp_zero, one_mul, add_zero_planeCoord] using hsh
    have hrefl := floerTailNorm_reflect_shift_le (L := L) m₁.stage.small.2.1 (hN_lt.trans hNB) hBB
      (by linarith) hf_Nmax.1 (fun y hy => by
        rw [← congrFun hg_eq y]
        have hneg : (reflectAt false y) 1 ≤ -B_supp := by rw [reflectAt_false_coord1]; linarith
        simp only [g, FloerCylinderInput.tubeExpr, hsupp_η'_lo _ hneg, ContinuousLinearMap.zero_apply, map_zero])
    have hext := floerTailNorm_extend_left (N := G.csq_tgt_swap.cut) (M := N_max) (ε := G.M_all - N_max)
      (le_max_left _ _) (by linarith) (by rw [← hg_eq] at hrefl; exact hrefl.1)
      (fun y hy => by
        have hneg : -G.M_all ≤ (reflectAt false y) 1 := by rw [reflectAt_false_coord1]; linarith
        simp only [g, FloerCylinderInput.tubeExpr, hsupp_η'_hi _ hneg, ContinuousLinearMap.zero_apply, map_zero])
    calc floerTailNorm (k - 1) δ G.csq_tgt_swap.cut g
        ≤ floerTailNorm (k - 1) δ N_max g := hext.2
      _ ≤ Real.exp (2 * δ * (B - L)) * floerTailNorm (k - 1) δ N_max f := by rw [hg_eq]; exact hrefl.2
      _ ≤ Real.exp (2 * δ * (B - L)) * floerTailNorm (k - 1) δ S_q.g.toTrivialization.tgtRef.choice.cut f :=
          mul_le_mul_of_nonneg_left hf_Nmax.2 (Real.exp_nonneg _)
  calc ‖w'‖ ≤ G.C_eq * G.csq_tgt_swap.targetNorm η' := hw'_le
    _ ≤ G.C_eq * (Real.exp (2 * δ * (B - L)) * S_q.g.toTrivialization.tgtRef.choice.targetNorm η) :=
        mul_le_mul_of_nonneg_left htn_le (by linarith only [G.hC_eq_pos])
    _ = G.C_eq * Real.exp (2 * δ * (B - L)) * ‖w‖ := by rw [hw_eq]; ring

/-! ### 4. Uniform `L`-independent norm comparison on far tails between `m₁, m₂` and `S_q.g` models -/

/-- Helper: two `floerTailNorm`s with different cuts `N₁, N₂ < M` agree on any function vanishing for `y 1 ≤ M`. -/
theorem floerTailNorm_eq_of_vanish_below {n k : ℕ} {δ N₁ N₂ M : ℝ}
    (h1 : N₁ < M) (h2 : N₂ < M) {f : PlaneCoord → Fin n → ℝ}
    (hf1 : IsFloerTail k δ N₁ f) (hf2 : IsFloerTail k δ N₂ f)
    (hvan : ∀ y : PlaneCoord, y 1 ≤ M → f y = 0) :
    floerTailNorm k δ N₁ f = floerTailNorm k δ N₂ f := by
  let N_max : ℝ := max N₁ N₂
  have hN_lt : N_max < M := max_lt h1 h2
  have hle : ∀ {Na Nb : ℝ} (hNa : Na ≤ N_max) (hNb : Nb ≤ N_max),
      IsFloerTail k δ Nb f → floerTailNorm k δ Na f ≤ floerTailNorm k δ Nb f := by
    intro Na Nb hNa hNb hfb
    have hsh := floerTailNorm_shift_le (s₀ := 0) (M := N_max) (by rw [add_zero]; exact hNb) hfb
    have hsh' : IsFloerTail k δ N_max f ∧ floerTailNorm k δ N_max f ≤ floerTailNorm k δ Nb f := by
      simpa only [neg_zero, mul_zero, Real.exp_zero, one_mul, add_zero_planeCoord] using hsh
    have hext := floerTailNorm_extend_left (N := Na) (M := N_max) (ε := M - N_max)
      hNa (by linarith) hsh'.1 (fun y hy => hvan y (by linarith))
    exact hext.2.trans hsh'.2
  exact le_antisymm (hle (le_max_left _ _) (le_max_right _ _) hf2)
    (hle (le_max_right _ _) (le_max_left _ _) hf1)

/-- Uniform norm comparison between `m₁.W` and `S_q.g.toTrivialization.Ws ⟨s.includeData, hs⟩` for any
stage `s` whose map agrees with `m₁` on `y 1 ≤ -M_supp`, on any section supported in `y 1 ≤ -M_supp`. -/
theorem norm_eq_m1_ws_neg_tail {m₁ : FloerModelledDatum T p q k δ}
    {m₂ : FloerModelledDatum T q r k δ} {A₁ : FloerTube q} {S_q : ConstOrbitSetup m₁ A₁}
    (G : FixedGluingConstants m₁ m₂ A₁ S_q)
    {s : FloerStage T q q k δ 0} (hs : s.includeData ∈ S_q.Uq)
    {M_supp : ℝ} (hMs : G.M_all ≤ M_supp)
    (hu : ∀ y : PlaneCoord, y 1 ≤ -M_supp → s.map.outward true y = m₁.stage.map.outward true y)
    (w₁ : m₁.W) (wx : S_q.g.toTrivialization.Ws ⟨s.includeData, hs⟩) (ξ : PlaneCoord → T.E)
    (h1 : m₁.src.rel w₁ ξ) (hx : (S_q.g.toTrivialization.srcModel ⟨s.includeData, hs⟩).rel wx ξ)
    (hsupp : ∀ y : PlaneCoord, -M_supp ≤ y 1 → ξ y = 0) :
    ‖wx‖ ≤ G.C_eq * ‖w₁‖ ∧ ‖w₁‖ ≤ G.C_eq * ‖wx‖ := by
  let x : S_q.Uq := ⟨s.includeData, hs⟩
  have hsupp_M : ∀ y : PlaneCoord, -G.M_all ≤ y 1 → ξ y = 0 := fun y hy => hsupp y (by linarith)
  have hsame := S_q.g.same_src_choice x
  have hcut_eq : (S_q.g.toTrivialization.srcModel x).choice.cut = S_q.g.toTrivialization.srcRef.choice.cut := hsame.1
  have htube_eq : (S_q.g.toTrivialization.srcModel x).choice.tube false = S_q.g.toTrivialization.srcRef.choice.tube false :=
    hsame.2.1 false
  have hpatch_bd : ∀ j y, y ∈ ((S_q.g.toTrivialization.srcModel x).choice.patch j).region → |y 1| < G.M_all := by
    obtain ⟨hm, hjm⟩ := hsame.2.2
    intro j y hy
    have hreg := (hjm j).2.1
    rw [hreg] at hy
    exact G.hM_q_src.2 (j.cast hm) y hy
  have hnx : ‖wx‖ = floerTailNorm k δ (S_q.g.toTrivialization.srcModel x).choice.cut
      (s.includeData.1.raw.tubeExpr false (S_q.g.toTrivialization.srcRef.choice.tube false) ξ) := by
    rw [(S_q.g.toTrivialization.srcModel x).isRealization.norm_rep wx ξ hx, ← htube_eq]
    exact alongNorm_eq_tail_of_supp_neg _ (by rw [hcut_eq]; exact G.hM_q_src.1.le) hpatch_bd hsupp_M
  have hn1 : G.c₁_src.sourceNorm ξ = floerTailNorm k δ G.c₁_src.cut
      (m₁.stage.includeData.1.raw.tubeExpr false (S_q.g.toTrivialization.srcRef.choice.tube false) ξ) := by
    rw [← G.c₁_src_tube]
    exact alongNorm_eq_tail_of_supp_neg G.c₁_src G.hM_c₁_src.1.le G.hM_c₁_src.2 hsupp_M
  have hfeq : s.includeData.1.raw.tubeExpr false (S_q.g.toTrivialization.srcRef.choice.tube false) ξ =
      m₁.stage.includeData.1.raw.tubeExpr false (S_q.g.toTrivialization.srcRef.choice.tube false) ξ := by
    ext y i
    by_cases hy : M_supp ≤ y 1
    · have hle : (reflectAt false y) 1 ≤ -M_supp := by rw [reflectAt_false_coord1]; linarith
      have hout : s.map.outward false y = m₁.stage.map.outward false y := by
        simpa only [FloerCylinderMap.outward, reflectAt_false_coord0, reflectAt_false_coord1] using
          hu (reflectAt false y) hle
      exact mfderiv_base_congr T rfl hout _ i
    · have hge : -M_supp ≤ (reflectAt false y) 1 := by rw [reflectAt_false_coord1]; linarith [not_le.1 hy]
      simp only [FloerCylinderInput.tubeExpr, hsupp _ hge, map_zero]
  have hf_tail_x : IsFloerTail k δ (S_q.g.toTrivialization.srcModel x).choice.cut
      (m₁.stage.includeData.1.raw.tubeExpr false (S_q.g.toTrivialization.srcRef.choice.tube false) ξ) := by
    rw [← hfeq, ← htube_eq]
    exact ((S_q.g.toTrivialization.srcModel x).isRealization.rep_mem wx ξ hx).2.2 false
  have hf_tail_1 : IsFloerTail k δ G.c₁_src.cut
      (m₁.stage.includeData.1.raw.tubeExpr false (S_q.g.toTrivialization.srcRef.choice.tube false) ξ) := by
    rw [← G.c₁_src_tube]
    have hmem : ξ ∈ (sourceSpace G.c₁_src).sub := by
      rw [sourceSpace_sub G.c₁_src m₁.src.choice]
      exact m₁.src.isRealization.rep_mem w₁ ξ h1
    exact hmem.2.2 false
  have heq_norm : ‖wx‖ = G.c₁_src.sourceNorm ξ := by
    rw [hnx, hn1, hfeq]
    exact floerTailNorm_eq_of_vanish_below (by rw [hcut_eq]; exact G.hM_q_src.1) G.hM_c₁_src.1
      hf_tail_x hf_tail_1 (fun y hy => by
        have hge : -G.M_all ≤ (reflectAt false y) 1 := by rw [reflectAt_false_coord1]; linarith
        simp only [FloerCylinderInput.tubeExpr, hsupp_M _ hge, map_zero])
  rw [heq_norm]
  exact G.h_m1_src w₁ ξ h1

/-- Uniform norm comparison between `m₂.W` and `S_q.g.toTrivialization.Ws ⟨s.includeData, hs⟩` for any
stage `s` whose map agrees with `m₂` on `y 1 ≥ M_supp`, on any section supported in `y 1 ≥ M_supp`. -/
theorem norm_eq_m2_ws_pos_tail {m₁ : FloerModelledDatum T p q k δ}
    {m₂ : FloerModelledDatum T q r k δ} {A₁ : FloerTube q} {S_q : ConstOrbitSetup m₁ A₁}
    (G : FixedGluingConstants m₁ m₂ A₁ S_q)
    {s : FloerStage T q q k δ 0} (hs : s.includeData ∈ S_q.Uq)
    {M_supp : ℝ} (hMs : G.M_all ≤ M_supp)
    (hu : ∀ y : PlaneCoord, M_supp ≤ y 1 → s.map.outward true y = m₂.stage.map.outward true y)
    (w₂ : m₂.W) (wx : S_q.g.toTrivialization.Ws ⟨s.includeData, hs⟩) (ξ : PlaneCoord → T.E)
    (h2 : m₂.src.rel w₂ ξ) (hx : (S_q.g.toTrivialization.srcModel ⟨s.includeData, hs⟩).rel wx ξ)
    (hsupp : ∀ y : PlaneCoord, y 1 ≤ M_supp → ξ y = 0) :
    ‖wx‖ ≤ G.C_eq * ‖w₂‖ ∧ ‖w₂‖ ≤ G.C_eq * ‖wx‖ := by
  let x : S_q.Uq := ⟨s.includeData, hs⟩
  have hsupp_M : ∀ y : PlaneCoord, y 1 ≤ G.M_all → ξ y = 0 := fun y hy => hsupp y (hy.trans hMs)
  have hsame := S_q.g.same_src_choice x
  have hcut_eq : (S_q.g.toTrivialization.srcModel x).choice.cut = S_q.g.toTrivialization.srcRef.choice.cut := hsame.1
  have htube_eq : (S_q.g.toTrivialization.srcModel x).choice.tube true = S_q.g.toTrivialization.srcRef.choice.tube true :=
    hsame.2.1 true
  have hpatch_bd : ∀ j y, y ∈ ((S_q.g.toTrivialization.srcModel x).choice.patch j).region → |y 1| < G.M_all := by
    obtain ⟨hm, hjm⟩ := hsame.2.2
    intro j y hy
    have hreg := (hjm j).2.1
    rw [hreg] at hy
    exact G.hM_q_src.2 (j.cast hm) y hy
  have hnx : ‖wx‖ = floerTailNorm k δ (S_q.g.toTrivialization.srcModel x).choice.cut
      (s.includeData.1.raw.tubeExpr true (S_q.g.toTrivialization.srcRef.choice.tube true) ξ) := by
    rw [(S_q.g.toTrivialization.srcModel x).isRealization.norm_rep wx ξ hx, ← htube_eq]
    exact alongNorm_eq_tail_of_supp_pos _ (by rw [hcut_eq]; exact G.hM_q_src.1.le) hpatch_bd hsupp_M
  have hn2 : G.c₂_src.sourceNorm ξ = floerTailNorm k δ G.c₂_src.cut
      (m₂.stage.includeData.1.raw.tubeExpr true (S_q.g.toTrivialization.srcRef.choice.tube true) ξ) := by
    rw [← G.c₂_src_tube]
    exact alongNorm_eq_tail_of_supp_pos G.c₂_src G.hM_c₂_src.1.le G.hM_c₂_src.2 hsupp_M
  have hfeq : s.includeData.1.raw.tubeExpr true (S_q.g.toTrivialization.srcRef.choice.tube true) ξ =
      m₂.stage.includeData.1.raw.tubeExpr true (S_q.g.toTrivialization.srcRef.choice.tube true) ξ := by
    ext y i
    by_cases hy : M_supp ≤ y 1
    · exact mfderiv_base_congr T rfl (hu y hy) _ i
    · simp only [FloerCylinderInput.tubeExpr, reflectAt, ite_true, hsupp _ (not_le.1 hy).le, map_zero]
  have hf_tail_x : IsFloerTail k δ (S_q.g.toTrivialization.srcModel x).choice.cut
      (m₂.stage.includeData.1.raw.tubeExpr true (S_q.g.toTrivialization.srcRef.choice.tube true) ξ) := by
    rw [← hfeq, ← htube_eq]
    exact ((S_q.g.toTrivialization.srcModel x).isRealization.rep_mem wx ξ hx).2.2 true
  have hf_tail_2 : IsFloerTail k δ G.c₂_src.cut
      (m₂.stage.includeData.1.raw.tubeExpr true (S_q.g.toTrivialization.srcRef.choice.tube true) ξ) := by
    rw [← G.c₂_src_tube]
    have hmem : ξ ∈ (sourceSpace G.c₂_src).sub := by
      rw [sourceSpace_sub G.c₂_src m₂.src.choice]
      exact m₂.src.isRealization.rep_mem w₂ ξ h2
    exact hmem.2.2 true
  have heq_norm : ‖wx‖ = G.c₂_src.sourceNorm ξ := by
    rw [hnx, hn2, hfeq]
    exact floerTailNorm_eq_of_vanish_below (by rw [hcut_eq]; exact G.hM_q_src.1) G.hM_c₂_src.1
      hf_tail_x hf_tail_2 (fun y hy => by
        simp only [FloerCylinderInput.tubeExpr, reflectAt, ite_true, hsupp_M _ hy, map_zero])
  rw [heq_norm]
  exact G.h_m2_src w₂ ξ h2

/-- Uniform norm comparison between `m₁.Y` and `S_q.g.toTrivialization.Ys ⟨s.includeData, hs⟩` on negative far tails. -/
theorem norm_eq_m1_ys_neg_tail {m₁ : FloerModelledDatum T p q k δ}
    {m₂ : FloerModelledDatum T q r k δ} {A₁ : FloerTube q} {S_q : ConstOrbitSetup m₁ A₁}
    (G : FixedGluingConstants m₁ m₂ A₁ S_q)
    {s : FloerStage T q q k δ 0} (hs : s.includeData ∈ S_q.Uq)
    {M_supp : ℝ} (hMs : G.M_all ≤ M_supp)
    (hu : ∀ y : PlaneCoord, y 1 ≤ -M_supp → s.map.outward true y = m₁.stage.map.outward true y)
    (w₁ : m₁.Y) (wx : S_q.g.toTrivialization.Ys ⟨s.includeData, hs⟩) (η : PlaneCoord → (PlaneCoord →L[ℝ] T.E))
    (h1 : m₁.tgt.rel w₁ η) (hx : (S_q.g.toTrivialization.tgtModel ⟨s.includeData, hs⟩).rel wx η)
    (hsupp : ∀ y : PlaneCoord, -M_supp ≤ y 1 → η y = 0) :
    ‖wx‖ ≤ G.C_eq * ‖w₁‖ ∧ ‖w₁‖ ≤ G.C_eq * ‖wx‖ := by
  let x : S_q.Uq := ⟨s.includeData, hs⟩
  have hsupp_M : ∀ y : PlaneCoord, -G.M_all ≤ y 1 → η y = 0 := fun y hy => hsupp y (by linarith)
  have hsame := S_q.g.same_tgt_choice x
  have hcut_eq : (S_q.g.toTrivialization.tgtModel x).choice.cut = S_q.g.toTrivialization.tgtRef.choice.cut := hsame.1
  have htube_eq : (S_q.g.toTrivialization.tgtModel x).choice.tube false = S_q.g.toTrivialization.tgtRef.choice.tube false :=
    hsame.2.1 false
  have hpatch_bd : ∀ j y, y ∈ ((S_q.g.toTrivialization.tgtModel x).choice.patch j).region → |y 1| < G.M_all := by
    obtain ⟨hm, hjm⟩ := hsame.2.2
    intro j y hy
    have hreg := (hjm j).2.1
    rw [hreg] at hy
    exact G.hM_q_tgt.2 (j.cast hm) y hy
  have heq_norm : ‖wx‖ = G.c₁_tgt.targetNorm η := by
    rw [(S_q.g.toTrivialization.tgtModel x).isRealization.norm_rep wx η hx]
    show (S_q.g.toTrivialization.tgtModel x).choice.targetNorm η = G.c₁_tgt.targetNorm η
    unfold FloerNormChoice.targetNorm
    refine Finset.sum_congr rfl fun d _ => ?_
    rw [alongNorm_eq_tail_of_supp_neg _ (by rw [hcut_eq]; exact G.hM_q_tgt.1.le) hpatch_bd
        (fun y hy => by rw [hsupp_M y hy]; rfl),
      alongNorm_eq_tail_of_supp_neg G.c₁_tgt G.hM_c₁_tgt.1.le G.hM_c₁_tgt.2
        (fun y hy => by rw [hsupp_M y hy]; rfl),
      htube_eq, G.c₁_tgt_tube]
    have hfeq : s.includeData.1.raw.tubeExpr false (S_q.g.toTrivialization.tgtRef.choice.tube false) (fun y => η y (planeDir d)) =
        m₁.stage.includeData.1.raw.tubeExpr false (S_q.g.toTrivialization.tgtRef.choice.tube false) (fun y => η y (planeDir d)) := by
      ext y i
      by_cases hy : M_supp ≤ y 1
      · have hle : (reflectAt false y) 1 ≤ -M_supp := by rw [reflectAt_false_coord1]; linarith
        have hout : s.map.outward false y = m₁.stage.map.outward false y := by
          simpa only [FloerCylinderMap.outward, reflectAt_false_coord0, reflectAt_false_coord1] using
            hu (reflectAt false y) hle
        exact mfderiv_base_congr T rfl hout _ i
      · have hge : -M_supp ≤ (reflectAt false y) 1 := by rw [reflectAt_false_coord1]; linarith [not_le.1 hy]
        simp only [FloerCylinderInput.tubeExpr, hsupp _ hge, ContinuousLinearMap.zero_apply, map_zero]
    have hf_tail_x : IsFloerTail (k - 1) δ (S_q.g.toTrivialization.tgtModel x).choice.cut
        (m₁.stage.includeData.1.raw.tubeExpr false (S_q.g.toTrivialization.tgtRef.choice.tube false) (fun y => η y (planeDir d))) := by
      rw [← hfeq, ← htube_eq]
      exact ((mem_targetCarrier_iff.1 ((S_q.g.toTrivialization.tgtModel x).isRealization.rep_mem wx η hx)).2.2 d).2.2 false
    have hf_tail_1 : IsFloerTail (k - 1) δ G.c₁_tgt.cut
        (m₁.stage.includeData.1.raw.tubeExpr false (S_q.g.toTrivialization.tgtRef.choice.tube false) (fun y => η y (planeDir d))) := by
      rw [← G.c₁_tgt_tube]
      have hmem : η ∈ (targetSpace G.c₁_tgt).sub := by
        rw [targetSpace_sub G.c₁_tgt m₁.tgt.choice]
        exact m₁.tgt.isRealization.rep_mem w₁ η h1
      exact ((mem_targetCarrier_iff.1 hmem).2.2 d).2.2 false
    exact (congrArg (floerTailNorm (k - 1) δ (S_q.g.toTrivialization.tgtModel x).choice.cut) hfeq).trans
      (floerTailNorm_eq_of_vanish_below (by rw [hcut_eq]; exact G.hM_q_tgt.1) G.hM_c₁_tgt.1
        hf_tail_x hf_tail_1 (fun y hy => by
          have hge : -G.M_all ≤ (reflectAt false y) 1 := by rw [reflectAt_false_coord1]; linarith
          simp only [FloerCylinderInput.tubeExpr, hsupp_M _ hge, ContinuousLinearMap.zero_apply, map_zero]))
  rw [heq_norm]
  exact G.h_m1_tgt w₁ η h1

/-- Uniform norm comparison between `m₂.Y` and `S_q.g.toTrivialization.Ys ⟨s.includeData, hs⟩` on positive far tails. -/
theorem norm_eq_m2_ys_pos_tail {m₁ : FloerModelledDatum T p q k δ}
    {m₂ : FloerModelledDatum T q r k δ} {A₁ : FloerTube q} {S_q : ConstOrbitSetup m₁ A₁}
    (G : FixedGluingConstants m₁ m₂ A₁ S_q)
    {s : FloerStage T q q k δ 0} (hs : s.includeData ∈ S_q.Uq)
    {M_supp : ℝ} (hMs : G.M_all ≤ M_supp)
    (hu : ∀ y : PlaneCoord, M_supp ≤ y 1 → s.map.outward true y = m₂.stage.map.outward true y)
    (w₂ : m₂.Y) (wx : S_q.g.toTrivialization.Ys ⟨s.includeData, hs⟩) (η : PlaneCoord → (PlaneCoord →L[ℝ] T.E))
    (h2 : m₂.tgt.rel w₂ η) (hx : (S_q.g.toTrivialization.tgtModel ⟨s.includeData, hs⟩).rel wx η)
    (hsupp : ∀ y : PlaneCoord, y 1 ≤ M_supp → η y = 0) :
    ‖wx‖ ≤ G.C_eq * ‖w₂‖ ∧ ‖w₂‖ ≤ G.C_eq * ‖wx‖ := by
  let x : S_q.Uq := ⟨s.includeData, hs⟩
  have hsupp_M : ∀ y : PlaneCoord, y 1 ≤ G.M_all → η y = 0 := fun y hy => hsupp y (hy.trans hMs)
  have hsame := S_q.g.same_tgt_choice x
  have hcut_eq : (S_q.g.toTrivialization.tgtModel x).choice.cut = S_q.g.toTrivialization.tgtRef.choice.cut := hsame.1
  have htube_eq : (S_q.g.toTrivialization.tgtModel x).choice.tube true = S_q.g.toTrivialization.tgtRef.choice.tube true :=
    hsame.2.1 true
  have hpatch_bd : ∀ j y, y ∈ ((S_q.g.toTrivialization.tgtModel x).choice.patch j).region → |y 1| < G.M_all := by
    obtain ⟨hm, hjm⟩ := hsame.2.2
    intro j y hy
    have hreg := (hjm j).2.1
    rw [hreg] at hy
    exact G.hM_q_tgt.2 (j.cast hm) y hy
  have heq_norm : ‖wx‖ = G.c₂_tgt.targetNorm η := by
    rw [(S_q.g.toTrivialization.tgtModel x).isRealization.norm_rep wx η hx]
    show (S_q.g.toTrivialization.tgtModel x).choice.targetNorm η = G.c₂_tgt.targetNorm η
    unfold FloerNormChoice.targetNorm
    refine Finset.sum_congr rfl fun d _ => ?_
    rw [alongNorm_eq_tail_of_supp_pos _ (by rw [hcut_eq]; exact G.hM_q_tgt.1.le) hpatch_bd
        (fun y hy => by rw [hsupp_M y hy]; rfl),
      alongNorm_eq_tail_of_supp_pos G.c₂_tgt G.hM_c₂_tgt.1.le G.hM_c₂_tgt.2
        (fun y hy => by rw [hsupp_M y hy]; rfl),
      htube_eq, G.c₂_tgt_tube]
    have hfeq : s.includeData.1.raw.tubeExpr true (S_q.g.toTrivialization.tgtRef.choice.tube true) (fun y => η y (planeDir d)) =
        m₂.stage.includeData.1.raw.tubeExpr true (S_q.g.toTrivialization.tgtRef.choice.tube true) (fun y => η y (planeDir d)) := by
      ext y i
      by_cases hy : M_supp ≤ y 1
      · exact mfderiv_base_congr T rfl (hu y hy) _ i
      · simp only [FloerCylinderInput.tubeExpr, reflectAt, ite_true, hsupp _ (not_le.1 hy).le,
          ContinuousLinearMap.zero_apply, map_zero]
    have hf_tail_x : IsFloerTail (k - 1) δ (S_q.g.toTrivialization.tgtModel x).choice.cut
        (m₂.stage.includeData.1.raw.tubeExpr true (S_q.g.toTrivialization.tgtRef.choice.tube true) (fun y => η y (planeDir d))) := by
      rw [← hfeq, ← htube_eq]
      exact ((mem_targetCarrier_iff.1 ((S_q.g.toTrivialization.tgtModel x).isRealization.rep_mem wx η hx)).2.2 d).2.2 true
    have hf_tail_2 : IsFloerTail (k - 1) δ G.c₂_tgt.cut
        (m₂.stage.includeData.1.raw.tubeExpr true (S_q.g.toTrivialization.tgtRef.choice.tube true) (fun y => η y (planeDir d))) := by
      rw [← G.c₂_tgt_tube]
      have hmem : η ∈ (targetSpace G.c₂_tgt).sub := by
        rw [targetSpace_sub G.c₂_tgt m₂.tgt.choice]
        exact m₂.tgt.isRealization.rep_mem w₂ η h2
      exact ((mem_targetCarrier_iff.1 hmem).2.2 d).2.2 true
    exact (congrArg (floerTailNorm (k - 1) δ (S_q.g.toTrivialization.tgtModel x).choice.cut) hfeq).trans
      (floerTailNorm_eq_of_vanish_below (by rw [hcut_eq]; exact G.hM_q_tgt.1) G.hM_c₂_tgt.1
        hf_tail_x hf_tail_2 (fun y hy => by
          simp only [FloerCylinderInput.tubeExpr, reflectAt, ite_true, hsupp_M _ hy,
            ContinuousLinearMap.zero_apply, map_zero]))
  rw [heq_norm]
  exact G.h_m2_tgt w₂ η h2

end FixedConstants

end ImplicitAtlas.Impl.Full.XP.Completion.FredholmAnalysis.HoferGluing.ChoiceIndep.Tube.Ctrl.Anal

end