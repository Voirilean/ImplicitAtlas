import ImplicitAtlas.Impl.Full.XP.Completion.HamiltonianFloer.CappedGeometry.Cover.DiagonalRetract
import ImplicitAtlas.Impl.Full.XP.Completion.HamiltonianFloer.TrajCompactCapHomology.SphereModel

set_option synthInstance.maxHeartbeats 200000

/-!
# Universal 1-parameter capping blend and cutoff-sphere homotopy

Provides:
1. `capBlend`: the universal 1-parameter capping map `τ ∈ ℝ` interpolating `x` (at `τ ≤ 0`)
   through `R.interp x (γ' t) τ` (`0 ≤ τ ≤ 1`) to `E' ((2 - τ) • angleToLoop t)` (`1 ≤ τ ≤ 2`)
   and constant `E' 0` (`τ ≥ 2`).
2. `interpCap`: collar extension of a cap `E'` for `γ'` to a nearby orbit `γ` via `R.interp`,
   together with `interpCap_self_homology` (when `γ = γ'`, same Floer chain mod boundaries).
3. `cutoffCappedSphere`: the continuous sphere map on `AN.RiemannSphere` obtained by applying
   `capBlend` with radial cutoff `cutoffτ R₀ R₁ R₂ |s|` (`0 < R₀ < R₁ < R₂`) to a Floer cylinder `U`.
4. `homotopic_cutoffCappedSphere_stdCapped` and `sphereChain_cutoffCappedSphere`:
   `cutoffCappedSphere` is homotopic to `stdCappedSphere` with caps `interpCap ... E₀'` and
   `interpCap ... E₁'`, so its `AN.sphereChain` equals
   `(triangleCap T (interpCap ... E₀')).chain + AN.annulusChain(compactifiedCylinderMap U ...) - (triangleCap T (interpCap ... E₁')).chain`
   modulo `AN.FloerCap.boundaries X`.
-/

noncomputable section

open scoped Classical Manifold ContDiff Topology unitInterval
open Filter Set
open ImplicitAtlas.Full ImplicitAtlas.Full.HF
open ImplicitAtlas.Full.AN.SingHom
open ImplicitAtlas.Impl.Full.XP.Completion.HamiltonianFloer.CappedGeometry.SphereTriangle.SimplexEquiv
open ImplicitAtlas.Impl.Full.XP.Completion.HamiltonianFloer.CappedGeometry.SphereTriangle.TriangleChart
open ImplicitAtlas.Impl.Full.XP.Completion.HamiltonianFloer.CappedGeometry.Cover
open ImplicitAtlas.Impl.Full.XP.Completion.HamiltonianFloer.TrajCompactCapHomology.SphereModel

namespace ImplicitAtlas.Impl.Full.XP.Completion.HamiltonianFloer.TrajCompactCapHomology.CutoffHomotopy

/-! ### Helper identities on `DiagonalRetractData`, polar coordinates, and `rhoOfS` -/

theorem interp_symm {X : Type} [TopologicalSpace X] (R : DiagonalRetractData X)
    (y₁ y₂ : X) (t : unitInterval) :
    R.interp y₂ y₁ (unitInterval.symm t) = R.interp y₁ y₂ t := by
  unfold DiagonalRetractData.interp DiagonalRetractData.seg
  congr 1
  simp only [unitInterval.coe_symm_eq, sub_sub_cancel]
  exact add_comm _ _

theorem dist_embed_comm {X : Type} [TopologicalSpace X] (R : DiagonalRetractData X) (x y : X) :
    dist (R.embed x) (R.embed y) = dist (R.embed y) (R.embed x) :=
  dist_comm _ _

theorem norm_angleToLoop (t : AN.AngleCircle) : ‖(angleToLoop t).val‖ = 1 := by
  have h := (angleToLoop t).property
  simpa [Metric.mem_sphere] using h

private lemma norm_angleToLoop_eq_one (t : AN.AngleCircle) : ‖(angleToLoop t).val‖ = 1 :=
  norm_angleToLoop t

private lemma norm_conj_complex (z : ℂ) : ‖(starRingEnd ℂ) z‖ = ‖z‖ := by
  rw [Complex.norm_eq_abs, Complex.abs_conj, Complex.norm_eq_abs]

private lemma stdCappedSphereFun_coe {X : Type} [TopologicalSpace X]
    (U : AN.Cylinder → X) (γ₀ γ₁ : AN.FloerTime → X)
    (E₀ : Cap (fun z => γ₀ (turn.symm z)))
    (E₁ : Cap (fun z => γ₁ (turn.symm z))) (z : ℂ) :
    stdCappedSphereFun U γ₀ γ₁ E₀ E₁ (OnePoint.some z) =
      if h1 : ‖z‖ ≤ Real.exp (-1) then
        E₀.val ⟨(Real.exp 1 : ℂ) * z, by
          rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (Real.exp_pos 1).le]
          have hmul := mul_le_mul_of_nonneg_left h1 (Real.exp_pos 1).le
          rw [← Real.exp_add, add_neg_cancel, Real.exp_zero] at hmul
          exact hmul⟩
      else if h2 : Real.exp 1 ≤ ‖z‖ then
        E₁.val ⟨(Real.exp 1 : ℂ) * (starRingEnd ℂ z)⁻¹, by
          have hzpos : 0 < ‖z‖ := lt_of_lt_of_le (Real.exp_pos 1) h2
          rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (Real.exp_pos 1).le,
            norm_inv, norm_conj_complex, mul_inv_le_iff₀ hzpos, one_mul]
          exact h2⟩
      else
        AN.compactifiedCylinderMap U (fun t => γ₀ (AN.unitCircleToAngle.symm t))
          (fun t => γ₁ (AN.unitCircleToAngle.symm t))
          (Complex.arg z, Real.log ‖z‖) := rfl

private lemma coe_mul_angleToLoop_mem {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r ≤ 1) (t : AN.AngleCircle) :
    ‖((r : ℂ) * (angleToLoop t).val)‖ ≤ 1 := by
  rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hr0, norm_angleToLoop_eq_one, mul_one]
  exact hr1

theorem angleToLoop_arg_mul (z : ℂ) :
    ((‖z‖ : ℝ) : ℂ) * (angleToLoop (Complex.arg z : AN.AngleCircle)).val = z := by
  rw [angleToLoop_mk, turn_real]
  change ((‖z‖ : ℝ) : ℂ) * (Circle.exp (2 * Real.pi * (Complex.arg z / (2 * Real.pi))) : ℂ) = z
  rw [Circle.coe_exp]
  have hmul : 2 * Real.pi * (Complex.arg z / (2 * Real.pi)) = Complex.arg z := by
    field_simp [Real.pi_ne_zero]
  rw [hmul]
  simpa only [Complex.norm_eq_abs] using Complex.abs_mul_exp_arg_mul_I z

theorem log_norm_coord (q : AN.Cylinder) : Real.log ‖q.coord‖ = q.2 :=
  congrArg Prod.snd (AN.Cylinder.ofC_coord q)

theorem coord_ne_zero (q : AN.Cylinder) : q.coord ≠ 0 :=
  AN.Cylinder.coord_ne_zero q

theorem arg_coord (q : AN.Cylinder) : (Complex.arg q.coord : AN.AngleCircle) = q.1 :=
  congrArg Prod.fst (AN.Cylinder.ofC_coord q)

/-- Continuous inverse of `ρ ↦ ρ / (1 - ρ²)` from `ℝ` to `(-1, 1)`. -/
def rhoOfS (s : ℝ) : ℝ :=
  2 * s / (1 + Real.sqrt (1 + 4 * s ^ 2))

theorem continuous_rhoOfS : Continuous rhoOfS := by
  unfold rhoOfS
  refine (continuous_const.mul continuous_id).div
    (continuous_const.add (Real.continuous_sqrt.comp
      (continuous_const.add (continuous_const.mul (continuous_id.pow 2))))) ?_
  intro s
  have : 0 ≤ Real.sqrt (1 + 4 * s ^ 2) := Real.sqrt_nonneg _
  linarith only [this]

theorem rhoOfS_bounds (s : ℝ) : -1 < rhoOfS s ∧ rhoOfS s < 1 := by
  have hden_pos : 0 < 1 + Real.sqrt (1 + 4 * s ^ 2) := by
    have := Real.sqrt_nonneg (1 + 4 * s ^ 2); linarith only [this]
  have hsq : (Real.sqrt (1 + 4 * s ^ 2)) ^ 2 = 1 + 4 * s ^ 2 := Real.sq_sqrt (by positivity)
  have hlt : 2 * |s| < 1 + Real.sqrt (1 + 4 * s ^ 2) := by
    have h1 : 2 * |s| ≤ Real.sqrt (1 + 4 * s ^ 2) := by
      rw [Real.le_sqrt (by positivity) (by positivity)]
      have : |s| ^ 2 = s ^ 2 := sq_abs s
      nlinarith only [this]
    linarith only [h1]
  have habs : |rhoOfS s| < 1 := by
    unfold rhoOfS
    rw [abs_div, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2),
      abs_of_pos hden_pos, div_lt_one hden_pos]
    exact hlt
  exact abs_lt.mp habs

theorem rhoOfS_div (s : ℝ) : rhoOfS s / (1 - (rhoOfS s) ^ 2) = s := by
  have hden_pos : 0 < 1 + Real.sqrt (1 + 4 * s ^ 2) := by
    have := Real.sqrt_nonneg (1 + 4 * s ^ 2); linarith only [this]
  have hsq : (Real.sqrt (1 + 4 * s ^ 2)) ^ 2 = 1 + 4 * s ^ 2 := Real.sq_sqrt (by positivity)
  have hb := rhoOfS_bounds s
  have h1m : 1 - (rhoOfS s) ^ 2 ≠ 0 := by nlinarith only [hb.1, hb.2]
  rw [div_eq_iff h1m]
  unfold rhoOfS
  field_simp [hden_pos.ne']
  linear_combination -(s * Real.sqrt (1 + 4 * s ^ 2) + s) * hsq

theorem compactifiedCylinderAngle_rhoOfS {X : Type} (U : AN.Cylinder → X)
    (γ₀ γ₁ : AN.AngleCircle → X) (t : AN.AngleCircle) (s : ℝ) :
    compactifiedCylinderAngle U γ₀ γ₁ (t, rhoOfS s) = U (t, s) := by
  have hb := rhoOfS_bounds s
  unfold compactifiedCylinderAngle
  rw [if_neg (not_le.mpr hb.1), if_neg (not_le.mpr hb.2), rhoOfS_div]

theorem rho_div_strictMono {a b : ℝ} (ha1 : -1 < a) (hb2 : b < 1) (hab : a ≤ b) :
    a / (1 - a ^ 2) ≤ b / (1 - b ^ 2) := by
  have ha_den : 0 < 1 - a ^ 2 := by nlinarith only [ha1, hb2, hab]
  have hb_den : 0 < 1 - b ^ 2 := by nlinarith only [ha1, hb2, hab]
  rw [div_le_div_iff₀ ha_den hb_den]
  have hprod : 0 ≤ 1 + a * b := by nlinarith only [ha1, hb2, hab]
  nlinarith only [hab, hprod]

/-! ### Universal 1-parameter capping blend `capBlend` -/

/-- Universal 1-parameter capping map `capBlend R E' x t τ`:
- `τ ≤ 0`: `x`
- `0 ≤ τ ≤ 1`: `R.interp x (γ' t) τ`
- `1 ≤ τ ≤ 2`: `E' ((2 - τ) • angleToLoop t)`
- `τ ≥ 2`: `E' 0` (independent of `x` and `t`). -/
def capBlend {X : Type} [TopologicalSpace X] (R : DiagonalRetractData X)
    {γ' : AN.FloerTime → X} (E' : Cap (fun z => γ' (turn.symm z)))
    (x : X) (t : AN.AngleCircle) (τ : ℝ) : X :=
  if τ ≤ 0 then x
  else if h1 : τ ≤ 1 then
    R.interp x (γ' (AN.unitCircleToAngle.symm t)) (Set.projIcc (0 : ℝ) 1 zero_le_one τ)
  else if h2 : τ ≤ 2 then
    E'.val ⟨(((2 - τ : ℝ) : ℂ) * (angleToLoop t).val),
      coe_mul_angleToLoop_mem (by linarith only [h2]) (by linarith only [h1]) t⟩
  else
    E'.val ⟨0, by simp⟩

theorem capBlend_of_le_zero {X : Type} [TopologicalSpace X] (R : DiagonalRetractData X)
    {γ' : AN.FloerTime → X} (E' : Cap (fun z => γ' (turn.symm z)))
    (x : X) (t : AN.AngleCircle) {τ : ℝ} (hτ : τ ≤ 0) :
    capBlend R E' x t τ = x := by
  unfold capBlend; rw [if_pos hτ]

theorem capBlend_of_mem_Icc_zero_one {X : Type} [TopologicalSpace X] (R : DiagonalRetractData X)
    {γ' : AN.FloerTime → X} (E' : Cap (fun z => γ' (turn.symm z)))
    (x : X) (t : AN.AngleCircle) {τ : ℝ} (h0 : 0 ≤ τ) (h1 : τ ≤ 1) :
    capBlend R E' x t τ =
      R.interp x (γ' (AN.unitCircleToAngle.symm t)) ⟨τ, h0, h1⟩ := by
  unfold capBlend
  by_cases hz : τ ≤ 0
  · have hτ0 : τ = 0 := le_antisymm hz h0
    rw [if_pos hz]
    have heq : (⟨τ, h0, h1⟩ : unitInterval) = 0 := Subtype.ext hτ0
    rw [heq, R.interp_zero]
  · rw [if_neg hz, dif_pos h1]
    congr 1
    exact Set.projIcc_of_mem zero_le_one ⟨h0, h1⟩

theorem capBlend_of_mem_Icc_one_two {X : Type} [TopologicalSpace X] (R : DiagonalRetractData X)
    {γ' : AN.FloerTime → X} (E' : Cap (fun z => γ' (turn.symm z)))
    (x : X) (t : AN.AngleCircle) {τ : ℝ} (h1 : 1 ≤ τ) (h2 : τ ≤ 2) :
    capBlend R E' x t τ =
      E'.val ⟨(((2 - τ : ℝ) : ℂ) * (angleToLoop t).val),
        coe_mul_angleToLoop_mem (by linarith only [h2]) (by linarith only [h1]) t⟩ := by
  unfold capBlend
  have hnot0 : ¬ τ ≤ 0 := by linarith only [h1]
  by_cases h1' : τ ≤ 1
  · have hτ1 : τ = 1 := le_antisymm h1' h1
    rw [if_neg hnot0, dif_pos h1']
    have hproj : Set.projIcc (0 : ℝ) 1 zero_le_one τ = 1 := by
      apply Subtype.ext; rw [Set.coe_projIcc, hτ1]; simp
    rw [hproj, R.interp_one]
    have hw : (⟨(((2 - τ : ℝ) : ℂ) * (angleToLoop t).val),
        coe_mul_angleToLoop_mem (by linarith only [h2]) (by linarith only [h1]) t⟩ : CappingDisk) =
        boundaryPoint (angleToLoop t) := by
      apply Subtype.ext
      change (((2 - τ : ℝ) : ℂ) * (angleToLoop t).val) = (angleToLoop t).val
      rw [hτ1]; norm_num
    rw [hw, E'.property]
    change γ' (AN.unitCircleToAngle.symm t) = γ' (turn.symm (angleToLoop t))
    rw [turn_symm_angleToLoop]
  · rw [if_neg hnot0, dif_neg h1', dif_pos h2]

theorem capBlend_of_ge_two {X : Type} [TopologicalSpace X] (R : DiagonalRetractData X)
    {γ' : AN.FloerTime → X} (E' : Cap (fun z => γ' (turn.symm z)))
    (x : X) (t : AN.AngleCircle) {τ : ℝ} (hτ : 2 ≤ τ) :
    capBlend R E' x t τ = E'.val ⟨0, by simp⟩ := by
  unfold capBlend
  have hnot0 : ¬ τ ≤ 0 := by linarith only [hτ]
  have hnot1 : ¬ τ ≤ 1 := by linarith only [hτ]
  by_cases h2 : τ ≤ 2
  · have hτ2 : τ = 2 := le_antisymm h2 hτ
    rw [if_neg hnot0, dif_neg hnot1, dif_pos h2]
    congr 1; apply Subtype.ext
    change (((2 - τ : ℝ) : ℂ) * (angleToLoop t).val) = 0
    rw [hτ2]; norm_num
  · rw [if_neg hnot0, dif_neg hnot1, dif_neg h2]

/-- Continuity of `z ↦ capBlend R E' (gx z) (gt z) (gτ z)` requiring the distance bound ONLY on
the closed band `{z | 0 ≤ gτ z ∧ gτ z ≤ 1}`! -/
theorem continuous_capBlend {X Z : Type} [TopologicalSpace X] [TopologicalSpace Z]
    (R : DiagonalRetractData X)
    {γ' : AN.FloerTime → X} (hγ' : Continuous γ')
    (E' : Cap (fun z => γ' (turn.symm z)))
    {gx : Z → X} {gt : Z → AN.AngleCircle} {gτ : Z → ℝ}
    (hgx : Continuous gx) (hgt : Continuous gt) (hgτ : Continuous gτ)
    (hdist : ∀ z : Z, 0 ≤ gτ z → gτ z ≤ 1 →
      dist (R.embed (gx z)) (R.embed (γ' (AN.unitCircleToAngle.symm (gt z)))) < R.eps) :
    Continuous (fun z => capBlend R E' (gx z) (gt z) (gτ z)) := by
  let S0 : Set Z := {z | gτ z ≤ 0}
  let S1 : Set Z := {z | 0 ≤ gτ z ∧ gτ z ≤ 1}
  let S2 : Set Z := {z | 1 ≤ gτ z ∧ gτ z ≤ 2}
  let S3 : Set Z := {z | 2 ≤ gτ z}
  have hS0 : IsClosed S0 := isClosed_le hgτ continuous_const
  have hS1 : IsClosed S1 := (isClosed_le continuous_const hgτ).inter (isClosed_le hgτ continuous_const)
  have hS2 : IsClosed S2 := (isClosed_le continuous_const hgτ).inter (isClosed_le hgτ continuous_const)
  have hS3 : IsClosed S3 := isClosed_le continuous_const hgτ
  have hcov : S0 ∪ (S1 ∪ (S2 ∪ S3)) = Set.univ := by
    ext z; simp only [Set.mem_union, Set.mem_univ, iff_true, S0, S1, S2, S3, Set.mem_setOf_eq]
    by_cases h0 : gτ z ≤ 0
    · exact Or.inl h0
    · by_cases h1 : gτ z ≤ 1
      · exact Or.inr (Or.inl ⟨(not_le.mp h0).le, h1⟩)
      · by_cases h2 : gτ z ≤ 2
        · exact Or.inr (Or.inr (Or.inl ⟨(not_le.mp h1).le, h2⟩))
        · exact Or.inr (Or.inr (Or.inr (not_le.mp h2).le))
  have hc0 : ContinuousOn (fun z => capBlend R E' (gx z) (gt z) (gτ z)) S0 :=
    hgx.continuousOn.congr fun z hz => capBlend_of_le_zero R E' _ _ hz
  have hc1 : ContinuousOn (fun z => capBlend R E' (gx z) (gt z) (gτ z)) S1 := by
    rw [continuousOn_iff_continuous_restrict]
    have heq : S1.restrict (fun z => capBlend R E' (gx z) (gt z) (gτ z)) =
        fun z : S1 => R.interp (gx z.1) (γ' (AN.unitCircleToAngle.symm (gt z.1)))
          ⟨gτ z.1, z.2.1, z.2.2⟩ := by
      funext z; exact capBlend_of_mem_Icc_zero_one R E' _ _ z.2.1 z.2.2
    rw [heq]
    have hint := R.continuous_interp
      (hgx.comp continuous_subtype_val)
      ((hγ'.comp continuous_unitCircleToAngle_symm).comp (hgt.comp continuous_subtype_val))
      (fun z : S1 => hdist z.1 z.2.1 z.2.2)
    exact hint.comp (((hgτ.comp continuous_subtype_val).subtype_mk fun z => z.2).prod_mk continuous_id)
  have hc2 : ContinuousOn (fun z => capBlend R E' (gx z) (gt z) (gτ z)) S2 := by
    rw [continuousOn_iff_continuous_restrict]
    have heq : S2.restrict (fun z => capBlend R E' (gx z) (gt z) (gτ z)) =
        fun z : S2 => E'.val ⟨(((2 - gτ z.1 : ℝ) : ℂ) * (angleToLoop (gt z.1)).val),
          coe_mul_angleToLoop_mem (by linarith only [z.2.2]) (by linarith only [z.2.1]) (gt z.1)⟩ := by
      funext z; exact capBlend_of_mem_Icc_one_two R E' _ _ z.2.1 z.2.2
    rw [heq]
    exact E'.val.continuous.comp (Continuous.subtype_mk
      ((Complex.continuous_ofReal.comp
        (continuous_const.sub (hgτ.comp continuous_subtype_val))).mul
        (continuous_subtype_val.comp (angleToLoop.continuous.comp (hgt.comp continuous_subtype_val)))) _)
  have hc3 : ContinuousOn (fun z => capBlend R E' (gx z) (gt z) (gτ z)) S3 :=
    continuousOn_const.congr fun z hz => capBlend_of_ge_two R E' _ _ hz
  have hc23 : ContinuousOn (fun z => capBlend R E' (gx z) (gt z) (gτ z)) (S2 ∪ S3) := by
    rw [continuousOn_iff_continuous_restrict]
    refine continuous_of_isClosed_union (hS2.preimage continuous_subtype_val)
      (hS3.preimage continuous_subtype_val) ?_ ?_ ?_
    · ext ⟨z, hz⟩; simpa using hz
    · exact hc2.comp continuous_subtype_val.continuousOn fun x hx => hx
    · exact hc3.comp continuous_subtype_val.continuousOn fun x hx => hx
  have hc123 : ContinuousOn (fun z => capBlend R E' (gx z) (gt z) (gτ z)) (S1 ∪ (S2 ∪ S3)) := by
    rw [continuousOn_iff_continuous_restrict]
    refine continuous_of_isClosed_union (hS1.preimage continuous_subtype_val)
      ((hS2.union hS3).preimage continuous_subtype_val) ?_ ?_ ?_
    · ext ⟨z, hz⟩; simpa using hz
    · exact hc1.comp continuous_subtype_val.continuousOn fun x hx => hx
    · exact hc23.comp continuous_subtype_val.continuousOn fun x hx => hx
  exact continuous_of_isClosed_union hS0 (hS1.union (hS2.union hS3)) hcov hc0 hc123

/-! ### `interpCap` and self-interpolation homology invariance -/

/-- Collar from `γ'` to a nearby orbit `γ` via `R.interp`. -/
def interpCollar {X : Type} [TopologicalSpace X] (R : DiagonalRetractData X)
    {γ γ' : AN.FloerTime → X} (hγ : Continuous γ) (hγ' : Continuous γ')
    (hdist : ∀ t : AN.FloerTime, dist (R.embed (γ t)) (R.embed (γ' t)) < R.eps) :
    LoopCollar (fun z => γ' (turn.symm z)) (fun z => γ (turn.symm z)) where
  map :=
    ⟨fun p => R.interp (γ' (turn.symm p.2)) (γ (turn.symm p.2)) p.1,
      R.continuous_interp (hγ'.comp turn.symm.continuous) (hγ.comp turn.symm.continuous)
        (fun z => by rw [dist_embed_comm]; exact hdist (turn.symm z))⟩
  at_zero z := R.interp_zero _ _
  at_one z := R.interp_one _ _

/-- Cap for `γ` obtained by extending a cap `E'` for a nearby orbit `γ'` along `interpCollar`. -/
def interpCap {X : Type} [TopologicalSpace X] (R : DiagonalRetractData X)
    {γ γ' : AN.FloerTime → X} (hγ : Continuous γ) (hγ' : Continuous γ')
    (hdist : ∀ t : AN.FloerTime, dist (R.embed (γ t)) (R.embed (γ' t)) < R.eps)
    (E' : Cap (fun z => γ' (turn.symm z))) : Cap (fun z => γ (turn.symm z)) :=
  extendCap (interpCollar R hγ hγ' hdist) E'

theorem interpCap_val_radial {X : Type} [TopologicalSpace X] (R : DiagonalRetractData X)
    {γ γ' : AN.FloerTime → X} (hγ : Continuous γ) (hγ' : Continuous γ')
    (hdist : ∀ t : AN.FloerTime, dist (R.embed (γ t)) (R.embed (γ' t)) < R.eps)
    (E' : Cap (fun z => γ' (turn.symm z))) (t : AN.AngleCircle) {r : ℝ}
    (hr0 : 0 ≤ r) (hr1 : r ≤ 1) :
    (interpCap R hγ hγ' hdist E').val
      ⟨((r : ℂ) * (angleToLoop t).val), coe_mul_angleToLoop_mem hr0 hr1 t⟩ =
    if h : r ≤ 1 / 2 then
      E'.val ⟨(((2 * r : ℝ) : ℂ) * (angleToLoop t).val),
        coe_mul_angleToLoop_mem (by linarith only [hr0]) (by linarith only [h]) t⟩
    else
      R.interp (γ (AN.unitCircleToAngle.symm t)) (γ' (AN.unitCircleToAngle.symm t))
        ⟨2 - 2 * r, by linarith only [hr1], by linarith only [h]⟩ := by
  let w : CappingDisk := ⟨((r : ℂ) * (angleToLoop t).val), coe_mul_angleToLoop_mem hr0 hr1 t⟩
  have hwnorm : ‖w.val‖ = r := by
    change ‖((r : ℂ) * (angleToLoop t).val)‖ = r
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hr0, norm_angleToLoop_eq_one, mul_one]
  change extendCapFun (interpCollar R hγ hγ' hdist) E' w = _
  unfold extendCapFun
  by_cases h : r ≤ 1 / 2
  · rw [if_pos (hwnorm.le.trans h), dif_pos h]
    congr 1; apply Subtype.ext
    rw [doubleClamp_of_le_half (hwnorm.le.trans h)]
    change (2 : ℂ) * ((r : ℂ) * (angleToLoop t).val) = ((2 * r : ℝ) : ℂ) * (angleToLoop t).val
    push_cast; ring
  · have hr_pos : 0 < r := by linarith only [h]
    have hw_not : ¬ ‖w.val‖ ≤ 1 / 2 := by rw [hwnorm]; exact h
    rw [if_neg hw_not, dif_neg h]
    have hrad : radialDir w = angleToLoop t := by
      apply Subtype.ext
      rw [radialDir_of_pos (hwnorm ▸ hr_pos), hwnorm]
      push_cast; rw [one_div]
      change ((r : ℂ)⁻¹ * ((r : ℂ) * (angleToLoop t).val)) = (angleToLoop t).val
      rw [← mul_assoc, inv_mul_cancel₀ (Complex.ofReal_ne_zero.mpr hr_pos.ne'), one_mul]
    have hout : outerParam ‖w.val‖ = unitInterval.symm ⟨2 - 2 * r, by linarith only [hr1], by linarith only [h]⟩ := by
      apply Subtype.ext
      rw [outerParam_of_mem (by rw [hwnorm]; linarith only [h]) (by rw [hwnorm]; exact hr1), hwnorm]
      simp only [unitInterval.coe_symm_eq]; ring
    change R.interp (γ' (turn.symm (radialDir w))) (γ (turn.symm (radialDir w))) (outerParam ‖w.val‖) = _
    rw [hrad, turn_symm_angleToLoop, hout, interp_symm]

/-- Constant folding map `AN.RiemannSphere → CappingDisk` collapsing the middle annulus onto `∂D`. -/
private def foldConstFun : AN.RiemannSphere → CappingDisk
  | OnePoint.infty => ⟨0, by simp⟩
  | OnePoint.some z =>
    if h1 : ‖z‖ ≤ Real.exp (-1) then
      ⟨(Real.exp 1 : ℂ) * z, by
        rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (Real.exp_pos 1).le]
        have hmul := mul_le_mul_of_nonneg_left h1 (Real.exp_pos 1).le
        rw [← Real.exp_add, add_neg_cancel, Real.exp_zero] at hmul
        exact hmul⟩
    else if h2 : Real.exp 1 ≤ ‖z‖ then
      ⟨(Real.exp 1 : ℂ) * (starRingEnd ℂ z)⁻¹, by
        have hzpos : 0 < ‖z‖ := lt_of_lt_of_le (Real.exp_pos 1) h2
        rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (Real.exp_pos 1).le,
          norm_inv, norm_conj_complex, mul_inv_le_iff₀ hzpos, one_mul]
        exact h2⟩
    else
      ⟨(‖z‖ : ℂ)⁻¹ * z, by
        have hzpos : 0 < ‖z‖ := lt_trans (Real.exp_pos (-1)) (not_le.mp h1)
        rw [norm_mul, norm_inv, Complex.norm_real, Real.norm_of_nonneg hzpos.le,
          inv_mul_cancel₀ hzpos.ne']⟩

private lemma foldConstFun_coe (z : ℂ) :
    foldConstFun (OnePoint.some z) =
      if h1 : ‖z‖ ≤ Real.exp (-1) then
        ⟨(Real.exp 1 : ℂ) * z, by
          rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (Real.exp_pos 1).le]
          have hmul := mul_le_mul_of_nonneg_left h1 (Real.exp_pos 1).le
          rw [← Real.exp_add, add_neg_cancel, Real.exp_zero] at hmul
          exact hmul⟩
      else if h2 : Real.exp 1 ≤ ‖z‖ then
        ⟨(Real.exp 1 : ℂ) * (starRingEnd ℂ z)⁻¹, by
          have hzpos : 0 < ‖z‖ := lt_of_lt_of_le (Real.exp_pos 1) h2
          rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (Real.exp_pos 1).le,
            norm_inv, norm_conj_complex, mul_inv_le_iff₀ hzpos, one_mul]
          exact h2⟩
      else
        ⟨(‖z‖ : ℂ)⁻¹ * z, by
          have hzpos : 0 < ‖z‖ := lt_trans (Real.exp_pos (-1)) (not_le.mp h1)
          rw [norm_mul, norm_inv, Complex.norm_real, Real.norm_of_nonneg hzpos.le,
            inv_mul_cancel₀ hzpos.ne']⟩ := rfl

private lemma continuous_foldConstFun : Continuous foldConstFun := by
  let f : AN.RiemannSphere → ℂ := fun x => (foldConstFun x).val
  suffices hf : Continuous f from hf.subtype_mk _
  rw [continuous_iff_continuousAt]
  intro x
  induction x using OnePoint.rec with
  | infty =>
    rw [ContinuousAt]
    have hval : f OnePoint.infty = 0 := rfl
    rw [hval, Metric.tendsto_nhds]
    intro ε hε
    rw [Filter.Eventually, OnePoint.nhds_infty_eq, Filter.mem_sup, Filter.mem_map,
      coclosedCompact_eq_cocompact, Filter.mem_cocompact]
    let R : ℝ := max (Real.exp 1) (Real.exp 1 / ε + 1)
    refine ⟨⟨Metric.closedBall 0 R, isCompact_closedBall 0 R, fun z hz => ?_⟩, ?_⟩
    · rw [Set.mem_compl_iff, Metric.mem_closedBall, dist_zero_right, not_le] at hz
      have hz_ge : Real.exp 1 ≤ ‖z‖ := le_trans (le_max_left _ _) hz.le
      have hnot1 : ¬ ‖z‖ ≤ Real.exp (-1) := by
        have : Real.exp (-1) < Real.exp 1 := Real.exp_lt_exp.mpr (by norm_num)
        linarith only [hz_ge, this]
      have hfval : f (OnePoint.some z) = (Real.exp 1 : ℂ) * (starRingEnd ℂ z)⁻¹ := by
        change (foldConstFun (OnePoint.some z)).val = _
        rw [foldConstFun_coe, dif_neg hnot1, dif_pos hz_ge]
      change dist (f (OnePoint.some z)) 0 < ε
      rw [hfval, dist_zero_right, norm_mul, Complex.norm_real,
        Real.norm_of_nonneg (Real.exp_pos 1).le, norm_inv, norm_conj_complex]
      have hzpos : 0 < ‖z‖ := lt_of_lt_of_le (Real.exp_pos 1) hz_ge
      rw [← div_eq_mul_inv, div_lt_iff₀ hzpos]
      have h1 : Real.exp 1 / ε < ‖z‖ := by linarith only [hz, le_max_right (Real.exp 1) (Real.exp 1 / ε + 1)]
      exact (div_lt_iff₀ hε).mp h1 |>.trans_eq (mul_comm _ _)
    · change dist (f OnePoint.infty) 0 < ε
      rw [hval, dist_self]; exact hε
  | coe z₀ =>
    rw [OnePoint.continuousAt_coe]
    let g1 : ℂ → ℂ := fun z => (Real.exp 1 : ℂ) * z
    let g2 : ℂ → ℂ := fun z => (Real.exp 1 : ℂ) * (starRingEnd ℂ z)⁻¹
    let g3 : ℂ → ℂ := fun z => (‖z‖ : ℂ)⁻¹ * z
    let hfun : ℂ → ℂ := fun z => if ‖z‖ ≤ Real.exp (-1) then g1 z
      else if Real.exp 1 ≤ ‖z‖ then g2 z else g3 z
    have hg : (fun z : ℂ => f (OnePoint.some z)) = hfun := by
      funext z; change (foldConstFun (OnePoint.some z)).val = hfun z
      rw [foldConstFun_coe]; dsimp only [hfun]; split_ifs <;> rfl
    change ContinuousAt (fun z : ℂ => f (OnePoint.some z)) z₀
    rw [hg]
    have hA : IsClosed {z : ℂ | ‖z‖ ≤ Real.exp (-1)} := isClosed_le continuous_norm continuous_const
    have hB : IsClosed {z : ℂ | Real.exp (-1) ≤ ‖z‖ ∧ ‖z‖ ≤ Real.exp 1} :=
      (isClosed_le continuous_const continuous_norm).inter (isClosed_le continuous_norm continuous_const)
    have hC : IsClosed {z : ℂ | Real.exp 1 ≤ ‖z‖} := isClosed_le continuous_const continuous_norm
    have hcov : {z : ℂ | ‖z‖ ≤ Real.exp (-1)} ∪
        ({z : ℂ | Real.exp (-1) ≤ ‖z‖ ∧ ‖z‖ ≤ Real.exp 1} ∪
          {z : ℂ | Real.exp 1 ≤ ‖z‖}) = Set.univ := by
      ext z; simp only [Set.mem_union, Set.mem_setOf_eq, Set.mem_univ, iff_true]
      by_cases h1 : ‖z‖ ≤ Real.exp (-1)
      · exact Or.inl h1
      · by_cases h2 : ‖z‖ ≤ Real.exp 1
        · exact Or.inr (Or.inl ⟨(not_le.mp h1).le, h2⟩)
        · exact Or.inr (Or.inr (not_le.mp h2).le)
    refine (continuous_of_isClosed_union hA (hB.union hC) hcov ?_ ?_).continuousAt
    · exact ((continuous_const (y := ((Real.exp 1 : ℝ) : ℂ))).mul continuous_id).continuousOn.congr fun z hz => by
        have hz' : ‖z‖ ≤ Real.exp (-1) := hz
        dsimp only [hfun, g1, id_eq]; rw [if_pos hz']
    · have hB_cont : ContinuousOn hfun {z : ℂ | Real.exp (-1) ≤ ‖z‖ ∧ ‖z‖ ≤ Real.exp 1} := by
        have hg3_on : ContinuousOn g3 {z : ℂ | Real.exp (-1) ≤ ‖z‖ ∧ ‖z‖ ≤ Real.exp 1} := by
          refine ((Complex.continuous_ofReal.comp continuous_norm).continuousOn.inv₀ ?_).mul continuousOn_id
          intro z hz; exact Complex.ofReal_ne_zero.mpr (lt_of_lt_of_le (Real.exp_pos (-1)) hz.1).ne'
        refine hg3_on.congr fun z hz => ?_
        dsimp only [hfun]
        by_cases h1 : ‖z‖ ≤ Real.exp (-1)
        · have hnorm : ‖z‖ = Real.exp (-1) := le_antisymm h1 hz.1
          rw [if_pos h1]; dsimp only [g1, g3]; rw [hnorm]
          congr 1; rw [← Complex.ofReal_inv, Real.exp_neg, inv_inv]
        · by_cases h2 : Real.exp 1 ≤ ‖z‖
          · have hnorm : ‖z‖ = Real.exp 1 := le_antisymm hz.2 h2
            rw [if_neg h1, if_pos h2]; dsimp only [g2, g3]; rw [hnorm]
            have hmul_conj : z * starRingEnd ℂ z = (‖z‖ ^ 2 : ℂ) := by
              rw [Complex.mul_conj, Complex.normSq_eq_abs, Complex.norm_eq_abs]; norm_cast
            have hconj_ne : starRingEnd ℂ z ≠ 0 :=
              (map_ne_zero (starRingEnd ℂ)).mpr (norm_pos_iff.mp (hnorm ▸ Real.exp_pos 1))
            have he_ne : (Real.exp 1 : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (Real.exp_pos 1).ne'
            have hinv_eq : (starRingEnd ℂ z)⁻¹ = z / ((Real.exp 1 : ℂ) ^ 2) := by
              rw [eq_div_iff (pow_ne_zero 2 he_ne)]
              have h2' : (Real.exp 1 : ℂ) ^ 2 = z * starRingEnd ℂ z := by rw [hmul_conj, hnorm]
              rw [h2', mul_left_comm, inv_mul_cancel₀ hconj_ne, mul_one]
            rw [hinv_eq]; field_simp [he_ne]; ring
          · rw [if_neg h1, if_neg h2]
      have hC_cont : ContinuousOn hfun {z : ℂ | Real.exp 1 ≤ ‖z‖} := by
        have hg2_on : ContinuousOn g2 {z : ℂ | Real.exp 1 ≤ ‖z‖} := by
          refine continuousOn_const.mul (Complex.continuous_conj.continuousOn.inv₀ ?_)
          intro z hz; exact (map_ne_zero (starRingEnd ℂ)).mpr (norm_pos_iff.mp (lt_of_lt_of_le (Real.exp_pos 1) hz))
        refine hg2_on.congr fun z hz => ?_
        have hz' : Real.exp 1 ≤ ‖z‖ := hz
        have hnot1 : ¬ ‖z‖ ≤ Real.exp (-1) := by
          have : Real.exp (-1) < Real.exp 1 := Real.exp_lt_exp.mpr (by norm_num)
          linarith only [hz', this]
        dsimp only [hfun]; rw [if_neg hnot1, if_pos hz']
      rw [continuousOn_iff_continuous_restrict]
      refine continuous_of_isClosed_union (hB.preimage continuous_subtype_val)
        (hC.preimage continuous_subtype_val) ?_ ?_ ?_
      · ext ⟨z, hz⟩; simpa using hz
      · exact hB_cont.comp continuous_subtype_val.continuousOn fun x hx => hx
      · exact hC_cont.comp continuous_subtype_val.continuousOn fun x hx => hx

/-- When `γ = γ'`, `interpCap R hγ hγ hdist E'` has the same Floer chain modulo boundaries as `E'`. -/
theorem interpCap_self_homology {X : Type} [TopologicalSpace X]
    (T : TriangleChart) (R : DiagonalRetractData X)
    {γ : AN.FloerTime → X} (hγ : Continuous γ)
    (hdist : ∀ t : AN.FloerTime, dist (R.embed (γ t)) (R.embed (γ t)) < R.eps)
    (E : Cap (fun z => γ (turn.symm z))) :
    (triangleCap T (interpCap R hγ hγ hdist E)).chain - (triangleCap T E).chain ∈
      AN.FloerCap.boundaries X := by
  -- Use the constant cylinder `U(t, s) = γ(t)`:
  let U : AN.Cylinder → X := fun q => γ (AN.unitCircleToAngle.symm q.1)
  have hU : Continuous U := (hγ.comp continuous_unitCircleToAngle_symm).comp continuous_fst
  have hneg : AN.TendstoLoopUniformly U (fun t => γ (AN.unitCircleToAngle.symm t)) atBot := by
    intro W _ hW
    exact Filter.Eventually.of_forall fun _ t => hW t
  have hpos : AN.TendstoLoopUniformly U (fun t => γ (AN.unitCircleToAngle.symm t)) atTop := by
    intro W _ hW
    exact Filter.Eventually.of_forall fun _ t => hW t
  have hcollar_eq : interpCollar R hγ hγ hdist = cylinderCollar hU hγ hγ hneg hpos := by
    have hmap : (interpCollar R hγ hγ hdist).map = (cylinderCollar hU hγ hγ hneg hpos).map := by
      refine ContinuousMap.ext fun p => ?_
      change R.interp (γ (turn.symm p.2)) (γ (turn.symm p.2)) p.1 =
        compactifiedCylinderAngle U (fun a => γ (AN.unitCircleToAngle.symm a))
          (fun a => γ (AN.unitCircleToAngle.symm a)) (angleToLoop.symm p.2, 2 * (p.1 : ℝ) - 1)
      rw [R.interp_self]
      unfold compactifiedCylinderAngle
      have ht : AN.unitCircleToAngle.symm (angleToLoop.symm p.2) = turn.symm p.2 := by
        rw [← turn_symm_angleToLoop (angleToLoop.symm p.2), Homeomorph.apply_symm_apply]
      split_ifs <;> simp only [U, ht]
    cases hc : interpCollar R hγ hγ hdist
    cases hd : cylinderCollar hU hγ hγ hneg hpos
    rw [hc, hd] at hmap
    dsimp only at hmap
    subst hmap; rfl
  -- By `extendCap_annulus_homology`: `extendCap (cylinderCollar U) E - E - annulusChain(U) ∈ boundaries`.
  have hext := extendCap_annulus_homology T hU hγ hγ hneg hpos E
  have hcap_eq : interpCap R hγ hγ hdist E = extendCap (cylinderCollar hU hγ hγ hneg hpos) E := by
    unfold interpCap; rw [hcollar_eq]
  -- And `stdCappedSphere U E E` factors through `foldConst : AN.RiemannSphere → CappingDisk`, so nullhomotopic!
  let foldConst : C(AN.RiemannSphere, CappingDisk) := ⟨foldConstFun, continuous_foldConstFun⟩
  have hfactor : stdCappedSphere hU hγ hγ hneg hpos E E = E.val.comp foldConst := by
    refine ContinuousMap.ext fun x => ?_
    induction x using OnePoint.rec with
    | infty => rfl
    | coe z =>
      change stdCappedSphereFun U γ γ E E (OnePoint.some z) = E.val (foldConstFun (OnePoint.some z))
      rw [stdCappedSphereFun_coe, foldConstFun_coe]
      split_ifs with h1 h2
      · rfl
      · rfl
      · have hzpos : 0 < ‖z‖ := lt_trans (Real.exp_pos (-1)) (not_le.mp h1)
        have hw : ∀ hmem, (⟨(‖z‖ : ℂ)⁻¹ * z, hmem⟩ : CappingDisk) =
            boundaryPoint (angleToLoop (Complex.arg z : AN.AngleCircle)) := fun _ => by
          apply Subtype.ext
          change (‖z‖ : ℂ)⁻¹ * z = (angleToLoop (Complex.arg z : AN.AngleCircle)).val
          have hmul := angleToLoop_arg_mul z
          calc (‖z‖ : ℂ)⁻¹ * z
              = (‖z‖ : ℂ)⁻¹ * ((‖z‖ : ℂ) * (angleToLoop (Complex.arg z : AN.AngleCircle)).val) := by
                rw [hmul]
            _ = (angleToLoop (Complex.arg z : AN.AngleCircle)).val := by
                rw [← mul_assoc, inv_mul_cancel₀ (Complex.ofReal_ne_zero.mpr hzpos.ne'), one_mul]
        rw [hw, E.property]
        change AN.compactifiedCylinderMap U _ _ _ = γ (turn.symm (angleToLoop (Complex.arg z : AN.AngleCircle)))
        rw [turn_symm_angleToLoop]
        unfold AN.compactifiedCylinderMap
        split_ifs <;> rfl
  have hhom : ContinuousMap.Homotopic (stdCappedSphere hU hγ hγ hneg hpos E E)
      (ContinuousMap.const AN.RiemannSphere (E.val ⟨0, by simp⟩)) := by
    rw [hfactor]
    let shrinkMem : ∀ p : unitInterval × CappingDisk,
        ‖Complex.ofReal (1 - (p.1 : ℝ)) * p.2.val‖ ≤ 1 := fun p => by
      rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (sub_nonneg.mpr p.1.2.2)]
      exact mul_le_one₀ (by linarith only [p.1.2.1]) (norm_nonneg _) p.2.property
    let shrink : C(unitInterval × CappingDisk, CappingDisk) :=
      ⟨fun p => ⟨Complex.ofReal (1 - (p.1 : ℝ)) * p.2.val, shrinkMem p⟩,
        Continuous.subtype_mk
          ((Complex.continuous_ofReal.comp
              (continuous_const.sub (continuous_subtype_val.comp continuous_fst))).mul
            (continuous_subtype_val.comp continuous_snd)) shrinkMem⟩
    refine ⟨{
      toFun := fun p => E.val (shrink (p.1, foldConst p.2))
      continuous_toFun := E.val.continuous.comp
        (shrink.continuous.comp (continuous_fst.prod_mk (foldConst.continuous.comp continuous_snd)))
      map_zero_left := fun x => by
        change E.val (shrink (0, foldConst x)) = E.val (foldConst x)
        congr 1; apply Subtype.ext
        change Complex.ofReal (1 - (0 : ℝ)) * (foldConst x).val = (foldConst x).val
        rw [sub_zero, Complex.ofReal_one, one_mul]
      map_one_left := fun x => by
        change E.val (shrink (1, foldConst x)) = E.val ⟨0, by simp⟩
        congr 1; apply Subtype.ext
        change Complex.ofReal (1 - (1 : ℝ)) * (foldConst x).val = 0
        rw [sub_self, Complex.ofReal_zero, zero_mul] }⟩
  have hbdry_sphere : AN.sphereChain (stdCappedSphere hU hγ hγ hneg hpos E E) ∈
      AN.FloerCap.boundaries X := by
    have hpush0 : homologyMap (stdCappedSphere hU hγ hγ hneg hpos E E) 2 sphereFundClass = 0 := by
      rw [ImplicitAtlas.Impl.Full.GW.GromovBubbling.ClassHomotopy.Basic.proved hhom]
      have hzero : pushChain (ContinuousMap.const AN.RiemannSphere (E.val ⟨0, by simp⟩)) 2
          sphereParamCycle = 0 := by
        unfold sphereParamCycle
        rw [map_sub, pushChain_single, pushChain_single]
        have hconst : ∀ s : Simplex 2 AN.RiemannSphere,
            (ContinuousMap.const AN.RiemannSphere (E.val ⟨0, by simp⟩)).comp s =
              ContinuousMap.const _ (E.val ⟨0, by simp⟩) := fun _ => ContinuousMap.ext fun _ => rfl
        rw [hconst, hconst, sub_self]
      change Submodule.Quotient.mk
          (p := (relBoundaries (∅ : Set X) 2).comap (relCycles (∅ : Set X) 2).subtype)
          ⟨pushChain (ContinuousMap.const AN.RiemannSphere (E.val ⟨0, by simp⟩)) 2 sphereParamCycle,
            pushChain_relCycles _ (fun _ h => h.elim) 2 sphereParamCycle_mem_cycles⟩ = 0
      rw [Submodule.Quotient.mk_eq_zero]
      change pushChain (ContinuousMap.const AN.RiemannSphere (E.val ⟨0, by simp⟩)) 2 sphereParamCycle ∈
        relBoundaries (∅ : Set X) 2
      rw [hzero]; exact Submodule.zero_mem _
    rw [← chainToFloer_push_sphereParamCycle, ← mem_relBoundaries_iff_mem_floerBoundaries]
    exact (Submodule.Quotient.mk_eq_zero
      (p := (relBoundaries (∅ : Set X) 2).comap (relCycles (∅ : Set X) 2).subtype)).mp hpush0
  have hdecomp := sphereChain_stdCappedSphere T hU hγ hγ hneg hpos E E
  have hann_bdry : AN.annulusChain (AN.compactifiedCylinderMap U
      (fun t => γ (AN.unitCircleToAngle.symm t))
      (fun t => γ (AN.unitCircleToAngle.symm t))) ∈ AN.FloerCap.boundaries X := by
    have hsub : AN.annulusChain (AN.compactifiedCylinderMap U
        (fun t => γ (AN.unitCircleToAngle.symm t))
        (fun t => γ (AN.unitCircleToAngle.symm t))) =
        AN.sphereChain (stdCappedSphere hU hγ hγ hneg hpos E E) -
        (AN.sphereChain (stdCappedSphere hU hγ hγ hneg hpos E E) -
          ((triangleCap T E).chain +
            AN.annulusChain (AN.compactifiedCylinderMap U
              (fun t => γ (AN.unitCircleToAngle.symm t))
              (fun t => γ (AN.unitCircleToAngle.symm t))) -
            (triangleCap T E).chain)) := by abel
    rw [hsub]
    exact AddSubgroup.sub_mem _ hbdry_sphere hdecomp
  rw [hcap_eq]
  have hfin : (triangleCap T (extendCap (cylinderCollar hU hγ hγ hneg hpos) E)).chain -
      (triangleCap T E).chain =
      ((triangleCap T (extendCap (cylinderCollar hU hγ hγ hneg hpos) E)).chain -
        (triangleCap T E).chain -
        AN.annulusChain (AN.compactifiedCylinderMap U
          (fun t => γ (AN.unitCircleToAngle.symm t))
          (fun t => γ (AN.unitCircleToAngle.symm t)))) +
      AN.annulusChain (AN.compactifiedCylinderMap U
        (fun t => γ (AN.unitCircleToAngle.symm t))
        (fun t => γ (AN.unitCircleToAngle.symm t))) := by abel
  rw [hfin]
  exact AddSubgroup.add_mem _ hext hann_bdry

/-! ### Piecewise-linear radial cutoff `cutoffτ` and `cutoffCappedSphere` -/

/-- Piecewise-linear cutoff `ℝ → [0, 2]` with transitions at `R₀ < R₁ < R₂`:
`0` on `r ≤ R₀`, linear `0 → 1` on `[R₀, R₁]`, linear `1 → 2` on `[R₁, R₂]`, `2` on `r ≥ R₂`. -/
def cutoffτ (R₀ R₁ R₂ r : ℝ) : ℝ :=
  if r ≤ R₀ then 0
  else if r ≤ R₁ then (r - R₀) / (R₁ - R₀)
  else if r ≤ R₂ then 1 + (r - R₁) / (R₂ - R₁)
  else 2

theorem cutoffτ_of_le {R₀ R₁ R₂ r : ℝ} (hr : r ≤ R₀) : cutoffτ R₀ R₁ R₂ r = 0 := by
  unfold cutoffτ; rw [if_pos hr]

theorem cutoffτ_of_ge {R₀ R₁ R₂ r : ℝ} (h01 : R₀ < R₁) (h12 : R₁ < R₂) (hr : R₂ ≤ r) :
    cutoffτ R₀ R₁ R₂ r = 2 := by
  unfold cutoffτ
  rw [if_neg (by linarith only [h01, h12, hr]), if_neg (by linarith only [h12, hr])]
  by_cases h2 : r ≤ R₂
  · have heq : r = R₂ := le_antisymm h2 hr
    rw [if_pos h2, heq, div_self (by linarith only [h12])]; norm_num
  · rw [if_neg h2]

theorem cutoffτ_nonneg {R₀ R₁ R₂ : ℝ} (h01 : R₀ < R₁) (h12 : R₁ < R₂) (r : ℝ) :
    0 ≤ cutoffτ R₀ R₁ R₂ r := by
  unfold cutoffτ
  split_ifs with h1 h2 h3
  · exact le_rfl
  · exact div_nonneg (by linarith only [h1]) (by linarith only [h01])
  · have : 0 ≤ (r - R₁) / (R₂ - R₁) := div_nonneg (by linarith only [h2]) (by linarith only [h12])
    linarith only [this]
  · norm_num

theorem cutoffτ_le_two {R₀ R₁ R₂ : ℝ} (h01 : R₀ < R₁) (h12 : R₁ < R₂) (r : ℝ) :
    cutoffτ R₀ R₁ R₂ r ≤ 2 := by
  unfold cutoffτ
  split_ifs with h1 h2 h3
  · norm_num
  · have : (r - R₀) / (R₁ - R₀) ≤ 1 := (div_le_one (by linarith only [h01])).mpr (by linarith only [h2])
    linarith only [this]
  · have : (r - R₁) / (R₂ - R₁) ≤ 1 := (div_le_one (by linarith only [h12])).mpr (by linarith only [h3])
    linarith only [this]
  · exact le_rfl

theorem continuous_cutoffτ {R₀ R₁ R₂ : ℝ} (h01 : R₀ < R₁) (h12 : R₁ < R₂) :
    Continuous (cutoffτ R₀ R₁ R₂) := by
  let A : Set ℝ := {r | r ≤ R₀}
  let B : Set ℝ := {r | R₀ ≤ r ∧ r ≤ R₁}
  let C : Set ℝ := {r | R₁ ≤ r ∧ r ≤ R₂}
  let D : Set ℝ := {r | R₂ ≤ r}
  have hA : IsClosed A := isClosed_le continuous_id continuous_const
  have hB : IsClosed B := (isClosed_le continuous_const continuous_id).inter (isClosed_le continuous_id continuous_const)
  have hC : IsClosed C := (isClosed_le continuous_const continuous_id).inter (isClosed_le continuous_id continuous_const)
  have hD : IsClosed D := isClosed_le continuous_const continuous_id
  have hcov : A ∪ (B ∪ (C ∪ D)) = Set.univ := by
    ext r; simp only [Set.mem_union, Set.mem_univ, iff_true, A, B, C, D, Set.mem_setOf_eq]
    by_cases h1 : r ≤ R₀
    · exact Or.inl h1
    · by_cases h2 : r ≤ R₁
      · exact Or.inr (Or.inl ⟨(not_le.mp h1).le, h2⟩)
      · by_cases h3 : r ≤ R₂
        · exact Or.inr (Or.inr (Or.inl ⟨(not_le.mp h2).le, h3⟩))
        · exact Or.inr (Or.inr (Or.inr (not_le.mp h3).le))
  have hcA : ContinuousOn (cutoffτ R₀ R₁ R₂) A :=
    continuousOn_const.congr fun r hr => cutoffτ_of_le hr
  have hcB : ContinuousOn (cutoffτ R₀ R₁ R₂) B := by
    refine ((continuousOn_id.sub (continuousOn_const (c := R₀))).div_const (R₁ - R₀)).congr fun r hr => ?_
    unfold cutoffτ
    dsimp only [id_eq]
    by_cases h1 : r ≤ R₀
    · have heq : r = R₀ := le_antisymm h1 hr.1
      rw [if_pos h1, heq, sub_self, zero_div]
    · rw [if_neg h1, if_pos hr.2]
  have hcC : ContinuousOn (cutoffτ R₀ R₁ R₂) C := by
    refine ((continuousOn_const (c := (1 : ℝ))).add
      ((continuousOn_id.sub (continuousOn_const (c := R₁))).div_const (R₂ - R₁))).congr
      fun r hr => ?_
    unfold cutoffτ
    dsimp only [id_eq]
    have hnot0 : ¬ r ≤ R₀ := by linarith only [h01, hr.1]
    by_cases h2 : r ≤ R₁
    · have heq : r = R₁ := le_antisymm h2 hr.1
      rw [if_neg hnot0, if_pos h2, heq, div_self (by linarith only [h01]), sub_self, zero_div, add_zero]
    · rw [if_neg hnot0, if_neg h2, if_pos hr.2]
  have hcD : ContinuousOn (cutoffτ R₀ R₁ R₂) D :=
    continuousOn_const.congr fun r hr => cutoffτ_of_ge h01 h12 hr
  have hcCD : ContinuousOn (cutoffτ R₀ R₁ R₂) (C ∪ D) := by
    rw [continuousOn_iff_continuous_restrict]
    refine continuous_of_isClosed_union (hC.preimage continuous_subtype_val)
      (hD.preimage continuous_subtype_val) ?_ ?_ ?_
    · ext ⟨r, hr⟩; simpa using hr
    · exact hcC.comp continuous_subtype_val.continuousOn fun x hx => hx
    · exact hcD.comp continuous_subtype_val.continuousOn fun x hx => hx
  have hcBCD : ContinuousOn (cutoffτ R₀ R₁ R₂) (B ∪ (C ∪ D)) := by
    rw [continuousOn_iff_continuous_restrict]
    refine continuous_of_isClosed_union (hB.preimage continuous_subtype_val)
      ((hC.union hD).preimage continuous_subtype_val) ?_ ?_ ?_
    · ext ⟨r, hr⟩; simpa using hr
    · exact hcB.comp continuous_subtype_val.continuousOn fun x hx => hx
    · exact hcCD.comp continuous_subtype_val.continuousOn fun x hx => hx
  exact continuous_of_isClosed_union hA (hB.union (hC.union hD)) hcov hcA hcBCD

/-- Radius function `r_A(u) ∈ [0, 1]` corresponding to `cutoffτ R₀ R₁ R₂ u` inside `interpCap`. -/
def cutoffRad (R₀ R₁ R₂ u : ℝ) : ℝ :=
  if u ≤ R₀ then 1
  else if u ≤ R₁ then 1 - (u - R₀) / (2 * (R₁ - R₀))
  else if u ≤ R₂ then (R₂ - u) / (2 * (R₂ - R₁))
  else 0

theorem cutoffRad_mem_Icc {R₀ R₁ R₂ : ℝ} (h01 : R₀ < R₁) (h12 : R₁ < R₂) (u : ℝ) :
    0 ≤ cutoffRad R₀ R₁ R₂ u ∧ cutoffRad R₀ R₁ R₂ u ≤ 1 := by
  unfold cutoffRad
  split_ifs with h1 h2 h3
  · exact ⟨by norm_num, le_rfl⟩
  · have hge : 0 ≤ (u - R₀) / (2 * (R₁ - R₀)) := div_nonneg (by linarith only [h1]) (by linarith only [h01])
    have hle : (u - R₀) / (2 * (R₁ - R₀)) ≤ 1 / 2 := by
      rw [div_le_div_iff₀ (by linarith only [h01]) (by norm_num)]; linarith only [h2]
    constructor <;> linarith only [hge, hle]
  · have hge : 0 ≤ (R₂ - u) / (2 * (R₂ - R₁)) := div_nonneg (by linarith only [h3]) (by linarith only [h12])
    have hle : (R₂ - u) / (2 * (R₂ - R₁)) ≤ 1 / 2 := by
      rw [div_le_div_iff₀ (by linarith only [h12]) (by norm_num)]; linarith only [h2]
    constructor <;> linarith only [hge, hle]
  · exact ⟨le_rfl, by norm_num⟩

theorem continuous_cutoffRad {R₀ R₁ R₂ : ℝ} (h01 : R₀ < R₁) (h12 : R₁ < R₂) :
    Continuous (cutoffRad R₀ R₁ R₂) := by
  have heq : cutoffRad R₀ R₁ R₂ = fun u => 1 - cutoffτ R₀ R₁ R₂ u / 2 := by
    funext u; unfold cutoffRad cutoffτ
    split_ifs with h1 h2 h3
    · ring
    · field_simp [(by linarith only [h01] : R₁ - R₀ ≠ 0)]; ring
    · field_simp [(by linarith only [h12] : R₂ - R₁ ≠ 0)]; ring
    · ring
  rw [heq]
  exact continuous_const.sub ((continuous_cutoffτ h01 h12).div_const 2)

theorem interpCap_cutoffRad_eq_capBlend {X : Type} [TopologicalSpace X]
    (R : DiagonalRetractData X)
    {γ γ' : AN.FloerTime → X} (hγ : Continuous γ) (hγ' : Continuous γ')
    (hdist : ∀ t : AN.FloerTime, dist (R.embed (γ t)) (R.embed (γ' t)) < R.eps)
    (E' : Cap (fun z => γ' (turn.symm z)))
    {R₀ R₁ R₂ : ℝ} (h01 : R₀ < R₁) (h12 : R₁ < R₂)
    (t : AN.AngleCircle) {u : ℝ} (hu : R₀ ≤ u) :
    (interpCap R hγ hγ' hdist E').val
      ⟨((cutoffRad R₀ R₁ R₂ u : ℝ) : ℂ) * (angleToLoop t).val,
        coe_mul_angleToLoop_mem (cutoffRad_mem_Icc h01 h12 u).1
          (cutoffRad_mem_Icc h01 h12 u).2 t⟩ =
    capBlend R E' (γ (AN.unitCircleToAngle.symm t)) t (cutoffτ R₀ R₁ R₂ u) := by
  have hmem := cutoffRad_mem_Icc h01 h12 u
  rw [interpCap_val_radial R hγ hγ' hdist E' t hmem.1 hmem.2]
  by_cases h1 : u ≤ R₁
  · have hrad_val : cutoffRad R₀ R₁ R₂ u = 1 - (u - R₀) / (2 * (R₁ - R₀)) := by
      unfold cutoffRad
      by_cases h0 : u ≤ R₀
      · have heq : u = R₀ := le_antisymm h0 hu
        rw [if_pos h0, heq, sub_self, zero_div, sub_zero]
      · rw [if_neg h0, if_pos h1]
    have hτ_val : cutoffτ R₀ R₁ R₂ u = (u - R₀) / (R₁ - R₀) := by
      unfold cutoffτ
      by_cases h0 : u ≤ R₀
      · have heq : u = R₀ := le_antisymm h0 hu
        rw [if_pos h0, heq, sub_self, zero_div]
      · rw [if_neg h0, if_pos h1]
    have hτ0 : 0 ≤ cutoffτ R₀ R₁ R₂ u := cutoffτ_nonneg h01 h12 u
    have hτ1 : cutoffτ R₀ R₁ R₂ u ≤ 1 := by
      rw [hτ_val, div_le_one (by linarith only [h01])]; linarith only [h1]
    rw [capBlend_of_mem_Icc_zero_one R E' _ _ hτ0 hτ1]
    by_cases hhalf : cutoffRad R₀ R₁ R₂ u ≤ 1 / 2
    · have hu1 : u = R₁ := by
        rw [hrad_val] at hhalf
        have h1' : (1 : ℝ) / 2 ≤ (u - R₀) / (2 * (R₁ - R₀)) := by linarith only [hhalf]
        rw [div_le_div_iff₀ (by norm_num) (by linarith only [h01])] at h1'
        linarith only [h1, h1']
      rw [dif_pos hhalf]
      have hτ_eq1 : (⟨cutoffτ R₀ R₁ R₂ u, hτ0, hτ1⟩ : unitInterval) = 1 := by
        apply Subtype.ext; change cutoffτ R₀ R₁ R₂ u = 1
        rw [hτ_val, hu1, div_self (by linarith only [h01])]
      rw [hτ_eq1, R.interp_one]
      have hrad_half : cutoffRad R₀ R₁ R₂ u = 1 / 2 := by
        rw [hrad_val, hu1]; field_simp [(by linarith only [h01] : R₁ - R₀ ≠ 0)]; ring
      have hw : ∀ hmem, (⟨(((2 * cutoffRad R₀ R₁ R₂ u : ℝ) : ℂ) * (angleToLoop t).val), hmem⟩ : CappingDisk) =
          boundaryPoint (angleToLoop t) := fun _ => by
        apply Subtype.ext
        change ((2 * cutoffRad R₀ R₁ R₂ u : ℝ) : ℂ) * (angleToLoop t).val = (angleToLoop t).val
        rw [hrad_half]; norm_num
      rw [hw, E'.property]
      change γ' (turn.symm (angleToLoop t)) = γ' (AN.unitCircleToAngle.symm t)
      rw [turn_symm_angleToLoop]
    · rw [dif_neg hhalf]
      congr 1; apply Subtype.ext
      change 2 - 2 * cutoffRad R₀ R₁ R₂ u = cutoffτ R₀ R₁ R₂ u
      rw [hrad_val, hτ_val]
      field_simp [(by linarith only [h01] : R₁ - R₀ ≠ 0)]; ring
  · by_cases h2 : u ≤ R₂
    · have hrad_val : cutoffRad R₀ R₁ R₂ u = (R₂ - u) / (2 * (R₂ - R₁)) := by
        unfold cutoffRad
        rw [if_neg (by linarith only [h01, h1]), if_neg h1, if_pos h2]
      have hτ_val : cutoffτ R₀ R₁ R₂ u = 1 + (u - R₁) / (R₂ - R₁) := by
        unfold cutoffτ
        rw [if_neg (by linarith only [h01, h1]), if_neg h1, if_pos h2]
      have hrad_half : cutoffRad R₀ R₁ R₂ u ≤ 1 / 2 := by
        rw [hrad_val, div_le_div_iff₀ (by linarith only [h12]) (by norm_num)]; linarith only [h1]
      have hτ1 : 1 ≤ cutoffτ R₀ R₁ R₂ u := by
        rw [hτ_val]; have : 0 ≤ (u - R₁) / (R₂ - R₁) := div_nonneg (by linarith only [h1]) (by linarith only [h12])
        linarith only [this]
      have hτ2 : cutoffτ R₀ R₁ R₂ u ≤ 2 := cutoffτ_le_two h01 h12 u
      rw [dif_pos hrad_half, capBlend_of_mem_Icc_one_two R E' _ _ hτ1 hτ2]
      congr 1; apply Subtype.ext
      change ((2 * cutoffRad R₀ R₁ R₂ u : ℝ) : ℂ) * (angleToLoop t).val =
        ((2 - cutoffτ R₀ R₁ R₂ u : ℝ) : ℂ) * (angleToLoop t).val
      congr 1; congr 1
      rw [hrad_val, hτ_val]
      field_simp [(by linarith only [h12] : R₂ - R₁ ≠ 0)]; ring
    · have hrad_zero : cutoffRad R₀ R₁ R₂ u = 0 := by
        unfold cutoffRad
        rw [if_neg (by linarith only [h01, h1]), if_neg h1, if_neg h2]
      have hτ_two : cutoffτ R₀ R₁ R₂ u = 2 := cutoffτ_of_ge h01 h12 (not_le.mp h2).le
      rw [dif_pos (by rw [hrad_zero]; norm_num), capBlend_of_ge_two R E' _ _ hτ_two.ge]
      congr 1; apply Subtype.ext
      change ((2 * cutoffRad R₀ R₁ R₂ u : ℝ) : ℂ) * (angleToLoop t).val = 0
      rw [hrad_zero]; norm_num

/-! ### Cutoff-capped sphere map and two-step homotopy to `stdCappedSphere` -/

/-- Underlying function of `cutoffCappedSphere` on `AN.RiemannSphere`. -/
def cutoffCappedSphereFun {X : Type} [TopologicalSpace X] (R : DiagonalRetractData X)
    (U : AN.Cylinder → X) {γ₀' γ₁' : AN.FloerTime → X}
    (E₀' : Cap (fun z => γ₀' (turn.symm z)))
    (E₁' : Cap (fun z => γ₁' (turn.symm z)))
    (R₀ R₁ R₂ : ℝ) : AN.RiemannSphere → X
  | OnePoint.infty => E₁'.val ⟨0, by simp⟩
  | OnePoint.some z =>
    if z = 0 then E₀'.val ⟨0, by simp⟩
    else
      let s := Real.log ‖z‖
      let t : AN.AngleCircle := (Complex.arg z : AN.AngleCircle)
      if s ≤ 0 then capBlend R E₀' (U (t, s)) t (cutoffτ R₀ R₁ R₂ (-s))
      else capBlend R E₁' (U (t, s)) t (cutoffτ R₀ R₁ R₂ s)

theorem cutoffCappedSphereFun_infty {X : Type} [TopologicalSpace X] (R : DiagonalRetractData X)
    (U : AN.Cylinder → X) {γ₀' γ₁' : AN.FloerTime → X}
    (E₀' : Cap (fun z => γ₀' (turn.symm z)))
    (E₁' : Cap (fun z => γ₁' (turn.symm z)))
    (R₀ R₁ R₂ : ℝ) :
    cutoffCappedSphereFun R U E₀' E₁' R₀ R₁ R₂ OnePoint.infty = E₁'.val ⟨0, by simp⟩ := rfl

theorem cutoffCappedSphereFun_coe {X : Type} [TopologicalSpace X] (R : DiagonalRetractData X)
    (U : AN.Cylinder → X) {γ₀' γ₁' : AN.FloerTime → X}
    (E₀' : Cap (fun z => γ₀' (turn.symm z)))
    (E₁' : Cap (fun z => γ₁' (turn.symm z)))
    (R₀ R₁ R₂ : ℝ) (z : ℂ) :
    cutoffCappedSphereFun R U E₀' E₁' R₀ R₁ R₂ (OnePoint.some z) =
      if z = 0 then E₀'.val ⟨0, by simp⟩
      else
        let s := Real.log ‖z‖
        let t : AN.AngleCircle := (Complex.arg z : AN.AngleCircle)
        if s ≤ 0 then capBlend R E₀' (U (t, s)) t (cutoffτ R₀ R₁ R₂ (-s))
        else capBlend R E₁' (U (t, s)) t (cutoffτ R₀ R₁ R₂ s) := rfl

theorem cutoffCappedSphereFun_coord {X : Type} [TopologicalSpace X] (R : DiagonalRetractData X)
    (U : AN.Cylinder → X) {γ₀' γ₁' : AN.FloerTime → X}
    (E₀' : Cap (fun z => γ₀' (turn.symm z)))
    (E₁' : Cap (fun z => γ₁' (turn.symm z)))
    (R₀ R₁ R₂ : ℝ) (q : AN.Cylinder) :
    cutoffCappedSphereFun R U E₀' E₁' R₀ R₁ R₂ (OnePoint.some q.coord) =
      if q.2 ≤ 0 then capBlend R E₀' (U q) q.1 (cutoffτ R₀ R₁ R₂ (-q.2))
      else capBlend R E₁' (U q) q.1 (cutoffτ R₀ R₁ R₂ q.2) := by
  rw [cutoffCappedSphereFun_coe, if_neg (coord_ne_zero q)]
  dsimp only
  rw [log_norm_coord, arg_coord]

/-- Continuous map `z ∈ ℂ \ {0} ↦ (arg z : AN.AngleCircle)` (since `z / ‖z‖ ∈ S¹` is continuous). -/
theorem continuous_argAngle_on_nonzero :
    Continuous (fun z : {z : ℂ // z ≠ 0} => (Complex.arg z.1 : AN.AngleCircle)) := by
  have heq : (fun z : {z : ℂ // z ≠ 0} => (Complex.arg z.1 : AN.AngleCircle)) =
      fun z => angleToLoop.symm ⟨(‖z.1‖ : ℂ)⁻¹ * z.1, by
        rw [norm_mul, norm_inv, Complex.norm_real,
          Real.norm_of_nonneg (norm_nonneg _), inv_mul_cancel₀ (norm_ne_zero_iff.mpr z.2)]⟩ := by
    funext z
    apply angleToLoop.injective
    rw [Homeomorph.apply_symm_apply]
    apply Subtype.ext
    change (angleToLoop (Complex.arg z.1 : AN.AngleCircle)).val = (‖z.1‖ : ℂ)⁻¹ * z.1
    have hmul := angleToLoop_arg_mul z.1
    symm
    calc (‖z.1‖ : ℂ)⁻¹ * z.1
        = (‖z.1‖ : ℂ)⁻¹ * ((‖z.1‖ : ℂ) * (angleToLoop (Complex.arg z.1 : AN.AngleCircle)).val) := by
          rw [hmul]
      _ = (angleToLoop (Complex.arg z.1 : AN.AngleCircle)).val := by
          rw [← mul_assoc, inv_mul_cancel₀ (Complex.ofReal_ne_zero.mpr (norm_ne_zero_iff.mpr z.2)),
            one_mul]
  rw [heq]
  refine angleToLoop.symm.continuous.comp (Continuous.subtype_mk ?_ _)
  refine ((Complex.continuous_ofReal.comp (continuous_norm.comp continuous_subtype_val)).inv₀ ?_).mul
    continuous_subtype_val
  intro z; exact Complex.ofReal_ne_zero.mpr (norm_ne_zero_iff.mpr z.2)

/-- Step-1 homotopy `H₁ : I × AN.RiemannSphere → X` interpolating `ρ_a(s) = (1-a) rhoOfS(s) + a (s/R₀)`
from `cutoffCappedSphere` (`a = 0`) to the radial `interpCap` model (`a = 1`). -/
private def step1Fun {X : Type} [TopologicalSpace X] (R : DiagonalRetractData X)
    (U : AN.Cylinder → X) (γ₀ γ₁ γ₀' γ₁' : AN.FloerTime → X)
    (E₀' : Cap (fun z => γ₀' (turn.symm z)))
    (E₁' : Cap (fun z => γ₁' (turn.symm z)))
    (R₀ R₁ R₂ : ℝ) (p : unitInterval × AN.RiemannSphere) : X :=
  match p.2 with
  | OnePoint.infty => E₁'.val ⟨0, by simp⟩
  | OnePoint.some z =>
    if z = 0 then E₀'.val ⟨0, by simp⟩
    else
      let s := Real.log ‖z‖
      let t : AN.AngleCircle := (Complex.arg z : AN.AngleCircle)
      let ρ := (1 - (p.1 : ℝ)) * rhoOfS s + (p.1 : ℝ) * (s / R₀)
      let x := compactifiedCylinderAngle U
        (fun a => γ₀ (AN.unitCircleToAngle.symm a))
        (fun a => γ₁ (AN.unitCircleToAngle.symm a)) (t, ρ)
      if s ≤ 0 then capBlend R E₀' x t (cutoffτ R₀ R₁ R₂ (-s))
      else capBlend R E₁' x t (cutoffτ R₀ R₁ R₂ s)

private lemma step1Fun_coe {X : Type} [TopologicalSpace X] (R : DiagonalRetractData X)
    (U : AN.Cylinder → X) (γ₀ γ₁ γ₀' γ₁' : AN.FloerTime → X)
    (E₀' : Cap (fun z => γ₀' (turn.symm z)))
    (E₁' : Cap (fun z => γ₁' (turn.symm z)))
    (R₀ R₁ R₂ : ℝ) (a : unitInterval) (z : ℂ) :
    step1Fun R U γ₀ γ₁ γ₀' γ₁' E₀' E₁' R₀ R₁ R₂ (a, OnePoint.some z) =
      if z = 0 then E₀'.val ⟨0, by simp⟩
      else
        let s := Real.log ‖z‖
        let t : AN.AngleCircle := (Complex.arg z : AN.AngleCircle)
        let ρ := (1 - (a : ℝ)) * rhoOfS s + (a : ℝ) * (s / R₀)
        let x := compactifiedCylinderAngle U
          (fun a => γ₀ (AN.unitCircleToAngle.symm a))
          (fun a => γ₁ (AN.unitCircleToAngle.symm a)) (t, ρ)
        if s ≤ 0 then capBlend R E₀' x t (cutoffτ R₀ R₁ R₂ (-s))
        else capBlend R E₁' x t (cutoffτ R₀ R₁ R₂ s) := rfl

private lemma continuous_step1Fun {X : Type} [TopologicalSpace X] (R : DiagonalRetractData X)
    {U : AN.Cylinder → X} {γ₀ γ₁ γ₀' γ₁' : AN.FloerTime → X}
    (hU : Continuous U) (hγ₀ : Continuous γ₀) (hγ₁ : Continuous γ₁)
    (hγ₀' : Continuous γ₀') (hγ₁' : Continuous γ₁')
    (hneg : AN.TendstoLoopUniformly U (fun t => γ₀ (AN.unitCircleToAngle.symm t)) atBot)
    (hpos : AN.TendstoLoopUniformly U (fun t => γ₁ (AN.unitCircleToAngle.symm t)) atTop)
    (E₀' : Cap (fun z => γ₀' (turn.symm z)))
    (E₁' : Cap (fun z => γ₁' (turn.symm z)))
    {R₀ R₁ R₂ : ℝ} (h0 : 0 < R₀) (h01 : R₀ < R₁) (h12 : R₁ < R₂)
    (hdist_neg : ∀ t : AN.AngleCircle, ∀ s : ℝ, s ≤ -R₀ →
      dist (R.embed (U (t, s))) (R.embed (γ₀' (AN.unitCircleToAngle.symm t))) < R.eps)
    (hdist_pos : ∀ t : AN.AngleCircle, ∀ s : ℝ, R₀ ≤ s →
      dist (R.embed (U (t, s))) (R.embed (γ₁' (AN.unitCircleToAngle.symm t))) < R.eps)
    (hdist₀ : ∀ t : AN.FloerTime, dist (R.embed (γ₀ t)) (R.embed (γ₀' t)) < R.eps)
    (hdist₁ : ∀ t : AN.FloerTime, dist (R.embed (γ₁ t)) (R.embed (γ₁' t)) < R.eps) :
    Continuous (step1Fun R U γ₀ γ₁ γ₀' γ₁' E₀' E₁' R₀ R₁ R₂) := by
  let F := step1Fun R U γ₀ γ₁ γ₀' γ₁' E₀' E₁' R₀ R₁ R₂
  have hcomp := continuous_compactifiedCylinderAngle hU
    (hγ₀.comp continuous_unitCircleToAngle_symm)
    (hγ₁.comp continuous_unitCircleToAngle_symm) hneg hpos
  -- Cover `I × AN.RiemannSphere` by 3 closed sets:
  -- `Kbot := I × {x | x = some z ∧ ‖z‖ ≤ e^{-R₂}}`,
  -- `Kmid := I × {some z | e^{-R₂ - 1} ≤ ‖z‖ ≤ e^{R₂ + 1}}`,
  -- `Ktop := I × ({∞} ∪ {some z | ‖z‖ ≥ e^{R₂}})`!
  -- Actually even simpler: prove `ContinuousAt F (a, x)` at every `(a, x)`!
  rw [continuous_iff_continuousAt]
  rintro ⟨a₀, x₀⟩
  induction x₀ using OnePoint.rec with
  | infty =>
    -- Constant `E₁' 0` on open neighborhood `I × ({∞} ∪ {some z | ‖z‖ > e^{R₂}})`!
    let V : Set AN.RiemannSphere := (OnePoint.some '' Metric.closedBall (0 : ℂ) (Real.exp R₂))ᶜ
    have hV_open : IsOpen V :=
      ((isCompact_closedBall (0 : ℂ) (Real.exp R₂)).image OnePoint.continuous_coe).isClosed.isOpen_compl
    have hinf_mem : OnePoint.infty ∈ V := by
      rintro ⟨z, _, h⟩; exact OnePoint.coe_ne_infty z h
    have hconst : ∀ p ∈ (Set.univ : Set unitInterval) ×ˢ V, F p = E₁'.val ⟨0, by simp⟩ := by
      rintro ⟨a, x⟩ ⟨_, hx⟩
      induction x using OnePoint.rec with
      | infty => rfl
      | coe z =>
        have hzgt : Real.exp R₂ < ‖z‖ := by
          by_contra hle; push_neg at hle
          exact hx ⟨z, by simpa [Metric.mem_closedBall, dist_zero_right] using hle, rfl⟩
        have hzpos : 0 < ‖z‖ := lt_trans (Real.exp_pos R₂) hzgt
        have hs : R₂ < Real.log ‖z‖ := (Real.lt_log_iff_exp_lt hzpos).mpr hzgt
        have hs_pos : ¬ Real.log ‖z‖ ≤ 0 := by linarith only [h0, h01, h12, hs]
        change step1Fun R U γ₀ γ₁ γ₀' γ₁' E₀' E₁' R₀ R₁ R₂ (a, OnePoint.some z) = _
        rw [step1Fun_coe, if_neg (norm_pos_iff.mp hzpos)]
        dsimp only
        rw [if_neg hs_pos, capBlend_of_ge_two R E₁' _ _ (cutoffτ_of_ge h01 h12 hs.le).ge]
    exact continuousAt_const.congr (Filter.EventuallyEq.symm
      (Filter.eventually_of_mem ((isOpen_univ.prod hV_open).mem_nhds ⟨Set.mem_univ a₀, hinf_mem⟩) hconst))
  | coe z₀ =>
    by_cases hz₀ : ‖z₀‖ < Real.exp (-R₂)
    · -- Constant `E₀' 0` on open neighborhood `I × (OnePoint.some '' Metric.ball 0 (e^{-R₂}))`!
      let V : Set AN.RiemannSphere := OnePoint.some '' Metric.ball (0 : ℂ) (Real.exp (-R₂))
      have hV_open : IsOpen V := OnePoint.isOpenEmbedding_coe.isOpenMap _ Metric.isOpen_ball
      have hz_mem : OnePoint.some z₀ ∈ V := ⟨z₀, by simpa [Metric.mem_ball, dist_zero_right] using hz₀, rfl⟩
      have hconst : ∀ p ∈ (Set.univ : Set unitInterval) ×ˢ V, F p = E₀'.val ⟨0, by simp⟩ := by
        rintro ⟨a, _⟩ ⟨_, z, hz, rfl⟩
        rw [Metric.mem_ball, dist_zero_right] at hz
        change step1Fun R U γ₀ γ₁ γ₀' γ₁' E₀' E₁' R₀ R₁ R₂ (a, OnePoint.some z) = _
        rw [step1Fun_coe]
        by_cases hzeq : z = 0
        · rw [if_pos hzeq]
        · rw [if_neg hzeq]
          dsimp only
          have hs : Real.log ‖z‖ < -R₂ := (Real.log_lt_iff_lt_exp (norm_pos_iff.mpr hzeq)).mpr hz
          have hs_le : Real.log ‖z‖ ≤ 0 := by linarith only [h0, h01, h12, hs]
          rw [if_pos hs_le, capBlend_of_ge_two R E₀' _ _ (cutoffτ_of_ge h01 h12 (by linarith only [hs])).ge]
      exact continuousAt_const.congr (Filter.EventuallyEq.symm
        (Filter.eventually_of_mem ((isOpen_univ.prod hV_open).mem_nhds ⟨Set.mem_univ a₀, hz_mem⟩) hconst))
    · -- `z₀ ≠ 0`: work on the open punctured plane `U_nz := I × (OnePoint.some '' {z | z ≠ 0})`!
      push_neg at hz₀
      have hz₀_ne : z₀ ≠ 0 := norm_pos_iff.mp (lt_of_lt_of_le (Real.exp_pos (-R₂)) hz₀)
      let Z := unitInterval × {z : ℂ // z ≠ 0}
      let emb : Z → unitInterval × AN.RiemannSphere := fun p => (p.1, OnePoint.some p.2.1)
      have hemb_open : Topology.IsOpenEmbedding emb :=
        Topology.IsOpenEmbedding.id.prodMap (OnePoint.isOpenEmbedding_coe.comp
          (isOpen_ne.isOpenEmbedding_subtypeVal))
      suffices hZ : Continuous (F ∘ emb) by
        have hcont_at : ContinuousAt (F ∘ emb) (a₀, ⟨z₀, hz₀_ne⟩) := hZ.continuousAt
        exact hemb_open.continuousAt_iff.mp hcont_at
      -- Prove `F ∘ emb` is continuous on `Z = {s ≤ 0} ∪ {0 ≤ s}`!
      let gs : Z → ℝ := fun p => Real.log ‖p.2.1‖
      let gt : Z → AN.AngleCircle := fun p => (Complex.arg p.2.1 : AN.AngleCircle)
      let gρ : Z → ℝ := fun p => (1 - (p.1 : ℝ)) * rhoOfS (gs p) + (p.1 : ℝ) * (gs p / R₀)
      let gx : Z → X := fun p => compactifiedCylinderAngle U
        (fun a => γ₀ (AN.unitCircleToAngle.symm a))
        (fun a => γ₁ (AN.unitCircleToAngle.symm a)) (gt p, gρ p)
      have hgs : Continuous gs :=
        Real.continuousOn_log.comp_continuous (continuous_norm.comp (continuous_subtype_val.comp continuous_snd))
          (fun p => norm_ne_zero_iff.mpr p.2.2)
      have hgt : Continuous gt := continuous_argAngle_on_nonzero.comp continuous_snd
      have hgρ : Continuous gρ :=
        ((continuous_const.sub (continuous_subtype_val.comp continuous_fst)).mul (continuous_rhoOfS.comp hgs)).add
          ((continuous_subtype_val.comp continuous_fst).mul (hgs.div_const R₀))
      have hgx : Continuous gx := hcomp.comp (hgt.prod_mk hgρ)
      -- Split `Z` into three closed sets: `A := {p | gs p ≤ -R₀}`, `B := {p | -R₀ ≤ gs p ∧ gs p ≤ R₀}`, `C := {p | R₀ ≤ gs p}`!
      let A : Set Z := {p | gs p ≤ -R₀}
      let B : Set Z := {p | -R₀ ≤ gs p ∧ gs p ≤ R₀}
      let C : Set Z := {p | R₀ ≤ gs p}
      have hA : IsClosed A := isClosed_le hgs continuous_const
      have hB : IsClosed B := (isClosed_le continuous_const hgs).inter (isClosed_le hgs continuous_const)
      have hC : IsClosed C := isClosed_le continuous_const hgs
      have hcov : A ∪ (B ∪ C) = Set.univ := by
        ext p; simp only [Set.mem_union, Set.mem_univ, iff_true, A, B, C, Set.mem_setOf_eq]
        by_cases h1 : gs p ≤ -R₀
        · exact Or.inl h1
        · by_cases h2 : gs p ≤ R₀
          · exact Or.inr (Or.inl ⟨(not_le.mp h1).le, h2⟩)
          · exact Or.inr (Or.inr (not_le.mp h2).le)
      have hcA : ContinuousOn (F ∘ emb) A := by
        rw [continuousOn_iff_continuous_restrict]
        have heq : A.restrict (F ∘ emb) =
            fun p : A => capBlend R E₀' (gx p.1) (gt p.1) (cutoffτ R₀ R₁ R₂ (-gs p.1)) := by
          funext p
          change step1Fun R U γ₀ γ₁ γ₀' γ₁' E₀' E₁' R₀ R₁ R₂ (p.1.1, OnePoint.some p.1.2.1) = _
          rw [step1Fun_coe, if_neg p.1.2.2]
          dsimp only
          have hs_le : gs p.1 ≤ 0 := by have hp2 : gs p.1 ≤ -R₀ := p.2; linarith only [h0, hp2]
          rw [if_pos hs_le]
        rw [heq]
        refine continuous_capBlend R hγ₀' E₀' (hgx.comp continuous_subtype_val)
          (hgt.comp continuous_subtype_val)
          (((continuous_cutoffτ h01 h12).comp hgs.neg).comp continuous_subtype_val) ?_
        intro p _ _
        have hs_le : gs p.1 ≤ -R₀ := p.2
        have hrho_b := rhoOfS_bounds (gs p.1)
        have hdiv_le : gs p.1 / R₀ ≤ -1 := (div_le_iff₀ h0).mpr (by linarith only [hs_le])
        have hρ_le : gρ p.1 ≤ rhoOfS (gs p.1) := by
          dsimp only [gρ]
          have : (p.1.1 : ℝ) * (gs p.1 / R₀) ≤ (p.1.1 : ℝ) * rhoOfS (gs p.1) :=
            mul_le_mul_of_nonneg_left (by linarith only [hdiv_le, hrho_b.1]) p.1.1.2.1
          linarith only [this]
        have hρ_lt1 : gρ p.1 < 1 := lt_of_le_of_lt hρ_le hrho_b.2
        dsimp only [gx]; unfold compactifiedCylinderAngle
        by_cases hρm1 : gρ p.1 ≤ -1
        · rw [if_pos hρm1]; exact hdist₀ _
        · rw [if_neg hρm1, if_neg (not_le.mpr hρ_lt1)]
          have hs'_le : gρ p.1 / (1 - (gρ p.1) ^ 2) ≤ gs p.1 := by
            rw [← rhoOfS_div (gs p.1)]
            exact rho_div_strictMono (not_le.mp hρm1) hrho_b.2 hρ_le
          exact hdist_neg (gt p.1) _ (le_trans hs'_le hs_le)
      have hcB : ContinuousOn (F ∘ emb) B := by
        refine hgx.continuousOn.congr fun p hp => ?_
        change step1Fun R U γ₀ γ₁ γ₀' γ₁' E₀' E₁' R₀ R₁ R₂ (p.1, OnePoint.some p.2.1) = gx p
        rw [step1Fun_coe, if_neg p.2.2]
        dsimp only
        by_cases hs : gs p ≤ 0
        · rw [if_pos hs, cutoffτ_of_le (by linarith only [hp.1]), capBlend_of_le_zero _ _ _ _ le_rfl]
        · rw [if_neg hs, cutoffτ_of_le hp.2, capBlend_of_le_zero _ _ _ _ le_rfl]
      have hcC : ContinuousOn (F ∘ emb) C := by
        rw [continuousOn_iff_continuous_restrict]
        have heq : C.restrict (F ∘ emb) =
            fun p : C => capBlend R E₁' (gx p.1) (gt p.1) (cutoffτ R₀ R₁ R₂ (gs p.1)) := by
          funext p
          change step1Fun R U γ₀ γ₁ γ₀' γ₁' E₀' E₁' R₀ R₁ R₂ (p.1.1, OnePoint.some p.1.2.1) = _
          rw [step1Fun_coe, if_neg p.1.2.2]
          dsimp only
          have hs_gt : ¬ gs p.1 ≤ 0 := by have hp2 : R₀ ≤ gs p.1 := p.2; linarith only [h0, hp2]
          rw [if_neg hs_gt]
        rw [heq]
        refine continuous_capBlend R hγ₁' E₁' (hgx.comp continuous_subtype_val)
          (hgt.comp continuous_subtype_val)
          (((continuous_cutoffτ h01 h12).comp hgs).comp continuous_subtype_val) ?_
        intro p _ _
        have hs_ge : R₀ ≤ gs p.1 := p.2
        have hrho_b := rhoOfS_bounds (gs p.1)
        have hdiv_ge : 1 ≤ gs p.1 / R₀ := (le_div_iff₀ h0).mpr (by linarith only [hs_ge])
        have hρ_ge : rhoOfS (gs p.1) ≤ gρ p.1 := by
          dsimp only [gρ]
          have : (p.1.1 : ℝ) * rhoOfS (gs p.1) ≤ (p.1.1 : ℝ) * (gs p.1 / R₀) :=
            mul_le_mul_of_nonneg_left (by linarith only [hdiv_ge, hrho_b.2]) p.1.1.2.1
          linarith only [this]
        have hρ_gt : -1 < gρ p.1 := lt_of_lt_of_le hrho_b.1 hρ_ge
        dsimp only [gx]; unfold compactifiedCylinderAngle
        by_cases hρ1 : 1 ≤ gρ p.1
        · rw [if_neg (not_le.mpr hρ_gt), if_pos hρ1]; exact hdist₁ _
        · rw [if_neg (not_le.mpr hρ_gt), if_neg hρ1]
          have hs'_ge : gs p.1 ≤ gρ p.1 / (1 - (gρ p.1) ^ 2) := by
            rw [← rhoOfS_div (gs p.1)]
            exact rho_div_strictMono hrho_b.1 (not_le.mp hρ1) hρ_ge
          exact hdist_pos (gt p.1) _ (le_trans hs_ge hs'_ge)
      have hcBC : ContinuousOn (F ∘ emb) (B ∪ C) := by
        rw [continuousOn_iff_continuous_restrict]
        refine continuous_of_isClosed_union (hB.preimage continuous_subtype_val)
          (hC.preimage continuous_subtype_val) ?_ ?_ ?_
        · ext ⟨p, hp⟩; simpa using hp
        · exact hcB.comp continuous_subtype_val.continuousOn fun x hx => hx
        · exact hcC.comp continuous_subtype_val.continuousOn fun x hx => hx
      exact continuous_of_isClosed_union hA (hB.union hC) hcov hcA hcBC

/-- Continuous `cutoffCappedSphere` map `C(AN.RiemannSphere, X)`. -/
def cutoffCappedSphere {X : Type} [TopologicalSpace X] (R : DiagonalRetractData X)
    {U : AN.Cylinder → X} {γ₀ γ₁ γ₀' γ₁' : AN.FloerTime → X}
    (hU : Continuous U) (hγ₀ : Continuous γ₀) (hγ₁ : Continuous γ₁)
    (hγ₀' : Continuous γ₀') (hγ₁' : Continuous γ₁')
    (hneg : AN.TendstoLoopUniformly U (fun t => γ₀ (AN.unitCircleToAngle.symm t)) atBot)
    (hpos : AN.TendstoLoopUniformly U (fun t => γ₁ (AN.unitCircleToAngle.symm t)) atTop)
    (E₀' : Cap (fun z => γ₀' (turn.symm z)))
    (E₁' : Cap (fun z => γ₁' (turn.symm z)))
    {R₀ R₁ R₂ : ℝ} (h0 : 0 < R₀) (h01 : R₀ < R₁) (h12 : R₁ < R₂)
    (hdist_neg : ∀ t : AN.AngleCircle, ∀ s : ℝ, s ≤ -R₀ →
      dist (R.embed (U (t, s))) (R.embed (γ₀' (AN.unitCircleToAngle.symm t))) < R.eps)
    (hdist_pos : ∀ t : AN.AngleCircle, ∀ s : ℝ, R₀ ≤ s →
      dist (R.embed (U (t, s))) (R.embed (γ₁' (AN.unitCircleToAngle.symm t))) < R.eps)
    (hdist₀ : ∀ t : AN.FloerTime, dist (R.embed (γ₀ t)) (R.embed (γ₀' t)) < R.eps)
    (hdist₁ : ∀ t : AN.FloerTime, dist (R.embed (γ₁ t)) (R.embed (γ₁' t)) < R.eps) :
    C(AN.RiemannSphere, X) where
  toFun := cutoffCappedSphereFun R U E₀' E₁' R₀ R₁ R₂
  continuous_toFun := by
    have hcont1 := continuous_step1Fun R hU hγ₀ hγ₁ hγ₀' hγ₁' hneg hpos E₀' E₁'
      h0 h01 h12 hdist_neg hdist_pos hdist₀ hdist₁
    have heq : cutoffCappedSphereFun R U E₀' E₁' R₀ R₁ R₂ =
        fun x => step1Fun R U γ₀ γ₁ γ₀' γ₁' E₀' E₁' R₀ R₁ R₂ (0, x) := by
      funext x
      induction x using OnePoint.rec with
      | infty => rfl
      | coe z =>
        rw [cutoffCappedSphereFun_coe, step1Fun_coe]
        by_cases hz : z = 0
        · rw [if_pos hz, if_pos hz]
        · rw [if_neg hz, if_neg hz]
          dsimp only
          simp only [Set.Icc.coe_zero, sub_zero, one_mul, zero_mul, add_zero,
            compactifiedCylinderAngle_rhoOfS]
    rw [heq]
    exact hcont1.comp (continuous_const.prod_mk continuous_id)

/-! ### Step-2 radial homotopy from `step1Fun (1, ·)` to `stdCappedSphere` with `interpCap` -/

private def rad2 (R₀ R₁ R₂ : ℝ) (a : unitInterval) (u : ℝ) : ℝ :=
  let Ra := (1 - (a : ℝ)) * R₀ + (a : ℝ) * 1
  (1 - (a : ℝ)) * cutoffRad R₀ R₁ R₂ (u / Ra * R₀) + (a : ℝ) * Real.exp (1 - u / Ra)

private lemma Ra_pos {R₀ : ℝ} (h0 : 0 < R₀) (a : unitInterval) :
    0 < (1 - (a : ℝ)) * R₀ + (a : ℝ) * 1 := by
  by_cases ha0 : (a : ℝ) = 0
  · rw [ha0]; linarith only [h0]
  · have hap : 0 < (a : ℝ) := lt_of_le_of_ne a.2.1 (Ne.symm ha0)
    nlinarith only [h0, hap, a.2.2]

private lemma rad2_mem_Icc {R₀ R₁ R₂ : ℝ} (h0 : 0 < R₀) (h01 : R₀ < R₁) (h12 : R₁ < R₂)
    (a : unitInterval) {u : ℝ} (hu : (1 - (a : ℝ)) * R₀ + (a : ℝ) * 1 ≤ u) :
    0 ≤ rad2 R₀ R₁ R₂ a u ∧ rad2 R₀ R₁ R₂ a u ≤ 1 := by
  dsimp only [rad2]
  have hRa := Ra_pos h0 a
  have hge1 : 1 ≤ u / ((1 - (a : ℝ)) * R₀ + (a : ℝ) * 1) := (le_div_iff₀ hRa).mpr (by linarith only [hu])
  have hc := cutoffRad_mem_Icc h01 h12 (u / ((1 - (a : ℝ)) * R₀ + (a : ℝ) * 1) * R₀)
  have hexp0 : 0 ≤ Real.exp (1 - u / ((1 - (a : ℝ)) * R₀ + (a : ℝ) * 1)) := (Real.exp_pos _).le
  have hexp1 : Real.exp (1 - u / ((1 - (a : ℝ)) * R₀ + (a : ℝ) * 1)) ≤ 1 := by
    have hle0 : 1 - u / ((1 - (a : ℝ)) * R₀ + (a : ℝ) * 1) ≤ 0 := by linarith only [hge1]
    calc Real.exp (1 - u / ((1 - (a : ℝ)) * R₀ + (a : ℝ) * 1))
        ≤ Real.exp 0 := Real.exp_le_exp.mpr hle0
      _ = 1 := Real.exp_zero
  have ha0 : 0 ≤ (a : ℝ) := a.2.1
  have ha1 : (a : ℝ) ≤ 1 := a.2.2
  constructor
  · nlinarith only [ha0, ha1, hc.1, hexp0]
  · nlinarith only [ha0, ha1, hc.2, hexp1]

private def step2Fun {X : Type} [TopologicalSpace X]
    (U : AN.Cylinder → X) (γ₀ γ₁ : AN.FloerTime → X)
    (I₀ : Cap (fun z => γ₀ (turn.symm z)))
    (I₁ : Cap (fun z => γ₁ (turn.symm z)))
    (R₀ R₁ R₂ : ℝ) (h0 : 0 < R₀) (h01 : R₀ < R₁) (h12 : R₁ < R₂)
    (p : unitInterval × AN.RiemannSphere) : X :=
  match p.2 with
  | OnePoint.infty => I₁.val ⟨0, by simp⟩
  | OnePoint.some z =>
    if z = 0 then I₀.val ⟨0, by simp⟩
    else
      let Ra := (1 - (p.1 : ℝ)) * R₀ + (p.1 : ℝ) * 1
      let s := Real.log ‖z‖
      let t : AN.AngleCircle := (Complex.arg z : AN.AngleCircle)
      if hneg : s ≤ -Ra then
        let r := rad2 R₀ R₁ R₂ p.1 (-s)
        have hm := rad2_mem_Icc h0 h01 h12 p.1 (by dsimp only [Ra] at hneg; linarith only [hneg])
        I₀.val ⟨((r : ℂ) * (angleToLoop t).val), coe_mul_angleToLoop_mem hm.1 hm.2 t⟩
      else if hpos : Ra ≤ s then
        let r := rad2 R₀ R₁ R₂ p.1 s
        have hm := rad2_mem_Icc h0 h01 h12 p.1 hpos
        I₁.val ⟨((r : ℂ) * (angleToLoop t).val), coe_mul_angleToLoop_mem hm.1 hm.2 t⟩
      else
        compactifiedCylinderAngle U
          (fun a => γ₀ (AN.unitCircleToAngle.symm a))
          (fun a => γ₁ (AN.unitCircleToAngle.symm a)) (t, s / Ra)

private lemma step2Fun_coe {X : Type} [TopologicalSpace X]
    (U : AN.Cylinder → X) (γ₀ γ₁ : AN.FloerTime → X)
    (I₀ : Cap (fun z => γ₀ (turn.symm z)))
    (I₁ : Cap (fun z => γ₁ (turn.symm z)))
    (R₀ R₁ R₂ : ℝ) (h0 : 0 < R₀) (h01 : R₀ < R₁) (h12 : R₁ < R₂)
    (a : unitInterval) (z : ℂ) :
    step2Fun U γ₀ γ₁ I₀ I₁ R₀ R₁ R₂ h0 h01 h12 (a, OnePoint.some z) =
      if z = 0 then I₀.val ⟨0, by simp⟩
      else
        let Ra := (1 - (a : ℝ)) * R₀ + (a : ℝ) * 1
        let s := Real.log ‖z‖
        let t : AN.AngleCircle := (Complex.arg z : AN.AngleCircle)
        if hneg : s ≤ -Ra then
          let r := rad2 R₀ R₁ R₂ a (-s)
          have hm := rad2_mem_Icc h0 h01 h12 a (by dsimp only [Ra] at hneg; linarith only [hneg])
          I₀.val ⟨((r : ℂ) * (angleToLoop t).val), coe_mul_angleToLoop_mem hm.1 hm.2 t⟩
        else if hpos : Ra ≤ s then
          let r := rad2 R₀ R₁ R₂ a s
          have hm := rad2_mem_Icc h0 h01 h12 a hpos
          I₁.val ⟨((r : ℂ) * (angleToLoop t).val), coe_mul_angleToLoop_mem hm.1 hm.2 t⟩
        else
          compactifiedCylinderAngle U
            (fun a => γ₀ (AN.unitCircleToAngle.symm a))
            (fun a => γ₁ (AN.unitCircleToAngle.symm a)) (t, s / Ra) := rfl

private lemma continuous_step2Fun {X : Type} [TopologicalSpace X]
    {U : AN.Cylinder → X} {γ₀ γ₁ : AN.FloerTime → X}
    (hU : Continuous U) (hγ₀ : Continuous γ₀) (hγ₁ : Continuous γ₁)
    (hneg : AN.TendstoLoopUniformly U (fun t => γ₀ (AN.unitCircleToAngle.symm t)) atBot)
    (hpos : AN.TendstoLoopUniformly U (fun t => γ₁ (AN.unitCircleToAngle.symm t)) atTop)
    (I₀ : Cap (fun z => γ₀ (turn.symm z)))
    (I₁ : Cap (fun z => γ₁ (turn.symm z)))
    {R₀ R₁ R₂ : ℝ} (h0 : 0 < R₀) (h01 : R₀ < R₁) (h12 : R₁ < R₂) :
    Continuous (step2Fun U γ₀ γ₁ I₀ I₁ R₀ R₁ R₂ h0 h01 h12) := by
  let F := step2Fun U γ₀ γ₁ I₀ I₁ R₀ R₁ R₂ h0 h01 h12
  have hcomp := continuous_compactifiedCylinderAngle hU
    (hγ₀.comp continuous_unitCircleToAngle_symm)
    (hγ₁.comp continuous_unitCircleToAngle_symm) hneg hpos
  let Rmax : ℝ := max R₀ 1
  have hRmax_pos : 0 < Rmax := lt_max_of_lt_right zero_lt_one
  have hRa_le : ∀ a : unitInterval, (1 - (a : ℝ)) * R₀ + (a : ℝ) * 1 ≤ Rmax := fun a => by
    have h1 : R₀ ≤ Rmax := le_max_left R₀ 1
    have h2 : (1 : ℝ) ≤ Rmax := le_max_right R₀ 1
    nlinarith only [a.2.1, a.2.2, h1, h2]
  -- Helper: `rad2 a u → 0` uniformly in `a` as `u → +∞`!
  have hrad_small : ∀ δ : ℝ, 0 < δ → ∃ M : ℝ, Rmax < M ∧
      ∀ (a : unitInterval) (u : ℝ), M ≤ u → rad2 R₀ R₁ R₂ a u < δ := by
    intro δ hδ
    let M : ℝ := max (Rmax + 1) (max (Rmax * (R₂ / R₀ + 1)) (Rmax * (1 - Real.log δ + 1)))
    refine ⟨M, lt_of_lt_of_le (by linarith only [hRmax_pos]) (le_max_left _ _), fun a u hu => ?_⟩
    have hRa := Ra_pos h0 a
    have hRaM := hRa_le a
    have hu1 : Rmax * (R₂ / R₀ + 1) ≤ u := le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hu
    have hu2 : Rmax * (1 - Real.log δ + 1) ≤ u := le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) hu
    have hdiv1 : R₂ / R₀ + 1 ≤ u / ((1 - (a : ℝ)) * R₀ + (a : ℝ) * 1) := by
      rw [le_div_iff₀ hRa]
      have hR2_pos : 0 < R₂ := by linarith only [h0, h01, h12]
      have hpos1 : 0 ≤ R₂ / R₀ + 1 := by positivity
      have hmul := mul_le_mul_of_nonneg_left hRaM hpos1
      rw [mul_comm] at hu1
      exact le_trans hmul hu1
    have hcut : cutoffRad R₀ R₁ R₂ (u / ((1 - (a : ℝ)) * R₀ + (a : ℝ) * 1) * R₀) = 0 := by
      have hgt : R₂ < u / ((1 - (a : ℝ)) * R₀ + (a : ℝ) * 1) * R₀ := by
        have hmul := mul_le_mul_of_nonneg_right hdiv1 h0.le
        have hsimp : (R₂ / R₀ + 1) * R₀ = R₂ + R₀ := by field_simp [h0.ne']
        linarith only [hmul, hsimp, h0]
      unfold cutoffRad
      rw [if_neg (by linarith only [h01, h12, hgt]), if_neg (by linarith only [h12, hgt]),
        if_neg (not_le.mpr hgt)]
    have hexp_lt : Real.exp (1 - u / ((1 - (a : ℝ)) * R₀ + (a : ℝ) * 1)) < δ := by
      rw [← Real.exp_log hδ, Real.exp_lt_exp]
      have hdiv2 : 1 - Real.log δ + 1 ≤ u / ((1 - (a : ℝ)) * R₀ + (a : ℝ) * 1) := by
        rw [le_div_iff₀ hRa]
        by_cases hsign : 0 ≤ 1 - Real.log δ + 1
        · have hmul := mul_le_mul_of_nonneg_left hRaM hsign
          rw [mul_comm] at hu2
          exact le_trans hmul hu2
        · have hu_pos : 0 < u := lt_of_lt_of_le (by linarith only [hRmax_pos])
            (le_trans (le_max_left _ _) hu)
          nlinarith only [hRa, hsign, hu_pos]
      linarith only [hdiv2]
    dsimp only [rad2]
    rw [hcut, mul_zero, zero_add]
    exact lt_of_le_of_lt (mul_le_of_le_one_left (Real.exp_pos _).le a.2.2) hexp_lt
  rw [continuous_iff_continuousAt]
  rintro ⟨a₀, x₀⟩
  induction x₀ using OnePoint.rec with
  | infty =>
    change Tendsto F (𝓝 (a₀, OnePoint.infty)) (𝓝 (I₁.val ⟨0, by simp⟩))
    intro W hW
    have hcontI₁ := I₁.val.continuous.continuousAt (x := (⟨0, by simp⟩ : CappingDisk))
    have hpre : I₁.val ⁻¹' W ∈ 𝓝 (⟨0, by simp⟩ : CappingDisk) := hcontI₁.preimage_mem_nhds hW
    obtain ⟨δ, hδpos, hδ⟩ := Metric.mem_nhds_iff.mp hpre
    obtain ⟨M, hMgt, hM⟩ := hrad_small δ hδpos
    let V : Set AN.RiemannSphere := (OnePoint.some '' Metric.closedBall (0 : ℂ) (Real.exp M))ᶜ
    have hV_open : IsOpen V :=
      ((isCompact_closedBall (0 : ℂ) (Real.exp M)).image OnePoint.continuous_coe).isClosed.isOpen_compl
    have hinf_mem : OnePoint.infty ∈ V := by
      rintro ⟨z, _, h⟩; exact OnePoint.coe_ne_infty z h
    rw [Filter.mem_map]
    filter_upwards [(isOpen_univ.prod hV_open).mem_nhds ⟨Set.mem_univ a₀, hinf_mem⟩] with p hp
    rcases p with ⟨a, x⟩
    induction x using OnePoint.rec with
    | infty =>
      change I₁.val ⟨0, by simp⟩ ∈ W
      exact hδ (Metric.mem_ball_self hδpos)
    | coe z =>
      have hzgt : Real.exp M < ‖z‖ := by
        by_contra hle; push_neg at hle
        exact hp.2 ⟨z, by simpa [Metric.mem_closedBall, dist_zero_right] using hle, rfl⟩
      have hzpos : 0 < ‖z‖ := lt_trans (Real.exp_pos M) hzgt
      have hs : M < Real.log ‖z‖ := (Real.lt_log_iff_exp_lt hzpos).mpr hzgt
      have hRa := Ra_pos h0 a
      have hRaM := hRa_le a
      have hnot_neg : ¬ Real.log ‖z‖ ≤ -((1 - (a : ℝ)) * R₀ + (a : ℝ) * 1) := by
        linarith only [hs, hMgt, hRa, hRmax_pos]
      have hge_Ra : (1 - (a : ℝ)) * R₀ + (a : ℝ) * 1 ≤ Real.log ‖z‖ := by
        linarith only [hs, hMgt, hRaM]
      change step2Fun U γ₀ γ₁ I₀ I₁ R₀ R₁ R₂ h0 h01 h12 (a, OnePoint.some z) ∈ W
      rw [step2Fun_coe, if_neg (norm_pos_iff.mp hzpos), dif_neg hnot_neg, dif_pos hge_Ra]
      apply hδ
      rw [Metric.mem_ball, Subtype.dist_eq, dist_zero_right]
      change ‖((rad2 R₀ R₁ R₂ a (Real.log ‖z‖) : ℝ) : ℂ) *
        (angleToLoop (Complex.arg z : AN.AngleCircle)).val‖ < δ
      have hm := rad2_mem_Icc h0 h01 h12 a hge_Ra
      rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hm.1, norm_angleToLoop_eq_one, mul_one]
      exact hM a (Real.log ‖z‖) hs.le
  | coe z₀ =>
    by_cases hz₀ : z₀ = 0
    · subst hz₀
      have hval : F (a₀, OnePoint.some 0) = I₀.val ⟨0, by simp⟩ := by
        change step2Fun U γ₀ γ₁ I₀ I₁ R₀ R₁ R₂ h0 h01 h12 (a₀, OnePoint.some 0) = _
        rw [step2Fun_coe, if_pos rfl]
      change Tendsto F (𝓝 (a₀, OnePoint.some 0)) (𝓝 (F (a₀, OnePoint.some 0)))
      rw [hval]
      intro W hW
      have hcontI₀ := I₀.val.continuous.continuousAt (x := (⟨0, by simp⟩ : CappingDisk))
      have hpre : I₀.val ⁻¹' W ∈ 𝓝 (⟨0, by simp⟩ : CappingDisk) := hcontI₀.preimage_mem_nhds hW
      obtain ⟨δ, hδpos, hδ⟩ := Metric.mem_nhds_iff.mp hpre
      obtain ⟨M, hMgt, hM⟩ := hrad_small δ hδpos
      let V : Set AN.RiemannSphere := OnePoint.some '' Metric.ball (0 : ℂ) (Real.exp (-M))
      have hV_open : IsOpen V := OnePoint.isOpenEmbedding_coe.isOpenMap _ Metric.isOpen_ball
      have h0_mem : OnePoint.some (0 : ℂ) ∈ V :=
        ⟨0, by simpa [Metric.mem_ball, dist_zero_right] using Real.exp_pos (-M), rfl⟩
      rw [Filter.mem_map]
      filter_upwards [(isOpen_univ.prod hV_open).mem_nhds ⟨Set.mem_univ a₀, h0_mem⟩] with p hp
      rcases p with ⟨a, x⟩
      rcases hp.2 with ⟨z, hz, rfl⟩
      rw [Metric.mem_ball, dist_zero_right] at hz
      change step2Fun U γ₀ γ₁ I₀ I₁ R₀ R₁ R₂ h0 h01 h12 (a, OnePoint.some z) ∈ W
      rw [step2Fun_coe]
      by_cases hzeq : z = 0
      · rw [if_pos hzeq]; exact hδ (Metric.mem_ball_self hδpos)
      · rw [if_neg hzeq]
        have hs : Real.log ‖z‖ < -M := (Real.log_lt_iff_lt_exp (norm_pos_iff.mpr hzeq)).mpr hz
        have hRaM := hRa_le a
        have hle_neg : Real.log ‖z‖ ≤ -((1 - (a : ℝ)) * R₀ + (a : ℝ) * 1) := by
          linarith only [hs, hMgt, hRaM]
        rw [dif_pos hle_neg]
        apply hδ
        rw [Metric.mem_ball, Subtype.dist_eq, dist_zero_right]
        change ‖((rad2 R₀ R₁ R₂ a (-Real.log ‖z‖) : ℝ) : ℂ) *
          (angleToLoop (Complex.arg z : AN.AngleCircle)).val‖ < δ
        have hm := rad2_mem_Icc h0 h01 h12 a (u := -Real.log ‖z‖) (by linarith only [hle_neg])
        rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hm.1, norm_angleToLoop_eq_one, mul_one]
        exact hM a (-Real.log ‖z‖) (by linarith only [hs])
    · -- `z₀ ≠ 0`: work on `Z = I × {z : ℂ // z ≠ 0}` split into 3 closed sets `s ≤ -Ra`, `-Ra ≤ s ≤ Ra`, `Ra ≤ s`!
      let Z := unitInterval × {z : ℂ // z ≠ 0}
      let emb : Z → unitInterval × AN.RiemannSphere := fun p => (p.1, OnePoint.some p.2.1)
      have hemb_open : Topology.IsOpenEmbedding emb :=
        Topology.IsOpenEmbedding.id.prodMap (OnePoint.isOpenEmbedding_coe.comp
          (isOpen_ne.isOpenEmbedding_subtypeVal))
      suffices hZ : Continuous (F ∘ emb) by
        have hcont_at : ContinuousAt (F ∘ emb) (a₀, ⟨z₀, hz₀⟩) := hZ.continuousAt
        exact hemb_open.continuousAt_iff.mp hcont_at
      let gRa : Z → ℝ := fun p => (1 - (p.1 : ℝ)) * R₀ + (p.1 : ℝ) * 1
      let gs : Z → ℝ := fun p => Real.log ‖p.2.1‖
      let gt : Z → AN.AngleCircle := fun p => (Complex.arg p.2.1 : AN.AngleCircle)
      have hgRa : Continuous gRa :=
        ((continuous_const.sub (continuous_subtype_val.comp continuous_fst)).mul continuous_const).add
          ((continuous_subtype_val.comp continuous_fst).mul continuous_const)
      have hgs : Continuous gs :=
        Real.continuousOn_log.comp_continuous (continuous_norm.comp (continuous_subtype_val.comp continuous_snd))
          (fun p => norm_ne_zero_iff.mpr p.2.2)
      have hgt : Continuous gt := continuous_argAngle_on_nonzero.comp continuous_snd
      have hgRa_ne : ∀ p : Z, gRa p ≠ 0 := fun p => (Ra_pos h0 p.1).ne'
      have hrad_cont : ∀ (u : Z → ℝ), Continuous u → Continuous (fun p : Z => rad2 R₀ R₁ R₂ p.1 (u p)) :=
        fun u hu => by
          unfold rad2
          exact ((continuous_const.sub (continuous_subtype_val.comp continuous_fst)).mul
            ((continuous_cutoffRad h01 h12).comp ((hu.div hgRa hgRa_ne).mul continuous_const))).add
            ((continuous_subtype_val.comp continuous_fst).mul
              (Real.continuous_exp.comp (continuous_const.sub (hu.div hgRa hgRa_ne))))
      let A : Set Z := {p | gs p ≤ -gRa p}
      let B : Set Z := {p | -gRa p ≤ gs p ∧ gs p ≤ gRa p}
      let C : Set Z := {p | gRa p ≤ gs p}
      have hA : IsClosed A := isClosed_le hgs hgRa.neg
      have hB : IsClosed B := (isClosed_le hgRa.neg hgs).inter (isClosed_le hgs hgRa)
      have hC : IsClosed C := isClosed_le hgRa hgs
      have hcov : A ∪ (B ∪ C) = Set.univ := by
        ext p; simp only [Set.mem_union, Set.mem_univ, iff_true, A, B, C, Set.mem_setOf_eq]
        by_cases h1 : gs p ≤ -gRa p
        · exact Or.inl h1
        · by_cases h2 : gs p ≤ gRa p
          · exact Or.inr (Or.inl ⟨(not_le.mp h1).le, h2⟩)
          · exact Or.inr (Or.inr (not_le.mp h2).le)
      have hcA : ContinuousOn (F ∘ emb) A := by
        rw [continuousOn_iff_continuous_restrict]
        have hmemA : ∀ p : A, (1 - (p.1.1 : ℝ)) * R₀ + (p.1.1 : ℝ) * 1 ≤ -gs p.1 := fun p => by
          have hp2 : gs p.1 ≤ -gRa p.1 := p.2
          dsimp only [gRa] at hp2; linarith only [hp2]
        have heq : A.restrict (F ∘ emb) = fun p : A =>
            I₀.val ⟨((rad2 R₀ R₁ R₂ p.1.1 (-gs p.1) : ℝ) : ℂ) * (angleToLoop (gt p.1)).val,
              coe_mul_angleToLoop_mem (rad2_mem_Icc h0 h01 h12 p.1.1 (hmemA p)).1
                (rad2_mem_Icc h0 h01 h12 p.1.1 (hmemA p)).2 (gt p.1)⟩ := by
          funext p
          change step2Fun U γ₀ γ₁ I₀ I₁ R₀ R₁ R₂ h0 h01 h12 (p.1.1, OnePoint.some p.1.2.1) = _
          have hcond : Real.log ‖p.1.2.1‖ ≤ -((1 - (p.1.1 : ℝ)) * R₀ + (p.1.1 : ℝ) * 1) := p.2
          rw [step2Fun_coe, if_neg p.1.2.2, dif_pos hcond]
        rw [heq]
        exact I₀.val.continuous.comp (Continuous.subtype_mk
          ((Complex.continuous_ofReal.comp ((hrad_cont (fun p => -gs p) hgs.neg).comp continuous_subtype_val)).mul
            (continuous_subtype_val.comp (angleToLoop.continuous.comp (hgt.comp continuous_subtype_val)))) _)
      have hcC : ContinuousOn (F ∘ emb) C := by
        rw [continuousOn_iff_continuous_restrict]
        have hmemC : ∀ p : C, (1 - (p.1.1 : ℝ)) * R₀ + (p.1.1 : ℝ) * 1 ≤ gs p.1 := fun p => p.2
        have heq : C.restrict (F ∘ emb) = fun p : C =>
            I₁.val ⟨((rad2 R₀ R₁ R₂ p.1.1 (gs p.1) : ℝ) : ℂ) * (angleToLoop (gt p.1)).val,
              coe_mul_angleToLoop_mem (rad2_mem_Icc h0 h01 h12 p.1.1 (hmemC p)).1
                (rad2_mem_Icc h0 h01 h12 p.1.1 (hmemC p)).2 (gt p.1)⟩ := by
          funext p
          change step2Fun U γ₀ γ₁ I₀ I₁ R₀ R₁ R₂ h0 h01 h12 (p.1.1, OnePoint.some p.1.2.1) = _
          have hRa := Ra_pos h0 p.1.1
          have hcond : (1 - (p.1.1 : ℝ)) * R₀ + (p.1.1 : ℝ) * 1 ≤ Real.log ‖p.1.2.1‖ := p.2
          have hnot : ¬ Real.log ‖p.1.2.1‖ ≤ -((1 - (p.1.1 : ℝ)) * R₀ + (p.1.1 : ℝ) * 1) := by
            linarith only [hcond, hRa]
          rw [step2Fun_coe, if_neg p.1.2.2, dif_neg hnot, dif_pos hcond]
        rw [heq]
        exact I₁.val.continuous.comp (Continuous.subtype_mk
          ((Complex.continuous_ofReal.comp ((hrad_cont gs hgs).comp continuous_subtype_val)).mul
            (continuous_subtype_val.comp (angleToLoop.continuous.comp (hgt.comp continuous_subtype_val)))) _)
      have hcB : ContinuousOn (F ∘ emb) B := by
        have hmid : Continuous (fun p : Z => compactifiedCylinderAngle U
            (fun a => γ₀ (AN.unitCircleToAngle.symm a))
            (fun a => γ₁ (AN.unitCircleToAngle.symm a)) (gt p, gs p / gRa p)) :=
          hcomp.comp (hgt.prod_mk (hgs.div hgRa hgRa_ne))
        refine hmid.continuousOn.congr fun p hp => ?_
        change step2Fun U γ₀ γ₁ I₀ I₁ R₀ R₁ R₂ h0 h01 h12 (p.1, OnePoint.some p.2.1) = _
        rw [step2Fun_coe, if_neg p.2.2]
        by_cases h1 : gs p ≤ -gRa p
        · have heq : gs p = -gRa p := le_antisymm h1 hp.1
          rw [dif_pos h1]
          have hdiv : (-gs p) / gRa p = 1 := by rw [heq, neg_neg, div_self (hgRa_ne p)]
          have hrad1 : rad2 R₀ R₁ R₂ p.1 (-gs p) = 1 := by
            unfold rad2; change (1 - (p.1 : ℝ)) * cutoffRad R₀ R₁ R₂ ((-gs p) / gRa p * R₀) +
              (p.1 : ℝ) * Real.exp (1 - (-gs p) / gRa p) = 1
            rw [hdiv, one_mul, sub_self, Real.exp_zero, mul_one]
            unfold cutoffRad; rw [if_pos le_rfl]; ring
          have hw : ∀ hmem, (⟨(((rad2 R₀ R₁ R₂ p.1 (-gs p) : ℝ) : ℂ) * (angleToLoop (gt p)).val), hmem⟩ : CappingDisk) =
              boundaryPoint (angleToLoop (gt p)) := fun _ => by
            apply Subtype.ext
            change ((rad2 R₀ R₁ R₂ p.1 (-gs p) : ℝ) : ℂ) * (angleToLoop (gt p)).val = (angleToLoop (gt p)).val
            rw [hrad1]; norm_num
          dsimp only
          rw [hw, I₀.property]
          change γ₀ (turn.symm (angleToLoop (gt p))) = _
          rw [turn_symm_angleToLoop]
          unfold compactifiedCylinderAngle
          have hdiv' : gs p / gRa p = -1 := by rw [heq, neg_div, div_self (hgRa_ne p)]
          rw [hdiv', if_pos le_rfl]
        · by_cases h2 : gRa p ≤ gs p
          · have heq : gs p = gRa p := le_antisymm hp.2 h2
            rw [dif_neg h1, dif_pos h2]
            have hdiv : gs p / gRa p = 1 := by rw [heq, div_self (hgRa_ne p)]
            have hrad1 : rad2 R₀ R₁ R₂ p.1 (gs p) = 1 := by
              unfold rad2; change (1 - (p.1 : ℝ)) * cutoffRad R₀ R₁ R₂ (gs p / gRa p * R₀) +
                (p.1 : ℝ) * Real.exp (1 - gs p / gRa p) = 1
              rw [hdiv, one_mul, sub_self, Real.exp_zero, mul_one]
              unfold cutoffRad; rw [if_pos le_rfl]; ring
            have hw : ∀ hmem, (⟨(((rad2 R₀ R₁ R₂ p.1 (gs p) : ℝ) : ℂ) * (angleToLoop (gt p)).val), hmem⟩ : CappingDisk) =
                boundaryPoint (angleToLoop (gt p)) := fun _ => by
              apply Subtype.ext
              change ((rad2 R₀ R₁ R₂ p.1 (gs p) : ℝ) : ℂ) * (angleToLoop (gt p)).val = (angleToLoop (gt p)).val
              rw [hrad1]; norm_num
            dsimp only
            rw [hw, I₁.property]
            change γ₁ (turn.symm (angleToLoop (gt p))) = _
            rw [turn_symm_angleToLoop]
            unfold compactifiedCylinderAngle
            rw [hdiv, if_neg (by norm_num), if_pos le_rfl]
          · rw [dif_neg h1, dif_neg h2]
      have hcBC : ContinuousOn (F ∘ emb) (B ∪ C) := by
        rw [continuousOn_iff_continuous_restrict]
        refine continuous_of_isClosed_union (hB.preimage continuous_subtype_val)
          (hC.preimage continuous_subtype_val) ?_ ?_ ?_
        · ext ⟨p, hp⟩; simpa using hp
        · exact hcB.comp continuous_subtype_val.continuousOn fun x hx => hx
        · exact hcC.comp continuous_subtype_val.continuousOn fun x hx => hx
      exact continuous_of_isClosed_union hA (hB.union hC) hcov hcA hcBC

/-- Main homotopy theorem: `cutoffCappedSphere` is homotopic to `stdCappedSphere` with caps
`interpCap R hγ₀ hγ₀' hdist₀ E₀'` and `interpCap R hγ₁ hγ₁' hdist₁ E₁'`. -/
theorem homotopic_cutoffCappedSphere_stdCapped {X : Type} [TopologicalSpace X]
    (R : DiagonalRetractData X)
    {U : AN.Cylinder → X} {γ₀ γ₁ γ₀' γ₁' : AN.FloerTime → X}
    (hU : Continuous U) (hγ₀ : Continuous γ₀) (hγ₁ : Continuous γ₁)
    (hγ₀' : Continuous γ₀') (hγ₁' : Continuous γ₁')
    (hneg : AN.TendstoLoopUniformly U (fun t => γ₀ (AN.unitCircleToAngle.symm t)) atBot)
    (hpos : AN.TendstoLoopUniformly U (fun t => γ₁ (AN.unitCircleToAngle.symm t)) atTop)
    (E₀' : Cap (fun z => γ₀' (turn.symm z)))
    (E₁' : Cap (fun z => γ₁' (turn.symm z)))
    {R₀ R₁ R₂ : ℝ} (h0 : 0 < R₀) (h01 : R₀ < R₁) (h12 : R₁ < R₂)
    (hdist_neg : ∀ t : AN.AngleCircle, ∀ s : ℝ, s ≤ -R₀ →
      dist (R.embed (U (t, s))) (R.embed (γ₀' (AN.unitCircleToAngle.symm t))) < R.eps)
    (hdist_pos : ∀ t : AN.AngleCircle, ∀ s : ℝ, R₀ ≤ s →
      dist (R.embed (U (t, s))) (R.embed (γ₁' (AN.unitCircleToAngle.symm t))) < R.eps)
    (hdist₀ : ∀ t : AN.FloerTime, dist (R.embed (γ₀ t)) (R.embed (γ₀' t)) < R.eps)
    (hdist₁ : ∀ t : AN.FloerTime, dist (R.embed (γ₁ t)) (R.embed (γ₁' t)) < R.eps) :
    ContinuousMap.Homotopic
      (cutoffCappedSphere R hU hγ₀ hγ₁ hγ₀' hγ₁' hneg hpos E₀' E₁'
        h0 h01 h12 hdist_neg hdist_pos hdist₀ hdist₁)
      (stdCappedSphere hU hγ₀ hγ₁ hneg hpos
        (interpCap R hγ₀ hγ₀' hdist₀ E₀') (interpCap R hγ₁ hγ₁' hdist₁ E₁')) := by
  let I₀ := interpCap R hγ₀ hγ₀' hdist₀ E₀'
  let I₁ := interpCap R hγ₁ hγ₁' hdist₁ E₁'
  let w0 : CappingDisk := ⟨0, by simp⟩
  have h0norm : ‖w0.val‖ ≤ 1 / 2 := by change ‖(0 : ℂ)‖ ≤ 1 / 2; norm_num
  have hdc0 : doubleClamp w0 = w0 := by
    apply Subtype.ext
    have hdc := doubleClamp_of_le_half h0norm
    rw [hdc]; change (2 : ℂ) * 0 = 0; ring
  have hI₀_zero : I₀.val w0 = E₀'.val w0 := by
    change extendCapFun (interpCollar R hγ₀ hγ₀' hdist₀) E₀' w0 = _
    unfold extendCapFun
    rw [if_pos h0norm, hdc0]
  have hI₁_zero : I₁.val w0 = E₁'.val w0 := by
    change extendCapFun (interpCollar R hγ₁ hγ₁' hdist₁) E₁' w0 = _
    unfold extendCapFun
    rw [if_pos h0norm, hdc0]
  let mid : C(AN.RiemannSphere, X) :=
    ⟨fun x => step1Fun R U γ₀ γ₁ γ₀' γ₁' E₀' E₁' R₀ R₁ R₂ (1, x),
      (continuous_step1Fun R hU hγ₀ hγ₁ hγ₀' hγ₁' hneg hpos E₀' E₁'
        h0 h01 h12 hdist_neg hdist_pos hdist₀ hdist₁).comp (continuous_const.prod_mk continuous_id)⟩
  have h1 : ContinuousMap.Homotopic
      (cutoffCappedSphere R hU hγ₀ hγ₁ hγ₀' hγ₁' hneg hpos E₀' E₁'
        h0 h01 h12 hdist_neg hdist_pos hdist₀ hdist₁) mid := by
    refine ⟨{
      toFun := step1Fun R U γ₀ γ₁ γ₀' γ₁' E₀' E₁' R₀ R₁ R₂
      continuous_toFun := continuous_step1Fun R hU hγ₀ hγ₁ hγ₀' hγ₁' hneg hpos E₀' E₁'
        h0 h01 h12 hdist_neg hdist_pos hdist₀ hdist₁
      map_zero_left := fun x => by
        induction x using OnePoint.rec with
        | infty => rfl
        | coe z =>
          change step1Fun R U γ₀ γ₁ γ₀' γ₁' E₀' E₁' R₀ R₁ R₂ (0, OnePoint.some z) =
            cutoffCappedSphereFun R U E₀' E₁' R₀ R₁ R₂ (OnePoint.some z)
          rw [step1Fun_coe, cutoffCappedSphereFun_coe]
          by_cases hz : z = 0
          · rw [if_pos hz, if_pos hz]
          · rw [if_neg hz, if_neg hz]
            dsimp only
            simp only [Set.Icc.coe_zero, sub_zero, one_mul, zero_mul, add_zero,
              compactifiedCylinderAngle_rhoOfS]
      map_one_left := fun _ => rfl }⟩
  have h2 : ContinuousMap.Homotopic mid
      (stdCappedSphere hU hγ₀ hγ₁ hneg hpos I₀ I₁) := by
    refine ⟨{
      toFun := step2Fun U γ₀ γ₁ I₀ I₁ R₀ R₁ R₂ h0 h01 h12
      continuous_toFun := continuous_step2Fun hU hγ₀ hγ₁ hneg hpos I₀ I₁ h0 h01 h12
      map_zero_left := fun x => by
        induction x using OnePoint.rec with
        | infty => exact hI₁_zero
        | coe z =>
          change step2Fun U γ₀ γ₁ I₀ I₁ R₀ R₁ R₂ h0 h01 h12 (0, OnePoint.some z) =
            step1Fun R U γ₀ γ₁ γ₀' γ₁' E₀' E₁' R₀ R₁ R₂ (1, OnePoint.some z)
          rw [step2Fun_coe, step1Fun_coe]
          by_cases hz : z = 0
          · rw [if_pos hz, if_pos hz]; exact hI₀_zero
          · rw [if_neg hz, if_neg hz]
            dsimp only
            simp only [Set.Icc.coe_zero, Set.Icc.coe_one, sub_zero, sub_self, one_mul, zero_mul,
              add_zero, zero_add]
            set s := Real.log ‖z‖
            set t : AN.AngleCircle := (Complex.arg z : AN.AngleCircle)
            by_cases hneg_s : s ≤ -R₀
            · rw [dif_pos hneg_s, if_pos (by linarith only [h0, hneg_s])]
              have hrad_eq : rad2 R₀ R₁ R₂ 0 (-s) = cutoffRad R₀ R₁ R₂ (-s) := by
                unfold rad2
                simp only [Set.Icc.coe_zero, sub_zero, one_mul, zero_mul, add_zero]
                rw [div_mul_cancel₀ _ h0.ne']
              have hw_eq : ∀ hmem, (⟨(((rad2 R₀ R₁ R₂ 0 (-s) : ℝ) : ℂ) * (angleToLoop t).val), hmem⟩ : CappingDisk) =
                  ⟨((cutoffRad R₀ R₁ R₂ (-s) : ℝ) : ℂ) * (angleToLoop t).val,
                    coe_mul_angleToLoop_mem (cutoffRad_mem_Icc h01 h12 (-s)).1
                      (cutoffRad_mem_Icc h01 h12 (-s)).2 t⟩ := fun _ => by
                apply Subtype.ext; dsimp only; rw [hrad_eq]
              rw [hw_eq, interpCap_cutoffRad_eq_capBlend R hγ₀ hγ₀' hdist₀ E₀' h01 h12 t (by linarith only [hneg_s])]
              unfold compactifiedCylinderAngle
              have hdiv_le : s / R₀ ≤ -1 := (div_le_iff₀ h0).mpr (by linarith only [hneg_s])
              rw [if_pos hdiv_le]
            · by_cases hpos_s : R₀ ≤ s
              · rw [dif_neg hneg_s, dif_pos hpos_s, if_neg (by linarith only [h0, hpos_s])]
                have hrad_eq : rad2 R₀ R₁ R₂ 0 s = cutoffRad R₀ R₁ R₂ s := by
                  unfold rad2
                  simp only [Set.Icc.coe_zero, sub_zero, one_mul, zero_mul, add_zero]
                  rw [div_mul_cancel₀ _ h0.ne']
                have hw_eq : ∀ hmem, (⟨(((rad2 R₀ R₁ R₂ 0 s : ℝ) : ℂ) * (angleToLoop t).val), hmem⟩ : CappingDisk) =
                    ⟨((cutoffRad R₀ R₁ R₂ s : ℝ) : ℂ) * (angleToLoop t).val,
                      coe_mul_angleToLoop_mem (cutoffRad_mem_Icc h01 h12 s).1
                        (cutoffRad_mem_Icc h01 h12 s).2 t⟩ := fun _ => by
                  apply Subtype.ext; dsimp only; rw [hrad_eq]
                rw [hw_eq, interpCap_cutoffRad_eq_capBlend R hγ₁ hγ₁' hdist₁ E₁' h01 h12 t hpos_s]
                unfold compactifiedCylinderAngle
                have hdiv_ge : 1 ≤ s / R₀ := (le_div_iff₀ h0).mpr (by linarith only [hpos_s])
                rw [if_neg (by linarith only [hdiv_ge]), if_pos hdiv_ge]
              · rw [dif_neg hneg_s, dif_neg hpos_s]
                push_neg at hneg_s hpos_s
                by_cases hs0 : s ≤ 0
                · rw [if_pos hs0, cutoffτ_of_le (by linarith only [hneg_s]),
                    capBlend_of_le_zero _ _ _ _ le_rfl]
                · rw [if_neg hs0, cutoffτ_of_le hpos_s.le,
                    capBlend_of_le_zero _ _ _ _ le_rfl]
      map_one_left := fun x => by
        induction x using OnePoint.rec with
        | infty => rfl
        | coe z =>
          change step2Fun U γ₀ γ₁ I₀ I₁ R₀ R₁ R₂ h0 h01 h12 (1, OnePoint.some z) =
            stdCappedSphereFun U γ₀ γ₁ I₀ I₁ (OnePoint.some z)
          rw [step2Fun_coe, stdCappedSphereFun_coe]
          by_cases hz : z = 0
          · subst hz
            have h0le : ‖(0 : ℂ)‖ ≤ Real.exp (-1) := by rw [norm_zero]; exact (Real.exp_pos _).le
            rw [if_pos rfl, dif_pos h0le]
            congr 1; apply Subtype.ext; simp
          · rw [if_neg hz]
            dsimp only
            simp only [Set.Icc.coe_one, sub_self, zero_mul, one_mul, zero_add, div_one]
            have hzpos : 0 < ‖z‖ := norm_pos_iff.mpr hz
            by_cases h1 : Real.log ‖z‖ ≤ -1
            · have hz1 : ‖z‖ ≤ Real.exp (-1) := (Real.log_le_iff_le_exp hzpos).mp h1
              rw [dif_pos h1, dif_pos hz1]
              congr 1; apply Subtype.ext
              change ((rad2 R₀ R₁ R₂ 1 (-Real.log ‖z‖) : ℝ) : ℂ) *
                  (angleToLoop (Complex.arg z : AN.AngleCircle)).val = (Real.exp 1 : ℂ) * z
              have hrad : rad2 R₀ R₁ R₂ 1 (-Real.log ‖z‖) = Real.exp 1 * ‖z‖ := by
                unfold rad2
                simp only [Set.Icc.coe_one, sub_self, zero_mul, one_mul, zero_add, div_one]
                rw [sub_neg_eq_add, Real.exp_add, Real.exp_log hzpos]
              rw [hrad, Complex.ofReal_mul, mul_assoc, angleToLoop_arg_mul z]
            · have hnot1 : ¬ ‖z‖ ≤ Real.exp (-1) := fun h => h1 ((Real.log_le_iff_le_exp hzpos).mpr h)
              by_cases h2 : 1 ≤ Real.log ‖z‖
              · have hz2 : Real.exp 1 ≤ ‖z‖ := (Real.le_log_iff_exp_le hzpos).mp h2
                rw [dif_neg h1, dif_pos h2, dif_neg hnot1, dif_pos hz2]
                congr 1; apply Subtype.ext
                change ((rad2 R₀ R₁ R₂ 1 (Real.log ‖z‖) : ℝ) : ℂ) *
                    (angleToLoop (Complex.arg z : AN.AngleCircle)).val =
                  (Real.exp 1 : ℂ) * (starRingEnd ℂ z)⁻¹
                have hrad : rad2 R₀ R₁ R₂ 1 (Real.log ‖z‖) = Real.exp 1 * ‖z‖⁻¹ := by
                  unfold rad2
                  simp only [Set.Icc.coe_one, sub_self, zero_mul, one_mul, zero_add, div_one]
                  rw [Real.exp_sub, Real.exp_log hzpos, div_eq_mul_inv]
                rw [hrad, Complex.ofReal_mul, mul_assoc]
                congr 1
                have hconj_ne : starRingEnd ℂ z ≠ 0 := (map_ne_zero (starRingEnd ℂ)).mpr hz
                have hmul_conj : z * starRingEnd ℂ z = ((‖z‖ : ℝ) : ℂ) ^ 2 := by
                  rw [Complex.mul_conj, Complex.normSq_eq_abs, Complex.norm_eq_abs]; norm_cast
                have hinv : (starRingEnd ℂ z)⁻¹ = ((‖z‖⁻¹ : ℝ) : ℂ) * ((‖z‖⁻¹ : ℝ) : ℂ) * z := by
                  rw [eq_comm, mul_assoc]
                  have hz_c : ((‖z‖ : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hzpos.ne'
                  apply mul_right_cancel₀ hconj_ne
                  rw [inv_mul_cancel₀ hconj_ne, mul_assoc, mul_assoc, hmul_conj, Complex.ofReal_inv]
                  calc (‖z‖ : ℂ)⁻¹ * ((‖z‖ : ℂ)⁻¹ * (‖z‖ : ℂ) ^ 2)
                      = ((‖z‖ : ℂ)⁻¹ * (‖z‖ : ℂ)) * ((‖z‖ : ℂ)⁻¹ * (‖z‖ : ℂ)) := by ring
                    _ = 1 := by rw [inv_mul_cancel₀ hz_c, one_mul]
                rw [hinv, mul_assoc]
                congr 1
                have hmul := angleToLoop_arg_mul z
                symm
                calc ((‖z‖⁻¹ : ℝ) : ℂ) * z
                    = (‖z‖ : ℂ)⁻¹ * ((‖z‖ : ℂ) * (angleToLoop (Complex.arg z : AN.AngleCircle)).val) := by
                      rw [Complex.ofReal_inv, hmul]
                  _ = (angleToLoop (Complex.arg z : AN.AngleCircle)).val := by
                      rw [← mul_assoc, inv_mul_cancel₀ (Complex.ofReal_ne_zero.mpr hzpos.ne'), one_mul]
              · have hnot2 : ¬ Real.exp 1 ≤ ‖z‖ := fun h => h2 ((Real.le_log_iff_exp_le hzpos).mpr h)
                rw [dif_neg h1, dif_neg h2, dif_neg hnot1, dif_neg hnot2]
                rfl }⟩
  exact h1.trans h2

/-- Homology chain identity for `cutoffCappedSphere`:
`AN.sphereChain (cutoffCappedSphere ...) ≡ I₀ + annulusChain(compactifiedCylinderMap U) - I₁ (mod boundaries)`. -/
theorem sphereChain_cutoffCappedSphere {X : Type} [TopologicalSpace X]
    (T : TriangleChart) (R : DiagonalRetractData X)
    {U : AN.Cylinder → X} {γ₀ γ₁ γ₀' γ₁' : AN.FloerTime → X}
    (hU : Continuous U) (hγ₀ : Continuous γ₀) (hγ₁ : Continuous γ₁)
    (hγ₀' : Continuous γ₀') (hγ₁' : Continuous γ₁')
    (hneg : AN.TendstoLoopUniformly U (fun t => γ₀ (AN.unitCircleToAngle.symm t)) atBot)
    (hpos : AN.TendstoLoopUniformly U (fun t => γ₁ (AN.unitCircleToAngle.symm t)) atTop)
    (E₀' : Cap (fun z => γ₀' (turn.symm z)))
    (E₁' : Cap (fun z => γ₁' (turn.symm z)))
    {R₀ R₁ R₂ : ℝ} (h0 : 0 < R₀) (h01 : R₀ < R₁) (h12 : R₁ < R₂)
    (hdist_neg : ∀ t : AN.AngleCircle, ∀ s : ℝ, s ≤ -R₀ →
      dist (R.embed (U (t, s))) (R.embed (γ₀' (AN.unitCircleToAngle.symm t))) < R.eps)
    (hdist_pos : ∀ t : AN.AngleCircle, ∀ s : ℝ, R₀ ≤ s →
      dist (R.embed (U (t, s))) (R.embed (γ₁' (AN.unitCircleToAngle.symm t))) < R.eps)
    (hdist₀ : ∀ t : AN.FloerTime, dist (R.embed (γ₀ t)) (R.embed (γ₀' t)) < R.eps)
    (hdist₁ : ∀ t : AN.FloerTime, dist (R.embed (γ₁ t)) (R.embed (γ₁' t)) < R.eps) :
    AN.sphereChain (cutoffCappedSphere R hU hγ₀ hγ₁ hγ₀' hγ₁' hneg hpos E₀' E₁'
        h0 h01 h12 hdist_neg hdist_pos hdist₀ hdist₁) -
      ((triangleCap T (interpCap R hγ₀ hγ₀' hdist₀ E₀')).chain +
        AN.annulusChain (AN.compactifiedCylinderMap U
          (fun t => γ₀ (AN.unitCircleToAngle.symm t))
          (fun t => γ₁ (AN.unitCircleToAngle.symm t))) -
        (triangleCap T (interpCap R hγ₁ hγ₁' hdist₁ E₁')).chain) ∈
      AN.FloerCap.boundaries X := by
  let g₁ := cutoffCappedSphere R hU hγ₀ hγ₁ hγ₀' hγ₁' hneg hpos E₀' E₁'
    h0 h01 h12 hdist_neg hdist_pos hdist₀ hdist₁
  let g₂ := stdCappedSphere hU hγ₀ hγ₁ hneg hpos
    (interpCap R hγ₀ hγ₀' hdist₀ E₀') (interpCap R hγ₁ hγ₁' hdist₁ E₁')
  have hhom := homotopic_cutoffCappedSphere_stdCapped R hU hγ₀ hγ₁ hγ₀' hγ₁' hneg hpos E₀' E₁'
    h0 h01 h12 hdist_neg hdist_pos hdist₀ hdist₁
  have hpush_eq : homologyMap g₁ 2 sphereFundClass = homologyMap g₂ 2 sphereFundClass :=
    ImplicitAtlas.Impl.Full.GW.GromovBubbling.ClassHomotopy.Basic.proved hhom sphereFundClass
  have hdiff_bdry : AN.sphereChain g₁ - AN.sphereChain g₂ ∈ AN.FloerCap.boundaries X := by
    rw [← chainToFloer_push_sphereParamCycle g₁, ← chainToFloer_push_sphereParamCycle g₂,
      ← map_sub, ← mem_relBoundaries_iff_mem_floerBoundaries]
    have hq := (Submodule.Quotient.eq
      (p := (relBoundaries (∅ : Set X) 2).comap (relCycles (∅ : Set X) 2).subtype)).mp hpush_eq
    exact hq
  have hdecomp := sphereChain_stdCappedSphere T hU hγ₀ hγ₁ hneg hpos
    (interpCap R hγ₀ hγ₀' hdist₀ E₀') (interpCap R hγ₁ hγ₁' hdist₁ E₁')
  have hsub : AN.sphereChain g₁ -
      ((triangleCap T (interpCap R hγ₀ hγ₀' hdist₀ E₀')).chain +
        AN.annulusChain (AN.compactifiedCylinderMap U
          (fun t => γ₀ (AN.unitCircleToAngle.symm t))
          (fun t => γ₁ (AN.unitCircleToAngle.symm t))) -
        (triangleCap T (interpCap R hγ₁ hγ₁' hdist₁ E₁')).chain) =
      (AN.sphereChain g₁ - AN.sphereChain g₂) +
      (AN.sphereChain g₂ -
        ((triangleCap T (interpCap R hγ₀ hγ₀' hdist₀ E₀')).chain +
          AN.annulusChain (AN.compactifiedCylinderMap U
            (fun t => γ₀ (AN.unitCircleToAngle.symm t))
            (fun t => γ₁ (AN.unitCircleToAngle.symm t))) -
          (triangleCap T (interpCap R hγ₁ hγ₁' hdist₁ E₁')).chain)) := by abel
  rw [hsub]
  exact AddSubgroup.add_mem _ hdiff_bdry hdecomp

end ImplicitAtlas.Impl.Full.XP.Completion.HamiltonianFloer.TrajCompactCapHomology.CutoffHomotopy
end
