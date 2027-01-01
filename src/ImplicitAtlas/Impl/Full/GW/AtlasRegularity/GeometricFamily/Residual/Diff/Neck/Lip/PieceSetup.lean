import ImplicitAtlas.Impl.Full.GW.AtlasRegularity.GeometricFamily.Residual.Diff.Neck.Lip.PointwiseDiff
import ImplicitAtlas.Impl.Full.GW.AtlasRegularity.GeometricFamily.Residual.Diff.Neck.Lip.ExpIntegral
import ImplicitAtlas.Impl.Full.GW.AtlasRegularity.GeometricFamily.Residual.Diff.Neck.Lip.FlatUniform
import ImplicitAtlas.Impl.Full.GW.AtlasRegularity.GeometricFamily.Residual.Diff.Neck.Lip.NodeBound
import ImplicitAtlas.Impl.Full.GW.AtlasRegularity.GeometricFamily.Residual.Diff.Neck.Exist.PieceExist
import ImplicitAtlas.Impl.Full.GW.AtlasRegularity.GeometricFamily.Fibres.Spaces.Sobolev.Basic

/-!
# Piece-Level Setup Helpers for Neck Lip Bounds (`PieceSetup`)

Provides:
1. `exp_integral_unif_neckKind`: uniform `≤ 2 / α` bound on `∫ exp(-α * dist)` on `neckKind`.
2. `flatPlane_unif_coord_and_l2`: uniform `M_x * exp(-dist)` and `M_x^2 * (2 / (2*(1-δ)))` bounds
   for coordinate derivatives of `flatPlane`.
3. `extract_neckField_unif`: uniform `C_n * ‖u‖` pointwise/derivative bounds and `‖u‖^2` L² bounds
   from `SourceSq`.
4. `neckDiffSubD_cont_and_per`: `ContinuousOn` on `valid` and `IsPeriodicIn` for
   `g.neckForm p (diffForm w p ξ ζ - w.form p ((w.f p).D ζ)) j b`.
-/

noncomputable section

open ImplicitAtlas.Full ImplicitAtlas.Full.GW ImplicitAtlas.Full.GW.AtlasFamily
open ImplicitAtlas.Full.GW.AtlasFamilyResidualDiff ImplicitAtlas.Full.GW.AtlasFamilyResidualNeck
open ImplicitAtlas.Full.AN ImplicitAtlas.Full.EL
open ImplicitAtlas.Impl.Full.GW.AtlasRegularity.GeometricFamily.Residual.Small
open ImplicitAtlas.Impl.Full.GW.AtlasRegularity.GeometricFamily.Residual.Zero.Neck
open ImplicitAtlas.Impl.Full.GW.AtlasRegularity.GeometricFamily.Fibres.Spaces.Sobolev
open ImplicitAtlas.Impl.Full.GW.AtlasRegularity.GeometricFamily.Residual.Diff.Neck.Exist
open Set MeasureTheory Filter
open scoped Topology ContDiff BigOperators Classical

namespace ImplicitAtlas.Impl.Full.GW.AtlasRegularity.GeometricFamily.Residual.Diff.Neck.Lip

set_option maxHeartbeats 2400000
set_option maxRecDepth 4000

variable {I : Context}

lemma t2Space_of_metric_ps {α : Type*} [MetricSpace α] : T2Space α :=
  ⟨fun x y hxy => by
    refine ⟨Metric.ball x (dist x y / 2), Metric.ball y (dist x y / 2),
      Metric.isOpen_ball, Metric.isOpen_ball,
      Metric.mem_ball_self (half_pos (dist_pos.mpr hxy)),
      Metric.mem_ball_self (half_pos (dist_pos.mpr hxy)),
      Set.disjoint_left.mpr fun z hzx hzy => ?_⟩
    rw [Metric.mem_ball] at hzx hzy
    linarith [dist_triangle x z y, dist_comm z x]⟩

lemma chartWeakCovWord_congr_left_ps {ι : Type*} [Fintype ι] {U : Set PlaneCoord}
    {f₁ f₂ : PlaneCoord → ι → ℝ} (h : f₁ =ᵐ[volume.restrict U] f₂) :
    ∀ {w : List (Fin 2)} {g : PlaneCoord → ι → ℝ},
      chartWeakCovWord U 0 w f₁ g → chartWeakCovWord U 0 w f₂ g
  | [], _, hcov => h.symm.trans hcov
  | _ :: _, _, ⟨hprev, hcov, hd⟩ => ⟨hprev, chartWeakCovWord_congr_left_ps h hcov, hd⟩

lemma strip_val_neckKind {g : G I} {p : g.D.P} {j : Fin g.D.N}
    {y : PlaneCoord} (hy : y ∈ (neckKind g p j).region.strip) :
    valid (p.1 j) (y 1) := by
  by_cases ha : p.1 j = 0
  · have hy1 : 0 < y 1 := by simpa [neckKind, ha, PieceKind.region, CylinderRegion.strip] using hy
    exact ⟨hy1.le, Or.inl ha⟩
  · have hy1 : 0 < y 1 ∧ y 1 < 6 * length (p.1 j) := by
      simpa [neckKind, ha, PieceKind.region, CylinderRegion.strip] using hy
    exact ⟨hy1.1.le, Or.inr hy1.2.le⟩

lemma exp_integral_unif_neckKind {g : G I} (hg : g.Good) {p : g.D.P} (hp : p ∈ g.D.Ω)
    (j : Fin g.D.N) {α : ℝ} (hα : 0 < α) :
    IntegrableOn (fun y => Real.exp (-α * (neckKind g p j).region.distance y))
      (neckKind g p j).region.period volume ∧
    (∫ y in (neckKind g p j).region.period,
      Real.exp (-α * (neckKind g p j).region.distance y)) ≤ 2 / α := by
  by_cases ha : p.1 j = 0
  · simp only [neckKind, ha, ↓reduceIte, PieceKind.region]
    exact integral_exp_neg_positive_le hα
  · simp only [neckKind, ha, ↓reduceIte, PieceKind.region]
    have hS : 4 < length (p.1 j) := ((hg.2.2.1.2 p hp).2.2 j).1 ha
    exact integral_exp_neg_finite_le (by linarith) hα

private lemma partialWord_eq_iteratedFDeriv_ps {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {U : Set PlaneCoord} (hU : IsOpen U) {f : PlaneCoord → E} :
    ∀ (u : List (Fin 2)), ContDiffOn ℝ (u.length : WithTop ℕ∞) f U →
      ∀ y ∈ U, partialWord u f y = iteratedFDeriv ℝ u.length f y (fun i => planeDir (u.get i))
  | [], _, y, _ => by simp [partialWord, iteratedFDeriv_zero_apply]
  | d :: u, hcd, y, hy => by
    have hcd_u : ContDiffOn ℝ (u.length : WithTop ℕ∞) f U :=
      hcd.of_le (by exact_mod_cast Nat.le_succ u.length)
    have hcd_at : ContDiffAt ℝ ((u.length + 1 : ℕ) : WithTop ℕ∞) f y := by
      simpa [List.length_cons] using hcd.contDiffAt (hU.mem_nhds hy)
    have hdiff_it : DifferentiableAt ℝ (iteratedFDeriv ℝ u.length f) y :=
      (hcd_at.iteratedFDeriv_right (m := (1 : ℕ)) (by norm_cast; omega)).differentiableAt (by norm_cast)
    let v : Fin u.length → PlaneCoord := fun i => planeDir (u.get i)
    let ev : ContinuousMultilinearMap ℝ (fun _ : Fin u.length => PlaneCoord) E →L[ℝ] E :=
      ContinuousMultilinearMap.apply ℝ (fun _ : Fin u.length => PlaneCoord) E v
    have hev : partialWord u f =ᶠ[𝓝 y] fun z => ev (iteratedFDeriv ℝ u.length f z) := by
      filter_upwards [hU.mem_nhds hy] with z hz
      exact partialWord_eq_iteratedFDeriv_ps hU u hcd_u z hz
    change fderiv ℝ (partialWord u f) y (planeDir d) = _
    rw [hev.fderiv_eq]
    change fderiv ℝ (ev ∘ iteratedFDeriv ℝ u.length f) y (planeDir d) = _
    rw [(ev.hasFDerivAt.comp y hdiff_it.hasFDerivAt).fderiv]
    simp only [List.length_cons]
    rw [iteratedFDeriv_succ_apply_left]
    rfl

lemma norm_partialWord_le_iteratedFDeriv_ps {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {U : Set PlaneCoord} (hU : IsOpen U) {f : PlaneCoord → E}
    {u : List (Fin 2)} (hcd : ContDiffOn ℝ (u.length : WithTop ℕ∞) f U) {y : PlaneCoord} (hy : y ∈ U) :
    ‖partialWord u f y‖ ≤ ‖iteratedFDeriv ℝ u.length f y‖ := by
  rw [partialWord_eq_iteratedFDeriv_ps hU u hcd y hy]
  calc ‖iteratedFDeriv ℝ u.length f y (fun i => planeDir (u.get i))‖
      ≤ ‖iteratedFDeriv ℝ u.length f y‖ * ∏ i : Fin u.length, ‖planeDir (u.get i)‖ :=
        ContinuousMultilinearMap.le_opNorm _ _
    _ = ‖iteratedFDeriv ℝ u.length f y‖ := by simp [planeDir, EuclideanSpace.norm_single]

lemma partialWord_sub_const_ps {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (f : PlaneCoord → E) (c : E) :
    ∀ (u : List (Fin 2)), 1 ≤ u.length → ∀ y : PlaneCoord,
      partialWord u (fun z => f z - c) y = partialWord u f y
  | [], h, _ => by simp at h
  | [d], _, y => by
    change fderiv ℝ (fun z => f z - c) y (planeDir d) = fderiv ℝ f y (planeDir d)
    rw [fderiv_sub_const]
  | d :: d' :: u, _, y => by
    have ih : partialWord (d' :: u) (fun z => f z - c) = partialWord (d' :: u) f :=
      funext (partialWord_sub_const_ps f c (d' :: u) (by simp))
    change fderiv ℝ (partialWord (d' :: u) (fun z => f z - c)) y (planeDir d) = _
    rw [ih]; rfl

lemma partialWord_clm_comp {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {U : Set PlaneCoord} (hU : IsOpen U) {f : PlaneCoord → E}
    (hf : ContDiffOn ℝ ∞ f U) (L : E →L[ℝ] ℝ) :
    ∀ (u : List (Fin 2)) {y : PlaneCoord}, y ∈ U →
      partialWord u (fun y' => L (f y')) y = L (partialWord u f y)
  | [], _, _ => rfl
  | d :: u, y, hy => by
    have hcd : ContDiffOn ℝ ∞ (partialWord u f) U := by
      induction u with
      | nil => exact hf
      | cons d' u' ih' => exact (ih'.fderiv_of_isOpen hU (by simp)).clm_apply contDiffOn_const
    have hdiff := (hcd.contDiffAt (hU.mem_nhds hy)).differentiableAt (by simp)
    have hev : partialWord u (fun y' => L (f y')) =ᶠ[𝓝 y] fun y' => L (partialWord u f y') := by
      filter_upwards [hU.mem_nhds hy] with y' hy' using partialWord_clm_comp hU hf L u hy'
    change fderiv ℝ (partialWord u (fun y' => L (f y'))) y (planeDir d) = _
    rw [hev.fderiv_eq]
    change fderiv ℝ (L ∘ partialWord u f) y (planeDir d) = _
    rw [(L.hasFDerivAt.comp y hdiff.hasFDerivAt).fderiv]; rfl

/-- Uniform pointwise and `weightedL2Sq` bounds for coordinate derivatives of `flatPlane`. -/
lemma flatPlane_unif_coord_and_l2 {g : G I} (hg : g.Good) {p : g.D.P} (hp : p ∈ g.D.Ω)
    (j : Fin g.D.N) (b : Bool) (hb : p.1 j = 0 ∨ b = true)
    {C_fp : ℝ} (hCfp0 : 0 ≤ C_fp)
    (hfp_dec : ∀ y ∈ (neckKind g p j).region.strip, ∀ w : List (Fin 2), w.length ≤ g.D.k →
      ‖partialWord w (flatPlane g p j b) y‖ ≤ C_fp * Real.exp (-(neckKind g p j).region.distance y))
    (hfp_cd : ContDiffOn ℝ ∞ (flatPlane g p j b) (neckKind g p j).region.strip)
    (α : G.UnitFrame (I := I)) {w : List (Fin 2)} (hw1 : 1 ≤ w.length) (hwk : w.length ≤ g.D.k) :
    letI : FiniteDimensional ℝ I.V := I.J.ac.finite
    letI : T2Space I.V := t2Space_of_metric_ps
    let M_x : ℝ := ‖(g.nodeFrame j).toLinearMap.toContinuousLinearMap‖ * C_fp
    (∀ y ∈ (neckKind g p j).region.strip,
      ‖partialWord w (fun y' => g.nodeFrame j (flatPlane g p j b y') α) y‖ ≤
        M_x * Real.exp (-(neckKind g p j).region.distance y)) ∧
    InWeightedL2 (neckKind g p j).region g.D.δ
      (partialWord w (fun y' => g.nodeFrame j (flatPlane g p j b y') α)) ∧
    weightedL2Sq (neckKind g p j).region g.D.δ
      (partialWord w (fun y' => g.nodeFrame j (flatPlane g p j b y') α)) ≤
      M_x ^ 2 * (2 / (2 * (1 - g.D.δ))) := by
  letI : FiniteDimensional ℝ I.V := I.J.ac.finite
  haveI : T2Space I.V := t2Space_of_metric_ps
  haveI : T2Space I.R := t2Space_of_metric_ps
  let r := (neckKind g p j).region
  let M_x : ℝ := ‖(g.nodeFrame j).toLinearMap.toContinuousLinearMap‖ * C_fp
  let L : I.V →L[ℝ] ℝ := (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ => ℝ) α).comp
    (g.nodeFrame j).toLinearMap.toContinuousLinearMap
  have hL_le : ‖L‖ ≤ ‖(g.nodeFrame j).toLinearMap.toContinuousLinearMap‖ := by
    refine ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _) fun x => ?_
    exact (norm_le_pi_norm _ α).trans (ContinuousLinearMap.le_opNorm _ x)
  have hpt : ∀ y ∈ r.strip, ‖partialWord w (fun y' => g.nodeFrame j (flatPlane g p j b y') α) y‖ ≤
      M_x * Real.exp (-r.distance y) := fun y hy => by
    change ‖partialWord w (fun y' => L (flatPlane g p j b y')) y‖ ≤ _
    rw [partialWord_clm_comp r.isOpen_strip hfp_cd L w hy]
    calc ‖L (partialWord w (flatPlane g p j b) y)‖ ≤ ‖L‖ * ‖partialWord w (flatPlane g p j b) y‖ :=
          L.le_opNorm _
      _ ≤ ‖(g.nodeFrame j).toLinearMap.toContinuousLinearMap‖ * (C_fp * Real.exp (-r.distance y)) :=
          mul_le_mul hL_le (hfp_dec y hy w hwk) (norm_nonneg _) (norm_nonneg _)
      _ = M_x * Real.exp (-r.distance y) := by dsimp only [M_x]; ring
  have hδ1 : g.D.δ < 1 := hg.1.2.2.2.2.2.2.2.2.2.2.1
  have hae := ae_mem_strip_neckKind hg hp j
  have hcont : ContinuousOn (partialWord w (fun y' => g.nodeFrame j (flatPlane g p j b y') α)) r.strip :=
    (partialWord_contDiffOn_nat r.isOpen_strip
      ((L.contDiff.comp_contDiffOn hfp_cd).of_le (WithTop.coe_le_coe.mpr le_top)) w hwk).continuousOn
  have hmeas := aestronglyMeasurable_of_continuousOn_strip hcont hae
  obtain ⟨hint_exp, hval_exp⟩ := exp_integral_unif_neckKind hg hp j (α := 2 * (1 - g.D.δ)) (by linarith)
  have hdom : ∀ᵐ y ∂(volume.restrict r.period),
      (partialWord w (fun y' => g.nodeFrame j (flatPlane g p j b y') α) y) ^ 2 *
          Real.exp (2 * g.D.δ * r.distance y) ≤
        M_x ^ 2 * Real.exp (-(2 * (1 - g.D.δ)) * r.distance y) := by
    filter_upwards [hae] with y hy
    have h1 := hpt y hy
    have hsq : (partialWord w (fun y' => g.nodeFrame j (flatPlane g p j b y') α) y) ^ 2 ≤
        (M_x * Real.exp (-r.distance y)) ^ 2 := by
      rw [← sq_abs, ← Real.norm_eq_abs]
      exact sq_le_sq' (by linarith [norm_nonneg (partialWord w (fun y' => g.nodeFrame j (flatPlane g p j b y') α) y)]) h1
    calc _ ≤ (M_x * Real.exp (-r.distance y)) ^ 2 * Real.exp (2 * g.D.δ * r.distance y) :=
          mul_le_mul_of_nonneg_right hsq (Real.exp_pos _).le
      _ = M_x ^ 2 * Real.exp (-(2 * (1 - g.D.δ)) * r.distance y) := by
          rw [mul_pow, mul_assoc, sq (Real.exp _), ← Real.exp_add, ← Real.exp_add]
          congr 1; congr 1; ring
  have hint : IntegrableOn (fun y => (partialWord w (fun y' => g.nodeFrame j (flatPlane g p j b y') α) y) ^ 2 *
      Real.exp (2 * g.D.δ * r.distance y)) r.period volume :=
    (hint_exp.const_mul (M_x ^ 2)).mono'
      ((hmeas.pow 2).mul (Real.continuous_exp.comp (continuous_const.mul r.continuous_distance)).aestronglyMeasurable)
      (hdom.mono fun y hy => by
        rw [Real.norm_of_nonneg (mul_nonneg (sq_nonneg _) (Real.exp_pos _).le)]; exact hy)
  refine ⟨hpt, ⟨hmeas, hint⟩, ?_⟩
  calc weightedL2Sq r g.D.δ (partialWord w (fun y' => g.nodeFrame j (flatPlane g p j b y') α))
      ≤ ∫ y in r.period, M_x ^ 2 * Real.exp (-(2 * (1 - g.D.δ)) * r.distance y) :=
        integral_mono_ae hint (hint_exp.const_mul (M_x ^ 2)) hdom
    _ = M_x ^ 2 * ∫ y in r.period, Real.exp (-(2 * (1 - g.D.δ)) * r.distance y) := integral_mul_left _ _
    _ ≤ M_x ^ 2 * (2 / (2 * (1 - g.D.δ))) := mul_le_mul_of_nonneg_left hval_exp (sq_nonneg _)

/-- Uniform extraction of jet, `‖u‖^2` weighted L² bounds, and `C_n * ‖u‖` pointwise/derivative bounds. -/
lemma extract_neckField_unif {g : G I} {w : W g} (hg : g.Good) {p : g.D.P} (hp : p ∈ g.D.Ω)
    (j : Fin g.D.N) (b : Bool) (hb : p.1 j = 0 ∨ b = true)
    {C_n : ℝ} (hCn0 : 0 ≤ C_n)
    (hneck : ∀ (e : g.Field p) (c : g.D.S.E) (r : ℝ), g.SourceSq p e c r →
      ∃ c₀ : I.R, (∀ b' y, valid (p.1 j) (y 1) → ∀ l, l + 2 ≤ g.D.k →
        ‖iteratedFDeriv ℝ l (fun z => g.neckField p e j b' z - c₀) y‖ ≤
          C_n * Real.exp (-g.D.δ * (neckKind g p j).region.distance y) * Real.sqrt r) ∧
        ‖c₀‖ ≤ C_n * Real.sqrt r)
    {u_x : (w.f p).X} (hsrc : g.SourceSq p (w.fld p u_x) (w.coeff p u_x) (‖u_x‖ ^ 2)) :
    let r := (neckKind g p j).region
    let vu := g.neckField p (w.fld p u_x) j b
    ∃ Ju : List (Fin 2) → PlaneCoord → I.R,
      HasCovJet r.strip 0 g.D.k vu Ju ∧
      (∀ u : List (Fin 2), 1 ≤ u.length → u.length ≤ g.D.k → ∀ β : G.UnitFrame (I := I),
        InWeightedL2 r g.D.δ (fun y => Ju u y β) ∧ weightedL2Sq r g.D.δ (fun y => Ju u y β) ≤ ‖u_x‖ ^ 2) ∧
      (∀ y ∈ r.strip, ‖vu y‖ ≤ 2 * C_n * ‖u_x‖) ∧
      (∀ u : List (Fin 2), 1 ≤ u.length → u.length ≤ g.D.k - 2 →
        ∀ y ∈ r.strip, ∀ β : G.UnitFrame (I := I),
          ‖partialWord u (fun y' => vu y' β) y‖ ≤ C_n * ‖u_x‖ * Real.exp (-g.D.δ * r.distance y)) := by
  have hk6 : 6 ≤ g.D.k := hg.1.2.2.2.2.2.2.2.2.1
  have hδ0 : 0 < g.D.δ := hg.1.2.2.2.2.2.2.2.2.2.1
  let r := (neckKind g p j).region
  let vu := g.neckField p (w.fld p u_x) j b
  have hae := ae_mem_strip_neckKind hg hp j
  obtain ⟨c₀, hdec, hc₀⟩ := hneck (w.fld p u_x) (w.coeff p u_x) (‖u_x‖ ^ 2) hsrc
  have hsqrt : Real.sqrt (‖u_x‖ ^ 2) = ‖u_x‖ := Real.sqrt_sq (norm_nonneg _)
  have hvu_cd : ContDiffOn ℝ ((g.D.k - 2 : ℕ) : WithTop ℕ∞) vu r.strip := fun y hy =>
    (neckField_contDiffAt_valid hg hp hsrc j b hb (strip_val_neckKind hy)).contDiffWithinAt
  have hnorm_u : ∃ c' s', HasPieceNormSq r 0 g.D.k g.D.δ c' vu s' ∧ s' ≤ ‖u_x‖ ^ 2 := by
    rcases hsrc with ⟨_, a_sq, b_sq, hcomp, hcyl, hr_eq⟩
    have ha_nn : 0 ≤ ∑ i, a_sq i := Finset.sum_nonneg fun i _ => compactSq_nonneg (hcomp i)
    have hbj_le : b_sq j ≤ ‖u_x‖ ^ 2 := by
      have hsingle : b_sq j ≤ ∑ j', b_sq j' :=
        Finset.single_le_sum (fun j' _ => cylSq_nonneg (hcyl j')) (Finset.mem_univ j)
      have he0 : 0 ≤ ‖w.coeff p u_x‖ ^ 2 := sq_nonneg _
      linarith
    have hcj := hcyl j
    by_cases ha : p.1 j = 0
    · simp only [CylSq, ha, ↓reduceIte] at hcj
      rcases hcj with ⟨x, y', hx, hy', hxy⟩
      have hx0 : 0 ≤ x := by
        rcases hx.2.2.2 with ⟨_, _, _, hx_eq⟩
        rw [hx_eq]
        exact add_nonneg (Finset.sum_nonneg fun _ _ => sq_nonneg _)
          (integral_nonneg fun _ => mul_nonneg (Finset.sum_nonneg fun _ _ => sq_nonneg _) (Real.exp_pos _).le)
      have hy0 : 0 ≤ y' := by
        rcases hy'.2.2.2 with ⟨_, _, _, hy_eq⟩
        rw [hy_eq]
        exact add_nonneg (Finset.sum_nonneg fun _ _ => sq_nonneg _)
          (integral_nonneg fun _ => mul_nonneg (Finset.sum_nonneg fun _ _ => sq_nonneg _) (Real.exp_pos _).le)
      cases b
      · exact ⟨_, y', by simpa [r, neckKind, ha] using hy'.2.2.2, by linarith⟩
      · exact ⟨_, x, by simpa [r, neckKind, ha] using hx.2.2.2, by linarith⟩
    · have hbt : b = true := hb.resolve_left ha
      subst hbt
      simp only [CylSq, ha, ↓reduceIte] at hcj
      rcases hcj with ⟨c', hc'⟩
      exact ⟨c', b_sq j, by simpa [r, neckKind, ha] using hc'.2.2.2, hbj_le⟩
  rcases hnorm_u with ⟨c', s', hpn, hs'_le⟩
  obtain ⟨Ju, hJu, hJu_l2⟩ := weightedL2Sq_of_hasPieceNormSq hae hpn
  refine ⟨Ju, hJu, fun u hu1 huk β => ⟨(hJu_l2 u hu1 huk β).1, (hJu_l2 u hu1 huk β).2.trans hs'_le⟩,
    fun y hy => ?_, fun u hu1 hum y hy β => ?_⟩
  · have h0 := hdec b y (strip_val_neckKind hy) 0 (by omega)
    rw [norm_iteratedFDeriv_zero, hsqrt] at h0
    rw [hsqrt] at hc₀
    have hexp1 : Real.exp (-g.D.δ * r.distance y) ≤ 1 :=
      Real.exp_le_one_iff.mpr (by nlinarith [cylinderRegion_distance_nonneg_of_mem_strip r hy])
    calc ‖vu y‖ = ‖(vu y - c₀) + c₀‖ := by simp
      _ ≤ ‖vu y - c₀‖ + ‖c₀‖ := norm_add_le _ _
      _ ≤ C_n * Real.exp (-g.D.δ * r.distance y) * ‖u_x‖ + C_n * ‖u_x‖ := by linarith
      _ ≤ C_n * 1 * ‖u_x‖ + C_n * ‖u_x‖ := by nlinarith [mul_nonneg hCn0 (norm_nonneg u_x)]
      _ = 2 * C_n * ‖u_x‖ := by ring
  · rw [← partialWord_pi_apply r.isOpen_strip hvu_cd u hum y hy β]
    calc ‖partialWord u vu y β‖ ≤ ‖partialWord u vu y‖ := norm_le_pi_norm _ β
      _ = ‖partialWord u (fun z => vu z - c₀) y‖ := by rw [partialWord_sub_const_ps vu c₀ u hu1 y]
      _ ≤ ‖iteratedFDeriv ℝ u.length (fun z => vu z - c₀) y‖ :=
          norm_partialWord_le_iteratedFDeriv_ps r.isOpen_strip
            ((hvu_cd.sub contDiffOn_const).of_le (by exact_mod_cast hum)) hy
      _ ≤ C_n * Real.exp (-g.D.δ * r.distance y) * Real.sqrt (‖u_x‖ ^ 2) :=
          hdec b y (strip_val_neckKind hy) u.length (by omega)
      _ = C_n * ‖u_x‖ * Real.exp (-g.D.δ * r.distance y) := by rw [hsqrt]; ring

/-- Extract a single-coordinate `Fin 1 → ℝ` jet from a vector `HasCovJet`. -/
lemma coord_hasCovJet_of_vec {ι : Type} [Fintype ι] {U : Set PlaneCoord} (hU : IsOpen U) {k : ℕ}
    {f : PlaneCoord → ι → ℝ} {J : List (Fin 2) → PlaneCoord → ι → ℝ}
    (hJ : HasCovJet U 0 k f J) (β : ι) :
    HasCovJet U 0 k (fun y (_ : Fin 1) => f y β) (fun u y _ => J u y β) := by
  intro w
  induction w with
  | nil =>
    intro _
    filter_upwards [hJ [] (Nat.zero_le k)] with y hy; funext _; exact congrFun hy β
  | cons d w ih =>
    intro hlen
    have hstep := hJ (d :: w) hlen
    have hlen_w : w.length ≤ k := by simp only [List.length_cons] at hlen; omega
    rcases hstep with ⟨hprev, hcov_prev, hd_vec, hwd_vec, hgd_eq⟩
    have hprev_eq := chartWeakCovWord_zero_ae_unique hU w EventuallyEq.rfl hcov_prev (hJ w hlen_w)
    refine ⟨fun y _ => J w y β, ih hlen_w, fun y _ => J (d :: w) y β, fun _ => ?_,
      Eventually.of_forall fun _ => by simp⟩
    exact chartWeakDeriv_congr_right (hgd_eq.symm.mono fun x hx => by simpa using congrFun hx β)
      (chartWeakDeriv_congr_left (hprev_eq.mono fun x hx => by simpa using congrFun hx β) (hwd_vec β))

private lemma continuousAt_finset_sum_ps {α β : Type*} [TopologicalSpace α]
    {s : Finset β} {f : β → α → ℝ} {x : α} (h : ∀ i ∈ s, ContinuousAt (f i) x) :
    ContinuousAt (fun y => ∑ i ∈ s, f i y) x := by
  induction s using Finset.cons_induction with
  | empty => simpa using continuousAt_const
  | cons a s ha ih =>
    simp only [Finset.sum_cons]
    exact (h a (Finset.mem_cons_self a s)).add (ih fun i hi => h i (Finset.mem_cons_of_mem hi))

/-- Continuity on `valid` and periodicity on `neckKind` for `diffForm - w.form (D ζ)`. -/
lemma neckDiffSubD_cont_and_per {g : G I} {w : W g} (hg : g.Good) {p : g.D.P} (hp : p ∈ g.D.Ω)
    (hsp : w.SpacesAt p) (heq : w.EquationAt p)
    {ξ ζ : (w.f p).X}
    (hdom_ξ : ∀ᶠ t : ℝ in 𝓝 (0 : ℝ), ξ + t • ζ ∈ w.dom p)
    (hdom_0 : ∀ᶠ t : ℝ in 𝓝 (0 : ℝ), (0 : (w.f p).X) + t • ζ ∈ w.dom p)
    (j : Fin g.D.N) (b : Bool) (hb : p.1 j = 0 ∨ b = true)
    (hmem_K : ∀ y, valid (p.1 j) (y 1) →
      (flatPlane g p j b y, g.neckField p (w.fld p ξ) j b y) ∈ exp2Dom g j ∧
      (flatPlane g p j b y, (0 : I.R)) ∈ exp2Dom g j) :
    ContinuousOn (g.neckForm p (fun z v => diffForm w p ξ ζ z v - w.form p ((w.f p).D ζ) z v) j b)
      {y | valid (p.1 j) (y 1)} ∧
    IsPeriodicIn (neckKind g p j).region
      (g.neckForm p (fun z v => diffForm w p ξ ζ z v - w.form p ((w.f p).D ζ) z v) j b) := by
  letI : FiniteDimensional ℝ I.V := I.J.ac.finite
  haveI : T2Space I.V := t2Space_of_metric_ps
  haveI : T2Space I.R := t2Space_of_metric_ps
  have hk6 : 6 ≤ g.D.k := hg.1.2.2.2.2.2.2.2.2.1
  let r := (neckKind g p j).region
  let m : ℕ := g.D.k - 2
  let fp := flatPlane g p j b
  let v_ξ := g.neckField p (w.fld p ξ) j b
  let v_ζ := g.neckField p (w.fld p ζ) j b
  obtain ⟨ε, hε0, _, hfp_sm, _, _, _⟩ := flatPlane_smooth_and_decay hg hp j b hb
  have hUfp_open : IsOpen {y : PlaneCoord | -ε < y 1 ∧ (p.1 j = 0 ∨ y 1 < 6 * length (p.1 j) + ε)} := by
    by_cases ha : p.1 j = 0
    · have : {y : PlaneCoord | -ε < y 1 ∧ (p.1 j = 0 ∨ y 1 < 6 * length (p.1 j) + ε)} = {y | -ε < y 1} := by
        ext y; simp [ha]
      rw [this]; exact isOpen_lt continuous_const coord1_cont
    · have : {y : PlaneCoord | -ε < y 1 ∧ (p.1 j = 0 ∨ y 1 < 6 * length (p.1 j) + ε)} =
          {y | -ε < y 1} ∩ {y | y 1 < 6 * length (p.1 j) + ε} := by ext y; simp [ha]
      rw [this]; exact (isOpen_lt continuous_const coord1_cont).inter (isOpen_lt coord1_cont continuous_const)
  have hval_Ufp : ∀ y : PlaneCoord, valid (p.1 j) (y 1) →
      y ∈ {y : PlaneCoord | -ε < y 1 ∧ (p.1 j = 0 ∨ y 1 < 6 * length (p.1 j) + ε)} := fun y hy =>
    ⟨by linarith [hy.1], hy.2.imp id fun h => by linarith⟩
  constructor
  · rw [continuousOn_pi]
    rintro ⟨a, i⟩ y hy
    have heq_on : Set.EqOn
        (fun y' => g.neckForm p (fun z v => diffForm w p ξ ζ z v - w.form p ((w.f p).D ζ) z v) j b y' (a, i))
        (fun y' => dnform2SubZero g j (cst a) i (fp y') (v_ξ y') (v_ζ y')
          (fderiv ℝ fp y' (planeDir a)) (fderiv ℝ fp y' (planeDir (1 - a)))
          (fderiv ℝ v_ξ y' (planeDir a)) (fderiv ℝ v_ξ y' (planeDir (1 - a)))
          (fderiv ℝ v_ζ y' (planeDir a)) (fderiv ℝ v_ζ y' (planeDir (1 - a))))
        {y' | valid (p.1 j) (y' 1)} := fun y' hy' =>
      neckForm_diff_sub_D_eq hg hp hsp heq hdom_ξ hdom_0 j b hb hy' a i
    refine ContinuousWithinAt.congr ?_ heq_on (heq_on hy)
    have hfp_at : ContDiffAt ℝ ∞ fp y := hfp_sm.contDiffAt (hUfp_open.mem_nhds (hval_Ufp y hy))
    have hvξ_at : ContDiffAt ℝ (m : WithTop ℕ∞) v_ξ y := neckField_contDiffAt_valid hg hp (hsp.2.2.1 ξ) j b hb hy
    have hvζ_at : ContDiffAt ℝ (m : WithTop ℕ∞) v_ζ y := neckField_contDiffAt_valid hg hp (hsp.2.2.1 ζ) j b hb hy
    have hcoeff_c : ∀ {h : I.V × I.R → ℝ}, ContDiffOn ℝ ∞ h (exp2Dom g j) →
        ContinuousAt (fun y' => h (fp y', v_ξ y')) y := fun {h} hh =>
      ContinuousAt.comp (g := h) (hh.continuousOn.continuousAt ((exp2Dom_open hg j).mem_nhds (hmem_K y hy).1))
        (hfp_at.continuousAt.prod hvξ_at.continuousAt)
    have hcoeff0_c : ∀ {h : I.V × I.R → ℝ}, ContDiffOn ℝ ∞ h (exp2Dom g j) →
        ContinuousAt (fun y' => h (fp y', (0 : I.R))) y := fun {h} hh =>
      ContinuousAt.comp (g := h) (hh.continuousOn.continuousAt ((exp2Dom_open hg j).mem_nhds (hmem_K y hy).2))
        (hfp_at.continuousAt.prod continuousAt_const)
    have hfp_fd_c : ∀ d : Fin 2, ContinuousAt (fun y' => fderiv ℝ fp y' (planeDir d)) y := fun d =>
      (ContinuousLinearMap.apply ℝ I.V (planeDir d)).continuous.continuousAt.comp
        ((hfp_at.fderiv_right (m := 1) (by change ((1 + 1 : ℕ∞) : WithTop ℕ∞) ≤ ((⊤ : ℕ∞) : WithTop ℕ∞); exact WithTop.coe_le_coe.mpr le_top)).continuousAt)
    have hvξ_fd_c : ∀ d : Fin 2, ContinuousAt (fun y' => fderiv ℝ v_ξ y' (planeDir d)) y := fun d =>
      (ContinuousLinearMap.apply ℝ I.R (planeDir d)).continuous.continuousAt.comp
        ((hvξ_at.fderiv_right (m := 1) (by exact_mod_cast (show 1 + 1 ≤ m by omega))).continuousAt)
    have hvζ_fd_c : ∀ d : Fin 2, ContinuousAt (fun y' => fderiv ℝ v_ζ y' (planeDir d)) y := fun d =>
      (ContinuousLinearMap.apply ℝ I.R (planeDir d)).continuous.continuousAt.comp
        ((hvζ_at.fderiv_right (m := 1) (by exact_mod_cast (show 1 + 1 ≤ m by omega))).continuousAt)
    have hvζ_c : ∀ γ, ContinuousAt (fun y' => v_ζ y' γ) y := fun γ =>
      (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ => ℝ) γ).continuous.continuousAt.comp hvζ_at.continuousAt
    have hnf_c : Continuous (g.nodeFrame j).toLinearMap := LinearMap.continuous_of_finiteDimensional _
    have hdn_at : ContinuousAt (fun y' => dnform2SubZero g j (cst a) i (fp y') (v_ξ y') (v_ζ y')
          (fderiv ℝ fp y' (planeDir a)) (fderiv ℝ fp y' (planeDir (1 - a)))
          (fderiv ℝ v_ξ y' (planeDir a)) (fderiv ℝ v_ξ y' (planeDir (1 - a)))
          (fderiv ℝ v_ζ y' (planeDir a)) (fderiv ℝ v_ζ y' (planeDir (1 - a)))) y := by
      unfold dnform2SubZero
      refine (((((continuousAt_finset_sum_ps fun α _ => continuousAt_finset_sum_ps fun γ _ =>
          (((hcoeff_c (d2_smooth hg j (coeffU_smooth hg j i α) γ)).sub
            (hcoeff0_c (d2_smooth hg j (coeffU_smooth hg j i α) γ))).mul (hvζ_c γ)).mul
            (((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ => ℝ) α).continuous.comp hnf_c).continuousAt.comp
              (hfp_fd_c a))).add
        (continuousAt_finset_sum_ps fun β _ => continuousAt_finset_sum_ps fun γ _ =>
          ((hcoeff_c (d2_smooth hg j (coeffV_smooth hg j i β) γ)).mul (hvζ_c γ)).mul
            ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ => ℝ) β).continuous.continuousAt.comp
              (hvξ_fd_c a)))).add
        (continuousAt_finset_sum_ps fun α _ => continuousAt_finset_sum_ps fun γ _ =>
          (((hcoeff_c (d2_smooth hg j (coeffU'_smooth hg j (cst a) i α) γ)).sub
            (hcoeff0_c (d2_smooth hg j (coeffU'_smooth hg j (cst a) i α) γ))).mul (hvζ_c γ)).mul
            (((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ => ℝ) α).continuous.comp hnf_c).continuousAt.comp
              (hfp_fd_c (1 - a))))).add
        (continuousAt_finset_sum_ps fun β _ => continuousAt_finset_sum_ps fun γ _ =>
          ((hcoeff_c (d2_smooth hg j (coeffV'_smooth hg j (cst a) i β) γ)).mul (hvζ_c γ)).mul
            ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ => ℝ) β).continuous.continuousAt.comp
              (hvξ_fd_c (1 - a))))).add
        (continuousAt_finset_sum_ps fun β _ =>
          ((hcoeff_c (coeffV_smooth hg j i β)).sub (hcoeff0_c (coeffV_smooth hg j i β))).mul
            ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ => ℝ) β).continuous.continuousAt.comp
              (hvζ_fd_c a)))).add
        (continuousAt_finset_sum_ps fun β _ =>
          ((hcoeff_c (coeffV'_smooth hg j (cst a) i β)).sub (hcoeff0_c (coeffV'_smooth hg j (cst a) i β))).mul
            ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ => ℝ) β).continuous.continuousAt.comp
              (hvζ_fd_c (1 - a))))
    exact hdn_at.continuousWithinAt
  · filter_upwards [ae_restrict_mem r.isOpen_strip.measurableSet] with y hy
    have hshift_r : y + planeDir 0 ∈ r.strip := by
      by_cases ha : p.1 j = 0 <;>
        simpa [r, neckKind, ha, PieceKind.region, CylinderRegion.strip, planeDir,
          EuclideanSpace.single_apply] using hy
    have hy_val : valid (p.1 j) (y 1) := strip_val_neckKind hy
    have hy1_val : valid (p.1 j) ((y + planeDir 0) 1) := strip_val_neckKind hshift_r
    have hfp_p : fp (y + planeDir 0) = fp y := by simpa using flatPlane_add_int_valid hg hp j b hy_val 1
    have hvξ_p : v_ξ (y + planeDir 0) = v_ξ y := by
      simpa using neckField_add_int_wide hg hp (w.fld p ξ) j b (valid_mem_wide_pf hy_val) 1
    have hvζ_p : v_ζ (y + planeDir 0) = v_ζ y := by
      simpa using neckField_add_int_wide hg hp (w.fld p ζ) j b (valid_mem_wide_pf hy_val) 1
    have hfd_p : ∀ {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] (φ : PlaneCoord → E),
        (∀ z ∈ r.strip, φ (z + planeDir 0) = φ z) → fderiv ℝ φ (y + planeDir 0) = fderiv ℝ φ y := fun φ hφ => by
      have hev : (fun z => φ (z + planeDir 0)) =ᶠ[𝓝 y] φ := by
        filter_upwards [r.isOpen_strip.mem_nhds hy] with z hz using hφ z hz
      rw [← fderiv_comp_add_right (planeDir 0), hev.fderiv_eq]
    have hfp_fd_p := hfd_p (E := I.V) fp fun z hz => by
      simpa using flatPlane_add_int_valid hg hp j b (strip_val_neckKind hz) 1
    have hvξ_fd_p := hfd_p (E := I.R) v_ξ fun z hz => by
      simpa using neckField_add_int_wide hg hp (w.fld p ξ) j b (valid_mem_wide_pf (strip_val_neckKind hz)) 1
    have hvζ_fd_p := hfd_p (E := I.R) v_ζ fun z hz => by
      simpa using neckField_add_int_wide hg hp (w.fld p ζ) j b (valid_mem_wide_pf (strip_val_neckKind hz)) 1
    dsimp only [fp, v_ξ, v_ζ] at hfp_p hvξ_p hvζ_p hfp_fd_p hvξ_fd_p hvζ_fd_p
    funext ⟨a, i⟩
    rw [neckForm_diff_sub_D_eq hg hp hsp heq hdom_ξ hdom_0 j b hb hy1_val a i,
      neckForm_diff_sub_D_eq hg hp hsp heq hdom_ξ hdom_0 j b hb hy_val a i,
      hfp_p, hvξ_p, hvζ_p, hfp_fd_p, hvξ_fd_p, hvζ_fd_p]

end ImplicitAtlas.Impl.Full.GW.AtlasRegularity.GeometricFamily.Residual.Diff.Neck.Lip
