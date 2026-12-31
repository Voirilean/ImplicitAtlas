import ImplicitAtlas.Impl.Full.GW.AtlasRegularity.GeometricFamily.Fibres.Return.WeightedBounds
import ImplicitAtlas.Impl.Full.GW.AtlasRegularity.GeometricFamily.Fibres.Return.StripExt
import ImplicitAtlas.Impl.Full.GW.AtlasRegularity.GeometricFamily.Fibres.Return.SeamRefl
import ImplicitAtlas.Impl.Full.GW.AtlasRegularity.GeometricFamily.Fibres.Return.Pointwise

/-!
# Neck / End `W^{k-1,2}_δ` Estimate for `returnForm`

For each node `j : Fin g.D.N` and parameter `p ∈ g.D.Ω`:
- When `p.1 j = 0`, `g.u p (endPt p j b y) = g.u 0 (endPt 0 j b y)` on `{y | 0 ≤ y 1}`, so
  `g.neckForm 0 (returnForm p h) j b` coincides identically with `g.neckForm p h j b` on
  `{y | 0 ≤ y 1}`, giving `CylSq` with constant `C = 1`.
- When `a = p.1 j ≠ 0`, on `valid a (y 1)` we express `g.neckForm 0 (returnForm p h) j b` as
  a smooth cutoff-and-transport matrix `N_b(y)` times `src_b(y)` (where `src_true = g.neckForm p h j true`
  and `src_false y = g.neckForm p h j true (seam a y)`), bounded on compact `[0, 1] × [0, 6S]` and
  vanishing for `y 1 > 3S + 1`. Applying `SeamRefl.hasPieceNormSq_seam`,
  `WeightedBounds.hasWeightedNormSq_mat_mul`, and `StripExt.hasPieceNormSq_extZero` yields the
  uniform `CylSq` estimate on both ends `b = true, false`.
-/

noncomputable section
open scoped Manifold ContDiff BigOperators
open MeasureTheory Set Topology Filter
open ImplicitAtlas.Full ImplicitAtlas.Full.GW ImplicitAtlas.Full.GW.AtlasFamily
open ImplicitAtlas.Full.AN ImplicitAtlas.Full.EL ImplicitAtlas.Full.DM

namespace ImplicitAtlas.Impl.Full.GW.AtlasRegularity.GeometricFamily.Fibres.Return

section NeckEstimate

variable {I : Context} (g : G I)

/-! ### Helper: `HasPieceNormSq` congruence on a set containing `strip` and `period` -/

private lemma hasPieceNormSq_congr_on {ι : Type} [Fintype ι] {R : CylinderRegion} {k : ℕ}
    {δ r : ℝ} {f₁ f₂ : PlaneCoord → ι → ℝ}
    (hstrip : ∀ y ∈ R.strip, f₁ y = f₂ y)
    (hper : ∀ y ∈ R.period, f₁ y = f₂ y)
    (h : HasPieceNormSq R 0 k δ 0 f₁ r) :
    HasPieceNormSq R 0 k δ 0 f₂ r := by
  obtain ⟨J, hJ, hwn⟩ := h
  have hJ₂ : HasCovJet R.strip 0 k f₂ J := by
    have hcw : ∀ (w : List (Fin 2)) (g' : PlaneCoord → ι → ℝ),
        chartWeakCovWord R.strip 0 w f₁ g' → chartWeakCovWord R.strip 0 w f₂ g' := by
      intro w
      induction w with
      | nil =>
        intro g' h0
        filter_upwards [h0, ae_restrict_mem R.isOpen_strip.measurableSet] with y hy hys
        simpa [hstrip y hys] using hy
      | cons d w' ih =>
        rintro g' ⟨h', hw', hd'⟩
        exact ⟨h', ih h' hw', hd'⟩
    exact fun w hw => hcw w _ (hJ w hw)
  have hpj : ∀ y ∈ R.period, pieceJets 0 f₁ J y = pieceJets 0 f₂ J y := fun y hy => by
    ext m; cases m with
    | zero => simp [pieceJets, hper y hy]
    | succ m => rfl
  have hPm : MeasurableSet R.period := by
    have h0 : Continuous (fun y : PlaneCoord => y 0) := (EuclideanSpace.proj (0 : Fin 2)).continuous
    have h1 : Continuous (fun y : PlaneCoord => y 1) := (EuclideanSpace.proj (1 : Fin 2)).continuous
    cases R with
    | positive a =>
      exact (isClosed_le continuous_const h0).measurableSet.inter
        ((isOpen_lt h0 continuous_const).measurableSet.inter
          (isClosed_le continuous_const h1).measurableSet)
    | negative a =>
      exact (isClosed_le continuous_const h0).measurableSet.inter
        ((isOpen_lt h0 continuous_const).measurableSet.inter
          (isClosed_le h1 continuous_const).measurableSet)
    | finite a b =>
      exact (isClosed_le continuous_const h0).measurableSet.inter
        ((isOpen_lt h0 continuous_const).measurableSet.inter
          ((isClosed_le continuous_const h1).measurableSet.inter
            (isClosed_le h1 continuous_const).measurableSet))
  refine ⟨J, hJ₂, hwn.1.congr ((ae_restrict_mem hPm).mono fun y hy => by
    simp [weightedIntegrand, hpj y hy]), ?_⟩
  rw [hwn.2]
  congr 1
  exact setIntegral_congr_fun hPm fun y hy => by simp [weightedIntegrand, hpj y hy]

/-! ### Case 1: `p.1 j = 0` (nodal fibre, exact agreement on `{y | 0 ≤ y 1}`) -/

private lemma neckForm_return_eq_of_zero (hg : g.Good) {p : g.D.P} (hp : p ∈ g.D.Ω)
    {h : g.Form p} (hh : IsZeroOneForm g p h) (j : Fin g.D.N) (ha : p.1 j = 0)
    (b : Bool) {y : PlaneCoord} (hy : 0 ≤ y 1) :
    g.neckForm 0 (returnForm g hg p h) j b y = g.neckForm p h j b y := by
  have h0_mem : (0 : g.D.P) ∈ g.D.Ω := hg.1.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have hu_p := ((hg.2.2.2.2.1.2.2 p hp).2.2.2 j).2 b y ⟨hy, Or.inl ha⟩ |>.1
  have hu_0 := ((hg.2.2.2.2.1.2.2 0 h0_mem).2.2.2 j).2 b y ⟨hy, Or.inl rfl⟩ |>.1
  have hflat : g.flat p j b (y 1, y 0) = g.flat 0 j b (y 1, y 0) := by
    simp [G.flat, ha]
  have hu_eq : g.u p (g.c.endPt p j b y) = g.u 0 (g.c.endPt 0 j b y) := by
    rw [hu_p, hu_0, hflat]
  have hpt_id : ∀ v : I.V,
      g.tube.pt (g.u 0 (g.c.endPt 0 j b y)) (g.u 0 (g.c.endPt 0 j b y)) v = v := fun v =>
    (hg.2.2.2.1.2.2.2.2.2.1 _).2.2.2 v
  ext l
  simp only [G.neckForm, G.anchored]
  rw [returnForm_cyl g hg hp hh j b y hy]
  rw [cylEval_deriv g hg p h j b y hy (planeDir l.1)]
  simp only [ha, ne_eq, not_true_eq_false, false_and, ite_false, ite_true, hu_eq, hpt_id]

/-! ### Case 2: `p.1 j ≠ 0` (smooth neck, transport + cutoff matrix + seam reflection) -/

/-- `g.neckForm p h j false y = -(g.neckForm p h j true (seam (p.1 j) y))` on `wide (p.1 j)`. -/
private lemma neckForm_false_eq_neg_seam (hg : g.Good) {p : g.D.P} (hp : p ∈ g.D.Ω)
    {h : g.Form p} (hh : IsZeroOneForm g p h) (j : Fin g.D.N) (ha : p.1 j ≠ 0)
    {y : PlaneCoord} (hy : y ∈ wide (p.1 j)) :
    g.neckForm p h j false y = -(g.neckForm p h j true (seam (p.1 j) y)) := by
  set a := p.1 j
  set S := length a
  have hcyl_sm : ContMDiffOn 𝓘(ℝ, PlaneCoord) 𝓘(ℝ, ℂ) ∞ (g.c.cyl p j true) (wide a) :=
    (((hg.2.2.1.2 p hp).2.2 j).2.2.2 true).1
  have hwide_open : IsOpen (wide a) := by
    have : wide a = {x : PlaneCoord | -(1 : ℝ) / 4 < x 1 ∧ x 1 < 6 * S + 1 / 4} := by
      ext x; simp [wide, a, S, ha]
    rw [this]
    exact (isOpen_lt continuous_const (EuclideanSpace.proj (1 : Fin 2)).continuous).inter
      (isOpen_lt (EuclideanSpace.proj (1 : Fin 2)).continuous continuous_const)
  have hseam_mem : ∀ x ∈ wide a, seam a x ∈ wide a := fun x hx => by
    have h1 : (seam a x) 1 = 6 * S - x 1 := by simp [seam, plane, S]
    rcases hx with ⟨hlo, hhi⟩
    rcases hhi with h0 | hlt
    · exact absurd h0 ha
    · exact ⟨by linarith, Or.inr (by linarith)⟩
  have hcyl_ev : g.c.cyl p j false =ᶠ[𝓝 y] (fun x => g.c.cyl p j true (seam a x)) := by
    filter_upwards [hwide_open.mem_nhds hy] with x hx
    exact ((((hg.2.2.1.2 p hp).2.2 j).2.2.2 false).2 x hx).2.2.2.2 ha
  have hcyl_eq : g.c.cyl p j false y = g.c.cyl p j true (seam a y) := hcyl_ev.self_of_nhds
  have hend_eq : g.c.endPt p j false y = g.c.endPt p j true (seam a y) :=
    congrArg (g.D.norm p).ν hcyl_eq
  have hmd1 : MDifferentiableAt 𝓘(ℝ, PlaneCoord) 𝓘(ℝ, ℂ) (g.c.cyl p j true) (seam a y) :=
    (hcyl_sm.contMDiffAt (hwide_open.mem_nhds (hseam_mem y hy))).mdifferentiableAt (by simp)
  have hseam_eq : seam a = fun x => plane (6 * S) (twist a) - x := funext (seam_eq_sub a)
  have hmd_s : MDifferentiableAt 𝓘(ℝ, PlaneCoord) 𝓘(ℝ, PlaneCoord) (seam a) y := by
    rw [hseam_eq]
    exact ((contDiff_const (n := ∞)).sub contDiff_id).contMDiff.contMDiffAt.mdifferentiableAt (by simp)
  have hd_s : mfderiv 𝓘(ℝ, PlaneCoord) 𝓘(ℝ, PlaneCoord) (seam a) y =
      -ContinuousLinearMap.id ℝ PlaneCoord := by
    rw [mfderiv_eq_fderiv, hseam_eq]
    simpa using ((hasFDerivAt_const (𝕜 := ℝ) (plane (6 * S) (twist a)) y).sub
      (hasFDerivAt_id (𝕜 := ℝ) y)).fderiv
  have hd_eq : ∀ v : PlaneCoord,
      g.deriv p (g.c.cyl p j false) y v = -(g.deriv p (g.c.cyl p j true) (seam a y) v) := fun v => by
    have hcomp := mfderiv_comp y hmd1 hmd_s
    simp only [G.deriv]
    rw [hcyl_ev.mfderiv_eq]
    change (mfderiv 𝓘(ℝ, PlaneCoord) 𝓘(ℝ, ℂ) (g.c.cyl p j true ∘ seam a) y) v = _
    rw [hcomp, hd_s]
    exact map_neg (mfderiv 𝓘(ℝ, PlaneCoord) 𝓘(ℝ, ℂ) (g.c.cyl p j true) (seam a y)) v
  ext l
  simp only [G.neckForm, G.anchored, Pi.neg_apply, hcyl_eq, hend_eq, hd_eq]
  have hneg : h (g.c.cyl p j true (seam a y))
      (-(g.deriv p (g.c.cyl p j true) (seam a y) (planeDir l.1))) =
      -(h (g.c.cyl p j true (seam a y)) (g.deriv p (g.c.cyl p j true) (seam a y) (planeDir l.1))) := by
    simpa [neg_one_smul] using IsZeroOneForm.map_smul g hh (g.c.cyl p j true (seam a y)) (-1 : ℝ)
      (g.deriv p (g.c.cyl p j true) (seam a y) (planeDir l.1))
  rw [hneg, map_neg, map_neg]; rfl

/-- The linear transport operator `I.R →ₗ[ℝ] I.R` along the triple loop
`node j → u_p(y) → u_0(y) → node j`. -/
def neckTransport (p : g.D.P) (j : Fin g.D.N) (b : Bool) (y : PlaneCoord) : I.R →ₗ[ℝ] I.R :=
  let u0 := g.u 0 (g.c.endPt 0 j b y)
  let up := g.u p (g.c.endPt p j b y)
  (g.nodeFrame j).toLinearMap.comp
    ((g.tube.pt u0 (g.node j)).toLinearMap.comp
      ((g.tube.pt up u0).toLinearMap.comp
        ((g.tube.pt (g.node j) up).toLinearMap.comp (g.nodeFrame j).symm.toLinearMap)))

/-- The matrix multiplying `src_b` to produce `g.neckForm 0 (returnForm p h) j b` on `valid a`. -/
def neckMat (p : g.D.P) (j : Fin g.D.N) (b : Bool) (y : PlaneCoord)
    (l₁ l₂ : Fin 2 × G.UnitFrame (I := I)) : ℝ :=
  if l₁.1 = l₂.1 then
    (if b then (1 : ℝ) else -1) * g.cut.b (y 1 - 3 * length (p.1 j)) *
      neckTransport g p j b y (Pi.single l₂.2 1) l₁.2
  else 0

private lemma neckForm_return_eq_matMul (hg : g.Good) {p : g.D.P} (hp : p ∈ g.D.Ω)
    {h : g.Form p} (hh : IsZeroOneForm g p h) (j : Fin g.D.N) (ha : p.1 j ≠ 0)
    (b : Bool) {y : PlaneCoord} (hy : valid (p.1 j) (y 1)) (l : Fin 2 × G.UnitFrame (I := I)) :
    g.neckForm 0 (returnForm g hg p h) j b y l =
      ∑ l' : Fin 2 × G.UnitFrame (I := I), neckMat g p j b y l l' *
        (if b then g.neckForm p h j true y l' else g.neckForm p h j true (seam (p.1 j) y) l') := by
  have hy0 : 0 ≤ y 1 := hy.1
  have hy6 : y 1 ≤ 6 * length (p.1 j) := by
    rcases hy.2 with h0 | hle
    · exact absurd h0 ha
    · exact hle
  have hnot_gt : ¬ (6 * length (p.1 j) < y 1) := not_lt.mpr hy6
  have hyw : y ∈ wide (p.1 j) := ⟨by linarith, Or.inr (by linarith)⟩
  set u0 := g.u 0 (g.c.endPt 0 j b y)
  set up := g.u p (g.c.endPt p j b y)
  have hsrc_p : (⟨g.node j, g.flat p j b (y 1, y 0)⟩ : I.TX) ∈ g.tube.source :=
    ((hg.2.2.2.2.1.2.2 p hp).2.2.2 j).2 b y hy |>.2.1
  have hup_exp : up = g.tube.exp (g.node j) (g.flat p j b (y 1, y 0)) :=
    ((hg.2.2.2.2.1.2.2 p hp).2.2.2 j).2 b y hy |>.1
  have htar_np : (g.node j, up) ∈ g.tube.target := by
    rw [hup_exp]; exact (hg.2.2.2.1.2.2.2.2.2.2.1 _ hsrc_p).1
  have htar_pn : (up, g.node j) ∈ g.tube.target :=
    (hg.2.2.2.1.2.2.2.2.2.2.2 _ _ htar_np).1
  have hpt_cancel : ∀ v : I.V, g.tube.pt (g.node j) up (g.tube.pt up (g.node j) v) = v := fun v =>
    ((hg.2.2.2.1.2.2.2.2.2.2.2 _ _ htar_pn).2.2.2 v).1
  -- Expand LHS via `returnForm_cyl` and `cylEval_deriv`
  set v_vec : I.V := h (g.c.cyl p j b y) (g.deriv p (g.c.cyl p j b) y (planeDir l.1))
  have hlhs : g.neckForm 0 (returnForm g hg p h) j b y l =
      g.cut.b (y 1 - 3 * length (p.1 j)) *
        neckTransport g p j b y (g.nodeFrame j (g.tube.pt up (g.node j) v_vec)) l.2 := by
    simp only [G.neckForm, G.anchored]
    rw [returnForm_cyl g hg hp hh j b y hy0, cylEval_deriv g hg p h j b y hy0 (planeDir l.1)]
    simp only [ha, hnot_gt, and_false, ite_false, _root_.map_smul, Pi.smul_apply, smul_eq_mul]
    congr 1
    simp only [neckTransport, LinearMap.comp_apply, LinearEquiv.coe_toLinearMap,
      LinearEquiv.symm_apply_apply, hpt_cancel, u0, up, v_vec]
  -- Expand `neckTransport ... w l.2 = ∑ μ, neckTransport ... (Pi.single μ 1) l.2 * w μ`
  have hlin_expand : ∀ w : I.R,
      neckTransport g p j b y w l.2 =
        ∑ μ : G.UnitFrame (I := I), neckTransport g p j b y (Pi.single μ 1) l.2 * w μ := fun w => by
    have hw : w = ∑ μ : G.UnitFrame (I := I), w μ • (Pi.single μ (1 : ℝ) : G.UnitFrame (I := I) → ℝ) := by
      ext ν; simp [Finset.sum_apply, Pi.single_apply]
    conv_lhs => rw [hw, map_sum]
    simp only [Finset.sum_apply, _root_.map_smul, Pi.smul_apply, smul_eq_mul, mul_comm]
  rw [hlhs, hlin_expand, Finset.mul_sum, Fintype.sum_prod_type]
  have hsum_d : ∀ d : Fin 2,
      (∑ μ : G.UnitFrame (I := I), neckMat g p j b y l (d, μ) *
        (if b then g.neckForm p h j true y (d, μ) else g.neckForm p h j true (seam (p.1 j) y) (d, μ))) =
      if l.1 = d then
        ∑ μ : G.UnitFrame (I := I),
          (if b then (1 : ℝ) else -1) * g.cut.b (y 1 - 3 * length (p.1 j)) *
            neckTransport g p j b y (Pi.single μ 1) l.2 *
            (if b then g.neckForm p h j true y (d, μ) else g.neckForm p h j true (seam (p.1 j) y) (d, μ))
      else 0 := fun d => by
    by_cases hd : l.1 = d
    · simp only [hd, ite_true, neckMat]
    · simp only [hd, ite_false, neckMat, zero_mul, Finset.sum_const_zero]
  simp_rw [hsum_d, Finset.sum_ite_eq, Finset.mem_univ, ite_true]
  refine Finset.sum_congr rfl fun μ _ => ?_
  have hw_eq : g.nodeFrame j (g.tube.pt up (g.node j) v_vec) μ =
      (if b then (1 : ℝ) else -1) *
        (if b then g.neckForm p h j true y (l.1, μ)
         else g.neckForm p h j true (seam (p.1 j) y) (l.1, μ)) := by
    cases b with
    | true => simp [G.neckForm, G.anchored, up, v_vec]
    | false =>
      have hneg := congrFun (neckForm_false_eq_neg_seam g hg hp hh j ha hyw) (l.1, μ)
      simp only [G.neckForm, G.anchored, Pi.neg_apply, up, v_vec, Bool.false_eq_true,
        ite_false] at hneg ⊢
      rw [hneg]; ring
  rw [hw_eq]; ring

/-- Smoothness of `y ↦ neckTransport g p j b y v μ` on an open neighborhood of `{y | valid a (y 1)}`. -/
private lemma neckTransport_contDiffOn_valid (hg : g.Good) {p : g.D.P} (hp : p ∈ g.D.Ω)
    (j : Fin g.D.N) (ha : p.1 j ≠ 0) (b : Bool) :
    ∃ V : Set PlaneCoord, IsOpen V ∧ {y : PlaneCoord | valid (p.1 j) (y 1)} ⊆ V ∧
      ∀ v : I.R, ∀ μ : G.UnitFrame (I := I),
        ContDiffOn ℝ ∞ (fun y => neckTransport g p j b y v μ) V := by
  letI := I.J.ac.manifold
  have h0_mem : (0 : g.D.P) ∈ g.D.Ω := hg.1.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  set a := p.1 j
  set S := length a
  set u0 : PlaneCoord → I.X := fun y => g.u 0 (g.c.endPt 0 j b y)
  set up : PlaneCoord → I.X := fun y => g.u p (g.c.endPt p j b y)
  have hwide_open : IsOpen (wide a) := by
    have : wide a = {x : PlaneCoord | -(1 : ℝ) / 4 < x 1 ∧ x 1 < 6 * S + 1 / 4} := by
      ext x; simp [wide, a, S, ha]
    rw [this]
    exact (isOpen_lt continuous_const (EuclideanSpace.proj (1 : Fin 2)).continuous).inter
      (isOpen_lt (EuclideanSpace.proj (1 : Fin 2)).continuous continuous_const)
  have hwide_sub0 : wide a ⊆ wide 0 := fun y hy => ⟨hy.1, Or.inl rfl⟩
  have hu0_sm : ContMDiffOn 𝓘(ℝ, PlaneCoord) 𝓘(ℝ, I.V) ∞ u0 (wide a) :=
    ((hg.2.2.2.2.1.2.2 0 h0_mem).1.comp_contMDiffOn
      (((hg.2.2.1.2 0 h0_mem).2.2 j).2.2.2 b).1).mono hwide_sub0
  have hup_sm : ContMDiffOn 𝓘(ℝ, PlaneCoord) 𝓘(ℝ, I.V) ∞ up (wide a) :=
    (hg.2.2.2.2.1.2.2 p hp).1.comp_contMDiffOn (((hg.2.2.1.2 p hp).2.2 j).2.2.2 b).1
  set V : Set PlaneCoord :=
    wide a ∩ {y | (g.node j, up y) ∈ g.tube.target ∧ (up y, u0 y) ∈ g.tube.target ∧
      (u0 y, g.node j) ∈ g.tube.target}
  have htar_open : IsOpen g.tube.target := hg.2.2.2.1.2.1
  have hV_open : IsOpen V := by
    rw [isOpen_iff_mem_nhds]
    intro y hy
    have hcu0 : ContinuousAt u0 y := (hu0_sm.contMDiffAt (hwide_open.mem_nhds hy.1)).continuousAt
    have hcup : ContinuousAt up y := (hup_sm.contMDiffAt (hwide_open.mem_nhds hy.1)).continuousAt
    have h1 : ∀ᶠ x in 𝓝 y, (g.node j, up x) ∈ g.tube.target :=
      (continuousAt_const.prod_mk hcup).eventually
        (by rw [← nhds_prod_eq]; exact htar_open.mem_nhds hy.2.1)
    have h2 : ∀ᶠ x in 𝓝 y, (up x, u0 x) ∈ g.tube.target :=
      (hcup.prod_mk hcu0).eventually
        (by rw [← nhds_prod_eq]; exact htar_open.mem_nhds hy.2.2.1)
    have h3 : ∀ᶠ x in 𝓝 y, (u0 x, g.node j) ∈ g.tube.target :=
      (hcu0.prod_mk continuousAt_const).eventually
        (by rw [← nhds_prod_eq]; exact htar_open.mem_nhds hy.2.2.2)
    filter_upwards [hwide_open.mem_nhds hy.1, h1, h2, h3] with x hx h1x h2x h3x
    exact ⟨hx, h1x, h2x, h3x⟩
  have hvalid_sub : {y : PlaneCoord | valid a (y 1)} ⊆ V := by
    intro y hy
    have hy6 : y 1 ≤ 6 * S := by
      rcases hy.2 with h0 | hle
      · exact absurd h0 ha
      · exact hle
    have hyw : y ∈ wide a := ⟨by linarith [hy.1], Or.inr (by linarith)⟩
    have hgp := ((hg.2.2.2.2.1.2.2 p hp).2.2.2 j).2 b y hy
    have hg0 := ((hg.2.2.2.2.1.2.2 0 h0_mem).2.2.2 j).2 b y ⟨hy.1, Or.inl rfl⟩
    have h1 : (g.node j, up y) ∈ g.tube.target := by
      change (g.node j, g.u p (g.c.endPt p j b y)) ∈ g.tube.target
      rw [hgp.1]; exact (hg.2.2.2.1.2.2.2.2.2.2.1 _ hgp.2.1).1
    have h2 : (up y, u0 y) ∈ g.tube.target :=
      (hg.2.2.2.1.2.2.2.2.2.2.2 _ _ hgp.2.2).1
    have h3 : (u0 y, g.node j) ∈ g.tube.target := by
      have h0n : (g.node j, u0 y) ∈ g.tube.target := by
        change (g.node j, g.u 0 (g.c.endPt 0 j b y)) ∈ g.tube.target
        rw [hg0.1]; exact (hg.2.2.2.1.2.2.2.2.2.2.1 _ hg0.2.1).1
      exact (hg.2.2.2.1.2.2.2.2.2.2.2 _ _ h0n).1
    exact ⟨hyw, h1, h2, h3⟩
  refine ⟨V, hV_open, hvalid_sub, fun v μ => ?_⟩
  have hpt_sm : ContMDiffOn (𝓘(ℝ, I.V).tangent.prod 𝓘(ℝ, I.V)) 𝓘(ℝ, I.V).tangent ∞
      (fun t : I.TX × I.X => (⟨t.2, g.tube.pt t.1.1 t.2 t.1.2⟩ : I.TX))
      {t | (t.1.1, t.2) ∈ g.tube.target} := hg.2.2.2.1.2.2.2.2.1
  letI := I.J.ac.finite
  set v₀ : I.V := (g.nodeFrame j).symm v
  set s1 : PlaneCoord → I.TX := fun y => ⟨up y, g.tube.pt (g.node j) (up y) v₀⟩
  set s2 : PlaneCoord → I.TX := fun y => ⟨u0 y, g.tube.pt (up y) (u0 y) (s1 y).2⟩
  set s3 : PlaneCoord → I.TX := fun y => ⟨g.node j, g.tube.pt (u0 y) (g.node j) (s2 y).2⟩
  have hs1 : ContMDiffOn 𝓘(ℝ, PlaneCoord) 𝓘(ℝ, I.V).tangent ∞ s1 V :=
    hpt_sm.comp ((contMDiffOn_const (c := (⟨g.node j, v₀⟩ : I.TX))).prod_mk
      (hup_sm.mono fun _ hy => hy.1)) fun _ hy => hy.2.1
  have hs2 : ContMDiffOn 𝓘(ℝ, PlaneCoord) 𝓘(ℝ, I.V).tangent ∞ s2 V :=
    hpt_sm.comp (hs1.prod_mk (hu0_sm.mono fun _ hy => hy.1)) fun _ hy => hy.2.2.1
  have hs3 : ContMDiffOn 𝓘(ℝ, PlaneCoord) 𝓘(ℝ, I.V).tangent ∞ s3 V :=
    hpt_sm.comp (hs2.prod_mk (contMDiffOn_const (c := g.node j))) fun _ hy => hy.2.2.2
  -- Extract smoothness of the fiber coordinate at the constant basepoint `g.node j`
  intro y₀ hy₀
  refine ContDiffAt.contDiffWithinAt ?_
  have hs3_at := hs3.contMDiffAt (hV_open.mem_nhds hy₀)
  have hchart_cd : ContDiffAt ℝ ∞
      (fun y => (extChartAt 𝓘(ℝ, I.V).tangent (s3 y₀) (s3 y)).2) y₀ := by
    have h1 := (contMDiffAt_iff.mp hs3_at).2
    have h2 : ContDiffAt ℝ ∞ (fun y => extChartAt 𝓘(ℝ, I.V).tangent (s3 y₀) (s3 y)) y₀ := by
      simpa [writtenInExtChartAt, extChartAt, modelWithCornersSelf_coe, range_id,
        contDiffWithinAt_univ, Function.comp_def] using h1
    exact contDiffAt_snd.comp y₀ h2
  set e := trivializationAt I.V (TangentSpace 𝓘(ℝ, I.V)) (g.node j)
  let L : I.V →L[ℝ] I.V := e.symmL ℝ (g.node j)
  have heq_snd : ∀ y, L (extChartAt 𝓘(ℝ, I.V).tangent (s3 y₀) (s3 y)).2 = ((s3 y).2 : I.V) := fun y => by
    have h1 : (extChartAt 𝓘(ℝ, I.V).tangent (s3 y₀) (s3 y)).2 =
        (e ⟨g.node j, (s3 y).2⟩).2 := rfl
    rw [h1]
    exact e.symm_apply_apply_mk (mem_baseSet_trivializationAt I.V (TangentSpace 𝓘(ℝ, I.V)) (g.node j)) (s3 y).2
  have hw_cd : ContDiffAt ℝ ∞ (fun y => ((s3 y).2 : I.V)) y₀ :=
    (L.contDiff.contDiffAt.comp y₀ hchart_cd).congr_of_eventuallyEq
      (Filter.Eventually.of_forall fun y => (heq_snd y).symm)
  let hlin : I.V →L[ℝ] ℝ :=
    ((ContinuousLinearMap.proj (R := ℝ) μ).comp
      (g.nodeFrame j).toLinearMap.toContinuousLinearMap)
  have hlin_eq : ∀ y, hlin ((s3 y).2 : I.V) = neckTransport g p j b y v μ := fun y => by
    simp only [hlin, ContinuousLinearMap.comp_apply, ContinuousLinearMap.proj_apply,
      LinearMap.coe_toContinuousLinearMap', LinearEquiv.coe_coe, s3, s2, s1, v₀, u0, up,
      neckTransport, LinearMap.comp_apply]
  exact (hlin.contDiff.contDiffAt.comp y₀ hw_cd).congr_of_eventuallyEq
    (Filter.Eventually.of_forall fun y => (hlin_eq y).symm)

/-- Main neck/end `CylSq` estimate for each node `j : Fin g.D.N`. -/
theorem neckForm_return_cylSq (hg : g.Good) {p : g.D.P} (hp : p ∈ g.D.Ω)
    (j : Fin g.D.N) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ {h : g.Form p} (hh : IsZeroOneForm g p h) {r : ℝ},
      CylSq false (g.D.k - 1) g.D.δ (p.1 j) (g.neckForm p h j) 0 r →
      ∃ r₀, CylSq false (g.D.k - 1) g.D.δ 0 (g.neckForm 0 (returnForm g hg p h) j) 0 r₀ ∧
        r₀ ≤ C * r := by
  letI := I.J.ac.finite
  set a := p.1 j
  set k := g.D.k - 1
  by_cases ha : a = 0
  · refine ⟨1, zero_le_one, fun {h} hh {r} hcyl => ?_⟩
    simp only [CylSq, ha, ite_true, Bool.false_eq_true, ite_false] at hcyl ⊢
    obtain ⟨x, y, ⟨hcx, hpx, _, hnx⟩, ⟨hcy, hpy, _, hny⟩, rfl⟩ := hcyl
    have heq : ∀ b : Bool, ∀ z : PlaneCoord, 0 ≤ z 1 →
        g.neckForm 0 (returnForm g hg p h) j b z = g.neckForm p h j b z :=
      fun b z hz => neckForm_return_eq_of_zero g hg hp hh j ha b hz
    have hpiece : ∀ (b : Bool) (s : ℝ),
        ContinuousOn (g.neckForm p h j b) {z | valid 0 (z 1)} →
        IsPeriodicIn (CylinderRegion.positive 0) (g.neckForm p h j b) →
        HasPieceNormSq (CylinderRegion.positive 0) 0 k g.D.δ 0 (g.neckForm p h j b) s →
        ContinuousOn (g.neckForm 0 (returnForm g hg p h) j b) {z | valid 0 (z 1)} ∧
        IsPeriodicIn (CylinderRegion.positive 0) (g.neckForm 0 (returnForm g hg p h) j b) ∧
        True ∧
        HasPieceNormSq (CylinderRegion.positive 0) 0 k g.D.δ 0
          (g.neckForm 0 (returnForm g hg p h) j b) s := by
      intro b s hc hper hn
      refine ⟨hc.congr fun z hz => heq b z hz.1, ?_, trivial,
        hasPieceNormSq_congr_on (fun z hz => (heq b z (le_of_lt hz)).symm)
          (fun z hz => (heq b z hz.2.2).symm) hn⟩
      filter_upwards [hper, ae_restrict_mem (CylinderRegion.positive 0).isOpen_strip.measurableSet]
        with z hzp hz
      have h1 : (z + planeDir 0) 1 = z 1 := by simp [planeDir, EuclideanSpace.single_apply]
      rw [heq b (z + planeDir 0) (by rw [h1]; exact le_of_lt hz), heq b z (le_of_lt hz)]
      exact hzp
    refine ⟨x + y, ⟨x, y, hpiece true x hcx hpx hnx, hpiece false y hcy hpy hny, rfl⟩, ?_⟩
    linarith
  · -- Case `a ≠ 0`
    set S := length a
    have hS : 4 < S := ((hg.2.2.1.2 p hp).2.2 j).1 ha
    have hV_ex : ∀ b : Bool, ∃ V : Set PlaneCoord, IsOpen V ∧
        {y : PlaneCoord | valid a (y 1)} ⊆ V ∧
        ∀ l₁ l₂, ContDiffOn ℝ ∞ (fun y => neckMat g p j b y l₁ l₂) V := fun b => by
      obtain ⟨V, hVo, hVsub, hT⟩ := neckTransport_contDiffOn_valid g hg hp j ha b
      refine ⟨V, hVo, hVsub, fun l₁ l₂ => ?_⟩
      simp only [neckMat]
      by_cases hd : l₁.1 = l₂.1
      · simp only [hd, ite_true]
        have hcut_cd : ContDiffOn ℝ ∞ (fun y : PlaneCoord => g.cut.b (y 1 - 3 * S)) V :=
          (g.cut.smooth.comp (((EuclideanSpace.proj (1 : Fin 2)).contDiff).sub
            contDiff_const)).contDiffOn
        exact (contDiffOn_const.mul hcut_cd).mul (hT (Pi.single l₂.2 1) l₁.2)
      · simp only [hd, ite_false]; exact contDiffOn_const
    -- Compact rectangle `[0, 1] × [0, 6S]` inside `{y | valid a (y 1)}`
    set K : Set PlaneCoord := {y | 0 ≤ y 0 ∧ y 0 ≤ 1 ∧ 0 ≤ y 1 ∧ y 1 ≤ 6 * S}
    have hK_compact : IsCompact K := by
      let e : PlaneCoord ≃ₜ ℝ × ℝ :=
        (EuclideanSpace.equiv (Fin 2) ℝ).toHomeomorph.trans
          { toFun := fun f => (f 0, f 1)
            invFun := fun p => ![p.1, p.2]
            left_inv := fun f => by ext i; fin_cases i <;> rfl
            right_inv := fun ⟨_, _⟩ => rfl
            continuous_toFun := (continuous_apply 0).prod_mk (continuous_apply 1)
            continuous_invFun := continuous_pi fun i => by
              fin_cases i
              · exact continuous_fst
              · exact continuous_snd }
      have hK_eq : K = e ⁻¹' (Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) (6 * S)) := by
        ext y
        simp only [K, e, mem_preimage, mem_prod, mem_Icc, mem_setOf_eq, and_assoc]
        rfl
      rw [hK_eq]
      exact e.isCompact_preimage.mpr (isCompact_Icc.prod isCompact_Icc)
    have hK_sub_val : K ⊆ {y | valid a (y 1)} := fun y hy => ⟨hy.2.2.1, Or.inr hy.2.2.2⟩
    have hP1_sub_K : (CylinderRegion.finite 0 (6 * S)).period ⊆ K := fun y hy =>
      ⟨hy.1, le_of_lt hy.2.1, hy.2.2.1, hy.2.2.2⟩
    -- Obtain uniform derivative bound `B_b` for each `b : Bool`
    have hB_each : ∀ b : Bool, ∃ V : Set PlaneCoord, IsOpen V ∧
        {y : PlaneCoord | valid a (y 1)} ⊆ V ∧
        (∀ l₁ l₂, ContDiffOn ℝ ∞ (fun y => neckMat g p j b y l₁ l₂) V) ∧
        ∃ B : ℝ, 0 ≤ B ∧ ∀ l₁ l₂ (w : List (Fin 2)), w.length ≤ k →
          ∀ y ∈ (CylinderRegion.finite 0 (6 * S)).period,
            |iterDir w (fun z => neckMat g p j b z l₁ l₂) y| ≤ B := by
      intro b
      obtain ⟨V, hVo, hVsub, hM_cd⟩ := hV_ex b
      have hK_sub_V : K ⊆ V := hK_sub_val.trans hVsub
      let idxType := (Fin 2 × G.UnitFrame (I := I)) × (Fin 2 × G.UnitFrame (I := I)) ×
        Σ m : Fin (k + 1), (Fin m.1 → Fin 2)
      have hsingle : ∀ l₁ l₂ (w : List (Fin 2)),
          ∃ B : ℝ, 0 ≤ B ∧ ∀ y ∈ K, |iterDir w (fun z => neckMat g p j b z l₁ l₂) y| ≤ B := by
        intro l₁ l₂ w
        have hcont := ((iterDir_contDiffOn hVo (hM_cd l₁ l₂) w).continuousOn.mono hK_sub_V).abs
        obtain ⟨B, hB⟩ := hK_compact.exists_bound_of_continuousOn hcont
        refine ⟨max 0 B, le_max_left _ _, fun y hy => ?_⟩
        have := hB y hy; rw [Real.norm_eq_abs, abs_abs] at this
        exact this.trans (le_max_right _ _)
      choose B_fn hB_nn hB_le using fun (q : idxType) =>
        hsingle q.1 q.2.1 (List.ofFn q.2.2.2)
      refine ⟨V, hVo, hVsub, hM_cd, ∑ q : idxType, B_fn q,
        Finset.sum_nonneg fun q _ => hB_nn q, fun l₁ l₂ w hw y hy => ?_⟩
      let q : idxType := (l₁, l₂, ⟨⟨w.length, Nat.lt_succ_of_le hw⟩, fun idx => w[idx.1]⟩)
      have hofFn : List.ofFn q.2.2.2 = w := by
        apply List.ext_getElem (by simp [q]); intro n hn1 hn2; simp [q]
      calc |iterDir w (fun z => neckMat g p j b z l₁ l₂) y|
          = |iterDir (List.ofFn q.2.2.2) (fun z => neckMat g p j b z l₁ l₂) y| := by rw [hofFn]
        _ ≤ B_fn q := hB_le q y (hP1_sub_K hy)
        _ ≤ ∑ q' : idxType, B_fn q' :=
          Finset.single_le_sum (fun q' _ => hB_nn q') (Finset.mem_univ q)
    choose V_b hVo_b hVsub_b hM_cd_b B_b hB_nn_b hMB_b using hB_each
    set C_b : Bool → ℝ := fun b =>
      Real.exp (4 * |g.D.δ|) *
        matMulConst (Fintype.card (Fin 2 × G.UnitFrame (I := I))) k (B_b b)
    refine ⟨C_b true + C_b false, by
      have : ∀ b, 0 ≤ C_b b := fun b => mul_nonneg (Real.exp_pos _).le (matMulConst_nonneg _ _ _)
      linarith [this true, this false], fun {h} hh {r} hcyl => ?_⟩
    simp only [CylSq, ha, ite_false, Bool.false_eq_true, ite_true] at hcyl ⊢
    obtain ⟨c, hc_true, hper_true, rfl, hnorm_true⟩ := hcyl
    -- Build the estimate for each end `b : Bool`
    have hend : ∀ b : Bool, ∃ s : ℝ,
        (ContinuousOn (g.neckForm 0 (returnForm g hg p h) j b) {y | valid 0 (y 1)} ∧
         IsPeriodicIn (CylinderRegion.positive 0) (g.neckForm 0 (returnForm g hg p h) j b) ∧
         True ∧
         HasPieceNormSq (CylinderRegion.positive 0) 0 k g.D.δ 0
           (g.neckForm 0 (returnForm g hg p h) j b) s) ∧
        s ≤ C_b b * r := by
      intro b
      set src : PlaneCoord → (Fin 2 × G.UnitFrame (I := I)) → ℝ :=
        fun y => if b then g.neckForm p h j true y else g.neckForm p h j true (seam a y)
      set U₁ : Set PlaneCoord := (CylinderRegion.finite 0 (6 * S)).strip
      set P₁ : Set PlaneCoord := (CylinderRegion.finite 0 (6 * S)).period
      have hU₁_sub_val : U₁ ⊆ {y | valid a (y 1)} := fun y hy => ⟨le_of_lt hy.1, Or.inr (le_of_lt hy.2)⟩
      have hU₁_sub_V : U₁ ⊆ V_b b := hU₁_sub_val.trans (hVsub_b b)
      have hsrc_cont : ContinuousOn src {y | valid a (y 1)} := by
        cases b with
        | true => simpa [src] using hc_true
        | false =>
          have hseam_cont : Continuous (seam a) := by
            have : seam a = fun x => plane (6 * S) (twist a) - x := by
              ext x idx; fin_cases idx <;> simp [seam, plane, S]
            rw [this]; exact continuous_const.sub continuous_id
          have hmaps : MapsTo (seam a) {y | valid a (y 1)} {y | valid a (y 1)} := fun y hy => by
            have h1 : (seam a y) 1 = 6 * S - y 1 := by simp [seam, plane, S]
            rcases hy with ⟨hlo, hhi⟩
            rcases hhi with h0 | hle
            · exact absurd h0 ha
            · exact ⟨by linarith, Or.inr (by linarith)⟩
          simpa [src] using hc_true.comp hseam_cont.continuousOn hmaps
      have hsrc_per : IsPeriodicIn (CylinderRegion.finite 0 (6 * S)) src := by
        cases b with
        | true => simpa [src] using hper_true
        | false => simpa [src] using isPeriodicIn_seam hper_true
      have hsrc_norm : HasPieceNormSq (CylinderRegion.finite 0 (6 * S)) 0 k g.D.δ 0 src r := by
        cases b with
        | true => simpa [src] using hnorm_true
        | false => simpa [src] using hasPieceNormSq_seam hper_true hnorm_true
      -- Apply matrix multiplication on `U₁` and `P₁`
      obtain ⟨J, hJ, hwn⟩ := hsrc_norm
      have hM_U₁ : ∀ l₁ l₂, ContDiffOn ℝ ∞ (fun y => neckMat g p j b y l₁ l₂) U₁ := fun l₁ l₂ =>
        (hM_cd_b b l₁ l₂).mono hU₁_sub_V
      have hP₁_m : MeasurableSet P₁ := by
        have h0 : Continuous (fun y : PlaneCoord => y 0) :=
          (continuous_apply (0 : Fin 2)).comp (EuclideanSpace.equiv (Fin 2) ℝ).continuous
        have h1 : Continuous (fun y : PlaneCoord => y 1) :=
          (continuous_apply (1 : Fin 2)).comp (EuclideanSpace.equiv (Fin 2) ℝ).continuous
        exact (isClosed_le continuous_const h0).measurableSet.inter
          ((isOpen_lt h0 continuous_const).measurableSet.inter
            ((isClosed_le continuous_const h1).measurableSet.inter
              (isClosed_le h1 continuous_const).measurableSet))
      -- Use `V_b b` as the open set for `iterDir` on `P₁`, and `U₁` for `HasCovJet`
      have hP₁_sub_V : P₁ ⊆ V_b b := (hP1_sub_K.trans hK_sub_val).trans (hVsub_b b)
      have hU₁_open : IsOpen U₁ := (CylinderRegion.finite 0 (6 * S)).isOpen_strip
      have hMB_U₁ : ∀ l₁ l₂ (w : List (Fin 2)), w.length ≤ k →
          ∀ y ∈ P₁, |iterDir w (fun z => neckMat g p j b z l₁ l₂) y| ≤ B_b b := hMB_b b
      -- Note: `P₁` has boundary `y 1 = 0, 6S` which is in `V_b b` but not in `U₁`;
      -- restrict to `P₁_int = P₁ ∩ U₁` (equal a.e. to `P₁`) to apply `hasWeightedNormSq_mat_mul`!
      set P₁_int : Set PlaneCoord := P₁ ∩ U₁
      have hvol0 : ∀ (idx : Fin 2) (r₀ : ℝ), volume {y : PlaneCoord | y idx = r₀} = 0 := by
        intro idx r₀
        let S₀ : AffineSubspace ℝ PlaneCoord :=
          { carrier := {y : PlaneCoord | y idx = r₀}
            smul_vsub_vadd_mem := fun c p₁ p₂ p₃ hp₁ hp₂ hp₃ => by
              simp only [mem_setOf_eq] at hp₁ hp₂ hp₃ ⊢
              show (c • (p₁ -ᵥ p₂) +ᵥ p₃) idx = r₀
              simp [hp₁, hp₂, hp₃] }
        have hne : S₀ ≠ ⊤ := by
          intro htop
          have hm : (r₀ + 1) • planeDir idx ∈ S₀ := htop.symm ▸ AffineSubspace.mem_top ℝ PlaneCoord _
          have : ((r₀ + 1) • planeDir idx) idx = r₀ := hm
          simp [planeDir, EuclideanSpace.single_apply] at this
        exact Measure.addHaar_affineSubspace volume S₀ hne
      have hP₁_ae : P₁_int =ᵐ[volume] P₁ := by
        rw [ae_eq_set]
        refine ⟨by rw [diff_eq_empty.mpr inter_subset_left]; simp, ?_⟩
        refine measure_mono_null
          (t := {y : PlaneCoord | y 1 = 0} ∪ {y : PlaneCoord | y 1 = 6 * S}) (fun y hy => ?_)
          (measure_union_null (hvol0 1 0) (hvol0 1 (6 * S)))
        rcases hy with ⟨hP, hnot⟩
        by_contra hnone
        simp only [mem_union, mem_setOf_eq, not_or] at hnone
        exact hnot ⟨hP, lt_of_le_of_ne hP.2.2.1 (Ne.symm hnone.1),
          lt_of_le_of_ne hP.2.2.2 hnone.2⟩
      have hfn0 : frameNormSq (0 : Fin 2 × G.UnitFrame (I := I) → ℝ) = 0 := by
        simp [frameNormSq]
      have hwn_int : HasWeightedNormSq (volume.restrict P₁_int) k g.D.δ
          (CylinderRegion.finite 0 (6 * S)).distance 0 (pieceJets 0 src J) r := by
        have hres : volume.restrict P₁_int = volume.restrict P₁ := Measure.restrict_congr_set hP₁_ae
        simpa only [hres, hfn0] using hwn
      have hdist_cont : Continuous (CylinderRegion.finite 0 (6 * S)).distance := by
        have h1 : Continuous (fun y : PlaneCoord => y 1) :=
          (continuous_apply (1 : Fin 2)).comp (EuclideanSpace.equiv (Fin 2) ℝ).continuous
        exact (h1.sub continuous_const).min (continuous_const.sub h1)
      obtain ⟨r₁, hwn₁_int, hr₁_le⟩ := hasWeightedNormSq_mat_mul hU₁_open hM_U₁
        (hsrc_cont.mono hU₁_sub_val) hJ inter_subset_right (hP₁_m.inter hU₁_open.measurableSet)
        (hB_nn_b b) (fun l₁ l₂ w hw y hy => hMB_U₁ l₁ l₂ w hw y hy.1) hdist_cont hwn_int
      have hwn₁ : HasWeightedNormSq (volume.restrict P₁) k g.D.δ
          (CylinderRegion.finite 0 (6 * S)).distance (frameNormSq (0 : Fin 2 × G.UnitFrame (I := I) → ℝ))
          (pieceJets 0 (fun y l => ∑ l', neckMat g p j b y l l' * src y l')
            (matJet (neckMat g p j b) J)) r₁ := by
        have hres : volume.restrict P₁_int = volume.restrict P₁ := Measure.restrict_congr_set hP₁_ae
        rw [hfn0, ← hres]
        exact hwn₁_int
      set Msrc : PlaneCoord → (Fin 2 × G.UnitFrame (I := I)) → ℝ :=
        fun y l => ∑ l', neckMat g p j b y l l' * src y l'
      have hMsrc_norm : HasPieceNormSq (CylinderRegion.finite 0 (6 * S)) 0 k g.D.δ 0 Msrc r₁ :=
        ⟨matJet (neckMat g p j b) J, hasCovJet_mat_mul hU₁_open hM_U₁ hJ, hwn₁⟩
      have hMsrc_zero : ∀ y : PlaneCoord, 3 * S + 1 < y 1 → y 1 < 6 * S → Msrc y = 0 := by
        intro y hy1 _
        ext l
        have hcb : g.cut.b (y 1 - 3 * S) = 0 := g.cut.right _ (by linarith)
        simp [Msrc, neckMat, hcb, a, S]
      obtain ⟨s, hs_ext, hs_le⟩ := hasPieceNormSq_extZero g.cut hS hMsrc_norm hMsrc_zero
      -- Compare `g.neckForm 0 (returnForm p h) j b` with `extZero S Msrc` on `{y | 0 ≤ y 1}`
      have hagree : ∀ y : PlaneCoord, 0 ≤ y 1 →
          g.neckForm 0 (returnForm g hg p h) j b y = extZero S Msrc y := by
        intro y hy0
        by_cases h6 : y 1 < 6 * S
        · simp only [extZero, h6, ite_true]
          ext l
          cases b <;> simpa [Msrc, src] using
            neckForm_return_eq_matMul g hg hp hh j ha _ ⟨hy0, Or.inr (le_of_lt h6)⟩ l
        · simp only [extZero, h6, ite_false]
          by_cases heq6 : y 1 = 6 * S
          · ext l
            rw [neckForm_return_eq_matMul g hg hp hh j ha b ⟨hy0, Or.inr (le_of_eq heq6)⟩ l]
            have hcb : g.cut.b (y 1 - 3 * S) = 0 := g.cut.right _ (by linarith)
            simp [neckMat, hcb, a, S]
          · have hgt6 : 6 * S < y 1 := lt_of_le_of_ne (le_of_not_lt h6) (Ne.symm heq6)
            ext l
            simp only [G.neckForm, G.anchored, Pi.zero_apply]
            rw [returnForm_cyl g hg hp hh j b y hy0, cylEval_deriv g hg p h j b y hy0 (planeDir l.1)]
            simp [ha, hgt6, a, S]
      have hs_norm : HasPieceNormSq (CylinderRegion.positive 0) 0 k g.D.δ 0
          (g.neckForm 0 (returnForm g hg p h) j b) s :=
        hasPieceNormSq_congr_on
          (fun y hy => (hagree y (le_of_lt hy)).symm)
          (fun y hy => (hagree y hy.2.2).symm) hs_ext
      -- Continuity on `{y | valid 0 (y 1)} = {y | 0 ≤ y 1}`
      have hcont_pos : ContinuousOn (g.neckForm 0 (returnForm g hg p h) j b) {y | valid 0 (y 1)} := by
        intro y hy
        by_cases hlt : y 1 < 6 * S
        · have hMsrc_cont : ContinuousOn Msrc {z | valid a (z 1)} :=
            continuousOn_pi.mpr fun l => continuousOn_finset_sum Finset.univ fun l' _ =>
              ((hM_cd_b b l l').continuousOn.mono (hVsub_b b)).mul
                ((continuous_apply l').comp_continuousOn hsrc_cont)
          have hnhds : {z | valid a (z 1)} ∈ 𝓝[{z | valid 0 (z 1)}] y := by
            have ho : IsOpen {z : PlaneCoord | z 1 < 6 * S} :=
              isOpen_lt (EuclideanSpace.proj (1 : Fin 2)).continuous continuous_const
            exact mem_nhdsWithin.mpr ⟨{z | z 1 < 6 * S}, ho, hlt, fun z hz =>
              ⟨hz.2.1, Or.inr (le_of_lt hz.1)⟩⟩
          have hc_y : ContinuousWithinAt Msrc {z | valid 0 (z 1)} y :=
            (hMsrc_cont y ⟨hy.1, Or.inr (le_of_lt hlt)⟩).mono_of_mem_nhdsWithin hnhds
          refine hc_y.congr_of_eventuallyEq ?_ ?_
          · filter_upwards [nhdsWithin_le_nhds
              ((isOpen_lt (EuclideanSpace.proj (1 : Fin 2)).continuous continuous_const).mem_nhds hlt),
              self_mem_nhdsWithin] with z hzlt hz0
            have hzlt' : z 1 < 6 * S := hzlt
            rw [hagree z hz0.1]; simp [extZero, hzlt']
          · rw [hagree y hy.1]; simp [extZero, hlt]
        · have hgt : 3 * S + 1 < y 1 := by linarith
          have hho : IsOpen {z : PlaneCoord | 3 * S + 1 < z 1} :=
            isOpen_lt continuous_const (EuclideanSpace.proj (1 : Fin 2)).continuous
          have hc0 : ContinuousWithinAt
              (fun _ : PlaneCoord => (0 : Fin 2 × G.UnitFrame (I := I) → ℝ))
              {z | valid 0 (z 1)} y := continuousWithinAt_const
          refine hc0.congr_of_eventuallyEq ?_ ?_
          · filter_upwards [nhdsWithin_le_nhds (hho.mem_nhds hgt), self_mem_nhdsWithin] with z hzgt hz0
            rw [hagree z hz0.1]
            by_cases hz6 : z 1 < 6 * S
            · simp [extZero, hz6, hMsrc_zero z hzgt hz6]
            · simp [extZero, hz6]
          · rw [hagree y hy.1]; simp [extZero, hlt]
      -- Periodicity on `(CylinderRegion.positive 0).strip`
      have hper_pos : IsPeriodicIn (CylinderRegion.positive 0)
          (g.neckForm 0 (returnForm g hg p h) j b) := by
        have hM_per : ∀ y : PlaneCoord, 0 < y 1 → y 1 < 6 * S →
            neckMat g p j b (y + planeDir 0) = neckMat g p j b y := by
          intro y hy0 hy6
          have h1 : (y + planeDir 0) 1 = y 1 := by simp [planeDir, EuclideanSpace.single_apply]
          have h0_mem : (0 : g.D.P) ∈ g.D.Ω := hg.1.2.2.2.2.2.2.2.2.2.2.2.2.2.1
          have hend_per : ∀ (q : g.D.P), q ∈ g.D.Ω → y ∈ wide (q.1 j) →
              g.c.endPt q j b (y + planeDir 0) = g.c.endPt q j b y := fun q hq hyq => by
            have hyq' : y + planeDir 0 ∈ wide (q.1 j) := ⟨by rw [h1]; exact hyq.1, by rw [h1]; exact hyq.2⟩
            rw [((((hg.2.2.1.2 q hq).2.2 j).2.2.2 b).2 (y + planeDir 0) hyq').1,
              ((((hg.2.2.1.2 q hq).2.2 j).2.2.2 b).2 y hyq).1]
            have := box_add_int_period (q.1 j) b y 1
            simpa using congrArg (g.c.pair q j) this
          have h0p := hend_per 0 h0_mem ⟨by linarith, Or.inl rfl⟩
          have hpp := hend_per p hp ⟨by linarith, Or.inr (by linarith)⟩
          ext l₁ l₂
          simp only [neckMat, neckTransport, h1, h0p, hpp]
        have hsplit : (CylinderRegion.positive 0).strip = U₁ ∪ {y : PlaneCoord | 6 * S ≤ y 1} := by
          ext y; simp only [CylinderRegion.strip, U₁, mem_setOf_eq, mem_union]
          constructor
          · intro hy; by_cases h6 : y 1 < 6 * S
            · exact Or.inl ⟨hy, h6⟩
            · exact Or.inr (le_of_not_lt h6)
          · rintro (⟨hy, _⟩ | hy)
            · exact hy
            · linarith
        show (fun y => g.neckForm 0 (returnForm g hg p h) j b (y + planeDir 0)) =ᵐ[
          volume.restrict (CylinderRegion.positive 0).strip]
          g.neckForm 0 (returnForm g hg p h) j b
        rw [hsplit]
        refine ae_mono (Measure.restrict_union_le _ _) (ae_add_measure_iff.mpr ⟨?_, ?_⟩)
        · filter_upwards [hsrc_per, ae_restrict_mem hU₁_open.measurableSet] with y hsy hy
          have h1 : (y + planeDir 0) 1 = y 1 := by simp [planeDir, EuclideanSpace.single_apply]
          rw [hagree (y + planeDir 0) (by rw [h1]; exact le_of_lt hy.1),
            hagree y (le_of_lt hy.1)]
          simp only [extZero, h1, hy.2, ite_true]
          ext l
          simp only [Msrc, hM_per y hy.1 hy.2, hsy]
        · filter_upwards [ae_restrict_mem
            (isClosed_le continuous_const (EuclideanSpace.proj (1 : Fin 2)).continuous).measurableSet]
            with y hy
          have h1 : (y + planeDir 0) 1 = y 1 := by simp [planeDir, EuclideanSpace.single_apply]
          have hnot : ¬ y 1 < 6 * S := not_lt.mpr hy
          rw [hagree (y + planeDir 0) (by linarith), hagree y (by linarith)]
          simp [extZero, h1, hnot]
      refine ⟨s, ⟨hcont_pos, hper_pos, trivial, hs_norm⟩, ?_⟩
      calc s ≤ Real.exp (4 * |g.D.δ|) * r₁ := hs_le
        _ ≤ Real.exp (4 * |g.D.δ|) *
              (matMulConst (Fintype.card (Fin 2 × G.UnitFrame (I := I))) k (B_b b) * r) :=
            mul_le_mul_of_nonneg_left hr₁_le (Real.exp_pos _).le
        _ = C_b b * r := by ring
    obtain ⟨s_t, hp_t, hle_t⟩ := hend true
    obtain ⟨s_f, hp_f, hle_f⟩ := hend false
    exact ⟨s_t + s_f, ⟨s_t, s_f, hp_t, hp_f, rfl⟩, by linarith⟩

end NeckEstimate

end ImplicitAtlas.Impl.Full.GW.AtlasRegularity.GeometricFamily.Fibres.Return
