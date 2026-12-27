import ImplicitAtlas.Impl.Full.XP.Completion.FredholmAnalysis.Rows.ZeroOrder.Bound.Multiplier
import ImplicitAtlas.Impl.Full.XP.Completion.FredholmAnalysis.Rows.ZeroOrder.Bound.Lift
import ImplicitAtlas.Specs.Full.EL.LinearizedPerturbation
import ImplicitAtlas.Impl.Full.EL.CylindricalFredholm.Bounded.Sections
import ImplicitAtlas.Impl.Full.EL.PuncturedTargetRegression.Vanishing
import ImplicitAtlas.Impl.Full.EL.WeightedInclusion.Compatibility

/-!
# The order zero part of the linearized operator on the two rows

For an abstract realization `R` of the two rows we construct the bounded operators given by the
order zero coefficient `Z` (Pardon, arXiv:1309.2370v6, §B.5, §C.5): on the core charts the
coefficient `coreZ`, on the disc of a bubble end the smooth coefficient supplied by
`EndLinearization.filled`, on the strips of the ends the coefficient `Z`.  On representatives the
maps are pointwise multiplications, so membership in the targets is a multiplication property of
`W^{k,2}`, and boundedness follows from the closed graph theorem.
-/

noncomputable section

namespace ImplicitAtlas.Impl.Full.XP.Completion.FredholmAnalysis.Rows.ZeroOrder.Bound

open MeasureTheory Set Filter ImplicitAtlas.Full.EL
open ImplicitAtlas.Full.EL.PuncturedCoreRegression
open ImplicitAtlas.Impl.Full.EL.CylindricalFredholm.Realization.Op (region_affine)
open ImplicitAtlas.Impl.Full.EL.CylindricalFredholm.Realization.Op
  (SmoothOnAll DerBdd DerBdd.mul DerBdd.uniform derBdd_exp)
open ImplicitAtlas.Impl.Full.EL.CylindricalFredholm.Bounded
open ImplicitAtlas.Impl.Full.EL.PuncturedTargetRegression
  (incTgtRep_ae_zero_of_ordinaryTgtNorm_eq_zero)
open scoped ENNReal Topology ContDiff Matrix

variable {ι : Type} [Fintype ι] [DecidableEq ι] (L : LinearizedDatum ι)

/-! ### Coefficients and maps of representatives -/

open Classical in
/-- The smooth coefficient on the filled disc of a bubble end (zero on main ends). -/
def bubbleCoeff (e : L.data.E) : PlaneCoord → Matrix ι ι ℝ :=
  if h : ∃ J A, (L.data.endData e).spectral = .bubble J A then
    Classical.choose (Classical.choose_spec
      ((L.ends e).filled _ _ h.choose_spec.choose_spec))
  else 0

theorem bubbleCoeff_spec {e : L.data.E} {J : Matrix ι ι ℝ} {A}
    (h : (L.data.endData e).spectral = .bubble J A) :
    (∀ i j, IsChartClassicallySmooth (closure bubbleDisc) (fun z => bubbleCoeff L e z i j)) ∧
      ∀ y ∈ (L.data.endData e).region.strip, ∀ v : ι → ℝ, (L.ends e).Z y *ᵥ v =
        bubbleTargetPull (L.data.endData e).direction (L.data.endData e).start J
          (fun z => bubbleCoeff L e z *ᵥ v) y := by
  have hx : ∃ J A, (L.data.endData e).spectral = .bubble J A := ⟨J, A, h⟩
  have hJ : hx.choose = J := by
    have h' := h.symm.trans hx.choose_spec.choose_spec
    exact (EndSpectralData.bubble.inj h').1.symm
  have hb := Classical.choose_spec (Classical.choose_spec
    ((L.ends e).filled _ _ hx.choose_spec.choose_spec))
  have e1 : bubbleCoeff L e = Classical.choose (Classical.choose_spec
      ((L.ends e).filled _ _ hx.choose_spec.choose_spec)) := by
    unfold bubbleCoeff
    exact dif_pos hx
  rw [← e1] at hb
  obtain ⟨-, hsm, hZ, -⟩ := hb
  rw [hJ] at hZ
  exact ⟨hsm, hZ⟩

/-- Multiplication by `coreZ` on the core expressions. -/
def coreImg (s : SectionFamily L.data.A ι) : SectionFamily L.data.A ι :=
  fun a y => L.coreZ a y *ᵥ s a y

variable (k : ℕ) (δb δm : ℝ)

/-- The order zero map on ordinary representatives. -/
def ordImg (u : OrdinaryTuple L.data) : OrdinaryTuple L.data :=
  (coreImg L u.1, fun e y =>
    match ordinaryEndModel L.data δb δm e with
    | none => bubbleCoeff L e y *ᵥ u.2 e y
    | some δ => (L.ends e).Z y *ᵥ
        (Real.exp (-δ * (L.data.endData e).region.distance y) • u.2 e y))

/-- The order zero map on weighted representatives. -/
def wImg (s : SrcTuple L.data) : TgtTuple L.data :=
  (coreImg L s.1, fun e y => (L.ends e).Z y *ᵥ srcEndExpr L.data δb δm s e y)

def ordL : OrdinaryTuple L.data →ₗ[ℝ] OrdinaryTuple L.data where
  toFun := ordImg L δb δm
  map_add' u v := by
    refine Prod.ext (funext fun a => funext fun y => ?_) (funext fun e => funext fun y => ?_)
    · show L.coreZ a y *ᵥ (u.1 a y + v.1 a y) =
        L.coreZ a y *ᵥ u.1 a y + L.coreZ a y *ᵥ v.1 a y
      rw [Matrix.mulVec_add]
    · show (ordImg L δb δm (u + v)).2 e y =
        (ordImg L δb δm u).2 e y + (ordImg L δb δm v).2 e y
      simp only [ordImg]
      cases ordinaryEndModel L.data δb δm e with
      | none =>
        show bubbleCoeff L e y *ᵥ (u.2 e y + v.2 e y) = _
        rw [Matrix.mulVec_add]
      | some δ =>
        show (L.ends e).Z y *ᵥ (_ • (u.2 e y + v.2 e y)) = _
        rw [smul_add, Matrix.mulVec_add]
  map_smul' c u := by
    refine Prod.ext (funext fun a => funext fun y => ?_) (funext fun e => funext fun y => ?_)
    · show L.coreZ a y *ᵥ (c • u.1 a y) = c • (L.coreZ a y *ᵥ u.1 a y)
      rw [Matrix.mulVec_smul]
    · show (ordImg L δb δm (c • u)).2 e y = c • (ordImg L δb δm u).2 e y
      simp only [ordImg]
      cases ordinaryEndModel L.data δb δm e with
      | none =>
        show bubbleCoeff L e y *ᵥ (c • u.2 e y) = _
        rw [Matrix.mulVec_smul]
      | some δ =>
        show (L.ends e).Z y *ᵥ (_ • (c • u.2 e y)) = _
        rw [smul_comm, Matrix.mulVec_smul]

def wL : SrcTuple L.data →ₗ[ℝ] TgtTuple L.data where
  toFun := wImg L δb δm
  map_add' u v := by
    refine Prod.ext (funext fun a => funext fun y => ?_) (funext fun e => funext fun y => ?_)
    · show L.coreZ a y *ᵥ (u.1 a y + v.1 a y) =
        L.coreZ a y *ᵥ u.1 a y + L.coreZ a y *ᵥ v.1 a y
      rw [Matrix.mulVec_add]
    · show (L.ends e).Z y *ᵥ srcEndExpr L.data δb δm (u + v) e y =
        (L.ends e).Z y *ᵥ srcEndExpr L.data δb δm u e y +
          (L.ends e).Z y *ᵥ srcEndExpr L.data δb δm v e y
      rw [srcEndExpr_add, Matrix.mulVec_add]
  map_smul' c u := by
    refine Prod.ext (funext fun a => funext fun y => ?_) (funext fun e => funext fun y => ?_)
    · show L.coreZ a y *ᵥ (c • u.1 a y) = c • (L.coreZ a y *ᵥ u.1 a y)
      rw [Matrix.mulVec_smul]
    · show (L.ends e).Z y *ᵥ srcEndExpr L.data δb δm (c • u) e y =
        c • ((L.ends e).Z y *ᵥ srcEndExpr L.data δb δm u e y)
      rw [srcEndExpr_smul, Matrix.mulVec_smul]

theorem model_bubble {e : L.data.E} {J : Matrix ι ι ℝ} {A}
    (h : (L.data.endData e).spectral = .bubble J A) :
    ordinaryEndModel L.data δb δm e = none := by
  simp [ordinaryEndModel, h, comparisonWeights]

theorem model_main {e : L.data.E} {A} (h : (L.data.endData e).spectral = .main A) :
    ordinaryEndModel L.data δb δm e = some δm := by
  simp [ordinaryEndModel, h, comparisonWeights]

/-- On every strip the included image is `Z` times the raw source expression. -/
theorem incTgt_ordImg (u : OrdinaryTuple L.data) (e : L.data.E) {y : PlaneCoord}
    (hy : y ∈ (L.data.endData e).region.strip) :
    (incTgtRep L.data (ordImg L δb δm u)).2 e y =
      (L.ends e).Z y *ᵥ ordinarySrcExpr L.data δb δm u e y := by
  cases h : (L.data.endData e).spectral with
  | bubble J A =>
    have hm := model_bubble L δb δm h
    have e1 : (ordImg L δb δm u).2 e = fun z => bubbleCoeff L e z *ᵥ u.2 e z := by
      funext z
      simp only [ordImg, hm]
    have e2 : ordinarySrcExpr L.data δb δm u e y =
        u.2 e (bubbleParam (L.data.endData e).direction (L.data.endData e).start y) := by
      simp only [ordinarySrcExpr, hm]
    have e3 : (incTgtRep L.data (ordImg L δb δm u)).2 e =
        bubbleTargetPull (L.data.endData e).direction (L.data.endData e).start J
          ((ordImg L δb δm u).2 e) := by
      simp only [incTgtRep, h]
    rw [e3, e1, e2, (bubbleCoeff_spec L h).2 y hy]
    rfl
  | main A =>
    have hm := model_main L δb δm h
    have e3 : (incTgtRep L.data (ordImg L δb δm u)).2 e = (ordImg L δb δm u).2 e := by
      simp only [incTgtRep, h]
    rw [e3]
    simp only [ordImg, ordinarySrcExpr, hm]

theorem incTgt_sub (η θ : OrdinaryTuple L.data) (e : L.data.E) (y : PlaneCoord) :
    (incTgtRep L.data (η - θ)).2 e y =
      (incTgtRep L.data η).2 e y - (incTgtRep L.data θ).2 e y := by
  cases h : (L.data.endData e).spectral with
  | bubble J A =>
    have e1 : ∀ ζ : OrdinaryTuple L.data, (incTgtRep L.data ζ).2 e =
        bubbleTargetPull (L.data.endData e).direction (L.data.endData e).start J (ζ.2 e) := by
      intro ζ
      simp only [incTgtRep, h]
    have e2 : (η - θ).2 e = fun z => η.2 e z - θ.2 e z := rfl
    rw [e1, e1, e1, e2]
    simp only [bubbleTargetPull, Matrix.mulVec_sub, smul_sub]
    abel
  | main A =>
    have e1 : ∀ ζ : OrdinaryTuple L.data, (incTgtRep L.data ζ).2 e = ζ.2 e := by
      intro ζ
      simp only [incTgtRep, h]
    rw [e1, e1, e1]
    rfl

/-! ### Coefficient bounds -/

section Admissible

variable {L k δb δm} (hD : L.data.Admissible k δb δm)

include hD in
theorem order_one : 1 ≤ k := by
  have h := order_pred_one_le hD
  omega

include hD in
theorem coreZ_smooth (a : L.data.A) (i j : ι) :
    SmoothOnAll (L.data.S.chart a).target (fun y => L.coreZ a y i j) := by
  intro m
  have hB := (hD.core_elliptic a).2.1 i j m
  have hΓ := L.smoothConnection m a
  have hJ := L.fibre.smooth m a
  have e : (fun y => L.coreZ a y i j) = fun y => (L.data.op a).B y i j -
      (1 / 2 : ℝ) * (L.connection.gamma a y 0 i j +
        ∑ l, L.fibre.J a y i l * L.connection.gamma a y 1 l j) := by
    funext y
    have h : (L.data.op a).B y = (1 / 2 : ℝ) •
        (L.connection.gamma a y 0 + L.fibre.J a y * L.connection.gamma a y 1) + L.coreZ a y := by
      rw [L.coreFormula a]
      rfl
    rw [h, Matrix.add_apply, Matrix.smul_apply, Matrix.add_apply, Matrix.mul_apply, smul_eq_mul]
    ring
  rw [e]
  refine hB.sub (contDiffOn_const.mul (ContDiffOn.add ?_ (ContDiffOn.sum fun l _ => ?_)))
  · exact contDiffOn_pi.1 (contDiffOn_pi.1 (contDiffOn_pi.1 hΓ 0) i) j
  · exact (contDiffOn_pi.1 (contDiffOn_pi.1 hJ i) l).mul
      (contDiffOn_pi.1 (contDiffOn_pi.1 (contDiffOn_pi.1 hΓ 1) l) j)

include hD in
theorem coreZ_bound (a : L.data.A) (i j : ι) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ m ≤ k, ∀ x ∈ L.data.puncturedCore a,
      ‖iteratedFDeriv ℝ m (fun y => L.coreZ a y i j) x‖ ≤ C := by
  obtain ⟨C, hC, h⟩ := bounded_on_compact (L.data.S.isOpen_target a)
    (L.data.S.relCompact_core a).1 (L.data.S.relCompact_core a).2 (coreZ_smooth hD a i j) k
  exact ⟨C, hC, fun m hm x hx => h m hm x (subset_closure hx.1)⟩

theorem puncturedCore_target (a : L.data.A) :
    L.data.puncturedCore a ⊆ (L.data.S.chart a).target := fun _ hy =>
  (subset_closure.trans (L.data.S.relCompact_core a).2) hy.1

include hD in
theorem coreImg_mem {u : SectionFamily L.data.A ι}
    (hu : L.data.IsPuncturedSobolevSection L.data.src k 2 u) :
    L.data.IsPuncturedSobolevSection L.data.tgt (k - 1) 2 (coreImg L u) := by
  refine ⟨fun a b => ?_, fun a => ?_⟩
  · filter_upwards [hu.1 a b,
      ae_restrict_mem (hD.isOpen_puncturedOverlap a b).measurableSet] with y hy hm
    change L.coreZ b (L.data.S.chart b ((L.data.S.chart a).symm y)) *ᵥ
        u b (L.data.S.chart b ((L.data.S.chart a).symm y)) =
      L.data.tgt.trans a b ((L.data.S.chart a).symm y) *ᵥ (L.coreZ a y *ᵥ u a y)
    rw [hy, Matrix.mulVec_mulVec, Matrix.mulVec_mulVec]
    exact congrArg (fun M => M *ᵥ u a y) (L.naturalZ a b y hm.1)
  · have h := chartVec_mul (M := L.coreZ a) (hD.isOpen_puncturedCore a) (order_one hD)
      (fun i j m => (coreZ_smooth hD a i j m).mono (puncturedCore_target a))
      (fun i j => coreZ_bound hD a i j) (hu.2 a)
    exact fun i => chartSobolev_mono (Nat.sub_le _ _) (h i)

theorem Z_smooth (e : L.data.E) (i j : ι) :
    SmoothOnAll (L.data.endData e).region.strip (fun y => (L.ends e).Z y i j) :=
  fun m => ((L.ends e).smoothZ i j m).mono (strip_subset_extStrip e)

include hD in
theorem weight_pos (e : L.data.E) : 0 < L.data.endWeight δb δm e := by
  unfold CylindricalEllipticData.endWeight
  cases (L.data.endData e).spectral with
  | bubble _ _ => exact hD.weights.1.1
  | main _ => exact hD.weights.2.1.1

include hD in
theorem Z_decay (hdec : L.endDecay) (e : L.data.E) (i j : ι) :
    ∃ C ν : ℝ, 0 ≤ C ∧ L.data.endWeight δb δm e < ν ∧
      ∀ m ≤ k, ∀ x ∈ (L.data.endData e).region.strip,
        ‖iteratedFDeriv ℝ m (fun y => (L.ends e).Z y i j) x‖ ≤
          C * Real.exp (-ν * (L.data.endData e).region.distance x) := by
  have hU := (L.data.endData e).region.isOpen_strip
  rcases hdec k δb δm hD e with h0 | ⟨μ, hμ, hd⟩
  · refine ⟨0, L.data.endWeight δb δm e + 1, le_rfl, lt_add_one _, fun m _ x hx => ?_⟩
    have h : EqOn (fun y => (L.ends e).Z y i j) 0 (L.data.endData e).region.strip := by
      intro y hy
      show (L.ends e).Z y i j = 0
      rw [h0 y hy, Matrix.zero_apply]
    rw [← iteratedFDerivWithin_of_isOpen m hU hx, iteratedFDerivWithin_congr h hx m,
      iteratedFDerivWithin_of_isOpen m hU hx]
    have h00 : (0 : PlaneCoord → ℝ) = fun _ => 0 := rfl
    simp only [h00, iteratedFDeriv_zero_fun, Pi.zero_apply, norm_zero, zero_mul, le_refl]
  · have h : ∀ m : ℕ, ∃ C : ℝ, m ≤ k → ∀ x ∈ (L.data.endData e).region.strip,
        ‖iteratedFDeriv ℝ m (fun y => (L.ends e).Z y i j) x‖ ≤
          C * Real.exp (-μ * (L.data.endData e).region.distance x) := fun m => by
      by_cases hm : m ≤ k
      · obtain ⟨C, hC⟩ := hd i j m hm
        refine ⟨C, fun _ x hx => ?_⟩
        simpa only [Matrix.zero_apply, sub_zero] using hC x hx
      · exact ⟨0, fun h => absurd h hm⟩
    choose C hC using h
    refine ⟨∑ m ∈ Finset.range (k + 1), |C m|, μ, Finset.sum_nonneg fun _ _ => abs_nonneg _,
      hμ, fun m hm x hx => ?_⟩
    refine (hC m hm x hx).trans (mul_le_mul_of_nonneg_right ?_ (Real.exp_pos _).le)
    exact (le_abs_self _).trans (Finset.single_le_sum (f := fun m => |C m|)
      (fun _ _ => abs_nonneg _) (Finset.mem_range.2 (by omega)))

include hD in
theorem Z_bounded (hdec : L.endDecay) (e : L.data.E) (i j : ι) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ m ≤ k, ∀ x ∈ (L.data.endData e).region.strip,
      ‖iteratedFDeriv ℝ m (fun y => (L.ends e).Z y i j) x‖ ≤ C := by
  obtain ⟨C, ν, hC, hν, h⟩ := Z_decay hD hdec e i j
  refine ⟨C, hC, fun m hm x hx => (h m hm x hx).trans ?_⟩
  obtain ⟨σ, -, hdist, hstrip, -, -⟩ :=
    region_affine (L.data.endData e).direction (L.data.endData e).start
  have hd : 0 < (L.data.endData e).region.distance x := by
    have h1 : x ∈ {y : PlaneCoord | 0 < σ * (y 1 - (L.data.endData e).start)} := hstrip ▸ hx
    exact lt_of_lt_of_eq h1 (hdist x).symm
  have hν0 : 0 < ν := lt_trans (weight_pos hD e) hν
  refine mul_le_of_le_one_right hC (Real.exp_le_one_iff.2 ?_)
  rw [neg_mul]
  exact neg_nonpos.2 (mul_nonneg hν0.le hd.le)

include hD in
/-- The weighted coefficient `e^{δ s} Z` lies in `W^{k,2}` of the end. -/
theorem expZ_sobolev (hdec : L.endDecay) (e : L.data.E) (i j : ι) :
    IsEndSobolev (L.data.endData e).region k (fun y =>
      Real.exp (L.data.endWeight δb δm e * (L.data.endData e).region.distance y) *
        (L.ends e).Z y i j) := by
  obtain ⟨C, ν, hC, hν, hb⟩ := Z_decay hD hdec e i j
  obtain ⟨σ, -, hdist, -, -, -⟩ :=
    region_affine (L.data.endData e).direction (L.data.endData e).start
  have hU := (L.data.endData e).region.isOpen_strip
  set w := L.data.endWeight δb δm e with hw_def
  set Lc : PlaneCoord →L[ℝ] ℝ := (w * σ) • EuclideanSpace.proj (1 : Fin 2) with hLc
  have hexp : (fun y => Real.exp (w * (L.data.endData e).region.distance y)) =
      fun y => Real.exp (Lc y + -(w * σ * (L.data.endData e).start)) := by
    funext y
    have h1 : (L.data.endData e).region.distance y = σ * (y 1 - (L.data.endData e).start) :=
      hdist y
    have h2 : Lc y = w * σ * y 1 := by simp [hLc]
    rw [h1, h2]
    congr 1
    ring
  have hes : SmoothOnAll (L.data.endData e).region.strip
      (fun y => Real.exp (w * (L.data.endData e).region.distance y)) := fun m => by
    rw [hexp]
    exact (Real.contDiff_exp.comp (Lc.contDiff.add contDiff_const)).contDiffOn
  have heb : DerBdd (L.data.endData e).region.strip
      (fun y => Real.exp (w * (L.data.endData e).region.distance y)) k
      (fun y => Real.exp (w * (L.data.endData e).region.distance y)) := by
    rw [hexp]
    exact derBdd_exp _ Lc _ k
  have hzb : DerBdd (L.data.endData e).region.strip
      (fun y => Real.exp (-ν * (L.data.endData e).region.distance y)) k
      (fun y => (L.ends e).Z y i j) := fun m hm => ⟨C, hC, fun x hx => hb m hm x hx⟩
  have hprod := DerBdd.mul hU hes (Z_smooth e i j) (fun _ => (Real.exp_pos _).le)
    (fun _ => (Real.exp_pos _).le) heb hzb
  have hweq : (fun x => Real.exp (w * (L.data.endData e).region.distance x) *
      Real.exp (-ν * (L.data.endData e).region.distance x)) =
      fun x => Real.exp (-(ν - w) * (L.data.endData e).region.distance x) := by
    funext x
    rw [← Real.exp_add]
    congr 1
    ring
  rw [hweq] at hprod
  obtain ⟨K, hK, hKb⟩ := hprod.uniform (fun _ => (Real.exp_pos _).le)
  refine end_decay (dir := (L.data.endData e).direction) (N := (L.data.endData e).start)
    (order_one hD) (fun m => (hes m).mul (Z_smooth e i j m)) hK (sub_pos.2 hν) hKb
    (fun y hy => ?_)
  have h1 := (L.data.endData e).region.distance_add_period y 1
  rw [one_smul] at h1
  show Real.exp (w * (L.data.endData e).region.distance (y + planeDir 0)) *
      (L.ends e).Z (y + planeDir 0) i j = _
  rw [h1, (L.ends e).periodicZ y hy]

/-! ### Membership in the target carriers -/

include hD in
theorem ordImg_mem (hdec : L.endDecay) {u : OrdinaryTuple L.data}
    (hu : u ∈ ordinarySrcSections L.data k δb δm) :
    ordImg L δb δm u ∈ ordinaryTgtSections L.data k δb δm := by
  refine ⟨coreImg_mem hD hu.1, fun e => ?_, fun e => ?_⟩
  · have hs := hu.2.1 e
    cases h : (L.data.endData e).spectral with
    | bubble J A =>
      have hm := model_bubble L δb δm h
      simp only [hm] at hs ⊢
      have hb := (bubbleCoeff_spec L h).1
      have e1 : (ordImg L δb δm u).2 e = fun y => bubbleCoeff L e y *ᵥ u.2 e y := by
        funext y
        simp only [ordImg, hm]
      rw [e1]
      have hopen : IsOpen bubbleDisc := Metric.isOpen_ball
      have h2 := chartVec_mul (M := bubbleCoeff L e) hopen (order_one hD)
        (fun i j => (bounded_on_disc (hb i j) k).1)
        (fun i j => (bounded_on_disc (hb i j) k).2) hs.1
      exact fun i => chartSobolev_mono (Nat.sub_le _ _) (h2 i)
    | main A =>
      have hm := model_main L δb δm h
      simp only [hm] at hs ⊢
      have e1 : (fun y => Real.exp (δm * (L.data.endData e).region.distance y) •
          (ordImg L δb δm u).2 e y) = fun y => (L.ends e).Z y *ᵥ u.2 e y := by
        funext y
        simp only [ordImg, hm]
        rw [Matrix.mulVec_smul, smul_smul, ← Real.exp_add, neg_mul, add_neg_cancel,
          Real.exp_zero, one_smul]
      rw [e1]
      have h2 := endVec_mul (dir := (L.data.endData e).direction)
        (N := (L.data.endData e).start) (M := (L.ends e).Z) (order_one hD) (Z_smooth e)
        (Z_bounded hD hdec e) (L.ends e).periodicZ hs
      exact fun i => endSobolev_mono (Nat.sub_le _ _) (h2 i)
  · filter_upwards [hu.2.2 e,
      ae_restrict_mem (L.data.endData e).isOpen_collar.measurableSet] with y hy hm
    have hs : y ∈ (L.data.endData e).region.strip := (L.data.endData e).collar_sub hm
    change L.coreZ (L.data.endData e).chartIdx ((L.data.endData e).change y) *ᵥ
        u.1 (L.data.endData e).chartIdx ((L.data.endData e).change y) =
      (L.data.endData e).tgtFrame y *ᵥ (incTgtRep L.data (ordImg L δb δm u)).2 e y
    rw [hy, incTgt_ordImg L δb δm u e hs, Matrix.mulVec_mulVec, Matrix.mulVec_mulVec]
    exact congrArg (fun M => M *ᵥ ordinarySrcExpr L.data δb δm u e y) (L.collarZ e y hm)

include hD in
theorem wImg_mem (hdec : L.endDecay) {s : SrcTuple L.data}
    (hs : s ∈ srcSections L.data k δb δm) :
    wImg L δb δm s ∈ tgtSections L.data k δb δm := by
  have hk : 1 ≤ k := order_one hD
  refine ⟨coreImg_mem hD hs.1, fun e => ?_, fun e => ?_⟩
  · have e1 : tgtWeighted L.data δb δm (wImg L δb δm s) e = fun y =>
        (Real.exp (L.data.endWeight δb δm e * (L.data.endData e).region.distance y) •
          (L.ends e).Z y) *ᵥ s.2.1 e + (L.ends e).Z y *ᵥ s.2.2 e y := by
      funext y
      change Real.exp (L.data.endWeight δb δm e * (L.data.endData e).region.distance y) •
        ((L.ends e).Z y *ᵥ (s.2.1 e +
          Real.exp (-(L.data.endWeight δb δm e) * (L.data.endData e).region.distance y) •
            s.2.2 e y)) = _
      rw [Matrix.mulVec_add, Matrix.mulVec_smul, smul_add, smul_smul, ← Real.exp_add,
        Matrix.smul_mulVec_assoc, neg_mul, add_neg_cancel, Real.exp_zero, one_smul]
    rw [e1]
    have h2 := endVec_mul (dir := (L.data.endData e).direction)
      (N := (L.data.endData e).start) (M := (L.ends e).Z) hk (Z_smooth e)
      (Z_bounded hD hdec e) (L.ends e).periodicZ (hs.2.2.1 e)
    intro i
    have h1 : IsEndSobolev (L.data.endData e).region k (fun y =>
        ((Real.exp (L.data.endWeight δb δm e * (L.data.endData e).region.distance y) •
          (L.ends e).Z y) *ᵥ s.2.1 e) i) := by
      have e2 : (fun y => ((Real.exp (L.data.endWeight δb δm e *
          (L.data.endData e).region.distance y) • (L.ends e).Z y) *ᵥ s.2.1 e) i) =
          ∑ j, fun y => s.2.1 e j * (Real.exp (L.data.endWeight δb δm e *
            (L.data.endData e).region.distance y) * (L.ends e).Z y i j) := by
        funext y
        rw [Finset.sum_apply]
        refine Finset.sum_congr rfl fun j _ => ?_
        change (Real.exp (L.data.endWeight δb δm e * (L.data.endData e).region.distance y) *
          (L.ends e).Z y i j) * s.2.1 e j = _
        ring
      rw [e2]
      exact Finset.sum_induction _ (IsEndSobolev (L.data.endData e).region k)
        (fun a b ha hb => endSobolev_add (dir := (L.data.endData e).direction)
          (N := (L.data.endData e).start) hk ha hb)
        (endSobolev_zero (dir := (L.data.endData e).direction)
          (N := (L.data.endData e).start))
        (fun j _ => endSobolev_smul (dir := (L.data.endData e).direction)
          (N := (L.data.endData e).start) hk _ (expZ_sobolev hD hdec e i j))
    exact endSobolev_mono (Nat.sub_le _ _)
      (endSobolev_add (dir := (L.data.endData e).direction)
        (N := (L.data.endData e).start) hk h1 (h2 i))
  · filter_upwards [hs.2.2.2 e,
      ae_restrict_mem (L.data.endData e).isOpen_collar.measurableSet] with y hy hm
    change L.coreZ (L.data.endData e).chartIdx ((L.data.endData e).change y) *ᵥ
        s.1 (L.data.endData e).chartIdx ((L.data.endData e).change y) =
      (L.data.endData e).tgtFrame y *ᵥ ((L.ends e).Z y *ᵥ srcEndExpr L.data δb δm s e y)
    rw [hy, Matrix.mulVec_mulVec, Matrix.mulVec_mulVec]
    exact congrArg (fun M => M *ᵥ srcEndExpr L.data δb δm s e y) (L.collarZ e y hm)

end Admissible

/-! ### Closedness -/

theorem tendsto_eLpNorm_of_le {α : Type*} [MeasurableSpace α] {μ : Measure α} {f : ℕ → α → ℝ}
    {b : ℕ → ℝ} (h : ∀ n, eLpNorm (f n) 2 μ ≤ ENNReal.ofReal (b n))
    (hb : Tendsto b atTop (𝓝 0)) : Tendsto (fun n => eLpNorm (f n) 2 μ) atTop (𝓝 0) := by
  have h' := ENNReal.tendsto_ofReal hb
  rw [ENNReal.ofReal_zero] at h'
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds h' (fun _ => zero_le _) h

theorem chart_tendsto {U : Set PlaneCoord} (hU : IsOpen U) {m : ℕ} {f : ℕ → PlaneCoord → ℝ}
    (hf : ∀ n, IsChartSobolev U m 2 (f n)) {b : ℕ → ℝ}
    (hle : ∀ n, chartSobolevNorm U m 2 (f n) ≤ b n) (hb : Tendsto b atTop (𝓝 0)) :
    Tendsto (fun n => eLpNorm (f n) 2 (volume.restrict U)) atTop (𝓝 0) :=
  tendsto_eLpNorm_of_le (fun n => (eLpNorm_le_sobolevNorm hU (hf n)).trans
    (ENNReal.ofReal_le_ofReal (hle n))) hb

theorem end_tendsto {dir : EndDirection} {N : ℝ} {m : ℕ} (hm : 1 ≤ m) {f : ℕ → PlaneCoord → ℝ}
    (hf : ∀ n, IsEndSobolev (dir.region N) m (f n)) {b : ℕ → ℝ}
    (hle : ∀ n, endSobolevNorm (dir.region N) m (f n) ≤ b n) (hb : Tendsto b atTop (𝓝 0)) :
    Tendsto (fun n => eLpNorm (f n) 2 (volume.restrict (dir.region N).period)) atTop (𝓝 0) :=
  tendsto_eLpNorm_of_le (fun n => (eLpNorm_le_endNorm hm (hf n)).trans
    (ENNReal.ofReal_le_ofReal (hle n))) hb

theorem chart_aesm {U : Set PlaneCoord} {m : ℕ} {f : PlaneCoord → ℝ}
    (hf : IsChartSobolev U m 2 f) : AEStronglyMeasurable f (volume.restrict U) :=
  sobolev_aesm hf

theorem end_aesm {dir : EndDirection} {N : ℝ} {m : ℕ} (hm : 1 ≤ m) {f : PlaneCoord → ℝ}
    (hf : IsEndSobolev (dir.region N) m f) :
    AEStronglyMeasurable f (volume.restrict (dir.region N).period) := by
  obtain ⟨-, F, hF⟩ := hf
  have h00 := zero_mem_multiIndices m
  have h0 : f =ᵐ[volume.restrict (dir.region N).strip] F (0, 0) := (hF _ h00).1
  have h0' : f =ᵐ[volume.restrict (dir.region N).period] F (0, 0) :=
    h0.filter_mono (ae_mono
      (ImplicitAtlas.Impl.Full.EL.CylindricalFredholm.Realization.Op.period_le_strip dir N))
  exact (endJet_memLp hm hF h00).aestronglyMeasurable.congr h0'.symm

theorem chartNorm_ae_zero {U : Set PlaneCoord} (hU : IsOpen U) (m : ℕ) {f : PlaneCoord → ℝ}
    (h : ∀ᵐ y ∂volume.restrict U, f y = 0) : chartSobolevNorm U m 2 f = 0 := by
  have h' : f =ᵐ[volume.restrict U] fun _ => 0 := h
  rw [chartSobolevNorm_congr_ae h']
  exact ImplicitAtlas.Full.EL.Impl.SobolevSectionsBanach.Algebra.chartNorm_zero _ hU _ _
    exponentTwo

theorem endNorm_ae_zero {dir : EndDirection} {N : ℝ} {m : ℕ} (hm : 1 ≤ m) {f : PlaneCoord → ℝ}
    (hf : IsEndPeriodic (dir.region N) f)
    (h : ∀ᵐ y ∂volume.restrict (dir.region N).period, f y = 0) :
    endSobolevNorm (dir.region N) m f = 0 := by
  have h' : f =ᵐ[volume.restrict (dir.region N).strip] fun _ => 0 := by
    filter_upwards [ae_strip_of_period h, ae_eq_redPeriod hf] with y h1 h2
    rw [← h2, h1]
  rw [endNorm_congr_ae h']
  exact endNorm_zero (dir := dir) (N := N) hm

/-- Pointwise limit argument: if the sources tend to zero and the images tend to `c`, then
`c = 0`. -/
theorem eq_zero_of_mulVec_tendsto {M : Matrix ι ι ℝ} {v : ℕ → ι → ℝ} {c : ℝ} {i : ι}
    (hv : ∀ j, Tendsto (fun m => v m j) atTop (𝓝 0))
    (h : Tendsto (fun m => (M *ᵥ v m) i - c) atTop (𝓝 0)) : c = 0 := by
  have h1 : Tendsto (fun m => (M *ᵥ v m) i) atTop (𝓝 0) := by
    have := tendsto_finset_sum Finset.univ (fun j _ => (hv j).const_mul (M i j))
    simpa [Matrix.mulVec, dotProduct] using this
  have h2 := h1.sub h
  simp only [sub_sub_cancel, sub_zero] at h2
  exact tendsto_nhds_unique tendsto_const_nhds h2

/-- A core or disc component: if all source components tend to zero in `L²` and the difference
of the images with `η` tends to zero in `L²`, then `η` vanishes. -/
theorem limit_zero {α : Type*} [MeasurableSpace α] {μ : Measure α} (M : α → Matrix ι ι ℝ)
    (v : ℕ → α → ι → ℝ) (η : α → ℝ) (i : ι)
    (hv : ∀ n j, AEStronglyMeasurable (fun y => v n y j) μ)
    (hv0 : ∀ j, Tendsto (fun n => eLpNorm (fun y => v n y j) 2 μ) atTop (𝓝 0))
    (hd : ∀ n, AEStronglyMeasurable (fun y => (M y *ᵥ v n y) i - η y) μ)
    (hd0 : Tendsto (fun n => eLpNorm (fun y => (M y *ᵥ v n y) i - η y) 2 μ) atTop (𝓝 0)) :
    ∀ᵐ y ∂μ, η y = 0 := by
  obtain ⟨ns, -, h⟩ := common_ae (J := Option ι)
    (fun j n y => j.elim ((M y *ᵥ v n y) i - η y) (fun j => v n y j))
    (fun j n => by
      cases j with
      | none => exact hd n
      | some j => exact hv n j)
    (fun j => by
      cases j with
      | none => exact hd0
      | some j => exact hv0 j)
  filter_upwards [ae_all_iff.2 h] with y hy
  exact eq_zero_of_mulVec_tendsto (M := M y) (v := fun m => v (ns m) y) (i := i)
    (fun j => hy (some j)) (hy none)

theorem puncturedNorm_le (D : CylindricalEllipticData ι) (m : ℕ) (s : SectionFamily D.A ι)
    (a : D.A) (i : ι) :
    chartSobolevNorm (D.puncturedCore a) m 2 (fun x => s a x i) ≤ D.puncturedSobolevNorm m 2 s :=
  (sobolevNorm_le_vec (s a) i).trans (Finset.single_le_sum
    (f := fun a => chartSobolevNormVec (D.puncturedCore a) m 2 (s a))
    (fun _ _ => sobolevNormVec_nonneg _ _ _) (Finset.mem_univ a))

theorem endVecNorm_nonneg (r : CylinderRegion) (m : ℕ) (f : PlaneCoord → ι → ℝ) :
    0 ≤ endSobolevNormVec r m f :=
  Finset.sum_nonneg fun _ _ => endNorm_nonneg _ _ _

theorem endNorm_le_vec (r : CylinderRegion) (m : ℕ) (f : PlaneCoord → ι → ℝ) (i : ι) :
    endSobolevNorm r m (fun x => f x i) ≤ endSobolevNormVec r m f :=
  Finset.single_le_sum (f := fun i => endSobolevNorm r m (fun x => f x i))
    (fun _ _ => endNorm_nonneg _ _ _) (Finset.mem_univ i)

section Closed

variable {L k δb δm} (hD : L.data.Admissible k δb δm)

theorem ordSummand_nonneg (u : OrdinaryTuple L.data) (e : L.data.E) :
    0 ≤ (match ordinaryEndModel L.data δb δm e with
      | none => chartSobolevNormVec bubbleDisc k 2 (u.2 e)
      | some _ => endSobolevNormVec (L.data.endData e).region k (u.2 e)) := by
  cases ordinaryEndModel L.data δb δm e with
  | none => exact sobolevNormVec_nonneg _ _ _
  | some _ => exact endVecNorm_nonneg _ _ _

theorem tgtSummand_nonneg (η : OrdinaryTuple L.data) (e : L.data.E) :
    0 ≤ (match ordinaryEndModel L.data δb δm e with
      | none => chartSobolevNormVec bubbleDisc (k - 1) 2 (η.2 e)
      | some δ => endSobolevNormVec (L.data.endData e).region (k - 1)
          (fun y => Real.exp (δ * (L.data.endData e).region.distance y) • η.2 e y)) := by
  cases ordinaryEndModel L.data δb δm e with
  | none => exact sobolevNormVec_nonneg _ _ _
  | some _ => exact endVecNorm_nonneg _ _ _

include hD in
theorem ordImg_closed (hdec : L.endDecay) (u : ℕ → OrdinaryTuple L.data)
    (η : OrdinaryTuple L.data) (hu : ∀ n, u n ∈ ordinarySrcSections L.data k δb δm)
    (hη : η ∈ ordinaryTgtSections L.data k δb δm)
    (hn : Tendsto (fun n => ordinarySrcNorm L.data k δb δm (u n)) atTop (𝓝 0))
    (hm : Tendsto (fun n => ordinaryTgtNorm L.data k δb δm (ordImg L δb δm (u n) - η))
      atTop (𝓝 0)) :
    ordinaryTgtNorm L.data k δb δm η = 0 := by
  have hk : 1 ≤ k := order_one hD
  have hk' : 1 ≤ k - 1 := order_pred_one_le hD
  have hF := fun n => ordImg_mem hD hdec (hu n)
  have hcoreSrc : ∀ n a, chartSobolevNormVec (L.data.puncturedCore a) k 2 ((u n).1 a) ≤
      ordinarySrcNorm L.data k δb δm (u n) := by
    intro n a
    refine le_trans (Finset.single_le_sum
      (f := fun a => chartSobolevNormVec (L.data.puncturedCore a) k 2 ((u n).1 a))
      (fun _ _ => sobolevNormVec_nonneg _ _ _) (Finset.mem_univ a)) ?_
    exact le_add_of_nonneg_right (Finset.sum_nonneg fun e _ => ordSummand_nonneg (u n) e)
  have hendSrc : ∀ n e, (match ordinaryEndModel L.data δb δm e with
      | none => chartSobolevNormVec bubbleDisc k 2 ((u n).2 e)
      | some _ => endSobolevNormVec (L.data.endData e).region k ((u n).2 e)) ≤
      ordinarySrcNorm L.data k δb δm (u n) := by
    intro n e
    refine le_trans (Finset.single_le_sum (f := fun e => (match ordinaryEndModel L.data δb δm e with
        | none => chartSobolevNormVec bubbleDisc k 2 ((u n).2 e)
        | some _ => endSobolevNormVec (L.data.endData e).region k ((u n).2 e)))
      (fun e _ => ordSummand_nonneg (u n) e) (Finset.mem_univ e)) ?_
    exact le_add_of_nonneg_left (Finset.sum_nonneg fun _ _ => sobolevNormVec_nonneg _ _ _)
  have hcoreTgt : ∀ n a i, chartSobolevNorm (L.data.puncturedCore a) (k - 1) 2
      (fun y => (ordImg L δb δm (u n) - η).1 a y i) ≤
      ordinaryTgtNorm L.data k δb δm (ordImg L δb δm (u n) - η) := by
    intro n a i
    refine le_trans (puncturedNorm_le L.data (k - 1) (ordImg L δb δm (u n) - η).1 a i) ?_
    exact le_add_of_nonneg_right (Finset.sum_nonneg fun e _ => tgtSummand_nonneg _ e)
  have hendTgt : ∀ n e, (match ordinaryEndModel L.data δb δm e with
      | none => chartSobolevNormVec bubbleDisc (k - 1) 2 ((ordImg L δb δm (u n) - η).2 e)
      | some δ => endSobolevNormVec (L.data.endData e).region (k - 1)
          (fun y => Real.exp (δ * (L.data.endData e).region.distance y) •
            (ordImg L δb δm (u n) - η).2 e y)) ≤
      ordinaryTgtNorm L.data k δb δm (ordImg L δb δm (u n) - η) := by
    intro n e
    refine le_trans (Finset.single_le_sum (f := fun e => (match ordinaryEndModel L.data δb δm e with
        | none => chartSobolevNormVec bubbleDisc (k - 1) 2 ((ordImg L δb δm (u n) - η).2 e)
        | some δ => endSobolevNormVec (L.data.endData e).region (k - 1)
            (fun y => Real.exp (δ * (L.data.endData e).region.distance y) •
              (ordImg L δb δm (u n) - η).2 e y)))
      (fun e _ => tgtSummand_nonneg _ e) (Finset.mem_univ e)) ?_
    exact le_add_of_nonneg_left (Finset.sum_nonneg fun _ _ => sobolevNormVec_nonneg _ _ _)
  -- the core components vanish
  have core0 : ∀ a i, ∀ᵐ y ∂volume.restrict (L.data.puncturedCore a), η.1 a y i = 0 := by
    intro a i
    have hU := hD.isOpen_puncturedCore a
    refine limit_zero (L.coreZ a) (fun n => (u n).1 a) (fun y => η.1 a y i) i
      (fun n j => chart_aesm ((hu n).1.2 a j))
      (fun j => chart_tendsto hU (fun n => (hu n).1.2 a j)
        (fun n => (sobolevNorm_le_vec ((u n).1 a) j).trans (hcoreSrc n a)) hn)
      (fun n => ?_) ?_
    · exact chart_aesm (sobolev_sub hU ((hF n).1.2 a i) (hη.1.2 a i))
    · exact chart_tendsto hU (fun n => sobolev_sub hU ((hF n).1.2 a i) (hη.1.2 a i))
        (fun n => hcoreTgt n a i) hm
  have hterm : ∀ e, (match ordinaryEndModel L.data δb δm e with
      | none => chartSobolevNormVec bubbleDisc (k - 1) 2 (η.2 e)
      | some δ => endSobolevNormVec (L.data.endData e).region (k - 1)
          (fun y => Real.exp (δ * (L.data.endData e).region.distance y) • η.2 e y)) = 0 := by
    intro e
    cases h : (L.data.endData e).spectral with
    | bubble J A =>
      have hmod := model_bubble L δb δm h
      simp only [hmod]
      have hopen : IsOpen bubbleDisc := Metric.isOpen_ball
      have hsrc : ∀ n j, IsChartSobolev bubbleDisc k 2 (fun y => (u n).2 e y j) := by
        intro n j
        have hs := (hu n).2.1 e
        simp only [hmod] at hs
        exact hs.1 j
      have himg : ∀ n i, IsChartSobolev bubbleDisc (k - 1) 2
          (fun y => (ordImg L δb δm (u n)).2 e y i) := by
        intro n i
        have hs := (hF n).2.1 e
        simp only [hmod] at hs
        exact hs i
      have hηs : ∀ i, IsChartSobolev bubbleDisc (k - 1) 2 (fun y => η.2 e y i) := by
        intro i
        have hs := hη.2.1 e
        simp only [hmod] at hs
        exact hs i
      have e1 : ∀ n y, (ordImg L δb δm (u n)).2 e y = bubbleCoeff L e y *ᵥ (u n).2 e y := by
        intro n y
        simp only [ordImg, hmod]
      refine Finset.sum_eq_zero fun i _ => chartNorm_ae_zero hopen _ ?_
      refine limit_zero (bubbleCoeff L e) (fun n => (u n).2 e) (fun y => η.2 e y i) i
        (fun n j => chart_aesm (hsrc n j))
        (fun j => chart_tendsto hopen (fun n => hsrc n j) (fun n => by
          refine (sobolevNorm_le_vec ((u n).2 e) j).trans ?_
          have := hendSrc n e
          simpa only [hmod] using this) hn)
        (fun n => ?_) ?_
      · refine (chart_aesm (sobolev_sub hopen (himg n i) (hηs i))).congr
          (Eventually.of_forall fun y => ?_)
        show (ordImg L δb δm (u n)).2 e y i - η.2 e y i = _
        rw [e1]
      · have h2 : Tendsto (fun n => eLpNorm (fun y => (ordImg L δb δm (u n)).2 e y i - η.2 e y i)
            2 (volume.restrict bubbleDisc)) atTop (𝓝 0) := by
          refine chart_tendsto hopen (fun n => sobolev_sub hopen (himg n i) (hηs i))
            (fun n => ?_) hm
          refine (sobolevNorm_le_vec ((ordImg L δb δm (u n) - η).2 e) i).trans ?_
          have := hendTgt n e
          simpa only [hmod] using this
        refine h2.congr fun n => ?_
        simp only [e1]
    | main A =>
      have hmod := model_main L δb δm h
      simp only [hmod]
      set dir := (L.data.endData e).direction
      set N := (L.data.endData e).start
      have hreg : (L.data.endData e).region = dir.region N := rfl
      have hsrc : ∀ n j, IsEndSobolev (dir.region N) k (fun y => (u n).2 e y j) := by
        intro n j
        have hs := (hu n).2.1 e
        simp only [hmod] at hs
        exact hs j
      have himg : ∀ n i, IsEndSobolev (dir.region N) (k - 1) (fun y =>
          (Real.exp (δm * (L.data.endData e).region.distance y) •
            (ordImg L δb δm (u n)).2 e y) i) := by
        intro n i
        have hs := (hF n).2.1 e
        simp only [hmod] at hs
        exact hs i
      have hηs : ∀ i, IsEndSobolev (dir.region N) (k - 1) (fun y =>
          (Real.exp (δm * (L.data.endData e).region.distance y) • η.2 e y) i) := by
        intro i
        have hs := hη.2.1 e
        simp only [hmod] at hs
        exact hs i
      have hsub : ∀ n i, IsEndSobolev (dir.region N) (k - 1) (fun y =>
          (Real.exp (δm * (L.data.endData e).region.distance y) •
            (ordImg L δb δm (u n)).2 e y) i -
          (Real.exp (δm * (L.data.endData e).region.distance y) • η.2 e y) i) :=
        fun n i => endSobolev_sub hk' (himg n i) (hηs i)
      let M : PlaneCoord → Matrix ι ι ℝ := fun y =>
        Real.exp (δm * (L.data.endData e).region.distance y) • (L.ends e).Z y
      let v : ℕ → PlaneCoord → ι → ℝ := fun n y =>
        Real.exp (-δm * (L.data.endData e).region.distance y) • (u n).2 e y
      have e1 : ∀ n y i, (Real.exp (δm * (L.data.endData e).region.distance y) •
          (ordImg L δb δm (u n)).2 e y) i = (M y *ᵥ v n y) i := by
        intro n y i
        simp only [ordImg, hmod, M, v, Matrix.smul_mulVec_assoc]
      refine Finset.sum_eq_zero fun i _ => endNorm_ae_zero hk' (hηs i).1 ?_
      have h0 : ∀ᵐ y ∂volume.restrict (dir.region N).period,
          (Real.exp (δm * (L.data.endData e).region.distance y) • η.2 e y) i = 0 := by
        have hexpm : ∀ c : ℝ, Measurable fun y : PlaneCoord =>
            Real.exp (c * (L.data.endData e).region.distance y) := fun c =>
          (Real.continuous_exp.comp (continuous_const.mul
            (L.data.endData e).region.continuous_distance)).measurable
        -- the source sequence tends to zero almost everywhere along subsequences
        obtain ⟨ns, -, hns⟩ := common_ae (J := Option ι) (μ := volume.restrict (dir.region N).period)
          (fun j n y => j.elim
            ((M y *ᵥ v n y) i - (Real.exp (δm * (L.data.endData e).region.distance y) •
              η.2 e y) i)
            (fun j => (u n).2 e y j))
          (fun j n => by
            cases j with
            | none =>
              refine (end_aesm hk' (hsub n i)).congr (Eventually.of_forall fun y => ?_)
              simp only [e1, Option.elim_none]
            | some j => exact end_aesm hk (hsrc n j))
          (fun j => by
            cases j with
            | none =>
              have h2 := end_tendsto (dir := dir) (N := N) hk' (fun n => hsub n i)
                (b := fun n => ordinaryTgtNorm L.data k δb δm (ordImg L δb δm (u n) - η))
                (fun n => by
                  have e2 : (fun y => (Real.exp (δm * (L.data.endData e).region.distance y) •
                        (ordImg L δb δm (u n)).2 e y) i -
                      (Real.exp (δm * (L.data.endData e).region.distance y) • η.2 e y) i) =
                      fun y => (Real.exp (δm * (L.data.endData e).region.distance y) •
                        (ordImg L δb δm (u n) - η).2 e y) i := by
                    funext y
                    show _ = (Real.exp (δm * (L.data.endData e).region.distance y) •
                      ((ordImg L δb δm (u n)).2 e y - η.2 e y)) i
                    rw [smul_sub]
                    rfl
                  rw [e2]
                  refine (endNorm_le_vec _ _ (fun y => Real.exp (δm *
                    (L.data.endData e).region.distance y) •
                      (ordImg L δb δm (u n) - η).2 e y) i).trans ?_
                  have := hendTgt n e
                  simpa only [hmod] using this) hm
              refine h2.congr fun n => ?_
              simp only [e1, Option.elim_none]
            | some j =>
              exact end_tendsto (dir := dir) (N := N) hk (fun n => hsrc n j)
                (b := fun n => ordinarySrcNorm L.data k δb δm (u n)) (fun n => by
                  refine (endNorm_le_vec _ _ ((u n).2 e) j).trans ?_
                  have := hendSrc n e
                  simpa only [hmod] using this) hn)
        filter_upwards [ae_all_iff.2 hns] with y hy
        refine eq_zero_of_mulVec_tendsto (M := M y) (v := fun m => v (ns m) y) (i := i)
          (fun j => ?_) (hy none)
        have h3 : Tendsto (fun m => (u (ns m)).2 e y j) atTop (𝓝 0) := hy (some j)
        have h4 := h3.const_mul (Real.exp (-δm * (L.data.endData e).region.distance y))
        rw [mul_zero] at h4
        exact h4
      exact h0
  have h1 : L.data.puncturedSobolevNorm (k - 1) 2 η.1 = 0 :=
    Finset.sum_eq_zero fun a _ => Finset.sum_eq_zero fun i _ =>
      chartNorm_ae_zero (hD.isOpen_puncturedCore a) _ (core0 a i)
  unfold ordinaryTgtNorm
  rw [h1, zero_add]
  exact Finset.sum_eq_zero fun e _ => hterm e

include hD in
theorem wImg_closed (hdec : L.endDecay) (s : ℕ → SrcTuple L.data) (η : TgtTuple L.data)
    (hs : ∀ n, s n ∈ srcSections L.data k δb δm) (hη : η ∈ tgtSections L.data k δb δm)
    (hn : Tendsto (fun n => srcNorm L.data k (s n)) atTop (𝓝 0))
    (hm : Tendsto (fun n => tgtNorm L.data k δb δm (wImg L δb δm (s n) - η)) atTop (𝓝 0)) :
    tgtNorm L.data k δb δm η = 0 := by
  have hk : 1 ≤ k := order_one hD
  have hk' : 1 ≤ k - 1 := order_pred_one_le hD
  have hF := fun n => wImg_mem hD hdec (hs n)
  have hsnn : ∀ (t : SrcTuple L.data) (e : L.data.E), 0 ≤ (∑ i, |t.2.1 e i|) +
      endSobolevNormVec (L.data.endData e).region k (t.2.2 e) := fun t e =>
    add_nonneg (Finset.sum_nonneg fun _ _ => abs_nonneg _) (endVecNorm_nonneg _ _ _)
  have hcoreSrc : ∀ n a, chartSobolevNormVec (L.data.puncturedCore a) k 2 ((s n).1 a) ≤
      srcNorm L.data k (s n) := by
    intro n a
    refine le_trans (Finset.single_le_sum
      (f := fun a => chartSobolevNormVec (L.data.puncturedCore a) k 2 ((s n).1 a))
      (fun _ _ => sobolevNormVec_nonneg _ _ _) (Finset.mem_univ a)) ?_
    exact le_add_of_nonneg_right (Finset.sum_nonneg fun e _ => hsnn (s n) e)
  have hendSrc : ∀ n e, (∑ i, |(s n).2.1 e i|) +
      endSobolevNormVec (L.data.endData e).region k ((s n).2.2 e) ≤ srcNorm L.data k (s n) := by
    intro n e
    refine le_trans (Finset.single_le_sum (f := fun e => (∑ i, |(s n).2.1 e i|) +
      endSobolevNormVec (L.data.endData e).region k ((s n).2.2 e))
      (fun e _ => hsnn (s n) e) (Finset.mem_univ e)) ?_
    exact le_add_of_nonneg_left (Finset.sum_nonneg fun _ _ => sobolevNormVec_nonneg _ _ _)
  have core0 : ∀ a i, ∀ᵐ y ∂volume.restrict (L.data.puncturedCore a), η.1 a y i = 0 := by
    intro a i
    have hU := hD.isOpen_puncturedCore a
    refine limit_zero (L.coreZ a) (fun n => (s n).1 a) (fun y => η.1 a y i) i
      (fun n j => chart_aesm ((hs n).1.2 a j))
      (fun j => chart_tendsto hU (fun n => (hs n).1.2 a j)
        (fun n => (sobolevNorm_le_vec ((s n).1 a) j).trans (hcoreSrc n a)) hn)
      (fun n => ?_) ?_
    · exact chart_aesm (sobolev_sub hU ((hF n).1.2 a i) (hη.1.2 a i))
    · refine chart_tendsto hU (fun n => sobolev_sub hU ((hF n).1.2 a i) (hη.1.2 a i))
        (fun n => ?_) hm
      refine le_trans (puncturedNorm_le L.data (k - 1) (wImg L δb δm (s n) - η).1 a i) ?_
      exact le_add_of_nonneg_right (Finset.sum_nonneg fun e _ => endVecNorm_nonneg _ _ _)
  have hterm : ∀ e, endSobolevNormVec (L.data.endData e).region (k - 1)
      (tgtWeighted L.data δb δm η e) = 0 := by
    intro e
    set dir := (L.data.endData e).direction
    set N := (L.data.endData e).start
    set w := L.data.endWeight δb δm e with hw
    have hsrc : ∀ n j, IsEndSobolev (dir.region N) k (fun y => (s n).2.2 e y j) :=
      fun n j => (hs n).2.2.1 e j
    have himg : ∀ n i, IsEndSobolev (dir.region N) (k - 1)
        (fun y => tgtWeighted L.data δb δm (wImg L δb δm (s n)) e y i) :=
      fun n i => (hF n).2.1 e i
    have hηs : ∀ i, IsEndSobolev (dir.region N) (k - 1)
        (fun y => tgtWeighted L.data δb δm η e y i) := fun i => hη.2.1 e i
    have hsub : ∀ n i, IsEndSobolev (dir.region N) (k - 1) (fun y =>
        tgtWeighted L.data δb δm (wImg L δb δm (s n)) e y i -
          tgtWeighted L.data δb δm η e y i) :=
      fun n i => endSobolev_sub hk' (himg n i) (hηs i)
    let M : PlaneCoord → Matrix ι ι ℝ := fun y =>
      Real.exp (w * (L.data.endData e).region.distance y) • (L.ends e).Z y
    let v : ℕ → PlaneCoord → ι → ℝ := fun n y => srcEndExpr L.data δb δm (s n) e y
    have e1 : ∀ n y i, tgtWeighted L.data δb δm (wImg L δb δm (s n)) e y i =
        (M y *ᵥ v n y) i := by
      intro n y i
      simp only [tgtWeighted, wImg, M, v, hw, Matrix.smul_mulVec_assoc]
    have hc : ∀ j, Tendsto (fun n => (s n).2.1 e j) atTop (𝓝 0) := by
      intro j
      refine squeeze_zero_norm (fun n => ?_) hn
      rw [Real.norm_eq_abs]
      refine le_trans ?_ (hendSrc n e)
      exact (Finset.single_le_sum (f := fun i => |(s n).2.1 e i|) (fun _ _ => abs_nonneg _)
        (Finset.mem_univ j)).trans (le_add_of_nonneg_right (endVecNorm_nonneg _ _ _))
    refine Finset.sum_eq_zero fun i _ => endNorm_ae_zero hk' (hηs i).1 ?_
    obtain ⟨ns, hns_mono, hns⟩ := common_ae (J := Option ι)
      (μ := volume.restrict (dir.region N).period)
      (fun j n y => j.elim ((M y *ᵥ v n y) i - tgtWeighted L.data δb δm η e y i)
        (fun j => (s n).2.2 e y j))
      (fun j n => by
        cases j with
        | none =>
          refine (end_aesm hk' (hsub n i)).congr (Eventually.of_forall fun y => ?_)
          simp only [e1, Option.elim_none]
        | some j => exact end_aesm hk (hsrc n j))
      (fun j => by
        cases j with
        | none =>
          have h2 := end_tendsto (dir := dir) (N := N) hk' (fun n => hsub n i)
            (b := fun n => tgtNorm L.data k δb δm (wImg L δb δm (s n) - η))
            (fun n => by
              have e2 : (fun y => tgtWeighted L.data δb δm (wImg L δb δm (s n)) e y i -
                  tgtWeighted L.data δb δm η e y i) =
                  fun y => tgtWeighted L.data δb δm (wImg L δb δm (s n) - η) e y i := by
                funext y
                have e3 : tgtWeighted L.data δb δm (wImg L δb δm (s n) - η) e y =
                    tgtWeighted L.data δb δm (wImg L δb δm (s n)) e y -
                      tgtWeighted L.data δb δm η e y := by
                  show _ • ((wImg L δb δm (s n)).2 e y - η.2 e y) = _
                  rw [smul_sub]
                  rfl
                rw [e3]
                rfl
              rw [e2]
              refine (endNorm_le_vec _ _ (tgtWeighted L.data δb δm
                (wImg L δb δm (s n) - η) e) i).trans ?_
              refine le_trans (Finset.single_le_sum (f := fun e =>
                endSobolevNormVec (L.data.endData e).region (k - 1)
                  (tgtWeighted L.data δb δm (wImg L δb δm (s n) - η) e))
                (fun _ _ => endVecNorm_nonneg _ _ _) (Finset.mem_univ e)) ?_
              exact le_add_of_nonneg_left
                (Finset.sum_nonneg fun _ _ => sobolevNormVec_nonneg _ _ _)) hm
          refine h2.congr fun n => ?_
          simp only [e1, Option.elim_none]
        | some j =>
          exact end_tendsto (dir := dir) (N := N) hk (fun n => hsrc n j)
            (b := fun n => srcNorm L.data k (s n)) (fun n => by
              refine (endNorm_le_vec _ _ ((s n).2.2 e) j).trans ?_
              refine le_trans ?_ (hendSrc n e)
              exact le_add_of_nonneg_left (Finset.sum_nonneg fun _ _ => abs_nonneg _)) hn)
    filter_upwards [ae_all_iff.2 hns] with y hy
    refine eq_zero_of_mulVec_tendsto (M := M y) (v := fun m => v (ns m) y) (i := i)
      (fun j => ?_) (hy none)
    have h3 : Tendsto (fun m => (s (ns m)).2.2 e y j) atTop (𝓝 0) := hy (some j)
    have h4 := ((hc j).comp hns_mono.tendsto_atTop).add
      (h3.const_mul (Real.exp (-w * (L.data.endData e).region.distance y)))
    rw [mul_zero, add_zero] at h4
    exact h4
  have h1 : L.data.puncturedSobolevNorm (k - 1) 2 η.1 = 0 :=
    Finset.sum_eq_zero fun a _ => Finset.sum_eq_zero fun i _ =>
      chartNorm_ae_zero (hD.isOpen_puncturedCore a) _ (core0 a i)
  unfold tgtNorm
  rw [h1, zero_add]
  exact Finset.sum_eq_zero fun e _ => hterm e

end Closed

/-! ### The weak equation after removing the order zero coefficient -/

theorem locInt_mul {U : Set PlaneCoord} (hU : IsOpen U) {c f : PlaneCoord → ℝ}
    (hc : ContinuousOn c U) (hf : LocallyIntegrableOn f U volume) :
    LocallyIntegrableOn (fun x => c x * f x) U volume := by
  rw [locallyIntegrableOn_iff hU.isLocallyClosed] at hf ⊢
  intro K hKU hK
  have hfK := hf K hKU hK
  obtain ⟨C, hC⟩ := hK.exists_bound_of_continuousOn (hc.mono hKU)
  refine Integrable.mono' (hfK.norm.const_mul C)
    (((hc.mono hKU).aestronglyMeasurable hK.measurableSet).mul hfK.aestronglyMeasurable) ?_
  refine (ae_restrict_mem hK.measurableSet).mono fun x hx => ?_
  rw [norm_mul]
  exact mul_le_mul_of_nonneg_right (hC x hx) (norm_nonneg _)

theorem weakEquation_connectionPart (P : ChartFirstOrder ι) {U : Set PlaneCoord} (hU : IsOpen U)
    (hP : P.SmoothEllipticOn U) {Z : PlaneCoord → Matrix ι ι ℝ}
    (hZ : ∀ i j, SmoothOnAll U (fun y => Z y i j)) {u η : PlaneCoord → ι → ℝ}
    (h : P.WeakEquation U u η) :
    (connectionPart P Z).WeakEquation U u (fun y => η y - Z y *ᵥ u y) := by
  have hZc : ∀ i j, ContinuousOn (fun y => Z y i j) U := fun i j => (hZ i j 0).continuousOn
  have hcomp : ∀ i j, LocallyIntegrableOn (fun x => Z x i j * u x j) U volume := fun i j =>
    locInt_mul hU (hZc i j) (locInt_apply hU h.1 j)
  have hZu : LocallyIntegrableOn (fun y => Z y *ᵥ u y) U volume := by
    have e : (fun x => Z x *ᵥ u x) =
        fun x => ∑ i, (∑ j, Z x i j * u x j) • (Pi.single i (1 : ℝ) : ι → ℝ) := by
      funext x i'
      rw [Finset.sum_apply]
      simp only [Pi.smul_apply, Pi.single_apply, smul_eq_mul, mul_ite, mul_one, mul_zero,
        Finset.sum_ite_eq, Finset.mem_univ, if_true]
      rfl
    rw [e, locallyIntegrableOn_iff hU.isLocallyClosed]
    intro K hKU hK
    refine integrable_finset_sum _ fun i _ => Integrable.smul_const
      (integrable_finset_sum _ fun j _ => ?_) _
    exact (locallyIntegrableOn_iff hU.isLocallyClosed).1 (hcomp i j) K hKU hK
  refine ⟨h.1, h.2.1.sub hZu, fun b φ hφ => ?_⟩
  have h0 := h.2.2 b φ hφ
  unfold ChartFirstOrder.defect nodeDefectPairing at h0 ⊢
  have e1 : ∀ x a, (connectionPart P Z).adjointTest b φ x a =
      P.adjointTest b φ x a - Z x b a * φ x := by
    intro x a
    rw [adjointTest_apply, adjointTest_apply]
    show (P.B x b a - Z x b a) * φ x -
        ∑ d : Fin 2, fderiv ℝ (fun y => P.A y d b a * φ y) x (planeDir d) = _
    ring
  have hi1 := adjoint_integrable P hU hP h.1 b hφ
  have hi2 : IntegrableOn (fun x => (Z x *ᵥ u x) b * φ x) U volume := by
    have e : (fun x => (Z x *ᵥ u x) b) = fun x => ∑ j, Z x b j * u x j := rfl
    refine hφ.integrableOn_mul hU ?_
    rw [e, locallyIntegrableOn_iff hU.isLocallyClosed]
    intro K hKU hK
    exact integrable_finset_sum _ fun j _ =>
      (locallyIntegrableOn_iff hU.isLocallyClosed).1 (hcomp b j) K hKU hK
  have hi3 : IntegrableOn (fun x => η x b * φ x) U volume :=
    hφ.integrableOn_mul hU (locInt_apply hU h.2.1 b)
  have e2 : (∫ x in U, ∑ a, u x a * (connectionPart P Z).adjointTest b φ x a) =
      (∫ x in U, ∑ a, u x a * P.adjointTest b φ x a) - ∫ x in U, (Z x *ᵥ u x) b * φ x := by
    rw [← integral_sub hi1 hi2]
    refine integral_congr_ae (Eventually.of_forall fun x => ?_)
    have h3 : (Z x *ᵥ u x) b * φ x = ∑ a, u x a * (Z x b a * φ x) := by
      show (∑ a, Z x b a * u x a) * φ x = _
      rw [Finset.sum_mul]
      exact Finset.sum_congr rfl fun a _ => by ring
    show ∑ a, u x a * (connectionPart P Z).adjointTest b φ x a =
      (∑ a, u x a * P.adjointTest b φ x a) - (Z x *ᵥ u x) b * φ x
    rw [h3, ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun a _ => by rw [e1, mul_sub]
  have e3 : (∫ x in U, (η x - Z x *ᵥ u x) b * φ x) =
      (∫ x in U, η x b * φ x) - ∫ x in U, (Z x *ᵥ u x) b * φ x := by
    rw [← integral_sub hi3 hi2]
    refine integral_congr_ae (Eventually.of_forall fun x => ?_)
    show (η x b - (Z x *ᵥ u x) b) * φ x = η x b * φ x - (Z x *ᵥ u x) b * φ x
    ring
  rw [e2, e3]
  linear_combination h0

/-! ### The splitting -/

section Main

variable {L k δb δm} (hD : L.data.Admissible k δb δm) (hdec : L.endDecay)
  (R : ComparisonRealization L.data k δb δm)

include hD hdec in
/-- Bounded operators which multiply every representative by the explicit coefficients. -/
theorem exists_ordinary : ∃ Z : R.XsOrd →L[ℝ] R.XtOrd,
    ∀ x u, R.relSOrd x u → R.relTOrd (Z x) (ordImg L δb δm u) :=
  exists_lift R.classSOrd R.classTOrd (ordL L δb δm) (fun _ hu => ordImg_mem hD hdec hu)
    (fun u η hu hη hn hm => ordImg_closed hD hdec u η hu hη hn hm)

include hD hdec in
theorem exists_weighted : ∃ Z : R.XsW →L[ℝ] R.XtW,
    ∀ x s, R.relSW x s → R.relTW (Z x) (wImg L δb δm s) :=
  exists_lift R.classSW R.classTW (wL L δb δm) (fun _ hs => wImg_mem hD hdec hs)
    (fun s η hs hη hn hm => wImg_closed hD hdec s η hs hη hn hm)

include hD in
/-- Every representative of the image is almost everywhere the explicit formula. -/
theorem ordinary_formula {Z : R.XsOrd →L[ℝ] R.XtOrd}
    (hZ : ∀ x u, R.relSOrd x u → R.relTOrd (Z x) (ordImg L δb δm u))
    {x : R.XsOrd} {u η : OrdinaryTuple L.data} (hu : R.relSOrd x u)
    (hη : R.relTOrd (Z x) η) :
    (∀ a, η.1 a =ᵐ[volume.restrict (L.data.puncturedTarget a)] coreImg L u.1 a) ∧
      ∀ e, (incTgtRep L.data η).2 e =ᵐ[volume.restrict (L.data.endData e).region.strip]
        fun y => (L.ends e).Z y *ᵥ ordinarySrcExpr L.data δb δm u e y := by
  have h := R.classTOrd.rel_add _ _ _ _ hη (R.classTOrd.rel_smul (-1) _ _ (hZ x u hu))
  rw [neg_one_smul, neg_one_smul, ← sub_eq_add_neg, ← sub_eq_add_neg, sub_self] at h
  have h0 : ordinaryTgtNorm L.data k δb δm (η - ordImg L δb δm u) = 0 := by
    rw [← R.classTOrd.norm_rep _ _ h, norm_zero]
  have hv := incTgtRep_ae_zero_of_ordinaryTgtNorm_eq_zero hD R (R.classTOrd.rep_mem _ _ h) h0
  refine ⟨fun a => (hv.1 a).mono fun y hy => sub_eq_zero.1 hy, fun e => ?_⟩
  filter_upwards [hv.2 e,
    ae_restrict_mem (L.data.endData e).region.isOpen_strip.measurableSet] with y hy hm
  rw [incTgt_sub L, Pi.zero_apply, sub_eq_zero] at hy
  rw [hy, incTgt_ordImg L δb δm u e hm]

include hD in
theorem weighted_formula {Z : R.XsW →L[ℝ] R.XtW}
    (hZ : ∀ x s, R.relSW x s → R.relTW (Z x) (wImg L δb δm s))
    {x : R.XsW} {s : SrcTuple L.data} {η : TgtTuple L.data} (hs : R.relSW x s)
    (hη : R.relTW (Z x) η) :
    (∀ a, η.1 a =ᵐ[volume.restrict (L.data.puncturedTarget a)] coreImg L s.1 a) ∧
      ∀ e : L.data.E, η.2 e =ᵐ[volume.restrict (L.data.endData e).region.strip]
        fun y => (L.ends e).Z y *ᵥ srcEndExpr L.data δb δm s e y := by
  have h := R.classTW.rel_add _ _ _ _ hη (R.classTW.rel_smul (-1) _ _ (hZ x s hs))
  rw [neg_one_smul, neg_one_smul, ← sub_eq_add_neg, ← sub_eq_add_neg, sub_self] at h
  have h0 : tgtNorm L.data k δb δm (η - wImg L δb δm s) = 0 := by
    rw [← R.classTW.norm_rep _ _ h, norm_zero]
  have h1 := tgt_ae_eq hD (R.classTW.rep_mem _ _ hη) (R.classTW.rep_mem _ _ (hZ x s hs)) h0
  have h2 : ∀ e : L.data.E, (wImg L δb δm s).2 e =
      fun y => (L.ends e).Z y *ᵥ srcEndExpr L.data δb δm s e y := fun _ => rfl
  refine ⟨fun a => h1.1 a, fun e => ?_⟩
  rw [← h2]
  exact h1.2 e

include hD hdec in
theorem nonempty_zeroOrderPart : Nonempty (ZeroOrderPart L k δb δm R) := by
  obtain ⟨Zo, hZo⟩ := exists_ordinary hD hdec R
  obtain ⟨Zw, hZw⟩ := exists_weighted hD hdec R
  refine ⟨{ ordinary := Zo, weighted := Zw, actsOnRepresentatives := ⟨?_, ?_, ?_, ?_⟩ }⟩
  · intro x u η hu hη
    obtain ⟨h1, h2⟩ := ordinary_formula hD R hZo hu hη
    exact ⟨fun a => h1 a, fun e => h2 e⟩
  · intro x s η hs hη
    obtain ⟨h1, h2⟩ := weighted_formula hD R hZw hs hη
    exact ⟨fun a => h1 a, fun e => h2 e⟩
  · intro x u η hu hη
    obtain ⟨η1, hη1⟩ := R.classTOrd.exists_rep (R.opOrd x)
    have hd := R.classTOrd.rel_add _ _ _ _ hη1 (R.classTOrd.rel_smul (-1) _ _ (hZo x u hu))
    rw [neg_one_smul, neg_one_smul, ← sub_eq_add_neg, ← sub_eq_add_neg] at hd
    have hη' : R.relTOrd (R.opOrd x - Zo x) η := hη
    have h := R.classTOrd.rel_add _ _ _ _ hη' (R.classTOrd.rel_smul (-1) _ _ hd)
    rw [neg_one_smul, neg_one_smul, ← sub_eq_add_neg, ← sub_eq_add_neg, sub_self] at h
    have h0 : ordinaryTgtNorm L.data k δb δm (η - (η1 - ordImg L δb δm u)) = 0 := by
      rw [← R.classTOrd.norm_rep _ _ h, norm_zero]
    have hv := incTgtRep_ae_zero_of_ordinaryTgtNorm_eq_zero hD R (R.classTOrd.rep_mem _ _ h) h0
    have hw := R.realizesOrd x u η1 hu hη1
    refine ⟨fun a => ?_, fun e => ?_⟩
    · have hU := hD.isOpen_puncturedTarget a
      have hsub : L.data.puncturedTarget a ⊆ (L.data.S.chart a).target := fun y hy => hy.1
      have h1 := weakEquation_connectionPart (L.data.op a) hU (core_smooth hD a)
        (Z := L.coreZ a) (fun i j m => (coreZ_smooth hD a i j m).mono hsub) (hw.1 a)
      refine weakEquation_congr _ hU h1 (EventuallyEq.rfl) ?_
      filter_upwards [hv.1 a] with y hy
      have hy' : η.1 a y - (η1.1 a y - L.coreZ a y *ᵥ u.1 a y) = 0 := hy
      exact (sub_eq_zero.1 hy').symm
    · have hU := (L.data.endData e).region.isOpen_strip
      have h1 := weakEquation_connectionPart (L.data.endData e).op hU (end_smooth hD e)
        (Z := (L.ends e).Z) (Z_smooth e) (hw.2 e)
      rw [srcEndExpr_incSrcRep] at h1
      refine weakEquation_congr _ hU h1 (EventuallyEq.rfl) ?_
      filter_upwards [hv.2 e, ae_restrict_mem hU.measurableSet] with y hy hm
      rw [incTgt_sub L, incTgt_sub L, Pi.zero_apply, sub_eq_zero,
        incTgt_ordImg L δb δm u e hm] at hy
      exact hy.symm
  · intro x s η hs hη
    obtain ⟨η1, hη1⟩ := R.classTW.exists_rep (R.opW x)
    have hd := R.classTW.rel_add _ _ _ _ hη1 (R.classTW.rel_smul (-1) _ _ (hZw x s hs))
    rw [neg_one_smul, neg_one_smul, ← sub_eq_add_neg, ← sub_eq_add_neg] at hd
    have hη' : R.relTW (R.opW x - Zw x) η := hη
    have h := R.classTW.rel_add _ _ _ _ hη' (R.classTW.rel_smul (-1) _ _ hd)
    rw [neg_one_smul, neg_one_smul, ← sub_eq_add_neg, ← sub_eq_add_neg, sub_self] at h
    have h0 : tgtNorm L.data k δb δm (η - (η1 - wImg L δb δm s)) = 0 := by
      rw [← R.classTW.norm_rep _ _ h, norm_zero]
    have hv := tgt_ae_eq hD (R.classTW.rep_mem _ _ hη) (R.classTW.rep_mem _ _ hd) h0
    have hw := R.realizesW x s η1 hs hη1
    refine ⟨fun a => ?_, fun e => ?_⟩
    · have hU := hD.isOpen_puncturedTarget a
      have hsub : L.data.puncturedTarget a ⊆ (L.data.S.chart a).target := fun y hy => hy.1
      have h1 := weakEquation_connectionPart (L.data.op a) hU (core_smooth hD a)
        (Z := L.coreZ a) (fun i j m => (coreZ_smooth hD a i j m).mono hsub) (hw.1 a)
      exact weakEquation_congr _ hU h1 (EventuallyEq.rfl) (hv.1 a).symm
    · have hU := (L.data.endData e).region.isOpen_strip
      have h1 := weakEquation_connectionPart (L.data.endData e).op hU (end_smooth hD e)
        (Z := (L.ends e).Z) (Z_smooth e) (hw.2 e)
      exact weakEquation_congr _ hU h1 (EventuallyEq.rfl) (hv.2 e).symm

end Main

theorem proved :
    ∀ (ι : Type) [Fintype ι] [DecidableEq ι] (L : LinearizedDatum ι) (k : ℕ) (δb δm : ℝ),
      L.data.Admissible k δb δm → L.endDecay →
      ∀ R : ComparisonRealization L.data k δb δm,
        Nonempty (ZeroOrderPart L k δb δm R) := by
  intro ι _ _ L k δb δm hD hdec R
  exact nonempty_zeroOrderPart hD hdec R

end ImplicitAtlas.Impl.Full.XP.Completion.FredholmAnalysis.Rows.ZeroOrder.Bound
