import Mathlib
import ImplicitAtlas.Impl.Full.GW.AtlasRegularity.GeometricFamily.Fredholm.NearbyIndex.Weighted.Model.Operator.Chart.Perturb
import ImplicitAtlas.Impl.Full.GW.AtlasRegularity.GeometricFamily.Fredholm.NearbyIndex.Weighted.Model.Operator.Chart.PullJ

/-!
# Smooth elliptic chart operators on `modelChartSystem`

Constructs the first-order chart operator `modelOp` on every chart `a : ModelChart g p` and proves
`SmoothEllipticOn` on the entire chart target (including across node preimages, using
`contDiffOn_pertB` from `Perturb.lean` and `contDiffOn_modelPullJ` from `PullJ.lean`).
-/

noncomputable section
open scoped Manifold ContDiff Topology
open ImplicitAtlas.Full ImplicitAtlas.Full.GW ImplicitAtlas.Full.GW.AtlasFamily
open ImplicitAtlas.Full.GW.AtlasFamily.FredholmParts.Index.Weighted.Model
open ImplicitAtlas.Full.AN ImplicitAtlas.Full.EL
open ImplicitAtlas.Impl.Full.GW.AtlasRegularity.GeometricFamily.Fredholm.NearbyIndex.Weighted.Model.Atlas
open Set Metric Topology Filter

namespace ImplicitAtlas.Impl.Full.GW.AtlasRegularity.GeometricFamily.Fredholm.NearbyIndex.Weighted.Model.Operator.Chart

set_option maxHeartbeats 4000000
set_option maxRecDepth 4000

variable {I : Context} {g : G I}

/-- Linear-map form of `modelJ`. -/
def modelJLin (hg : g.Good) {p : g.D.P} (hp : p ∈ g.D.Ω) (a : ModelChart g p) (y : PlaneCoord) :
    I.R →ₗ[ℝ] I.R where
  toFun := modelJ hg hp a y
  map_add' u v := by unfold modelJ; rw [map_add, map_add, map_add]
  map_smul' r v := by unfold modelJ; simp [map_smul]

/-- Matrix representation of `modelJ` in `G.UnitFrame`. -/
def modelJMat (hg : g.Good) {p : g.D.P} (hp : p ∈ g.D.Ω) (a : ModelChart g p) (y : PlaneCoord) :
    Matrix (G.UnitFrame (I := I)) (G.UnitFrame (I := I)) ℝ :=
  LinearMap.toMatrix' (modelJLin hg hp a y)

lemma modelJMat_mulVec (hg : g.Good) {p : g.D.P} (hp : p ∈ g.D.Ω) (a : ModelChart g p)
    (y : PlaneCoord) (v : I.R) :
    (modelJMat hg hp a y).mulVec v = modelJ hg hp a y v := by
  unfold modelJMat
  rw [← Matrix.toLin'_apply, Matrix.toLin'_toMatrix']
  rfl

lemma modelJMat_sq (hg : g.Good) {p : g.D.P} (hp : p ∈ g.D.Ω) (a : ModelChart g p)
    (y : PlaneCoord) :
    modelJMat hg hp a y * modelJMat hg hp a y = -1 := by
  ext r c
  let e_c : I.R := Pi.single c (1 : ℝ)
  have h1 : ((modelJMat hg hp a y * modelJMat hg hp a y).mulVec e_c) r =
      (modelJMat hg hp a y * modelJMat hg hp a y) r c := mulVec_single_apply _ r c
  have h2 : ((-1 : Matrix (G.UnitFrame (I := I)) (G.UnitFrame (I := I)) ℝ).mulVec e_c) r =
      (-1 : Matrix (G.UnitFrame (I := I)) (G.UnitFrame (I := I)) ℝ) r c := mulVec_single_apply _ r c
  rw [← h1, ← h2]
  exact congrFun (by rw [← Matrix.mulVec_mulVec, modelJMat_mulVec, modelJMat_mulVec,
    modelJ_sq hg hp a y e_c, Matrix.neg_mulVec, Matrix.one_mulVec]) r

lemma contDiffOn_modelJMat (hg : g.Good) {p : g.D.P} (hp : p ∈ g.D.Ω) (a : ModelChart g p)
    (r c : G.UnitFrame (I := I)) :
    ContDiffOn ℝ ∞ (fun y => modelJMat hg hp a y r c) (modelChart hg hp a).target := by
  let e_c : I.R := Pi.single c (1 : ℝ)
  have h := (contDiff_apply ℝ ℝ r).comp_contDiffOn (contDiffOn_modelJ hg hp a e_c)
  refine h.congr fun y _ => ?_
  have h1 : (modelJMat hg hp a y).mulVec e_c r = modelJMat hg hp a y r c :=
    mulVec_single_apply _ r c
  rw [← h1, modelJMat_mulVec]
  rfl

/-- Principal-part coefficient matrices `A y d` of the chart operator. -/
def modelOpA (hg : g.Good) {p : g.D.P} (hp : p ∈ g.D.Ω) (a : ModelChart g p)
    (y : PlaneCoord) (d : Fin 2) :
    Matrix (G.UnitFrame (I := I)) (G.UnitFrame (I := I)) ℝ :=
  (1 / 2 : ℝ) • ((planeDir 0 d) • (1 : Matrix _ _ ℝ) +
    (modelPullJ hg hp a y d) • modelJMat hg hp a y)

/-- Derivative of `σ ↦ modelP (y, σ) (w, 0)` at `0`. -/
def modelP0Lin (hg : g.Good) {p : g.D.P} (hp : p ∈ g.D.Ω) (a : ModelChart g p)
    (y w : PlaneCoord) : I.R →L[ℝ] I.R :=
  fderiv ℝ (fun σ : I.R => modelP hg hp a (y, σ) (w, 0)) 0

/-- Matrix of `modelP0Lin hg hp a y w`. -/
def modelP0Mat (hg : g.Good) {p : g.D.P} (hp : p ∈ g.D.Ω) (a : ModelChart g p)
    (y w : PlaneCoord) : Matrix (G.UnitFrame (I := I)) (G.UnitFrame (I := I)) ℝ :=
  LinearMap.toMatrix' (modelP0Lin hg hp a y w).toLinearMap

lemma modelP0Mat_mulVec (hg : g.Good) {p : g.D.P} (hp : p ∈ g.D.Ω) (a : ModelChart g p)
    (y w : PlaneCoord) (σ : I.R) :
    (modelP0Mat hg hp a y w).mulVec σ = modelP0Lin hg hp a y w σ := by
  unfold modelP0Mat
  rw [← Matrix.toLin'_apply, Matrix.toLin'_toMatrix']
  rfl

lemma contDiffOn_modelP0Mat (hg : g.Good) {p : g.D.P} (hp : p ∈ g.D.Ω) (a : ModelChart g p)
    {w : PlaneCoord → PlaneCoord} (hw : ContDiffOn ℝ ∞ w (modelChart hg hp a).target)
    (r c : G.UnitFrame (I := I)) :
    ContDiffOn ℝ ∞ (fun y => modelP0Mat hg hp a y (w y) r c) (modelChart hg hp a).target := by
  intro y₀ hy₀
  let e_c : I.R := Pi.single c (1 : ℝ)
  let F : (PlaneCoord × I.R) × (PlaneCoord × I.R) → I.R := fun q => modelP hg hp a q.1 q.2
  have hF_on : ContDiffOn ℝ ∞ F (modelO hg hp a ×ˢ univ) := contDiffOn_modelP hg hp a
  have hS_open : IsOpen (modelO hg hp a ×ˢ (univ : Set (PlaneCoord × I.R))) :=
    (isOpen_modelO hg hp a).prod isOpen_univ
  have harg : ContDiffAt ℝ ∞
      (fun y : PlaneCoord => (((y, (0 : I.R)), (w y, (0 : I.R))) :
        (PlaneCoord × I.R) × (PlaneCoord × I.R))) y₀ :=
    (contDiffAt_id.prod contDiffAt_const).prod
      ((hw.contDiffAt ((modelChart_isOpen_target hg hp a).mem_nhds hy₀)).prod contDiffAt_const)
  have hF_at : ContDiffAt ℝ ∞ F ((y₀, 0), (w y₀, 0)) :=
    hF_on.contDiffAt (hS_open.mem_nhds ⟨mem_modelO_zero hg hp a hy₀, mem_univ _⟩)
  have hfd_at : ContDiffAt ℝ ∞
      (fun y : PlaneCoord => fderiv ℝ F ((y, 0), (w y, 0)) ((0, e_c), (0, 0)) r) y₀ :=
    (contDiff_apply ℝ ℝ r).contDiffAt.comp y₀
      (((hF_at.fderiv_right (m := ∞) (by simp)).comp y₀ harg).clm_apply contDiffAt_const)
  refine (hfd_at.congr_of_eventuallyEq ?_).contDiffWithinAt
  filter_upwards [(modelChart_isOpen_target hg hp a).mem_nhds hy₀] with y hy
  have hdiff : DifferentiableAt ℝ F ((y, 0), (w y, 0)) :=
    (hF_on.contDiffAt (hS_open.mem_nhds ⟨mem_modelO_zero hg hp a hy, mem_univ _⟩)).differentiableAt
      (by simp)
  have hι : HasFDerivAt
      (fun σ : I.R => (((y, σ), (w y, (0 : I.R))) : (PlaneCoord × I.R) × (PlaneCoord × I.R)))
      (((0 : I.R →L[ℝ] PlaneCoord).prod (ContinuousLinearMap.id ℝ I.R)).prod
        (0 : I.R →L[ℝ] PlaneCoord × I.R)) 0 :=
    ((hasFDerivAt_const y (0 : I.R)).prod (hasFDerivAt_id (0 : I.R))).prod
      (hasFDerivAt_const (w y, (0 : I.R)) (0 : I.R))
  have hcomp := (hdiff.hasFDerivAt.comp (0 : I.R) hι).fderiv
  have h1 : (modelP0Mat hg hp a y (w y)).mulVec e_c = fderiv ℝ F ((y, 0), (w y, 0)) ((0, e_c), (0, 0)) := by
    rw [modelP0Mat_mulVec]
    change fderiv ℝ (F ∘ fun σ : I.R => ((y, σ), (w y, (0 : I.R)))) 0 e_c = _
    rw [hcomp]
    simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.prod_apply,
      ContinuousLinearMap.zero_apply, ContinuousLinearMap.id_apply]
    rfl
  have h2 : (modelP0Mat hg hp a y (w y)).mulVec e_c r = modelP0Mat hg hp a y (w y) r c :=
    mulVec_single_apply _ r c
  rw [← h2, h1]

/-- Zero-order matrix of the `∂̄` part in chart `a`. -/
def dbarB (hg : g.Good) {p : g.D.P} (hp : p ∈ g.D.Ω) (a : ModelChart g p) (y : PlaneCoord) :
    Matrix (G.UnitFrame (I := I)) (G.UnitFrame (I := I)) ℝ :=
  (1 / 2 : ℝ) •
    (modelP0Mat hg hp a y (planeDir 0) +
      modelJMat hg hp a y * modelP0Mat hg hp a y (modelPullJ hg hp a y))

/-- The chart-local first-order elliptic operator realising the linearised residual. -/
def modelOp (hg : g.Good) {p : g.D.P} (hp : p ∈ g.D.Ω)
    (e_param : g.D.S.E) (pts : Fin I.r → g.D.C p) (hx : ∀ i, (pts i).val ∈ g.D.reg)
    (a : ModelChart g p) : ChartFirstOrder (G.UnitFrame (I := I)) where
  A := modelOpA hg hp a
  B y := dbarB hg hp a y + pertB hg hp e_param pts hx a y

lemma modelOp_symbol_eq (hg : g.Good) {p : g.D.P} (hp : p ∈ g.D.Ω)
    (e_param : g.D.S.E) (pts : Fin I.r → g.D.C p) (hx : ∀ i, (pts i).val ∈ g.D.reg)
    (a : ModelChart g p) (y ξ : PlaneCoord) :
    (modelOp hg hp e_param pts hx a).symbol y ξ =
      (1 / 2 : ℝ) • ((ξ 0) • (1 : Matrix _ _ ℝ) +
        (ξ 0 * modelPullJ hg hp a y 0 + ξ 1 * modelPullJ hg hp a y 1) • modelJMat hg hp a y) := by
  unfold ChartFirstOrder.symbol modelOp modelOpA
  rw [Fin.sum_univ_two]
  have hp0 : planeDir 0 0 = 1 := by simp [planeDir, EuclideanSpace.single_apply]
  have hp1 : planeDir 0 1 = 0 := by simp [planeDir, EuclideanSpace.single_apply]
  simp only [hp0, hp1, one_smul, zero_smul, zero_add, smul_add, smul_smul]
  ext r c
  simp only [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]
  ring

lemma modelOp_smoothEllipticOn (hg : g.Good) {p : g.D.P} (hp : p ∈ g.D.Ω)
    (e_param : g.D.S.E) (pts : Fin I.r → g.D.C p) (hx : ∀ i, (pts i).val ∈ g.D.reg)
    (a : ModelChart g p) :
    (modelOp hg hp e_param pts hx a).SmoothEllipticOn (modelChart hg hp a).target := by
  refine ⟨?_, ?_, ?_⟩
  · intro d r c m
    have hpull_d : ContDiffOn ℝ ∞ (fun y => modelPullJ hg hp a y d) (modelChart hg hp a).target :=
      ((EuclideanSpace.proj d : PlaneCoord →L[ℝ] ℝ).contDiff).comp_contDiffOn
        (contDiffOn_modelPullJ hg hp a)
    have hJ_rc := contDiffOn_modelJMat hg hp a r c
    have hsm : ContDiffOn ℝ ∞ (fun y => modelOpA hg hp a y d r c) (modelChart hg hp a).target := by
      have h1 : ContDiffOn ℝ ∞
          (fun y => (1 / 2 : ℝ) * ((planeDir 0 d) * (1 : Matrix (G.UnitFrame (I := I)) _ ℝ) r c +
            modelPullJ hg hp a y d * modelJMat hg hp a y r c)) (modelChart hg hp a).target :=
        contDiffOn_const.mul (contDiffOn_const.add (hpull_d.mul hJ_rc))
      exact h1.congr fun y _ => by simp [modelOpA, smul_eq_mul]
    exact hsm.of_le (WithTop.coe_le_coe.mpr le_top)
  · intro r c m
    have hP0 := contDiffOn_modelP0Mat hg hp a (w := fun _ => planeDir 0) contDiffOn_const r c
    have hP1 : ∀ k, ContDiffOn ℝ ∞
        (fun y => modelP0Mat hg hp a y (modelPullJ hg hp a y) k c) (modelChart hg hp a).target :=
      fun k => contDiffOn_modelP0Mat hg hp a (contDiffOn_modelPullJ hg hp a) k c
    have hprod : ContDiffOn ℝ ∞
        (fun y => ∑ k : G.UnitFrame (I := I),
          modelJMat hg hp a y r k * modelP0Mat hg hp a y (modelPullJ hg hp a y) k c)
        (modelChart hg hp a).target :=
      ContDiffOn.sum fun k _ => (contDiffOn_modelJMat hg hp a r k).mul (hP1 k)
    have hdbar : ContDiffOn ℝ ∞ (fun y => dbarB hg hp a y r c) (modelChart hg hp a).target :=
      ((contDiffOn_const (c := (1 / 2 : ℝ))).mul (hP0.add hprod)).congr fun y _ => by
        simp [dbarB, Matrix.mul_apply, smul_eq_mul]
    have hpert := contDiffOn_pertB hg hp e_param pts hx a r c
    have hB : ContDiffOn ℝ ∞ (fun y => (modelOp hg hp e_param pts hx a).B y r c)
        (modelChart hg hp a).target :=
      (hdbar.add hpert).congr fun y _ => rfl
    exact hB.of_le (WithTop.coe_le_coe.mpr le_top)
  · intro y hy ξ hξ
    set α : ℝ := ξ 0
    set β : ℝ := ξ 0 * modelPullJ hg hp a y 0 + ξ 1 * modelPullJ hg hp a y 1
    set Jm := modelJMat hg hp a y
    have hsq : Jm * Jm = -1 := modelJMat_sq hg hp a y
    have hden_ne : α ^ 2 + β ^ 2 ≠ 0 := fun h0 => by
      have hξ0 : ξ 0 = 0 := by nlinarith
      have hβ : β = 0 := by nlinarith
      have hξ1 : ξ 1 = 0 := (mul_eq_zero.mp (by simpa [β, hξ0] using hβ)).resolve_right
        (modelPullJ_snd_ne_zero hg hp a hy)
      exact hξ (by ext i; fin_cases i <;> assumption)
    set S := (modelOp hg hp e_param pts hx a).symbol y ξ
    have hS : S = (1 / 2 : ℝ) • (α • (1 : Matrix _ _ ℝ) + β • Jm) :=
      modelOp_symbol_eq hg hp e_param pts hx a y ξ
    set T : Matrix (G.UnitFrame (I := I)) (G.UnitFrame (I := I)) ℝ :=
      (2 / (α ^ 2 + β ^ 2)) • (α • (1 : Matrix _ _ ℝ) - β • Jm)
    have hmul_id : ∀ s : ℝ, s = 1 ∨ s = -1 →
        (α • (1 : Matrix _ _ ℝ) + (s * β) • Jm) * (α • (1 : Matrix _ _ ℝ) - (s * β) • Jm) =
          (α ^ 2 + β ^ 2) • (1 : Matrix _ _ ℝ) := by
      intro s hs
      have hs2 : s ^ 2 = 1 := by rcases hs with rfl | rfl <;> norm_num
      rw [add_mul, mul_sub, mul_sub, Matrix.smul_mul, Matrix.mul_smul, Matrix.smul_mul,
        Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_smul,
        Matrix.one_mul, Matrix.mul_one, Matrix.one_mul, hsq]
      ext r c
      simp only [Matrix.sub_apply, Matrix.add_apply, Matrix.neg_apply, Matrix.smul_apply,
        smul_eq_mul]
      linear_combination (β ^ 2 * (1 : Matrix (G.UnitFrame (I := I)) _ ℝ) r c) * hs2
    have hc1 : (2 / (α ^ 2 + β ^ 2)) * (1 / 2) * (α ^ 2 + β ^ 2) = 1 := by field_simp [hden_ne]; ring
    have hc2 : (1 / 2) * (2 / (α ^ 2 + β ^ 2)) * (α ^ 2 + β ^ 2) = 1 := by field_simp [hden_ne]
    have hTS : T * S = 1 := by
      rw [hS, Matrix.smul_mul, Matrix.mul_smul, smul_smul]
      have h1 := hmul_id (-1) (Or.inr rfl)
      simp only [neg_one_mul, neg_smul, ← sub_eq_add_neg, sub_neg_eq_add] at h1
      rw [h1, smul_smul, hc1, one_smul]
    have hST : S * T = 1 := by
      rw [hS, Matrix.smul_mul, Matrix.mul_smul, smul_smul]
      have h1 := hmul_id 1 (Or.inl rfl)
      simp only [one_mul] at h1
      rw [h1, smul_smul, hc2, one_smul]
    refine ⟨fun u v huv => ?_, fun v => ⟨T.mulVec v, ?_⟩⟩
    · have h1 := congrArg T.mulVec huv
      simpa [Matrix.mulVec_mulVec, hTS] using h1
    · simp [Matrix.mulVec_mulVec, hST]

end ImplicitAtlas.Impl.Full.GW.AtlasRegularity.GeometricFamily.Fredholm.NearbyIndex.Weighted.Model.Operator.Chart
