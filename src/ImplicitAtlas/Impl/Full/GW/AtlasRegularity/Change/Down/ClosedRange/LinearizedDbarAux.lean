import ImplicitAtlas.Impl.Full.GW.AtlasRegularity.HighOrder.Dbar.LocalCharts
import ImplicitAtlas.Impl.Full.GW.AtlasRegularity.HighOrder.Dbar.CoverLift

/-!
Auxiliary local-chart matrices and smooth jet functions for the pointwise
linearization of `rawDbar` at `t = 0`:
- `jMat`: matrix of `jEndoChart` in the frame `M.H.frame`, smooth and satisfying `jMat² = -1`.
- `linDy`, `linDw`, `linT0`, `linT1`: chart-coordinate directional derivatives and transports.
- `dbarLinA`: smooth zero-order coefficient in the linearization of `rawDbar`.
-/

noncomputable section

open scoped Manifold ContDiff ENNReal Topology BigOperators
open Set Filter Metric
open ImplicitAtlas.Full ImplicitAtlas.Full.EL ImplicitAtlas.Full.GW ImplicitAtlas.Full.GW.Vertical
open ImplicitAtlas.Full.GW.AtlasRegularityHighOrder
open ImplicitAtlas.Impl.Full.GW.AtlasRegularity.HighOrder.Dbar

namespace ImplicitAtlas.Impl.Full.GW.AtlasRegularity.Change.Down.ClosedRange

section LinearizedDbarAux

variable {g n : ℕ} {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V]
  {X : Type} [TopologicalSpace X] [ChartedSpace V X] {W : ClosedSymplectic V X}
  {atlas : ThickeningAtlas} {J : TameJ W} {β : H₂ X}
  {ι : Type} [Fintype ι] {α : ι → ThickeningDatum g n atlas J}
  {a : ThickenedMap J β α}

/-- Matrix of `jEndoChart M i y` in the frame `M.H.frame`. -/
def jMat {k : ℕ} {p : ℝ} (M : Model a k p) (i : Fin M.H.count) (y : PlaneCoord) :
    Matrix (Fin M.H.dim) (Fin M.H.dim) ℝ :=
  fun j j' => M.H.frame (jEndoChart M i y (M.H.frame.symm (Pi.single j' 1))) j

theorem contDiffOn_jMat {k : ℕ} {p : ℝ} (M : Model a k p) (i : Fin M.H.count) :
    ∀ r : ℕ, ContDiffOn ℝ r (fun y j j' => jMat M i y j j') (coverFitSet M.H i) := by
  intro r
  refine contDiffOn_pi.2 fun j => contDiffOn_pi.2 fun j' => ?_
  have h1 := ((contDiffOn_jEndoChart M i (M.H.frame.symm (Pi.single j' 1))).of_le
    (mod_cast le_top : (r : WithTop ℕ∞) ≤ (∞ : WithTop ℕ∞)))
  exact (((ContinuousLinearMap.proj (R := ℝ) j).comp
    (M.H.frame : V →L[ℝ] (Fin M.H.dim → ℝ))).contDiff.of_le
      (mod_cast le_top : (r : WithTop ℕ∞) ≤ (∞ : WithTop ℕ∞))).comp_contDiffOn h1

theorem jMat_mul_self {k : ℕ} {p : ℝ} (M : Model a k p) (i : Fin M.H.count)
    {y : PlaneCoord} (hy : y ∈ coverFitSet M.H i) :
    jMat M i y * jMat M i y = -1 := by
  letI := J.ac.manifold
  haveI : IsManifold 𝓘(ℝ, V) ∞ X := W.symp.manifold
  haveI : IsManifold 𝓘(ℝ, V) 1 X := IsManifold.of_le (n := ∞) (mod_cast le_top)
  set x := a.u (a.domain.curve.ν ((M.H.coord i).symm y))
  have hx : x ∈ (chartAt V (M.H.center i)).source := hy.2
  have hmd1 : MDifferentiableAt 𝓘(ℝ, V) 𝓘(ℝ, V) (chartAt V (M.H.center i)) x :=
    ((mdifferentiable_chart (I := 𝓘(ℝ, V)) (M.H.center i)).1 x hx).mdifferentiableAt
      ((chartAt V (M.H.center i)).open_source.mem_nhds hx)
  have hmd2 : MDifferentiableAt 𝓘(ℝ, V) 𝓘(ℝ, V) (chartAt V (M.H.center i)).symm
      ((chartAt V (M.H.center i)) x) :=
    ((mdifferentiable_chart (I := 𝓘(ℝ, V)) (M.H.center i)).2 _
      ((chartAt V (M.H.center i)).map_source hx)).mdifferentiableAt
      ((chartAt V (M.H.center i)).open_target.mem_nhds ((chartAt V (M.H.center i)).map_source hx))
  have hinv_l : (mfderiv 𝓘(ℝ, V) 𝓘(ℝ, V) (chartAt V (M.H.center i)).symm
        ((chartAt V (M.H.center i)) x)).comp
      (mfderiv 𝓘(ℝ, V) 𝓘(ℝ, V) (chartAt V (M.H.center i)) x) = ContinuousLinearMap.id ℝ _ := by
    have hcomp := mfderiv_comp x hmd2 hmd1
    have hev : ((chartAt V (M.H.center i)).symm ∘ chartAt V (M.H.center i)) =ᶠ[𝓝 x] id :=
      Filter.eventually_of_mem ((chartAt V (M.H.center i)).open_source.mem_nhds hx) fun z hz =>
        (chartAt V (M.H.center i)).left_inv hz
    rw [← hcomp, hev.mfderiv_eq, mfderiv_id]
  have hinv_r : (mfderiv 𝓘(ℝ, V) 𝓘(ℝ, V) (chartAt V (M.H.center i)) x).comp
      (mfderiv 𝓘(ℝ, V) 𝓘(ℝ, V) (chartAt V (M.H.center i)).symm
        ((chartAt V (M.H.center i)) x)) = ContinuousLinearMap.id ℝ _ := by
    have hcomp := mfderiv_comp ((chartAt V (M.H.center i)) x)
      (by rwa [(chartAt V (M.H.center i)).left_inv hx]) hmd2
    rw [(chartAt V (M.H.center i)).left_inv hx] at hcomp
    have hev : (chartAt V (M.H.center i) ∘ (chartAt V (M.H.center i)).symm) =ᶠ[𝓝 ((chartAt V (M.H.center i)) x)] id :=
      Filter.eventually_of_mem ((chartAt V (M.H.center i)).open_target.mem_nhds
        ((chartAt V (M.H.center i)).map_source hx)) fun v hv => (chartAt V (M.H.center i)).right_inv hv
    rw [← hcomp, hev.mfderiv_eq, mfderiv_id]
  have hj_sq : ∀ v : V, jEndoChart M i y (jEndoChart M i y v) = -v := by
    intro v
    unfold jEndoChart
    dsimp only
    have h1 : mfderiv 𝓘(ℝ, V) 𝓘(ℝ, V) (chartAt V (M.H.center i)).symm
        ((chartAt V (M.H.center i)) x)
        (mfderiv 𝓘(ℝ, V) 𝓘(ℝ, V) (chartAt V (M.H.center i)) x
          (J.ac.endo x (mfderiv 𝓘(ℝ, V) 𝓘(ℝ, V) (chartAt V (M.H.center i)).symm
            ((chartAt V (M.H.center i)) x) v))) =
        J.ac.endo x (mfderiv 𝓘(ℝ, V) 𝓘(ℝ, V) (chartAt V (M.H.center i)).symm
          ((chartAt V (M.H.center i)) x) v) :=
      DFunLike.congr_fun hinv_l _
    rw [h1, J.ac.sq x, map_neg]
    exact congrArg Neg.neg (DFunLike.congr_fun hinv_r v)
  ext j j'
  simp only [Matrix.mul_apply, Matrix.neg_apply, Matrix.one_apply, jMat]
  have hdec : ∀ w : V, w = ∑ l : Fin M.H.dim, M.H.frame w l • M.H.frame.symm (Pi.single l 1) := by
    intro w
    apply M.H.frame.injective
    ext l'
    simp [map_sum, map_smul, Pi.single_apply]
  have hlin : jEndoChart M i y (jEndoChart M i y (M.H.frame.symm (Pi.single j' 1))) =
      ∑ l : Fin M.H.dim,
        M.H.frame (jEndoChart M i y (M.H.frame.symm (Pi.single j' 1))) l •
          jEndoChart M i y (M.H.frame.symm (Pi.single l 1)) := by
    conv_lhs => rw [hdec (jEndoChart M i y (M.H.frame.symm (Pi.single j' 1)))]
    simp only [jEndoChart, map_sum, map_smul]
  have hval := congrArg (fun w : V => M.H.frame w j) (hlin.symm.trans (hj_sq _))
  simp only [map_sum, map_smul, map_neg, Finset.sum_apply, Pi.smul_apply, smul_eq_mul,
    Pi.neg_apply, ContinuousLinearEquiv.apply_symm_apply, Pi.single_apply] at hval
  simpa only [mul_comm, eq_comm] using hval

def linDy {k : ℕ} {p : ℝ} (M : Model a k p) (c : Coordinates M) (i : Fin M.H.count) (m : Fin 2) (q : PlaneCoord × (Fin M.H.dim → ℝ)) : V :=
  fderiv ℝ (HighOrder.Dbar.expChart M c i) q (planeDir m, 0)
def linDw {k : ℕ} {p : ℝ} (M : Model a k p) (c : Coordinates M) (i : Fin M.H.count) (j' : Fin M.H.dim) (q : PlaneCoord × (Fin M.H.dim → ℝ)) : V :=
  fderiv ℝ (HighOrder.Dbar.expChart M c i) q (0, Pi.single j' 1)
def linT0 {k : ℕ} {p : ℝ} (M : Model a k p) (c : Coordinates M) (i : Fin M.H.count) (m : Fin 2) (q : PlaneCoord × (Fin M.H.dim → ℝ)) : V :=
  transChart M c i q (linDy M c i m q)
def linT1 {k : ℕ} {p : ℝ} (M : Model a k p) (c : Coordinates M) (i : Fin M.H.count) (j' : Fin M.H.dim) (q : PlaneCoord × (Fin M.H.dim → ℝ)) : V :=
  transChart M c i q (linDw M c i j' q)
def dbarLinA {k : ℕ} {p : ℝ} (M : Model a k p) (c : Coordinates M) (i : Fin M.H.count) (l : Fin 2) (j j' : Fin M.H.dim) (y : PlaneCoord) : ℝ :=
  (1 / 2 : ℝ) * (M.H.frame (fderiv ℝ (linT0 M c i l) (y, 0) (0, Pi.single j' 1)) j +
    ∑ m : Fin 2, jDomChart M i l y m * M.H.frame (jEndoChart M i y (fderiv ℝ (linT0 M c i m) (y, 0) (0, Pi.single j' 1))) j)
lemma contDiffAt_expChart_zero {k : ℕ} {p : ℝ} (M : Model a k p) (c : Coordinates M) (i : Fin M.H.count) {y₀ : PlaneCoord} (hy₀ : y₀ ∈ coverFitSet M.H i) :
    ContDiffAt ℝ ∞ (HighOrder.Dbar.expChart M c i) (y₀, 0) := by
  letI := J.ac.manifold; haveI : IsManifold 𝓘(ℝ, V) ∞ X := W.symp.manifold
  set x₀ := a.u (a.domain.curve.ν ((M.H.coord i).symm y₀))
  have hl_at : ContMDiffAt 𝓘(ℝ, PlaneCoord × (Fin M.H.dim → ℝ)) 𝓘(ℝ, V).tangent ∞ (Coords.liftPoint M i) (y₀, 0) :=
    (contMDiffOn_liftPoint_fitSet M i).contMDiffAt (((isOpen_coverFitSet M.H i).prod isOpen_univ).mem_nhds ⟨hy₀, mem_univ _⟩)
  have hl0 : Coords.liftPoint M i (y₀, 0) = ⟨x₀, 0⟩ := liftPoint_zero_fitSet M i hy₀
  have hexp_at : ContMDiffAt 𝓘(ℝ, PlaneCoord × (Fin M.H.dim → ℝ)) 𝓘(ℝ, V) ∞ (fun q => c.exp (Coords.liftPoint M i q).1 (Coords.liftPoint M i q).2) (y₀, 0) :=
    (by rw [hl0]; exact c.smooth x₀ : ContMDiffAt 𝓘(ℝ, V).tangent 𝓘(ℝ, V) ∞ (fun r : TangentBundle 𝓘(ℝ, V) X => c.exp r.1 r.2) (Coords.liftPoint M i (y₀, 0))).comp (y₀, 0) hl_at
  have hexp0 : c.exp (Coords.liftPoint M i (y₀, 0)).1 (Coords.liftPoint M i (y₀, 0)).2 = x₀ := by rw [hl0]; exact c.based x₀
  have hch_at : ContMDiffAt 𝓘(ℝ, V) 𝓘(ℝ, V) ∞ (chartAt V (M.H.center i)) x₀ :=
    (contMDiffOn_chart (I := 𝓘(ℝ, V)) (x := M.H.center i) (n := ∞)).contMDiffAt ((chartAt V (M.H.center i)).open_source.mem_nhds hy₀.2)
  rw [← hexp0] at hch_at; exact contMDiffAt_iff_contDiffAt.1 (hch_at.comp (y₀, 0) hexp_at)
lemma contDiffAt_linT0_zero {k : ℕ} {p : ℝ} (M : Model a k p) (c : Coordinates M) (i : Fin M.H.count) (m : Fin 2) {y₀ : PlaneCoord} (hy₀ : y₀ ∈ coverFitSet M.H i) :
    ContDiffAt ℝ ∞ (linT0 M c i m) (y₀, 0) := by
  have hfd_exp : ContDiffAt ℝ ∞ (fderiv ℝ (HighOrder.Dbar.expChart M c i)) (y₀, 0) := (contDiffAt_expChart_zero M c i hy₀).fderiv_right (by simp)
  have hdy : ContDiffAt ℝ ∞ (linDy M c i m) (y₀, 0) := (ContinuousLinearMap.apply ℝ V (planeDir m, (0 : Fin M.H.dim → ℝ))).contDiff.contDiffAt.comp (y₀, 0) hfd_exp
  let eV : Fin M.H.dim → V := fun b => M.H.frame.symm (Pi.single b 1)
  have hsum : ContDiffAt ℝ ∞ (fun q => ∑ b : Fin M.H.dim, M.H.frame (linDy M c i m q) b • transChart M c i q (eV b)) (y₀, 0) :=
    ContDiffAt.sum fun b _ => ((((ContinuousLinearMap.proj (R := ℝ) b).comp (M.H.frame : V →L[ℝ] (Fin M.H.dim → ℝ))).contDiff.contDiffAt.comp (y₀, 0) hdy).smul (contDiffAt_transChart_zero M c i hy₀ (eV b)))
  refine hsum.congr_of_eventuallyEq (Eventually.of_forall fun q => ?_)
  have hdec : linDy M c i m q = ∑ b : Fin M.H.dim, M.H.frame (linDy M c i m q) b • eV b := by
    apply M.H.frame.injective; ext b'; simp [eV, map_sum, map_smul, Pi.single_apply]
  unfold linT0; (conv_lhs => rw [hdec]); simp only [transChart, map_sum, map_smul]
lemma contDiffAt_linT1_zero {k : ℕ} {p : ℝ} (M : Model a k p) (c : Coordinates M) (i : Fin M.H.count) (j' : Fin M.H.dim) {y₀ : PlaneCoord} (hy₀ : y₀ ∈ coverFitSet M.H i) :
    ContDiffAt ℝ ∞ (linT1 M c i j') (y₀, 0) := by
  have hfd_exp : ContDiffAt ℝ ∞ (fderiv ℝ (HighOrder.Dbar.expChart M c i)) (y₀, 0) := (contDiffAt_expChart_zero M c i hy₀).fderiv_right (by simp)
  let ev : (PlaneCoord × (Fin M.H.dim → ℝ) →L[ℝ] V) →L[ℝ] V := ContinuousLinearMap.apply ℝ V ((0 : PlaneCoord), Pi.single j' (1 : ℝ))
  have hdw : ContDiffAt ℝ ∞ (linDw M c i j') (y₀, 0) := ev.contDiff.contDiffAt.comp (y₀, 0) hfd_exp
  let eV : Fin M.H.dim → V := fun b => M.H.frame.symm (Pi.single b 1)
  have hsum : ContDiffAt ℝ ∞ (fun q => ∑ b : Fin M.H.dim, M.H.frame (linDw M c i j' q) b • transChart M c i q (eV b)) (y₀, 0) :=
    ContDiffAt.sum fun b _ => ((((ContinuousLinearMap.proj (R := ℝ) b).comp (M.H.frame : V →L[ℝ] (Fin M.H.dim → ℝ))).contDiff.contDiffAt.comp (y₀, 0) hdw).smul (contDiffAt_transChart_zero M c i hy₀ (eV b)))
  refine hsum.congr_of_eventuallyEq (Eventually.of_forall fun q => ?_)
  have hdec : linDw M c i j' q = ∑ b : Fin M.H.dim, M.H.frame (linDw M c i j' q) b • eV b := by
    apply M.H.frame.injective; ext b'; simp [eV, map_sum, map_smul, Pi.single_apply]
  unfold linT1; (conv_lhs => rw [hdec]); simp only [transChart, map_sum, map_smul]

theorem contDiffOn_dbarLinA {k : ℕ} {p : ℝ} (M : Model a k p) (c : Coordinates M)
    (i : Fin M.H.count) (l : Fin 2) (j j' : Fin M.H.dim) :
    ∀ r : ℕ, ContDiffOn ℝ r (dbarLinA M c i l j j') (coverFitSet M.H i) := by
  intro r y₀ hy₀
  have hfd : ∀ m : Fin 2, ContDiffAt ℝ ∞
      (fun y => fderiv ℝ (linT0 M c i m) (y, 0) (0, Pi.single j' 1)) y₀ := fun m => by
    have h1 : ContDiffAt ℝ ∞ (fderiv ℝ (linT0 M c i m)) (y₀, 0) :=
      (contDiffAt_linT0_zero M c i m hy₀).fderiv_right (by simp)
    have h2 := (ContinuousLinearMap.apply ℝ V ((0 : PlaneCoord), Pi.single j' (1 : ℝ))).contDiff.contDiffAt.comp
      (y₀, 0) h1
    exact h2.comp y₀ (contDiffAt_id.prod contDiffAt_const)
  let eV : Fin M.H.dim → V := fun b => M.H.frame.symm (Pi.single b 1)
  have hJ_at : ∀ m : Fin 2, ContDiffAt ℝ ∞
      (fun y => jEndoChart M i y (fderiv ℝ (linT0 M c i m) (y, 0) (0, Pi.single j' 1))) y₀ := fun m => by
    have hsum : ContDiffAt ℝ ∞ (fun y => ∑ b : Fin M.H.dim,
        M.H.frame (fderiv ℝ (linT0 M c i m) (y, 0) (0, Pi.single j' 1)) b •
          jEndoChart M i y (eV b)) y₀ :=
      ContDiffAt.sum fun b _ =>
        ((((ContinuousLinearMap.proj (R := ℝ) b).comp
          (M.H.frame : V →L[ℝ] (Fin M.H.dim → ℝ))).contDiff.contDiffAt.comp y₀ (hfd m)).smul
          ((contDiffOn_jEndoChart M i (eV b)).contDiffAt ((isOpen_coverFitSet M.H i).mem_nhds hy₀)))
    refine hsum.congr_of_eventuallyEq (Eventually.of_forall fun y => ?_)
    have hdec : fderiv ℝ (linT0 M c i m) (y, 0) (0, Pi.single j' 1) =
        ∑ b : Fin M.H.dim, M.H.frame (fderiv ℝ (linT0 M c i m) (y, 0) (0, Pi.single j' 1)) b • eV b := by
      apply M.H.frame.injective; ext b'; simp [eV, map_sum, map_smul, Pi.single_apply]
    dsimp only
    conv_lhs => rw [hdec]
    simp only [jEndoChart, map_sum, map_smul]
  have hA_at : ContDiffAt ℝ ∞ (dbarLinA M c i l j j') y₀ := by
    unfold dbarLinA
    refine contDiffAt_const.mul (ContDiffAt.add ?_ (ContDiffAt.sum fun m _ => ?_))
    · exact (((ContinuousLinearMap.proj (R := ℝ) j).comp
        (M.H.frame : V →L[ℝ] (Fin M.H.dim → ℝ))).contDiff.contDiffAt.comp y₀ (hfd l))
    · let pm : PlaneCoord →L[ℝ] ℝ := EuclideanSpace.proj m
      have hjdom : ContDiffAt ℝ ∞ (fun y => jDomChart M i l y m) y₀ :=
        pm.contDiff.contDiffAt.comp y₀
          ((contDiffOn_jDomChart M i l).contDiffAt ((M.H.coord i).open_target.mem_nhds hy₀.1))
      exact hjdom.mul (((ContinuousLinearMap.proj (R := ℝ) j).comp
        (M.H.frame : V →L[ℝ] (Fin M.H.dim → ℝ))).contDiff.contDiffAt.comp y₀ (hJ_at m))
  exact (hA_at.of_le (mod_cast le_top)).contDiffWithinAt

lemma linT1_zero {k : ℕ} {p : ℝ} (M : Model a k p) (c : Coordinates M)
    (i : Fin M.H.count) (j' : Fin M.H.dim) {y : PlaneCoord} (hy : y ∈ coverFitSet M.H i) :
    linT1 M c i j' (y, 0) = M.H.frame.symm (Pi.single j' 1) := by
  letI := J.ac.manifold
  haveI : IsManifold 𝓘(ℝ, V) ∞ X := W.symp.manifold
  haveI : IsManifold 𝓘(ℝ, V) 1 X := IsManifold.of_le (n := ∞) (mod_cast le_top)
  set x := a.u (a.domain.curve.ν ((M.H.coord i).symm y))
  have hx : x ∈ (chartAt V (M.H.center i)).source := hy.2
  have hl0 : Coords.liftPoint M i (y, 0) = ⟨x, 0⟩ := liftPoint_zero_fitSet M i hy
  -- Step 1: `transChart M c i (y, 0) v = v`
  have htr0 : ∀ v : V, transChart M c i (y, 0) v = v := by
    intro v
    unfold transChart
    dsimp only
    rw [hl0]
    dsimp only
    rw [c.identity x, c.based x]
    have hmd1 : MDifferentiableAt 𝓘(ℝ, V) 𝓘(ℝ, V) (chartAt V (M.H.center i)) x :=
      ((mdifferentiable_chart (I := 𝓘(ℝ, V)) (M.H.center i)).1 x hx).mdifferentiableAt
        ((chartAt V (M.H.center i)).open_source.mem_nhds hx)
    have hmd2 : MDifferentiableAt 𝓘(ℝ, V) 𝓘(ℝ, V) (chartAt V (M.H.center i)).symm
        ((chartAt V (M.H.center i)) x) :=
      ((mdifferentiable_chart (I := 𝓘(ℝ, V)) (M.H.center i)).2 _
        ((chartAt V (M.H.center i)).map_source hx)).mdifferentiableAt
        ((chartAt V (M.H.center i)).open_target.mem_nhds ((chartAt V (M.H.center i)).map_source hx))
    have hinv_r : (mfderiv 𝓘(ℝ, V) 𝓘(ℝ, V) (chartAt V (M.H.center i)) x).comp
        (mfderiv 𝓘(ℝ, V) 𝓘(ℝ, V) (chartAt V (M.H.center i)).symm
          ((chartAt V (M.H.center i)) x)) = ContinuousLinearMap.id ℝ _ := by
      have hcomp := mfderiv_comp ((chartAt V (M.H.center i)) x)
        (by rwa [(chartAt V (M.H.center i)).left_inv hx]) hmd2
      rw [(chartAt V (M.H.center i)).left_inv hx] at hcomp
      have hev : (chartAt V (M.H.center i) ∘ (chartAt V (M.H.center i)).symm) =ᶠ[𝓝 ((chartAt V (M.H.center i)) x)] id :=
        Filter.eventually_of_mem ((chartAt V (M.H.center i)).open_target.mem_nhds
          ((chartAt V (M.H.center i)).map_source hx)) fun w hw => (chartAt V (M.H.center i)).right_inv hw
      rw [← hcomp, hev.mfderiv_eq, mfderiv_id]
    exact DFunLike.congr_fun hinv_r v
  -- Step 2: `linDw M c i j' (y, 0) = M.H.frame.symm (Pi.single j' 1)`
  have hdw0 : linDw M c i j' (y, 0) = M.H.frame.symm (Pi.single j' 1) := by
    unfold linDw
    have hdiff := (contDiffAt_expChart_zero M c i hy).differentiableAt (by simp)
    have hcomp := HasFDerivAt.comp (0 : Fin M.H.dim → ℝ) hdiff.hasFDerivAt
      ((hasFDerivAt_const y (0 : Fin M.H.dim → ℝ)).prod (hasFDerivAt_id _))
    have hslice : fderiv ℝ (HighOrder.Dbar.expChart M c i) (y, 0) (0, Pi.single j' 1) =
        fderiv ℝ (fun w => HighOrder.Dbar.expChart M c i (y, w)) 0 (Pi.single j' 1) := by
      change ((fderiv ℝ (HighOrder.Dbar.expChart M c i) (y, 0)).comp
        (ContinuousLinearMap.prod 0 (ContinuousLinearMap.id ℝ (Fin M.H.dim → ℝ)))) (Pi.single j' 1) = _
      rw [← hcomp.fderiv]; rfl
    rw [hslice]
    set e := trivializationAt V (TangentSpace 𝓘(ℝ, V) : X → Type) (M.H.center i)
    have hbase : x ∈ e.baseSet := hx
    have hfun : (fun w : Fin M.H.dim → ℝ => HighOrder.Dbar.expChart M c i (y, w)) =
        fun w => (chartAt V (M.H.center i)) (c.exp x (e.symmL ℝ x (M.H.frame.symm w))) := by
      funext w
      unfold HighOrder.Dbar.expChart Coords.liftPoint
      dsimp only
      have hmk : e.toPartialHomeomorph.symm (x, M.H.frame.symm w) =
          Bundle.TotalSpace.mk x (e.symm x (M.H.frame.symm w)) :=
        (e.mk_symm hbase (M.H.frame.symm w)).symm
      rw [hmk]; rfl
    rw [hfun]
    have hmd_exp : MDifferentiableAt 𝓘(ℝ, V) 𝓘(ℝ, V) (fun v : V => c.exp x v) (0 : V) := by
      set ex := trivializationAt V (TangentSpace 𝓘(ℝ, V) : X → Type) x
      have hmem_t : (x, (0 : V)) ∈ ex.target := ex.mem_target.2 (mem_chart_source V x)
      have htr := (Trivialization.contMDiffOn_symm (IB := 𝓘(ℝ, V)) (n := ∞) ex).contMDiffAt
        (ex.open_target.mem_nhds hmem_t)
      have h0 : ContMDiffAt 𝓘(ℝ, V) 𝓘(ℝ, V).tangent ∞
          (fun v : V => (⟨x, v⟩ : TangentBundle 𝓘(ℝ, V) X)) (0 : V) := by
        exact (htr.comp (0 : V) (contMDiffAt_const.prod_mk contMDiffAt_id)).congr_of_eventuallyEq
          (Eventually.of_forall fun v => by
            dsimp only [Function.comp_apply]
            have hsrc : (⟨x, v⟩ : TangentBundle 𝓘(ℝ, V) X) ∈ ex.source :=
              ex.mem_source.2 (mem_chart_source V x)
            have hexv : ex ⟨x, v⟩ = (x, v) := by
              have hev : (chartAt V x ∘ (chartAt V x).symm) =ᶠ[𝓝 (chartAt V x x)] id :=
                Filter.eventually_of_mem
                  ((chartAt V x).open_target.mem_nhds (mem_chart_target V x))
                  fun w hw => (chartAt V x).right_inv hw
              simp [ex, TangentBundle.trivializationAt_apply, hev.fderiv_eq]
            rw [← hexv]; exact (ex.left_inv hsrc).symm)
      exact ((c.smooth x).comp (I := 𝓘(ℝ, V)) (0 : V) h0).mdifferentiableAt (by simp)
    have hmd_ch : MDifferentiableAt 𝓘(ℝ, V) 𝓘(ℝ, V) (chartAt V (M.H.center i)) (c.exp x 0) := by
      rw [c.based x]
      exact ((mdifferentiable_chart (I := 𝓘(ℝ, V)) (M.H.center i)).1 x hx).mdifferentiableAt
        ((chartAt V (M.H.center i)).open_source.mem_nhds hx)
    set L : (Fin M.H.dim → ℝ) →L[ℝ] V := (e.symmL ℝ x).comp M.H.frame.symm.toContinuousLinearMap
    have h1 := mfderiv_comp (0 : Fin M.H.dim → ℝ)
      (by rw [map_zero L]; exact hmd_ch.comp (0 : V) hmd_exp) L.mdifferentiableAt
    have h2 : mfderiv 𝓘(ℝ, V) 𝓘(ℝ, V) (chartAt V (M.H.center i) ∘ fun v : V => c.exp x v) (0 : V) =
        (mfderiv 𝓘(ℝ, V) 𝓘(ℝ, V) (chartAt V (M.H.center i)) x).comp
          (mfderiv 𝓘(ℝ, V) 𝓘(ℝ, V) (fun v : V => c.exp x v) (0 : V)) := by
      have := mfderiv_comp (0 : V) hmd_ch hmd_exp
      rwa [c.based x] at this
    rw [← mfderiv_eq_fderiv]
    change mfderiv 𝓘(ℝ, Fin M.H.dim → ℝ) 𝓘(ℝ, V)
      ((chartAt V (M.H.center i) ∘ fun v : V => c.exp x v) ∘ L) 0 (Pi.single j' 1) = _
    rw [h1, map_zero L, h2]
    change mfderiv 𝓘(ℝ, V) 𝓘(ℝ, V) (chartAt V (M.H.center i)) x
      (mfderiv 𝓘(ℝ, V) 𝓘(ℝ, V) (fun v : V => c.exp x v) 0
        (mfderiv 𝓘(ℝ, Fin M.H.dim → ℝ) 𝓘(ℝ, V) (⇑L) 0 (Pi.single j' 1))) = _
    have hL : mfderiv 𝓘(ℝ, Fin M.H.dim → ℝ) 𝓘(ℝ, V) (⇑L) 0 = L := by
      rw [mfderiv_eq_fderiv]; exact L.fderiv
    rw [hL, c.linearization x]
    have hmf : mfderiv 𝓘(ℝ, V) 𝓘(ℝ, V) (chartAt V (M.H.center i)) x = e.continuousLinearMapAt ℝ x := by
      rw [mfderiv_chartAt_eq_tangentCoordChange hx]
      exact (TangentBundle.trivializationAt_continuousLinearMapAt hbase).symm
    rw [hmf]
    have hmk : (⟨x, e.symm x (M.H.frame.symm (Pi.single j' 1))⟩ : TangentBundle 𝓘(ℝ, V) X) =
        e.toPartialHomeomorph.symm (x, M.H.frame.symm (Pi.single j' 1)) :=
      e.mk_symm hbase (M.H.frame.symm (Pi.single j' 1))
    exact (congrFun (e.coe_linearMapAt_of_mem (R := ℝ) hbase) _).trans
      ((congrArg (fun p => (e p).2) hmk).trans
        (congrArg Prod.snd (e.right_inv (e.mem_target.2 hbase))))
  unfold linT1
  rw [htr0, hdw0]

end LinearizedDbarAux

end ImplicitAtlas.Impl.Full.GW.AtlasRegularity.Change.Down.ClosedRange
