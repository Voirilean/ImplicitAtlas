import ImplicitAtlas.Impl.Full.GW.AtlasRegularity.GeometricFamily.Fredholm.NearbyIndex.Formula.Lift.FrameSmooth
import ImplicitAtlas.Impl.Full.GW.AtlasRegularity.SliceComparison.Comp.Bwd.Empty.ChartPDE
import ImplicitAtlas.Specs.Full.EL.EllipticLocal

/-!
# Smooth Elliptic Linearized Operator Near an Unsmoothed Node

Given `FrameSmooth B`, constructs the explicit `ChartFirstOrder` operator `nodeOp` on a small
open neighborhood `U` of an unsmoothed node preimage (mapping into a single chart `chartAt I.V x₀`
of `I.X`) and proves `nodeOp.SmoothEllipticOn U`.
-/

noncomputable section

open scoped Manifold ContDiff Topology
open Set Filter
open ImplicitAtlas.Full ImplicitAtlas.Full.GW ImplicitAtlas.Full.GW.AtlasFamily
open ImplicitAtlas.Full.GW.AtlasFamily.FredholmParts.Index.FormulaParts
open ImplicitAtlas.Full.AN ImplicitAtlas.Full.EL ImplicitAtlas.Full.DM
open ImplicitAtlas.Impl.Full.GW.AtlasRegularity.SliceComparison.Comp.Bwd.Empty.ChartPDE

namespace ImplicitAtlas.Impl.Full.GW.AtlasRegularity.GeometricFamily.Fredholm.NearbyIndex.Formula.Lift

variable {I : Context}

section NodeOpDef

variable {g : G I} {p : g.D.P} (B : BundleData I g p) (b : B.A) (x₀ : I.X)

/-- The fibre map `u_p` read in chart `b` on `(fibCurve g p).N`. -/
def nodeBaseX (y : PlaneCoord) : I.X :=
  fibMap g p ((fibCurve g p).ν ((B.bundle.S.chart b).symm y))

/-- The chart coordinate of `nodeBaseX` in `chartAt I.V x₀`. -/
def nodeUh (y : PlaneCoord) : I.V :=
  letI := I.J.ac.manifold
  chartAt I.V x₀ (nodeBaseX B b y)

/-- The frame `B.e b` pushed into `I.V` by `mfderiv (chartAt I.V x₀)`. -/
def nodeEChart (y : PlaneCoord) : (Fin (Module.finrank ℝ I.V) → ℝ) →L[ℝ] I.V :=
  letI := I.J.ac.manifold
  (mfderiv 𝓘(ℝ, I.V) 𝓘(ℝ, I.V) (chartAt I.V x₀) (nodeBaseX B b y)).comp
    (B.e b ((B.bundle.S.chart b).symm y)).toContinuousLinearMap

/-- Inverse of `nodeEChart` on points with `nodeBaseX B b y ∈ (chartAt I.V x₀).source`. -/
def nodeEChartInv (y : PlaneCoord) : I.V →L[ℝ] (Fin (Module.finrank ℝ I.V) → ℝ) :=
  letI := I.J.ac.manifold
  (B.e b ((B.bundle.S.chart b).symm y)).symm.toContinuousLinearMap.comp
    (mfderiv 𝓘(ℝ, I.V) 𝓘(ℝ, I.V) (chartAt I.V x₀).symm (nodeUh B b x₀ y))

/-- Parallel transport `g.tube.pt (χ⁻¹ q₂) (χ⁻¹ q₁)` read in `chartAt I.V x₀`. -/
def nodeChartPT (g : G I) (x₀ : I.X) (q₁ q₂ : I.V) : I.V →L[ℝ] I.V :=
  letI := I.J.ac.manifold
  letI : FiniteDimensional ℝ I.V := I.J.ac.finite
  let χ := chartAt I.V x₀
  (mfderiv 𝓘(ℝ, I.V) 𝓘(ℝ, I.V) χ (χ.symm q₁)).comp
    ((g.tube.pt (χ.symm q₂) (χ.symm q₁)).toLinearMap.toContinuousLinearMap.comp
      (mfderiv 𝓘(ℝ, I.V) 𝓘(ℝ, I.V) χ.symm q₂))

/-- Unperturbed `(0,1)`-part of `nodeUh` in `chartAt I.V x₀`. -/
def nodeR0 (y : PlaneCoord) : I.V :=
  letI := I.J.ac.manifold
  (1 / 2 : ℝ) • (fderiv ℝ (nodeUh B b x₀) y (planeDir 0) +
    chartJ I.J (chartAt I.V x₀) (nodeUh B b x₀ y) (fderiv ℝ (nodeUh B b x₀) y (planeDir 1)))

/-- Zeroth-order term of the linearized operator in frame `B.e b`. -/
def nodeBMat (g : G I) (y : PlaneCoord) :
    Matrix (Fin (Module.finrank ℝ I.V)) (Fin (Module.finrank ℝ I.V)) ℝ :=
  letI := I.J.ac.manifold
  let Jc := chartJ I.J (chartAt I.V x₀)
  fun i j =>
    let ej : Fin (Module.finrank ℝ I.V) → ℝ := Pi.single j (1 : ℝ)
    nodeEChartInv B b x₀ y
      (fderiv ℝ (fun q => nodeChartPT g x₀ (nodeUh B b x₀ y) q (nodeR0 B b x₀ y))
          (nodeUh B b x₀ y) (nodeEChart B b x₀ y ej) +
        (1 / 2 : ℝ) •
          (fderiv ℝ (nodeEChart B b x₀) y (planeDir 0) ej +
            Jc (nodeUh B b x₀ y) (fderiv ℝ (nodeEChart B b x₀) y (planeDir 1) ej) +
            fderiv ℝ Jc (nodeUh B b x₀ y) (nodeEChart B b x₀ y ej)
              (fderiv ℝ (nodeUh B b x₀) y (planeDir 1)))) i

/-- Explicit first-order linearized operator near an unsmoothed node in chart `b` and frame `B.e b`. -/
def nodeOp (g : G I) : ChartFirstOrder (Fin (Module.finrank ℝ I.V)) where
  A y d := (1 / 2 : ℝ) • (if d = 0 then 1 else B.bundle.J.J b y)
  B y := nodeBMat B b x₀ g y

private lemma mfderiv_chart_symm_comp {x : I.X}
    (hx : letI := I.J.ac.manifold; x ∈ (chartAt I.V x₀).source) :
    letI := I.J.ac.manifold
    (mfderiv 𝓘(ℝ, I.V) 𝓘(ℝ, I.V) (chartAt I.V x₀).symm (chartAt I.V x₀ x)).comp
      (mfderiv 𝓘(ℝ, I.V) 𝓘(ℝ, I.V) (chartAt I.V x₀) x) =
      ContinuousLinearMap.id ℝ (TangentSpace 𝓘(ℝ, I.V) x) := by
  letI := I.J.ac.manifold
  let χ := chartAt I.V x₀
  have hχ_md : MDifferentiableAt 𝓘(ℝ, I.V) 𝓘(ℝ, I.V) χ x :=
    ((contMDiffOn_chart (I := 𝓘(ℝ, I.V)) (x := x₀) (n := ∞)).mdifferentiableOn (by simp)).mdifferentiableAt
      (χ.open_source.mem_nhds hx)
  have hχs_md : MDifferentiableAt 𝓘(ℝ, I.V) 𝓘(ℝ, I.V) χ.symm (χ x) :=
    ((contMDiffOn_chart_symm (I := 𝓘(ℝ, I.V)) (x := x₀) (n := ∞)).mdifferentiableOn (by simp)).mdifferentiableAt
      (χ.open_target.mem_nhds (χ.map_source hx))
  have hev : (χ.symm ∘ χ) =ᶠ[𝓝 x] id :=
    Filter.eventually_of_mem (χ.open_source.mem_nhds hx) fun q hq => χ.left_inv hq
  rw [← mfderiv_comp x hχs_md hχ_md, hev.mfderiv_eq, mfderiv_id]

lemma nodeEChartInv_comp_nodeEChart {y : PlaneCoord}
    (hx : letI := I.J.ac.manifold; nodeBaseX B b y ∈ (chartAt I.V x₀).source)
    (w : Fin (Module.finrank ℝ I.V) → ℝ) :
    nodeEChartInv B b x₀ y (nodeEChart B b x₀ y w) = w := by
  letI := I.J.ac.manifold
  change (B.e b ((B.bundle.S.chart b).symm y)).symm
    (((mfderiv 𝓘(ℝ, I.V) 𝓘(ℝ, I.V) (chartAt I.V x₀).symm (chartAt I.V x₀ (nodeBaseX B b y))).comp
      (mfderiv 𝓘(ℝ, I.V) 𝓘(ℝ, I.V) (chartAt I.V x₀) (nodeBaseX B b y)))
      (B.e b ((B.bundle.S.chart b).symm y) w)) = w
  rw [mfderiv_chart_symm_comp x₀ hx]
  exact (B.e b ((B.bundle.S.chart b).symm y)).symm_apply_apply w

lemma nodeEChart_comp_nodeEChartInv {y : PlaneCoord}
    (hx : letI := I.J.ac.manifold; nodeBaseX B b y ∈ (chartAt I.V x₀).source)
    (v : I.V) :
    nodeEChart B b x₀ y (nodeEChartInv B b x₀ y v) = v := by
  letI := I.J.ac.manifold
  let χ := chartAt I.V x₀
  have hχ_md : MDifferentiableAt 𝓘(ℝ, I.V) 𝓘(ℝ, I.V) χ (nodeBaseX B b y) :=
    ((contMDiffOn_chart (I := 𝓘(ℝ, I.V)) (x := x₀) (n := ∞)).mdifferentiableOn (by simp)).mdifferentiableAt
      (χ.open_source.mem_nhds hx)
  have hχs_md : MDifferentiableAt 𝓘(ℝ, I.V) 𝓘(ℝ, I.V) χ.symm (χ (nodeBaseX B b y)) :=
    ((contMDiffOn_chart_symm (I := 𝓘(ℝ, I.V)) (x := x₀) (n := ∞)).mdifferentiableOn (by simp)).mdifferentiableAt
      (χ.open_target.mem_nhds (χ.map_source hx))
  have hcomp : (mfderiv 𝓘(ℝ, I.V) 𝓘(ℝ, I.V) χ (nodeBaseX B b y)).comp
      (mfderiv 𝓘(ℝ, I.V) 𝓘(ℝ, I.V) χ.symm (χ (nodeBaseX B b y))) =
      ContinuousLinearMap.id ℝ I.V := by
    have hev : (χ ∘ χ.symm) =ᶠ[𝓝 (χ (nodeBaseX B b y))] id :=
      Filter.eventually_of_mem (χ.open_target.mem_nhds (χ.map_source hx)) fun q hq => χ.right_inv hq
    have h1 := mfderiv_comp (χ (nodeBaseX B b y)) (by simpa [χ.left_inv hx] using hχ_md) hχs_md
    rw [χ.left_inv hx] at h1
    rw [← h1, hev.mfderiv_eq, mfderiv_id]; rfl
  change (mfderiv 𝓘(ℝ, I.V) 𝓘(ℝ, I.V) χ (nodeBaseX B b y))
    (B.e b ((B.bundle.S.chart b).symm y)
      ((B.e b ((B.bundle.S.chart b).symm y)).symm
        (mfderiv 𝓘(ℝ, I.V) 𝓘(ℝ, I.V) χ.symm (χ (nodeBaseX B b y)) v))) = v
  rw [(B.e b ((B.bundle.S.chart b).symm y)).apply_symm_apply]
  exact congrArg (fun L : I.V →L[ℝ] I.V => L v) hcomp

lemma nodeEChartInv_chartJ {y : PlaneCoord} (hy : y ∈ (B.bundle.S.chart b).target)
    (hx : letI := I.J.ac.manifold; nodeBaseX B b y ∈ (chartAt I.V x₀).source)
    (w : Fin (Module.finrank ℝ I.V) → ℝ) :
    letI := I.J.ac.manifold
    nodeEChartInv B b x₀ y (chartJ I.J (chartAt I.V x₀) (nodeUh B b x₀ y)
      (nodeEChart B b x₀ y w)) = (B.bundle.J.J b y).mulVec w := by
  letI := I.J.ac.manifold
  let χ := chartAt I.V x₀
  have hcomp := mfderiv_chart_symm_comp x₀ hx
  have hJ_e : chartJ I.J χ (nodeUh B b x₀ y) (nodeEChart B b x₀ y w) =
      nodeEChart B b x₀ y ((B.bundle.J.J b y).mulVec w) := by
    change mfderiv 𝓘(ℝ, I.V) 𝓘(ℝ, I.V) χ (χ.symm (χ (nodeBaseX B b y)))
      (I.J.ac.endo (χ.symm (χ (nodeBaseX B b y)))
        (mfderiv 𝓘(ℝ, I.V) 𝓘(ℝ, I.V) χ.symm (χ (nodeBaseX B b y))
          (mfderiv 𝓘(ℝ, I.V) 𝓘(ℝ, I.V) χ (nodeBaseX B b y)
            (B.e b ((B.bundle.S.chart b).symm y) w)))) =
      mfderiv 𝓘(ℝ, I.V) 𝓘(ℝ, I.V) χ (nodeBaseX B b y)
        (B.e b ((B.bundle.S.chart b).symm y) ((B.bundle.J.J b y).mulVec w))
    rw [χ.left_inv hx]
    have hcomp_app : mfderiv 𝓘(ℝ, I.V) 𝓘(ℝ, I.V) χ.symm (χ (nodeBaseX B b y))
        (mfderiv 𝓘(ℝ, I.V) 𝓘(ℝ, I.V) χ (nodeBaseX B b y)
          (B.e b ((B.bundle.S.chart b).symm y) w)) =
        B.e b ((B.bundle.S.chart b).symm y) w :=
      congrArg (fun L : TangentSpace 𝓘(ℝ, I.V) (nodeBaseX B b y) →L[ℝ] _ =>
        L (B.e b ((B.bundle.S.chart b).symm y) w)) hcomp
    have hbeJ := B.e_J b ((B.bundle.S.chart b).symm y) ((B.bundle.S.chart b).map_target hy) w
    rw [(B.bundle.S.chart b).right_inv hy] at hbeJ
    exact (congrArg (fun v => mfderiv 𝓘(ℝ, I.V) 𝓘(ℝ, I.V) χ (nodeBaseX B b y)
      (I.J.ac.endo (nodeBaseX B b y) v)) hcomp_app).trans
      (congrArg (mfderiv 𝓘(ℝ, I.V) 𝓘(ℝ, I.V) χ (nodeBaseX B b y)) hbeJ.symm)
  rw [hJ_e, nodeEChartInv_comp_nodeEChart B b x₀ hx]

lemma nodeChartPT_self (hg : g.Good) {q : I.V}
    (hq : letI := I.J.ac.manifold; q ∈ (chartAt I.V x₀).target) (v : I.V) :
    nodeChartPT g x₀ q q v = v := by
  letI := I.J.ac.manifold
  let χ := chartAt I.V x₀
  have hχ_md : MDifferentiableAt 𝓘(ℝ, I.V) 𝓘(ℝ, I.V) χ (χ.symm q) :=
    ((contMDiffOn_chart (I := 𝓘(ℝ, I.V)) (x := x₀) (n := ∞)).mdifferentiableOn (by simp)).mdifferentiableAt
      (χ.open_source.mem_nhds (χ.map_target hq))
  have hχs_md : MDifferentiableAt 𝓘(ℝ, I.V) 𝓘(ℝ, I.V) χ.symm q :=
    ((contMDiffOn_chart_symm (I := 𝓘(ℝ, I.V)) (x := x₀) (n := ∞)).mdifferentiableOn (by simp)).mdifferentiableAt
      (χ.open_target.mem_nhds hq)
  have hcomp : (mfderiv 𝓘(ℝ, I.V) 𝓘(ℝ, I.V) χ (χ.symm q)).comp
      (mfderiv 𝓘(ℝ, I.V) 𝓘(ℝ, I.V) χ.symm q) = ContinuousLinearMap.id ℝ I.V := by
    have hev : (χ ∘ χ.symm) =ᶠ[𝓝 q] id :=
      Filter.eventually_of_mem (χ.open_target.mem_nhds hq) fun z hz => χ.right_inv hz
    rw [← mfderiv_comp q hχ_md hχs_md, hev.mfderiv_eq, mfderiv_id]; rfl
  change mfderiv 𝓘(ℝ, I.V) 𝓘(ℝ, I.V) χ (χ.symm q)
    (g.tube.pt (χ.symm q) (χ.symm q) (mfderiv 𝓘(ℝ, I.V) 𝓘(ℝ, I.V) χ.symm q v)) = v
  rw [(hg.2.2.2.1.2.2.2.2.2.1 (χ.symm q)).2.2.2]
  exact congrArg (fun L : I.V →L[ℝ] I.V => L v) hcomp

/-- Principal symbol bijectivity (ellipticity) of `nodeOp` on `U ⊆ (B.bundle.S.chart b).target`. -/
lemma nodeOp_symbol_bijective {U : Set PlaneCoord} (hUt : U ⊆ (B.bundle.S.chart b).target)
    {y : PlaneCoord} (hy : y ∈ U) {ξ : PlaneCoord} (hξ : ξ ≠ 0) :
    Function.Bijective ((nodeOp B b x₀ g).symbol y ξ).mulVec := by
  have hsq : B.bundle.J.J b y * B.bundle.J.J b y = -1 := B.bundle.J.sq b y (hUt hy)
  have hc : (ξ 0 ^ 2 + ξ 1 ^ 2 : ℝ) ≠ 0 := by
    intro h0
    apply hξ
    have h00 : ξ 0 = 0 := by nlinarith [sq_nonneg (ξ 0), sq_nonneg (ξ 1)]
    have h01 : ξ 1 = 0 := by nlinarith [sq_nonneg (ξ 0), sq_nonneg (ξ 1)]
    ext d
    fin_cases d
    · exact h00
    · exact h01
  let S : Matrix (Fin (Module.finrank ℝ I.V)) (Fin (Module.finrank ℝ I.V)) ℝ :=
    (nodeOp B b x₀ g).symbol y ξ
  let T : Matrix (Fin (Module.finrank ℝ I.V)) (Fin (Module.finrank ℝ I.V)) ℝ :=
    (2 / (ξ 0 ^ 2 + ξ 1 ^ 2)) • (ξ 0 • (1 : Matrix _ _ ℝ) - ξ 1 • B.bundle.J.J b y)
  have hS : S = (1 / 2 : ℝ) • (ξ 0 • (1 : Matrix _ _ ℝ) + ξ 1 • B.bundle.J.J b y) := by
    simp only [S, ChartFirstOrder.symbol, Fin.sum_univ_two, nodeOp, ↓reduceIte,
      Fin.one_eq_zero_iff, OfNat.one_ne_ofNat, smul_add, smul_smul]
    congr 1 <;> congr 1 <;> ring
  have hcalc1 : (ξ 0 • (1 : Matrix _ _ ℝ) + ξ 1 • B.bundle.J.J b y) *
      (ξ 0 • (1 : Matrix _ _ ℝ) - ξ 1 • B.bundle.J.J b y) =
      (ξ 0 ^ 2 + ξ 1 ^ 2) • (1 : Matrix _ _ ℝ) := by
    rw [Matrix.add_mul, Matrix.mul_sub, Matrix.mul_sub]
    simp only [Matrix.smul_mul, Matrix.mul_smul, Matrix.one_mul, Matrix.mul_one, hsq, smul_smul, smul_neg]
    ext i j; simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, Matrix.neg_apply, smul_eq_mul]; ring
  have hcalc2 : (ξ 0 • (1 : Matrix _ _ ℝ) - ξ 1 • B.bundle.J.J b y) *
      (ξ 0 • (1 : Matrix _ _ ℝ) + ξ 1 • B.bundle.J.J b y) =
      (ξ 0 ^ 2 + ξ 1 ^ 2) • (1 : Matrix _ _ ℝ) := by
    rw [Matrix.sub_mul, Matrix.mul_add, Matrix.mul_add]
    simp only [Matrix.smul_mul, Matrix.mul_smul, Matrix.one_mul, Matrix.mul_one, hsq, smul_smul, smul_neg]
    ext i j; simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, Matrix.neg_apply, smul_eq_mul]; ring
  have hST : S * T = 1 := by
    rw [hS]; dsimp only [T]; rw [Matrix.smul_mul, Matrix.mul_smul, smul_smul, hcalc1, smul_smul]
    rw [show (1 / 2 : ℝ) * (2 / (ξ 0 ^ 2 + ξ 1 ^ 2)) * (ξ 0 ^ 2 + ξ 1 ^ 2) = 1 by field_simp [hc], one_smul]
  have hTS : T * S = 1 := by
    rw [hS]; dsimp only [T]; rw [Matrix.smul_mul, Matrix.mul_smul, smul_smul, hcalc2, smul_smul]
    rw [show (2 / (ξ 0 ^ 2 + ξ 1 ^ 2)) * (1 / 2 : ℝ) * (ξ 0 ^ 2 + ξ 1 ^ 2) = 1 by field_simp [hc]; ring, one_smul]
  exact ⟨fun _ _ h12 => by simpa [S, Matrix.mulVec_mulVec, hTS] using congrArg T.mulVec h12,
    fun v => ⟨T.mulVec v, by rw [Matrix.mulVec_mulVec, hST, Matrix.one_mulVec]⟩⟩

end NodeOpDef

end ImplicitAtlas.Impl.Full.GW.AtlasRegularity.GeometricFamily.Fredholm.NearbyIndex.Formula.Lift
end
