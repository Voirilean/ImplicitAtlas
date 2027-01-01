import ImplicitAtlas.Specs.Full.EL.NormalizedElliptic

/-! A smooth order zero `(0,1)` term can be absorbed into the connection of a
compact normalized bundle, without changing the bundles or the atlas. -/

noncomputable section
open scoped Manifold ContDiff

namespace ImplicitAtlas.Impl.Full.GW.AtlasRegularity.GeometricFamily.Fredholm.NearbyIndex.Formula

open ImplicitAtlas.Full ImplicitAtlas.Full.EL

variable {Surf A : Type*} [Fintype A] {ι : Type*} [Fintype ι] [DecidableEq ι]
variable (B : CompactNormalizedBundle Surf A ι)

/-- A smooth order zero term from `V` to `Ω^{0,1} ⊗ V`, in the local frames. -/
structure ZeroOneTerm where
  Z : A → PlaneCoord → Matrix ι ι ℝ
  smooth : ∀ (m : ℕ) (a : A),
    ContDiffOn ℝ m (fun y => fun i j => Z a y i j) (B.S.chart a).target
  compat : ∀ a b, ∀ y ∈ B.S.overlap a b,
    Z b (B.S.change a b y) * B.T.trans a b ((B.S.chart a).symm y) =
      B.F.trans a b ((B.S.chart a).symm y) * Z a y

variable {B}

/-- The change of the connection matrices: `Z` on `∂₀` and `-J Z` on `∂₁`. -/
def ZeroOneTerm.delta (Z : ZeroOneTerm B) (a : A) (y : PlaneCoord) (d : Fin 2) :
    Matrix ι ι ℝ :=
  if d = 0 then Z.Z a y else -(B.J.J a y * Z.Z a y)

lemma ZeroOneTerm.delta_zero (Z : ZeroOneTerm B) (a : A) (y : PlaneCoord) :
    Z.delta a y 0 = Z.Z a y := by simp [ZeroOneTerm.delta]

lemma ZeroOneTerm.delta_one (Z : ZeroOneTerm B) (a : A) (y : PlaneCoord) :
    Z.delta a y 1 = -(B.J.J a y * Z.Z a y) := by simp [ZeroOneTerm.delta]

lemma planeCoord_decomp (v : PlaneCoord) : v = v 0 • planeDir 0 + v 1 • planeDir 1 := by
  ext i
  fin_cases i <;> simp [planeDir]

lemma ZeroOneTerm.delta_transformation (Z : ZeroOneTerm B) (a b : A) (y : PlaneCoord)
    (hy : y ∈ B.S.overlap a b) (v : PlaneCoord) :
    (∑ d : Fin 2, (fderiv ℝ (B.S.change a b) y v) d • Z.delta b (B.S.change a b y) d) *
        B.T.trans a b ((B.S.chart a).symm y) =
      B.T.trans a b ((B.S.chart a).symm y) * (∑ d : Fin 2, v d • Z.delta a y d) := by
  set T := B.T.trans a b ((B.S.chart a).symm y) with hT
  set α := (fderiv ℝ (B.S.change a b) y (planeDir 0)) 0 with hα
  set β := (fderiv ℝ (B.S.change a b) y (planeDir 0)) 1 with hβ
  set Jb := B.J.J b (B.S.change a b y) with hJb
  set X := B.F.trans a b ((B.S.chart a).symm y) * Z.Z a y with hX
  have hyb : B.S.change a b y ∈ (B.S.chart b).target := by
    have h := hy
    unfold ChartSystem.overlap at h
    rw [PartialHomeomorph.trans_source] at h
    exact (B.S.chart b).map_source h.2
  have hsq : Jb * Jb = -1 := B.J.sq b _ hyb
  have h1 : Z.Z b (B.S.change a b y) * T = X := Z.compat a b y hy
  have h2 : T * Z.Z a y = α • X - β • (Jb * X) := by
    have h := B.zeroOne a b y hy
    rw [← hα, ← hβ, ← hJb, ← hT] at h
    rw [← h, Matrix.mul_assoc, ← hX, Matrix.sub_mul, Matrix.smul_mul, Matrix.smul_mul,
      Matrix.one_mul]
  have h3 : T * (B.J.J a y * Z.Z a y) = α • (Jb * X) + β • X := by
    have hc : T * B.J.J a y = Jb * T := B.J.commute a b y hy
    rw [← Matrix.mul_assoc, hc, Matrix.mul_assoc, h2, Matrix.mul_sub, Matrix.mul_smul,
      Matrix.mul_smul, ← Matrix.mul_assoc Jb Jb, hsq, Matrix.neg_mul, Matrix.one_mul]
    module
  have hhol := B.holomorphicAtlas a b y hy
  have hlin : fderiv ℝ (B.S.change a b) y v =
      v 0 • fderiv ℝ (B.S.change a b) y (planeDir 0) +
        v 1 • fderiv ℝ (B.S.change a b) y (planeDir 1) := by
    conv_lhs => rw [planeCoord_decomp v]
    rw [map_add, map_smul, map_smul]
  have w0 : (fderiv ℝ (B.S.change a b) y v) 0 = v 0 * α - v 1 * β := by
    rw [hlin]
    simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, hhol.1, ← hα, ← hβ]
    ring
  have w1 : (fderiv ℝ (B.S.change a b) y v) 1 = v 0 * β + v 1 * α := by
    rw [hlin]
    simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, hhol.2, ← hα, ← hβ]
  simp only [Fin.sum_univ_two, ZeroOneTerm.delta_zero, ZeroOneTerm.delta_one, ← hJb]
  rw [Matrix.add_mul, Matrix.mul_add, Matrix.smul_mul, Matrix.smul_mul, Matrix.mul_smul,
    Matrix.mul_smul, Matrix.neg_mul, Matrix.mul_neg, Matrix.mul_assoc Jb, h1, h2, h3, w0, w1]
  module

lemma ZeroOneTerm.gamma_smooth (Z : ZeroOneTerm B) (m : ℕ) (a : A) :
    ContDiffOn ℝ m (fun y => fun (d : Fin 2) (i j : ι) => (B.Γ.gamma a y d + Z.delta a y d) i j)
      (B.S.chart a).target := by
  refine contDiffOn_pi.2 fun d => contDiffOn_pi.2 fun i => contDiffOn_pi.2 fun j => ?_
  have hg : ContDiffOn ℝ m (fun y => B.Γ.gamma a y d i j) (B.S.chart a).target :=
    contDiffOn_pi.1 (contDiffOn_pi.1 (contDiffOn_pi.1 (B.smoothΓ m a) d) i) j
  have hz : ∀ i j, ContDiffOn ℝ m (fun y => Z.Z a y i j) (B.S.chart a).target :=
    fun i j => contDiffOn_pi.1 (contDiffOn_pi.1 (Z.smooth m a) i) j
  have hJ : ∀ i j, ContDiffOn ℝ m (fun y => B.J.J a y i j) (B.S.chart a).target :=
    fun i j => contDiffOn_pi.1 (contDiffOn_pi.1 (B.J.smooth m a) i) j
  have hd : ContDiffOn ℝ m (fun y => Z.delta a y d i j) (B.S.chart a).target := by
    by_cases h : d = 0
    · simp only [ZeroOneTerm.delta, if_pos h]
      exact hz i j
    · simp only [ZeroOneTerm.delta, if_neg h, Matrix.neg_apply, Matrix.mul_apply]
      exact (ContDiffOn.sum fun k _ => (hJ i k).mul (hz k j)).neg
  exact hg.add hd

/-- The connection `Γ + Δ`. -/
def ZeroOneTerm.connection (Z : ZeroOneTerm B) : BundleConnection B.S B.T where
  gamma a y d := B.Γ.gamma a y d + Z.delta a y d
  contDiffOn_gamma a := Z.gamma_smooth B.S.regularity a
  transformation a b y hy v := by
    have h0 := B.Γ.transformation a b y hy v
    have h1 := Z.delta_transformation a b y hy v
    change (∑ d : Fin 2, (fderiv ℝ (fun z => B.S.chart b ((B.S.chart a).symm z)) y v) d •
        Z.delta b (B.S.chart b ((B.S.chart a).symm y)) d) * B.T.trans a b ((B.S.chart a).symm y) =
      B.T.trans a b ((B.S.chart a).symm y) * (∑ d : Fin 2, v d • Z.delta a y d) at h1
    simp only [smul_add, Finset.sum_add_distrib, Matrix.add_mul, Matrix.mul_add]
    rw [h0, h1]
    abel

/-- The same bundles with the connection `Γ + Δ`. -/
def ZeroOneTerm.absorbed (Z : ZeroOneTerm B) : CompactNormalizedBundle Surf A ι :=
  { B with
    Γ := Z.connection
    smoothΓ := fun m a => Z.gamma_smooth m a }

/-- On classical sections the new operator is `∇^{0,1} + Z`. -/
lemma ZeroOneTerm.absorbed_applySmooth (Z : ZeroOneTerm B) (a : A) (u : PlaneCoord → ι → ℝ)
    (y : PlaneCoord) (hy : y ∈ (B.S.chart a).target) :
    (Z.absorbed.localOperator a).applySmooth u y =
      (B.localOperator a).applySmooth u y + Matrix.mulVec (Z.Z a y) (u y) := by
  have hB : (Z.absorbed.localOperator a).B y = (B.localOperator a).B y + Z.Z a y := by
    change (1 / 2 : ℝ) • ((B.Γ.gamma a y 0 + Z.delta a y 0) +
        B.J.J a y * (B.Γ.gamma a y 1 + Z.delta a y 1)) + 0 =
      (1 / 2 : ℝ) • (B.Γ.gamma a y 0 + B.J.J a y * B.Γ.gamma a y 1) + 0 + Z.Z a y
    rw [Z.delta_zero, Z.delta_one, Matrix.mul_add, Matrix.mul_neg, ← Matrix.mul_assoc,
      B.J.sq a y hy, Matrix.neg_mul, Matrix.one_mul, neg_neg, add_zero, add_zero]
    module
  have hA : (Z.absorbed.localOperator a).A = (B.localOperator a).A := rfl
  unfold ChartFirstOrder.applySmooth ChartFirstOrder.onJet
  rw [hA, hB, Matrix.add_mulVec, add_assoc]

end ImplicitAtlas.Impl.Full.GW.AtlasRegularity.GeometricFamily.Fredholm.NearbyIndex.Formula
end
