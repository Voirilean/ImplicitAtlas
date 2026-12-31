import ImplicitAtlas.Impl.Full.GW.NormalizationIndexParts.OperatorExistence.LocalFrame

/-!
# Local `(0,1)`-endomorphism tensor `Z = -(D U) U⁻¹`

On each `SplitFrames` witness `(a, U, e)` around `p : Piece ℂ K` and chart `b`, we define
`localZ(y) = -(D_b Φ_b)(y) ∘ Φ_b(y)⁻¹`, prove the Cauchy–Riemann invariance lemma for
holomorphic column rescalings, and prove smoothness of `localZ` on `chartDomain B b U`.
-/

noncomputable section

namespace ImplicitAtlas.Impl.Full.GW.NormalizationIndexParts.OperatorExistence

open Set Filter Topology Matrix
open scoped Manifold ContDiff
open ImplicitAtlas.Full.EL ImplicitAtlas.Full.GW ImplicitAtlas.Full.GW.NodalIndex
open ImplicitAtlas.Impl.Full.XP.Completion.HamiltonianFloer.Components

variable {Γ : NodalCurve} {A ι : Type} [Fintype A] [Fintype ι] [DecidableEq ι]
variable (B : CompactNormalizedBundle Γ.N A ι)

/-- **Cauchy–Riemann Leibniz lemma**: if `Φ` is a `J`-linear smooth local frame and `g_j` are
holomorphic near `y` (i.e. `∂₁ g_j(y) = I * ∂₀ g_j(y)`), then applying `B.localOperator b` to
`z ↦ Φ(z)(fun j => g_j(z) * v j)` gives the same result at `y` as freezing `g_j` at `y`. -/
theorem localOperator_applySmooth_holomorphic_mul {n : ℕ} (b : A) {y : PlaneCoord}
    (hy : y ∈ (B.S.chart b).target)
    (Φ : PlaneCoord → (Fin n → ℂ) → (ι → ℝ))
    (hΦlin : ∀ y', ∀ c : ℝ, ∀ u w : Fin n → ℂ, Φ y' (u + w) = Φ y' u + Φ y' w ∧
      Φ y' (c • u) = c • Φ y' u)
    (hΦJ : ∀ u, Φ y (Complex.I • u) = (B.J.J b y).mulVec (Φ y u))
    (hΦdiff : ∀ u, DifferentiableAt ℝ (fun z => Φ z u) y)
    (g : Fin n → PlaneCoord → ℂ)
    (hgdiff : ∀ j, DifferentiableAt ℝ (g j) y)
    (hgCR : ∀ j, fderiv ℝ (g j) y (planeDir 1) = Complex.I * fderiv ℝ (g j) y (planeDir 0))
    (v : Fin n → ℂ) :
    (B.localOperator b).applySmooth (fun z => Φ z (fun j => g j z * v j)) y =
      (B.localOperator b).applySmooth (fun z => Φ z (fun j => g j y * v j)) y := by
  have hΦ_sum : ∀ y' (f : Fin n → (Fin n → ℂ)),
      Φ y' (∑ j, f j) = ∑ j, Φ y' (f j) := by
    intro y' f
    have h0 : Φ y' 0 = 0 := by
      have := (hΦlin y' 0 0 0).2; simpa using this
    exact Finset.induction_on Finset.univ (by simp [h0]) fun j s hj ih => by
      rw [Finset.sum_insert hj, Finset.sum_insert hj, (hΦlin y' 0 _ _).1, ih]
  have hΦ_decomp : ∀ y' (u : Fin n → ℂ),
      Φ y' u = ∑ j : Fin n, ((u j).re • Φ y' (Pi.single j 1) +
        (u j).im • Φ y' (Pi.single j Complex.I)) := by
    intro y' u
    have hu : u = ∑ j : Fin n, ((u j).re • (Pi.single j (1 : ℂ) : Fin n → ℂ) +
        (u j).im • (Pi.single j Complex.I : Fin n → ℂ)) := by
      ext j
      simp [Finset.sum_apply, Pi.single_apply, Complex.real_smul, Finset.sum_add_distrib,
        Complex.re_add_im]
    conv_lhs => rw [hu]
    rw [hΦ_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [(hΦlin y' 0 _ _).1, (hΦlin y' (u j).re _ 0).2, (hΦlin y' (u j).im _ 0).2]
  have hfd : ∀ dir : PlaneCoord,
      fderiv ℝ (fun z => Φ z (fun j => g j z * v j)) y dir =
        fderiv ℝ (fun z => Φ z (fun j => g j y * v j)) y dir +
        Φ y (fun j => fderiv ℝ (g j) y dir * v j) := by
    intro dir
    have hfun : (fun z => Φ z (fun j => g j z * v j)) =
        fun z => ∑ j : Fin n, (((g j z * v j).re • Φ z (Pi.single j 1)) +
          ((g j z * v j).im • Φ z (Pi.single j Complex.I))) := by
      funext z; exact hΦ_decomp z _
    have hconst : (fun z => Φ z (fun j => g j y * v j)) =
        fun z => ∑ j : Fin n, (((g j y * v j).re • Φ z (Pi.single j 1)) +
          ((g j y * v j).im • Φ z (Pi.single j Complex.I))) := by
      funext z; exact hΦ_decomp z _
    have hgv : ∀ j, DifferentiableAt ℝ (fun z => g j z * v j) y := fun j =>
      (hgdiff j).mul_const (v j)
    have hre : ∀ j, DifferentiableAt ℝ (fun z => (g j z * v j).re) y := fun j =>
      Complex.reCLM.differentiableAt.comp y (hgv j)
    have him : ∀ j, DifferentiableAt ℝ (fun z => (g j z * v j).im) y := fun j =>
      Complex.imCLM.differentiableAt.comp y (hgv j)
    have hre_fd : ∀ j, fderiv ℝ (fun z => (g j z * v j).re) y dir =
        (fderiv ℝ (g j) y dir * v j).re := by
      intro j
      have h1 : fderiv ℝ (fun z => (g j z * v j).re) y =
          Complex.reCLM.comp (fderiv ℝ (fun z => g j z * v j) y) :=
        (Complex.reCLM.hasFDerivAt.comp y (hgv j).hasFDerivAt).fderiv
      have h2 : fderiv ℝ (fun z => g j z * v j) y dir = fderiv ℝ (g j) y dir * v j := by
        have := ((hgdiff j).hasFDerivAt.mul_const (v j)).fderiv
        rw [this]; simp [smul_eq_mul, mul_comm]
      rw [h1, ContinuousLinearMap.comp_apply, h2]; rfl
    have him_fd : ∀ j, fderiv ℝ (fun z => (g j z * v j).im) y dir =
        (fderiv ℝ (g j) y dir * v j).im := by
      intro j
      have h1 : fderiv ℝ (fun z => (g j z * v j).im) y =
          Complex.imCLM.comp (fderiv ℝ (fun z => g j z * v j) y) :=
        (Complex.imCLM.hasFDerivAt.comp y (hgv j).hasFDerivAt).fderiv
      have h2 : fderiv ℝ (fun z => g j z * v j) y dir = fderiv ℝ (g j) y dir * v j := by
        have := ((hgdiff j).hasFDerivAt.mul_const (v j)).fderiv
        rw [this]; simp [smul_eq_mul, mul_comm]
      rw [h1, ContinuousLinearMap.comp_apply, h2]; rfl
    rw [hfun, hconst, hΦ_decomp y (fun j => fderiv ℝ (g j) y dir * v j)]
    rw [fderiv_sum (fun j _ => ((hre j).smul (hΦdiff _)).add ((him j).smul (hΦdiff _)))]
    rw [fderiv_sum (fun j _ => ((differentiableAt_const _).smul (hΦdiff _)).add
      ((differentiableAt_const _).smul (hΦdiff _)))]
    simp only [ContinuousLinearMap.sum_apply, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [fderiv_add ((hre j).smul (hΦdiff _)) ((him j).smul (hΦdiff _))]
    rw [fderiv_add ((differentiableAt_const _).smul (hΦdiff _))
      ((differentiableAt_const _).smul (hΦdiff _))]
    simp only [ContinuousLinearMap.add_apply]
    rw [fderiv_smul (hre j) (hΦdiff _), fderiv_smul (him j) (hΦdiff _)]
    rw [fderiv_const_smul (hΦdiff _), fderiv_const_smul (hΦdiff _)]
    simp only [ContinuousLinearMap.add_apply, ContinuousLinearMap.smul_apply,
      ContinuousLinearMap.smulRight_apply, hre_fd j, him_fd j]
    abel
  rw [B.localOperator_applySmooth, B.localOperator_applySmooth]
  simp only [zeroOneProjection, BundleConnection.covariantDeriv, hfd]
  have hCRvec : (fun j => fderiv ℝ (g j) y (planeDir 1) * v j) =
      Complex.I • (fun j => fderiv ℝ (g j) y (planeDir 0) * v j) := by
    ext j
    simp [hgCR j, mul_assoc]
  have hJJ : (B.J.J b y).mulVec ((B.J.J b y).mulVec
      (Φ y (fun j => fderiv ℝ (g j) y (planeDir 0) * v j))) =
      - Φ y (fun j => fderiv ℝ (g j) y (planeDir 0) * v j) := by
    rw [Matrix.mulVec_mulVec, B.J.sq b y hy, Matrix.neg_mulVec, Matrix.one_mulVec]
  rw [hCRvec, hΦJ]
  simp only [Matrix.mulVec_add, hJJ]
  congr 1
  abel

/-- The local `(0,1)`-endomorphism matrix `Z_b(y) = -(D_b Φ_b)(y) ∘ Φ_b(y)⁻¹` associated with a
`SplitFrames` witness `(a, U, e)` at `p` in chart `b`, at `y ∈ chartDomain B b U`. -/
def localZ (b a : A) {K : ConnectedComponents Γ.N} {U : Set (Piece ℂ K)}
    (p : Piece ℂ K) {n : ℕ} (e : Piece ℂ K → ((Fin n → ℂ) ≃ₗ[ℝ] (ι → ℝ)))
    (haU : ∀ q ∈ U, q.val ∈ (B.S.chart a).source)
    {y : PlaneCoord} (hy : y ∈ chartDomain B b U) : Matrix ι ι ℝ :=
  Matrix.of fun i j =>
    - ((B.localOperator b).applySmooth
        (fun z => localFrame B b a p e z ((localFrameEquiv B b a p e haU hy).symm (Pi.single j 1)))
        y) i

/-- Key characterizing equation: `localZ(y) *ᵥ Φ_b(y)(v) = - (D_b (Φ_b(·)(v)))(y)`. -/
theorem localZ_mulVec (hHol : HolomorphicCharts Γ B) (b a : A)
    {K : ConnectedComponents Γ.N} {U : Set (Piece ℂ K)} (hU : IsOpen U) (p : Piece ℂ K)
    {n : ℕ} (e : Piece ℂ K → ((Fin n → ℂ) ≃ₗ[ℝ] (ι → ℝ)))
    (haU : ∀ q ∈ U, q.val ∈ (B.S.chart a).source)
    (heS : ∀ v, ContMDiffOn 𝓘(ℝ, ℂ) 𝓘(ℝ, ι → ℝ) ∞ (fun q => e q v) U)
    {y : PlaneCoord} (hy : y ∈ chartDomain B b U) (v : Fin n → ℂ) :
    (localZ B b a p e haU hy).mulVec (localFrame B b a p e y v) =
      - (B.localOperator b).applySmooth (fun z => localFrame B b a p e z v) y := by
  have hdiff : ∀ u, DifferentiableAt ℝ (fun z => localFrame B b a p e z u) y := fun u =>
    ((localFrame_contDiffOn B hHol b a p e haU heS u 1).contDiffAt
      ((isOpen_chartDomain hHol b hU).mem_nhds hy)).differentiableAt le_rfl
  set E := localFrameEquiv B b a p e haU hy
  set w : ι → ℝ := E v
  have hv : v = ∑ j : ι, w j • E.symm (Pi.single j 1) := by
    have hw : w = ∑ j : ι, w j • (Pi.single j (1 : ℝ) : ι → ℝ) := by
      ext i; simp [Finset.sum_apply, Pi.single_apply]
    calc v = E.symm w := (E.symm_apply_apply v).symm
      _ = E.symm (∑ j : ι, w j • (Pi.single j (1 : ℝ) : ι → ℝ)) := by rw [← hw]
      _ = ∑ j : ι, w j • E.symm (Pi.single j 1) := by simp [map_sum, _root_.map_smul]
  have hfun : (fun z => localFrame B b a p e z v) =
      fun z => ∑ j : ι, w j • localFrame B b a p e z (E.symm (Pi.single j 1)) := by
    funext z
    ext i
    conv_lhs => rw [hv]
    simp only [localFrame, map_sum, _root_.map_smul, Matrix.mulVec, dotProduct,
      Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun j _ => ?_
    exact Finset.sum_congr rfl fun k _ => by ring
  have hfd : ∀ dir, fderiv ℝ (fun z => localFrame B b a p e z v) y dir =
      ∑ j : ι, w j • fderiv ℝ (fun z => localFrame B b a p e z (E.symm (Pi.single j 1))) y dir := by
    intro dir
    rw [hfun, fderiv_sum (fun j _ => (differentiableAt_const _).smul (hdiff _))]
    simp only [ContinuousLinearMap.sum_apply]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [fderiv_const_smul (hdiff _)]
    rfl
  ext i
  simp only [Matrix.mulVec, dotProduct, localZ, Matrix.of_apply, Pi.neg_apply,
    neg_mul, Finset.sum_neg_distrib]
  congr 1
  simp only [ChartFirstOrder.applySmooth, ChartFirstOrder.onJet, hfd, Pi.add_apply,
    Finset.sum_apply, Matrix.mulVec, dotProduct, Pi.smul_apply, smul_eq_mul, Finset.mul_sum,
    add_mul]
  rw [Finset.sum_add_distrib]
  congr 1
  · simp only [Finset.sum_mul]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun d _ => ?_
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun k _ => ?_
    exact Finset.sum_congr rfl fun j _ => by
      have hwj : localFrame B b a p e y v j = w j := rfl
      rw [hwj]; ring
  · have hfun_y : localFrame B b a p e y v =
        ∑ j : ι, w j • localFrame B b a p e y (E.symm (Pi.single j 1)) := congrFun hfun y
    conv_rhs => rw [hfun_y]
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Finset.mul_sum, Finset.sum_mul]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun k _ => ?_
    exact Finset.sum_congr rfl fun j _ => by
      have hwj : localFrame B b a p e y v j = w j := rfl
      rw [hwj]; ring

private theorem contDiffOn_finset_prod {β : Type*} [DecidableEq β] {U : Set PlaneCoord} {m : ℕ}
    (s : Finset β) (f : β → PlaneCoord → ℝ) (hf : ∀ k ∈ s, ContDiffOn ℝ m (f k) U) :
    ContDiffOn ℝ m (fun y => ∏ k ∈ s, f k y) U := by
  induction s using Finset.induction_on with
  | empty => simpa using (contDiffOn_const : ContDiffOn ℝ m (fun _ : PlaneCoord => (1 : ℝ)) U)
  | @insert a t hat ih =>
    have heq : (fun y => ∏ k ∈ insert a t, f k y) = fun y => f a y * ∏ k ∈ t, f k y := by
      funext y; exact Finset.prod_insert hat
    rw [heq]
    exact (hf a (Finset.mem_insert_self a t)).mul
      (ih fun k hk => hf k (Finset.mem_insert_of_mem hk))

private theorem contDiffOn_matrix_inv {ι : Type} [Fintype ι] [DecidableEq ι]
    {U : Set PlaneCoord} {m : ℕ} (M : PlaneCoord → Matrix ι ι ℝ)
    (hM : ∀ i j, ContDiffOn ℝ m (fun y => M y i j) U)
    (hunit : ∀ y ∈ U, IsUnit (M y).det) :
    ∀ r s, ContDiffOn ℝ m (fun y => (M y)⁻¹ r s) U := by
  have hdet : ContDiffOn ℝ m (fun y => (M y).det) U := by
    simp only [Matrix.det_apply, Units.smul_def, zsmul_eq_mul]
    exact ContDiffOn.sum fun σ _ => contDiffOn_const.mul
      (contDiffOn_finset_prod Finset.univ (fun k y => M y (σ k) k) fun k _ => hM (σ k) k)
  have hadj : ∀ r s, ContDiffOn ℝ m (fun y => (M y).adjugate r s) U := by
    intro r s
    simp only [Matrix.adjugate_apply, Matrix.updateRow_apply, Matrix.det_apply,
      Units.smul_def, zsmul_eq_mul]
    refine ContDiffOn.sum fun σ _ => contDiffOn_const.mul
      (contDiffOn_finset_prod Finset.univ (fun k y => if σ k = s then (Pi.single r (1 : ℝ) : ι → ℝ) k
        else M y (σ k) k) fun k _ => ?_)
    by_cases hk : σ k = s
    · simp only [hk, ↓reduceIte]; exact contDiffOn_const
    · simp only [hk, ↓reduceIte]; exact hM (σ k) k
  intro r s
  have hinv_eq : ∀ y ∈ U, (M y)⁻¹ r s = ((M y).det)⁻¹ * (M y).adjugate r s := fun y _ => by
    simp [Matrix.inv_def, Ring.inverse_eq_inv']
  exact (ContDiffOn.mul (hdet.inv fun y hy => isUnit_iff_ne_zero.mp (hunit y hy))
    (hadj r s)).congr hinv_eq

/-- Smoothness of `localZ` on `chartDomain B b U` (using the local matrix formula `B_mat * A⁻¹`). -/
theorem localZ_contDiffOn (hHol : HolomorphicCharts Γ B) (b a : A)
    {K : ConnectedComponents Γ.N} {U : Set (Piece ℂ K)} (hU : IsOpen U) (p : Piece ℂ K)
    {n : ℕ} (e : Piece ℂ K → ((Fin n → ℂ) ≃ₗ[ℝ] (ι → ℝ)))
    (haU : ∀ q ∈ U, q.val ∈ (B.S.chart a).source)
    (heS : ∀ v, ContMDiffOn 𝓘(ℝ, ℂ) 𝓘(ℝ, ι → ℝ) ∞ (fun q => e q v) U)
    (Z : PlaneCoord → Matrix ι ι ℝ)
    (hZ : ∀ y (hy : y ∈ chartDomain B b U), Z y = localZ B b a p e haU hy) (m : ℕ) :
    ContDiffOn ℝ m (fun y i j => Z y i j) (chartDomain B b U) := by
  have hopen := isOpen_chartDomain hHol b hU
  intro y₀ hy₀
  suffices ContDiffAt ℝ m (fun y i j => Z y i j) y₀ from this.contDiffWithinAt
  set E₀ := localFrameEquiv B b a p e haU hy₀
  set A_mat : PlaneCoord → Matrix ι ι ℝ := fun y =>
    Matrix.of fun i j => localFrame B b a p e y (E₀.symm (Pi.single j 1)) i
  set B_mat : PlaneCoord → Matrix ι ι ℝ := fun y =>
    Matrix.of fun i j =>
      - ((B.localOperator b).applySmooth
          (fun z => localFrame B b a p e z (E₀.symm (Pi.single j 1))) y) i
  have hA_eq : ∀ y (hy : y ∈ chartDomain B b U), Z y * A_mat y = B_mat y := by
    intro y hy
    ext i j
    rw [hZ y hy]
    have hcol : (localZ B b a p e haU hy * A_mat y) i j =
        ((localZ B b a p e haU hy).mulVec (localFrame B b a p e y (E₀.symm (Pi.single j 1)))) i := by
      simp [Matrix.mul_apply, Matrix.mulVec, dotProduct, A_mat]
    rw [hcol, localZ_mulVec B hHol b a hU p e haU heS hy]
    rfl
  have hA_unit : ∀ y (hy : y ∈ chartDomain B b U), IsUnit (A_mat y).det := by
    intro y hy
    set Ey := localFrameEquiv B b a p e haU hy
    set f : (ι → ℝ) ≃ₗ[ℝ] (ι → ℝ) := E₀.symm.trans Ey
    have hf : ∀ v, (A_mat y).mulVec v = f v := by
      intro v
      have hv : v = ∑ j : ι, v j • (Pi.single j (1 : ℝ) : ι → ℝ) := by
        ext k; simp [Finset.sum_apply, Pi.single_apply]
      conv_rhs => rw [hv]
      rw [map_sum]
      ext i
      simp only [Matrix.mulVec, dotProduct, Finset.sum_apply, _root_.map_smul, Pi.smul_apply,
        smul_eq_mul, A_mat, Matrix.of_apply, f, Ey, LinearEquiv.trans_apply, localFrameEquiv_apply]
      exact Finset.sum_congr rfl fun j _ => mul_comm _ _
    set Ainv : Matrix ι ι ℝ := Matrix.of fun i j => f.symm (Pi.single j 1) i
    have hmul : A_mat y * Ainv = 1 := by
      ext i j
      have h1 : (A_mat y * Ainv) i j = ((A_mat y).mulVec (f.symm (Pi.single j 1))) i := by
        simp [Matrix.mul_apply, Matrix.mulVec, dotProduct, Ainv]
      rw [h1, hf, f.apply_symm_apply]
      simp [Pi.single_apply, Matrix.one_apply, eq_comm]
    exact isUnit_iff_ne_zero.mpr fun hdet => by
      have := congrArg Matrix.det hmul
      rw [Matrix.det_mul, hdet, zero_mul, Matrix.det_one] at this
      exact zero_ne_one this
  have hZ_eq : ∀ y (hy : y ∈ chartDomain B b U), Z y = B_mat y * (A_mat y)⁻¹ := by
    intro y hy
    have hmul := hA_eq y hy
    calc Z y = Z y * (A_mat y * (A_mat y)⁻¹) := by
          rw [Matrix.mul_nonsing_inv _ (hA_unit y hy), Matrix.mul_one]
      _ = (Z y * A_mat y) * (A_mat y)⁻¹ := (Matrix.mul_assoc _ _ _).symm
      _ = B_mat y * (A_mat y)⁻¹ := by rw [hmul]
  have hA_smooth : ∀ i j, ContDiffOn ℝ m (fun y => A_mat y i j) (chartDomain B b U) := fun i j =>
    (contDiffOn_pi.mp (localFrame_contDiffOn B hHol b a p e haU heS _ m)) i
  have hB_smooth : ∀ i j, ContDiffOn ℝ m (fun y => B_mat y i j) (chartDomain B b U) := by
    intro i j
    set u : PlaneCoord → ι → ℝ := fun z => localFrame B b a p e z (E₀.symm (Pi.single j 1))
    have hu : ContDiffOn ℝ (m + 1) u (chartDomain B b U) :=
      localFrame_contDiffOn B hHol b a p e haU heS _ (m + 1)
    have hfd_all : ContDiffOn ℝ m (fderiv ℝ u) (chartDomain B b U) := by
      intro y hy
      have huAt : ContDiffAt ℝ ((m : ℕ) + 1 : ℕ) u y := hu.contDiffAt (hopen.mem_nhds hy)
      exact (huAt.fderiv_right (by norm_cast)).contDiffWithinAt
    have hfd0 : ContDiffOn ℝ m (fun y => fderiv ℝ u y (planeDir 0)) (chartDomain B b U) :=
      hfd_all.clm_apply contDiffOn_const
    have hfd1 : ContDiffOn ℝ m (fun y => fderiv ℝ u y (planeDir 1)) (chartDomain B b U) :=
      hfd_all.clm_apply contDiffOn_const
    have hJ : ∀ r s, ContDiffOn ℝ m (fun y => B.J.J b y r s) (chartDomain B b U) := fun r s =>
      (contDiffOn_pi.mp (contDiffOn_pi.mp (B.J.smooth m b) r) s).mono inter_subset_left
    have hΓ : ∀ d r s, ContDiffOn ℝ m (fun y => B.Γ.gamma b y d r s) (chartDomain B b U) :=
      fun d r s => (contDiffOn_pi.mp (contDiffOn_pi.mp (contDiffOn_pi.mp
        (B.smoothΓ m b) d) r) s).mono inter_subset_left
    have hB_op : ∀ r s, ContDiffOn ℝ m (fun y => (B.localOperator b).B y r s)
        (chartDomain B b U) := by
      intro r s
      show ContDiffOn ℝ m (fun y => ((1 / 2 : ℝ) •
        (B.Γ.gamma b y 0 + B.J.J b y * B.Γ.gamma b y 1) + (0 : Matrix ι ι ℝ)) r s) _
      simp only [Matrix.add_apply, Matrix.smul_apply, Matrix.mul_apply, Matrix.zero_apply,
        smul_eq_mul, add_zero]
      exact contDiffOn_const.mul ((hΓ 0 r s).add
        (ContDiffOn.sum fun k _ => (hJ r k).mul (hΓ 1 k s)))
    have hA_op : ∀ d r s, ContDiffOn ℝ m (fun y => (B.localOperator b).A y d r s)
        (chartDomain B b U) := by
      intro d r s
      show ContDiffOn ℝ m (fun y => ((1 / 2 : ℝ) •
        (if d = 0 then (1 : Matrix ι ι ℝ) else B.J.J b y)) r s) _
      by_cases hd : d = 0
      · simp only [hd, ↓reduceIte, Matrix.smul_apply, smul_eq_mul]; exact contDiffOn_const
      · simp only [hd, ↓reduceIte, Matrix.smul_apply, smul_eq_mul]
        exact contDiffOn_const.mul (hJ r s)
    show ContDiffOn ℝ m (fun y => - ((B.localOperator b).applySmooth u y i)) _
    have hexp : (fun y => - ((B.localOperator b).applySmooth u y i)) =
        fun y => - ((∑ d : Fin 2, ∑ k, (B.localOperator b).A y d i k *
          fderiv ℝ u y (planeDir d) k) + ∑ k, (B.localOperator b).B y i k * u y k) := by
      funext y; simp [ChartFirstOrder.applySmooth, ChartFirstOrder.onJet, Matrix.mulVec, dotProduct]
    rw [hexp]
    refine ((ContDiffOn.sum fun d _ => ContDiffOn.sum fun k _ => ?_).add
      (ContDiffOn.sum fun k _ => (hB_op i k).mul
        ((contDiffOn_pi.mp (hu.of_le (by norm_cast; omega))) k))).neg
    fin_cases d
    · exact (hA_op 0 i k).mul ((contDiffOn_pi.mp hfd0) k)
    · exact (hA_op 1 i k).mul ((contDiffOn_pi.mp hfd1) k)
  have hinv : ∀ r s, ContDiffOn ℝ m (fun y => (A_mat y)⁻¹ r s) (chartDomain B b U) :=
    contDiffOn_matrix_inv A_mat hA_smooth hA_unit
  have hprod : ContDiffOn ℝ m (fun y i j => (B_mat y * (A_mat y)⁻¹) i j) (chartDomain B b U) :=
    contDiffOn_pi.mpr fun i => contDiffOn_pi.mpr fun j =>
      ContDiffOn.sum fun k _ => (hB_smooth i k).mul (hinv k j)
  refine (hprod.congr fun y hy => ?_).contDiffAt (hopen.mem_nhds hy₀)
  funext i j
  rw [hZ_eq y hy]

end ImplicitAtlas.Impl.Full.GW.NormalizationIndexParts.OperatorExistence
end
