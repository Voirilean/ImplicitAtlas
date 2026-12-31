import ImplicitAtlas.Specs.Full.GW.NormalizationIndexSplit
import ImplicitAtlas.Impl.Full.XP.TerminalAnalysis.RecoveredFredholm.Elliptic.Normalization.Compat.Basic

/-!
# Local `J`-linear frames on `HolomorphicCharts`

Helper infrastructure for `OperatorExistence`:
1. The identification `planeToComplex : PlaneCoord ≃L[ℝ] ℂ` and the Cauchy–Riemann relation
   `∂₁ f = I * ∂₀ f` for `ℂ`-differentiable functions.
2. Smoothness and holomorphy of `(B.S.chart b).symm` and `chartToPiece` from `HolomorphicCharts`.
3. The local smooth `J`-linear frame `localFrame` transported from a `SplitFrames` witness
   `(a, U, e)` to any chart `b`.
-/

noncomputable section

namespace ImplicitAtlas.Impl.Full.GW.NormalizationIndexParts.OperatorExistence

open Set Filter Topology Matrix
open scoped Classical Manifold ContDiff
open ImplicitAtlas.Full.EL ImplicitAtlas.Full.GW ImplicitAtlas.Full.GW.NodalIndex
open ImplicitAtlas.Impl.Full.XP.Completion.HamiltonianFloer.Components
open ImplicitAtlas.Impl.Full.XP.TerminalAnalysis.RecoveredFredholm.Elliptic.Normalization

/-! ### 1. Identification of `PlaneCoord` with `ℂ` -/

@[simp] theorem planeCoord_eta (y : PlaneCoord) : ![y 0, y 1] = y := by
  ext i; fin_cases i <;> rfl

/-- The standard `ℝ`-linear equivalence `PlaneCoord ≃L[ℝ] ℂ`, sending `(x, y)` to `x + i y`. -/
def planeToComplex : PlaneCoord ≃L[ℝ] ℂ :=
  LinearEquiv.toContinuousLinearEquiv
    { toFun := fun y => (y 0 : ℂ) + (y 1 : ℂ) * Complex.I
      invFun := fun w => ![w.re, w.im]
      map_add' := fun x y => by
        simp only [PiLp.add_apply, Complex.ofReal_add]
        ring
      map_smul' := fun r x => by
        simp only [PiLp.smul_apply, smul_eq_mul, Complex.ofReal_mul, RingHom.id_apply,
          Complex.real_smul]
        ring
      left_inv := fun y => by
        ext i
        fin_cases i <;> simp
      right_inv := fun w => by
        apply Complex.ext <;> simp }

@[simp] theorem planeToComplex_apply (y : PlaneCoord) :
    planeToComplex y = (y 0 : ℂ) + (y 1 : ℂ) * Complex.I := rfl

@[simp] theorem planeToComplex_symm_apply (w : ℂ) :
    planeToComplex.symm w = ![w.re, w.im] := rfl

@[simp] theorem planeToComplex_planeDir_zero : planeToComplex (planeDir 0) = 1 := by
  simp [planeDir, EuclideanSpace.single_apply]

@[simp] theorem planeToComplex_planeDir_one : planeToComplex (planeDir 1) = Complex.I := by
  simp [planeDir, EuclideanSpace.single_apply]

/-- A function `f : PlaneCoord → ℂ` that is `ℂ`-differentiable at `planeToComplex y` satisfies the
Cauchy–Riemann relation `∂₁ f(y) = I * ∂₀ f(y)`. -/
theorem cauchyRiemann_of_differentiableAt_complex {f : ℂ → ℂ} {y : PlaneCoord}
    (hf : DifferentiableAt ℂ f (planeToComplex y)) :
    DifferentiableAt ℝ (fun z => f (planeToComplex z)) y ∧
    fderiv ℝ (fun z => f (planeToComplex z)) y (planeDir 1) =
      Complex.I * fderiv ℝ (fun z => f (planeToComplex z)) y (planeDir 0) := by
  have hcomp : HasFDerivAt (fun z => f (planeToComplex z))
      (((fderiv ℂ f (planeToComplex y)).restrictScalars ℝ).comp
        planeToComplex.toContinuousLinearMap) y :=
    (hf.hasFDerivAt.restrictScalars ℝ).comp y planeToComplex.hasFDerivAt
  refine ⟨hcomp.differentiableAt, ?_⟩
  rw [hcomp.fderiv]
  simp only [ContinuousLinearMap.comp_apply, ContinuousLinearEquiv.coe_coe,
    planeToComplex_planeDir_one, planeToComplex_planeDir_zero]
  have h1 := (fderiv ℂ f (planeToComplex y)).map_smul Complex.I (1 : ℂ)
  simp only [smul_eq_mul, mul_one] at h1
  exact h1

/-! ### 2. Holomorphic chart regularity from `HolomorphicCharts` -/

section Charts

variable {Γ : NodalCurve} {A ι : Type} [Fintype A] [Fintype ι] [DecidableEq ι]
variable {B : CompactNormalizedBundle Γ.N A ι}

theorem chart_symm_contMDiffOn_complex (hHol : HolomorphicCharts Γ B) (b : A) :
    ContMDiffOn 𝓘(ℂ, ℂ) 𝓘(ℂ, ℂ) ω (fun w : ℂ => (B.S.chart b).symm (planeToComplex.symm w))
      (planeToComplex '' (B.S.chart b).target) := by
  have hset : planeToComplex '' (B.S.chart b).target =
      {w : ℂ | ![w.re, w.im] ∈ (B.S.chart b).target} := by
    ext w
    constructor
    · rintro ⟨y, hy, rfl⟩
      simpa using hy
    · intro hw
      exact ⟨planeToComplex.symm w, hw, planeToComplex.apply_symm_apply w⟩
  rw [hset]
  exact (hHol b).2.2

/-- Converting `ContMDiffOn 𝓘(ℂ, ℂ) 𝓘(ℂ, ℂ) ω` to `ContMDiffOn 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) ∞`. -/
theorem contMDiffOn_real_of_complex {f : ℂ → Γ.N} {s : Set ℂ}
    (hf : ContMDiffOn 𝓘(ℂ, ℂ) 𝓘(ℂ, ℂ) ω f s) :
    ContMDiffOn 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) ∞ f s := by
  intro w hw
  have hC := (hf w hw).of_le (le_top : (∞ : WithTop ℕ∞) ≤ ω)
  rw [contMDiffWithinAt_iff] at hC ⊢
  refine ⟨hC.1, ?_⟩
  have h2 := hC.2.restrict_scalars ℝ
  simpa [extChartAt, modelWithCornersSelf_coe, modelWithCornersSelf_coe_symm] using h2

theorem chart_symm_contMDiffOn_real (hHol : HolomorphicCharts Γ B) (b : A) :
    ContMDiffOn 𝓘(ℝ, PlaneCoord) 𝓘(ℝ, ℂ) ∞ (fun y : PlaneCoord => (B.S.chart b).symm y)
      (B.S.chart b).target := by
  have hR := contMDiffOn_real_of_complex (chart_symm_contMDiffOn_complex hHol b)
  have hcomp := hR.comp planeToComplex.contDiff.contMDiff.contMDiffOn
    (mapsTo_image planeToComplex (B.S.chart b).target)
  refine hcomp.congr fun y _ => ?_
  simp

theorem chart_symm_continuousOn (hHol : HolomorphicCharts Γ B) (b : A) :
    ContinuousOn (fun y : PlaneCoord => (B.S.chart b).symm y) (B.S.chart b).target :=
  (chart_symm_contMDiffOn_real hHol b).continuousOn

/-- Open domain in chart `b` corresponding to an open subset `U` of a connected component `K`. -/
def chartDomain (B : CompactNormalizedBundle Γ.N A ι) (b : A)
    {K : ConnectedComponents Γ.N} (U : Set (Piece ℂ K)) : Set PlaneCoord :=
  (B.S.chart b).target ∩ (fun y => (B.S.chart b).symm y) ⁻¹' (Subtype.val '' U)

theorem isOpen_chartDomain (hHol : HolomorphicCharts Γ B) (b : A)
    {K : ConnectedComponents Γ.N} {U : Set (Piece ℂ K)} (hU : IsOpen U) :
    IsOpen (chartDomain B b U) := by
  have hval : IsOpen (Subtype.val '' U : Set Γ.N) :=
    (compSet_isOpen ℂ K).isOpenMap_subtype_val U hU
  exact (chart_symm_continuousOn hHol b).isOpen_inter_preimage (B.S.isOpen_target b) hval

/-- Lift of `(B.S.chart b).symm` into `Piece ℂ K` (defined on `chartDomain B b U`, junk outside). -/
def chartToPiece (B : CompactNormalizedBundle Γ.N A ι) (b : A)
    {K : ConnectedComponents Γ.N} (p : Piece ℂ K) (y : PlaneCoord) : Piece ℂ K :=
  if h : (B.S.chart b).symm y ∈ compSet K then ⟨(B.S.chart b).symm y, h⟩ else p

theorem chartToPiece_val {b : A} {K : ConnectedComponents Γ.N} {U : Set (Piece ℂ K)}
    (p : Piece ℂ K) {y : PlaneCoord} (hy : y ∈ chartDomain B b U) :
    (chartToPiece B b p y).val = (B.S.chart b).symm y := by
  rcases hy.2 with ⟨q, _, hq⟩
  change q.val = (B.S.chart b).symm y at hq
  have hmem : (B.S.chart b).symm y ∈ compSet K := by rw [← hq]; exact q.2
  simp [chartToPiece, hmem]

theorem chartToPiece_mem {b : A} {K : ConnectedComponents Γ.N} {U : Set (Piece ℂ K)}
    (p : Piece ℂ K) {y : PlaneCoord} (hy : y ∈ chartDomain B b U) :
    chartToPiece B b p y ∈ U := by
  rcases hy.2 with ⟨q, hqU, hq⟩
  change q.val = (B.S.chart b).symm y at hq
  have hmem : (B.S.chart b).symm y ∈ compSet K := by rw [← hq]; exact q.2
  have heq : chartToPiece B b p y = q := Subtype.ext (by simp [chartToPiece, hmem, hq])
  exact heq ▸ hqU

/-- Lifting `ContMDiffOn` into an open component `Piece ℂ K`. -/
theorem contMDiffOn_piece_of_val {𝕜 : Type*} [NontriviallyNormedField 𝕜]
    {E : Type*} [NormedAddCommGroup E] [NormedSpace 𝕜 E] [NormedSpace 𝕜 ℂ]
    {n : WithTop ℕ∞} {K : ConnectedComponents Γ.N} {f : E → Piece ℂ K} {s : Set E}
    (hf : ContMDiffOn 𝓘(𝕜, E) 𝓘(𝕜, ℂ) n (fun x => (f x).val) s) :
    ContMDiffOn 𝓘(𝕜, E) 𝓘(𝕜, ℂ) n f s := by
  intro x hx
  have h1 := hf x hx
  rw [contMDiffWithinAt_iff] at h1 ⊢
  refine ⟨Topology.IsInducing.subtypeVal.continuousWithinAt_iff.mpr h1.1, ?_⟩
  have heq : (extChartAt 𝓘(𝕜, ℂ) (f x) ∘ f ∘ (extChartAt 𝓘(𝕜, E) x).symm) =
      (extChartAt 𝓘(𝕜, ℂ) (f x).val ∘ (fun y => (f y).val) ∘ (extChartAt 𝓘(𝕜, E) x).symm) := by
    funext z; rfl
  rw [heq]
  exact h1.2

theorem chartToPiece_contMDiffOn_real (hHol : HolomorphicCharts Γ B) (b : A)
    {K : ConnectedComponents Γ.N} {U : Set (Piece ℂ K)} (p : Piece ℂ K) :
    ContMDiffOn 𝓘(ℝ, PlaneCoord) 𝓘(ℝ, ℂ) ∞ (chartToPiece B b p) (chartDomain B b U) := by
  have hval : ContMDiffOn 𝓘(ℝ, PlaneCoord) 𝓘(ℝ, ℂ) ∞
      (fun y => (chartToPiece B b p y).val) (chartDomain B b U) :=
    ((chart_symm_contMDiffOn_real hHol b).mono inter_subset_left).congr
      fun y hy => chartToPiece_val p hy
  exact contMDiffOn_piece_of_val hval

theorem chartToPiece_contMDiffOn_complex (hHol : HolomorphicCharts Γ B) (b : A)
    {K : ConnectedComponents Γ.N} {U : Set (Piece ℂ K)} (p : Piece ℂ K) :
    ContMDiffOn 𝓘(ℂ, ℂ) 𝓘(ℂ, ℂ) ω (fun w => chartToPiece B b p (planeToComplex.symm w))
      (planeToComplex '' chartDomain B b U) := by
  have hsub : planeToComplex '' chartDomain B b U ⊆ planeToComplex '' (B.S.chart b).target :=
    image_subset _ inter_subset_left
  have hval : ContMDiffOn 𝓘(ℂ, ℂ) 𝓘(ℂ, ℂ) ω
      (fun w => (chartToPiece B b p (planeToComplex.symm w)).val)
      (planeToComplex '' chartDomain B b U) := by
    refine ((chart_symm_contMDiffOn_complex hHol b).mono hsub).congr fun w hw => ?_
    rcases hw with ⟨y, hy, rfl⟩
    simpa using chartToPiece_val p hy
  exact contMDiffOn_piece_of_val hval

end Charts

/-! ### 3. Local `J`-linear frame -/

section LocalFrame

variable {Γ : NodalCurve} {A ι : Type} [Fintype A] [Fintype ι] [DecidableEq ι]
variable (B : CompactNormalizedBundle Γ.N A ι)

/-- The smooth local frame in chart `b` obtained from a `SplitFrames` witness `(a, U, e)` at `p`
by transporting `e` via `B.T.trans a b` (with the divisor powers removed). -/
def localFrame (b a : A) {K : ConnectedComponents Γ.N} (p : Piece ℂ K)
    {n : ℕ} (e : Piece ℂ K → ((Fin n → ℂ) ≃ₗ[ℝ] (ι → ℝ)))
    (y : PlaneCoord) (v : Fin n → ℂ) : ι → ℝ :=
  (B.T.trans a b ((B.S.chart b).symm y)).mulVec (e (chartToPiece B b p y) v)

/-- As an `ℝ`-linear equivalence at each `y ∈ chartDomain B b U`. -/
def localFrameEquiv (b a : A) {K : ConnectedComponents Γ.N} {U : Set (Piece ℂ K)}
    (p : Piece ℂ K) {n : ℕ} (e : Piece ℂ K → ((Fin n → ℂ) ≃ₗ[ℝ] (ι → ℝ)))
    (haU : ∀ q ∈ U, q.val ∈ (B.S.chart a).source)
    {y : PlaneCoord} (hy : y ∈ chartDomain B b U) :
    (Fin n → ℂ) ≃ₗ[ℝ] (ι → ℝ) :=
  let z := (B.S.chart b).symm y
  have hzb : z ∈ (B.S.chart b).source := (B.S.chart b).map_target hy.1
  have hza : z ∈ (B.S.chart a).source := by
    have hq := chartToPiece_mem p hy
    have hval := chartToPiece_val p hy
    simpa [z, hval] using haU _ hq
  (e (chartToPiece B b p y)).trans
    { toFun := (B.T.trans a b z).mulVec
      invFun := (B.T.trans b a z).mulVec
      map_add' := Matrix.mulVec_add _
      map_smul' := fun r v => by simp [Matrix.mulVec_smul]
      left_inv := fun v => by
        dsimp only
        rw [Matrix.mulVec_mulVec, B.T.trans_comp a b a z hza hzb hza, B.T.trans_self a z hza,
          Matrix.one_mulVec]
      right_inv := fun v => by
        dsimp only
        rw [Matrix.mulVec_mulVec, B.T.trans_comp b a b z hzb hza hzb, B.T.trans_self b z hzb,
          Matrix.one_mulVec] }

@[simp] theorem localFrameEquiv_apply (b a : A) {K : ConnectedComponents Γ.N}
    {U : Set (Piece ℂ K)} (p : Piece ℂ K) {n : ℕ}
    (e : Piece ℂ K → ((Fin n → ℂ) ≃ₗ[ℝ] (ι → ℝ)))
    (haU : ∀ q ∈ U, q.val ∈ (B.S.chart a).source)
    {y : PlaneCoord} (hy : y ∈ chartDomain B b U) (v : Fin n → ℂ) :
    localFrameEquiv B b a p e haU hy v = localFrame B b a p e y v := rfl

theorem localFrame_J_linear (b a : A) {K : ConnectedComponents Γ.N} {U : Set (Piece ℂ K)}
    (p : Piece ℂ K) {n : ℕ} (e : Piece ℂ K → ((Fin n → ℂ) ≃ₗ[ℝ] (ι → ℝ)))
    (haU : ∀ q ∈ U, q.val ∈ (B.S.chart a).source)
    (heJ : ∀ q ∈ U, ∀ v, e q (Complex.I • v) = (B.J.J a (B.S.chart a q.val)).mulVec (e q v))
    {y : PlaneCoord} (hy : y ∈ chartDomain B b U) (v : Fin n → ℂ) :
    localFrame B b a p e y (Complex.I • v) = (B.J.J b y).mulVec (localFrame B b a p e y v) := by
  have hq : chartToPiece B b p y ∈ U := chartToPiece_mem p hy
  have hval : (chartToPiece B b p y).val = (B.S.chart b).symm y := chartToPiece_val p hy
  have hza : (B.S.chart b).symm y ∈ (B.S.chart a).source := hval ▸ haU _ hq
  have hzb : (B.S.chart b).symm y ∈ (B.S.chart b).source := (B.S.chart b).map_target hy.1
  set xa := B.S.chart a ((B.S.chart b).symm y)
  have hxa_ov : xa ∈ B.S.overlap a b := by
    refine ⟨(B.S.chart a).map_source hza, ?_⟩
    simpa [xa, (B.S.chart a).left_inv hza] using hzb
  have hchg : B.S.change a b xa = y := by
    simp [ChartSystem.change, xa, (B.S.chart a).left_inv hza, (B.S.chart b).right_inv hy.1]
  have hcomm := B.J.commute a b xa hxa_ov
  rw [hchg, (B.S.chart a).left_inv hza] at hcomm
  unfold localFrame
  rw [heJ _ hq v, hval, Matrix.mulVec_mulVec, hcomm, ← Matrix.mulVec_mulVec]

theorem localFrame_contDiffOn (hHol : HolomorphicCharts Γ B) (b a : A)
    {K : ConnectedComponents Γ.N} {U : Set (Piece ℂ K)} (p : Piece ℂ K)
    {n : ℕ} (e : Piece ℂ K → ((Fin n → ℂ) ≃ₗ[ℝ] (ι → ℝ)))
    (haU : ∀ q ∈ U, q.val ∈ (B.S.chart a).source)
    (heS : ∀ v, ContMDiffOn 𝓘(ℝ, ℂ) 𝓘(ℝ, ι → ℝ) ∞ (fun q => e q v) U)
    (v : Fin n → ℂ) (m : ℕ) :
    ContDiffOn ℝ m (fun y => localFrame B b a p e y v) (chartDomain B b U) := by
  have he_comp : ContDiffOn ℝ m (fun y => e (chartToPiece B b p y) v) (chartDomain B b U) := by
    have h1 : ContMDiffOn 𝓘(ℝ, PlaneCoord) 𝓘(ℝ, ι → ℝ) ∞
        (fun y => e (chartToPiece B b p y) v) (chartDomain B b U) :=
      (heS v).comp (chartToPiece_contMDiffOn_real hHol b p) fun y hy => chartToPiece_mem p hy
    exact (contMDiffOn_iff_contDiffOn.mp h1).of_le (by exact_mod_cast le_top)
  have hT_comp : ContDiffOn ℝ m
      (fun y i j => B.T.trans a b ((B.S.chart b).symm y) i j) (chartDomain B b U) := by
    have hmaps : MapsTo (B.S.change b a) (chartDomain B b U) (B.S.overlap a b) := by
      intro y hy
      have hq := chartToPiece_mem p hy
      have hval := chartToPiece_val p hy
      have hza : (B.S.chart b).symm y ∈ (B.S.chart a).source := hval ▸ haU _ hq
      have hzb : (B.S.chart b).symm y ∈ (B.S.chart b).source := (B.S.chart b).map_target hy.1
      refine ⟨(B.S.chart a).map_source hza, ?_⟩
      simpa [ChartSystem.change, (B.S.chart a).left_inv hza] using hzb
    have hsub : chartDomain B b U ⊆ B.S.overlap b a := by
      intro y hy
      have hq := chartToPiece_mem p hy
      have hval := chartToPiece_val p hy
      have hza : (B.S.chart b).symm y ∈ (B.S.chart a).source := hval ▸ haU _ hq
      exact ⟨hy.1, hza⟩
    have hφ : ContDiffOn ℝ m (B.S.change b a) (chartDomain B b U) :=
      (B.smoothAtlas m b a).mono hsub
    refine ((B.smoothT m a b).comp hφ hmaps).congr fun y hy => ?_
    have hza : (B.S.chart b).symm y ∈ (B.S.chart a).source :=
      (chartToPiece_val p hy) ▸ haU _ (chartToPiece_mem p hy)
    funext i j
    simp [ChartSystem.change, (B.S.chart a).left_inv hza]
  refine contDiffOn_pi.mpr fun i => ?_
  have hsum : (fun y => localFrame B b a p e y v i) =
      fun y => ∑ j, B.T.trans a b ((B.S.chart b).symm y) i j * e (chartToPiece B b p y) v j := rfl
  rw [hsum]
  exact ContDiffOn.sum fun j _ =>
    ((contDiffOn_pi.mp (contDiffOn_pi.mp hT_comp i) j)).mul ((contDiffOn_pi.mp he_comp) j)

end LocalFrame

end ImplicitAtlas.Impl.Full.GW.NormalizationIndexParts.OperatorExistence
end
