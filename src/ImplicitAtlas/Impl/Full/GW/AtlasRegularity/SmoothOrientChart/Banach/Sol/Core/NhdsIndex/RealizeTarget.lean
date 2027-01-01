import ImplicitAtlas.Impl.Full.GW.AtlasRegularity.SmoothOrientChart.Banach.Sol.Core.NhdsIndex.RealizeSource

/-!
Realization of `M.Y` as a `SobolevRealization B.S B.F (k - 1) 2 M.Y` when `IsStandingOrder k`.
-/

noncomputable section

open MeasureTheory Set Filter Topology
open scoped ENNReal Manifold ContDiff BigOperators
open ImplicitAtlas.Full ImplicitAtlas.Full.EL ImplicitAtlas.Full.GW ImplicitAtlas.Full.GW.Vertical
open ImplicitAtlas.Full.EL.Impl.SobolevChartCalculus
open ImplicitAtlas.Full.EL.Impl.SobolevSectionsBanach.Algebra
open ImplicitAtlas.Impl.Full.GW.AtlasRegularity.Change.Down.ClosedRange
open ImplicitAtlas.Impl.Full.XP.TerminalAnalysis.RecoveredFredholm.SectionPoint

namespace ImplicitAtlas.Impl.Full.GW.AtlasRegularity.SmoothOrientChart.Banach.Sol.Core.NhdsIndex

set_option maxHeartbeats 1200000

section RealizeTarget

variable {g n : ℕ} {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
  {X : Type} [TopologicalSpace X] [ChartedSpace V X] [IsManifold 𝓘(ℝ, V) ∞ X]
  {W : ClosedSymplectic V X}
  {atlas : ThickeningAtlas} {J : TameJ W} {β : H₂ X}
  {ι : Type} [Fintype ι] {α : ι → ThickeningDatum g n atlas J}
  {a : ThickenedMap J β α}

/-- First coordinate vector `∂₀((B.S.chart b).symm)(y)` in `T_z N`. -/
def chartD0 {A : Type} [Fintype A]
    (B : CompactNormalizedBundle a.domain.curve.N A (Fin (Module.finrank ℝ V)))
    (b : A) (y : PlaneCoord) : TangentSpace 𝓘(ℝ, ℂ) ((B.S.chart b).symm y) :=
  mfderiv 𝓘(ℝ, PlaneCoord) 𝓘(ℝ, ℂ) (B.S.chart b).symm y (planeDir 0)

/-- Second coordinate vector `∂₁((B.S.chart b).symm)(y)` in `T_z N`. -/
def chartD1 {A : Type} [Fintype A]
    (B : CompactNormalizedBundle a.domain.curve.N A (Fin (Module.finrank ℝ V)))
    (b : A) (y : PlaneCoord) : TangentSpace 𝓘(ℝ, ℂ) ((B.S.chart b).symm y) :=
  mfderiv 𝓘(ℝ, PlaneCoord) 𝓘(ℝ, ℂ) (B.S.chart b).symm y (planeDir 1)

theorem plane_symm_dir0 : plane.symm (planeDir 0) = (1 : ℂ) := by
  change Complex.orthonormalBasisOneI.repr.symm (planeDir 0) = 1
  rw [Complex.orthonormalBasisOneI_repr_symm_apply]
  simp [planeDir]

theorem plane_symm_dir1 : plane.symm (planeDir 1) = Complex.I := by
  change Complex.orthonormalBasisOneI.repr.symm (planeDir 1) = Complex.I
  rw [Complex.orthonormalBasisOneI_repr_symm_apply]
  simp [planeDir]

/-- Because `B.S.chart b` is holomorphic (`plane ∘ chartAt ℂ (basePt b)`), `chartD1 = j (chartD0)`. -/
theorem chartD1_eq_j_chartD0 {A : Type} [Fintype A]
    (B : CompactNormalizedBundle a.domain.curve.N A (Fin (Module.finrank ℝ V)))
    (basePt : A → a.domain.curve.N)
    (hchart_holo : ∀ b : A,
      (∀ z ∈ (B.S.chart b).source, z ∈ (chartAt ℂ (basePt b)).source ∧
        B.S.chart b z = plane (chartAt ℂ (basePt b) z)) ∧
      (∀ y ∈ (B.S.chart b).target, plane.symm y ∈ (chartAt ℂ (basePt b)).target ∧
        (B.S.chart b).symm y = (chartAt ℂ (basePt b)).symm (plane.symm y)))
    (b : A) {y : PlaneCoord} (hy : y ∈ (B.S.chart b).target) :
    chartD1 B b y = a.domain.curve.surface.j ((B.S.chart b).symm y) (chartD0 B b y) := by
  letI : IsManifold 𝓘(ℂ, ℂ) ω a.domain.curve.N := a.domain.curve.surface.analytic
  letI : IsManifold 𝓘(ℝ, ℂ) ∞ a.domain.curve.N := a.domain.curve.surface.smooth
  have hw_tgt : plane.symm y ∈ (chartAt ℂ (basePt b)).target := ((hchart_holo b).2 y hy).1
  have hev : (B.S.chart b).symm =ᶠ[𝓝 y] fun x => (chartAt ℂ (basePt b)).symm (plane.symm x) :=
    Filter.eventually_of_mem ((B.S.isOpen_target b).mem_nhds hy) fun x hx =>
      ((hchart_holo b).2 x hx).2
  have hmd_C : MDifferentiableAt 𝓘(ℂ, ℂ) 𝓘(ℂ, ℂ) (chartAt ℂ (basePt b)).symm (plane.symm y) :=
    ((contMDiffOn_chart_symm (I := 𝓘(ℂ, ℂ)) (x := basePt b) (n := ω)).mdifferentiableOn
      (by simp)).mdifferentiableAt ((chartAt ℂ (basePt b)).open_target.mem_nhds hw_tgt)
  have hmd_R : MDifferentiableAt 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) (chartAt ℂ (basePt b)).symm (plane.symm y) :=
    ((contMDiffOn_chart_symm (I := 𝓘(ℝ, ℂ)) (x := basePt b) (n := ∞)).mdifferentiableOn
      (by simp)).mdifferentiableAt ((chartAt ℂ (basePt b)).open_target.mem_nhds hw_tgt)
  have hC_eq : mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) (chartAt ℂ (basePt b)).symm (plane.symm y) =
      (mfderiv 𝓘(ℂ, ℂ) 𝓘(ℂ, ℂ) (chartAt ℂ (basePt b)).symm (plane.symm y)).restrictScalars ℝ := by
    have hfdC := hmd_C.hasMFDerivAt
    have hmfR : HasMFDerivAt 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) (chartAt ℂ (basePt b)).symm (plane.symm y)
        ((mfderiv 𝓘(ℂ, ℂ) 𝓘(ℂ, ℂ) (chartAt ℂ (basePt b)).symm (plane.symm y)).restrictScalars ℝ) :=
      ⟨hmd_R.continuousAt, hfdC.2.restrictScalars ℝ⟩
    exact hmfR.mfderiv
  have hplane_md : MDifferentiableAt 𝓘(ℝ, PlaneCoord) 𝓘(ℝ, ℂ) plane.symm y :=
    plane.symm.toContinuousLinearMap.differentiableAt.mdifferentiableAt
  have hplane_mfd : mfderiv 𝓘(ℝ, PlaneCoord) 𝓘(ℝ, ℂ) plane.symm y = plane.symm.toContinuousLinearMap := by
    rw [mfderiv_eq_fderiv]; exact plane.symm.toContinuousLinearMap.fderiv
  have hcomp : mfderiv 𝓘(ℝ, PlaneCoord) 𝓘(ℝ, ℂ) (B.S.chart b).symm y =
      (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) (chartAt ℂ (basePt b)).symm (plane.symm y)).comp
        plane.symm.toContinuousLinearMap := by
    rw [hev.mfderiv_eq]
    have hc := mfderiv_comp (I := 𝓘(ℝ, PlaneCoord)) (I' := 𝓘(ℝ, ℂ)) (I'' := 𝓘(ℝ, ℂ)) y hmd_R hplane_md
    rw [hplane_mfd] at hc
    exact hc
  change mfderiv 𝓘(ℝ, PlaneCoord) 𝓘(ℝ, ℂ) (B.S.chart b).symm y (planeDir 1) =
    a.domain.curve.surface.j ((B.S.chart b).symm y)
      (mfderiv 𝓘(ℝ, PlaneCoord) 𝓘(ℝ, ℂ) (B.S.chart b).symm y (planeDir 0))
  rw [hcomp]
  change mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) (chartAt ℂ (basePt b)).symm (plane.symm y) (plane.symm (planeDir 1)) =
    a.domain.curve.surface.j ((B.S.chart b).symm y)
      (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) (chartAt ℂ (basePt b)).symm (plane.symm y) (plane.symm (planeDir 0)))
  rw [plane_symm_dir0, plane_symm_dir1, hC_eq, AN.NormalizingSurface.j_apply]
  have h1 : (Complex.I : ℂ) = Complex.I • (1 : ℂ) := by simp
  conv_lhs => rw [h1]
  exact (mfderiv 𝓘(ℂ, ℂ) 𝓘(ℂ, ℂ) (chartAt ℂ (basePt b)).symm (plane.symm y)).map_smul Complex.I (1 : ℂ)

/-- Expanding `mfderiv (B.S.chart b).symm y w` along `planeDir 0` and `planeDir 1`. -/
theorem mfderiv_symm_expand {A : Type} [Fintype A]
    (B : CompactNormalizedBundle a.domain.curve.N A (Fin (Module.finrank ℝ V)))
    (basePt : A → a.domain.curve.N)
    (hchart_holo : ∀ b : A,
      (∀ z ∈ (B.S.chart b).source, z ∈ (chartAt ℂ (basePt b)).source ∧
        B.S.chart b z = plane (chartAt ℂ (basePt b) z)) ∧
      (∀ y ∈ (B.S.chart b).target, plane.symm y ∈ (chartAt ℂ (basePt b)).target ∧
        (B.S.chart b).symm y = (chartAt ℂ (basePt b)).symm (plane.symm y)))
    (b : A) {y : PlaneCoord} (hy : y ∈ (B.S.chart b).target) (w : PlaneCoord) :
    mfderiv 𝓘(ℝ, PlaneCoord) 𝓘(ℝ, ℂ) (B.S.chart b).symm y w =
      w 0 • chartD0 B b y +
        w 1 • a.domain.curve.surface.j ((B.S.chart b).symm y) (chartD0 B b y) := by
  have hw : w = w 0 • planeDir 0 + w 1 • planeDir 1 := by
    ext i; fin_cases i <;> simp [planeDir]
  conv_lhs => rw [hw]
  rw [map_add, _root_.map_smul, _root_.map_smul]
  exact congrArg (fun t => w 0 • chartD0 B b y + w 1 • t) (chartD1_eq_j_chartD0 B basePt hchart_holo b hy)

/-- `mfderiv (B.S.chart b) z` and `mfderiv (B.S.chart b).symm (B.S.chart b z)` are inverses. -/
theorem mfderiv_chart_inv {A : Type} [Fintype A]
    (B : CompactNormalizedBundle a.domain.curve.N A (Fin (Module.finrank ℝ V)))
    (hchart : ∀ b : A, IsOpen (B.S.chart b).source ∧
      ContMDiffOn 𝓘(ℝ, ℂ) 𝓘(ℝ, PlaneCoord) ∞ (B.S.chart b) (B.S.chart b).source ∧
      ContMDiffOn 𝓘(ℝ, PlaneCoord) 𝓘(ℝ, ℂ) ∞ (B.S.chart b).symm (B.S.chart b).target)
    (b : A) {z : a.domain.curve.N} (hz : z ∈ (B.S.chart b).source) :
    (mfderiv 𝓘(ℝ, PlaneCoord) 𝓘(ℝ, ℂ) (B.S.chart b).symm (B.S.chart b z)).comp
      (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, PlaneCoord) (B.S.chart b) z) = ContinuousLinearMap.id ℝ ℂ ∧
    (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, PlaneCoord) (B.S.chart b) z).comp
      (mfderiv 𝓘(ℝ, PlaneCoord) 𝓘(ℝ, ℂ) (B.S.chart b).symm (B.S.chart b z)) =
      ContinuousLinearMap.id ℝ PlaneCoord := by
  letI : IsManifold 𝓘(ℝ, ℂ) ∞ a.domain.curve.N := a.domain.curve.surface.smooth
  have hmd1 : MDifferentiableAt 𝓘(ℝ, ℂ) 𝓘(ℝ, PlaneCoord) (B.S.chart b) z :=
    ((hchart b).2.1.mdifferentiableOn (by simp)).mdifferentiableAt ((hchart b).1.mem_nhds hz)
  have hy : B.S.chart b z ∈ (B.S.chart b).target := (B.S.chart b).map_source hz
  have hmd2 : MDifferentiableAt 𝓘(ℝ, PlaneCoord) 𝓘(ℝ, ℂ) (B.S.chart b).symm (B.S.chart b z) :=
    ((hchart b).2.2.mdifferentiableOn (by simp)).mdifferentiableAt ((B.S.isOpen_target b).mem_nhds hy)
  constructor
  · have hc := mfderiv_comp (I := 𝓘(ℝ, ℂ)) (I' := 𝓘(ℝ, PlaneCoord)) (I'' := 𝓘(ℝ, ℂ)) z hmd2 hmd1
    have hev : ((B.S.chart b).symm ∘ B.S.chart b) =ᶠ[𝓝 z] id :=
      Filter.eventually_of_mem ((hchart b).1.mem_nhds hz) fun z' hz' => (B.S.chart b).left_inv hz'
    rw [← hc]
    exact hev.mfderiv_eq.trans (mfderiv_id (I := 𝓘(ℝ, ℂ)))
  · have hmd1' : MDifferentiableAt 𝓘(ℝ, ℂ) 𝓘(ℝ, PlaneCoord) (B.S.chart b) ((B.S.chart b).symm (B.S.chart b z)) := by
      rwa [(B.S.chart b).left_inv hz]
    have hc := mfderiv_comp (I := 𝓘(ℝ, PlaneCoord)) (I' := 𝓘(ℝ, ℂ)) (I'' := 𝓘(ℝ, PlaneCoord))
      (B.S.chart b z) hmd1' hmd2
    have hev : ((B.S.chart b) ∘ (B.S.chart b).symm) =ᶠ[𝓝 (B.S.chart b z)] id :=
      Filter.eventually_of_mem ((B.S.isOpen_target b).mem_nhds hy) fun y' hy' => (B.S.chart b).right_inv hy'
    rw [(B.S.chart b).left_inv hz] at hc
    rw [← hc]
    exact hev.mfderiv_eq.trans (mfderiv_id (I := 𝓘(ℝ, PlaneCoord)))

/-- Local section family on `B.S` induced by `w : M.Y`. -/
def targetSec {k : ℕ} (M : Model a k 2) {A : Type} [Fintype A]
    (B : CompactNormalizedBundle a.domain.curve.N A (Fin (Module.finrank ℝ V)))
    (e : ∀ (_ : A) (z : a.domain.curve.N),
      (Fin (Module.finrank ℝ V) → ℝ) ≃L[ℝ] TangentSpace 𝓘(ℝ, V) (a.u (a.domain.curve.ν z))) :
    M.Y →ₗ[ℝ] SectionFamily A (Fin (Module.finrank ℝ V)) where
  toFun w b y := (e b ((B.S.chart b).symm y)).symm
    (M.η w ((B.S.chart b).symm y) (chartD0 B b y))
  map_add' w₁ w₂ := by ext b y i; simp
  map_smul' r w := by ext b y i; simp

/-- Compatibility of `targetSec` with the `(0,1)`-form cocycle `B.F`. -/
theorem targetSec_compatible {k : ℕ} (M : Model a k 2) {A : Type} [Fintype A]
    (B : CompactNormalizedBundle a.domain.curve.N A (Fin (Module.finrank ℝ V)))
    (e : ∀ (_ : A) (z : a.domain.curve.N),
      (Fin (Module.finrank ℝ V) → ℝ) ≃L[ℝ] TangentSpace 𝓘(ℝ, V) (a.u (a.domain.curve.ν z)))
    (basePt : A → a.domain.curve.N)
    (hchart : ∀ b : A, IsOpen (B.S.chart b).source ∧
      ContMDiffOn 𝓘(ℝ, ℂ) 𝓘(ℝ, PlaneCoord) ∞ (B.S.chart b) (B.S.chart b).source ∧
      ContMDiffOn 𝓘(ℝ, PlaneCoord) 𝓘(ℝ, ℂ) ∞ (B.S.chart b).symm (B.S.chart b).target)
    (hchart_holo : ∀ b : A,
      (∀ z ∈ (B.S.chart b).source, z ∈ (chartAt ℂ (basePt b)).source ∧
        B.S.chart b z = plane (chartAt ℂ (basePt b) z)) ∧
      (∀ y ∈ (B.S.chart b).target, plane.symm y ∈ (chartAt ℂ (basePt b)).target ∧
        (B.S.chart b).symm y = (chartAt ℂ (basePt b)).symm (plane.symm y)))
    (htrans : ∀ b₁ b₂ z, z ∈ (B.S.chart b₁).source → z ∈ (B.S.chart b₂).source →
      ∀ v, e b₂ z (Matrix.mulVec (B.T.trans b₁ b₂ z) v) = e b₁ z v)
    (hJ : ∀ b z, z ∈ (B.S.chart b).source → ∀ v,
      e b z (Matrix.mulVec (B.J.J b (B.S.chart b z)) v) = J.ac.endo (a.u (a.domain.curve.ν z)) (e b z v))
    (w : M.Y) :
    IsCompatibleFamily B.S B.F (targetSec M B e w) := by
  letI : IsManifold 𝓘(ℝ, ℂ) ∞ a.domain.curve.N := a.domain.curve.surface.smooth
  intro b₁ b₂
  filter_upwards [ae_restrict_mem (B.hasOpenOverlaps b₁ b₂).measurableSet] with y hy
  have hz₁ : (B.S.chart b₁).symm y ∈ (B.S.chart b₁).source := (B.S.chart b₁).map_target hy.1
  have hz₂ : (B.S.chart b₁).symm y ∈ (B.S.chart b₂).source := hy.2
  set z := (B.S.chart b₁).symm y
  set Φ := (B.S.chart b₁).symm ≫ B.S.chart b₂
  have hΦy : Φ y = B.S.chart b₂ z := rfl
  have hΦy_tgt : Φ y ∈ (B.S.chart b₂).target := (B.S.chart b₂).map_source hz₂
  have hinv : (B.S.chart b₂).symm (Φ y) = z := (B.S.chart b₂).left_inv hz₂
  -- Chain rule: `chartD0 B b₁ y = mfderiv (B.S.chart b₂).symm (Φ y) (fderiv ℝ Φ y (planeDir 0))`
  have hmd_b₁ : MDifferentiableAt 𝓘(ℝ, PlaneCoord) 𝓘(ℝ, ℂ) (B.S.chart b₁).symm y :=
    ((hchart b₁).2.2.mdifferentiableOn (by simp)).mdifferentiableAt ((B.S.isOpen_target b₁).mem_nhds hy.1)
  have hmd_b₂ : MDifferentiableAt 𝓘(ℝ, ℂ) 𝓘(ℝ, PlaneCoord) (B.S.chart b₂) z :=
    ((hchart b₂).2.1.mdifferentiableOn (by simp)).mdifferentiableAt ((hchart b₂).1.mem_nhds hz₂)
  have hmd_b₂_inv : MDifferentiableAt 𝓘(ℝ, PlaneCoord) 𝓘(ℝ, ℂ) (B.S.chart b₂).symm (Φ y) :=
    ((hchart b₂).2.2.mdifferentiableOn (by simp)).mdifferentiableAt ((B.S.isOpen_target b₂).mem_nhds hΦy_tgt)
  have hΦ_md : MDifferentiableAt 𝓘(ℝ, PlaneCoord) 𝓘(ℝ, PlaneCoord) Φ y := hmd_b₂.comp y hmd_b₁
  have hchain : chartD0 B b₁ y =
      mfderiv 𝓘(ℝ, PlaneCoord) 𝓘(ℝ, ℂ) (B.S.chart b₂).symm (Φ y) (fderiv ℝ Φ y (planeDir 0)) := by
    have hev : (B.S.chart b₁).symm =ᶠ[𝓝 y] fun x => (B.S.chart b₂).symm (Φ x) :=
      Filter.eventually_of_mem ((B.hasOpenOverlaps b₁ b₂).mem_nhds hy) fun x hx =>
        ((B.S.chart b₂).left_inv hx.2).symm
    have h1 := hev.mfderiv_eq (I := 𝓘(ℝ, PlaneCoord)) (I' := 𝓘(ℝ, ℂ))
    have hc := mfderiv_comp (I := 𝓘(ℝ, PlaneCoord)) (I' := 𝓘(ℝ, PlaneCoord)) (I'' := 𝓘(ℝ, ℂ))
      y hmd_b₂_inv hΦ_md
    change mfderiv 𝓘(ℝ, PlaneCoord) 𝓘(ℝ, ℂ) (B.S.chart b₁).symm y (planeDir 0) = _
    rw [h1]
    change mfderiv 𝓘(ℝ, PlaneCoord) 𝓘(ℝ, ℂ) ((B.S.chart b₂).symm ∘ Φ) y (planeDir 0) = _
    rw [hc]
    dsimp only [ContinuousLinearMap.comp_apply]
    rw [mfderiv_eq_fderiv]
    rfl
  set αr : ℝ := (fderiv ℝ Φ y (planeDir 0)) 0
  set βr : ℝ := (fderiv ℝ Φ y (planeDir 0)) 1
  let d0_b₂ : TangentSpace 𝓘(ℝ, ℂ) z := chartD0 B b₂ (Φ y)
  have hd0_exp : (chartD0 B b₁ y : TangentSpace 𝓘(ℝ, ℂ) z) =
      αr • d0_b₂ + βr • a.domain.curve.surface.j z d0_b₂ := by
    have h1 := mfderiv_symm_expand B basePt hchart_holo b₂ hΦy_tgt (fderiv ℝ Φ y (planeDir 0))
    rw [← hchain] at h1
    rw [hinv] at h1
    exact h1
  -- Apply `M.η w z` (which is `ℝ`-linear and `(J, j)`-antilinear by `Form a (M.η w)`)
  have hform := ((M.target (M.η w)).1 ⟨w, rfl⟩).1 z
  obtain ⟨⟨L, hL⟩, hanti⟩ := hform
  have hη_eq : M.η w z (chartD0 B b₁ y) =
      αr • M.η w z (chartD0 B b₂ (Φ y)) -
        βr • J.ac.endo (a.u (a.domain.curve.ν z)) (M.η w z (chartD0 B b₂ (Φ y))) := by
    rw [hd0_exp]
    have hlin : ∀ u₁ u₂, M.η w z (αr • u₁ + βr • u₂) = αr • M.η w z u₁ + βr • M.η w z u₂ := by
      intro u₁ u₂; rw [hL]; simp [map_add, _root_.map_smul]
    rw [hlin, hanti, smul_neg, sub_eq_add_neg]
  -- Move to `b₂` frame via `(e b₂ z).symm`
  have hvec : (αr • (1 : Matrix (Fin (Module.finrank ℝ V)) (Fin (Module.finrank ℝ V)) ℝ) -
        βr • B.J.J b₂ (Φ y)).mulVec (targetSec M B e w b₂ (Φ y)) =
      (B.T.trans b₁ b₂ z).mulVec (targetSec M B e w b₁ y) := by
    apply (e b₂ z).injective
    have hLHS_t : (e b₂ z) ((αr • (1 : Matrix _ _ ℝ) - βr • B.J.J b₂ (Φ y)).mulVec
        (targetSec M B e w b₂ (Φ y))) =
        αr • M.η w z (chartD0 B b₂ (Φ y)) -
          βr • J.ac.endo (a.u (a.domain.curve.ν z)) (M.η w z (chartD0 B b₂ (Φ y))) := by
      rw [Matrix.sub_mulVec, Matrix.smul_mulVec_assoc, Matrix.smul_mulVec_assoc, Matrix.one_mulVec,
        map_sub, _root_.map_smul, _root_.map_smul, hΦy, hJ b₂ z hz₂]
      have hsec2 : (e b₂ z) (targetSec M B e w b₂ (B.S.chart b₂ z)) =
          M.η w z (chartD0 B b₂ (B.S.chart b₂ z)) := by
        show (e b₂ z) ((e b₂ ((B.S.chart b₂).symm (B.S.chart b₂ z))).symm
          (M.η w ((B.S.chart b₂).symm (B.S.chart b₂ z)) (chartD0 B b₂ (B.S.chart b₂ z)))) = _
        have hinv' : (B.S.chart b₂).symm (B.S.chart b₂ z) = z := (B.S.chart b₂).left_inv hz₂
        generalize hw' : chartD0 B b₂ (B.S.chart b₂ z) = v0
        rw [hinv'] at hw' ⊢
        exact (e b₂ z).apply_symm_apply _
      rw [hsec2]
    rw [hLHS_t, ← hη_eq, htrans b₁ b₂ z hz₁ hz₂]
    exact ((e b₁ z).apply_symm_apply _).symm
  -- Use `B.zeroOne` and invert `αr • 1 - βr • J` via `αr • 1 + βr • J`
  have hzo := B.zeroOne b₁ b₂ y hy
  have hsq : B.J.J b₂ (Φ y) * B.J.J b₂ (Φ y) = -(1 : Matrix _ _ ℝ) := B.J.sq b₂ (Φ y) hΦy_tgt
  have hmul : (αr • (1 : Matrix _ _ ℝ) + βr • B.J.J b₂ (Φ y)) *
      (αr • (1 : Matrix _ _ ℝ) - βr • B.J.J b₂ (Φ y)) = (αr ^ 2 + βr ^ 2) • 1 := by
    simp only [mul_sub, add_mul, smul_mul_assoc, mul_smul_comm, one_mul, mul_one, hsq]
    ext i j
    simp only [Matrix.sub_apply, Matrix.add_apply, Matrix.smul_apply, Matrix.neg_apply, smul_eq_mul]
    ring
  have hnz : αr ^ 2 + βr ^ 2 ≠ 0 := by
    have hdir_ne : fderiv ℝ Φ y (planeDir 0) ≠ 0 := by
      intro h0
      have h1 := hchain
      rw [h0, map_zero] at h1
      have hinv_b₁ := (mfderiv_chart_inv B hchart b₁ hz₁).2
      rw [(B.S.chart b₁).right_inv hy.1] at hinv_b₁
      have h2 : planeDir 0 = (0 : PlaneCoord) := by
        have := congrArg (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, PlaneCoord) (B.S.chart b₁) z) h1
        rw [map_zero] at this
        have h3 := DFunLike.congr_fun hinv_b₁ (planeDir 0)
        simpa [chartD0, ContinuousLinearMap.comp_apply] using h3.symm.trans this
      have h4 := congrFun h2 0
      simp [planeDir] at h4
    intro hsum0
    have hα0 : αr = 0 := by nlinarith [sq_nonneg αr, sq_nonneg βr]
    have hβ0 : βr = 0 := by nlinarith [sq_nonneg αr, sq_nonneg βr]
    apply hdir_ne
    ext i; fin_cases i
    · exact hα0
    · exact hβ0
  have hmul_eq : ((αr ^ 2 + βr ^ 2) • (1 : Matrix (Fin (Module.finrank ℝ V)) (Fin (Module.finrank ℝ V)) ℝ)).mulVec
        (targetSec M B e w b₂ (Φ y)) =
      ((αr ^ 2 + βr ^ 2) • (1 : Matrix (Fin (Module.finrank ℝ V)) (Fin (Module.finrank ℝ V)) ℝ)).mulVec
        ((B.F.trans b₁ b₂ z).mulVec (targetSec M B e w b₁ y)) := by
    rw [← hmul, ← Matrix.mulVec_mulVec, hvec]
    change (αr • (1 : Matrix (Fin (Module.finrank ℝ V)) (Fin (Module.finrank ℝ V)) ℝ) +
      βr • B.J.J b₂ (Φ y)).mulVec
      ((B.T.trans b₁ b₂ ((B.S.chart b₁).symm y)).mulVec (targetSec M B e w b₁ y)) = _
    rw [← hzo, ← Matrix.mulVec_mulVec]
    change (αr • (1 : Matrix (Fin (Module.finrank ℝ V)) (Fin (Module.finrank ℝ V)) ℝ) +
      βr • B.J.J b₂ (Φ y)).mulVec
      ((αr • (1 : Matrix (Fin (Module.finrank ℝ V)) (Fin (Module.finrank ℝ V)) ℝ) -
        βr • B.J.J b₂ (Φ y)).mulVec
        ((B.F.trans b₁ b₂ z).mulVec (targetSec M B e w b₁ y))) = _
    rw [Matrix.mulVec_mulVec, hmul]
  simp only [Matrix.smul_mulVec_assoc, Matrix.one_mulVec] at hmul_eq
  exact smul_right_injective (Fin (Module.finrank ℝ V) → ℝ) hnz hmul_eq

/-- Bound `sobolevNorm B.S (k - 1) 2 (targetSec M B e w) ≤ C * ‖w‖` and membership in `W^{k-1,2}`. -/
theorem target_to_bundle_bound {k : ℕ} (M : Model a k 2) {A : Type} [Fintype A]
    (B : CompactNormalizedBundle a.domain.curve.N A (Fin (Module.finrank ℝ V)))
    (e : ∀ (_ : A) (z : a.domain.curve.N),
      (Fin (Module.finrank ℝ V) → ℝ) ≃L[ℝ] TangentSpace 𝓘(ℝ, V) (a.u (a.domain.curve.ν z)))
    (center : A → X)
    (hchart : ∀ b : A, IsOpen (B.S.chart b).source ∧
      ContMDiffOn 𝓘(ℝ, ℂ) 𝓘(ℝ, PlaneCoord) ∞ (B.S.chart b) (B.S.chart b).source ∧
      ContMDiffOn 𝓘(ℝ, PlaneCoord) 𝓘(ℝ, ℂ) ∞ (B.S.chart b).symm (B.S.chart b).target)
    (hframe : ∀ b z, z ∈ (B.S.chart b).source →
      a.u (a.domain.curve.ν z) ∈ (chartAt V (center b)).source ∧
      ∀ v, e b z v = cc (V := V) (center b) (a.u (a.domain.curve.ν z))
        (a.u (a.domain.curve.ν z)) ((fr V).symm v)) :
    ∃ C : ℝ, 0 < C ∧ ∀ w : M.Y,
      (∀ b, IsChartSobolevVec (B.S.core b) (k - 1) 2 (targetSec M B e w b)) ∧
      sobolevNorm B.S (k - 1) 2 (targetSec M B e w) ≤ C * ‖w‖ := by
  classical
  letI : IsManifold 𝓘(ℝ, ℂ) ∞ a.domain.curve.N := a.domain.curve.surface.smooth
  let H := M.H
  have hdim : H.dim = Module.finrank ℝ V := by
    have h1 : Module.finrank ℝ V = Module.finrank ℝ (Fin H.dim → ℝ) :=
      H.frame.toLinearEquiv.finrank_eq
    simpa [Module.finrank_pi] using h1.symm
  let F_H : V ≃L[ℝ] (Fin (Module.finrank ℝ V) → ℝ) :=
    H.frame.trans (LinearEquiv.piCongrLeft' ℝ (fun _ => ℝ) (finCongr hdim)).toContinuousLinearEquiv
  let uν : a.domain.curve.N → X := a.u ∘ a.domain.curve.ν
  have huν : ContMDiff 𝓘(ℝ, ℂ) 𝓘(ℝ, V) ∞ uν := a.smooth
  let ι' := Fin 2 × Fin (Module.finrank ℝ V)
  have hchart_b : ∀ b : A, ∃ C_b : ℝ, 0 < C_b ∧ ∀ w : M.Y,
      IsChartSobolevVec (B.S.core b) (k - 1) 2 (targetSec M B e w b) ∧
      chartSobolevNormVec (B.S.core b) (k - 1) 2 (targetSec M B e w b) ≤ C_b * ‖w‖ := by
    intro b
    let ph := chartToPartialHomeomorph (B.S.chart b) (hchart b).1 (B.S.isOpen_target b)
      (hchart b).2.1.continuousOn (hchart b).2.2.continuousOn
    have hpt : ∀ x ∈ closure (B.S.core b),
        ∃ (ic : Fin H.count) (Ω Bv V' : Set PlaneCoord) (Φ : PlaneCoord → PlaneCoord)
          (MatB : PlaneCoord → Matrix ι' ι' ℝ),
          IsOpen Ω ∧ IsOpen Bv ∧ x ∈ Bv ∧ IsChartRelCompact Bv Ω ∧
          IsOpen V' ∧ IsChartRelCompact V' (H.core ic) ∧
          (∀ r : ℕ, ContDiffOn ℝ r Φ Ω) ∧ HasSmoothChartInverse Ω Φ ∧
          MapsTo Φ Ω V' ∧
          (∀ r : ℕ, ContDiffOn ℝ r (fun y p q => MatB y p q) Ω) ∧
          ∀ (w : M.Y) (p : ι'),
            (fun y => if p.1 = 0 then targetSec M B e w b y p.2 else 0) =ᵐ[volume.restrict Bv]
              (fun y => (MatB y).mulVec
                (fun q => H.target (M.η w) q.1 ic ((finCongr hdim).symm q.2) (Φ y)) p) := by
      intro x hx
      have hxt : x ∈ ph.target := (B.S.relCompact_core b).2 hx
      set z := ph.symm x
      obtain ⟨ic, hzs, hzc⟩ := H.covers z
      let tr := ph.symm.trans (H.coord ic)
      have hxtr : x ∈ tr.source := ⟨hxt, hzs⟩
      obtain ⟨V', hV'o, hV'mem, hV'sub, hV'c⟩ :=
        exists_open_between_and_isCompact_closure isCompact_singleton (H.isOpen ic)
          (singleton_subset_iff.2 hzc)
      let S_u : Set a.domain.curve.N := uν ⁻¹' (chartAt V (H.center ic)).source
      have hSu_o : IsOpen S_u := (chartAt V (H.center ic)).open_source.preimage huν.continuous
      have hz_Su : z ∈ S_u := by
        have h1 := H.fits ic (H.coord ic z) (subset_closure hzc)
        rwa [(H.coord ic).left_inv hzs] at h1
      let Ω : Set PlaneCoord := (tr.source ∩ tr ⁻¹' V') ∩ (ph.target ∩ ph.symm ⁻¹' S_u)
      have hΩo : IsOpen Ω :=
        (tr.continuousOn.isOpen_inter_preimage tr.open_source hV'o).inter
          (ph.symm.continuousOn.isOpen_inter_preimage ph.open_target hSu_o)
      have hxΩ : x ∈ Ω := ⟨⟨hxtr, hV'mem rfl⟩, ⟨hxt, hz_Su⟩⟩
      obtain ⟨Bv, hBvo, hBvx, hBvΩ, hBvc⟩ :=
        exists_open_between_and_isCompact_closure isCompact_singleton hΩo
          (singleton_subset_iff.2 hxΩ)
      obtain ⟨hΦsm, hΦinv⟩ := coord_change_smooth ph (H.coord ic) (hchart b).2.2 (H.smooth ic)
        (H.inv ic) (hchart b).2.1 hΩo (fun y hy => hy.1.1)
      obtain ⟨Mat, hMat_sm, hMat_eq⟩ := exists_frame_transition_matrix (Ω := Ω) uν huν
        (center b) (H.center ic) (fr V) F_H ph (hchart b).2.2 (fun y hy => hy.2.1)
        (fun y hy => (hframe b (ph.symm y) (ph.map_target hy.2.1)).1) (fun y hy => hy.2.2)
      let MatB : PlaneCoord → Matrix ι' ι' ℝ := fun y p q =>
        if p.1 = 0 then (fderiv ℝ tr y (planeDir 0) q.1) * Mat y p.2 q.2 else 0
      have hMatB_sm : ∀ r : ℕ, ContDiffOn ℝ r (fun y p q => MatB y p q) Ω := by
        intro r
        rw [contDiffOn_pi]; intro p; rw [contDiffOn_pi]; intro q
        by_cases hp0 : p.1 = 0
        · simp only [MatB, hp0, if_true]
          have htr_sm : ContDiffOn ℝ (r + 1 : ℕ) tr Ω := hΦsm (r + 1)
          have hfd_sm : ContDiffOn ℝ r (fun y => fderiv ℝ tr y (planeDir 0) q.1) Ω := by
            have h1 : ContDiffOn ℝ r (fun y => fderiv ℝ tr y) Ω := by
              intro y hy
              have h2 : ContDiffAt ℝ (r + 1 : ℕ) tr y := htr_sm.contDiffAt (hΩo.mem_nhds hy)
              exact (h2.fderiv_right (by norm_cast)).contDiffWithinAt
            have h2 : ContDiffOn ℝ r (fun y => fderiv ℝ tr y (planeDir 0)) Ω :=
              h1.clm_apply contDiffOn_const
            exact (EuclideanSpace.proj q.1).contDiff.comp_contDiffOn h2
          have hM_sm : ContDiffOn ℝ r (fun y => Mat y p.2 q.2) Ω :=
            (contDiffOn_pi.1 (contDiffOn_pi.1 (hMat_sm r) p.2) q.2)
          exact hfd_sm.mul hM_sm
        · simp only [MatB, hp0, if_false]; exact contDiffOn_const
      refine ⟨ic, Ω, Bv, V', tr, MatB, hΩo, hBvo, hBvx rfl, ⟨hBvc, hBvΩ⟩, hV'o, ⟨hV'c, hV'sub⟩,
        hΦsm, hΦinv, fun y hy => hy.1.2, hMatB_sm, fun w p => ?_⟩
      filter_upwards [ae_restrict_mem hBvo.measurableSet] with y hyB
      by_cases hp0 : p.1 = 0
      · simp only [hp0, if_true]
        have hyΩ : y ∈ Ω := hBvΩ (subset_closure hyB)
        have hz_b : (B.S.chart b).symm y ∈ (B.S.chart b).source := (B.S.chart b).map_target hyΩ.2.1
        have htr_inv : (H.coord ic).symm (tr y) = (B.S.chart b).symm y :=
          (H.coord ic).left_inv hyΩ.1.1.2
        have hd0_tr : chartD0 B b y =
            ∑ l : Fin 2, (fderiv ℝ tr y (planeDir 0) l) •
              mfderiv 𝓘(ℝ, PlaneCoord) 𝓘(ℝ, ℂ) (H.coord ic).symm (tr y) (planeDir l) := by
          have hev : (B.S.chart b).symm =ᶠ[𝓝 y] fun x => (H.coord ic).symm (tr x) :=
            Filter.eventually_of_mem (hΩo.mem_nhds hyΩ) fun x hx =>
              ((H.coord ic).left_inv hx.1.1.2).symm
          have hmd_ic_inv : MDifferentiableAt 𝓘(ℝ, PlaneCoord) 𝓘(ℝ, ℂ) (H.coord ic).symm (tr y) :=
            ((H.inv ic).mdifferentiableOn (by simp)).mdifferentiableAt
              ((H.coord ic).open_target.mem_nhds ((H.coord ic).map_source hyΩ.1.1.2))
          have hmd_tr : MDifferentiableAt 𝓘(ℝ, PlaneCoord) 𝓘(ℝ, PlaneCoord) tr y :=
            ((hΦsm 1).contDiffAt (hΩo.mem_nhds hyΩ)).differentiableAt le_rfl |>.mdifferentiableAt
          have hc := mfderiv_comp (I := 𝓘(ℝ, PlaneCoord)) (I' := 𝓘(ℝ, PlaneCoord)) (I'' := 𝓘(ℝ, ℂ))
            y hmd_ic_inv hmd_tr
          have hdec : fderiv ℝ tr y (planeDir 0) =
              ∑ l : Fin 2, (fderiv ℝ tr y (planeDir 0) l) • planeDir l := by
            ext i; fin_cases i <;> simp [Fin.sum_univ_two, planeDir]
          change mfderiv 𝓘(ℝ, PlaneCoord) 𝓘(ℝ, ℂ) (B.S.chart b).symm y (planeDir 0) = _
          rw [hev.mfderiv_eq (I := 𝓘(ℝ, PlaneCoord)) (I' := 𝓘(ℝ, ℂ))]
          change mfderiv 𝓘(ℝ, PlaneCoord) 𝓘(ℝ, ℂ) ((H.coord ic).symm ∘ tr) y (planeDir 0) = _
          rw [hc]
          dsimp only [ContinuousLinearMap.comp_apply]
          rw [mfderiv_eq_fderiv]
          change (mfderiv 𝓘(ℝ, PlaneCoord) 𝓘(ℝ, ℂ) (H.coord ic).symm (tr y))
            (fderiv ℝ tr y (planeDir 0)) = _
          conv_lhs => rw [hdec, map_sum]
          simp only [_root_.map_smul]
        have hLHS : targetSec M B e w b y =
            fr V (mfderiv 𝓘(ℝ, V) 𝓘(ℝ, V) (chartAt V (center b)) (uν (ph.symm y))
              (M.η w (ph.symm y) (chartD0 B b y))) :=
          frame_symm_eq_fr_mfderiv (hframe b _ hz_b).1 (e b _) (hframe b _ hz_b).2 _
        have hEq := hMat_eq y hyΩ (M.η w (ph.symm y) (chartD0 B b y))
        rw [← hLHS] at hEq
        have hform := ((M.target (M.η w)).1 ⟨w, rfl⟩).1 (ph.symm y)
        obtain ⟨L, hL⟩ := hform.1
        have hη_sum : M.η w (ph.symm y) (chartD0 B b y) =
            ∑ l : Fin 2, (fderiv ℝ tr y (planeDir 0) l) •
              M.η w (ph.symm y)
                (mfderiv 𝓘(ℝ, PlaneCoord) 𝓘(ℝ, ℂ) (H.coord ic).symm (tr y) (planeDir l)) := by
          rw [hd0_tr, hL, map_sum]; simp only [_root_.map_smul]
        rw [hη_sum, map_sum] at hEq
        have hRHS : ∀ l : Fin 2,
            F_H (mfderiv 𝓘(ℝ, V) 𝓘(ℝ, V) (chartAt V (H.center ic)) (uν (ph.symm y))
              (M.η w (ph.symm y) (mfderiv 𝓘(ℝ, PlaneCoord) 𝓘(ℝ, ℂ) (H.coord ic).symm (tr y) (planeDir l)))) =
            fun j' => H.target (M.η w) l ic ((finCongr hdim).symm j') (tr y) := by
          intro l; ext j'
          have htr_inv' : (M.H.coord ic).symm (tr y) = ph.symm y := htr_inv
          have hgen : ∀ z' : a.domain.curve.N, z' = ph.symm y →
              F_H (mfderiv 𝓘(ℝ, V) 𝓘(ℝ, V) (chartAt V (M.H.center ic)) (uν (ph.symm y))
                (M.η w (ph.symm y) (mfderiv 𝓘(ℝ, PlaneCoord) 𝓘(ℝ, ℂ) (M.H.coord ic).symm (tr y) (planeDir l)))) j' =
              M.H.frame (mfderiv 𝓘(ℝ, V) 𝓘(ℝ, V) (chartAt V (M.H.center ic)) (a.u (a.domain.curve.ν z'))
                (M.η w z' (mfderiv 𝓘(ℝ, PlaneCoord) 𝓘(ℝ, ℂ) (M.H.coord ic).symm (tr y) (planeDir l))))
                ((finCongr hdim).symm j') := by
            intro z' hz'; subst hz'; rfl
          exact hgen _ htr_inv'
        have hEqj := congrFun hEq p.2
        simp only [_root_.map_smul, map_sum, Matrix.mulVec, dotProduct, Finset.sum_apply, Pi.smul_apply,
          smul_eq_mul, MatB, hp0, if_true, ι', Fintype.sum_prod_type] at hEqj ⊢
        rw [hEqj]
        simp_rw [hRHS, Finset.mul_sum]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun l _ => Finset.sum_congr rfl fun j' _ => by ring
      · simp only [hp0, if_false, Matrix.mulVec, dotProduct, MatB, zero_mul, Finset.sum_const_zero]
    choose ic Ω Bv V' Φ MatB hΩo hBvo hBvx hBvΩ hV'o hV'c hΦsm hΦinv hmaps hMatB hag using
      fun x : closure (B.S.core b) => hpt x.1 x.2
    obtain ⟨t, ht⟩ := (B.S.relCompact_core b).1.elim_finite_subcover
      (fun x : closure (B.S.core b) => Bv x) hBvo
      (fun y hy => mem_iUnion.2 ⟨⟨y, hy⟩, hBvx ⟨y, hy⟩⟩)
    have hcov : B.S.core b ⊆ ⋃ l : t, Bv l.1 := fun y hy => by
      obtain ⟨x, hx, hyB⟩ := mem_iUnion₂.1 (ht (subset_closure hy))
      exact mem_iUnion.2 ⟨⟨x, hx⟩, hyB⟩
    obtain ⟨C_g, hCg, hglue⟩ := localPieces_sobolev (κ := t) (ι := ι') (k - 1)
      (B.S.core b) (B.S.isOpen_core b) (fun l => Ω l.1) (fun l => hΩo l.1)
      (fun l => Φ l.1) (fun l => hΦsm l.1) (fun l => hΦinv l.1)
      (fun l => V' l.1) (fun l => hV'o l.1) (fun l => hmaps l.1)
      (fun l => Bv l.1) (fun l => ⟨hBvo l.1, hBvΩ l.1⟩)
      (fun l => MatB l.1) (fun l => hMatB l.1) hcov
    refine ⟨C_g * (Fintype.card t + 1), by positivity, fun w => ?_⟩
    have hfV : ∀ l : t, IsChartSobolevVec (V' l.1) (k - 1) 2
        (fun y (q : ι') => H.target (M.η w) q.1 (ic l.1) ((finCongr hdim).symm q.2) y) := by
      intro l q
      have h1 := (((M.target (M.η w)).mp ⟨w, rfl⟩).2 q.1 (ic l.1) ((finCongr hdim).symm q.2)).1
      rw [ofReal_two] at h1
      exact isChartSobolevVec_restrict (H.core (ic l.1)) (V' l.1) (hV'o l.1)
        (subset_closure.trans (hV'c l.1).2) (k - 1) 2 (fun _ => h1) q
    let G : PlaneCoord → ι' → ℝ := fun y p => if p.1 = 0 then targetSec M B e w b y p.2 else 0
    obtain ⟨hsob, hbd⟩ := hglue
      (fun l y (q : ι') => H.target (M.η w) q.1 (ic l.1) ((finCongr hdim).symm q.2) y)
      hfV G (fun l p => hag l.1 w p)
    refine ⟨fun j => by simpa [G] using hsob (0, j), ?_⟩
    have hle_G : chartSobolevNormVec (B.S.core b) (k - 1) 2 (targetSec M B e w b) ≤
        chartSobolevNormVec (B.S.core b) (k - 1) 2 G := by
      unfold chartSobolevNormVec
      rw [Fintype.sum_prod_type]
      refine le_trans ?_ (Finset.single_le_sum
        (f := fun l : Fin 2 => ∑ j : Fin (Module.finrank ℝ V),
          chartSobolevNorm (B.S.core b) (k - 1) 2 (fun y => G y (l, j)))
        (fun _ _ => Finset.sum_nonneg fun _ _ => ENNReal.toReal_nonneg) (Finset.mem_univ (0 : Fin 2)))
      simp [G]
    have hsum : ∑ l : t, chartSobolevNormVec (V' l.1) (k - 1) 2
          (fun y (q : ι') => H.target (M.η w) q.1 (ic l.1) ((finCongr hdim).symm q.2) y) ≤
        (Fintype.card t : ℝ) * ‖w‖ := by
      calc _ ≤ ∑ _l : t, ‖w‖ := Finset.sum_le_sum fun l _ => ?_
        _ = (Fintype.card t : ℝ) * ‖w‖ := by simp
      have hsub : V' l.1 ⊆ H.core (ic l.1) := subset_closure.trans (hV'c l.1).2
      have h1 : chartSobolevNormVec (V' l.1) (k - 1) 2
            (fun y (q : ι') => H.target (M.η w) q.1 (ic l.1) ((finCongr hdim).symm q.2) y) ≤
          chartSobolevNormVec (H.core (ic l.1)) (k - 1) 2
            (fun y (q : ι') => H.target (M.η w) q.1 (ic l.1) ((finCongr hdim).symm q.2) y) :=
        chartSobolevNormVec_restrict (H.core (ic l.1)) (V' l.1) (hV'o l.1) hsub (k - 1) 2 fun q => by
          have := (((M.target (M.η w)).mp ⟨w, rfl⟩).2 q.1 (ic l.1) ((finCongr hdim).symm q.2)).1
          rwa [ofReal_two] at this
      have h2 : chartSobolevNormVec (H.core (ic l.1)) (k - 1) 2
            (fun y (q : ι') => H.target (M.η w) q.1 (ic l.1) ((finCongr hdim).symm q.2) y) =
          ∑ l' : Fin 2, ∑ j : Fin H.dim, chartSobolevNorm (H.core (ic l.1)) (k - 1) (ENNReal.ofReal 2)
            (H.target (M.η w) l' (ic l.1) j) := by
        unfold chartSobolevNormVec
        rw [Fintype.sum_prod_type, ofReal_two]
        refine Finset.sum_congr rfl fun l' _ => Equiv.sum_comp (finCongr hdim).symm
          (fun j => chartSobolevNorm (H.core (ic l.1)) (k - 1) 2 (H.target (M.η w) l' (ic l.1) j))
      have h3 : ∑ l' : Fin 2, ∑ j : Fin H.dim,
            chartSobolevNorm (H.core (ic l.1)) (k - 1) (ENNReal.ofReal 2)
              (H.target (M.η w) l' (ic l.1) j) ≤ ‖w‖ := by
        rw [M.tnorm w]
        refine Finset.sum_le_sum fun l' _ => Finset.single_le_sum
          (f := fun i => ∑ j : Fin M.H.dim,
            chartSobolevNorm (M.H.core i) (k - 1) (ENNReal.ofReal 2) (M.H.target (M.η w) l' i j))
          (fun _ _ => Finset.sum_nonneg fun _ _ => ENNReal.toReal_nonneg) (Finset.mem_univ (ic l.1))
      exact h1.trans (h2.le.trans h3)
    have hnn : 0 ≤ ‖w‖ := norm_nonneg w
    have hle : (Fintype.card t : ℝ) * ‖w‖ ≤ ((Fintype.card t : ℝ) + 1) * ‖w‖ := by nlinarith
    calc chartSobolevNormVec (B.S.core b) (k - 1) 2 (targetSec M B e w b)
        ≤ chartSobolevNormVec (B.S.core b) (k - 1) 2 G := hle_G
      _ ≤ C_g * _ := hbd
      _ ≤ C_g * ((Fintype.card t : ℝ) * ‖w‖) := mul_le_mul_of_nonneg_left hsum hCg.le
      _ ≤ C_g * (((Fintype.card t : ℝ) + 1) * ‖w‖) := mul_le_mul_of_nonneg_left hle hCg.le
      _ = C_g * (Fintype.card t + 1) * ‖w‖ := by ring
  choose C_b hCb hbd_b using hchart_b
  refine ⟨(∑ b : A, C_b b) + 1,
    add_pos_of_nonneg_of_pos (Finset.sum_nonneg fun b _ => (hCb b).le) zero_lt_one,
    fun w => ⟨fun b => (hbd_b b w).1, ?_⟩⟩
  calc sobolevNorm B.S (k - 1) 2 (targetSec M B e w)
      ≤ ∑ b : A, C_b b * ‖w‖ := Finset.sum_le_sum fun b _ => (hbd_b b w).2
    _ = (∑ b : A, C_b b) * ‖w‖ := (Finset.sum_mul _ _ _).symm
    _ ≤ ((∑ b : A, C_b b) + 1) * ‖w‖ := by nlinarith [norm_nonneg w]

/-- Converse Sobolev and continuity transfer from `B.S` `(0,1)`-sections to `M.H.target`. -/
theorem bundle_to_target_bound {k : ℕ} (M : Model a k 2) {A : Type} [Fintype A]
    (B : CompactNormalizedBundle a.domain.curve.N A (Fin (Module.finrank ℝ V)))
    (e : ∀ (_ : A) (z : a.domain.curve.N),
      (Fin (Module.finrank ℝ V) → ℝ) ≃L[ℝ] TangentSpace 𝓘(ℝ, V) (a.u (a.domain.curve.ν z)))
    (center : A → X) (basePt : A → a.domain.curve.N)
    (hchart : ∀ b : A, IsOpen (B.S.chart b).source ∧
      ContMDiffOn 𝓘(ℝ, ℂ) 𝓘(ℝ, PlaneCoord) ∞ (B.S.chart b) (B.S.chart b).source ∧
      ContMDiffOn 𝓘(ℝ, PlaneCoord) 𝓘(ℝ, ℂ) ∞ (B.S.chart b).symm (B.S.chart b).target)
    (hchart_holo : ∀ b : A,
      (∀ z ∈ (B.S.chart b).source, z ∈ (chartAt ℂ (basePt b)).source ∧
        B.S.chart b z = plane (chartAt ℂ (basePt b) z)) ∧
      (∀ y ∈ (B.S.chart b).target, plane.symm y ∈ (chartAt ℂ (basePt b)).target ∧
        (B.S.chart b).symm y = (chartAt ℂ (basePt b)).symm (plane.symm y)))
    (hframe : ∀ b z, z ∈ (B.S.chart b).source →
      a.u (a.domain.curve.ν z) ∈ (chartAt V (center b)).source ∧
      ∀ v, e b z v = cc (V := V) (center b) (a.u (a.domain.curve.ν z))
        (a.u (a.domain.curve.ν z)) ((fr V).symm v))
    (hJ : ∀ b z, z ∈ (B.S.chart b).source → ∀ v,
      e b z (Matrix.mulVec (B.J.J b (B.S.chart b z)) v) = J.ac.endo (a.u (a.domain.curve.ν z)) (e b z v)) :
    ∃ C : ℝ, 0 < C ∧ ∀ η : NormalizedSections J a.domain a.u, Form a η →
      let vf : SectionFamily A (Fin (Module.finrank ℝ V)) :=
        fun b y => (e b ((B.S.chart b).symm y)).symm (η ((B.S.chart b).symm y) (chartD0 B b y))
      (∀ b, IsChartSobolevVec (B.S.core b) (k - 1) 2 (vf b)) →
      (∀ l ic j, IsChartSobolev (M.H.core ic) (k - 1) 2 (M.H.target η l ic j)) ∧
      (∑ l : Fin 2, M.H.norm (k - 1) 2 (M.H.target η l)) ≤ C * sobolevNorm B.S (k - 1) 2 vf ∧
      ((∀ b, ContinuousOn (vf b) (B.S.chart b).target) →
        ∀ l ic j, ContinuousOn (M.H.target η l ic j) (M.H.core ic)) := by
  classical
  letI : IsManifold 𝓘(ℝ, ℂ) ∞ a.domain.curve.N := a.domain.curve.surface.smooth
  let H := M.H
  have hdim : H.dim = Module.finrank ℝ V := by
    have h1 : Module.finrank ℝ V = Module.finrank ℝ (Fin H.dim → ℝ) :=
      H.frame.toLinearEquiv.finrank_eq
    simpa [Module.finrank_pi] using h1.symm
  let F_H : V ≃L[ℝ] (Fin (Module.finrank ℝ V) → ℝ) :=
    H.frame.trans (LinearEquiv.piCongrLeft' ℝ (fun _ => ℝ) (finCongr hdim)).toContinuousLinearEquiv
  let uν : a.domain.curve.N → X := a.u ∘ a.domain.curve.ν
  have huν : ContMDiff 𝓘(ℝ, ℂ) 𝓘(ℝ, V) ∞ uν := a.smooth
  have hchart_lic : ∀ (l : Fin 2) (ic : Fin H.count), ∃ C_lic : ℝ, 0 < C_lic ∧
      ∀ η : NormalizedSections J a.domain a.u, Form a η →
      let vf : SectionFamily A (Fin (Module.finrank ℝ V)) :=
        fun b y => (e b ((B.S.chart b).symm y)).symm (η ((B.S.chart b).symm y) (chartD0 B b y))
      (∀ b, IsChartSobolevVec (B.S.core b) (k - 1) 2 (vf b)) →
      (∀ j, IsChartSobolev (H.core ic) (k - 1) 2 (H.target η l ic j)) ∧
      (∑ j : Fin H.dim, chartSobolevNorm (H.core ic) (k - 1) 2 (H.target η l ic j)) ≤
        C_lic * sobolevNorm B.S (k - 1) 2 vf ∧
      ((∀ b, ContinuousOn (vf b) (B.S.chart b).target) →
        ∀ j, ContinuousOn (H.target η l ic j) (H.core ic)) := by
    intro l ic
    have hpt : ∀ x ∈ closure (H.core ic),
        ∃ (b : A) (Ω Bv V' : Set PlaneCoord) (Φ : PlaneCoord → PlaneCoord)
          (MatL : PlaneCoord → Matrix (Fin (Module.finrank ℝ V)) (Fin (Module.finrank ℝ V)) ℝ),
          IsOpen Ω ∧ IsOpen Bv ∧ x ∈ Bv ∧ IsChartRelCompact Bv Ω ∧
          IsOpen V' ∧ IsChartRelCompact V' (B.S.core b) ∧
          (∀ r : ℕ, ContDiffOn ℝ r Φ Ω) ∧ HasSmoothChartInverse Ω Φ ∧
          MapsTo Φ Ω V' ∧
          (∀ r : ℕ, ContDiffOn ℝ r (fun y i j => MatL y i j) Ω) ∧
          ∀ (η : NormalizedSections J a.domain a.u), Form a η → ∀ y ∈ Bv,
            (fun j' => H.target η l ic ((finCongr hdim).symm j') y) =
              (MatL y).mulVec
                ((e b ((B.S.chart b).symm (Φ y))).symm
                  (η ((B.S.chart b).symm (Φ y)) (chartD0 B b (Φ y)))) := by
      intro x hx
      have hxt : x ∈ (H.coord ic).target := (H.compact ic).2 hx
      set z := (H.coord ic).symm x
      obtain ⟨b, hzs, hzc⟩ := B.S.core_cover z
      let ph := chartToPartialHomeomorph (B.S.chart b) (hchart b).1 (B.S.isOpen_target b)
        (hchart b).2.1.continuousOn (hchart b).2.2.continuousOn
      let tr := (H.coord ic).symm.trans ph
      have hxtr : x ∈ tr.source := ⟨hxt, hzs⟩
      obtain ⟨V', hV'o, hV'mem, hV'sub, hV'c⟩ :=
        exists_open_between_and_isCompact_closure isCompact_singleton (B.S.isOpen_core b)
          (singleton_subset_iff.2 hzc)
      let S_u : Set a.domain.curve.N := uν ⁻¹' (chartAt V (H.center ic)).source
      have hSu_o : IsOpen S_u := (chartAt V (H.center ic)).open_source.preimage huν.continuous
      have hz_Su : z ∈ S_u := H.fits ic x hx
      let Ω : Set PlaneCoord := (tr.source ∩ tr ⁻¹' V') ∩ ((H.coord ic).target ∩ (H.coord ic).symm ⁻¹' S_u)
      have hΩo : IsOpen Ω :=
        (tr.continuousOn.isOpen_inter_preimage tr.open_source hV'o).inter
          ((H.coord ic).symm.continuousOn.isOpen_inter_preimage (H.coord ic).open_target hSu_o)
      have hxΩ : x ∈ Ω := ⟨⟨hxtr, hV'mem rfl⟩, ⟨hxt, hz_Su⟩⟩
      obtain ⟨Bv, hBvo, hBvx, hBvΩ, hBvc⟩ :=
        exists_open_between_and_isCompact_closure isCompact_singleton hΩo
          (singleton_subset_iff.2 hxΩ)
      obtain ⟨hΦsm, hΦinv⟩ := coord_change_smooth (H.coord ic) ph (H.inv ic) (hchart b).2.1
        (hchart b).2.2 (H.smooth ic) hΩo (fun y hy => hy.1.1)
      obtain ⟨Mat, hMat_sm, hMat_eq⟩ := exists_frame_transition_matrix (Ω := Ω) uν huν
        (H.center ic) (center b) F_H (fr V) (H.coord ic) (H.inv ic) (fun y hy => hy.2.1)
        (fun y hy => hy.2.2) (fun y hy => (hframe b _ hy.1.1.2).1)
      let MatL : PlaneCoord → Matrix (Fin (Module.finrank ℝ V)) (Fin (Module.finrank ℝ V)) ℝ :=
        fun y => Mat y *
          ((fderiv ℝ tr y (planeDir l) 0) • (1 : Matrix _ _ ℝ) -
           (fderiv ℝ tr y (planeDir l) 1) • B.J.J b (tr y))
      have hMatL_sm : ∀ r : ℕ, ContDiffOn ℝ r (fun y i j => MatL y i j) Ω := by
        intro r
        have hfd_c : ∀ d : Fin 2, ContDiffOn ℝ r (fun y => fderiv ℝ tr y (planeDir l) d) Ω := by
          intro d
          have h1 : ContDiffOn ℝ r (fun y => fderiv ℝ tr y) Ω := fun y hy =>
            ((hΦsm (r + 1)).contDiffAt (hΩo.mem_nhds hy)).fderiv_right (by norm_cast) |>.contDiffWithinAt
          have h2 : ContDiffOn ℝ r (fun y => fderiv ℝ tr y (planeDir l)) Ω :=
            h1.clm_apply contDiffOn_const
          exact (EuclideanSpace.proj d).contDiff.comp_contDiffOn h2
        have hJ_c : ∀ i j, ContDiffOn ℝ r (fun y => B.J.J b (tr y) i j) Ω := fun i j =>
          (contDiffOn_pi.1 (contDiffOn_pi.1 (B.J.smooth r b) i) j).comp (hΦsm r)
            (fun y hy => (B.S.relCompact_core b).2 (subset_closure (hV'sub (subset_closure hy.1.2))))
        rw [contDiffOn_pi]; intro i; rw [contDiffOn_pi]; intro j
        have hEntry : (fun y => MatL y i j) =
            fun y => ∑ k' : Fin (Module.finrank ℝ V),
              Mat y i k' * ((fderiv ℝ tr y (planeDir l) 0) * (1 : Matrix _ _ ℝ) k' j -
                (fderiv ℝ tr y (planeDir l) 1) * B.J.J b (tr y) k' j) := by
          ext y; simp [MatL, Matrix.mul_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul]
        rw [hEntry]
        exact ContDiffOn.sum fun k' _ =>
          (contDiffOn_pi.1 (contDiffOn_pi.1 (hMat_sm r) i) k').mul
            (((hfd_c 0).mul contDiffOn_const).sub ((hfd_c 1).mul (hJ_c k' j)))
      refine ⟨b, Ω, Bv, V', tr, MatL, hΩo, hBvo, hBvx rfl, ⟨hBvc, hBvΩ⟩, hV'o, ⟨hV'c, hV'sub⟩,
        hΦsm, hΦinv, fun y hy => hy.1.2, hMatL_sm, fun η hForm y hyB => ?_⟩
      have hyΩ : y ∈ Ω := hBvΩ (subset_closure hyB)
      have htr_inv : (B.S.chart b).symm (tr y) = (H.coord ic).symm y :=
        (B.S.chart b).left_inv hyΩ.1.1.2
      have htr_tgt : tr y ∈ (B.S.chart b).target := (B.S.chart b).map_source hyΩ.1.1.2
      have hd_eq : mfderiv 𝓘(ℝ, PlaneCoord) 𝓘(ℝ, ℂ) (H.coord ic).symm y (planeDir l) =
          (fderiv ℝ tr y (planeDir l) 0) • chartD0 B b (tr y) +
            (fderiv ℝ tr y (planeDir l) 1) •
              a.domain.curve.surface.j ((B.S.chart b).symm (tr y)) (chartD0 B b (tr y)) := by
        have hev : (H.coord ic).symm =ᶠ[𝓝 y] fun x => (B.S.chart b).symm (tr x) :=
          Filter.eventually_of_mem (hΩo.mem_nhds hyΩ) fun x hx =>
            ((B.S.chart b).left_inv hx.1.1.2).symm
        have hmd_b_inv : MDifferentiableAt 𝓘(ℝ, PlaneCoord) 𝓘(ℝ, ℂ) (B.S.chart b).symm (tr y) :=
          ((hchart b).2.2.mdifferentiableOn (by simp)).mdifferentiableAt
            ((B.S.isOpen_target b).mem_nhds htr_tgt)
        have hmd_tr : MDifferentiableAt 𝓘(ℝ, PlaneCoord) 𝓘(ℝ, PlaneCoord) tr y :=
          ((hΦsm 1).contDiffAt (hΩo.mem_nhds hyΩ)).differentiableAt le_rfl |>.mdifferentiableAt
        have hc := mfderiv_comp (I := 𝓘(ℝ, PlaneCoord)) (I' := 𝓘(ℝ, PlaneCoord)) (I'' := 𝓘(ℝ, ℂ))
          y hmd_b_inv hmd_tr
        rw [hev.mfderiv_eq (I := 𝓘(ℝ, PlaneCoord)) (I' := 𝓘(ℝ, ℂ))]
        change mfderiv 𝓘(ℝ, PlaneCoord) 𝓘(ℝ, ℂ) ((B.S.chart b).symm ∘ tr) y (planeDir l) = _
        rw [hc]
        dsimp only [ContinuousLinearMap.comp_apply]
        rw [mfderiv_eq_fderiv]
        exact mfderiv_symm_expand B basePt hchart_holo b htr_tgt _
      obtain ⟨⟨L, hL⟩, hanti⟩ := hForm ((H.coord ic).symm y)
      have hη_eq : η ((H.coord ic).symm y)
            (mfderiv 𝓘(ℝ, PlaneCoord) 𝓘(ℝ, ℂ) (H.coord ic).symm y (planeDir l)) =
          (fderiv ℝ tr y (planeDir l) 0) •
            η ((H.coord ic).symm y) (chartD0 B b (tr y)) -
          (fderiv ℝ tr y (planeDir l) 1) •
            J.ac.endo (a.u (a.domain.curve.ν ((H.coord ic).symm y))) (η ((H.coord ic).symm y) (chartD0 B b (tr y))) := by
        rw [hd_eq, htr_inv]
        have hlin : ∀ u₁ u₂, η ((H.coord ic).symm y)
            ((fderiv ℝ tr y (planeDir l) 0) • u₁ + (fderiv ℝ tr y (planeDir l) 1) • u₂) =
            (fderiv ℝ tr y (planeDir l) 0) • η ((H.coord ic).symm y) u₁ +
            (fderiv ℝ tr y (planeDir l) 1) • η ((H.coord ic).symm y) u₂ := by
          intro u₁ u₂; rw [hL]; simp [map_add, _root_.map_smul]
        rw [hlin, hanti, smul_neg, sub_eq_add_neg]
      -- Now express in `e b` frame
      have he_eq : (e b ((H.coord ic).symm y)).symm
            (η ((H.coord ic).symm y)
              (mfderiv 𝓘(ℝ, PlaneCoord) 𝓘(ℝ, ℂ) (H.coord ic).symm y (planeDir l))) =
          ((fderiv ℝ tr y (planeDir l) 0) • (1 : Matrix _ _ ℝ) -
           (fderiv ℝ tr y (planeDir l) 1) • B.J.J b (tr y)).mulVec
            ((e b ((H.coord ic).symm y)).symm (η ((H.coord ic).symm y) (chartD0 B b (tr y)))) := by
        apply (e b ((H.coord ic).symm y)).injective
        rw [(e b _).apply_symm_apply, hη_eq, Matrix.sub_mulVec, Matrix.smul_mulVec_assoc,
          Matrix.smul_mulVec_assoc, Matrix.one_mulVec, map_sub, _root_.map_smul, _root_.map_smul,
          (e b _).apply_symm_apply]
        have htr_z : tr y = B.S.chart b ((H.coord ic).symm y) := rfl
        have hz_b' : (H.coord ic).symm y ∈ (B.S.chart b).source := hyΩ.1.1.2
        rw [htr_z, hJ b ((H.coord ic).symm y) hz_b', (e b _).apply_symm_apply]
      have hRHS : (e b ((H.coord ic).symm y)).symm
            (η ((H.coord ic).symm y)
              (mfderiv 𝓘(ℝ, PlaneCoord) 𝓘(ℝ, ℂ) (H.coord ic).symm y (planeDir l))) =
          fr V (mfderiv 𝓘(ℝ, V) 𝓘(ℝ, V) (chartAt V (center b)) (uν ((H.coord ic).symm y))
            (η ((H.coord ic).symm y)
              (mfderiv 𝓘(ℝ, PlaneCoord) 𝓘(ℝ, ℂ) (H.coord ic).symm y (planeDir l)))) :=
        frame_symm_eq_fr_mfderiv (hframe b _ hyΩ.1.1.2).1 (e b _) (hframe b _ hyΩ.1.1.2).2 _
      have hM := hMat_eq y hyΩ (η ((H.coord ic).symm y)
        (mfderiv 𝓘(ℝ, PlaneCoord) 𝓘(ℝ, ℂ) (H.coord ic).symm y (planeDir l)))
      rw [← hRHS, he_eq, Matrix.mulVec_mulVec] at hM
      -- Match LHS and RHS
      have htr_v : (e b ((B.S.chart b).symm (tr y))).symm
            (η ((B.S.chart b).symm (tr y)) (chartD0 B b (tr y))) =
          (e b ((H.coord ic).symm y)).symm (η ((H.coord ic).symm y) (chartD0 B b (tr y))) := by
        generalize hv0 : chartD0 B b (tr y) = v0
        rw [htr_inv] at hv0 ⊢
      rw [htr_v]
      change _ = (MatL y).mulVec _
      rw [← hM]
      ext j'
      rfl
    choose b Ω Bv V' Φ MatL hΩo hBvo hBvx hBvΩ hV'o hV'c hΦsm hΦinv hmaps hMatL hpw using
      fun x : closure (H.core ic) => hpt x.1 x.2
    obtain ⟨t, ht⟩ := (H.compact ic).1.elim_finite_subcover
      (fun x : closure (H.core ic) => Bv x) hBvo
      (fun y hy => mem_iUnion.2 ⟨⟨y, hy⟩, hBvx ⟨y, hy⟩⟩)
    have hcov : H.core ic ⊆ ⋃ l' : t, Bv l'.1 := fun y hy => by
      obtain ⟨x, hx, hyB⟩ := mem_iUnion₂.1 (ht (subset_closure hy))
      exact mem_iUnion.2 ⟨⟨x, hx⟩, hyB⟩
    obtain ⟨C_g, hCg, hglue⟩ := localPieces_sobolev (κ := t) (ι := Fin (Module.finrank ℝ V)) (k - 1)
      (H.core ic) (H.isOpen ic) (fun l' => Ω l'.1) (fun l' => hΩo l'.1)
      (fun l' => Φ l'.1) (fun l' => hΦsm l'.1) (fun l' => hΦinv l'.1)
      (fun l' => V' l'.1) (fun l' => hV'o l'.1) (fun l' => hmaps l'.1)
      (fun l' => Bv l'.1) (fun l' => ⟨hBvo l'.1, hBvΩ l'.1⟩)
      (fun l' => MatL l'.1) (fun l' => hMatL l'.1) hcov
    refine ⟨C_g * (Fintype.card t + 1), by positivity, fun η hForm hvf => ?_⟩
    set vf : SectionFamily A (Fin (Module.finrank ℝ V)) :=
      fun b y => (e b ((B.S.chart b).symm y)).symm (η ((B.S.chart b).symm y) (chartD0 B b y))
    have hfV : ∀ l' : t, IsChartSobolevVec (V' l'.1) (k - 1) 2 (vf (b l'.1)) := fun l' =>
      isChartSobolevVec_restrict (B.S.core (b l'.1)) (V' l'.1) (hV'o l'.1)
        (subset_closure.trans (hV'c l'.1).2) (k - 1) 2 (hvf (b l'.1))
    obtain ⟨hsob, hbd⟩ := hglue (fun l' => vf (b l'.1)) hfV
      (fun y j' => H.target η l ic ((finCongr hdim).symm j') y)
      (fun l' j' => ae_restrict_of_forall_mem (hBvo l'.1).measurableSet fun y hy =>
        congrFun (hpw l'.1 η hForm y hy) j')
    refine ⟨fun j => ?_, ?_, fun hcont j y hy => ?_⟩
    · simpa using hsob (finCongr hdim j)
    · have hEqSum : ∑ j : Fin H.dim, chartSobolevNorm (H.core ic) (k - 1) 2 (H.target η l ic j) =
          chartSobolevNormVec (H.core ic) (k - 1) 2
            (fun y j' => H.target η l ic ((finCongr hdim).symm j') y) :=
        (Equiv.sum_comp (finCongr hdim).symm
          (fun j => chartSobolevNorm (H.core ic) (k - 1) 2 (H.target η l ic j))).symm
      rw [hEqSum]
      have hsum : ∑ l' : t, chartSobolevNormVec (V' l'.1) (k - 1) 2 (vf (b l'.1)) ≤
          (Fintype.card t : ℝ) * sobolevNorm B.S (k - 1) 2 vf := by
        calc _ ≤ ∑ _l' : t, sobolevNorm B.S (k - 1) 2 vf := Finset.sum_le_sum fun l' _ => ?_
          _ = (Fintype.card t : ℝ) * sobolevNorm B.S (k - 1) 2 vf := by simp
        have h1 := chartSobolevNormVec_restrict (B.S.core (b l'.1)) (V' l'.1) (hV'o l'.1)
          (subset_closure.trans (hV'c l'.1).2) (k - 1) 2 (hvf (b l'.1))
        exact h1.trans (Finset.single_le_sum
          (f := fun a => chartSobolevNormVec (B.S.core a) (k - 1) 2 (vf a))
          (fun a _ => Finset.sum_nonneg fun _ _ => ENNReal.toReal_nonneg) (Finset.mem_univ (b l'.1)))
      have hnn : 0 ≤ sobolevNorm B.S (k - 1) 2 vf :=
        Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => ENNReal.toReal_nonneg
      have hle : (Fintype.card t : ℝ) * sobolevNorm B.S (k - 1) 2 vf ≤
          ((Fintype.card t : ℝ) + 1) * sobolevNorm B.S (k - 1) 2 vf := by nlinarith
      exact hbd.trans ((mul_le_mul_of_nonneg_left hsum hCg.le).trans
        ((mul_le_mul_of_nonneg_left hle hCg.le).trans (by ring_nf; rfl)))
    · obtain ⟨l', hyB⟩ := mem_iUnion.1 (hcov hy)
      have hMat_c : ContinuousOn (fun x => (MatL l'.1 x) (finCongr hdim j)) (Bv l'.1) := by
        have h1 := (hMatL l'.1 0).continuousOn.mono (subset_closure.trans (hBvΩ l'.1).2)
        exact (continuous_apply (finCongr hdim j)).comp_continuousOn h1
      have hΦ_c : ContinuousOn (Φ l'.1) (Bv l'.1) :=
        (hΦsm l'.1 0).continuousOn.mono (subset_closure.trans (hBvΩ l'.1).2)
      have hΦ_maps : MapsTo (Φ l'.1) (Bv l'.1) (B.S.chart (b l'.1)).target := fun x hx =>
        (B.S.relCompact_core (b l'.1)).2 (subset_closure ((hV'c l'.1).2
          (subset_closure (hmaps l'.1 ((hBvΩ l'.1).2 (subset_closure hx))))))
      have hvf_c : ContinuousOn (fun x => vf (b l'.1) (Φ l'.1 x)) (Bv l'.1) :=
        (hcont (b l'.1)).comp hΦ_c hΦ_maps
      have hprod_c : ContinuousOn
          (fun x => ∑ k' : Fin (Module.finrank ℝ V),
            MatL l'.1 x (finCongr hdim j) k' * vf (b l'.1) (Φ l'.1 x) k') (Bv l'.1) :=
        continuousOn_finset_sum _ fun k' _ =>
          ((continuous_apply k').comp_continuousOn hMat_c).mul
            ((continuous_apply k').comp_continuousOn hvf_c)
      have hcongr : ContinuousOn (H.target η l ic j) (Bv l'.1) := hprod_c.congr fun x hx => by
        have h1 := congrFun (hpw l'.1 η hForm x hx) (finCongr hdim j)
        simpa [Matrix.mulVec, dotProduct] using h1
      exact (hcongr.continuousAt ((hBvo l'.1).mem_nhds hyB)).continuousWithinAt
  choose C_lic hClic hbd_lic using hchart_lic
  refine ⟨(∑ l : Fin 2, ∑ ic : Fin H.count, C_lic l ic) + 1,
    add_pos_of_nonneg_of_pos
      (Finset.sum_nonneg fun l _ => Finset.sum_nonneg fun ic _ => (hClic l ic).le) zero_lt_one,
    fun η hForm hvf => ⟨fun l ic j => (hbd_lic l ic η hForm hvf).1 j, ?_,
      fun hcont l ic j => (hbd_lic l ic η hForm hvf).2.2 hcont j⟩⟩
  set vf : SectionFamily A (Fin (Module.finrank ℝ V)) :=
    fun b y => (e b ((B.S.chart b).symm y)).symm (η ((B.S.chart b).symm y) (chartD0 B b y))
  have hnn : 0 ≤ sobolevNorm B.S (k - 1) 2 vf :=
    Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => ENNReal.toReal_nonneg
  calc ∑ l : Fin 2, M.H.norm (k - 1) 2 (M.H.target η l)
      = ∑ l : Fin 2, ∑ ic : Fin H.count, ∑ j : Fin H.dim,
          chartSobolevNorm (H.core ic) (k - 1) 2 (H.target η l ic j) := by
        simp only [Cover.norm, ofReal_two, H]
    _ ≤ ∑ l : Fin 2, ∑ ic : Fin H.count, C_lic l ic * sobolevNorm B.S (k - 1) 2 vf :=
        Finset.sum_le_sum fun l _ => Finset.sum_le_sum fun ic _ => (hbd_lic l ic η hForm hvf).2.1
    _ = (∑ l : Fin 2, ∑ ic : Fin H.count, C_lic l ic) * sobolevNorm B.S (k - 1) 2 vf := by
        simp_rw [← Finset.sum_mul]
    _ ≤ ((∑ l : Fin 2, ∑ ic : Fin H.count, C_lic l ic) + 1) * sobolevNorm B.S (k - 1) 2 vf := by
        nlinarith

/-- Direct `SobolevRealization` of `M.Y` on the `(0,1)`-bundle `(B.S, B.F)`. -/
def realizeTarget {k : ℕ} (hk : IsStandingOrder k)
    (M : Model a k 2) {A : Type} [Fintype A]
    (B : CompactNormalizedBundle a.domain.curve.N A (Fin (Module.finrank ℝ V)))
    (e : ∀ (_ : A) (z : a.domain.curve.N),
      (Fin (Module.finrank ℝ V) → ℝ) ≃L[ℝ] TangentSpace 𝓘(ℝ, V) (a.u (a.domain.curve.ν z)))
    (center : A → X) (basePt : A → a.domain.curve.N) (hFsm : B.F.IsSmooth)
    (hchart : ∀ b : A, IsOpen (B.S.chart b).source ∧
      ContMDiffOn 𝓘(ℝ, ℂ) 𝓘(ℝ, PlaneCoord) ∞ (B.S.chart b) (B.S.chart b).source ∧
      ContMDiffOn 𝓘(ℝ, PlaneCoord) 𝓘(ℝ, ℂ) ∞ (B.S.chart b).symm (B.S.chart b).target)
    (hchart_holo : ∀ b : A,
      (∀ z ∈ (B.S.chart b).source, z ∈ (chartAt ℂ (basePt b)).source ∧
        B.S.chart b z = plane (chartAt ℂ (basePt b) z)) ∧
      (∀ y ∈ (B.S.chart b).target, plane.symm y ∈ (chartAt ℂ (basePt b)).target ∧
        (B.S.chart b).symm y = (chartAt ℂ (basePt b)).symm (plane.symm y)))
    (hframe : ∀ b z, z ∈ (B.S.chart b).source →
      a.u (a.domain.curve.ν z) ∈ (chartAt V (center b)).source ∧
      ∀ v, e b z v = cc (V := V) (center b) (a.u (a.domain.curve.ν z))
        (a.u (a.domain.curve.ν z)) ((fr V).symm v))
    (htrans : ∀ b₁ b₂ z, z ∈ (B.S.chart b₁).source → z ∈ (B.S.chart b₂).source →
      ∀ v, e b₂ z (Matrix.mulVec (B.T.trans b₁ b₂ z) v) = e b₁ z v)
    (hJ : ∀ b z, z ∈ (B.S.chart b).source → ∀ v,
      e b z (Matrix.mulVec (B.J.J b (B.S.chart b z)) v) = J.ac.endo (a.u (a.domain.curve.ν z)) (e b z v)) :
    SobolevRealization B.S B.F (k - 1) 2 M.Y := by
  classical
  letI : IsManifold 𝓘(ℝ, ℂ) ∞ a.domain.curve.N := a.domain.curve.surface.smooth
  have hup := target_to_bundle_bound M B e center hchart hframe
  have hdn := bundle_to_target_bound M B e center basePt hchart hchart_holo hframe hJ
  have hsn : SmoothNormalizedAtlas B.S B.F :=
    (smoothNormalizedAtlas_of_bundle B hFsm fun b =>
      ⟨(hchart b).1, (hchart b).2.1.continuousOn, (hchart b).2.2.continuousOn⟩).2
  have hlaws : SectionValueLaws B.S B.F (k - 1) 2 :=
    (sectionPointAnalysis B.S B.F hsn (k - 1) 2 isSobolevExponent_two (pointwise_of_standing hk).2).1
  exact
    { sec := targetSec M B e
      mem := fun w => ⟨targetSec_compatible M B e basePt hchart hchart_holo htrans hJ w,
        (hup.choose_spec.2 w).1⟩
      inj := fun w hzero => by
        obtain ⟨C₁, hC₁, hbd⟩ := hdn
        have hForm : Form a (M.η w) := ((M.target (M.η w)).1 ⟨w, rfl⟩).1
        have h1 := (hbd (M.η w) hForm (hup.choose_spec.2 w).1).2.1
        have hsn_eq : sobolevNorm B.S (k - 1) 2 (targetSec M B e w) =
            sobolevNorm B.S (k - 1) 2 (targetSec M B e 0) := by
          refine Finset.sum_congr rfl fun b _ => Finset.sum_congr rfl fun j _ => ?_
          have hj : (fun y => targetSec M B e w b y j) =ᵐ[volume.restrict (B.S.core b)]
              (fun y => targetSec M B e 0 b y j) := by
            filter_upwards [hzero b] with y hy
            simp [congrFun hy j]
          exact (chartCalculus.1 (B.S.core b) (B.S.isOpen_core b) (k - 1) 2 isSobolevExponent_two _ _
            hj ((hup.choose_spec.2 w).1 b j)).2.2
        have hsn0 : sobolevNorm B.S (k - 1) 2 (targetSec M B e 0) ≤ 0 := by
          have h0 := (hup.choose_spec.2 0).2
          simpa using h0
        rw [← M.tnorm] at h1
        change ‖w‖ ≤ C₁ * sobolevNorm B.S (k - 1) 2 (targetSec M B e w) at h1
        rw [hsn_eq] at h1
        exact norm_le_zero_iff.mp (h1.trans (mul_nonpos_of_nonneg_of_nonpos hC₁.le hsn0))
      surj := fun s hs => by
        obtain ⟨val, _, hcompat, hcont, hae⟩ := exists_continuous_section_rep hlaws hs
        -- Construct `(0,1)`-form on chart `b` from `val b z`
        let ηChart : ∀ (b : A) (z : a.domain.curve.N),
            TangentSpace 𝓘(ℝ, ℂ) z →ₗ[ℝ] TangentSpace 𝓘(ℝ, V) (a.u (a.domain.curve.ν z)) :=
          fun b z =>
            { toFun := fun v =>
                let c := mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, PlaneCoord) (B.S.chart b) z v
                c 0 • e b z (val b z) - c 1 • J.ac.endo (a.u (a.domain.curve.ν z)) (e b z (val b z))
              map_add' := fun v₁ v₂ => by
                dsimp only
                rw [map_add]
                set c₁ : PlaneCoord := mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, PlaneCoord) (B.S.chart b) z v₁
                set c₂ : PlaneCoord := mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, PlaneCoord) (B.S.chart b) z v₂
                change (c₁ + c₂) 0 • _ - (c₁ + c₂) 1 • _ = _
                simp only [PiLp.add_apply, add_smul]; abel
              map_smul' := fun r v => by
                dsimp only [RingHom.id_apply]
                rw [_root_.map_smul]
                set c : PlaneCoord := mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, PlaneCoord) (B.S.chart b) z v
                change (r • c) 0 • _ - (r • c) 1 • _ = _
                simp only [PiLp.smul_apply, smul_eq_mul, mul_smul, smul_sub] }
        have hηChart_d0 : ∀ (b : A) (z : a.domain.curve.N), z ∈ (B.S.chart b).source →
            ηChart b z (chartD0 B b (B.S.chart b z)) = e b z (val b z) := by
          intro b z hz
          have hinv := (mfderiv_chart_inv B hchart b hz).2
          have hc : mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, PlaneCoord) (B.S.chart b) z (chartD0 B b (B.S.chart b z)) =
              planeDir 0 := by
            have h1 := DFunLike.congr_fun hinv (planeDir 0)
            simpa [chartD0, ContinuousLinearMap.comp_apply] using h1
          simp [ηChart, hc, planeDir]
        have hηChart_anti : ∀ (b : A) (z : a.domain.curve.N), z ∈ (B.S.chart b).source →
            ∀ v : TangentSpace 𝓘(ℝ, ℂ) z,
              ηChart b z (a.domain.curve.surface.j z v) =
                -J.ac.endo (a.u (a.domain.curve.ν z)) (ηChart b z v) := by
          intro b z hz v
          have hinv1 := (mfderiv_chart_inv B hchart b hz).1
          have hy : B.S.chart b z ∈ (B.S.chart b).target := (B.S.chart b).map_source hz
          set c := mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, PlaneCoord) (B.S.chart b) z v
          let d0 : TangentSpace 𝓘(ℝ, ℂ) z := chartD0 B b (B.S.chart b z)
          have hv_exp : v = c 0 • d0 + c 1 • a.domain.curve.surface.j z d0 := by
            have h1 : mfderiv 𝓘(ℝ, PlaneCoord) 𝓘(ℝ, ℂ) (B.S.chart b).symm (B.S.chart b z) c = v := by
              have := DFunLike.congr_fun hinv1 v
              simpa [c, ContinuousLinearMap.comp_apply] using this
            have h2 := mfderiv_symm_expand B basePt hchart_holo b hy c
            rw [h1, (B.S.chart b).left_inv hz] at h2
            exact h2
          have hJJ : ∀ u : TangentSpace 𝓘(ℝ, V) (a.u (a.domain.curve.ν z)),
              J.ac.endo (a.u (a.domain.curve.ν z)) (J.ac.endo (a.u (a.domain.curve.ν z)) u) = -u :=
            J.ac.sq (a.u (a.domain.curve.ν z))
          have hjv : a.domain.curve.surface.j z v =
              (-c 1) • d0 + c 0 • a.domain.curve.surface.j z d0 := by
            conv_lhs => rw [hv_exp]
            simp only [AN.NormalizingSurface.j_apply]
            let d0c : ℂ := d0
            change Complex.I * ((c 0 : ℂ) * d0c + (c 1 : ℂ) * (Complex.I * d0c)) =
              ((-c 1 : ℝ) : ℂ) * d0c + (c 0 : ℂ) * (Complex.I * d0c)
            push_cast
            ring_nf; rw [Complex.I_sq]; ring
          have hd1_val : ηChart b z (a.domain.curve.surface.j z d0) =
              -J.ac.endo (a.u (a.domain.curve.ν z)) (e b z (val b z)) := by
            have hinv2 := (mfderiv_chart_inv B hchart b hz).2
            have hd1 : a.domain.curve.surface.j z d0 = chartD1 B b (B.S.chart b z) := by
              have h1 := chartD1_eq_j_chartD0 B basePt hchart_holo b hy
              rw [(B.S.chart b).left_inv hz] at h1
              exact h1.symm
            have hc1 : mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, PlaneCoord) (B.S.chart b) z
                (chartD1 B b (B.S.chart b z)) = planeDir 1 := by
              have h1 := DFunLike.congr_fun hinv2 (planeDir 1)
              simpa [chartD1, ContinuousLinearMap.comp_apply] using h1
            rw [hd1]
            simp [ηChart, hc1, planeDir]
          rw [hjv, map_add, _root_.map_smul, _root_.map_smul, hηChart_d0 b z hz, hd1_val]
          conv_rhs => rw [hv_exp]
          rw [map_add, _root_.map_smul, _root_.map_smul, hηChart_d0 b z hz, hd1_val,
            map_add, _root_.map_smul, _root_.map_smul, map_neg, hJJ]
          simp only [neg_smul, smul_neg, neg_neg, neg_add]
          abel
        have hηChart_compat : ∀ (b₁ b₂ : A) (z : a.domain.curve.N),
            z ∈ (B.S.chart b₁).source → z ∈ (B.S.chart b₂).source →
            ∀ v, ηChart b₁ z v = ηChart b₂ z v := by
          intro b₁ b₂ z hz₁ hz₂ v
          have hy₁ : B.S.chart b₁ z ∈ (B.S.chart b₁).target := (B.S.chart b₁).map_source hz₁
          have hy₂ : B.S.chart b₂ z ∈ (B.S.chart b₂).target := (B.S.chart b₂).map_source hz₂
          have hinv1 := (mfderiv_chart_inv B hchart b₁ hz₁).1
          set c := mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, PlaneCoord) (B.S.chart b₁) z v
          let d0₁ : TangentSpace 𝓘(ℝ, ℂ) z := chartD0 B b₁ (B.S.chart b₁ z)
          have hv_exp : v = c 0 • d0₁ + c 1 • a.domain.curve.surface.j z d0₁ := by
            have h1 : mfderiv 𝓘(ℝ, PlaneCoord) 𝓘(ℝ, ℂ) (B.S.chart b₁).symm (B.S.chart b₁ z) c = v := by
              have := DFunLike.congr_fun hinv1 v
              simpa [c, ContinuousLinearMap.comp_apply] using this
            have h2 := mfderiv_symm_expand B basePt hchart_holo b₁ hy₁ c
            rw [h1, (B.S.chart b₁).left_inv hz₁] at h2
            exact h2
          have hagree_d0 : ηChart b₁ z d0₁ = ηChart b₂ z d0₁ := by
            change ηChart b₁ z (chartD0 B b₁ (B.S.chart b₁ z)) = _
            rw [hηChart_d0 b₁ z hz₁]
            set Φ := (B.S.chart b₁).symm ≫ B.S.chart b₂
            have hy_ov : B.S.chart b₁ z ∈ Φ.source :=
              ⟨hy₁, by change (B.S.chart b₁).symm (B.S.chart b₁ z) ∈ (B.S.chart b₂).source; rwa [(B.S.chart b₁).left_inv hz₁]⟩
            have hΦy : Φ (B.S.chart b₁ z) = B.S.chart b₂ z := by
              change B.S.chart b₂ ((B.S.chart b₁).symm (B.S.chart b₁ z)) = _; rw [(B.S.chart b₁).left_inv hz₁]
            have hmd_b₁ : MDifferentiableAt 𝓘(ℝ, PlaneCoord) 𝓘(ℝ, ℂ) (B.S.chart b₁).symm (B.S.chart b₁ z) :=
              ((hchart b₁).2.2.mdifferentiableOn (by simp)).mdifferentiableAt
                ((B.S.isOpen_target b₁).mem_nhds hy₁)
            have hmd_b₂ : MDifferentiableAt 𝓘(ℝ, ℂ) 𝓘(ℝ, PlaneCoord) (B.S.chart b₂) z :=
              ((hchart b₂).2.1.mdifferentiableOn (by simp)).mdifferentiableAt ((hchart b₂).1.mem_nhds hz₂)
            have hc_eq : mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, PlaneCoord) (B.S.chart b₂) z
                (chartD0 B b₁ (B.S.chart b₁ z)) = fderiv ℝ Φ (B.S.chart b₁ z) (planeDir 0) := by
              have hmd_b₂' : MDifferentiableAt 𝓘(ℝ, ℂ) 𝓘(ℝ, PlaneCoord) (B.S.chart b₂)
                  ((B.S.chart b₁).symm (B.S.chart b₁ z)) := by rwa [(B.S.chart b₁).left_inv hz₁]
              have hc := mfderiv_comp (I := 𝓘(ℝ, PlaneCoord)) (I' := 𝓘(ℝ, ℂ)) (I'' := 𝓘(ℝ, PlaneCoord))
                (B.S.chart b₁ z) hmd_b₂' hmd_b₁
              rw [(B.S.chart b₁).left_inv hz₁] at hc
              rw [← mfderiv_eq_fderiv]
              exact (DFunLike.congr_fun hc (planeDir 0)).symm
            simp only [ηChart, LinearMap.coe_mk, AddHom.coe_mk, d0₁, hc_eq]
            have hzo := B.zeroOne b₁ b₂ (B.S.chart b₁ z) hy_ov
            change ((fderiv ℝ Φ (B.S.chart b₁ z) (planeDir 0) 0) • (1 : Matrix _ _ ℝ) -
                (fderiv ℝ Φ (B.S.chart b₁ z) (planeDir 0) 1) • B.J.J b₂ (Φ (B.S.chart b₁ z))) *
              B.F.trans b₁ b₂ ((B.S.chart b₁).symm (B.S.chart b₁ z)) =
              B.T.trans b₁ b₂ ((B.S.chart b₁).symm (B.S.chart b₁ z)) at hzo
            rw [hΦy, (B.S.chart b₁).left_inv hz₁] at hzo
            have h1 := congrArg (fun M => e b₂ z (M.mulVec (val b₁ z))) hzo
            dsimp only at h1
            rw [htrans b₁ b₂ z hz₁ hz₂] at h1
            rw [← h1, ← Matrix.mulVec_mulVec, ← hcompat b₁ b₂ z hz₁ hz₂, Matrix.sub_mulVec,
              Matrix.smul_mulVec_assoc, Matrix.smul_mulVec_assoc, Matrix.one_mulVec,
              map_sub, _root_.map_smul, _root_.map_smul, hJ b₂ z hz₂]
          rw [hv_exp, map_add, map_add, _root_.map_smul, _root_.map_smul, _root_.map_smul, _root_.map_smul,
            hηChart_anti b₁ z hz₁, hηChart_anti b₂ z hz₂, hagree_d0]
        let η : NormalizedSections J a.domain a.u := fun z =>
          ηChart (Classical.choose (B.S.cover z)) z
        have hForm : Form a η := fun z =>
          ⟨⟨ηChart (Classical.choose (B.S.cover z)) z, rfl⟩,
            hηChart_anti _ z (Classical.choose_spec (B.S.cover z))⟩
        have hη_eq : ∀ b z, z ∈ (B.S.chart b).source →
            (e b z).symm (η z (chartD0 B b (B.S.chart b z))) = val b z := by
          intro b z hz
          have hb0 := Classical.choose_spec (B.S.cover z)
          change (e b z).symm (ηChart _ z (chartD0 B b (B.S.chart b z))) = val b z
          rw [hηChart_compat _ b z hb0 hz, hηChart_d0 b z hz, (e b z).symm_apply_apply]
        let vf : SectionFamily A (Fin (Module.finrank ℝ V)) :=
          fun b y => (e b ((B.S.chart b).symm y)).symm (η ((B.S.chart b).symm y) (chartD0 B b y))
        have hvf_eq : ∀ b, ∀ y ∈ (B.S.chart b).target,
            vf b y = val b ((B.S.chart b).symm y) := fun b y hy => by
          have hz := (B.S.chart b).map_target hy
          have h1 := hη_eq b ((B.S.chart b).symm y) hz
          rwa [(B.S.chart b).right_inv hy] at h1
        have hvf_ae : ∀ b, vf b =ᵐ[volume.restrict (B.S.core b)] s b := fun b =>
          Filter.EventuallyEq.trans
            (ae_restrict_of_forall_mem (B.S.isOpen_core b).measurableSet fun y hy =>
              hvf_eq b y ((B.S.relCompact_core b).2 (subset_closure hy)))
            (hae b)
        have hvf_sob : ∀ b, IsChartSobolevVec (B.S.core b) (k - 1) 2 (vf b) := fun b j =>
          (chartCalculus.1 (B.S.core b) (B.S.isOpen_core b) (k - 1) 2 isSobolevExponent_two
            (fun y => s b y j) (fun y => vf b y j)
            (by filter_upwards [(hvf_ae b).symm] with y hy; exact congrFun hy j) (hs.2 b j)).1
        have hvf_cont : ∀ b, ContinuousOn (vf b) (B.S.chart b).target := fun b =>
          (hcont b).congr (hvf_eq b)
        obtain ⟨_, _, hbd⟩ := hdn
        have hH_sob : ∀ l, M.H.sobolev (k - 1) 2 (M.H.target η l) := fun l ic j => by
          rw [ofReal_two]
          exact ⟨(hbd η hForm hvf_sob).1 l ic j, (hbd η hForm hvf_sob).2.2 hvf_cont l ic j⟩
        obtain ⟨w, hw⟩ := (M.target η).2 ⟨hForm, hH_sob⟩
        refine ⟨w, fun b => ?_⟩
        have hsec : targetSec M B e w b = vf b := by
          ext y j
          simp only [targetSec, LinearMap.coe_mk, AddHom.coe_mk, vf, hw]
        rw [hsec]
        exact hvf_ae b
      norm_equiv := by
        obtain ⟨C₂, hC₂, hup'⟩ := hup
        obtain ⟨C₁, hC₁, hdn'⟩ := hdn
        refine ⟨C₁⁻¹, C₂, inv_pos.mpr hC₁, hC₂, fun w => ⟨?_, (hup' w).2⟩⟩
        have hForm : Form a (M.η w) := ((M.target (M.η w)).1 ⟨w, rfl⟩).1
        have h1 := (hdn' (M.η w) hForm (hup' w).1).2.1
        rw [← M.tnorm] at h1
        rw [inv_mul_le_iff₀ hC₁]
        exact h1 }

end RealizeTarget

end ImplicitAtlas.Impl.Full.GW.AtlasRegularity.SmoothOrientChart.Banach.Sol.Core.NhdsIndex
end
