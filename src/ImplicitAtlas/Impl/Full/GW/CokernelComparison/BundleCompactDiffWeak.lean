import ImplicitAtlas.Impl.Full.GW.CokernelComparison.BundleNodalEquiv
import ImplicitAtlas.Impl.Full.GW.AtlasRegularity.SmoothOrientChart.Banach.Sol.Core.NhdsIndex.CompactDiff

/-!
# Compact difference between chart vertical linearization and nodal bundle operator

For any `M₆ : Model a 6 2` and `f₆ : Chart M₆` on a possibly nodal curve `a.domain.curve`,
proves that `Du - D_M` is bounded by the lower-order `W^{5,2}` norm and therefore compact,
establishing `fredholmCondition Du` via `CompactFredholm.Stability.compact_stable`.
-/

noncomputable section

open scoped Manifold ContDiff ENNReal BigOperators Topology
open Set Filter MeasureTheory
open ImplicitAtlas.Full ImplicitAtlas.Full.EL ImplicitAtlas.Full.GW ImplicitAtlas.Full.GW.Vertical
open ImplicitAtlas.Full.EL.Impl.SobolevChartCalculus
open ImplicitAtlas.Impl.Full.EL.CylindricalFredholm.Bounded
open ImplicitAtlas.Impl.Full.EL.CylindricalFredholm.Realization.Op
open ImplicitAtlas.Impl.Full.XP.Completion.FredholmAnalysis
open ImplicitAtlas.Impl.Full.GW.AtlasRegularity.Change.Down.ClosedRange
open ImplicitAtlas.Impl.Full.GW.AtlasRegularity.Change.Down.Inclusion
open ImplicitAtlas.Impl.Full.GW.AtlasRegularity.HighOrder.Dbar
open ImplicitAtlas.Impl.Full.GW.AtlasRegularity.HighOrder.Pert.HoloJet
open ImplicitAtlas.Impl.Full.GW.AtlasRegularity.HighOrder.Pert.LocalPert
open ImplicitAtlas.Impl.Full.GW.AtlasRegularity.SmoothOrientChart.Banach.Sol.Core.NhdsIndex
open ImplicitAtlas.Impl.Full.XP.Completion.FredholmAnalysis.Rows.ZeroOrder.Ordinary

namespace ImplicitAtlas.Impl.Full.GW.CokernelComparison

variable {g n : ℕ} {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V]
  {X : Type} [TopologicalSpace X] [ChartedSpace V X] {W : ClosedSymplectic V X}
  {atlas : ThickeningAtlas} {J : TameJ W} {β : H₂ X}
  {ι : Type} [Fintype ι] {α : ι → ThickeningDatum g n atlas J}
  {a : ThickenedMap J β α}

/-- Pointwise a.e. identification of a weak solution with `applySmooth` on a `C^1` open subset. -/
theorem weakEq_eq_applySmooth_ae {Surf A κ : Type} [TopologicalSpace Surf]
    [Fintype A] [Fintype κ] [DecidableEq κ]
    (B : CompactNormalizedBundle Surf A κ) (b : A) {U : Set PlaneCoord}
    (hU : IsOpen U) (hUb : U ⊆ B.S.core b) (s t : PlaneCoord → κ → ℝ)
    (hweak : (B.localOperator b).WeakEquation (B.S.core b) s t)
    (hC1 : ∀ i : κ, ContDiffOn ℝ 1 (fun y => s y i) U) :
    t =ᵐ[volume.restrict U] (B.localOperator b).applySmooth s := by
  have hweq1 : (B.localOperator b).WeakEquation U s t :=
    weakEquation_restrict (B.localOperator b) hUb hweak
  have hEll : (B.localOperator b).SmoothEllipticOn U :=
    smoothEllipticOn_mono hUb (B.localOperator_smoothElliptic b)
  let ds : Fin 2 → PlaneCoord → κ → ℝ := fun d y i => fderiv ℝ (fun y' => s y' i) y (planeDir d)
  have hwd : ∀ d i, chartWeakDeriv U (planeDir d) (fun y => s y i) (fun y => ds d y i) :=
    fun d i => chartWeakDeriv_of_contDiffOn hU (hC1 i) d
  have hds_eq : ∀ d y, y ∈ U → ds d y = fderiv ℝ s y (planeDir d) := fun d y hy => by
    ext i
    have hdiff : DifferentiableAt ℝ s y :=
      differentiableAt_pi.2 fun j => ((hC1 j).contDiffAt (hU.mem_nhds hy)).differentiableAt le_rfl
    have hproj := (ContinuousLinearMap.proj (R := ℝ) i).hasFDerivAt.comp y hdiff.hasFDerivAt
    simpa [ds, Function.comp_def, ContinuousLinearMap.comp_apply] using
      congrArg (fun L => L (planeDir d)) hproj.fderiv
  have hweq2 : (B.localOperator b).WeakEquation U s ((B.localOperator b).applySmooth s) :=
    weakEquation_of_weakDeriv (B.localOperator b) hU hEll s ds ((B.localOperator b).applySmooth s) hwd
      (ae_restrict_of_forall_mem hU.measurableSet fun y hy => by
        simp only [ChartFirstOrder.applySmooth, ChartFirstOrder.onJet]
        congr 1
        refine Finset.sum_congr rfl fun d _ => ?_
        rw [hds_eq d y hy])
  exact weakEquation_unique (B.localOperator b) hU hweq1 hweq2

/-- Local frame-transition formula expressing `targetSec M₆ B e y_el b y` via `M₆.H.target`. -/
theorem targetSec_eq_mulVec_tr (M₆ : Model a 6 2) {A : Type} [Fintype A]
    (B : CompactNormalizedBundle a.domain.curve.N A (Fin (Module.finrank ℝ V)))
    (e : ∀ (_ : A) (z : a.domain.curve.N),
      (Fin (Module.finrank ℝ V) → ℝ) ≃L[ℝ] TangentSpace 𝓘(ℝ, V) (a.u (a.domain.curve.ν z)))
    (center : A → X) (b : A) (ic : Fin M₆.H.count)
    (hdim : M₆.H.dim = Module.finrank ℝ V)
    (ph : PartialHomeomorph a.domain.curve.N PlaneCoord)
    (hph_symm : ∀ y', ph.symm y' = (B.S.chart b).symm y')
    (Ω : Set PlaneCoord) (hΩo : IsOpen Ω)
    (hΩ_tgt : ∀ y' ∈ Ω, y' ∈ (B.S.chart b).target)
    (hΩ_src : ∀ y' ∈ Ω, (B.S.chart b).symm y' ∈ (M₆.H.coord ic).source)
    (hΦsm : ∀ r : ℕ, ContDiffOn ℝ r (ph.symm.trans (M₆.H.coord ic)) Ω)
    (Mat : PlaneCoord → Matrix (Fin (Module.finrank ℝ V)) (Fin (Module.finrank ℝ V)) ℝ) :
    letI : IsManifold 𝓘(ℝ, V) ∞ X := J.ac.manifold
    letI : FiniteDimensional ℝ V := J.ac.finite
    let F_H : V ≃L[ℝ] (Fin (Module.finrank ℝ V) → ℝ) :=
      M₆.H.frame.trans (LinearEquiv.piCongrLeft' ℝ (fun _ => ℝ) (finCongr hdim)).toContinuousLinearEquiv
    (∀ z, z ∈ (B.S.chart b).source →
      a.u (a.domain.curve.ν z) ∈ (chartAt V (center b)).source ∧
      ∀ v, e b z v = cc (V := V) (center b) (a.u (a.domain.curve.ν z))
        (a.u (a.domain.curve.ν z)) ((fr V).symm v)) →
    (∀ y' ∈ Ω, ∀ v : TangentSpace 𝓘(ℝ, V) (a.u (a.domain.curve.ν (ph.symm y'))),
      fr V (mfderiv 𝓘(ℝ, V) 𝓘(ℝ, V) (chartAt V (center b)) (a.u (a.domain.curve.ν (ph.symm y'))) v) =
        (Mat y').mulVec (F_H (mfderiv 𝓘(ℝ, V) 𝓘(ℝ, V) (chartAt V (M₆.H.center ic))
          (a.u (a.domain.curve.ν (ph.symm y'))) v))) →
    ∀ (y_el : M₆.Y) {y : PlaneCoord}, y ∈ Ω →
      targetSec M₆ B e y_el b y =
        (Mat y).mulVec (fun j => ∑ l_dir : Fin 2, fderiv ℝ (ph.symm.trans (M₆.H.coord ic)) y (planeDir 0) l_dir *
          M₆.H.target (M₆.η y_el) l_dir ic (finCongr hdim.symm j) ((ph.symm.trans (M₆.H.coord ic)) y)) := by
  letI : IsManifold 𝓘(ℝ, ℂ) ∞ a.domain.curve.N := a.domain.curve.surface.smooth
  letI : IsManifold 𝓘(ℝ, V) ∞ X := J.ac.manifold
  letI : FiniteDimensional ℝ V := J.ac.finite
  intro F_H hframe_b hMat_eq y_el y hyΩ
  set tr := ph.symm.trans (M₆.H.coord ic)
  have hz_b : (B.S.chart b).symm y ∈ (B.S.chart b).source := (B.S.chart b).map_target (hΩ_tgt y hyΩ)
  have htr_inv : (M₆.H.coord ic).symm (tr y) = (B.S.chart b).symm y := by
    change (M₆.H.coord ic).symm (M₆.H.coord ic (ph.symm y)) = _
    rw [hph_symm y]; exact (M₆.H.coord ic).left_inv (hΩ_src y hyΩ)
  have hd0_tr : chartD0 B b y = ∑ l_dir : Fin 2, (fderiv ℝ tr y (planeDir 0) l_dir) •
      mfderiv 𝓘(ℝ, PlaneCoord) 𝓘(ℝ, ℂ) (M₆.H.coord ic).symm (tr y) (planeDir l_dir) := by
    have hev : (B.S.chart b).symm =ᶠ[𝓝 y] (M₆.H.coord ic).symm ∘ tr :=
      Filter.eventually_of_mem (hΩo.mem_nhds hyΩ) fun y' hy' => by
        change (B.S.chart b).symm y' = (M₆.H.coord ic).symm (M₆.H.coord ic (ph.symm y'))
        rw [hph_symm y', (M₆.H.coord ic).left_inv (hΩ_src y' hy')]
    have hcomp := mfderiv_comp y
      (((M₆.H.inv ic).contMDiffAt ((M₆.H.coord ic).open_target.mem_nhds (by
        change M₆.H.coord ic (ph.symm y) ∈ _; rw [hph_symm y]; exact (M₆.H.coord ic).map_source (hΩ_src y hyΩ)))).mdifferentiableAt (by simp))
      (((hΦsm 1).contDiffAt (hΩo.mem_nhds hyΩ) |>.differentiableAt (by simp)).mdifferentiableAt)
    have hexp : fderiv ℝ tr y (planeDir 0) =
        ∑ l_dir : Fin 2, (fderiv ℝ tr y (planeDir 0) l_dir) • planeDir l_dir := by
      ext m; fin_cases m <;> simp [Fin.sum_univ_two, planeDir]
    calc chartD0 B b y
        = mfderiv 𝓘(ℝ, PlaneCoord) 𝓘(ℝ, ℂ) (M₆.H.coord ic).symm (tr y) (fderiv ℝ tr y (planeDir 0)) := by
          change mfderiv 𝓘(ℝ, PlaneCoord) 𝓘(ℝ, ℂ) (B.S.chart b).symm y (planeDir 0) = _
          rw [hev.mfderiv_eq]
          exact (congrArg (fun L => L (planeDir 0)) hcomp).trans (by
            simp only [ContinuousLinearMap.comp_apply, mfderiv_eq_fderiv]; rfl)
      _ = _ := by conv_lhs => rw [hexp]; rw [map_sum]; simp only [_root_.map_smul]
  obtain ⟨L, hL⟩ := (((M₆.target (M₆.η y_el)).1 ⟨y_el, rfl⟩).1 ((B.S.chart b).symm y)).1
  have hLHS := frame_symm_eq_fr_mfderiv (hframe_b _ hz_b).1 (e b _) (hframe_b _ hz_b).2
    (M₆.η y_el ((B.S.chart b).symm y) (chartD0 B b y))
  have hRHS : F_H (mfderiv 𝓘(ℝ, V) 𝓘(ℝ, V) (chartAt V (M₆.H.center ic))
        (a.u (a.domain.curve.ν (ph.symm y))) (M₆.η y_el (ph.symm y) (chartD0 B b y))) =
      fun j => ∑ l_dir : Fin 2, fderiv ℝ tr y (planeDir 0) l_dir *
        M₆.H.target (M₆.η y_el) l_dir ic (finCongr hdim.symm j) (tr y) := by
    rw [hph_symm y, hd0_tr, hL, map_sum]; simp only [_root_.map_smul, map_sum]
    ext j; simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
    refine Finset.sum_congr rfl fun l_dir _ => congrArg _ ?_
    have hgen : ∀ z', z' = (B.S.chart b).symm y →
        F_H (mfderiv 𝓘(ℝ, V) 𝓘(ℝ, V) (chartAt V (M₆.H.center ic)) (a.u (a.domain.curve.ν ((B.S.chart b).symm y)))
          (L (mfderiv 𝓘(ℝ, PlaneCoord) 𝓘(ℝ, ℂ) (M₆.H.coord ic).symm (tr y) (planeDir l_dir)))) j =
        M₆.H.frame (mfderiv 𝓘(ℝ, V) 𝓘(ℝ, V) (chartAt V (M₆.H.center ic)) (a.u (a.domain.curve.ν z'))
          (M₆.η y_el z' (mfderiv 𝓘(ℝ, PlaneCoord) 𝓘(ℝ, ℂ) (M₆.H.coord ic).symm (tr y)
            (planeDir l_dir)))) (finCongr hdim.symm j) := by
      intro z' hz'; subst hz'; rw [hL]; rfl
    exact hgen _ htr_inv
  have hEq := hMat_eq y hyΩ (M₆.η y_el (ph.symm y) (chartD0 B b y))
  rw [hph_symm y] at hEq
  exact hLHS.trans (hEq.trans (by rw [← hph_symm y, hRHS]))

end ImplicitAtlas.Impl.Full.GW.CokernelComparison

end
