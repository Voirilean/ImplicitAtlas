import ImplicitAtlas.Impl.Full.GW.CokernelComparison.TargetDensity

/-!
# Local reconstruction and mollification of sections of `u^* TX` on the normalization `N`

Approximates any `SobolevDirection H k p v` on the normalization `N` by a smooth section
`s : ∀ z : N, TangentSpace 𝓘(ℝ, V) (a.u (ν z))` (before imposing node matching).
-/

noncomputable section

open scoped Manifold ContDiff ENNReal BigOperators Topology
open Set Filter MeasureTheory
open ImplicitAtlas.Full ImplicitAtlas.Full.EL ImplicitAtlas.Full.GW ImplicitAtlas.Full.GW.Vertical
open ImplicitAtlas.Full.GW.Vertical.Impl
open ImplicitAtlas.Full.EL.Impl.SobolevChartBanach
open ImplicitAtlas.Full.EL.Impl.SobolevChartCalculus
open ImplicitAtlas.Full.EL.Impl.SobolevSectionsBanach.Algebra
open ImplicitAtlas.Full.EL.Impl.SobolevChartEmbedding.Mollifier
open ImplicitAtlas.Impl.Full.GW.AtlasRegularity.Change.Up
open ImplicitAtlas.Impl.Full.GW.AtlasRegularity.Change.Down.Inclusion
open ImplicitAtlas.Impl.Full.GW.AtlasRegularity.Change.Down.ClosedRange

namespace ImplicitAtlas.Impl.Full.GW.CokernelComparison

variable {g n : ℕ} {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V]
  {X : Type} [TopologicalSpace X] [ChartedSpace V X] {W : ClosedSymplectic V X}
  {atlas : ThickeningAtlas} {J : TameJ W} {β : H₂ X}
  {ι : Type} [Fintype ι] {α : ι → ThickeningDatum g n atlas J}
  {a : ThickenedMap J β α}

/-- Reconstruct a section of `u^* TX` over `N` supported in chart `i` from its frame components. -/
def reconstructDir (H : Cover a) (i : Fin H.count) (g : Fin H.dim → PlaneCoord → ℝ) :
    ∀ z : a.domain.curve.N, TangentSpace 𝓘(ℝ, V) (a.u (a.domain.curve.ν z)) := by
  classical
  exact fun z =>
    if z ∈ (H.coord i).source ∧ H.coord i z ∈ H.core i then
      mfderiv 𝓘(ℝ, V) 𝓘(ℝ, V) (chartAt V (H.center i)).symm
        (chartAt V (H.center i) (a.u (a.domain.curve.ν z)))
        (H.frame.symm (fun j => g j (H.coord i z)))
    else 0

theorem reconstructDir_supp (H : Cover a) (i : Fin H.count) {K' : Set PlaneCoord}
    {g : Fin H.dim → PlaneCoord → ℝ} (hg : ∀ j, ∀ y ∉ K', g j y = 0)
    {z : a.domain.curve.N} (hz : z ∉ (H.coord i).symm '' K') :
    reconstructDir H i g z = 0 := by
  dsimp only [reconstructDir]
  split_ifs with h
  · have hy : H.coord i z ∉ K' := fun hm => hz ⟨H.coord i z, hm, (H.coord i).left_inv h.1⟩
    have h0 : (fun j => g j (H.coord i z)) = 0 := funext fun j => hg j _ hy
    rw [h0, map_zero, map_zero]
  · rfl

theorem components_reconstructDir (H : Cover a) (i : Fin H.count) (g : Fin H.dim → PlaneCoord → ℝ)
    {y : PlaneCoord} (hy : y ∈ H.core i) (j : Fin H.dim) :
    H.components (reconstructDir H i g) i j y = g j y := by
  haveI : IsManifold 𝓘(ℝ, V) ∞ X := W.symp.manifold
  haveI : IsManifold 𝓘(ℝ, V) 1 X := IsManifold.of_le (n := ∞) (mod_cast le_top)
  have hy_t : y ∈ (H.coord i).target := (H.compact i).2 (subset_closure hy)
  set z := (H.coord i).symm y
  have hz_s : z ∈ (H.coord i).source := (H.coord i).map_target hy_t
  have hzy : H.coord i z = y := (H.coord i).right_inv hy_t
  have hfit : a.u (a.domain.curve.ν z) ∈ (chartAt V (H.center i)).source :=
    H.fits i y (subset_closure hy)
  have hmd1 : MDifferentiableAt 𝓘(ℝ, V) 𝓘(ℝ, V) (chartAt V (H.center i)) (a.u (a.domain.curve.ν z)) :=
    ((mdifferentiable_chart (I := 𝓘(ℝ, V)) (H.center i)).1 _ hfit).mdifferentiableAt
      ((chartAt V (H.center i)).open_source.mem_nhds hfit)
  have hmd2 : MDifferentiableAt 𝓘(ℝ, V) 𝓘(ℝ, V) (chartAt V (H.center i)).symm
      ((chartAt V (H.center i)) (a.u (a.domain.curve.ν z))) :=
    ((mdifferentiable_chart (I := 𝓘(ℝ, V)) (H.center i)).2 _ ((chartAt V (H.center i)).map_source hfit)).mdifferentiableAt
      ((chartAt V (H.center i)).open_target.mem_nhds ((chartAt V (H.center i)).map_source hfit))
  have hev : (chartAt V (H.center i) ∘ (chartAt V (H.center i)).symm) =ᶠ[𝓝 ((chartAt V (H.center i)) (a.u (a.domain.curve.ν z)))] id :=
    Filter.eventually_of_mem ((chartAt V (H.center i)).open_target.mem_nhds ((chartAt V (H.center i)).map_source hfit))
      fun w hw => (chartAt V (H.center i)).right_inv hw
  have hcomp := mfderiv_comp ((chartAt V (H.center i)) (a.u (a.domain.curve.ν z)))
    (by rwa [(chartAt V (H.center i)).left_inv hfit]) hmd2
  rw [(chartAt V (H.center i)).left_inv hfit, hev.mfderiv_eq, mfderiv_id] at hcomp
  unfold Cover.components reconstructDir
  simp only [z, hz_s, hzy, hy, and_self, ↓reduceIte]
  have hid : (mfderiv 𝓘(ℝ, V) 𝓘(ℝ, V) (chartAt V (H.center i)) (a.u (a.domain.curve.ν z)))
      (mfderiv 𝓘(ℝ, V) 𝓘(ℝ, V) (chartAt V (H.center i)).symm
        (chartAt V (H.center i) (a.u (a.domain.curve.ν z)))
        (H.frame.symm (fun j' => g j' y))) = H.frame.symm (fun j' => g j' y) :=
    DFunLike.congr_fun hcomp.symm (H.frame.symm (fun j' => g j' y))
  rw [hid, H.frame.apply_symm_apply]

/-- Smoothness across all charts for a section on `N` compactly supported in chart `i`. -/
theorem smooth_sec_of_chart_supported (H : Cover a) (i : Fin H.count)
    {K' : Set PlaneCoord} (hK' : IsCompact K') (hK'c : K' ⊆ H.core i)
    {s : ∀ z : a.domain.curve.N, TangentSpace 𝓘(ℝ, V) (a.u (a.domain.curve.ν z))}
    (hs_supp : ∀ z, z ∉ (H.coord i).symm '' K' → s z = 0)
    (hs_cd : ∀ j, ContDiffOn ℝ ∞ (H.components s i j) (H.core i)) :
    ∀ i' j', ContDiffOn ℝ ∞ (H.components s i' j') (H.core i') := by
  haveI : IsManifold 𝓘(ℝ, ℂ) ∞ a.domain.curve.N := a.domain.curve.surface.smooth
  haveI : IsManifold 𝓘(ℝ, V) ∞ X := W.symp.manifold
  haveI : T2Space a.domain.curve.N := a.domain.curve.surface.hausdorff
  have hS_closed : IsClosed ((H.coord i).symm '' K') :=
    (hK'.image_of_continuousOn ((H.coord i).continuousOn_symm.mono
      (hK'c.trans (subset_closure.trans (H.compact i).2)))).isClosed
  intro i' j' y' hy'
  have hy'_D : y' ∈ chartDomain H i' := (core_relCompact_chartDomain H i').2 (subset_closure hy')
  set z' := (H.coord i').symm y'
  by_cases hz' : z' ∈ (H.coord i).symm '' K'
  · obtain ⟨y, hyK, hyz⟩ := hz'
    have hy_src : z' ∈ (H.coord i).source := by
      rw [← hyz]; exact (H.coord i).map_target ((H.compact i).2 (subset_closure (hK'c hyK)))
    have hy_eq : H.coord i z' = y := by
      rw [← hyz]; exact (H.coord i).right_inv ((H.compact i).2 (subset_closure (hK'c hyK)))
    have hy'_ov : y' ∈ overlapDomain H H i i' := ⟨hy'_D.1, hy_src, hy_eq ▸ hK'c hyK, hy'_D.2⟩
    have hfit : a.u (a.domain.curve.ν z') ∈ (chartAt V (H.center i)).source := by
      have h := H.fits i y (subset_closure (hK'c hyK)); rwa [hyz] at h
    let φ : PlaneCoord → PlaneCoord := fun u => H.coord i ((H.coord i').symm u)
    have hφ_cd : ContDiffAt ℝ ∞ φ y' := contMDiffAt_iff_contDiffAt.1 <|
      ((H.smooth i).contMDiffAt ((H.coord i).open_source.mem_nhds hy_src)).comp y'
        ((H.inv i').contMDiffAt ((H.coord i').open_target.mem_nhds hy'_D.1))
    let g_m : PlaneCoord → V := fun u => chartAt V (H.center i) (a.u (a.domain.curve.ν ((H.coord i').symm u)))
    have hg_cd : ContDiffAt ℝ ∞ g_m y' := contMDiffAt_iff_contDiffAt.1 <|
      ((contMDiffOn_chart (H := V) (x := H.center i)).contMDiffAt ((chartAt V (H.center i)).open_source.mem_nhds hfit)).comp y'
        (a.smooth.contMDiffAt.comp y' ((H.inv i').contMDiffAt ((H.coord i').open_target.mem_nhds hy'_D.1)))
    let T : V → V := (chartAt V (H.center i')) ∘ (chartAt V (H.center i)).symm
    have hA_cd : ContDiffAt ℝ ∞ (fun u => fderiv ℝ T (g_m u)) y' :=
      ((chartTrans_contDiffAt hfit hy'_D.2).fderiv_right le_rfl).comp y' hg_cd
    have hφy : φ y' ∈ H.core i := by
      change H.coord i z' ∈ H.core i; rw [hy_eq]; exact hK'c hyK
    let w : PlaneCoord → V := fun u => H.frame.symm (fun j => H.components s i j (φ u))
    have hw_cd : ContDiffAt ℝ ∞ w y' := H.frame.symm.contDiff.contDiffAt.comp y' <|
      contDiffAt_pi.2 fun j =>
        ContDiffAt.comp (g := H.components s i j) y'
          ((hs_cd j).contDiffAt ((H.isOpen i).mem_nhds hφy)) hφ_cd
    have hprod : ContDiffAt ℝ ∞ (fun u => H.frame (fderiv ℝ T (g_m u) (w u)) j') y' :=
      (contDiffAt_pi.1 (H.frame.contDiff.contDiffAt.comp y' (hA_cd.clm_apply hw_cd))) j'
    refine (hprod.congr_of_eventuallyEq ?_).contDiffWithinAt
    filter_upwards [(isOpen_overlapDomain H H i i').mem_nhds hy'_ov] with u hu
    have hfit_u : a.u (a.domain.curve.ν ((H.coord i').symm u)) ∈ (chartAt V (H.center i)).source := by
      have h := H.fits i (H.coord i ((H.coord i').symm u)) (subset_closure hu.2.2.1)
      rwa [(H.coord i).left_inv hu.2.1] at h
    have hw_eq : w u = mfderiv 𝓘(ℝ, V) 𝓘(ℝ, V) (chartAt V (H.center i))
        (a.u (a.domain.curve.ν ((H.coord i').symm u))) (s ((H.coord i').symm u)) := by
      dsimp only [w, Cover.components, φ]; rw [(H.coord i).left_inv hu.2.1]; exact H.frame.symm_apply_apply _
    dsimp only [Cover.components]
    rw [hw_eq, ← mfderiv_chartAt_eq_fderiv_trans hfit_u hu.2.2.2 (s ((H.coord i').symm u))]
  · have hopen : IsOpen ((H.coord i').target ∩ (H.coord i').symm ⁻¹' ((H.coord i).symm '' K')ᶜ) :=
      (H.coord i').continuousOn_symm.isOpen_inter_preimage (H.coord i').open_target hS_closed.isOpen_compl
    refine (contDiffAt_const (c := (0 : ℝ))).congr_of_eventuallyEq ?_ |>.contDiffWithinAt
    filter_upwards [hopen.mem_nhds ⟨hy'_D.1, hz'⟩] with u hu
    simp only [Cover.components, hs_supp _ hu.2, map_zero, Pi.zero_apply]

end ImplicitAtlas.Impl.Full.GW.CokernelComparison

end
