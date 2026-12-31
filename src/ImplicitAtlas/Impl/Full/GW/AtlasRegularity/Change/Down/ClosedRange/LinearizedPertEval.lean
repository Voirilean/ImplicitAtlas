import ImplicitAtlas.Impl.Full.GW.AtlasRegularity.HighOrder.Lift.VarySmooth
import ImplicitAtlas.Impl.Full.GW.AtlasRegularity.HighOrder.Lift.MovingIntersections
import ImplicitAtlas.Impl.Full.GW.AtlasRegularity.HighOrder.Pert.LocalPert

/-!
Pointwise evaluation and tangent-bundle chart helpers for the linearized perturbation operator:
1. `exists_exp_open_one`: open neighborhood of the zero section on which `c.exp` is `C^1`.
2. `pointwise_eval_bound`: pointwise bound `‖M.ξ u (ν z)‖ ≤ C * M.H.norm (k - 1) p (M.H.source (M.ξ u))`.
3. `tbC_fn_eq`: chart-trivialization identification for the differential of a moving lift `Ψ_i`.
-/

noncomputable section

open scoped Manifold ContDiff ENNReal Topology BigOperators
open Set Filter Metric
open ImplicitAtlas.Full ImplicitAtlas.Full.EL ImplicitAtlas.Full.GW ImplicitAtlas.Full.GW.Vertical
open ImplicitAtlas.Impl.Full.GW.AtlasRegularity.HighOrder.Lift
open ImplicitAtlas.Impl.Full.GW.AtlasRegularity.HighOrder.Pert.LocalPert

namespace ImplicitAtlas.Impl.Full.GW.AtlasRegularity.Change.Down.ClosedRange

section LinearizedPertEval

variable {g n : ℕ} {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V]
  {X : Type} [TopologicalSpace X] [ChartedSpace V X] {W : ClosedSymplectic V X}
  {atlas : ThickeningAtlas} {J : TameJ W} {β : H₂ X}
  {ι : Type} [Fintype ι] {α : ι → ThickeningDatum g n atlas J}
  {a : ThickenedMap J β α} {k : ℕ} {p : ℝ}

/-- Open neighborhood of the zero section on which `c.exp` is `C^1`. -/
theorem exists_exp_open_one (M : Model a k p) (c : Coordinates M) :
    letI := J.ac.manifold
    ∃ O : Set (TangentBundle 𝓘(ℝ, V) X), IsOpen O ∧
      (∀ x : X, (⟨x, 0⟩ : TangentBundle 𝓘(ℝ, V) X) ∈ O) ∧
      ContMDiffOn 𝓘(ℝ, V).tangent 𝓘(ℝ, V) (1 : ℕ)
        (fun t : TangentBundle 𝓘(ℝ, V) X => c.exp t.1 t.2) O := by
  letI : IsManifold 𝓘(ℝ, V) ∞ X := J.ac.manifold
  have hloc : ∀ x : X, ∃ U : Set (TangentBundle 𝓘(ℝ, V) X), IsOpen U ∧
      (⟨x, 0⟩ : TangentBundle 𝓘(ℝ, V) X) ∈ U ∧
      ContMDiffOn 𝓘(ℝ, V).tangent 𝓘(ℝ, V) (1 : ℕ)
        (fun t : TangentBundle 𝓘(ℝ, V) X => c.exp t.1 t.2) U := fun x => by
    let f : TangentBundle 𝓘(ℝ, V) X → X := fun t => c.exp t.1 t.2
    let p₀ : TangentBundle 𝓘(ℝ, V) X := ⟨x, 0⟩
    have h1 : ContMDiffAt 𝓘(ℝ, V).tangent 𝓘(ℝ, V) (1 : ℕ) f p₀ :=
      (c.smooth x).of_le (mod_cast le_top)
    let eT := extChartAt 𝓘(ℝ, V).tangent p₀
    let eX := extChartAt 𝓘(ℝ, V) (f p₀)
    have hcd : ContDiffAt ℝ (1 : ℕ) (eX ∘ f ∘ eT.symm) (eT p₀) := by
      have h := (contMDiffAt_iff.1 h1).2
      have hr : range (𝓘(ℝ, V).tangent) = univ := by
        ext ⟨a, b⟩; exact ⟨fun _ => mem_univ _, fun _ => ⟨(a, b), rfl⟩⟩
      rwa [hr, contDiffWithinAt_univ] at h
    obtain ⟨W, hW_sub, hW_open, hW_mem⟩ :=
      _root_.mem_nhds_iff.1 (hcd.eventually (by simp : ((1 : ℕ) : WithTop ℕ∞) ≠ ∞))
    obtain ⟨V₀, hV₀_sub, hV₀_open, hp₀V₀⟩ :=
      mem_nhds_iff.1 (h1.continuousAt.preimage_mem_nhds
        ((isOpen_extChartAt_source (I := 𝓘(ℝ, V)) (f p₀)).mem_nhds (mem_extChartAt_source _)))
    let U : Set (TangentBundle 𝓘(ℝ, V) X) := V₀ ∩ (eT.source ∩ eT ⁻¹' W)
    have hU_open : IsOpen U :=
      hV₀_open.inter ((continuousOn_extChartAt (I := 𝓘(ℝ, V).tangent) p₀).isOpen_inter_preimage
        (isOpen_extChartAt_source (I := 𝓘(ℝ, V).tangent) p₀) hW_open)
    have hp₀U : p₀ ∈ U := ⟨hp₀V₀, mem_extChartAt_source _, hW_mem⟩
    refine ⟨U, hU_open, hp₀U, fun q hq => ?_⟩
    have hq_eT : ContMDiffAt 𝓘(ℝ, V).tangent 𝓘(ℝ, V × V) (1 : ℕ) eT q := by
      have hsrc : q ∈ (chartAt (ModelProd V V) p₀).source := by
        simpa [eT, extChartAt_source] using hq.2.1
      exact ((contMDiffOn_extChartAt (I := 𝓘(ℝ, V).tangent) (n := ∞) (x := p₀)).of_le
        (mod_cast le_top)).contMDiffAt ((chartAt (ModelProd V V) p₀).open_source.mem_nhds hsrc)
    have hq_mid : ContMDiffAt 𝓘(ℝ, V × V) 𝓘(ℝ, V) (1 : ℕ) (eX ∘ f ∘ eT.symm) (eT q) :=
      contMDiffAt_iff_contDiffAt.2 (hW_sub hq.2.2)
    have hq_eX : ContMDiffAt 𝓘(ℝ, V) 𝓘(ℝ, V) (1 : ℕ) eX.symm (eX (f q)) := by
      have hfq : f q ∈ eX.source := hV₀_sub hq.1
      have htarget : eX (f q) ∈ eX.target := eX.map_source hfq
      have hopen : IsOpen eX.target := by
        simpa [eX] using (chartAt V (f p₀)).open_target
      exact ((contMDiffOn_extChartAt_symm (I := 𝓘(ℝ, V)) (n := ∞) (x := f p₀)).of_le
        (mod_cast le_top)).contMDiffAt (hopen.mem_nhds htarget)
    have hq_eX' : ContMDiffAt 𝓘(ℝ, V) 𝓘(ℝ, V) (1 : ℕ) eX.symm ((eX ∘ f ∘ eT.symm) (eT q)) := by
      simpa [Function.comp_apply, eT.left_inv hq.2.1] using hq_eX
    have hcomp : ContMDiffAt 𝓘(ℝ, V).tangent 𝓘(ℝ, V) (1 : ℕ)
        (eX.symm ∘ (eX ∘ f ∘ eT.symm) ∘ eT) q :=
      hq_eX'.comp q (hq_mid.comp q hq_eT)
    have hev : f =ᶠ[𝓝 q] (eX.symm ∘ (eX ∘ f ∘ eT.symm) ∘ eT) :=
      Filter.eventually_of_mem (hU_open.mem_nhds hq) fun r hr => by
        simp only [Function.comp_apply, eT.left_inv hr.2.1, eX.left_inv (hV₀_sub hr.1)]
    exact (hcomp.congr_of_eventuallyEq hev).contMDiffWithinAt
  choose U hU_open hxU hU_sm using hloc
  refine ⟨⋃ x : X, U x, isOpen_iUnion hU_open, fun x => mem_iUnion.2 ⟨x, hxU x⟩, fun q hq => ?_⟩
  obtain ⟨x, hx⟩ := mem_iUnion.1 hq
  exact ((hU_sm x).contMDiffAt ((hU_open x).mem_nhds hx)).contMDiffWithinAt

/-- Pointwise evaluation of `M.ξ u` at `ν z` is bounded by the `W^{k-1,p}` norm of `M.ξ u`. -/
theorem pointwise_eval_bound (M : Model a k p) (z : a.domain.curve.N) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ u : M.U,
      ‖id (α := V) (M.ξ u (a.domain.curve.ν z))‖ ≤
        C * M.H.norm (k - 1) p (M.H.source (M.ξ u)) := by
  letI : IsManifold 𝓘(ℝ, V) ∞ X := J.ac.manifold
  letI : IsManifold 𝓘(ℝ, V) 1 X := IsManifold.of_le (n := ∞) (by simp)
  obtain ⟨ic, hz_src, hy_core⟩ := M.H.covers z
  set y₀ : PlaneCoord := M.H.coord ic z
  set x₀ : X := a.u (a.domain.curve.ν z)
  have hy₀_symm : (M.H.coord ic).symm y₀ = z := (M.H.coord ic).left_inv hz_src
  have hx₀_src : x₀ ∈ (chartAt V (M.H.center ic)).source := by
    have := M.H.fits ic y₀ (subset_closure hy_core)
    rwa [hy₀_symm] at this
  obtain ⟨ρ, hρ, hsub⟩ := Metric.isOpen_iff.1 (M.H.isOpen ic) y₀ hy_core
  set ε := ρ / 2
  have hε : 0 < ε := half_pos hρ
  have hcl_sub : closedBall y₀ ε ⊆ M.H.core ic := (closedBall_subset_ball (half_lt_self hρ)).trans hsub
  have hrc : IsChartRelCompact (ball y₀ ε) (M.H.core ic) :=
    ⟨(isCompact_closedBall y₀ ε).of_isClosed_subset isClosed_closure closure_ball_subset_closedBall,
      closure_ball_subset_closedBall.trans hcl_sub⟩
  obtain ⟨C_emb, hC_emb, hEst⟩ :=
    EL.Impl.SobolevChartEmbedding.InteriorEstimate.interiorChartEstimate
      (M.H.core ic) (M.H.isOpen ic) (k - 1) 0 (ENNReal.ofReal p) (Coords.sobolevExponent M)
      (pointwise_pred M) (ball y₀ ε) isOpen_ball hrc
  let L_inv : (Fin M.H.dim → ℝ) →L[ℝ] V :=
    (mfderiv 𝓘(ℝ, V) 𝓘(ℝ, V) (chartAt V (M.H.center ic)).symm ((chartAt V (M.H.center ic)) x₀)).comp
      M.H.frame.symm.toContinuousLinearMap
  have hmd1 : MDifferentiableAt 𝓘(ℝ, V) 𝓘(ℝ, V) (chartAt V (M.H.center ic)) x₀ :=
    ((mdifferentiable_chart (I := 𝓘(ℝ, V)) (M.H.center ic)).1 x₀ hx₀_src).mdifferentiableAt
      ((chartAt V (M.H.center ic)).open_source.mem_nhds hx₀_src)
  have hmd2 : MDifferentiableAt 𝓘(ℝ, V) 𝓘(ℝ, V) (chartAt V (M.H.center ic)).symm
      ((chartAt V (M.H.center ic)) x₀) :=
    ((mdifferentiable_chart (I := 𝓘(ℝ, V)) (M.H.center ic)).2 _
      ((chartAt V (M.H.center ic)).map_source hx₀_src)).mdifferentiableAt
      ((chartAt V (M.H.center ic)).open_target.mem_nhds
        ((chartAt V (M.H.center ic)).map_source hx₀_src))
  have hinv_id : (mfderiv 𝓘(ℝ, V) 𝓘(ℝ, V) (chartAt V (M.H.center ic)).symm
        ((chartAt V (M.H.center ic)) x₀)).comp
      (mfderiv 𝓘(ℝ, V) 𝓘(ℝ, V) (chartAt V (M.H.center ic)) x₀) = ContinuousLinearMap.id ℝ V := by
    have hcomp := mfderiv_comp x₀ hmd2 hmd1
    have hev : ((chartAt V (M.H.center ic)).symm ∘ chartAt V (M.H.center ic)) =ᶠ[𝓝 x₀] id :=
      Filter.eventually_of_mem ((chartAt V (M.H.center ic)).open_source.mem_nhds hx₀_src)
        fun w hw => (chartAt V (M.H.center ic)).left_inv hw
    rw [← hcomp, hev.mfderiv_eq, mfderiv_id]; rfl
  have hnn : ∀ (i' : Fin M.H.count) (F : PlaneCoord → ℝ),
      0 ≤ chartSobolevNorm (M.H.core i') (k - 1) (ENNReal.ofReal p) F := fun _ _ => by
    unfold chartSobolevNorm; exact ENNReal.toReal_nonneg
  refine ⟨‖L_inv‖ * C_emb, mul_nonneg (norm_nonneg _) hC_emb.le, fun u => ?_⟩
  have hrec : L_inv (fun j => M.H.source (M.ξ u) ic j y₀) =
      id (α := V) (M.ξ u (a.domain.curve.ν z)) := by
    have hsrc_eq : (fun j => M.H.source (M.ξ u) ic j y₀) =
        M.H.frame (mfderiv 𝓘(ℝ, V) 𝓘(ℝ, V) (chartAt V (M.H.center ic)) x₀
          (M.ξ u (a.domain.curve.ν z))) := by
      funext j
      exact congrArg (fun z' => M.H.frame (mfderiv 𝓘(ℝ, V) 𝓘(ℝ, V) (chartAt V (M.H.center ic))
        (a.u (a.domain.curve.ν z')) (M.ξ u (a.domain.curve.ν z'))) j) hy₀_symm
    rw [hsrc_eq]
    change (mfderiv 𝓘(ℝ, V) 𝓘(ℝ, V) (chartAt V (M.H.center ic)).symm
      ((chartAt V (M.H.center ic)) x₀))
      (M.H.frame.symm (M.H.frame ((mfderiv 𝓘(ℝ, V) 𝓘(ℝ, V) (chartAt V (M.H.center ic)) x₀)
        (M.ξ u (a.domain.curve.ν z))))) = id (α := V) (M.ξ u (a.domain.curve.ν z))
    rw [M.H.frame.symm_apply_apply]
    exact DFunLike.congr_fun hinv_id (id (α := V) (M.ξ u (a.domain.curve.ν z)))
  have hcomp_le : ‖fun j => M.H.source (M.ξ u) ic j y₀‖ ≤
      C_emb * M.H.norm (k - 1) p (M.H.source (M.ξ u)) := by
    rw [pi_norm_le_iff_of_nonneg (mul_nonneg hC_emb.le (by
      unfold Cover.norm
      exact Finset.sum_nonneg fun i' _ => Finset.sum_nonneg fun j' _ => hnn i' _))]
    intro j
    have hs := (M.source (M.ξ u)).1 ⟨u, rfl⟩ ic j
    have hs_pred := (isChartSobolev_pred (M.H.isOpen ic) (Coords.sobolevExponent M) hs.1).1
    have hc0 : ContDiffOn ℝ (0 : ℕ) (M.H.source (M.ξ u) ic j) (M.H.core ic) := by
      exact_mod_cast contDiffOn_zero.2 hs.2
    have hb := (hEst _ hs_pred hc0 y₀ (subset_closure (mem_ball_self hε))).1
    have hle_sum : chartSobolevNorm (M.H.core ic) (k - 1) (ENNReal.ofReal p)
        (M.H.source (M.ξ u) ic j) ≤ M.H.norm (k - 1) p (M.H.source (M.ξ u)) := by
      unfold Cover.norm
      calc chartSobolevNorm (M.H.core ic) (k - 1) (ENNReal.ofReal p) (M.H.source (M.ξ u) ic j)
          ≤ ∑ j' : Fin M.H.dim, chartSobolevNorm (M.H.core ic) (k - 1) (ENNReal.ofReal p)
              (M.H.source (M.ξ u) ic j') :=
            Finset.single_le_sum (fun _ _ => hnn ic _) (Finset.mem_univ j)
        _ ≤ ∑ i' : Fin M.H.count, ∑ j' : Fin M.H.dim,
              chartSobolevNorm (M.H.core i') (k - 1) (ENNReal.ofReal p)
                (M.H.source (M.ξ u) i' j') :=
            Finset.single_le_sum
              (fun i' _ => Finset.sum_nonneg fun _ _ => hnn i' _)
              (Finset.mem_univ ic)
    exact hb.trans (mul_le_mul_of_nonneg_left hle_sum hC_emb.le)
  calc ‖id (α := V) (M.ξ u (a.domain.curve.ν z))‖
      = ‖L_inv (fun j => M.H.source (M.ξ u) ic j y₀)‖ := by rw [← hrec]
    _ ≤ ‖L_inv‖ * ‖fun j => M.H.source (M.ξ u) ic j y₀‖ := L_inv.le_opNorm _
    _ ≤ ‖L_inv‖ * (C_emb * M.H.norm (k - 1) p (M.H.source (M.ξ u))) :=
        mul_le_mul_of_nonneg_left hcomp_le (norm_nonneg _)
    _ = (‖L_inv‖ * C_emb) * M.H.norm (k - 1) p (M.H.source (M.ξ u)) := by ring

/-- Tangent-bundle trivialization identification for the differential of a smooth moving lift `Ψ_i`. -/
lemma tbC_fn_eq (M : Model a k p) (i : ι) (l_dir : Fin 2) (ic : Fin M.H.count) (c₀ : (α i).C)
    {WCoord : Type} [NormedAddCommGroup WCoord] [NormedSpace ℝ WCoord]
    {U_i : Set WCoord} (hUi_open : IsOpen U_i)
    {Ψ_i : a.domain.curve.C → WCoord → (α i).C}
    (hΨ_sm : letI := (α i).family.geom.total
      ContMDiffOn (𝓘(ℝ, ℂ).prod 𝓘(ℝ, WCoord)) 𝓘(ℝ, DM.TotalModel g (n + (α i).r)) ∞
        (fun q : a.domain.curve.N × WCoord => Ψ_i (a.domain.curve.ν q.1) q.2)
        (Set.univ ×ˢ U_i))
    {y : PlaneCoord} {w : WCoord} (hy : y ∈ (M.H.coord ic).target) (hw : w ∈ U_i)
    (hc_src : Ψ_i (a.domain.curve.ν ((M.H.coord ic).symm y)) w ∈
      (chartAt (DM.TotalModel g (n + (α i).r)) c₀).source) :
    letI := (α i).family.geom.total
    let ET := DM.TotalModel g (n + (α i).r)
    let eC := chartAt ET c₀
    let trivC := trivializationAt ET (TangentSpace 𝓘(ℝ, ET) : (α i).C → Type) c₀
    let ψ_map : PlaneCoord × WCoord → (α i).C :=
      fun q => Ψ_i (a.domain.curve.ν ((M.H.coord ic).symm q.1)) q.2
    trivC.toPartialHomeomorph.symm
        (ψ_map (y, w), fderiv ℝ (fun q => eC (ψ_map q)) (y, w) (planeDir l_dir, 0)) =
      ⟨ψ_map (y, w),
        mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ET) (fun z' : a.domain.curve.N => Ψ_i (a.domain.curve.ν z') w)
          ((M.H.coord ic).symm y)
          (mfderiv 𝓘(ℝ, PlaneCoord) 𝓘(ℝ, ℂ) (M.H.coord ic).symm y (planeDir l_dir))⟩ := by
  letI : IsManifold 𝓘(ℝ, DM.TotalModel g (n + (α i).r)) ∞ (α i).C := (α i).family.geom.total
  letI : IsManifold 𝓘(ℝ, ℂ) ∞ a.domain.curve.N := a.domain.curve.surface.smooth
  let ET := DM.TotalModel g (n + (α i).r)
  let eC := chartAt ET c₀
  let trivC := trivializationAt ET (TangentSpace 𝓘(ℝ, ET) : (α i).C → Type) c₀
  let ψ_map : PlaneCoord × WCoord → (α i).C :=
    fun q => Ψ_i (a.domain.curve.ν ((M.H.coord ic).symm q.1)) q.2
  let ψ_chart : PlaneCoord × WCoord → ET := fun q => eC (ψ_map q)
  let z := (M.H.coord ic).symm y
  have hmd_ic : MDifferentiableAt 𝓘(ℝ, PlaneCoord) 𝓘(ℝ, ℂ) (M.H.coord ic).symm y :=
    ((M.H.inv ic).mdifferentiableOn (by simp)).mdifferentiableAt
      ((M.H.coord ic).open_target.mem_nhds hy)
  have hmd_Ψ : MDifferentiableAt 𝓘(ℝ, ℂ) 𝓘(ℝ, ET)
      (fun z' : a.domain.curve.N => Ψ_i (a.domain.curve.ν z') w) z :=
    ((hΨ_sm.contMDiffAt ((isOpen_univ.prod hUi_open).mem_nhds ⟨mem_univ z, hw⟩)).comp
      z (contMDiffAt_id.prod_mk contMDiffAt_const)).mdifferentiableAt (by simp)
  have hmd_eC : MDifferentiableAt 𝓘(ℝ, ET) 𝓘(ℝ, ET) eC (ψ_map (y, w)) :=
    ((contMDiffOn_chart (I := 𝓘(ℝ, ET)) (n := ∞)).mdifferentiableOn (by simp)).mdifferentiableAt
      (eC.open_source.mem_nhds hc_src)
  have hmd_ch : MDifferentiableAt 𝓘(ℝ, PlaneCoord × WCoord) 𝓘(ℝ, ET) ψ_chart (y, w) := by
    have h1 : ContMDiffAt 𝓘(ℝ, PlaneCoord × WCoord) 𝓘(ℝ, ET) ∞ ψ_map (y, w) :=
      (hΨ_sm.contMDiffAt ((isOpen_univ.prod hUi_open).mem_nhds ⟨mem_univ z, hw⟩)).comp (y, w)
        ((((M.H.inv ic).contMDiffAt ((M.H.coord ic).open_target.mem_nhds hy)).comp
          (y, w) contDiffAt_fst.contMDiffAt).prod_mk contDiffAt_snd.contMDiffAt)
    exact ((contMDiffOn_chart (I := 𝓘(ℝ, ET)) (n := ∞)).contMDiffAt
      (eC.open_source.mem_nhds hc_src) |>.comp (y, w) h1).mdifferentiableAt (by simp)
  have hfd_eq : fderiv ℝ ψ_chart (y, w) (planeDir l_dir, 0) =
      mfderiv 𝓘(ℝ, ET) 𝓘(ℝ, ET) eC (ψ_map (y, w))
        (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ET) (fun z' => Ψ_i (a.domain.curve.ν z') w) z
          (mfderiv 𝓘(ℝ, PlaneCoord) 𝓘(ℝ, ℂ) (M.H.coord ic).symm y (planeDir l_dir))) := by
    have hinl : HasFDerivAt (fun y' : PlaneCoord => (y', w))
        (ContinuousLinearMap.inl ℝ PlaneCoord WCoord) y :=
      (hasFDerivAt_id (𝕜 := ℝ) y).prod (hasFDerivAt_const (𝕜 := ℝ) w y)
    have hslice : HasFDerivAt (fun y' : PlaneCoord => ψ_chart (y', w))
        ((fderiv ℝ ψ_chart (y, w)).comp (ContinuousLinearMap.inl ℝ PlaneCoord WCoord)) y :=
      HasFDerivAt.comp (g := ψ_chart) (f := fun y' : PlaneCoord => (y', w)) y
        hmd_ch.differentiableAt.hasFDerivAt hinl
    have h1 : fderiv ℝ ψ_chart (y, w) (planeDir l_dir, 0) =
        fderiv ℝ (fun y' : PlaneCoord => ψ_chart (y', w)) y (planeDir l_dir) := by
      rw [hslice.fderiv]; rfl
    rw [h1, ← mfderiv_eq_fderiv]
    have hc2 := mfderiv_comp (I := 𝓘(ℝ, ℂ)) (I' := 𝓘(ℝ, ET)) (I'' := 𝓘(ℝ, ET)) z hmd_eC hmd_Ψ
    have hc1 := mfderiv_comp (I := 𝓘(ℝ, PlaneCoord)) (I' := 𝓘(ℝ, ℂ)) (I'' := 𝓘(ℝ, ET)) y
      (hmd_eC.comp z hmd_Ψ) hmd_ic
    exact (congrFun (congrArg DFunLike.coe hc1) (planeDir l_dir)).trans (by
      change (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ET) (↑eC ∘ fun z' => Ψ_i (a.domain.curve.ν z') w) z)
        (mfderiv 𝓘(ℝ, PlaneCoord) 𝓘(ℝ, ℂ) (M.H.coord ic).symm y (planeDir l_dir)) = _
      rw [hc2]; rfl)
  let vC : TangentSpace 𝓘(ℝ, ET) (ψ_map (y, w)) :=
    mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ET) (fun z' => Ψ_i (a.domain.curve.ν z') w) z
      (mfderiv 𝓘(ℝ, PlaneCoord) 𝓘(ℝ, ℂ) (M.H.coord ic).symm y (planeDir l_dir))
  let xC : TangentBundle 𝓘(ℝ, ET) (α i).C := ⟨ψ_map (y, w), vC⟩
  have hmem_src : xC ∈ trivC.source := trivC.mem_source.2 hc_src
  have htriv : (ψ_map (y, w), mfderiv 𝓘(ℝ, ET) 𝓘(ℝ, ET) eC (ψ_map (y, w)) vC) = trivC xC := by
    have hbase : ψ_map (y, w) ∈ trivC.baseSet := hc_src
    have hmf : mfderiv 𝓘(ℝ, ET) 𝓘(ℝ, ET) eC (ψ_map (y, w)) =
        trivC.continuousLinearMapAt ℝ (ψ_map (y, w)) := by
      rw [mfderiv_chartAt_eq_tangentCoordChange hc_src]
      exact (TangentBundle.trivializationAt_continuousLinearMapAt hbase).symm
    ext
    · exact (trivC.coe_fst hmem_src).symm
    · rw [hmf]
      exact (show trivC.linearMapAt ℝ (ψ_map (y, w)) vC = (trivC xC).2 from
        congrFun (trivC.coe_linearMapAt_of_mem (R := ℝ) hbase) vC)
  change trivC.toPartialHomeomorph.symm (ψ_map (y, w), fderiv ℝ ψ_chart (y, w) (planeDir l_dir, 0)) = xC
  rw [hfd_eq, htriv]
  exact trivC.toPartialHomeomorph.left_inv hmem_src

end LinearizedPertEval

end ImplicitAtlas.Impl.Full.GW.AtlasRegularity.Change.Down.ClosedRange
