import Mathlib
import ImplicitAtlas.Impl.Full.GW.NormalizationIndexParts.CokernelComparison.SplitChart
import ImplicitAtlas.Impl.Full.GW.NormalizationIndexParts.CokernelComparison.LocalFrame

/-!
# Vanishing of `D₀ (P.coordFrame · v)` on the entire `SplitPatch` (including the center)
-/

noncomputable section
open Set Filter TopologicalSpace ImplicitAtlas.Full.EL ImplicitAtlas.Full.GW
open ImplicitAtlas.Full.GW.NodalIndex
open ImplicitAtlas.Impl.Full.XP.Completion.HamiltonianFloer.Components
open scoped Topology Manifold ContDiff Classical

namespace ImplicitAtlas.Impl.Full.GW.NormalizationIndexParts.CokernelComparison

namespace SplitPatch

variable {Γ : NodalCurve} {A ι : Type} [Fintype A] [Fintype ι] [DecidableEq ι]
  {B : CompactNormalizedBundle Γ.N A ι} {n : ℕ} {d : Divisors Γ n} {τ : FrameFamily Γ A ι n}

/-- The smooth split frame `P.coordFrame` has constant columns killed by `B₀.localOperator`
at EVERY point of `P.coordOpen`, including the center `P.centerCoord` (by holomorphy of
`(z - z_p)^(-d)` off the center and continuity across the center). -/
theorem coordFrame_killed (hHol : HolomorphicCharts Γ B) (P : SplitPatch B d τ)
    {C : BundleConnection B.S B.T} {hC : C.IsSmooth}
    (hKill : ∀ (K : ConnectedComponents Γ.N) (p : Piece ℂ K), (∀ j, d K j p = 0) →
      ∀ a, p.val ∈ (B.S.chart a).source → ∀ v : Fin n → ℂ,
        (({ B with Γ := C, smoothΓ := hC } : CompactNormalizedBundle Γ.N A ι).localOperator a).applySmooth
          (fun y => τ a ((B.S.chart a).symm y) v) (B.S.chart a p.val) = 0)
    {y : PlaneCoord} (hy : y ∈ P.coordOpen) (v : Fin n → ℂ) :
    (({ B with Γ := C, smoothΓ := hC } : CompactNormalizedBundle Γ.N A ι).localOperator P.chartIdx).applySmooth
      (fun x => P.coordFrame x v) y = 0 := by
  let B₀ : CompactNormalizedBundle Γ.N A ι := { B with Γ := C, smoothΓ := hC }
  let D := B₀.localOperator P.chartIdx
  have hoff : ∀ x ∈ P.coordOpen \ {P.centerCoord},
      D.applySmooth (fun x' => P.coordFrame x' v) x = 0 := by
    rintro x ⟨hx, hne⟩
    have hq_U : P.toPiece x ∈ P.U := P.toPiece_mem_U hx
    have hq_ne : P.toPiece x ≠ P.p := P.toPiece_ne_center hx hne
    have hdiv : ∀ j, d P.K j (P.toPiece x) = 0 := P.div_zero_off _ hq_U hq_ne
    have hz_ne : P.toCenter x - chartAt ℂ P.p P.p ≠ 0 :=
      sub_ne_zero.mpr (P.toCenter_ne_center hx hne)
    let Eτ : PlaneCoord → ((Fin n → ℂ) ≃ₗ[ℝ] (ι → ℝ)) := fun x' =>
      if hx' : x' ∈ P.coordOpen \ {P.centerCoord} then
        (diagMulEquiv (fun j => (P.toCenter x' - chartAt ℂ P.p P.p) ^ (d P.K j P.p))
          (fun j => zpow_ne_zero _ (sub_ne_zero.mpr (P.toCenter_ne_center hx'.1 hx'.2)))).trans
          (P.coordFrame x')
      else P.coordFrame x'
    have hopen_off : IsOpen (P.coordOpen \ {P.centerCoord}) :=
      (P.isOpen_coordOpen hHol).sdiff isClosed_singleton
    have hnhds : P.coordOpen \ {P.centerCoord} ∈ 𝓝 x := hopen_off.mem_nhds ⟨hx, hne⟩
    have hEτ_eq : ∀ w : Fin n → ℂ, (fun x' => Eτ x' w) =ᶠ[𝓝 x]
        (fun x' => τ P.chartIdx ((B.S.chart P.chartIdx).symm x') w) := by
      intro w
      filter_upwards [hnhds] with x' hx'
      have hfeq := P.frame_eq (P.toPiece x') (P.toPiece_mem_U hx'.1)
        (Or.inl (P.toPiece_ne_center hx'.1 hx'.2)) P.chartIdx
        (P.U_sub_source _ (P.toPiece_mem_U hx'.1)) w
      rw [P.toPiece_val hx'.1, B.T.trans_self P.chartIdx _
        (by rw [← P.toPiece_val hx'.1]; exact P.U_sub_source _ (P.toPiece_mem_U hx'.1)),
        Matrix.one_mulVec] at hfeq
      simpa only [Eτ, dif_pos hx', LinearEquiv.trans_apply, diagMulEquiv, LinearEquiv.coe_mk,
        LinearMap.coe_mk, AddHom.coe_mk, coordFrame, toCenter] using hfeq.symm
    have hEτ_J : ∀ w, Eτ x (Complex.I • w) = (B₀.J.J P.chartIdx x).mulVec (Eτ x w) := by
      intro w
      have hx' : x ∈ P.coordOpen \ {P.centerCoord} := ⟨hx, hne⟩
      change (Eτ x) (Complex.I • w) = (B₀.J.J P.chartIdx x).mulVec ((Eτ x) w)
      simp only [Eτ, dif_pos hx', LinearEquiv.trans_apply]
      have hmul : (diagMulEquiv (fun j => (P.toCenter x - chartAt ℂ P.p P.p) ^ (d P.K j P.p))
            (fun j => zpow_ne_zero _ hz_ne)) (Complex.I • w) =
          Complex.I • (diagMulEquiv (fun j => (P.toCenter x - chartAt ℂ P.p P.p) ^ (d P.K j P.p))
            (fun j => zpow_ne_zero _ hz_ne)) w := by
        ext j; simp [diagMulEquiv, Pi.smul_apply, smul_eq_mul]; ring
      rw [hmul]
      exact P.coordFrame_complex hx _
    have hpow_holo : ∀ (k : ℤ), DifferentiableAt ℂ
        (fun w : ℂ => (P.toCenter (planeToC.symm w) - chartAt ℂ P.p P.p) ^ k) (planeToC x) := by
      intro k
      have hsub : DifferentiableAt ℂ (fun w => P.toCenter (planeToC.symm w) - chartAt ℂ P.p P.p) (planeToC x) :=
        (P.toCenter_differentiableAt_C hHol hx).sub (differentiableAt_const _)
      exact hsub.zpow (Or.inl (by simpa only [planeToC.symm_apply_apply] using hz_ne))
    have hEτ_diff : ∀ w, DifferentiableAt ℝ (fun x' => Eτ x' w) x := by
      intro w
      have hcd_frame : ∀ u, DifferentiableAt ℝ (fun x' => P.coordFrame x' u) x := fun u =>
        ((P.coordFrame_contDiffOn hHol u).contDiffAt
          ((P.isOpen_coordOpen hHol).mem_nhds hx)).differentiableAt (by simp)
      have hcoeff_diff : ∀ j, DifferentiableAt ℝ
          (fun x' => (P.toCenter x' - chartAt ℂ P.p P.p) ^ (d P.K j P.p) * w j) x := by
        intro j
        have h1 : DifferentiableAt ℝ
            (fun z : ℂ => (P.toCenter (planeToC.symm z) - chartAt ℂ P.p P.p) ^ (d P.K j P.p) * w j)
            (planeToC x) := ((hpow_holo (d P.K j P.p)).mul (differentiableAt_const _)).restrictScalars ℝ
        have h2 := h1.comp x planeToC.differentiableAt
        simpa only [Function.comp_def, planeToC.symm_apply_apply] using h2
      have hlin : (fun x' => Eτ x' w) =ᶠ[𝓝 x]
          fun x' => ∑ j : Fin n,
            (((P.toCenter x' - chartAt ℂ P.p P.p) ^ (d P.K j P.p) * w j).re •
                P.coordFrame x' (Pi.single j (1 : ℂ) : Fin n → ℂ) +
              ((P.toCenter x' - chartAt ℂ P.p P.p) ^ (d P.K j P.p) * w j).im •
                P.coordFrame x' (Pi.single j Complex.I : Fin n → ℂ)) := by
        filter_upwards [hnhds] with x' hx'
        simp only [Eτ, dif_pos hx', LinearEquiv.trans_apply, diagMulEquiv, LinearEquiv.coe_mk,
          LinearMap.coe_mk, AddHom.coe_mk]
        have hv : (fun j => (P.toCenter x' - chartAt ℂ P.p P.p) ^ (d P.K j P.p) * w j) =
            ∑ j : Fin n, (((P.toCenter x' - chartAt ℂ P.p P.p) ^ (d P.K j P.p) * w j).re •
                (Pi.single j (1 : ℂ) : Fin n → ℂ) +
              ((P.toCenter x' - chartAt ℂ P.p P.p) ^ (d P.K j P.p) * w j).im •
                (Pi.single j Complex.I : Fin n → ℂ)) := by
          ext k
          simp only [Finset.sum_apply, Pi.add_apply, Pi.smul_apply, Pi.single_apply,
            Complex.real_smul, smul_eq_mul, mul_ite, mul_one, mul_zero, Finset.sum_add_distrib,
            Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte]
          exact (Complex.re_add_im _).symm
        conv_lhs => rw [hv]
        rw [map_sum]
        refine Finset.sum_congr rfl fun j _ => by rw [map_add, map_smul, map_smul]
      refine DifferentiableAt.congr_of_eventuallyEq ?_ hlin
      refine DifferentiableAt.sum fun j _ => ?_
      exact ((Complex.reCLM.differentiableAt.comp x (hcoeff_diff j)).smul (hcd_frame _)).add
        ((Complex.imCLM.differentiableAt.comp x (hcoeff_diff j)).smul (hcd_frame _))
    have hEτ_kill : ∀ w, D.applySmooth (fun x' => Eτ x' w) x = 0 := by
      intro w
      have h1 := hKill P.K (P.toPiece x) hdiv P.chartIdx (P.U_sub_source _ hq_U) w
      rw [P.chart_toPiece hx] at h1
      have hfd : fderiv ℝ (fun x' => Eτ x' w) x =
          fderiv ℝ (fun x' => τ P.chartIdx ((B.S.chart P.chartIdx).symm x') w) x :=
        (hEτ_eq w).fderiv_eq
      have hval : Eτ x w = τ P.chartIdx ((B.S.chart P.chartIdx).symm x) w :=
        (hEτ_eq w).self_of_nhds
      simp only [ChartFirstOrder.applySmooth, ChartFirstOrder.onJet] at h1 ⊢
      rw [hfd, hval]
      exact h1
    let u : PlaneCoord → (Fin n → ℂ) := fun x' j =>
      (P.toCenter x' - chartAt ℂ P.p P.p) ^ (-d P.K j P.p) * v j
    have hu_holo : ∀ j, DifferentiableAt ℂ (fun w : ℂ => u (planeToC.symm w) j) (planeToC x) := by
      intro j
      exact (hpow_holo (-d P.K j P.p)).mul (differentiableAt_const _)
    have hu_diff : DifferentiableAt ℝ u x := by
      rw [differentiableAt_pi]
      intro j
      have h1 := ((hu_holo j).restrictScalars ℝ).comp x planeToC.differentiableAt
      simpa only [Function.comp_def, planeToC.symm_apply_apply] using h1
    have hdbar_u : dbarVec u x = 0 := by
      ext j
      exact dbarScalar_eq_zero_of_holomorphic (hu_holo j)
    have hEu_eq : (fun x' => Eτ x' (u x')) =ᶠ[𝓝 x] (fun x' => P.coordFrame x' v) := by
      filter_upwards [hnhds] with x' hx'
      simp only [Eτ, dif_pos hx', LinearEquiv.trans_apply, diagMulEquiv, LinearEquiv.coe_mk,
        LinearMap.coe_mk, AddHom.coe_mk, u]
      congr 1
      ext j
      have hz' : P.toCenter x' - chartAt ℂ P.p P.p ≠ 0 :=
        sub_ne_zero.mpr (P.toCenter_ne_center hx'.1 hx'.2)
      rw [← mul_assoc, ← zpow_add₀ hz', add_neg_cancel, zpow_zero, one_mul]
    have hloc := localOperator_in_frame (B₀.J.J P.chartIdx) D.B Eτ hEτ_J hEτ_diff hEτ_kill hu_diff
    rw [hdbar_u, map_zero] at hloc
    have hfd : fderiv ℝ (fun x' => Eτ x' (u x')) x = fderiv ℝ (fun x' => P.coordFrame x' v) x :=
      hEu_eq.fderiv_eq
    have hval : Eτ x (u x) = P.coordFrame x v := hEu_eq.self_of_nhds
    have hDeq : D.applySmooth (fun x' => Eτ x' (u x')) x =
        D.applySmooth (fun x' => P.coordFrame x' v) x := by
      simp only [ChartFirstOrder.applySmooth, ChartFirstOrder.onJet, hfd, hval]
    exact hDeq.symm.trans hloc
  by_cases hne : y = P.centerCoord
  · subst hne
    have hcont : ContinuousAt (fun x => D.applySmooth (fun x' => P.coordFrame x' v) x) P.centerCoord := by
      have hopen := P.isOpen_coordOpen hHol
      have hcd_f : ContDiffOn ℝ ∞ (fun x' => P.coordFrame x' v) P.coordOpen :=
        P.coordFrame_contDiffOn hHol v
      have hcont_f : ContinuousAt (fun x' => P.coordFrame x' v) P.centerCoord :=
        hcd_f.continuousOn.continuousAt (hopen.mem_nhds hy)
      have hcont_fd : ContinuousAt (fderiv ℝ (fun x' => P.coordFrame x' v)) P.centerCoord :=
        (hcd_f.fderiv_of_isOpen (m := 0) hopen (by simp)).continuousOn.continuousAt (hopen.mem_nhds hy)
      have hsm := B₀.localOperator_smoothElliptic P.chartIdx
      have hcore_nhds : B.S.core P.chartIdx ∈ 𝓝 P.centerCoord :=
        (B.S.isOpen_core P.chartIdx).mem_nhds (P.coordOpen_sub_core hy)
      have hcont_A : ∀ (d : Fin 2) (i j : ι), ContinuousAt (fun x => D.A x d i j) P.centerCoord :=
        fun d i j => (hsm.1 d i j 0).continuousOn.continuousAt hcore_nhds
      have hcont_B : ∀ (i j : ι), ContinuousAt (fun x => D.B x i j) P.centerCoord :=
        fun i j => (hsm.2.1 i j 0).continuousOn.continuousAt hcore_nhds
      rw [continuousAt_pi]
      intro i
      simp only [ChartFirstOrder.applySmooth, ChartFirstOrder.onJet, Pi.add_apply,
        Finset.sum_apply, Matrix.mulVec, dotProduct]
      refine ContinuousAt.add ?_ ?_
      · refine tendsto_finset_sum _ fun d _ => tendsto_finset_sum _ fun j _ => ?_
        refine (hcont_A d i j).mul ?_
        exact ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : ι => ℝ) j).continuous.continuousAt.comp
          (((ContinuousLinearMap.apply ℝ (ι → ℝ) (planeDir d)).continuous.continuousAt).comp hcont_fd))
      · refine tendsto_finset_sum _ fun j _ => ?_
        exact (hcont_B i j).mul
          ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : ι => ℝ) j).continuous.continuousAt.comp hcont_f)
    have hnorm0 : ‖planeDir 0‖ = 1 := by simp [planeDir]
    have hmem_cl : P.centerCoord ∈ closure (P.coordOpen \ {P.centerCoord}) := by
      rw [Metric.mem_closure_iff]
      intro ε hε
      obtain ⟨δ, hδ, hball⟩ := Metric.isOpen_iff.mp (P.isOpen_coordOpen hHol) P.centerCoord hy
      let r : ℝ := min (ε / 2) (δ / 2)
      have hr : 0 < r := lt_min (half_pos hε) (half_pos hδ)
      refine ⟨P.centerCoord + r • planeDir 0, ⟨hball ?_, ?_⟩, ?_⟩
      · rw [Metric.mem_ball, dist_eq_norm, add_sub_cancel_left, norm_smul, Real.norm_of_nonneg hr.le,
          hnorm0, mul_one]
        exact lt_of_le_of_lt (min_le_right _ _) (half_lt_self hδ)
      · intro h
        have h0 := congrArg (fun z : PlaneCoord => z 0) (Set.mem_singleton_iff.mp h)
        simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, planeDir,
          EuclideanSpace.single_apply, ↓reduceIte, mul_one] at h0
        linarith
      · rw [dist_eq_norm, sub_add_cancel_left, norm_neg, norm_smul, Real.norm_of_nonneg hr.le,
          hnorm0, mul_one]
        exact lt_of_le_of_lt (min_le_left _ _) (half_lt_self hε)
    haveI : (𝓝[P.coordOpen \ {P.centerCoord}] P.centerCoord).NeBot :=
      mem_closure_iff_nhdsWithin_neBot.mp hmem_cl
    have ht1 : Tendsto (fun x => D.applySmooth (fun x' => P.coordFrame x' v) x)
        (𝓝[P.coordOpen \ {P.centerCoord}] P.centerCoord)
        (𝓝 (D.applySmooth (fun x' => P.coordFrame x' v) P.centerCoord)) :=
      hcont.tendsto.mono_left nhdsWithin_le_nhds
    have ht0 : Tendsto (fun x => D.applySmooth (fun x' => P.coordFrame x' v) x)
        (𝓝[P.coordOpen \ {P.centerCoord}] P.centerCoord) (𝓝 0) :=
      tendsto_const_nhds.congr' (eventually_nhdsWithin_of_forall fun x hx => (hoff x hx).symm)
    exact tendsto_nhds_unique ht1 ht0
  · exact hoff y ⟨hy, hne⟩

end SplitPatch

end ImplicitAtlas.Impl.Full.GW.NormalizationIndexParts.CokernelComparison
end
