import ImplicitAtlas.Impl.Full.GW.CokernelComparison.SourceReconstruct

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

/-- Uniform Sobolev norm estimate across charts of `H` for sections of `u^* TX` on `N`
supported in `(H.coord i).symm '' K'` (`K' ⊆ H.core i` compact). -/
theorem supported_dir_norm_le (H : Cover a) (i i' : Fin H.count)
    {K' : Set PlaneCoord} (hK' : IsCompact K') (hK'c : K' ⊆ H.core i)
    (k : ℕ) {p : ℝ≥0∞} (hp : IsSobolevExponent p) :
    ∃ C : ℝ, 0 < C ∧ ∀ s : ∀ z : a.domain.curve.N, TangentSpace 𝓘(ℝ, V) (a.u (a.domain.curve.ν z)),
      (∀ z, z ∉ (H.coord i).symm '' K' → s z = 0) →
      (∀ j, IsChartSobolev (H.core i) k p (H.components s i j)) →
      ∀ j', IsChartSobolev (H.core i') k p (H.components s i' j') ∧
        chartSobolevNorm (H.core i') k p (H.components s i' j') ≤
          C * ∑ j : Fin H.dim, chartSobolevNorm (H.core i) k p (H.components s i j) := by
  haveI : IsManifold 𝓘(ℝ, ℂ) ∞ a.domain.curve.N := a.domain.curve.surface.smooth
  haveI : IsManifold 𝓘(ℝ, V) ∞ X := W.symp.manifold
  haveI : T2Space a.domain.curve.N := a.domain.curve.surface.hausdorff
  have hS_closed : IsClosed ((H.coord i).symm '' K') :=
    (hK'.image_of_continuousOn ((H.coord i).continuousOn_symm.mono
      (hK'c.trans (subset_closure.trans (H.compact i).2)))).isClosed
  -- Cover `closure (H.core i')` by open balls either inside `overlapDomain H H i i'` or disjoint from `K'`.
  have hpt : ∀ x ∈ closure (H.core i'),
      ∃ B : Set PlaneCoord, IsOpen B ∧ x ∈ B ∧ ∃ C_B : ℝ, 0 < C_B ∧
        ∀ s : ∀ z : a.domain.curve.N, TangentSpace 𝓘(ℝ, V) (a.u (a.domain.curve.ν z)),
          (∀ z, z ∉ (H.coord i).symm '' K' → s z = 0) →
          (∀ j, IsChartSobolev (H.core i) k p (H.components s i j)) →
          ∀ j', IsChartSobolev B k p (H.components s i' j') ∧
            chartSobolevNorm B k p (H.components s i' j') ≤
              C_B * ∑ j : Fin H.dim, chartSobolevNorm (H.core i) k p (H.components s i j) := by
    intro x hx
    have hx_t : x ∈ (H.coord i').target := (H.compact i').2 hx
    set z := (H.coord i').symm x
    by_cases hz : z ∈ (H.coord i).symm '' K'
    · obtain ⟨y, hyK, hyz⟩ := hz
      have hy_src : z ∈ (H.coord i).source := by
        rw [← hyz]; exact (H.coord i).map_target ((H.compact i).2 (subset_closure (hK'c hyK)))
      have hy_eq : H.coord i z = y := by
        rw [← hyz]; exact (H.coord i).right_inv ((H.compact i).2 (subset_closure (hK'c hyK)))
      let Ω := overlapDomain H H i i'
      have hΩo : IsOpen Ω := isOpen_overlapDomain H H i i'
      have hxΩ : x ∈ Ω := ⟨hx_t, hy_src, hy_eq ▸ hK'c hyK, H.fits i' x hx⟩
      obtain ⟨B, hBo, hBx, hBΩ, hBc⟩ :=
        exists_open_between_and_isCompact_closure isCompact_singleton hΩo (singleton_subset_iff.2 hxΩ)
      let e := (H.coord i').symm.trans (H.coord i)
      obtain ⟨hΦsm, hΦinv⟩ := coord_change_smooth (H.coord i') (H.coord i)
        (H.inv i') (H.smooth i) (H.inv i) (H.smooth i') hΩo (fun u hu => ⟨hu.1, hu.2.1⟩)
      let τ : V → V := (chartAt V (H.center i')) ∘ (chartAt V (H.center i)).symm
      let gm : PlaneCoord → V := fun u => chartAt V (H.center i) (a.u (a.domain.curve.ν ((H.coord i').symm u)))
      let Mat : PlaneCoord → Matrix (Fin H.dim) (Fin H.dim) ℝ := fun u j' j =>
        H.frame (fderiv ℝ τ (gm u) (H.frame.symm (Pi.single j 1))) j'
      have hMat_sm : ∀ r : ℕ, ContDiffOn ℝ r (fun u j' j => Mat u j' j) Ω := fun r =>
        contDiffOn_pi.2 fun j' => contDiffOn_pi.2 fun j => fun u hu => by
          have hfit1 : a.u (a.domain.curve.ν ((H.coord i').symm u)) ∈ (chartAt V (H.center i)).source := by
            have h := H.fits i (H.coord i ((H.coord i').symm u)) (subset_closure hu.2.2.1)
            rwa [(H.coord i).left_inv hu.2.1] at h
          have hgm : ContDiffAt ℝ ∞ gm u := contMDiffAt_iff_contDiffAt.1 <|
            ((contMDiffOn_chart (H := V) (x := H.center i)).contMDiffAt
              ((chartAt V (H.center i)).open_source.mem_nhds hfit1)).comp u
              (a.smooth.contMDiffAt.comp u ((H.inv i').contMDiffAt ((H.coord i').open_target.mem_nhds hu.1)))
          have hA := ((chartTrans_contDiffAt hfit1 hu.2.2.2).fderiv_right le_rfl).comp u hgm
          have hv := hA.clm_apply (contDiffAt_const (c := H.frame.symm (Pi.single j (1 : ℝ))))
          exact (((contDiffAt_pi.1 (H.frame.contDiff.contDiffAt.comp u hv)) j').of_le
            (WithTop.coe_le_coe.mpr le_top)).contDiffWithinAt
      obtain ⟨C₂, hC₂, V'', hV'', hrel, -, hcomp⟩ := chartCalculus.2.1 (Fin H.dim) Ω (H.core i) hΩo (H.isOpen i)
        e hΦsm (fun u hu => hu.2.2.1) hΦinv k p hp B hBo ⟨hBc, hBΩ⟩
      obtain ⟨C₃, hC₃, hmul⟩ := chartCalculus.2.2.1 (Fin H.dim) Ω hΩo Mat hMat_sm k p hp B hBo ⟨hBc, hBΩ⟩
      refine ⟨B, hBo, hBx rfl, C₃ * C₂, mul_pos hC₃ hC₂, fun s _ hs j' => ?_⟩
      have hfV : IsChartSobolevVec V'' k p (fun u j => H.components s i j u) := fun j =>
        (ImplicitAtlas.Impl.Full.GW.AtlasRegularity.Change.Down.ClosedRange.chartSobolevNorm_restrict_le
          (H.isOpen i) hV'' (subset_closure.trans hrel.2) hp (hs j)).1
      obtain ⟨hc1, hc2⟩ := hcomp _ hfV
      obtain ⟨hm1, hm2⟩ := hmul _ hc1
      have hae : (fun u => (Mat u).mulVec (fun j => H.components s i j (e u)) j') =ᵐ[volume.restrict B]
          H.components s i' j' := (ae_restrict_iff' hBo.measurableSet).2 (Eventually.of_forall fun u hu => by
        have huΩ : u ∈ Ω := hBΩ (subset_closure hu)
        have hfit1 : a.u (a.domain.curve.ν ((H.coord i').symm u)) ∈ (chartAt V (H.center i)).source := by
          have h := H.fits i (H.coord i ((H.coord i').symm u)) (subset_closure huΩ.2.2.1)
          rwa [(H.coord i).left_inv huΩ.2.1] at h
        set w := mfderiv 𝓘(ℝ, V) 𝓘(ℝ, V) (chartAt V (H.center i))
          (a.u (a.domain.curve.ν ((H.coord i').symm u))) (s ((H.coord i').symm u))
        have hw_exp : w = ∑ j : Fin H.dim, H.frame w j • H.frame.symm (Pi.single j 1) := by
          apply H.frame.injective; ext k₁; simp [map_sum, _root_.map_smul, Pi.single_apply, eq_comm]
        have hcm : ∀ j, H.components s i j (e u) = H.frame w j := fun j => by
          unfold Cover.components e
          simp only [PartialHomeomorph.trans_apply, PartialHomeomorph.symm_symm]
          have hli := (H.coord i).left_inv huΩ.2.1
          generalize (H.coord i).symm (H.coord i ((H.coord i').symm u)) = z' at hli ⊢
          subst hli; rfl
        symm
        calc H.components s i' j' u = H.frame (fderiv ℝ τ (gm u) w) j' := by
              simp only [Cover.components, mfderiv_chartAt_eq_fderiv_trans hfit1 huΩ.2.2.2]; rfl
          _ = (Mat u).mulVec (fun j => H.components s i j (e u)) j' := by
              unfold Matrix.mulVec dotProduct
              conv_lhs => rw [hw_exp]
              simp only [map_sum, _root_.map_smul, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
              refine Finset.sum_congr rfl fun j _ => by simp only [Mat, hcm]; ring)
      obtain ⟨hsob, -, hneq⟩ := chartCalculus.1 B hBo k p hp _ _ hae (hm1 j')
      refine ⟨hsob, ?_⟩
      rw [← hneq]
      have h1 : chartSobolevNorm B k p (fun u => (Mat u).mulVec (fun j => H.components s i j (e u)) j') ≤
          chartSobolevNormVec B k p (fun u => (Mat u).mulVec (fun j => H.components s i j (e u))) :=
        Finset.single_le_sum (f := fun j₁ => chartSobolevNorm B k p (fun u => (Mat u).mulVec (fun j => H.components s i j (e u)) j₁))
          (fun _ _ => ENNReal.toReal_nonneg) (Finset.mem_univ j')
      have hres : chartSobolevNormVec V'' k p (fun u j => H.components s i j u) ≤
          ∑ j : Fin H.dim, chartSobolevNorm (H.core i) k p (H.components s i j) :=
        Finset.sum_le_sum fun j _ =>
          (ImplicitAtlas.Impl.Full.GW.AtlasRegularity.Change.Down.ClosedRange.chartSobolevNorm_restrict_le
            (H.isOpen i) hV'' (subset_closure.trans hrel.2) hp (hs j)).2
      exact (h1.trans (hm2.trans (mul_le_mul_of_nonneg_left
        (hc2.trans (mul_le_mul_of_nonneg_left hres hC₂.le)) hC₃.le))).trans (le_of_eq (mul_assoc _ _ _).symm)
    · let B := (H.coord i').target ∩ (H.coord i').symm ⁻¹' ((H.coord i).symm '' K')ᶜ
      have hBo : IsOpen B :=
        (H.coord i').continuousOn_symm.isOpen_inter_preimage (H.coord i').open_target hS_closed.isOpen_compl
      refine ⟨B, hBo, ⟨hx_t, hz⟩, 1, zero_lt_one, fun s hsupp _ j' => ?_⟩
      have hae : (fun _ : PlaneCoord => (0 : ℝ)) =ᵐ[volume.restrict B] H.components s i' j' :=
        (ae_restrict_iff' hBo.measurableSet).2 (Eventually.of_forall fun u hu => by
          simp only [Cover.components, hsupp _ hu.2, map_zero, Pi.zero_apply])
      have h0sob : IsChartSobolev B k p (fun _ => (0 : ℝ)) := ⟨_, zeroJet B k p⟩
      obtain ⟨hsob, -, hneq⟩ := chartCalculus.1 B hBo k p hp _ _ hae h0sob
      have h0n : chartSobolevNorm B k p (fun _ => (0 : ℝ)) = 0 := chartNorm_zero B hBo k p hp
      refine ⟨hsob, ?_⟩
      rw [← hneq, h0n, one_mul]
      exact Finset.sum_nonneg fun _ _ => ENNReal.toReal_nonneg
  choose B hBo hBx C_B hCB hBbd using fun x : closure (H.core i') => hpt x.1 x.2
  obtain ⟨t, ht⟩ := (H.compact i').1.elim_finite_subcover (fun x : closure (H.core i') => B x) hBo
    (fun y hy => mem_iUnion.2 ⟨⟨y, hy⟩, hBx ⟨y, hy⟩⟩)
  have hcov : H.core i' ⊆ ⋃ l : t, B l.1 := fun y hy => by
    obtain ⟨x, hx, hyB⟩ := mem_iUnion₂.1 (ht (subset_closure hy))
    exact mem_iUnion.2 ⟨⟨x, hx⟩, hyB⟩
  obtain ⟨Cgl, hCgl, hgl⟩ := ImplicitAtlas.Impl.Full.XP.Completion.FredholmAnalysis.CompactFredholm.Regularity.glue_uniform
    t (H.core i') (H.isOpen i') (fun l => B l.1) (fun l => hBo l.1) hcov k p hp
  refine ⟨Cgl * (∑ l : t, C_B l.1) + 1,
    add_pos_of_nonneg_of_pos (mul_nonneg hCgl.le (Finset.sum_nonneg fun l _ => (hCB l.1).le)) zero_lt_one,
    fun s hsupp hs j' => ?_⟩
  refine ⟨(chartCalculus.2.2.2 t (H.core i') (H.isOpen i') (fun l => B l.1) (fun l => hBo l.1) hcov k p hp
    (fun _ => H.components s i' j') (fun l => (hBbd l.1 s hsupp hs j').1) (H.components s i' j') (fun _ => EventuallyEq.rfl)).1, ?_⟩
  have h1 := hgl (H.components s i' j') (fun _ => H.components s i' j')
    (fun l => (hBbd l.1 s hsupp hs j').1) (fun _ => EventuallyEq.rfl)
  have h2 : ∑ l : t, chartSobolevNorm (B l.1) k p (H.components s i' j') ≤
      (∑ l : t, C_B l.1) * ∑ j : Fin H.dim, chartSobolevNorm (H.core i) k p (H.components s i j) := by
    rw [Finset.sum_mul]; exact Finset.sum_le_sum fun l _ => (hBbd l.1 s hsupp hs j').2
  have hnn : 0 ≤ ∑ j : Fin H.dim, chartSobolevNorm (H.core i) k p (H.components s i j) :=
    Finset.sum_nonneg fun _ _ => ENNReal.toReal_nonneg
  exact h1.trans ((mul_le_mul_of_nonneg_left h2 hCgl.le).trans (by nlinarith))

end ImplicitAtlas.Impl.Full.GW.CokernelComparison

end
