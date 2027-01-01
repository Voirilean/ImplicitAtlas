import ImplicitAtlas.Impl.Full.GW.AtlasRegularity.GeometricFamily.Fredholm.NearbyIndex.Formula.Compare.FrameSmoothBase

/-!
# Smoothness and continuity of inverse pullback-bundle frames

Proves `frameSymm_apply_contDiffAt` under `SmoothFrame B` and
`frameSymm_apply_continuousAt` under `B.e_cont` alone.
All accesses to `B : BundleData` use named field projections only.
-/

noncomputable section

open scoped Manifold ContDiff Topology
open Set Filter
open ImplicitAtlas.Full ImplicitAtlas.Full.AN ImplicitAtlas.Full.EL ImplicitAtlas.Full.DM
open ImplicitAtlas.Full.GW ImplicitAtlas.Full.GW.AtlasFamily
open ImplicitAtlas.Full.GW.AtlasFamily.FredholmParts.Index.FormulaParts
open ImplicitAtlas.Impl.Full.GW.AtlasRegularity.GeometricFamily.Residual.Diff.Core.Formula

namespace ImplicitAtlas.Impl.Full.GW.AtlasRegularity.GeometricFamily.Fredholm.NearbyIndex.Formula.Compare

set_option maxHeartbeats 1200000

/-- Applying `(B.e a (chart_a⁻¹ (z x))).symm` to a smooth section `x ↦ ⟨baseMap B a (z x), w x⟩`
is `ContDiffAt ℝ ∞` (requires `SmoothFrame B`). -/
lemma frameSymm_apply_contDiffAt {I : Context} {g : G I} (hg : g.Good) {p : g.D.P}
    (B : BundleData I g p) (hS : SmoothFrame B) (a : B.A)
    {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {z : E → PlaneCoord} {w : E → I.V} {x₀ : E}
    (hz : ContDiffAt ℝ ∞ z x₀) (hz_tgt : z x₀ ∈ (B.bundle.S.chart a).target)
    (hw : letI := I.J.ac.manifold
      ContMDiffAt 𝓘(ℝ, E) 𝓘(ℝ, I.V).tangent ∞
        (fun x => (⟨baseMap B a (z x), w x⟩ : I.TX)) x₀) :
    ContDiffAt ℝ ∞ (fun x => (B.e a ((B.bundle.S.chart a).symm (z x))).symm (w x)) x₀ := by
  letI := I.J.ac.manifold
  letI : FiniteDimensional ℝ I.V := I.J.ac.finite
  have htube := hg.2.2.2.1
  set z₀ : PlaneCoord := z x₀
  set x₁ : I.X := baseMap B a z₀
  have hdiag : (x₁, x₁) ∈ g.tube.target := by
    have h0 := htube.2.2.2.2.2.1 x₁
    have h1 := htube.2.2.2.2.2.2.1 ⟨x₁, 0⟩ h0.1
    simpa [h0.2.1] using h1.1
  have hw_x1 : ContDiffAt ℝ ∞ (fun x => g.tube.pt (baseMap B a (z x)) x₁ (w x)) x₀ :=
    contDiffAt_tangentBundle_const_base (tube_pt_contMDiffAt g hg hw contMDiffAt_const hdiag)
  let M : PlaneCoord → (I.R →L[ℝ] I.V) := fun u =>
    ((g.tube.pt (baseMap B a u) x₁).toLinearMap.comp
      (B.e a ((B.bundle.S.chart a).symm u)).toLinearMap).toContinuousLinearMap
  have hM_apply : ∀ r : I.R, ContDiffAt ℝ ∞ (fun u => M u r) z₀ := fun r =>
    contDiffAt_tangentBundle_const_base
      (tube_pt_contMDiffAt g hg (frameTX_const_contMDiffAt B hS a r hz_tgt) contMDiffAt_const hdiag)
  have hM_smooth : ContDiffAt ℝ ∞ M z₀ := by
    have hsum : M = fun u =>
        ∑ k : Fin (Module.finrank ℝ I.V),
          (ContinuousLinearMap.proj (R := ℝ) k).smulRight (M u (Pi.single k 1)) := by
      funext u; ext r
      simp only [ContinuousLinearMap.sum_apply, ContinuousLinearMap.smulRight_apply,
        ContinuousLinearMap.proj_apply]
      conv_lhs => rw [← Finset.univ_sum_single r]
      rw [map_sum]
      refine Finset.sum_congr rfl fun k _ => ?_
      rw [← map_smul]; congr 1; rw [← Pi.single_smul, smul_eq_mul, mul_one]
    rw [hsum]
    refine ContDiffAt.sum fun k _ =>
      (ContinuousLinearMap.smulRightL ℝ I.R I.V (ContinuousLinearMap.proj (R := ℝ) k)).contDiff.contDiffAt.comp
        z₀ (hM_apply (Pi.single k 1))
  let e₀ : I.R ≃L[ℝ] I.V := B.e a ((B.bundle.S.chart a).symm z₀)
  have hMz0 : M z₀ = e₀.toContinuousLinearMap := by
    ext r
    change g.tube.pt x₁ x₁ (e₀ r) = e₀ r
    exact (htube.2.2.2.2.2.1 x₁).2.2.2 _
  let A : PlaneCoord → (I.R →L[ℝ] I.R) := fun u => e₀.symm.toContinuousLinearMap.comp (M u)
  have hA_smooth : ContDiffAt ℝ ∞ A z₀ :=
    ((ContinuousLinearMap.compL ℝ I.R I.V I.R) e₀.symm.toContinuousLinearMap).contDiff.contDiffAt.comp
      z₀ hM_smooth
  have hAz0 : A z₀ = 1 := by ext r; simp [A, hMz0]
  have hAinv : ContDiffAt ℝ ∞ (fun u => Ring.inverse (A u)) z₀ := by
    have h1 : ContDiffAt ℝ ∞ (Ring.inverse : (I.R →L[ℝ] I.R) → (I.R →L[ℝ] I.R)) (1 : (I.R →L[ℝ] I.R)ˣ) :=
      contDiffAt_ring_inverse ℝ (1 : (I.R →L[ℝ] I.R)ˣ)
    rw [Units.val_one, ← hAz0] at h1
    exact h1.comp z₀ hA_smooth
  have hcomb : ContDiffAt ℝ ∞
      (fun x => (Ring.inverse (A (z x))) (e₀.symm (g.tube.pt (baseMap B a (z x)) x₁ (w x)))) x₀ :=
    (hAinv.comp x₀ hz).clm_apply (e₀.symm.contDiff.contDiffAt.comp x₀ hw_x1)
  refine hcomb.congr_of_eventuallyEq ?_
  have hAunit : ∀ᶠ u in 𝓝 z₀, IsUnit (A u) :=
    hA_smooth.continuousAt.eventually (Units.isOpen.mem_nhds (by rw [hAz0]; exact isUnit_one))
  filter_upwards [hz.continuousAt.eventually hAunit] with x hx
  have hAx : A (z x) ((B.e a ((B.bundle.S.chart a).symm (z x))).symm (w x)) =
      e₀.symm (g.tube.pt (baseMap B a (z x)) x₁ (w x)) := by
    change e₀.symm (g.tube.pt (baseMap B a (z x)) x₁
      (B.e a ((B.bundle.S.chart a).symm (z x))
        ((B.e a ((B.bundle.S.chart a).symm (z x))).symm (w x)))) = _
    rw [ContinuousLinearEquiv.apply_symm_apply]
  rw [← hAx]
  have hinv_mul : Ring.inverse (A (z x)) * A (z x) = 1 := Ring.inverse_mul_cancel _ hx
  simpa [ContinuousLinearMap.mul_apply] using
    (congrArg (fun f : I.R →L[ℝ] I.R => f ((B.e a ((B.bundle.S.chart a).symm (z x))).symm (w x)))
      hinv_mul).symm

/-- Continuity of `(B.e a (chart_a⁻¹ y)).symm (w y)` on a chart target, using ONLY `B.e_cont`. -/
lemma frameSymm_apply_continuousAt {I : Context} {g : G I} (hg : g.Good) {p : g.D.P}
    (B : BundleData I g p) (a : B.A)
    {w : PlaneCoord → I.V} {y₀ : PlaneCoord} (hy₀ : y₀ ∈ (B.bundle.S.chart a).target)
    (hw : letI := I.J.ac.manifold
      ContinuousAt (fun y => (⟨baseMap B a y, w y⟩ : I.TX)) y₀) :
    ContinuousAt (fun y => (B.e a ((B.bundle.S.chart a).symm y)).symm (w y)) y₀ := by
  letI := I.J.ac.manifold
  letI : FiniteDimensional ℝ I.V := I.J.ac.finite
  have htube := hg.2.2.2.1
  set x₁ : I.X := baseMap B a y₀
  have hdiag : (x₁, x₁) ∈ g.tube.target := by
    have h0 := htube.2.2.2.2.2.1 x₁
    have h1 := htube.2.2.2.2.2.2.1 ⟨x₁, 0⟩ h0.1
    simpa [h0.2.1] using h1.1
  have hpt_cont : ContinuousAt
      (fun t : I.TX × I.X => (⟨t.2, g.tube.pt t.1.1 t.2 t.1.2⟩ : I.TX)) (⟨x₁, w y₀⟩, x₁) := by
    have hproj_cont : Continuous (fun t : I.TX => t.1) :=
      FiberBundle.continuous_proj I.V (TangentSpace 𝓘(ℝ, I.V))
    have hopen : IsOpen {t : I.TX × I.X | (t.1.1, t.2) ∈ g.tube.target} :=
      htube.2.1.preimage ((hproj_cont.comp continuous_fst).prod_mk continuous_snd)
    exact (htube.2.2.2.2.1.contMDiffAt (hopen.mem_nhds hdiag)).continuousAt
  have htriv : ∀ {v : PlaneCoord → I.V},
      ContinuousAt (fun y => (⟨x₁, v y⟩ : I.TX)) y₀ → ContinuousAt v y₀ := by
    intro v hv
    have h1 := ((FiberBundle.continuousAt_totalSpace I.V (fun y => (⟨x₁, v y⟩ : I.TX))).mp hv).2
    have heq : (fun y => ((trivializationAt I.V (TangentSpace 𝓘(ℝ, I.V)) x₁)
        (⟨x₁, v y⟩ : I.TX)).2) = v := by
      funext y
      change ((tangentBundleCore 𝓘(ℝ, I.V) I.X).coordChange (achart I.V x₁) (achart I.V x₁) x₁) (v y) = v y
      exact (tangentBundleCore 𝓘(ℝ, I.V) I.X).coordChange_self (achart I.V x₁) x₁
        (mem_chart_source I.V x₁) (v y)
    rwa [heq] at h1
  have hw_x1 : ContinuousAt (fun y => g.tube.pt (baseMap B a y) x₁ (w y)) y₀ :=
    htriv (ContinuousAt.comp (f := fun y : PlaneCoord => ((⟨baseMap B a y, w y⟩ : I.TX), x₁))
      hpt_cont (hw.prod continuousAt_const))
  let M : PlaneCoord → (I.R →L[ℝ] I.V) := fun u =>
    ((g.tube.pt (baseMap B a u) x₁).toLinearMap.comp
      (B.e a ((B.bundle.S.chart a).symm u)).toLinearMap).toContinuousLinearMap
  have hM_apply : ∀ r : I.R, ContinuousAt (fun u => M u r) y₀ := by
    intro r
    have hmem : (B.bundle.S.chart a).symm y₀ ∈ (B.bundle.S.chart a).source :=
      (B.bundle.S.chart a).map_target hy₀
    have hec : ContinuousAt (fun u => (⟨baseMap B a u, B.e a ((B.bundle.S.chart a).symm u) r⟩ : I.TX)) y₀ :=
      ((B.e_cont a r).continuousAt ((B.chart_holo a).1.mem_nhds hmem)).comp
        ((chartSymm_contMDiffOn B a).contMDiffAt ((B.bundle.S.isOpen_target a).mem_nhds hy₀)).continuousAt
    have hpt_r : ContinuousAt
        (fun t : I.TX × I.X => (⟨t.2, g.tube.pt t.1.1 t.2 t.1.2⟩ : I.TX))
        (⟨x₁, B.e a ((B.bundle.S.chart a).symm y₀) r⟩, x₁) := by
      have hproj_cont : Continuous (fun t : I.TX => t.1) :=
        FiberBundle.continuous_proj I.V (TangentSpace 𝓘(ℝ, I.V))
      have hopen : IsOpen {t : I.TX × I.X | (t.1.1, t.2) ∈ g.tube.target} :=
        htube.2.1.preimage ((hproj_cont.comp continuous_fst).prod_mk continuous_snd)
      exact (htube.2.2.2.2.1.contMDiffAt (hopen.mem_nhds hdiag)).continuousAt
    exact htriv (ContinuousAt.comp
      (f := fun y : PlaneCoord => ((⟨baseMap B a y, B.e a ((B.bundle.S.chart a).symm y) r⟩ : I.TX), x₁))
      hpt_r (hec.prod continuousAt_const))
  have hM_cont : ContinuousAt M y₀ := by
    have hsum : M = fun u =>
        ∑ k : Fin (Module.finrank ℝ I.V),
          (ContinuousLinearMap.proj (R := ℝ) k).smulRight (M u (Pi.single k 1)) := by
      funext u; ext r
      simp only [ContinuousLinearMap.sum_apply, ContinuousLinearMap.smulRight_apply,
        ContinuousLinearMap.proj_apply]
      conv_lhs => rw [← Finset.univ_sum_single r]
      rw [map_sum]
      refine Finset.sum_congr rfl fun k _ => ?_
      rw [← map_smul]; congr 1; rw [← Pi.single_smul, smul_eq_mul, mul_one]
    rw [hsum]
    exact tendsto_finset_sum _ fun k _ =>
      (ContinuousLinearMap.smulRightL ℝ I.R I.V (ContinuousLinearMap.proj (R := ℝ) k)).continuous.continuousAt.comp
        (hM_apply (Pi.single k 1))
  let e₀ : I.R ≃L[ℝ] I.V := B.e a ((B.bundle.S.chart a).symm y₀)
  have hMz0 : M y₀ = e₀.toContinuousLinearMap := by
    ext r; exact (htube.2.2.2.2.2.1 x₁).2.2.2 _
  let A : PlaneCoord → (I.R →L[ℝ] I.R) := fun u => e₀.symm.toContinuousLinearMap.comp (M u)
  have hA_cont : ContinuousAt A y₀ :=
    ((ContinuousLinearMap.compL ℝ I.R I.V I.R) e₀.symm.toContinuousLinearMap).continuous.continuousAt.comp
      hM_cont
  have hAz0 : A y₀ = 1 := by ext r; simp [A, hMz0]
  have hAinv : ContinuousAt (fun u => Ring.inverse (A u)) y₀ := by
    have h1 : ContinuousAt (Ring.inverse : (I.R →L[ℝ] I.R) → (I.R →L[ℝ] I.R)) (1 : (I.R →L[ℝ] I.R)ˣ) :=
      (contDiffAt_ring_inverse (n := ∞) ℝ (1 : (I.R →L[ℝ] I.R)ˣ)).continuousAt
    rw [Units.val_one, ← hAz0] at h1
    exact h1.comp hA_cont
  have hcomb : ContinuousAt
      (fun y => (Ring.inverse (A y)) (e₀.symm (g.tube.pt (baseMap B a y) x₁ (w y)))) y₀ :=
    (isBoundedBilinearMap_apply (𝕜 := ℝ) (E := I.R) (F := I.R)).continuous.continuousAt.comp
      (hAinv.prod (e₀.symm.continuous.continuousAt.comp hw_x1))
  refine hcomb.congr ?_
  have hAunit : ∀ᶠ u in 𝓝 y₀, IsUnit (A u) :=
    hA_cont.eventually (Units.isOpen.mem_nhds (by rw [hAz0]; exact isUnit_one))
  filter_upwards [hAunit] with y hy
  have hAy : A y ((B.e a ((B.bundle.S.chart a).symm y)).symm (w y)) =
      e₀.symm (g.tube.pt (baseMap B a y) x₁ (w y)) := by
    change e₀.symm (g.tube.pt (baseMap B a y) x₁
      (B.e a ((B.bundle.S.chart a).symm y)
        ((B.e a ((B.bundle.S.chart a).symm y)).symm (w y)))) = _
    rw [ContinuousLinearEquiv.apply_symm_apply]
  rw [← hAy]
  have hinv_mul : Ring.inverse (A y) * A y = 1 := Ring.inverse_mul_cancel _ hy
  simpa [ContinuousLinearMap.mul_apply] using
    (congrArg (fun f : I.R →L[ℝ] I.R => f ((B.e a ((B.bundle.S.chart a).symm y)).symm (w y)))
      hinv_mul)

end ImplicitAtlas.Impl.Full.GW.AtlasRegularity.GeometricFamily.Fredholm.NearbyIndex.Formula.Compare
end
