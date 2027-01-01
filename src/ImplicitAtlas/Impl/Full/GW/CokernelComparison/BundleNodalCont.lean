import ImplicitAtlas.Impl.Full.GW.CokernelComparison.ModelBanachEquiv

/-!
# Identification of `SourceBanach`/`FormBanach` with `Model a 6 2` and the nodal Fredholm operator

1. Identifies `SourceBanach M₆.H 6 2` with `M₆.U` and `M₆.Y` with `FormBanach M₆.H 6 2`.
2. For any nodal curve `a.domain.curve`, identifies `M₆.U` with the closed finite-codimensional
   nodal subspace `L ⊆ W` of the pullback bundle `B`, and pulls back `restrictedOperator D_B L`
   to a Fredholm operator `D_M : M₆.U →L[ℝ] M₆.Y` satisfying `(B.localOperator b).WeakEquation`.
-/

noncomputable section

open scoped Manifold ContDiff ENNReal BigOperators Topology
open Set Filter MeasureTheory
open ImplicitAtlas.Full ImplicitAtlas.Full.EL ImplicitAtlas.Full.GW ImplicitAtlas.Full.GW.Vertical
open ImplicitAtlas.Full.GW.Vertical.Impl
open ImplicitAtlas.Full.EL.Impl.SobolevChartCalculus
open ImplicitAtlas.Full.EL.Impl.SobolevSectionsBanach.Algebra
open ImplicitAtlas.Impl.Full.GW.AtlasRegularity.HighOrder.Dbar
open ImplicitAtlas.Impl.Full.XP.Completion.FredholmAnalysis
open ImplicitAtlas.Impl.Full.XP.TerminalAnalysis.RecoveredFredholm.SectionPoint
open ImplicitAtlas.Impl.Full.GW.AtlasRegularity.SmoothOrientChart.Banach.Sol.Core.NhdsIndex
open ImplicitAtlas.Impl.Full.GW.AtlasRegularity.GeometricFamily.Fredholm.NearbyIndex.Formula.Bundle
open ImplicitAtlas.Impl.Full.EL.CylindricalFredholm.Bounded

namespace ImplicitAtlas.Impl.Full.GW.CokernelComparison

variable {g n : ℕ} {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V]
  {X : Type} [TopologicalSpace X] [ChartedSpace V X] {W : ClosedSymplectic V X}
  {atlas : ThickeningAtlas} {J : TameJ W} {β : H₂ X}
  {ι : Type} [Fintype ι] {α : ι → ThickeningDatum g n atlas J}
  {a : ThickenedMap J β α}

theorem sourceSec_continuousOn (M₆ : Model a 6 2) {A : Type} [Fintype A]
    (B : CompactNormalizedBundle a.domain.curve.N A (Fin (Module.finrank ℝ V)))
    (e : ∀ (_ : A) (z : a.domain.curve.N),
      (Fin (Module.finrank ℝ V) → ℝ) ≃L[ℝ] TangentSpace 𝓘(ℝ, V) (a.u (a.domain.curve.ν z)))
    (center : A → X)
    (hchart : ∀ b : A, IsOpen (B.S.chart b).source ∧
      ContMDiffOn 𝓘(ℝ, ℂ) 𝓘(ℝ, PlaneCoord) ∞ (B.S.chart b) (B.S.chart b).source ∧
      ContMDiffOn 𝓘(ℝ, PlaneCoord) 𝓘(ℝ, ℂ) ∞ (B.S.chart b).symm (B.S.chart b).target) :
    letI : IsManifold 𝓘(ℝ, V) ∞ X := J.ac.manifold
    letI : FiniteDimensional ℝ V := J.ac.finite
    (∀ b z, z ∈ (B.S.chart b).source →
      a.u (a.domain.curve.ν z) ∈ (chartAt V (center b)).source ∧
      ∀ v, e b z v = cc (V := V) (center b) (a.u (a.domain.curve.ν z))
        (a.u (a.domain.curve.ν z)) ((fr V).symm v)) →
    ∀ (u : M₆.U) (b : A), ContinuousOn (sourceSec M₆ B e u b) (B.S.core b) := by
  letI : IsManifold 𝓘(ℝ, V) ∞ X := J.ac.manifold
  letI : FiniteDimensional ℝ V := J.ac.finite
  intro hframe u b
  letI : TopologicalSpace a.domain.curve.N := a.domain.curve.surface.top
  letI : IsManifold 𝓘(ℝ, ℂ) ∞ a.domain.curve.N := a.domain.curve.surface.smooth
  have hpt_cont : ContinuousOn (sourceSec M₆ B e u b) (B.S.chart b).target := by
    intro x hx
    set z := (B.S.chart b).symm x
    obtain ⟨ic, hzs, hzc⟩ := M₆.H.covers z
    let ph := chartToPartialHomeomorph (B.S.chart b) (hchart b).1 (B.S.isOpen_target b)
      (hchart b).2.1.continuousOn (hchart b).2.2.continuousOn
    let tr := ph.symm.trans (M₆.H.coord ic)
    have hdim : M₆.H.dim = Module.finrank ℝ V := by
      simpa [Module.finrank_pi] using M₆.H.frame.toLinearEquiv.finrank_eq.symm
    let F_H : V ≃L[ℝ] (Fin (Module.finrank ℝ V) → ℝ) :=
      M₆.H.frame.trans (LinearEquiv.piCongrLeft' ℝ (fun _ => ℝ) (finCongr hdim)).toContinuousLinearEquiv
    let S_u : Set a.domain.curve.N := (a.u ∘ a.domain.curve.ν) ⁻¹' (chartAt V (M₆.H.center ic)).source
    have hz_Su : z ∈ S_u := by
      have h1 := M₆.H.fits ic (M₆.H.coord ic z) (subset_closure hzc)
      rwa [(M₆.H.coord ic).left_inv hzs] at h1
    let Ω := (tr.source ∩ tr ⁻¹' M₆.H.core ic) ∩ (ph.target ∩ ph.symm ⁻¹' S_u)
    have hΩo : IsOpen Ω :=
      (tr.continuousOn.isOpen_inter_preimage tr.open_source (M₆.H.isOpen ic)).inter
        (ph.symm.continuousOn.isOpen_inter_preimage ph.open_target
          ((chartAt V (M₆.H.center ic)).open_source.preimage a.smooth.continuous))
    have hxΩ : x ∈ Ω := ⟨⟨⟨hx, hzs⟩, hzc⟩, ⟨hx, hz_Su⟩⟩
    obtain ⟨Mat, hMat_sm, hMat_eq⟩ := exists_frame_transition_matrix (Ω := Ω) (a.u ∘ a.domain.curve.ν) a.smooth
      (center b) (M₆.H.center ic) (fr V) F_H ph (hchart b).2.2 (fun y hy => hy.2.1)
      (fun y hy => (hframe b (ph.symm y) (ph.map_target hy.2.1)).1) (fun y hy => hy.2.2)
    have htr_c : ContinuousOn tr Ω := tr.continuousOn.mono fun y hy => hy.1.1
    have hc_mv : ContinuousOn (fun y => (Mat y).mulVec (fun j => M₆.H.source (M₆.ξ u) ic (finCongr hdim.symm j) (tr y))) Ω := by
      rw [continuousOn_pi]; intro i
      simp only [Matrix.mulVec, dotProduct]
      exact continuousOn_finset_sum Finset.univ fun j _ =>
        (continuousOn_pi.1 (continuousOn_pi.1 (hMat_sm 0).continuousOn i) j).mul
          (((M₆.source (M₆.ξ u)).1 ⟨u, rfl⟩ ic (finCongr hdim.symm j)).2.comp htr_c (fun y hy => hy.1.2))
    have hcongr : EqOn (sourceSec M₆ B e u b)
        (fun y => (Mat y).mulVec (fun j => M₆.H.source (M₆.ξ u) ic (finCongr hdim.symm j) (tr y))) Ω := fun y hy => by
      have hzb : (B.S.chart b).symm y ∈ (B.S.chart b).source := (B.S.chart b).map_target hy.2.1
      have hinv : (M₆.H.coord ic).symm (tr y) = (B.S.chart b).symm y := (M₆.H.coord ic).left_inv hy.1.1.2
      have hL : sourceSec M₆ B e u b y = fr V (mfderiv 𝓘(ℝ, V) 𝓘(ℝ, V) (chartAt V (center b))
          (a.u (a.domain.curve.ν (ph.symm y))) (M₆.ξ u (a.domain.curve.ν (ph.symm y)))) :=
        frame_symm_eq_fr_mfderiv (hframe b _ hzb).1 (e b _) (hframe b _ hzb).2 _
      have hR : F_H (mfderiv 𝓘(ℝ, V) 𝓘(ℝ, V) (chartAt V (M₆.H.center ic))
          (a.u (a.domain.curve.ν (ph.symm y))) (M₆.ξ u (a.domain.curve.ν (ph.symm y)))) =
          fun j => M₆.H.source (M₆.ξ u) ic (finCongr hdim.symm j) (tr y) := by
        ext j
        have hgen : ∀ z' : a.domain.curve.N, z' = ph.symm y →
            F_H (mfderiv 𝓘(ℝ, V) 𝓘(ℝ, V) (chartAt V (M₆.H.center ic)) (a.u (a.domain.curve.ν (ph.symm y)))
              (M₆.ξ u (a.domain.curve.ν (ph.symm y)))) j =
            M₆.H.frame (mfderiv 𝓘(ℝ, V) 𝓘(ℝ, V) (chartAt V (M₆.H.center ic)) (a.u (a.domain.curve.ν z'))
              (M₆.ξ u (a.domain.curve.ν z'))) (finCongr hdim.symm j) := by
          intro z' hz'; subst hz'; rfl
        exact hgen _ hinv
      dsimp only; rw [hL, ← hR]; exact hMat_eq y hy _
    exact ((hc_mv.congr hcongr).continuousAt (hΩo.mem_nhds hxΩ)).continuousWithinAt
  exact hpt_cont.mono (subset_closure.trans (B.S.relCompact_core b).2)


/-- Composing a Fredholm operator on the right with a continuous linear equivalence preserves
`fredholmCondition`. -/
theorem fredholmCondition_comp_equiv {U₁ U₂ Y : Type*}
    [NormedAddCommGroup U₁] [NormedSpace ℝ U₁] [NormedAddCommGroup U₂] [NormedSpace ℝ U₂]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    (T : U₂ →L[ℝ] Y) (e : U₁ ≃L[ℝ] U₂) (hT : fredholmCondition T) :
    fredholmCondition (T.comp e.toContinuousLinearMap) := by
  have hrange : Set.range (T.comp e.toContinuousLinearMap) = Set.range T := by
    ext y; constructor
    · rintro ⟨u, rfl⟩; exact ⟨e u, rfl⟩
    · rintro ⟨x, rfl⟩; exact ⟨e.symm x, by simp⟩
  have hker : FiniteDimensional ℝ ↥(LinearMap.ker (T.comp e.toContinuousLinearMap).toLinearMap) := by
    letI := hT.2.1
    let g_k : LinearMap.ker (T.comp e.toContinuousLinearMap).toLinearMap →ₗ[ℝ]
        LinearMap.ker T.toLinearMap :=
      { toFun := fun ⟨u, hu⟩ => ⟨e u, hu⟩
        map_add' := fun _ _ => Subtype.ext (map_add e _ _)
        map_smul' := fun _ _ => Subtype.ext (_root_.map_smul e _ _) }
    exact FiniteDimensional.of_injective g_k fun ⟨u₁, _⟩ ⟨u₂, _⟩ h =>
      Subtype.ext (e.injective (congrArg (fun x : LinearMap.ker T.toLinearMap => x.1) h))
  have hcok : FiniteDimensional ℝ (Y ⧸ LinearMap.range (T.comp e.toContinuousLinearMap).toLinearMap) := by
    have hr : LinearMap.range (T.comp e.toContinuousLinearMap).toLinearMap =
        LinearMap.range T.toLinearMap := by
      ext y; exact Set.ext_iff.1 hrange y
    rw [hr]; exact hT.2.2
  exact ⟨hrange ▸ hT.1, hker, hcok⟩

/-- Point value of a `W^{6,2}` realization element `w` agreeing a.e. on cores with `sourceSec u`. -/
theorem sourceSec_pointValue (M₆ : Model a 6 2) {A : Type} [Fintype A]
    (B : CompactNormalizedBundle a.domain.curve.N A (Fin (Module.finrank ℝ V)))
    (e : ∀ (_ : A) (z : a.domain.curve.N),
      (Fin (Module.finrank ℝ V) → ℝ) ≃L[ℝ] TangentSpace 𝓘(ℝ, V) (a.u (a.domain.curve.ν z)))
    (htrans : ∀ (b₀ b : A) (z : a.domain.curve.N),
      z ∈ (B.S.chart b₀).source → z ∈ (B.S.chart b).source →
      ∀ v, e b z ((B.T.trans b₀ b z).mulVec v) = e b₀ z v)
    (hS_atlas : SmoothNormalizedAtlas B.S B.T)
    (hsrc_cont : ∀ (u : M₆.U) (b : A), ContinuousOn (sourceSec M₆ B e u b) (B.S.core b))
    (u : M₆.U) (s : SectionFamily A (Fin (Module.finrank ℝ V)))
    (hs_compat : IsCompatibleFamily B.S B.T s)
    (hs_ae : ∀ b, s b =ᵐ[volume.restrict (B.S.core b)] sourceSec M₆ B e u b)
    (b : A) (z : a.domain.curve.N) (hz : z ∈ (B.S.chart b).source) :
    IsPointValue B.S s b z ((e b z).symm (M₆.ξ u (a.domain.curve.ν z))) := by
  obtain ⟨b₀, hzb₀, hyb₀⟩ := B.S.core_cover z
  have hp0 : IsPointValue B.S s b₀ z ((e b₀ z).symm (M₆.ξ u (a.domain.curve.ν z))) :=
    ⟨hzb₀, sourceSec M₆ B e u b₀, B.S.core b₀, B.S.isOpen_core b₀, hyb₀,
      subset_closure.trans (B.S.relCompact_core b₀).2, hsrc_cont u b₀, hs_ae b₀, by
        change (e b₀ ((B.S.chart b₀).symm (B.S.chart b₀ z))).symm
          (M₆.ξ u (a.domain.curve.ν ((B.S.chart b₀).symm (B.S.chart b₀ z)))) = _
        have hli := (B.S.chart b₀).left_inv hzb₀
        generalize (B.S.chart b₀).symm (B.S.chart b₀ z) = z' at hli ⊢
        subst hli; rfl⟩
  have hch := pointValue_change B.S B.T hS_atlas hs_compat b₀ b z _ hp0 hz
  have htr_v : (B.T.trans b₀ b z).mulVec ((e b₀ z).symm (M₆.ξ u (a.domain.curve.ν z))) =
      (e b z).symm (M₆.ξ u (a.domain.curve.ν z)) := by
    apply (e b z).injective; rw [htrans b₀ b z hzb₀ hz, (e b₀ z).apply_symm_apply, (e b z).apply_symm_apply]
  rwa [htr_v] at hch

end ImplicitAtlas.Impl.Full.GW.CokernelComparison

end
