import ImplicitAtlas.Impl.Full.GW.AtlasRegularity.GeometricFamily.Fibres.Pieces.Words
noncomputable section
open scoped Manifold ContDiff ENNReal
open ImplicitAtlas.Full ImplicitAtlas.Full.GW ImplicitAtlas.Full.GW.Vertical
open ImplicitAtlas.Full.GW.AtlasRegularityStages ImplicitAtlas.Full.GW.AtlasFamily
open ImplicitAtlas.Full.GW.AtlasFamilyFibresSpaces ImplicitAtlas.Full.GW.AtlasFamilyFibresPieces
open Set Topology Filter MeasureTheory AN EL DM

namespace ImplicitAtlas.Impl.Full.GW.AtlasRegularity.GeometricFamily.Fibres.Pieces
set_option maxHeartbeats 1600000
set_option maxRecDepth 3000
set_option synthInstance.maxHeartbeats 200000

variable {ι : Type} [Fintype ι] {U V : Set PlaneCoord} {k : ℕ} {f : Raw ι} {J : Jets ι}

-- Adapted from HoferGluing/ChoiceIndep/Tube/Ctrl/Anal/NeckBoxHelpers,
-- using chartJetNormPow directly on the original chart measure.
private theorem chartWeakDeriv_translate {U : Set PlaneCoord} (hU : IsOpen U) (v₀ d : PlaneCoord)
    {f g : PlaneCoord → ℝ} (hfg : chartWeakDeriv U d f g) :
    chartWeakDeriv ((fun y => y + v₀) ⁻¹' U) d (fun y => f (y + v₀)) (fun y => g (y + v₀)) := by
  have hloc : ∀ {h : PlaneCoord → ℝ}, LocallyIntegrableOn h U volume →
      LocallyIntegrableOn (fun y => h (y + v₀)) ((fun y => y + v₀) ⁻¹' U) volume := by
    intro h hh x hx
    obtain ⟨s, hs, hint⟩ := hh (x + v₀) hx
    rw [nhdsWithin_eq_nhds.2 (hU.mem_nhds hx)] at hs
    obtain ⟨r, hr, hball⟩ := Metric.mem_nhds_iff.1 hs
    refine ⟨Metric.ball x r, nhdsWithin_le_nhds (Metric.ball_mem_nhds x hr), ?_⟩
    have hmp : MeasurePreserving (fun y : PlaneCoord => y + v₀) volume volume :=
      measurePreserving_add_right volume v₀
    have hsub : (fun y => y + v₀) '' Metric.ball x r ⊆ s := by
      rintro _ ⟨y, hy, rfl⟩
      refine hball ?_
      simpa [Metric.mem_ball, dist_eq_norm, add_sub_add_right_eq_sub] using hy
    have h1 : IntegrableOn h ((fun y => y + v₀) '' Metric.ball x r) volume := hint.mono_set hsub
    have heq : (fun y => y + v₀) ⁻¹' ((fun y => y + v₀) '' Metric.ball x r) = Metric.ball x r :=
      Set.preimage_image_eq _ (add_left_injective v₀)
    have h2 := (hmp.integrableOn_comp_preimage (Homeomorph.addRight v₀).measurableEmbedding
      (s := (fun y => y + v₀) '' Metric.ball x r)).2 h1
    rwa [heq] at h2
  refine ⟨hloc hfg.1, hloc hfg.2.1, fun φ hφ => ?_⟩
  let ψ : PlaneCoord → ℝ := fun z => φ (z - v₀)
  have hψ_sm : ∀ m : ℕ, ContDiff ℝ m ψ := fun m =>
    (hφ.1 m).comp (contDiff_id.sub contDiff_const)
  have hψ_supp : tsupport ψ = (fun y => y + v₀) '' tsupport φ := by
    have h1 : Function.support ψ = (fun y => y + v₀) '' Function.support φ := by
      ext z
      simp only [Function.mem_support, Set.mem_image, ψ]
      constructor
      · intro hz; exact ⟨z - v₀, hz, sub_add_cancel z v₀⟩
      · rintro ⟨y, hy, rfl⟩; simpa only [add_sub_cancel_right] using hy
    change closure (Function.support ψ) = (Homeomorph.addRight v₀) '' closure (Function.support φ)
    rw [(Homeomorph.addRight v₀).image_closure]
    exact congrArg closure h1
  have hψ_test : IsChartTestFunction U ψ := by
    refine ⟨hψ_sm, ?_, ?_⟩
    · change IsCompact (tsupport ψ); rw [hψ_supp]; exact hφ.2.1.image (continuous_id.add continuous_const)
    · rw [hψ_supp]
      rintro _ ⟨y, hy, rfl⟩
      exact hφ.2.2 hy
  have hfderiv : ∀ y, fderiv ℝ φ y d = fderiv ℝ ψ (y + v₀) d := fun y => by
    have h1 : HasFDerivAt ψ ((fderiv ℝ φ y).comp (ContinuousLinearMap.id ℝ PlaneCoord)) (y + v₀) := by
      have hφ' : HasFDerivAt φ (fderiv ℝ φ y) (y + v₀ - v₀) := by
        rw [add_sub_cancel_right]
        exact ((hφ.1 1).differentiable (by norm_num) y).hasFDerivAt
      have hsub' : HasFDerivAt (fun z : PlaneCoord => z - v₀) (ContinuousLinearMap.id ℝ PlaneCoord) (y + v₀) :=
        (hasFDerivAt_id (y + v₀)).sub_const v₀
      exact hφ'.comp (y + v₀) hsub'
    rw [h1.fderiv]; rfl
  have hmp : MeasurePreserving (fun y : PlaneCoord => y + v₀) volume volume :=
    measurePreserving_add_right volume v₀
  have hL : (∫ y in (fun y => y + v₀) ⁻¹' U, f (y + v₀) * fderiv ℝ φ y d) =
      ∫ z in U, f z * fderiv ℝ ψ z d := by
    have h1 : (∫ y in (fun y => y + v₀) ⁻¹' U, f (y + v₀) * fderiv ℝ φ y d) =
        ∫ y in (fun y => y + v₀) ⁻¹' U, f (y + v₀) * fderiv ℝ ψ (y + v₀) d :=
      setIntegral_congr_fun (hU.preimage (continuous_id.add continuous_const)).measurableSet
        fun y _ => by rw [hfderiv y]
    rw [h1]
    exact hmp.setIntegral_preimage_emb (Homeomorph.addRight v₀).measurableEmbedding
      (fun z => f z * fderiv ℝ ψ z d) U
  have hR : (∫ y in (fun y => y + v₀) ⁻¹' U, g (y + v₀) * φ y) = ∫ z in U, g z * ψ z := by
    have h1 : (∫ y in (fun y => y + v₀) ⁻¹' U, g (y + v₀) * φ y) =
        ∫ y in (fun y => y + v₀) ⁻¹' U, g (y + v₀) * ψ (y + v₀) :=
      setIntegral_congr_fun (hU.preimage (continuous_id.add continuous_const)).measurableSet
        fun y _ => by simp only [ψ, add_sub_cancel_right]
    rw [h1]
    exact hmp.setIntegral_preimage_emb (Homeomorph.addRight v₀).measurableEmbedding
      (fun z => g z * ψ z) U
  rw [hL, hR]
  exact hfg.2.2 ψ hψ_test

private theorem word_translate {U : Set PlaneCoord} (hU : IsOpen U) (v₀ : PlaneCoord) :
    ∀ (w : List PlaneCoord) {f g : PlaneCoord → ℝ},
      chartWeakDerivWord U w f g →
      chartWeakDerivWord ((fun y => y + v₀) ⁻¹' U) w (fun y => f (y + v₀)) (fun y => g (y + v₀))
  | [], f, g, h => by
    have hmp : MeasurePreserving (fun y : PlaneCoord => y + v₀) volume volume :=
      measurePreserving_add_right volume v₀
    change f =ᵐ[volume.restrict U] g at h
    have h1 : ∀ᵐ z ∂volume, z ∈ U → f z = g z := (ae_restrict_iff' hU.measurableSet).1 h
    have h2 : ∀ᵐ y ∂volume, y + v₀ ∈ U → f (y + v₀) = g (y + v₀) := hmp.quasiMeasurePreserving.ae h1
    change (fun y => f (y + v₀)) =ᵐ[volume.restrict ((fun y => y + v₀) ⁻¹' U)] (fun y => g (y + v₀))
    exact (ae_restrict_iff' (hU.preimage (continuous_id.add continuous_const)).measurableSet).2 h2
  | d :: w, _, _, ⟨m, hw, hd⟩ =>
    ⟨fun y => m (y + v₀), word_translate hU v₀ w hw, chartWeakDeriv_translate hU v₀ d hd⟩

/-- Translation preserves `IsChartSobolev` and does not increase `chartSobolevENorm`. -/
theorem chartSobolev_translate {U : Set PlaneCoord} (hU : IsOpen U) (v₀ : PlaneCoord) {k : ℕ}
    {f : PlaneCoord → ℝ} (hf : IsChartSobolev U k 2 f) :
    IsChartSobolev ((fun y => y + v₀) ⁻¹' U) k 2 (fun y => f (y + v₀)) ∧
    chartSobolevENorm ((fun y => y + v₀) ⁻¹' U) k 2 (fun y => f (y + v₀)) ≤
      chartSobolevENorm U k 2 f := by
  have hmp : MeasurePreserving (fun y : PlaneCoord => y + v₀) volume volume :=
    measurePreserving_add_right volume v₀
  have hjet_trans : ∀ {G : ℕ × ℕ → PlaneCoord → ℝ},
      HasChartWeakJet U k 2 f G →
      HasChartWeakJet ((fun y => y + v₀) ⁻¹' U) k 2 (fun y => f (y + v₀)) (fun ab y => G ab (y + v₀)) ∧
      chartJetNormPow ((fun y => y + v₀) ⁻¹' U) k 2 (fun ab y => G ab (y + v₀)) =
        chartJetNormPow U k 2 G := by
    intro G hG
    refine ⟨fun ab hab => ⟨word_translate hU v₀ _ (hG ab hab).1, ?_⟩, ?_⟩
    · have hmeas : AEStronglyMeasurable (fun y => G ab (y + v₀))
          (volume.restrict ((fun y => y + v₀) ⁻¹' U)) :=
        (hG ab hab).2.1.comp_quasiMeasurePreserving
          (hmp.restrict_preimage_emb (Homeomorph.addRight v₀).measurableEmbedding U).quasiMeasurePreserving
      refine ⟨hmeas, ?_⟩
      have hsn : eLpNorm (fun y => G ab (y + v₀)) 2 (volume.restrict ((fun y => y + v₀) ⁻¹' U)) =
          eLpNorm (G ab) 2 (volume.restrict U) :=
        eLpNorm_comp_measurePreserving (hG ab hab).2.1
          (hmp.restrict_preimage_emb (Homeomorph.addRight v₀).measurableEmbedding U)
      rw [hsn]; exact (hG ab hab).2.2
    · unfold chartJetNormPow
      refine Finset.sum_congr rfl fun ab _ => ?_
      exact hmp.setLIntegral_comp_preimage_emb (Homeomorph.addRight v₀).measurableEmbedding
        (fun z => (‖G ab z‖₊ : ℝ≥0∞) ^ (2:ℝ≥0∞).toReal) U
  refine ⟨?_, ?_⟩
  · obtain ⟨G, hG⟩ := hf
    exact ⟨fun ab y => G ab (y + v₀), (hjet_trans hG).1⟩
  · unfold chartSobolevENorm
    refine ENNReal.rpow_le_rpow ?_ (by norm_num)
    unfold chartSobolevNormPow
    refine le_iInf₂ fun G hG => ?_
    obtain ⟨hG', heq⟩ := hjet_trans hG
    rw [← heq]
    exact iInf₂_le (fun ab y => G ab (y + v₀)) hG'
end ImplicitAtlas.Impl.Full.GW.AtlasRegularity.GeometricFamily.Fibres.Pieces
