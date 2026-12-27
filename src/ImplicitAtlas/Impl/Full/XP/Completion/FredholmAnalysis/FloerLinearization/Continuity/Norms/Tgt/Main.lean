import ImplicitAtlas.Specs.Full.EL.FloerNormContinuityPieces
import ImplicitAtlas.Impl.Full.XP.Completion.FredholmAnalysis.FloerLinearization.Continuity.Norms.TgtPatch.Main
import ImplicitAtlas.Impl.Full.XP.Completion.FredholmAnalysis.FloerLinearization.Continuity.Norms.TgtTail.Main

noncomputable section
open Filter Topology ImplicitAtlas.Full.EL ImplicitAtlas.Full.AN

namespace ImplicitAtlas.Impl.Full.XP.Completion.FredholmAnalysis.FloerLinearization.Continuity.Norms.Tgt

theorem proved (hl : FloerLocalMultiplierContinuity) (ht : FloerTailMultiplierContinuity)
    (hc : FloerUniformCompositionBound) :
    FloerGeometricTgtNormsContinuous := by
  intro T p q k δ x₀ U hU hx₀ g x₁ ε hε
  letI : TopologicalSpace (FloerParameterFiber T p q k δ) := FloerOperatorTopology T p q k δ
  let V : Set (FloerParameterFiber T p q k δ) :=
    {x | ∃ hx : x ∈ U, ∃ η : ℝ, 0 < η ∧
      ∀ w : g.Y, |‖g.toTrivialization.tgtIso ⟨x, hx⟩ w‖ - ‖g.toTrivialization.tgtIso x₁ w‖| ≤
        (ε - η) * ‖w‖}
  have hx₁V : x₁.1 ∈ V := by
    refine ⟨x₁.2, ε / 2, half_pos hε, fun w => ?_⟩
    rw [sub_self, abs_zero]
    exact mul_nonneg (by linarith) (norm_nonneg w)
  have hVopen : IsOpen V := by
    rw [FloerStage.open_iff_late V 0]
    intro R _
    letI : TopologicalSpace (FloerStage T p q k δ R) := FloerStage.standard T p q k δ R
    rw [isOpen_iff_forall_mem_open]
    intro a haV
    rcases haV with ⟨haU, η, hηpos, hη⟩
    obtain ⟨O₁, hO₁open, haO₁, hO₁⟩ :=
      TgtPatch.proved hl hc T p q k δ x₀ U hU hx₀ g R a haU (η / 8) (by linarith)
    obtain ⟨O₂, hO₂open, haO₂, hO₂⟩ :=
      TgtTail.proved hl ht hc T p q k δ x₀ U hU hx₀ g R a haU (η / 8) (by linarith)
    have hO₃open : IsOpen (FloerStage.includeData ⁻¹' U) :=
      hU.preimage (@FloerStage.continuous_includeData T p q k δ R)
    refine ⟨O₁ ∩ O₂ ∩ (FloerStage.includeData ⁻¹' U), ?_, (hO₁open.inter hO₂open).inter hO₃open,
      ⟨⟨haO₁, haO₂⟩, haU⟩⟩
    intro b ⟨⟨hb₁, hb₂⟩, hbU⟩
    refine ⟨hbU, η / 2, half_pos hηpos, fun w => ?_⟩
    obtain ⟨η₀, hη₀⟩ := g.toTrivialization.tgtRef.isRealization.exists_rep w
    have hnorm_b : ‖g.toTrivialization.tgtIso ⟨b.includeData, hbU⟩ w‖ =
        (g.toTrivialization.tgtModel ⟨b.includeData, hbU⟩).choice.targetNorm
          (floerTransportForm (g.toTrivialization.tgtTransport ⟨b.includeData, hbU⟩) η₀) :=
      (g.toTrivialization.tgtModel ⟨b.includeData, hbU⟩).isRealization.norm_rep _ _
        (g.toTrivialization.tgt_rep ⟨b.includeData, hbU⟩ w η₀ hη₀)
    have hnorm_a : ‖g.toTrivialization.tgtIso ⟨a.includeData, haU⟩ w‖ =
        (g.toTrivialization.tgtModel ⟨a.includeData, haU⟩).choice.targetNorm
          (floerTransportForm (g.toTrivialization.tgtTransport ⟨a.includeData, haU⟩) η₀) :=
      (g.toTrivialization.tgtModel ⟨a.includeData, haU⟩).isRealization.norm_rep _ _
        (g.toTrivialization.tgt_rep ⟨a.includeData, haU⟩ w η₀ hη₀)
    have hdiff :
        |‖g.toTrivialization.tgtIso ⟨b.includeData, hbU⟩ w‖ -
          ‖g.toTrivialization.tgtIso ⟨a.includeData, haU⟩ w‖| ≤ (η / 2) * ‖w‖ := by
      rw [hnorm_b, hnorm_a]
      unfold FloerNormChoice.targetNorm FloerNormChoice.alongNorm
      rw [← Finset.sum_sub_distrib]
      refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
      have hterm : ∀ d : Fin 2,
          |((∑ j, chartSobolevNormVec
              ((g.toTrivialization.tgtModel ⟨b.includeData, hbU⟩).choice.patch j).region
              (b.includeData.1.raw.k - 1) 2
              (((g.toTrivialization.tgtModel ⟨b.includeData, hbU⟩).choice.patch j).expr
                (fun y => floerTransportForm
                  (g.toTrivialization.tgtTransport ⟨b.includeData, hbU⟩) η₀ y (planeDir d)))) +
            ∑ sgn : Bool, floerTailNorm (b.includeData.1.raw.k - 1) b.includeData.1.raw.δ
              (g.toTrivialization.tgtModel ⟨b.includeData, hbU⟩).choice.cut
              (b.includeData.1.raw.tubeExpr sgn
                ((g.toTrivialization.tgtModel ⟨b.includeData, hbU⟩).choice.tube sgn)
                (fun y => floerTransportForm
                  (g.toTrivialization.tgtTransport ⟨b.includeData, hbU⟩) η₀ y (planeDir d)))) -
           ((∑ j, chartSobolevNormVec
              ((g.toTrivialization.tgtModel ⟨a.includeData, haU⟩).choice.patch j).region
              (a.includeData.1.raw.k - 1) 2
              (((g.toTrivialization.tgtModel ⟨a.includeData, haU⟩).choice.patch j).expr
                (fun y => floerTransportForm
                  (g.toTrivialization.tgtTransport ⟨a.includeData, haU⟩) η₀ y (planeDir d)))) +
            ∑ sgn : Bool, floerTailNorm (a.includeData.1.raw.k - 1) a.includeData.1.raw.δ
              (g.toTrivialization.tgtModel ⟨a.includeData, haU⟩).choice.cut
              (a.includeData.1.raw.tubeExpr sgn
                ((g.toTrivialization.tgtModel ⟨a.includeData, haU⟩).choice.tube sgn)
                (fun y => floerTransportForm
                  (g.toTrivialization.tgtTransport ⟨a.includeData, haU⟩) η₀ y (planeDir d))))| ≤
            (η / 4) * ‖w‖ := by
        intro d
        have hp := hO₁ b hb₁ hbU w η₀ hη₀ d
        have ht' := hO₂ b hb₂ hbU w η₀ hη₀ d
        have hsplit : ∀ (p₁ t₁ p₂ t₂ : ℝ), |(p₁ + t₁) - (p₂ + t₂)| ≤ |p₁ - p₂| + |t₁ - t₂| := by
          intro p₁ t₁ p₂ t₂
          have : (p₁ + t₁) - (p₂ + t₂) = (p₁ - p₂) + (t₁ - t₂) := by ring
          rw [this]
          exact abs_add_le _ _
        exact (hsplit _ _ _ _).trans ((add_le_add hp ht').trans (by linarith))
      calc ∑ d : Fin 2,
            |((∑ j, chartSobolevNormVec
                ((g.toTrivialization.tgtModel ⟨b.includeData, hbU⟩).choice.patch j).region
                (b.includeData.1.raw.k - 1) 2
                (((g.toTrivialization.tgtModel ⟨b.includeData, hbU⟩).choice.patch j).expr
                  (fun y => floerTransportForm
                    (g.toTrivialization.tgtTransport ⟨b.includeData, hbU⟩) η₀ y (planeDir d)))) +
              ∑ sgn : Bool, floerTailNorm (b.includeData.1.raw.k - 1) b.includeData.1.raw.δ
                (g.toTrivialization.tgtModel ⟨b.includeData, hbU⟩).choice.cut
                (b.includeData.1.raw.tubeExpr sgn
                  ((g.toTrivialization.tgtModel ⟨b.includeData, hbU⟩).choice.tube sgn)
                  (fun y => floerTransportForm
                    (g.toTrivialization.tgtTransport ⟨b.includeData, hbU⟩) η₀ y (planeDir d)))) -
             ((∑ j, chartSobolevNormVec
                ((g.toTrivialization.tgtModel ⟨a.includeData, haU⟩).choice.patch j).region
                (a.includeData.1.raw.k - 1) 2
                (((g.toTrivialization.tgtModel ⟨a.includeData, haU⟩).choice.patch j).expr
                  (fun y => floerTransportForm
                    (g.toTrivialization.tgtTransport ⟨a.includeData, haU⟩) η₀ y (planeDir d)))) +
              ∑ sgn : Bool, floerTailNorm (a.includeData.1.raw.k - 1) a.includeData.1.raw.δ
                (g.toTrivialization.tgtModel ⟨a.includeData, haU⟩).choice.cut
                (a.includeData.1.raw.tubeExpr sgn
                  ((g.toTrivialization.tgtModel ⟨a.includeData, haU⟩).choice.tube sgn)
                  (fun y => floerTransportForm
                    (g.toTrivialization.tgtTransport ⟨a.includeData, haU⟩) η₀ y (planeDir d))))|
            ≤ ∑ _d : Fin 2, (η / 4) * ‖w‖ := Finset.sum_le_sum fun d _ => hterm d
        _ = (η / 2) * ‖w‖ := by simp [Fin.sum_univ_two]; ring
    have htri :
        |‖g.toTrivialization.tgtIso ⟨b.includeData, hbU⟩ w‖ -
          ‖g.toTrivialization.tgtIso x₁ w‖| ≤
        |‖g.toTrivialization.tgtIso ⟨b.includeData, hbU⟩ w‖ -
          ‖g.toTrivialization.tgtIso ⟨a.includeData, haU⟩ w‖| +
        |‖g.toTrivialization.tgtIso ⟨a.includeData, haU⟩ w‖ -
          ‖g.toTrivialization.tgtIso x₁ w‖| := by
      have : ‖g.toTrivialization.tgtIso ⟨b.includeData, hbU⟩ w‖ -
          ‖g.toTrivialization.tgtIso x₁ w‖ =
          (‖g.toTrivialization.tgtIso ⟨b.includeData, hbU⟩ w‖ -
            ‖g.toTrivialization.tgtIso ⟨a.includeData, haU⟩ w‖) +
          (‖g.toTrivialization.tgtIso ⟨a.includeData, haU⟩ w‖ -
            ‖g.toTrivialization.tgtIso x₁ w‖) := by ring
      rw [this]
      exact abs_add_le _ _
    have h2 := hη w
    linarith
  have hsubOpen : IsOpen ((Subtype.val : U → FloerParameterFiber T p q k δ) ⁻¹' V) :=
    hVopen.preimage continuous_subtype_val
  filter_upwards [hsubOpen.mem_nhds hx₁V] with x hxV w
  rcases hxV with ⟨hxU, η, hηpos, hη⟩
  have hx_eq : (⟨x.1, hxU⟩ : U) = x := Subtype.ext rfl
  rw [hx_eq] at hη
  have := hη w
  have hnw := norm_nonneg w
  nlinarith

end ImplicitAtlas.Impl.Full.XP.Completion.FredholmAnalysis.FloerLinearization.Continuity.Norms.Tgt
end
