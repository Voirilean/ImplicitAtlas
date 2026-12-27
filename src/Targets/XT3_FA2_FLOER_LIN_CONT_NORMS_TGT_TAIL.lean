import ImplicitAtlas.Impl.Full.XP.Completion.FredholmAnalysis.FloerLinearization.Continuity.Norms.TgtTail.Main
import ImplicitAtlas.Specs.Full.EL.FloerNormContinuityPieces

open ImplicitAtlas.Full.EL

theorem verify_XT3_FA2_FLOER_LIN_CONT_NORMS_TGT_TAIL
    (hl : FloerLocalMultiplierContinuity) (ht : FloerTailMultiplierContinuity)
    (hc : FloerUniformCompositionBound) :
    ∀ (T : FloerTarget) (p q : FloerEnd T) (k : ℕ) (δ : ℝ)
      (x₀ : FloerParameterFiber T p q k δ) (U : Set (FloerParameterFiber T p q k δ)),
      letI : TopologicalSpace (FloerParameterFiber T p q k δ) := FloerOperatorTopology T p q k δ
      IsOpen U → x₀ ∈ U →
      ∀ (g : FloerGeometricTrivialization x₀ U) (R : ℕ) (a : FloerStage T p q k δ R)
        (ha : a.includeData ∈ U) (ε : ℝ), 0 < ε →
        ∃ O : Set (FloerStage T p q k δ R),
          @IsOpen _ (FloerStage.standard T p q k δ R) O ∧ a ∈ O ∧
          ∀ (b : FloerStage T p q k δ R), b ∈ O → ∀ (hb : b.includeData ∈ U)
            (w : g.Y) (η₀ : FloerForms x₀.1.raw),
            g.toTrivialization.tgtRef.rel w η₀ →
            ∀ d : Fin 2,
              |(∑ sgn : Bool, floerTailNorm (k - 1) δ
                  (g.toTrivialization.tgtModel ⟨b.includeData, hb⟩).choice.cut
                  (b.includeData.1.raw.tubeExpr sgn
                    ((g.toTrivialization.tgtModel ⟨b.includeData, hb⟩).choice.tube sgn)
                    (fun y => floerTransportForm
                      (g.toTrivialization.tgtTransport ⟨b.includeData, hb⟩) η₀ y (planeDir d)))) -
               (∑ sgn : Bool, floerTailNorm (k - 1) δ
                  (g.toTrivialization.tgtModel ⟨a.includeData, ha⟩).choice.cut
                  (a.includeData.1.raw.tubeExpr sgn
                    ((g.toTrivialization.tgtModel ⟨a.includeData, ha⟩).choice.tube sgn)
                    (fun y => floerTransportForm
                      (g.toTrivialization.tgtTransport ⟨a.includeData, ha⟩) η₀ y (planeDir d))))| ≤
                ε * ‖w‖ :=
  @ImplicitAtlas.Impl.Full.XP.Completion.FredholmAnalysis.FloerLinearization.Continuity.Norms.TgtTail.proved hl ht hc
