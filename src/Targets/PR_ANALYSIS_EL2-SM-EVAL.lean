import ImplicitAtlas.Impl.Full.XP.TerminalAnalysis.RecoveredFredholm.SectionMoving.Evaluation

open Set Metric
open scoped ENNReal
open ImplicitAtlas.Full.EL
open ImplicitAtlas.Impl.Full.XP.TerminalAnalysis.RecoveredFredholm.SectionMoving.Evaluation

/-- Pardon, arXiv:1309.2370v6, (B.1.6)–(B.1.7) l. 6293–6298, B.4 Def B.4.1–B.4.3
l. 6564–6612: core point evaluations, linearity on the quotient, `C^{max 1 l}` representative
family with interior bounds. -/
theorem verify_PR_ANALYSIS_EL2_SM_EVAL :
    ∀ {Surf A ι : Type} [Fintype ι] [DecidableEq ι] [Fintype A] (S : ChartSystem Surf A)
      (T : BundleCocycle S ι) (k : ℕ) (q : ℝ) (l : ℕ)
      [NormedAddCommGroup (NormalizedClasses S T k (ENNReal.ofReal q))]
      [NormedSpace ℝ (NormalizedClasses S T k (ENNReal.ofReal q))],
      RealizesSectionNorm S T k (ENNReal.ofReal q) → evaluationOrder k (max 1 l) q →
      (∀ (a : A) (y : PlaneCoord), y ∈ S.core a →
          SectionEvaluationExists S T k (ENNReal.ofReal q) a ((S.chart a).symm y)) ∧
      (∀ (a : A) (y : PlaneCoord), y ∈ S.core a →
          ∀ ξ η : NormalizedClasses S T k (ENNReal.ofReal q),
            sectionValueAt S T k (ENNReal.ofReal q) a y (ξ + η) =
              sectionValueAt S T k (ENNReal.ofReal q) a y ξ +
                sectionValueAt S T k (ENNReal.ofReal q) a y η) ∧
      (∀ (a : A) (y : PlaneCoord), y ∈ S.core a →
          ∀ (c : ℝ) (ξ : NormalizedClasses S T k (ENNReal.ofReal q)),
            sectionValueAt S T k (ENNReal.ofReal q) a y (c • ξ) =
              c • sectionValueAt S T k (ENNReal.ofReal q) a y ξ) ∧
      ∀ a : A, CkValueData S T k q l a := by
  intro Surf A ι _ _ _ S T k q l _ _ hr heo
  exact ⟨fun a y hy => coreEvaluationExists S T k q l hr heo a y hy,
    fun a y hy => sectionValueAt_add S T k q l hr heo a y hy,
    fun a y hy => sectionValueAt_smul S T k q l hr heo a y hy,
    fun a => ckValueData S T k q l hr heo a⟩
