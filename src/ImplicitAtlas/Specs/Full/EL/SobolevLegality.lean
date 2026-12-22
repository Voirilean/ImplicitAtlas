import ImplicitAtlas.Impl.Full.EL.WeakDerivatives.Uniqueness
import ImplicitAtlas.Specs.Full.EL.SectionBanach
import ImplicitAtlas.Specs.Full.EL.SectionAtlasComparison
import ImplicitAtlas.Specs.Full.EL.SectionPointValues
import ImplicitAtlas.Specs.Full.EL.SectionExpTransport
import ImplicitAtlas.Specs.Full.EL.SectionMovingIntersection

/-! Pardon B.1.5–8, B.4–5 and C.1.6. The plane and compact normalization
inputs are separate from the weighted analysis on the punctured main components. -/
noncomputable section
namespace ImplicitAtlas.Full.EL
open MeasureTheory
open scoped ENNReal

/-- The six analytic obligations, quantified over the actual charts, cocycles,
classes and geometric data in the constituent statements. -/
def SobolevLegalityAnalysis : Prop :=
  LocalChartAnalysis ∧ SectionBanachAnalysis ∧ SectionAtlasAnalysis ∧
  SectionPointAnalysis ∧ SectionExpAnalysis ∧ SectionMovingAnalysis

/-- The first derivative is independent even of the input representative. -/
theorem weakFirstUnique_ae : WeakFirstUnique := by
  intro U hU v f f' g g' hff hg hg'
  apply chartWeakDeriv.ae_unique hU hg
  refine ⟨hg.1, hg'.2.1, ?_⟩
  intro φ hφ
  refine Eq.trans ?_ (hg'.2.2 φ hφ)
  apply integral_congr_ae
  filter_upwards [hff] with x hx
  rw [hx]

theorem weakWordUnique_ae : WeakWordUnique :=
  weakWordUnique_of_first weakFirstUnique_ae

theorem weakJetNormAgreement_ae : WeakJetNormAgreement :=
  weakJetNormAgreement_of_word weakWordUnique_ae

theorem chartEmbedding_of_analysis (h : SobolevLegalityAnalysis) :
    ChartRepresentativeEmbedding :=
  chartEmbedding_of_local h.1

/-- Uniform estimate for one C^l representative for each class, with the
constant chosen before the class. Uniqueness is on U only. -/
theorem interiorRepresentative_of_analysis (h : SobolevLegalityAnalysis)
    (U : Set PlaneCoord) (hu : IsOpen U) (k l : ℕ) (p : ℝ≥0∞)
    (hp : IsSobolevExponent p) (he : ChartSobolevPointwiseCondition k l p)
    (V : Set PlaneCoord) (hv : IsOpen V) (hc : IsChartRelCompact V U) :
    ∃ C : ℝ, 0 < C ∧ ∀ f : PlaneCoord → ℝ, IsChartSobolev U k p f →
      ∃ F : PlaneCoord → ℝ, ContDiffOn ℝ l F U ∧ f =ᵐ[volume.restrict U] F ∧
        (∀ G : PlaneCoord → ℝ, ContinuousOn G U → f =ᵐ[volume.restrict U] G →
          Set.EqOn F G U) ∧
        ∀ x ∈ closure V, ‖F x‖ ≤ C * chartSobolevNorm U k p f ∧
          ∀ j : ℕ, j ≤ l → ‖iteratedFDeriv ℝ j F x‖ ≤ C * chartSobolevNorm U k p f := by
  obtain ⟨_, respect, bounds⟩ := h.1.2.2.2.1 U hu k p hp
  obtain ⟨C, hC, bound⟩ := bounds l he V hv hc
  refine ⟨C, hC, ?_⟩
  intro f hf
  obtain ⟨F, hF, hEq⟩ := chartEmbedding_of_analysis h U hu k l p hp he f hf
  obtain ⟨hmem, _, hn⟩ := respect f F hEq hf
  refine ⟨F, hF, hEq, ?_, ?_⟩
  · intro G hG heq
    exact Measure.eqOn_open_of_ae_eq (hEq.symm.trans heq) hu hF.continuousOn hG
  · rw [hn]
    exact bound F hmem hF

/-- At the standing order C.1.6 provides two degrees of slack for p = 2. -/
theorem standing_moving_order {k : ℕ} (hk : IsStandingOrder k) :
    evaluationOrder k (max 1 (k - 2)) 2 := by
  unfold IsStandingOrder at hk
  rw [max_eq_right (show 1 ≤ k - 2 by omega)]
  unfold evaluationOrder
  rw [Nat.cast_sub (show 2 ≤ k by omega)]
  norm_num

section Compact
variable {Surf A ι : Type} [TopologicalSpace Surf] [CompactSpace Surf] [T2Space Surf]
  [Fintype A] [Fintype ι] [DecidableEq ι]

/-- For the same realization of the norm we obtain both the evaluations
and the closed, complete geometric matching spaces for all finite markings. -/
theorem normalizedSource_of_analysis (h : SobolevLegalityAnalysis)
    (S : ChartSystem Surf A) (T : BundleCocycle S ι)
    (hs : SmoothNormalizedAtlas S T) (k : ℕ) (p : ℝ≥0∞)
    (hp : IsSobolevExponent p) (hk : ChartSobolevPointwiseCondition k 0 p) :
    ∃ n : NormedAddCommGroup (NormalizedClasses S T k p),
      letI := n
      ∃ m : NormedSpace ℝ (NormalizedClasses S T k p),
        letI := m
        RealizesSectionNorm S T k p ∧
        ∃ ev : AllSectionEvaluations S T k p, NormalizedMatching S T k p ev := by
  obtain ⟨n, m, hr⟩ := sectionBanachAnalysis_spec h.2.1 S T hs k p hp
  letI := n
  letI := m
  obtain ⟨ev, hm⟩ := (h.2.2.2.1 S T hs k p hp hk).2.2 hr
  exact ⟨n, m, hr, ev, hm ev⟩

/-- The form factor on the normalization has order k-1 and no matching. -/
theorem normalizedTarget_of_analysis (h : SobolevLegalityAnalysis)
    (S : ChartSystem Surf A) (F : BundleCocycle S ι)
    (hs : SmoothNormalizedAtlas S F) (k : ℕ) (p : ℝ≥0∞)
    (hp : IsSobolevExponent p) (E : Type) [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] (E' : Submodule ℝ E) :
    FibreModelBanach S F k p E E' :=
  fibreModelBanach_spec h.2.1 S F hs k p hp E E'

/-- Realize the germ in a genuine normed quotient. The standing order gives
the differentiability threshold cited in C.1.6. This statement concerns a
compact normalization chart, not a weighted chart at a main puncture. -/
theorem movingAtStandingOrder_of_analysis (h : SobolevLegalityAnalysis)
    (S : ChartSystem Surf A) (T : BundleCocycle S ι)
    (hs : SmoothNormalizedAtlas S T) (k : ℕ) (hk : IsStandingOrder k)
    (a : A) (E : ExpTransportData ι) (u : SectionFamily A ι)
    (hu : IsSobolevMapFamily S k (ENNReal.ofReal 2) u)
    (hr : max 1 (k - 2) ≤ E.regularity) (D : Set (ι → ℝ)) (z : PlaneCoord)
    (V : Set PlaneCoord) (hV : IsOpen V) (hz : z ∈ V) (hc : V ⊆ S.core a)
    (hreg : ContDiffAt ℝ (max 1 (k - 2) : ℕ) (u a) z)
    (ht : TransverseInterior (u a) D z (max 1 (k - 2))) :
    ∃ n : NormedAddCommGroup (NormalizedClasses S T k (ENNReal.ofReal 2)),
      letI := n
      ∃ m : NormedSpace ℝ (NormalizedClasses S T k (ENNReal.ofReal 2)),
        letI := m
        RealizesSectionNorm S T k (ENNReal.ofReal 2) ∧
        MovingIntersectionGerm (sectionLocalMap S T k (ENNReal.ofReal 2) E u a) D 0 z V (k - 2) := by
  have hp : IsSobolevExponent (ENNReal.ofReal 2) := by
    constructor
    · rw [← ENNReal.ofReal_one]
      exact ENNReal.ofReal_lt_ofReal_iff (by norm_num) |>.2 (by norm_num)
    · exact ENNReal.ofReal_lt_top
  obtain ⟨n, m, H⟩ := sectionBanachAnalysis_spec h.2.1 S T hs k _ hp
  letI := n
  letI := m
  have app := sectionMovingAnalysis_sobolev h.2.2.2.2.2
  exact ⟨n, m, H, (app Surf A ι S T k 2 H (k - 2) (standing_moving_order hk) a).2.2
    E u hu hr D z V (hc hz) hV hz hc hreg ht⟩

end Compact
end ImplicitAtlas.Full.EL
end
