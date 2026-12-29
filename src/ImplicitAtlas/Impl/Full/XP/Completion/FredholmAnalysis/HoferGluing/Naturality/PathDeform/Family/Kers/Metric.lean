import ImplicitAtlas.Impl.Full.XP.Completion.FredholmAnalysis.HoferGluing.Naturality.PathDeform.Family.Kers.Local.MetricClose
import ImplicitAtlas.Impl.Full.XP.Completion.FredholmAnalysis.HoferGluing.Naturality.PathDeform.Family.Kers.Gap
noncomputable section
set_option maxHeartbeats 2400000
set_option synthInstance.maxHeartbeats 100000
namespace ImplicitAtlas.Impl.Full.XP.Completion.FredholmAnalysis.HoferGluing.Naturality.PathDeform.Family.Kers

open Set Filter Topology MeasureTheory
open ImplicitAtlas.Full.EL ImplicitAtlas.Full.EL.FamilyDet ImplicitAtlas.Full.AN
open ImplicitAtlas.Impl.Full.XP.Completion.FredholmAnalysis
open ImplicitAtlas.Impl.Full.XP.Completion.FredholmAnalysis.FloerModels
open ImplicitAtlas.Impl.Full.XP.Completion.FredholmAnalysis.HoferLocal.PathIndependence.UnitaryLoop.UnitaryReplacement.SameStage
open ImplicitAtlas.Impl.Full.XP.TerminalAnalysis.RecoveredFredholm.FloerConnectionSection.Model
open ImplicitAtlas.Impl.Full.XP.Completion.FredholmAnalysis.HoferLocal.Coherence
open scoped Manifold

open ImplicitAtlas.Impl.Full.XP.TerminalAnalysis.RecoveredFredholm.FloerEndMap

attribute [local instance] FloerDataFamily.normedWs FloerDataFamily.spaceWs
  FloerDataFamily.normedYs FloerDataFamily.spaceYs
variable {T : FloerTarget} {p q : FloerEnd T} {k : ℕ} {δ : ℝ}
  {m n : FloerModelledDatum T p q k δ} {t : FloerTransport m n}

open ImplicitAtlas.Impl.Full.XP.Completion.FredholmAnalysis.HoferGluing
open ImplicitAtlas.Impl.Full.XP.Completion.FredholmAnalysis.HoferGluing.Associativity.TripleLinear
open ImplicitAtlas.Impl.Full.XP.TerminalAnalysis.RecoveredFredholm.DeterminantFamily.Correction
open ImplicitAtlas.Impl.Full.XP.Completion.FredholmAnalysis.FloerLinearization.Index

open ImplicitAtlas.Impl.Full.XP.Completion.FredholmAnalysis.HoferGluing.Naturality.PathDeform.Family.L3
open ImplicitAtlas.Impl.Full.XP.Completion.FredholmAnalysis.HoferGluing.Preglue
  (fundStrip)
open ImplicitAtlas.Impl.Full.XP.Completion.FredholmAnalysis.HoferGluing.ChoiceIndep.Neck
  (floerMetric_nonneg')
open ImplicitAtlas.Impl.Full.XP.Completion.FredholmAnalysis.HoferLocal.Existence.Weight
open Local
/-- Uniform two-sided metric ratio `M ≥ 1` on `unitInterval` along a continuous `FloerStage` curve. -/
private theorem exists_twoSided_metric_ratio {R : ℕ}
    (γ : unitInterval → FloerStage T p q k δ R)
    (hγ : @Continuous unitInterval (FloerStage T p q k δ R) inferInstance
      (FloerStage.standard T p q k δ R) γ) :
    ∃ M : ℝ, 1 ≤ M ∧ ∀ (τ : unitInterval) (s : ℝ) (x : T.M) (v : T.E),
      (γ τ).includeData.1.raw.floerMetric s x v v ≤ M * (γ 0).includeData.1.raw.floerMetric s x v v ∧
      (γ 0).includeData.1.raw.floerMetric s x v v ≤ M * (γ τ).includeData.1.raw.floerMetric s x v v := by
  have hcov : ∀ a : unitInterval, ∃ V : Set unitInterval, IsOpen V ∧ a ∈ V ∧
      ∀ t ∈ V, ∀ s x v,
        (γ t).includeData.1.raw.floerMetric s x v v ≤ 2 * (γ a).includeData.1.raw.floerMetric s x v v ∧
        (γ a).includeData.1.raw.floerMetric s x v v ≤ 2 * (γ t).includeData.1.raw.floerMetric s x v v := by
    intro a
    obtain ⟨V, hVo, haV, hbd⟩ := floerMetric_uniform_close_of_stage_cont γ hγ a (ε := 1 / 2) (by norm_num)
    refine ⟨V, hVo, haV, fun t ht s x v => ?_⟩
    have h1 := hbd t ht s x v v
    have hnn := floerMetric_nonneg' (γ a).includeData.1.raw s x v
    rw [mul_assoc, Real.mul_self_sqrt hnn] at h1
    have habs := abs_le.mp h1
    exact ⟨by linarith, by linarith⟩
  let S : Set unitInterval := {t | ∃ c : ℝ, 0 < c ∧
    ∀ s x v, (γ t).includeData.1.raw.floerMetric s x v v ≤ c * (γ 0).includeData.1.raw.floerMetric s x v v ∧
             (γ 0).includeData.1.raw.floerMetric s x v v ≤ c * (γ t).includeData.1.raw.floerMetric s x v v}
  have h0S : (0 : unitInterval) ∈ S := ⟨1, one_pos, fun _ _ _ => by simp⟩
  have hS_open : IsOpen S := by
    rw [isOpen_iff_forall_mem_open]
    intro a ⟨c, hc, hca⟩
    obtain ⟨V, hVo, haV, hV⟩ := hcov a
    refine ⟨V, fun t ht => ⟨2 * c, by positivity, fun s x v => ?_⟩, hVo, haV⟩
    have h1 := (hV t ht s x v).1; have h2 := (hV t ht s x v).2
    have h3 := (hca s x v).1; have h4 := (hca s x v).2
    exact ⟨by nlinarith [floerMetric_nonneg' (γ 0).includeData.1.raw s x v],
           by nlinarith [floerMetric_nonneg' (γ t).includeData.1.raw s x v]⟩
  have hS_closed : IsClosed S := by
    rw [← isOpen_compl_iff, isOpen_iff_forall_mem_open]
    intro a ha
    obtain ⟨V, hVo, haV, hV⟩ := hcov a
    refine ⟨V, fun t ht htS => ha ?_, hVo, haV⟩
    rcases htS with ⟨c, hc, hct⟩
    refine ⟨2 * c, by positivity, fun s x v => ?_⟩
    have h1 := (hV t ht s x v).1; have h2 := (hV t ht s x v).2
    have h3 := (hct s x v).1; have h4 := (hct s x v).2
    exact ⟨by nlinarith [floerMetric_nonneg' (γ 0).includeData.1.raw s x v],
           by nlinarith [floerMetric_nonneg' (γ a).includeData.1.raw s x v]⟩
  have hS_univ : S = Set.univ := isClopen_iff.mp ⟨hS_closed, hS_open⟩ |>.resolve_left (by
    intro hemp; rw [hemp] at h0S; exact h0S)
  choose V hVo haV hV using hcov
  obtain ⟨F, hF⟩ := isCompact_univ.elim_finite_subcover V hVo (fun a _ => Set.mem_iUnion.mpr ⟨a, haV a⟩)
  have hc_ex : ∀ a : unitInterval, ∃ c : ℝ, 0 < c ∧ ∀ s x v,
      (γ a).includeData.1.raw.floerMetric s x v v ≤ c * (γ 0).includeData.1.raw.floerMetric s x v v ∧
      (γ 0).includeData.1.raw.floerMetric s x v v ≤ c * (γ a).includeData.1.raw.floerMetric s x v v :=
    fun a => by change a ∈ S; rw [hS_univ]; exact mem_univ a
  choose c hc hca using hc_ex
  let M' : ℝ := 1 + 2 * ∑ a ∈ F, c a
  have hM' : 1 ≤ M' := by dsimp [M']; linarith [Finset.sum_nonneg fun a (_ : a ∈ F) => (hc a).le]
  refine ⟨M', hM', fun τ s x v => ?_⟩
  obtain ⟨a, haF, hτa⟩ := Set.mem_iUnion₂.mp (hF (mem_univ τ))
  have h1 := (hV a τ hτa s x v).1; have h2 := (hV a τ hτa s x v).2
  have h3 := (hca a s x v).1; have h4 := (hca a s x v).2
  have hsum : c a ≤ ∑ b ∈ F, c b := Finset.single_le_sum (fun b _ => (hc b).le) haF
  have hnn0 := floerMetric_nonneg' (γ 0).includeData.1.raw s x v
  have hnnτ := floerMetric_nonneg' (γ τ).includeData.1.raw s x v
  have h4' : (γ 0).includeData.1.raw.floerMetric s x v v ≤
      (2 * c a) * (γ τ).includeData.1.raw.floerMetric s x v v := by nlinarith [hc a]
  dsimp only [M']; exact ⟨by nlinarith, by nlinarith⟩
variable {F : FloerDataFamily m n t.W t.Y t.entry t.exit t.entry' t.exit' (fun s => (t.path s).1)}

def minStage (s : unitInterval) : FloerStage T p q k F.minWeight F.R :=
  { path := (F.stage s).path
    small := (F.stage s).path.shrink (F.stage s).small F.minWeight_pos (F.minWeight_le s)
    map := (F.stage s).map
    weighted := weighted_shrink (F.stage s).weighted (F.minWeight_le s)
    left := (F.stage s).left
    right := (F.stage s).right }

theorem minStage_cont :
    @Continuous unitInterval (FloerStage T p q k F.minWeight F.R) inferInstance
      (FloerStage.standard T p q k F.minWeight F.R) (minStage (F := F)) := by
  letI : TopologicalSpace (FloerStage T p q k F.minWeight F.R) :=
    FloerStage.standard T p q k F.minWeight F.R
  letI : TopologicalSpace (FloerParameterFiber T p q k F.minWeight) :=
    FloerOperatorTopology T p q k F.minWeight
  exact continuous_induced_rng.mpr F.continuous_data

theorem metric_ratio :
    ∃ M : ℝ, 1 ≤ M ∧ ∀ (a b : unitInterval) (s : ℝ) (x : T.M) (v : T.E),
      (F.stage a).includeData.1.raw.floerMetric s x v v ≤
      M * (F.stage b).includeData.1.raw.floerMetric s x v v := by
  obtain ⟨M,hM,h⟩ := exists_twoSided_metric_ratio _ (minStage_cont (F := F))
  refine ⟨M*M,one_le_mul_of_one_le_of_one_le hM hM,fun a b s x v => ?_⟩
  rw [mul_assoc]
  exact le_trans (h a s x v).1 (mul_le_mul_of_nonneg_left (h b s x v).2 (zero_le_one.trans hM))

end ImplicitAtlas.Impl.Full.XP.Completion.FredholmAnalysis.HoferGluing.Naturality.PathDeform.Family.Kers
end
