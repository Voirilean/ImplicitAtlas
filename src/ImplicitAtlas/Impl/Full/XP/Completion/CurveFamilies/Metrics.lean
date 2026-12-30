import ImplicitAtlas.Impl.Full.XP.Completion.CurveFamilies.Last
import ImplicitAtlas.Impl.Full.XP.Completion.CurveFamilies.Reduction

/-! A simultaneous choice of the two metrics for all stable types using
canonical coarse topologies. There is no metric choice in the geometric
hypotheses. On unused indices any metric, e.g. the discrete one, will do. -/
noncomputable section
open Set TopologicalSpace
open ImplicitAtlas.Full ImplicitAtlas.Full.GW ImplicitAtlas.Full.DM
open ImplicitAtlas.Full.DM.Impl.TerminalAnalysis
namespace ImplicitAtlas.Impl.Full.XP.Completion.CurveFamilies

theorem metric_choice {X : Type*} (t : TopologicalSpace X) (p : Prop)
    (h : p → @CompactSpace X t ∧ @T2Space X t ∧ @SecondCountableTopology X t) :
    ∃ d : MetricSpace X, p → d.toUniformSpace.toTopologicalSpace = t := by
  by_cases hp : p
  · letI := t
    obtain ⟨hK, hT, hS⟩ := h hp
    exact ⟨metrizableSpaceMetric X, fun _ => rfl⟩
  · letI : TopologicalSpace X := ⊥
    haveI : DiscreteTopology X := ⟨rfl⟩
    exact ⟨metrizableSpaceMetric X, fun h' => (hp h').elim⟩

theorem metrics
    (hc : ∀ g n, stableRange g n → ∀ x : StableClasses g n,
      ∃ P : CurvePatch g n, VersalPatch P ∧ x ∈ range P.base)
    (hk : ∀ g n, stableRange g n → @CompactSpace _ (WT.dmTopology g n))
    (ht : ∀ g n, stableRange g n → @T2Space _ (WT.dmTopology g n))
    (hg : ∀ g n, stableRange g n →
      letI := WT.dmTopology g (n+1)
      letI := pointedTopology g n
      IsClosed (contractionGraph g n)) :
    ∃ D : CurveMetrics,
      ∀ g n, stableRange g n →
        (D.curves g n).toUniformSpace.toTopologicalSpace = WT.dmTopology g n ∧
        (D.points g n).toUniformSpace.toTopologicalSpace = pointedTopology g n := by
  have hs := fun g n h => coarse_second (hk g n h) (hc g n h)
  choose d hd using fun g n => metric_choice (WT.dmTopology g n) (stableRange g n)
    (fun h => ⟨hk g n h, ht g n h, hs g n h⟩)
  have hps : ∀ g n, stableRange g n → @SecondCountableTopology _ (pointedTopology g n) := by
    intro g n h
    letI := WT.dmTopology g (n+1)
    letI := pointedTopology g n
    have k : stableRange g (n+1) := by unfold stableRange at *; omega
    obtain ⟨e, _⟩ := last_homeo h (hk _ _ h) (ht _ _ h) (hk _ _ k) (ht _ _ k) (hc _ _ h)
      (hg _ _ h)
    haveI := hs g (n+1) k
    exact e.symm.secondCountableTopology
  choose p hp using fun g n => metric_choice (pointedTopology g n) (stableRange g n)
    (fun h => ⟨pointed_compact (hk g n h) (hc g n h), pointed_t2 (ht g n h) (hc g n h),
      hps g n h⟩)
  exact ⟨⟨d, p⟩, fun g n h => ⟨hd g n h, hp g n h⟩⟩

end ImplicitAtlas.Impl.Full.XP.Completion.CurveFamilies
