import ImplicitAtlas.Impl.Full.XP.Completion.CurveFamilies.ContinuousFibres
import ImplicitAtlas.Impl.Full.XP.Completion.CurveFamilies.Geometry

/-! Simultaneously choose metrics on all indices. On the specified genera
they have the canonical topologies. Elsewhere the topology is only required
to be correct on each individual fibre. Choosing all genera recovers the
global construction. -/
noncomputable section
open Set TopologicalSpace
open ImplicitAtlas.Full ImplicitAtlas.Full.GW ImplicitAtlas.Full.DM
open ImplicitAtlas.Full.DM.Impl.TerminalAnalysis
namespace ImplicitAtlas.Impl.Full.XP.Completion.CurveFamilies

theorem into_cont {g n : ℕ} (B : StableMarked g n)
    (hc : ∀ x : StableClasses g n, ∃ P : CurvePatch g n, VersalPatch P ∧ x ∈ range P.base) :
    @Continuous _ _ _ (pointedTopology g n) (intoUniversal B) := by
  letI := pointedTopology g n
  obtain ⟨P,hp,b,he⟩ := hc (DMcoarsePoint _ B)
  obtain ⟨e⟩ := markedIso_iff_nonemptyIso.mp ((DMcoarsePoint_eq _ B (P.obj b)).mp he.symm)
  have h := (total_cont P hp.1).comp
    (continuous_subtype_val.comp ((P.realise b).continuous.comp e.continuous_hom))
  refine h.congr fun z => ?_
  change P.total (P.realise b (e.hom z)).val = intoUniversal B z
  rw [total_realise]
  exact (Quotient.sound (a := ⟨B,z⟩) (b := ⟨P.obj b,e.hom z⟩)
    (s := UniversalCurve.setoid (markedRelation g n)) ⟨e.hom,⟨e,rfl⟩,e.hom_mark,rfl⟩).symm

theorem select_point_metric (g n : ℕ) (p : Prop)
    (hc : p → ∀ x : StableClasses g n, ∃ P : CurvePatch g n, VersalPatch P ∧ x ∈ range P.base)
    (hk : p → @CompactSpace _ (pointedTopology g n))
    (ht : p → @T2Space _ (pointedTopology g n))
    (hs : p → @SecondCountableTopology _ (pointedTopology g n)) :
    ∃ d : MetricSpace (PointedClasses g n),
      (p → d.toUniformSpace.toTopologicalSpace = pointedTopology g n) ∧
      (letI := d; ∀ B : StableMarked g n, Continuous (intoUniversal B)) := by
  by_cases h : p
  · letI := pointedTopology g n
    haveI := hk h
    haveI := ht h
    haveI := hs h
    exact ⟨metrizableSpaceMetric _,fun _ => rfl,fun B => into_cont B (hc h)⟩
  obtain ⟨d,hd⟩ := point_metric g n
  exact ⟨d,fun hp => (h hp).elim,hd⟩

theorem choose_partial (G : ℕ → Prop)
    (hc : ∀ g, G g → ∀ n, stableRange g n → ∀ x : StableClasses g n,
      ∃ P : CurvePatch g n, VersalPatch P ∧ x ∈ range P.base)
    (hk : ∀ g, G g → ∀ n, stableRange g n → @CompactSpace _ (WT.dmTopology g n))
    (ht : ∀ g, G g → ∀ n, stableRange g n → @T2Space _ (WT.dmTopology g n))
    (hg : ∀ g, G g → ∀ n, stableRange g n →
      letI := WT.dmTopology g (n+1)
      letI := pointedTopology g n
      IsClosed (contractionGraph g n)) :
    ∃ (D : CurveMetrics) (A : CurveCharts),
      ContinuousFibres D ∧ (∀ g n (h : stableRange g n) x, CurvePatchHolomorphic (A g n h x)) ∧
      (∀ g, G g → ∀ n (h : stableRange g n), (∀ x, VersalPatch (A g n h x)) ∧
        atlasComparison D (A g n h) ∧ lastSectionComparison D g n) := by
  have hs := fun g a n h => coarse_second (hk g a n h) (hc g a n h)
  choose d hd using fun g n => metric_choice (WT.dmTopology g n) (G g ∧ stableRange g n)
    (fun h => ⟨hk g h.1 n h.2, ht g h.1 n h.2, hs g h.1 n h.2⟩)
  have hlast (g) (a : G g) (n) (h : stableRange g n) :=
    last_homeo h (hk g a n h) (ht g a n h)
      (hk g a (n+1) (by unfold stableRange at *; omega))
      (ht g a (n+1) (by unfold stableRange at *; omega)) (hc g a n h) (hg g a n h)
  have hps : ∀ g, G g → ∀ n, stableRange g n → @SecondCountableTopology _ (pointedTopology g n) := by
    intro g a n h
    letI := WT.dmTopology g (n+1)
    letI := pointedTopology g n
    obtain ⟨e, _⟩ := hlast g a n h
    haveI := hs g a (n+1) (by unfold stableRange at *; omega)
    exact e.symm.secondCountableTopology
  choose p hp hpf using fun g n => select_point_metric g n (G g ∧ stableRange g n)
    (fun h => hc g h.1 n h.2) (fun h => pointed_compact (hk g h.1 n h.2) (hc g h.1 n h.2))
    (fun h => pointed_t2 (ht g h.1 n h.2) (hc g h.1 n h.2)) (fun h => hps g h.1 n h.2)
  let D : CurveMetrics := ⟨d,p⟩
  obtain ⟨R,hR⟩ := holomorphic_charts
  have hchoice : ∀ g n (h : stableRange g n) (x : StableClasses g n),
      ∃ P : CurvePatch g n, CurvePatchHolomorphic P ∧
        (G g → VersalPatch P ∧ x ∈ range P.base) := by
    intro g n h x
    by_cases a : G g
    · obtain ⟨P,hP,hx⟩ := hc g a n h x
      exact ⟨P,hP.1,fun _ => ⟨hP,hx⟩⟩
    exact ⟨R g n h x,hR g n h x,fun ha => (a ha).elim⟩
  choose A hA hcov using hchoice
  refine ⟨D,A,hpf,hA,?_⟩
  intro g a n h
  refine ⟨fun x => (hcov g n h x a).1,
    atlas_of_cover _ (fun x => hcov g n h x a) (hk g a n h) (ht g a n h)
      (hd g n ⟨a,h⟩) (hp g n ⟨a,h⟩),?_⟩
  have k : stableRange g (n+1) := by unfold stableRange at h ⊢; omega
  unfold lastSectionComparison
  dsimp only [D]
  rw [hd g (n+1) ⟨a,k⟩,hp g n ⟨a,h⟩]
  exact hlast g a n h

end ImplicitAtlas.Impl.Full.XP.Completion.CurveFamilies
