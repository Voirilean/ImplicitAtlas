import ImplicitAtlas.Impl.Full.XP.Completion.CurveFamilies.Density
import ImplicitAtlas.Impl.Full.XP.Completion.CurveFamilies.NodalFamily
import ImplicitAtlas.Impl.Full.XP.TerminalAnalysis.RecoveredCurveFamilies.Charts.Smooth.Basic
import ImplicitAtlas.Specs.Full.GW.StableMaps

/-! Real charts at every smooth curve, extended to a total chart-indexing
function by choosing smoothings. No coverage is claimed at nodal inputs. -/
noncomputable section
open Set
open ImplicitAtlas.Full ImplicitAtlas.Full.GW ImplicitAtlas.Full.DM
open ImplicitAtlas.Impl.Full.XP.TerminalAnalysis.RecoveredCurveFamilies.Charts
namespace ImplicitAtlas.Impl.Full.XP.Completion.CurveFamilies

theorem smooth_representative (g n : ℕ) (h : stableRange g n) (x : StableClasses g n) :
    ∃ B : StableMarked g n, B.val.curve.nodes = ∅ ∧
      ((∃ A : StableMarked g n, A.val.curve.nodes = ∅ ∧ DMcoarsePoint _ A = x) →
        DMcoarsePoint _ B = x) := by
  by_cases hx : ∃ A : StableMarked g n, A.val.curve.nodes = ∅ ∧ DMcoarsePoint _ A = x
  · obtain ⟨A,ha,he⟩ := hx
    exact ⟨A,ha,fun _ => he⟩
  obtain ⟨A,rfl⟩ := Quotient.exists_rep x
  have hn : A.val.curve.nodes.Nonempty :=
    Set.nonempty_iff_ne_empty.mpr (fun ha => hx ⟨A,ha,rfl⟩)
  obtain ⟨F,b,_,_⟩ := nodalKS g n h A hn
  obtain ⟨a,_,ha⟩ := dense_iff_inter_open.mp (dense_smooth F h) _ isOpen_univ ⟨b,mem_univ _⟩
  exact ⟨F.obj a,ha,fun he => (hx he).elim⟩

theorem raw_charts :
    ∃ A : CurveCharts, ∀ g n (h : stableRange g n) x,
      VersalPatch (A g n h x) ∧ (∃ B : StableMarked g n, B.val.curve.nodes = ∅ ∧
        DMcoarsePoint _ B ∈ range (A g n h x).base) ∧
      ((∃ B : StableMarked g n, B.val.curve.nodes = ∅ ∧ DMcoarsePoint _ B = x) →
        x ∈ range (A g n h x).base) := by
  choose B hb he using smooth_representative
  choose P hp hc using fun g n h x => Smooth.Basic.exists_versal_smooth g n h
    (B g n h x) (hb g n h x)
  exact ⟨P, fun g n h x => ⟨hp g n h x, ⟨B g n h x,hb g n h x,hc g n h x⟩,
    fun hx => (congrArg (fun y => y ∈ range (P g n h x).base) (he g n h x hx)).mp (hc g n h x)⟩⟩

theorem holomorphic_charts :
    ∃ A : CurveCharts, ∀ g n (h : stableRange g n) x, CurvePatchHolomorphic (A g n h x) := by
  obtain ⟨A,hA⟩ := raw_charts
  exact ⟨A,fun g n h x => (hA g n h x).1.1⟩

end ImplicitAtlas.Impl.Full.XP.Completion.CurveFamilies
