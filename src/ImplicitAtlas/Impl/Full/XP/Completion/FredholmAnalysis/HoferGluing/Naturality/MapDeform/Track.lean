import ImplicitAtlas.Impl.Full.XP.Completion.FredholmAnalysis.HoferGluing.Naturality.MapDeform.Comparison
import ImplicitAtlas.Impl.Full.XP.Completion.FredholmAnalysis.HoferGluing.Naturality.MapDeform.Perturb
import ImplicitAtlas.Impl.Full.XP.Completion.FredholmAnalysis.HoferGluing.Naturality.MapDeform.Zero
noncomputable section
set_option maxHeartbeats 1200000
set_option synthInstance.maxHeartbeats 160000
namespace ImplicitAtlas.Impl.Full.XP.Completion.FredholmAnalysis.HoferGluing.Naturality.MapDeform

open Set Filter Topology MeasureTheory
open ImplicitAtlas.Full.EL ImplicitAtlas.Full.AN ImplicitAtlas.Full.EL.FamilyDet
open ImplicitAtlas.Impl.Full.XP.Completion.FredholmAnalysis
open ImplicitAtlas.Impl.Full.XP.Completion.FredholmAnalysis.HoferLocal.PathIndependence.UnitaryLoop.UnitaryReplacement.Homotopy
open ImplicitAtlas.Impl.Full.XP.TerminalAnalysis.RecoveredFredholm.FloerConnectionSection.Model
open ImplicitAtlas.Impl.Full.XP.Completion.FredholmAnalysis.FloerModels
open ImplicitAtlas.Impl.Full.XP.Completion.FredholmAnalysis.FloerLinearization
open ImplicitAtlas.Impl.Full.XP.Completion.FredholmAnalysis.FloerLinearization.Continuity
open ImplicitAtlas.Impl.Full.XP.Completion.FredholmAnalysis.FloerLinearization.Continuity.Trivialization
open ImplicitAtlas.Impl.Full.XP.Completion.FredholmAnalysis.FloerLinearization.Continuity.Trivialization.Open
open ImplicitAtlas.Impl.Full.XP.Completion.FredholmAnalysis.HoferLocal.Coherence
open scoped Manifold ContDiff Topology

variable {T : FloerTarget} {p q : FloerEnd T} {k : ℕ} {δ : ℝ} {R : ℕ}
open ImplicitAtlas.Impl.Full.XP.TerminalAnalysis.RecoveredFredholm.DeterminantFamily.Correction
def segMap (t₀ t : unitInterval) (s : unitInterval) : unitInterval :=
  ⟨(1 - (s : ℝ)) * (t₀ : ℝ) + (s : ℝ) * (t : ℝ), by
    have h0 : 0 ≤ (t₀ : ℝ) := t₀.2.1
    have h1 : (t₀ : ℝ) ≤ 1 := t₀.2.2
    have h2 : 0 ≤ (t : ℝ) := t.2.1
    have h3 : (t : ℝ) ≤ 1 := t.2.2
    have hs0 : 0 ≤ (s : ℝ) := s.2.1
    have hs1 : (s : ℝ) ≤ 1 := s.2.2
    constructor
    · nlinarith
    · nlinarith⟩

theorem continuous_segMap (t₀ t : unitInterval) : Continuous (segMap t₀ t) := by
  refine Continuous.subtype_mk ?_ _
  exact ((continuous_const.sub continuous_subtype_val).mul continuous_const).add
    (continuous_subtype_val.mul continuous_const)

theorem segMap_zero (t₀ t : unitInterval) : segMap t₀ t 0 = t₀ := by
  apply Subtype.ext
  change (1 - (0 : ℝ)) * (t₀ : ℝ) + (0 : ℝ) * (t : ℝ) = (t₀ : ℝ)
  ring

theorem segMap_one (t₀ t : unitInterval) : segMap t₀ t 1 = t := by
  apply Subtype.ext
  change (1 - (1 : ℝ)) * (t₀ : ℝ) + (1 : ℝ) * (t : ℝ) = (t : ℝ)
  ring

theorem segment_nhds {f : unitInterval → Prop} {a : unitInterval} (h : ∀ᶠ t in 𝓝 a, f t) :
    ∃ U : Set unitInterval, IsOpen U ∧ a ∈ U ∧ ∀ s ∈ U, ∀ t ∈ U, ∀ u, f (segMap s t u) := by
  obtain ⟨r,hr,hb⟩ := Metric.eventually_nhds_iff.mp h
  refine ⟨Metric.ball a r,Metric.isOpen_ball,Metric.mem_ball_self hr,fun s hs t ht u => hb ?_⟩
  exact convex_ball (a : ℝ) r (show (s : ℝ) ∈ Metric.ball (a : ℝ) r from hs)
    (show (t : ℝ) ∈ Metric.ball (a : ℝ) r from ht)
    (sub_nonneg.mpr u.2.2) u.2.1 (sub_add_cancel _ _)

variable {m n n' : FloerModelledDatum T p q k δ} {P : FloerRealTransport T} {B : Band T}
  {a s t : unitInterval}

/-- Continuous curve in the same stage as the center of a window. -/
structure Track (m : FloerModelledDatum T p q k δ) extends Window m where
  γ : unitInterval → FloerStage T p q k δ radius
  cont : @Continuous unitInterval _ inferInstance (FloerStage.standard T p q k δ radius) γ
  path : ∀ t, (γ t).path = m.stage.path
  center_path : center.path = m.stage.path

namespace Track
variable (X : Track m)

def Close (ε : ℝ) (t : unitInterval) : Prop :=
  ∃ h : (X.γ t).includeData ∈ X.V, ‖X.op ⟨(X.γ t).includeData,h⟩ - m.op‖ ≤ ε

theorem eventually_close (ha : (X.γ a).map = m.stage.map) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ t in 𝓝 a, X.Close ε t := by
  letI := FloerStage.standard T p q k δ X.radius
  letI := FloerOperatorTopology T p q k δ
  have hc : Continuous (fun t => (X.γ t).includeData) := FloerStage.continuous_includeData.comp X.cont
  have h₁ : IsOpen {z : X.V | ‖X.op z - m.op‖ < ε} :=
    isOpen_lt (X.continuous_op.sub continuous_const).norm continuous_const
  have h₂ := X.isOpen.isOpenMap_subtype_val _ h₁
  have hm : m.stage.includeData ∈ Subtype.val '' {z : X.V | ‖X.op z - m.op‖ < ε} :=
    ⟨⟨_,X.mem⟩,by change ‖X.op ⟨_,X.mem⟩ - m.op‖ < ε; rw [X.op_base,sub_self,norm_zero]; exact hε,rfl⟩
  rw [← includeData_eq_of_path_map (X.γ a) m.stage (X.path a) ha] at hm
  filter_upwards [(hc.tendsto a).eventually (h₂.mem_nhds hm)] with t ht
  obtain ⟨⟨z,hz⟩,he,eq⟩ := ht
  change z = (X.γ t).includeData at eq
  subst z
  exact ⟨hz,le_of_lt he⟩

structure Point (t : unitInterval) (n : FloerModelledDatum T p q k δ) : Prop where
  mem : n.stage.includeData ∈ X.V
  path : n.stage.path = (X.γ t).path
  map : n.stage.map = (X.γ t).map

theorem Point.eq {X : Track m} (h : X.Point t n) :
    n.stage.includeData = (X.γ t).includeData :=
  includeData_eq_of_path_map _ _ h.path h.map

def link (hs : X.Point s n) (ht : X.Point t n')
    (h : ∀ u, (X.γ (segMap s t u)).includeData ∈ X.V) : FloerTransport n n' :=
  letI := FloerStage.standard T p q k δ X.radius
  X.edge hs.mem ht.mem (X.γ ∘ segMap s t) (X.cont.comp (continuous_segMap s t)) h
    (by simp only [Function.comp_apply,segMap_zero]; exact hs.path.symm)
    (by simp only [Function.comp_apply,segMap_zero]; exact hs.map.symm)
    (by simp only [Function.comp_apply,segMap_one]; exact ht.path.symm)
    (by simp only [Function.comp_apply,segMap_one]; exact ht.map.symm)

theorem link_path (hs : X.Point s n) (ht : X.Point t n')
    (h : ∀ u, (X.γ (segMap s t u)).includeData ∈ X.V) (u : unitInterval) :
    ((X.link hs ht h).path u).1 = X.op ⟨_,h u⟩ := rfl

theorem exists_track (hT : Nontrivial T.E) (hP : CommonSmooth P) (B : Band T)
    {γ : unitInterval → FloerStage T p q k δ R}
    (hc : @Continuous unitInterval _ inferInstance (FloerStage.standard T p q k δ R) γ)
    (hp : ∀ t, (γ t).path = m.stage.path) (ha : (γ a).map = m.stage.map) :
    ∃ (X : Track m) (D : ℝ), X.g.transport = P ∧ AtEnds X.center.map D ∧
      (∀ t, (X.γ t).map = (γ t).map) ∧ ∀ᶠ t in 𝓝 a, Near B X.center.map (X.γ t).map := by
  obtain ⟨W,hW⟩ := B.shrink
  obtain ⟨v,D,c,hv,hd,hn,hm⟩ := exists_center hT P W (γ a)
  obtain ⟨ho,hi,g,hg,-,-⟩ := common_triv P hP v.includeData c
  rw [includeData_eq_of_path_map (γ a) m.stage (hp a) ha] at hm
  refine ⟨⟨⟨R,v,_,ho,hi,hm,g⟩,γ,hc,hp,hv.trans (hp a)⟩,D,hg,hd,fun _ => rfl,?_⟩
  filter_upwards [eventually_near hc a W] with t ht y
  exact hW _ _ _ (hn y) (ht y)
end Track

end ImplicitAtlas.Impl.Full.XP.Completion.FredholmAnalysis.HoferGluing.Naturality.MapDeform
end
