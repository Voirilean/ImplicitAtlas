import ImplicitAtlas.Impl.Full.XP.Completion.FredholmAnalysis.HoferGluing.Naturality.PathDeform.Family.L3.Loop
import ImplicitAtlas.Impl.Full.XP.Completion.FredholmAnalysis.HoferGluing.Naturality.PathDeform.Family.L3.Exp
import ImplicitAtlas.Impl.Full.XP.Completion.FredholmAnalysis.HoferGluing.Naturality.PathDeform.Family.L3.Lower
noncomputable section
set_option maxHeartbeats 1000000
set_option synthInstance.maxHeartbeats 100000
namespace ImplicitAtlas.Impl.Full.XP.Completion.FredholmAnalysis.HoferGluing.Naturality.PathDeform.Family.L3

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

open ImplicitAtlas.Impl.Full.XP.Completion.FredholmAnalysis.FloerLinearization.Index

abbrev Form (T : FloerTarget) := PlaneCoord → (PlaneCoord →L[ℝ] T.E)

def Supported (R : ℝ) (η : unitInterval → Form T) : Prop :=
  ∀ s y, R ≤ |y 1| → η s y = 0

variable (F : FloerDataFamily m n t.W t.Y t.entry t.exit t.entry' t.exit' (fun s => (t.path s).1))

def Carries (γ : unitInterval → unitInterval) (η : unitInterval → Form T) : Prop :=
  ∃ u : unitInterval → t.Y, Continuous u ∧
    ∀ s, (F.tgt (γ s)).rel (F.Ψ (γ s) (u s)) (η s)

def FixedCarries (D : FloerModelledDatum T p q k δ) (η : unitInterval → Form T) : Prop :=
  ∃ u : unitInterval → D.Y, Continuous u ∧ ∀ s, D.tgt.rel (u s) (η s)

private theorem fixed_scale (D : FloerModelledDatum T p q k δ)
    {η : unitInterval → Form T} {R : ℝ} (hs : Supported R η)
    (a : unitInterval → ℝ) (ha : Continuous a) (h : FixedCarries D η) :
    FixedCarries D (fun s y => expWeight (a s) y • η s y) := by
  obtain ⟨u,hu,hη⟩ := h
  obtain ⟨P,hP,hPr⟩ := exp_action D R
  let v : unitInterval → band D.tgt R := fun s => ⟨u s,η s,hη s,hs s⟩
  have hv : Continuous v := hu.subtype_mk _
  exact ⟨fun s => P (a s) (v s), continuous_subtype_val.comp ((hP.comp ha).clm_apply hv),
    fun s => hPr _ _ _ (hη s)⟩

theorem fixed_scale_iff (D : FloerModelledDatum T p q k δ)
    {η : unitInterval → Form T} {R : ℝ} (hs : Supported R η)
    (a : unitInterval → ℝ) (ha : Continuous a) :
    FixedCarries D (fun s y => expWeight (a s) y • η s y) ↔ FixedCarries D η := by
  refine ⟨fun h => ?_, fixed_scale D hs a ha⟩
  have hs' : Supported R (fun s y => expWeight (a s) y • η s y) :=
    fun s y hy => (congrArg (expWeight (a s) y • ·) (hs s y hy)).trans (smul_zero _)
  have hn := fixed_scale D hs' (fun s => - a s) ha.neg h
  simpa only [expWeight, smul_smul, ← Real.exp_add, neg_mul, neg_add_cancel, Real.exp_zero,
    one_smul] using hn

theorem lower_iff {δ' : ℝ} (hδ' : 0 < δ') (hmin : δ' ≤ F.minWeight) :
    ∃ (a b : FloerModelledDatum T p q k δ') (u : FloerTransport a b)
      (G : FloerDataFamily a b u.W u.Y u.entry u.exit u.entry' u.exit' (fun s => (u.path s).1)),
      (∀ s, G.weight s = δ') ∧ G.minWeight = δ' ∧
      (∀ s, (G.stage s).path = (F.stage s).path) ∧
      (∀ s, (G.stage s).map = (F.stage s).map) ∧
      (∀ γ η, Carries F γ η ↔ Carries G γ
        (fun s y => expWeight (F.weight (γ s) - δ') y • η s y)) := by
  obtain ⟨a,b,u,G,e,hw,hm,hp,hmap,he⟩ := lower_transport F hδ' hmin
  refine ⟨a,b,u,G,hw,hm,hp,hmap,fun γ η => ⟨?_,?_⟩⟩
  · rintro ⟨v,hv,hη⟩
    exact ⟨fun s => e (v s),e.continuous.comp hv,fun s => he _ _ _ (hη s)⟩
  · rintro ⟨v,hv,hη⟩
    refine ⟨fun s => e.symm (v s),e.symm.continuous.comp hv,fun s => ?_⟩
    obtain ⟨ζ,hζ⟩ := (F.tgt (γ s)).isRealization.exists_rep (F.Ψ (γ s) (e.symm (v s)))
    have h := he _ _ _ hζ
    rw [ContinuousLinearEquiv.apply_symm_apply] at h
    refine targetModel_rel_of_ae _ hζ ?_
    filter_upwards [targetModel_rel_ae_eq _ h (hη s)] with y hy
    exact (smul_right_injective _ (Real.exp_ne_zero _)) hy

theorem untransport (a : unitInterval) {v : t.Y} {η : Form T}
    (hη : (F.tgt a).rel (F.Ψ a v) η) :
    (F.tgt 0).rel (F.Ψ 0 v)
      (fun y => (F.tgtTransport a y).symm.toContinuousLinearMap.comp (η y)) := by
  obtain ⟨ζ,hζ⟩ := (F.tgt 0).isRealization.exists_rep (F.Ψ 0 v)
  refine targetModel_rel_of_ae _ hζ ?_
  filter_upwards [targetModel_rel_ae_eq _ (F.tgt_rep a _ _ hζ) hη] with y hy
  ext w
  rw [← hy]
  exact ((F.tgtTransport a y).symm_apply_apply (ζ y w)).symm

variable {u : FloerTransport m n}
  (G : FloerDataFamily m n u.W u.Y u.entry u.exit u.entry' u.exit' (fun s => (u.path s).1))

theorem same_carries (hw : ∀ s, F.weight s = δ) (hw' : ∀ s, G.weight s = δ)
    (hp : ∀ s, (F.stage s).path = (G.stage s).path)
    (hm : ∀ s, (F.stage s).map = (G.stage s).map)
    {R : ℝ} {η : unitInterval → Form T} (hs : Supported R η) (h : Carries F id η) :
    Carries G id η := by
  let C := buildSameStageComparison t u F G hw hw' (fun s => ⟨hp s,hm s⟩)
  obtain ⟨v,hv,hv'⟩ := h
  refine ⟨fun s => C.B s (v s),comparison_moving C hm R hv ?_, fun s => ?_⟩
  · intro s
    refine ⟨_,untransport F s (hv' s),fun y hy => ?_⟩
    rw [hs s y hy,ContinuousLinearMap.comp_zero]
  · have e : G.Ψ s (C.B s (v s)) = C.f s (F.Ψ s (v s)) := (G.Ψ s).apply_symm_apply _
    change (G.tgt s).rel (G.Ψ s (C.B s (v s))) (η s)
    rw [e]
    exact C.f_rep s _ _ (hv' s)

end ImplicitAtlas.Impl.Full.XP.Completion.FredholmAnalysis.HoferGluing.Naturality.PathDeform.Family.L3
end
