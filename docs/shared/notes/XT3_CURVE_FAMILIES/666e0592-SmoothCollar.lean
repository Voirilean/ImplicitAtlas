import ImplicitAtlas.Impl.Full.XP.Completion.CurveFamilies.PuncturedCfg
import ImplicitAtlas.Impl.Full.XP.Completion.CurveFamilies.BridgeRead
import ImplicitAtlas.Impl.Full.XP.Completion.CurveFamilies.BridgeOld
import ImplicitAtlas.Impl.Full.XP.Completion.CurveFamilies.AnalyticBase
import ImplicitAtlas.Impl.Full.XP.Completion.CurveFamilies.SmoothLimits

noncomputable section
open scoped Manifold ContDiff Topology
open Set Filter TopologicalSpace
open ImplicitAtlas.Full ImplicitAtlas.Full.DM ImplicitAtlas.Full.GW ImplicitAtlas.Full.AN
open ImplicitAtlas.Impl.Full.XP.TerminalAnalysis.RecoveredCurveFamilies.Charts.Smooth.KSFamily.Model
open ImplicitAtlas.Impl.Full.XP.TerminalAnalysis.RecoveredCurveFamilies.Charts.Smooth.KSFamily.Model.Setup
open ImplicitAtlas.Impl.Full.XP.TerminalAnalysis.RecoveredCurveFamilies.Charts.Node.KSFamily.Assembly
namespace ImplicitAtlas.Impl.Full.XP.Completion.CurveFamilies.Bridge
open Attach

open ImplicitAtlas.Impl.Full.XP.TerminalAnalysis.RecoveredCurveFamilies.Charts.Node.KSFamily
variable {g n : ℕ} {Γ : StableMarked g n} (C : Cfg g n Γ) (e : Fin C.δ)


open ImplicitAtlas.Full.DM.Impl.TerminalAnalysis

theorem smooth_at_class (B : StableMarked g n) :
    DMcoarsePoint _ B ∈ smoothClasses g n ↔ B.val.curve.nodes = ∅ := by
  constructor
  · rintro ⟨A,ha,he⟩
    obtain ⟨i⟩ := markedIso_iff_nonemptyIso.mp ((DMcoarsePoint_eq _ A B).mp he)
    exact preserve_smooth i ha
  exact fun h => ⟨B,h,rfl⟩

theorem cover_near (h : stableRange g n) (hk : KSInjective C.data C.b0)
    (V : Set C.B) (hv : V ∈ 𝓝 C.b0) :
    letI := WT.dmTopology g n
    (fun b => DMcoarsePoint _ (C.obj b)) '' V ∈ 𝓝 (DMcoarsePoint _ Γ) := by
  letI := WT.dmTopology g n
  obtain ⟨P,hP,b,_,⟨i⟩⟩ := KSChart.exists_chart g n h Γ
  obtain ⟨L⟩ := KSChart.classify g n h C.data C.b0 hk (P.toData hP.1) b (C.iso0.trans i.symm)
  have hf : ContinuousAt L.f b := L.holBase.continuousOn.continuousAt (L.isOpen.mem_nhds L.mem)
  have hV : L.f ⁻¹' V ∈ 𝓝 b := hf (by rw [L.base_eq];exact hv)
  have he : P.base b = DMcoarsePoint _ Γ :=
    (DMcoarsePoint_eq _ (P.obj b) Γ).mpr (markedIso_iff_nonemptyIso.mpr ⟨i⟩)
  rw [← he]
  apply mem_of_superset ((versalBase_isOpenMap g n P hP).image_mem_nhds
    (inter_mem hV (L.isOpen.mem_nhds L.mem)))
  rintro _ ⟨a,⟨ha,ha'⟩,rfl⟩
  obtain ⟨j,_⟩ := L.fibre a ha'
  exact ⟨_,ha,(DMcoarsePoint_eq _ (C.obj (L.f a)) (P.obj a)).mpr
    (markedIso_iff_nonemptyIso.mpr ⟨j.symm⟩)⟩

theorem smooth_collar (h : stableRange g n) :
    letI := WT.dmTopology g n
    ∀ y ∉ smoothClasses g n, ∀ U ∈ 𝓝 y,
      ∃ V ∈ 𝓝 y, V ⊆ U ∧ IsPreconnected (V ∩ smoothClasses g n) := by
  letI := WT.dmTopology g n
  intro y hy U hu
  obtain ⟨A,rfl⟩ := Quotient.exists_rep y
  have hn : A.val.curve.nodes.Nonempty :=
    nonempty_iff_ne_empty.mpr (fun he => hy ⟨A,he,rfl⟩)
  obtain ⟨B,_,_,_,hk⟩ := choose_old g n h A _ hn.choose_spec
  let f := fun b => DMcoarsePoint (markedRelation g n) (B.obj b)
  have he : f B.b0 = DMcoarsePoint _ A :=
    (DMcoarsePoint_eq _ (B.obj B.b0) A).mpr (markedIso_iff_nonemptyIso.mpr ⟨B.iso0⟩)
  have hf : Continuous f := analytic_base h B.data
  have hU : f ⁻¹' U ∈ 𝓝 B.b0 := hf.continuousAt (by rw [he];exact hu)
  obtain ⟨V,hv,hvU,hp⟩ := collar B _ hU
  refine ⟨f '' V,cover_near B h hk V hv,image_subset_iff.mpr hvU,?_⟩
  have hh : (f '' V ∩ smoothClasses g n) =
      f '' (V ∩ {b | (B.obj b).val.curve.nodes = ∅}) := by
    ext z
    constructor
    · rintro ⟨⟨b,hb,rfl⟩,hz⟩
      exact ⟨b,⟨hb,(smooth_at_class _).mp hz⟩,rfl⟩
    rintro ⟨b,⟨hb,hb'⟩,rfl⟩
    exact ⟨⟨b,hb,rfl⟩,(smooth_at_class _).mpr hb'⟩
  rw [hh]
  exact hp.image _ hf.continuousOn


end ImplicitAtlas.Impl.Full.XP.Completion.CurveFamilies.Bridge

