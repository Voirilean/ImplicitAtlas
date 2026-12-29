import ImplicitAtlas.Impl.Full.XP.Completion.FredholmAnalysis.HoferGluing.Naturality.PathDeform.Family.L3.View
import ImplicitAtlas.Impl.Full.XP.Completion.FredholmAnalysis.HoferLocal.PathIndependence.UnitaryLoop.UnitaryReplacement.Homotopy.LocalTransport


noncomputable section
set_option maxHeartbeats 2400000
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

open ImplicitAtlas.Impl.Full.XP.Completion.FredholmAnalysis.HoferGluing
private theorem shifted_general {p' q' : FloerEnd T} {δ' : ℝ} {R' : ℕ}
    (m : FloerModelledDatum T p q k δ) (b : FloerStage T p' q' k δ' R')
    (c : FloerNormChoice b.includeData.1.raw) (hw : δ = δ')
    (v : PlaneCoord) (η : PlaneCoord → (PlaneCoord →L[ℝ] T.E))
    (hη : η ∈ m.tgt.choice.targetCarrier) (R : ℝ) (hs : ∀ y : PlaneCoord, R ≤ |y 1| → η y = 0)
    (O : Set PlaneCoord) (ho : IsOpen O)
    (hc : ∀ y : PlaneCoord, |(y + v) 1| ≤ R → y ∈ O)
    (hj : ∀ y ∈ O, b.path.J (y 1) = m.stage.path.J (y 1 + v 1))
    (hu : ∀ y ∈ O, b.includeData.1.raw.liftMap y = m.stage.includeData.1.raw.liftMap (y + v)) :
    (fun y : PlaneCoord => η (y + v)) ∈ c.targetCarrier := by
  subst δ'
  refine Associativity.TripleGeom.shifted_mem_targetCarrier_stage m b c v η hη R hs
    O {y | R < |(y + v) 1|} ho ?_ ?_ (fun y hy => hs _ (le_of_lt hy)) hj hu
  · exact isOpen_lt continuous_const (by fun_prop)
  · intro y
    exact (lt_or_ge R |(y + v) 1|).imp id (hc y)

variable {p' q' : FloerEnd T}
  {m' n' : FloerModelledDatum T p' q' k δ} {t' : FloerTransport m' n'}
  (F : FloerDataFamily m n t.W t.Y t.entry t.exit t.entry' t.exit' (fun s => (t.path s).1))
  (G : FloerDataFamily m' n' t'.W t'.Y t'.entry t'.exit t'.entry' t'.exit' (fun s => (t'.path s).1))

theorem shift_view {γ : unitInterval → unitInterval} {δ₀ : ℝ}
    (hF : HasView F δ₀ γ) (hG : HasView G δ₀ γ)
    (v : PlaneCoord) {R : ℝ} (O : Set PlaneCoord) (ho : IsOpen O)
    (hc : ∀ y : PlaneCoord, |(y + v) 1| ≤ R → y ∈ O)
    (hj : ∀ s y, y ∈ O → (G.stage s).path.J (y 1) = (F.stage s).path.J (y 1 + v 1))
    (hu : ∀ s y, y ∈ O → floerPoint (G.stage s).map y = floerPoint (F.stage s).map (y + v))
    {η : unitInterval → Form T} (hs : Supported R η) (h : Carries F γ η) :
    Carries G γ (fun s y => η s (y + v)) := by
  obtain ⟨d,D,σ,hd,hDp,hDu,hσ,h₁⟩ := hF
  obtain ⟨e,E,τ,he,hEp,hEu,hτ,h₂⟩ := hG
  have hsu : Supported (R + |v 1|) (fun s y => η s (y + v)) := by
    intro s y hy
    apply hs
    change R ≤ |y 1 + v 1|
    have ht := abs_sub (y 1 + v 1) (v 1)
    rw [add_sub_cancel_right] at ht
    linarith
  apply (h₂ _ _ hsu).mpr
  obtain ⟨u,hu',hη⟩ := (h₁ _ _ hs).mp h
  have hs' := pull_supported σ hs
  have hshift : ∀ α : Form T, α ∈ D.tgt.choice.targetCarrier →
      (∀ y : PlaneCoord, R ≤ |y 1| → α y = 0) →
      (fun y => (1 : ℝ) • α (y + v)) ∈ E.tgt.choice.targetCarrier := by
    intro α hα hR
    simp only [one_smul]
    refine shifted_general D E.stage E.tgt.choice (hd.trans he.symm) v α hα R hR O ho hc ?_ ?_
    · intro y hy
      rw [hEp,hDp]
      exact hj _ _ hy
    · intro y hy
      change floerPoint E.stage.map y = floerPoint D.stage.map (y + v)
      rw [hEu,hDu]
      exact hu _ _ hy
  obtain ⟨A,hA⟩ := band_transform D E R v (fun _ => 1) hshift
  let w : unitInterval → band D.tgt R := fun s => ⟨u s,_,hη s,hs' s⟩
  have hw : Continuous w := hu'.subtype_mk _
  refine ⟨fun s => A (w s),A.continuous.comp hw,fun s => ?_⟩
  refine targetModel_rel_of_ae _ (hA (w s) _ (hη s)) ?_
  filter_upwards with y
  by_cases hy : y ∈ O
  · have heq : τ s y = σ s (y + v) := by
      apply ContinuousLinearEquiv.toContinuousLinearMap_injective
      rw [hτ,hσ]
      have hv : (y+v) 1 = y 1 + v 1 := rfl
      simp only [standardMatrix,hj _ y hy,hu _ y hy,hv]
    simp only [one_smul,pull,heq]
  · have hzero := hs s (y + v) ((lt_of_not_ge (mt (hc y) hy)).le)
    simp only [one_smul,pull,hzero,ContinuousLinearMap.comp_zero]

theorem moving_shift
    (hF : ∀ s u, (F.stage s).map = (F.stage u).map)
    (hG : ∀ s u, (G.stage s).map = (G.stage u).map)
    (v : PlaneCoord) {R : ℝ} (O : Set PlaneCoord) (ho : IsOpen O)
    (hc : ∀ y : PlaneCoord, |(y + v) 1| ≤ R → y ∈ O)
    (hj : ∀ s y, y ∈ O → (G.stage s).path.J (y 1) = (F.stage s).path.J (y 1 + v 1))
    (hu : ∀ s y, y ∈ O → floerPoint (G.stage s).map y = floerPoint (F.stage s).map (y + v))
    {η : unitInterval → Form T} (hs : Supported R η) (h : Carries F id η) :
    Carries G id (fun s y => η s (y + v)) := by
  let δ₀ := min F.minWeight G.minWeight
  have hδ : 0 < δ₀ := lt_min F.minWeight_pos G.minWeight_pos
  have hloc : ∀ a : unitInterval, ∃ w : unitInterval → t'.Y, Continuous w ∧
      ∀ᶠ s in 𝓝 a, (G.tgt s).rel (G.Ψ s (w s)) (fun y => η s (y + v)) := by
    intro a
    obtain ⟨U,hU,h₁⟩ := regular_view F hδ (min_le_left _ _) hF a
    obtain ⟨V,hV,h₂⟩ := regular_view G hδ (min_le_right _ _) hG a
    obtain ⟨γ,hγ,h0,he,hUV,σ,hσ,hid⟩ := localize a (inter_mem hU hV)
    obtain ⟨u,hu',hu''⟩ := h
    have h' : Carries F γ (η ∘ γ) := ⟨u ∘ γ,hu'.comp hγ,fun s => hu'' _⟩
    obtain ⟨w,hw,hw'⟩ := shift_view F G
      (h₁ γ hγ h0 he (fun s => (hUV s).1)) (h₂ γ hγ h0 he (fun s => (hUV s).2))
      v O ho hc hj hu (fun s => hs (γ s)) h'
    refine ⟨w ∘ σ,hw.comp hσ,?_⟩
    filter_upwards [hid] with s hs'
    have ht := hw' (σ s)
    have hh : (G.tgt (γ (σ s))).rel (G.Ψ (γ (σ s)) (w (σ s)))
        (fun y => η (γ (σ s)) (y + v)) := ht
    rw [hs'] at hh
    exact hh
  choose w hw hr using hloc
  let u := fun s => w s s
  have hu' (s : unitInterval) : (G.tgt s).rel (G.Ψ s (u s)) (fun y => η s (y + v)) :=
    (hr s).self_of_nhds
  refine ⟨u,continuous_iff_continuousAt.mpr fun a => ?_,hu'⟩
  have he : u =ᶠ[𝓝 a] w a := by
    filter_upwards [hr a] with s hs'
    exact (G.Ψ s).injective ((G.tgt s).rel_injective (hu' s) hs')
  exact (hw a).continuousAt.congr he.symm

end ImplicitAtlas.Impl.Full.XP.Completion.FredholmAnalysis.HoferGluing.Naturality.PathDeform.Family.L3
end
