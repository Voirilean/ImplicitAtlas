import ImplicitAtlas.Impl.Full.XP.Completion.FredholmAnalysis.HoferGluing.Naturality.PathDeform.Family.L3.Equation
import ImplicitAtlas.Impl.Full.XP.Completion.FredholmAnalysis.HoferLocal.PathIndependence.UnitaryLoop.UnitaryReplacement.Homotopy.LocalTransport

/-! # Uniform stabilization along synchronous deformations of matching Floer paths -/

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
open scoped Manifold ContDiff

open ImplicitAtlas.Impl.Full.XP.TerminalAnalysis.RecoveredFredholm.FloerEndMap

attribute [local instance] FloerDataFamily.normedWs FloerDataFamily.spaceWs
  FloerDataFamily.normedYs FloerDataFamily.spaceYs
variable {T : FloerTarget} {p q : FloerEnd T} {k : ℕ} {δ : ℝ}
  {m n : FloerModelledDatum T p q k δ} {t : FloerTransport m n}

open ImplicitAtlas.Impl.Full.XP.Completion.FredholmAnalysis.HoferGluing

variable {r : FloerEnd T}
variable {m₁ m₁' : FloerModelledDatum T p q k δ}
  {m₂ m₂' : FloerModelledDatum T q r k δ}
  (g : FloerPathDeformGeom m₁ m₁' m₂ m₂')
  (U₁ : UniformCompactStab g.t₁ g.F₁)
  (U₂ : UniformCompactStab g.t₂ g.F₂)

open ImplicitAtlas.Full.EL.FloerGluingAssoc

theorem surj_of_coupled {d : ℝ} {γ : unitInterval → unitInterval}
    (V : LocalFrame U₁ γ d) (Z : LocalFrame U₂ γ d)
    (R : ℕ) (hR : g.F₁.R ≤ R) (hR' : g.F₂.R ≤ R)
    (hs : IsSmoothEndConstantAt V.D R) (hs' : IsSmoothEndConstantAt Z.D R)
    (hle : d ≤ g.F₁.minWeight)
    (c L : ℝ) (hc : 2 ≤ c) (hL : (R:ℝ) + c + 4 ≤ L)
    (hL₁ : U₁.R_supp + 3 ≤ L) (hL₂ : U₂.R_supp + 3 ≤ L)
    (s : unitInterval) (hsolve : Coupled V Z c L s) :
    SurjectiveAt g U₁ U₂ (γ s) L := by
  intro d₀ d₁ t₃ F₃ hd hw hm h₁ h₂ B hB
  let D := datum t₃ F₃ (γ s)
  let M := (F₃.Ψ (γ s)).toLinearEquiv.toLinearMap.comp B.toLinearMap
  have hV : V.D.stage.map = m₁.stage.map := V.map_ref.trans (g.map₁_const _)
  have hZ : Z.D.stage.map = m₂.stage.map := Z.map_ref.trans (g.map₂_const _)
  have hu : Splice g.A L V.D.stage.map Z.D.stage.map D.stage.map := by
    change Splice _ _ _ _ (F₃.stage (γ s)).map
    rw [hV,hZ,hm]
    exact splice_pregluing hd
  obtain ⟨hu₁,hu₂⟩ := map_agree g.A hc hL hs hs' hu
  obtain ⟨hp₁,hp₂⟩ := path_agree hc hL hR hR' _ (g.path_matches _) D.stage.path h₁ h₂
  have hov := frame_overlap V Z hL hR hR' s g.path_matches hs hs'
  have hsurj : Function.Surjective (stabilizedValue D.op M) := by
    have hle' : d ≤ F₃.weight (γ s) := by rw [hw]; exact hle.trans (g.F₁.minWeight_le _)
    refine by_lowering D M V.D.stage.small.2.1 hle' ?_
    intro G j hp hmap hj η N hN hη
    refine pair_solve V Z s D G hmap hp hw (hw.trans (g.weight_eq _)) c L hc
      (by linarith [Nat.cast_nonneg (α := ℝ) R]) hL₁ hL₂ hu₁ hu₂
      ((g.map₁_const _).trans hV.symm) ((g.map₂_const _).trans hZ.symm)
      hp₁ hp₂ hov R hs hs' hsolve (j.comp M) ?_ η N hN hη
    exact fun a b α β ha hb => hj _ _ (hB a b α β ha hb)
  intro y
  obtain ⟨⟨a,w⟩, hw'⟩ := hsurj (F₃.Ψ (γ s) y)
  refine ⟨(a,(F₃.Φ (γ s)).symm w), ?_⟩
  change F₃.Ψ (γ s) (B a) + F₃.op (γ s) w = F₃.Ψ (γ s) y at hw'
  change B a + (t₃.path (γ s)).1 ((F₃.Φ (γ s)).symm w) = y
  apply (F₃.Ψ (γ s)).injective
  rw [F₃.path_eq, conjugated_apply, ContinuousLinearEquiv.symm_symm,
    ContinuousLinearEquiv.apply_symm_apply, map_add, ContinuousLinearEquiv.apply_symm_apply]
  exact hw'

theorem local_neck (hpre : FloerGluingPreglue)
    (hs : letI := T.σ.manifold; ContMDiff 𝓘(ℝ, PlaneCoord) T.I ∞ (m₁.stage.map.outward true))
    (hs' : letI := T.σ.manifold; ContMDiff 𝓘(ℝ, PlaneCoord) T.I ∞ (m₂.stage.map.outward true))
    (h₁ : ∃ S : ℝ, ∀ y : PlaneCoord, S ≤ |y 1| → m₁.stage.map.outward true y =
      if 0 ≤ y 1 then p.loop (y 0 : FloerTime) else q.loop (y 0 : FloerTime))
    (h₂ : ∃ S : ℝ, ∀ y : PlaneCoord, S ≤ |y 1| → m₂.stage.map.outward true y =
      if 0 ≤ y 1 then q.loop (y 0 : FloerTime) else r.loop (y 0 : FloerTime))
    (a : unitInterval) :
    ∃ N : ℝ, ∀ᶠ s in 𝓝 a, ∀ L, N ≤ L → SurjectiveAt g U₁ U₂ s L := by
  let d := min g.F₁.minWeight g.F₂.minWeight
  have hd : 0 < d := lt_min g.F₁.minWeight_pos g.F₂.minWeight_pos
  obtain ⟨O,hO,hv⟩ := regular_view g.F₁ hd (min_le_left _ _)
    (fun s t => (g.map₁_const s).trans (g.map₁_const t).symm) a
  obtain ⟨O',hO',hz⟩ := regular_view g.F₂ hd (min_le_right _ _)
    (fun s t => (g.map₂_const s).trans (g.map₂_const t).symm) a
  obtain ⟨γ,hγ,h0,he,hγO,σ,hσ,hid⟩ := localize a (inter_mem hO hO')
  obtain ⟨V⟩ := exists_frame U₁ γ d (hv γ hγ h0 he (fun s => (hγO s).1))
  obtain ⟨Z⟩ := exists_frame U₂ γ d (hz γ hγ h0 he (fun s => (hγO s).2))
  obtain ⟨S,hS⟩ := h₁
  obtain ⟨S',hS'⟩ := h₂
  obtain ⟨n,hn⟩ := exists_nat_gt (max S S')
  let R := max n (max (max g.F₁.R g.F₂.R) (max V.D.R Z.D.R))
  have hR : max S S' ≤ (R:ℝ) := hn.le.trans (Nat.cast_le.mpr (le_max_left _ _))
  have hsm : IsSmoothEndConstantAt V.D R := by
    unfold IsSmoothEndConstantAt
    rw [V.map_ref,g.map₁_const]
    exact ⟨hs, fun y hy => hS _ ((le_max_left _ _).trans (hR.trans hy))⟩
  have hsm' : IsSmoothEndConstantAt Z.D R := by
    unfold IsSmoothEndConstantAt
    rw [Z.map_ref,g.map₂_const]
    exact ⟨hs', fun y hy => hS' _ ((le_max_right _ _).trans (hR.trans hy))⟩
  have hm : V.D.stage.path.matches Z.D.stage.path := by
    rw [V.path_ref,Z.path_ref]
    exact g.path_matches _
  obtain ⟨c,hc,hc'⟩ := coupled_eventually V Z hpre (σ a)
    (hid.self_of_nhds.trans h0.symm) (min_le_left _ _) (min_le_right _ _)
    hm R (by unfold R; omega) (by unfold R; omega) hsm hsm' g.A
  refine ⟨max ((R:ℝ) + c + 4) (max (U₁.R_supp + 3) (U₂.R_supp + 3)),?_⟩
  filter_upwards [hid,(hσ.tendsto a).eventually hc'] with s hsid hcs
  intro L hL
  obtain ⟨hL',hL''⟩ := max_le_iff.mp hL
  obtain ⟨hL₁,hL₂⟩ := max_le_iff.mp hL''
  rw [← hsid]
  exact surj_of_coupled g U₁ U₂ V Z R (by unfold R; omega) (by unfold R; omega)
    hsm hsm' (min_le_left _ _) c L hc hL' hL₁ hL₂ (σ s) (hcs L hL')

/-- Pardon (C.13.21), stabilization over the compact parameter interval. -/
theorem proved : FloerPathDeformL3Step := by
  intro hpre _ T p q r k δ m₁ m₁' m₂ m₂' _ _ _ _ hs hs' h₁ h₂ g U₁ U₂
  exact assemble_local g U₁ U₂ (local_neck g U₁ U₂ hpre hs hs' h₁ h₂)

end ImplicitAtlas.Impl.Full.XP.Completion.FredholmAnalysis.HoferGluing.Naturality.PathDeform.Family.L3
end
