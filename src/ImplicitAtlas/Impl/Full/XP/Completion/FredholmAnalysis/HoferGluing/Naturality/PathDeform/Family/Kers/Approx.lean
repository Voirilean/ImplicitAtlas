import ImplicitAtlas.Impl.Full.XP.Completion.FredholmAnalysis.HoferGluing.Naturality.PathDeform.Family.Kers.Broken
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
variable {r : FloerEnd T}
variable {m₁ m₁' : FloerModelledDatum T p q k δ}
  {m₂ m₂' : FloerModelledDatum T q r k δ}
  (g : FloerPathDeformGeom m₁ m₁' m₂ m₂')
  (U₁ : UniformCompactStab g.t₁ g.F₁)
  (U₂ : UniformCompactStab g.t₂ g.F₂)

open scoped ContDiff
open ImplicitAtlas.Full.EL.FloerGluingAssoc

/-- Approximation in fixed low-weight norms. The long-neck diagram and both
endpoint transports are entirely prescribed by the original geometric data.
Only the representative in the glued kernel is chosen here. -/
def ApproxAt {d : ℝ} {γ : unitInterval → unitInterval}
    (V : LocalFrame U₁ γ d) (Z : LocalFrame U₂ γ d)
    (s : unitInterval) (ε c L : ℝ) : Prop :=
  ∀ {d₀ : FloerGluingDiagram m₁ m₂} {d₁ : FloerGluingDiagram m₁' m₂'}
    {t₃ : FloerTransport d₀.glued d₁.glued}
    (F₃ : FloerDataFamily d₀.glued d₁.glued t₃.W t₃.Y t₃.entry t₃.exit t₃.entry' t₃.exit'
      (fun z => (t₃.path z).1)),
    d₀.IsPregluing g.A L → F₃.weight s = g.F₁.weight s →
    (F₃.stage s).map = d₀.glued.stage.map →
    (∀ y : ℝ, 0 ≤ y →
      (F₃.stage s).path.H y = (g.F₁.stage s).path.H (y - L) ∧
      (F₃.stage s).path.J y = (g.F₁.stage s).path.J (y - L)) →
    (∀ y : ℝ, y ≤ 0 →
      (F₃.stage s).path.H y = (g.F₂.stage s).path.H (y + L) ∧
      (F₃.stage s).path.J y = (g.F₂.stage s).path.J (y + L)) →
    ∀ (H : FloerPathDeformL3Data g U₁ U₂ L d₀ d₁ t₃ F₃)
      (x : stabilizedKernel (g.t₁.path s).1 U₁.L.toLinearMap)
      (z : stabilizedKernel (g.t₂.path s).1 U₂.L.toLinearMap)
      (ξ ζ : PlaneCoord → T.E),
      (g.F₁.src s).rel (g.F₁.Φ s x.1.2) ξ → (g.F₂.src s).rel (g.F₂.Φ s z.1.2) ζ →
      ∃ (u : V.D.W) (w : Z.D.W) (x' : Aux U₁.n × V.D.W) (z' : Aux U₂.n × Z.D.W)
        (v : t₃.W), V.D.src.rel u ξ ∧ Z.D.src.rel w ζ ∧
        ‖(x' - (x.1.1,u),z' - (z.1.1,w))‖ ≤ ε * ‖((x.1.1,u),(z.1.1,w))‖ ∧
        H.L₃ s (Fin.append x'.1 z'.1) + (t₃.path s).1 v = 0 ∧
        ∀ ξ' ζ' : PlaneCoord → T.E, V.D.src.rel x'.2 ξ' → Z.D.src.rel z'.2 ζ' →
          (F₃.src s).rel (F₃.Φ s v) (fun y =>
            collar true c (y 1) • ξ' (y - axial true L) +
            collar false c (y 1) • ζ' (y - axial false L))

theorem local_approximation (hpre : FloerGluingPreglue)
    (hs : letI := T.σ.manifold; ContMDiff 𝓘(ℝ, PlaneCoord) T.I ∞ (m₁.stage.map.outward true))
    (hs' : letI := T.σ.manifold; ContMDiff 𝓘(ℝ, PlaneCoord) T.I ∞ (m₂.stage.map.outward true))
    (h₁ : ∃ S : ℝ, ∀ y : PlaneCoord, S ≤ |y 1| → m₁.stage.map.outward true y =
      if 0 ≤ y 1 then p.loop (y 0 : FloerTime) else q.loop (y 0 : FloerTime))
    (h₂ : ∃ S : ℝ, ∀ y : PlaneCoord, S ≤ |y 1| → m₂.stage.map.outward true y =
      if 0 ≤ y 1 then q.loop (y 0 : FloerTime) else r.loop (y 0 : FloerTime))
    (a : unitInterval) :
    ∃ (d : ℝ) (γ : unitInterval → unitInterval)
      (V : LocalFrame U₁ γ d) (Z : LocalFrame U₂ γ d),
      γ 0 = a ∧ 0 < d ∧ d < g.F₁.minWeight ∧ d < g.F₂.minWeight ∧
      ∀ ε : ℝ, 0 < ε → ∃ c N : ℝ, 2 ≤ c ∧ g.L_geom ≤ N ∧
        ∀ᶠ s in 𝓝 a, ∀ L, N ≤ L → ApproxAt g U₁ U₂ V Z s ε c L := by
  let d := min g.F₁.minWeight g.F₂.minWeight / 2
  have hmpos := lt_min g.F₁.minWeight_pos g.F₂.minWeight_pos
  have hd : 0 < d := half_pos hmpos
  have hd₁ : d < g.F₁.minWeight := (half_lt_self hmpos).trans_le (min_le_left _ _)
  have hd₂ : d < g.F₂.minWeight := (half_lt_self hmpos).trans_le (min_le_right _ _)
  obtain ⟨O,hO,hv⟩ := regular_view g.F₁ hd hd₁.le
    (fun s t => (g.map₁_const s).trans (g.map₁_const t).symm) a
  obtain ⟨O',hO',hz⟩ := regular_view g.F₂ hd hd₂.le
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
  refine ⟨d,γ,V,Z,h0,hd,hd₁,hd₂,fun ε hε => ?_⟩
  obtain ⟨c,hc,hc'⟩ := uniform_correction V Z hpre (σ a)
    (hid.self_of_nhds.trans h0.symm) hd₁.le hd₂.le hm R
    (by unfold R; omega) (by unfold R; omega) hsm hsm' g.A ε hε
  let N := max ((R:ℝ) + c + 4) (max (U₁.R_supp + 3) (U₂.R_supp + 3))
  refine ⟨c,max g.L_geom N,hc,le_max_left _ _,?_⟩
  filter_upwards [hid,(hσ.tendsto a).eventually hc'] with s hsid hcs
  intro L hL
  obtain ⟨hl,hls⟩ := max_le_iff.mp ((le_max_right g.L_geom N).trans hL)
  obtain ⟨hL₁,hL₂⟩ := max_le_iff.mp hls
  obtain ⟨E,G,hE,hG,hcorr⟩ := hcs L hl
  rw [← hsid]
  intro d₀ d₁ t₃ F₃ hd₀ hw hmap hp hp' H x z ξ ζ hξ hζ
  obtain ⟨u,hu,hx⟩ := broken_kernel V (σ s) (hd₁.le.trans (g.F₁.minWeight_le _))
    ((g.map₁_const _).trans (V.map_ref.trans (g.map₁_const _)).symm) x ξ hξ
  obtain ⟨w,hw',hz⟩ := broken_kernel Z (σ s) (hd₂.le.trans (g.F₂.minWeight_le _))
    ((g.map₂_const _).trans (Z.map_ref.trans (g.map₂_const _)).symm) z ζ hζ
  obtain ⟨x',z',hx',hz',hn⟩ := hcorr _ _ hx hz
  obtain ⟨ξ',hξ'⟩ := V.D.src.isRealization.exists_rep x'.2
  obtain ⟨ζ',hζ'⟩ := Z.D.src.isRealization.exists_rep z'.2
  obtain ⟨v,hv,hrep⟩ := actual_kernel g U₁ U₂ V Z R (by unfold R; omega)
    (by unfold R; omega) hsm hsm' hd₁ c L hc hl hL₁ hL₂ (σ s)
    hE hG x' z' hx' hz' ξ' ζ' hξ' hζ' F₃ hd₀ hw hmap hp hp' H
  refine ⟨u,w,x',z',v,hu,hw',hn,hv,?_⟩
  intro α β hα hβ
  refine sourceModel_rel_of_ae _ hrep ?_
  filter_upwards [Seminorm.ae_shift (-axial true L) (sourceModel_rel_ae_eq V.D.src hξ' hα),
    Seminorm.ae_shift (-axial false L) (sourceModel_rel_ae_eq Z.D.src hζ' hβ)] with y ha hb
  simp only [sub_eq_add_neg,ha,hb]

end ImplicitAtlas.Impl.Full.XP.Completion.FredholmAnalysis.HoferGluing.Naturality.PathDeform.Family.Kers
end
