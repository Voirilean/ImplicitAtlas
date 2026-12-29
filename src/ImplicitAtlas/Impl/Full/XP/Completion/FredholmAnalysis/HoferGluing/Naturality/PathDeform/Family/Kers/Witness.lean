import ImplicitAtlas.Impl.Full.XP.Completion.FredholmAnalysis.HoferGluing.Naturality.PathDeform.Family.Kers.Narrow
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
open ImplicitAtlas.Full.EL.FloerGluingAssoc
open ImplicitAtlas.Impl.Full.XP.Completion.FredholmAnalysis.HoferGluing.Preglue
open ImplicitAtlas.Impl.Full.XP.Completion.FredholmAnalysis.HoferGluing.ChoiceIndep.Neck
  (floerMetric_nonneg' floerMetric_add_sq_le)
variable {r : FloerEnd T}
variable {m₁ m₁' : FloerModelledDatum T p q k δ}
  {m₂ m₂' : FloerModelledDatum T q r k δ}
  (g : FloerPathDeformGeom m₁ m₁' m₂ m₂')
  (U₁ : UniformCompactStab g.t₁ g.F₁)
  (U₂ : UniformCompactStab g.t₂ g.F₂)

open scoped ContDiff
open ImplicitAtlas.Full.EL.FloerGluingAssoc


/-- Uniform detection by the actual geometric cross-pairing. The narrow
representative always exists, including at the zero vector. -/
def DetectedAt (s : unitInterval) (L : ℝ) : Prop :=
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

      ∃ u, (F₃.src s).rel u (narrow true L ξ + narrow false L ζ) ∧
        ((x,z) ≠ 0 → ∃ (b : Aux (U₁.n+U₂.n)) (v : t₃.W),
        H.L₃ s b + (t₃.path s).1 v = 0 ∧
        0 < (ImplicitAtlas.Full.EL.stdAuxInnerProduct (U₁.n+U₂.n)).inner
          (Fin.append x.1.1 z.1.1) b + l2InnerVal (datum t₃ F₃ s) u (F₃.Φ s v))

theorem local_detection (hpre : FloerGluingPreglue)
    (hs : letI := T.σ.manifold; ContMDiff 𝓘(ℝ, PlaneCoord) T.I ∞ (m₁.stage.map.outward true))
    (hs' : letI := T.σ.manifold; ContMDiff 𝓘(ℝ, PlaneCoord) T.I ∞ (m₂.stage.map.outward true))
    (h₁ : ∃ S : ℝ, ∀ y : PlaneCoord, S ≤ |y 1| → m₁.stage.map.outward true y =
      if 0 ≤ y 1 then p.loop (y 0 : FloerTime) else q.loop (y 0 : FloerTime))
    (h₂ : ∃ S : ℝ, ∀ y : PlaneCoord, S ≤ |y 1| → m₂.stage.map.outward true y =
      if 0 ≤ y 1 then q.loop (y 0 : FloerTime) else r.loop (y 0 : FloerTime))
    (a : unitInterval) :
    ∃ N : ℝ, g.L_geom ≤ N ∧ ∀ᶠ s in 𝓝 a, ∀ L, N ≤ L → DetectedAt g U₁ U₂ s L := by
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

  obtain ⟨M₁,hM₁,hg₁⟩ := metric_ratio (F := g.F₁)
  obtain ⟨M₂,hM₂,hg₂⟩ := metric_ratio (F := g.F₂)
  let M := max M₁ M₂
  have hM : 1 ≤ M := hM₁.trans (le_max_left _ _)
  have hdom₁ := dominates_mono (F := g.F₁) hg₁ (le_max_left M₁ M₂)
  have hdom₂ := dominates_mono (F := g.F₂) hg₂ (le_max_right M₁ M₂)
  obtain ⟨ε,hε,N₀,hgap⟩ := relative_gap V Z (σ a)
    (hid.self_of_nhds.trans h0.symm) hd₁.le hd₂.le M hM
    (energy_cont V.D hpre (by unfold R; omega) hsm)
    (energy_cont Z.D hpre (by unfold R; omega) hsm')
  obtain ⟨c,hc,hc'⟩ := uniform_correction V Z hpre (σ a)
    (hid.self_of_nhds.trans h0.symm) hd₁.le hd₂.le hm R
    (by unfold R; omega) (by unfold R; omega) hsm hsm' g.A ε hε
  let N := max ((R:ℝ) + c + 4) (max (U₁.R_supp + 3) (U₂.R_supp + 3))

  refine ⟨max g.L_geom (max N (N₀+c)),le_max_left _ _,?_⟩
  filter_upwards [hid,(hσ.tendsto a).eventually hc',(hσ.tendsto a).eventually hgap]
    with s hsid hcs hgs
  intro L hL'
  have hL := (le_max_left N (N₀+c)).trans ((le_max_right _ _).trans hL')
  have hlong : N₀ ≤ L-c := by
    have := (le_max_right N (N₀+c)).trans ((le_max_right _ _).trans hL')
    linarith
  obtain ⟨hl,hls⟩ := max_le_iff.mp hL
  obtain ⟨hL₁,hL₂⟩ := max_le_iff.mp hls
  obtain ⟨E,G,hE,hG,hcorr⟩ := hcs L hl
  rw [← hsid]
  intro d₀ d₁ t₃ F₃ hd₀ hw hmap hp hp' H x z ξ ζ hξ hζ

  let i := γ (σ s)
  let D := datum g.t₁ g.F₁ i
  let Q := datum g.t₂ g.F₂ i
  let W := datum t₃ F₃ i
  have hV : V.D.stage.map = m₁.stage.map := V.map_ref.trans (g.map₁_const _)
  have hZ : Z.D.stage.map = m₂.stage.map := Z.map_ref.trans (g.map₂_const _)
  have hDV : D.stage.map = V.D.stage.map := (g.map₁_const i).trans hV.symm
  have hQZ : Q.stage.map = Z.D.stage.map := (g.map₂_const i).trans hZ.symm
  have hsp : Splice g.A L V.D.stage.map Z.D.stage.map W.stage.map := by
    change Splice _ _ _ _ (F₃.stage i).map
    rw [hV,hZ,show (F₃.stage i).map = _ from hmap]
    exact splice_pregluing hd₀
  obtain ⟨hu₁,hu₂⟩ := map_agree g.A hc hl hsm hsm' hsp
  obtain ⟨hp₁,hp₂⟩ := path_agree hc hl (show g.F₁.R ≤ R by unfold R; omega)
    (show g.F₂.R ≤ R by unfold R; omega) _ (g.path_matches i) W.stage.path hp hp'
  obtain ⟨P,hP⟩ := narrow_exists D Q W hw (hw.trans (g.weight_eq i)) R
    (by unfold IsSmoothEndConstantAt; rw [hDV]; exact hsm)
    (by unfold IsSmoothEndConstantAt; rw [hQZ]; exact hsm')
    c L hc (by linarith [Nat.cast_nonneg (α := ℝ) R])
    (by rw [hDV];exact hu₁) (by rw [hQZ];exact hu₂) hξ hζ
  refine ⟨P,hP,fun hne => ?_⟩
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

  have hnz : ((x.1.1,u),(z.1.1,w)) ≠ 0 := by
    intro hh
    have hx0 : (x.1.1,u) = (0,0) := congrArg Prod.fst hh
    have hz0 : (z.1.1,w) = (0,0) := congrArg Prod.snd hh
    rw [(Prod.mk.inj hx0).2] at hu
    rw [(Prod.mk.inj hz0).2] at hw'
    have hxw : x.1.2 = 0 := (g.F₁.Φ i).injective
      ((transfer_zero D V.D hξ hu).trans (map_zero _).symm)
    have hzw : z.1.2 = 0 := (g.F₂.Φ i).injective
      ((transfer_zero Q Z.D hζ hw').trans (map_zero _).symm)
    exact hne (Prod.ext (Subtype.ext (Prod.ext (Prod.mk.inj hx0).1 hxw))
      (Subtype.ext (Prod.ext (Prod.mk.inj hz0).1 hzw)))
  have hpos := hgs c L hc hlong _ _ hx hz hnz (x',z') hn
  refine ⟨Fin.append x'.1 z'.1,v,hv,?_⟩
  exact actual_positive V Z W c L M hc hM
    (compare_shift V.D W true c L M _ i V.path_ref hu₁ hp₁ hdom₁)
    (compare_shift Z.D W false c L M _ i Z.path_ref hu₂ hp₂ hdom₂)
    (x.1.1,u) x' (z.1.1,w) z' hu hw' hξ' hζ' hP hrep hpos

end ImplicitAtlas.Impl.Full.XP.Completion.FredholmAnalysis.HoferGluing.Naturality.PathDeform.Family.Kers
end
