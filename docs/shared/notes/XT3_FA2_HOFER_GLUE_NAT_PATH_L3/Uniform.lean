import ImplicitAtlas.Impl.Full.XP.Completion.FredholmAnalysis.HoferGluing.Naturality.PathDeform.Family.L3.FamilyCont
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

private theorem compact_bound (P : unitInterval → ℝ → Prop)
    (h : ∀ a, ∃ N : ℝ, ∀ᶠ s in 𝓝 a, ∀ L, N ≤ L → P s L) :
    ∃ N : ℝ, ∀ L, N ≤ L → ∀ s, P s L := by
  classical
  choose N hN using h
  choose U hsub hop hU using fun a => mem_nhds_iff.mp (hN a)
  have hcov : (Set.univ : Set unitInterval) ⊆ ⋃ a, U a := fun a _ => Set.mem_iUnion.mpr ⟨a,hU a⟩
  obtain ⟨S,hS⟩ := isCompact_univ.elim_finite_subcover U hop hcov
  obtain ⟨M,hM⟩ := (S.finite_toSet.image N).bddAbove
  refine ⟨M, fun L hL s => ?_⟩
  obtain ⟨a,ha⟩ := Set.mem_iUnion.mp (hS (Set.mem_univ s))
  obtain ⟨has,hs⟩ := Set.mem_iUnion.mp ha
  exact hsub a hs L ((hM (Set.mem_image_of_mem N has)).trans hL)

variable {r : FloerEnd T}
variable {m₁ m₁' : FloerModelledDatum T p q k δ}
  {m₂ m₂' : FloerModelledDatum T q r k δ}
  (g : FloerPathDeformGeom m₁ m₁' m₂ m₂')
  (U₁ : UniformCompactStab g.t₁ g.F₁)
  (U₂ : UniformCompactStab g.t₂ g.F₂)

def SurjectiveAt (s : unitInterval) (L : ℝ) : Prop :=
      ∀ {d₀ : FloerGluingDiagram m₁ m₂} {d₁ : FloerGluingDiagram m₁' m₂'}
        {t₃ : FloerTransport d₀.glued d₁.glued}
        (F₃ : FloerDataFamily d₀.glued d₁.glued t₃.W t₃.Y t₃.entry t₃.exit t₃.entry' t₃.exit'
          (fun s => (t₃.path s).1)),
      d₀.IsPregluing g.A L → F₃.weight s = g.F₁.weight s →
      (F₃.stage s).map = d₀.glued.stage.map →
      (∀ x : ℝ, 0 ≤ x → (F₃.stage s).path.H x = (g.F₁.stage s).path.H (x - L) ∧
        (F₃.stage s).path.J x = (g.F₁.stage s).path.J (x - L)) →
      (∀ x : ℝ, x ≤ 0 → (F₃.stage s).path.H x = (g.F₂.stage s).path.H (x + L) ∧
        (F₃.stage s).path.J x = (g.F₂.stage s).path.J (x + L)) →
      ∀ B, Represents g U₁ U₂ L F₃ s B →
        Function.Surjective (stabilizedValue (t₃.path s).1 B.toLinearMap)


/-- Compactness provides a single threshold once the analytic estimate
is available throughout a neighborhood of each parameter. -/
theorem assemble_local
    (h : ∀ a, ∃ N : ℝ, ∀ᶠ s in 𝓝 a, ∀ L, N ≤ L → SurjectiveAt g U₁ U₂ s L) :
    ∃ (L_stab : ℝ) (hL_stab : g.L_geom ≤ L_stab),
      ∀ (L : ℝ) (hL : L_stab ≤ L),
        match g.gluedData L (le_trans hL_stab hL) with
        | ⟨d₀, d₁, t₃, F₃, _⟩ => Nonempty (FloerPathDeformL3Data g U₁ U₂ L d₀ d₁ t₃ F₃) := by
  obtain ⟨N,hN⟩ := compact_bound (SurjectiveAt g U₁ U₂) h
  let M := max g.L_geom (max (U₁.R_supp + 3) (U₂.R_supp + 3))
  refine ⟨max M N, (le_max_left _ _).trans (le_max_left M N), ?_⟩
  intro L hL
  obtain ⟨hM,hn⟩ := max_le_iff.mp hL
  obtain ⟨hL₁,hL₂⟩ := max_le_iff.mp (max_le_iff.mp hM).2
  split
  next d₀ d₁ t₃ F₃ h _ =>
    obtain ⟨hp₀, _, hp₁, _, hw, hm, hj₁, hj₂⟩ := h
    obtain ⟨B, hB, _⟩ := realize_all g U₁ U₂ L F₃ hL₁ hL₂ hp₀ hw hm
      (fun s x hx => (hj₁ s x hx).2) (fun s x hx => (hj₂ s x hx).2)
    refine assemble g U₁ U₂ L F₃ hp₀ hp₁ B hB ?_ ?_
    · exact continuous_representative g U₁ U₂ L F₃ hL₁ hL₂ hp₀ hm
        (fun s x hx => (hj₁ s x hx).2) (fun s x hx => (hj₂ s x hx).2) B hB
    · exact fun s => hN L hn s F₃ hp₀ (hw s) (hm s) (hj₁ s) (hj₂ s) (B s) (hB s)

end ImplicitAtlas.Impl.Full.XP.Completion.FredholmAnalysis.HoferGluing.Naturality.PathDeform.Family.L3
end
