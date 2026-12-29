import ImplicitAtlas.Specs.Full.EL.FloerGluingTubeIndepSplit
import ImplicitAtlas.Impl.Full.XP.Completion.FredholmAnalysis.HoferGluing.Preglue.Basic
import ImplicitAtlas.Impl.Full.XP.Completion.FredholmAnalysis.HoferGluing.ChoiceIndep.Tube.Geom.TubeGeomMap
import ImplicitAtlas.Impl.Full.XP.Completion.FredholmAnalysis.HoferGluing.ChoiceIndep.Tube.Geom.StageCont
import ImplicitAtlas.Impl.Full.XP.Completion.FredholmAnalysis.HoferGluing.ChoiceIndep.Tube.Geom.TransportGlue

/-!
# Geometric tube deformation family for Floer gluing (`XT3_FA2_HOFER_GLUE_INDEP_TUBE_GEOM`)

Proves `ImplicitAtlas.Full.EL.FloerTubeGeomDeform` (Pardon §C.13.5, (C.13.21)–(C.13.24);
Floer–Hofer [FH93, Thm. 10]):
for any matching pair `(m₁, m₂)` and tubes `A₁ A₂ : FloerTube q`, for all sufficiently large
neck lengths `L ≥ L₀` constructs a `FloerTubeDeformFamily m₁ m₂ A₁ A₂ L` interpolating between
pregluing diagrams in `A₁` and `A₂` with constant weight `δ`, constant Hamiltonian/almost-complex
path, fixed maps outside `|s| ≤ 1`, and identity bundle transports outside `|y 1| ≥ 1`.
-/

noncomputable section

set_option maxHeartbeats 1200000
set_option synthInstance.maxHeartbeats 80000

namespace ImplicitAtlas.Impl.Full.XP.Completion.FredholmAnalysis.HoferGluing.ChoiceIndep.Tube.Geom

open ImplicitAtlas.Full.AN ImplicitAtlas.Full.EL
open ImplicitAtlas.Impl.Full.XP.Completion.FredholmAnalysis.HoferGluing.Preglue

section Assembly

variable {T : FloerTarget} {p q r : FloerEnd T} {k : ℕ} {δ : ℝ}

/-- Construct a pregluing diagram `d` with `d.IsPregluing A L`, `d.L2Sub = ⊤`, and explicit
identifications of `d.glued.stage.path` and `d.glued.stage.map`. -/
private theorem mkPreglueDiagram
    (m₁ : FloerModelledDatum T p q k δ) (m₂ : FloerModelledDatum T q r k δ)
    (hm : m₁.stage.path.matches m₂.stage.path) (A : FloerTube q)
    (Q : PreglueThreshold m₁ m₂ A) {L : ℝ} (hL : Q.L₀ ≤ L) :
    let hL₁ : (m₁.R : ℝ) + 1 ≤ L := by
      have h1 := (le_max_left _ _).trans hL
      have h2 := le_max_left (m₁.R : ℝ) (m₂.R : ℝ)
      linarith
    let hL₂ : (m₂.R : ℝ) + 1 ≤ L := by
      have h1 := (le_max_left _ _).trans hL
      have h2 := le_max_right (m₁.R : ℝ) (m₂.R : ℝ)
      linarith
    ∃ d : FloerGluingDiagram m₁ m₂,
      d.IsPregluing A L ∧ d.L2Sub = ⊤ ∧
      d.glued.stage.path = gluedPath m₁ m₂ hm L hL₁ hL₂ ∧
      d.glued.stage.map = preglueMap Q L hL := by
  have hL₁ : (m₁.R : ℝ) + 1 ≤ L := by
    have h1 := (le_max_left _ _).trans hL
    have h2 := le_max_left (m₁.R : ℝ) (m₂.R : ℝ)
    linarith
  have hL₂ : (m₂.R : ℝ) + 1 ≤ L := by
    have h1 := (le_max_left _ _).trans hL
    have h2 := le_max_right (m₁.R : ℝ) (m₂.R : ℝ)
    linarith
  have hL0 : 0 ≤ L := by linarith
  let Rglued : ℕ := Nat.ceil L + max m₁.R m₂.R
  have hR₁ : L + (m₁.R : ℝ) ≤ (Rglued : ℝ) := by
    dsimp [Rglued]
    push_cast
    have hc : L ≤ (Nat.ceil L : ℝ) := Nat.le_ceil L
    have hm1 : (m₁.R : ℝ) ≤ max (m₁.R : ℝ) (m₂.R : ℝ) := le_max_left _ _
    linarith
  have hR₂ : L + (m₂.R : ℝ) ≤ (Rglued : ℝ) := by
    dsimp [Rglued]
    push_cast
    have hc : L ≤ (Nat.ceil L : ℝ) := Nat.le_ceil L
    have hm2 : (m₂.R : ℝ) ≤ max (m₁.R : ℝ) (m₂.R : ℝ) := le_max_right _ _
    linarith
  let stageGlued : FloerStage T p r k δ Rglued :=
    { path := gluedPath m₁ m₂ hm L hL₁ hL₂
      small := gluedPath_admissible m₁ m₂ hm L hL₁ hL₂
      map := preglueMap Q L hL
      weighted := preglueMap_weighted Q hL
      left := gluedPath_left m₁ m₂ hm L hL₁ hL₂ Rglued hR₂
      right := gluedPath_right m₁ m₂ hm L hL₁ hL₂ Rglued hR₁ }
  obtain ⟨glued, hpath_eq, hmap_eq⟩ := exists_modelledDatum stageGlued
  have hmap_pos : ∀ (t : FloerTime) (s : ℝ), 1 ≤ s →
      glued.stage.map.u (t, s) = m₁.stage.map.u (t, s - L) := fun t s hs => by
    rw [hmap_eq]
    exact preglueMap_pos Q hL t s hs
  have hmap_neg : ∀ (t : FloerTime) (s : ℝ), s ≤ -1 →
      glued.stage.map.u (t, s) = m₂.stage.map.u (t, s + L) := fun t s hs => by
    rw [hmap_eq]
    exact preglueMap_neg Q hL t s hs
  let d : FloerGluingDiagram m₁ m₂ :=
    { glued := glued
      legal := hm
      gluedClass := by
        rw [hmap_eq]
        exact preglueMap_class Q hL
      L2Sub := ⊤
      inner := l2Inner glued
      inner_symm := l2Inner_symm glued
      inner_nonneg := l2Inner_nonneg glued
      inner_pos := l2Inner_pos glued
      inner_l2 := l2Inner_l2 glued
      shift := preglueShift L
      preglue := preglueLinear m₁ m₂ glued L hL0 hmap_pos hmap_neg
      range_preglue_le := le_top
      preglue_rep := preglueLinear_rep m₁ m₂ glued L hL0 hmap_pos hmap_neg }
  refine ⟨d, ?_, rfl, hpath_eq, hmap_eq⟩
  refine ⟨rfl, hL₁, hL₂, ?_, ?_, hmap_pos, hmap_neg, ?_⟩
  · intro s hs
    change glued.stage.path.H s = _ ∧ glued.stage.path.J s = _
    rw [hpath_eq]
    exact gluedPath_nonneg m₁ m₂ hm L hL₁ hL₂ s hs
  · intro s hs
    change glued.stage.path.H s = _ ∧ glued.stage.path.J s = _
    rw [hpath_eq]
    exact gluedPath_nonpos m₁ m₂ hm L hL₁ hL₂ s hs
  · intro t s hs
    change _ ∧ _ ∧ glued.stage.map.u (t, s) = _
    rw [hmap_eq]
    exact preglueMap_neck Q hL t s hs

end Assembly

/-- Main theorem of `XT3_FA2_HOFER_GLUE_INDEP_TUBE_GEOM`: existence of a geometric tube deformation
family interpolating between pregluing diagrams in `A₁` and `A₂` for all sufficiently large `L`. -/
theorem proved : FloerTubeGeomDeform := by
  intro T p q r k δ m₁ m₂ hm A₁ A₂
  obtain ⟨P⟩ := exists_tubeDeformThreshold m₁ m₂ A₁ A₂
  refine ⟨P.L₀, fun L hL => ?_⟩
  obtain ⟨d₁, hpre₁, hl2₁, hpath₁, hmap₁⟩ :=
    mkPreglueDiagram m₁ m₂ hm A₁ P.P₁ (P.le_P₁ hL)
  obtain ⟨d₂, hpre₂, hl2₂, hpath₂, hmap₂⟩ :=
    mkPreglueDiagram m₁ m₂ hm A₂ P.P₂ (P.le_P₂ hL)
  let γ := deformStage P hm L hL
  have hγ : @Continuous unitInterval (FloerStage T p r k δ (Nat.ceil L + max m₁.R m₂.R))
      inferInstance (FloerStage.standard T p r k δ (Nat.ceil L + max m₁.R m₂.R)) γ :=
    continuous_deformStage P hm hL
  have hpath_const : ∀ t : unitInterval, (γ t).path = d₁.glued.stage.path := fun _ => hpath₁.symm
  have hmap_out : ∀ (t : unitInterval) (θ : FloerTime) (s : ℝ), 1 ≤ |s| →
      (γ t).map.u (θ, s) = d₁.glued.stage.map.u (θ, s) := fun t θ s hs => by
    rw [hmap₁]
    exact deformMap_outside P hL t θ hs
  have h0p : d₁.glued.stage.path = (γ 0).path := hpath₁
  have h0m : d₁.glued.stage.map = (γ 0).map := hmap₁.trans (deformMap_zero P hL).symm
  have h1p : d₂.glued.stage.path = (γ 1).path := hpath₂
  have h1m : d₂.glued.stage.map = (γ 1).map := hmap₂.trans (deformMap_one P hL).symm
  obtain ⟨tr, F, hw, hp, hm_out, hsrc_out, htgt_out⟩ :=
    exists_transport_along_constOutside_stagePath γ hγ
      d₁.glued.stage.path d₁.glued.stage.map hpath_const hmap_out
      d₁.glued d₂.glued h0p h0m h1p h1m
  exact ⟨{
    d₁ := d₁
    d₂ := d₂
    preglue₁ := hpre₁
    l2Full₁ := hl2₁
    preglue₂ := hpre₂
    l2Full₂ := hl2₂
    transport := tr
    dataFam := F
    weight_const := hw
    path_const := hp
    map_agree_outside := hm_out
    srcTransport_outside := hsrc_out
    tgtTransport_outside := htgt_out }⟩

end ImplicitAtlas.Impl.Full.XP.Completion.FredholmAnalysis.HoferGluing.ChoiceIndep.Tube.Geom

end
