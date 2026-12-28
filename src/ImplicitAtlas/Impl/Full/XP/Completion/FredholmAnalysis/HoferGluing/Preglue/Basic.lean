import ImplicitAtlas.Specs.Full.EL.FloerGluingSplit
import ImplicitAtlas.Impl.Full.XP.Completion.FredholmAnalysis.HoferGluing.Preglue.ModelledDatum
import ImplicitAtlas.Impl.Full.XP.Completion.FredholmAnalysis.HoferGluing.Preglue.Stabilization
import ImplicitAtlas.Impl.Full.XP.Completion.FredholmAnalysis.HoferGluing.Preglue.Path
import ImplicitAtlas.Impl.Full.XP.Completion.FredholmAnalysis.HoferGluing.Preglue.Map
import ImplicitAtlas.Impl.Full.XP.Completion.FredholmAnalysis.HoferGluing.Preglue.MapClass
import ImplicitAtlas.Impl.Full.XP.Completion.FredholmAnalysis.HoferGluing.Preglue.Inner
import ImplicitAtlas.Impl.Full.XP.Completion.FredholmAnalysis.HoferGluing.Preglue.SectionPreglue

/-!
# Pillar 2 of `XT3_FA2_HOFER_GLUE`: geometric pregluing (`L2Sub = ⊤`) and compact stabilization

Assembles `FloerGluingPreglue` ([FH93, Prop. 9]; Pardon §C.13.2/C.13.5 pp. 193, 197–199):
1. For any matching pair `(m₁, m₂)` and tube `A : FloerTube q`, for all sufficiently large `L`
   constructs a `FloerGluingDiagram m₁ m₂` with `d.IsPregluing A L` and `d.L2Sub = ⊤`;
2. For any `FloerModelledDatum m`, proves `Nonempty (FloerCompactStabilization m)`.
-/

noncomputable section

namespace ImplicitAtlas.Impl.Full.XP.Completion.FredholmAnalysis.HoferGluing.Preglue

open ImplicitAtlas.Full.EL

/-- Part 1 of `FloerGluingPreglue`: existence of pregluing diagrams with `d.L2Sub = ⊤`. -/
theorem pregluingExistence {T : FloerTarget} {p q r : FloerEnd T} {k : ℕ} {δ : ℝ}
    (m₁ : FloerModelledDatum T p q k δ) (m₂ : FloerModelledDatum T q r k δ)
    (hm : m₁.stage.path.matches m₂.stage.path) (A : FloerTube q) :
    ∃ L₀ : ℝ, ∀ L : ℝ, L₀ ≤ L →
      ∃ d : FloerGluingDiagram m₁ m₂, d.IsPregluing A L ∧ d.L2Sub = ⊤ := by
  obtain ⟨P⟩ := exists_preglueThreshold m₁ m₂ A
  refine ⟨P.L₀, fun L hL => ?_⟩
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
      map := preglueMap P L hL
      weighted := preglueMap_weighted P hL
      left := gluedPath_left m₁ m₂ hm L hL₁ hL₂ Rglued hR₂
      right := gluedPath_right m₁ m₂ hm L hL₁ hL₂ Rglued hR₁ }
  obtain ⟨glued, hpath_eq, hmap_eq⟩ := exists_modelledDatum stageGlued
  have hmap_pos : ∀ (t : ImplicitAtlas.Full.AN.FloerTime) (s : ℝ), 1 ≤ s →
      glued.stage.map.u (t, s) = m₁.stage.map.u (t, s - L) := fun t s hs => by
    rw [hmap_eq]
    exact preglueMap_pos P hL t s hs
  have hmap_neg : ∀ (t : ImplicitAtlas.Full.AN.FloerTime) (s : ℝ), s ≤ -1 →
      glued.stage.map.u (t, s) = m₂.stage.map.u (t, s + L) := fun t s hs => by
    rw [hmap_eq]
    exact preglueMap_neg P hL t s hs
  let d : FloerGluingDiagram m₁ m₂ :=
    { glued := glued
      legal := hm
      gluedClass := by
        rw [hmap_eq]
        exact preglueMap_class P hL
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
  refine ⟨d, ?_, rfl⟩
  refine ⟨rfl, hL₁, hL₂, ?_, ?_, ?_, ?_, ?_⟩
  · intro s hs
    change glued.stage.path.H s = _ ∧ glued.stage.path.J s = _
    rw [hpath_eq]
    exact gluedPath_nonneg m₁ m₂ hm L hL₁ hL₂ s hs
  · intro s hs
    change glued.stage.path.H s = _ ∧ glued.stage.path.J s = _
    rw [hpath_eq]
    exact gluedPath_nonpos m₁ m₂ hm L hL₁ hL₂ s hs
  · exact hmap_pos
  · exact hmap_neg
  · intro t s hs
    change _ ∧ _ ∧ glued.stage.map.u (t, s) = _
    rw [hmap_eq]
    exact preglueMap_neck P hL t s hs

/-- Main theorem of `XT3_FA2_HOFER_GLUE_PREGLUE`: geometric pregluing (`L2Sub = ⊤`) and
compactly supported surjective stabilizations for all Floer modelled data. -/
theorem proved : FloerGluingPreglue :=
  ⟨fun m₁ m₂ hm A => pregluingExistence m₁ m₂ hm A, fun m => compactStabilization m⟩

end ImplicitAtlas.Impl.Full.XP.Completion.FredholmAnalysis.HoferGluing.Preglue

end
