import ImplicitAtlas.Specs.Full.EL.FloerHoferOrientation

/-!
# Preglued Hamiltonian and almost-complex-structure paths

For a matching pair `(m₁, m₂)` (`m₁.stage.path.minus = m₂.stage.path.plus`) and neck length
`L ≥ max m₁.R m₂.R + 1`, concatenates the shifted paths `s ↦ (H₁(s - L), J₁(s - L))` on `s ≥ 0`
and `s ↦ (H₂(s + L), J₂(s + L))` on `s ≤ 0`. On `(-1, 1)` both sides are identically equal to
`(q.H, m₁.stage.path.minus)`, so the concatenated path is globally smooth (`ContMDiff ∞`).
-/

noncomputable section

namespace ImplicitAtlas.Impl.Full.XP.Completion.FredholmAnalysis.HoferGluing.Preglue

open Filter Topology Set
open ImplicitAtlas.Full.AN ImplicitAtlas.Full.EL
open scoped Manifold ContDiff

section PathGluing

variable {T : FloerTarget} {p q r : FloerEnd T} {k : ℕ} {δ : ℝ}

/-- The glued Hamiltonian family on `ℝ × T.M × FloerTime`. -/
def gluedH (m₁ : FloerModelledDatum T p q k δ) (m₂ : FloerModelledDatum T q r k δ)
    (L : ℝ) (s : ℝ) : T.M → FloerTime → ℝ :=
  if 0 ≤ s then m₁.stage.path.H (s - L) else m₂.stage.path.H (s + L)

/-- The glued compatible almost complex structure family on `ℝ`. -/
def gluedJ (m₁ : FloerModelledDatum T p q k δ) (m₂ : FloerModelledDatum T q r k δ)
    (L : ℝ) (s : ℝ) : AlmostComplexStructure T.I T.M :=
  if 0 ≤ s then m₁.stage.path.J (s - L) else m₂.stage.path.J (s + L)

theorem gluedH_eq_left {m₁ : FloerModelledDatum T p q k δ}
    {m₂ : FloerModelledDatum T q r k δ} {L : ℝ}
    (hL₁ : (m₁.R : ℝ) + 1 ≤ L) (hL₂ : (m₂.R : ℝ) + 1 ≤ L) {s : ℝ} (hs : -1 < s) :
    gluedH m₁ m₂ L s = m₁.stage.path.H (s - L) := by
  unfold gluedH
  split_ifs with h0
  · rfl
  · have hs1 : s - L ≤ -(m₁.R : ℝ) := by linarith
    have hs2 : (m₂.R : ℝ) ≤ s + L := by linarith
    rw [(m₁.stage.left (s - L) hs1).1, (m₂.stage.right (s + L) hs2).1]

theorem gluedH_eq_right {m₁ : FloerModelledDatum T p q k δ}
    {m₂ : FloerModelledDatum T q r k δ} {L : ℝ}
    (hL₁ : (m₁.R : ℝ) + 1 ≤ L) (hL₂ : (m₂.R : ℝ) + 1 ≤ L) {s : ℝ} (hs : s < 1) :
    gluedH m₁ m₂ L s = m₂.stage.path.H (s + L) := by
  unfold gluedH
  split_ifs with h0
  · have hs1 : s - L ≤ -(m₁.R : ℝ) := by linarith
    have hs2 : (m₂.R : ℝ) ≤ s + L := by linarith
    rw [(m₁.stage.left (s - L) hs1).1, (m₂.stage.right (s + L) hs2).1]
  · rfl

theorem gluedJ_eq_left {m₁ : FloerModelledDatum T p q k δ}
    {m₂ : FloerModelledDatum T q r k δ} (hm : m₁.stage.path.matches m₂.stage.path) {L : ℝ}
    (hL₁ : (m₁.R : ℝ) + 1 ≤ L) (hL₂ : (m₂.R : ℝ) + 1 ≤ L) {s : ℝ} (hs : -1 < s) :
    gluedJ m₁ m₂ L s = m₁.stage.path.J (s - L) := by
  unfold gluedJ
  split_ifs with h0
  · rfl
  · have hs1 : s - L ≤ -(m₁.R : ℝ) := by linarith
    have hs2 : (m₂.R : ℝ) ≤ s + L := by linarith
    rw [(m₁.stage.left (s - L) hs1).2, (m₂.stage.right (s + L) hs2).2, hm]

theorem gluedJ_eq_right {m₁ : FloerModelledDatum T p q k δ}
    {m₂ : FloerModelledDatum T q r k δ} (hm : m₁.stage.path.matches m₂.stage.path) {L : ℝ}
    (hL₁ : (m₁.R : ℝ) + 1 ≤ L) (hL₂ : (m₂.R : ℝ) + 1 ≤ L) {s : ℝ} (hs : s < 1) :
    gluedJ m₁ m₂ L s = m₂.stage.path.J (s + L) := by
  unfold gluedJ
  split_ifs with h0
  · have hs1 : s - L ≤ -(m₁.R : ℝ) := by linarith
    have hs2 : (m₂.R : ℝ) ≤ s + L := by linarith
    rw [(m₁.stage.left (s - L) hs1).2, (m₂.stage.right (s + L) hs2).2, hm]
  · rfl

/-- The glued `FloerCylinderPath` for a matching pair `(m₁, m₂)` at neck length `L`. -/
def gluedPath (m₁ : FloerModelledDatum T p q k δ) (m₂ : FloerModelledDatum T q r k δ)
    (hm : m₁.stage.path.matches m₂.stage.path) (L : ℝ)
    (hL₁ : (m₁.R : ℝ) + 1 ≤ L) (hL₂ : (m₂.R : ℝ) + 1 ≤ L) :
    FloerCylinderPath T p r where
  H := gluedH m₁ m₂ L
  smoothH := by
    intro z
    by_cases hz : -1 < z.1.2
    · have hshift : ContMDiff ((𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℝ)).prod T.I)
          ((𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℝ)).prod T.I) ∞
          (fun w : (ℝ × ℝ) × T.M => ((w.1.1, w.1.2 - L), w.2)) :=
        ((contMDiff_fst.comp contMDiff_fst).prod_mk
          ((contMDiff_snd.comp contMDiff_fst).sub contMDiff_const)).prod_mk contMDiff_snd
      have hsm := (m₁.stage.path.smoothH.comp hshift).contMDiffAt (x := z)
      refine hsm.congr_of_eventuallyEq ?_
      have hopen : IsOpen {w : (ℝ × ℝ) × T.M | -1 < w.1.2} :=
        isOpen_lt continuous_const (continuous_snd.comp continuous_fst)
      filter_upwards [hopen.mem_nhds hz] with w hw
      change gluedH m₁ m₂ L w.1.2 w.2 (w.1.1 : FloerTime) =
        m₁.stage.path.H (w.1.2 - L) w.2 (w.1.1 : FloerTime)
      rw [gluedH_eq_left hL₁ hL₂ hw]
    · have hz' : z.1.2 < 1 := by linarith
      have hshift : ContMDiff ((𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℝ)).prod T.I)
          ((𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℝ)).prod T.I) ∞
          (fun w : (ℝ × ℝ) × T.M => ((w.1.1, w.1.2 + L), w.2)) :=
        ((contMDiff_fst.comp contMDiff_fst).prod_mk
          ((contMDiff_snd.comp contMDiff_fst).add contMDiff_const)).prod_mk contMDiff_snd
      have hsm := (m₂.stage.path.smoothH.comp hshift).contMDiffAt (x := z)
      refine hsm.congr_of_eventuallyEq ?_
      have hopen : IsOpen {w : (ℝ × ℝ) × T.M | w.1.2 < 1} :=
        isOpen_lt (continuous_snd.comp continuous_fst) continuous_const
      filter_upwards [hopen.mem_nhds hz'] with w hw
      change gluedH m₁ m₂ L w.1.2 w.2 (w.1.1 : FloerTime) =
        m₂.stage.path.H (w.1.2 + L) w.2 (w.1.1 : FloerTime)
      rw [gluedH_eq_right hL₁ hL₂ hw]
  J := gluedJ m₁ m₂ L
  smoothJ := by
    letI := T.σ.manifold
    intro z
    by_cases hz : -1 < z.1
    · have hshift : ContMDiff (𝓘(ℝ, ℝ).prod T.I.tangent) (𝓘(ℝ, ℝ).prod T.I.tangent) ∞
          (fun w : ℝ × TangentBundle T.I T.M => (w.1 - L, w.2)) :=
        (contMDiff_fst.sub contMDiff_const).prod_mk contMDiff_snd
      have hsm := (m₁.stage.path.smoothJ.comp hshift).contMDiffAt (x := z)
      refine hsm.congr_of_eventuallyEq ?_
      have hopen : IsOpen {w : ℝ × TangentBundle T.I T.M | -1 < w.1} :=
        isOpen_lt continuous_const continuous_fst
      filter_upwards [hopen.mem_nhds hz] with w hw
      change (⟨w.2.1, (gluedJ m₁ m₂ L w.1).endo w.2.1 w.2.2⟩ : TangentBundle T.I T.M) =
        ⟨w.2.1, (m₁.stage.path.J (w.1 - L)).endo w.2.1 w.2.2⟩
      rw [gluedJ_eq_left hm hL₁ hL₂ hw]
    · have hz' : z.1 < 1 := by linarith
      have hshift : ContMDiff (𝓘(ℝ, ℝ).prod T.I.tangent) (𝓘(ℝ, ℝ).prod T.I.tangent) ∞
          (fun w : ℝ × TangentBundle T.I T.M => (w.1 + L, w.2)) :=
        (contMDiff_fst.add contMDiff_const).prod_mk contMDiff_snd
      have hsm := (m₂.stage.path.smoothJ.comp hshift).contMDiffAt (x := z)
      refine hsm.congr_of_eventuallyEq ?_
      have hopen : IsOpen {w : ℝ × TangentBundle T.I T.M | w.1 < 1} :=
        isOpen_lt continuous_fst continuous_const
      filter_upwards [hopen.mem_nhds hz'] with w hw
      change (⟨w.2.1, (gluedJ m₁ m₂ L w.1).endo w.2.1 w.2.2⟩ : TangentBundle T.I T.M) =
        ⟨w.2.1, (m₂.stage.path.J (w.1 + L)).endo w.2.1 w.2.2⟩
      rw [gluedJ_eq_right hm hL₁ hL₂ hw]
  compatible := fun s => by
    unfold gluedJ
    split_ifs
    · exact m₁.stage.path.compatible (s - L)
    · exact m₂.stage.path.compatible (s + L)
  minus := m₂.stage.path.minus
  plus := m₁.stage.path.plus
  atMinus := by
    filter_upwards [eventually_le_atBot (-(L + (m₂.R : ℝ)))] with s hs
    have hs1 : s < 1 := by linarith
    have hs2 : s + L ≤ -(m₂.R : ℝ) := by linarith
    rw [gluedH_eq_right hL₁ hL₂ hs1, gluedJ_eq_right hm hL₁ hL₂ hs1]
    exact m₂.stage.left (s + L) hs2
  atPlus := by
    filter_upwards [eventually_ge_atTop (L + (m₁.R : ℝ))] with s hs
    have hs1 : -1 < s := by linarith
    have hs2 : (m₁.R : ℝ) ≤ s - L := by linarith
    rw [gluedH_eq_left hL₁ hL₂ hs1, gluedJ_eq_left hm hL₁ hL₂ hs1]
    exact m₁.stage.right (s - L) hs2

theorem gluedPath_admissible (m₁ : FloerModelledDatum T p q k δ)
    (m₂ : FloerModelledDatum T q r k δ) (hm : m₁.stage.path.matches m₂.stage.path)
    (L : ℝ) (hL₁ : (m₁.R : ℝ) + 1 ≤ L) (hL₂ : (m₂.R : ℝ) + 1 ≤ L) :
    (gluedPath m₁ m₂ hm L hL₁ hL₂).admissible k δ :=
  ⟨m₁.stage.small.1, m₁.stage.small.2.1, m₁.stage.small.2.2.1,
    m₂.stage.small.2.2.2.1, m₁.stage.small.2.2.2.2⟩

theorem gluedPath_nonneg (m₁ : FloerModelledDatum T p q k δ)
    (m₂ : FloerModelledDatum T q r k δ) (hm : m₁.stage.path.matches m₂.stage.path)
    (L : ℝ) (hL₁ : (m₁.R : ℝ) + 1 ≤ L) (hL₂ : (m₂.R : ℝ) + 1 ≤ L)
    (s : ℝ) (hs : 0 ≤ s) :
    (gluedPath m₁ m₂ hm L hL₁ hL₂).H s = m₁.stage.path.H (s - L) ∧
      (gluedPath m₁ m₂ hm L hL₁ hL₂).J s = m₁.stage.path.J (s - L) :=
  ⟨gluedH_eq_left hL₁ hL₂ (by linarith), gluedJ_eq_left hm hL₁ hL₂ (by linarith)⟩

theorem gluedPath_nonpos (m₁ : FloerModelledDatum T p q k δ)
    (m₂ : FloerModelledDatum T q r k δ) (hm : m₁.stage.path.matches m₂.stage.path)
    (L : ℝ) (hL₁ : (m₁.R : ℝ) + 1 ≤ L) (hL₂ : (m₂.R : ℝ) + 1 ≤ L)
    (s : ℝ) (hs : s ≤ 0) :
    (gluedPath m₁ m₂ hm L hL₁ hL₂).H s = m₂.stage.path.H (s + L) ∧
      (gluedPath m₁ m₂ hm L hL₁ hL₂).J s = m₂.stage.path.J (s + L) :=
  ⟨gluedH_eq_right hL₁ hL₂ (by linarith), gluedJ_eq_right hm hL₁ hL₂ (by linarith)⟩

theorem gluedPath_left (m₁ : FloerModelledDatum T p q k δ)
    (m₂ : FloerModelledDatum T q r k δ) (hm : m₁.stage.path.matches m₂.stage.path)
    (L : ℝ) (hL₁ : (m₁.R : ℝ) + 1 ≤ L) (hL₂ : (m₂.R : ℝ) + 1 ≤ L)
    (R : ℕ) (hR : L + (m₂.R : ℝ) ≤ (R : ℝ)) (s : ℝ) (hs : s ≤ -(R : ℝ)) :
    (gluedPath m₁ m₂ hm L hL₁ hL₂).H s = r.H ∧
      (gluedPath m₁ m₂ hm L hL₁ hL₂).J s = (gluedPath m₁ m₂ hm L hL₁ hL₂).minus := by
  have hs1 : s < 1 := by linarith
  have hs2 : s + L ≤ -(m₂.R : ℝ) := by linarith
  rw [show (gluedPath m₁ m₂ hm L hL₁ hL₂).H s = m₂.stage.path.H (s + L) from
      gluedH_eq_right hL₁ hL₂ hs1,
    show (gluedPath m₁ m₂ hm L hL₁ hL₂).J s = m₂.stage.path.J (s + L) from
      gluedJ_eq_right hm hL₁ hL₂ hs1]
  exact m₂.stage.left (s + L) hs2

theorem gluedPath_right (m₁ : FloerModelledDatum T p q k δ)
    (m₂ : FloerModelledDatum T q r k δ) (hm : m₁.stage.path.matches m₂.stage.path)
    (L : ℝ) (hL₁ : (m₁.R : ℝ) + 1 ≤ L) (hL₂ : (m₂.R : ℝ) + 1 ≤ L)
    (R : ℕ) (hR : L + (m₁.R : ℝ) ≤ (R : ℝ)) (s : ℝ) (hs : (R : ℝ) ≤ s) :
    (gluedPath m₁ m₂ hm L hL₁ hL₂).H s = p.H ∧
      (gluedPath m₁ m₂ hm L hL₁ hL₂).J s = (gluedPath m₁ m₂ hm L hL₁ hL₂).plus := by
  have hs1 : -1 < s := by linarith
  have hs2 : (m₁.R : ℝ) ≤ s - L := by linarith
  rw [show (gluedPath m₁ m₂ hm L hL₁ hL₂).H s = m₁.stage.path.H (s - L) from
      gluedH_eq_left hL₁ hL₂ hs1,
    show (gluedPath m₁ m₂ hm L hL₁ hL₂).J s = m₁.stage.path.J (s - L) from
      gluedJ_eq_left hm hL₁ hL₂ hs1]
  exact m₁.stage.right (s - L) hs2

end PathGluing

end ImplicitAtlas.Impl.Full.XP.Completion.FredholmAnalysis.HoferGluing.Preglue

end
