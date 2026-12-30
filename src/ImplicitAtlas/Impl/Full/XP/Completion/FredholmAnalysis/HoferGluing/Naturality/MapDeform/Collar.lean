import ImplicitAtlas.Impl.Full.XP.Completion.FredholmAnalysis.HoferGluing.Naturality.MapDeform.Stage
import ImplicitAtlas.Impl.Full.XP.Completion.FredholmAnalysis.HoferGluing.Naturality.MapDeform.Track
noncomputable section
set_option maxHeartbeats 1200000
set_option synthInstance.maxHeartbeats 160000
namespace ImplicitAtlas.Impl.Full.XP.Completion.FredholmAnalysis.HoferGluing.Naturality.MapDeform

open Filter Topology Set MeasureTheory Metric
open ImplicitAtlas.Full.AN ImplicitAtlas.Full.EL
open ImplicitAtlas.Impl.Full.XP.Completion.FredholmAnalysis
open ImplicitAtlas.Impl.Full.XP.Completion.FredholmAnalysis.HoferGluing.Preglue
open ImplicitAtlas.Impl.Full.XP.Completion.FredholmAnalysis.HoferGluing.ChoiceIndep.Tube.Ctrl.Anal
open ImplicitAtlas.Impl.Full.XP.Completion.FredholmAnalysis.HoferLocal.Existence.Smooth
open ImplicitAtlas.Impl.Full.XP.Completion.FredholmAnalysis.FloerLinearization.Continuity.Trivialization
open ImplicitAtlas.Impl.Full.XP.TerminalAnalysis.RecoveredFredholm.FloerEndMap
open ImplicitAtlas.Impl.Full.XP.TerminalAnalysis.RecoveredFredholm.FloerEndMap.Topo
open ImplicitAtlas.Impl.Full.XP.TerminalAnalysis.RecoveredFredholm.FloerEndMap.Tube
open scoped Manifold ContDiff ENNReal
variable {T : FloerTarget} {p q r : FloerEnd T} {k R₁ R₂ : ℕ} {δ L : ℝ}
-- Stage comparison from Naturality.ModelChange, independent of the maps.
theorem stage_path_eq_of_isPregluing {A : FloerTube q} {L : ℝ}
    {m₁ m₁' : FloerModelledDatum T p q k δ}
    {m₂ m₂' : FloerModelledDatum T q r k δ}
    (hp₁ : m₁.stage.path = m₁'.stage.path)
    (hp₂ : m₂.stage.path = m₂'.stage.path)
    {d₀ : FloerGluingDiagram m₁ m₂} {d₁ : FloerGluingDiagram m₁' m₂'}
    (hd₀ : d₀.IsPregluing A L) (hd₁ : d₁.IsPregluing A L) :
    d₀.glued.stage.path = d₁.glued.stage.path := by
  have hH : d₀.glued.stage.path.H = d₁.glued.stage.path.H := by
    funext s
    rcases le_total 0 s with hs | hs
    · rw [(hd₀.2.2.2.1 s hs).1, (hd₁.2.2.2.1 s hs).1, hp₁]
    · rw [(hd₀.2.2.2.2.1 s hs).1, (hd₁.2.2.2.2.1 s hs).1, hp₂]
  have hJ : d₀.glued.stage.path.J = d₁.glued.stage.path.J := by
    funext s
    rcases le_total 0 s with hs | hs
    · rw [(hd₀.2.2.2.1 s hs).2, (hd₁.2.2.2.1 s hs).2, hp₁]
    · rw [(hd₀.2.2.2.2.1 s hs).2, (hd₁.2.2.2.2.1 s hs).2, hp₂]
  have hminus : d₀.glued.stage.path.minus = d₁.glued.stage.path.minus := by
    let R : ℕ := max d₀.glued.R d₁.glued.R
    have h1 : d₀.glued.stage.path.J (-(R : ℝ)) = d₀.glued.stage.path.minus :=
      (d₀.glued.stage.left (-(R : ℝ))
        (neg_le_neg (Nat.cast_le.mpr (le_max_left d₀.glued.R d₁.glued.R)))).2
    have h2 : d₁.glued.stage.path.J (-(R : ℝ)) = d₁.glued.stage.path.minus :=
      (d₁.glued.stage.left (-(R : ℝ))
        (neg_le_neg (Nat.cast_le.mpr (le_max_right d₀.glued.R d₁.glued.R)))).2
    rw [← h1, ← h2, hJ]
  have hplus : d₀.glued.stage.path.plus = d₁.glued.stage.path.plus := by
    let R : ℕ := max d₀.glued.R d₁.glued.R
    have h1 : d₀.glued.stage.path.J (R : ℝ) = d₀.glued.stage.path.plus :=
      (d₀.glued.stage.right (R : ℝ)
        (Nat.cast_le.mpr (le_max_left d₀.glued.R d₁.glued.R))).2
    have h2 : d₁.glued.stage.path.J (R : ℝ) = d₁.glued.stage.path.plus :=
      (d₁.glued.stage.right (R : ℝ)
        (Nat.cast_le.mpr (le_max_right d₀.glued.R d₁.glued.R))).2
    rw [← h1, ← h2, hJ]
  cases hp₀ : d₀.glued.stage.path
  cases hp₁' : d₁.glued.stage.path
  simp only [hp₀, hp₁'] at hH hJ hminus hplus
  subst hH hJ hminus hplus
  rfl

variable {m₁ : FloerModelledDatum T p q k δ} {m₂ : FloerModelledDatum T q r k δ}
  {d : FloerGluingDiagram m₁ m₂} {A : FloerTube q}
  {u u' : FloerCylinderMap T p q} {v v' : FloerCylinderMap T q r}
  {w w' : FloerCylinderMap T p r}

theorem PreMap.eq_of_isPregluing (h : PreMap A L u v w)
    (hu : m₁.stage.map = u) (hv : m₂.stage.map = v) (hd : d.IsPregluing A L) :
    d.glued.stage.map = w := by
  have he : d.glued.stage.map.u = w.u := by
    apply ContinuousMap.ext
    rintro ⟨t,s⟩
    by_cases hp : 1 ≤ s
    · rw [hd.2.2.2.2.2.1 t s hp,hu,h.pos t s hp]
    by_cases hn : s ≤ -1
    · rw [hd.2.2.2.2.2.2.1 t s hn,hv,h.neg t s hn]
    have hs : |s| ≤ 1 := abs_le.mpr ⟨(not_le.mp hn).le,(not_le.mp hp).le⟩
    rw [(hd.2.2.2.2.2.2.2 t s hs).2.2,hu,hv,h.seam t s (by linarith)]
  cases h₁ : d.glued.stage.map
  cases h₂ : w
  simp only [h₁,h₂] at he
  subst he
  rfl

theorem PreMap.pos_out (h : PreMap A L u v w) (y : PlaneCoord) (hy : 1 ≤ y 1) :
    w.outward true y = u.outward true (y + !₂[0,-L]) := by
  change w.u ((y 0 : FloerTime),y 1) = u.u (((y 0+0 : ℝ) : FloerTime),y 1 + -L)
  rw [add_zero,← sub_eq_add_neg,h.pos _ _ hy]

theorem PreMap.neg_out (h : PreMap A L u v w) (y : PlaneCoord) (hy : y 1 ≤ -1) :
    w.outward true y = v.outward true (y - !₂[0,-L]) := by
  change w.u ((y 0 : FloerTime),y 1) = v.u (((y 0-0 : ℝ) : FloerTime),y 1 - -L)
  rw [sub_zero,sub_neg_eq_add,h.neg _ _ hy]

theorem PreMap.center (h : PreMap A L u v w)
    {D₁ D₂ : ℝ} (hu : AtEnds u D₁) (hv : AtEnds v D₂)
    (h₁ : D₁+2 ≤ L) (h₂ : D₂+2 ≤ L) (hL : 2 ≤ L)
    (y : PlaneCoord) (hy : |y 1| ≤ 3/2) : w.outward true y = q.loop (y 0 : FloerTime) := by
  have hs := abs_le.mp hy
  have hp : y 1 - L < 0 := by linarith
  have hn : 0 ≤ y 1 + L := by linarith
  have hf := hu !₂[y 0,y 1 - L] (show D₁ ≤ |y 1-L| by rw [abs_of_neg hp]; linarith)
  have hg := hv !₂[y 0,y 1 + L] (show D₂ ≤ |y 1+L| by rw [abs_of_nonneg hn]; linarith)
  change u.u ((y 0 : FloerTime),y 1-L) = if 0 ≤ y 1-L then p.loop (y 0 : FloerTime)
    else q.loop (y 0 : FloerTime) at hf
  change v.u ((y 0 : FloerTime),y 1+L) = if 0 ≤ y 1+L then q.loop (y 0 : FloerTime)
    else r.loop (y 0 : FloerTime) at hg
  rw [if_neg (not_le.mpr hp)] at hf
  rw [if_pos hn] at hg
  change w.u ((y 0 : FloerTime),y 1) = _
  rw [h.seam _ _ hy,hf,hg,A.log_center,smul_zero,smul_zero,zero_add,A.center]

theorem PreMap.near {B : Band T} (h : PreMap A L u v w) (h' : PreMap A L u' v' w')
    (hu : Near B u u') (hv : Near B v v')
    (hc : ∀ y : PlaneCoord, |y 1| ≤ 3/2 → (w.outward true y,w'.outward true y) ∈ B.dom) :
    Near B w w' := by
  intro y
  by_cases hp : 1 ≤ y 1
  · rw [h.pos_out _ hp,h'.pos_out _ hp]
    exact hu _
  by_cases hn : y 1 ≤ -1
  · rw [h.neg_out _ hn,h'.neg_out _ hn]
    exact hv _
  exact hc _ (abs_le.mpr ⟨by linarith,by linarith⟩)

end ImplicitAtlas.Impl.Full.XP.Completion.FredholmAnalysis.HoferGluing.Naturality.MapDeform
end
