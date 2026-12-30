import ImplicitAtlas.Impl.Full.XP.Completion.FredholmAnalysis.HoferGluing.Naturality.MapDeform.Tails

/-!
# Tail continuity under a fixed translation

Use the weighted shift estimate before taking an open ball in the
target tail. Restricted congruence follows the word argument from
ChoiceIndep.Neck.StageContinuity.
-/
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
private theorem floerTailBound_congr {n k : ℕ} {δ N : ℝ} {f g : PlaneCoord → Fin n → ℝ}
    {B : ℝ≥0∞} (hfg : ∀ y ∈ endStrip N, f y = g y) (hf : FloerTailBound k δ N f B) :
    FloerTailBound k δ N g B := by
  obtain ⟨G, hG, hlt⟩ := hf
  have hO : IsOpen (endStrip N) :=
    isOpen_lt continuous_const (EuclideanSpace.proj (1 : Fin 2) : PlaneCoord →L[ℝ] ℝ).continuous
  have hae : ∀ i, (fun y => f y i) =ᵐ[volume.restrict (endStrip N)] (fun y => g y i) := fun i => by
    filter_upwards [ae_restrict_mem hO.measurableSet] with y hy
    exact congrFun (hfg y hy) i
  have hword_congr : ∀ (w : List PlaneCoord) {u₁ u₂ v : PlaneCoord → ℝ},
      u₁ =ᵐ[volume.restrict (endStrip N)] u₂ →
      chartWeakDerivWord (endStrip N) w u₁ v → chartWeakDerivWord (endStrip N) w u₂ v := by
    intro w
    induction w with
    | nil => intro u₁ u₂ v heq h; exact heq.symm.trans h
    | cons d w ih =>
      intro u₁ u₂ v heq ⟨m, hw, hd⟩
      exact ⟨m, ih heq hw, hd⟩
  exact ⟨G, fun i ab hab => ⟨hword_congr _ (hae i) (hG i ab hab).1, (hG i ab hab).2⟩, hlt⟩


variable {T : FloerTarget} {p q : FloerEnd T} {k R : ℕ} {δ N L : ℝ}
  {γ : unitInterval → FloerStage T p q k δ R}

theorem translate_open
    (hγ : @Continuous unitInterval _ inferInstance (FloerStage.standard T p q k δ R) γ)
    (b : Bool) (B : FloerTube (floerOrbitAt p q b)) (hN : 0 ≤ N-L)
    (hi : ∀ t, (γ t).map.inTube b B (N-L))
    (v : unitInterval → PlaneCoord → Fin B.n → ℝ)
    (hv : ∀ t, ∀ y ∈ endStrip N, v t y = (γ t).map.logAt b B (y + !₂[0,-L]))
    (a : PlaneCoord → Fin B.n → ℝ) (ε : ℝ) (hε : 0 < ε) :
    IsOpen {t : unitInterval | FloerTailBound k δ N (fun y => v t y - a y)
      (ENNReal.ofReal (ε^2))} := by
  rw [isOpen_iff_mem_nhds]
  intro s hs
  obtain ⟨η,hη,hadd⟩ := floerTailBound_add_small hε hs
  have hsf := on_end_of_in_tube (γ s) b B hN (hi s)
  let σ := η / (2 * Real.exp (δ*L))
  have hσ : 0 < σ := by unfold σ; positivity
  filter_upwards [tail_diff hγ s b B _ hN hsf σ hσ] with t ht
  obtain ⟨hf,hf'⟩ := finite_tail_of_bound hσ ht.2
  obtain ⟨hg,hg'⟩ := floerTailNorm_shift_le (s₀ := L) (M := N) (by linarith : N-L+L ≤ N) hf
  have hlt : Real.exp (δ*L) * σ < η := by
    have he : Real.exp (δ*L) * σ = η / 2 := by
      unfold σ
      field_simp
      ring
    rw [he]
    exact half_lt_self hη
  have hdiff := bound_of_tail_lt hg (hg'.trans_lt
    ((mul_le_mul_of_nonneg_left hf' (Real.exp_pos _).le).trans_lt hlt))
  refine floerTailBound_congr ?_ (hadd _ hdiff)
  intro y hy
  rw [hv t y hy,hv s y hy]
  abel

end ImplicitAtlas.Impl.Full.XP.Completion.FredholmAnalysis.HoferGluing.Naturality.MapDeform
end
