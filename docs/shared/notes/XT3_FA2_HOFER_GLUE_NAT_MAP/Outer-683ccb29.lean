import ImplicitAtlas.Impl.Full.XP.Completion.FredholmAnalysis.HoferGluing.ChoiceIndep.Tube.Ctrl.Anal.EndpointL2
noncomputable section
set_option maxHeartbeats 1600000
set_option synthInstance.maxHeartbeats 200000
namespace ImplicitAtlas.Impl.Full.XP.Completion.FredholmAnalysis.HoferGluing.Naturality.MapDeform
open ImplicitAtlas.Impl.Full.XP.Completion.FredholmAnalysis.HoferGluing.ChoiceIndep.Tube.Ctrl.Anal
open MeasureTheory Set Filter Topology
open ImplicitAtlas.Full.EL ImplicitAtlas.Full.EL.FamilyDet ImplicitAtlas.Full.AN
open ImplicitAtlas.Impl.Full.XP.Completion.FredholmAnalysis
open ImplicitAtlas.Impl.Full.XP.Completion.FredholmAnalysis.FloerModels
open ImplicitAtlas.Impl.Full.XP.Completion.FredholmAnalysis.HoferGluing.Preglue
open ImplicitAtlas.Impl.Full.XP.Completion.FredholmAnalysis.HoferGluing.ChoiceIndep.Tube.Geom
open ImplicitAtlas.Impl.Full.XP.Completion.FredholmAnalysis.HoferGluing.ChoiceIndep.Neck
open ImplicitAtlas.Impl.Full.XP.TerminalAnalysis.RecoveredFredholm
open ImplicitAtlas.Impl.Full.XP.TerminalAnalysis.RecoveredFredholm.FloerEndMap
open scoped ENNReal ContDiff Manifold
variable {T : FloerTarget} {p q r : FloerEnd T} {k : ℕ} {δ : ℝ}
private theorem iteratedDeriv_add_const_eq' {f : ℝ → ℝ} (hf : ContDiff ℝ ∞ f) (c : ℝ) :
    ∀ (n : ℕ) (s : ℝ), iteratedDeriv n (fun x => f (x + c)) s = iteratedDeriv n f (s + c) := by
  intro n; induction n with
  | zero => intro s; simp only [iteratedDeriv_zero]
  | succ n ih =>
    intro s
    rw [iteratedDeriv_succ, show iteratedDeriv n (fun x => f (x + c)) = fun x => iteratedDeriv n f (x + c) from funext ih]
    have hd : HasDerivAt (fun x => iteratedDeriv n f (x + c)) (deriv (iteratedDeriv n f) (s + c)) s := by
      simpa only [mul_one] using
        ((contDiff_iteratedDeriv_axis hf n).differentiable (by norm_num) (s + c)).hasDerivAt.comp s
          ((hasDerivAt_id s).add_const c)
    rw [hd.deriv, iteratedDeriv_succ]

def outerP (s : ℝ) := floerStep s * (1 - neckCut17 s)
def outerN (s : ℝ) := (1 - floerStep s) * (1 - neckCut17 s)

theorem outerP_zero {s : ℝ} (h : s ≤ 1) : outerP s = 0 := by
  unfold outerP
  by_cases hh : s ≤ -1
  · rw [floerStep_zero_of_le_neg_one hh,zero_mul]
  rw [neckCut17_eq_one (abs_le.mpr ⟨by linarith,by linarith⟩),sub_self,mul_zero]

theorem outerN_zero {s : ℝ} (h : -1 ≤ s) : outerN s = 0 := by
  unfold outerN
  by_cases hh : 1 ≤ s
  · rw [floerStep_one_of_one_le hh,sub_self,zero_mul]
  rw [neckCut17_eq_one (abs_le.mpr ⟨by linarith,by linarith⟩),sub_self,mul_zero]

def MultBound (m : FloerModelledDatum T p q k δ) (c : ℝ → ℝ) (M : ℝ) : Prop :=
  ∀ l : ℝ, ∃ f : m.Y →L[ℝ] m.Y, ‖f‖ ≤ M ∧
    ∀ w (η : PlaneCoord → PlaneCoord →L[ℝ] T.E), m.tgt.rel w η →
      m.tgt.rel (f w) (fun y => c (y 1+l) • η y)

private theorem mult_bound (m : FloerModelledDatum T p q k δ)
    {c : ℝ → ℝ} (hc : ContDiff ℝ ∞ c) {a b : ℝ}
    (hp : ∀ s : ℝ, 2 ≤ s → c s = a) (hn : ∀ s : ℝ, s ≤ -2 → c s = b) :
    ∃ M > 0, MultBound m c M := by
  obtain ⟨M,hM,hd⟩ := exists_deriv_bound_of_const_outside hc (R := 2) (cPos := a) (cNeg := b) hp hn k
  refine ⟨max 1 (axisMultConst (k-1) M),zero_lt_one.trans_le (le_max_left _ _),fun l => ?_⟩
  have hc₁ : ContDiff ℝ ∞ (fun s => c (s+l)) := hc.comp (contDiff_id.add contDiff_const)
  obtain ⟨f,hf,h⟩ := exists_axis_mul_tgt m.tgt hM hc₁
    (R := 2 + |l|) (cPos := a) (cNeg := b)
    (fun s hs => hp _ (by linarith [neg_abs_le l]))
    (fun s hs => hn _ (by linarith [le_abs_self l]))
    (fun j hj s => by
      rw [iteratedDeriv_add_const_eq' hc l j s]
      exact hd j (hj.trans (Nat.sub_le _ _)) _)
  exact ⟨f,hf.trans (le_max_right _ _),h⟩

theorem outer_pos_bound (m : FloerModelledDatum T p q k δ) :
    ∃ M > 0, MultBound m outerP M := by
  apply mult_bound m (c := outerP) (floerStep_contDiff.mul (contDiff_const.sub neckCut17_contDiff)) (a := 1) (b := 0)
  · intro s hs
    unfold outerP
    rw [floerStep_one_of_one_le (by linarith),neckCut17_eq_zero (by linarith [le_abs_self s]),
      sub_zero,one_mul]
  · intro s hs
    exact outerP_zero (by linarith)

theorem outer_neg_bound (m : FloerModelledDatum T p q k δ) :
    ∃ M > 0, MultBound m outerN M := by
  apply mult_bound m (c := outerN) ((contDiff_const.sub floerStep_contDiff).mul
    (contDiff_const.sub neckCut17_contDiff)) (a := 0) (b := 1)
  · intro s hs
    exact outerN_zero (by linarith)
  · intro s hs
    unfold outerN
    rw [floerStep_zero_of_le_neg_one (by linarith),neckCut17_eq_zero (by linarith [neg_le_abs s]),
      sub_zero,one_mul]
end ImplicitAtlas.Impl.Full.XP.Completion.FredholmAnalysis.HoferGluing.Naturality.MapDeform
end
