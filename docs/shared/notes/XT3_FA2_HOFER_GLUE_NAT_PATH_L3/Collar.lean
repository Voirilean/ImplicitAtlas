import ImplicitAtlas.Impl.Full.XP.Completion.FredholmAnalysis.HoferGluing.Naturality.PathDeform.Family.L3.Cross
import ImplicitAtlas.Impl.Full.XP.Completion.FredholmAnalysis.HoferGluing.Naturality.PathDeform.Family.L3.Comm

noncomputable section
set_option maxHeartbeats 1500000
set_option synthInstance.maxHeartbeats 100000
namespace ImplicitAtlas.Impl.Full.XP.Completion.FredholmAnalysis.HoferGluing.Naturality.PathDeform.Family.L3
open ImplicitAtlas.Impl.Full.XP.Completion.FredholmAnalysis.HoferGluing.Associativity.TripleLinear
open Set Filter Topology MeasureTheory
open ImplicitAtlas.Full.EL ImplicitAtlas.Full.EL.FamilyDet ImplicitAtlas.Full.EL.FloerGluingAssoc
open ImplicitAtlas.Full.AN
open ImplicitAtlas.Impl.Full.XP.Completion.FredholmAnalysis
open ImplicitAtlas.Impl.Full.XP.Completion.FredholmAnalysis.FloerModels
open ImplicitAtlas.Impl.Full.XP.Completion.FredholmAnalysis.HoferLocal.Coherence
open ImplicitAtlas.Impl.Full.XP.TerminalAnalysis.RecoveredFredholm.FloerConnectionSection.Model
open scoped Manifold ContDiff

def orient (b : Bool) (s : ℝ) : ℝ := if b then s else -s

def collar (b : Bool) (c s : ℝ) := stepUp (-c-1) (orient b s)

theorem smooth_collar (b : Bool) (c : ℝ) : ContDiff ℝ ∞ (collar b c) := by
  exact (contDiff_stepUp _).comp (show ContDiff ℝ ∞ (orient b) by
    cases b
    · exact contDiff_id.neg
    · exact contDiff_id)

theorem collar_deriv (b : Bool) (L c s : ℝ) :
    deriv (collar b c) s = orient b (deriv (stepUp (L-c-1)) (orient b s + L)) := by
  have he : collar b c = fun t => stepUp (L-c-1) (orient b t + L) := by
    funext t
    simp only [collar,stepUp,show orient b t + L - (L-c-1) = orient b t - (-c-1) by ring]
  have ho : HasDerivAt (fun t => orient b t + L) (orient b 1) s := by
    cases b
    · exact (hasDerivAt_id' s).neg.add_const L
    · exact (hasDerivAt_id' s).add_const L
  have hd := (((contDiff_stepUp (L-c-1)).differentiable (by simp)
    (orient b s + L)).hasDerivAt.comp s ho).deriv
  rw [he]
  exact hd.trans (by cases b <;> simp [orient])

variable {T : FloerTarget} {p₁ q₁ p₂ q₂ : FloerEnd T} {k : ℕ} {δ : ℝ}
    {D : FloerModelledDatum T p₁ q₁ k δ} {C : FloerCompactStabilization D}
    {D' : FloerModelledDatum T p₂ q₂ k δ} {C' : FloerCompactStabilization D'}
    {R : ℕ} {A₁ : FloerTube p₁} {B₁ : FloerTube q₁}
    {A₂ : FloerTube p₂} {B₂ : FloerTube q₂}

/-- Quantitative off-diagonal map expressed in the original reference frames.
The sign is the ratio of the derivatives of the oriented cutoff and the smoothed
absolute value near the source end. -/
theorem crossD
    (P : AdaptedPiece D C R A₁ B₁)
    (P' : AdaptedPiece D' C' R A₂ B₂)
    (hs : IsSmoothEndConstantAt D R) (hs' : IsSmoothEndConstantAt D' R)
    (b : Bool)
    (horb : floerOrbitAt p₁ q₁ (!b) = floerOrbitAt p₂ q₂ b)
    (htube : HEq (P.c.tube (!b)) (P'.c.tube b))
    (hJ : ∀ u v : ℝ, (R : ℝ) < orient (!b) u →
      (R : ℝ) < orient b v → D'.stage.path.J v = D.stage.path.J u) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ c L : ℝ, 2 ≤ c → (R:ℝ) + c + 4 ≤ L →
      ∃ E : D.Y →L[ℝ] D'.Y, ‖E‖ ≤ M * Real.exp (-2*δ*c) ∧
      ∀ w η, D.tgt.rel w η →
        D'.tgt.rel (E w) (fun y =>
          deriv (stepUp (L-c-1)) (orient b (y 1)) •
            η (y - !₂[0,orient b (2 * L)])) := by
  obtain ⟨B,hB0,hB⟩ := exists_deriv_stepUp_bound (k-1)
  let K := (k : ℝ) * ((2 : ℝ) ^ (k-1) * B)
  let U := P.eY.toContinuousLinearMap
  let V := P'.eY.symm.toContinuousLinearMap
  refine ⟨‖V‖ * K * ‖U‖, by unfold K; positivity, fun c L hc hL => ?_⟩
  obtain ⟨A,hA,hrep⟩ := crossTail_bound P P' hs hs' b horb htube hJ L (L-c-1) (L-c)
    (by linarith) (by linarith) (by linarith)
    (deriv (stepUp (L-c-1))) ((contDiff_stepUp _).deriv (by simp))
    (by intro s h; exact deriv_stepUp_zero_outside (h.imp id (by intro; linarith)))
    B hB0 (hB _)
  refine ⟨V.comp (A.comp U),?_,fun w η hw => ?_⟩
  · refine (V.opNorm_comp_le _).trans ?_
    refine (mul_le_mul_of_nonneg_left ((A.opNorm_comp_le U).trans
      (mul_le_mul_of_nonneg_right hA (norm_nonneg _))) (norm_nonneg _)).trans ?_
    rw [show 2 * δ * (L-c-L) = -2 * δ * c by ring]
    unfold K
    exact le_of_eq (by ring)
  · have he := hrep _ _ (P.eY_comp _ _ hw)
    obtain ⟨ζ,hζ⟩ := D'.tgt.isRealization.exists_rep (P'.eY.symm (A (P.eY w)))
    have hf := P'.eY_comp _ _ hζ
    rw [P'.eY.apply_symm_apply] at hf
    exact targetModel_rel_of_ae _ hζ (targetModel_rel_ae_eq _ hf he)

end ImplicitAtlas.Impl.Full.XP.Completion.FredholmAnalysis.HoferGluing.Naturality.PathDeform.Family.L3
end
