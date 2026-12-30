import ImplicitAtlas.Impl.Full.XP.Completion.FredholmAnalysis.HoferGluing.Naturality.MapDeform.Couple
import ImplicitAtlas.Impl.Full.XP.Completion.FredholmAnalysis.HoferGluing.Naturality.MapDeform.Comparison
import ImplicitAtlas.Impl.Full.XP.Completion.FredholmAnalysis.HoferGluing.Naturality.MapDeform.Reference
noncomputable section
set_option maxHeartbeats 1200000
set_option synthInstance.maxHeartbeats 160000
namespace ImplicitAtlas.Impl.Full.XP.Completion.FredholmAnalysis.HoferGluing.Naturality.MapDeform

open Filter Topology Set Metric
open ImplicitAtlas.Full.EL ImplicitAtlas.Full.EL.FamilyDet ImplicitAtlas.Full.AN
variable {T : FloerTarget} {p q r : FloerEnd T} {k R R₁ R₂ : ℕ} {δ L : ℝ}
  {B : Band T} {P : FloerRealTransport T} {A : FloerTube q}
variable {m₁ : FloerModelledDatum T p q k δ} {m₂ : FloerModelledDatum T q r k δ}
  {X : Branch m₁} {Y : Branch m₂}
  {F : FloerTubeDeformFamily m₁ m₂ A A L} {Z : Track F.d₁.glued}
  {z : unitInterval → FloerStage T q q k δ 0} {a : unitInterval}
  {n₁ : FloerModelledDatum T p q k δ} {n₂ : FloerModelledDatum T q r k δ}
  {e : FloerGluingDiagram n₁ n₂} {t : unitInterval}
  {c C U V ε ρ : ℝ} {h₁ : X.At ε t n₁} {h₂ : Y.At ε t n₂} {h₃ : Z.Point t e.glued}
  {I : AuxInnerProduct (X.C.n+Y.C.n)}
  {S : FloerStabilization F.d₁} {R' : FloerStabilization e}
  {h : S.Matches X.C Y.C I}
  {Q : F.transport.Y →L[ℝ] Aux (X.C.n + Y.C.n) × F.transport.W}

private theorem factor_up {a b x y : ℝ} (h₁ : a ≤ 3*b) (h₂ : b ≤ (x*y)^2) :
    a ≤ (2*x*y)^2 := by nlinarith [sq_nonneg (x*y)]

private theorem factor_down {a b x y : ℝ} (h₁ : a ≤ 3*b) (h₂ : (x*y)^2 ≤ a) :
    (x/2*y)^2 ≤ b := by nlinarith [sq_nonneg (x*y)]

local notation "D₀" => conjugated F.d₁.glued.op F.transport.entry F.transport.exit
local notation "g₀" => fixedPre (F := F) (X := X) (Y := Y) h
local notation "L₀" => fixedStab (F := F) (X := X) (Y := Y) h
local notation "E₀" => fixedJoin (F := F) (X := X) (Y := Y) h

theorem Reference.err (H : Reference X Y I F h Q c C U V ε)
    (ha : Allows c C U V (max ‖X.Q‖ ‖Y.Q‖) ε ρ)
    {D : F.transport.W →L[ℝ] F.transport.Y} (hd : ‖D-D₀‖ ≤ ρ) (x : X.K × Y.K) :
    2*C * (2*‖Q‖ * ‖augmented D L₀ (g₀ x)‖) ≤ c / 2 / 16 * ‖x‖ := by
  have hg : ‖g₀ x‖ ≤ U * ‖x‖ := H.ambient (x.1.1,x.2.1)
  have hρ := (norm_nonneg _).trans hd
  have hnn : 0 ≤ ρ * U + ε := add_nonneg (mul_nonneg hρ ha.hG) ha.hε.le
  refine ha.err (norm_nonneg _) hnn (norm_nonneg _) H.norm ?_ le_rfl
  rw [add_mul, mul_assoc]
  exact norm_from_parts ((aug_diff_le L₀ D₀ D (g₀ x)).trans
    (mul_le_mul hd hg (norm_nonneg _) hρ)) (H.defect x)

theorem Reference.endpoint (H : Reference X Y I F h Q c C U V ε)
    (ha : Allows c C U V (max ‖X.Q‖ ‖Y.Q‖) ε ρ)
    (J : Joined (d := F.d₁) B P A L X.toTrack Y.toTrack Z z a)
    (hg : Good B P F.d₁.glued.stage.path)
    (hn : Near B Z.center.map e.glued.stage.map)
    (j : Aligned (d := F.d₁) h₁.toPoint h₂.toPoint h₃)
    (h' : R'.Matches h₁.stab h₂.stab I) (hl : e.L2Sub = ⊤)
    {D : F.transport.W →L[ℝ] F.transport.Y} (hd : ‖D-D₀‖ ≤ ρ) :
    EndpointBounds hl I (n := X.C.n+Y.C.n) (congrArg₂ (· + ·) h'.1 h'.2.1)
      ((Z.enter h₃.mem).trans F.transport.entry) (brokenCoords h') g₀ (augmented D L₀) Q := by
  have hcl := ha.ratio (norm_nonneg _) hd (norm_nonneg _) H.norm
  refine ⟨c/2,2*C,half_pos ha.hc,mul_nonneg (by norm_num) ha.hC,
    (split_error H.split D).trans hcl,?_,?_,?_,H.err ha hd⟩
  · intro v
    have hh := Z.compare_l2 J.common hg J.near h₃.mem hn (h₃.path.trans (Z.path t))
      F.l2Full₁ hl I v.1 (F.transport.entry.symm v.2)
    exact factor_up hh.2 (H.upper v)
  · intro x
    have hh := Z.compare_l2 J.common hg J.near h₃.mem hn (h₃.path.trans (Z.path t))
      F.l2Full₁ hl I (g₀ x).1 (F.transport.entry.symm (g₀ x).2)
    refine factor_down hh.1 ?_
    change (c * ‖x‖)^2 ≤ gluedL2NormSq F.d₁ F.l2Full₁ I
      ((g₀ x).1,F.transport.entry.symm (F.transport.entry (F.d₁.preglue (x.1.1.2,x.2.1.2))))
    rw [F.transport.entry.symm_apply_apply]
    exact H.lower x
  · intro x
    have hb₁ := mul_le_mul_of_nonneg_left (le_max_left ‖X.Q‖ ‖Y.Q‖) ha.hε.le
    have hb₂ := mul_le_mul_of_nonneg_left (le_max_right ‖X.Q‖ ‖Y.Q‖) ha.hε.le
    exact ha.move (norm_nonneg _) (j.move_error h' F.transport.entry E₀
      (fixedJoin_apply (F := F) (X := X) (Y := Y) h)
      (mul_le_mul_of_nonneg_left hb₁ (by norm_num)) (mul_le_mul_of_nonneg_left hb₂ (by norm_num))
      ha.hε ha.hG H.ambient x)

end ImplicitAtlas.Impl.Full.XP.Completion.FredholmAnalysis.HoferGluing.Naturality.MapDeform
end
