import ImplicitAtlas.Specs.Full.EL.FloerGluingAssocSplit
import ImplicitAtlas.Impl.Full.XP.Completion.FredholmAnalysis.Rows.Evaluations.Basic
import ImplicitAtlas.Impl.Full.XP.TerminalAnalysis.RecoveredFredholm.FloerEndMap.Topology.Basic

/-!
# Three-piece smooth end-constant center path, stages, and endpoint agreement

Given `D : SmoothTripleData T p q r s k δ` and neck lengths `L₁, L₂, L'₂, L'₁` satisfying
`R₀ + 4 ≤ L₁`, `L₁ + R₀ + 4 ≤ L₂`, `R₀ + 4 ≤ L'₂`, `L'₂ + R₀ + 4 ≤ L'₁`, constructs:
1. a globally smooth center curve `tripleCenter : ℝ → ℝ × ℝ × ℝ` joining `tripleCentersL L₁ L₂`
   at `0` to `tripleCentersR L'₂ L'₁` at `1` while maintaining uniform neck gaps `≥ 2 R₀ + 8`
   and uniform bound `tripleCutRadius` for all `t : ℝ`;
2. the triple-glued smooth paths `triplePath`, smooth end-constant cylinder maps `tripleMap`,
   and Floer stages `tripleStage : ℝ → FloerStage T p s k δ R_big`;
3. endpoint identification with `gL.dL.glued.stage` at `t = 0` and `gR.dR.glued.stage` at `t = 1`.
-/

noncomputable section

set_option autoImplicit false
set_option maxHeartbeats 800000

namespace ImplicitAtlas.Impl.Full.XP.Completion.FredholmAnalysis.HoferGluing.Associativity.TripleGeom

open Filter Topology Set MeasureTheory Metric
open ImplicitAtlas.Full.AN ImplicitAtlas.Full.EL ImplicitAtlas.Full.EL.FloerGluingAssoc
open ImplicitAtlas.Impl.Full.XP.Completion.FredholmAnalysis
open ImplicitAtlas.Impl.Full.XP.TerminalAnalysis.RecoveredFredholm
open scoped Manifold ContDiff unitInterval ENNReal

section Centers

/-- Smoothly clamped interpolation from `tripleCentersL L₁ L₂` (at `t = 0`) to
`tripleCentersR L'₂ L'₁` (at `t = 1`), keeping `Real.smoothTransition t ∈ [0, 1]` for all `t : ℝ`. -/
def tripleCenter (L₁ L₂ L'₂ L'₁ : ℝ) (t : ℝ) : ℝ × ℝ × ℝ :=
  let θ := Real.smoothTransition t
  ((1 - θ) * (L₂ + L₁) + θ * L'₁,
   (1 - θ) * (L₂ - L₁) + θ * (-L'₁ + L'₂),
   (1 - θ) * (-L₂) + θ * (-L'₁ - L'₂))

theorem contDiff_tripleCenter_fst (L₁ L₂ L'₂ L'₁ : ℝ) :
    ContDiff ℝ ∞ (fun t => (tripleCenter L₁ L₂ L'₂ L'₁ t).1) :=
  ((contDiff_const.sub Real.smoothTransition.contDiff).mul contDiff_const).add
    (Real.smoothTransition.contDiff.mul contDiff_const)

theorem contDiff_tripleCenter_snd_fst (L₁ L₂ L'₂ L'₁ : ℝ) :
    ContDiff ℝ ∞ (fun t => (tripleCenter L₁ L₂ L'₂ L'₁ t).2.1) :=
  ((contDiff_const.sub Real.smoothTransition.contDiff).mul contDiff_const).add
    (Real.smoothTransition.contDiff.mul contDiff_const)

theorem contDiff_tripleCenter_snd_snd (L₁ L₂ L'₂ L'₁ : ℝ) :
    ContDiff ℝ ∞ (fun t => (tripleCenter L₁ L₂ L'₂ L'₁ t).2.2) :=
  ((contDiff_const.sub Real.smoothTransition.contDiff).mul contDiff_const).add
    (Real.smoothTransition.contDiff.mul contDiff_const)

theorem continuous_tripleCenter (L₁ L₂ L'₂ L'₁ : ℝ) :
    Continuous (tripleCenter L₁ L₂ L'₂ L'₁) :=
  (contDiff_tripleCenter_fst L₁ L₂ L'₂ L'₁).continuous.prod_mk
    ((contDiff_tripleCenter_snd_fst L₁ L₂ L'₂ L'₁).continuous.prod_mk
      (contDiff_tripleCenter_snd_snd L₁ L₂ L'₂ L'₁).continuous)

theorem tripleCenter_zero (L₁ L₂ L'₂ L'₁ : ℝ) :
    tripleCenter L₁ L₂ L'₂ L'₁ 0 = tripleCentersL L₁ L₂ := by
  simp only [tripleCenter, tripleCentersL, Real.smoothTransition.zero_of_nonpos le_rfl]
  ring_nf

theorem tripleCenter_one (L₁ L₂ L'₂ L'₁ : ℝ) :
    tripleCenter L₁ L₂ L'₂ L'₁ 1 = tripleCentersR L'₂ L'₁ := by
  simp only [tripleCenter, tripleCentersR, Real.smoothTransition.one_of_one_le le_rfl]
  ring_nf

theorem tripleCenter_gaps (L₁ L₂ L'₂ L'₁ : ℝ) (t : ℝ) :
    min (2 * L₁) (2 * L'₁ - L'₂) ≤
      (tripleCenter L₁ L₂ L'₂ L'₁ t).1 - (tripleCenter L₁ L₂ L'₂ L'₁ t).2.1 ∧
    min (2 * L₂ - L₁) (2 * L'₂) ≤
      (tripleCenter L₁ L₂ L'₂ L'₁ t).2.1 - (tripleCenter L₁ L₂ L'₂ L'₁ t).2.2 := by
  set θ := Real.smoothTransition t
  have hθ0 : 0 ≤ θ := Real.smoothTransition.nonneg t
  have hθ1 : 0 ≤ 1 - θ := sub_nonneg.2 (Real.smoothTransition.le_one t)
  constructor
  · have hdiff : (tripleCenter L₁ L₂ L'₂ L'₁ t).1 - (tripleCenter L₁ L₂ L'₂ L'₁ t).2.1 =
        (1 - θ) * (2 * L₁) + θ * (2 * L'₁ - L'₂) := by
      dsimp only [tripleCenter]; ring
    rw [hdiff]
    have h1 := mul_le_mul_of_nonneg_left (min_le_left (2 * L₁) (2 * L'₁ - L'₂)) hθ1
    have h2 := mul_le_mul_of_nonneg_left (min_le_right (2 * L₁) (2 * L'₁ - L'₂)) hθ0
    linarith
  · have hdiff : (tripleCenter L₁ L₂ L'₂ L'₁ t).2.1 - (tripleCenter L₁ L₂ L'₂ L'₁ t).2.2 =
        (1 - θ) * (2 * L₂ - L₁) + θ * (2 * L'₂) := by
      dsimp only [tripleCenter]; ring
    rw [hdiff]
    have h1 := mul_le_mul_of_nonneg_left (min_le_left (2 * L₂ - L₁) (2 * L'₂)) hθ1
    have h2 := mul_le_mul_of_nonneg_left (min_le_right (2 * L₂ - L₁) (2 * L'₂)) hθ0
    linarith

/-- Uniform natural-number cutoff radius dominating all three centers plus `R₀ + 4`. -/
def tripleCutRadius (R₀ : ℕ) (L₁ L₂ L'₂ L'₁ : ℝ) : ℕ :=
  Nat.ceil (max (max |L₂ + L₁| |L'₁|)
    (max (max |L₂ - L₁| |-L'₁ + L'₂|) (max |-L₂| |-L'₁ - L'₂|)) + (R₀ : ℝ) + 4) + 1

theorem tripleCenter_abs_le (R₀ : ℕ) (L₁ L₂ L'₂ L'₁ : ℝ) (t : ℝ) :
    let c := tripleCenter L₁ L₂ L'₂ L'₁ t
    |c.1| + (R₀ : ℝ) + 4 ≤ (tripleCutRadius R₀ L₁ L₂ L'₂ L'₁ : ℝ) - 1 ∧
    |c.2.1| + (R₀ : ℝ) + 4 ≤ (tripleCutRadius R₀ L₁ L₂ L'₂ L'₁ : ℝ) - 1 ∧
    |c.2.2| + (R₀ : ℝ) + 4 ≤ (tripleCutRadius R₀ L₁ L₂ L'₂ L'₁ : ℝ) - 1 := by
  set θ := Real.smoothTransition t
  have hθ0 : 0 ≤ θ := Real.smoothTransition.nonneg t
  have hθ1 : 0 ≤ 1 - θ := sub_nonneg.2 (Real.smoothTransition.le_one t)
  set M := max (max |L₂ + L₁| |L'₁|)
    (max (max |L₂ - L₁| |-L'₁ + L'₂|) (max |-L₂| |-L'₁ - L'₂|))
  have hceil : M + (R₀ : ℝ) + 4 ≤ (tripleCutRadius R₀ L₁ L₂ L'₂ L'₁ : ℝ) - 1 := by
    unfold tripleCutRadius
    push_cast
    linarith [Nat.le_ceil (M + (R₀ : ℝ) + 4)]
  have hcomb : ∀ a b : ℝ, |a| ≤ M → |b| ≤ M → |(1 - θ) * a + θ * b| ≤ M := fun a b ha hb => by
    calc |(1 - θ) * a + θ * b|
        ≤ |(1 - θ) * a| + |θ * b| := abs_add_le _ _
      _ = (1 - θ) * |a| + θ * |b| := by
            rw [abs_mul, abs_mul, abs_of_nonneg hθ1, abs_of_nonneg hθ0]
      _ ≤ (1 - θ) * M + θ * M := by nlinarith
      _ = M := by ring
  refine ⟨?_, ?_, ?_⟩
  · have h1 := hcomb (L₂ + L₁) L'₁
      ((le_max_left _ _).trans (le_max_left _ _)) ((le_max_right _ _).trans (le_max_left _ _))
    dsimp only [tripleCenter]; linarith
  · have h2 := hcomb (L₂ - L₁) (-L'₁ + L'₂)
      (((le_max_left _ _).trans (le_max_left _ _)).trans (le_max_right _ _))
      (((le_max_right _ _).trans (le_max_left _ _)).trans (le_max_right _ _))
    dsimp only [tripleCenter]; linarith
  · have h3 := hcomb (-L₂) (-L'₁ - L'₂)
      (((le_max_left _ _).trans (le_max_right _ _)).trans (le_max_right _ _))
      (((le_max_right _ _).trans (le_max_right _ _)).trans (le_max_right _ _))
    dsimp only [tripleCenter]; linarith

/-- Hypothesis bundle for a center triple `c` with gap `≥ 2 R₀ + 8` and bound `R`. -/
structure ValidTripleCenter (R₀ R : ℕ) (c : ℝ × ℝ × ℝ) : Prop where
  gap₁₂ : 2 * (R₀ : ℝ) + 8 ≤ c.1 - c.2.1
  gap₂₃ : 2 * (R₀ : ℝ) + 8 ≤ c.2.1 - c.2.2
  bound₁ : |c.1| + (R₀ : ℝ) + 4 ≤ (R : ℝ) - 1
  bound₂ : |c.2.1| + (R₀ : ℝ) + 4 ≤ (R : ℝ) - 1
  bound₃ : |c.2.2| + (R₀ : ℝ) + 4 ≤ (R : ℝ) - 1

theorem validTripleCenter_path {R₀ : ℕ} {L₁ L₂ L'₂ L'₁ : ℝ}
    (hL₁ : (R₀ : ℝ) + 4 ≤ L₁) (hL₂ : L₁ + (R₀ : ℝ) + 4 ≤ L₂)
    (hL'₂ : (R₀ : ℝ) + 4 ≤ L'₂) (hL'₁ : L'₂ + (R₀ : ℝ) + 4 ≤ L'₁) (t : ℝ) :
    ValidTripleCenter R₀ (tripleCutRadius R₀ L₁ L₂ L'₂ L'₁) (tripleCenter L₁ L₂ L'₂ L'₁ t) := by
  have hgaps := tripleCenter_gaps L₁ L₂ L'₂ L'₁ t
  have habs := tripleCenter_abs_le R₀ L₁ L₂ L'₂ L'₁ t
  have hg₁₂ : 2 * (R₀ : ℝ) + 8 ≤ min (2 * L₁) (2 * L'₁ - L'₂) := le_min (by linarith) (by linarith)
  have hg₂₃ : 2 * (R₀ : ℝ) + 8 ≤ min (2 * L₂ - L₁) (2 * L'₂) := le_min (by linarith) (by linarith)
  exact ⟨hg₁₂.trans hgaps.1, hg₂₃.trans hgaps.2, habs.1, habs.2.1, habs.2.2⟩

end Centers

section TripleStageDef

variable {T : FloerTarget} {p q r s : FloerEnd T} {k : ℕ} {δ : ℝ}

/-- Pointwise Hamiltonian of the three-piece glued path at centers `c`. -/
def tripleH (D : SmoothTripleData T p q r s k δ) (c : ℝ × ℝ × ℝ) (x : ℝ) :
    T.M → FloerTime → ℝ :=
  if (c.1 + c.2.1) / 2 ≤ x then D.m₁.stage.path.H (x - c.1)
  else if (c.2.1 + c.2.2) / 2 ≤ x then D.m₂.stage.path.H (x - c.2.1)
  else D.m₃.stage.path.H (x - c.2.2)

/-- Pointwise almost complex structure of the three-piece glued path at centers `c`. -/
def tripleJ (D : SmoothTripleData T p q r s k δ) (c : ℝ × ℝ × ℝ) (x : ℝ) :
    AlmostComplexStructure T.I T.M :=
  if (c.1 + c.2.1) / 2 ≤ x then D.m₁.stage.path.J (x - c.1)
  else if (c.2.1 + c.2.2) / 2 ≤ x then D.m₂.stage.path.J (x - c.2.1)
  else D.m₃.stage.path.J (x - c.2.2)

/-- Pointwise cylinder map of the three-piece glued datum at centers `c`. -/
def tripleU (D : SmoothTripleData T p q r s k δ) (c : ℝ × ℝ × ℝ) (z : FloerTime × ℝ) : T.M :=
  if (c.1 + c.2.1) / 2 ≤ z.2 then D.m₁.stage.map.u (z.1, z.2 - c.1)
  else if (c.2.1 + c.2.2) / 2 ≤ z.2 then D.m₂.stage.map.u (z.1, z.2 - c.2.1)
  else D.m₃.stage.map.u (z.1, z.2 - c.2.2)

private theorem m₁_end_left (D : SmoothTripleData T p q r s k δ) {x : ℝ} (hx : x ≤ -(D.R₀ : ℝ)) :
    D.m₁.stage.path.H x = q.H ∧ D.m₁.stage.path.J x = D.m₁.stage.path.minus :=
  D.m₁.stage.left x (hx.trans (neg_le_neg (Nat.cast_le.mpr D.hR₁)))

private theorem m₁_end_right (D : SmoothTripleData T p q r s k δ) {x : ℝ} (hx : (D.R₀ : ℝ) ≤ x) :
    D.m₁.stage.path.H x = p.H ∧ D.m₁.stage.path.J x = D.m₁.stage.path.plus :=
  D.m₁.stage.right x ((Nat.cast_le.mpr D.hR₁).trans hx)

private theorem m₂_end_left (D : SmoothTripleData T p q r s k δ) {x : ℝ} (hx : x ≤ -(D.R₀ : ℝ)) :
    D.m₂.stage.path.H x = r.H ∧ D.m₂.stage.path.J x = D.m₂.stage.path.minus :=
  D.m₂.stage.left x (hx.trans (neg_le_neg (Nat.cast_le.mpr D.hR₂)))

private theorem m₂_end_right (D : SmoothTripleData T p q r s k δ) {x : ℝ} (hx : (D.R₀ : ℝ) ≤ x) :
    D.m₂.stage.path.H x = q.H ∧ D.m₂.stage.path.J x = D.m₂.stage.path.plus :=
  D.m₂.stage.right x ((Nat.cast_le.mpr D.hR₂).trans hx)

private theorem m₃_end_left (D : SmoothTripleData T p q r s k δ) {x : ℝ} (hx : x ≤ -(D.R₀ : ℝ)) :
    D.m₃.stage.path.H x = s.H ∧ D.m₃.stage.path.J x = D.m₃.stage.path.minus :=
  D.m₃.stage.left x (hx.trans (neg_le_neg (Nat.cast_le.mpr D.hR₃)))

private theorem m₃_end_right (D : SmoothTripleData T p q r s k δ) {x : ℝ} (hx : (D.R₀ : ℝ) ≤ x) :
    D.m₃.stage.path.H x = r.H ∧ D.m₃.stage.path.J x = D.m₃.stage.path.plus :=
  D.m₃.stage.right x ((Nat.cast_le.mpr D.hR₃).trans hx)

private theorem smooth_end_pos {p' q' : FloerEnd T} {m : FloerModelledDatum T p' q' k δ} {R₀ : ℕ}
    (hS : IsSmoothEndConstantAt m R₀) (t : FloerTime) {x : ℝ} (hx : (R₀ : ℝ) ≤ x) :
    m.stage.map.u (t, x) = p'.loop t := by
  induction t using QuotientAddGroup.induction_on with
  | H r0 =>
    let y : PlaneCoord := !₂[r0, x]
    have hy0 : y 0 = r0 := rfl
    have hy1 : y 1 = x := rfl
    have h0 : 0 ≤ x := le_trans (Nat.cast_nonneg R₀) hx
    have h := hS.2 y (by rw [hy1, abs_of_nonneg h0]; exact hx)
    simp only [FloerCylinderMap.outward, hy0, hy1, ↓reduceIte, if_pos h0] at h
    exact h

private theorem smooth_end_neg {p' q' : FloerEnd T} {m : FloerModelledDatum T p' q' k δ} {R₀ : ℕ}
    (hS : IsSmoothEndConstantAt m R₀) (t : FloerTime) {x : ℝ} (hx : x ≤ -(R₀ : ℝ)) (hxlt : x < 0) :
    m.stage.map.u (t, x) = q'.loop t := by
  induction t using QuotientAddGroup.induction_on with
  | H r0 =>
    let y : PlaneCoord := !₂[r0, x]
    have hy0 : y 0 = r0 := rfl
    have hy1 : y 1 = x := rfl
    have h := hS.2 y (by rw [hy1, abs_of_neg hxlt]; linarith)
    simp only [FloerCylinderMap.outward, hy0, hy1, ↓reduceIte, if_neg (not_le.2 hxlt)] at h
    exact h

theorem tripleH_eq_one {R : ℕ} (D : SmoothTripleData T p q r s k δ) {c : ℝ × ℝ × ℝ}
    (hc : ValidTripleCenter D.R₀ R c) {x : ℝ} (hx : (c.1 + c.2.1) / 2 - 2 < x) :
    tripleH D c x = D.m₁.stage.path.H (x - c.1) := by
  unfold tripleH
  split_ifs with h1 h2
  · rfl
  · have h1' : x - c.1 ≤ -(D.R₀ : ℝ) := by linarith [hc.gap₁₂]
    have h2' : (D.R₀ : ℝ) ≤ x - c.2.1 := by linarith [hc.gap₁₂]
    rw [(m₁_end_left D h1').1, (m₂_end_right D h2').1]
  · exfalso; linarith [hc.gap₁₂, hc.gap₂₃]

theorem tripleH_eq_two {R : ℕ} (D : SmoothTripleData T p q r s k δ) {c : ℝ × ℝ × ℝ}
    (hc : ValidTripleCenter D.R₀ R c) {x : ℝ}
    (hx1 : (c.2.1 + c.2.2) / 2 - 2 < x) (hx2 : x < (c.1 + c.2.1) / 2 + 2) :
    tripleH D c x = D.m₂.stage.path.H (x - c.2.1) := by
  unfold tripleH
  split_ifs with h1 h2
  · have h1' : x - c.1 ≤ -(D.R₀ : ℝ) := by linarith [hc.gap₁₂]
    have h2' : (D.R₀ : ℝ) ≤ x - c.2.1 := by linarith [hc.gap₁₂]
    rw [(m₁_end_left D h1').1, (m₂_end_right D h2').1]
  · rfl
  · have h2' : x - c.2.1 ≤ -(D.R₀ : ℝ) := by linarith [hc.gap₂₃]
    have h3' : (D.R₀ : ℝ) ≤ x - c.2.2 := by linarith [hc.gap₂₃]
    rw [(m₂_end_left D h2').1, (m₃_end_right D h3').1]

theorem tripleH_eq_three {R : ℕ} (D : SmoothTripleData T p q r s k δ) {c : ℝ × ℝ × ℝ}
    (hc : ValidTripleCenter D.R₀ R c) {x : ℝ} (hx : x < (c.2.1 + c.2.2) / 2 + 2) :
    tripleH D c x = D.m₃.stage.path.H (x - c.2.2) := by
  unfold tripleH
  split_ifs with h1 h2
  · exfalso; linarith [hc.gap₁₂, hc.gap₂₃]
  · have h2' : x - c.2.1 ≤ -(D.R₀ : ℝ) := by linarith [hc.gap₂₃]
    have h3' : (D.R₀ : ℝ) ≤ x - c.2.2 := by linarith [hc.gap₂₃]
    rw [(m₂_end_left D h2').1, (m₃_end_right D h3').1]
  · rfl

theorem tripleJ_eq_one {R : ℕ} (D : SmoothTripleData T p q r s k δ) {c : ℝ × ℝ × ℝ}
    (hc : ValidTripleCenter D.R₀ R c) {x : ℝ} (hx : (c.1 + c.2.1) / 2 - 2 < x) :
    tripleJ D c x = D.m₁.stage.path.J (x - c.1) := by
  unfold tripleJ
  split_ifs with h1 h2
  · rfl
  · have h1' : x - c.1 ≤ -(D.R₀ : ℝ) := by linarith [hc.gap₁₂]
    have h2' : (D.R₀ : ℝ) ≤ x - c.2.1 := by linarith [hc.gap₁₂]
    rw [(m₁_end_left D h1').2, (m₂_end_right D h2').2, D.h₁₂]
  · exfalso; linarith [hc.gap₁₂, hc.gap₂₃]

theorem tripleJ_eq_two {R : ℕ} (D : SmoothTripleData T p q r s k δ) {c : ℝ × ℝ × ℝ}
    (hc : ValidTripleCenter D.R₀ R c) {x : ℝ}
    (hx1 : (c.2.1 + c.2.2) / 2 - 2 < x) (hx2 : x < (c.1 + c.2.1) / 2 + 2) :
    tripleJ D c x = D.m₂.stage.path.J (x - c.2.1) := by
  unfold tripleJ
  split_ifs with h1 h2
  · have h1' : x - c.1 ≤ -(D.R₀ : ℝ) := by linarith [hc.gap₁₂]
    have h2' : (D.R₀ : ℝ) ≤ x - c.2.1 := by linarith [hc.gap₁₂]
    rw [(m₁_end_left D h1').2, (m₂_end_right D h2').2, D.h₁₂]
  · rfl
  · have h2' : x - c.2.1 ≤ -(D.R₀ : ℝ) := by linarith [hc.gap₂₃]
    have h3' : (D.R₀ : ℝ) ≤ x - c.2.2 := by linarith [hc.gap₂₃]
    rw [(m₂_end_left D h2').2, (m₃_end_right D h3').2, D.h₂₃]

theorem tripleJ_eq_three {R : ℕ} (D : SmoothTripleData T p q r s k δ) {c : ℝ × ℝ × ℝ}
    (hc : ValidTripleCenter D.R₀ R c) {x : ℝ} (hx : x < (c.2.1 + c.2.2) / 2 + 2) :
    tripleJ D c x = D.m₃.stage.path.J (x - c.2.2) := by
  unfold tripleJ
  split_ifs with h1 h2
  · exfalso; linarith [hc.gap₁₂, hc.gap₂₃]
  · have h2' : x - c.2.1 ≤ -(D.R₀ : ℝ) := by linarith [hc.gap₂₃]
    have h3' : (D.R₀ : ℝ) ≤ x - c.2.2 := by linarith [hc.gap₂₃]
    rw [(m₂_end_left D h2').2, (m₃_end_right D h3').2, D.h₂₃]
  · rfl

theorem tripleU_eq_one {R : ℕ} (D : SmoothTripleData T p q r s k δ) {c : ℝ × ℝ × ℝ}
    (hc : ValidTripleCenter D.R₀ R c) (t : FloerTime) {x : ℝ} (hx : (c.1 + c.2.1) / 2 - 2 < x) :
    tripleU D c (t, x) = D.m₁.stage.map.u (t, x - c.1) := by
  unfold tripleU
  dsimp only
  split_ifs with h1 h2
  · rfl
  · have h1' : x - c.1 ≤ -(D.R₀ : ℝ) := by linarith [hc.gap₁₂]
    have h1lt : x - c.1 < 0 := by linarith [hc.gap₁₂, Nat.cast_nonneg (α := ℝ) D.R₀]
    have h2' : (D.R₀ : ℝ) ≤ x - c.2.1 := by linarith [hc.gap₁₂]
    rw [smooth_end_neg D.hSmooth₁ t h1' h1lt, smooth_end_pos D.hSmooth₂ t h2']
  · exfalso; linarith [hc.gap₁₂, hc.gap₂₃]

theorem tripleU_eq_two {R : ℕ} (D : SmoothTripleData T p q r s k δ) {c : ℝ × ℝ × ℝ}
    (hc : ValidTripleCenter D.R₀ R c) (t : FloerTime) {x : ℝ}
    (hx1 : (c.2.1 + c.2.2) / 2 - 2 < x) (hx2 : x < (c.1 + c.2.1) / 2 + 2) :
    tripleU D c (t, x) = D.m₂.stage.map.u (t, x - c.2.1) := by
  unfold tripleU
  dsimp only
  split_ifs with h1 h2
  · have h1' : x - c.1 ≤ -(D.R₀ : ℝ) := by linarith [hc.gap₁₂]
    have h1lt : x - c.1 < 0 := by linarith [hc.gap₁₂, Nat.cast_nonneg (α := ℝ) D.R₀]
    have h2' : (D.R₀ : ℝ) ≤ x - c.2.1 := by linarith [hc.gap₁₂]
    rw [smooth_end_neg D.hSmooth₁ t h1' h1lt, smooth_end_pos D.hSmooth₂ t h2']
  · rfl
  · have h2' : x - c.2.1 ≤ -(D.R₀ : ℝ) := by linarith [hc.gap₂₃]
    have h2lt : x - c.2.1 < 0 := by linarith [hc.gap₂₃, Nat.cast_nonneg (α := ℝ) D.R₀]
    have h3' : (D.R₀ : ℝ) ≤ x - c.2.2 := by linarith [hc.gap₂₃]
    rw [smooth_end_neg D.hSmooth₂ t h2' h2lt, smooth_end_pos D.hSmooth₃ t h3']

theorem tripleU_eq_three {R : ℕ} (D : SmoothTripleData T p q r s k δ) {c : ℝ × ℝ × ℝ}
    (hc : ValidTripleCenter D.R₀ R c) (t : FloerTime) {x : ℝ} (hx : x < (c.2.1 + c.2.2) / 2 + 2) :
    tripleU D c (t, x) = D.m₃.stage.map.u (t, x - c.2.2) := by
  unfold tripleU
  dsimp only
  split_ifs with h1 h2
  · exfalso; linarith [hc.gap₁₂, hc.gap₂₃]
  · have h2' : x - c.2.1 ≤ -(D.R₀ : ℝ) := by linarith [hc.gap₂₃]
    have h2lt : x - c.2.1 < 0 := by linarith [hc.gap₂₃, Nat.cast_nonneg (α := ℝ) D.R₀]
    have h3' : (D.R₀ : ℝ) ≤ x - c.2.2 := by linarith [hc.gap₂₃]
    rw [smooth_end_neg D.hSmooth₂ t h2' h2lt, smooth_end_pos D.hSmooth₃ t h3']
  · rfl

/-- The three-piece glued `FloerCylinderPath T p s` at any valid center triple `c`. -/
def triplePath {R : ℕ} (D : SmoothTripleData T p q r s k δ) (c : ℝ × ℝ × ℝ)
    (hc : ValidTripleCenter D.R₀ R c) : FloerCylinderPath T p s where
  H := tripleH D c
  smoothH := by
    intro z
    by_cases h1 : (c.1 + c.2.1) / 2 - 2 < z.1.2
    · have hshift : ContMDiff ((𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℝ)).prod T.I)
          ((𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℝ)).prod T.I) ∞
          (fun w : (ℝ × ℝ) × T.M => ((w.1.1, w.1.2 - c.1), w.2)) :=
        ((contMDiff_fst.comp contMDiff_fst).prod_mk
          ((contMDiff_snd.comp contMDiff_fst).sub contMDiff_const)).prod_mk contMDiff_snd
      refine ((D.m₁.stage.path.smoothH.comp hshift).contMDiffAt (x := z)).congr_of_eventuallyEq ?_
      have hopen : IsOpen {w : (ℝ × ℝ) × T.M | (c.1 + c.2.1) / 2 - 2 < w.1.2} :=
        isOpen_lt continuous_const (continuous_snd.comp continuous_fst)
      filter_upwards [hopen.mem_nhds h1] with w hw
      change tripleH D c w.1.2 w.2 (w.1.1 : FloerTime) =
        D.m₁.stage.path.H (w.1.2 - c.1) w.2 (w.1.1 : FloerTime)
      rw [tripleH_eq_one D hc hw]
    · by_cases h2 : (c.2.1 + c.2.2) / 2 - 2 < z.1.2
      · have hz2 : z.1.2 < (c.1 + c.2.1) / 2 + 2 := by linarith
        have hshift : ContMDiff ((𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℝ)).prod T.I)
            ((𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℝ)).prod T.I) ∞
            (fun w : (ℝ × ℝ) × T.M => ((w.1.1, w.1.2 - c.2.1), w.2)) :=
          ((contMDiff_fst.comp contMDiff_fst).prod_mk
            ((contMDiff_snd.comp contMDiff_fst).sub contMDiff_const)).prod_mk contMDiff_snd
        refine ((D.m₂.stage.path.smoothH.comp hshift).contMDiffAt (x := z)).congr_of_eventuallyEq ?_
        have hopen : IsOpen {w : (ℝ × ℝ) × T.M |
            (c.2.1 + c.2.2) / 2 - 2 < w.1.2 ∧ w.1.2 < (c.1 + c.2.1) / 2 + 2} :=
          (isOpen_lt continuous_const (continuous_snd.comp continuous_fst)).inter
            (isOpen_lt (continuous_snd.comp continuous_fst) continuous_const)
        filter_upwards [hopen.mem_nhds ⟨h2, hz2⟩] with w hw
        change tripleH D c w.1.2 w.2 (w.1.1 : FloerTime) =
          D.m₂.stage.path.H (w.1.2 - c.2.1) w.2 (w.1.1 : FloerTime)
        rw [tripleH_eq_two D hc hw.1 hw.2]
      · have hz3 : z.1.2 < (c.2.1 + c.2.2) / 2 + 2 := by linarith
        have hshift : ContMDiff ((𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℝ)).prod T.I)
            ((𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℝ)).prod T.I) ∞
            (fun w : (ℝ × ℝ) × T.M => ((w.1.1, w.1.2 - c.2.2), w.2)) :=
          ((contMDiff_fst.comp contMDiff_fst).prod_mk
            ((contMDiff_snd.comp contMDiff_fst).sub contMDiff_const)).prod_mk contMDiff_snd
        refine ((D.m₃.stage.path.smoothH.comp hshift).contMDiffAt (x := z)).congr_of_eventuallyEq ?_
        have hopen : IsOpen {w : (ℝ × ℝ) × T.M | w.1.2 < (c.2.1 + c.2.2) / 2 + 2} :=
          isOpen_lt (continuous_snd.comp continuous_fst) continuous_const
        filter_upwards [hopen.mem_nhds hz3] with w hw
        change tripleH D c w.1.2 w.2 (w.1.1 : FloerTime) =
          D.m₃.stage.path.H (w.1.2 - c.2.2) w.2 (w.1.1 : FloerTime)
        rw [tripleH_eq_three D hc hw]
  J := tripleJ D c
  smoothJ := by
    letI := T.σ.manifold
    intro z
    by_cases h1 : (c.1 + c.2.1) / 2 - 2 < z.1
    · have hshift : ContMDiff (𝓘(ℝ, ℝ).prod T.I.tangent) (𝓘(ℝ, ℝ).prod T.I.tangent) ∞
          (fun w : ℝ × TangentBundle T.I T.M => (w.1 - c.1, w.2)) :=
        (contMDiff_fst.sub contMDiff_const).prod_mk contMDiff_snd
      refine ((D.m₁.stage.path.smoothJ.comp hshift).contMDiffAt (x := z)).congr_of_eventuallyEq ?_
      have hopen : IsOpen {w : ℝ × TangentBundle T.I T.M | (c.1 + c.2.1) / 2 - 2 < w.1} :=
        isOpen_lt continuous_const continuous_fst
      filter_upwards [hopen.mem_nhds h1] with w hw
      change (⟨w.2.1, (tripleJ D c w.1).endo w.2.1 w.2.2⟩ : TangentBundle T.I T.M) =
        ⟨w.2.1, (D.m₁.stage.path.J (w.1 - c.1)).endo w.2.1 w.2.2⟩
      rw [tripleJ_eq_one D hc hw]
    · by_cases h2 : (c.2.1 + c.2.2) / 2 - 2 < z.1
      · have hz2 : z.1 < (c.1 + c.2.1) / 2 + 2 := by linarith
        have hshift : ContMDiff (𝓘(ℝ, ℝ).prod T.I.tangent) (𝓘(ℝ, ℝ).prod T.I.tangent) ∞
            (fun w : ℝ × TangentBundle T.I T.M => (w.1 - c.2.1, w.2)) :=
          (contMDiff_fst.sub contMDiff_const).prod_mk contMDiff_snd
        refine ((D.m₂.stage.path.smoothJ.comp hshift).contMDiffAt (x := z)).congr_of_eventuallyEq ?_
        have hopen : IsOpen {w : ℝ × TangentBundle T.I T.M |
            (c.2.1 + c.2.2) / 2 - 2 < w.1 ∧ w.1 < (c.1 + c.2.1) / 2 + 2} :=
          (isOpen_lt continuous_const continuous_fst).inter (isOpen_lt continuous_fst continuous_const)
        filter_upwards [hopen.mem_nhds ⟨h2, hz2⟩] with w hw
        change (⟨w.2.1, (tripleJ D c w.1).endo w.2.1 w.2.2⟩ : TangentBundle T.I T.M) =
          ⟨w.2.1, (D.m₂.stage.path.J (w.1 - c.2.1)).endo w.2.1 w.2.2⟩
        rw [tripleJ_eq_two D hc hw.1 hw.2]
      · have hz3 : z.1 < (c.2.1 + c.2.2) / 2 + 2 := by linarith
        have hshift : ContMDiff (𝓘(ℝ, ℝ).prod T.I.tangent) (𝓘(ℝ, ℝ).prod T.I.tangent) ∞
            (fun w : ℝ × TangentBundle T.I T.M => (w.1 - c.2.2, w.2)) :=
          (contMDiff_fst.sub contMDiff_const).prod_mk contMDiff_snd
        refine ((D.m₃.stage.path.smoothJ.comp hshift).contMDiffAt (x := z)).congr_of_eventuallyEq ?_
        have hopen : IsOpen {w : ℝ × TangentBundle T.I T.M | w.1 < (c.2.1 + c.2.2) / 2 + 2} :=
          isOpen_lt continuous_fst continuous_const
        filter_upwards [hopen.mem_nhds hz3] with w hw
        change (⟨w.2.1, (tripleJ D c w.1).endo w.2.1 w.2.2⟩ : TangentBundle T.I T.M) =
          ⟨w.2.1, (D.m₃.stage.path.J (w.1 - c.2.2)).endo w.2.1 w.2.2⟩
        rw [tripleJ_eq_three D hc hw]
  compatible := fun x => by
    unfold tripleJ
    split_ifs
    · exact D.m₁.stage.path.compatible _
    · exact D.m₂.stage.path.compatible _
    · exact D.m₃.stage.path.compatible _
  minus := D.m₃.stage.path.minus
  plus := D.m₁.stage.path.plus
  atMinus := by
    filter_upwards [eventually_le_atBot (-(R : ℝ))] with x hx
    have h3 := neg_le_of_abs_le (show |c.2.2| ≤ (R : ℝ) - (D.R₀ : ℝ) - 5 by linarith [hc.bound₃])
    have h2 := neg_le_of_abs_le (show |c.2.1| ≤ (R : ℝ) - (D.R₀ : ℝ) - 5 by linarith [hc.bound₂])
    have hlt : x < (c.2.1 + c.2.2) / 2 + 2 := by linarith [Nat.cast_nonneg (α := ℝ) D.R₀]
    have hx3 : x - c.2.2 ≤ -(D.R₀ : ℝ) := by linarith
    rw [tripleH_eq_three D hc hlt, tripleJ_eq_three D hc hlt]
    exact m₃_end_left D hx3
  atPlus := by
    filter_upwards [eventually_ge_atTop (R : ℝ)] with x hx
    have h1 := le_of_abs_le (show |c.1| ≤ (R : ℝ) - (D.R₀ : ℝ) - 5 by linarith [hc.bound₁])
    have h2 := le_of_abs_le (show |c.2.1| ≤ (R : ℝ) - (D.R₀ : ℝ) - 5 by linarith [hc.bound₂])
    have hgt : (c.1 + c.2.1) / 2 - 2 < x := by linarith [Nat.cast_nonneg (α := ℝ) D.R₀]
    have hx1 : (D.R₀ : ℝ) ≤ x - c.1 := by linarith
    rw [tripleH_eq_one D hc hgt, tripleJ_eq_one D hc hgt]
    exact m₁_end_right D hx1

theorem triplePath_admissible {R : ℕ} (D : SmoothTripleData T p q r s k δ) (c : ℝ × ℝ × ℝ)
    (hc : ValidTripleCenter D.R₀ R c) : (triplePath D c hc).admissible k δ :=
  ⟨D.m₁.stage.small.1, D.m₁.stage.small.2.1, D.m₁.stage.small.2.2.1,
    D.m₃.stage.small.2.2.2.1, D.m₁.stage.small.2.2.2.2⟩

theorem triplePath_left {R : ℕ} (D : SmoothTripleData T p q r s k δ) (c : ℝ × ℝ × ℝ)
    (hc : ValidTripleCenter D.R₀ R c) (x : ℝ) (hx : x ≤ -(R : ℝ)) :
    (triplePath D c hc).H x = s.H ∧ (triplePath D c hc).J x = (triplePath D c hc).minus := by
  have h3 := neg_le_of_abs_le (show |c.2.2| ≤ (R : ℝ) - (D.R₀ : ℝ) - 5 by linarith [hc.bound₃])
  have h2 := neg_le_of_abs_le (show |c.2.1| ≤ (R : ℝ) - (D.R₀ : ℝ) - 5 by linarith [hc.bound₂])
  have hlt : x < (c.2.1 + c.2.2) / 2 + 2 := by linarith [Nat.cast_nonneg (α := ℝ) D.R₀]
  have hx3 : x - c.2.2 ≤ -(D.R₀ : ℝ) := by linarith
  change tripleH D c x = s.H ∧ tripleJ D c x = D.m₃.stage.path.minus
  rw [tripleH_eq_three D hc hlt, tripleJ_eq_three D hc hlt]
  exact m₃_end_left D hx3

theorem triplePath_right {R : ℕ} (D : SmoothTripleData T p q r s k δ) (c : ℝ × ℝ × ℝ)
    (hc : ValidTripleCenter D.R₀ R c) (x : ℝ) (hx : (R : ℝ) ≤ x) :
    (triplePath D c hc).H x = p.H ∧ (triplePath D c hc).J x = (triplePath D c hc).plus := by
  have h1 := le_of_abs_le (show |c.1| ≤ (R : ℝ) - (D.R₀ : ℝ) - 5 by linarith [hc.bound₁])
  have h2 := le_of_abs_le (show |c.2.1| ≤ (R : ℝ) - (D.R₀ : ℝ) - 5 by linarith [hc.bound₂])
  have hgt : (c.1 + c.2.1) / 2 - 2 < x := by linarith [Nat.cast_nonneg (α := ℝ) D.R₀]
  have hx1 : (D.R₀ : ℝ) ≤ x - c.1 := by linarith
  change tripleH D c x = p.H ∧ tripleJ D c x = D.m₁.stage.path.plus
  rw [tripleH_eq_one D hc hgt, tripleJ_eq_one D hc hgt]
  exact m₁_end_right D hx1

theorem continuous_tripleU {R : ℕ} (D : SmoothTripleData T p q r s k δ) (c : ℝ × ℝ × ℝ)
    (hc : ValidTripleCenter D.R₀ R c) : Continuous (tripleU D c) := by
  rw [continuous_iff_continuousAt]
  rintro ⟨t₀, x₀⟩
  by_cases h1 : (c.1 + c.2.1) / 2 - 2 < x₀
  · have hopen : IsOpen {z : FloerTime × ℝ | (c.1 + c.2.1) / 2 - 2 < z.2} :=
      isOpen_lt continuous_const continuous_snd
    have hev : tripleU D c =ᶠ[𝓝 (t₀, x₀)] fun z => D.m₁.stage.map.u (z.1, z.2 - c.1) := by
      filter_upwards [hopen.mem_nhds h1] with z hz
      exact tripleU_eq_one D hc z.1 hz
    rw [continuousAt_congr hev]
    exact (D.m₁.stage.map.u.continuous.comp
      (continuous_fst.prod_mk (continuous_snd.sub continuous_const))).continuousAt
  · by_cases h2 : (c.2.1 + c.2.2) / 2 - 2 < x₀
    · have hx2 : x₀ < (c.1 + c.2.1) / 2 + 2 := by linarith
      have hopen : IsOpen {z : FloerTime × ℝ |
          (c.2.1 + c.2.2) / 2 - 2 < z.2 ∧ z.2 < (c.1 + c.2.1) / 2 + 2} :=
        (isOpen_lt continuous_const continuous_snd).inter (isOpen_lt continuous_snd continuous_const)
      have hev : tripleU D c =ᶠ[𝓝 (t₀, x₀)] fun z => D.m₂.stage.map.u (z.1, z.2 - c.2.1) := by
        filter_upwards [hopen.mem_nhds ⟨h2, hx2⟩] with z hz
        exact tripleU_eq_two D hc z.1 hz.1 hz.2
      rw [continuousAt_congr hev]
      exact (D.m₂.stage.map.u.continuous.comp
        (continuous_fst.prod_mk (continuous_snd.sub continuous_const))).continuousAt
    · have hx3 : x₀ < (c.2.1 + c.2.2) / 2 + 2 := by linarith
      have hopen : IsOpen {z : FloerTime × ℝ | z.2 < (c.2.1 + c.2.2) / 2 + 2} :=
        isOpen_lt continuous_snd continuous_const
      have hev : tripleU D c =ᶠ[𝓝 (t₀, x₀)] fun z => D.m₃.stage.map.u (z.1, z.2 - c.2.2) := by
        filter_upwards [hopen.mem_nhds hx3] with z hz
        exact tripleU_eq_three D hc z.1 hz
      rw [continuousAt_congr hev]
      exact (D.m₃.stage.map.u.continuous.comp
        (continuous_fst.prod_mk (continuous_snd.sub continuous_const))).continuousAt

/-- The three-piece glued `FloerCylinderMap T p s` at any valid center triple `c`. -/
def tripleMap {R : ℕ} (D : SmoothTripleData T p q r s k δ) (c : ℝ × ℝ × ℝ)
    (hc : ValidTripleCenter D.R₀ R c) : FloerCylinderMap T p s where
  u := ⟨tripleU D c, continuous_tripleU D c hc⟩
  negative := by
    intro W hW hWdiag
    have hneg := D.m₃.stage.map.negative W hW hWdiag
    have hshift : ∀ᶠ x : ℝ in atBot, ∀ t : AngleCircle,
        (D.m₃.stage.map.u (unitCircleToAngle.symm t, x - c.2.2), t) ∈ W :=
      (Filter.tendsto_atBot_add_const_right atBot (-c.2.2) tendsto_id).eventually hneg
    filter_upwards [hshift, eventually_lt_atBot ((c.2.1 + c.2.2) / 2 + 2)] with x hx hlt t
    simpa only [ContinuousMap.coe_mk, tripleU_eq_three D hc _ hlt] using hx t
  positive := by
    intro W hW hWdiag
    have hpos := D.m₁.stage.map.positive W hW hWdiag
    have hshift : ∀ᶠ x : ℝ in atTop, ∀ t : AngleCircle,
        (D.m₁.stage.map.u (unitCircleToAngle.symm t, x - c.1), t) ∈ W :=
      (Filter.tendsto_atTop_add_const_right atTop (-c.1) tendsto_id).eventually hpos
    filter_upwards [hshift, eventually_gt_atTop ((c.1 + c.2.1) / 2 - 2)] with x hx hgt t
    simpa only [ContinuousMap.coe_mk, tripleU_eq_one D hc _ hgt] using hx t

theorem tripleMap_end_const {R : ℕ} (D : SmoothTripleData T p q r s k δ) (c : ℝ × ℝ × ℝ)
    (hc : ValidTripleCenter D.R₀ R c) (y : PlaneCoord) (hy : (R : ℝ) - 1 ≤ |y 1|) :
    (tripleMap D c hc).outward true y =
      if 0 ≤ y 1 then p.loop (y 0 : FloerTime) else s.loop (y 0 : FloerTime) := by
  change tripleU D c ((y 0 : FloerTime), y 1) = _
  rcases le_or_gt 0 (y 1) with h0 | h0
  · rw [if_pos h0]
    have hy' : (R : ℝ) - 1 ≤ y 1 := by rwa [abs_of_nonneg h0] at hy
    have h1 := le_of_abs_le (show |c.1| ≤ (R : ℝ) - (D.R₀ : ℝ) - 5 by linarith [hc.bound₁])
    have h2 := le_of_abs_le (show |c.2.1| ≤ (R : ℝ) - (D.R₀ : ℝ) - 5 by linarith [hc.bound₂])
    have hgt : (c.1 + c.2.1) / 2 - 2 < y 1 := by linarith [Nat.cast_nonneg (α := ℝ) D.R₀]
    rw [tripleU_eq_one D hc _ hgt]
    exact smooth_end_pos D.hSmooth₁ _ (by linarith)
  · rw [if_neg (not_le.2 h0)]
    have hy' : y 1 ≤ -((R : ℝ) - 1) := by
      rw [abs_of_neg h0] at hy; linarith
    have h3 := neg_le_of_abs_le (show |c.2.2| ≤ (R : ℝ) - (D.R₀ : ℝ) - 5 by linarith [hc.bound₃])
    have h2 := neg_le_of_abs_le (show |c.2.1| ≤ (R : ℝ) - (D.R₀ : ℝ) - 5 by linarith [hc.bound₂])
    have hlt : y 1 < (c.2.1 + c.2.2) / 2 + 2 := by linarith [Nat.cast_nonneg (α := ℝ) D.R₀]
    rw [tripleU_eq_three D hc _ hlt]
    exact smooth_end_neg D.hSmooth₃ _ (by linarith) (by linarith [Nat.cast_nonneg (α := ℝ) D.R₀])

theorem tripleMap_contMDiff {R : ℕ} (D : SmoothTripleData T p q r s k δ) (c : ℝ × ℝ × ℝ)
    (hc : ValidTripleCenter D.R₀ R c) :
    letI := T.σ.manifold
    ContMDiff 𝓘(ℝ, PlaneCoord) T.I ∞ ((tripleMap D c hc).outward true) := by
  letI := T.σ.manifold
  intro y₀
  have hshift_fn : ∀ a : ℝ, ContMDiff 𝓘(ℝ, PlaneCoord) 𝓘(ℝ, PlaneCoord) ∞
      (fun y : PlaneCoord => y - !₂[0, a]) := fun a => contMDiff_id.sub contMDiff_const
  by_cases h1 : (c.1 + c.2.1) / 2 - 2 < y₀ 1
  · refine ((D.hSmooth₁.1.comp (hshift_fn c.1)).contMDiffAt (x := y₀)).congr_of_eventuallyEq ?_
    have hopen : IsOpen {y : PlaneCoord | (c.1 + c.2.1) / 2 - 2 < y 1} :=
      isOpen_lt continuous_const (EuclideanSpace.proj (1 : Fin 2)).continuous
    filter_upwards [hopen.mem_nhds h1] with y hy
    change tripleU D c ((y 0 : FloerTime), y 1) =
      D.m₁.stage.map.u ((((y - !₂[0, c.1]) 0 : ℝ) : FloerTime), (y - !₂[0, c.1]) 1)
    have h0 : (y - !₂[0, c.1]) 0 = y 0 := by simp
    have h1' : (y - !₂[0, c.1]) 1 = y 1 - c.1 := by simp
    rw [h0, h1', tripleU_eq_one D hc _ hy]
  · by_cases h2 : (c.2.1 + c.2.2) / 2 - 2 < y₀ 1
    · have hy2 : y₀ 1 < (c.1 + c.2.1) / 2 + 2 := by linarith
      refine ((D.hSmooth₂.1.comp (hshift_fn c.2.1)).contMDiffAt (x := y₀)).congr_of_eventuallyEq ?_
      have hopen : IsOpen {y : PlaneCoord |
          (c.2.1 + c.2.2) / 2 - 2 < y 1 ∧ y 1 < (c.1 + c.2.1) / 2 + 2} :=
        (isOpen_lt continuous_const (EuclideanSpace.proj (1 : Fin 2)).continuous).inter
          (isOpen_lt (EuclideanSpace.proj (1 : Fin 2)).continuous continuous_const)
      filter_upwards [hopen.mem_nhds ⟨h2, hy2⟩] with y hy
      change tripleU D c ((y 0 : FloerTime), y 1) =
        D.m₂.stage.map.u ((((y - !₂[0, c.2.1]) 0 : ℝ) : FloerTime), (y - !₂[0, c.2.1]) 1)
      have h0 : (y - !₂[0, c.2.1]) 0 = y 0 := by simp
      have h1' : (y - !₂[0, c.2.1]) 1 = y 1 - c.2.1 := by simp
      rw [h0, h1', tripleU_eq_two D hc _ hy.1 hy.2]
    · have hy3 : y₀ 1 < (c.2.1 + c.2.2) / 2 + 2 := by linarith
      refine ((D.hSmooth₃.1.comp (hshift_fn c.2.2)).contMDiffAt (x := y₀)).congr_of_eventuallyEq ?_
      have hopen : IsOpen {y : PlaneCoord | y 1 < (c.2.1 + c.2.2) / 2 + 2} :=
        isOpen_lt (EuclideanSpace.proj (1 : Fin 2)).continuous continuous_const
      filter_upwards [hopen.mem_nhds hy3] with y hy
      change tripleU D c ((y 0 : FloerTime), y 1) =
        D.m₃.stage.map.u ((((y - !₂[0, c.2.2]) 0 : ℝ) : FloerTime), (y - !₂[0, c.2.2]) 1)
      have h0 : (y - !₂[0, c.2.2]) 0 = y 0 := by simp
      have h1' : (y - !₂[0, c.2.2]) 1 = y 1 - c.2.2 := by simp
      rw [h0, h1', tripleU_eq_three D hc _ hy]

theorem tripleMap_weighted {R : ℕ} (D : SmoothTripleData T p q r s k δ) (c : ℝ × ℝ × ℝ)
    (hc : ValidTripleCenter D.R₀ R c) : (tripleMap D c hc).weighted k δ := by
  letI := T.σ.manifold
  letI := T.σ.finite
  haveI : T.I.Boundaryless := ⟨T.boundaryless⟩
  have hsm := tripleMap_contMDiff D c hc
  have hloc : (tripleMap D c hc).localW k := by
    intro x V hV hVc hpatch n e' j
    set O : Set PlaneCoord := (tripleMap D c hc).outward true ⁻¹' (extChartAt T.I x).source
    have hO_open : IsOpen O := (isOpen_extChartAt_source x).preimage hsm.continuous
    have hcoord_sm : ContDiffOn ℝ ∞ (fun y => (tripleMap D c hc).coord x e' y j) O := by
      have h1 : ContMDiffOn 𝓘(ℝ, PlaneCoord) 𝓘(ℝ, T.E) ∞
          (fun y => extChartAt T.I x ((tripleMap D c hc).outward true y)) O :=
        contMDiffOn_extChartAt.comp hsm.contMDiffOn fun _ hy => by
          simpa [O, extChartAt_source] using hy
      have h2 : ContDiffOn ℝ ∞ (fun y => extChartAt T.I x ((tripleMap D c hc).outward true y)) O := by
        have h := (contMDiffOn_iff.1 h1).2 0 0
        simpa [extChartAt_model_space_eq_id] using h
      exact ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin n => ℝ) j).comp
        e'.toContinuousLinearMap).contDiff.comp_contDiffOn h2
    exact Rows.Evaluations.isChartSobolev_of_smoothOn hV hO_open hVc subset_closure hpatch
      (fun m => hcoord_sm.of_le (by exact_mod_cast le_top)) k
  have hR_pos : 0 < (R : ℝ) - 1 := by
    have := hc.bound₁; have := abs_nonneg c.1; have := Nat.cast_nonneg (α := ℝ) D.R₀; linarith
  have hloop_end : ∀ (b : Bool) (y : PlaneCoord), (R : ℝ) - 1 ≤ y 1 →
      (tripleMap D c hc).outward b y = (floerOrbitAt p s b).loop (y 0 : FloerTime) := by
    intro b y hy
    have hy0 : 0 ≤ y 1 := by linarith
    cases b with
    | true =>
      have h := tripleMap_end_const D c hc y (by rw [abs_of_nonneg hy0]; exact hy)
      rwa [if_pos hy0] at h
    | false =>
      have hneg : ¬ (0 ≤ -(y 1)) := by linarith
      have hpt_abs : (R : ℝ) - 1 ≤ |(FloerEndMap.Tube.pt (y 0) (-(y 1))) 1| := by
        rw [FloerEndMap.Tube.pt_one, abs_neg, abs_of_nonneg hy0]; exact hy
      have h := tripleMap_end_const D c hc (FloerEndMap.Tube.pt (y 0) (-(y 1))) hpt_abs
      simp only [FloerCylinderMap.outward, FloerEndMap.Tube.pt_zero, FloerEndMap.Tube.pt_one,
        ↓reduceIte, Bool.false_eq_true, if_neg hneg] at h ⊢
      exact h
  refine ⟨hloc, fun b => ?_⟩
  let A : FloerTube (floerOrbitAt p s b) :=
    match b with
    | true => D.m₁.src.choice.tube true
    | false => D.m₃.src.choice.tube false
  refine ⟨A, (R : ℝ) - 1, hR_pos.le, ?_, ?_⟩
  · intro y hy
    change (tripleMap D c hc).outward b y ∈ A.image (y 0 : FloerTime)
    rw [hloop_end b y hy]
    simpa [A.center] using (A.log_exp (y 0 : FloerTime) 0 (A.zero _)).1
  · have hzero : ∀ y : PlaneCoord, (R : ℝ) - 1 ≤ y 1 → (tripleMap D c hc).logAt b A y = 0 := by
      intro y hy
      change A.log (y 0 : FloerTime) ((tripleMap D c hc).outward b y) = 0
      rw [hloop_end b y hy, A.log_center]
    obtain ⟨G, hG, hlt⟩ := FloerEndMap.Topo.tail_zero k δ ((R : ℝ) - 1) A.n ENNReal.zero_lt_top
    refine ⟨G, fun i ab hab => ⟨?_, (hG i ab hab).2.1, (hG i ab hab).2.2⟩, hlt⟩
    refine (chartWeakDerivWord_congr (endStrip ((R : ℝ) - 1)) (chartDirectionWord ab) ?_ (G i ab)).2
      (hG i ab hab).1
    filter_upwards [ae_restrict_mem
      (isOpen_lt continuous_const (EuclideanSpace.proj (1 : Fin 2)).continuous).measurableSet] with y hy
    simp [hzero y hy.le]

/-- The three-piece glued `FloerStage T p s k δ R` at any valid center triple `c`. -/
def tripleStage {R : ℕ} (D : SmoothTripleData T p q r s k δ) (c : ℝ × ℝ × ℝ)
    (hc : ValidTripleCenter D.R₀ R c) : FloerStage T p s k δ R where
  path := triplePath D c hc
  small := triplePath_admissible D c hc
  map := tripleMap D c hc
  weighted := tripleMap_weighted D c hc
  left := triplePath_left D c hc
  right := triplePath_right D c hc

theorem tripleStage_isTripleGluedPair {R : ℕ} (D : SmoothTripleData T p q r s k δ)
    (c : ℝ × ℝ × ℝ) (hc : ValidTripleCenter D.R₀ R c) :
    IsTripleGluedPair D c (tripleStage D c hc).path (tripleStage D c hc).map := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro x hx
    exact ⟨tripleH_eq_one D hc (by linarith), tripleJ_eq_one D hc (by linarith)⟩
  · intro x hx1 hx2
    exact ⟨tripleH_eq_two D hc (by linarith) (by linarith),
      tripleJ_eq_two D hc (by linarith) (by linarith)⟩
  · intro x hx
    exact ⟨tripleH_eq_three D hc (by linarith), tripleJ_eq_three D hc (by linarith)⟩
  · intro t x hx
    exact tripleU_eq_one D hc t (by linarith)
  · intro t x hx1 hx2
    exact tripleU_eq_two D hc t (by linarith) (by linarith)
  · intro t x hx
    exact tripleU_eq_three D hc t (by linarith)

end TripleStageDef

section EndpointAgreement

variable {T : FloerTarget} {p q r s : FloerEnd T} {k : ℕ} {δ : ℝ}

private theorem path_ext_of_HJ {P Q : FloerCylinderPath T p s}
    (hH : ∀ x, P.H x = Q.H x) (hJ : ∀ x, P.J x = Q.J x) : P = Q := by
  have hHeq : P.H = Q.H := funext hH
  have hJeq : P.J = Q.J := funext hJ
  have hminus : P.minus = Q.minus := by
    have hboth := P.atMinus.and Q.atMinus
    obtain ⟨x, hxP, hxQ⟩ := hboth.exists
    rw [← hxP.2, ← hxQ.2, hJ x]
  have hplus : P.plus = Q.plus := by
    have hboth := P.atPlus.and Q.atPlus
    obtain ⟨x, hxP, hxQ⟩ := hboth.exists
    rw [← hxP.2, ← hxQ.2, hJ x]
  cases P; cases Q
  dsimp only at hHeq hJeq hminus hplus
  subst hHeq hJeq hminus hplus
  rfl

private theorem map_ext_of_u {u v : FloerCylinderMap T p s}
    (hu : ∀ t x, u.u (t, x) = v.u (t, x)) : u = v := by
  have hfun : u.u = v.u := by
    ext ⟨t, x⟩; exact hu t x
  cases u; cases v
  dsimp only at hfun
  subst hfun
  rfl

/-- At `t = 0` (`tripleCentersL L₁ L₂`), `tripleStage` has the exact same `(path, map)` as
`gL.dL.glued.stage`. -/
theorem tripleStage_zero_eq {R : ℕ} (D : SmoothTripleData T p q r s k δ) {L₁ L₂ : ℝ}
    (hL₁ : (D.R₀ : ℝ) + 4 ≤ L₁) (hL₂ : L₁ + (D.R₀ : ℝ) + 4 ≤ L₂)
    (gL : LeftIteratedGluing D L₁ L₂)
    (hc : ValidTripleCenter D.R₀ R (tripleCentersL L₁ L₂)) :
    (tripleStage D (tripleCentersL L₁ L₂) hc).path = gL.dL.glued.stage.path ∧
    (tripleStage D (tripleCentersL L₁ L₂) hc).map = gL.dL.glued.stage.map := by
  have hpre₁₂ := gL.hpre₁₂
  have hpreL := gL.hpreL
  have hR0nn : (0 : ℝ) ≤ (D.R₀ : ℝ) := Nat.cast_nonneg D.R₀
  have h12_u : ∀ (t : FloerTime) (x : ℝ),
      gL.d₁₂.glued.stage.map.u (t, x) =
        if 0 ≤ x then D.m₁.stage.map.u (t, x - L₁) else D.m₂.stage.map.u (t, x + L₁) := by
    intro t x
    by_cases hge1 : 1 ≤ x
    · rw [if_pos (by linarith)]; exact hpre₁₂.2.2.2.2.2.1 t x hge1
    · by_cases hle1 : x ≤ -1
      · rw [if_neg (by linarith)]; exact hpre₁₂.2.2.2.2.2.2.1 t x hle1
      · have habs : |x| ≤ 1 := abs_le.2 ⟨by linarith, by linarith⟩
        have hneck := (hpre₁₂.2.2.2.2.2.2.2 t x habs).2.2
        have hu1 : D.m₁.stage.map.u (t, x - L₁) = q.loop t :=
          smooth_end_neg D.hSmooth₁ t (by linarith) (by linarith)
        have hu2 : D.m₂.stage.map.u (t, x + L₁) = q.loop t :=
          smooth_end_pos D.hSmooth₂ t (by linarith)
        rw [hneck, hu1, hu2, D.A_q.log_center, smul_zero, smul_zero, add_zero, D.A_q.center]
        split_ifs <;> rfl
  constructor
  · refine path_ext_of_HJ (fun x => ?_) (fun x => ?_)
    · change tripleH D (tripleCentersL L₁ L₂) x = gL.dL.glued.stage.path.H x
      by_cases hgeL2 : L₂ ≤ x
      · rw [tripleH_eq_one D hc (by dsimp only [tripleCentersL]; linarith),
          (hpreL.2.2.2.1 x (by linarith)).1, (hpre₁₂.2.2.2.1 (x - L₂) (by linarith)).1]
        dsimp only [tripleCentersL]; ring_nf
      · by_cases hgeMid : -L₁ / 2 ≤ x
        · rw [tripleH_eq_two D hc (by dsimp only [tripleCentersL]; linarith)
            (by dsimp only [tripleCentersL]; linarith)]
          by_cases hge0 : 0 ≤ x
          · rw [(hpreL.2.2.2.1 x hge0).1, (hpre₁₂.2.2.2.2.1 (x - L₂) (by linarith)).1]
            dsimp only [tripleCentersL]; ring_nf
          · rw [(hpreL.2.2.2.2.1 x (by linarith)).1]
            dsimp only [tripleCentersL]
            rw [(m₂_end_left D (by linarith)).1, (m₃_end_right D (by linarith)).1]
        · rw [tripleH_eq_three D hc (by dsimp only [tripleCentersL]; linarith),
            (hpreL.2.2.2.2.1 x (by linarith)).1]
          dsimp only [tripleCentersL]; ring_nf
    · change tripleJ D (tripleCentersL L₁ L₂) x = gL.dL.glued.stage.path.J x
      by_cases hgeL2 : L₂ ≤ x
      · rw [tripleJ_eq_one D hc (by dsimp only [tripleCentersL]; linarith),
          (hpreL.2.2.2.1 x (by linarith)).2, (hpre₁₂.2.2.2.1 (x - L₂) (by linarith)).2]
        dsimp only [tripleCentersL]; ring_nf
      · by_cases hgeMid : -L₁ / 2 ≤ x
        · rw [tripleJ_eq_two D hc (by dsimp only [tripleCentersL]; linarith)
            (by dsimp only [tripleCentersL]; linarith)]
          by_cases hge0 : 0 ≤ x
          · rw [(hpreL.2.2.2.1 x hge0).2, (hpre₁₂.2.2.2.2.1 (x - L₂) (by linarith)).2]
            dsimp only [tripleCentersL]; ring_nf
          · rw [(hpreL.2.2.2.2.1 x (by linarith)).2]
            dsimp only [tripleCentersL]
            rw [(m₂_end_left D (by linarith)).2, (m₃_end_right D (by linarith)).2, D.h₂₃]
        · rw [tripleJ_eq_three D hc (by dsimp only [tripleCentersL]; linarith),
            (hpreL.2.2.2.2.1 x (by linarith)).2]
          dsimp only [tripleCentersL]; ring_nf
  · refine map_ext_of_u fun t x => ?_
    change tripleU D (tripleCentersL L₁ L₂) (t, x) = gL.dL.glued.stage.map.u (t, x)
    by_cases hgeL2 : L₂ ≤ x
    · rw [tripleU_eq_one D hc t (by dsimp only [tripleCentersL]; linarith),
        hpreL.2.2.2.2.2.1 t x (by linarith), h12_u t (x - L₂), if_pos (by linarith)]
      dsimp only [tripleCentersL]; ring_nf
    · by_cases hgeMid : -L₁ / 2 ≤ x
      · rw [tripleU_eq_two D hc t (by dsimp only [tripleCentersL]; linarith)
          (by dsimp only [tripleCentersL]; linarith)]
        by_cases hge1 : 1 ≤ x
        · rw [hpreL.2.2.2.2.2.1 t x hge1, h12_u t (x - L₂), if_neg (by linarith)]
          dsimp only [tripleCentersL]; ring_nf
        · by_cases hle1 : x ≤ -1
          · rw [hpreL.2.2.2.2.2.2.1 t x hle1]
            dsimp only [tripleCentersL]
            rw [smooth_end_neg D.hSmooth₂ t (by linarith) (by linarith),
              smooth_end_pos D.hSmooth₃ t (by linarith)]
          · have habs : |x| ≤ 1 := abs_le.2 ⟨by linarith, by linarith⟩
            have hneck := (hpreL.2.2.2.2.2.2.2 t x habs).2.2
            have hu12 : gL.d₁₂.glued.stage.map.u (t, x - L₂) = r.loop t := by
              rw [h12_u t (x - L₂), if_neg (by linarith)]
              exact smooth_end_neg D.hSmooth₂ t (by linarith) (by linarith)
            have hu3 : D.m₃.stage.map.u (t, x + L₂) = r.loop t :=
              smooth_end_pos D.hSmooth₃ t (by linarith)
            rw [hneck, hu12, hu3, D.A_r.log_center, smul_zero, smul_zero, add_zero, D.A_r.center]
            dsimp only [tripleCentersL]
            exact smooth_end_neg D.hSmooth₂ t (by linarith) (by linarith)
      · rw [tripleU_eq_three D hc t (by dsimp only [tripleCentersL]; linarith),
          hpreL.2.2.2.2.2.2.1 t x (by linarith)]
        dsimp only [tripleCentersL]; ring_nf

/-- At `t = 1` (`tripleCentersR L'₂ L'₁`), `tripleStage` has the exact same `(path, map)` as
`gR.dR.glued.stage`. -/
theorem tripleStage_one_eq {R : ℕ} (D : SmoothTripleData T p q r s k δ) {L'₂ L'₁ : ℝ}
    (hL'₂ : (D.R₀ : ℝ) + 4 ≤ L'₂) (hL'₁ : L'₂ + (D.R₀ : ℝ) + 4 ≤ L'₁)
    (gR : RightIteratedGluing D L'₂ L'₁)
    (hc : ValidTripleCenter D.R₀ R (tripleCentersR L'₂ L'₁)) :
    (tripleStage D (tripleCentersR L'₂ L'₁) hc).path = gR.dR.glued.stage.path ∧
    (tripleStage D (tripleCentersR L'₂ L'₁) hc).map = gR.dR.glued.stage.map := by
  have hpre₂₃ := gR.hpre₂₃
  have hpreR := gR.hpreR
  have hR0nn : (0 : ℝ) ≤ (D.R₀ : ℝ) := Nat.cast_nonneg D.R₀
  have h23_u : ∀ (t : FloerTime) (x : ℝ),
      gR.d₂₃.glued.stage.map.u (t, x) =
        if 0 ≤ x then D.m₂.stage.map.u (t, x - L'₂) else D.m₃.stage.map.u (t, x + L'₂) := by
    intro t x
    by_cases hge1 : 1 ≤ x
    · rw [if_pos (by linarith)]; exact hpre₂₃.2.2.2.2.2.1 t x hge1
    · by_cases hle1 : x ≤ -1
      · rw [if_neg (by linarith)]; exact hpre₂₃.2.2.2.2.2.2.1 t x hle1
      · have habs : |x| ≤ 1 := abs_le.2 ⟨by linarith, by linarith⟩
        have hneck := (hpre₂₃.2.2.2.2.2.2.2 t x habs).2.2
        have hu2 : D.m₂.stage.map.u (t, x - L'₂) = r.loop t :=
          smooth_end_neg D.hSmooth₂ t (by linarith) (by linarith)
        have hu3 : D.m₃.stage.map.u (t, x + L'₂) = r.loop t :=
          smooth_end_pos D.hSmooth₃ t (by linarith)
        rw [hneck, hu2, hu3, D.A_r.log_center, smul_zero, smul_zero, add_zero, D.A_r.center]
        split_ifs <;> rfl
  constructor
  · refine path_ext_of_HJ (fun x => ?_) (fun x => ?_)
    · change tripleH D (tripleCentersR L'₂ L'₁) x = gR.dR.glued.stage.path.H x
      by_cases hgeMid : L'₂ / 2 ≤ x
      · rw [tripleH_eq_one D hc (by dsimp only [tripleCentersR]; linarith),
          (hpreR.2.2.2.1 x (by linarith)).1]
        rfl
      · by_cases hgeL1 : -L'₁ ≤ x
        · rw [tripleH_eq_two D hc (by dsimp only [tripleCentersR]; linarith)
            (by dsimp only [tripleCentersR]; linarith)]
          by_cases hge0 : 0 ≤ x
          · rw [(hpreR.2.2.2.1 x hge0).1]
            dsimp only [tripleCentersR]
            rw [(m₂_end_right D (by linarith)).1, (m₁_end_left D (by linarith)).1]
          · rw [(hpreR.2.2.2.2.1 x (by linarith)).1, (hpre₂₃.2.2.2.1 (x + L'₁) (by linarith)).1]
            dsimp only [tripleCentersR]; ring_nf
        · rw [tripleH_eq_three D hc (by dsimp only [tripleCentersR]; linarith),
            (hpreR.2.2.2.2.1 x (by linarith)).1, (hpre₂₃.2.2.2.2.1 (x + L'₁) (by linarith)).1]
          dsimp only [tripleCentersR]; ring_nf
    · change tripleJ D (tripleCentersR L'₂ L'₁) x = gR.dR.glued.stage.path.J x
      by_cases hgeMid : L'₂ / 2 ≤ x
      · rw [tripleJ_eq_one D hc (by dsimp only [tripleCentersR]; linarith),
          (hpreR.2.2.2.1 x (by linarith)).2]
        rfl
      · by_cases hgeL1 : -L'₁ ≤ x
        · rw [tripleJ_eq_two D hc (by dsimp only [tripleCentersR]; linarith)
            (by dsimp only [tripleCentersR]; linarith)]
          by_cases hge0 : 0 ≤ x
          · rw [(hpreR.2.2.2.1 x hge0).2]
            dsimp only [tripleCentersR]
            rw [(m₂_end_right D (by linarith)).2, (m₁_end_left D (by linarith)).2, D.h₁₂]
          · rw [(hpreR.2.2.2.2.1 x (by linarith)).2, (hpre₂₃.2.2.2.1 (x + L'₁) (by linarith)).2]
            dsimp only [tripleCentersR]; ring_nf
        · rw [tripleJ_eq_three D hc (by dsimp only [tripleCentersR]; linarith),
            (hpreR.2.2.2.2.1 x (by linarith)).2, (hpre₂₃.2.2.2.2.1 (x + L'₁) (by linarith)).2]
          dsimp only [tripleCentersR]; ring_nf
  · refine map_ext_of_u fun t x => ?_
    change tripleU D (tripleCentersR L'₂ L'₁) (t, x) = gR.dR.glued.stage.map.u (t, x)
    by_cases hgeMid : L'₂ / 2 ≤ x
    · rw [tripleU_eq_one D hc t (by dsimp only [tripleCentersR]; linarith),
        hpreR.2.2.2.2.2.1 t x (by linarith)]
      rfl
    · by_cases hgeL1 : -L'₁ ≤ x
      · rw [tripleU_eq_two D hc t (by dsimp only [tripleCentersR]; linarith)
          (by dsimp only [tripleCentersR]; linarith)]
        by_cases hge1 : 1 ≤ x
        · rw [hpreR.2.2.2.2.2.1 t x hge1]
          dsimp only [tripleCentersR]
          rw [smooth_end_pos D.hSmooth₂ t (by linarith),
            smooth_end_neg D.hSmooth₁ t (by linarith) (by linarith)]
        · by_cases hle1 : x ≤ -1
          · rw [hpreR.2.2.2.2.2.2.1 t x hle1, h23_u t (x + L'₁), if_pos (by linarith)]
            dsimp only [tripleCentersR]; ring_nf
          · have habs : |x| ≤ 1 := abs_le.2 ⟨by linarith, by linarith⟩
            have hneck := (hpreR.2.2.2.2.2.2.2 t x habs).2.2
            have hu1 : D.m₁.stage.map.u (t, x - L'₁) = q.loop t :=
              smooth_end_neg D.hSmooth₁ t (by linarith) (by linarith)
            have hu23 : gR.d₂₃.glued.stage.map.u (t, x + L'₁) = q.loop t := by
              rw [h23_u t (x + L'₁), if_pos (by linarith)]
              exact smooth_end_pos D.hSmooth₂ t (by linarith)
            rw [hneck, hu1, hu23, D.A_q.log_center, smul_zero, smul_zero, add_zero, D.A_q.center]
            dsimp only [tripleCentersR]
            exact smooth_end_pos D.hSmooth₂ t (by linarith)
      · rw [tripleU_eq_three D hc t (by dsimp only [tripleCentersR]; linarith),
          hpreR.2.2.2.2.2.2.1 t x (by linarith), h23_u t (x + L'₁), if_neg (by linarith)]
        dsimp only [tripleCentersR]; ring_nf

end EndpointAgreement

end ImplicitAtlas.Impl.Full.XP.Completion.FredholmAnalysis.HoferGluing.Associativity.TripleGeom

end
