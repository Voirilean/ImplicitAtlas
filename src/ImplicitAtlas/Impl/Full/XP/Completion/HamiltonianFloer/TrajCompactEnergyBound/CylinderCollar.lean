import ImplicitAtlas.Impl.Full.XP.Completion.HamiltonianFloer.TrajCompactLimitGraphTarget.SymplecticTarget
import ImplicitAtlas.Impl.Full.XP.Completion.HamiltonianFloer.TrajCompactEnergyBound.StripHomology
import ImplicitAtlas.Impl.Full.XP.Completion.HamiltonianFloer.TrajCompactEnergyBound.CollarArea

/-!
# Compactified Cylinder Coordinate Inversion and Collar Homotopy

Provides the inverse compactification coordinate `invCompactCoord`, strip congruence on
`[a, b]`, smooth orbit loop regularity, and the tubular collar homotopy `collar_homotopy_relBoundaries`
connecting a compactified end strip to `collarMap R g₀ g₁` modulo `relBoundaries ∅ 2`.
-/

noncomputable section

open scoped Manifold ContDiff Topology
open Set Metric Filter VFC
open ImplicitAtlas.Full ImplicitAtlas.Full.GW ImplicitAtlas.Full.HF
open ImplicitAtlas.Full.AN.SingHom
open ImplicitAtlas.Impl.Full.XP.Completion.HamiltonianFloer.CappedGeometry.SphereTriangle.SimplexEquiv
open ImplicitAtlas.Impl.Full.XP.Completion.HamiltonianFloer.TrajCompactCapHomology.SphereModel
open ImplicitAtlas.Impl.Full.XP.Completion.HamiltonianFloer.TrajCompactLimitGraphTarget
open ImplicitAtlas.Impl.Full.XP.Completion.HamiltonianFloer.TrajCompactEnergyBound.StripChains
open ImplicitAtlas.Impl.Full.XP.Completion.HamiltonianFloer.TrajCompactEnergyBound.StripHomology
open ImplicitAtlas.Impl.Full.XP.Completion.HamiltonianFloer.TrajCompactEnergyBound.SmoothRetract

namespace ImplicitAtlas.Impl.Full.XP.Completion.HamiltonianFloer.TrajCompactEnergyBound.CylinderCollar

/-! ### Coordinate inversion `ρ / (1 - ρ²) = r` and strip congruence -/

def invCompactCoord (r : ℝ) : ℝ := (-1 + Real.sqrt (1 + 4 * r ^ 2)) / (2 * r)

theorem invCompactCoord_eq (r : ℝ) (hr : r ≠ 0) :
    invCompactCoord r / (1 - invCompactCoord r ^ 2) = r := by
  have h1 : 0 ≤ 1 + 4 * r ^ 2 := by positivity
  have hsq : Real.sqrt (1 + 4 * r ^ 2) ^ 2 = 1 + 4 * r ^ 2 := Real.sq_sqrt h1
  set ρ := invCompactCoord r
  have h2r : 2 * r ≠ 0 := mul_ne_zero two_ne_zero hr
  have hq : r * ρ ^ 2 + ρ = r := by
    have hmul : 2 * r * ρ + 1 = Real.sqrt (1 + 4 * r ^ 2) := by
      dsimp only [ρ, invCompactCoord]; field_simp [h2r]
    have hsq' : (2 * r * ρ + 1) ^ 2 = 1 + 4 * r ^ 2 := by rw [hmul, hsq]
    have hfac : 4 * r * (r * ρ ^ 2 + ρ - r) = 0 := by linarith
    rcases mul_eq_zero.mp hfac with h0 | h0
    · exfalso; exact hr (by linarith)
    · linarith
  have hden : 1 - ρ ^ 2 ≠ 0 := by
    intro h0
    have hρ2 : ρ ^ 2 = 1 := by linarith
    rw [hρ2, mul_one] at hq
    have hρ0 : ρ = 0 := by linarith
    rw [hρ0] at hρ2; norm_num at hρ2
  rw [div_eq_iff hden]; linarith

theorem invCompactCoord_neg {r : ℝ} (hr : r < 0) :
    -1 < invCompactCoord r ∧ invCompactCoord r < 0 := by
  have hgt : 1 < Real.sqrt (1 + 4 * r ^ 2) := by
    rw [Real.lt_sqrt zero_le_one]; nlinarith
  have hlt : Real.sqrt (1 + 4 * r ^ 2) < 1 - 2 * r := by
    rw [Real.sqrt_lt' (by linarith)]; nlinarith
  unfold invCompactCoord
  constructor
  · rw [lt_div_iff_of_neg (by linarith)]; linarith
  · exact div_neg_of_pos_of_neg (by linarith) (by linarith)

theorem invCompactCoord_pos {r : ℝ} (hr : 0 < r) :
    0 < invCompactCoord r ∧ invCompactCoord r < 1 := by
  have hgt : 1 < Real.sqrt (1 + 4 * r ^ 2) := by
    rw [Real.lt_sqrt zero_le_one]; nlinarith
  have hlt : Real.sqrt (1 + 4 * r ^ 2) < 1 + 2 * r := by
    rw [Real.sqrt_lt' (by linarith)]; nlinarith
  unfold invCompactCoord
  constructor
  · exact div_pos (by linarith) (by linarith)
  · rw [div_lt_one (by linarith)]; linarith

theorem div_one_sub_sq_le_neg {ρ ρ₁ : ℝ} (h1 : -1 < ρ) (h2 : ρ ≤ ρ₁) (h3 : ρ₁ < 0) :
    ρ / (1 - ρ ^ 2) ≤ ρ₁ / (1 - ρ₁ ^ 2) := by
  have hd1 : 0 < 1 - ρ ^ 2 := by nlinarith
  have hd2 : 0 < 1 - ρ₁ ^ 2 := by nlinarith
  rw [div_le_div_iff₀ hd1 hd2]
  nlinarith [sq_nonneg (ρ - ρ₁)]

theorem div_one_sub_sq_ge_pos {ρ₂ ρ : ℝ} (h1 : 0 < ρ₂) (h2 : ρ₂ ≤ ρ) (h3 : ρ < 1) :
    ρ₂ / (1 - ρ₂ ^ 2) ≤ ρ / (1 - ρ ^ 2) := by
  have hd1 : 0 < 1 - ρ₂ ^ 2 := by nlinarith
  have hd2 : 0 < 1 - ρ ^ 2 := by nlinarith
  rw [div_le_div_iff₀ hd1 hd2]
  nlinarith [sq_nonneg (ρ - ρ₂)]

theorem stdStripChain_congr {X : Type} [TopologicalSpace X] {U V : C(ℝ × ℝ, X)}
    {a b : ℝ} (hab : a ≤ b) (h : ∀ t s, a ≤ s → s ≤ b → U (t, s) = V (t, s)) :
    stdStripChain U a b = stdStripChain V a b := by
  have htri : ∀ p q r : ℝ × ℝ, a ≤ p.2 → p.2 ≤ b → a ≤ q.2 → q.2 ≤ b → a ≤ r.2 → r.2 ≤ b →
      stdTriSimplex U p q r = stdTriSimplex V p q r := fun p q r hp1 hp2 hq1 hq2 hr1 hr2 => by
    ext x
    change U (AN.affinePoint p q r (stdToFloer2 x)) = V (AN.affinePoint p q r (stdToFloer2 x))
    have hu0 : 0 ≤ (stdToFloer2 x).1 0 := ((stdToFloer2 x).2.2 0).1
    have hu1 : (stdToFloer2 x).1 0 ≤ (stdToFloer2 x).1 1 := (stdToFloer2 x).2.1 (by decide)
    have hu2 : (stdToFloer2 x).1 1 ≤ 1 := ((stdToFloer2 x).2.2 1).2
    refine h _ _ ?_ ?_ <;> (dsimp only [AN.affinePoint]; nlinarith)
  unfold stdStripChain; dsimp only
  rw [htri (0, a) (2 * Real.pi / 3, a) (0, b) le_rfl hab le_rfl hab hab le_rfl,
    htri (2 * Real.pi / 3, a) (0, b) (2 * Real.pi / 3, b) le_rfl hab hab le_rfl hab le_rfl,
    htri (2 * Real.pi / 3, a) (4 * Real.pi / 3, a) (2 * Real.pi / 3, b) le_rfl hab le_rfl hab hab le_rfl,
    htri (4 * Real.pi / 3, a) (2 * Real.pi / 3, b) (4 * Real.pi / 3, b) le_rfl hab hab le_rfl hab le_rfl,
    htri (2 * Real.pi, a) (4 * Real.pi / 3, a) (4 * Real.pi / 3, b) le_rfl hab le_rfl hab hab le_rfl,
    htri (2 * Real.pi, a) (2 * Real.pi, b) (4 * Real.pi / 3, b) le_rfl hab hab le_rfl hab le_rfl]

theorem orbit_angleLoop_smooth {E X : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] [TopologicalSpace X] [ChartedSpace E X] {M : GW.ClosedSymplectic E X}
    {H : X → AN.FloerTime → ℝ} (γ : AN.FloerCappedOrbit M.symp H) :
    ContMDiff 𝓘(ℝ, ℝ) 𝓘(ℝ, E) ∞ (fun t : ℝ => γ.angleLoop (t : AN.AngleCircle)) := by
  have heq : (fun t : ℝ => γ.angleLoop (t : AN.AngleCircle)) =
      (fun τ : ℝ => γ.loop (τ : AN.FloerTime)) ∘ (fun t : ℝ => t / (2 * Real.pi)) := by
    ext t; simp [AN.FloerCappedOrbit.angleLoop, unitCircleToAngle_symm_mk]
  rw [heq]
  exact γ.smooth.comp (contDiff_id.div_const (2 * Real.pi)).contMDiff

theorem orbit_angleLoop_continuous {E X : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] [TopologicalSpace X] [ChartedSpace E X] {M : GW.ClosedSymplectic E X}
    {H : X → AN.FloerTime → ℝ} (γ : AN.FloerCappedOrbit M.symp H) :
    Continuous γ.angleLoop := by
  exact (isQuotientMap_quotient_mk' (s := QuotientAddGroup.leftRel
    (AddSubgroup.zmultiples (2 * Real.pi)))).continuous_iff.mpr (orbit_angleLoop_smooth γ).continuous

/-! ### Collar homotopy in `relBoundaries ∅ 2` -/

theorem collar_homotopy_relBoundaries
    {E X : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [MetricSpace X] [ChartedSpace E X] [IsManifold 𝓘(ℝ, E) ∞ X]
    (R : SmoothRetractData E X) (V : C(ℝ × ℝ, X)) (g₀ g₁ : ℝ → X)
    (hg₀ : ContMDiff 𝓘(ℝ, ℝ) 𝓘(ℝ, E) ∞ g₀) (hg₁ : ContMDiff 𝓘(ℝ, ℝ) 𝓘(ℝ, E) ∞ g₁)
    (hVper : ∀ t s, V (t + 2 * Real.pi, s) = V (t, s))
    (hg₀per : ∀ t, g₀ (t + 2 * Real.pi) = g₀ t) (hg₁per : ∀ t, g₁ (t + 2 * Real.pi) = g₁ t)
    (hV0 : ∀ t, V (t, 0) = g₀ t) (hV1 : ∀ t, V (t, 1) = g₁ t)
    (hd : ∀ t, dist (R.embed (g₀ t)) (R.embed (g₁ t)) < R.eps)
    (hVdist : ∀ t s, 0 ≤ s → s ≤ 1 → dist (R.embed (V (t, s))) (R.embed (g₀ t)) < R.eps) :
    stdStripChain ⟨collarMap R g₀ g₁, (collarMap_smooth R hg₀ hg₁ hd).continuous⟩ 0 1 -
      stdStripChain V 0 1 ∈ relBoundaries (∅ : Set X) 2 := by
  let clamp : ℝ → ℝ := fun s => max 0 (min 1 s)
  have hclamp_cont : Continuous clamp := continuous_const.max (continuous_const.min continuous_id)
  have hclamp_mem : ∀ s, 0 ≤ clamp s ∧ clamp s ≤ 1 := fun s =>
    ⟨le_max_left _ _, max_le zero_le_one (min_le_left _ _)⟩
  have hclamp0 : clamp 0 = 0 := by simp [clamp]
  have hclamp1 : clamp 1 = 1 := by simp [clamp]
  let segH : unitInterval × (ℝ × ℝ) → EuclideanSpace ℝ (Fin R.dim) := fun q =>
    (1 - (q.1 : ℝ)) • R.embed (V (q.2.1, clamp q.2.2)) +
      (q.1 : ℝ) • collarSeg R g₀ g₁ (q.2.1, clamp q.2.2)
  have hsegH_cont : Continuous segH := by
    have hpair : Continuous (fun q : unitInterval × (ℝ × ℝ) => (q.2.1, clamp q.2.2)) :=
      (continuous_fst.comp continuous_snd).prod_mk
        (hclamp_cont.comp (continuous_snd.comp continuous_snd))
    have hVcl : Continuous (fun q : unitInterval × (ℝ × ℝ) => V (q.2.1, clamp q.2.2)) :=
      V.continuous.comp hpair
    have hcol : Continuous (fun q : unitInterval × (ℝ × ℝ) => collarSeg R g₀ g₁ (q.2.1, clamp q.2.2)) := by
      dsimp only [collarSeg]
      have he₀ : Continuous (R.embed ∘ g₀) := R.smooth_embed.continuous.comp hg₀.continuous
      have he₁ : Continuous (R.embed ∘ g₁) := R.smooth_embed.continuous.comp hg₁.continuous
      have hsin : Continuous (fun q : unitInterval × (ℝ × ℝ) =>
          Real.sin (Real.pi / 2 * clamp q.2.2)) :=
        Real.continuous_sin.comp (continuous_const.mul (hclamp_cont.comp (continuous_snd.comp continuous_snd)))
      exact ((continuous_const.sub hsin).smul (he₀.comp (continuous_fst.comp continuous_snd))).add
        (hsin.smul (he₁.comp (continuous_fst.comp continuous_snd)))
    exact ((continuous_const.sub (continuous_subtype_val.comp continuous_fst)).smul
      (R.smooth_embed.continuous.comp hVcl)).add
      ((continuous_subtype_val.comp continuous_fst).smul hcol)
  have hsegH_mem : ∀ q, segH q ∈ Metric.thickening R.eps (Set.range R.embed) := fun ⟨l, t, s⟩ => by
    rw [Metric.mem_thickening_iff]
    refine ⟨R.embed (g₀ t), mem_range_self _, ?_⟩
    rw [dist_eq_norm]
    have h1 : ‖R.embed (V (t, clamp s)) - R.embed (g₀ t)‖ < R.eps := by
      rw [← dist_eq_norm]; exact hVdist t (clamp s) (hclamp_mem s).1 (hclamp_mem s).2
    have h2 : ‖collarSeg R g₀ g₁ (t, clamp s) - R.embed (g₀ t)‖ < R.eps := by
      rw [← dist_eq_norm]; exact lt_of_le_of_lt (dist_collarSeg_le R g₀ g₁ (t, clamp s)) (hd t)
    have hcomb : segH (l, t, s) - R.embed (g₀ t) =
        (1 - (l : ℝ)) • (R.embed (V (t, clamp s)) - R.embed (g₀ t)) +
        (l : ℝ) • (collarSeg R g₀ g₁ (t, clamp s) - R.embed (g₀ t)) := by
      dsimp only [segH]; simp only [smul_sub, sub_smul, one_smul]; abel
    have hl0 : (0 : ℝ) ≤ l := l.2.1
    have hl1 : (l : ℝ) ≤ 1 := l.2.2
    rw [hcomb]
    calc ‖(1 - (l : ℝ)) • (R.embed (V (t, clamp s)) - R.embed (g₀ t)) +
            (l : ℝ) • (collarSeg R g₀ g₁ (t, clamp s) - R.embed (g₀ t))‖
        ≤ ‖(1 - (l : ℝ)) • (R.embed (V (t, clamp s)) - R.embed (g₀ t))‖ +
          ‖(l : ℝ) • (collarSeg R g₀ g₁ (t, clamp s) - R.embed (g₀ t))‖ := norm_add_le _ _
      _ = (1 - (l : ℝ)) * ‖R.embed (V (t, clamp s)) - R.embed (g₀ t)‖ +
          (l : ℝ) * ‖collarSeg R g₀ g₁ (t, clamp s) - R.embed (g₀ t)‖ := by
          rw [norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs,
            abs_of_nonneg (by linarith), abs_of_nonneg hl0]
      _ < (1 - (l : ℝ)) * R.eps + (l : ℝ) * R.eps := by
          rcases eq_or_lt_of_le hl0 with h0 | h0
          · rw [← h0]; linarith
          · rcases eq_or_lt_of_le hl1 with h1' | h1'
            · rw [h1']; linarith
            · exact add_lt_add (mul_lt_mul_of_pos_left h1 (by linarith)) (mul_lt_mul_of_pos_left h2 h0)
      _ = R.eps := by ring
  let H : C(unitInterval × (ℝ × ℝ), X) :=
    ⟨fun q => R.proj (segH q), R.smoothOn_proj.continuousOn.comp_continuous hsegH_cont hsegH_mem⟩
  let Vcl : C(ℝ × ℝ, X) := ⟨fun p => V (p.1, clamp p.2),
    V.continuous.comp (continuous_fst.prod_mk (hclamp_cont.comp continuous_snd))⟩
  let Ccl : C(ℝ × ℝ, X) := ⟨fun p => collarMap R g₀ g₁ (p.1, clamp p.2),
    (collarMap_smooth R hg₀ hg₁ hd).continuous.comp (continuous_fst.prod_mk (hclamp_cont.comp continuous_snd))⟩
  have hhom := strip_homotopy_relBoundaries H Vcl Ccl
    (fun p => by change R.proj _ = _; simp [segH, R.proj_embed, Vcl])
    (fun p => by change R.proj _ = _; simp [segH, collarMap, Ccl])
    (fun l t s => by
      change R.proj _ = R.proj _; congr 1
      dsimp only [segH, collarSeg]; rw [hVper, hg₀per, hg₁per])
    (fun l t => by
      change R.proj (segH (l, t, 0)) = V (t, clamp 0)
      dsimp only [segH]; rw [hclamp0, hV0]
      have hc0 : collarSeg R g₀ g₁ (t, 0) = R.embed (g₀ t) := by simp [collarSeg]
      rw [hc0, ← add_smul, sub_add_cancel, one_smul, R.proj_embed])
    (fun l t => by
      change R.proj (segH (l, t, 1)) = V (t, clamp 1)
      dsimp only [segH]; rw [hclamp1, hV1]
      have hc1 : collarSeg R g₀ g₁ (t, 1) = R.embed (g₁ t) := by
        simp [collarSeg, mul_one, Real.sin_pi_div_two]
      rw [hc1, ← add_smul, sub_add_cancel, one_smul, R.proj_embed])
  have hVeq : stdStripChain Vcl 0 1 = stdStripChain V 0 1 :=
    stdStripChain_congr zero_le_one fun t s hs0 hs1 => by
      change V (t, clamp s) = V (t, s)
      rw [show clamp s = s by simp [clamp, min_eq_right hs1, max_eq_right hs0]]
  have hCeq : stdStripChain Ccl 0 1 =
      stdStripChain ⟨collarMap R g₀ g₁, (collarMap_smooth R hg₀ hg₁ hd).continuous⟩ 0 1 :=
    stdStripChain_congr zero_le_one fun t s hs0 hs1 => by
      change collarMap R g₀ g₁ (t, clamp s) = collarMap R g₀ g₁ (t, s)
      rw [show clamp s = s by simp [clamp, min_eq_right hs1, max_eq_right hs0]]
  rwa [hVeq, hCeq] at hhom

end ImplicitAtlas.Impl.Full.XP.Completion.HamiltonianFloer.TrajCompactEnergyBound.CylinderCollar
end
