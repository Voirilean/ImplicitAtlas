import ImplicitAtlas.Impl.Full.XP.Completion.FredholmAnalysis.HoferGluing.ChoiceIndep.StabHom.RightInvTubeOp
import ImplicitAtlas.Impl.Full.XP.Completion.FredholmAnalysis.HoferGluing.ChoiceIndep.StabHom.RightInvDefect
import ImplicitAtlas.Impl.Full.XP.Completion.FredholmAnalysis.HoferGluing.ChoiceIndep.StabHom.RightInvContract

/-!
# Tube Operator Ball Difference Bounds (`StabHom.RightInvContractDiff`)

Packages the local ball tube-operator commutator bounds `diffL_ball_bound` and `diffR_ball_bound`
behind the compact predicate `TubeOpOnBall` so `RightInvContractMain.scaledRightInv` stays lean.
-/

noncomputable section

namespace ImplicitAtlas.Impl.Full.XP.Completion.FredholmAnalysis.HoferGluing.ChoiceIndep.StabHom.RightInvContract

open Filter Topology Set MeasureTheory Metric
open ImplicitAtlas.Full.AN ImplicitAtlas.Full.EL ImplicitAtlas.Full.EL.FamilyDet
open ImplicitAtlas.Impl.Full.XP.Completion.FredholmAnalysis
open ImplicitAtlas.Impl.Full.XP.Completion.FredholmAnalysis.HoferGluing.Preglue
  (contDiff_floerCut)
open ImplicitAtlas.Impl.Full.XP.Completion.FredholmAnalysis.FloerLinearization.Continuity.Norms.TgtTail
  (Ex Dlog coord_dist)
open ImplicitAtlas.Impl.Full.XP.TerminalAnalysis.RecoveredFredholm
open ImplicitAtlas.Impl.Full.XP.TerminalAnalysis.RecoveredFredholm.FloerEndMap
open ImplicitAtlas.Impl.Full.XP.TerminalAnalysis.RecoveredFredholm.FloerConnectionSection.Model
open ImplicitAtlas.Impl.Full.XP.Completion.FredholmAnalysis.HoferGluing.ChoiceIndep.StabHom.RightInvBase
open ImplicitAtlas.Impl.Full.XP.Completion.FredholmAnalysis.HoferGluing.ChoiceIndep.StabHom.RightInvSplit
open ImplicitAtlas.Impl.Full.XP.Completion.FredholmAnalysis.HoferGluing.ChoiceIndep.StabHom.RightInvTarget
open ImplicitAtlas.Impl.Full.XP.Completion.FredholmAnalysis.HoferGluing.ChoiceIndep.StabHom.RightInvTube
open ImplicitAtlas.Impl.Full.XP.Completion.FredholmAnalysis.HoferGluing.ChoiceIndep.StabHom.RightInvTargetOps
open ImplicitAtlas.Impl.Full.XP.Completion.FredholmAnalysis.HoferGluing.ChoiceIndep.StabHom.RightInvGlueSec
open ImplicitAtlas.Impl.Full.XP.Completion.FredholmAnalysis.HoferGluing.ChoiceIndep.StabHom.RightInvTubeOp
open ImplicitAtlas.Impl.Full.XP.Completion.FredholmAnalysis.HoferGluing.ChoiceIndep.StabHom.RightInvDefect
open scoped Manifold ContDiff ENNReal

set_option maxHeartbeats 400000
set_option synthInstance.maxHeartbeats 40000

def TubeOpOnBall {T : FloerTarget} {p q : FloerEnd T} {k : ℕ} {δ : ℝ}
    (m₁ : FloerModelledDatum T p q k δ) (s_ref : ℝ) (A : FloerTube q)
    (τ r_τ ε η_τ : ℝ) : Prop :=
  ∀ (s₀ : ℝ)
    {p_a q_a p_b q_b : FloerEnd T} {δ_a δ_b : ℝ}
    {path_a : FloerCylinderPath T p_a q_a} {map_a : FloerCylinderMap T p_a q_a}
    {small_a : path_a.admissible k δ_a}
    {path_b : FloerCylinderPath T p_b q_b} {map_b : FloerCylinderMap T p_b q_b}
    {small_b : path_b.admissible k δ_b}
    (C_a : FloerConnectionData ⟨T, p_a, q_a, path_a, map_a, k, δ_a, small_a⟩)
    (C_b : FloerConnectionData ⟨T, p_b, q_b, path_b, map_b, k, δ_b, small_b⟩)
    (v_a v_b X : PlaneCoord → Fin A.n → ℝ)
    (ξ_a : FloerAlong ⟨T, p_a, q_a, path_a, map_a, k, δ_a, small_a⟩)
    (η_a : FloerForms ⟨T, p_a, q_a, path_a, map_a, k, δ_a, small_a⟩)
    (ξ_b : FloerAlong ⟨T, p_b, q_b, path_b, map_b, k, δ_b, small_b⟩)
    (η_b : FloerForms ⟨T, p_b, q_b, path_b, map_b, k, δ_b, small_b⟩),
    (∀ y ∈ ball !₂[τ, s₀] (r_τ / 2),
      path_a.H (y 1) = m₁.stage.path.H s_ref ∧ path_a.J (y 1) = m₁.stage.path.J s_ref ∧
      path_b.H (y 1) = m₁.stage.path.H s_ref ∧ path_b.J (y 1) = m₁.stage.path.J s_ref) →
    (∀ y ∈ ball !₂[τ, s₀] (r_τ / 2),
      (FloerCylinderInput.mk T p_a q_a path_a map_a k δ_a small_a).liftMap y = Ex A (y 0) (v_a y) ∧
      (FloerCylinderInput.mk T p_b q_b path_b map_b k δ_b small_b).liftMap y = Ex A (y 0) (v_b y)) →
    ContinuousOn v_a (ball !₂[τ, s₀] (r_τ / 2)) →
    ContinuousOn v_b (ball !₂[τ, s₀] (r_τ / 2)) →
    (∀ i, IsChartSobolev (ball !₂[τ, s₀] (r_τ / 2)) k 2 (fun y => v_a y i)) →
    (∀ i, IsChartSobolev (ball !₂[τ, s₀] (r_τ / 2)) k 2 (fun y => v_b y i)) →
    (∑ i, chartSobolevENorm (ball !₂[τ, s₀] (r_τ / 2)) k 2 (fun y => v_a y i)) ≤ ENNReal.ofReal η_τ →
    (∑ i, chartSobolevENorm (ball !₂[τ, s₀] (r_τ / 2)) k 2 (fun y => v_b y i)) ≤ ENNReal.ofReal η_τ →
    (∀ i, IsChartSobolev (ball !₂[τ, s₀] (r_τ / 4)) k 2 (fun y => X y i)) →
    FloerWeakEquation C_a .trajectory ξ_a η_a →
    FloerWeakEquation C_b .trajectory ξ_b η_b →
    (∀ᵐ y ∂volume.restrict (ball !₂[τ, s₀] (r_τ / 4)),
      Dlog A (y 0) ((FloerCylinderInput.mk T p_a q_a path_a map_a k δ_a small_a).liftMap y) (ξ_a y) = X y) →
    (∀ᵐ y ∂volume.restrict (ball !₂[τ, s₀] (r_τ / 4)),
      Dlog A (y 0) ((FloerCylinderInput.mk T p_b q_b path_b map_b k δ_b small_b).liftMap y) (ξ_b y) = X y) →
    (∑ j, chartSobolevENorm (ball !₂[τ, s₀] (r_τ / 8)) (k - 1) 2 (fun y =>
      (Dlog A (y 0) ((FloerCylinderInput.mk T p_b q_b path_b map_b k δ_b small_b).liftMap y)
          (η_b y (planeDir 1)) -
       Dlog A (y 0) ((FloerCylinderInput.mk T p_a q_a path_a map_a k δ_a small_a).liftMap y)
          (η_a y (planeDir 1))) j)) ≤
      ENNReal.ofReal ε * ∑ i, chartSobolevENorm (ball !₂[τ, s₀] (r_τ / 4)) k 2 (fun y => X y i)

lemma exists_tubeOp_radius {T : FloerTarget} {p q : FloerEnd T} {k : ℕ} {δ : ℝ}
    {m₁ : FloerModelledDatum T p q k δ} (hk6 : 6 ≤ k)
    (C_m1 : FloerConnectionData m₁.stage.includeData.1.raw) (s_ref : ℝ) (A : FloerTube q)
    (τ : ℝ) :
    ∃ r_τ : ℝ, 0 < r_τ ∧ r_τ ≤ 1 / 4 ∧
      ∀ {ε : ℝ}, 0 < ε → ∃ η_τ : ℝ, 0 < η_τ ∧ TubeOpOnBall m₁ s_ref A τ r_τ ε η_τ := by
  obtain ⟨r_τ, hr_pos, hr_le, hε_fn⟩ :=
    exists_tubeOp_ball_bound hk6 C_m1 s_ref A τ (by norm_num : (0 : ℝ) < 1 / 4)
  refine ⟨r_τ, hr_pos, hr_le, fun hε => ?_⟩
  obtain ⟨η_τ, hη_pos, _, hbd⟩ := hε_fn hε
  refine ⟨η_τ, hη_pos, ?_⟩
  intro s₀ p_a q_a p_b q_b δ_a δ_b path_a map_a small_a path_b map_b small_b
    C_a C_b v_a v_b X ξ_a η_a ξ_b η_b hHJ hEx hc_a hc_b hs_a hs_b hn_a hn_b hX hw_a hw_b hd_a hd_b
  exact (hbd s₀ C_a C_b v_a v_b X ξ_a η_a ξ_b η_b hHJ hEx hc_a hc_b hs_a hs_b hn_a hn_b hX hw_a hw_b hd_a hd_b).2

lemma diffL_ball_bound {T : FloerTarget} {p q r : FloerEnd T} {k : ℕ} {δ : ℝ}
    {m₁ : FloerModelledDatum T p q k δ} {m₂ : FloerModelledDatum T q r k δ}
    {A : FloerTube q} {C₁ : FloerCompactStabilization m₁} {C₂ : FloerCompactStabilization m₂}
    {L : ℝ} {d : FloerGluingDiagram m₁ m₂}
    {L₃ : Aux (C₁.n + C₂.n) →ₗ[ℝ] d.glued.Y}
    {Q_L : d.glued.Y →L[ℝ] Aux (C₁.n + C₂.n) × d.glued.W}
    {ts : TargetSplitData d A L}
    {R₁ : m₁.Y →L[ℝ] Aux C₁.n × m₁.W} {R₂ : m₂.Y →L[ℝ] Aux C₂.n × m₂.W}
    {C_m1 : FloerConnectionData m₁.stage.includeData.1.raw}
    {C_m2 : FloerConnectionData m₂.stage.includeData.1.raw}
    {C_gl : FloerConnectionData d.glued.stage.includeData.1.raw}
    {y : d.glued.Y}
    (dd : DefectDecomp d A L L₃ Q_L ts R₁ R₂ C_m1 C_m2 C_gl y)
    {ρ : ℝ} (htube : HalfNeckTubeProp d A L ρ)
    {s_ref : ℝ} (hs_ref_eq : m₁.stage.path.H s_ref = q.H ∧ m₁.stage.path.J s_ref = m₁.stage.path.minus)
    {M_cut : ℝ} (hMcut_nn : 0 ≤ M_cut)
    (hMcut : ∀ j ≤ k, ∀ s : ℝ, |iteratedDeriv j floerCut s| ≤ M_cut)
    {τ s₀ r_τ ε η_τ : ℝ} (hr_pos : 0 < r_τ) (hr_le : r_τ ≤ 1 / 4) (hs₀ : |s₀| ≤ L / 2 - 1)
    (h_op : TubeOpOnBall m₁ s_ref A τ r_τ ε η_τ)
    {v₁ vL : PlaneCoord → Fin A.n → ℝ}
    (hEx : ∀ z ∈ ball !₂[τ, s₀] (r_τ / 2),
      (shiftInput m₁.stage.includeData.1.raw (-L)).liftMap z = Ex A (z 0) (v₁ z) ∧
      d.glued.stage.includeData.1.raw.liftMap z = Ex A (z 0) (vL z))
    (hcv₁ : ContinuousOn v₁ (ball !₂[τ, s₀] (r_τ / 2)))
    (hcvL : ContinuousOn vL (ball !₂[τ, s₀] (r_τ / 2)))
    (hsv₁ : ∀ i, IsChartSobolev (ball !₂[τ, s₀] (r_τ / 2)) k 2 (fun z => v₁ z i))
    (hsvL : ∀ i, IsChartSobolev (ball !₂[τ, s₀] (r_τ / 2)) k 2 (fun z => vL z i))
    (hnv₁ : (∑ i, chartSobolevENorm (ball !₂[τ, s₀] (r_τ / 2)) k 2 (fun z => v₁ z i)) ≤ ENNReal.ofReal η_τ)
    (hnvL : (∑ i, chartSobolevENorm (ball !₂[τ, s₀] (r_τ / 2)) k 2 (fun z => vL z i)) ≤ ENNReal.ofReal η_τ)
    (hX_sob : ∀ i, IsChartSobolev (ball !₂[τ, s₀] (r_τ / 4)) k 2
      (fun z => m₁.stage.includeData.1.raw.tubeExpr false A dd.ξ₁ !₂[z 0, L - z 1] i)) :
    (∑ j : Fin A.n, chartSobolevENorm (ball !₂[τ, s₀] (r_τ / 8)) (k - 1) 2 (fun z =>
      (Dlog A (z 0) (d.glued.stage.includeData.1.raw.liftMap z) (dd.η_opL z (planeDir 1)) -
       Dlog A (z 0) ((shiftInput m₁.stage.includeData.1.raw (-L)).liftMap z) (dd.η₁_cut z (planeDir 1))) j)) ≤
    ENNReal.ofReal ε * ENNReal.ofReal (((k : ℝ) + 1) * (2 : ℝ) ^ k * M_cut) *
      ∑ i : Fin A.n, chartSobolevENorm (ball !₂[τ, s₀] (r_τ / 4)) k 2
        (fun z => m₁.stage.includeData.1.raw.tubeExpr false A dd.ξ₁ !₂[z 0, L - z 1] i) := by
  let g₁ : PlaneCoord → Fin A.n → ℝ := m₁.stage.includeData.1.raw.tubeExpr false A dd.ξ₁
  let X : PlaneCoord → Fin A.n → ℝ := fun z => floerCut (z 1 + L / 2) • g₁ !₂[z 0, L - z 1]
  have hX_mult : ∀ i : Fin A.n, IsChartSobolev (ball !₂[τ, s₀] (r_τ / 4)) k 2 (fun z => X z i) ∧
      chartSobolevENorm (ball !₂[τ, s₀] (r_τ / 4)) k 2 (fun z => X z i) ≤
        ENNReal.ofReal (((k : ℝ) + 1) * (2 : ℝ) ^ k * M_cut) *
          chartSobolevENorm (ball !₂[τ, s₀] (r_τ / 4)) k 2 (fun z => g₁ !₂[z 0, L - z 1] i) := fun i =>
    chartSobolevENorm_mul_axial_le isOpen_ball
      (contDiff_floerCut.comp (contDiff_id.add contDiff_const)) hMcut_nn
      (fun j hj t => by
        change |iteratedDeriv j (fun s : ℝ => floerCut (s + L / 2)) t| ≤ M_cut
        rw [iteratedDeriv_comp_add_const floerCut (L / 2)]; exact hMcut j hj (t + L / 2))
      (hX_sob i)
  have hball_half : ∀ z ∈ ball !₂[τ, s₀] (r_τ / 2), |z 1| < L / 2 := fun z hz => by
    have h1 : |z 1 - s₀| < r_τ / 2 := by
      simpa [Real.dist_eq] using (coord_dist z !₂[τ, s₀] 1).trans_lt (mem_ball.1 hz)
    have : r_τ / 2 ≤ 1 / 8 := by linarith
    rw [abs_lt]; constructor <;> linarith [(abs_lt.1 h1).1, (abs_lt.1 h1).2, (abs_le.1 hs₀).1, (abs_le.1 hs₀).2]
  have hop := h_op s₀ (shiftConn C_m1 (-L)) C_gl v₁ vL X
    (fun z => floerCut (z 1 + L / 2) • dd.ξ₁ (z + !₂[0, -L])) dd.η₁_cut
    (glueSecLeft d A L dd.ξ₁) dd.η_opL
    (fun z hz => by
      have habs : |z 1| ≤ L / 2 + 2 := by linarith [hball_half z hz]
      exact ⟨(htube.HJ1 (z 1) habs).1.trans hs_ref_eq.1.symm,
        (htube.HJ1 (z 1) habs).2.trans hs_ref_eq.2.symm,
        (htube.HJL (z 1) habs).1.trans hs_ref_eq.1.symm,
        (htube.HJL (z 1) habs).2.trans hs_ref_eq.2.symm⟩)
    hEx hcv₁ hcvL hsv₁ hsvL hnv₁ hnvL (fun i => (hX_mult i).1) dd.weak_cut1 dd.weak_opL
    (by
      filter_upwards [ae_restrict_mem isOpen_ball.measurableSet] with z hz
      have hz2 : z ∈ ball !₂[τ, s₀] (r_τ / 2) := ball_subset_ball (by linarith) hz
      have h := dd.dlog_cutL z (hball_half z hz2)
      have hpt2 : z + !₂[0, -L] = reflectAt false !₂[z 0, L - z 1] := by
        ext i; fin_cases i <;> simp [reflectAt, planeDir] <;> ring
      refine h.trans ?_
      congr 1
      have h0 : (!₂[z 0, L - z 1] : PlaneCoord) 0 = z 0 := by simp
      unfold g₁ FloerCylinderInput.tubeExpr
      rw [hpt2, FloerLinearization.Continuity.Norms.TgtTail.outward_refl, h0]
      rfl)
    (by
      filter_upwards [ae_restrict_mem isOpen_ball.measurableSet] with z hz
      have hz2 : z ∈ ball !₂[τ, s₀] (r_τ / 2) := ball_subset_ball (by linarith) hz
      have h := dd.dlog_secL z (hball_half z hz2)
      have hpt2 : z + !₂[0, -L] = reflectAt false !₂[z 0, L - z 1] := by
        ext i; fin_cases i <;> simp [reflectAt, planeDir] <;> ring
      refine h.trans ?_
      congr 1
      have h0 : (!₂[z 0, L - z 1] : PlaneCoord) 0 = z 0 := by simp
      unfold g₁ FloerCylinderInput.tubeExpr
      rw [hpt2, FloerLinearization.Continuity.Norms.TgtTail.outward_refl, h0]
      rfl)
  refine hop.trans ?_
  rw [mul_assoc]
  refine mul_le_mul_left' ?_ _
  rw [Finset.mul_sum]
  exact Finset.sum_le_sum fun i _ => (hX_mult i).2

lemma diffR_ball_bound {T : FloerTarget} {p q r : FloerEnd T} {k : ℕ} {δ : ℝ}
    {m₁ : FloerModelledDatum T p q k δ} {m₂ : FloerModelledDatum T q r k δ}
    {A : FloerTube q} {C₁ : FloerCompactStabilization m₁} {C₂ : FloerCompactStabilization m₂}
    {L : ℝ} {d : FloerGluingDiagram m₁ m₂}
    {L₃ : Aux (C₁.n + C₂.n) →ₗ[ℝ] d.glued.Y}
    {Q_L : d.glued.Y →L[ℝ] Aux (C₁.n + C₂.n) × d.glued.W}
    {ts : TargetSplitData d A L}
    {R₁ : m₁.Y →L[ℝ] Aux C₁.n × m₁.W} {R₂ : m₂.Y →L[ℝ] Aux C₂.n × m₂.W}
    {C_m1 : FloerConnectionData m₁.stage.includeData.1.raw}
    {C_m2 : FloerConnectionData m₂.stage.includeData.1.raw}
    {C_gl : FloerConnectionData d.glued.stage.includeData.1.raw}
    {y : d.glued.Y}
    (dd : DefectDecomp d A L L₃ Q_L ts R₁ R₂ C_m1 C_m2 C_gl y)
    {ρ : ℝ} (htube : HalfNeckTubeProp d A L ρ)
    {s_ref : ℝ} (hs_ref_eq : m₁.stage.path.H s_ref = q.H ∧ m₁.stage.path.J s_ref = m₁.stage.path.minus)
    {M_cut : ℝ} (hMcut_nn : 0 ≤ M_cut)
    (hMcut : ∀ j ≤ k, ∀ s : ℝ, |iteratedDeriv j floerCut s| ≤ M_cut)
    {τ s₀ r_τ ε η_τ : ℝ} (hr_pos : 0 < r_τ) (hr_le : r_τ ≤ 1 / 4) (hs₀ : |s₀| ≤ L / 2 - 1)
    (h_op : TubeOpOnBall m₁ s_ref A τ r_τ ε η_τ)
    {v₂ vL : PlaneCoord → Fin A.n → ℝ}
    (hEx : ∀ z ∈ ball !₂[τ, s₀] (r_τ / 2),
      (shiftInput m₂.stage.includeData.1.raw L).liftMap z = Ex A (z 0) (v₂ z) ∧
      d.glued.stage.includeData.1.raw.liftMap z = Ex A (z 0) (vL z))
    (hcv₂ : ContinuousOn v₂ (ball !₂[τ, s₀] (r_τ / 2)))
    (hcvL : ContinuousOn vL (ball !₂[τ, s₀] (r_τ / 2)))
    (hsv₂ : ∀ i, IsChartSobolev (ball !₂[τ, s₀] (r_τ / 2)) k 2 (fun z => v₂ z i))
    (hsvL : ∀ i, IsChartSobolev (ball !₂[τ, s₀] (r_τ / 2)) k 2 (fun z => vL z i))
    (hnv₂ : (∑ i, chartSobolevENorm (ball !₂[τ, s₀] (r_τ / 2)) k 2 (fun z => v₂ z i)) ≤ ENNReal.ofReal η_τ)
    (hnvL : (∑ i, chartSobolevENorm (ball !₂[τ, s₀] (r_τ / 2)) k 2 (fun z => vL z i)) ≤ ENNReal.ofReal η_τ)
    (hX_sob : ∀ i, IsChartSobolev (ball !₂[τ, s₀] (r_τ / 4)) k 2
      (fun z => m₂.stage.includeData.1.raw.tubeExpr true A dd.ξ₂ !₂[z 0, z 1 + L] i)) :
    (∑ j : Fin A.n, chartSobolevENorm (ball !₂[τ, s₀] (r_τ / 8)) (k - 1) 2 (fun z =>
      (Dlog A (z 0) (d.glued.stage.includeData.1.raw.liftMap z) (dd.η_opR z (planeDir 1)) -
       Dlog A (z 0) ((shiftInput m₂.stage.includeData.1.raw L).liftMap z) (dd.η₂_cut z (planeDir 1))) j)) ≤
    ENNReal.ofReal ε * ENNReal.ofReal (((k : ℝ) + 1) * (2 : ℝ) ^ k * M_cut) *
      ∑ i : Fin A.n, chartSobolevENorm (ball !₂[τ, s₀] (r_τ / 4)) k 2
        (fun z => m₂.stage.includeData.1.raw.tubeExpr true A dd.ξ₂ !₂[z 0, z 1 + L] i) := by
  let g₂ : PlaneCoord → Fin A.n → ℝ := m₂.stage.includeData.1.raw.tubeExpr true A dd.ξ₂
  let X : PlaneCoord → Fin A.n → ℝ := fun z => floerCut (-(z 1) + L / 2) • g₂ !₂[z 0, z 1 + L]
  have hX_mult : ∀ i : Fin A.n, IsChartSobolev (ball !₂[τ, s₀] (r_τ / 4)) k 2 (fun z => X z i) ∧
      chartSobolevENorm (ball !₂[τ, s₀] (r_τ / 4)) k 2 (fun z => X z i) ≤
        ENNReal.ofReal (((k : ℝ) + 1) * (2 : ℝ) ^ k * M_cut) *
          chartSobolevENorm (ball !₂[τ, s₀] (r_τ / 4)) k 2 (fun z => g₂ !₂[z 0, z 1 + L] i) := fun i =>
    chartSobolevENorm_mul_axial_le isOpen_ball
      (contDiff_floerCut.comp (contDiff_id.neg.add contDiff_const)) hMcut_nn
      (fun j hj t => by
        change |iteratedDeriv j (fun s : ℝ => floerCut (-s + L / 2)) t| ≤ M_cut
        have hfn : (fun s : ℝ => floerCut (-s + L / 2)) = fun s => floerCut (L / 2 - s) := by
          funext s; ring_nf
        rw [hfn, abs_iteratedDeriv_comp_const_sub]; exact hMcut j hj (L / 2 - t))
      (hX_sob i)
  have hball_half : ∀ z ∈ ball !₂[τ, s₀] (r_τ / 2), |z 1| < L / 2 := fun z hz => by
    have h1 : |z 1 - s₀| < r_τ / 2 := by
      simpa [Real.dist_eq] using (coord_dist z !₂[τ, s₀] 1).trans_lt (mem_ball.1 hz)
    have : r_τ / 2 ≤ 1 / 8 := by linarith
    rw [abs_lt]; constructor <;> linarith [(abs_lt.1 h1).1, (abs_lt.1 h1).2, (abs_le.1 hs₀).1, (abs_le.1 hs₀).2]
  have hop := h_op s₀ (shiftConn C_m2 L) C_gl v₂ vL X
    (fun z => floerCut (-(z 1) + L / 2) • dd.ξ₂ (z + !₂[0, L])) dd.η₂_cut
    (glueSecRight d A L dd.ξ₂) dd.η_opR
    (fun z hz => by
      have habs : |z 1| ≤ L / 2 + 2 := by linarith [hball_half z hz]
      exact ⟨(htube.HJ2 (z 1) habs).1.trans hs_ref_eq.1.symm,
        (htube.HJ2 (z 1) habs).2.trans hs_ref_eq.2.symm,
        (htube.HJL (z 1) habs).1.trans hs_ref_eq.1.symm,
        (htube.HJL (z 1) habs).2.trans hs_ref_eq.2.symm⟩)
    hEx hcv₂ hcvL hsv₂ hsvL hnv₂ hnvL (fun i => (hX_mult i).1) dd.weak_cut2 dd.weak_opR
    (by
      filter_upwards [ae_restrict_mem isOpen_ball.measurableSet] with z hz
      have hz2 : z ∈ ball !₂[τ, s₀] (r_τ / 2) := ball_subset_ball (by linarith) hz
      have h := dd.dlog_cutR z (hball_half z hz2)
      have hpt2 : z + !₂[0, L] = !₂[z 0, z 1 + L] := by ext i; fin_cases i <;> simp
      refine h.trans ?_
      congr 1
      have h0 : (!₂[z 0, z 1 + L] : PlaneCoord) 0 = z 0 := by simp
      unfold g₂ FloerCylinderInput.tubeExpr
      rw [hpt2, reflectAt_true, h0]
      rfl)
    (by
      filter_upwards [ae_restrict_mem isOpen_ball.measurableSet] with z hz
      have hz2 : z ∈ ball !₂[τ, s₀] (r_τ / 2) := ball_subset_ball (by linarith) hz
      have h := dd.dlog_secR z (hball_half z hz2)
      have hpt2 : z + !₂[0, L] = !₂[z 0, z 1 + L] := by ext i; fin_cases i <;> simp
      refine h.trans ?_
      congr 1
      have h0 : (!₂[z 0, z 1 + L] : PlaneCoord) 0 = z 0 := by simp
      unfold g₂ FloerCylinderInput.tubeExpr
      rw [hpt2, reflectAt_true, h0]
      rfl)
  refine hop.trans ?_
  rw [mul_assoc]
  refine mul_le_mul_left' ?_ _
  rw [Finset.mul_sum]
  exact Finset.sum_le_sum fun i _ => (hX_mult i).2

end ImplicitAtlas.Impl.Full.XP.Completion.FredholmAnalysis.HoferGluing.ChoiceIndep.StabHom.RightInvContract

end
