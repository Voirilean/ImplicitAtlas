import ImplicitAtlas.Impl.Full.XP.Completion.FredholmAnalysis.HoferGluing.ChoiceIndep.Tube.Ctrl.Anal.EndpointL2
/-! # Uniform bound on the ambient pregluing, before restricting to kernels

Adapted from ChoiceIndep.Tube.Ctrl.Anal.EndpointL2. The two products now
have no kernel condition, so the bound also applies to the change of
the preglued vector coming from the two moving projections.
-/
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

private theorem floerCut_contDiff' : ContDiff ℝ ∞ floerCut :=
  Real.smoothTransition.contDiff.comp (contDiff_id.sub contDiff_const)

private theorem floerCut_eq_zero_of_le_one {s : ℝ} (hs : s ≤ 1) : floerCut s = 0 :=
  Real.smoothTransition.zero_of_nonpos (by linarith)

private theorem floerCut_eq_one_of_two_le {s : ℝ} (hs : 2 ≤ s) : floerCut s = 1 :=
  Real.smoothTransition.one_of_one_le (by linarith)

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

private theorem iteratedDeriv_neg_eq' {f : ℝ → ℝ} (hf : ContDiff ℝ ∞ f) :
    ∀ (n : ℕ) (s : ℝ), iteratedDeriv n (fun x => f (-x)) s = (-1 : ℝ) ^ n * iteratedDeriv n f (-s) := by
  intro n; induction n with
  | zero => intro s; simp only [iteratedDeriv_zero, pow_zero, one_mul]
  | succ n ih =>
    intro s
    rw [iteratedDeriv_succ, show iteratedDeriv n (fun x => f (-x)) =
        fun x => (-1 : ℝ) ^ n * iteratedDeriv n f (-x) from funext ih]
    have hd : HasDerivAt (fun x => (-1 : ℝ) ^ n * iteratedDeriv n f (-x))
        ((-1 : ℝ) ^ n * (deriv (iteratedDeriv n f) (-s) * (-1 : ℝ))) s :=
      (((contDiff_iteratedDeriv_axis hf n).differentiable (by norm_num) (-s)).hasDerivAt.comp s
        (hasDerivAt_id s).neg).const_mul _
    rw [hd.deriv, iteratedDeriv_succ, pow_succ]; ring

/-- Shift-invariant `C^k` derivative bound for `floerCut (· + c)` and `floerCut (-(· - c))`. -/
private theorem exists_floerCut_deriv_bound' (m : ℕ) :
    ∃ M : ℝ, 1 ≤ M ∧
      (∀ c : ℝ, ∀ j ≤ m, ∀ s : ℝ, |iteratedDeriv j (fun x => floerCut (x + c)) s| ≤ M) ∧
      (∀ c : ℝ, ∀ j ≤ m, ∀ s : ℝ, |iteratedDeriv j (fun x => floerCut (-(x - c))) s| ≤ M) := by
  obtain ⟨M₀, hM₀, hbd⟩ := exists_deriv_bound_of_const_outside floerCut_contDiff'
    (R := 3) (cPos := 1) (cNeg := 0)
    (fun s hs => floerCut_eq_one_of_two_le (by linarith))
    (fun s hs => floerCut_eq_zero_of_le_one (by linarith)) m
  refine ⟨max 1 (M₀ + 1), le_max_left _ _, fun c j hj s => ?_, fun c j hj s => ?_⟩
  · rw [iteratedDeriv_add_const_eq' floerCut_contDiff' c j s]
    exact (hbd j hj _).trans (le_trans (by linarith) (le_max_right 1 (M₀ + 1)))
  · have h1 : (fun x : ℝ => floerCut (-(x - c))) = (fun x : ℝ => (fun y => floerCut (y + c)) (-x)) := by
      ext x; congr 1; ring
    rw [h1, iteratedDeriv_neg_eq' (f := fun y => floerCut (y + c))
        (floerCut_contDiff'.comp (contDiff_id.add contDiff_const)) j s,
      iteratedDeriv_add_const_eq' floerCut_contDiff' c j (-s),
      abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul]
    exact (hbd j hj _).trans (le_trans (by linarith) (le_max_right 1 (M₀ + 1)))


private theorem preglue_norm_congr
    {m₁ : FloerModelledDatum T p q k δ} {m₂ : FloerModelledDatum T q r k δ}
    {A₁ A₂ : FloerTube q} {C₁ : FloerCompactStabilization m₁} {C₂ : FloerCompactStabilization m₂}
    {L C_g : ℝ} {F₁ F₂ : FloerTubeDeformFamily m₁ m₂ A₁ A₂ L} (hF : F₁ = F₂)
    (e : (Aux C₁.n × Aux C₂.n) ≃ₗ[ℝ] Aux (C₁.n + C₂.n))
    (x : (Aux C₁.n × m₁.W) × (Aux C₂.n × m₂.W))
    (h : ‖(e.toLinearMap (x.1.1, x.2.1), F₂.transport.entry (F₂.d₁.preglue (x.1.2, x.2.2)))‖ ≤ C_g * ‖x‖) :
    ‖(e.toLinearMap (x.1.1, x.2.1), F₁.transport.entry (F₁.d₁.preglue (x.1.2, x.2.2)))‖ ≤ C_g * ‖x‖ := by
  subst hF; exact h

/-- Uniform `L`-independent norm bound `‖g₁_L x‖ ≤ C_g * ‖x‖` on the pregluing of arbitrary sections. -/
theorem exists_ambient_bound
    (m₁ : FloerModelledDatum T p q k δ) (m₂ : FloerModelledDatum T q r k δ)
    (hm : m₁.stage.path.matches m₂.stage.path)
    (A₁ A₂ : FloerTube q) (C₁ : FloerCompactStabilization m₁) (C₂ : FloerCompactStabilization m₂)
    (S_q : ConstOrbitSetup m₁ A₁) (G : FixedGluingConstants m₁ m₂ A₁ S_q)
    (P : TubeDeformThreshold m₁ m₂ A₁ A₂)
    (Q₁ : EndTailThreshold m₁ A₁) (Q₂ : PosEndTailThreshold m₂ A₁) :
    ∃ C_g : ℝ, 0 < C_g ∧
      ∀ (L : ℝ) (hL_nd : neckDeformMinL P ≤ L)
        (hL_R : (max m₁.R m₂.R : ℝ) ≤ L / 2 - 4)
        (hL_tail : max (max Q₁.N Q₂.N) (G.M_all + 8) ≤ L / 2 - 4)
        (hUq_def : ∀ τ : unitInterval, neckDeformStage P L hL_nd τ ∈ G.V_iso)
        (hUq_t1 : tail1Stage Q₁ (L / 2 - 4)
          (max_le ((le_max_left _ _).trans ((le_max_left _ _).trans hL_tail))
            (by linarith only [hL_tail, G.hM_all_ge, le_max_right (max Q₁.N Q₂.N) (G.M_all + 8)])) ∈ G.V_iso)
        (hUq_t2 : tail2Stage m₁ Q₂ (L / 2 - 4)
          (max_le ((le_max_right _ _).trans ((le_max_left _ _).trans hL_tail))
            (by linarith only [hL_tail, G.hM_all_ge, le_max_right (max Q₁.N Q₂.N) (G.M_all + 8)])) ∈ G.V_iso)
        (qf : QFactoredDeformFamily m₁ m₂ hm A₁ A₂ S_q P L hL_nd
          (fun τ => (G.hV_iso _ (hUq_def τ)).choose))
        (D : GluedSplitData m₁ m₂ hm A₁ A₂ S_q G P Q₁ Q₂ L hL_nd hL_R hL_tail hUq_def hUq_t1 hUq_t2 qf)
        (e : (Aux C₁.n × Aux C₂.n) ≃ₗ[ℝ] Aux (C₁.n + C₂.n)),
        (∀ a₁ a₂ i, e.toLinearMap (a₁, a₂) i = Fin.addCases a₁ a₂ i) →
        ∀ x : (Aux C₁.n × m₁.W) × (Aux C₂.n × m₂.W),
          ‖(e.toLinearMap (x.1.1, x.2.1),
            D.F.transport.entry (D.F.d₁.preglue (x.1.2, x.2.2)))‖ ≤ C_g * ‖x‖ := by
  obtain ⟨M_fc, hMfc, hbd1, hbd2⟩ := exists_floerCut_deriv_bound' k
  let C_g : ℝ := max 1 (axisMultConst k M_fc)
  have hCg_pos : 0 < C_g := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
  refine ⟨C_g, hCg_pos, ?_⟩
  intro L hL_nd hL_R hL_tail hUq_def hUq_t1 hUq_t2 qf D e he x
  refine preglue_norm_congr (C₁ := C₁) (C₂ := C₂) D.F_eq e x ?_
  have hcol := mk_gluedCollarProps m₁ m₂ hm A₁ A₂ S_q G P Q₁ Q₂ L hL_nd hL_R hL_tail hUq_def hUq_t1 hUq_t2 qf
  -- Auxiliary component bound: `‖e (a₁, a₂)‖ ≤ ‖x‖`
  have haux : ‖e.toLinearMap (x.1.1, x.2.1)‖ ≤ C_g * ‖x‖ := by
    have hle : ‖e.toLinearMap (x.1.1, x.2.1)‖ ≤ ‖x‖ := by
      refine (pi_norm_le_iff_of_nonneg (norm_nonneg x)).2 fun i => ?_
      rw [he]
      refine Fin.addCases (fun i₁ => ?_) (fun i₂ => ?_) i
      · simp only [Fin.addCases_left]
        exact (norm_le_pi_norm x.1.1 i₁).trans ((le_max_left _ _).trans (le_max_left _ _))
      · simp only [Fin.addCases_right]
        exact (norm_le_pi_norm x.2.1 i₂).trans ((le_max_left _ _).trans (le_max_right _ _))
    exact hle.trans (le_mul_of_one_le_left (norm_nonneg x) (le_max_left _ _))
  -- Section component bound: `‖entry (preglue (w₁, w₂))‖ = ‖splitW (preglue (w₁, w₂))‖ ≤ axisMultConst k M_fc * ‖x‖`
  have hsec : ‖(renormTubeDeformFamily qf.F₀ D.eW D.eY).transport.entry
      ((renormTubeDeformFamily qf.F₀ D.eW D.eY).d₁.preglue (x.1.2, x.2.2))‖ ≤ C_g * ‖x‖ := by
    change ‖D.eW (qf.F₀.transport.entry (qf.F₀.d₁.preglue (x.1.2, x.2.2)))‖ ≤ C_g * ‖x‖
    rw [D.norm_eW]
    refine Exists.elim (m₁.src.isRealization.exists_rep x.1.2) fun (ξ₁ : PlaneCoord → T.E) hξ₁ => ?_
    refine Exists.elim (m₂.src.isRealization.exists_rep x.2.2) fun (ξ₂ : PlaneCoord → T.E) hξ₂ => ?_
    refine Exists.elim (qf.F₀.d₁.preglue_rep x.1.2 x.2.2 ξ₁ ξ₂ hξ₁ hξ₂) fun ζ hζ_pair => ?_
    have hsp := D.splitW_rep (qf.F₀.d₁.preglue (x.1.2, x.2.2)) ζ hζ_pair.1
    have hsh : qf.F₀.d₁.shift = !₂[0, -L] := qf.F₀.preglue₁.1
    refine Exists.elim (exists_axis_mul_src m₁.src (by linarith : 0 ≤ M_fc)
      (show ContDiff ℝ ∞ (fun s => floerCut (s + L)) from floerCut_contDiff'.comp (contDiff_id.add contDiff_const))
      (R := |L| + 3) (cPos := 1) (cNeg := 0)
      (fun s hs => floerCut_eq_one_of_two_le (by linarith [neg_abs_le L]))
      (fun s hs => floerCut_eq_zero_of_le_one (by linarith [le_abs_self L])) (hbd1 L)) fun mul1 hmul1_p => ?_
    refine Exists.elim (exists_axis_mul_src m₂.src (by linarith : 0 ≤ M_fc)
      (show ContDiff ℝ ∞ (fun s => floerCut (-(s - L))) from floerCut_contDiff'.comp (contDiff_id.sub contDiff_const).neg)
      (R := |L| + 3) (cPos := 0) (cNeg := 1)
      (fun s hs => floerCut_eq_zero_of_le_one (by linarith [le_abs_self L]))
      (fun s hs => floerCut_eq_one_of_two_le (by linarith [neg_abs_le L])) (hbd2 L)) fun mul2 hmul2_p => ?_
    have h1_eq : (D.splitW (qf.F₀.d₁.preglue (x.1.2, x.2.2))).1 = mul1 x.1.2 := by
      refine src_eq_of_ae' m₁.src hsp.1 (hmul1_p.2 x.1.2 ξ₁ hξ₁) ?_
      have hmp := (measurePreserving_add_right volume (L • planeDir 1)).quasiMeasurePreserving.ae hζ_pair.2
      filter_upwards [hmp] with z hz
      have hz1 : (z + L • planeDir 1) 1 = z 1 + L := by simp [planeDir]
      have hvec1 : z + L • planeDir 1 + !₂[0, -L] = z := by ext i; fin_cases i <;> simp [planeDir]
      by_cases hle : z 1 + L ≤ 1
      · rw [floerCut_eq_zero_of_le_one (s := z 1 + L) hle, zero_smul]
        by_cases hneg : z 1 + L ≤ -1
        · rw [floerStep_zero_of_le_neg_one hneg, zero_smul]
        · have hζ0 : ζ (z + L • planeDir 1) = 0 := by
            rw [hz, hsh, hvec1, hz1, floerCut_eq_zero_of_le_one (s := z 1 + L) hle,
              floerCut_eq_zero_of_le_one (s := -(z 1 + L)) (by linarith), zero_smul, zero_smul, add_zero]
          rw [hζ0]; split_ifs <;> simp
      · push_neg at hle
        have hζ1 : ζ (z + L • planeDir 1) = floerCut (z 1 + L) • ξ₁ z := by
          rw [hz, hsh, hvec1, hz1, floerCut_eq_zero_of_le_one (s := -(z 1 + L)) (by linarith),
            zero_smul, add_zero]
        rw [floerStep_one_of_one_le hle.le, one_smul, hζ1]
        split_ifs with hlt
        · exact hcol.hT1_src_id (z + L • planeDir 1) (by rw [hz1]; exact hle.le) hlt _
        · rfl
    have h2_eq : (D.splitW (qf.F₀.d₁.preglue (x.1.2, x.2.2))).2 = mul2 x.2.2 := by
      refine src_eq_of_ae' m₂.src hsp.2 (hmul2_p.2 x.2.2 ξ₂ hξ₂) ?_
      have hmp := (measurePreserving_add_right volume ((-L) • planeDir 1)).quasiMeasurePreserving.ae hζ_pair.2
      filter_upwards [hmp] with z hz
      have hz1 : (z + (-L) • planeDir 1) 1 = z 1 - L := by simp [planeDir]; ring
      have hvec2 : z + (-L) • planeDir 1 - !₂[0, -L] = z := by ext i; fin_cases i <;> simp [planeDir]
      by_cases hge : -1 ≤ z 1 - L
      · rw [floerCut_eq_zero_of_le_one (s := -(z 1 - L)) (by linarith), zero_smul]
        by_cases hpos : 1 ≤ z 1 - L
        · rw [floerStep_one_of_one_le hpos, sub_self, zero_smul]
        · have hζ0 : ζ (z + (-L) • planeDir 1) = 0 := by
            rw [hz, hsh, hvec2, hz1, floerCut_eq_zero_of_le_one (s := z 1 - L) (by linarith),
              floerCut_eq_zero_of_le_one (s := -(z 1 - L)) (by linarith), zero_smul, zero_smul, add_zero]
          rw [hζ0]; split_ifs <;> simp
      · push_neg at hge
        have hζ2 : ζ (z + (-L) • planeDir 1) = floerCut (-(z 1 - L)) • ξ₂ z := by
          rw [hz, hsh, hvec2, hz1, floerCut_eq_zero_of_le_one (s := z 1 - L) (by linarith),
            zero_smul, zero_add]
        rw [floerStep_zero_of_le_neg_one hge.le, sub_zero, one_smul, hζ2]
        split_ifs with hlt
        · exact hcol.hT2_src_id (z + (-L) • planeDir 1) (by rw [hz1]; exact hge.le) hlt _
        · rfl
    refine max_le ?_ ?_
    · rw [h1_eq]
      calc ‖mul1 x.1.2‖ ≤ axisMultConst k M_fc * ‖x.1.2‖ :=
            (mul1.le_opNorm _).trans (mul_le_mul_of_nonneg_right hmul1_p.1 (norm_nonneg _))
        _ ≤ C_g * ‖x‖ := mul_le_mul (le_max_right _ _) ((le_max_right _ _).trans (le_max_left _ _))
            (norm_nonneg _) hCg_pos.le
    · rw [h2_eq]
      calc ‖mul2 x.2.2‖ ≤ axisMultConst k M_fc * ‖x.2.2‖ :=
            (mul2.le_opNorm _).trans (mul_le_mul_of_nonneg_right hmul2_p.1 (norm_nonneg _))
        _ ≤ C_g * ‖x‖ := mul_le_mul (le_max_right _ _) ((le_max_right _ _).trans (le_max_right _ _))
            (norm_nonneg _) hCg_pos.le
  exact max_le haux hsec


end ImplicitAtlas.Impl.Full.XP.Completion.FredholmAnalysis.HoferGluing.Naturality.MapDeform
end
