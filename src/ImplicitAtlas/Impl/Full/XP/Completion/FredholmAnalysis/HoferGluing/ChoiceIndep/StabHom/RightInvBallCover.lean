import ImplicitAtlas.Impl.Full.XP.Completion.FredholmAnalysis.HoferGluing.ChoiceIndep.StabHom.RightInvTubeDecay

/-!
# Finite Ball-Cover and Weighted Tail Summation (`StabHom.RightInvBallCover`)

Pure Sobolev / measure-theoretic infrastructure for the right-inverse contraction:
1. `sq_sum_fin_le_ennreal`: Cauchy–Schwarz `(∑ i, a i)^2 ≤ card ι * ∑ i, (a i)^2` in `ℝ≥0∞`.
2. `enorm_reflect1_shift_ball`: `W^{m,2}` invariance under `w ↦ !₂[w 0, c - w 1]` on balls.
3. `box_enorm_le_exp_tail_pub`: exponential `W^{m,2}` bound on a bounded box from `IsFloerTail`.
4. `ball_cover_Icc_zero_one`: finite cover `S_τ` of `[0, 1]` with uniform axial step `h_step`
   and uniform overlap multiplicity `K_ov`, independent of `L` and `ε`.
5. `tail_weighted_ball_sum_le` & `tail_weighted_ball_sum_refl_le`: weighted `W^{k,2}` ball-sum
   bounds in terms of `floerTailNorm k δ N g`.
6. `floerTailNorm_sq_le_ball_sum`: bounds `floerTailNorm m δ N f ^ 2` by the weighted sum over
   the covering balls `ball !₂[τ, w_m] (r τ / 8)`.
-/

noncomputable section

namespace ImplicitAtlas.Impl.Full.XP.Completion.FredholmAnalysis.HoferGluing.ChoiceIndep.StabHom.RightInvBallCover

open Filter Topology Set MeasureTheory Metric
open ImplicitAtlas.Full.AN ImplicitAtlas.Full.EL
open ImplicitAtlas.Impl.Full.XP.Completion.FredholmAnalysis
open ImplicitAtlas.Impl.Full.XP.Completion.FredholmAnalysis.FloerLinearization.Continuity.Norms.TgtTail
  (refl_sob refl_iso coord_dist sob_of_jets jets_sq_le enorm_ne_top sq_sum_le)
open ImplicitAtlas.Impl.Full.XP.Completion.FredholmAnalysis.FloerLinearization.Continuity.Operator.Tail
  (sob_shift enorm_shift two_exp2)
open ImplicitAtlas.Impl.Full.XP.TerminalAnalysis.RecoveredFredholm
open ImplicitAtlas.Impl.Full.XP.TerminalAnalysis.RecoveredFredholm.FloerEndMap
open ImplicitAtlas.Impl.Full.XP.TerminalAnalysis.RecoveredFredholm.FloerConnectionSection.Model
open ImplicitAtlas.Impl.Full.XP.Completion.FredholmAnalysis.HoferGluing.ChoiceIndep.StabHom.RightInvTubeDecay
open scoped ENNReal

set_option maxHeartbeats 2000000
set_option synthInstance.maxHeartbeats 120000

/-! ### 1. Elementary `ℝ≥0∞` Cauchy–Schwarz and box geometry -/

section Elem

theorem sq_sum_fin_le_ennreal {ι : Type*} [Fintype ι] (a : ι → ℝ≥0∞) :
    (∑ i : ι, a i) ^ 2 ≤ (Fintype.card ι : ℝ≥0∞) * ∑ i : ι, a i ^ 2 := by
  by_cases htop : ∃ i : ι, a i = ⊤
  · obtain ⟨i₀, hi₀⟩ := htop
    have hcard : (Fintype.card ι : ℝ≥0∞) ≠ 0 := by
      exact_mod_cast (Fintype.card_pos_iff.2 ⟨i₀⟩).ne'
    have hsum : ∑ i : ι, a i ^ 2 = ⊤ :=
      top_unique ((le_of_eq (by rw [hi₀, ENNReal.top_pow (by norm_num : 0 < 2)] :
        (⊤ : ℝ≥0∞) = a i₀ ^ 2)).trans
        (Finset.single_le_sum (f := fun i : ι => a i ^ 2) (fun _ _ => zero_le _) (Finset.mem_univ i₀)))
    rw [hsum, ENNReal.mul_top hcard]
    exact le_top
  · push_neg at htop
    have hreal : (∑ i : ι, (a i).toReal) ^ 2 ≤ (Fintype.card ι : ℝ) * ∑ i : ι, (a i).toReal ^ 2 := by
      have hcs := sq_sum_le_card_mul_sum_sq (s := Finset.univ) (f := fun i : ι => (a i).toReal)
      simpa [Finset.card_univ] using hcs
    have h1 : (∑ i : ι, a i) ^ 2 = ENNReal.ofReal ((∑ i : ι, (a i).toReal) ^ 2) := by
      rw [ENNReal.ofReal_pow (Finset.sum_nonneg fun _ _ => ENNReal.toReal_nonneg),
        ENNReal.ofReal_sum_of_nonneg (fun _ _ => ENNReal.toReal_nonneg)]
      congr 1
      refine Finset.sum_congr rfl fun i _ => (ENNReal.ofReal_toReal (htop i)).symm
    have h2 : (Fintype.card ι : ℝ≥0∞) * ∑ i : ι, a i ^ 2 =
        ENNReal.ofReal ((Fintype.card ι : ℝ) * ∑ i : ι, (a i).toReal ^ 2) := by
      rw [ENNReal.ofReal_mul (Nat.cast_nonneg _), ENNReal.ofReal_natCast,
        ENNReal.ofReal_sum_of_nonneg (fun _ _ => sq_nonneg _)]
      congr 1
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [ENNReal.ofReal_pow ENNReal.toReal_nonneg, ENNReal.ofReal_toReal (htop i)]
    rw [h1, h2]
    exact ENNReal.ofReal_le_ofReal hreal

theorem isOpen_box_pub (a b c d : ℝ) : IsOpen (Tube.box a b c d) := by
  have c0 : Continuous fun y : PlaneCoord => y 0 :=
    (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).continuous
  have c1 : Continuous fun y : PlaneCoord => y 1 :=
    (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).continuous
  exact ((isOpen_lt continuous_const c0).inter (isOpen_lt c0 continuous_const)).inter
    ((isOpen_lt continuous_const c1).inter (isOpen_lt c1 continuous_const))

theorem isCompact_closure_box_pub (a b c d : ℝ) : IsCompact (closure (Tube.box a b c d)) := by
  let e : PlaneCoord ≃L[ℝ] (ℝ × ℝ) :=
    { toFun := fun y => (y 0, y 1)
      invFun := fun z => z.1 • planeDir 0 + z.2 • planeDir 1
      left_inv := fun y => by ext i; fin_cases i <;> simp [planeDir]
      right_inv := fun z => by ext <;> simp [planeDir]
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl
      continuous_toFun := (EuclideanSpace.proj (0 : Fin 2)).continuous.prod_mk
        (EuclideanSpace.proj (1 : Fin 2)).continuous
      continuous_invFun := (continuous_fst.smul continuous_const).add
        (continuous_snd.smul continuous_const) }
  have hK : IsCompact (e.symm '' (Icc a b ×ˢ Icc c d)) :=
    (isCompact_Icc.prod isCompact_Icc).image e.symm.continuous
  have hK_eq : e.symm '' (Icc a b ×ˢ Icc c d) =
      {y : PlaneCoord | y 0 ∈ Icc a b ∧ y 1 ∈ Icc c d} := by
    ext y
    constructor
    · rintro ⟨z, hz, rfl⟩
      have h0 : e.symm z 0 = z.1 := congrArg Prod.fst (e.right_inv z)
      have h1 : e.symm z 1 = z.2 := congrArg Prod.snd (e.right_inv z)
      exact ⟨h0.symm ▸ hz.1, h1.symm ▸ hz.2⟩
    · intro hy
      exact ⟨(y 0, y 1), hy, e.left_inv y⟩
  have hK_closed : IsClosed (e.symm '' (Icc a b ×ˢ Icc c d)) := by
    rw [hK_eq]
    exact (isClosed_Icc.preimage (EuclideanSpace.proj (0 : Fin 2)).continuous).inter
      (isClosed_Icc.preimage (EuclideanSpace.proj (1 : Fin 2)).continuous)
  refine hK.of_isClosed_subset isClosed_closure (closure_minimal (fun y hy => ?_) hK_closed)
  exact ⟨(y 0, y 1), ⟨⟨hy.1.1.le, hy.1.2.le⟩, ⟨hy.2.1.le, hy.2.2.le⟩⟩, e.left_inv y⟩

private lemma reflect1_shift_preimage_ball (τ w₀ c r : ℝ) :
    (fun w : PlaneCoord => reflectAt false w + !₂[0, c]) ⁻¹' ball !₂[τ, c - w₀] r =
      ball !₂[τ, w₀] r := by
  ext w
  simp only [mem_preimage, mem_ball, dist_eq_norm, EuclideanSpace.norm_eq, Fin.sum_univ_two,
    Real.norm_eq_abs, sq_abs]
  have h0 : (reflectAt false w + !₂[0, c] - !₂[τ, c - w₀]) 0 = (w - !₂[τ, w₀]) 0 := by
    simp [reflectAt, planeDir]
  have h1 : (reflectAt false w + !₂[0, c] - !₂[τ, c - w₀]) 1 = -((w - !₂[τ, w₀]) 1) := by
    simp [reflectAt, planeDir]; ring
  rw [h0, h1, neg_sq]

/-- `W^{m,2}` invariance under `w ↦ !₂[w 0, c - w 1]` on a ball `ball !₂[τ, w₀] r`. -/
theorem enorm_reflect1_shift_ball {m : ℕ} (τ w₀ c r : ℝ) {g : PlaneCoord → ℝ}
    (hg : IsChartSobolev (ball !₂[τ, c - w₀] r) m 2 g) :
    IsChartSobolev (ball !₂[τ, w₀] r) m 2 (fun w => g !₂[w 0, c - w 1]) ∧
    chartSobolevENorm (ball !₂[τ, w₀] r) m 2 (fun w => g !₂[w 0, c - w 1]) =
      chartSobolevENorm (ball !₂[τ, c - w₀] r) m 2 g := by
  have hsh := sob_shift (m := m) isOpen_ball !₂[0, c] hg
  have hpre_sh : (fun y : PlaneCoord => y + !₂[0, c]) ⁻¹' ball !₂[τ, c - w₀] r =
      ball !₂[τ, -w₀] r := by
    ext y
    simp only [mem_preimage, mem_ball, dist_eq_norm]
    have : y + !₂[0, c] - !₂[τ, c - w₀] = y - !₂[τ, -w₀] := by
      ext i; fin_cases i <;> simp <;> ring
    rw [this]
  rw [hpre_sh] at hsh
  have hmap1 : ∀ w ∈ ball !₂[τ, w₀] r, reflectAt false w ∈ ball !₂[τ, -w₀] r := by
    intro w hw
    rw [mem_ball, dist_eq_norm, EuclideanSpace.norm_eq] at hw ⊢
    simp only [Fin.sum_univ_two, Real.norm_eq_abs, sq_abs] at hw ⊢
    have h0 : (reflectAt false w - !₂[τ, -w₀]) 0 = (w - !₂[τ, w₀]) 0 := by
      simp [reflectAt, planeDir]
    have h1 : (reflectAt false w - !₂[τ, -w₀]) 1 = -((w - !₂[τ, w₀]) 1) := by
      simp [reflectAt, planeDir]; ring
    rw [h0, h1, neg_sq]; exact hw
  have hmap2 : ∀ w ∈ ball !₂[τ, -w₀] r, reflectAt false w ∈ ball !₂[τ, w₀] r := by
    intro w hw
    rw [mem_ball, dist_eq_norm, EuclideanSpace.norm_eq] at hw ⊢
    simp only [Fin.sum_univ_two, Real.norm_eq_abs, sq_abs] at hw ⊢
    have h0 : (reflectAt false w - !₂[τ, w₀]) 0 = (w - !₂[τ, -w₀]) 0 := by
      simp [reflectAt, planeDir]
    have h1 : (reflectAt false w - !₂[τ, w₀]) 1 = -((w - !₂[τ, -w₀]) 1) := by
      simp [reflectAt, planeDir]; ring
    rw [h0, h1, neg_sq]; exact hw
  obtain ⟨href_sob, href_le⟩ := refl_sob false isOpen_ball isOpen_ball hmap1 hsh
  have hpt : (fun w : PlaneCoord => g (reflectAt false w + !₂[0, c])) =
      fun w => g !₂[w 0, c - w 1] := by
    funext w
    congr 1
    ext i; fin_cases i <;> simp [reflectAt, planeDir] <;> ring
  rw [hpt] at href_sob href_le
  have href_ge : chartSobolevENorm (ball !₂[τ, -w₀] r) m 2 (fun y => g (y + !₂[0, c])) ≤
      chartSobolevENorm (ball !₂[τ, w₀] r) m 2 (fun w => g !₂[w 0, c - w 1]) := by
    have hback := (refl_sob false isOpen_ball isOpen_ball hmap2 href_sob).2
    have hcomp : (fun y : PlaneCoord => g !₂[reflectAt false y 0, c - reflectAt false y 1]) =
        fun y => g (y + !₂[0, c]) := by
      funext y; congr 1; ext i; fin_cases i <;> simp [reflectAt, planeDir] <;> ring
    simpa [hcomp] using hback
  refine ⟨href_sob, ?_⟩
  have he1 : chartSobolevENorm (ball !₂[τ, w₀] r) m 2 (fun w => g !₂[w 0, c - w 1]) =
      chartSobolevENorm (ball !₂[τ, -w₀] r) m 2 (fun y => g (y + !₂[0, c])) :=
    le_antisymm href_le href_ge
  have he2 : chartSobolevENorm (ball !₂[τ, -w₀] r) m 2 (fun y => g (y + !₂[0, c])) =
      chartSobolevENorm (ball !₂[τ, c - w₀] r) m 2 g := by
    refine le_antisymm ?_ ?_
    · rw [← hpre_sh]
      exact enorm_shift isOpen_ball !₂[0, c] m g
    · have hpre_back : (fun y : PlaneCoord => y + -!₂[0, c]) ⁻¹' ball !₂[τ, -w₀] r =
          ball !₂[τ, c - w₀] r := by
        ext y; simp only [mem_preimage, mem_ball, dist_eq_norm]
        have hsub : y + -!₂[0, c] - !₂[τ, -w₀] = y - !₂[τ, c - w₀] := by
          ext i; fin_cases i <;> simp <;> ring
        rw [hsub]
      have hfun_back : (fun y : PlaneCoord => g (y + -!₂[0, c] + !₂[0, c])) = g := by
        funext y; simp
      have h := enorm_shift (O := ball !₂[τ, -w₀] r) isOpen_ball (-!₂[0, c]) m (fun y => g (y + !₂[0, c]))
      rwa [hpre_back, hfun_back] at h
  exact he1.trans he2

/-- `W^{m,2}` invariance under `w ↦ !₂[w 0, c - w 1]` on a box `Tube.box (-1) 2 a b`. -/
theorem enorm_reflect1_shift_box {m : ℕ} (a b c : ℝ) {g : PlaneCoord → ℝ}
    (hg : IsChartSobolev (Tube.box (-1) 2 (c - b) (c - a)) m 2 g) :
    IsChartSobolev (Tube.box (-1) 2 a b) m 2 (fun w => g !₂[w 0, c - w 1]) ∧
    chartSobolevENorm (Tube.box (-1) 2 a b) m 2 (fun w => g !₂[w 0, c - w 1]) =
      chartSobolevENorm (Tube.box (-1) 2 (c - b) (c - a)) m 2 g := by
  have hsh := sob_shift (m := m) (isOpen_box_pub (-1) 2 (c - b) (c - a)) !₂[0, c] hg
  have hpre_sh : (fun y : PlaneCoord => y + !₂[0, c]) ⁻¹' Tube.box (-1) 2 (c - b) (c - a) =
      Tube.box (-1) 2 (-b) (-a) := by
    ext y
    have h0c : (y + !₂[(0 : ℝ), c]) 0 = y 0 := by simp
    have h1c : (y + !₂[(0 : ℝ), c]) 1 = y 1 + c := by simp
    simp only [mem_preimage, Tube.box, mem_setOf_eq, mem_Ioo, h0c, h1c]
    constructor <;> rintro ⟨h0, h1⟩ <;> exact ⟨h0, by linarith, by linarith⟩
  rw [hpre_sh] at hsh
  have hmap1 : ∀ w ∈ Tube.box (-1) 2 a b, reflectAt false w ∈ Tube.box (-1) 2 (-b) (-a) := by
    intro w hw
    have h0 : reflectAt false w 0 = w 0 := by simp [reflectAt, planeDir]
    have h1 : reflectAt false w 1 = -w 1 := by simp [reflectAt, planeDir]; ring
    exact ⟨by rw [h0]; exact hw.1, by rw [h1]; exact ⟨by linarith [hw.2.2], by linarith [hw.2.1]⟩⟩
  have hmap2 : ∀ w ∈ Tube.box (-1) 2 (-b) (-a), reflectAt false w ∈ Tube.box (-1) 2 a b := by
    intro w hw
    have h0 : reflectAt false w 0 = w 0 := by simp [reflectAt, planeDir]
    have h1 : reflectAt false w 1 = -w 1 := by simp [reflectAt, planeDir]; ring
    exact ⟨by rw [h0]; exact hw.1, by rw [h1]; exact ⟨by linarith [hw.2.2], by linarith [hw.2.1]⟩⟩
  obtain ⟨href_sob, href_le⟩ :=
    refl_sob false (isOpen_box_pub (-1) 2 (-b) (-a)) (isOpen_box_pub (-1) 2 a b) hmap1 hsh
  have hpt : (fun w : PlaneCoord => g (reflectAt false w + !₂[0, c])) =
      fun w => g !₂[w 0, c - w 1] := by
    funext w; congr 1; ext i; fin_cases i <;> simp [reflectAt, planeDir] <;> ring
  rw [hpt] at href_sob href_le
  have href_ge : chartSobolevENorm (Tube.box (-1) 2 (-b) (-a)) m 2 (fun y => g (y + !₂[0, c])) ≤
      chartSobolevENorm (Tube.box (-1) 2 a b) m 2 (fun w => g !₂[w 0, c - w 1]) := by
    have hback :=
      (refl_sob false (isOpen_box_pub (-1) 2 a b) (isOpen_box_pub (-1) 2 (-b) (-a)) hmap2 href_sob).2
    have hcomp : (fun y : PlaneCoord => g !₂[reflectAt false y 0, c - reflectAt false y 1]) =
        fun y => g (y + !₂[0, c]) := by
      funext y; congr 1; ext i; fin_cases i <;> simp [reflectAt, planeDir] <;> ring
    simpa [hcomp] using hback
  refine ⟨href_sob, ?_⟩
  have he1 : chartSobolevENorm (Tube.box (-1) 2 a b) m 2 (fun w => g !₂[w 0, c - w 1]) =
      chartSobolevENorm (Tube.box (-1) 2 (-b) (-a)) m 2 (fun y => g (y + !₂[0, c])) :=
    le_antisymm href_le href_ge
  have he2 : chartSobolevENorm (Tube.box (-1) 2 (-b) (-a)) m 2 (fun y => g (y + !₂[0, c])) =
      chartSobolevENorm (Tube.box (-1) 2 (c - b) (c - a)) m 2 g := by
    refine le_antisymm ?_ ?_
    · rw [← hpre_sh]
      exact enorm_shift (isOpen_box_pub (-1) 2 (c - b) (c - a)) !₂[0, c] m g
    · have hpre_back : (fun y : PlaneCoord => y + -!₂[0, c]) ⁻¹' Tube.box (-1) 2 (-b) (-a) =
          Tube.box (-1) 2 (c - b) (c - a) := by
        ext y
        have h0c : (y + -!₂[(0 : ℝ), c]) 0 = y 0 := by simp
        have h1c : (y + -!₂[(0 : ℝ), c]) 1 = y 1 - c := by simp; ring
        simp only [mem_preimage, Tube.box, mem_setOf_eq, mem_Ioo, h0c, h1c]
        constructor <;> rintro ⟨h0, h1⟩ <;> exact ⟨h0, by linarith, by linarith⟩
      have hfun_back : (fun y : PlaneCoord => g (y + -!₂[0, c] + !₂[0, c])) = g := by
        funext y; simp
      have h := enorm_shift (isOpen_box_pub (-1) 2 (-b) (-a)) (-!₂[0, c]) m (fun y => g (y + !₂[0, c]))
      rwa [hpre_back, hfun_back] at h
  exact he1.trans he2

/-- Local `W^{m,2}` bound on any open `U ⊆ Tube.box (-1) 2 S B` (`N < S ≤ B`) from `IsFloerTail`. -/
theorem box_enorm_le_exp_tail_pub {n m : ℕ} {δ N S B : ℝ}
    (hδ : 0 ≤ δ) (hNS : N < S) (hSB : S ≤ B)
    {U : Set PlaneCoord} (hU : IsOpen U) (hUsub : U ⊆ Tube.box (-1) 2 S B)
    {f : PlaneCoord → Fin n → ℝ} (hf : IsFloerTail m δ N f) :
    (∀ i, IsChartSobolev U m 2 (fun y => f y i)) ∧
    (∑ i : Fin n, chartSobolevENorm U m 2 (fun y => f y i)) ≤
      ENNReal.ofReal (Real.exp (-(δ * S))) *
        ((n : ℝ≥0∞) * (3 : ℝ≥0∞) ^ (1 / 2 : ℝ) * ENNReal.ofReal (floerTailNorm m δ N f)) := by
  obtain ⟨G, hG, hGfin⟩ := Seminorm.isFloerTail_iff_jetQ.1 hf
  have hU_strip : U ⊆ endStrip N := fun y hy => lt_trans hNS (hUsub hy).2.1
  have hU_band : Tube.band S B ⊆ endPeriod N := fun y hy =>
    ⟨hy.1, hy.2.1, hNS.le.trans hy.2.2.1⟩
  have hQ_eq : floerTailJetPow m δ N G = ENNReal.ofReal (floerTailNorm m δ N f) ^ 2 := by
    rw [Seminorm.floerTailNorm_eq hG, ENNReal.ofReal_toReal hGfin.ne,
      Seminorm.floerTailJetPow_eq hG]
  have hQ_fin : floerTailJetPow m δ N G < ⊤ := by
    rw [hQ_eq]; exact ENNReal.pow_lt_top ENNReal.ofReal_lt_top 2
  have hband_fin : ∀ i ab, ab ∈ chartMultiIndices m →
      ∫⁻ y in Tube.band S B, Tube.wsq δ (G i ab) y < ⊤ := by
    intro i ab hab
    refine lt_of_le_of_lt ((lintegral_mono_set hU_band).trans ?_) hQ_fin
    refine (Finset.single_le_sum (f := fun ab' => ∫⁻ y in endPeriod N, Tube.wsq δ (G i ab') y)
      (fun _ _ => zero_le _) hab).trans ?_
    exact Finset.single_le_sum (f := fun j => ∑ ab' ∈ chartMultiIndices m,
      ∫⁻ y in endPeriod N, Tube.wsq δ (G j ab') y) (fun _ _ => zero_le _) (Finset.mem_univ i)
  have h_each : ∀ i : Fin n, IsChartSobolev U m 2 (fun y => f y i) ∧
      chartSobolevENorm U m 2 (fun y => f y i) ^ 2 ≤
        ENNReal.ofReal (Real.exp (-(2 * δ * S))) *
          (3 * ∑ ab ∈ chartMultiIndices m, ∫⁻ y in endPeriod N, Tube.wsq δ (G i ab) y) := by
    intro i
    have h1 := sob_of_jets (U := U) (m := m) (f := fun y => f y i) (G := G i)
      (B := fun ab => ENNReal.ofReal (Real.exp (-(2 * δ * S))) *
        (3 * ∫⁻ y in Tube.band S B, Tube.wsq δ (G i ab) y))
      (fun ab hab => Tube.word_restrict hU (Seminorm.isOpen_endStrip' N) hU_strip _ _ _ (hG i ab hab).1)
      (fun ab hab => (hG i ab hab).2.2.mono_measure (Measure.restrict_mono hU_strip le_rfl))
      (fun ab hab =>
        (Tube.sq_le_wsq hδ hU.measurableSet (fun y hy => (hUsub hy).2.1.le) (G i ab)).trans
          (mul_le_mul_left'
            ((lintegral_mono_set hUsub).trans (Tube.box_le_band (hG i ab hab).2.1 _ _)) _))
      (fun ab hab => ENNReal.mul_lt_top ENNReal.ofReal_lt_top
        (ENNReal.mul_lt_top (by norm_num) (hband_fin i ab hab)))
    refine ⟨h1.1, h1.2.trans ?_⟩
    rw [← Finset.mul_sum, ← Finset.mul_sum]
    exact mul_le_mul_left' (mul_le_mul_left'
      (Finset.sum_le_sum fun ab _ => lintegral_mono_set hU_band) _) _
  refine ⟨fun i => (h_each i).1, ?_⟩
  have hsq_le : ∀ i : Fin n, chartSobolevENorm U m 2 (fun y => f y i) ≤
      ENNReal.ofReal (Real.exp (-(δ * S))) *
        ((3 : ℝ≥0∞) ^ (1 / 2 : ℝ) * ENNReal.ofReal (floerTailNorm m δ N f)) := by
    intro i
    have h2 : chartSobolevENorm U m 2 (fun y => f y i) ^ 2 ≤
        (ENNReal.ofReal (Real.exp (-(δ * S))) *
          ((3 : ℝ≥0∞) ^ (1 / 2 : ℝ) * ENNReal.ofReal (floerTailNorm m δ N f))) ^ 2 := by
      have hterm : ∑ ab ∈ chartMultiIndices m, ∫⁻ y in endPeriod N, Tube.wsq δ (G i ab) y ≤
          floerTailJetPow m δ N G :=
        Finset.single_le_sum (f := fun j => ∑ ab ∈ chartMultiIndices m,
          ∫⁻ y in endPeriod N, Tube.wsq δ (G j ab) y) (fun _ _ => zero_le _) (Finset.mem_univ i)
      refine (h_each i).2.trans ?_
      refine (mul_le_mul_left' (mul_le_mul_left' hterm _) _).trans ?_
      rw [hQ_eq, mul_pow, mul_pow]
      have hexp : ENNReal.ofReal (Real.exp (-(2 * δ * S))) =
          ENNReal.ofReal (Real.exp (-(δ * S))) ^ 2 := by
        rw [sq, ← ENNReal.ofReal_mul (Real.exp_pos _).le, ← Real.exp_add]
        congr 2; ring
      have h3 : ((3 : ℝ≥0∞) ^ (1 / 2 : ℝ)) ^ 2 = 3 := by
        rw [← ENNReal.rpow_natCast, ← ENNReal.rpow_mul]; norm_num
      rw [hexp, h3]
    have h2' : chartSobolevENorm U m 2 (fun y => f y i) ^ (2 : ℝ) ≤
        (ENNReal.ofReal (Real.exp (-(δ * S))) *
          ((3 : ℝ≥0∞) ^ (1 / 2 : ℝ) * ENNReal.ofReal (floerTailNorm m δ N f))) ^ (2 : ℝ) := by
      simpa only [ENNReal.rpow_two] using h2
    exact (ENNReal.rpow_le_rpow_iff (by norm_num : (0 : ℝ) < 2)).1 h2'
  calc
    (∑ i : Fin n, chartSobolevENorm U m 2 (fun y => f y i))
        ≤ ∑ _i : Fin n, ENNReal.ofReal (Real.exp (-(δ * S))) *
            ((3 : ℝ≥0∞) ^ (1 / 2 : ℝ) * ENNReal.ofReal (floerTailNorm m δ N f)) :=
          Finset.sum_le_sum fun i _ => hsq_le i
    _ = (n : ℝ≥0∞) * (ENNReal.ofReal (Real.exp (-(δ * S))) *
            ((3 : ℝ≥0∞) ^ (1 / 2 : ℝ) * ENNReal.ofReal (floerTailNorm m δ N f))) := by
          simp [Finset.sum_const, nsmul_eq_mul]
    _ = ENNReal.ofReal (Real.exp (-(δ * S))) *
          ((n : ℝ≥0∞) * (3 : ℝ≥0∞) ^ (1 / 2 : ℝ) * ENNReal.ofReal (floerTailNorm m δ N f)) := by
          ring

end Elem

/-! ### 2. Finite cover of `[0, 1]` and uniform axial overlap -/

section BallCover

/-- Finite cover data of `[0, 1]` with uniform axial step `h_step` and uniform overlap count `K_ov`. -/
structure AxialCoverData (r : ℝ → ℝ) where
  S_τ : Finset ℝ
  S_ne : S_τ.Nonempty
  S_mem : ∀ τ ∈ S_τ, τ ∈ Icc (0 : ℝ) 1
  h_step : ℝ
  h_pos : 0 < h_step
  h_le_64 : h_step ≤ 1 / 64
  h_le_r : ∀ τ ∈ S_τ, h_step ≤ r τ / 16
  K_ov : ℕ
  K_pos : 0 < K_ov
  cover_Icc : Icc (0 : ℝ) 1 ⊆ ⋃ τ ∈ S_τ, Ioo (τ - r τ / 16) (τ + r τ / 16)
  overlap_bound : ∀ (n_max : ℕ) (w_fn : ℕ → ℝ) (τ : ℝ), τ ∈ S_τ →
    (∀ m₁ m₂ : ℕ, |w_fn m₁ - w_fn m₂| = |(m₁ : ℝ) - (m₂ : ℝ)| * h_step) →
    ∀ w : PlaneCoord,
      letI := Classical.decPred (fun m => w ∈ ball !₂[τ, w_fn m] (r τ / 4))
      ((Finset.range n_max).filter (fun m => w ∈ ball !₂[τ, w_fn m] (r τ / 4))).card ≤ K_ov

/-- Construct `AxialCoverData r` for any positive radius function `r ≤ 1 / 4` on `[0, 1]`. -/
theorem exists_axialCoverData (r : ℝ → ℝ)
    (hr : ∀ τ ∈ Icc (0 : ℝ) 1, 0 < r τ ∧ r τ ≤ 1 / 4) :
    Nonempty (AxialCoverData r) := by
  have hcov : Icc (0 : ℝ) 1 ⊆ ⋃ τ ∈ Icc (0 : ℝ) 1, Ioo (τ - r τ / 16) (τ + r τ / 16) := by
    intro t ht
    refine mem_biUnion ht ?_
    have hrpos := (hr t ht).1
    exact ⟨by linarith, by linarith⟩
  obtain ⟨S_set, hS_sub_set, hS_fin, hS_cov_set⟩ := isCompact_Icc.elim_finite_subcover_image
    (fun τ _ => isOpen_Ioo (a := τ - r τ / 16) (b := τ + r τ / 16)) hcov
  let S_τ : Finset ℝ := hS_fin.toFinset
  have hS_sub : ∀ τ ∈ S_τ, τ ∈ Icc (0 : ℝ) 1 := fun τ hτ => hS_sub_set (hS_fin.mem_toFinset.1 hτ)
  have hS_cov : Icc (0 : ℝ) 1 ⊆ ⋃ τ ∈ S_τ, Ioo (τ - r τ / 16) (τ + r τ / 16) := by
    intro t ht
    obtain ⟨τ, hτ, hmem⟩ := mem_iUnion₂.1 (hS_cov_set ht)
    exact mem_biUnion (hS_fin.mem_toFinset.2 hτ) hmem
  have hS_ne : S_τ.Nonempty := by
    by_contra hemp
    rw [Finset.not_nonempty_iff_eq_empty] at hemp
    have h0 : (0 : ℝ) ∈ Icc (0 : ℝ) 1 := ⟨le_rfl, zero_le_one⟩
    have hmem := hS_cov h0
    simp [hemp] at hmem
  let r_min : ℝ := S_τ.inf' hS_ne r
  have hrmin_pos : 0 < r_min :=
    (Finset.lt_inf'_iff hS_ne).2 fun τ hτ => (hr τ (hS_sub τ hτ)).1
  have hrmin_le : ∀ τ ∈ S_τ, r_min ≤ r τ := fun τ hτ => Finset.inf'_le r hτ
  have hrmin_4 : r_min ≤ 1 / 4 := by
    obtain ⟨τ₀, hτ₀⟩ := hS_ne
    exact (hrmin_le τ₀ hτ₀).trans (hr τ₀ (hS_sub τ₀ hτ₀)).2
  let h_step : ℝ := r_min / 16
  let K_ov : ℕ := Nat.ceil ((1 / 8 : ℝ) / h_step) + 1
  refine ⟨⟨S_τ, hS_ne, hS_sub, h_step, by positivity, show r_min / 16 ≤ 1 / 64 by linarith,
    fun τ hτ => show r_min / 16 ≤ r τ / 16 by linarith [hrmin_le τ hτ], K_ov, Nat.succ_pos _, hS_cov, ?_⟩⟩
  intro n_max w_fn τ hτ hw_dist w
  classical
  let Fset := (Finset.range n_max).filter (fun m => w ∈ ball !₂[τ, w_fn m] (r τ / 4))
  by_cases hne : Fset.Nonempty
  · let m₀ : ℕ := Fset.min' hne
    have hm₀_mem : m₀ ∈ Fset := Finset.min'_mem Fset hne
    have hsub : Fset ⊆ Finset.Icc m₀ (m₀ + Nat.ceil ((1 / 8 : ℝ) / h_step)) := by
      intro m hm
      rw [Finset.mem_Icc]
      refine ⟨Finset.min'_le Fset m hm, ?_⟩
      have h1 : |w 1 - w_fn m| < r τ / 4 := by
        have hd := (coord_dist w !₂[τ, w_fn m] 1).trans_lt (mem_ball.1 (Finset.mem_filter.1 hm).2)
        simpa [Real.dist_eq] using hd
      have h2 : |w 1 - w_fn m₀| < r τ / 4 := by
        have hd := (coord_dist w !₂[τ, w_fn m₀] 1).trans_lt (mem_ball.1 (Finset.mem_filter.1 hm₀_mem).2)
        simpa [Real.dist_eq] using hd
      have hr4 : r τ ≤ 1 / 4 := (hr τ (hS_sub τ hτ)).2
      have hdiff : |w_fn m - w_fn m₀| < 1 / 8 := by
        have htri : |w_fn m - w_fn m₀| ≤ |w 1 - w_fn m| + |w 1 - w_fn m₀| := by
          have : w_fn m - w_fn m₀ = -(w 1 - w_fn m) + (w 1 - w_fn m₀) := by ring
          rw [this]
          exact (abs_add_le _ _).trans (by rw [abs_neg])
        linarith
      rw [hw_dist m m₀] at hdiff
      have hle_m : m₀ ≤ m := Finset.min'_le Fset m hm
      have habs : |(m : ℝ) - (m₀ : ℝ)| = ((m - m₀ : ℕ) : ℝ) := by
        rw [Nat.cast_sub hle_m, abs_of_nonneg (sub_nonneg.2 (Nat.cast_le.2 hle_m))]
      rw [habs] at hdiff
      have hdiv : ((m - m₀ : ℕ) : ℝ) < (1 / 8 : ℝ) / h_step :=
        (lt_div_iff₀ (by positivity : 0 < h_step)).2 hdiff
      have hceil : m - m₀ ≤ Nat.ceil ((1 / 8 : ℝ) / h_step) := by
        exact_mod_cast (hdiv.le.trans (Nat.le_ceil _))
      omega
    calc
      Fset.card ≤ (Finset.Icc m₀ (m₀ + Nat.ceil ((1 / 8 : ℝ) / h_step))).card :=
        Finset.card_le_card hsub
      _ = Nat.ceil ((1 / 8 : ℝ) / h_step) + 1 := by
        rw [Nat.card_Icc]; omega
  · change Fset.card ≤ K_ov
    rw [Finset.not_nonempty_iff_eq_empty.1 hne, Finset.card_empty]
    exact Nat.zero_le _

/-- Axial grid count for `[L / 2 + 1, L + 1]`. -/
def gridCount {r : ℝ → ℝ} (ac : AxialCoverData r) (L : ℝ) : ℕ :=
  Nat.floor ((L / 2) / ac.h_step) + 1

/-- Axial grid center `w_m = (L + 1) - m * h_step`. -/
def gridCenter {r : ℝ → ℝ} (ac : AxialCoverData r) (L : ℝ) (m : ℕ) : ℝ :=
  (L + 1) - (m : ℝ) * ac.h_step

lemma gridCenter_mem_Icc {r : ℝ → ℝ} (ac : AxialCoverData r) {L : ℝ} (hL : 0 ≤ L)
    {m : ℕ} (hm : m ∈ Finset.range (gridCount ac L)) :
    L / 2 + 1 ≤ gridCenter ac L m ∧ gridCenter ac L m ≤ L + 1 := by
  have hm_lt : m < Nat.floor ((L / 2) / ac.h_step) + 1 := Finset.mem_range.1 hm
  have hm_le : (m : ℝ) ≤ (L / 2) / ac.h_step :=
    (Nat.cast_le.2 (Nat.lt_succ_iff.1 hm_lt)).trans (Nat.floor_le (div_nonneg (by linarith) ac.h_pos.le))
  have hmh : (m : ℝ) * ac.h_step ≤ L / 2 := (le_div_iff₀ ac.h_pos).1 hm_le
  unfold gridCenter
  exact ⟨by linarith, by nlinarith [ac.h_pos, Nat.cast_nonneg (α := ℝ) m]⟩

lemma gridCenter_dist {r : ℝ → ℝ} (ac : AxialCoverData r) (L : ℝ) (m₁ m₂ : ℕ) :
    |gridCenter ac L m₁ - gridCenter ac L m₂| = |(m₁ : ℝ) - (m₂ : ℝ)| * ac.h_step := by
  have h : gridCenter ac L m₁ - gridCenter ac L m₂ = -(((m₁ : ℝ) - (m₂ : ℝ)) * ac.h_step) := by
    unfold gridCenter; ring
  rw [h, abs_neg, abs_mul, abs_of_pos ac.h_pos]

lemma gridCenter_refl_dist {r : ℝ → ℝ} (ac : AxialCoverData r) (L : ℝ) (m₁ m₂ : ℕ) :
    |(2 * L - gridCenter ac L m₁) - (2 * L - gridCenter ac L m₂)| =
      |(m₁ : ℝ) - (m₂ : ℝ)| * ac.h_step := by
  have h : (2 * L - gridCenter ac L m₁) - (2 * L - gridCenter ac L m₂) =
      ((m₁ : ℝ) - (m₂ : ℝ)) * ac.h_step := by
    unfold gridCenter; ring
  rw [h, abs_mul, abs_of_pos ac.h_pos]

/-- The balls `ball !₂[τ, gridCenter ac L m] (r τ / 8)` cover `endPeriod N ∩ {L/2+1 ≤ w 1 ≤ L+1}`. -/
theorem grid_covers_strip {r : ℝ → ℝ} (ac : AxialCoverData r) {L N : ℝ} (hL : 0 ≤ L) :
    endPeriod N ∩ {w : PlaneCoord | L / 2 + 1 ≤ w 1 ∧ w 1 ≤ L + 1} ⊆
      ⋃ τ ∈ ac.S_τ, ⋃ m ∈ Finset.range (gridCount ac L),
        ball !₂[τ, gridCenter ac L m] (r τ / 8) := by
  intro w hw
  have hw0 : w 0 ∈ Icc (0 : ℝ) 1 := ⟨hw.1.1, hw.1.2.1.le⟩
  obtain ⟨τ, hτ, hw0_τ⟩ := mem_iUnion₂.1 (ac.cover_Icc hw0)
  have hd0 : |w 0 - τ| < r τ / 16 := abs_lt.2 ⟨by linarith [hw0_τ.1], by linarith [hw0_τ.2]⟩
  have hrem_nn : 0 ≤ (L + 1) - w 1 := by linarith [hw.2.2]
  have hrem_le : (L + 1) - w 1 ≤ L / 2 := by linarith [hw.2.1]
  let m : ℕ := Nat.floor (((L + 1) - w 1) / ac.h_step)
  have hm_mem : m ∈ Finset.range (gridCount ac L) := by
    rw [Finset.mem_range]
    have hfl : m ≤ Nat.floor ((L / 2) / ac.h_step) :=
      Nat.floor_mono (div_le_div_of_nonneg_right hrem_le ac.h_pos.le)
    unfold gridCount; omega
  have hmh_le : (m : ℝ) * ac.h_step ≤ (L + 1) - w 1 :=
    (le_div_iff₀ ac.h_pos).1 (Nat.floor_le (div_nonneg hrem_nn ac.h_pos.le))
  have hmh_lt : (L + 1) - w 1 < ((m : ℝ) + 1) * ac.h_step :=
    (div_lt_iff₀ ac.h_pos).1 (Nat.lt_floor_add_one _)
  have hd1 : |w 1 - gridCenter ac L m| < r τ / 16 := by
    have h1 : |w 1 - gridCenter ac L m| < ac.h_step := by
      rw [abs_lt]; unfold gridCenter; constructor <;> linarith
    exact h1.trans_le (ac.h_le_r τ hτ)
  refine mem_biUnion hτ (mem_biUnion hm_mem ?_)
  rw [mem_ball, dist_eq_norm, EuclideanSpace.norm_eq]
  have hsq : ∑ i : Fin 2, ‖(w - !₂[τ, gridCenter ac L m]) i‖ ^ 2 < (r τ / 8) ^ 2 := by
    have hc0 : (!₂[τ, gridCenter ac L m]) 0 = τ := by simp
    have hc1 : (!₂[τ, gridCenter ac L m]) 1 = gridCenter ac L m := by simp
    simp only [Fin.sum_univ_two, PiLp.sub_apply, hc0, hc1, Real.norm_eq_abs, sq_abs]
    have h0' : (w 0 - τ) ^ 2 < (r τ / 16) ^ 2 := by nlinarith [abs_nonneg (w 0 - τ), sq_abs (w 0 - τ)]
    have h1' : (w 1 - gridCenter ac L m) ^ 2 < (r τ / 16) ^ 2 := by
      nlinarith [abs_nonneg (w 1 - gridCenter ac L m), sq_abs (w 1 - gridCenter ac L m)]
    have hrpos : 0 < r τ := by linarith [ac.h_pos, ac.h_le_r τ hτ]
    nlinarith
  have hr8 : 0 ≤ r τ / 8 := by linarith [ac.h_pos, ac.h_le_r τ hτ]
  exact (Real.sqrt_lt' (by linarith [ac.h_pos, ac.h_le_r τ hτ])).2 hsq

/-- Bounded-overlap `lintegral` sum over the axial balls `ball !₂[τ, w_fn m] (r τ / 4)`. -/
theorem lintegral_sum_balls_le {r : ℝ → ℝ} (ac : AxialCoverData r)
    {n_max : ℕ} {w_fn : ℕ → ℝ} {τ : ℝ} (hτ : τ ∈ ac.S_τ)
    (hw_dist : ∀ m₁ m₂ : ℕ, |w_fn m₁ - w_fn m₂| = |(m₁ : ℝ) - (m₂ : ℝ)| * ac.h_step)
    {a b : ℝ} (hsub : ∀ m ∈ Finset.range n_max, ball !₂[τ, w_fn m] (r τ / 4) ⊆ Tube.box (-1) 2 a b)
    {F : PlaneCoord → ℝ≥0∞} (hF : AEMeasurable F (volume.restrict (Tube.box (-1) 2 a b))) :
    (∑ m ∈ Finset.range n_max, ∫⁻ w in ball !₂[τ, w_fn m] (r τ / 4), F w) ≤
      (ac.K_ov : ℝ≥0∞) * ∫⁻ w in Tube.box (-1) 2 a b, F w := by
  classical
  have hind : ∀ m ∈ Finset.range n_max,
      ∫⁻ w in ball !₂[τ, w_fn m] (r τ / 4), F w =
        ∫⁻ w in Tube.box (-1) 2 a b, (ball !₂[τ, w_fn m] (r τ / 4)).indicator F w := by
    intro m hm
    rw [lintegral_indicator isOpen_ball.measurableSet,
      Measure.restrict_restrict isOpen_ball.measurableSet, inter_eq_left.2 (hsub m hm)]
  rw [Finset.sum_congr rfl hind,
    ← lintegral_finset_sum' _ (fun m _ => hF.indicator isOpen_ball.measurableSet),
    ← lintegral_const_mul'' (ac.K_ov : ℝ≥0∞) hF]
  refine lintegral_mono fun w => ?_
  have hsum_eq' : (∑ m ∈ Finset.range n_max, (ball !₂[τ, w_fn m] (r τ / 4)).indicator F w) =
      ∑ m ∈ (Finset.range n_max).filter (fun m => w ∈ ball !₂[τ, w_fn m] (r τ / 4)), F w := by
    rw [Finset.sum_filter]
    refine Finset.sum_congr rfl fun m _ => ?_
    by_cases hm : w ∈ ball !₂[τ, w_fn m] (r τ / 4)
    · simp [Set.indicator_of_mem hm, hm]
    · simp [Set.indicator_of_not_mem hm, hm]
  rw [hsum_eq', Finset.sum_const, nsmul_eq_mul]
  exact mul_le_mul_right' (Nat.cast_le.2 (ac.overlap_bound n_max w_fn τ hτ hw_dist w)) (F w)

end BallCover

/-! ### 3. Weighted `W^{k,2}` ball-sum bounds and `floerTailNorm` assembly -/

section WeightedSums

private lemma wsq_aemeasurable {δ : ℝ} {U : Set PlaneCoord} {g : PlaneCoord → ℝ}
    (hg : AEStronglyMeasurable g (volume.restrict U)) :
    AEMeasurable (Tube.wsq δ g) (volume.restrict U) := by
  have heq : Tube.wsq δ g = fun y => ENNReal.ofReal ((g y) ^ 2 * Real.exp (2 * δ * y 1)) := rfl
  rw [heq]
  exact ((hg.aemeasurable.pow_const 2).mul
    (Real.continuous_exp.comp (continuous_const.mul
      (EuclideanSpace.proj (1 : Fin 2) : PlaneCoord →L[ℝ] ℝ).continuous)).measurable.aemeasurable).ennreal_ofReal

private lemma ball_r4_subset_box {r : ℝ → ℝ} (ac : AxialCoverData r)
    (hr : ∀ τ ∈ Icc (0 : ℝ) 1, 0 < r τ ∧ r τ ≤ 1 / 4)
    {τ : ℝ} (hτ : τ ∈ ac.S_τ) {w₀ a b : ℝ} (ha : a + 1 / 4 ≤ w₀) (hb : w₀ + 1 / 4 ≤ b) :
    ball !₂[τ, w₀] (r τ / 4) ⊆ Tube.box (-1) 2 a b := by
  intro w hw
  have hr4 : r τ / 4 ≤ 1 / 16 := by linarith [(hr τ (ac.S_mem τ hτ)).2]
  have h0 : |w 0 - τ| < r τ / 4 := by
    have := (coord_dist w !₂[τ, w₀] 0).trans_lt (mem_ball.1 hw)
    simpa [Real.dist_eq] using this
  have h1 : |w 1 - w₀| < r τ / 4 := by
    have := (coord_dist w !₂[τ, w₀] 1).trans_lt (mem_ball.1 hw)
    simpa [Real.dist_eq] using this
  have hτ0 := ac.S_mem τ hτ
  exact ⟨⟨by linarith [(abs_lt.1 h0).1, hτ0.1], by linarith [(abs_lt.1 h0).2, hτ0.2]⟩,
    ⟨by linarith [(abs_lt.1 h1).1], by linarith [(abs_lt.1 h1).2]⟩⟩

/-- Weighted direct ball-sum bound for `IsFloerTail k δ N g` over `m ∈ range (gridCount ac L)`. -/
theorem tail_weighted_ball_sum_le {n k : ℕ} {δ N L : ℝ} {r : ℝ → ℝ}
    (ac : AxialCoverData r) (hr : ∀ τ ∈ Icc (0 : ℝ) 1, 0 < r τ ∧ r τ ≤ 1 / 4)
    (hδ : 0 < δ) (hN : 0 ≤ N) (hL : max 10 (2 * N + 8) ≤ L)
    {g : PlaneCoord → Fin n → ℝ} (hg : IsFloerTail k δ N g)
    {τ : ℝ} (hτ : τ ∈ ac.S_τ) :
    (∀ m ∈ Finset.range (gridCount ac L), ∀ i : Fin n,
      IsChartSobolev (ball !₂[τ, gridCenter ac L m] (r τ / 4)) k 2 (fun w => g w i)) ∧
    (∑ m ∈ Finset.range (gridCount ac L),
      ENNReal.ofReal (Real.exp (2 * δ * (gridCenter ac L m + 1))) *
        (∑ i : Fin n, chartSobolevENorm (ball !₂[τ, gridCenter ac L m] (r τ / 4)) k 2
          (fun w => g w i)) ^ 2) ≤
      ENNReal.ofReal (Real.exp (4 * δ)) * (n : ℝ≥0∞) * (ac.K_ov : ℝ≥0∞) * 3 *
        ENNReal.ofReal (floerTailNorm k δ N g) ^ 2 := by
  have hL10 : 10 ≤ L := (le_max_left _ _).trans hL
  have hLN : 2 * N + 8 ≤ L := (le_max_right _ _).trans hL
  obtain ⟨G, hG, hGfin⟩ := Seminorm.isFloerTail_iff_jetQ.1 hg
  have hQ_eq : floerTailJetPow k δ N G = ENNReal.ofReal (floerTailNorm k δ N g) ^ 2 := by
    rw [Seminorm.floerTailNorm_eq hG, ENNReal.ofReal_toReal hGfin.ne,
      Seminorm.floerTailJetPow_eq hG]
  have hQ_fin : floerTailJetPow k δ N G < ⊤ := by
    rw [hQ_eq]; exact ENNReal.pow_lt_top ENNReal.ofReal_lt_top 2
  have hbox_strip : Tube.box (-1) 2 (L / 2) (L + 2) ⊆ endStrip N := fun w hw => by
    show N < w 1; linarith [hw.2.1]
  have hband_per : Tube.band (L / 2) (L + 2) ⊆ endPeriod N := fun w hw =>
    ⟨hw.1, hw.2.1, by linarith [hw.2.2.1]⟩
  have hball_box : ∀ m ∈ Finset.range (gridCount ac L),
      ball !₂[τ, gridCenter ac L m] (r τ / 4) ⊆ Tube.box (-1) 2 (L / 2) (L + 2) := fun m hm => by
    have hmem := gridCenter_mem_Icc ac (by linarith) hm
    exact ball_r4_subset_box ac hr hτ (by linarith [hmem.1]) (by linarith [hmem.2])
  have hball_sob : ∀ m ∈ Finset.range (gridCount ac L), ∀ i : Fin n,
      IsChartSobolev (ball !₂[τ, gridCenter ac L m] (r τ / 4)) k 2 (fun w => g w i) ∧
      chartSobolevENorm (ball !₂[τ, gridCenter ac L m] (r τ / 4)) k 2 (fun w => g w i) ^ 2 ≤
        ENNReal.ofReal (Real.exp (-(2 * δ * (gridCenter ac L m - 1)))) *
          ∑ ab ∈ chartMultiIndices k,
            ∫⁻ w in ball !₂[τ, gridCenter ac L m] (r τ / 4), Tube.wsq δ (G i ab) w := by
    intro m hm i
    let B := ball !₂[τ, gridCenter ac L m] (r τ / 4)
    have hB_strip : B ⊆ endStrip N := (hball_box m hm).trans hbox_strip
    have hB_lo : ∀ w ∈ B, gridCenter ac L m - 1 ≤ w 1 := fun w hw => by
      have h1 : |w 1 - gridCenter ac L m| < r τ / 4 := by
        simpa [Real.dist_eq] using (coord_dist w !₂[τ, gridCenter ac L m] 1).trans_lt (mem_ball.1 hw)
      have hr4 : r τ / 4 ≤ 1 / 16 := by linarith [(hr τ (ac.S_mem τ hτ)).2]
      linarith [(abs_lt.1 h1).1]
    have hfin_ab : ∀ ab ∈ chartMultiIndices k,
        ENNReal.ofReal (Real.exp (-(2 * δ * (gridCenter ac L m - 1)))) *
          ∫⁻ w in B, Tube.wsq δ (G i ab) w < ⊤ := by
      intro ab hab
      refine ENNReal.mul_lt_top ENNReal.ofReal_lt_top ?_
      have h1 : ∫⁻ w in B, Tube.wsq δ (G i ab) w ≤ 3 * ∫⁻ w in endPeriod N, Tube.wsq δ (G i ab) w :=
        ((lintegral_mono_set (hball_box m hm)).trans (Tube.box_le_band (hG i ab hab).2.1 _ _)).trans
          (mul_le_mul_left' (lintegral_mono_set hband_per) _)
      refine lt_of_le_of_lt h1 (ENNReal.mul_lt_top (by norm_num) ?_)
      refine lt_of_le_of_lt
        ((Finset.single_le_sum (f := fun ab' => ∫⁻ w in endPeriod N, Tube.wsq δ (G i ab') w)
          (fun _ _ => zero_le _) hab).trans
          (Finset.single_le_sum
            (f := fun i' => ∑ ab' ∈ chartMultiIndices k, ∫⁻ w in endPeriod N, Tube.wsq δ (G i' ab') w)
            (fun _ _ => zero_le _) (Finset.mem_univ i))) hQ_fin
    have h1 := sob_of_jets (U := B) (m := k) (f := fun w => g w i) (G := G i)
      (B := fun ab => ENNReal.ofReal (Real.exp (-(2 * δ * (gridCenter ac L m - 1)))) *
        ∫⁻ w in B, Tube.wsq δ (G i ab) w)
      (fun ab hab => Tube.word_restrict isOpen_ball (Seminorm.isOpen_endStrip' N) hB_strip _ _ _ (hG i ab hab).1)
      (fun ab hab => (hG i ab hab).2.2.mono_measure (Measure.restrict_mono hB_strip le_rfl))
      (fun ab hab => Tube.sq_le_wsq hδ.le isOpen_ball.measurableSet hB_lo (G i ab))
      hfin_ab
    refine ⟨h1.1, h1.2.trans ?_⟩
    rw [← Finset.mul_sum]
  refine ⟨fun m hm i => (hball_sob m hm i).1, ?_⟩
  have hterm : ∀ m ∈ Finset.range (gridCount ac L),
      ENNReal.ofReal (Real.exp (2 * δ * (gridCenter ac L m + 1))) *
        (∑ i : Fin n, chartSobolevENorm (ball !₂[τ, gridCenter ac L m] (r τ / 4)) k 2
          (fun w => g w i)) ^ 2 ≤
      ENNReal.ofReal (Real.exp (4 * δ)) * (n : ℝ≥0∞) *
        ∑ i : Fin n, ∑ ab ∈ chartMultiIndices k,
          ∫⁻ w in ball !₂[τ, gridCenter ac L m] (r τ / 4), Tube.wsq δ (G i ab) w := by
    intro m hm
    have hcs := sq_sum_fin_le_ennreal
      (fun i : Fin n => chartSobolevENorm (ball !₂[τ, gridCenter ac L m] (r τ / 4)) k 2 (fun w => g w i))
    simp only [Fintype.card_fin] at hcs
    have hsum_i : (∑ i : Fin n, chartSobolevENorm (ball !₂[τ, gridCenter ac L m] (r τ / 4)) k 2
          (fun w => g w i) ^ 2) ≤
        ENNReal.ofReal (Real.exp (-(2 * δ * (gridCenter ac L m - 1)))) *
          ∑ i : Fin n, ∑ ab ∈ chartMultiIndices k,
            ∫⁻ w in ball !₂[τ, gridCenter ac L m] (r τ / 4), Tube.wsq δ (G i ab) w := by
      rw [Finset.mul_sum]
      exact Finset.sum_le_sum fun i _ => (hball_sob m hm i).2
    have hexp : ENNReal.ofReal (Real.exp (2 * δ * (gridCenter ac L m + 1))) *
        ENNReal.ofReal (Real.exp (-(2 * δ * (gridCenter ac L m - 1)))) =
        ENNReal.ofReal (Real.exp (4 * δ)) := by
      rw [← ENNReal.ofReal_mul (Real.exp_pos _).le, ← Real.exp_add]; congr 2; ring
    calc
      ENNReal.ofReal (Real.exp (2 * δ * (gridCenter ac L m + 1))) *
          (∑ i : Fin n, chartSobolevENorm (ball !₂[τ, gridCenter ac L m] (r τ / 4)) k 2
            (fun w => g w i)) ^ 2
          ≤ ENNReal.ofReal (Real.exp (2 * δ * (gridCenter ac L m + 1))) *
              ((n : ℝ≥0∞) * ∑ i : Fin n, chartSobolevENorm (ball !₂[τ, gridCenter ac L m] (r τ / 4)) k 2
                (fun w => g w i) ^ 2) := mul_le_mul_left' hcs _
      _ ≤ ENNReal.ofReal (Real.exp (2 * δ * (gridCenter ac L m + 1))) *
            ((n : ℝ≥0∞) * (ENNReal.ofReal (Real.exp (-(2 * δ * (gridCenter ac L m - 1)))) *
              ∑ i : Fin n, ∑ ab ∈ chartMultiIndices k,
                ∫⁻ w in ball !₂[τ, gridCenter ac L m] (r τ / 4), Tube.wsq δ (G i ab) w)) :=
            mul_le_mul_left' (mul_le_mul_left' hsum_i _) _
      _ = (ENNReal.ofReal (Real.exp (2 * δ * (gridCenter ac L m + 1))) *
            ENNReal.ofReal (Real.exp (-(2 * δ * (gridCenter ac L m - 1))))) *
            (n : ℝ≥0∞) * ∑ i : Fin n, ∑ ab ∈ chartMultiIndices k,
              ∫⁻ w in ball !₂[τ, gridCenter ac L m] (r τ / 4), Tube.wsq δ (G i ab) w := by ring
      _ = _ := by rw [hexp]
  calc
    (∑ m ∈ Finset.range (gridCount ac L),
        ENNReal.ofReal (Real.exp (2 * δ * (gridCenter ac L m + 1))) *
          (∑ i : Fin n, chartSobolevENorm (ball !₂[τ, gridCenter ac L m] (r τ / 4)) k 2
            (fun w => g w i)) ^ 2)
        ≤ ∑ m ∈ Finset.range (gridCount ac L),
            ENNReal.ofReal (Real.exp (4 * δ)) * (n : ℝ≥0∞) *
              ∑ i : Fin n, ∑ ab ∈ chartMultiIndices k,
                ∫⁻ w in ball !₂[τ, gridCenter ac L m] (r τ / 4), Tube.wsq δ (G i ab) w :=
          Finset.sum_le_sum hterm
    _ = ENNReal.ofReal (Real.exp (4 * δ)) * (n : ℝ≥0∞) *
          ∑ i : Fin n, ∑ ab ∈ chartMultiIndices k,
            ∑ m ∈ Finset.range (gridCount ac L),
              ∫⁻ w in ball !₂[τ, gridCenter ac L m] (r τ / 4), Tube.wsq δ (G i ab) w := by
          rw [← Finset.mul_sum, Finset.sum_comm]
          congr 1
          refine Finset.sum_congr rfl fun i _ => Finset.sum_comm
    _ ≤ ENNReal.ofReal (Real.exp (4 * δ)) * (n : ℝ≥0∞) *
          ∑ i : Fin n, ∑ ab ∈ chartMultiIndices k,
            (ac.K_ov : ℝ≥0∞) * (3 * ∫⁻ w in endPeriod N, Tube.wsq δ (G i ab) w) := by
          refine mul_le_mul_left' (Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun ab hab => ?_) _
          have h1 := lintegral_sum_balls_le ac hτ (gridCenter_dist ac L) hball_box
            (wsq_aemeasurable (δ := δ) ((hG i ab hab).2.2.mono_measure (Measure.restrict_mono hbox_strip le_rfl)))
          have h2 : ∫⁻ w in Tube.box (-1) 2 (L / 2) (L + 2), Tube.wsq δ (G i ab) w ≤
              3 * ∫⁻ w in endPeriod N, Tube.wsq δ (G i ab) w :=
            (Tube.box_le_band (hG i ab hab).2.1 _ _).trans
              (mul_le_mul_left' (lintegral_mono_set hband_per) _)
          exact h1.trans (mul_le_mul_left' h2 _)
    _ = ENNReal.ofReal (Real.exp (4 * δ)) * (n : ℝ≥0∞) * (ac.K_ov : ℝ≥0∞) * 3 *
          floerTailJetPow k δ N G := by
          simp only [← Finset.mul_sum]
          change (ENNReal.ofReal (Real.exp (4 * δ)) * (n : ℝ≥0∞)) *
              ((ac.K_ov : ℝ≥0∞) * (3 * floerTailJetPow k δ N G)) = _
          ring
    _ = _ := by rw [hQ_eq]

/-- Weighted reflected-shifted ball-sum bound for `w ↦ g !₂[w 0, 2 * L - w 1]`. -/
theorem tail_weighted_ball_sum_refl_le {n k : ℕ} {δ N L : ℝ} {r : ℝ → ℝ}
    (ac : AxialCoverData r) (hr : ∀ τ ∈ Icc (0 : ℝ) 1, 0 < r τ ∧ r τ ≤ 1 / 4)
    (hδ : 0 < δ) (hN : 0 ≤ N) (hL : max 10 (2 * N + 8) ≤ L)
    {g : PlaneCoord → Fin n → ℝ} (hg : IsFloerTail k δ N g)
    {τ : ℝ} (hτ : τ ∈ ac.S_τ) :
    (∀ m ∈ Finset.range (gridCount ac L), ∀ i : Fin n,
      IsChartSobolev (ball !₂[τ, gridCenter ac L m] (r τ / 4)) k 2
        (fun w => g !₂[w 0, 2 * L - w 1] i)) ∧
    (∑ m ∈ Finset.range (gridCount ac L),
      ENNReal.ofReal (Real.exp (2 * δ * (gridCenter ac L m + 1))) *
        (∑ i : Fin n, chartSobolevENorm (ball !₂[τ, gridCenter ac L m] (r τ / 4)) k 2
          (fun w => g !₂[w 0, 2 * L - w 1] i)) ^ 2) ≤
      ENNReal.ofReal (Real.exp (8 * δ)) * (n : ℝ≥0∞) * (ac.K_ov : ℝ≥0∞) * 3 *
        ENNReal.ofReal (floerTailNorm k δ N g) ^ 2 := by
  have hL10 : 10 ≤ L := (le_max_left _ _).trans hL
  have hLN : 2 * N + 8 ≤ L := (le_max_right _ _).trans hL
  obtain ⟨G, hG, hGfin⟩ := Seminorm.isFloerTail_iff_jetQ.1 hg
  have hQ_eq : floerTailJetPow k δ N G = ENNReal.ofReal (floerTailNorm k δ N g) ^ 2 := by
    rw [Seminorm.floerTailNorm_eq hG, ENNReal.ofReal_toReal hGfin.ne,
      Seminorm.floerTailJetPow_eq hG]
  have hQ_fin : floerTailJetPow k δ N G < ⊤ := by
    rw [hQ_eq]; exact ENNReal.pow_lt_top ENNReal.ofReal_lt_top 2
  have hbox_strip : Tube.box (-1) 2 (L - 2) (3 * L / 2) ⊆ endStrip N := fun w hw => by
    show N < w 1; linarith [hw.2.1]
  have hband_per : Tube.band (L - 2) (3 * L / 2) ⊆ endPeriod N := fun w hw =>
    ⟨hw.1, hw.2.1, by linarith [hw.2.2.1]⟩
  have hball_box : ∀ m ∈ Finset.range (gridCount ac L),
      ball !₂[τ, 2 * L - gridCenter ac L m] (r τ / 4) ⊆ Tube.box (-1) 2 (L - 2) (3 * L / 2) :=
    fun m hm => by
      have hmem := gridCenter_mem_Icc ac (by linarith) hm
      exact ball_r4_subset_box ac hr hτ (by linarith [hmem.2]) (by linarith [hmem.1])
  have hball_sob : ∀ m ∈ Finset.range (gridCount ac L), ∀ i : Fin n,
      IsChartSobolev (ball !₂[τ, 2 * L - gridCenter ac L m] (r τ / 4)) k 2 (fun z => g z i) ∧
      chartSobolevENorm (ball !₂[τ, 2 * L - gridCenter ac L m] (r τ / 4)) k 2 (fun z => g z i) ^ 2 ≤
        ENNReal.ofReal (Real.exp (-(2 * δ * (2 * L - gridCenter ac L m - 1)))) *
          ∑ ab ∈ chartMultiIndices k,
            ∫⁻ z in ball !₂[τ, 2 * L - gridCenter ac L m] (r τ / 4), Tube.wsq δ (G i ab) z := by
    intro m hm i
    let B := ball !₂[τ, 2 * L - gridCenter ac L m] (r τ / 4)
    have hB_strip : B ⊆ endStrip N := (hball_box m hm).trans hbox_strip
    have hB_lo : ∀ z ∈ B, 2 * L - gridCenter ac L m - 1 ≤ z 1 := fun z hz => by
      have h1 : |z 1 - (2 * L - gridCenter ac L m)| < r τ / 4 := by
        simpa [Real.dist_eq] using
          (coord_dist z !₂[τ, 2 * L - gridCenter ac L m] 1).trans_lt (mem_ball.1 hz)
      have hr4 : r τ / 4 ≤ 1 / 16 := by linarith [(hr τ (ac.S_mem τ hτ)).2]
      linarith [(abs_lt.1 h1).1]
    have hfin_ab : ∀ ab ∈ chartMultiIndices k,
        ENNReal.ofReal (Real.exp (-(2 * δ * (2 * L - gridCenter ac L m - 1)))) *
          ∫⁻ z in B, Tube.wsq δ (G i ab) z < ⊤ := by
      intro ab hab
      refine ENNReal.mul_lt_top ENNReal.ofReal_lt_top ?_
      have h1 : ∫⁻ z in B, Tube.wsq δ (G i ab) z ≤ 3 * ∫⁻ z in endPeriod N, Tube.wsq δ (G i ab) z :=
        ((lintegral_mono_set (hball_box m hm)).trans (Tube.box_le_band (hG i ab hab).2.1 _ _)).trans
          (mul_le_mul_left' (lintegral_mono_set hband_per) _)
      refine lt_of_le_of_lt h1 (ENNReal.mul_lt_top (by norm_num) ?_)
      refine lt_of_le_of_lt
        ((Finset.single_le_sum (f := fun ab' => ∫⁻ w in endPeriod N, Tube.wsq δ (G i ab') w)
          (fun _ _ => zero_le _) hab).trans
          (Finset.single_le_sum
            (f := fun i' => ∑ ab' ∈ chartMultiIndices k, ∫⁻ w in endPeriod N, Tube.wsq δ (G i' ab') w)
            (fun _ _ => zero_le _) (Finset.mem_univ i))) hQ_fin
    have h1 := sob_of_jets (U := B) (m := k) (f := fun z => g z i) (G := G i)
      (B := fun ab => ENNReal.ofReal (Real.exp (-(2 * δ * (2 * L - gridCenter ac L m - 1)))) *
        ∫⁻ z in B, Tube.wsq δ (G i ab) z)
      (fun ab hab => Tube.word_restrict isOpen_ball (Seminorm.isOpen_endStrip' N) hB_strip _ _ _ (hG i ab hab).1)
      (fun ab hab => (hG i ab hab).2.2.mono_measure (Measure.restrict_mono hB_strip le_rfl))
      (fun ab hab => Tube.sq_le_wsq hδ.le isOpen_ball.measurableSet hB_lo (G i ab))
      hfin_ab
    refine ⟨h1.1, h1.2.trans ?_⟩
    rw [← Finset.mul_sum]
  have href_eq : ∀ m ∈ Finset.range (gridCount ac L), ∀ i : Fin n,
      IsChartSobolev (ball !₂[τ, gridCenter ac L m] (r τ / 4)) k 2
        (fun w => g !₂[w 0, 2 * L - w 1] i) ∧
      chartSobolevENorm (ball !₂[τ, gridCenter ac L m] (r τ / 4)) k 2
        (fun w => g !₂[w 0, 2 * L - w 1] i) =
      chartSobolevENorm (ball !₂[τ, 2 * L - gridCenter ac L m] (r τ / 4)) k 2
        (fun z => g z i) := fun m hm i =>
    enorm_reflect1_shift_ball τ (gridCenter ac L m) (2 * L) (r τ / 4) (hball_sob m hm i).1
  refine ⟨fun m hm i => (href_eq m hm i).1, ?_⟩
  have hterm : ∀ m ∈ Finset.range (gridCount ac L),
      ENNReal.ofReal (Real.exp (2 * δ * (gridCenter ac L m + 1))) *
        (∑ i : Fin n, chartSobolevENorm (ball !₂[τ, gridCenter ac L m] (r τ / 4)) k 2
          (fun w => g !₂[w 0, 2 * L - w 1] i)) ^ 2 ≤
      ENNReal.ofReal (Real.exp (8 * δ)) * (n : ℝ≥0∞) *
        ∑ i : Fin n, ∑ ab ∈ chartMultiIndices k,
          ∫⁻ z in ball !₂[τ, 2 * L - gridCenter ac L m] (r τ / 4), Tube.wsq δ (G i ab) z := by
    intro m hm
    have hmem := gridCenter_mem_Icc ac (by linarith) hm
    have hcongr : (∑ i : Fin n, chartSobolevENorm (ball !₂[τ, gridCenter ac L m] (r τ / 4)) k 2
          (fun w => g !₂[w 0, 2 * L - w 1] i)) =
        ∑ i : Fin n, chartSobolevENorm (ball !₂[τ, 2 * L - gridCenter ac L m] (r τ / 4)) k 2
          (fun z => g z i) :=
      Finset.sum_congr rfl fun i _ => (href_eq m hm i).2
    rw [hcongr]
    have hcs := sq_sum_fin_le_ennreal
      (fun i : Fin n => chartSobolevENorm (ball !₂[τ, 2 * L - gridCenter ac L m] (r τ / 4)) k 2
        (fun z => g z i))
    simp only [Fintype.card_fin] at hcs
    have hsum_i : (∑ i : Fin n, chartSobolevENorm (ball !₂[τ, 2 * L - gridCenter ac L m] (r τ / 4)) k 2
          (fun z => g z i) ^ 2) ≤
        ENNReal.ofReal (Real.exp (-(2 * δ * (2 * L - gridCenter ac L m - 1)))) *
          ∑ i : Fin n, ∑ ab ∈ chartMultiIndices k,
            ∫⁻ z in ball !₂[τ, 2 * L - gridCenter ac L m] (r τ / 4), Tube.wsq δ (G i ab) z := by
      rw [Finset.mul_sum]
      exact Finset.sum_le_sum fun i _ => (hball_sob m hm i).2
    have hexp_le : ENNReal.ofReal (Real.exp (2 * δ * (gridCenter ac L m + 1))) *
        ENNReal.ofReal (Real.exp (-(2 * δ * (2 * L - gridCenter ac L m - 1)))) ≤
        ENNReal.ofReal (Real.exp (8 * δ)) := by
      rw [← ENNReal.ofReal_mul (Real.exp_pos _).le, ← Real.exp_add]
      refine ENNReal.ofReal_le_ofReal (Real.exp_le_exp.2 ?_)
      -- `2*δ*(w_m+1) - 2*δ*(2L - w_m - 1) = 4*δ*(w_m - L + 1) ≤ 8*δ` since `w_m ≤ L + 1`
      nlinarith [hmem.2, hδ]
    calc
      ENNReal.ofReal (Real.exp (2 * δ * (gridCenter ac L m + 1))) *
          (∑ i : Fin n, chartSobolevENorm (ball !₂[τ, 2 * L - gridCenter ac L m] (r τ / 4)) k 2
            (fun z => g z i)) ^ 2
          ≤ ENNReal.ofReal (Real.exp (2 * δ * (gridCenter ac L m + 1))) *
              ((n : ℝ≥0∞) * ∑ i : Fin n,
                chartSobolevENorm (ball !₂[τ, 2 * L - gridCenter ac L m] (r τ / 4)) k 2
                  (fun z => g z i) ^ 2) := mul_le_mul_left' hcs _
      _ ≤ ENNReal.ofReal (Real.exp (2 * δ * (gridCenter ac L m + 1))) *
            ((n : ℝ≥0∞) * (ENNReal.ofReal (Real.exp (-(2 * δ * (2 * L - gridCenter ac L m - 1)))) *
              ∑ i : Fin n, ∑ ab ∈ chartMultiIndices k,
                ∫⁻ z in ball !₂[τ, 2 * L - gridCenter ac L m] (r τ / 4), Tube.wsq δ (G i ab) z)) :=
            mul_le_mul_left' (mul_le_mul_left' hsum_i _) _
      _ = (ENNReal.ofReal (Real.exp (2 * δ * (gridCenter ac L m + 1))) *
            ENNReal.ofReal (Real.exp (-(2 * δ * (2 * L - gridCenter ac L m - 1))))) *
            ((n : ℝ≥0∞) * ∑ i : Fin n, ∑ ab ∈ chartMultiIndices k,
              ∫⁻ z in ball !₂[τ, 2 * L - gridCenter ac L m] (r τ / 4), Tube.wsq δ (G i ab) z) := by ring
      _ ≤ ENNReal.ofReal (Real.exp (8 * δ)) *
            ((n : ℝ≥0∞) * ∑ i : Fin n, ∑ ab ∈ chartMultiIndices k,
              ∫⁻ z in ball !₂[τ, 2 * L - gridCenter ac L m] (r τ / 4), Tube.wsq δ (G i ab) z) :=
            mul_le_mul_right' hexp_le _
      _ = _ := by ring
  calc
    (∑ m ∈ Finset.range (gridCount ac L),
        ENNReal.ofReal (Real.exp (2 * δ * (gridCenter ac L m + 1))) *
          (∑ i : Fin n, chartSobolevENorm (ball !₂[τ, gridCenter ac L m] (r τ / 4)) k 2
            (fun w => g !₂[w 0, 2 * L - w 1] i)) ^ 2)
        ≤ ∑ m ∈ Finset.range (gridCount ac L),
            ENNReal.ofReal (Real.exp (8 * δ)) * (n : ℝ≥0∞) *
              ∑ i : Fin n, ∑ ab ∈ chartMultiIndices k,
                ∫⁻ z in ball !₂[τ, 2 * L - gridCenter ac L m] (r τ / 4), Tube.wsq δ (G i ab) z :=
          Finset.sum_le_sum hterm
    _ = ENNReal.ofReal (Real.exp (8 * δ)) * (n : ℝ≥0∞) *
          ∑ i : Fin n, ∑ ab ∈ chartMultiIndices k,
            ∑ m ∈ Finset.range (gridCount ac L),
              ∫⁻ z in ball !₂[τ, 2 * L - gridCenter ac L m] (r τ / 4), Tube.wsq δ (G i ab) z := by
          rw [← Finset.mul_sum, Finset.sum_comm]
          congr 1
          refine Finset.sum_congr rfl fun i _ => Finset.sum_comm
    _ ≤ ENNReal.ofReal (Real.exp (8 * δ)) * (n : ℝ≥0∞) *
          ∑ i : Fin n, ∑ ab ∈ chartMultiIndices k,
            (ac.K_ov : ℝ≥0∞) * (3 * ∫⁻ z in endPeriod N, Tube.wsq δ (G i ab) z) := by
          refine mul_le_mul_left' (Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun ab hab => ?_) _
          have h1 := lintegral_sum_balls_le ac hτ (gridCenter_refl_dist ac L) hball_box
            (wsq_aemeasurable (δ := δ) ((hG i ab hab).2.2.mono_measure (Measure.restrict_mono hbox_strip le_rfl)))
          have h2 : ∫⁻ z in Tube.box (-1) 2 (L - 2) (3 * L / 2), Tube.wsq δ (G i ab) z ≤
              3 * ∫⁻ z in endPeriod N, Tube.wsq δ (G i ab) z :=
            (Tube.box_le_band (hG i ab hab).2.1 _ _).trans
              (mul_le_mul_left' (lintegral_mono_set hband_per) _)
          exact h1.trans (mul_le_mul_left' h2 _)
    _ = ENNReal.ofReal (Real.exp (8 * δ)) * (n : ℝ≥0∞) * (ac.K_ov : ℝ≥0∞) * 3 *
          floerTailJetPow k δ N G := by
          simp only [← Finset.mul_sum]
          change (ENNReal.ofReal (Real.exp (8 * δ)) * (n : ℝ≥0∞)) *
              ((ac.K_ov : ℝ≥0∞) * (3 * floerTailJetPow k δ N G)) = _
          ring
    _ = _ := by rw [hQ_eq]

private lemma chartWeakDerivWord_zero_ae {U : Set PlaneCoord} (w : List PlaneCoord)
    {f : PlaneCoord → ℝ} (hf : f =ᵐ[volume.restrict U] (fun _ => (0 : ℝ))) :
    chartWeakDerivWord U w f (fun _ => 0) := by
  induction w generalizing f with
  | nil => exact hf
  | cons v ws ih =>
    refine ⟨fun _ => 0, ih hf, locallyIntegrableOn_zero, locallyIntegrableOn_zero,
      fun φ _ => by simp⟩

private lemma lintegral_biUnion_finset_le {ι : Type*} (s : Finset ι) (A : ι → Set PlaneCoord)
    (F : PlaneCoord → ℝ≥0∞) :
    ∫⁻ w in ⋃ x ∈ s, A x, F w ≤ ∑ x ∈ s, ∫⁻ w in A x, F w := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    rw [Finset.set_biUnion_insert, Finset.sum_insert ha]
    exact (lintegral_union_le _ _ _).trans (add_le_add le_rfl ih)

/-- Assemble `ENNReal.ofReal (floerTailNorm m δ N f) ^ 2` from the covering balls
`ball !₂[τ, gridCenter ac L idx] (r τ / 8)` when `f =ᵐ 0` outside `[L / 2 + 1, L + 1]`. -/
theorem floerTailNorm_sq_le_ball_sum {n m : ℕ} {δ N L : ℝ} {r : ℝ → ℝ}
    (ac : AxialCoverData r) (hr : ∀ τ ∈ Icc (0 : ℝ) 1, 0 < r τ ∧ r τ ≤ 1 / 4)
    (hδ : 0 < δ) (hL : max 10 (2 * N + 8) ≤ L)
    {f : PlaneCoord → Fin n → ℝ} (hf : IsFloerTail m δ N f)
    (hlo : ∀ᵐ w ∂volume.restrict {w : PlaneCoord | N < w 1 ∧ w 1 < L / 2 + 1}, f w = 0)
    (hhi : ∀ᵐ w ∂volume.restrict {w : PlaneCoord | L + 1 < w 1}, f w = 0) :
    ENNReal.ofReal (floerTailNorm m δ N f) ^ 2 ≤
      ∑ τ ∈ ac.S_τ, ∑ idx ∈ Finset.range (gridCount ac L),
        ENNReal.ofReal (Real.exp (2 * δ * (gridCenter ac L idx + 1))) *
          (∑ i : Fin n, chartSobolevENorm (ball !₂[τ, gridCenter ac L idx] (r τ / 8)) m 2
            (fun w => f w i)) ^ 2 := by
  have hL10 : 10 ≤ L := (le_max_left _ _).trans hL
  have hLN : 2 * N + 8 ≤ L := (le_max_right _ _).trans hL
  obtain ⟨J, hJ, hJfin⟩ := Seminorm.isFloerTail_iff_jetQ.1 hf
  have hQ_eq : floerTailJetPow m δ N J = ENNReal.ofReal (floerTailNorm m δ N f) ^ 2 := by
    rw [Seminorm.floerTailNorm_eq hJ, ENNReal.ofReal_toReal hJfin.ne,
      Seminorm.floerTailJetPow_eq hJ]
  rw [← hQ_eq]
  let U_lo : Set PlaneCoord := {w : PlaneCoord | N < w 1 ∧ w 1 < L / 2 + 1}
  let U_hi : Set PlaneCoord := {w : PlaneCoord | L + 1 < w 1}
  have hO_lo : IsOpen U_lo :=
    (isOpen_lt continuous_const (EuclideanSpace.proj (1 : Fin 2) : PlaneCoord →L[ℝ] ℝ).continuous).inter
      (isOpen_lt (EuclideanSpace.proj (1 : Fin 2) : PlaneCoord →L[ℝ] ℝ).continuous continuous_const)
  have hO_hi : IsOpen U_hi :=
    isOpen_lt continuous_const (EuclideanSpace.proj (1 : Fin 2) : PlaneCoord →L[ℝ] ℝ).continuous
  have hsub_lo : U_lo ⊆ endStrip N := fun _ hw => hw.1
  have hsub_hi : U_hi ⊆ endStrip N := fun _ hw => by show N < _; linarith [show L + 1 < _ from hw]
  have hJ_lo : ∀ i ab, ab ∈ chartMultiIndices m →
      J i ab =ᵐ[volume.restrict U_lo] (fun _ => (0 : ℝ)) := fun i ab hab => by
    have h1 := Tube.word_restrict hO_lo (Seminorm.isOpen_endStrip' N) hsub_lo _ _ _ (hJ i ab hab).1
    have h0 : chartWeakDerivMulti U_lo ab (fun w => f w i) (fun _ => 0) :=
      chartWeakDerivWord_zero_ae _ (hlo.mono fun w hw => congrFun hw i)
    exact ImplicitAtlas.Impl.Full.XP.TerminalAnalysis.RecoveredFredholm.Elliptic.Local.Regularity.Bootstrap.word_unique
      hO_lo _ _ _ _ h1 h0
  have hJ_hi : ∀ i ab, ab ∈ chartMultiIndices m →
      J i ab =ᵐ[volume.restrict U_hi] (fun _ => (0 : ℝ)) := fun i ab hab => by
    have h1 := Tube.word_restrict hO_hi (Seminorm.isOpen_endStrip' N) hsub_hi _ _ _ (hJ i ab hab).1
    have h0 : chartWeakDerivMulti U_hi ab (fun w => f w i) (fun _ => 0) :=
      chartWeakDerivWord_zero_ae _ (hhi.mono fun w hw => congrFun hw i)
    exact ImplicitAtlas.Impl.Full.XP.TerminalAnalysis.RecoveredFredholm.Elliptic.Local.Regularity.Bootstrap.word_unique
      hO_hi _ _ _ _ h1 h0
  have hzero_N : volume {w : PlaneCoord | w 1 = N} = 0 := by
    let S : Submodule ℝ PlaneCoord :=
      LinearMap.ker (EuclideanSpace.proj (1 : Fin 2) : PlaneCoord →L[ℝ] ℝ).toLinearMap
    have hSne : S ≠ ⊤ := by
      intro h
      have h1 : (planeDir 1) 1 = 0 := by change planeDir 1 ∈ S; rw [h]; trivial
      simp [planeDir] at h1
    have htr : {w : PlaneCoord | w 1 = N} =
        (fun w : PlaneCoord => w + (-N) • planeDir 1) ⁻¹' (S : Set PlaneCoord) := by
      ext w
      change w 1 = N ↔ (w + (-N) • planeDir 1) 1 = 0
      simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, planeDir,
        EuclideanSpace.single_apply, ↓reduceIte, mul_one]
      constructor <;> intro h <;> linarith
    rw [htr, measure_preimage_add_right]
    exact Measure.addHaar_submodule volume S hSne
  let E_mid : Set PlaneCoord := endPeriod N ∩ {w : PlaneCoord | L / 2 + 1 ≤ w 1 ∧ w 1 ≤ L + 1}
  have hcov : E_mid ⊆ ⋃ τ ∈ ac.S_τ, ⋃ idx ∈ Finset.range (gridCount ac L),
      ball !₂[τ, gridCenter ac L idx] (r τ / 8) := grid_covers_strip ac (by linarith)
  have hball_sub_strip : ∀ τ ∈ ac.S_τ, ∀ idx ∈ Finset.range (gridCount ac L),
      ball !₂[τ, gridCenter ac L idx] (r τ / 8) ⊆ endStrip N := fun τ hτ idx hidx w hw => by
    have hmem := gridCenter_mem_Icc ac (by linarith) hidx
    have h1 : |w 1 - gridCenter ac L idx| < r τ / 8 := by
      simpa [Real.dist_eq] using
        (coord_dist w !₂[τ, gridCenter ac L idx] 1).trans_lt (mem_ball.1 hw)
    have hr8 : r τ / 8 ≤ 1 / 32 := by linarith [(hr τ (ac.S_mem τ hτ)).2]
    show N < w 1; linarith [(abs_lt.1 h1).1, hmem.1]
  have hball_sob : ∀ τ ∈ ac.S_τ, ∀ idx ∈ Finset.range (gridCount ac L), ∀ i : Fin n,
      IsChartSobolev (ball !₂[τ, gridCenter ac L idx] (r τ / 8)) m 2 (fun w => f w i) := by
    intro τ hτ idx hidx i
    have hmem := gridCenter_mem_Icc ac (by linarith) hidx
    have hB_box : ball !₂[τ, gridCenter ac L idx] (r τ / 8) ⊆ Tube.box (-1) 2 (L / 2) (L + 2) :=
      (ball_subset_ball (by linarith [(hr τ (ac.S_mem τ hτ)).1])).trans
        (ball_r4_subset_box ac hr hτ (by linarith [hmem.1]) (by linarith [hmem.2]))
    exact (box_enorm_le_exp_tail_pub hδ.le (by linarith) (by linarith) isOpen_ball hB_box hf).1 i
  have hJ_int : ∀ i ab, ab ∈ chartMultiIndices m →
      ∫⁻ w in endPeriod N, Tube.wsq δ (J i ab) w ≤
        ∑ τ ∈ ac.S_τ, ∑ idx ∈ Finset.range (gridCount ac L),
          ENNReal.ofReal (Real.exp (2 * δ * (gridCenter ac L idx + 1))) *
            ∫⁻ w in ball !₂[τ, gridCenter ac L idx] (r τ / 8), ENNReal.ofReal ((J i ab w) ^ 2) := by
    intro i ab hab
    have hlo0 : ∫⁻ w in endPeriod N ∩ U_lo, Tube.wsq δ (J i ab) w = 0 := by
      refine (lintegral_eq_zero_iff' (wsq_aemeasurable ((hJ i ab hab).2.2.mono_measure
        (Measure.restrict_mono (Set.inter_subset_right.trans hsub_lo) le_rfl)))).2 ?_
      filter_upwards [ae_restrict_of_ae_restrict_of_subset Set.inter_subset_right (hJ_lo i ab hab)] with w hw
      simp [Tube.wsq, hw]
    have hhi0 : ∫⁻ w in endPeriod N ∩ U_hi, Tube.wsq δ (J i ab) w = 0 := by
      refine (lintegral_eq_zero_iff' (wsq_aemeasurable ((hJ i ab hab).2.2.mono_measure
        (Measure.restrict_mono (Set.inter_subset_right.trans hsub_hi) le_rfl)))).2 ?_
      filter_upwards [ae_restrict_of_ae_restrict_of_subset Set.inter_subset_right (hJ_hi i ab hab)] with w hw
      simp [Tube.wsq, hw]
    have hbd0 : ∫⁻ w in {w : PlaneCoord | w 1 = N}, Tube.wsq δ (J i ab) w = 0 := by
      rw [Measure.restrict_eq_zero.2 hzero_N]; simp
    have hper_cov : endPeriod N ⊆ (endPeriod N ∩ U_lo) ∪ (endPeriod N ∩ U_hi) ∪
        {w : PlaneCoord | w 1 = N} ∪ E_mid := by
      intro w hw
      by_cases heq : w 1 = N
      · exact Or.inl (Or.inr heq)
      · have hgt : N < w 1 := lt_of_le_of_ne hw.2.2 (Ne.symm heq)
        by_cases h1 : w 1 < L / 2 + 1
        · exact Or.inl (Or.inl (Or.inl ⟨hw, hgt, h1⟩))
        · by_cases h2 : L + 1 < w 1
          · exact Or.inl (Or.inl (Or.inr ⟨hw, h2⟩))
          · exact Or.inr ⟨hw, le_of_not_gt h1, le_of_not_gt h2⟩
    have hsplit : ∫⁻ w in endPeriod N, Tube.wsq δ (J i ab) w ≤ ∫⁻ w in E_mid, Tube.wsq δ (J i ab) w := by
      calc
        ∫⁻ w in endPeriod N, Tube.wsq δ (J i ab) w
            ≤ ∫⁻ w in (endPeriod N ∩ U_lo) ∪ (endPeriod N ∩ U_hi) ∪
                {w : PlaneCoord | w 1 = N} ∪ E_mid, Tube.wsq δ (J i ab) w := lintegral_mono_set hper_cov
        _ ≤ ((∫⁻ w in endPeriod N ∩ U_lo, Tube.wsq δ (J i ab) w) +
              (∫⁻ w in endPeriod N ∩ U_hi, Tube.wsq δ (J i ab) w)) +
              (∫⁻ w in {w : PlaneCoord | w 1 = N}, Tube.wsq δ (J i ab) w) +
              (∫⁻ w in E_mid, Tube.wsq δ (J i ab) w) := by
              refine (lintegral_union_le _ _ _).trans (add_le_add ?_ le_rfl)
              refine (lintegral_union_le _ _ _).trans (add_le_add ?_ le_rfl)
              exact lintegral_union_le _ _ _
        _ = ∫⁻ w in E_mid, Tube.wsq δ (J i ab) w := by rw [hlo0, hhi0, hbd0]; simp
    have h1 : ∫⁻ w in E_mid, Tube.wsq δ (J i ab) w ≤
        ∫⁻ w in ⋃ τ ∈ ac.S_τ, ⋃ idx ∈ Finset.range (gridCount ac L),
          ball !₂[τ, gridCenter ac L idx] (r τ / 8), Tube.wsq δ (J i ab) w :=
      lintegral_mono_set hcov
    have h2 : ∫⁻ w in ⋃ τ ∈ ac.S_τ, ⋃ idx ∈ Finset.range (gridCount ac L),
          ball !₂[τ, gridCenter ac L idx] (r τ / 8), Tube.wsq δ (J i ab) w ≤
        ∑ τ ∈ ac.S_τ, ∫⁻ w in ⋃ idx ∈ Finset.range (gridCount ac L),
          ball !₂[τ, gridCenter ac L idx] (r τ / 8), Tube.wsq δ (J i ab) w :=
      lintegral_biUnion_finset_le ac.S_τ _ _
    have h3 : ∀ τ ∈ ac.S_τ,
        ∫⁻ w in ⋃ idx ∈ Finset.range (gridCount ac L),
          ball !₂[τ, gridCenter ac L idx] (r τ / 8), Tube.wsq δ (J i ab) w ≤
        ∑ idx ∈ Finset.range (gridCount ac L),
          ENNReal.ofReal (Real.exp (2 * δ * (gridCenter ac L idx + 1))) *
            ∫⁻ w in ball !₂[τ, gridCenter ac L idx] (r τ / 8), ENNReal.ofReal ((J i ab w) ^ 2) := by
      intro τ hτ
      have h3a : ∫⁻ w in ⋃ idx ∈ Finset.range (gridCount ac L),
            ball !₂[τ, gridCenter ac L idx] (r τ / 8), Tube.wsq δ (J i ab) w ≤
          ∑ idx ∈ Finset.range (gridCount ac L),
            ∫⁻ w in ball !₂[τ, gridCenter ac L idx] (r τ / 8), Tube.wsq δ (J i ab) w :=
        lintegral_biUnion_finset_le (Finset.range (gridCount ac L)) _ _
      refine h3a.trans (Finset.sum_le_sum fun idx hidx => ?_)
      rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
      refine setLIntegral_mono' isOpen_ball.measurableSet fun w hw => ?_
      have hb1 : |w 1 - gridCenter ac L idx| < r τ / 8 := by
        simpa [Real.dist_eq] using
          (coord_dist w !₂[τ, gridCenter ac L idx] 1).trans_lt (mem_ball.1 hw)
      have hr8 : r τ / 8 ≤ 1 / 32 := by linarith [(hr τ (ac.S_mem τ hτ)).2]
      have hw_le : w 1 ≤ gridCenter ac L idx + 1 := by linarith [(abs_lt.1 hb1).2]
      rw [Tube.wsq_eq, mul_comm]
      exact mul_le_mul_right'
        (ENNReal.ofReal_le_ofReal (Real.exp_le_exp.2 (mul_le_mul_of_nonneg_left hw_le (by positivity)))) _
    exact hsplit.trans (h1.trans (h2.trans (Finset.sum_le_sum h3)))
  calc
    floerTailJetPow m δ N J
        ≤ ∑ i : Fin n, ∑ ab ∈ chartMultiIndices m,
            ∑ τ ∈ ac.S_τ, ∑ idx ∈ Finset.range (gridCount ac L),
              ENNReal.ofReal (Real.exp (2 * δ * (gridCenter ac L idx + 1))) *
                ∫⁻ w in ball !₂[τ, gridCenter ac L idx] (r τ / 8), ENNReal.ofReal ((J i ab w) ^ 2) :=
          Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun ab hab => hJ_int i ab hab
    _ = ∑ τ ∈ ac.S_τ, ∑ idx ∈ Finset.range (gridCount ac L),
          ENNReal.ofReal (Real.exp (2 * δ * (gridCenter ac L idx + 1))) *
            ∑ i : Fin n, ∑ ab ∈ chartMultiIndices m,
              ∫⁻ w in ball !₂[τ, gridCenter ac L idx] (r τ / 8), ENNReal.ofReal ((J i ab w) ^ 2) := by
          have hswap1 : ∀ ab_fn : Fin n → ℕ × ℕ → ℝ → ℕ → ℝ≥0∞,
              (∑ i : Fin n, ∑ ab ∈ chartMultiIndices m, ∑ τ ∈ ac.S_τ, ∑ idx ∈ Finset.range (gridCount ac L),
                ab_fn i ab τ idx) =
              ∑ τ ∈ ac.S_τ, ∑ idx ∈ Finset.range (gridCount ac L),
                ∑ i : Fin n, ∑ ab ∈ chartMultiIndices m, ab_fn i ab τ idx := by
            intro F
            calc
              (∑ i, ∑ ab ∈ chartMultiIndices m, ∑ τ ∈ ac.S_τ, ∑ idx ∈ Finset.range (gridCount ac L), F i ab τ idx)
                  = ∑ i, ∑ τ ∈ ac.S_τ, ∑ ab ∈ chartMultiIndices m, ∑ idx ∈ Finset.range (gridCount ac L), F i ab τ idx :=
                    Finset.sum_congr rfl fun _ _ => Finset.sum_comm
              _ = ∑ τ ∈ ac.S_τ, ∑ i, ∑ ab ∈ chartMultiIndices m, ∑ idx ∈ Finset.range (gridCount ac L), F i ab τ idx :=
                    Finset.sum_comm
              _ = ∑ τ ∈ ac.S_τ, ∑ i, ∑ idx ∈ Finset.range (gridCount ac L), ∑ ab ∈ chartMultiIndices m, F i ab τ idx :=
                    Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => Finset.sum_comm
              _ = ∑ τ ∈ ac.S_τ, ∑ idx ∈ Finset.range (gridCount ac L), ∑ i, ∑ ab ∈ chartMultiIndices m, F i ab τ idx :=
                    Finset.sum_congr rfl fun _ _ => Finset.sum_comm
          rw [hswap1]
          refine Finset.sum_congr rfl fun τ _ => Finset.sum_congr rfl fun idx _ => ?_
          simp only [← Finset.mul_sum]
    _ ≤ ∑ τ ∈ ac.S_τ, ∑ idx ∈ Finset.range (gridCount ac L),
          ENNReal.ofReal (Real.exp (2 * δ * (gridCenter ac L idx + 1))) *
            (∑ i : Fin n, chartSobolevENorm (ball !₂[τ, gridCenter ac L idx] (r τ / 8)) m 2
              (fun w => f w i)) ^ 2 := by
          refine Finset.sum_le_sum fun τ hτ => Finset.sum_le_sum fun idx hidx =>
            mul_le_mul_left' ?_ _
          refine (Finset.sum_le_sum fun i _ => ?_).trans (sq_sum_le _ _)
          have h := jets_sq_le (Seminorm.isOpen_endStrip' N) isOpen_ball
            (p := fun w => f w i) (J := J i) (fun ab hab => (hJ i ab hab).1)
            (hball_sob τ hτ idx hidx i) Filter.EventuallyEq.rfl
          rwa [inter_eq_left.2 (hball_sub_strip τ hτ idx hidx)] at h

end WeightedSums

end ImplicitAtlas.Impl.Full.XP.Completion.FredholmAnalysis.HoferGluing.ChoiceIndep.StabHom.RightInvBallCover

end
