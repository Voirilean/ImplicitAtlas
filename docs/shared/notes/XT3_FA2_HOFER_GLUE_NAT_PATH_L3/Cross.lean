import ImplicitAtlas.Impl.Full.XP.Completion.FredholmAnalysis.HoferGluing.Associativity.TripleLinear.PieceOps

/-! Quantitative version of TripleLinear.crossTailShiftY. The public operator
hides its bound. We need a prescribed derivative bound independent of the neck. -/
noncomputable section
set_option maxHeartbeats 1600000
set_option synthInstance.maxHeartbeats 100000
namespace ImplicitAtlas.Impl.Full.XP.Completion.FredholmAnalysis.HoferGluing.Naturality.PathDeform.Family.L3
open ImplicitAtlas.Impl.Full.XP.Completion.FredholmAnalysis.HoferGluing.Associativity.TripleLinear
open Set Filter Topology MeasureTheory
open ImplicitAtlas.Full.EL
open ImplicitAtlas.Full.EL.FloerGluingAssoc
open ImplicitAtlas.Full.AN (FloerTime)
open ImplicitAtlas.Impl.Full.XP.Completion.FredholmAnalysis
open ImplicitAtlas.Impl.Full.XP.Completion.FredholmAnalysis.FloerModels
open ImplicitAtlas.Impl.Full.XP.Completion.FredholmAnalysis.FloerOperatorBound.RegularityLocal
open ImplicitAtlas.Impl.Full.XP.Completion.FredholmAnalysis.FloerOperatorBound.RegularityTail
  (tail_congr)
open ImplicitAtlas.Impl.Full.XP.TerminalAnalysis.RecoveredFredholm.FloerConnectionSection.Model
open scoped Manifold ContDiff ENNReal
variable {T : FloerTarget}
private theorem endConst_outward_eq {p q : FloerEnd T} {k : ℕ} {δ : ℝ}
    {m : FloerModelledDatum T p q k δ} {R₀ : ℕ}
    (hSm : IsSmoothEndConstantAt m R₀) (b : Bool) (y : PlaneCoord) (hy : (R₀ : ℝ) + 1 < y 1) :
    m.stage.includeData.1.raw.map.outward b y = (floerOrbitAt p q b).loop (y 0 : FloerTime) := by
  have hy0 : 0 ≤ y 1 := by linarith [Nat.cast_nonneg (α := ℝ) R₀]
  have h1 := hSm.2 (reflectAt b y) (by
    cases b
    · have hrc : (reflectAt false y) 1 = -y 1 := by simp [reflectAt, planeDir]; ring
      rw [hrc, abs_of_neg (by linarith)]; linarith
    · have hrc : (reflectAt true y) 1 = y 1 := rfl
      rw [hrc, abs_of_nonneg hy0]; linarith)
  cases b
  · have hneg : ¬ (0 ≤ -y 1) := by linarith
    have hrc0 : (reflectAt false y) 0 = y 0 := by simp [reflectAt, planeDir]
    have hrc1 : (reflectAt false y) 1 = -y 1 := by simp [reflectAt, planeDir]; ring
    rw [FloerCylinderMap.outward]
    simp only [Bool.false_eq_true, ↓reduceIte, floerOrbitAt]
    simpa only [FloerCylinderMap.outward, ↓reduceIte, hrc0, hrc1, hneg] using h1
  · have hrc0 : (reflectAt true y) 0 = y 0 := rfl
    have hrc1 : (reflectAt true y) 1 = y 1 := rfl
    rw [FloerCylinderMap.outward]
    simp only [↓reduceIte, floerOrbitAt]
    simpa only [FloerCylinderMap.outward, ↓reduceIte, hrc0, hrc1, hy0] using h1

private theorem tubeExpr_heq_tail_norm
    {o_src o_dst : FloerEnd T} (ho : o_src = o_dst)
    (A_src : FloerTube o_src) (A_dst : FloerTube o_dst) (hA : HEq A_src A_dst)
    {m : ℕ} {δ N : ℝ} (u : PlaneCoord → T.M) (f : PlaneCoord → T.E)
    (hf : IsFloerTail m δ N (fun y =>
      mfderiv T.I 𝓘(ℝ, Fin A_src.n → ℝ) (A_src.log (y 0 : FloerTime)) (u y) (f y))) :
    IsFloerTail m δ N (fun y =>
      mfderiv T.I 𝓘(ℝ, Fin A_dst.n → ℝ) (A_dst.log (y 0 : FloerTime)) (u y) (f y)) ∧
    floerTailNorm m δ N (fun y =>
      mfderiv T.I 𝓘(ℝ, Fin A_dst.n → ℝ) (A_dst.log (y 0 : FloerTime)) (u y) (f y)) =
    floerTailNorm m δ N (fun y =>
      mfderiv T.I 𝓘(ℝ, Fin A_src.n → ℝ) (A_src.log (y 0 : FloerTime)) (u y) (f y)) := by
  cases ho
  cases eq_of_heq hA
  exact ⟨hf, rfl⟩

theorem crossTail_bound {p₁ q₁ p₂ q₂ : FloerEnd T} {k : ℕ} {δ : ℝ}
    {m_src : FloerModelledDatum T p₁ q₁ k δ} {C_src : FloerCompactStabilization m_src}
    {m_dst : FloerModelledDatum T p₂ q₂ k δ} {C_dst : FloerCompactStabilization m_dst}
    {R₀ : ℕ} {A_pos₁ : FloerTube p₁} {A_neg₁ : FloerTube q₁}
    {A_pos₂ : FloerTube p₂} {A_neg₂ : FloerTube q₂}
    (P_src : AdaptedPiece m_src C_src R₀ A_pos₁ A_neg₁)
    (P_dst : AdaptedPiece m_dst C_dst R₀ A_pos₂ A_neg₂)
    (hSm_src : IsSmoothEndConstantAt m_src R₀) (hSm_dst : IsSmoothEndConstantAt m_dst R₀)
    (b_dst : Bool)
    (horb : floerOrbitAt p₁ q₁ (!b_dst) = floerOrbitAt p₂ q₂ b_dst)
    (htube : HEq (P_src.c.tube (!b_dst)) (P_dst.c.tube b_dst))
    (hJ_end : ∀ s₁ s₂ : ℝ, (R₀ : ℝ) < (if !b_dst then s₁ else -s₁) →
      (R₀ : ℝ) < (if b_dst then s₂ else -s₂) →
      m_dst.stage.path.J s₂ = m_src.stage.path.J s₁)
    (g u v : ℝ) (hu : (R₀ : ℝ) + 2 ≤ u) (huv : u ≤ v) (hv : (R₀ : ℝ) + 2 ≤ 2 * g - v)
    (ψ_out : ℝ → ℝ) (hψ : ContDiff ℝ ∞ ψ_out)
    (hψ_supp : ∀ s : ℝ, s < u ∨ v < s → ψ_out s = 0)
    (B : ℝ) (hB0 : 0 ≤ B) (hψB : ∀ r ≤ k - 1, ∀ s : ℝ, |iteratedDeriv r ψ_out s| ≤ B) :
    ∃ op : P_src.Y →L[ℝ] P_dst.Y,
      ‖op‖ ≤ (k : ℝ) * ((2 : ℝ) ^ (k - 1) * B) * Real.exp (2 * δ * (v - g)) ∧
      ∀ w η, P_src.mt.rel w η →
        P_dst.mt.rel (op w) (fun y =>
          ψ_out (if b_dst then y 1 else -y 1) •
            η (y - !₂[0, if b_dst then 2 * g else -(2 * g)])) := by
  obtain ⟨A,hA⟩ := crossTailShiftY P_src P_dst hSm_src hSm_dst b_dst horb htube hJ_end
    g u v hu huv hv ψ_out hψ hψ_supp
  refine ⟨A,?_,hA⟩
  let x_src := m_src.stage.includeData.1
  let x_dst := m_dst.stage.includeData.1
  let s_shift : ℝ := if b_dst then 2 * g else -(2 * g)
  let ψ_dst : ℝ → ℝ := fun s => ψ_out (if b_dst then s else -s)
  let opRep : FloerForms x_src.raw → FloerForms x_dst.raw :=
    fun η y => ψ_dst (y 1) • η (y - !₂[0, s_shift])
  let K : ℝ := (k : ℝ) * ((2 : ℝ) ^ (k - 1) * B) * Real.exp (2 * δ * (v - g))
  have hK : 0 ≤ K := by positivity
  refine ContinuousLinearMap.opNorm_le_bound _ hK fun w => ?_
  obtain ⟨η,hη'⟩ := P_src.mt.isRealization.exists_rep w
  have hη := P_src.mt.isRealization.rep_mem _ _ hη'
  have hηA : P_dst.mt.rel (A w) (opRep η) := hA _ _ hη'
  rw [P_src.mt.isRealization.norm_rep _ _ hη', P_dst.mt.isRealization.norm_rep _ _ hηA]
  have hcomp : ∀ d : Fin 2,
      P_dst.mt.choice.alongNorm (x_dst.raw.k - 1) x_dst.raw.δ (fun y => opRep η y (planeDir d)) ≤
        K * P_src.mt.choice.alongNorm (x_src.raw.k - 1) x_src.raw.δ (fun y => η y (planeDir d)) := by
    intro d
    have hcut_dst : P_dst.mt.choice.cut = (R₀ : ℝ) + 1 := by rw [P_dst.mt_choice, P_dst.cut_eq]
    have hcut_src : P_src.mt.choice.cut = (R₀ : ℝ) + 1 := by rw [P_src.mt_choice, P_src.cut_eq]
    have htail_opp :
        IsFloerTail (k - 1) δ P_dst.mt.choice.cut
          (x_dst.raw.tubeExpr (!b_dst) (P_dst.mt.choice.tube (!b_dst))
            (fun y => opRep η y (planeDir d))) ∧
        floerTailNorm (k - 1) δ P_dst.mt.choice.cut
          (x_dst.raw.tubeExpr (!b_dst) (P_dst.mt.choice.tube (!b_dst))
            (fun y => opRep η y (planeDir d))) = 0 := by
      refine floerTailNorm_zero_of_eq_zero fun y hy => ?_
      have hlt : (if b_dst then (reflectAt (!b_dst) y) 1 else -(reflectAt (!b_dst) y) 1) < u := by
        rw [reflectAt_not_coord1]
        have h1 : (R₀ : ℝ) + 1 < y 1 := by rwa [← hcut_dst]
        linarith [Nat.cast_nonneg (α := ℝ) R₀]
      have h0 : ψ_dst ((reflectAt (!b_dst) y) 1) = 0 := hψ_supp _ (Or.inl hlt)
      have hv0 : opRep η (reflectAt (!b_dst) y) (planeDir d) = 0 := by
        change ψ_dst ((reflectAt (!b_dst) y) 1) • (η (reflectAt (!b_dst) y - !₂[0, s_shift]) (planeDir d)) = 0
        rw [h0, zero_smul]
      simp only [FloerCylinderInput.tubeExpr, hv0, map_zero]
    have htail_match :
        IsFloerTail (k - 1) δ P_dst.mt.choice.cut
          (x_dst.raw.tubeExpr b_dst (P_dst.mt.choice.tube b_dst)
            (fun y => opRep η y (planeDir d))) ∧
        floerTailNorm (k - 1) δ P_dst.mt.choice.cut
          (x_dst.raw.tubeExpr b_dst (P_dst.mt.choice.tube b_dst)
            (fun y => opRep η y (planeDir d))) ≤
        K * floerTailNorm (k - 1) δ P_src.mt.choice.cut
          (x_src.raw.tubeExpr (!b_dst) (P_src.mt.choice.tube (!b_dst))
            (fun y => η y (planeDir d))) := by
      let A_dst : FloerTube (floerOrbitAt p₂ q₂ b_dst) := P_dst.mt.choice.tube b_dst
      have htube_mt : HEq (P_src.mt.choice.tube (!b_dst)) A_dst := by
        dsimp only [A_dst]; rw [P_src.mt_choice, P_dst.mt_choice]; exact htube
      rw [hcut_dst, hcut_src]
      have hte_src0 : IsFloerTail (k - 1) δ ((R₀ : ℝ) + 1)
          (x_src.raw.tubeExpr (!b_dst) (P_src.mt.choice.tube (!b_dst))
            (fun y => η y (planeDir d))) := by
        rw [← hcut_src]; exact (hη.2.2 d).2 (!b_dst)
      let f_src_t : PlaneCoord → Fin A_dst.n → ℝ := fun y =>
        mfderiv T.I 𝓘(ℝ, Fin A_dst.n → ℝ) (A_dst.log (y 0 : FloerTime))
          (m_src.stage.map.outward (!b_dst) y) (η (reflectAt (!b_dst) y) (planeDir d))
      have htr : IsFloerTail (k - 1) δ ((R₀ : ℝ) + 1) f_src_t ∧
          floerTailNorm (k - 1) δ ((R₀ : ℝ) + 1) f_src_t =
            floerTailNorm (k - 1) δ ((R₀ : ℝ) + 1)
              (x_src.raw.tubeExpr (!b_dst) (P_src.mt.choice.tube (!b_dst))
                (fun y => η y (planeDir d))) :=
        tubeExpr_heq_tail_norm horb (P_src.mt.choice.tube (!b_dst)) A_dst htube_mt
          (fun y => m_src.stage.map.outward (!b_dst) y)
          (fun y => η (reflectAt (!b_dst) y) (planeDir d)) hte_src0
      have hcongr : ∀ y ∈ endStrip ((R₀ : ℝ) + 1),
          x_dst.raw.tubeExpr b_dst A_dst (fun z => opRep η z (planeDir d)) y =
          ψ_out (y 1) • f_src_t (refShift g y) := by
        intro y hy
        by_cases huv_y : u ≤ y 1 ∧ y 1 ≤ v
        · have hy1 : (R₀ : ℝ) + 1 < y 1 := hy
          have hy2 : (R₀ : ℝ) + 1 < (refShift g y) 1 := by
            rw [refShift_one]; linarith [huv_y.2]
          rw [tubeExpr_eq_frame_symm b_dst A_dst _ y (endConst_outward_eq hSm_dst b_dst y hy1)]
          have hsrc_symm : f_src_t (refShift g y) =
              (A_dst.frame ((refShift g y) 0 : FloerTime)).symm
                (η (reflectAt (!b_dst) (refShift g y)) (planeDir d)) := by
            have hEnd_s := endConst_outward_eq hSm_src (!b_dst) (refShift g y) hy2
            rw [horb] at hEnd_s
            change mfderiv T.I 𝓘(ℝ, Fin A_dst.n → ℝ) (A_dst.log ((refShift g y) 0 : FloerTime))
              (m_src.stage.includeData.1.raw.map.outward (!b_dst) (refShift g y))
              (η (reflectAt (!b_dst) (refShift g y)) (planeDir d)) = _
            rw [hEnd_s]
            set t' : FloerTime := ((refShift g y) 0 : FloerTime)
            set w' : Fin A_dst.n → ℝ := (A_dst.frame t').symm (η (reflectAt (!b_dst) (refShift g y)) (planeDir d))
            have hfw : A_dst.frame t' w' = η (reflectAt (!b_dst) (refShift g y)) (planeDir d) :=
              (A_dst.frame t').apply_symm_apply _
            rw [← hfw]
            exact A_dst.derivative t' w'
          rw [hsrc_symm, refShift_zero]
          simp only [opRep, ψ_dst, reflectAt_same_coord1, s_shift, reflectAt_shift_eq_refShift]
          change (A_dst.frame (y 0 : FloerTime)).symm
              (ψ_out (y 1) • (η (reflectAt (!b_dst) (refShift g y)) (planeDir d))) = _
          exact _root_.map_smul _ _ _
        · have hor : y 1 < u ∨ v < y 1 := by by_contra h; push_neg at h; exact huv_y h
          have h0 : ψ_out (y 1) = 0 := hψ_supp (y 1) hor
          have hv0 : opRep η (reflectAt b_dst y) (planeDir d) = 0 := by
            change ψ_dst ((reflectAt b_dst y) 1) • (η (reflectAt b_dst y - !₂[0, s_shift]) (planeDir d)) = 0
            simp only [ψ_dst, reflectAt_same_coord1, h0, zero_smul]
          simp only [FloerCylinderInput.tubeExpr, hv0, h0, zero_smul, map_zero]
      have hres := floerTailNorm_cutoff_refShift_le (n := A_dst.n) (m := k - 1) (δ := δ)
        (N := (R₀ : ℝ) + 1) (g := g) (u := u) (v := v) (B := B)
        x_src.raw.small.2.1.le hB0 (by linarith) huv (by linarith) hψ hψ_supp hψB htr.1
      have hkpos : 1 ≤ k := le_trans (by norm_num) x_src.raw.small.1
      have hkcast : ((k - 1 : ℕ) : ℝ) + 1 = (k : ℝ) := by
        rw [Nat.cast_sub hkpos, Nat.cast_one]; ring
      have hceq := floerTailNorm_eq_of_eq_on (m := k - 1) (δ := δ) (N := (R₀ : ℝ) + 1) hcongr
      refine ⟨hceq.1.mpr hres.1, ?_⟩
      rw [hceq.2, ← htr.2]
      simpa only [K, hkcast] using hres.2
    unfold FloerNormChoice.alongNorm
    have hp0 : (∑ j, chartSobolevNormVec (P_dst.mt.choice.patch j).region (x_dst.raw.k - 1) 2
        ((P_dst.mt.choice.patch j).expr (fun y => opRep η y (planeDir d)))) = 0 := by
      refine Finset.sum_eq_zero fun j _ =>
        chartSobolevNormVec_zero_of_eq_zero (P_dst.mt.choice.patch j).isOpen_region _ fun y hy => ?_
      have hyb : |y 1| < (R₀ : ℝ) + 2 := by
        have hpb : ∀ (c' : FloerNormChoice x_dst.raw) (_ : c' = P_dst.c) (j' : Fin c'.m) (z : PlaneCoord),
            z ∈ (c'.patch j').region → |z 1| < (R₀ : ℝ) + 2 := by
          rintro _ rfl j' z hz; exact P_dst.patch_bound j' z hz
        exact hpb P_dst.mt.choice P_dst.mt_choice j y hy
      have hlt : (if b_dst then y 1 else -y 1) < u := by
        cases b_dst
        · simp only [Bool.false_eq_true, ↓reduceIte]; linarith [(abs_lt.mp hyb).1, hu]
        · simp only [↓reduceIte]; linarith [(abs_lt.mp hyb).2, hu]
      have hv0 : opRep η y (planeDir d) = 0 := by
        change ψ_dst (y 1) • (η (y - !₂[0, s_shift]) (planeDir d)) = 0
        simp only [ψ_dst, hψ_supp _ (Or.inl hlt), zero_smul]
      simp only [FloerPatch.expr, hv0, map_zero]
    rw [hp0, zero_add]
    have hsum_b : (∑ b : Bool, floerTailNorm (x_dst.raw.k - 1) x_dst.raw.δ P_dst.mt.choice.cut
        (x_dst.raw.tubeExpr b (P_dst.mt.choice.tube b) (fun y => opRep η y (planeDir d)))) =
      floerTailNorm (k - 1) δ P_dst.mt.choice.cut
        (x_dst.raw.tubeExpr b_dst (P_dst.mt.choice.tube b_dst)
          (fun y => opRep η y (planeDir d))) := by
      rw [Fintype.sum_bool]
      change floerTailNorm (k - 1) δ P_dst.mt.choice.cut
          (x_dst.raw.tubeExpr true (P_dst.mt.choice.tube true) (fun y => opRep η y (planeDir d))) +
        floerTailNorm (k - 1) δ P_dst.mt.choice.cut
          (x_dst.raw.tubeExpr false (P_dst.mt.choice.tube false) (fun y => opRep η y (planeDir d))) = _
      cases b_dst
      · have h0 : floerTailNorm (k - 1) δ P_dst.mt.choice.cut
            (x_dst.raw.tubeExpr true (P_dst.mt.choice.tube true)
              (fun y => opRep η y (planeDir d))) = 0 := htail_opp.2
        rw [h0, zero_add]
      · have h0 : floerTailNorm (k - 1) δ P_dst.mt.choice.cut
            (x_dst.raw.tubeExpr false (P_dst.mt.choice.tube false)
              (fun y => opRep η y (planeDir d))) = 0 := htail_opp.2
        rw [h0, add_zero]
    rw [hsum_b]
    have hsrc_le : floerTailNorm (k - 1) δ P_src.mt.choice.cut
        (x_src.raw.tubeExpr (!b_dst) (P_src.mt.choice.tube (!b_dst))
          (fun y => η y (planeDir d))) ≤
        P_src.mt.choice.alongNorm (x_src.raw.k - 1) x_src.raw.δ
          (fun y => η y (planeDir d)) := by
      unfold FloerNormChoice.alongNorm
      have hp_nn : 0 ≤ ∑ j, chartSobolevNormVec (P_src.mt.choice.patch j).region (x_src.raw.k - 1) 2
          ((P_src.mt.choice.patch j).expr (fun y => η y (planeDir d))) :=
        Finset.sum_nonneg fun _ _ => chartSobolevNormVec_nonneg' _ _ _
      have ht_le : floerTailNorm (k - 1) δ P_src.mt.choice.cut
          (x_src.raw.tubeExpr (!b_dst) (P_src.mt.choice.tube (!b_dst))
            (fun y => η y (planeDir d))) ≤
          ∑ b : Bool, floerTailNorm (x_src.raw.k - 1) x_src.raw.δ P_src.mt.choice.cut
            (x_src.raw.tubeExpr b (P_src.mt.choice.tube b) (fun y => η y (planeDir d))) :=
        Finset.single_le_sum
          (f := fun b : Bool => floerTailNorm (x_src.raw.k - 1) x_src.raw.δ P_src.mt.choice.cut
            (x_src.raw.tubeExpr b (P_src.mt.choice.tube b) (fun y => η y (planeDir d))))
          (fun _ _ => floerTailNorm_nonneg' _) (Finset.mem_univ (!b_dst))
      linarith
    exact htail_match.2.trans (mul_le_mul_of_nonneg_left hsrc_le hK)
  unfold FloerNormChoice.targetNorm
  rw [Finset.mul_sum]
  exact Finset.sum_le_sum fun d _ => hcomp d

end ImplicitAtlas.Impl.Full.XP.Completion.FredholmAnalysis.HoferGluing.Naturality.PathDeform.Family.L3
end
