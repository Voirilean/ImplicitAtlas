import ImplicitAtlas.Impl.Full.GW.AtlasRegularity.Change.Down.ClosedRange.EllipticWkpAux

/-!
Higher-order `W^{k, p}` interior elliptic estimate `crOp_interior_wkp` for `∂₀ + J(x) ∂₁` on
`EL.PlaneCoord`, lifted from `crOp_interior_w1p` via `WeakJetComm`.
-/

noncomputable section

namespace ImplicitAtlas.Impl.Full.GW.AtlasRegularity.Change.Down.ClosedRange

open MeasureTheory Set Filter Topology Real
open scoped ENNReal
open ImplicitAtlas.Full.EL
open ImplicitAtlas.Full.EL.Impl.SobolevChartBanach
open ImplicitAtlas.Full.EL.Impl.SobolevChartCalculus

set_option maxHeartbeats 600000 in
/-- Higher-order `W^{k, p}` interior elliptic estimate for `∂₀ + J(x) ∂₁` on `EL.PlaneCoord`. -/
theorem crOp_interior_wkp {d k : ℕ} (hk : 1 ≤ k) {p : ℝ} (hp1 : 1 < p)
    {U V W : Set PlaneCoord} (hU : IsOpen U) (hV : IsOpen V) (hVW : IsChartRelCompact V W)
    (hW : IsOpen W) (hWU : IsChartRelCompact W U)
    {J : PlaneCoord → Matrix (Fin d) (Fin d) ℝ}
    (hJ_sm : ∀ r : ℕ, ContDiffOn ℝ r (fun x j l => J x j l) U)
    (hJ_sq : ∀ x ∈ U, J x * J x = -1) :
    ∃ C : ℝ, 0 < C ∧ ∀ (v : PlaneCoord → Fin d → ℝ) (G : Fin d → ℕ × ℕ → PlaneCoord → ℝ),
      (∀ j, HasChartWeakJet U k (ENNReal.ofReal p) (fun x => v x j) (G j)) →
      chartSobolevNormVec V k (ENNReal.ofReal p) v ≤
        C * (chartSobolevNormVec U (k - 1) (ENNReal.ofReal p) v +
          chartSobolevNormVec W (k - 1) (ENNReal.ofReal p)
            (fun x j => G j (1, 0) x + (J x).mulVec (fun l => G l (0, 1) x) j)) := by
  have hp0 : 0 < p := zero_lt_one.trans hp1
  set p' : ℝ≥0∞ := ENNReal.ofReal p
  have hp : IsSobolevExponent p' :=
    ⟨by rw [← ENNReal.ofReal_one]; exact (ENNReal.ofReal_lt_ofReal_iff hp0).2 hp1, ENNReal.ofReal_lt_top⟩
  have hVsubW : V ⊆ W := subset_closure.trans hVW.2
  have hWsubU : W ⊆ U := subset_closure.trans hWU.2
  have hVsubU : V ⊆ U := hVsubW.trans hWsubU
  obtain ⟨C1, hC1, hw1p⟩ := crOp_interior_w1p hp1 hU hV hVW hW hWU (hJ_sm 0).continuousOn hJ_sq
  have hJent : ∀ j l : Fin d, ∀ r : ℕ, ContDiffOn ℝ r (fun x => J x j l) U := fun j l r =>
    contDiffOn_pi.mp (contDiffOn_pi.mp (hJ_sm r) j) l
  -- Uniform bound on J entries on closure W
  have hJ_bd : ∃ MJ : ℝ, 0 ≤ MJ ∧ ∀ x ∈ closure W, ∀ j l : Fin d, |J x j l| ≤ MJ := by
    have h1 : ∀ j l : Fin d, ∃ M : ℝ, ∀ x ∈ closure W, |J x j l| ≤ M := fun j l => by
      obtain ⟨M, hM⟩ := hWU.1.exists_bound_of_continuousOn ((hJent j l 0).continuousOn.mono hWU.2)
      exact ⟨M, fun x hx => by simpa only [Real.norm_eq_abs] using hM x hx⟩
    choose M hM using h1
    refine ⟨∑ j, ∑ l, max (M j l) 0,
      Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => le_max_right _ _, fun x hx j l => ?_⟩
    exact (hM j l x hx).trans ((le_max_left _ _).trans <|
      (Finset.single_le_sum (f := fun l' => max (M j l') 0) (fun _ _ => le_max_right _ _) (Finset.mem_univ l)).trans <|
      Finset.single_le_sum (f := fun j' => ∑ l', max (M j' l') 0)
        (fun _ _ => Finset.sum_nonneg fun _ _ => le_max_right _ _) (Finset.mem_univ j))
  obtain ⟨MJ, hMJ0, hMJ⟩ := hJ_bd
  -- Uniform remainder constant for all ab ∈ chartMultiIndices (k - 1) and j, l : Fin d
  let Lshift : (ℕ × ℕ) → Fin d → Fin d → List RemTerm := fun ab j l =>
    (remXY (fun y => J y j l) ab.2 ab.1).map fun t => (t.1, (t.2.1, t.2.2 + 1))
  have hLshift_ok : ∀ ab ∈ chartMultiIndices (k - 1), ∀ j l : Fin d,
      ∀ t ∈ Lshift ab j l, (∀ r : ℕ, ContDiffOn ℝ r t.1 U) ∧ t.2.1 + t.2.2 ≤ k - 1 := by
    intro ab hab j l t ht
    have hle : ab.1 + ab.2 ≤ k - 1 := (Finset.mem_filter.mp hab).2
    rcases List.mem_map.mp ht with ⟨s, hs, rfl⟩
    have hsm := smooth_remXY hU (hJent j l) ab.2 ab.1 s hs
    exact ⟨hsm.1, by dsimp only; omega⟩
  have hrem_all : ∀ ab : {x // x ∈ chartMultiIndices (k - 1)}, ∀ j l : Fin d,
      ∃ C : ℝ, 0 ≤ C ∧ ∀ (H : ℕ × ℕ → PlaneCoord → ℝ),
        (∀ cd ∈ chartMultiIndices (k - 1), Memℒp (H cd) p' (volume.restrict U)) →
        Memℒp (evalRem (Lshift ab.1 j l) H) p' (volume.restrict W) ∧
        (eLpNorm (evalRem (Lshift ab.1 j l) H) p' (volume.restrict W)).toReal ≤
          C * ∑ cd ∈ chartMultiIndices (k - 1), (eLpNorm (H cd) p' (volume.restrict U)).toReal :=
    fun ab j l => eLpNorm_evalRem_le hW hWU hp (Lshift ab.1 j l) (hLshift_ok ab.1 ab.2 j l)
  choose Crem hCrem0 hCrem using hrem_all
  let Ctot : ℝ := ∑ ab : {x // x ∈ chartMultiIndices (k - 1)}, ∑ j : Fin d, ∑ l : Fin d, Crem ab j l
  have hCtot0 : 0 ≤ Ctot := Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ =>
    Finset.sum_nonneg fun _ _ => hCrem0 _ _ _
  let cardKm1 : ℝ := ((chartMultiIndices (k - 1)).card : ℝ)
  let cardK : ℝ := ((chartMultiIndices k).card : ℝ)
  let Krem : ℝ := 1 + Ctot * cardKm1
  have hKrem0 : 0 ≤ Krem := by dsimp only [Krem]; positivity
  let Ctop : ℝ := (C1 * (2 * (d : ℝ) + 1)) ^ (1 / p) * (1 + Krem)
  have hCtop0 : 0 ≤ Ctop := by dsimp only [Ctop]; positivity
  let Cfin : ℝ := (d : ℝ) * cardK * (1 + Ctop) + 1
  refine ⟨Cfin, by dsimp only [Cfin]; positivity, fun v G hG => ?_⟩
  let crv : PlaneCoord → Fin d → ℝ := fun x j =>
    G j (1, 0) x + (J x).mulVec (fun l => G l (0, 1) x) j
  have hnorm_v_nonneg : 0 ≤ chartSobolevNormVec U (k - 1) p' v :=
    Finset.sum_nonneg fun _ _ => ENNReal.toReal_nonneg
  have hnorm_cr_nonneg : 0 ≤ chartSobolevNormVec W (k - 1) p' crv :=
    Finset.sum_nonneg fun _ _ => ENNReal.toReal_nonneg
  -- Lower-order L^p bound from chartSobolevNormVec U (k - 1) p' v
  have hG_km1 : ∀ j : Fin d, HasChartWeakJet U (k - 1) p' (fun x => v x j) (G j) := fun j ab hab =>
    hG j ab (mem_chartMultiIndices (by have := (Finset.mem_filter.mp hab).2; omega))
  have hG_lp_km1 : ∀ j : Fin d, ∀ ab ∈ chartMultiIndices (k - 1),
      (eLpNorm (G j ab) p' (volume.restrict U)).toReal ≤ chartSobolevNorm U (k - 1) p' (fun x => v x j) :=
    fun j ab hab => by
      rw [norm_eq_jet hU (hG_km1 j)]
      exact (jetNormBounds U hU (k - 1) p' hp (G j) fun cd hcd => (hG_km1 j cd hcd).2).1 ab hab
  have hG_lp_km1_vec : ∀ j : Fin d, ∀ ab ∈ chartMultiIndices (k - 1),
      (eLpNorm (G j ab) p' (volume.restrict U)).toReal ≤ chartSobolevNormVec U (k - 1) p' v :=
    fun j ab hab => (hG_lp_km1 j ab hab).trans <|
      Finset.single_le_sum (f := fun l => chartSobolevNorm U (k - 1) p' (fun x => v x l))
        (fun _ _ => ENNReal.toReal_nonneg) (Finset.mem_univ j)
  -- Weak jet of crv on W of order k - 1
  let Hcr : Fin d → ℕ × ℕ → PlaneCoord → ℝ := fun j ab x =>
    G j (ab.1 + 1, ab.2) x +
      ∑ l : Fin d, (J x j l * G l (ab.1, ab.2 + 1) x + evalRem (Lshift ab j l) (G l) x)
  have hHcr_jet : ∀ j : Fin d, HasChartWeakJet W (k - 1) p' (fun x => crv x j) (Hcr j) := by
    intro j
    have hd0_jet : HasChartWeakJet W (k - 1) p' (G j (1, 0)) (fun ab => G j (ab.1 + 1, ab.2)) :=
      hasChartWeakJet_mono hWsubU (hasChartWeakJet_shift_d0 hU hk (hG j))
    have hmul_jet : ∀ l : Fin d, HasChartWeakJet W (k - 1) p' (fun x => J x j l * G l (0, 1) x)
        (fun ab x => J x j l * G l (ab.1, ab.2 + 1) x + evalRem (Lshift ab j l) (G l) x) := by
      intro l ab hab
      have hle : ab.1 + ab.2 ≤ k - 1 := (Finset.mem_filter.mp hab).2
      have hsh := hasChartWeakJet_shift_d1 hU hk (hG l)
      have hw := chartWeakDerivWord_mono hWsubU (weakDerivMulti_mul_split hU (hJent j l) hsh ab.1 ab.2 hle)
      have heval : ∀ x, evalRem (remXY (fun y => J y j l) ab.2 ab.1) (fun cd => G l (cd.1, cd.2 + 1)) x =
          evalRem (Lshift ab j l) (G l) x := fun x => by
        simp [evalRem, Lshift, List.map_map, Function.comp_def]
      refine ⟨by simpa only [heval] using hw, ?_⟩
      have hGl : Memℒp (G l (ab.1, ab.2 + 1)) p' (volume.restrict W) :=
        (hG l (ab.1, ab.2 + 1) (mem_chartMultiIndices (by omega))).2.mono_measure
          (Measure.restrict_mono hWsubU le_rfl)
      have hJmul : Memℒp (fun x => J x j l * G l (ab.1, ab.2 + 1) x) p' (volume.restrict W) := by
        refine Memℒp.mono (hGl.const_mul MJ)
          (((hJent j l 0).continuousOn.mono hWsubU).aestronglyMeasurable hW.measurableSet |>.mul hGl.1) ?_
        filter_upwards [ae_restrict_mem hW.measurableSet] with x hx
        rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_mul, abs_mul, abs_of_nonneg hMJ0]
        exact mul_le_mul_of_nonneg_right (hMJ x (subset_closure hx) j l) (abs_nonneg _)
      exact hJmul.add (hCrem ⟨ab, hab⟩ j l (G l) fun cd hcd => (hG_km1 l cd hcd).2).1
    have hsum := sumJet_fin hW hp _ _ hmul_jet
    have hcr_eq : (fun x => crv x j) =
        (fun x => G j (1, 0) x + ∑ l : Fin d, J x j l * G l (0, 1) x) := by
      ext x; simp [crv, Matrix.mulVec, dotProduct]
    rw [hcr_eq]
    exact addJet W hW (k - 1) p' hp _ _ _ _ hd0_jet hsum
  -- Top-order L^p bound via crOp_interior_w1p for every ab with ab.1 + ab.2 = k - 1
  have htop_lp : ∀ (ab : ℕ × ℕ), ab.1 + ab.2 = k - 1 → ∀ j : Fin d,
      (eLpNorm (G j (ab.1 + 1, ab.2)) p' (volume.restrict V)).toReal ≤
        Ctop * (chartSobolevNormVec U (k - 1) p' v + chartSobolevNormVec W (k - 1) p' crv) ∧
      (eLpNorm (G j (ab.1, ab.2 + 1)) p' (volume.restrict V)).toReal ≤
        Ctop * (chartSobolevNormVec U (k - 1) p' v + chartSobolevNormVec W (k - 1) p' crv) := by
    intro ab hab j0
    have hab_mem : ab ∈ chartMultiIndices (k - 1) := mem_chartMultiIndices hab.le
    let w : PlaneCoord → Fin d → ℝ := fun x j => G j ab x
    let dw0 : PlaneCoord → Fin d → ℝ := fun x j => G j (ab.1 + 1, ab.2) x
    let dw1 : PlaneCoord → Fin d → ℝ := fun x j => G j (ab.1, ab.2 + 1) x
    have hw_m : ∀ j, Memℒp (fun x => w x j) p' (volume.restrict U) := fun j => (hG_km1 j ab hab_mem).2
    have hdw0_m : ∀ j, Memℒp (fun x => dw0 x j) p' (volume.restrict U) := fun j =>
      (hG j (ab.1 + 1, ab.2) (mem_chartMultiIndices (by omega))).2
    have hdw1_m : ∀ j, Memℒp (fun x => dw1 x j) p' (volume.restrict U) := fun j =>
      (hG j (ab.1, ab.2 + 1) (mem_chartMultiIndices (by omega))).2
    have hraw := hw1p hw_m hdw0_m hdw1_m
      (fun j => chartWeakDeriv_of_jet_d0 hU (hG j) (by omega))
      (fun j => chartWeakDeriv_of_jet_d1 hU (hG j) ab.1 ab.2 (by omega))
    let A : ℝ := (1 + Krem) * (chartSobolevNormVec U (k - 1) p' v + chartSobolevNormVec W (k - 1) p' crv)
    have hA0 : 0 ≤ A := mul_nonneg (by linarith) (add_nonneg hnorm_v_nonneg hnorm_cr_nonneg)
    have hcr_term : ∀ j : Fin d,
        ∫ x in W, |dw0 x j + (J x).mulVec (dw1 x) j| ^ p ≤ A ^ p := by
      intro j
      have hrem_m : ∀ l : Fin d, Memℒp (evalRem (Lshift ab j l) (G l)) p' (volume.restrict W) :=
        fun l => (hCrem ⟨ab, hab_mem⟩ j l (G l) fun cd hcd => (hG_km1 l cd hcd).2).1
      obtain ⟨hsum_m, hsum_le⟩ := eLpNorm_fin_sum_le hp hrem_m
      have hHcr_m : Memℒp (Hcr j ab) p' (volume.restrict W) := (hHcr_jet j ab hab_mem).2
      have hdiff_eq : (fun x => dw0 x j + (J x).mulVec (dw1 x) j) =
          (fun x => Hcr j ab x - ∑ l : Fin d, evalRem (Lshift ab j l) (G l) x) := by
        ext x; simp only [Hcr, dw0, dw1, Matrix.mulVec, dotProduct, Finset.sum_add_distrib]; ring
      have hmem_lhs : Memℒp (fun x => dw0 x j + (J x).mulVec (dw1 x) j) p' (volume.restrict W) := by
        rw [hdiff_eq]; exact hHcr_m.sub hsum_m
      rw [integral_abs_rpow_eq_eLpNorm hp1 hmem_lhs]
      refine Real.rpow_le_rpow ENNReal.toReal_nonneg ?_ hp0.le
      have htri : (eLpNorm (fun x => dw0 x j + (J x).mulVec (dw1 x) j) p' (volume.restrict W)).toReal ≤
          (eLpNorm (Hcr j ab) p' (volume.restrict W)).toReal +
          (eLpNorm (fun x => ∑ l : Fin d, evalRem (Lshift ab j l) (G l) x) p' (volume.restrict W)).toReal := by
        rw [hdiff_eq, ← ENNReal.toReal_add hHcr_m.eLpNorm_ne_top hsum_m.eLpNorm_ne_top]
        exact ENNReal.toReal_mono (ENNReal.add_ne_top.2 ⟨hHcr_m.eLpNorm_ne_top, hsum_m.eLpNorm_ne_top⟩)
          (eLpNorm_sub_le hHcr_m.1 hsum_m.1 hp.1.le)
      have h1 : (eLpNorm (Hcr j ab) p' (volume.restrict W)).toReal ≤
          chartSobolevNormVec W (k - 1) p' crv := by
        have hb := (jetNormBounds W hW (k - 1) p' hp (Hcr j) fun cd hcd => (hHcr_jet j cd hcd).2).1 ab hab_mem
        rw [← norm_eq_jet hW (hHcr_jet j)] at hb
        exact hb.trans (Finset.single_le_sum (f := fun j' => chartSobolevNorm W (k - 1) p' (fun x => crv x j'))
          (fun _ _ => ENNReal.toReal_nonneg) (Finset.mem_univ j))
      have h2 : (eLpNorm (fun x => ∑ l : Fin d, evalRem (Lshift ab j l) (G l) x) p' (volume.restrict W)).toReal ≤
          Ctot * cardKm1 * chartSobolevNormVec U (k - 1) p' v := by
        refine hsum_le.trans ?_
        have h3 : ∑ l : Fin d, (eLpNorm (evalRem (Lshift ab j l) (G l)) p' (volume.restrict W)).toReal ≤
            ∑ l : Fin d, Crem ⟨ab, hab_mem⟩ j l * (cardKm1 * chartSobolevNormVec U (k - 1) p' v) := by
          refine Finset.sum_le_sum fun l _ => ?_
          refine (hCrem ⟨ab, hab_mem⟩ j l (G l) fun cd hcd => (hG_km1 l cd hcd).2).2.trans ?_
          refine mul_le_mul_of_nonneg_left ?_ (hCrem0 _ _ _)
          have hsum_cd : ∑ cd ∈ chartMultiIndices (k - 1), (eLpNorm (G l cd) p' (volume.restrict U)).toReal ≤
              ∑ _cd ∈ chartMultiIndices (k - 1), chartSobolevNormVec U (k - 1) p' v :=
            Finset.sum_le_sum fun cd hcd => hG_lp_km1_vec l cd hcd
          simpa [cardKm1, Finset.sum_const, nsmul_eq_mul] using hsum_cd
        refine h3.trans ?_
        rw [← Finset.sum_mul, ← mul_assoc]
        refine mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right ?_ (Nat.cast_nonneg _)) hnorm_v_nonneg
        have hle_j : ∑ l : Fin d, Crem ⟨ab, hab_mem⟩ j l ≤
            ∑ j' : Fin d, ∑ l : Fin d, Crem ⟨ab, hab_mem⟩ j' l :=
          Finset.single_le_sum (f := fun j' => ∑ l : Fin d, Crem ⟨ab, hab_mem⟩ j' l)
            (fun _ _ => Finset.sum_nonneg fun _ _ => hCrem0 _ _ _) (Finset.mem_univ j)
        exact hle_j.trans (Finset.single_le_sum
          (f := fun ab' => ∑ j' : Fin d, ∑ l : Fin d, Crem ab' j' l)
          (fun _ _ => Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => hCrem0 _ _ _)
          (Finset.mem_univ (⟨ab, hab_mem⟩ : {x // x ∈ chartMultiIndices (k - 1)})))
      have : (eLpNorm (Hcr j ab) p' (volume.restrict W)).toReal +
          (eLpNorm (fun x => ∑ l : Fin d, evalRem (Lshift ab j l) (G l) x) p' (volume.restrict W)).toReal ≤ A := by
        have hcc : 0 ≤ Ctot * cardKm1 := mul_nonneg hCtot0 (Nat.cast_nonneg _)
        dsimp only [A, Krem]; nlinarith
      exact htri.trans this
    have hw_term : ∀ j : Fin d, ∫ x in W, |w x j| ^ p ≤ A ^ p := by
      intro j
      have hmw : Memℒp (fun x => w x j) p' (volume.restrict W) :=
        (hw_m j).mono_measure (Measure.restrict_mono hWsubU le_rfl)
      rw [integral_abs_rpow_eq_eLpNorm hp1 hmw]
      refine Real.rpow_le_rpow ENNReal.toReal_nonneg ?_ hp0.le
      have h1 : (eLpNorm (fun x => w x j) p' (volume.restrict W)).toReal ≤
          (eLpNorm (fun x => w x j) p' (volume.restrict U)).toReal :=
        ENNReal.toReal_mono (hw_m j).eLpNorm_ne_top (eLpNorm_mono_measure _ (Measure.restrict_mono hWsubU le_rfl))
      have h2 := h1.trans (hG_lp_km1_vec j ab hab_mem)
      have hcc : 0 ≤ Ctot * cardKm1 := mul_nonneg hCtot0 (Nat.cast_nonneg _)
      dsimp only [A, Krem]; nlinarith
    have hrhs_le : C1 * ((∑ j : Fin d, ∫ x in W, |dw0 x j + (J x).mulVec (dw1 x) j| ^ p) +
        (∑ j : Fin d, ∫ x in W, |w x j| ^ p)) ≤ (C1 * (2 * (d : ℝ) + 1)) * A ^ p := by
      have hs1 : ∑ j : Fin d, ∫ x in W, |dw0 x j + (J x).mulVec (dw1 x) j| ^ p ≤ (d : ℝ) * A ^ p := by
        simpa [Finset.sum_const, nsmul_eq_mul] using
          Finset.sum_le_sum (s := (Finset.univ : Finset (Fin d))) fun j _ => hcr_term j
      have hs2 : ∑ j : Fin d, ∫ x in W, |w x j| ^ p ≤ (d : ℝ) * A ^ p := by
        simpa [Finset.sum_const, nsmul_eq_mul] using
          Finset.sum_le_sum (s := (Finset.univ : Finset (Fin d))) fun j _ => hw_term j
      have hAp0 : 0 ≤ A ^ p := Real.rpow_nonneg hA0 p
      nlinarith
    have hboth := hraw.trans hrhs_le
    have hsingle : (∫ x in V, |dw0 x j0| ^ p) + (∫ x in V, |dw1 x j0| ^ p) ≤
        (C1 * (2 * (d : ℝ) + 1)) * A ^ p :=
      (Finset.single_le_sum (f := fun j => (∫ x in V, |dw0 x j| ^ p) + (∫ x in V, |dw1 x j| ^ p))
        (fun _ _ => add_nonneg (integral_nonneg fun _ => Real.rpow_nonneg (abs_nonneg _) _)
          (integral_nonneg fun _ => Real.rpow_nonneg (abs_nonneg _) _)) (Finset.mem_univ j0)).trans hboth
    have htake : ∀ {x : ℝ}, 0 ≤ x → x ^ p ≤ (C1 * (2 * (d : ℝ) + 1)) * A ^ p →
        x ≤ Ctop * (chartSobolevNormVec U (k - 1) p' v + chartSobolevNormVec W (k - 1) p' crv) := by
      intro x hx0 hxp
      have hr := Real.rpow_le_rpow (Real.rpow_nonneg hx0 p) hxp (by positivity : 0 ≤ 1 / p)
      rw [← Real.rpow_mul hx0, mul_one_div_cancel hp0.ne', Real.rpow_one,
          Real.mul_rpow (by positivity) (Real.rpow_nonneg hA0 p),
          ← Real.rpow_mul hA0, mul_one_div_cancel hp0.ne', Real.rpow_one] at hr
      simpa only [Ctop, A, mul_assoc] using hr
    have h0V : Memℒp (fun x => dw0 x j0) p' (volume.restrict V) :=
      (hdw0_m j0).mono_measure (Measure.restrict_mono hVsubU le_rfl)
    have h1V : Memℒp (fun x => dw1 x j0) p' (volume.restrict V) :=
      (hdw1_m j0).mono_measure (Measure.restrict_mono hVsubU le_rfl)
    rw [integral_abs_rpow_eq_eLpNorm hp1 h0V, integral_abs_rpow_eq_eLpNorm hp1 h1V] at hsingle
    exact ⟨htake ENNReal.toReal_nonneg (le_trans (le_add_of_nonneg_right (Real.rpow_nonneg ENNReal.toReal_nonneg p)) hsingle),
      htake ENNReal.toReal_nonneg (le_trans (le_add_of_nonneg_left (Real.rpow_nonneg ENNReal.toReal_nonneg p)) hsingle)⟩
  -- Assemble chartSobolevNormVec V k p' v from all multi-indices cd ∈ chartMultiIndices k
  have hcomp : ∀ j : Fin d, chartSobolevNorm V k p' (fun x => v x j) ≤
      cardK * (1 + Ctop) * (chartSobolevNormVec U (k - 1) p' v + chartSobolevNormVec W (k - 1) p' crv) := by
    intro j
    have hGV := hasChartWeakJet_mono hVsubU (hG j)
    rw [norm_eq_jet hV hGV]
    refine (jetNormBounds V hV k p' hp (G j) fun cd hcd => (hGV cd hcd).2).2.trans ?_
    have hterm : ∀ cd ∈ chartMultiIndices k,
        (eLpNorm (G j cd) p' (volume.restrict V)).toReal ≤
          (1 + Ctop) * (chartSobolevNormVec U (k - 1) p' v + chartSobolevNormVec W (k - 1) p' crv) := by
      intro cd hcd
      have hle : cd.1 + cd.2 ≤ k := (Finset.mem_filter.mp hcd).2
      by_cases hlow : cd.1 + cd.2 ≤ k - 1
      · have h1 : (eLpNorm (G j cd) p' (volume.restrict V)).toReal ≤
            (eLpNorm (G j cd) p' (volume.restrict U)).toReal :=
          ENNReal.toReal_mono (hG j cd hcd).2.eLpNorm_ne_top
            (eLpNorm_mono_measure _ (Measure.restrict_mono hVsubU le_rfl))
        have h2 := h1.trans (hG_lp_km1_vec j cd (mem_chartMultiIndices hlow))
        nlinarith
      · have heq : cd.1 + cd.2 = k := by omega
        by_cases h1 : 1 ≤ cd.1
        · have := (htop_lp (cd.1 - 1, cd.2) (by omega) j).1
          have hcd_eq : (cd.1 - 1 + 1, cd.2) = cd := Prod.ext (by omega) rfl
          rw [hcd_eq] at this; nlinarith
        · have := (htop_lp (cd.1, cd.2 - 1) (by omega) j).2
          have hcd_eq : (cd.1, cd.2 - 1 + 1) = cd := Prod.ext rfl (by omega)
          rw [hcd_eq] at this; nlinarith
    simpa [cardK, Finset.sum_const, nsmul_eq_mul, mul_assoc] using Finset.sum_le_sum hterm
  calc chartSobolevNormVec V k p' v
      = ∑ j : Fin d, chartSobolevNorm V k p' (fun x => v x j) := rfl
    _ ≤ ∑ _j : Fin d, cardK * (1 + Ctop) *
          (chartSobolevNormVec U (k - 1) p' v + chartSobolevNormVec W (k - 1) p' crv) :=
        Finset.sum_le_sum fun j _ => hcomp j
    _ = (d : ℝ) * cardK * (1 + Ctop) *
          (chartSobolevNormVec U (k - 1) p' v + chartSobolevNormVec W (k - 1) p' crv) := by
        simp [Finset.sum_const, nsmul_eq_mul, mul_assoc]
    _ ≤ Cfin * (chartSobolevNormVec U (k - 1) p' v + chartSobolevNormVec W (k - 1) p' crv) := by
        dsimp only [Cfin]; nlinarith

end ImplicitAtlas.Impl.Full.GW.AtlasRegularity.Change.Down.ClosedRange

end
