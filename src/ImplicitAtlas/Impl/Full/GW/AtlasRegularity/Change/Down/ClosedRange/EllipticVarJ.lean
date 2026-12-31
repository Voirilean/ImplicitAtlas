import ImplicitAtlas.Impl.Full.GW.AtlasRegularity.Change.Down.ClosedRange.EllipticSystemLp

/-!
Variable-coefficient `L^p(ℝ²)` interior Calderón-Zygmund estimate for `∂₁ v + J(x) ∂₂ v`
(`J(x)² = -1`, `J` continuous on open `U`) via freezing coefficients and a finite partition of unity.
-/

noncomputable section

namespace ImplicitAtlas.Impl.Full.GW.AtlasRegularity.Change.Down.ClosedRange

open MeasureTheory Set Filter Topology Real

private lemma abs_rpow_add_le {p : ℝ} (hp1 : 1 < p) (a b : ℝ) :
    |a + b| ^ p ≤ 2 ^ p * (|a| ^ p + |b| ^ p) := by
  have h1 : |a + b| ≤ |a| + |b| := abs_add_le a b
  have hm : |a| + |b| ≤ 2 * max |a| |b| := by linarith [le_max_left |a| |b|, le_max_right |a| |b|]
  calc |a + b| ^ p ≤ (2 * max |a| |b|) ^ p := rpow_le_rpow (abs_nonneg _) (h1.trans hm) (by linarith)
    _ = 2 ^ p * (max |a| |b|) ^ p := mul_rpow (by norm_num) (le_max_of_le_left (abs_nonneg _))
    _ ≤ 2 ^ p * (|a| ^ p + |b| ^ p) := by
        gcongr; rcases max_choice |a| |b| with h | h <;> rw [h]
        · linarith [rpow_nonneg (abs_nonneg b) p]
        · linarith [rpow_nonneg (abs_nonneg a) p]

/-- Freezing-coefficients `L^p` estimate on a sufficiently small ball `B(x₀, r) ⊆ U`. -/
theorem varJ_ball_lp_le {d : ℕ} {p : ℝ} (hp1 : 1 < p)
    {U : Set (ℝ × ℝ)} (hU : IsOpen U)
    {J : ℝ × ℝ → Matrix (Fin d) (Fin d) ℝ}
    (hJ_cont : ContinuousOn J U) (hJ_sq : ∀ x ∈ U, J x * J x = -1)
    {x₀ : ℝ × ℝ} (hx₀ : x₀ ∈ U) :
    ∃ r C : ℝ, 0 < r ∧ 0 < C ∧ Metric.ball x₀ r ⊆ U ∧
      ∀ {v : ℝ × ℝ → (Fin d → ℝ)}, ContDiff ℝ 5 v → HasCompactSupport v →
        tsupport v ⊆ Metric.ball x₀ r →
        (∑ j : Fin d, ((∫ x : ℝ × ℝ, |d1R v x j| ^ p) + (∫ x : ℝ × ℝ, |d2R v x j| ^ p))) ≤
          C * ∑ j : Fin d, ∫ x : ℝ × ℝ, |crOp J v x j| ^ p := by
  obtain ⟨C₀, hC₀, hconst⟩ := constJ_lp_le hp1 (J x₀) (hJ_sq x₀ hx₀)
  let A : ℝ := C₀ * 2 ^ p * (d : ℝ) * ((d : ℝ) ^ p) + 1
  have hA_pos : 0 < A := by positivity
  let δ : ℝ := (1 / (2 * A)) ^ (1 / p)
  have hδ_pos : 0 < δ := rpow_pos_of_pos (by positivity) _
  have hδ_pow : δ ^ p = 1 / (2 * A) := by
    dsimp only [δ]
    rw [← rpow_mul (by positivity), one_div_mul_cancel (by linarith : p ≠ 0), rpow_one]
  have hnhds : {x | x ∈ U ∧ ∀ j k : Fin d, |J x₀ j k - J x j k| < δ} ∈ 𝓝 x₀ := by
    have h1 : U ∈ 𝓝 x₀ := hU.mem_nhds hx₀
    have h2 : ∀ j k : Fin d, {x | |J x₀ j k - J x j k| < δ} ∈ 𝓝 x₀ := fun j k => by
      have hc : ContinuousAt (fun x => |J x₀ j k - J x j k|) x₀ :=
        (continuousAt_const.sub
          (((continuous_apply k).comp (continuous_apply j)).continuousAt.comp
            (hJ_cont.continuousAt h1))).abs
      have h0 : |J x₀ j k - J x₀ j k| < δ := by simpa using hδ_pos
      exact hc.preimage_mem_nhds (isOpen_Iio.mem_nhds h0)
    have hall : (⋂ j : Fin d, ⋂ k : Fin d, {x | |J x₀ j k - J x j k| < δ}) ∈ 𝓝 x₀ :=
      Filter.iInter_mem.mpr fun j => Filter.iInter_mem.mpr fun k => h2 j k
    filter_upwards [h1, hall] with x hxU hxJ
    exact ⟨hxU, fun j k => by
      have := Set.mem_iInter.mp (Set.mem_iInter.mp hxJ j) k; exact this⟩
  obtain ⟨r, hr_pos, hr_sub⟩ := Metric.mem_nhds_iff.mp hnhds
  refine ⟨r, 2 * C₀ * 2 ^ p, hr_pos, by positivity, fun x hx => (hr_sub hx).1, fun {v} hv hsupp htsupp => ?_⟩
  have hd2_int : ∀ k : Fin d, Integrable (fun x : ℝ × ℝ => |d2R v x k| ^ p) volume := fun k =>
    integrable_abs_rpow_of_compact hp1 (contDiff_d2R (n := 4) hv k).continuous (hasCompactSupport_d2R hsupp k)
  have hcrJ_supp : ∀ j : Fin d, HasCompactSupport (fun x => crOp J v x j) := fun j =>
    HasCompactSupport.of_support_subset_isCompact hsupp.isCompact fun x hx => by
      by_contra hnot
      have h10 : d1R v x j = 0 := by
        have h0 : (fun s => v (s, x.2) j) =ᶠ[𝓝 x.1] fun _ => 0 := by
          filter_upwards [((isClosed_tsupport v).isOpen_compl.preimage (continuous_id.prod_mk continuous_const)).mem_nhds hnot]
            with s hs; exact congr_fun (image_eq_zero_of_nmem_tsupport hs) _
        unfold d1R; rw [h0.deriv_eq, deriv_const]
      have h20 : ∀ m, d2R v x m = 0 := fun m => by
        have h0 : (fun t => v (x.1, t) m) =ᶠ[𝓝 x.2] fun _ => 0 := by
          filter_upwards [((isClosed_tsupport v).isOpen_compl.preimage (continuous_const.prod_mk continuous_id)).mem_nhds hnot]
            with t ht; exact congr_fun (image_eq_zero_of_nmem_tsupport ht) _
        unfold d2R; rw [h0.deriv_eq, deriv_const]
      exact hx (by unfold crOp; simp [Matrix.mulVec, dotProduct, h10, h20])
  have hcrJ_cont : ∀ j : Fin d, Continuous (fun x => crOp J v x j) := fun j => by
    rw [continuous_iff_continuousAt]; intro x
    by_cases hx : x ∈ Metric.ball x₀ r
    · have hJx : ContinuousAt J x := hJ_cont.continuousAt (hU.mem_nhds (hr_sub hx).1)
      have h1 : ContinuousAt (fun y => d1R v y j) x := (contDiff_d1R (n := 4) hv j).continuous.continuousAt
      have h2 : ContinuousAt (fun y => ∑ k : Fin d, J y j k * d2R v y k) x := by
        have hterm : ∀ k : Fin d, ContinuousAt (fun y => J y j k * d2R v y k) x := fun k =>
          (((continuous_apply k).comp (continuous_apply j)).continuousAt.comp hJx).mul
            (contDiff_d2R (n := 4) hv k).continuous.continuousAt
        exact Finset.induction_on (Finset.univ : Finset (Fin d))
          (by simpa using (continuousAt_const (y := (0 : ℝ))))
          (fun k s hk ih => by simpa only [Finset.sum_insert hk] using (hterm k).add ih)
      simpa only [crOp, Pi.add_apply, Matrix.mulVec, dotProduct] using h1.add h2
    · have hnot : x ∉ tsupport v := fun hm => hx (htsupp hm)
      have hev : (fun y => crOp J v y j) =ᶠ[𝓝 x] fun _ => 0 := by
        filter_upwards [(isClosed_tsupport v).isOpen_compl.mem_nhds hnot] with y hy
        have h10 : d1R v y j = 0 := by
          have h0 : (fun s => v (s, y.2) j) =ᶠ[𝓝 y.1] fun _ => 0 := by
            filter_upwards [((isClosed_tsupport v).isOpen_compl.preimage (continuous_id.prod_mk continuous_const)).mem_nhds hy]
              with s hs; exact congr_fun (image_eq_zero_of_nmem_tsupport hs) _
          unfold d1R; rw [h0.deriv_eq, deriv_const]
        have h20 : ∀ m, d2R v y m = 0 := fun m => by
          have h0 : (fun t => v (y.1, t) m) =ᶠ[𝓝 y.2] fun _ => 0 := by
            filter_upwards [((isClosed_tsupport v).isOpen_compl.preimage (continuous_const.prod_mk continuous_id)).mem_nhds hy]
              with t ht; exact congr_fun (image_eq_zero_of_nmem_tsupport ht) _
          unfold d2R; rw [h0.deriv_eq, deriv_const]
        unfold crOp; simp [Matrix.mulVec, dotProduct, h10, h20]
      exact continuousAt_const.congr hev.symm
  have hcrJ_int : ∀ j : Fin d, Integrable (fun x : ℝ × ℝ => |crOp J v x j| ^ p) volume := fun j =>
    integrable_abs_rpow_of_compact hp1 (hcrJ_cont j) (hcrJ_supp j)
  have hcr0_int : ∀ j : Fin d, Integrable (fun x : ℝ × ℝ => |crOp (fun _ => J x₀) v x j| ^ p) volume := fun j => by
    have hcd : Continuous (fun x => crOp (fun _ => J x₀) v x j) := by
      unfold crOp; simp only [Pi.add_apply, Matrix.mulVec, dotProduct]
      exact (contDiff_d1R (n := 4) hv j).continuous.add
        (continuous_finset_sum _ fun m _ => continuous_const.mul (contDiff_d2R (n := 4) hv m).continuous)
    have hcs : HasCompactSupport (fun x => crOp (fun _ => J x₀) v x j) :=
      HasCompactSupport.of_support_subset_isCompact hsupp.isCompact fun x hx => by
        by_contra hnot
        have h10 : d1R v x j = 0 := by
          have h0 : (fun s => v (s, x.2) j) =ᶠ[𝓝 x.1] fun _ => 0 := by
            filter_upwards [((isClosed_tsupport v).isOpen_compl.preimage (continuous_id.prod_mk continuous_const)).mem_nhds hnot]
              with s hs; exact congr_fun (image_eq_zero_of_nmem_tsupport hs) _
          unfold d1R; rw [h0.deriv_eq, deriv_const]
        have h20 : ∀ m, d2R v x m = 0 := fun m => by
          have h0 : (fun t => v (x.1, t) m) =ᶠ[𝓝 x.2] fun _ => 0 := by
            filter_upwards [((isClosed_tsupport v).isOpen_compl.preimage (continuous_const.prod_mk continuous_id)).mem_nhds hnot]
              with t ht; exact congr_fun (image_eq_zero_of_nmem_tsupport ht) _
          unfold d2R; rw [h0.deriv_eq, deriv_const]
        exact hx (by unfold crOp; simp [Matrix.mulVec, dotProduct, h10, h20])
    exact integrable_abs_rpow_of_compact hp1 hcd hcs
  have hpt : ∀ (j : Fin d) (x : ℝ × ℝ),
      |crOp (fun _ => J x₀) v x j| ^ p ≤
        2 ^ p * |crOp J v x j| ^ p + 2 ^ p * (δ ^ p * ((d : ℝ) ^ p)) * ∑ k : Fin d, |d2R v x k| ^ p := fun j x => by
    by_cases hx : x ∈ Metric.ball x₀ r
    · have hdecomp : crOp (fun _ => J x₀) v x j =
          crOp J v x j + ∑ k : Fin d, (J x₀ j k - J x j k) * d2R v x k := by
        unfold crOp; simp only [Pi.add_apply, Matrix.mulVec, dotProduct, sub_mul, Finset.sum_sub_distrib]; ring
      have herr : |∑ k : Fin d, (J x₀ j k - J x j k) * d2R v x k| ≤ δ * ∑ k : Fin d, |d2R v x k| := by
        rw [Finset.mul_sum]
        exact (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun k _ => by
          rw [abs_mul]; exact mul_le_mul_of_nonneg_right ((hr_sub hx).2 j k).le (abs_nonneg _))
      have herr_p : |∑ k : Fin d, (J x₀ j k - J x j k) * d2R v x k| ^ p ≤
          δ ^ p * ((d : ℝ) ^ p) * ∑ k : Fin d, |d2R v x k| ^ p := by
        calc |∑ k : Fin d, (J x₀ j k - J x j k) * d2R v x k| ^ p
            ≤ (δ * ∑ k : Fin d, |d2R v x k|) ^ p := rpow_le_rpow (abs_nonneg _) herr (by linarith)
          _ = δ ^ p * (∑ k : Fin d, |d2R v x k|) ^ p := mul_rpow hδ_pos.le (Finset.sum_nonneg fun _ _ => abs_nonneg _)
          _ ≤ δ ^ p * (((d : ℝ) ^ p) * ∑ k : Fin d, |d2R v x k| ^ p) := by
              gcongr; simpa only [Finset.card_univ, Fintype.card_fin] using
                rpow_finset_sum_le Finset.univ hp1 (fun k _ => abs_nonneg (d2R v x k))
          _ = δ ^ p * ((d : ℝ) ^ p) * ∑ k : Fin d, |d2R v x k| ^ p := by ring
      rw [hdecomp]
      have h2 := abs_rpow_add_le hp1 (crOp J v x j) (∑ k : Fin d, (J x₀ j k - J x j k) * d2R v x k)
      calc |crOp J v x j + ∑ k : Fin d, (J x₀ j k - J x j k) * d2R v x k| ^ p
          ≤ 2 ^ p * (|crOp J v x j| ^ p + |∑ k : Fin d, (J x₀ j k - J x j k) * d2R v x k| ^ p) := h2
        _ ≤ 2 ^ p * (|crOp J v x j| ^ p + δ ^ p * ((d : ℝ) ^ p) * ∑ k : Fin d, |d2R v x k| ^ p) := by gcongr
        _ = 2 ^ p * |crOp J v x j| ^ p + 2 ^ p * (δ ^ p * ((d : ℝ) ^ p)) * ∑ k : Fin d, |d2R v x k| ^ p := by ring
    · have hnot : x ∉ tsupport v := fun hm => hx (htsupp hm)
      have h10 : d1R v x j = 0 := by
        have h0 : (fun s => v (s, x.2) j) =ᶠ[𝓝 x.1] fun _ => 0 := by
          filter_upwards [((isClosed_tsupport v).isOpen_compl.preimage (continuous_id.prod_mk continuous_const)).mem_nhds hnot]
            with s hs; exact congr_fun (image_eq_zero_of_nmem_tsupport hs) _
        unfold d1R; rw [h0.deriv_eq, deriv_const]
      have h20 : ∀ m, d2R v x m = 0 := fun m => by
        have h0 : (fun t => v (x.1, t) m) =ᶠ[𝓝 x.2] fun _ => 0 := by
          filter_upwards [((isClosed_tsupport v).isOpen_compl.preimage (continuous_const.prod_mk continuous_id)).mem_nhds hnot]
            with t ht; exact congr_fun (image_eq_zero_of_nmem_tsupport ht) _
        unfold d2R; rw [h0.deriv_eq, deriv_const]
      have hlhs : crOp (fun _ => J x₀) v x j = 0 := by unfold crOp; simp [Matrix.mulVec, dotProduct, h10, h20]
      rw [hlhs, abs_zero, Real.zero_rpow (by linarith : p ≠ 0)]
      exact add_nonneg (mul_nonneg (rpow_nonneg (by norm_num) _) (rpow_nonneg (abs_nonneg _) _))
        (mul_nonneg (mul_nonneg (rpow_nonneg (by norm_num) _) (mul_nonneg (rpow_nonneg hδ_pos.le _) (rpow_nonneg (Nat.cast_nonneg _) _)))
          (Finset.sum_nonneg fun _ _ => rpow_nonneg (abs_nonneg _) _))
  have hint_j : ∀ j : Fin d,
      ∫ x : ℝ × ℝ, |crOp (fun _ => J x₀) v x j| ^ p ≤
        2 ^ p * (∫ x : ℝ × ℝ, |crOp J v x j| ^ p) +
        2 ^ p * (δ ^ p * ((d : ℝ) ^ p)) * ∑ k : Fin d, ∫ x : ℝ × ℝ, |d2R v x k| ^ p := fun j => by
    calc ∫ x, |crOp (fun _ => J x₀) v x j| ^ p
        ≤ ∫ x, (2 ^ p * |crOp J v x j| ^ p + 2 ^ p * (δ ^ p * ((d : ℝ) ^ p)) * ∑ k : Fin d, |d2R v x k| ^ p) :=
          integral_mono (hcr0_int j)
            (((hcrJ_int j).const_mul _).add ((integrable_finset_sum _ fun k _ => hd2_int k).const_mul _)) (hpt j)
      _ = 2 ^ p * (∫ x, |crOp J v x j| ^ p) +
          2 ^ p * (δ ^ p * ((d : ℝ) ^ p)) * ∑ k : Fin d, ∫ x, |d2R v x k| ^ p := by
          rw [integral_add ((hcrJ_int j).const_mul _) ((integrable_finset_sum _ fun k _ => hd2_int k).const_mul _),
              integral_mul_left, integral_mul_left, integral_finset_sum _ fun k _ => hd2_int k]
  have hS : ∑ j : Fin d, ((∫ x : ℝ × ℝ, |d1R v x j| ^ p) + (∫ x : ℝ × ℝ, |d2R v x j| ^ p)) ≤
      C₀ * 2 ^ p * (∑ j : Fin d, ∫ x : ℝ × ℝ, |crOp J v x j| ^ p) +
      (C₀ * 2 ^ p * (d : ℝ) * ((d : ℝ) ^ p) * δ ^ p) *
        (∑ j : Fin d, ((∫ x : ℝ × ℝ, |d1R v x j| ^ p) + (∫ x : ℝ × ℝ, |d2R v x j| ^ p))) := by
    have hsum_cr := Finset.sum_le_sum fun j (_ : j ∈ Finset.univ) => hint_j j
    rw [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at hsum_cr
    have hd2_le : ∑ k : Fin d, ∫ x : ℝ × ℝ, |d2R v x k| ^ p ≤
        ∑ j : Fin d, ((∫ x : ℝ × ℝ, |d1R v x j| ^ p) + (∫ x : ℝ × ℝ, |d2R v x j| ^ p)) :=
      Finset.sum_le_sum fun j _ => le_add_of_nonneg_left (integral_nonneg fun _ => rpow_nonneg (abs_nonneg _) _)
    have h1 := (hconst hv hsupp).trans (mul_le_mul_of_nonneg_left hsum_cr hC₀.le)
    have hcoeff_nn : 0 ≤ C₀ * ((d : ℝ) * (2 ^ p * (δ ^ p * (d : ℝ) ^ p))) := by positivity
    calc ∑ j : Fin d, ((∫ x, |d1R v x j| ^ p) + (∫ x, |d2R v x j| ^ p))
        ≤ C₀ * (2 ^ p * (∑ j : Fin d, ∫ x, |crOp J v x j| ^ p) +
            (d : ℝ) * (2 ^ p * (δ ^ p * ((d : ℝ) ^ p)) * ∑ k : Fin d, ∫ x, |d2R v x k| ^ p)) := h1
      _ = C₀ * 2 ^ p * (∑ j : Fin d, ∫ x, |crOp J v x j| ^ p) +
          C₀ * ((d : ℝ) * (2 ^ p * (δ ^ p * ((d : ℝ) ^ p)))) * (∑ k : Fin d, ∫ x, |d2R v x k| ^ p) := by ring
      _ ≤ C₀ * 2 ^ p * (∑ j : Fin d, ∫ x, |crOp J v x j| ^ p) +
          C₀ * ((d : ℝ) * (2 ^ p * (δ ^ p * ((d : ℝ) ^ p)))) *
            (∑ j : Fin d, ((∫ x, |d1R v x j| ^ p) + (∫ x, |d2R v x j| ^ p))) := by gcongr
      _ = _ := by ring
  have hhalf : C₀ * 2 ^ p * (d : ℝ) * ((d : ℝ) ^ p) * δ ^ p ≤ 1 / 2 := by
    rw [hδ_pow]
    have hlt : C₀ * 2 ^ p * (d : ℝ) * ((d : ℝ) ^ p) ≤ A := by dsimp only [A]; linarith
    calc C₀ * 2 ^ p * (d : ℝ) * ((d : ℝ) ^ p) * (1 / (2 * A))
        ≤ A * (1 / (2 * A)) := mul_le_mul_of_nonneg_right hlt (by positivity)
      _ = 1 / 2 := by field_simp [hA_pos.ne']; ring
  have hL_nn : 0 ≤ ∑ j : Fin d, ((∫ x : ℝ × ℝ, |d1R v x j| ^ p) + (∫ x : ℝ × ℝ, |d2R v x j| ^ p)) :=
    Finset.sum_nonneg fun _ _ => add_nonneg (integral_nonneg fun _ => rpow_nonneg (abs_nonneg _) _)
      (integral_nonneg fun _ => rpow_nonneg (abs_nonneg _) _)
  nlinarith

end ImplicitAtlas.Impl.Full.GW.AtlasRegularity.Change.Down.ClosedRange

end
