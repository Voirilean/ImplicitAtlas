import ImplicitAtlas.Impl.Full.GW.AtlasRegularity.Change.Down.ClosedRange.DbarLp

/-!
Constant-coefficient `L^p(ℝ²)` Calderón-Zygmund estimate for real Cauchy-Riemann systems
`∂₁ v + J₀ ∂₂ v` with `J₀² = -1`.
-/

noncomputable section

namespace ImplicitAtlas.Impl.Full.GW.AtlasRegularity.Change.Down.ClosedRange

open MeasureTheory Set Filter Topology Real

/-- First partial derivative of a real vector-valued function on `ℝ × ℝ`. -/
def d1R {d : ℕ} (v : ℝ × ℝ → (Fin d → ℝ)) (x : ℝ × ℝ) (j : Fin d) : ℝ :=
  deriv (fun s : ℝ => v (s, x.2) j) x.1

/-- Second partial derivative of a real vector-valued function on `ℝ × ℝ`. -/
def d2R {d : ℕ} (v : ℝ × ℝ → (Fin d → ℝ)) (x : ℝ × ℝ) (j : Fin d) : ℝ :=
  deriv (fun t : ℝ => v (x.1, t) j) x.2

/-- Real Cauchy-Riemann operator `∂₁ v + J(x) ∂₂ v`. -/
def crOp {d : ℕ} (J : ℝ × ℝ → Matrix (Fin d) (Fin d) ℝ) (v : ℝ × ℝ → (Fin d → ℝ))
    (x : ℝ × ℝ) : Fin d → ℝ :=
  d1R v x + (J x).mulVec (d2R v x)

lemma abs_re_le_norm_complex (z : ℂ) : |z.re| ≤ ‖z‖ := by
  have h : (2 : ℝ) * |z.re| ≤ 2 * ‖z‖ := by
    have h2 : ((2 * z.re : ℝ) : ℂ) = z + star z := by
      apply Complex.ext <;> simp; ring
    calc (2 : ℝ) * |z.re| = |2 * z.re| := by rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
      _ = ‖((2 * z.re : ℝ) : ℂ)‖ := by rw [Complex.norm_real, Real.norm_eq_abs]
      _ = ‖z + star z‖ := by rw [h2]
      _ ≤ ‖z‖ + ‖star z‖ := norm_add_le _ _
      _ = 2 * ‖z‖ := by rw [norm_star]; ring
  linarith

lemma rpow_finset_sum_le {ι : Type*} (s : Finset ι) {p : ℝ} (hp1 : 1 < p)
    {f : ι → ℝ} (hf : ∀ i ∈ s, 0 ≤ f i) :
    (∑ i ∈ s, f i) ^ p ≤ ((s.card : ℝ) ^ p) * ∑ i ∈ s, (f i) ^ p := by
  rcases s.eq_empty_or_nonempty with rfl | hne
  · simp [Real.zero_rpow (by linarith : p ≠ 0)]
  · obtain ⟨m, hm, hmax⟩ := s.exists_max_image f hne
    have hfm0 : 0 ≤ f m := hf m hm
    have hsum_le : ∑ i ∈ s, f i ≤ (s.card : ℝ) * f m := by
      calc ∑ i ∈ s, f i ≤ ∑ _i ∈ s, f m := Finset.sum_le_sum hmax
        _ = (s.card : ℝ) * f m := by simp
    have h1 : (∑ i ∈ s, f i) ^ p ≤ ((s.card : ℝ) * f m) ^ p :=
      rpow_le_rpow (Finset.sum_nonneg hf) hsum_le (by linarith)
    rw [mul_rpow (Nat.cast_nonneg _) hfm0] at h1
    exact h1.trans (mul_le_mul_of_nonneg_left
      (Finset.single_le_sum (f := fun i => (f i) ^ p) (fun i hi => rpow_nonneg (hf i hi) p) hm)
      (rpow_nonneg (Nat.cast_nonneg _) p))

lemma contDiff_d1R {d n : ℕ} {v : ℝ × ℝ → (Fin d → ℝ)} (hv : ContDiff ℝ (n + 1) v) (j : Fin d) :
    ContDiff ℝ n (fun x => d1R v x j) := by
  have hvj : ContDiff ℝ (n + 1) (fun x => v x j) := (contDiff_apply ℝ ℝ j).comp hv
  have heq : (fun x => d1R v x j) = fun x => fderiv ℝ (fun y => v y j) x (1, 0) := by
    ext x
    exact ((hvj.differentiable (by norm_cast; omega) x).hasFDerivAt.comp_hasDerivAt x.1
      ((hasDerivAt_id x.1).prod (hasDerivAt_const x.1 x.2))).deriv
  rw [heq]; exact (hvj.fderiv_right (by norm_cast)).clm_apply contDiff_const

lemma contDiff_d2R {d n : ℕ} {v : ℝ × ℝ → (Fin d → ℝ)} (hv : ContDiff ℝ (n + 1) v) (j : Fin d) :
    ContDiff ℝ n (fun x => d2R v x j) := by
  have hvj : ContDiff ℝ (n + 1) (fun x => v x j) := (contDiff_apply ℝ ℝ j).comp hv
  have heq : (fun x => d2R v x j) = fun x => fderiv ℝ (fun y => v y j) x (0, 1) := by
    ext x
    exact ((hvj.differentiable (by norm_cast; omega) x).hasFDerivAt.comp_hasDerivAt x.2
      ((hasDerivAt_const x.2 x.1).prod (hasDerivAt_id x.2))).deriv
  rw [heq]; exact (hvj.fderiv_right (by norm_cast)).clm_apply contDiff_const

lemma hasCompactSupport_d1R {d : ℕ} {v : ℝ × ℝ → (Fin d → ℝ)} (hsupp : HasCompactSupport v) (j : Fin d) :
    HasCompactSupport (fun x => d1R v x j) := by
  refine HasCompactSupport.of_support_subset_isCompact hsupp.isCompact fun x hx => ?_
  by_contra hnot
  have h0 : (fun s => v (s, x.2) j) =ᶠ[𝓝 x.1] fun _ => 0 := by
    filter_upwards [((isClosed_tsupport v).isOpen_compl.preimage (continuous_id.prod_mk continuous_const)).mem_nhds hnot]
      with s hs; exact congr_fun (image_eq_zero_of_nmem_tsupport hs) _
  exact hx (by dsimp only; unfold d1R; rw [h0.deriv_eq, deriv_const])

lemma hasCompactSupport_d2R {d : ℕ} {v : ℝ × ℝ → (Fin d → ℝ)} (hsupp : HasCompactSupport v) (j : Fin d) :
    HasCompactSupport (fun x => d2R v x j) := by
  refine HasCompactSupport.of_support_subset_isCompact hsupp.isCompact fun x hx => ?_
  by_contra hnot
  have h0 : (fun t => v (x.1, t) j) =ᶠ[𝓝 x.2] fun _ => 0 := by
    filter_upwards [((isClosed_tsupport v).isOpen_compl.preimage (continuous_const.prod_mk continuous_id)).mem_nhds hnot]
      with t ht; exact congr_fun (image_eq_zero_of_nmem_tsupport ht) _
  exact hx (by dsimp only; unfold d2R; rw [h0.deriv_eq, deriv_const])

lemma integrable_abs_rpow_of_compact {p : ℝ} (hp1 : 1 < p) {f : ℝ × ℝ → ℝ}
    (hfc : Continuous f) (hfs : HasCompactSupport f) :
    Integrable (fun x : ℝ × ℝ => |f x| ^ p) volume :=
  (hfc.abs.rpow_const (fun _ => Or.inr (by linarith))).integrable_of_hasCompactSupport
    (HasCompactSupport.of_support_subset_isCompact hfs.isCompact fun x hx => by
      by_contra hnot; exact hx (by simp [image_eq_zero_of_nmem_tsupport hnot, Real.zero_rpow (by linarith : p ≠ 0)]))

/-- Constant-coefficient `L^p(ℝ²)` Calderón-Zygmund estimate for `∂₁ v + J₀ ∂₂ v` with `J₀² = -1`. -/
theorem constJ_lp_le {d : ℕ} {p : ℝ} (hp1 : 1 < p) (J₀ : Matrix (Fin d) (Fin d) ℝ) (hJ₀ : J₀ * J₀ = -1) :
    ∃ C : ℝ, 0 < C ∧ ∀ {v : ℝ × ℝ → (Fin d → ℝ)}, ContDiff ℝ 5 v → HasCompactSupport v →
      (∑ j : Fin d, ((∫ x : ℝ × ℝ, |d1R v x j| ^ p) + (∫ x : ℝ × ℝ, |d2R v x j| ^ p))) ≤
        C * ∑ j : Fin d, ∫ x : ℝ × ℝ, |crOp (fun _ => J₀) v x j| ^ p := by
  obtain ⟨C₀, hC₀, hCR⟩ := dbarC_lp_le hp1
  let M : ℝ := 1 + ∑ j : Fin d, ∑ k : Fin d, |J₀ j k|
  have hM_pos : 0 < M := by
    have h0 : 0 ≤ ∑ j : Fin d, ∑ k : Fin d, |J₀ j k| :=
      Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => abs_nonneg _
    dsimp only [M]; linarith
  let K : ℝ := C₀ * (d : ℝ) * (M * (d : ℝ)) ^ p + 1
  refine ⟨K, by positivity, fun {v} hv hsupp => ?_⟩
  let w : Fin d → ℝ × ℝ → ℂ := fun j x =>
    ((v x j : ℝ) : ℂ) - Complex.I * ((J₀.mulVec (v x) j : ℝ) : ℂ)
  have hw_cd : ∀ j, ContDiff ℝ 5 (w j) := fun j => by
    have hvj : ContDiff ℝ 5 (fun x => v x j) := (contDiff_apply ℝ ℝ j).comp hv
    have hJv : ContDiff ℝ 5 (fun x => J₀.mulVec (v x) j) := by
      simp only [Matrix.mulVec, dotProduct]
      exact ContDiff.sum fun k _ => contDiff_const.mul ((contDiff_apply ℝ ℝ k).comp hv)
    exact (Complex.ofRealCLM.contDiff.comp hvj).sub (contDiff_const.mul (Complex.ofRealCLM.contDiff.comp hJv))
  have hw_supp : ∀ j, HasCompactSupport (w j) := fun j =>
    HasCompactSupport.of_support_subset_isCompact hsupp.isCompact fun x hx => by
      by_contra hnot
      have hv0 : v x = 0 := image_eq_zero_of_nmem_tsupport hnot
      exact hx (by simp [w, hv0])
  have hd1w : ∀ j x, d1C (w j) x = ((d1R v x j : ℝ) : ℂ) - Complex.I * ((J₀.mulVec (d1R v x) j : ℝ) : ℂ) := fun j x => by
    have hdiff : ∀ k, HasDerivAt (fun s : ℝ => v (s, x.2) k) (d1R v x k) x.1 := fun k =>
      (((contDiff_apply ℝ ℝ k).comp hv).comp (contDiff_id.prod contDiff_const) |>.differentiable (by norm_num) x.1).hasDerivAt
    have hmul : HasDerivAt (fun s : ℝ => J₀.mulVec (v (s, x.2)) j) (J₀.mulVec (d1R v x) j) x.1 := by
      simp only [Matrix.mulVec, dotProduct]
      exact HasDerivAt.sum fun k _ => (hdiff k).const_mul (J₀ j k)
    exact ((hdiff j).ofReal_comp.sub (hmul.ofReal_comp.const_mul Complex.I)).deriv
  have hd2w : ∀ j x, d2C (w j) x = ((d2R v x j : ℝ) : ℂ) - Complex.I * ((J₀.mulVec (d2R v x) j : ℝ) : ℂ) := fun j x => by
    have hdiff : ∀ k, HasDerivAt (fun t : ℝ => v (x.1, t) k) (d2R v x k) x.2 := fun k =>
      (((contDiff_apply ℝ ℝ k).comp hv).comp (contDiff_const.prod contDiff_id) |>.differentiable (by norm_num) x.2).hasDerivAt
    have hmul : HasDerivAt (fun t : ℝ => J₀.mulVec (v (x.1, t)) j) (J₀.mulVec (d2R v x) j) x.2 := by
      simp only [Matrix.mulVec, dotProduct]
      exact HasDerivAt.sum fun k _ => (hdiff k).const_mul (J₀ j k)
    exact ((hdiff j).ofReal_comp.sub (hmul.ofReal_comp.const_mul Complex.I)).deriv
  have hdbar_w : ∀ j x, dbarC (w j) x =
      ((crOp (fun _ => J₀) v x j : ℝ) : ℂ) - Complex.I * ((J₀.mulVec (crOp (fun _ => J₀) v x) j : ℝ) : ℂ) := fun j x => by
    have hJ2 : J₀.mulVec (crOp (fun _ => J₀) v x) = J₀.mulVec (d1R v x) - d2R v x := by
      unfold crOp
      rw [Matrix.mulVec_add, Matrix.mulVec_mulVec, hJ₀, Matrix.neg_mulVec, Matrix.one_mulVec, ← sub_eq_add_neg]
    rw [dbarC, hd1w, hd2w, hJ2]
    unfold crOp
    simp only [Pi.add_apply, Pi.sub_apply, Complex.ofReal_add, Complex.ofReal_sub]
    ring_nf; rw [Complex.I_sq]; ring
  have hcr_int : ∀ k, Integrable (fun x : ℝ × ℝ => |crOp (fun _ => J₀) v x k| ^ p) volume := fun k => by
    have hcd : Continuous (fun x => crOp (fun _ => J₀) v x k) := by
      unfold crOp; simp only [Pi.add_apply, Matrix.mulVec, dotProduct]
      exact (contDiff_d1R (n := 4) hv k).continuous.add
        (continuous_finset_sum _ fun m _ => continuous_const.mul (contDiff_d2R (n := 4) hv m).continuous)
    have hcs : HasCompactSupport (fun x => crOp (fun _ => J₀) v x k) :=
      HasCompactSupport.of_support_subset_isCompact hsupp.isCompact fun x hx => by
        by_contra hnot
        have h10 : d1R v x k = 0 := by
          have h0 : (fun s => v (s, x.2) k) =ᶠ[𝓝 x.1] fun _ => 0 := by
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
  have hstep : ∀ j : Fin d,
      (∫ x : ℝ × ℝ, |d1R v x j| ^ p) + (∫ x : ℝ × ℝ, |d2R v x j| ^ p) ≤
        C₀ * (M * (d : ℝ)) ^ p * ∑ k : Fin d, ∫ x : ℝ × ℝ, |crOp (fun _ => J₀) v x k| ^ p := fun j => by
    have hle1 : ∫ x, |d1R v x j| ^ p ≤ ∫ x, ‖d1C (w j) x‖ ^ p := by
      refine integral_mono (integrable_abs_rpow_of_compact hp1 (contDiff_d1R (n := 4) hv j).continuous (hasCompactSupport_d1R hsupp j))
        ((contDiff_d1C (n := 4) (hw_cd j)).continuous.norm.rpow_const (fun _ => Or.inr (by linarith)) |>.integrable_of_hasCompactSupport
          (HasCompactSupport.of_support_subset_isCompact (hasCompactSupport_d1C (hw_supp j)).isCompact fun x hx => by
            by_contra hnot; exact hx (by simp [image_eq_zero_of_nmem_tsupport hnot, Real.zero_rpow (by linarith : p ≠ 0)])))
        fun x => rpow_le_rpow (abs_nonneg _) (by
          have hre : (d1C (w j) x).re = d1R v x j := by rw [hd1w]; simp
          rw [← hre]; exact abs_re_le_norm_complex _) (by linarith)
    have hle2 : ∫ x, |d2R v x j| ^ p ≤ ∫ x, ‖d2C (w j) x‖ ^ p := by
      refine integral_mono (integrable_abs_rpow_of_compact hp1 (contDiff_d2R (n := 4) hv j).continuous (hasCompactSupport_d2R hsupp j))
        ((contDiff_d2C (n := 4) (hw_cd j)).continuous.norm.rpow_const (fun _ => Or.inr (by linarith)) |>.integrable_of_hasCompactSupport
          (HasCompactSupport.of_support_subset_isCompact (hasCompactSupport_d2C (hw_supp j)).isCompact fun x hx => by
            by_contra hnot; exact hx (by simp [image_eq_zero_of_nmem_tsupport hnot, Real.zero_rpow (by linarith : p ≠ 0)])))
        fun x => rpow_le_rpow (abs_nonneg _) (by
          have hre : (d2C (w j) x).re = d2R v x j := by rw [hd2w]; simp
          rw [← hre]; exact abs_re_le_norm_complex _) (by linarith)
    have hpt : ∀ x, ‖dbarC (w j) x‖ ^ p ≤ (M * (d : ℝ)) ^ p * ∑ k : Fin d, |crOp (fun _ => J₀) v x k| ^ p := fun x => by
      have hn : ‖dbarC (w j) x‖ ≤ M * ∑ k : Fin d, |crOp (fun _ => J₀) v x k| := by
        rw [hdbar_w]
        calc ‖((crOp (fun _ => J₀) v x j : ℝ) : ℂ) - Complex.I * ((J₀.mulVec (crOp (fun _ => J₀) v x) j : ℝ) : ℂ)‖
            ≤ ‖((crOp (fun _ => J₀) v x j : ℝ) : ℂ)‖ + ‖Complex.I * ((J₀.mulVec (crOp (fun _ => J₀) v x) j : ℝ) : ℂ)‖ :=
              norm_sub_le _ _
          _ = |crOp (fun _ => J₀) v x j| + |J₀.mulVec (crOp (fun _ => J₀) v x) j| := by
              rw [norm_mul, Complex.norm_I, one_mul, Complex.norm_real, Complex.norm_real, Real.norm_eq_abs, Real.norm_eq_abs]
          _ ≤ (∑ k : Fin d, |crOp (fun _ => J₀) v x k|) +
              (∑ k : Fin d, |J₀ j k| * |crOp (fun _ => J₀) v x k|) := by
              gcongr
              · exact Finset.single_le_sum (f := fun k : Fin d => |crOp (fun _ => J₀) v x k|)
                  (fun _ _ => abs_nonneg _) (Finset.mem_univ j)
              · simp only [Matrix.mulVec, dotProduct]
                exact (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun k _ => by rw [abs_mul])
          _ ≤ (1 + ∑ j' : Fin d, ∑ k : Fin d, |J₀ j' k|) * ∑ k : Fin d, |crOp (fun _ => J₀) v x k| := by
              have hle_j : ∀ k : Fin d, |J₀ j k| ≤ ∑ j' : Fin d, ∑ k' : Fin d, |J₀ j' k'| := fun k =>
                (Finset.single_le_sum (f := fun k' : Fin d => |J₀ j k'|) (fun _ _ => abs_nonneg _) (Finset.mem_univ k)).trans
                  (Finset.single_le_sum (f := fun j' : Fin d => ∑ k' : Fin d, |J₀ j' k'|)
                    (fun _ _ => Finset.sum_nonneg fun _ _ => abs_nonneg _) (Finset.mem_univ j))
              have hsum2 : ∑ k : Fin d, |J₀ j k| * |crOp (fun _ => J₀) v x k| ≤
                  (∑ j' : Fin d, ∑ k' : Fin d, |J₀ j' k'|) * ∑ k : Fin d, |crOp (fun _ => J₀) v x k| := by
                rw [Finset.mul_sum]; exact Finset.sum_le_sum fun k _ => mul_le_mul_of_nonneg_right (hle_j k) (abs_nonneg _)
              linarith
      calc ‖dbarC (w j) x‖ ^ p
          ≤ (M * ∑ k : Fin d, |crOp (fun _ => J₀) v x k|) ^ p := rpow_le_rpow (norm_nonneg _) hn (by linarith)
        _ = M ^ p * (∑ k : Fin d, |crOp (fun _ => J₀) v x k|) ^ p :=
            mul_rpow hM_pos.le (Finset.sum_nonneg fun _ _ => abs_nonneg _)
        _ ≤ M ^ p * (((d : ℝ) ^ p) * ∑ k : Fin d, |crOp (fun _ => J₀) v x k| ^ p) := by
            gcongr
            simpa only [Finset.card_univ, Fintype.card_fin] using
              rpow_finset_sum_le Finset.univ hp1 (fun k _ => abs_nonneg (crOp (fun _ => J₀) v x k))
        _ = (M * (d : ℝ)) ^ p * ∑ k : Fin d, |crOp (fun _ => J₀) v x k| ^ p := by
            rw [mul_rpow hM_pos.le (Nat.cast_nonneg d), mul_assoc]
    have hdbar_int : Integrable (fun x : ℝ × ℝ => ‖dbarC (w j) x‖ ^ p) volume := by
      have hcd : ContDiff ℝ 4 (dbarC (w j)) :=
        (contDiff_d1C (n := 4) (hw_cd j)).add (contDiff_const.mul (contDiff_d2C (n := 4) (hw_cd j)))
      have hcs : HasCompactSupport (dbarC (w j)) :=
        (hasCompactSupport_d1C (hw_supp j)).add (hasCompactSupport_d2C (hw_supp j)).mul_left
      exact (hcd.continuous.norm.rpow_const (fun _ => Or.inr (by linarith))).integrable_of_hasCompactSupport
        (HasCompactSupport.of_support_subset_isCompact hcs.isCompact fun x hx => by
          by_contra hnot; exact hx (by simp [image_eq_zero_of_nmem_tsupport hnot, Real.zero_rpow (by linarith : p ≠ 0)]))
    have hcr_bound : ∫ x, ‖dbarC (w j) x‖ ^ p ≤ (M * (d : ℝ)) ^ p * ∑ k : Fin d, ∫ x, |crOp (fun _ => J₀) v x k| ^ p := by
      calc ∫ x, ‖dbarC (w j) x‖ ^ p
          ≤ ∫ x, (M * (d : ℝ)) ^ p * ∑ k : Fin d, |crOp (fun _ => J₀) v x k| ^ p :=
            integral_mono hdbar_int ((integrable_finset_sum _ fun k _ => hcr_int k).const_mul _) hpt
        _ = (M * (d : ℝ)) ^ p * ∑ k : Fin d, ∫ x, |crOp (fun _ => J₀) v x k| ^ p := by
            rw [integral_mul_left, integral_finset_sum _ fun k _ => hcr_int k]
    calc (∫ x, |d1R v x j| ^ p) + (∫ x, |d2R v x j| ^ p)
        ≤ (∫ x, ‖d1C (w j) x‖ ^ p) + (∫ x, ‖d2C (w j) x‖ ^ p) := add_le_add hle1 hle2
      _ ≤ C₀ * ∫ x, ‖dbarC (w j) x‖ ^ p := hCR (hw_cd j) (hw_supp j)
      _ ≤ C₀ * ((M * (d : ℝ)) ^ p * ∑ k : Fin d, ∫ x, |crOp (fun _ => J₀) v x k| ^ p) :=
          mul_le_mul_of_nonneg_left hcr_bound hC₀.le
      _ = C₀ * (M * (d : ℝ)) ^ p * ∑ k : Fin d, ∫ x, |crOp (fun _ => J₀) v x k| ^ p := by ring
  calc (∑ j : Fin d, ((∫ x, |d1R v x j| ^ p) + (∫ x, |d2R v x j| ^ p)))
      ≤ ∑ _j : Fin d, (C₀ * (M * (d : ℝ)) ^ p * ∑ k : Fin d, ∫ x, |crOp (fun _ => J₀) v x k| ^ p) :=
        Finset.sum_le_sum fun j _ => hstep j
    _ = C₀ * (d : ℝ) * (M * (d : ℝ)) ^ p * ∑ k : Fin d, ∫ x, |crOp (fun _ => J₀) v x k| ^ p := by
        simp; ring
    _ ≤ K * ∑ k : Fin d, ∫ x, |crOp (fun _ => J₀) v x k| ^ p := by
        have hsum_nn : 0 ≤ ∑ k : Fin d, ∫ x, |crOp (fun _ => J₀) v x k| ^ p :=
          Finset.sum_nonneg fun _ _ => integral_nonneg fun _ => rpow_nonneg (abs_nonneg _) _
        dsimp only [K]; nlinarith

end ImplicitAtlas.Impl.Full.GW.AtlasRegularity.Change.Down.ClosedRange

end
