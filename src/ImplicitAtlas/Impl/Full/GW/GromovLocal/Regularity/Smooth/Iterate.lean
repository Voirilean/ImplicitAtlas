import ImplicitAtlas.Impl.Full.GW.GromovLocal.Regularity.Smooth.Interface
import Mathlib.Analysis.Calculus.UniformLimitsDeriv
import Mathlib.Analysis.SpecificLimits.Basic

/-!
# The fixed point `w = k + b (w + S w)` in `C^{m,α}` and the resulting regularity
-/

noncomputable section
open Set Metric Complex Filter Topology
open scoped ContDiff

namespace ImplicitAtlas.Impl.Full.GW.GromovLocal.Regularity.Smooth

variable {G : Type} [NormedAddCommGroup G] [NormedSpace ℝ G] {α : ℝ}

/-- The derivative assembled from the two partial derivatives. -/
def assemble (a b : G) : ℂ →L[ℝ] G := reCLM.smulRight a + imCLM.smulRight b

theorem assemble_apply (a b : G) (h : ℂ) : assemble a b h = h.re • a + h.im • b := rfl

theorem clm_eq_assemble (L : ℂ →L[ℝ] G) : L = assemble (L 1) (L I) := by
  refine ContinuousLinearMap.ext fun h => ?_
  rw [assemble_apply, ← L.map_smul, ← L.map_smul, ← L.map_add]
  congr 1
  apply Complex.ext <;> simp

theorem fderiv_eq_assemble (f : ℂ → G) (z : ℂ) :
    fderiv ℝ f z = assemble (pd 1 f z) (pd I f z) :=
  clm_eq_assemble _

theorem norm_assemble_le (a b : G) : ‖assemble a b‖ ≤ ‖a‖ + ‖b‖ := by
  refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun h => ?_
  rw [assemble_apply]
  refine (norm_add_le _ _).trans ?_
  rw [norm_smul, norm_smul, add_mul]
  refine add_le_add ?_ ?_
  · rw [mul_comm ‖a‖]
    refine mul_le_mul_of_nonneg_right ?_ (norm_nonneg _)
    rw [Real.norm_eq_abs, Complex.norm_eq_abs]
    exact Complex.abs_re_le_abs h
  · rw [mul_comm ‖b‖]
    refine mul_le_mul_of_nonneg_right ?_ (norm_nonneg _)
    rw [Real.norm_eq_abs, Complex.norm_eq_abs]
    exact Complex.abs_im_le_abs h

theorem HolBd.continuous {f : ℂ → G} {C : ℝ} (hα : 0 < α) (h : HolBd α f C) : Continuous f := by
  refine continuous_iff_continuousAt.2 fun z => ?_
  refine tendsto_iff_norm_sub_tendsto_zero.2 ?_
  have h0 : Tendsto (fun w : ℂ => C * ‖w - z‖ ^ α) (𝓝 z) (𝓝 0) := by
    have h1 : Tendsto (fun w : ℂ => ‖w - z‖) (𝓝 z) (𝓝 0) :=
      tendsto_iff_norm_sub_tendsto_zero.1 tendsto_id
    have h2 := (h1.rpow_const (p := α) (Or.inr hα.le)).const_mul C
    rwa [Real.zero_rpow hα.ne', mul_zero] at h2
  exact squeeze_zero (fun _ => norm_nonneg _) (fun w => h.holder w z) h0

theorem HC.contDiff {m : ℕ} {f : ℂ → G} {C : ℝ} (hα : 0 < α) (h : HC α m f C) :
    ContDiff ℝ m f := by
  induction m generalizing f with
  | zero => exact contDiff_zero.2 (HolBd.continuous hα h)
  | succ m ih =>
    rw [show ((m + 1 : ℕ) : WithTop ℕ∞) = (m : WithTop ℕ∞) + 1 from by push_cast; rfl,
      contDiff_succ_iff_fderiv]
    refine ⟨h.2.1, by simp, ?_⟩
    have e : fderiv ℝ f = fun z => assemble (pd 1 f z) (pd I f z) :=
      funext (fderiv_eq_assemble f)
    rw [e]
    have h1 := ih h.2.2.1
    have h2 := ih h.2.2.2
    exact ((ContinuousLinearMap.smulRightL ℝ ℂ G reCLM).contDiff.comp h1).add
      ((ContinuousLinearMap.smulRightL ℝ ℂ G imCLM).contDiff.comp h2)

/-- Precomposition with an affine map of the plane. -/
theorem HC.comp_affine (hα : 0 ≤ α) (hα1 : α ≤ 1) {m : ℕ} {f : ℂ → G} {C : ℝ} (h : HC α m f C)
    (a : ℝ) (c : ℂ) : HC α m (fun z => f (a • z + c)) (C * (max 1 |a|) ^ (m + 1)) := by
  set M := max 1 |a| with hM
  have hM1 : (1:ℝ) ≤ M := le_max_left _ _
  have hM0 : (0:ℝ) ≤ M := zero_le_one.trans hM1
  have base : ∀ (g : ℂ → G) (D : ℝ), HolBd α g D → HolBd α (fun z => g (a • z + c)) (D * M) := by
    intro g D hg
    have hD := hg.nonneg
    refine ⟨mul_nonneg hD hM0, fun z => (hg.bound _).trans (le_mul_of_one_le_right hD hM1),
      fun z w => ?_⟩
    refine (hg.holder _ _).trans ?_
    rw [add_sub_add_right_eq_sub, ← smul_sub, norm_smul, Real.norm_eq_abs,
      Real.mul_rpow (abs_nonneg _) (norm_nonneg _), mul_assoc]
    refine mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right ?_
      (Real.rpow_nonneg (norm_nonneg _) _)) hD
    calc |a| ^ α ≤ M ^ α := Real.rpow_le_rpow (abs_nonneg _) (le_max_right _ _) hα
      _ ≤ M ^ (1:ℝ) := Real.rpow_le_rpow_of_exponent_le hM1 hα1
      _ = M := Real.rpow_one _
  induction m generalizing f with
  | zero => simpa [HC, pow_one] using base f C h
  | succ m ih =>
    have hC := h.1.nonneg
    have hmono : C * M ≤ C * M ^ (m + 1 + 1) := by
      refine mul_le_mul_of_nonneg_left ?_ hC
      calc M = M ^ 1 := (pow_one _).symm
        _ ≤ M ^ (m + 1 + 1) := pow_le_pow_right₀ hM1 (by omega)
    have haff : ∀ z : ℂ, HasFDerivAt (fun z : ℂ => a • z + c) (a • ContinuousLinearMap.id ℝ ℂ) z :=
      fun z => ((hasFDerivAt_id z).const_smul a).add_const c
    have hd : ∀ z, HasFDerivAt (fun z => f (a • z + c))
        ((fderiv ℝ f (a • z + c)).comp (a • ContinuousLinearMap.id ℝ ℂ)) z := fun z =>
      (h.2.1 _).hasFDerivAt.comp z (haff z)
    have hpd : ∀ e : ℂ, pd e (fun z => f (a • z + c)) =
        fun z => (a • ContinuousLinearMap.id ℝ G : G →L[ℝ] G) (pd e f (a • z + c)) := by
      intro e
      funext z
      simp only [pd]
      rw [(hd z).fderiv]
      simp
    have hder : ∀ e : ℂ, HC α m (pd e f) C →
        HC α m (pd e fun z => f (a • z + c)) (C * M ^ (m + 1 + 1)) := by
      intro e he
      rw [hpd e]
      refine ((ih he).clm _).mono ?_
      have hn : ‖(a • ContinuousLinearMap.id ℝ G : G →L[ℝ] G)‖ ≤ M := by
        refine ContinuousLinearMap.opNorm_le_bound _ hM0 fun v => ?_
        rw [ContinuousLinearMap.smul_apply, ContinuousLinearMap.id_apply, norm_smul,
          Real.norm_eq_abs]
        exact mul_le_mul_of_nonneg_right (le_max_right _ _) (norm_nonneg _)
      refine (mul_le_mul_of_nonneg_right hn (by positivity)).trans_eq ?_
      rw [pow_succ M (m + 1)]
      ring
    exact ⟨(base f C h.1).mono hmono, fun z => (hd z).differentiableAt, hder 1 h.2.2.1,
      hder _ h.2.2.2⟩

theorem pd_sub (e : ℂ) {f g : ℂ → G} (hf : Differentiable ℝ f) (hg : Differentiable ℝ g) :
    pd e (fun z => f z - g z) = fun z => pd e f z - pd e g z := by
  funext z
  simp only [pd]
  rw [fderiv_sub (hf z) (hg z)]
  rfl

/-- A sequence whose increments decay geometrically in `HC α m` converges in `HC α m`. -/
theorem exists_HC_limit [CompleteSpace G] (m : ℕ) (f : ℕ → ℂ → G) (C₀ M : ℝ)
    (h0 : HC α m (f 0) C₀) (hM : 0 ≤ M)
    (hd : ∀ j, HC α m (fun z => f (j + 1) z - f j z) (M * (1/2) ^ j)) :
    ∃ g : ℂ → G, HC α m g (C₀ + 2 * M) ∧
      ∀ j, HolBd α (fun z => f j z - g z) (2 * M * (1/2) ^ j) := by
  have base : ∀ (f : ℕ → ℂ → G) (C₀ : ℝ), HolBd α (f 0) C₀ →
      (∀ j, HolBd α (fun z => f (j + 1) z - f j z) (M * (1/2) ^ j)) →
      ∃ g : ℂ → G, HolBd α g (C₀ + 2 * M) ∧ (∀ z, Tendsto (fun j => f j z) atTop (𝓝 (g z))) ∧
        ∀ j, HolBd α (fun z => f j z - g z) (2 * M * (1/2) ^ j) := by
    intro f C₀ h0 hd
    have hC := h0.nonneg
    have hgeo : ∀ z j, dist (f j z) (f (j + 1) z) ≤ M * (1/2) ^ j := by
      intro z j
      rw [dist_comm, dist_eq_norm]
      exact (hd j).bound z
    have hex : ∀ z, ∃ y, Tendsto (fun j => f j z) atTop (𝓝 y) := fun z =>
      cauchySeq_tendsto_of_complete (cauchySeq_of_le_geometric (1/2) M (by norm_num) (hgeo z))
    choose g hg using hex
    have htail : ∀ j z, ‖f j z - g z‖ ≤ 2 * M * (1/2) ^ j := by
      intro j z
      rw [← dist_eq_norm]
      refine (dist_le_of_le_geometric_of_tendsto (1/2) M (by norm_num) (hgeo z) (hg z) j).trans_eq
        ?_
      ring
    have hhol : ∀ j z w, ‖(f j z - g z) - (f j w - g w)‖ ≤ 2 * M * (1/2) ^ j * ‖z - w‖ ^ α := by
      intro j z w
      set p := ‖z - w‖ ^ α with hp
      have hp0 : 0 ≤ p := Real.rpow_nonneg (norm_nonneg _) _
      let F : ℕ → G := fun i => f i z - f i w
      have hF : ∀ i, dist (F i) (F (i + 1)) ≤ M * p * (1/2) ^ i := by
        intro i
        rw [dist_comm, dist_eq_norm]
        have e : F (i + 1) - F i =
            (f (i+1) z - f i z) - (f (i+1) w - f i w) := by
          simp only [F]; abel
        rw [e]
        refine ((hd i).holder z w).trans_eq ?_
        rw [← hp]; ring
      have hlim : Tendsto F atTop (𝓝 (g z - g w)) := (hg z).sub (hg w)
      have := dist_le_of_le_geometric_of_tendsto (1/2) (M * p) (by norm_num) hF hlim j
      rw [dist_eq_norm] at this
      have e : (f j z - g z) - (f j w - g w) = F j - (g z - g w) := by
        simp only [F]; abel
      rw [e]
      refine this.trans_eq ?_
      ring
    have htb : ∀ j, HolBd α (fun z => f j z - g z) (2 * M * (1/2) ^ j) := fun j =>
      ⟨by positivity, htail j, hhol j⟩
    refine ⟨g, ?_, hg, htb⟩
    have h00 := htb 0
    rw [pow_zero, mul_one] at h00
    have hg0 := h0.add (h00.clm (-ContinuousLinearMap.id ℝ G))
    have e : (fun z => f 0 z + (-ContinuousLinearMap.id ℝ G) (f 0 z - g z)) = g := by
      funext z
      simp
    rw [e] at hg0
    refine hg0.mono (add_le_add le_rfl (mul_le_of_le_one_left (by positivity) ?_))
    rw [norm_neg]
    exact ContinuousLinearMap.norm_id_le
  induction m generalizing f C₀ with
  | zero =>
    obtain ⟨g, hg, _, ht⟩ := base f C₀ h0 hd
    exact ⟨g, hg, ht⟩
  | succ m ih =>
    obtain ⟨g, hg, hlim, ht⟩ := base f C₀ h0.1 (fun j => (hd j).1)
    have hfd : ∀ j, Differentiable ℝ (f j) := by
      intro j
      induction j with
      | zero => exact h0.2.1
      | succ j ihj =>
        have := (hd j).2.1.add ihj
        have e : (fun z => (f (j + 1) z - f j z) + f j z) = f (j + 1) := by
          funext z; abel
        rwa [e] at this
    have hpart : ∀ e : ℂ, HC α m (pd e (f 0)) C₀ →
        (∀ j, HC α m (pd e fun z => f (j + 1) z - f j z) (M * (1/2) ^ j)) →
        ∃ g' : ℂ → G, HC α m g' (C₀ + 2 * M) ∧
          ∀ j, HolBd α (fun z => pd e (f j) z - g' z) (2 * M * (1/2) ^ j) := by
      intro e he hed
      refine ih (fun j => pd e (f j)) C₀ he fun j => ?_
      have := hed j
      rwa [pd_sub e (hfd (j + 1)) (hfd j)] at this
    obtain ⟨g1, hg1, ht1⟩ := hpart 1 h0.2.2.1 (fun j => (hd j).2.2.1)
    obtain ⟨g2, hg2, ht2⟩ := hpart I h0.2.2.2 (fun j => (hd j).2.2.2)
    have hunif : TendstoUniformly (fun j z => fderiv ℝ (f j) z)
        (fun z => assemble (g1 z) (g2 z)) atTop := by
      refine Metric.tendstoUniformly_iff.2 fun ε hε => ?_
      have h0' : Tendsto (fun j : ℕ => 4 * M * (1/2 : ℝ) ^ j) atTop (𝓝 0) := by
        have := (tendsto_pow_atTop_nhds_zero_of_lt_one (r := (1/2 : ℝ)) (by norm_num)
          (by norm_num)).const_mul (4 * M)
        rwa [mul_zero] at this
      filter_upwards [h0'.eventually_lt_const hε] with j hj z
      rw [dist_comm, dist_eq_norm, fderiv_eq_assemble]
      have e : assemble (pd 1 (f j) z) (pd I (f j) z) - assemble (g1 z) (g2 z) =
          assemble (pd 1 (f j) z - g1 z) (pd I (f j) z - g2 z) := by
        refine ContinuousLinearMap.ext fun h => ?_
        rw [ContinuousLinearMap.sub_apply, assemble_apply, assemble_apply, assemble_apply,
          smul_sub, smul_sub]
        abel
      rw [e]
      refine lt_of_le_of_lt ((norm_assemble_le _ _).trans ?_) hj
      have a1 := (ht1 j).bound z
      have a2 := (ht2 j).bound z
      linarith
    have hder : ∀ z, HasFDerivAt g (assemble (g1 z) (g2 z)) z := fun z =>
      hasFDerivAt_of_tendstoUniformly hunif
        (fun j x => (hfd j x).hasFDerivAt) hlim z
    have e1 : pd 1 g = g1 := by
      funext z
      simp only [pd]
      rw [(hder z).fderiv, assemble_apply]
      simp
    have e2 : pd I g = g2 := by
      funext z
      simp only [pd]
      rw [(hder z).fderiv, assemble_apply]
      simp
    exact ⟨g, ⟨hg, fun z => (hder z).differentiableAt, e1 ▸ hg1, e2 ▸ hg2⟩, ht⟩

end ImplicitAtlas.Impl.Full.GW.GromovLocal.Regularity.Smooth
end
