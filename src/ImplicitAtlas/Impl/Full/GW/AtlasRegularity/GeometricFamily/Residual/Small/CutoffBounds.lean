import Mathlib
import ImplicitAtlas.Impl.Full.GW.AtlasRegularity.GeometricFamily.Residual.Small.CompDerivBound
import ImplicitAtlas.Impl.Full.GW.AtlasRegularity.GeometricFamily.Residual.Small.WeightedBound

/-!
# Smooth Product & Cutoff Derivative Bounds (`CutoffBounds`)

Provides:
- `partialWord_smul_open` and `norm_partialWord_smul_le`
- `pregluingCutoff_iteratedDeriv_bound`
- `partialWord_comp_coord1_bound`
-/

noncomputable section

open scoped ContDiff
open ImplicitAtlas.Full ImplicitAtlas.Full.AN ImplicitAtlas.Full.EL Set Topology Filter

namespace ImplicitAtlas.Impl.Full.GW.AtlasRegularity.GeometricFamily.Residual.Small

/-- Leibniz expansion of `partialWord w (fun z => c z • f z)` on an open set. -/
lemma partialWord_smul_open {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {U : Set PlaneCoord} (hU : IsOpen U) {c : PlaneCoord → ℝ} {f : PlaneCoord → E}
    (hc : ContDiffOn ℝ ∞ c U) (hf : ContDiffOn ℝ ∞ f U) (w : List (Fin 2)) :
    ∀ y ∈ U, partialWord w (fun z => c z • f z) y =
      ((leibnizTerms w).map fun p => partialWord p.1 c y • partialWord p.2 f y).sum := by
  induction w with
  | nil => intro y _; simp [partialWord, leibnizTerms]
  | cons d w ih =>
    intro y hy
    have hev : partialWord w (fun z => c z • f z) =ᶠ[𝓝 y]
        fun z => ((leibnizTerms w).map fun p => partialWord p.1 c z • partialWord p.2 f z).sum := by
      filter_upwards [hU.mem_nhds hy] with z hz; exact ih z hz
    simp only [partialWord, hev.fderiv_eq]
    have hlist : ∀ L : List (List (Fin 2) × List (Fin 2)),
        fderiv ℝ (fun z => (L.map fun p => partialWord p.1 c z • partialWord p.2 f z).sum) y (planeDir d) =
          (L.map fun p => partialWord (d :: p.1) c y • partialWord p.2 f y +
            partialWord p.1 c y • partialWord (d :: p.2) f y).sum := by
      intro L; induction L with
      | nil => simp [fderiv_const]
      | cons p ps ihL =>
        simp only [List.map_cons, List.sum_cons]
        have h1 : ContDiffOn ℝ ∞ (fun z => partialWord p.1 c z • partialWord p.2 f z) U :=
          (partialWord_contDiffOn_open hU hc p.1).smul (partialWord_contDiffOn_open hU hf p.2)
        have h2 : ContDiffOn ℝ ∞ (fun z => (ps.map fun q => partialWord q.1 c z • partialWord q.2 f z).sum) U := by
          clear ihL; induction ps with
          | nil => simpa using contDiffOn_const
          | cons q qs ihq =>
            simpa only [List.map_cons, List.sum_cons] using
              ((partialWord_contDiffOn_open hU hc q.1).smul (partialWord_contDiffOn_open hU hf q.2)).add ihq
        rw [fderiv_add ((h1.contDiffAt (hU.mem_nhds hy)).differentiableAt (by simp))
          ((h2.contDiffAt (hU.mem_nhds hy)).differentiableAt (by simp)),
          ContinuousLinearMap.add_apply, ihL]
        congr 1
        have hc1 := ((partialWord_contDiffOn_open hU hc p.1).contDiffAt (hU.mem_nhds hy)).differentiableAt (by simp)
        have hf1 := ((partialWord_contDiffOn_open hU hf p.2).contDiffAt (hU.mem_nhds hy)).differentiableAt (by simp)
        rw [fderiv_smul hc1 hf1]
        simp only [ContinuousLinearMap.add_apply, ContinuousLinearMap.smul_apply,
          ContinuousLinearMap.smulRight_apply, partialWord]
        exact add_comm _ _
    rw [hlist (leibnizTerms w)]
    simp only [leibnizTerms, List.map_append, List.sum_append, List.map_map]
    clear hlist hev ih
    induction leibnizTerms w with
    | nil => simp
    | cons p ps ihp => simp only [List.map_cons, List.sum_cons, Function.comp_apply, ihp]; abel

lemma norm_partialWord_smul_le {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {U : Set PlaneCoord} (hU : IsOpen U) {c : PlaneCoord → ℝ} {f : PlaneCoord → E}
    (hc : ContDiffOn ℝ ∞ c U) (hf : ContDiffOn ℝ ∞ f U)
    {w : List (Fin 2)} {y : PlaneCoord} (hy : y ∈ U) {Mc Mf : ℝ} (hMc : 0 ≤ Mc) (_hMf : 0 ≤ Mf)
    (hc_bdd : ∀ u : List (Fin 2), u.length ≤ w.length → |partialWord u c y| ≤ Mc)
    (hf_bdd : ∀ u : List (Fin 2), u.length ≤ w.length → ‖partialWord u f y‖ ≤ Mf) :
    ‖partialWord w (fun z => c z • f z) y‖ ≤ ((leibnizTerms w).length : ℝ) * Mc * Mf := by
  rw [partialWord_smul_open hU hc hf w y hy]
  have hL : ∀ L : List (List (Fin 2) × List (Fin 2)),
      (∀ p ∈ L, p.1.length ≤ w.length ∧ p.2.length ≤ w.length) →
      ‖(L.map fun p => partialWord p.1 c y • partialWord p.2 f y).sum‖ ≤ (L.length : ℝ) * (Mc * Mf) := by
    intro L hL; induction L with
    | nil => simp
    | cons p ps ih =>
      simp only [List.map_cons, List.sum_cons, List.length_cons, Nat.cast_add, Nat.cast_one]
      have hp := hL p (by simp)
      have h1 : ‖partialWord p.1 c y • partialWord p.2 f y‖ ≤ Mc * Mf := by
        rw [norm_smul, Real.norm_eq_abs]
        exact mul_le_mul (hc_bdd p.1 hp.1) (hf_bdd p.2 hp.2) (norm_nonneg _) hMc
      have h2 := ih fun q hq => hL q (by simp [hq])
      calc ‖partialWord p.1 c y • partialWord p.2 f y + _‖
          ≤ ‖partialWord p.1 c y • partialWord p.2 f y‖ + ‖_‖ := norm_add_le _ _
        _ ≤ Mc * Mf + (ps.length : ℝ) * (Mc * Mf) := add_le_add h1 h2
        _ = ((ps.length : ℝ) + 1) * (Mc * Mf) := by ring
  simpa [mul_assoc] using hL (leibnizTerms w) fun p hp => by
    have := leibnizTerms_lengths w p hp; omega

/-- Uniform derivative bound on `ℝ` for any `PregluingCutoff`. -/
lemma pregluingCutoff_iteratedDeriv_bound (χ : PregluingCutoff) (k : ℕ) :
    ∃ Cχ : ℝ, 0 ≤ Cχ ∧ ∀ n ≤ k, ∀ x : ℝ, |iteratedDeriv n χ.χ x| ≤ Cχ := by
  have h1 : ∀ n : ℕ, ∃ C : ℝ, 0 ≤ C ∧ ∀ x : ℝ, |iteratedDeriv n χ.χ x| ≤ C := by
    intro n
    cases n with
    | zero =>
      refine ⟨1, zero_le_one, fun x => ?_⟩
      simpa [iteratedDeriv_zero, abs_le] using ⟨by linarith [χ.nonneg x], χ.le_one x⟩
    | succ m =>
      have hconst_deriv : ∀ (n : ℕ) (c : ℝ), iteratedDeriv (n + 1) (fun _ : ℝ => c) = fun _ => 0 := by
        intro n c; induction n with
        | zero => ext z; simp [iteratedDeriv_one]
        | succ k ih => ext z; rw [iteratedDeriv_succ, ih]; simp
      have hcont : Continuous (fun x : ℝ => |iteratedDeriv (m + 1) χ.χ x|) :=
        ((χ.smooth.continuous_iteratedDeriv (m + 1) (WithTop.coe_le_coe.mpr le_top))).abs
      obtain ⟨C, hC⟩ := (isCompact_Icc (a := (0 : ℝ)) (b := 1)).exists_bound_of_continuousOn hcont.continuousOn
      refine ⟨max C 0, le_max_right _ _, fun x => ?_⟩
      by_cases hx0 : x < 0
      · have hev : χ.χ =ᶠ[𝓝 x] fun _ => (0 : ℝ) := by
          filter_upwards [Iio_mem_nhds hx0] with z hz; exact χ.zero_of_nonpos z (le_of_lt hz)
        rw [hev.iteratedDeriv_eq, hconst_deriv m 0, abs_zero]
        exact le_max_right _ _
      · by_cases hx1 : 1 < x
        · have hev : χ.χ =ᶠ[𝓝 x] fun _ => (1 : ℝ) := by
            filter_upwards [Ioi_mem_nhds hx1] with z hz; exact χ.one_of_one_le z (le_of_lt hz)
          rw [hev.iteratedDeriv_eq, hconst_deriv m 1, abs_zero]
          exact le_max_right _ _
        · have hx : x ∈ Icc (0 : ℝ) 1 := ⟨not_lt.mp hx0, not_lt.mp hx1⟩
          have hb := hC x hx
          rw [Real.norm_eq_abs, abs_abs] at hb
          exact hb.trans (le_max_left _ _)
  choose C hC0 hC using h1
  refine ⟨∑ n ∈ Finset.range (k + 1), C n, Finset.sum_nonneg fun n _ => hC0 n, fun n hn x => ?_⟩
  exact (hC n x).trans (Finset.single_le_sum (fun m _ => hC0 m) (Finset.mem_range.mpr (Nat.lt_succ_of_le hn)))

/-- `partialWord` of `y ↦ ψ (s₀ + σ * y 1)` (`|σ| = 1`) is bounded by the `iteratedDeriv` bound of `ψ`. -/
lemma partialWord_comp_coord1_bound {ψ : ℝ → ℝ} (hψ : ContDiff ℝ ∞ ψ)
    {k : ℕ} {Cψ : ℝ} (hCψ : 0 ≤ Cψ) (hψ_bdd : ∀ n ≤ k, ∀ x : ℝ, |iteratedDeriv n ψ x| ≤ Cψ)
    (s₀ σ : ℝ) (hσ : |σ| = 1) {w : List (Fin 2)} (hw : w.length ≤ k) (y : PlaneCoord) :
    |partialWord w (fun z => ψ (s₀ + σ * z 1)) y| ≤ Cψ := by
  have hformula : ∀ (u : List (Fin 2)) (z : PlaneCoord),
      partialWord u (fun x => ψ (s₀ + σ * x 1)) z =
        if ∀ d ∈ u, d = 1 then σ ^ u.length * iteratedDeriv u.length ψ (s₀ + σ * z 1) else 0 := by
    intro u; induction u with
    | nil => intro z; simp [partialWord]
    | cons d u ih =>
      intro z
      have heq : partialWord u (fun x => ψ (s₀ + σ * x 1)) =
          fun x => if ∀ e ∈ u, e = 1 then σ ^ u.length * iteratedDeriv u.length ψ (s₀ + σ * x 1) else 0 :=
        funext ih
      simp only [partialWord, heq]
      by_cases hu : ∀ e ∈ u, e = 1
      · simp only [if_pos hu]
        have hline : HasDerivAt (fun t : ℝ => s₀ + σ * (z + t • planeDir d) 1)
            (σ * planeDir d 1) 0 := by
          have h1 : (fun t : ℝ => s₀ + σ * (z + t • planeDir d) 1) =
              fun t => (s₀ + σ * z 1) + (σ * planeDir d 1) * t := by
            funext t; change s₀ + σ * (z 1 + t * planeDir d 1) = _; ring
          rw [h1]; simpa using ((hasDerivAt_id (0 : ℝ)).const_mul (σ * planeDir d 1)).const_add (s₀ + σ * z 1)
        have hdiff_u : Differentiable ℝ (iteratedDeriv u.length ψ) :=
          hψ.differentiable_iteratedDeriv u.length (WithTop.coe_lt_coe.mpr (ENat.coe_lt_top u.length))
        have hdu : HasDerivAt (fun x : ℝ => σ ^ u.length * iteratedDeriv u.length ψ x)
            (σ ^ u.length * iteratedDeriv (u.length + 1) ψ (s₀ + σ * z 1))
            (s₀ + σ * (z + (0 : ℝ) • planeDir d) 1) := by
          simp only [zero_smul, add_zero]; rw [iteratedDeriv_succ]
          exact ((hdiff_u (s₀ + σ * z 1)).hasDerivAt).const_mul (σ ^ u.length)
        have hcomp := hdu.comp 0 hline
        have hlin : HasDerivAt (fun t : ℝ => z + t • planeDir d) (planeDir d) 0 := by
          simpa using ((hasDerivAt_id (0 : ℝ)).smul_const (planeDir d)).const_add z
        have hdiff : HasFDerivAt (fun x : PlaneCoord => σ ^ u.length * iteratedDeriv u.length ψ (s₀ + σ * x 1))
            (fderiv ℝ (fun x : PlaneCoord => σ ^ u.length * iteratedDeriv u.length ψ (s₀ + σ * x 1)) z)
            (z + (0 : ℝ) • planeDir d) := by
          simpa using (((hdiff_u _).const_mul _).comp z
            ((differentiableAt_const s₀).add
              ((differentiableAt_const σ).mul (EuclideanSpace.proj (1 : Fin 2) : PlaneCoord →L[ℝ] ℝ).differentiableAt))).hasFDerivAt
        have hlhs := hdiff.comp_hasDerivAt 0 hlin
        rw [hlhs.unique hcomp]
        match d with
        | 0 => simp [planeDir, EuclideanSpace.single_apply]
        | 1 =>
          have hall : ∀ e ∈ (1 : Fin 2) :: u, e = 1 := fun e he => by
            rcases List.mem_cons.mp he with rfl | hmem; rfl; exact hu e hmem
          simp only [if_pos hall, List.length_cons, planeDir, EuclideanSpace.single_apply,
            ↓reduceIte, mul_one, pow_succ]
          ring
      · have hnot : ¬ ∀ e ∈ d :: u, e = 1 := fun h => hu fun e he => h e (List.mem_cons_of_mem d he)
        simp only [if_neg hu, if_neg hnot, fderiv_const_apply, ContinuousLinearMap.zero_apply]
  rw [hformula w y]
  split_ifs
  · rw [abs_mul, abs_pow, hσ, one_pow, one_mul]; exact hψ_bdd w.length hw _
  · rwa [abs_zero]

end ImplicitAtlas.Impl.Full.GW.AtlasRegularity.GeometricFamily.Residual.Small
