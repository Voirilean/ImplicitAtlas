import Mathlib
import ImplicitAtlas.Specs.Full.EL.WeakDerivatives
import ImplicitAtlas.Impl.Full.EL.SobolevChartEmbedding.RieszKernel

/-!
# Local first order subcritical Sobolev bound for `C¹` functions in a chart

For `V ⋐ W` open in the plane, `1 < p < 2`, `p ≤ q < ∞` and `1/q ≥ 1/p - 1/2` (the critical
exponent included) the `L^q(V)` norm of a `C¹` function is bounded by the `L^p(W)` norms of the
function and of its two partial derivatives (Adams–Fournier, *Sobolev Spaces*, Theorem 4.12).

Proof: multiply by a cutoff equal to one near `closure V` and apply the
Gagliardo–Nirenberg–Sobolev inequality of Mathlib for functions supported in a bounded set.
-/

noncomputable section

namespace ImplicitAtlas.Impl.Full.XP.TerminalAnalysis.RecoveredFredholm.SectionExp.Product.Embedding.Subcritical

open MeasureTheory Metric Set Module Function
open ImplicitAtlas.Full.EL
open scoped ENNReal NNReal Topology

private theorem cutoff {W K : Set PlaneCoord} (hW : IsOpen W) (hK : IsCompact K) (hKW : K ⊆ W) :
    ∃ χ : PlaneCoord → ℝ, ∃ O : Set PlaneCoord, ContDiff ℝ (⊤ : ℕ∞) χ ∧ HasCompactSupport χ ∧
      tsupport χ ⊆ W ∧ IsOpen O ∧ K ⊆ O ∧ EqOn χ 1 O := by
  obtain ⟨δ, hδ, hsub⟩ := hK.exists_cthickening_subset_open hW hKW
  have hd : Disjoint (thickening δ K)ᶜ (cthickening (δ / 2) K) :=
    disjoint_compl_left_iff_subset.2 (cthickening_subset_thickening' hδ (half_lt_self hδ) K)
  obtain ⟨f, hf0, hf1, -⟩ := exists_smooth_zero_one_of_isClosed
    (modelWithCornersSelf ℝ PlaneCoord) (M := PlaneCoord) isOpen_thickening.isClosed_compl
    isClosed_cthickening hd
  have hts : tsupport (f : PlaneCoord → ℝ) ⊆ cthickening δ K := by
    refine closure_minimal (fun y hy => ?_) isClosed_cthickening
    refine thickening_subset_cthickening _ _ (by_contra fun h => hy ?_)
    exact hf0 h
  refine ⟨f, thickening (δ / 2) K, f.contMDiff.contDiff,
    IsCompact.of_isClosed_subset hK.cthickening (isClosed_tsupport _) hts, hts.trans hsub,
    isOpen_thickening, self_subset_thickening (half_pos hδ) K, fun y hy => ?_⟩
  exact hf1 (thickening_subset_cthickening _ _ hy)

/-- A linear form on the plane is bounded by its values on the two coordinate directions. -/
private theorem norm_le_coordinates (L : PlaneCoord →L[ℝ] ℝ) :
    ‖L‖ ≤ ‖L (planeDir 0)‖ + ‖L (planeDir 1)‖ := by
  refine L.opNorm_le_bound (by positivity) fun z => ?_
  have hz : z = z 0 • planeDir 0 + z 1 • planeDir 1 := by
    ext i
    fin_cases i <;> simp [planeDir, EuclideanSpace.single_apply]
  have hc : ∀ i : Fin 2, ‖z i‖ ≤ ‖z‖ := by
    intro i
    have h := abs_real_inner_le_norm z (planeDir i)
    simpa [planeDir, EuclideanSpace.inner_single_right, EuclideanSpace.norm_single] using h
  have hL : L z = z 0 * L (planeDir 0) + z 1 * L (planeDir 1) := by
    conv_lhs => rw [hz]
    rw [L.map_add, L.map_smul, L.map_smul, smul_eq_mul, smul_eq_mul]
  calc ‖L z‖ = ‖z 0 * L (planeDir 0) + z 1 * L (planeDir 1)‖ := by rw [hL]
    _ ≤ ‖z 0‖ * ‖L (planeDir 0)‖ + ‖z 1‖ * ‖L (planeDir 1)‖ := by
      refine (norm_add_le _ _).trans (le_of_eq ?_)
      rw [norm_mul, norm_mul]
    _ ≤ ‖z‖ * ‖L (planeDir 0)‖ + ‖z‖ * ‖L (planeDir 1)‖ :=
      add_le_add (mul_le_mul_of_nonneg_right (hc 0) (norm_nonneg _))
        (mul_le_mul_of_nonneg_right (hc 1) (norm_nonneg _))
    _ = (‖L (planeDir 0)‖ + ‖L (planeDir 1)‖) * ‖z‖ := by ring

/-- The first order subcritical (and critical) Sobolev bound on relatively compact subsets,
for `C¹` functions of the plane. -/
theorem smoothLocalSubcritical :
    ∀ (W V : Set PlaneCoord), IsOpen W → IsOpen V → IsChartRelCompact V W →
    ∀ (p q : ℝ≥0∞), IsSobolevExponent p → p ≤ q → q < ∞ →
      p.toReal < 2 → 1 / q.toReal ≥ 1 / p.toReal - 1 / 2 →
      ∃ C : ℝ, 0 < C ∧ ∀ u : PlaneCoord → ℝ, ContDiff ℝ 1 u →
        eLpNorm u q (volume.restrict V) ≤ ENNReal.ofReal C *
          (eLpNorm u p (volume.restrict W) +
           eLpNorm (fun x => fderiv ℝ u x (planeDir 0)) p (volume.restrict W) +
           eLpNorm (fun x => fderiv ℝ u x (planeDir 1)) p (volume.restrict W)) := by
  intro W V hW hV hVW p q hp _hpq hq hp2 hexp
  obtain ⟨χ, O, hχ, hχc, hχW, _hO, hKO, hχ1⟩ := cutoff hW hVW.1 hVW.2
  have hχ' : ContDiff ℝ 1 χ := hχ.of_le (mod_cast le_top)
  obtain ⟨B₀, hB₀⟩ := hχc.exists_bound_of_continuous hχ'.continuous
  obtain ⟨B₁, hB₁⟩ := (hχc.fderiv ℝ).exists_bound_of_continuous (hχ'.continuous_fderiv le_rfl)
  set B : ℝ := max (max B₀ B₁) 1 with hB
  have hB0 : 0 ≤ B := le_trans zero_le_one (le_max_right _ _)
  have hb0 : ∀ x, ‖χ x‖ ≤ B := fun x =>
    (hB₀ x).trans ((le_max_left _ _).trans (le_max_left _ _))
  have hb1 : ∀ x, ‖fderiv ℝ χ x‖ ≤ B := fun x =>
    (hB₁ x).trans ((le_max_right _ _).trans (le_max_left _ _))
  have hpc : (p.toNNReal : ℝ≥0∞) = p := ENNReal.coe_toNNReal hp.2.ne
  have hqc : (q.toNNReal : ℝ≥0∞) = q := ENNReal.coe_toNNReal hq.ne
  have hfin : finrank ℝ PlaneCoord = 2 := finrank_euclideanSpace_fin
  have hp1 : (1 : ℝ≥0) ≤ p.toNNReal := by
    rw [← ENNReal.coe_le_coe, hpc, ENNReal.coe_one]
    exact hp.1.le
  have h2p : p.toNNReal < (finrank ℝ PlaneCoord : ℝ≥0) := by
    rw [hfin, ← NNReal.coe_lt_coe]
    exact_mod_cast hp2
  have hpq' : ((p.toNNReal : ℝ))⁻¹ - (finrank ℝ PlaneCoord : ℝ)⁻¹ ≤ (q.toNNReal : ℝ)⁻¹ := by
    have h1 : (p.toNNReal : ℝ) = p.toReal := rfl
    have h2 : (q.toNNReal : ℝ) = q.toReal := rfl
    rw [hfin, h1, h2]
    simp only [one_div] at hexp
    exact_mod_cast hexp
  set C₀ : ℝ≥0 := eLpNormLESNormFDerivOfLeConst ℝ (volume : Measure PlaneCoord) (tsupport χ)
    p.toNNReal q.toNNReal with hC₀
  refine ⟨(C₀ : ℝ) * B + 1, by positivity, fun u hu => ?_⟩
  set v : PlaneCoord → ℝ := fun x => χ x * u x with hvdef
  have hv : ContDiff ℝ 1 v := hχ'.mul hu
  have hvs : support v ⊆ tsupport χ := fun x hx => subset_tsupport χ (left_ne_zero_of_mul hx)
  have h1 : eLpNorm v q volume ≤ (C₀ : ℝ≥0∞) * eLpNorm (fderiv ℝ v) p volume := by
    have h := eLpNorm_le_eLpNorm_fderiv_of_le (F := ℝ) (volume : Measure PlaneCoord) hv hvs
      hp1 h2p hpq' hχc.isBounded
    rwa [hpc, hqc] at h
  have h2 : eLpNorm u q (volume.restrict V) ≤ eLpNorm v q volume := by
    have he : eLpNorm u q (volume.restrict V) = eLpNorm v q (volume.restrict V) := by
      refine eLpNorm_congr_ae (ae_restrict_of_forall_mem hV.measurableSet fun x hx => ?_)
      have hx1 : χ x = 1 := hχ1 (hKO (subset_closure hx))
      simp [hvdef, hx1]
    rw [he]
    exact eLpNorm_mono_measure v Measure.restrict_le_self
  have hsupp : support (fderiv ℝ v) ⊆ W := by
    refine (support_fderiv_subset ℝ).trans (Subset.trans ?_ hχW)
    exact closure_minimal hvs (isClosed_tsupport χ)
  set a : PlaneCoord → ℝ := fun x => ‖u x‖ with ha
  set b : PlaneCoord → ℝ := fun x => ‖fderiv ℝ u x (planeDir 0)‖ with hbdef
  set c : PlaneCoord → ℝ := fun x => ‖fderiv ℝ u x (planeDir 1)‖ with hcdef
  have hDu : Continuous (fderiv ℝ u) := hu.continuous_fderiv le_rfl
  have haM : AEStronglyMeasurable a (volume.restrict W) :=
    hu.continuous.norm.aestronglyMeasurable
  have hbM : AEStronglyMeasurable b (volume.restrict W) :=
    (hDu.clm_apply continuous_const).norm.aestronglyMeasurable
  have hcM : AEStronglyMeasurable c (volume.restrict W) :=
    (hDu.clm_apply continuous_const).norm.aestronglyMeasurable
  have hpt : ∀ x, ‖fderiv ℝ v x‖ ≤ (B • (a + b + c)) x := by
    intro x
    have hd : fderiv ℝ v x = χ x • fderiv ℝ u x + u x • fderiv ℝ χ x :=
      fderiv_mul (hχ'.differentiable le_rfl x) (hu.differentiable le_rfl x)
    have hDn : ‖fderiv ℝ u x‖ ≤ b x + c x := norm_le_coordinates _
    calc ‖fderiv ℝ v x‖ ≤ ‖χ x‖ * ‖fderiv ℝ u x‖ + ‖u x‖ * ‖fderiv ℝ χ x‖ := by
          rw [hd, ← norm_smul, ← norm_smul]
          exact norm_add_le _ _
      _ ≤ B * (b x + c x) + ‖u x‖ * B :=
          add_le_add (mul_le_mul (hb0 x) hDn (norm_nonneg _) hB0)
            (mul_le_mul_of_nonneg_left (hb1 x) (norm_nonneg _))
      _ = (B • (a + b + c)) x := by
          simp only [Pi.smul_apply, Pi.add_apply, smul_eq_mul, ha]
          ring
  have h3 : eLpNorm (fderiv ℝ v) p volume ≤ ENNReal.ofReal B *
      (eLpNorm u p (volume.restrict W) +
       eLpNorm (fun x => fderiv ℝ u x (planeDir 0)) p (volume.restrict W) +
       eLpNorm (fun x => fderiv ℝ u x (planeDir 1)) p (volume.restrict W)) := by
    rw [← eLpNorm_restrict_eq_of_support_subset hsupp]
    refine (eLpNorm_mono_real hpt).trans ?_
    rw [eLpNorm_const_smul, ← ofReal_norm_eq_coe_nnnorm, Real.norm_of_nonneg hB0]
    refine mul_le_mul_left' ?_ _
    refine (eLpNorm_add_le (haM.add hbM) hcM hp.1.le).trans ?_
    refine add_le_add ((eLpNorm_add_le haM hbM hp.1.le).trans (add_le_add ?_ ?_)) ?_
    · exact (eLpNorm_norm u).le
    · exact (eLpNorm_norm _).le
    · exact (eLpNorm_norm _).le
  refine h2.trans (h1.trans ((mul_le_mul_left' h3 _).trans ?_))
  rw [← mul_assoc]
  refine mul_le_mul_right' ?_ _
  rw [← ENNReal.ofReal_coe_nnreal, ← ENNReal.ofReal_mul (NNReal.coe_nonneg _)]
  exact ENNReal.ofReal_le_ofReal (le_add_of_nonneg_right zero_le_one)

end ImplicitAtlas.Impl.Full.XP.TerminalAnalysis.RecoveredFredholm.SectionExp.Product.Embedding.Subcritical
