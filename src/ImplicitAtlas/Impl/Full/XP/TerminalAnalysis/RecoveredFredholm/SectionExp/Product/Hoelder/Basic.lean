import Mathlib
import ImplicitAtlas.Specs.Full.EL.NormalizedSobolev
noncomputable section
open MeasureTheory
open scoped ENNReal
open ImplicitAtlas.Full.EL
namespace ImplicitAtlas.Impl.Full.XP.TerminalAnalysis.RecoveredFredholm.SectionExp.Product.Hoelder

private theorem reciprocalSum {m : ℕ} (p : ℝ≥0∞) (hp : 1 ≤ p)
    (q : Fin m → ℝ≥0∞) (hq : ∀ i, 1 ≤ q i)
    (hs : (∑ i, 1 / (q i).toReal) = 1 / p.toReal) :
    (∑ i, (q i)⁻¹) = p⁻¹ := by
  have hp0 : p ≠ 0 := ne_of_gt (lt_of_lt_of_le (by norm_num : (0:ℝ≥0∞) < 1) hp)
  have hq0 : ∀ i, q i ≠ 0 := fun i => ne_of_gt (lt_of_lt_of_le (by norm_num : (0:ℝ≥0∞) < 1) (hq i))
  have hfin : ∀ i ∈ Finset.univ, (q i)⁻¹ ≠ ∞ := fun i _ => ENNReal.inv_ne_top.mpr (hq0 i)
  have hsfin : (∑ i, (q i)⁻¹) ≠ ∞ := ENNReal.sum_ne_top.mpr hfin
  have heq : (∑ i, (q i)⁻¹).toReal = (p⁻¹).toReal := by
    rw [ENNReal.toReal_sum hfin, ENNReal.toReal_inv]
    simp only [ENNReal.toReal_inv]
    simpa [one_div] using hs
  rw [← ENNReal.ofReal_toReal hsfin, ← ENNReal.ofReal_toReal (ENNReal.inv_ne_top.mpr hp0), heq]

private theorem prodHolder (m : ℕ) (V : Set PlaneCoord) (p : ℝ≥0∞) (hp : 1 ≤ p)
    (q : Fin m → ℝ≥0∞) (hq : ∀ i, 1 ≤ q i)
    (hs : (∑ i, (q i)⁻¹) = p⁻¹)
    (h : Fin m → PlaneCoord → ℝ) (hh : ∀ i, Memℒp (h i) (q i) (volume.restrict V)) :
    Memℒp (fun y => ∏ i, h i y) p (volume.restrict V) ∧
    eLpNorm (fun y => ∏ i, h i y) p (volume.restrict V) ≤ ∏ i, eLpNorm (h i) (q i) (volume.restrict V) := by
  induction m generalizing p with
  | zero =>
    have hz : p⁻¹ = 0 := by simpa using hs.symm
    have ht : p = ∞ := by by_contra hn; exact (ENNReal.inv_ne_zero.mpr hn) hz
    subst p
    simp only [Finset.univ_eq_empty, Finset.prod_empty]
    refine ⟨memℒp_top_const (1:ℝ),?_⟩
    by_cases hμ : volume.restrict V = 0
    · simp [hμ, eLpNorm_measure_zero]
    · rw [eLpNorm_const (1:ℝ) ENNReal.top_ne_zero hμ]
      simp
  | succ m ih =>
    let r : ℝ≥0∞ := (∑ i : Fin m, (q i.succ)⁻¹)⁻¹
    have htail : (∑ i : Fin m, (q i.succ)⁻¹) ≤ p⁻¹ := by
      rw [← hs, Fin.sum_univ_succ]
      exact le_add_of_nonneg_left bot_le
    have hr : 1 ≤ r := ENNReal.inv_le_one.mp (by simpa [r] using htail.trans (ENNReal.inv_le_one.mpr hp))
    have hrEq : (∑ i : Fin m, (q i.succ)⁻¹) = r⁻¹ := by simp [r]
    have hpqr : 1 / p = 1 / q 0 + 1 / r := by
      simpa [one_div, r, Fin.sum_univ_succ] using hs.symm
    obtain ⟨hg, hgb⟩ := ih r hr (fun i => q i.succ) (fun i => hq i.succ) hrEq
      (fun i => h i.succ) (fun i => hh i.succ)
    have hm := hg.mul (hh 0) hpqr
    have hb := eLpNorm_smul_le_mul_eLpNorm hg.aestronglyMeasurable (hh 0).aestronglyMeasurable hpqr
    constructor
    · simpa only [Fin.prod_univ_succ, Pi.mul_apply] using hm
    · simp only [Fin.prod_univ_succ]
      exact (show eLpNorm (fun y => h 0 y * ∏ i : Fin m, h i.succ y) p (volume.restrict V) ≤
        eLpNorm (h 0) (q 0) (volume.restrict V) * eLpNorm (fun y => ∏ i : Fin m, h i.succ y) r (volume.restrict V) by
          simpa only [Pi.smul_apply, smul_eq_mul] using hb).trans (mul_le_mul_left' hgb _)

theorem eLpNorm_prod_le (m : ℕ) (V : Set PlaneCoord) (p : ℝ≥0∞) (hp : 1 ≤ p)
    (q : Fin m → ℝ≥0∞) (hq : ∀ i : Fin m, 1 ≤ q i)
    (hs : (∑ i, 1 / (q i).toReal) = 1 / p.toReal)
    (h : Fin m → PlaneCoord → ℝ) (hh : ∀ i : Fin m, Memℒp (h i) (q i) (volume.restrict V)) :
      eLpNorm (fun y => ∏ i, h i y) p (volume.restrict V) ≤ ∏ i, eLpNorm (h i) (q i) (volume.restrict V) :=
  (prodHolder m V p hp q hq (reciprocalSum p hp q hq hs) h hh).2

theorem hoelderExponents (m : ℕ) (hm : 0 < m) (p : ℝ≥0∞) (hp : IsSobolevExponent p) (k : ℕ)
    (hk : 2 < (k : ℝ) * p.toReal) (d : Fin m → ℕ) (hd : ∑ i, d i ≤ k)
    (α : Fin m → ℕ × ℕ) (ha : ∑ i, ((α i).1 + (α i).2 : ℕ) ≤ k - ∑ i, d i) :
    ∃ q : Fin m → ℝ≥0∞,
      (∀ i : Fin m, p ≤ q i ∧ (q i = ∞ →
        2 < ((k : ℝ) - (d i : ℝ) - (((α i).1 + (α i).2 : ℕ) : ℝ)) * p.toReal)) ∧
      (∑ i, 1 / (q i).toReal = 1 / p.toReal) ∧
      (∀ i : Fin m, 1 / (q i).toReal ≥ 1 / p.toReal - ((k : ℝ) - (d i : ℝ) - (((α i).1 + (α i).2 : ℕ) : ℝ)) / 2) := by
  have hpr : 0 < p.toReal := ENNReal.toReal_pos (ne_of_gt (lt_trans (by norm_num : (0:ℝ≥0∞) < 1) hp.1)) hp.2.ne
  have hkr : 0 < (k : ℝ) := by nlinarith
  have hmr : 0 < (m : ℝ) := by exact_mod_cast hm
  let e : Fin m → ℝ := fun i => (d i : ℝ) + (((α i).1 + (α i).2 : ℕ) : ℝ)
  have he0 : ∀ i, 0 ≤ e i := by intro i; dsimp [e]; positivity
  have hes : ∑ i, e i ≤ (k : ℝ) := by
    have h : (∑ i, d i) + (∑ i, ((α i).1 + (α i).2 : ℕ)) ≤ k := by omega
    have h' : ((∑ i, d i : ℕ) : ℝ) + ((∑ i, ((α i).1 + (α i).2 : ℕ) : ℕ) : ℝ) ≤ (k:ℝ) := by exact_mod_cast h
    simpa [e, Finset.sum_add_distrib, Nat.cast_sum] using h'
  have heK (i : Fin m) : e i ≤ (k : ℝ) :=
    (Finset.single_le_sum (fun j _ => he0 j) (Finset.mem_univ i)).trans hes
  let c : ℝ := (p.toReal)⁻¹ / (k : ℝ)
  have hc : 0 < c := by dsimp [c]; positivity
  have hck : c * (k : ℝ) = (p.toReal)⁻¹ := by
    dsimp [c]
    exact div_mul_cancel₀ _ hkr.ne'
  have hc2 : c < 1/2 := by
    dsimp [c]
    apply (div_lt_iff₀ hkr).2
    rw [← one_div]
    exact (div_lt_iff₀ hpr).2 (by nlinarith [hk])
  let D : ℝ := ((p.toReal)⁻¹ - c * (∑ i, e i)) / (m : ℝ)
  have hD : 0 ≤ D := by
    apply div_nonneg _ hmr.le
    rw [← hck]
    exact sub_nonneg.mpr (mul_le_mul_of_nonneg_left hes hc.le)
  let w : Fin m → ℝ := fun i => c * e i + D
  have hw0 (i : Fin m) : 0 ≤ w i := add_nonneg (mul_nonneg hc.le (he0 i)) hD
  have hws : ∑ i, w i = (p.toReal)⁻¹ := by
    simp only [w, Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    dsimp [D]
    field_simp
    <;> ring
  have hwle (i : Fin m) : w i ≤ (p.toReal)⁻¹ :=
    (Finset.single_le_sum (fun j _ => hw0 j) (Finset.mem_univ i)).trans_eq hws
  have hwlower (i : Fin m) : (p.toReal)⁻¹ - ((k : ℝ) - e i) / 2 ≤ w i := by
    have h : c * ((k:ℝ) - e i) ≤ (1/2) * ((k:ℝ) - e i) :=
      mul_le_mul_of_nonneg_right hc2.le (sub_nonneg.mpr (heK i))
    dsimp [w]
    rw [← hck]
    linarith
  have hwzero (i : Fin m) (hi : w i = 0) : e i = 0 := by
    have h1 : 0 ≤ c * e i := mul_nonneg hc.le (he0 i)
    change c * e i + D = 0 at hi
    have h2 : c * e i = 0 := by linarith
    exact (mul_eq_zero.mp h2).resolve_left hc.ne'
  let q : Fin m → ℝ≥0∞ := fun i => if w i = 0 then ∞ else ENNReal.ofReal ((w i)⁻¹)
  have hwrec (i : Fin m) : 1 / (q i).toReal = w i := by
    by_cases hi : w i = 0
    · simp [q,hi]
    · rw [show q i = ENNReal.ofReal ((w i)⁻¹) by simp [q,hi], ENNReal.toReal_ofReal (inv_nonneg.mpr (hw0 i))]
      simp [one_div]
  refine ⟨q,?_,?_,?_⟩
  · intro i
    by_cases hi : w i = 0
    · refine ⟨by simp [q, hi], fun _ => ?_⟩
      have hz := hwzero i hi
      have hz' : (d i : ℝ) + (((α i).1 + (α i).2 : ℕ) : ℝ) = 0 := hz
      have hEq : (k:ℝ) - (d i : ℝ) - (((α i).1 + (α i).2 : ℕ) : ℝ) = (k:ℝ) := by linarith
      rw [hEq]
      exact hk
    · have hwpos : 0 < w i := lt_of_le_of_ne (hw0 i) (Ne.symm hi)
      have hqv : q i = ENNReal.ofReal ((w i)⁻¹) := by simp [q,hi]
      refine ⟨?_,fun htop => ?_⟩
      · rw [hqv, ← ENNReal.ofReal_toReal hp.2.ne]
        apply ENNReal.ofReal_le_ofReal
        rw [← one_div]
        apply (le_div_iff₀ hwpos).2
        have h := hwle i
        rw [← one_div] at h
        rw [mul_comm]
        exact (le_div_iff₀ hpr).1 h
      · rw [hqv] at htop
        exact (ENNReal.ofReal_ne_top htop).elim
  · simp only [hwrec]
    simpa [one_div] using hws
  · intro i
    rw [hwrec]
    have heq : ((k : ℝ) - (d i : ℝ) - (((α i).1 + (α i).2 : ℕ) : ℝ)) = (k:ℝ) - e i := by dsimp [e]; ring
    rw [heq]
    simpa [one_div] using hwlower i

/-- Explicit endpoint obstruction: both reciprocal exponents cannot be strictly positive. -/
theorem oldFiniteEndpointImpossible :
    ¬ ∃ q : Fin 2 → ℝ≥0∞, (∀ i, (3:ℝ≥0∞) ≤ q i ∧ q i < ∞) ∧
      (∑ i, 1 / (q i).toReal = (1:ℝ)/3) ∧ 1 / (q 0).toReal ≥ (1:ℝ)/3 := by
  rintro ⟨q,hq,hs,h0⟩
  have hq1 : 0 < (q 1).toReal := ENNReal.toReal_pos
    (ne_of_gt (lt_of_lt_of_le (by norm_num : (0:ℝ≥0∞) < 3) (hq 1).1)) (hq 1).2.ne
  have h1 : 0 < 1 / (q 1).toReal := one_div_pos.mpr hq1
  rw [Fin.sum_univ_two] at hs
  linarith

end ImplicitAtlas.Impl.Full.XP.TerminalAnalysis.RecoveredFredholm.SectionExp.Product.Hoelder
