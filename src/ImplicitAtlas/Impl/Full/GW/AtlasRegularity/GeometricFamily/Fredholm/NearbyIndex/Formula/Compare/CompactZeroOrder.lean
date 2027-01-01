import ImplicitAtlas.Impl.Full.GW.AtlasRegularity.GeometricFamily.Fredholm.NearbyIndex.Formula.Compare.ZeroOrderEst

/-!
# Compactness of smooth zero-order `(0,1)`-multipliers

Constructs `M_Z : W →L[ℝ] Y` from `ZeroOneMatrix B` and proves `IsCompactOperator M_Z`
by Rellich–Kondrachov (`exists_cauchy_subseq` + `compact_of_seq`).
-/

noncomputable section

open scoped ENNReal Topology
open Set Filter MeasureTheory
open ImplicitAtlas.Full.AN ImplicitAtlas.Full.EL
open ImplicitAtlas.Impl.Full.EL.CylindricalFredholm.Cokernel
open ImplicitAtlas.Full.EL.Impl.SobolevChartCalculus (chartCalculus)
open ImplicitAtlas.Impl.Full.XP.Completion.FredholmAnalysis.Rows.ZeroOrder.Ordinary
open ImplicitAtlas.Impl.Full.XP.Completion.FredholmAnalysis.Rows.ZeroOrder.Glue
open ImplicitAtlas.Impl.Full.XP.Completion.FredholmAnalysis.Rows.ZeroOrder.Bound
open ImplicitAtlas.Impl.Full.XP.Completion.FredholmAnalysis.Rows.ZeroOrder.Weighted

namespace ImplicitAtlas.Impl.Full.GW.AtlasRegularity.GeometricFamily.Fredholm.NearbyIndex.Formula.Compare

set_option maxHeartbeats 1200000

section ZeroOrder
variable {Surf A ι : Type} [Fintype A] [Fintype ι] [DecidableEq ι]
variable (B : CompactNormalizedBundle Surf A ι)

theorem exists_compact_zeroOrder (Z : ZeroOneMatrix B) {k : ℕ} (hk : 2 ≤ k)
    {W Y : Type} [NormedAddCommGroup W] [NormedSpace ℝ W] [CompleteSpace W]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y] [CompleteSpace Y]
    (RW : SobolevRealization B.S B.T k 2 W) (RY : SobolevRealization B.S B.F (k - 1) 2 Y) :
    ∃ M : W →L[ℝ] Y,
      IsCompactOperator M ∧
      ∀ (ξ : W) (a : A),
        RY.sec (M ξ) a =ᵐ[volume.restrict (B.S.core a)] fun y => (Z.Z a y).mulVec (RW.sec ξ a y) := by
  have hk1 : 1 ≤ k := by omega
  have hkm1 : 1 ≤ k - 1 := by omega
  have hexp : IsSobolevExponent (2 : ℝ≥0∞) := ⟨by norm_num, by norm_num⟩
  have hsurj : ∀ ξ : W, ∃ η : Y, ∀ a : A,
      RY.sec η a =ᵐ[volume.restrict (B.S.core a)] fun y => (Z.Z a y).mulVec (RW.sec ξ a y) :=
    fun ξ => RY.surj _ (mul_mem_sobolevSections B Z hk (RW.mem ξ))
  choose f hf using hsurj
  have hadd : ∀ ξ₁ ξ₂ : W, f (ξ₁ + ξ₂) = f ξ₁ + f ξ₂ := fun ξ₁ ξ₂ => by
    apply sub_eq_zero.mp
    apply RY.inj
    intro a
    filter_upwards [hf (ξ₁ + ξ₂) a, hf ξ₁ a, hf ξ₂ a] with y h12 h1 h2
    simp only [map_sub, map_add, Pi.sub_apply, Pi.add_apply, Pi.zero_apply] at h12 h1 h2 ⊢
    rw [h12, h1, h2, Matrix.mulVec_add, sub_self]
  have hsmul : ∀ (r : ℝ) (ξ : W), f (r • ξ) = r • f ξ := fun r ξ => by
    apply sub_eq_zero.mp
    apply RY.inj
    intro a
    filter_upwards [hf (r • ξ) a, hf ξ a] with y hr h1
    simp only [map_sub, _root_.map_smul, Pi.sub_apply, Pi.smul_apply, Pi.zero_apply] at hr h1 ⊢
    rw [hr, h1, Matrix.mulVec_smul, sub_self]
  have hKmul : ∀ a : A, ∃ K : ℝ, 0 ≤ K ∧ ∀ u : PlaneCoord → ι → ℝ,
      IsChartSobolevVec (B.S.core a) (k - 1) 2 u →
      chartSobolevNormVec (B.S.core a) (k - 1) 2 (fun x => (Z.Z a x).mulVec (u x)) ≤
        K * chartSobolevNormVec (B.S.core a) (k - 1) 2 u := fun a =>
    chartVec_mul_le (B.S.isOpen_core a) hkm1
      (fun i j => (smooth_deriv_bounds B Z a (k - 1) i j).1)
      (fun i j => (smooth_deriv_bounds B Z a (k - 1) i j).2)
  choose K hK0 hK using hKmul
  obtain ⟨c₁Y, _, hc₁Ypos, _, hRYnorm⟩ := RY.norm_equiv
  obtain ⟨_, c₂W, _, _, hRWnorm⟩ := RW.norm_equiv
  let Ccard : ℝ := ((chartMultiIndices (k - 1)).card : ℝ)
  have hCcard : 0 ≤ Ccard := Nat.cast_nonneg _
  have hmono_norm : ∀ (a : A) (u : PlaneCoord → ι → ℝ),
      IsChartSobolevVec (B.S.core a) k 2 u →
      chartSobolevNormVec (B.S.core a) (k - 1) 2 u ≤ Ccard * chartSobolevNormVec (B.S.core a) k 2 u := by
    intro a u hu
    rw [chartSobolevNormVec, chartSobolevNormVec, Finset.mul_sum]
    exact Finset.sum_le_sum fun i _ => chartNorm_le_of_le (B.S.isOpen_core a) (Nat.sub_le k 1) (hu i)
  have hbd : ∀ ξ : W, c₁Y * ‖f ξ‖ ≤ (∑ a : A, K a) * Ccard * (c₂W * ‖ξ‖) := by
    intro ξ
    have h1 := (hRYnorm (f ξ)).1
    have h2 : sobolevNorm B.S (k - 1) 2 (RY.sec (f ξ)) ≤
        ∑ a : A, K a * chartSobolevNormVec (B.S.core a) (k - 1) 2 (RW.sec ξ a) := by
      refine Finset.sum_le_sum fun a _ => ?_
      have heq : chartSobolevNormVec (B.S.core a) (k - 1) 2 (RY.sec (f ξ) a) =
          chartSobolevNormVec (B.S.core a) (k - 1) 2 (fun x => (Z.Z a x).mulVec (RW.sec ξ a x)) := by
        refine Finset.sum_congr rfl fun i _ =>
          (chartCalculus.1 (B.S.core a) (B.S.isOpen_core a) (k - 1) 2 hexp _ _
            ((hf ξ a).mono fun x hx => congrFun hx i) ((RY.mem (f ξ)).2 a i)).2.2
      rw [heq]
      exact hK a _ (isChartSobolevVec_of_le (Nat.sub_le k 1) ((RW.mem ξ).2 a))
    have h3 : ∑ a : A, K a * chartSobolevNormVec (B.S.core a) (k - 1) 2 (RW.sec ξ a) ≤
        (∑ a : A, K a) * Ccard * sobolevNorm B.S k 2 (RW.sec ξ) := by
      rw [Finset.sum_mul, Finset.sum_mul]
      refine Finset.sum_le_sum fun a _ => ?_
      rw [mul_assoc]
      refine mul_le_mul_of_nonneg_left ?_ (hK0 a)
      exact (hmono_norm a _ ((RW.mem ξ).2 a)).trans (mul_le_mul_of_nonneg_left
        (Finset.single_le_sum (f := fun c => chartSobolevNormVec (B.S.core c) k 2 (RW.sec ξ c))
          (fun c _ => Finset.sum_nonneg fun _ _ => ENNReal.toReal_nonneg) (Finset.mem_univ a)) hCcard)
    have hKsum : 0 ≤ (∑ a : A, K a) * Ccard := mul_nonneg (Finset.sum_nonneg fun a _ => hK0 a) hCcard
    exact h1.trans (h2.trans (h3.trans (mul_le_mul_of_nonneg_left (hRWnorm ξ).2 hKsum)))
  let flin : W →ₗ[ℝ] Y := { toFun := f, map_add' := hadd, map_smul' := hsmul }
  let M : W →L[ℝ] Y := flin.mkContinuous ((∑ a : A, K a) * Ccard * c₂W / c₁Y) fun ξ => by
    rw [div_mul_eq_mul_div, le_div_iff₀ hc₁Ypos]
    calc ‖flin ξ‖ * c₁Y = c₁Y * ‖f ξ‖ := mul_comm _ _
      _ ≤ (∑ a : A, K a) * Ccard * (c₂W * ‖ξ‖) := hbd ξ
      _ = (∑ a : A, K a) * Ccard * c₂W * ‖ξ‖ := by ring
  refine ⟨M, ?_, hf⟩
  refine compact_of_seq M fun ξ hξ => ?_
  obtain ⟨φ, hφ_mono, hφ⟩ := exists_cauchy_subseq hk1 B.S.core B.S.isOpen_core
    (fun a => (B.S.relCompact_core a).1) (fun a n => RW.sec (ξ n) a)
    (fun a z hz => localSource_core_gen B RW ξ hξ a z hz)
  refine ⟨φ, hφ_mono, Metric.cauchySeq_iff.mpr fun ε hε => ?_⟩
  let Mtot : ℝ := (∑ a : A, K a) + 1
  have hMpos : 0 < Mtot := by
    have : 0 ≤ ∑ a : A, K a := Finset.sum_nonneg fun a _ => hK0 a
    dsimp only [Mtot]; linarith
  have hδpos : 0 < c₁Y * ε / Mtot := by positivity
  choose Na hNa using fun a : A => hφ a (c₁Y * ε / Mtot) hδpos
  refine ⟨Finset.univ.sup Na, fun i hi j hj => ?_⟩
  rw [dist_eq_norm, ← map_sub]
  have h1 := (hRYnorm (M (ξ (φ i) - ξ (φ j)))).1
  have h2 : sobolevNorm B.S (k - 1) 2 (RY.sec (M (ξ (φ i) - ξ (φ j)))) ≤
      ∑ a : A, K a * chartSobolevNormVec (B.S.core a) (k - 1) 2
        (RW.sec (ξ (φ i)) a - RW.sec (ξ (φ j)) a) := by
    refine Finset.sum_le_sum fun a _ => ?_
    have hsec : RW.sec (ξ (φ i) - ξ (φ j)) a = RW.sec (ξ (φ i)) a - RW.sec (ξ (φ j)) a := by
      rw [map_sub]; rfl
    have heq : chartSobolevNormVec (B.S.core a) (k - 1) 2 (RY.sec (M (ξ (φ i) - ξ (φ j))) a) =
        chartSobolevNormVec (B.S.core a) (k - 1) 2
          (fun x => (Z.Z a x).mulVec ((RW.sec (ξ (φ i)) a - RW.sec (ξ (φ j)) a) x)) := by
      refine Finset.sum_congr rfl fun l _ =>
        (chartCalculus.1 (B.S.core a) (B.S.isOpen_core a) (k - 1) 2 hexp _ _
          ((hf (ξ (φ i) - ξ (φ j)) a).mono fun x hx => by rw [hsec] at hx; exact congrFun hx l)
          ((RY.mem (M (ξ (φ i) - ξ (φ j)))).2 a l)).2.2
    rw [heq]
    have hmem : IsChartSobolevVec (B.S.core a) (k - 1) 2 (RW.sec (ξ (φ i)) a - RW.sec (ξ (φ j)) a) := by
      rw [← hsec]; exact isChartSobolevVec_of_le (Nat.sub_le k 1) ((RW.mem _).2 a)
    exact hK a _ hmem
  have h3 : ∑ a : A, K a * chartSobolevNormVec (B.S.core a) (k - 1) 2
      (RW.sec (ξ (φ i)) a - RW.sec (ξ (φ j)) a) ≤ (∑ a : A, K a) * (c₁Y * ε / Mtot) := by
    rw [Finset.sum_mul]
    refine Finset.sum_le_sum fun a _ => mul_le_mul_of_nonneg_left
      (le_of_lt (hNa a i j (le_trans (Finset.le_sup (f := Na) (Finset.mem_univ a)) hi)
        (le_trans (Finset.le_sup (f := Na) (Finset.mem_univ a)) hj))) (hK0 a)
  have h4 : (∑ a : A, K a) * (c₁Y * ε / Mtot) < c₁Y * ε := by
    have hlt : ∑ a : A, K a < Mtot := by dsimp only [Mtot]; linarith
    have := mul_lt_mul_of_pos_right hlt hδpos
    rwa [mul_div_cancel₀ _ hMpos.ne'] at this
  have h5 : c₁Y * ‖M (ξ (φ i) - ξ (φ j))‖ < c₁Y * ε := lt_of_le_of_lt (h1.trans (h2.trans h3)) h4
  exact (mul_lt_mul_left hc₁Ypos).mp h5

end ZeroOrder

end ImplicitAtlas.Impl.Full.GW.AtlasRegularity.GeometricFamily.Fredholm.NearbyIndex.Formula.Compare
end
