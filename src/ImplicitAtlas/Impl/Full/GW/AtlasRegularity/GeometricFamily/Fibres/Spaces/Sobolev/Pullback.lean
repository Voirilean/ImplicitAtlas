import ImplicitAtlas.Impl.Full.GW.AtlasRegularity.GeometricFamily.Fibres.Spaces.Sobolev.ChainRule

/-!
# Uniform Smooth Chart and Matrix Pullback Bounds

Provides `pullback_iteratedFDeriv_bound` for `(M x).mulVec (h (Φ x))` on compact sets.
-/

set_option maxHeartbeats 600000

noncomputable section
open scoped Manifold ContDiff BigOperators
open ImplicitAtlas.Full ImplicitAtlas.Full.GW ImplicitAtlas.Full.GW.Vertical
open ImplicitAtlas.Full.GW.AtlasRegularityStages ImplicitAtlas.Full.GW.AtlasFamily
open ImplicitAtlas.Full.GW.AtlasFamilyFibres
open ImplicitAtlas.Impl.Full.GW.AtlasRegularity.GeometricFamily.Fibres.Insert
open Set Topology Filter AN EL DM

namespace ImplicitAtlas.Impl.Full.GW.AtlasRegularity.GeometricFamily.Fibres.Spaces.Sobolev

/-- Uniform `C^m` pullback bound under a smooth chart `Φ` and smooth matrix multiplier `M`
on a compact subset `K ⊆ W`. -/
theorem pullback_iteratedFDeriv_bound {ι : Type*} [Fintype ι]
    {W V K : Set PlaneCoord} (hW : IsOpen W) (hV : IsOpen V) (hK : IsCompact K) (hKW : K ⊆ W)
    {Φ : PlaneCoord → PlaneCoord} (hΦ : ContDiffOn ℝ ∞ Φ W) (hmap : Set.MapsTo Φ W V)
    {M : PlaneCoord → Matrix ι ι ℝ} (hM : ContDiffOn ℝ ∞ (fun y i j => M y i j) W)
    (m : ℕ) :
    ∃ C : ℝ, 0 < C ∧ ∀ (h : PlaneCoord → ι → ℝ) (B : ℝ), 0 ≤ B →
      ContDiffOn ℝ (m : WithTop ℕ∞) h V →
      (∀ y ∈ Φ '' K, ∀ j ≤ m, ‖iteratedFDeriv ℝ j h y‖ ≤ B) →
      ContDiffOn ℝ (m : WithTop ℕ∞) (fun x => (M x).mulVec (h (Φ x))) W ∧
      ∀ x ∈ K, ∀ l ≤ m, ‖iteratedFDeriv ℝ l (fun z => (M z).mulVec (h (Φ z))) x‖ ≤ C * B := by
  have hΦ_bd : ∃ A : ℝ, 1 ≤ A ∧ ∀ x ∈ K, ∀ j ≤ m, ‖iteratedFDeriv ℝ j Φ x‖ ≤ A := by
    have hcont : ContinuousOn (fun x => ∑ j ∈ Finset.range (m + 1), ‖iteratedFDeriv ℝ j Φ x‖) K := by
      refine continuousOn_finset_sum _ fun j _ => ContinuousOn.norm ?_
      exact ((hΦ.continuousOn_iteratedFDerivWithin (WithTop.coe_le_coe.mpr le_top) hW.uniqueDiffOn).mono hKW).congr
        fun x hx => (iteratedFDerivWithin_of_isOpen j hW (hKW hx)).symm
    obtain ⟨A₀, hA₀⟩ := hK.exists_bound_of_continuousOn hcont
    refine ⟨max 1 A₀, le_max_left _ _, fun x hx j hj => ?_⟩
    have h1 : ‖iteratedFDeriv ℝ j Φ x‖ ≤ ∑ r ∈ Finset.range (m + 1), ‖iteratedFDeriv ℝ r Φ x‖ :=
      Finset.single_le_sum (f := fun r => ‖iteratedFDeriv ℝ r Φ x‖)
        (fun _ _ => norm_nonneg _) (Finset.mem_range.mpr (Nat.lt_succ_of_le hj))
    have h2 : ∑ r ∈ Finset.range (m + 1), ‖iteratedFDeriv ℝ r Φ x‖ ≤ A₀ := by
      have := hA₀ x hx
      rw [Real.norm_eq_abs, abs_of_nonneg (Finset.sum_nonneg fun _ _ => norm_nonneg _)] at this
      exact this
    exact (h1.trans h2).trans (le_max_right _ _)
  obtain ⟨A, hA1, hA⟩ := hΦ_bd
  have hMij_inf : ∀ i j : ι, ContDiffOn ℝ ∞ (fun z => M z i j) W := fun i j =>
    contDiffOn_pi.mp (contDiffOn_pi.mp hM i) j
  have hM_bd : ∃ M₀ : ℝ, 0 ≤ M₀ ∧ ∀ x ∈ K, ∀ i j : ι, ∀ r ≤ m,
      ‖iteratedFDeriv ℝ r (fun z => M z i j) x‖ ≤ M₀ := by
    have hcont : ContinuousOn (fun x => ∑ i : ι, ∑ j : ι, ∑ r ∈ Finset.range (m + 1),
        ‖iteratedFDeriv ℝ r (fun z => M z i j) x‖) K := by
      refine continuousOn_finset_sum _ fun i _ => continuousOn_finset_sum _ fun j _ =>
        continuousOn_finset_sum _ fun r _ => ContinuousOn.norm ?_
      exact (((hMij_inf i j).continuousOn_iteratedFDerivWithin (WithTop.coe_le_coe.mpr le_top)
        hW.uniqueDiffOn).mono hKW).congr fun x hx =>
        (iteratedFDerivWithin_of_isOpen r hW (hKW hx)).symm
    obtain ⟨M₀, hM₀⟩ := hK.exists_bound_of_continuousOn hcont
    refine ⟨max 0 M₀, le_max_left _ _, fun x hx i j r hr => ?_⟩
    have h1 : ‖iteratedFDeriv ℝ r (fun z => M z i j) x‖ ≤
        ∑ i' : ι, ∑ j' : ι, ∑ r' ∈ Finset.range (m + 1),
          ‖iteratedFDeriv ℝ r' (fun z => M z i' j') x‖ := by
      refine le_trans ?_ (Finset.single_le_sum
        (fun _ _ => Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => norm_nonneg _)
        (Finset.mem_univ i))
      refine le_trans ?_ (Finset.single_le_sum
        (fun _ _ => Finset.sum_nonneg fun _ _ => norm_nonneg _) (Finset.mem_univ j))
      exact Finset.single_le_sum (f := fun r' => ‖iteratedFDeriv ℝ r' (fun z => M z i j) x‖)
        (fun _ _ => norm_nonneg _) (Finset.mem_range.mpr (Nat.lt_succ_of_le hr))
    have h2 := hM₀ x hx
    rw [Real.norm_eq_abs, abs_of_nonneg (Finset.sum_nonneg fun _ _ =>
      Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => norm_nonneg _)] at h2
    exact (h1.trans h2).trans (le_max_right _ _)
  obtain ⟨M₀, hM₀0, hM₀⟩ := hM_bd
  let C_comp : ℝ := compConst m * A ^ m
  have hC_comp_pos : 0 < C_comp := mul_pos (compConst_pos m) (by positivity)
  let C : ℝ := (Fintype.card ι : ℝ) * (4 ^ m : ℝ) * M₀ * C_comp + 1
  have hC_pos : 0 < C := by positivity
  refine ⟨C, hC_pos, fun h B hB hh hbd => ?_⟩
  have hm_le : (m : WithTop ℕ∞) ≤ ∞ := WithTop.coe_le_coe.mpr le_top
  have hcomp_cd : ContDiffOn ℝ (m : WithTop ℕ∞) (h ∘ Φ) W := hh.comp (hΦ.of_le hm_le) hmap
  have hMij : ∀ i j : ι, ContDiffOn ℝ (m : WithTop ℕ∞) (fun z => M z i j) W := fun i j =>
    (hMij_inf i j).of_le hm_le
  have hprod_cd : ContDiffOn ℝ (m : WithTop ℕ∞) (fun z => (M z).mulVec (h (Φ z))) W := by
    rw [contDiffOn_pi]
    intro i
    simp only [Matrix.mulVec, dotProduct]
    exact ContDiffOn.sum fun j _ => (hMij i j).mul (contDiffOn_pi.mp hcomp_cd j)
  refine ⟨hprod_cd, fun x hx l hl => ?_⟩
  have hcomp_j_bd : ∀ j : ι, ∀ q ≤ m, ‖iteratedFDeriv ℝ q (fun z => (h ∘ Φ) z j) x‖ ≤ C_comp * B := by
    intro j q hq
    have hhj_at : ContDiffAt ℝ (q : WithTop ℕ∞) (fun y => h y j) (Φ x) :=
      ((contDiffOn_pi.mp hh j).of_le (by exact_mod_cast hq)).contDiffAt (hV.mem_nhds (hmap (hKW hx)))
    have hΦ_at : ContDiffAt ℝ (q : WithTop ℕ∞) Φ x :=
      (hΦ.of_le hm_le).contDiffAt (hW.mem_nhds (hKW hx)) |>.of_le (by exact_mod_cast hq)
    have hhb : ∀ r ≤ q, ‖iteratedFDeriv ℝ r (fun y => h y j) (Φ x)‖ ≤ B := by
      intro r hr
      have hca : ContDiffAt ℝ (r : WithTop ℕ∞) h (Φ x) :=
        (hh.of_le (by exact_mod_cast (hr.trans hq))).contDiffAt (hV.mem_nhds (hmap (hKW hx)))
      have hproj := (ContinuousLinearMap.proj (R := ℝ) j).iteratedFDeriv_comp_left hca le_rfl
      have hpn : ‖ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : ι => ℝ) j‖ ≤ 1 :=
        ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun v => by simpa using norm_le_pi_norm v j
      calc ‖iteratedFDeriv ℝ r (fun y => h y j) (Φ x)‖
          = ‖(ContinuousLinearMap.proj (R := ℝ) j).compContinuousMultilinearMap
              (iteratedFDeriv ℝ r h (Φ x))‖ := by rw [← hproj]; rfl
        _ ≤ ‖ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : ι => ℝ) j‖ *
              ‖iteratedFDeriv ℝ r h (Φ x)‖ :=
            ContinuousLinearMap.norm_compContinuousMultilinearMap_le _ _
        _ ≤ 1 * ‖iteratedFDeriv ℝ r h (Φ x)‖ := mul_le_mul_of_nonneg_right hpn (norm_nonneg _)
        _ = ‖iteratedFDeriv ℝ r h (Φ x)‖ := one_mul _
        _ ≤ B := hbd (Φ x) ⟨x, hx, rfl⟩ r (hr.trans hq)
    have hle := norm_iteratedFDeriv_comp_scalar_le q hB hA1 hhj_at hΦ_at hhb
      (fun r hr => hA x hx r (hr.trans hq))
    have hc_le : compConst q ≤ compConst m := compConst_mono hq
    have hp_le : A ^ q ≤ A ^ m := pow_le_pow_right₀ hA1 hq
    have hcmB : 0 ≤ compConst m * B := mul_nonneg (compConst_pos m).le hB
    calc ‖iteratedFDeriv ℝ q (fun z => (h ∘ Φ) z j) x‖
        ≤ compConst q * B * A ^ q := hle
      _ ≤ compConst m * B * A ^ m := by gcongr
      _ = C_comp * B := by ring
  refine norm_iteratedFDeriv_pi_le hW (hprod_cd.of_le (by exact_mod_cast hl)) (hKW hx)
    (mul_nonneg hC_pos.le hB) fun i => ?_
  have heq_i : (fun z => (M z).mulVec (h (Φ z)) i) =
      fun z => ∑ j : ι, M z i j * (h ∘ Φ) z j := by
    funext z; simp [Matrix.mulVec, dotProduct]
  rw [heq_i]
  have hM_at : ∀ j : ι, ContDiffAt ℝ (l : WithTop ℕ∞) (fun z => M z i j) x := fun j =>
    ((hMij i j).of_le (by exact_mod_cast hl)).contDiffAt (hW.mem_nhds (hKW hx))
  have hc_at : ∀ j : ι, ContDiffAt ℝ (l : WithTop ℕ∞) (fun z => (h ∘ Φ) z j) x := fun j =>
    ((contDiffOn_pi.mp hcomp_cd j).of_le (by exact_mod_cast hl)).contDiffAt (hW.mem_nhds (hKW hx))
  rw [iteratedFDeriv_sum_at fun j _ => (hM_at j).mul (hc_at j)]
  calc ‖∑ j : ι, iteratedFDeriv ℝ l (fun z => M z i j * (h ∘ Φ) z j) x‖
      ≤ ∑ j : ι, ‖iteratedFDeriv ℝ l (fun z => M z i j * (h ∘ Φ) z j) x‖ := norm_sum_le _ _
    _ ≤ ∑ _j : ι, (4 ^ l : ℝ) * M₀ * (C_comp * B) := by
        refine Finset.sum_le_sum fun j _ => ?_
        exact norm_iteratedFDeriv_mul_at_le l hM₀0 (mul_nonneg hC_comp_pos.le hB)
          (hM_at j) (hc_at j)
          (fun r hr => hM₀ x hx i j r (hr.trans hl))
          (fun r hr => hcomp_j_bd j r (hr.trans hl))
    _ = (Fintype.card ι : ℝ) * (4 ^ l : ℝ) * M₀ * (C_comp * B) := by
        simp [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]; ring
    _ ≤ C * B := by
        dsimp only [C]
        have hpow : (4 ^ l : ℝ) ≤ (4 ^ m : ℝ) := pow_le_pow_right₀ (by norm_num) hl
        nlinarith [mul_nonneg (Nat.cast_nonneg (Fintype.card ι))
          (mul_nonneg hM₀0 (mul_nonneg hC_comp_pos.le hB))]

end ImplicitAtlas.Impl.Full.GW.AtlasRegularity.GeometricFamily.Fibres.Spaces.Sobolev
