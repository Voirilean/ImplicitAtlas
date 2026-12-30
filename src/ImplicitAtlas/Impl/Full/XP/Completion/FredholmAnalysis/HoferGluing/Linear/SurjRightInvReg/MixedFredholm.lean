import ImplicitAtlas.Impl.Full.XP.Completion.FredholmAnalysis.HoferGluing.Linear.SurjRightInvReg.EndSolve
import ImplicitAtlas.Impl.Full.XP.Completion.FredholmAnalysis.HoferGluing.Linear.SurjRightInvReg.CompactMul
import ImplicitAtlas.Impl.Full.XP.Completion.FredholmAnalysis.HoferGluing.Linear.SurjRightInvReg.MixedOp
import ImplicitAtlas.Impl.Full.XP.Completion.FredholmAnalysis.FloerOperatorFredholm.Basic
import ImplicitAtlas.Impl.Full.XP.Completion.FredholmAnalysis.HoferGluing.Associativity.TripleLinear.ShiftComm

/-!
# Fredholmness of the mixed-weight linearized Floer operator and `MixedWeightPiece`

Assembles the first of the three analytic pieces required by `floerGluingRightInvReg_of_pieces`:
1. `fredholmCondition_add_halfComm_smooth`: for a smooth end-constant Floer cylinder `x` with
   nontrivial target fibre, `A + B` is Fredholm by combining a two-sided parametrix `(QL_A, QR_A)`
   for `A` with the end-localized parametrix `P_end` from `EndSolve.exists_endParametrix` and the
   compact commutators / cutoffs from `CompactMul`.
2. `fredholmCondition_add_halfComm`: for any Floer cylinder `x`, reduces to the smooth
   end-constant case via complex-linear bundle transport (`Perturbation.Transport`, `SmoothMap`,
   `Perturbation.Models`, `Perturbation.Compact`), observing that complex-linear transport commutes
   pointwise with `halfCommForm`.
3. `exists_mixedWeightPiece`: packages the mixed-weight spaces, operator `D`, Fredholmness, and
   surjective stabilization into `Nonempty (MixedWeightPiece m b₀ A C)`.
-/

noncomputable section

set_option maxHeartbeats 1200000
set_option synthInstance.maxHeartbeats 400000

namespace ImplicitAtlas.Impl.Full.XP.Completion.FredholmAnalysis.HoferGluing.Linear.SurjRightInvReg

open Set Filter Topology MeasureTheory
open ImplicitAtlas.Full.EL ImplicitAtlas.Full.AN
open ImplicitAtlas.Impl.Full.XP.Completion.FredholmAnalysis
open ImplicitAtlas.Impl.Full.XP.Completion.FredholmAnalysis.FloerBridge
open ImplicitAtlas.Impl.Full.XP.Completion.FredholmAnalysis.FloerOperatorFredholm.Presentation (sg)
open ImplicitAtlas.Impl.Full.XP.TerminalAnalysis.RecoveredFredholm.Elliptic.Cylindrical
open ImplicitAtlas.Impl.Full.XP.TerminalAnalysis.RecoveredFredholm.FloerConnectionSection.Model
open scoped Manifold ContDiff

/-! ### 1. Elementary support helpers for cutoffs -/

private theorem sg_cases (b₀ : Bool) : sg b₀ = 1 ∨ sg b₀ = -1 := by
  cases b₀ <;> simp [sg]

private theorem contDiff_deriv_infty {φ : ℝ → ℝ} (hφ : ContDiff ℝ ∞ φ) :
    ContDiff ℝ ∞ (deriv φ) := by
  have h1 : ContDiff ℝ ∞ (fun s : ℝ => fderiv ℝ φ s (1 : ℝ)) :=
    (hφ.fderiv_right (m := ((⊤ : ℕ∞) : WithTop ℕ∞)) (by simp)).clm_apply contDiff_const
  have heq : deriv φ = fun s : ℝ => fderiv ℝ φ s (1 : ℝ) := by
    funext s
    have hd : HasDerivAt φ (deriv φ s) s :=
      (hφ.differentiable (by simp) s).hasDerivAt
    have h2 := congrArg (fun L => L (1 : ℝ)) hd.hasFDerivAt.fderiv
    simp only [ContinuousLinearMap.smulRight_apply, ContinuousLinearMap.one_apply, one_smul] at h2
    exact h2.symm
  rwa [heq]

private theorem deriv_eq_zero_of_const_on_ends {b₀ : Bool} {φ : ℝ → ℝ} {a b c₀ c₁ : ℝ}
    (ha : ∀ s, sg b₀ * s ≤ a → φ s = c₀) (hb : ∀ s, b ≤ sg b₀ * s → φ s = c₁)
    {M : ℝ} (hMa : -M < a) (hMb : b < M) :
    ∀ s, M ≤ |s| → deriv φ s = 0 := by
  intro s hs
  have hsg_mul : |sg b₀ * s| = |s| := by
    rcases sg_cases b₀ with h | h <;> simp [h]
  have hcases : M ≤ sg b₀ * s ∨ sg b₀ * s ≤ -M := by
    have h1 : M ≤ |sg b₀ * s| := hsg_mul.symm ▸ hs
    rcases le_total 0 (sg b₀ * s) with h0 | h0
    · left; rwa [abs_of_nonneg h0] at h1
    · right; rw [abs_of_nonpos h0] at h1; linarith
  rcases hcases with hhi | hlo
  · have hev : φ =ᶠ[𝓝 s] fun _ => c₁ := by
      have hopen : IsOpen {t : ℝ | b < sg b₀ * t} :=
        isOpen_lt continuous_const (continuous_const.mul continuous_id)
      filter_upwards [hopen.mem_nhds (show b < sg b₀ * s by linarith)] with t ht
      exact hb t (le_of_lt ht)
    rw [hev.deriv_eq, deriv_const]
  · have hev : φ =ᶠ[𝓝 s] fun _ => c₀ := by
      have hopen : IsOpen {t : ℝ | sg b₀ * t < a} :=
        isOpen_lt (continuous_const.mul continuous_id) continuous_const
      filter_upwards [hopen.mem_nhds (show sg b₀ * s < a by linarith)] with t ht
      exact ha t (le_of_lt ht)
    rw [hev.deriv_eq, deriv_const]

private theorem deriv_halfSmooth_zero_of_lt {b₀ : Bool} {s : ℝ} (hs : sg b₀ * s < 1) :
    deriv (halfSmooth b₀) s = 0 := by
  cases b₀ with
  | true =>
    simp only [sg, ↓reduceIte, one_mul] at hs
    have hev : halfSmooth true =ᶠ[𝓝 s] fun _ => (0 : ℝ) := by
      filter_upwards [Iio_mem_nhds hs] with t ht
      exact halfSmooth_true_of_le_one (le_of_lt ht)
    rw [hev.deriv_eq, deriv_const]
  | false =>
    simp only [sg, Bool.false_eq_true, if_false, neg_one_mul] at hs
    have hev : halfSmooth false =ᶠ[𝓝 s] fun _ => (0 : ℝ) := by
      filter_upwards [Ioi_mem_nhds (show -1 < s by linarith)] with t ht
      exact halfSmooth_false_of_neg_one_le (le_of_lt ht)
    rw [hev.deriv_eq, deriv_const]

/-! ### 2. Smooth end-constant case via two-sided parametrix -/

theorem fredholmCondition_add_halfComm_smooth
    {x : FloerOperatorDatum} [Nontrivial x.raw.target.E]
    (hsm : ContMDiff 𝓘(ℝ, PlaneCoord) x.raw.target.I ∞ x.raw.liftMap)
    (hR : ∃ R : ℝ, ∀ y : PlaneCoord, R ≤ |y 1| →
      x.raw.liftMap y = if 0 ≤ y 1 then x.raw.p.loop (y 0 : FloerTime)
        else x.raw.q.loop (y 0 : FloerTime))
    (b₀ : Bool)
    {W Y : Type}
    [NormedAddCommGroup W] [NormedSpace ℝ W] [CompleteSpace W]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y] [CompleteSpace Y]
    (ms : FloerSourceModel x W) (mt : FloerTargetModel x Y)
    (A : W →L[ℝ] Y) (hA : RealizesFloerDerivativeOn ms mt A)
    (B : W →L[ℝ] Y)
    (hB : ∀ w ξ, ms.rel w ξ → mt.rel (B w) (halfCommForm x b₀ ξ)) :
    fredholmCondition (A + B) := by
  have hFredA : fredholmCondition A := FloerOperatorFredholm.proved x W Y ms mt A hA
  obtain ⟨QL_A, QR_A, hLA, hRA⟩ := FredholmTools.exists_parametrix A hFredA
  have hB' : ∀ w ξ, ms.rel w ξ →
      mt.rel (B w) (axialMulForm x (fun s => -(x.raw.δ / 2) * deriv (halfSmooth b₀) s) ξ) := hB
  obtain ⟨M, P_end, ψ_end, χ_end_in, χ_end, M_ψW, M_ψY, M_χinY, M_χW, M_χY,
    hM3, hψ_sm, hχin_sm, hχ_sm, hψ0, hψ1, hχin0, hχin1, hχ0, hχ1,
    hM_ψW, hM_ψY, hM_χinY, hM_χW, hM_χY, hRight_end, hLeft_end⟩ :=
    exists_endParametrix hsm hR b₀ ms mt A hA B hB'
  -- Compact commutators `K_χ = [A, M_χ]`, `K_ψ = [A, M_ψ]`, and cutoff `K_B = (1 - M_χ) B`
  obtain ⟨K_χ, hK_χ_rel, hK_χ_comp⟩ := exists_compactMul_clm hsm ms mt
    (fun s => -(1 / 2 : ℝ) * deriv χ_end s)
    (contDiff_const.mul (contDiff_deriv_infty hχ_sm))
    (M := M + 5) (by linarith) fun s hs => by
      dsimp only
      rw [deriv_eq_zero_of_const_on_ends hχ0 hχ1 (by linarith) (by linarith) s hs, mul_zero]
  obtain ⟨K_ψ, hK_ψ_rel, hK_ψ_comp⟩ := exists_compactMul_clm hsm ms mt
    (fun s => -(1 / 2 : ℝ) * deriv ψ_end s)
    (contDiff_const.mul (contDiff_deriv_infty hψ_sm))
    (M := M + 5) (by linarith) fun s hs => by
      dsimp only
      rw [deriv_eq_zero_of_const_on_ends hψ0 hψ1 (by linarith) (by linarith) s hs, mul_zero]
  obtain ⟨K_B, hK_B_rel, hK_B_comp⟩ := exists_compactMul_clm hsm ms mt
    (fun s => (1 - χ_end s) * (-(x.raw.δ / 2) * deriv (halfSmooth b₀) s))
    ((contDiff_const.sub hχ_sm).mul
      (contDiff_const.mul (contDiff_deriv_halfSmooth b₀)))
    (M := M + 5) (by linarith) fun s hs => by
      dsimp only
      have hsg_mul : |sg b₀ * s| = |s| := by rcases sg_cases b₀ with h | h <;> simp [h]
      have h1 : M + 5 ≤ |sg b₀ * s| := hsg_mul.symm ▸ hs
      rcases le_total 0 (sg b₀ * s) with h0 | h0
      · rw [abs_of_nonneg h0] at h1
        rw [hχ1 s (by linarith), sub_self, zero_mul]
      · rw [abs_of_nonpos h0] at h1
        rw [deriv_halfSmooth_zero_of_lt (by linarith), mul_zero, mul_zero]
  have hcomm_χ : A.comp M_χW - M_χY.comp A = K_χ :=
    comm_cut_floer ms mt A hA χ_end hχ_sm M_χW hM_χW M_χY hM_χY K_χ hK_χ_rel
  have hcomm_ψ : A.comp M_ψW - M_ψY.comp A = K_ψ :=
    comm_cut_floer ms mt A hA ψ_end hψ_sm M_ψW hM_ψW M_ψY hM_ψY K_ψ hK_ψ_rel
  -- Pointwise commutation of `B` with scalar axial multipliers
  have hMB_comm : ∀ (φ : ℝ → ℝ) (MW : W →L[ℝ] W) (MY : Y →L[ℝ] Y),
      (∀ w ξ, ms.rel w ξ → ms.rel (MW w) (fun y => φ (y 1) • ξ y)) →
      (∀ y η, mt.rel y η → mt.rel (MY y) (fun z => φ (z 1) • η z)) →
      MY.comp B = B.comp MW := by
    intro φ MW MY hMW hMY
    ext w
    obtain ⟨ξ, hξ⟩ := ms.isRealization.exists_rep w
    have h1 : mt.rel (MY (B w)) (fun y => φ (y 1) • halfCommForm x b₀ ξ y) :=
      hMY (B w) _ (hB w ξ hξ)
    have h2 : mt.rel (B (MW w)) (halfCommForm x b₀ (fun y => φ (y 1) • ξ y)) :=
      hB (MW w) _ (hMW w ξ hξ)
    have heq : (fun y => φ (y 1) • halfCommForm x b₀ ξ y) =
        halfCommForm x b₀ (fun y => φ (y 1) • ξ y) := by
      funext y; ext v
      simp only [halfCommForm, ContinuousLinearMap.smul_apply, antiForm_apply, jField,
        _root_.map_smul, smul_add, smul_comm (φ (y 1))]
    rw [heq] at h1
    exact mt.isRealization.unique _ _ _ h1 h2
  have hMB_χ : M_χY.comp B = B.comp M_χW := hMB_comm χ_end M_χW M_χY hM_χW hM_χY
  have hMB_ψ : M_ψY.comp B = B.comp M_ψW := hMB_comm ψ_end M_ψW M_ψY hM_ψW hM_ψY
  have hKB_left : (ContinuousLinearMap.id ℝ Y - M_χY).comp B = K_B := by
    ext w
    obtain ⟨ξ, hξ⟩ := ms.isRealization.exists_rep w
    have h1 : mt.rel (B w) (halfCommForm x b₀ ξ) := hB w ξ hξ
    have h2 : mt.rel (M_χY (B w)) (fun y => χ_end (y 1) • halfCommForm x b₀ ξ y) :=
      hM_χY (B w) _ h1
    have h3 : mt.rel ((ContinuousLinearMap.id ℝ Y - M_χY) (B w))
        (halfCommForm x b₀ ξ + (-1 : ℝ) • (fun y => χ_end (y 1) • halfCommForm x b₀ ξ y)) := by
      have h := mt.isRealization.rel_add _ _ _ _ h1 (mt.isRealization.rel_smul (-1) _ _ h2)
      simpa only [ContinuousLinearMap.sub_apply, ContinuousLinearMap.id_apply, neg_one_smul,
        ← sub_eq_add_neg] using h
    have heq : halfCommForm x b₀ ξ + (-1 : ℝ) • (fun y => χ_end (y 1) • halfCommForm x b₀ ξ y) =
        axialMulForm x (fun s => (1 - χ_end s) * (-(x.raw.δ / 2) * deriv (halfSmooth b₀) s)) ξ := by
      funext y; ext v
      simp only [Pi.add_apply, Pi.smul_apply, ContinuousLinearMap.add_apply,
        ContinuousLinearMap.smul_apply, halfCommForm, halfCommScalar, axialMulForm]
      module
    rw [heq] at h3
    exact mt.isRealization.unique _ _ _ h3 (hK_B_rel w ξ hξ)
  have hKB_right : B.comp (ContinuousLinearMap.id ℝ W - M_χW) = K_B := by
    rw [← hKB_left]
    ext w
    have h := congrArg (fun T : W →L[ℝ] Y => T w) hMB_χ
    simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.sub_apply,
      ContinuousLinearMap.id_apply, map_sub] at h ⊢
    rw [h]
  have hχ_abs : (ContinuousLinearMap.id ℝ Y - M_χY).comp (ContinuousLinearMap.id ℝ Y - M_χinY) =
      ContinuousLinearMap.id ℝ Y - M_χinY := by
    ext y
    obtain ⟨η, hη⟩ := mt.isRealization.exists_rep y
    have h1 : mt.rel ((ContinuousLinearMap.id ℝ Y - M_χinY) y)
        (η + (-1 : ℝ) • (fun z => χ_end_in (z 1) • η z)) := by
      have h := mt.isRealization.rel_add _ _ _ _ hη (mt.isRealization.rel_smul (-1) _ _ (hM_χinY y η hη))
      simpa only [ContinuousLinearMap.sub_apply, ContinuousLinearMap.id_apply, neg_one_smul,
        ← sub_eq_add_neg] using h
    have h2 : mt.rel (M_χY ((ContinuousLinearMap.id ℝ Y - M_χinY) y))
        (fun z => χ_end (z 1) • (η + (-1 : ℝ) • (fun z => χ_end_in (z 1) • η z)) z) :=
      hM_χY _ _ h1
    have hzero : (fun z => χ_end (z 1) • (η + (-1 : ℝ) • (fun z => χ_end_in (z 1) • η z)) z) = 0 := by
      funext z
      simp only [Pi.add_apply, Pi.smul_apply, Pi.zero_apply, neg_one_smul, Pi.neg_apply]
      rcases le_total (sg b₀ * z 1) (M + 3) with hle | hge
      · rw [hχ0 (z 1) hle, zero_smul]
      · rw [hχin1 (z 1) hge, one_smul, add_neg_cancel, smul_zero]
    rw [hzero] at h2
    have hrel0 : mt.rel 0 0 := by
      simpa using mt.isRealization.rel_smul (0 : ℝ) y η hη
    have hM0 : M_χY ((ContinuousLinearMap.id ℝ Y - M_χinY) y) = 0 :=
      mt.isRealization.unique _ _ _ h2 hrel0
    simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.sub_apply,
      ContinuousLinearMap.id_apply]
    change (y - M_χinY y) - M_χY ((ContinuousLinearMap.id ℝ Y - M_χinY) y) = y - M_χinY y
    rw [hM0, sub_zero]
  -- Two-sided parametrix `(QL, QR)` for `A + B`
  let QL : Y →L[ℝ] W := QL_A.comp (ContinuousLinearMap.id ℝ Y - M_χY) + P_end.comp M_χY
  let QR : Y →L[ℝ] W :=
    (ContinuousLinearMap.id ℝ W - M_χW).comp (QR_A.comp (ContinuousLinearMap.id ℝ Y - M_χinY)) +
    M_ψW.comp P_end
  refine FredholmTools.fredholmCondition_of_parametrix (A + B) QL QR ?_ ?_
  · -- Left parametrix error
    have hL_eq : (fun w : W => QL ((A + B) w) - w) =
        (fun w : W => QL_A (A ((ContinuousLinearMap.id ℝ W - M_χW) w)) -
          (ContinuousLinearMap.id ℝ W - M_χW) w) +
        (fun w : W => (QL_A - P_end) (K_χ w)) +
        (fun w : W => QL_A (K_B w)) := by
      funext w
      have hc := congrArg (fun T : W →L[ℝ] Y => T w) hcomm_χ
      have hmb := congrArg (fun T : W →L[ℝ] Y => T w) hMB_χ
      have hkb := congrArg (fun T : W →L[ℝ] Y => T w) hKB_left
      have hle := congrArg (fun T : W →L[ℝ] W => T w) hLeft_end
      simp only [ContinuousLinearMap.sub_apply, ContinuousLinearMap.comp_apply,
        ContinuousLinearMap.add_apply, ContinuousLinearMap.id_apply] at hc hmb hkb hle
      have hMY_AB : M_χY (A w + B w) = A (M_χW w) + B (M_χW w) - K_χ w := by
        rw [map_add, hmb]
        have : M_χY (A w) = A (M_χW w) - K_χ w := by rw [← hc]; abel
        rw [this]; abel
      have h1MY_A : (ContinuousLinearMap.id ℝ Y - M_χY) (A w) =
          A ((ContinuousLinearMap.id ℝ W - M_χW) w) + K_χ w := by
        simp only [ContinuousLinearMap.sub_apply, ContinuousLinearMap.id_apply, map_sub]
        rw [← hc]; abel
      have h1MY_B : (ContinuousLinearMap.id ℝ Y - M_χY) (B w) = K_B w := hkb
      change QL_A ((ContinuousLinearMap.id ℝ Y - M_χY) (A w + B w)) + P_end (M_χY (A w + B w)) - w = _
      rw [map_add (ContinuousLinearMap.id ℝ Y - M_χY), h1MY_A, h1MY_B, hMY_AB,
        map_add QL_A, map_add QL_A, map_sub P_end, hle]
      simp only [Pi.add_apply, ContinuousLinearMap.sub_apply, ContinuousLinearMap.id_apply]
      abel
    rw [hL_eq]
    have h1 : IsCompactOperator (fun w : W => QL_A (A ((ContinuousLinearMap.id ℝ W - M_χW) w)) -
        (ContinuousLinearMap.id ℝ W - M_χW) w) :=
      hLA.comp_clm (ContinuousLinearMap.id ℝ W - M_χW)
    have h2 : IsCompactOperator (fun w : W => (QL_A - P_end) (K_χ w)) :=
      hK_χ_comp.clm_comp (QL_A - P_end)
    have h3 : IsCompactOperator (fun w : W => QL_A (K_B w)) :=
      hK_B_comp.clm_comp QL_A
    exact (h1.add h2).add h3
  · -- Right parametrix error
    have hR_eq : (fun y : Y => (A + B) (QR y) - y) =
        (fun y : Y => (ContinuousLinearMap.id ℝ Y - M_χY)
          (A (QR_A ((ContinuousLinearMap.id ℝ Y - M_χinY) y)) -
            (ContinuousLinearMap.id ℝ Y - M_χinY) y)) +
        (fun y : Y => -(K_χ (QR_A ((ContinuousLinearMap.id ℝ Y - M_χinY) y)))) +
        (fun y : Y => K_B (QR_A ((ContinuousLinearMap.id ℝ Y - M_χinY) y))) +
        (fun y : Y => K_ψ (P_end y)) := by
      funext y
      set u : W := QR_A ((ContinuousLinearMap.id ℝ Y - M_χinY) y)
      set v : W := P_end y
      have hcχ := congrArg (fun T : W →L[ℝ] Y => T u) hcomm_χ
      have hcψ := congrArg (fun T : W →L[ℝ] Y => T v) hcomm_ψ
      have hmbψ := congrArg (fun T : W →L[ℝ] Y => T v) hMB_ψ
      have hkbr := congrArg (fun T : W →L[ℝ] Y => T u) hKB_right
      have hre := congrArg (fun T : Y →L[ℝ] Y => T y) hRight_end
      have habs := congrArg (fun T : Y →L[ℝ] Y => T y) hχ_abs
      simp only [ContinuousLinearMap.sub_apply, ContinuousLinearMap.comp_apply,
        ContinuousLinearMap.add_apply, ContinuousLinearMap.id_apply] at hcχ hcψ hmbψ hkbr hre habs
      have hA_part : A ((ContinuousLinearMap.id ℝ W - M_χW) u) =
          (ContinuousLinearMap.id ℝ Y - M_χY) (A u) - K_χ u := by
        simp only [ContinuousLinearMap.sub_apply, ContinuousLinearMap.id_apply, map_sub]
        rw [← hcχ]; abel
      have hAB_ψ : (A + B) (M_ψW v) = M_χinY y + K_ψ v := by
        simp only [ContinuousLinearMap.add_apply]
        have hAψ : A (M_ψW v) = M_ψY (A v) + K_ψ v := by rw [← hcψ]; abel
        rw [hAψ, ← hmbψ]
        have hsum : M_ψY (A v) + M_ψY (B v) = M_χinY y := by
          rw [← map_add]; exact hre
        rw [add_right_comm, hsum]
      change (A + B) ((ContinuousLinearMap.id ℝ W - M_χW) u + M_ψW v) - y = _
      rw [map_add (A + B), hAB_ψ]
      have hAB_u : (A + B) ((ContinuousLinearMap.id ℝ W - M_χW) u) =
          (ContinuousLinearMap.id ℝ Y - M_χY) (A u) - K_χ u + K_B u := by
        simp only [ContinuousLinearMap.add_apply, hA_part]
        have : B ((ContinuousLinearMap.id ℝ W - M_χW) u) = K_B u := by
          simpa only [ContinuousLinearMap.sub_apply, ContinuousLinearMap.id_apply] using hkbr
        rw [this]
      rw [hAB_u]
      have hsplit : (ContinuousLinearMap.id ℝ Y - M_χY) (A u) =
          (ContinuousLinearMap.id ℝ Y - M_χY) (A u - (ContinuousLinearMap.id ℝ Y - M_χinY) y) +
          (ContinuousLinearMap.id ℝ Y - M_χinY) y := by
        rw [map_sub]
        have : (ContinuousLinearMap.id ℝ Y - M_χY) ((ContinuousLinearMap.id ℝ Y - M_χinY) y) =
            (ContinuousLinearMap.id ℝ Y - M_χinY) y := by
          simpa only [ContinuousLinearMap.sub_apply, ContinuousLinearMap.id_apply] using habs
        rw [this]; abel
      rw [hsplit]
      dsimp only [u, v]
      simp only [Pi.add_apply, ContinuousLinearMap.sub_apply, ContinuousLinearMap.id_apply]
      abel
    rw [hR_eq]
    have h1 : IsCompactOperator (fun y : Y => (ContinuousLinearMap.id ℝ Y - M_χY)
        (A (QR_A ((ContinuousLinearMap.id ℝ Y - M_χinY) y)) -
          (ContinuousLinearMap.id ℝ Y - M_χinY) y)) :=
      (hRA.comp_clm (ContinuousLinearMap.id ℝ Y - M_χinY)).clm_comp
        (ContinuousLinearMap.id ℝ Y - M_χY)
    have h2 : IsCompactOperator (fun y : Y => -(K_χ (QR_A ((ContinuousLinearMap.id ℝ Y - M_χinY) y)))) :=
      (hK_χ_comp.comp_clm (QR_A.comp (ContinuousLinearMap.id ℝ Y - M_χinY))).neg
    have h3 : IsCompactOperator (fun y : Y => K_B (QR_A ((ContinuousLinearMap.id ℝ Y - M_χinY) y))) :=
      hK_B_comp.comp_clm (QR_A.comp (ContinuousLinearMap.id ℝ Y - M_χinY))
    have h4 : IsCompactOperator (fun y : Y => K_ψ (P_end y)) :=
      hK_ψ_comp.comp_clm P_end
    exact ((h1.add h2).add h3).add h4

/-! ### 3. General case via complex-linear transport perturbation -/

theorem fredholmCondition_add_halfComm
    (x : FloerOperatorDatum) (b₀ : Bool)
    {W Y : Type}
    [NormedAddCommGroup W] [NormedSpace ℝ W] [CompleteSpace W]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y] [CompleteSpace Y]
    (ms : FloerSourceModel x W) (mt : FloerTargetModel x Y)
    (A : W →L[ℝ] Y) (hA : RealizesFloerDerivativeOn ms mt A)
    (B : W →L[ℝ] Y)
    (hB : ∀ w ξ, ms.rel w ξ → mt.rel (B w) (halfCommForm x b₀ ξ)) :
    fredholmCondition (A + B) := by
  by_cases hnt : Nontrivial x.raw.target.E
  · haveI : Nontrivial x.raw.target.E := hnt
    obtain ⟨τ⟩ := FloerOperatorFredholm.Approximation.Perturbation.Transport.proved x.raw
    obtain ⟨U, hU, hsm, hconst, hdom⟩ :=
      FloerOperatorFredholm.Approximation.SmoothMap.proved x hnt τ.dom τ.isOpen_dom τ.diag_mem
    let x₀ : FloerOperatorDatum := ⟨{ x.raw with map := U }, hU⟩
    obtain ⟨c⟩ :=
      ImplicitAtlas.Impl.Full.XP.TerminalAnalysis.RecoveredFredholm.FloerConnectionSection.Norm.floerNormChoice_nonempty
        x₀.raw
    obtain ⟨W₀, instW₀g, instW₀s, instW₀c, ms₀, -⟩ := FloerModels.proved.1 x₀ c
    obtain ⟨Y₀, instY₀g, instY₀s, instY₀c, mt₀, -⟩ := FloerModels.proved.2.1 x₀ c
    letI := instW₀g
    letI := instW₀s
    letI := instW₀c
    letI := instY₀g
    letI := instY₀s
    letI := instY₀c
    obtain ⟨A₀, hA₀⟩ := FloerOperatorBound.proved x₀ W₀ Y₀ ms₀ mt₀
    obtain ⟨B₀, hB₀⟩ := exists_halfCommOp ms₀ mt₀ b₀
    have hFred₀ : fredholmCondition (A₀ + B₀) :=
      fredholmCondition_add_halfComm_smooth (x := x₀) hsm hconst b₀ ms₀ mt₀ A₀ hA₀ B₀ hB₀
    obtain ⟨e, f, he, hf⟩ :=
      FloerOperatorFredholm.Approximation.Perturbation.Models.proved x hnt τ U hU hsm hconst hdom
        W Y ms mt W₀ Y₀ ms₀ mt₀
    have hK :=
      FloerOperatorFredholm.Approximation.Perturbation.Compact.proved x hnt τ U hU hsm hconst hdom
        W Y ms mt A hA W₀ Y₀ ms₀ mt₀ A₀ hA₀ e f he hf
    -- Complex-linear transport commutes pointwise with `halfCommForm`, so `f ∘ B ∘ e⁻¹ = B₀`
    have hB_conj : (f : Y →L[ℝ] Y₀).comp (B.comp (e.symm : W₀ →L[ℝ] W)) = B₀ := by
      ext w₀
      set w : W := e.symm w₀
      obtain ⟨ξ, hξ⟩ := ms.isRealization.exists_rep w
      have hw₀ : ms₀.rel w₀ (τ.along U ξ) := by
        have h := he w ξ hξ
        rwa [e.apply_symm_apply] at h
      have h1 : mt₀.rel (f (B w)) (τ.forms U (halfCommForm x b₀ ξ)) := hf (B w) _ (hB w ξ hξ)
      have h2 : mt₀.rel (B₀ w₀) (halfCommForm x₀ b₀ (τ.along U ξ)) := hB₀ w₀ _ hw₀
      have hforms : τ.forms U (halfCommForm x b₀ ξ) = halfCommForm x₀ b₀ (τ.along U ξ) := by
        funext y; ext v
        change τ.map (y 1) (x.raw.liftMap y) (U.outward true y)
            ((halfCommScalar x b₀ (y 1) • antiForm x (jField x.raw ξ) y) v) =
          (halfCommScalar x₀ b₀ (y 1) • antiForm x₀ (jField x₀.raw (τ.along U ξ)) y) v
        simp only [ContinuousLinearMap.smul_apply, antiForm_apply, jField,
          FloerPullbackTransport.along, _root_.map_smul, map_add]
        have hc1 := τ.complex (y 1) (x.raw.liftMap y) (U.outward true y) (hdom y) (ξ y)
        have hc2 := τ.complex (y 1) (x.raw.liftMap y) (U.outward true y) (hdom y)
          ((x.raw.path.J (y 1)).endo (x.raw.liftMap y) (ξ y))
        dsimp only [x₀, halfCommScalar, FloerCylinderInput.liftMap] at *
        rw [← hc2, ← hc1]
      rw [hforms] at h1
      exact mt₀.isRealization.unique _ _ _ h1 h2
    let K : W₀ →L[ℝ] Y₀ := (f : Y →L[ℝ] Y₀).comp (A.comp (e.symm : W₀ →L[ℝ] W)) - A₀
    have hFred_conj : fredholmCondition ((A₀ + B₀) + K) :=
      FredholmTools.fredholmCondition_add_compact (A₀ + B₀) K hFred₀ hK
    have hEq : (f : Y →L[ℝ] Y₀).comp ((A + B).comp (e.symm : W₀ →L[ℝ] W)) = (A₀ + B₀) + K := by
      ext w₀
      have hb := congrArg (fun T : W₀ →L[ℝ] Y₀ => T w₀) hB_conj
      simp only [K, ContinuousLinearMap.comp_apply, ContinuousLinearMap.add_apply,
        ContinuousLinearMap.sub_apply, map_add] at hb ⊢
      rw [hb]; abel
    rw [← hEq] at hFred_conj
    have hBack := FredholmTools.fredholmCondition_comp_continuousLinearEquiv
      ((f : Y →L[ℝ] Y₀).comp ((A + B).comp (e.symm : W₀ →L[ℝ] W))) hFred_conj e f.symm
    have hId : (f.symm : Y₀ →L[ℝ] Y).comp
        (((f : Y →L[ℝ] Y₀).comp ((A + B).comp (e.symm : W₀ →L[ℝ] W))).comp
          (e : W →L[ℝ] W₀)) = A + B := by
      ext w; simp
    rwa [hId] at hBack
  · haveI : Subsingleton x.raw.target.E := not_nontrivial_iff_subsingleton.mp hnt
    exact FloerOperatorFredholm.fredholmCondition_of_subsingleton
      (FloerOperatorFredholm.subsingleton_of_realization ms.isRealization).elim
      (FloerOperatorFredholm.subsingleton_of_realization mt.isRealization).elim (A + B)

/-! ### 4. Complete construction of `MixedWeightPiece` -/

private theorem mixed_tgt_ae_eq_of_real {x : FloerOperatorDatum}
    (b₀ : Bool) {Y₀ Y_c : Type} [NormedAddCommGroup Y₀] [NormedSpace ℝ Y₀]
    [NormedAddCommGroup Y_c] [NormedSpace ℝ Y_c]
    {tgtRel : Y₀ → FloerForms x.raw → Prop}
    (mt_c : FloerTargetModel x Y_c)
    (eTgt : Y₀ ≃L[ℝ] Y_c)
    (heTgt : ∀ y₀ η, tgtRel y₀ η → mt_c.rel (eTgt y₀) (mulFormsHalf b₀ (-x.raw.δ) η))
    {v : Y₀} {f g : FloerForms x.raw} (hf : tgtRel v f) (hg : tgtRel v g) :
    AEEqOnPlane f g := by
  have hf' := heTgt v f hf
  have hg' := heTgt v g hg
  have hsub := FloerOperatorBound.target_sub mt_c hf' hg'
  have h0 : mt_c.choice.targetNorm (mulFormsHalf b₀ (-x.raw.δ) f - mulFormsHalf b₀ (-x.raw.δ) g) = 0 := by
    rw [← mt_c.isRealization.norm_rep _ _ hsub, sub_self, norm_zero]
  have hcomp : ∀ dir : Fin 2, ∀ᵐ z : PlaneCoord,
      (mulFormsHalf b₀ (-x.raw.δ) f - mulFormsHalf b₀ (-x.raw.δ) g) z (planeDir dir) = 0 := fun dir => by
    have hm := mt_c.isRealization.rep_mem _ _ hsub
    have hle : mt_c.choice.alongNorm (x.raw.k - 1) x.raw.δ
        (fun z => (mulFormsHalf b₀ (-x.raw.δ) f - mulFormsHalf b₀ (-x.raw.δ) g) z (planeDir dir)) = 0 :=
      le_antisymm ((Finset.single_le_sum (f := fun d' : Fin 2 =>
        mt_c.choice.alongNorm (x.raw.k - 1) x.raw.δ
          (fun z => (mulFormsHalf b₀ (-x.raw.δ) f - mulFormsHalf b₀ (-x.raw.δ) g) z (planeDir d')))
        (fun _ _ => FloerModels.alongNorm_nonneg _) (Finset.mem_univ dir)).trans h0.le)
        (FloerModels.alongNorm_nonneg _)
    exact FloerOperatorBound.ae_zero_of_alongNorm mt_c.choice (x.raw.k - 1)
      (hm.1.mono fun z hz => congrArg (fun M => M (planeDir dir)) hz)
      (hm.2.2 dir).1 (hm.2.2 dir).2 hle
  filter_upwards [hcomp 0, hcomp 1] with z h0z h1z
  have hpos : Real.exp ((-x.raw.δ) * halfSmooth b₀ (z 1)) ≠ 0 := (Real.exp_pos _).ne'
  ext w
  have hw : w = w 0 • planeDir 0 + w 1 • planeDir 1 := by ext i; fin_cases i <;> simp [planeDir]
  have hfg : (mulFormsHalf b₀ (-x.raw.δ) f - mulFormsHalf b₀ (-x.raw.δ) g) z w = 0 := by
    conv_lhs => rw [hw]
    rw [map_add, _root_.map_smul, _root_.map_smul, h0z, h1z, smul_zero, smul_zero, add_zero]
  have hsmul : Real.exp ((-x.raw.δ) * halfSmooth b₀ (z 1)) • (f z w - g z w) = 0 := by
    simpa only [Pi.sub_apply, ContinuousLinearMap.sub_apply, mulFormsHalf,
      ContinuousLinearMap.smul_apply, smul_sub] using hfg
  exact sub_eq_zero.mp ((smul_eq_zero.mp hsmul).resolve_left hpos)

private theorem exists_bounded_right_inv_of_surj_fin_ker
    {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]
    (T : E →L[ℝ] F) (hsurj : Function.Surjective T)
    (hfin : FiniteDimensional ℝ (LinearMap.ker T.toLinearMap)) :
    ∃ R : F →L[ℝ] E, ∀ y : F, T (R y) = y := by
  haveI : FiniteDimensional ℝ (LinearMap.ker T.toLinearMap) := hfin
  let K : Submodule ℝ E := LinearMap.ker T.toLinearMap
  let bK := Module.finBasis ℝ K
  have hφ : ∀ i : Fin (Module.finrank ℝ K),
      ∃ φ : E →L[ℝ] ℝ, ∀ v : K, φ v = bK.coord i v := fun i => by
    obtain ⟨φ, hφ_eq, _⟩ := exists_extension_norm_eq K (bK.coord i).toContinuousLinearMap
    exact ⟨φ, hφ_eq⟩
  choose φ hφ_eq using hφ
  let P_ker : E →L[ℝ] E := ∑ i, (φ i).smulRight (bK i : E)
  have hP_id : ∀ v : K, P_ker v = v := fun v => by
    simp only [P_ker, ContinuousLinearMap.sum_apply, ContinuousLinearMap.smulRight_apply, hφ_eq]
    have := bK.sum_repr v
    simpa [Basis.coord_apply] using congrArg (Subtype.val : K → E) this
  have hP_mem : ∀ z : E, P_ker z ∈ K := fun z => by
    simp only [P_ker, ContinuousLinearMap.sum_apply, ContinuousLinearMap.smulRight_apply]
    exact Submodule.sum_mem K fun i _ => Submodule.smul_mem K _ (bK i).2
  let M_ker : Submodule ℝ E := LinearMap.ker P_ker.toLinearMap
  have hM_closed : IsClosed (M_ker : Set E) := isClosed_eq P_ker.continuous continuous_const
  haveI : CompleteSpace M_ker := hM_closed.completeSpace_coe
  let TM : M_ker →L[ℝ] F := T.comp M_ker.subtypeL
  have hTM_bij : Function.Bijective TM := by
    constructor
    · intro x₁ x₂ hx
      apply Subtype.ext
      have hsub : (x₁ : E) - x₂ ∈ K := by
        show T (x₁.1 - x₂.1) = 0
        rw [map_sub]; exact sub_eq_zero.mpr hx
      have hP0 : P_ker (x₁.1 - x₂.1) = 0 := by
        rw [map_sub, show P_ker x₁.1 = 0 from x₁.2, show P_ker x₂.1 = 0 from x₂.2, sub_self]
      have hPx := hP_id ⟨x₁.1 - x₂.1, hsub⟩
      exact sub_eq_zero.mp (hPx.symm.trans hP0)
    · intro y
      obtain ⟨z, hz⟩ := hsurj y
      have hm : z - P_ker z ∈ M_ker := by
        show P_ker (z - P_ker z) = 0
        rw [map_sub, hP_id ⟨P_ker z, hP_mem z⟩, sub_self]
      refine ⟨⟨z - P_ker z, hm⟩, ?_⟩
      change T (z - P_ker z) = y
      rw [map_sub, show T (P_ker z) = 0 from hP_mem z, sub_zero, hz]
  let eTM : M_ker ≃L[ℝ] F := ContinuousLinearEquiv.ofBijective TM
    (LinearMap.ker_eq_bot.mpr hTM_bij.1) (LinearMap.range_eq_top.mpr hTM_bij.2)
  exact ⟨M_ker.subtypeL.comp eTM.symm.toContinuousLinearMap, fun y => eTM.apply_symm_apply y⟩

/-- Existence of the mixed-weight Banach realization, operator, and bounded right inverse together
with the `FloerWeakEquation` characterization of `P.D` on all of `P.W₀`. -/
theorem exists_mixedWeightPiece_weak {T : FloerTarget} {p q : FloerEnd T} {k : ℕ} {δ : ℝ}
    (m : FloerModelledDatum T p q k δ) (b₀ : Bool)
    (A : FloerTube (floerOrbitAt p q b₀))
    (C : FloerCompactStabilization m) :
    ∃ P : MixedWeightPiece m b₀ A C,
      ∀ (Conn : FloerConnectionData m.stage.includeData.1.raw)
        (w₀ : P.W₀) (ξ : FloerAlong m.stage.includeData.1.raw)
        (η : FloerForms m.stage.includeData.1.raw),
        P.srcRel w₀ ξ → P.tgtRel (P.D w₀) η →
        FloerWeakEquation Conn .trajectory ξ η := by
  let x := m.stage.includeData.1
  obtain ⟨c, hc2, hctube⟩ := mkTubeNormChoice m b₀ A
  obtain ⟨W₀, _, _, _, srcRel, srcReal, srcAE⟩ := exists_mixedSourceModel x c b₀ hc2
  obtain ⟨Y₀, _, _, _, tgtRel, tgtReal, tgtAE⟩ := exists_mixedTargetModel x c b₀ hc2
  obtain ⟨W_c, _, _, _, ms_c, hms_c⟩ := FloerModels.proved.1 x c
  obtain ⟨Y_c, _, _, _, mt_c, hmt_c⟩ := FloerModels.proved.2.1 x c
  obtain ⟨eSrc, heSrc, _⟩ := exists_mixedSourceEquiv hc2 b₀ srcReal ms_c hms_c
  obtain ⟨eTgt, heTgt, heTgt_inv⟩ := exists_mixedTargetEquiv hc2 b₀ tgtReal mt_c hmt_c
  obtain ⟨D_c, hD_c⟩ := FloerOperatorBound.proved x W_c Y_c ms_c mt_c
  obtain ⟨B_half, hB_half⟩ := exists_halfCommOp ms_c mt_c b₀
  let D : W₀ →L[ℝ] Y₀ := eTgt.symm.toContinuousLinearMap.comp
    ((D_c + B_half).comp eSrc.toContinuousLinearMap)
  have hD_compat := mixedOp_compat b₀ tgtAE ms_c mt_c D_c hD_c B_half hB_half
    eSrc heSrc eTgt heTgt_inv m.src m.tgt m.op m.models
  have hD_fred : fredholmCondition D :=
    FredholmTools.fredholmCondition_comp_continuousLinearEquiv (D_c + B_half)
      (fredholmCondition_add_halfComm x b₀ ms_c mt_c D_c hD_c B_half hB_half) eSrc eTgt.symm
  -- Build `(L, R)` for this exact `(W₀, Y₀, D)` so `P.D = D` definitionally
  obtain ⟨eW, heW, _⟩ := FloerModels.proved.2.2.1 x m.W W_c m.src ms_c
  obtain ⟨eY, heY, _⟩ := FloerModels.proved.2.2.2 x m.Y Y_c m.tgt mt_c
  obtain ⟨ιW_c, hιW_c⟩ := exists_mixedSourceInclusion_of_choice b₀ ms_c hms_c srcReal
  obtain ⟨ιY_c, hιY_c⟩ := exists_mixedTargetInclusion_of_choice b₀ mt_c hmt_c tgtReal
  let ιW : m.W →L[ℝ] W₀ := ιW_c.comp eW.toContinuousLinearMap
  let ιY : m.Y →L[ℝ] Y₀ := ιY_c.comp eY.toContinuousLinearMap
  have hιW : ∀ w ξ, m.src.rel w ξ → srcRel (ιW w) ξ := fun w ξ hw =>
    hιW_c (eW w) ξ (heW w ξ hw)
  have hιY : ∀ y η, m.tgt.rel y η → tgtRel (ιY y) η := fun y η hy =>
    hιY_c (eY y) η (heY y η hy)
  have hD_ι : ∀ w : m.W, D (ιW w) = ιY (m.op w) := fun w => by
    obtain ⟨ξ, hξ⟩ := m.src.isRealization.exists_rep w
    obtain ⟨η, hη⟩ := m.tgt.isRealization.exists_rep (m.op w)
    exact tgtReal.unique _ _ _ (hD_compat w (ιW w) ξ η hξ (hιW w ξ hξ) hη) (hιY (m.op w) η hη)
  have hdense_c : Dense (Set.range ιY_c) :=
    dense_range_mixedTargetInclusion b₀ mt_c hmt_c tgtReal ιY_c hιY_c
  have hdense : Dense (Set.range ιY) := by
    have hreq : Set.range ιY = Set.range ιY_c := by
      ext z; constructor
      · rintro ⟨y, rfl⟩; exact ⟨eY y, rfl⟩
      · rintro ⟨y, rfl⟩; exact ⟨eY.symm y, by simp [ιY]⟩
    rwa [hreq]
  let L : FamilyDet.Aux C.n →ₗ[ℝ] Y₀ := ιY.toLinearMap.comp C.L
  have hL_compat : ∀ (a : FamilyDet.Aux C.n) (η : FloerForms x.raw), m.tgt.rel (C.L a) η → tgtRel (L a) η :=
    fun a η hη => hιY (C.L a) η hη
  let T_aug : FamilyDet.Aux C.n × W₀ →L[ℝ] Y₀ := FamilyDet.augmented D L
  let L_clm : FamilyDet.Aux C.n →L[ℝ] Y₀ := T_aug.comp (ContinuousLinearMap.inl ℝ (FamilyDet.Aux C.n) W₀)
  have hT_eq : T_aug = ((ContinuousLinearEquiv.refl ℝ Y₀ : Y₀ →L[ℝ] Y₀)).comp
      ((D.coprod L_clm).comp
        (ContinuousLinearEquiv.prodComm ℝ (FamilyDet.Aux C.n) W₀ : FamilyDet.Aux C.n × W₀ →L[ℝ] W₀ × FamilyDet.Aux C.n)) := by
    apply ContinuousLinearMap.ext; rintro ⟨a, w⟩
    simp only [T_aug, L_clm, ContinuousLinearMap.comp_apply, ContinuousLinearMap.coprod_apply,
      ContinuousLinearEquiv.coe_coe, ContinuousLinearEquiv.refl_apply,
      ContinuousLinearEquiv.prodComm_apply, Prod.swap_prod_mk, ContinuousLinearMap.inl_apply]
    change L a + D w = D w + (L a + D 0)
    rw [map_zero, add_zero, add_comm]
  have hT_fred : fredholmCondition T_aug := by
    rw [hT_eq]
    exact FredholmTools.fredholmCondition_comp_continuousLinearEquiv
      (D.coprod L_clm)
      (CompactFredholm.Stability.extension_stable W₀ Y₀ (FamilyDet.Aux C.n) D L_clm hD_fred).1
      (ContinuousLinearEquiv.prodComm ℝ (FamilyDet.Aux C.n) W₀)
      (ContinuousLinearEquiv.refl ℝ Y₀)
  have hT_range_sub : Set.range ιY ⊆ Set.range T_aug := by
    rintro _ ⟨y, rfl⟩
    obtain ⟨⟨a, w⟩, hwa⟩ := C.surj y
    refine ⟨(a, ιW w), ?_⟩
    change L a + D (ιW w) = ιY y
    rw [hD_ι w]
    change ιY (C.L a) + ιY (m.op w) = ιY y
    rw [← map_add]
    exact congrArg ιY hwa
  have hT_surj : Function.Surjective T_aug := by
    rw [← Set.range_eq_univ]
    have hcl : closure (Set.range ιY) ⊆ Set.range T_aug :=
      closure_minimal hT_range_sub hT_fred.1
    rw [hdense.closure_eq] at hcl
    exact Set.univ_subset_iff.mp hcl
  obtain ⟨R, hR⟩ := exists_bounded_right_inv_of_surj_fin_ker T_aug hT_surj hT_fred.2.1
  refine ⟨{
    W₀ := W₀, Y₀ := Y₀
    instW₀ := inferInstance, instSW₀ := inferInstance
    instY₀ := inferInstance, instSY₀ := inferInstance
    completeW₀ := inferInstance, completeY₀ := inferInstance
    choice := c, tube_eq := hctube
    srcRel := srcRel, srcReal := srcReal, srcAE := srcAE
    tgtRel := tgtRel, tgtReal := tgtReal, tgtAE := tgtAE
    D := D, D_compat := hD_compat
    L := L, L_compat := hL_compat
    R := R
    right_inv := fun y => by
      have h : L (R y).1 + D (R y).2 = y := hR y
      rwa [add_comm] at h
  }, ?_⟩
  intro Conn w₀ ξ η hw₀ hη
  have hw_c : ms_c.rel (eSrc w₀) (mulAlongHalf b₀ (-x.raw.δ) ξ) := heSrc w₀ ξ hw₀
  obtain ⟨η_c, hη_c⟩ := mt_c.isRealization.exists_rep (D_c (eSrc w₀))
  have hweq_c : FloerWeakEquation Conn .trajectory (mulAlongHalf b₀ (-x.raw.δ) ξ) η_c :=
    (hD_c.2 Conn _ _ hw_c η_c (mt_c.isRealization.rep_mem _ _ hη_c)).1 hη_c
  let ψ : ℝ → ℝ := fun s => Real.exp (x.raw.δ * halfSmooth b₀ s)
  have hψ : ContDiff ℝ ∞ ψ := Real.contDiff_exp.comp (contDiff_const.mul (contDiff_halfSmooth b₀))
  have hweq_sh := HoferGluing.Associativity.TripleLinear.floerWeakEquation_shiftCutoff
    (x_a := x) (x_b := x) rfl Conn Conn 0 hψ isOpen_univ (subset_univ _)
    (fun s _ => ⟨by simp, by simp, fun t => by simp⟩)
    (ms_c.isRealization.rep_mem _ _ hw_c).2.1 le_rfl hweq_c
  have hξ_eq : (fun y : PlaneCoord => ψ (y 1) • mulAlongHalf b₀ (-x.raw.δ) ξ (y - !₂[0, 0])) = ξ := by
    funext y
    have h0 : y - !₂[0, 0] = y := by ext i; fin_cases i <;> simp
    rw [h0]
    change halfExpWeight b₀ x.raw.δ y • (halfExpWeight b₀ (-x.raw.δ) y • ξ y) = ξ y
    rw [smul_smul, halfExpWeight_mul_neg, one_smul]
  let η_D : FloerForms x.raw :=
    mulFormsHalf b₀ x.raw.δ (η_c + halfCommForm x b₀ (mulAlongHalf b₀ (-x.raw.δ) ξ))
  have hη_eq : (fun y : PlaneCoord =>
      ψ (y 1) • η_c (y - !₂[0, 0]) +
        HoferGluing.Associativity.TripleLinear.commForm x.raw ψ
          (fun z => mulAlongHalf b₀ (-x.raw.δ) ξ (z - !₂[0, 0])) y) = η_D := by
    funext y
    have h0 : y - !₂[0, 0] = y := by ext i; fin_cases i <;> simp
    have h0fun : (fun z : PlaneCoord => mulAlongHalf b₀ (-x.raw.δ) ξ (z - !₂[0, 0])) =
        mulAlongHalf b₀ (-x.raw.δ) ξ := by
      funext z; have : z - !₂[0, 0] = z := by ext i; fin_cases i <;> simp
      rw [this]
    rw [h0, h0fun]
    have hderiv_ψ : deriv ψ (y 1) = x.raw.δ * deriv (halfSmooth b₀) (y 1) * ψ (y 1) := by
      have hd1 : HasDerivAt (halfSmooth b₀) (deriv (halfSmooth b₀) (y 1)) (y 1) :=
        ((contDiff_halfSmooth b₀).differentiable (by simp) (y 1)).hasDerivAt
      have hd2 : HasDerivAt (fun s => x.raw.δ * halfSmooth b₀ s)
          (x.raw.δ * deriv (halfSmooth b₀) (y 1)) (y 1) := hd1.const_mul x.raw.δ
      have hd3 : HasDerivAt ψ (Real.exp (x.raw.δ * halfSmooth b₀ (y 1)) *
          (x.raw.δ * deriv (halfSmooth b₀) (y 1))) (y 1) := hd2.exp
      rw [hd3.deriv]; ring
    ext v
    have hv : v = v 0 • planeDir 0 + v 1 • planeDir 1 := by ext i; fin_cases i <;> simp [planeDir]
    conv_lhs => rw [hv]
    conv_rhs => rw [hv]
    simp only [map_add, _root_.map_smul, ContinuousLinearMap.add_apply, ContinuousLinearMap.smul_apply,
      η_D, mulFormsHalf, Pi.add_apply, halfExpWeight, ψ]
    have hcomm0 : HoferGluing.Associativity.TripleLinear.commForm x.raw ψ
        (mulAlongHalf b₀ (-x.raw.δ) ξ) y (planeDir 0) =
        ψ (y 1) • halfCommForm x b₀ (mulAlongHalf b₀ (-x.raw.δ) ξ) y (planeDir 0) := by
      rw [HoferGluing.Associativity.TripleLinear.commForm_apply_dir0, hderiv_ψ]
      simp only [halfCommForm, halfCommScalar, ContinuousLinearMap.smul_apply, antiForm_zero,
        jField, smul_smul, neg_smul, smul_neg]
      rw [← neg_smul]; congr 1; ring
    have hcomm1 : HoferGluing.Associativity.TripleLinear.commForm x.raw ψ
        (mulAlongHalf b₀ (-x.raw.δ) ξ) y (planeDir 1) =
        ψ (y 1) • halfCommForm x b₀ (mulAlongHalf b₀ (-x.raw.δ) ξ) y (planeDir 1) := by
      rw [HoferGluing.Associativity.TripleLinear.commForm_apply_dir1, hderiv_ψ]
      simp only [halfCommForm, halfCommScalar, ContinuousLinearMap.smul_apply, antiForm_one,
        jField, (x.raw.path.J (y 1)).sq, smul_neg, neg_smul, neg_neg, smul_smul]
      rw [← neg_smul]; congr 1; ring
    rw [hcomm0, hcomm1]
    simp only [ψ]
    module
  dsimp only at hweq_sh
  rw [hξ_eq, hη_eq] at hweq_sh
  have hsum_rel : mt_c.rel ((D_c + B_half) (eSrc w₀))
      (η_c + halfCommForm x b₀ (mulAlongHalf b₀ (-x.raw.δ) ξ)) :=
    mt_c.isRealization.rel_add _ _ _ _ hη_c (hB_half _ _ hw_c)
  have hD_rel : tgtRel (D w₀) η_D := heTgt_inv _ _ hsum_rel
  have hae : AEEqOnPlane η_D η := mixed_tgt_ae_eq_of_real b₀ mt_c eTgt heTgt hD_rel hη
  intro P
  refine ⟨(hweq_sh P).1, fun U V hUV => ?_⟩
  filter_upwards [(hweq_sh P).2 U V hUV, ae_restrict_of_ae hae] with y hy heq
  intro v; rw [← heq]; exact hy v

/-- Existence of the mixed-weight Banach realization, operator, and bounded right inverse for any
`FloerModelledDatum` with compact stabilization. -/
theorem exists_mixedWeightPiece {T : FloerTarget} {p q : FloerEnd T} {k : ℕ} {δ : ℝ}
    (m : FloerModelledDatum T p q k δ) (b₀ : Bool)
    (A : FloerTube (floerOrbitAt p q b₀))
    (C : FloerCompactStabilization m) :
    Nonempty (MixedWeightPiece m b₀ A C) :=
  let ⟨P, _⟩ := exists_mixedWeightPiece_weak m b₀ A C
  ⟨P⟩

end ImplicitAtlas.Impl.Full.XP.Completion.FredholmAnalysis.HoferGluing.Linear.SurjRightInvReg
end
