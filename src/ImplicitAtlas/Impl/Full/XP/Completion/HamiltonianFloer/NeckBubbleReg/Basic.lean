import ImplicitAtlas.Impl.Full.XP.Completion.HamiltonianFloer.NeckBubbleReg.Bootstrap

/-!
# Pardon Lemma B.11.4 (`BubbleNeckHigherReg`)

Assembles `bubble_bootstrap` at order `k + 1` with `norm_iteratedFDeriv_le_of_HC` and the
uniform frame pullback `u(p) = u(0, 0) + Φ⁻¹ (v (complexToProd.symm p))` to prove
`ImplicitAtlas.Full.HF.NeckDecaySplit.BubbleNeckHigherReg` with threshold `ε = 1 / 2`
independent of `k` and `B`.
-/

noncomputable section

open Set Metric Complex Filter Topology
open scoped ContDiff
open ImplicitAtlas.Full
open ImplicitAtlas.Impl.Full.GW.GromovLocal.Regularity.Smooth

namespace ImplicitAtlas.Impl.Full.XP.Completion.HamiltonianFloer.NeckBubbleReg

theorem iteratedFDeriv_eq_of_eventuallyEq {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (m : ℕ) :
    ∀ {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F] {f g : E → F} {x : E},
      f =ᶠ[𝓝 x] g → iteratedFDeriv ℝ m f x = iteratedFDeriv ℝ m g x := by
  induction m with
  | zero =>
    intro F _ _ f g x h
    ext v
    simp only [iteratedFDeriv_zero_apply, h.eq_of_nhds]
  | succ m ih =>
    intro F _ _ f g x h
    rw [iteratedFDeriv_succ_eq_comp_right, iteratedFDeriv_succ_eq_comp_right]
    exact congrArg (continuousMultilinearCurryRightEquiv' ℝ m E F).symm (ih (h.fderiv (𝕜 := ℝ)))

theorem norm_iteratedFDeriv_pullback {n m : ℕ} (hm : 1 ≤ m)
    {u : ℝ × ℝ → AN.NeckTarget n} {W : ℂ → Cn n}
    (Φ : AN.NeckTarget n ≃L[ℝ] Cn n)
    (hΦs : ‖(Φ.symm : Cn n →L[ℝ] AN.NeckTarget n)‖ ≤ 2)
    (hW_cd : ContDiff ℝ m W)
    (heq : u =ᶠ[𝓝 (0, 0)] fun p : ℝ × ℝ => u (0, 0) + Φ.symm (W (complexToProd.symm p))) :
    ‖iteratedFDeriv ℝ m u (0, 0)‖ ≤ 2 * 2 ^ m * ‖iteratedFDeriv ℝ m W 0‖ := by
  rw [iteratedFDeriv_eq_of_eventuallyEq m heq]
  have hcomp_cd : ContDiff ℝ m (fun p : ℝ × ℝ => Φ.symm (W (complexToProd.symm p))) :=
    (Φ.symm : Cn n →L[ℝ] AN.NeckTarget n).contDiff.comp
      (hW_cd.comp (complexToProd.symm : ℝ × ℝ →L[ℝ] ℂ).contDiff)
  have hadd : iteratedFDeriv ℝ m
      (fun p : ℝ × ℝ => u (0, 0) + Φ.symm (W (complexToProd.symm p))) (0, 0) =
      iteratedFDeriv ℝ m (fun _ : ℝ × ℝ => u (0, 0)) (0, 0) +
        iteratedFDeriv ℝ m (fun p : ℝ × ℝ => Φ.symm (W (complexToProd.symm p))) (0, 0) :=
    iteratedFDeriv_add_apply contDiff_const hcomp_cd
  have hconst : iteratedFDeriv ℝ m (fun _ : ℝ × ℝ => u (0, 0)) (0, 0) = 0 := by
    cases m with
    | zero => omega
    | succ m' =>
      exact congrFun
        (iteratedFDeriv_const_of_ne (𝕜 := ℝ) (E := ℝ × ℝ) (Nat.succ_ne_zero m') (u (0, 0))) (0, 0)
  rw [hadd, hconst, zero_add]
  have hWc : ContDiff ℝ m (fun p : ℝ × ℝ => W (complexToProd.symm p)) :=
    hW_cd.comp (complexToProd.symm : ℝ × ℝ →L[ℝ] ℂ).contDiff
  have h1 : iteratedFDeriv ℝ m (fun p : ℝ × ℝ => Φ.symm (W (complexToProd.symm p))) (0, 0) =
      (Φ.symm : Cn n →L[ℝ] AN.NeckTarget n).compContinuousMultilinearMap
        (iteratedFDeriv ℝ m (fun p : ℝ × ℝ => W (complexToProd.symm p)) (0, 0)) :=
    (Φ.symm : Cn n →L[ℝ] AN.NeckTarget n).iteratedFDeriv_comp_left hWc.contDiffAt (le_refl _)
  rw [h1]
  refine (ContinuousLinearMap.norm_compContinuousMultilinearMap_le _ _).trans ?_
  have h2 : iteratedFDeriv ℝ m (fun p : ℝ × ℝ => W (complexToProd.symm p)) (0, 0) =
      (iteratedFDeriv ℝ m W (complexToProd.symm (0, 0))).compContinuousLinearMap
        (fun _ => (complexToProd.symm : ℝ × ℝ →L[ℝ] ℂ)) :=
    (complexToProd.symm : ℝ × ℝ →L[ℝ] ℂ).iteratedFDeriv_comp_right hW_cd (0, 0) (le_refl _)
  have hzero : complexToProd.symm (0, 0) = (0 : ℂ) := rfl
  rw [h2, hzero]
  have h3 : ‖(iteratedFDeriv ℝ m W 0).compContinuousLinearMap
      (fun _ => (complexToProd.symm : ℝ × ℝ →L[ℝ] ℂ))‖ ≤
      ‖iteratedFDeriv ℝ m W 0‖ * ∏ _i : Fin m, ‖(complexToProd.symm : ℝ × ℝ →L[ℝ] ℂ)‖ :=
    ContinuousMultilinearMap.norm_compContinuousLinearMap_le _ _
  have hprod : ∏ _i : Fin m, ‖(complexToProd.symm : ℝ × ℝ →L[ℝ] ℂ)‖ ≤ 2 ^ m := by
    calc ∏ _i : Fin m, ‖(complexToProd.symm : ℝ × ℝ →L[ℝ] ℂ)‖
        ≤ ∏ _i : Fin m, (2 : ℝ) :=
          Finset.prod_le_prod (fun _ _ => norm_nonneg _) (fun _ _ => norm_complexToProd_symm_le)
      _ = 2 ^ m := by simp
  have h4 : ‖(iteratedFDeriv ℝ m W 0).compContinuousLinearMap
      (fun _ => (complexToProd.symm : ℝ × ℝ →L[ℝ] ℂ))‖ ≤ 2 ^ m * ‖iteratedFDeriv ℝ m W 0‖ := by
    refine h3.trans ?_
    rw [mul_comm (2 ^ m)]
    exact mul_le_mul_of_nonneg_left hprod (norm_nonneg _)
  have h5 := mul_le_mul hΦs h4 (norm_nonneg _) (by norm_num)
  linarith only [h5]

theorem Basic.proved : ImplicitAtlas.Full.HF.NeckDecaySplit.BubbleNeckHigherReg := by
  intro n
  refine ⟨1 / 2, by norm_num, fun k B hB => ?_⟩
  obtain ⟨R, hR0, _, A, hA0, hboot⟩ := bubble_bootstrap n B hB (k + 1)
  let C : ℝ := 2 * 2 ^ (k + 1) * (2 ^ (k + 1) * A) + 1
  refine ⟨C, by positivity, fun J hJnear hJB u husmooth huhol M hM0 hMle hgrad => ?_⟩
  have hy₀_mem : u (0, 0) ∈ AN.bubbleUnitBall n := (huhol 0 0 (by norm_num) (by norm_num)).1
  have hJ0 := hJnear.2 (u (0, 0)) hy₀_mem
  obtain ⟨Φ, hΦA, hΦ, hΦs⟩ := exists_conjugateFrame n (J (u (0, 0))) hJ0.1 hJ0.2.1
  have hhyp : BubbleMapHyp n (k + 1) B M J u :=
    ⟨hJnear, hJB, husmooth, huhol, hM0, hMle, hgrad⟩
  obtain ⟨W, hW_eq, hW_HC⟩ := hboot J u M hhyp Φ hΦA hΦ hΦs
  have hW_cd : ContDiff ℝ (k + 1) W := hW_HC.contDiff (by norm_num)
  have hW_bound : ‖iteratedFDeriv ℝ (k + 1) W 0‖ ≤ 2 ^ (k + 1) * (A * M) :=
    norm_iteratedFDeriv_le_of_HC (by norm_num) (k + 1) hW_HC 0
  have hu_ev : u =ᶠ[𝓝 (0, 0)] fun p : ℝ × ℝ => u (0, 0) + Φ.symm (W (complexToProd.symm p)) := by
    have hopen : IsOpen ((complexToProd.symm : ℝ × ℝ → ℂ) ⁻¹' ball (0 : ℂ) R) :=
      isOpen_ball.preimage complexToProd.symm.continuous
    have hmem : (0, 0) ∈ (complexToProd.symm : ℝ × ℝ → ℂ) ⁻¹' ball (0 : ℂ) R := by
      show complexToProd.symm (0, 0) ∈ ball (0 : ℂ) R
      exact mem_ball_self hR0
    filter_upwards [hopen.mem_nhds hmem] with p hp
    rw [hW_eq (complexToProd.symm p) hp, complexToProd.apply_symm_apply, Φ.symm_apply_apply]
    abel
  have hpull := norm_iteratedFDeriv_pullback (Nat.succ_pos k) Φ hΦs hW_cd hu_ev
  have h1 : 2 * 2 ^ (k + 1) * ‖iteratedFDeriv ℝ (k + 1) W 0‖ ≤
      2 * 2 ^ (k + 1) * (2 ^ (k + 1) * (A * M)) :=
    mul_le_mul_of_nonneg_left hW_bound (by positivity)
  have h2 : 2 * 2 ^ (k + 1) * (2 ^ (k + 1) * (A * M)) ≤ C * M := by
    have heq : C * M = 2 * 2 ^ (k + 1) * (2 ^ (k + 1) * (A * M)) + M := by
      simp only [C]; ring
    linarith only [heq, hM0]
  exact hpull.trans (h1.trans h2)

end ImplicitAtlas.Impl.Full.XP.Completion.HamiltonianFloer.NeckBubbleReg
end
