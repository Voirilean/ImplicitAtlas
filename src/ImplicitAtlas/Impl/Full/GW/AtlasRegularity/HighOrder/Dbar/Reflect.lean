import Mathlib

noncomputable section

open scoped Topology ContDiff
open Set Filter

namespace ImplicitAtlas.Impl.Full.GW.AtlasRegularity.HighOrder.Dbar

/-! ### Reflection of `ContDiffOn` along a closed linear embedding -/

section Reflect

variable {U Y Z : Type}
  [NormedAddCommGroup U] [NormedSpace ℝ U]
  [NormedAddCommGroup Y] [NormedSpace ℝ Y] [CompleteSpace Y]
  [NormedAddCommGroup Z] [NormedSpace ℝ Z]

private theorem isClosed_range_of_le_mul {e : Y →L[ℝ] Z} {C : ℝ} (hC : 0 ≤ C)
    (he : ∀ y : Y, ‖y‖ ≤ C * ‖e y‖) : IsClosed (Set.range e) := by
  rw [← isSeqClosed_iff_isClosed]
  intro u z hu hz
  choose y hy using hu
  have hcauchy : CauchySeq y := by
    rw [Metric.cauchySeq_iff]
    intro ε hε
    obtain ⟨N, hN⟩ := Metric.cauchySeq_iff.1 hz.cauchySeq (ε / (C + 1)) (div_pos hε (by linarith))
    refine ⟨N, fun m hm n hn => ?_⟩
    rw [dist_eq_norm]
    calc ‖y m - y n‖ ≤ C * ‖e (y m - y n)‖ := he (y m - y n)
      _ = C * dist (u m) (u n) := by rw [map_sub, hy m, hy n, dist_eq_norm]
      _ ≤ (C + 1) * dist (u m) (u n) := mul_le_mul_of_nonneg_right (by linarith) dist_nonneg
      _ < (C + 1) * (ε / (C + 1)) := mul_lt_mul_of_pos_left (hN m hm n hn) (by linarith)
      _ = ε := mul_div_cancel₀ ε (by linarith)
  obtain ⟨y₀, hy₀⟩ := cauchySeq_tendsto_of_complete hcauchy
  have h1 : Tendsto u atTop (𝓝 (e y₀)) := by
    have hcomp := (e.continuous.tendsto y₀).comp hy₀
    exact hcomp.congr fun n => hy n
  exact ⟨y₀, tendsto_nhds_unique h1 hz⟩

omit [CompleteSpace Y] in
private theorem injective_of_le_mul {e : Y →L[ℝ] Z} {C : ℝ}
    (he : ∀ y : Y, ‖y‖ ≤ C * ‖e y‖) : Function.Injective e := by
  intro y₁ y₂ h
  apply sub_eq_zero.1
  apply norm_le_zero_iff.1
  calc ‖y₁ - y₂‖ ≤ C * ‖e (y₁ - y₂)‖ := he (y₁ - y₂)
    _ = 0 := by rw [map_sub, h, sub_self, norm_zero, mul_zero]

private theorem hasFDerivAt_of_closedLinearEmbedding {e : Y →L[ℝ] Z} {C : ℝ} (hC : 0 ≤ C)
    (he : ∀ y : Y, ‖y‖ ≤ C * ‖e y‖) {F : U → Y} {x : U} {L : U →L[ℝ] Z}
    (hL : HasFDerivAt (e ∘ F) L x) :
    ∃ LY : U →L[ℝ] Y, HasFDerivAt F LY x ∧ e.comp LY = L := by
  have hcl : IsClosed (Set.range e) := isClosed_range_of_le_mul hC he
  have hinj : Function.Injective e := injective_of_le_mul he
  have hmem : ∀ v : U, L v ∈ Set.range e := by
    intro v
    have h1 : HasDerivAt (fun t : ℝ => x + t • v) v 0 := by
      have hsm : HasDerivAt (fun t : ℝ => t • v) ((1 : ℝ) • v) 0 :=
        (hasDerivAt_id (0 : ℝ)).smul_const v
      rw [one_smul] at hsm
      exact hsm.const_add x
    have hline : HasDerivAt (fun t : ℝ => (e ∘ F) (x + t • v)) (L v) 0 := by
      have h0 : x + (0 : ℝ) • v = x := by simp
      have hL' : HasFDerivAt (e ∘ F) L (x + (0 : ℝ) • v) := h0.symm ▸ hL
      exact hL'.comp_hasDerivAt (0 : ℝ) h1
    have htend : Tendsto (fun t : ℝ => t⁻¹ • ((e ∘ F) (x + t • v) - (e ∘ F) x))
        (𝓝[≠] (0 : ℝ)) (𝓝 (L v)) := by
      have h0 : x + (0 : ℝ) • v = x := by simp
      have h := hasDerivAt_iff_tendsto_slope_zero.1 hline
      simpa only [h0, zero_add] using h
    refine hcl.mem_of_tendsto htend (Eventually.of_forall fun t => ?_)
    refine ⟨t⁻¹ • (F (x + t • v) - F x), ?_⟩
    simp only [Function.comp_apply, _root_.map_smul, map_sub]
  choose LYfun hLYfun using hmem
  let LYlin : U →ₗ[ℝ] Y :=
    { toFun := LYfun
      map_add' := fun v w => hinj (by rw [map_add, hLYfun, hLYfun, hLYfun, map_add])
      map_smul' := fun c v => hinj (by
        simp only [RingHom.id_apply, _root_.map_smul, hLYfun]) }
  let LY : U →L[ℝ] Y := LYlin.mkContinuous (C * ‖L‖) fun v => by
    calc ‖LYlin v‖ ≤ C * ‖e (LYlin v)‖ := he _
      _ = C * ‖L v‖ := by rw [show e (LYlin v) = L v from hLYfun v]
      _ ≤ C * (‖L‖ * ‖v‖) := mul_le_mul_of_nonneg_left (L.le_opNorm v) hC
      _ = C * ‖L‖ * ‖v‖ := by ring
  have hcomp : e.comp LY = L := by
    ext v
    exact hLYfun v
  refine ⟨LY, ?_, hcomp⟩
  rw [hasFDerivAt_iff_isLittleO_nhds_zero] at hL ⊢
  refine Asymptotics.IsBigO.trans_isLittleO (g := fun h : U => (e ∘ F) (x + h) - (e ∘ F) x - L h)
    ?_ hL
  refine Asymptotics.IsBigO.of_bound C (Eventually.of_forall fun h => ?_)
  have h1 : e (F (x + h) - F x - LY h) = (e ∘ F) (x + h) - (e ∘ F) x - L h := by
    simp [Function.comp_apply, map_sub, ← hcomp]
  rw [← h1]
  exact he _

/-- `ContDiffOn` reflects along any continuous linear map bounded below into a normed space,
provided the domain space `Y` is complete. -/
theorem contDiffOn_of_closedLinearEmbedding {r : ℕ} :
    ∀ {Y Z : Type} [NormedAddCommGroup Y] [NormedSpace ℝ Y] [CompleteSpace Y]
      [NormedAddCommGroup Z] [NormedSpace ℝ Z]
      {e : Y →L[ℝ] Z} {C : ℝ}, 0 ≤ C → (∀ y : Y, ‖y‖ ≤ C * ‖e y‖) →
      ∀ {R : Set U}, IsOpen R → ∀ {F : U → Y},
        ContDiffOn ℝ r (e ∘ F) R → ContDiffOn ℝ r F R := by
  induction r with
  | zero =>
    intro Y Z _ _ _ _ _ e C hC he R _ F hF
    rw [Nat.cast_zero, contDiffOn_zero] at hF ⊢
    intro x hx
    rw [Metric.continuousWithinAt_iff]
    intro ε hε
    obtain ⟨δ, hδ, hball⟩ := Metric.continuousWithinAt_iff.1 (hF x hx) (ε / (C + 1))
      (div_pos hε (by linarith))
    refine ⟨δ, hδ, fun y hy hxy => ?_⟩
    rw [dist_eq_norm]
    calc ‖F y - F x‖ ≤ C * ‖e (F y - F x)‖ := he (F y - F x)
      _ = C * dist ((e ∘ F) y) ((e ∘ F) x) := by rw [map_sub, dist_eq_norm]; rfl
      _ ≤ (C + 1) * dist ((e ∘ F) y) ((e ∘ F) x) :=
          mul_le_mul_of_nonneg_right (by linarith) dist_nonneg
      _ < (C + 1) * (ε / (C + 1)) := mul_lt_mul_of_pos_left (hball hy hxy) (by linarith)
      _ = ε := mul_div_cancel₀ ε (by linarith)
  | succ n ih =>
    intro Y Z _ _ _ _ _ e C hC he R hR F hF
    rw [Nat.cast_succ, contDiffOn_succ_iff_fderiv_of_isOpen hR] at hF ⊢
    have hdiff : ∀ x ∈ R, ∃ LY : U →L[ℝ] Y, HasFDerivAt F LY x ∧ e.comp LY = fderiv ℝ (e ∘ F) x := by
      intro x hx
      have hd : DifferentiableAt ℝ (e ∘ F) x := (hF.1 x hx).differentiableAt (hR.mem_nhds hx)
      exact hasFDerivAt_of_closedLinearEmbedding hC he hd.hasFDerivAt
    refine ⟨fun x hx => by
        obtain ⟨LY, hLY, _⟩ := hdiff x hx
        exact hLY.differentiableAt.differentiableWithinAt,
      fun h => absurd h (WithTop.natCast_ne_top n), ?_⟩
    let eL : (U →L[ℝ] Y) →L[ℝ] (U →L[ℝ] Z) := (ContinuousLinearMap.compL ℝ U Y Z) e
    have heL : ∀ A : U →L[ℝ] Y, ‖A‖ ≤ C * ‖eL A‖ := by
      intro A
      refine ContinuousLinearMap.opNorm_le_bound A (mul_nonneg hC (norm_nonneg _)) fun v => ?_
      calc ‖A v‖ ≤ C * ‖e (A v)‖ := he (A v)
        _ = C * ‖(eL A) v‖ := rfl
        _ ≤ C * (‖eL A‖ * ‖v‖) := mul_le_mul_of_nonneg_left ((eL A).le_opNorm v) hC
        _ = C * ‖eL A‖ * ‖v‖ := by ring
    have heq : EqOn (eL ∘ fderiv ℝ F) (fderiv ℝ (e ∘ F)) R := by
      intro x hx
      obtain ⟨LY, hLY, hcomp⟩ := hdiff x hx
      change e.comp (fderiv ℝ F x) = fderiv ℝ (e ∘ F) x
      rw [hLY.fderiv, hcomp]
    exact ih (Y := U →L[ℝ] Y) (Z := U →L[ℝ] Z) hC heL hR (hF.2.2.congr heq)

end Reflect

end ImplicitAtlas.Impl.Full.GW.AtlasRegularity.HighOrder.Dbar
