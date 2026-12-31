import Mathlib
import ImplicitAtlas.Impl.Full.GW.NormalizationIndexParts.CokernelComparison.Mollifier

/-!
# Distributions on open sets in `PlaneCoord` and derivative identities
-/

noncomputable section
open MeasureTheory Filter Metric Set ImplicitAtlas.Full.EL
open scoped Topology ContDiff BigOperators

namespace ImplicitAtlas.Impl.Full.GW.NormalizationIndexParts.CokernelComparison

/-- A complex-linear distribution of finite order on `Ω ⊆ PlaneCoord`. -/
structure DistributionOn (Ω : Set PlaneCoord) where
  toFun : (PlaneCoord → ℂ) → ℂ
  map_add : ∀ φ ψ, ContDiff ℝ ∞ φ → HasCompactSupport φ → tsupport φ ⊆ Ω →
    ContDiff ℝ ∞ ψ → HasCompactSupport ψ → tsupport ψ ⊆ Ω →
    toFun (fun x => φ x + ψ x) = toFun φ + toFun ψ
  map_smul : ∀ (c : ℂ) φ, ContDiff ℝ ∞ φ → HasCompactSupport φ → tsupport φ ⊆ Ω →
    toFun (fun x => c * φ x) = c * toFun φ
  order : ℕ
  bound : ∀ K : Set PlaneCoord, IsCompact K → K ⊆ Ω →
    ∃ C ≥ 0, ∀ φ, ContDiff ℝ ∞ φ → HasCompactSupport φ → tsupport φ ⊆ K →
      ‖toFun φ‖ ≤ C * ∑ j ∈ Finset.range (order + 1),
        sSup (Set.range fun x : PlaneCoord => ‖iteratedFDeriv ℝ j φ x‖)

namespace DistributionOn

variable {Ω : Set PlaneCoord} (T : DistributionOn Ω)

lemma map_zero : T.toFun (fun _ => 0) = 0 := by
  have h := T.map_smul 0 (fun _ => 0) contDiff_const HasCompactSupport.zero
    (by simp [tsupport])
  simpa using h

lemma map_sub {φ ψ : PlaneCoord → ℂ}
    (hφ : ContDiff ℝ ∞ φ) (hsφ : HasCompactSupport φ) (hΩφ : tsupport φ ⊆ Ω)
    (hψ : ContDiff ℝ ∞ ψ) (hsψ : HasCompactSupport ψ) (hΩψ : tsupport ψ ⊆ Ω) :
    T.toFun (fun x => φ x - ψ x) = T.toFun φ - T.toFun ψ := by
  have hneg : ContDiff ℝ ∞ (fun x => (-1 : ℂ) * ψ x) := contDiff_const.mul hψ
  have hsneg : HasCompactSupport (fun x => (-1 : ℂ) * ψ x) := hsψ.mul_left
  have hΩneg : tsupport (fun x => (-1 : ℂ) * ψ x) ⊆ Ω :=
    (tsupport_mul_subset_right (f := fun _ => (-1 : ℂ)) (g := ψ)).trans hΩψ
  have hsub : (fun x => φ x - ψ x) = fun x => φ x + (-1 : ℂ) * ψ x := by
    funext x; ring
  rw [hsub, T.map_add φ _ hφ hsφ hΩφ hneg hsneg hΩneg, T.map_smul (-1) ψ hψ hsψ hΩψ]
  ring

lemma map_sum {ι : Type*} (s : Finset ι) (f : ι → PlaneCoord → ℂ)
    (hf : ∀ i ∈ s, ContDiff ℝ ∞ (f i))
    (hs : ∀ i ∈ s, HasCompactSupport (f i))
    (hΩ : ∀ i ∈ s, tsupport (f i) ⊆ Ω) :
    T.toFun (fun x => ∑ i ∈ s, f i x) = ∑ i ∈ s, T.toFun (f i) := by
  classical
  have hsum_props : ∀ t : Finset ι,
      (∀ i ∈ t, HasCompactSupport (f i)) → (∀ i ∈ t, tsupport (f i) ⊆ Ω) →
      HasCompactSupport (fun x => ∑ i ∈ t, f i x) ∧ tsupport (fun x => ∑ i ∈ t, f i x) ⊆ Ω := by
    intro t
    induction t using Finset.induction_on with
    | empty =>
      intro _ _; exact ⟨by simpa using HasCompactSupport.zero, by simp [tsupport]⟩
    | @insert a t ha iht =>
      intro hst hΩt
      obtain ⟨hcs_t, hΩ_t⟩ := iht (fun i hi => hst i (Finset.mem_insert_of_mem hi))
        (fun i hi => hΩt i (Finset.mem_insert_of_mem hi))
      have hEq : (fun x => ∑ i ∈ insert a t, f i x) = fun x => f a x + ∑ i ∈ t, f i x :=
        funext fun x => Finset.sum_insert ha
      rw [hEq]
      exact ⟨(hst a (Finset.mem_insert_self a t)).add hcs_t,
        (tsupport_add (f := f a) (g := fun x => ∑ i ∈ t, f i x)).trans
          (union_subset (hΩt a (Finset.mem_insert_self a t)) hΩ_t)⟩
  induction s using Finset.induction_on with
  | empty => simpa using T.map_zero
  | @insert a s ha ih =>
    have hfa := hf a (Finset.mem_insert_self a s)
    have hsa := hs a (Finset.mem_insert_self a s)
    have hΩa := hΩ a (Finset.mem_insert_self a s)
    have hfs : ContDiff ℝ ∞ (fun x => ∑ i ∈ s, f i x) :=
      ContDiff.sum fun i hi => hf i (Finset.mem_insert_of_mem hi)
    obtain ⟨hss, hΩs⟩ := hsum_props s (fun i hi => hs i (Finset.mem_insert_of_mem hi))
      (fun i hi => hΩ i (Finset.mem_insert_of_mem hi))
    have hEq : (fun x => ∑ i ∈ insert a s, f i x) = fun x => f a x + ∑ i ∈ s, f i x := by
      funext x; rw [Finset.sum_insert ha]
    rw [hEq, T.map_add _ _ hfa hsa hΩa hfs hss hΩs, Finset.sum_insert ha,
      ih (fun i hi => hf i (Finset.mem_insert_of_mem hi))
         (fun i hi => hs i (Finset.mem_insert_of_mem hi))
         (fun i hi => hΩ i (Finset.mem_insert_of_mem hi))]

lemma norm_le_of_uniform {C M : ℝ} (hC : 0 ≤ C)
    {φ : PlaneCoord → ℂ} (hbd : ‖T.toFun φ‖ ≤ C * ∑ j ∈ Finset.range (T.order + 1),
      sSup (Set.range fun x : PlaneCoord => ‖iteratedFDeriv ℝ j φ x‖))
    (huni : ∀ j ≤ T.order, ∀ x : PlaneCoord, ‖iteratedFDeriv ℝ j φ x‖ ≤ M) :
    ‖T.toFun φ‖ ≤ C * (T.order + 1 : ℝ) * M := by
  have hsum : ∑ j ∈ Finset.range (T.order + 1),
      sSup (Set.range fun x : PlaneCoord => ‖iteratedFDeriv ℝ j φ x‖) ≤
      (T.order + 1 : ℝ) * M := by
    calc ∑ j ∈ Finset.range (T.order + 1),
          sSup (Set.range fun x : PlaneCoord => ‖iteratedFDeriv ℝ j φ x‖)
        ≤ ∑ _j ∈ Finset.range (T.order + 1), M := by
          refine Finset.sum_le_sum fun j hj => csSup_le (Set.range_nonempty _) ?_
          rintro _ ⟨x, rfl⟩
          exact huni j (Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)) x
      _ = (T.order + 1 : ℝ) * M := by simp
  calc ‖T.toFun φ‖ ≤ C * ∑ j ∈ Finset.range (T.order + 1),
          sSup (Set.range fun x : PlaneCoord => ‖iteratedFDeriv ℝ j φ x‖) := hbd
    _ ≤ C * ((T.order + 1 : ℝ) * M) := mul_le_mul_of_nonneg_left hsum hC
    _ = C * (T.order + 1 : ℝ) * M := by ring

end DistributionOn

/-- Second-order mean value remainder bound on `PlaneCoord`. -/
lemma mvt_second_order {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {F : PlaneCoord → E} (hF : ContDiff ℝ 2 F) {M : ℝ} (hM : 0 ≤ M)
    (hbd : ∀ u : PlaneCoord, ‖fderiv ℝ (fderiv ℝ F) u‖ ≤ M) (x h : PlaneCoord) :
    ‖F (x + h) - F x - fderiv ℝ F x h‖ ≤ M * ‖h‖ ^ 2 := by
  let G : PlaneCoord → E := fun u => F u - fderiv ℝ F x u
  have hF1 : Differentiable ℝ F := hF.differentiable (by norm_num)
  have hF2 : Differentiable ℝ (fderiv ℝ F) :=
    (hF.fderiv_right (by norm_num)).differentiable le_rfl
  have hG : ∀ u, HasFDerivAt G (fderiv ℝ F u - fderiv ℝ F x) u := fun u =>
    (hF1 u).hasFDerivAt.sub (fderiv ℝ F x).hasFDerivAt
  have hG_bd : ∀ u ∈ segment ℝ x (x + h), ‖fderiv ℝ G u‖ ≤ M * ‖h‖ := by
    intro u hu
    rw [(hG u).fderiv]
    have h1 : ‖fderiv ℝ F u - fderiv ℝ F x‖ ≤ M * ‖u - x‖ :=
      convex_univ.norm_image_sub_le_of_norm_fderiv_le (fun v _ => hF2 v)
        (fun v _ => hbd v) (mem_univ x) (mem_univ u)
    have h2 : ‖u - x‖ ≤ ‖h‖ := by
      rcases hu with ⟨a, b, ha, hb, hab, rfl⟩
      have heq : a • x + b • (x + h) - x = b • h := by
        calc a • x + b • (x + h) - x = (a + b) • x + b • h - x := by rw [smul_add, add_smul]; abel
          _ = b • h := by rw [hab, one_smul, add_sub_cancel_left]
      rw [heq, norm_smul, Real.norm_of_nonneg hb]
      exact mul_le_of_le_one_left (norm_nonneg h) (by linarith)
    exact h1.trans (mul_le_mul_of_nonneg_left h2 hM)
  have hmain := (convex_segment x (x + h)).norm_image_sub_le_of_norm_fderiv_le
    (fun u _ => (hG u).differentiableAt) hG_bd (left_mem_segment ℝ x (x + h))
    (right_mem_segment ℝ x (x + h))
  have hGe : G (x + h) - G x = F (x + h) - F x - fderiv ℝ F x h := by
    simp only [G, map_add]; abel
  rw [hGe, add_sub_cancel_left] at hmain
  simpa [sq, mul_assoc] using hmain

lemma iteratedFDeriv_comp_const_sub {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : PlaneCoord → E} (hf : ContDiff ℝ ∞ f) (z : PlaneCoord) :
    ∀ (j : ℕ) (y : PlaneCoord),
      iteratedFDeriv ℝ j (fun u => f (z - u)) y = (-1 : ℝ) ^ j • iteratedFDeriv ℝ j f (z - y) := by
  intro j
  induction j with
  | zero =>
    intro y; ext m; simp [iteratedFDeriv_zero_apply]
  | succ j ih =>
    intro y
    have hfun : iteratedFDeriv ℝ j (fun u => f (z - u)) =
        fun u => (-1 : ℝ) ^ j • iteratedFDeriv ℝ j f (z - u) := funext ih
    have hgj : DifferentiableAt ℝ (iteratedFDeriv ℝ j f) (z - y) :=
      ((hf.iteratedFDeriv_right (m := 1) (by exact_mod_cast le_top)).differentiable le_rfl).differentiableAt
    have hsub : HasFDerivAt (fun u : PlaneCoord => z - u)
        (-ContinuousLinearMap.id ℝ PlaneCoord) y := by
      simpa using (hasFDerivAt_const (𝕜 := ℝ) z y).sub (hasFDerivAt_id (𝕜 := ℝ) y)
    have hfd : HasFDerivAt (fun u => (-1 : ℝ) ^ j • iteratedFDeriv ℝ j f (z - u))
        ((-1 : ℝ) ^ j • ((fderiv ℝ (iteratedFDeriv ℝ j f) (z - y)).comp
          (-ContinuousLinearMap.id ℝ PlaneCoord))) y :=
      (hgj.hasFDerivAt.comp y hsub).const_smul ((-1 : ℝ) ^ j)
    ext m
    rw [iteratedFDeriv_succ_apply_left, hfun, hfd.fderiv]
    simp only [ContinuousMultilinearMap.smul_apply, ContinuousLinearMap.smul_apply,
      ContinuousLinearMap.comp_apply, ContinuousLinearMap.neg_apply, ContinuousLinearMap.id_apply,
      map_neg, iteratedFDeriv_succ_apply_left, pow_succ, mul_neg, mul_one, neg_smul,
      ContinuousMultilinearMap.neg_apply, smul_neg]

private lemma hasFDerivAt_apply_fderiv {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {g : PlaneCoord → E} (hg : ContDiff ℝ 2 g) (h u : PlaneCoord) :
    HasFDerivAt (fun v => fderiv ℝ g v h)
      ((ContinuousLinearMap.apply ℝ E h).comp (fderiv ℝ (fderiv ℝ g) u)) u :=
  (ContinuousLinearMap.apply ℝ E h).hasFDerivAt.comp u
    ((hg.fderiv_right (m := 1) (by norm_num)).differentiable le_rfl u).hasFDerivAt

private lemma hasFDerivAt_comp_clm {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] (e : E →L[ℝ] F) {g : PlaneCoord → E}
    {u : PlaneCoord} (hg : DifferentiableAt ℝ g u) :
    HasFDerivAt (e ∘ g) (e.comp (fderiv ℝ g u)) u :=
  e.hasFDerivAt.comp u hg.hasFDerivAt

lemma iteratedFDeriv_fderiv_apply {f : PlaneCoord → ℂ} (hf : ContDiff ℝ ∞ f) (h : PlaneCoord) :
    ∀ (j : ℕ) (u : PlaneCoord),
      iteratedFDeriv ℝ j (fun v => fderiv ℝ f v h) u = fderiv ℝ (iteratedFDeriv ℝ j f) u h := by
  intro j
  induction j with
  | zero =>
    intro u; ext m
    have h0 : iteratedFDeriv ℝ 0 f =
        (continuousMultilinearCurryFin0 ℝ PlaneCoord ℂ).symm.toContinuousLinearMap ∘ f := by
      funext v; ext m'; simp [iteratedFDeriv_zero_apply]
    have hfd := hasFDerivAt_comp_clm
      (continuousMultilinearCurryFin0 ℝ PlaneCoord ℂ).symm.toContinuousLinearMap
      (hf.differentiable (by exact_mod_cast le_top) u)
    rw [h0, hfd.fderiv]
    simp [iteratedFDeriv_zero_apply]
  | succ j ih =>
    intro u
    have hfun : iteratedFDeriv ℝ j (fun v => fderiv ℝ f v h) =
        fun v => fderiv ℝ (iteratedFDeriv ℝ j f) v h := funext ih
    have hgj : ContDiff ℝ 2 (iteratedFDeriv ℝ j f) :=
      hf.iteratedFDeriv_right (WithTop.coe_le_coe.mpr le_top)
    have hL := hasFDerivAt_apply_fderiv hgj h u
    ext m
    rw [iteratedFDeriv_succ_apply_left, hfun, hL.fderiv]
    simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.apply_apply]
    let evalM := ContinuousMultilinearMap.apply ℝ (fun _ : Fin (j + 1) => PlaneCoord) ℂ m
    let evalT := ContinuousMultilinearMap.apply ℝ (fun _ : Fin j => PlaneCoord) ℂ (Fin.tail m)
    have hgj1 : DifferentiableAt ℝ (iteratedFDeriv ℝ (j + 1) f) u :=
      (hf.iteratedFDeriv_right (m := 1) (WithTop.coe_le_coe.mpr le_top)).differentiable le_rfl u
    have h1 := hasFDerivAt_comp_clm evalM hgj1
    have hLm0 := hasFDerivAt_apply_fderiv hgj (m 0) u
    have h2 := hasFDerivAt_comp_clm evalT hLm0.differentiableAt
    have hfunEq : evalM ∘ iteratedFDeriv ℝ (j + 1) f =
        evalT ∘ fun v => fderiv ℝ (iteratedFDeriv ℝ j f) v (m 0) :=
      funext fun v => iteratedFDeriv_succ_apply_left (f := f) (x := v) m
    have hEq := congrArg (fun L => L h) ((hfunEq ▸ h1).unique h2)
    simp only [ContinuousLinearMap.comp_apply, evalM, evalT,
      ContinuousMultilinearMap.apply_apply, hLm0.fderiv, ContinuousLinearMap.apply_apply] at hEq
    rw [hEq]
    have hsymm := (hgj.contDiffAt (x := u) |>.isSymmSndFDerivAt (by simp [minSmoothness])).eq (m 0) h
    exact congrArg (fun L => L (Fin.tail m)) hsymm

end ImplicitAtlas.Impl.Full.GW.NormalizationIndexParts.CokernelComparison
end
