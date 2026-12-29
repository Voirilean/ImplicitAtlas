import ImplicitAtlas.Impl.Full.XP.Completion.FredholmAnalysis.HoferGluing.Naturality.PathDeform.Family.Kers.Local.TwoPieceCutGlue
import ImplicitAtlas.Impl.Full.XP.TerminalAnalysis.RecoveredFredholm.DeterminantFamily.Correction.Basic

/-!
# Continuous `L²`-orthogonal projection, uniform `L²` lower bound, and uniform defect decay

Provides the three analytic-algebraic pillars assembling `FloerGluingKernelFamily`:
1. `exists_orthoProj_and_continuous`: constructs the pointwise `L²`-orthogonal projection
   `P : unitInterval → (E →L[ℝ] E)` onto `ker (A τ)` with respect to a continuous family of
   positive-definite inner products `inn τ`, proves `Continuous (fun τ => (P τ).comp (Gmap τ))`,
   proves constancy of `finrank (ker (A τ))`, and proves Pythagoras / best-approximation.
2. `exists_twoPiece_l2_lower`: uniform `L²` lower bound `c₀ * ‖z‖² ≤ gluedL2NormSq τ (preglue_L z)`
   for `L ≥ M + 2`, uniformly in `τ ∈ unitInterval`, via compactness of `[0, 1] × S` and Dini's
   theorem on shifted boxes `shiftedBox L M` and `shiftedBox (-L) M`.
3. `exists_twoPiece_defect_small`: uniform pregluing-defect decay `‖CutY (defect)‖ ≤ ε * ‖z‖` for
   `L ≥ L_app`, uniformly in `τ ∈ unitInterval`, via `exists_tailCut_small_uniform` on a finite
   basis of `K₁₀ × K₂₀`.
-/

noncomputable section

set_option maxHeartbeats 1500000
set_option synthInstance.maxHeartbeats 200000

namespace ImplicitAtlas.Impl.Full.XP.Completion.FredholmAnalysis.HoferGluing.Naturality.PathDeform.Family.Kers.Local

open MeasureTheory Set Filter Topology Metric
open ImplicitAtlas.Full.EL ImplicitAtlas.Full.EL.FamilyDet ImplicitAtlas.Full.AN
open ImplicitAtlas.Impl.Full.XP.Completion.FredholmAnalysis
open ImplicitAtlas.Impl.Full.XP.Completion.FredholmAnalysis.HoferGluing.Associativity.TripleLinear
open ImplicitAtlas.Impl.Full.XP.Completion.FredholmAnalysis.HoferGluing.Preglue
  (fundStrip measurableSet_fundStrip)
open ImplicitAtlas.Impl.Full.XP.Completion.FredholmAnalysis.HoferGluing.ChoiceIndep.Neck
  (floerMetric_nonneg')
open ImplicitAtlas.Impl.Full.XP.Completion.FredholmAnalysis.HoferLocal.Coherence
  (sourceModel_rel_ae_eq)
open ImplicitAtlas.Impl.Full.XP.TerminalAnalysis.RecoveredFredholm.DeterminantFamily.Correction
open scoped Manifold ContDiff ENNReal

section AbstractOrthoProj

private def ortho_t2 (α : Type*) [MetricSpace α] : T2Space α := inferInstance

/-- Pointwise Gram-matrix construction of the orthogonal projection `P : E →L[ℝ] E` onto a
finite-dimensional kernel `ker A` with respect to a continuous positive-definite symmetric form. -/
private theorem exists_pointwise_orthoProj
    {E Y : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    (A : E →L[ℝ] Y) (hfin : FiniteDimensional ℝ (operatorKernel A))
    (inn : E →L[ℝ] E →L[ℝ] ℝ)
    (hinn_symm : ∀ u v, inn u v = inn v u)
    (hinn_nonneg : ∀ u, 0 ≤ inn u u)
    (hinn_pos : ∀ u, inn u u = 0 ↔ u = 0) :
    ∃ P : E →L[ℝ] E,
      (∀ v, A (P v) = 0) ∧
      (∀ v z, A z = 0 → inn (v - P v) z = 0) := by
  haveI : FiniteDimensional ℝ (operatorKernel A) := hfin
  haveI : Module.Free ℝ (operatorKernel A) := Module.Free.of_divisionRing ℝ _
  let d : ℕ := Module.finrank ℝ (operatorKernel A)
  let b : Basis (Fin d) ℝ (operatorKernel A) := Module.finBasis ℝ (operatorKernel A)
  let G : Matrix (Fin d) (Fin d) ℝ := Matrix.of fun i j => inn (b i).val (b j).val
  have hG_det_ne : G.det ≠ 0 := by
    intro hdet
    obtain ⟨c, hc_ne, hc_zero⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr hdet
    let u : E := ∑ j : Fin d, c j • (b j).val
    have hu_zero : inn u u = 0 := by
      have h1 : ∀ i : Fin d, inn (b i).val u = 0 := fun i => by
        simp only [u, map_sum, _root_.map_smul, smul_eq_mul]
        have hi := congrFun hc_zero i
        simp only [Matrix.mulVec, dotProduct, Pi.zero_apply, G, Matrix.of_apply] at hi
        calc ∑ j : Fin d, c j * inn (b i).val (b j).val
            = ∑ j : Fin d, inn (b i).val (b j).val * c j :=
              Finset.sum_congr rfl fun j _ => mul_comm _ _
          _ = 0 := hi
      have h2 : inn u u = ∑ i : Fin d, c i * inn (b i).val u := by
        change inn (∑ i : Fin d, c i • (b i).val) u = _
        simp only [map_sum, _root_.map_smul, ContinuousLinearMap.coe_sum', Finset.sum_apply,
          ContinuousLinearMap.smul_apply, smul_eq_mul]
      rw [h2]; exact Finset.sum_eq_zero fun i _ => by rw [h1 i, mul_zero]
    have hu : ∑ j : Fin d, c j • (b j).val = 0 := (hinn_pos u).mp hu_zero
    have hli : LinearIndependent ℝ (fun j : Fin d => (b j).val) :=
      LinearIndependent.map' b.linearIndependent (Submodule.subtype _)
        (LinearMap.ker_eq_bot.mpr Subtype.val_injective)
    exact hc_ne (funext (Fintype.linearIndependent_iff.mp hli c hu))
  have hdet : IsUnit G.det := isUnit_iff_ne_zero.mpr hG_det_ne
  let P : E →L[ℝ] E :=
    ∑ i : Fin d, ∑ j : Fin d, ((G⁻¹ i j) • inn (b j).val).smulRight (b i).val
  have hP_val : ∀ w : E, P w = ∑ i : Fin d, (∑ j : Fin d, G⁻¹ i j * inn w (b j).val) • (b i).val := fun w => by
    simp only [P, ContinuousLinearMap.coe_sum', Finset.sum_apply,
      ContinuousLinearMap.smulRight_apply, ContinuousLinearMap.smul_apply, smul_eq_mul]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Finset.sum_smul]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [hinn_symm (b j).val w]
  refine ⟨P, fun v => ?_, fun v z hz => ?_⟩
  · rw [hP_val v, map_sum]
    exact Finset.sum_eq_zero fun i _ => by
      rw [_root_.map_smul, show A (b i).val = 0 from (b i).property, smul_zero]
  · have hbasis : ∀ l : Fin d, inn (v - P v) (b l).val = 0 := fun l => by
      rw [map_sub, ContinuousLinearMap.sub_apply]
      have hql : inn (P v) (b l).val = inn v (b l).val := by
        rw [hP_val v]
        simp only [map_sum, _root_.map_smul, ContinuousLinearMap.coe_sum', Finset.sum_apply,
          ContinuousLinearMap.smul_apply, smul_eq_mul]
        have hswap :
            (∑ i : Fin d, (∑ j : Fin d, G⁻¹ i j * inn v (b j).val) * inn (b i).val (b l).val) =
            ∑ j : Fin d, (∑ i : Fin d, inn (b l).val (b i).val * G⁻¹ i j) * inn v (b j).val := by
          simp_rw [Finset.sum_mul]; rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun i _ => ?_
          rw [hinn_symm (b l).val (b i).val]; ring
        rw [hswap]
        have hmul : ∀ j : Fin d, (∑ i : Fin d, inn (b l).val (b i).val * G⁻¹ i j) =
            if l = j then 1 else 0 := fun j => by
          have hGinv : (G * G⁻¹) l j = (1 : Matrix (Fin d) (Fin d) ℝ) l j := by
            rw [Matrix.mul_nonsing_inv G hdet]
          simpa only [Matrix.mul_apply, G, Matrix.of_apply, Matrix.one_apply] using hGinv
        simp only [hmul, ite_mul, one_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte]
      rw [hql, sub_self]
    let z' : operatorKernel A := ⟨z, hz⟩
    have hz_exp : z = ∑ l : Fin d, b.repr z' l • (b l).val := by
      have hval := congrArg Subtype.val (b.sum_repr z')
      simp only [Submodule.coe_sum, SetLike.val_smul] at hval
      exact hval.symm
    rw [hz_exp, map_sum]
    exact Finset.sum_eq_zero fun l _ => by rw [_root_.map_smul, hbasis l, smul_zero]

/-- Continuous orthogonal projection family onto `ker (A τ)` along `unitInterval`, together with
constancy of kernel dimension and Pythagoras / best-approximation identities. -/
theorem exists_orthoProj_and_continuous
    {E Y K : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y] [CompleteSpace Y]
    [NormedAddCommGroup K] [NormedSpace ℝ K]
    (A : unitInterval → E →L[ℝ] Y) (hA_cont : Continuous A)
    (hsurj : ∀ τ, Function.Surjective (A τ))
    (hfin : ∀ τ, FiniteDimensional ℝ (operatorKernel (A τ)))
    (inn : unitInterval → E →L[ℝ] E →L[ℝ] ℝ) (hinn_cont : Continuous inn)
    (hinn_symm : ∀ τ u v, inn τ u v = inn τ v u)
    (hinn_nonneg : ∀ τ u, 0 ≤ inn τ u u)
    (hinn_pos : ∀ τ u, inn τ u u = 0 ↔ u = 0)
    (Gmap : unitInterval → K →L[ℝ] E) (hGmap_cont : Continuous Gmap) :
    ∃ P : unitInterval → E →L[ℝ] E,
      (∀ τ v, A τ (P τ v) = 0) ∧
      (∀ τ v z, A τ z = 0 → inn τ (v - P τ v) z = 0) ∧
      Continuous (fun τ : unitInterval => (P τ).comp (Gmap τ)) ∧
      (∀ τ : unitInterval, Module.finrank ℝ (operatorKernel (A τ)) =
        Module.finrank ℝ (operatorKernel (A 0))) ∧
      (∀ τ v z, A τ z = 0 → inn τ (v - P τ v) (v - P τ v) ≤ inn τ (v - z) (v - z)) ∧
      (∀ τ v, inn τ (P τ v) (P τ v) + inn τ (v - P τ v) (v - P τ v) = inn τ v v) := by
  have hex : ∀ τ : unitInterval, ∃ Pτ : E →L[ℝ] E,
      (∀ v, A τ (Pτ v) = 0) ∧ (∀ v z, A τ z = 0 → inn τ (v - Pτ v) z = 0) :=
    fun τ => exists_pointwise_orthoProj (A τ) (hfin τ) (inn τ) (hinn_symm τ) (hinn_nonneg τ) (hinn_pos τ)
  choose P hP_mem hP_ortho using hex
  -- Bounded right inverse `Q` at every `τ` via `A τ` restricted to `ker (P τ)` + Open Mapping
  haveI : T2Space E := ortho_t2 E
  have hsplit : ∀ τ : unitInterval, ∃ Q : Y →L[ℝ] E, SplitBy (A τ) Q := fun τ => by
    let Kperp : Submodule ℝ E := LinearMap.ker (P τ).toLinearMap
    have hKp_closed : IsClosed (Kperp : Set E) :=
      isClosed_eq (P τ).continuous continuous_const
    haveI : CompleteSpace Kperp := hKp_closed.completeSpace_coe
    let A_res : Kperp →L[ℝ] Y := (A τ).comp Kperp.subtypeL
    have hker : LinearMap.ker (A_res : Kperp →ₗ[ℝ] Y) = ⊥ := by
      rw [LinearMap.ker_eq_bot]
      intro u v huv
      apply Subtype.ext
      have hA0 : A τ (u.1 - v.1) = 0 := by rw [map_sub]; exact sub_eq_zero.mpr huv
      have hP0 : P τ (u.1 - v.1) = 0 := by
        rw [map_sub, show P τ u.1 = 0 from u.2, show P τ v.1 = 0 from v.2, sub_self]
      have h0 : inn τ (u.1 - v.1) (u.1 - v.1) = 0 := by
        have := hP_ortho τ (u.1 - v.1) (u.1 - v.1) hA0
        rwa [hP0, sub_zero] at this
      exact sub_eq_zero.mp ((hinn_pos τ _).mp h0)
    have hrange : LinearMap.range (A_res : Kperp →ₗ[ℝ] Y) = ⊤ := by
      rw [LinearMap.range_eq_top]
      intro y
      obtain ⟨x, hx⟩ := hsurj τ y
      have hP_id : P τ (P τ x) = P τ x := by
        have h1 : A τ (P τ x - P τ (P τ x)) = 0 := by rw [map_sub, hP_mem, hP_mem, sub_self]
        have h0 := hP_ortho τ (P τ x) (P τ x - P τ (P τ x)) h1
        exact (sub_eq_zero.mp ((hinn_pos τ _).mp h0)).symm
      refine ⟨⟨x - P τ x, by change P τ (x - P τ x) = 0; rw [map_sub, hP_id, sub_self]⟩, ?_⟩
      change A τ (x - P τ x) = y
      rw [map_sub, hx, hP_mem, sub_zero]
    let e : Kperp ≃L[ℝ] Y := ContinuousLinearEquiv.ofBijective A_res hker hrange
    refine ⟨Kperp.subtypeL.comp e.symm.toContinuousLinearMap, fun y => ?_⟩
    exact ContinuousLinearEquiv.ofBijective_apply_symm_apply A_res hker hrange y
  -- Local continuity and local constancy of `finrank` around every `τ₀ : unitInterval`
  have hlocal : ∀ τ₀ : unitInterval,
      ContinuousAt (fun τ : unitInterval => (P τ).comp (Gmap τ)) τ₀ ∧
      ∃ U : Set unitInterval, IsOpen U ∧ τ₀ ∈ U ∧
        ∀ τ ∈ U, Module.finrank ℝ (operatorKernel (A τ)) =
          Module.finrank ℝ (operatorKernel (A τ₀)) := by
    intro τ₀
    obtain ⟨Q₀, hQ₀⟩ := hsplit τ₀
    haveI : FiniteDimensional ℝ (operatorKernel (A τ₀)) := hfin τ₀
    haveI : Module.Free ℝ (operatorKernel (A τ₀)) := Module.Free.of_divisionRing ℝ _
    have hcan₀ : CanCorrect (A τ₀) Q₀ := hQ₀.canCorrect
    let U : Set unitInterval := {τ : unitInterval | CanCorrect (A τ) Q₀}
    have hU_open : IsOpen U :=
      (isOpen_canCorrect (W := E) (Y := Y)).preimage (hA_cont.prod_mk continuous_const)
    have hτ₀U : τ₀ ∈ U := hcan₀
    let d : ℕ := Module.finrank ℝ (operatorKernel (A τ₀))
    let b₀ : Basis (Fin d) ℝ (operatorKernel (A τ₀)) := Module.finBasis ℝ (operatorKernel (A τ₀))
    let v : Fin d → unitInterval → E := fun i τ => project (A τ) (correct (A τ) Q₀) (b₀ i).val
    have hv_cont : ∀ i : Fin d, ContinuousOn (v i) U := fun i =>
      ((continuousOn_project (W := E) (Y := Y)).comp
        (hA_cont.prod_mk continuous_const).continuousOn (fun _ hτ => hτ)).clm_apply continuousOn_const
    let G : unitInterval → Matrix (Fin d) (Fin d) ℝ := fun τ =>
      Matrix.of fun i j => inn τ (v i τ) (v j τ)
    have hG_entry_cont : ∀ i j : Fin d, ContinuousOn (fun τ => G τ i j) U := fun i j =>
      ((hinn_cont.continuousOn.clm_apply (hv_cont i)).clm_apply (hv_cont j))
    have hv_ker : ∀ τ ∈ U, ∀ i : Fin d, A τ (v i τ) = 0 := fun τ hτ i =>
      hτ.split.project_mem (b₀ i).val
    have hfin_U : ∀ τ ∈ U, Module.finrank ℝ (operatorKernel (A τ)) = d := fun τ hτ =>
      (kernelChange hcan₀ hτ).finrank_eq.symm
    have hv_basis : ∀ τ (hτ : τ ∈ U),
        LinearIndependent ℝ (fun i => v i τ) ∧
        ∀ z : E, A τ z = 0 → ∃ c : Fin d → ℝ, z = ∑ i, c i • v i τ := fun τ hτ => by
      let e : operatorKernel (A τ₀) ≃ₗ[ℝ] operatorKernel (A τ) := kernelChange hcan₀ hτ
      let hbτ : Basis (Fin d) ℝ (operatorKernel (A τ)) := b₀.map e
      have hv_eq : ∀ i, (hbτ i).val = v i τ := fun i => rfl
      refine ⟨?_, fun z hz => ?_⟩
      · have hli := LinearIndependent.map' hbτ.linearIndependent (Submodule.subtype _)
          (LinearMap.ker_eq_bot.mpr Subtype.val_injective)
        have hfun : ((Submodule.subtype (LinearMap.ker (A τ).toLinearMap)) ∘ hbτ) = fun i => v i τ :=
          funext hv_eq
        rwa [hfun] at hli
      · let z' : operatorKernel (A τ) := ⟨z, hz⟩
        refine ⟨fun i => hbτ.repr z' i, ?_⟩
        have hval := congrArg Subtype.val (hbτ.sum_repr z')
        simp only [Submodule.coe_sum, SetLike.val_smul, hv_eq] at hval
        exact hval.symm
    have hG_det_ne : ∀ τ ∈ U, (G τ).det ≠ 0 := fun τ hτ hdet => by
      obtain ⟨c, hc_ne, hc_zero⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr hdet
      let u : E := ∑ j : Fin d, c j • v j τ
      have hu_zero : inn τ u u = 0 := by
        have h1 : ∀ i : Fin d, inn τ (v i τ) u = 0 := fun i => by
          simp only [u, map_sum, _root_.map_smul, smul_eq_mul]
          have hi := congrFun hc_zero i
          simp only [Matrix.mulVec, dotProduct, Pi.zero_apply, G, Matrix.of_apply] at hi
          calc ∑ j : Fin d, c j * inn τ (v i τ) (v j τ)
              = ∑ j : Fin d, inn τ (v i τ) (v j τ) * c j :=
                Finset.sum_congr rfl fun j _ => mul_comm _ _
            _ = 0 := hi
        have h2 : inn τ u u = ∑ i : Fin d, c i * inn τ (v i τ) u := by
          change inn τ (∑ i : Fin d, c i • v i τ) u = _
          simp only [map_sum, _root_.map_smul, ContinuousLinearMap.coe_sum', Finset.sum_apply,
            ContinuousLinearMap.smul_apply, smul_eq_mul]
        rw [h2]; exact Finset.sum_eq_zero fun i _ => by rw [h1 i, mul_zero]
      have hu : ∑ j : Fin d, c j • v j τ = 0 := (hinn_pos τ u).mp hu_zero
      exact hc_ne (funext (Fintype.linearIndependent_iff.mp (hv_basis τ hτ).1 c hu))
    have hG_inv_entry_cont : ∀ i j : Fin d, ContinuousOn (fun τ => (G τ)⁻¹ i j) U := fun i j => by
      have hdet_cont : ContinuousOn (fun τ => (G τ).det) U := by
        have hdet_eq : (fun τ => (G τ).det) = fun τ =>
            ∑ π : Equiv.Perm (Fin d), (Equiv.Perm.sign π : ℝ) * ∏ a : Fin d, G τ (π a) a := by
          funext τ; rw [Matrix.det_apply]
          refine Finset.sum_congr rfl fun π _ => by rw [Units.smul_def, zsmul_eq_mul]
        rw [hdet_eq]
        exact continuousOn_finset_sum _ fun π _ =>
          continuousOn_const.mul (continuousOn_finset_prod _ fun a _ => hG_entry_cont (π a) a)
      have hadj_cont : ContinuousOn (fun τ => (G τ).adjugate i j) U := by
        have hadj_eq : (fun τ => (G τ).adjugate i j) = fun τ =>
            ∑ π : Equiv.Perm (Fin d), (Equiv.Perm.sign π : ℝ) *
              ∏ b : Fin d, if π b = j then (if b = i then 1 else 0) else G τ (π b) b := by
          funext τ; rw [Matrix.adjugate_apply, Matrix.det_apply]
          refine Finset.sum_congr rfl fun π _ => ?_
          rw [Units.smul_def, zsmul_eq_mul]; congr 1
          refine Finset.prod_congr rfl fun b _ => ?_
          by_cases hbj : π b = j
          · simp only [hbj, ↓reduceIte, Matrix.updateRow_self, Pi.single_apply]
          · simp only [hbj, ↓reduceIte, Matrix.updateRow_ne hbj]
        rw [hadj_eq]
        refine continuousOn_finset_sum _ fun π _ =>
          continuousOn_const.mul (continuousOn_finset_prod _ fun b _ => ?_)
        by_cases hbj : π b = j
        · simp only [hbj, ↓reduceIte]; exact continuousOn_const
        · simp only [hbj, ↓reduceIte]; exact hG_entry_cont (π b) b
      refine ((hdet_cont.inv₀ hG_det_ne).mul hadj_cont).congr fun τ _ => ?_
      simp only [Matrix.inv_def, Matrix.smul_apply, smul_eq_mul, Ring.inverse_eq_inv']
    let Ψloc : unitInterval → (K →L[ℝ] E) := fun τ =>
      ∑ i : Fin d, ∑ j : Fin d,
        (((G τ)⁻¹ i j) • ((inn τ (v j τ)).comp (Gmap τ))).smulRight (v i τ)
    have hΨloc_cont : ContinuousOn Ψloc U := by
      refine continuousOn_finset_sum _ fun i _ => continuousOn_finset_sum _ fun j _ => ?_
      have hclm : ContinuousOn (fun τ => (inn τ (v j τ)).comp (Gmap τ)) U :=
        (hinn_cont.continuousOn.clm_apply (hv_cont j)).clm_comp hGmap_cont.continuousOn
      have hsm : ContinuousOn (fun τ =>
          ((G τ)⁻¹ i j) • ((inn τ (v j τ)).comp (Gmap τ))) U :=
        (hG_inv_entry_cont i j).smul hclm
      have hsr : Continuous (fun p : (K →L[ℝ] ℝ) × E => p.1.smulRight p.2) :=
        (ContinuousLinearMap.smulRightL ℝ K E).continuous₂
      exact hsr.comp_continuousOn (hsm.prod (hv_cont i))
    have heq : ∀ τ ∈ U, (P τ).comp (Gmap τ) = Ψloc τ := fun τ hτ => by
      have hdet : IsUnit (G τ).det := isUnit_iff_ne_zero.mpr (hG_det_ne τ hτ)
      ext x
      let w : E := Gmap τ x
      let q : E := Ψloc τ x
      have hq_eq : q = ∑ i : Fin d, (∑ j : Fin d, (G τ)⁻¹ i j * inn τ w (v j τ)) • v i τ := by
        simp only [q, Ψloc, ContinuousLinearMap.coe_sum', Finset.sum_apply,
          ContinuousLinearMap.smulRight_apply, ContinuousLinearMap.smul_apply,
          ContinuousLinearMap.comp_apply, smul_eq_mul]
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [Finset.sum_smul]
        refine Finset.sum_congr rfl fun j _ => by rw [hinn_symm τ (v j τ) w]
      have hq_mem : A τ q = 0 := by
        rw [hq_eq, map_sum]
        exact Finset.sum_eq_zero fun i _ => by rw [_root_.map_smul, hv_ker τ hτ i, smul_zero]
      have hq_ortho : ∀ z : E, A τ z = 0 → inn τ (w - q) z = 0 := by
        have hq_basis : ∀ l : Fin d, inn τ (w - q) (v l τ) = 0 := fun l => by
          rw [map_sub, ContinuousLinearMap.sub_apply]
          have hql : inn τ q (v l τ) = inn τ w (v l τ) := by
            rw [hq_eq]
            simp only [map_sum, _root_.map_smul, ContinuousLinearMap.coe_sum', Finset.sum_apply,
              ContinuousLinearMap.smul_apply, smul_eq_mul]
            have hswap :
                (∑ i : Fin d, (∑ j : Fin d, (G τ)⁻¹ i j * inn τ w (v j τ)) * inn τ (v i τ) (v l τ)) =
                ∑ j : Fin d, (∑ i : Fin d, inn τ (v l τ) (v i τ) * (G τ)⁻¹ i j) * inn τ w (v j τ) := by
              simp_rw [Finset.sum_mul]; rw [Finset.sum_comm]
              refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun i _ => ?_
              rw [hinn_symm τ (v l τ) (v i τ)]; ring
            rw [hswap]
            have hmul : ∀ j : Fin d, (∑ i : Fin d, inn τ (v l τ) (v i τ) * (G τ)⁻¹ i j) =
                if l = j then 1 else 0 := fun j => by
              have hGinv : (G τ * (G τ)⁻¹) l j = (1 : Matrix (Fin d) (Fin d) ℝ) l j := by
                rw [Matrix.mul_nonsing_inv (G τ) hdet]
              simpa only [Matrix.mul_apply, G, Matrix.of_apply, Matrix.one_apply] using hGinv
            simp only [hmul, ite_mul, one_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte]
          rw [hql, sub_self]
        intro z hz
        obtain ⟨c, rfl⟩ := (hv_basis τ hτ).2 z hz
        simp only [map_sum, _root_.map_smul, smul_eq_mul]
        exact Finset.sum_eq_zero fun l _ => by rw [hq_basis l, mul_zero]
      have hdiff_ker : A τ (P τ w - q) = 0 := by rw [map_sub, hP_mem τ w, hq_mem, sub_self]
      have hdiff_zero : inn τ (P τ w - q) (P τ w - q) = 0 := by
        have hsub : (w - q) - (w - P τ w) = P τ w - q := by abel
        calc inn τ (P τ w - q) (P τ w - q)
            = inn τ ((w - q) - (w - P τ w)) (P τ w - q) := by rw [hsub]
          _ = inn τ (w - q) (P τ w - q) - inn τ (w - P τ w) (P τ w - q) := by
              rw [map_sub (inn τ), ContinuousLinearMap.sub_apply]
          _ = 0 := by rw [hq_ortho _ hdiff_ker, hP_ortho τ w _ hdiff_ker, sub_self]
      exact sub_eq_zero.mp ((hinn_pos τ (P τ w - q)).mp hdiff_zero)
    refine ⟨(hΨloc_cont.continuousAt (hU_open.mem_nhds hτ₀U)).congr ?_,
      ⟨U, hU_open, hτ₀U, hfin_U⟩⟩
    filter_upwards [hU_open.mem_nhds hτ₀U] with τ hτ
    exact (heq τ hτ).symm
  have hcont : Continuous (fun τ : unitInterval => (P τ).comp (Gmap τ)) :=
    continuous_iff_continuousAt.mpr fun τ₀ => (hlocal τ₀).1
  -- Constancy of `finrank` on connected `unitInterval`
  have hfin_const : ∀ τ : unitInterval,
      Module.finrank ℝ (operatorKernel (A τ)) = Module.finrank ℝ (operatorKernel (A 0)) := by
    let S : Set unitInterval := {τ | Module.finrank ℝ (operatorKernel (A τ)) =
      Module.finrank ℝ (operatorKernel (A 0))}
    have hS_open : IsOpen S := by
      rw [isOpen_iff_forall_mem_open]
      intro τ₀ hτ₀
      obtain ⟨U, hUo, hτ₀U, hU⟩ := (hlocal τ₀).2
      exact ⟨U, fun τ hτ => (hU τ hτ).trans hτ₀, hUo, hτ₀U⟩
    have hS_closed : IsClosed S := by
      rw [← isOpen_compl_iff, isOpen_iff_forall_mem_open]
      intro τ₀ hτ₀
      obtain ⟨U, hUo, hτ₀U, hU⟩ := (hlocal τ₀).2
      exact ⟨U, fun τ hτ heq => hτ₀ ((hU τ hτ).symm.trans heq), hUo, hτ₀U⟩
    have hS_eq : S = Set.univ :=
      isClopen_iff.mp ⟨hS_closed, hS_open⟩ |>.resolve_left
        (Set.nonempty_iff_ne_empty.mp ⟨0, rfl⟩)
    intro τ; have hmem : τ ∈ S := by rw [hS_eq]; exact Set.mem_univ τ
    exact hmem
  -- Pythagoras and best-approximation
  have hpyth : ∀ τ v, inn τ (P τ v) (P τ v) + inn τ (v - P τ v) (v - P τ v) = inn τ v v := fun τ v => by
    have h1 : inn τ (v - P τ v) (P τ v) = 0 := hP_ortho τ v (P τ v) (hP_mem τ v)
    have h2 : inn τ (P τ v) (v - P τ v) = 0 := by rw [hinn_symm, h1]
    have hsp : v = P τ v + (v - P τ v) := by abel
    conv_rhs => rw [hsp]
    simp only [map_add, ContinuousLinearMap.add_apply, h1, h2, add_zero, zero_add]
  have hmin : ∀ τ v z, A τ z = 0 → inn τ (v - P τ v) (v - P τ v) ≤ inn τ (v - z) (v - z) := fun τ v z hz => by
    have hd_ker : A τ (P τ v - z) = 0 := by rw [map_sub, hP_mem τ v, hz, sub_self]
    have h1 : inn τ (v - P τ v) (P τ v - z) = 0 := hP_ortho τ v _ hd_ker
    have h2 : inn τ (P τ v - z) (v - P τ v) = 0 := by rw [hinn_symm, h1]
    have hsp : v - z = (v - P τ v) + (P τ v - z) := by abel
    rw [hsp]
    simp only [map_add, ContinuousLinearMap.add_apply, h1, h2, add_zero, zero_add]
    linarith [hinn_nonneg τ (P τ v - z)]
  exact ⟨P, hP_mem, hP_ortho, hcont, hfin_const, hmin, hpyth⟩

end AbstractOrthoProj

section L2LowerAndDefect

variable {T : FloerTarget} {p q r : FloerEnd T} {k : ℕ} {δ : ℝ} {R₁ R₂ : ℕ}

private def boxM' (M : ℕ) : Set PlaneCoord :=
  {y : PlaneCoord | 0 ≤ y 0 ∧ y 0 < 1 ∧ -(M : ℝ) ≤ y 1 ∧ y 1 ≤ (M : ℝ)}

private def shiftedBox' (c : ℝ) (M : ℕ) : Set PlaneCoord :=
  {y : PlaneCoord | 0 ≤ y 0 ∧ y 0 < 1 ∧ -(M : ℝ) ≤ y 1 - c ∧ y 1 - c ≤ (M : ℝ)}

private theorem measurableSet_boxM' (M : ℕ) : MeasurableSet (boxM' M) :=
  (isClosed_le continuous_const (EuclideanSpace.proj (0 : Fin 2)).continuous).measurableSet.inter
    ((isOpen_lt (EuclideanSpace.proj (0 : Fin 2)).continuous continuous_const).measurableSet.inter
      ((isClosed_le continuous_const (EuclideanSpace.proj (1 : Fin 2)).continuous).measurableSet.inter
        (isClosed_le (EuclideanSpace.proj (1 : Fin 2)).continuous continuous_const).measurableSet))

private theorem measurableSet_shiftedBox' (c : ℝ) (M : ℕ) : MeasurableSet (shiftedBox' c M) :=
  (isClosed_le continuous_const (EuclideanSpace.proj (0 : Fin 2)).continuous).measurableSet.inter
    ((isOpen_lt (EuclideanSpace.proj (0 : Fin 2)).continuous continuous_const).measurableSet.inter
      ((isClosed_le continuous_const ((EuclideanSpace.proj (1 : Fin 2)).continuous.sub continuous_const)).measurableSet.inter
        (isClosed_le ((EuclideanSpace.proj (1 : Fin 2)).continuous.sub continuous_const) continuous_const).measurableSet))

private theorem shiftedBox'_subset_fundStrip (c : ℝ) (M : ℕ) : shiftedBox' c M ⊆ fundStrip :=
  fun _ hy => ⟨hy.1, hy.2.1⟩

private theorem boxM'_subset_fundStrip (M : ℕ) : boxM' M ⊆ fundStrip :=
  fun _ hy => ⟨hy.1, hy.2.1⟩

private theorem tendsto_integral_boxM'_compl {f : PlaneCoord → ℝ}
    (hf : IntegrableOn f fundStrip volume) :
    Tendsto (fun M : ℕ => ∫ y in fundStrip \ boxM' M, f y) atTop (𝓝 0) := by
  have h0 : (0 : ℝ) = ∫ _ in fundStrip, (0 : ℝ) := by simp
  have hdom : Tendsto (fun M : ℕ => ∫ y in fundStrip, (fundStrip \ boxM' M).indicator f y)
      atTop (𝓝 0) := by
    rw [h0]
    refine tendsto_integral_filter_of_dominated_convergence (fun y => ‖f y‖) ?_ ?_ hf.norm ?_
    · exact Eventually.of_forall fun M =>
        hf.aestronglyMeasurable.indicator (measurableSet_fundStrip.diff (measurableSet_boxM' M))
    · exact Eventually.of_forall fun M => Eventually.of_forall fun y => by
        by_cases hy : y ∈ fundStrip \ boxM' M
        · simp only [Set.indicator_of_mem hy, le_refl]
        · simp only [Set.indicator_of_not_mem hy, norm_zero, norm_nonneg]
    · refine Eventually.of_forall fun y => ?_
      refine tendsto_atTop_of_eventually_const (i₀ := Nat.ceil |y 1| + 1) fun M hM => ?_
      have hnot : y ∉ fundStrip \ boxM' M := fun hy => by
        have hM' : |y 1| ≤ (M : ℝ) :=
          (Nat.le_ceil |y 1|).trans (Nat.cast_le.mpr (by omega))
        exact hy.2 ⟨hy.1.1, hy.1.2, (abs_le.mp hM').1, (abs_le.mp hM').2⟩
      exact Set.indicator_of_not_mem hnot f
  refine hdom.congr fun M => ?_
  rw [MeasureTheory.integral_indicator (measurableSet_fundStrip.diff (measurableSet_boxM' M)),
    Measure.restrict_restrict (measurableSet_fundStrip.diff (measurableSet_boxM' M)),
    Set.inter_eq_left.mpr Set.diff_subset]

private theorem exists_piece_l2Inner_clm
    {p' q' : FloerEnd T} {R₀ : ℕ}
    {m : FloerModelledDatum T p' q' k δ} {C : FloerCompactStabilization m}
    {A_l : FloerTube p'} {A_r : FloerTube q'}
    (P : AdaptedPiece m C R₀ A_l A_r) :
    ∃ B : P.W →L[ℝ] P.W →L[ℝ] ℝ,
      (∀ u v ξ ζ, P.ms.rel u ξ → P.ms.rel v ζ →
        IntegrableOn (fun y => m.stage.includeData.1.raw.floerMetric (y 1)
          (floerPoint m.stage.map y) (ξ y) (ζ y)) fundStrip volume ∧
        B u v = ∫ y in fundStrip, m.stage.includeData.1.raw.floerMetric (y 1)
          (floerPoint m.stage.map y) (ξ y) (ζ y)) ∧
      (∀ u, 0 ≤ B u u) ∧ (∀ u, B u u = 0 ↔ u = 0) := by
  let B_lin : P.W →ₗ[ℝ] P.W →ₗ[ℝ] ℝ :=
    { toFun := fun u =>
        { toFun := fun v => HoferGluing.Preglue.l2InnerVal m (P.eW.symm u) (P.eW.symm v)
          map_add' := fun v₁ v₂ => by
            simp only [map_add]
            exact (HoferGluing.Preglue.l2Inner m ⟨P.eW.symm u, Submodule.mem_top⟩).map_add
              ⟨P.eW.symm v₁, Submodule.mem_top⟩ ⟨P.eW.symm v₂, Submodule.mem_top⟩
          map_smul' := fun r v => by
            simp only [_root_.map_smul, RingHom.id_apply]
            exact (HoferGluing.Preglue.l2Inner m ⟨P.eW.symm u, Submodule.mem_top⟩).map_smul r
              ⟨P.eW.symm v, Submodule.mem_top⟩ }
      map_add' := fun u₁ u₂ => by
        ext v; simp only [LinearMap.coe_mk, AddHom.coe_mk, LinearMap.add_apply, map_add]
        exact congrArg (fun L => L ⟨P.eW.symm v, Submodule.mem_top⟩)
          ((HoferGluing.Preglue.l2Inner m).map_add
            ⟨P.eW.symm u₁, Submodule.mem_top⟩ ⟨P.eW.symm u₂, Submodule.mem_top⟩)
      map_smul' := fun r u => by
        ext v; simp only [LinearMap.coe_mk, AddHom.coe_mk, LinearMap.smul_apply,
          RingHom.id_apply, _root_.map_smul]
        exact congrArg (fun L => L ⟨P.eW.symm v, Submodule.mem_top⟩)
          ((HoferGluing.Preglue.l2Inner m).map_smul r ⟨P.eW.symm u, Submodule.mem_top⟩) }
  have hrep : ∀ u v ξ ζ, P.ms.rel u ξ → P.ms.rel v ζ →
      IntegrableOn (fun y => m.stage.includeData.1.raw.floerMetric (y 1)
        (floerPoint m.stage.map y) (ξ y) (ζ y)) fundStrip volume ∧
      B_lin u v = ∫ y in fundStrip, m.stage.includeData.1.raw.floerMetric (y 1)
        (floerPoint m.stage.map y) (ξ y) (ζ y) := fun u v ξ ζ hξ hζ => by
    obtain ⟨ξ', hξ'⟩ := m.src.isRealization.exists_rep (P.eW.symm u)
    obtain ⟨ζ', hζ'⟩ := m.src.isRealization.exists_rep (P.eW.symm v)
    have hξr : P.ms.rel u ξ' := by
      have := P.eW_comp _ _ hξ'; rwa [ContinuousLinearEquiv.apply_symm_apply] at this
    have hζr : P.ms.rel v ζ' := by
      have := P.eW_comp _ _ hζ'; rwa [ContinuousLinearEquiv.apply_symm_apply] at this
    have hae1 := sourceModel_rel_ae_eq P.ms hξ hξr
    have hae2 := sourceModel_rel_ae_eq P.ms hζ hζr
    have hint := HoferGluing.Preglue.floerMetric_integrableOn m _ _ ξ' ζ' hξ' hζ'
    have heq_int := HoferGluing.Preglue.l2InnerVal_eq m _ _ ξ' ζ' hξ' hζ'
    refine ⟨hint.congr_fun_ae (by filter_upwards [ae_restrict_of_ae hae1, ae_restrict_of_ae hae2] with y h1 h2; simp only [h1, h2]), ?_⟩
    change HoferGluing.Preglue.l2InnerVal m (P.eW.symm u) (P.eW.symm v) = _
    rw [heq_int]
    refine setIntegral_congr_ae measurableSet_fundStrip ?_
    filter_upwards [hae1, hae2] with y h1 h2 _; simp only [h1, h2]
  have hbd : ∀ u v : P.W, |B_lin u v| ≤ P.C_L2 * ‖u‖ * ‖v‖ := fun u v => by
    have hsymm : ∀ a b : P.W, B_lin a b = B_lin b a := fun a b =>
      HoferGluing.Preglue.l2Inner_symm m ⟨P.eW.symm a, Submodule.mem_top⟩ ⟨P.eW.symm b, Submodule.mem_top⟩
    have hnn : ∀ a : P.W, 0 ≤ B_lin a a := fun a =>
      HoferGluing.Preglue.l2Inner_nonneg m ⟨P.eW.symm a, Submodule.mem_top⟩
    have hdiag : ∀ a : P.W, B_lin a a ≤ P.C_L2 * ‖a‖ ^ 2 := fun a => by
      obtain ⟨ξ, hξ⟩ := P.ms.isRealization.exists_rep a
      rw [(hrep a a ξ ξ hξ hξ).2]; exact P.l2_le a ξ hξ
    have hcs : (B_lin u v) ^ 2 ≤ B_lin u u * B_lin v v := by
      by_cases hvv : B_lin v v = 0
      · have hv0 : P.eW.symm v = 0 :=
          congrArg Subtype.val ((HoferGluing.Preglue.l2Inner_pos m ⟨P.eW.symm v, Submodule.mem_top⟩).mp hvv)
        have hv' : v = 0 := by have := congrArg P.eW hv0; simpa using this
        subst hv'; simp
      · have hvv_pos : 0 < B_lin v v := lt_of_le_of_ne (hnn v) (Ne.symm hvv)
        have hq := hnn (B_lin v v • u - B_lin u v • v)
        simp only [map_sub, _root_.map_smul, LinearMap.sub_apply, LinearMap.smul_apply,
          smul_eq_mul, hsymm v u] at hq
        nlinarith
    have hsq : (B_lin u v) ^ 2 ≤ (P.C_L2 * ‖u‖ * ‖v‖) ^ 2 := by
      calc (B_lin u v) ^ 2 ≤ B_lin u u * B_lin v v := hcs
        _ ≤ (P.C_L2 * ‖u‖ ^ 2) * (P.C_L2 * ‖v‖ ^ 2) :=
            mul_le_mul (hdiag u) (hdiag v) (hnn v) (mul_nonneg P.C_L2_nonneg (sq_nonneg _))
        _ = (P.C_L2 * ‖u‖ * ‖v‖) ^ 2 := by ring
    have hrhs_nn : 0 ≤ P.C_L2 * ‖u‖ * ‖v‖ := mul_nonneg (mul_nonneg P.C_L2_nonneg (norm_nonneg _)) (norm_nonneg _)
    exact abs_le_of_sq_le_sq hsq hrhs_nn
  let B : P.W →L[ℝ] P.W →L[ℝ] ℝ :=
    LinearMap.mkContinuous₂ B_lin P.C_L2 fun u v => by
      simpa only [Real.norm_eq_abs] using hbd u v
  refine ⟨B, hrep, fun u => HoferGluing.Preglue.l2Inner_nonneg m ⟨P.eW.symm u, Submodule.mem_top⟩, fun u => ?_⟩
  change HoferGluing.Preglue.l2Inner m ⟨P.eW.symm u, Submodule.mem_top⟩ ⟨P.eW.symm u, Submodule.mem_top⟩ = 0 ↔ u = 0
  rw [HoferGluing.Preglue.l2Inner_pos m ⟨P.eW.symm u, Submodule.mem_top⟩]
  constructor
  · intro h; have h' : P.eW.symm u = 0 := congrArg Subtype.val h
    have := congrArg P.eW h'; simpa using this
  · rintro rfl; ext; simp

/-- Uniform `L²` lower bound on a continuous family of kernel embeddings `(vK₁ τ, vK₂ τ)` over
`unitInterval`, with constants `c₀ > 0` and box radius `M : ℕ` independent of `L` and `τ`. -/
theorem exists_twoPiece_l2_lower
    {R₀ : ℕ} {m₁₀ : FloerModelledDatum T p q k δ} {m₂₀ : FloerModelledDatum T q r k δ}
    {C₁₀ : FloerCompactStabilization m₁₀} {C₂₀ : FloerCompactStabilization m₂₀}
    {A_p : FloerTube p} {A_q : FloerTube q} {A_r : FloerTube r}
    (P₁ : AdaptedPiece m₁₀ C₁₀ R₀ A_p A_q)
    (P₂ : AdaptedPiece m₂₀ C₂₀ R₀ A_q A_r)
    (I₀ : AuxInnerProduct (C₁₀.n + C₂₀.n))
    {M_met : ℝ} (hM_met : 1 ≤ M_met)
    {K₁₀ K₂₀ : Type} [NormedAddCommGroup K₁₀] [NormedSpace ℝ K₁₀] [FiniteDimensional ℝ K₁₀]
    [NormedAddCommGroup K₂₀] [NormedSpace ℝ K₂₀] [FiniteDimensional ℝ K₂₀]
    (vK₁ : unitInterval → K₁₀ →L[ℝ] Aux C₁₀.n × P₁.W) (hvK₁_cont : Continuous vK₁)
    (hvK₁_inj : ∀ τ, Function.Injective (vK₁ τ))
    (vK₂ : unitInterval → K₂₀ →L[ℝ] Aux C₂₀.n × P₂.W) (hvK₂_cont : Continuous vK₂)
    (hvK₂_inj : ∀ τ, Function.Injective (vK₂ τ)) :
    ∃ (c₀ : ℝ) (M : ℕ), 0 < c₀ ∧
      ∀ (τ : unitInterval) (z : K₁₀ × K₂₀) (ξ₁ ξ₂ : PlaneCoord → T.E),
        P₁.ms.rel (vK₁ τ z.1).2 ξ₁ → P₂.ms.rel (vK₂ τ z.2).2 ξ₂ →
        c₀ * ‖z‖ ^ 2 ≤
          I₀.inner (auxJoinEquiv C₁₀.n C₂₀.n ((vK₁ τ z.1).1, (vK₂ τ z.2).1))
            (auxJoinEquiv C₁₀.n C₂₀.n ((vK₁ τ z.1).1, (vK₂ τ z.2).1)) +
          (1 / M_met) *
            ((∫ y in boxM' M, m₁₀.stage.includeData.1.raw.floerMetric (y 1)
                (floerPoint m₁₀.stage.map y) (ξ₁ y) (ξ₁ y)) +
             (∫ y in boxM' M, m₂₀.stage.includeData.1.raw.floerMetric (y 1)
                (floerPoint m₂₀.stage.map y) (ξ₂ y) (ξ₂ y))) := by
  by_cases hsub : Subsingleton (K₁₀ × K₂₀)
  · refine ⟨1, 0, one_pos, fun τ z ξ₁ ξ₂ _ _ => ?_⟩
    have hz : z = 0 := Subsingleton.elim z 0
    subst hz; simp only [norm_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, mul_zero]
    have h1 := I₀.nonneg (auxJoinEquiv C₁₀.n C₂₀.n ((vK₁ τ 0).1, (vK₂ τ 0).1))
    have h2 : 0 ≤ ∫ y in boxM' 0, m₁₀.stage.includeData.1.raw.floerMetric (y 1)
        (floerPoint m₁₀.stage.map y) (ξ₁ y) (ξ₁ y) :=
      integral_nonneg fun y => floerMetric_nonneg' _ _ _ _
    have h3 : 0 ≤ ∫ y in boxM' 0, m₂₀.stage.includeData.1.raw.floerMetric (y 1)
        (floerPoint m₂₀.stage.map y) (ξ₂ y) (ξ₂ y) :=
      integral_nonneg fun y => floerMetric_nonneg' _ _ _ _
    have hMpos : 0 < M_met := by linarith
    positivity
  -- Continuous positive-definite `L²` inner products on `P₁.W` and `P₂.W` at `τ = 0`
  obtain ⟨B₁, hB₁_rep, hB₁_nn, hB₁_pos⟩ := exists_piece_l2Inner_clm P₁
  obtain ⟨B₂, hB₂_rep, hB₂_nn, hB₂_pos⟩ := exists_piece_l2Inner_clm P₂
  haveI : T2Space (Aux (C₁₀.n + C₂₀.n)) := ortho_t2 _
  haveI : T2Space (Aux C₁₀.n × Aux C₂₀.n) := ortho_t2 _
  -- Continuous positive quadratic form `Q₀(τ, z)` on `[0, 1] × (K₁₀ × K₂₀)`
  let BI : Aux (C₁₀.n + C₂₀.n) →L[ℝ] Aux (C₁₀.n + C₂₀.n) →L[ℝ] ℝ :=
    LinearMap.toContinuousLinearMap
      { toFun := fun a => LinearMap.toContinuousLinearMap (I₀.inner a)
        map_add' := fun a b => by ext c; simp [map_add]
        map_smul' := fun r a => by ext c; simp [_root_.map_smul] }
  let eJ : (Aux C₁₀.n × Aux C₂₀.n) →L[ℝ] Aux (C₁₀.n + C₂₀.n) :=
    LinearMap.toContinuousLinearMap (auxJoinEquiv C₁₀.n C₂₀.n).toLinearMap
  let aOf : unitInterval × (K₁₀ × K₂₀) → Aux (C₁₀.n + C₂₀.n) :=
    fun p => eJ ((vK₁ p.1 p.2.1).1, (vK₂ p.1 p.2.2).1)
  let w₁Of : unitInterval × (K₁₀ × K₂₀) → P₁.W := fun p => (vK₁ p.1 p.2.1).2
  let w₂Of : unitInterval × (K₁₀ × K₂₀) → P₂.W := fun p => (vK₂ p.1 p.2.2).2
  have hv1_cont : Continuous (fun p : unitInterval × (K₁₀ × K₂₀) => vK₁ p.1 p.2.1) :=
    (hvK₁_cont.comp continuous_fst).clm_apply (continuous_fst.comp continuous_snd)
  have hv2_cont : Continuous (fun p : unitInterval × (K₁₀ × K₂₀) => vK₂ p.1 p.2.2) :=
    (hvK₂_cont.comp continuous_fst).clm_apply (continuous_snd.comp continuous_snd)
  have ha_cont : Continuous aOf :=
    eJ.continuous.comp ((continuous_fst.comp hv1_cont).prod_mk (continuous_fst.comp hv2_cont))
  have hw₁_cont : Continuous w₁Of := continuous_snd.comp hv1_cont
  have hw₂_cont : Continuous w₂Of := continuous_snd.comp hv2_cont
  let Q₀ : unitInterval × (K₁₀ × K₂₀) → ℝ := fun p =>
    BI (aOf p) (aOf p) + (1 / M_met) * (B₁ (w₁Of p) (w₁Of p) + B₂ (w₂Of p) (w₂Of p))
  have hQ₀_cont : Continuous Q₀ :=
    ((BI.continuous.comp ha_cont).clm_apply ha_cont).add
      (continuous_const.mul
        (((B₁.continuous.comp hw₁_cont).clm_apply hw₁_cont).add
          ((B₂.continuous.comp hw₂_cont).clm_apply hw₂_cont)))
  have hBI_eq : ∀ a : Aux (C₁₀.n + C₂₀.n), BI a a = I₀.inner a a := fun _ => rfl
  have heJ_eq : ∀ x : Aux C₁₀.n × Aux C₂₀.n, eJ x = auxJoinEquiv C₁₀.n C₂₀.n x := fun _ => rfl
  have hQ₀_pos : ∀ p : unitInterval × (K₁₀ × K₂₀), p.2 ≠ 0 → 0 < Q₀ p := fun p hp => by
    have h1 := I₀.nonneg (aOf p)
    have h2 := hB₁_nn (w₁Of p)
    have h3 := hB₂_nn (w₂Of p)
    have hMpos : 0 < M_met := by linarith
    have hnn : 0 ≤ Q₀ p := by
      dsimp only [Q₀]; rw [hBI_eq]; exact add_nonneg h1 (mul_nonneg (by positivity) (add_nonneg h2 h3))
    refine lt_of_le_of_ne hnn fun h0 => hp ?_
    have h0_eq : I₀.inner (aOf p) (aOf p) + (1 / M_met) * (B₁ (w₁Of p) (w₁Of p) + B₂ (w₂Of p) (w₂Of p)) = 0 := by
      dsimp only [Q₀] at h0; rw [hBI_eq] at h0; exact h0.symm
    have h0' : I₀.inner (aOf p) (aOf p) = 0 ∧ B₁ (w₁Of p) (w₁Of p) = 0 ∧ B₂ (w₂Of p) (w₂Of p) = 0 := by
      have h10 : I₀.inner (aOf p) (aOf p) = 0 := by
        have : 0 ≤ (1 / M_met) * (B₁ (w₁Of p) (w₁Of p) + B₂ (w₂Of p) (w₂Of p)) :=
          mul_nonneg (by positivity) (add_nonneg h2 h3)
        linarith
      have h23 : B₁ (w₁Of p) (w₁Of p) + B₂ (w₂Of p) (w₂Of p) = 0 := by
        have : (1 / M_met) * (B₁ (w₁Of p) (w₁Of p) + B₂ (w₂Of p) (w₂Of p)) = 0 := by linarith
        exact (mul_eq_zero.mp this).resolve_left (by positivity)
      exact ⟨h10, by linarith, by linarith⟩
    have ha0 : aOf p = 0 := (I₀.pos (aOf p)).mp h0'.1
    have ha_pair : ((vK₁ p.1 p.2.1).1, (vK₂ p.1 p.2.2).1) = 0 :=
      (auxJoinEquiv C₁₀.n C₂₀.n).injective (by simpa [aOf, eJ] using ha0)
    have hw1_0 : w₁Of p = 0 := (hB₁_pos _).mp h0'.2.1
    have hw2_0 : w₂Of p = 0 := (hB₂_pos _).mp h0'.2.2
    have hvk1 : vK₁ p.1 p.2.1 = 0 := Prod.ext (show (vK₁ p.1 p.2.1).1 = 0 from congrArg Prod.fst ha_pair) hw1_0
    have hvk2 : vK₂ p.1 p.2.2 = 0 := Prod.ext (show (vK₂ p.1 p.2.2).1 = 0 from congrArg Prod.snd ha_pair) hw2_0
    exact Prod.ext (hvK₁_inj p.1 (hvk1.trans (map_zero _).symm)) (hvK₂_inj p.1 (hvk2.trans (map_zero _).symm))
  -- Compact unit sphere `S` in `K₁₀ × K₂₀`
  let S : Set (K₁₀ × K₂₀) := Metric.sphere (0 : K₁₀ × K₂₀) 1
  have hS_comp : IsCompact S := isCompact_sphere (0 : K₁₀ × K₂₀) 1
  have hS_non : S.Nonempty := by
    obtain ⟨z, hz⟩ : ∃ z : K₁₀ × K₂₀, z ≠ 0 := by
      by_contra hall; push_neg at hall
      exact hsub ⟨fun a b => by rw [hall a, hall b]⟩
    refine ⟨(‖z‖⁻¹) • z, ?_⟩
    simp [S, norm_smul, inv_mul_cancel₀ (norm_ne_zero_iff.mpr hz)]
  let KS : Set (unitInterval × (K₁₀ × K₂₀)) := Set.univ ×ˢ S
  have hKS_comp : IsCompact KS := isCompact_univ.prod hS_comp
  have hKS_non : KS.Nonempty := ⟨(0, hS_non.some), mem_univ 0, hS_non.some_mem⟩
  obtain ⟨p_min, hp_min, hmin⟩ := hKS_comp.exists_isMinOn hKS_non hQ₀_cont.continuousOn
  have hQmin_pos : 0 < Q₀ p_min := hQ₀_pos p_min (by
    have hnorm1 : ‖p_min.2‖ = 1 := by simpa [S] using hp_min.2
    exact norm_ne_zero_iff.mp (by linarith))
  let c₀ : ℝ := Q₀ p_min / 2
  have hc₀_pos : 0 < c₀ := half_pos hQmin_pos
  -- Uniform box-tail smallness on `KS` via finite cover + `P₁.C_L2, P₂.C_L2` continuity!
  let tailVal : ℕ → unitInterval × (K₁₀ × K₂₀) → ℝ := fun M p =>
    let ξ₁ := Classical.choose (P₁.ms.isRealization.exists_rep (w₁Of p))
    let ξ₂ := Classical.choose (P₂.ms.isRealization.exists_rep (w₂Of p))
    (∫ y in fundStrip \ boxM' M, m₁₀.stage.includeData.1.raw.floerMetric (y 1)
        (floerPoint m₁₀.stage.map y) (ξ₁ y) (ξ₁ y)) +
    (∫ y in fundStrip \ boxM' M, m₂₀.stage.includeData.1.raw.floerMetric (y 1)
        (floerPoint m₂₀.stage.map y) (ξ₂ y) (ξ₂ y))
  have htail_eq : ∀ (M : ℕ) (p : unitInterval × (K₁₀ × K₂₀)) (ξ₁ ξ₂ : PlaneCoord → T.E),
      P₁.ms.rel (w₁Of p) ξ₁ → P₂.ms.rel (w₂Of p) ξ₂ →
      tailVal M p =
        (∫ y in fundStrip \ boxM' M, m₁₀.stage.includeData.1.raw.floerMetric (y 1)
            (floerPoint m₁₀.stage.map y) (ξ₁ y) (ξ₁ y)) +
        (∫ y in fundStrip \ boxM' M, m₂₀.stage.includeData.1.raw.floerMetric (y 1)
            (floerPoint m₂₀.stage.map y) (ξ₂ y) (ξ₂ y)) := fun M p ξ₁ ξ₂ hξ₁ hξ₂ => by
    have h1 := sourceModel_rel_ae_eq P₁.ms (Classical.choose_spec (P₁.ms.isRealization.exists_rep (w₁Of p))) hξ₁
    have h2 := sourceModel_rel_ae_eq P₂.ms (Classical.choose_spec (P₂.ms.isRealization.exists_rep (w₂Of p))) hξ₂
    dsimp only [tailVal]
    congr 1
    · refine setIntegral_congr_ae (measurableSet_fundStrip.diff (measurableSet_boxM' M)) ?_
      filter_upwards [h1] with y hy _; simp only [hy]
    · refine setIntegral_congr_ae (measurableSet_fundStrip.diff (measurableSet_boxM' M)) ?_
      filter_upwards [h2] with y hy _; simp only [hy]
  -- Pointwise tail vanishes as `M → ∞`, and `tailVal M p` varies continuously (quadratic in `w₁Of, w₂Of`)
  have htail_near : ∀ p₀ ∈ KS, ∃ (M₀ : ℕ) (V : Set (unitInterval × (K₁₀ × K₂₀))),
      IsOpen V ∧ p₀ ∈ V ∧ ∀ p ∈ V, ∀ M ≥ M₀, tailVal M p < c₀ * M_met := by
    intro p₀ _
    let ξ₁₀ := Classical.choose (P₁.ms.isRealization.exists_rep (w₁Of p₀))
    let ξ₂₀ := Classical.choose (P₂.ms.isRealization.exists_rep (w₂Of p₀))
    have hξ₁₀ := Classical.choose_spec (P₁.ms.isRealization.exists_rep (w₁Of p₀))
    have hξ₂₀ := Classical.choose_spec (P₂.ms.isRealization.exists_rep (w₂Of p₀))
    have hint₁ := (hB₁_rep _ _ ξ₁₀ ξ₁₀ hξ₁₀ hξ₁₀).1
    have hint₂ := (hB₂_rep _ _ ξ₂₀ ξ₂₀ hξ₂₀ hξ₂₀).1
    have hlim : Tendsto (fun M : ℕ => tailVal M p₀) atTop (𝓝 0) := by
      have h1 := tendsto_integral_boxM'_compl hint₁
      have h2 := tendsto_integral_boxM'_compl hint₂
      simpa only [add_zero] using h1.add h2
    have htarget : 0 < c₀ * M_met / 4 := by
      have : 0 < M_met := by linarith
      positivity
    obtain ⟨M₀, hM₀⟩ := Filter.eventually_atTop.mp (hlim.eventually (gt_mem_nhds htarget))
    let r₁ : ℝ := Real.sqrt (c₀ * M_met / (8 * (P₁.C_L2 + 1)))
    let r₂ : ℝ := Real.sqrt (c₀ * M_met / (8 * (P₂.C_L2 + 1)))
    have hr₁_pos : 0 < r₁ := Real.sqrt_pos.mpr (by
      have : 0 < M_met := by linarith
      have : 0 ≤ P₁.C_L2 := P₁.C_L2_nonneg; positivity)
    have hr₂_pos : 0 < r₂ := Real.sqrt_pos.mpr (by
      have : 0 < M_met := by linarith
      have : 0 ≤ P₂.C_L2 := P₂.C_L2_nonneg; positivity)
    let V : Set (unitInterval × (K₁₀ × K₂₀)) :=
      {p | ‖w₁Of p - w₁Of p₀‖ < r₁ ∧ ‖w₂Of p - w₂Of p₀‖ < r₂}
    have hV_open : IsOpen V :=
      (isOpen_lt (hw₁_cont.sub continuous_const).norm continuous_const).inter
        (isOpen_lt (hw₂_cont.sub continuous_const).norm continuous_const)
    refine ⟨M₀, V, hV_open, ⟨by simp [hr₁_pos], by simp [hr₂_pos]⟩, fun p hp M hM => ?_⟩
    -- Use `g(v, v) ≤ 2 g(v₀, v₀) + 2 g(v - v₀, v - v₀)` on `fundStrip \ boxM' M`
    let ξ₁ := Classical.choose (P₁.ms.isRealization.exists_rep (w₁Of p))
    let ξ₂ := Classical.choose (P₂.ms.isRealization.exists_rep (w₂Of p))
    have hξ₁ := Classical.choose_spec (P₁.ms.isRealization.exists_rep (w₁Of p))
    have hξ₂ := Classical.choose_spec (P₂.ms.isRealization.exists_rep (w₂Of p))
    have hd₁_rel : P₁.ms.rel (w₁Of p - w₁Of p₀) (fun y => ξ₁ y - ξ₁₀ y) := by
      have h := P₁.ms.isRealization.rel_add _ _ _ _ hξ₁ (P₁.ms.isRealization.rel_smul (-1 : ℝ) _ _ hξ₁₀)
      simpa only [neg_one_smul, ← sub_eq_add_neg] using h
    have hd₂_rel : P₂.ms.rel (w₂Of p - w₂Of p₀) (fun y => ξ₂ y - ξ₂₀ y) := by
      have h := P₂.ms.isRealization.rel_add _ _ _ _ hξ₂ (P₂.ms.isRealization.rel_smul (-1 : ℝ) _ _ hξ₂₀)
      simpa only [neg_one_smul, ← sub_eq_add_neg] using h
    have hint_p1 := (hB₁_rep _ _ ξ₁ ξ₁ hξ₁ hξ₁).1.mono_set (Set.diff_subset (t := boxM' M))
    have hint_p2 := (hB₂_rep _ _ ξ₂ ξ₂ hξ₂ hξ₂).1.mono_set (Set.diff_subset (t := boxM' M))
    have hint_d1 := (hB₁_rep _ _ _ _ hd₁_rel hd₁_rel).1
    have hint_d2 := (hB₂_rep _ _ _ _ hd₂_rel hd₂_rel).1
    have h1_le : (∫ y in fundStrip \ boxM' M, m₁₀.stage.includeData.1.raw.floerMetric (y 1)
          (floerPoint m₁₀.stage.map y) (ξ₁ y) (ξ₁ y)) ≤
        2 * (∫ y in fundStrip \ boxM' M, m₁₀.stage.includeData.1.raw.floerMetric (y 1)
          (floerPoint m₁₀.stage.map y) (ξ₁₀ y) (ξ₁₀ y)) +
        2 * (P₁.C_L2 * ‖w₁Of p - w₁Of p₀‖ ^ 2) := by
      have hpt : ∀ y, m₁₀.stage.includeData.1.raw.floerMetric (y 1)
            (floerPoint m₁₀.stage.map y) (ξ₁ y) (ξ₁ y) ≤
          2 * m₁₀.stage.includeData.1.raw.floerMetric (y 1)
            (floerPoint m₁₀.stage.map y) (ξ₁₀ y) (ξ₁₀ y) +
          2 * m₁₀.stage.includeData.1.raw.floerMetric (y 1)
            (floerPoint m₁₀.stage.map y) (ξ₁ y - ξ₁₀ y) (ξ₁ y - ξ₁₀ y) := fun y => by
        have hsp : ξ₁ y = ξ₁₀ y + (ξ₁ y - ξ₁₀ y) := by abel
        conv_lhs => rw [hsp]
        exact HoferGluing.ChoiceIndep.Neck.floerMetric_add_sq_le _ _ _ _ _
      calc (∫ y in fundStrip \ boxM' M, m₁₀.stage.includeData.1.raw.floerMetric (y 1)
              (floerPoint m₁₀.stage.map y) (ξ₁ y) (ξ₁ y))
          ≤ ∫ y in fundStrip \ boxM' M,
              (2 * m₁₀.stage.includeData.1.raw.floerMetric (y 1) (floerPoint m₁₀.stage.map y) (ξ₁₀ y) (ξ₁₀ y) +
               2 * m₁₀.stage.includeData.1.raw.floerMetric (y 1) (floerPoint m₁₀.stage.map y) (ξ₁ y - ξ₁₀ y) (ξ₁ y - ξ₁₀ y)) :=
            integral_mono_ae hint_p1 (((hint₁.mono_set Set.diff_subset).const_mul 2).add
              ((hint_d1.mono_set Set.diff_subset).const_mul 2)) (Eventually.of_forall hpt)
        _ = 2 * (∫ y in fundStrip \ boxM' M, m₁₀.stage.includeData.1.raw.floerMetric (y 1)
              (floerPoint m₁₀.stage.map y) (ξ₁₀ y) (ξ₁₀ y)) +
            2 * (∫ y in fundStrip \ boxM' M, m₁₀.stage.includeData.1.raw.floerMetric (y 1)
              (floerPoint m₁₀.stage.map y) (ξ₁ y - ξ₁₀ y) (ξ₁ y - ξ₁₀ y)) := by
            rw [integral_add ((hint₁.mono_set Set.diff_subset).const_mul 2)
              ((hint_d1.mono_set Set.diff_subset).const_mul 2),
              MeasureTheory.integral_mul_left, MeasureTheory.integral_mul_left]
        _ ≤ 2 * (∫ y in fundStrip \ boxM' M, m₁₀.stage.includeData.1.raw.floerMetric (y 1)
              (floerPoint m₁₀.stage.map y) (ξ₁₀ y) (ξ₁₀ y)) +
            2 * (∫ y in fundStrip, m₁₀.stage.includeData.1.raw.floerMetric (y 1)
              (floerPoint m₁₀.stage.map y) (ξ₁ y - ξ₁₀ y) (ξ₁ y - ξ₁₀ y)) :=
            add_le_add le_rfl (mul_le_mul_of_nonneg_left
              (setIntegral_mono_set hint_d1 (Eventually.of_forall fun _ => floerMetric_nonneg' _ _ _ _)
                (Eventually.of_forall Set.diff_subset)) (by norm_num))
        _ ≤ _ := add_le_add le_rfl (mul_le_mul_of_nonneg_left (P₁.l2_le _ _ hd₁_rel) (by norm_num))
    have h2_le : (∫ y in fundStrip \ boxM' M, m₂₀.stage.includeData.1.raw.floerMetric (y 1)
          (floerPoint m₂₀.stage.map y) (ξ₂ y) (ξ₂ y)) ≤
        2 * (∫ y in fundStrip \ boxM' M, m₂₀.stage.includeData.1.raw.floerMetric (y 1)
          (floerPoint m₂₀.stage.map y) (ξ₂₀ y) (ξ₂₀ y)) +
        2 * (P₂.C_L2 * ‖w₂Of p - w₂Of p₀‖ ^ 2) := by
      have hpt : ∀ y, m₂₀.stage.includeData.1.raw.floerMetric (y 1)
            (floerPoint m₂₀.stage.map y) (ξ₂ y) (ξ₂ y) ≤
          2 * m₂₀.stage.includeData.1.raw.floerMetric (y 1)
            (floerPoint m₂₀.stage.map y) (ξ₂₀ y) (ξ₂₀ y) +
          2 * m₂₀.stage.includeData.1.raw.floerMetric (y 1)
            (floerPoint m₂₀.stage.map y) (ξ₂ y - ξ₂₀ y) (ξ₂ y - ξ₂₀ y) := fun y => by
        have hsp : ξ₂ y = ξ₂₀ y + (ξ₂ y - ξ₂₀ y) := by abel
        conv_lhs => rw [hsp]
        exact HoferGluing.ChoiceIndep.Neck.floerMetric_add_sq_le _ _ _ _ _
      calc (∫ y in fundStrip \ boxM' M, m₂₀.stage.includeData.1.raw.floerMetric (y 1)
              (floerPoint m₂₀.stage.map y) (ξ₂ y) (ξ₂ y))
          ≤ ∫ y in fundStrip \ boxM' M,
              (2 * m₂₀.stage.includeData.1.raw.floerMetric (y 1) (floerPoint m₂₀.stage.map y) (ξ₂₀ y) (ξ₂₀ y) +
               2 * m₂₀.stage.includeData.1.raw.floerMetric (y 1) (floerPoint m₂₀.stage.map y) (ξ₂ y - ξ₂₀ y) (ξ₂ y - ξ₂₀ y)) :=
            integral_mono_ae hint_p2 (((hint₂.mono_set Set.diff_subset).const_mul 2).add
              ((hint_d2.mono_set Set.diff_subset).const_mul 2)) (Eventually.of_forall hpt)
        _ = 2 * (∫ y in fundStrip \ boxM' M, m₂₀.stage.includeData.1.raw.floerMetric (y 1)
              (floerPoint m₂₀.stage.map y) (ξ₂₀ y) (ξ₂₀ y)) +
            2 * (∫ y in fundStrip \ boxM' M, m₂₀.stage.includeData.1.raw.floerMetric (y 1)
              (floerPoint m₂₀.stage.map y) (ξ₂ y - ξ₂₀ y) (ξ₂ y - ξ₂₀ y)) := by
            rw [integral_add ((hint₂.mono_set Set.diff_subset).const_mul 2)
              ((hint_d2.mono_set Set.diff_subset).const_mul 2),
              MeasureTheory.integral_mul_left, MeasureTheory.integral_mul_left]
        _ ≤ 2 * (∫ y in fundStrip \ boxM' M, m₂₀.stage.includeData.1.raw.floerMetric (y 1)
              (floerPoint m₂₀.stage.map y) (ξ₂₀ y) (ξ₂₀ y)) +
            2 * (∫ y in fundStrip, m₂₀.stage.includeData.1.raw.floerMetric (y 1)
              (floerPoint m₂₀.stage.map y) (ξ₂ y - ξ₂₀ y) (ξ₂ y - ξ₂₀ y)) :=
            add_le_add le_rfl (mul_le_mul_of_nonneg_left
              (setIntegral_mono_set hint_d2 (Eventually.of_forall fun _ => floerMetric_nonneg' _ _ _ _)
                (Eventually.of_forall Set.diff_subset)) (by norm_num))
        _ ≤ _ := add_le_add le_rfl (mul_le_mul_of_nonneg_left (P₂.l2_le _ _ hd₂_rel) (by norm_num))
    have hd1_sm : 2 * (P₁.C_L2 * ‖w₁Of p - w₁Of p₀‖ ^ 2) < c₀ * M_met / 4 := by
      have hsq : ‖w₁Of p - w₁Of p₀‖ ^ 2 ≤ r₁ ^ 2 :=
        pow_le_pow_left₀ (norm_nonneg _) hp.1.le 2
      have hr1_sq : r₁ ^ 2 = c₀ * M_met / (8 * (P₁.C_L2 + 1)) :=
        Real.sq_sqrt (div_nonneg (mul_nonneg hc₀_pos.le (by linarith)) (by linarith [P₁.C_L2_nonneg]))
      rw [hr1_sq] at hsq
      have hpos : 0 < 8 * (P₁.C_L2 + 1) := by linarith [P₁.C_L2_nonneg]
      have hmul : P₁.C_L2 * ‖w₁Of p - w₁Of p₀‖ ^ 2 ≤ P₁.C_L2 * (c₀ * M_met / (8 * (P₁.C_L2 + 1))) :=
        mul_le_mul_of_nonneg_left hsq P₁.C_L2_nonneg
      have hlt : P₁.C_L2 * (c₀ * M_met / (8 * (P₁.C_L2 + 1))) < c₀ * M_met / 8 := by
        rw [mul_div_assoc', div_lt_div_iff₀ hpos (by norm_num)]
        have : 0 < c₀ * M_met := mul_pos hc₀_pos (by linarith)
        nlinarith
      linarith
    have hd2_sm : 2 * (P₂.C_L2 * ‖w₂Of p - w₂Of p₀‖ ^ 2) < c₀ * M_met / 4 := by
      have hsq : ‖w₂Of p - w₂Of p₀‖ ^ 2 ≤ r₂ ^ 2 :=
        pow_le_pow_left₀ (norm_nonneg _) hp.2.le 2
      have hr2_sq : r₂ ^ 2 = c₀ * M_met / (8 * (P₂.C_L2 + 1)) :=
        Real.sq_sqrt (div_nonneg (mul_nonneg hc₀_pos.le (by linarith)) (by linarith [P₂.C_L2_nonneg]))
      rw [hr2_sq] at hsq
      have hpos : 0 < 8 * (P₂.C_L2 + 1) := by linarith [P₂.C_L2_nonneg]
      have hmul : P₂.C_L2 * ‖w₂Of p - w₂Of p₀‖ ^ 2 ≤ P₂.C_L2 * (c₀ * M_met / (8 * (P₂.C_L2 + 1))) :=
        mul_le_mul_of_nonneg_left hsq P₂.C_L2_nonneg
      have hlt : P₂.C_L2 * (c₀ * M_met / (8 * (P₂.C_L2 + 1))) < c₀ * M_met / 8 := by
        rw [mul_div_assoc', div_lt_div_iff₀ hpos (by norm_num)]
        have : 0 < c₀ * M_met := mul_pos hc₀_pos (by linarith)
        nlinarith
      linarith
    have hM_sm : tailVal M p₀ < c₀ * M_met / 4 := hM₀ M hM
    change (∫ y in fundStrip \ boxM' M, _) + (∫ y in fundStrip \ boxM' M, _) < c₀ * M_met
    dsimp only [tailVal] at hM_sm
    linarith
  choose Mf Vf hVf_open hpVf hVf_bd using fun p : KS => htail_near p.1 p.2
  obtain ⟨F, hF_cov⟩ := hKS_comp.elim_finite_subcover Vf hVf_open
    (fun p hp => Set.mem_iUnion.mpr ⟨⟨p, hp⟩, hpVf ⟨p, hp⟩⟩)
  let M : ℕ := F.sup Mf
  refine ⟨c₀, M, hc₀_pos, fun τ z ξ₁ ξ₂ hξ₁ hξ₂ => ?_⟩
  by_cases hz : z = 0
  · subst hz; simp only [norm_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, mul_zero]
    have h1 := I₀.nonneg (auxJoinEquiv C₁₀.n C₂₀.n ((vK₁ τ 0).1, (vK₂ τ 0).1))
    have h2 : 0 ≤ ∫ y in boxM' M, m₁₀.stage.includeData.1.raw.floerMetric (y 1)
        (floerPoint m₁₀.stage.map y) (ξ₁ y) (ξ₁ y) :=
      integral_nonneg fun y => floerMetric_nonneg' _ _ _ _
    have h3 : 0 ≤ ∫ y in boxM' M, m₂₀.stage.includeData.1.raw.floerMetric (y 1)
        (floerPoint m₂₀.stage.map y) (ξ₂ y) (ξ₂ y) :=
      integral_nonneg fun y => floerMetric_nonneg' _ _ _ _
    have : 0 < M_met := by linarith
    positivity
  -- Homogeneity: scale `z` to the unit sphere `S`
  have hzn_pos : 0 < ‖z‖ := norm_pos_iff.mpr hz
  let s : ℝ := ‖z‖⁻¹
  let z' : K₁₀ × K₂₀ := s • z
  have hz'_mem : (τ, z') ∈ KS := ⟨mem_univ τ, by simp [S, z', s, norm_smul, inv_mul_cancel₀ hzn_pos.ne']⟩
  obtain ⟨q_idx, hqF, hqV⟩ := Set.mem_iUnion₂.mp (hF_cov hz'_mem)
  have htail_sm : tailVal M (τ, z') < c₀ * M_met :=
    hVf_bd q_idx (τ, z') hqV M (Finset.le_sup hqF)
  have hQ_ge : 2 * c₀ ≤ Q₀ (τ, z') := by
    have hle : Q₀ p_min ≤ Q₀ (τ, z') := hmin hz'_mem
    have hc : 2 * c₀ = Q₀ p_min := by dsimp only [c₀]; ring
    linarith
  have hξ₁' : P₁.ms.rel (w₁Of (τ, z')) (fun y => s • ξ₁ y) := by
    have : w₁Of (τ, z') = s • w₁Of (τ, z) := by simp [w₁Of, z', _root_.map_smul]
    rw [this]; exact P₁.ms.isRealization.rel_smul s _ _ hξ₁
  have hξ₂' : P₂.ms.rel (w₂Of (τ, z')) (fun y => s • ξ₂ y) := by
    have : w₂Of (τ, z') = s • w₂Of (τ, z) := by simp [w₂Of, z', _root_.map_smul]
    rw [this]; exact P₂.ms.isRealization.rel_smul s _ _ hξ₂
  -- Split `fundStrip = boxM' M ∪ (fundStrip \ boxM' M)`
  have hsplit_int : ∀ (f : PlaneCoord → ℝ), IntegrableOn f fundStrip volume →
      (∫ y in fundStrip, f y) = (∫ y in boxM' M, f y) + (∫ y in fundStrip \ boxM' M, f y) := fun f hf => by
    have hun : boxM' M ∪ (fundStrip \ boxM' M) = fundStrip :=
      Set.union_diff_cancel (boxM'_subset_fundStrip M)
    conv_lhs => rw [← hun]
    exact setIntegral_union disjoint_sdiff_self_right
      (measurableSet_fundStrip.diff (measurableSet_boxM' M))
      (hf.mono_set (boxM'_subset_fundStrip M)) (hf.mono_set Set.diff_subset)
  have hB1_eq := hB₁_rep _ _ _ _ hξ₁' hξ₁'
  have hB2_eq := hB₂_rep _ _ _ _ hξ₂' hξ₂'
  have htail_val := htail_eq M (τ, z') _ _ hξ₁' hξ₂'
  have hbox_z' : c₀ ≤
      I₀.inner (auxJoinEquiv C₁₀.n C₂₀.n ((vK₁ τ z'.1).1, (vK₂ τ z'.2).1))
        (auxJoinEquiv C₁₀.n C₂₀.n ((vK₁ τ z'.1).1, (vK₂ τ z'.2).1)) +
      (1 / M_met) *
        ((∫ y in boxM' M, m₁₀.stage.includeData.1.raw.floerMetric (y 1)
            (floerPoint m₁₀.stage.map y) (s • ξ₁ y) (s • ξ₁ y)) +
         (∫ y in boxM' M, m₂₀.stage.includeData.1.raw.floerMetric (y 1)
            (floerPoint m₂₀.stage.map y) (s • ξ₂ y) (s • ξ₂ y))) := by
    have hMpos : 0 < M_met := by linarith
    have hsp1 := hsplit_int _ hB1_eq.1
    have hsp2 := hsplit_int _ hB2_eq.1
    have hQeq : Q₀ (τ, z') =
        I₀.inner (auxJoinEquiv C₁₀.n C₂₀.n ((vK₁ τ z'.1).1, (vK₂ τ z'.2).1))
          (auxJoinEquiv C₁₀.n C₂₀.n ((vK₁ τ z'.1).1, (vK₂ τ z'.2).1)) +
        (1 / M_met) *
          (((∫ y in boxM' M, m₁₀.stage.includeData.1.raw.floerMetric (y 1)
              (floerPoint m₁₀.stage.map y) (s • ξ₁ y) (s • ξ₁ y)) +
            (∫ y in boxM' M, m₂₀.stage.includeData.1.raw.floerMetric (y 1)
              (floerPoint m₂₀.stage.map y) (s • ξ₂ y) (s • ξ₂ y))) +
           tailVal M (τ, z')) := by
      dsimp only [Q₀, aOf]
      rw [hBI_eq, heJ_eq, hB1_eq.2, hB2_eq.2, hsp1, hsp2, htail_val]
      ring
    have hdiv : (1 / M_met) * tailVal M (τ, z') < c₀ := by
      rw [one_div, inv_mul_lt_iff₀ hMpos]; linarith
    have hQ_ge' := hQ_ge
    rw [hQeq, mul_add] at hQ_ge'
    linarith [hQ_ge', hdiv]
  -- Multiply by `‖z‖²` (using `s = ‖z‖⁻¹`)
  have hmul := mul_le_mul_of_nonneg_right hbox_z' (sq_nonneg ‖z‖)
  have hs2 : s * s * ‖z‖ ^ 2 = 1 := by dsimp only [s]; field_simp [hzn_pos.ne']; ring
  have hsc_a : I₀.inner (auxJoinEquiv C₁₀.n C₂₀.n ((vK₁ τ z'.1).1, (vK₂ τ z'.2).1))
      (auxJoinEquiv C₁₀.n C₂₀.n ((vK₁ τ z'.1).1, (vK₂ τ z'.2).1)) * ‖z‖ ^ 2 =
      I₀.inner (auxJoinEquiv C₁₀.n C₂₀.n ((vK₁ τ z.1).1, (vK₂ τ z.2).1))
        (auxJoinEquiv C₁₀.n C₂₀.n ((vK₁ τ z.1).1, (vK₂ τ z.2).1)) := by
    have h1 : auxJoinEquiv C₁₀.n C₂₀.n ((vK₁ τ z'.1).1, (vK₂ τ z'.2).1) =
        s • auxJoinEquiv C₁₀.n C₂₀.n ((vK₁ τ z.1).1, (vK₂ τ z.2).1) := by
      simp only [z', Prod.smul_fst, Prod.smul_snd, _root_.map_smul, ← Prod.smul_mk]
    rw [h1]
    simp only [_root_.map_smul, LinearMap.smul_apply, smul_eq_mul]
    calc s * (s * I₀.inner _ _) * ‖z‖ ^ 2 = (s * s * ‖z‖ ^ 2) * I₀.inner _ _ := by ring
      _ = I₀.inner _ _ := by rw [hs2, one_mul]
  let J1s : ℝ := ∫ y in boxM' M, m₁₀.stage.includeData.1.raw.floerMetric (y 1)
    (floerPoint m₁₀.stage.map y) (s • ξ₁ y) (s • ξ₁ y)
  let J2s : ℝ := ∫ y in boxM' M, m₂₀.stage.includeData.1.raw.floerMetric (y 1)
    (floerPoint m₂₀.stage.map y) (s • ξ₂ y) (s • ξ₂ y)
  have hsc_i1 : J1s * ‖z‖ ^ 2 =
      ∫ y in boxM' M, m₁₀.stage.includeData.1.raw.floerMetric (y 1)
        (floerPoint m₁₀.stage.map y) (ξ₁ y) (ξ₁ y) := by
    have hpt : (fun y => m₁₀.stage.includeData.1.raw.floerMetric (y 1)
          (floerPoint m₁₀.stage.map y) (s • ξ₁ y) (s • ξ₁ y)) =
        fun y => (s * s) * m₁₀.stage.includeData.1.raw.floerMetric (y 1)
          (floerPoint m₁₀.stage.map y) (ξ₁ y) (ξ₁ y) := by
      funext y; simp only [FloerCylinderInput.floerMetric, _root_.map_smul,
        LinearMap.smul_apply, smul_eq_mul]; ring
    dsimp only [J1s]; rw [hpt, MeasureTheory.integral_mul_left]
    calc (s * s * ∫ y in boxM' M, _) * ‖z‖ ^ 2 = (s * s * ‖z‖ ^ 2) * ∫ y in boxM' M, _ := by ring
      _ = _ := by rw [hs2, one_mul]
  have hsc_i2 : J2s * ‖z‖ ^ 2 =
      ∫ y in boxM' M, m₂₀.stage.includeData.1.raw.floerMetric (y 1)
        (floerPoint m₂₀.stage.map y) (ξ₂ y) (ξ₂ y) := by
    have hpt : (fun y => m₂₀.stage.includeData.1.raw.floerMetric (y 1)
          (floerPoint m₂₀.stage.map y) (s • ξ₂ y) (s • ξ₂ y)) =
        fun y => (s * s) * m₂₀.stage.includeData.1.raw.floerMetric (y 1)
          (floerPoint m₂₀.stage.map y) (ξ₂ y) (ξ₂ y) := by
      funext y; simp only [FloerCylinderInput.floerMetric, _root_.map_smul,
        LinearMap.smul_apply, smul_eq_mul]; ring
    dsimp only [J2s]; rw [hpt, MeasureTheory.integral_mul_left]
    calc (s * s * ∫ y in boxM' M, _) * ‖z‖ ^ 2 = (s * s * ‖z‖ ^ 2) * ∫ y in boxM' M, _ := by ring
      _ = _ := by rw [hs2, one_mul]
  calc c₀ * ‖z‖ ^ 2
      ≤ (I₀.inner (auxJoinEquiv C₁₀.n C₂₀.n ((vK₁ τ z'.1).1, (vK₂ τ z'.2).1))
          (auxJoinEquiv C₁₀.n C₂₀.n ((vK₁ τ z'.1).1, (vK₂ τ z'.2).1)) +
          (1 / M_met) * (J1s + J2s)) * ‖z‖ ^ 2 := hmul
    _ = I₀.inner (auxJoinEquiv C₁₀.n C₂₀.n ((vK₁ τ z'.1).1, (vK₂ τ z'.2).1))
          (auxJoinEquiv C₁₀.n C₂₀.n ((vK₁ τ z'.1).1, (vK₂ τ z'.2).1)) * ‖z‖ ^ 2 +
          (1 / M_met) * (J1s * ‖z‖ ^ 2 + J2s * ‖z‖ ^ 2) := by ring
    _ = _ := by rw [hsc_a, hsc_i1, hsc_i2]

/-- Uniform pregluing defect decay on a finite-dimensional continuous kernel family: for any
`ε > 0`, there exists `L_app` such that for all `L ≥ L_app`, `τ ∈ unitInterval`, and
`z ∈ K₁₀ × K₂₀`, the cut defect norms satisfy
`‖tailCut₁(K₁ τ (vK₁ τ z.1).2)‖ ≤ ε * ‖z‖` and `‖tailCut₂(K₂ τ (vK₂ τ z.2).2)‖ ≤ ε * ‖z‖`. -/
theorem exists_twoPiece_defect_small
    {R₀ : ℕ} {m₁₀ : FloerModelledDatum T p q k δ} {m₂₀ : FloerModelledDatum T q r k δ}
    {C₁₀ : FloerCompactStabilization m₁₀} {C₂₀ : FloerCompactStabilization m₂₀}
    {A_p : FloerTube p} {A_q : FloerTube q} {A_r : FloerTube r}
    (P₁ : AdaptedPiece m₁₀ C₁₀ R₀ A_p A_q)
    (P₂ : AdaptedPiece m₂₀ C₂₀ R₀ A_q A_r)
    (K₁ : unitInterval → (P₁.W →L[ℝ] P₁.Y)) (hK₁_cont : Continuous K₁)
    (K₂ : unitInterval → (P₂.W →L[ℝ] P₂.Y)) (hK₂_cont : Continuous K₂)
    {K₁₀ K₂₀ : Type} [NormedAddCommGroup K₁₀] [NormedSpace ℝ K₁₀] [FiniteDimensional ℝ K₁₀]
    [NormedAddCommGroup K₂₀] [NormedSpace ℝ K₂₀] [FiniteDimensional ℝ K₂₀]
    (vK₁ : unitInterval → K₁₀ →L[ℝ] Aux C₁₀.n × P₁.W) (hvK₁_cont : Continuous vK₁)
    (vK₂ : unitInterval → K₂₀ →L[ℝ] Aux C₂₀.n × P₂.W) (hvK₂_cont : Continuous vK₂)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ L_app : ℝ, 2 * (R₀ : ℝ) + 12 ≤ L_app ∧
      ∀ (L : ℝ), L_app ≤ L →
        ∀ (τ : unitInterval) (z : K₁₀ × K₂₀) (y₁ : P₁.Y) (y₂ : P₂.Y)
          (ηK₁ ηK₂ : PlaneCoord → (PlaneCoord →L[ℝ] T.E)),
          P₁.mt.rel (K₁ τ (vK₁ τ z.1).2) ηK₁ →
          P₂.mt.rel (K₂ τ (vK₂ τ z.2).2) ηK₂ →
          P₁.mt.rel y₁ (fun y => (-deriv floerCut (L - (-y 1))) • ηK₁ y) →
          P₂.mt.rel y₂ (fun y => (-deriv floerCut (L - y 1)) • ηK₂ y) →
          ‖(y₁, y₂)‖ ≤ ε * ‖z‖ := by
  haveI : T2Space K₁₀ := ortho_t2 _
  haveI : T2Space K₂₀ := ortho_t2 _
  let d₁ := Module.finrank ℝ K₁₀
  let d₂ := Module.finrank ℝ K₂₀
  let b₁ : Basis (Fin d₁) ℝ K₁₀ := Module.finBasis ℝ K₁₀
  let b₂ : Basis (Fin d₂) ℝ K₂₀ := Module.finBasis ℝ K₂₀
  let Lr₁ : K₁₀ →L[ℝ] (Fin d₁ → ℝ) := b₁.equivFun.toLinearMap.toContinuousLinearMap
  let Lr₂ : K₂₀ →L[ℝ] (Fin d₂ → ℝ) := b₂.equivFun.toLinearMap.toContinuousLinearMap
  let C_r₁ : ℝ := (d₁ : ℝ) * ‖Lr₁‖ + 1
  let C_r₂ : ℝ := (d₂ : ℝ) * ‖Lr₂‖ + 1
  have hCr₁_pos : 0 < C_r₁ := by positivity
  have hCr₂_pos : 0 < C_r₂ := by positivity
  have hCr₁ : ∀ z₁ : K₁₀, ∑ i : Fin d₁, |b₁.repr z₁ i| ≤ C_r₁ * ‖z₁‖ := fun z₁ => by
    have hle : ∀ i : Fin d₁, |b₁.repr z₁ i| ≤ ‖Lr₁‖ * ‖z₁‖ := fun i => by
      simpa only [Real.norm_eq_abs, Lr₁, LinearMap.coe_toContinuousLinearMap',
        LinearEquiv.coe_coe, Basis.equivFun_apply] using
        (norm_le_pi_norm (Lr₁ z₁) i).trans (Lr₁.le_opNorm z₁)
    calc ∑ i : Fin d₁, |b₁.repr z₁ i| ≤ ∑ _i : Fin d₁, (‖Lr₁‖ * ‖z₁‖) :=
          Finset.sum_le_sum fun i _ => hle i
      _ = (d₁ : ℝ) * ‖Lr₁‖ * ‖z₁‖ := by simp [mul_assoc]
      _ ≤ C_r₁ * ‖z₁‖ := by dsimp only [C_r₁]; nlinarith [norm_nonneg z₁]
  have hCr₂ : ∀ z₂ : K₂₀, ∑ j : Fin d₂, |b₂.repr z₂ j| ≤ C_r₂ * ‖z₂‖ := fun z₂ => by
    have hle : ∀ j : Fin d₂, |b₂.repr z₂ j| ≤ ‖Lr₂‖ * ‖z₂‖ := fun j => by
      simpa only [Real.norm_eq_abs, Lr₂, LinearMap.coe_toContinuousLinearMap',
        LinearEquiv.coe_coe, Basis.equivFun_apply] using
        (norm_le_pi_norm (Lr₂ z₂) j).trans (Lr₂.le_opNorm z₂)
    calc ∑ j : Fin d₂, |b₂.repr z₂ j| ≤ ∑ _j : Fin d₂, (‖Lr₂‖ * ‖z₂‖) :=
          Finset.sum_le_sum fun j _ => hle j
      _ = (d₂ : ℝ) * ‖Lr₂‖ * ‖z₂‖ := by simp [mul_assoc]
      _ ≤ C_r₂ * ‖z₂‖ := by dsimp only [C_r₂]; nlinarith [norm_nonneg z₂]
  -- Derivative bound `B_fc` for `s ↦ -deriv floerCut (L - s)` up to order `k - 1`, independent of `L`
  let B_fc : ℝ := twoPieceDerivBound k
  have hBfc_nn : 0 ≤ B_fc := twoPieceDerivBound_nonneg k
  have hfc_eq : floerCut = stepUp 1 := rfl
  have hψ_props : ∀ L : ℝ,
      let ψ : ℝ → ℝ := fun s => -deriv floerCut (L - s)
      ContDiff ℝ ∞ ψ ∧
      (∀ s : ℝ, s < L - 2 → ψ s = 0) ∧
      (∀ r' ≤ k - 1, ∀ s : ℝ, |iteratedDeriv r' ψ s| ≤ B_fc) := fun L => by
    refine ⟨?_, fun s hs => ?_, fun r' hr' s => ?_⟩
    · exact (((contDiff_infty_iff_deriv.mp (contDiff_stepUp 1)).2).comp
        (contDiff_const.sub contDiff_id)).neg
    · change -deriv (stepUp 1) (L - s) = 0
      rw [deriv_stepUp_zero_outside (Or.inr (by linarith)), neg_zero]
    · change |iteratedDeriv r' (fun t => -(deriv (stepUp 1) (L - t))) s| ≤ B_fc
      rw [iteratedDeriv_neg, abs_neg,
        iteratedDeriv_comp_const_sub (deriv (stepUp 1)) L r' s,
        abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul]
      exact deriv_stepUp_iteratedDeriv_le k 1 hr' _
  -- Apply `exists_tailCut_small_uniform` to each basis curve of `K₁₀` and `K₂₀`
  have hU₁ : ∀ i : Fin d₁, ∃ U₁i : ℝ, (R₀ : ℝ) + 2 ≤ U₁i ∧
      ∀ (u : ℝ) (hu : U₁i ≤ u) (ψ_out : ℝ → ℝ) (hψ : ContDiff ℝ ∞ ψ_out)
        (hψ_supp : ∀ s : ℝ, s < u → ψ_out s = 0)
        (hψB : ∀ r' ≤ k - 1, ∀ s : ℝ, |iteratedDeriv r' ψ_out s| ≤ B_fc)
        (op : P₁.Y →L[ℝ] P₁.Y),
        (∀ w' η', P₁.mt.rel w' η' →
          P₁.mt.rel (op w') (fun y => ψ_out (-y 1) • η' y)) →
        ∀ τ : unitInterval, ‖op (K₁ τ (vK₁ τ (b₁ i)).2)‖ < ε / C_r₁ := fun i => by
    have hcont : Continuous (fun τ : unitInterval => K₁ τ (vK₁ τ (b₁ i)).2) :=
      hK₁_cont.clm_apply (continuous_snd.comp (hvK₁_cont.clm_apply continuous_const))
    obtain ⟨U₁i, hU1_ge, hU1⟩ := exists_tailCut_small_uniform P₁ false hBfc_nn
      (fun τ => K₁ τ (vK₁ τ (b₁ i)).2) hcont (div_pos hε hCr₁_pos)
    exact ⟨U₁i, hU1_ge, fun u hu ψ_out hψ hψ_supp hψB op hop τ =>
      hU1 u hu ψ_out hψ hψ_supp hψB op (fun w' η' hη' => by simpa using hop w' η' hη') τ⟩
  have hU₂ : ∀ j : Fin d₂, ∃ U₂j : ℝ, (R₀ : ℝ) + 2 ≤ U₂j ∧
      ∀ (u : ℝ) (hu : U₂j ≤ u) (ψ_out : ℝ → ℝ) (hψ : ContDiff ℝ ∞ ψ_out)
        (hψ_supp : ∀ s : ℝ, s < u → ψ_out s = 0)
        (hψB : ∀ r' ≤ k - 1, ∀ s : ℝ, |iteratedDeriv r' ψ_out s| ≤ B_fc)
        (op : P₂.Y →L[ℝ] P₂.Y),
        (∀ w' η', P₂.mt.rel w' η' →
          P₂.mt.rel (op w') (fun y => ψ_out (y 1) • η' y)) →
        ∀ τ : unitInterval, ‖op (K₂ τ (vK₂ τ (b₂ j)).2)‖ < ε / C_r₂ := fun j => by
    have hcont : Continuous (fun τ : unitInterval => K₂ τ (vK₂ τ (b₂ j)).2) :=
      hK₂_cont.clm_apply (continuous_snd.comp (hvK₂_cont.clm_apply continuous_const))
    obtain ⟨U₂j, hU2_ge, hU2⟩ := exists_tailCut_small_uniform P₂ true hBfc_nn
      (fun τ => K₂ τ (vK₂ τ (b₂ j)).2) hcont (div_pos hε hCr₂_pos)
    exact ⟨U₂j, hU2_ge, fun u hu ψ_out hψ hψ_supp hψB op hop τ =>
      hU2 u hu ψ_out hψ hψ_supp hψB op (fun w' η' hη' => by simpa using hop w' η' hη') τ⟩
  choose U₁f _ hU₁_bd using hU₁
  choose U₂f _ hU₂_bd using hU₂
  let M₁ : ℝ := Finset.univ.fold max 0 U₁f
  let M₂ : ℝ := Finset.univ.fold max 0 U₂f
  have hM₁_ge : ∀ i : Fin d₁, U₁f i ≤ M₁ := fun i =>
    (Finset.le_fold_max (U₁f i)).mpr (Or.inr ⟨i, Finset.mem_univ i, le_rfl⟩)
  have hM₂_ge : ∀ j : Fin d₂, U₂f j ≤ M₂ := fun j =>
    (Finset.le_fold_max (U₂f j)).mpr (Or.inr ⟨j, Finset.mem_univ j, le_rfl⟩)
  let L_app : ℝ := max (2 * (R₀ : ℝ) + 12) (max M₁ M₂ + 2)
  refine ⟨L_app, le_max_left _ _, fun L hL τ z y₁ y₂ ηK₁ ηK₂ hηK₁ hηK₂ hy₁ hy₂ => ?_⟩
  have hL_base : 2 * (R₀ : ℝ) + 12 ≤ L := (le_max_left _ _).trans hL
  have hL_u : (R₀ : ℝ) + 2 ≤ L - 2 := by linarith [Nat.cast_nonneg (α := ℝ) R₀]
  let ψ : ℝ → ℝ := fun s => -deriv floerCut (L - s)
  have hψ := hψ_props L
  obtain ⟨op₁, _, hop₁_rel, _⟩ := exists_tailCutMulY P₁ false (L - 2) hL_u ψ hψ.1 hψ.2.1 hBfc_nn hψ.2.2
  obtain ⟨op₂, _, hop₂_rel, _⟩ := exists_tailCutMulY P₂ true (L - 2) hL_u ψ hψ.1 hψ.2.1 hBfc_nn hψ.2.2
  have hy₁_eq : y₁ = op₁ (K₁ τ (vK₁ τ z.1).2) :=
    P₁.mt.rel_injective hy₁ (by simpa [ψ] using hop₁_rel _ ηK₁ hηK₁)
  have hy₂_eq : y₂ = op₂ (K₂ τ (vK₂ τ z.2).2) :=
    P₂.mt.rel_injective hy₂ (by simpa [ψ] using hop₂_rel _ ηK₂ hηK₂)
  rw [Prod.norm_def, hy₁_eq, hy₂_eq]
  refine max_le ?_ ?_
  · have hlin : op₁ (K₁ τ (vK₁ τ z.1).2) =
        ∑ i : Fin d₁, b₁.repr z.1 i • op₁ (K₁ τ (vK₁ τ (b₁ i)).2) := by
      conv_lhs => rw [← b₁.sum_repr z.1]
      simp only [map_sum, _root_.map_smul, Prod.fst_sum, Prod.snd_sum, Prod.smul_snd]
    rw [hlin]
    calc ‖∑ i : Fin d₁, b₁.repr z.1 i • op₁ (K₁ τ (vK₁ τ (b₁ i)).2)‖
        ≤ ∑ i : Fin d₁, ‖b₁.repr z.1 i • op₁ (K₁ τ (vK₁ τ (b₁ i)).2)‖ := norm_sum_le _ _
      _ = ∑ i : Fin d₁, |b₁.repr z.1 i| * ‖op₁ (K₁ τ (vK₁ τ (b₁ i)).2)‖ := by
          refine Finset.sum_congr rfl fun i _ => by rw [norm_smul, Real.norm_eq_abs]
      _ ≤ ∑ i : Fin d₁, |b₁.repr z.1 i| * (ε / C_r₁) := by
          refine Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_left (le_of_lt ?_) (abs_nonneg _)
          exact hU₁_bd i (L - 2) (by linarith [hM₁_ge i, le_max_left M₁ M₂, le_max_right (2 * (R₀ : ℝ) + 12) (max M₁ M₂ + 2)])
            ψ hψ.1 hψ.2.1 hψ.2.2 op₁ (fun w' η' hη' => by simpa using hop₁_rel w' η' hη') τ
      _ = (ε / C_r₁) * ∑ i : Fin d₁, |b₁.repr z.1 i| := by rw [← Finset.sum_mul, mul_comm]
      _ ≤ (ε / C_r₁) * (C_r₁ * ‖z.1‖) := mul_le_mul_of_nonneg_left (hCr₁ z.1) (div_nonneg hε.le hCr₁_pos.le)
      _ = ε * ‖z.1‖ := by field_simp [hCr₁_pos.ne']; ring
      _ ≤ ε * ‖z‖ := mul_le_mul_of_nonneg_left (le_max_left ‖z.1‖ ‖z.2‖) hε.le
  · have hlin : op₂ (K₂ τ (vK₂ τ z.2).2) =
        ∑ j : Fin d₂, b₂.repr z.2 j • op₂ (K₂ τ (vK₂ τ (b₂ j)).2) := by
      conv_lhs => rw [← b₂.sum_repr z.2]
      simp only [map_sum, _root_.map_smul, Prod.fst_sum, Prod.snd_sum, Prod.smul_snd]
    rw [hlin]
    calc ‖∑ j : Fin d₂, b₂.repr z.2 j • op₂ (K₂ τ (vK₂ τ (b₂ j)).2)‖
        ≤ ∑ j : Fin d₂, ‖b₂.repr z.2 j • op₂ (K₂ τ (vK₂ τ (b₂ j)).2)‖ := norm_sum_le _ _
      _ = ∑ j : Fin d₂, |b₂.repr z.2 j| * ‖op₂ (K₂ τ (vK₂ τ (b₂ j)).2)‖ := by
          refine Finset.sum_congr rfl fun j _ => by rw [norm_smul, Real.norm_eq_abs]
      _ ≤ ∑ j : Fin d₂, |b₂.repr z.2 j| * (ε / C_r₂) := by
          refine Finset.sum_le_sum fun j _ => mul_le_mul_of_nonneg_left (le_of_lt ?_) (abs_nonneg _)
          exact hU₂_bd j (L - 2) (by linarith [hM₂_ge j, le_max_right M₁ M₂, le_max_right (2 * (R₀ : ℝ) + 12) (max M₁ M₂ + 2)])
            ψ hψ.1 hψ.2.1 hψ.2.2 op₂ (fun w' η' hη' => by simpa using hop₂_rel w' η' hη') τ
      _ = (ε / C_r₂) * ∑ j : Fin d₂, |b₂.repr z.2 j| := by rw [← Finset.sum_mul, mul_comm]
      _ ≤ (ε / C_r₂) * (C_r₂ * ‖z.2‖) := mul_le_mul_of_nonneg_left (hCr₂ z.2) (div_nonneg hε.le hCr₂_pos.le)
      _ = ε * ‖z.2‖ := by field_simp [hCr₂_pos.ne']; ring
      _ ≤ ε * ‖z‖ := mul_le_mul_of_nonneg_left (le_max_right ‖z.1‖ ‖z.2‖) hε.le

end L2LowerAndDefect

end ImplicitAtlas.Impl.Full.XP.Completion.FredholmAnalysis.HoferGluing.Naturality.PathDeform.Family.Kers.Local

end
