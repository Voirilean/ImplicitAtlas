import ImplicitAtlas.Specs.Full.EL.FloerGluingAssocEndpointLeftIterSplit
import ImplicitAtlas.Impl.Full.XP.Completion.FredholmAnalysis.HoferGluing.Associativity.TripleLinear.TripleGluingAnalytic

/-!
# Uniform kernel approximation from the two gaps at a single parameter

Pardon, Appendix C, Lemma C.7.4 and (C.13.22)–(C.13.24). We adapt the proof of
`TripleLinear.exists_tripleAnalytic_bound` to a variable error tolerance and
pointwise neck separation. The threshold is chosen before the family. At zero,
the exact left centers supply both estimates independently of the right lengths.
-/

noncomputable section
set_option maxHeartbeats 3000000
set_option synthInstance.maxHeartbeats 200000

namespace ImplicitAtlas.Impl.Full.XP.Completion.FredholmAnalysis.HoferGluing.Associativity.EndpointCompare.LeftIterated.Stage2

open ImplicitAtlas.Impl.Full.XP.Completion.FredholmAnalysis.HoferGluing.Associativity.TripleLinear
open MeasureTheory Filter Topology Set Metric
open ImplicitAtlas.Full.EL
open ImplicitAtlas.Full.EL.FamilyDet
open ImplicitAtlas.Full.EL.FloerGluingAssoc
open ImplicitAtlas.Full.AN (FloerTime)
open ImplicitAtlas.Impl.Full.XP.Completion.FredholmAnalysis
open ImplicitAtlas.Impl.Full.XP.Completion.FredholmAnalysis.FloerModels
open ImplicitAtlas.Impl.Full.XP.Completion.FredholmAnalysis.HoferGluing.Preglue
open ImplicitAtlas.Impl.Full.XP.Completion.FredholmAnalysis.FloerThickening.Bridge (weak_unique)
open ImplicitAtlas.Impl.Full.XP.TerminalAnalysis.RecoveredFredholm.FloerConnectionSection.Connection
  (fromCoords_toCoords)
open ImplicitAtlas.Impl.Full.XP.TerminalAnalysis.RecoveredFredholm.FloerConnectionSection.Model
open ImplicitAtlas.Impl.Full.XP.TerminalAnalysis.RecoveredFredholm.FloerEndMap
open scoped unitInterval Manifold ContDiff ENNReal

open private exists_floerCut_deriv_bound exists_endComm_tailBound floerWeakEquation_add
  floerWeakEquation_unique_ae targetNorm_congr_ae from ImplicitAtlas.Impl.Full.XP.Completion.FredholmAnalysis.HoferGluing.Associativity.TripleLinear.TripleGluingAnalytic

variable {T : FloerTarget} {p q r s : FloerEnd T} {k : ℕ} {δ : ℝ}

/-- The pointwise half-gaps suffice for any prescribed positive relative error.
No separation condition on the rest of the path is needed. -/
theorem exists_kernel_approx_of_gaps
    (D : SmoothTripleData T p q r s k δ) (ε : ℝ) (hε : 0 < ε) :
    ∃ M₂ : ℝ, (D.R₀ : ℝ) + 4 ≤ M₂ ∧
      ∀ (L₁ L₂ L'₂ L'₁ : ℝ)
        (gL : LeftIteratedGluing D L₁ L₂) (gR : RightIteratedGluing D L'₂ L'₁)
        (F : TripleGluingFamily D L₁ L₂ L'₂ L'₁ gL gR) (τ : Interval),
        M₂ ≤ ((F.c τ).1 - (F.c τ).2.1) / 2 →
        M₂ ≤ ((F.c τ).2.1 - (F.c τ).2.2) / 2 →
        ∀ x : D.K, ∃ z : stabilizedKernel (F.path τ).val (F.M τ).toLinearMap,
          gluedL2Norm (F.inner τ) (F.G τ x - z.val) ≤ ε * tripleL2Norm D x := by
  let A : TripleAdapted D := mkTripleAdapted D
  haveI : FiniteDimensional ℝ (stabilizedKernel D.m₁.op D.C₁.L) :=
    stabilized_finite D.m₁.op D.C₁.L D.m₁.fredholm
  haveI : FiniteDimensional ℝ (stabilizedKernel D.m₂.op D.C₂.L) :=
    stabilized_finite D.m₂.op D.C₂.L D.m₂.fredholm
  haveI : FiniteDimensional ℝ (stabilizedKernel D.m₃.op D.C₃.L) :=
    stabilized_finite D.m₃.op D.C₃.L D.m₃.fredholm
  haveI : FiniteDimensional ℝ D.K := inferInstance
  -- Build the `tripleL2Norm` orthonormal basis `b` of `D.K`
  let innerK : D.K → D.K → ℝ := fun x y =>
    (stdAuxInnerProduct D.C₁.n).inner x.1.1.1 y.1.1.1 +
      l2Inner D.m₁ ⟨x.1.1.2, Submodule.mem_top⟩ ⟨y.1.1.2, Submodule.mem_top⟩ +
    (stdAuxInnerProduct D.C₂.n).inner x.2.1.1.1 y.2.1.1.1 +
      l2Inner D.m₂ ⟨x.2.1.1.2, Submodule.mem_top⟩ ⟨y.2.1.1.2, Submodule.mem_top⟩ +
    (stdAuxInnerProduct D.C₃.n).inner x.2.2.1.1 y.2.2.1.1 +
      l2Inner D.m₃ ⟨x.2.2.1.2, Submodule.mem_top⟩ ⟨y.2.2.1.2, Submodule.mem_top⟩
  have hinnerK_self : ∀ x : D.K, innerK x x = (tripleL2Norm D x) ^ 2 := by
    intro x
    have hnn1 : 0 ≤ stabilizedL2NormSq D.m₁ D.C₁.n x.1.1 :=
      add_nonneg (Finset.sum_nonneg fun _ _ => sq_nonneg _)
        (l2Inner_nonneg D.m₁ ⟨x.1.1.2, Submodule.mem_top⟩)
    have hnn2 : 0 ≤ stabilizedL2NormSq D.m₂ D.C₂.n x.2.1.1 :=
      add_nonneg (Finset.sum_nonneg fun _ _ => sq_nonneg _)
        (l2Inner_nonneg D.m₂ ⟨x.2.1.1.2, Submodule.mem_top⟩)
    have hnn3 : 0 ≤ stabilizedL2NormSq D.m₃ D.C₃.n x.2.2.1 :=
      add_nonneg (Finset.sum_nonneg fun _ _ => sq_nonneg _)
        (l2Inner_nonneg D.m₃ ⟨x.2.2.1.2, Submodule.mem_top⟩)
    unfold tripleL2Norm
    rw [Real.sq_sqrt (by linarith)]
    unfold stabilizedL2NormSq floerL2NormSq innerK
    have hsq : ∀ {n : ℕ} (a : Aux n), (stdAuxInnerProduct n).inner a a = ∑ i : Fin n, (a i) ^ 2 :=
      fun a => by
        change ∑ i : Fin _, a i * a i = ∑ i : Fin _, (a i) ^ 2
        exact Finset.sum_congr rfl fun i _ => (sq (a i)).symm
    rw [hsq, hsq, hsq]
    dsimp only [l2Inner, LinearMap.mk₂_apply, l2InnerVal]
    unfold fundStrip
    ring
  let coreK : InnerProductSpace.Core ℝ (KerWrap D.K) :=
    { inner := fun x y => innerK x.val y.val
      conj_symm := fun x y => by
        simp only [starRingEnd_apply, star_trivial, innerK]
        rw [(stdAuxInnerProduct D.C₁.n).symm y.val.1.1.1 x.val.1.1.1,
          (stdAuxInnerProduct D.C₂.n).symm y.val.2.1.1.1 x.val.2.1.1.1,
          (stdAuxInnerProduct D.C₃.n).symm y.val.2.2.1.1 x.val.2.2.1.1,
          l2Inner_symm D.m₁, l2Inner_symm D.m₂, l2Inner_symm D.m₃]
      nonneg_re := fun x => by
        simp only [RCLike.re_to_real, hinnerK_self]; exact sq_nonneg _
      definite := fun x hx => by
        change innerK x.val x.val = 0 at hx
        rw [hinnerK_self] at hx
        have h0 : x.val = 0 := (tripleL2Norm_eq_zero_iff (D := D) x.val).mp (sq_eq_zero_iff.mp hx)
        cases x; exact congrArg KerWrap.mk h0
      add_left := fun x y z => by
        simp only [innerK]
        change (stdAuxInnerProduct D.C₁.n).inner (x.val.1.1.1 + y.val.1.1.1) z.val.1.1.1 +
          l2Inner D.m₁ (⟨x.val.1.1.2, Submodule.mem_top⟩ + ⟨y.val.1.1.2, Submodule.mem_top⟩)
            ⟨z.val.1.1.2, Submodule.mem_top⟩ +
          (stdAuxInnerProduct D.C₂.n).inner (x.val.2.1.1.1 + y.val.2.1.1.1) z.val.2.1.1.1 +
          l2Inner D.m₂ (⟨x.val.2.1.1.2, Submodule.mem_top⟩ + ⟨y.val.2.1.1.2, Submodule.mem_top⟩)
            ⟨z.val.2.1.1.2, Submodule.mem_top⟩ +
          (stdAuxInnerProduct D.C₃.n).inner (x.val.2.2.1.1 + y.val.2.2.1.1) z.val.2.2.1.1 +
          l2Inner D.m₃ (⟨x.val.2.2.1.2, Submodule.mem_top⟩ + ⟨y.val.2.2.1.2, Submodule.mem_top⟩)
            ⟨z.val.2.2.1.2, Submodule.mem_top⟩ = _
        simp only [map_add, LinearMap.add_apply]; ring
      smul_left := fun x y r => by
        simp only [starRingEnd_apply, star_trivial, innerK]
        change (stdAuxInnerProduct D.C₁.n).inner (r • x.val.1.1.1) y.val.1.1.1 +
          l2Inner D.m₁ (r • ⟨x.val.1.1.2, Submodule.mem_top⟩) ⟨y.val.1.1.2, Submodule.mem_top⟩ +
          (stdAuxInnerProduct D.C₂.n).inner (r • x.val.2.1.1.1) y.val.2.1.1.1 +
          l2Inner D.m₂ (r • ⟨x.val.2.1.1.2, Submodule.mem_top⟩) ⟨y.val.2.1.1.2, Submodule.mem_top⟩ +
          (stdAuxInnerProduct D.C₃.n).inner (r • x.val.2.2.1.1) y.val.2.2.1.1 +
          l2Inner D.m₃ (r • ⟨x.val.2.2.1.2, Submodule.mem_top⟩) ⟨y.val.2.2.1.2, Submodule.mem_top⟩ = _
        simp only [_root_.map_smul, LinearMap.smul_apply, smul_eq_mul]; ring }
  letI : NormedAddCommGroup (KerWrap D.K) := coreK.toNormedAddCommGroup
  letI : InnerProductSpace ℝ (KerWrap D.K) := InnerProductSpace.ofCore coreK
  haveI : FiniteDimensional ℝ (KerWrap D.K) := (kerWrapEquiv D.K).symm.finiteDimensional
  let b := stdOrthonormalBasis ℝ (KerWrap D.K)
  let d : ℕ := Module.finrank ℝ (KerWrap D.K)
  -- Pick source representatives and compactly supported stabilization representatives for each basis element
  choose ξ₁b_raw hξ₁b using fun i : Fin d => D.m₁.src.isRealization.exists_rep (b i).val.1.1.2
  choose ξ₂b_raw hξ₂b using fun i : Fin d => D.m₂.src.isRealization.exists_rep (b i).val.2.1.1.2
  choose ξ₃b_raw hξ₃b using fun i : Fin d => D.m₃.src.isRealization.exists_rep (b i).val.2.2.1.2
  choose η₁b_raw hη₁b hη₁b_supp using fun i : Fin d => D.hSupp₁ (b i).val.1.1.1
  choose η₂b_raw hη₂b hη₂b_supp using fun i : Fin d => D.hSupp₂ (b i).val.2.1.1.1
  choose η₃b_raw hη₃b hη₃b_supp using fun i : Fin d => D.hSupp₃ (b i).val.2.2.1.1
  let ξ₁b : Fin d → PlaneCoord → T.E := ξ₁b_raw
  let ξ₂b : Fin d → PlaneCoord → T.E := ξ₂b_raw
  let ξ₃b : Fin d → PlaneCoord → T.E := ξ₃b_raw
  let η₁b : Fin d → PlaneCoord → PlaneCoord →L[ℝ] T.E := η₁b_raw
  let η₂b : Fin d → PlaneCoord → PlaneCoord →L[ℝ] T.E := η₂b_raw
  let η₃b : Fin d → PlaneCoord → PlaneCoord →L[ℝ] T.E := η₃b_raw
  -- Uniform derivative bound for `floerCut`
  obtain ⟨B_fc, hB_fc, hfc_pos, hfc_neg⟩ := exists_floerCut_deriv_bound (k - 1)
  -- Same-piece tail decay bounds on the 4 interior ends for each basis vector
  have hE1_ex := fun i : Fin d => exists_endComm_tailBound A.P₁ D.hR₁ D.hSmooth₁ false
    (A.P₁.eW (b i).val.1.1.2) (ξ₁b i) (A.P₁.eW_comp _ _ (hξ₁b i)) hB_fc
  have hE2p_ex := fun i : Fin d => exists_endComm_tailBound A.P₂ D.hR₂ D.hSmooth₂ true
    (A.P₂.eW (b i).val.2.1.1.2) (ξ₂b i) (A.P₂.eW_comp _ _ (hξ₂b i)) hB_fc
  have hE2n_ex := fun i : Fin d => exists_endComm_tailBound A.P₂ D.hR₂ D.hSmooth₂ false
    (A.P₂.eW (b i).val.2.1.1.2) (ξ₂b i) (A.P₂.eW_comp _ _ (hξ₂b i)) hB_fc
  have hE3_ex := fun i : Fin d => exists_endComm_tailBound A.P₃ D.hR₃ D.hSmooth₃ true
    (A.P₃.eW (b i).val.2.2.1.2) (ξ₃b i) (A.P₃.eW_comp _ _ (hξ₃b i)) hB_fc
  choose E₁b hE₁b_nn hE₁b_anti hE₁b_lim hE₁b_bd using hE1_ex
  choose E₂pb hE₂pb_nn hE₂pb_anti hE₂pb_lim hE₂pb_bd using hE2p_ex
  choose E₂nb hE₂nb_nn hE₂nb_anti hE₂nb_lim hE₂nb_bd using hE2n_ex
  choose E₃b hE₃b_nn hE₃b_anti hE₃b_lim hE₃b_bd using hE3_ex
  -- Choose `M_inv ≥ 2 * R₀ + 16` so `A.C_err * exp (-δ * M_inv) ≤ 1 / 2`
  have hδ_pos : 0 < δ := D.m₁.stage.includeData.1.raw.small.2.1
  have hInv_lim : Tendsto (fun M : ℝ => A.C_err * Real.exp (-δ * M)) atTop (𝓝 0) := by
    have h1 : Tendsto (fun M : ℝ => -δ * M) atTop atBot :=
      Tendsto.const_mul_atTop_of_neg (neg_lt_zero.mpr hδ_pos) tendsto_id
    simpa only [mul_zero] using (Real.tendsto_exp_atBot.comp h1).const_mul A.C_err
  obtain ⟨M_inv₀, hM_inv₀⟩ := (Metric.tendsto_atTop.mp hInv_lim) (1 / 2 : ℝ) (by norm_num)
  let M_inv : ℝ := max (2 * (D.R₀ : ℝ) + 16) M_inv₀
  have hM_inv_ge : 2 * (D.R₀ : ℝ) + 16 ≤ M_inv := le_max_left _ _
  have hM_inv_bd : A.C_err * Real.exp (-δ * M_inv) ≤ 1 / 2 := by
    have h := hM_inv₀ M_inv (le_max_right _ _)
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (mul_nonneg A.C_err_nonneg (Real.exp_pos _).le)] at h
    exact h.le
  -- Choose `M_tail ≥ R₀ + 3` so `2 * A.C_D * E_tot M_tail ≤ ε`
  let E_tot : ℝ → ℝ := fun u =>
    ∑ i : Fin d, (E₁b i u + (E₂pb i u + E₂nb i u) + E₃b i u)
  have hEtot_lim : Tendsto (fun u => 2 * A.C_D * E_tot u) atTop (𝓝 0) := by
    have hsum : Tendsto E_tot atTop (𝓝 0) := by
      have h := tendsto_finset_sum (Finset.univ : Finset (Fin d)) fun i _ =>
        ((hE₁b_lim i).add ((hE₂pb_lim i).add (hE₂nb_lim i))).add (hE₃b_lim i)
      simpa only [add_zero, Finset.sum_const_zero] using h
    simpa only [mul_zero] using hsum.const_mul (2 * A.C_D)
  obtain ⟨M_tail₀, hM_tail₀⟩ := (Metric.tendsto_atTop.mp hEtot_lim) ε hε
  let M_tail : ℝ := max ((D.R₀ : ℝ) + 3) M_tail₀
  have hM_tail_ge : (D.R₀ : ℝ) + 3 ≤ M_tail := le_max_left _ _
  have hM_tail_bd : 2 * A.C_D * E_tot M_tail ≤ ε := by
    have h := hM_tail₀ M_tail (le_max_right _ _)
    have hnn : 0 ≤ 2 * A.C_D * E_tot M_tail :=
      mul_nonneg (mul_nonneg (by norm_num) A.C_D_nonneg)
        (Finset.sum_nonneg fun i _ => add_nonneg (add_nonneg (hE₁b_nn i _)
          (add_nonneg (hE₂pb_nn i _) (hE₂nb_nn i _))) (hE₃b_nn i _))
    rw [Real.dist_eq, sub_zero, abs_of_nonneg hnn] at h
    exact h.le
  let M₂ : ℝ := max M_inv (M_tail + 2)
  refine ⟨M₂, by
    have h1 : (D.R₀ : ℝ) + 4 ≤ 2 * (D.R₀ : ℝ) + 16 := by linarith [Nat.cast_nonneg (α := ℝ) D.R₀]
    exact h1.trans (hM_inv_ge.trans (le_max_left _ _)), ?_⟩
  intro L₁ L₂ L'₂ L'₁ gL gR F τ hg12 hg23 x
  have hops_ex : ∃ ops : TripleLinearOps A F τ, ‖ops.EZ‖ ≤ 1 / 2 := by
    let ops := mkTripleLinearOps A F τ
      ((hM_inv_ge.trans (le_max_left _ _)).trans hg12)
      ((hM_inv_ge.trans (le_max_left _ _)).trans hg23)
    refine ⟨ops, ops.EZ_norm_le.trans ?_⟩
    have hmin : M_inv ≤ min (((F.c τ).1 - (F.c τ).2.1) / 2) (((F.c τ).2.1 - (F.c τ).2.2) / 2) :=
      le_min ((le_max_left _ _).trans hg12) ((le_max_left _ _).trans hg23)
    have hexp : Real.exp (-δ * min (((F.c τ).1 - (F.c τ).2.1) / 2) (((F.c τ).2.1 - (F.c τ).2.2) / 2)) ≤
        Real.exp (-δ * M_inv) :=
      Real.exp_le_exp.mpr (by nlinarith)
    exact (mul_le_mul_of_nonneg_left hexp A.C_err_nonneg).trans hM_inv_bd
  obtain ⟨ops, hEZ⟩ := hops_ex
  letI := F.family.normedWs τ
  letI := F.family.spaceWs τ
  letI := F.family.normedYs τ
  letI := F.family.spaceYs τ
  set c := F.c τ with hc_def
  set g₁₂ : ℝ := (c.1 - c.2.1) / 2
  set g₂₃ : ℝ := (c.2.1 - c.2.2) / 2
  set mid₁₂ : ℝ := (c.1 + c.2.1) / 2
  set mid₂₃ : ℝ := (c.2.1 + c.2.2) / 2
  have hg12_M : M₂ ≤ g₁₂ := hg12
  have hg23_M : M₂ ≤ g₂₃ := hg23
  have hg12_tail : M_tail + 2 ≤ g₁₂ := (le_max_right M_inv (M_tail + 2)).trans hg12_M
  have hg23_tail : M_tail + 2 ≤ g₂₃ := (le_max_right M_inv (M_tail + 2)).trans hg23_M
  have hg12_R : 2 * (D.R₀ : ℝ) + 16 ≤ g₁₂ := (hM_inv_ge.trans (le_max_left _ _)).trans hg12_M
  have hg23_R : 2 * (D.R₀ : ℝ) + 16 ≤ g₂₃ := (hM_inv_ge.trans (le_max_left _ _)).trans hg23_M
  have hgap₁₂ : 2 * ((D.R₀ : ℝ) + 2) ≤ c.1 - c.2.1 := by
    dsimp only [g₁₂] at hg12_R; linarith [Nat.cast_nonneg (α := ℝ) D.R₀]
  have hgap₂₃ : 2 * ((D.R₀ : ℝ) + 2) ≤ c.2.1 - c.2.2 := by
    dsimp only [g₂₃] at hg23_R; linarith [Nat.cast_nonneg (α := ℝ) D.R₀]
  have hAg₁ := triple_agrees_piece1 F τ hgap₁₂ hgap₂₃
  have hAg₂ := triple_agrees_piece2 F τ hgap₁₂ hgap₂₃
  have hAg₃ := triple_agrees_piece3 F τ hgap₁₂ hgap₂₃
  rw [← hc_def] at hAg₁ hAg₂ hAg₃
  let xτ := (F.family.stage τ).includeData.1
  let x₁ := D.m₁.stage.includeData.1
  let x₂ := D.m₂.stage.includeData.1
  let x₃ := D.m₃.stage.includeData.1
  obtain ⟨C₁_conn⟩ := D.m₁.models.1
  obtain ⟨C₂_conn⟩ := D.m₂.models.1
  obtain ⟨C₃_conn⟩ := D.m₃.models.1
  obtain ⟨Cτ_conn⟩ := (F.family.models τ).1
  -- Linear map `resMap : D.K →ₗ[ℝ] A.Z` sending `v ↦ ops.CutY (Ψ τ ((D_τ ⊕ M_τ)(F.G τ v)))`
  let resMap : D.K →ₗ[ℝ] A.Z :=
    ops.CutY.comp ((F.family.Ψ τ).toLinearMap.comp
      ((stabilizedValue (F.path τ).val (F.M τ).toLinearMap).comp (F.G τ).toLinearMap))
  -- Bound `‖resMap (b i).val‖` for each basis element `i : Fin d`
  have hbasis_bd : ∀ i : Fin d,
      ‖resMap (b i).val‖ ≤ E₁b i M_tail + (E₂pb i M_tail + E₂nb i M_tail) + E₃b i M_tail := by
    intro i
    let bi : D.K := (b i).val
    -- `D.mⱼ.op bi_w = - D.Cⱼ.L bi_a`, so `-ηⱼb i` represents `D.mⱼ.op bi_w`
    have hop1_rel : D.m₁.tgt.rel (D.m₁.op bi.1.1.2) (-(η₁b i)) := by
      have hker : D.m₁.op bi.1.1.2 + D.C₁.L bi.1.1.1 = 0 := by
        have h : D.m₁.op bi.1.1.2 + D.C₁.L bi.1.1.1 = 0 := by
          have h0 := bi.1.property
          rw [LinearMap.mem_ker] at h0
          exact (add_comm _ _).trans h0
        exact h
      have heq : D.m₁.op bi.1.1.2 = -(D.C₁.L bi.1.1.1) := eq_neg_of_add_eq_zero_left hker
      rw [heq]
      simpa only [neg_one_smul] using D.m₁.tgt.isRealization.rel_smul (-1) _ _ (hη₁b i)
    have hop2_rel : D.m₂.tgt.rel (D.m₂.op bi.2.1.1.2) (-(η₂b i)) := by
      have hker : D.m₂.op bi.2.1.1.2 + D.C₂.L bi.2.1.1.1 = 0 := by
        have h0 := bi.2.1.property
        rw [LinearMap.mem_ker] at h0
        exact (add_comm _ _).trans h0
      have heq : D.m₂.op bi.2.1.1.2 = -(D.C₂.L bi.2.1.1.1) := eq_neg_of_add_eq_zero_left hker
      rw [heq]
      simpa only [neg_one_smul] using D.m₂.tgt.isRealization.rel_smul (-1) _ _ (hη₂b i)
    have hop3_rel : D.m₃.tgt.rel (D.m₃.op bi.2.2.1.2) (-(η₃b i)) := by
      have hker : D.m₃.op bi.2.2.1.2 + D.C₃.L bi.2.2.1.1 = 0 := by
        have h0 := bi.2.2.property
        rw [LinearMap.mem_ker] at h0
        exact (add_comm _ _).trans h0
      have heq : D.m₃.op bi.2.2.1.2 = -(D.C₃.L bi.2.2.1.1) := eq_neg_of_add_eq_zero_left hker
      rw [heq]
      simpa only [neg_one_smul] using D.m₃.tgt.isRealization.rel_smul (-1) _ _ (hη₃b i)
    -- Cutoff profiles of `triplePreglueRep`
    let φ₁ : ℝ → ℝ := fun s => floerCut (s - mid₁₂)
    let φ₂ : ℝ → ℝ := fun s => floerCut (mid₁₂ - s) * floerCut (s - mid₂₃)
    let φ₃ : ℝ → ℝ := fun s => floerCut (mid₂₃ - s)
    have hφ₁_cd : ContDiff ℝ ∞ φ₁ :=
      Real.smoothTransition.contDiff.comp ((contDiff_id.sub contDiff_const).sub contDiff_const)
    have hφ₂_cd : ContDiff ℝ ∞ φ₂ :=
      (Real.smoothTransition.contDiff.comp ((contDiff_const.sub contDiff_id).sub contDiff_const)).mul
        (Real.smoothTransition.contDiff.comp ((contDiff_id.sub contDiff_const).sub contDiff_const))
    have hφ₃_cd : ContDiff ℝ ∞ φ₃ :=
      Real.smoothTransition.contDiff.comp ((contDiff_const.sub contDiff_id).sub contDiff_const)
    have hφ₁_supp : tsupport φ₁ ⊆ Set.Ioi (c.2.1 + (D.R₀ : ℝ) + 1) := by
      have hsub : Function.support φ₁ ⊆ Set.Ici (mid₁₂ + 1) := by
        intro s hs; by_contra hnot
        have hlt : s < mid₁₂ + 1 := not_le.mp (by simpa only [Set.mem_Ici] using hnot)
        exact hs (Real.smoothTransition.zero_of_nonpos (by linarith))
      exact (closure_minimal hsub isClosed_Ici).trans fun s hs => by
        have hs' : mid₁₂ + 1 ≤ s := by simpa only [Set.mem_Ici] using hs
        dsimp only [mid₁₂] at hs'; dsimp only [g₁₂] at hg12_R
        change c.2.1 + (D.R₀ : ℝ) + 1 < s; linarith [Nat.cast_nonneg (α := ℝ) D.R₀]
    have hφ₂_supp : tsupport φ₂ ⊆ Set.Ioo (c.2.2 + (D.R₀ : ℝ) + 1) (c.1 - (D.R₀ : ℝ) - 1) := by
      have hsub : Function.support φ₂ ⊆ Set.Icc (mid₂₃ + 1) (mid₁₂ - 1) := by
        intro s hs; by_contra hnot
        by_cases h1 : s < mid₂₃ + 1
        · exact hs (by simp [φ₂, floerCut, Real.smoothTransition.zero_of_nonpos (by linarith : (s - mid₂₃) - 1 ≤ 0)])
        · have h2 : mid₁₂ - 1 < s := by
            by_contra h2; exact hnot ⟨le_of_not_lt h1, le_of_not_lt h2⟩
          exact hs (by simp [φ₂, floerCut, Real.smoothTransition.zero_of_nonpos (by linarith : (mid₁₂ - s) - 1 ≤ 0)])
      exact (closure_minimal hsub isClosed_Icc).trans fun s hs => by
        have hs' : mid₂₃ + 1 ≤ s ∧ s ≤ mid₁₂ - 1 := by simpa only [Set.mem_Icc] using hs
        dsimp only [mid₁₂, mid₂₃] at hs'
        dsimp only [g₁₂, g₂₃] at hg12_R hg23_R
        exact ⟨by linarith [Nat.cast_nonneg (α := ℝ) D.R₀], by linarith [Nat.cast_nonneg (α := ℝ) D.R₀]⟩
    have hφ₃_supp : tsupport φ₃ ⊆ Set.Iio (c.2.1 - (D.R₀ : ℝ) - 1) := by
      have hsub : Function.support φ₃ ⊆ Set.Iic (mid₂₃ - 1) := by
        intro s hs; by_contra hnot
        have hgt : mid₂₃ - 1 < s := not_le.mp (by simpa only [Set.mem_Iic] using hnot)
        exact hs (Real.smoothTransition.zero_of_nonpos (by linarith))
      exact (closure_minimal hsub isClosed_Iic).trans fun s hs => by
        have hs' : s ≤ mid₂₃ - 1 := by simpa only [Set.mem_Iic] using hs
        dsimp only [mid₂₃] at hs'; dsimp only [g₂₃] at hg23_R
        change s < c.2.1 - (D.R₀ : ℝ) - 1; linarith [Nat.cast_nonneg (α := ℝ) D.R₀]
    -- Weak equation on each of the 3 summands of `triplePreglueRep`
    have hw1 := floerWeakEquation_shiftCutoff (x_a := x₁) (x_b := xτ) rfl C₁_conn Cτ_conn
      c.1 hφ₁_cd isOpen_Ioi hφ₁_supp
      (fun t ht => by
        have h := hAg₁ t (le_of_lt ht)
        exact ⟨heq_of_eq h.1, heq_of_eq h.2.1, fun s₀ => heq_of_eq (h.2.2 s₀)⟩)
      (D.m₁.src.isRealization.rep_mem _ _ (hξ₁b i)).2.1 le_rfl
      (D.m₁.models.weak C₁_conn (hξ₁b i) hop1_rel)
    have hw2 := floerWeakEquation_shiftCutoff (x_a := x₂) (x_b := xτ) rfl C₂_conn Cτ_conn
      c.2.1 hφ₂_cd isOpen_Ioo hφ₂_supp
      (fun t ht => by
        have h := hAg₂ t (le_of_lt ht.1) (le_of_lt ht.2)
        exact ⟨heq_of_eq h.1, heq_of_eq h.2.1, fun s₀ => heq_of_eq (h.2.2 s₀)⟩)
      (D.m₂.src.isRealization.rep_mem _ _ (hξ₂b i)).2.1 le_rfl
      (D.m₂.models.weak C₂_conn (hξ₂b i) hop2_rel)
    have hw3 := floerWeakEquation_shiftCutoff (x_a := x₃) (x_b := xτ) rfl C₃_conn Cτ_conn
      c.2.2 hφ₃_cd isOpen_Iio hφ₃_supp
      (fun t ht => by
        have h := hAg₃ t (le_of_lt ht)
        exact ⟨heq_of_eq h.1, heq_of_eq h.2.1, fun s₀ => heq_of_eq (h.2.2 s₀)⟩)
      (D.m₃.src.isRealization.rep_mem _ _ (hξ₃b i)).2.1 le_rfl
      (D.m₃.models.weak C₃_conn (hξ₃b i) hop3_rel)
    have hw_sum := floerWeakEquation_add Cτ_conn (floerWeakEquation_add Cτ_conn hw1 hw2) hw3
    -- Compare with `F.family.op τ (F.family.Φ τ (F.G τ bi).2)` via `floerWeakEquation_unique_ae`
    obtain ⟨ξG, hξG_rel, hξG_ae⟩ := F.G_rep τ bi (ξ₁b i) (ξ₂b i) (ξ₃b i) (hξ₁b i) (hξ₂b i) (hξ₃b i)
    obtain ⟨ηOp_raw, hηOp_rel⟩ := (F.family.tgt τ).isRealization.exists_rep
      (F.family.op τ (F.family.Φ τ (F.G τ bi).2))
    let ηOp : PlaneCoord → PlaneCoord →L[ℝ] T.E := ηOp_raw
    have hw_op : FloerWeakEquation Cτ_conn .trajectory ξG ηOp :=
      (F.family.models τ).weak Cτ_conn hξG_rel hηOp_rel
    let c₁_f : PlaneCoord → PlaneCoord →L[ℝ] T.E := commForm xτ.raw φ₁ (fun z => ξ₁b i (z - !₂[0, c.1]))
    let c₂_f : PlaneCoord → PlaneCoord →L[ℝ] T.E := commForm xτ.raw φ₂ (fun z => ξ₂b i (z - !₂[0, c.2.1]))
    let c₃_f : PlaneCoord → PlaneCoord →L[ℝ] T.E := commForm xτ.raw φ₃ (fun z => ξ₃b i (z - !₂[0, c.2.2]))
    have hηOp_ae : AEEqOnPlane ηOp
        (fun y =>
          (φ₁ (y 1) • (-(η₁b i (y - !₂[0, c.1]))) + c₁_f y) +
          (φ₂ (y 1) • (-(η₂b i (y - !₂[0, c.2.1]))) + c₂_f y) +
          (φ₃ (y 1) • (-(η₃b i (y - !₂[0, c.2.2]))) + c₃_f y)) := by
      refine floerWeakEquation_unique_ae Cτ_conn (A.P₁.c.tube true |>.frame (0 : FloerTime)).symm ?_ hw_op hw_sum
      filter_upwards [hξG_ae] with y hy
      rw [hy]; rfl
    -- Representative of `F.family.Ψ τ (F.M τ (F.G τ bi).1)`
    obtain ⟨ηM, hηM_rel, hηM_ae⟩ := F.M_rep τ bi.1.1.1 bi.2.1.1.1 bi.2.2.1.1
      (η₁b i) (η₂b i) (η₃b i) (hη₁b i) (hη₂b i) (hη₃b i)
    have hM_rel' : (F.family.tgt τ).rel (F.family.Ψ τ (F.M τ (F.G τ bi).1)) ηM := by
      rwa [F.G_aux τ bi]
    -- Total residual `y_res` and its representative `ηOp + ηM`
    let y_res : F.family.Ys τ :=
      F.family.Ψ τ (stabilizedValue (F.path τ).val (F.M τ).toLinearMap (F.G τ bi))
    have hy_res_eq : y_res =
        F.family.op τ (F.family.Φ τ (F.G τ bi).2) + F.family.Ψ τ (F.M τ (F.G τ bi).1) := by
      change F.family.Ψ τ (F.M τ (F.G τ bi).1 + (F.path τ).val (F.G τ bi).2) = _
      rw [map_add, F.family.path_eq τ]
      simp only [conjugated, ContinuousLinearMap.comp_apply, ContinuousLinearEquiv.coe_coe,
        ContinuousLinearEquiv.apply_symm_apply, add_comm]
      rfl
    have hη_res_rel : (F.family.tgt τ).rel y_res (ηOp + ηM) := by
      rw [hy_res_eq]
      exact (F.family.tgt τ).isRealization.rel_add _ _ _ _ hηOp_rel hM_rel'
    -- Cancellation of `η₁b, η₂b, η₃b`!
    have hη_res_ae : AEEqOnPlane (ηOp + ηM) (fun y =>
        c₁_f y + c₂_f y + c₃_f y) := by
      filter_upwards [hηOp_ae, hηM_ae] with y hop hm
      change ηOp y + ηM y = _
      rw [hop, hm]
      have hc1 : φ₁ (y 1) • (-(η₁b i (y - !₂[0, c.1]))) + η₁b i (y - !₂[0, c.1]) = 0 := by
        by_cases h : (D.R₀ : ℝ) ≤ |(y - !₂[0, c.1]) 1|
        · dsimp only [η₁b]; rw [hη₁b_supp i _ h, neg_zero, smul_zero, add_zero]
        · have hlt := abs_lt.mp (lt_of_not_ge h)
          have h1 : (y - !₂[0, c.1]) 1 = y 1 - c.1 := rfl
          rw [h1] at hlt
          have hφ : φ₁ (y 1) = 1 := Real.smoothTransition.one_of_one_le (by
            dsimp only [mid₁₂]; dsimp only [g₁₂] at hg12_R; linarith [hlt.1, Nat.cast_nonneg (α := ℝ) D.R₀])
          rw [hφ, one_smul, neg_add_cancel]
      have hc2 : φ₂ (y 1) • (-(η₂b i (y - !₂[0, c.2.1]))) + η₂b i (y - !₂[0, c.2.1]) = 0 := by
        by_cases h : (D.R₀ : ℝ) ≤ |(y - !₂[0, c.2.1]) 1|
        · dsimp only [η₂b]; rw [hη₂b_supp i _ h, neg_zero, smul_zero, add_zero]
        · have hlt := abs_lt.mp (lt_of_not_ge h)
          have h1 : (y - !₂[0, c.2.1]) 1 = y 1 - c.2.1 := rfl
          rw [h1] at hlt
          have hφ : φ₂ (y 1) = 1 := by
            unfold φ₂ floerCut
            rw [Real.smoothTransition.one_of_one_le (by
              dsimp only [mid₁₂]; dsimp only [g₁₂] at hg12_R; linarith [hlt.2, Nat.cast_nonneg (α := ℝ) D.R₀]),
              Real.smoothTransition.one_of_one_le (by
              dsimp only [mid₂₃]; dsimp only [g₂₃] at hg23_R; linarith [hlt.1, Nat.cast_nonneg (α := ℝ) D.R₀]),
              mul_one]
          rw [hφ, one_smul, neg_add_cancel]
      have hc3 : φ₃ (y 1) • (-(η₃b i (y - !₂[0, c.2.2]))) + η₃b i (y - !₂[0, c.2.2]) = 0 := by
        by_cases h : (D.R₀ : ℝ) ≤ |(y - !₂[0, c.2.2]) 1|
        · dsimp only [η₃b]; rw [hη₃b_supp i _ h, neg_zero, smul_zero, add_zero]
        · have hlt := abs_lt.mp (lt_of_not_ge h)
          have h1 : (y - !₂[0, c.2.2]) 1 = y 1 - c.2.2 := rfl
          rw [h1] at hlt
          have hφ : φ₃ (y 1) = 1 := Real.smoothTransition.one_of_one_le (by
            dsimp only [mid₂₃]; dsimp only [g₂₃] at hg23_R; linarith [hlt.2, Nat.cast_nonneg (α := ℝ) D.R₀])
          rw [hφ, one_smul, neg_add_cancel]
      have hre : ∀ (a₁ b₁ a₂ b₂ a₃ b₃ d₁ d₂ d₃ : PlaneCoord →L[ℝ] T.E),
          a₁ + d₁ = 0 → a₂ + d₂ = 0 → a₃ + d₃ = 0 →
          ((a₁ + b₁) + (a₂ + b₂) + (a₃ + b₃)) + (d₁ + d₂ + d₃) = b₁ + b₂ + b₃ := by
        intro a₁ b₁ a₂ b₂ a₃ b₃ d₁ d₂ d₃ h1 h2 h3
        calc ((a₁ + b₁) + (a₂ + b₂) + (a₃ + b₃)) + (d₁ + d₂ + d₃)
            = (a₁ + d₁) + (a₂ + d₂) + (a₃ + d₃) + (b₁ + b₂ + b₃) := by abel
          _ = b₁ + b₂ + b₃ := by rw [h1, h2, h3, zero_add, zero_add, zero_add]
      exact hre _ _ _ _ _ _ _ _ _ hc1 hc2 hc3
    -- Helper: derivatives of `φ₁, φ₂, φ₃` vanish outside their width-1 transition strips
    have hφ₁_d0 : ∀ s : ℝ, s < mid₁₂ + 1 ∨ mid₁₂ + 2 < s → deriv φ₁ s = 0 := fun s hs => by
      have heq : φ₁ = stepUp (mid₁₂ + 1) := by funext t; unfold φ₁ floerCut stepUp; congr 1; ring
      rw [heq]; exact deriv_stepUp_zero_outside (by rcases hs with h | h <;> [left; right] <;> linarith)
    have hφ₃_d0 : ∀ s : ℝ, s < mid₂₃ - 2 ∨ mid₂₃ - 1 < s → deriv φ₃ s = 0 := fun s hs => by
      have h1 : deriv φ₃ s = -(deriv (stepUp (1 - mid₂₃)) (-s)) := by
        have heq : φ₃ = fun t => stepUp (1 - mid₂₃) (-t) := by
          funext t; unfold φ₃ floerCut stepUp; congr 1; ring
        rw [heq, deriv_comp_neg]
      rw [h1, deriv_stepUp_zero_outside (by rcases hs with h | h <;> [right; left] <;> linarith), neg_zero]
    have hφ₂_d_eq : ∀ s : ℝ, deriv φ₂ s =
        deriv (fun t => floerCut (mid₁₂ - t)) s + deriv (fun t => floerCut (t - mid₂₃)) s := by
      intro s
      have hca : ContDiff ℝ ∞ (fun t => floerCut (mid₁₂ - t)) :=
        Real.smoothTransition.contDiff.comp ((contDiff_const.sub contDiff_id).sub contDiff_const)
      have hcb : ContDiff ℝ ∞ (fun t => floerCut (t - mid₂₃)) :=
        Real.smoothTransition.contDiff.comp ((contDiff_id.sub contDiff_const).sub contDiff_const)
      have hcd_a : DifferentiableAt ℝ (fun t => floerCut (mid₁₂ - t)) s :=
        (hca.differentiable (by simp)) s
      have hcd_b : DifferentiableAt ℝ (fun t => floerCut (t - mid₂₃)) s :=
        (hcb.differentiable (by simp)) s
      change deriv (fun t => floerCut (mid₁₂ - t) * floerCut (t - mid₂₃)) s = _
      rw [deriv_mul hcd_a hcd_b]
      have h1 : deriv (fun t => floerCut (mid₁₂ - t)) s * floerCut (s - mid₂₃) =
          deriv (fun t => floerCut (mid₁₂ - t)) s := by
        by_cases hs : mid₁₂ - 2 ≤ s ∧ s ≤ mid₁₂ - 1
        · have hfc : floerCut (s - mid₂₃) = 1 := Real.smoothTransition.one_of_one_le (by
            dsimp only [mid₁₂, mid₂₃] at hs ⊢; dsimp only [g₁₂, g₂₃] at hg12_R hg23_R
            linarith [Nat.cast_nonneg (α := ℝ) D.R₀])
          rw [hfc, mul_one]
        · have hd : deriv (fun t => floerCut (mid₁₂ - t)) s = 0 := by
            have h1' : deriv (fun t => floerCut (mid₁₂ - t)) s = -(deriv (stepUp (1 - mid₁₂)) (-s)) := by
              have heq : (fun t => floerCut (mid₁₂ - t)) = fun t => stepUp (1 - mid₁₂) (-t) := by
                funext t; unfold floerCut stepUp; congr 1; ring
              rw [heq, deriv_comp_neg]
            have hor : s < mid₁₂ - 2 ∨ mid₁₂ - 1 < s := by by_contra h; push_neg at h; exact hs h
            rw [h1', deriv_stepUp_zero_outside (by rcases hor with h | h <;> [right; left] <;> linarith), neg_zero]
          rw [hd, zero_mul]
      have h2 : floerCut (mid₁₂ - s) * deriv (fun t => floerCut (t - mid₂₃)) s =
          deriv (fun t => floerCut (t - mid₂₃)) s := by
        by_cases hs : mid₂₃ + 1 ≤ s ∧ s ≤ mid₂₃ + 2
        · have hfc : floerCut (mid₁₂ - s) = 1 := Real.smoothTransition.one_of_one_le (by
            dsimp only [mid₁₂, mid₂₃] at hs ⊢; dsimp only [g₁₂, g₂₃] at hg12_R hg23_R
            linarith [Nat.cast_nonneg (α := ℝ) D.R₀])
          rw [hfc, one_mul]
        · have hd : deriv (fun t => floerCut (t - mid₂₃)) s = 0 := by
            have heq : (fun t => floerCut (t - mid₂₃)) = stepUp (mid₂₃ + 1) := by
              funext t; unfold floerCut stepUp; congr 1; ring
            have hor : s < mid₂₃ + 1 ∨ mid₂₃ + 2 < s := by by_contra h; push_neg at h; exact hs h
            rw [heq, deriv_stepUp_zero_outside (by rcases hor with h | h <;> [left; right] <;> linarith)]
          rw [hd, mul_zero]
      rw [h1, h2]
    have hφ₂_d0 : ∀ s : ℝ, (s < mid₂₃ + 1 ∨ mid₂₃ + 2 < s) → (s < mid₁₂ - 2 ∨ mid₁₂ - 1 < s) →
        deriv φ₂ s = 0 := fun s h23 h12 => by
      rw [hφ₂_d_eq s]
      have ha : deriv (fun t => floerCut (mid₁₂ - t)) s = 0 := by
        have h1' : deriv (fun t => floerCut (mid₁₂ - t)) s = -(deriv (stepUp (1 - mid₁₂)) (-s)) := by
          have heq : (fun t => floerCut (mid₁₂ - t)) = fun t => stepUp (1 - mid₁₂) (-t) := by
            funext t; unfold floerCut stepUp; congr 1; ring
          rw [heq, deriv_comp_neg]
        rw [h1', deriv_stepUp_zero_outside (by rcases h12 with h | h <;> [right; left] <;> linarith), neg_zero]
      have hb : deriv (fun t => floerCut (t - mid₂₃)) s = 0 := by
        have heq : (fun t => floerCut (t - mid₂₃)) = stepUp (mid₂₃ + 1) := by
          funext t; unfold floerCut stepUp; congr 1; ring
        rw [heq, deriv_stepUp_zero_outside (by rcases h23 with h | h <;> [left; right] <;> linarith)]
      rw [ha, hb, add_zero]
    -- Extract the three components of `ops.CutY y_res` via `ops.CutY_rep`
    obtain ⟨hcut1, hcut2, hcut3⟩ := ops.CutY_rep y_res (ηOp + ηM) hη_res_rel
    -- Component 1 norm bound
    have hnorm1 : ‖(ops.CutY y_res).1‖ ≤ E₁b i M_tail := by
      rw [A.P₁.mt.isRealization.norm_rep _ _ hcut1]
      have hae1 : AEEqOnPlane (fun z => chi1 c (z 1 + c.1) • (ηOp + ηM) (z + !₂[0, c.1]))
          (commForm x₁.raw (fun s => floerCut (s - (-g₁₂))) (ξ₁b i)) := by
        have hsh := (measurePreserving_add_right volume !₂[0, c.1]).quasiMeasurePreserving.ae hη_res_ae
        filter_upwards [hsh] with z hz
        rw [hz]
        dsimp only [c₁_f, c₂_f, c₃_f]
        have h1_c : (z + !₂[0, c.1]) 1 = z 1 + c.1 := rfl
        have hsh1 : (z + !₂[0, c.1]) - !₂[0, c.1] = z := add_sub_cancel_right z !₂[0, c.1]
        by_cases hs : mid₁₂ + 1 ≤ z 1 + c.1 ∧ z 1 + c.1 ≤ mid₁₂ + 2
        · have hchi : chi1 c (z 1 + c.1) = 1 := chi1_one_of_le c (by dsimp only [mid₁₂] at hs; linarith [hs.1])
          have hd2 : deriv φ₂ (z 1 + c.1) = 0 := hφ₂_d0 _
            (Or.inr (by dsimp only [mid₁₂, mid₂₃] at hs ⊢; dsimp only [g₁₂, g₂₃] at hg12_R hg23_R; linarith [Nat.cast_nonneg (α := ℝ) D.R₀]))
            (Or.inr (by linarith [hs.1]))
          have hd3 : deriv φ₃ (z 1 + c.1) = 0 := hφ₃_d0 _
            (Or.inr (by dsimp only [mid₁₂, mid₂₃] at hs ⊢; dsimp only [g₁₂, g₂₃] at hg12_R hg23_R; linarith [Nat.cast_nonneg (α := ℝ) D.R₀]))
          have hag := hAg₁ (z 1 + c.1) (by
            dsimp only [mid₁₂] at hs; dsimp only [g₁₂] at hg12_R; linarith [Nat.cast_nonneg (α := ℝ) D.R₀])
          have hJ : xτ.raw.path.J (z 1 + c.1) = x₁.raw.path.J (z 1) := by
            change (F.family.stage τ).path.J (z 1 + c.1) = D.m₁.stage.path.J (z 1)
            rw [hag.2.1]; congr 1; ring
          have hlift : xτ.raw.liftMap (z + !₂[0, c.1]) = x₁.raw.liftMap z := by
            change (F.family.stage τ).map.u (((z + !₂[0, c.1]) 0 : FloerTime), (z + !₂[0, c.1]) 1) =
              D.m₁.stage.map.u ((z 0 : FloerTime), z 1)
            have h0 : (z + !₂[0, c.1]) 0 = z 0 := by change z 0 + 0 = z 0; ring
            rw [h0, h1_c, hag.2.2]; congr 2; ring
          have hder : deriv φ₁ (z 1 + c.1) = deriv (fun s => floerCut (s - (-g₁₂))) (z 1) := by
            have hfun : (fun s => floerCut (s - (-g₁₂))) = fun s => φ₁ (s + c.1) := by
              funext s; unfold φ₁; congr 1; dsimp only [g₁₂, mid₁₂]; ring
            rw [hfun, deriv_comp_add_const]
          have hEndo : ((x₁.raw.path.J (z 1)).endo (xτ.raw.liftMap (z + !₂[0, c.1]))) (ξ₁b i z) =
              ((x₁.raw.path.J (z 1)).endo (x₁.raw.liftMap z)) (ξ₁b i z) :=
            congrArg (fun m : T.M => ((x₁.raw.path.J (z 1)).endo m) (ξ₁b i z)) hlift
          refine ContinuousLinearMap.ext fun v => ?_
          simp only [hchi, one_smul, ContinuousLinearMap.add_apply, commForm, h1_c, hsh1,
            hd2, hd3, hJ, hder, zero_div, zero_smul, ContinuousLinearMap.zero_apply, add_zero]
          exact congrArg (fun w : T.E =>
            ((deriv (fun s => floerCut (s - (-g₁₂))) (z 1) / 2) •
              ((EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).smulRight (ξ₁b i z) -
                (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).smulRight w)) v) hEndo
        · have hor : z 1 + c.1 < mid₁₂ + 1 ∨ mid₁₂ + 2 < z 1 + c.1 := by
            by_contra h; push_neg at h; exact hs h
          have hd1 : deriv φ₁ (z 1 + c.1) = 0 := hφ₁_d0 _ hor
          have hd1' : deriv (fun s => floerCut (s - (-g₁₂))) (z 1) = 0 := by
            have hfun : (fun s => floerCut (s - (-g₁₂))) = fun s => φ₁ (s + c.1) := by
              funext s; unfold φ₁; congr 1; dsimp only [g₁₂, mid₁₂]; ring
            rw [hfun, deriv_comp_add_const]; exact hd1
          by_cases hchi0 : z 1 + c.1 ≤ mid₁₂ - 1 / 2
          · have hchi : chi1 c (z 1 + c.1) = 0 := chi1_zero_of_le c hchi0
            refine ContinuousLinearMap.ext fun v => ?_
            simp only [hchi, zero_smul, commForm, hd1', zero_div, ContinuousLinearMap.zero_apply]
            try exact (ContinuousLinearMap.zero_apply v).symm
          · have hgt : mid₁₂ - 1 / 2 < z 1 + c.1 := lt_of_not_ge hchi0
            have hd2 : deriv φ₂ (z 1 + c.1) = 0 := hφ₂_d0 _
              (Or.inr (by dsimp only [mid₁₂, mid₂₃] at hgt ⊢; dsimp only [g₁₂, g₂₃] at hg12_R hg23_R; linarith [Nat.cast_nonneg (α := ℝ) D.R₀]))
              (Or.inr (by linarith))
            have hd3 : deriv φ₃ (z 1 + c.1) = 0 := hφ₃_d0 _
              (Or.inr (by dsimp only [mid₁₂, mid₂₃] at hgt ⊢; dsimp only [g₁₂, g₂₃] at hg12_R hg23_R; linarith [Nat.cast_nonneg (α := ℝ) D.R₀]))
            refine ContinuousLinearMap.ext fun v => ?_
            simp only [commForm, h1_c, hd1, hd1', hd2, hd3, zero_div, zero_smul,
              ContinuousLinearMap.add_apply, ContinuousLinearMap.smul_apply,
              ContinuousLinearMap.zero_apply, add_zero, smul_zero]
            try exact (ContinuousLinearMap.zero_apply v).symm
      rw [targetNorm_congr_ae A.P₁.mt.choice hae1]
      have hu1 : (D.R₀ : ℝ) + 3 ≤ g₁₂ - 2 := by linarith [Nat.cast_nonneg (α := ℝ) D.R₀]
      have hbd1 := hE₁b_bd i (g₁₂ - 2) hu1 (fun s => floerCut (s - (-g₁₂)))
        (Real.smoothTransition.contDiff.comp ((contDiff_id.sub contDiff_const).sub contDiff_const))
        (fun t ht => by
          simp only [Bool.false_eq_true, ↓reduceIte] at ht
          have heq : (fun s => floerCut (s - (-g₁₂))) = stepUp (1 - g₁₂) := by
            funext s; unfold floerCut stepUp; congr 1; ring
          rw [heq]; exact deriv_stepUp_zero_outside (Or.inr (by linarith)))
        (hfc_pos (-g₁₂))
      exact hbd1.trans (hE₁b_anti i M_tail (g₁₂ - 2) hM_tail_ge (by linarith [hg12_tail]))
    -- Component 3 norm bound
    have hnorm3 : ‖(ops.CutY y_res).2.2‖ ≤ E₃b i M_tail := by
      rw [A.P₃.mt.isRealization.norm_rep _ _ hcut3]
      have hae3 : AEEqOnPlane (fun z => chi3 c (z 1 + c.2.2) • (ηOp + ηM) (z + !₂[0, c.2.2]))
          (commForm x₃.raw (fun s => floerCut (g₂₃ - s)) (ξ₃b i)) := by
        have hsh := (measurePreserving_add_right volume !₂[0, c.2.2]).quasiMeasurePreserving.ae hη_res_ae
        filter_upwards [hsh] with z hz
        rw [hz]
        dsimp only [c₁_f, c₂_f, c₃_f]
        have h1_c : (z + !₂[0, c.2.2]) 1 = z 1 + c.2.2 := rfl
        have hsh3 : (z + !₂[0, c.2.2]) - !₂[0, c.2.2] = z := add_sub_cancel_right z !₂[0, c.2.2]
        by_cases hs : mid₂₃ - 2 ≤ z 1 + c.2.2 ∧ z 1 + c.2.2 ≤ mid₂₃ - 1
        · have hchi : chi3 c (z 1 + c.2.2) = 1 := chi3_one_of_le c (by dsimp only [mid₂₃] at hs; linarith [hs.2])
          have hd1 : deriv φ₁ (z 1 + c.2.2) = 0 := hφ₁_d0 _
            (Or.inl (by dsimp only [mid₁₂, mid₂₃] at hs ⊢; dsimp only [g₁₂, g₂₃] at hg12_R hg23_R; linarith [Nat.cast_nonneg (α := ℝ) D.R₀]))
          have hd2 : deriv φ₂ (z 1 + c.2.2) = 0 := hφ₂_d0 _
            (Or.inl (by linarith [hs.2]))
            (Or.inl (by dsimp only [mid₁₂, mid₂₃] at hs ⊢; dsimp only [g₁₂, g₂₃] at hg12_R hg23_R; linarith [Nat.cast_nonneg (α := ℝ) D.R₀]))
          have hag := hAg₃ (z 1 + c.2.2) (by
            dsimp only [mid₂₃] at hs; dsimp only [g₂₃] at hg23_R; linarith [Nat.cast_nonneg (α := ℝ) D.R₀])
          have hJ : xτ.raw.path.J (z 1 + c.2.2) = x₃.raw.path.J (z 1) := by
            change (F.family.stage τ).path.J (z 1 + c.2.2) = D.m₃.stage.path.J (z 1)
            rw [hag.2.1]; congr 1; ring
          have hlift : xτ.raw.liftMap (z + !₂[0, c.2.2]) = x₃.raw.liftMap z := by
            change (F.family.stage τ).map.u (((z + !₂[0, c.2.2]) 0 : FloerTime), (z + !₂[0, c.2.2]) 1) =
              D.m₃.stage.map.u ((z 0 : FloerTime), z 1)
            have h0 : (z + !₂[0, c.2.2]) 0 = z 0 := by change z 0 + 0 = z 0; ring
            rw [h0, h1_c, hag.2.2]; congr 2; ring
          have hder : deriv φ₃ (z 1 + c.2.2) = deriv (fun s => floerCut (g₂₃ - s)) (z 1) := by
            have hfun : (fun s => floerCut (g₂₃ - s)) = fun s => φ₃ (s + c.2.2) := by
              funext s; unfold φ₃; congr 1; dsimp only [g₂₃, mid₂₃]; ring
            rw [hfun, deriv_comp_add_const]
          have hEndo : ((x₃.raw.path.J (z 1)).endo (xτ.raw.liftMap (z + !₂[0, c.2.2]))) (ξ₃b i z) =
              ((x₃.raw.path.J (z 1)).endo (x₃.raw.liftMap z)) (ξ₃b i z) :=
            congrArg (fun m : T.M => ((x₃.raw.path.J (z 1)).endo m) (ξ₃b i z)) hlift
          refine ContinuousLinearMap.ext fun v => ?_
          simp only [hchi, one_smul, ContinuousLinearMap.add_apply, commForm, h1_c, hsh3,
            hd1, hd2, hJ, hder, zero_div, zero_smul, ContinuousLinearMap.zero_apply, zero_add]
          exact congrArg (fun w : T.E =>
            ((deriv (fun s => floerCut (g₂₃ - s)) (z 1) / 2) •
              ((EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).smulRight (ξ₃b i z) -
                (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).smulRight w)) v) hEndo
        · have hor : z 1 + c.2.2 < mid₂₃ - 2 ∨ mid₂₃ - 1 < z 1 + c.2.2 := by
            by_contra h; push_neg at h; exact hs h
          have hd3 : deriv φ₃ (z 1 + c.2.2) = 0 := hφ₃_d0 _ hor
          have hd3' : deriv (fun s => floerCut (g₂₃ - s)) (z 1) = 0 := by
            have hfun : (fun s => floerCut (g₂₃ - s)) = fun s => φ₃ (s + c.2.2) := by
              funext s; unfold φ₃; congr 1; dsimp only [g₂₃, mid₂₃]; ring
            rw [hfun, deriv_comp_add_const]; exact hd3
          by_cases hchi0 : mid₂₃ + 1 / 2 ≤ z 1 + c.2.2
          · have hchi : chi3 c (z 1 + c.2.2) = 0 := chi3_zero_of_le c hchi0
            refine ContinuousLinearMap.ext fun v => ?_
            simp only [hchi, zero_smul, commForm, hd3', zero_div, ContinuousLinearMap.zero_apply]
            try exact (ContinuousLinearMap.zero_apply v).symm
          · have hlt : z 1 + c.2.2 < mid₂₃ + 1 / 2 := lt_of_not_ge hchi0
            have hd1 : deriv φ₁ (z 1 + c.2.2) = 0 := hφ₁_d0 _
              (Or.inl (by dsimp only [mid₁₂, mid₂₃] at hlt ⊢; dsimp only [g₁₂, g₂₃] at hg12_R hg23_R; linarith [Nat.cast_nonneg (α := ℝ) D.R₀]))
            have hd2 : deriv φ₂ (z 1 + c.2.2) = 0 := hφ₂_d0 _
              (Or.inl (by linarith))
              (Or.inl (by dsimp only [mid₁₂, mid₂₃] at hlt ⊢; dsimp only [g₁₂, g₂₃] at hg12_R hg23_R; linarith [Nat.cast_nonneg (α := ℝ) D.R₀]))
            refine ContinuousLinearMap.ext fun v => ?_
            simp only [commForm, h1_c, hd1, hd2, hd3, hd3', zero_div, zero_smul,
              ContinuousLinearMap.add_apply, ContinuousLinearMap.smul_apply,
              ContinuousLinearMap.zero_apply, add_zero, smul_zero]
            try exact (ContinuousLinearMap.zero_apply v).symm
      rw [targetNorm_congr_ae A.P₃.mt.choice hae3]
      have hu3 : (D.R₀ : ℝ) + 3 ≤ g₂₃ - 2 := by linarith [Nat.cast_nonneg (α := ℝ) D.R₀]
      have hbd3 := hE₃b_bd i (g₂₃ - 2) hu3 (fun s => floerCut (g₂₃ - s))
        (Real.smoothTransition.contDiff.comp ((contDiff_const.sub contDiff_id).sub contDiff_const))
        (fun t ht => by
          simp only [↓reduceIte] at ht
          have h1' : deriv (fun s => floerCut (g₂₃ - s)) t = -(deriv (stepUp (1 - g₂₃)) (-t)) := by
            have heq : (fun s => floerCut (g₂₃ - s)) = fun s => stepUp (1 - g₂₃) (-s) := by
              funext s; unfold floerCut stepUp; congr 1; ring
            rw [heq, deriv_comp_neg]
          rw [h1', deriv_stepUp_zero_outside (Or.inr (by linarith)), neg_zero])
        (hfc_neg g₂₃)
      exact hbd3.trans (hE₃b_anti i M_tail (g₂₃ - 2) hM_tail_ge (by linarith [hg23_tail]))
    -- Component 2 norm bound (splits cleanly into `true` tail `[g₁₂ - 2, g₁₂ - 1]` and `false` tail `[-g₂₃ + 1, -g₂₃ + 2]`)
    have hnorm2 : ‖(ops.CutY y_res).2.1‖ ≤ E₂pb i M_tail + E₂nb i M_tail := by
      rw [A.P₂.mt.isRealization.norm_rep _ _ hcut2]
      let η₂p : FloerForms x₂.raw := commForm x₂.raw (fun s => floerCut (g₁₂ - s)) (ξ₂b i)
      let η₂n : FloerForms x₂.raw := commForm x₂.raw (fun s => floerCut (s - (-g₂₃))) (ξ₂b i)
      have hae2 : AEEqOnPlane (fun z => chi2 c (z 1 + c.2.1) • (ηOp + ηM) (z + !₂[0, c.2.1]))
          (fun z => η₂p z + η₂n z) := by
        have hsh := (measurePreserving_add_right volume !₂[0, c.2.1]).quasiMeasurePreserving.ae hη_res_ae
        filter_upwards [hsh] with z hz
        rw [hz]
        dsimp only [c₁_f, c₂_f, c₃_f]
        have h1_c : (z + !₂[0, c.2.1]) 1 = z 1 + c.2.1 := rfl
        have hsh2 : (z + !₂[0, c.2.1]) - !₂[0, c.2.1] = z := add_sub_cancel_right z !₂[0, c.2.1]
        have hder_split : deriv φ₂ (z 1 + c.2.1) =
            deriv (fun s => floerCut (g₁₂ - s)) (z 1) +
            deriv (fun s => floerCut (s - (-g₂₃))) (z 1) := by
          rw [hφ₂_d_eq (z 1 + c.2.1)]
          congr 1
          · have hfun : (fun s => floerCut (g₁₂ - s)) = fun s => floerCut (mid₁₂ - (s + c.2.1)) := by
              funext s; congr 1; dsimp only [g₁₂, mid₁₂]; ring
            rw [hfun, deriv_comp_add_const (fun t => floerCut (mid₁₂ - t)) c.2.1 (z 1)]
          · have hfun : (fun s => floerCut (s - (-g₂₃))) = fun s => floerCut ((s + c.2.1) - mid₂₃) := by
              funext s; congr 1; dsimp only [g₂₃, mid₂₃]; ring
            rw [hfun, deriv_comp_add_const (fun t => floerCut (t - mid₂₃)) c.2.1 (z 1)]
        by_cases hs : (mid₂₃ + 1 ≤ z 1 + c.2.1 ∧ z 1 + c.2.1 ≤ mid₂₃ + 2) ∨
                      (mid₁₂ - 2 ≤ z 1 + c.2.1 ∧ z 1 + c.2.1 ≤ mid₁₂ - 1)
        · have hchi : chi2 c (z 1 + c.2.1) = 1 := by
            rcases hs with h | h
            · exact chi2_one_of_mem c (by dsimp only [mid₂₃] at h; linarith [h.1]) (by
                dsimp only [mid₁₂, mid₂₃] at h ⊢; dsimp only [g₁₂, g₂₃] at hg12_R hg23_R; linarith [Nat.cast_nonneg (α := ℝ) D.R₀])
            · exact chi2_one_of_mem c (by
                dsimp only [mid₁₂, mid₂₃] at h ⊢; dsimp only [g₁₂, g₂₃] at hg12_R hg23_R; linarith [Nat.cast_nonneg (α := ℝ) D.R₀]) (by dsimp only [mid₁₂] at h; linarith [h.2])
          have hd1 : deriv φ₁ (z 1 + c.2.1) = 0 := hφ₁_d0 _ (Or.inl (by
            rcases hs with h | h
            · dsimp only [mid₁₂, mid₂₃] at h ⊢; dsimp only [g₁₂, g₂₃] at hg12_R hg23_R; linarith [Nat.cast_nonneg (α := ℝ) D.R₀]
            · linarith [h.2]))
          have hd3 : deriv φ₃ (z 1 + c.2.1) = 0 := hφ₃_d0 _ (Or.inr (by
            rcases hs with h | h
            · linarith [h.1]
            · dsimp only [mid₁₂, mid₂₃] at h ⊢; dsimp only [g₁₂, g₂₃] at hg12_R hg23_R; linarith [Nat.cast_nonneg (α := ℝ) D.R₀]))
          have hag := hAg₂ (z 1 + c.2.1) (by
            rcases hs with h | h
            · dsimp only [mid₂₃] at h; dsimp only [g₂₃] at hg23_R; linarith [Nat.cast_nonneg (α := ℝ) D.R₀]
            · dsimp only [mid₁₂] at h; dsimp only [g₁₂, g₂₃] at hg12_R hg23_R; linarith [Nat.cast_nonneg (α := ℝ) D.R₀]) (by
            rcases hs with h | h
            · dsimp only [mid₂₃] at h; dsimp only [g₁₂, g₂₃] at hg12_R hg23_R; linarith [Nat.cast_nonneg (α := ℝ) D.R₀]
            · dsimp only [mid₁₂] at h; dsimp only [g₁₂] at hg12_R; linarith [Nat.cast_nonneg (α := ℝ) D.R₀])
          have hJ : xτ.raw.path.J (z 1 + c.2.1) = x₂.raw.path.J (z 1) := by
            change (F.family.stage τ).path.J (z 1 + c.2.1) = D.m₂.stage.path.J (z 1)
            rw [hag.2.1]; congr 1; ring
          have hlift : xτ.raw.liftMap (z + !₂[0, c.2.1]) = x₂.raw.liftMap z := by
            change (F.family.stage τ).map.u (((z + !₂[0, c.2.1]) 0 : FloerTime), (z + !₂[0, c.2.1]) 1) =
              D.m₂.stage.map.u ((z 0 : FloerTime), z 1)
            have h0 : (z + !₂[0, c.2.1]) 0 = z 0 := by change z 0 + 0 = z 0; ring
            rw [h0, h1_c, hag.2.2]; congr 2; ring
          have hEndo : ((x₂.raw.path.J (z 1)).endo (xτ.raw.liftMap (z + !₂[0, c.2.1]))) (ξ₂b i z) =
              ((x₂.raw.path.J (z 1)).endo (x₂.raw.liftMap z)) (ξ₂b i z) :=
            congrArg (fun m : T.M => ((x₂.raw.path.J (z 1)).endo m) (ξ₂b i z)) hlift
          refine ContinuousLinearMap.ext fun v => ?_
          simp only [hchi, one_smul, ContinuousLinearMap.add_apply, η₂p, η₂n, commForm, h1_c,
            hsh2, hd1, hd3, hJ, hder_split, zero_div, zero_smul,
            ContinuousLinearMap.zero_apply, zero_add, add_zero, add_div, add_smul]
          exact congrArg (fun w : T.E =>
            ((deriv (fun s => floerCut (g₁₂ - s)) (z 1) / 2) •
              ((EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).smulRight (ξ₂b i z) -
                (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).smulRight w)) v +
            ((deriv (fun s => floerCut (s - (-g₂₃))) (z 1) / 2) •
              ((EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).smulRight (ξ₂b i z) -
                (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).smulRight w)) v) hEndo
        · push_neg at hs
          have h23 : z 1 + c.2.1 < mid₂₃ + 1 ∨ mid₂₃ + 2 < z 1 + c.2.1 := by
            by_cases h : z 1 + c.2.1 < mid₂₃ + 1
            · exact Or.inl h
            · exact Or.inr (hs.1 (le_of_not_lt h))
          have h12 : z 1 + c.2.1 < mid₁₂ - 2 ∨ mid₁₂ - 1 < z 1 + c.2.1 := by
            by_cases h : z 1 + c.2.1 < mid₁₂ - 2
            · exact Or.inl h
            · exact Or.inr (hs.2 (le_of_not_lt h))
          have hd2 : deriv φ₂ (z 1 + c.2.1) = 0 := hφ₂_d0 _ h23 h12
          have hd2p : deriv (fun s => floerCut (g₁₂ - s)) (z 1) = 0 := by
            have h1' : deriv (fun s => floerCut (g₁₂ - s)) (z 1) = -(deriv (stepUp (1 - g₁₂)) (-(z 1))) := by
              have heq : (fun s => floerCut (g₁₂ - s)) = fun s => stepUp (1 - g₁₂) (-s) := by
                funext s; unfold floerCut stepUp; congr 1; ring
              rw [heq, deriv_comp_neg]
            rw [h1', deriv_stepUp_zero_outside (by
              dsimp only [mid₁₂] at h12; dsimp only [g₁₂]
              rcases h12 with h | h <;> [right; left] <;> linarith), neg_zero]
          have hd2n : deriv (fun s => floerCut (s - (-g₂₃))) (z 1) = 0 := by
            have heq : (fun s => floerCut (s - (-g₂₃))) = stepUp (1 - g₂₃) := by
              funext s; unfold floerCut stepUp; congr 1; ring
            rw [heq, deriv_stepUp_zero_outside (by
              dsimp only [mid₂₃] at h23; dsimp only [g₂₃]
              rcases h23 with h | h <;> [left; right] <;> linarith)]
          by_cases hchi0 : z 1 + c.2.1 ≤ mid₂₃ - 1 / 2 ∨ mid₁₂ + 1 / 2 ≤ z 1 + c.2.1
          · have hchi : chi2 c (z 1 + c.2.1) = 0 := by
              rcases hchi0 with h | h
              · exact chi2_zero_of_le c (by linarith [hgap₁₂, hgap₂₃, Nat.cast_nonneg (α := ℝ) D.R₀]) h
              · exact chi2_zero_of_ge c (by linarith [hgap₁₂, hgap₂₃, Nat.cast_nonneg (α := ℝ) D.R₀]) h
            refine ContinuousLinearMap.ext fun v => ?_
            simp only [hchi, zero_smul, ContinuousLinearMap.add_apply, η₂p, η₂n, commForm,
              hd2p, hd2n, zero_div, ContinuousLinearMap.zero_apply, add_zero]
            try exact (ContinuousLinearMap.zero_apply v).symm
          · push_neg at hchi0
            have hd1 : deriv φ₁ (z 1 + c.2.1) = 0 := hφ₁_d0 _ (Or.inl (by linarith [hchi0.2]))
            have hd3 : deriv φ₃ (z 1 + c.2.1) = 0 := hφ₃_d0 _ (Or.inr (by linarith [hchi0.1]))
            refine ContinuousLinearMap.ext fun v => ?_
            simp only [ContinuousLinearMap.add_apply, ContinuousLinearMap.smul_apply, η₂p, η₂n,
              commForm, h1_c, hd1, hd2, hd3, hd2p, hd2n, zero_div, zero_smul,
              ContinuousLinearMap.zero_apply, add_zero, smul_zero]
            try exact (ContinuousLinearMap.zero_apply v).symm
      rw [targetNorm_congr_ae A.P₂.mt.choice hae2]
      -- Since `η₂p` is supported in `[g₁₂ - 2, g₁₂ - 1]` and `η₂n` in `[-g₂₃ + 1, -g₂₃ + 2]`,
      -- `targetNorm (η₂p + η₂n) = targetNorm η₂p + targetNorm η₂n` directly!
      have hsplit_norm : A.P₂.mt.choice.targetNorm (fun z => η₂p z + η₂n z) =
          A.P₂.mt.choice.targetNorm η₂p + A.P₂.mt.choice.targetNorm η₂n := by
        rw [A.P₂.mt_choice]
        unfold FloerNormChoice.targetNorm FloerNormChoice.alongNorm
        have hzero_p : ∀ z : PlaneCoord, z 1 < g₁₂ - 2 → η₂p z = 0 := fun z hz => by
          have hd : deriv (fun s => floerCut (g₁₂ - s)) (z 1) = 0 := by
            have h1' : deriv (fun s => floerCut (g₁₂ - s)) (z 1) = -(deriv (stepUp (1 - g₁₂)) (-(z 1))) := by
              have heq : (fun s => floerCut (g₁₂ - s)) = fun s => stepUp (1 - g₁₂) (-s) := by
                funext s; unfold floerCut stepUp; congr 1; ring
              rw [heq, deriv_comp_neg]
            rw [h1', deriv_stepUp_zero_outside (Or.inr (by linarith)), neg_zero]
          refine ContinuousLinearMap.ext fun v => ?_
          simp only [η₂p, commForm, hd, zero_div, zero_smul, ContinuousLinearMap.zero_apply]
        have hzero_n : ∀ z : PlaneCoord, -(g₂₃ - 2) < z 1 → η₂n z = 0 := fun z hz => by
          have hd : deriv (fun s => floerCut (s - (-g₂₃))) (z 1) = 0 := by
            have heq : (fun s => floerCut (s - (-g₂₃))) = stepUp (1 - g₂₃) := by
              funext s; unfold floerCut stepUp; congr 1; ring
            rw [heq, deriv_stepUp_zero_outside (Or.inr (by linarith))]
          refine ContinuousLinearMap.ext fun v => ?_
          simp only [η₂n, commForm, hd, zero_div, zero_smul, ContinuousLinearMap.zero_apply]
        have hp0_sum : ∀ d j, chartSobolevNormVec (A.P₂.c.patch j).region (x₂.raw.k - 1) 2
            ((A.P₂.c.patch j).expr (fun z => (η₂p z + η₂n z) (planeDir d))) = 0 := fun d j =>
          chartSobolevNormVec_zero_of_eq_zero (A.P₂.c.patch j).isOpen_region _ fun z hz => by
            have hb := abs_lt.mp (A.P₂.patch_bound j z hz)
            simp only [FloerPatch.expr, FloerPatch.vCoord]
            rw [hzero_p z (by linarith [hb.2, Nat.cast_nonneg (α := ℝ) D.R₀]),
              hzero_n z (by linarith [hb.1, Nat.cast_nonneg (α := ℝ) D.R₀])]
            simp only [ContinuousLinearMap.add_apply, ContinuousLinearMap.zero_apply, add_zero,
              map_zero]
        have hp0_p : ∀ d j, chartSobolevNormVec (A.P₂.c.patch j).region (x₂.raw.k - 1) 2
            ((A.P₂.c.patch j).expr (fun z => η₂p z (planeDir d))) = 0 := fun d j =>
          chartSobolevNormVec_zero_of_eq_zero (A.P₂.c.patch j).isOpen_region _ fun z hz => by
            have hb := abs_lt.mp (A.P₂.patch_bound j z hz)
            simp only [FloerPatch.expr, FloerPatch.vCoord]
            rw [hzero_p z (by linarith [hb.2, Nat.cast_nonneg (α := ℝ) D.R₀])]
            simp only [ContinuousLinearMap.zero_apply, map_zero]
        have hp0_n : ∀ d j, chartSobolevNormVec (A.P₂.c.patch j).region (x₂.raw.k - 1) 2
            ((A.P₂.c.patch j).expr (fun z => η₂n z (planeDir d))) = 0 := fun d j =>
          chartSobolevNormVec_zero_of_eq_zero (A.P₂.c.patch j).isOpen_region _ fun z hz => by
            have hb := abs_lt.mp (A.P₂.patch_bound j z hz)
            simp only [FloerPatch.expr, FloerPatch.vCoord]
            rw [hzero_n z (by linarith [hb.1, Nat.cast_nonneg (α := ℝ) D.R₀])]
            simp only [ContinuousLinearMap.zero_apply, map_zero]
        have ht_true : ∀ d,
            floerTailNorm (x₂.raw.k - 1) x₂.raw.δ A.P₂.c.cut
              (x₂.raw.tubeExpr true (A.P₂.c.tube true) (fun z => (η₂p z + η₂n z) (planeDir d))) =
            floerTailNorm (x₂.raw.k - 1) x₂.raw.δ A.P₂.c.cut
              (x₂.raw.tubeExpr true (A.P₂.c.tube true) (fun z => η₂p z (planeDir d))) := fun d =>
          (floerTailNorm_eq_of_eq_on fun y hy => by
            have hy1 : (D.R₀ : ℝ) + 1 < y 1 := by rw [← A.P₂.cut_eq]; exact hy
            have h1 : (reflectAt true y) 1 = y 1 := by simp [reflectAt]
            simp only [FloerCylinderInput.tubeExpr, ContinuousLinearMap.add_apply,
              hzero_n (reflectAt true y) (by rw [h1]; linarith [Nat.cast_nonneg (α := ℝ) D.R₀]),
              ContinuousLinearMap.zero_apply, add_zero]).2
        have ht_false : ∀ d,
            floerTailNorm (x₂.raw.k - 1) x₂.raw.δ A.P₂.c.cut
              (x₂.raw.tubeExpr false (A.P₂.c.tube false) (fun z => (η₂p z + η₂n z) (planeDir d))) =
            floerTailNorm (x₂.raw.k - 1) x₂.raw.δ A.P₂.c.cut
              (x₂.raw.tubeExpr false (A.P₂.c.tube false) (fun z => η₂n z (planeDir d))) := fun d =>
          (floerTailNorm_eq_of_eq_on fun y hy => by
            have hy1 : (D.R₀ : ℝ) + 1 < y 1 := by rw [← A.P₂.cut_eq]; exact hy
            have h1 : (reflectAt false y) 1 = -(y 1) := by simp [reflectAt, planeDir]; ring
            simp only [FloerCylinderInput.tubeExpr, ContinuousLinearMap.add_apply,
              hzero_p (reflectAt false y) (by rw [h1]; linarith [Nat.cast_nonneg (α := ℝ) D.R₀]),
              ContinuousLinearMap.zero_apply, zero_add]).2
        have ht_p_false : ∀ d,
            floerTailNorm (x₂.raw.k - 1) x₂.raw.δ A.P₂.c.cut
              (x₂.raw.tubeExpr false (A.P₂.c.tube false) (fun z => η₂p z (planeDir d))) = 0 := fun d =>
          (floerTailNorm_zero_of_eq_zero fun y hy => by
            have hy1 : (D.R₀ : ℝ) + 1 < y 1 := by rw [← A.P₂.cut_eq]; exact hy
            have h1 : (reflectAt false y) 1 = -(y 1) := by simp [reflectAt, planeDir]; ring
            simp only [FloerCylinderInput.tubeExpr,
              hzero_p (reflectAt false y) (by rw [h1]; linarith [Nat.cast_nonneg (α := ℝ) D.R₀]),
              ContinuousLinearMap.zero_apply, map_zero]).2
        have ht_n_true : ∀ d,
            floerTailNorm (x₂.raw.k - 1) x₂.raw.δ A.P₂.c.cut
              (x₂.raw.tubeExpr true (A.P₂.c.tube true) (fun z => η₂n z (planeDir d))) = 0 := fun d =>
          (floerTailNorm_zero_of_eq_zero fun y hy => by
            have hy1 : (D.R₀ : ℝ) + 1 < y 1 := by rw [← A.P₂.cut_eq]; exact hy
            have h1 : (reflectAt true y) 1 = y 1 := by simp [reflectAt]
            simp only [FloerCylinderInput.tubeExpr,
              hzero_n (reflectAt true y) (by rw [h1]; linarith [Nat.cast_nonneg (α := ℝ) D.R₀]),
              ContinuousLinearMap.zero_apply, map_zero]).2
        rw [← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun d _ => ?_
        dsimp only [x₂] at hp0_sum hp0_p hp0_n ht_true ht_false ht_p_false ht_n_true
        simp only [hp0_sum, hp0_p, hp0_n, Finset.sum_const_zero, zero_add, Fintype.sum_bool,
          ht_true, ht_false, ht_p_false, ht_n_true, add_zero, zero_add]
      rw [hsplit_norm]
      have hbd2p := hE₂pb_bd i (g₁₂ - 2) (by linarith [Nat.cast_nonneg (α := ℝ) D.R₀])
        (fun s => floerCut (g₁₂ - s))
        (Real.smoothTransition.contDiff.comp ((contDiff_const.sub contDiff_id).sub contDiff_const))
        (fun t ht => by
          simp only [↓reduceIte] at ht
          have h1' : deriv (fun s => floerCut (g₁₂ - s)) t = -(deriv (stepUp (1 - g₁₂)) (-t)) := by
            have heq : (fun s => floerCut (g₁₂ - s)) = fun s => stepUp (1 - g₁₂) (-s) := by
              funext s; unfold floerCut stepUp; congr 1; ring
            rw [heq, deriv_comp_neg]
          rw [h1', deriv_stepUp_zero_outside (Or.inr (by linarith)), neg_zero])
        (hfc_neg g₁₂)
      have hbd2n := hE₂nb_bd i (g₂₃ - 2) (by linarith [Nat.cast_nonneg (α := ℝ) D.R₀])
        (fun s => floerCut (s - (-g₂₃)))
        (Real.smoothTransition.contDiff.comp ((contDiff_id.sub contDiff_const).sub contDiff_const))
        (fun t ht => by
          simp only [Bool.false_eq_true, ↓reduceIte] at ht
          have heq : (fun s => floerCut (s - (-g₂₃))) = stepUp (1 - g₂₃) := by
            funext s; unfold floerCut stepUp; congr 1; ring
          rw [heq]; exact deriv_stepUp_zero_outside (Or.inr (by linarith)))
        (hfc_pos (-g₂₃))
      exact add_le_add
        (hbd2p.trans (hE₂pb_anti i M_tail (g₁₂ - 2) hM_tail_ge (by linarith [hg12_tail])))
        (hbd2n.trans (hE₂nb_anti i M_tail (g₂₃ - 2) hM_tail_ge (by linarith [hg23_tail])))
    -- Combine the 3 component norms via the product `max` norm on `A.Z`
    change ‖ops.CutY y_res‖ ≤ _
    rw [Prod.norm_def, Prod.norm_def]
    have h1nn := hE₁b_nn i M_tail
    have h2pnn := hE₂pb_nn i M_tail
    have h2nnn := hE₂nb_nn i M_tail
    have h3nn := hE₃b_nn i M_tail
    exact max_le (by linarith) (max_le (by linarith) (by linarith))
  -- Expand `x` in the orthonormal basis `b` and bound `‖resMap x‖`
  let coeff : Fin d → ℝ := fun i => b.repr ⟨x⟩ i
  have hrepr : (⟨x⟩ : KerWrap D.K) = ∑ i : Fin d, coeff i • b i := (b.sum_repr ⟨x⟩).symm
  have hx_eq : x = ∑ i : Fin d, coeff i • (b i).val := by
    simpa only [kerWrapEquiv, LinearEquiv.coe_mk, map_sum, _root_.map_smul] using
      congrArg (kerWrapEquiv D.K) hrepr
  have hnorm_sq : (tripleL2Norm D x) ^ 2 = ∑ i : Fin d, (coeff i) ^ 2 := by
    rw [← hinnerK_self x]
    change @inner ℝ (KerWrap D.K) _ ⟨x⟩ ⟨x⟩ = _
    rw [real_inner_self_eq_norm_sq, ← b.repr.norm_map ⟨x⟩, EuclideanSpace.norm_eq,
      Real.sq_sqrt (Finset.sum_nonneg fun _ _ => sq_nonneg _)]
    refine Finset.sum_congr rfl fun i _ => ?_
    simp only [Real.norm_eq_abs, sq_abs, coeff]
  have hci_le : ∀ i : Fin d, |coeff i| ≤ tripleL2Norm D x := fun i => by
    have hsq : (coeff i) ^ 2 ≤ (tripleL2Norm D x) ^ 2 := by
      rw [hnorm_sq]
      exact Finset.single_le_sum (f := fun j => (coeff j) ^ 2)
        (fun j _ => sq_nonneg (coeff j)) (Finset.mem_univ i)
    have hnn : 0 ≤ tripleL2Norm D x := Real.sqrt_nonneg _
    nlinarith [sq_abs (coeff i), abs_nonneg (coeff i)]
  have hres_norm : ‖resMap x‖ ≤ E_tot M_tail * tripleL2Norm D x := by
    calc ‖resMap x‖ = ‖∑ i : Fin d, coeff i • resMap (b i).val‖ := by
          conv_lhs => rw [hx_eq, map_sum]
          congr 1; refine Finset.sum_congr rfl fun i _ => _root_.map_smul resMap (coeff i) (b i).val
      _ ≤ ∑ i : Fin d, ‖coeff i • resMap (b i).val‖ := norm_sum_le _ _
      _ = ∑ i : Fin d, |coeff i| * ‖resMap (b i).val‖ := by
          refine Finset.sum_congr rfl fun i _ => by rw [norm_smul, Real.norm_eq_abs]
      _ ≤ ∑ i : Fin d, tripleL2Norm D x * (E₁b i M_tail + (E₂pb i M_tail + E₂nb i M_tail) + E₃b i M_tail) :=
          Finset.sum_le_sum fun i _ => mul_le_mul (hci_le i) (hbasis_bd i) (norm_nonneg _) (Real.sqrt_nonneg _)
      _ = E_tot M_tail * tripleL2Norm D x := by
          rw [← Finset.mul_sum, mul_comm]
  -- Solve `(D_τ ⊕ M_τ) w_sol = (D_τ ⊕ M_τ) (F.G τ x)` using `tripleOps_surj_and_sol`
  obtain ⟨w_sol, hw_eq, hw_l2⟩ := tripleOps_surj_and_sol A F τ ops hEZ
    (F.family.Ψ τ (stabilizedValue (F.path τ).val (F.M τ).toLinearMap (F.G τ x)))
  have hw_val : stabilizedValue (F.path τ).val (F.M τ).toLinearMap w_sol =
      stabilizedValue (F.path τ).val (F.M τ).toLinearMap (F.G τ x) :=
    (F.family.Ψ τ).injective hw_eq
  let z : stabilizedKernel (F.path τ).val (F.M τ).toLinearMap :=
    ⟨F.G τ x - w_sol, by
      rw [LinearMap.mem_ker, map_sub, hw_val, sub_self]⟩
  refine ⟨z, ?_⟩
  have hdiff : F.G τ x - z.val = w_sol := by dsimp only [z]; abel
  rw [hdiff]
  calc gluedL2Norm (F.inner τ) w_sol
      ≤ 2 * A.C_D * ‖resMap x‖ := hw_l2
    _ ≤ 2 * A.C_D * (E_tot M_tail * tripleL2Norm D x) :=
        mul_le_mul_of_nonneg_left hres_norm (mul_nonneg (by norm_num) A.C_D_nonneg)
    _ = (2 * A.C_D * E_tot M_tail) * tripleL2Norm D x := by ring
    _ ≤ ε * tripleL2Norm D x :=
        mul_le_mul_of_nonneg_right hM_tail_bd (Real.sqrt_nonneg _)

/-- At the left endpoint the two half-gaps are L₁ and L₂ − L₁/2. -/
theorem proved : EndpointLeftIterStage2Step := by
  intro _ _ _ T p q r s k δ D ε hε
  obtain ⟨M, hM, happrox⟩ := exists_kernel_approx_of_gaps D ε hε
  refine ⟨M, hM, ?_⟩
  intro L₁ L₂ L'₂ L'₁ gL gR F h₁ h₂
  apply happrox L₁ L₂ L'₂ L'₁ gL gR F 0
  · rw [F.c_zero]
    dsimp only [tripleCentersL]
    linarith
  · rw [F.c_zero]
    dsimp only [tripleCentersL]
    linarith [Nat.cast_nonneg (α := ℝ) D.R₀]

end ImplicitAtlas.Impl.Full.XP.Completion.FredholmAnalysis.HoferGluing.Associativity.EndpointCompare.LeftIterated.Stage2

end
