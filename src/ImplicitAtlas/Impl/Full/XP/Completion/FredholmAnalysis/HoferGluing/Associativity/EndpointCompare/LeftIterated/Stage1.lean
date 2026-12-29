import ImplicitAtlas.Specs.Full.EL.FloerGluingAssocEndpointLeftIterSplit
import ImplicitAtlas.Specs.Full.EL.FloerGluingAssocEndpointLeftSplit
import ImplicitAtlas.Specs.Full.EL.FloerGluingLinearSplit
import ImplicitAtlas.Impl.Full.XP.Completion.FredholmAnalysis.HoferGluing.Preglue.SectionPreglue
import ImplicitAtlas.Impl.Full.XP.Completion.FredholmAnalysis.HoferGluing.Preglue.Inner
import ImplicitAtlas.Impl.Full.XP.Completion.FredholmAnalysis.HoferGluing.Preglue.SobolevHelpers
import ImplicitAtlas.Impl.Full.XP.Completion.FredholmAnalysis.FloerModels.Basic
import ImplicitAtlas.Impl.Full.XP.Completion.FredholmAnalysis.FloerModels.Transfer
import ImplicitAtlas.Impl.Full.XP.Completion.FredholmAnalysis.FloerThickening.Bridge.Weak
import ImplicitAtlas.Impl.Full.XP.Completion.FredholmAnalysis.FloerOperatorFredholm.Approximation.Perturbation.Models.Local
import ImplicitAtlas.Impl.Full.XP.Completion.FredholmAnalysis.FloerOperatorFredholm.Approximation.Perturbation.Compact.Bounds
import ImplicitAtlas.Impl.Full.XP.Completion.FredholmAnalysis.HoferLocal.PathIndependence.UnitaryLoop.UnitaryReplacement.SameStage.PointEval
import ImplicitAtlas.Impl.Full.XP.Completion.FredholmAnalysis.CompactFredholm.Cokernel.Glue
import ImplicitAtlas.Impl.Full.XP.Completion.FredholmAnalysis.HoferGluing.Linear.IndexAdd.CommFormula
import ImplicitAtlas.Impl.Full.XP.TerminalAnalysis.RecoveredFredholm.Asymptotic.Spectral.Geometry.Basic
import ImplicitAtlas.Impl.Full.XP.TerminalAnalysis.RecoveredFredholm.FloerConnectionSection.Connection.LeviCivita.Basic
import ImplicitAtlas.Impl.Full.XP.TerminalAnalysis.RecoveredFredholm.FloerConnectionSection.Model.Bound.FarWeight

/-!
# Left endpoint iterated-vs-triple pregluing gap (`XT3_FA2_HOFER_GLUE_ASSOC_COMP_L_ITER_S1`)

Stage-1 two-fold projection residual bound (`EndpointLeftIterStage1Step`) on `gL.d₁₂`.
-/

noncomputable section

set_option synthInstance.maxHeartbeats 80000

attribute [-instance]
  TopologicalSpace.NoetherianSpace.compactSpace
  AlexandrovDiscrete.toLocallyCompactSpace
  Scott.topologicalSpace

namespace ImplicitAtlas.Impl.Full.XP.Completion.FredholmAnalysis.HoferGluing.Associativity.EndpointCompare.LeftIterated.Stage1

open ImplicitAtlas.Full.EL ImplicitAtlas.Full.EL.FamilyDet
open ImplicitAtlas.Full.EL.FloerGluingAssoc ImplicitAtlas.Full.AN
open ImplicitAtlas.Impl.Full.XP.Completion.FredholmAnalysis.HoferGluing.Preglue

open MeasureTheory Set Filter Topology Metric
open scoped Manifold ContDiff unitInterval ENNReal
open ImplicitAtlas.Full.EL
open ImplicitAtlas.Full.EL.FamilyDet
open ImplicitAtlas.Full.EL.FloerGluingAssoc
open ImplicitAtlas.Full.AN (FloerTime AlmostComplexStructure)
open ImplicitAtlas.Impl.Full.XP.Completion.FredholmAnalysis.FloerModels
  (alongSet alongSet_change alongSet_congr alongNorm_eq_zero mem_targetCarrier_iff
   targetNorm_component component componentSpace sourceSpace four_le_order four_le_pred_order
   inward tube_local tail_glue)
open ImplicitAtlas.Impl.Full.XP.Completion.FredholmAnalysis.HoferGluing.Preglue
  (chartWeakDeriv_comp_add_right isChartSobolevVec_smul_smooth)
open ImplicitAtlas.Impl.Full.XP.Completion.FredholmAnalysis.FloerOperatorFredholm.Approximation.Perturbation.Models
  (isChartSobolev_of_compact_local)
open ImplicitAtlas.Impl.Full.XP.Completion.FredholmAnalysis.HoferLocal.PathIndependence.UnitaryLoop.UnitaryReplacement.SameStage
  (canonicalPatch)
open ImplicitAtlas.Impl.Full.XP.Completion.FredholmAnalysis.HoferLocal.Coherence
  (sourceModel_rel_ae_eq sourceModel_rel_of_ae)
open ImplicitAtlas.Impl.Full.XP.Completion.FredholmAnalysis.HoferGluing.Linear.IndexAdd
  (projDs projDs_toCoords)
open ImplicitAtlas.Impl.Full.XP.TerminalAnalysis.RecoveredFredholm.FloerConnectionSection.Model
open ImplicitAtlas.Impl.Full.XP.TerminalAnalysis.RecoveredFredholm.FloerEndMap
open ImplicitAtlas.Impl.Full.XP.TerminalAnalysis.RecoveredFredholm.FloerEndMap.Tube

attribute [-instance]
  TripleGluingFamily.instW TripleGluingFamily.instSW
  TripleGluingFamily.instY TripleGluingFamily.instSY
  TripleGluingFamily.completeW TripleGluingFamily.completeY


theorem floerCut_nonneg (x : ℝ) : 0 ≤ floerCut x :=
  Real.smoothTransition.nonneg (x - 1)

theorem floerCut_le_one (x : ℝ) : floerCut x ≤ 1 :=
  Real.smoothTransition.le_one (x - 1)


private theorem floerMetric_nonneg (F : FloerCylinderInput) (s : ℝ) (x : F.target.M)
    (v : F.target.E) :
    0 ≤ F.floerMetric s x v v := by
  by_cases hv : v = 0
  · subst hv; simp [FloerCylinderInput.floerMetric]
  · exact (F.floerMetric_pos s x v hv).le

private lemma stabilizedL2NormSq_nonneg {T : FloerTarget} {p q : FloerEnd T} {k : ℕ} {δ : ℝ}
    (m : FloerModelledDatum T p q k δ) (n : ℕ) (x : Aux n × m.W) :
    0 ≤ stabilizedL2NormSq m n x := by
  unfold stabilizedL2NormSq floerL2NormSq
  refine add_nonneg (Finset.sum_nonneg fun _ _ => sq_nonneg _) ?_
  exact setIntegral_nonneg
    ((measurableSet_le measurable_const (EuclideanSpace.proj (0 : Fin 2)).continuous.measurable).inter
      (measurableSet_lt (EuclideanSpace.proj (0 : Fin 2)).continuous.measurable measurable_const))
    fun y _ => floerMetric_nonneg _ _ _ _

theorem auxCast_sum_sq {n m : ℕ} (h : n = m) (a : Aux n) :
    (∑ i : Fin m, (auxCast h a i) ^ 2) = ∑ i : Fin n, (a i) ^ 2 := by
  subst h
  rfl

/-- `Fin.addCases` is an isometry for the standard `ℓ²` squared norm. -/
theorem finAddCases_sum_sq {n₁ n₂ : ℕ} (a₁ : Aux n₁) (a₂ : Aux n₂) :
    (∑ i : Fin (n₁ + n₂), (Fin.addCases a₁ a₂ i) ^ 2) =
      (∑ i : Fin n₁, (a₁ i) ^ 2) + ∑ j : Fin n₂, (a₂ j) ^ 2 := by
  rw [Fin.sum_univ_add]
  congr 1
  · exact Finset.sum_congr rfl fun i _ => by simp [Fin.addCases_left]
  · exact Finset.sum_congr rfl fun j _ => by simp [Fin.addCases_right]

private lemma heq_stdAuxInner_eq {n m : ℕ} (hn : n = m)
    (innerF : Aux n →ₗ[ℝ] Aux n →ₗ[ℝ] ℝ)
    (hI : HEq innerF (stdAuxInnerProduct m).inner) (a b : Aux n) :
    innerF a b = ∑ i : Fin n, a i * b i := by
  subst hn
  cases eq_of_heq hI
  rfl

private lemma floerL2NormSq_eq_diagram_inner
    {T : FloerTarget} {p q r : FloerEnd T} {k : ℕ} {δ : ℝ}
    {m₁ : FloerModelledDatum T p q k δ} {m₂ : FloerModelledDatum T q r k δ}
    (d : FloerGluingDiagram m₁ m₂)
    (hL2 : d.L2Sub = ⊤) (w : d.glued.W) :
    floerL2NormSq d.glued w =
      d.inner ⟨w, hL2.symm ▸ Submodule.mem_top⟩ ⟨w, hL2.symm ▸ Submodule.mem_top⟩ := by
  let ξ : PlaneCoord → T.E := Classical.choose (d.glued.src.isRealization.exists_rep w)
  have hξ : d.glued.src.rel w ξ := Classical.choose_spec _
  exact (d.inner_l2 w w ξ ξ (hL2.symm ▸ Submodule.mem_top)
    (hL2.symm ▸ Submodule.mem_top) hξ hξ).2.symm

private lemma contDiff_floerCut' : ContDiff ℝ ∞ floerCut :=
  Real.smoothTransition.contDiff.comp (contDiff_id.sub contDiff_const)

private lemma contDiff_floerStep' : ContDiff ℝ ∞ floerStep :=
  Real.smoothTransition.contDiff.comp ((contDiff_id.add contDiff_const).div_const 2)

private lemma floerStep_zero_of_le_neg_one {x : ℝ} (hx : x ≤ -1) : floerStep x = 0 :=
  Real.smoothTransition.zero_of_nonpos (by linarith)

private lemma floerStep_one_of_one_le {x : ℝ} (hx : 1 ≤ x) : floerStep x = 1 :=
  Real.smoothTransition.one_of_one_le (by linarith)

private lemma deriv_floerCut_eq_zero_of_not_mem {s : ℝ} (hs : s ≤ 1 ∨ 2 ≤ s) :
    deriv floerCut s = 0 := by
  rcases hs with h1 | h2
  · by_cases hlt : s < 1
    · have hev : floerCut =ᶠ[𝓝 s] fun _ => (0 : ℝ) :=
        Filter.eventually_of_mem (isOpen_Iio.mem_nhds hlt) fun t ht =>
          floerCut_zero_of_le_one (le_of_lt ht)
      rw [hev.deriv_eq, deriv_const]
    · have hs1 : s = 1 := by linarith
      subst hs1
      have hd : HasDerivAt floerCut (deriv floerCut 1) 1 :=
        (contDiff_floerCut'.differentiable (by simp) 1).hasDerivAt
      have hleft : HasDerivWithinAt floerCut 0 (Set.Iic 1) 1 :=
        (hasDerivWithinAt_const (1 : ℝ) (Set.Iic 1) (0 : ℝ)).congr
          (fun t ht => floerCut_zero_of_le_one ht) (floerCut_zero_of_le_one le_rfl)
      exact (hd.hasDerivWithinAt.derivWithin (uniqueDiffOn_Iic (1 : ℝ) (1 : ℝ) Set.right_mem_Iic)).symm.trans
        (hleft.derivWithin (uniqueDiffOn_Iic (1 : ℝ) (1 : ℝ) Set.right_mem_Iic))
  · by_cases hgt : 2 < s
    · have hev : floerCut =ᶠ[𝓝 s] fun _ => (1 : ℝ) :=
        Filter.eventually_of_mem (isOpen_Ioi.mem_nhds hgt) fun t ht =>
          floerCut_one_of_two_le (le_of_lt ht)
      rw [hev.deriv_eq, deriv_const]
    · have hs2 : s = 2 := by linarith
      subst hs2
      have hd : HasDerivAt floerCut (deriv floerCut 2) 2 :=
        (contDiff_floerCut'.differentiable (by simp) 2).hasDerivAt
      have hright : HasDerivWithinAt floerCut 0 (Set.Ici 2) 2 :=
        (hasDerivWithinAt_const (2 : ℝ) (Set.Ici 2) (1 : ℝ)).congr
          (fun t ht => floerCut_one_of_two_le ht) (floerCut_one_of_two_le le_rfl)
      exact (hd.hasDerivWithinAt.derivWithin (uniqueDiffOn_Ici (2 : ℝ) (2 : ℝ) Set.left_mem_Ici)).symm.trans
        (hright.derivWithin (uniqueDiffOn_Ici (2 : ℝ) (2 : ℝ) Set.left_mem_Ici))

private lemma deriv_floerCut_add (c s : ℝ) :
    deriv (fun t => floerCut (t + c)) s = deriv floerCut (s + c) := by
  have h1 : HasDerivAt floerCut (deriv floerCut (s + c)) (s + c) :=
    (contDiff_floerCut'.differentiable (by simp) (s + c)).hasDerivAt
  have h2 : HasDerivAt (fun t : ℝ => t + c) 1 s := (hasDerivAt_id s).add_const c
  simpa only [mul_one] using (h1.comp s h2).deriv

private lemma deriv_floerCut_neg_add (c s : ℝ) :
    deriv (fun t => floerCut (-t + c)) s = -deriv floerCut (-s + c) := by
  have h1 : HasDerivAt floerCut (deriv floerCut (-s + c)) (-s + c) :=
    (contDiff_floerCut'.differentiable (by simp) (-s + c)).hasDerivAt
  have h2 : HasDerivAt (fun t : ℝ => -t + c) (-1) s := (hasDerivAt_id s).neg.add_const c
  simpa only [mul_neg, mul_one] using (h1.comp s h2).deriv

private lemma deriv_floerCut_neg (s : ℝ) :
    deriv (fun t => floerCut (-t)) s = -deriv floerCut (-s) := by
  simpa only [add_zero] using deriv_floerCut_neg_add 0 s

private lemma contDiff_deriv_floerCut : ContDiff ℝ ∞ (deriv floerCut) :=
  contDiff_infty.mpr fun n => by
    have h : ContDiff ℝ ((n : WithTop ℕ∞) + 1) floerCut := by
      simpa only [Nat.cast_add, Nat.cast_one] using contDiff_infty.mp contDiff_floerCut' (n + 1)
    exact (contDiff_succ_iff_deriv.mp h).2.2

private lemma deriv_floerCut_eq_zero_of_nmem_Icc {s : ℝ} (hs : s ∉ Set.Icc (1 : ℝ) 2) :
    deriv floerCut s = 0 := by
  apply deriv_floerCut_eq_zero_of_not_mem
  by_contra hnot
  push_neg at hnot
  exact hs ⟨le_of_lt hnot.1, le_of_lt hnot.2⟩

private lemma contDiff_deriv_floerCut_shift :
    ContDiff ℝ ∞ (fun s : ℝ => deriv floerCut (s + 1)) :=
  contDiff_deriv_floerCut.comp (contDiff_id.add contDiff_const)

private lemma deriv_floerCut_shift_supp :
    ∀ s : ℝ, s ∉ Set.Icc (0 : ℝ) 1 → deriv floerCut (s + 1) = 0 := by
  intro s hs
  apply deriv_floerCut_eq_zero_of_not_mem
  by_contra hnot
  push_neg at hnot
  exact hs ⟨by linarith, by linarith⟩

section Stage1Residual

/-- On `|s| ≤ L₁ - D.R₀ - 1`, `gL.d₁₂.glued` equals the constant asymptotic orbit `q`. -/
private lemma d12_const_on_neck
    {T : FloerTarget} {p q r s : FloerEnd T} {k : ℕ} {δ : ℝ}
    {D : SmoothTripleData T p q r s k δ} {L₁ L₂ : ℝ}
    (gL : LeftIteratedGluing D L₁ L₂)
    (hL₁ : (D.R₀ : ℝ) + 4 ≤ L₁) :
    (∀ s₀ : ℝ, |s₀| ≤ L₁ - (D.R₀ : ℝ) - 1 →
      gL.d₁₂.glued.stage.path.H s₀ = q.H ∧
      gL.d₁₂.glued.stage.path.J s₀ = D.m₁.stage.path.minus) ∧
    (∀ (t : FloerTime) (s₀ : ℝ), |s₀| ≤ L₁ - (D.R₀ : ℝ) - 1 →
      gL.d₁₂.glued.stage.map.u (t, s₀) = q.loop t) := by
  have hm1_path : ∀ s' : ℝ, s' ≤ -(D.R₀ : ℝ) →
      D.m₁.stage.path.H s' = q.H ∧ D.m₁.stage.path.J s' = D.m₁.stage.path.minus := fun s' hs' =>
    D.m₁.stage.left s' (by linarith [Nat.cast_le (α := ℝ).mpr D.hR₁])
  have hm2_path : ∀ s' : ℝ, (D.R₀ : ℝ) ≤ s' →
      D.m₂.stage.path.H s' = q.H ∧ D.m₂.stage.path.J s' = D.m₁.stage.path.minus := fun s' hs' => by
    have h := D.m₂.stage.right s' (by linarith [Nat.cast_le (α := ℝ).mpr D.hR₂])
    exact ⟨h.1, h.2.trans D.h₁₂.symm⟩
  have hm1_map : ∀ (t : FloerTime) (s' : ℝ), s' ≤ -(D.R₀ : ℝ) - 1 →
      D.m₁.stage.map.u (t, s') = q.loop t := fun t s' hs' => by
    obtain ⟨t₀, rfl⟩ := Quotient.exists_rep t
    have h1 : (!₂[t₀, s'] : PlaneCoord) 1 = s' := rfl
    have h0 : (!₂[t₀, s'] : PlaneCoord) 0 = t₀ := rfl
    have hneg : s' < 0 := by linarith [Nat.cast_nonneg (α := ℝ) D.R₀]
    have h := D.hSmooth₁.2 !₂[t₀, s'] (by rw [h1, abs_of_neg hneg]; linarith)
    change D.m₁.stage.map.u (((!₂[t₀, s'] : PlaneCoord) 0 : FloerTime), (!₂[t₀, s'] : PlaneCoord) 1) = _ at h
    rw [h0, h1, if_neg (not_le.mpr hneg)] at h
    exact h
  have hm2_map : ∀ (t : FloerTime) (s' : ℝ), (D.R₀ : ℝ) + 1 ≤ s' →
      D.m₂.stage.map.u (t, s') = q.loop t := fun t s' hs' => by
    obtain ⟨t₀, rfl⟩ := Quotient.exists_rep t
    have h1 : (!₂[t₀, s'] : PlaneCoord) 1 = s' := rfl
    have h0 : (!₂[t₀, s'] : PlaneCoord) 0 = t₀ := rfl
    have hpos : 0 ≤ s' := by linarith [Nat.cast_nonneg (α := ℝ) D.R₀]
    have h := D.hSmooth₂.2 !₂[t₀, s'] (by rw [h1, abs_of_nonneg hpos]; linarith)
    change D.m₂.stage.map.u (((!₂[t₀, s'] : PlaneCoord) 0 : FloerTime), (!₂[t₀, s'] : PlaneCoord) 1) = _ at h
    rw [h0, h1, if_pos hpos] at h
    exact h
  refine ⟨fun s₀ hs₀ => ?_, fun t s₀ hs₀ => ?_⟩
  · rcases le_or_lt 0 s₀ with h0 | h0
    · have hp := gL.hpre₁₂.2.2.2.1 s₀ h0
      rw [hp.1, hp.2]
      exact hm1_path (s₀ - L₁) (by linarith [(abs_le.mp hs₀).2])
    · have hp := gL.hpre₁₂.2.2.2.2.1 s₀ h0.le
      rw [hp.1, hp.2]
      exact hm2_path (s₀ + L₁) (by linarith [(abs_le.mp hs₀).1])
  · by_cases h1 : 1 ≤ s₀
    · rw [gL.hpre₁₂.2.2.2.2.2.1 t s₀ h1]
      exact hm1_map t (s₀ - L₁) (by linarith [(abs_le.mp hs₀).2])
    · by_cases h2 : s₀ ≤ -1
      · rw [gL.hpre₁₂.2.2.2.2.2.2.1 t s₀ h2]
        exact hm2_map t (s₀ + L₁) (by linarith [(abs_le.mp hs₀).1])
      · have habs : |s₀| ≤ 1 := abs_le.mpr ⟨by linarith, by linarith⟩
        have hmid := gL.hpre₁₂.2.2.2.2.2.2.2 t s₀ habs
        rw [hmid.2.2, hm1_map t (s₀ - L₁) (by linarith), hm2_map t (s₀ + L₁) (by linarith),
          D.A_q.log_center, smul_zero, smul_zero, add_zero, D.A_q.center]

/-- On `s ≥ -(L₁ - D.R₀ - 1)`, `gL.d₁₂.glued` agrees with `D.m₁` shifted by `L₁`;
on `s ≤ L₁ - D.R₀ - 1`, `gL.d₁₂.glued` agrees with `D.m₂` shifted by `-L₁`. -/
private lemma d12_agrees_with_shifted_pieces
    {T : FloerTarget} {p q r s : FloerEnd T} {k : ℕ} {δ : ℝ}
    {D : SmoothTripleData T p q r s k δ} {L₁ L₂ : ℝ}
    (gL : LeftIteratedGluing D L₁ L₂)
    (hL₁ : (D.R₀ : ℝ) + 4 ≤ L₁) :
    (∀ s₀ : ℝ, -(L₁ - (D.R₀ : ℝ) - 1) ≤ s₀ →
      gL.d₁₂.glued.stage.path.H s₀ = D.m₁.stage.path.H (s₀ - L₁) ∧
      gL.d₁₂.glued.stage.path.J s₀ = D.m₁.stage.path.J (s₀ - L₁)) ∧
    (∀ (t : FloerTime) (s₀ : ℝ), -(L₁ - (D.R₀ : ℝ) - 1) ≤ s₀ →
      gL.d₁₂.glued.stage.map.u (t, s₀) = D.m₁.stage.map.u (t, s₀ - L₁)) ∧
    (∀ s₀ : ℝ, s₀ ≤ L₁ - (D.R₀ : ℝ) - 1 →
      gL.d₁₂.glued.stage.path.H s₀ = D.m₂.stage.path.H (s₀ + L₁) ∧
      gL.d₁₂.glued.stage.path.J s₀ = D.m₂.stage.path.J (s₀ + L₁)) ∧
    (∀ (t : FloerTime) (s₀ : ℝ), s₀ ≤ L₁ - (D.R₀ : ℝ) - 1 →
      gL.d₁₂.glued.stage.map.u (t, s₀) = D.m₂.stage.map.u (t, s₀ + L₁)) := by
  have hneck := d12_const_on_neck gL hL₁
  have hm1_path : ∀ s' : ℝ, s' ≤ -(D.R₀ : ℝ) →
      D.m₁.stage.path.H s' = q.H ∧ D.m₁.stage.path.J s' = D.m₁.stage.path.minus := fun s' hs' =>
    D.m₁.stage.left s' (by linarith [Nat.cast_le (α := ℝ).mpr D.hR₁])
  have hm2_path : ∀ s' : ℝ, (D.R₀ : ℝ) ≤ s' →
      D.m₂.stage.path.H s' = q.H ∧ D.m₂.stage.path.J s' = D.m₁.stage.path.minus := fun s' hs' => by
    have h := D.m₂.stage.right s' (by linarith [Nat.cast_le (α := ℝ).mpr D.hR₂])
    exact ⟨h.1, h.2.trans D.h₁₂.symm⟩
  have hm1_map : ∀ (t : FloerTime) (s' : ℝ), s' ≤ -(D.R₀ : ℝ) - 1 →
      D.m₁.stage.map.u (t, s') = q.loop t := fun t s' hs' => by
    obtain ⟨t₀, rfl⟩ := Quotient.exists_rep t
    have h1 : (!₂[t₀, s'] : PlaneCoord) 1 = s' := rfl
    have h0 : (!₂[t₀, s'] : PlaneCoord) 0 = t₀ := rfl
    have hneg : s' < 0 := by linarith [Nat.cast_nonneg (α := ℝ) D.R₀]
    have h := D.hSmooth₁.2 !₂[t₀, s'] (by rw [h1, abs_of_neg hneg]; linarith)
    change D.m₁.stage.map.u (((!₂[t₀, s'] : PlaneCoord) 0 : FloerTime), (!₂[t₀, s'] : PlaneCoord) 1) = _ at h
    rw [h0, h1, if_neg (not_le.mpr hneg)] at h
    exact h
  have hm2_map : ∀ (t : FloerTime) (s' : ℝ), (D.R₀ : ℝ) + 1 ≤ s' →
      D.m₂.stage.map.u (t, s') = q.loop t := fun t s' hs' => by
    obtain ⟨t₀, rfl⟩ := Quotient.exists_rep t
    have h1 : (!₂[t₀, s'] : PlaneCoord) 1 = s' := rfl
    have h0 : (!₂[t₀, s'] : PlaneCoord) 0 = t₀ := rfl
    have hpos : 0 ≤ s' := by linarith [Nat.cast_nonneg (α := ℝ) D.R₀]
    have h := D.hSmooth₂.2 !₂[t₀, s'] (by rw [h1, abs_of_nonneg hpos]; linarith)
    change D.m₂.stage.map.u (((!₂[t₀, s'] : PlaneCoord) 0 : FloerTime), (!₂[t₀, s'] : PlaneCoord) 1) = _ at h
    rw [h0, h1, if_pos hpos] at h
    exact h
  refine ⟨fun s₀ hs₀ => ?_, fun t s₀ hs₀ => ?_, fun s₀ hs₀ => ?_, fun t s₀ hs₀ => ?_⟩
  · by_cases h0 : 0 ≤ s₀
    · exact gL.hpre₁₂.2.2.2.1 s₀ h0
    · have habs : |s₀| ≤ L₁ - (D.R₀ : ℝ) - 1 := abs_le.mpr ⟨hs₀, by linarith⟩
      have hc := hneck.1 s₀ habs
      have h1 := hm1_path (s₀ - L₁) (by linarith)
      exact ⟨hc.1.trans h1.1.symm, hc.2.trans h1.2.symm⟩
  · by_cases h1 : 1 ≤ s₀
    · exact gL.hpre₁₂.2.2.2.2.2.1 t s₀ h1
    · have habs : |s₀| ≤ L₁ - (D.R₀ : ℝ) - 1 := abs_le.mpr ⟨hs₀, by linarith⟩
      exact (hneck.2 t s₀ habs).trans (hm1_map t (s₀ - L₁) (by linarith)).symm
  · by_cases h0 : s₀ ≤ 0
    · exact gL.hpre₁₂.2.2.2.2.1 s₀ h0
    · have habs : |s₀| ≤ L₁ - (D.R₀ : ℝ) - 1 := abs_le.mpr ⟨by linarith, hs₀⟩
      have hc := hneck.1 s₀ habs
      have h2 := hm2_path (s₀ + L₁) (by linarith)
      exact ⟨hc.1.trans h2.1.symm, hc.2.trans h2.2.symm⟩
  · by_cases h1 : s₀ ≤ -1
    · exact gL.hpre₁₂.2.2.2.2.2.2.1 t s₀ h1
    · have habs : |s₀| ≤ L₁ - (D.R₀ : ℝ) - 1 := abs_le.mpr ⟨by linarith, hs₀⟩
      exact (hneck.2 t s₀ habs).trans (hm2_map t (s₀ + L₁) (by linarith)).symm

private structure D12SplitGlueOps
    {T : FloerTarget} {p q r s : FloerEnd T} {k : ℕ} {δ : ℝ}
    {D : SmoothTripleData T p q r s k δ} {L₁ L₂ : ℝ}
    (gL : LeftIteratedGluing D L₁ L₂) where
  S_pos : gL.d₁₂.glued.Y →L[ℝ] D.m₁.Y
  S_neg : gL.d₁₂.glued.Y →L[ℝ] D.m₂.Y
  rho_pos : D.m₁.Y →L[ℝ] gL.d₁₂.glued.Y
  rho_neg : D.m₂.Y →L[ℝ] gL.d₁₂.glued.Y
  cutW_pos : D.m₁.W →L[ℝ] gL.d₁₂.glued.W
  cutW_neg : D.m₂.W →L[ℝ] gL.d₁₂.glued.W
  S_pos_rep : ∀ w η, gL.d₁₂.glued.tgt.rel w η →
    D.m₁.tgt.rel (S_pos w) (fun y => floerStep (y 1 + L₁) • η (y + !₂[0, L₁]))
  S_neg_rep : ∀ w η, gL.d₁₂.glued.tgt.rel w η →
    D.m₂.tgt.rel (S_neg w) (fun y => (1 - floerStep (y 1 - L₁)) • η (y + !₂[0, -L₁]))
  rho_split_id : ∀ w : gL.d₁₂.glued.Y, rho_pos (S_pos w) + rho_neg (S_neg w) = w
  cutW_pos_rep : ∀ w ξ, D.m₁.src.rel w ξ →
    gL.d₁₂.glued.src.rel (cutW_pos w)
      (fun y => floerCut (y 1 + L₁ / 2 + 2) • ξ (y + !₂[0, -L₁]))
  cutW_neg_rep : ∀ w ξ, D.m₂.src.rel w ξ →
    gL.d₁₂.glued.src.rel (cutW_neg w)
      (fun y => floerCut (-y 1 + L₁ / 2 + 2) • ξ (y + !₂[0, L₁]))

private lemma exists_d12SplitGlueOps (hOps : EndpointLeftIterShiftOpsBundle)
    {T : FloerTarget} {p q r s : FloerEnd T} {k : ℕ} {δ : ℝ}
    {D : SmoothTripleData T p q r s k δ} {L₁ L₂ : ℝ}
    (gL : LeftIteratedGluing D L₁ L₂)
    (hL₁ : 2 * (D.R₀ : ℝ) + 8 ≤ L₁) :
    Nonempty (D12SplitGlueOps gL) := by
  have hL4 : (D.R₀ : ℝ) + 4 ≤ L₁ := by linarith [Nat.cast_nonneg (α := ℝ) D.R₀]
  have hag := d12_agrees_with_shifted_pieces gL hL4
  obtain ⟨S_pos, hS_pos⟩ := hOps.mkCutShiftTargetRight gL.d₁₂.glued D.m₁
    (fun s => floerStep (s + L₁))
    (contDiff_floerStep'.comp (contDiff_id.add contDiff_const))
    (-L₁ - 1) (-L₁ + 1) L₁
    (fun s hs => floerStep_zero_of_le_neg_one (by linarith))
    (fun s hs => floerStep_one_of_one_le (by linarith))
    (fun s hs => by
      have h := (hag.1 (s + L₁) (by linarith)).2
      rw [add_sub_cancel_right] at h; exact h.symm)
    (fun t s hs => by
      have h := hag.2.1 t (s + L₁) (by linarith)
      rw [add_sub_cancel_right] at h; exact h.symm)
  obtain ⟨S_neg, hS_neg⟩ := hOps.mkCutShiftTargetLeft gL.d₁₂.glued D.m₂
    (fun s => 1 - floerStep (s - L₁))
    (contDiff_const.sub (contDiff_floerStep'.comp (contDiff_id.sub contDiff_const)))
    (L₁ + 1) (L₁ - 1) (-L₁)
    (fun s hs => by dsimp only; rw [floerStep_one_of_one_le (by linarith), sub_self])
    (fun s hs => by dsimp only; rw [floerStep_zero_of_le_neg_one (by linarith), sub_zero])
    (fun s hs => by
      have h := (hag.2.2.1 (s + -L₁) (by linarith)).2
      have heq : s + -L₁ + L₁ = s := by ring
      rw [heq] at h; exact h.symm)
    (fun t s hs => by
      have h := hag.2.2.2 t (s + -L₁) (by linarith)
      have heq : s + -L₁ + L₁ = s := by ring
      rw [heq] at h; exact h.symm)
  obtain ⟨rho_pos, hrho_pos⟩ := hOps.mkCutShiftTargetRight D.m₁ gL.d₁₂.glued
    (fun s => floerCut (s + L₁ / 2 + 2))
    (contDiff_floerCut'.comp ((contDiff_id.add contDiff_const).add contDiff_const))
    (-L₁ / 2 - 1) (-L₁ / 2) (-L₁)
    (fun s hs => floerCut_zero_of_le_one (by linarith))
    (fun s hs => floerCut_one_of_two_le (by linarith))
    (fun s hs => by
      have h := (hag.1 s (by linarith)).2
      rwa [sub_eq_add_neg] at h)
    (fun t s hs => by
      have h := hag.2.1 t s (by linarith)
      rwa [sub_eq_add_neg] at h)
  obtain ⟨rho_neg, hrho_neg⟩ := hOps.mkCutShiftTargetLeft D.m₂ gL.d₁₂.glued
    (fun s => floerCut (-s + L₁ / 2 + 2))
    (contDiff_floerCut'.comp ((contDiff_neg.add contDiff_const).add contDiff_const))
    (L₁ / 2 + 1) (L₁ / 2) L₁
    (fun s hs => floerCut_zero_of_le_one (by linarith))
    (fun s hs => floerCut_one_of_two_le (by linarith))
    (fun s hs => (hag.2.2.1 s (by linarith)).2)
    (fun t s hs => hag.2.2.2 t s (by linarith))
  obtain ⟨cutW_pos, hcutW_pos⟩ := hOps.mkCutShiftSourceRight D.m₁ gL.d₁₂.glued
      (fun s => floerCut (s + L₁ / 2 + 2))
      (contDiff_floerCut'.comp ((contDiff_id.add contDiff_const).add contDiff_const))
      (-L₁ / 2 - 1) (-L₁ / 2) (-L₁)
      (fun s hs => floerCut_zero_of_le_one (by linarith))
      (fun s hs => floerCut_one_of_two_le (by linarith))
      (fun t s hs => by have h := hag.2.1 t s (by linarith); rwa [sub_eq_add_neg] at h)
  obtain ⟨cutW_neg, hcutW_neg⟩ := hOps.mkCutShiftSourceLeft D.m₂ gL.d₁₂.glued
      (fun s => floerCut (-s + L₁ / 2 + 2))
      (contDiff_floerCut'.comp ((contDiff_neg.add contDiff_const).add contDiff_const))
      (L₁ / 2 + 1) (L₁ / 2) L₁
      (fun s hs => floerCut_zero_of_le_one (by linarith))
      (fun s hs => floerCut_one_of_two_le (by linarith))
      (fun t s hs => hag.2.2.2 t s (by linarith))
  refine ⟨⟨S_pos, S_neg, rho_pos, rho_neg, cutW_pos, cutW_neg, hS_pos, hS_neg, ?_, hcutW_pos, hcutW_neg⟩⟩
  intro w
  obtain ⟨η, hη⟩ := gL.d₁₂.glued.tgt.isRealization.exists_rep w
  have h1 := hrho_pos _ _ (hS_pos w η hη)
  have h2 := hrho_neg _ _ (hS_neg w η hη)
  have hsum := gL.d₁₂.glued.tgt.isRealization.rel_add _ _ _ _ h1 h2
  have hae : AEEqOnPlane
      ((fun y => floerCut (y 1 + L₁ / 2 + 2) •
          (floerStep ((y + !₂[0, -L₁]) 1 + L₁) • η (y + !₂[0, -L₁] + !₂[0, L₁]))) +
       (fun y => floerCut (-y 1 + L₁ / 2 + 2) •
          ((1 - floerStep ((y + !₂[0, L₁]) 1 - L₁)) • η (y + !₂[0, L₁] + !₂[0, -L₁])))) η := by
    refine Eventually.of_forall fun y => ?_
    have harg1 : y + !₂[0, -L₁] + !₂[0, L₁] = y := by ext i; fin_cases i <;> simp
    have harg2 : y + !₂[0, L₁] + !₂[0, -L₁] = y := by ext i; fin_cases i <;> simp
    have hs1 : (y + !₂[0, -L₁]) 1 + L₁ = y 1 := by simp
    have hs2 : (y + !₂[0, L₁]) 1 - L₁ = y 1 := by simp
    simp only [Pi.add_apply, harg1, harg2, hs1, hs2, smul_smul, ← add_smul]
    have hp1 : floerCut (y 1 + L₁ / 2 + 2) * floerStep (y 1) = floerStep (y 1) := by
      by_cases hle : y 1 ≤ -1
      · rw [floerStep_zero_of_le_neg_one hle, mul_zero]
      · rw [floerCut_one_of_two_le (by linarith), one_mul]
    have hp2 : floerCut (-y 1 + L₁ / 2 + 2) * (1 - floerStep (y 1)) = 1 - floerStep (y 1) := by
      by_cases hge : 1 ≤ y 1
      · rw [floerStep_one_of_one_le hge, sub_self, mul_zero]
      · rw [floerCut_one_of_two_le (by linarith), one_mul]
    rw [hp1, hp2, add_sub_cancel, one_smul]
  exact gL.d₁₂.glued.tgt.rel_injective
    (gL.d₁₂.glued.tgt.ae_rep _ _ _ hsum hae (gL.d₁₂.glued.tgt.isRealization.rep_mem w η hη)) hη

private structure D12ApproxInvData
    {T : FloerTarget} {p q r s : FloerEnd T} {k : ℕ} {δ : ℝ}
    {D : SmoothTripleData T p q r s k δ} {L₁ L₂ : ℝ}
    (gL : LeftIteratedGluing D L₁ L₂)
    (ops : D12SplitGlueOps gL)
    (Q₁ : D.m₁.Y →L[ℝ] Aux D.C₁.n × D.m₁.W)
    (Q₂ : D.m₂.Y →L[ℝ] Aux D.C₂.n × D.m₂.W) where
  Q_approx : gL.d₁₂.glued.Y →L[ℝ] Aux (gL.S₁₂.n₁ + gL.S₁₂.n₂) × gL.d₁₂.glued.W
  E_err : gL.d₁₂.glued.Y →L[ℝ] gL.d₁₂.glued.Y
  hE_def : ∀ η : gL.d₁₂.glued.Y,
    stabilizedValue gL.d₁₂.glued.op gL.S₁₂.L₃ (Q_approx η) = η + E_err η
  hQ_aux : ∀ η : gL.d₁₂.glued.Y,
    (Q_approx η).1 = gL.S₁₂.e
      (auxCast gL.hmatch₁₂.1.symm (Q₁ (ops.S_pos η)).1,
       auxCast gL.hmatch₁₂.2.1.symm (Q₂ (ops.S_neg η)).1)
  hQ_sec : ∀ η : gL.d₁₂.glued.Y,
    (Q_approx η).2 = ops.cutW_pos (Q₁ (ops.S_pos η)).2 + ops.cutW_neg (Q₂ (ops.S_neg η)).2
  hS_pos_E : ∀ (η : gL.d₁₂.glued.Y) (ξ₂ : PlaneCoord → T.E)
      (θp : PlaneCoord → (PlaneCoord →L[ℝ] T.E)),
    D.m₂.src.rel (Q₂ (ops.S_neg η)).2 ξ₂ →
    D.m₁.tgt.rel (ops.S_pos (E_err η)) θp →
    ∀ᵐ y : PlaneCoord,
      θp y = (-deriv floerCut (-(y 1) - (L₁ / 2 - 1) + 1)) •
        projDs q D.m₁.stage.path.minus y (ξ₂ (y + !₂[0, 2 * L₁]))
  hS_neg_E : ∀ (η : gL.d₁₂.glued.Y) (ξ₁ : PlaneCoord → T.E)
      (θn : PlaneCoord → (PlaneCoord →L[ℝ] T.E)),
    D.m₁.src.rel (Q₁ (ops.S_pos η)).2 ξ₁ →
    D.m₂.tgt.rel (ops.S_neg (E_err η)) θn →
    ∀ᵐ y : PlaneCoord,
      θn y = deriv floerCut (y 1 - (L₁ / 2 - 1) + 1) •
        projDs q D.m₂.stage.path.plus y (ξ₁ (y - !₂[0, 2 * L₁]))
  hS_pos_def : ∀ (x : D.K) (ξ₁ : PlaneCoord → T.E)
      (θp : PlaneCoord → (PlaneCoord →L[ℝ] T.E)),
    let e1 := stabilizedKernelCast D.m₁.op D.C₁.L gL.S₁₂.L₁ gL.hmatch₁₂.1.symm gL.hmatch₁₂.2.2.1.symm
    let e2 := stabilizedKernelCast D.m₂.op D.C₂.L gL.S₁₂.L₂ gL.hmatch₁₂.2.1.symm gL.hmatch₁₂.2.2.2.1.symm
    D.m₁.src.rel x.1.1.2 ξ₁ →
    D.m₁.tgt.rel (ops.S_pos (stabilizedValue gL.d₁₂.glued.op gL.S₁₂.L₃
      (gL.d₁₂.preglueKernel gL.S₁₂.e gL.S₁₂.L₁ gL.S₁₂.L₂ (e1 x.1, e2 x.2.1)))) θp →
    ∀ᵐ y : PlaneCoord,
      θp y = deriv floerCut (2 - (-(y 1) - (L₁ - 2))) •
        projDs q D.m₁.stage.path.minus y (ξ₁ y)
  hS_neg_def : ∀ (x : D.K) (ξ₂ : PlaneCoord → T.E)
      (θn : PlaneCoord → (PlaneCoord →L[ℝ] T.E)),
    let e1 := stabilizedKernelCast D.m₁.op D.C₁.L gL.S₁₂.L₁ gL.hmatch₁₂.1.symm gL.hmatch₁₂.2.2.1.symm
    let e2 := stabilizedKernelCast D.m₂.op D.C₂.L gL.S₁₂.L₂ gL.hmatch₁₂.2.1.symm gL.hmatch₁₂.2.2.2.1.symm
    D.m₂.src.rel x.2.1.1.2 ξ₂ →
    D.m₂.tgt.rel (ops.S_neg (stabilizedValue gL.d₁₂.glued.op gL.S₁₂.L₃
      (gL.d₁₂.preglueKernel gL.S₁₂.e gL.S₁₂.L₁ gL.S₁₂.L₂ (e1 x.1, e2 x.2.1)))) θn →
    ∀ᵐ y : PlaneCoord,
      θn y = (-deriv floerCut (2 - (y 1 - (L₁ - 2)))) •
        projDs q D.m₂.stage.path.plus y (ξ₂ y)

set_option maxHeartbeats 1200000 in
private lemma exists_d12ApproxInvData (hOps : EndpointLeftIterShiftOpsBundle)
    {T : FloerTarget} {p q r s : FloerEnd T} {k : ℕ} {δ : ℝ}
    {D : SmoothTripleData T p q r s k δ} {L₁ L₂ : ℝ}
    (gL : LeftIteratedGluing D L₁ L₂)
    (hL₁ : 2 * (D.R₀ : ℝ) + 8 ≤ L₁)
    (ops : D12SplitGlueOps gL)
    (Q₁ : D.m₁.Y →L[ℝ] Aux D.C₁.n × D.m₁.W)
    (hQ₁ : ∀ y : D.m₁.Y, stabilizedValue D.m₁.op D.C₁.L (Q₁ y) = y)
    (Q₂ : D.m₂.Y →L[ℝ] Aux D.C₂.n × D.m₂.W)
    (hQ₂ : ∀ y : D.m₂.Y, stabilizedValue D.m₂.op D.C₂.L (Q₂ y) = y) :
    Nonempty (D12ApproxInvData gL ops Q₁ Q₂) := by
  have hL₁_basic : (D.R₀ : ℝ) + 4 ≤ L₁ := by linarith [Nat.cast_nonneg (α := ℝ) D.R₀]
  have hneck := d12_const_on_neck gL hL₁_basic
  have hag := d12_agrees_with_shifted_pieces gL hL₁_basic
  have hsh12 : gL.d₁₂.shift = !₂[0, -L₁] := gL.hpre₁₂.1
  let auxCast₁ : Aux D.C₁.n →L[ℝ] Aux gL.S₁₂.n₁ :=
    ⟨(auxCast gL.hmatch₁₂.1.symm).toLinearMap,
      (auxCast gL.hmatch₁₂.1.symm).toLinearMap.continuous_of_finiteDimensional⟩
  let auxCast₂ : Aux D.C₂.n →L[ℝ] Aux gL.S₁₂.n₂ :=
    ⟨(auxCast gL.hmatch₁₂.2.1.symm).toLinearMap,
      (auxCast gL.hmatch₁₂.2.1.symm).toLinearMap.continuous_of_finiteDimensional⟩
  let eCLM : Aux gL.S₁₂.n₁ × Aux gL.S₁₂.n₂ →L[ℝ] Aux (gL.S₁₂.n₁ + gL.S₁₂.n₂) :=
    ⟨gL.S₁₂.e.toLinearMap, gL.S₁₂.e.toLinearMap.continuous_of_finiteDimensional⟩
  let Q_aux : gL.d₁₂.glued.Y →L[ℝ] Aux (gL.S₁₂.n₁ + gL.S₁₂.n₂) :=
    eCLM.comp ((auxCast₁.comp ((ContinuousLinearMap.fst ℝ _ _).comp (Q₁.comp ops.S_pos))).prod
      (auxCast₂.comp ((ContinuousLinearMap.fst ℝ _ _).comp (Q₂.comp ops.S_neg))))
  let Q_sec : gL.d₁₂.glued.Y →L[ℝ] gL.d₁₂.glued.W :=
    ops.cutW_pos.comp ((ContinuousLinearMap.snd ℝ _ _).comp (Q₁.comp ops.S_pos)) +
      ops.cutW_neg.comp ((ContinuousLinearMap.snd ℝ _ _).comp (Q₂.comp ops.S_neg))
  let Q_approx : gL.d₁₂.glued.Y →L[ℝ] Aux (gL.S₁₂.n₁ + gL.S₁₂.n₂) × gL.d₁₂.glued.W :=
    Q_aux.prod Q_sec
  let E_err : gL.d₁₂.glued.Y →L[ℝ] gL.d₁₂.glued.Y :=
    (augmented gL.d₁₂.glued.op gL.S₁₂.L₃).comp Q_approx - ContinuousLinearMap.id ℝ gL.d₁₂.glued.Y
  have hL1_cast : ∀ a₁ : Aux D.C₁.n,
      gL.S₁₂.L₁ (auxCast gL.hmatch₁₂.1.symm a₁) = D.C₁.L a₁ := by
    have hgen : ∀ {n₁ n₂ : ℕ} (hn : n₁ = n₂)
        (L₁ : Aux n₁ →ₗ[ℝ] D.m₁.Y) (L₂ : Aux n₂ →ₗ[ℝ] D.m₁.Y) (a : Aux n₂),
        HEq L₁ L₂ → L₁ (auxCast hn.symm a) = L₂ a := by
      rintro n _ rfl L₁ L₂ a hL; cases eq_of_heq hL
      have ha : auxCast (rfl : n = n) a = a := by ext i; rfl
      rw [ha]
    exact fun a₁ => hgen gL.hmatch₁₂.1 gL.S₁₂.L₁ D.C₁.L a₁ gL.hmatch₁₂.2.2.1
  have hL2_cast : ∀ a₂ : Aux D.C₂.n,
      gL.S₁₂.L₂ (auxCast gL.hmatch₁₂.2.1.symm a₂) = D.C₂.L a₂ := by
    have hgen : ∀ {n₁ n₂ : ℕ} (hn : n₁ = n₂)
        (L₁ : Aux n₁ →ₗ[ℝ] D.m₂.Y) (L₂ : Aux n₂ →ₗ[ℝ] D.m₂.Y) (a : Aux n₂),
        HEq L₁ L₂ → L₁ (auxCast hn.symm a) = L₂ a := by
      rintro n _ rfl L₁ L₂ a hL; cases eq_of_heq hL
      have ha : auxCast (rfl : n = n) a = a := by ext i; rfl
      rw [ha]
    exact fun a₂ => hgen gL.hmatch₁₂.2.1 gL.S₁₂.L₂ D.C₂.L a₂ gL.hmatch₁₂.2.2.2.1
  have hE_rep : ∀ (η : gL.d₁₂.glued.Y) (ξ₁ ξ₂ : PlaneCoord → T.E)
      (θE : PlaneCoord → (PlaneCoord →L[ℝ] T.E)),
      D.m₁.src.rel (Q₁ (ops.S_pos η)).2 ξ₁ →
      D.m₂.src.rel (Q₂ (ops.S_neg η)).2 ξ₂ →
      gL.d₁₂.glued.tgt.rel (E_err η) θE →
      ∀ᵐ y : PlaneCoord,
        θE y = deriv floerCut (y 1 + L₁ / 2 + 2) •
            projDs q D.m₁.stage.path.minus y (ξ₁ (y + !₂[0, -L₁])) +
          (-deriv floerCut (-y 1 + L₁ / 2 + 2)) •
            projDs q D.m₁.stage.path.minus y (ξ₂ (y + !₂[0, L₁])) := by
    intro η ξ₁ ξ₂ θE hξ₁ hξ₂ hθE
    set a₁ := (Q₁ (ops.S_pos η)).1
    set w₁ := (Q₁ (ops.S_pos η)).2
    set a₂ := (Q₂ (ops.S_neg η)).1
    set w₂ := (Q₂ (ops.S_neg η)).2
    obtain ⟨(θ : PlaneCoord → (PlaneCoord →L[ℝ] T.E)), hθ⟩ := gL.d₁₂.glued.tgt.isRealization.exists_rep η
    obtain ⟨(η₁ : PlaneCoord → (PlaneCoord →L[ℝ] T.E)), hη₁⟩ := D.m₁.tgt.isRealization.exists_rep (D.m₁.op w₁)
    obtain ⟨(η₂ : PlaneCoord → (PlaneCoord →L[ℝ] T.E)), hη₂⟩ := D.m₂.tgt.isRealization.exists_rep (D.m₂.op w₂)
    obtain ⟨α₁, hα₁, hα₁_supp⟩ := D.hSupp₁ a₁
    obtain ⟨α₂, hα₂, hα₂_supp⟩ := D.hSupp₂ a₂
    obtain ⟨(η_d1 : PlaneCoord → (PlaneCoord →L[ℝ] T.E)), hη_d1⟩ := gL.d₁₂.glued.tgt.isRealization.exists_rep (gL.d₁₂.glued.op (ops.cutW_pos w₁))
    obtain ⟨(η_d2 : PlaneCoord → (PlaneCoord →L[ℝ] T.E)), hη_d2⟩ := gL.d₁₂.glued.tgt.isRealization.exists_rep (gL.d₁₂.glued.op (ops.cutW_neg w₂))
    have hα₁' : D.m₁.tgt.rel (gL.S₁₂.L₁ (auxCast gL.hmatch₁₂.1.symm a₁)) α₁ := by rwa [hL1_cast a₁]
    have hα₂' : D.m₂.tgt.rel (gL.S₁₂.L₂ (auxCast gL.hmatch₁₂.2.1.symm a₂)) α₂ := by rwa [hL2_cast a₂]
    obtain ⟨α₃g, hα₃g, hα₃g_ae⟩ := gL.S₁₂.Λ_glued _ _ α₁ α₂ hα₁' hα₂'
    have hcomm1 := hOps.weakEquation_cutShift D.m₁ gL.d₁₂.glued (fun _ => q) (fun _ => D.m₁.stage.path.minus)
      (fun s => floerCut (s + L₁ / 2 + 2))
      (contDiff_floerCut'.comp ((contDiff_id.add contDiff_const).add contDiff_const))
      (-L₁) (Iio (-L₁ / 2 - 1)) (Ioi (-L₁ / 2 - 2)) isOpen_Iio isOpen_Ioi
      (fun s => if h : s < -L₁ / 2 - 1 then Or.inl h else Or.inr (show -L₁ / 2 - 2 < s by linarith))
      (fun s hs => floerCut_zero_of_le_one (by change s < -L₁ / 2 - 1 at hs; linarith))
      (fun s hs => by have h := (hag.1 s (by change -L₁ / 2 - 2 < s at hs; linarith)).1; rwa [sub_eq_add_neg] at h)
      (fun s hs => by have h := (hag.1 s (by change -L₁ / 2 - 2 < s at hs; linarith)).2; rwa [sub_eq_add_neg] at h)
      (fun y hy => by
        change gL.d₁₂.glued.stage.map.u ((y 0 : FloerTime), y 1) =
          D.m₁.stage.map.u (((y + !₂[0, -L₁]) 0 : FloerTime), (y + !₂[0, -L₁]) 1)
        have h0 : (y + !₂[0, -L₁]) 0 = y 0 := by simp
        have h1 : (y + !₂[0, -L₁]) 1 = y 1 - L₁ := by simp [sub_eq_add_neg]
        rw [h0, h1]; exact hag.2.1 _ _ (by change -L₁ / 2 - 2 < y 1 at hy; linarith))
      (fun y hy => by
        have hfun : (fun s => floerCut (s + L₁ / 2 + 2)) = fun s => floerCut (s + (L₁ / 2 + 2)) :=
          funext fun s => by congr 1; ring
        rw [hfun, deriv_floerCut_add] at hy
        have hlt : 1 < y 1 + (L₁ / 2 + 2) ∧ y 1 + (L₁ / 2 + 2) < 2 := by
          by_contra hnot; push_neg at hnot
          rcases le_or_lt (y 1 + (L₁ / 2 + 2)) 1 with h1 | h1
          · exact hy (deriv_floerCut_eq_zero_of_not_mem (Or.inl h1))
          · exact hy (deriv_floerCut_eq_zero_of_not_mem (Or.inr (hnot h1)))
        have habs : |y 1| ≤ L₁ - (D.R₀ : ℝ) - 1 := abs_le.mpr ⟨by linarith, by linarith⟩
        exact ⟨(hneck.1 (y 1) habs).2, hneck.2 (y 0 : FloerTime) (y 1) habs⟩)
      hξ₁ (ops.cutW_pos_rep w₁ ξ₁ hξ₁) hη₁ hη_d1
    have hcomm2 := hOps.weakEquation_cutShift D.m₂ gL.d₁₂.glued (fun _ => q) (fun _ => D.m₁.stage.path.minus)
      (fun s => floerCut (-s + L₁ / 2 + 2))
      (contDiff_floerCut'.comp ((contDiff_neg.add contDiff_const).add contDiff_const))
      L₁ (Ioi (L₁ / 2 + 1)) (Iio (L₁ / 2 + 2)) isOpen_Ioi isOpen_Iio
      (fun s => if h : L₁ / 2 + 1 < s then Or.inl h else Or.inr (show s < L₁ / 2 + 2 by linarith))
      (fun s hs => floerCut_zero_of_le_one (by change L₁ / 2 + 1 < s at hs; linarith))
      (fun s hs => (hag.2.2.1 s (by change s < L₁ / 2 + 2 at hs; linarith)).1)
      (fun s hs => (hag.2.2.1 s (by change s < L₁ / 2 + 2 at hs; linarith)).2)
      (fun y hy => by
        change gL.d₁₂.glued.stage.map.u ((y 0 : FloerTime), y 1) =
          D.m₂.stage.map.u (((y + !₂[0, L₁]) 0 : FloerTime), (y + !₂[0, L₁]) 1)
        have h0 : (y + !₂[0, L₁]) 0 = y 0 := by simp
        have h1 : (y + !₂[0, L₁]) 1 = y 1 + L₁ := by simp
        rw [h0, h1]; exact hag.2.2.2 _ _ (by change y 1 < L₁ / 2 + 2 at hy; linarith))
      (fun y hy => by
        have hfun : (fun s => floerCut (-s + L₁ / 2 + 2)) = fun s => floerCut (-s + (L₁ / 2 + 2)) :=
          funext fun s => by congr 1; ring
        rw [hfun, deriv_floerCut_neg_add] at hy
        have hy' : deriv floerCut (-y 1 + (L₁ / 2 + 2)) ≠ 0 := by intro h0; apply hy; simp [h0]
        have hlt : 1 < -y 1 + (L₁ / 2 + 2) ∧ -y 1 + (L₁ / 2 + 2) < 2 := by
          by_contra hnot; push_neg at hnot
          rcases le_or_lt (-y 1 + (L₁ / 2 + 2)) 1 with h1 | h1
          · exact hy' (deriv_floerCut_eq_zero_of_not_mem (Or.inl h1))
          · exact hy' (deriv_floerCut_eq_zero_of_not_mem (Or.inr (hnot h1)))
        have habs : |y 1| ≤ L₁ - (D.R₀ : ℝ) - 1 := abs_le.mpr ⟨by linarith, by linarith⟩
        exact ⟨(hneck.1 (y 1) habs).2, hneck.2 (y 0 : FloerTime) (y 1) habs⟩)
      hξ₂ (ops.cutW_neg_rep w₂ ξ₂ hξ₂) hη₂ hη_d2
    have hsum_eq : E_err η = gL.d₁₂.glued.op (ops.cutW_pos w₁) +
        gL.d₁₂.glued.op (ops.cutW_neg w₂) +
        gL.S₁₂.L₃ (gL.S₁₂.e.toLinearMap
          (auxCast gL.hmatch₁₂.1.symm a₁, auxCast gL.hmatch₁₂.2.1.symm a₂)) + (-1 : ℝ) • η := by
      change (gL.S₁₂.L₃ (gL.S₁₂.e.toLinearMap
          (auxCast gL.hmatch₁₂.1.symm a₁, auxCast gL.hmatch₁₂.2.1.symm a₂)) +
        gL.d₁₂.glued.op (ops.cutW_pos w₁ + ops.cutW_neg w₂)) - η = _
      rw [map_add, neg_one_smul, ← sub_eq_add_neg]; abel
    have hrel_sum : gL.d₁₂.glued.tgt.rel (E_err η)
        (η_d1 + η_d2 + α₃g + (-1 : ℝ) • θ) := by
      rw [hsum_eq]
      exact gL.d₁₂.glued.tgt.isRealization.rel_add _ _ _ _
        (gL.d₁₂.glued.tgt.isRealization.rel_add _ _ _ _
          (gL.d₁₂.glued.tgt.isRealization.rel_add _ _ _ _ hη_d1 hη_d2) hα₃g)
        (gL.d₁₂.glued.tgt.isRealization.rel_smul (-1) η θ hθ)
    have hθE_ae := hOps.target_rep_ae gL.d₁₂.glued hθE hrel_sum
    have hq1_rel : D.m₁.tgt.rel (ops.S_pos η) (α₁ + η₁) := by
      have h := hQ₁ (ops.S_pos η); change D.C₁.L a₁ + D.m₁.op w₁ = ops.S_pos η at h
      rw [← h]; exact D.m₁.tgt.isRealization.rel_add _ _ _ _ hα₁ hη₁
    have hq1_ae := hOps.target_rep_ae D.m₁ hq1_rel (ops.S_pos_rep η θ hθ)
    have hq2_rel : D.m₂.tgt.rel (ops.S_neg η) (α₂ + η₂) := by
      have h := hQ₂ (ops.S_neg η); change D.C₂.L a₂ + D.m₂.op w₂ = ops.S_neg η at h
      rw [← h]; exact D.m₂.tgt.isRealization.rel_add _ _ _ _ hα₂ hη₂
    have hq2_ae := hOps.target_rep_ae D.m₂ hq2_rel (ops.S_neg_rep η θ hθ)
    have hq1_sh := Seminorm.ae_shift (!₂[0, -L₁] : PlaneCoord) hq1_ae
    have hq2_sh := Seminorm.ae_shift (!₂[0, L₁] : PlaneCoord) hq2_ae
    filter_upwards [hθE_ae, hcomm1, hcomm2, hα₃g_ae, hq1_sh, hq2_sh]
      with y hyE hc1 hc2 hαg hq1y hq2y
    have hsh_neg : -gL.d₁₂.shift = !₂[0, L₁] := by rw [hsh12]; ext i; fin_cases i <;> simp
    have hα1_eq : floerCut (y 1) • α₁ (y + gL.d₁₂.shift) =
        floerCut (y 1 + L₁ / 2 + 2) • α₁ (y + !₂[0, -L₁]) := by
      rw [hsh12]
      by_cases hsupp : (D.R₀ : ℝ) ≤ |(y + !₂[0, -L₁]) 1|
      · rw [hα₁_supp _ hsupp, smul_zero, smul_zero]
      · push_neg at hsupp
        have h1 : (y + !₂[0, -L₁]) 1 = y 1 - L₁ := by simp [sub_eq_add_neg]
        rw [h1] at hsupp
        have hy_big : L₁ - (D.R₀ : ℝ) < y 1 := by linarith [(abs_lt.mp hsupp).1]
        rw [floerCut_one_of_two_le (by linarith), floerCut_one_of_two_le (by linarith)]
    have hα2_eq : floerCut (-y 1) • α₂ (y - gL.d₁₂.shift) =
        floerCut (-y 1 + L₁ / 2 + 2) • α₂ (y + !₂[0, L₁]) := by
      rw [sub_eq_add_neg, hsh_neg]
      by_cases hsupp : (D.R₀ : ℝ) ≤ |(y + !₂[0, L₁]) 1|
      · rw [hα₂_supp _ hsupp, smul_zero, smul_zero]
      · push_neg at hsupp
        have h1 : (y + !₂[0, L₁]) 1 = y 1 + L₁ := by simp
        rw [h1] at hsupp
        have hy_small : y 1 < -(L₁ - (D.R₀ : ℝ)) := by linarith [(abs_lt.mp hsupp).2]
        rw [floerCut_one_of_two_le (by linarith), floerCut_one_of_two_le (by linarith)]
    have harg1 : y + !₂[0, -L₁] + !₂[0, L₁] = y := by ext i; fin_cases i <;> simp
    have harg2 : y + !₂[0, L₁] + !₂[0, -L₁] = y := by ext i; fin_cases i <;> simp
    have hs1 : (y + !₂[0, -L₁]) 1 + L₁ = y 1 := by simp
    have hs2 : (y + !₂[0, L₁]) 1 - L₁ = y 1 := by simp
    rw [harg1, hs1] at hq1y
    rw [Pi.add_apply] at hq1y
    rw [harg2, hs2] at hq2y
    rw [Pi.add_apply] at hq2y
    have hp1 : floerCut (y 1 + L₁ / 2 + 2) * floerStep (y 1) = floerStep (y 1) := by
      by_cases hle : y 1 ≤ -1
      · rw [floerStep_zero_of_le_neg_one hle, mul_zero]
      · rw [floerCut_one_of_two_le (by linarith), one_mul]
    have hp2 : floerCut (-y 1 + L₁ / 2 + 2) * (1 - floerStep (y 1)) = 1 - floerStep (y 1) := by
      by_cases hge : 1 ≤ y 1
      · rw [floerStep_one_of_one_le hge, sub_self, mul_zero]
      · rw [floerCut_one_of_two_le (by linarith), one_mul]
    have hfun1 : (fun s => floerCut (s + L₁ / 2 + 2)) = fun s => floerCut (s + (L₁ / 2 + 2)) :=
      funext fun s => by congr 1; ring
    have hfun2 : (fun s => floerCut (-s + L₁ / 2 + 2)) = fun s => floerCut (-s + (L₁ / 2 + 2)) :=
      funext fun s => by congr 1; ring
    rw [hyE]
    simp only [Pi.add_apply, Pi.smul_apply]
    rw [hc1, hc2, hαg, hα1_eq, hα2_eq, hfun1, hfun2, deriv_floerCut_add, deriv_floerCut_neg_add]
    have hadd1 : y 1 + (L₁ / 2 + 2) = y 1 + L₁ / 2 + 2 := by ring
    have hadd2 : -y 1 + (L₁ / 2 + 2) = -y 1 + L₁ / 2 + 2 := by ring
    rw [hadd1, hadd2]
    have hcomb1 : floerCut (y 1 + L₁ / 2 + 2) • α₁ (y + !₂[0, -L₁]) +
        floerCut (y 1 + L₁ / 2 + 2) • η₁ (y + !₂[0, -L₁]) = floerStep (y 1) • θ y := by
      rw [← smul_add, hq1y, smul_smul, hp1]
    have hcomb2 : floerCut (-y 1 + L₁ / 2 + 2) • α₂ (y + !₂[0, L₁]) +
        floerCut (-y 1 + L₁ / 2 + 2) • η₂ (y + !₂[0, L₁]) = (1 - floerStep (y 1)) • θ y := by
      rw [← smul_add, hq2y, smul_smul, hp2]
    have hcomb : floerStep (y 1) • θ y + (1 - floerStep (y 1)) • θ y + (-1 : ℝ) • θ y = 0 := by
      rw [← add_smul, add_sub_cancel, one_smul, neg_one_smul, add_neg_cancel]
    calc (floerCut (y 1 + L₁ / 2 + 2) • η₁ (y + !₂[0, -L₁]) +
            deriv floerCut (y 1 + L₁ / 2 + 2) • projDs q D.m₁.stage.path.minus y (ξ₁ (y + !₂[0, -L₁]))) +
          (floerCut (-y 1 + L₁ / 2 + 2) • η₂ (y + !₂[0, L₁]) +
            (-deriv floerCut (-y 1 + L₁ / 2 + 2)) • projDs q D.m₁.stage.path.minus y (ξ₂ (y + !₂[0, L₁]))) +
          (floerCut (y 1 + L₁ / 2 + 2) • α₁ (y + !₂[0, -L₁]) +
            floerCut (-y 1 + L₁ / 2 + 2) • α₂ (y + !₂[0, L₁])) +
          (-1 : ℝ) • θ y
        = (floerCut (y 1 + L₁ / 2 + 2) • α₁ (y + !₂[0, -L₁]) +
            floerCut (y 1 + L₁ / 2 + 2) • η₁ (y + !₂[0, -L₁])) +
          (floerCut (-y 1 + L₁ / 2 + 2) • α₂ (y + !₂[0, L₁]) +
            floerCut (-y 1 + L₁ / 2 + 2) • η₂ (y + !₂[0, L₁])) +
          (-1 : ℝ) • θ y +
          (deriv floerCut (y 1 + L₁ / 2 + 2) • projDs q D.m₁.stage.path.minus y (ξ₁ (y + !₂[0, -L₁])) +
            (-deriv floerCut (-y 1 + L₁ / 2 + 2)) • projDs q D.m₁.stage.path.minus y (ξ₂ (y + !₂[0, L₁]))) := by abel
      _ = _ := by rw [hcomb1, hcomb2, hcomb, zero_add]
  have hdef_rep : ∀ (x : D.K) (ξ₁ ξ₂ : PlaneCoord → T.E)
      (θ₀ : PlaneCoord → (PlaneCoord →L[ℝ] T.E)),
      let e1 := stabilizedKernelCast D.m₁.op D.C₁.L gL.S₁₂.L₁ gL.hmatch₁₂.1.symm gL.hmatch₁₂.2.2.1.symm
      let e2 := stabilizedKernelCast D.m₂.op D.C₂.L gL.S₁₂.L₂ gL.hmatch₁₂.2.1.symm gL.hmatch₁₂.2.2.2.1.symm
      D.m₁.src.rel x.1.1.2 ξ₁ →
      D.m₂.src.rel x.2.1.1.2 ξ₂ →
      gL.d₁₂.glued.tgt.rel (stabilizedValue gL.d₁₂.glued.op gL.S₁₂.L₃
        (gL.d₁₂.preglueKernel gL.S₁₂.e gL.S₁₂.L₁ gL.S₁₂.L₂ (e1 x.1, e2 x.2.1))) θ₀ →
      ∀ᵐ y : PlaneCoord,
        θ₀ y = deriv floerCut (y 1) • projDs q D.m₁.stage.path.minus y (ξ₁ (y + !₂[0, -L₁])) +
          (-deriv floerCut (-y 1)) • projDs q D.m₁.stage.path.minus y (ξ₂ (y + !₂[0, L₁])) := by
    intro x ξ₁ ξ₂ θ₀ e1 e2 hξ₁ hξ₂ hθ₀
    obtain ⟨w₁_cut, hw₁_cut⟩ := hOps.mkCutShiftSourceRight D.m₁ gL.d₁₂.glued
      floerCut contDiff_floerCut' 1 2 (-L₁)
      (fun _ hs => floerCut_zero_of_le_one hs)
      (fun _ hs => floerCut_one_of_two_le hs)
      (fun t s hs => by have h := hag.2.1 t s (by linarith); rwa [sub_eq_add_neg] at h)
    obtain ⟨w₂_cut, hw₂_cut⟩ := hOps.mkCutShiftSourceLeft D.m₂ gL.d₁₂.glued
      (fun s => floerCut (-s)) (contDiff_floerCut'.comp contDiff_neg) (-1) (-2) L₁
      (fun _ hs => floerCut_zero_of_le_one (by linarith))
      (fun _ hs => floerCut_one_of_two_le (by linarith))
      (fun t s hs => hag.2.2.2 t s (by linarith))
    have hpre_eq : gL.d₁₂.preglue (x.1.1.2, x.2.1.1.2) = w₁_cut x.1.1.2 + w₂_cut x.2.1.1.2 := by
      obtain ⟨ξp, hξp, hξp_ae⟩ := gL.d₁₂.preglue_rep x.1.1.2 x.2.1.1.2 ξ₁ ξ₂ hξ₁ hξ₂
      have hsum := gL.d₁₂.glued.src.isRealization.rel_add _ _ _ _
        (hw₁_cut x.1.1.2 ξ₁ hξ₁) (hw₂_cut x.2.1.1.2 ξ₂ hξ₂)
      have hae : AEEqOnPlane ξp
          ((fun y => floerCut (y 1) • ξ₁ (y + !₂[0, -L₁])) +
            (fun y => floerCut (-y 1) • ξ₂ (y + !₂[0, L₁]))) := by
        filter_upwards [hξp_ae] with y hy
        rw [hy, hsh12]
        have hneg : y - !₂[0, -L₁] = y + !₂[0, L₁] := by ext i; fin_cases i <;> simp
        rw [hneg]; rfl
      exact gL.d₁₂.glued.src.rel_injective
        (gL.d₁₂.glued.src.ae_rep _ _ _ hξp hae (gL.d₁₂.glued.src.isRealization.rep_mem _ _ hsum)) hsum
    obtain ⟨(η₁ : PlaneCoord → (PlaneCoord →L[ℝ] T.E)), hη₁⟩ := D.m₁.tgt.isRealization.exists_rep (D.m₁.op x.1.1.2)
    obtain ⟨(η₂ : PlaneCoord → (PlaneCoord →L[ℝ] T.E)), hη₂⟩ := D.m₂.tgt.isRealization.exists_rep (D.m₂.op x.2.1.1.2)
    obtain ⟨α₁, hα₁, hα₁_supp⟩ := D.hSupp₁ x.1.1.1
    obtain ⟨α₂, hα₂, hα₂_supp⟩ := D.hSupp₂ x.2.1.1.1
    have hker₁ : D.C₁.L x.1.1.1 + D.m₁.op x.1.1.2 = 0 := x.1.2
    have hker₂ : D.C₂.L x.2.1.1.1 + D.m₂.op x.2.1.1.2 = 0 := x.2.1.2
    have hαη₁ : AEEqOnPlane (α₁ + η₁) (fun _ => 0) := by
      have hrel := D.m₁.tgt.isRealization.rel_add _ _ _ _ hα₁ hη₁
      rw [hker₁] at hrel
      exact hOps.target_rep_ae D.m₁ hrel (by simpa using D.m₁.tgt.isRealization.rel_smul 0 _ _ hη₁)
    have hαη₂ : AEEqOnPlane (α₂ + η₂) (fun _ => 0) := by
      have hrel := D.m₂.tgt.isRealization.rel_add _ _ _ _ hα₂ hη₂
      rw [hker₂] at hrel
      exact hOps.target_rep_ae D.m₂ hrel (by simpa using D.m₂.tgt.isRealization.rel_smul 0 _ _ hη₂)
    obtain ⟨(η_d1 : PlaneCoord → (PlaneCoord →L[ℝ] T.E)), hη_d1⟩ := gL.d₁₂.glued.tgt.isRealization.exists_rep (gL.d₁₂.glued.op (w₁_cut x.1.1.2))
    obtain ⟨(η_d2 : PlaneCoord → (PlaneCoord →L[ℝ] T.E)), hη_d2⟩ := gL.d₁₂.glued.tgt.isRealization.exists_rep (gL.d₁₂.glued.op (w₂_cut x.2.1.1.2))
    have hα₁' : D.m₁.tgt.rel (gL.S₁₂.L₁ (e1 x.1).1.1) α₁ := by
      change D.m₁.tgt.rel (gL.S₁₂.L₁ (auxCast gL.hmatch₁₂.1.symm x.1.1.1)) α₁
      rwa [hL1_cast x.1.1.1]
    have hα₂' : D.m₂.tgt.rel (gL.S₁₂.L₂ (e2 x.2.1).1.1) α₂ := by
      change D.m₂.tgt.rel (gL.S₁₂.L₂ (auxCast gL.hmatch₁₂.2.1.symm x.2.1.1.1)) α₂
      rwa [hL2_cast x.2.1.1.1]
    obtain ⟨α₃g, hα₃g, hα₃g_ae⟩ := gL.S₁₂.Λ_glued _ _ α₁ α₂ hα₁' hα₂'
    have hcomm1 := hOps.weakEquation_cutShift D.m₁ gL.d₁₂.glued (fun _ => q) (fun _ => D.m₁.stage.path.minus)
      floerCut contDiff_floerCut' (-L₁) (Iio 1) (Ioi 0) isOpen_Iio isOpen_Ioi
      (fun s => if h : s < 1 then Or.inl h else Or.inr (show 0 < s by linarith))
      (fun s hs => floerCut_zero_of_le_one (le_of_lt hs))
      (fun s hs => by have h := (hag.1 s (by change 0 < s at hs; linarith)).1; rwa [sub_eq_add_neg] at h)
      (fun s hs => by have h := (hag.1 s (by change 0 < s at hs; linarith)).2; rwa [sub_eq_add_neg] at h)
      (fun y hy => by
        change gL.d₁₂.glued.stage.map.u ((y 0 : FloerTime), y 1) =
          D.m₁.stage.map.u (((y + !₂[0, -L₁]) 0 : FloerTime), (y + !₂[0, -L₁]) 1)
        have h0 : (y + !₂[0, -L₁]) 0 = y 0 := by simp
        have h1 : (y + !₂[0, -L₁]) 1 = y 1 - L₁ := by simp [sub_eq_add_neg]
        rw [h0, h1]; exact hag.2.1 _ _ (by change 0 < y 1 at hy; linarith))
      (fun y hy => by
        have hlt : 1 < y 1 ∧ y 1 < 2 := by
          by_contra hnot; push_neg at hnot
          rcases le_or_lt (y 1) 1 with h1 | h1
          · exact hy (deriv_floerCut_eq_zero_of_not_mem (Or.inl h1))
          · exact hy (deriv_floerCut_eq_zero_of_not_mem (Or.inr (hnot h1)))
        have habs : |y 1| ≤ L₁ - (D.R₀ : ℝ) - 1 := abs_le.mpr ⟨by linarith, by linarith⟩
        exact ⟨(hneck.1 (y 1) habs).2, hneck.2 (y 0 : FloerTime) (y 1) habs⟩)
      hξ₁ (hw₁_cut x.1.1.2 ξ₁ hξ₁) hη₁ hη_d1
    have hcomm2 := hOps.weakEquation_cutShift D.m₂ gL.d₁₂.glued (fun _ => q) (fun _ => D.m₁.stage.path.minus)
      (fun s => floerCut (-s)) (contDiff_floerCut'.comp contDiff_neg) L₁
      (Ioi (-1)) (Iio 0) isOpen_Ioi isOpen_Iio
      (fun s => if h : -1 < s then Or.inl h else Or.inr (show s < 0 by linarith))
      (fun s hs => floerCut_zero_of_le_one (by change -1 < s at hs; linarith))
      (fun s hs => (hag.2.2.1 s (by change s < 0 at hs; linarith)).1)
      (fun s hs => (hag.2.2.1 s (by change s < 0 at hs; linarith)).2)
      (fun y hy => by
        change gL.d₁₂.glued.stage.map.u ((y 0 : FloerTime), y 1) =
          D.m₂.stage.map.u (((y + !₂[0, L₁]) 0 : FloerTime), (y + !₂[0, L₁]) 1)
        have h0 : (y + !₂[0, L₁]) 0 = y 0 := by simp
        have h1 : (y + !₂[0, L₁]) 1 = y 1 + L₁ := by simp
        rw [h0, h1]; exact hag.2.2.2 _ _ (by change y 1 < 0 at hy; linarith))
      (fun y hy => by
        rw [deriv_floerCut_neg] at hy
        have hy' : deriv floerCut (-y 1) ≠ 0 := by intro h0; apply hy; simp [h0]
        have hlt : 1 < -y 1 ∧ -y 1 < 2 := by
          by_contra hnot; push_neg at hnot
          rcases le_or_lt (-y 1) 1 with h1 | h1
          · exact hy' (deriv_floerCut_eq_zero_of_not_mem (Or.inl h1))
          · exact hy' (deriv_floerCut_eq_zero_of_not_mem (Or.inr (hnot h1)))
        have habs : |y 1| ≤ L₁ - (D.R₀ : ℝ) - 1 := abs_le.mpr ⟨by linarith, by linarith⟩
        exact ⟨(hneck.1 (y 1) habs).2, hneck.2 (y 0 : FloerTime) (y 1) habs⟩)
      hξ₂ (hw₂_cut x.2.1.1.2 ξ₂ hξ₂) hη₂ hη_d2
    have hval_eq : stabilizedValue gL.d₁₂.glued.op gL.S₁₂.L₃
        (gL.d₁₂.preglueKernel gL.S₁₂.e gL.S₁₂.L₁ gL.S₁₂.L₂ (e1 x.1, e2 x.2.1)) =
        gL.d₁₂.glued.op (w₁_cut x.1.1.2) + gL.d₁₂.glued.op (w₂_cut x.2.1.1.2) +
          gL.S₁₂.L₃ (gL.S₁₂.e.toLinearMap ((e1 x.1).1.1, (e2 x.2.1).1.1)) := by
      change gL.S₁₂.L₃ (gL.S₁₂.e.toLinearMap ((e1 x.1).1.1, (e2 x.2.1).1.1)) +
        gL.d₁₂.glued.op (gL.d₁₂.preglue (x.1.1.2, x.2.1.1.2)) = _
      rw [hpre_eq, map_add]; abel
    have hrel_sum : gL.d₁₂.glued.tgt.rel (stabilizedValue gL.d₁₂.glued.op gL.S₁₂.L₃
        (gL.d₁₂.preglueKernel gL.S₁₂.e gL.S₁₂.L₁ gL.S₁₂.L₂ (e1 x.1, e2 x.2.1)))
        (η_d1 + η_d2 + α₃g) := by
      rw [hval_eq]
      exact gL.d₁₂.glued.tgt.isRealization.rel_add _ _ _ _
        (gL.d₁₂.glued.tgt.isRealization.rel_add _ _ _ _ hη_d1 hη_d2) hα₃g
    have hθ₀_ae := hOps.target_rep_ae gL.d₁₂.glued hθ₀ hrel_sum
    have hαη₁_sh := Seminorm.ae_shift (!₂[0, -L₁] : PlaneCoord) hαη₁
    have hαη₂_sh := Seminorm.ae_shift (!₂[0, L₁] : PlaneCoord) hαη₂
    filter_upwards [hθ₀_ae, hcomm1, hcomm2, hα₃g_ae, hαη₁_sh, hαη₂_sh]
      with y hy0 hc1 hc2 hαg h01 h02
    have hsh_neg : -gL.d₁₂.shift = !₂[0, L₁] := by rw [hsh12]; ext i; fin_cases i <;> simp
    rw [hy0]
    simp only [Pi.add_apply]
    rw [hc1, hc2, hαg, hsh12, sub_eq_add_neg, show -(!₂[0, -L₁] : PlaneCoord) = !₂[0, L₁] by
      ext i; fin_cases i <;> simp, deriv_floerCut_neg]
    have h1 : floerCut (y 1) • η₁ (y + !₂[0, -L₁]) + floerCut (y 1) • α₁ (y + !₂[0, -L₁]) = 0 := by
      rw [← smul_add, add_comm]; change floerCut (y 1) • (α₁ + η₁) (y + !₂[0, -L₁]) = 0
      rw [h01, smul_zero]
    have h2 : floerCut (-y 1) • η₂ (y + !₂[0, L₁]) + floerCut (-y 1) • α₂ (y + !₂[0, L₁]) = 0 := by
      rw [← smul_add, add_comm]; change floerCut (-y 1) • (α₂ + η₂) (y + !₂[0, L₁]) = 0
      rw [h02, smul_zero]
    calc (floerCut (y 1) • η₁ (y + !₂[0, -L₁]) +
            deriv floerCut (y 1) • projDs q D.m₁.stage.path.minus y (ξ₁ (y + !₂[0, -L₁]))) +
          (floerCut (-y 1) • η₂ (y + !₂[0, L₁]) +
            (-deriv floerCut (-y 1)) • projDs q D.m₁.stage.path.minus y (ξ₂ (y + !₂[0, L₁]))) +
          (floerCut (y 1) • α₁ (y + !₂[0, -L₁]) + floerCut (-y 1) • α₂ (y + !₂[0, L₁]))
        = (floerCut (y 1) • η₁ (y + !₂[0, -L₁]) + floerCut (y 1) • α₁ (y + !₂[0, -L₁])) +
          (floerCut (-y 1) • η₂ (y + !₂[0, L₁]) + floerCut (-y 1) • α₂ (y + !₂[0, L₁])) +
          (deriv floerCut (y 1) • projDs q D.m₁.stage.path.minus y (ξ₁ (y + !₂[0, -L₁])) +
            (-deriv floerCut (-y 1)) • projDs q D.m₁.stage.path.minus y (ξ₂ (y + !₂[0, L₁]))) := by abel
      _ = _ := by rw [h1, h2, add_zero, zero_add]
  refine ⟨⟨Q_approx, E_err, ?_, fun _ => rfl, fun _ => rfl, ?_, ?_, ?_, ?_⟩⟩
  · intro η
    change gL.S₁₂.L₃ (Q_approx η).1 + gL.d₁₂.glued.op (Q_approx η).2 =
      η + (gL.S₁₂.L₃ (Q_approx η).1 + gL.d₁₂.glued.op (Q_approx η).2 - η)
    abel
  · intro η ξ₂ θp hξ₂ hθp
    obtain ⟨ξ₁, hξ₁⟩ := D.m₁.src.isRealization.exists_rep (Q₁ (ops.S_pos η)).2
    obtain ⟨θE, hθE⟩ := gL.d₁₂.glued.tgt.isRealization.exists_rep (E_err η)
    have hE_ae := hE_rep η ξ₁ ξ₂ θE hξ₁ hξ₂ hθE
    have hSp := hOps.target_rep_ae D.m₁ hθp (ops.S_pos_rep (E_err η) θE hθE)
    have hE_sh := Seminorm.ae_shift (!₂[0, L₁] : PlaneCoord) hE_ae
    filter_upwards [hSp, hE_sh] with y hyp hyE
    rw [hyp, hyE, smul_add, smul_smul, smul_smul]
    have h1 : (y + !₂[0, L₁]) 1 = y 1 + L₁ := by simp
    have h0 : (y + !₂[0, L₁]) 0 = y 0 := by simp
    have harg : y + !₂[0, L₁] + !₂[0, L₁] = y + !₂[0, 2 * L₁] := by
      ext i; fin_cases i <;> simp; ring
    have ht1 : floerStep (y 1 + L₁) * deriv floerCut ((y + !₂[0, L₁]) 1 + L₁ / 2 + 2) = 0 := by
      rw [h1]
      by_cases hle : y 1 + L₁ ≤ -1
      · rw [floerStep_zero_of_le_neg_one hle, zero_mul]
      · rw [deriv_floerCut_eq_zero_of_not_mem (Or.inr (by linarith)), mul_zero]
    have ht2 : floerStep (y 1 + L₁) * (-deriv floerCut (-(y + !₂[0, L₁]) 1 + L₁ / 2 + 2)) =
        -deriv floerCut (-(y 1) - (L₁ / 2 - 1) + 1) := by
      rw [h1]
      have harg_eq : -(y 1 + L₁) + L₁ / 2 + 2 = -(y 1) - (L₁ / 2 - 1) + 1 := by ring
      rw [harg_eq]
      by_cases hge : 1 ≤ y 1 + L₁
      · rw [floerStep_one_of_one_le hge, one_mul]
      · rw [deriv_floerCut_eq_zero_of_not_mem (Or.inr (by linarith)), neg_zero, mul_zero]
    have hproj : projDs q D.m₁.stage.path.minus (y + !₂[0, L₁]) = projDs q D.m₁.stage.path.minus y := by
      ext v u; dsimp only [projDs]; rw [h0]
    rw [ht1, zero_smul, zero_add, ht2, hproj, harg]
  · intro η ξ₁ θn hξ₁ hθn
    obtain ⟨ξ₂, hξ₂⟩ := D.m₂.src.isRealization.exists_rep (Q₂ (ops.S_neg η)).2
    obtain ⟨θE, hθE⟩ := gL.d₁₂.glued.tgt.isRealization.exists_rep (E_err η)
    have hE_ae := hE_rep η ξ₁ ξ₂ θE hξ₁ hξ₂ hθE
    have hSn := hOps.target_rep_ae D.m₂ hθn (ops.S_neg_rep (E_err η) θE hθE)
    have hE_sh := Seminorm.ae_shift (!₂[0, -L₁] : PlaneCoord) hE_ae
    filter_upwards [hSn, hE_sh] with y hyn hyE
    rw [hyn, hyE, smul_add, smul_smul, smul_smul]
    have h1 : (y + !₂[0, -L₁]) 1 = y 1 - L₁ := by simp [sub_eq_add_neg]
    have h0 : (y + !₂[0, -L₁]) 0 = y 0 := by simp
    have harg : y + !₂[0, -L₁] + !₂[0, -L₁] = y - !₂[0, 2 * L₁] := by
      ext i; fin_cases i <;> simp; ring
    have ht2 : (1 - floerStep (y 1 - L₁)) * (-deriv floerCut (-(y + !₂[0, -L₁]) 1 + L₁ / 2 + 2)) = 0 := by
      rw [h1]
      by_cases hge : 1 ≤ y 1 - L₁
      · rw [floerStep_one_of_one_le hge, sub_self, zero_mul]
      · rw [deriv_floerCut_eq_zero_of_not_mem (Or.inr (by linarith)), neg_zero, mul_zero]
    have ht1 : (1 - floerStep (y 1 - L₁)) * deriv floerCut ((y + !₂[0, -L₁]) 1 + L₁ / 2 + 2) =
        deriv floerCut (y 1 - (L₁ / 2 - 1) + 1) := by
      rw [h1]
      have harg_eq : y 1 - L₁ + L₁ / 2 + 2 = y 1 - (L₁ / 2 - 1) + 1 := by ring
      rw [harg_eq]
      by_cases hle : y 1 - L₁ ≤ -1
      · rw [floerStep_zero_of_le_neg_one hle, sub_zero, one_mul]
      · rw [deriv_floerCut_eq_zero_of_not_mem (Or.inr (by linarith)), mul_zero]
    have hproj : projDs q D.m₁.stage.path.minus (y + !₂[0, -L₁]) = projDs q D.m₂.stage.path.plus y := by
      ext v u; dsimp only [projDs]; rw [h0, D.h₁₂]
    rw [ht2, zero_smul, add_zero, ht1, hproj, harg]
  · intro x ξ₁ θp e1 e2 hξ₁ hθp
    obtain ⟨ξ₂, hξ₂⟩ := D.m₂.src.isRealization.exists_rep x.2.1.1.2
    obtain ⟨θ₀, hθ₀⟩ := gL.d₁₂.glued.tgt.isRealization.exists_rep _
    have h0_ae := hdef_rep x ξ₁ ξ₂ θ₀ hξ₁ hξ₂ hθ₀
    have hSp := hOps.target_rep_ae D.m₁ hθp (ops.S_pos_rep _ θ₀ hθ₀)
    have h0_sh := Seminorm.ae_shift (!₂[0, L₁] : PlaneCoord) h0_ae
    filter_upwards [hSp, h0_sh] with y hyp hy0
    rw [hyp, hy0, smul_add, smul_smul, smul_smul]
    have h1 : (y + !₂[0, L₁]) 1 = y 1 + L₁ := by simp
    have h0 : (y + !₂[0, L₁]) 0 = y 0 := by simp
    have harg : y + !₂[0, L₁] + !₂[0, -L₁] = y := by ext i; fin_cases i <;> simp
    have ht2 : floerStep (y 1 + L₁) * (-deriv floerCut (-(y + !₂[0, L₁]) 1)) = 0 := by
      rw [h1]
      by_cases hle : y 1 + L₁ ≤ -1
      · rw [floerStep_zero_of_le_neg_one hle, zero_mul]
      · rw [deriv_floerCut_eq_zero_of_not_mem (Or.inl (by linarith)), neg_zero, mul_zero]
    have ht1 : floerStep (y 1 + L₁) * deriv floerCut ((y + !₂[0, L₁]) 1) =
        deriv floerCut (2 - (-(y 1) - (L₁ - 2))) := by
      rw [h1]
      have harg_eq : y 1 + L₁ = 2 - (-(y 1) - (L₁ - 2)) := by ring
      rw [← harg_eq]
      by_cases hge : 1 ≤ y 1 + L₁
      · rw [floerStep_one_of_one_le hge, one_mul]
      · rw [deriv_floerCut_eq_zero_of_not_mem (Or.inl (by linarith)), mul_zero]
    have hproj : projDs q D.m₁.stage.path.minus (y + !₂[0, L₁]) = projDs q D.m₁.stage.path.minus y := by
      ext v u; dsimp only [projDs]; rw [h0]
    rw [ht2, zero_smul, add_zero, ht1, hproj, harg]
  · intro x ξ₂ θn e1 e2 hξ₂ hθn
    obtain ⟨ξ₁, hξ₁⟩ := D.m₁.src.isRealization.exists_rep x.1.1.2
    obtain ⟨θ₀, hθ₀⟩ := gL.d₁₂.glued.tgt.isRealization.exists_rep _
    have h0_ae := hdef_rep x ξ₁ ξ₂ θ₀ hξ₁ hξ₂ hθ₀
    have hSn := hOps.target_rep_ae D.m₂ hθn (ops.S_neg_rep _ θ₀ hθ₀)
    have h0_sh := Seminorm.ae_shift (!₂[0, -L₁] : PlaneCoord) h0_ae
    filter_upwards [hSn, h0_sh] with y hyn hy0
    rw [hyn, hy0, smul_add, smul_smul, smul_smul]
    have h1 : (y + !₂[0, -L₁]) 1 = y 1 - L₁ := by simp [sub_eq_add_neg]
    have h0 : (y + !₂[0, -L₁]) 0 = y 0 := by simp
    have harg : y + !₂[0, -L₁] + !₂[0, L₁] = y := by ext i; fin_cases i <;> simp
    have ht1 : (1 - floerStep (y 1 - L₁)) * deriv floerCut ((y + !₂[0, -L₁]) 1) = 0 := by
      rw [h1]
      by_cases hge : 1 ≤ y 1 - L₁
      · rw [floerStep_one_of_one_le hge, sub_self, zero_mul]
      · rw [deriv_floerCut_eq_zero_of_not_mem (Or.inl (by linarith)), mul_zero]
    have ht2 : (1 - floerStep (y 1 - L₁)) * (-deriv floerCut (-(y + !₂[0, -L₁]) 1)) =
        -deriv floerCut (2 - (y 1 - (L₁ - 2))) := by
      rw [h1]
      have harg_eq : -(y 1 - L₁) = 2 - (y 1 - (L₁ - 2)) := by ring
      rw [← harg_eq]
      by_cases hle : y 1 - L₁ ≤ -1
      · rw [floerStep_zero_of_le_neg_one hle, sub_zero, one_mul]
      · rw [deriv_floerCut_eq_zero_of_not_mem (Or.inl (by linarith)), neg_zero, mul_zero]
    have hproj : projDs q D.m₁.stage.path.minus (y + !₂[0, -L₁]) = projDs q D.m₂.stage.path.plus y := by
      ext v u; dsimp only [projDs]; rw [h0, D.h₁₂]
    rw [ht1, zero_smul, zero_add, ht2, hproj, harg]

set_option maxHeartbeats 1600000 in
/-- Stage-1 two-fold projection residual bound on `gL.d₁₂`:
for any `ε > 0`, there exists `M₁ ≥ R₀ + 4` such that for all `L₁ ≥ M₁`, `gL`, `x : D.K`,
the Stage-1 residual `r12` has `ℓ² ⊕ L²` norm `≤ ε * tripleL2Norm D x`. -/
theorem exists_d12_proj_error_bound
    (hBase : EndpointLeftIterBaseBundle)
    (hTube : EndpointLeftIterTubeProjBundle)
    (hOps : EndpointLeftIterShiftOpsBundle)
    {T : FloerTarget} {p q r s : FloerEnd T} {k : ℕ} {δ : ℝ}
    (D : SmoothTripleData T p q r s k δ) (ε : ℝ) (hε : 0 < ε) :
    ∃ M₁ : ℝ, (D.R₀ : ℝ) + 4 ≤ M₁ ∧
      ∀ (L₁ L₂ : ℝ) (gL : LeftIteratedGluing D L₁ L₂),
        M₁ ≤ L₁ →
        ∀ x : D.K,
          let e1 := stabilizedKernelCast D.m₁.op D.C₁.L gL.S₁₂.L₁ gL.hmatch₁₂.1.symm gL.hmatch₁₂.2.2.1.symm
          let e2 := stabilizedKernelCast D.m₂.op D.C₂.L gL.S₁₂.L₂ gL.hmatch₁₂.2.1.symm gL.hmatch₁₂.2.2.2.1.symm
          let r12 : Aux (gL.S₁₂.n₁ + gL.S₁₂.n₂) × gL.d₁₂.glued.W :=
            gL.d₁₂.preglueKernel gL.S₁₂.e gL.S₁₂.L₁ gL.S₁₂.L₂ (e1 x.1, e2 x.2.1) -
              (gL.κ₁₂ (e1 x.1, e2 x.2.1) : Aux (gL.S₁₂.n₁ + gL.S₁₂.n₂) × gL.d₁₂.glued.W)
          Real.sqrt ((∑ i : Fin (gL.S₁₂.n₁ + gL.S₁₂.n₂), (r12.1 i) ^ 2) +
            gL.d₁₂.inner ⟨r12.2, gL.hl2₁₂.symm ▸ Submodule.mem_top⟩
              ⟨r12.2, gL.hl2₁₂.symm ▸ Submodule.mem_top⟩) ≤
            ε * tripleL2Norm D x := by
  have hδ : 0 < δ := D.m₁.stage.small.2.1
  obtain ⟨Q₁, hQ₁⟩ := hBase.stabilized_right_inverse D.m₁ D.C₁.L D.C₁.surj
  obtain ⟨Q₂, hQ₂⟩ := hBase.stabilized_right_inverse D.m₂ D.C₂.L D.C₂.surj
  obtain ⟨CL₁, hCL₁_nn, hCL₁⟩ := hBase.floerL2NormSq_le_const D.m₁
  obtain ⟨CL₂, hCL₂_nn, hCL₂⟩ := hBase.floerL2NormSq_le_const D.m₂
  -- Cross-operator bounds from Section 9
  obtain ⟨C₁₂, L₁₂_0, hC₁₂_nn, _, hK₁₂⟩ :=
    hTube.crossProjDs_neg_to_pos D.m₁ D.m₂ D.hSmooth₁ D.hSmooth₂
      contDiff_deriv_floerCut_shift deriv_floerCut_shift_supp
  obtain ⟨C₂₁, L₂₁_0, hC₂₁_nn, _, hK₂₁⟩ :=
    hTube.crossProjDs_pos_to_neg D.m₁ D.m₂ D.hSmooth₁ D.hSmooth₂
      (contDiff_deriv_floerCut_shift.neg) (fun s hs => by simp [deriv_floerCut_shift_supp s hs])
  -- Contraction threshold `M_contr` so `(C₁₂ * ‖Q₁‖ + C₂₁ * ‖Q₂‖) * exp(-δ * L₁) ≤ 1/2`
  set A_contr : ℝ := C₁₂ * ‖Q₁‖ + C₂₁ * ‖Q₂‖ + 1
  have hA_pos : 0 < A_contr := by positivity
  set M_contr : ℝ := max (2 * (D.R₀ : ℝ) + 8)
    (max (2 * (max L₁₂_0 L₂₁_0 + 2)) (Real.log (2 * A_contr) / δ + 1))
  -- L²-to-Y conversion constant `C_tot`
  set C_aux : ℝ := (D.C₁.n : ℝ) * ‖Q₁‖ ^ 2 + (D.C₂.n : ℝ) * ‖Q₂‖ ^ 2
  set C_sec : ℝ := 2 * CL₁ * ‖Q₁‖ ^ 2 + 2 * CL₂ * ‖Q₂‖ ^ 2
  set C_tot : ℝ := Real.sqrt (C_aux + C_sec) + 1
  have hC_tot_pos : 0 < C_tot := by positivity
  set ε' : ℝ := ε / (4 * C_tot)
  have hε' : 0 < ε' := by positivity
  -- Defect decay thresholds from `hOps.exists_selfTailProjDs_kernel_bound`
  have hψ_rev : ContDiff ℝ ∞ (fun s : ℝ => deriv floerCut (2 - s)) :=
    contDiff_deriv_floerCut.comp (contDiff_const.sub contDiff_id)
  have hψ_rev_supp : ∀ s : ℝ, s ∉ Set.Icc (0 : ℝ) 1 → deriv floerCut (2 - s) = 0 := by
    intro s hs; apply deriv_floerCut_eq_zero_of_not_mem
    by_contra hnot; push_neg at hnot; exact hs ⟨by linarith, by linarith⟩
  obtain ⟨c₁_0, _, hc₁⟩ := hOps.exists_selfTailProjDs_kernel_bound D.m₁ D.C₁ D.hSmooth₁ false
    hψ_rev hψ_rev_supp hε'
  obtain ⟨c₂_0, _, hc₂⟩ := hOps.exists_selfTailProjDs_kernel_bound D.m₂ D.C₂ D.hSmooth₂ true
    hψ_rev.neg (fun s hs => by simp [hψ_rev_supp s hs]) hε'
  set M₁ : ℝ := max M_contr (max c₁_0 c₂_0 + 2)
  have hM₁_R₀ : (D.R₀ : ℝ) + 4 ≤ M₁ := by
    have h1 : (D.R₀ : ℝ) + 4 ≤ 2 * (D.R₀ : ℝ) + 8 := by linarith [Nat.cast_nonneg (α := ℝ) D.R₀]
    exact h1.trans ((le_max_left _ _).trans (le_max_left _ _))
  refine ⟨M₁, hM₁_R₀, fun L₁ L₂ gL hL₁ x => ?_⟩
  intro e1 e2 r12
  have hL₁_2R : 2 * (D.R₀ : ℝ) + 8 ≤ L₁ := ((le_max_left _ _).trans (le_max_left _ _)).trans hL₁
  have hL₁_L0 : max L₁₂_0 L₂₁_0 + 2 ≤ L₁ / 2 := by
    have h1 : 2 * (max L₁₂_0 L₂₁_0 + 2) ≤ M_contr :=
      (le_max_left _ _).trans (le_max_right _ _)
    linarith [le_max_left M_contr (max c₁_0 c₂_0 + 2)]
  have hL₁_log : Real.log (2 * A_contr) / δ + 1 ≤ L₁ :=
    ((le_max_right _ _).trans (le_max_right _ _)).trans ((le_max_left _ _).trans hL₁)
  have hL₁_c1 : c₁_0 ≤ L₁ - 2 := by
    have := (add_le_add_right (le_max_left c₁_0 c₂_0) 2).trans (le_max_right M_contr _)
    linarith
  have hL₁_c2 : c₂_0 ≤ L₁ - 2 := by
    have := (add_le_add_right (le_max_right c₁_0 c₂_0) 2).trans (le_max_right M_contr _)
    linarith
  obtain ⟨ops⟩ := exists_d12SplitGlueOps hOps gL hL₁_2R
  obtain ⟨inv⟩ := exists_d12ApproxInvData hOps gL hL₁_2R ops Q₁ hQ₁ Q₂ hQ₂
  -- Contraction bound `‖S_pos (E_err η)‖ + ‖S_neg (E_err η)‖ ≤ (1/2) * (‖S_pos η‖ + ‖S_neg η‖)`
  have hcontr : ∀ η : gL.d₁₂.glued.Y,
      ‖ops.S_pos (inv.E_err η)‖ + ‖ops.S_neg (inv.E_err η)‖ ≤
        (1 / 2 : ℝ) * (‖ops.S_pos η‖ + ‖ops.S_neg η‖) := by
    intro η
    obtain ⟨K₁₂, hK₁₂_rel, hK₁₂_norm⟩ := hK₁₂ (2 * L₁) (L₁ / 2 - 1)
      (by linarith [le_max_left L₁₂_0 L₂₁_0]) (by linarith [le_max_left L₁₂_0 L₂₁_0])
    obtain ⟨K₂₁, hK₂₁_rel, hK₂₁_norm⟩ := hK₂₁ (2 * L₁) (L₁ / 2 - 1)
      (by linarith [le_max_right L₁₂_0 L₂₁_0]) (by linarith [le_max_right L₁₂_0 L₂₁_0])
    have hSpos_eq : ops.S_pos (inv.E_err η) = K₂₁ (Q₂ (ops.S_neg η)).2 := by
      obtain ⟨ξ₂, hξ₂⟩ := D.m₂.src.isRealization.exists_rep (Q₂ (ops.S_neg η)).2
      obtain ⟨θp, hθp⟩ := D.m₁.tgt.isRealization.exists_rep (ops.S_pos (inv.E_err η))
      have hae := inv.hS_pos_E η ξ₂ θp hξ₂ hθp
      have hK := hK₂₁_rel _ ξ₂ hξ₂
      exact D.m₁.tgt.rel_injective hθp
        (D.m₁.tgt.ae_rep _ _ _ hK (hae.mono fun _ h => h.symm)
          (D.m₁.tgt.isRealization.rep_mem _ _ hθp))
    have hSneg_eq : ops.S_neg (inv.E_err η) = K₁₂ (Q₁ (ops.S_pos η)).2 := by
      obtain ⟨ξ₁, hξ₁⟩ := D.m₁.src.isRealization.exists_rep (Q₁ (ops.S_pos η)).2
      obtain ⟨θn, hθn⟩ := D.m₂.tgt.isRealization.exists_rep (ops.S_neg (inv.E_err η))
      have hae := inv.hS_neg_E η ξ₁ θn hξ₁ hθn
      have hK := hK₁₂_rel _ ξ₁ hξ₁
      exact D.m₂.tgt.rel_injective hθn
        (D.m₂.tgt.ae_rep _ _ _ hK (hae.mono fun _ h => h.symm)
          (D.m₂.tgt.isRealization.rep_mem _ _ hθn))
    have hexp_eq : δ * (2 * (L₁ / 2 - 1 + 1) - 2 * L₁) = -δ * L₁ := by ring
    have hexp_le : Real.exp (-δ * L₁) ≤ 1 / (2 * A_contr) := by
      have h1 : Real.log (2 * A_contr) ≤ δ * L₁ := by
        have := (div_le_iff₀ hδ).mp (by linarith : Real.log (2 * A_contr) / δ ≤ L₁)
        linarith
      have h2 : Real.exp (-δ * L₁) ≤ Real.exp (-Real.log (2 * A_contr)) :=
        Real.exp_le_exp.mpr (by linarith)
      rw [Real.exp_neg, Real.exp_log (by positivity)] at h2
      rw [one_div]
      exact h2
    have h1 : ‖ops.S_pos (inv.E_err η)‖ ≤ C₂₁ * Real.exp (-δ * L₁) * ‖Q₂‖ * ‖ops.S_neg η‖ := by
      rw [hSpos_eq]
      calc ‖K₂₁ (Q₂ (ops.S_neg η)).2‖ ≤ ‖K₂₁‖ * ‖(Q₂ (ops.S_neg η)).2‖ := K₂₁.le_opNorm _
        _ ≤ (C₂₁ * Real.exp (-δ * L₁)) * (‖Q₂‖ * ‖ops.S_neg η‖) :=
            mul_le_mul (by rwa [← hexp_eq]) ((norm_snd_le _).trans (Q₂.le_opNorm _))
              (norm_nonneg _) (mul_nonneg hC₂₁_nn (Real.exp_pos _).le)
        _ = _ := by ring
    have h2 : ‖ops.S_neg (inv.E_err η)‖ ≤ C₁₂ * Real.exp (-δ * L₁) * ‖Q₁‖ * ‖ops.S_pos η‖ := by
      rw [hSneg_eq]
      calc ‖K₁₂ (Q₁ (ops.S_pos η)).2‖ ≤ ‖K₁₂‖ * ‖(Q₁ (ops.S_pos η)).2‖ := K₁₂.le_opNorm _
        _ ≤ (C₁₂ * Real.exp (-δ * L₁)) * (‖Q₁‖ * ‖ops.S_pos η‖) :=
            mul_le_mul (by rwa [← hexp_eq]) ((norm_snd_le _).trans (Q₁.le_opNorm _))
              (norm_nonneg _) (mul_nonneg hC₁₂_nn (Real.exp_pos _).le)
        _ = _ := by ring
    have hcoeff : A_contr * Real.exp (-δ * L₁) ≤ 1 / 2 := by
      calc A_contr * Real.exp (-δ * L₁) ≤ A_contr * (1 / (2 * A_contr)) :=
            mul_le_mul_of_nonneg_left hexp_le hA_pos.le
        _ = 1 / 2 := by field_simp [hA_pos.ne']; ring
    have hC1 : C₁₂ * Real.exp (-δ * L₁) * ‖Q₁‖ ≤ 1 / 2 := by
      have : C₁₂ * ‖Q₁‖ ≤ A_contr := by
        dsimp only [A_contr]; linarith [mul_nonneg hC₂₁_nn (norm_nonneg Q₂)]
      calc C₁₂ * Real.exp (-δ * L₁) * ‖Q₁‖ = (C₁₂ * ‖Q₁‖) * Real.exp (-δ * L₁) := by ring
        _ ≤ A_contr * Real.exp (-δ * L₁) := mul_le_mul_of_nonneg_right this (Real.exp_pos _).le
        _ ≤ 1 / 2 := hcoeff
    have hC2 : C₂₁ * Real.exp (-δ * L₁) * ‖Q₂‖ ≤ 1 / 2 := by
      have : C₂₁ * ‖Q₂‖ ≤ A_contr := by
        dsimp only [A_contr]; linarith [mul_nonneg hC₁₂_nn (norm_nonneg Q₁)]
      calc C₂₁ * Real.exp (-δ * L₁) * ‖Q₂‖ = (C₂₁ * ‖Q₂‖) * Real.exp (-δ * L₁) := by ring
        _ ≤ A_contr * Real.exp (-δ * L₁) := mul_le_mul_of_nonneg_right this (Real.exp_pos _).le
        _ ≤ 1 / 2 := hcoeff
    nlinarith [norm_nonneg (ops.S_pos η), norm_nonneg (ops.S_neg η)]
  -- Defect bound on `y₀ = stabilizedValue (preglueKernel (e1 x.1, e2 x.2.1))`
  let p₁₂ := gL.d₁₂.preglueKernel gL.S₁₂.e gL.S₁₂.L₁ gL.S₁₂.L₂ (e1 x.1, e2 x.2.1)
  let y₀ : gL.d₁₂.glued.Y := stabilizedValue gL.d₁₂.glued.op gL.S₁₂.L₃ p₁₂
  have hy₀_pos : ‖ops.S_pos y₀‖ ≤ ε' * tripleL2Norm D x := by
    obtain ⟨ξ₁, hξ₁⟩ := D.m₁.src.isRealization.exists_rep x.1.1.2
    obtain ⟨θp, hθp⟩ := D.m₁.tgt.isRealization.exists_rep (ops.S_pos y₀)
    have h1 := hc₁ (L₁ - 2) hL₁_c1 x.1 (ops.S_pos y₀) ξ₁ θp hξ₁ hθp
      (inv.hS_pos_def x ξ₁ θp hξ₁ hθp)
    have h2 : Real.sqrt (stabilizedL2NormSq D.m₁ D.C₁.n x.1.1) ≤ tripleL2Norm D x := by
      unfold tripleL2Norm
      refine Real.sqrt_le_sqrt ?_
      linarith [stabilizedL2NormSq_nonneg D.m₂ D.C₂.n x.2.1.1,
        stabilizedL2NormSq_nonneg D.m₃ D.C₃.n x.2.2.1]
    exact h1.trans (mul_le_mul_of_nonneg_left h2 hε'.le)
  have hy₀_neg : ‖ops.S_neg y₀‖ ≤ ε' * tripleL2Norm D x := by
    obtain ⟨ξ₂, hξ₂⟩ := D.m₂.src.isRealization.exists_rep x.2.1.1.2
    obtain ⟨θn, hθn⟩ := D.m₂.tgt.isRealization.exists_rep (ops.S_neg y₀)
    have h1 := hc₂ (L₁ - 2) hL₁_c2 x.2.1 (ops.S_neg y₀) ξ₂ θn hξ₂ hθn
      (inv.hS_neg_def x ξ₂ θn hξ₂ hθn)
    have h2 : Real.sqrt (stabilizedL2NormSq D.m₂ D.C₂.n x.2.1.1) ≤ tripleL2Norm D x := by
      unfold tripleL2Norm
      refine Real.sqrt_le_sqrt ?_
      linarith [stabilizedL2NormSq_nonneg D.m₁ D.C₁.n x.1.1,
        stabilizedL2NormSq_nonneg D.m₃ D.C₃.n x.2.2.1]
    exact h1.trans (mul_le_mul_of_nonneg_left h2 hε'.le)
  -- Neumann solution `ζ` with `(I + E_err) ζ = y₀`
  letI : CompleteSpace gL.d₁₂.glued.Y := gL.d₁₂.glued.completeY
  obtain ⟨ζ, hζ_eq, hζ_norm⟩ := hOps.exists_neumann_solution_2
    ops.S_pos ops.S_neg ops.rho_pos ops.rho_neg inv.E_err ops.rho_split_id hcontr y₀
  let v := inv.Q_approx ζ
  have hv_val : stabilizedValue gL.d₁₂.glued.op gL.S₁₂.L₃ v = y₀ := by
    rw [inv.hE_def ζ, hζ_eq]
  -- `p₁₂ - v` lies in `stabilizedKernel gL.d₁₂.glued.op gL.S₁₂.L₃`, so by orthogonality `‖r12‖ ≤ ‖v‖`
  have hker_mem : stabilizedValue gL.d₁₂.glued.op gL.S₁₂.L₃ (p₁₂ - v) = 0 := by
    rw [map_sub, hv_val, sub_self]
  have hdiff_ker : stabilizedValue gL.d₁₂.glued.op gL.S₁₂.L₃
      ((gL.κ₁₂ (e1 x.1, e2 x.2.1) : Aux (gL.S₁₂.n₁ + gL.S₁₂.n₂) × gL.d₁₂.glued.W) - (p₁₂ - v)) = 0 := by
    rw [map_sub, (gL.κ₁₂ (e1 x.1, e2 x.2.1)).2, hker_mem, sub_self]
  have horth_raw := gL.S₁₂.proj_ortho (e1 x.1, e2 x.2.1) ⟨_, hdiff_ker⟩
  have hκ_eq : (gL.κ₁₂ (e1 x.1, e2 x.2.1) : Aux (gL.S₁₂.n₁ + gL.S₁₂.n₂) × gL.d₁₂.glued.W) =
      gL.S₁₂.proj p₁₂ := gL.hglued₁₂ (e1 x.1, e2 x.2.1)
  have hstd_eq : ∀ a b : Aux (gL.S₁₂.n₁ + gL.S₁₂.n₂),
      gL.S₁₂.innerF a b = ∑ i : Fin (gL.S₁₂.n₁ + gL.S₁₂.n₂), a i * b i := by
    intro a b
    have h1 := heq_stdAuxInner_eq
      (show gL.S₁₂.n₁ + gL.S₁₂.n₂ = D.C₁.n + D.C₂.n by rw [gL.hmatch₁₂.1, gL.hmatch₁₂.2.1])
      gL.S₁₂.innerF gL.hmatch₁₂.2.2.2.2 a b
    exact h1
  let d_ker := (gL.κ₁₂ (e1 x.1, e2 x.2.1) : Aux (gL.S₁₂.n₁ + gL.S₁₂.n₂) × gL.d₁₂.glued.W) - (p₁₂ - v)
  have horth : (∑ i : Fin (gL.S₁₂.n₁ + gL.S₁₂.n₂), r12.1 i * d_ker.1 i) +
      gL.d₁₂.inner ⟨r12.2, gL.hl2₁₂.symm ▸ Submodule.mem_top⟩
        ⟨d_ker.2, gL.hl2₁₂.symm ▸ Submodule.mem_top⟩ = 0 := by
    have h1 : p₁₂.1 - (gL.S₁₂.proj p₁₂).1 = r12.1 := by
      change p₁₂.1 - (gL.S₁₂.proj p₁₂).1 = p₁₂.1 - (gL.κ₁₂ (e1 x.1, e2 x.2.1)).1.1
      rw [hκ_eq]
    have h2 : (⟨p₁₂.2 - (gL.S₁₂.proj p₁₂).2,
        gL.d₁₂.L2Sub.sub_mem (gL.d₁₂.range_preglue_le (LinearMap.mem_range.mpr ⟨_, rfl⟩))
          (gL.S₁₂.kernel_le _ (gL.S₁₂.proj_mem (e1 x.1, e2 x.2.1)))⟩ : gL.d₁₂.L2Sub) =
        ⟨r12.2, gL.hl2₁₂.symm ▸ Submodule.mem_top⟩ :=
      Subtype.ext (by change p₁₂.2 - (gL.S₁₂.proj p₁₂).2 = p₁₂.2 - (gL.κ₁₂ _).1.2; rw [hκ_eq])
    rw [← hstd_eq, ← h1, ← h2]
    exact horth_raw
  have hv_sum : r12 + d_ker = v := by
    change (p₁₂ - (gL.κ₁₂ (e1 x.1, e2 x.2.1) : Aux _ × _)) +
      ((gL.κ₁₂ (e1 x.1, e2 x.2.1) : Aux _ × _) - (p₁₂ - v)) = v
    abel
  have hr12_le_v : (∑ i : Fin (gL.S₁₂.n₁ + gL.S₁₂.n₂), (r12.1 i) ^ 2) +
      gL.d₁₂.inner ⟨r12.2, gL.hl2₁₂.symm ▸ Submodule.mem_top⟩
        ⟨r12.2, gL.hl2₁₂.symm ▸ Submodule.mem_top⟩ ≤
      (∑ i : Fin (gL.S₁₂.n₁ + gL.S₁₂.n₂), (v.1 i) ^ 2) +
        gL.d₁₂.inner ⟨v.2, gL.hl2₁₂.symm ▸ Submodule.mem_top⟩
          ⟨v.2, gL.hl2₁₂.symm ▸ Submodule.mem_top⟩ := by
    have hv_aux : (∑ i : Fin (gL.S₁₂.n₁ + gL.S₁₂.n₂), (v.1 i) ^ 2) =
        (∑ i, (r12.1 i) ^ 2) + 2 * (∑ i, r12.1 i * d_ker.1 i) + (∑ i, (d_ker.1 i) ^ 2) := by
      have hpt : ∀ i, (v.1 i) ^ 2 = (r12.1 i) ^ 2 + 2 * (r12.1 i * d_ker.1 i) + (d_ker.1 i) ^ 2 := by
        intro i; have : v.1 i = r12.1 i + d_ker.1 i := congrArg (fun z => z.1 i) hv_sum.symm
        rw [this]; ring
      simp_rw [hpt, Finset.sum_add_distrib, ← Finset.mul_sum]
    have hv_sec : gL.d₁₂.inner ⟨v.2, gL.hl2₁₂.symm ▸ Submodule.mem_top⟩
        ⟨v.2, gL.hl2₁₂.symm ▸ Submodule.mem_top⟩ =
        gL.d₁₂.inner ⟨r12.2, gL.hl2₁₂.symm ▸ Submodule.mem_top⟩
          ⟨r12.2, gL.hl2₁₂.symm ▸ Submodule.mem_top⟩ +
        2 * gL.d₁₂.inner ⟨r12.2, gL.hl2₁₂.symm ▸ Submodule.mem_top⟩
          ⟨d_ker.2, gL.hl2₁₂.symm ▸ Submodule.mem_top⟩ +
        gL.d₁₂.inner ⟨d_ker.2, gL.hl2₁₂.symm ▸ Submodule.mem_top⟩
          ⟨d_ker.2, gL.hl2₁₂.symm ▸ Submodule.mem_top⟩ := by
      have hv2 : (⟨v.2, gL.hl2₁₂.symm ▸ Submodule.mem_top⟩ : gL.d₁₂.L2Sub) =
          ⟨r12.2, gL.hl2₁₂.symm ▸ Submodule.mem_top⟩ +
            ⟨d_ker.2, gL.hl2₁₂.symm ▸ Submodule.mem_top⟩ :=
        Subtype.ext (congrArg Prod.snd hv_sum.symm)
      rw [hv2]
      simp only [map_add, LinearMap.add_apply]
      rw [gL.d₁₂.inner_symm ⟨d_ker.2, _⟩ ⟨r12.2, _⟩]
      ring
    have hd_nn : 0 ≤ (∑ i : Fin (gL.S₁₂.n₁ + gL.S₁₂.n₂), (d_ker.1 i) ^ 2) +
        gL.d₁₂.inner ⟨d_ker.2, gL.hl2₁₂.symm ▸ Submodule.mem_top⟩
          ⟨d_ker.2, gL.hl2₁₂.symm ▸ Submodule.mem_top⟩ :=
      add_nonneg (Finset.sum_nonneg fun _ _ => sq_nonneg _) (gL.d₁₂.inner_nonneg _)
    linarith
  -- Bound `v = Q_approx ζ` in `ℓ² ⊕ L²` norm by `C_tot * (‖S_pos ζ‖ + ‖S_neg ζ‖)`
  set S_sum : ℝ := ‖ops.S_pos ζ‖ + ‖ops.S_neg ζ‖
  have hS_nn : 0 ≤ S_sum := add_nonneg (norm_nonneg _) (norm_nonneg _)
  have hv_aux_le : (∑ i : Fin (gL.S₁₂.n₁ + gL.S₁₂.n₂), (v.1 i) ^ 2) ≤ C_aux * S_sum ^ 2 := by
    set q₁ := Q₁ (ops.S_pos ζ)
    set q₂ := Q₂ (ops.S_neg ζ)
    have hsum_eq : (∑ i : Fin (gL.S₁₂.n₁ + gL.S₁₂.n₂), (v.1 i) ^ 2) =
        (∑ i : Fin D.C₁.n, (q₁.1 i) ^ 2) + (∑ j : Fin D.C₂.n, (q₂.1 j) ^ 2) := by
      have hsub : (∑ i : Fin (gL.S₁₂.n₁ + gL.S₁₂.n₂), (v.1 i) ^ 2) =
          ∑ i : Fin (gL.S₁₂.n₁ + gL.S₁₂.n₂),
            (Fin.addCases (auxCast gL.hmatch₁₂.1.symm q₁.1) (auxCast gL.hmatch₁₂.2.1.symm q₂.1) i) ^ 2 := by
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [inv.hQ_aux ζ]
        congr 1
        exact gL.S₁₂.e_apply (auxCast gL.hmatch₁₂.1.symm q₁.1) (auxCast gL.hmatch₁₂.2.1.symm q₂.1) i
      rw [hsub, finAddCases_sum_sq, auxCast_sum_sq gL.hmatch₁₂.1.symm, auxCast_sum_sq gL.hmatch₁₂.2.1.symm]
    rw [hsum_eq]
    have hb1 : ∑ i : Fin D.C₁.n, (q₁.1 i) ^ 2 ≤ (D.C₁.n : ℝ) * ‖Q₁‖ ^ 2 * ‖ops.S_pos ζ‖ ^ 2 := by
      calc ∑ i : Fin D.C₁.n, (q₁.1 i) ^ 2
          ≤ ∑ _i : Fin D.C₁.n, (‖Q₁‖ * ‖ops.S_pos ζ‖) ^ 2 := by
            refine Finset.sum_le_sum fun i _ => ?_
            have h1 : |q₁.1 i| ≤ ‖Q₁‖ * ‖ops.S_pos ζ‖ :=
              (Real.norm_eq_abs _ ▸ norm_le_pi_norm q₁.1 i).trans
                ((norm_fst_le q₁).trans (Q₁.le_opNorm _))
            rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) h1 2
        _ = (D.C₁.n : ℝ) * ‖Q₁‖ ^ 2 * ‖ops.S_pos ζ‖ ^ 2 := by
            rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_pow]; ring
    have hb2 : ∑ j : Fin D.C₂.n, (q₂.1 j) ^ 2 ≤ (D.C₂.n : ℝ) * ‖Q₂‖ ^ 2 * ‖ops.S_neg ζ‖ ^ 2 := by
      calc ∑ j : Fin D.C₂.n, (q₂.1 j) ^ 2
          ≤ ∑ _j : Fin D.C₂.n, (‖Q₂‖ * ‖ops.S_neg ζ‖) ^ 2 := by
            refine Finset.sum_le_sum fun j _ => ?_
            have h1 : |q₂.1 j| ≤ ‖Q₂‖ * ‖ops.S_neg ζ‖ :=
              (Real.norm_eq_abs _ ▸ norm_le_pi_norm q₂.1 j).trans
                ((norm_fst_le q₂).trans (Q₂.le_opNorm _))
            rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) h1 2
        _ = (D.C₂.n : ℝ) * ‖Q₂‖ ^ 2 * ‖ops.S_neg ζ‖ ^ 2 := by
            rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_pow]; ring
    have hsp : ‖ops.S_pos ζ‖ ^ 2 ≤ S_sum ^ 2 :=
      pow_le_pow_left₀ (norm_nonneg _) (by dsimp only [S_sum]; linarith [norm_nonneg (ops.S_neg ζ)]) 2
    have hsn : ‖ops.S_neg ζ‖ ^ 2 ≤ S_sum ^ 2 :=
      pow_le_pow_left₀ (norm_nonneg _) (by dsimp only [S_sum]; linarith [norm_nonneg (ops.S_pos ζ)]) 2
    dsimp only [C_aux]
    nlinarith [mul_le_mul_of_nonneg_left hsp (show 0 ≤ (D.C₁.n : ℝ) * ‖Q₁‖ ^ 2 by positivity),
      mul_le_mul_of_nonneg_left hsn (show 0 ≤ (D.C₂.n : ℝ) * ‖Q₂‖ ^ 2 by positivity)]
  have hv_sec_le : gL.d₁₂.inner ⟨v.2, gL.hl2₁₂.symm ▸ Submodule.mem_top⟩
      ⟨v.2, gL.hl2₁₂.symm ▸ Submodule.mem_top⟩ ≤ C_sec * S_sum ^ 2 := by
    rw [← floerL2NormSq_eq_diagram_inner gL.d₁₂ gL.hl2₁₂ v.2, inv.hQ_sec ζ]
    have hag := d12_agrees_with_shifted_pieces gL (by linarith [Nat.cast_nonneg (α := ℝ) D.R₀])
    have hadd := hOps.floerL2NormSq_add_le gL.d₁₂.glued
      (ops.cutW_pos (Q₁ (ops.S_pos ζ)).2) (ops.cutW_neg (Q₂ (ops.S_neg ζ)).2)
    have hcut1 : floerL2NormSq gL.d₁₂.glued (ops.cutW_pos (Q₁ (ops.S_pos ζ)).2) ≤
        floerL2NormSq D.m₁ (Q₁ (ops.S_pos ζ)).2 :=
      hOps.floerL2NormSq_cutShift_le D.m₁ gL.d₁₂.glued
        (fun s => floerCut (s + L₁ / 2 + 2)) (-L₁)
        (fun s => by rw [abs_of_nonneg (floerCut_nonneg _)]; exact floerCut_le_one _)
        (fun s hs => by
          have hs' : -(L₁ - (D.R₀ : ℝ) - 1) ≤ s := by
            by_contra hlt; push_neg at hlt
            exact hs (floerCut_zero_of_le_one (by linarith))
          simpa [sub_eq_add_neg] using (hag.1 s hs').2)
        (fun t s hs => by
          have hs' : -(L₁ - (D.R₀ : ℝ) - 1) ≤ s := by
            by_contra hlt; push_neg at hlt
            exact hs (floerCut_zero_of_le_one (by linarith))
          simpa [sub_eq_add_neg] using hag.2.1 t s hs')
        (fun ξ hξ => ops.cutW_pos_rep _ ξ hξ)
    have hcut2 : floerL2NormSq gL.d₁₂.glued (ops.cutW_neg (Q₂ (ops.S_neg ζ)).2) ≤
        floerL2NormSq D.m₂ (Q₂ (ops.S_neg ζ)).2 :=
      hOps.floerL2NormSq_cutShift_le D.m₂ gL.d₁₂.glued
        (fun s => floerCut (-s + L₁ / 2 + 2)) L₁
        (fun s => by rw [abs_of_nonneg (floerCut_nonneg _)]; exact floerCut_le_one _)
        (fun s hs => by
          have hs' : s ≤ L₁ - (D.R₀ : ℝ) - 1 := by
            by_contra hlt; push_neg at hlt
            exact hs (floerCut_zero_of_le_one (by linarith))
          exact (hag.2.2.1 s hs').2)
        (fun t s hs => by
          have hs' : s ≤ L₁ - (D.R₀ : ℝ) - 1 := by
            by_contra hlt; push_neg at hlt
            exact hs (floerCut_zero_of_le_one (by linarith))
          exact hag.2.2.2 t s hs')
        (fun ξ hξ => ops.cutW_neg_rep _ ξ hξ)
    have hq1 : floerL2NormSq D.m₁ (Q₁ (ops.S_pos ζ)).2 ≤ CL₁ * ‖Q₁‖ ^ 2 * ‖ops.S_pos ζ‖ ^ 2 := by
      calc floerL2NormSq D.m₁ (Q₁ (ops.S_pos ζ)).2
          ≤ CL₁ * ‖(Q₁ (ops.S_pos ζ)).2‖ ^ 2 := hCL₁ _
        _ ≤ CL₁ * (‖Q₁‖ * ‖ops.S_pos ζ‖) ^ 2 :=
            mul_le_mul_of_nonneg_left
              (pow_le_pow_left₀ (norm_nonneg _) ((norm_snd_le _).trans (Q₁.le_opNorm _)) 2) hCL₁_nn
        _ = CL₁ * ‖Q₁‖ ^ 2 * ‖ops.S_pos ζ‖ ^ 2 := by ring
    have hq2 : floerL2NormSq D.m₂ (Q₂ (ops.S_neg ζ)).2 ≤ CL₂ * ‖Q₂‖ ^ 2 * ‖ops.S_neg ζ‖ ^ 2 := by
      calc floerL2NormSq D.m₂ (Q₂ (ops.S_neg ζ)).2
          ≤ CL₂ * ‖(Q₂ (ops.S_neg ζ)).2‖ ^ 2 := hCL₂ _
        _ ≤ CL₂ * (‖Q₂‖ * ‖ops.S_neg ζ‖) ^ 2 :=
            mul_le_mul_of_nonneg_left
              (pow_le_pow_left₀ (norm_nonneg _) ((norm_snd_le _).trans (Q₂.le_opNorm _)) 2) hCL₂_nn
        _ = CL₂ * ‖Q₂‖ ^ 2 * ‖ops.S_neg ζ‖ ^ 2 := by ring
    have hsp : ‖ops.S_pos ζ‖ ^ 2 ≤ S_sum ^ 2 :=
      pow_le_pow_left₀ (norm_nonneg _) (by dsimp only [S_sum]; linarith [norm_nonneg (ops.S_neg ζ)]) 2
    have hsn : ‖ops.S_neg ζ‖ ^ 2 ≤ S_sum ^ 2 :=
      pow_le_pow_left₀ (norm_nonneg _) (by dsimp only [S_sum]; linarith [norm_nonneg (ops.S_pos ζ)]) 2
    dsimp only [C_sec]
    nlinarith [mul_le_mul_of_nonneg_left hsp (show 0 ≤ 2 * CL₁ * ‖Q₁‖ ^ 2 by positivity),
      mul_le_mul_of_nonneg_left hsn (show 0 ≤ 2 * CL₂ * ‖Q₂‖ ^ 2 by positivity)]
  have hS_le : S_sum ≤ 4 * ε' * tripleL2Norm D x := by
    have h1 : S_sum ≤ 2 * (‖ops.S_pos y₀‖ + ‖ops.S_neg y₀‖) := hζ_norm
    linarith
  have hsq_le : (∑ i : Fin (gL.S₁₂.n₁ + gL.S₁₂.n₂), (r12.1 i) ^ 2) +
      gL.d₁₂.inner ⟨r12.2, gL.hl2₁₂.symm ▸ Submodule.mem_top⟩
        ⟨r12.2, gL.hl2₁₂.symm ▸ Submodule.mem_top⟩ ≤
      (C_tot * S_sum) ^ 2 := by
    have hC_sq : C_aux + C_sec ≤ C_tot ^ 2 := by
      have hnn : 0 ≤ C_aux + C_sec := by positivity
      have h1 : Real.sqrt (C_aux + C_sec) ≤ C_tot := by dsimp only [C_tot]; linarith
      calc C_aux + C_sec = (Real.sqrt (C_aux + C_sec)) ^ 2 := (Real.sq_sqrt hnn).symm
        _ ≤ C_tot ^ 2 := pow_le_pow_left₀ (Real.sqrt_nonneg _) h1 2
    calc (∑ i : Fin (gL.S₁₂.n₁ + gL.S₁₂.n₂), (r12.1 i) ^ 2) +
          gL.d₁₂.inner ⟨r12.2, gL.hl2₁₂.symm ▸ Submodule.mem_top⟩
            ⟨r12.2, gL.hl2₁₂.symm ▸ Submodule.mem_top⟩
        ≤ (C_aux + C_sec) * S_sum ^ 2 := by linarith
      _ ≤ C_tot ^ 2 * S_sum ^ 2 := mul_le_mul_of_nonneg_right hC_sq (sq_nonneg _)
      _ = (C_tot * S_sum) ^ 2 := by ring
  calc Real.sqrt ((∑ i : Fin (gL.S₁₂.n₁ + gL.S₁₂.n₂), (r12.1 i) ^ 2) +
        gL.d₁₂.inner ⟨r12.2, gL.hl2₁₂.symm ▸ Submodule.mem_top⟩
          ⟨r12.2, gL.hl2₁₂.symm ▸ Submodule.mem_top⟩)
      ≤ Real.sqrt ((C_tot * S_sum) ^ 2) := Real.sqrt_le_sqrt hsq_le
    _ = C_tot * S_sum := Real.sqrt_sq (mul_nonneg hC_tot_pos.le hS_nn)
    _ ≤ C_tot * (4 * ε' * tripleL2Norm D x) := mul_le_mul_of_nonneg_left hS_le hC_tot_pos.le
    _ = ε * tripleL2Norm D x := by dsimp only [ε']; field_simp [hC_tot_pos.ne']; ring

end Stage1Residual

theorem proved : EndpointLeftIterStage1Step :=
  fun hBase hTube hOps => exists_d12_proj_error_bound hBase hTube hOps

end ImplicitAtlas.Impl.Full.XP.Completion.FredholmAnalysis.HoferGluing.Associativity.EndpointCompare.LeftIterated.Stage1

end
