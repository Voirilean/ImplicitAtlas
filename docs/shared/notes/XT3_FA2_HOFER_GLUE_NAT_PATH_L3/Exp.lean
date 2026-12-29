import ImplicitAtlas.Impl.Full.XP.Completion.FredholmAnalysis.HoferGluing.Naturality.PathDeform.Family.L3.ExpOp
import ImplicitAtlas.Impl.Full.XP.Completion.FredholmAnalysis.HoferGluing.Naturality.PathDeform.Family.L3.Multiplier
noncomputable section
set_option maxHeartbeats 1000000
set_option synthInstance.maxHeartbeats 100000
namespace ImplicitAtlas.Impl.Full.XP.Completion.FredholmAnalysis.HoferGluing.Naturality.PathDeform.Family.L3

open Set Filter Topology MeasureTheory
open ImplicitAtlas.Full.EL ImplicitAtlas.Full.EL.FamilyDet ImplicitAtlas.Full.AN
open ImplicitAtlas.Impl.Full.XP.Completion.FredholmAnalysis
open ImplicitAtlas.Impl.Full.XP.Completion.FredholmAnalysis.FloerModels
open ImplicitAtlas.Impl.Full.XP.Completion.FredholmAnalysis.HoferLocal.PathIndependence.UnitaryLoop.UnitaryReplacement.SameStage
open ImplicitAtlas.Impl.Full.XP.TerminalAnalysis.RecoveredFredholm.FloerConnectionSection.Model
open ImplicitAtlas.Impl.Full.XP.Completion.FredholmAnalysis.HoferLocal.Coherence
open scoped Manifold

variable {T : FloerTarget} {p q p' q' : FloerEnd T} {k : ℕ} {δ δ' : ℝ}
  (m : FloerModelledDatum T p q k δ) (n : FloerModelledDatum T p' q' k δ')

open ImplicitAtlas.Impl.Full.XP.Completion.FredholmAnalysis.FloerLinearization.Index

theorem exp_rep (R : ℝ) (f : PlaneCoord → ℝ)
    (A : band m.tgt R →L[ℝ] band m.tgt R)
    (hA : ∀ (x : band m.tgt R) (η : PlaneCoord → (PlaneCoord →L[ℝ] T.E)), m.tgt.rel x η →
      m.tgt.rel (A x) (fun y => f y • η y))
    (x : band m.tgt R) (η : PlaneCoord → (PlaneCoord →L[ℝ] T.E)) (hη : m.tgt.rel x η) :
    m.tgt.rel ((opExp A) x) (fun y => Real.exp (f y) • η y) := by
  let E := band m.tgt R
  haveI : CompleteSpace E := (band_closed m.tgt R).completeSpace_coe
  haveI : T2Space m.stage.includeData.1.raw.target.E := t2Space_of_normed
  have hp : ∀ j : ℕ, m.tgt.rel ((A^j) x) (fun y => (f y)^j • η y) := by
    intro j
    induction j with
    | zero => simpa only [pow_zero, one_smul, ContinuousLinearMap.one_apply] using hη
    | succ j ih =>
      simp only [pow_succ', ContinuousLinearMap.mul_apply, mul_smul]
      exact hA _ _ ih
  let term : ℕ → (E →L[ℝ] E) := fun j => ((j.factorial : ℝ)⁻¹) • A ^ j
  let b : ℕ → PlaneCoord → ℝ := fun j y => ((j.factorial : ℝ)⁻¹) * f y ^ j
  have hsum : ∀ I : Finset ℕ,
      m.tgt.rel ((∑ j ∈ I, term j) x) (fun y => (∑ j ∈ I, b j y) • η y) := by
    intro I
    induction I using Finset.induction_on with
    | empty =>
      simpa using m.tgt.isRealization.rel_smul 0 _ _ hη
    | @insert j I hj ih =>
      simp only [Finset.sum_insert hj, ContinuousLinearMap.add_apply, add_smul]
      have hh := m.tgt.isRealization.rel_smul ((j.factorial : ℝ)⁻¹) _ _ (hp j)
      simpa only [b, term, Pi.add_def, mul_smul] using m.tgt.isRealization.rel_add _ _ _ _ hh ih
  let z := (opExp A) x
  obtain ⟨ζ,hζ⟩ := m.tgt.isRealization.exists_rep (z : m.Y)
  have hlim : HasSum term (opExp A) := opExp_hasSum A
  have hlim' : Tendsto (fun n : ℕ => ((∑ j ∈ Finset.range n, term j) x : m.Y)) atTop
      (𝓝 (z : m.Y)) := by
    have hcont : Continuous (fun L : E →L[ℝ] E => E.subtypeL (L x)) :=
      E.subtypeL.continuous.comp (continuous_id.clm_apply continuous_const)
    exact hcont.continuousAt.tendsto.comp hlim.tendsto_sum_nat
  obtain ⟨φ,hφ,hfast⟩ := extraction_forall_of_eventually (fun j : ℕ =>
    (tendsto_iff_norm_sub_tendsto_zero.1 hlim').eventually
      (Iic_mem_nhds (show (0 : ℝ) < (1/2 : ℝ)^j by positivity)))
  have hl := ae_tendsto_fast m.tgt (fun j => hsum (Finset.range (φ j))) hζ hfast
  have he : ∀ d : Fin 2, ∀ᵐ y : PlaneCoord,
      ζ y (planeDir d) = (Real.exp (f y) • η y) (planeDir d) := by
    intro d
    filter_upwards [hl d] with y hy
    have hb : HasSum (fun j => b j y) (Real.exp (f y)) := by
      rw [Real.exp_eq_exp_ℝ]
      simpa only [NormedSpace.expSeries_apply_eq', b, smul_eq_mul] using
        NormedSpace.expSeries_hasSum_exp (𝕂 := ℝ) (f y)
    exact tendsto_nhds_unique hy ((hb.tendsto_sum_nat.comp hφ.tendsto_atTop).smul_const
      (η y (planeDir d)))
  refine targetModel_rel_of_ae m.tgt hζ ?_
  filter_upwards [he 0,he 1] with y h0 h1
  refine ContinuousLinearMap.ext fun a => ?_
  have ea : a = a 0 • planeDir 0 + a 1 • planeDir 1 := by
    ext i; fin_cases i <;> simp [planeDir, EuclideanSpace.single_apply]
  rw [ea, map_add, map_add, _root_.map_smul, _root_.map_smul, _root_.map_smul, _root_.map_smul]
  exact congrArg₂ (· + ·) (congrArg (a 0 • ·) h0) (congrArg (a 1 • ·) h1)

theorem exp_action (R : ℝ) :
    ∃ P : ℝ → (band m.tgt R →L[ℝ] band m.tgt R), Continuous P ∧ ∀ (a : ℝ) (x : band m.tgt R)
      (η : PlaneCoord → (PlaneCoord →L[ℝ] T.E)), m.tgt.rel x η →
      m.tgt.rel (P a x) (fun y => expWeight a y • η y) := by
  haveI : CompleteSpace (band m.tgt R) := (band_closed m.tgt R).completeSpace_coe
  let f : PlaneCoord → ℝ := fun y => absSmooth (y 1)
  obtain ⟨A,hA⟩ := band_multiplier m R f (contDiff_absSmooth.comp
    (EuclideanSpace.proj (1 : Fin 2) : PlaneCoord →L[ℝ] ℝ).contDiff)
    (by intro y; simp [f, planeDir])
  refine ⟨fun a => opExp (a • A), continuous_opExp A, fun a => exp_rep m R (fun y => a * f y) (a • A) ?_⟩
  intro x η hη
  simpa only [mul_smul, Pi.smul_def] using
    m.tgt.isRealization.rel_smul a _ _ (hA x η hη)

end ImplicitAtlas.Impl.Full.XP.Completion.FredholmAnalysis.HoferGluing.Naturality.PathDeform.Family.L3
end
