import ImplicitAtlas.Impl.Full.XP.Completion.FredholmAnalysis.HoferLocal.Coherence.PathConjugation
import ImplicitAtlas.Impl.Full.XP.Completion.FredholmAnalysis.FloerModels.Basic
import ImplicitAtlas.Impl.Full.XP.TerminalAnalysis.RecoveredFredholm.FloerEndMap.Basic

/-!
# Reversal and concatenation of `FloerDataFamily`

This module provides the geometric operations on `FloerDataFamily` needed for the
coherence and invertibility of Floer–Hofer local orientation transport:

1. Almost-everywhere uniqueness and invariance of representatives in `FloerSourceModel`
   and `FloerTargetModel`.
2. Reversal and concatenation of jointly continuous fibre transport fields
   (`floerFibreContinuous_rev`, `floerFibreContinuous_concat`).
3. Weight-lowering continuity (`continuous_data_of_le_weight`) for `FloerBasic` families.
4. `FloerDataFamily.rev` and `FloerDataFamily.concat`.
-/

noncomputable section

namespace ImplicitAtlas.Impl.Full.XP.Completion.FredholmAnalysis.HoferLocal.Coherence

open ImplicitAtlas.Full.EL ImplicitAtlas.Full.AN
open ImplicitAtlas.Impl.Full.XP.Completion.FredholmAnalysis.FloerModels
open ImplicitAtlas.Impl.Full.XP.TerminalAnalysis.RecoveredFredholm.FloerConnectionSection.Model
open ImplicitAtlas.Impl.Full.XP.TerminalAnalysis.RecoveredFredholm.FloerEndMap
open ImplicitAtlas.Full.EL.Impl.SobolevChartBanach
open MeasureTheory Filter Set
open scoped Manifold Topology ENNReal

/-! ### 1. Almost-everywhere equivalence of model representatives -/

section ModelReps

variable {x : FloerOperatorDatum} {W Y : Type}
  [NormedAddCommGroup W] [NormedSpace ℝ W]
  [NormedAddCommGroup Y] [NormedSpace ℝ Y]

theorem sourceModel_rel_ae_eq (m : FloerSourceModel x W) {w : W}
    {ξ₁ ξ₂ : FloerAlong x.raw} (h₁ : m.rel w ξ₁) (h₂ : m.rel w ξ₂) :
    AEEqOnPlane ξ₁ ξ₂ := by
  have hsub := m.isRealization.rel_add w ((-1 : ℝ) • w) ξ₁ ((-1 : ℝ) • ξ₂)
    h₁ (m.isRealization.rel_smul (-1) w ξ₂ h₂)
  have hmem : ξ₁ + (-1 : ℝ) • ξ₂ ∈ alongSet x m.choice x.raw.k :=
    m.isRealization.rep_mem _ _ hsub
  have hnrm : m.choice.alongNorm x.raw.k x.raw.δ (ξ₁ + (-1 : ℝ) • ξ₂) = 0 := by
    have h0 : w + (-1 : ℝ) • w = 0 := by rw [neg_one_smul, add_neg_cancel]
    have h1 := m.isRealization.norm_rep _ _ hsub
    rw [h0, norm_zero] at h1
    exact h1.symm
  have hlim := (Seminorm.alongSeminorm x m.choice x.raw.k).2.2.2
    (fun _ => ξ₁ + (-1 : ℝ) • ξ₂) (fun _ => hmem) (fun n => by rw [hnrm]; positivity)
  filter_upwards [hlim] with y hy
  have hy0 : (ξ₁ + (-1 : ℝ) • ξ₂) y = 0 := tendsto_nhds_unique tendsto_const_nhds hy
  simp only [Pi.add_apply, Pi.smul_apply, neg_one_smul] at hy0
  exact eq_of_sub_eq_zero (by simpa [sub_eq_add_neg] using hy0)

theorem sourceModel_rel_of_ae (m : FloerSourceModel x W) {w : W}
    {ξ₁ ξ₂ : FloerAlong x.raw} (h₁ : m.rel w ξ₁) (heq : AEEqOnPlane ξ₁ ξ₂) :
    m.rel w ξ₂ := by
  have hmem₁ : ξ₁ ∈ alongSet x m.choice x.raw.k := m.isRealization.rep_mem _ _ h₁
  have heq' : ∀ᵐ y : PlaneCoord, ξ₂ y = ξ₁ y := heq.mono fun _ h => h.symm
  have hmem₂ : ξ₂ ∈ m.choice.sourceCarrier := (alongSet_congr hmem₁ heq').1
  exact m.ae_rep w ξ₁ ξ₂ h₁ heq hmem₂

theorem targetModel_rel_ae_eq (m : FloerTargetModel x Y) {w : Y}
    {η₁ η₂ : FloerForms x.raw} (h₁ : m.rel w η₁) (h₂ : m.rel w η₂) :
    AEEqOnPlane η₁ η₂ := by
  have hsub := m.isRealization.rel_add w ((-1 : ℝ) • w) η₁ ((-1 : ℝ) • η₂)
    h₁ (m.isRealization.rel_smul (-1) w η₂ h₂)
  have hmem : η₁ + (-1 : ℝ) • η₂ ∈ m.choice.targetCarrier :=
    m.isRealization.rep_mem _ _ hsub
  have hnrm : m.choice.targetNorm (η₁ + (-1 : ℝ) • η₂) = 0 := by
    have h0 : w + (-1 : ℝ) • w = 0 := by rw [neg_one_smul, add_neg_cancel]
    have h1 := m.isRealization.norm_rep _ _ hsub
    rw [h0, norm_zero] at h1
    exact h1.symm
  have hcomp : ∀ d : Fin 2, ∀ᵐ y : PlaneCoord, (η₁ + (-1 : ℝ) • η₂) y (planeDir d) = 0 := by
    intro d
    have hmemd : component x d (η₁ + (-1 : ℝ) • η₂) ∈ alongSet x m.choice (x.raw.k - 1) :=
      (mem_targetCarrier_iff.1 hmem).2.2 d
    have hnrmd : m.choice.alongNorm (x.raw.k - 1) x.raw.δ
        (component x d (η₁ + (-1 : ℝ) • η₂)) ≤ 0 := by
      rw [← hnrm]
      exact targetNorm_component m.choice (η₁ + (-1 : ℝ) • η₂) d
    have hlim := (Seminorm.alongSeminorm x m.choice (x.raw.k - 1)).2.2.2
      (fun _ => component x d (η₁ + (-1 : ℝ) • η₂)) (fun _ => hmemd)
      (fun n => hnrmd.trans (by positivity))
    filter_upwards [hlim] with y hy
    exact tendsto_nhds_unique tendsto_const_nhds hy
  filter_upwards [hcomp 0, hcomp 1] with y h0 h1
  have hle : ‖(η₁ + (-1 : ℝ) • η₂) y‖ ≤ 0 := by
    refine (norm_le_components _).trans ?_
    rw [Fin.sum_univ_two, h0, h1, norm_zero, add_zero]
  have hy0 : (η₁ + (-1 : ℝ) • η₂) y = 0 :=
    norm_le_zero_iff.mp hle
  simp only [Pi.add_apply, Pi.smul_apply, neg_one_smul] at hy0
  exact eq_of_sub_eq_zero (by simpa [sub_eq_add_neg] using hy0)

theorem targetModel_rel_of_ae (m : FloerTargetModel x Y) {w : Y}
    {η₁ η₂ : FloerForms x.raw} (h₁ : m.rel w η₁) (heq : AEEqOnPlane η₁ η₂) :
    m.rel w η₂ := by
  have hmem₁ := mem_targetCarrier_iff.1 (m.isRealization.rep_mem _ _ h₁)
  have hmem₂ : η₂ ∈ m.choice.targetCarrier := by
    refine mem_targetCarrier_iff.2 ⟨?_, ?_, fun d => ?_⟩
    · filter_upwards [hmem₁.1, heq, Seminorm.ae_shift (planeDir 0) heq] with y hp h0 h1
      rw [← h1, hp, h0]
    · filter_upwards [hmem₁.2.1, heq] with y ha h0 v
      rw [← h0]
      exact ha v
    · refine (alongSet_congr (hmem₁.2.2 d) ?_).1
      filter_upwards [heq] with y hy
      exact congrArg (fun L => L (planeDir d)) hy.symm
  exact m.ae_rep w η₁ η₂ h₁ heq hmem₂

end ModelReps

/-! ### 2. Fibre transport continuity under reversal and concatenation -/

section FibreContinuity

variable {T : FloerTarget} {p q : FloerEnd T}

private theorem continuous_floerPoint (u : FloerCylinderMap T p q) :
    Continuous (floerPoint u) :=
  Tube.outward_cont u true

private theorem mfderiv_extChartAt_comp_symm (x₀ b : T.M)
    (hb : b ∈ (extChartAt T.I x₀).source) :
    (mfderiv T.I 𝓘(ℝ, T.E) (extChartAt T.I x₀) b).comp
      (mfderiv 𝓘(ℝ, T.E) T.I (extChartAt T.I x₀).symm (extChartAt T.I x₀ b)) =
      ContinuousLinearMap.id ℝ T.E := by
  haveI : T.I.Boundaryless := ⟨T.boundaryless⟩
  haveI := T.σ.manifold
  have hopen : IsOpen (extChartAt T.I x₀).target := isOpen_extChartAt_target x₀
  have hmem : extChartAt T.I x₀ b ∈ (extChartAt T.I x₀).target :=
    (extChartAt T.I x₀).map_source hb
  have hb' : b ∈ (chartAt T.B x₀).source := by rwa [← extChartAt_source T.I x₀]
  have h1 : MDifferentiableAt T.I 𝓘(ℝ, T.E) (extChartAt T.I x₀) b :=
    mdifferentiableAt_extChartAt hb'
  have h2 : MDifferentiableAt 𝓘(ℝ, T.E) T.I (extChartAt T.I x₀).symm (extChartAt T.I x₀ b) :=
    ((contMDiffOn_extChartAt_symm (n := (⊤ : ℕ∞)) x₀).mdifferentiableOn
      (WithTop.coe_le_coe.mpr le_top) _ hmem).mdifferentiableAt
      (hopen.mem_nhds hmem)
  have hev : (extChartAt T.I x₀ ∘ (extChartAt T.I x₀).symm) =ᶠ[𝓝 (extChartAt T.I x₀ b)] id := by
    filter_upwards [hopen.mem_nhds hmem] with z hz
    exact (extChartAt T.I x₀).right_inv hz
  have hcomp := mfderiv_comp (I := 𝓘(ℝ, T.E)) (I' := T.I) (I'' := 𝓘(ℝ, T.E))
    (extChartAt T.I x₀ b) (by rwa [(extChartAt T.I x₀).left_inv hb]) h2
  rw [(extChartAt T.I x₀).left_inv hb] at hcomp
  rw [← hcomp, hev.mfderiv_eq, mfderiv_id]
  rfl

private theorem mfderiv_extChartAt_symm_comp (x₀ b : T.M)
    (hb : b ∈ (extChartAt T.I x₀).source) :
    (mfderiv 𝓘(ℝ, T.E) T.I (extChartAt T.I x₀).symm (extChartAt T.I x₀ b)).comp
      (mfderiv T.I 𝓘(ℝ, T.E) (extChartAt T.I x₀) b) =
      ContinuousLinearMap.id ℝ T.E := by
  haveI : T.I.Boundaryless := ⟨T.boundaryless⟩
  haveI := T.σ.manifold
  have hopen : IsOpen (extChartAt T.I x₀).source := isOpen_extChartAt_source x₀
  have hopenT : IsOpen (extChartAt T.I x₀).target := isOpen_extChartAt_target x₀
  have hmem : extChartAt T.I x₀ b ∈ (extChartAt T.I x₀).target :=
    (extChartAt T.I x₀).map_source hb
  have hb' : b ∈ (chartAt T.B x₀).source := by rwa [← extChartAt_source T.I x₀]
  have h1 : MDifferentiableAt T.I 𝓘(ℝ, T.E) (extChartAt T.I x₀) b :=
    mdifferentiableAt_extChartAt hb'
  have h2 : MDifferentiableAt 𝓘(ℝ, T.E) T.I (extChartAt T.I x₀).symm (extChartAt T.I x₀ b) :=
    ((contMDiffOn_extChartAt_symm (n := (⊤ : ℕ∞)) x₀).mdifferentiableOn
      (WithTop.coe_le_coe.mpr le_top) _ hmem).mdifferentiableAt
      (hopenT.mem_nhds hmem)
  have hev : ((extChartAt T.I x₀).symm ∘ extChartAt T.I x₀) =ᶠ[𝓝 b] id := by
    filter_upwards [hopen.mem_nhds hb] with z hz
    exact (extChartAt T.I x₀).left_inv hz
  have hcomp := mfderiv_comp (I := T.I) (I' := 𝓘(ℝ, T.E)) (I'' := T.I) b h2 h1
  rw [← hcomp, hev.mfderiv_eq, mfderiv_id]
  rfl

private theorem floerFibreCoord_comp (x₁ x₂ x₃ a b c : T.M)
    (hb : b ∈ (extChartAt T.I x₂).source) (σ τ : T.E →L[ℝ] T.E) :
    floerFibreCoord x₁ x₃ a c (τ.comp σ) =
      (floerFibreCoord x₂ x₃ b c τ).comp (floerFibreCoord x₁ x₂ a b σ) := by
  unfold floerFibreCoord
  dsimp only
  simp only [ContinuousLinearMap.comp_assoc]
  congr 1
  rw [← ContinuousLinearMap.comp_assoc (mfderiv 𝓘(ℝ, T.E) T.I (extChartAt T.I x₂).symm _),
    mfderiv_extChartAt_symm_comp x₂ b hb, ContinuousLinearMap.id_comp]

private theorem floerFibreCoord_id (x₁ a : T.M) (ha : a ∈ (extChartAt T.I x₁).source) :
    floerFibreCoord x₁ x₁ a a (ContinuousLinearMap.id ℝ T.E) = ContinuousLinearMap.id ℝ T.E := by
  unfold floerFibreCoord
  dsimp only
  rw [ContinuousLinearMap.id_comp]
  exact mfderiv_extChartAt_comp_symm x₁ a ha

private theorem floerFibreCoord_inv (x₁ x₂ a b : T.M)
    (ha : a ∈ (extChartAt T.I x₁).source) (hb : b ∈ (extChartAt T.I x₂).source)
    (σ : T.E ≃L[ℝ] T.E) :
    IsUnit (floerFibreCoord x₁ x₂ a b (σ : T.E →L[ℝ] T.E)) ∧
    floerFibreCoord x₂ x₁ b a (σ.symm : T.E →L[ℝ] T.E) =
      Ring.inverse (floerFibreCoord x₁ x₂ a b (σ : T.E →L[ℝ] T.E)) := by
  let L := floerFibreCoord x₁ x₂ a b (σ : T.E →L[ℝ] T.E)
  let R := floerFibreCoord x₂ x₁ b a (σ.symm : T.E →L[ℝ] T.E)
  have hRL : R * L = 1 := by
    change R.comp L = ContinuousLinearMap.id ℝ T.E
    rw [← floerFibreCoord_comp x₁ x₂ x₁ a b a hb]
    have hcomp : (σ.symm : T.E →L[ℝ] T.E).comp (σ : T.E →L[ℝ] T.E) = ContinuousLinearMap.id ℝ T.E := by
      ext v; exact σ.symm_apply_apply v
    rw [hcomp, floerFibreCoord_id x₁ a ha]
  have hLR : L * R = 1 := by
    change L.comp R = ContinuousLinearMap.id ℝ T.E
    rw [← floerFibreCoord_comp x₂ x₁ x₂ b a b ha]
    have hcomp : (σ : T.E →L[ℝ] T.E).comp (σ.symm : T.E →L[ℝ] T.E) = ContinuousLinearMap.id ℝ T.E := by
      ext v; exact σ.apply_symm_apply v
    rw [hcomp, floerFibreCoord_id x₂ b hb]
  let u : (T.E →L[ℝ] T.E)ˣ := ⟨L, R, hLR, hRL⟩
  refine ⟨⟨u, rfl⟩, ?_⟩
  change (↑u⁻¹ : T.E →L[ℝ] T.E) = Ring.inverse (↑u : T.E →L[ℝ] T.E)
  rw [Ring.inverse_unit]

private theorem continuous_unitSymm' :
    Continuous (unitInterval.symm : unitInterval → unitInterval) :=
  (continuous_const.sub continuous_subtype_val).subtype_mk _

/-- Reversing a jointly continuous fibre transport field preserves `FloerFibreContinuous`. -/
theorem floerFibreContinuous_rev (u : unitInterval → FloerCylinderMap T p q)
    (σ : unitInterval → PlaneCoord → (T.E ≃L[ℝ] T.E))
    (hσ : FloerFibreContinuous u σ) :
    FloerFibreContinuous (fun t => u (unitInterval.symm t))
      (fun t y => (σ 1 y).symm.trans (σ (unitInterval.symm t) y)) := by
  haveI := T.σ.finite
  haveI : CompleteSpace T.E := FiniteDimensional.complete ℝ T.E
  intro x₁ x₂ z₀ hz₀
  let x₀ : T.M := floerPoint (u 0) z₀.2
  let U : Set (unitInterval × PlaneCoord) :=
    {z | floerPoint (u 0) z.2 ∈ (extChartAt T.I x₀).source}
  have hU_open : IsOpen U :=
    (isOpen_extChartAt_source x₀).preimage ((continuous_floerPoint (u 0)).comp continuous_snd)
  have hz₀U : z₀ ∈ U := mem_extChartAt_source x₀
  let S : Set (unitInterval × PlaneCoord) :=
    {z | floerPoint (u (unitInterval.symm 0)) z.2 ∈ (extChartAt T.I x₁).source ∧
      floerPoint (u (unitInterval.symm z.1)) z.2 ∈ (extChartAt T.I x₂).source}
  let g₁ : unitInterval × PlaneCoord → (T.E →L[ℝ] T.E) :=
    fun z => floerFibreCoord x₀ x₁ (floerPoint (u 0) z.2) (floerPoint (u 1) z.2) (σ 1 z.2)
  let g₂ : unitInterval × PlaneCoord → (T.E →L[ℝ] T.E) :=
    fun z => floerFibreCoord x₀ x₂ (floerPoint (u 0) z.2)
      (floerPoint (u (unitInterval.symm z.1)) z.2) (σ (unitInterval.symm z.1) z.2)
  have hg₁ : ContinuousWithinAt g₁ S z₀ := by
    let φ : unitInterval × PlaneCoord → unitInterval × PlaneCoord := fun z => ((1 : unitInterval), z.2)
    have hmap : Continuous φ := continuous_const.prod_mk continuous_snd
    have hsub : MapsTo φ (S ∩ U)
        {z | floerPoint (u 0) z.2 ∈ (extChartAt T.I x₀).source ∧
          floerPoint (u z.1) z.2 ∈ (extChartAt T.I x₁).source} := by
      rintro z ⟨hzS, hzU⟩
      exact ⟨hzU, by simpa [S, unitInterval.symm_zero] using hzS.1⟩
    have hc : ContinuousWithinAt g₁ (S ∩ U) z₀ :=
      (hσ x₀ x₁ (φ z₀) (hsub ⟨hz₀, hz₀U⟩)).comp hmap.continuousWithinAt hsub
    exact hc.mono_of_mem_nhdsWithin (inter_mem self_mem_nhdsWithin (nhdsWithin_le_nhds (hU_open.mem_nhds hz₀U)))
  have hg₂ : ContinuousWithinAt g₂ S z₀ := by
    let φ : unitInterval × PlaneCoord → unitInterval × PlaneCoord := fun z => (unitInterval.symm z.1, z.2)
    have hmap : Continuous φ := (continuous_unitSymm'.comp continuous_fst).prod_mk continuous_snd
    have hsub : MapsTo φ (S ∩ U)
        {z | floerPoint (u 0) z.2 ∈ (extChartAt T.I x₀).source ∧
          floerPoint (u z.1) z.2 ∈ (extChartAt T.I x₂).source} := by
      rintro z ⟨hzS, hzU⟩
      exact ⟨hzU, hzS.2⟩
    have hc : ContinuousWithinAt g₂ (S ∩ U) z₀ :=
      (hσ x₀ x₂ (φ z₀) (hsub ⟨hz₀, hz₀U⟩)).comp hmap.continuousWithinAt hsub
    exact hc.mono_of_mem_nhdsWithin (inter_mem self_mem_nhdsWithin (nhdsWithin_le_nhds (hU_open.mem_nhds hz₀U)))
  have hunit : IsUnit (g₁ z₀) :=
    (floerFibreCoord_inv x₀ x₁ (floerPoint (u 0) z₀.2) (floerPoint (u 1) z₀.2)
      hz₀U (by simpa [S, unitInterval.symm_zero] using hz₀.1) (σ 1 z₀.2)).1
  have hg₁_inv : ContinuousWithinAt (fun z => Ring.inverse (g₁ z)) S z₀ := by
    rcases hunit with ⟨u₀, hu₀⟩
    have hcont : ContinuousAt Ring.inverse (g₁ z₀) :=
      hu₀ ▸ NormedRing.inverse_continuousAt u₀
    exact hcont.comp_continuousWithinAt hg₁
  have hprod : ContinuousWithinAt (fun z => (g₂ z).comp (Ring.inverse (g₁ z))) S z₀ :=
    hg₂.mul hg₁_inv
  refine hprod.congr_of_eventuallyEq ?_ ?_
  · filter_upwards [inter_mem self_mem_nhdsWithin (nhdsWithin_le_nhds (hU_open.mem_nhds hz₀U))] with z hz
    have hz1 : floerPoint (u 1) z.2 ∈ (extChartAt T.I x₁).source := by
      simpa [S, unitInterval.symm_zero] using hz.1.1
    have hinv := (floerFibreCoord_inv x₀ x₁ (floerPoint (u 0) z.2) (floerPoint (u 1) z.2)
      hz.2 hz1 (σ 1 z.2)).2
    have hcomp := floerFibreCoord_comp x₁ x₀ x₂
      (floerPoint (u 1) z.2) (floerPoint (u 0) z.2) (floerPoint (u (unitInterval.symm z.1)) z.2)
      hz.2 ((σ 1 z.2).symm : T.E →L[ℝ] T.E) (σ (unitInterval.symm z.1) z.2 : T.E →L[ℝ] T.E)
    simpa only [unitInterval.symm_zero, g₁, g₂, hinv] using hcomp
  · have hz1 : floerPoint (u 1) z₀.2 ∈ (extChartAt T.I x₁).source := by
      simpa [S, unitInterval.symm_zero] using hz₀.1
    have hinv := (floerFibreCoord_inv x₀ x₁ (floerPoint (u 0) z₀.2) (floerPoint (u 1) z₀.2)
      hz₀U hz1 (σ 1 z₀.2)).2
    have hcomp := floerFibreCoord_comp x₁ x₀ x₂
      (floerPoint (u 1) z₀.2) (floerPoint (u 0) z₀.2) (floerPoint (u (unitInterval.symm z₀.1)) z₀.2)
      hz₀U ((σ 1 z₀.2).symm : T.E →L[ℝ] T.E) (σ (unitInterval.symm z₀.1) z₀.2 : T.E →L[ℝ] T.E)
    simpa only [unitInterval.symm_zero, g₁, g₂, hinv] using hcomp

/-- Left half reparameterization `t ↦ min (2t) 1` on `unitInterval`. -/
def clampLeft (t : unitInterval) : unitInterval :=
  ⟨min (2 * (t : ℝ)) 1, le_min (by linarith [t.2.1]) zero_le_one, min_le_right _ _⟩

/-- Right half reparameterization `t ↦ max (2t - 1) 0` on `unitInterval`. -/
def clampRight (t : unitInterval) : unitInterval :=
  ⟨max (2 * (t : ℝ) - 1) 0, le_max_right _ _, max_le (by linarith [t.2.2]) zero_le_one⟩

theorem continuous_clampLeft : Continuous clampLeft :=
  ((continuous_const.mul continuous_subtype_val).min continuous_const).subtype_mk _

theorem continuous_clampRight : Continuous clampRight :=
  (((continuous_const.mul continuous_subtype_val).sub continuous_const).max continuous_const).subtype_mk _

theorem clampLeft_zero : clampLeft 0 = 0 := by
  apply Subtype.ext; norm_num [clampLeft]

theorem clampLeft_half {t : unitInterval} (ht : (t : ℝ) = 1 / 2) : clampLeft t = 1 := by
  apply Subtype.ext; simp [clampLeft, ht]

theorem clampRight_half {t : unitInterval} (ht : (t : ℝ) = 1 / 2) : clampRight t = 0 := by
  apply Subtype.ext; simp [clampRight, ht]

theorem clampRight_one : clampRight 1 = 1 := by
  apply Subtype.ext; norm_num [clampRight]

/-- Concatenating two jointly continuous fibre transport fields preserves `FloerFibreContinuous`. -/
theorem floerFibreContinuous_concat
    (u₁ u₂ : unitInterval → FloerCylinderMap T p q) (hu : u₁ 1 = u₂ 0)
    (σ₁ σ₂ : unitInterval → PlaneCoord → (T.E ≃L[ℝ] T.E))
    (hσ₂0 : ∀ y, σ₂ 0 y = ContinuousLinearEquiv.refl ℝ T.E)
    (hσ₁ : FloerFibreContinuous u₁ σ₁) (hσ₂ : FloerFibreContinuous u₂ σ₂) :
    FloerFibreContinuous
      (fun t : unitInterval => if (t : ℝ) ≤ 1 / 2 then u₁ (clampLeft t) else u₂ (clampRight t))
      (fun (t : unitInterval) y => if (t : ℝ) ≤ 1 / 2 then σ₁ (clampLeft t) y
        else (σ₁ 1 y).trans (σ₂ (clampRight t) y)) := by
  intro x₁ x₂
  let u : unitInterval → FloerCylinderMap T p q :=
    fun t => if (t : ℝ) ≤ 1 / 2 then u₁ (clampLeft t) else u₂ (clampRight t)
  let σ : unitInterval → PlaneCoord → (T.E ≃L[ℝ] T.E) :=
    fun t y => if (t : ℝ) ≤ 1 / 2 then σ₁ (clampLeft t) y
      else (σ₁ 1 y).trans (σ₂ (clampRight t) y)
  let S : Set (unitInterval × PlaneCoord) :=
    {z | floerPoint (u 0) z.2 ∈ (extChartAt T.I x₁).source ∧
      floerPoint (u z.1) z.2 ∈ (extChartAt T.I x₂).source}
  have hu0 : u 0 = u₁ 0 := by
    simp only [u, Set.Icc.coe_zero, show (0 : ℝ) ≤ 1 / 2 by norm_num, ↓reduceIte, clampLeft_zero]
  let I₁ : Set (unitInterval × PlaneCoord) := {z | (z.1 : ℝ) ≤ 1 / 2}
  let I₂ : Set (unitInterval × PlaneCoord) := {z | 1 / 2 ≤ (z.1 : ℝ)}
  have hI₁ : IsClosed I₁ := isClosed_le (continuous_subtype_val.comp continuous_fst) continuous_const
  have hI₂ : IsClosed I₂ := isClosed_le continuous_const (continuous_subtype_val.comp continuous_fst)
  have hcov : S = (S ∩ I₁) ∪ (S ∩ I₂) := by
    ext z
    simp only [mem_union, mem_inter_iff, I₁, I₂, mem_setOf_eq]
    constructor
    · intro hz
      rcases le_total (z.1 : ℝ) (1 / 2) with h | h
      · exact Or.inl ⟨hz, h⟩
      · exact Or.inr ⟨hz, h⟩
    · rintro (⟨hz, _⟩ | ⟨hz, _⟩) <;> exact hz
  have hu_le : ∀ z ∈ S ∩ I₁, u z.1 = u₁ (clampLeft z.1) := fun z ⟨_, hzI⟩ => if_pos hzI
  have hσ_le : ∀ z ∈ S ∩ I₁, σ z.1 z.2 = σ₁ (clampLeft z.1) z.2 := fun z ⟨_, hzI⟩ => if_pos hzI
  have hc₁ : ContinuousOn (fun z => floerFibreCoord x₁ x₂ (floerPoint (u 0) z.2)
      (floerPoint (u z.1) z.2) (σ z.1 z.2 : T.E →L[ℝ] T.E)) (S ∩ I₁) := by
    have hmap : Continuous (fun z : unitInterval × PlaneCoord => (clampLeft z.1, z.2)) :=
      (continuous_clampLeft.comp continuous_fst).prod_mk continuous_snd
    have hsub : MapsTo (fun z : unitInterval × PlaneCoord => (clampLeft z.1, z.2)) (S ∩ I₁)
        {z | floerPoint (u₁ 0) z.2 ∈ (extChartAt T.I x₁).source ∧
          floerPoint (u₁ z.1) z.2 ∈ (extChartAt T.I x₂).source} := by
      intro z hz
      refine ⟨by simpa only [hu0] using hz.1.1, ?_⟩
      rw [← hu_le z hz]
      exact hz.1.2
    have hc := (hσ₁ x₁ x₂).comp hmap.continuousOn hsub
    refine hc.congr fun z hz => ?_
    simp only [Function.comp_apply, hu0, hu_le z hz, hσ_le z hz]
  have hc₂ : ContinuousOn (fun z => floerFibreCoord x₁ x₂ (floerPoint (u 0) z.2)
      (floerPoint (u z.1) z.2) (σ z.1 z.2 : T.E →L[ℝ] T.E)) (S ∩ I₂) := by
    intro z₀ ⟨hz₀S, hz₀I⟩
    let x₀ : T.M := floerPoint (u₂ 0) z₀.2
    let U : Set (unitInterval × PlaneCoord) :=
      {z | floerPoint (u₂ 0) z.2 ∈ (extChartAt T.I x₀).source}
    have hU_open : IsOpen U :=
      (isOpen_extChartAt_source x₀).preimage ((continuous_floerPoint (u₂ 0)).comp continuous_snd)
    have hz₀U : z₀ ∈ U := mem_extChartAt_source x₀
    let g₁ : unitInterval × PlaneCoord → (T.E →L[ℝ] T.E) :=
      fun z => floerFibreCoord x₁ x₀ (floerPoint (u₁ 0) z.2) (floerPoint (u₁ 1) z.2) (σ₁ 1 z.2)
    let g₂ : unitInterval × PlaneCoord → (T.E →L[ℝ] T.E) :=
      fun z => floerFibreCoord x₀ x₂ (floerPoint (u₂ 0) z.2)
        (floerPoint (u₂ (clampRight z.1)) z.2) (σ₂ (clampRight z.1) z.2)
    have hu_eq : ∀ z ∈ S ∩ I₂, u z.1 = u₂ (clampRight z.1) := by
      rintro z ⟨_, hzI⟩
      dsimp only [u]
      split_ifs with h
      · have heq : (z.1 : ℝ) = 1 / 2 := le_antisymm h hzI
        rw [clampLeft_half heq, clampRight_half heq, hu]
      · rfl
    have hσ_eq : ∀ z ∈ S ∩ I₂, σ z.1 z.2 = (σ₁ 1 z.2).trans (σ₂ (clampRight z.1) z.2) := by
      rintro z ⟨_, hzI⟩
      dsimp only [σ]
      split_ifs with h
      · have heq : (z.1 : ℝ) = 1 / 2 := le_antisymm h hzI
        rw [clampLeft_half heq, clampRight_half heq, hσ₂0 z.2]
        ext v; rfl
      · rfl
    have hg₁ : ContinuousWithinAt g₁ (S ∩ I₂) z₀ := by
      let φ : unitInterval × PlaneCoord → unitInterval × PlaneCoord := fun z => ((1 : unitInterval), z.2)
      have hmap : Continuous φ := continuous_const.prod_mk continuous_snd
      have hsub : MapsTo φ ((S ∩ I₂) ∩ U)
          {z | floerPoint (u₁ 0) z.2 ∈ (extChartAt T.I x₁).source ∧
            floerPoint (u₁ z.1) z.2 ∈ (extChartAt T.I x₀).source} := by
        rintro z ⟨⟨hzS, _⟩, hzU⟩
        refine ⟨by simpa only [hu0] using hzS.1, ?_⟩
        dsimp only [φ]
        rw [hu]
        exact hzU
      have hc : ContinuousWithinAt g₁ ((S ∩ I₂) ∩ U) z₀ :=
        (hσ₁ x₁ x₀ (φ z₀) (hsub ⟨⟨hz₀S, hz₀I⟩, hz₀U⟩)).comp hmap.continuousWithinAt hsub
      exact hc.mono_of_mem_nhdsWithin (inter_mem self_mem_nhdsWithin (nhdsWithin_le_nhds (hU_open.mem_nhds hz₀U)))
    have hg₂ : ContinuousWithinAt g₂ (S ∩ I₂) z₀ := by
      let φ : unitInterval × PlaneCoord → unitInterval × PlaneCoord := fun z => (clampRight z.1, z.2)
      have hmap : Continuous φ := (continuous_clampRight.comp continuous_fst).prod_mk continuous_snd
      have hsub : MapsTo φ ((S ∩ I₂) ∩ U)
          {z | floerPoint (u₂ 0) z.2 ∈ (extChartAt T.I x₀).source ∧
            floerPoint (u₂ z.1) z.2 ∈ (extChartAt T.I x₂).source} := by
        rintro z ⟨hzSI, hzU⟩
        refine ⟨hzU, ?_⟩
        dsimp only [φ]
        rw [← hu_eq z hzSI]
        exact hzSI.1.2
      have hc : ContinuousWithinAt g₂ ((S ∩ I₂) ∩ U) z₀ :=
        (hσ₂ x₀ x₂ (φ z₀) (hsub ⟨⟨hz₀S, hz₀I⟩, hz₀U⟩)).comp hmap.continuousWithinAt hsub
      exact hc.mono_of_mem_nhdsWithin (inter_mem self_mem_nhdsWithin (nhdsWithin_le_nhds (hU_open.mem_nhds hz₀U)))
    have hprod : ContinuousWithinAt (fun z => (g₂ z).comp (g₁ z)) (S ∩ I₂) z₀ :=
      hg₂.mul hg₁
    have heq_on : ∀ z ∈ (S ∩ I₂) ∩ U,
        floerFibreCoord x₁ x₂ (floerPoint (u 0) z.2) (floerPoint (u z.1) z.2)
          (σ z.1 z.2 : T.E →L[ℝ] T.E) = (g₂ z).comp (g₁ z) := by
      rintro z ⟨hzSI, hzU⟩
      rw [hu0, hu_eq z hzSI, hσ_eq z hzSI]
      have hcomp := floerFibreCoord_comp x₁ x₀ x₂
        (floerPoint (u₁ 0) z.2) (floerPoint (u₂ 0) z.2) (floerPoint (u₂ (clampRight z.1)) z.2)
        hzU (σ₁ 1 z.2 : T.E →L[ℝ] T.E) (σ₂ (clampRight z.1) z.2 : T.E →L[ℝ] T.E)
      simpa only [g₁, g₂, hu] using hcomp
    refine hprod.congr_of_eventuallyEq ?_ (heq_on z₀ ⟨⟨hz₀S, hz₀I⟩, hz₀U⟩)
    filter_upwards [inter_mem self_mem_nhdsWithin (nhdsWithin_le_nhds (hU_open.mem_nhds hz₀U))] with z hz
    exact heq_on z hz
  have hS : ContinuousOn
      (fun z => floerFibreCoord x₁ x₂ (floerPoint (u 0) z.2) (floerPoint (u z.1) z.2)
        (σ z.1 z.2 : T.E →L[ℝ] T.E)) S := by
    rw [hcov]
    intro z₀ hz₀
    by_cases h1 : z₀ ∈ I₁
    · by_cases h2 : z₀ ∈ I₂
      · exact (hc₁ z₀ ⟨hz₀.elim And.left And.left, h1⟩).union
          (hc₂ z₀ ⟨hz₀.elim And.left And.left, h2⟩)
      · have hopen : IsOpen I₂ᶜ := hI₂.isOpen_compl
        refine (hc₁ z₀ ⟨hz₀.elim And.left And.left, h1⟩).mono_of_mem_nhdsWithin ?_
        filter_upwards [inter_mem self_mem_nhdsWithin (nhdsWithin_le_nhds (hopen.mem_nhds h2))] with z ⟨hzU, hzc⟩
        rcases hzU with hz1 | ⟨_, hz2⟩
        · exact hz1
        · exact False.elim (hzc hz2)
    · have h2 : z₀ ∈ I₂ := le_of_lt (not_le.mp (show ¬ (z₀.1 : ℝ) ≤ 1 / 2 from h1))
      have hopen : IsOpen I₁ᶜ := hI₁.isOpen_compl
      refine (hc₂ z₀ ⟨hz₀.elim And.left And.left, h2⟩).mono_of_mem_nhdsWithin ?_
      filter_upwards [inter_mem self_mem_nhdsWithin (nhdsWithin_le_nhds (hopen.mem_nhds h1))] with z ⟨hzU, hzc⟩
      rcases hzU with ⟨_, hz1⟩ | hz2
      · exact False.elim (hzc hz1)
      · exact hz2
  exact hS

end FibreContinuity

/-! ### 3. Weight-lowering continuity for `FloerBasic` families -/

section WeightLowering

variable {T : FloerTarget} {p q : FloerEnd T}

private theorem sq_add_le_young (a b t : ℝ) (ht : 0 < t) :
    (a + b) ^ 2 ≤ (1 + t) * a ^ 2 + (1 + 1 / t) * b ^ 2 := by
  have h0 : 0 ≤ (t * a - b) ^ 2 := sq_nonneg _
  have h1 : t * ((1 + t) * a ^ 2 + (1 + 1 / t) * b ^ 2 - (a + b) ^ 2) = (t * a - b) ^ 2 := by
    field_simp
    ring
  nlinarith

private theorem floerTailBound_mono_weight {n k : ℕ} {δ₁ δ₂ N : ℝ} {f : PlaneCoord → Fin n → ℝ}
    {bound : ℝ≥0∞} (hδ : δ₁ ≤ δ₂) (hN : 0 ≤ N)
    (h : FloerTailBound k δ₂ N f bound) : FloerTailBound k δ₁ N f bound := by
  obtain ⟨G, hG, hlt⟩ := h
  refine ⟨G, hG, lt_of_le_of_lt ?_ hlt⟩
  refine Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun ab _ => ?_
  refine setLIntegral_mono' (by
    exact ((isClosed_le continuous_const (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).continuous).measurableSet).inter
      ((measurableSet_lt (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).continuous.measurable measurable_const).inter
        (isClosed_le continuous_const (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).continuous).measurableSet))
    fun y hy => ?_
  refine ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left ?_ (sq_nonneg _))
  exact Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right (by linarith) (hN.trans hy.2.2))

theorem floerCylinderMap_weighted_of_le {u : FloerCylinderMap T p q} {k : ℕ} {δ₁ δ₂ : ℝ}
    (hδ : δ₁ ≤ δ₂) (hw : u.weighted k δ₂) : u.weighted k δ₁ := by
  refine ⟨hw.1, fun b => ?_⟩
  obtain ⟨A, N, hN, hin, htail⟩ := hw.2 b
  exact ⟨A, N, hN, hin, floerTailBound_mono_weight hδ hN htail⟩

private theorem chartSobolevENorm_zero (V : Set PlaneCoord) (k : ℕ) :
    chartSobolevENorm V k 2 (fun _ => 0) = 0 := by
  unfold chartSobolevENorm chartSobolevNormPow
  have h0 : chartJetNormPow V k 2 (fun _ _ => 0) = 0 := by
    unfold chartJetNormPow
    simp
  have hle : (⨅ G, ⨅ (_ : HasChartWeakJet V k 2 (fun _ => 0) G), chartJetNormPow V k 2 G) ≤ 0 := by
    calc (⨅ G, ⨅ (_ : HasChartWeakJet V k 2 (fun _ => 0) G), chartJetNormPow V k 2 G)
        ≤ chartJetNormPow V k 2 (fun _ _ => 0) := iInf₂_le _ (zeroJet V k 2)
      _ = 0 := h0
  rw [le_zero_iff.mp hle]
  norm_num

private theorem chartSobolevNormPow_lt_of_enorm_lt {V : Set PlaneCoord} {k : ℕ}
    {f : PlaneCoord → ℝ} {ε : ℝ} (hε : 0 < ε)
    (h : chartSobolevENorm V k 2 f < ENNReal.ofReal ε) :
    chartSobolevNormPow V k 2 f < ENNReal.ofReal (ε ^ 2) := by
  unfold chartSobolevENorm at h
  have h2 : (2 : ℝ≥0∞).toReal = 2 := by norm_num
  rw [h2] at h
  have hpow := ENNReal.rpow_lt_rpow h (show (0 : ℝ) < 2 by norm_num)
  rw [← ENNReal.rpow_mul, one_div_mul_cancel (by norm_num), ENNReal.rpow_one] at hpow
  refine hpow.trans_eq ?_
  rw [ENNReal.rpow_two, ← ENNReal.ofReal_pow hε.le]

private theorem chartSobolevENorm_lt_of_normPow_lt {V : Set PlaneCoord} {k : ℕ}
    {f : PlaneCoord → ℝ} {ε : ℝ} (hε : 0 < ε)
    (h : chartSobolevNormPow V k 2 f < ENNReal.ofReal (ε ^ 2)) :
    chartSobolevENorm V k 2 f < ENNReal.ofReal ε := by
  unfold chartSobolevENorm
  have h2 : (2 : ℝ≥0∞).toReal = 2 := by norm_num
  rw [h2]
  have hpow := ENNReal.rpow_lt_rpow h (show (0 : ℝ) < 1 / 2 by norm_num)
  refine hpow.trans_eq ?_
  rw [ENNReal.ofReal_pow hε.le, ← ENNReal.rpow_natCast, ← ENNReal.rpow_mul]
  norm_num

private theorem exists_young_params {s ε : ℝ} (hs0 : 0 ≤ s) (_hε : 0 < ε) (hs : s < ε ^ 2) :
    ∃ (t η : ℝ), 0 < t ∧ 0 < η ∧ (1 + t) * s + (1 + 1 / t) * η ^ 2 < ε ^ 2 := by
  set d := ε ^ 2 - s with hd
  have hd_pos : 0 < d := sub_pos.mpr hs
  let t : ℝ := d / (2 * (s + 1))
  have ht_pos : 0 < t := by positivity
  have hts : t * s < d / 2 := by
    have h1 : s < s + 1 := lt_add_one s
    have h2 : d / (2 * (s + 1)) * s < d / (2 * (s + 1)) * (s + 1) :=
      mul_lt_mul_of_pos_left h1 ht_pos
    refine h2.trans_eq ?_
    field_simp
    ring
  let η : ℝ := Real.sqrt (d / (4 * (1 + 1 / t)))
  have hη_pos : 0 < η := Real.sqrt_pos.mpr (by positivity)
  refine ⟨t, η, ht_pos, hη_pos, ?_⟩
  have hη_sq : η ^ 2 = d / (4 * (1 + 1 / t)) := Real.sq_sqrt (by positivity)
  have hterm : (1 + 1 / t) * η ^ 2 = d / 4 := by
    rw [hη_sq]
    have hne : (1 + 1 / t : ℝ) ≠ 0 := by positivity
    field_simp
    ring
  linarith

private theorem nnnorm_rpow_two_eq_ofReal (r : ℝ) :
    (‖r‖₊ : ℝ≥0∞) ^ (2 : ℝ) = ENNReal.ofReal (r ^ 2) := by
  rw [ENNReal.rpow_two, ← ENNReal.coe_pow, ← ENNReal.ofReal_coe_nnreal]
  simp [Real.norm_eq_abs, sq_abs]

private theorem chartSobolevENorm_add_lt {V : Set PlaneCoord} (hV : IsOpen V) {k : ℕ}
    {f₁ f₂ : PlaneCoord → ℝ} {ε t η : ℝ} (ht : 0 < t) (hε : 0 < ε) (hη : 0 < η)
    {G₁ : ℕ × ℕ → PlaneCoord → ℝ} (hG₁ : HasChartWeakJet V k 2 f₁ G₁)
    (hbd : (1 + t) * (chartJetNormPow V k 2 G₁).toReal + (1 + 1 / t) * η ^ 2 < ε ^ 2)
    (hG₁fin : chartJetNormPow V k 2 G₁ ≠ ⊤)
    (hf₂ : chartSobolevENorm V k 2 f₂ < ENNReal.ofReal η) :
    chartSobolevENorm V k 2 (fun y => f₁ y + f₂ y) < ENNReal.ofReal ε := by
  have hf₂_pow := chartSobolevNormPow_lt_of_enorm_lt hη hf₂
  unfold chartSobolevNormPow at hf₂_pow
  rw [iInf_lt_iff] at hf₂_pow
  obtain ⟨G₂, hf₂_pow⟩ := hf₂_pow
  rw [iInf_lt_iff] at hf₂_pow
  obtain ⟨hG₂, hG₂lt⟩ := hf₂_pow
  have hjet : HasChartWeakJet V k 2 (fun y => f₁ y + f₂ y) (fun ab y => G₁ ab y + G₂ ab y) :=
    addJet V hV k 2 ⟨by norm_num, by norm_num⟩ f₁ f₂ G₁ G₂ hG₁ hG₂
  refine chartSobolevENorm_lt_of_normPow_lt hε ?_
  refine lt_of_le_of_lt (iInf₂_le _ hjet) ?_
  have h2 : (2 : ℝ≥0∞).toReal = 2 := by norm_num
  have hle : chartJetNormPow V k 2 (fun ab y => G₁ ab y + G₂ ab y) ≤
      ENNReal.ofReal (1 + t) * chartJetNormPow V k 2 G₁ +
        ENNReal.ofReal (1 + 1 / t) * chartJetNormPow V k 2 G₂ := by
    unfold chartJetNormPow
    rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun ab hab => ?_
    rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,
      ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,
      ← lintegral_add_left']
    · refine lintegral_mono fun y => ?_
      rw [h2, nnnorm_rpow_two_eq_ofReal, nnnorm_rpow_two_eq_ofReal, nnnorm_rpow_two_eq_ofReal,
        ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity),
        ← ENNReal.ofReal_add (by positivity) (by positivity)]
      exact ENNReal.ofReal_le_ofReal (sq_add_le_young (G₁ ab y) (G₂ ab y) t ht)
    · exact ((hG₁ ab hab).2.1.enorm.pow_const _).const_mul _
  refine lt_of_le_of_lt hle ?_
  have h1 : ENNReal.ofReal (1 + t) * chartJetNormPow V k 2 G₁ =
      ENNReal.ofReal ((1 + t) * (chartJetNormPow V k 2 G₁).toReal) := by
    rw [ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_toReal hG₁fin]
  have h2' : ENNReal.ofReal (1 + 1 / t) * chartJetNormPow V k 2 G₂ ≤
      ENNReal.ofReal ((1 + 1 / t) * η ^ 2) := by
    rw [ENNReal.ofReal_mul (by positivity)]
    exact mul_le_mul_left' hG₂lt.le _
  refine lt_of_le_of_lt (add_le_add_left h2' _) ?_
  rw [h1, ← ENNReal.ofReal_add (by positivity) (by positivity)]
  exact ENNReal.ofReal_lt_ofReal_iff (sq_pos_of_pos hε) |>.mpr hbd

private theorem floerTailBound_zero {n : ℕ} (k : ℕ) (δ N : ℝ) {bound : ℝ≥0∞} (hb : 0 < bound) :
    FloerTailBound k δ N (fun _ : PlaneCoord => (0 : Fin n → ℝ)) bound := by
  refine ⟨fun _ _ _ => 0, fun i ab _ => ⟨?_, fun _ => rfl, aestronglyMeasurable_const⟩, ?_⟩
  · exact Seminorm.word_zero (chartDirectionWord ab) Filter.EventuallyEq.rfl
  · simpa using hb

private theorem floerTailBound_add_lt {n k : ℕ} {δ N : ℝ}
    {f₁ f₂ : PlaneCoord → Fin n → ℝ} {ε t η : ℝ} (ht : 0 < t) (hε : 0 < ε) (hη : 0 < η)
    {G₁ : Fin n → ℕ × ℕ → PlaneCoord → ℝ}
    (hG₁ : ∀ i, ∀ ab ∈ chartMultiIndices k,
      chartWeakDerivMulti (endStrip N) ab (fun y => f₁ y i) (G₁ i ab) ∧
      Function.Periodic (G₁ i ab) (planeDir 0) ∧
      AEStronglyMeasurable (G₁ i ab) (volume.restrict (endStrip N)))
    (hG₁fin : floerTailJetPow k δ N G₁ ≠ ⊤)
    (hbd : (1 + t) * (floerTailJetPow k δ N G₁).toReal + (1 + 1 / t) * η ^ 2 < ε ^ 2)
    (hf₂ : FloerTailBound k δ N f₂ (ENNReal.ofReal (η ^ 2))) :
    FloerTailBound k δ N (fun y => f₁ y + f₂ y) (ENNReal.ofReal (ε ^ 2)) := by
  obtain ⟨G₂, hG₂, hG₂lt⟩ := hf₂
  refine ⟨fun i ab y => G₁ i ab y + G₂ i ab y, fun i ab hab => ?_, ?_⟩
  · refine ⟨Seminorm.word_add (Seminorm.isOpen_endStrip' N) (chartDirectionWord ab)
      (hG₁ i ab hab).1 (hG₂ i ab hab).1, ?_, (hG₁ i ab hab).2.2.add (hG₂ i ab hab).2.2⟩
    intro y
    change G₁ i ab (y + planeDir 0) + G₂ i ab (y + planeDir 0) = G₁ i ab y + G₂ i ab y
    rw [(hG₁ i ab hab).2.1 y, (hG₂ i ab hab).2.1 y]
  · have hle : floerTailJetPow k δ N (fun i ab y => G₁ i ab y + G₂ i ab y) ≤
        ENNReal.ofReal (1 + t) * floerTailJetPow k δ N G₁ +
          ENNReal.ofReal (1 + 1 / t) * floerTailJetPow k δ N G₂ := by
      unfold floerTailJetPow
      rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
      refine Finset.sum_le_sum fun i _ => ?_
      rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
      refine Finset.sum_le_sum fun ab hab => ?_
      rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,
        ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,
        ← lintegral_add_left']
      · refine lintegral_mono fun y => ?_
        rw [← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity),
          ← ENNReal.ofReal_add (by positivity) (by positivity)]
        refine ENNReal.ofReal_le_ofReal ?_
        have hsq := sq_add_le_young (G₁ i ab y) (G₂ i ab y) t ht
        have hexp : 0 ≤ Real.exp (2 * δ * y 1) := (Real.exp_pos _).le
        nlinarith
      · have hm := ((hG₁ i ab hab).2.2.mono_measure (Seminorm.restrict_endPeriod_le N))
        have hw : AEStronglyMeasurable (fun y : PlaneCoord => Real.exp (2 * δ * y 1))
            (volume.restrict (endPeriod N)) :=
          (Real.continuous_exp.comp (continuous_const.mul
            (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).continuous)).aestronglyMeasurable
        exact (((hm.pow 2).mul hw).aemeasurable.ennreal_ofReal).const_mul _
    refine lt_of_le_of_lt hle ?_
    have h1 : ENNReal.ofReal (1 + t) * floerTailJetPow k δ N G₁ =
        ENNReal.ofReal ((1 + t) * (floerTailJetPow k δ N G₁).toReal) := by
      rw [ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_toReal hG₁fin]
    have h2' : ENNReal.ofReal (1 + 1 / t) * floerTailJetPow k δ N G₂ ≤
        ENNReal.ofReal ((1 + 1 / t) * η ^ 2) := by
      rw [ENNReal.ofReal_mul (by positivity)]
      exact mul_le_mul_left' hG₂lt.le _
    refine lt_of_le_of_lt (add_le_add_left h2' _) ?_
    rw [h1, ← ENNReal.ofReal_add (by positivity) (by positivity)]
    exact ENNReal.ofReal_lt_ofReal_iff (sq_pos_of_pos hε) |>.mpr hbd

/-- Lowering the weight `δ₂` to `δ₁ ≤ δ₂` preserves continuity of a family of admissible
weighted Floer pairs. -/
theorem continuous_data_of_le_weight {k : ℕ} {δ₁ δ₂ : ℝ} (hδ : δ₁ ≤ δ₂)
    (f : unitInterval → FloerPair T p q)
    (hf : @Continuous unitInterval (FloerPair T p q) _
      (TopologicalSpace.generateFrom
        {s | FloerBasic (T := T) (p := p) (q := q) k δ₂ (fun _ => Set.univ) 0 s}) f)
    (hadm : ∀ t, (f t).1.admissible k δ₂)
    (hw : ∀ t, (f t).2.weighted k δ₂) :
    @Continuous unitInterval (FloerPair T p q) _
      (TopologicalSpace.generateFrom
        {s | FloerBasic (T := T) (p := p) (q := q) k δ₁ (fun _ => Set.univ) 0 s}) f := by
  letI τ₂ : TopologicalSpace (FloerPair T p q) :=
    TopologicalSpace.generateFrom
      {s | FloerBasic (T := T) (p := p) (q := q) k δ₂ (fun _ => Set.univ) 0 s}
  rw [continuous_generateFrom_iff]
  rintro s hs
  rw [isOpen_iff_mem_nhds]
  intro t₀ ht₀
  cases hs with
  | h a x j K hc hv ε he =>
    have hopen : IsOpen[τ₂] {z | ∀ y ∈ K,
        ‖iteratedFDeriv ℝ j (z.1.hCoord x) y - iteratedFDeriv ℝ j (a.hCoord x) y‖ < ε} :=
      TopologicalSpace.isOpen_generateFrom_of_mem (FloerBasic.h a x j K hc hv ε he)
    exact (hopen.preimage hf).mem_nhds ht₀
  | j a x v j K hc hv ε he =>
    have hopen : IsOpen[τ₂] {z | ∀ y ∈ K,
        ‖iteratedFDeriv ℝ j (z.1.jCoord x v) y - iteratedFDeriv ℝ j (a.jCoord x v) y‖ < ε} :=
      TopologicalSpace.isOpen_generateFrom_of_mem (FloerBasic.j a x v j K hc hv ε he)
    exact (hopen.preimage hf).mem_nhds ht₀
  | core a ha x V ho hc h n e ε he =>
    obtain ⟨hu₀_in, hu₀_norm⟩ := ht₀
    set u₀ := (f t₀).2 with hu₀_def
    have hjets : ∀ i : Fin n, ∃ G : ℕ × ℕ → PlaneCoord → ℝ,
        HasChartWeakJet V k 2 (fun y => u₀.coord x e y i - a.coord x e y i) G ∧
        chartJetNormPow V k 2 G < ENNReal.ofReal (ε ^ 2) := by
      intro i
      have hpow := chartSobolevNormPow_lt_of_enorm_lt he (hu₀_norm i)
      unfold chartSobolevNormPow at hpow
      rw [iInf_lt_iff] at hpow
      obtain ⟨G, hpow⟩ := hpow
      rw [iInf_lt_iff] at hpow
      obtain ⟨hG, hlt⟩ := hpow
      exact ⟨G, hG, hlt⟩
    choose G hG hGlt using hjets
    have hparams : ∀ i : Fin n, ∃ (t η : ℝ), 0 < t ∧ 0 < η ∧
        (1 + t) * (chartJetNormPow V k 2 (G i)).toReal + (1 + 1 / t) * η ^ 2 < ε ^ 2 := by
      intro i
      have hfin : chartJetNormPow V k 2 (G i) ≠ ⊤ := ne_top_of_lt (hGlt i)
      have hlt' : (chartJetNormPow V k 2 (G i)).toReal < ε ^ 2 := by
        rw [← ENNReal.toReal_ofReal (sq_nonneg ε)]
        exact (ENNReal.toReal_lt_toReal hfin ENNReal.ofReal_ne_top).mpr (hGlt i)
      exact exists_young_params ENNReal.toReal_nonneg he hlt'
    choose t η ht hη hbd using hparams
    let η₀ : ℝ := if hne : (Finset.univ : Finset (Fin n)).Nonempty
      then (Finset.univ : Finset (Fin n)).inf' hne η else 1
    have hη₀_pos : 0 < η₀ := by
      dsimp only [η₀]
      split_ifs with hne
      · exact (Finset.lt_inf'_iff hne).mpr fun i _ => hη i
      · exact zero_lt_one
    have hη₀_le : ∀ i : Fin n, η₀ ≤ η i := by
      intro i
      have hne : (Finset.univ : Finset (Fin n)).Nonempty := ⟨i, Finset.mem_univ i⟩
      simp only [η₀, hne, ↓reduceDIte]
      exact Finset.inf'_le η (Finset.mem_univ i)
    let U : Set (FloerPair T p q) :=
      {z | z.2.inPatch x V ∧ ∀ i, chartSobolevENorm V k 2
        (fun y => z.2.coord x e y i - u₀.coord x e y i) < ENNReal.ofReal η₀}
    have hU_open : IsOpen[τ₂] U :=
      TopologicalSpace.isOpen_generateFrom_of_mem
        (FloerBasic.core u₀ (hw t₀) x V ho hc hu₀_in n e η₀ hη₀_pos)
    have ht₀U : t₀ ∈ f ⁻¹' U := by
      refine ⟨hu₀_in, fun i => ?_⟩
      change chartSobolevENorm V k 2 (fun y => u₀.coord x e y i - u₀.coord x e y i) <
        ENNReal.ofReal η₀
      simp only [sub_self]
      rw [chartSobolevENorm_zero]
      exact ENNReal.ofReal_pos.mpr hη₀_pos
    refine Filter.mem_of_superset ((hU_open.preimage hf).mem_nhds ht₀U) ?_
    intro t' ht'U
    refine ⟨ht'U.1, fun i => ?_⟩
    have hadd := chartSobolevENorm_add_lt ho (ht i) he (hη i) (hG i) (hbd i)
      (ne_top_of_lt (hGlt i))
      (lt_of_lt_of_le (ht'U.2 i) (ENNReal.ofReal_le_ofReal (hη₀_le i)))
    have hfun : (fun y => (u₀.coord x e y i - a.coord x e y i) +
        ((f t').2.coord x e y i - u₀.coord x e y i)) =
        (fun y => (f t').2.coord x e y i - a.coord x e y i) := by
      funext y; ring
    rwa [hfun] at hadd
  | tail a ha b A hA N hn h ε he =>
    obtain ⟨hu₀_in, G₁, hG₁, hG₁lt⟩ := ht₀
    set u₀ := (f t₀).2 with hu₀_def
    have hG₁fin : floerTailJetPow k δ₁ N G₁ ≠ ⊤ := ne_top_of_lt hG₁lt
    have hlt' : (floerTailJetPow k δ₁ N G₁).toReal < ε ^ 2 := by
      rw [← ENNReal.toReal_ofReal (sq_nonneg ε)]
      exact (ENNReal.toReal_lt_toReal hG₁fin ENNReal.ofReal_ne_top).mpr hG₁lt
    obtain ⟨t, η, ht_pos, hη_pos, hbd⟩ := exists_young_params ENNReal.toReal_nonneg he hlt'
    obtain ⟨B, M, hM, hB⟩ := (hw t₀).2 b
    let X₀ : FloerCylinderInput := ⟨T, p, q, (f t₀).1, u₀, k, δ₂, hadm t₀⟩
    have hu₀_onEnd : u₀.onEnd b A k δ₂ N :=
      (floerMapAnalysis.1.2 X₀ (hw t₀).1 b B A M N hM hn hB.1 hu₀_in).mp hB
    let U : Set (FloerPair T p q) :=
      {z | z.2.inTube b A N ∧ FloerTailBound k δ₂ N
        (fun y => z.2.logAt b A y - u₀.logAt b A y) (ENNReal.ofReal (η ^ 2))}
    have hU_open : IsOpen[τ₂] U :=
      TopologicalSpace.isOpen_generateFrom_of_mem
        (FloerBasic.tail u₀ (hw t₀) b A (Set.mem_univ A) N hn hu₀_onEnd η hη_pos)
    have ht₀U : t₀ ∈ f ⁻¹' U := by
      refine ⟨hu₀_in, ?_⟩
      change FloerTailBound k δ₂ N (fun y => u₀.logAt b A y - u₀.logAt b A y)
        (ENNReal.ofReal (η ^ 2))
      simpa only [sub_self] using floerTailBound_zero k δ₂ N
        (ENNReal.ofReal_pos.mpr (sq_pos_of_pos hη_pos))
    refine Filter.mem_of_superset ((hU_open.preimage hf).mem_nhds ht₀U) ?_
    intro t' ht'U
    refine ⟨ht'U.1, ?_⟩
    have hlow := floerTailBound_mono_weight hδ hn ht'U.2
    have hadd := floerTailBound_add_lt ht_pos he hη_pos hG₁ hG₁fin hbd hlow
    have hfun : (fun y => (u₀.logAt b A y - a.logAt b A y) +
        ((f t').2.logAt b A y - u₀.logAt b A y)) =
        (fun y => (f t').2.logAt b A y - a.logAt b A y) := by
      funext y; abel
    rwa [hfun] at hadd

end WeightLowering

/-! ### 4. Reversal and concatenation of `FloerDataFamily` -/

section FamilyOperations

variable {T : FloerTarget} {p q : FloerEnd T} {k : ℕ} {δ : ℝ}

/-- Reversing a `FloerDataFamily` along `t ↦ 1 - t`. -/
def FloerDataFamily.rev {m m' : FloerModelledDatum T p q k δ}
    {W Y : Type} [NormedAddCommGroup W] [NormedSpace ℝ W]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    {entry : m.W ≃L[ℝ] W} {exit : m.Y ≃L[ℝ] Y}
    {entry' : m'.W ≃L[ℝ] W} {exit' : m'.Y ≃L[ℝ] Y}
    {P : unitInterval → (W →L[ℝ] Y)}
    (F : FloerDataFamily m m' W Y entry exit entry' exit' P) :
    FloerDataFamily m' m W Y entry' exit' entry exit (fun t => P (unitInterval.symm t)) where
  weight t := F.weight (unitInterval.symm t)
  continuous_weight := F.continuous_weight.comp continuous_unitSymm'
  weight_zero := by dsimp only; rw [unitInterval.symm_zero]; exact F.weight_one
  weight_one := by dsimp only; rw [unitInterval.symm_one]; exact F.weight_zero
  R := F.R
  stage t := F.stage (unitInterval.symm t)
  path_zero := by dsimp only; rw [unitInterval.symm_zero]; exact F.path_one
  map_zero := by dsimp only; rw [unitInterval.symm_zero]; exact F.map_one
  path_one := by dsimp only; rw [unitInterval.symm_one]; exact F.path_zero
  map_one := by dsimp only; rw [unitInterval.symm_one]; exact F.map_zero
  minWeight := F.minWeight
  minWeight_pos := F.minWeight_pos
  minWeight_le t := F.minWeight_le (unitInterval.symm t)
  continuous_data := by
    letI : TopologicalSpace (FloerPair T p q) :=
      TopologicalSpace.generateFrom
        {s | FloerBasic (T := T) (p := p) (q := q) k F.minWeight (fun _ => Set.univ) 0 s}
    exact F.continuous_data.comp continuous_unitSymm'
  Ws t := F.Ws (unitInterval.symm t)
  normedWs t := F.normedWs (unitInterval.symm t)
  spaceWs t := F.spaceWs (unitInterval.symm t)
  Ys t := F.Ys (unitInterval.symm t)
  normedYs t := F.normedYs (unitInterval.symm t)
  spaceYs t := F.spaceYs (unitInterval.symm t)
  src t := F.src (unitInterval.symm t)
  tgt t := F.tgt (unitInterval.symm t)
  op t := F.op (unitInterval.symm t)
  models t := F.models (unitInterval.symm t)
  Φ t := F.Φ (unitInterval.symm t)
  Ψ t := F.Ψ (unitInterval.symm t)
  srcTransport t y := (F.srcTransport 1 y).symm.trans (F.srcTransport (unitInterval.symm t) y)
  tgtTransport t y := (F.tgtTransport 1 y).symm.trans (F.tgtTransport (unitInterval.symm t) y)
  srcTransport_zero y := by
    dsimp only
    rw [unitInterval.symm_zero]
    ext v
    exact (F.srcTransport 1 y).apply_symm_apply v
  tgtTransport_zero y := by
    dsimp only
    rw [unitInterval.symm_zero]
    ext v
    exact (F.tgtTransport 1 y).apply_symm_apply v
  continuous_srcTransport :=
    floerFibreContinuous_rev (fun t => (F.stage t).map) F.srcTransport F.continuous_srcTransport
  continuous_tgtTransport :=
    floerFibreContinuous_rev (fun t => (F.stage t).map) F.tgtTransport F.continuous_tgtTransport
  src_rep t w ξ hξ := by
    letI := F.normedWs
    letI := F.spaceWs
    dsimp only at hξ ⊢
    rw [unitInterval.symm_zero] at hξ
    obtain ⟨ξ₀, hξ₀⟩ := (F.src 0).isRealization.exists_rep (F.Φ 0 w)
    have h1 := F.src_rep 1 w ξ₀ hξ₀
    have hae := sourceModel_rel_ae_eq (F.src 1) h1 hξ
    have ht := F.src_rep (unitInterval.symm t) w ξ₀ hξ₀
    refine sourceModel_rel_of_ae (F.src (unitInterval.symm t)) ht ?_
    filter_upwards [hae] with y hy
    change F.srcTransport (unitInterval.symm t) y (ξ₀ y) =
      F.srcTransport (unitInterval.symm t) y ((F.srcTransport 1 y).symm (ξ y))
    rw [← hy, (F.srcTransport 1 y).symm_apply_apply]
  tgt_rep t w η hη := by
    letI := F.normedYs
    letI := F.spaceYs
    dsimp only at hη ⊢
    rw [unitInterval.symm_zero] at hη
    obtain ⟨η₀, hη₀⟩ := (F.tgt 0).isRealization.exists_rep (F.Ψ 0 w)
    have h1 := F.tgt_rep 1 w η₀ hη₀
    have hae := targetModel_rel_ae_eq (F.tgt 1) h1 hη
    have ht := F.tgt_rep (unitInterval.symm t) w η₀ hη₀
    refine targetModel_rel_of_ae (F.tgt (unitInterval.symm t)) ht ?_
    filter_upwards [hae] with y hy
    ext v
    change F.tgtTransport (unitInterval.symm t) y (η₀ y v) =
      F.tgtTransport (unitInterval.symm t) y ((F.tgtTransport 1 y).symm (η y v))
    have hyv : F.tgtTransport 1 y (η₀ y v) = η y v := congrArg (fun L => L v) hy
    rw [← hyv, (F.tgtTransport 1 y).symm_apply_apply]
  entry_rep w ξ hξ := by
    dsimp only
    rw [unitInterval.symm_zero]
    exact F.entry_rep' w ξ hξ
  exit_rep w η hη := by
    dsimp only
    rw [unitInterval.symm_zero]
    exact F.exit_rep' w η hη
  entry_rep' w ξ hξ := by
    dsimp only
    rw [unitInterval.symm_one]
    exact F.entry_rep w ξ hξ
  exit_rep' w η hη := by
    dsimp only
    rw [unitInterval.symm_one]
    exact F.exit_rep w η hη
  path_eq t := F.path_eq (unitInterval.symm t)

private def stageCast {δ₁ δ₂ : ℝ} (h : δ₁ = δ₂) {R : ℕ}
    (s : FloerStage T p q k δ₁ R) : FloerStage T p q k δ₂ R := h ▸ s

private theorem stageCast_view {δ₁ δ₂ : ℝ} (h : δ₁ = δ₂) {R : ℕ}
    (s : FloerStage T p q k δ₁ R) :
    (stageCast h s).view = s.view := by
  subst h; rfl

private theorem stageCast_includeData {δ₁ δ₂ : ℝ} (h : δ₁ = δ₂) {R : ℕ}
    (s : FloerStage T p q k δ₁ R) :
    (stageCast h s).includeData.1 = s.includeData.1 := by
  subst h; rfl

private theorem stage_eq_of_eq {t₁ t₂ : unitInterval} (h : t₁ = t₂)
    {wt : unitInterval → ℝ} {R : ℕ} (s : ∀ t, FloerStage T p q k (wt t) R) :
    (s t₁).view = (s t₂).view ∧ (s t₁).includeData.1 = (s t₂).includeData.1 := by
  subst h; exact ⟨rfl, rfl⟩

private def halfSel (b : Bool) (A B : Type) : Type :=
  match b with
  | true => A
  | false => B

private def halfNormed (b : Bool) {A B : Type}
    (nA : NormedAddCommGroup A) (nB : NormedAddCommGroup B) :
    NormedAddCommGroup (halfSel b A B) :=
  match b with
  | true => nA
  | false => nB

private def halfSpace (b : Bool) {A B : Type}
    (nA : NormedAddCommGroup A) (nB : NormedAddCommGroup B)
    (sA : @NormedSpace ℝ A _ nA.toSeminormedAddCommGroup)
    (sB : @NormedSpace ℝ B _ nB.toSeminormedAddCommGroup) :
    @NormedSpace ℝ (halfSel b A B) _ (halfNormed b nA nB).toSeminormedAddCommGroup :=
  match b with
  | true => sA
  | false => sB

private lemma isFloerLinearizationOn_cast {D D' : FloerOperatorDatum} (h : D = D')
    {W Y : Type} [NormedAddCommGroup W] [NormedSpace ℝ W]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    {src : FloerSourceModel D W} {tgt : FloerTargetModel D Y} {op : W →L[ℝ] Y}
    (hm : IsFloerLinearizationOn src tgt op) :
    IsFloerLinearizationOn (h ▸ src) (h ▸ tgt) op := by
  subst h; exact hm

private lemma floerSourceModel_rel_cast {D D' : FloerOperatorDatum} (h : D = D')
    {W : Type} [NormedAddCommGroup W] [NormedSpace ℝ W]
    {src : FloerSourceModel D W} {w : W}
    {ξ : PlaneCoord → D.raw.target.E} {ξ' : PlaneCoord → D'.raw.target.E}
    (hξ : HEq ξ ξ') :
    (h ▸ src).rel w ξ' ↔ src.rel w ξ := by
  subst h; rw [eq_of_heq hξ]

private lemma floerTargetModel_rel_cast {D D' : FloerOperatorDatum} (h : D = D')
    {Y : Type} [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    {tgt : FloerTargetModel D Y} {w : Y}
    {η : PlaneCoord → PlaneCoord →L[ℝ] D.raw.target.E}
    {η' : PlaneCoord → PlaneCoord →L[ℝ] D'.raw.target.E}
    (hη : HEq η η') :
    (h ▸ tgt).rel w η' ↔ tgt.rel w η := by
  subst h; rw [eq_of_heq hη]

set_option maxHeartbeats 800000 in
/-- Concatenating two `FloerDataFamily`s `F₁` (from `m` to `m'`) and `F₂` (from `m'` to `m''`)
by conjugating `F₂` into the model spaces `(W₁, Y₁)` of `F₁` via
`eW = entry₂⁻¹ ∘ entry₁'` and `eY = exit₂⁻¹ ∘ exit₁'`. -/
def FloerDataFamily.concat {m m' m'' : FloerModelledDatum T p q k δ}
    {W₁ Y₁ W₂ Y₂ : Type}
    [NormedAddCommGroup W₁] [NormedSpace ℝ W₁] [NormedAddCommGroup Y₁] [NormedSpace ℝ Y₁]
    [NormedAddCommGroup W₂] [NormedSpace ℝ W₂] [NormedAddCommGroup Y₂] [NormedSpace ℝ Y₂]
    {entry₁ : m.W ≃L[ℝ] W₁} {exit₁ : m.Y ≃L[ℝ] Y₁}
    {entry₁' : m'.W ≃L[ℝ] W₁} {exit₁' : m'.Y ≃L[ℝ] Y₁}
    {entry₂ : m'.W ≃L[ℝ] W₂} {exit₂ : m'.Y ≃L[ℝ] Y₂}
    {entry₂' : m''.W ≃L[ℝ] W₂} {exit₂' : m''.Y ≃L[ℝ] Y₂}
    {P₁ : unitInterval → (W₁ →L[ℝ] Y₁)} {P₂ : unitInterval → (W₂ →L[ℝ] Y₂)}
    (F₁ : FloerDataFamily m m' W₁ Y₁ entry₁ exit₁ entry₁' exit₁' P₁)
    (F₂ : FloerDataFamily m' m'' W₂ Y₂ entry₂ exit₂ entry₂' exit₂' P₂) :
    FloerDataFamily m m'' W₁ Y₁ entry₁ exit₁
      (entry₂'.trans (entry₂.symm.trans entry₁'))
      (exit₂'.trans (exit₂.symm.trans exit₁'))
      (fun t : unitInterval => if (t : ℝ) ≤ 1 / 2 then P₁ (clampLeft t)
        else conjugated (P₂ (clampRight t)) (entry₂.symm.trans entry₁')
          (exit₂.symm.trans exit₁')) := by
  letI := F₁.normedWs
  letI := F₁.spaceWs
  letI := F₁.normedYs
  letI := F₁.spaceYs
  letI := F₂.normedWs
  letI := F₂.spaceWs
  letI := F₂.normedYs
  letI := F₂.spaceYs
  let eW : W₂ ≃L[ℝ] W₁ := entry₂.symm.trans entry₁'
  let eY : Y₂ ≃L[ℝ] Y₁ := exit₂.symm.trans exit₁'
  let wt : unitInterval → ℝ :=
    fun t => if (t : ℝ) ≤ 1 / 2 then F₁.weight (clampLeft t) else F₂.weight (clampRight t)
  have hwt_cont : Continuous wt := by
    refine Continuous.if_le (F₁.continuous_weight.comp continuous_clampLeft)
      (F₂.continuous_weight.comp continuous_clampRight)
      continuous_subtype_val continuous_const ?_
    intro t ht
    rw [clampLeft_half ht, clampRight_half ht, F₁.weight_one, F₂.weight_zero]
  let stg : ∀ t : unitInterval, FloerStage T p q k (wt t) (max F₁.R F₂.R) := fun t =>
    if h : (t : ℝ) ≤ 1 / 2 then
      stageCast (show F₁.weight (clampLeft t) = wt t by simp only [wt, h, ↓reduceIte])
        ((F₁.stage (clampLeft t)).enlarge (le_max_left F₁.R F₂.R))
    else
      stageCast (show F₂.weight (clampRight t) = wt t by simp only [wt, h, ↓reduceIte])
        ((F₂.stage (clampRight t)).enlarge (le_max_right F₁.R F₂.R))
  have hstg_view : ∀ t : unitInterval, (stg t).view =
      if (t : ℝ) ≤ 1 / 2 then (F₁.stage (clampLeft t)).view
      else (F₂.stage (clampRight t)).view := by
    intro t
    dsimp only [stg]
    split_ifs with h
    · exact stageCast_view _ _
    · exact stageCast_view _ _
  have hstg_map : ∀ t : unitInterval, (stg t).map =
      if (t : ℝ) ≤ 1 / 2 then (F₁.stage (clampLeft t)).map
      else (F₂.stage (clampRight t)).map := by
    intro t
    have hv := congrArg Prod.snd (hstg_view t)
    simpa only [FloerStage.view, apply_ite Prod.snd] using hv
  have hmin_pos : 0 < min F₁.minWeight F₂.minWeight :=
    lt_min F₁.minWeight_pos F₂.minWeight_pos
  have hdata_cont : @Continuous unitInterval (FloerPair T p q) _
      (TopologicalSpace.generateFrom
        {s | FloerBasic (T := T) (p := p) (q := q) k (min F₁.minWeight F₂.minWeight)
          (fun _ => Set.univ) 0 s})
      (fun t => (stg t).view) := by
    letI : TopologicalSpace (FloerPair T p q) :=
      TopologicalSpace.generateFrom
        {s | FloerBasic (T := T) (p := p) (q := q) k (min F₁.minWeight F₂.minWeight)
          (fun _ => Set.univ) 0 s}
    have hf₁ : Continuous (fun t : unitInterval => (F₁.stage (clampLeft t)).view) := by
      have h1 := continuous_data_of_le_weight (min_le_left F₁.minWeight F₂.minWeight)
        (fun s => (F₁.stage s).view) F₁.continuous_data
        (fun s => (F₁.stage s).path.shrink (F₁.stage s).small F₁.minWeight_pos (F₁.minWeight_le s))
        (fun s => floerCylinderMap_weighted_of_le (F₁.minWeight_le s) (F₁.stage s).weighted)
      exact h1.comp continuous_clampLeft
    have hf₂ : Continuous (fun t : unitInterval => (F₂.stage (clampRight t)).view) := by
      have h2 := continuous_data_of_le_weight (min_le_right F₁.minWeight F₂.minWeight)
        (fun s => (F₂.stage s).view) F₂.continuous_data
        (fun s => (F₂.stage s).path.shrink (F₂.stage s).small F₂.minWeight_pos (F₂.minWeight_le s))
        (fun s => floerCylinderMap_weighted_of_le (F₂.minWeight_le s) (F₂.stage s).weighted)
      exact h2.comp continuous_clampRight
    have hfun : (fun t : unitInterval => (stg t).view) =
        fun t : unitInterval => if (t : ℝ) ≤ 1 / 2 then (F₁.stage (clampLeft t)).view
          else (F₂.stage (clampRight t)).view := funext hstg_view
    rw [hfun]
    refine Continuous.if_le hf₁ hf₂ continuous_subtype_val continuous_const ?_
    intro t ht
    rw [clampLeft_half ht, clampRight_half ht]
    exact Prod.ext (F₁.path_one.trans F₂.path_zero.symm) (F₁.map_one.trans F₂.map_zero.symm)
  have hinc_le : ∀ (t : unitInterval) (h : (t : ℝ) ≤ 1 / 2),
      (stg t).includeData.1 = (F₁.stage (clampLeft t)).includeData.1 := by
    intro t h
    dsimp only [stg]
    rw [dif_pos h]
    exact stageCast_includeData _ _
  have hinc_gt : ∀ (t : unitInterval) (h : ¬ (t : ℝ) ≤ 1 / 2),
      (stg t).includeData.1 = (F₂.stage (clampRight t)).includeData.1 := by
    intro t h
    dsimp only [stg]
    rw [dif_neg h]
    exact stageCast_includeData _ _
  -- Build piecewise spaces and instances uniformly via `Bool` pattern matching
  let half : unitInterval → Bool := fun t => decide ((t : ℝ) ≤ 1 / 2)
  have half_zero : half 0 = true := by simp only [half, decide_eq_true_eq, Set.Icc.coe_zero]; norm_num
  have half_one : half 1 = false := by simp only [half, decide_eq_false_iff_not, Set.Icc.coe_one]; norm_num
  let Ws' : unitInterval → Type := fun t =>
    halfSel (half t) (F₁.Ws (clampLeft t)) (F₂.Ws (clampRight t))
  letI nWs' : ∀ t, NormedAddCommGroup (Ws' t) := fun t =>
    halfNormed (half t) (F₁.normedWs (clampLeft t)) (F₂.normedWs (clampRight t))
  letI sWs' : ∀ t, NormedSpace ℝ (Ws' t) := fun t =>
    halfSpace (half t) (F₁.normedWs (clampLeft t)) (F₂.normedWs (clampRight t))
      (F₁.spaceWs (clampLeft t)) (F₂.spaceWs (clampRight t))
  let Ys' : unitInterval → Type := fun t =>
    halfSel (half t) (F₁.Ys (clampLeft t)) (F₂.Ys (clampRight t))
  letI nYs' : ∀ t, NormedAddCommGroup (Ys' t) := fun t =>
    halfNormed (half t) (F₁.normedYs (clampLeft t)) (F₂.normedYs (clampRight t))
  letI sYs' : ∀ t, NormedSpace ℝ (Ys' t) := fun t =>
    halfSpace (half t) (F₁.normedYs (clampLeft t)) (F₂.normedYs (clampRight t))
      (F₁.spaceYs (clampLeft t)) (F₂.spaceYs (clampRight t))
  let srcAux (t : unitInterval) : ∀ (b : Bool), half t = b →
      @FloerSourceModel (stg t).includeData.1
        (halfSel b (F₁.Ws (clampLeft t)) (F₂.Ws (clampRight t)))
        (halfNormed b (F₁.normedWs (clampLeft t)) (F₂.normedWs (clampRight t)))
        (halfSpace b (F₁.normedWs (clampLeft t)) (F₂.normedWs (clampRight t))
          (F₁.spaceWs (clampLeft t)) (F₂.spaceWs (clampRight t)))
    | true, h => (hinc_le t (of_decide_eq_true h)).symm ▸ F₁.src (clampLeft t)
    | false, h => (hinc_gt t (of_decide_eq_false h)).symm ▸ F₂.src (clampRight t)
  let tgtAux (t : unitInterval) : ∀ (b : Bool), half t = b →
      @FloerTargetModel (stg t).includeData.1
        (halfSel b (F₁.Ys (clampLeft t)) (F₂.Ys (clampRight t)))
        (halfNormed b (F₁.normedYs (clampLeft t)) (F₂.normedYs (clampRight t)))
        (halfSpace b (F₁.normedYs (clampLeft t)) (F₂.normedYs (clampRight t))
          (F₁.spaceYs (clampLeft t)) (F₂.spaceYs (clampRight t)))
    | true, h => (hinc_le t (of_decide_eq_true h)).symm ▸ F₁.tgt (clampLeft t)
    | false, h => (hinc_gt t (of_decide_eq_false h)).symm ▸ F₂.tgt (clampRight t)
  let opAux (t : unitInterval) : ∀ (b : Bool),
      letI := halfNormed b (F₁.normedWs (clampLeft t)) (F₂.normedWs (clampRight t))
      letI := halfSpace b (F₁.normedWs (clampLeft t)) (F₂.normedWs (clampRight t))
        (F₁.spaceWs (clampLeft t)) (F₂.spaceWs (clampRight t))
      letI := halfNormed b (F₁.normedYs (clampLeft t)) (F₂.normedYs (clampRight t))
      letI := halfSpace b (F₁.normedYs (clampLeft t)) (F₂.normedYs (clampRight t))
        (F₁.spaceYs (clampLeft t)) (F₂.spaceYs (clampRight t))
      halfSel b (F₁.Ws (clampLeft t)) (F₂.Ws (clampRight t)) →L[ℝ]
        halfSel b (F₁.Ys (clampLeft t)) (F₂.Ys (clampRight t))
    | true => F₁.op (clampLeft t)
    | false => F₂.op (clampRight t)
  let ΦAux (t : unitInterval) : ∀ (b : Bool),
      letI := halfNormed b (F₁.normedWs (clampLeft t)) (F₂.normedWs (clampRight t))
      letI := halfSpace b (F₁.normedWs (clampLeft t)) (F₂.normedWs (clampRight t))
        (F₁.spaceWs (clampLeft t)) (F₂.spaceWs (clampRight t))
      W₁ ≃L[ℝ] halfSel b (F₁.Ws (clampLeft t)) (F₂.Ws (clampRight t))
    | true => F₁.Φ (clampLeft t)
    | false => by
        dsimp only [halfSel, halfNormed, halfSpace]
        exact eW.symm.trans (F₂.Φ (clampRight t))
  let ΨAux (t : unitInterval) : ∀ (b : Bool),
      letI := halfNormed b (F₁.normedYs (clampLeft t)) (F₂.normedYs (clampRight t))
      letI := halfSpace b (F₁.normedYs (clampLeft t)) (F₂.normedYs (clampRight t))
        (F₁.spaceYs (clampLeft t)) (F₂.spaceYs (clampRight t))
      Y₁ ≃L[ℝ] halfSel b (F₁.Ys (clampLeft t)) (F₂.Ys (clampRight t))
    | true => F₁.Ψ (clampLeft t)
    | false => by
        dsimp only [halfSel, halfNormed, halfSpace]
        exact eY.symm.trans (F₂.Ψ (clampRight t))
  let src' : ∀ t, FloerSourceModel (stg t).includeData.1 (Ws' t) :=
    fun t => srcAux t (half t) rfl
  let tgt' : ∀ t, FloerTargetModel (stg t).includeData.1 (Ys' t) :=
    fun t => tgtAux t (half t) rfl
  let op' : ∀ t, Ws' t →L[ℝ] Ys' t :=
    fun t => opAux t (half t)
  let Φ' : ∀ t, W₁ ≃L[ℝ] Ws' t :=
    fun t => ΦAux t (half t)
  let Ψ' : ∀ t, Y₁ ≃L[ℝ] Ys' t :=
    fun t => ΨAux t (half t)
  let models' : ∀ t, IsFloerLinearizationOn (src' t) (tgt' t) (op' t) := fun t => by
    have haux : ∀ (b : Bool) (h : half t = b),
        letI := halfNormed b (F₁.normedWs (clampLeft t)) (F₂.normedWs (clampRight t))
        letI := halfSpace b (F₁.normedWs (clampLeft t)) (F₂.normedWs (clampRight t))
          (F₁.spaceWs (clampLeft t)) (F₂.spaceWs (clampRight t))
        letI := halfNormed b (F₁.normedYs (clampLeft t)) (F₂.normedYs (clampRight t))
        letI := halfSpace b (F₁.normedYs (clampLeft t)) (F₂.normedYs (clampRight t))
          (F₁.spaceYs (clampLeft t)) (F₂.spaceYs (clampRight t))
        IsFloerLinearizationOn (srcAux t b h) (tgtAux t b h) (opAux t b) := by
      rintro (_ | _) h
      · dsimp only [srcAux, tgtAux, opAux, halfSel, halfNormed, halfSpace]
        exact isFloerLinearizationOn_cast _ (F₂.models (clampRight t))
      · dsimp only [srcAux, tgtAux, opAux, halfSel, halfNormed, halfSpace]
        exact isFloerLinearizationOn_cast _ (F₁.models (clampLeft t))
    exact haux (half t) rfl
  have hst0 := stage_eq_of_eq clampLeft_zero F₁.stage
  have hst1 := stage_eq_of_eq clampRight_one F₂.stage
  refine
    { weight := wt
      continuous_weight := hwt_cont
      weight_zero := by
        simp only [wt, Set.Icc.coe_zero, show (0 : ℝ) ≤ 1 / 2 by norm_num, ↓reduceIte,
          clampLeft_zero, F₁.weight_zero]
      weight_one := by
        simp only [wt, Set.Icc.coe_one, show ¬ ((1 : ℝ) ≤ 1 / 2) by norm_num, ↓reduceIte,
          clampRight_one, F₂.weight_one]
      R := max F₁.R F₂.R
      stage := stg
      path_zero := by
        have hv := congrArg Prod.fst (hstg_view 0)
        simp only [FloerStage.view, Set.Icc.coe_zero, show (0 : ℝ) ≤ 1 / 2 by norm_num,
          ↓reduceIte] at hv
        exact hv.trans ((congrArg Prod.fst hst0.1).trans F₁.path_zero)
      map_zero := by
        have hv := hstg_map 0
        simp only [Set.Icc.coe_zero, show (0 : ℝ) ≤ 1 / 2 by norm_num, ↓reduceIte] at hv
        exact hv.trans ((congrArg Prod.snd hst0.1).trans F₁.map_zero)
      path_one := by
        have hv := congrArg Prod.fst (hstg_view 1)
        simp only [FloerStage.view, Set.Icc.coe_one, show ¬ ((1 : ℝ) ≤ 1 / 2) by norm_num,
          ↓reduceIte] at hv
        exact hv.trans ((congrArg Prod.fst hst1.1).trans F₂.path_one)
      map_one := by
        have hv := hstg_map 1
        simp only [Set.Icc.coe_one, show ¬ ((1 : ℝ) ≤ 1 / 2) by norm_num, ↓reduceIte] at hv
        exact hv.trans ((congrArg Prod.snd hst1.1).trans F₂.map_one)
      minWeight := min F₁.minWeight F₂.minWeight
      minWeight_pos := hmin_pos
      minWeight_le := fun t => by
        dsimp only [wt]
        split_ifs
        · exact (min_le_left _ _).trans (F₁.minWeight_le _)
        · exact (min_le_right _ _).trans (F₂.minWeight_le _)
      continuous_data := hdata_cont
      Ws := Ws'
      normedWs := nWs'
      spaceWs := sWs'
      Ys := Ys'
      normedYs := nYs'
      spaceYs := sYs'
      src := src'
      tgt := tgt'
      op := op'
      models := models'
      Φ := Φ'
      Ψ := Ψ'
      srcTransport := fun t y =>
        if (t : ℝ) ≤ 1 / 2 then F₁.srcTransport (clampLeft t) y
        else (F₁.srcTransport 1 y).trans (F₂.srcTransport (clampRight t) y)
      tgtTransport := fun t y =>
        if (t : ℝ) ≤ 1 / 2 then F₁.tgtTransport (clampLeft t) y
        else (F₁.tgtTransport 1 y).trans (F₂.tgtTransport (clampRight t) y)
      srcTransport_zero := fun y => by
        simp only [Set.Icc.coe_zero, show (0 : ℝ) ≤ 1 / 2 by norm_num, ↓reduceIte,
          clampLeft_zero, F₁.srcTransport_zero]
      tgtTransport_zero := fun y => by
        simp only [Set.Icc.coe_zero, show (0 : ℝ) ≤ 1 / 2 by norm_num, ↓reduceIte,
          clampLeft_zero, F₁.tgtTransport_zero]
      continuous_srcTransport := by
        have hfun : (fun t : unitInterval => (stg t).map) =
            fun t : unitInterval => if (t : ℝ) ≤ 1 / 2 then (F₁.stage (clampLeft t)).map
              else (F₂.stage (clampRight t)).map := funext hstg_map
        rw [hfun]
        exact floerFibreContinuous_concat (fun t => (F₁.stage t).map) (fun t => (F₂.stage t).map)
          (F₁.map_one.trans F₂.map_zero.symm) F₁.srcTransport F₂.srcTransport
          F₂.srcTransport_zero F₁.continuous_srcTransport F₂.continuous_srcTransport
      continuous_tgtTransport := by
        have hfun : (fun t : unitInterval => (stg t).map) =
            fun t : unitInterval => if (t : ℝ) ≤ 1 / 2 then (F₁.stage (clampLeft t)).map
              else (F₂.stage (clampRight t)).map := funext hstg_map
        rw [hfun]
        exact floerFibreContinuous_concat (fun t => (F₁.stage t).map) (fun t => (F₂.stage t).map)
          (F₁.map_one.trans F₂.map_zero.symm) F₁.tgtTransport F₂.tgtTransport
          F₂.tgtTransport_zero F₁.continuous_tgtTransport F₂.continuous_tgtTransport
      src_rep := fun t w ξ hξ => by
        have hξ' : (F₁.src 0).rel (F₁.Φ 0 w) ξ := by
          have haux0 : ∀ (b : Bool) (h : half 0 = b),
              letI := halfNormed b (F₁.normedWs (clampLeft 0)) (F₂.normedWs (clampRight 0))
              letI := halfSpace b (F₁.normedWs (clampLeft 0)) (F₂.normedWs (clampRight 0))
                (F₁.spaceWs (clampLeft 0)) (F₂.spaceWs (clampRight 0))
              (srcAux 0 b h).rel (ΦAux 0 b w) ξ → (F₁.src 0).rel (F₁.Φ 0 w) ξ := by
            rintro (_ | _) h hξ0
            · exact False.elim (by simp [half_zero] at h)
            · dsimp only [srcAux, ΦAux, halfSel, halfNormed, halfSpace] at hξ0
              have h1 : (F₁.src (clampLeft 0)).rel (F₁.Φ (clampLeft 0) w) ξ :=
                (floerSourceModel_rel_cast (hinc_le 0 (of_decide_eq_true h)).symm HEq.rfl).mp hξ0
              have hcl : clampLeft 0 = 0 := clampLeft_zero
              generalize ht0 : clampLeft 0 = t₀ at h1 hcl
              subst hcl
              exact h1
          exact haux0 (half 0) rfl hξ
        have haux : ∀ (b : Bool) (h : half t = b),
            letI := halfNormed b (F₁.normedWs (clampLeft t)) (F₂.normedWs (clampRight t))
            letI := halfSpace b (F₁.normedWs (clampLeft t)) (F₂.normedWs (clampRight t))
              (F₁.spaceWs (clampLeft t)) (F₂.spaceWs (clampRight t))
            (srcAux t b h).rel (ΦAux t b w)
              (fun y => (if (t : ℝ) ≤ 1 / 2 then F₁.srcTransport (clampLeft t) y
                else (F₁.srcTransport 1 y).trans (F₂.srcTransport (clampRight t) y)) (ξ y)) := by
          rintro (_ | _) h
          · dsimp only [srcAux, ΦAux, halfSel, halfNormed, halfSpace]
            have hgt : ¬ (t : ℝ) ≤ 1 / 2 := of_decide_eq_false h
            simp only [hgt, ↓reduceIte]
            refine (floerSourceModel_rel_cast (hinc_gt t hgt).symm HEq.rfl).mpr ?_
            have h1 := F₁.src_rep 1 w ξ hξ'
            let w' : m'.W := entry₁'.symm w
            obtain ⟨ξ', hξ'm⟩ := m'.src.isRealization.exists_rep w'
            have h1' : (F₁.src 1).rel (F₁.Φ 1 w) ξ' := by
              have := F₁.entry_rep' w' ξ' hξ'm
              rwa [entry₁'.apply_symm_apply] at this
            have hae := sourceModel_rel_ae_eq (F₁.src 1) h1 h1'
            have h20 : (F₂.src 0).rel (F₂.Φ 0 (eW.symm w)) ξ' := by
              have := F₂.entry_rep w' ξ' hξ'm
              have hew : entry₂ w' = eW.symm w := by
                simp only [w', eW, ContinuousLinearEquiv.symm_trans_apply,
                  ContinuousLinearEquiv.symm_symm]
              rwa [hew] at this
            have h2t := F₂.src_rep (clampRight t) (eW.symm w) ξ' h20
            refine sourceModel_rel_of_ae (F₂.src (clampRight t)) h2t ?_
            filter_upwards [hae] with y hy
            change F₂.srcTransport (clampRight t) y (ξ' y) =
              F₂.srcTransport (clampRight t) y (F₁.srcTransport 1 y (ξ y))
            rw [hy]
          · dsimp only [srcAux, ΦAux, halfSel, halfNormed, halfSpace]
            have hle : (t : ℝ) ≤ 1 / 2 := of_decide_eq_true h
            simp only [hle, ↓reduceIte]
            exact (floerSourceModel_rel_cast (hinc_le t hle).symm HEq.rfl).mpr
              (F₁.src_rep (clampLeft t) w ξ hξ')
        exact haux (half t) rfl
      tgt_rep := fun t w η hη => by
        have hη' : (F₁.tgt 0).rel (F₁.Ψ 0 w) η := by
          have haux0 : ∀ (b : Bool) (h : half 0 = b),
              letI := halfNormed b (F₁.normedYs (clampLeft 0)) (F₂.normedYs (clampRight 0))
              letI := halfSpace b (F₁.normedYs (clampLeft 0)) (F₂.normedYs (clampRight 0))
                (F₁.spaceYs (clampLeft 0)) (F₂.spaceYs (clampRight 0))
              (tgtAux 0 b h).rel (ΨAux 0 b w) η → (F₁.tgt 0).rel (F₁.Ψ 0 w) η := by
            rintro (_ | _) h hη0
            · exact False.elim (by simp [half_zero] at h)
            · dsimp only [tgtAux, ΨAux, halfSel, halfNormed, halfSpace] at hη0
              have h1 : (F₁.tgt (clampLeft 0)).rel (F₁.Ψ (clampLeft 0) w) η :=
                (floerTargetModel_rel_cast (hinc_le 0 (of_decide_eq_true h)).symm HEq.rfl).mp hη0
              have hcl : clampLeft 0 = 0 := clampLeft_zero
              generalize ht0 : clampLeft 0 = t₀ at h1 hcl
              subst hcl
              exact h1
          exact haux0 (half 0) rfl hη
        have haux : ∀ (b : Bool) (h : half t = b),
            letI := halfNormed b (F₁.normedYs (clampLeft t)) (F₂.normedYs (clampRight t))
            letI := halfSpace b (F₁.normedYs (clampLeft t)) (F₂.normedYs (clampRight t))
              (F₁.spaceYs (clampLeft t)) (F₂.spaceYs (clampRight t))
            (tgtAux t b h).rel (ΨAux t b w)
              (fun y => (if (t : ℝ) ≤ 1 / 2 then F₁.tgtTransport (clampLeft t) y
                else (F₁.tgtTransport 1 y).trans (F₂.tgtTransport (clampRight t) y)).toContinuousLinearMap.comp
                (η y)) := by
          rintro (_ | _) h
          · dsimp only [tgtAux, ΨAux, halfSel, halfNormed, halfSpace]
            have hgt : ¬ (t : ℝ) ≤ 1 / 2 := of_decide_eq_false h
            simp only [hgt, ↓reduceIte]
            refine (floerTargetModel_rel_cast (hinc_gt t hgt).symm HEq.rfl).mpr ?_
            have h1 := F₁.tgt_rep 1 w η hη'
            let w' : m'.Y := exit₁'.symm w
            obtain ⟨η', hη'm⟩ := m'.tgt.isRealization.exists_rep w'
            have h1' : (F₁.tgt 1).rel (F₁.Ψ 1 w) η' := by
              have := F₁.exit_rep' w' η' hη'm
              rwa [exit₁'.apply_symm_apply] at this
            have hae := targetModel_rel_ae_eq (F₁.tgt 1) h1 h1'
            have h20 : (F₂.tgt 0).rel (F₂.Ψ 0 (eY.symm w)) η' := by
              have := F₂.exit_rep w' η' hη'm
              have hey : exit₂ w' = eY.symm w := by
                simp only [w', eY, ContinuousLinearEquiv.symm_trans_apply,
                  ContinuousLinearEquiv.symm_symm]
              rwa [hey] at this
            have h2t := F₂.tgt_rep (clampRight t) (eY.symm w) η' h20
            refine targetModel_rel_of_ae (F₂.tgt (clampRight t)) h2t ?_
            filter_upwards [hae] with y hy
            ext v
            change F₂.tgtTransport (clampRight t) y (η' y v) =
              F₂.tgtTransport (clampRight t) y (F₁.tgtTransport 1 y (η y v))
            have hyv : F₁.tgtTransport 1 y (η y v) = η' y v := congrArg (fun L => L v) hy
            rw [hyv]
          · dsimp only [tgtAux, ΨAux, halfSel, halfNormed, halfSpace]
            have hle : (t : ℝ) ≤ 1 / 2 := of_decide_eq_true h
            simp only [hle, ↓reduceIte]
            exact (floerTargetModel_rel_cast (hinc_le t hle).symm HEq.rfl).mpr
              (F₁.tgt_rep (clampLeft t) w η hη')
        exact haux (half t) rfl
      entry_rep := fun w ξ hξ => by
        have haux0 : ∀ (b : Bool) (h : half 0 = b),
            letI := halfNormed b (F₁.normedWs (clampLeft 0)) (F₂.normedWs (clampRight 0))
            letI := halfSpace b (F₁.normedWs (clampLeft 0)) (F₂.normedWs (clampRight 0))
              (F₁.spaceWs (clampLeft 0)) (F₂.spaceWs (clampRight 0))
            (srcAux 0 b h).rel (ΦAux 0 b (entry₁ w)) ξ := by
          rintro (_ | _) h
          · exact False.elim (by simp [half_zero] at h)
          · dsimp only [srcAux, ΦAux, halfSel, halfNormed, halfSpace]
            refine (floerSourceModel_rel_cast (hinc_le 0 (of_decide_eq_true h)).symm HEq.rfl).mpr ?_
            have hcl : clampLeft 0 = 0 := clampLeft_zero
            generalize ht0 : clampLeft 0 = t₀ at hcl ⊢
            subst hcl
            exact F₁.entry_rep w ξ hξ
        exact haux0 (half 0) rfl
      exit_rep := fun w η hη => by
        have haux0 : ∀ (b : Bool) (h : half 0 = b),
            letI := halfNormed b (F₁.normedYs (clampLeft 0)) (F₂.normedYs (clampRight 0))
            letI := halfSpace b (F₁.normedYs (clampLeft 0)) (F₂.normedYs (clampRight 0))
              (F₁.spaceYs (clampLeft 0)) (F₂.spaceYs (clampRight 0))
            (tgtAux 0 b h).rel (ΨAux 0 b (exit₁ w)) η := by
          rintro (_ | _) h
          · exact False.elim (by simp [half_zero] at h)
          · dsimp only [tgtAux, ΨAux, halfSel, halfNormed, halfSpace]
            refine (floerTargetModel_rel_cast (hinc_le 0 (of_decide_eq_true h)).symm HEq.rfl).mpr ?_
            have hcl : clampLeft 0 = 0 := clampLeft_zero
            generalize ht0 : clampLeft 0 = t₀ at hcl ⊢
            subst hcl
            exact F₁.exit_rep w η hη
        exact haux0 (half 0) rfl
      entry_rep' := fun w ξ hξ => by
        have haux1 : ∀ (b : Bool) (h : half 1 = b),
            letI := halfNormed b (F₁.normedWs (clampLeft 1)) (F₂.normedWs (clampRight 1))
            letI := halfSpace b (F₁.normedWs (clampLeft 1)) (F₂.normedWs (clampRight 1))
              (F₁.spaceWs (clampLeft 1)) (F₂.spaceWs (clampRight 1))
            (srcAux 1 b h).rel (ΦAux 1 b ((entry₂'.trans eW) w)) ξ := by
          rintro (_ | _) h
          · dsimp only [srcAux, ΦAux, halfSel, halfNormed, halfSpace]
            refine (floerSourceModel_rel_cast (hinc_gt 1 (of_decide_eq_false h)).symm HEq.rfl).mpr ?_
            have hcr : clampRight 1 = 1 := clampRight_one
            generalize ht1 : clampRight 1 = t₁ at hcr ⊢
            subst hcr
            have hew : (id (eW.symm.trans (F₂.Φ 1))) ((entry₂'.trans eW) w) = F₂.Φ 1 (entry₂' w) := by
              simp only [id_eq, ContinuousLinearEquiv.trans_apply, eW.symm_apply_apply]
            rw [hew]
            exact F₂.entry_rep' w ξ hξ
          · exact False.elim (by simp [half_one] at h)
        exact haux1 (half 1) rfl
      exit_rep' := fun w η hη => by
        have haux1 : ∀ (b : Bool) (h : half 1 = b),
            letI := halfNormed b (F₁.normedYs (clampLeft 1)) (F₂.normedYs (clampRight 1))
            letI := halfSpace b (F₁.normedYs (clampLeft 1)) (F₂.normedYs (clampRight 1))
              (F₁.spaceYs (clampLeft 1)) (F₂.spaceYs (clampRight 1))
            (tgtAux 1 b h).rel (ΨAux 1 b ((exit₂'.trans eY) w)) η := by
          rintro (_ | _) h
          · dsimp only [tgtAux, ΨAux, halfSel, halfNormed, halfSpace]
            refine (floerTargetModel_rel_cast (hinc_gt 1 (of_decide_eq_false h)).symm HEq.rfl).mpr ?_
            have hcr : clampRight 1 = 1 := clampRight_one
            generalize ht1 : clampRight 1 = t₁ at hcr ⊢
            subst hcr
            have hey : (id (eY.symm.trans (F₂.Ψ 1))) ((exit₂'.trans eY) w) = F₂.Ψ 1 (exit₂' w) := by
              simp only [id_eq, ContinuousLinearEquiv.trans_apply, eY.symm_apply_apply]
            rw [hey]
            exact F₂.exit_rep' w η hη
          · exact False.elim (by simp [half_one] at h)
        exact haux1 (half 1) rfl
      path_eq := fun t => by
        have haux : ∀ (b : Bool) (h : half t = b),
            letI := halfNormed b (F₁.normedWs (clampLeft t)) (F₂.normedWs (clampRight t))
            letI := halfSpace b (F₁.normedWs (clampLeft t)) (F₂.normedWs (clampRight t))
              (F₁.spaceWs (clampLeft t)) (F₂.spaceWs (clampRight t))
            letI := halfNormed b (F₁.normedYs (clampLeft t)) (F₂.normedYs (clampRight t))
            letI := halfSpace b (F₁.normedYs (clampLeft t)) (F₂.normedYs (clampRight t))
              (F₁.spaceYs (clampLeft t)) (F₂.spaceYs (clampRight t))
            (if (t : ℝ) ≤ 1 / 2 then P₁ (clampLeft t)
              else conjugated (P₂ (clampRight t)) eW eY) =
              conjugated (opAux t b) (ΦAux t b).symm (ΨAux t b).symm := by
          rintro (_ | _) h
          · dsimp only [opAux, ΦAux, ΨAux, halfSel, halfNormed, halfSpace]
            have hgt : ¬ (t : ℝ) ≤ 1 / 2 := of_decide_eq_false h
            simp only [hgt, ↓reduceIte]
            rw [F₂.path_eq (clampRight t)]
            ext w
            rfl
          · dsimp only [opAux, ΦAux, ΨAux, halfSel, halfNormed, halfSpace]
            have hle : (t : ℝ) ≤ 1 / 2 := of_decide_eq_true h
            simp only [hle, ↓reduceIte]
            exact F₁.path_eq (clampLeft t)
        exact haux (half t) rfl }

end FamilyOperations

end ImplicitAtlas.Impl.Full.XP.Completion.FredholmAnalysis.HoferLocal.Coherence
end
