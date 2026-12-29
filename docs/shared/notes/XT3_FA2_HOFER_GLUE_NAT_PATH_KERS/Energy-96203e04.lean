import ImplicitAtlas.Impl.Full.XP.Completion.FredholmAnalysis.HoferGluing.Naturality.PathDeform.Family.Kers.Local.OrthoFamily
import ImplicitAtlas.Impl.Full.XP.Completion.FredholmAnalysis.HoferGluing.Naturality.PathDeform.Family.Kers.Metric
noncomputable section
set_option maxHeartbeats 2400000
set_option synthInstance.maxHeartbeats 100000
namespace ImplicitAtlas.Impl.Full.XP.Completion.FredholmAnalysis.HoferGluing.Naturality.PathDeform.Family.Kers

open Set Filter Topology MeasureTheory
open ImplicitAtlas.Full.EL ImplicitAtlas.Full.EL.FamilyDet ImplicitAtlas.Full.AN
open ImplicitAtlas.Impl.Full.XP.Completion.FredholmAnalysis
open ImplicitAtlas.Impl.Full.XP.Completion.FredholmAnalysis.FloerModels
open ImplicitAtlas.Impl.Full.XP.Completion.FredholmAnalysis.HoferLocal.PathIndependence.UnitaryLoop.UnitaryReplacement.SameStage
open ImplicitAtlas.Impl.Full.XP.TerminalAnalysis.RecoveredFredholm.FloerConnectionSection.Model
open ImplicitAtlas.Impl.Full.XP.Completion.FredholmAnalysis.HoferLocal.Coherence
open scoped Manifold

open ImplicitAtlas.Impl.Full.XP.TerminalAnalysis.RecoveredFredholm.FloerEndMap

attribute [local instance] FloerDataFamily.normedWs FloerDataFamily.spaceWs
  FloerDataFamily.normedYs FloerDataFamily.spaceYs
variable {T : FloerTarget} {p q : FloerEnd T} {k : ℕ} {δ : ℝ}
  {m n : FloerModelledDatum T p q k δ} {t : FloerTransport m n}

open ImplicitAtlas.Impl.Full.XP.Completion.FredholmAnalysis.HoferGluing
open ImplicitAtlas.Impl.Full.XP.Completion.FredholmAnalysis.HoferGluing.Associativity.TripleLinear
open ImplicitAtlas.Impl.Full.XP.TerminalAnalysis.RecoveredFredholm.DeterminantFamily.Correction
open ImplicitAtlas.Impl.Full.XP.Completion.FredholmAnalysis.FloerLinearization.Index

open ImplicitAtlas.Impl.Full.XP.Completion.FredholmAnalysis.HoferGluing.Naturality.PathDeform.Family.L3
open ImplicitAtlas.Full.EL.FloerGluingAssoc
open ImplicitAtlas.Impl.Full.XP.Completion.FredholmAnalysis.HoferGluing.Preglue
open ImplicitAtlas.Impl.Full.XP.Completion.FredholmAnalysis.HoferGluing.ChoiceIndep.Neck
  (floerMetric_nonneg' floerMetric_add_sq_le)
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

variable (D : FloerModelledDatum T p q k δ)

def density (ξ : PlaneCoord → T.E) (y : PlaneCoord) : ℝ :=
  D.stage.includeData.1.raw.floerMetric (y 1) (floerPoint D.stage.map y) (ξ y) (ξ y)

def energy (u : D.W) := l2InnerVal D u u

theorem energy_nonneg (u : D.W) : 0 ≤ energy D u :=
  l2Inner_nonneg D ⟨u,Submodule.mem_top⟩

theorem energy_zero_iff (u : D.W) : energy D u = 0 ↔ u = 0 := by
  change l2Inner D ⟨u,Submodule.mem_top⟩ ⟨u,Submodule.mem_top⟩ = 0 ↔ u = 0
  rw [l2Inner_pos]
  exact ⟨fun h => congrArg Subtype.val h,fun h => Subtype.ext h⟩

theorem energy_cont (hpre : FloerGluingPreglue)
    {R : ℕ} (hR : D.R ≤ R) (hsm : IsSmoothEndConstantAt D R) :
    Continuous (energy D) := by
  obtain ⟨C⟩ := hpre.2 D
  let P := mkAdaptedPiece D C R hR hsm (D.src.choice.tube true) (D.src.choice.tube false)
  obtain ⟨B,hB,_,_⟩ := exists_piece_l2Inner_clm P
  have he : energy D = fun u => B (P.eW u) (P.eW u) := by
    ext u
    obtain ⟨ξ,hξ⟩ := D.src.isRealization.exists_rep u
    have h := P.eW_comp _ _ hξ
    exact (l2InnerVal_eq _ _ _ _ _ hξ hξ).trans (hB _ _ _ _ h h).2.symm
  rw [he]
  exact (B.continuous.comp P.eW.continuous).clm_apply P.eW.continuous

def far (L : ℝ) := {y : PlaneCoord | L ≤ |y 1|}

theorem far_meas (L : ℝ) : MeasurableSet (far L) :=
  (isClosed_le continuous_const (continuous_apply (1 : Fin 2)).abs).measurableSet

def tail (L : ℝ) (u : D.W) : ℝ :=
  let ξ := Classical.choose (D.src.isRealization.exists_rep u)
  ∫ y in fundStrip, (far L).indicator (density D ξ) y

theorem tail_eq (L : ℝ) {u : D.W} {ξ : PlaneCoord → T.E} (hξ : D.src.rel u ξ) :
    tail D L u = ∫ y in fundStrip, (far L).indicator (density D ξ) y := by
  have hae := sourceModel_rel_ae_eq D.src
    (Classical.choose_spec (D.src.isRealization.exists_rep u)) hξ
  refine integral_congr_ae ?_
  filter_upwards [ae_restrict_of_ae hae] with y hy
  by_cases hf : y ∈ far L <;> simp only [Set.indicator,hf,density,hy,↓reduceIte]

theorem rel_diff {u v : D.W} {ξ ζ : PlaneCoord → T.E}
    (hu : D.src.rel u ξ) (hv : D.src.rel v ζ) :
    D.src.rel (u-v) (ξ-ζ) := by
  simpa only [neg_one_smul,sub_eq_add_neg] using D.src.isRealization.rel_add _ _ _ _ hu
    (D.src.isRealization.rel_smul (-1) _ _ hv)

theorem tail_fixed (u : D.W) : Tendsto (fun L => tail D L u) atTop (𝓝 0) := by
  obtain ⟨ξ,hξ⟩ := D.src.isRealization.exists_rep u
  have hf : IntegrableOn (density D ξ) fundStrip volume := floerMetric_integrableOn D _ _ _ _ hξ hξ
  simp_rw [tail_eq D _ hξ]
  rw [show (0 : ℝ) = ∫ _ in fundStrip, (0 : ℝ) by simp]
  refine tendsto_integral_filter_of_dominated_convergence (fun y => ‖density D ξ y‖) ?_ ?_ hf.norm ?_
  · exact Eventually.of_forall fun L => hf.aestronglyMeasurable.indicator (far_meas L)
  · refine Eventually.of_forall fun L => Eventually.of_forall fun y => ?_
    by_cases h : y ∈ far L <;> simp [h]
  · refine Eventually.of_forall fun y => ?_
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [eventually_gt_atTop |y 1|] with L hL
    exact (Set.indicator_of_not_mem (show y ∉ far L from not_le.mpr hL) _).symm

theorem density_nonneg (ξ : PlaneCoord → T.E) (y : PlaneCoord) :
    0 ≤ density D ξ y := floerMetric_nonneg' _ _ _ _

theorem tail_bound (L : ℝ) (u v : D.W) :
    0 ≤ tail D L u ∧ tail D L u ≤ 2 * (energy D (u-v) + tail D L v) := by
  obtain ⟨ξ,hξ⟩ := D.src.isRealization.exists_rep u
  obtain ⟨ζ,hζ⟩ := D.src.isRealization.exists_rep v
  have he := rel_diff D hξ hζ
  have hi {x : D.W} {α : PlaneCoord → T.E} (h : D.src.rel x α) :
      Integrable (density D α) (volume.restrict fundStrip) := floerMetric_integrableOn _ _ _ _ _ h h
  rw [tail_eq D L hξ,tail_eq D L hζ,show energy D (u-v) = ∫ y in fundStrip,
    density D (ξ-ζ) y from l2InnerVal_eq _ _ _ _ _ he he]
  rw [← integral_add (hi he) ((hi hζ).indicator (far_meas L)),← integral_mul_left]
  refine ⟨integral_nonneg (Set.indicator_nonneg (fun y _ => density_nonneg D ξ y)),
    integral_mono ((hi hξ).indicator (far_meas L))
      (((hi he).add ((hi hζ).indicator (far_meas L))).const_mul 2) ?_⟩
  intro y
  simp only [Pi.add_apply]
  by_cases h : y ∈ far L
  · rw [Set.indicator_of_mem h, Set.indicator_of_mem h]
    have hh := floerMetric_add_sq_le D.stage.includeData.1.raw (y 1)
      (floerPoint D.stage.map y) ((ξ-ζ) y) (ζ y)
    rw [Pi.sub_apply,sub_add_cancel] at hh
    unfold density
    rw [Pi.sub_apply]
    linarith
  · simp only [Set.indicator_of_not_mem h,add_zero]
    exact mul_nonneg (by norm_num) (density_nonneg D _ _)

theorem tail_varying (h : Continuous (energy D)) {x : D.W} {u : ℕ → D.W} {L : ℕ → ℝ}
    (hu : Tendsto u atTop (𝓝 x)) (hL : Tendsto L atTop atTop) :
    Tendsto (fun n => tail D (L n) (u n)) atTop (𝓝 0) := by
  have ht := (((h.tendsto _).comp (hu.sub_const x)).add ((tail_fixed D x).comp hL)).const_mul 2
  rw [sub_self,(energy_zero_iff D 0).mpr rfl,zero_add,mul_zero] at ht
  exact squeeze_zero (fun n => (tail_bound D (L n) (u n) x).1)
    (fun n => (tail_bound D (L n) (u n) x).2) ht

end ImplicitAtlas.Impl.Full.XP.Completion.FredholmAnalysis.HoferGluing.Naturality.PathDeform.Family.Kers
end
