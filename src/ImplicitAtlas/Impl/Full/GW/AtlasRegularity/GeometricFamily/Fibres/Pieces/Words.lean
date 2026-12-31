import ImplicitAtlas.Specs.Full.GW.AtlasFamilyFibresPieces
import ImplicitAtlas.Impl.Full.AN.WeightedSobolev.Basic
import ImplicitAtlas.Specs.Full.EL.SobolevLegality

noncomputable section
open scoped Manifold ContDiff ENNReal
open ImplicitAtlas.Full ImplicitAtlas.Full.GW ImplicitAtlas.Full.GW.Vertical
open ImplicitAtlas.Full.GW.AtlasRegularityStages ImplicitAtlas.Full.GW.AtlasFamily
open ImplicitAtlas.Full.GW.AtlasFamilyFibresSpaces ImplicitAtlas.Full.GW.AtlasFamilyFibresPieces
open Set Topology Filter MeasureTheory AN EL DM

namespace ImplicitAtlas.Impl.Full.GW.AtlasRegularity.GeometricFamily.Fibres.Pieces
set_option maxHeartbeats 1600000
set_option maxRecDepth 3000


-- The three scalar operations follow EL/SobolevChartBanach/JetAlgebra.
private theorem directionTest {U : Set PlaneCoord} {φ : PlaneCoord → ℝ}
    (hφ : IsChartTestFunction U φ) (v : PlaneCoord) :
    IsChartTestFunction U (fun x => fderiv ℝ φ x v) := by
  have hs : tsupport (fun x => fderiv ℝ φ x v) ⊆ tsupport φ := by
    apply closure_minimal _ isClosed_closure
    intro x hx
    apply support_fderiv_subset ℝ
    intro hzero
    exact hx (by simp [hzero])
  refine ⟨?_, hφ.2.1.of_isClosed_subset isClosed_closure hs, hs.trans hφ.2.2⟩
  intro m
  have hd : ContDiff ℝ m (fderiv ℝ φ) := by
    exact (hφ.1 (m + 1)).fderiv_right (by exact_mod_cast le_rfl)
  exact hd.clm_apply contDiff_const

private theorem weakZero (U : Set PlaneCoord) (v : PlaneCoord) :
    chartWeakDeriv U v (fun _ => 0) (fun _ => 0) := by
  have hz : LocallyIntegrableOn (fun _ : PlaneCoord => (0 : ℝ)) U volume := by
    intro x hx
    exact ⟨Set.univ, Filter.univ_mem, integrable_zero PlaneCoord ℝ (volume.restrict Set.univ)⟩
  exact ⟨hz, hz, fun φ _ => by simp⟩

private theorem weakAdd {U : Set PlaneCoord} (hU : IsOpen U) {v : PlaneCoord}
    {f g F G : PlaneCoord → ℝ} (hf : chartWeakDeriv U v f F)
    (hg : chartWeakDeriv U v g G) :
    chartWeakDeriv U v (fun x => f x + g x) (fun x => F x + G x) := by
  refine ⟨hf.1.add hg.1, hf.2.1.add hg.2.1, ?_⟩
  intro φ hφ
  have hd := directionTest hφ v
  simp only [add_mul]
  rw [integral_add (hd.integrableOn_mul hU hf.1) (hd.integrableOn_mul hU hg.1),
    integral_add (hφ.integrableOn_mul hU hf.2.1) (hφ.integrableOn_mul hU hg.2.1),
    hf.2.2 φ hφ, hg.2.2 φ hφ, neg_add]

private theorem weakSmul {U : Set PlaneCoord} {v : PlaneCoord} (c : ℝ)
    {f F : PlaneCoord → ℝ} (hf : chartWeakDeriv U v f F) :
    chartWeakDeriv U v (fun x => c * f x) (fun x => c * F x) := by
  have scale {g : PlaneCoord → ℝ} (hg : LocallyIntegrableOn g U volume) :
      LocallyIntegrableOn (fun x => c * g x) U volume := by
    intro x hx
    obtain ⟨s, hs, hi⟩ := hg x hx
    exact ⟨s, hs, hi.const_mul c⟩
  refine ⟨scale hf.1, scale hf.2.1, ?_⟩
  intro φ hφ
  simp only [mul_assoc, integral_mul_left, hf.2.2 φ hφ, mul_neg]

variable {ι : Type} [Fintype ι] {U : Set PlaneCoord} {k : ℕ}
abbrev Raw (ι : Type) := PlaneCoord → ι → ℝ
abbrev Jets (ι : Type) := List (Fin 2) → Raw ι

variable {f g F G : Raw ι} {J K : Jets ι}

lemma derive_iff {d : Fin 2} :
    chartWeakCovDeriv U 0 d f g ↔ chartWeakDerivVec U (planeDir d) f g := by
  constructor
  · rintro ⟨h, hh, he⟩
    simp only [Pi.zero_apply, Matrix.zero_mulVec, add_zero] at he
    intro i
    have he' : (fun x => h x i) =ᵐ[volume.restrict U] (fun x => g x i) :=
      he.symm.fun_comp (fun v => v i)
    refine ⟨(hh i).1, ?_, ?_⟩
    · intro x hx
      obtain ⟨s, hs, hi⟩ := (hh i).2.1 x hx
      refine ⟨s ∩ U, inter_mem hs self_mem_nhdsWithin, ?_⟩
      exact (hi.mono_set inter_subset_left).congr
        (he'.filter_mono (ae_mono (Measure.restrict_mono inter_subset_right le_rfl)))
    · intro φ hφ
      rw [(hh i).2.2 φ hφ]
      congr 1
      exact integral_congr_ae (he'.mul EventuallyEq.rfl)
  · intro h
    exact ⟨g, h, by simp⟩

lemma wordZero (U : Set PlaneCoord) (w : List (Fin 2)) :
    chartWeakCovWord U (0 : PlaneCoord → Fin 2 → Matrix ι ι ℝ) w 0 0 := by
  induction w with
  | nil => exact EventuallyEq.rfl
  | cons d w ih => exact ⟨0, ih, derive_iff.mpr (fun _ => weakZero U _)⟩

lemma wordAdd (ho : IsOpen U) (w : List (Fin 2))
    (hf : chartWeakCovWord U 0 w f F) (hg : chartWeakCovWord U 0 w g G) :
    chartWeakCovWord U 0 w (f + g) (F + G) := by
  induction w generalizing F G with
  | nil =>
    change f =ᵐ[volume.restrict U] F at hf
    change g =ᵐ[volume.restrict U] G at hg
    exact hf.add hg
  | cons d w ih =>
    obtain ⟨a, ha, hda⟩ := hf
    obtain ⟨b, hb, hdb⟩ := hg
    exact ⟨a+b, ih ha hb, derive_iff.mpr (fun i =>
      weakAdd ho (derive_iff.mp hda i) (derive_iff.mp hdb i))⟩

lemma wordScale (c : ℝ) (w : List (Fin 2)) (hf : chartWeakCovWord U 0 w f F) :
    chartWeakCovWord U 0 w (c • f) (c • F) := by
  induction w generalizing F with
  | nil =>
    change f =ᵐ[volume.restrict U] F at hf
    exact hf.const_smul c
  | cons d w ih =>
    obtain ⟨a, ha, hda⟩ := hf
    exact ⟨c • a, ih ha, derive_iff.mpr (fun i => weakSmul c (derive_iff.mp hda i))⟩

lemma wordUnique (ho : IsOpen U) (w : List (Fin 2))
    (hf : chartWeakCovWord U 0 w f F) (hg : chartWeakCovWord U 0 w f G) :
    F =ᵐ[volume.restrict U] G := by
  induction w generalizing F G with
  | nil =>
    change f =ᵐ[volume.restrict U] F at hf
    exact hf.symm.trans hg
  | cons d w ih =>
    obtain ⟨a, ha, hda⟩ := hf
    obtain ⟨b, hb, hdb⟩ := hg
    have he : ∀ᵐ x ∂volume.restrict U, ∀ i, F x i = G x i := by
      rw [ae_all_iff]
      intro i
      exact weakFirstUnique_ae U ho _ _ _ _ _ ((ih ha hb).fun_comp (fun v => v i))
        (derive_iff.mp hda i) (derive_iff.mp hdb i)
    filter_upwards [he] with _ hx using funext hx

lemma wordMeas (hf : ContinuousOn f U) (ho : IsOpen U) (w : List (Fin 2))
    (h : chartWeakCovWord U 0 w f F) (i : ι) :
    AEStronglyMeasurable (fun x => F x i) (volume.restrict U) := by
  cases w with
  | nil =>
    change f =ᵐ[volume.restrict U] F at h
    exact ((continuous_apply i).comp_continuousOn hf).aestronglyMeasurable
      ho.measurableSet |>.congr (h.fun_comp (fun v => v i))
  | cons d w =>
    obtain ⟨a, _, ha⟩ := h
    exact (derive_iff.mp ha i).2.1.aestronglyMeasurable

/-- The period has closed seams, which have zero area. -/
lemma levelNull (c : ℝ) : volume {y : PlaneCoord | y 1 = c} = 0 := by
  have ht : {y : PlaneCoord | y 1 = c} =
      (fun y : PlaneCoord => y + (WithLp.equiv 2 (Fin 2 → ℝ)).symm ![0, -c]) ⁻¹'
        (LinearMap.ker (EuclideanSpace.proj (1 : Fin 2) : PlaneCoord →L[ℝ] ℝ).toLinearMap :
          Set PlaneCoord) := by
    ext y; simp [add_neg_eq_zero]
  rw [ht, measure_preimage_add_right]
  refine Measure.addHaar_submodule volume _ fun htop => ?_
  have hm : planeDir 1 ∈
      LinearMap.ker (EuclideanSpace.proj (1 : Fin 2) : PlaneCoord →L[ℝ] ℝ).toLinearMap := by
    rw [htop]; trivial
  simp [planeDir] at hm

lemma periodLE (r : CylinderRegion) :
    volume.restrict r.period ≤ volume.restrict r.strip := by
  apply Measure.restrict_mono_ae
  cases r with
  | positive a =>
    filter_upwards [compl_mem_ae_iff.mpr (levelNull a)] with _ h hp
    exact lt_of_le_of_ne hp.2.2 (Ne.symm h)
  | negative b =>
    filter_upwards [compl_mem_ae_iff.mpr (levelNull b)] with _ h hp
    exact lt_of_le_of_ne hp.2.2 h
  | finite a b =>
    filter_upwards [compl_mem_ae_iff.mpr (levelNull a),
      compl_mem_ae_iff.mpr (levelNull b)] with _ ha hb hp
    exact ⟨lt_of_le_of_ne hp.2.2.1 (Ne.symm ha), lt_of_le_of_ne hp.2.2.2 hb⟩

lemma measurablePiLp {α : Type} [Fintype α] {E : α → Type}
    [∀ i, NormedAddCommGroup (E i)] [∀ i, SecondCountableTopology (E i)]
    [∀ i, MeasurableSpace (E i)] [∀ i, BorelSpace (E i)]
    {μ : Measure PlaneCoord} {v : PlaneCoord → PiLp 2 E}
    (h : ∀ i, AEStronglyMeasurable (fun x => v x i) μ) :
    AEStronglyMeasurable v μ := by
  let u : PlaneCoord → ∀ i, E i := fun x i => (h i).mk _ x
  have hu : Measurable u := measurable_pi_lambda _ (fun i => (h i).stronglyMeasurable_mk.measurable)
  refine ((PiLp.continuous_equiv_symm 2 E).comp_aestronglyMeasurable
    hu.aestronglyMeasurable).congr ?_
  have hm : ∀ᵐ x ∂μ, ∀ i, v x i = u x i := ae_all_iff.mpr fun i => (h i).ae_eq_mk
  filter_upwards [hm] with _ hx using PiLp.ext (fun i => (hx i).symm)

end ImplicitAtlas.Impl.Full.GW.AtlasRegularity.GeometricFamily.Fibres.Pieces
