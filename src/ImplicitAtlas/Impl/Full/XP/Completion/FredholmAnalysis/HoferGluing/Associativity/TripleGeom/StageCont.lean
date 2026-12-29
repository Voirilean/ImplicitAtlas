import ImplicitAtlas.Impl.Full.XP.Completion.FredholmAnalysis.HoferGluing.Associativity.TripleGeom.Centers
import ImplicitAtlas.Impl.Full.XP.Completion.FredholmAnalysis.FloerLinearization.Index.SmoothHomotopy

/-!
# Joint smoothness and stage-topology continuity of `tripleStage`

Proves:
1. `tripleMap_joint_contMDiff` and `tripleJ_joint_contMDiff`: joint `ContMDiff ∞` regularity of
   the triple-glued maps and almost complex structures in `(τ, y)` / `(τ, s, v)`.
2. `continuous_tripleStage`: continuity of `τ ↦ tripleStage D (tripleCenter τ)` into
   `FloerStage.standard T p s k δ R_big`.
-/

noncomputable section

set_option autoImplicit false
set_option maxHeartbeats 800000

namespace ImplicitAtlas.Impl.Full.XP.Completion.FredholmAnalysis.HoferGluing.Associativity.TripleGeom

open Filter Topology Set MeasureTheory Metric
open ImplicitAtlas.Full.AN ImplicitAtlas.Full.EL ImplicitAtlas.Full.EL.FloerGluingAssoc
open ImplicitAtlas.Impl.Full.XP.Completion.FredholmAnalysis
open scoped Manifold ContDiff unitInterval ENNReal

section JointSmooth

variable {T : FloerTarget} {p q r s : FloerEnd T} {k : ℕ} {δ : ℝ}

/-- Joint smoothness of `(τ, y) ↦ (tripleMap D (tripleCenter τ)).outward true y`. -/
theorem tripleMap_joint_contMDiff (D : SmoothTripleData T p q r s k δ) {L₁ L₂ L'₂ L'₁ : ℝ}
    (hL₁ : (D.R₀ : ℝ) + 4 ≤ L₁) (hL₂ : L₁ + (D.R₀ : ℝ) + 4 ≤ L₂)
    (hL'₂ : (D.R₀ : ℝ) + 4 ≤ L'₂) (hL'₁ : L'₂ + (D.R₀ : ℝ) + 4 ≤ L'₁) :
    letI := T.σ.manifold
    ContMDiff (𝓘(ℝ, ℝ).prod 𝓘(ℝ, PlaneCoord)) T.I ∞
      (fun z : ℝ × PlaneCoord =>
        (tripleMap D (tripleCenter L₁ L₂ L'₂ L'₁ z.1)
          (validTripleCenter_path hL₁ hL₂ hL'₂ hL'₁ z.1)).outward true z.2) := by
  letI := T.σ.manifold
  let c := tripleCenter L₁ L₂ L'₂ L'₁
  have hc := validTripleCenter_path hL₁ hL₂ hL'₂ hL'₁
  have mkShift : ∀ (f : ℝ → ℝ), ContDiff ℝ ∞ f →
      ContMDiff (𝓘(ℝ, ℝ).prod 𝓘(ℝ, PlaneCoord)) 𝓘(ℝ, PlaneCoord) ∞
        (fun z : ℝ × PlaneCoord => z.2 - !₂[0, f z.1]) := fun f hf => by
    refine contMDiff_snd.sub ?_
    have hvec : ContDiff ℝ ∞ (fun t : ℝ => (!₂[0, f t] : PlaneCoord)) := by
      have : (fun t : ℝ => (!₂[0, f t] : PlaneCoord)) = fun t => f t • planeDir 1 := by
        ext t i; fin_cases i <;> simp [planeDir]
      rw [this]; exact hf.smul contDiff_const
    exact hvec.contMDiff.comp contMDiff_fst
  have hcont_m12 : Continuous (fun z : ℝ × PlaneCoord => ((c z.1).1 + (c z.1).2.1) / 2) :=
    (((contDiff_tripleCenter_fst L₁ L₂ L'₂ L'₁).continuous.add
      (contDiff_tripleCenter_snd_fst L₁ L₂ L'₂ L'₁).continuous).div_const 2).comp continuous_fst
  have hcont_m23 : Continuous (fun z : ℝ × PlaneCoord => ((c z.1).2.1 + (c z.1).2.2) / 2) :=
    (((contDiff_tripleCenter_snd_fst L₁ L₂ L'₂ L'₁).continuous.add
      (contDiff_tripleCenter_snd_snd L₁ L₂ L'₂ L'₁).continuous).div_const 2).comp continuous_fst
  have hcont_y1 : Continuous (fun z : ℝ × PlaneCoord => z.2 1) :=
    (EuclideanSpace.proj (1 : Fin 2)).continuous.comp continuous_snd
  intro z₀
  by_cases h1 : ((c z₀.1).1 + (c z₀.1).2.1) / 2 - 2 < z₀.2 1
  · refine ((D.hSmooth₁.1.comp (mkShift _ (contDiff_tripleCenter_fst L₁ L₂ L'₂ L'₁))).contMDiffAt
      (x := z₀)).congr_of_eventuallyEq ?_
    have hopen : IsOpen {z : ℝ × PlaneCoord | ((c z.1).1 + (c z.1).2.1) / 2 - 2 < z.2 1} :=
      isOpen_lt (hcont_m12.sub continuous_const) hcont_y1
    filter_upwards [hopen.mem_nhds h1] with z hz
    change tripleU D (c z.1) ((z.2 0 : FloerTime), z.2 1) =
      D.m₁.stage.map.u ((((z.2 - !₂[0, (c z.1).1]) 0 : ℝ) : FloerTime), (z.2 - !₂[0, (c z.1).1]) 1)
    have h0 : (z.2 - !₂[0, (c z.1).1]) 0 = z.2 0 := by simp
    have h1' : (z.2 - !₂[0, (c z.1).1]) 1 = z.2 1 - (c z.1).1 := by simp
    rw [h0, h1', tripleU_eq_one D (hc z.1) _ hz]
  · by_cases h2 : ((c z₀.1).2.1 + (c z₀.1).2.2) / 2 - 2 < z₀.2 1
    · have hz2 : z₀.2 1 < ((c z₀.1).1 + (c z₀.1).2.1) / 2 + 2 := by linarith
      refine ((D.hSmooth₂.1.comp (mkShift _ (contDiff_tripleCenter_snd_fst L₁ L₂ L'₂ L'₁))).contMDiffAt
        (x := z₀)).congr_of_eventuallyEq ?_
      have hopen : IsOpen {z : ℝ × PlaneCoord |
          ((c z.1).2.1 + (c z.1).2.2) / 2 - 2 < z.2 1 ∧
          z.2 1 < ((c z.1).1 + (c z.1).2.1) / 2 + 2} :=
        (isOpen_lt (hcont_m23.sub continuous_const) hcont_y1).inter
          (isOpen_lt hcont_y1 (hcont_m12.add continuous_const))
      filter_upwards [hopen.mem_nhds ⟨h2, hz2⟩] with z hz
      change tripleU D (c z.1) ((z.2 0 : FloerTime), z.2 1) =
        D.m₂.stage.map.u ((((z.2 - !₂[0, (c z.1).2.1]) 0 : ℝ) : FloerTime),
          (z.2 - !₂[0, (c z.1).2.1]) 1)
      have h0 : (z.2 - !₂[0, (c z.1).2.1]) 0 = z.2 0 := by simp
      have h1' : (z.2 - !₂[0, (c z.1).2.1]) 1 = z.2 1 - (c z.1).2.1 := by simp
      rw [h0, h1', tripleU_eq_two D (hc z.1) _ hz.1 hz.2]
    · have hz3 : z₀.2 1 < ((c z₀.1).2.1 + (c z₀.1).2.2) / 2 + 2 := by linarith
      refine ((D.hSmooth₃.1.comp (mkShift _ (contDiff_tripleCenter_snd_snd L₁ L₂ L'₂ L'₁))).contMDiffAt
        (x := z₀)).congr_of_eventuallyEq ?_
      have hopen : IsOpen {z : ℝ × PlaneCoord | z.2 1 < ((c z.1).2.1 + (c z.1).2.2) / 2 + 2} :=
        isOpen_lt hcont_y1 (hcont_m23.add continuous_const)
      filter_upwards [hopen.mem_nhds hz3] with z hz
      change tripleU D (c z.1) ((z.2 0 : FloerTime), z.2 1) =
        D.m₃.stage.map.u ((((z.2 - !₂[0, (c z.1).2.2]) 0 : ℝ) : FloerTime),
          (z.2 - !₂[0, (c z.1).2.2]) 1)
      have h0 : (z.2 - !₂[0, (c z.1).2.2]) 0 = z.2 0 := by simp
      have h1' : (z.2 - !₂[0, (c z.1).2.2]) 1 = z.2 1 - (c z.1).2.2 := by simp
      rw [h0, h1', tripleU_eq_three D (hc z.1) _ hz]

/-- Joint smoothness of `(τ, s, v) ↦ (triplePath τ).J s v`. -/
theorem tripleJ_joint_contMDiff (D : SmoothTripleData T p q r s k δ) {L₁ L₂ L'₂ L'₁ : ℝ}
    (hL₁ : (D.R₀ : ℝ) + 4 ≤ L₁) (hL₂ : L₁ + (D.R₀ : ℝ) + 4 ≤ L₂)
    (hL'₂ : (D.R₀ : ℝ) + 4 ≤ L'₂) (hL'₁ : L'₂ + (D.R₀ : ℝ) + 4 ≤ L'₁) :
    letI := T.σ.manifold
    ContMDiff (𝓘(ℝ, ℝ).prod (𝓘(ℝ, ℝ).prod T.I.tangent)) T.I.tangent ∞
      (fun w : ℝ × (ℝ × TangentBundle T.I T.M) =>
        (⟨w.2.2.1, (tripleJ D (tripleCenter L₁ L₂ L'₂ L'₁ w.1) w.2.1).endo w.2.2.1 w.2.2.2⟩ :
          TangentBundle T.I T.M)) := by
  letI := T.σ.manifold
  let c := tripleCenter L₁ L₂ L'₂ L'₁
  have hc := validTripleCenter_path hL₁ hL₂ hL'₂ hL'₁
  have hcont_m12 : Continuous (fun w : ℝ × (ℝ × TangentBundle T.I T.M) => ((c w.1).1 + (c w.1).2.1) / 2) :=
    (((contDiff_tripleCenter_fst L₁ L₂ L'₂ L'₁).continuous.add
      (contDiff_tripleCenter_snd_fst L₁ L₂ L'₂ L'₁).continuous).div_const 2).comp continuous_fst
  have hcont_m23 : Continuous (fun w : ℝ × (ℝ × TangentBundle T.I T.M) => ((c w.1).2.1 + (c w.1).2.2) / 2) :=
    (((contDiff_tripleCenter_snd_fst L₁ L₂ L'₂ L'₁).continuous.add
      (contDiff_tripleCenter_snd_snd L₁ L₂ L'₂ L'₁).continuous).div_const 2).comp continuous_fst
  have hcont_s : Continuous (fun w : ℝ × (ℝ × TangentBundle T.I T.M) => w.2.1) :=
    continuous_fst.comp continuous_snd
  have mkShift : ∀ (f : ℝ → ℝ), ContDiff ℝ ∞ f →
      ContMDiff (𝓘(ℝ, ℝ).prod (𝓘(ℝ, ℝ).prod T.I.tangent)) (𝓘(ℝ, ℝ).prod T.I.tangent) ∞
        (fun w : ℝ × (ℝ × TangentBundle T.I T.M) => (w.2.1 - f w.1, w.2.2)) := fun f hf =>
    ((contMDiff_fst.comp contMDiff_snd).sub (hf.contMDiff.comp contMDiff_fst)).prod_mk
      (contMDiff_snd.comp contMDiff_snd)
  intro w₀
  by_cases h1 : ((c w₀.1).1 + (c w₀.1).2.1) / 2 - 2 < w₀.2.1
  · refine ((D.m₁.stage.path.smoothJ.comp
      (mkShift _ (contDiff_tripleCenter_fst L₁ L₂ L'₂ L'₁))).contMDiffAt (x := w₀)).congr_of_eventuallyEq ?_
    have hopen : IsOpen {w : ℝ × (ℝ × TangentBundle T.I T.M) |
        ((c w.1).1 + (c w.1).2.1) / 2 - 2 < w.2.1} :=
      isOpen_lt (hcont_m12.sub continuous_const) hcont_s
    filter_upwards [hopen.mem_nhds h1] with w hw
    dsimp only [Function.comp_apply]
    rw [tripleJ_eq_one D (hc w.1) hw]
  · by_cases h2 : ((c w₀.1).2.1 + (c w₀.1).2.2) / 2 - 2 < w₀.2.1
    · have hz2 : w₀.2.1 < ((c w₀.1).1 + (c w₀.1).2.1) / 2 + 2 := by linarith
      refine ((D.m₂.stage.path.smoothJ.comp
        (mkShift _ (contDiff_tripleCenter_snd_fst L₁ L₂ L'₂ L'₁))).contMDiffAt (x := w₀)).congr_of_eventuallyEq ?_
      have hopen : IsOpen {w : ℝ × (ℝ × TangentBundle T.I T.M) |
          ((c w.1).2.1 + (c w.1).2.2) / 2 - 2 < w.2.1 ∧
          w.2.1 < ((c w.1).1 + (c w.1).2.1) / 2 + 2} :=
        (isOpen_lt (hcont_m23.sub continuous_const) hcont_s).inter
          (isOpen_lt hcont_s (hcont_m12.add continuous_const))
      filter_upwards [hopen.mem_nhds ⟨h2, hz2⟩] with w hw
      dsimp only [Function.comp_apply]
      rw [tripleJ_eq_two D (hc w.1) hw.1 hw.2]
    · have hz3 : w₀.2.1 < ((c w₀.1).2.1 + (c w₀.1).2.2) / 2 + 2 := by linarith
      refine ((D.m₃.stage.path.smoothJ.comp
        (mkShift _ (contDiff_tripleCenter_snd_snd L₁ L₂ L'₂ L'₁))).contMDiffAt (x := w₀)).congr_of_eventuallyEq ?_
      have hopen : IsOpen {w : ℝ × (ℝ × TangentBundle T.I T.M) |
          w.2.1 < ((c w.1).2.1 + (c w.1).2.2) / 2 + 2} :=
        isOpen_lt hcont_s (hcont_m23.add continuous_const)
      filter_upwards [hopen.mem_nhds hz3] with w hw
      dsimp only [Function.comp_apply]
      rw [tripleJ_eq_three D (hc w.1) hw]

end JointSmooth

section PartialDerivCont

/-- `iteratedFDeriv ℝ j (fun y => f (τ, y)) y` equals the restriction of `iteratedFDeriv ℝ j f (τ, y)`
along `ContinuousLinearMap.inr ℝ ℝ E`. -/
private theorem iteratedFDeriv_snd_eq {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] {O : Set E} (hO : IsOpen O)
    {f : ℝ × E → F} (hf : ContDiffOn ℝ ∞ f (Set.univ ×ˢ O)) :
    ∀ (j : ℕ) (τ : ℝ) (y : E), y ∈ O →
      iteratedFDeriv ℝ j (fun y' => f (τ, y')) y =
        (iteratedFDeriv ℝ j f (τ, y)).compContinuousLinearMap
          (fun _ => ContinuousLinearMap.inr ℝ ℝ E) := by
  let inr : E →L[ℝ] ℝ × E := ContinuousLinearMap.inr ℝ ℝ E
  intro j
  induction j with
  | zero =>
    intro τ y _
    ext m
    simp [iteratedFDeriv_zero_apply]
  | succ j ih =>
    intro τ y hy
    let compMap : ContinuousMultilinearMap ℝ (fun _ : Fin j => ℝ × E) F →L[ℝ]
        ContinuousMultilinearMap ℝ (fun _ : Fin j => E) F :=
      LinearMap.mkContinuous
        { toFun := fun M => M.compContinuousLinearMap (fun _ => inr)
          map_add' := fun _ _ => by ext v; rfl
          map_smul' := fun _ _ => by ext v; rfl }
        (‖inr‖ ^ j)
        (fun M => by
          rw [mul_comm]
          simpa using ContinuousMultilinearMap.norm_compContinuousLinearMap_le M (fun _ => inr))
    have hev : iteratedFDeriv ℝ j (fun y' => f (τ, y')) =ᶠ[𝓝 y]
        fun y' => compMap (iteratedFDeriv ℝ j f (τ, y')) := by
      filter_upwards [hO.mem_nhds hy] with y' hy'
      exact ih τ y' hy'
    have hdiff_iter : DifferentiableAt ℝ (iteratedFDeriv ℝ j f) (τ, y) := by
      have hcd : ContDiffAt ℝ (j + 1 : ℕ) f (τ, y) :=
        (hf.contDiffAt ((isOpen_univ.prod hO).mem_nhds ⟨mem_univ _, hy⟩)).of_le
          (by exact_mod_cast le_top)
      exact (hcd.iteratedFDeriv_right (m := 1)
        (by exact_mod_cast (show 1 + j ≤ j + 1 by omega))).differentiableAt
        (by exact_mod_cast le_rfl)
    have hcomp_fderiv : HasFDerivAt (fun y' => compMap (iteratedFDeriv ℝ j f (τ, y')))
        (compMap.comp ((fderiv ℝ (iteratedFDeriv ℝ j f) (τ, y)).comp inr)) y :=
      compMap.hasFDerivAt.comp y (hdiff_iter.hasFDerivAt.comp y (hasFDerivAt_prod_mk_right τ y))
    ext m
    rw [iteratedFDeriv_succ_apply_left, hev.fderiv_eq, hcomp_fderiv.fderiv]
    simp only [ContinuousLinearMap.comp_apply, compMap, LinearMap.mkContinuous_apply,
      LinearMap.coe_mk, AddHom.coe_mk, ContinuousMultilinearMap.compContinuousLinearMap_apply]
    rw [iteratedFDeriv_succ_apply_left]
    rfl

/-- Joint continuity of partial `j`-th iterated Fréchet derivative on `ℝ × O`. -/
private theorem continuousOn_iteratedFDeriv_snd {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] {O : Set E} (hO : IsOpen O)
    {f : ℝ × E → F} (hf : ContDiffOn ℝ ∞ f (Set.univ ×ˢ O)) (j : ℕ) :
    ContinuousOn (fun z : ℝ × E => iteratedFDeriv ℝ j (fun y => f (z.1, y)) z.2)
      (Set.univ ×ˢ O) := by
  let inr : E →L[ℝ] ℝ × E := ContinuousLinearMap.inr ℝ ℝ E
  let compMap : ContinuousMultilinearMap ℝ (fun _ : Fin j => ℝ × E) F →L[ℝ]
      ContinuousMultilinearMap ℝ (fun _ : Fin j => E) F :=
    LinearMap.mkContinuous
      { toFun := fun M => M.compContinuousLinearMap (fun _ => inr)
        map_add' := fun _ _ => by ext v; rfl
        map_smul' := fun _ _ => by ext v; rfl }
      (‖inr‖ ^ j)
      (fun M => by
        rw [mul_comm]
        simpa using ContinuousMultilinearMap.norm_compContinuousLinearMap_le M (fun _ => inr))
  have hcont_within : ContinuousOn (iteratedFDerivWithin ℝ j f (Set.univ ×ˢ O)) (Set.univ ×ˢ O) :=
    hf.continuousOn_iteratedFDerivWithin (by exact_mod_cast le_top) (isOpen_univ.prod hO).uniqueDiffOn
  have hcont_f : ContinuousOn (iteratedFDeriv ℝ j f) (Set.univ ×ˢ O) :=
    hcont_within.congr fun z hz => (iteratedFDerivWithin_of_isOpen j (isOpen_univ.prod hO) hz).symm
  exact (compMap.continuous.comp_continuousOn hcont_f).congr fun z hz =>
    iteratedFDeriv_snd_eq hO hf j z.1 z.2 hz.2

/-- Openness of compact-open `< ε` preimages for a continuous parameter family. -/
private theorem isOpen_compact_lt {E : Type*} [TopologicalSpace E] {O : Set E} (hO : IsOpen O)
    {φ : ℝ × E → ℝ} (hφ : ContinuousOn φ ((Set.univ : Set ℝ) ×ˢ O))
    {K : Set E} (hK : IsCompact K) (hKO : K ⊆ O) {ε : ℝ} :
    IsOpen {τ : ℝ | ∀ y ∈ K, φ (τ, y) < ε} := by
  have heq : {z : ℝ × E | z.2 ∈ O ∧ φ z < ε} =
      ((Set.univ : Set ℝ) ×ˢ O) ∩ φ ⁻¹' Set.Iio ε := by
    ext z
    simp only [Set.mem_setOf_eq, Set.mem_inter_iff, Set.mem_prod, Set.mem_univ, true_and,
      Set.mem_preimage, Set.mem_Iio]
  have hopen_prod : IsOpen {z : ℝ × E | z.2 ∈ O ∧ φ z < ε} := by
    rw [heq]
    exact hφ.isOpen_inter_preimage (isOpen_univ.prod hO) (isOpen_Iio (a := ε))
  rw [isOpen_iff_mem_nhds]
  intro τ₀ hτ₀
  have hsub : ({τ₀} : Set ℝ) ×ˢ K ⊆ {z : ℝ × E | z.2 ∈ O ∧ φ z < ε} := by
    rintro ⟨τ, y⟩ ⟨hτ, hy⟩
    rw [Set.mem_singleton_iff] at hτ
    subst hτ
    exact ⟨hKO hy, hτ₀ y hy⟩
  obtain ⟨U, V, hUo, _, hτU, hKV, hUV⟩ := generalized_tube_lemma isCompact_singleton hK hopen_prod hsub
  refine Filter.mem_of_superset (hUo.mem_nhds (hτU rfl)) fun τ hτ y hy => ?_
  exact (hUV ⟨hτ, hKV hy⟩).2

/-- Openness of compact-open derivative preimages for a smooth parameter family. -/
private theorem isOpen_compact_iteratedFDeriv {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] {O : Set E} (hO : IsOpen O)
    {f : ℝ × E → F} (hf : ContDiffOn ℝ ∞ f (Set.univ ×ˢ O))
    {g : E → F} (hg : ContDiffOn ℝ ∞ g O)
    (j : ℕ) {K : Set E} (hK : IsCompact K) (hKO : K ⊆ O) {ε : ℝ} :
    IsOpen {τ : ℝ | ∀ y ∈ K,
      ‖iteratedFDeriv ℝ j (fun y' => f (τ, y')) y - iteratedFDeriv ℝ j g y‖ < ε} := by
  have hcont_f := continuousOn_iteratedFDeriv_snd hO hf j
  have hcont_g0 : ContinuousOn (iteratedFDeriv ℝ j g) O :=
    (hg.continuousOn_iteratedFDerivWithin (by exact_mod_cast le_top) hO.uniqueDiffOn).congr
      fun y hy => (iteratedFDerivWithin_of_isOpen j hO hy).symm
  have hcont_g : ContinuousOn (fun z : ℝ × E => iteratedFDeriv ℝ j g z.2) (Set.univ ×ˢ O) :=
    hcont_g0.comp continuousOn_snd (fun _ hz => hz.2)
  exact isOpen_compact_lt hO (hcont_f.sub hcont_g).norm hK hKO

end PartialDerivCont

section StageContinuity

variable {T : FloerTarget} {p q r s : FloerEnd T} {k : ℕ} {δ : ℝ}

/-- Smoothness of `P.hCoord x` on `{z : (ℝ × ℝ) × T.E | z.2 ∈ (extChartAt T.I x).target}`. -/
private theorem contDiffOn_hCoord {p' q' : FloerEnd T} (P : FloerCylinderPath T p' q') (x : T.M) :
    ContDiffOn ℝ ∞ (P.hCoord x) {z : (ℝ × ℝ) × T.E | z.2 ∈ (extChartAt T.I x).target} := by
  letI := T.σ.manifold
  letI := T.σ.finite
  haveI : T.I.Boundaryless := ⟨T.boundaryless⟩
  let O : Set ((ℝ × ℝ) × T.E) := {z | z.2 ∈ (extChartAt T.I x).target}
  have h1 : ContMDiffOn 𝓘(ℝ, (ℝ × ℝ) × T.E) (𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℝ)) ∞
      (fun z : (ℝ × ℝ) × T.E => z.1) O :=
    ((contDiff_fst.comp contDiff_fst).contMDiff.prod_mk
      (contDiff_snd.comp contDiff_fst).contMDiff).contMDiffOn
  have h2 : ContMDiffOn 𝓘(ℝ, (ℝ × ℝ) × T.E) T.I ∞
      (fun z : (ℝ × ℝ) × T.E => (extChartAt T.I x).symm z.2) O :=
    (contMDiffOn_extChartAt_symm x).comp contDiff_snd.contMDiff.contMDiffOn fun _ hw => hw
  exact contMDiffOn_iff_contDiffOn.1 (P.smoothH.comp_contMDiffOn (h1.prod_mk h2))

/-- Smoothness of `P.jCoord x v` on `{z : ℝ × T.E | z.2 ∈ (extChartAt T.I x).target}`. -/
private theorem contDiffOn_jCoord {p' q' : FloerEnd T} (P : FloerCylinderPath T p' q')
    (x : T.M) (v : T.E) :
    ContDiffOn ℝ ∞ (P.jCoord x v) {z : ℝ × T.E | z.2 ∈ (extChartAt T.I x).target} := by
  letI := T.σ.manifold
  letI := T.σ.finite
  haveI : T.I.Boundaryless := ⟨T.boundaryless⟩
  let O : Set (ℝ × T.E) := {z | z.2 ∈ (extChartAt T.I x).target}
  have hsymm : ContMDiff (𝓘(ℝ, T.E).prod 𝓘(ℝ, T.E)) 𝓘(ℝ, T.E).tangent ∞
      (tangentBundleModelSpaceHomeomorph 𝓘(ℝ, T.E)).symm :=
    contMDiff_tangentBundleModelSpaceHomeomorph_symm
  have hpair : ContMDiff 𝓘(ℝ, ℝ × T.E) 𝓘(ℝ, T.E × T.E) ∞
      (fun w : ℝ × T.E => (w.2, v)) :=
    contDiff_snd.contMDiff.prod_mk_space contMDiff_const
  rw [show 𝓘(ℝ, T.E × T.E) = 𝓘(ℝ, T.E).prod 𝓘(ℝ, T.E) from modelWithCornersSelf_prod] at hpair
  have hinc : ContMDiff 𝓘(ℝ, ℝ × T.E) 𝓘(ℝ, T.E).tangent ∞
      (fun w : ℝ × T.E => (tangentBundleModelSpaceHomeomorph 𝓘(ℝ, T.E)).symm (w.2, v)) :=
    hsymm.comp hpair
  have hψ := ContMDiffOn.contMDiffOn_tangentMapWithin (m := ∞)
    (contMDiffOn_extChartAt_symm (n := ∞) x :
      ContMDiffOn 𝓘(ℝ, T.E) T.I ∞ (extChartAt T.I x).symm (extChartAt T.I x).target)
    (by exact_mod_cast (le_top : (⊤ : ℕ∞) + 1 ≤ ⊤))
    (isOpen_extChartAt_target x).uniqueMDiffOn
  have h1 := hψ.comp (hinc.contMDiffOn (s := O)) (fun _ hw => hw)
  have h2 := P.smoothJ.comp_contMDiffOn (contDiff_fst.contMDiff.contMDiffOn.prod_mk h1)
  have hφ := ContMDiffOn.contMDiffOn_tangentMapWithin (m := ∞)
    (contMDiffOn_extChartAt (n := ∞) :
      ContMDiffOn T.I 𝓘(ℝ, T.E) ∞ (extChartAt T.I x) (chartAt T.B x).source)
    (by exact_mod_cast (le_top : (⊤ : ℕ∞) + 1 ≤ ⊤))
    (chartAt T.B x).open_source.uniqueMDiffOn
  have h3 := hφ.comp h2 (fun _ hw => by
    have h := (extChartAt T.I x).map_target hw
    rwa [extChartAt_source] at h)
  have h4 := (contMDiff_snd_tangentBundle_modelSpace T.E 𝓘(ℝ, T.E) (n := (⊤ : ℕ∞))).comp_contMDiffOn h3
  have hcd := contMDiffOn_iff_contDiffOn.1 h4
  refine hcd.congr fun w hw => ?_
  have hsrc : (extChartAt T.I x).symm w.2 ∈ (chartAt T.B x).source := by
    have h := (extChartAt T.I x).map_target hw
    rwa [extChartAt_source] at h
  change mfderiv T.I 𝓘(ℝ, T.E) (extChartAt T.I x) ((extChartAt T.I x).symm w.2)
      ((P.J w.1).endo ((extChartAt T.I x).symm w.2)
        (mfderiv 𝓘(ℝ, T.E) T.I (extChartAt T.I x).symm w.2 v)) =
    mfderivWithin T.I 𝓘(ℝ, T.E) (extChartAt T.I x) (chartAt T.B x).source
      ((extChartAt T.I x).symm w.2)
      ((P.J w.1).endo ((extChartAt T.I x).symm w.2)
        (mfderivWithin 𝓘(ℝ, T.E) T.I (extChartAt T.I x).symm (extChartAt T.I x).target w.2 v))
  rw [mfderivWithin_of_isOpen (isOpen_extChartAt_target x) hw,
    mfderivWithin_of_isOpen (chartAt T.B x).open_source hsrc]

/-- The triple-glued stage family `ℝ → FloerStage T p s k δ R_big` is continuous into
`FloerStage.standard`. -/
theorem continuous_tripleStage (D : SmoothTripleData T p q r s k δ) {L₁ L₂ L'₂ L'₁ : ℝ}
    (hL₁ : (D.R₀ : ℝ) + 4 ≤ L₁) (hL₂ : L₁ + (D.R₀ : ℝ) + 4 ≤ L₂)
    (hL'₂ : (D.R₀ : ℝ) + 4 ≤ L'₂) (hL'₁ : L'₂ + (D.R₀ : ℝ) + 4 ≤ L'₁) :
    @Continuous ℝ (FloerStage T p s k δ (tripleCutRadius D.R₀ L₁ L₂ L'₂ L'₁))
      inferInstance (FloerStage.standard T p s k δ (tripleCutRadius D.R₀ L₁ L₂ L'₂ L'₁))
      (fun τ => tripleStage D (tripleCenter L₁ L₂ L'₂ L'₁ τ)
        (validTripleCenter_path hL₁ hL₂ hL'₂ hL'₁ τ)) := by
  letI := T.σ.manifold
  letI := T.σ.finite
  haveI : T.I.Boundaryless := ⟨T.boundaryless⟩
  set R := tripleCutRadius D.R₀ L₁ L₂ L'₂ L'₁
  let c := tripleCenter L₁ L₂ L'₂ L'₁
  have hc := validTripleCenter_path hL₁ hL₂ hL'₂ hL'₁
  let W : ℝ → FloerCylinderMap T p s := fun τ => tripleMap D (c τ) (hc τ)
  have hWw : ∀ τ, (W τ).weighted k δ := fun τ => tripleMap_weighted D (c τ) (hc τ)
  have hWsm := tripleMap_joint_contMDiff D hL₁ hL₂ hL'₂ hL'₁
  have hR_ge : (2 : ℝ) ≤ (R : ℝ) - 1 := by
    have := (hc 0).bound₁; have := abs_nonneg (c 0).1; have := Nat.cast_nonneg (α := ℝ) D.R₀
    linarith
  have hmap_cont := FloerLinearization.Index.continuous_stage_of_smooth_maps
    (triplePath D (c 0) (hc 0)) (triplePath_admissible D (c 0) (hc 0))
    (triplePath_left D (c 0) (hc 0)) (triplePath_right D (c 0) (hc 0))
    W hWw ((R : ℝ) - 2) (by linarith) hWsm
    (fun τ y hy => tripleMap_end_const D (c τ) (hc τ) y (by linarith))
  unfold FloerStage.standard FloerStage.topology
  rw [continuous_induced_rng, continuous_generateFrom_iff]
  rintro S hS
  cases hS with
  | h a x j K hKc hKv ε hε =>
    let O : Set ((ℝ × ℝ) × T.E) := {z | z.2 ∈ (extChartAt T.I x).target}
    have hO : IsOpen O := (isOpen_extChartAt_target x).preimage continuous_snd
    have hf_cd : ContDiffOn ℝ ∞
        (fun w : ℝ × ((ℝ × ℝ) × T.E) => (triplePath D (c w.1) (hc w.1)).hCoord x w.2)
        (Set.univ ×ˢ O) := by
      intro w₀ hw₀
      have hUopen : IsOpen ((Set.univ : Set ℝ) ×ˢ O) := isOpen_univ.prod hO
      rw [contDiffWithinAt_iff_contDiffAt (hUopen.mem_nhds hw₀)]
      have hcm12 : Continuous (fun w : ℝ × ((ℝ × ℝ) × T.E) => ((c w.1).1 + (c w.1).2.1) / 2) :=
        (((contDiff_tripleCenter_fst L₁ L₂ L'₂ L'₁).continuous.add
          (contDiff_tripleCenter_snd_fst L₁ L₂ L'₂ L'₁).continuous).div_const 2).comp continuous_fst
      have hcm23 : Continuous (fun w : ℝ × ((ℝ × ℝ) × T.E) => ((c w.1).2.1 + (c w.1).2.2) / 2) :=
        (((contDiff_tripleCenter_snd_fst L₁ L₂ L'₂ L'₁).continuous.add
          (contDiff_tripleCenter_snd_snd L₁ L₂ L'₂ L'₁).continuous).div_const 2).comp continuous_fst
      have hcs : Continuous (fun w : ℝ × ((ℝ × ℝ) × T.E) => w.2.1.2) :=
        (continuous_snd : Continuous (Prod.snd : ℝ × ℝ → ℝ)).comp
          ((continuous_fst : Continuous (Prod.fst : (ℝ × ℝ) × T.E → ℝ × ℝ)).comp continuous_snd)
      have mkS : ∀ (f : ℝ → ℝ), ContDiff ℝ ∞ f →
          ContDiff ℝ ∞ (fun w : ℝ × ((ℝ × ℝ) × T.E) => ((w.2.1.1, w.2.1.2 - f w.1), w.2.2)) :=
        fun f hf => ((contDiff_fst.comp (contDiff_fst.comp contDiff_snd)).prod
          ((contDiff_snd.comp (contDiff_fst.comp contDiff_snd)).sub (hf.comp contDiff_fst))).prod
          (contDiff_snd.comp contDiff_snd)
      by_cases h1 : ((c w₀.1).1 + (c w₀.1).2.1) / 2 - 2 < w₀.2.1.2
      · have hg1 : ContDiffAt ℝ ∞ (D.m₁.stage.path.hCoord x)
            ((w₀.2.1.1, w₀.2.1.2 - (c w₀.1).1), w₀.2.2) :=
          (contDiffOn_hCoord D.m₁.stage.path x).contDiffAt (hO.mem_nhds hw₀.2)
        have hcd1 := ContDiffAt.comp w₀ hg1
          (mkS (fun t => (c t).1) (contDiff_tripleCenter_fst L₁ L₂ L'₂ L'₁)).contDiffAt
        refine hcd1.congr_of_eventuallyEq ?_
        have hop : IsOpen {w : ℝ × ((ℝ × ℝ) × T.E) | ((c w.1).1 + (c w.1).2.1) / 2 - 2 < w.2.1.2} :=
          isOpen_lt (hcm12.sub continuous_const) hcs
        filter_upwards [hop.mem_nhds h1] with w hw
        change tripleH D (c w.1) w.2.1.2 ((extChartAt T.I x).symm w.2.2) (w.2.1.1 : FloerTime) = _
        rw [tripleH_eq_one D (hc w.1) hw]; rfl
      · by_cases h2 : ((c w₀.1).2.1 + (c w₀.1).2.2) / 2 - 2 < w₀.2.1.2
        · have hz2 : w₀.2.1.2 < ((c w₀.1).1 + (c w₀.1).2.1) / 2 + 2 := by linarith
          have hg2 : ContDiffAt ℝ ∞ (D.m₂.stage.path.hCoord x)
              ((w₀.2.1.1, w₀.2.1.2 - (c w₀.1).2.1), w₀.2.2) :=
            (contDiffOn_hCoord D.m₂.stage.path x).contDiffAt (hO.mem_nhds hw₀.2)
          have hcd2 := ContDiffAt.comp w₀ hg2
            (mkS (fun t => (c t).2.1) (contDiff_tripleCenter_snd_fst L₁ L₂ L'₂ L'₁)).contDiffAt
          refine hcd2.congr_of_eventuallyEq ?_
          have hop : IsOpen {w : ℝ × ((ℝ × ℝ) × T.E) |
              ((c w.1).2.1 + (c w.1).2.2) / 2 - 2 < w.2.1.2 ∧
              w.2.1.2 < ((c w.1).1 + (c w.1).2.1) / 2 + 2} :=
            (isOpen_lt (hcm23.sub continuous_const) hcs).inter
              (isOpen_lt hcs (hcm12.add continuous_const))
          filter_upwards [hop.mem_nhds ⟨h2, hz2⟩] with w hw
          change tripleH D (c w.1) w.2.1.2 ((extChartAt T.I x).symm w.2.2) (w.2.1.1 : FloerTime) = _
          rw [tripleH_eq_two D (hc w.1) hw.1 hw.2]; rfl
        · have hz3 : w₀.2.1.2 < ((c w₀.1).2.1 + (c w₀.1).2.2) / 2 + 2 := by linarith
          have hg3 : ContDiffAt ℝ ∞ (D.m₃.stage.path.hCoord x)
              ((w₀.2.1.1, w₀.2.1.2 - (c w₀.1).2.2), w₀.2.2) :=
            (contDiffOn_hCoord D.m₃.stage.path x).contDiffAt (hO.mem_nhds hw₀.2)
          have hcd3 := ContDiffAt.comp w₀ hg3
            (mkS (fun t => (c t).2.2) (contDiff_tripleCenter_snd_snd L₁ L₂ L'₂ L'₁)).contDiffAt
          refine hcd3.congr_of_eventuallyEq ?_
          have hop : IsOpen {w : ℝ × ((ℝ × ℝ) × T.E) | w.2.1.2 < ((c w.1).2.1 + (c w.1).2.2) / 2 + 2} :=
            isOpen_lt hcs (hcm23.add continuous_const)
          filter_upwards [hop.mem_nhds hz3] with w hw
          change tripleH D (c w.1) w.2.1.2 ((extChartAt T.I x).symm w.2.2) (w.2.1.1 : FloerTime) = _
          rw [tripleH_eq_three D (hc w.1) hw]; rfl
    exact isOpen_compact_iteratedFDeriv hO hf_cd (contDiffOn_hCoord a x) j hKc hKv
  | j a x v j K hKc hKv ε hε =>
    let O : Set (ℝ × T.E) := {z | z.2 ∈ (extChartAt T.I x).target}
    have hO : IsOpen O := (isOpen_extChartAt_target x).preimage continuous_snd
    have hf_cd : ContDiffOn ℝ ∞
        (fun w : ℝ × (ℝ × T.E) => (triplePath D (c w.1) (hc w.1)).jCoord x v w.2)
        (Set.univ ×ˢ O) := by
      intro w₀ hw₀
      have hUopen : IsOpen ((Set.univ : Set ℝ) ×ˢ O) := isOpen_univ.prod hO
      rw [contDiffWithinAt_iff_contDiffAt (hUopen.mem_nhds hw₀)]
      have hcm12 : Continuous (fun w : ℝ × (ℝ × T.E) => ((c w.1).1 + (c w.1).2.1) / 2) :=
        (((contDiff_tripleCenter_fst L₁ L₂ L'₂ L'₁).continuous.add
          (contDiff_tripleCenter_snd_fst L₁ L₂ L'₂ L'₁).continuous).div_const 2).comp continuous_fst
      have hcm23 : Continuous (fun w : ℝ × (ℝ × T.E) => ((c w.1).2.1 + (c w.1).2.2) / 2) :=
        (((contDiff_tripleCenter_snd_fst L₁ L₂ L'₂ L'₁).continuous.add
          (contDiff_tripleCenter_snd_snd L₁ L₂ L'₂ L'₁).continuous).div_const 2).comp continuous_fst
      have hcs : Continuous (fun w : ℝ × (ℝ × T.E) => w.2.1) :=
        continuous_fst.comp continuous_snd
      have mkS : ∀ (f : ℝ → ℝ), ContDiff ℝ ∞ f →
          ContDiff ℝ ∞ (fun w : ℝ × (ℝ × T.E) => (w.2.1 - f w.1, w.2.2)) :=
        fun f hf => ((contDiff_fst.comp contDiff_snd).sub (hf.comp contDiff_fst)).prod
          (contDiff_snd.comp contDiff_snd)
      by_cases h1 : ((c w₀.1).1 + (c w₀.1).2.1) / 2 - 2 < w₀.2.1
      · have hg1 : ContDiffAt ℝ ∞ (D.m₁.stage.path.jCoord x v) (w₀.2.1 - (c w₀.1).1, w₀.2.2) :=
          (contDiffOn_jCoord D.m₁.stage.path x v).contDiffAt (hO.mem_nhds hw₀.2)
        have hcd1 := ContDiffAt.comp w₀ hg1
          (mkS (fun t => (c t).1) (contDiff_tripleCenter_fst L₁ L₂ L'₂ L'₁)).contDiffAt
        refine hcd1.congr_of_eventuallyEq ?_
        have hop : IsOpen {w : ℝ × (ℝ × T.E) | ((c w.1).1 + (c w.1).2.1) / 2 - 2 < w.2.1} :=
          isOpen_lt (hcm12.sub continuous_const) hcs
        filter_upwards [hop.mem_nhds h1] with w hw
        dsimp only [FloerCylinderPath.jCoord]
        change mfderiv T.I 𝓘(ℝ, T.E) (extChartAt T.I x) ((extChartAt T.I x).symm w.2.2)
          ((tripleJ D (c w.1) w.2.1).endo ((extChartAt T.I x).symm w.2.2)
            (mfderiv 𝓘(ℝ, T.E) T.I (extChartAt T.I x).symm w.2.2 v)) = _
        rw [tripleJ_eq_one D (hc w.1) hw]; rfl
      · by_cases h2 : ((c w₀.1).2.1 + (c w₀.1).2.2) / 2 - 2 < w₀.2.1
        · have hz2 : w₀.2.1 < ((c w₀.1).1 + (c w₀.1).2.1) / 2 + 2 := by linarith
          have hg2 : ContDiffAt ℝ ∞ (D.m₂.stage.path.jCoord x v) (w₀.2.1 - (c w₀.1).2.1, w₀.2.2) :=
            (contDiffOn_jCoord D.m₂.stage.path x v).contDiffAt (hO.mem_nhds hw₀.2)
          have hcd2 := ContDiffAt.comp w₀ hg2
            (mkS (fun t => (c t).2.1) (contDiff_tripleCenter_snd_fst L₁ L₂ L'₂ L'₁)).contDiffAt
          refine hcd2.congr_of_eventuallyEq ?_
          have hop : IsOpen {w : ℝ × (ℝ × T.E) |
              ((c w.1).2.1 + (c w.1).2.2) / 2 - 2 < w.2.1 ∧
              w.2.1 < ((c w.1).1 + (c w.1).2.1) / 2 + 2} :=
            (isOpen_lt (hcm23.sub continuous_const) hcs).inter
              (isOpen_lt hcs (hcm12.add continuous_const))
          filter_upwards [hop.mem_nhds ⟨h2, hz2⟩] with w hw
          dsimp only [FloerCylinderPath.jCoord]
          change mfderiv T.I 𝓘(ℝ, T.E) (extChartAt T.I x) ((extChartAt T.I x).symm w.2.2)
            ((tripleJ D (c w.1) w.2.1).endo ((extChartAt T.I x).symm w.2.2)
              (mfderiv 𝓘(ℝ, T.E) T.I (extChartAt T.I x).symm w.2.2 v)) = _
          rw [tripleJ_eq_two D (hc w.1) hw.1 hw.2]; rfl
        · have hz3 : w₀.2.1 < ((c w₀.1).2.1 + (c w₀.1).2.2) / 2 + 2 := by linarith
          have hg3 : ContDiffAt ℝ ∞ (D.m₃.stage.path.jCoord x v) (w₀.2.1 - (c w₀.1).2.2, w₀.2.2) :=
            (contDiffOn_jCoord D.m₃.stage.path x v).contDiffAt (hO.mem_nhds hw₀.2)
          have hcd3 := ContDiffAt.comp w₀ hg3
            (mkS (fun t => (c t).2.2) (contDiff_tripleCenter_snd_snd L₁ L₂ L'₂ L'₁)).contDiffAt
          refine hcd3.congr_of_eventuallyEq ?_
          have hop : IsOpen {w : ℝ × (ℝ × T.E) | w.2.1 < ((c w.1).2.1 + (c w.1).2.2) / 2 + 2} :=
            isOpen_lt hcs (hcm23.add continuous_const)
          filter_upwards [hop.mem_nhds hz3] with w hw
          dsimp only [FloerCylinderPath.jCoord]
          change mfderiv T.I 𝓘(ℝ, T.E) (extChartAt T.I x) ((extChartAt T.I x).symm w.2.2)
            ((tripleJ D (c w.1) w.2.1).endo ((extChartAt T.I x).symm w.2.2)
              (mfderiv 𝓘(ℝ, T.E) T.I (extChartAt T.I x).symm w.2.2 v)) = _
          rw [tripleJ_eq_three D (hc w.1) hw]; rfl
    exact isOpen_compact_iteratedFDeriv hO hf_cd (contDiffOn_jCoord a x v) j hKc hKv
  | core a ha x V ho hVc hpatch n e ε hε =>
    letI : TopologicalSpace (FloerPair T p s) :=
      TopologicalSpace.generateFrom {s | FloerBasic k δ (fun _ => Set.univ) 0 s}
    letI : TopologicalSpace (FloerStage T p s k δ R) := FloerStage.standard T p s k δ R
    have hopen : IsOpen {z : FloerPair T p s | z.2.inPatch x V ∧ ∀ i,
          chartSobolevENorm V k 2 (fun y => z.2.coord x e y i - a.coord x e y i) <
            ENNReal.ofReal ε} :=
      TopologicalSpace.isOpen_generateFrom_of_mem
        (FloerBasic.core a ha x V ho hVc hpatch n e ε hε)
    have hcont_view : Continuous (fun τ : ℝ => (FloerStage.mk (triplePath D (c 0) (hc 0))
        (triplePath_admissible D (c 0) (hc 0)) (W τ) (hWw τ)
        (triplePath_left D (c 0) (hc 0)) (triplePath_right D (c 0) (hc 0))).view) :=
      continuous_induced_dom.comp hmap_cont
    exact hopen.preimage hcont_view
  | tail a ha b A hA N hN hEnd ε hε =>
    letI : TopologicalSpace (FloerPair T p s) :=
      TopologicalSpace.generateFrom {s | FloerBasic k δ (fun _ => Set.univ) 0 s}
    letI : TopologicalSpace (FloerStage T p s k δ R) := FloerStage.standard T p s k δ R
    have hopen : IsOpen {z : FloerPair T p s | z.2.inTube b A N ∧
          FloerTailBound k δ N (fun y => z.2.logAt b A y - a.logAt b A y)
            (ENNReal.ofReal (ε ^ 2))} :=
      TopologicalSpace.isOpen_generateFrom_of_mem
        (FloerBasic.tail a ha b A hA N hN hEnd ε hε)
    have hcont_view : Continuous (fun τ : ℝ => (FloerStage.mk (triplePath D (c 0) (hc 0))
        (triplePath_admissible D (c 0) (hc 0)) (W τ) (hWw τ)
        (triplePath_left D (c 0) (hc 0)) (triplePath_right D (c 0) (hc 0))).view) :=
      continuous_induced_dom.comp hmap_cont
    exact hopen.preimage hcont_view

end StageContinuity

end ImplicitAtlas.Impl.Full.XP.Completion.FredholmAnalysis.HoferGluing.Associativity.TripleGeom

end
