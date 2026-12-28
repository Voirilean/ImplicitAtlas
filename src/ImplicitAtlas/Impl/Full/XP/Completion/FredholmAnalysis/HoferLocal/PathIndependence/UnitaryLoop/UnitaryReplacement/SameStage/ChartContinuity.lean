import ImplicitAtlas.Specs.Full.EL.FloerHoferOrientation
import ImplicitAtlas.Impl.Full.XP.Completion.FredholmAnalysis.HoferLocal.Coherence.PathConjugation
import ImplicitAtlas.Impl.Full.XP.TerminalAnalysis.RecoveredFredholm.DeterminantFamily.Basic

/-!
# Pointwise conjugation continuity criterion for `FamilyDet.pathTransport`

Given two continuous paths `p₁`, `p₂` of Fredholm operators intertwined pointwise by Banach
isomorphisms `(A s, B s)` — without assuming operator-norm continuity of `A` or `B` — if at every
`s₀ ∈ [0, 1]` there exist a stabilization `L : Aux n →ₗ[ℝ] Y₁` of `p₁ s₀` on which `B s ∘ L` is
continuous at `s₀`, and a continuous linear probe `ev : W₂ →L[ℝ] Aux m` that separates the
stabilized kernel at `s₀` and makes `ev (A s (w s))` continuous along convergent sequences `w s → w₀`,
then the pointwise conjugation comparison maps continuous lifts of `p₁` to continuous lifts of `p₂`.
-/

noncomputable section

namespace ImplicitAtlas.Impl.Full.XP.Completion.FredholmAnalysis.HoferLocal.PathIndependence.UnitaryLoop.UnitaryReplacement.SameStage

open Filter Topology
open ImplicitAtlas.Full.EL ImplicitAtlas.Full.EL.FamilyDet ImplicitAtlas.Full.EL.DetFrame
open ImplicitAtlas.Impl.Full.XP.Completion.FredholmAnalysis.HoferLocal.Coherence
open ImplicitAtlas.Impl.Full.XP.TerminalAnalysis.RecoveredFredholm.Stabilization.Core
  (coord_frameChange)
open ImplicitAtlas.Impl.Full.XP.TerminalAnalysis.RecoveredFredholm.Stabilization.Naturality
  (chartNaturality_spec)
open ImplicitAtlas.Impl.Full.XP.TerminalAnalysis.RecoveredFredholm.Stabilization.Chart
  (push_refl_frame)
open ImplicitAtlas.Impl.Full.XP.TerminalAnalysis.RecoveredFredholm.Stabilization.Sum
  (append_eq_of_compat push_append_refl)
open ImplicitAtlas.Impl.Full.XP.TerminalAnalysis.RecoveredFredholm.DeterminantFamily
  (determinantFamilyAnalysis)
open ImplicitAtlas.Impl.Full.XP.TerminalAnalysis.RecoveredFredholm.DeterminantFamily.Chart
  (det_push_push V₀ D₀ fred₀ surj₀ trivial_frames shear addEquiv chart_add
    continuous_augmented domain_open integralPoint_openEmbedding)

section FinDimHelpers

/-- If a family of continuous linear maps `E s : V →L[ℝ] Z` between finite-dimensional spaces
converges to an injective map `E₀`, and `E s (u s) → E₀ u₀`, then `u s → u₀`. -/
theorem tendsto_of_tendsto_apply_injective
    {X V Z : Type} [TopologicalSpace X]
    [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
    [NormedAddCommGroup Z] [NormedSpace ℝ Z] [FiniteDimensional ℝ Z]
    {s₀ : X} {E : X → (V →L[ℝ] Z)} {E₀ : V →L[ℝ] Z}
    (hE : Tendsto E (𝓝 s₀) (𝓝 E₀)) (hinj : Function.Injective E₀)
    {u : X → V} {u₀ : V} (hu : Tendsto (fun s => E s (u s)) (𝓝 s₀) (𝓝 (E₀ u₀))) :
    Tendsto u (𝓝 s₀) (𝓝 u₀) := by
  obtain ⟨Plin, hPlin⟩ := E₀.toLinearMap.exists_leftInverse_of_injective
    (LinearMap.ker_eq_bot.mpr hinj)
  let P : Z →L[ℝ] V := Plin.toContinuousLinearMap
  have hPE₀ : P.comp E₀ = ContinuousLinearMap.id ℝ V :=
    ContinuousLinearMap.ext fun v => LinearMap.congr_fun hPlin v
  let G : X → (V →L[ℝ] V) := fun s => P.comp (E s)
  have hG : Tendsto G (𝓝 s₀) (𝓝 (1 : V →L[ℝ] V)) := by
    have hcomp : Tendsto (fun s => P.comp (E s)) (𝓝 s₀) (𝓝 (P.comp E₀)) :=
      (ContinuousLinearMap.compL ℝ V Z V P).continuous.continuousAt.tendsto.comp hE
    simpa only [hPE₀] using hcomp
  haveI : CompleteSpace V := FiniteDimensional.complete ℝ V
  have hunit : ∀ᶠ s in 𝓝 s₀, IsUnit (G s) := by
    have hdist : ∀ᶠ s in 𝓝 s₀, ‖(1 : V →L[ℝ] V) - G s‖ < 1 := by
      have hsub : Tendsto (fun s => (1 : V →L[ℝ] V) - G s) (𝓝 s₀) (𝓝 0) := by
        simpa only [sub_self] using (tendsto_const_nhds (x := (1 : V →L[ℝ] V))).sub hG
      exact (Metric.tendsto_nhds.mp hsub 1 zero_lt_one).mono fun s hs => by
        simpa only [dist_zero_right] using hs
    filter_upwards [hdist] with s hs
    have h1 : (Units.oneSub ((1 : V →L[ℝ] V) - G s) hs : V →L[ℝ] V) = G s := by
      simp [Units.oneSub]
    exact ⟨Units.oneSub ((1 : V →L[ℝ] V) - G s) hs, h1⟩
  have hinv : Tendsto (fun s => Ring.inverse (G s)) (𝓝 s₀) (𝓝 (1 : V →L[ℝ] V)) := by
    have hcont : ContinuousAt (Ring.inverse : (V →L[ℝ] V) → (V →L[ℝ] V)) (1 : (V →L[ℝ] V)ˣ) :=
      NormedRing.inverse_continuousAt (1 : (V →L[ℝ] V)ˣ)
    simpa only [Units.val_one, Ring.inverse_one] using hcont.tendsto.comp hG
  have hPu : Tendsto (fun s => P (E s (u s))) (𝓝 s₀) (𝓝 u₀) := by
    have h1 := P.continuous.continuousAt.tendsto.comp hu
    have h2 : P (E₀ u₀) = u₀ := DFunLike.congr_fun hPE₀ u₀
    rwa [h2] at h1
  have hprod : Tendsto (fun s => (Ring.inverse (G s)) (P (E s (u s)))) (𝓝 s₀)
      (𝓝 ((1 : V →L[ℝ] V) u₀)) :=
    (isBoundedBilinearMap_apply (𝕜 := ℝ) (E := V) (F := V)).continuous.continuousAt.tendsto.comp
      (hinv.prod_mk_nhds hPu)
  refine hprod.congr' ?_
  filter_upwards [hunit] with s hs
  obtain ⟨U, hU⟩ := hs
  have hmul : Ring.inverse (G s) * G s = 1 := by
    rw [← hU, Ring.inverse_unit, Units.inv_mul]
  have happly := DFunLike.congr_fun hmul (u s)
  simpa only [ContinuousLinearMap.mul_apply, ContinuousLinearMap.one_apply, G,
    ContinuousLinearMap.comp_apply] using happly

theorem tendsto_clm_of_basis_tendsto {X : Type} [TopologicalSpace X] {n : ℕ}
    {Y : Type} [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    {s₀ : X} {f : X → (Aux n →L[ℝ] Y)} {f₀ : Aux n →L[ℝ] Y}
    (hf : ∀ i : Fin n, Tendsto (fun s => f s (Pi.single i 1)) (𝓝 s₀) (𝓝 (f₀ (Pi.single i 1)))) :
    Tendsto f (𝓝 s₀) (𝓝 f₀) := by
  have hrecon : ∀ T : Aux n →L[ℝ] Y,
      T = ∑ i : Fin n, (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin n => ℝ) i).smulRight
        (T (Pi.single i 1)) := by
    intro T
    ext v
    have hv : v = ∑ i : Fin n, v i • (Pi.single i (1 : ℝ) : Aux n) := by
      funext j
      simp [Finset.sum_apply, Pi.single_apply]
    conv_lhs => rw [hv]
    simp [map_sum, map_smul, ContinuousLinearMap.sum_apply]
  rw [hrecon f₀]
  have hsum : Tendsto
      (fun s => ∑ i : Fin n,
        (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin n => ℝ) i).smulRight
          (f s (Pi.single i 1)))
      (𝓝 s₀)
      (𝓝 (∑ i : Fin n,
        (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin n => ℝ) i).smulRight
          (f₀ (Pi.single i 1)))) := by
    refine tendsto_finset_sum _ fun i _ => ?_
    exact (ContinuousLinearMap.smulRightL ℝ (Aux n) Y
      (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin n => ℝ) i)
      ).continuous.continuousAt.tendsto.comp (hf i)
  exact hsum.congr fun s => (hrecon (f s)).symm

theorem tendsto_det_of_apply {X V : Type} [TopologicalSpace X]
    [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
    {s₀ : X} {T : X → V →ₗ[ℝ] V} {T₀ : V →ₗ[ℝ] V}
    (h : ∀ v : V, Tendsto (fun s => T s v) (𝓝 s₀) (𝓝 (T₀ v))) :
    Tendsto (fun s => LinearMap.det (T s)) (𝓝 s₀) (𝓝 (LinearMap.det T₀)) := by
  let b := Module.finBasis ℝ V
  let e : (V →L[ℝ] V) ≃L[ℝ] (Fin (Module.finrank ℝ V) → V) :=
    { toFun := fun L i => L (b i)
      invFun := fun g => (b.constr ℝ g).toContinuousLinearMap
      left_inv := fun L => by
        ext v
        have : L.toLinearMap = b.constr ℝ (fun i => L (b i)) :=
          b.ext fun i => by simp
        exact LinearMap.congr_fun this.symm v
      right_inv := fun g => funext fun i => by simp
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl
      continuous_toFun := continuous_pi fun i =>
        (ContinuousLinearMap.apply ℝ V (b i)).continuous
      continuous_invFun := by
        let φ : (Fin (Module.finrank ℝ V) → V) →ₗ[ℝ] (V →L[ℝ] V) :=
          { toFun := fun g => (b.constr ℝ g).toContinuousLinearMap
            map_add' := fun g₁ g₂ => by
              ext v
              have : b.constr ℝ (g₁ + g₂) = b.constr ℝ g₁ + b.constr ℝ g₂ :=
                b.ext fun i => by simp
              exact LinearMap.congr_fun this v
            map_smul' := fun r g => by
              ext v
              have : b.constr ℝ (r • g) = r • b.constr ℝ g :=
                b.ext fun i => by simp
              exact LinearMap.congr_fun this v }
        exact LinearMap.continuous_of_finiteDimensional φ }
  have hT : Tendsto (fun s => (T s).toContinuousLinearMap) (𝓝 s₀)
      (𝓝 T₀.toContinuousLinearMap) := by
    have hpi : Tendsto (fun s => e (T s).toContinuousLinearMap) (𝓝 s₀)
        (𝓝 (e T₀.toContinuousLinearMap)) :=
      tendsto_pi_nhds.mpr fun i => h (b i)
    have := e.symm.continuous.continuousAt.tendsto.comp hpi
    simpa only [Function.comp_def, ContinuousLinearEquiv.symm_apply_apply] using this
  exact ContinuousLinearMap.continuous_det.continuousAt.tendsto.comp hT

end FinDimHelpers

section PointwiseConjugation

variable {W₁ Y₁ W₂ Y₂ : Type}
  [NormedAddCommGroup W₁] [NormedSpace ℝ W₁]
  [NormedAddCommGroup Y₁] [NormedSpace ℝ Y₁]
  [NormedAddCommGroup W₂] [NormedSpace ℝ W₂]
  [NormedAddCommGroup Y₂] [NormedSpace ℝ Y₂]

private def prodAuxEquiv (n : ℕ) (e : W₁ ≃L[ℝ] W₂) : (Aux n × W₁) ≃L[ℝ] (Aux n × W₂) where
  toFun p := (p.1, e p.2)
  invFun p := (p.1, e.symm p.2)
  left_inv p := Prod.ext rfl (e.symm_apply_apply p.2)
  right_inv p := Prod.ext rfl (e.apply_symm_apply p.2)
  map_add' p q := Prod.ext rfl (map_add e p.2 q.2)
  map_smul' r p := Prod.ext rfl (map_smul e r p.2)
  continuous_toFun := continuous_fst.prod_mk (e.continuous.comp continuous_snd)
  continuous_invFun := continuous_fst.prod_mk (e.symm.continuous.comp continuous_snd)

private theorem augmented_conj (D : W₁ →L[ℝ] Y₁) (e : W₁ ≃L[ℝ] W₂) (f : Y₁ ≃L[ℝ] Y₂)
    {n : ℕ} (L : Aux n →ₗ[ℝ] Y₁) :
    augmented (conjugated D e f) (f.toLinearEquiv.toLinearMap.comp L) =
      f.toContinuousLinearMap.comp
        ((augmented D L).comp (prodAuxEquiv n e).symm.toContinuousLinearMap) := by
  apply ContinuousLinearMap.ext
  rintro ⟨a, w⟩
  change f (L a) + f (D (e.symm w)) = f (L a + D (e.symm w))
  rw [map_add]

private def stabKerConj (D₁ : W₁ →L[ℝ] Y₁) (D₂ : W₂ →L[ℝ] Y₂)
    (e : W₁ ≃L[ℝ] W₂) (f : Y₁ ≃L[ℝ] Y₂) (hD : D₂ = conjugated D₁ e f)
    {n : ℕ} (L : Aux n →ₗ[ℝ] Y₁) :
    stabilizedKernel D₁ L ≃ₗ[ℝ]
      stabilizedKernel D₂ (f.toLinearEquiv.toLinearMap.comp L) where
  toFun z := ⟨(z.val.1, e z.val.2), by
    subst hD
    change f (L z.val.1) + f (D₁ (e.symm (e z.val.2))) = 0
    rw [e.symm_apply_apply, ← map_add]
    have hz : L z.val.1 + D₁ z.val.2 = 0 := z.property
    rw [hz, map_zero]⟩
  invFun z := ⟨(z.val.1, e.symm z.val.2), by
    subst hD
    change L z.val.1 + D₁ (e.symm z.val.2) = 0
    have hz : f (L z.val.1) + f (D₁ (e.symm z.val.2)) = 0 := z.property
    rw [← map_add] at hz
    exact f.injective (hz.trans (map_zero f).symm)⟩
  left_inv z := Subtype.ext (Prod.ext rfl (e.symm_apply_apply z.val.2))
  right_inv z := Subtype.ext (Prod.ext rfl (e.apply_symm_apply z.val.2))
  map_add' _ _ := Subtype.ext (Prod.ext rfl (map_add e _ _))
  map_smul' _ _ := Subtype.ext (Prod.ext rfl (map_smul e _ _))

/-- Determinant model cast along `D₁ = D₂`. -/
private def detCast {D₁ D₂ : W₂ →L[ℝ] Y₂} (h : D₁ = D₂) :
    determinantModel D₁ ≃ₗ[ℝ] determinantModel D₂ := by
  subst h
  exact LinearEquiv.refl ℝ _

/-- Real determinant transport induced by `(e, f)` and `D₂ = conjugated D₁ e f`. -/
private def conjDet (D₁ : W₁ →L[ℝ] Y₁) (D₂ : W₂ →L[ℝ] Y₂)
    (e : W₁ ≃L[ℝ] W₂) (f : Y₁ ≃L[ℝ] Y₂) (hD₁ : fredholmCondition D₁)
    (hD : D₂ = conjugated D₁ e f) :
    determinantModel D₁ ≃ₗ[ℝ] determinantModel D₂ := by
  letI : FiniteDimensional ℝ (operatorKernel D₁) := hD₁.2.1
  letI : FiniteDimensional ℝ (operatorCokernel D₁) := hD₁.2.2
  let cg := conjOfEquiv D₁ e f hD₁
  exact (DetFrame.transport (Module.finBasis ℝ (operatorKernel D₁))
    (Module.finBasis ℝ (operatorCokernel D₁)) cg.ker cg.coker).trans (detCast hD.symm)

/-- Integral orientation transport induced by `(e, f)` and `D₂ = conjugated D₁ e f`. -/
def conjOrient (D₁ : W₁ →L[ℝ] Y₁) (D₂ : W₂ →L[ℝ] Y₂)
    (e : W₁ ≃L[ℝ] W₂) (f : Y₁ ≃L[ℝ] Y₂) (hD₁ : fredholmCondition D₁)
    (hD : D₂ = conjugated D₁ e f) :
    fredholmOrientation D₁ ≃ₗ[ℤ] fredholmOrientation D₂ :=
  ((conjOfEquiv D₁ e f hD₁).orientation D₁ e f hD₁).trans (orientCast hD.symm)

private theorem conjOrient_eq_orientationTransport (D₁ : W₁ →L[ℝ] Y₁) (D₂ : W₂ →L[ℝ] Y₂)
    (e : W₁ ≃L[ℝ] W₂) (f : Y₁ ≃L[ℝ] Y₂) (hD₁ : fredholmCondition D₁)
    (hD : D₂ = conjugated D₁ e f) :
    conjOrient D₁ D₂ e f hD₁ hD = orientationTransport (conjDet D₁ D₂ e f hD₁ hD) := by
  subst hD
  rfl

private theorem conjDet_stabilizationChart (D₁ : W₁ →L[ℝ] Y₁) (D₂ : W₂ →L[ℝ] Y₂)
    (e : W₁ ≃L[ℝ] W₂) (f : Y₁ ≃L[ℝ] Y₂) (hD₁ : fredholmCondition D₁) (hD₂ : fredholmCondition D₂)
    (hD : D₂ = conjugated D₁ e f) {n : ℕ} (L : Aux n →ₗ[ℝ] Y₁)
    (hs₁ : Function.Surjective (stabilizedValue D₁ L))
    (hs₂ : Function.Surjective (stabilizedValue D₂ (f.toLinearEquiv.toLinearMap.comp L)))
    (k : Frame (stabilizedKernel D₁ L)) (bF : Frame (Aux n)) (x : determinantModel D₁) :
    coord (DetFrame.push k (stabKerConj D₁ D₂ e f hD L)) bF
      (stabilizationChart D₂ (f.toLinearEquiv.toLinearMap.comp L) hD₂ hs₂
        (conjDet D₁ D₂ e f hD₁ hD x)) =
      coord k bF (stabilizationChart D₁ L hD₁ hs₁ x) := by
  subst hD
  letI : FiniteDimensional ℝ (operatorKernel D₁) := hD₁.2.1
  letI : FiniteDimensional ℝ (operatorCokernel D₁) := hD₁.2.2
  let cg := conjOfEquiv D₁ e f hD₁
  have hnat := chartNaturality_spec D₁ L hD₁ hs₁
    (conjugated D₁ e f) (f.toLinearEquiv.toLinearMap.comp L) hD₂ hs₂
    cg.ker (stabKerConj D₁ (conjugated D₁ e f) e f rfl L) (LinearEquiv.refl ℝ (Aux n)) cg.coker
    (fun a => Subtype.ext (Prod.ext rfl (cg.ker_apply a).symm))
    (fun _ => rfl)
    (fun a => cg.coker_apply (L a))
    (Module.finBasis ℝ (operatorKernel D₁)) k bF
    (Module.finBasis ℝ (operatorCokernel D₁)) x
  have hpushF : DetFrame.push bF (LinearEquiv.refl ℝ (Aux n)) = bF :=
    Basis.eq_of_apply_eq fun i => by simp [DetFrame.push]
  change coord (DetFrame.push k (stabKerConj D₁ (conjugated D₁ e f) e f rfl L)) bF
    (stabilizationChart (conjugated D₁ e f) (f.toLinearEquiv.toLinearMap.comp L) hD₂ hs₂
      (DetFrame.transport (Module.finBasis ℝ (operatorKernel D₁))
        (Module.finBasis ℝ (operatorCokernel D₁)) cg.ker cg.coker x)) = _
  rw [hnat]
  simp only [DetFrame.transport, LinearEquiv.trans_apply, hpushF, LinearEquiv.apply_symm_apply]

/-- Push a centre along `(e, f)` and `D₂ = conjugated D₁ e f`. -/
private def pushCentreEq {D₁ : W₁ →L[ℝ] Y₁} {D₂ : W₂ →L[ℝ] Y₂}
    (c : Centre D₁) (e : W₁ ≃L[ℝ] W₂) (f : Y₁ ≃L[ℝ] Y₂) (hD : D₂ = conjugated D₁ e f) :
    Centre D₂ where
  dim := c.dim
  aux := f.toLinearEquiv.toLinearMap.comp c.aux
  right := (prodAuxEquiv c.dim e).toContinuousLinearMap.comp
    (c.right.comp f.symm.toContinuousLinearMap)
  split := fun y => by
    subst hD
    change (augmented (conjugated D₁ e f) (f.toLinearEquiv.toLinearMap.comp c.aux))
      ((prodAuxEquiv c.dim e) (c.right (f.symm y))) = y
    rw [augmented_conj]
    simp only [ContinuousLinearMap.comp_apply, ContinuousLinearEquiv.coe_coe,
      ContinuousLinearEquiv.symm_apply_apply]
    rw [c.split (f.symm y), f.apply_symm_apply]
  basisK := DetFrame.push c.basisK (stabKerConj D₁ D₂ e f hD c.aux)
  basisF := c.basisF

private theorem pushCentreEq_scale_self {D₁ : W₁ →L[ℝ] Y₁} {D₂ : W₂ →L[ℝ] Y₂}
    (c : Centre D₁) (e : W₁ ≃L[ℝ] W₂) (f : Y₁ ≃L[ℝ] Y₂)
    (hD₁ : fredholmCondition D₁) (hD₂ : fredholmCondition D₂) (hD : D₂ = conjugated D₁ e f)
    (x : determinantModel D₁) :
    let c₂ := pushCentreEq c e f hD
    c₂.scale c₂.split.canCorrect hD₂ (conjDet D₁ D₂ e f hD₁ hD x) =
      c.scale c.split.canCorrect hD₁ x := by
  intro c₂
  unfold Centre.scale
  simp only [LinearEquiv.trans_apply]
  have hm₁ : c.move c.split.canCorrect = LinearEquiv.refl ℝ _ :=
    LinearEquiv.ext fun z => kernelChange_self c.split.canCorrect z
  have hm₂ : c₂.move c₂.split.canCorrect = LinearEquiv.refl ℝ _ :=
    LinearEquiv.ext fun z => kernelChange_self c₂.split.canCorrect z
  rw [hm₁, hm₂, push_refl_frame, push_refl_frame]
  exact conjDet_stabilizationChart D₁ D₂ e f hD₁ hD₂ hD c.aux
    c.split.onto c₂.split.onto c.basisK c.basisF x

private theorem integer_eq_one_of_scale_pos
    {D₁ : W₁ →L[ℝ] Y₁} {D₂ : W₂ →L[ℝ] Y₂}
    {A₁ : W₁ →L[ℝ] Y₁} {A₂ : W₂ →L[ℝ] Y₂}
    (c₁ : Centre A₁) (c₂ : Centre A₂)
    (h₁ : D₁ ∈ c₁.domain) (h₂ : D₂ ∈ c₂.domain)
    (hD₁ : fredholmCondition D₁) (hD₂ : fredholmCondition D₂)
    (e : W₁ ≃L[ℝ] W₂) (f : Y₁ ≃L[ℝ] Y₂) (hD : D₂ = conjugated D₁ e f)
    (hpos : 0 < c₂.scale h₂ hD₂ (conjDet D₁ D₂ e f hD₁ hD ((c₁.scale h₁ hD₁).symm 1)))
    (v : fredholmOrientation D₁) :
    c₂.integer h₂ hD₂ (conjOrient D₁ D₂ e f hD₁ hD v) = c₁.integer h₁ hD₁ v := by
  let tr := conjDet D₁ D₂ e f hD₁ hD
  set m := c₂.scale h₂ hD₂ (tr ((c₁.scale h₁ hD₁).symm 1)) with hm
  have h1 : tr.symm ((c₂.scale h₂ hD₂).symm 1) = m⁻¹ • ((c₁.scale h₁ hD₁).symm 1) := by
    apply tr.injective
    rw [LinearEquiv.apply_symm_apply, map_smul]
    apply (c₂.scale h₂ hD₂).injective
    rw [LinearEquiv.apply_symm_apply, map_smul, ← hm, smul_eq_mul, inv_mul_cancel₀ hpos.ne']
  rw [conjOrient_eq_orientationTransport]
  unfold Centre.integer
  simp only [LinearEquiv.trans_apply, orientationEvalEquiv_apply, orientationTransport_apply]
  change v.val (tr.symm ((c₂.scale h₂ hD₂).symm 1)) = v.val ((c₁.scale h₁ hD₁).symm 1)
  rw [h1, orientation_on_axis v m⁻¹ ((c₁.scale h₁ hD₁).symm 1)]
  unfold orientationRayValue
  rw [if_pos (inv_pos.mpr hpos)]

set_option synthInstance.maxHeartbeats 80000 in
private def shearTrans {n₁ n₂ : ℕ}
    (σ₁ : Aux n₁ →ₗ[ℝ] Aux n₂ × W₂) (σ₂ : Aux n₂ →ₗ[ℝ] Aux n₁ × W₂) :
    (Aux n₂ × Aux n₁) ≃ₗ[ℝ] (Aux n₂ × Aux n₁) :=
  (((shear σ₁).trans (LinearEquiv.prodComm ℝ (Aux n₂) (Aux n₁))).trans
    (((shear σ₂).trans (LinearEquiv.refl ℝ (Aux n₁ × Aux n₂))).symm)).trans
    (LinearEquiv.prodComm ℝ (Aux n₁) (Aux n₂))

private def kerTrans {K₁ K₂ : Type}
    [AddCommGroup K₁] [Module ℝ K₁] [AddCommGroup K₂] [Module ℝ K₂]
    {n₁ n₂ : ℕ}
    (D : W₂ →L[ℝ] Y₂) (L₁ : Aux n₁ →ₗ[ℝ] Y₂) (L₂ : Aux n₂ →ₗ[ℝ] Y₂)
    (σ₁ : Aux n₁ →ₗ[ℝ] Aux n₂ × W₂) (σ₂ : Aux n₂ →ₗ[ℝ] Aux n₁ × W₂)
    (hσ₁ : ∀ g, L₂ (σ₁ g).1 + D (σ₁ g).2 = L₁ g)
    (hσ₂ : ∀ g, L₁ (σ₂ g).1 + D (σ₂ g).2 = L₂ g)
    (move₁ : K₁ ≃ₗ[ℝ] stabilizedKernel D L₁)
    (move₂ : K₂ ≃ₗ[ℝ] stabilizedKernel D L₂)
    (τ : (K₂ × stabilizedKernel D₀ (0 : Aux n₁ →ₗ[ℝ] V₀)) ≃ₗ[ℝ]
      (K₁ × stabilizedKernel D₀ (0 : Aux n₂ →ₗ[ℝ] V₀))) :
    (K₁ × stabilizedKernel D₀ (0 : Aux n₂ →ₗ[ℝ] V₀)) ≃ₗ[ℝ]
      (K₁ × stabilizedKernel D₀ (0 : Aux n₂ →ₗ[ℝ] V₀)) :=
  let N := L₁.coprod L₂
  let e₁ := addEquiv D L₁ L₂ N (LinearEquiv.refl ℝ _) σ₂ (fun _ => rfl) hσ₂
  let e₂ := addEquiv D L₂ L₁ N (LinearEquiv.prodComm ℝ _ _) σ₁
    (fun p => add_comm (L₁ p.2) (L₂ p.1)) hσ₁
  let θ₁ := (move₁.prod (LinearEquiv.refl ℝ _)).trans e₁
  let θ₂ := (move₂.prod (LinearEquiv.refl ℝ _)).trans e₂
  (θ₁.trans θ₂.symm).trans τ

set_option synthInstance.maxHeartbeats 80000 in
set_option maxHeartbeats 800000 in
/-- Pointwise algebraic formula expressing the real chart comparison scalar `c₂.scale ∘ conjDet ∘ c₁.scale⁻¹`
in terms of the determinants of the kernel and auxiliary transition maps `kerTrans` and `shearTrans`. -/
private theorem scale_formula_pt
    {D₁₀ D₁ : W₁ →L[ℝ] Y₁} {D₂₀ D₂ : W₂ →L[ℝ] Y₂}
    (hD₁₀ : fredholmCondition D₁₀) (hD₂₀ : fredholmCondition D₂₀)
    (hD₁ : fredholmCondition D₁) (hD₂ : fredholmCondition D₂)
    (A : W₁ ≃L[ℝ] W₂) (B : Y₁ ≃L[ℝ] Y₂) (hconj : D₂ = conjugated D₁ A B)
    (c₁ : Centre D₁₀) (c₂ : Centre D₂₀)
    (h1 : D₁ ∈ c₁.domain) (h2 : D₂ ∈ c₂.domain)
    (Q₂ : Y₂ →L[ℝ] Aux c₁.dim × W₂)
    (hcorr : CanCorrect (augmented D₂ ((B.toLinearEquiv.toLinearMap).comp c₁.aux)) Q₂)
    (k₁' : Frame (stabilizedKernel D₀ (0 : Aux c₂.dim →ₗ[ℝ] V₀))) (f₁' : Frame (Aux c₂.dim))
    (y₁ : determinantModel D₀) (a₁' : Frame (operatorKernel D₀)) (c₁' : Frame (operatorCokernel D₀))
    (hy₁ : coord a₁' c₁' y₁ = 1)
    (hY₁ : coord k₁' f₁' (stabilizationChart D₀ (0 : Aux c₂.dim →ₗ[ℝ] V₀) fred₀ (surj₀ (Aux c₂.dim)) y₁) = 1)
    (k₂' : Frame (stabilizedKernel D₀ (0 : Aux c₁.dim →ₗ[ℝ] V₀))) (f₂' : Frame (Aux c₁.dim))
    (y₂ : determinantModel D₀) (a₂' : Frame (operatorKernel D₀)) (c₂' : Frame (operatorCokernel D₀))
    (hy₂ : coord a₂' c₂' y₂ = 1)
    (hY₂ : coord k₂' f₂' (stabilizationChart D₀ (0 : Aux c₁.dim →ₗ[ℝ] V₀) fred₀ (surj₀ (Aux c₁.dim)) y₂) = 1)
    (τ : (stabilizedKernel D₂₀ c₂.aux × stabilizedKernel D₀ (0 : Aux c₁.dim →ₗ[ℝ] V₀)) ≃ₗ[ℝ]
      (stabilizedKernel D₁₀ c₁.aux × stabilizedKernel D₀ (0 : Aux c₂.dim →ₗ[ℝ] V₀))) :
    letI := stabilized_finite D₁₀ c₁.aux hD₁₀
    letI := stabilized_finite D₂₀ c₂.aux hD₂₀
    letI := stabilized_finite D₀ (0 : Aux c₁.dim →ₗ[ℝ] V₀) fred₀
    letI := stabilized_finite D₀ (0 : Aux c₂.dim →ₗ[ℝ] V₀) fred₀
    let Ls : Aux c₁.dim →ₗ[ℝ] Y₂ := (B.toLinearEquiv.toLinearMap).comp c₁.aux
    let σ₁ : Aux c₁.dim →ₗ[ℝ] Aux c₂.dim × W₂ :=
      (correct (augmented D₂ c₂.aux) c₂.right).toLinearMap ∘ₗ Ls
    let σ₂ : Aux c₂.dim →ₗ[ℝ] Aux c₁.dim × W₂ :=
      (correct (augmented D₂ Ls) Q₂).toLinearMap ∘ₗ c₂.aux
    let s₁ := append c₁.basisK k₁' (LinearEquiv.refl ℝ _)
    let s₂ := append c₂.basisK k₂' (LinearEquiv.refl ℝ _)
    let t₁ := append c₁.basisF f₁' (LinearEquiv.refl ℝ _)
    let t₂ := append c₂.basisF f₂' (LinearEquiv.refl ℝ _)
    let τ' := LinearEquiv.prodComm ℝ (Aux c₁.dim) (Aux c₂.dim)
    let ε₁ : ℝ := (-1) ^ ((Module.finrank ℝ (stabilizedKernel D₁₀ c₁.aux)
      + Module.finrank ℝ (Aux c₁.dim)) * Module.finrank ℝ (Aux c₂.dim))
    let ε₂ : ℝ := (-1) ^ ((Module.finrank ℝ (stabilizedKernel D₂₀ c₂.aux)
      + Module.finrank ℝ (Aux c₂.dim)) * Module.finrank ℝ (Aux c₁.dim))
    c₂.scale h2 hD₂ (conjDet D₁ D₂ A B hD₁ hconj ((c₁.scale h1 hD₁).symm 1)) =
      ε₂ * ε₁ * ((push s₂ τ).det s₁ *
        LinearMap.det (kerTrans D₂ Ls c₂.aux σ₁ σ₂
          (fun g => (CanCorrect.split h2) (Ls g))
          (fun g => (CanCorrect.split hcorr) (c₂.aux g))
          ((c₁.move h1).trans (stabKerConj D₁ D₂ A B hconj c₁.aux))
          (c₂.move h2) τ).toLinearMap) *
        ((push t₁ τ').det t₂ * LinearMap.det (shearTrans σ₁ σ₂).toLinearMap) := by
  intro Ls σ₁ σ₂ s₁ s₂ t₁ t₂ τ' ε₁ ε₂
  letI := stabilized_finite D₁₀ c₁.aux hD₁₀
  letI := stabilized_finite D₂₀ c₂.aux hD₂₀
  letI := stabilized_finite D₀ (0 : Aux c₁.dim →ₗ[ℝ] V₀) fred₀
  letI := stabilized_finite D₀ (0 : Aux c₂.dim →ₗ[ℝ] V₀) fred₀
  let N : (Aux c₁.dim × Aux c₂.dim) →ₗ[ℝ] Y₂ := Ls.coprod c₂.aux
  have hσ₁ : ∀ g, c₂.aux (σ₁ g).1 + D₂ (σ₁ g).2 = Ls g := fun g => (CanCorrect.split h2) (Ls g)
  have hσ₂ : ∀ g, Ls (σ₂ g).1 + D₂ (σ₂ g).2 = c₂.aux g := fun g => (CanCorrect.split hcorr) (c₂.aux g)
  let e₁ := addEquiv D₂ Ls c₂.aux N (LinearEquiv.refl ℝ _) σ₂ (fun _ => rfl) hσ₂
  let e₂ := addEquiv D₂ c₂.aux Ls N (LinearEquiv.prodComm ℝ _ _) σ₁
    (fun p => add_comm (Ls p.2) (c₂.aux p.1)) hσ₁
  let move₁ := (c₁.move h1).trans (stabKerConj D₁ D₂ A B hconj c₁.aux)
  let move₂ := c₂.move h2
  let θ₁ := (move₁.prod (LinearEquiv.refl ℝ _)).trans e₁
  let θ₂ := (move₂.prod (LinearEquiv.refl ℝ _)).trans e₂
  let w₁ := (shear σ₂).trans (LinearEquiv.refl ℝ _)
  let w₂ := (shear σ₁).trans (LinearEquiv.prodComm ℝ _ _)
  letI := stabilized_finite D₂ N hD₂
  letI := stabilized_finite D₂ Ls hD₂
  letI := stabilized_finite D₂ c₂.aux hD₂
  have hs₁ : Function.Surjective (stabilizedValue D₂ Ls) := (CanCorrect.split hcorr).onto
  have hs₂ : Function.Surjective (stabilizedValue D₂ c₂.aux) := (CanCorrect.split h2).onto
  have h₃ : Function.Surjective (stabilizedValue D₂ N) := by
    intro y
    obtain ⟨⟨f, w⟩, hf⟩ := hs₁ y
    refine ⟨((f, 0), w), ?_⟩
    change Ls f + c₂.aux 0 + D₂ w = y
    rw [map_zero, add_zero]
    exact hf
  have hK₁ : append (push c₁.basisK move₁) k₁' e₁ = push s₁ θ₁ := by
    have h := append_eq_of_compat θ₁ e₁ move₁ (LinearEquiv.refl ℝ _) c₁.basisK k₁' (fun _ => rfl)
    rw [push_refl_frame] at h
    rw [← h]
    exact (push_append_refl θ₁ c₁.basisK k₁').symm
  have hK₂ : append (push c₂.basisK move₂) k₂' e₂ = push s₂ θ₂ := by
    have h := append_eq_of_compat θ₂ e₂ move₂ (LinearEquiv.refl ℝ _) c₂.basisK k₂' (fun _ => rfl)
    rw [push_refl_frame] at h
    rw [← h]
    exact (push_append_refl θ₂ c₂.basisK k₂').symm
  have hF₁ : append c₁.basisF f₁' w₁ = push t₁ w₁ := (push_append_refl w₁ c₁.basisF f₁').symm
  have hF₂ : append c₂.basisF f₂' w₂ = push t₂ w₂ := (push_append_refl w₂ c₂.basisF f₂').symm
  set y : determinantModel D₁ := (c₁.scale h1 hD₁).symm 1
  set x : determinantModel D₂ := conjDet D₁ D₂ A B hD₁ hconj y
  have hcy : c₁.scale h1 hD₁ y = 1 := LinearEquiv.apply_symm_apply _ _
  have hcoord₁ : coord (push c₁.basisK move₁) c₁.basisF
      (stabilizationChart D₂ Ls hD₂ hs₁ x) = 1 := by
    have hpush : push c₁.basisK move₁ =
        push (push c₁.basisK (c₁.move h1)) (stabKerConj D₁ D₂ A B hconj c₁.aux) :=
      (push_push c₁.basisK _ _).symm
    rw [hpush]
    exact (conjDet_stabilizationChart D₁ D₂ A B hD₁ hD₂ hconj c₁.aux
      (CanCorrect.split h1).onto hs₁ (push c₁.basisK (c₁.move h1)) c₁.basisF y).trans hcy
  have E₁ := chart_add D₂ Ls c₂.aux N (LinearEquiv.refl ℝ _) σ₂ (fun _ => rfl) hσ₂
    hD₂ hs₁ h₃ k₁' f₁' y₁ a₁' c₁' hy₁ hY₁ (push c₁.basisK move₁) c₁.basisF x
  have E₂ := chart_add D₂ c₂.aux Ls N (LinearEquiv.prodComm ℝ _ _) σ₁ (fun p => add_comm _ _) hσ₁
    hD₂ hs₂ h₃ k₂' f₂' y₂ a₂' c₂' hy₂ hY₂ (push c₂.basisK move₂) c₂.basisF x
  have r₁ : Module.finrank ℝ (stabilizedKernel D₂ Ls) =
      Module.finrank ℝ (stabilizedKernel D₁₀ c₁.aux) := move₁.finrank_eq.symm
  have r₂ : Module.finrank ℝ (stabilizedKernel D₂ c₂.aux) =
      Module.finrank ℝ (stabilizedKernel D₂₀ c₂.aux) := move₂.finrank_eq.symm
  have hε₁' : (-1 : ℝ) ^ ((Module.finrank ℝ (stabilizedKernel D₂ Ls)
      + Module.finrank ℝ (Aux c₁.dim)) * Module.finrank ℝ (Aux c₂.dim)) = ε₁ := by
    rw [r₁]
  have hε₂' : (-1 : ℝ) ^ ((Module.finrank ℝ (stabilizedKernel D₂ c₂.aux)
      + Module.finrank ℝ (Aux c₂.dim)) * Module.finrank ℝ (Aux c₁.dim)) = ε₂ := by
    rw [r₂]
  rw [hε₁'] at E₁
  rw [hε₂'] at E₂
  have F₁ : coord (push s₁ θ₁) (push t₁ w₁) (stabilizationChart D₂ N hD₂ h₃ x) = ε₁ := by
    rw [← hK₁, ← hF₁, E₁, hcoord₁, mul_one]
  have F₂ : coord (push s₂ θ₂) (push t₂ w₂) (stabilizationChart D₂ N hD₂ h₃ x) =
      ε₂ * c₂.scale h2 hD₂ x := by
    rw [← hK₂, ← hF₂, E₂]
    rfl
  have hε₂ : ε₂ * ε₂ = 1 := by simp only [ε₂]; rw [← mul_pow, neg_one_mul, neg_neg, one_pow]
  rw [coord_frameChange (push s₁ θ₁) (push s₂ θ₂) (push t₁ w₁) (push t₂ w₂), F₁,
    det_push_push s₁ s₂ θ₁ θ₂ τ, det_push_push t₂ t₁ w₂ w₁ τ', smul_eq_mul] at F₂
  have hKeq : (θ₁.trans θ₂.symm).trans τ =
      kerTrans D₂ Ls c₂.aux σ₁ σ₂ hσ₁ hσ₂ move₁ move₂ τ := rfl
  have hFeq : (w₂.trans w₁.symm).trans τ' = shearTrans σ₁ σ₂ := rfl
  rw [hKeq, hFeq] at F₂
  linear_combination (-ε₂) * F₂ - (c₂.scale h2 hD₂ x) * hε₂

private theorem shear_transition_apply {F₁ F₂ : Type}
    [AddCommGroup F₁] [Module ℝ F₁] [AddCommGroup F₂] [Module ℝ F₂]
    (σ₁ : F₁ →ₗ[ℝ] F₂ × W₂) (σ₂ : F₂ →ₗ[ℝ] F₁ × W₂) (v : F₂ × F₁) :
    (((shear σ₁).trans (LinearEquiv.prodComm ℝ F₂ F₁)).trans
      (((shear σ₂).trans (LinearEquiv.refl ℝ (F₁ × F₂))).symm)).trans
      (LinearEquiv.prodComm ℝ F₁ F₂) v =
    (v.1 - (σ₁ v.2).1, v.2 + (σ₂ (v.1 - (σ₁ v.2).1)).1) := rfl

private theorem addEquiv_symm_fst_val {F₁ F₂ : Type}
    [AddCommGroup F₁] [Module ℝ F₁] [AddCommGroup F₂] [Module ℝ F₂]
    (D : W₂ →L[ℝ] Y₂) (L₁ : F₁ →ₗ[ℝ] Y₂) (L₂ : F₂ →ₗ[ℝ] Y₂)
    (σ₁ : F₁ →ₗ[ℝ] F₂ × W₂)
    (hσ₁ : ∀ g, L₂ (σ₁ g).1 + D (σ₁ g).2 = L₁ g)
    (y : stabilizedKernel D (L₁.coprod L₂)) :
    ((addEquiv D L₂ L₁ (L₁.coprod L₂) (LinearEquiv.prodComm ℝ F₂ F₁) σ₁
      (fun p => add_comm (L₁ p.2) (L₂ p.1)) hσ₁).symm y).1.val =
    (y.val.1.2 + (σ₁ y.val.1.1).1, y.val.2 + (σ₁ y.val.1.1).2) := rfl

private theorem addEquiv_symm_snd_val {F₁ F₂ : Type}
    [AddCommGroup F₁] [Module ℝ F₁] [AddCommGroup F₂] [Module ℝ F₂]
    (D : W₂ →L[ℝ] Y₂) (L₁ : F₁ →ₗ[ℝ] Y₂) (L₂ : F₂ →ₗ[ℝ] Y₂)
    (σ₁ : F₁ →ₗ[ℝ] F₂ × W₂)
    (hσ₁ : ∀ g, L₂ (σ₁ g).1 + D (σ₁ g).2 = L₁ g)
    (y : stabilizedKernel D (L₁.coprod L₂)) :
    ((addEquiv D L₂ L₁ (L₁.coprod L₂) (LinearEquiv.prodComm ℝ F₂ F₁) σ₁
      (fun p => add_comm (L₁ p.2) (L₂ p.1)) hσ₁).symm y).2.val =
    (y.val.1.1, (0 : V₀)) := rfl

private theorem addEquiv_apply_val {F₁ F₂ : Type}
    [AddCommGroup F₁] [Module ℝ F₁] [AddCommGroup F₂] [Module ℝ F₂]
    (D : W₂ →L[ℝ] Y₂) (L₁ : F₁ →ₗ[ℝ] Y₂) (L₂ : F₂ →ₗ[ℝ] Y₂)
    (σ₂ : F₂ →ₗ[ℝ] F₁ × W₂)
    (hσ₂ : ∀ g, L₁ (σ₂ g).1 + D (σ₂ g).2 = L₂ g)
    (p : stabilizedKernel D L₁ × stabilizedKernel D₀ (0 : F₂ →ₗ[ℝ] V₀)) :
    (addEquiv D L₁ L₂ (L₁.coprod L₂) (LinearEquiv.refl ℝ (F₁ × F₂)) σ₂ (fun _ => rfl) hσ₂ p).val =
    ((p.1.val.1 - (σ₂ p.2.val.1).1, p.2.val.1), p.1.val.2 - (σ₂ p.2.val.1).2) := rfl

private theorem tendsto_det_shear_transition {X : Type} [TopologicalSpace X] {z₀ : X}
    {n₁ n₂ : ℕ}
    (σ₁ : X → Aux n₁ →ₗ[ℝ] Aux n₂ × W₂)
    (σ₂ : X → Aux n₂ →ₗ[ℝ] Aux n₁ × W₂)
    (hσ₁ : ∀ g, Tendsto (fun z => σ₁ z g) (𝓝 z₀) (𝓝 (σ₁ z₀ g)))
    (hσ₂ : ∀ g, Tendsto (fun z => σ₂ z g) (𝓝 z₀) (𝓝 (σ₂ z₀ g))) :
    Tendsto (fun z => LinearMap.det (shearTrans (σ₁ z) (σ₂ z)).toLinearMap) (𝓝 z₀)
      (𝓝 (LinearMap.det (shearTrans (σ₁ z₀) (σ₂ z₀)).toLinearMap)) := by
  have hσ₂_clm : Tendsto (fun z => (σ₂ z).toContinuousLinearMap) (𝓝 z₀)
      (𝓝 (σ₂ z₀).toContinuousLinearMap) :=
    tendsto_clm_of_basis_tendsto fun i => hσ₂ (Pi.single i 1)
  refine tendsto_det_of_apply fun v => ?_
  have hT'_eq : ∀ z, (shearTrans (σ₁ z) (σ₂ z)).toLinearMap v =
      (v.1 - (σ₁ z v.2).1, v.2 + (σ₂ z (v.1 - (σ₁ z v.2).1)).1) :=
    fun z => shear_transition_apply (σ₁ z) (σ₂ z) v
  simp_rw [hT'_eq]
  have hb : Tendsto (fun z => v.1 - (σ₁ z v.2).1) (𝓝 z₀) (𝓝 (v.1 - (σ₁ z₀ v.2).1)) :=
    tendsto_const_nhds.sub (continuous_fst.continuousAt.tendsto.comp (hσ₁ v.2))
  have hq : Tendsto (fun z => (σ₂ z (v.1 - (σ₁ z v.2).1)).1) (𝓝 z₀)
      (𝓝 ((σ₂ z₀ (v.1 - (σ₁ z₀ v.2).1)).1)) :=
    continuous_fst.continuousAt.tendsto.comp
      ((isBoundedBilinearMap_apply (𝕜 := ℝ) (E := Aux n₂) (F := Aux n₁ × W₂)
        ).continuous.continuousAt.tendsto.comp (hσ₂_clm.prod_mk_nhds hb))
  exact hb.prod_mk_nhds (tendsto_const_nhds.add hq)

private theorem tendsto_det_kernel_transition {X K₁ K₂ : Type} [TopologicalSpace X] {z₀ : X}
    [NormedAddCommGroup K₁] [NormedSpace ℝ K₁] [FiniteDimensional ℝ K₁]
    [NormedAddCommGroup K₂] [NormedSpace ℝ K₂] [FiniteDimensional ℝ K₂]
    {n₁ n₂ m : ℕ}
    (D : X → W₂ →L[ℝ] Y₂)
    (L₁ : X → Aux n₁ →ₗ[ℝ] Y₂) (L₂ : Aux n₂ →ₗ[ℝ] Y₂)
    (σ₁ : X → Aux n₁ →ₗ[ℝ] Aux n₂ × W₂)
    (σ₂ : X → Aux n₂ →ₗ[ℝ] Aux n₁ × W₂)
    (hσ₁ : ∀ z g, L₂ (σ₁ z g).1 + D z (σ₁ z g).2 = L₁ z g)
    (hσ₂ : ∀ z g, L₁ z (σ₂ z g).1 + D z (σ₂ z g).2 = L₂ g)
    (move₁ : ∀ z, K₁ ≃ₗ[ℝ] stabilizedKernel (D z) (L₁ z))
    (move₂ : ∀ z, K₂ ≃ₗ[ℝ] stabilizedKernel (D z) L₂)
    (τ : (K₂ × stabilizedKernel D₀ (0 : Aux n₁ →ₗ[ℝ] V₀)) ≃ₗ[ℝ]
      (K₁ × stabilizedKernel D₀ (0 : Aux n₂ →ₗ[ℝ] V₀)))
    (ev : W₂ →L[ℝ] Aux m)
    (E : X → (K₂ →L[ℝ] Aux n₂ × Aux m))
    (hE_tendsto : Tendsto E (𝓝 z₀) (𝓝 (E z₀)))
    (hE_apply : ∀ z u, E z u = ((move₂ z u).val.1, ev (move₂ z u).val.2))
    (hE₀_inj : Function.Injective (E z₀))
    (ha1 : ∀ k : K₁, Tendsto (fun z => (move₁ z k).val.1) (𝓝 z₀) (𝓝 ((move₁ z₀ k).val.1)))
    (hev1 : ∀ k : K₁, Tendsto (fun z => ev (move₁ z k).val.2) (𝓝 z₀) (𝓝 (ev (move₁ z₀ k).val.2)))
    (hσ₁_tendsto : ∀ g, Tendsto (fun z => σ₁ z g) (𝓝 z₀) (𝓝 (σ₁ z₀ g)))
    (hσ₂_tendsto : ∀ g, Tendsto (fun z => σ₂ z g) (𝓝 z₀) (𝓝 (σ₂ z₀ g))) :
    letI := stabilized_finite D₀ (0 : Aux n₁ →ₗ[ℝ] V₀) fred₀
    letI := stabilized_finite D₀ (0 : Aux n₂ →ₗ[ℝ] V₀) fred₀
    Tendsto (fun z => LinearMap.det
        (kerTrans (D z) (L₁ z) L₂ (σ₁ z) (σ₂ z) (hσ₁ z) (hσ₂ z) (move₁ z) (move₂ z) τ).toLinearMap)
      (𝓝 z₀)
      (𝓝 (LinearMap.det
        (kerTrans (D z₀) (L₁ z₀) L₂ (σ₁ z₀) (σ₂ z₀) (hσ₁ z₀) (hσ₂ z₀) (move₁ z₀) (move₂ z₀) τ).toLinearMap)) := by
  letI := stabilized_finite D₀ (0 : Aux n₁ →ₗ[ℝ] V₀) fred₀
  letI := stabilized_finite D₀ (0 : Aux n₂ →ₗ[ℝ] V₀) fred₀
  let N := fun z => (L₁ z).coprod L₂
  let e₁ := fun z => addEquiv (D z) (L₁ z) L₂ (N z) (LinearEquiv.refl ℝ _) (σ₂ z) (fun _ => rfl) (hσ₂ z)
  let e₂ := fun z => addEquiv (D z) L₂ (L₁ z) (N z) (LinearEquiv.prodComm ℝ _ _) (σ₁ z)
    (fun p => add_comm (L₁ z p.2) (L₂ p.1)) (hσ₁ z)
  let θ₁ := fun z => ((move₁ z).prod (LinearEquiv.refl ℝ _)).trans (e₁ z)
  let θ₂ := fun z => ((move₂ z).prod (LinearEquiv.refl ℝ _)).trans (e₂ z)
  let T := fun z => ((θ₁ z).trans (θ₂ z).symm).trans τ
  change Tendsto (fun z => LinearMap.det (T z).toLinearMap) (𝓝 z₀)
    (𝓝 (LinearMap.det (T z₀).toLinearMap))
  have hσ₁_clm : Tendsto (fun z => (σ₁ z).toContinuousLinearMap) (𝓝 z₀)
      (𝓝 (σ₁ z₀).toContinuousLinearMap) :=
    tendsto_clm_of_basis_tendsto fun i => hσ₁_tendsto (Pi.single i 1)
  refine tendsto_det_of_apply fun v => ?_
  have hθ₁_val : ∀ z, (θ₁ z v).val =
      (((move₁ z v.1).val.1 - (σ₂ z v.2.val.1).1, v.2.val.1),
        (move₁ z v.1).val.2 - (σ₂ z v.2.val.1).2) := fun z =>
    addEquiv_apply_val (D z) (L₁ z) L₂ (σ₂ z) (hσ₂ z) (move₁ z v.1, v.2)
  have hy11 : Tendsto (fun z => (θ₁ z v).val.1.1) (𝓝 z₀) (𝓝 ((θ₁ z₀ v).val.1.1)) := by
    simp_rw [hθ₁_val]
    exact (ha1 v.1).sub (continuous_fst.continuousAt.tendsto.comp (hσ₂_tendsto v.2.val.1))
  have hy12 : Tendsto (fun z => (θ₁ z v).val.1.2) (𝓝 z₀) (𝓝 ((θ₁ z₀ v).val.1.2)) := by
    simp_rw [hθ₁_val]
    exact tendsto_const_nhds
  have hy2ev : Tendsto (fun z => ev (θ₁ z v).val.2) (𝓝 z₀) (𝓝 (ev (θ₁ z₀ v).val.2)) := by
    have hsub : ∀ z, ev (θ₁ z v).val.2 = ev (move₁ z v.1).val.2 - ev (σ₂ z v.2.val.1).2 := by
      intro z; rw [hθ₁_val z]; exact map_sub ev _ _
    simp_rw [hsub]
    exact (hev1 v.1).sub ((ev.continuous.comp continuous_snd).continuousAt.tendsto.comp
      (hσ₂_tendsto v.2.val.1))
  have hcomp2 : Tendsto (fun z => ((θ₂ z).symm (θ₁ z v)).2) (𝓝 z₀)
      (𝓝 (((θ₂ z₀).symm (θ₁ z₀ v)).2)) := by
    rw [tendsto_subtype_rng]
    have h2eq : ∀ z, (((θ₂ z).symm (θ₁ z v)).2).val = ((θ₁ z v).val.1.1, (0 : V₀)) :=
      fun z => addEquiv_symm_snd_val (D z) (L₁ z) L₂ (σ₁ z) (hσ₁ z) (θ₁ z v)
    simp_rw [h2eq]
    exact hy11.prod_mk_nhds tendsto_const_nhds
  let u : X → K₂ := fun z => ((θ₂ z).symm (θ₁ z v)).1
  have hEu : Tendsto (fun z => E z (u z)) (𝓝 z₀) (𝓝 (E z₀ (u z₀))) := by
    have hformula : ∀ z, E z (u z) =
        ((θ₁ z v).val.1.2 + (σ₁ z (θ₁ z v).val.1.1).1,
          ev (θ₁ z v).val.2 + ev (σ₁ z (θ₁ z v).val.1.1).2) := by
      intro z
      have h1 : move₂ z (u z) = ((e₂ z).symm (θ₁ z v)).1 := by
        dsimp only [u, θ₂]
        exact (move₂ z).apply_symm_apply _
      rw [hE_apply, h1, addEquiv_symm_fst_val]
      refine Prod.ext rfl ?_
      exact map_add ev _ _
    simp_rw [hformula]
    have hσ₁y : Tendsto (fun z => σ₁ z (θ₁ z v).val.1.1) (𝓝 z₀)
        (𝓝 (σ₁ z₀ (θ₁ z₀ v).val.1.1)) :=
      (isBoundedBilinearMap_apply (𝕜 := ℝ) (E := Aux n₁) (F := Aux n₂ × W₂)
        ).continuous.continuousAt.tendsto.comp (hσ₁_clm.prod_mk_nhds hy11)
    exact (hy12.add (continuous_fst.continuousAt.tendsto.comp hσ₁y)).prod_mk_nhds
      (hy2ev.add ((ev.continuous.comp continuous_snd).continuousAt.tendsto.comp hσ₁y))
  have hcomp1 : Tendsto u (𝓝 z₀) (𝓝 (u z₀)) :=
    tendsto_of_tendsto_apply_injective hE_tendsto hE₀_inj hEu
  have hTeq : ∀ z, (T z).toLinearMap v = τ (u z, ((θ₂ z).symm (θ₁ z v)).2) :=
    fun _ => rfl
  simp_rw [hTeq]
  exact (LinearMap.continuous_of_finiteDimensional τ.toLinearMap).continuousAt.tendsto.comp
    (hcomp1.prod_mk_nhds hcomp2)

private theorem eventually_pos_of_tendsto_subtype {X : Type} [TopologicalSpace X] {s₀ : X}
    {U : Set X} (hU : U ∈ 𝓝 s₀) (hs₀ : s₀ ∈ U) (f : U → ℝ)
    (hf : Tendsto f (𝓝 ⟨s₀, hs₀⟩) (𝓝 (f ⟨s₀, hs₀⟩))) (hpos : 0 < f ⟨s₀, hs₀⟩) :
    ∀ᶠ s in 𝓝 s₀, ∃ hs : s ∈ U, 0 < f ⟨s, hs⟩ := by
  have hposU : ∀ᶠ z : U in 𝓝 ⟨s₀, hs₀⟩, 0 < f z := hf.eventually (Ioi_mem_nhds hpos)
  rw [nhds_induced, Filter.eventually_comap] at hposU
  filter_upwards [hU, hposU] with s hsU hp
  exact ⟨hsU, hp ⟨s, hsU⟩ rfl⟩

private theorem tendsto_augmented_Ls {X : Type} [TopologicalSpace X] {s₀ : X} {n : ℕ}
    (D : X → W₂ →L[ℝ] Y₂) (hD : Tendsto D (𝓝 s₀) (𝓝 (D s₀)))
    (L : X → Aux n →ₗ[ℝ] Y₂)
    (hL : Tendsto (fun s => (L s).toContinuousLinearMap) (𝓝 s₀) (𝓝 (L s₀).toContinuousLinearMap)) :
    Tendsto (fun s => augmented (D s) (L s)) (𝓝 s₀) (𝓝 (augmented (D s₀) (L s₀))) := by
  rw [Metric.tendsto_nhds] at hL hD ⊢
  intro ε hε
  filter_upwards [hL (ε / 2) (half_pos hε), hD (ε / 2) (half_pos hε)] with s hLs hDs
  rw [dist_eq_norm] at hLs hDs ⊢
  have hle : ‖augmented (D s) (L s) - augmented (D s₀) (L s₀)‖ ≤
      ‖(L s).toContinuousLinearMap - (L s₀).toContinuousLinearMap‖ + ‖D s - D s₀‖ := by
    refine ContinuousLinearMap.opNorm_le_bound _ (add_nonneg (norm_nonneg _) (norm_nonneg _)) ?_
    rintro ⟨a, w⟩
    have heq : (augmented (D s) (L s) - augmented (D s₀) (L s₀)) (a, w) =
        ((L s).toContinuousLinearMap - (L s₀).toContinuousLinearMap) a + (D s - D s₀) w := by
      change (L s a + D s w) - (L s₀ a + D s₀ w) = (L s a - L s₀ a) + (D s w - D s₀ w)
      abel
    rw [heq]
    calc ‖((L s).toContinuousLinearMap - (L s₀).toContinuousLinearMap) a + (D s - D s₀) w‖
        ≤ ‖((L s).toContinuousLinearMap - (L s₀).toContinuousLinearMap) a‖ + ‖(D s - D s₀) w‖ :=
          norm_add_le _ _
      _ ≤ ‖(L s).toContinuousLinearMap - (L s₀).toContinuousLinearMap‖ * ‖a‖ + ‖D s - D s₀‖ * ‖w‖ :=
          add_le_add (ContinuousLinearMap.le_opNorm _ _) (ContinuousLinearMap.le_opNorm _ _)
      _ ≤ ‖(L s).toContinuousLinearMap - (L s₀).toContinuousLinearMap‖ * ‖(a, w)‖ +
          ‖D s - D s₀‖ * ‖(a, w)‖ :=
          add_le_add (mul_le_mul_of_nonneg_left (le_max_left ‖a‖ ‖w‖) (norm_nonneg _))
            (mul_le_mul_of_nonneg_left (le_max_right ‖a‖ ‖w‖) (norm_nonneg _))
      _ = (‖(L s).toContinuousLinearMap - (L s₀).toContinuousLinearMap‖ + ‖D s - D s₀‖) * ‖(a, w)‖ := by
          ring
  linarith

private theorem tendsto_clm_comp {X E F G : Type} [TopologicalSpace X] {s₀ : X}
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    [NormedAddCommGroup G] [NormedSpace ℝ G]
    (A : X → F →L[ℝ] G) (B : X → E →L[ℝ] F)
    (hA : Tendsto A (𝓝 s₀) (𝓝 (A s₀))) (hB : Tendsto B (𝓝 s₀) (𝓝 (B s₀))) :
    Tendsto (fun s => (A s).comp (B s)) (𝓝 s₀) (𝓝 ((A s₀).comp (B s₀))) := by
  rw [Metric.tendsto_nhds] at hA hB ⊢
  intro ε hε
  set M : ℝ := ‖A s₀‖ + 1 + ‖B s₀‖ with hM_def
  have hM : 0 < M := by rw [hM_def]; positivity
  set δ : ℝ := min 1 (ε / (2 * M)) with hδ_def
  have hδ : 0 < δ := lt_min one_pos (div_pos hε (by positivity))
  filter_upwards [hA δ hδ, hB δ hδ] with s hAs hBs
  rw [dist_eq_norm] at hAs hBs ⊢
  have hAs_le : ‖A s‖ ≤ ‖A s₀‖ + 1 := by
    have := norm_sub_norm_le (A s) (A s₀)
    have hδ1 : δ ≤ 1 := min_le_left _ _
    linarith
  have hA_le_M : ‖A s‖ ≤ M := by rw [hM_def]; linarith [norm_nonneg (B s₀)]
  have hB_le_M : ‖B s₀‖ ≤ M := by rw [hM_def]; linarith [norm_nonneg (A s₀)]
  have hsplit : (A s).comp (B s) - (A s₀).comp (B s₀) =
      (A s).comp (B s - B s₀) + (A s - A s₀).comp (B s₀) := by
    ext v; simp [sub_eq_add_neg]; abel
  rw [hsplit]
  have h1 : ‖(A s).comp (B s - B s₀) + (A s - A s₀).comp (B s₀)‖ ≤
      ‖A s‖ * ‖B s - B s₀‖ + ‖A s - A s₀‖ * ‖B s₀‖ :=
    (norm_add_le _ _).trans (add_le_add (ContinuousLinearMap.opNorm_comp_le _ _)
      (ContinuousLinearMap.opNorm_comp_le _ _))
  have h3 : M * δ ≤ ε / 2 := by
    have hδ2 : δ ≤ ε / (2 * M) := min_le_right _ _
    calc M * δ ≤ M * (ε / (2 * M)) := mul_le_mul_of_nonneg_left hδ2 hM.le
      _ = ε / 2 := by field_simp [hM.ne']; ring
  have hstrict : ‖A s‖ * ‖B s - B s₀‖ + ‖A s - A s₀‖ * ‖B s₀‖ < ε := by
    by_cases hA0 : ‖A s‖ = 0
    · by_cases hB0 : ‖B s₀‖ = 0
      · simp [hA0, hB0, hε]
      · have hBpos : 0 < ‖B s₀‖ := lt_of_le_of_ne (norm_nonneg _) (Ne.symm hB0)
        have hlt : ‖A s - A s₀‖ * ‖B s₀‖ < δ * ‖B s₀‖ := mul_lt_mul_of_pos_right hAs hBpos
        have hle : δ * ‖B s₀‖ ≤ M * δ := by rw [mul_comm]; exact mul_le_mul_of_nonneg_right hB_le_M hδ.le
        rw [hA0, zero_mul, zero_add]
        exact (hlt.trans_le (hle.trans h3)).trans (half_lt_self hε)
    · have hApos : 0 < ‖A s‖ := lt_of_le_of_ne (norm_nonneg _) (Ne.symm hA0)
      have hlt : ‖A s‖ * ‖B s - B s₀‖ < ‖A s‖ * δ := mul_lt_mul_of_pos_left hBs hApos
      have hle1 : ‖A s‖ * δ ≤ M * δ := mul_le_mul_of_nonneg_right hA_le_M hδ.le
      have hle2 : ‖A s - A s₀‖ * ‖B s₀‖ ≤ M * δ := by
        rw [mul_comm M δ]
        exact mul_le_mul hAs.le hB_le_M (norm_nonneg _) hδ.le
      calc ‖A s‖ * ‖B s - B s₀‖ + ‖A s - A s₀‖ * ‖B s₀‖
          < M * δ + M * δ := add_lt_add_of_lt_of_le (hlt.trans_le hle1) hle2
        _ ≤ ε / 2 + ε / 2 := add_le_add h3 h3
        _ = ε := add_halves ε
  exact lt_of_le_of_lt h1 hstrict

private theorem tendsto_correct_and_project {X E F : Type} [TopologicalSpace X] {s₀ : X}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]
    (M : X → E →L[ℝ] F) (Q : F →L[ℝ] E)
    (hM : Tendsto M (𝓝 s₀) (𝓝 (M s₀))) (hQ : CanCorrect (M s₀) Q) :
    (∀ᶠ s in 𝓝 s₀, CanCorrect (M s) Q) ∧
    Tendsto (fun s => correct (M s) Q) (𝓝 s₀) (𝓝 (correct (M s₀) Q)) ∧
    Tendsto (fun s => project (M s) (correct (M s) Q)) (𝓝 s₀)
      (𝓝 (project (M s₀) (correct (M s₀) Q))) := by
  have hMQ : Tendsto (fun s => (M s).comp Q) (𝓝 s₀) (𝓝 ((M s₀).comp Q)) :=
    tendsto_clm_comp M (fun _ => Q) hM tendsto_const_nhds
  obtain ⟨e₀, he₀⟩ := hQ
  have hopen : ∀ᶠ s in 𝓝 s₀, CanCorrect (M s) Q := by
    have hmem : Set.range ((↑) : (F ≃L[ℝ] F) → F →L[ℝ] F) ∈ 𝓝 ((M s₀).comp Q) :=
      ContinuousLinearEquiv.isOpen.mem_nhds ⟨e₀, he₀.symm⟩
    filter_upwards [hMQ.eventually hmem] with s ⟨e, he⟩
    exact ⟨e, he.symm⟩
  have hinv : Tendsto (fun s => ((M s).comp Q).inverse) (𝓝 s₀) (𝓝 ((M s₀).comp Q).inverse) := by
    have hcont : ContinuousAt (ContinuousLinearMap.inverse : (F →L[ℝ] F) → F →L[ℝ] F)
        ((M s₀).comp Q) := by
      rw [he₀]
      exact (contDiffAt_map_inverse (𝕜 := ℝ) (n := 0) e₀).continuousAt
    exact hcont.tendsto.comp hMQ
  have hcorr : Tendsto (fun s => correct (M s) Q) (𝓝 s₀) (𝓝 (correct (M s₀) Q)) :=
    tendsto_clm_comp (fun _ => Q) (fun s => ((M s).comp Q).inverse) tendsto_const_nhds hinv
  have hproj : Tendsto (fun s => project (M s) (correct (M s) Q)) (𝓝 s₀)
      (𝓝 (project (M s₀) (correct (M s₀) Q))) :=
    tendsto_const_nhds.sub (tendsto_clm_comp (fun s => correct (M s) Q) M hcorr hM)
  exact ⟨hopen, hcorr, hproj⟩

set_option synthInstance.maxHeartbeats 80000 in
set_option maxHeartbeats 800000 in
/-- Core analytic step: for opaque centres `c₁` at `p₁ s₀` and `c₂` at `p₂ s₀`, the real chart
comparison scalar `r(s)` is continuous at `s₀`; if positive at `s₀`, it is eventually positive. -/
private theorem eventually_scale_pos
    [CompleteSpace W₁] [CompleteSpace Y₁] [CompleteSpace W₂] [CompleteSpace Y₂]
    {a₁ b₁ : Locus W₁ Y₁} {a₂ b₂ : Locus W₂ Y₂}
    (p₁ : Path a₁ b₁) (p₂ : Path a₂ b₂)
    (A : Interval → (W₁ ≃L[ℝ] W₂)) (B : Interval → (Y₁ ≃L[ℝ] Y₂))
    (hconj : ∀ s : Interval, (p₂ s).val = conjugated (p₁ s).val (A s) (B s))
    (s₀ : Interval) (c₁ : Centre (p₁ s₀).val) (c₂ : Centre (p₂ s₀).val)
    (Q₂ : Y₂ →L[ℝ] Aux c₁.dim × W₂)
    (hQ₂ : SplitBy (augmented (p₂ s₀).val ((B s₀).toLinearEquiv.toLinearMap.comp c₁.aux)) Q₂)
    (hr₀ : 0 < c₂.scale c₂.split.canCorrect (p₂ s₀).property
      (conjDet (p₁ s₀).val (p₂ s₀).val (A s₀) (B s₀) (p₁ s₀).property (hconj s₀)
        ((c₁.scale c₁.split.canCorrect (p₁ s₀).property).symm 1)))
    (hBcont : ∀ i : Fin c₁.dim, Tendsto (fun s => B s (c₁.aux (Pi.single i 1))) (𝓝 s₀)
      (𝓝 (B s₀ (c₁.aux (Pi.single i 1)))))
    (m : ℕ) (ev : W₂ →L[ℝ] Aux m)
    (hevinj : ∀ z : stabilizedKernel (p₂ s₀).val c₂.aux,
      z.val.1 = 0 → ev z.val.2 = 0 → z = 0)
    (hevcont : ∀ (w : Interval → W₁) (w₀ : W₁), Tendsto w (𝓝 s₀) (𝓝 w₀) →
      Tendsto (fun s => ev (A s (w s))) (𝓝 s₀) (𝓝 (ev (A s₀ w₀)))) :
    ∀ᶠ s in 𝓝 s₀,
      ∃ (h1 : (p₁ s).val ∈ c₁.domain) (h2 : (p₂ s).val ∈ c₂.domain),
        0 < c₂.scale h2 (p₂ s).property
          (conjDet (p₁ s).val (p₂ s).val (A s) (B s) (p₁ s).property (hconj s)
            ((c₁.scale h1 (p₁ s).property).symm 1)) := by
  obtain ⟨_, hca, _, _, _, _⟩ := determinantFamilyAnalysis
  let Ls : Interval → (Aux c₁.dim →ₗ[ℝ] Y₂) :=
    fun s => (B s).toLinearEquiv.toLinearMap.comp c₁.aux
  have hLs_tendsto : Tendsto (fun s => (Ls s).toContinuousLinearMap) (𝓝 s₀)
      (𝓝 (Ls s₀).toContinuousLinearMap) :=
    tendsto_clm_of_basis_tendsto fun i => hBcont i
  have haug_1 : Tendsto (fun s => augmented (p₁ s).val c₁.aux) (𝓝 s₀)
      (𝓝 (augmented (p₁ s₀).val c₁.aux)) :=
    ((continuous_augmented (W := W₁) c₁.aux).comp
      (continuous_subtype_val.comp p₁.continuous)).continuousAt.tendsto
  have haug_2 : Tendsto (fun s => augmented (p₂ s).val c₂.aux) (𝓝 s₀)
      (𝓝 (augmented (p₂ s₀).val c₂.aux)) :=
    ((continuous_augmented (W := W₂) c₂.aux).comp
      (continuous_subtype_val.comp p₂.continuous)).continuousAt.tendsto
  have haug_s : Tendsto (fun s => augmented (p₂ s).val (Ls s)) (𝓝 s₀)
      (𝓝 (augmented (p₂ s₀).val (Ls s₀))) :=
    tendsto_augmented_Ls (fun s => (p₂ s).val)
      (continuous_subtype_val.comp p₂.continuous).continuousAt.tendsto Ls hLs_tendsto
  obtain ⟨hp₁_mem, _, hproj_c₁⟩ :=
    tendsto_correct_and_project _ c₁.right haug_1 c₁.split.canCorrect
  obtain ⟨hp₂_mem, hcorr_c₂, hproj_c₂⟩ :=
    tendsto_correct_and_project _ c₂.right haug_2 c₂.split.canCorrect
  obtain ⟨hcorr_s, hcorr_Ls, _⟩ :=
    tendsto_correct_and_project _ Q₂ haug_s hQ₂.canCorrect
  have hU : {s : Interval | (p₁ s).val ∈ c₁.domain ∧ (p₂ s).val ∈ c₂.domain ∧
      CanCorrect (augmented (p₂ s).val (Ls s)) Q₂} ∈ 𝓝 s₀ :=
    hp₁_mem.and (hp₂_mem.and hcorr_s)
  let U : Set Interval := {s | (p₁ s).val ∈ c₁.domain ∧ (p₂ s).val ∈ c₂.domain ∧
    CanCorrect (augmented (p₂ s).val (Ls s)) Q₂}
  have hs₀U : s₀ ∈ U := ⟨c₁.split.canCorrect, c₂.split.canCorrect, hQ₂.canCorrect⟩
  letI := stabilized_finite (p₁ s₀).val c₁.aux (p₁ s₀).property
  letI := stabilized_finite (p₂ s₀).val c₂.aux (p₂ s₀).property
  letI := stabilized_finite D₀ (0 : Aux c₁.dim →ₗ[ℝ] V₀) fred₀
  letI := stabilized_finite D₀ (0 : Aux c₂.dim →ₗ[ℝ] V₀) fred₀
  let σ₁ : U → Aux c₁.dim →ₗ[ℝ] Aux c₂.dim × W₂ := fun z =>
    (correct (augmented (p₂ z.val).val c₂.aux) c₂.right).toLinearMap ∘ₗ Ls z.val
  let σ₂ : U → Aux c₂.dim →ₗ[ℝ] Aux c₁.dim × W₂ := fun z =>
    (correct (augmented (p₂ z.val).val (Ls z.val)) Q₂).toLinearMap ∘ₗ c₂.aux
  have hσ₁ : ∀ (z : U) (g : Aux c₁.dim),
      c₂.aux (σ₁ z g).1 + (p₂ z.val).val (σ₁ z g).2 = Ls z.val g := fun z g =>
    (CanCorrect.split z.property.2.1) (Ls z.val g)
  have hσ₂ : ∀ (z : U) (g : Aux c₂.dim),
      Ls z.val (σ₂ z g).1 + (p₂ z.val).val (σ₂ z g).2 = c₂.aux g := fun z g =>
    (CanCorrect.split z.property.2.2) (c₂.aux g)
  obtain ⟨k₁', f₁', y₁, a₁', c₁', hy₁, hY₁⟩ := trivial_frames (Aux c₂.dim)
  obtain ⟨k₂', f₂', y₂, a₂', c₂', hy₂, hY₂⟩ := trivial_frames (Aux c₁.dim)
  let move₁ := fun z : U => (c₁.move z.property.1).trans
      (stabKerConj (p₁ z.val).val (p₂ z.val).val (A z.val) (B z.val) (hconj z.val) c₁.aux)
  let move₂ := fun z : U => c₂.move z.property.2.1
  let s₁ := append c₁.basisK k₁' (LinearEquiv.refl ℝ
    (stabilizedKernel (p₁ s₀).val c₁.aux × stabilizedKernel D₀ (0 : Aux c₂.dim →ₗ[ℝ] V₀)))
  let s₂ := append c₂.basisK k₂' (LinearEquiv.refl ℝ
    (stabilizedKernel (p₂ s₀).val c₂.aux × stabilizedKernel D₀ (0 : Aux c₁.dim →ₗ[ℝ] V₀)))
  let t₁ := append c₁.basisF f₁' (LinearEquiv.refl ℝ (Aux c₁.dim × Aux c₂.dim))
  let t₂ := append c₂.basisF f₂' (LinearEquiv.refl ℝ (Aux c₂.dim × Aux c₁.dim))
  let z₀ : U := ⟨s₀, hs₀U⟩
  let e₁₀ := addEquiv (p₂ s₀).val (Ls s₀) c₂.aux ((Ls s₀).coprod c₂.aux)
      (LinearEquiv.refl ℝ _) (σ₂ z₀) (fun _ => rfl) (hσ₂ z₀)
  let e₂₀ := addEquiv (p₂ s₀).val c₂.aux (Ls s₀) ((Ls s₀).coprod c₂.aux)
      (LinearEquiv.prodComm ℝ _ _) (σ₁ z₀) (fun p => add_comm (Ls s₀ p.2) (c₂.aux p.1)) (hσ₁ z₀)
  let τ := (((move₂ z₀).prod (LinearEquiv.refl ℝ _)).trans e₂₀).trans
      ((((move₁ z₀).prod (LinearEquiv.refl ℝ _)).trans e₁₀).symm)
  let τ' := LinearEquiv.prodComm ℝ (Aux c₁.dim) (Aux c₂.dim)
  let ε₁ : ℝ := (-1) ^ ((Module.finrank ℝ (stabilizedKernel (p₁ s₀).val c₁.aux)
    + Module.finrank ℝ (Aux c₁.dim)) * Module.finrank ℝ (Aux c₂.dim))
  let ε₂ : ℝ := (-1) ^ ((Module.finrank ℝ (stabilizedKernel (p₂ s₀).val c₂.aux)
    + Module.finrank ℝ (Aux c₂.dim)) * Module.finrank ℝ (Aux c₁.dim))
  let rVal : U → ℝ := fun z =>
    c₂.scale z.property.2.1 (p₂ z.val).property
      (conjDet (p₁ z.val).val (p₂ z.val).val (A z.val) (B z.val) (p₁ z.val).property
        (hconj z.val) ((c₁.scale z.property.1 (p₁ z.val).property).symm 1))
  have hrVal_formula : ∀ z : U,
      rVal z = ε₂ * ε₁ * ((push s₂ τ).det s₁ *
        LinearMap.det (kerTrans (p₂ z.val).val (Ls z.val) c₂.aux (σ₁ z) (σ₂ z) (hσ₁ z) (hσ₂ z)
          (move₁ z) (move₂ z) τ).toLinearMap) *
        ((push t₁ τ').det t₂ * LinearMap.det (shearTrans (σ₁ z) (σ₂ z)).toLinearMap) := by
    intro z
    exact scale_formula_pt (p₁ s₀).property (p₂ s₀).property (p₁ z.val).property (p₂ z.val).property
      (A z.val) (B z.val) (hconj z.val) c₁ c₂ z.property.1 z.property.2.1 Q₂
      z.property.2.2 k₁' f₁' y₁ a₁' c₁' hy₁ hY₁ k₂' f₂' y₂ a₂' c₂' hy₂ hY₂ τ
  have hval_tendsto : Tendsto (Subtype.val : U → Interval) (𝓝 z₀) (𝓝 s₀) :=
    continuous_subtype_val.continuousAt.tendsto
  have hσ₁_tendsto : ∀ g : Aux c₁.dim, Tendsto (fun z : U => σ₁ z g) (𝓝 z₀) (𝓝 (σ₁ z₀ g)) := by
    intro g
    have h1 := hcorr_c₂.comp hval_tendsto
    have h2 : Tendsto (fun z : U => Ls z.val g) (𝓝 z₀) (𝓝 (Ls s₀ g)) :=
      (ContinuousLinearMap.apply ℝ Y₂ g).continuous.continuousAt.tendsto.comp
        (hLs_tendsto.comp hval_tendsto)
    exact (isBoundedBilinearMap_apply (𝕜 := ℝ) (E := Y₂) (F := Aux c₂.dim × W₂)
      ).continuous.continuousAt.tendsto.comp (h1.prod_mk_nhds h2)
  have hσ₂_tendsto : ∀ g : Aux c₂.dim, Tendsto (fun z : U => σ₂ z g) (𝓝 z₀) (𝓝 (σ₂ z₀ g)) := fun g =>
    (ContinuousLinearMap.apply ℝ (Aux c₁.dim × W₂) (c₂.aux g)).continuous.continuousAt.tendsto.comp
      (hcorr_Ls.comp hval_tendsto)
  have hT'_tendsto : Tendsto (fun z : U => LinearMap.det (shearTrans (σ₁ z) (σ₂ z)).toLinearMap) (𝓝 z₀)
      (𝓝 (LinearMap.det (shearTrans (σ₁ z₀) (σ₂ z₀)).toLinearMap)) := by
    exact tendsto_det_shear_transition σ₁ σ₂ hσ₁_tendsto hσ₂_tendsto
  let probe : (Aux c₂.dim × W₂) →L[ℝ] (Aux c₂.dim × Aux m) :=
    (ContinuousLinearMap.fst ℝ (Aux c₂.dim) W₂).prod (ev.comp (ContinuousLinearMap.snd ℝ (Aux c₂.dim) W₂))
  let E : U → (stabilizedKernel (p₂ s₀).val c₂.aux →L[ℝ] (Aux c₂.dim × Aux m)) := fun z =>
    probe.comp ((project (augmented (p₂ z.val).val c₂.aux)
      (correct (augmented (p₂ z.val).val c₂.aux) c₂.right)).comp
      (LinearMap.ker (stabilizedValue (p₂ s₀).val c₂.aux)).subtype.toContinuousLinearMap)
  have hE_tendsto : Tendsto E (𝓝 z₀) (𝓝 (E z₀)) :=
    tendsto_clm_comp (fun _ => probe) _ tendsto_const_nhds
      (tendsto_clm_comp _
        (fun _ => (LinearMap.ker (stabilizedValue (p₂ s₀).val c₂.aux)).subtype.toContinuousLinearMap)
        (hproj_c₂.comp hval_tendsto) tendsto_const_nhds)
  have hE_apply : ∀ (z : U) (u : stabilizedKernel (p₂ s₀).val c₂.aux),
      E z u = probe ((move₂ z u).val) := fun _ _ => rfl
  have hE₀_inj : Function.Injective (E z₀) := by
    intro u₁ u₂ h
    have hm : move₂ z₀ = LinearEquiv.refl ℝ _ :=
      LinearEquiv.ext fun z => kernelChange_self c₂.split.canCorrect z
    have hdiff : E z₀ (u₁ - u₂) = 0 := by rw [map_sub, h, sub_self]
    rw [hE_apply, hm] at hdiff
    exact sub_eq_zero.mp (hevinj (u₁ - u₂) (congrArg Prod.fst hdiff) (congrArg Prod.snd hdiff))
  have hT_tendsto : Tendsto
      (fun z : U => LinearMap.det (kerTrans (p₂ z.val).val (Ls z.val) c₂.aux (σ₁ z) (σ₂ z)
        (hσ₁ z) (hσ₂ z) (move₁ z) (move₂ z) τ).toLinearMap) (𝓝 z₀)
      (𝓝 (LinearMap.det (kerTrans (p₂ z₀.val).val (Ls z₀.val) c₂.aux (σ₁ z₀) (σ₂ z₀)
        (hσ₁ z₀) (hσ₂ z₀) (move₁ z₀) (move₂ z₀) τ).toLinearMap)) := by
    exact tendsto_det_kernel_transition (fun z : U => (p₂ z.val).val) (fun z : U => Ls z.val) c₂.aux
      σ₁ σ₂ hσ₁ hσ₂ move₁ move₂ τ ev E hE_tendsto hE_apply hE₀_inj
      (fun k => (continuous_fst : Continuous (Prod.fst : Aux c₁.dim × W₁ → Aux c₁.dim)).continuousAt.tendsto.comp
        ((ContinuousLinearMap.apply ℝ (Aux c₁.dim × W₁) k.val).continuous.continuousAt.tendsto.comp
          (hproj_c₁.comp hval_tendsto)))
      (fun k => by
        let w1 : Interval → W₁ := fun s =>
          (project (augmented (p₁ s).val c₁.aux) (correct (augmented (p₁ s).val c₁.aux) c₁.right) k.val).2
        have hw1 : Tendsto w1 (𝓝 s₀) (𝓝 (w1 s₀)) :=
          continuous_snd.continuousAt.tendsto.comp
            ((ContinuousLinearMap.apply ℝ (Aux c₁.dim × W₁) k.val).continuous.continuousAt.tendsto.comp
              hproj_c₁)
        exact (hevcont w1 (w1 s₀) hw1).comp hval_tendsto)
      hσ₁_tendsto hσ₂_tendsto
  have hrVal_tendsto : Tendsto (fun z : U => rVal z) (𝓝 z₀) (𝓝 (rVal z₀)) := by
    simp_rw [hrVal_formula]
    exact (tendsto_const_nhds.mul (tendsto_const_nhds.mul hT_tendsto)).mul
      (tendsto_const_nhds.mul hT'_tendsto)
  have hposU := eventually_pos_of_tendsto_subtype hU hs₀U rVal hrVal_tendsto hr₀
  filter_upwards [hposU] with s ⟨hsU, hpos⟩
  exact ⟨hsU.1, hsU.2.1, hpos⟩

/-- Local continuity of the pointwise conjugation lift at a single point `s₀`. -/
theorem continuousAt_conjLift
    [CompleteSpace W₁] [CompleteSpace Y₁] [CompleteSpace W₂] [CompleteSpace Y₂]
    {a₁ b₁ : Locus W₁ Y₁} {a₂ b₂ : Locus W₂ Y₂}
    (p₁ : Path a₁ b₁) (p₂ : Path a₂ b₂)
    (A : Interval → (W₁ ≃L[ℝ] W₂)) (B : Interval → (Y₁ ≃L[ℝ] Y₂))
    (hconj : ∀ s : Interval, (p₂ s).val = conjugated (p₁ s).val (A s) (B s))
    (u₁ : Interval → IntegralTotal W₁ Y₁)
    (hu₁ : @Continuous Interval (IntegralTotal W₁ Y₁) inferInstance (integralTopology W₁ Y₁) u₁)
    (hproj₁ : ∀ s, (u₁ s).1 = p₁ s)
    (s₀ : Interval)
    (n : ℕ) (L : Aux n →ₗ[ℝ] Y₁)
    (hLsurj : Function.Surjective (stabilizedValue (p₁ s₀).val L))
    (hBcont : ∀ i : Fin n, Tendsto (fun s => B s (L (Pi.single i 1))) (𝓝 s₀)
      (𝓝 (B s₀ (L (Pi.single i 1)))))
    (m : ℕ) (ev : W₂ →L[ℝ] Aux m)
    (hevinj : ∀ z : stabilizedKernel (p₂ s₀).val ((B s₀).toLinearEquiv.toLinearMap.comp L),
      z.val.1 = 0 → ev z.val.2 = 0 → z = 0)
    (hevcont : ∀ (w : Interval → W₁) (w₀ : W₁), Tendsto w (𝓝 s₀) (𝓝 w₀) →
      Tendsto (fun s => ev (A s (w s))) (𝓝 s₀) (𝓝 (ev (A s₀ w₀)))) :
    letI := integralTopology W₂ Y₂
    ContinuousAt (fun s : Interval =>
      (⟨p₂ s, conjOrient (p₁ s).val (p₂ s).val (A s) (B s) (p₁ s).property (hconj s)
        (cast (congrArg (fun x : Locus W₁ Y₁ => fredholmOrientation x.val) (hproj₁ s)) (u₁ s).2)⟩ :
        IntegralTotal W₂ Y₂)) s₀ := by
  letI : TopologicalSpace (IntegralTotal W₁ Y₁) := integralTopology W₁ Y₁
  letI : TopologicalSpace (IntegralTotal W₂ Y₂) := integralTopology W₂ Y₂
  classical
  obtain ⟨_, hca, _, _, _, _⟩ := determinantFamilyAnalysis
  obtain ⟨Q₁, hQ₁⟩ := (hca W₁ Y₁).2.2.2.2 (p₁ s₀).val (p₁ s₀).property n L hLsurj
  letI := stabilized_finite (p₁ s₀).val L (p₁ s₀).property
  let c₁ : Centre (p₁ s₀).val :=
    ⟨n, L, Q₁, hQ₁, Module.finBasis ℝ _, Module.finBasis ℝ _⟩
  let c₂ : Centre (p₂ s₀).val := pushCentreEq c₁ (A s₀) (B s₀) (hconj s₀)
  have hr₀ : 0 < c₂.scale c₂.split.canCorrect (p₂ s₀).property
      (conjDet (p₁ s₀).val (p₂ s₀).val (A s₀) (B s₀) (p₁ s₀).property (hconj s₀)
        ((c₁.scale c₁.split.canCorrect (p₁ s₀).property).symm 1)) := by
    rw [pushCentreEq_scale_self c₁ (A s₀) (B s₀) (p₁ s₀).property (p₂ s₀).property (hconj s₀),
      LinearEquiv.apply_symm_apply]
    exact zero_lt_one
  have hscale_pos := eventually_scale_pos p₁ p₂ A B hconj s₀ c₁ c₂ c₂.right c₂.split hr₀
    hBcont m ev hevinj hevcont
  have hp₂_mem : ∀ᶠ s in 𝓝 s₀, (p₂ s).val ∈ c₂.domain :=
    ((domain_open hca c₂).preimage (continuous_subtype_val.comp p₂.continuous)).mem_nhds
      c₂.split.canCorrect
  let k₀ : ℤ := c₁.integer c₁.split.canCorrect (p₁ s₀).property
    (cast (congrArg (fun x : Locus W₁ Y₁ => fredholmOrientation x.val) (hproj₁ s₀)) (u₁ s₀).2)
  have hu₁_cont_c₁ : ∀ᶠ s in 𝓝 s₀,
      ∃ h1 : (p₁ s).val ∈ c₁.domain,
        c₁.integer h1 (p₁ s).property
          (cast (congrArg (fun x : Locus W₁ Y₁ => fredholmOrientation x.val) (hproj₁ s)) (u₁ s).2) =
        k₀ := by
    have hemb₁ := integralPoint_openEmbedding hca (p₁ s₀) c₁
    have hopen : IsOpen (c₁.integralPoint '' (Set.univ ×ˢ ({k₀} : Set ℤ))) :=
      hemb₁.isOpenMap _ (isOpen_univ.prod (isOpen_discrete _))
    have hmem₀ : u₁ s₀ ∈ c₁.integralPoint '' (Set.univ ×ˢ ({k₀} : Set ℤ)) := by
      refine ⟨(⟨p₁ s₀, c₁.split.canCorrect⟩, k₀), ⟨trivial, rfl⟩, ?_⟩
      unfold Centre.integralPoint
      refine Sigma.ext (hproj₁ s₀).symm ?_
      have hcast : ∀ {a b : Locus W₁ Y₁} (hab : a = b) (x : fredholmOrientation a.val),
          HEq (cast (congrArg (fun q : Locus W₁ Y₁ => fredholmOrientation q.val) hab) x) x := by
        intro a b hab x; subst hab; rfl
      have hinv : (c₁.integer c₁.split.canCorrect (p₁ s₀).property).symm k₀ =
          cast (congrArg (fun x : Locus W₁ Y₁ => fredholmOrientation x.val) (hproj₁ s₀)) (u₁ s₀).2 :=
        LinearEquiv.symm_apply_apply _ _
      rw [hinv]
      exact hcast (hproj₁ s₀) (u₁ s₀).2
    filter_upwards [hu₁.continuousAt.preimage_mem_nhds (hopen.mem_nhds hmem₀)] with s hs
    obtain ⟨⟨⟨q, hq⟩, k⟩, ⟨_, hk⟩, hEq⟩ := hs
    have hqp : q = p₁ s := (congrArg Sigma.fst hEq).trans (hproj₁ s)
    have h1 : (p₁ s).val ∈ c₁.domain := hqp ▸ hq
    refine ⟨h1, ?_⟩
    have hk' : k = k₀ := hk
    subst hk'
    have hsec : (c₁.integer h1 (p₁ s).property).symm k₀ =
        cast (congrArg (fun x : Locus W₁ Y₁ => fredholmOrientation x.val) (hproj₁ s)) (u₁ s).2 := by
      have hq2 : (⟨p₁ s, (c₁.integer h1 (p₁ s).property).symm k₀⟩ : IntegralTotal W₁ Y₁) = u₁ s := by
        subst hqp
        exact hEq
      have hcast2 : ∀ {a b : Locus W₁ Y₁} (hab : a = b) (x : fredholmOrientation b.val)
          (y : fredholmOrientation a.val),
          (⟨b, x⟩ : IntegralTotal W₁ Y₁) = ⟨a, y⟩ →
          x = cast (congrArg (fun q : Locus W₁ Y₁ => fredholmOrientation q.val) hab) y := by
        intro a b hab x y h; subst hab; cases h; rfl
      exact hcast2 (hproj₁ s) _ _ hq2
    rw [← hsec, LinearEquiv.apply_symm_apply]
  let g₂ : Interval → c₂.patch := fun s =>
    if h2 : (p₂ s).val ∈ c₂.domain then ⟨p₂ s, h2⟩ else ⟨p₂ s₀, c₂.split.canCorrect⟩
  have hcont_chart : ContinuousAt (fun s : Interval => c₂.integralPoint (g₂ s, k₀)) s₀ := by
    have hcont_pt : Continuous c₂.integralPoint :=
      (integralPoint_openEmbedding hca (p₂ s₀) c₂).continuous
    have hsub : ContinuousAt g₂ s₀ := by
      rw [ContinuousAt, tendsto_subtype_rng]
      have hp₂_at : Tendsto p₂ (𝓝 s₀) (𝓝 (p₂ s₀)) := p₂.continuous.continuousAt
      have heq0 : (g₂ s₀).val = p₂ s₀ := by
        dsimp only [g₂]; split_ifs <;> rfl
      rw [heq0]
      refine hp₂_at.congr' ?_
      filter_upwards [hp₂_mem] with s hs
      dsimp only [g₂]; rw [dif_pos hs]
    have hpair : ContinuousAt (fun s : Interval => (g₂ s, k₀)) s₀ := by
      rw [ContinuousAt, nhds_prod_eq]
      exact hsub.prod_mk tendsto_const_nhds
    exact hcont_pt.continuousAt.comp hpair
  refine hcont_chart.congr ?_
  filter_upwards [hp₂_mem, hscale_pos, hu₁_cont_c₁] with s hs₂ ⟨h1, h2, hpos⟩ ⟨h1', hk⟩
  have hif : g₂ s = ⟨p₂ s, h2⟩ := dif_pos hs₂
  rw [hif]
  unfold Centre.integralPoint
  have heq_int : c₂.integer h2 (p₂ s).property
      (conjOrient (p₁ s).val (p₂ s).val (A s) (B s) (p₁ s).property (hconj s)
        (cast (congrArg (fun x : Locus W₁ Y₁ => fredholmOrientation x.val) (hproj₁ s)) (u₁ s).2)) =
      k₀ := by
    rw [integer_eq_one_of_scale_pos c₁ c₂ h1 h2 (p₁ s).property (p₂ s).property (A s) (B s)
      (hconj s) hpos, hk]
  refine Sigma.ext rfl (heq_of_eq ?_)
  rw [← heq_int, LinearEquiv.symm_apply_apply]

private theorem sigma_eq_of_conjOrient {x₁ y₁ : Locus W₁ Y₁} {x₂ y₂ : Locus W₂ Y₂}
    (hx₁ : x₁ = y₁) (hx₂ : x₂ = y₂) (e : W₁ ≃L[ℝ] W₂) (f : Y₁ ≃L[ℝ] Y₂)
    (h₁ : x₂.val = conjugated x₁.val e f) (h₂ : y₂.val = conjugated y₁.val e f)
    {u₁ : IntegralTotal W₁ Y₁} (hproj : u₁.1 = x₁) {v : fredholmOrientation y₁.val}
    (hu : u₁ = ⟨y₁, v⟩) :
    (⟨x₂, conjOrient x₁.val x₂.val e f x₁.property h₁
      (cast (congrArg (fun q : Locus W₁ Y₁ => fredholmOrientation q.val) hproj) u₁.2)⟩ :
      IntegralTotal W₂ Y₂) =
    ⟨y₂, conjOrient y₁.val y₂.val e f y₁.property h₂ v⟩ := by
  subst hx₁
  subst hx₂
  cases u₁
  cases hu
  rfl

/-- Main pointwise-conjugation theorem for `FamilyDet.pathTransport`. -/
theorem pathTransport_eq_of_pointwise_conj
    (h : PathLifting)
    [CompleteSpace W₁] [CompleteSpace Y₁] [CompleteSpace W₂] [CompleteSpace Y₂]
    {a₁ b₁ : Locus W₁ Y₁} {a₂ b₂ : Locus W₂ Y₂}
    (p₁ : Path a₁ b₁) (p₂ : Path a₂ b₂)
    (A : Interval → (W₁ ≃L[ℝ] W₂)) (B : Interval → (Y₁ ≃L[ℝ] Y₂))
    (hconj : ∀ s : Interval, (p₂ s).val = conjugated (p₁ s).val (A s) (B s))
    (hloc : ∀ s₀ : Interval,
      ∃ (n : ℕ) (L : Aux n →ₗ[ℝ] Y₁),
        Function.Surjective (stabilizedValue (p₁ s₀).val L) ∧
        (∀ i : Fin n, Tendsto (fun s => B s (L (Pi.single i 1))) (𝓝 s₀)
          (𝓝 (B s₀ (L (Pi.single i 1))))) ∧
        ∃ (m : ℕ) (ev : W₂ →L[ℝ] Aux m),
          (∀ z : stabilizedKernel (p₂ s₀).val ((B s₀).toLinearEquiv.toLinearMap.comp L),
            z.val.1 = 0 → ev z.val.2 = 0 → z = 0) ∧
          (∀ (w : Interval → W₁) (w₀ : W₁), Tendsto w (𝓝 s₀) (𝓝 w₀) →
            Tendsto (fun s => ev (A s (w s))) (𝓝 s₀) (𝓝 (ev (A s₀ w₀))))) :
    (conjOrient a₁.val a₂.val (A 0) (B 0) a₁.property
        (by simpa [Path.source] using hconj 0)).trans (pathTransport h p₂) =
      (pathTransport h p₁).trans
        (conjOrient b₁.val b₂.val (A 1) (B 1) b₁.property
          (by simpa [Path.target] using hconj 1)) := by
  letI : TopologicalSpace (IntegralTotal W₁ Y₁) := integralTopology W₁ Y₁
  letI : TopologicalSpace (IntegralTotal W₂ Y₂) := integralTopology W₂ Y₂
  apply LinearEquiv.ext
  intro v
  simp only [LinearEquiv.trans_apply]
  obtain ⟨u₁, hu₁, hproj₁, hu₁0, hu₁1⟩ :=
    (pathTransport_spec h p₁ v (pathTransport h p₁ v)).mpr rfl
  let u₂ : Interval → IntegralTotal W₂ Y₂ := fun s =>
    ⟨p₂ s, conjOrient (p₁ s).val (p₂ s).val (A s) (B s) (p₁ s).property (hconj s)
      (cast (congrArg (fun x : Locus W₁ Y₁ => fredholmOrientation x.val) (hproj₁ s)) (u₁ s).2)⟩
  have hu₂ : Continuous u₂ := by
    rw [continuous_iff_continuousAt]
    intro s₀
    obtain ⟨n, L, hLsurj, hBcont, m, ev, hevinj, hevcont⟩ := hloc s₀
    exact continuousAt_conjLift p₁ p₂ A B hconj u₁ hu₁ hproj₁ s₀ n L hLsurj hBcont m ev
      hevinj hevcont
  apply (pathTransport_spec h p₂ _ _).mp
  exact ⟨u₂, hu₂, fun _ => rfl,
    sigma_eq_of_conjOrient p₁.source p₂.source (A 0) (B 0) (hconj 0) _ (hproj₁ 0) hu₁0,
    sigma_eq_of_conjOrient p₁.target p₂.target (A 1) (B 1) (hconj 1) _ (hproj₁ 1) hu₁1⟩

end PointwiseConjugation

end ImplicitAtlas.Impl.Full.XP.Completion.FredholmAnalysis.HoferLocal.PathIndependence.UnitaryLoop.UnitaryReplacement.SameStage
end
