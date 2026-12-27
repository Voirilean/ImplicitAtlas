import ImplicitAtlas.Impl.Full.GW.GromovLocal.Interior.Local
import ImplicitAtlas.Impl.Full.XP.TerminalAnalysis.RecoveredFredholm.Asymptotic.Estimate.Basic

/-!
# The interior estimate on small squares

The unit square of the interior estimate is mapped into a disc by an affine
similarity. With the Poincaré inequality on the square this gives the bound of
the energy density at the centre of a disc by its energy, when the density is
already small.
-/

noncomputable section
open scoped Manifold ContDiff ENNReal NNReal Topology
open Filter Metric Set MeasureTheory

namespace ImplicitAtlas.Impl.Full.GW.GromovLocal.Interior

open ImplicitAtlas.Full ImplicitAtlas.Full.GW
open ImplicitAtlas.Full.EL (BallModel PlaneCoord planeDir localSquare localCentre
  IsUnitBallStructure IsLocalDisc LocalDiscBounds DiscInteriorEstimate)
open ImplicitAtlas.Impl.Full.XP.TerminalAnalysis.RecoveredFredholm.Asymptotic.Estimate
  (interiorEstimateClaim localCentre_coord isCompact_localSquare localCentre_mem_localSquare)

variable {E X : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace X]
  [ChartedSpace E X] {M : ClosedSymplectic E X} {J : TameJ M} {n : ℕ}

/-! ### The square -/

/-- The plane of the interior estimate, identified with `ℂ`. -/
def planeC : PlaneCoord ≃ₗᵢ[ℝ] ℂ := Complex.orthonormalBasisOneI.repr.symm

theorem planeC_dir (i : Fin 2) : planeC (planeDir i) = ![1, Complex.I] i := by
  unfold planeC planeDir
  rw [OrthonormalBasis.repr_symm_single, Complex.coe_orthonormalBasisOneI]

theorem norm_planeDir' (i : Fin 2) : ‖planeDir i‖ = 1 := by simp [planeDir]

/-- The affine similarity sending the unit square into the disc of radius `s`. -/
def squareMap (z : ℂ) (s : ℝ) (p : PlaneCoord) : ℂ := z + s • planeC (p - localCentre)

theorem squareMap_centre (z : ℂ) (s : ℝ) : squareMap z s localCentre = z := by
  simp [squareMap]

theorem norm_sub_centre_lt {p : PlaneCoord} (hp : p ∈ localSquare) : ‖p - localCentre‖ < 1 := by
  have h : ∀ i : Fin 2, p i ∈ Icc (0 : ℝ) 1 → ‖(p - localCentre) i‖ ^ 2 ≤ 1 / 4 := by
    intro i hi
    have e : (p - localCentre) i = p i - 1 / 2 := by
      rw [← localCentre_coord i]; rfl
    rw [e, Real.norm_eq_abs, sq_abs]
    nlinarith [hi.1, hi.2]
  have h0 := h 0 hp.1
  have h1 := h 1 hp.2
  rw [EuclideanSpace.norm_eq, Real.sqrt_lt' one_pos, Fin.sum_univ_two]
  linarith

theorem squareMap_mem (z : ℂ) {s : ℝ} (hs : 0 < s) {p : PlaneCoord} (hp : p ∈ localSquare) :
    squareMap z s p ∈ ball z s := by
  rw [mem_ball, dist_eq_norm]
  show ‖z + s • planeC (p - localCentre) - z‖ < s
  rw [add_sub_cancel_left, norm_smul, Real.norm_of_nonneg hs.le, planeC.norm_map]
  exact mul_lt_of_lt_one_right hs (norm_sub_centre_lt hp)

theorem contDiff_squareMap (z : ℂ) (s : ℝ) : ContDiff ℝ ∞ (squareMap z s) :=
  contDiff_const.add ((planeC.toContinuousLinearEquiv.contDiff.comp
    (contDiff_id.sub contDiff_const)).const_smul s)

theorem hasFDerivAt_squareMap (z : ℂ) (s : ℝ) (p : PlaneCoord) :
    HasFDerivAt (squareMap z s)
      (s • (planeC.toContinuousLinearEquiv : PlaneCoord →L[ℝ] ℂ)) p := by
  have h := (planeC.toContinuousLinearEquiv : PlaneCoord →L[ℝ] ℂ).hasFDerivAt.comp p
    ((hasFDerivAt_id p).sub_const localCentre)
  exact (h.const_smul s).const_add z

theorem fderiv_comp_squareMap {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V] (f : ℂ → V)
    (z : ℂ) (s : ℝ) (p v : PlaneCoord) (hf : DifferentiableAt ℝ f (squareMap z s p)) :
    fderiv ℝ (fun q => f (squareMap z s q)) p v =
      fderiv ℝ f (squareMap z s p) (s • planeC v) := by
  have h := hf.hasFDerivAt.comp p (hasFDerivAt_squareMap z s p)
  have h' : fderiv ℝ (fun q => f (squareMap z s q)) p = _ := h.fderiv
  rw [h']
  rfl

/-! ### Product coordinates on the square -/

/-- Coordinates of the plane as a measurable equivalence with `ℝ × ℝ`. -/
def planeProd : ℝ × ℝ ≃ᵐ PlaneCoord :=
  MeasurableEquiv.finTwoArrow.symm.trans (EuclideanSpace.measurableEquiv (Fin 2)).symm

theorem planeProd_eq (q : ℝ × ℝ) : planeProd q = q.1 • planeDir 0 + q.2 • planeDir 1 := by
  have h0 : planeProd q 0 = q.1 := rfl
  have h1 : planeProd q 1 = q.2 := rfl
  ext i
  fin_cases i
  · show planeProd q 0 = (q.1 • planeDir 0 + q.2 • planeDir 1) 0
    rw [h0]; simp [planeDir]
  · show planeProd q 1 = (q.1 • planeDir 0 + q.2 • planeDir 1) 1
    rw [h1]; simp [planeDir]

theorem continuous_planeProd : Continuous fun q : ℝ × ℝ => planeProd q := by
  simp_rw [planeProd_eq]
  exact (continuous_fst.smul continuous_const).add (continuous_snd.smul continuous_const)

theorem measurePreserving_planeProd : MeasurePreserving planeProd volume volume :=
  ((EuclideanSpace.volume_preserving_measurableEquiv (Fin 2)).symm
    (EuclideanSpace.measurableEquiv (Fin 2))).comp
    ((volume_preserving_finTwoArrow ℝ).symm MeasurableEquiv.finTwoArrow)

theorem preimage_localSquare :
    planeProd ⁻¹' localSquare = Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1 := rfl

/-- Lebesgue measure on the unit interval. -/
def unitMeasure : Measure ℝ := volume.restrict (Icc (0 : ℝ) 1)

instance : IsProbabilityMeasure unitMeasure :=
  ⟨by rw [unitMeasure, Measure.restrict_apply_univ, Real.volume_Icc]; norm_num⟩

theorem restrict_prod_eq : (volume : Measure (ℝ × ℝ)).restrict (Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1)
    = unitMeasure.prod unitMeasure := by
  rw [unitMeasure, Measure.prod_restrict, ← Measure.volume_eq_prod]

theorem integral_localSquare {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V]
    (h : PlaneCoord → V) :
    ∫ p in localSquare, h p = ∫ q, h (planeProd q) ∂(unitMeasure.prod unitMeasure) := by
  rw [← restrict_prod_eq, ← preimage_localSquare]
  exact (measurePreserving_planeProd.setIntegral_preimage_emb
    planeProd.measurableEmbedding h localSquare).symm

theorem volume_localSquare : volume localSquare = 1 := by
  rw [← measurePreserving_planeProd.measure_preimage_equiv localSquare, preimage_localSquare,
    Measure.volume_eq_prod, Measure.prod_prod, Real.volume_Icc]
  norm_num

instance : IsProbabilityMeasure (volume.restrict localSquare) :=
  ⟨by rw [Measure.restrict_apply_univ, volume_localSquare]⟩

theorem integrable_unit_prod {V : Type} [NormedAddCommGroup V] {h : ℝ × ℝ → V}
    (hh : Continuous h) : Integrable h (unitMeasure.prod unitMeasure) := by
  rw [← restrict_prod_eq]
  exact hh.continuousOn.integrableOn_compact (isCompact_Icc.prod isCompact_Icc)

theorem sq_integral_le {α : Type} [MeasurableSpace α] (μ : Measure α) [IsProbabilityMeasure μ]
    {φ : α → ℝ} (h1 : Integrable φ μ) (h2 : Integrable (fun x => φ x ^ 2) μ) :
    (∫ x, φ x ∂μ) ^ 2 ≤ ∫ x, φ x ^ 2 ∂μ := by
  set a := ∫ x, φ x ∂μ with ha
  have h : 0 ≤ ∫ x, (φ x - a) ^ 2 ∂μ := integral_nonneg fun x => sq_nonneg _
  have e : (fun x => (φ x - a) ^ 2) = fun x => φ x ^ 2 - (2 * a) * φ x + a ^ 2 := by
    funext x; ring
  have h3 : Integrable (fun x => (2 * a) * φ x) μ := h1.const_mul _
  have h4 : Integrable (fun x => φ x ^ 2 - (2 * a) * φ x) μ := h2.sub h3
  rw [e, integral_add h4 (integrable_const _), integral_sub h2 h3, integral_mul_left,
    integral_const, measure_univ, ENNReal.one_toReal, one_smul, ← ha] at h
  nlinarith

/-- The Poincaré inequality on the unit square. -/
theorem poincare {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V] [CompleteSpace V]
    (g : PlaneCoord → V) (hg : ∀ x ∈ localSquare, ContDiffAt ℝ ∞ g x) :
    ∫ x in localSquare, ‖g x - ∫ y in localSquare, g y‖ ^ 2 ≤
      2 * ((∫ x in localSquare, ‖fderiv ℝ g x (planeDir 0)‖ ^ 2) +
        ∫ x in localSquare, ‖fderiv ℝ g x (planeDir 1)‖ ^ 2) := by
  set π : ℝ → ℝ := fun t => (projIcc (0 : ℝ) 1 zero_le_one t : ℝ) with hπ
  have hπc : Continuous π := continuous_subtype_val.comp continuous_projIcc
  have hπm : ∀ t, π t ∈ Icc (0 : ℝ) 1 := fun t => (projIcc (0 : ℝ) 1 zero_le_one t).2
  have hπi : ∀ t ∈ Icc (0 : ℝ) 1, π t = t := fun t ht => by
    show ((projIcc (0 : ℝ) 1 zero_le_one t : Icc (0 : ℝ) 1) : ℝ) = t
    rw [projIcc_of_mem zero_le_one ht]
  set P : ℝ × ℝ → PlaneCoord := fun q => planeProd (π q.1, π q.2) with hP
  have hPm : ∀ q, P q ∈ localSquare := fun q => by
    have h : (π q.1, π q.2) ∈ planeProd ⁻¹' localSquare := by
      rw [preimage_localSquare]; exact ⟨hπm _, hπm _⟩
    exact h
  have hPc : Continuous P :=
    continuous_planeProd.comp ((hπc.comp continuous_fst).prod_mk (hπc.comp continuous_snd))
  have hgc : ContinuousOn g localSquare := fun x hx =>
    (hg x hx).continuousAt.continuousWithinAt
  have hDc : ∀ i, ContinuousOn (fun x => fderiv ℝ g x (planeDir i)) localSquare := by
    intro i x hx
    exact ((((hg x hx).fderiv_right (m := ∞) (by exact_mod_cast le_top)).clm_apply
      contDiffAt_const).continuousAt).continuousWithinAt
  set G : ℝ × ℝ → V := fun q => g (P q) with hG
  set d : Fin 2 → ℝ × ℝ → ℝ := fun i q => ‖fderiv ℝ g (P q) (planeDir i)‖ with hd
  have hGc : Continuous G := hgc.comp_continuous hPc hPm
  have hdc : ∀ i, Continuous (d i) := fun i => ((hDc i).comp_continuous hPc hPm).norm
  have hae : ∀ᵐ q ∂(unitMeasure.prod unitMeasure), P q = planeProd q := by
    rw [← restrict_prod_eq]
    refine (ae_restrict_iff' (measurableSet_Icc.prod measurableSet_Icc)).mpr
      (ae_of_all _ fun q hq => ?_)
    show planeProd (π q.1, π q.2) = planeProd q
    rw [hπi _ hq.1, hπi _ hq.2]
  have hconv : ∀ {W : Type} [NormedAddCommGroup W] [NormedSpace ℝ W] (h : PlaneCoord → W),
      ∫ p in localSquare, h p = ∫ q, h (P q) ∂(unitMeasure.prod unitMeasure) := by
    intro W _ _ h
    rw [integral_localSquare]
    refine integral_congr_ae ?_
    filter_upwards [hae] with q hq
    rw [hq]
  rw [hconv (fun x => ‖g x - ∫ y in localSquare, g y‖ ^ 2), hconv g,
    hconv (fun x => ‖fderiv ℝ g x (planeDir 0)‖ ^ 2),
    hconv (fun x => ‖fderiv ℝ g x (planeDir 1)‖ ^ 2)]
  set A : ℝ → ℝ := fun b => ∫ t, d 0 (t, b) ^ 2 ∂unitMeasure with hA
  set B : ℝ → ℝ := fun a => ∫ t, d 1 (a, t) ^ 2 ∂unitMeasure with hB
  have hint : ∀ {h : ℝ → ℝ}, Continuous h → Integrable h unitMeasure := fun hh =>
    hh.continuousOn.integrableOn_compact isCompact_Icc
  have hline : ∀ (φ : ℝ → V) (φ' : ℝ → V) (ψ : ℝ → ℝ), Continuous ψ → (∀ t, 0 ≤ ψ t) →
      (∀ t ∈ Icc (0 : ℝ) 1, HasDerivAt φ (φ' t) t) → ContinuousOn φ' (Icc (0 : ℝ) 1) →
      (∀ t ∈ Icc (0 : ℝ) 1, ‖φ' t‖ = ψ t) → ∀ a ∈ Icc (0 : ℝ) 1, ∀ a' ∈ Icc (0 : ℝ) 1,
      ‖φ a - φ a'‖ ≤ ∫ t, ψ t ∂unitMeasure := by
    intro φ φ' ψ hψ hψ0 hφ hφ' hn a ha a' ha'
    have hsub : uIcc a' a ⊆ Icc (0 : ℝ) 1 := (convex_Icc (0 : ℝ) 1).ordConnected.uIcc_subset ha' ha
    have hsub' : uIoc a' a ⊆ Icc (0 : ℝ) 1 := uIoc_subset_uIcc.trans hsub
    have hftc : ∫ t in a'..a, φ' t = φ a - φ a' :=
      intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t ht => hφ t (hsub ht))
        (hφ'.mono hsub).intervalIntegrable
    rw [← hftc]
    refine intervalIntegral.norm_integral_le_integral_norm_Ioc.trans ?_
    have h1 : ∫ t in uIoc a' a, ‖φ' t‖ = ∫ t in uIoc a' a, ψ t :=
      setIntegral_congr_fun measurableSet_uIoc fun t ht => hn t (hsub' ht)
    rw [h1]
    exact setIntegral_mono_set (hint hψ) (ae_of_all _ hψ0) hsub'.eventuallyLE
  have hder : ∀ (i : Fin 2) (w : PlaneCoord) (t : ℝ), w + t • planeDir i ∈ localSquare →
      HasDerivAt (fun s => g (w + s • planeDir i))
        (fderiv ℝ g (w + t • planeDir i) (planeDir i)) t := by
    intro i w t ht
    have h1 : HasDerivAt (fun s : ℝ => w + s • planeDir i) (planeDir i) t := by
      simpa using ((hasDerivAt_id t).smul_const (planeDir i)).const_add w
    exact ((hg _ ht).differentiableAt (by exact_mod_cast le_top)).hasFDerivAt.comp_hasDerivAt
      t h1
  have hmem : ∀ a ∈ Icc (0 : ℝ) 1, ∀ b ∈ Icc (0 : ℝ) 1, planeProd (a, b) ∈ localSquare := by
    intro a ha b hb
    have h : (a, b) ∈ planeProd ⁻¹' localSquare := by
      rw [preimage_localSquare]; exact ⟨ha, hb⟩
    exact h
  have hPeq : ∀ a ∈ Icc (0 : ℝ) 1, ∀ b ∈ Icc (0 : ℝ) 1, P (a, b) = planeProd (a, b) := by
    intro a ha b hb
    show planeProd (π a, π b) = planeProd (a, b)
    rw [hπi _ ha, hπi _ hb]
  have hfirst : ∀ a ∈ Icc (0 : ℝ) 1, ∀ a' ∈ Icc (0 : ℝ) 1, ∀ b ∈ Icc (0 : ℝ) 1,
      ‖g (planeProd (a, b)) - g (planeProd (a', b))‖ ≤ ∫ t, d 0 (t, b) ∂unitMeasure := by
    intro a ha a' ha' b hb
    have e : ∀ t, planeProd (t, b) = b • planeDir 1 + t • planeDir 0 := fun t => by
      rw [planeProd_eq, add_comm]
    rw [e a, e a']
    have hm : ∀ t ∈ Icc (0 : ℝ) 1, b • planeDir 1 + t • planeDir 0 ∈ localSquare :=
      fun t ht => by rw [← e]; exact hmem t ht b hb
    refine hline _ (fun t => fderiv ℝ g (b • planeDir 1 + t • planeDir 0) (planeDir 0))
      (fun t => d 0 (t, b)) ((hdc 0).comp (continuous_id.prod_mk continuous_const))
      (fun t => norm_nonneg _) (fun t ht => hder 0 _ t (hm t ht)) ?_ ?_ a ha a' ha'
    · exact (hDc 0).comp ((continuous_const.add
        (continuous_id.smul continuous_const)).continuousOn) hm
    · intro t ht
      show _ = ‖fderiv ℝ g (P (t, b)) (planeDir 0)‖
      rw [hPeq t ht b hb, e]
  have hsecond : ∀ a ∈ Icc (0 : ℝ) 1, ∀ b ∈ Icc (0 : ℝ) 1, ∀ b' ∈ Icc (0 : ℝ) 1,
      ‖g (planeProd (a, b)) - g (planeProd (a, b'))‖ ≤ ∫ t, d 1 (a, t) ∂unitMeasure := by
    intro a ha b hb b' hb'
    have e : ∀ t, planeProd (a, t) = a • planeDir 0 + t • planeDir 1 := fun t =>
      planeProd_eq _
    rw [e b, e b']
    have hm : ∀ t ∈ Icc (0 : ℝ) 1, a • planeDir 0 + t • planeDir 1 ∈ localSquare :=
      fun t ht => by rw [← e]; exact hmem a ha t ht
    refine hline _ (fun t => fderiv ℝ g (a • planeDir 0 + t • planeDir 1) (planeDir 1))
      (fun t => d 1 (a, t)) ((hdc 1).comp (continuous_const.prod_mk continuous_id))
      (fun t => norm_nonneg _) (fun t ht => hder 1 _ t (hm t ht)) ?_ ?_ b hb b' hb'
    · exact (hDc 1).comp ((continuous_const.add
        (continuous_id.smul continuous_const)).continuousOn) hm
    · intro t ht
      show _ = ‖fderiv ℝ g (P (a, t)) (planeDir 1)‖
      rw [hPeq a ha t ht, e]
  have hsqA : ∀ b, (∫ t, d 0 (t, b) ∂unitMeasure) ^ 2 ≤ A b := fun b =>
    sq_integral_le unitMeasure (hint ((hdc 0).comp (continuous_id.prod_mk continuous_const)))
      (hint (((hdc 0).comp (continuous_id.prod_mk continuous_const)).pow 2))
  have hsqB : ∀ a, (∫ t, d 1 (a, t) ∂unitMeasure) ^ 2 ≤ B a := fun a =>
    sq_integral_le unitMeasure (hint ((hdc 1).comp (continuous_const.prod_mk continuous_id)))
      (hint (((hdc 1).comp (continuous_const.prod_mk continuous_id)).pow 2))
  have hAc : Continuous A := by
    have h : Continuous (Function.uncurry fun b t : ℝ => d 0 (t, b) ^ 2) :=
      ((hdc 0).comp (continuous_snd.prod_mk continuous_fst)).pow 2
    exact continuous_parametric_integral_of_continuous h isCompact_Icc
  have hBc : Continuous B := by
    have h : Continuous (Function.uncurry fun a t : ℝ => d 1 (a, t) ^ 2) := (hdc 1).pow 2
    exact continuous_parametric_integral_of_continuous h isCompact_Icc
  have hsq : ∀ i, (fun q : ℝ × ℝ => ‖fderiv ℝ g (P q) (planeDir i)‖ ^ 2) = fun q => d i q ^ 2 :=
    fun i => rfl
  rw [hsq 0, hsq 1]
  have hsq0 : Continuous fun q => d 0 q ^ 2 := (hdc 0).pow 2
  have hsq1 : Continuous fun q => d 1 q ^ 2 := (hdc 1).pow 2
  have hIA : ∫ b, A b ∂unitMeasure = ∫ q, d 0 q ^ 2 ∂(unitMeasure.prod unitMeasure) :=
    (integral_prod_symm (fun q => d 0 q ^ 2) (integrable_unit_prod hsq0)).symm
  have hIB : ∫ a, B a ∂unitMeasure = ∫ q, d 1 q ^ 2 ∂(unitMeasure.prod unitMeasure) :=
    (integral_prod (fun q => d 1 q ^ 2) (integrable_unit_prod hsq1)).symm
  have hIsnd : ∫ q : ℝ × ℝ, A q.2 ∂(unitMeasure.prod unitMeasure) = ∫ b, A b ∂unitMeasure := by
    rw [integral_prod_symm (fun q : ℝ × ℝ => A q.2)
      (integrable_unit_prod (hAc.comp continuous_snd))]
    refine integral_congr_ae (ae_of_all _ fun b => ?_)
    show ∫ _, A b ∂unitMeasure = A b
    rw [integral_const, measure_univ, ENNReal.one_toReal, one_smul]
  have hIfst : ∫ q : ℝ × ℝ, B q.1 ∂(unitMeasure.prod unitMeasure) = ∫ a, B a ∂unitMeasure := by
    rw [integral_prod (fun q : ℝ × ℝ => B q.1) (integrable_unit_prod (hBc.comp continuous_fst))]
    refine integral_congr_ae (ae_of_all _ fun a => ?_)
    show ∫ _, B a ∂unitMeasure = B a
    rw [integral_const, measure_univ, ENNReal.one_toReal, one_smul]
  set c := ∫ q, g (P q) ∂(unitMeasure.prod unitMeasure) with hc
  have hIab : ∀ᵐ q ∂(unitMeasure.prod unitMeasure), q ∈ Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1 := by
    rw [← restrict_prod_eq]
    exact ae_restrict_mem (measurableSet_Icc.prod measurableSet_Icc)
  have hpair : ∀ x ∈ Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1, ∀ y ∈ Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1,
      ‖G x - G y‖ ^ 2 ≤ 2 * A x.2 + 2 * B y.1 := by
    rintro ⟨a, b⟩ ⟨ha, hb⟩ ⟨a', b'⟩ ⟨ha', hb'⟩
    show ‖g (P (a, b)) - g (P (a', b'))‖ ^ 2 ≤ 2 * A b + 2 * B a'
    rw [hPeq a ha b hb, hPeq a' ha' b' hb']
    have h1 := hfirst a ha a' ha' b hb
    have h2 := hsecond a' ha' b hb b' hb'
    set α := ∫ t, d 0 (t, b) ∂unitMeasure
    set β := ∫ t, d 1 (a', t) ∂unitMeasure
    have h3 : ‖g (planeProd (a, b)) - g (planeProd (a', b'))‖ ≤ α + β :=
      (norm_sub_le_norm_sub_add_norm_sub _ (g (planeProd (a', b))) _).trans (add_le_add h1 h2)
    have h4 := pow_le_pow_left₀ (norm_nonneg _) h3 2
    have h5 : α ^ 2 ≤ A b := hsqA b
    have h6 : β ^ 2 ≤ B a' := hsqB a'
    nlinarith [sq_nonneg (α - β)]
  have hmain : ∀ x ∈ Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1,
      ‖G x - c‖ ^ 2 ≤ 2 * A x.2 + 2 * ∫ a, B a ∂unitMeasure := by
    intro x hx
    have hGi : Integrable (fun q => G x - G q) (unitMeasure.prod unitMeasure) :=
      integrable_unit_prod (continuous_const.sub hGc)
    have e : G x - c = ∫ q, (G x - G q) ∂(unitMeasure.prod unitMeasure) := by
      rw [integral_sub (integrable_const _) (integrable_unit_prod hGc), integral_const,
        measure_univ, ENNReal.one_toReal, one_smul]
    have hn : Continuous fun q => ‖G x - G q‖ := (continuous_const.sub hGc).norm
    calc ‖G x - c‖ ^ 2 ≤ (∫ q, ‖G x - G q‖ ∂(unitMeasure.prod unitMeasure)) ^ 2 := by
          rw [e]
          exact pow_le_pow_left₀ (norm_nonneg _) (norm_integral_le_integral_norm _) 2
      _ ≤ ∫ q, ‖G x - G q‖ ^ 2 ∂(unitMeasure.prod unitMeasure) :=
          sq_integral_le _ (integrable_unit_prod hn) (integrable_unit_prod (hn.pow 2))
      _ ≤ ∫ q, (2 * A x.2 + 2 * B q.1) ∂(unitMeasure.prod unitMeasure) := by
          refine integral_mono_ae (integrable_unit_prod (hn.pow 2)) (integrable_unit_prod
            (continuous_const.add (continuous_const.mul (hBc.comp continuous_fst)))) ?_
          filter_upwards [hIab] with q hq using hpair x hx q hq
      _ = 2 * A x.2 + 2 * ∫ a, B a ∂unitMeasure := by
          rw [integral_add (integrable_const _)
            (integrable_unit_prod (h := fun q : ℝ × ℝ => 2 * B q.1)
              (continuous_const.mul (hBc.comp continuous_fst))),
            integral_const, measure_univ, ENNReal.one_toReal, one_smul, integral_mul_left, hIfst]
  have hL : Continuous fun q => ‖G q - c‖ ^ 2 := ((hGc.sub continuous_const).norm).pow 2
  have hR : Continuous fun q : ℝ × ℝ => 2 * A q.2 + 2 * ∫ a, B a ∂unitMeasure :=
    (continuous_const.mul (hAc.comp continuous_snd)).add continuous_const
  calc ∫ q, ‖g (P q) - c‖ ^ 2 ∂(unitMeasure.prod unitMeasure)
      ≤ ∫ q, (2 * A q.2 + 2 * ∫ a, B a ∂unitMeasure) ∂(unitMeasure.prod unitMeasure) := by
        refine integral_mono_ae (integrable_unit_prod hL) (integrable_unit_prod hR) ?_
        filter_upwards [hIab] with q hq using hmain q hq
    _ = 2 * ((∫ q, d 0 q ^ 2 ∂(unitMeasure.prod unitMeasure)) +
          ∫ q, d 1 q ^ 2 ∂(unitMeasure.prod unitMeasure)) := by
        rw [integral_add (integrable_unit_prod
          (h := fun q : ℝ × ℝ => 2 * A q.2) (continuous_const.mul (hAc.comp continuous_snd)))
          (integrable_const _), integral_mul_left, hIsnd, integral_const, measure_univ,
          ENNReal.one_toReal, one_smul, hIA, hIB, mul_add]

end ImplicitAtlas.Impl.Full.GW.GromovLocal.Interior
