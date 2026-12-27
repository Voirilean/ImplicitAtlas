import ImplicitAtlas.Impl.Full.GW.GromovEnergyBound.Source
import Mathlib.Geometry.Manifold.PartitionOfUnity
import Mathlib.MeasureTheory.Function.Jacobian

/-! Uniform energy bound for stable maps representing a fixed homology class: the energy of
each such map equals one number computed from a cycle representing the class. -/

set_option maxSynthPendingDepth 3

noncomputable section
open scoped Manifold ContDiff Topology ENNReal NNReal
open Set Metric Filter MeasureTheory VFC

namespace ImplicitAtlas.Impl.Full.GW.GromovEnergyBound.Basic

open ImplicitAtlas.Full ImplicitAtlas.Full.GW
open ImplicitAtlas.Full.AN.SingHom
open ImplicitAtlas.Impl.Full.GW.GromovEnergyBound.Forms
open ImplicitAtlas.Impl.Full.GW.GromovEnergyBound.Chains
open ImplicitAtlas.Impl.Full.GW.GromovEnergyBound.Target
open ImplicitAtlas.Impl.Full.GW.GromovEnergyBound.Source
open ImplicitAtlas.Impl.Full.GW.GromovBubbling.Neck (CR cr_of_normalization det_smulRight)

/-! ### Faces of low-dimensional simplices -/

theorem ev_dL3 {Y : Type} [TopologicalSpace Y] (V : Y → Y → Y → ℝ) (t : C(DeltaQ 3, Y)) :
    ev (fun σ : C(DeltaQ 2, Y) => V (σ (vtx 2 0)) (σ (vtx 2 1)) (σ (vtx 2 2)))
      (dL 2 (simplexChain t 1)) =
    V (t (vtx 3 1)) (t (vtx 3 2)) (t (vtx 3 3)) - V (t (vtx 3 0)) (t (vtx 3 2)) (t (vtx 3 3)) +
      V (t (vtx 3 0)) (t (vtx 3 1)) (t (vtx 3 3)) -
      V (t (vtx 3 0)) (t (vtx 3 1)) (t (vtx 3 2)) := by
  have hs : ∀ (i : Fin 4) (l : Fin 3),
      (t.comp (BarySubdiv.cofaceTop 2 i)) (vtx 2 l) = t (vtx 3 (i.succAbove l)) := by
    intro i l
    rw [ContinuousMap.comp_apply, cofaceTop_vtx]
  have h4 : ∀ f : Fin (2 + 2) → ℝ, ∑ i, f i = f 0 + f 1 + f 2 + f 3 := fun f => Fin.sum_univ_four f
  rw [dL_simplex, map_sum]
  simp only [_root_.map_smul, ev_simplex, hs]
  rw [h4]
  have a00 : (0 : Fin 4).succAbove (0 : Fin 3) = 1 := rfl
  have a01 : (0 : Fin 4).succAbove (1 : Fin 3) = 2 := rfl
  have a02 : (0 : Fin 4).succAbove (2 : Fin 3) = 3 := rfl
  have a10 : (1 : Fin 4).succAbove (0 : Fin 3) = 0 := rfl
  have a11 : (1 : Fin 4).succAbove (1 : Fin 3) = 2 := rfl
  have a12 : (1 : Fin 4).succAbove (2 : Fin 3) = 3 := rfl
  have a20 : (2 : Fin 4).succAbove (0 : Fin 3) = 0 := rfl
  have a21 : (2 : Fin 4).succAbove (1 : Fin 3) = 1 := rfl
  have a22 : (2 : Fin 4).succAbove (2 : Fin 3) = 3 := rfl
  have a30 : (3 : Fin 4).succAbove (0 : Fin 3) = 0 := rfl
  have a31 : (3 : Fin 4).succAbove (1 : Fin 3) = 1 := rfl
  have a32 : (3 : Fin 4).succAbove (2 : Fin 3) = 2 := rfl
  rw [a00, a01, a02, a10, a11, a12, a20, a21, a22, a30, a31, a32]
  have e0 : ((0 : Fin 4) : ℕ) = 0 := rfl
  have e1 : ((1 : Fin 4) : ℕ) = 1 := rfl
  have e2 : ((2 : Fin 4) : ℕ) = 2 := rfl
  have e3 : ((3 : Fin 4) : ℕ) = 3 := rfl
  rw [e0, e1, e2, e3]
  simp only [Rat.smul_def]
  push_cast
  ring

theorem ev_dL2 {Y : Type} [TopologicalSpace Y] (W : Y → Y → ℝ) (σ : C(DeltaQ 2, Y)) :
    ev (fun e : C(DeltaQ 1, Y) => W (e (vtx 1 0)) (e (vtx 1 1))) (dL 1 (simplexChain σ 1)) =
    W (σ (vtx 2 1)) (σ (vtx 2 2)) - W (σ (vtx 2 0)) (σ (vtx 2 2)) +
      W (σ (vtx 2 0)) (σ (vtx 2 1)) := by
  have hs : ∀ (i : Fin 3) (l : Fin 2),
      (σ.comp (BarySubdiv.cofaceTop 1 i)) (vtx 1 l) = σ (vtx 2 (i.succAbove l)) := by
    intro i l
    rw [ContinuousMap.comp_apply, cofaceTop_vtx]
  have h3 : ∀ f : Fin (1 + 2) → ℝ, ∑ i, f i = f 0 + f 1 + f 2 := fun f => Fin.sum_univ_three f
  rw [dL_simplex, map_sum]
  simp only [_root_.map_smul, ev_simplex, hs]
  rw [h3]
  have a00 : (0 : Fin 3).succAbove (0 : Fin 2) = 1 := rfl
  have a01 : (0 : Fin 3).succAbove (1 : Fin 2) = 2 := rfl
  have a10 : (1 : Fin 3).succAbove (0 : Fin 2) = 0 := rfl
  have a11 : (1 : Fin 3).succAbove (1 : Fin 2) = 2 := rfl
  have a20 : (2 : Fin 3).succAbove (0 : Fin 2) = 0 := rfl
  have a21 : (2 : Fin 3).succAbove (1 : Fin 2) = 1 := rfl
  rw [a00, a01, a10, a11, a20, a21]
  have e0 : ((0 : Fin 3) : ℕ) = 0 := rfl
  have e1 : ((1 : Fin 3) : ℕ) = 1 := rfl
  have e2 : ((2 : Fin 3) : ℕ) = 2 := rfl
  rw [e0, e1, e2]
  simp only [Rat.smul_def]
  push_cast
  ring

/-- Loops over three collinear points vanish. -/
theorem loop_collinear {β : ℂ → ℂ →L[ℝ] ℝ} (hβ : ContDiff ℝ 1 β) {g : ℂ → ℝ}
    (hg : Continuous g) (hd : ∀ y u v, fderiv ℝ β y u v - fderiv ℝ β y v u = g y * det2 u v)
    (P Q : ℂ) (s0 s1 s2 : ℝ) :
    loop β (P + s0 • (Q - P)) (P + s1 • (Q - P)) (P + s2 • (Q - P)) = 0 := by
  rw [green_triangle hβ hg hd]
  have h : det2 (P + s1 • (Q - P) - (P + s0 • (Q - P))) (P + s2 • (Q - P) - (P + s0 • (Q - P))) =
      0 := by
    simp only [det2, Complex.sub_re, Complex.add_re, Complex.real_smul, Complex.mul_re,
      Complex.ofReal_re, Complex.ofReal_im, Complex.sub_im, Complex.add_im, Complex.mul_im,
      zero_mul, sub_zero, add_zero]
    ring
  simp only [h, mul_zero, MeasureTheory.integral_zero]

/-! ### The localised energy densities -/

variable {E X : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [MetricSpace X]
  [ChartedSpace E X] [IsManifold 𝓘(ℝ, E) ∞ X] [FiniteDimensional ℝ E]
  {M : ClosedSymplectic E X} (J : TameJ M)
variable (S : AN.NormalizingSurface) (f : S.carrier → X)

def gfun (q : S.carrier) (ρ : S.carrier → ℝ) : ℂ → ℝ :=
  (chartAt ℂ q).target.indicator fun y => ρ ((chartAt ℂ q).symm y) * en J S f q y

theorem gfun_eq (q : S.carrier) (ρ : S.carrier → ℝ) {y : ℂ} (hy : y ∈ (chartAt ℂ q).target) :
    gfun J S f q ρ y = ρ ((chartAt ℂ q).symm y) * en J S f q y :=
  indicator_of_mem hy _

theorem gfun_zero (q : S.carrier) (ρ : S.carrier → ℝ) {y : ℂ}
    (hy : y ∉ chartAt ℂ q '' tsupport ρ) : gfun J S f q ρ y = 0 := by
  by_cases h : y ∈ (chartAt ℂ q).target
  · rw [gfun_eq J S f q ρ h, image_eq_zero_of_nmem_tsupport (f := ρ), zero_mul]
    exact fun hc => hy ⟨_, hc, (chartAt ℂ q).right_inv h⟩
  · exact indicator_of_not_mem h _

theorem compact_image (q : S.carrier) (ρ : S.carrier → ℝ)
    (hK : tsupport ρ ⊆ (chartAt ℂ q).source) : IsCompact (chartAt ℂ q '' tsupport ρ) :=
  (isClosed_tsupport ρ).isCompact.image_of_continuousOn ((chartAt ℂ q).continuousOn.mono hK)

variable (hf : ContMDiff 𝓘(ℝ, ℂ) 𝓘(ℝ, E) ∞ f) (hcr : ∀ z, CR J f z)
include hf hcr

theorem gfun_smooth (q : S.carrier) (ρ : S.carrier → ℝ)
    (hρ : ContMDiff 𝓘(ℝ, ℂ) 𝓘(ℝ, ℝ) ∞ ρ) (hK : tsupport ρ ⊆ (chartAt ℂ q).source) :
    ContDiff ℝ 1 (gfun J S f q ρ) := by
  refine contDiff_iff_contDiffAt.2 fun y => ?_
  by_cases hy : y ∈ (chartAt ℂ q).target
  · have h1 : ContMDiffAt 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) ∞ (chartAt ℂ q).symm y :=
      (contMDiffOn_chart_symm (I := 𝓘(ℝ, ℂ)) (n := ∞) (x := q)).contMDiffAt
        ((chartAt ℂ q).open_target.mem_nhds hy)
    have h2 : ContDiffAt ℝ ∞ (fun y => ρ ((chartAt ℂ q).symm y)) y := by
      have h : ContMDiffAt 𝓘(ℝ, ℂ) 𝓘(ℝ, ℝ) ∞ (fun y => ρ ((chartAt ℂ q).symm y)) y :=
        (hρ _).comp y h1
      exact h.contDiffAt
    refine ((h2.of_le (by exact_mod_cast le_top)).mul
      (en_smooth J S f hf hcr q hy)).congr_of_eventuallyEq ?_
    filter_upwards [(chartAt ℂ q).open_target.mem_nhds hy] with z hz
    exact gfun_eq J S f q ρ hz
  · have h : y ∉ chartAt ℂ q '' tsupport ρ := by
      rintro ⟨x, hx, rfl⟩
      exact hy ((chartAt ℂ q).map_source (hK hx))
    refine (contDiffAt_const (c := (0 : ℝ))).congr_of_eventuallyEq ?_
    filter_upwards [(compact_image S q ρ hK).isClosed.isOpen_compl.mem_nhds h] with z hz
    exact gfun_zero J S f q ρ hz

theorem gfun_nonneg (q : S.carrier) (ρ : S.carrier → ℝ) (hρ : ∀ x, 0 ≤ ρ x) (y : ℂ) :
    0 ≤ gfun J S f q ρ y :=
  indicator_nonneg (fun _ _ => mul_nonneg (hρ _) (en_nonneg J S f hf hcr q _)) y

theorem gfun_integrable (q : S.carrier) (ρ : S.carrier → ℝ)
    (hρ : ContMDiff 𝓘(ℝ, ℂ) 𝓘(ℝ, ℝ) ∞ ρ) (hK : tsupport ρ ⊆ (chartAt ℂ q).source) :
    Integrable (gfun J S f q ρ) :=
  (gfun_smooth J S f hf hcr q ρ hρ hK).continuous.integrable_of_hasCompactSupport
    (HasCompactSupport.intro (compact_image S q ρ hK) fun _ hy => gfun_zero J S f q ρ hy)

/-- The energy is at most the total mass of the localised densities. -/
theorem energy_le {ι : Type} [Fintype ι] (q : ι → S.carrier) (ρ : ι → S.carrier → ℝ)
    (hρs : ∀ j, ContMDiff 𝓘(ℝ, ℂ) 𝓘(ℝ, ℝ) ∞ (ρ j)) (hρ0 : ∀ j x, 0 ≤ ρ j x)
    (hρ1 : ∀ x, ∑ j, ρ j x = 1) (hK : ∀ j, tsupport (ρ j) ⊆ (chartAt ℂ (q j)).source) :
    surfaceEnergy J S f univ ≤ ENNReal.ofReal (∑ j, ∫ y, gfun J S f (q j) (ρ j) y) := by
  classical
  unfold surfaceEnergy
  refine iSup_le fun t => iSup_le fun V => iSup_le fun h1 => iSup_le fun h2 => ?_
  set s : S.carrier → ι → Set ℂ := fun z j =>
    V z ∩ (chartAt ℂ z).symm ⁻¹' (chartAt ℂ (q j)).source with hs
  set τ : S.carrier → ι → ℂ → ℂ := fun z j => chartAt ℂ (q j) ∘ (chartAt ℂ z).symm with hτ
  have hsm : ∀ z ∈ t, ∀ j, MeasurableSet (s z j) := by
    intro z hz j
    have h : s z j = V z ∩ ((chartAt ℂ z).target ∩
        (chartAt ℂ z).symm ⁻¹' (chartAt ℂ (q j)).source) := by
      ext w
      exact ⟨fun hw => ⟨hw.1, (h1 z hz).2.1 hw.1, hw.2⟩, fun hw => ⟨hw.1, hw.2.2⟩⟩
    rw [h]
    exact (h1 z hz).1.inter
      ((chartAt ℂ z).isOpen_inter_preimage_symm (chartAt ℂ (q j)).open_source).measurableSet
  have hinj : ∀ z ∈ t, ∀ j, InjOn (τ z j) (s z j) := by
    intro z hz j a ha b hb hab
    have h := (chartAt ℂ (q j)).injOn ha.2 hb.2 hab
    exact (chartAt ℂ z).symm.injOn ((h1 z hz).2.1 ha.1) ((h1 z hz).2.1 hb.1) h
  have hτd : ∀ z ∈ t, ∀ j, ∀ w ∈ s z j, DifferentiableAt ℂ (τ z j) w := by
    intro z hz j w hw
    have ho : IsOpen ((chartAt ℂ z).target ∩
        (chartAt ℂ z).symm ⁻¹' (chartAt ℂ (q j)).source) :=
      (chartAt ℂ z).isOpen_inter_preimage_symm (chartAt ℂ (q j)).open_source
    exact (ImplicitAtlas.Impl.Full.GW.GromovEnergyGap.Basic.holo_trans S z (q j)).differentiableAt
      (ho.mem_nhds ⟨(h1 z hz).2.1 hw.1, hw.2⟩)
  have hterm : ∀ z ∈ t, ∀ j, ∫⁻ w in V z, ENNReal.ofReal (ρ j ((chartAt ℂ z).symm w) *
      en J S f z w) = ∫⁻ y in τ z j '' s z j, ENNReal.ofReal (gfun J S f (q j) (ρ j) y) := by
    intro z hz j
    have hcut : ∫⁻ w in V z, ENNReal.ofReal (ρ j ((chartAt ℂ z).symm w) * en J S f z w) =
        ∫⁻ w in s z j, ENNReal.ofReal (ρ j ((chartAt ℂ z).symm w) * en J S f z w) := by
      rw [← lintegral_indicator (h1 z hz).1, ← lintegral_indicator (hsm z hz j)]
      refine lintegral_congr fun w => ?_
      by_cases hw : w ∈ V z
      · rw [indicator_of_mem hw]
        by_cases hw' : w ∈ s z j
        · rw [indicator_of_mem hw']
        · have h0 : ρ j ((chartAt ℂ z).symm w) = 0 :=
            image_eq_zero_of_nmem_tsupport fun hc => hw' ⟨hw, hK j hc⟩
          rw [indicator_of_not_mem hw', h0, zero_mul, ENNReal.ofReal_zero]
      · rw [indicator_of_not_mem hw, indicator_of_not_mem fun hc => hw hc.1]
    rw [hcut, lintegral_image_eq_lintegral_abs_det_fderiv_mul volume (hsm z hz j)
      (f := τ z j) (f' := fun w => (((1 : ℂ →L[ℂ] ℂ).smulRight
        (deriv (τ z j) w)).restrictScalars ℝ))
      (fun w hw => ((hτd z hz j w hw).hasDerivAt.hasFDerivAt.restrictScalars ℝ).hasFDerivWithinAt)
      (hinj z hz j)]
    refine setLIntegral_congr_fun (hsm z hz j) (Eventually.of_forall fun w hw => ?_)
    have hwt : w ∈ (chartAt ℂ z).target := (h1 z hz).2.1 hw.1
    have hτt : τ z j w ∈ (chartAt ℂ (q j)).target := (chartAt ℂ (q j)).map_source hw.2
    have hback : (chartAt ℂ (q j)).symm (τ z j w) = (chartAt ℂ z).symm w :=
      (chartAt ℂ (q j)).left_inv hw.2
    have htr : en J S f z w = Complex.normSq (deriv (τ z j) w) * en J S f (q j) (τ z j w) :=
      en_transition J S f hf hcr z (q j) hwt hw.2
    rw [det_smulRight, abs_of_nonneg (sq_nonneg _), ← ENNReal.ofReal_mul (sq_nonneg _),
      gfun_eq J S f (q j) (ρ j) hτt, hback, htr, Complex.normSq_eq_abs, ← Complex.norm_eq_abs]
    congr 1
    ring
  have hdisj : ∀ j, (t : Set S.carrier).PairwiseDisjoint fun z => τ z j '' s z j := by
    intro j a ha b hb hab
    refine Set.disjoint_left.2 ?_
    rintro y ⟨v, hv, rfl⟩ ⟨u, hu, huv⟩
    have h := (chartAt ℂ (q j)).injOn hu.2 hv.2 huv
    exact Set.disjoint_left.1 (h2 ha hb hab) ⟨v, hv.1, rfl⟩ ⟨u, hu.1, h⟩
  have hsplit : ∀ z ∈ t, localEnergy J (f ∘ (chartAt ℂ z).symm) (V z) =
      ∑ j, ∫⁻ w in V z, ENNReal.ofReal (ρ j ((chartAt ℂ z).symm w) * en J S f z w) := by
    intro z hz
    have hm : ∀ j, AEMeasurable (fun w => ENNReal.ofReal (ρ j ((chartAt ℂ z).symm w) *
        en J S f z w)) (volume.restrict (V z)) := by
      intro j
      have hc : ContinuousOn (fun w => ρ j ((chartAt ℂ z).symm w) * en J S f z w)
          (chartAt ℂ z).target := by
        refine ContinuousOn.mul ((hρs j).continuous.comp_continuousOn
          (chartAt ℂ z).continuousOn_symm) fun w hw => ?_
        exact (en_smooth J S f hf hcr z hw).continuousAt.continuousWithinAt
      exact ENNReal.measurable_ofReal.comp_aemeasurable
        ((hc.aemeasurable (chartAt ℂ z).open_target.measurableSet).mono_measure
          (Measure.restrict_mono (h1 z hz).2.1 le_rfl))
    rw [← lintegral_finset_sum' _ fun j _ => hm j]
    unfold localEnergy
    refine setLIntegral_congr_fun (h1 z hz).1 (Eventually.of_forall fun w _ => ?_)
    rw [← ENNReal.ofReal_sum_of_nonneg fun j _ => mul_nonneg (hρ0 j _)
      (en_nonneg J S f hf hcr z w), ← Finset.sum_mul, hρ1, one_mul]
    rfl
  rw [Finset.sum_congr rfl hsplit, Finset.sum_comm,
    ENNReal.ofReal_sum_of_nonneg fun j _ => integral_nonneg fun y =>
      gfun_nonneg J S f hf hcr (q j) (ρ j) (hρ0 j) y]
  refine Finset.sum_le_sum fun j _ => ?_
  rw [Finset.sum_congr rfl fun z hz => hterm z hz j, ← lintegral_biUnion_finset (hdisj j)
    (fun z hz => (hsm z hz j).image_of_continuousOn_injOn
      (fun w hw => (hτd z hz j w hw).continuousAt.continuousWithinAt) (hinj z hz j)),
    ofReal_integral_eq_lintegral_ofReal (gfun_integrable J S f hf hcr (q j) (ρ j) (hρs j) (hK j))
      (Eventually.of_forall fun y => gfun_nonneg J S f hf hcr (q j) (ρ j) (hρ0 j) y)]
  exact setLIntegral_le_lintegral _ _

/-! ### The cycle computation -/

omit hf hcr

theorem relChains_empty {Y : Type} [TopologicalSpace Y] (k : ℕ)
    {c : ImplicitAtlas.Full.AN.SingHom.Chain k Y} (h : c ∈ relChains (∅ : Set Y) k) : c = 0 := by
  have h' := (Finsupp.mem_supported ℤ c).1 h
  refine Finsupp.ext fun σ => ?_
  by_contra hne
  have hσ : σ ∈ c.support := Finsupp.mem_support_iff.2 (by simpa using hne)
  exact h' (Finset.mem_coe.2 hσ) (mem_range_self
    (⟨Pi.single 0 1, single_mem_stdSimplex ℝ 0⟩ : stdSimplex ℝ (Fin (k + 1))))

theorem carried_toQ {Y : Type} [TopologicalSpace Y] (k : ℕ)
    (c : ImplicitAtlas.Full.AN.SingHom.Chain k Y) :
    Carried (fun ρ => range ρ ⊆ ⋃ (σ : ImplicitAtlas.Full.AN.SingHom.Simplex k Y)
      (_ : σ ∈ c.support), range σ) (toQ k c) := by
  have h : toQ k c = ∑ σ ∈ c.support, c σ • simplexChain (σ.comp (toStd k)) 1 := by
    conv_lhs => rw [← Finsupp.sum_single c]
    unfold Finsupp.sum
    rw [map_sum]
    exact Finset.sum_congr rfl fun σ _ => toQ_single k σ (c σ)
  rw [h]
  unfold Carried
  refine Submodule.sum_mem _ fun σ hσ => ?_
  rw [← Int.cast_smul_eq_zsmul ℚ]
  refine Submodule.smul_mem _ _ (carried_simplex ?_)
  rw [ContinuousMap.coe_comp]
  intro y hy
  exact mem_iUnion₂.2 ⟨σ, hσ, range_comp_subset_range _ _ hy⟩

include hf hcr

set_option maxHeartbeats 4000000 in
/-- The value of the class equals the total mass of the localised densities of any map
representing it. -/
theorem value_eq (gX : Mesh.Good E X) (w : ImplicitAtlas.Full.AN.SingHom.Chain 2 X) (C : ℝ)
    (hC : ∀ (w' : ImplicitAtlas.Full.AN.SingHom.Chain 2 X)
      (τ : ImplicitAtlas.Full.AN.SingHom.Chain 3 X), w' = w + boundary 3 τ →
      ∀ᶠ m in atTop, ev (valX M gX) (Sp X 2 m (toQ 2 w')) = C)
    (z : ImplicitAtlas.Full.AN.SingHom.Chain 2 S.carrier)
    (hz : z ∈ relCycles (∅ : Set S.carrier) 2)
    (hfund : AN.IsFundamentalClass S (relClass z hz))
    (τw : ImplicitAtlas.Full.AN.SingHom.Chain 3 X)
    (hpush : pushChain ⟨f, hf.continuous⟩ 2 z = w + boundary 3 τw) :
    ∃ (ι : Type) (_ : Fintype ι) (q : ι → S.carrier) (ρ : ι → S.carrier → ℝ),
      (∀ j, ContMDiff 𝓘(ℝ, ℂ) 𝓘(ℝ, ℝ) ∞ (ρ j)) ∧ (∀ j x, 0 ≤ ρ j x) ∧
      (∀ x, ∑ j, ρ j x = 1) ∧ (∀ j, tsupport (ρ j) ⊆ (chartAt ℂ (q j)).source) ∧
      C = ∑ j, ∫ y, gfun J S f (q j) (ρ j) y := by
  classical
  have hz0 : boundary 2 z = 0 := relChains_empty 1 hz
  -- local orientation data at every point
  have hloc : ∀ x : S.carrier, ∃ (a b c : ℂ) (σ : ImplicitAtlas.Full.AN.SingHom.Simplex 2 S.carrier)
      (τ : ImplicitAtlas.Full.AN.SingHom.Chain 3 S.carrier)
      (α : ImplicitAtlas.Full.AN.SingHom.Chain 2 S.carrier),
      AN.IsPositiveTriangle a b c ∧ chartAt ℂ x x ∈ interior (convexHull ℝ {a, b, c}) ∧
      (∀ p, AN.triangleMap a b c p ∈ (chartAt ℂ x).target) ∧
      (∀ p, σ p = (chartAt ℂ x).symm (AN.triangleMap a b c p)) ∧
      α ∈ relChains ({x}ᶜ : Set S.carrier) 2 ∧ z = Finsupp.single σ 1 + boundary 3 τ + α := by
    intro x
    have hA : z ∈ relCycles ({x}ᶜ : Set S.carrier) 2 := by
      show boundary 2 z ∈ relChains ({x}ᶜ : Set S.carrier) 1
      rw [hz0]
      exact Submodule.zero_mem _
    have h := hfund x
    rw [absToRel_class _ 2 hz hA] at h
    obtain ⟨σ, a, b, c, hc, hpos, hint, htar, hσ, heq⟩ := h
    have h1 := (Submodule.Quotient.eq _).1 heq
    rw [Submodule.mem_comap] at h1
    obtain ⟨b1, ⟨τ, rfl⟩, α, hα, hsum⟩ := Submodule.mem_sup.1 h1
    refine ⟨a, b, c, σ, τ, α, hpos, hint, htar, hσ, hα, ?_⟩
    have hsum' : boundary 3 τ + α = z - Finsupp.single σ 1 := hsum
    rw [add_assoc, hsum']
    abel
  choose ta tb tc σ0 τ0 α0 hpos hint htar hσ0 hα0 hdec using hloc
  -- the neighbourhoods and a partition of unity
  set A : S.carrier → Set S.carrier := fun x =>
    ⋃ (σ : ImplicitAtlas.Full.AN.SingHom.Simplex 2 S.carrier) (_ : σ ∈ (α0 x).support), range σ
    with hA
  set W : S.carrier → Set S.carrier := fun x => (chartAt ℂ x).source ∩
    chartAt ℂ x ⁻¹' interior (convexHull ℝ {ta x, tb x, tc x}) ∩ (A x)ᶜ with hW
  have hAc : ∀ x, IsClosed (A x) := fun x =>
    ((α0 x).support.finite_toSet.isCompact_biUnion fun σ _ => isCompact_range σ.continuous).isClosed
  have hWo : ∀ x, IsOpen (W x) := fun x =>
    ((chartAt ℂ x).isOpen_inter_preimage isOpen_interior).inter (hAc x).isOpen_compl
  have hWm : ∀ x, x ∈ W x := by
    intro x
    refine ⟨⟨mem_chart_source ℂ x, hint x⟩, fun h => ?_⟩
    obtain ⟨σ, hσ, hx⟩ := mem_iUnion₂.1 h
    have hsub := (Finsupp.mem_supported ℤ (α0 x)).1 (hα0 x) (Finset.mem_coe.2 hσ)
    exact hsub hx rfl
  obtain ⟨t, ht⟩ := isCompact_univ.elim_finite_subcover W hWo
    (fun x _ => mem_iUnion.2 ⟨x, hWm x⟩)
  have hcovW : (univ : Set S.carrier) ⊆ ⋃ j : t, W j.1 := by
    intro x hx
    obtain ⟨p, hp, hxp⟩ := mem_iUnion₂.1 (ht hx)
    exact mem_iUnion.2 ⟨⟨p, hp⟩, hxp⟩
  obtain ⟨pu, hpu⟩ := SmoothPartitionOfUnity.exists_isSubordinate 𝓘(ℝ, ℂ) isClosed_univ
    (fun j : t => W j.1) (fun j => hWo j.1) hcovW
  set ρ : t → S.carrier → ℝ := fun j x => pu j x with hρ
  have hρs : ∀ j, ContMDiff 𝓘(ℝ, ℂ) 𝓘(ℝ, ℝ) ∞ (ρ j) := fun j => (pu j).contMDiff
  have hρ0 : ∀ j x, 0 ≤ ρ j x := fun j x => pu.nonneg j x
  have hρ1 : ∀ x, ∑ j, ρ j x = 1 := by
    intro x
    rw [← finsum_eq_sum_of_fintype]
    exact pu.sum_eq_one (mem_univ x)
  have hKW : ∀ j : t, tsupport (ρ j) ⊆ W j.1 := fun j => hpu j
  have hKs : ∀ j : t, tsupport (ρ j) ⊆ (chartAt ℂ j.1).source := fun j x hx => (hKW j hx).1.1
  refine ⟨t, inferInstance, fun j => j.1, ρ, hρs, hρ0, hρ1, hKs, ?_⟩
  -- uniform constants
  haveI : SecondCountableTopology S.carrier :=
    ChartedSpace.secondCountable_of_sigmaCompact ℂ S.carrier
  letI : MetricSpace S.carrier := TopologicalSpace.metrizableSpaceMetric S.carrier
  set K : t → Set S.carrier := fun j => tsupport (ρ j) with hKdef
  have hKc : ∀ j, IsCompact (K j) := fun j => (isClosed_tsupport _).isCompact
  obtain ⟨η1, η1pos, hη1⟩ : ∃ η1 > (0 : ℝ), ∀ j : t, cthickening (4 * η1) (K j) ⊆ W j.1 := by
    obtain ⟨d, dpos, hd⟩ := Mesh.finset_uniform (Finset.univ : Finset t)
      (fun j d => cthickening (4 * d) (K j) ⊆ W j.1) (fun j => by
        obtain ⟨d, dpos, hd⟩ := (hKc j).exists_cthickening_subset_open (hWo j.1) (hKW j)
        refine ⟨d / 4, by positivity, ?_⟩
        show cthickening (4 * (d / 4)) (K j) ⊆ W j.1
        rwa [show 4 * (d / 4) = d by ring])
      (fun j d d' h _ hd' => (cthickening_mono (by linarith) _).trans h)
    exact ⟨d, dpos, fun j => hd j (Finset.mem_univ _)⟩
  have hσs : ∀ j : t, range (σ0 j.1) ⊆ (chartAt ℂ j.1).source := by
    rintro j _ ⟨p, rfl⟩
    rw [hσ0]
    exact (chartAt ℂ j.1).map_target (htar _ _)
  set L : t → Set S.carrier := fun j => cthickening (4 * η1) (K j) ∪ range (σ0 j.1) with hL
  have hLc : ∀ j, IsCompact (L j) := fun j =>
    isClosed_cthickening.isCompact.union (isCompact_range (σ0 j.1).continuous)
  have hLs : ∀ j, L j ⊆ (chartAt ℂ j.1).source := fun j =>
    union_subset (fun x hx => (hη1 j hx).1.1) (hσs j)
  set F : t → Set S.carrier := fun j => L j \ thickening (η1 / 2) (K j) with hFdef
  have hFc : ∀ j, IsCompact (F j) := fun j => (hLc j).diff isOpen_thickening
  obtain ⟨rJ, rJpos, hrJ⟩ : ∃ rJ > (0 : ℝ), ∀ j : t, ∀ x ∈ F j,
      ∀ y ∈ ball (chartAt ℂ j.1 x) rJ, y ∉ chartAt ℂ j.1 '' K j := by
    obtain ⟨d, dpos, hd⟩ := Mesh.finset_uniform (Finset.univ : Finset t)
      (fun j d => ∀ x ∈ F j, ∀ y ∈ ball (chartAt ℂ j.1 x) d, y ∉ chartAt ℂ j.1 '' K j)
      (fun j => by
        have h1 : IsCompact (chartAt ℂ j.1 '' F j) := (hFc j).image_of_continuousOn
          ((chartAt ℂ j.1).continuousOn.mono (diff_subset.trans (hLs j)))
        have h2 : chartAt ℂ j.1 '' F j ⊆ (chartAt ℂ j.1 '' K j)ᶜ := by
          rintro _ ⟨x, hx, rfl⟩ ⟨y, hy, hxy⟩
          have := (chartAt ℂ j.1).injOn (hKs j hy) (hLs j hx.1) hxy
          subst this
          exact hx.2 (self_subset_thickening (half_pos η1pos) _ hy)
        obtain ⟨d, dpos, hd⟩ := h1.exists_thickening_subset_open
          (compact_image S j.1 (ρ j) (hKs j)).isClosed.isOpen_compl h2
        refine ⟨d, dpos, fun x hx y hy => hd (mem_thickening_iff.2 ?_)⟩
        exact ⟨_, ⟨x, hx, rfl⟩, mem_ball.1 hy⟩)
      (fun j d d' h _ hd' x hx y hy => h x hx y (ball_subset_ball hd' hy))
    exact ⟨d, dpos, fun j => hd j (Finset.mem_univ _)⟩
  obtain ⟨δJ, δJpos, hδJ⟩ : ∃ δJ > (0 : ℝ), ∀ j : t, ∀ x ∈ L j, ∀ y, dist y x < δJ →
      y ∈ (chartAt ℂ j.1).source ∧ dist (chartAt ℂ j.1 y) (chartAt ℂ j.1 x) < rJ := by
    obtain ⟨d, dpos, hd⟩ := Mesh.finset_uniform (Finset.univ : Finset t)
      (fun j d => ∀ x ∈ L j, ∀ y, dist y x < d →
        y ∈ (chartAt ℂ j.1).source ∧ dist (chartAt ℂ j.1 y) (chartAt ℂ j.1 x) < rJ)
      (fun j => by
        obtain ⟨d1, d1pos, hd1⟩ := (hLc j).exists_cthickening_subset_open
          (chartAt ℂ j.1).open_source (hLs j)
        have hu := (isClosed_cthickening (δ := d1) (E := L j)).isCompact.uniformContinuousOn_of_continuous
          ((chartAt ℂ j.1).continuousOn.mono hd1)
        obtain ⟨d2, d2pos, hd2⟩ := Metric.uniformContinuousOn_iff.1 hu rJ rJpos
        refine ⟨min d1 d2, lt_min d1pos d2pos, fun x hx y hy => ?_⟩
        have hy1 : y ∈ cthickening d1 (L j) :=
          mem_cthickening_of_dist_le y x d1 (L j) hx (hy.le.trans (min_le_left _ _))
        exact ⟨hd1 hy1, hd2 y hy1 x (self_subset_cthickening _ hx) (hy.trans_le (min_le_right _ _))⟩)
      (fun j d d' h _ hd' x hx y hy => h x hx y (hy.trans_le hd'))
    exact ⟨d, dpos, fun j => hd j (Finset.mem_univ _)⟩
  obtain ⟨ηf, ηfpos, hηf⟩ : ∃ ηf > (0 : ℝ), ∀ x y : S.carrier, dist x y < ηf →
      dist (f x) (f y) < min gX.δ gX.δ₁ := by
    have hu := CompactSpace.uniformContinuous_of_continuous hf.continuous
    obtain ⟨d, dpos, hd⟩ := Metric.uniformContinuous_iff.1 hu _ (lt_min gX.δpos gX.δ₁pos)
    exact ⟨d, dpos, fun x y h => hd h⟩
  obtain ⟨gS, hgS⟩ := Mesh.exists_good ℂ S.carrier (min (η1 / 4) (min (δJ / 4) ηf))
    (lt_min (by positivity) (lt_min (by positivity) ηfpos))
  have hS1 : gS.η ≤ η1 / 4 := hgS.trans (min_le_left _ _)
  have hS2 : gS.η ≤ δJ / 4 := hgS.trans ((min_le_right _ _).trans (min_le_left _ _))
  have hS3 : gS.η ≤ ηf := hgS.trans ((min_le_right _ _).trans (min_le_right _ _))
  set δ0 := min gS.δ gS.η with hδ0
  have δ0pos : 0 < δ0 := lt_min gS.δpos gS.ηpos
  have h0δ : δ0 ≤ gS.δ := min_le_left _ _
  have h0η : δ0 ≤ gS.η := min_le_right _ _
  -- the localised densities and their primitives
  set gj : t → ℂ → ℝ := fun j => gfun J S f j.1 (ρ j) with hgj
  have hgs : ∀ j, ContDiff ℝ 1 (gj j) := fun j =>
    gfun_smooth J S f hf hcr j.1 (ρ j) (hρs j) (hKs j)
  set B : t → ℂ → ℂ →L[ℝ] ℝ := fun j => beta (gj j) with hB
  have hBs : ∀ j, ContDiff ℝ 1 (B j) := fun j => beta_smooth (hgs j)
  have hBd : ∀ j y u v, fderiv ℝ (B j) y u v - fderiv ℝ (B j) y v u = gj j y * det2 u v :=
    fun j y u v => beta_d (hgs j) y u v
  set N : t → Set S.carrier := fun j => thickening (2 * η1) (K j) with hN
  set segval : t → S.carrier → S.carrier → S.carrier → ℝ := fun j x y v =>
    loop (B j) (chartAt ℂ j.1 x) (chartAt ℂ j.1 y) (chartAt ℂ j.1 v) with hsegval
  set Φ : t → S.carrier → S.carrier → S.carrier → ℝ := fun j x y v =>
    if x ∈ N j then segval j x y v else 0 with hΦ
  have hcl : ∀ j, ∀ x ∈ F j, Closed (B j) (ball (chartAt ℂ j.1 x) rJ) := by
    intro j x hx
    refine ⟨fun y _ => (hBs j).contDiffAt, fun y hy u v => ?_⟩
    have h := hBd j y u v
    have h0 : gj j y = 0 := gfun_zero J S f j.1 (ρ j) (hrJ j x hx y hy)
    rw [h0, zero_mul] at h
    linarith
  have hNL : ∀ j, N j ⊆ cthickening (4 * η1) (K j) := fun j =>
    (thickening_mono (by linarith) _).trans (thickening_subset_cthickening _ _)
  have hseg0 : ∀ j, ∀ x ∈ F j, ∀ y v, dist y x < δJ → dist v x < δJ → segval j x y v = 0 := by
    intro j x hx y v hy hv
    have h1 := (hδJ j x hx.1 y hy).2
    have h2 := (hδJ j x hx.1 v hv).2
    exact loop_closed (hcl j x hx) (convex_ball _ _) isOpen_ball (mem_ball_self rJpos)
      (mem_ball.2 h1) (mem_ball.2 h2)
  have hΦseg : ∀ j, ∀ x ∈ L j, ∀ y v, dist y x < δJ → dist v x < δJ →
      Φ j x y v = segval j x y v := by
    intro j x hx y v hy hv
    by_cases h : x ∈ N j
    · exact if_pos h
    · have hxF : x ∈ F j := ⟨hx, fun hc => h (thickening_mono (by linarith) _ hc)⟩
      show (if x ∈ N j then segval j x y v else 0) = segval j x y v
      rw [if_neg h, hseg0 j x hxF y v hy hv]
  -- edges
  set γ : S.carrier → S.carrier → ℝ → S.carrier := fun u v s => edge (E := ℂ) gS u v s with hγ
  set Ax : X → S.carrier → S.carrier → ℝ := fun y u v =>
    pathInt (one M (gX.idx y)) (fun s => chartAt E (gX.idx y) (f (γ u v s))) with hAx
  set μ : S.carrier → S.carrier → ℝ := fun u v =>
    Fx M gX (f u) (f u) (f v) - Ax (f u) u v with hμ
  set bj : t → S.carrier → S.carrier → ℝ := fun j u v =>
    pathInt (B j) (fun s => chartAt ℂ j.1 (γ u v s)) -
      segInt (B j) (chartAt ℂ j.1 u) (chartAt ℂ j.1 v) with hbj
  set Λ : S.carrier → S.carrier → ℝ := fun u v =>
    μ u v + ∑ j, if u ∈ N j then bj j u v else 0 with hΛ
  -- smoothness of chart transitions and of edges read in another chart
  have htrans : ∀ (p q : S.carrier) (y : ℂ), y ∈ (chartAt ℂ p).target →
      (chartAt ℂ p).symm y ∈ (chartAt ℂ q).source →
      ContDiffAt ℝ 2 (chartAt ℂ q ∘ (chartAt ℂ p).symm) y := by
    intro p q y hy hq
    exact (trans_smooth (E := ℂ) p q hy hq).of_le
      (WithTop.coe_le_coe.2 (le_top : (2 : ℕ∞) ≤ ⊤))
  have hchart : ∀ (q y u v : S.carrier), dist u y < gS.δ → dist v y < gS.δ → ∀ s ∈ Icc (0:ℝ) 1,
      γ u v s ∈ (chartAt ℂ q).source → ContDiffAt ℝ 1 (fun s => chartAt ℂ q (γ u v s)) s := by
    intro q y u v hu hv s hs hq
    obtain ⟨_, _, ec, ed, es⟩ := edge_facts (E := ℂ) gS y u v hu hv
    set p := gS.idx y with hp
    have hsrc : γ u v s ∈ (chartAt ℂ p).source :=
      (Target.near_source gS y _ ((ed s hs).trans_le gS.δ₁le)).1
    have h1 : ContDiffAt ℝ 1 (chartAt ℂ q ∘ (chartAt ℂ p).symm) (chartAt ℂ p (γ u v s)) := by
      refine (htrans p q _ ((chartAt ℂ p).map_source hsrc) ?_).of_le (by norm_num)
      rw [(chartAt ℂ p).left_inv hsrc]
      exact hq
    refine (h1.comp s (es s hs)).congr_of_eventuallyEq ?_
    have : ∀ᶠ s' in 𝓝 s, γ u v s' ∈ (chartAt ℂ p).source :=
      (ec s hs).preimage_mem_nhds ((chartAt ℂ p).open_source.mem_nhds hsrc)
    filter_upwards [this] with s' hs'
    show chartAt ℂ q (γ u v s') = chartAt ℂ q ((chartAt ℂ p).symm (chartAt ℂ p (γ u v s')))
    rw [(chartAt ℂ p).left_inv hs']
  have hclose : ∀ (y u v : S.carrier), dist u y < gS.δ → dist v y < gS.δ → ∀ s ∈ Icc (0:ℝ) 1,
      dist (γ u v s) y < gS.η := by
    intro y u v hu hv s hs
    obtain ⟨_, _, _, ed, _⟩ := edge_facts (E := ℂ) gS y u v hu hv
    have h1 := gS.fwd y _ (ed s hs)
    have h2 := Target.near_source gS y _ ((ed s hs).trans_le gS.δ₁le)
    have h3 := gS.back y _ h1 h2.2
    rwa [(chartAt ℂ (gS.idx y)).left_inv h2.1] at h3
  -- the basic identity on small triangles
  have hid : ∀ p0 p1 p2 : S.carrier, dist p1 p0 < δ0 → dist p2 p0 < δ0 → dist p2 p1 < δ0 →
      V3 M gX (f p0) (f p1) (f p2) =
        ∑ j, Φ j p0 p1 p2 + (Λ p1 p2 - Λ p0 p2 + Λ p0 p1) := by
    intro p0 p1 p2 h10 h20 h21
    have h00 : dist p0 p0 < δ0 := by rwa [dist_self]
    have hη0 : δ0 ≤ ηf := h0η.trans hS3
    set y := f p0 with hy
    set x := gX.idx y with hx
    set p := gS.idx p0 with hp
    have hfd : ∀ a b : S.carrier, dist a b < ηf → dist (f a) (f b) < gX.δ := fun a b h =>
      (hηf a b h).trans_le (min_le_left _ _)
    have hfd1 : ∀ a b : S.carrier, dist a b < ηf → dist (f a) (f b) < gX.δ₁ := fun a b h =>
      (hηf a b h).trans_le (min_le_right _ _)
    set U : ℂ → E := rep E S f x p with hU
    set J0 : Finset t := Finset.univ.filter fun j => p0 ∈ N j with hJ0
    set θ : ℂ → ℂ →L[ℝ] ℝ := fun w => pull U (one M x) w -
      ∑ j ∈ J0, pull (chartAt ℂ j.1 ∘ (chartAt ℂ p).symm) (B j) w with hθ
    have hWS : ∀ w ∈ Wx (E := ℂ) gS p0, w ∈ (chartAt ℂ p).target ∧
        dist ((chartAt ℂ p).symm w) p0 < gS.η := by
      intro w hw
      exact ⟨Bx_target (E := ℂ) gS p0 hw.2, gS.back p0 w hw.1 hw.2⟩
    have hWX : ∀ w ∈ Wx (E := ℂ) gS p0, f ((chartAt ℂ p).symm w) ∈ (chartAt E x).source ∧
        U w ∈ Bx gX y := by
      intro w hw
      have h1 := hfd1 _ _ ((hWS w hw).2.trans_le hS3)
      exact Target.near_source gX y _ (h1.trans_le gX.δ₁le)
    have hjW : ∀ w ∈ Wx (E := ℂ) gS p0, ∀ j ∈ J0,
        (chartAt ℂ p).symm w ∈ (chartAt ℂ j.1).source := by
      intro w hw j hj
      have hj' : p0 ∈ thickening (2 * η1) (K j) := (Finset.mem_filter.1 hj).2
      obtain ⟨k, hk, hkd⟩ := mem_thickening_iff.1 hj'
      have h1 := (hWS w hw).2
      have h2 := dist_triangle ((chartAt ℂ p).symm w) p0 k
      have h3 : (chartAt ℂ p).symm w ∈ cthickening (4 * η1) (K j) :=
        mem_cthickening_of_dist_le _ k _ _ hk (by linarith)
      exact (hη1 j h3).1.1
    have hUs : ∀ w ∈ Wx (E := ℂ) gS p0, ContDiffAt ℝ 2 U w := fun w hw =>
      (rep_smooth J S f hf hcr x p (hWS w hw).1 (hWX w hw).1).of_le
        (WithTop.coe_le_coe.2 (le_top : (2 : ℕ∞) ≤ ⊤))
    have hs1 : ∀ w ∈ Wx (E := ℂ) gS p0, ContDiffAt ℝ 1 (pull U (one M x)) w := fun w hw =>
      pull_smooth (hUs w hw) (one_smooth M gX y (hWX w hw).2)
    have hτ2 : ∀ w ∈ Wx (E := ℂ) gS p0, ∀ j ∈ J0,
        ContDiffAt ℝ 2 (chartAt ℂ j.1 ∘ (chartAt ℂ p).symm) w := fun w hw j hj =>
      htrans p j.1 w (hWS w hw).1 (hjW w hw j hj)
    have hs2 : ∀ w ∈ Wx (E := ℂ) gS p0, ∀ j ∈ J0,
        ContDiffAt ℝ 1 (pull (chartAt ℂ j.1 ∘ (chartAt ℂ p).symm) (B j)) w := fun w hw j hj =>
      pull_smooth (hτ2 w hw j hj) (hBs j).contDiffAt
    have hθcl : Closed θ (Wx (E := ℂ) gS p0) := by
      refine ⟨fun w hw => (hs1 w hw).sub (ContDiffAt.sum fun j hj => hs2 w hw j hj),
        fun w hw u v => ?_⟩
      have hd1 : DifferentiableAt ℝ (pull U (one M x)) w := (hs1 w hw).differentiableAt le_rfl
      have hd2 : ∀ j ∈ J0, DifferentiableAt ℝ
          (pull (chartAt ℂ j.1 ∘ (chartAt ℂ p).symm) (B j)) w := fun j hj =>
        (hs2 w hw j hj).differentiableAt le_rfl
      have hsub : fderiv ℝ θ w = fderiv ℝ (pull U (one M x)) w -
          ∑ j ∈ J0, fderiv ℝ (pull (chartAt ℂ j.1 ∘ (chartAt ℂ p).symm) (B j)) w := by
        rw [hθ, fderiv_sub hd1 (DifferentiableAt.sum hd2), fderiv_sum hd2]
      have e1 := pull_rep_d J S f hf hcr x p (one M x) (hWS w hw).1 (hWX w hw).1
        (one_smooth M gX y (hWX w hw).2) (fun s r => one_d M gX y (hWX w hw).2 s r) u v
      have e2 : ∀ j ∈ J0,
          fderiv ℝ (pull (chartAt ℂ j.1 ∘ (chartAt ℂ p).symm) (B j)) w u v -
            fderiv ℝ (pull (chartAt ℂ j.1 ∘ (chartAt ℂ p).symm) (B j)) w v u =
          ρ j ((chartAt ℂ p).symm w) * (det2 u v * en J S f p w) := by
        intro j hj
        have hq := hjW w hw j hj
        set τ : ℂ → ℂ := chartAt ℂ j.1 ∘ (chartAt ℂ p).symm with hτ
        have hτd : DifferentiableAt ℂ τ w := by
          have ho : IsOpen ((chartAt ℂ p).target ∩
              (chartAt ℂ p).symm ⁻¹' (chartAt ℂ j.1).source) :=
            (chartAt ℂ p).isOpen_inter_preimage_symm (chartAt ℂ j.1).open_source
          exact (ImplicitAtlas.Impl.Full.GW.GromovEnergyGap.Basic.holo_trans S p j.1).differentiableAt
            (ho.mem_nhds ⟨(hWS w hw).1, hq⟩)
        have hDτ : ∀ r : ℂ, fderiv ℝ τ w r = deriv τ w * r := fun r => by
          rw [(ImplicitAtlas.Impl.Full.GW.GromovEnergyGap.Surface.hasFDerivAt_real hτd).fderiv]
          rfl
        have hτt : τ w ∈ (chartAt ℂ j.1).target := (chartAt ℂ j.1).map_source hq
        have hback : (chartAt ℂ j.1).symm (τ w) = (chartAt ℂ p).symm w :=
          (chartAt ℂ j.1).left_inv hq
        have htr : en J S f p w = Complex.normSq (deriv τ w) * en J S f j.1 (τ w) :=
          en_transition J S f hf hcr p j.1 (hWS w hw).1 hq
        have hg : gj j (τ w) = ρ j ((chartAt ℂ p).symm w) * en J S f j.1 (τ w) := by
          show gfun J S f j.1 (ρ j) (τ w) = _
          rw [gfun_eq J S f j.1 (ρ j) hτt, hback]
        rw [pull_d (hτ2 w hw j hj) (hBs j).contDiffAt, hBd, hDτ, hDτ, det2_mul, hg, htr]
        ring
      have hsum1 : ∑ j ∈ J0, ρ j ((chartAt ℂ p).symm w) = 1 := by
        rw [← hρ1 ((chartAt ℂ p).symm w)]
        refine Finset.sum_subset (Finset.subset_univ _) fun j _ hj => ?_
        refine image_eq_zero_of_nmem_tsupport fun hc => hj ?_
        refine Finset.mem_filter.2 ⟨Finset.mem_univ _, mem_thickening_iff.2 ⟨_, hc, ?_⟩⟩
        rw [dist_comm]
        have := (hWS w hw).2
        linarith
      have e3 : ∑ j ∈ J0, (fderiv ℝ (pull (chartAt ℂ j.1 ∘ (chartAt ℂ p).symm) (B j)) w u v -
          fderiv ℝ (pull (chartAt ℂ j.1 ∘ (chartAt ℂ p).symm) (B j)) w v u) =
          det2 u v * en J S f p w := by
        rw [Finset.sum_congr rfl e2, ← Finset.sum_mul, hsum1, one_mul]
      rw [Finset.sum_sub_distrib] at e3
      rw [hsub]
      simp only [ContinuousLinearMap.sub_apply, ContinuousLinearMap.sum_apply]
      linear_combination e1 - e3
    obtain ⟨H', hH'⟩ := hθcl.exists_potential ((convex_ball _ _).inter (convex_ball _ _))
      (isOpen_ball.inter isOpen_ball)
    obtain ⟨H, hH⟩ := transfer M gX y (f p0) (by rw [hy, dist_self]; exact gX.δpos)
    clear H hH
    -- the three edges
    have hedge : ∀ u v : S.carrier, dist u p0 < δ0 → dist v p0 < δ0 → dist v u < δ0 →
        (Fx M gX y (f u) (f v) - Ax y u v = μ u v) ∧
        (Ax y u v = H' (chartAt ℂ p v) - H' (chartAt ℂ p u) +
          ∑ j ∈ J0, pathInt (B j) (fun s => chartAt ℂ j.1 (γ u v s))) ∧
        (∀ j : t, (if u ∈ N j then bj j u v else 0) = if p0 ∈ N j then bj j u v else 0) := by
      intro u v hu hv hvu
      have hu' : dist u p0 < gS.δ := hu.trans_le h0δ
      have hv' : dist v p0 < gS.δ := hv.trans_le h0δ
      obtain ⟨g0, g1, gc, gd, gs⟩ := edge_facts (E := ℂ) gS p0 u v hu' hv'
      have hγ0 : γ u v 0 = u := g0
      have hγ1 : γ u v 1 = v := g1
      replace gc : ∀ s ∈ Icc (0:ℝ) 1, ContinuousAt (γ u v) s := gc
      replace gd : ∀ s ∈ Icc (0:ℝ) 1, dist (γ u v s) p0 < gS.δ₁ := gd
      replace gs : ∀ s ∈ Icc (0:ℝ) 1, ContDiffAt ℝ 1 (fun s => chartAt ℂ p (γ u v s)) s := gs
      have hsrcp : ∀ s ∈ Icc (0:ℝ) 1, γ u v s ∈ (chartAt ℂ p).source := fun s hs =>
        (Target.near_source gS p0 _ ((gd s hs).trans_le gS.δ₁le)).1
      have hgood : GoodPath (Wx (E := ℂ) gS p0) (fun s => chartAt ℂ p (γ u v s)) :=
        ⟨fun s hs => ⟨gS.fwd p0 _ (gd s hs),
          (Target.near_source gS p0 _ ((gd s hs).trans_le gS.δ₁le)).2⟩, gs⟩
      have hfγ : ∀ s ∈ Icc (0:ℝ) 1, dist (f (γ u v s)) y < gX.δ₁ := fun s hs =>
        hfd1 _ _ ((hclose p0 u v hu' hv' s hs).trans_le hS3)
      have hevp : ∀ s ∈ Icc (0:ℝ) 1, ∀ᶠ s' in 𝓝 s, γ u v s' ∈ (chartAt ℂ p).source :=
        fun s hs => (gc s hs).preimage_mem_nhds ((chartAt ℂ p).open_source.mem_nhds (hsrcp s hs))
      have hUev : ∀ s ∈ Icc (0:ℝ) 1, (fun s => U (chartAt ℂ p (γ u v s))) =ᶠ[𝓝 s]
          (fun s => chartAt E x (f (γ u v s))) := by
        intro s hs
        filter_upwards [hevp s hs] with s' hs'
        show chartAt E x (f ((chartAt ℂ p).symm (chartAt ℂ p (γ u v s')))) =
          chartAt E x (f (γ u v s'))
        rw [(chartAt ℂ p).left_inv hs']
      have hXs : ∀ s ∈ Icc (0:ℝ) 1, ContDiffAt ℝ 1 (fun s => chartAt E x (f (γ u v s))) s := by
        intro s hs
        have h1 : ContDiffAt ℝ 1 U (chartAt ℂ p (γ u v s)) :=
          (hUs _ (hgood.mem s hs)).of_le (by norm_num)
        have h2 : ContDiffAt ℝ 1 (fun s => U (chartAt ℂ p (γ u v s))) s :=
          ContDiffAt.comp (g := U) (f := fun s => chartAt ℂ p (γ u v s)) s h1 (gs s hs)
        have h3 : (fun s => chartAt E x (f (γ u v s))) =ᶠ[𝓝 s]
            fun s => U (chartAt ℂ p (γ u v s)) := (hUev s hs).symm
        exact h2.congr_of_eventuallyEq h3
      have hdu : dist (f u) y < gX.δ := hfd _ _ (hu.trans_le hη0)
      have hdv : dist (f v) y < gX.δ := hfd _ _ (hv.trans_le hη0)
      obtain ⟨H, hH⟩ := transfer M gX y (f u) (by rwa [dist_comm])
      have hFt : Fx M gX y (f u) (f v) = H (chartAt E x (f v)) - H (chartAt E x (f u)) +
          Fx M gX (f u) (f u) (f v) := by
        obtain ⟨e0, e1, ec, ed, es⟩ := edge_facts (E := E) gX y (f u) (f v) hdu hdv
        have h := hH (edge (E := E) gX (f u) (f v)) ec ed es
        rw [e0, e1] at h
        exact h
      have hAt : Ax y u v = H (chartAt E x (f v)) - H (chartAt E x (f u)) + Ax (f u) u v := by
        have h := hH (fun s => f (γ u v s))
          (fun s hs => hf.continuous.continuousAt.comp (gc s hs)) hfγ hXs
        simp only [hγ0, hγ1] at h
        exact h
      refine ⟨by rw [hFt, hAt, hμ]; ring, ?_, fun j => ?_⟩
      · have h1 : Ax y u v = pathInt (pull U (one M x)) (fun s => chartAt ℂ p (γ u v s)) := by
          have h2 : pathInt (one M x) (U ∘ fun s => chartAt ℂ p (γ u v s)) =
              pathInt (pull U (one M x)) (fun s => chartAt ℂ p (γ u v s)) :=
            pathInt_pull (fun s hs => (hUs _ (hgood.mem s hs)).differentiableAt (by norm_num))
              (fun s hs => (gs s hs).differentiableAt le_rfl)
          rw [← h2]
          exact pathInt_congr _ fun s hs => (hUev s hs).symm
        have h3 : ∀ j ∈ J0, pathInt (pull (chartAt ℂ j.1 ∘ (chartAt ℂ p).symm) (B j))
            (fun s => chartAt ℂ p (γ u v s)) =
            pathInt (B j) (fun s => chartAt ℂ j.1 (γ u v s)) := by
          intro j hj
          have h2 : pathInt (B j) ((chartAt ℂ j.1 ∘ (chartAt ℂ p).symm) ∘
              fun s => chartAt ℂ p (γ u v s)) =
              pathInt (pull (chartAt ℂ j.1 ∘ (chartAt ℂ p).symm) (B j))
                (fun s => chartAt ℂ p (γ u v s)) :=
            pathInt_pull (fun s hs => (hτ2 _ (hgood.mem s hs) j hj).differentiableAt (by norm_num))
              (fun s hs => (gs s hs).differentiableAt le_rfl)
          rw [← h2]
          refine pathInt_congr _ fun s hs => ?_
          filter_upwards [hevp s hs] with s' hs'
          show chartAt ℂ j.1 ((chartAt ℂ p).symm (chartAt ℂ p (γ u v s'))) =
            chartAt ℂ j.1 (γ u v s')
          rw [(chartAt ℂ p).left_inv hs']
        have hc1 : ContinuousOn (pull U (one M x)) (Wx (E := ℂ) gS p0) := fun w hw =>
          (hs1 w hw).continuousAt.continuousWithinAt
        have hc2 : ∀ j ∈ J0, ContinuousOn (pull (chartAt ℂ j.1 ∘ (chartAt ℂ p).symm) (B j))
            (Wx (E := ℂ) gS p0) := fun j hj w hw =>
          (hs2 w hw j hj).continuousAt.continuousWithinAt
        have h4 := hH' _ hgood
        rw [hθ, pathInt_sub hgood hc1 (continuousOn_finset_sum _ hc2),
          pathInt_sum hgood _ _ hc2, Finset.sum_congr rfl h3, ← h1] at h4
        simp only [hγ0, hγ1] at h4
        linarith
      · by_cases hcase : (u ∈ N j ↔ p0 ∈ N j)
        · simp only [hcase]
        · have huF : u ∈ F j := by
            have hu1 : dist u p0 < η1 / 4 := hu.trans_le (h0η.trans hS1)
            have hup : u ∈ N j ∨ p0 ∈ N j := by
              by_contra h
              push_neg at h
              exact hcase ⟨fun hc => absurd hc h.1, fun hc => absurd hc h.2⟩
            constructor
            · left
              rcases hup with h | h
              · exact hNL j h
              · obtain ⟨k, hk, hkd⟩ := mem_thickening_iff.1 h
                have := dist_triangle u p0 k
                exact mem_cthickening_of_dist_le _ k _ _ hk (by linarith)
            · intro hc
              obtain ⟨k, hk, hkd⟩ := mem_thickening_iff.1 hc
              have huN : u ∈ N j := mem_thickening_iff.2 ⟨k, hk, by linarith⟩
              have hpN : p0 ∈ N j := by
                have := dist_triangle p0 u k
                have h' : dist p0 u < η1 / 4 := by rwa [dist_comm]
                exact mem_thickening_iff.2 ⟨k, hk, by linarith⟩
              exact hcase ⟨fun _ => hpN, fun _ => huN⟩
          have huu : dist u u < gS.δ := by rw [dist_self]; exact gS.δpos
          have hvu' : dist v u < gS.δ := hvu.trans_le h0δ
          obtain ⟨k0, k1, kc, _, _⟩ := edge_facts (E := ℂ) gS u u v huu hvu'
          have hnear : ∀ s ∈ Icc (0:ℝ) 1, γ u v s ∈ (chartAt ℂ j.1).source ∧
              dist (chartAt ℂ j.1 (γ u v s)) (chartAt ℂ j.1 u) < rJ := by
            intro s hs
            refine hδJ j u huF.1 _ ?_
            have := hclose u u v huu hvu' s hs
            linarith
          have hgoodj : GoodPath (ball (chartAt ℂ j.1 u) rJ)
              (fun s => chartAt ℂ j.1 (γ u v s)) :=
            ⟨fun s hs => mem_ball.2 (hnear s hs).2,
              fun s hs => hchart j.1 u u v huu hvu' s hs (hnear s hs).1⟩
          obtain ⟨Hj, hHj⟩ := (hcl j u huF).exists_potential (convex_ball _ _) isOpen_ball
          have hvb : chartAt ℂ j.1 v ∈ ball (chartAt ℂ j.1 u) rJ := by
            have h := (hnear 1 (right_mem_Icc.2 zero_le_one)).2
            rw [hγ1] at h
            exact mem_ball.2 h
          have hb0 : bj j u v = 0 := by
            show pathInt (B j) (fun s => chartAt ℂ j.1 (γ u v s)) -
              segInt (B j) (chartAt ℂ j.1 u) (chartAt ℂ j.1 v) = 0
            rw [hHj _ hgoodj, segInt_eq,
              hHj _ (good_seg (convex_ball _ _) (mem_ball_self rJpos) hvb)]
            simp only [seg_zero, seg_one, hγ0, hγ1, sub_self]
          simp only [hb0, ite_self]
    have h01 : dist p1 p0 < δ0 := h10
    obtain ⟨a1, b1, c1⟩ := hedge p0 p1 h00 h10 h10
    obtain ⟨a2, b2, c2⟩ := hedge p1 p2 h10 h20 h21
    obtain ⟨a3, b3, c3⟩ := hedge p0 p2 h00 h20 h20
    have hΦsum : ∑ j, Φ j p0 p1 p2 = ∑ j ∈ J0, segval j p0 p1 p2 := by
      rw [hJ0, Finset.sum_filter]
    have hνsum : ∀ u v : S.carrier,
        (∀ j : t, (if u ∈ N j then bj j u v else 0) = if p0 ∈ N j then bj j u v else 0) →
        (∑ j, if u ∈ N j then bj j u v else 0) = ∑ j ∈ J0, bj j u v := by
      intro u v h
      rw [hJ0, Finset.sum_filter]
      exact Finset.sum_congr rfl fun j _ => h j
    have hsegb : ∀ j, segval j p0 p1 p2 =
        (pathInt (B j) (fun s => chartAt ℂ j.1 (γ p0 p1 s)) - bj j p0 p1) +
        (pathInt (B j) (fun s => chartAt ℂ j.1 (γ p1 p2 s)) - bj j p1 p2) -
        (pathInt (B j) (fun s => chartAt ℂ j.1 (γ p0 p2 s)) - bj j p0 p2) := by
      intro j
      simp only [hsegval, hbj, loop]
      ring
    have hV : V3 M gX (f p0) (f p1) (f p2) =
        Fx M gX y (f p0) (f p1) + Fx M gX y (f p1) (f p2) - Fx M gX y (f p0) (f p2) := rfl
    rw [hV, hΦsum]
    simp only [hΛ]
    rw [hνsum p0 p1 c1, hνsum p1 p2 c2, hνsum p0 p2 c3, Finset.sum_congr rfl fun j _ => hsegb j]
    simp only [Finset.sum_sub_distrib, Finset.sum_add_distrib]
    linarith
  -- carried chains
  set Small : C(DeltaQ 2, S.carrier) → Prop := fun s =>
    ∀ i l : Fin 3, dist (s (vtx 2 i)) (s (vtx 2 l)) < δ0 with hSmall
  set Small3 : C(DeltaQ 3, S.carrier) → Prop := fun s =>
    ∀ i l : Fin 4, dist (s (vtx 3 i)) (s (vtx 3 l)) < δ0 with hSmall3
  have hUo : ∀ i : S.carrier, IsOpen (ball i (δ0 / 2)) := fun _ => isOpen_ball
  have hUc : ∀ x : S.carrier, ∃ i : S.carrier, x ∈ ball i (δ0 / 2) := fun x =>
    ⟨x, mem_ball_self (half_pos δ0pos)⟩
  have hsmall : ∀ (n : ℕ) (s : C(DeltaQ n, S.carrier)) (i : S.carrier),
      range s ⊆ ball i (δ0 / 2) → ∀ a b : Fin (n + 1), dist (s (vtx n a)) (s (vtx n b)) < δ0 := by
    intro n s i hi a b
    have h1 : dist (s (vtx n a)) i < δ0 / 2 := hi (mem_range_self _)
    have h2 : dist (s (vtx n b)) i < δ0 / 2 := hi (mem_range_self _)
    have := dist_triangle_right (s (vtx n a)) (s (vtx n b)) i
    linarith
  set VΦ : t → C(DeltaQ 2, S.carrier) → ℝ := fun j s =>
    Φ j (s (vtx 2 0)) (s (vtx 2 1)) (s (vtx 2 2)) with hVΦ
  set Vseg : t → C(DeltaQ 2, S.carrier) → ℝ := fun j s =>
    segval j (s (vtx 2 0)) (s (vtx 2 1)) (s (vtx 2 2)) with hVseg
  set lam : C(DeltaQ 1, S.carrier) → ℝ := fun e => Λ (e (vtx 1 0)) (e (vtx 1 1)) with hlam
  have hδJ0 : ∀ a b : S.carrier, dist a b < δ0 → dist a b < δJ := by
    intro a b h
    have := h0η.trans hS2
    linarith
  have hΦV : ∀ j, ∀ s : C(DeltaQ 2, S.carrier), Small s → s (vtx 2 0) ∈ L j →
      VΦ j s = Vseg j s := fun j s hs h0 =>
    hΦseg j _ h0 _ _ (hδJ0 _ _ (hs 1 0)) (hδJ0 _ _ (hs 2 0))
  have hco : ∀ j, ∀ s : C(DeltaQ 3, S.carrier), Small3 s →
      ev (VΦ j) (dL 2 (simplexChain s 1)) = 0 := by
    intro j s hs
    rw [show VΦ j = fun σ : C(DeltaQ 2, S.carrier) =>
      Φ j (σ (vtx 2 0)) (σ (vtx 2 1)) (σ (vtx 2 2)) from rfl, ev_dL3]
    have h10 : dist (s (vtx 3 1)) (s (vtx 3 0)) < η1 / 4 := (hs 1 0).trans_le (h0η.trans hS1)
    by_cases hq : s (vtx 3 0) ∈ thickening (3 * η1) (K j)
    · obtain ⟨k, hk, hkd⟩ := mem_thickening_iff.1 hq
      have hq0 : s (vtx 3 0) ∈ L j :=
        Or.inl (mem_cthickening_of_dist_le _ k _ _ hk (by linarith))
      have hq1 : s (vtx 3 1) ∈ L j := by
        have := dist_triangle (s (vtx 3 1)) (s (vtx 3 0)) k
        exact Or.inl (mem_cthickening_of_dist_le _ k _ _ hk (by linarith))
      rw [hΦseg j _ hq1 _ _ (hδJ0 _ _ (hs 2 1)) (hδJ0 _ _ (hs 3 1)),
        hΦseg j _ hq0 _ _ (hδJ0 _ _ (hs 2 0)) (hδJ0 _ _ (hs 3 0)),
        hΦseg j _ hq0 _ _ (hδJ0 _ _ (hs 1 0)) (hδJ0 _ _ (hs 3 0)),
        hΦseg j _ hq0 _ _ (hδJ0 _ _ (hs 1 0)) (hδJ0 _ _ (hs 2 0))]
      exact loop_tetra (B j) _ _ _ _
    · have hn0 : s (vtx 3 0) ∉ N j := fun h => hq (thickening_mono (by linarith) _ h)
      have hn1 : s (vtx 3 1) ∉ N j := by
        intro h
        obtain ⟨k, hk, hkd⟩ := mem_thickening_iff.1 h
        have := dist_triangle (s (vtx 3 0)) (s (vtx 3 1)) k
        have h' : dist (s (vtx 3 0)) (s (vtx 3 1)) < η1 / 4 := by rwa [dist_comm]
        exact hq (mem_thickening_iff.2 ⟨k, hk, by linarith⟩)
      simp only [hΦ, if_neg hn0, if_neg hn1, sub_self, add_zero]
  have hsegco : ∀ j, ∀ x : (CQ S.carrier).X 3, ev (Vseg j) (dL 2 x) = 0 := by
    intro j x
    have h := eq_of_carried (carried_any x) (ev (Vseg j) ∘ₗ dL 2) 0 fun s _ => by
      rw [LinearMap.comp_apply, LinearMap.zero_apply,
        show Vseg j = fun σ : C(DeltaQ 2, S.carrier) =>
          segval j (σ (vtx 2 0)) (σ (vtx 2 1)) (σ (vtx 2 2)) from rfl, ev_dL3]
      exact loop_tetra (B j) _ _ _ _
    simpa using h
  -- the chart triangle
  have hmass : ∀ j : t, ∀ᶠ m in atTop, ev (VΦ j) (Sp S.carrier 2 m (toQ 2 z)) = ∫ y, gj j y := by
    intro j
    set x := j.1 with hx
    set σQ : C(DeltaQ 2, S.carrier) := (σ0 x).comp (toStd 2) with hσQ
    have hdecQ : toQ 2 z = simplexChain σQ 1 + dL 2 (toQ 3 (τ0 x)) + toQ 2 (α0 x) := by
      conv_lhs => rw [hdec x]
      rw [map_add, map_add, toQ_single, one_smul, ← toQ_boundary]
    have htri : ∀ u : DeltaQ 2, chartAt ℂ x (σQ u) = AN.triangleMap (ta x) (tb x) (tc x) (toStd 2 u) := by
      intro u
      show chartAt ℂ x (σ0 x (toStd 2 u)) = _
      rw [hσ0, (chartAt ℂ x).right_inv (htar _ _)]
    have htm : ∀ u : DeltaQ 2, AN.triangleMap (ta x) (tb x) (tc x) (toStd 2 u) =
        (co u 0 : ℝ) • ta x + (co u 1 : ℝ) • tb x + (co u 2 : ℝ) • tc x := fun _ => rfl
    have hσQL : range σQ ⊆ range (σ0 x) := by
      rw [hσQ, ContinuousMap.coe_comp]
      exact range_comp_subset_range _ _
    have hsmα : ∀ᶠ m in atTop, Carried (fun s => (∃ i, range s ⊆ ball i (δ0 / 2)) ∧
        range s ⊆ A x) (Sp S.carrier 2 m (toQ 2 (α0 x))) :=
      eventually_small _ hUo hUc (carried_toQ 2 (α0 x))
    have hsmτ : ∀ᶠ m in atTop, Carried (fun s => (∃ i, range s ⊆ ball i (δ0 / 2)) ∧
        range s ⊆ univ) (Sp S.carrier 3 m (toQ 3 (τ0 x))) :=
      eventually_small _ hUo hUc ((carried_any _).mono fun _ _ => subset_univ _)
    have hsmσ : ∀ᶠ m in atTop, Carried (fun s => (∃ i, range s ⊆ ball i (δ0 / 2)) ∧
        range s ⊆ range σQ) (Sp S.carrier 2 m (simplexChain σQ 1)) :=
      eventually_small _ hUo hUc (carried_simplex (Subset.rfl))
    filter_upwards [hsmα, hsmτ, hsmσ] with m hα hτ hσm
    have h1 : ev (VΦ j) (Sp S.carrier 2 m (toQ 2 (α0 x))) = 0 := by
      have h := eq_of_carried hα (ev (VΦ j)) 0 fun s hs => by
        rw [ev_simplex, LinearMap.zero_apply]
        have h0 : s (vtx 2 0) ∉ N j := by
          intro h
          have hW' := hη1 j (hNL j h)
          exact hW'.2 (hs.2 (mem_range_self _))
        exact if_neg h0
      simpa using h
    have h2 : ev (VΦ j) (Sp S.carrier 2 m (dL 2 (toQ 3 (τ0 x)))) = 0 := by
      rw [← Sp_d]
      have h := eq_of_carried hτ (ev (VΦ j) ∘ₗ dL 2) 0 fun s hs => by
        rw [LinearMap.comp_apply, LinearMap.zero_apply]
        obtain ⟨i, hi⟩ := hs.1
        exact hco j s (hsmall 3 s i hi)
      simpa using h
    have h3 : ev (VΦ j) (Sp S.carrier 2 m (simplexChain σQ 1)) =
        ev (Vseg j) (Sp S.carrier 2 m (simplexChain σQ 1)) := by
      refine eq_of_carried hσm _ _ fun s hs => ?_
      rw [ev_simplex, ev_simplex]
      obtain ⟨i, hi⟩ := hs.1
      exact hΦV j s (hsmall 2 s i hi) (Or.inr (hσQL (hs.2 (mem_range_self _))))
    have h4 : ev (Vseg j) (Sp S.carrier 2 m (simplexChain σQ 1)) =
        ev (Vseg j) (simplexChain σQ 1) := by
      have h := Sp_sub 1 m (simplexChain σQ (1 : ℚ))
      have h5 : ∀ i, ev (Vseg j) (Sp S.carrier 2 i (Td S.carrier 1
          (dL 1 (simplexChain σQ 1)))) = 0 := by
        intro i
        rw [dL_simplex, map_sum, map_sum, map_sum]
        refine Finset.sum_eq_zero fun k _ => ?_
        rw [_root_.map_smul, _root_.map_smul, _root_.map_smul]
        set e : C(DeltaQ 1, S.carrier) := σQ.comp (BarySubdiv.cofaceTop 1 k) with he
        have hcar : Carried (fun s => range s ⊆ range e)
            (Sp S.carrier 2 i (Td S.carrier 1 (simplexChain e 1))) :=
          Sp_range i (Td_range (carried_simplex (Subset.rfl)))
        have hzero := eq_of_carried hcar (ev (Vseg j)) 0 fun s hs => by
          rw [ev_simplex, LinearMap.zero_apply]
          obtain ⟨P, Q, hPQ⟩ : ∃ P Q : ℂ, ∀ u : DeltaQ 1, ∃ r : ℝ,
              chartAt ℂ x (e u) = P + r • (Q - P) := by
            have hk : ∀ u : DeltaQ 1, co (BarySubdiv.cofaceTop 1 k u) k = 0 := by
              intro u
              rw [cofaceTop_co]
              exact Finset.sum_eq_zero fun l _ => if_neg (Fin.succAbove_ne k l)
            have hsum : ∀ u : DeltaQ 1, (co (BarySubdiv.cofaceTop 1 k u) 0 : ℝ) +
                (co (BarySubdiv.cofaceTop 1 k u) 1 : ℝ) +
                (co (BarySubdiv.cofaceTop 1 k u) 2 : ℝ) = 1 := by
              intro u
              have h := co_sum_real (BarySubdiv.cofaceTop 1 k u)
              rwa [show (∑ i : Fin (1 + 1 + 1), (co (BarySubdiv.cofaceTop 1 k u) i : ℝ)) = _
                from Fin.sum_univ_three _] at h
            have hval : ∀ u : DeltaQ 1, chartAt ℂ x (e u) =
                (co (BarySubdiv.cofaceTop 1 k u) 0 : ℝ) • ta x +
                (co (BarySubdiv.cofaceTop 1 k u) 1 : ℝ) • tb x +
                (co (BarySubdiv.cofaceTop 1 k u) 2 : ℝ) • tc x := fun u =>
              (htri (BarySubdiv.cofaceTop 1 k u)).trans (htm _)
            have hk3 : k = (0 : Fin 3) ∨ k = (1 : Fin 3) ∨ k = (2 : Fin 3) := by
              rcases k with ⟨n, hn⟩
              have : n = 0 ∨ n = 1 ∨ n = 2 := by omega
              rcases this with rfl | rfl | rfl
              · exact Or.inl rfl
              · exact Or.inr (Or.inl rfl)
              · exact Or.inr (Or.inr rfl)
            rcases hk3 with h | h | h
            · refine ⟨tb x, tc x, fun u => ⟨(co (BarySubdiv.cofaceTop 1 k u) 2 : ℝ), ?_⟩⟩
              have h0 : co (BarySubdiv.cofaceTop 1 k u) (0 : Fin 3) = 0 := h ▸ hk u
              have h1 := hsum u
              rw [h0, NNReal.coe_zero, zero_add] at h1
              rw [hval, h0, NNReal.coe_zero, zero_smul, zero_add,
                show (co (BarySubdiv.cofaceTop 1 k u) 1 : ℝ) =
                  1 - (co (BarySubdiv.cofaceTop 1 k u) 2 : ℝ) by linarith]
              module
            · refine ⟨ta x, tc x, fun u => ⟨(co (BarySubdiv.cofaceTop 1 k u) 2 : ℝ), ?_⟩⟩
              have h0 : co (BarySubdiv.cofaceTop 1 k u) (1 : Fin 3) = 0 := h ▸ hk u
              have h1 := hsum u
              rw [h0, NNReal.coe_zero, add_zero] at h1
              rw [hval, h0, NNReal.coe_zero, zero_smul, add_zero,
                show (co (BarySubdiv.cofaceTop 1 k u) 0 : ℝ) =
                  1 - (co (BarySubdiv.cofaceTop 1 k u) 2 : ℝ) by linarith]
              module
            · refine ⟨ta x, tb x, fun u => ⟨(co (BarySubdiv.cofaceTop 1 k u) 1 : ℝ), ?_⟩⟩
              have h0 : co (BarySubdiv.cofaceTop 1 k u) (2 : Fin 3) = 0 := h ▸ hk u
              have h1 := hsum u
              rw [h0, NNReal.coe_zero, add_zero] at h1
              rw [hval, h0, NNReal.coe_zero, zero_smul, add_zero,
                show (co (BarySubdiv.cofaceTop 1 k u) 0 : ℝ) =
                  1 - (co (BarySubdiv.cofaceTop 1 k u) 1 : ℝ) by linarith]
              module
          have hvert : ∀ v : Fin 3, ∃ r : ℝ, chartAt ℂ x (s (vtx 2 v)) = P + r • (Q - P) := by
            intro v
            obtain ⟨u, hu⟩ := hs (mem_range_self (vtx 2 v))
            obtain ⟨r, hr⟩ := hPQ u
            exact ⟨r, by rw [← hu, hr]⟩
          obtain ⟨r0, hr0⟩ := hvert 0
          obtain ⟨r1, hr1⟩ := hvert 1
          obtain ⟨r2, hr2⟩ := hvert 2
          show loop (B j) (chartAt ℂ x (s (vtx 2 0))) (chartAt ℂ x (s (vtx 2 1)))
            (chartAt ℂ x (s (vtx 2 2))) = 0
          rw [hr0, hr1, hr2]
          exact loop_collinear (hBs j) (hgs j).continuous (hBd j) P Q r0 r1 r2
        rw [LinearMap.zero_apply] at hzero
        rw [hzero, smul_zero]
      have h6 := congrArg (ev (Vseg j)) h
      rw [map_sub, map_add, hsegco, zero_add, map_sum, Finset.sum_eq_zero fun i _ => h5 i] at h6
      exact sub_eq_zero.1 h6
    have h7 : ev (Vseg j) (simplexChain σQ 1) = ∫ y, gj j y := by
      rw [ev_simplex]
      show loop (B j) (chartAt ℂ x (σQ (vtx 2 0))) (chartAt ℂ x (σQ (vtx 2 1)))
        (chartAt ℂ x (σQ (vtx 2 2))) = _
      have hv : ∀ v : Fin 3, chartAt ℂ x (σQ (vtx 2 v)) =
          (if (0 : Fin 3) = v then (1:ℝ) else 0) • ta x +
          (if (1 : Fin 3) = v then (1:ℝ) else 0) • tb x +
          (if (2 : Fin 3) = v then (1:ℝ) else 0) • tc x := by
        intro v
        rw [htri, htm, vtx_co, vtx_co, vtx_co]
        congr 1
        · congr 1
          · split_ifs <;> simp
          · split_ifs <;> simp
        · split_ifs <;> simp
      have hv0 : chartAt ℂ x (σQ (vtx 2 0)) = ta x := by
        rw [hv, if_pos rfl, if_neg (by decide), if_neg (by decide)]
        simp
      have hv1 : chartAt ℂ x (σQ (vtx 2 1)) = tb x := by
        rw [hv, if_neg (by decide), if_pos rfl, if_neg (by decide)]
        simp
      have hv2 : chartAt ℂ x (σQ (vtx 2 2)) = tc x := by
        rw [hv, if_neg (by decide), if_neg (by decide), if_pos rfl]
        simp
      rw [hv0, hv1, hv2]
      refine loop_eq_integral (hBs j) (hgs j).continuous (hBd j) _ _ _ ?_ fun y hy => ?_
      · have h := hpos x
        unfold AN.IsPositiveTriangle at h
        simp only [Complex.mul_im, Complex.conj_re, Complex.conj_im, neg_mul] at h
        unfold det2
        linarith
      · by_contra hne
        have hy' : y ∈ chartAt ℂ x '' tsupport (ρ j) := by
          by_contra hn
          exact hne (gfun_zero J S f x (ρ j) hn)
        obtain ⟨p, hp, rfl⟩ := hy'
        exact hy (interior_subset (hKW j hp).1.2)
    rw [hdecQ, map_add, map_add, map_add, map_add, h1, h2, h3, h4, h7, add_zero, add_zero]
  -- conclusion
  have hbig : ∀ᶠ m in atTop, Carried (fun s => (∃ i, range s ⊆ ball i (δ0 / 2)) ∧
      range s ⊆ univ) (Sp S.carrier 2 m (toQ 2 z)) :=
    eventually_small _ hUo hUc ((carried_any _).mono fun _ _ => subset_univ _)
  have hmassall : ∀ᶠ m in atTop, ∀ j : t, ev (VΦ j) (Sp S.carrier 2 m (toQ 2 z)) = ∫ y, gj j y :=
    eventually_all.2 hmass
  obtain ⟨m, ⟨hm1, hm2⟩, hm3⟩ := ((hbig.and hmassall).and (hC _ τw hpush)).exists
  set fc : C(S.carrier, X) := ⟨f, hf.continuous⟩ with hfc
  have hnat : Sp X 2 m (toQ 2 (pushChain fc 2 z)) = onL 2 fc (Sp S.carrier 2 m (toQ 2 z)) := by
    rw [toQ_push, Sp_natural]
  rw [hnat, ev_onL] at hm3
  have hcyc : dL 1 (Sp S.carrier 2 m (toQ 2 z)) = 0 := by
    rw [Sp_d, toQ_boundary, hz0, map_zero, map_zero]
  have htot : ev (fun s => valX M gX (fc.comp s)) (Sp S.carrier 2 m (toQ 2 z)) =
      (∑ j, ev (VΦ j) + ev lam ∘ₗ dL 1) (Sp S.carrier 2 m (toQ 2 z)) := by
    refine eq_of_carried hm1 _ _ fun s hs => ?_
    obtain ⟨i, hi⟩ := hs.1
    have h := hsmall 2 s i hi
    rw [ev_simplex, LinearMap.add_apply, LinearMap.sum_apply, LinearMap.comp_apply,
      show lam = fun e : C(DeltaQ 1, S.carrier) => Λ (e (vtx 1 0)) (e (vtx 1 1)) from rfl,
      ev_dL2]
    simp only [ev_simplex]
    exact hid _ _ _ (h 1 0) (h 2 0) (h 2 1)
  rw [← hm3, htot, LinearMap.add_apply, LinearMap.sum_apply, LinearMap.comp_apply, hcyc, map_zero,
    add_zero]
  exact Finset.sum_congr rfl fun j _ => hm2 j

omit hf hcr

theorem proved :
    ∀ {E X : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace X]
      [ChartedSpace E X] (M : ClosedSymplectic E X) (J : TameJ M),
      ∀ (β : H₂ X) (g n : ℕ), ∃ C : ℝ≥0, ∀ a : StableMap J β g n,
        surfaceEnergy J a.domain.curve.surface (a.u ∘ a.domain.curve.ν) Set.univ ≤ C := by
  intro E X _ _ _ _ M J β g n
  haveI := M.symp.manifold
  haveI : FiniteDimensional ℝ E := M.symp.finite
  haveI := M.hausdorff
  haveI := M.compact
  haveI : SecondCountableTopology X := ChartedSpace.secondCountable_of_sigmaCompact E X
  letI : MetricSpace X := TopologicalSpace.metrizableSpaceMetric X
  obtain ⟨gX, _⟩ := Mesh.exists_good E X 1 one_pos
  obtain ⟨⟨w, hw⟩, hβ⟩ : ∃ y, Submodule.Quotient.mk y = β := Submodule.Quotient.mk_surjective _ β
  have hw0 : boundary 2 w = 0 := relChains_empty 1 hw
  obtain ⟨C, hC⟩ := exists_class_value M gX w hw0
  refine ⟨C.toNNReal, fun a => ?_⟩
  set S := a.domain.curve.surface with hS
  set f : S.carrier → X := a.u ∘ a.domain.curve.ν with hfdef
  have hf : ContMDiff 𝓘(ℝ, ℂ) 𝓘(ℝ, E) ∞ f := a.hol.1
  have hcr : ∀ z, CR J f z := cr_of_normalization J S a.domain.curve.ν a.u a.hol
  obtain ⟨hfc, c, hfund, hpush⟩ := a.represents
  obtain ⟨⟨z, hz⟩, rfl⟩ : ∃ y, Submodule.Quotient.mk y = c := Submodule.Quotient.mk_surjective _ c
  have hfund' : AN.IsFundamentalClass S (relClass z hz) := hfund
  have hpush' : relClass (pushChain ⟨f, hf.continuous⟩ 2 z)
      (pushChain_relCycles _ (fun _ h => h.elim) 2 hz) = relClass w hw :=
    hpush.trans hβ.symm
  have h1 := (Submodule.Quotient.eq _).1 hpush'
  rw [Submodule.mem_comap] at h1
  obtain ⟨b1, ⟨τw, rfl⟩, α, hα, hsum⟩ := Submodule.mem_sup.1 h1
  have hα0 : α = 0 := relChains_empty 2 hα
  rw [hα0, add_zero] at hsum
  have hsum' : boundary 3 τw = pushChain ⟨f, hf.continuous⟩ 2 z - w := hsum
  have hpw : pushChain ⟨f, hf.continuous⟩ 2 z = w + boundary 3 τw := by
    rw [hsum']
    abel
  obtain ⟨ι, _, q, ρ, hρs, hρ0, hρ1, hK, hCeq⟩ :=
    value_eq J S f hf hcr gX w C hC z hz hfund' τw hpw
  have h := energy_le J S f hf hcr q ρ hρs hρ0 hρ1 hK
  rw [← hCeq] at h
  exact h

end ImplicitAtlas.Impl.Full.GW.GromovEnergyBound.Basic
