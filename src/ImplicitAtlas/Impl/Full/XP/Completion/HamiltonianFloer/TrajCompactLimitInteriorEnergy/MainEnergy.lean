import ImplicitAtlas.Specs.Full.HF.TrajCompactLimitInteriorSplit
import ImplicitAtlas.Impl.Full.XP.Completion.HamiltonianFloer.TrajCompactLimitBreaking.Anchor

set_option synthInstance.maxHeartbeats 400000
set_option maxHeartbeats 2400000

noncomputable section

open scoped Classical Manifold Topology ContDiff ENNReal NNReal
open Filter MeasureTheory

namespace ImplicitAtlas.Impl.Full.XP.Completion.HamiltonianFloer.TrajCompactLimitInteriorEnergy

open ImplicitAtlas.Full ImplicitAtlas.Full.HF ImplicitAtlas.Full.HF.HamiltonianFloerSplit
open ImplicitAtlas.Full.HF.TrajectoriesSplit ImplicitAtlas.Full.HF.TrajCompactSplit
open ImplicitAtlas.Full.HF.TrajCompactLimitSplit
open ImplicitAtlas.Full.HF.TrajCompactLimitInteriorSplit
open ImplicitAtlas.Impl.Full.XP.Completion.HamiltonianFloer.TrajCompactLimitBreaking

section Helpers

/-- A sequence converges to `L` if every subsequence has a further subsequence converging to `L`. -/
theorem tendsto_of_subseq_tendsto {Y : Type*} [TopologicalSpace Y] {f : ℕ → Y} {L : Y}
    (h : ∀ φ : ℕ → ℕ, StrictMono φ → ∃ ψ : ℕ → ℕ, StrictMono ψ ∧ Tendsto (f ∘ φ ∘ ψ) atTop (𝓝 L)) :
    Tendsto f atTop (𝓝 L) := by
  rw [tendsto_nhds]
  intro U hU hLU
  by_contra hnot
  have hfreq : ∃ᶠ m in atTop, f m ∉ U := not_eventually.mp hnot
  obtain ⟨φ, hφ_mono, hφ_bad⟩ := extraction_of_frequently_atTop hfreq
  obtain ⟨ψ, _, hψ_lim⟩ := h φ hφ_mono
  obtain ⟨m, hm⟩ := (hψ_lim.eventually (hU.mem_nhds hLU)).exists
  exact hφ_bad (ψ m) hm

private lemma sigmaFinite_volume_real : SigmaFinite (volume : Measure ℝ) :=
  ⟨⟨⟨fun n => Set.Icc (-(n : ℝ)) n,
    fun _ => Set.mem_univ _,
    fun n => by rw [Real.volume_Icc]; exact ENNReal.ofReal_lt_top,
    Set.iUnion_eq_univ_iff.mpr fun x => ⟨Nat.ceil |x|, by
      have h1 : |x| ≤ Nat.ceil |x| := Nat.le_ceil |x|
      exact ⟨by linarith [neg_le_abs x], le_trans (le_abs_self x) h1⟩⟩⟩⟩⟩

private lemma sigmaFinite_volume_complex : SigmaFinite (volume : Measure ℂ) :=
  ⟨⟨⟨fun n => Metric.closedBall (0 : ℂ) n,
    fun _ => Set.mem_univ _,
    fun n => (isCompact_closedBall (0 : ℂ) n).measure_lt_top,
    Set.iUnion_eq_univ_iff.mpr fun z => ⟨Nat.ceil ‖z‖, by
      simp [Metric.mem_closedBall, dist_zero_right, Nat.le_ceil]⟩⟩⟩⟩

private lemma volume_preserving_equivRealProdCLM :
    MeasurePreserving Complex.equivRealProdCLM volume volume := by
  haveI : SigmaFinite (volume : Measure ℂ) := sigmaFinite_volume_complex
  haveI : SigmaFinite (volume : Measure ℝ) := sigmaFinite_volume_real
  have h1 := Complex.orthonormalBasisOneI.repr.measurePreserving
  have h2 := EuclideanSpace.volume_preserving_measurableEquiv (Fin 2)
  have h3 := MeasureTheory.volume_preserving_finTwoArrow ℝ
  have h4 := h3.comp (h2.comp h1)
  have heq : (⇑(MeasurableEquiv.finTwoArrow (α := ℝ)) ∘
      ⇑(EuclideanSpace.measurableEquiv (Fin 2)) ∘
      ⇑Complex.orthonormalBasisOneI.repr : ℂ → ℝ × ℝ) =
      Complex.equivRealProdCLM := by
    ext z <;> rfl
  rwa [heq] at h4

private lemma complex_isCompact_closedBall (w₀ : ℂ) (r : ℝ) :
    IsCompact (Metric.closedBall w₀ r) :=
  isCompact_closedBall w₀ r

private lemma complex_singleton_measure_zero (z : ℂ) :
    (volume : Measure ℂ) ({z} : Set ℂ) = 0 := by
  haveI : SigmaFinite (volume : Measure ℝ) := sigmaFinite_volume_real
  have hmeas : MeasurableSet ({Complex.equivRealProdCLM z} : Set (ℝ × ℝ)) :=
    isClosed_singleton.measurableSet
  have hpre : Complex.equivRealProdCLM ⁻¹' ({Complex.equivRealProdCLM z} : Set (ℝ × ℝ)) = {z} := by
    ext w
    simp only [Set.mem_preimage, Set.mem_singleton_iff]
    exact Complex.equivRealProdCLM.injective.eq_iff
  rw [← hpre, volume_preserving_equivRealProdCLM.measure_preimage hmeas.nullMeasurableSet]
  have hprod : ({Complex.equivRealProdCLM z} : Set (ℝ × ℝ)) =
      {(Complex.equivRealProdCLM z).1} ×ˢ {(Complex.equivRealProdCLM z).2} := by
    ext ⟨a, b⟩; simp [Prod.ext_iff]
  rw [hprod, Measure.volume_eq_prod, Measure.prod_prod, Real.volume_singleton, zero_mul]

private lemma complex_finite_measure_zero {s : Set ℂ} (hs : s.Finite) :
    (volume : Measure ℂ) s = 0 := by
  rw [← Set.biUnion_of_singleton s]
  exact (MeasureTheory.measure_biUnion_null_iff hs.countable).2 fun z _ =>
    complex_singleton_measure_zero z

variable {E X : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace X] [ChartedSpace E X] {M : GW.ClosedSymplectic E X} {n : ℕ}
  {σ : AN.FloerHamiltonianSimplex M.symp n}

private lemma angleCircle_mk_zsmul (k : ℤ) :
    (((k : ℝ) * (2 * Real.pi) : ℝ) : AN.AngleCircle) = 0 := by
  rw [QuotientAddGroup.eq_zero_iff]
  exact ⟨k, by simp [zsmul_eq_mul]⟩

private lemma floerTime_mk_int (k : ℤ) :
    ((k : ℝ) : AN.FloerTime) = 0 := by
  rw [QuotientAddGroup.eq_zero_iff]
  exact ⟨k, by simp [zsmul_eq_mul]⟩

/-- On a smooth map `u : AN.Cylinder → X`, `rescaledFloerDensity` at `t₀ = 0, r = 1` agrees
with `AN.floerEnergyDensity` at `(w.im, w.re)`. -/
theorem rescaledFloerDensity_eq_floerEnergyDensity
    (ℓ : ℝ → AN.FloerSimplex n) (u : AN.Cylinder → X) (w : ℂ)
    (hd : MDifferentiableAt 𝓘(ℝ, ℂ) 𝓘(ℝ, E)
      (fun z : ℂ => u ((z.im : AN.AngleCircle), z.re)) w) :
    rescaledFloerDensity σ ℓ 0 1 (fun z : ℂ => u ((z.im : AN.AngleCircle), z.re)) w =
      AN.floerEnergyDensity σ ℓ (fun q : ℝ × ℝ => u ((q.1 : AN.AngleCircle), q.2)) w.im w.re := by
  let f : ℂ → X := fun z => u ((z.im : AN.AngleCircle), z.re)
  let gs : ℝ → ℂ := fun s' => (s' : ℂ) + (w.im : ℂ) * Complex.I
  let gt : ℝ → ℂ := fun t' => (w.re : ℂ) + (t' : ℂ) * Complex.I
  have hgs_eq : gs w.re = w := Complex.re_add_im w
  have hgt_eq : gt w.im = w := Complex.re_add_im w
  have hgs_d : HasDerivAt gs (1 : ℂ) w.re := by
    simpa using (Complex.ofRealCLM.hasDerivAt (x := w.re)).add_const ((w.im : ℂ) * Complex.I)
  have hgt_d : HasDerivAt gt Complex.I w.im := by
    have h1 : HasDerivAt (fun t' : ℝ => (t' : ℂ) * Complex.I) (1 * Complex.I) w.im :=
      (Complex.ofRealCLM.hasDerivAt (x := w.im)).mul_const Complex.I
    simpa using (hasDerivAt_const w.im (w.re : ℂ)).add h1
  have hds : mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, E) (fun s' : ℝ => u ((w.im : AN.AngleCircle), s')) w.re (1 : ℝ) =
      mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, E) f w (1 : ℂ) := by
    have hcomp_eq : (fun s' : ℝ => u ((w.im : AN.AngleCircle), s')) = f ∘ gs := by
      funext s'
      simp [f, gs]
    rw [hcomp_eq]
    have hgs_md : MDifferentiableAt 𝓘(ℝ, ℝ) 𝓘(ℝ, ℂ) gs w.re :=
      hgs_d.differentiableAt.mdifferentiableAt
    have hd' : MDifferentiableAt 𝓘(ℝ, ℂ) 𝓘(ℝ, E) f (gs w.re) := by rwa [hgs_eq]
    have h1 := mfderiv_comp w.re hd' hgs_md
    have h2 : mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, E) (f ∘ gs) w.re (1 : ℝ) =
      mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, E) f (gs w.re) (mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, ℂ) gs w.re (1 : ℝ)) :=
      congrArg (fun L => L (1 : ℝ)) h1
    refine h2.trans ?_
    rw [mfderiv_eq_fderiv, hgs_d.hasFDerivAt.fderiv, hgs_eq]
    exact congrArg (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, E) f w)
      (by simp [ContinuousLinearMap.smulRight_apply] :
        (ContinuousLinearMap.smulRight (1 : ℝ →L[ℝ] ℝ) (1 : ℂ)) (1 : ℝ) = (1 : ℂ))
  have hdt : mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, E) (fun t' : ℝ => u ((t' : AN.AngleCircle), w.re)) w.im (1 : ℝ) =
      mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, E) f w Complex.I := by
    have hcomp_eq : (fun t' : ℝ => u ((t' : AN.AngleCircle), w.re)) = f ∘ gt := by
      funext t'
      simp [f, gt]
    rw [hcomp_eq]
    have hgt_md : MDifferentiableAt 𝓘(ℝ, ℝ) 𝓘(ℝ, ℂ) gt w.im :=
      hgt_d.differentiableAt.mdifferentiableAt
    have hd' : MDifferentiableAt 𝓘(ℝ, ℂ) 𝓘(ℝ, E) f (gt w.im) := by rwa [hgt_eq]
    have h1 := mfderiv_comp w.im hd' hgt_md
    have h2 : mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, E) (f ∘ gt) w.im (1 : ℝ) =
      mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, E) f (gt w.im) (mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, ℂ) gt w.im (1 : ℝ)) :=
      congrArg (fun L => L (1 : ℝ)) h1
    refine h2.trans ?_
    rw [mfderiv_eq_fderiv, hgt_d.hasFDerivAt.fderiv, hgt_eq]
    exact congrArg (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, E) f w)
      (by simp [ContinuousLinearMap.smulRight_apply] :
        (ContinuousLinearMap.smulRight (1 : ℝ →L[ℝ] ℝ) Complex.I) (1 : ℝ) = Complex.I)
  unfold rescaledFloerDensity AN.floerEnergyDensity
  simp only [zero_add, one_mul]
  rw [hds, hdt]

/-- Real translation in `s` preserves `rescaledFloerDensity` at `t₀ = 0, r = 1`. -/
theorem rescaledFloerDensity_shift (ℓ : ℝ → AN.FloerSimplex n) (u : ℂ → X) (s₀ : ℝ) (w : ℂ) :
    rescaledFloerDensity σ (fun s => ℓ (s + s₀)) 0 1 (fun z => u (z + (s₀ : ℂ))) w =
      rescaledFloerDensity σ ℓ 0 1 u (w + (s₀ : ℂ)) := by
  let g : ℂ → ℂ := fun z => z + (s₀ : ℂ)
  have hg_d : HasFDerivAt g (ContinuousLinearMap.id ℝ ℂ) w :=
    (hasFDerivAt_id w).add_const (s₀ : ℂ)
  have hmf : mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, E) (u ∘ g) w = mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, E) u (g w) := by
    by_cases hu : MDifferentiableAt 𝓘(ℝ, ℂ) 𝓘(ℝ, E) u (g w)
    · rw [mfderiv_comp w hu hg_d.differentiableAt.mdifferentiableAt, mfderiv_eq_fderiv,
        hg_d.fderiv]
      ext v; rfl
    · have hnot : ¬ MDifferentiableAt 𝓘(ℝ, ℂ) 𝓘(ℝ, E) (u ∘ g) w := by
        intro hcomp
        have hg' : HasFDerivAt (fun z : ℂ => z - (s₀ : ℂ)) (ContinuousLinearMap.id ℝ ℂ) (g w) :=
          (hasFDerivAt_id (g w)).sub_const (s₀ : ℂ)
        have hcomp' : MDifferentiableAt 𝓘(ℝ, ℂ) 𝓘(ℝ, E) (u ∘ g) (g w - (s₀ : ℂ)) := by
          simpa [g] using hcomp
        have hcomp2 : MDifferentiableAt 𝓘(ℝ, ℂ) 𝓘(ℝ, E) ((u ∘ g) ∘ fun z : ℂ => z - (s₀ : ℂ)) (g w) :=
          hcomp'.comp (g w) hg'.differentiableAt.mdifferentiableAt
        have heq : ((u ∘ g) ∘ fun z : ℂ => z - (s₀ : ℂ)) = u := by
          funext z; simp [g]
        rw [heq] at hcomp2
        exact hu hcomp2
      rw [mfderiv_zero_of_not_mdifferentiableAt hnot, mfderiv_zero_of_not_mdifferentiableAt hu]
  unfold rescaledFloerDensity
  have hre : (w + (s₀ : ℂ)).re = w.re + s₀ := by simp
  have him : (w + (s₀ : ℂ)).im = w.im := by simp
  rw [show (fun z : ℂ => u (z + (s₀ : ℂ))) = u ∘ g from rfl, hmf, hre, him]
  rfl

/-- `2π`-periodicity in `w.im` of `rescaledFloerDensity` for maps factored through `AN.AngleCircle`. -/
theorem rescaledFloerDensity_period (ℓ : ℝ → AN.FloerSimplex n) (u : AN.Cylinder → X)
    (k : ℤ) (w : ℂ) :
    rescaledFloerDensity σ ℓ 0 1 (fun z => u ((z.im : AN.AngleCircle), z.re))
      (w + ((k : ℝ) * (2 * Real.pi) : ℂ) * Complex.I) =
      rescaledFloerDensity σ ℓ 0 1 (fun z => u ((z.im : AN.AngleCircle), z.re)) w := by
  let c : ℂ := ((k : ℝ) * (2 * Real.pi) : ℂ) * Complex.I
  let f : ℂ → X := fun z => u ((z.im : AN.AngleCircle), z.re)
  have hper : ∀ z : ℂ, f (z + c) = f z := by
    intro z
    have hre_z : (z + c).re = z.re := by simp [c]
    have him_z : (z + c).im = z.im + (k : ℝ) * (2 * Real.pi) := by simp [c]
    change u (((z + c).im : AN.AngleCircle), (z + c).re) = u ((z.im : AN.AngleCircle), z.re)
    rw [hre_z, him_z, QuotientAddGroup.mk_add, angleCircle_mk_zsmul k, add_zero]
  have hfg : (f ∘ fun z : ℂ => z + c) = f := funext hper
  have hmf : mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, E) f (w + c) = mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, E) f w := by
    have hg_d : HasFDerivAt (fun z : ℂ => z + c) (ContinuousLinearMap.id ℝ ℂ) w :=
      (hasFDerivAt_id w).add_const c
    by_cases hu : MDifferentiableAt 𝓘(ℝ, ℂ) 𝓘(ℝ, E) f (w + c)
    · have h1 := mfderiv_comp w hu hg_d.differentiableAt.mdifferentiableAt
      rw [hfg, mfderiv_eq_fderiv, hg_d.fderiv] at h1
      ext v
      exact (congrArg (fun L => L v) h1).symm
    · have hnot : ¬ MDifferentiableAt 𝓘(ℝ, ℂ) 𝓘(ℝ, E) f w := by
        intro hw
        have hg' : HasFDerivAt (fun z : ℂ => z - c) (ContinuousLinearMap.id ℝ ℂ) (w + c) :=
          (hasFDerivAt_id (w + c)).sub_const c
        have hw' : MDifferentiableAt 𝓘(ℝ, ℂ) 𝓘(ℝ, E) f (w + c - c) := by simpa using hw
        have hcomp : MDifferentiableAt 𝓘(ℝ, ℂ) 𝓘(ℝ, E) (f ∘ fun z : ℂ => z - c) (w + c) :=
          hw'.comp (w + c) hg'.differentiableAt.mdifferentiableAt
        have heq : (f ∘ fun z : ℂ => z - c) = f := by
          funext z
          simpa [sub_add_cancel] using (hper (z - c)).symm
        rw [heq] at hcomp
        exact hu hcomp
      rw [mfderiv_zero_of_not_mdifferentiableAt hu, mfderiv_zero_of_not_mdifferentiableAt hnot]
  have hre : (w + c).re = w.re := by simp [c]
  have him : (w + c).im = w.im + (k : ℝ) * (2 * Real.pi) := by simp [c]
  have htime : ((((0 + 1 * (w + c).im) / (2 * Real.pi) : ℝ)) : AN.FloerTime) =
      ((((0 + 1 * w.im) / (2 * Real.pi) : ℝ)) : AN.FloerTime) := by
    rw [him, zero_add, one_mul, zero_add, one_mul, add_div,
      mul_div_cancel_right₀ _ (by positivity : (2 : ℝ) * Real.pi ≠ 0),
      QuotientAddGroup.mk_add, floerTime_mk_int k, add_zero]
  unfold rescaledFloerDensity
  rw [show (fun z : ℂ => u ((z.im : AN.AngleCircle), z.re)) = f from rfl, hper w, hmf, hre, htime]
  rfl

/-- Shifting `s` preserves `IsRescaledMorsePath 1`. -/
theorem isRescaledMorsePath_shift {ℓ : ℝ → AN.FloerSimplex n}
    (h : IsRescaledMorsePath 1 ℓ) (s₀ : ℝ) :
    IsRescaledMorsePath 1 (fun s => ℓ (s + s₀)) := by
  refine ⟨h.1, h.2.1, h.2.2.1.comp (contDiff_id.add contDiff_const), ?_⟩
  intro s j
  have hd := (h.2.2.2 (s + s₀) j).comp s ((hasDerivAt_id s).add_const s₀)
  simpa [Function.comp] using hd

/-- Shifting `w` by `(s₀ : ℂ)` preserves `IsRescaledFloerOn σ ℓ 0 1 u Set.univ`. -/
theorem isRescaledFloerOn_shift {ℓ : ℝ → AN.FloerSimplex n} {u : ℂ → X}
    (h : IsRescaledFloerOn σ ℓ 0 1 u Set.univ) (s₀ : ℝ) :
    IsRescaledFloerOn σ (fun s => ℓ (s + s₀)) 0 1 (fun z => u (z + (s₀ : ℂ))) Set.univ := by
  let g : ℂ → ℂ := fun z => z + (s₀ : ℂ)
  have hg_sm : ContMDiff 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) ∞ g :=
    (contDiff_id.add contDiff_const).contMDiff
  refine ⟨(contMDiffOn_univ.mp h.1).comp hg_sm |>.contMDiffOn, ?_⟩
  intro w _
  have hg_d : HasFDerivAt g (ContinuousLinearMap.id ℝ ℂ) w :=
    (hasFDerivAt_id w).add_const (s₀ : ℂ)
  have hu : MDifferentiableAt 𝓘(ℝ, ℂ) 𝓘(ℝ, E) u (g w) :=
    (contMDiffOn_univ.mp h.1).mdifferentiable (by simp) (g w)
  have hmf : mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, E) (u ∘ g) w = mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, E) u (g w) := by
    rw [mfderiv_comp w hu hg_d.differentiableAt.mdifferentiableAt, mfderiv_eq_fderiv,
      hg_d.fderiv]
    ext v; rfl
  have heq := h.2 (g w) (Set.mem_univ _)
  have hre : (g w).re = w.re + s₀ := by simp [g]
  have him : (g w).im = w.im := by simp [g]
  rw [hre, him] at heq
  change (σ.almostComplex (ℓ (w.re + s₀))).endo (u (g w)) (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, E) (u ∘ g) w (1 : ℂ)) + _ =
    mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, E) (u ∘ g) w Complex.I
  rw [hmf]
  exact heq

/-- Measure-preserving equivalence `ℝ × ℝ ≃ᵐ ℂ` sending `(t, s) ↦ s + i t`. -/
def cylToComplex : ℝ × ℝ ≃ᵐ ℂ :=
  (MeasurableEquiv.prodComm (α := ℝ) (β := ℝ)).trans
    Complex.equivRealProdCLM.toHomeomorph.symm.toMeasurableEquiv

theorem cylToComplex_apply (q : ℝ × ℝ) :
    cylToComplex q = (q.2 : ℂ) + (q.1 : ℂ) * Complex.I := by
  change Complex.equivRealProdCLM.symm (q.2, q.1) = _
  simp [Complex.equivRealProdCLM_symm_apply]

theorem cylToComplex_symm_apply (w : ℂ) :
    cylToComplex.symm w = (w.im, w.re) := by
  change Prod.swap (Complex.equivRealProdCLM w) = (w.im, w.re)
  simp [Complex.equivRealProdCLM_apply]

theorem measurePreserving_cylToComplex :
    MeasurePreserving cylToComplex (volume : Measure (ℝ × ℝ)) (volume : Measure ℂ) := by
  haveI : SigmaFinite (volume : Measure ℝ) := sigmaFinite_volume_real
  have h1 : MeasurePreserving (MeasurableEquiv.prodComm (α := ℝ) (β := ℝ)) volume volume := by
    rw [Measure.volume_eq_prod]
    exact Measure.measurePreserving_swap
  have h2 : MeasurePreserving Complex.equivRealProdCLM.toHomeomorph.symm.toMeasurableEquiv volume volume :=
    MeasurePreserving.symm Complex.equivRealProdCLM.toHomeomorph.toMeasurableEquiv
      volume_preserving_equivRealProdCLM
  exact h2.comp h1

/-- Rewrite `AN.floerEnergy` as `rescaledFloerEnergy` over the horizontal strip `0 ≤ w.im < 2π`. -/
theorem floerEnergy_eq_rescaled (ℓ : ℝ → AN.FloerSimplex n) (u : AN.Cylinder → X)
    (hsm : ContMDiff 𝓘(ℝ, ℂ) 𝓘(ℝ, E) ∞ (fun z : ℂ => u ((z.im : AN.AngleCircle), z.re))) :
    AN.floerEnergy σ ℓ (fun q : ℝ × ℝ => u ((q.1 : AN.AngleCircle), q.2)) =
      rescaledFloerEnergy σ ℓ 0 1 (fun z : ℂ => u ((z.im : AN.AngleCircle), z.re))
        {w : ℂ | w.im ∈ Set.Ico (0 : ℝ) (2 * Real.pi)} := by
  unfold AN.floerEnergy rescaledFloerEnergy
  have hmp := measurePreserving_cylToComplex
  have hset : cylToComplex ⁻¹' {w : ℂ | w.im ∈ Set.Ico (0 : ℝ) (2 * Real.pi)} =
      Set.Ico (0 : ℝ) (2 * Real.pi) ×ˢ (Set.univ : Set ℝ) := by
    ext ⟨t, s⟩
    simp [cylToComplex_apply]
  rw [← hmp.setLIntegral_comp_preimage_emb cylToComplex.measurableEmbedding, hset]
  refine lintegral_congr fun ⟨t, s⟩ => ?_
  have hd := hsm.mdifferentiable (by simp) (cylToComplex (t, s))
  rw [rescaledFloerDensity_eq_floerEnergyDensity ℓ u (cylToComplex (t, s)) hd]
  simp [cylToComplex_apply]

/-- Rewrite `mainPieceFloerEnergyOn` via `rescaledFloerEnergy` with an `s`-shift `s₀`. -/
theorem mainPieceFloerEnergyOn_eq_rescaled {γm : σ.Orbit 0} {γp : σ.Orbit (Fin.last n)}
    {k : ℕ} (a : FloerTrajectory σ γm γp k) (p : Fin k) (s₀ : ℝ) (U : Set a.tree.Preimage) :
    mainPieceFloerEnergyOn σ a.toData p U =
      rescaledFloerEnergy σ (fun s => a.line.line p (s + s₀)) 0 1
        (fun z : ℂ => mainVal a p ((z.im : AN.AngleCircle), z.re + s₀))
        {w : ℂ | w.im ∈ Set.Ico (0 : ℝ) (2 * Real.pi) ∧
          mainQ a.tree p (w.im : AN.AngleCircle) (w.re + s₀) ∈ U} := by
  have hsm0 : ContMDiff 𝓘(ℝ, ℂ) 𝓘(ℝ, E) ∞
      (fun z : ℂ => mainVal a p ((z.im : AN.AngleCircle), z.re)) :=
    contMDiffOn_univ.mp (main_equation a.tree a.line a.building.map a.building.map_smooth a.equation p Set.univ).1
  have hmp_cyl := measurePreserving_cylToComplex
  have hmp_shift : MeasurePreserving (fun w : ℂ => w + (s₀ : ℂ)) volume volume :=
    measurePreserving_add_right volume (s₀ : ℂ)
  unfold mainPieceFloerEnergyOn rescaledFloerEnergy
  let S_ℂ : Set ℂ := {w : ℂ | w.im ∈ Set.Ico (0 : ℝ) (2 * Real.pi) ∧
    mainQ a.tree p (w.im : AN.AngleCircle) w.re ∈ U}
  let S_shift : Set ℂ := {w : ℂ | w.im ∈ Set.Ico (0 : ℝ) (2 * Real.pi) ∧
    mainQ a.tree p (w.im : AN.AngleCircle) (w.re + s₀) ∈ U}
  have hpre_cyl : cylToComplex ⁻¹' S_ℂ =
      {q : ℝ × ℝ | q.1 ∈ Set.Ico (0 : ℝ) (2 * Real.pi) ∧
        (a.tree.main p, ((a.tree.mainEquiv p).symm ((q.1 : AN.AngleCircle), q.2)).1) ∈ U} := by
    ext ⟨t, s⟩
    simp [S_ℂ, cylToComplex_apply, mainQ]
  have hpre_shift : (fun w : ℂ => w + (s₀ : ℂ)) ⁻¹' S_ℂ = S_shift := by
    ext w
    simp [S_ℂ, S_shift]
  have h1 : ∫⁻ q in cylToComplex ⁻¹' S_ℂ,
      ENNReal.ofReal (AN.floerEnergyDensity σ (a.line.line p)
        (fun r : ℝ × ℝ => mainVal a p ((r.1 : AN.AngleCircle), r.2)) q.1 q.2) =
      ∫⁻ w in S_ℂ, ENNReal.ofReal (rescaledFloerDensity σ (a.line.line p) 0 1
        (fun z : ℂ => mainVal a p ((z.im : AN.AngleCircle), z.re)) w) := by
    rw [← hmp_cyl.setLIntegral_comp_preimage_emb cylToComplex.measurableEmbedding]
    refine lintegral_congr fun ⟨t, s⟩ => ?_
    have hd := hsm0.mdifferentiable (by simp) (cylToComplex (t, s))
    rw [rescaledFloerDensity_eq_floerEnergyDensity (a.line.line p) (mainVal a p) (cylToComplex (t, s)) hd]
    simp [cylToComplex_apply]
  have h2 : ∫⁻ w in S_ℂ, ENNReal.ofReal (rescaledFloerDensity σ (a.line.line p) 0 1
        (fun z : ℂ => mainVal a p ((z.im : AN.AngleCircle), z.re)) w) =
      ∫⁻ w in S_shift, ENNReal.ofReal (rescaledFloerDensity σ (fun s => a.line.line p (s + s₀)) 0 1
        (fun z : ℂ => mainVal a p ((z.im : AN.AngleCircle), z.re + s₀)) w) := by
    rw [← hpre_shift, ← hmp_shift.setLIntegral_comp_preimage_emb (MeasurableEquiv.addRight (s₀ : ℂ)).measurableEmbedding]
    refine lintegral_congr fun w => ?_
    have hshift := rescaledFloerDensity_shift (σ := σ) (a.line.line p)
      (fun z : ℂ => mainVal a p ((z.im : AN.AngleCircle), z.re)) s₀ w
    have hfun : (fun z : ℂ => mainVal a p (((z + (s₀ : ℂ)).im : AN.AngleCircle), (z + (s₀ : ℂ)).re)) =
        (fun z : ℂ => mainVal a p ((z.im : AN.AngleCircle), z.re + s₀)) := by
      funext z; simp
    rw [hfun] at hshift
    exact congrArg ENNReal.ofReal hshift.symm
  simp only [FloerTrajectory.toData]
  rw [← hpre_cyl]
  exact h1.trans h2

/-- Helper: shifting a set `V ⊆ {w | w.im ∈ [a₀, a₀ + 2π)}` vertically by multiples of `2πi`
into `[0, 2π)` preserves `rescaledFloerEnergy`. -/
theorem rescaledFloerEnergy_le_mainPiece_of_width {γm : σ.Orbit 0} {γp : σ.Orbit (Fin.last n)}
    {k : ℕ} (a : FloerTrajectory σ γm γp k) (p : Fin k) (s₀ a₀ : ℝ)
    (V : Set ℂ) (hV : V ⊆ {w : ℂ | w.im ∈ Set.Ico a₀ (a₀ + 2 * Real.pi)})
    (U : Set a.tree.Preimage)
    (hU : ∀ w ∈ V, mainQ a.tree p (w.im : AN.AngleCircle) (w.re + s₀) ∈ U) :
    rescaledFloerEnergy σ (fun s => a.line.line p (s + s₀)) 0 1
      (fun z : ℂ => mainVal a p ((z.im : AN.AngleCircle), z.re + s₀)) V ≤
      mainPieceFloerEnergyOn σ a.toData p U := by
  rw [mainPieceFloerEnergyOn_eq_rescaled a p s₀ U]
  unfold rescaledFloerEnergy
  let ℓ := fun s => a.line.line p (s + s₀)
  let u := fun q : AN.Cylinder => mainVal a p (q.1, q.2 + s₀)
  let f : ℂ → ℝ≥0∞ := fun w => ENNReal.ofReal
    (rescaledFloerDensity σ ℓ 0 1 (fun z => u ((z.im : AN.AngleCircle), z.re)) w)
  have hT : (0 : ℝ) < 2 * Real.pi := by positivity
  let m : ℤ := ⌊a₀ / (2 * Real.pi)⌋
  let cut : ℝ := ((m : ℝ) + 1) * (2 * Real.pi)
  let H : Set ℂ := {w : ℂ | w.im < cut}
  have hH : MeasurableSet H := measurableSet_Iio.preimage Complex.continuous_im.measurable
  let c₁ : ℂ := ((m : ℝ) * (2 * Real.pi) : ℂ) * Complex.I
  let c₂ : ℂ := ((((m + 1 : ℤ) : ℝ) * (2 * Real.pi)) : ℂ) * Complex.I
  let S_tgt : Set ℂ := {w : ℂ | w.im ∈ Set.Ico (0 : ℝ) (2 * Real.pi) ∧
    mainQ a.tree p (w.im : AN.AngleCircle) (w.re + s₀) ∈ U}
  let H' : Set ℂ := {w : ℂ | a₀ - (m : ℝ) * (2 * Real.pi) ≤ w.im}
  have hH' : MeasurableSet H' := measurableSet_Ici.preimage Complex.continuous_im.measurable
  have hshift1 : ∫⁻ w in V ∩ H, f w ≤ ∫⁻ w in S_tgt ∩ H', f w := by
    have hmp : MeasurePreserving (fun w : ℂ => w + c₁) volume volume :=
      measurePreserving_add_right volume c₁
    have hpre : (fun w : ℂ => w + c₁) '' (S_tgt ∩ H') ⊇ V ∩ H := by
      intro w ⟨hwV, hwH⟩
      refine ⟨w - c₁, ?_, sub_add_cancel w c₁⟩
      have hwI := hV hwV
      have hre : (w - c₁).re = w.re := by simp [c₁]
      have him : (w - c₁).im = w.im - (m : ℝ) * (2 * Real.pi) := by simp [c₁]
      have hm_le : (m : ℝ) * (2 * Real.pi) ≤ a₀ := (le_div_iff₀ hT).mp (Int.floor_le (a₀ / (2 * Real.pi)))
      have hang : ((w - c₁).im : AN.AngleCircle) = (w.im : AN.AngleCircle) := by
        rw [him, show w.im - (m : ℝ) * (2 * Real.pi) = w.im + ((-m : ℤ) : ℝ) * (2 * Real.pi) by push_cast; ring,
          QuotientAddGroup.mk_add, angleCircle_mk_zsmul (-m), add_zero]
      refine ⟨⟨⟨?_, ?_⟩, ?_⟩, ?_⟩
      · rw [him]; linarith [hwI.1]
      · rw [him]; change w.im < ((m : ℝ) + 1) * (2 * Real.pi) at hwH; linarith
      · rw [hang, hre]; exact hU w hwV
      · change a₀ - (m : ℝ) * (2 * Real.pi) ≤ (w - c₁).im; rw [him]; linarith [hwI.1]
    calc ∫⁻ w in V ∩ H, f w
        ≤ ∫⁻ w in (fun w : ℂ => w + c₁) '' (S_tgt ∩ H'), f w := lintegral_mono_set hpre
      _ = ∫⁻ w in S_tgt ∩ H', f (w + c₁) := by
          rw [← hmp.setLIntegral_comp_preimage_emb (MeasurableEquiv.addRight c₁).measurableEmbedding]
          have hpi : (fun w : ℂ => w + c₁) ⁻¹' ((fun w : ℂ => w + c₁) '' (S_tgt ∩ H')) = S_tgt ∩ H' :=
            Set.preimage_image_eq _ (add_left_injective c₁)
          rw [hpi]
      _ = ∫⁻ w in S_tgt ∩ H', f w := by
          refine lintegral_congr fun w => congrArg ENNReal.ofReal ?_
          exact rescaledFloerDensity_period (σ := σ) ℓ u m w
  have hshift2 : ∫⁻ w in V \ H, f w ≤ ∫⁻ w in S_tgt \ H', f w := by
    have hmp : MeasurePreserving (fun w : ℂ => w + c₂) volume volume :=
      measurePreserving_add_right volume c₂
    have hpre : (fun w : ℂ => w + c₂) '' (S_tgt \ H') ⊇ V \ H := by
      intro w ⟨hwV, hwH⟩
      refine ⟨w - c₂, ?_, sub_add_cancel w c₂⟩
      have hwI := hV hwV
      have hre : (w - c₂).re = w.re := by simp [c₂]
      have him : (w - c₂).im = w.im - ((m + 1 : ℤ) : ℝ) * (2 * Real.pi) := by simp [c₂]
      have hm_lt : a₀ < ((m : ℝ) + 1) * (2 * Real.pi) :=
        (div_lt_iff₀ hT).mp (Int.lt_floor_add_one (a₀ / (2 * Real.pi)))
      have hang : ((w - c₂).im : AN.AngleCircle) = (w.im : AN.AngleCircle) := by
        rw [him, show w.im - ((m + 1 : ℤ) : ℝ) * (2 * Real.pi) =
            w.im + ((-(m + 1) : ℤ) : ℝ) * (2 * Real.pi) by push_cast; ring,
          QuotientAddGroup.mk_add, angleCircle_mk_zsmul (-(m + 1)), add_zero]
      have hwge : ((m : ℝ) + 1) * (2 * Real.pi) ≤ w.im := not_lt.mp hwH
      refine ⟨⟨⟨?_, ?_⟩, ?_⟩, ?_⟩
      · rw [him]; push_cast; linarith
      · rw [him]; push_cast; linarith [hwI.2]
      · rw [hang, hre]; exact hU w hwV
      · change ¬ (a₀ - (m : ℝ) * (2 * Real.pi) ≤ (w - c₂).im); rw [him]; push_cast; linarith [hwI.2]
    calc ∫⁻ w in V \ H, f w
        ≤ ∫⁻ w in (fun w : ℂ => w + c₂) '' (S_tgt \ H'), f w := lintegral_mono_set hpre
      _ = ∫⁻ w in S_tgt \ H', f (w + c₂) := by
          rw [← hmp.setLIntegral_comp_preimage_emb (MeasurableEquiv.addRight c₂).measurableEmbedding]
          have hpi : (fun w : ℂ => w + c₂) ⁻¹' ((fun w : ℂ => w + c₂) '' (S_tgt \ H')) = S_tgt \ H' :=
            Set.preimage_image_eq _ (add_left_injective c₂)
          rw [hpi]
      _ = ∫⁻ w in S_tgt \ H', f w := by
          refine lintegral_congr fun w => congrArg ENNReal.ofReal ?_
          exact rescaledFloerDensity_period (σ := σ) ℓ u (m + 1) w
  have h1 := lintegral_inter_add_diff (μ := volume) f V hH
  have h2 := lintegral_inter_add_diff (μ := volume) f S_tgt hH'
  calc ∫⁻ w in V, f w
      = (∫⁻ w in V ∩ H, f w) + (∫⁻ w in V \ H, f w) := h1.symm
    _ ≤ (∫⁻ w in S_tgt ∩ H', f w) + (∫⁻ w in S_tgt \ H', f w) := add_le_add hshift1 hshift2
    _ = ∫⁻ w in S_tgt, f w := h2

/-- Reverse inequality: if every point of `U` on `main p` is hit by `V ⊆ {w | w.im ∈ [a₀, a₀ + 2π)}`,
then `mainPieceFloerEnergyOn σ a.toData p U ≤ rescaledFloerEnergy ... V`. -/
theorem mainPiece_le_rescaledFloerEnergy_of_width {γm : σ.Orbit 0} {γp : σ.Orbit (Fin.last n)}
    {k : ℕ} (a : FloerTrajectory σ γm γp k) (p : Fin k) (s₀ a₀ : ℝ)
    (V : Set ℂ) (hV : V ⊆ {w : ℂ | w.im ∈ Set.Ico a₀ (a₀ + 2 * Real.pi)})
    (U : Set a.tree.Preimage)
    (hcover : ∀ w : ℂ, w.im ∈ Set.Ico (0 : ℝ) (2 * Real.pi) →
      mainQ a.tree p (w.im : AN.AngleCircle) (w.re + s₀) ∈ U →
      ∃ z ∈ V, (z.im : AN.AngleCircle) = (w.im : AN.AngleCircle) ∧ z.re = w.re) :
    mainPieceFloerEnergyOn σ a.toData p U ≤
      rescaledFloerEnergy σ (fun s => a.line.line p (s + s₀)) 0 1
        (fun z : ℂ => mainVal a p ((z.im : AN.AngleCircle), z.re + s₀)) V := by
  rw [mainPieceFloerEnergyOn_eq_rescaled a p s₀ U]
  unfold rescaledFloerEnergy
  let ℓ := fun s => a.line.line p (s + s₀)
  let u := fun q : AN.Cylinder => mainVal a p (q.1, q.2 + s₀)
  let f : ℂ → ℝ≥0∞ := fun w => ENNReal.ofReal
    (rescaledFloerDensity σ ℓ 0 1 (fun z => u ((z.im : AN.AngleCircle), z.re)) w)
  have hT : (0 : ℝ) < 2 * Real.pi := by positivity
  let m : ℤ := ⌊a₀ / (2 * Real.pi)⌋
  let cut : ℝ := ((m : ℝ) + 1) * (2 * Real.pi)
  let H : Set ℂ := {w : ℂ | w.im < cut}
  have hH : MeasurableSet H := measurableSet_Iio.preimage Complex.continuous_im.measurable
  let c₁ : ℂ := ((m : ℝ) * (2 * Real.pi) : ℂ) * Complex.I
  let c₂ : ℂ := ((((m + 1 : ℤ) : ℝ) * (2 * Real.pi)) : ℂ) * Complex.I
  let S_tgt : Set ℂ := {w : ℂ | w.im ∈ Set.Ico (0 : ℝ) (2 * Real.pi) ∧
    mainQ a.tree p (w.im : AN.AngleCircle) (w.re + s₀) ∈ U}
  let H' : Set ℂ := {w : ℂ | a₀ - (m : ℝ) * (2 * Real.pi) ≤ w.im}
  have hH' : MeasurableSet H' := measurableSet_Ici.preimage Complex.continuous_im.measurable
  have huniq_im : ∀ {x y : ℝ}, (x : AN.AngleCircle) = (y : AN.AngleCircle) →
      |x - y| < 2 * Real.pi → x = y := by
    intro x y hxy hlt
    have hsub : ((x - y : ℝ) : AN.AngleCircle) = 0 := by
      rw [QuotientAddGroup.mk_sub, hxy, sub_self]
    rw [QuotientAddGroup.eq_zero_iff] at hsub
    obtain ⟨k, hk⟩ := hsub
    simp only [zsmul_eq_mul] at hk
    have hk0 : k = 0 := by
      by_contra hne
      have h1 : (1 : ℝ) ≤ |(k : ℝ)| := by exact_mod_cast Int.one_le_abs hne
      have h2 : 2 * Real.pi ≤ |x - y| := by
        rw [← hk, abs_mul, abs_of_pos hT]
        nlinarith
      linarith
    rw [hk0] at hk
    simp at hk
    linarith
  have hshift1 : ∫⁻ w in S_tgt ∩ H', f w ≤ ∫⁻ w in V ∩ H, f w := by
    have hmp : MeasurePreserving (fun w : ℂ => w + c₁) volume volume :=
      measurePreserving_add_right volume c₁
    have hsub : (fun w : ℂ => w + c₁) '' (S_tgt ∩ H') ⊆ V ∩ H := by
      rintro _ ⟨w, ⟨⟨hwI, hwU⟩, hwH'⟩, rfl⟩
      obtain ⟨z, hzV, hzim, hzre⟩ := hcover w hwI hwU
      have hzI := hV hzV
      have hm_le : (m : ℝ) * (2 * Real.pi) ≤ a₀ :=
        (le_div_iff₀ hT).mp (Int.floor_le (a₀ / (2 * Real.pi)))
      have hwc_im : (w + c₁).im = w.im + (m : ℝ) * (2 * Real.pi) := by simp [c₁]
      have hwc_re : (w + c₁).re = w.re := by simp [c₁]
      have hang : ((w + c₁).im : AN.AngleCircle) = (z.im : AN.AngleCircle) := by
        rw [hwc_im, QuotientAddGroup.mk_add, hzim, angleCircle_mk_zsmul m, add_zero]
      have hdiff : |(w + c₁).im - z.im| < 2 * Real.pi := by
        rw [abs_lt, hwc_im]
        change a₀ - (m : ℝ) * (2 * Real.pi) ≤ w.im at hwH'
        constructor <;> linarith [hwI.1, hwI.2, hzI.1, hzI.2]
      have him_eq : (w + c₁).im = z.im := huniq_im hang hdiff
      have hzw : w + c₁ = z := Complex.ext (hwc_re.trans hzre.symm) him_eq
      dsimp only
      rw [hzw]
      refine ⟨hzV, ?_⟩
      change z.im < ((m : ℝ) + 1) * (2 * Real.pi)
      rw [← him_eq, hwc_im]
      linarith [hwI.2]
    calc ∫⁻ w in S_tgt ∩ H', f w
        = ∫⁻ w in S_tgt ∩ H', f (w + c₁) := by
          refine lintegral_congr fun w => congrArg ENNReal.ofReal ?_
          exact (rescaledFloerDensity_period (σ := σ) ℓ u m w).symm
      _ = ∫⁻ w in (fun w : ℂ => w + c₁) '' (S_tgt ∩ H'), f w := by
          symm
          rw [← hmp.setLIntegral_comp_preimage_emb (MeasurableEquiv.addRight c₁).measurableEmbedding]
          have hpi : (fun w : ℂ => w + c₁) ⁻¹' ((fun w : ℂ => w + c₁) '' (S_tgt ∩ H')) = S_tgt ∩ H' :=
            Set.preimage_image_eq _ (add_left_injective c₁)
          rw [hpi]
      _ ≤ ∫⁻ w in V ∩ H, f w := lintegral_mono_set hsub
  have hshift2 : ∫⁻ w in S_tgt \ H', f w ≤ ∫⁻ w in V \ H, f w := by
    have hmp : MeasurePreserving (fun w : ℂ => w + c₂) volume volume :=
      measurePreserving_add_right volume c₂
    have hsub : (fun w : ℂ => w + c₂) '' (S_tgt \ H') ⊆ V \ H := by
      rintro _ ⟨w, ⟨⟨hwI, hwU⟩, hwH'⟩, rfl⟩
      obtain ⟨z, hzV, hzim, hzre⟩ := hcover w hwI hwU
      have hzI := hV hzV
      have hwc_im : (w + c₂).im = w.im + ((m + 1 : ℤ) : ℝ) * (2 * Real.pi) := by simp [c₂]
      have hwc_re : (w + c₂).re = w.re := by simp [c₂]
      have hang : ((w + c₂).im : AN.AngleCircle) = (z.im : AN.AngleCircle) := by
        rw [hwc_im, QuotientAddGroup.mk_add, hzim, angleCircle_mk_zsmul (m + 1), add_zero]
      have hwlt : w.im < a₀ - (m : ℝ) * (2 * Real.pi) := not_le.mp hwH'
      have hm_lt : a₀ < ((m : ℝ) + 1) * (2 * Real.pi) :=
        (div_lt_iff₀ hT).mp (Int.lt_floor_add_one (a₀ / (2 * Real.pi)))
      have hdiff : |(w + c₂).im - z.im| < 2 * Real.pi := by
        rw [abs_lt, hwc_im]
        push_cast
        constructor <;> linarith [hwI.1, hwI.2, hzI.1, hzI.2, hm_lt]
      have him_eq : (w + c₂).im = z.im := huniq_im hang hdiff
      have hzw : w + c₂ = z := Complex.ext (hwc_re.trans hzre.symm) him_eq
      dsimp only
      rw [hzw]
      refine ⟨hzV, ?_⟩
      change ¬ (z.im < ((m : ℝ) + 1) * (2 * Real.pi))
      rw [← him_eq, hwc_im]
      push_cast
      linarith [hwI.1]
    calc ∫⁻ w in S_tgt \ H', f w
        = ∫⁻ w in S_tgt \ H', f (w + c₂) := by
          refine lintegral_congr fun w => congrArg ENNReal.ofReal ?_
          exact (rescaledFloerDensity_period (σ := σ) ℓ u (m + 1) w).symm
      _ = ∫⁻ w in (fun w : ℂ => w + c₂) '' (S_tgt \ H'), f w := by
          symm
          rw [← hmp.setLIntegral_comp_preimage_emb (MeasurableEquiv.addRight c₂).measurableEmbedding]
          have hpi : (fun w : ℂ => w + c₂) ⁻¹' ((fun w : ℂ => w + c₂) '' (S_tgt \ H')) = S_tgt \ H' :=
            Set.preimage_image_eq _ (add_left_injective c₂)
          rw [hpi]
      _ ≤ ∫⁻ w in V \ H, f w := lintegral_mono_set hsub
  have h1 := lintegral_inter_add_diff (μ := volume) f S_tgt hH'
  have h2 := lintegral_inter_add_diff (μ := volume) f V hH
  calc ∫⁻ w in S_tgt, f w
      = (∫⁻ w in S_tgt ∩ H', f w) + (∫⁻ w in S_tgt \ H', f w) := h1.symm
    _ ≤ (∫⁻ w in V ∩ H, f w) + (∫⁻ w in V \ H, f w) := add_le_add hshift1 hshift2
    _ = ∫⁻ w in V, f w := h2

end Helpers

section MainCylinderConvergence

variable {E X : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace X] [ChartedSpace E X] {M : GW.ClosedSymplectic E X} {n : ℕ}
  {σ : AN.FloerHamiltonianSimplex M.symp n}
  {γm : σ.Orbit 0} {γp : σ.Orbit (Fin.last n)}
  {D : GraphMetric (GraphSpace X n)} {x : ℕ → FloerModuli σ γm γp}
  {S : FloerMarkedSeq D x} {Dom : FloerDomainLimit S} {ML : FloerMorseLimit S Dom}
  {C0 : FloerInteriorC0Limit S Dom ML} {A : DM.CurveCharts}

/-- Shifted sequence index for `C0`. -/
def c0Time (C0 : FloerInteriorC0Limit S Dom ML) (m : ℕ) : ℕ := ML.ψ₂ (C0.ψ₃ m)

/-- Full sequence index for `C0`. -/
def c0Seq (C0 : FloerInteriorC0Limit S Dom ML) (m : ℕ) : ℕ := Dom.ψ₁ (c0Time C0 m)

theorem c0Time_strictMono (C0 : FloerInteriorC0Limit S Dom ML) : StrictMono (c0Time C0) :=
  ML.ψ₂_mono.comp C0.ψ₃_mono

theorem c0Seq_strictMono (C0 : FloerInteriorC0Limit S Dom ML) : StrictMono (c0Seq C0) :=
  Dom.ψ₁_mono.comp (c0Time_strictMono C0)

/-- Non-nodal predicate for a complex coordinate `w : ℂ` on the main cylinder of piece `i`. -/
def IsNonNodalMain (Dom : FloerDomainLimit S) (i : Fin Dom.k) (w : ℂ) : Prop :=
  ∀ (nd : Fin Dom.tree.nBubble) (s : Fin 2),
    (Dom.tree.main i, liftC Dom.tree i w) ≠ Dom.tree.bubbleNode nd s

/-- If a bubble branch `c ≠ Dom.tree.main i` of piece `i` has cylinder coordinate `(t, s)`,
then `(Dom.tree.main i, liftC Dom.tree i w)` is a bubble node whenever `((w.im : AngleCircle), w.re) = (t, s)`. -/
theorem exists_bubbleNode_of_bubble_cyl (T : AN.FloerCylinderTree k) (i : Fin k)
    (c : T.Branch) (hc : T.pieceOf c = i) (hne : c ≠ T.main i) :
    ∃ (nd : Fin T.nBubble) (s : Fin 2),
      (T.bubbleNode nd s).1 = T.main i ∧
      T.cylinder i (T.main i) (T.bubbleNode nd s).2 = T.cylinder i c default := by
  let G := (AN.nodeAdjacency T.bubbleNode).induce {b | T.pieceOf b = i}
  obtain ⟨W⟩ := (T.piece_connected i).preconnected ⟨c, hc⟩ ⟨T.main i, T.main_piece i⟩
  have aux : ∀ {u v : {b // T.pieceOf b = i}},
      G.Walk u v → u.1 ≠ T.main i → v.1 = T.main i →
      ∃ (nd : Fin T.nBubble) (s : Fin 2),
        (T.bubbleNode nd s).1 = T.main i ∧
        T.cylinder i (T.main i) (T.bubbleNode nd s).2 = T.cylinder i u.1 default := by
    intro u v W
    induction W with
    | nil => intro hne heq; exact (hne heq).elim
    | @cons u v z huv W' ih =>
      intro hu hz
      by_cases hv : v.1 = T.main i
      · rcases huv.2 with ⟨nd, h0, h1⟩ | ⟨nd, h0, h1⟩
        · change (T.bubbleNode nd 0).1 = u.1 at h0
          change (T.bubbleNode nd 1).1 = v.1 at h1
          refine ⟨nd, 1, by rw [h1, hv], ?_⟩
          have hp0 : T.pieceOf (T.bubbleNode nd 0).1 = i := by rw [h0]; exact u.2
          have hcn := T.cylinder_node nd
          rw [hp0] at hcn
          have hbc := bubble_coord T i u.1 u.2 hu (T.bubbleNode nd 0).2 default
          rw [h0, h1, hv] at hcn
          exact hcn.symm.trans hbc
        · change (T.bubbleNode nd 0).1 = v.1 at h0
          change (T.bubbleNode nd 1).1 = u.1 at h1
          refine ⟨nd, 0, by rw [h0, hv], ?_⟩
          have hp0 : T.pieceOf (T.bubbleNode nd 0).1 = i := by rw [h0]; exact v.2
          have hcn := T.cylinder_node nd
          rw [hp0] at hcn
          have hbc := bubble_coord T i u.1 u.2 hu (T.bubbleNode nd 1).2 default
          rw [h0, h1, hv] at hcn
          exact hcn.trans hbc
      · obtain ⟨nd, s, h1, h2⟩ := ih hv hz
        refine ⟨nd, s, h1, h2.trans ?_⟩
        rcases huv.2 with ⟨nd', h0', h1'⟩ | ⟨nd', h0', h1'⟩
        · change (T.bubbleNode nd' 0).1 = u.1 at h0'
          change (T.bubbleNode nd' 1).1 = v.1 at h1'
          have hp0 : T.pieceOf (T.bubbleNode nd' 0).1 = i := by rw [h0']; exact u.2
          have hcn := T.cylinder_node nd'
          rw [hp0] at hcn
          have hbu := bubble_coord T i u.1 u.2 hu (T.bubbleNode nd' 0).2 default
          have hbv := bubble_coord T i v.1 v.2 hv default (T.bubbleNode nd' 1).2
          rw [h0', h1'] at hcn
          exact hbv.trans (hcn.symm.trans hbu)
        · change (T.bubbleNode nd' 0).1 = v.1 at h0'
          change (T.bubbleNode nd' 1).1 = u.1 at h1'
          have hp0 : T.pieceOf (T.bubbleNode nd' 0).1 = i := by rw [h0']; exact v.2
          have hcn := T.cylinder_node nd'
          rw [hp0] at hcn
          have hbu := bubble_coord T i u.1 u.2 hu (T.bubbleNode nd' 1).2 default
          have hbv := bubble_coord T i v.1 v.2 hv default (T.bubbleNode nd' 0).2
          rw [h0', h1'] at hcn
          exact hbv.trans (hcn.trans hbu)
  exact aux W hne rfl

/-- At a non-nodal coordinate `w₀` on `Dom.tree.main i`, approximating main-cylinder points
converge in the universal curve to `Dom.L_lim.point (Dom.tree.main i, liftC Dom.tree i w₀)`. -/
theorem mainQ_tendsto_of_nonNodal (dm : Genus0DMData D.curves A)
    (C0 : FloerInteriorC0Limit S Dom ML) (i : Fin Dom.k) {w₀ : ℂ}
    (hnn : IsNonNodalMain Dom i w₀)
    {φ : ℕ → ℕ} (hφ : Tendsto φ atTop atTop) {w : ℕ → ℂ} (hw : Tendsto w atTop (𝓝 w₀)) :
    letI := D.curves.points 0 (2 + S.r)
    Tendsto (fun m => (S.L (c0Seq C0 (φ m))).point
      (mainQ (S.rep (c0Seq C0 (φ m))).1.2.tree (Dom.pieceIdx (c0Time C0 (φ m)) i)
        ((w m).im : AN.AngleCircle) ((w m).re + Dom.sShift (c0Time C0 (φ m)) i)))
      atTop (𝓝 (Dom.L_lim.point (Dom.tree.main i, liftC Dom.tree i w₀))) := by
  letI := D.curves.points 0 (2 + S.r)
  refine tendsto_of_subseq_tendsto fun ρ hρ => ?_
  let q := fun m => mainQ (S.rep (c0Seq C0 (φ (ρ m)))).1.2.tree
    (Dom.pieceIdx (c0Time C0 (φ (ρ m))) i)
    ((w (ρ m)).im : AN.AngleCircle) ((w (ρ m)).re + Dom.sShift (c0Time C0 (φ (ρ m))) i)
  have hφρ : Tendsto (fun m => c0Seq C0 (φ (ρ m))) atTop atTop :=
    (c0Seq_strictMono C0).tendsto_atTop.comp (hφ.comp hρ.tendsto_atTop)
  obtain ⟨q₀, ψ, hψ, hz⟩ := point_cluster dm Dom hφρ q
  let idx := fun m => c0Time C0 (φ (ρ (ψ m)))
  have hidx : Tendsto idx atTop atTop :=
    (c0Time_strictMono C0).tendsto_atTop.comp ((hφ.comp hρ.tendsto_atTop).comp hψ.tendsto_atTop)
  have hv : ∀ m, Valid (S.rep (Dom.ψ₁ (idx m))).1.2.tree (q (ψ m)) := fun _ => mainQ_valid _ _ _ _
  have hp : ∀ m, (S.rep (Dom.ψ₁ (idx m))).1.2.tree.pieceOf (q (ψ m)).1 = Dom.pieceIdx (idx m) i :=
    fun m => (S.rep (Dom.ψ₁ (idx m))).1.2.tree.main_piece _
  have hc : ∀ m, coords (S.rep (Dom.ψ₁ (idx m))).1.2.tree (q (ψ m)) =
      (((w (ρ (ψ m))).im : AN.AngleCircle), (w (ρ (ψ m))).re + Dom.sShift (idx m) i) :=
    fun _ => mainQ_coords _ _ _ _
  have hw' : Tendsto (fun m => w (ρ (ψ m))) atTop (𝓝 w₀) :=
    hw.comp (hρ.tendsto_atTop.comp hψ.tendsto_atTop)
  have hwre : Tendsto (fun m => (w (ρ (ψ m))).re) atTop (𝓝 w₀.re) :=
    (Complex.continuous_re.tendsto w₀).comp hw'
  have hwim : Tendsto (fun m => ((w (ρ (ψ m))).im : AN.AngleCircle)) atTop
      (𝓝 (w₀.im : AN.AngleCircle)) :=
    ((QuotientAddGroup.continuous_mk.tendsto w₀.im).comp (Complex.continuous_im.tendsto w₀)).comp hw'
  rcases point_cases Dom q₀ with ⟨i', hi'⟩ | ⟨j, hj⟩
  · obtain ⟨he, ht', hs'⟩ := Dom.punctured_tendsto i' q₀ hi' idx hidx (fun m => q (ψ m)) hv hz
    have hs_diff : Tendsto (fun m => w₀.re + Dom.sShift (idx m) i - Dom.sShift (idx m) i')
        atTop (𝓝 (Dom.tree.cylinder i' q₀.1 q₀.2).2) := by
      have h1 : Tendsto (fun m => (w (ρ (ψ m))).re + Dom.sShift (idx m) i - Dom.sShift (idx m) i')
          atTop (𝓝 (Dom.tree.cylinder i' q₀.1 q₀.2).2) :=
        hs'.congr' (Eventually.of_forall fun m =>
          congrArg (fun z : AN.Cylinder => z.2 - Dom.sShift (idx m) i') (hc m))
      have h2 : Tendsto (fun m => w₀.re - (w (ρ (ψ m))).re) atTop (𝓝 (w₀.re - w₀.re)) :=
        tendsto_const_nhds.sub hwre
      rw [sub_self] at h2
      have h3 : Tendsto (fun m => w₀.re + Dom.sShift (idx m) i - Dom.sShift (idx m) i')
          atTop (𝓝 ((Dom.tree.cylinder i' q₀.1 q₀.2).2 + 0)) :=
        (h1.add h2).congr fun m => by ring
      rwa [add_zero] at h3
    have hieq : i = i' := shifted_unique Dom i i' hidx w₀.re (Dom.tree.cylinder i' q₀.1 q₀.2).2
      (he.mono fun m hm => (hp m).symm.trans hm) hs_diff
    subst i'
    have hec : Dom.tree.cylinder i q₀.1 q₀.2 = ((w₀.im : AN.AngleCircle), w₀.re) := by
      refine Prod.ext ?_ ?_
      · exact unique_metric ht' (hwim.congr' (Eventually.of_forall fun m =>
          (congrArg Prod.fst (hc m)).symm))
      · refine unique_metric hs' (hwre.congr' (Eventually.of_forall fun m => ?_))
        change (w (ρ (ψ m))).re = (coords (S.rep (Dom.ψ₁ (idx m))).1.2.tree (q (ψ m))).2 -
          Dom.sShift (idx m) i
        rw [hc, add_sub_cancel_right]
    have hmain : q₀.1 = Dom.tree.main i := by
      by_contra hne
      obtain ⟨nd, s, h1, h2⟩ := exists_bubbleNode_of_bubble_cyl Dom.tree i q₀.1 hi'.1 hne
      have hcyl_eq : Dom.tree.cylinder i (Dom.tree.main i) (Dom.tree.bubbleNode nd s).2 =
          Dom.tree.cylinder i (Dom.tree.main i) (liftC Dom.tree i w₀) := by
        rw [h2, bubble_coord Dom.tree i q₀.1 hi'.1 hne default q₀.2, hec, liftC_cyl]
      have hmem_nd : (Dom.tree.bubbleNode nd s).2 ∈ mainOpen Dom.tree i := by
        rw [mem_mainOpen]
        have hne_end := Dom.tree.ends_ne_bubbleNode i nd s
        constructor
        · intro h; exact hne_end.1 (Prod.ext h1.symm h.symm)
        · intro h; exact hne_end.2 (Prod.ext h1.symm h.symm)
      have hx_eq : (Dom.tree.bubbleNode nd s).2 = liftC Dom.tree i w₀ := by
        have hbij := (Dom.tree.mainEquiv i).injective
          (a₁ := ⟨(Dom.tree.bubbleNode nd s).2, (mem_mainOpen Dom.tree i _).mp hmem_nd⟩)
          (a₂ := ⟨liftC Dom.tree i w₀, (mem_mainOpen Dom.tree i _).mp (liftC_mem Dom.tree i w₀)⟩)
        exact congrArg Subtype.val (hbij hcyl_eq)
      exact hnn nd s (Prod.ext h1.symm hx_eq.symm)
    have hq0 : q₀ = (Dom.tree.main i, liftC Dom.tree i w₀) := by
      have hx : q₀.2 ∈ mainOpen Dom.tree i := by
        have h0 := (Dom.tree.mem_cylinderDomain_iff i _ hi'.1 _).mpr hi'
        rwa [hmain] at h0
      have hbij := (Dom.tree.mainEquiv i).injective
        (a₁ := ⟨q₀.2, (mem_mainOpen Dom.tree i _).mp hx⟩)
        (a₂ := ⟨liftC Dom.tree i w₀, (mem_mainOpen Dom.tree i _).mp (liftC_mem Dom.tree i w₀)⟩)
      have heq_cyl : Dom.tree.cylinder i (Dom.tree.main i) q₀.2 =
          Dom.tree.cylinder i (Dom.tree.main i) (liftC Dom.tree i w₀) := by
        rw [liftC_cyl, ← hmain]; exact hec
      exact Prod.ext hmain (congrArg Subtype.val (hbij heq_cyl))
    rw [hq0] at hz
    exact ⟨ψ, hψ, hz⟩
  · rw [hj] at hz
    obtain ⟨m, hm, hre_b⟩ := ((deep_at_mark Dom j hidx (fun m => q (ψ m)) hv hz (|w₀.re| + 2)).and
      (hwre.eventually (Ioo_mem_nhds (show w₀.re - 1 < w₀.re by linarith)
        (show w₀.re < w₀.re + 1 by linarith)))).exists
    have hh : Deep (Dom.pieceIdx (idx m)) (Dom.sShift (idx m)) j (|w₀.re| + 2)
        ((S.rep (Dom.ψ₁ (idx m))).1.2.tree.pieceOf (q (ψ m)).1)
        (coords (S.rep (Dom.ψ₁ (idx m))).1.2.tree (q (ψ m))).2 := hm
    rw [hp, hc] at hh
    rcases lt_or_ge i.val j.val with h | h
    · have he := (hh.1 i h).2 rfl
      dsimp only at he
      linarith [le_abs_self w₀.re, hre_b.2]
    · have he := (hh.2 i h).2 rfl
      dsimp only at he
      linarith [neg_le_abs w₀.re, hre_b.1]

/-- Uniform small-ball inclusion around a non-nodal main point. -/
theorem mainQ_ball_eventually (dm : Genus0DMData D.curves A)
    (C0 : FloerInteriorC0Limit S Dom ML) (i : Fin Dom.k) {w₀ : ℂ}
    (hnn : IsNonNodalMain Dom i w₀) {d : ℝ} (hd : 0 < d) :
    letI := D.curves.points 0 (2 + S.r)
    ∃ ρ : ℝ, 0 < ρ ∧ ρ ≤ 1 ∧ 2 * ρ < Real.pi ∧
      ∀ᶠ m in atTop, ∀ w ∈ Metric.ball w₀ (2 * ρ),
        dist ((S.L (c0Seq C0 m)).point
          (mainQ (S.rep (c0Seq C0 m)).1.2.tree (Dom.pieceIdx (c0Time C0 m) i)
            (w.im : AN.AngleCircle) (w.re + Dom.sShift (c0Time C0 m) i)))
          (Dom.L_lim.point (Dom.tree.main i, liftC Dom.tree i w₀)) < d := by
  letI := D.curves.points 0 (2 + S.r)
  by_contra h
  push_neg at h
  have hpi : 0 < Real.pi := Real.pi_pos
  have hchoose := fun k : ℕ =>
    have hρ : 0 < min (1 : ℝ) (Real.pi / 4) / ((k : ℝ) + 1) := by positivity
    have hρ1 : min (1 : ℝ) (Real.pi / 4) / ((k : ℝ) + 1) ≤ 1 := by
      have hle : min (1 : ℝ) (Real.pi / 4) ≤ 1 := min_le_left _ _
      exact (div_le_self (by positivity) (by linarith)).trans hle
    have hρ2 : 2 * (min (1 : ℝ) (Real.pi / 4) / ((k : ℝ) + 1)) < Real.pi := by
      have hle : min (1 : ℝ) (Real.pi / 4) ≤ Real.pi / 4 := min_le_right _ _
      have hdiv : min (1 : ℝ) (Real.pi / 4) / ((k : ℝ) + 1) ≤ Real.pi / 4 :=
        (div_le_self (by positivity) (by linarith)).trans hle
      linarith
    frequently_atTop.mp (not_eventually.mp (h _ hρ hρ1 hρ2)) k
  simp only [not_forall, not_lt] at hchoose
  choose φ hφ w hw hbad using hchoose
  have hφ_top : Tendsto φ atTop atTop := tendsto_atTop_mono hφ tendsto_id
  have hw_lim : Tendsto w atTop (𝓝 w₀) := by
    rw [Metric.tendsto_nhds]
    intro ε hε
    have h0 : Tendsto (fun k : ℕ => 2 * (min (1 : ℝ) (Real.pi / 4) / ((k : ℝ) + 1))) atTop (𝓝 0) := by
      have hden : Tendsto (fun k : ℕ => (k : ℝ) + 1) atTop atTop :=
        tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds
      have h1 : Tendsto (fun k : ℕ => (2 * min (1 : ℝ) (Real.pi / 4)) / ((k : ℝ) + 1)) atTop (𝓝 0) :=
        tendsto_const_nhds.div_atTop hden
      exact h1.congr fun k => mul_div_assoc _ _ _
    filter_upwards [h0.eventually (Iio_mem_nhds hε)] with k hk
    exact (hw k).trans hk
  have htend := mainQ_tendsto_of_nonNodal dm C0 i hnn hφ_top hw_lim
  obtain ⟨k, hk⟩ := (Metric.tendsto_nhds.mp htend d hd).exists
  exact (not_le.mpr hk) (hbad k)

/-- Local uniform energy density bound around any non-nodal main-cylinder point. -/
theorem local_density_bound_of_nonNodal (dm : Genus0DMData D.curves A)
    (hNC : S.NoConcentration) (hLoc : FloerLocalFacts σ)
    (C0 : FloerInteriorC0Limit S Dom ML) (i : Fin Dom.k) {w₀ : ℂ}
    (hnn : IsNonNodalMain Dom i w₀) :
    ∃ (ρ B : ℝ), 0 < ρ ∧ ρ ≤ 1 ∧ ∀ᶠ m in atTop, ∀ z ∈ Metric.ball w₀ ρ,
      rescaledFloerDensity σ
        (fun s => (S.rep (c0Seq C0 m)).1.2.line.line (Dom.pieceIdx (c0Time C0 m) i)
          (s + Dom.sShift (c0Time C0 m) i)) 0 1
        (fun z : ℂ => mainVal (S.rep (c0Seq C0 m)).1.2 (Dom.pieceIdx (c0Time C0 m) i)
          ((z.im : AN.AngleCircle), z.re + Dom.sShift (c0Time C0 m) i)) z ≤ B := by
  letI := D.curves.points 0 (2 + S.r)
  obtain ⟨δ, Cmv, hδ, hCmv, hmv⟩ := hLoc.meanValue
  obtain ⟨d, hd, hnc⟩ := hNC (ENNReal.ofReal δ) (ENNReal.ofReal_pos.mpr hδ)
  obtain ⟨ρ, hρ, hρ1, hρpi, hball⟩ := mainQ_ball_eventually dm C0 i hnn hd
  refine ⟨ρ, Cmv * (δ / ρ ^ 2 + 1 ^ 2), hρ, hρ1, ?_⟩
  filter_upwards [hball, (c0Seq_strictMono C0).tendsto_atTop.eventually hnc] with m hm hnc_m
  intro z hz
  let a := (S.rep (c0Seq C0 m)).1.2
  let p := Dom.pieceIdx (c0Time C0 m) i
  let s₀ := Dom.sShift (c0Time C0 m) i
  let ℓ := fun s => a.line.line p (s + s₀)
  let u : ℂ → X := fun w => mainVal a p ((w.im : AN.AngleCircle), w.re + s₀)
  have hℓ : IsRescaledMorsePath 1 ℓ := isRescaledMorsePath_shift (rescaledPath a.line p) s₀
  have hu : IsRescaledFloerOn σ ℓ 0 1 u (Metric.ball z ρ) := by
    have h0 := isRescaledFloerOn_shift (main_equation a.tree a.line a.building.map
      a.building.map_smooth a.equation p Set.univ) s₀
    change IsRescaledFloerOn σ ℓ 0 1
      (fun w : ℂ => mainVal a p (((w + (s₀ : ℂ)).im : AN.AngleCircle), (w + (s₀ : ℂ)).re)) Set.univ at h0
    have hfu : (fun w : ℂ => mainVal a p (((w + (s₀ : ℂ)).im : AN.AngleCircle), (w + (s₀ : ℂ)).re)) = u := by
      funext w; simp [u]
    rw [hfu] at h0
    exact ⟨h0.1.mono (Set.subset_univ _), fun w _ => h0.2 w (Set.mem_univ _)⟩
  have hsub : Metric.ball z ρ ⊆ Metric.ball w₀ (2 * ρ) := by
    intro w hw
    rw [Metric.mem_ball] at hw hz ⊢
    calc dist w w₀ ≤ dist w z + dist z w₀ := dist_triangle w z w₀
      _ < ρ + ρ := add_lt_add hw hz
      _ = 2 * ρ := by ring
  have hwidth : Metric.ball z ρ ⊆ {w : ℂ | w.im ∈ Set.Ico (w₀.im - Real.pi) ((w₀.im - Real.pi) + 2 * Real.pi)} := by
    intro w hw
    have hw2 := hsub hw
    rw [Metric.mem_ball, Complex.dist_eq] at hw2
    have him : |w.im - w₀.im| < 2 * ρ := (Complex.abs_im_le_abs (w - w₀)).trans_lt hw2
    rw [abs_lt] at him
    exact ⟨by linarith, by linarith⟩
  let q₀ := (Dom.tree.main i, liftC Dom.tree i w₀)
  have hen : rescaledFloerEnergy σ ℓ 0 1 u (Metric.ball z ρ) ≤ ENNReal.ofReal δ := by
    calc rescaledFloerEnergy σ ℓ 0 1 u (Metric.ball z ρ)
        ≤ mainPieceFloerEnergyOn σ a.toData p {q | dist ((S.L (c0Seq C0 m)).point q) (Dom.L_lim.point q₀) < d} :=
          rescaledFloerEnergy_le_mainPiece_of_width a p s₀ (w₀.im - Real.pi) (Metric.ball z ρ) hwidth _
            (fun w hw => hm w (hsub hw))
      _ ≤ floerActivityOn σ a.toData {q | dist ((S.L (c0Seq C0 m)).point q) (Dom.L_lim.point q₀) < d} := by
          refine le_trans ?_ (le_add_right le_rfl)
          refine le_trans ?_ (le_add_right le_rfl)
          exact Finset.single_le_sum (f := fun j => mainPieceFloerEnergyOn σ a.toData j _)
            (fun _ _ => bot_le) (Finset.mem_univ p)
      _ ≤ ENNReal.ofReal δ := hnc_m (Dom.L_lim.point q₀)
  have hmv_z := hmv ℓ 0 1 hℓ u z ρ hρ hρ1 hu hen
  have htoReal : (rescaledFloerEnergy σ ℓ 0 1 u (Metric.ball z ρ)).toReal ≤ δ := by
    have h1 := ENNReal.toReal_mono ENNReal.ofReal_ne_top hen
    rwa [ENNReal.toReal_ofReal hδ.le] at h1
  refine hmv_z.trans ?_
  gcongr

/-- Exact local energy convergence on any compact set `K ⊆ ℂ` of non-nodal main-cylinder coordinates. -/
theorem local_energy_tendsto_of_compact (dm : Genus0DMData D.curves A)
    (hNC : S.NoConcentration) (hLoc : FloerLocalFacts σ)
    (C0 : FloerInteriorC0Limit S Dom ML) (i : Fin Dom.k)
    (K : Set ℂ) (hK : IsCompact K) (hK_nn : ∀ w ∈ K, IsNonNodalMain Dom i w) :
    Tendsto (fun m => rescaledFloerEnergy σ
      (fun s => (S.rep (c0Seq C0 m)).1.2.line.line (Dom.pieceIdx (c0Time C0 m) i)
        (s + Dom.sShift (c0Time C0 m) i)) 0 1
      (fun z : ℂ => mainVal (S.rep (c0Seq C0 m)).1.2 (Dom.pieceIdx (c0Time C0 m) i)
        ((z.im : AN.AngleCircle), z.re + Dom.sShift (c0Time C0 m) i)) K)
      atTop (𝓝 (rescaledFloerEnergy σ (ML.line.line i) 0 1
        (fun z : ℂ => Dom.tree.mainCylinderMap C0.map i ((z.im : AN.AngleCircle), z.re)) K)) := by
  letI := D.curves.points 0 (2 + S.r)
  -- For each w ∈ K, pick a ball with uniform density bound and non-nodal points.
  have hopen_nn : IsOpen {w : ℂ | IsNonNodalMain Dom i w} := by
    have hcont : Continuous (liftC Dom.tree i) :=
      continuous_iff_continuousAt.mpr fun w => (liftC_analytic Dom.tree i w).1
    have hfin : ({p : Dom.tree.Preimage | ∃ nd s, p = Dom.tree.bubbleNode nd s}).Finite := by
      refine Set.Finite.subset (Set.finite_range fun p : Fin Dom.tree.nBubble × Fin 2 =>
        Dom.tree.bubbleNode p.1 p.2) ?_
      rintro p ⟨nd, s, rfl⟩
      exact ⟨(nd, s), rfl⟩
    have hcl : IsClosed {w : ℂ | ∃ nd s, (Dom.tree.main i, liftC Dom.tree i w) = Dom.tree.bubbleNode nd s} :=
      hfin.isClosed.preimage (continuous_const.prod_mk hcont)
    have hcomp_eq : {w : ℂ | IsNonNodalMain Dom i w} =
        {w : ℂ | ∃ nd s, (Dom.tree.main i, liftC Dom.tree i w) = Dom.tree.bubbleNode nd s}ᶜ := by
      ext w; simp [IsNonNodalMain]
    rw [hcomp_eq]
    exact hcl.isOpen_compl
  have hcov : ∀ w ∈ K, ∃ ρ B : ℝ, 0 < ρ ∧ Metric.ball w ρ ⊆ {z | IsNonNodalMain Dom i z} ∧
      ∀ᶠ m in atTop, ∀ z ∈ Metric.ball w ρ,
        rescaledFloerDensity σ
          (fun s => (S.rep (c0Seq C0 m)).1.2.line.line (Dom.pieceIdx (c0Time C0 m) i)
            (s + Dom.sShift (c0Time C0 m) i)) 0 1
          (fun z : ℂ => mainVal (S.rep (c0Seq C0 m)).1.2 (Dom.pieceIdx (c0Time C0 m) i)
            ((z.im : AN.AngleCircle), z.re + Dom.sShift (c0Time C0 m) i)) z ≤ B := by
    intro w hw
    obtain ⟨ρ₁, B, hρ₁, -, hB⟩ := local_density_bound_of_nonNodal dm hNC hLoc C0 i (hK_nn w hw)
    obtain ⟨ρ₂, hρ₂, hsub₂⟩ := Metric.isOpen_iff.mp hopen_nn w (hK_nn w hw)
    refine ⟨min ρ₁ ρ₂, B, lt_min hρ₁ hρ₂,
      (Metric.ball_subset_ball (min_le_right _ _)).trans hsub₂, ?_⟩
    filter_upwards [hB] with m hm z hz
    exact hm z (Metric.ball_subset_ball (min_le_left _ _) hz)
  choose ρ B hρ hnn_ball hB_ev using hcov
  obtain ⟨t, htK⟩ := hK.elim_finite_subcover (fun w : K => Metric.ball w.1 (ρ w.1 w.2))
    (fun w => Metric.isOpen_ball) (fun w hw => Set.mem_iUnion.mpr ⟨⟨w, hw⟩, Metric.mem_ball_self (hρ w hw)⟩)
  let U : Set ℂ := ⋃ w ∈ t, Metric.ball w.1 (ρ w.1 w.2)
  have hU_open : IsOpen U := isOpen_biUnion fun _ _ => Metric.isOpen_ball
  have hKU : K ⊆ U := htK
  have hU_nn : ∀ z ∈ U, IsNonNodalMain Dom i z := by
    intro z hz
    obtain ⟨w, _, hzw⟩ := Set.mem_iUnion₂.mp hz
    exact hnn_ball w.1 w.2 hzw
  let Bmax : ℝ := ∑ w ∈ t, max (B w.1 w.2) 0
  have hB_all : ∀ᶠ m in atTop, ∀ z ∈ U,
      rescaledFloerDensity σ
        (fun s => (S.rep (c0Seq C0 m)).1.2.line.line (Dom.pieceIdx (c0Time C0 m) i)
          (s + Dom.sShift (c0Time C0 m) i)) 0 1
        (fun z : ℂ => mainVal (S.rep (c0Seq C0 m)).1.2 (Dom.pieceIdx (c0Time C0 m) i)
          ((z.im : AN.AngleCircle), z.re + Dom.sShift (c0Time C0 m) i)) z ≤ Bmax := by
    have hall : ∀ᶠ m in atTop, ∀ w ∈ t, ∀ z ∈ Metric.ball w.1 (ρ w.1 w.2),
        rescaledFloerDensity σ
          (fun s => (S.rep (c0Seq C0 m)).1.2.line.line (Dom.pieceIdx (c0Time C0 m) i)
            (s + Dom.sShift (c0Time C0 m) i)) 0 1
          (fun z : ℂ => mainVal (S.rep (c0Seq C0 m)).1.2 (Dom.pieceIdx (c0Time C0 m) i)
            ((z.im : AN.AngleCircle), z.re + Dom.sShift (c0Time C0 m) i)) z ≤ B w.1 w.2 :=
      (Finset.eventually_all t).mpr fun w _ => hB_ev w.1 w.2
    filter_upwards [hall] with m hm z hz
    obtain ⟨w, hwt, hzw⟩ := Set.mem_iUnion₂.mp hz
    refine (hm w hwt z hzw).trans ((le_max_left (B w.1 w.2) 0).trans ?_)
    exact Finset.single_le_sum (fun x _ => le_max_right (B x.1 x.2) 0) hwt
  obtain ⟨M₀, hM₀⟩ := eventually_atTop.mp hB_all
  refine tendsto_of_subseq_tendsto fun φ hφ => ?_
  let φ' : ℕ → ℕ := fun m => φ (m + M₀)
  have hφ'_mono : StrictMono φ' := fun a b hab => hφ (Nat.add_lt_add_right hab M₀)
  have hφ'_ge : ∀ m, M₀ ≤ φ' m := fun m => (Nat.le_add_left M₀ m).trans (hφ.id_le _)
  let ℓ_seq : ℕ → ℝ → AN.FloerSimplex n := fun m s =>
    (S.rep (c0Seq C0 (φ' m))).1.2.line.line (Dom.pieceIdx (c0Time C0 (φ' m)) i)
      (s + Dom.sShift (c0Time C0 (φ' m)) i)
  let u_seq : ℕ → ℂ → X := fun m z =>
    mainVal (S.rep (c0Seq C0 (φ' m))).1.2 (Dom.pieceIdx (c0Time C0 (φ' m)) i)
      ((z.im : AN.AngleCircle), z.re + Dom.sShift (c0Time C0 (φ' m)) i)
  have hℓ_morse : ∀ m, IsRescaledMorsePath 1 (ℓ_seq m) := fun m =>
    isRescaledMorsePath_shift (rescaledPath _ _) _
  have hℓ_lim : ∀ K' : Set ℝ, IsCompact K' → ∀ ε : ℝ, 0 < ε → ∀ᶠ m in atTop,
      ∀ s ∈ K', ∀ j : Fin n, |(ℓ_seq m s).val j - (ML.line.line i s).val j| < ε := by
    intro K' hK' ε hε
    exact ML.line_tendsto_of_subseq (C0.ψ₃_mono.tendsto_atTop.comp hφ'_mono.tendsto_atTop) i K' hK' ε hε
  have hu_eq : ∀ m, IsRescaledFloerOn σ (ℓ_seq m) 0 1 (u_seq m) U := by
    intro m
    let a := (S.rep (c0Seq C0 (φ' m))).1.2
    let p := Dom.pieceIdx (c0Time C0 (φ' m)) i
    let s₀ := Dom.sShift (c0Time C0 (φ' m)) i
    have h0 := isRescaledFloerOn_shift (main_equation a.tree a.line a.building.map
      a.building.map_smooth a.equation p Set.univ) s₀
    change IsRescaledFloerOn σ (ℓ_seq m) 0 1
      (fun w : ℂ => mainVal a p (((w + (s₀ : ℂ)).im : AN.AngleCircle), (w + (s₀ : ℂ)).re)) Set.univ at h0
    have hfu : (fun w : ℂ => mainVal a p (((w + (s₀ : ℂ)).im : AN.AngleCircle), (w + (s₀ : ℂ)).re)) =
        u_seq m := by
      funext w; simp [u_seq, a, p, s₀]
    rw [hfu] at h0
    exact ⟨h0.1.mono (Set.subset_univ _), fun w _ => h0.2 w (Set.mem_univ _)⟩
  have hu_bd : ∀ m, ∀ z ∈ U, rescaledFloerDensity σ (ℓ_seq m) 0 1 (u_seq m) z ≤ Bmax :=
    fun m z hz => hM₀ (φ' m) (hφ'_ge m) z hz
  obtain ⟨ψ, v, hψ_mono, hv_eq, hv_c0, hv_en⟩ := hLoc.compactness U hU_open ℓ_seq (ML.line.line i)
    (fun _ => 0) 0 (fun _ => 1) 1 u_seq Bmax hℓ_morse (rescaledPath ML.line i)
    tendsto_const_nhds tendsto_const_nhds hℓ_lim hu_eq hu_bd
  -- Identify v = u_lim on U using C0.value_tendsto and rho_eq
  let u_lim : ℂ → X := fun z => Dom.tree.mainCylinderMap C0.map i ((z.im : AN.AngleCircle), z.re)
  have hv_eq_ulim : ∀ z ∈ U, v z = u_lim z := by
    intro z hz
    apply rho_eq D
    intro ε hε
    let N : Set (X × X) := {p | rho D p.1 p.2 < ε / 2}
    have hN_open : IsOpen N := isOpen_lt (rho_cont D) continuous_const
    have hN_diag : Set.diagonal X ⊆ N := by
      rintro ⟨a, b⟩ (hab : a = b); subst b
      change rho D a a < ε / 2; rw [rho_self]; exact half_pos hε
    have hc0_z := hv_c0 {z} isCompact_singleton (Set.singleton_subset_iff.mpr hz) N hN_open hN_diag
    let q₀ : Dom.tree.Preimage := (Dom.tree.main i, liftC Dom.tree i z)
    have hq₀_punc : q₀ ∈ Dom.tree.puncturedNorm i :=
      (Dom.tree.mem_cylinderDomain_iff i _ (Dom.tree.main_piece i) _).mp (liftC_mem Dom.tree i z)
    let φ'' : ℕ → ℕ := fun m => φ' (ψ m)
    have hφ'' : Tendsto φ'' atTop atTop := hφ'_mono.tendsto_atTop.comp hψ_mono.tendsto_atTop
    let q_seq := fun m => mainQ (S.rep (c0Seq C0 (φ'' m))).1.2.tree
      (Dom.pieceIdx (c0Time C0 (φ'' m)) i) (z.im : AN.AngleCircle)
      (z.re + Dom.sShift (c0Time C0 (φ'' m)) i)
    have hq_dom : ∀ m, (q_seq m).2 ∈ AN.cylinderDomain
        (S.rep (c0Seq C0 (φ'' m))).1.2.tree.main
        (S.rep (c0Seq C0 (φ'' m))).1.2.tree.negEnd
        (S.rep (c0Seq C0 (φ'' m))).1.2.tree.posEnd
        ((S.rep (c0Seq C0 (φ'' m))).1.2.tree.pieceOf (q_seq m).1) (q_seq m).1 :=
      fun m => mainQ_valid _ _ _ _
    have hq_pt := mainQ_tendsto_of_nonNodal dm C0 i (hU_nn z hz) hφ'' tendsto_const_nhds
    have hval := C0.value_tendsto i q₀ hq₀_punc φ'' hφ'' q_seq hq_dom hq_pt
    have hval_lim : C0.map i q₀.1 q₀.2 = u_lim z := by
      simp only [u_lim, q₀, AN.FloerCylinderTree.mainCylinderMap, liftC]
    change Tendsto (fun m => (S.rep (c0Seq C0 (φ'' m))).1.2.building.value (q_seq m)) atTop
      (𝓝 (C0.map i q₀.1 q₀.2)) at hval
    have hval_eq : (fun m => (S.rep (c0Seq C0 (φ'' m))).1.2.building.value (q_seq m)) =
        (fun m => u_seq (ψ m) z) := by
      funext m
      simp only [u_seq, mainVal, AN.FloerCylinderTree.mainCylinderMap, q_seq, mainQ,
        AN.FloerSmoothBuilding.value, AN.FloerCylinderTree.main_piece, φ'']
    rw [hval_eq, hval_lim] at hval
    have hrho_lim : Tendsto (fun m => rho D (u_seq (ψ m) z) (u_lim z)) atTop (𝓝 (rho D (u_lim z) (u_lim z))) :=
      ((rho_cont D).tendsto (u_lim z, u_lim z)).comp (hval.prod_mk_nhds tendsto_const_nhds)
    rw [rho_self] at hrho_lim
    obtain ⟨m, hm1, hm2⟩ := (hc0_z.and (hrho_lim.eventually (Iio_mem_nhds (half_pos hε)))).exists
    have h1 : rho D (u_seq (ψ m) z) (v z) < ε / 2 := hm1 z rfl
    rw [rho_symm] at h1
    linarith [rho_tri D (v z) (u_seq (ψ m) z) (u_lim z)]
  have hv_en_eq : rescaledFloerEnergy σ (ML.line.line i) 0 1 v K =
      rescaledFloerEnergy σ (ML.line.line i) 0 1 u_lim K := by
    unfold rescaledFloerEnergy
    refine setLIntegral_congr_fun hK.isClosed.measurableSet ?_
    filter_upwards with z hz
    have hzU : z ∈ U := hKU hz
    have hev : v =ᶠ[𝓝 z] u_lim := Filter.eventuallyEq_iff_exists_mem.mpr
      ⟨U, hU_open.mem_nhds hzU, fun w hw => hv_eq_ulim w hw⟩
    have hmf : mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, E) v z = mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, E) u_lim z :=
      hev.mfderiv_eq
    unfold rescaledFloerDensity
    rw [hv_eq_ulim z hzU, hmf]
  refine ⟨fun m => ψ m + M₀, fun a b hab => Nat.add_lt_add_right (hψ_mono hab) M₀, ?_⟩
  rw [← hv_en_eq]
  exact hv_en K hK hKU

/-- Part 1: Finite cylinder Floer energy on every piece `i : Fin Dom.k`. -/
theorem finite_cylinder_energy (dm : Genus0DMData D.curves A)
    (hE : FloerEnergyFacts σ γm γp) (hNC : S.NoConcentration) (hLoc : FloerLocalFacts σ)
    (C0 : FloerInteriorC0Limit S Dom ML)
    (hSmooth : ∀ i c, Dom.tree.pieceOf c = i →
      ContMDiffOn 𝓘(ℝ, ℂ) 𝓘(ℝ, E) ∞ (C0.map i c)
        (AN.cylinderDomain Dom.tree.main Dom.tree.negEnd Dom.tree.posEnd i c))
    (i : Fin Dom.k) :
    AN.floerEnergy σ (ML.line.line i)
      (fun q : ℝ × ℝ => Dom.tree.mainCylinderMap C0.map i ((q.1 : AN.AngleCircle), q.2)) < ⊤ := by
  obtain ⟨Emax, hEmax⟩ := hE.energyBound
  let u_lim : ℂ → X := fun z => Dom.tree.mainCylinderMap C0.map i ((z.im : AN.AngleCircle), z.re)
  have hsm : ContMDiff 𝓘(ℝ, ℂ) 𝓘(ℝ, E) ∞ u_lim := by
    intro w
    have hs := (hSmooth i (Dom.tree.main i) (Dom.tree.main_piece i)).contMDiffAt
      ((isOpen_mainOpen Dom.tree i).mem_nhds (liftC_mem Dom.tree i w))
    exact hs.comp w (liftC_smooth Dom.tree i w)
  rw [floerEnergy_eq_rescaled (ML.line.line i) (Dom.tree.mainCylinderMap C0.map i) hsm]
  let strip : Set ℂ := {w : ℂ | w.im ∈ Set.Ico (0 : ℝ) (2 * Real.pi)}
  let openStrip : Set ℂ := {w : ℂ | 0 < w.im ∧ w.im < 2 * Real.pi ∧ IsNonNodalMain Dom i w}
  -- Show strip \ openStrip has volume 0
  have hnull_zero : volume ({w : ℂ | w.im = 0} : Set ℂ) = 0 := by
    have hpre : cylToComplex ⁻¹' ({w : ℂ | w.im = 0} : Set ℂ) = ({0} : Set ℝ) ×ˢ (Set.univ : Set ℝ) := by
      ext ⟨t, s⟩; simp [cylToComplex_apply, eq_comm]
    have hmeas0 : MeasurableSet ({w : ℂ | w.im = 0} : Set ℂ) :=
      (isClosed_singleton (x := (0 : ℝ))).measurableSet.preimage Complex.continuous_im.measurable
    rw [← measurePreserving_cylToComplex.measure_preimage hmeas0.nullMeasurableSet, hpre]
    haveI : SigmaFinite (volume : Measure ℝ) := sigmaFinite_volume_real
    have hprod : (volume : Measure (ℝ × ℝ)) (({0} : Set ℝ) ×ˢ (Set.univ : Set ℝ)) =
        (volume : Measure ℝ) {0} * (volume : Measure ℝ) Set.univ := by
      rw [Measure.volume_eq_prod, Measure.prod_prod]
    rw [hprod, Real.volume_singleton, zero_mul]
  have hfin_nodes : ({w : ℂ | w.im ∈ Set.Ico (0 : ℝ) (2 * Real.pi) ∧ ¬ IsNonNodalMain Dom i w}).Finite := by
    let F : Fin Dom.tree.nBubble × Fin 2 → Set ℂ := fun p =>
      {w : ℂ | w.im ∈ Set.Ico (0 : ℝ) (2 * Real.pi) ∧ (Dom.tree.main i, liftC Dom.tree i w) = Dom.tree.bubbleNode p.1 p.2}
    have hsub : {w : ℂ | w.im ∈ Set.Ico (0 : ℝ) (2 * Real.pi) ∧ ¬ IsNonNodalMain Dom i w} ⊆
        ⋃ p : Fin Dom.tree.nBubble × Fin 2, F p := by
      rintro w ⟨hwI, hnot⟩
      unfold IsNonNodalMain at hnot
      push_neg at hnot
      obtain ⟨nd, s, heq⟩ := hnot
      exact Set.mem_iUnion.mpr ⟨(nd, s), hwI, heq⟩
    refine Set.Finite.subset (Set.finite_iUnion fun p => ?_) hsub
    refine Set.Subsingleton.finite fun w₁ hw₁ w₂ hw₂ => ?_
    have hlift : liftC Dom.tree i w₁ = liftC Dom.tree i w₂ :=
      congrArg Prod.snd (hw₁.2.trans hw₂.2.symm)
    have hcyl : ((w₁.im : AN.AngleCircle), w₁.re) = ((w₂.im : AN.AngleCircle), w₂.re) := by
      rw [← liftC_cyl Dom.tree i w₁, ← liftC_cyl Dom.tree i w₂, hlift]
    have hre : w₁.re = w₂.re := congrArg Prod.snd hcyl
    have hang : (w₁.im : AN.AngleCircle) = (w₂.im : AN.AngleCircle) := congrArg Prod.fst hcyl
    have hT : 0 < 2 * Real.pi := by positivity
    have hsub_ang : ((w₁.im - w₂.im : ℝ) : AN.AngleCircle) = 0 := by
      rw [QuotientAddGroup.mk_sub, hang, sub_self]
    rw [QuotientAddGroup.eq_zero_iff] at hsub_ang
    obtain ⟨k, hk⟩ := hsub_ang
    simp only [zsmul_eq_mul] at hk
    have hdiff : |w₁.im - w₂.im| < 2 * Real.pi := by
      rw [abs_lt]
      constructor <;> linarith [hw₁.1.1, hw₁.1.2, hw₂.1.1, hw₂.1.2]
    have hk0 : k = 0 := by
      by_contra hne
      have h1 : (1 : ℝ) ≤ |(k : ℝ)| := by exact_mod_cast Int.one_le_abs hne
      have h2 : 2 * Real.pi ≤ |w₁.im - w₂.im| := by
        rw [← hk, abs_mul, abs_of_pos hT]; nlinarith
      linarith
    rw [hk0] at hk; simp at hk
    exact Complex.ext hre (by linarith)
  have hdiff_null : volume (strip \ openStrip) = 0 := by
    have hsub : strip \ openStrip ⊆ {w : ℂ | w.im = 0} ∪
        {w : ℂ | w.im ∈ Set.Ico (0 : ℝ) (2 * Real.pi) ∧ ¬ IsNonNodalMain Dom i w} := by
      intro w ⟨hwS, hwO⟩
      by_cases h0 : w.im = 0
      · exact Or.inl h0
      · right
        refine ⟨hwS, fun hnn => hwO ⟨lt_of_le_of_ne hwS.1 (Ne.symm h0), hwS.2, hnn⟩⟩
    exact measure_mono_null hsub (measure_union_null hnull_zero (complex_finite_measure_zero hfin_nodes))
  have hae_eq : (openStrip : Set ℂ) =ᵐ[volume] strip := by
    rw [Filter.EventuallyEq, ae_iff]
    have hsub : {w : ℂ | ¬ (openStrip w = strip w)} ⊆ strip \ openStrip := by
      intro w hw
      by_contra hnot
      apply hw
      exact propext ⟨fun h => ⟨h.1.le, h.2.1⟩, fun h => by
        by_contra hno
        exact hnot ⟨h, hno⟩⟩
    exact measure_mono_null hsub hdiff_null
  have hen_eq : rescaledFloerEnergy σ (ML.line.line i) 0 1 u_lim strip =
      rescaledFloerEnergy σ (ML.line.line i) 0 1 u_lim openStrip := by
    unfold rescaledFloerEnergy
    rw [Measure.restrict_congr_set hae_eq]
  rw [hen_eq]
  -- Exhaust openStrip by an increasing sequence of compact sets K_r
  let badFin : Finset ℂ := hfin_nodes.toFinset
  let K : ℕ → Set ℂ := fun r =>
    {w : ℂ | 1 / ((r : ℝ) + 1) ≤ w.im ∧ w.im ≤ 2 * Real.pi - 1 / ((r : ℝ) + 1) ∧
      |w.re| ≤ (r : ℝ) ∧ ∀ p ∈ badFin, 1 / ((r : ℝ) + 1) ≤ dist w p}
  have hK_compact : ∀ r, IsCompact (K r) := by
    intro r
    have hcl : IsClosed (K r) := by
      have h1 : IsClosed {w : ℂ | 1 / ((r : ℝ) + 1) ≤ w.im} :=
        isClosed_le continuous_const Complex.continuous_im
      have h2 : IsClosed {w : ℂ | w.im ≤ 2 * Real.pi - 1 / ((r : ℝ) + 1)} :=
        isClosed_le Complex.continuous_im continuous_const
      have h3 : IsClosed {w : ℂ | |w.re| ≤ (r : ℝ)} :=
        isClosed_le (continuous_abs.comp Complex.continuous_re) continuous_const
      have h4 : IsClosed {w : ℂ | ∀ p ∈ badFin, 1 / ((r : ℝ) + 1) ≤ dist w p} := by
        have heq : {w : ℂ | ∀ p ∈ badFin, 1 / ((r : ℝ) + 1) ≤ dist w p} =
            ⋂ p ∈ (badFin : Set ℂ), {w : ℂ | 1 / ((r : ℝ) + 1) ≤ dist w p} := by
          ext w; simp
        rw [heq]
        exact isClosed_biInter fun p _ =>
          isClosed_le continuous_const (continuous_id.dist continuous_const)
      exact h1.inter (h2.inter (h3.inter h4))
    have hsub_ball : K r ⊆ Metric.closedBall (0 : ℂ) ((r : ℝ) + 2 * Real.pi) := by
      intro w hw
      rw [Metric.mem_closedBall, dist_zero_right]
      have hre : |w.re| ≤ (r : ℝ) := hw.2.2.1
      have him : |w.im| ≤ 2 * Real.pi := by
        rw [abs_le]
        have hpos : (0 : ℝ) < 1 / ((r : ℝ) + 1) := by positivity
        constructor <;> linarith [hw.1, hw.2.1]
      calc ‖w‖ ≤ |w.re| + |w.im| := by simpa [Complex.norm_eq_abs] using Complex.abs_le_abs_re_add_abs_im w
        _ ≤ (r : ℝ) + 2 * Real.pi := add_le_add hre him
    exact (complex_isCompact_closedBall 0 ((r : ℝ) + 2 * Real.pi)).of_isClosed_subset hcl hsub_ball
  have hK_sub : ∀ r, K r ⊆ openStrip := by
    intro r w hw
    have hpos : (0 : ℝ) < 1 / ((r : ℝ) + 1) := by positivity
    have h0 : 0 < w.im := lt_of_lt_of_le hpos hw.1
    have h2pi : w.im < 2 * Real.pi := by linarith [hw.2.1]
    refine ⟨h0, h2pi, ?_⟩
    by_contra hnot
    have hmem : w ∈ badFin := hfin_nodes.mem_toFinset.mpr ⟨⟨h0.le, h2pi⟩, hnot⟩
    have hdist := hw.2.2.2 w hmem
    rw [dist_self] at hdist
    linarith
  have hK_mono : Monotone K := by
    intro a b hab w hw
    have hdiv : 1 / ((b : ℝ) + 1) ≤ 1 / ((a : ℝ) + 1) := by
      gcongr
    exact ⟨hdiv.trans hw.1, hw.2.1.trans (by linarith),
      hw.2.2.1.trans (by exact_mod_cast hab), fun p hp => hdiv.trans (hw.2.2.2 p hp)⟩
  have hK_union : (⋃ r : ℕ, K r) = openStrip := by
    ext w
    constructor
    · rintro ⟨_, ⟨r, rfl⟩, hw⟩; exact hK_sub r hw
    · intro hw
      have h1 : 0 < w.im := hw.1
      have h2 : 0 < 2 * Real.pi - w.im := sub_pos.mpr hw.2.1
      have h3 : ∀ p ∈ badFin, 0 < dist w p := by
        intro p hp
        refine dist_pos.mpr fun heq => ?_
        subst heq
        exact (hfin_nodes.mem_toFinset.mp hp).2 hw.2.2
      obtain ⟨r₁, hr₁⟩ := exists_nat_one_div_lt h1
      obtain ⟨r₂, hr₂⟩ := exists_nat_one_div_lt h2
      obtain ⟨r₃, hr₃⟩ := exists_nat_ge |w.re|
      have hfin_r : ∃ r₄ : ℕ, ∀ p ∈ badFin, 1 / ((r₄ : ℝ) + 1) ≤ dist w p := by
        choose f hf using fun p (hp : p ∈ badFin) => exists_nat_one_div_lt (h3 p hp)
        let r₄ : ℕ := badFin.attach.sup fun p => f p.1 p.2
        refine ⟨r₄, fun p hp => ?_⟩
        have hle : f p hp ≤ r₄ := Finset.le_sup (f := fun q : {x // x ∈ badFin} => f q.1 q.2)
          (Finset.mem_attach badFin ⟨p, hp⟩)
        have hdiv : 1 / ((r₄ : ℝ) + 1) ≤ 1 / ((f p hp : ℝ) + 1) := by gcongr
        exact hdiv.trans (hf p hp).le
      obtain ⟨r₄, hr₄⟩ := hfin_r
      let r : ℕ := max (max r₁ r₂) (max r₃ r₄)
      refine Set.mem_iUnion.mpr ⟨r, ?_, ?_, ?_, ?_⟩
      · have hle : r₁ ≤ r := (le_max_left _ _).trans (le_max_left _ _)
        exact (show 1 / ((r : ℝ) + 1) ≤ 1 / ((r₁ : ℝ) + 1) by gcongr).trans hr₁.le
      · have hle : r₂ ≤ r := (le_max_right _ _).trans (le_max_left _ _)
        have hd : 1 / ((r : ℝ) + 1) ≤ 1 / ((r₂ : ℝ) + 1) := by gcongr
        linarith [hr₂]
      · have hle : r₃ ≤ r := (le_max_left _ _).trans (le_max_right _ _)
        exact hr₃.trans (by exact_mod_cast hle)
      · intro p hp
        have hle : r₄ ≤ r := (le_max_right _ _).trans (le_max_right _ _)
        exact (show 1 / ((r : ℝ) + 1) ≤ 1 / ((r₄ : ℝ) + 1) by gcongr).trans (hr₄ p hp)
  have hK_bound : ∀ r, rescaledFloerEnergy σ (ML.line.line i) 0 1 u_lim (K r) ≤ Emax := by
    intro r
    have htend := local_energy_tendsto_of_compact dm hNC hLoc C0 i (K r) (hK_compact r)
      (fun w hw => (hK_sub r hw).2.2)
    refine le_of_tendsto htend (Eventually.of_forall fun m => ?_)
    let a := (S.rep (c0Seq C0 m)).1.2
    let p := Dom.pieceIdx (c0Time C0 m) i
    let s₀ := Dom.sShift (c0Time C0 m) i
    have hwidth : K r ⊆ {w : ℂ | w.im ∈ Set.Ico (0 : ℝ) (0 + 2 * Real.pi)} := by
      intro w hw
      have hsub := hK_sub r hw
      exact ⟨hsub.1.le, by simpa using hsub.2.1⟩
    calc rescaledFloerEnergy σ (fun s => a.line.line p (s + s₀)) 0 1
          (fun z => mainVal a p ((z.im : AN.AngleCircle), z.re + s₀)) (K r)
        ≤ mainPieceFloerEnergyOn σ a.toData p Set.univ :=
          rescaledFloerEnergy_le_mainPiece_of_width a p s₀ 0 (K r) hwidth Set.univ (fun _ _ => trivial)
      _ ≤ floerTotalEnergy σ a.toData := by
          unfold floerTotalEnergy floerEnergyOn
          refine le_trans ?_ (le_add_right le_rfl)
          exact Finset.single_le_sum (f := fun j => mainPieceFloerEnergyOn σ a.toData j Set.univ)
            (fun _ _ => bot_le) (Finset.mem_univ p)
      _ ≤ Emax := hEmax _ a
  have htotal : rescaledFloerEnergy σ (ML.line.line i) 0 1 u_lim openStrip ≤ Emax := by
    unfold rescaledFloerEnergy
    let f : ℂ → ℝ≥0∞ := fun w => ENNReal.ofReal
      (rescaledFloerDensity σ (ML.line.line i) 0 1 u_lim w)
    let D : ℕ → Set ℂ := fun r => Nat.casesOn r (K 0) (fun r' => K (r' + 1) \ K r')
    have hD_meas : ∀ r, MeasurableSet (D r) := by
      intro r
      cases r with
      | zero => exact (hK_compact 0).isClosed.measurableSet
      | succ r =>
        exact (hK_compact (r + 1)).isClosed.measurableSet.diff (hK_compact r).isClosed.measurableSet
    have hD_disj : Pairwise fun a b => Disjoint (D a) (D b) := by
      intro a b hab
      wlog hlt : a < b generalizing a b
      · exact (this hab.symm (lt_of_le_of_ne (not_lt.mp hlt) hab.symm)).symm
      rw [Set.disjoint_left]
      intro w hwa hwb
      obtain ⟨b', rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : b ≠ 0)
      have hwa' : w ∈ K a := by
        cases a with
        | zero => exact hwa
        | succ a' => exact hwa.1
      have hle : a ≤ b' := by omega
      exact hwb.2 (hK_mono hle hwa')
    have hD_union_fin : ∀ N : ℕ, (⋃ r ∈ Finset.range (N + 1), D r) ⊆ K N := by
      intro N w hw
      simp only [Set.mem_iUnion, Finset.mem_range] at hw
      obtain ⟨r, hr, hwr⟩ := hw
      have hwr' : w ∈ K r := by
        cases r with
        | zero => exact hwr
        | succ r' => exact hwr.1
      exact hK_mono (by omega) hwr'
    have hD_union : (⋃ r, D r) = openStrip := by
      rw [← hK_union]
      ext w
      constructor
      · intro hw
        obtain ⟨r, hwr⟩ := Set.mem_iUnion.mp hw
        refine Set.mem_iUnion.mpr ⟨r, ?_⟩
        cases r with
        | zero => exact hwr
        | succ r' => exact hwr.1
      · intro hw
        obtain ⟨r, hwr⟩ := Set.mem_iUnion.mp hw
        induction r using Nat.strong_induction_on with
        | h r ih =>
          cases r with
          | zero => exact Set.mem_iUnion.mpr ⟨0, hwr⟩
          | succ r' =>
            rcases Classical.em (w ∈ K r') with hprev | hprev
            · exact ih r' (Nat.lt_succ_self r') hprev
            · exact Set.mem_iUnion.mpr ⟨r' + 1, hwr, hprev⟩
    rw [← hD_union, lintegral_iUnion hD_meas hD_disj, ENNReal.tsum_eq_iSup_nat]
    refine iSup_le fun N => ?_
    cases N with
    | zero => simp
    | succ N' =>
      rw [← lintegral_biUnion_finset (fun r _ s _ hrs => hD_disj hrs) (fun r _ => hD_meas r)]
      exact (lintegral_mono_set (hD_union_fin N')).trans (hK_bound N')
  exact lt_of_le_of_lt htotal ENNReal.coe_lt_top

/-- If a solved main cylinder `u` is `s`-independent, its `rescaledFloerDensity` vanishes identically. -/
theorem rescaledFloerDensity_zero_of_s_indep (ℓ : ℝ → AN.FloerSimplex n)
    (u : AN.Cylinder → X)
    (heq : IsRescaledFloerOn σ ℓ 0 1 (fun z : ℂ => u ((z.im : AN.AngleCircle), z.re)) Set.univ)
    (hs : ∀ (t : AN.AngleCircle) (s₁ s₂ : ℝ), u (t, s₁) = u (t, s₂))
    (w : ℂ) :
    rescaledFloerDensity σ ℓ 0 1 (fun z : ℂ => u ((z.im : AN.AngleCircle), z.re)) w = 0 := by
  let f : ℂ → X := fun z => u ((z.im : AN.AngleCircle), z.re)
  have hhd := (contMDiffOn_univ.mp heq.1).mdifferentiable (by simp) w
  have hvs : mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, E) f w (1 : ℂ) = 0 := by
    let gs : ℝ → ℂ := fun s' => (s' : ℂ) + (w.im : ℂ) * Complex.I
    have hgs_eq : gs w.re = w := Complex.re_add_im w
    have hgs_d : HasDerivAt gs (1 : ℂ) w.re := by
      simpa using (Complex.ofRealCLM.hasDerivAt (x := w.re)).add_const ((w.im : ℂ) * Complex.I)
    have hconst : f ∘ gs = fun _ : ℝ => u ((w.im : AN.AngleCircle), w.re) := by
      funext s'
      simp only [Function.comp, f, gs, Complex.add_im, Complex.ofReal_im, Complex.mul_im,
        Complex.I_re, Complex.I_im, mul_one, mul_zero, add_zero, zero_add, Complex.add_re,
        Complex.ofReal_re, Complex.mul_re, sub_zero]
      exact hs (w.im : AN.AngleCircle) s' w.re
    have hcomp := mfderiv_comp w.re (by rwa [hgs_eq] : MDifferentiableAt 𝓘(ℝ, ℂ) 𝓘(ℝ, E) f (gs w.re))
      hgs_d.differentiableAt.mdifferentiableAt
    rw [hconst, mfderiv_const] at hcomp
    have h1 := congrArg (fun L => L (1 : ℝ)) hcomp
    change (0 : TangentSpace 𝓘(ℝ, E) (f w)) =
      mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, E) f (gs w.re) (mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, ℂ) gs w.re (1 : ℝ)) at h1
    rw [mfderiv_eq_fderiv, hgs_d.hasFDerivAt.fderiv, hgs_eq] at h1
    change (0 : TangentSpace 𝓘(ℝ, E) (f w)) =
      mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, E) f w ((ContinuousLinearMap.smulRight (1 : ℝ →L[ℝ] ℝ) (1 : ℂ)) (1 : ℝ)) at h1
    rw [ContinuousLinearMap.smulRight_apply, ContinuousLinearMap.one_apply, one_smul] at h1
    exact h1.symm
  have hvt : mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, E) f w Complex.I -
      (1 / (2 * Real.pi)) • AN.hamiltonianField M.symp
        (fun y => σ.hamiltonian (ℓ w.re) y (((0 + 1 * w.im) / (2 * Real.pi) : ℝ) : AN.FloerTime))
        (f w) = 0 := by
    have h2 := heq.2 w (Set.mem_univ w)
    rw [hvs, map_zero, zero_add] at h2
    rw [← h2, sub_self]
  unfold rescaledFloerDensity
  change (M.symp.omega (f w) (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, E) f w (1 : ℂ)) _ +
    M.symp.omega (f w) (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, E) f w Complex.I - _) _) / 2 = 0
  rw [hvs, hvt]
  simp

/-- Case A for Part 2: if `C0`'s main cylinder `i` is `s`-independent, then every non-nodal
punctured point `q₀ = (Dom.tree.main i, x₀)` has an open ball in `PointedClasses 0 (2 + S.r)`
whose `floerEnergyOn` converges to `0`. -/
theorem main_ball_energy_tendsto_zero (dm : Genus0DMData D.curves A)
    (hNC : S.NoConcentration) (hLoc : FloerLocalFacts σ)
    (C0 : FloerInteriorC0Limit S Dom ML)
    (hSmooth : ∀ i c, Dom.tree.pieceOf c = i →
      ContMDiffOn 𝓘(ℝ, ℂ) 𝓘(ℝ, E) ∞ (C0.map i c)
        (AN.cylinderDomain Dom.tree.main Dom.tree.negEnd Dom.tree.posEnd i c))
    (hEq : UncappedFloerEquation σ Dom.tree ML.line C0.map)
    (i : Fin Dom.k)
    (hs_indep : ∀ (t : AN.AngleCircle) (s₁ s₂ : ℝ),
      Dom.tree.mainCylinderMap C0.map i (t, s₁) = Dom.tree.mainCylinderMap C0.map i (t, s₂))
    {x₀ : AN.RiemannSphere} (hx_neg : x₀ ≠ Dom.tree.negEnd i) (hx_pos : x₀ ≠ Dom.tree.posEnd i)
    (hx_nn : ∀ (nd : Fin Dom.tree.nBubble) (s : Fin 2), (Dom.tree.main i, x₀) ≠ Dom.tree.bubbleNode nd s) :
    letI := D.curves.points 0 (2 + S.r)
    ∃ r₀ : ℝ, 0 < r₀ ∧
      Tendsto (fun m => floerEnergyOn σ (S.rep (c0Seq C0 m)).1.2.toData
        {q | dist ((S.L (c0Seq C0 m)).point q) (Dom.L_lim.point (Dom.tree.main i, x₀)) < r₀})
        atTop (𝓝 0) := by
  letI := D.curves.points 0 (2 + S.r)
  -- Pick w₀ : ℂ with liftC Dom.tree i w₀ = x₀
  let cyl₀ := Dom.tree.cylinder i (Dom.tree.main i) x₀
  obtain ⟨t₀, ht₀⟩ := QuotientAddGroup.mk_surjective cyl₀.1
  let w₀ : ℂ := (cyl₀.2 : ℂ) + (t₀ : ℂ) * Complex.I
  have hlift_w₀ : liftC Dom.tree i w₀ = x₀ := by
    have h1 : Dom.tree.cylinder i (Dom.tree.main i) (liftC Dom.tree i w₀) = cyl₀ := by
      rw [liftC_cyl]
      simp [w₀, ht₀]
    have hbij := (Dom.tree.mainEquiv i).injective
      (a₁ := ⟨liftC Dom.tree i w₀, (mem_mainOpen Dom.tree i _).mp (liftC_mem Dom.tree i w₀)⟩)
      (a₂ := ⟨x₀, hx_neg, hx_pos⟩)
    exact congrArg Subtype.val (hbij h1)
  have hnn_w₀ : IsNonNodalMain Dom i w₀ := by
    intro nd s
    rw [hlift_w₀]
    exact hx_nn nd s
  have hopen_nn : IsOpen {w : ℂ | IsNonNodalMain Dom i w} := by
    have hcont : Continuous (liftC Dom.tree i) :=
      continuous_iff_continuousAt.mpr fun w => (liftC_analytic Dom.tree i w).1
    have hfin : ({p : Dom.tree.Preimage | ∃ nd s, p = Dom.tree.bubbleNode nd s}).Finite := by
      refine Set.Finite.subset (Set.finite_range fun p : Fin Dom.tree.nBubble × Fin 2 =>
        Dom.tree.bubbleNode p.1 p.2) ?_
      rintro p ⟨nd, s, rfl⟩; exact ⟨(nd, s), rfl⟩
    have hcl : IsClosed {w : ℂ | ∃ nd s, (Dom.tree.main i, liftC Dom.tree i w) = Dom.tree.bubbleNode nd s} :=
      hfin.isClosed.preimage (continuous_const.prod_mk hcont)
    have hcomp_eq : {w : ℂ | IsNonNodalMain Dom i w} =
        {w : ℂ | ∃ nd s, (Dom.tree.main i, liftC Dom.tree i w) = Dom.tree.bubbleNode nd s}ᶜ := by
      ext w; simp [IsNonNodalMain]
    rw [hcomp_eq]
    exact hcl.isOpen_compl
  obtain ⟨ρ₀, hρ₀, hsub_nn⟩ := Metric.isOpen_iff.mp hopen_nn w₀ hnn_w₀
  let ρ : ℝ := min (ρ₀ / 2) (Real.pi / 4)
  have hρ_pos : 0 < ρ := lt_min (half_pos hρ₀) (by positivity)
  have hK_sub_nn : ∀ w ∈ Metric.closedBall w₀ ρ, IsNonNodalMain Dom i w := by
    intro w hw
    apply hsub_nn
    rw [Metric.mem_ball]
    exact (Metric.mem_closedBall.mp hw).trans_lt ((min_le_left _ _).trans_lt (half_lt_self hρ₀))
  -- Show there exists r₀ > 0 such that eventually every q in the r₀-ball lies on main (pieceIdx i)
  -- and has shifted coordinates in Metric.closedBall w₀ ρ.
  have hball_capture : ∃ r₀ : ℝ, 0 < r₀ ∧ ∀ᶠ m in atTop,
      let a := (S.rep (c0Seq C0 m)).1.2
      let p := Dom.pieceIdx (c0Time C0 m) i
      let s₀ := Dom.sShift (c0Time C0 m) i
      ∀ q : a.tree.Preimage,
        dist ((S.L (c0Seq C0 m)).point q) (Dom.L_lim.point (Dom.tree.main i, x₀)) < r₀ →
        q.1 = a.tree.main p ∧
        (Valid a.tree q →
          ∃ z ∈ Metric.closedBall w₀ ρ,
            (z.im : AN.AngleCircle) = (coords a.tree q).1 ∧
            z.re = (coords a.tree q).2 - s₀) := by
    by_contra h
    push_neg at h
    have hchoose := fun k : ℕ =>
      frequently_atTop.mp (not_eventually.mp (h (1 / ((k : ℝ) + 1)) (by positivity))) k
    simp only [not_forall, not_and] at hchoose
    choose φ hφ q hq_dist hbad using hchoose
    have hφ_top : Tendsto φ atTop atTop := tendsto_atTop_mono hφ tendsto_id
    have hpt_tend : Tendsto (fun k => (S.L (c0Seq C0 (φ k))).point (q k)) atTop
        (𝓝 (Dom.L_lim.point (Dom.tree.main i, x₀))) := by
      rw [Metric.tendsto_nhds]
      intro ε hε
      obtain ⟨N, hN⟩ := exists_nat_one_div_lt hε
      filter_upwards [eventually_ge_atTop N] with k hk
      exact (hq_dist k).trans ((show 1 / ((k : ℝ) + 1) ≤ 1 / ((N : ℝ) + 1) by gcongr).trans_lt hN)
    have hidx : Tendsto (fun k => c0Time C0 (φ k)) atTop atTop :=
      (c0Time_strictMono C0).tendsto_atTop.comp hφ_top
    have hmain_ev := Dom.main_branch_eventually i x₀ hx_neg hx_pos hx_nn
      (fun k => c0Time C0 (φ k)) hidx q hpt_tend
    obtain ⟨N₀, hN₀⟩ := eventually_atTop.mp hmain_ev
    let φ' : ℕ → ℕ := fun k => φ (k + N₀)
    let q' : ∀ k : ℕ, (S.rep (c0Seq C0 (φ' k))).1.2.tree.Preimage := fun k => q (k + N₀)
    have hvalid' : ∀ k, Valid (S.rep (c0Seq C0 (φ' k))).1.2.tree (q' k) := by
      intro k
      have hm := hN₀ (k + N₀) (Nat.le_add_left N₀ k)
      have hb := hbad (k + N₀) hm
      push_neg at hb
      exact hb.1
    have hnoball' : ∀ k, ¬ ∃ z ∈ Metric.closedBall w₀ ρ,
        (z.im : AN.AngleCircle) = (coords (S.rep (c0Seq C0 (φ' k))).1.2.tree (q' k)).1 ∧
        z.re = (coords (S.rep (c0Seq C0 (φ' k))).1.2.tree (q' k)).2 -
          Dom.sShift (c0Time C0 (φ' k)) i := by
      intro k
      have hm := hN₀ (k + N₀) (Nat.le_add_left N₀ k)
      have hb := hbad (k + N₀) hm
      push_neg at hb
      exact fun ⟨z, hz, ht, hs⟩ => hb.2 z hz ht hs
    have hidx' : Tendsto (fun k => c0Time C0 (φ' k)) atTop atTop :=
      hidx.comp (tendsto_add_atTop_nat N₀)
    have hpt_tend' : Tendsto (fun k => (S.L (c0Seq C0 (φ' k))).point (q' k)) atTop
        (𝓝 (Dom.L_lim.point (Dom.tree.main i, x₀))) :=
      hpt_tend.comp (tendsto_add_atTop_nat N₀)
    have hq₀_punc : (Dom.tree.main i, x₀) ∈ Dom.tree.puncturedNorm i := by
      refine ⟨Dom.tree.main_piece i, ?_⟩
      rintro (h | h)
      · exact hx_neg (congrArg Prod.snd h)
      · exact hx_pos (congrArg Prod.snd h)
    have hpunc := Dom.punctured_tendsto i (Dom.tree.main i, x₀) hq₀_punc
      (fun k => c0Time C0 (φ' k)) hidx' q' hvalid' hpt_tend'
    have hangle_tend : Tendsto (fun k => (coords (S.rep (c0Seq C0 (φ' k))).1.2.tree (q' k)).1)
        atTop (𝓝 (t₀ : AN.AngleCircle)) := by
      have h1 := hpunc.2.1
      rw [ht₀]
      exact h1
    have hs_tend : Tendsto (fun k => (coords (S.rep (c0Seq C0 (φ' k))).1.2.tree (q' k)).2 -
        Dom.sShift (c0Time C0 (φ' k)) i) atTop (𝓝 w₀.re) := by
      have h1 := hpunc.2.2
      have hre0 : w₀.re = cyl₀.2 := by simp [w₀]
      rw [hre0]
      exact h1
    have hopen_img : IsOpen (((↑) : ℝ → AN.AngleCircle) '' Set.Ioo (t₀ - ρ / 2) (t₀ + ρ / 2)) :=
      QuotientAddGroup.isOpenMap_coe _ isOpen_Ioo
    have hmem_img : (t₀ : AN.AngleCircle) ∈
        ((↑) : ℝ → AN.AngleCircle) '' Set.Ioo (t₀ - ρ / 2) (t₀ + ρ / 2) :=
      ⟨t₀, ⟨by linarith, by linarith⟩, rfl⟩
    have ht_ev := hangle_tend.eventually (hopen_img.mem_nhds hmem_img)
    have hs_ev := Metric.tendsto_nhds.mp hs_tend (ρ / 2) (half_pos hρ_pos)
    obtain ⟨k, ⟨t', ht', ht'_eq⟩, hsk⟩ := (ht_ev.and hs_ev).exists
    let s' : ℝ := (coords (S.rep (c0Seq C0 (φ' k))).1.2.tree (q' k)).2 -
      Dom.sShift (c0Time C0 (φ' k)) i
    let z : ℂ := (s' : ℂ) + (t' : ℂ) * Complex.I
    have hz_mem : z ∈ Metric.closedBall w₀ ρ := by
      rw [Metric.mem_closedBall, Complex.dist_eq]
      have hre : |(z - w₀).re| < ρ / 2 := by
        rw [show (z - w₀).re = s' - w₀.re by simp [z, w₀]]
        rwa [Real.dist_eq] at hsk
      have him : |(z - w₀).im| < ρ / 2 := by
        have : (z - w₀).im = t' - t₀ := by simp [z, w₀]
        rw [this, abs_lt]
        exact ⟨by linarith [ht'.1], by linarith [ht'.2]⟩
      have hnorm : Complex.abs (z - w₀) ≤ |(z - w₀).re| + |(z - w₀).im| :=
        Complex.abs_le_abs_re_add_abs_im (z - w₀)
      linarith
    exact hnoball' k ⟨z, hz_mem, by simpa [z] using ht'_eq, by simp [z, s']⟩
  obtain ⟨r₀, hr₀_pos, hcap⟩ := hball_capture
  refine ⟨r₀, hr₀_pos, ?_⟩
  let u_lim : ℂ → X := fun z =>
    Dom.tree.mainCylinderMap C0.map i ((z.im : AN.AngleCircle), z.re)
  have hlim_zero : rescaledFloerEnergy σ (ML.line.line i) 0 1 u_lim (Metric.closedBall w₀ ρ) = 0 := by
    have hres_eq : IsRescaledFloerOn σ (ML.line.line i) 0 1 u_lim Set.univ :=
      main_equation Dom.tree ML.line C0.map hSmooth hEq i Set.univ
    unfold rescaledFloerEnergy
    have hzero : ∀ w, ENNReal.ofReal (rescaledFloerDensity σ (ML.line.line i) 0 1 u_lim w) = 0 := by
      intro w
      rw [rescaledFloerDensity_zero_of_s_indep (ML.line.line i)
        (Dom.tree.mainCylinderMap C0.map i) hres_eq hs_indep w, ENNReal.ofReal_zero]
    exact (lintegral_congr hzero).trans lintegral_zero
  have hrhs_tend : Tendsto (fun m =>
      let a := (S.rep (c0Seq C0 m)).1.2
      let p := Dom.pieceIdx (c0Time C0 m) i
      let s₀ := Dom.sShift (c0Time C0 m) i
      rescaledFloerEnergy σ (fun s => a.line.line p (s + s₀)) 0 1
        (fun z => mainVal a p ((z.im : AN.AngleCircle), z.re + s₀)) (Metric.closedBall w₀ ρ))
      atTop (𝓝 0) := by
    rw [← hlim_zero]
    exact local_energy_tendsto_of_compact dm hNC hLoc C0 i (Metric.closedBall w₀ ρ)
      (complex_isCompact_closedBall w₀ ρ) hK_sub_nn
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hrhs_tend
    (Eventually.of_forall fun _ => zero_le _) ?_
  filter_upwards [hcap] with m hm
  let a := (S.rep (c0Seq C0 m)).1.2
  let p := Dom.pieceIdx (c0Time C0 m) i
  let s₀ := Dom.sShift (c0Time C0 m) i
  let B : Set a.tree.Preimage :=
    {q | dist ((S.L (c0Seq C0 m)).point q) (Dom.L_lim.point (Dom.tree.main i, x₀)) < r₀}
  have hbub_zero : ∀ c : a.tree.Branch, c ≠ a.tree.main (a.tree.pieceOf c) →
      bubbleBranchEnergyOn σ a.toData c B = 0 := by
    intro c hcb
    unfold bubbleBranchEnergyOn
    have hempty : {x : AN.RiemannSphere | (c, x) ∈ B} = ∅ := by
      ext x
      simp only [Set.mem_setOf_eq, Set.mem_empty_iff_false, iff_false]
      intro hmem
      have h1 : c = a.tree.main p := (hm (c, x) hmem).1
      have hp_eq : a.tree.pieceOf c = p := by rw [h1, a.tree.main_piece]
      exact hcb (by rw [hp_eq]; exact h1)
    rw [hempty]
    refine le_antisymm ?_ (zero_le _)
    unfold GW.surfaceEnergy
    refine iSup_le fun T => iSup_le fun V => iSup_le fun h1 => iSup_le fun _ => ?_
    refine le_of_eq (Finset.sum_eq_zero fun z hz => ?_)
    have hVz : V z = ∅ := Set.eq_empty_of_forall_not_mem fun w hw =>
      Set.not_mem_empty _ ((h1 z hz).2.2 ⟨w, hw, rfl⟩)
    rw [hVz]
    simp [GW.localEnergy]
  have hmain_other : ∀ j : Fin (S.rep (c0Seq C0 m)).1.1, j ≠ p →
      mainPieceFloerEnergyOn σ a.toData j B = 0 := by
    intro j hj
    unfold mainPieceFloerEnergyOn
    have hempty : {q : ℝ × ℝ | q.1 ∈ Set.Ico (0 : ℝ) (2 * Real.pi) ∧
        (a.tree.main j, ((a.tree.mainEquiv j).symm ((q.1 : AN.AngleCircle), q.2)).1) ∈ B} = ∅ := by
      ext q
      simp only [Set.mem_setOf_eq, Set.mem_empty_iff_false, iff_false]
      rintro ⟨_, hmem⟩
      have h1 : a.tree.main j = a.tree.main p := (hm _ hmem).1
      exact hj (a.tree.main_injective h1)
    dsimp only
    change ∫⁻ q in {q : ℝ × ℝ | q.1 ∈ Set.Ico (0 : ℝ) (2 * Real.pi) ∧
        (a.tree.main j, ((a.tree.mainEquiv j).symm ((q.1 : AN.AngleCircle), q.2)).1) ∈ B}, _ = 0
    rw [hempty]
    simp
  have hE_eq : floerEnergyOn σ a.toData B = mainPieceFloerEnergyOn σ a.toData p B := by
    unfold floerEnergyOn
    have hmain_sum : (∑ j : Fin (S.rep (c0Seq C0 m)).1.1, mainPieceFloerEnergyOn σ a.toData j B) =
        mainPieceFloerEnergyOn σ a.toData p B :=
      Finset.sum_eq_single p (fun j _ hj => hmain_other j hj) (fun hp => (hp (Finset.mem_univ p)).elim)
    have hsum0 : (∑ c ∈ Finset.univ.filter (fun c : a.tree.Branch => c ≠ a.tree.main (a.tree.pieceOf c)),
        bubbleBranchEnergyOn σ a.toData c B) = 0 :=
      Finset.sum_eq_zero fun c hc => hbub_zero c (Finset.mem_filter.mp hc).2
    change (∑ j : Fin (S.rep (c0Seq C0 m)).1.1, mainPieceFloerEnergyOn σ a.toData j B) +
      (∑ c ∈ Finset.univ.filter (fun c : a.tree.Branch => c ≠ a.tree.main (a.tree.pieceOf c)),
        bubbleBranchEnergyOn σ a.toData c B) = mainPieceFloerEnergyOn σ a.toData p B
    rw [hmain_sum, hsum0, add_zero]
  change floerEnergyOn σ a.toData B ≤
    rescaledFloerEnergy σ (fun s => a.line.line p (s + s₀)) 0 1
      (fun z => mainVal a p ((z.im : AN.AngleCircle), z.re + s₀)) (Metric.closedBall w₀ ρ)
  rw [hE_eq]
  have hwidth : Metric.closedBall w₀ ρ ⊆
      {w : ℂ | w.im ∈ Set.Ico (t₀ - Real.pi) (t₀ - Real.pi + 2 * Real.pi)} := by
    intro w hw
    rw [Metric.mem_closedBall, Complex.dist_eq] at hw
    have him : |w.im - t₀| ≤ ρ := by
      have : w.im - t₀ = (w - w₀).im := by simp [w₀]
      rw [this]
      exact (Complex.abs_im_le_abs (w - w₀)).trans hw
    have hρ_le : ρ ≤ Real.pi / 4 := min_le_right _ _
    have hpi : 0 < Real.pi := Real.pi_pos
    exact ⟨by linarith [(abs_le.mp him).1], by linarith [(abs_le.mp him).2]⟩
  refine mainPiece_le_rescaledFloerEnergy_of_width a p s₀ (t₀ - Real.pi)
    (Metric.closedBall w₀ ρ) hwidth B ?_
  intro w _ hmem
  let x := (a.tree.mainEquiv p).symm ((w.im : AN.AngleCircle), w.re + s₀)
  have hval : Valid a.tree (a.tree.main p, x.val) := by
    unfold Valid
    rw [a.tree.main_piece p, AN.cylinderDomain]
    simp only [↓reduceIte, Set.mem_compl_iff, Set.mem_insert_iff, Set.mem_singleton_iff, not_or]
    exact x.property
  obtain ⟨z, hz, hzt, hzs⟩ := (hm (a.tree.main p, x.val) hmem).2 hval
  have hcoords : coords a.tree (a.tree.main p, x.val) = ((w.im : AN.AngleCircle), w.re + s₀) := by
    unfold coords
    rw [a.tree.main_piece p]
    change a.tree.mainEquiv p x = ((w.im : AN.AngleCircle), w.re + s₀)
    exact (a.tree.mainEquiv p).apply_symm_apply _
  rw [hcoords] at hzt hzs
  dsimp only at hzt hzs
  exact ⟨z, hz, hzt, by change z.re = w.re + s₀ - s₀ at hzs; linarith⟩

end MainCylinderConvergence

end ImplicitAtlas.Impl.Full.XP.Completion.HamiltonianFloer.TrajCompactLimitInteriorEnergy
end

