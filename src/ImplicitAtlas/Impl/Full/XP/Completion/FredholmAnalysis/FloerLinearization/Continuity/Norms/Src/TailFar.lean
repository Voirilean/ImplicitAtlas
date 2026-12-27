import ImplicitAtlas.Impl.Full.XP.Completion.FredholmAnalysis.FloerLinearization.Continuity.Norms.Src.Setup
import ImplicitAtlas.Impl.Full.XP.Completion.FredholmAnalysis.FloerOperatorFredholm.Approximation.Perturbation.Compact.Setup
import ImplicitAtlas.Impl.Full.XP.Completion.FredholmAnalysis.FloerOperatorFredholm.Approximation.Perturbation.Compact.Bounds
import ImplicitAtlas.Impl.Full.XP.Completion.FredholmAnalysis.FloerModels.Complete

/-!
# Far-tail continuity estimate for `FloerGeometricSrcNormsContinuous`

Constructs the smooth tube-coordinate transport multiplier `tailPhi`, establishes the uniform
`C^0` bound on `endStrip (N₀ + 2)` from `FloerTailBound`, and applies
`FloerTailMultiplierContinuity` to control the far-tail norm on `endPeriod (R_far + 1)`.
-/

noncomputable section

set_option maxHeartbeats 200000

namespace ImplicitAtlas.Impl.Full.XP.Completion.FredholmAnalysis.FloerLinearization.Continuity.Norms.Src

open MeasureTheory Set Filter Metric ImplicitAtlas.Full.EL ImplicitAtlas.Full.AN
open ImplicitAtlas.Impl.Full.XP.TerminalAnalysis.RecoveredFredholm
open ImplicitAtlas.Impl.Full.XP.TerminalAnalysis.RecoveredFredholm.FloerConnectionSection.Model.Seminorm
open ImplicitAtlas.Impl.Full.XP.Completion.FredholmAnalysis.FloerModels
open ImplicitAtlas.Impl.Full.XP.Completion.FredholmAnalysis.FloerThickening.Bridge
open ImplicitAtlas.Impl.Full.XP.Completion.FredholmAnalysis.FloerOperatorFredholm.Approximation.Perturbation.Compact
open scoped Manifold ContDiff Topology ENNReal BigOperators

/-! ### Smoothness of tube differentials in local charts -/
theorem contDiffAt_toCoords_comp_exp {T : FloerTarget} {orb : FloerEnd T}
    (A : FloerTube orb) (p₁ : T.M)
    {z₀ : ℝ × (Fin A.n → ℝ)} (hz₀ : z₀.2 ∈ A.dom (z₀.1 : FloerTime))
    (hp₁ : A.exp (z₀.1 : FloerTime) z₀.2 ∈ (extChartAt T.I p₁).source) :
    ContDiffAt ℝ ∞
      (fun z : ℝ × (Fin A.n → ℝ) =>
        ((T.toCoords p₁ (A.exp (z.1 : FloerTime) z.2)).comp
          (mfderiv 𝓘(ℝ, Fin A.n → ℝ) T.I (A.exp (z.1 : FloerTime)) z.2) :
          (Fin A.n → ℝ) →L[ℝ] T.E))
      z₀ := by
  letI := T.σ.manifold
  haveI := T.σ.finite
  haveI : T.I.Boundaryless := ⟨T.boundaryless⟩
  let D : Set (ℝ × (Fin A.n → ℝ)) :=
    {z | z.2 ∈ A.dom (z.1 : FloerTime)} ∩
      (fun z : ℝ × (Fin A.n → ℝ) => A.exp (z.1 : FloerTime) z.2) ⁻¹' (extChartAt T.I p₁).source
  have hDo : IsOpen D :=
    A.smoothExp.continuousOn.isOpen_inter_preimage A.openDom (isOpen_extChartAt_source p₁)
  have hzD : z₀ ∈ D := ⟨hz₀, hp₁⟩
  let ψ : ℝ × (Fin A.n → ℝ) → T.E :=
    fun z => extChartAt T.I p₁ (A.exp (z.1 : FloerTime) z.2)
  have hψ : ContDiffOn ℝ ∞ ψ D := by
    have h1 : ContMDiffOn (𝓘(ℝ, ℝ).prod 𝓘(ℝ, Fin A.n → ℝ)) T.I ∞
        (fun z : ℝ × (Fin A.n → ℝ) => A.exp (z.1 : FloerTime) z.2) D :=
      A.smoothExp.mono inter_subset_left
    have h2 : ContMDiffOn (𝓘(ℝ, ℝ).prod 𝓘(ℝ, Fin A.n → ℝ)) 𝓘(ℝ, T.E) ∞ ψ D :=
      (contMDiffOn_extChartAt (I := T.I) (x := p₁) (n := ∞)).comp h1 fun _ h => by
        simpa [extChartAt_source] using h.2
    rw [← modelWithCornersSelf_prod, chartedSpaceSelf_prod] at h2
    exact h2.contDiffOn
  have hDFon : ContDiffOn ℝ ∞
      (fun z : ℝ × (Fin A.n → ℝ) =>
        (fderiv ℝ ψ z).comp (ContinuousLinearMap.inr ℝ ℝ (Fin A.n → ℝ))) D :=
    (hψ.fderiv_of_isOpen hDo (le_of_eq rfl)).clm_comp
      (contDiffOn_const (c := ContinuousLinearMap.inr ℝ ℝ (Fin A.n → ℝ)))
  have hDF : ContDiffAt ℝ ∞
      (fun z : ℝ × (Fin A.n → ℝ) =>
        (fderiv ℝ ψ z).comp (ContinuousLinearMap.inr ℝ ℝ (Fin A.n → ℝ))) z₀ :=
    hDFon.contDiffAt (hDo.mem_nhds hzD)
  refine hDF.congr_of_eventuallyEq ?_
  filter_upwards [hDo.mem_nhds hzD] with z hz
  have hone : (1 : WithTop ℕ∞) ≤ ((⊤ : ℕ∞) : WithTop ℕ∞) := WithTop.coe_le_coe.2 le_top
  have hψd : HasFDerivAt ψ (fderiv ℝ ψ z) (z.1, z.2) :=
    ((hψ.contDiffAt (hDo.mem_nhds hz)).differentiableAt hone).hasFDerivAt
  have h1 : HasFDerivAt (fun v => ψ (z.1, v))
      ((fderiv ℝ ψ z).comp (ContinuousLinearMap.inr ℝ ℝ (Fin A.n → ℝ))) z.2 :=
    hψd.comp z.2 (hasFDerivAt_prod_mk_right (𝕜 := ℝ) z.1 z.2)
  have hexp0 : ContMDiffAt (𝓘(ℝ, ℝ).prod 𝓘(ℝ, Fin A.n → ℝ)) T.I ∞
      (fun w : ℝ × (Fin A.n → ℝ) => A.exp (w.1 : FloerTime) w.2) (z.1, z.2) :=
    A.smoothExp.contMDiffAt (A.openDom.mem_nhds hz.1)
  have hexp : ContMDiffAt 𝓘(ℝ, Fin A.n → ℝ) T.I ∞ (A.exp (z.1 : FloerTime)) z.2 :=
    hexp0.comp z.2 (contMDiffAt_const.prod_mk contMDiffAt_id)
  have hch : MDifferentiableAt T.I 𝓘(ℝ, T.E) (extChartAt T.I p₁)
      (A.exp (z.1 : FloerTime) z.2) :=
    mdifferentiableAt_extChartAt (by simpa [extChartAt_source] using hz.2)
  have h2 : HasMFDerivAt 𝓘(ℝ, Fin A.n → ℝ) 𝓘(ℝ, T.E)
      (fun v => ψ (z.1, v)) z.2
      ((T.toCoords p₁ (A.exp (z.1 : FloerTime) z.2)).comp
        (mfderiv 𝓘(ℝ, Fin A.n → ℝ) T.I (A.exp (z.1 : FloerTime)) z.2)) :=
    hch.hasMFDerivAt.comp z.2 (hexp.mdifferentiableAt hone).hasMFDerivAt
  rw [hasMFDerivAt_iff_hasFDerivAt] at h2
  exact h2.unique h1

theorem contDiffAt_log_comp_fromCoords {T : FloerTarget} {orb : FloerEnd T}
    (B : FloerTube orb) (p₂ : T.M)
    {z₀ : ℝ × T.E} (hz₀ : z₀.2 ∈ (extChartAt T.I p₂).target)
    (hB₀ : (extChartAt T.I p₂).symm z₀.2 ∈ B.image (z₀.1 : FloerTime)) :
    ContDiffAt (F := T.E →L[ℝ] (Fin B.n → ℝ)) ℝ ∞
      (fun z : ℝ × T.E =>
        ((mfderiv T.I 𝓘(ℝ, Fin B.n → ℝ) (B.log (z.1 : FloerTime))
          ((extChartAt T.I p₂).symm z.2)).comp
          (mfderiv 𝓘(ℝ, T.E) T.I (extChartAt T.I p₂).symm z.2) :
          T.E →L[ℝ] (Fin B.n → ℝ)))
      z₀ := by
  letI := T.σ.manifold
  haveI := T.σ.finite
  haveI : T.I.Boundaryless := ⟨T.boundaryless⟩
  let D : Set (ℝ × T.E) :=
    {z | z.2 ∈ (extChartAt T.I p₂).target} ∩
      (fun z : ℝ × T.E => (z.1, (extChartAt T.I p₂).symm z.2)) ⁻¹'
        {w | w.2 ∈ B.image (w.1 : FloerTime)}
  have hDo : IsOpen D :=
    (continuous_fst.continuousOn.prod
      ((continuousOn_extChartAt_symm p₂).comp continuous_snd.continuousOn fun _ h => h)).isOpen_inter_preimage
      ((isOpen_extChartAt_target p₂).preimage continuous_snd) B.openImage
  have hzD : z₀ ∈ D := ⟨hz₀, hB₀⟩
  let ψ : ℝ × T.E → Fin B.n → ℝ :=
    fun z => B.log (z.1 : FloerTime) ((extChartAt T.I p₂).symm z.2)
  have hψ : ContDiffOn ℝ ∞ ψ D := by
    have h1 : ContMDiffOn (𝓘(ℝ, ℝ).prod 𝓘(ℝ, T.E)) (𝓘(ℝ, ℝ).prod T.I) ∞
        (fun z : ℝ × T.E => (z.1, (extChartAt T.I p₂).symm z.2)) D :=
      contMDiffOn_fst.prod_mk
        ((contMDiffOn_extChartAt_symm p₂).comp contMDiffOn_snd fun _ h => h.1)
    have h2 : ContMDiffOn (𝓘(ℝ, ℝ).prod 𝓘(ℝ, T.E)) 𝓘(ℝ, Fin B.n → ℝ) ∞ ψ D :=
      B.smoothLog.comp h1 fun _ h => h.2
    rw [← modelWithCornersSelf_prod, chartedSpaceSelf_prod] at h2
    exact h2.contDiffOn
  have hDFon : ContDiffOn ℝ ∞
      (fun z : ℝ × T.E =>
        (fderiv ℝ ψ z).comp (ContinuousLinearMap.inr ℝ ℝ T.E)) D :=
    (hψ.fderiv_of_isOpen hDo (le_of_eq rfl)).clm_comp
      (contDiffOn_const (c := ContinuousLinearMap.inr ℝ ℝ T.E))
  have hDF : ContDiffAt ℝ ∞
      (fun z : ℝ × T.E =>
        (fderiv ℝ ψ z).comp (ContinuousLinearMap.inr ℝ ℝ T.E)) z₀ :=
    hDFon.contDiffAt (hDo.mem_nhds hzD)
  refine hDF.congr_of_eventuallyEq ?_
  filter_upwards [hDo.mem_nhds hzD] with z hz
  have hone : (1 : WithTop ℕ∞) ≤ ((⊤ : ℕ∞) : WithTop ℕ∞) := WithTop.coe_le_coe.2 le_top
  have hψd : HasFDerivAt ψ (fderiv ℝ ψ z) (z.1, z.2) :=
    ((hψ.contDiffAt (hDo.mem_nhds hz)).differentiableAt hone).hasFDerivAt
  have h1 : HasFDerivAt (fun v => ψ (z.1, v))
      ((fderiv ℝ ψ z).comp (ContinuousLinearMap.inr ℝ ℝ T.E)) z.2 :=
    hψd.comp z.2 (hasFDerivAt_prod_mk_right (𝕜 := ℝ) z.1 z.2)
  have hsymm : MDifferentiableAt 𝓘(ℝ, T.E) T.I (extChartAt T.I p₂).symm z.2 :=
    ((contMDiffOn_extChartAt_symm (I := T.I) (n := ∞) p₂).contMDiffAt
      ((isOpen_extChartAt_target p₂).mem_nhds hz.1)).mdifferentiableAt hone
  have hlog0 : ContMDiffAt (𝓘(ℝ, ℝ).prod T.I) 𝓘(ℝ, Fin B.n → ℝ) ∞
      (fun w : ℝ × T.M => B.log (w.1 : FloerTime) w.2) (z.1, (extChartAt T.I p₂).symm z.2) :=
    B.smoothLog.contMDiffAt (B.openImage.mem_nhds hz.2)
  have hlog : ContMDiffAt T.I 𝓘(ℝ, Fin B.n → ℝ) ∞ (B.log (z.1 : FloerTime))
      ((extChartAt T.I p₂).symm z.2) :=
    hlog0.comp ((extChartAt T.I p₂).symm z.2) (contMDiffAt_const.prod_mk contMDiffAt_id)
  have h2 : HasMFDerivAt 𝓘(ℝ, T.E) 𝓘(ℝ, Fin B.n → ℝ)
      (fun v => ψ (z.1, v)) z.2
      ((mfderiv T.I 𝓘(ℝ, Fin B.n → ℝ) (B.log (z.1 : FloerTime))
        ((extChartAt T.I p₂).symm z.2)).comp
        (mfderiv 𝓘(ℝ, T.E) T.I (extChartAt T.I p₂).symm z.2)) :=
    (hlog.mdifferentiableAt hone).hasMFDerivAt.comp z.2 hsymm.hasMFDerivAt
  rw [hasMFDerivAt_iff_hasFDerivAt] at h2
  exact h2.unique h1

/-! ### Tube transport multiplier `tailPhi` -/

def tailToV₁ (n : ℕ) (v : Fin (n + n) → ℝ) : Fin n → ℝ := ((pairEquiv n).symm v).1

def tailToV₂ (n : ℕ) (v : Fin (n + n) → ℝ) : Fin n → ℝ := ((pairEquiv n).symm v).2

def tailDom {T : FloerTarget} {orb : FloerEnd T} (tr : FloerRealTransport T) (A : FloerTube orb) :
    Set (ℝ × (Fin (A.n + A.n) → ℝ)) :=
  {z | tailToV₁ A.n z.2 ∈ A.dom (z.1 : FloerTime) ∧
    tailToV₂ A.n z.2 ∈ A.dom (z.1 : FloerTime) ∧
    (A.exp (z.1 : FloerTime) (tailToV₁ A.n z.2),
      A.exp (z.1 : FloerTime) (tailToV₂ A.n z.2)) ∈ tr.diagNbhd}

def tailPhi {T : FloerTarget} {orb : FloerEnd T} (tr : FloerRealTransport T) (A : FloerTube orb) :
    ℝ × (Fin (A.n + A.n) → ℝ) → (Fin A.n → ℝ) →L[ℝ] (Fin A.n → ℝ) := fun z =>
  let t : FloerTime := (z.1 : FloerTime)
  let v₁ := tailToV₁ A.n z.2
  let v₂ := tailToV₂ A.n z.2
  (mfderiv T.I 𝓘(ℝ, Fin A.n → ℝ) (A.log t) (A.exp t v₂)).comp
    ((tr.map (A.exp t v₁) (A.exp t v₂)).comp
      (mfderiv 𝓘(ℝ, Fin A.n → ℝ) T.I (A.exp t) v₁))

theorem isOpen_tailDom {T : FloerTarget} {orb : FloerEnd T}
    (tr : FloerRealTransport T) (A : FloerTube orb) :
    IsOpen (tailDom tr A) := by
  letI := T.σ.manifold
  let f₁ : ℝ × (Fin (A.n + A.n) → ℝ) → ℝ × (Fin A.n → ℝ) := fun z => (z.1, tailToV₁ A.n z.2)
  let f₂ : ℝ × (Fin (A.n + A.n) → ℝ) → ℝ × (Fin A.n → ℝ) := fun z => (z.1, tailToV₂ A.n z.2)
  have hf₁ : Continuous f₁ :=
    continuous_fst.prod_mk (continuous_fst.comp ((pairEquiv A.n).symm.continuous.comp continuous_snd))
  have hf₂ : Continuous f₂ :=
    continuous_fst.prod_mk (continuous_snd.comp ((pairEquiv A.n).symm.continuous.comp continuous_snd))
  have hU12 : IsOpen {z : ℝ × (Fin (A.n + A.n) → ℝ) |
      tailToV₁ A.n z.2 ∈ A.dom (z.1 : FloerTime) ∧
      tailToV₂ A.n z.2 ∈ A.dom (z.1 : FloerTime)} :=
    (A.openDom.preimage hf₁).inter (A.openDom.preimage hf₂)
  have hcont : ContinuousOn (fun z : ℝ × (Fin (A.n + A.n) → ℝ) =>
      (A.exp (z.1 : FloerTime) (tailToV₁ A.n z.2),
       A.exp (z.1 : FloerTime) (tailToV₂ A.n z.2)))
      {z | tailToV₁ A.n z.2 ∈ A.dom (z.1 : FloerTime) ∧
           tailToV₂ A.n z.2 ∈ A.dom (z.1 : FloerTime)} :=
    (A.smoothExp.continuousOn.comp hf₁.continuousOn fun _ h => h.1).prod
      (A.smoothExp.continuousOn.comp hf₂.continuousOn fun _ h => h.2)
  have hEq : tailDom tr A =
      {z | tailToV₁ A.n z.2 ∈ A.dom (z.1 : FloerTime) ∧
           tailToV₂ A.n z.2 ∈ A.dom (z.1 : FloerTime)} ∩
      (fun z : ℝ × (Fin (A.n + A.n) → ℝ) =>
        (A.exp (z.1 : FloerTime) (tailToV₁ A.n z.2),
         A.exp (z.1 : FloerTime) (tailToV₂ A.n z.2))) ⁻¹' tr.diagNbhd := by
    ext z; simp [tailDom, and_assoc]
  rw [hEq]
  exact hcont.isOpen_inter_preimage hU12 tr.isOpen_diagNbhd

theorem contDiffOn_tailPhi {T : FloerTarget} {orb : FloerEnd T}
    (tr : FloerRealTransport T) (A : FloerTube orb) :
    ContDiffOn ℝ ∞ (tailPhi tr A) (tailDom tr A) := by
  letI := T.σ.manifold
  haveI := T.σ.finite
  haveI : T.I.Boundaryless := ⟨T.boundaryless⟩
  intro z₀ hz₀
  refine ContDiffAt.contDiffWithinAt ?_
  let t₀ : FloerTime := (z₀.1 : FloerTime)
  let p₁ : T.M := A.exp t₀ (tailToV₁ A.n z₀.2)
  let p₂ : T.M := A.exp t₀ (tailToV₂ A.n z₀.2)
  have hWo : IsOpen (tailDom tr A) := isOpen_tailDom tr A
  let f₁ : ℝ × (Fin (A.n + A.n) → ℝ) → ℝ × (Fin A.n → ℝ) := fun z => (z.1, tailToV₁ A.n z.2)
  let f₂ : ℝ × (Fin (A.n + A.n) → ℝ) → ℝ × (Fin A.n → ℝ) := fun z => (z.1, tailToV₂ A.n z.2)
  have hf₁c : ContDiff ℝ ∞ f₁ :=
    contDiff_fst.prod (contDiff_fst.comp ((pairEquiv A.n).symm.contDiff.comp contDiff_snd))
  have hf₂c : ContDiff ℝ ∞ f₂ :=
    contDiff_fst.prod (contDiff_snd.comp ((pairEquiv A.n).symm.contDiff.comp contDiff_snd))
  obtain ⟨V₁, V₂, hV₁o, hV₂o, hp₁V₁, hp₂V₂, htr_smooth⟩ :=
    tr.smooth_in_charts p₁ p₂ hz₀.2.2 p₁ p₂
      (mem_extChartAt_source p₁) (mem_extChartAt_source p₂)
  let e₁ : ℝ × (Fin (A.n + A.n) → ℝ) → T.E :=
    fun z => extChartAt T.I p₁ (A.exp (z.1 : FloerTime) (tailToV₁ A.n z.2))
  let e₂ : ℝ × (Fin (A.n + A.n) → ℝ) → T.E :=
    fun z => extChartAt T.I p₂ (A.exp (z.1 : FloerTime) (tailToV₂ A.n z.2))
  let V : Set (ℝ × (Fin (A.n + A.n) → ℝ)) :=
    (tailDom tr A ∩
      (fun z => A.exp (z.1 : FloerTime) (tailToV₁ A.n z.2)) ⁻¹' (extChartAt T.I p₁).source) ∩
      (fun z => A.exp (z.1 : FloerTime) (tailToV₂ A.n z.2)) ⁻¹' (extChartAt T.I p₂).source
  have hVo : IsOpen V := by
    have h1 : IsOpen (tailDom tr A ∩
        (fun z => A.exp (z.1 : FloerTime) (tailToV₁ A.n z.2)) ⁻¹' (extChartAt T.I p₁).source) :=
      (A.smoothExp.continuousOn.comp hf₁c.continuous.continuousOn fun _ h => h.1).isOpen_inter_preimage
        hWo (isOpen_extChartAt_source p₁)
    exact (A.smoothExp.continuousOn.comp hf₂c.continuous.continuousOn fun _ h => h.1.2.1).isOpen_inter_preimage
      h1 (isOpen_extChartAt_source p₂)
  have hzV : z₀ ∈ V := ⟨⟨hz₀, mem_extChartAt_source p₁⟩, mem_extChartAt_source p₂⟩
  have hf₁m : ContMDiffOn (𝓘(ℝ, ℝ).prod 𝓘(ℝ, Fin (A.n + A.n) → ℝ))
      (𝓘(ℝ, ℝ).prod 𝓘(ℝ, Fin A.n → ℝ)) ∞ f₁ V := by
    rw [← modelWithCornersSelf_prod, chartedSpaceSelf_prod,
        ← modelWithCornersSelf_prod, chartedSpaceSelf_prod]
    exact hf₁c.contMDiff.contMDiffOn
  have hf₂m : ContMDiffOn (𝓘(ℝ, ℝ).prod 𝓘(ℝ, Fin (A.n + A.n) → ℝ))
      (𝓘(ℝ, ℝ).prod 𝓘(ℝ, Fin A.n → ℝ)) ∞ f₂ V := by
    rw [← modelWithCornersSelf_prod, chartedSpaceSelf_prod,
        ← modelWithCornersSelf_prod, chartedSpaceSelf_prod]
    exact hf₂c.contMDiff.contMDiffOn
  have he₁ : ContDiffAt ℝ ∞ e₁ z₀ := by
    have h1 : ContMDiffOn (𝓘(ℝ, ℝ).prod 𝓘(ℝ, Fin (A.n + A.n) → ℝ)) T.I ∞
        (fun z => A.exp (z.1 : FloerTime) (tailToV₁ A.n z.2)) V :=
      A.smoothExp.comp hf₁m fun _ h => h.1.1.1
    have h2 : ContMDiffOn (𝓘(ℝ, ℝ).prod 𝓘(ℝ, Fin (A.n + A.n) → ℝ)) 𝓘(ℝ, T.E) ∞ e₁ V :=
      (contMDiffOn_extChartAt (I := T.I) (x := p₁) (n := ∞)).comp h1 fun _ h => by
        simpa [extChartAt_source] using h.1.2
    rw [← modelWithCornersSelf_prod, chartedSpaceSelf_prod] at h2
    exact h2.contDiffOn.contDiffAt (hVo.mem_nhds hzV)
  have he₂ : ContDiffAt ℝ ∞ e₂ z₀ := by
    have h1 : ContMDiffOn (𝓘(ℝ, ℝ).prod 𝓘(ℝ, Fin (A.n + A.n) → ℝ)) T.I ∞
        (fun z => A.exp (z.1 : FloerTime) (tailToV₂ A.n z.2)) V :=
      A.smoothExp.comp hf₂m fun _ h => h.1.1.2.1
    have h2 : ContMDiffOn (𝓘(ℝ, ℝ).prod 𝓘(ℝ, Fin (A.n + A.n) → ℝ)) 𝓘(ℝ, T.E) ∞ e₂ V :=
      (contMDiffOn_extChartAt (I := T.I) (x := p₂) (n := ∞)).comp h1 fun _ h => by
        simpa [extChartAt_source] using h.2
    rw [← modelWithCornersSelf_prod, chartedSpaceSelf_prod] at h2
    exact h2.contDiffOn.contDiffAt (hVo.mem_nhds hzV)
  have hL₁ : ContDiffAt ℝ ∞
      (fun z : ℝ × (Fin (A.n + A.n) → ℝ) =>
        ((T.toCoords p₁ (A.exp (z.1 : FloerTime) (tailToV₁ A.n z.2))).comp
          (mfderiv 𝓘(ℝ, Fin A.n → ℝ) T.I (A.exp (z.1 : FloerTime)) (tailToV₁ A.n z.2)) :
          (Fin A.n → ℝ) →L[ℝ] T.E)) z₀ :=
    (contDiffAt_toCoords_comp_exp A p₁ hz₀.1 (mem_extChartAt_source p₁)).comp z₀ hf₁c.contDiffAt
  have hL₂ : ContDiffAt ℝ ∞
      (fun z : ℝ × (Fin (A.n + A.n) → ℝ) =>
        let w₁ := (extChartAt T.I p₁).symm (e₁ z)
        let w₂ := (extChartAt T.I p₂).symm (e₂ z)
        (T.toCoords p₂ w₂).comp ((tr.map w₁ w₂).comp (T.fromCoords p₁ w₁))) z₀ := by
    have htr' : ContDiffAt ℝ ∞
        (fun p : T.E × T.E =>
          let w₁ := (extChartAt T.I p₁).symm p.1
          let w₂ := (extChartAt T.I p₂).symm p.2
          (T.toCoords p₂ w₂).comp ((tr.map w₁ w₂).comp (T.fromCoords p₁ w₁)))
        (e₁ z₀, e₂ z₀) :=
      htr_smooth.contDiffAt ((hV₁o.prod hV₂o).mem_nhds ⟨hp₁V₁, hp₂V₂⟩)
    exact htr'.comp z₀ (he₁.prod he₂)
  have hL₃ : ContDiffAt (F := T.E →L[ℝ] (Fin A.n → ℝ)) ℝ ∞
      (fun z : ℝ × (Fin (A.n + A.n) → ℝ) =>
        ((mfderiv T.I 𝓘(ℝ, Fin A.n → ℝ) (A.log (z.1 : FloerTime))
          ((extChartAt T.I p₂).symm (e₂ z))).comp
          (mfderiv 𝓘(ℝ, T.E) T.I (extChartAt T.I p₂).symm (e₂ z)) :
          T.E →L[ℝ] (Fin A.n → ℝ))) z₀ := by
    have hB₀ : (extChartAt T.I p₂).symm (e₂ z₀) ∈ A.image t₀ := by
      show (extChartAt T.I p₂).symm (extChartAt T.I p₂ p₂) ∈ A.image t₀
      rw [(extChartAt T.I p₂).left_inv (mem_extChartAt_source p₂)]
      exact (A.log_exp t₀ _ hz₀.2.1).1
    exact (contDiffAt_log_comp_fromCoords A p₂
      ((extChartAt T.I p₂).map_source (mem_extChartAt_source p₂)) hB₀).comp z₀
      (contDiffAt_fst.prod he₂)
  refine (hL₃.clm_comp (hL₂.clm_comp hL₁)).congr_of_eventuallyEq ?_
  filter_upwards [hVo.mem_nhds hzV] with z hz
  ext1 v
  have h1 : A.exp (z.1 : FloerTime) (tailToV₁ A.n z.2) ∈ (extChartAt T.I p₁).source := hz.1.2
  have h2 : A.exp (z.1 : FloerTime) (tailToV₂ A.n z.2) ∈ (extChartAt T.I p₂).source := hz.2
  have hl1 : (extChartAt T.I p₁).symm (e₁ z) = A.exp (z.1 : FloerTime) (tailToV₁ A.n z.2) :=
    (extChartAt T.I p₁).left_inv h1
  have hl2 : (extChartAt T.I p₂).symm (e₂ z) = A.exp (z.1 : FloerTime) (tailToV₂ A.n z.2) :=
    (extChartAt T.I p₂).left_inv h2
  have hfc1 : ∀ w : T.E, T.fromCoords p₁ (A.exp (z.1 : FloerTime) (tailToV₁ A.n z.2))
      (T.toCoords p₁ (A.exp (z.1 : FloerTime) (tailToV₁ A.n z.2)) w) = w := fun w => by
    have hid : ((extChartAt T.I p₁).symm ∘ extChartAt T.I p₁) =ᶠ[𝓝 (A.exp (z.1 : FloerTime) (tailToV₁ A.n z.2))] id := by
      filter_upwards [(isOpen_extChartAt_source p₁).mem_nhds h1] with y hy
      exact (extChartAt T.I p₁).left_inv hy
    have hone : (1 : WithTop ℕ∞) ≤ ((⊤ : ℕ∞) : WithTop ℕ∞) := WithTop.coe_le_coe.2 le_top
    have hd1 := mdifferentiableAt_extChartAt (I := T.I) (x := p₁) (by simpa [extChartAt_source] using h1)
    have hd2 : MDifferentiableAt 𝓘(ℝ, T.E) T.I (extChartAt T.I p₁).symm
        (extChartAt T.I p₁ (A.exp (z.1 : FloerTime) (tailToV₁ A.n z.2))) :=
      ((contMDiffOn_extChartAt_symm (I := T.I) (n := ∞) p₁).contMDiffAt
        ((isOpen_extChartAt_target p₁).mem_nhds ((extChartAt T.I p₁).map_source h1))).mdifferentiableAt hone
    have hD := hid.mfderiv_eq (I := T.I) (I' := T.I)
    rw [mfderiv_comp (A.exp (z.1 : FloerTime) (tailToV₁ A.n z.2)) hd2 hd1, mfderiv_id] at hD
    exact DFunLike.congr_fun hD w
  have hfc2 : ∀ w : T.E, (mfderiv 𝓘(ℝ, T.E) T.I (extChartAt T.I p₂).symm (e₂ z))
      (T.toCoords p₂ (A.exp (z.1 : FloerTime) (tailToV₂ A.n z.2)) w) = w := fun w => by
    have hid : ((extChartAt T.I p₂).symm ∘ extChartAt T.I p₂) =ᶠ[𝓝 (A.exp (z.1 : FloerTime) (tailToV₂ A.n z.2))] id := by
      filter_upwards [(isOpen_extChartAt_source p₂).mem_nhds h2] with y hy
      exact (extChartAt T.I p₂).left_inv hy
    have hone : (1 : WithTop ℕ∞) ≤ ((⊤ : ℕ∞) : WithTop ℕ∞) := WithTop.coe_le_coe.2 le_top
    have hd1 := mdifferentiableAt_extChartAt (I := T.I) (x := p₂) (by simpa [extChartAt_source] using h2)
    have hd2 : MDifferentiableAt 𝓘(ℝ, T.E) T.I (extChartAt T.I p₂).symm
        (extChartAt T.I p₂ (A.exp (z.1 : FloerTime) (tailToV₂ A.n z.2))) :=
      ((contMDiffOn_extChartAt_symm (I := T.I) (n := ∞) p₂).contMDiffAt
        ((isOpen_extChartAt_target p₂).mem_nhds ((extChartAt T.I p₂).map_source h2))).mdifferentiableAt hone
    have hD := hid.mfderiv_eq (I := T.I) (I' := T.I)
    rw [mfderiv_comp (A.exp (z.1 : FloerTime) (tailToV₂ A.n z.2)) hd2 hd1, mfderiv_id] at hD
    exact DFunLike.congr_fun hD w
  change (mfderiv T.I 𝓘(ℝ, Fin A.n → ℝ) (A.log (z.1 : FloerTime))
      (A.exp (z.1 : FloerTime) (tailToV₂ A.n z.2)))
      (tr.map (A.exp (z.1 : FloerTime) (tailToV₁ A.n z.2))
        (A.exp (z.1 : FloerTime) (tailToV₂ A.n z.2))
        (mfderiv 𝓘(ℝ, Fin A.n → ℝ) T.I (A.exp (z.1 : FloerTime)) (tailToV₁ A.n z.2) v)) =
    (mfderiv T.I 𝓘(ℝ, Fin A.n → ℝ) (A.log (z.1 : FloerTime))
      ((extChartAt T.I p₂).symm (e₂ z)))
      ((mfderiv 𝓘(ℝ, T.E) T.I (extChartAt T.I p₂).symm (e₂ z))
        (T.toCoords p₂ ((extChartAt T.I p₂).symm (e₂ z))
          (tr.map ((extChartAt T.I p₁).symm (e₁ z)) ((extChartAt T.I p₂).symm (e₂ z))
            (T.fromCoords p₁ ((extChartAt T.I p₁).symm (e₁ z))
              (T.toCoords p₁ (A.exp (z.1 : FloerTime) (tailToV₁ A.n z.2))
                (mfderiv 𝓘(ℝ, Fin A.n → ℝ) T.I (A.exp (z.1 : FloerTime)) (tailToV₁ A.n z.2) v))))))
  rw [hl1, hl2, hfc1]
  exact congrArg _ (hfc2 _).symm

/-! ### Pointwise tube transport identity -/

theorem tail_diff_pointwise {T : FloerTarget} {p q : FloerEnd T}
    {P₀ : FloerCylinderPath T p q} {u₀ : FloerCylinderMap T p q}
    {k : ℕ} {δ : ℝ} (hs₀ : P₀.admissible k δ)
    (hw₀ : IsFloerWeightedMap ⟨T, p, q, P₀, u₀, k, δ, hs₀⟩)
    {U : Set (FloerParameterFiber T p q k δ)}
    (g : FloerGeometricTrivialization
      ⟨⟨⟨T, p, q, P₀, u₀, k, δ, hs₀⟩, hw₀⟩, rfl, HEq.rfl, HEq.rfl, rfl, rfl⟩ U)
    (b : Bool) (A : FloerTube (floerOrbitAt p q b))
    (x' : U) (ξ : FloerAlong ⟨T, p, q, P₀, u₀, k, δ, hs₀⟩) (y : PlaneCoord)
    (hu₀A : u₀.outward b y ∈ A.image (y 0 : FloerTime))
    (huxA : x'.1.castMap.outward b y ∈ A.image (y 0 : FloerTime)) :
    tailPhi g.transport A
      (y 0, pairEquiv A.n (u₀.logAt b A y, x'.1.castMap.logAt b A y))
      ((⟨T, p, q, P₀, u₀, k, δ, hs₀⟩ : FloerCylinderInput).tubeExpr b A ξ y) =
    castTubeExpr x'.1.castMap b A
      (fun z => x'.1.targetEquiv (floerTransportSection (g.toTrivialization.srcTransport x') ξ z)) y := by
  letI := T.σ.manifold
  haveI := T.σ.finite
  haveI : T.I.Boundaryless := ⟨T.boundaryless⟩
  let t : FloerTime := (y 0 : FloerTime)
  let u := u₀.outward b y
  let ux := x'.1.castMap.outward b y
  have hAl₀ := A.exp_log t u hu₀A
  have hAlx := A.exp_log t ux huxA
  have hAopen : IsOpen (A.image t) := A.openImage.preimage (continuous_const.prod_mk continuous_id)
  have hone : (1 : WithTop ℕ∞) ≤ ((⊤ : ℕ∞) : WithTop ℕ∞) := WithTop.coe_le_coe.2 le_top
  have hlogd : ContMDiffAt T.I 𝓘(ℝ, Fin A.n → ℝ) ∞ (A.log t) u :=
    (A.smoothLog.contMDiffAt (A.openImage.mem_nhds hu₀A)).comp u
      (contMDiffAt_const.prod_mk contMDiffAt_id)
  have hexpd : ContMDiffAt 𝓘(ℝ, Fin A.n → ℝ) T.I ∞ (A.exp t) (A.log t u) :=
    (A.smoothExp.contMDiffAt (A.openDom.mem_nhds hAl₀.1)).comp _
      (contMDiffAt_const.prod_mk contMDiffAt_id)
  have hid : (A.exp t ∘ A.log t) =ᶠ[𝓝 u] id := by
    filter_upwards [hAopen.mem_nhds hu₀A] with w hw
    exact (A.exp_log t w hw).2
  have hD := hid.mfderiv_eq (I := T.I) (I' := T.I)
  rw [mfderiv_comp u (hexpd.mdifferentiableAt hone) (hlogd.mdifferentiableAt hone),
    mfderiv_id] at hD
  have hinv : mfderiv 𝓘(ℝ, Fin A.n → ℝ) T.I (A.exp t) (A.log t u)
      (mfderiv T.I 𝓘(ℝ, Fin A.n → ℝ) (A.log t) u (ξ (reflectAt b y))) =
      ξ (reflectAt b y) := DFunLike.congr_fun hD (ξ (reflectAt b y))
  have htr : x'.1.targetEquiv
      (floerTransportSection (g.toTrivialization.srcTransport x') ξ (reflectAt b y)) =
      g.transport.map u ux (ξ (reflectAt b y)) := by
    have h1 := g.srcTransport_eq x' (reflectAt b y) (ξ (reflectAt b y))
    change x'.1.targetEquiv (g.toTrivialization.srcTransport x' (reflectAt b y) (ξ (reflectAt b y))) = _
    rw [h1]
    have ho₀ : u₀.outward true (reflectAt b y) = u := outward_reflect u₀ b y
    have hox : x'.1.castMap.outward true (reflectAt b y) = ux := outward_reflect x'.1.castMap b y
    dsimp only [FloerParameterFiber.targetEquiv, floerTargetEquiv,
      ContinuousLinearEquiv.refl_apply]
    change g.transport.map (u₀.outward true (reflectAt b y))
      (x'.1.castMap.outward true (reflectAt b y)) (ξ (reflectAt b y)) =
      g.transport.map u ux (ξ (reflectAt b y))
    rw [ho₀, hox]
  have hsymm : (pairEquiv A.n).symm (pairEquiv A.n (u₀.logAt b A y, x'.1.castMap.logAt b A y)) =
      (u₀.logAt b A y, x'.1.castMap.logAt b A y) :=
    (pairEquiv A.n).symm_apply_apply _
  dsimp only [tailPhi, tailToV₁, tailToV₂, FloerCylinderInput.tubeExpr, castTubeExpr]
  rw [hsymm]
  change (mfderiv T.I 𝓘(ℝ, Fin A.n → ℝ) (A.log t) (A.exp t (A.log t ux)))
    (g.transport.map (A.exp t (A.log t u)) (A.exp t (A.log t ux))
      ((mfderiv 𝓘(ℝ, Fin A.n → ℝ) T.I (A.exp t) (A.log t u))
        ((mfderiv T.I 𝓘(ℝ, Fin A.n → ℝ) (A.log t) u) (ξ (reflectAt b y))))) =
    (mfderiv T.I 𝓘(ℝ, Fin A.n → ℝ) (A.log t) ux)
      (x'.1.targetEquiv (floerTransportSection (g.toTrivialization.srcTransport x') ξ (reflectAt b y)))
  rw [hAl₀.2, hAlx.2, htr]
  exact congrArg (mfderiv T.I 𝓘(ℝ, Fin A.n → ℝ) (A.log t) ux)
    (congrArg (g.transport.map u ux) hinv)

/-! ### Uniform `C^0` bound on `endStrip (N₀ + 2)` from `FloerTailBound` -/

theorem exists_tail_c0_const {k : ℕ} (hk : 4 ≤ k) :
    ∃ C : ℝ, 0 < C ∧
      ∀ {n : ℕ} {δ N₀ η : ℝ}, 0 ≤ δ → 0 < η →
        ∀ (f : PlaneCoord → Fin n → ℝ),
          Function.Periodic f (planeDir 0) →
          ContinuousOn f (endStrip N₀) →
          FloerTailBound k δ N₀ f (ENNReal.ofReal (η ^ 2)) →
          ∀ y ∈ endStrip (N₀ + 2), ‖f y‖ ≤ C * Real.exp (-(δ * N₀)) * Real.sqrt 3 * η := by
  let B1 : Set PlaneCoord := FloerEndMap.Tube.box (-(7 / 8)) (15 / 8) (1 / 8) (23 / 8)
  have hB1o : IsOpen B1 := FloerEndMap.Tube.isOpen_box _ _ _ _
  have r1 : IsChartRelCompact B1 winU :=
    FloerEndMap.Tube.box_relCompact (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  obtain ⟨Ce, hCe, hemb⟩ :=
    FloerEndMap.Topo.embed (k := k) isOpen_winU hB1o r1 hk
  refine ⟨max Ce 1, lt_of_lt_of_le zero_lt_one (le_max_right _ _), ?_⟩
  intro n δ N₀ η hδ hη f hper hcont htb y hy
  obtain ⟨G, hG, hGlt⟩ := htb
  have hGne : floerTailJetPow k δ N₀ G ≠ ⊤ :=
    (lt_of_lt_of_le hGlt le_top).ne
  have hGw := weighted_of_jet hG hGne
  let c : ℝ := y 1 - 3 / 2
  have hcM : N₀ ≤ c := by
    have : N₀ + 2 < y 1 := hy
    dsimp only [c]; linarith
  let z : PlaneCoord := y - (⌊y 0⌋ : ℤ) • planeDir 0 - FloerEndMap.Tube.pt 0 c
  have hzc : z + FloerEndMap.Tube.pt 0 c = y - (⌊y 0⌋ : ℤ) • planeDir 0 := by
    dsimp only [z]; exact sub_add_cancel _ _
  have e00 : (planeDir 0 : PlaneCoord) 0 = 1 := by simp [planeDir]
  have e01 : (planeDir 0 : PlaneCoord) 1 = 0 := by simp [planeDir]
  have hz0 : z 0 = Int.fract (y 0) := by
    have h1 := FloerEndMap.Tube.add_pt_zero z 0 c
    rw [hzc, add_zero] at h1
    rw [← h1, PiLp.sub_apply, PiLp.smul_apply, e00, zsmul_eq_mul, mul_one, Int.fract]
  have hz1 : z 1 = 3 / 2 := by
    have h1 := FloerEndMap.Tube.add_pt_one z 0 c
    rw [hzc, PiLp.sub_apply, PiLp.smul_apply, e01, smul_zero, sub_zero] at h1
    dsimp only [c] at h1
    linarith
  have hzB : z ∈ B1 := by
    refine ⟨?_, ?_⟩
    · rw [hz0]
      exact ⟨lt_of_lt_of_le (by norm_num) (Int.fract_nonneg _),
        (Int.fract_lt_one _).trans (by norm_num)⟩
    · rw [hz1]
      exact ⟨by norm_num, by norm_num⟩
  have hhy : f y = f (z + FloerEndMap.Tube.pt 0 c) := by
    rw [hzc]
    exact (hper.sub_zsmul_eq _).symm
  have hrhs_nn : 0 ≤ max Ce 1 * Real.exp (-(δ * N₀)) * Real.sqrt 3 * η := by
    have h1 : 0 ≤ max Ce 1 := le_trans zero_le_one (le_max_right _ _)
    positivity
  rw [hhy, pi_norm_le_iff_of_nonneg hrhs_nn]
  intro i
  have hw := window_enorm hδ hcM hGw ENNReal.ofReal_ne_top hGlt.le i
  have hsubU : winU ⊆ (fun w => w + FloerEndMap.Tube.pt 0 c) ⁻¹' endStrip N₀ := fun w hw' =>
    show N₀ < (w + FloerEndMap.Tube.pt 0 c) 1 from lt_of_le_of_lt hcM (mem_winU_shift hw').1
  have hcw : ContinuousOn (fun w => f (w + FloerEndMap.Tube.pt 0 c) i) winU :=
    (continuous_apply i).comp_continuousOn
      (hcont.comp (continuous_id.add continuous_const).continuousOn hsubU)
  have h2 := hemb (fun w => f (w + FloerEndMap.Tube.pt 0 c) i) hcw
    (Real.exp (-(δ * c)) * Real.sqrt (3 * (ENNReal.ofReal (η ^ 2)).toReal))
    (mul_nonneg (Real.exp_pos _).le (Real.sqrt_nonneg _)) hw.2 z hzB
  rw [Real.norm_eq_abs]
  refine h2.trans ?_
  rw [ENNReal.toReal_ofReal (sq_nonneg η), Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 3),
    Real.sqrt_sq hη.le]
  have hexp_le : Real.exp (-(δ * c)) ≤ Real.exp (-(δ * N₀)) :=
    Real.exp_le_exp.2 (neg_le_neg (mul_le_mul_of_nonneg_left hcM hδ))
  have hCe_le : Ce ≤ max Ce 1 := le_max_left _ _
  have hmul1 : Ce * (Real.exp (-(δ * c)) * (Real.sqrt 3 * η)) ≤
      max Ce 1 * (Real.exp (-(δ * N₀)) * (Real.sqrt 3 * η)) :=
    mul_le_mul hCe_le
      (mul_le_mul_of_nonneg_right hexp_le (mul_nonneg (Real.sqrt_nonneg _) hη.le))
      (mul_nonneg (Real.exp_pos _).le (mul_nonneg (Real.sqrt_nonneg _) hη.le))
      (le_trans zero_le_one (le_max_right _ _))
  linarith [hmul1]

/-! ### Pairing tail norms and far-tail continuity -/

theorem isFloerTail_pair_logAt {n k : ℕ} {δ N : ℝ} {f g : PlaneCoord → Fin n → ℝ}
    (hf : IsFloerTail k δ N f) (hg : IsFloerTail k δ N g) :
    IsFloerTail k δ N (fun y => pairEquiv n (f y, g y)) := by
  obtain ⟨Gf, hGf, hGf_fin⟩ := hf
  obtain ⟨Gg, hGg, hGg_fin⟩ := hg
  let G : Fin (n + n) → ℕ × ℕ → PlaneCoord → ℝ := fun i ab y =>
    Fin.addCases (fun j => Gf j ab y) (fun j => Gg j ab y) i
  refine ⟨G, ?_, ?_⟩
  · intro i ab hab
    refine Fin.addCases (fun j => ?_) (fun j => ?_) i
    · have heq : (fun y => pairEquiv n (f y, g y) (Fin.castAdd n j)) = fun y => f y j := by
        funext y; exact pairEquiv_apply_castAdd _ _ _
      have hGeq : G (Fin.castAdd n j) ab = Gf j ab := by
        funext y; simp [G]
      rw [heq, hGeq]
      exact hGf j ab hab
    · have heq : (fun y => pairEquiv n (f y, g y) (Fin.natAdd n j)) = fun y => g y j := by
        funext y; exact pairEquiv_apply_natAdd _ _ _
      have hGeq : G (Fin.natAdd n j) ab = Gg j ab := by
        funext y; simp only [G, Fin.addCases_right]
      rw [heq, hGeq]
      exact hGg j ab hab
  · unfold floerTailJetPow
    rw [Fin.sum_univ_add]
    have hL : (∑ j : Fin n, ∑ ab ∈ chartMultiIndices k, ∫⁻ y in endPeriod N,
        ENNReal.ofReal ((G (Fin.castAdd n j) ab y) ^ 2 * Real.exp (2 * δ * y 1))) =
        floerTailJetPow k δ N Gf := by
      unfold floerTailJetPow
      refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun ab _ => ?_
      simp only [G, Fin.addCases_left]
    have hR : (∑ j : Fin n, ∑ ab ∈ chartMultiIndices k, ∫⁻ y in endPeriod N,
        ENNReal.ofReal ((G (Fin.natAdd n j) ab y) ^ 2 * Real.exp (2 * δ * y 1))) =
        floerTailJetPow k δ N Gg := by
      unfold floerTailJetPow
      refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun ab _ => ?_
      simp only [G, Fin.addCases_right]
    rw [hL, hR]
    exact ENNReal.add_lt_top.2 ⟨hGf_fin, hGg_fin⟩

theorem floerTailNorm_pair_diff_le {n k : ℕ} {δ N η : ℝ} (hη : 0 < η)
    (f g₁ g₂ : PlaneCoord → Fin n → ℝ)
    (htb : FloerTailBound k δ N (fun y => g₂ y - g₁ y) (ENNReal.ofReal (η ^ 2))) :
    floerTailNorm k δ N (fun y => pairEquiv n (f y, g₂ y) - pairEquiv n (f y, g₁ y)) ≤ η := by
  obtain ⟨G, hG, hGlt⟩ := htb
  let H : Fin (n + n) → ℕ × ℕ → PlaneCoord → ℝ := fun i ab y =>
    Fin.addCases (fun _ => (0 : ℝ)) (fun j => G j ab y) i
  have hH : FloerTailJet k N (fun y => pairEquiv n (f y, g₂ y) - pairEquiv n (f y, g₁ y)) H := by
    intro i ab hab
    refine Fin.addCases (fun j => ?_) (fun j => ?_) i
    · have heq : (fun y => (pairEquiv n (f y, g₂ y) - pairEquiv n (f y, g₁ y)) (Fin.castAdd n j)) =
          fun _ => 0 := by
        funext y; simp only [Pi.sub_apply, pairEquiv_apply_castAdd, sub_self]
      have hHeq : H (Fin.castAdd n j) ab = fun _ => 0 := by funext y; simp only [H, Fin.addCases_left]
      rw [heq, hHeq]
      exact ⟨FloerEndMap.Topo.word_zero _ _, fun _ => rfl, aestronglyMeasurable_const⟩
    · have heq : (fun y => (pairEquiv n (f y, g₂ y) - pairEquiv n (f y, g₁ y)) (Fin.natAdd n j)) =
          fun y => g₂ y j - g₁ y j := by
        funext y; simp only [Pi.sub_apply, pairEquiv_apply_natAdd]
      have hHeq : H (Fin.natAdd n j) ab = G j ab := by funext y; simp only [H, Fin.addCases_right]
      rw [heq, hHeq]
      exact hG j ab hab
  have hHpow : floerTailJetPow k δ N H ≤ ENNReal.ofReal (η ^ 2) := by
    unfold floerTailJetPow
    rw [Fin.sum_univ_add]
    have hL : (∑ j : Fin n, ∑ ab ∈ chartMultiIndices k, ∫⁻ y in endPeriod N,
        ENNReal.ofReal ((H (Fin.castAdd n j) ab y) ^ 2 * Real.exp (2 * δ * y 1))) = 0 := by
      refine Finset.sum_eq_zero fun j _ => Finset.sum_eq_zero fun ab _ => ?_
      simp only [H, Fin.addCases_left, zero_pow (by norm_num : 2 ≠ 0), zero_mul,
        ENNReal.ofReal_zero, lintegral_zero]
    have hR : (∑ j : Fin n, ∑ ab ∈ chartMultiIndices k, ∫⁻ y in endPeriod N,
        ENNReal.ofReal ((H (Fin.natAdd n j) ab y) ^ 2 * Real.exp (2 * δ * y 1))) =
        floerTailJetPow k δ N G := by
      unfold floerTailJetPow
      refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun ab _ => ?_
      simp only [H, Fin.addCases_right]
    rw [hL, zero_add, hR]
    exact hGlt.le
  have hsq := floerTailNorm_le_jet hH (sq_nonneg η) hHpow
  nlinarith [ENNReal.toReal_nonneg (a := ((⨅ (G' : Fin (n + n) → ℕ × ℕ → PlaneCoord → ℝ)
    (_ : FloerTailJet k N (fun y => pairEquiv n (f y, g₂ y) - pairEquiv n (f y, g₁ y)) G'),
    floerTailJetPow k δ N G') ^ (1 / 2 : ℝ)))]

theorem tail_far_continuous (ht : FloerTailMultiplierContinuity)
    {T : FloerTarget} {p q : FloerEnd T}
    {P₀ : FloerCylinderPath T p q} {u₀ : FloerCylinderMap T p q}
    {k : ℕ} {δ : ℝ} (hs₀ : P₀.admissible k δ)
    (hw₀ : IsFloerWeightedMap ⟨T, p, q, P₀, u₀, k, δ, hs₀⟩)
    {U : Set (FloerParameterFiber T p q k δ)}
    (g : FloerGeometricTrivialization
      ⟨⟨⟨T, p, q, P₀, u₀, k, δ, hs₀⟩, hw₀⟩, rfl, HEq.rfl, HEq.rfl, rfl, rfl⟩ U)
    (x₁ : U) (b : Bool) {ε : ℝ} (hε : 0 < ε) :
    let c₀ := g.toTrivialization.srcRef.choice
    let A : FloerTube (floerOrbitAt p q b) := c₀.tube b
    ∃ (R_far : ℝ) (O : Set (FloerParameterFiber T p q k δ)),
      c₀.cut + 2 ≤ R_far ∧
      @IsOpen _ (FloerOperatorTopology T p q k δ) O ∧
      x₁.1 ∈ O ∧
      ∀ (x : U), x.1 ∈ O →
        ∀ ξ ∈ c₀.sourceCarrier,
          let ζx : PlaneCoord → T.E := fun y =>
            x.1.targetEquiv (floerTransportSection (g.toTrivialization.srcTransport x) ξ y)
          let ζ₁ : PlaneCoord → T.E := fun y =>
            x₁.1.targetEquiv (floerTransportSection (g.toTrivialization.srcTransport x₁) ξ y)
          floerTailNorm k δ (R_far + 1)
            (fun y => castTubeExpr x.1.castMap b A ζx y - castTubeExpr x₁.1.castMap b A ζ₁ y) ≤
            ε * c₀.sourceNorm ξ := by
  letI := T.σ.manifold
  haveI := T.σ.finite
  haveI : T.I.Boundaryless := ⟨T.boundaryless⟩
  let x₀ : FloerParameterFiber T p q k δ :=
    ⟨⟨⟨T, p, q, P₀, u₀, k, δ, hs₀⟩, hw₀⟩, rfl, HEq.rfl, HEq.rfl, rfl, rfl⟩
  let c₀ := g.toTrivialization.srcRef.choice
  let A : FloerTube (floerOrbitAt p q b) := c₀.tube b
  let N₀ : ℝ := c₀.cut
  let u₁ : FloerCylinderMap T p q := x₁.1.castMap
  have hk4 : 4 ≤ k := by have := hs₀.1; omega
  have hδ0 : 0 ≤ δ := hs₀.2.1.le
  have hN₀ : 0 ≤ N₀ := c₀.zero_le_cut
  have hu₀_in : u₀.inTube b A N₀ := c₀.inTube b
  have hu₁_in : u₁.inTube b A N₀ := cast_tube_inTube (g.same_src_choice x₁) b
  have hu₀_tail : IsFloerTail k δ N₀ (u₀.logAt b A) := by
    obtain ⟨A₀, M₀, hM₀, htail₀⟩ := hw₀.2 b
    exact (isFloerTail_iff_bound k δ N₀ _).2
      (FloerEndMap.Tube.tail_transfer ⟨T, p, q, P₀, u₀, k, δ, hs₀⟩ hw₀.1 b A₀ A
        M₀ N₀ hM₀ htail₀.1 hu₀_in htail₀.2)
  have hu₁_w : u₁.weighted k δ := cast_weighted x₁.1
  have hu₁_tail : IsFloerTail k δ N₀ (u₁.logAt b A) := by
    obtain ⟨A₁, M₁, hM₁, htail₁⟩ := hu₁_w.2 b
    exact (isFloerTail_iff_bound k δ N₀ _).2
      (FloerEndMap.Tube.tail_transfer ⟨T, p, q, x₁.1.castPath, u₁, k, δ, cast_admissible x₁.1⟩
        hu₁_w.1 b A₁ A M₁ N₀ hM₁ htail₁.1 hu₁_in htail₁.2)
  have hW_open : IsOpen (tailDom g.transport A) := isOpen_tailDom g.transport A
  have hW0 : Icc (-1 : ℝ) 2 ×ˢ {(0 : Fin (A.n + A.n) → ℝ)} ⊆ tailDom g.transport A := by
    rintro ⟨t, v⟩ ⟨_, hv⟩
    rw [mem_singleton_iff] at hv; subst hv
    have hv1 : tailToV₁ A.n 0 = 0 := by simp [tailToV₁]
    have hv2 : tailToV₂ A.n 0 = 0 := by simp [tailToV₂]
    refine ⟨by rw [hv1]; exact A.zero _, by rw [hv2]; exact A.zero _, ?_⟩
    rw [hv1, hv2, A.center]
    exact g.transport.diag_mem _
  obtain ⟨ρ, hρ, hthick⟩ :=
    (isCompact_Icc.prod isCompact_singleton).exists_cthickening_subset_open hW_open hW0
  let K : Set (ℝ × (Fin (A.n + A.n) → ℝ)) := Icc (-1 : ℝ) 2 ×ˢ Metric.closedBall 0 ρ
  have hKc : IsCompact K := isCompact_Icc.prod (isCompact_closedBall _ _)
  have hKW : K ⊆ tailDom g.transport A := by
    rintro ⟨t, v⟩ ⟨ht, hv⟩
    refine hthick (Metric.mem_cthickening_of_dist_le (t, v) (t, 0) ρ _ ⟨ht, rfl⟩ ?_)
    rw [Prod.dist_eq]
    exact max_le (by simpa using hρ.le) (by simpa using mem_closedBall_zero_iff.1 hv)
  obtain ⟨R₀, hR₀⟩ := eventually_atTop.1
    (FloerEndMap.Tube.logAt_small ⟨T, p, q, P₀, u₀, k, δ, hs₀⟩ b A (half_pos hρ))
  obtain ⟨R₁, hR₁⟩ := eventually_atTop.1
    (FloerEndMap.Tube.logAt_small ⟨T, p, q, x₁.1.castPath, u₁, k, δ, cast_admissible x₁.1⟩ b A
      (half_pos hρ))
  let R_far : ℝ := max (N₀ + 2) (max R₀ R₁)
  have hR_ge2 : N₀ + 2 ≤ R_far := le_max_left _ _
  have hN_le_R : N₀ ≤ R_far := by linarith
  have hR_ge0 : R₀ ≤ R_far := (le_max_left _ _).trans (le_max_right _ _)
  have hR_ge1 : R₁ ≤ R_far := (le_max_right _ _).trans (le_max_right _ _)
  let h₁ : PlaneCoord → Fin (A.n + A.n) → ℝ :=
    fun y => pairEquiv A.n (u₀.logAt b A y, u₁.logAt b A y)
  have hh₁_tail : IsFloerTail k δ N₀ h₁ := isFloerTail_pair_logAt hu₀_tail hu₁_tail
  let M : ℝ := floerTailNorm k δ N₀ h₁
  obtain ⟨η₁, hη₁, htm⟩ := ht (A.n + A.n) A.n A.n k hk4 δ N₀ R_far hδ0 hN₀ hN_le_R
    (tailDom g.transport A) K hW_open hKc hKW (tailPhi g.transport A)
    (contDiffOn_tailPhi g.transport A) M ε hε
  obtain ⟨C_c0, hC_c0, hc0_bound⟩ := exists_tail_c0_const hk4
  let D_c0 : ℝ := C_c0 * Real.exp (-(δ * N₀)) * Real.sqrt 3
  have hD_c0_nn : 0 ≤ D_c0 := by positivity
  let η : ℝ := min η₁ ((ρ / 2) / (D_c0 + 1))
  have hη : 0 < η := lt_min hη₁ (div_pos (half_pos hρ) (by linarith))
  have hη_le₁ : η ≤ η₁ := min_le_left _ _
  have hη_le₂ : D_c0 * η ≤ ρ / 2 := by
    have h1 : η ≤ (ρ / 2) / (D_c0 + 1) := min_le_right _ _
    have h2 : D_c0 * η ≤ D_c0 * ((ρ / 2) / (D_c0 + 1)) := mul_le_mul_of_nonneg_left h1 hD_c0_nn
    have h3 : D_c0 * ((ρ / 2) / (D_c0 + 1)) ≤ ρ / 2 := by
      rw [mul_div_assoc', div_le_iff₀ (by linarith : (0 : ℝ) < D_c0 + 1)]
      nlinarith
    linarith
  have hu₁_onEnd : u₁.onEnd b A k δ N₀ := ⟨hu₁_in, (isFloerTail_iff_bound k δ N₀ _).1 hu₁_tail⟩
  refine ⟨R_far, fiberTailSet u₁ b A N₀ η, hR_ge2,
    isOpen_fiberTailSet hu₁_w b A N₀ hN₀ hu₁_onEnd hη,
    mem_fiberTailSet_self b A N₀ hu₁_in hη, ?_⟩
  intro x hxO ξ hξ
  let u_x : FloerCylinderMap T p q := x.1.castMap
  have hux_in : u_x.inTube b A N₀ := hxO.1
  have hux_w : u_x.weighted k δ := cast_weighted x.1
  have hux_tail : IsFloerTail k δ N₀ (u_x.logAt b A) := by
    obtain ⟨Ax, Mx, hMx, htailx⟩ := hux_w.2 b
    exact (isFloerTail_iff_bound k δ N₀ _).2
      (FloerEndMap.Tube.tail_transfer ⟨T, p, q, x.1.castPath, u_x, k, δ, cast_admissible x.1⟩
        hux_w.1 b Ax A Mx N₀ hMx htailx.1 hux_in htailx.2)
  let h_x : PlaneCoord → Fin (A.n + A.n) → ℝ :=
    fun y => pairEquiv A.n (u₀.logAt b A y, u_x.logAt b A y)
  have hhx_tail : IsFloerTail k δ N₀ h_x := isFloerTail_pair_logAt hu₀_tail hux_tail
  have hdiff_norm : floerTailNorm k δ N₀ (fun y => h_x y - h₁ y) ≤ η₁ :=
    (floerTailNorm_pair_diff_le hη (u₀.logAt b A) (u₁.logAt b A) (u_x.logAt b A) hxO.2).trans hη_le₁
  have hcont_log : ∀ (u : FloerCylinderMap T p q), u.inTube b A N₀ →
      ContinuousOn (u.logAt b A) (endStrip N₀) := fun u hu =>
    A.smoothLog.continuousOn.comp
      (FloerEndMap.Tube.cont0.prod_mk (FloerEndMap.Tube.outward_cont u b)).continuousOn
      fun y hy => hu y (le_of_lt hy)
  have hu₀_cont : ContinuousOn (u₀.logAt b A) (endStrip N₀) := hcont_log u₀ hu₀_in
  have hu₁_cont : ContinuousOn (u₁.logAt b A) (endStrip N₀) := hcont_log u₁ hu₁_in
  have hux_cont : ContinuousOn (u_x.logAt b A) (endStrip N₀) := hcont_log u_x hux_in
  have hsubR : endStrip R_far ⊆ endStrip N₀ := fun y hy => lt_of_le_of_lt hN_le_R hy
  have hh₁_cont : ContinuousOn h₁ (endStrip R_far) :=
    ((pairEquiv A.n).continuous.comp_continuousOn (hu₀_cont.prod hu₁_cont)).mono hsubR
  have hhx_cont : ContinuousOn h_x (endStrip R_far) :=
    ((pairEquiv A.n).continuous.comp_continuousOn (hu₀_cont.prod hux_cont)).mono hsubR
  have hper_log : ∀ (u : FloerCylinderMap T p q), Function.Periodic (u.logAt b A) (planeDir 0) :=
    fun u y => by
      have e0 : (y + planeDir 0) 0 = y 0 + 1 := by
        show y 0 + (planeDir 0 : PlaneCoord) 0 = y 0 + 1; simp [planeDir]
      have ec : (((y + planeDir 0) 0 : ℝ) : FloerTime) = (y 0 : FloerTime) := by
        rw [e0]; exact AddCircle.coe_add_period 1 (y 0)
      have ho : u.outward b (y + planeDir 0) = u.outward b y := by
        unfold FloerCylinderMap.outward
        have e1 : (y + planeDir 0) 1 = y 1 := by
          show y 1 + (planeDir 0 : PlaneCoord) 1 = y 1; simp [planeDir]
        rw [ec, e1]
      unfold FloerCylinderMap.logAt
      rw [ec, ho]
  have hper_phi : ∀ (u : FloerCylinderMap T p q),
      Function.Periodic (fun y => tailPhi g.transport A
        (y 0, pairEquiv A.n (u₀.logAt b A y, u.logAt b A y))) (planeDir 0) := fun u y => by
    have e0 : (y + planeDir 0) 0 = y 0 + 1 := by
      show y 0 + (planeDir 0 : PlaneCoord) 0 = y 0 + 1; simp [planeDir]
    have ec : (((y + planeDir 0) 0 : ℝ) : FloerTime) = (y 0 : FloerTime) := by
      rw [e0]; exact AddCircle.coe_add_period 1 (y 0)
    dsimp only [tailPhi]
    rw [ec, hper_log u₀ y, hper_log u y]
  have hh₁_inK : ∀ y ∈ endStrip R_far, -1 ≤ y 0 → y 0 ≤ 2 → (y 0, h₁ y) ∈ K := by
    intro y hy ht1 ht2
    refine ⟨⟨ht1, ht2⟩, mem_closedBall_zero_iff.2 ?_⟩
    rw [pi_norm_le_iff_of_nonneg hρ.le]
    intro i
    refine Fin.addCases (fun j => ?_) (fun j => ?_) i
    · simp only [h₁, pairEquiv_apply_castAdd]
      exact (norm_le_pi_norm _ j).trans ((hR₀ R_far hR_ge0 y (le_of_lt hy)).le.trans (by linarith))
    · simp only [h₁, pairEquiv_apply_natAdd]
      exact (norm_le_pi_norm _ j).trans ((hR₁ R_far hR_ge1 y (le_of_lt hy)).le.trans (by linarith))
  have hhx_inK : ∀ y ∈ endStrip R_far, -1 ≤ y 0 → y 0 ≤ 2 → (y 0, h_x y) ∈ K := by
    intro y hy ht1 ht2
    refine ⟨⟨ht1, ht2⟩, mem_closedBall_zero_iff.2 ?_⟩
    have hy2 : y ∈ endStrip (N₀ + 2) := lt_of_le_of_lt hR_ge2 hy
    have hdiff_c0 : ‖u_x.logAt b A y - u₁.logAt b A y‖ ≤ ρ / 2 := by
      have h1 := hc0_bound hδ0 hη (fun z => u_x.logAt b A z - u₁.logAt b A z)
        (fun z => by show u_x.logAt b A (z + planeDir 0) - u₁.logAt b A (z + planeDir 0) = _; rw [hper_log u_x z, hper_log u₁ z])
        (hux_cont.sub hu₁_cont) hxO.2 y hy2
      exact h1.trans hη_le₂
    have hux_norm : ‖u_x.logAt b A y‖ ≤ ρ := by
      have htri : ‖u_x.logAt b A y‖ ≤ ‖u_x.logAt b A y - u₁.logAt b A y‖ + ‖u₁.logAt b A y‖ := by
        simpa using norm_add_le (u_x.logAt b A y - u₁.logAt b A y) (u₁.logAt b A y)
      have hu1_le : ‖u₁.logAt b A y‖ < ρ / 2 := hR₁ R_far hR_ge1 y (le_of_lt hy)
      linarith
    rw [pi_norm_le_iff_of_nonneg hρ.le]
    intro i
    refine Fin.addCases (fun j => ?_) (fun j => ?_) i
    · simp only [h_x, pairEquiv_apply_castAdd]
      exact (norm_le_pi_norm _ j).trans ((hR₀ R_far hR_ge0 y (le_of_lt hy)).le.trans (by linarith))
    · simp only [h_x, pairEquiv_apply_natAdd]
      exact (norm_le_pi_norm _ j).trans hux_norm
  let ζx : PlaneCoord → T.E := fun y =>
    x.1.targetEquiv (floerTransportSection (g.toTrivialization.srcTransport x) ξ y)
  let ζ₁ : PlaneCoord → T.E := fun y =>
    x₁.1.targetEquiv (floerTransportSection (g.toTrivialization.srcTransport x₁) ξ y)
  let q_fn : PlaneCoord → Fin A.n → ℝ :=
    fun y => castTubeExpr u_x b A ζx y - castTubeExpr u₁ b A ζ₁ y
  have hpt : ∀ y ∈ endStrip R_far,
      q_fn y = (tailPhi g.transport A (y 0, h_x y) - tailPhi g.transport A (y 0, h₁ y))
        ((⟨T, p, q, P₀, u₀, k, δ, hs₀⟩ : FloerCylinderInput).tubeExpr b A ξ y) := by
    intro y hy
    have hyN : N₀ ≤ y 1 := le_of_lt (hsubR hy)
    rw [ContinuousLinearMap.sub_apply]
    dsimp only [q_fn, h_x, h₁]
    rw [tail_diff_pointwise hs₀ hw₀ g b A x ξ y (hu₀_in y hyN) (hux_in y hyN),
        tail_diff_pointwise hs₀ hw₀ g b A x₁ ξ y (hu₀_in y hyN) (hu₁_in y hyN)]
  have hres := htm h_x h₁ hhx_tail hh₁_tail le_rfl hdiff_norm hhx_cont hh₁_cont
    hhx_inK hh₁_inK (hper_phi u_x) (hper_phi u₁)
    ((⟨T, p, q, P₀, u₀, k, δ, hs₀⟩ : FloerCylinderInput).tubeExpr b A ξ)
    q_fn (hξ.2.2 b) hpt
  have hle_src : floerTailNorm k δ N₀
      ((⟨T, p, q, P₀, u₀, k, δ, hs₀⟩ : FloerCylinderInput).tubeExpr b A ξ) ≤ c₀.sourceNorm ξ :=
    tail_le_alongNorm (x := x₀.1) (c := c₀) (m := k) b ξ
  exact hres.2.trans (mul_le_mul_of_nonneg_left hle_src hε.le)

end ImplicitAtlas.Impl.Full.XP.Completion.FredholmAnalysis.FloerLinearization.Continuity.Norms.Src
end
