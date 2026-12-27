import Mathlib
import ImplicitAtlas.Impl.Full.XP.Completion.FredholmAnalysis.FloerOperatorFredholm.Approximation.Perturbation.Models.Local
import ImplicitAtlas.Impl.Full.XP.Completion.FredholmAnalysis.FloerModels.Transfer
import ImplicitAtlas.Impl.Full.XP.TerminalAnalysis.RecoveredFredholm.FloerConnectionSection.Model.Bound.FarWeight

/-!
# Weighted tail preservation under complex-linear pullback transport

For a smooth constant-end map `U` pointwise in `τ.dom`, both `τ.along U` and `invAlong τ U`
preserve `FloerModels.alongSet` (periodicity, local `W^{m,2}`, and weighted tails on both ends).
-/

noncomputable section

namespace ImplicitAtlas.Impl.Full.XP.Completion.FredholmAnalysis.FloerOperatorFredholm.Approximation.Perturbation.Models

open MeasureTheory Set Filter Metric ImplicitAtlas.Full.EL ImplicitAtlas.Full.AN
open ImplicitAtlas.Impl.Full.XP.TerminalAnalysis.RecoveredFredholm
open ImplicitAtlas.Impl.Full.XP.TerminalAnalysis.RecoveredFredholm.FloerEndMap.Tube
open ImplicitAtlas.Impl.Full.XP.TerminalAnalysis.RecoveredFredholm.FloerConnectionSection.Model
open ImplicitAtlas.Impl.Full.XP.Completion.FredholmAnalysis.FloerModels
open ImplicitAtlas.Impl.Full.XP.Completion.FredholmAnalysis.FloerThickening.Bridge
  (fromCoords_toCoords toCoords_fromCoords)
open scoped Manifold ContDiff Topology ENNReal

private theorem isFloerTail_mono {n m : ℕ} {δ N₁ N₂ : ℝ} (hN : N₁ ≤ N₂)
    {f : PlaneCoord → Fin n → ℝ} (hf : IsFloerTail m δ N₁ f) :
    IsFloerTail m δ N₂ f := by
  obtain ⟨G, hG, hfin⟩ := hf
  have hsub : endStrip N₂ ⊆ endStrip N₁ := fun y hy => lt_of_le_of_lt hN hy
  have hp : endPeriod N₂ ⊆ endPeriod N₁ := fun y hy => ⟨hy.1, hy.2.1, hN.trans hy.2.2⟩
  refine ⟨G, fun i ab hab => ⟨FloerEndMap.Tube.word_restrict (Seminorm.isOpen_endStrip' N₂)
      (Seminorm.isOpen_endStrip' N₁) hsub _ _ _ (hG i ab hab).1, (hG i ab hab).2.1,
      (hG i ab hab).2.2.mono_measure (Measure.restrict_mono hsub le_rfl)⟩, ?_⟩
  refine lt_of_le_of_lt (Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun ab _ =>
    lintegral_mono_set hp) hfin

private theorem reflectAt_one (b : Bool) (y : PlaneCoord) :
    (reflectAt b y) 1 = if b then y 1 else -(y 1) := by
  cases b with
  | true => rfl
  | false =>
    change y 1 - (2 * y 1) * (planeDir 1 : PlaneCoord) 1 = -(y 1)
    simp [planeDir]
    ring

private theorem reflectAt_zero (b : Bool) (y : PlaneCoord) :
    (reflectAt b y) 0 = y 0 := by
  cases b with
  | true => rfl
  | false =>
    change y 0 - (2 * y 1) * (planeDir 1 : PlaneCoord) 0 = y 0
    simp [planeDir]

private theorem reflectAt_add_dir0 (b : Bool) (y : PlaneCoord) :
    reflectAt b (y + planeDir 0) = reflectAt b y + planeDir 0 := by
  cases b with
  | true => rfl
  | false =>
    have e1 : (y + planeDir 0) 1 = y 1 := by
      show y 1 + (planeDir 0 : PlaneCoord) 1 = y 1
      simp [planeDir]
    simp only [reflectAt, Bool.false_eq_true, if_false, e1]
    abel

private theorem outward_reflect_map {x : FloerOperatorDatum}
    (u : FloerCylinderMap x.raw.target x.raw.p x.raw.q) (b : Bool) (y : PlaneCoord) :
    u.outward true (reflectAt b y) = u.outward b y := by
  cases b with
  | true => rfl
  | false =>
    show u.u (((reflectAt false y) 0 : FloerTime), (reflectAt false y) 1) =
      u.u ((y 0 : FloerTime), -(y 1))
    rw [reflectAt_zero, reflectAt_one]
    rfl

private theorem along_periodic {x : FloerOperatorDatum}
    (τ : FloerPullbackTransport x.raw)
    (U : FloerCylinderMap x.raw.target x.raw.p x.raw.q)
    {g : FloerAlong x.raw} (hg : Function.Periodic g (planeDir 0)) :
    Function.Periodic (τ.along U g) (planeDir 0) := by
  intro y
  have e1 : (y + planeDir 0) 1 = y 1 := by
    show y 1 + (planeDir 0 : PlaneCoord) 1 = y 1
    simp [planeDir]
  have hu : x.raw.liftMap (y + planeDir 0) = x.raw.liftMap y := outward_periodic x.raw.map true y
  have hU : U.outward true (y + planeDir 0) = U.outward true y := outward_periodic U true y
  have key : ∀ (s s' : ℝ) (m₁ m₁' m₂ m₂' : x.raw.target.M) (v v' : x.raw.target.E),
      s = s' → m₁ = m₁' → m₂ = m₂' → v = v' →
      (τ.map s m₁ m₂ v : x.raw.target.E) = τ.map s' m₁' m₂' v' := by
    rintro s _ m₁ _ m₂ _ v _ rfl rfl rfl rfl; rfl
  exact key _ _ _ _ _ _ _ _ e1 hu hU (hg y)

private theorem invAlong_periodic {x : FloerOperatorDatum}
    (τ : FloerPullbackTransport x.raw)
    (U : FloerCylinderMap x.raw.target x.raw.p x.raw.q)
    {g : FloerAlong { x.raw with map := U }} (hg : Function.Periodic g (planeDir 0)) :
    Function.Periodic (invAlong τ U g) (planeDir 0) := by
  intro y
  have e1 : (y + planeDir 0) 1 = y 1 := by
    show y 1 + (planeDir 0 : PlaneCoord) 1 = y 1
    simp [planeDir]
  have hu : x.raw.liftMap (y + planeDir 0) = x.raw.liftMap y := outward_periodic x.raw.map true y
  have hU : U.outward true (y + planeDir 0) = U.outward true y := outward_periodic U true y
  have key : ∀ (s s' : ℝ) (m₁ m₁' m₂ m₂' : x.raw.target.M) (v v' : x.raw.target.E),
      s = s' → m₁ = m₁' → m₂ = m₂' → v = v' →
      (τ.inv s m₁ m₂ v : x.raw.target.E) = τ.inv s' m₁' m₂' v' := by
    rintro s _ m₁ _ m₂ _ v _ rfl rfl rfl rfl; rfl
  exact key _ _ _ _ _ _ _ _ e1 hu hU (hg y)

private theorem tubeExpr_periodic_any {x : FloerOperatorDatum} (b : Bool)
    (B : FloerTube (floerOrbitAt x.raw.p x.raw.q b)) (f : FloerAlong x.raw)
    (hf : Function.Periodic f (planeDir 0)) :
    Function.Periodic (x.raw.tubeExpr b B f) (planeDir 0) := by
  haveI := x.raw.target.σ.manifold
  intro y
  have key : ∀ (t t' : FloerTime) (q q' : x.raw.target.M) (v v' : x.raw.target.E),
      t = t' → q = q' → v = v' →
      (mfderiv x.raw.target.I 𝓘(ℝ, Fin B.n → ℝ) (B.log t) q v : Fin B.n → ℝ) =
        mfderiv x.raw.target.I 𝓘(ℝ, Fin B.n → ℝ) (B.log t') q' v' := by
    rintro t _ q _ v _ rfl rfl rfl; rfl
  have e0 : (y + planeDir 0) 0 = y 0 + 1 := by
    show y 0 + (planeDir 0 : PlaneCoord) 0 = y 0 + 1
    simp [planeDir]
  have ec : (((y + planeDir 0) 0 : ℝ) : FloerTime) = ((y 0 : ℝ) : FloerTime) := by
    rw [e0]; exact AddCircle.coe_add_period 1 (y 0)
  exact key _ _ _ _ _ _ ec (outward_periodic x.raw.map b y)
    (by rw [reflectAt_add_dir0]; exact hf _)

/-- Helper: smoothness of `z ↦ mfderiv (A.log z.1) (A.exp z.1 z.2) ∘ fromCoords p₁ (chart p₁ (A.exp z.1 z.2))`
and its dual `z ↦ toCoords p₁ (A.exp z.1 z.2) ∘ mfderiv (A.exp z.1) z.2`. -/
private theorem contDiffAt_toCoords_comp_exp {X : FloerCylinderInput} {b : Bool}
    (A : FloerTube (floerOrbitAt X.p X.q b)) (p₁ : X.target.M)
    {z₀ : ℝ × (Fin A.n → ℝ)} (hz₀ : z₀.2 ∈ A.dom (z₀.1 : FloerTime))
    (hp₁ : A.exp (z₀.1 : FloerTime) z₀.2 ∈ (X.localChart p₁).source) :
    ContDiffAt ℝ ∞
      (fun z : ℝ × (Fin A.n → ℝ) =>
        ((X.toCoords p₁ (A.exp (z.1 : FloerTime) z.2)).comp
          (mfderiv 𝓘(ℝ, Fin A.n → ℝ) X.target.I (A.exp (z.1 : FloerTime)) z.2) :
          (Fin A.n → ℝ) →L[ℝ] X.target.E))
      z₀ := by
  haveI := X.target.σ.manifold
  haveI := X.target.σ.finite
  haveI : X.target.I.Boundaryless := ⟨X.target.boundaryless⟩
  let D : Set (ℝ × (Fin A.n → ℝ)) :=
    {z | z.2 ∈ A.dom (z.1 : FloerTime)} ∩
      (fun z : ℝ × (Fin A.n → ℝ) => A.exp (z.1 : FloerTime) z.2) ⁻¹' (X.localChart p₁).source
  have hDo : IsOpen D :=
    A.smoothExp.continuousOn.isOpen_inter_preimage A.openDom (isOpen_extChartAt_source p₁)
  have hzD : z₀ ∈ D := ⟨hz₀, hp₁⟩
  let ψ : ℝ × (Fin A.n → ℝ) → X.target.E :=
    fun z => X.localChart p₁ (A.exp (z.1 : FloerTime) z.2)
  have hψ : ContDiffOn ℝ ∞ ψ D := by
    have h1 : ContMDiffOn (𝓘(ℝ, ℝ).prod 𝓘(ℝ, Fin A.n → ℝ)) X.target.I ∞
        (fun z : ℝ × (Fin A.n → ℝ) => A.exp (z.1 : FloerTime) z.2) D :=
      A.smoothExp.mono inter_subset_left
    have h2 : ContMDiffOn (𝓘(ℝ, ℝ).prod 𝓘(ℝ, Fin A.n → ℝ)) 𝓘(ℝ, X.target.E) ∞ ψ D :=
      (contMDiffOn_extChartAt (I := X.target.I) (x := p₁) (n := ∞)).comp h1 fun _ h => by
        simpa [FloerCylinderInput.localChart, extChartAt_source] using h.2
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
  have hexp0 : ContMDiffAt (𝓘(ℝ, ℝ).prod 𝓘(ℝ, Fin A.n → ℝ)) X.target.I ∞
      (fun w : ℝ × (Fin A.n → ℝ) => A.exp (w.1 : FloerTime) w.2) (z.1, z.2) :=
    A.smoothExp.contMDiffAt (A.openDom.mem_nhds hz.1)
  have hexp : ContMDiffAt 𝓘(ℝ, Fin A.n → ℝ) X.target.I ∞ (A.exp (z.1 : FloerTime)) z.2 :=
    hexp0.comp z.2 (contMDiffAt_const.prod_mk contMDiffAt_id)
  have hch : MDifferentiableAt X.target.I 𝓘(ℝ, X.target.E) (X.localChart p₁)
      (A.exp (z.1 : FloerTime) z.2) :=
    mdifferentiableAt_extChartAt (by simpa [FloerCylinderInput.localChart, extChartAt_source] using hz.2)
  have h2 : HasMFDerivAt 𝓘(ℝ, Fin A.n → ℝ) 𝓘(ℝ, X.target.E)
      (fun v => ψ (z.1, v)) z.2
      ((X.toCoords p₁ (A.exp (z.1 : FloerTime) z.2)).comp
        (mfderiv 𝓘(ℝ, Fin A.n → ℝ) X.target.I (A.exp (z.1 : FloerTime)) z.2)) :=
    hch.hasMFDerivAt.comp z.2 (hexp.mdifferentiableAt hone).hasMFDerivAt
  rw [hasMFDerivAt_iff_hasFDerivAt] at h2
  exact h2.unique h1

private theorem contDiffAt_log_comp_fromCoords {X : FloerCylinderInput} {b : Bool}
    (B : FloerTube (floerOrbitAt X.p X.q b)) (p₂ : X.target.M)
    {z₀ : ℝ × X.target.E} (hz₀ : z₀.2 ∈ (X.localChart p₂).target)
    (hB₀ : (X.localChart p₂).symm z₀.2 ∈ B.image (z₀.1 : FloerTime)) :
    ContDiffAt (F := X.target.E →L[ℝ] (Fin B.n → ℝ)) ℝ ∞
      (fun z : ℝ × X.target.E =>
        ((mfderiv X.target.I 𝓘(ℝ, Fin B.n → ℝ) (B.log (z.1 : FloerTime))
          ((X.localChart p₂).symm z.2)).comp (X.fromCoords p₂ z.2) :
          X.target.E →L[ℝ] (Fin B.n → ℝ)))
      z₀ := by
  haveI := X.target.σ.manifold
  haveI := X.target.σ.finite
  haveI : X.target.I.Boundaryless := ⟨X.target.boundaryless⟩
  let D : Set (ℝ × X.target.E) :=
    {z | z.2 ∈ (X.localChart p₂).target} ∩
      (fun z : ℝ × X.target.E => (z.1, (X.localChart p₂).symm z.2)) ⁻¹'
        {w | w.2 ∈ B.image (w.1 : FloerTime)}
  have hDo : IsOpen D :=
    (continuous_fst.continuousOn.prod
      ((continuousOn_extChartAt_symm p₂).comp continuous_snd.continuousOn fun _ h => h)).isOpen_inter_preimage
      ((isOpen_extChartAt_target p₂).preimage continuous_snd) B.openImage
  have hzD : z₀ ∈ D := ⟨hz₀, hB₀⟩
  let ψ : ℝ × X.target.E → Fin B.n → ℝ :=
    fun z => B.log (z.1 : FloerTime) ((X.localChart p₂).symm z.2)
  have hψ : ContDiffOn ℝ ∞ ψ D := by
    have h1 : ContMDiffOn (𝓘(ℝ, ℝ).prod 𝓘(ℝ, X.target.E)) (𝓘(ℝ, ℝ).prod X.target.I) ∞
        (fun z : ℝ × X.target.E => (z.1, (X.localChart p₂).symm z.2)) D :=
      contMDiffOn_fst.prod_mk
        ((contMDiffOn_extChartAt_symm p₂).comp contMDiffOn_snd fun _ h => h.1)
    have h2 : ContMDiffOn (𝓘(ℝ, ℝ).prod 𝓘(ℝ, X.target.E)) 𝓘(ℝ, Fin B.n → ℝ) ∞ ψ D :=
      B.smoothLog.comp h1 fun _ h => h.2
    rw [← modelWithCornersSelf_prod, chartedSpaceSelf_prod] at h2
    exact h2.contDiffOn
  have hDFon : ContDiffOn ℝ ∞
      (fun z : ℝ × X.target.E =>
        (fderiv ℝ ψ z).comp (ContinuousLinearMap.inr ℝ ℝ X.target.E)) D :=
    (hψ.fderiv_of_isOpen hDo (le_of_eq rfl)).clm_comp
      (contDiffOn_const (c := ContinuousLinearMap.inr ℝ ℝ X.target.E))
  have hDF : ContDiffAt ℝ ∞
      (fun z : ℝ × X.target.E =>
        (fderiv ℝ ψ z).comp (ContinuousLinearMap.inr ℝ ℝ X.target.E)) z₀ :=
    hDFon.contDiffAt (hDo.mem_nhds hzD)
  refine hDF.congr_of_eventuallyEq ?_
  filter_upwards [hDo.mem_nhds hzD] with z hz
  have hone : (1 : WithTop ℕ∞) ≤ ((⊤ : ℕ∞) : WithTop ℕ∞) := WithTop.coe_le_coe.2 le_top
  have hψd : HasFDerivAt ψ (fderiv ℝ ψ z) (z.1, z.2) :=
    ((hψ.contDiffAt (hDo.mem_nhds hz)).differentiableAt hone).hasFDerivAt
  have h1 : HasFDerivAt (fun v => ψ (z.1, v))
      ((fderiv ℝ ψ z).comp (ContinuousLinearMap.inr ℝ ℝ X.target.E)) z.2 :=
    hψd.comp z.2 (hasFDerivAt_prod_mk_right (𝕜 := ℝ) z.1 z.2)
  have hsymm : MDifferentiableAt 𝓘(ℝ, X.target.E) X.target.I (X.localChart p₂).symm z.2 :=
    ((contMDiffOn_extChartAt_symm (I := X.target.I) (n := ∞) p₂).contMDiffAt
      ((isOpen_extChartAt_target p₂).mem_nhds hz.1)).mdifferentiableAt hone
  have hlog0 : ContMDiffAt (𝓘(ℝ, ℝ).prod X.target.I) 𝓘(ℝ, Fin B.n → ℝ) ∞
      (fun w : ℝ × X.target.M => B.log (w.1 : FloerTime) w.2) (z.1, (X.localChart p₂).symm z.2) :=
    B.smoothLog.contMDiffAt (B.openImage.mem_nhds hz.2)
  have hlog : ContMDiffAt X.target.I 𝓘(ℝ, Fin B.n → ℝ) ∞ (B.log (z.1 : FloerTime))
      ((X.localChart p₂).symm z.2) :=
    hlog0.comp ((X.localChart p₂).symm z.2) (contMDiffAt_const.prod_mk contMDiffAt_id)
  have h2 : HasMFDerivAt 𝓘(ℝ, X.target.E) 𝓘(ℝ, Fin B.n → ℝ)
      (fun v => ψ (z.1, v)) z.2
      ((mfderiv X.target.I 𝓘(ℝ, Fin B.n → ℝ) (B.log (z.1 : FloerTime))
        ((X.localChart p₂).symm z.2)).comp (X.fromCoords p₂ z.2)) :=
    (hlog.mdifferentiableAt hone).hasMFDerivAt.comp z.2 hsymm.hasMFDerivAt
  rw [hasMFDerivAt_iff_hasFDerivAt] at h2
  exact h2.unique h1

/-- Far-end geometry for both forward and inverse transport along a constant-end map `U`. -/
private theorem farTransportGeometry {x : FloerOperatorDatum}
    (τ : FloerPullbackTransport x.raw)
    (U : FloerCylinderMap x.raw.target x.raw.p x.raw.q)
    (hconst : ∃ R : ℝ, ∀ y : PlaneCoord, R ≤ |y 1| →
      U.outward true y = if 0 ≤ y 1 then x.raw.p.loop (y 0 : FloerTime)
        else x.raw.q.loop (y 0 : FloerTime))
    (c : FloerNormChoice x.raw) (c₀ : FloerNormChoice { x.raw with map := U })
    {m : ℕ} (hmk : m ≤ x.raw.k) (b : Bool) :
    ∃ (R : ℝ) (W K : Set (ℝ × (Fin (c.tube b).n → ℝ)))
      (Φ : ℝ × (Fin (c.tube b).n → ℝ) → (Fin (c.tube b).n → ℝ) →L[ℝ] (Fin (c₀.tube b).n → ℝ))
      (Φinv : ℝ × (Fin (c.tube b).n → ℝ) → (Fin (c₀.tube b).n → ℝ) →L[ℝ] (Fin (c.tube b).n → ℝ)),
      max c.cut c₀.cut ≤ R ∧ IsOpen W ∧ IsCompact K ∧ K ⊆ W ∧
      ContDiffOn ℝ ∞ Φ W ∧ ContDiffOn ℝ ∞ Φinv W ∧
      IsFloerTail m x.raw.δ (max c.cut c₀.cut) (x.raw.map.logAt b (c.tube b)) ∧
      ContinuousOn (x.raw.map.logAt b (c.tube b)) (endStrip R) ∧
      (∀ y ∈ endStrip R, -1 ≤ y 0 → y 0 ≤ 2 →
        (y 0, x.raw.map.logAt b (c.tube b) y) ∈ K) ∧
      Function.Periodic (fun y => Φ (y 0, x.raw.map.logAt b (c.tube b) y)) (planeDir 0) ∧
      Function.Periodic (fun y => Φinv (y 0, x.raw.map.logAt b (c.tube b) y)) (planeDir 0) ∧
      (∀ f : FloerAlong x.raw, ∀ y ∈ endStrip R,
        ({ x.raw with map := U } : FloerCylinderInput).tubeExpr b (c₀.tube b) (τ.along U f) y =
          Φ (y 0, x.raw.map.logAt b (c.tube b) y) (x.raw.tubeExpr b (c.tube b) f y)) ∧
      (∀ g : FloerAlong { x.raw with map := U }, ∀ y ∈ endStrip R,
        x.raw.tubeExpr b (c.tube b) (invAlong τ U g) y =
          Φinv (y 0, x.raw.map.logAt b (c.tube b) y)
            (({ x.raw with map := U } : FloerCylinderInput).tubeExpr b (c₀.tube b) g y)) := by
  let X := x.raw
  let A := c.tube b
  let B := c₀.tube b
  let orb := floerOrbitAt X.p X.q b
  haveI := X.target.σ.manifold
  haveI := X.target.σ.finite
  haveI : X.target.I.Boundaryless := ⟨X.target.boundaryless⟩
  obtain ⟨Rτ, hRτp, hRτn⟩ := τ.stationary
  obtain ⟨RU, hRU⟩ := hconst
  let s_b : ℝ := if b then Rτ else -Rτ
  obtain ⟨A₀, N₀, hN₀, htail₀⟩ := x.weighted.2 b
  obtain ⟨G, hG, hGfin⟩ := FloerEndMap.Tube.tail_transfer X x.weighted.1 b A₀ A
    N₀ c.cut hN₀ htail₀.1 (c.inTube b) htail₀.2
  have hindex : chartMultiIndices m ⊆ chartMultiIndices X.k := fun ab hab => by
    have hmkX : m ≤ X.k := hmk
    simp only [chartMultiIndices, Finset.mem_filter, Finset.mem_product, Finset.mem_range] at hab ⊢
    omega
  have htail_c : IsFloerTail m X.δ c.cut (X.map.logAt b A) := by
    refine ⟨G, fun i ab hab => hG i ab (hindex hab), ?_⟩
    refine lt_of_le_of_lt ?_ hGfin
    exact Finset.sum_le_sum fun i _ =>
      Finset.sum_le_sum_of_subset_of_nonneg hindex fun _ _ _ => zero_le _
  have htail : IsFloerTail m X.δ (max c.cut c₀.cut) (X.map.logAt b A) :=
    isFloerTail_mono (le_max_left _ _) htail_c
  have horb_cont : Continuous (fun t : ℝ => orb.loop (t : FloerTime)) := by
    have h1 : (fun t : ℝ => orb.loop (t : FloerTime)) = fun t : ℝ => B.exp (t : FloerTime) 0 := by
      funext t; exact (B.center _).symm
    rw [h1]
    exact B.smoothExp.continuousOn.comp_continuous (continuous_id.prod_mk continuous_const)
      fun t => B.zero (t : FloerTime)
  let W : Set (ℝ × (Fin A.n → ℝ)) :=
    {z | z.2 ∈ A.dom (z.1 : FloerTime)} ∩
      (fun z : ℝ × (Fin A.n → ℝ) => (A.exp (z.1 : FloerTime) z.2, orb.loop (z.1 : FloerTime))) ⁻¹'
        τ.dom
  have hWo : IsOpen W :=
    (A.smoothExp.continuousOn.prod (horb_cont.comp continuous_fst).continuousOn).isOpen_inter_preimage
      A.openDom τ.isOpen_dom
  let Φ : ℝ × (Fin A.n → ℝ) → (Fin A.n → ℝ) →L[ℝ] (Fin B.n → ℝ) := fun z =>
    (mfderiv X.target.I 𝓘(ℝ, Fin B.n → ℝ) (B.log (z.1 : FloerTime)) (orb.loop (z.1 : FloerTime))).comp
      ((τ.map s_b (A.exp (z.1 : FloerTime) z.2) (orb.loop (z.1 : FloerTime))).comp
        (mfderiv 𝓘(ℝ, Fin A.n → ℝ) X.target.I (A.exp (z.1 : FloerTime)) z.2))
  let Φinv : ℝ × (Fin A.n → ℝ) → (Fin B.n → ℝ) →L[ℝ] (Fin A.n → ℝ) := fun z =>
    (mfderiv X.target.I 𝓘(ℝ, Fin A.n → ℝ) (A.log (z.1 : FloerTime)) (A.exp (z.1 : FloerTime) z.2)).comp
      ((τ.inv s_b (A.exp (z.1 : FloerTime) z.2) (orb.loop (z.1 : FloerTime))).comp
        (mfderiv 𝓘(ℝ, Fin B.n → ℝ) X.target.I (B.exp (z.1 : FloerTime)) 0))
  have hBcenter_img : ∀ t : FloerTime, orb.loop t ∈ B.image t := fun t => by
    have h := (B.log_exp t 0 (B.zero t)).1
    rwa [B.center] at h
  have hΦs : ContDiffOn ℝ ∞ Φ W := by
    intro z₀ hz₀
    refine ContDiffAt.contDiffWithinAt ?_
    set p₁ : X.target.M := A.exp (z₀.1 : FloerTime) z₀.2
    set p₂ : X.target.M := orb.loop (z₀.1 : FloerTime)
    let V : Set (ℝ × (Fin A.n → ℝ)) :=
      W ∩ {z | A.exp (z.1 : FloerTime) z.2 ∈ (X.localChart p₁).source ∧
        orb.loop (z.1 : FloerTime) ∈ (X.localChart p₂).source}
    have hVo : IsOpen V := by
      have h1 : IsOpen (W ∩ (fun z : ℝ × (Fin A.n → ℝ) => A.exp (z.1 : FloerTime) z.2) ⁻¹'
          (X.localChart p₁).source) :=
        (A.smoothExp.continuousOn.mono inter_subset_left).isOpen_inter_preimage hWo
          (isOpen_extChartAt_source p₁)
      have h2 : IsOpen ((fun z : ℝ × (Fin A.n → ℝ) => orb.loop (z.1 : FloerTime)) ⁻¹'
          (X.localChart p₂).source) :=
        (isOpen_extChartAt_source p₂).preimage (horb_cont.comp continuous_fst)
      have hVeq : V = (W ∩ (fun z : ℝ × (Fin A.n → ℝ) => A.exp (z.1 : FloerTime) z.2) ⁻¹'
          (X.localChart p₁).source) ∩
          (fun z : ℝ × (Fin A.n → ℝ) => orb.loop (z.1 : FloerTime)) ⁻¹'
            (X.localChart p₂).source := by
        ext z; simp [V, and_assoc]
      rw [hVeq]; exact h1.inter h2
    have hzV : z₀ ∈ V := ⟨hz₀, mem_extChartAt_source p₁, mem_extChartAt_source p₂⟩
    let e₁ : ℝ × (Fin A.n → ℝ) → X.target.E :=
      fun z => X.localChart p₁ (A.exp (z.1 : FloerTime) z.2)
    let e₂ : ℝ × (Fin A.n → ℝ) → X.target.E :=
      fun z => X.localChart p₂ (orb.loop (z.1 : FloerTime))
    have he₁ : ContDiffAt ℝ ∞ e₁ z₀ := by
      have h1 : ContMDiffOn (𝓘(ℝ, ℝ).prod 𝓘(ℝ, Fin A.n → ℝ)) 𝓘(ℝ, X.target.E) ∞ e₁ V :=
        (contMDiffOn_extChartAt (I := X.target.I) (x := p₁) (n := ∞)).comp
          (A.smoothExp.mono fun _ h => h.1.1) fun _ h => by
            simpa [FloerCylinderInput.localChart, extChartAt_source] using h.2.1
      rw [← modelWithCornersSelf_prod, chartedSpaceSelf_prod] at h1
      exact h1.contDiffOn.contDiffAt (hVo.mem_nhds hzV)
    have he₂ : ContDiffAt ℝ ∞ e₂ z₀ := by
      have h0 : ContMDiffOn (𝓘(ℝ, ℝ).prod 𝓘(ℝ, Fin A.n → ℝ)) X.target.I ∞
          (fun z : ℝ × (Fin A.n → ℝ) => orb.loop (z.1 : FloerTime)) V := by
        have heq : (fun z : ℝ × (Fin A.n → ℝ) => orb.loop (z.1 : FloerTime)) =
            fun z => B.exp (z.1 : FloerTime) 0 := by funext z; exact (B.center _).symm
        rw [heq]
        exact B.smoothExp.comp (contMDiffOn_fst.prod_mk contMDiffOn_const) fun z _ => B.zero _
      have h1 : ContMDiffOn (𝓘(ℝ, ℝ).prod 𝓘(ℝ, Fin A.n → ℝ)) 𝓘(ℝ, X.target.E) ∞ e₂ V :=
        (contMDiffOn_extChartAt (I := X.target.I) (x := p₂) (n := ∞)).comp h0 fun _ h => by
          simpa [FloerCylinderInput.localChart, extChartAt_source] using h.2.2
      rw [← modelWithCornersSelf_prod, chartedSpaceSelf_prod] at h1
      exact h1.contDiffOn.contDiffAt (hVo.mem_nhds hzV)
    have hL₁ := contDiffAt_toCoords_comp_exp A p₁ hz₀.1 (mem_extChartAt_source p₁)
    have hL₂ : ContDiffAt ℝ ∞
        (fun z : ℝ × (Fin A.n → ℝ) =>
          ((X.toCoords p₂ ((X.localChart p₂).symm (e₂ z))).comp
            ((τ.map s_b ((X.localChart p₁).symm (e₁ z)) ((X.localChart p₂).symm (e₂ z))).comp
              (X.fromCoords p₁ (e₁ z))))) z₀ := by
      have hDopen : IsOpen {q : ℝ × X.target.E × X.target.E |
          q.2.1 ∈ (X.localChart p₁).target ∧ q.2.2 ∈ (X.localChart p₂).target ∧
          ((X.localChart p₁).symm q.2.1, (X.localChart p₂).symm q.2.2) ∈ τ.dom} := by
        have h1 : IsOpen {q : ℝ × X.target.E × X.target.E |
            q.2.1 ∈ (X.localChart p₁).target ∧ q.2.2 ∈ (X.localChart p₂).target} :=
          ((isOpen_extChartAt_target p₁).preimage (continuous_fst.comp continuous_snd)).inter
            ((isOpen_extChartAt_target p₂).preimage (continuous_snd.comp continuous_snd))
        have hcont : ContinuousOn (fun q : ℝ × X.target.E × X.target.E =>
            ((X.localChart p₁).symm q.2.1, (X.localChart p₂).symm q.2.2))
            {q | q.2.1 ∈ (X.localChart p₁).target ∧ q.2.2 ∈ (X.localChart p₂).target} :=
          ((continuousOn_extChartAt_symm p₁).comp
            (continuous_fst.comp continuous_snd).continuousOn fun _ h => h.1).prod
          ((continuousOn_extChartAt_symm p₂).comp
            (continuous_snd.comp continuous_snd).continuousOn fun _ h => h.2)
        have hEq : {q : ℝ × X.target.E × X.target.E |
            q.2.1 ∈ (X.localChart p₁).target ∧ q.2.2 ∈ (X.localChart p₂).target ∧
            ((X.localChart p₁).symm q.2.1, (X.localChart p₂).symm q.2.2) ∈ τ.dom} =
            {q | q.2.1 ∈ (X.localChart p₁).target ∧ q.2.2 ∈ (X.localChart p₂).target} ∩
            (fun q : ℝ × X.target.E × X.target.E =>
              ((X.localChart p₁).symm q.2.1, (X.localChart p₂).symm q.2.2)) ⁻¹' τ.dom := by
          ext q; simp [and_assoc]
        rw [hEq]; exact hcont.isOpen_inter_preimage h1 τ.isOpen_dom
      have hq₀ : (s_b, e₁ z₀, e₂ z₀) ∈ {q : ℝ × X.target.E × X.target.E |
          q.2.1 ∈ (X.localChart p₁).target ∧ q.2.2 ∈ (X.localChart p₂).target ∧
          ((X.localChart p₁).symm q.2.1, (X.localChart p₂).symm q.2.2) ∈ τ.dom} := by
        refine ⟨(X.localChart p₁).map_source (mem_extChartAt_source p₁),
          (X.localChart p₂).map_source (mem_extChartAt_source p₂), ?_⟩
        show ((X.localChart p₁).symm (X.localChart p₁ p₁),
          (X.localChart p₂).symm (X.localChart p₂ p₂)) ∈ τ.dom
        rw [(X.localChart p₁).left_inv (mem_extChartAt_source p₁),
          (X.localChart p₂).left_inv (mem_extChartAt_source p₂)]
        exact hz₀.2
      exact ((τ.smooth_map p₁ p₂).contDiffAt (hDopen.mem_nhds hq₀)).comp z₀
        (contDiffAt_const.prod (he₁.prod he₂))
    have hL₃ : ContDiffAt (F := X.target.E →L[ℝ] (Fin B.n → ℝ)) ℝ ∞
        (fun z : ℝ × (Fin A.n → ℝ) =>
          ((mfderiv X.target.I 𝓘(ℝ, Fin B.n → ℝ) (B.log (z.1 : FloerTime))
            ((X.localChart p₂).symm (e₂ z))).comp (X.fromCoords p₂ (e₂ z)) :
            X.target.E →L[ℝ] (Fin B.n → ℝ))) z₀ := by
      have hB₀ : (X.localChart p₂).symm (e₂ z₀) ∈ B.image (z₀.1 : FloerTime) := by
        show (X.localChart p₂).symm (X.localChart p₂ p₂) ∈ B.image (z₀.1 : FloerTime)
        rw [(X.localChart p₂).left_inv (mem_extChartAt_source p₂)]
        exact hBcenter_img _
      exact (contDiffAt_log_comp_fromCoords B p₂
        ((X.localChart p₂).map_source (mem_extChartAt_source p₂)) hB₀).comp z₀
        (contDiffAt_fst.prod he₂)
    refine (hL₃.clm_comp (hL₂.clm_comp hL₁)).congr_of_eventuallyEq ?_
    filter_upwards [hVo.mem_nhds hzV] with z hz
    ext1 v
    change (mfderiv X.target.I 𝓘(ℝ, Fin B.n → ℝ) (B.log (z.1 : FloerTime)) (orb.loop (z.1 : FloerTime)))
        (τ.map s_b (A.exp (z.1 : FloerTime) z.2) (orb.loop (z.1 : FloerTime))
          (mfderiv 𝓘(ℝ, Fin A.n → ℝ) X.target.I (A.exp (z.1 : FloerTime)) z.2 v)) =
      (mfderiv X.target.I 𝓘(ℝ, Fin B.n → ℝ) (B.log (z.1 : FloerTime)) ((X.localChart p₂).symm (e₂ z)))
        (X.fromCoords p₂ (e₂ z)
          (X.toCoords p₂ ((X.localChart p₂).symm (e₂ z))
            (τ.map s_b ((X.localChart p₁).symm (e₁ z)) ((X.localChart p₂).symm (e₂ z))
              (X.fromCoords p₁ (e₁ z)
                (X.toCoords p₁ (A.exp (z.1 : FloerTime) z.2)
                  (mfderiv 𝓘(ℝ, Fin A.n → ℝ) X.target.I (A.exp (z.1 : FloerTime)) z.2 v))))))
    have h1 := hz.2.1
    have h2 := hz.2.2
    have hl1 : (X.localChart p₁).symm (e₁ z) = A.exp (z.1 : FloerTime) z.2 :=
      (X.localChart p₁).left_inv h1
    have hl2 : (X.localChart p₂).symm (e₂ z) = orb.loop (z.1 : FloerTime) :=
      (X.localChart p₂).left_inv h2
    rw [hl1, hl2]
    dsimp only [e₁, e₂, FloerCylinderInput.localChart]
    have hfc1 := fun w => fromCoords_toCoords X p₁ (A.exp (z.1 : FloerTime) z.2) h1 w
    have hfc2 := fun w => fromCoords_toCoords X p₂ (orb.loop (z.1 : FloerTime)) h2 w
    exact congrArg _ ((congrArg _ (hfc1 _).symm).trans (hfc2 _).symm)
  have hΦinvs : ContDiffOn ℝ ∞ Φinv W := by
    intro z₀ hz₀
    refine ContDiffAt.contDiffWithinAt ?_
    set p₁ : X.target.M := A.exp (z₀.1 : FloerTime) z₀.2
    set p₂ : X.target.M := orb.loop (z₀.1 : FloerTime)
    let V : Set (ℝ × (Fin A.n → ℝ)) :=
      W ∩ {z | A.exp (z.1 : FloerTime) z.2 ∈ (X.localChart p₁).source ∧
        orb.loop (z.1 : FloerTime) ∈ (X.localChart p₂).source}
    have hVo : IsOpen V := by
      have h1 : IsOpen (W ∩ (fun z : ℝ × (Fin A.n → ℝ) => A.exp (z.1 : FloerTime) z.2) ⁻¹'
          (X.localChart p₁).source) :=
        (A.smoothExp.continuousOn.mono inter_subset_left).isOpen_inter_preimage hWo
          (isOpen_extChartAt_source p₁)
      have h2 : IsOpen ((fun z : ℝ × (Fin A.n → ℝ) => orb.loop (z.1 : FloerTime)) ⁻¹'
          (X.localChart p₂).source) :=
        (isOpen_extChartAt_source p₂).preimage (horb_cont.comp continuous_fst)
      have hVeq : V = (W ∩ (fun z : ℝ × (Fin A.n → ℝ) => A.exp (z.1 : FloerTime) z.2) ⁻¹'
          (X.localChart p₁).source) ∩
          (fun z : ℝ × (Fin A.n → ℝ) => orb.loop (z.1 : FloerTime)) ⁻¹'
            (X.localChart p₂).source := by
        ext z; simp [V, and_assoc]
      rw [hVeq]; exact h1.inter h2
    have hzV : z₀ ∈ V := ⟨hz₀, mem_extChartAt_source p₁, mem_extChartAt_source p₂⟩
    let e₁ : ℝ × (Fin A.n → ℝ) → X.target.E :=
      fun z => X.localChart p₁ (A.exp (z.1 : FloerTime) z.2)
    let e₂ : ℝ × (Fin A.n → ℝ) → X.target.E :=
      fun z => X.localChart p₂ (orb.loop (z.1 : FloerTime))
    have he₁ : ContDiffAt ℝ ∞ e₁ z₀ := by
      have h1 : ContMDiffOn (𝓘(ℝ, ℝ).prod 𝓘(ℝ, Fin A.n → ℝ)) 𝓘(ℝ, X.target.E) ∞ e₁ V :=
        (contMDiffOn_extChartAt (I := X.target.I) (x := p₁) (n := ∞)).comp
          (A.smoothExp.mono fun _ h => h.1.1) fun _ h => by
            simpa [FloerCylinderInput.localChart, extChartAt_source] using h.2.1
      rw [← modelWithCornersSelf_prod, chartedSpaceSelf_prod] at h1
      exact h1.contDiffOn.contDiffAt (hVo.mem_nhds hzV)
    have he₂ : ContDiffAt ℝ ∞ e₂ z₀ := by
      have h0 : ContMDiffOn (𝓘(ℝ, ℝ).prod 𝓘(ℝ, Fin A.n → ℝ)) X.target.I ∞
          (fun z : ℝ × (Fin A.n → ℝ) => orb.loop (z.1 : FloerTime)) V := by
        have heq : (fun z : ℝ × (Fin A.n → ℝ) => orb.loop (z.1 : FloerTime)) =
            fun z => B.exp (z.1 : FloerTime) 0 := by funext z; exact (B.center _).symm
        rw [heq]
        exact B.smoothExp.comp (contMDiffOn_fst.prod_mk contMDiffOn_const) fun z _ => B.zero _
      have h1 : ContMDiffOn (𝓘(ℝ, ℝ).prod 𝓘(ℝ, Fin A.n → ℝ)) 𝓘(ℝ, X.target.E) ∞ e₂ V :=
        (contMDiffOn_extChartAt (I := X.target.I) (x := p₂) (n := ∞)).comp h0 fun _ h => by
          simpa [FloerCylinderInput.localChart, extChartAt_source] using h.2.2
      rw [← modelWithCornersSelf_prod, chartedSpaceSelf_prod] at h1
      exact h1.contDiffOn.contDiffAt (hVo.mem_nhds hzV)
    have hL₁ : ContDiffAt (F := (Fin B.n → ℝ) →L[ℝ] X.target.E) ℝ ∞
        (fun z : ℝ × (Fin A.n → ℝ) =>
          ((X.toCoords p₂ (B.exp (z.1 : FloerTime) 0)).comp
            (mfderiv 𝓘(ℝ, Fin B.n → ℝ) X.target.I (B.exp (z.1 : FloerTime)) 0) :
            (Fin B.n → ℝ) →L[ℝ] X.target.E)) z₀ := by
      have hp₂' : B.exp (z₀.1 : FloerTime) 0 ∈ (X.localChart p₂).source := by
        rw [B.center]; exact mem_extChartAt_source p₂
      exact (contDiffAt_toCoords_comp_exp B p₂ (B.zero _) hp₂').comp z₀
        (contDiffAt_fst.prod contDiffAt_const)
    have hL₂ : ContDiffAt ℝ ∞
        (fun z : ℝ × (Fin A.n → ℝ) =>
          ((X.toCoords p₁ ((X.localChart p₁).symm (e₁ z))).comp
            ((τ.inv s_b ((X.localChart p₁).symm (e₁ z)) ((X.localChart p₂).symm (e₂ z))).comp
              (X.fromCoords p₂ (e₂ z))))) z₀ := by
      have hDopen : IsOpen {q : ℝ × X.target.E × X.target.E |
          q.2.1 ∈ (X.localChart p₁).target ∧ q.2.2 ∈ (X.localChart p₂).target ∧
          ((X.localChart p₁).symm q.2.1, (X.localChart p₂).symm q.2.2) ∈ τ.dom} := by
        have h1 : IsOpen {q : ℝ × X.target.E × X.target.E |
            q.2.1 ∈ (X.localChart p₁).target ∧ q.2.2 ∈ (X.localChart p₂).target} :=
          ((isOpen_extChartAt_target p₁).preimage (continuous_fst.comp continuous_snd)).inter
            ((isOpen_extChartAt_target p₂).preimage (continuous_snd.comp continuous_snd))
        have hcont : ContinuousOn (fun q : ℝ × X.target.E × X.target.E =>
            ((X.localChart p₁).symm q.2.1, (X.localChart p₂).symm q.2.2))
            {q | q.2.1 ∈ (X.localChart p₁).target ∧ q.2.2 ∈ (X.localChart p₂).target} :=
          ((continuousOn_extChartAt_symm p₁).comp
            (continuous_fst.comp continuous_snd).continuousOn fun _ h => h.1).prod
          ((continuousOn_extChartAt_symm p₂).comp
            (continuous_snd.comp continuous_snd).continuousOn fun _ h => h.2)
        have hEq : {q : ℝ × X.target.E × X.target.E |
            q.2.1 ∈ (X.localChart p₁).target ∧ q.2.2 ∈ (X.localChart p₂).target ∧
            ((X.localChart p₁).symm q.2.1, (X.localChart p₂).symm q.2.2) ∈ τ.dom} =
            {q | q.2.1 ∈ (X.localChart p₁).target ∧ q.2.2 ∈ (X.localChart p₂).target} ∩
            (fun q : ℝ × X.target.E × X.target.E =>
              ((X.localChart p₁).symm q.2.1, (X.localChart p₂).symm q.2.2)) ⁻¹' τ.dom := by
          ext q; simp [and_assoc]
        rw [hEq]; exact hcont.isOpen_inter_preimage h1 τ.isOpen_dom
      have hq₀ : (s_b, e₁ z₀, e₂ z₀) ∈ {q : ℝ × X.target.E × X.target.E |
          q.2.1 ∈ (X.localChart p₁).target ∧ q.2.2 ∈ (X.localChart p₂).target ∧
          ((X.localChart p₁).symm q.2.1, (X.localChart p₂).symm q.2.2) ∈ τ.dom} := by
        refine ⟨(X.localChart p₁).map_source (mem_extChartAt_source p₁),
          (X.localChart p₂).map_source (mem_extChartAt_source p₂), ?_⟩
        show ((X.localChart p₁).symm (X.localChart p₁ p₁),
          (X.localChart p₂).symm (X.localChart p₂ p₂)) ∈ τ.dom
        rw [(X.localChart p₁).left_inv (mem_extChartAt_source p₁),
          (X.localChart p₂).left_inv (mem_extChartAt_source p₂)]
        exact hz₀.2
      exact ((τ.smooth_inv p₁ p₂).contDiffAt (hDopen.mem_nhds hq₀)).comp z₀
        (contDiffAt_const.prod (he₁.prod he₂))
    have hA₀ : (X.localChart p₁).symm (e₁ z₀) ∈ A.image (z₀.1 : FloerTime) := by
      show (X.localChart p₁).symm (X.localChart p₁ p₁) ∈ A.image (z₀.1 : FloerTime)
      rw [(X.localChart p₁).left_inv (mem_extChartAt_source p₁)]
      exact (A.log_exp _ _ hz₀.1).1
    have hL₃ := (contDiffAt_log_comp_fromCoords A p₁
      ((X.localChart p₁).map_source (mem_extChartAt_source p₁)) hA₀).comp z₀
      (contDiffAt_fst.prod he₁)
    refine (hL₃.clm_comp (hL₂.clm_comp hL₁)).congr_of_eventuallyEq ?_
    filter_upwards [hVo.mem_nhds hzV] with z hz
    ext1 v
    change (mfderiv X.target.I 𝓘(ℝ, Fin A.n → ℝ) (A.log (z.1 : FloerTime)) (A.exp (z.1 : FloerTime) z.2))
        (τ.inv s_b (A.exp (z.1 : FloerTime) z.2) (orb.loop (z.1 : FloerTime))
          (mfderiv 𝓘(ℝ, Fin B.n → ℝ) X.target.I (B.exp (z.1 : FloerTime)) 0 v)) =
      (mfderiv X.target.I 𝓘(ℝ, Fin A.n → ℝ) (A.log (z.1 : FloerTime)) ((X.localChart p₁).symm (e₁ z)))
        (X.fromCoords p₁ (e₁ z)
          (X.toCoords p₁ ((X.localChart p₁).symm (e₁ z))
            (τ.inv s_b ((X.localChart p₁).symm (e₁ z)) ((X.localChart p₂).symm (e₂ z))
              (X.fromCoords p₂ (e₂ z)
                (X.toCoords p₂ (B.exp (z.1 : FloerTime) 0)
                  (mfderiv 𝓘(ℝ, Fin B.n → ℝ) X.target.I (B.exp (z.1 : FloerTime)) 0 v))))))
    have h1 := hz.2.1
    have h2 := hz.2.2
    have hl1 : (X.localChart p₁).symm (e₁ z) = A.exp (z.1 : FloerTime) z.2 :=
      (X.localChart p₁).left_inv h1
    have hl2 : (X.localChart p₂).symm (e₂ z) = orb.loop (z.1 : FloerTime) :=
      (X.localChart p₂).left_inv h2
    have hbc : B.exp (z.1 : FloerTime) 0 = orb.loop (z.1 : FloerTime) := B.center _
    rw [hbc, hl1, hl2]
    dsimp only [e₁, e₂, FloerCylinderInput.localChart]
    have hfc1 := fun w => fromCoords_toCoords X p₁ (A.exp (z.1 : FloerTime) z.2) h1 w
    have hfc2 := fun w => fromCoords_toCoords X p₂ (orb.loop (z.1 : FloerTime)) h2 w
    exact congrArg _ ((congrArg _ (hfc2 _).symm).trans (hfc1 _).symm)
  have hW0 : Icc (-1 : ℝ) 2 ×ˢ {(0 : Fin A.n → ℝ)} ⊆ W := by
    rintro ⟨t, v⟩ ⟨_, hv⟩
    rw [mem_singleton_iff] at hv; subst hv
    refine ⟨A.zero _, ?_⟩
    show (A.exp (t : FloerTime) 0, orb.loop (t : FloerTime)) ∈ τ.dom
    rw [A.center]
    exact τ.diag_mem _
  obtain ⟨ρ, hρ, hthick⟩ :=
    (isCompact_Icc.prod isCompact_singleton).exists_cthickening_subset_open hWo hW0
  let K : Set (ℝ × (Fin A.n → ℝ)) := Icc (-1 : ℝ) 2 ×ˢ Metric.closedBall 0 ρ
  have hKc : IsCompact K := isCompact_Icc.prod (isCompact_closedBall _ _)
  have hKW : K ⊆ W := by
    rintro ⟨t, v⟩ ⟨ht, hv⟩
    refine hthick (Metric.mem_cthickening_of_dist_le (t, v) (t, 0) ρ _ ⟨ht, rfl⟩ ?_)
    rw [Prod.dist_eq]
    exact max_le (by simpa using hρ.le) (by simpa using mem_closedBall_zero_iff.1 hv)
  obtain ⟨R₀, hR₀⟩ := eventually_atTop.1 (FloerEndMap.Tube.logAt_small X b A hρ)
  let R : ℝ := max (max (max c.cut c₀.cut) R₀) (max (max Rτ RU) 0)
  have hRN : max c.cut c₀.cut ≤ R := (le_max_left _ _).trans (le_max_left _ _)
  have hcR : c.cut ≤ R := (le_max_left _ _).trans hRN
  have hRR₀ : R₀ ≤ R := (le_max_right _ _).trans (le_max_left _ _)
  have hRRτ : Rτ ≤ R := (le_max_left _ _).trans ((le_max_left _ _).trans (le_max_right _ _))
  have hRRU : RU ≤ R := (le_max_right _ _).trans ((le_max_left _ _).trans (le_max_right _ _))
  have hR0 : 0 ≤ R := (le_max_right _ _).trans (le_max_right _ _)
  have hUorb : ∀ y ∈ endStrip R, U.outward b y = orb.loop (y 0 : FloerTime) := by
    intro y hy
    have hy1 : R < y 1 := hy
    have hypos : 0 < y 1 := lt_of_le_of_lt hR0 hy1
    rw [← outward_reflect_map U b y]
    have hge : RU ≤ |(reflectAt b y) 1| := by
      rw [reflectAt_one]
      cases b
      · simp [abs_neg, abs_of_pos hypos]; linarith
      · simp [abs_of_pos hypos]; linarith
    have heq := hRU (reflectAt b y) hge
    rw [reflectAt_zero, reflectAt_one] at heq
    cases b
    · have hn : ¬ (0 ≤ -(y 1)) := by linarith
      simpa [orb, floerOrbitAt, hn] using heq
    · have hp : 0 ≤ y 1 := hypos.le
      simpa [orb, floerOrbitAt, hp] using heq
  have hτstat : ∀ y ∈ endStrip R,
      τ.map ((reflectAt b y) 1) = τ.map s_b ∧ τ.inv ((reflectAt b y) 1) = τ.inv s_b := by
    intro y hy
    have hy1 : R < y 1 := hy
    rw [reflectAt_one]
    cases b
    · exact hRτn (-(y 1)) (by linarith)
    · exact hRτp (y 1) (by linarith)
  have hone : (1 : WithTop ℕ∞) ≤ ((⊤ : ℕ∞) : WithTop ℕ∞) := WithTop.coe_le_coe.2 le_top
  refine ⟨R, W, K, Φ, Φinv, hRN, hWo, hKc, hKW, hΦs, hΦinvs, htail, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact A.smoothLog.continuousOn.comp
      (FloerEndMap.Tube.cont0.prod_mk (FloerEndMap.Tube.outward_cont X.map b)).continuousOn
      fun y hy => c.inTube b y (hcR.trans (le_of_lt hy))
  · intro y hy ht ht'
    exact ⟨⟨ht, ht'⟩, mem_closedBall_zero_iff.2 ((hR₀ R hRR₀ y (le_of_lt hy)).le)⟩
  · intro y
    have e0 : (y + planeDir 0) 0 = y 0 + 1 := by
      show y 0 + (planeDir 0 : PlaneCoord) 0 = y 0 + 1; simp [planeDir]
    have hlog : X.map.logAt b A (y + planeDir 0) = X.map.logAt b A y :=
      funext fun i => FloerEndMap.Tube.logAt_periodic X b A i y
    have ec : (((y + planeDir 0) 0 : ℝ) : FloerTime) = (y 0 : FloerTime) := by
      rw [e0]; exact AddCircle.coe_add_period 1 (y 0)
    dsimp only [Φ]
    rw [hlog, ec]
  · intro y
    have e0 : (y + planeDir 0) 0 = y 0 + 1 := by
      show y 0 + (planeDir 0 : PlaneCoord) 0 = y 0 + 1; simp [planeDir]
    have hlog : X.map.logAt b A (y + planeDir 0) = X.map.logAt b A y :=
      funext fun i => FloerEndMap.Tube.logAt_periodic X b A i y
    have ec : (((y + planeDir 0) 0 : ℝ) : FloerTime) = (y 0 : FloerTime) := by
      rw [e0]; exact AddCircle.coe_add_period 1 (y 0)
    dsimp only [Φinv]
    rw [hlog, ec]
  · intro f y hy
    let t : FloerTime := (y 0 : FloerTime)
    let u := X.map.outward b y
    have huA : u ∈ A.image t := c.inTube b y (hcR.trans (le_of_lt hy))
    have hAl := A.exp_log t u huA
    have hAopen : IsOpen (A.image t) := A.openImage.preimage (continuous_const.prod_mk continuous_id)
    have hlogd : ContMDiffAt X.target.I 𝓘(ℝ, Fin A.n → ℝ) ∞ (A.log t) u :=
      (A.smoothLog.contMDiffAt (A.openImage.mem_nhds huA)).comp u
        (contMDiffAt_const.prod_mk contMDiffAt_id)
    have hexpd : ContMDiffAt 𝓘(ℝ, Fin A.n → ℝ) X.target.I ∞ (A.exp t) (A.log t u) :=
      (A.smoothExp.contMDiffAt (A.openDom.mem_nhds hAl.1)).comp _
        (contMDiffAt_const.prod_mk contMDiffAt_id)
    have hid : (A.exp t ∘ A.log t) =ᶠ[𝓝 u] id := by
      filter_upwards [hAopen.mem_nhds huA] with w hw
      exact (A.exp_log t w hw).2
    have hD := hid.mfderiv_eq (I := X.target.I) (I' := X.target.I)
    rw [mfderiv_comp u (hexpd.mdifferentiableAt hone) (hlogd.mdifferentiableAt hone),
      mfderiv_id] at hD
    have hinv : mfderiv 𝓘(ℝ, Fin A.n → ℝ) X.target.I (A.exp t) (A.log t u)
        (mfderiv X.target.I 𝓘(ℝ, Fin A.n → ℝ) (A.log t) u (f (reflectAt b y))) =
        f (reflectAt b y) := DFunLike.congr_fun hD (f (reflectAt b y))
    have hstat := (hτstat y hy).1
    have hUo := hUorb y hy
    have hlu : X.liftMap (reflectAt b y) = u := outward_reflect_map X.map b y
    have hlU : U.outward true (reflectAt b y) = orb.loop t := by
      rw [outward_reflect_map U b y]; exact hUo
    show mfderiv X.target.I 𝓘(ℝ, Fin B.n → ℝ) (B.log t) (U.outward b y)
        (τ.map ((reflectAt b y) 1) (X.liftMap (reflectAt b y)) (U.outward true (reflectAt b y))
          (f (reflectAt b y))) =
      mfderiv X.target.I 𝓘(ℝ, Fin B.n → ℝ) (B.log t) (orb.loop t)
        (τ.map s_b (A.exp t (A.log t u)) (orb.loop t)
          (mfderiv 𝓘(ℝ, Fin A.n → ℝ) X.target.I (A.exp t) (A.log t u)
            (mfderiv X.target.I 𝓘(ℝ, Fin A.n → ℝ) (A.log t) u (f (reflectAt b y)))))
    rw [hUo, hstat, hlu, hlU, hAl.2]
    exact congrArg (fun v => mfderiv X.target.I 𝓘(ℝ, Fin B.n → ℝ) (B.log t) (orb.loop t)
      (τ.map s_b u (orb.loop t) v)) hinv.symm
  · intro g y hy
    let t : FloerTime := (y 0 : FloerTime)
    let u := X.map.outward b y
    have huA : u ∈ A.image t := c.inTube b y (hcR.trans (le_of_lt hy))
    have hAl := A.exp_log t u huA
    have hBo : orb.loop t ∈ B.image t := hBcenter_img t
    have hBopen : IsOpen (B.image t) := B.openImage.preimage (continuous_const.prod_mk continuous_id)
    have hlogd : ContMDiffAt X.target.I 𝓘(ℝ, Fin B.n → ℝ) ∞ (B.log t) (orb.loop t) :=
      (B.smoothLog.contMDiffAt (B.openImage.mem_nhds hBo)).comp _
        (contMDiffAt_const.prod_mk contMDiffAt_id)
    have hexpd : ContMDiffAt 𝓘(ℝ, Fin B.n → ℝ) X.target.I ∞ (B.exp t) 0 :=
      (B.smoothExp.contMDiffAt (B.openDom.mem_nhds (B.zero t))).comp _
        (contMDiffAt_const.prod_mk contMDiffAt_id)
    have hlog0 : B.log t (orb.loop t) = 0 := by
      have h := (B.log_exp t 0 (B.zero t)).2
      rwa [B.center] at h
    have hid : (B.exp t ∘ B.log t) =ᶠ[𝓝 (orb.loop t)] id := by
      filter_upwards [hBopen.mem_nhds hBo] with w hw
      exact (B.exp_log t w hw).2
    have hD := hid.mfderiv_eq (I := X.target.I) (I' := X.target.I)
    rw [mfderiv_comp (orb.loop t) (by rw [hlog0]; exact hexpd.mdifferentiableAt hone)
      (hlogd.mdifferentiableAt hone), hlog0, mfderiv_id] at hD
    have hinv : mfderiv 𝓘(ℝ, Fin B.n → ℝ) X.target.I (B.exp t) 0
        (mfderiv X.target.I 𝓘(ℝ, Fin B.n → ℝ) (B.log t) (orb.loop t) (g (reflectAt b y))) =
        g (reflectAt b y) := DFunLike.congr_fun hD (g (reflectAt b y))
    have hstat := (hτstat y hy).2
    have hUo := hUorb y hy
    have hlu : X.liftMap (reflectAt b y) = u := outward_reflect_map X.map b y
    have hlU : U.outward true (reflectAt b y) = orb.loop t := by
      rw [outward_reflect_map U b y]; exact hUo
    show mfderiv X.target.I 𝓘(ℝ, Fin A.n → ℝ) (A.log t) u
        (τ.inv ((reflectAt b y) 1) (X.liftMap (reflectAt b y)) (U.outward true (reflectAt b y))
          (g (reflectAt b y))) =
      mfderiv X.target.I 𝓘(ℝ, Fin A.n → ℝ) (A.log t) (A.exp t (A.log t u))
        (τ.inv s_b (A.exp t (A.log t u)) (orb.loop t)
          (mfderiv 𝓘(ℝ, Fin B.n → ℝ) X.target.I (B.exp t) 0
            (mfderiv X.target.I 𝓘(ℝ, Fin B.n → ℝ) (B.log t) (U.outward b y) (g (reflectAt b y)))))
    rw [hUo, hstat, hlu, hlU, hAl.2]
    exact congrArg (fun v => mfderiv X.target.I 𝓘(ℝ, Fin A.n → ℝ) (A.log t) u
      (τ.inv s_b u (orb.loop t) v)) hinv.symm

/-- Forward transport `τ.along U` maps `alongSet x c m` into `alongSet x₀ c₀ m`. -/
theorem alongSet_along {x : FloerOperatorDatum}
    (τ : FloerPullbackTransport x.raw)
    (U : FloerCylinderMap x.raw.target x.raw.p x.raw.q)
    (hU : U.weighted x.raw.k x.raw.δ)
    (hconst : ∃ R : ℝ, ∀ y : PlaneCoord, R ≤ |y 1| →
      U.outward true y = if 0 ≤ y 1 then x.raw.p.loop (y 0 : FloerTime)
        else x.raw.q.loop (y 0 : FloerTime))
    (hdom : ∀ y : PlaneCoord, (x.raw.liftMap y, U.outward true y) ∈ τ.dom)
    (c : FloerNormChoice x.raw) (c₀ : FloerNormChoice { x.raw with map := U })
    {m : ℕ} (hm : 4 ≤ m) (hmk : m ≤ x.raw.k)
    {ξ : FloerAlong x.raw} (hξ : ξ ∈ alongSet x c m) :
    τ.along U ξ ∈ alongSet ⟨{ x.raw with map := U }, hU⟩ c₀ m := by
  let x₀ : FloerOperatorDatum := ⟨{ x.raw with map := U }, hU⟩
  set g : FloerAlong x.raw := fun y => ξ (y + (-⌊y 0⌋ : ℤ) • planeDir 0) with hg
  have hgf : ∀ᵐ y : PlaneCoord, g y = ξ y := by
    have h : ∀ᵐ y : PlaneCoord, ∀ n : ℤ, ξ (y + n • planeDir 0) = ξ y :=
      ae_all_iff.2 fun n => Bound.Compact.Core.Shift.periodicAE_zsmul hξ.1 n
    filter_upwards [h] with y hy
    exact hy _
  have hgp : Function.Periodic g (planeDir 0) := by
    intro y
    have e0 : (y + planeDir 0) 0 = y 0 + 1 := by
      show y 0 + (planeDir 0 : PlaneCoord) 0 = y 0 + 1; simp [planeDir]
    show ξ (y + planeDir 0 + (-⌊(y + planeDir 0) 0⌋ : ℤ) • planeDir 0) =
      ξ (y + (-⌊y 0⌋ : ℤ) • planeDir 0)
    rw [e0, Int.floor_add_one]
    congr 1; rw [neg_add, add_zsmul, neg_one_zsmul]; abel
  have hgS := (alongSet_congr hξ hgf).1
  have hae : ∀ᵐ y : PlaneCoord, τ.along U g y = τ.along U ξ y := by
    filter_upwards [hgf] with y hy
    show τ.map (y 1) (x.raw.liftMap y) (U.outward true y) (g y) =
      τ.map (y 1) (x.raw.liftMap y) (U.outward true y) (ξ y)
    rw [hy]
  suffices h : τ.along U g ∈ alongSet x₀ c₀ m from
    (alongSet_congr (x := x₀) h (hae.mono fun _ hy => hy.symm)).1
  have hloc : x₀.raw.IsLocalSobolev m (τ.along U g) :=
    localSobolev_along τ U hU hdom hm hmk hgS.2.1
  have hper : Function.Periodic (τ.along U g) (planeDir 0) := along_periodic τ U hgp
  refine ⟨Eventually.of_forall hper, hloc, fun b => ?_⟩
  obtain ⟨R, W, K, Φ, _, hRN, hWo, hKc, hKW, hΦs, _, htail, hcont, hmem, hΦper, _, hfwd, _⟩ :=
    farTransportGeometry τ U hconst c c₀ hmk b
  obtain ⟨_, -, hC⟩ := Bound.farWeightedMultiplier (c.tube b).n (c.tube b).n (c₀.tube b).n m hm
    x.raw.δ (max c.cut c₀.cut) R x.raw.small.2.1.le (le_trans c.zero_le_cut (le_max_left _ _))
    hRN _ W K hWo hKc hKW Φ hΦs htail hcont hmem hΦper
  obtain ⟨hfar, -⟩ := hC _ _ (isFloerTail_mono (le_max_left _ _) (hgS.2.2 b)) (fun y hy => hfwd g y hy)
  obtain ⟨M', hM', hin⟩ := inward (x := x₀) c₀ b
  exact tail_glue x.raw.small.2.1.le hM' _ (tubeExpr_periodic_any (x := x₀) b _ _ hper)
    (fun z hz => tube_local (x := x₀) hm hmk b _ M' hin _ hloc z hz) hfar
    (by linarith [le_max_right c.cut c₀.cut])

/-- Inverse transport `invAlong τ U` maps `alongSet x₀ c₀ m` into `alongSet x c m`. -/
theorem alongSet_invAlong {x : FloerOperatorDatum}
    (τ : FloerPullbackTransport x.raw)
    (U : FloerCylinderMap x.raw.target x.raw.p x.raw.q)
    (hU : U.weighted x.raw.k x.raw.δ)
    (hconst : ∃ R : ℝ, ∀ y : PlaneCoord, R ≤ |y 1| →
      U.outward true y = if 0 ≤ y 1 then x.raw.p.loop (y 0 : FloerTime)
        else x.raw.q.loop (y 0 : FloerTime))
    (hdom : ∀ y : PlaneCoord, (x.raw.liftMap y, U.outward true y) ∈ τ.dom)
    (c : FloerNormChoice x.raw) (c₀ : FloerNormChoice { x.raw with map := U })
    {m : ℕ} (hm : 4 ≤ m) (hmk : m ≤ x.raw.k)
    {ζ : FloerAlong { x.raw with map := U }}
    (hζ : ζ ∈ alongSet ⟨{ x.raw with map := U }, hU⟩ c₀ m) :
    invAlong τ U ζ ∈ alongSet x c m := by
  let x₀ : FloerOperatorDatum := ⟨{ x.raw with map := U }, hU⟩
  set g : FloerAlong x₀.raw := fun y => ζ (y + (-⌊y 0⌋ : ℤ) • planeDir 0) with hg
  have hgf : ∀ᵐ y : PlaneCoord, g y = ζ y := by
    have h : ∀ᵐ y : PlaneCoord, ∀ n : ℤ, ζ (y + n • planeDir 0) = ζ y :=
      ae_all_iff.2 fun n => Bound.Compact.Core.Shift.periodicAE_zsmul hζ.1 n
    filter_upwards [h] with y hy
    exact hy _
  have hgp : Function.Periodic g (planeDir 0) := by
    intro y
    have e0 : (y + planeDir 0) 0 = y 0 + 1 := by
      show y 0 + (planeDir 0 : PlaneCoord) 0 = y 0 + 1; simp [planeDir]
    show ζ (y + planeDir 0 + (-⌊(y + planeDir 0) 0⌋ : ℤ) • planeDir 0) =
      ζ (y + (-⌊y 0⌋ : ℤ) • planeDir 0)
    rw [e0, Int.floor_add_one]
    congr 1; rw [neg_add, add_zsmul, neg_one_zsmul]; abel
  have hgS := (alongSet_congr (x := x₀) hζ hgf).1
  have hae : ∀ᵐ y : PlaneCoord, invAlong τ U g y = invAlong τ U ζ y := by
    filter_upwards [hgf] with y hy
    show τ.inv (y 1) (x.raw.liftMap y) (U.outward true y) (g y) =
      τ.inv (y 1) (x.raw.liftMap y) (U.outward true y) (ζ y)
    rw [hy]
  suffices h : invAlong τ U g ∈ alongSet x c m from
    (alongSet_congr (x := x) h (hae.mono fun _ hy => hy.symm)).1
  have hloc : x.raw.IsLocalSobolev m (invAlong τ U g) :=
    localSobolev_invAlong τ U hU hdom hm hmk hgS.2.1
  have hper : Function.Periodic (invAlong τ U g) (planeDir 0) := invAlong_periodic τ U hgp
  refine ⟨Eventually.of_forall hper, hloc, fun b => ?_⟩
  obtain ⟨R, W, K, _, Φinv, hRN, hWo, hKc, hKW, _, hΦinvs, htail, hcont, hmem, _, hΦinvper, _, hinv⟩ :=
    farTransportGeometry τ U hconst c c₀ hmk b
  obtain ⟨_, -, hC⟩ := Bound.farWeightedMultiplier (c.tube b).n (c₀.tube b).n (c.tube b).n m hm
    x.raw.δ (max c.cut c₀.cut) R x.raw.small.2.1.le (le_trans c.zero_le_cut (le_max_left _ _))
    hRN _ W K hWo hKc hKW Φinv hΦinvs htail hcont hmem hΦinvper
  obtain ⟨hfar, -⟩ := hC _ _ (isFloerTail_mono (le_max_right _ _) (hgS.2.2 b)) (fun y hy => hinv g y hy)
  obtain ⟨M', hM', hin⟩ := inward (x := x) c b
  exact tail_glue x.raw.small.2.1.le hM' _ (tubeExpr_periodic_any (x := x) b _ _ hper)
    (fun z hz => tube_local (x := x) hm hmk b _ M' hin _ hloc z hz) hfar
    (by linarith [le_max_left c.cut c₀.cut])

end ImplicitAtlas.Impl.Full.XP.Completion.FredholmAnalysis.FloerOperatorFredholm.Approximation.Perturbation.Models

end
