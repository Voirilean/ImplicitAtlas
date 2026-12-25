import Mathlib
import ImplicitAtlas.Specs.Full.EL.FloerSectionModels
import ImplicitAtlas.Impl.Full.XP.TerminalAnalysis.RecoveredFredholm.FloerEndMap.Tube.Basic

noncomputable section
open ImplicitAtlas.Full.AN ImplicitAtlas.Full.EL MeasureTheory Filter Set
open scoped Manifold ContDiff ENNReal Topology
namespace ImplicitAtlas.Impl.Full.XP.TerminalAnalysis.RecoveredFredholm.FloerConnectionSection.Model.Bound
theorem farGeometry :
  ∀ (x : FloerOperatorDatum) (c c' : FloerNormChoice x.raw) (m : ℕ), 4 ≤ m → m ≤ x.raw.k →
  ∀ b : Bool, ∃ (R : ℝ) (W K : Set (ℝ × (Fin (c.tube b).n → ℝ)))
    (Φ : ℝ × (Fin (c.tube b).n → ℝ) → (Fin (c.tube b).n → ℝ) →L[ℝ] (Fin (c'.tube b).n → ℝ)),
    c.cut ≤ R ∧ c'.cut ≤ R ∧ IsOpen W ∧ IsCompact K ∧ K ⊆ W ∧
    ContDiffOn ℝ ∞ Φ W ∧
    IsFloerTail m x.raw.δ c.cut (x.raw.map.logAt b (c.tube b)) ∧
    ContinuousOn (x.raw.map.logAt b (c.tube b)) (endStrip R) ∧
    (∀ y ∈ endStrip R, -1 ≤ y 0 → y 0 ≤ 2 →
      (y 0, x.raw.map.logAt b (c.tube b) y) ∈ K) ∧
    Function.Periodic (fun y => Φ (y 0, x.raw.map.logAt b (c.tube b) y)) (planeDir 0) ∧
    (∀ f : FloerAlong x.raw, ∀ y ∈ endStrip R,
      x.raw.tubeExpr b (c'.tube b) f y =
        Φ (y 0, x.raw.map.logAt b (c.tube b) y) (x.raw.tubeExpr b (c.tube b) f y)) := by
  intro x c c' m hm hmk b
  let X := x.raw
  let A := c.tube b
  let B := c'.tube b
  haveI := X.target.σ.manifold
  haveI : X.target.I.Boundaryless := ⟨X.target.boundaryless⟩
  have hc := c.inTube b
  have hc' := c'.inTube b
  obtain ⟨A₀, N₀, hN₀, htail₀⟩ := x.weighted.2 b
  obtain ⟨G, hG, hGfin⟩ := FloerEndMap.Tube.tail_transfer X x.weighted.1 b A₀ A
    N₀ c.cut hN₀ htail₀.1 hc htail₀.2
  have hmkX : m ≤ X.k := hmk
  have hindex : chartMultiIndices m ⊆ chartMultiIndices X.k := by
    intro ab hab
    simp only [chartMultiIndices, Finset.mem_filter, Finset.mem_product, Finset.mem_range] at hab ⊢
    omega
  have htail : IsFloerTail m X.δ c.cut (X.map.logAt b A) := by
    refine ⟨G, fun i ab hab => hG i ab (hindex hab), ?_⟩
    refine lt_of_le_of_lt ?_ hGfin
    unfold floerTailJetPow
    apply Finset.sum_le_sum
    intro i _
    exact Finset.sum_le_sum_of_subset_of_nonneg hindex (fun _ _ _ => zero_le _)
  let D : Set (ℝ × (Fin A.n → ℝ)) := {z | z.2 ∈ A.dom (z.1 : FloerTime)}
  let F : ℝ × (Fin A.n → ℝ) → ℝ × X.target.M :=
    fun z => (z.1, A.exp (z.1 : FloerTime) z.2)
  let W : Set (ℝ × (Fin A.n → ℝ)) := D ∩ F ⁻¹' {w | w.2 ∈ B.image (w.1 : FloerTime)}
  have hWo : IsOpen W :=
    (continuous_fst.continuousOn.prod A.smoothExp.continuousOn).isOpen_inter_preimage A.openDom
      B.openImage
  let ψ : ℝ × (Fin A.n → ℝ) → Fin B.n → ℝ :=
    fun z => B.log (z.1 : FloerTime) (A.exp (z.1 : FloerTime) z.2)
  have hψ : ContDiffOn ℝ ∞ ψ W := by
    have h1 : ContMDiffOn (𝓘(ℝ, ℝ).prod 𝓘(ℝ, Fin A.n → ℝ)) (𝓘(ℝ, ℝ).prod X.target.I) ∞ F W :=
      contMDiffOn_fst.prod_mk (A.smoothExp.mono inter_subset_left)
    have h2 : ContMDiffOn (𝓘(ℝ, ℝ).prod 𝓘(ℝ, Fin A.n → ℝ)) 𝓘(ℝ, Fin B.n → ℝ) ∞ ψ W :=
      B.smoothLog.comp h1 fun z hz => hz.2
    rw [← modelWithCornersSelf_prod, chartedSpaceSelf_prod] at h2
    exact h2.contDiffOn
  let Φ : ℝ × (Fin A.n → ℝ) → (Fin A.n → ℝ) →L[ℝ] (Fin B.n → ℝ) :=
    fun z => fderiv ℝ (fun v => ψ (z.1, v)) z.2
  have hone : (1 : WithTop ℕ∞) ≤ ((⊤ : ℕ∞) : WithTop ℕ∞) := WithTop.coe_le_coe.2 (le_top : (1 : ℕ∞) ≤ ⊤)
  have hψAt : ∀ z ∈ W, ContDiffAt ℝ ∞ ψ z := fun z hz =>
    hψ.contDiffAt (hWo.mem_nhds hz)
  have hΦ : ContDiffOn ℝ ∞ Φ W := by
    refine ((hψ.fderiv_of_isOpen hWo (le_of_eq rfl)).clm_comp
      (contDiffOn_const (c := ContinuousLinearMap.inr ℝ ℝ (Fin A.n → ℝ)))).congr ?_
    intro z hz
    exact ((((hψAt z hz).differentiableAt hone).hasFDerivAt).comp z.2
      (hasFDerivAt_prod_mk_right (𝕜 := ℝ) z.1 z.2)).fderiv
  have hcenter : ∀ t : FloerTime, (floerOrbitAt X.p X.q b).loop t ∈ B.image t := fun t => by
    have h := (B.log_exp t 0 (B.zero t)).1
    rwa [B.center] at h
  have hW0 : Icc (-1 : ℝ) 2 ×ˢ {(0 : Fin A.n → ℝ)} ⊆ W := by
    rintro ⟨t, v⟩ ⟨_, hv⟩
    rw [mem_singleton_iff] at hv
    subst hv
    refine ⟨A.zero _, ?_⟩
    show A.exp (t : FloerTime) 0 ∈ B.image (t : FloerTime)
    rw [A.center]
    exact hcenter _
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
  let R := max (max c.cut c'.cut) R₀
  have hRN : c.cut ≤ R := (le_max_left _ _).trans (le_max_left _ _)
  have hRM : c'.cut ≤ R := (le_max_right _ _).trans (le_max_left _ _)
  have hRR₀ : R₀ ≤ R := le_max_right _ _
  refine ⟨R, W, K, Φ, hRN, hRM, hWo, hKc, hKW, hΦ, htail, ?_, ?_, ?_, ?_⟩
  · exact A.smoothLog.continuousOn.comp
      (FloerEndMap.Tube.cont0.prod_mk (FloerEndMap.Tube.outward_cont X.map b)).continuousOn
      (fun y hy => hc y (hRN.trans (le_of_lt hy)))
  · intro y hy ht ht'
    exact ⟨⟨ht, ht'⟩, mem_closedBall_zero_iff.2
      ((hR₀ R hRR₀ y (le_of_lt hy)).le)⟩
  · intro y
    have e0 : (y + planeDir 0) 0 = y 0 + 1 := by
      show y 0 + (planeDir 0 : PlaneCoord) 0 = y 0 + 1
      simp [planeDir]
    have hlog : X.map.logAt b A (y + planeDir 0) = X.map.logAt b A y :=
      funext fun i => FloerEndMap.Tube.logAt_periodic X b A i y
    have hper : (fun v => ψ (y 0 + 1, v)) = fun v => ψ (y 0, v) := by
      funext v
      change B.log ((y 0 + 1 : ℝ) : FloerTime) (A.exp ((y 0 + 1 : ℝ) : FloerTime) v) =
        B.log (y 0 : FloerTime) (A.exp (y 0 : FloerTime) v)
      rw [AddCircle.coe_add_period 1 (y 0)]
    change fderiv ℝ (fun v => ψ ((y + planeDir 0) 0, v))
      (X.map.logAt b A (y + planeDir 0)) =
      fderiv ℝ (fun v => ψ (y 0, v)) (X.map.logAt b A y)
    rw [e0, hlog, hper]
  · intro f y hy
    let t : ℝ := y 0
    let u := X.map.outward b y
    have huA : u ∈ A.image (t : FloerTime) := hc y (hRN.trans (le_of_lt hy))
    have huB : u ∈ B.image (t : FloerTime) := hc' y (hRM.trans (le_of_lt hy))
    have hAopen : IsOpen (A.image (t : FloerTime)) :=
      A.openImage.preimage (continuous_const.prod_mk continuous_id)
    have hBopen : IsOpen (B.image (t : FloerTime)) :=
      B.openImage.preimage (continuous_const.prod_mk continuous_id)
    have hAz : (t, A.log (t : FloerTime) u) ∈ W := by
      refine ⟨(A.exp_log _ _ huA).1, ?_⟩
      change A.exp (t : FloerTime) (A.log (t : FloerTime) u) ∈ B.image (t : FloerTime)
      rw [(A.exp_log _ _ huA).2]
      exact huB
    have hAs : ContMDiffAt X.target.I 𝓘(ℝ, Fin A.n → ℝ) ∞ (A.log (t : FloerTime)) u :=
      (A.smoothLog.contMDiffAt (A.openImage.mem_nhds huA)).comp u
        (contMDiffAt_const.prod_mk contMDiffAt_id)
    have hψt : DifferentiableAt ℝ (fun v => ψ (t,v)) (A.log (t : FloerTime) u) :=
      ((hψAt _ hAz).differentiableAt hone).comp _ ((differentiableAt_const t).prod differentiableAt_id)
    have heq : B.log (t : FloerTime) =ᶠ[𝓝 u] ((fun v => ψ (t,v)) ∘ A.log (t : FloerTime)) := by
      filter_upwards [hAopen.mem_nhds huA] with w hw
      change B.log (t : FloerTime) w = B.log (t : FloerTime)
        (A.exp (t : FloerTime) (A.log (t : FloerTime) w))
      rw [(A.exp_log _ _ hw).2]
    have hD := heq.mfderiv_eq (I := X.target.I) (I' := 𝓘(ℝ, Fin B.n → ℝ))
    rw [mfderiv_comp u (mdifferentiableAt_iff_differentiableAt.2 hψt)
      (hAs.mdifferentiableAt hone), mfderiv_eq_fderiv] at hD
    exact DFunLike.congr_fun hD (f (reflectAt b y))
end ImplicitAtlas.Impl.Full.XP.TerminalAnalysis.RecoveredFredholm.FloerConnectionSection.Model.Bound
