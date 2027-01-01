import ImplicitAtlas.Impl.Full.GW.AtlasRegularity.SmoothOrientChart.Banach.Sol.Core.NhdsIndex.BundleData
import ImplicitAtlas.Impl.Full.GW.VerticalRegularity.Charts
import ImplicitAtlas.Impl.Full.GW.AtlasRegularity.Change.Down.ClosedRange.RellichChart
import ImplicitAtlas.Impl.Full.XP.TerminalAnalysis.RecoveredFredholm.SectionPoint.Basic

/-!
Shared analytic and frame-transition helpers for realizing `M₀.U` and `M₀.Y` as
`SobolevRealization`s of the pullback bundle `B`.
-/

noncomputable section

open MeasureTheory Set Filter Topology
open scoped ENNReal Manifold ContDiff BigOperators
open ImplicitAtlas.Full ImplicitAtlas.Full.EL ImplicitAtlas.Full.GW ImplicitAtlas.Full.GW.Vertical
open ImplicitAtlas.Full.EL.Impl.SobolevChartCalculus
open ImplicitAtlas.Full.EL.Impl.SobolevSectionsBanach.Algebra
open ImplicitAtlas.Impl.Full.GW.AtlasRegularity.Change.Down.ClosedRange
open ImplicitAtlas.Impl.Full.XP.Completion.FredholmAnalysis.CompactFredholm.Regularity

namespace ImplicitAtlas.Impl.Full.GW.AtlasRegularity.SmoothOrientChart.Banach.Sol.Core.NhdsIndex

set_option maxHeartbeats 800000

/-! ### Exponents, standing order, and local Sobolev gluing -/

theorem isSobolevExponent_two : IsSobolevExponent (2 : ℝ≥0∞) := by
  refine ⟨?_, ?_⟩
  · norm_num
  · exact ENNReal.ofNat_lt_top

theorem ofReal_two : ENNReal.ofReal (2 : ℝ) = (2 : ℝ≥0∞) := by
  norm_num

theorem pointwise_of_standing {k : ℕ} (hk : IsStandingOrder k) :
    ChartSobolevPointwiseCondition k 0 2 ∧ ChartSobolevPointwiseCondition (k - 1) 0 2 := by
  unfold IsStandingOrder at hk
  unfold ChartSobolevPointwiseCondition
  have h2 : ((2 : ℝ≥0∞).toReal) = 2 := by norm_num
  rw [h2]
  constructor
  · have : (6 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
    simp only [Nat.cast_zero, sub_zero]
    linarith
  · have hk1 : (5 : ℝ) ≤ ((k - 1 : ℕ) : ℝ) := by
      have : 5 ≤ k - 1 := by omega
      exact_mod_cast this
    simp only [Nat.cast_zero, sub_zero]
    linarith

/-- Combined membership + uniform norm estimate for gluing local smooth-diffeo + matrix-multiplied
pieces over a finite open cover. -/
theorem localPieces_sobolev {κ ι : Type} [Fintype κ] [Fintype ι] (k : ℕ)
    (U : Set PlaneCoord) (hU : IsOpen U) (Ω : κ → Set PlaneCoord) (hΩ : ∀ j, IsOpen (Ω j))
    (Φ : κ → PlaneCoord → PlaneCoord) (hΦ : ∀ j (r : ℕ), ContDiffOn ℝ r (Φ j) (Ω j))
    (hinv : ∀ j, HasSmoothChartInverse (Ω j) (Φ j)) (V' : κ → Set PlaneCoord)
    (hV' : ∀ j, IsOpen (V' j)) (hm : ∀ j, Set.MapsTo (Φ j) (Ω j) (V' j))
    (Bv : κ → Set PlaneCoord) (hB : ∀ j, IsOpen (Bv j) ∧ IsChartRelCompact (Bv j) (Ω j))
    (M : κ → PlaneCoord → Matrix ι ι ℝ)
    (hM : ∀ j (r : ℕ), ContDiffOn ℝ r (fun z i i' => M j z i i') (Ω j))
    (hcov : U ⊆ ⋃ j, Bv j) :
    ∃ C : ℝ, 0 < C ∧ ∀ (f : κ → PlaneCoord → ι → ℝ),
      (∀ j, IsChartSobolevVec (V' j) k 2 (f j)) → ∀ g : PlaneCoord → ι → ℝ,
      (∀ (j : κ) (i : ι), (fun z => g z i) =ᵐ[volume.restrict (Bv j)]
        (fun z => (M j z).mulVec (f j (Φ j z)) i)) →
      IsChartSobolevVec U k 2 g ∧
        chartSobolevNormVec U k 2 g ≤ C * ∑ j, chartSobolevNormVec (V' j) k 2 (f j) := by
  have hp := isSobolevExponent_two
  obtain ⟨C, hC, hnorm⟩ := localPieces_uniform k 2 hp U hU Ω hΩ Φ hΦ hinv V' hV' hm Bv hB M hM hcov
  refine ⟨C, hC, fun f hf g hag => ⟨?_, hnorm f hf g hag⟩⟩
  have hpiece : ∀ j : κ, IsChartSobolevVec (Bv j) k 2 (fun z => (M j z).mulVec (f j (Φ j z))) := by
    intro j
    obtain ⟨_, _, V'', hV'', hrel, -, h2⟩ := chartCalculus.2.1 ι (Ω j) (V' j) (hΩ j) (hV' j)
      (Φ j) (hΦ j) (hm j) (hinv j) k 2 hp (Bv j) (hB j).1 (hB j).2
    obtain ⟨_, _, h3⟩ := chartCalculus.2.2.1 ι (Ω j) (hΩ j) (M j) (hM j) k 2 hp
      (Bv j) (hB j).1 (hB j).2
    have hfV : IsChartSobolevVec V'' k 2 (f j) :=
      isChartSobolevVec_restrict (V' j) V'' hV'' (subset_closure.trans hrel.2) k 2 (hf j)
    exact (h3 _ (h2 (f j) hfV).1).1
  intro i
  exact (chartCalculus.2.2.2 κ U hU Bv (fun j => (hB j).1) hcov k 2 hp
    (fun j z => (M j z).mulVec (f j (Φ j z)) i) (fun j => hpiece j i)
    (fun z => g z i) (fun j => hag j i)).1

/-! ### SmoothNormalizedAtlas from `CompactNormalizedBundle` -/

theorem smoothNormalizedAtlas_of_bundle {Surf A ι : Type} [TopologicalSpace Surf]
    [Fintype A] [Fintype ι] [DecidableEq ι]
    (B : CompactNormalizedBundle Surf A ι) (hF : B.F.IsSmooth)
    (hchart : ∀ a : A, IsOpen (B.S.chart a).source ∧
      ContinuousOn (B.S.chart a) (B.S.chart a).source ∧
      ContinuousOn (B.S.chart a).symm (B.S.chart a).target) :
    SmoothNormalizedAtlas B.S B.T ∧ SmoothNormalizedAtlas B.S B.F := by
  refine ⟨⟨hchart, fun a b => ⟨fun r => B.smoothAtlas r a b, fun r => B.smoothT r a b⟩⟩,
    ⟨hchart, fun a b => ⟨fun r => B.smoothAtlas r a b, fun r => hF r a b⟩⟩⟩

/-- Convert a chart of `B.S` with smooth forward/inverse maps into a `PartialHomeomorph`. -/
def chartToPartialHomeomorph {Surf : Type} [TopologicalSpace Surf] [ChartedSpace ℂ Surf]
    (e : PartialEquiv Surf PlaneCoord) (ho : IsOpen e.source) (ht : IsOpen e.target)
    (hc : ContinuousOn e e.source) (hci : ContinuousOn e.symm e.target) :
    PartialHomeomorph Surf PlaneCoord where
  toPartialEquiv := e
  open_source := ho
  open_target := ht
  continuousOn_toFun := hc
  continuousOn_invFun := hci

/-! ### Dimension identification and frame-change matrices -/

section FrameBridge

variable {V X : Type} [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
  [TopologicalSpace X] [ChartedSpace V X] [IsManifold 𝓘(ℝ, V) ∞ X]

/-- `mfderiv (chartAt V x₀) p` equals `cc p x₀ p` on `p ∈ (chartAt V x₀).source`. -/
theorem mfderiv_chartAt_eq_cc {x₀ p : X} (hp : p ∈ (chartAt V x₀).source) (w : TangentSpace 𝓘(ℝ, V) p) :
    mfderiv 𝓘(ℝ, V) 𝓘(ℝ, V) (chartAt V x₀) p w = cc (V := V) p x₀ p w := by
  have h := mfderiv_chartAt_comp x₀ p p hp (mem_chart_source V p) w
  have hid : mfderiv 𝓘(ℝ, V) 𝓘(ℝ, V) (chartAt V p) p = ContinuousLinearMap.id ℝ V := by
    have h1 : HasMFDerivAt 𝓘(ℝ, V) 𝓘(ℝ, V) (chartAt V p) p (ContinuousLinearMap.id ℝ V) := by
      refine ⟨(chartAt V p).continuousAt (mem_chart_source V p), ?_⟩
      have hev : (chartAt V p ∘ (chartAt V p).symm) =ᶠ[𝓝 (chartAt V p p)] id :=
        Filter.eventually_of_mem ((chartAt V p).open_target.mem_nhds (mem_chart_target V p))
          fun z hz => (chartAt V p).right_inv hz
      have hfd : HasFDerivAt (chartAt V p ∘ (chartAt V p).symm)
          (ContinuousLinearMap.id ℝ V) (chartAt V p p) :=
        (hasFDerivAt_id (chartAt V p p)).congr_of_eventuallyEq hev
      simpa [writtenInExtChartAt, extChartAt, Function.comp_def] using hfd
    exact h1.mfderiv
  rw [hid] at h
  simpa [cc] using h

/-- If `e v = cc x₀ p p ((fr V).symm v)`, then `e.symm w = fr V (mfderiv (chartAt V x₀) p w)`. -/
theorem frame_symm_eq_fr_mfderiv {x₀ p : X} (hp : p ∈ (chartAt V x₀).source)
    (e : (Fin (Module.finrank ℝ V) → ℝ) ≃L[ℝ] TangentSpace 𝓘(ℝ, V) p)
    (he : ∀ v, e v = cc (V := V) x₀ p p ((fr V).symm v)) (w : TangentSpace 𝓘(ℝ, V) p) :
    e.symm w = fr V (mfderiv 𝓘(ℝ, V) 𝓘(ℝ, V) (chartAt V x₀) p w) := by
  apply e.injective
  rw [e.apply_symm_apply, he, (fr V).symm_apply_apply, mfderiv_chartAt_eq_cc hp,
    cc_comp (mem_chart_source V p) hp (mem_chart_source V p), cc_self (mem_chart_source V p)]

/-- Smooth matrix converting `(chartAt V c₂, F₂)` frame coordinates into `(chartAt V c₁, F₁)`
frame coordinates along a smooth map `uν ∘ coord₁.symm` on an open set `Ω`. -/
theorem exists_frame_transition_matrix {N : Type} [TopologicalSpace N] [ChartedSpace ℂ N]
    [IsManifold 𝓘(ℝ, ℂ) ∞ N] {ι : Type} [Fintype ι] [DecidableEq ι]
    (uν : N → X) (huν : ContMDiff 𝓘(ℝ, ℂ) 𝓘(ℝ, V) ∞ uν)
    (c₁ c₂ : X) (F₁ F₂ : V ≃L[ℝ] (ι → ℝ))
    (coord₁ : PartialHomeomorph N PlaneCoord)
    (hinv₁ : ContMDiffOn 𝓘(ℝ, PlaneCoord) 𝓘(ℝ, ℂ) ∞ coord₁.symm coord₁.target)
    {Ω : Set PlaneCoord} (hΩt : Ω ⊆ coord₁.target)
    (hΩ₁ : ∀ y ∈ Ω, uν (coord₁.symm y) ∈ (chartAt V c₁).source)
    (hΩ₂ : ∀ y ∈ Ω, uν (coord₁.symm y) ∈ (chartAt V c₂).source) :
    ∃ Mat : PlaneCoord → Matrix ι ι ℝ,
      (∀ r : ℕ, ContDiffOn ℝ r (fun y i j => Mat y i j) Ω) ∧
      ∀ y ∈ Ω, ∀ w : TangentSpace 𝓘(ℝ, V) (uν (coord₁.symm y)),
        F₁ (mfderiv 𝓘(ℝ, V) 𝓘(ℝ, V) (chartAt V c₁) (uν (coord₁.symm y)) w) =
          (Mat y).mulVec (F₂ (mfderiv 𝓘(ℝ, V) 𝓘(ℝ, V) (chartAt V c₂) (uν (coord₁.symm y)) w)) := by
  let τ : V → V := (chartAt V c₁) ∘ (chartAt V c₂).symm
  let g₂ : PlaneCoord → V := fun y => (chartAt V c₂) (uν (coord₁.symm y))
  let basis : ι → V := fun j => F₂.symm (Pi.single j (1 : ℝ))
  let Mat : PlaneCoord → Matrix ι ι ℝ := fun y i j => F₁ (fderiv ℝ τ (g₂ y) (basis j)) i
  have hMat_sm : ∀ r : ℕ, ContDiffOn ℝ r (fun y i j => Mat y i j) Ω := by
    have hg₂_sm : ContDiffOn ℝ ∞ g₂ Ω := by
      have h1 : ContMDiffOn 𝓘(ℝ, PlaneCoord) 𝓘(ℝ, ℂ) ∞ coord₁.symm Ω := hinv₁.mono hΩt
      have h2 : ContMDiffOn 𝓘(ℝ, PlaneCoord) 𝓘(ℝ, V) ∞ (uν ∘ coord₁.symm) Ω :=
        huν.comp_contMDiffOn h1
      have h3 : ContMDiffOn 𝓘(ℝ, V) 𝓘(ℝ, V) ∞ (chartAt V c₂) (chartAt V c₂).source :=
        contMDiffOn_chart
      exact contMDiffOn_iff_contDiffOn.1 (h3.comp h2 hΩ₂)
    let Dτ := ((chartAt V c₂).symm.trans (chartAt V c₁)).source
    have hDτ_o : IsOpen Dτ := ((chartAt V c₂).symm.trans (chartAt V c₁)).open_source
    have hτ_sm : ContDiffOn ℝ ∞ τ Dτ := by
      have hsm := (contDiffGroupoid ∞ 𝓘(ℝ, V)).compatible
        (chart_mem_atlas V c₂) (chart_mem_atlas V c₁)
      simpa [contDiffPregroupoid, τ, Dτ, Function.comp_def] using hsm.1
    have hg₂_maps : MapsTo g₂ Ω Dτ := by
      intro y hy
      refine ⟨(chartAt V c₂).map_source (hΩ₂ y hy), ?_⟩
      simpa [g₂, (chartAt V c₂).left_inv (hΩ₂ y hy)] using hΩ₁ y hy
    have hfd_sm : ContDiffOn ℝ ∞ (fun y => fderiv ℝ τ (g₂ y)) Ω := fun y hy => by
      have h1 : ContDiffAt ℝ ∞ (fderiv ℝ τ) (g₂ y) :=
        (hτ_sm.contDiffAt (hDτ_o.mem_nhds (hg₂_maps hy))).fderiv_right (by simp)
      exact h1.comp_contDiffWithinAt y (hg₂_sm y hy)
    intro r
    rw [contDiffOn_pi]
    intro i
    rw [contDiffOn_pi]
    intro j
    have hclm : ContDiffOn ℝ ∞ (fun y => Mat y i j) Ω := by
      have h1 : ContDiffOn ℝ ∞ (fun y => fderiv ℝ τ (g₂ y) (basis j)) Ω :=
        hfd_sm.clm_apply contDiffOn_const
      have h2 : ContDiffOn ℝ ∞ (fun y => F₁ (fderiv ℝ τ (g₂ y) (basis j))) Ω :=
        F₁.toContinuousLinearMap.contDiff.comp_contDiffOn h1
      exact (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : ι => ℝ) i).contDiff.comp_contDiffOn h2
    exact hclm.of_le (WithTop.coe_le_coe.mpr le_top)
  refine ⟨Mat, hMat_sm, fun y hy w => ?_⟩
  let w₂ : V := mfderiv 𝓘(ℝ, V) 𝓘(ℝ, V) (chartAt V c₂) (uν (coord₁.symm y)) w
  have hchain : mfderiv 𝓘(ℝ, V) 𝓘(ℝ, V) (chartAt V c₁) (uν (coord₁.symm y)) w =
      fderiv ℝ τ (g₂ y) w₂ :=
    mfderiv_chartAt_comp c₁ c₂ (uν (coord₁.symm y)) (hΩ₁ y hy) (hΩ₂ y hy) w
  have hw_expand : w₂ = ∑ j : ι, (F₂ w₂ j) • basis j := by
    have h1 : F₂ w₂ = ∑ j : ι, (F₂ w₂ j) • (Pi.single j (1 : ℝ) : ι → ℝ) := by
      ext j'
      simp [Finset.sum_apply, Pi.single_apply]
    have h2 := congrArg F₂.symm h1
    simpa [basis, map_sum, _root_.map_smul] using h2
  ext i
  rw [hchain]
  conv_lhs => rw [hw_expand]
  simp only [map_sum, _root_.map_smul, Finset.sum_apply, Pi.smul_apply, smul_eq_mul,
    Matrix.mulVec, dotProduct, Mat, mul_comm, w₂]

/-- Reindex a frame `V ≃L[ℝ] (Fin d → ℝ)` to `V ≃L[ℝ] (Fin (Module.finrank ℝ V) → ℝ)`. -/
def reindexFrame {d : ℕ} (F : V ≃L[ℝ] (Fin d → ℝ)) :
    V ≃L[ℝ] (Fin (Module.finrank ℝ V) → ℝ) :=
  let hdim : d = Module.finrank ℝ V := by
    have h1 : Module.finrank ℝ V = Module.finrank ℝ (Fin d → ℝ) :=
      F.toLinearEquiv.finrank_eq
    simpa [Module.finrank_pi] using h1.symm
  let e : (Fin d → ℝ) ≃L[ℝ] (Fin (Module.finrank ℝ V) → ℝ) :=
    (LinearEquiv.piCongrLeft' ℝ (fun _ => ℝ) (finCongr hdim)).toContinuousLinearEquiv
  F.trans e

theorem reindexFrame_apply {d : ℕ} (F : V ≃L[ℝ] (Fin d → ℝ)) (v : V)
    (j : Fin (Module.finrank ℝ V)) :
    ∃ hdim : d = Module.finrank ℝ V, reindexFrame F v j = F v ((finCongr hdim).symm j) := by
  have hdim : d = Module.finrank ℝ V := by
    have h1 : Module.finrank ℝ V = Module.finrank ℝ (Fin d → ℝ) :=
      F.toLinearEquiv.finrank_eq
    simpa [Module.finrank_pi] using h1.symm
  exact ⟨hdim, rfl⟩

end FrameBridge

end ImplicitAtlas.Impl.Full.GW.AtlasRegularity.SmoothOrientChart.Banach.Sol.Core.NhdsIndex
end
