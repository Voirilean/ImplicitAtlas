import ImplicitAtlas.Impl.Full.GW.AtlasRegularity.SmoothOrientChart.Banach.Sol.Core.Triv.BaseChart
import ImplicitAtlas.Impl.Full.MC.BrokenPairAtlas.Topo.Basic
import ImplicitAtlas.Impl.Full.XP.Completion.SteenrodAndComparison.NeighborhoodShadow.Cofinal.WhitneyEmbed.Basic
import ImplicitAtlas.Impl.Full.XP.Completion.SteenrodAndComparison.NeighborhoodShadow.Cofinal.TubularProj.Basic

/-!
# Smooth Embedding and Tubular Retraction for a Compact Riemann Surface

Wraps a compact Riemann surface `N` (modeled on `ℂ`) into a `VFC.Rn 2`-manifold wrapper `Rn2Wrap N`
(avoiding any `ChartedSpace` instance diamond), applies `WhitneyEmbed.proved` and
`TubularProj.proved`, and transports the resulting smooth embedding `ι : N → ℝ^Ndim` and tubular
retraction `ρ : ℝ^Ndim → N` back to the `𝓘(ℝ, ℂ)` smooth structure on `N`.
-/

noncomputable section
open scoped Manifold ContDiff Topology
open Set Filter

namespace ImplicitAtlas.Impl.Full.GW.AtlasRegularity.SmoothOrientChart.Banach.Sol.Core.Triv

/-- Continuous `ℝ`-linear equivalence `ℂ ≃L[ℝ] VFC.Rn 2` (i.e. `EuclideanSpace ℝ (Fin 2)`). -/
def complexToRn2 : ℂ ≃L[ℝ] VFC.Rn 2 :=
  Complex.equivRealProdCLM.trans
    ((LinearEquiv.finTwoArrow ℝ ℝ).symm.toContinuousLinearEquiv.trans
      (EuclideanSpace.equiv (Fin 2) ℝ).symm)

/-- Type wrapper around `N` carrying the transported `ChartedSpace (VFC.Rn 2)` structure. -/
structure Rn2Wrap (N : Type) where
  val : N

namespace Rn2Wrap

variable {N : Type}

instance [TopologicalSpace N] : TopologicalSpace (Rn2Wrap N) :=
  TopologicalSpace.induced Rn2Wrap.val inferInstance

def homeo (N : Type) [TopologicalSpace N] : Rn2Wrap N ≃ₜ N where
  toFun := Rn2Wrap.val
  invFun := Rn2Wrap.mk
  left_inv _ := rfl
  right_inv _ := rfl
  continuous_toFun := continuous_induced_dom
  continuous_invFun := continuous_induced_rng.mpr continuous_id

instance [TopologicalSpace N] [T2Space N] : T2Space (Rn2Wrap N) :=
  (homeo N).symm.t2Space

instance [TopologicalSpace N] [CompactSpace N] : CompactSpace (Rn2Wrap N) :=
  (homeo N).symm.compactSpace

instance [TopologicalSpace N] [SecondCountableTopology N] :
    SecondCountableTopology (Rn2Wrap N) :=
  (homeo N).isInducing.secondCountableTopology

instance [Nonempty N] : Nonempty (Rn2Wrap N) :=
  ⟨⟨Classical.arbitrary N⟩⟩

/-- Transport a `ℂ`-chart on `N` to a `VFC.Rn 2`-chart on `Rn2Wrap N`. -/
def transportChart [TopologicalSpace N] (e : PartialHomeomorph N ℂ) :
    PartialHomeomorph (Rn2Wrap N) (VFC.Rn 2) :=
  (homeo N).toPartialHomeomorph.trans (e.trans complexToRn2.toHomeomorph.toPartialHomeomorph)

instance instChartedSpace [TopologicalSpace N] [ChartedSpace ℂ N] :
    ChartedSpace (VFC.Rn 2) (Rn2Wrap N) where
  atlas := transportChart '' atlas ℂ N
  chartAt x := transportChart (chartAt ℂ x.val)
  mem_chart_source x := by
    simp [transportChart, homeo, mem_chart_source]
  chart_mem_atlas x := ⟨chartAt ℂ x.val, chart_mem_atlas ℂ x.val, rfl⟩

lemma isManifold_rn2 [TopologicalSpace N] [ChartedSpace ℂ N] [IsManifold 𝓘(ℂ, ℂ) ω N] :
    IsManifold 𝓘(ℝ, VFC.Rn 2) ∞ (Rn2Wrap N) := by
  haveI : IsManifold 𝓘(ℝ, ℂ) ∞ N := isManifold_real_of_complex
  refine { compatible := ?_ }
  rintro _ _ ⟨e₁, he₁, rfl⟩ ⟨e₂, he₂, rfl⟩
  have h := HasGroupoid.compatible (G := contDiffGroupoid ∞ 𝓘(ℝ, ℂ)) he₁ he₂
  rw [contDiffGroupoid, mem_groupoid_of_pregroupoid] at h ⊢
  have h1 : ContDiffOn ℝ ∞ (e₁.symm.trans e₂) (e₁.symm.trans e₂).source := by
    simpa [contDiffPregroupoid, Function.comp_def] using h.1
  have h2 : ContDiffOn ℝ ∞ (e₁.symm.trans e₂).symm (e₁.symm.trans e₂).target := by
    simpa [contDiffPregroupoid, Function.comp_def] using h.2
  refine ⟨?_, ?_⟩
  · have hcomp : ContDiffOn ℝ ∞
        (complexToRn2 ∘ (e₁.symm.trans e₂) ∘ complexToRn2.symm)
        (complexToRn2.symm ⁻¹' (e₁.symm.trans e₂).source) :=
      complexToRn2.contDiff.comp_contDiffOn
        (h1.comp complexToRn2.symm.contDiff.contDiffOn (mapsTo_preimage _ _))
    simpa [contDiffPregroupoid, Function.comp_def] using
      hcomp.congr_mono
        (fun x _ => by
          simp [transportChart, homeo, PartialHomeomorph.trans_apply])
        (fun x hx => by
          simpa [transportChart, homeo, PartialHomeomorph.trans_source,
            PartialHomeomorph.symm_source, PartialHomeomorph.symm_target] using hx)
  · have hcomp : ContDiffOn ℝ ∞
        (complexToRn2 ∘ (e₁.symm.trans e₂).symm ∘ complexToRn2.symm)
        (complexToRn2.symm ⁻¹' (e₁.symm.trans e₂).target) :=
      complexToRn2.contDiff.comp_contDiffOn
        (h2.comp complexToRn2.symm.contDiff.contDiffOn (mapsTo_preimage _ _))
    simpa [contDiffPregroupoid, Function.comp_def] using
      hcomp.congr_mono
        (fun x _ => by
          simp [transportChart, homeo, PartialHomeomorph.trans_apply])
        (fun x hx => by
          simpa [transportChart, homeo, PartialHomeomorph.trans_target,
            PartialHomeomorph.symm_source, PartialHomeomorph.symm_target] using hx)

lemma contMDiff_mk [TopologicalSpace N] [ChartedSpace ℂ N] :
    ContMDiff 𝓘(ℝ, ℂ) 𝓘(ℝ, VFC.Rn 2) ∞ (Rn2Wrap.mk : N → Rn2Wrap N) := by
  intro x
  rw [contMDiffAt_iff]
  refine ⟨(homeo N).symm.continuous.continuousAt, ?_⟩
  have hev : writtenInExtChartAt 𝓘(ℝ, ℂ) 𝓘(ℝ, VFC.Rn 2) x Rn2Wrap.mk =ᶠ[𝓝 (chartAt ℂ x x)]
      complexToRn2 := by
    filter_upwards [(chartAt ℂ x).open_target.mem_nhds (mem_chart_target ℂ x)] with z hz
    change (transportChart (chartAt ℂ x)) ⟨(chartAt ℂ x).symm z⟩ = complexToRn2 z
    simp [transportChart, homeo, (chartAt ℂ x).right_inv hz]
  exact complexToRn2.contDiff.contDiffWithinAt.congr_of_eventuallyEq
    (hev.filter_mono nhdsWithin_le_nhds) (by
      change (transportChart (chartAt ℂ x)) ⟨(chartAt ℂ x).symm (chartAt ℂ x x)⟩ =
        complexToRn2 (chartAt ℂ x x)
      simp [transportChart, homeo, (chartAt ℂ x).right_inv (mem_chart_target ℂ x)])

lemma contMDiff_val [TopologicalSpace N] [ChartedSpace ℂ N] :
    ContMDiff 𝓘(ℝ, VFC.Rn 2) 𝓘(ℝ, ℂ) ∞ (Rn2Wrap.val : Rn2Wrap N → N) := by
  intro x
  rw [contMDiffAt_iff]
  refine ⟨(homeo N).continuous.continuousAt, ?_⟩
  have hev : writtenInExtChartAt 𝓘(ℝ, VFC.Rn 2) 𝓘(ℝ, ℂ) x Rn2Wrap.val =ᶠ[𝓝 (chartAt (VFC.Rn 2) x x)]
      complexToRn2.symm := by
    filter_upwards [(chartAt (VFC.Rn 2) x).open_target.mem_nhds (mem_chart_target (VFC.Rn 2) x)]
      with z hz
    have hz' : complexToRn2.symm z ∈ (chartAt ℂ x.val).target := by
      change z ∈ (transportChart (chartAt ℂ x.val)).target at hz
      simpa [transportChart, homeo] using hz
    change (chartAt ℂ x.val) ((transportChart (chartAt ℂ x.val)).symm z).val = complexToRn2.symm z
    simp [transportChart, homeo, (chartAt ℂ x.val).right_inv hz']
  exact complexToRn2.symm.contDiff.contDiffWithinAt.congr_of_eventuallyEq
    (hev.filter_mono nhdsWithin_le_nhds) (by
      have hz0 : chartAt (VFC.Rn 2) x x ∈ (transportChart (chartAt ℂ x.val)).target :=
        mem_chart_target (VFC.Rn 2) x
      have hz' : complexToRn2.symm (chartAt (VFC.Rn 2) x x) ∈ (chartAt ℂ x.val).target := by
        simpa [transportChart, homeo] using hz0
      change (chartAt ℂ x.val)
          ((transportChart (chartAt ℂ x.val)).symm (chartAt (VFC.Rn 2) x x)).val =
        complexToRn2.symm (chartAt (VFC.Rn 2) x x)
      simp [transportChart, homeo, (chartAt ℂ x.val).right_inv hz'])

end Rn2Wrap

/-- Every compact nonempty Riemann surface `N` admits a smooth embedding `ι : N → ℝ^Ndim`
and a smooth tubular retraction `ρ : ℝ^Ndim → N` on `Metric.thickening ε (Set.range ι)`. -/
theorem exists_smooth_embed_retract (N : Type) [TopologicalSpace N] [T2Space N]
    [CompactSpace N] [Nonempty N] [ChartedSpace ℂ N] [IsManifold 𝓘(ℂ, ℂ) ω N] :
    ∃ (Ndim : ℕ) (ι : N → EuclideanSpace ℝ (Fin Ndim)) (ρ : EuclideanSpace ℝ (Fin Ndim) → N)
      (ε : ℝ), 0 < ε ∧
      ContMDiff 𝓘(ℝ, ℂ) 𝓘(ℝ, EuclideanSpace ℝ (Fin Ndim)) ∞ ι ∧
      ContMDiffOn 𝓘(ℝ, EuclideanSpace ℝ (Fin Ndim)) 𝓘(ℝ, ℂ) ∞ ρ
        (Metric.thickening ε (Set.range ι)) ∧
      ∀ z : N, ρ (ι z) = z := by
  haveI : SecondCountableTopology N :=
    ImplicitAtlas.Impl.Full.MC.BrokenPairAtlas.Topo.secondCountable_charted ℂ N
  haveI : IsManifold 𝓘(ℝ, VFC.Rn 2) ∞ (Rn2Wrap N) := Rn2Wrap.isManifold_rn2
  obtain ⟨Ndim, f, hf_sm, hf_inj, hf_imm⟩ :=
    ImplicitAtlas.Impl.Full.XP.Completion.SteenrodAndComparison.NeighborhoodShadow.Cofinal.WhitneyEmbed.proved
      (Rn2Wrap N) 2
  obtain ⟨ε, proj, hε, hproj_left, hproj_sm, -, -⟩ :=
    ImplicitAtlas.Impl.Full.XP.Completion.SteenrodAndComparison.NeighborhoodShadow.Cofinal.TubularProj.proved
      (Rn2Wrap N) 2 Ndim f hf_sm hf_inj hf_imm
  let ι : N → EuclideanSpace ℝ (Fin Ndim) := fun z => f ⟨z⟩
  let ρ : EuclideanSpace ℝ (Fin Ndim) → N := fun y => (proj y).val
  have hrange : Set.range ι = Set.range f := by
    ext y
    constructor
    · rintro ⟨z, rfl⟩; exact ⟨⟨z⟩, rfl⟩
    · rintro ⟨⟨z⟩, rfl⟩; exact ⟨z, rfl⟩
  refine ⟨Ndim, ι, ρ, ε, hε, hf_sm.comp Rn2Wrap.contMDiff_mk, ?_, fun z => ?_⟩
  · rw [hrange]
    exact Rn2Wrap.contMDiff_val.comp_contMDiffOn hproj_sm
  · exact congrArg Rn2Wrap.val (hproj_left ⟨z⟩)

end ImplicitAtlas.Impl.Full.GW.AtlasRegularity.SmoothOrientChart.Banach.Sol.Core.Triv
