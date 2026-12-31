import ImplicitAtlas.Specs.Full.GW.TameGeometry
import ImplicitAtlas.Impl.Full.XP.Completion.SteenrodAndComparison.NeighborhoodShadow.Cofinal.WhitneyEmbed.Basic
import ImplicitAtlas.Impl.Full.XP.Completion.SteenrodAndComparison.NeighborhoodShadow.Cofinal.TubularProj.Basic

/-!
# Smooth Tubular Retraction and Globally Smooth Collar Map

Constructs `SmoothRetractData E X` on any nonempty compact smooth manifold `X` modeled on `E`
(with a metric), and defines the globally smooth collar interpolation `collarMap R g₀ g₁`
between nearby smooth loops.
-/

noncomputable section

open scoped Classical Topology Manifold ContDiff
open Filter Set

namespace ImplicitAtlas.Impl.Full.XP.Completion.HamiltonianFloer.TrajCompactEnergyBound.SmoothRetract

open ImplicitAtlas.Full

/-- Smooth Euclidean embedding and tubular projection for a manifold `X` modeled on `E`. -/
structure SmoothRetractData (E X : Type) [NormedAddCommGroup E] [NormedSpace ℝ E]
    [TopologicalSpace X] [ChartedSpace E X] where
  dim : ℕ
  embed : X → EuclideanSpace ℝ (Fin dim)
  eps : ℝ
  proj : EuclideanSpace ℝ (Fin dim) → X
  eps_pos : 0 < eps
  smooth_embed : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, EuclideanSpace ℝ (Fin dim)) ∞ embed
  proj_embed : ∀ x : X, proj (embed x) = x
  smoothOn_proj : ContMDiffOn 𝓘(ℝ, EuclideanSpace ℝ (Fin dim)) 𝓘(ℝ, E) ∞ proj
    (Metric.thickening eps (Set.range embed))

/-- Construct `SmoothRetractData E X` on any nonempty closed symplectic metric manifold `M`. -/
theorem exists_smoothRetract
    (E : Type) [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    (X : Type) [MetricSpace X] [ChartedSpace E X]
    (M : GW.ClosedSymplectic E X) [Nonempty X] :
    Nonempty (SmoothRetractData E X) := by
  haveI : CompactSpace X := M.compact
  haveI : T2Space X := M.hausdorff
  haveI : IsManifold 𝓘(ℝ, E) ∞ X := M.symp.manifold
  let n : ℕ := Module.finrank ℝ E
  let φ : E ≃L[ℝ] VFC.Rn n :=
    (((Module.finBasis ℝ E).equivFun).trans
      (EuclideanSpace.equiv (Fin n) ℝ).symm.toLinearEquiv).toContinuousLinearEquiv
  let cs : ChartedSpace (VFC.Rn n) X :=
    { atlas := (fun e : PartialHomeomorph X E => e.trans φ.toHomeomorph.toPartialHomeomorph) ''
        atlas E X
      chartAt := fun y => (chartAt E y).trans φ.toHomeomorph.toPartialHomeomorph
      mem_chart_source := fun y => ⟨mem_chart_source E y, Set.mem_univ _⟩
      chart_mem_atlas := fun y => ⟨chartAt E y, chart_mem_atlas E y, rfl⟩ }
  have hman : @IsManifold ℝ _ (VFC.Rn n) _ _ (VFC.Rn n) _ 𝓘(ℝ, VFC.Rn n) ∞ X _ cs := by
    letI : ChartedSpace (VFC.Rn n) X := cs
    haveI : HasGroupoid X (contDiffGroupoid ∞ 𝓘(ℝ, VFC.Rn n)) := by
      refine ⟨?_⟩
      rintro _ _ ⟨e₁, he₁, rfl⟩ ⟨e₂, he₂, rfl⟩
      have htr : ∀ (a b : PartialHomeomorph X E), a ∈ atlas E X → b ∈ atlas E X →
          ContDiffOn ℝ ∞ ((a.trans φ.toHomeomorph.toPartialHomeomorph).symm.trans
              (b.trans φ.toHomeomorph.toPartialHomeomorph))
            ((a.trans φ.toHomeomorph.toPartialHomeomorph).symm.trans
              (b.trans φ.toHomeomorph.toPartialHomeomorph)).source := by
        intro a b ha hb
        have hab := StructureGroupoid.compatible (contDiffGroupoid ∞ 𝓘(ℝ, E)) ha hb
        have hcd : ContDiffOn ℝ ∞ (a.symm.trans b) (a.symm.trans b).source := by
          simpa [contDiffGroupoid, contDiffPregroupoid, modelWithCornersSelf_coe,
            modelWithCornersSelf_coe_symm] using hab.1
        have hmaps : Set.MapsTo φ.symm
            ((a.trans φ.toHomeomorph.toPartialHomeomorph).symm.trans
              (b.trans φ.toHomeomorph.toPartialHomeomorph)).source
            (a.symm.trans b).source := fun _ ⟨⟨_, h1⟩, h2, _⟩ => ⟨h1, h2⟩
        exact ((φ.contDiff.contDiffOn).comp (hcd.comp φ.symm.contDiff.contDiffOn hmaps)
          (fun _ _ => Set.mem_univ _)).congr fun _ _ => rfl
      refine ⟨?_, ?_⟩
      · simpa [contDiffPregroupoid, modelWithCornersSelf_coe, modelWithCornersSelf_coe_symm] using
          htr e₁ e₂ he₁ he₂
      · simpa [contDiffPregroupoid, modelWithCornersSelf_coe, modelWithCornersSelf_coe_symm] using
          htr e₂ e₁ he₂ he₁
    exact ⟨⟩
  have hid_to : @ContMDiff ℝ _ E _ _ E _ 𝓘(ℝ, E) X _ ‹ChartedSpace E X›
      (VFC.Rn n) _ _ (VFC.Rn n) _ 𝓘(ℝ, VFC.Rn n) X _ cs ∞ id := fun x => by
    rw [contMDiffAt_iff]
    refine ⟨continuousAt_id, ?_⟩
    have hmem : (chartAt E x) x ∈ (chartAt E x).target := (chartAt E x).map_source (mem_chart_source E x)
    have hev : (fun v => (cs.chartAt x) ((chartAt E x).symm v)) =ᶠ[𝓝 ((chartAt E x) x)] φ := by
      filter_upwards [(chartAt E x).open_target.mem_nhds hmem] with v hv
      simp only [cs, PartialHomeomorph.trans_apply, ContinuousLinearEquiv.coe_toHomeomorph,
        Homeomorph.toPartialHomeomorph_apply, (chartAt E x).right_inv hv]
    simpa [extChartAt, PartialEquiv.trans_apply, modelWithCornersSelf_coe,
      modelWithCornersSelf_coe_symm] using
      (φ.contDiff.contDiffAt.congr_of_eventuallyEq hev).contDiffWithinAt
  have hid_from : @ContMDiff ℝ _ (VFC.Rn n) _ _ (VFC.Rn n) _ 𝓘(ℝ, VFC.Rn n) X _ cs
      E _ _ E _ 𝓘(ℝ, E) X _ ‹ChartedSpace E X› ∞ id := fun x => by
    rw [contMDiffAt_iff]
    refine ⟨continuousAt_id, ?_⟩
    have hmem : (cs.chartAt x) x ∈ (cs.chartAt x).target :=
      (cs.chartAt x).map_source (cs.mem_chart_source x)
    have hev : (fun v => (chartAt E x) ((cs.chartAt x).symm v)) =ᶠ[𝓝 ((cs.chartAt x) x)] φ.symm := by
      filter_upwards [(cs.chartAt x).open_target.mem_nhds hmem] with v hv
      have hv' : φ.symm v ∈ (chartAt E x).target := hv.2
      change (chartAt E x) ((chartAt E x).symm (φ.symm v)) = φ.symm v
      exact (chartAt E x).right_inv hv'
    simpa [extChartAt, PartialEquiv.trans_apply, modelWithCornersSelf_coe,
      modelWithCornersSelf_coe_symm] using
      (φ.symm.contDiff.contDiffAt.congr_of_eventuallyEq hev).contDiffWithinAt
  obtain ⟨N, f, hf_smooth, hf_inj, hf_imm⟩ :=
    @ImplicitAtlas.Impl.Full.XP.Completion.SteenrodAndComparison.NeighborhoodShadow.Cofinal.WhitneyEmbed.proved
      X _ M.hausdorff inferInstance M.compact n cs hman
  obtain ⟨ε, proj, hε_pos, hproj_left, hproj_smooth, _, _⟩ :=
    @ImplicitAtlas.Impl.Full.XP.Completion.SteenrodAndComparison.NeighborhoodShadow.Cofinal.TubularProj.proved
      X _ M.hausdorff inferInstance M.compact _ n N cs hman f hf_smooth hf_inj hf_imm
  exact ⟨{
    dim := N
    embed := f
    eps := ε
    proj := proj
    eps_pos := hε_pos
    smooth_embed := hf_smooth.comp hid_to
    proj_embed := hproj_left
    smoothOn_proj := hid_from.comp_contMDiffOn hproj_smooth
  }⟩

section Collar

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
variable {X : Type} [TopologicalSpace X] [ChartedSpace E X]

/-- Globally smooth collar interpolation between two loops `g₀, g₁ : ℝ → X` using `sin (π/2 * s)`. -/
def collarSeg (R : SmoothRetractData E X) (g₀ g₁ : ℝ → X) (p : ℝ × ℝ) :
    EuclideanSpace ℝ (Fin R.dim) :=
  (1 - Real.sin (Real.pi / 2 * p.2)) • R.embed (g₀ p.1) +
    Real.sin (Real.pi / 2 * p.2) • R.embed (g₁ p.1)

def collarMap (R : SmoothRetractData E X) (g₀ g₁ : ℝ → X) (p : ℝ × ℝ) : X :=
  R.proj (collarSeg R g₀ g₁ p)

theorem collarMap_zero (R : SmoothRetractData E X) (g₀ g₁ : ℝ → X) (t : ℝ) :
    collarMap R g₀ g₁ (t, 0) = g₀ t := by
  simp [collarMap, collarSeg, R.proj_embed]

theorem collarMap_one (R : SmoothRetractData E X) (g₀ g₁ : ℝ → X) (t : ℝ) :
    collarMap R g₀ g₁ (t, 1) = g₁ t := by
  simp [collarMap, collarSeg, Real.sin_pi_div_two, R.proj_embed]

theorem collarMap_periodic (R : SmoothRetractData E X) {g₀ g₁ : ℝ → X}
    (h₀ : ∀ t, g₀ (t + 2 * Real.pi) = g₀ t) (h₁ : ∀ t, g₁ (t + 2 * Real.pi) = g₁ t)
    (t s : ℝ) : collarMap R g₀ g₁ (t + 2 * Real.pi, s) = collarMap R g₀ g₁ (t, s) := by
  simp [collarMap, collarSeg, h₀, h₁]

theorem dist_collarSeg_le (R : SmoothRetractData E X) (g₀ g₁ : ℝ → X) (p : ℝ × ℝ) :
    dist (collarSeg R g₀ g₁ p) (R.embed (g₀ p.1)) ≤
      dist (R.embed (g₀ p.1)) (R.embed (g₁ p.1)) := by
  rw [dist_eq_norm, dist_eq_norm]
  have hsub : collarSeg R g₀ g₁ p - R.embed (g₀ p.1) =
      Real.sin (Real.pi / 2 * p.2) • (R.embed (g₁ p.1) - R.embed (g₀ p.1)) := by
    unfold collarSeg; module
  rw [hsub, norm_smul, Real.norm_eq_abs, norm_sub_rev]
  calc |Real.sin (Real.pi / 2 * p.2)| * ‖R.embed (g₀ p.1) - R.embed (g₁ p.1)‖
      ≤ 1 * ‖R.embed (g₀ p.1) - R.embed (g₁ p.1)‖ :=
        mul_le_mul_of_nonneg_right (Real.abs_sin_le_one _) (norm_nonneg _)
    _ = ‖R.embed (g₀ p.1) - R.embed (g₁ p.1)‖ := one_mul _

theorem collarSeg_mem_thickening (R : SmoothRetractData E X) {g₀ g₁ : ℝ → X}
    (hd : ∀ t, dist (R.embed (g₀ t)) (R.embed (g₁ t)) < R.eps) (p : ℝ × ℝ) :
    collarSeg R g₀ g₁ p ∈ Metric.thickening R.eps (Set.range R.embed) := by
  rw [Metric.mem_thickening_iff]
  exact ⟨R.embed (g₀ p.1), mem_range_self _, lt_of_le_of_lt (dist_collarSeg_le R g₀ g₁ p) (hd p.1)⟩

theorem collarSeg_mem_cthickening (R : SmoothRetractData E X) {g₀ g₁ : ℝ → X} {δ : ℝ}
    (hd : ∀ t, dist (R.embed (g₀ t)) (R.embed (g₁ t)) ≤ δ) (p : ℝ × ℝ) :
    collarSeg R g₀ g₁ p ∈ Metric.cthickening δ (Set.range R.embed) := by
  rw [Metric.mem_cthickening_iff]
  refine le_trans (EMetric.infEdist_le_edist_of_mem (mem_range_self (g₀ p.1))) ?_
  rw [edist_dist]
  exact ENNReal.ofReal_le_ofReal (le_trans (dist_collarSeg_le R g₀ g₁ p) (hd p.1))

theorem collarMap_smooth (R : SmoothRetractData E X) {g₀ g₁ : ℝ → X}
    (hg₀ : ContMDiff 𝓘(ℝ, ℝ) 𝓘(ℝ, E) ∞ g₀) (hg₁ : ContMDiff 𝓘(ℝ, ℝ) 𝓘(ℝ, E) ∞ g₁)
    (hd : ∀ t, dist (R.embed (g₀ t)) (R.embed (g₁ t)) < R.eps) :
    ContMDiff 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, E) ∞ (collarMap R g₀ g₁) := by
  have he₀ : ContDiff ℝ ∞ (R.embed ∘ g₀) := contMDiff_iff_contDiff.mp (R.smooth_embed.comp hg₀)
  have he₁ : ContDiff ℝ ∞ (R.embed ∘ g₁) := contMDiff_iff_contDiff.mp (R.smooth_embed.comp hg₁)
  have hsin : ContDiff ℝ ∞ (fun p : ℝ × ℝ => Real.sin (Real.pi / 2 * p.2)) :=
    Real.contDiff_sin.comp (contDiff_const.mul contDiff_snd)
  have hseg : ContDiff ℝ ∞ (collarSeg R g₀ g₁) :=
    ((contDiff_const.sub hsin).smul (he₀.comp contDiff_fst)).add
      (hsin.smul (he₁.comp contDiff_fst))
  exact R.smoothOn_proj.comp_contMDiff hseg.contMDiff (collarSeg_mem_thickening R hd)

end Collar

end ImplicitAtlas.Impl.Full.XP.Completion.HamiltonianFloer.TrajCompactEnergyBound.SmoothRetract
end
