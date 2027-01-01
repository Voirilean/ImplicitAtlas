import ImplicitAtlas.Impl.Full.XP.Completion.SteenrodAndComparison.SectionComparisonProof.Match.Core.Agreement.Perturbation.Port.Geometry_ZeroChartTransport

/-!
Local parametrizations of a regular zero set, and the smoothness of the transition maps.

`zero_chart_transport` parametrizes the zero set near each zero by an open piece of `ℝ^d`,
smoothly into the base, with injective chart derivative at the centre.  Shrinking the source we
may assume that a fixed left inverse `P` of that derivative stays a left inverse up to a unit
everywhere on the source.  The inverse function theorem applied to `P ∘ (chart ∘ φ_y)` then
shows that every transition map `φ_y⁻¹ ∘ φ_x` is smooth.
-/

open VFC Bundle
open scoped Manifold ContDiff Topology

noncomputable section

namespace ImplicitAtlas.Impl.Full.XP.Completion.SteenrodAndComparison.SectionComparisonProof.Match.Core.Agreement.ShadowRegPoly

variable {B : Type} [TopologicalSpace B] {n d : ℕ} [ChartedSpace (VFC.Rn n) B]
  [IsManifold 𝓘(ℝ, VFC.Rn n) ∞ B] {Z : Type} [TopologicalSpace Z]

/-- A parametrization of `Z` near `z`, read through `ι` in the chart of `B` at `ι z`. -/
structure Param (ι : Z → B) (n d : ℕ) [ChartedSpace (VFC.Rn n) B] (z : Z) where
  φ : PartialHomeomorph (VFC.Rn d) Z
  P : VFC.Rn n →L[ℝ] VFC.Rn d
  zero_mem : (0 : VFC.Rn d) ∈ φ.source
  zero : φ 0 = z
  smooth : ContMDiffOn 𝓘(ℝ, VFC.Rn d) 𝓘(ℝ, VFC.Rn n) ∞ (fun y => ι (φ y)) φ.source
  mem_chart : ∀ y ∈ φ.source, ι (φ y) ∈ (chartAt (VFC.Rn n) (ι z)).source
  unit : ∀ y ∈ φ.source,
    IsUnit (P.comp (fderiv ℝ (fun w => chartAt (VFC.Rn n) (ι z) (ι (φ w))) y))

theorem contDiffAt_read {ι : Z → B} {x : Z} (a : Param ι n d x) (z : Z) (w : VFC.Rn d)
    (hw : w ∈ a.φ.source) (hm : ι (a.φ w) ∈ (chartAt (VFC.Rn n) (ι z)).source) :
    ContDiffAt ℝ ∞ (fun v => chartAt (VFC.Rn n) (ι z) (ι (a.φ v))) w := by
  have h1 : ContMDiffAt 𝓘(ℝ, VFC.Rn d) 𝓘(ℝ, VFC.Rn n) ∞ (fun y => ι (a.φ y)) w :=
    a.smooth.contMDiffAt (a.φ.open_source.mem_nhds hw)
  have h2 : ContMDiffAt 𝓘(ℝ, VFC.Rn n) 𝓘(ℝ, VFC.Rn n) ∞ (chartAt (VFC.Rn n) (ι z))
      (ι (a.φ w)) :=
    contMDiffOn_chart.contMDiffAt ((chartAt (VFC.Rn n) (ι z)).open_source.mem_nhds hm)
  exact (h2.comp w h1).contDiffAt

theorem contDiffAt_transition {ι : Z → B} {x y : Z} (a : Param ι n d x) (b : Param ι n d y)
    (w0 : VFC.Rn d) (hw : w0 ∈ a.φ.source) (hw' : a.φ w0 ∈ b.φ.target) :
    ContDiffAt ℝ ∞ (fun w => b.φ.symm (a.φ w)) w0 := by
  set v0 : VFC.Rn d := b.φ.symm (a.φ w0) with hv0def
  have hv0 : v0 ∈ b.φ.source := b.φ.map_target hw'
  have hbv : b.φ v0 = a.φ w0 := b.φ.right_inv hw'
  set g : VFC.Rn d → VFC.Rn n := fun v => chartAt (VFC.Rn n) (ι y) (ι (b.φ v)) with hg
  have hgs : ContDiffAt ℝ ∞ g v0 := contDiffAt_read b y v0 hv0 (b.mem_chart v0 hv0)
  set h : VFC.Rn d → VFC.Rn d := fun v => b.P (g v) with hh
  have hn : (1 : WithTop ℕ∞) ≤ ∞ := by exact_mod_cast le_top
  have hhs : ContDiffAt ℝ ∞ h v0 := b.P.contDiff.contDiffAt.comp v0 hgs
  have hd : HasFDerivAt h (b.P.comp (fderiv ℝ g v0)) v0 :=
    b.P.hasFDerivAt.comp v0 (hgs.differentiableAt hn).hasFDerivAt
  obtain ⟨u, hu⟩ := b.unit v0 hv0
  have he : (ContinuousLinearEquiv.unitsEquiv ℝ (VFC.Rn d) u : VFC.Rn d →L[ℝ] VFC.Rn d) =
      b.P.comp (fderiv ℝ g v0) := by
    rw [hg, ← hu]
    rfl
  rw [← he] at hd
  have hinvs : ContDiffAt ℝ ∞ (hhs.localInverse hd hn) (h v0) := hhs.to_localInverse hd hn
  have hleft : ∀ᶠ v in 𝓝 v0, hhs.localInverse hd hn (h v) = v :=
    (hhs.hasStrictFDerivAt' hd hn).eventually_left_inverse
  have hτ : ContinuousAt (fun w => b.φ.symm (a.φ w)) w0 :=
    (b.φ.continuousAt_symm hw').comp (a.φ.continuousAt hw)
  have hmem : ∀ᶠ w in 𝓝 w0, a.φ w ∈ b.φ.target :=
    (a.φ.continuousAt hw).eventually_mem (b.φ.open_target.mem_nhds hw')
  have heq : (fun w => b.φ.symm (a.φ w)) =ᶠ[𝓝 w0]
      fun w => hhs.localInverse hd hn (b.P (chartAt (VFC.Rn n) (ι y) (ι (a.φ w)))) := by
    filter_upwards [hτ.eventually hleft, hmem] with w h1 h2
    have h3 : h (b.φ.symm (a.φ w)) = b.P (chartAt (VFC.Rn n) (ι y) (ι (a.φ w))) := by
      simp only [hh, hg]
      rw [b.φ.right_inv h2]
    rw [← h3]
    exact h1.symm
  have hm0 : ι (a.φ w0) ∈ (chartAt (VFC.Rn n) (ι y)).source := by
    rw [← hbv]
    exact b.mem_chart v0 hv0
  have hin : ContDiffAt ℝ ∞ (fun w => b.P (chartAt (VFC.Rn n) (ι y) (ι (a.φ w)))) w0 :=
    b.P.contDiff.contDiffAt.comp w0 (contDiffAt_read a y w0 hw hm0)
  have hval : b.P (chartAt (VFC.Rn n) (ι y) (ι (a.φ w0))) = h v0 := by
    simp only [hh, hg]
    rw [hbv]
  rw [← hval] at hinvs
  exact (hinvs.comp w0 hin).congr_of_eventuallyEq heq

section Zeros

variable [T2Space B] {r : ℕ} {E : B → Type} [∀ x, AddCommGroup (E x)] [∀ x, Module ℝ (E x)]
  [TopologicalSpace (TotalSpace (VFC.Rn r) E)] [∀ x, TopologicalSpace (E x)]
  [FiberBundle (VFC.Rn r) E] [VectorBundle ℝ (VFC.Rn r) E]
  [ContMDiffVectorBundle ∞ (VFC.Rn r) E 𝓘(ℝ, VFC.Rn n)]

theorem exists_param (s : VFC.Sec n r E) (hd : d + r = n) (hc : IsCompact (VFC.zeros s))
    (hreg : VFC.regular s) (x : ↥(VFC.zeros s)) :
    Nonempty (Param (Subtype.val : ↥(VFC.zeros s) → B) n d x) := by
  obtain ⟨φ, h0, hφx, hsm, hinj, _⟩ := XT3PertGen.zero_chart_transport s d hd hc hreg x
  set c : PartialHomeomorph B (VFC.Rn n) := chartAt (VFC.Rn n) x.val with hcdef
  set g : VFC.Rn d → VFC.Rn n := fun y => c (φ y).val with hg
  set W : Set (VFC.Rn d) := φ.source ∩ (fun y => (φ y).val) ⁻¹' c.source with hW
  have hWo : IsOpen W := hsm.continuousOn.isOpen_inter_preimage φ.open_source c.open_source
  have hgW : ContDiffOn ℝ ∞ g W := by
    intro y hy
    have h1 : ContMDiffAt 𝓘(ℝ, VFC.Rn d) 𝓘(ℝ, VFC.Rn n) ∞ (fun y => (φ y).val) y :=
      hsm.contMDiffAt (φ.open_source.mem_nhds hy.1)
    have h2 : ContMDiffAt 𝓘(ℝ, VFC.Rn n) 𝓘(ℝ, VFC.Rn n) ∞ c (φ y).val :=
      contMDiffOn_chart.contMDiffAt (c.open_source.mem_nhds hy.2)
    exact (h2.comp y h1).contDiffAt.contDiffWithinAt
  obtain ⟨Q, hQ⟩ := LinearMap.exists_leftInverse_of_injective (fderiv ℝ g 0).toLinearMap
    (LinearMap.ker_eq_bot.2 hinj)
  set P : VFC.Rn n →L[ℝ] VFC.Rn d := LinearMap.toContinuousLinearMap Q with hP
  set V : Set (VFC.Rn d) := W ∩ (fun y => P.comp (fderiv ℝ g y)) ⁻¹' {L | IsUnit L} with hV
  have hn : (1 : WithTop ℕ∞) ≤ ∞ := by exact_mod_cast le_top
  have hVo : IsOpen V :=
    (continuousOn_const.clm_comp (hgW.continuousOn_fderiv_of_isOpen hWo hn)).isOpen_inter_preimage
      hWo Units.isOpen
  have h0W : (0 : VFC.Rn d) ∈ W := by
    refine ⟨h0, ?_⟩
    show (φ 0).val ∈ c.source
    rw [hφx]
    exact mem_chart_source _ _
  have h0V : (0 : VFC.Rn d) ∈ V := by
    refine ⟨h0W, ?_⟩
    show IsUnit (P.comp (fderiv ℝ g 0))
    have : P.comp (fderiv ℝ g 0) = 1 := by
      ext1 v
      exact LinearMap.congr_fun hQ v
    rw [this]
    exact isUnit_one
  have hsub : (φ.restrOpen V hVo).source ⊆ V := by
    rw [PartialHomeomorph.restrOpen_source]
    exact Set.inter_subset_right
  exact ⟨{ φ := φ.restrOpen V hVo
           P := P
           zero_mem := by
             rw [PartialHomeomorph.restrOpen_source]
             exact ⟨h0, h0V⟩
           zero := hφx
           smooth := hsm.mono (by
             rw [PartialHomeomorph.restrOpen_source]
             exact Set.inter_subset_left)
           mem_chart := fun y hy => (hsub hy).1.2
           unit := fun y hy => (hsub hy).2 }⟩

end Zeros

end ImplicitAtlas.Impl.Full.XP.Completion.SteenrodAndComparison.SectionComparisonProof.Match.Core.Agreement.ShadowRegPoly
