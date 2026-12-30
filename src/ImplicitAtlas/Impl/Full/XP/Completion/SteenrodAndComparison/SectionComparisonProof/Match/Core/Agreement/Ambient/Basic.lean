import ImplicitAtlas.Specs.Full.XP.Completion.SectionMatchAgreeParts
import VirtualFundamentalClass.Specs.ZeroChartLocalEquation
import VirtualFundamentalClass.Impl.Geometry.SubmersionParametrization
import VirtualFundamentalClass.Impl.Geometry.SurjectiveKernelSign
import VirtualFundamentalClass.Impl.Orientation.ZeroSign.KernelCompare.Main
import VirtualFundamentalClass.Impl.Orientation.ZeroSign.KernelConstant.Main
import VirtualFundamentalClass.Impl.Orientation.ZeroSign.ChartTransition.Main
import VirtualFundamentalClass.Impl.Orientation.ZeroSign.ChartChange.KernelTransport.Main
import VirtualFundamentalClass.Impl.Homology.SimplexOrientationSheet
import VirtualFundamentalClass.Impl.Homology.PunctureCongruence
import VirtualFundamentalClass.Impl.Homology.CompactOrientationTheorem
import VirtualFundamentalClass.Impl.Homology.RelativeRestrictions

/-!
# Ambient class agreement for realizing perturbation classes (Prop. 5.3.4)

We prove `RealizationAmbientAgree` for an arbitrary Hausdorff manifold `B` without assuming
`CompactSpace B` or `SecondCountableTopology B`, using only compactness of `VFC.zeros s` and
the `VFC.perturbations s` hypothesis.

Given `W₀ := ⟨Set.univ, isOpen_univ, Set.subset_univ _⟩`, `hpert.1 W₀` supplies a perturbation
`q` localized in `Set.univ`, so `s' := s + q` is regular and has compact zero set
`zeros s' ⊆ zeros s ∪ closure {x | q x ≠ 0}`.  The local chart and orientation arguments of
`virtual-fundamental-class` (`section_local_equation`, `zero_chart_transport`,
`zero_chart_immersion_near`, `orientedPair_chart_transports`, `localEq_change_at_zero`,
`zeroChart_base_derivative_change`, `zero_chart_sign_near`) are purely local on `B` and require
neither compactness nor second countability of `B`.  They endow `X := ↥(zeros s')` with an atlas
of `ℝ^d`-charts; since `X` is compact and Hausdorff, a finite subcover by `ℝ^d`-charts makes `X`
second-countable, allowing direct application of `VFC.at_point_congruence`,
`VFC.simplex_orientation_sheet`, and `VFC.compact_orientation_class` to obtain a fundamental
class `c` of `s'`.  Then any two realizing classes `v, w` satisfy
`v.val W₀ = VFC.rep d s q W₀ hq c = w.val W₀`, hence `VFC.ambient s v = VFC.ambient s w`.
-/

open Filter CategoryTheory TopCat Bundle AlgebraicTopology
open scoped Manifold ContDiff Topology TensorProduct
open ImplicitAtlas ImplicitAtlas.Full ImplicitAtlas.Full.SA

noncomputable section

namespace ImplicitAtlas.Impl.Full.XP.Completion.SteenrodAndComparison.SectionComparisonProof.Match.Core.Agreement.Ambient

set_option maxHeartbeats 1000000
set_option linter.unusedSectionVars false

section LocalZeroCharts

variable {B : Type} [TopologicalSpace B] [T2Space B]
  {n r : ℕ} [ChartedSpace (VFC.Rn n) B] [IsManifold 𝓘(ℝ, VFC.Rn n) ∞ B]
  {E : B → Type} [∀ x, AddCommGroup (E x)] [∀ x, Module ℝ (E x)]
  [TopologicalSpace (TotalSpace (VFC.Rn r) E)] [∀ x, TopologicalSpace (E x)]
  [FiberBundle (VFC.Rn r) E] [VectorBundle ℝ (VFC.Rn r) E]
  [ContMDiffVectorBundle ∞ (VFC.Rn r) E 𝓘(ℝ, VFC.Rn n)]

/-- The zero set of any smooth section is closed in `B`. -/
private theorem isClosed_zeros (s : VFC.Sec n r E) : IsClosed (VFC.zeros s) := by
  have hs : Continuous (fun x => TotalSpace.mk' (VFC.Rn r) x (s x)) :=
    s.contMDiff_toFun.continuous
  have hz : Continuous (fun x : B => TotalSpace.mk' (VFC.Rn r) x (0 : E x)) :=
    (0 : VFC.Sec n r E).contMDiff_toFun.continuous
  rw [← isOpen_compl_iff, isOpen_iff_mem_nhds]
  intro x hx
  let e := trivializationAt (VFC.Rn r) E x
  let S := fun y => TotalSpace.mk' (VFC.Rn r) y (s y)
  let Z := fun y : B => TotalSpace.mk' (VFC.Rn r) y (0 : E y)
  have hS : S x ∈ e.source :=
    e.mem_source.mpr (FiberBundle.mem_baseSet_trivializationAt (VFC.Rn r) E x)
  have hZ : Z x ∈ e.source :=
    e.mem_source.mpr (FiberBundle.mem_baseSet_trivializationAt (VFC.Rn r) E x)
  have hne : e (S x) ≠ e (Z x) := by
    intro he
    apply hx
    have := e.injOn hS hZ he
    simpa [VFC.zeros, S, Z, TotalSpace.mk'] using this
  have h1 : ContinuousAt (fun y => e (S y)) x :=
    (e.continuousAt hS).comp hs.continuousAt
  have h2 : ContinuousAt (fun y => e (Z y)) x :=
    (e.continuousAt hZ).comp hz.continuousAt
  have hpair : ContinuousAt (fun y => (e (S y), e (Z y))) x := h1.prod h2
  have hev : ∀ᶠ y in nhds x, e (S y) ≠ e (Z y) :=
    hpair.preimage_mem_nhds (isClosed_diagonal.isOpen_compl.mem_nhds hne)
  filter_upwards [hev] with y hy
  intro hy0
  apply hy
  change s y = 0 at hy0
  simp [S, Z, hy0]

/-- Local equation of `s` at a zero `x`, without compactness or second countability of `B`. -/
private theorem section_local_equation_loc (s : VFC.Sec n r E) (x : ↥(VFC.zeros s)) :
    let c := chartAt (VFC.Rn n) x.val
    let u₀ := c x.val
    ∃ F : VFC.Rn n → VFC.Rn r, F u₀ = 0 ∧ fderiv ℝ F u₀ = VFC.vertical s x.val ∧
      ∀ᶠ u in 𝓝 u₀, ContDiffAt ℝ ∞ F u ∧ (F u = 0 ↔ c.symm u ∈ VFC.zeros s) := by
  intro c u₀
  let e := trivializationAt (VFC.Rn r) E x.val
  let σ : B → TotalSpace (VFC.Rn r) E := fun y => TotalSpace.mk' (VFC.Rn r) y (s y)
  let F : VFC.Rn n → VFC.Rn r := fun u => (e (σ (c.symm u))).2
  have hx : x.val ∈ c.source := mem_chart_source _ _
  have hu : u₀ ∈ c.target := c.map_source hx
  have he : x.val ∈ e.baseSet := FiberBundle.mem_baseSet_trivializationAt _ _ _
  have hzero (y : B) (hy : y ∈ e.baseSet) :
      (e (σ y)).2 = 0 ↔ y ∈ VFC.zeros s :=
    (e.continuousLinearEquivAt ℝ y hy).map_eq_zero_iff
  refine ⟨F, ?_, rfl, ?_⟩
  · unfold F u₀
    rw [c.left_inv hx]
    exact (hzero x.val he).mpr x.property
  · have hs : ContMDiff 𝓘(ℝ, VFC.Rn n) (𝓘(ℝ, VFC.Rn n).prod 𝓘(ℝ, VFC.Rn r)) ∞ σ :=
      s.contMDiff_toFun
    have hc : Filter.Tendsto c.symm (𝓝 u₀) (𝓝 x.val) := by
      simpa only [u₀, c.left_inv hx] using (c.continuousAt_symm hu).tendsto
    filter_upwards [c.open_target.mem_nhds hu, hc (e.open_baseSet.mem_nhds he)] with u hu' he'
    refine ⟨?_, hzero _ he'⟩
    have h1 : ContMDiffAt 𝓘(ℝ, VFC.Rn n) 𝓘(ℝ, VFC.Rn n) ∞ c.symm u :=
      contMDiffOn_chart_symm.contMDiffAt (c.open_target.mem_nhds hu')
    have hmem : σ (c.symm u) ∈ e.source := e.mem_source.mpr he'
    have h2 : ContMDiffAt (𝓘(ℝ, VFC.Rn n).prod 𝓘(ℝ, VFC.Rn r))
        (𝓘(ℝ, VFC.Rn n).prod 𝓘(ℝ, VFC.Rn r)) ∞ e (σ (c.symm u)) :=
      e.contMDiffOn.contMDiffAt (e.open_source.mem_nhds hmem)
    exact ((h2.comp (f := σ ∘ c.symm) u ((hs _).comp (f := c.symm) u h1)).snd).contDiffAt

/-- Local chart transport at a zero of a regular section, without global compactness or
second countability of `B`. -/
private theorem zero_chart_transport_loc (s : VFC.Sec n r E) (d : ℕ) (hd : d + r = n)
    (hreg : VFC.regular s) (x : ↥(VFC.zeros s)) :
    ∃ φ : PartialHomeomorph (VFC.Rn d) ↥(VFC.zeros s),
      0 ∈ φ.source ∧ φ 0 = x ∧
      ContMDiffOn 𝓘(ℝ, VFC.Rn d) 𝓘(ℝ, VFC.Rn n) ∞ (fun y => (φ y).val) φ.source ∧
      let A := fderiv ℝ (fun y => chartAt (VFC.Rn n) x.val (φ y).val) 0
      Function.Injective A ∧
        LinearMap.range A.toLinearMap = LinearMap.ker (VFC.vertical s x.val).toLinearMap := by
  classical
  obtain ⟨F, hF0, hFd, hFev⟩ := section_local_equation_loc s x
  set c : PartialHomeomorph B (VFC.Rn n) := chartAt (VFC.Rn n) x.val with hc
  set u₀ : VFC.Rn n := c x.val with hu₀
  have hxc : x.val ∈ c.source := mem_chart_source _ _
  have hu₀t : u₀ ∈ c.target := c.map_source hxc
  have hsurj : Function.Surjective (fderiv ℝ F u₀) := by
    rw [hFd]
    exact hreg x.val x.property
  obtain ⟨ψ, ρ, hψ0, hρ0, hρc, hψev, hψρ, hinj, hrange⟩ :=
    VFC.submersion_parametrization hd F u₀ hF0 (hFev.mono fun u hu => hu.1) hsurj
  obtain ⟨U, hUsub, hUopen, hUmem⟩ : ∃ U : Set (VFC.Rn n),
      U ⊆ {u | u ∈ c.target ∧ (F u = 0 ↔ c.symm u ∈ VFC.zeros s) ∧
        (F u = 0 → ψ (ρ u) = u)} ∧ IsOpen U ∧ u₀ ∈ U := by
    have h1 : ∀ᶠ u in 𝓝 u₀,
        u ∈ c.target ∧ (F u = 0 ↔ c.symm u ∈ VFC.zeros s) ∧ (F u = 0 → ψ (ρ u) = u) := by
      filter_upwards [c.open_target.mem_nhds hu₀t, hFev, hψρ] with u h1 h2 h3
      exact ⟨h1, h2.2, h3⟩
    obtain ⟨U, hU, hUo, hu⟩ := mem_nhds_iff.mp h1
    exact ⟨U, hU, hUo, hu⟩
  obtain ⟨V, hVsub, hVopen, hV0⟩ : ∃ V : Set (VFC.Rn d),
      V ⊆ {y | ContDiffAt ℝ ∞ ψ y ∧ F (ψ y) = 0 ∧ ρ (ψ y) = y ∧ ψ y ∈ U} ∧
      IsOpen V ∧ (0 : VFC.Rn d) ∈ V := by
    have hψc : ContinuousAt ψ 0 := hψev.self_of_nhds.1.continuousAt
    have hUn : U ∈ 𝓝 (ψ 0) := by
      rw [hψ0]
      exact hUopen.mem_nhds hUmem
    have hUψ : ∀ᶠ y in 𝓝 (0 : VFC.Rn d), ψ y ∈ U := hψc.eventually_mem hUn
    have h2 : ∀ᶠ y in 𝓝 (0 : VFC.Rn d),
        ContDiffAt ℝ ∞ ψ y ∧ F (ψ y) = 0 ∧ ρ (ψ y) = y ∧ ψ y ∈ U := by
      filter_upwards [hψev, hUψ] with y h1 h2
      exact ⟨h1.1, h1.2.1, h1.2.2, h2⟩
    obtain ⟨V, hV, hVo, hv⟩ := mem_nhds_iff.mp h2
    exact ⟨V, hV, hVo, hv⟩
  have hVψ : ∀ y ∈ V, ContDiffAt ℝ ∞ ψ y := fun y hy => (hVsub hy).1
  have hVF : ∀ y ∈ V, F (ψ y) = 0 := fun y hy => (hVsub hy).2.1
  have hVρ : ∀ y ∈ V, ρ (ψ y) = y := fun y hy => (hVsub hy).2.2.1
  have hVU : ∀ y ∈ V, ψ y ∈ U := fun y hy => (hVsub hy).2.2.2
  have hUt : ∀ u ∈ U, u ∈ c.target := fun u hu => (hUsub hu).1
  have hUz : ∀ u ∈ U, (F u = 0 ↔ c.symm u ∈ VFC.zeros s) := fun u hu => (hUsub hu).2.1
  have hUψ' : ∀ u ∈ U, F u = 0 → ψ (ρ u) = u := fun u hu => (hUsub hu).2.2
  have hmemZ : ∀ y ∈ V, c.symm (ψ y) ∈ VFC.zeros s :=
    fun y hy => (hUz _ (hVU y hy)).mp (hVF y hy)
  obtain ⟨g, hg⟩ : ∃ g : VFC.Rn d → ↥(VFC.zeros s), ∀ y ∈ V, (g y).val = c.symm (ψ y) :=
    ⟨fun y => if h : c.symm (ψ y) ∈ VFC.zeros s then ⟨c.symm (ψ y), h⟩ else x,
      fun y hy => by
        dsimp only
        rw [dif_pos (hmemZ y hy)]⟩
  obtain ⟨T, hT⟩ : ∃ T : Set ↥(VFC.zeros s),
      ∀ z, z ∈ T ↔ (z.val ∈ c.source ∧ c z.val ∈ U ∧ ρ (c z.val) ∈ V) :=
    ⟨{z | z.val ∈ c.source ∧ c z.val ∈ U ∧ ρ (c z.val) ∈ V}, fun _ => Iff.rfl⟩
  have hopenB : IsOpen (c.source ∩ c ⁻¹' (U ∩ ρ ⁻¹' V)) :=
    c.continuousOn.isOpen_inter_preimage c.open_source (hUopen.inter (hVopen.preimage hρc))
  have hTopen : IsOpen T := by
    have hTeq : T = Subtype.val ⁻¹' (c.source ∩ c ⁻¹' (U ∩ ρ ⁻¹' V)) := by
      ext z
      rw [hT]
      simp only [Set.mem_preimage, Set.mem_inter_iff, and_assoc]
    rw [hTeq]
    exact hopenB.preimage continuous_subtype_val
  have hmaps : ∀ y ∈ V, g y ∈ T := by
    intro y hy
    have ht := hUt _ (hVU y hy)
    rw [hT, hg y hy]
    refine ⟨c.map_target ht, ?_, ?_⟩
    · rw [c.right_inv ht]
      exact hVU y hy
    · rw [c.right_inv ht, hVρ y hy]
      exact hy
  have hψcont : ContinuousOn ψ V := fun y hy => (hVψ y hy).continuousAt.continuousWithinAt
  have hcont : ContinuousOn (fun y => c.symm (ψ y)) V :=
    c.continuousOn_symm.comp hψcont (fun y hy => hUt _ (hVU y hy))
  obtain ⟨φ, hφs, hφv⟩ : ∃ φ : PartialHomeomorph (VFC.Rn d) ↥(VFC.zeros s),
      φ.source = V ∧ ∀ y ∈ V, (φ y).val = c.symm (ψ y) :=
    ⟨{ toFun := g
       invFun := fun z => ρ (c z.val)
       source := V
       target := T
       map_source' := hmaps
       map_target' := fun z hz => ((hT z).mp hz).2.2
       left_inv' := by
         intro y hy
         have ht := hUt _ (hVU y hy)
         show ρ (c (g y).val) = y
         rw [hg y hy, c.right_inv ht, hVρ y hy]
       right_inv' := by
         intro z hz
         obtain ⟨hzs, hzU, hzV⟩ := (hT z).mp hz
         have hFu : F (c z.val) = 0 :=
           (hUz _ hzU).mpr (by rw [c.left_inv hzs]; exact z.property)
         apply Subtype.ext
         show (g (ρ (c z.val))).val = z.val
         rw [hg _ hzV, hUψ' _ hzU hFu, c.left_inv hzs]
       open_source := hVopen
       open_target := hTopen
       continuousOn_toFun := by
         have h1 : ContinuousOn (Subtype.val ∘ g) V :=
           hcont.congr (fun y hy => hg y hy)
         exact Topology.IsInducing.subtypeVal.continuousOn_iff.mpr h1
       continuousOn_invFun := by
         have h1 : ContinuousOn (fun z : ↥(VFC.zeros s) => c z.val) T := by
           refine c.continuousOn.comp continuous_subtype_val.continuousOn ?_
           intro z hz
           exact ((hT z).mp hz).1
         exact hρc.comp_continuousOn h1 }, rfl, hg⟩
  have hs : ContMDiffOn 𝓘(ℝ, VFC.Rn d) 𝓘(ℝ, VFC.Rn n) ∞ (fun y => c.symm (ψ y)) V := by
    intro y hy
    have h1 : ContMDiffAt 𝓘(ℝ, VFC.Rn n) 𝓘(ℝ, VFC.Rn n) ∞ c.symm (ψ y) :=
      contMDiffOn_chart_symm.contMDiffAt (c.open_target.mem_nhds (hUt _ (hVU y hy)))
    have h2 : ContMDiffAt 𝓘(ℝ, VFC.Rn d) 𝓘(ℝ, VFC.Rn n) ∞ ψ y := (hVψ y hy).contMDiffAt
    exact (h1.comp y h2).contMDiffWithinAt
  refine ⟨φ, by rw [hφs]; exact hV0, ?_, ?_, ?_⟩
  · apply Subtype.ext
    rw [hφv 0 hV0, hψ0]
    exact c.left_inv hxc
  · rw [hφs]
    exact hs.congr (fun y hy => hφv y hy)
  · have hA : fderiv ℝ (fun y => c (φ y).val) 0 = fderiv ℝ ψ 0 := by
      apply Filter.EventuallyEq.fderiv_eq
      filter_upwards [hVopen.mem_nhds hV0] with y hy
      show c (φ y).val = ψ y
      rw [hφv y hy, c.right_inv (hUt _ (hVU y hy))]
    rw [hFd] at hrange
    show Function.Injective (fderiv ℝ (fun y => c (φ y).val) 0) ∧
      LinearMap.range (fderiv ℝ (fun y => c (φ y).val) 0).toLinearMap =
        LinearMap.ker (VFC.vertical s x.val).toLinearMap
    rw [hA]
    exact ⟨hinj, hrange⟩

/-- Signed zero charts on a compact regular zero set, without compactness or second countability
of `B`. -/
private theorem regular_zero_charts_loc
    (oB : ∀ x : B, Orientation ℝ (TangentSpace 𝓘(ℝ, VFC.Rn n) x) (Fin n))
    (oE : ∀ x : B, Orientation ℝ (E x) (Fin r))
    (s : VFC.Sec n r E) (d : ℕ) (hd : d + r = n)
    (hc : IsCompact (VFC.zeros s)) (hreg : VFC.regular s) :
    VFC.regularGeometry oB oE d s := by
  refine ⟨hc, fun x => ?_⟩
  obtain ⟨φ, h0, hφx, hsm, hinj, hrange⟩ := zero_chart_transport_loc s d hd hreg x
  obtain ⟨a, ha⟩ := VFC.surjective_kernel_sign hd (VFC.vertical s x.val)
    (fderiv ℝ (fun y => chartAt (VFC.Rn n) x.val (φ y).val) 0)
    (oB x.val) (VFC.fibreOrientation oE x.val) (hreg x.val x.property) hinj hrange
  exact ⟨φ, a, h0, hφx, hsm, ha⟩

private theorem zero_chart_immersion_near_loc
    (oB : ∀ x : B, Orientation ℝ (TangentSpace 𝓘(ℝ, VFC.Rn n) x) (Fin n))
    (oE : ∀ x : B, Orientation ℝ (E x) (Fin r)) (s : VFC.Sec n r E) (d : ℕ) (hd : d + r = n)
    (hreg : VFC.regular s) (x : ↥(VFC.zeros s))
    (φ : PartialHomeomorph (VFC.Rn d) ↥(VFC.zeros s)) (a : ℚ)
    (hφ : VFC.zeroChart oB oE s x φ a) :
    ∃ V : Set (VFC.Rn d), IsOpen V ∧ 0 ∈ V ∧ V ⊆ φ.source ∧
      (∀ p ∈ V, (φ p).val ∈ (chartAt (VFC.Rn n) x.val).source ∧
        Function.Injective (fderiv ℝ (fun y => chartAt (VFC.Rn n) x.val (φ y).val) p) ∧
        LinearMap.range (fderiv ℝ (fun y => chartAt (VFC.Rn n) x.val (φ y).val) p).toLinearMap =
          LinearMap.ker
            (fderiv ℝ (VFC.localEq s x.val) (chartAt (VFC.Rn n) x.val (φ p).val)).toLinearMap) ∧
      ContinuousAt (fun p => fderiv ℝ (fun y => chartAt (VFC.Rn n) x.val (φ y).val) p) 0 ∧
      ContinuousAt (fun p =>
        fderiv ℝ (VFC.localEq s x.val) (chartAt (VFC.Rn n) x.val (φ p).val)) 0 := by
  obtain ⟨h0, hx, hsm, hinj, _⟩ := hφ
  let c := chartAt (VFC.Rn n) x.val
  let g := fun p => (φ p).val
  let ψ := fun p => c (g p)
  let F := VFC.localEq s x.val
  have hg0 : g 0 = x.val := congrArg Subtype.val hx
  have hψ0 : ψ 0 = c x.val := congrArg c hg0
  have hsource : ∀ᶠ p in 𝓝 (0 : VFC.Rn d), p ∈ φ.source := φ.open_source.mem_nhds h0
  have hg (p) (hp : p ∈ φ.source) : ContMDiffAt 𝓘(ℝ, VFC.Rn d) 𝓘(ℝ, VFC.Rn n) ∞ g p :=
    hsm.contMDiffAt (φ.open_source.mem_nhds hp)
  have hchart : ∀ᶠ p in 𝓝 (0 : VFC.Rn d), g p ∈ c.source :=
    (hg 0 h0).continuousAt.eventually (c.open_source.eventually_mem (by
      rw [hg0]; exact mem_chart_source _ _))
  have hψ : ∀ᶠ p in 𝓝 (0 : VFC.Rn d), ContDiffAt ℝ ∞ ψ p := by
    filter_upwards [hsource, hchart] with p hp hc
    have hch : ContMDiffAt 𝓘(ℝ, VFC.Rn n) 𝓘(ℝ, VFC.Rn n) ∞ c (g p) :=
      contMDiffOn_chart.contMDiffAt (c.open_source.mem_nhds hc)
    exact (hch.comp p (hg p hp)).contDiffAt
  have hF : ∀ᶠ u in 𝓝 (ψ 0), ContDiffAt ℝ ∞ F u ∧ (F u = 0 ↔ c.symm u ∈ VFC.zeros s) := by
    rw [hψ0]
    exact VFC.localEq_eventually s x
  have hcomp := hψ.self_of_nhds.continuousAt.eventually hF
  have hz : ∀ᶠ p in 𝓝 (0 : VFC.Rn d), F (ψ p) = 0 := by
    filter_upwards [hchart, hcomp] with p hp he
    apply he.2.mpr
    change c.symm (c (g p)) ∈ VFC.zeros s
    rw [c.left_inv hp]
    exact (φ p).property
  let L := fun p => fderiv ℝ F (ψ p)
  have hA : ContinuousAt (fderiv ℝ ψ) 0 :=
    (hψ.self_of_nhds.fderiv_right (m := 0) (by simp)).continuousAt
  have hL : ContinuousAt L 0 :=
    (hF.self_of_nhds.1.fderiv_right (m := 0) (by simp)).continuousAt.comp
      hψ.self_of_nhds.continuousAt
  have hi : ∀ᶠ p in 𝓝 (0 : VFC.Rn d), Function.Injective (fderiv ℝ ψ p) :=
    hA.eventually (ContinuousLinearMap.isOpen_injective.eventually_mem hinj)
  have hsur : Function.Surjective (L 0) := by
    change Function.Surjective (fderiv ℝ F (ψ 0))
    rw [hψ0]
    exact hreg x.val x.property
  obtain ⟨R, hR⟩ := (L 0).toLinearMap.exists_rightInverse_of_surjective
    (LinearMap.range_eq_top.mpr hsur)
  let T := R.toContinuousLinearMap
  have hcont : ContinuousAt (fun p => (L p).comp T) 0 :=
    ((ContinuousLinearMap.compL ℝ (VFC.Rn r) (VFC.Rn n) (VFC.Rn r)).flip T).continuous.continuousAt.comp hL
  have hunit : IsUnit ((L 0).comp T) := by
    have he : (L 0).comp T = 1 := by
      ext1 z
      exact DFunLike.congr_fun hR z
    rw [he]
    exact isUnit_one
  have hu : ∀ᶠ p in 𝓝 (0 : VFC.Rn d), IsUnit ((L p).comp T) :=
    hcont.eventually (Units.isOpen.eventually_mem hunit)
  have hall : ∀ᶠ p in 𝓝 (0 : VFC.Rn d), p ∈ φ.source ∧ g p ∈ c.source ∧
      Function.Injective (fderiv ℝ ψ p) ∧
      LinearMap.range (fderiv ℝ ψ p).toLinearMap = LinearMap.ker (L p).toLinearMap := by
    filter_upwards [hsource, hchart, hi, hu, hψ, hcomp, hz.eventually_nhds]
      with p hp hc hI hU hψp hFp hzp
    refine ⟨hp, hc, hI, Submodule.eq_of_le_of_finrank_eq ?_ ?_⟩
    · have he : F ∘ ψ =ᶠ[𝓝 p] (fun _ => (0 : VFC.Rn r)) := hzp
      have hZ := he.fderiv_eq (𝕜 := ℝ)
      rw [fderiv_comp p (hFp.1.differentiableAt (by simp))
        (hψp.differentiableAt (by simp)), fderiv_const] at hZ
      rintro _ ⟨z, rfl⟩
      exact DFunLike.congr_fun hZ z
    · have htop : LinearMap.range (L p).toLinearMap = ⊤ := by
        apply LinearMap.range_eq_top.mpr
        intro u
        obtain ⟨z, hz'⟩ := (ContinuousLinearMap.isUnit_iff_bijective.mp hU).2 u
        exact ⟨T z, hz'⟩
      have hrank := (L p).toLinearMap.finrank_range_add_finrank_ker
      rw [htop, finrank_top, finrank_euclideanSpace_fin, finrank_euclideanSpace_fin] at hrank
      rw [LinearMap.finrank_range_of_inj (f := (fderiv ℝ ψ p).toLinearMap) hI,
        finrank_euclideanSpace_fin]
      omega
  obtain ⟨V, hV, ho, hzero⟩ := mem_nhds_iff.mp hall
  exact ⟨V, ho, hzero, fun _ hp => (hV hp).1, fun _ hp => (hV hp).2, hA, hL⟩

private theorem local_frame_loc
    {F : B → Type} [∀ x, AddCommGroup (F x)] [∀ x, Module ℝ (F x)]
    {m : ℕ} [TopologicalSpace (TotalSpace (VFC.Rn m) F)] [∀ x, TopologicalSpace (F x)]
    [FiberBundle (VFC.Rn m) F] [VectorBundle ℝ (VFC.Rn m) F]
    (o : ∀ x : B, Orientation ℝ (F x) (Fin m)) (h : VFC.coherent m o) (x : B) :
    ∃ U : Set B, IsOpen U ∧ x ∈ U ∧ ∀ w ∈ U,
      ∃ he : w ∈ (trivializationAt (VFC.Rn m) F x).baseSet,
        Orientation.map (Fin m)
          ((trivializationAt (VFC.Rn m) F x).continuousLinearEquivAt ℝ w he).toLinearEquiv (o w) =
        Orientation.map (Fin m)
          ((trivializationAt (VFC.Rn m) F x).continuousLinearEquivAt ℝ x
            (FiberBundle.mem_baseSet_trivializationAt (VFC.Rn m) F x)).toLinearEquiv (o x) := by
  let e := trivializationAt (VFC.Rn m) F x
  let f := fun y : e.baseSet => Orientation.map (Fin m)
    (e.continuousLinearEquivAt ℝ y.val y.property).toLinearEquiv (o y.val)
  let a : e.baseSet := ⟨x, FiberBundle.mem_baseSet_trivializationAt (VFC.Rn m) F x⟩
  have hf : IsLocallyConstant f := h x
  refine ⟨Subtype.val '' {y | f y = f a},
    e.open_baseSet.isOpenMap_subtype_val _ (hf.isOpen_fiber (f a)), ⟨a, rfl, rfl⟩, ?_⟩
  rintro _ ⟨y, hy, rfl⟩
  exact ⟨y.property, hy⟩

private theorem transport_comp_loc {V W T : Type} [AddCommGroup V] [AddCommGroup W]
    [AddCommGroup T] [Module ℝ V] [Module ℝ W] [Module ℝ T]
    (i : Type) (f : V ≃ₗ[ℝ] W) (g : W ≃ₗ[ℝ] T) (o : Orientation ℝ V i) :
    Orientation.map i g (Orientation.map i f o) = Orientation.map i (f.trans g) o := by
  induction o using Quotient.inductionOn with
  | _ z => rfl

private theorem orientedPair_chart_transports_loc
    (oB : ∀ x : B, Orientation ℝ (TangentSpace 𝓘(ℝ, VFC.Rn n) x) (Fin n))
    (oE : ∀ x : B, Orientation ℝ (E x) (Fin r)) (h : VFC.orientedPair oB oE) (x : B) :
    ∃ N : Set B, IsOpen N ∧ x ∈ N ∧ ∀ w ∈ N,
      w ∈ (chartAt (VFC.Rn n) x).source ∧
      ∃ (he : w ∈ (trivializationAt (VFC.Rn r) E x).baseSet)
        (J : VFC.Rn n ≃L[ℝ] VFC.Rn n) (K : VFC.Rn r ≃L[ℝ] VFC.Rn r),
        J.toContinuousLinearMap = fderiv ℝ
          (fun u => chartAt (VFC.Rn n) x ((chartAt (VFC.Rn n) w).symm u))
          (chartAt (VFC.Rn n) w w) ∧
        (∀ v : E w, K (((trivializationAt (VFC.Rn r) E w).continuousLinearEquivAt ℝ w
          (FiberBundle.mem_baseSet_trivializationAt (VFC.Rn r) E w)) v) =
          ((trivializationAt (VFC.Rn r) E x).continuousLinearEquivAt ℝ w he) v) ∧
        Orientation.map (Fin n) J.toLinearEquiv (oB w) = oB x ∧
        Orientation.map (Fin r) K.toLinearEquiv (VFC.fibreOrientation oE w) =
          VFC.fibreOrientation oE x := by
  obtain ⟨U, hU, hxU, hB⟩ := local_frame_loc oB h.1 x
  obtain ⟨V, hV, hxV, hE⟩ := local_frame_loc oE h.2 x
  refine ⟨U ∩ V, hU.inter hV, ⟨hxU, hxV⟩, ?_⟩
  rintro w ⟨hwU, hwV⟩
  obtain ⟨hb, hbw⟩ := hB w hwU
  obtain ⟨he, hew⟩ := hE w hwV
  let e := trivializationAt (VFC.Rn n) (TangentSpace 𝓘(ℝ, VFC.Rn n) : B → Type) x
  let J : VFC.Rn n ≃L[ℝ] VFC.Rn n := e.continuousLinearEquivAt ℝ w hb
  let f := (trivializationAt (VFC.Rn r) E w).continuousLinearEquivAt ℝ w
    (FiberBundle.mem_baseSet_trivializationAt (VFC.Rn r) E w)
  let g := (trivializationAt (VFC.Rn r) E x).continuousLinearEquivAt ℝ w he
  let K := f.symm.trans g
  refine ⟨?_, he, J, K, ?_, ?_, ?_, ?_⟩
  · rwa [TangentBundle.trivializationAt_baseSet] at hb
  · apply ContinuousLinearMap.ext
    intro v
    change tangentCoordChange 𝓘(ℝ, VFC.Rn n) w x w v = _
    rw [tangentCoordChange_def, ModelWithCorners.range_eq_univ, fderivWithin_univ]
    rfl
  · intro v
    exact congrArg g (f.symm_apply_apply v)
  · have hself : (e.continuousLinearEquivAt ℝ x
        (FiberBundle.mem_baseSet_trivializationAt (VFC.Rn n) _ x)).toLinearEquiv =
        LinearEquiv.refl ℝ (VFC.Rn n) := by
      apply LinearEquiv.ext
      intro v
      exact tangentCoordChange_self (I := 𝓘(ℝ, VFC.Rn n)) (v := v) (mem_extChartAt_source x)
    refine hbw.trans ?_
    rw [hself]
    exact congrArg
      (fun a : Orientation ℝ (VFC.Rn n) (Fin n) ≃ Orientation ℝ (VFC.Rn n) (Fin n) => a (oB x))
      (Orientation.map_refl (Fin n))
  · change Orientation.map (Fin r) K.toLinearEquiv
      (Orientation.map (Fin r) f.toLinearEquiv (oE w)) = _
    rw [transport_comp_loc]
    have hfg : f.toLinearEquiv.trans K.toLinearEquiv = g.toLinearEquiv := by
      apply LinearEquiv.ext
      intro v
      exact congrArg g (f.symm_apply_apply v)
    rw [hfg]
    exact hew

private theorem localEq_change_at_zero_loc (s : VFC.Sec n r E) (x w : B)
    (hz : w ∈ VFC.zeros s) (hcw : w ∈ (chartAt (VFC.Rn n) x).source)
    (he : w ∈ (trivializationAt (VFC.Rn r) E x).baseSet)
    (J : VFC.Rn n ≃L[ℝ] VFC.Rn n) (K : VFC.Rn r ≃L[ℝ] VFC.Rn r)
    (hJ : J.toContinuousLinearMap = fderiv ℝ
      (fun u => chartAt (VFC.Rn n) x ((chartAt (VFC.Rn n) w).symm u))
      (chartAt (VFC.Rn n) w w))
    (hK : ∀ v : E w, K (((trivializationAt (VFC.Rn r) E w).continuousLinearEquivAt ℝ w
      (FiberBundle.mem_baseSet_trivializationAt (VFC.Rn r) E w)) v) =
      ((trivializationAt (VFC.Rn r) E x).continuousLinearEquivAt ℝ w he) v)
    (u : VFC.Rn n) :
    fderiv ℝ (VFC.localEq s x) (chartAt (VFC.Rn n) x w) (J u) = K (VFC.vertical s w u) := by
  let c := chartAt (VFC.Rn n) w
  let d := chartAt (VFC.Rn n) x
  let e := trivializationAt (VFC.Rn r) E w
  let f := trivializationAt (VFC.Rn r) E x
  let a := c w
  let T := fun y : VFC.Rn n => d (c.symm y)
  let G := fun y : VFC.Rn n => (e.coordChangeL ℝ f (c.symm y) : VFC.Rn r →L[ℝ] VFC.Rn r)
  have hc : w ∈ c.source := mem_chart_source _ _
  have ha : c.symm a = w := c.left_inv hc
  have hw : w ∈ e.baseSet := FiberBundle.mem_baseSet_trivializationAt _ _ _
  have h1 : (1 : WithTop ℕ∞) ≤ ∞ := by exact_mod_cast le_top
  have hci : ContMDiffAt 𝓘(ℝ, VFC.Rn n) 𝓘(ℝ, VFC.Rn n) ∞ c.symm a :=
    contMDiffOn_chart_symm.contMDiffAt (c.open_target.mem_nhds (c.map_source hc))
  have hT : HasFDerivAt T J.toContinuousLinearMap a := by
    have hd : ContMDiffAt 𝓘(ℝ, VFC.Rn n) 𝓘(ℝ, VFC.Rn n) ∞ d w :=
      contMDiffOn_chart.contMDiffAt (d.open_source.mem_nhds hcw)
    have h : ContMDiffAt 𝓘(ℝ, VFC.Rn n) 𝓘(ℝ, VFC.Rn n) ∞ T a := hd.comp_of_eq hci ha
    rw [hJ]
    exact (h.contDiffAt.differentiableAt h1).hasFDerivAt
  have hG : ContMDiffAt 𝓘(ℝ, VFC.Rn n) 𝓘(ℝ, VFC.Rn r →L[ℝ] VFC.Rn r) ∞ G a := by
    refine ContMDiffAt.coordChangeL (IB := 𝓘(ℝ, VFC.Rn n)) hci ?_ ?_
    · rw [ha]; exact hw
    · rw [ha]; exact he
  have hGa (z : VFC.Rn r) : G a z = K z := by
    obtain ⟨v, rfl⟩ := (e.continuousLinearEquivAt ℝ w hw).surjective z
    unfold G
    rw [ha, ContinuousLinearEquiv.coe_coe, Trivialization.coordChangeL_apply _ _ ⟨hw, he⟩]
    change (f (TotalSpace.mk' (VFC.Rn r) w (e.symm w
      (e (TotalSpace.mk' (VFC.Rn r) w v)).2))).2 = _
    rw [Trivialization.symm_apply_apply_mk _ hw]
    exact (hK v).symm
  have hrel : VFC.localEq s x ∘ T =ᶠ[𝓝 a] fun y => G y (VFC.localEq s w y) := by
    have hm : d.source ∩ e.baseSet ∩ f.baseSet ∈ 𝓝 (c.symm a) := by
      rw [ha]
      exact ((d.open_source.inter e.open_baseSet).inter f.open_baseSet).mem_nhds
        ⟨⟨hcw, hw⟩, he⟩
    filter_upwards [hci.continuousAt.eventually_mem hm] with y hy
    obtain ⟨⟨hyc, hye⟩, hyf⟩ := hy
    dsimp only [Function.comp_apply, VFC.localEq, T, G]
    rw [d.left_inv hyc, ContinuousLinearEquiv.coe_coe,
      Trivialization.coordChangeL_apply _ _ ⟨hye, hyf⟩,
      Trivialization.symm_apply_apply_mk _ hye]
  have hx : ContDiffAt ℝ ∞ (VFC.localEq s x) (d w) := by
    let σ : B → TotalSpace (VFC.Rn r) E := fun y => TotalSpace.mk' (VFC.Rn r) y (s y)
    have hs : ContMDiff 𝓘(ℝ, VFC.Rn n) (𝓘(ℝ, VFC.Rn n).prod 𝓘(ℝ, VFC.Rn r)) ∞ σ :=
      s.contMDiff_toFun
    have hi : ContMDiffAt 𝓘(ℝ, VFC.Rn n) 𝓘(ℝ, VFC.Rn n) ∞ d.symm (d w) :=
      contMDiffOn_chart_symm.contMDiffAt (d.open_target.mem_nhds (d.map_source hcw))
    have hm : σ (d.symm (d w)) ∈ f.source := by
      rw [d.left_inv hcw]
      exact f.mem_source.mpr he
    have hf : ContMDiffAt (𝓘(ℝ, VFC.Rn n).prod 𝓘(ℝ, VFC.Rn r))
        (𝓘(ℝ, VFC.Rn n).prod 𝓘(ℝ, VFC.Rn r)) ∞ f (σ (d.symm (d w))) :=
      f.contMDiffOn.contMDiffAt (f.open_source.mem_nhds hm)
    exact ((hf.comp (f := σ ∘ d.symm) _ ((hs _).comp (f := d.symm) _ hi)).snd).contDiffAt
  have hFx : HasFDerivAt (VFC.localEq s x) (fderiv ℝ (VFC.localEq s x) (d w)) (T a) := by
    unfold T
    rw [ha]
    exact (hx.differentiableAt h1).hasFDerivAt
  have hz0 : VFC.localEq s w a = 0 := VFC.localEq_base s ⟨w, hz⟩
  have hFw : ContDiffAt ℝ ∞ (VFC.localEq s w) a :=
    (VFC.localEq_eventually s ⟨w, hz⟩).self_of_nhds.1
  have hp := (hG.contDiffAt.differentiableAt h1).hasFDerivAt.clm_apply
    (hFw.differentiableAt h1).hasFDerivAt
  have hp' := (hp.congr_of_eventuallyEq hrel).congr_fderiv
    (g' := (G a).comp (fderiv ℝ (VFC.localEq s w) a)) (by simp only [hz0, map_zero, add_zero])
  have h := (hFx.comp a hT).unique hp'
  exact (DFunLike.congr_fun h u).trans (hGa _)

private theorem zeroChart_base_derivative_change_loc (s : VFC.Sec n r E) (x w : B)
    (hw : w ∈ (chartAt (VFC.Rn n) x).source)
    (J : VFC.Rn n ≃L[ℝ] VFC.Rn n)
    (hJ : J.toContinuousLinearMap = fderiv ℝ
      (fun u => chartAt (VFC.Rn n) x ((chartAt (VFC.Rn n) w).symm u))
      (chartAt (VFC.Rn n) w w))
    (d : ℕ) (ψ : PartialHomeomorph (VFC.Rn d) ↥(VFC.zeros s))
    (h0 : 0 ∈ ψ.source) (hw0 : (ψ 0).val = w)
    (hψ : ContMDiffOn 𝓘(ℝ, VFC.Rn d) 𝓘(ℝ, VFC.Rn n) ∞ (fun y => (ψ y).val) ψ.source)
    (v : VFC.Rn d) :
    fderiv ℝ (fun y => chartAt (VFC.Rn n) x (ψ y).val) 0 v =
      J (fderiv ℝ (fun y => chartAt (VFC.Rn n) w (ψ y).val) 0 v) := by
  let c := chartAt (VFC.Rn n) w
  let b := chartAt (VFC.Rn n) x
  let g := fun y => (ψ y).val
  let F := c ∘ g
  let T := b ∘ c.symm
  have hg : ContMDiffAt 𝓘(ℝ, VFC.Rn d) 𝓘(ℝ, VFC.Rn n) ∞ g 0 :=
    hψ.contMDiffAt (ψ.open_source.mem_nhds h0)
  have hg0 : g 0 = w := hw0
  have hc : w ∈ c.source := mem_chart_source _ _
  have hc0 : g 0 ∈ c.source := hg0.symm ▸ hc
  have hF : ContDiffAt ℝ ∞ F 0 := by
    have h : ContMDiffAt 𝓘(ℝ, VFC.Rn n) 𝓘(ℝ, VFC.Rn n) ∞ c (g 0) :=
      contMDiffOn_chart.contMDiffAt (c.open_source.mem_nhds hc0)
    exact (h.comp 0 hg).contDiffAt
  have hT : ContDiffAt ℝ ∞ T (c w) := by
    have hi : ContMDiffAt 𝓘(ℝ, VFC.Rn n) 𝓘(ℝ, VFC.Rn n) ∞ c.symm (c w) :=
      contMDiffOn_chart_symm.contMDiffAt (c.open_target.mem_nhds (c.map_source hc))
    have hb : ContMDiffAt 𝓘(ℝ, VFC.Rn n) 𝓘(ℝ, VFC.Rn n) ∞ b (c.symm (c w)) := by
      rw [c.left_inv hc]
      exact contMDiffOn_chart.contMDiffAt (b.open_source.mem_nhds hw)
    exact (hb.comp (c w) hi).contDiffAt
  have he : b ∘ g =ᶠ[𝓝 0] T ∘ F := by
    filter_upwards [hg.continuousAt.eventually (c.open_source.eventually_mem hc0)] with y hy
    exact congrArg b (c.left_inv hy).symm
  have hF0 : F 0 = c w := congrArg c hg0
  have hT0 : ContDiffAt ℝ ∞ T (F 0) := hF0.symm ▸ hT
  change J.toContinuousLinearMap = fderiv ℝ T (c w) at hJ
  change fderiv ℝ (b ∘ g) 0 v = J (fderiv ℝ F 0 v)
  rw [he.fderiv_eq (𝕜 := ℝ), fderiv_comp 0 (hT0.differentiableAt (by simp))
    (hF.differentiableAt (by simp)), hF0, ← hJ]
  rfl

private theorem zero_chart_chart_change_loc
    (oB : ∀ x : B, Orientation ℝ (TangentSpace 𝓘(ℝ, VFC.Rn n) x) (Fin n))
    (oE : ∀ x : B, Orientation ℝ (E x) (Fin r)) (ho : VFC.orientedPair oB oE)
    (s : VFC.Sec n r E) (x : ↥(VFC.zeros s)) :
    ∃ N : Set B, IsOpen N ∧ x.val ∈ N ∧
      ∀ (d : ℕ) (w : ↥(VFC.zeros s)), w.val ∈ N →
        ∀ (ψ : PartialHomeomorph (VFC.Rn d) ↥(VFC.zeros s)) (b : ℚ),
          VFC.zeroChart oB oE s w ψ b →
          VFC.kernelSign (m := n) (fderiv ℝ (VFC.localEq s x.val) (chartAt (VFC.Rn n) x.val w.val))
            (fderiv ℝ (fun y => chartAt (VFC.Rn n) x.val (ψ y).val) 0)
            (oB x.val) (VFC.fibreOrientation oE x.val) b := by
  obtain ⟨N, hN, hx, frames⟩ := orientedPair_chart_transports_loc oB oE ho x.val
  refine ⟨N, hN, hx, ?_⟩
  intro d w hw ψ b hψ
  obtain ⟨hc, he, J, K, hJ, hK, hB, hE⟩ := frames w.val hw
  obtain ⟨h0, hcenter, hsmooth, hsign⟩ := hψ
  have hL := localEq_change_at_zero_loc s x.val w.val w.property hc he J K hJ hK
  have hA := zeroChart_base_derivative_change_loc s x.val w.val hc J hJ d ψ h0
    (congrArg Subtype.val hcenter) hsmooth
  exact VFC.kernelSign_transport_equivs (VFC.vertical s w.val) _
    (fderiv ℝ (fun y => chartAt (VFC.Rn n) w.val (ψ y).val) 0) _
    J K (oB w.val) (oB x.val) (VFC.fibreOrientation oE w.val) (VFC.fibreOrientation oE x.val)
    b hL hA hB hE hsign

private theorem zero_chart_sign_near_loc
    (oB : ∀ x : B, Orientation ℝ (TangentSpace 𝓘(ℝ, VFC.Rn n) x) (Fin n))
    (oE : ∀ x : B, Orientation ℝ (E x) (Fin r)) (hor : VFC.orientedPair oB oE)
    (s : VFC.Sec n r E) (d : ℕ) (hd : d + r = n)
    (hreg : VFC.regular s) (x : ↥(VFC.zeros s))
    (φ : PartialHomeomorph (VFC.Rn d) ↥(VFC.zeros s)) (a : ℚ)
    (hφ : VFC.zeroChart oB oE s x φ a) :
    ∃ U : Set ↥(VFC.zeros s), IsOpen U ∧ x ∈ U ∧ U ⊆ φ.target ∧
      ∀ y ∈ U, ∀ (ψ : PartialHomeomorph (VFC.Rn d) ↥(VFC.zeros s)) (b : ℚ),
        VFC.zeroChart oB oE s y ψ b →
        ∃ L : VFC.Rn d →L[ℝ] VFC.Rn d, HasFDerivAt (fun v => φ.symm (ψ v)) L 0 ∧
          LinearMap.det L.toLinearMap ≠ 0 ∧
          b = (if 0 < LinearMap.det L.toLinearMap then a else -a) := by
  obtain ⟨V, hVo, hV0, hVs, hframe, hA, hL⟩ :=
    zero_chart_immersion_near_loc oB oE s d hd hreg x φ a hφ
  obtain ⟨N, hNo, hNx, htransport⟩ := zero_chart_chart_change_loc oB oE hor s x
  let c := chartAt (VFC.Rn n) x.val
  let A := fderiv ℝ (fun u => c (φ u).val)
  let L := fun u => fderiv ℝ (VFC.localEq s x.val) (c (φ u).val)
  have hinit : VFC.kernelSign (m := n) (L 0) (A 0) (oB x.val) (VFC.fibreOrientation oE x.val) a := by
    unfold L
    rw [hφ.2.1]
    exact htransport d x hNx φ a hφ
  have hs := VFC.kernel_sign_locally_constant A L 0 (oB x.val) (VFC.fibreOrientation oE x.val)
    a hA hL ((hVo.eventually_mem hV0).mono fun p hp => (hframe p hp).2) hinit
  have hxt : x ∈ φ.target := hφ.2.1 ▸ φ.map_source hφ.1
  have hc : ContinuousAt φ.symm x := φ.symm.continuousAt hxt
  have hx0 : φ.symm x = 0 := by rw [← hφ.2.1, φ.left_inv hφ.1]
  have hnear := (hVo.eventually_mem hV0).and hs
  rw [← hx0] at hnear
  have hgood := (φ.open_target.eventually_mem hxt).and
    ((continuous_subtype_val.continuousAt.eventually (hNo.eventually_mem hNx)).and
      (hc.eventually hnear))
  obtain ⟨U, hU, hUo, hx⟩ := mem_nhds_iff.mp hgood
  refine ⟨U, hUo, hx, fun _ hy => (hU hy).1, ?_⟩
  intro y hy ψ b hψ
  obtain ⟨hyt, hyN, hp, ha⟩ := hU hy
  have hpy := φ.right_inv hyt
  obtain ⟨M, hM, hcomp⟩ := VFC.zero_chart_transition_hasFDerivAt x.val φ ψ (φ.symm y)
    (hVs hp) hψ.1 (hψ.2.1.trans hpy.symm) (hframe _ hp).1 hφ.2.2.1 hψ.2.2.1 (hframe _ hp).2.1
  have hb := htransport d y hyN ψ b hψ
  refine ⟨M, hM, VFC.kernel_sign_compare (L (φ.symm y)) (A (φ.symm y)) _ M
    (oB x.val) (VFC.fibreOrientation oE x.val) a b hcomp ha ?_⟩
  unfold L
  rw [hpy]
  exact hb

/-- A compact space covered by `ℝ^d`-charts is second-countable. -/
private theorem secondCountable_of_compact_charts {X : Type} [TopologicalSpace X] [CompactSpace X]
    (d : ℕ) (hcharts : ∀ x : X, ∃ φ : PartialHomeomorph (VFC.Rn d) X, 0 ∈ φ.source ∧ φ 0 = x) :
    SecondCountableTopology X := by
  choose φ h0 hφ0 using hcharts
  have hcov : Set.univ ⊆ ⋃ x : X, (φ x).target := by
    intro x _
    have hx : x ∈ (φ x).target := by
      have hm := (φ x).map_source (h0 x)
      rwa [hφ0 x] at hm
    exact Set.mem_iUnion.mpr ⟨x, hx⟩
  obtain ⟨t, ht⟩ := isCompact_univ.elim_finite_subcover (fun x => (φ x).target)
    (fun x => (φ x).open_target) hcov
  obtain ⟨b, hb_count, -, hb_basis⟩ := TopologicalSpace.exists_countable_basis (VFC.Rn d)
  let B : Set (Set X) := ⋃ x ∈ t, (fun U => (φ x) '' (U ∩ (φ x).source)) '' b
  have hB_count : B.Countable :=
    t.countable_toSet.biUnion fun _ _ => hb_count.image _
  have hB_basis : TopologicalSpace.IsTopologicalBasis B := by
    refine TopologicalSpace.isTopologicalBasis_of_isOpen_of_nhds ?_ ?_
    · intro V hV
      simp only [B, Set.mem_iUnion, Set.mem_image, exists_prop] at hV
      rcases hV with ⟨x, _, U, hU, rfl⟩
      exact ((φ x).isOpen_image_iff_of_subset_source Set.inter_subset_right).mpr
        ((hb_basis.isOpen hU).inter (φ x).open_source)
    · intro y W hyW hW
      have hy_cov : y ∈ ⋃ x ∈ t, (φ x).target := ht (Set.mem_univ y)
      simp only [Set.mem_iUnion, exists_prop] at hy_cov
      obtain ⟨x, hxt, hyt⟩ := hy_cov
      let u := (φ x).symm y
      have hu_src : u ∈ (φ x).source := (φ x).map_target hyt
      have hpre_open : IsOpen ((φ x).source ∩ (φ x) ⁻¹' (W ∩ (φ x).target)) :=
        (φ x).continuousOn_toFun.isOpen_inter_preimage (φ x).open_source
          (hW.inter (φ x).open_target)
      have hu_mem : u ∈ (φ x).source ∩ (φ x) ⁻¹' (W ∩ (φ x).target) := by
        refine ⟨hu_src, ?_⟩
        change (φ x) u ∈ W ∩ (φ x).target
        rw [(φ x).right_inv hyt]
        exact ⟨hyW, hyt⟩
      obtain ⟨U, hUb, huU, hUsub⟩ := hb_basis.exists_subset_of_mem_open hu_mem hpre_open
      refine ⟨(φ x) '' (U ∩ (φ x).source), ?_, ?_, ?_⟩
      · exact Set.mem_biUnion hxt ⟨U, hUb, rfl⟩
      · exact ⟨u, ⟨huU, hu_src⟩, (φ x).right_inv hyt⟩
      · rintro _ ⟨v, ⟨hvU, _⟩, rfl⟩
        exact (hUsub hvU).2.1
  exact ⟨⟨B, hB_count, hB_basis.eq_generateFrom⟩⟩

/-- Existence of a fundamental class for any regular section with compact zero set on an
arbitrary Hausdorff manifold `B`. -/
private theorem exists_fundamental_loc
    (oB : ∀ x : B, Orientation ℝ (TangentSpace 𝓘(ℝ, VFC.Rn n) x) (Fin n))
    (oE : ∀ x : B, Orientation ℝ (E x) (Fin r)) (ho : VFC.orientedPair oB oE)
    (s : VFC.Sec n r E) (d : ℕ) (hd : d + r = n)
    (hc : IsCompact (VFC.zeros s)) (hr : VFC.regular s) :
    ∃ c : VFC.HQ d ↥(VFC.zeros s), VFC.fundamental oB oE s c := by
  have hg := regular_zero_charts_loc oB oE s d hd hc hr
  haveI : CompactSpace ↥(VFC.zeros s) := isCompact_iff_compactSpace.mp hc
  have hcharts : ∀ x : ↥(VFC.zeros s), ∃ φ : PartialHomeomorph (VFC.Rn d) ↥(VFC.zeros s),
      0 ∈ φ.source ∧ φ 0 = x := by
    intro x
    obtain ⟨φ, a, hφ⟩ := hg.2 x
    exact ⟨φ, hφ.1, hφ.2.1⟩
  haveI : SecondCountableTopology ↥(VFC.zeros s) :=
    secondCountable_of_compact_charts d hcharts
  let F : ↥(VFC.zeros s) → (VFC.CQ ↥(VFC.zeros s)).X d → Prop := fun x z =>
    ∀ (φ : PartialHomeomorph (VFC.Rn d) ↥(VFC.zeros s)) (a : ℚ),
      VFC.zeroChart oB oE s x φ a → VFC.atPoint z x φ a
  have hsingle : ∀ (x : ↥(VFC.zeros s)) (z w : (VFC.CQ ↥(VFC.zeros s)).X d), F x z →
      (F x w ↔ (∃ (b : (VFC.CQ ↥(VFC.zeros s)).X (d + 1))
        (u : (VFC.CQ ↥({x}ᶜ : Set ↥(VFC.zeros s))).X d),
        w = z + (VFC.CQ ↥(VFC.zeros s)).d (d + 1) d b +
          VFC.onChains d (⟨Subtype.val, continuous_subtype_val⟩ :
            C(↥({x}ᶜ : Set ↥(VFC.zeros s)), ↥(VFC.zeros s))) u)) := by
    intro x z w hz
    constructor
    · intro hw
      obtain ⟨φ, a, hφ⟩ := hg.2 x
      exact (VFC.at_point_congruence d x φ a hφ.1 hφ.2.1 z w (hz φ a hφ)).mp (hw φ a hφ)
    · intro h φ a hφ
      exact (VFC.at_point_congruence d x φ a hφ.1 hφ.2.1 z w (hz φ a hφ)).mpr h
  have hlocal : ∀ x : ↥(VFC.zeros s),
      ∃ (U : Set ↥(VFC.zeros s)) (z : (VFC.CQ ↥(VFC.zeros s)).X d), IsOpen U ∧ x ∈ U ∧
        (∀ k : ℕ, d = k + 1 →
          ∃ u : (VFC.CQ ↥(Uᶜ : Set ↥(VFC.zeros s))).X k,
            (VFC.CQ ↥(VFC.zeros s)).d d k z =
              VFC.onChains k (⟨Subtype.val, continuous_subtype_val⟩ :
                C(↥(Uᶜ : Set ↥(VFC.zeros s)), ↥(VFC.zeros s))) u) ∧
        ∀ y ∈ U, F y z := by
    intro x
    obtain ⟨φ, a, hφ⟩ := hg.2 x
    obtain ⟨U, hU, hxU, _, hs⟩ := zero_chart_sign_near_loc oB oE ho s d hd hr x φ a hφ
    obtain ⟨V, z, hV, hxV, _, hcycle, hval⟩ :=
      VFC.simplex_orientation_sheet d x φ a hφ.1 hφ.2.1
    refine ⟨U ∩ V, z, hU.inter hV, ⟨hxU, hxV⟩,
      VFC.cycleOver_restrict_subset Set.inter_subset_right z hcycle, ?_⟩
    intro y hy ψ b hψ
    obtain ⟨L, hL, hdet, hb⟩ := hs y hy.1 ψ b hψ
    rw [hb]
    exact hval y hy.2 ψ L hψ.1 hψ.2.1 hL hdet
  obtain ⟨c, hc', -⟩ := VFC.compact_orientation_class d hcharts F hsingle hlocal
  exact ⟨c, ⟨hg, hc'⟩⟩

end LocalZeroCharts

/-- Any two realizing perturbation classes of a section with compact zero set have the same
ambient homology class. -/
theorem proved :
    ImplicitAtlas.Impl.Full.XP.Completion.SteenrodAndComparison.SectionComparisonProof.Match.Core.AgreementParts.RealizationAmbientAgree := by
  intro B _ _ n r _ _ E _ _ _ _ _ _ _ oB oE ι _ _ s _ A _ hor hcompact hpert d hdr v w hv hw
  let W : VFC.Windows (VFC.zeros s) := ⟨Set.univ, isOpen_univ, Set.subset_univ _⟩
  obtain ⟨p, -, hp⟩ := hpert.1 W
  have hq : VFC.localized s (p 0) W.val := hp 0
  have hsub : VFC.zeros (s + p 0) ⊆ VFC.zeros s ∪ closure {x | p 0 x ≠ 0} := by
    intro x hx
    by_cases hpx : p 0 x = 0
    · left
      have hx' : s x + p 0 x = 0 := hx
      rwa [hpx, add_zero] at hx'
    · right
      exact subset_closure hpx
  have hcomp_sp : IsCompact (VFC.zeros (s + p 0)) :=
    (hcompact.union hq.1).of_isClosed_subset (isClosed_zeros (s + p 0)) hsub
  obtain ⟨c, hc⟩ := exists_fundamental_loc oB oE hor (s + p 0) d hdr hcomp_sp hq.2.2
  have hvW : v.val W = VFC.rep d s (p 0) W hq c := hv W (p 0) hq c hc
  have hwW : w.val W = VFC.rep d s (p 0) W hq c := hw W (p 0) hq c hc
  unfold VFC.ambient
  exact congrArg (VFC.push d (⟨Subtype.val, continuous_subtype_val⟩ : C(↥(Set.univ : Set B), B)))
    (hvW.trans hwW.symm)

end ImplicitAtlas.Impl.Full.XP.Completion.SteenrodAndComparison.SectionComparisonProof.Match.Core.Agreement.Ambient
end
