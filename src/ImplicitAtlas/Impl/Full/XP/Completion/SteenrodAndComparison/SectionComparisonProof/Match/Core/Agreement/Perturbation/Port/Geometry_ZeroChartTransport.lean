import VirtualFundamentalClass.Specs.VirtualFundamentalClass
import ImplicitAtlas.Impl.Full.XP.Completion.SteenrodAndComparison.SectionComparisonProof.Match.Core.Agreement.Perturbation.Port.Geometry_SectionLocalEquation
import VirtualFundamentalClass.Impl.Geometry.SubmersionParametrization

open VFC
/-!
# Transport of the local parametrization to a chart of the zero set

Okonek–Teleman, math/0102119, §3.1, Remark 3.1 and footnote 2 (p. 21): near a zero `x` of a regular
section, the zero set is a `d`-dimensional submanifold, `d = n - r`, and its tangent space at `x`
is the kernel of the vertical derivative.

The proof assembles two integrated steps.

* `section_local_equation` (P05A): in the distinguished base chart `c = chartAt (Rn n) x` and bundle
  trivialization there is `F : ℝ^n → ℝ^r` with `F u₀ = 0`, `fderiv F u₀ = vertical s x`, smooth near
  `u₀ = c x` and with `F u = 0 ↔ c.symm u ∈ zeros s` near `u₀`.
* `submersion_parametrization` (P05B): since `vertical s x` is onto (regularity), there are local
  inverse maps `ψ : ℝ^d → ℝ^n`, `ρ : ℝ^n → ℝ^d` between `F⁻¹(0)` and a neighbourhood of `0`.

Then `y ↦ ⟨c.symm (ψ y), _⟩` and `z ↦ ρ (c z)` are mutually inverse and continuous between a
neighbourhood `V` of `0 ∈ ℝ^d` and an open subset `T` of the zero set `zeros s` (subspace topology);
shrinking `V` and the open set `U ∋ u₀` in the chart makes all the local identities of P05A/P05B
hold simultaneously.  Smoothness of `y ↦ c.symm (ψ y)` into `B` follows from smoothness of the chart
inverse and of `ψ`, and `c ∘ c.symm = id` on `c.target` identifies the chart derivative with
`fderiv ψ 0`, whose range is `ker (vertical s x)`.
-/

open CategoryTheory TopCat Bundle AlgebraicTopology
open scoped Manifold ContDiff Topology
noncomputable section
namespace XT3PertGen

/-- **Zero-set charts of a regular section** (Okonek–Teleman, §3.1, Remark 3.1): at every zero `x`
of a regular section there is a partial homeomorphism `φ` from a neighbourhood of `0 ∈ ℝ^d` onto
an open neighbourhood of `x` in the zero set (with the subspace topology), `φ 0 = x`, smooth as a
map into `B`, whose derivative in the chart at `x` is injective with range `ker (vertical s x)`. -/
theorem zero_chart_transport :
    ∀ {B : Type} [TopologicalSpace B] [T2Space B] 
    {n r : ℕ} [ChartedSpace (Rn n) B] [IsManifold 𝓘(ℝ, Rn n) ∞ B]
    {E : B → Type} [∀ x, AddCommGroup (E x)] [∀ x, Module ℝ (E x)]
    [TopologicalSpace (TotalSpace (Rn r) E)] [∀ x, TopologicalSpace (E x)]
    [FiberBundle (Rn r) E] [VectorBundle ℝ (Rn r) E]
    [ContMDiffVectorBundle ∞ (Rn r) E 𝓘(ℝ, Rn n)]
    (s : Sec n r E) (d : ℕ), d + r = n → IsCompact (zeros s) → regular s →
    ∀ x : ↥(zeros s), ∃ φ : PartialHomeomorph (Rn d) ↥(zeros s),
      0 ∈ φ.source ∧ φ 0 = x ∧
      ContMDiffOn 𝓘(ℝ, Rn d) 𝓘(ℝ, Rn n) ∞ (fun y => (φ y).val) φ.source ∧
      let A := fderiv ℝ (fun y => chartAt (Rn n) x.val (φ y).val) 0
      Function.Injective A ∧ LinearMap.range A.toLinearMap = LinearMap.ker (vertical s x.val).toLinearMap := by
  classical
  intro B _ _ n r _ _ E _ _ _ _ _ _ _ s d hd _ hreg x
  obtain ⟨F, hF0, hFd, hFev⟩ : ∃ F : Rn n → Rn r,
      F (chartAt (Rn n) x.val x.val) = 0 ∧
      fderiv ℝ F (chartAt (Rn n) x.val x.val) = vertical s x.val ∧
      ∀ᶠ u in 𝓝 (chartAt (Rn n) x.val x.val),
        ContDiffAt ℝ ∞ F u ∧ (F u = 0 ↔ (chartAt (Rn n) x.val).symm u ∈ zeros s) :=
    section_local_equation s x
  set c : PartialHomeomorph B (Rn n) := chartAt (Rn n) x.val with hc
  set u₀ : Rn n := c x.val with hu₀
  have hxc : x.val ∈ c.source := mem_chart_source _ _
  have hu₀t : u₀ ∈ c.target := c.map_source hxc
  have hsurj : Function.Surjective (fderiv ℝ F u₀) := by
    rw [hFd]
    exact hreg x.val x.property
  obtain ⟨ψ, ρ, hψ0, hρ0, hρc, hψev, hψρ, hinj, hrange⟩ :=
    submersion_parametrization hd F u₀ hF0 (hFev.mono fun u hu => hu.1) hsurj
  -- an open neighbourhood `U` of `u₀` on which all the local identities for `F` hold
  obtain ⟨U, hUsub, hUopen, hUmem⟩ : ∃ U : Set (Rn n),
      U ⊆ {u | u ∈ c.target ∧ (F u = 0 ↔ c.symm u ∈ zeros s) ∧ (F u = 0 → ψ (ρ u) = u)} ∧
      IsOpen U ∧ u₀ ∈ U := by
    have h1 : ∀ᶠ u in 𝓝 u₀,
        u ∈ c.target ∧ (F u = 0 ↔ c.symm u ∈ zeros s) ∧ (F u = 0 → ψ (ρ u) = u) := by
      filter_upwards [c.open_target.mem_nhds hu₀t, hFev, hψρ] with u h1 h2 h3
      exact ⟨h1, h2.2, h3⟩
    obtain ⟨U, hU, hUo, hu⟩ := mem_nhds_iff.mp h1
    exact ⟨U, hU, hUo, hu⟩
  -- an open neighbourhood `V` of `0` on which the parametrization is smooth and lands in `U`
  obtain ⟨V, hVsub, hVopen, hV0⟩ : ∃ V : Set (Rn d),
      V ⊆ {y | ContDiffAt ℝ ∞ ψ y ∧ F (ψ y) = 0 ∧ ρ (ψ y) = y ∧ ψ y ∈ U} ∧
      IsOpen V ∧ (0 : Rn d) ∈ V := by
    have hψc : ContinuousAt ψ 0 := hψev.self_of_nhds.1.continuousAt
    have hUn : U ∈ 𝓝 (ψ 0) := by
      rw [hψ0]
      exact hUopen.mem_nhds hUmem
    have hUψ : ∀ᶠ y in 𝓝 (0 : Rn d), ψ y ∈ U := hψc.eventually_mem hUn
    have h2 : ∀ᶠ y in 𝓝 (0 : Rn d),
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
  have hUz : ∀ u ∈ U, (F u = 0 ↔ c.symm u ∈ zeros s) := fun u hu => (hUsub hu).2.1
  have hUψ' : ∀ u ∈ U, F u = 0 → ψ (ρ u) = u := fun u hu => (hUsub hu).2.2
  have hmemZ : ∀ y ∈ V, c.symm (ψ y) ∈ zeros s :=
    fun y hy => (hUz _ (hVU y hy)).mp (hVF y hy)
  -- the parametrization as a map into the zero set
  obtain ⟨g, hg⟩ : ∃ g : Rn d → ↥(zeros s), ∀ y ∈ V, (g y).val = c.symm (ψ y) :=
    ⟨fun y => if h : c.symm (ψ y) ∈ zeros s then ⟨c.symm (ψ y), h⟩ else x,
      fun y hy => by
        dsimp only
        rw [dif_pos (hmemZ y hy)]⟩
  -- the target of the partial homeomorphism
  obtain ⟨T, hT⟩ : ∃ T : Set ↥(zeros s),
      ∀ z, z ∈ T ↔ (z.val ∈ c.source ∧ c z.val ∈ U ∧ ρ (c z.val) ∈ V) :=
    ⟨{z | z.val ∈ c.source ∧ c z.val ∈ U ∧ ρ (c z.val) ∈ V}, fun z => Iff.rfl⟩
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
  obtain ⟨φ, hφs, hφv⟩ : ∃ φ : PartialHomeomorph (Rn d) ↥(zeros s),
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
         have h1 : ContinuousOn (fun z : ↥(zeros s) => c z.val) T := by
           refine c.continuousOn.comp continuous_subtype_val.continuousOn ?_
           intro z hz
           exact ((hT z).mp hz).1
         exact hρc.comp_continuousOn h1 }, rfl, hg⟩
  have hs : ContMDiffOn 𝓘(ℝ, Rn d) 𝓘(ℝ, Rn n) ∞ (fun y => c.symm (ψ y)) V := by
    intro y hy
    have h1 : ContMDiffAt 𝓘(ℝ, Rn n) 𝓘(ℝ, Rn n) ∞ c.symm (ψ y) :=
      contMDiffOn_chart_symm.contMDiffAt (c.open_target.mem_nhds (hUt _ (hVU y hy)))
    have h2 : ContMDiffAt 𝓘(ℝ, Rn d) 𝓘(ℝ, Rn n) ∞ ψ y := (hVψ y hy).contMDiffAt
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
        LinearMap.ker (vertical s x.val).toLinearMap
    rw [hA]
    exact ⟨hinj, hrange⟩

end XT3PertGen
end
