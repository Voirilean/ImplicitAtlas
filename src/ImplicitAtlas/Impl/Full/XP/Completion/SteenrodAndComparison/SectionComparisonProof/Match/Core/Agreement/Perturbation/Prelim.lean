import Mathlib
import VirtualFundamentalClass.Specs.VirtualFundamentalClass

open CategoryTheory TopCat Bundle AlgebraicTopology
open scoped Manifold ContDiff Topology

noncomputable section
set_option maxHeartbeats 1000000
set_option synthInstance.maxHeartbeats 400000

namespace XT3PertGen

/-- Every compact subset of a manifold is second countable, even without a global
second countability or compactness assumption on the manifold. -/
theorem secondCountable_compact_subset
    {B : Type} [TopologicalSpace B] {n : ℕ}
    [ChartedSpace (VFC.Rn n) B] {K : Set B} (hK : IsCompact K) :
    SecondCountableTopology ↥K := by
  classical
  set H := VFC.Rn n
  obtain ⟨t, ht⟩ := hK.elim_finite_subcover
    (fun x : B => (chartAt H x).source)
    (fun x => (chartAt H x).open_source)
    (by intro x hx; exact Set.mem_iUnion.mpr ⟨x, mem_chart_source H x⟩)
  have hKsub : K ⊆ ⋃ x ∈ (t : Set B), (chartAt H x).source := by
    simpa using ht
  haveI hsrc : ∀ x : B, SecondCountableTopology ↥(chartAt H x).source :=
    fun x => PartialHomeomorph.secondCountableTopology_source (chartAt H x)
  let V : {x // x ∈ (t : Set B)} → Set ↥K :=
    fun x => {y : ↥K | y.val ∈ (chartAt H (x : B)).source}
  have hVo : ∀ x, IsOpen (V x) := by
    intro x
    exact (chartAt H (x : B)).open_source.preimage continuous_subtype_val
  have hVsc : ∀ x, SecondCountableTopology ↥(V x) := by
    intro x
    let W : Set ↥(chartAt H (x : B)).source := {z | z.val ∈ K}
    haveI hW : SecondCountableTopology ↥W := inferInstance
    let e : ↥(V x) ≃ₜ ↥W :=
      { toFun := fun y => ⟨⟨y.val.val, y.property⟩, y.val.property⟩
        invFun := fun z => ⟨⟨z.val.val, z.property⟩, z.val.property⟩
        left_inv := fun y => by rfl
        right_inv := fun z => by rfl
        continuous_toFun := by
          refine Continuous.subtype_mk ?_ _
          refine Continuous.subtype_mk ?_ _
          exact continuous_subtype_val.comp continuous_subtype_val
        continuous_invFun := by
          refine Continuous.subtype_mk ?_ _
          refine Continuous.subtype_mk ?_ _
          exact continuous_subtype_val.comp continuous_subtype_val }
    exact Homeomorph.secondCountableTopology e
  have hcover : ⋃ x, V x = Set.univ := by
    ext y
    simp only [Set.mem_iUnion, Set.mem_univ, iff_true]
    have hy : y.val ∈ ⋃ x ∈ (t : Set B), (chartAt H x).source := hKsub y.property
    simp only [Set.mem_iUnion] at hy
    obtain ⟨x, hx, hyx⟩ := hy
    exact ⟨⟨x, hx⟩, hyx⟩
  exact TopologicalSpace.secondCountableTopology_of_countable_cover (U := V) hVo hcover

/-- The zero set of a smooth section is closed, with no compactness or second countability
assumption on the base. -/
theorem isClosed_zeros_gen {B : Type} [TopologicalSpace B] [T2Space B] {n r : ℕ}
    [ChartedSpace (VFC.Rn n) B] [IsManifold 𝓘(ℝ, VFC.Rn n) ∞ B] {E : B → Type}
    [∀ x, AddCommGroup (E x)] [∀ x, Module ℝ (E x)]
    [TopologicalSpace (TotalSpace (VFC.Rn r) E)] [∀ x, TopologicalSpace (E x)]
    [FiberBundle (VFC.Rn r) E] [VectorBundle ℝ (VFC.Rn r) E]
    [ContMDiffVectorBundle ∞ (VFC.Rn r) E 𝓘(ℝ, VFC.Rn n)] (s : VFC.Sec n r E) :
    IsClosed (VFC.zeros s) := by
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
  have h1 : ContinuousAt (fun y => e (S y)) x := (e.continuousAt hS).comp hs.continuousAt
  have h2 : ContinuousAt (fun y => e (Z y)) x := (e.continuousAt hZ).comp hz.continuousAt
  have hpair : ContinuousAt (fun y => (e (S y), e (Z y))) x := h1.prod h2
  have hev : ∀ᶠ y in nhds x, e (S y) ≠ e (Z y) :=
    hpair.preimage_mem_nhds (isClosed_diagonal.isOpen_compl.mem_nhds hne)
  filter_upwards [hev] with y hy
  intro hy0
  apply hy
  change s y = 0 at hy0
  simp [S, Z, hy0]

/-- A localized perturbation of a section with compact zero set again has compact zero set. -/
theorem isCompact_zeros_add {B : Type} [TopologicalSpace B] [T2Space B] {n r : ℕ}
    [ChartedSpace (VFC.Rn n) B] [IsManifold 𝓘(ℝ, VFC.Rn n) ∞ B] {E : B → Type}
    [∀ x, AddCommGroup (E x)] [∀ x, Module ℝ (E x)]
    [TopologicalSpace (TotalSpace (VFC.Rn r) E)] [∀ x, TopologicalSpace (E x)]
    [FiberBundle (VFC.Rn r) E] [VectorBundle ℝ (VFC.Rn r) E]
    [ContMDiffVectorBundle ∞ (VFC.Rn r) E 𝓘(ℝ, VFC.Rn n)]
    {W : Set B} {s p : VFC.Sec n r E}
    (hcomp : IsCompact (VFC.zeros s)) (hp : VFC.localized s p W) :
    IsCompact (VFC.zeros (s + p)) := by
  have hsub : VFC.zeros (s + p) ⊆ VFC.zeros s ∪ closure {x | p x ≠ 0} := by
    intro x hx
    by_cases h : p x = 0
    · left
      have h' : s x + p x = 0 := hx
      rwa [h, add_zero] at h'
    · exact Or.inr (subset_closure h)
  exact (hcomp.union hp.1).of_isClosed_subset (isClosed_zeros_gen (s + p)) hsub

/-- The collared track of a family is compact whenever the original zero set is compact. -/
theorem isCompact_track_of_collared {B : Type} [TopologicalSpace B] [T2Space B] {n r : ℕ}
    [ChartedSpace (VFC.Rn n) B] [IsManifold 𝓘(ℝ, VFC.Rn n) ∞ B] {E : B → Type}
    [∀ x, AddCommGroup (E x)] [∀ x, Module ℝ (E x)]
    [TopologicalSpace (TotalSpace (VFC.Rn r) E)] [∀ x, TopologicalSpace (E x)]
    [FiberBundle (VFC.Rn r) E] [VectorBundle ℝ (VFC.Rn r) E]
    [ContMDiffVectorBundle ∞ (VFC.Rn r) E 𝓘(ℝ, VFC.Rn n)]
    {W : Set B} {s p q : VFC.Sec n r E} {P : ℝ → VFC.Sec n r E}
    (hcs : IsCompact (VFC.zeros s)) (hP : VFC.Collared s p q W P) :
    IsCompact (VFC.track s P) := by
  obtain ⟨K, hKcomp, hKW, hKP⟩ := hP.2.2.1
  let F := fun z : ℝ × B => TotalSpace.mk' (VFC.Rn r) z.2 (P z.1 z.2)
  let G := fun z : ℝ × B => TotalSpace.mk' (VFC.Rn r) z.2 ((-s) z.2)
  have hF : Continuous F := hP.2.1.continuous
  have hG : Continuous G := (-s).contMDiff_toFun.continuous.comp continuous_snd
  have closed : IsClosed {z : ℝ × B | F z = G z} := by
    rw [← isOpen_compl_iff, isOpen_iff_mem_nhds]
    intro z hz
    let e := trivializationAt (VFC.Rn r) E z.2
    have hf : F z ∈ e.source :=
      e.mem_source.mpr (FiberBundle.mem_baseSet_trivializationAt (VFC.Rn r) E z.2)
    have hg : G z ∈ e.source :=
      e.mem_source.mpr (FiberBundle.mem_baseSet_trivializationAt (VFC.Rn r) E z.2)
    have hne : e (F z) ≠ e (G z) := fun h => hz (e.injOn hf hg h)
    have h₁ : ContinuousAt (fun y => e (F y)) z := (e.continuousAt hf).comp hF.continuousAt
    have h₂ : ContinuousAt (fun y => e (G y)) z := (e.continuousAt hg).comp hG.continuousAt
    have ev : ∀ᶠ y in nhds z, e (F y) ≠ e (G y) :=
      (h₁.prod h₂).preimage_mem_nhds (isClosed_diagonal.isOpen_compl.mem_nhds hne)
    filter_upwards [ev] with y hy
    exact fun he => hy (congrArg e he)
  have heq : VFC.track s P =
      (Set.Icc (0 : ℝ) 1 ×ˢ (Set.univ : Set B)) ∩ {z | F z = G z} := by
    ext z
    change (z.1 ∈ Set.Icc (0 : ℝ) 1 ∧ s z.2 + P z.1 z.2 = 0) ↔
      (z.1 ∈ Set.Icc (0 : ℝ) 1 ∧ z.2 ∈ (Set.univ : Set B)) ∧ F z = G z
    rw [add_eq_zero_iff_neg_eq, eq_comm]
    simp [F, G, TotalSpace.mk']
  have hclosed : IsClosed (VFC.track s P) := by
    rw [heq]
    have hIcc : (Set.Icc (0 : ℝ) 1 ×ˢ (Set.univ : Set B)) =
        (fun z : ℝ × B => z.1) ⁻¹' Set.Icc (0 : ℝ) 1 := by
      ext z; simp
    rw [hIcc]
    exact (isClosed_Icc.preimage continuous_fst).inter closed
  have hsub : VFC.track s P ⊆ Set.Icc (0 : ℝ) 1 ×ˢ (VFC.zeros s ∪ K) := by
    rintro ⟨t, x⟩ ⟨ht, hx⟩
    refine ⟨ht, ?_⟩
    by_cases hxK : x ∈ K
    · exact Or.inr hxK
    · left
      have hPx : P t x = 0 := hKP t x hxK
      have h' : s x + P t x = 0 := hx
      show s x = 0
      rwa [hPx, add_zero] at h'
  exact (isCompact_Icc.prod (hcs.union hKcomp)).of_isClosed_subset hclosed hsub

/-- A subspace of a second countable space is second countable. -/
theorem secondCountable_of_subset_of_secondCountable {X : Type} [TopologicalSpace X]
    {s t : Set X} (h : t ⊆ s) [SecondCountableTopology ↥s] : SecondCountableTopology ↥t := by
  let e : ↥t ≃ₜ ↥{y : ↥s | y.val ∈ t} :=
    { toFun := fun z => ⟨⟨z.val, h z.property⟩, z.property⟩
      invFun := fun p => ⟨p.1.val, p.2⟩
      left_inv := fun z => by rfl
      right_inv := fun p => by rfl
      continuous_toFun := by fun_prop
      continuous_invFun := by fun_prop }
  haveI : SecondCountableTopology ↥{y : ↥s | y.val ∈ t} := inferInstance
  exact Homeomorph.secondCountableTopology e

/-- A product of a compact subset of `ℝ` and a compact subset of a manifold is second
countable as a space (even when the manifold is not globally second countable). -/
theorem secondCountable_prod_compact {B : Type} [TopologicalSpace B] {n : ℕ}
    [ChartedSpace (VFC.Rn n) B] {I : Set ℝ} (_hI : IsCompact I) {C : Set B}
    (hC : IsCompact C) : SecondCountableTopology ↥(I ×ˢ C) := by
  haveI : SecondCountableTopology ↥I := inferInstance
  haveI : SecondCountableTopology ↥C := secondCountable_compact_subset (n := n) hC
  let e : ↥(I ×ˢ C) ≃ₜ ↥I × ↥C :=
    { toFun := fun z => (⟨z.val.1, z.property.1⟩, ⟨z.val.2, z.property.2⟩)
      invFun := fun p => ⟨(p.1.val, p.2.val), ⟨p.1.property, p.2.property⟩⟩
      left_inv := fun z => by rfl
      right_inv := fun p => by rfl
      continuous_toFun := by fun_prop
      continuous_invFun := by fun_prop }
  exact Homeomorph.secondCountableTopology e

/-- The collared track is second countable whenever the original zero set is compact. -/
theorem secondCountable_track_of_collared {B : Type} [TopologicalSpace B] {n r : ℕ}
    [ChartedSpace (VFC.Rn n) B] [IsManifold 𝓘(ℝ, VFC.Rn n) ∞ B] {E : B → Type}
    [∀ x, AddCommGroup (E x)] [∀ x, Module ℝ (E x)]
    [TopologicalSpace (TotalSpace (VFC.Rn r) E)] [∀ x, TopologicalSpace (E x)]
    [FiberBundle (VFC.Rn r) E] [VectorBundle ℝ (VFC.Rn r) E]
    [ContMDiffVectorBundle ∞ (VFC.Rn r) E 𝓘(ℝ, VFC.Rn n)]
    {W : Set B} {s p q : VFC.Sec n r E} {P : ℝ → VFC.Sec n r E}
    (hcs : IsCompact (VFC.zeros s)) (hP : VFC.Collared s p q W P) :
    SecondCountableTopology ↥(VFC.track s P) := by
  obtain ⟨K, hKcomp, hKW, hKP⟩ := hP.2.2.1
  have hsub : VFC.track s P ⊆ Set.Icc (0 : ℝ) 1 ×ˢ (VFC.zeros s ∪ K) := by
    rintro ⟨t, x⟩ ⟨ht, hx⟩
    refine ⟨ht, ?_⟩
    by_cases hxK : x ∈ K
    · exact Or.inr hxK
    · left
      have hPx : P t x = 0 := hKP t x hxK
      have h' : s x + P t x = 0 := hx
      show s x = 0
      rwa [hPx, add_zero] at h'
  haveI : SecondCountableTopology ↥(Set.Icc (0 : ℝ) 1 ×ˢ (VFC.zeros s ∪ K)) :=
    secondCountable_prod_compact (n := n) isCompact_Icc (hcs.union hKcomp)
  exact secondCountable_of_subset_of_secondCountable hsub

/-- A finite union of chart domains of a manifold (identified with the union as a subspace)
is second countable. -/
theorem secondCountable_open_chart_union {B : Type} [TopologicalSpace B] {n : ℕ}
    [ChartedSpace (VFC.Rn n) B] (t : Finset B) :
    SecondCountableTopology
      ↥(⋃ x ∈ (t : Set B), (chartAt (VFC.Rn n) x).source) := by
  classical
  set H := VFC.Rn n
  set U : Set B := ⋃ x ∈ (t : Set B), (chartAt H x).source
  haveI hsrc : ∀ x : B, SecondCountableTopology ↥(chartAt H x).source :=
    fun x => PartialHomeomorph.secondCountableTopology_source (chartAt H x)
  let V : {x // x ∈ (t : Set B)} → Set ↥U :=
    fun x => {y : ↥U | y.val ∈ (chartAt H (x : B)).source}
  have hVo : ∀ x, IsOpen (V x) := by
    intro x
    exact (chartAt H (x : B)).open_source.preimage continuous_subtype_val
  have hVsc : ∀ x, SecondCountableTopology ↥(V x) := by
    intro x
    let e : ↥(V x) ≃ₜ ↥((chartAt H (x : B)).source) :=
      { toFun := fun y => ⟨y.val.val, y.property⟩
        invFun := fun z => ⟨⟨z.val, by
            refine Set.mem_iUnion₂.mpr ⟨(x : B), x.property, z.property⟩⟩, z.property⟩
        left_inv := fun y => by rfl
        right_inv := fun z => by rfl
        continuous_toFun := by fun_prop
        continuous_invFun := by fun_prop }
    exact Homeomorph.secondCountableTopology e
  have hcover : ⋃ x, V x = Set.univ := by
    ext y
    simp only [Set.mem_iUnion, Set.mem_univ, iff_true]
    have hy : (y : B) ∈ U := y.property
    simp only [U, Set.mem_iUnion] at hy
    obtain ⟨x, hx, hyx⟩ := hy
    exact ⟨⟨x, hx⟩, hyx⟩
  exact TopologicalSpace.secondCountableTopology_of_countable_cover (U := V) hVo hcover

/-- Every compact subset of `ℝ × B` (with `B` a manifold, not necessarily second countable)
is second countable. -/
theorem secondCountable_compact_subset_prod {B : Type} [TopologicalSpace B] {n : ℕ}
    [ChartedSpace (VFC.Rn n) B] {K : Set (ℝ × B)} (hK : IsCompact K) :
    SecondCountableTopology ↥K := by
  classical
  set H := VFC.Rn n
  obtain ⟨t, ht⟩ := hK.elim_finite_subcover
    (fun x : B => (Set.univ : Set ℝ) ×ˢ (chartAt H x).source)
    (fun x => isOpen_univ.prod (chartAt H x).open_source)
    (by
      intro z _
      exact Set.mem_iUnion.mpr ⟨z.2, Set.mem_univ z.1, mem_chart_source H z.2⟩)
  set U : Set B := ⋃ x ∈ (t : Set B), (chartAt H x).source
  have hKsub : K ⊆ Set.univ ×ˢ U := by
    intro z hz
    have hz' : z ∈ ⋃ x ∈ (t : Set B), ((Set.univ : Set ℝ) ×ˢ (chartAt H x).source) := by
      simpa using ht hz
    simp only [Set.mem_iUnion] at hz'
    obtain ⟨x, hx, hzx⟩ := hz'
    exact ⟨trivial, Set.mem_iUnion₂.mpr ⟨x, hx, hzx.2⟩⟩
  haveI hU : SecondCountableTopology ↥U := secondCountable_open_chart_union t
  haveI hProd : SecondCountableTopology ↥(Set.univ ×ˢ U) := by
    let e : ↥((Set.univ : Set ℝ) ×ˢ U) ≃ₜ ℝ × ↥U :=
      { toFun := fun z => (z.val.1, ⟨z.val.2, z.property.2⟩)
        invFun := fun p => ⟨(p.1, p.2.val), ⟨trivial, p.2.property⟩⟩
        left_inv := fun z => by rfl
        right_inv := fun p => by rfl
        continuous_toFun := by fun_prop
        continuous_invFun := by fun_prop }
    exact Homeomorph.secondCountableTopology e
  exact secondCountable_of_subset_of_secondCountable hKsub

end XT3PertGen
