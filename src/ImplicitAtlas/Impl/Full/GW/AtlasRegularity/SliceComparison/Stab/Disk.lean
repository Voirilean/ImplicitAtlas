import ImplicitAtlas.Specs.Full.GW.SliceComparisonStages

/-!
# Local codimension-two disks and finite disjoint unions of incidence divisors

Provides:
- `emptyDivisor`: the empty `IncidenceDivisor`.
- `disjointUnionDivisor`: finite pairwise-disjoint union of compact `IncidenceDivisor`s.
- `exists_transverse_proj`: a single continuous linear surjection `p : E →L[ℝ] ℝ × ℝ`
  simultaneously transverse to finitely many 2-dimensional subspaces.
- `exists_diskDivisor`: a compact codimension-two closed ball (or singleton when `dim E = 2`)
  inside a prescribed chart and open neighborhood, with polynomial boundary flattening.
-/

noncomputable section
open scoped Manifold ContDiff Topology RealInnerProductSpace
open Set Filter Topology ImplicitAtlas.Full ImplicitAtlas.Full.GW

namespace ImplicitAtlas.Impl.Full.GW.AtlasRegularity.SliceComparison.Stab

section AtlasHelpers

variable {E X : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace X] [ChartedSpace E X]

/-- Membership in `contDiffGroupoid ∞ 𝓘(ℝ, E)` from `ContDiffOn ℝ ∞` on source and target. -/
lemma mem_contDiffGroupoid_of_contDiffOn {e : PartialHomeomorph E E}
    (hf : ContDiffOn ℝ ∞ e e.source) (hi : ContDiffOn ℝ ∞ e.symm e.target) :
    e ∈ contDiffGroupoid ∞ 𝓘(ℝ, E) := by
  rw [contDiffGroupoid, mem_groupoid_of_pregroupoid]
  refine ⟨?_, ?_⟩
  · simpa [contDiffPregroupoid, Function.comp_def] using hf
  · simpa [contDiffPregroupoid, Function.comp_def] using hi

/-- Extract `ContDiffOn ℝ ∞` from membership in `contDiffGroupoid ∞ 𝓘(ℝ, E)`. -/
lemma contDiffOn_of_mem_contDiffGroupoid {e : PartialHomeomorph E E}
    (he : e ∈ contDiffGroupoid ∞ 𝓘(ℝ, E)) :
    ContDiffOn ℝ ∞ e e.source ∧ ContDiffOn ℝ ∞ e.symm e.target := by
  rw [contDiffGroupoid, mem_groupoid_of_pregroupoid] at he
  exact ⟨by simpa [contDiffPregroupoid, Function.comp_def] using he.1,
         by simpa [contDiffPregroupoid, Function.comp_def] using he.2⟩

/-- Composing a chart in the maximal atlas with a smooth local diffeomorphism of `E`
stays in the maximal atlas. -/
lemma chart_trans_mem_maximalAtlas [IsManifold 𝓘(ℝ, E) ∞ X]
    {c : PartialHomeomorph X E} (hc : c ∈ IsManifold.maximalAtlas 𝓘(ℝ, E) ∞ X)
    {e : PartialHomeomorph E E} (he : e ∈ contDiffGroupoid ∞ 𝓘(ℝ, E)) :
    c.trans e ∈ IsManifold.maximalAtlas 𝓘(ℝ, E) ∞ X := by
  have ⟨hef, hei⟩ := contDiffOn_of_mem_contDiffGroupoid he
  intro c' hc'
  have hcomp := hc c' hc'
  have ⟨h1f, h1i⟩ := contDiffOn_of_mem_contDiffGroupoid hcomp.1
  have ⟨h2f, h2i⟩ := contDiffOn_of_mem_contDiffGroupoid hcomp.2
  constructor
  · apply mem_contDiffGroupoid_of_contDiffOn
    · intro v hv
      exact ContDiffWithinAt.comp (g := c.symm ≫ₕ c') (f := e.symm) v
        (h1f _ ⟨hv.1.2, hv.2⟩) ((hei _ hv.1.1).mono fun w hw => hw.1.1)
        fun w hw => ⟨hw.1.2, hw.2⟩
    · intro y hy
      exact ContDiffWithinAt.comp (g := e) (f := (c.symm ≫ₕ c').symm) y
        (hef _ hy.2.2) ((h1i _ ⟨hy.1, hy.2.1⟩).mono fun w hw => ⟨hw.1, hw.2.1⟩)
        fun w hw => hw.2.2
  · apply mem_contDiffGroupoid_of_contDiffOn
    · intro y hy
      exact ContDiffWithinAt.comp (g := e) (f := c'.symm ≫ₕ c) y
        (hef _ hy.2.2) ((h2f _ ⟨hy.1, hy.2.1⟩).mono fun w hw => ⟨hw.1, hw.2.1⟩)
        fun w hw => hw.2.2
    · intro v hv
      exact ContDiffWithinAt.comp (g := (c'.symm ≫ₕ c).symm) (f := e.symm) v
        (h2i _ ⟨hv.1.2, hv.2⟩) ((hei _ hv.1.1).mono fun w hw => hw.1.1)
        fun w hw => ⟨hw.1.2, hw.2⟩

/-- Restricting a chart in the maximal atlas to an open set stays in the maximal atlas. -/
lemma chart_restr_mem_maximalAtlas [IsManifold 𝓘(ℝ, E) ∞ X]
    {c : PartialHomeomorph X E} (hc : c ∈ IsManifold.maximalAtlas 𝓘(ℝ, E) ∞ X)
    {U : Set X} (_hU : IsOpen U) :
    c.restr U ∈ IsManifold.maximalAtlas 𝓘(ℝ, E) ∞ X := by
  intro c' hc'
  have hcomp := hc c' hc'
  have ⟨h1f, h1i⟩ := contDiffOn_of_mem_contDiffGroupoid hcomp.1
  have ⟨h2f, h2i⟩ := contDiffOn_of_mem_contDiffGroupoid hcomp.2
  constructor
  · apply mem_contDiffGroupoid_of_contDiffOn
    · exact h1f.mono fun y hy => ⟨hy.1.1, hy.2⟩
    · exact h1i.mono fun v hv => ⟨hv.1, hv.2.1⟩
  · apply mem_contDiffGroupoid_of_contDiffOn
    · exact h2f.mono fun v hv => ⟨hv.1, hv.2.1⟩
    · exact h2i.mono fun y hy => ⟨hy.1.1, hy.2⟩

/-- Translation `v ↦ v + a` as a smooth `PartialHomeomorph E E`. -/
def transAddChart (a : E) : PartialHomeomorph E E :=
  (Homeomorph.addRight a).toPartialHomeomorph

lemma transAddChart_mem_groupoid (a : E) :
    transAddChart a ∈ contDiffGroupoid ∞ 𝓘(ℝ, E) := by
  apply mem_contDiffGroupoid_of_contDiffOn
  · exact ((contDiff_id (𝕜 := ℝ) (E := E)).add contDiff_const).contDiffOn
  · exact ((contDiff_id (𝕜 := ℝ) (E := E)).add contDiff_const).contDiffOn

/-- For a chart `c` in the maximal atlas, `mfderiv c x` is surjective at every `x ∈ c.source`. -/
lemma mfderiv_chart_surjective [IsManifold 𝓘(ℝ, E) ∞ X]
    {c : PartialHomeomorph X E} (hc : c ∈ IsManifold.maximalAtlas 𝓘(ℝ, E) ∞ X)
    {x : X} (hx : x ∈ c.source) :
    Function.Surjective (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) (fun y => 𝓘(ℝ, E) (c y)) x) := by
  have h1 : ContMDiffAt 𝓘(ℝ, E) 𝓘(ℝ, E) ∞ c x :=
    contMDiffAt_of_mem_maximalAtlas hc hx
  have h2 : ContMDiffAt 𝓘(ℝ, E) 𝓘(ℝ, E) ∞ c.symm (c x) :=
    contMDiffAt_symm_of_mem_maximalAtlas hc (c.map_source hx)
  have hcomp : (fun y => c (c.symm y)) =ᶠ[𝓝 (c x)] id := by
    filter_upwards [c.open_target.mem_nhds (c.map_source hx)] with y hy
    exact c.right_inv hy
  have hmd1 : MDifferentiableAt 𝓘(ℝ, E) 𝓘(ℝ, E) c x := h1.mdifferentiableAt (by simp)
  have hmd2 : MDifferentiableAt 𝓘(ℝ, E) 𝓘(ℝ, E) c.symm (c x) := h2.mdifferentiableAt (by simp)
  have hid : (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) c x).comp
      (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) c.symm (c x)) =
      ContinuousLinearMap.id ℝ (TangentSpace 𝓘(ℝ, E) (c x)) := by
    have hch := mfderiv_comp (c x) (by simpa [c.left_inv hx] using hmd1) hmd2
    rw [c.left_inv hx] at hch
    have hEq : mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) (c ∘ c.symm) (c x) =
        mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) id (c x) := hcomp.mfderiv_eq
    rw [mfderiv_id] at hEq
    rw [← hEq, ← hch]
  intro v
  refine ⟨mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) c.symm (c x) v, ?_⟩
  have h := DFunLike.congr_fun hid v
  simpa using h

end AtlasHelpers

section EmptyAndUnion

variable {E X : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace X] [ChartedSpace E X]

/-- The empty incidence divisor. -/
def emptyDivisor (hM : IsManifold 𝓘(ℝ, E) ∞ X) (hF : FiniteDimensional ℝ E) :
    IncidenceDivisor E X where
  manifold := hM
  finite := hF
  carrier := ∅
  bdry := ∅
  bdry_subset := Subset.rfl
  tangent := fun _ => ⊤
  localModel := fun _ hx => hx.elim
  compact := isCompact_empty

/-- Finite pairwise-disjoint union of compact incidence divisors in a Hausdorff manifold. -/
def disjointUnionDivisor [T2Space X]
    (hM : IsManifold 𝓘(ℝ, E) ∞ X) (hF : FiniteDimensional ℝ E)
    {ι : Type} [Fintype ι] [DecidableEq ι]
    (D : ι → IncidenceDivisor E X)
    (hdisj : Pairwise fun i j => Disjoint (D i).carrier (D j).carrier) :
    IncidenceDivisor E X := by
  classical
  exact
    { manifold := hM
      finite := hF
      carrier := ⋃ i, (D i).carrier
      bdry := ⋃ i, (D i).bdry
      bdry_subset := Set.iUnion_mono fun i => (D i).bdry_subset
      tangent := fun x =>
        if h : ∃ i, x ∈ (D i).carrier then (D h.choose).tangent x else ⊤
      compact := isCompact_iUnion fun i => (D i).compact
      localModel := by
        letI : IsManifold 𝓘(ℝ, E) ∞ X := hM
        intro x hx
        obtain ⟨i, hxi⟩ := Set.mem_iUnion.mp hx
        have hchoose : (⟨i, hxi⟩ : ∃ j, x ∈ (D j).carrier).choose = i := by
          by_contra hne
          exact Set.disjoint_left.mp (hdisj hne)
            (⟨i, hxi⟩ : ∃ j, x ∈ (D j).carrier).choose_spec hxi
        have htan : (if h : ∃ j, x ∈ (D j).carrier then (D h.choose).tangent x else ⊤) =
            (D i).tangent x := by
          rw [dif_pos ⟨i, hxi⟩, hchoose]
        obtain ⟨c, hc, hxc, p, hp, hnorm, htan_i, hcases⟩ := (D i).localModel x hxi
        let U : Set X := (⋃ (j : ι) (_ : j ≠ i), (D j).carrier)ᶜ
        have hU_open : IsOpen U :=
          (isClosed_iUnion_of_finite fun j =>
            isClosed_iUnion_of_finite fun _ => (D j).compact.isClosed).isOpen_compl
        have hxU : x ∈ U := by
          simp only [U, Set.mem_compl_iff, Set.mem_iUnion, not_exists]
          intro j hji hxj
          exact Set.disjoint_left.mp (hdisj hji) hxj hxi
        let c' := c.restr U
        have hc' : c' ∈ IsManifold.maximalAtlas 𝓘(ℝ, E) ∞ X :=
          chart_restr_mem_maximalAtlas hc hU_open
        have hxc' : x ∈ c'.source := by
          simpa [c', hU_open.interior_eq] using And.intro hxc hxU
        have hφ_eq : (fun y => 𝓘(ℝ, E) (c' y)) =ᶠ[𝓝 x] (fun y => 𝓘(ℝ, E) (c y)) := by
          filter_upwards [(c'.open_source).mem_nhds hxc'] with y _
          rfl
        have hmf_eq : mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) (fun y => 𝓘(ℝ, E) (c' y)) x =
            mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) (fun y => 𝓘(ℝ, E) (c y)) x :=
          hφ_eq.mfderiv_eq
        have hmem_other : ∀ y ∈ c'.source, ∀ j ≠ i, y ∉ (D j).carrier := by
          intro y hy j hji hyj
          have hyU : y ∈ U := by
            have := hy.2
            rwa [hU_open.interior_eq] at this
          simp only [U, Set.mem_compl_iff, Set.mem_iUnion, not_exists] at hyU
          exact hyU j hji hyj
        have hcar_iff : ∀ y ∈ c'.source, (y ∈ ⋃ j, (D j).carrier) ↔ y ∈ (D i).carrier := by
          intro y hy
          constructor
          · intro h
            obtain ⟨j, hyj⟩ := Set.mem_iUnion.mp h
            by_cases hji : j = i
            · exact hji ▸ hyj
            · exact absurd hyj (hmem_other y hy j hji)
          · intro h
            exact Set.mem_iUnion.mpr ⟨i, h⟩
        have hbdry_iff : ∀ y ∈ c'.source, (y ∈ ⋃ j, (D j).bdry) ↔ y ∈ (D i).bdry := by
          intro y hy
          constructor
          · intro h
            obtain ⟨j, hyj⟩ := Set.mem_iUnion.mp h
            by_cases hji : j = i
            · exact hji ▸ hyj
            · exact absurd ((D j).bdry_subset hyj) (hmem_other y hy j hji)
          · intro h
            exact Set.mem_iUnion.mpr ⟨i, h⟩
        refine ⟨c', hc', hxc', p, hp, ?_, ?_, ?_⟩
        · rw [hmf_eq]; exact hnorm
        · dsimp only; rw [htan, hmf_eq]; exact htan_i
        · rcases hcases with ⟨hxnb, hall⟩ | ⟨hxb, t, ht, hall⟩
          · left
            refine ⟨fun h => hxnb ((hbdry_iff x hxc').mp h), fun y hy => ?_⟩
            rw [hcar_iff y hy, hbdry_iff y hy]
            exact hall y hy.1
          · right
            refine ⟨(hbdry_iff x hxc').mpr hxb, t, ht, fun y hy => ?_⟩
            rw [hcar_iff y hy, hbdry_iff y hy]
            exact hall y hy.1 }

end EmptyAndUnion

section TransverseProjection

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Given finitely many nonzero vectors in a real vector space, there exists a linear
functional nonzero on all of them. -/
lemma exists_linear_ne_zero_of_finite {ι : Type*} [Fintype ι]
    (v : ι → E) (hv : ∀ i, v i ≠ 0) :
    ∃ f : E →ₗ[ℝ] ℝ, ∀ i, f (v i) ≠ 0 := by
  classical
  suffices h : ∀ s : Finset ι, ∃ f : E →ₗ[ℝ] ℝ, ∀ i ∈ s, f (v i) ≠ 0 by
    obtain ⟨f, hf⟩ := h Finset.univ
    exact ⟨f, fun i => hf i (Finset.mem_univ i)⟩
  intro s
  induction s using Finset.induction_on with
  | empty => exact ⟨0, by simp⟩
  | @insert a s ha ih =>
    obtain ⟨f, hf⟩ := ih
    obtain ⟨g, hg⟩ : ∃ g : E →ₗ[ℝ] ℝ, g (v a) ≠ 0 := by
      have hne : (v a : E) ≠ 0 := hv a
      obtain ⟨g, hg⟩ := exists_dual_vector ℝ (v a) hne
      refine ⟨g.toLinearMap, ?_⟩
      change g (v a) ≠ 0
      rw [hg.2]
      exact norm_ne_zero_iff.mpr hne
    let bad : Set ℝ := ⋃ i ∈ insert a s, {t : ℝ | f (v i) + t * g (v i) = 0}
    have hbad_fin : bad.Finite := by
      refine (insert a s).finite_toSet.biUnion fun i hi => ?_
      by_cases hgi : g (v i) = 0
      · by_cases hfi : f (v i) = 0
        · rcases Finset.mem_insert.mp hi with rfl | his
          · exact absurd hgi hg
          · exact absurd hfi (hf i his)
        · have : {t : ℝ | f (v i) + t * g (v i) = 0} = ∅ := by
            ext t; simp [hgi, hfi]
          rw [this]; exact Set.finite_empty
      · have : {t : ℝ | f (v i) + t * g (v i) = 0} = {-f (v i) / g (v i)} := by
          ext t
          simp only [Set.mem_setOf_eq, Set.mem_singleton_iff]
          constructor
          · intro ht
            have : t * g (v i) = -f (v i) := by linarith
            exact eq_div_of_mul_eq hgi this
          · intro ht
            rw [ht, div_mul_cancel₀ _ hgi]
            ring
        rw [this]; exact Set.finite_singleton _
    have hne_compl : badᶜ.Nonempty := by
      have h := (Set.infinite_univ.diff hbad_fin).nonempty
      simpa [Set.diff_eq] using h
    obtain ⟨t, ht⟩ := hne_compl
    refine ⟨f + t • g, fun i hi => ?_⟩
    intro h0
    apply ht
    exact Set.mem_biUnion hi (by simpa [LinearMap.add_apply, LinearMap.smul_apply] using h0)

/-- Given a nonempty finite family of injective `ℝ`-linear maps `L_i : ℂ →ₗ[ℝ] E`,
there exists a surjective continuous linear map `p : E →L[ℝ] ℝ × ℝ` such that
`range L_i ⊔ ker p = ⊤` for every `i`. -/
lemma exists_transverse_proj [FiniteDimensional ℝ E] {ι : Type*} [Fintype ι] [Nonempty ι]
    (L : ι → (ℂ →ₗ[ℝ] E)) (hL : ∀ i, Function.Injective (L i)) :
    ∃ p : E →L[ℝ] ℝ × ℝ, Function.Surjective p ∧
      ∀ i, LinearMap.range (L i) ⊔ LinearMap.ker p.toLinearMap = ⊤ := by
  let u : ι → E := fun i => L i 1
  let v : ι → E := fun i => L i Complex.I
  have hu : ∀ i, u i ≠ 0 := fun i h => by
    have : (1 : ℂ) = 0 := hL i (by simpa [u] using h)
    exact one_ne_zero this
  obtain ⟨f₁, hf₁⟩ := exists_linear_ne_zero_of_finite u hu
  let v' : ι → E := fun i => f₁ (u i) • v i - f₁ (v i) • u i
  have hv' : ∀ i, v' i ≠ 0 := fun i h => by
    have hlin : L i (f₁ (u i) • Complex.I - f₁ (v i) • (1 : ℂ)) = 0 := by
      rw [map_sub, map_smul, map_smul]
      exact h
    have hz : f₁ (u i) • Complex.I - f₁ (v i) • (1 : ℂ) = 0 := hL i (by simpa using hlin)
    have him : (f₁ (u i) • Complex.I - f₁ (v i) • (1 : ℂ)).im = 0 := congrArg Complex.im hz
    simp only [Complex.sub_im, Complex.real_smul, Complex.mul_im, Complex.ofReal_re,
      Complex.ofReal_im, Complex.I_re, Complex.I_im, Complex.one_re, Complex.one_im,
      mul_one, mul_zero, zero_mul, add_zero, sub_zero] at him
    exact hf₁ i him
  obtain ⟨f₂, hf₂⟩ := exists_linear_ne_zero_of_finite v' hv'
  let pLin : E →ₗ[ℝ] ℝ × ℝ := f₁.prod f₂
  let p : E →L[ℝ] ℝ × ℝ := LinearMap.toContinuousLinearMap pLin
  have hcomp_surj : ∀ i, Function.Surjective (pLin.comp (L i)) := by
    intro i ⟨a, b⟩
    let d : ℝ := f₁ (u i) * f₂ (v i) - f₁ (v i) * f₂ (u i)
    have hd : d ≠ 0 := by
      have : f₂ (v' i) = d := by
        simp only [v', d, map_sub, map_smul, smul_eq_mul]
      rw [← this]
      exact hf₂ i
    let α : ℝ := (a * f₂ (v i) - b * f₁ (v i)) / d
    let β : ℝ := (f₁ (u i) * b - f₂ (u i) * a) / d
    refine ⟨α • (1 : ℂ) + β • Complex.I, ?_⟩
    apply Prod.ext
    · change f₁ (L i (α • (1 : ℂ) + β • Complex.I)) = a
      simp only [map_add, map_smul, smul_eq_mul]
      change α * f₁ (u i) + β * f₁ (v i) = a
      simp only [α, β]
      field_simp [hd]
      simp only [d]; ring
    · change f₂ (L i (α • (1 : ℂ) + β • Complex.I)) = b
      simp only [map_add, map_smul, smul_eq_mul]
      change α * f₂ (u i) + β * f₂ (v i) = b
      simp only [α, β]
      field_simp [hd]
      simp only [d]; ring
  have hp_surj : Function.Surjective p := by
    obtain ⟨i₀⟩ := (inferInstance : Nonempty ι)
    intro y
    obtain ⟨z, hz⟩ := hcomp_surj i₀ y
    exact ⟨L i₀ z, hz⟩
  refine ⟨p, hp_surj, fun i => ?_⟩
  rw [eq_top_iff]
  intro w _
  obtain ⟨z, hz⟩ := hcomp_surj i (p w)
  have hker : w - L i z ∈ LinearMap.ker p.toLinearMap := by
    rw [LinearMap.mem_ker]
    change pLin (w - L i z) = 0
    rw [map_sub, sub_eq_zero]
    exact hz.symm
  rw [show w = L i z + (w - L i z) by abel]
  exact Submodule.add_mem_sup (LinearMap.mem_range_self (L i) z) hker

end TransverseProjection

section DiskDivisor

variable {E X : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace X] [ChartedSpace E X]

/-- Polynomial boundary-flattening map on a Euclidean space around `q₀` with `‖q₀‖ = ρ > 0`:
`g(q) = q + ((ρ² - ‖q‖²) - ⟪q₀, q⟫) / ρ² • q₀`. -/
private def flattenMap {d : ℕ} (q₀ : EuclideanSpace ℝ (Fin d)) (ρ : ℝ)
    (q : EuclideanSpace ℝ (Fin d)) : EuclideanSpace ℝ (Fin d) :=
  q + (((ρ ^ 2 - ‖q‖ ^ 2) - ⟪q₀, q⟫) / ρ ^ 2) • q₀

private lemma inner_flattenMap {d : ℕ} (q₀ : EuclideanSpace ℝ (Fin d)) {ρ : ℝ}
    (hρ : 0 < ρ) (hq₀ : ‖q₀‖ = ρ) (q : EuclideanSpace ℝ (Fin d)) :
    ⟪q₀, flattenMap q₀ ρ q⟫ = ρ ^ 2 - ‖q‖ ^ 2 := by
  unfold flattenMap
  rw [inner_add_right, inner_smul_right, real_inner_self_eq_norm_sq, hq₀]
  have hρ2 : ρ ^ 2 ≠ 0 := pow_ne_zero 2 hρ.ne'
  field_simp [hρ2]

private lemma contDiff_flattenMap {d : ℕ} (q₀ : EuclideanSpace ℝ (Fin d)) (ρ : ℝ) :
    ContDiff ℝ ω (flattenMap q₀ ρ) := by
  unfold flattenMap
  refine contDiff_id.add (ContDiff.smul ?_ contDiff_const)
  refine ContDiff.div_const ?_ (ρ ^ 2)
  refine (contDiff_const.sub ?_).sub ?_
  · have hnorm : (fun q : EuclideanSpace ℝ (Fin d) => ‖q‖ ^ 2) = fun q => ⟪q, q⟫ := by
      ext q; exact (real_inner_self_eq_norm_sq q).symm
    rw [hnorm]
    exact contDiff_id.inner ℝ contDiff_id
  · exact contDiff_const.inner ℝ contDiff_id

private def flattenDeriv {d : ℕ} (q₀ : EuclideanSpace ℝ (Fin d)) (ρ : ℝ) :
    EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d) :=
  ContinuousLinearMap.id ℝ _ -
    ((3 / ρ ^ 2) • (innerSL ℝ q₀)).smulRight q₀

private def flattenDerivInv {d : ℕ} (q₀ : EuclideanSpace ℝ (Fin d)) (ρ : ℝ) :
    EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d) :=
  ContinuousLinearMap.id ℝ _ -
    ((3 / (2 * ρ ^ 2)) • (innerSL ℝ q₀)).smulRight q₀

private lemma flattenDeriv_equiv {d : ℕ} (q₀ : EuclideanSpace ℝ (Fin d)) {ρ : ℝ}
    (hρ : 0 < ρ) (hq₀ : ‖q₀‖ = ρ) :
    (flattenDeriv q₀ ρ).comp (flattenDerivInv q₀ ρ) = ContinuousLinearMap.id ℝ _ ∧
    (flattenDerivInv q₀ ρ).comp (flattenDeriv q₀ ρ) = ContinuousLinearMap.id ℝ _ := by
  have hρ2 : ρ ^ 2 ≠ 0 := pow_ne_zero 2 hρ.ne'
  constructor
  · ext v
    simp only [flattenDeriv, flattenDerivInv, ContinuousLinearMap.comp_apply,
      ContinuousLinearMap.sub_apply, ContinuousLinearMap.id_apply,
      ContinuousLinearMap.smulRight_apply, ContinuousLinearMap.smul_apply,
      innerSL_apply, smul_eq_mul, inner_sub_right, inner_smul_right,
      real_inner_self_eq_norm_sq, hq₀]
    rw [sub_sub, ← add_smul]
    have hcoeff :
        3 / (2 * ρ ^ 2) * ⟪q₀, v⟫ + 3 / ρ ^ 2 * (⟪q₀, v⟫ - 3 / (2 * ρ ^ 2) * ⟪q₀, v⟫ * ρ ^ 2) =
          0 := by
      field_simp [hρ2]; ring
    rw [hcoeff, zero_smul, sub_zero]
  · ext v
    simp only [flattenDeriv, flattenDerivInv, ContinuousLinearMap.comp_apply,
      ContinuousLinearMap.sub_apply, ContinuousLinearMap.id_apply,
      ContinuousLinearMap.smulRight_apply, ContinuousLinearMap.smul_apply,
      innerSL_apply, smul_eq_mul, inner_sub_right, inner_smul_right,
      real_inner_self_eq_norm_sq, hq₀]
    rw [sub_sub, ← add_smul]
    have hcoeff :
        3 / ρ ^ 2 * ⟪q₀, v⟫ + 3 / (2 * ρ ^ 2) * (⟪q₀, v⟫ - 3 / ρ ^ 2 * ⟪q₀, v⟫ * ρ ^ 2) = 0 := by
      field_simp [hρ2]; ring
    rw [hcoeff, zero_smul, sub_zero]

private lemma hasStrictFDerivAt_flattenMap {d : ℕ} (q₀ : EuclideanSpace ℝ (Fin d)) {ρ : ℝ}
    (_hρ : 0 < ρ) :
    HasStrictFDerivAt (flattenMap q₀ ρ) (flattenDeriv q₀ ρ) q₀ := by
  have hcd : ContDiffAt ℝ ω (flattenMap q₀ ρ) q₀ := (contDiff_flattenMap q₀ ρ).contDiffAt
  have hstrict := hcd.hasStrictFDerivAt (by simp)
  suffices hfd : HasFDerivAt (flattenMap q₀ ρ) (flattenDeriv q₀ ρ) q₀ by
    rwa [hfd.fderiv] at hstrict
  unfold flattenMap
  have h1 : HasFDerivAt (fun q : EuclideanSpace ℝ (Fin d) => ‖q‖ ^ 2)
      ((2 : ℝ) • innerSL ℝ q₀) q₀ := by
    have hnorm : (fun q : EuclideanSpace ℝ (Fin d) => ‖q‖ ^ 2) = fun q => ⟪q, q⟫ := by
      ext q; exact (real_inner_self_eq_norm_sq q).symm
    rw [hnorm]
    have h := (hasFDerivAt_id q₀).inner ℝ (hasFDerivAt_id q₀)
    convert h using 1
    apply ContinuousLinearMap.ext
    intro v
    simp only [ContinuousLinearMap.smul_apply, innerSL_apply, smul_eq_mul,
      ContinuousLinearMap.comp_apply, ContinuousLinearMap.prod_apply, ContinuousLinearMap.id_apply,
      fderivInnerCLM_apply, id_eq]
    rw [real_inner_comm v q₀, two_mul]
  have h2 : HasFDerivAt (fun q : EuclideanSpace ℝ (Fin d) => ⟪q₀, q⟫) (innerSL ℝ q₀) q₀ :=
    (innerSL ℝ q₀).hasFDerivAt
  have h3 : HasFDerivAt (fun q : EuclideanSpace ℝ (Fin d) =>
      ((ρ ^ 2 - ‖q‖ ^ 2) - ⟪q₀, q⟫) / ρ ^ 2)
      ((-(3 / ρ ^ 2)) • innerSL ℝ q₀) q₀ := by
    have ha := ((hasFDerivAt_const (ρ ^ 2) q₀).sub h1).sub h2
    have hb := ha.mul_const (ρ ^ 2)⁻¹
    have heq_f : (fun q : EuclideanSpace ℝ (Fin d) => ((ρ ^ 2 - ‖q‖ ^ 2) - ⟪q₀, q⟫) / ρ ^ 2) =
        fun q => ((ρ ^ 2 - ‖q‖ ^ 2) - ⟪q₀, q⟫) * (ρ ^ 2)⁻¹ := by
      ext q; exact div_eq_mul_inv _ _
    have heq_d : (-(3 / ρ ^ 2)) • innerSL ℝ q₀ =
        (ρ ^ 2)⁻¹ • ((0 : EuclideanSpace ℝ (Fin d) →L[ℝ] ℝ) - (2 : ℝ) • innerSL ℝ q₀ - innerSL ℝ q₀) := by
      apply ContinuousLinearMap.ext
      intro v
      simp only [ContinuousLinearMap.smul_apply, ContinuousLinearMap.sub_apply,
        ContinuousLinearMap.zero_apply, ContinuousLinearMap.neg_apply, innerSL_apply, smul_eq_mul]
      ring
    rw [heq_f, heq_d]
    exact hb
  have h4 := (hasFDerivAt_id q₀).add (h3.smul_const q₀)
  convert h4 using 1
  apply ContinuousLinearMap.ext
  intro v
  simp [flattenDeriv, sub_eq_add_neg]

set_option maxHeartbeats 800000 in
/-- Construct a compact codimension-two closed disk (or singleton when `dim E = 2`) centered at
`x₀` inside a prescribed chart `c` and open neighborhood `U`, with tangent space at `x₀` equal
to `ker (p ∘ d c)`. -/
theorem exists_diskDivisor [FiniteDimensional ℝ E]
    (hM : IsManifold 𝓘(ℝ, E) ∞ X)
    {x₀ : X} {c : PartialHomeomorph X E}
    (hc : c ∈ IsManifold.maximalAtlas 𝓘(ℝ, E) ∞ X) (hx₀ : x₀ ∈ c.source)
    {p : E →L[ℝ] ℝ × ℝ} (hp : Function.Surjective p)
    {U : Set X} (hU_open : IsOpen U) (hx₀U : x₀ ∈ U) :
    ∃ D : IncidenceDivisor E X,
      x₀ ∈ D.interior ∧
      D.carrier ⊆ U ∧
      D.carrier ⊆ c.source ∧
      (∀ y ∈ D.carrier, p (c y - c x₀) = 0) ∧
      D.tangent x₀ = LinearMap.ker (p.comp (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) c x₀)).toLinearMap := by
  letI : IsManifold 𝓘(ℝ, E) ∞ X := hM
  let c₀ : PartialHomeomorph X E := c.restr U
  have hc₀ : c₀ ∈ IsManifold.maximalAtlas 𝓘(ℝ, E) ∞ X :=
    chart_restr_mem_maximalAtlas hc hU_open
  have hc₀_src : c₀.source = c.source ∩ U := by
    simp [c₀, hU_open.interior_eq]
  have hx₀c₀ : x₀ ∈ c₀.source := hc₀_src.symm ▸ ⟨hx₀, hx₀U⟩
  -- Split `E ≃L[ℝ] (ℝ × ℝ) × EuclideanSpace ℝ (Fin d)` where `d = finrank ℝ (ker p)`.
  let K := LinearMap.ker p.toLinearMap
  let d : ℕ := Module.finrank ℝ K
  have hfd : Module.finrank ℝ K = Module.finrank ℝ (EuclideanSpace ℝ (Fin d)) := by
    simp [d]
  let eK : K ≃ₗ[ℝ] EuclideanSpace ℝ (Fin d) := LinearEquiv.ofFinrankEq K _ hfd
  obtain ⟨e₁, he₁⟩ := hp (1, 0)
  obtain ⟨e₂, he₂⟩ := hp (0, 1)
  let s : (ℝ × ℝ) →ₗ[ℝ] E :=
    { toFun := fun y => y.1 • e₁ + y.2 • e₂
      map_add' := fun y z => by simp [add_smul]; abel
      map_smul' := fun r y => by simp [smul_add, mul_smul] }
  have hps : ∀ y : ℝ × ℝ, p (s y) = y := fun y => by
    simp only [s, LinearMap.coe_mk, AddHom.coe_mk, map_add, map_smul, he₁, he₂]
    ext <;> simp
  let eLin : E ≃ₗ[ℝ] (ℝ × ℝ) × EuclideanSpace ℝ (Fin d) :=
    { toFun := fun v =>
        (p v, eK ⟨v - s (p v), by
          rw [LinearMap.mem_ker]
          change p (v - s (p v)) = 0
          rw [map_sub, hps, sub_self]⟩)
      invFun := fun z => s z.1 + (eK.symm z.2).1
      map_add' := fun v w => by
        apply Prod.ext
        · exact map_add p v w
        · change eK ⟨v + w - s (p (v + w)), _⟩ =
            eK ⟨v - s (p v), _⟩ + eK ⟨w - s (p w), _⟩
          rw [← map_add]
          congr 1
          apply Subtype.ext
          change v + w - s (p (v + w)) = (v - s (p v)) + (w - s (p w))
          rw [map_add, map_add]
          abel
      map_smul' := fun r v => by
        apply Prod.ext
        · exact map_smul p r v
        · change eK ⟨r • v - s (p (r • v)), _⟩ = r • eK ⟨v - s (p v), _⟩
          rw [← map_smul]
          congr 1
          apply Subtype.ext
          change r • v - s (p (r • v)) = r • (v - s (p v))
          rw [map_smul, map_smul, smul_sub]
      left_inv := fun v => by
        simp only [LinearEquiv.symm_apply_apply]
        abel
      right_inv := fun z => by
        apply Prod.ext
        · have hk : p (eK.symm z.2).1 = 0 := (eK.symm z.2).2
          simp [map_add, hps, hk]
        · have hk : p (eK.symm z.2).1 = 0 := (eK.symm z.2).2
          have hsub : s z.1 + (eK.symm z.2).1 - s (p (s z.1 + (eK.symm z.2).1)) =
              (eK.symm z.2).1 := by
            rw [map_add, hps, hk, add_zero]
            abel
          have hsub_mem : s z.1 + (eK.symm z.2).1 - s (p (s z.1 + (eK.symm z.2).1)) ∈ K := by
            rw [LinearMap.mem_ker]; change p _ = 0; rw [map_sub, hps, sub_self]
          have hsub' : (⟨s z.1 + (eK.symm z.2).1 - s (p (s z.1 + (eK.symm z.2).1)), hsub_mem⟩ : K) =
              eK.symm z.2 := Subtype.ext hsub
          change eK ⟨s z.1 + (eK.symm z.2).1 - s (p (s z.1 + (eK.symm z.2).1)), _⟩ = z.2
          rw [hsub', LinearEquiv.apply_symm_apply] }
  let e : E ≃L[ℝ] (ℝ × ℝ) × EuclideanSpace ℝ (Fin d) := eLin.toContinuousLinearEquiv
  have he1 : ∀ v : E, (e v).1 = p v := fun _ => rfl
  by_cases hd0 : d = 0
  · -- Case `d = 0`: `p` is injective, so `{x₀}` is itself a codimension-two submanifold!
    have hp_inj : Function.Injective p := by
      intro v w hvw
      have h0 : p (v - w) = 0 := by rw [map_sub, hvw, sub_self]
      have hsub : Subsingleton (EuclideanSpace ℝ (Fin d)) := by
        rw [hd0]; infer_instance
      have he_eq : e (v - w) = 0 := by
        apply Prod.ext
        · exact h0
        · exact Subsingleton.elim _ _
      have hvw0 : v - w = 0 := e.injective (by simpa using he_eq)
      exact sub_eq_zero.mp hvw0
    let c' : PartialHomeomorph X E := c₀.trans (transAddChart (-c x₀))
    have hc' : c' ∈ IsManifold.maximalAtlas 𝓘(ℝ, E) ∞ X :=
      chart_trans_mem_maximalAtlas hc₀ (transAddChart_mem_groupoid (-c x₀))
    have hx₀c' : x₀ ∈ c'.source := by
      simp [c', transAddChart, hx₀c₀]
    have hmf_eq : mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) (fun y => 𝓘(ℝ, E) (c' y)) x₀ =
        mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) c x₀ := by
      have h1 : (fun y => 𝓘(ℝ, E) (c' y)) =ᶠ[𝓝 x₀] (fun y => c y + (-c x₀)) := by
        filter_upwards [c₀.open_source.mem_nhds hx₀c₀] with y _
        rfl
      have h2 : MDifferentiableAt 𝓘(ℝ, E) 𝓘(ℝ, E) c x₀ :=
        (contMDiffAt_of_mem_maximalAtlas hc hx₀).mdifferentiableAt (by simp)
      rw [h1.mfderiv_eq]
      have hadd := mfderiv_comp x₀ (I := 𝓘(ℝ, E)) (I' := 𝓘(ℝ, E)) (I'' := 𝓘(ℝ, E))
        (g := fun v : E => v + (-c x₀)) (f := c)
        ((contDiff_id.add contDiff_const).contMDiff.contMDiffAt.mdifferentiableAt le_top) h2
      have htr : mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) (fun v : E => v + (-c x₀)) (c x₀) =
          ContinuousLinearMap.id ℝ E := by
        rw [mfderiv_eq_fderiv]
        exact ((hasFDerivAt_id (c x₀)).add_const (-c x₀)).fderiv
      change mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) ((fun v : E => v + (-c x₀)) ∘ c) x₀ = _
      rw [hadd, htr]
      rfl
    let D : IncidenceDivisor E X :=
      { manifold := hM
        finite := inferInstance
        carrier := {x₀}
        bdry := ∅
        bdry_subset := Set.empty_subset _
        tangent := fun x => LinearMap.ker (p.comp (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) c x)).toLinearMap
        compact := isCompact_singleton
        localModel := by
          intro x hx
          rcases Set.mem_singleton_iff.mp hx with rfl
          refine ⟨c', hc', hx₀c', p, hp, ?_, ?_, Or.inl ⟨Set.not_mem_empty _, fun y hy => ?_⟩⟩
          · rw [hmf_eq]
            exact hp.comp (mfderiv_chart_surjective hc hx₀)
          · rw [hmf_eq]
          · refine ⟨?_, Set.not_mem_empty _⟩
            have hyc₀ : y ∈ c₀.source := hy.1
            have hyc : y ∈ c.source := (hc₀_src ▸ hyc₀).1
            simp only [Set.mem_singleton_iff, modelWithCornersSelf_coe, id_eq]
            change y = x ↔ p (c y + -c x) = 0
            rw [← sub_eq_add_neg, show (0 : ℝ × ℝ) = p 0 from (map_zero p).symm, hp_inj.eq_iff,
              sub_eq_zero]
            exact ⟨fun h => by rw [h], fun h => c.injOn hyc hx₀ h⟩ }
    exact ⟨D, ⟨Set.mem_singleton x₀, Set.not_mem_empty _⟩,
      Set.singleton_subset_iff.mpr hx₀U, Set.singleton_subset_iff.mpr hx₀,
      fun y hy => by rw [Set.mem_singleton_iff.mp hy, sub_self, map_zero], rfl⟩
  · -- Case `0 < d`: closed Euclidean ball in `ker p` with polynomial boundary flattening.
    have hcont : Continuous (fun z : (ℝ × ℝ) × EuclideanSpace ℝ (Fin d) => c x₀ + e.symm z) :=
      continuous_const.add e.symm.continuous
    have h0_mem : c x₀ + e.symm 0 ∈ c₀.target := by
      simpa [c₀] using c₀.map_source hx₀c₀
    have hpre_open : IsOpen ((fun z => c x₀ + e.symm z) ⁻¹' c₀.target) :=
      c₀.open_target.preimage hcont
    obtain ⟨δ, hδ_pos, hδ_ball⟩ := Metric.isOpen_iff.mp hpre_open 0 h0_mem
    let ρ : ℝ := δ / 4
    have hρ_pos : 0 < ρ := by positivity
    have hball_target : ∀ v : E, p (v - c x₀) = 0 → ‖(e (v - c x₀)).2‖ ≤ ρ → v ∈ c₀.target := by
      intro v hp0 hle
      have hz : ‖e (v - c x₀)‖ < δ := by
        rw [Prod.norm_def, max_lt_iff]
        refine ⟨?_, ?_⟩
        · rw [he1, hp0, norm_zero]
          exact hδ_pos
        · have hρ_def : ρ = δ / 4 := rfl
          linarith
      have hmem : e (v - c x₀) ∈ Metric.ball 0 δ := by
        simpa [Metric.mem_ball, dist_zero_right] using hz
      have hmap := hδ_ball hmem
      simpa [add_sub_cancel] using hmap
    let ballE : Set E := {v | p (v - c x₀) = 0 ∧ ‖(e (v - c x₀)).2‖ ≤ ρ}
    let sphE : Set E := {v | p (v - c x₀) = 0 ∧ ‖(e (v - c x₀)).2‖ = ρ}
    have hballE_sub : ballE ⊆ c₀.target := fun v hv => hball_target v hv.1 hv.2
    have hballE_compact : IsCompact ballE := by
      have himg : ballE = (fun q : EuclideanSpace ℝ (Fin d) => c x₀ + e.symm (0, q)) ''
          Metric.closedBall 0 ρ := by
        ext v
        simp only [ballE, Set.mem_setOf_eq, Set.mem_image, Metric.mem_closedBall, dist_zero_right]
        constructor
        · rintro ⟨hp0, hle⟩
          refine ⟨(e (v - c x₀)).2, hle, ?_⟩
          have hpair : ((0 : ℝ × ℝ), (e (v - c x₀)).2) = e (v - c x₀) := by
            apply Prod.ext
            · exact hp0.symm
            · rfl
          rw [hpair, e.symm_apply_apply, add_sub_cancel]
        · rintro ⟨q, hq, rfl⟩
          rw [add_sub_cancel_left]
          refine ⟨?_, by simpa using hq⟩
          rw [← he1, e.apply_symm_apply]
      rw [himg]
      exact (isCompact_closedBall 0 ρ).image
        (continuous_const.add (e.symm.continuous.comp (continuous_const.prod_mk continuous_id)))
    let carrier : Set X := c₀.symm '' ballE
    let bdry : Set X := c₀.symm '' sphE
    have hbdry_sub : bdry ⊆ carrier := Set.image_mono fun v hv => ⟨hv.1, le_of_eq hv.2⟩
    have hcarrier_sub_c₀ : carrier ⊆ c₀.source := by
      rintro y ⟨v, hv, rfl⟩
      exact c₀.map_target (hballE_sub hv)
    have hcarrier_compact : IsCompact carrier :=
      hballE_compact.image_of_continuousOn (c₀.continuousOn_symm.mono hballE_sub)
    have hx₀_ball : c x₀ ∈ ballE := by
      simp [ballE, hρ_pos.le]
    have hx₀_mem : x₀ ∈ carrier := ⟨c x₀, hx₀_ball, c₀.left_inv hx₀c₀⟩
    have hx₀_nbdry : x₀ ∉ bdry := by
      rintro ⟨v, ⟨hpv, hnorm⟩, hv⟩
      have hv_t : v ∈ c₀.target := hballE_sub ⟨hpv, le_of_eq hnorm⟩
      have hvc : v = c x₀ := by
        have := congrArg c₀ hv
        rwa [c₀.right_inv hv_t] at this
      rw [hvc, sub_self, map_zero, Prod.snd_zero, norm_zero] at hnorm
      linarith
    have hmem_carrier_iff : ∀ y ∈ c₀.source,
        y ∈ carrier ↔ p (c y - c x₀) = 0 ∧ ‖(e (c y - c x₀)).2‖ ≤ ρ := by
      intro y hy
      constructor
      · rintro ⟨v, hv, rfl⟩
        have hcy : c (c₀.symm v) = v := c₀.right_inv (hballE_sub hv)
        rw [hcy]
        exact hv
      · intro hv
        exact ⟨c y, hv, c₀.left_inv hy⟩
    have hmem_bdry_iff : ∀ y ∈ c₀.source,
        y ∈ bdry ↔ p (c y - c x₀) = 0 ∧ ‖(e (c y - c x₀)).2‖ = ρ := by
      intro y hy
      constructor
      · rintro ⟨v, hv, rfl⟩
        have hcy : c (c₀.symm v) = v := c₀.right_inv (hballE_sub ⟨hv.1, le_of_eq hv.2⟩)
        rw [hcy]
        exact hv
      · intro hv
        exact ⟨c y, hv, c₀.left_inv hy⟩
    let D : IncidenceDivisor E X :=
      { manifold := hM
        finite := inferInstance
        carrier := carrier
        bdry := bdry
        bdry_subset := hbdry_sub
        tangent := fun x => LinearMap.ker (p.comp (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) c x)).toLinearMap
        compact := hcarrier_compact
        localModel := by
          intro x hx
          have hxc₀ : x ∈ c₀.source := hcarrier_sub_c₀ hx
          have hxc : x ∈ c.source := (hc₀_src ▸ hxc₀).1
          have hcx_ball : p (c x - c x₀) = 0 ∧ ‖(e (c x - c x₀)).2‖ ≤ ρ :=
            (hmem_carrier_iff x hxc₀).mp hx
          by_cases hxb : ‖(e (c x - c x₀)).2‖ < ρ
          · -- Interior point of the closed ball
            let V : Set X := c₀.source ∩ c₀ ⁻¹' {v | ‖(e (v - c x₀)).2‖ < ρ}
            have hV_open : IsOpen V := by
              have hcont_n : Continuous (fun v : E => ‖(e (v - c x₀)).2‖) :=
                (continuous_snd.comp (e.continuous.comp (continuous_id.sub continuous_const))).norm
              exact c₀.continuousOn.isOpen_inter_preimage c₀.open_source
                (isOpen_lt hcont_n continuous_const)
            let c' : PartialHomeomorph X E :=
              (c₀.restr V).trans (transAddChart (-c x₀))
            have hc' : c' ∈ IsManifold.maximalAtlas 𝓘(ℝ, E) ∞ X :=
              chart_trans_mem_maximalAtlas (chart_restr_mem_maximalAtlas hc₀ hV_open)
                (transAddChart_mem_groupoid (-c x₀))
            have hxc' : x ∈ c'.source := by
              refine ⟨⟨hxc₀, ?_⟩, trivial⟩
              rw [hV_open.interior_eq]
              exact ⟨hxc₀, hxb⟩
            have hmf_eq : mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) (fun y => 𝓘(ℝ, E) (c' y)) x =
                mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) c x := by
              have h1 : (fun y => 𝓘(ℝ, E) (c' y)) =ᶠ[𝓝 x] (fun y => c y + (-c x₀)) := by
                filter_upwards [c'.open_source.mem_nhds hxc'] with y _
                rfl
              have h2 : MDifferentiableAt 𝓘(ℝ, E) 𝓘(ℝ, E) c x :=
                (contMDiffAt_of_mem_maximalAtlas hc hxc).mdifferentiableAt (by simp)
              rw [h1.mfderiv_eq]
              have hadd := mfderiv_comp x (I := 𝓘(ℝ, E)) (I' := 𝓘(ℝ, E)) (I'' := 𝓘(ℝ, E))
                (g := fun v : E => v + (-c x₀)) (f := c)
                ((contDiff_id.add contDiff_const).contMDiff.contMDiffAt.mdifferentiableAt le_top) h2
              have htr : mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) (fun v : E => v + (-c x₀)) (c x) =
                  ContinuousLinearMap.id ℝ E := by
                rw [mfderiv_eq_fderiv]
                exact ((hasFDerivAt_id (c x)).add_const (-c x₀)).fderiv
              change mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) ((fun v : E => v + (-c x₀)) ∘ c) x = _
              rw [hadd, htr]
              rfl
            refine ⟨c', hc', hxc', p, hp, ?_, ?_, Or.inl ⟨?_, fun y hy => ?_⟩⟩
            · rw [hmf_eq]; exact hp.comp (mfderiv_chart_surjective hc hxc)
            · rw [hmf_eq]
            · intro hmem
              have := ((hmem_bdry_iff x hxc₀).mp hmem).2
              linarith
            · have hyc₀ : y ∈ c₀.source := hy.1.1
              have hyV : y ∈ V := by
                have := hy.1.2
                rwa [hV_open.interior_eq] at this
              have hylt : ‖(e (c y - c x₀)).2‖ < ρ := hyV.2
              rw [hmem_carrier_iff y hyc₀, hmem_bdry_iff y hyc₀]
              refine ⟨?_, fun h => by linarith [h.2]⟩
              simp only [modelWithCornersSelf_coe, id_eq]
              change (p (c y - c x₀) = 0 ∧ ‖(e (c y - c x₀)).2‖ ≤ ρ) ↔ p (c y + -c x₀) = 0
              rw [← sub_eq_add_neg]
              exact ⟨fun h => h.1, fun h => ⟨h, hylt.le⟩⟩
          · -- Boundary point of the closed ball: `‖q₀‖ = ρ`
            have hnorm_eq : ‖(e (c x - c x₀)).2‖ = ρ := le_antisymm hcx_ball.2 (not_lt.mp hxb)
            let q₀ : EuclideanSpace ℝ (Fin d) := (e (c x - c x₀)).2
            let Ψ : E → E := fun v => e.symm ((e (v - c x₀)).1, flattenMap q₀ ρ (e (v - c x₀)).2)
            have hΨ_cd : ContDiff ℝ ω Ψ := by
              refine e.symm.contDiff.comp (ContDiff.prod ?_ ?_)
              · exact contDiff_fst.comp (e.contDiff.comp (contDiff_id.sub contDiff_const))
              · exact (contDiff_flattenMap q₀ ρ).comp
                  (contDiff_snd.comp (e.contDiff.comp (contDiff_id.sub contDiff_const)))
            let L : E →L[ℝ] E :=
              e.symm.toContinuousLinearMap.comp
                (((ContinuousLinearMap.id ℝ (ℝ × ℝ)).prodMap (flattenDeriv q₀ ρ)).comp
                  e.toContinuousLinearMap)
            let Linv : E →L[ℝ] E :=
              e.symm.toContinuousLinearMap.comp
                (((ContinuousLinearMap.id ℝ (ℝ × ℝ)).prodMap (flattenDerivInv q₀ ρ)).comp
                  e.toContinuousLinearMap)
            have hLR := flattenDeriv_equiv q₀ hρ_pos hnorm_eq
            let Lequiv : E ≃L[ℝ] E :=
              ContinuousLinearEquiv.equivOfInverse L Linv
                (fun v => by
                  have h2 := DFunLike.congr_fun hLR.2 (e v).2
                  simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.id_apply] at h2
                  change e.symm ((e (e.symm ((e v).1, flattenDeriv q₀ ρ (e v).2))).1,
                    flattenDerivInv q₀ ρ (e (e.symm ((e v).1, flattenDeriv q₀ ρ (e v).2))).2) = v
                  rw [e.apply_symm_apply]
                  dsimp only
                  rw [h2, Prod.mk.eta, e.symm_apply_apply])
                (fun v => by
                  have h1 := DFunLike.congr_fun hLR.1 (e v).2
                  simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.id_apply] at h1
                  change e.symm ((e (e.symm ((e v).1, flattenDerivInv q₀ ρ (e v).2))).1,
                    flattenDeriv q₀ ρ (e (e.symm ((e v).1, flattenDerivInv q₀ ρ (e v).2))).2) = v
                  rw [e.apply_symm_apply]
                  dsimp only
                  rw [h1, Prod.mk.eta, e.symm_apply_apply])
            have hΨ_strict : HasStrictFDerivAt Ψ (Lequiv : E →L[ℝ] E) (c x) := by
              have hsub : HasStrictFDerivAt (fun v : E => e (v - c x₀))
                  e.toContinuousLinearMap (c x) := by
                have h1 := (hasStrictFDerivAt_id (𝕜 := ℝ) (c x)).sub_const (c x₀)
                simpa using e.hasStrictFDerivAt.comp (c x) h1
              have hfst : HasStrictFDerivAt (fun v : E => (e (v - c x₀)).1)
                  ((ContinuousLinearMap.fst ℝ (ℝ × ℝ) _).comp e.toContinuousLinearMap) (c x) :=
                (ContinuousLinearMap.fst ℝ (ℝ × ℝ) _).hasStrictFDerivAt.comp (c x) hsub
              have hsnd : HasStrictFDerivAt (fun v : E => (e (v - c x₀)).2)
                  ((ContinuousLinearMap.snd ℝ (ℝ × ℝ) _).comp e.toContinuousLinearMap) (c x) :=
                (ContinuousLinearMap.snd ℝ (ℝ × ℝ) _).hasStrictFDerivAt.comp (c x) hsub
              have hfl : HasStrictFDerivAt (fun v : E => flattenMap q₀ ρ (e (v - c x₀)).2)
                  ((flattenDeriv q₀ ρ).comp
                    ((ContinuousLinearMap.snd ℝ (ℝ × ℝ) _).comp e.toContinuousLinearMap)) (c x) :=
                (hasStrictFDerivAt_flattenMap q₀ hρ_pos).comp (c x) hsnd
              have hcomp := e.symm.hasStrictFDerivAt.comp (c x) (hfst.prod hfl)
              convert hcomp using 1
            let Ψ₀ : PartialHomeomorph E E := hΨ_strict.toPartialHomeomorph Ψ
            have hcx_Ψ₀ : c x ∈ Ψ₀.source := hΨ_strict.mem_toPartialHomeomorph_source
            have hΨ₀_inv_cd : ContDiffAt ℝ ω Ψ₀.symm (Ψ (c x)) :=
              hΨ_cd.contDiffAt.to_localInverse hΨ_strict.hasFDerivAt (by simp)
            obtain ⟨W, hW_nhds, hW_cd⟩ := hΨ₀_inv_cd.contDiffOn (m := ∞) le_top (fun _ => rfl)
            obtain ⟨W₀, hW₀_sub, hW₀_open, hW₀_mem⟩ := mem_nhds_iff.mp hW_nhds
            let Ψ_chart : PartialHomeomorph E E :=
              (Ψ₀.symm.restr W₀).symm
            have hcx_Ψ : c x ∈ Ψ_chart.source := by
              refine ⟨hcx_Ψ₀, ?_⟩
              rw [hW₀_open.interior_eq]
              change Ψ₀ (c x) ∈ W₀
              rw [hΨ_strict.toPartialHomeomorph_coe]
              exact hW₀_mem
            have hΨ_groupoid : Ψ_chart ∈ contDiffGroupoid ∞ 𝓘(ℝ, E) := by
              apply mem_contDiffGroupoid_of_contDiffOn
              · refine (hΨ_cd.of_le le_top).contDiffOn.congr fun v _ => ?_
                exact congrFun (hΨ_strict.toPartialHomeomorph_coe) v
              · refine (hW_cd.mono hW₀_sub).mono ?_
                intro w hw
                have := hw.2
                rwa [hW₀_open.interior_eq] at this
            let c' : PartialHomeomorph X E := c₀.trans Ψ_chart
            have hc' : c' ∈ IsManifold.maximalAtlas 𝓘(ℝ, E) ∞ X :=
              chart_trans_mem_maximalAtlas hc₀ hΨ_groupoid
            have hxc' : x ∈ c'.source := ⟨hxc₀, hcx_Ψ⟩
            have hp_c' : ∀ y ∈ c'.source, p (c' y) = p (c y - c x₀) := by
              intro y _
              change p (Ψ_chart (c₀ y)) = p (c y - c x₀)
              have hval : Ψ_chart (c₀ y) = Ψ (c y) := by
                change Ψ₀ (c₀ y) = Ψ (c y)
                exact congrFun hΨ_strict.toPartialHomeomorph_coe (c y)
              rw [hval]
              simp only [Ψ, ← he1, e.apply_symm_apply]
            have hnorm_eq_c' : p.comp (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) (fun y => 𝓘(ℝ, E) (c' y)) x) =
                p.comp (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) c x) := by
              have hfeq : (fun y => p (c' y)) =ᶠ[𝓝 x] (fun y => p (c y) + (-p (c x₀))) := by
                filter_upwards [c'.open_source.mem_nhds hxc'] with y hy
                rw [hp_c' y hy, map_sub, sub_eq_add_neg]
              have hmd_c' : MDifferentiableAt 𝓘(ℝ, E) 𝓘(ℝ, E) c' x :=
                (contMDiffAt_of_mem_maximalAtlas hc' hxc').mdifferentiableAt (by simp)
              have hmd_c : MDifferentiableAt 𝓘(ℝ, E) 𝓘(ℝ, E) c x :=
                (contMDiffAt_of_mem_maximalAtlas hc hxc).mdifferentiableAt (by simp)
              have h1 := mfderiv_comp x (I := 𝓘(ℝ, E)) (I' := 𝓘(ℝ, E)) (I'' := 𝓘(ℝ, ℝ × ℝ))
                (g := p) (f := c') (p.contDiff.contMDiff.contMDiffAt.mdifferentiableAt le_top) hmd_c'
              have h2 := mfderiv_comp x (I := 𝓘(ℝ, E)) (I' := 𝓘(ℝ, E)) (I'' := 𝓘(ℝ, ℝ × ℝ))
                (g := fun v => p v + (-p (c x₀))) (f := c)
                ((p.contDiff.add contDiff_const).contMDiff.contMDiffAt.mdifferentiableAt le_top) hmd_c
              have hp1 : mfderiv 𝓘(ℝ, E) 𝓘(ℝ, ℝ × ℝ) p (c' x) = p := by
                rw [mfderiv_eq_fderiv]; exact p.hasFDerivAt.fderiv
              have hp2 : mfderiv 𝓘(ℝ, E) 𝓘(ℝ, ℝ × ℝ) (fun v => p v + (-p (c x₀))) (c x) = p := by
                rw [mfderiv_eq_fderiv]; exact (p.hasFDerivAt.add_const (-p (c x₀))).fderiv
              rw [hp1] at h1
              rw [hp2] at h2
              calc p.comp (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) (fun y => 𝓘(ℝ, E) (c' y)) x)
                  = mfderiv 𝓘(ℝ, E) 𝓘(ℝ, ℝ × ℝ) (fun y => p (c' y)) x := h1.symm
                _ = mfderiv 𝓘(ℝ, E) 𝓘(ℝ, ℝ × ℝ) (fun y => p (c y) + (-p (c x₀))) x := hfeq.mfderiv_eq
                _ = p.comp (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) c x) := h2
            let t : E →L[ℝ] ℝ :=
              (innerSL ℝ q₀).comp
                ((ContinuousLinearMap.snd ℝ (ℝ × ℝ) (EuclideanSpace ℝ (Fin d))).comp
                  e.toContinuousLinearMap)
            have ht_witness : ∃ w : E, p w = 0 ∧ t w = 1 := by
              refine ⟨e.symm (0, (1 / ρ ^ 2) • q₀), ?_, ?_⟩
              · rw [← he1, e.apply_symm_apply]
              · change ⟪q₀, (e (e.symm (0, (1 / ρ ^ 2) • q₀))).2⟫ = 1
                rw [e.apply_symm_apply]
                dsimp only
                rw [inner_smul_right, real_inner_self_eq_norm_sq, hnorm_eq]
                have hρ2 : ρ ^ 2 ≠ 0 := pow_ne_zero 2 hρ_pos.ne'
                field_simp [hρ2]
            have ht_c' : ∀ y ∈ c'.source, t (c' y) = ρ ^ 2 - ‖(e (c y - c x₀)).2‖ ^ 2 := by
              intro y _
              have hval : c' y = Ψ (c y) := congrFun hΨ_strict.toPartialHomeomorph_coe (c y)
              rw [hval]
              change ⟪q₀, (e (Ψ (c y))).2⟫ = ρ ^ 2 - ‖(e (c y - c x₀)).2‖ ^ 2
              simp only [Ψ, e.apply_symm_apply]
              exact inner_flattenMap q₀ hρ_pos hnorm_eq (e (c y - c x₀)).2
            refine ⟨c', hc', hxc', p, hp, ?_, ?_, Or.inr ⟨(hmem_bdry_iff x hxc₀).mpr ⟨hcx_ball.1, hnorm_eq⟩,
              t, ht_witness, fun y hy => ?_⟩⟩
            · rw [hnorm_eq_c']; exact hp.comp (mfderiv_chart_surjective hc hxc)
            · rw [hnorm_eq_c']
            · have hyc₀ : y ∈ c₀.source := hy.1
              rw [hmem_carrier_iff y hyc₀, hmem_bdry_iff y hyc₀]
              simp only [modelWithCornersSelf_coe, id_eq]
              rw [hp_c' y hy, ht_c' y hy]
              have hnn : 0 ≤ ‖(e (c y - c x₀)).2‖ := norm_nonneg _
              constructor
              · refine and_congr_right fun _ => ?_
                constructor
                · intro hle; nlinarith
                · intro h0; nlinarith
              · refine and_congr_right fun _ => ?_
                constructor
                · intro heq; rw [heq, sub_self]
                · intro h0; nlinarith }
    exact ⟨D, ⟨hx₀_mem, hx₀_nbdry⟩,
      fun y hy => (hc₀_src ▸ hcarrier_sub_c₀ hy).2,
      fun y hy => (hc₀_src ▸ hcarrier_sub_c₀ hy).1,
      fun y hy => ((hmem_carrier_iff y (hcarrier_sub_c₀ hy)).mp hy).1,
      rfl⟩

end DiskDivisor

end ImplicitAtlas.Impl.Full.GW.AtlasRegularity.SliceComparison.Stab
