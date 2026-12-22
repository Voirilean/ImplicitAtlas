import ImplicitAtlas.Specs.ChartData

/-!
# Zero sets of transversal functions are locally charts `ℝ^m × Q`

Pardon, arXiv:1309.2370, Definition 3.1.1 (ix) (pp. 31–32) and (5.3.2) (p. 44): the local
model of a regular thickening is obtained from the implicit function theorem.

This module proves the purely Euclidean statement `zero_set_homeo`.  Let `M` be a finite
dimensional real normed space, `G : M → R` smooth near `z₀`, `G z₀ = 0`, `q : M →L Q` onto and
`fderiv G z₀` onto `R` already on `ker q`.  Then the zero set `{z // G z = 0}` (subspace topology)
is near `z₀` homeomorphic to `ℝ^m × Q`, where `m = dim M - dim R - dim Q`, and the second
component of the homeomorphism is `q`.

Proof.  Put `f = (fderiv G z₀, q) : M → R × Q`.  It is onto, so `K = ker f` has dimension `m`.
Choose a continuous linear left inverse `κ : M → K` of the inclusion.  The map
`Φ z = (G z, κ z, q z)` has the bijective derivative `(fderiv G z₀, κ, q)` (injective, equal
dimensions), hence is a local homeomorphism at `z₀` (inverse function theorem).  On the zero set,
`Φ` takes values in `{0} × K × Q`; composing with `K ≃L ℝ^m` yields the chart.
-/

open Bundle
open scoped Manifold ContDiff
noncomputable section
namespace ImplicitAtlas.PhaseOne

/-- Topological part: a local homeomorphism `Φ = (G, κ, q)` near a zero `z₀` of `G` restricts to
a partial homeomorphism of the zero set onto an open subset of `P × Q`, with `q` as second
component. -/
theorem zero_set_chart_of_local_homeo {M R W P Q : Type}
    [TopologicalSpace M] [TopologicalSpace R] [TopologicalSpace W] [TopologicalSpace P]
    [TopologicalSpace Q] [Zero R]
    (Ph : PartialHomeomorph M (R × W × Q)) (G : M → R) (κ : M → W) (q : M → Q)
    (hκ : Continuous κ) (hq : Continuous q)
    (hcoe : ∀ z, Ph z = (G z, κ z, q z)) (ψ : W ≃ₜ P)
    {z₀ : M} (h₀ : G z₀ = 0) (hz₀ : z₀ ∈ Ph.source) :
    ∃ e : PartialHomeomorph {z : M // G z = 0} (P × Q),
      (⟨z₀, h₀⟩ : {z : M // G z = 0}) ∈ e.source ∧ ∀ z ∈ e.source, (e z).2 = q z.val := by
  classical
  let j : P × Q → R × W × Q := fun g => (0, ψ.symm g.1, g.2)
  have hjc : Continuous j :=
    continuous_const.prod_mk ((ψ.symm.continuous.comp continuous_fst).prod_mk continuous_snd)
  let T : Set (P × Q) := j ⁻¹' Ph.target
  let f : {z : M // G z = 0} → P × Q := fun z => (ψ (κ z.val), q z.val)
  have hjf : ∀ z : {z : M // G z = 0}, j (f z) = Ph z.val := by
    intro z
    rw [hcoe z.val, z.property]
    simp [j, f]
  have hmem : ∀ g ∈ T, G (Ph.symm (j g)) = 0 := by
    intro g hg
    have h1 : Ph (Ph.symm (j g)) = j g := Ph.right_inv hg
    rw [hcoe] at h1
    exact congrArg Prod.fst h1
  let invF : P × Q → {z : M // G z = 0} :=
    fun g => if h : g ∈ T then ⟨Ph.symm (j g), hmem g h⟩ else ⟨z₀, h₀⟩
  have hinvF : ∀ g ∈ T, (invF g).val = Ph.symm (j g) := by
    intro g hg
    simp [invF, hg]
  refine ⟨{ toFun := f
            invFun := invF
            source := {z | z.val ∈ Ph.source}
            target := T
            map_source' := ?_
            map_target' := ?_
            left_inv' := ?_
            right_inv' := ?_
            open_source := Ph.open_source.preimage continuous_subtype_val
            open_target := Ph.open_target.preimage hjc
            continuousOn_toFun := ?_
            continuousOn_invFun := ?_ }, hz₀, fun z _ => rfl⟩
  · intro z hz
    show j (f z) ∈ Ph.target
    rw [hjf z]
    exact Ph.map_source hz
  · intro g hg
    show (invF g).val ∈ Ph.source
    rw [hinvF g hg]
    exact Ph.map_target hg
  · intro z hz
    have hg : f z ∈ T := by
      show j (f z) ∈ Ph.target
      rw [hjf z]
      exact Ph.map_source hz
    apply Subtype.ext
    show (invF (f z)).val = z.val
    rw [hinvF _ hg, hjf z]
    exact Ph.left_inv hz
  · intro g hg
    have h1 : Ph (Ph.symm (j g)) = j g := Ph.right_inv hg
    rw [hcoe] at h1
    have h2 : κ (Ph.symm (j g)) = ψ.symm g.1 := congrArg (fun p => p.2.1) h1
    have h3 : q (Ph.symm (j g)) = g.2 := congrArg (fun p => p.2.2) h1
    show (ψ (κ (invF g).val), q (invF g).val) = g
    rw [hinvF g hg, h2, h3]
    simp
  · exact ((ψ.continuous.comp (hκ.comp continuous_subtype_val)).prod_mk
      (hq.comp continuous_subtype_val)).continuousOn
  · rw [continuousOn_iff_continuous_restrict]
    apply continuous_induced_rng.2
    have : (Subtype.val ∘ T.restrict invF) = fun g : T => Ph.symm (j g.val) :=
      funext fun g => hinvF g.val g.2
    rw [this]
    exact Ph.continuousOn_symm.comp_continuous (hjc.comp continuous_subtype_val) (fun g => g.2)

/-- Euclidean implicit function theorem: the zero set of a transversal smooth function is
locally homeomorphic to `ℝ^m × Q`, the second component being the prescribed coordinate `q`. -/
theorem zero_set_homeo {M Q R : Type}
    [NormedAddCommGroup M] [NormedSpace ℝ M] [FiniteDimensional ℝ M]
    [NormedAddCommGroup Q] [NormedSpace ℝ Q] [FiniteDimensional ℝ Q]
    [NormedAddCommGroup R] [NormedSpace ℝ R] [FiniteDimensional ℝ R]
    {U : Set M} (hU : IsOpen U) {G : M → R} (hG : ContDiffOn ℝ ∞ G U)
    {z₀ : M} (hz₀ : z₀ ∈ U) (h₀ : G z₀ = 0)
    (q : M →L[ℝ] Q) (hq : Function.Surjective q)
    (hsurj : ∀ w : R, ∃ v : M, q v = 0 ∧ fderiv ℝ G z₀ v = w)
    (m : ℕ)
    (hm : (m : ℤ) = (Module.finrank ℝ M : ℤ) - Module.finrank ℝ R - Module.finrank ℝ Q) :
    ∃ e : PartialHomeomorph {z : M // G z = 0} (VFC.Rn m × Q),
      (⟨z₀, h₀⟩ : {z : M // G z = 0}) ∈ e.source ∧ ∀ z ∈ e.source, (e z).2 = q z.val := by
  classical
  set A : M →L[ℝ] R := fderiv ℝ G z₀ with hA
  -- the kernel of (A, q)
  let f : M →ₗ[ℝ] R × Q := (A : M →ₗ[ℝ] R).prod (q : M →ₗ[ℝ] Q)
  have hfsurj : Function.Surjective f := by
    rintro ⟨w, p⟩
    obtain ⟨v₂, hv₂⟩ := hq p
    obtain ⟨v₁, hv₁q, hv₁A⟩ := hsurj (w - A v₂)
    refine ⟨v₁ + v₂, ?_⟩
    simp [f, hv₁q, hv₂, hv₁A]
  have hrank := LinearMap.finrank_range_add_finrank_ker f
  have hrange : LinearMap.range f = ⊤ := LinearMap.range_eq_top.2 hfsurj
  rw [hrange, finrank_top, Module.finrank_prod] at hrank
  have hK : Module.finrank ℝ (LinearMap.ker f) = m := by omega
  -- a continuous linear left inverse of the inclusion of the kernel
  obtain ⟨κ₀, hκ₀⟩ := LinearMap.exists_leftInverse_of_injective (LinearMap.ker f).subtype
    (Submodule.ker_subtype _)
  let κ : M →L[ℝ] LinearMap.ker f := LinearMap.toContinuousLinearMap κ₀
  have hκ : ∀ x : LinearMap.ker f, κ (x : M) = x := fun x => LinearMap.congr_fun hκ₀ x
  -- the map Φ and its derivative
  let Φ : M → R × LinearMap.ker f × Q := fun z => (G z, κ z, q z)
  have hGat : ContDiffAt ℝ ∞ G z₀ := hG.contDiffAt (hU.mem_nhds hz₀)
  have hΦcd : ContDiffAt ℝ ∞ Φ z₀ :=
    hGat.prod (κ.contDiff.contDiffAt.prod q.contDiff.contDiffAt)
  let L : M →L[ℝ] R × LinearMap.ker f × Q := A.prod (κ.prod q)
  have hΦd : HasFDerivAt Φ L z₀ :=
    (hGat.differentiableAt (by simp)).hasFDerivAt.prod (κ.hasFDerivAt.prod q.hasFDerivAt)
  have hLinj : Function.Injective L := by
    rw [injective_iff_map_eq_zero]
    intro v hv
    have h1 : A v = 0 := congrArg Prod.fst hv
    have h2 : κ v = 0 := congrArg (fun p => p.2.1) hv
    have h3 : q v = 0 := congrArg (fun p => p.2.2) hv
    have hvK : v ∈ LinearMap.ker f := LinearMap.mem_ker.2 (by simp [f, h1, h3])
    have h4 := hκ ⟨v, hvK⟩
    rw [h2] at h4
    exact congrArg Subtype.val h4.symm
  have hdim : Module.finrank ℝ M = Module.finrank ℝ (R × LinearMap.ker f × Q) := by
    rw [Module.finrank_prod, Module.finrank_prod]
    omega
  have hLsurj : Function.Surjective L :=
    (LinearMap.injective_iff_surjective_of_finrank_eq_finrank
      (f := (L : M →ₗ[ℝ] R × LinearMap.ker f × Q)) hdim).1 hLinj
  let Leq : M ≃L[ℝ] R × LinearMap.ker f × Q :=
    LinearEquiv.toContinuousLinearEquiv
      (LinearEquiv.ofBijective (L : M →ₗ[ℝ] R × LinearMap.ker f × Q) ⟨hLinj, hLsurj⟩)
  have hΦs : HasStrictFDerivAt Φ (Leq : M →L[ℝ] R × LinearMap.ker f × Q) z₀ :=
    hΦcd.hasStrictFDerivAt' hΦd (by simp)
  let Ph := hΦs.toPartialHomeomorph Φ
  have hcoe : ∀ z, Ph z = (G z, κ z, q z) := fun z => congrFun hΦs.toPartialHomeomorph_coe z
  have hsrc : z₀ ∈ Ph.source := hΦs.mem_toPartialHomeomorph_source
  -- the identification of the kernel with a Euclidean space
  have hRn : Module.finrank ℝ (VFC.Rn m) = m := by simp [VFC.Rn]
  let ψ : LinearMap.ker f ≃L[ℝ] VFC.Rn m := ContinuousLinearEquiv.ofFinrankEq (hK.trans hRn.symm)
  exact zero_set_chart_of_local_homeo Ph G (fun z => κ z) (fun z => q z) κ.continuous
    q.continuous hcoe ψ.toHomeomorph h₀ hsrc

end ImplicitAtlas.PhaseOne
end
