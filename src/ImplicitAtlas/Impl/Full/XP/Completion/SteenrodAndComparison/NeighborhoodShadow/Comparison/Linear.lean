import Mathlib

/-!
Linear compactness: a system of linear equations in a product of finite dimensional spaces,
each equation involving finitely many factors, is solvable as soon as every finite subsystem is.
-/

namespace ImplicitAtlas.Impl.Full.XP.Completion.SteenrodAndComparison.NeighborhoodShadow.Comparison

/-- A functional on a product which only sees the factors in `s` splits into those factors. -/
theorem sum_single_apply {K : Type} [Field K] {ι : Type} [DecidableEq ι]
    {V : ι → Type} [∀ i, AddCommGroup (V i)] [∀ i, Module K (V i)]
    {W : Type} [AddCommGroup W] [Module K W] (A : (∀ i, V i) →ₗ[K] W) (s : Finset ι)
    (hs : ∀ x : ∀ i, V i, (∀ i ∈ s, x i = 0) → A x = 0) (x : ∀ i, V i) :
    A x = ∑ i ∈ s, A (Pi.single i (x i)) := by
  have h : A (x - ∑ i ∈ s, Pi.single i (x i)) = 0 := by
    refine hs _ fun i hi => ?_
    rw [Pi.sub_apply, Finset.sum_apply, Finset.sum_pi_single, if_pos hi, sub_self]
  rwa [map_sub, map_sum, sub_eq_zero] at h

theorem exists_factor {K : Type} [Field K] {M N : Type} [AddCommGroup M] [Module K M]
    [AddCommGroup N] [Module K N] (Φ : M →ₗ[K] N) (γ : M →ₗ[K] K)
    (h : ∀ a, Φ a = 0 → γ a = 0) : ∃ G : N →ₗ[K] K, ∀ a, G (Φ a) = γ a := by
  have hker : LinearMap.ker Φ ≤ LinearMap.ker γ := fun a ha => h a ha
  let g : LinearMap.range Φ →ₗ[K] K :=
    ((LinearMap.ker Φ).liftQ γ hker) ∘ₗ Φ.quotKerEquivRange.symm.toLinearMap
  obtain ⟨G, hG⟩ := LinearMap.exists_extend g
  refine ⟨G, fun a => ?_⟩
  have h1 : G (Φ a) = g ⟨Φ a, LinearMap.mem_range_self Φ a⟩ :=
    LinearMap.congr_fun hG ⟨_, LinearMap.mem_range_self Φ a⟩
  have h2 : Φ.quotKerEquivRange.symm ⟨Φ a, LinearMap.mem_range_self Φ a⟩ =
      Submodule.Quotient.mk a := by
    rw [LinearEquiv.symm_apply_eq]
    exact Subtype.ext (LinearMap.quotKerEquivRange_apply_mk Φ a).symm
  rw [h1]
  simp only [g, LinearMap.comp_apply, LinearEquiv.coe_coe, h2, Submodule.liftQ_apply]

theorem exists_solution_of_finite {K : Type} [Field K] {ι κ : Type} [DecidableEq ι]
    {V : ι → Type} [∀ i, AddCommGroup (V i)] [∀ i, Module K (V i)]
    [∀ i, FiniteDimensional K (V i)]
    {W : κ → Type} [∀ k, AddCommGroup (W k)] [∀ k, Module K (W k)]
    (A : ∀ k, (∀ i, V i) →ₗ[K] W k) (c : ∀ k, W k)
    (hA : ∀ k, ∃ s : Finset ι, ∀ x : ∀ i, V i, (∀ i ∈ s, x i = 0) → A k x = 0)
    (hfin : ∀ t : Finset κ, ∃ x, ∀ k ∈ t, A k x = c k) :
    ∃ x, ∀ k, A k x = c k := by
  classical
  let J := Σ k, Module.Dual K (W k)
  let ψ : J → Module.Dual K (∀ i, V i) := fun j => j.2 ∘ₗ A j.1
  let Φ : (J →₀ K) →ₗ[K] Module.Dual K (∀ i, V i) := Finsupp.linearCombination K ψ
  let γ : (J →₀ K) →ₗ[K] K := Finsupp.linearCombination K (fun j : J => j.2 (c j.1))
  have hker : ∀ a, Φ a = 0 → γ a = 0 := by
    intro a ha
    obtain ⟨x, hx⟩ := hfin (a.support.image Sigma.fst)
    have h1 : γ a = Φ a x := by
      simp only [γ, Φ, Finsupp.linearCombination_apply, Finsupp.sum, LinearMap.sum_apply,
        LinearMap.smul_apply]
      refine Finset.sum_congr rfl fun j hj => ?_
      simp only [ψ, LinearMap.comp_apply, hx j.1 (Finset.mem_image_of_mem _ hj)]
    rw [h1, ha, LinearMap.zero_apply]
  obtain ⟨G, hG⟩ := exists_factor Φ γ hker
  let x : ∀ i, V i := fun i => (Module.evalEquiv K (V i)).symm
    (G ∘ₗ (LinearMap.proj i : (∀ i, V i) →ₗ[K] V i).dualMap)
  have hx : ∀ i (f : Module.Dual K (V i)),
      G ((LinearMap.proj i : (∀ i, V i) →ₗ[K] V i).dualMap f) = f (x i) := by
    intro i f
    exact (Module.apply_evalEquiv_symm_apply K (V i) f
      (G ∘ₗ (LinearMap.proj i : (∀ i, V i) →ₗ[K] V i).dualMap)).symm
  refine ⟨x, fun k => ?_⟩
  rw [← sub_eq_zero]
  refine (Module.forall_dual_apply_eq_zero_iff K _).1 fun φ => ?_
  rw [map_sub, sub_eq_zero]
  let j : J := ⟨k, φ⟩
  obtain ⟨s, hs⟩ := hA k
  have hsψ : ∀ y : ∀ i, V i, (∀ i ∈ s, y i = 0) → ψ j y = 0 := by
    intro y hy
    simp only [ψ, j, LinearMap.comp_apply, hs y hy, map_zero]
  have hdec : ψ j = ∑ i ∈ s, (LinearMap.proj i : (∀ i, V i) →ₗ[K] V i).dualMap
      (ψ j ∘ₗ LinearMap.single K V i) := by
    refine LinearMap.ext fun y => ?_
    rw [LinearMap.sum_apply, sum_single_apply (ψ j) s hsψ y]
    rfl
  have h1 : G (ψ j) = φ (A k x) := by
    have e : G (ψ j) = ∑ i ∈ s, (ψ j ∘ₗ LinearMap.single K V i) (x i) := by
      conv_lhs => rw [hdec]
      rw [map_sum]
      exact Finset.sum_congr rfl fun i _ => hx i _
    rw [e]
    exact (sum_single_apply (ψ j) s hsψ x).symm
  have h2 : G (ψ j) = φ (c k) := by
    have h3 : Φ (Finsupp.single j 1) = ψ j := by
      simp only [Φ, Finsupp.linearCombination_single, one_smul]
    rw [← h3, hG]
    simp only [γ, Finsupp.linearCombination_single, one_smul, j]
  rw [← h1, h2]

end ImplicitAtlas.Impl.Full.XP.Completion.SteenrodAndComparison.NeighborhoodShadow.Comparison
