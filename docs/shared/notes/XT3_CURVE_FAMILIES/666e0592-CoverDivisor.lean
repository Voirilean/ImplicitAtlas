import ImplicitAtlas.Impl.Full.XP.Completion.CurveFamilies.Schiffer

noncomputable section
open scoped Manifold ContDiff Topology
open Set Filter
open ImplicitAtlas.Full ImplicitAtlas.Full.DM ImplicitAtlas.Full.AN
open ImplicitAtlas.Full.DM.Impl.Deformation
open ImplicitAtlas.Full.DM.Impl.Deformation.SchifferPoints
namespace ImplicitAtlas.Impl.Full.XP.Completion.CurveFamilies.Covers

variable {M : Type} [TopologicalSpace M] [T2Space M] [ChartedSpace ℂ M]
  [IsManifold 𝓘(ℂ,ℂ) ω M] [CompactSpace M] [ConnectedSpace M]

/-- Degree of a principal divisor. The calculation follows
Deformation.SchifferPoints.eq_zero_of_deg_neg. -/
theorem degree_zero {N : M →₀ ℤ} {f : M → ℂ} (hN : HasDiv 0 f N) :
    deg N = 0 := by
  have h : HasDiv (↑(0 : ℕ) : ℤ) f N := hN
  have h1 : Module.finrank ℂ (diffSpace M 0 N) = 1 := by
    obtain ⟨e⟩ := mul_equiv h 0 N
    rw [sub_self] at e
    exact e.finrank_eq.trans finrank_const
  have h2 : Module.finrank ℂ (diffSpace M 1 ⇑(-N)) =
      Module.finrank ℂ (diffSpace M 1 (0 : M → ℤ)) := by
    obtain ⟨e⟩ := mul_equiv h 1 0
    rw [zero_sub] at e
    exact e.finrank_eq.symm
  have h3 := rr N
  rw [h1,h2] at h3
  push_cast at h3
  omega

/-- Canonical degree. Same computation as in Deformation.exists_schiffer_points. -/
theorem degree_one_form {K : M →₀ ℤ} {w : M → ℂ} (hK : HasDiv 1 w K) :
    deg K = 2 * (Module.finrank ℂ (diffSpace M 1 (0 : M → ℤ)) : ℤ) - 2 := by
  have h : HasDiv (↑(1 : ℕ) : ℤ) w K := hK
  have mulK : ∀ (k : ℕ) (D : M →₀ ℤ), Module.finrank ℂ (diffSpace M k D) =
      Module.finrank ℂ (diffSpace M (k+1) ⇑(D-K)) :=
    fun k D => (mul_equiv h k D).some.finrank_eq
  have h1 : Module.finrank ℂ (diffSpace M 0 K) =
      Module.finrank ℂ (diffSpace M 1 (0 : M → ℤ)) := by
    have he := mulK 0 K
    rw [sub_self] at he
    exact he
  have h2 : Module.finrank ℂ (diffSpace M 1 ⇑(-K)) = 1 := by
    have he := mulK 0 0
    rw [zero_sub] at he
    exact he.symm.trans finrank_const
  have h3 := rr K
  rw [h1,h2] at h3
  push_cast at h3
  omega

omit [T2Space M] [IsManifold 𝓘(ℂ,ℂ) ω M] [CompactSpace M] [ConnectedSpace M] in
theorem order_bound {k : ℤ} {N D : M →₀ ℤ} {f : M → ℂ}
    (hN : HasDiv k f N) (hf : Mer k D f) (p : M) : -D p ≤ N p := by
  obtain ⟨h,hh,e⟩ := hf p
  obtain ⟨u,hu,hu0,eu⟩ := hN p
  refine order_le hh hu hu0 ?_
  filter_upwards [e,eu] with z a b
  rw [← a]
  exact b

omit [T2Space M] [IsManifold 𝓘(ℂ,ℂ) ω M] [CompactSpace M] [ConnectedSpace M] in
theorem degree_bound {k : ℤ} {N D : M →₀ ℤ} {f : M → ℂ}
    (hN : HasDiv k f N) (hf : Mer k D f) : 0 ≤ deg N + deg D := by
  rw [← map_add]
  refine Finset.sum_nonneg fun p _ => ?_
  change 0 ≤ (N+D) p
  rw [Finsupp.add_apply]
  have := order_bound hN hf p
  omega

end ImplicitAtlas.Impl.Full.XP.Completion.CurveFamilies.Covers
