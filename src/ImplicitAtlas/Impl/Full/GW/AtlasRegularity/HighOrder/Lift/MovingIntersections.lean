import ImplicitAtlas.Impl.Full.GW.AtlasRegularity.HighOrder.Lift.LocalIntersection

/-!
# Global `C^{max 1 l}` moving intersections with an incidence divisor

Combines `local_moving_intersection` over the `d.r` intersection points of `a.u` with `d.D.carrier`
and uses `generalized_tube_lemma` on the compact complement `(⋃ j, V_loc j)ᶜ` to exclude spurious
intersections on an open neighborhood `R₂ ⊆ R₁` of `0`.
-/

noncomputable section

open scoped Manifold ContDiff ENNReal Topology

namespace ImplicitAtlas.Impl.Full.GW.AtlasRegularity.HighOrder.Lift

open ImplicitAtlas.Full ImplicitAtlas.Full.GW ImplicitAtlas.Full.GW.Vertical
open Set Filter Metric

variable {g n : ℕ} {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {X : Type} [TopologicalSpace X] [ChartedSpace E X] {M_symp : ClosedSymplectic E X}
  {atlas : ThickeningAtlas} {J : TameJ M_symp} {β : H₂ X}
  {ι : Type} [Fintype ι] {α : ι → ThickeningDatum g n atlas J}
  {a : ThickenedMap J β α} {k : ℕ} {p : ℝ}

/-- Global `C^{max 1 l}` moving intersection branches for a single thickening datum `d`. -/
theorem exists_moving_intersections
    {l : ℕ} (M : Model a k p) (c : Coordinates M)
    (d : ThickeningDatum g n atlas J)
    (hinc : d.incident a.domain a.u)
    (z₀ : Fin d.r → a.domain.curve.N)
    (hz₀_mem : ∀ j, a.u (a.domain.curve.ν (z₀ j)) ∈ d.D.carrier)
    (hz₀_range : ∀ z : a.domain.curve.C, a.u z ∈ d.D.carrier → ∃ j, a.domain.curve.ν (z₀ j) = z)
    {R₁ : Set M.U} (hR₁_open : IsOpen R₁) (h0R₁ : (0 : M.U) ∈ R₁)
    (hvary : letI := J.ac.manifold
      ContMDiffOn (𝓘(ℝ, ℂ).prod 𝓘(ℝ, M.U)) 𝓘(ℝ, E) (max 1 l : ℕ)
        (fun q : a.domain.curve.N × M.U => vary c q.2 (a.domain.curve.ν q.1))
        (Set.univ ×ˢ R₁)) :
    ∃ R₂ : Set M.U, IsOpen R₂ ∧ (0 : M.U) ∈ R₂ ∧ R₂ ⊆ R₁ ∧
      ∃ x : M.U → Fin d.r → a.domain.curve.N,
        (∀ j, x 0 j = z₀ j) ∧
        (∀ j, ContMDiffOn 𝓘(ℝ, M.U) 𝓘(ℝ, ℂ) (max 1 l : ℕ) (fun t => x t j) R₂) ∧
        ∀ t ∈ R₂,
          (vary c t) ⁻¹' d.D.bdry = ∅ ∧
          (∀ z, vary c t z ∈ d.D.carrier →
            z ∉ specialPoints a.domain ∧
            Function.Surjective (normalDerivative d.D a.domain (vary c t) z)) ∧
          (∀ z, vary c t z ∈ d.D.carrier ↔ ∃ j, a.domain.curve.ν (x t j) = z) := by
  classical
  letI : IsManifold 𝓘(ℝ, E) ∞ X := J.ac.manifold
  letI : T2Space X := M_symp.hausdorff
  letI : CompactSpace a.domain.curve.N := a.domain.curve.surface.compact
  have hloc := fun j : Fin d.r =>
    local_moving_intersection M c d hinc (hz₀_mem j) hR₁_open h0R₁ hvary
  choose R_loc V_loc x_loc hR_open h0R hR_sub hV_open hzV hx0 hx_sm hprop using hloc
  set K : Set a.domain.curve.N := (⋃ j : Fin d.r, V_loc j)ᶜ
  have hK_compact : IsCompact K := (isOpen_iUnion hV_open).isClosed_compl.isCompact
  have hopen_out : IsOpen ((Set.univ ×ˢ R₁) ∩
      (fun q : a.domain.curve.N × M.U => vary c q.2 (a.domain.curve.ν q.1)) ⁻¹' d.D.carrierᶜ) :=
    hvary.continuousOn.isOpen_inter_preimage (isOpen_univ.prod hR₁_open)
      d.D.compact.isClosed.isOpen_compl
  have hK_sub : K ×ˢ ({0} : Set M.U) ⊆ (Set.univ ×ˢ R₁) ∩
      (fun q : a.domain.curve.N × M.U => vary c q.2 (a.domain.curve.ν q.1)) ⁻¹' d.D.carrierᶜ := by
    rintro ⟨z, t⟩ ⟨hzK, ht0⟩
    rw [mem_singleton_iff] at ht0
    subst ht0
    refine ⟨⟨mem_univ _, h0R₁⟩, ?_⟩
    show vary c 0 (a.domain.curve.ν z) ∉ d.D.carrier
    rw [vary_zero]
    intro hcar
    obtain ⟨j, hj⟩ := hz₀_range (a.domain.curve.ν z) hcar
    have hnspec : a.domain.curve.ν z ∉ specialPoints a.domain := (hinc.2.2.1 _ hcar).1
    have hzeq : z = z₀ j := by
      have h1 := branchAt_unique a.domain (a.domain.curve.ν z) hnspec z rfl
      have h2 := branchAt_unique a.domain (a.domain.curve.ν z) hnspec (z₀ j) hj
      exact h1.symm.trans h2
    exact hzK (mem_iUnion.2 ⟨j, hzeq.symm ▸ hzV j⟩)
  obtain ⟨U_out, R_out, _, hRout_open, hKU, h0Rout, hUR_sub⟩ :=
    generalized_tube_lemma hK_compact isCompact_singleton hopen_out hK_sub
  set R₂ : Set M.U := R₁ ∩ R_out ∩ ⋂ j : Fin d.r, R_loc j
  have hR₂_open : IsOpen R₂ :=
    (hR₁_open.inter hRout_open).inter (isOpen_iInter_of_finite hR_open)
  have h0R₂ : (0 : M.U) ∈ R₂ := ⟨⟨h0R₁, h0Rout rfl⟩, mem_iInter.2 h0R⟩
  refine ⟨R₂, hR₂_open, h0R₂, inter_subset_left.trans inter_subset_left,
    fun t j => x_loc j t, hx0,
    fun j => (hx_sm j).mono (inter_subset_right.trans (iInter_subset R_loc j)), fun t ht => ?_⟩
  have ht_out : t ∈ R_out := ht.1.2
  have ht_loc : ∀ j, t ∈ R_loc j := fun j => mem_iInter.1 ht.2 j
  have hiff : ∀ z : a.domain.curve.C,
      vary c t z ∈ d.D.carrier ↔ ∃ j : Fin d.r, a.domain.curve.ν (x_loc j t) = z := by
    intro z
    constructor
    · intro hcar
      obtain ⟨w, rfl⟩ := a.domain.curve.ν_surjective z
      by_cases hwK : w ∈ K
      · exact ((hUR_sub (show (w, t) ∈ U_out ×ˢ R_out from ⟨hKU hwK, ht_out⟩)).2 hcar).elim
      · have hwU : w ∈ ⋃ j : Fin d.r, V_loc j := by simpa [K] using hwK
        obtain ⟨j, hj⟩ := mem_iUnion.1 hwU
        have hweq : w = x_loc j t := ((hprop j t (ht_loc j)).2.2.1 w hj).1 hcar
        exact ⟨j, congrArg a.domain.curve.ν hweq.symm⟩
    · rintro ⟨j, rfl⟩
      have hxV := (hprop j t (ht_loc j)).1
      exact ((hprop j t (ht_loc j)).2.2.1 (x_loc j t) hxV).2 rfl
  refine ⟨?_, ?_, hiff⟩
  · apply Set.eq_empty_of_subset_empty
    intro z hz
    obtain ⟨j, rfl⟩ := (hiff z).1 (d.D.bdry_subset hz)
    exact (hprop j t (ht_loc j)).2.1 (x_loc j t) (hprop j t (ht_loc j)).1 hz
  · intro z hcar
    obtain ⟨j, rfl⟩ := (hiff z).1 hcar
    exact ⟨(hprop j t (ht_loc j)).2.2.2.1, (hprop j t (ht_loc j)).2.2.2.2⟩

end ImplicitAtlas.Impl.Full.GW.AtlasRegularity.HighOrder.Lift
