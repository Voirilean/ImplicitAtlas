import ImplicitAtlas.Impl.Full.XP.Completion.CurveFamilies.CoverClosed

noncomputable section
open scoped Manifold ContDiff Topology
open Set Filter TopologicalSpace Metric
namespace ImplicitAtlas.Impl.Full.XP.Completion.CurveFamilies.Covers

variable {M : Type} [TopologicalSpace M] [T2Space M] [ChartedSpace ℂ M]
  [IsManifold 𝓘(ℂ,ℂ) ω M] {J : Type} [Finite J]

def closedCap (e : ℕ) (r : ℝ) := {z : ℂ | ‖z ^ e‖ ≤ r}

theorem closedCap_compact {e : ℕ} (he : 0 < e) (r : ℝ) : IsCompact (closedCap e r) := by
  apply (isCompact_closedBall (0 : ℂ) (max 1 r)).of_isClosed_subset
  · exact isClosed_le ((continuous_id (X := ℂ)).pow e).norm continuous_const
  intro z hz
  rw [mem_closedBall_zero_iff]
  by_cases h : ‖z‖ ≤ 1
  · exact h.trans (le_max_left _ _)
  have hh : ‖z‖ ≤ ‖z‖ ^ e := by
    obtain ⟨k,hk⟩ := Nat.exists_eq_succ_of_ne_zero he.ne'
    rw [hk,pow_succ]
    exact le_mul_of_one_le_left (norm_nonneg _) (one_le_pow₀ (le_of_not_ge h))
  rw [← norm_pow] at hh
  exact hh.trans ((show ‖z ^ e‖ ≤ r from hz).trans (le_max_right _ _))

theorem closedCap_sub {e : ℕ} {r R : ℝ} (h : r < R) : closedCap e r ⊆ cap e R :=
  fun z hz => mem_ball_zero_iff.mpr ((show ‖z ^ e‖ ≤ r from hz).trans_lt h)

variable {T : Type} [TopologicalSpace T]

omit [ChartedSpace ℂ M] [IsManifold 𝓘(ℂ,ℂ) ω M] [T2Space M] in
theorem joined_compact (W : Set M) (K : Set M) (hk : IsCompact K) (hkW : K ⊆ W)
    (e : J → ℕ) (a r R : J → ℝ)
    (he : ∀ j, 0 < e j) (ha : ∀ j, 0 ≤ a j)
    (har : ∀ j, a j ≤ r j) (hr : ∀ j, r j < R j)
    (u : J → ℂ → M)
    (hu : ∀ j z, z ∈ collar (e j) (a j) (R j) → u j z ∈ W)
    (hv : ∀ w ∈ W, w ∉ K → ∃ j z, z ∈ collar (e j) (a j) (R j) ∧
      ‖z ^ e j‖ ≤ r j ∧ u j z = w)
    (f : PartialHomeomorph M T) (g : J → PartialHomeomorph ℂ T)
    (hf : f.source = W) (hg : ∀ j, (g j).source = cap (e j) (R j))
    (hgl : ∀ j z, z ∈ collar (e j) (a j) (R j) → f (u j z) = g j z)
    (hcov : f.target ∪ (⋃ j, (g j).target) = univ) :
    CompactSpace T := by
  have hw : K ⊆ f.source := by rw [hf];exact hkW
  have hs : ∀ j, closedCap (e j) (r j) ⊆ (g j).source := by
    intro j
    rw [hg]
    exact closedCap_sub (hr j)
  let L := f '' K ∪ ⋃ j, g j '' closedCap (e j) (r j)
  have hl : IsCompact L := (hk.image_of_continuousOn (f.continuousOn.mono hw)).union
    (isCompact_iUnion fun j => (closedCap_compact (he j) _).image_of_continuousOn
      ((g j).continuousOn.mono (hs j)))
  have hem : ∀ w ∈ W, f w ∈ L := by
    intro w h
    by_cases h' : w ∈ K
    · exact Or.inl ⟨w,h',rfl⟩
    obtain ⟨j,z,hz,hz',rfl⟩ := hv w h h'
    exact Or.inr (mem_iUnion.mpr ⟨j,z,hz',(hgl _ _ hz).symm⟩)
  have hall : L = univ := by
    apply univ_subset_iff.mp
    intro y hy
    rw [← hcov] at hy
    rcases hy with h|h
    · rw [← f.right_inv h]
      exact hem _ (hf ▸ f.map_target h)
    obtain ⟨j,hj⟩ := mem_iUnion.mp h
    let z := (g j).symm y
    have hz : z ∈ cap (e j) (R j) := hg j ▸ (g j).map_target hj
    have heq : g j z = y := (g j).right_inv hj
    by_cases h : ‖z ^ e j‖ ≤ r j
    · exact Or.inr (mem_iUnion.mpr ⟨j,z,h,heq⟩)
    have hm : z ∈ collar (e j) (a j) (R j) :=
      (collar_mem (he j) (ha j)).mpr ⟨(har j).trans_lt (lt_of_not_ge h),mem_ball_zero_iff.mp hz⟩
    rw [← heq,← hgl _ _ hm]
    exact hem _ (hu j z hm)
  exact ⟨hall ▸ hl⟩

end ImplicitAtlas.Impl.Full.XP.Completion.CurveFamilies.Covers
