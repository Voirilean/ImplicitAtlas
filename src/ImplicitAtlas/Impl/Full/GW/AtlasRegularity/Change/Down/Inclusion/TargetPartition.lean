import ImplicitAtlas.Impl.Full.GW.AtlasRegularity.Change.Down.Inclusion.SourceInclusion

/-!
Smooth partition of unity on `a.domain.curve.N` subordinate to a `Cover`.
-/

noncomputable section

namespace ImplicitAtlas.Impl.Full.GW.AtlasRegularity.Change.Down.Inclusion

set_option maxHeartbeats 800000

open Set Filter Topology
open scoped Manifold ContDiff ENNReal Classical
open ImplicitAtlas.Full.EL
open ImplicitAtlas.Full.GW
open ImplicitAtlas.Full.GW.Vertical

variable {g n : ℕ} {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V]
  {X : Type} [TopologicalSpace X] [ChartedSpace V X] {W : ClosedSymplectic V X}
  {atlas : ThickeningAtlas} {J : TameJ W} {β : H₂ X}
  {ι : Type} [Fintype ι] {α : ι → ThickeningDatum g n atlas J}

/-- Smooth partition of unity on `a.domain.curve.N` subordinate to the cores of `H`. -/
theorem exists_smooth_partition_of_unity {a : ThickenedMap J β α} (H : Cover a) :
    ∃ (χ : Fin H.count → a.domain.curve.N → ℝ) (K : Fin H.count → Set PlaneCoord),
      (∀ i, ContMDiff 𝓘(ℝ, ℂ) 𝓘(ℝ, ℝ) ∞ (χ i)) ∧
      (∀ i, IsCompact (K i)) ∧
      (∀ i, K i ⊆ H.core i) ∧
      (∀ i z, χ i z ≠ 0 → z ∈ (H.coord i).source ∧ H.coord i z ∈ K i) ∧
      (∀ z, ∑ i, χ i z = 1) := by
  haveI : IsManifold 𝓘(ℝ, ℂ) ∞ a.domain.curve.N := a.domain.curve.surface.smooth
  haveI : CompactSpace a.domain.curve.N := a.domain.curve.surface.compact
  haveI : T2Space a.domain.curve.N := a.domain.curve.surface.hausdorff
  have hpt : ∀ z : a.domain.curve.N, ∃ (i : Fin H.count) (r : ℝ),
      0 < r ∧ z ∈ (H.coord i).source ∧
      Metric.closedBall (H.coord i z) (2 * r) ⊆ H.core i := by
    intro z
    obtain ⟨i, hz, hy⟩ := H.covers z
    obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.mp (H.isOpen i) (H.coord i z) hy
    refine ⟨i, ε / 3, by linarith, hz, ?_⟩
    intro w hw
    exact hball (lt_of_le_of_lt (Metric.mem_closedBall.mp hw) (by linarith))
  choose idx rad hrad hsrc hcb using hpt
  let bump : ∀ z : a.domain.curve.N, ContDiffBump (H.coord (idx z) z) :=
    fun z => ⟨rad z, 2 * rad z, hrad z, by linarith [hrad z]⟩
  let ψ : a.domain.curve.N → a.domain.curve.N → ℝ := fun z w =>
    if w ∈ (H.coord (idx z)).source then (bump z) (H.coord (idx z) w) else 0
  have hψ_nonneg : ∀ z w, 0 ≤ ψ z w := by
    intro z w
    dsimp only [ψ]
    split_ifs
    · exact (bump z).nonneg
    · exact le_rfl
  have hψ_smooth : ∀ z, ContMDiff 𝓘(ℝ, ℂ) 𝓘(ℝ, ℝ) ∞ (ψ z) := by
    intro z w
    by_cases hw : w ∈ (H.coord (idx z)).source
    · have h1 : ContMDiffAt 𝓘(ℝ, ℂ) 𝓘(ℝ, PlaneCoord) ∞ (H.coord (idx z)) w :=
        (H.smooth (idx z)).contMDiffAt ((H.coord (idx z)).open_source.mem_nhds hw)
      have h2 : ContMDiffAt 𝓘(ℝ, PlaneCoord) 𝓘(ℝ, ℝ) ∞ (bump z) (H.coord (idx z) w) :=
        (bump z).contDiff.contMDiff.contMDiffAt
      refine (h2.comp w h1).congr_of_eventuallyEq ?_
      filter_upwards [(H.coord (idx z)).open_source.mem_nhds hw] with u hu
      simp [ψ, hu]
    · let Kz : Set a.domain.curve.N :=
        (H.coord (idx z)).symm '' Metric.closedBall (H.coord (idx z) z) (2 * rad z)
      have hKz_sub : Metric.closedBall (H.coord (idx z) z) (2 * rad z) ⊆
          (H.coord (idx z)).target :=
        (hcb z).trans (subset_closure.trans (H.compact (idx z)).2)
      have hKz_comp : IsCompact Kz :=
        (isCompact_closedBall _ _).image_of_continuousOn
          ((H.coord (idx z)).continuousOn_symm.mono hKz_sub)
      have hw_not : w ∉ Kz := by
        rintro ⟨y, hy, rfl⟩
        exact hw ((H.coord (idx z)).map_target (hKz_sub hy))
      have hopen : IsOpen Kzᶜ := hKz_comp.isClosed.isOpen_compl
      refine (contMDiffAt_const (c := (0 : ℝ))).congr_of_eventuallyEq ?_
      filter_upwards [hopen.mem_nhds hw_not] with u hu
      dsimp only [ψ]
      split_ifs with hus
      · by_contra hne
        have hmem : H.coord (idx z) u ∈ Metric.closedBall (H.coord (idx z) z) (2 * rad z) :=
          Metric.ball_subset_closedBall ((bump z).support_eq ▸ Function.mem_support.mpr hne)
        exact hu ⟨H.coord (idx z) u, hmem, (H.coord (idx z)).left_inv hus⟩
      · rfl
  let O : a.domain.curve.N → Set a.domain.curve.N := fun z =>
    (H.coord (idx z)).source ∩ (H.coord (idx z)) ⁻¹' Metric.ball (H.coord (idx z) z) (rad z)
  have hO_open : ∀ z, IsOpen (O z) := fun z =>
    (H.coord (idx z)).continuousOn_toFun.isOpen_inter_preimage
      (H.coord (idx z)).open_source Metric.isOpen_ball
  have hO_cov : (Set.univ : Set a.domain.curve.N) ⊆ ⋃ z, O z := by
    intro z _
    exact Set.mem_iUnion.mpr ⟨z, hsrc z, Metric.mem_ball_self (hrad z)⟩
  obtain ⟨F, hF⟩ := isCompact_univ.elim_finite_subcover O hO_open hO_cov
  let φ : Fin H.count → a.domain.curve.N → ℝ := fun i w =>
    ∑ z ∈ F, if idx z = i then ψ z w else 0
  let S : a.domain.curve.N → ℝ := fun w => ∑ i, φ i w
  have hφ_smooth : ∀ i, ContMDiff 𝓘(ℝ, ℂ) 𝓘(ℝ, ℝ) ∞ (φ i) := by
    intro i
    refine ContMDiff.sum fun z _ => ?_
    by_cases h : idx z = i
    · simp [h, hψ_smooth z]
    · simp [h, contMDiff_const]
  have hS_smooth : ContMDiff 𝓘(ℝ, ℂ) 𝓘(ℝ, ℝ) ∞ S :=
    ContMDiff.sum fun i _ => hφ_smooth i
  have hS_pos : ∀ w, 0 < S w := by
    intro w
    have hmem := hF (Set.mem_univ w)
    simp only [Set.mem_iUnion] at hmem
    obtain ⟨z, hzF, hwO⟩ := hmem
    have hψ1 : ψ z w = 1 := by
      simp only [ψ, hwO.1, ↓reduceIte]
      exact (bump z).one_of_mem_closedBall (Metric.ball_subset_closedBall hwO.2)
    have hle : ψ z w ≤ φ (idx z) w := by
      have hterm : (if idx z = idx z then ψ z w else 0) = ψ z w := by simp
      rw [← hterm]
      exact Finset.single_le_sum (f := fun z' => if idx z' = idx z then ψ z' w else 0)
        (fun z' _ => by dsimp only; split_ifs; exact hψ_nonneg z' w; exact le_rfl) hzF
    have hleS : φ (idx z) w ≤ S w := by
      refine Finset.single_le_sum (f := fun i => φ i w) (fun i _ => ?_) (Finset.mem_univ _)
      exact Finset.sum_nonneg fun z' _ => by split_ifs; exact hψ_nonneg z' w; exact le_rfl
    linarith
  refine ⟨fun i w => φ i w / S w, fun i =>
    ⋃ z ∈ F.filter (fun z => idx z = i),
      Metric.closedBall (H.coord i z) (2 * rad z), ?_, ?_, ?_, ?_, ?_⟩
  · intro i w
    have hinv : ContMDiffAt 𝓘(ℝ, ℂ) 𝓘(ℝ, ℝ) ∞ (fun u => (S u)⁻¹) w :=
      (contDiffAt_inv ℝ (ne_of_gt (hS_pos w))).contMDiffAt.comp w (hS_smooth w)
    simpa [div_eq_mul_inv] using (hφ_smooth i w).mul hinv
  · intro i
    exact (F.filter _).isCompact_biUnion fun z _ => isCompact_closedBall _ _
  · intro i
    refine Set.iUnion₂_subset fun z hz => ?_
    have hi : idx z = i := (Finset.mem_filter.mp hz).2
    subst hi
    exact hcb z
  · intro i w hne
    have hφne : φ i w ≠ 0 := by
      intro h0
      exact hne (by simp [h0])
    obtain ⟨z, hzF, hzne⟩ := Finset.exists_ne_zero_of_sum_ne_zero hφne
    by_cases hi : idx z = i
    · subst hi
      simp only [↓reduceIte] at hzne
      have hwsrc : w ∈ (H.coord (idx z)).source := by
        by_contra hc
        exact hzne (by simp [ψ, hc])
      refine ⟨hwsrc, Set.mem_biUnion (Finset.mem_filter.mpr ⟨hzF, rfl⟩) ?_⟩
      have hbn : (bump z) (H.coord (idx z) w) ≠ 0 := by simpa [ψ, hwsrc] using hzne
      exact Metric.ball_subset_closedBall ((bump z).support_eq ▸ Function.mem_support.mpr hbn)
    · simp [hi] at hzne
  · intro w
    rw [← Finset.sum_div, div_self (ne_of_gt (hS_pos w))]

end ImplicitAtlas.Impl.Full.GW.AtlasRegularity.Change.Down.Inclusion
end
