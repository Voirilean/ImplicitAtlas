import ImplicitAtlas.Specs.Full.XP.Completion.SectionMatchShadowPertParts
import Mathlib.Analysis.Calculus.BumpFunction.Basic
import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct
import Mathlib.Geometry.Manifold.ContMDiff.Atlas
import Mathlib.Geometry.Manifold.ContMDiff.NormedSpace

/-!
# Compactly supported smooth bump function on a Hausdorff smooth manifold

Given a compact subset `S` and an open neighborhood `W` of `S` in a Hausdorff smooth `n`-manifold
`B`, we construct a finite family of charts covering a compact neighborhood `C ⊆ W` of `S` and a
smooth function `f : B → ℝ` satisfying `0 ≤ f`, `1 ≤ f` on `S`, and `f = 0` outside `C`.
We also record that the union of the finitely many chart sources is second countable.
-/

open scoped Classical Manifold ContDiff Topology BigOperators
open Metric Set Finset

noncomputable section

namespace ImplicitAtlas.Impl.Full.XP.Completion.SteenrodAndComparison.SectionComparisonProof.Match.Core.Agreement.ShadowPert.Cofinal

section Bump

variable {B : Type} [TopologicalSpace B] [T2Space B]
  {n : ℕ} [ChartedSpace (VFC.Rn n) B] [IsManifold 𝓘(ℝ, VFC.Rn n) ∞ B]

/-- Local chart bump supported in a compact subset `K ⊆ W ∩ (chartAt p).source` and identically
`1` on an open neighborhood `U` of `p`. -/
private lemma exists_local_bump {W : Set B} (hW : IsOpen W) {p : B} (hpW : p ∈ W) :
    ∃ (U K : Set B) (ρ : B → ℝ),
      IsOpen U ∧ p ∈ U ∧ IsCompact K ∧ K ⊆ W ∧ K ⊆ (chartAt (VFC.Rn n) p).source ∧
      ContMDiff 𝓘(ℝ, VFC.Rn n) 𝓘(ℝ, ℝ) ∞ ρ ∧
      (∀ y, 0 ≤ ρ y) ∧ (∀ y ∈ U, ρ y = 1) ∧ (∀ y, y ∉ K → ρ y = 0) := by
  let e := chartAt (VFC.Rn n) p
  have hp_src : p ∈ e.source := mem_chart_source (VFC.Rn n) p
  have hp_tgt : e p ∈ e.target := e.map_source hp_src
  have hopen_tgt : IsOpen (e.target ∩ e.symm ⁻¹' W) :=
    e.continuousOn_invFun.isOpen_inter_preimage e.open_target hW
  have hp_in : e p ∈ e.target ∩ e.symm ⁻¹' W :=
    ⟨hp_tgt, by simpa [Set.mem_preimage, e.left_inv hp_src] using hpW⟩
  obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.1 hopen_tgt (e p) hp_in
  let r : ℝ := ε / 2
  have hr : 0 < r := half_pos hε
  have hcb_sub : closedBall (e p) r ⊆ e.target ∩ e.symm ⁻¹' W :=
    (closedBall_subset_ball (half_lt_self hε)).trans hball
  have hcb_tgt : closedBall (e p) r ⊆ e.target := hcb_sub.trans inter_subset_left
  let χ : ContDiffBump (e p) := ⟨r / 2, r, by positivity, half_lt_self hr⟩
  let U : Set B := e.source ∩ e ⁻¹' ball (e p) (r / 2)
  let K : Set B := e.symm '' closedBall (e p) r
  let ρ : B → ℝ := fun y => if y ∈ e.source then χ (e y) else 0
  have hU_open : IsOpen U :=
    e.continuousOn_toFun.isOpen_inter_preimage e.open_source isOpen_ball
  have hpU : p ∈ U := ⟨hp_src, mem_ball_self (by positivity)⟩
  have hK_comp : IsCompact K :=
    (isCompact_closedBall (e p) r).image_of_continuousOn
      (e.continuousOn_invFun.mono hcb_tgt)
  have hK_closed : IsClosed K := hK_comp.isClosed
  have hK_W : K ⊆ W := by
    rintro _ ⟨z, hz, rfl⟩
    exact (hcb_sub hz).2
  have hK_src : K ⊆ e.source := by
    rintro _ ⟨z, hz, rfl⟩
    exact e.map_target (hcb_tgt hz)
  have hzero_out : ∀ y, y ∉ K → ρ y = 0 := by
    intro y hy
    by_cases hys : y ∈ e.source
    · have hnot : e y ∉ closedBall (e p) r := by
        intro hmem
        exact hy ⟨e y, hmem, e.left_inv hys⟩
      have hχ0 : χ (e y) = 0 := by
        apply χ.zero_of_le_dist
        rw [mem_closedBall, not_le] at hnot
        exact hnot.le
      simp [ρ, hys, hχ0]
    · simp [ρ, hys]
  have hρ_smooth : ContMDiff 𝓘(ℝ, VFC.Rn n) 𝓘(ℝ, ℝ) ∞ ρ := by
    intro y
    by_cases hys : y ∈ e.source
    · have h1 : ContMDiffAt 𝓘(ℝ, VFC.Rn n) 𝓘(ℝ, VFC.Rn n) ∞ e y :=
        (contMDiffOn_chart (I := 𝓘(ℝ, VFC.Rn n)) (x := p)).contMDiffAt
          (e.open_source.mem_nhds hys)
      have h2 : ContMDiffAt 𝓘(ℝ, VFC.Rn n) 𝓘(ℝ, ℝ) ∞ χ (e y) :=
        (χ.contDiff.contMDiff).contMDiffAt
      have heq : ρ =ᶠ[𝓝 y] fun z => χ (e z) := by
        filter_upwards [e.open_source.mem_nhds hys] with z hz
        simp [ρ, hz]
      exact (h2.comp y h1).congr_of_eventuallyEq heq
    · have hyK : y ∈ Kᶜ := fun h => hys (hK_src h)
      have heq : ρ =ᶠ[𝓝 y] fun _ => (0 : ℝ) := by
        filter_upwards [hK_closed.isOpen_compl.mem_nhds hyK] with z hz
        exact hzero_out z hz
      exact contMDiffAt_const.congr_of_eventuallyEq heq
  have hρ_nonneg : ∀ y, 0 ≤ ρ y := by
    intro y
    by_cases hys : y ∈ e.source
    · simp only [ρ, hys, ↓reduceIte]
      exact χ.nonneg
    · simp [ρ, hys]
  have hρ_one : ∀ y ∈ U, ρ y = 1 := by
    intro y hy
    simp only [ρ, hy.1, ↓reduceIte]
    exact χ.one_of_mem_closedBall (ball_subset_closedBall hy.2)
  exact ⟨U, K, ρ, hU_open, hpU, hK_comp, hK_W, hK_src, hρ_smooth, hρ_nonneg, hρ_one, hzero_out⟩

/-- Packaged smooth cutoff function for a compact subset `S` inside an open set `W`. -/
structure CutoffData (B : Type) [TopologicalSpace B] (n : ℕ) [ChartedSpace (VFC.Rn n) B]
    (S W : Set B) where
  k : ℕ
  pts : Fin k → B
  C : Set B
  f : B → ℝ
  C_compact : IsCompact C
  C_subset_W : C ⊆ W
  C_subset_charts : C ⊆ ⋃ i : Fin k, (chartAt (VFC.Rn n) (pts i)).source
  f_smooth : ContMDiff 𝓘(ℝ, VFC.Rn n) 𝓘(ℝ, ℝ) ∞ f
  f_nonneg : ∀ x, 0 ≤ f x
  f_ge_one : ∀ x ∈ S, 1 ≤ f x
  f_zero_outside : ∀ x, x ∉ C → f x = 0

/-- Existence of `CutoffData` for any compact `S ⊆ W` with `W` open in a Hausdorff smooth
manifold `B`. -/
theorem exists_cutoffData {S W : Set B} (hS : IsCompact S) (hW : IsOpen W) (hSW : S ⊆ W) :
    Nonempty (CutoffData B n S W) := by
  choose U K ρ hU_open hpU hK_comp hK_W hK_src hρ_sm hρ_nn hρ_one hρ_zero using
    fun p : ↥S => exists_local_bump (n := n) hW (hSW p.2)
  have hcov : S ⊆ ⋃ p : ↥S, U p := fun x hx => Set.mem_iUnion.2 ⟨⟨x, hx⟩, hpU ⟨x, hx⟩⟩
  obtain ⟨t, ht⟩ := hS.elim_finite_subcover U hU_open hcov
  let e : Fin t.card ≃ ↥t := (Fintype.equivFinOfCardEq (Fintype.card_coe t)).symm
  let pts : Fin t.card → B := fun i => (e i).1.1
  let C : Set B := ⋃ i : Fin t.card, K (e i).1
  let f : B → ℝ := fun x => ∑ i : Fin t.card, ρ (e i).1 x
  refine ⟨⟨t.card, pts, C, f, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩⟩
  · exact isCompact_iUnion fun i => hK_comp (e i).1
  · exact Set.iUnion_subset fun i => hK_W (e i).1
  · exact Set.iUnion_mono fun i => hK_src (e i).1
  · exact ContMDiff.sum fun i _ => hρ_sm (e i).1
  · intro x
    exact Finset.sum_nonneg fun i _ => hρ_nn (e i).1 x
  · intro x hx
    obtain ⟨p, hp_mem, hxU⟩ := Set.mem_iUnion₂.1 (ht hx)
    let i : Fin t.card := e.symm ⟨p, hp_mem⟩
    have hi : e i = ⟨p, hp_mem⟩ := e.apply_symm_apply _
    have h1 : (1 : ℝ) = ρ (e i).1 x := by
      rw [hi]
      exact (hρ_one p x hxU).symm
    rw [h1]
    exact Finset.single_le_sum (fun j _ => hρ_nn (e j).1 x) (Finset.mem_univ i)
  · intro x hxC
    apply Finset.sum_eq_zero
    intro i _
    exact hρ_zero (e i).1 x fun hxK => hxC (Set.mem_iUnion.2 ⟨i, hxK⟩)

/-- A finite union of coordinate chart sources in a smooth manifold is second countable. -/
theorem secondCountable_iUnion_chart_source {k : ℕ} (pts : Fin k → B) :
    SecondCountableTopology ↥(⋃ i : Fin k, (chartAt (VFC.Rn n) (pts i)).source) := by
  let U : Set B := ⋃ i : Fin k, (chartAt (VFC.Rn n) (pts i)).source
  have hU_open : IsOpen U := isOpen_iUnion fun i => (chartAt (VFC.Rn n) (pts i)).open_source
  have hsc : ∀ i : Fin k, SecondCountableTopology ↥((chartAt (VFC.Rn n) (pts i)).source) := by
    intro i
    let e := chartAt (VFC.Rn n) (pts i)
    exact e.toHomeomorphSourceTarget.isInducing.secondCountableTopology
  let V : Fin k → Set ↥U := fun i => Subtype.val ⁻¹' (chartAt (VFC.Rn n) (pts i)).source
  have hV_open : ∀ i, IsOpen (V i) := fun i =>
    (chartAt (VFC.Rn n) (pts i)).open_source.preimage continuous_subtype_val
  have hV_cov : (⋃ i, V i) = Set.univ := by
    ext ⟨x, hx⟩
    simp only [Set.mem_iUnion, Set.mem_preimage, Set.mem_univ, iff_true, V]
    exact Set.mem_iUnion.1 hx
  have hV_sc : ∀ i, SecondCountableTopology ↥(V i) := by
    intro i
    haveI := hsc i
    let φ : ↥(V i) → ↥((chartAt (VFC.Rn n) (pts i)).source) := fun x => ⟨x.1.1, x.2⟩
    have hind : Topology.IsInducing φ := by
      refine ⟨?_⟩
      change TopologicalSpace.induced Subtype.val (TopologicalSpace.induced Subtype.val _) =
        TopologicalSpace.induced φ (TopologicalSpace.induced Subtype.val _)
      rw [induced_compose, induced_compose]
      rfl
    exact hind.secondCountableTopology
  let B_fam : ∀ i : Fin k, Set (Set ↥(V i)) := fun i =>
    @TopologicalSpace.countableBasis ↥(V i) _ (hV_sc i)
  have hB_cnt : ∀ i : Fin k, (B_fam i).Countable := fun i =>
    @TopologicalSpace.countable_countableBasis ↥(V i) _ (hV_sc i)
  have hB_basis : ∀ i : Fin k, TopologicalSpace.IsTopologicalBasis (B_fam i) := fun i =>
    @TopologicalSpace.isBasis_countableBasis ↥(V i) _ (hV_sc i)
  have hbasis : TopologicalSpace.IsTopologicalBasis
      (⋃ i : Fin k, (fun s : Set ↥(V i) => (Subtype.val : ↥(V i) → ↥U) '' s) '' B_fam i) := by
    refine TopologicalSpace.isTopologicalBasis_of_isOpen_of_nhds ?_ ?_
    · rintro _ ⟨_, ⟨i, rfl⟩, s, hs, rfl⟩
      exact (hV_open i).isOpenMap_subtype_val s ((hB_basis i).isOpen hs)
    · intro x u hxu hu_open
      have hx_univ : x ∈ (⋃ i, V i) := hV_cov.symm ▸ Set.mem_univ x
      obtain ⟨i, hxi⟩ := Set.mem_iUnion.1 hx_univ
      let x' : ↥(V i) := ⟨x, hxi⟩
      have hu'_open : IsOpen ((Subtype.val : ↥(V i) → ↥U) ⁻¹' u) :=
        hu_open.preimage continuous_subtype_val
      obtain ⟨s, hsB, hxs, hsu⟩ := (hB_basis i).exists_subset_of_mem_open (a := x') hxu hu'_open
      refine ⟨(Subtype.val : ↥(V i) → ↥U) '' s, ?_, ⟨x', hxs, rfl⟩, ?_⟩
      · exact Set.mem_iUnion.2 ⟨i, s, hsB, rfl⟩
      · rintro _ ⟨y, hy, rfl⟩
        exact hsu hy
  exact ⟨⟨_, Set.countable_iUnion fun i => (hB_cnt i).image _, hbasis.eq_generateFrom⟩⟩

end Bump

end ImplicitAtlas.Impl.Full.XP.Completion.SteenrodAndComparison.SectionComparisonProof.Match.Core.Agreement.ShadowPert.Cofinal
