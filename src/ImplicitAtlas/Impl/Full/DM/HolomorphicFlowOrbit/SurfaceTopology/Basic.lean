import Mathlib
import ImplicitAtlas.Impl.Full.DM.HolomorphicFlowOrbit.H1Sphere.Basic

/-!
# Punctured compact surfaces homeomorphic to the plane or the cylinder

If a compact surface minus a finite set is homeomorphic to `ℂ` then the set is one point; if it
is homeomorphic to `ℂˣ` then it is two points. In both cases the surface is a sphere, so its
first rational homology vanishes. The number of punctures is bounded by the number of ends and
the accumulation points of the two ends of the cylinder are distinct.
-/

open Set Filter Metric
open scoped Topology

noncomputable section
namespace ImplicitAtlas.Full.DM.Impl.HolomorphicFlowOrbit

namespace SurfaceTop

theorem isPreconnected_punctured (c : ℂ) {ε : ℝ} (hε : 0 < ε) :
    IsPreconnected (ball c ε \ {c}) := by
  have e : ball c ε \ {c} =
      (fun w => c + Complex.exp w) '' (Complex.reLm ⁻¹' Iio (Real.log ε)) := by
    apply Set.Subset.antisymm
    · rintro z ⟨hz, hzc⟩
      have h0 : z - c ≠ 0 := sub_ne_zero.2 hzc
      refine ⟨Complex.log (z - c), ?_, ?_⟩
      · show (Complex.log (z - c)).re < Real.log ε
        rw [Complex.log_re]
        refine Real.log_lt_log (Complex.abs.pos h0) ?_
        rwa [mem_ball, Complex.dist_eq] at hz
      · show c + Complex.exp (Complex.log (z - c)) = z
        rw [Complex.exp_log h0, add_sub_cancel]
    · rintro _ ⟨w, hw, rfl⟩
      refine ⟨?_, ?_⟩
      · rw [mem_ball, Complex.dist_eq, add_sub_cancel_left, Complex.abs_exp]
        have := Real.exp_lt_exp.2 (show w.re < Real.log ε from hw)
        rwa [Real.exp_log hε] at this
      · simp [Complex.exp_ne_zero]
  rw [e]
  exact ((convex_Iio _).linear_preimage Complex.reLm).isPreconnected.image _
    (continuous_const.add Complex.continuous_exp).continuousOn

theorem isPreconnected_exterior {R : ℝ} (hR : 0 < R) : IsPreconnected {z : ℂ | R < ‖z‖} := by
  have e : {z : ℂ | R < ‖z‖} = Complex.exp '' (Complex.reLm ⁻¹' Ioi (Real.log R)) := by
    apply Set.Subset.antisymm
    · intro z hz
      have h0 : z ≠ 0 := norm_pos_iff.1 (hR.trans hz)
      refine ⟨Complex.log z, ?_, Complex.exp_log h0⟩
      show Real.log R < (Complex.log z).re
      rw [Complex.log_re]
      exact Real.log_lt_log hR hz
    · rintro _ ⟨w, hw, rfl⟩
      show R < ‖Complex.exp w‖
      rw [Complex.norm_eq_abs, Complex.abs_exp]
      have := Real.exp_lt_exp.2 (show Real.log R < w.re from hw)
      rwa [Real.exp_log hR] at this
  rw [e]
  exact ((convex_Ioi _).linear_preimage Complex.reLm).isPreconnected.image _
    Complex.continuous_exp.continuousOn

variable {K : Type} [TopologicalSpace K] [ChartedSpace ℂ K]

/-- Every point of a surface has small neighbourhoods which stay connected when punctured. -/
theorem exists_punctured (x : K) {N : Set K} (hN : IsOpen N) (hx : x ∈ N) :
    ∃ W : Set K, IsOpen W ∧ x ∈ W ∧ W ⊆ N ∧ IsPreconnected (W \ {x}) ∧
      x ∈ closure (W \ {x}) := by
  set c := chartAt ℂ x with hc
  have hxs : x ∈ c.source := mem_chart_source ℂ x
  have hS : IsOpen (c.target ∩ c.symm ⁻¹' N) := c.isOpen_inter_preimage_symm hN
  have hmem : c x ∈ c.target ∩ c.symm ⁻¹' N :=
    ⟨c.map_source hxs, by rw [mem_preimage, c.left_inv hxs]; exact hx⟩
  obtain ⟨ε, ε0, hε⟩ := Metric.isOpen_iff.1 hS _ hmem
  have ht : ball (c x) ε ⊆ c.target := fun z hz => (hε hz).1
  have punct : c.symm '' ball (c x) ε \ {x} = c.symm '' (ball (c x) ε \ {c x}) := by
    apply Set.Subset.antisymm
    · rintro _ ⟨⟨z, hz, rfl⟩, h⟩
      refine ⟨z, ⟨hz, fun e => h ?_⟩, rfl⟩
      rw [mem_singleton_iff] at e ⊢
      rw [e, c.left_inv hxs]
    · rintro _ ⟨z, ⟨hz, h⟩, rfl⟩
      refine ⟨⟨z, hz, rfl⟩, fun e => h ?_⟩
      rw [mem_singleton_iff] at e ⊢
      rw [← c.right_inv (ht hz), e]
  refine ⟨c.symm '' ball (c x) ε, ?_, ⟨c x, mem_ball_self ε0, c.left_inv hxs⟩, ?_, ?_, ?_⟩
  · rw [c.symm_image_eq_source_inter_preimage ht]
    exact c.isOpen_inter_preimage isOpen_ball
  · rintro _ ⟨z, hz, rfl⟩
    exact (hε hz).2
  · rw [punct]
    exact (isPreconnected_punctured _ ε0).image _
      (c.continuousOn_symm.mono (diff_subset.trans ht))
  · rw [punct]
    have h : Tendsto c.symm (𝓝[≠] (c x)) (𝓝 x) := by
      have := (c.continuousAt_symm (c.map_source hxs)).tendsto
      rw [c.left_inv hxs] at this
      exact this.mono_left nhdsWithin_le_nhds
    refine mem_closure_of_tendsto h ?_
    filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds (ball_mem_nhds _ ε0)]
      with z h1 h2
    exact ⟨z, ⟨h2, h1⟩, rfl⟩

variable [T2Space K] [CompactSpace K] {Y : Type} [TopologicalSpace Y]

omit [ChartedSpace ℂ K] [T2Space K] [CompactSpace K] in
/-- An end of the open part can only accumulate at the punctures. -/
theorem cluster_mem [WeaklyLocallyCompactSpace Y] {ι : Y → K} (hι : Topology.IsOpenEmbedding ι)
    {F : Set K} (hr : range ι = Fᶜ) {l : Filter Y}
    (hl : ∀ C : Set Y, IsCompact C → ∀ᶠ y in l, y ∉ C) {x : K} (hx : ClusterPt x (map ι l)) :
    x ∈ F := by
  by_contra hxF
  have : x ∈ range ι := by rw [hr]; exact hxF
  obtain ⟨y, rfl⟩ := this
  obtain ⟨C, hC, hCy⟩ := exists_compact_mem_nhds y
  have h1 : ι '' C ∈ 𝓝 (ι y) := hι.isOpenMap.image_mem_nhds hCy
  have h2 : (ι '' C)ᶜ ∈ map ι l := by
    rw [mem_map]
    filter_upwards [hl C hC] with z hz h
    exact hz (hι.injective.mem_set_image.1 h)
  obtain ⟨z, z1, z2⟩ := clusterPt_iff.1 hx h1 h2
  exact z2 z1

/-- A puncture visited by an end has a punctured neighbourhood inside that end. -/
theorem exists_nbhd_subset {ι : Y → K} (hι : Topology.IsOpenEmbedding ι) {F : Set K}
    (hF : F.Finite) (hr : range ι = Fᶜ) {x : K} (hx : x ∈ F) {O1 O2 : Set Y} (h1 : IsOpen O1)
    (h2 : IsOpen O2) (hd : Disjoint O1 O2) (hc : IsCompact (O1 ∪ O2)ᶜ) {l : Filter Y}
    (hO : ∀ᶠ y in l, y ∈ O1) (hcl : ClusterPt x (map ι l)) :
    ∃ W : Set K, IsOpen W ∧ x ∈ W ∧ x ∈ closure (W \ {x}) ∧ W \ {x} ⊆ ι '' O1 := by
  have hxr : x ∉ ι '' (O1 ∪ O2)ᶜ := by
    rintro ⟨y, -, e⟩
    have : x ∈ range ι := ⟨y, e⟩
    rw [hr] at this
    exact this hx
  have hN : IsOpen (ι '' (O1 ∪ O2)ᶜ ∪ (F \ {x}))ᶜ :=
    ((hc.image hι.continuous).isClosed.union (hF.subset diff_subset).isClosed).isOpen_compl
  have hxN : x ∈ (ι '' (O1 ∪ O2)ᶜ ∪ (F \ {x}))ᶜ := by
    rintro (h | h)
    · exact hxr h
    · exact h.2 rfl
  obtain ⟨W, Wo, xW, WN, Wc, Wcl⟩ := exists_punctured x hN hxN
  refine ⟨W, Wo, xW, Wcl, ?_⟩
  have cover : W \ {x} ⊆ ι '' O1 ∪ ι '' O2 := by
    rintro w ⟨hw, hwx⟩
    have hwF : w ∉ F := fun h => WN hw (Or.inr ⟨h, hwx⟩)
    have : w ∈ range ι := by rw [hr]; exact hwF
    obtain ⟨y, rfl⟩ := this
    by_cases hy : y ∈ O1 ∪ O2
    · rcases hy with hy | hy
      · exact Or.inl ⟨y, hy, rfl⟩
      · exact Or.inr ⟨y, hy, rfl⟩
    · exact absurd (Or.inl ⟨y, hy, rfl⟩) (WN hw)
  have meet : (W \ {x} ∩ ι '' O1).Nonempty := by
    have m : ι '' O1 ∈ map ι l := by
      rw [mem_map]
      filter_upwards [hO] with y hy
      exact ⟨y, hy, rfl⟩
    obtain ⟨w, wW, wO⟩ := clusterPt_iff.1 hcl (Wo.mem_nhds xW) m
    refine ⟨w, ⟨wW, fun e => ?_⟩, wO⟩
    obtain ⟨y, -, ey⟩ := wO
    have : w ∈ range ι := ⟨y, ey⟩
    rw [hr, mem_singleton_iff.1 e] at this
    exact this hx
  exact Wc.subset_left_of_subset_union (hι.isOpenMap _ h1) (hι.isOpenMap _ h2)
    ((Set.disjoint_image_iff hι.injective).2 hd) cover meet

/-- There are no more punctures than ends. -/
theorem ncard_le_of_ends {ι : Y → K} (hι : Topology.IsOpenEmbedding ι) {F : Set K}
    (hF : F.Finite) (hr : range ι = Fᶜ) (n : ℕ)
    (ends : ∀ C : Set Y, IsCompact C → ∃ L : Set Y, IsCompact L ∧ C ⊆ L ∧
      ∃ E : Fin n → Set Y, (∀ i, IsPreconnected (E i)) ∧ (∀ i, E i ⊆ Lᶜ) ∧ Lᶜ ⊆ ⋃ i, E i) :
    F.ncard ≤ n := by
  obtain ⟨U, hU, hd⟩ := hF.t2_separation
  have hS : IsClosed (⋃ r ∈ F, U r)ᶜ := (isOpen_biUnion fun r _ => (hU r).2).isClosed_compl
  have hSr : (⋃ r ∈ F, U r)ᶜ ⊆ range ι := by
    rw [hr]
    intro w hw hwF
    exact hw (mem_biUnion hwF (hU w).1)
  have hC : IsCompact (ι ⁻¹' (⋃ r ∈ F, U r)ᶜ) := by
    rw [hι.isInducing.isCompact_iff, image_preimage_eq_of_subset hSr]
    exact hS.isCompact
  obtain ⟨L, hL, CL, E, Ep, EL, LE⟩ := ends _ hC
  have key : ∀ r : F, ∃ i : Fin n, ι '' E i ⊆ U r ∧ (ι '' E i).Nonempty := by
    rintro ⟨r, hrF⟩
    have hLc : IsClosed (ι '' L) := (hL.image hι.continuous).isClosed
    have hrL : r ∉ ι '' L := by
      rintro ⟨y, -, e⟩
      have : r ∈ range ι := ⟨y, e⟩
      rw [hr] at this
      exact this hrF
    obtain ⟨W, -, -, WN, -, Wcl⟩ := exists_punctured r ((hU r).2.inter hLc.isOpen_compl)
      ⟨(hU r).1, hrL⟩
    obtain ⟨w, hw⟩ : (W \ {r}).Nonempty := by
      by_contra h
      rw [not_nonempty_iff_eq_empty] at h
      rw [h, closure_empty] at Wcl
      exact Wcl
    have wU : w ∈ U r := (WN hw.1).1
    have wF : w ∉ F := fun h => Set.disjoint_left.1 (hd h hrF hw.2) (hU w).1 wU
    have : w ∈ range ι := by rw [hr]; exact wF
    obtain ⟨y, rfl⟩ := this
    have yL : y ∉ L := fun h => (WN hw.1).2 ⟨y, h, rfl⟩
    obtain ⟨i, yi⟩ := mem_iUnion.1 (LE yL)
    refine ⟨i, ?_, ⟨ι y, y, yi, rfl⟩⟩
    have sub : ι '' E i ⊆ U r ∪ ⋃ s ∈ F \ {r}, U s := by
      rintro _ ⟨z, zi, rfl⟩
      have zC : ι z ∈ ⋃ s ∈ F, U s := by
        by_contra h
        exact EL i zi (CL h)
      obtain ⟨s, sF, zs⟩ := mem_iUnion₂.1 zC
      by_cases hs : s = r
      · exact Or.inl (hs ▸ zs)
      · exact Or.inr (mem_biUnion (show s ∈ F \ {r} from ⟨sF, hs⟩) zs)
    have dj : Disjoint (U r) (⋃ s ∈ F \ {r}, U s) :=
      Set.disjoint_iUnion₂_right.2 fun s hs => hd hrF hs.1 (Ne.symm hs.2)
    exact ((Ep i).image ι hι.continuous.continuousOn).subset_left_of_subset_union (hU r).2
      (isOpen_biUnion fun s _ => (hU s).2) dj sub ⟨ι y, ⟨y, yi, rfl⟩, wU⟩
  choose φ hφ using key
  have inj : Function.Injective φ := by
    intro r s h
    obtain ⟨w, hw⟩ := (hφ r).2
    have h1 := (hφ r).1 hw
    rw [h] at hw
    have h2 := (hφ s).1 hw
    by_contra hne
    exact Set.disjoint_left.1 (hd r.2 s.2 (fun e => hne (Subtype.ext e))) h1 h2
  have h := Nat.card_le_card_of_injective φ inj
  rwa [Nat.card_coe_set_eq, Nat.card_eq_fintype_card, Fintype.card_fin] at h

/-- The units of `ℂ` as the punctured plane. -/
def unitsNe : ℂˣ ≃ₜ {z : ℂ // z ≠ 0} where
  toFun u := ⟨u, u.ne_zero⟩
  invFun z := Units.mk0 z.1 z.2
  left_inv _ := Units.ext rfl
  right_inv _ := rfl
  continuous_toFun := Units.continuous_val.subtype_mk _
  continuous_invFun := (Units.isEmbedding_val₀ (G₀ := ℂ)).continuous_iff.2 continuous_subtype_val

end SurfaceTop

theorem surface_plane_case (K : Type) [TopologicalSpace K] [T2Space K] [CompactSpace K]
    [ChartedSpace ℂ K] (F : Set K) (hF : F.Finite) (e : (Fᶜ : Set K) ≃ₜ ℂ) :
    (∃ p : K, F = {p}) ∧ Module.finrank ℚ (VFC.HQ 1 K) = 0 := by
  let ι : ℂ → K := fun z => (e.symm z : K)
  have hι : Topology.IsOpenEmbedding ι :=
    hF.isClosed.isOpen_compl.isOpenEmbedding_subtypeVal.comp e.symm.isOpenEmbedding
  have hr : range ι = Fᶜ := by
    show range (Subtype.val ∘ e.symm) = Fᶜ
    rw [range_comp, e.symm.surjective.range_eq, image_univ, Subtype.range_coe]
  have one : F.ncard ≤ 1 := by
    refine SurfaceTop.ncard_le_of_ends hι hF hr 1 fun C hC => ?_
    obtain ⟨R, hR⟩ := hC.isBounded.exists_norm_le
    have R0 : (0:ℝ) < max R 1 := lt_max_of_lt_right one_pos
    refine ⟨closedBall 0 (max R 1), isCompact_closedBall _ _, fun z hz => ?_,
      fun _ => {z | max R 1 < ‖z‖}, fun _ => SurfaceTop.isPreconnected_exterior R0,
      fun _ z hz => ?_, fun z hz => ?_⟩
    · rw [mem_closedBall_zero_iff]
      exact (hR z hz).trans (le_max_left _ _)
    · rw [mem_compl_iff, mem_closedBall_zero_iff, not_le]
      exact hz
    · rw [mem_compl_iff, mem_closedBall_zero_iff, not_le] at hz
      exact mem_iUnion.2 ⟨0, hz⟩
  obtain ⟨p, -, hp⟩ := (isCompact_univ : IsCompact (univ : Set K))
    (show map ι (cocompact ℂ) ≤ 𝓟 univ by simp)
  have pF : p ∈ F :=
    SurfaceTop.cluster_mem hι hr (fun C hC => hC.compl_mem_cocompact) hp
  have hF1 : F = {p} :=
    eq_singleton_iff_unique_mem.2 ⟨pF, fun x hx => (Set.ncard_le_one hF).1 one x hx p pF⟩
  have h : OnePoint ℂ ≃ₜ K :=
    OnePoint.equivOfIsEmbeddingOfRangeEq p ι hι.isEmbedding (by rw [hr, hF1])
  exact ⟨⟨p, hF1⟩, finrank_H1_onePoint K h.symm⟩

theorem surface_cylinder_case (K : Type) [TopologicalSpace K] [T2Space K] [CompactSpace K]
    [ChartedSpace ℂ K] (F : Set K) (hF : F.Finite) (e : (Fᶜ : Set K) ≃ₜ ℂˣ) :
    (∃ p q : K, p ≠ q ∧ F = {p, q}) ∧ Module.finrank ℚ (VFC.HQ 1 K) = 0 := by
  let e' : (Fᶜ : Set K) ≃ₜ {z : ℂ // z ≠ 0} := e.trans SurfaceTop.unitsNe
  let ι : {z : ℂ // z ≠ 0} → K := fun z => (e'.symm z : K)
  have hι : Topology.IsOpenEmbedding ι :=
    hF.isClosed.isOpen_compl.isOpenEmbedding_subtypeVal.comp e'.symm.isOpenEmbedding
  have hr : range ι = Fᶜ := by
    show range (Subtype.val ∘ e'.symm) = Fᶜ
    rw [range_comp, e'.symm.surjective.range_eq, image_univ, Subtype.range_coe]
  haveI : LocallyCompactSpace {z : ℂ // z ≠ 0} :=
    (isOpen_ne (x := (0:ℂ))).locallyCompactSpace
  let l0 : Filter {z : ℂ // z ≠ 0} := comap Subtype.val (𝓝[≠] (0:ℂ))
  let linf : Filter {z : ℂ // z ≠ 0} := comap Subtype.val (cocompact ℂ)
  have rv : range (Subtype.val : {z : ℂ // z ≠ 0} → ℂ) = {0}ᶜ := by
    ext z
    simp
  have m0 : map Subtype.val l0 = 𝓝[≠] (0:ℂ) :=
    map_comap_of_mem (by rw [rv]; exact self_mem_nhdsWithin)
  have minf : map Subtype.val linf = cocompact ℂ :=
    map_comap_of_mem (by rw [rv]; exact isCompact_singleton.compl_mem_cocompact)
  have n0 : NeBot l0 := (map_neBot_iff Subtype.val).1 (by rw [m0]; infer_instance)
  have ninf : NeBot linf := (map_neBot_iff Subtype.val).1 (by rw [minf]; infer_instance)
  have esc : ∀ C : Set {z : ℂ // z ≠ 0}, IsCompact C →
      IsCompact (Subtype.val '' C) ∧ (0:ℂ) ∉ Subtype.val '' C := fun C hC =>
    ⟨hC.image continuous_subtype_val, by
      rintro ⟨y, -, h⟩
      exact y.2 h⟩
  have out0 : ∀ C : Set {z : ℂ // z ≠ 0}, IsCompact C → ∀ᶠ y in l0, y ∉ C := by
    intro C hC
    have h : ∀ᶠ z in 𝓝[≠] (0:ℂ), z ∉ Subtype.val '' C :=
      mem_nhdsWithin_of_mem_nhds ((esc C hC).1.isClosed.isOpen_compl.mem_nhds (esc C hC).2)
    exact (h.comap Subtype.val).mono fun y hy hyC => hy ⟨y, hyC, rfl⟩
  have outinf : ∀ C : Set {z : ℂ // z ≠ 0}, IsCompact C → ∀ᶠ y in linf, y ∉ C := by
    intro C hC
    have h : ∀ᶠ z in cocompact ℂ, z ∉ Subtype.val '' C := (esc C hC).1.compl_mem_cocompact
    exact (h.comap Subtype.val).mono fun y hy hyC => hy ⟨y, hyC, rfl⟩
  let O1 : Set {z : ℂ // z ≠ 0} := {y | ‖(y:ℂ)‖ < 1/2}
  let O2 : Set {z : ℂ // z ≠ 0} := {y | 2 < ‖(y:ℂ)‖}
  have o1 : IsOpen O1 := isOpen_lt continuous_subtype_val.norm continuous_const
  have o2 : IsOpen O2 := isOpen_lt continuous_const continuous_subtype_val.norm
  have dj : Disjoint O1 O2 := Set.disjoint_left.2 fun y h1 h2 => by
    have a : ‖(y:ℂ)‖ < 1/2 := h1
    have b : 2 < ‖(y:ℂ)‖ := h2
    linarith
  have annulus : ∀ a b : ℝ, 0 < a →
      IsCompact {y : {z : ℂ // z ≠ 0} | a ≤ ‖(y:ℂ)‖ ∧ ‖(y:ℂ)‖ ≤ b} := by
    intro a b a0
    rw [Topology.IsInducing.subtypeVal.isCompact_iff]
    have im : Subtype.val '' {y : {z : ℂ // z ≠ 0} | a ≤ ‖(y:ℂ)‖ ∧ ‖(y:ℂ)‖ ≤ b} =
        {z : ℂ | a ≤ ‖z‖ ∧ ‖z‖ ≤ b} := by
      apply Set.Subset.antisymm
      · rintro _ ⟨y, hy, rfl⟩
        exact hy
      · intro z hz
        exact ⟨⟨z, norm_pos_iff.1 (a0.trans_le hz.1)⟩, hz, rfl⟩
    refine (congrArg IsCompact im).mpr (Metric.isCompact_of_isClosed_isBounded ?_ ?_)
    · exact (isClosed_le continuous_const continuous_norm).inter
        (isClosed_le continuous_norm continuous_const)
    · exact (isBounded_closedBall (x := (0:ℂ)) (r := b)).subset
        fun z hz => mem_closedBall_zero_iff.2 hz.2
  have hc : IsCompact (O1 ∪ O2)ᶜ := by
    have im : (O1 ∪ O2)ᶜ =
        {y : {z : ℂ // z ≠ 0} | 1/2 ≤ ‖(y:ℂ)‖ ∧ ‖(y:ℂ)‖ ≤ 2} := by
      ext y
      show ¬(‖(y:ℂ)‖ < 1/2 ∨ 2 < ‖(y:ℂ)‖) ↔ (1/2 ≤ ‖(y:ℂ)‖ ∧ ‖(y:ℂ)‖ ≤ 2)
      rw [not_or, not_lt, not_lt]
    rw [im]
    exact annulus _ _ (by norm_num)
  have e1 : ∀ᶠ y in l0, y ∈ O1 := by
    have h : ∀ᶠ z in 𝓝[≠] (0:ℂ), ‖z‖ < 1/2 :=
      mem_nhdsWithin_of_mem_nhds (mem_of_superset
        (ball_mem_nhds (0:ℂ) (show (0:ℝ) < 1/2 by norm_num))
        fun z hz => mem_ball_zero_iff.1 hz)
    exact h.comap Subtype.val
  have e2 : ∀ᶠ y in linf, y ∈ O2 := by
    have h : ∀ᶠ z in cocompact ℂ, 2 < ‖z‖ :=
      mem_of_superset (isCompact_closedBall (0:ℂ) 2).compl_mem_cocompact
        fun z hz => not_le.1 fun h => hz (mem_closedBall_zero_iff.2 h)
    exact h.comap Subtype.val
  obtain ⟨p, -, hp⟩ := (isCompact_univ : IsCompact (univ : Set K))
    (show map ι l0 ≤ 𝓟 univ by simp)
  obtain ⟨q, -, hq⟩ := (isCompact_univ : IsCompact (univ : Set K))
    (show map ι linf ≤ 𝓟 univ by simp)
  have pF : p ∈ F := SurfaceTop.cluster_mem hι hr out0 hp
  have qF : q ∈ F := SurfaceTop.cluster_mem hι hr outinf hq
  have sep : ∀ x : K, ClusterPt x (map ι l0) → ClusterPt x (map ι linf) → False := by
    intro x h0 hinf
    have hx := SurfaceTop.cluster_mem hι hr out0 h0
    obtain ⟨W1, -, -, cl1, s1⟩ := SurfaceTop.exists_nbhd_subset hι hF hr hx o1 o2 dj hc e1 h0
    obtain ⟨W2, W2o, x2, -, s2⟩ := SurfaceTop.exists_nbhd_subset hι hF hr hx o2 o1 dj.symm
      (by rwa [union_comm]) e2 hinf
    obtain ⟨w, w2, w1⟩ := mem_closure_iff.1 cl1 W2 W2o x2
    exact Set.disjoint_left.1 ((Set.disjoint_image_iff hι.injective).2 dj) (s1 w1)
      (s2 ⟨w2, w1.2⟩)
  have pq : p ≠ q := fun h => sep p hp (h ▸ hq)
  have two : F.ncard ≤ 2 := by
    refine SurfaceTop.ncard_le_of_ends hι hF hr 2 fun C hC => ?_
    obtain ⟨R, hR⟩ := (esc C hC).1.isBounded.exists_norm_le
    obtain ⟨δ, δ0, hδ⟩ := Metric.isOpen_iff.1 (esc C hC).1.isClosed.isOpen_compl 0 (esc C hC).2
    have R0 : (0:ℝ) < max R 1 := lt_max_of_lt_right one_pos
    obtain ⟨ε, ε0, εδ, εR⟩ : ∃ ε : ℝ, 0 < ε ∧ ε ≤ δ ∧ ε ≤ (max R 1)⁻¹ :=
      ⟨min δ (max R 1)⁻¹, lt_min δ0 (inv_pos.2 R0), min_le_left _ _, min_le_right _ _⟩
    have big : max R 1 ≤ ε⁻¹ := (le_inv_comm₀ R0 ε0).2 εR
    have p0 : IsPreconnected {y : {z : ℂ // z ≠ 0} | ‖(y:ℂ)‖ < ε} := by
      rw [← Topology.IsInducing.subtypeVal.isPreconnected_image]
      have im : Subtype.val '' {y : {z : ℂ // z ≠ 0} | ‖(y:ℂ)‖ < ε} = ball 0 ε \ {0} := by
        apply Set.Subset.antisymm
        · rintro _ ⟨y, hy, rfl⟩
          exact ⟨mem_ball_zero_iff.2 hy, y.2⟩
        · rintro z ⟨hz, hz0⟩
          exact ⟨⟨z, hz0⟩, mem_ball_zero_iff.1 hz, rfl⟩
      exact (congrArg IsPreconnected im).mpr (SurfaceTop.isPreconnected_punctured 0 ε0)
    have pi : IsPreconnected {y : {z : ℂ // z ≠ 0} | ε⁻¹ < ‖(y:ℂ)‖} := by
      rw [← Topology.IsInducing.subtypeVal.isPreconnected_image]
      have im : Subtype.val '' {y : {z : ℂ // z ≠ 0} | ε⁻¹ < ‖(y:ℂ)‖} =
          {z : ℂ | ε⁻¹ < ‖z‖} := by
        apply Set.Subset.antisymm
        · rintro _ ⟨y, hy, rfl⟩
          exact hy
        · intro z hz
          exact ⟨⟨z, norm_pos_iff.1 ((inv_pos.2 ε0).trans hz)⟩, hz, rfl⟩
      exact (congrArg IsPreconnected im).mpr (SurfaceTop.isPreconnected_exterior (inv_pos.2 ε0))
    refine ⟨{y | ε ≤ ‖(y:ℂ)‖ ∧ ‖(y:ℂ)‖ ≤ ε⁻¹}, annulus _ _ ε0, fun y hy => ?_,
      ![{y | ‖(y:ℂ)‖ < ε}, {y | ε⁻¹ < ‖(y:ℂ)‖}], fun i => ?_, fun i y hy h => ?_,
      fun y hy => ?_⟩
    · refine ⟨?_, ?_⟩
      · by_contra h
        have hb : (y:ℂ) ∈ ball (0:ℂ) δ :=
          mem_ball_zero_iff.2 ((not_le.1 h).trans_le εδ)
        exact hδ hb ⟨y, hy, rfl⟩
      · exact (hR _ ⟨y, hy, rfl⟩).trans ((le_max_left _ _).trans big)
    · fin_cases i
      · exact p0
      · exact pi
    · fin_cases i
      · have a : ‖(y:ℂ)‖ < ε := hy
        exact absurd h.1 (not_le.2 a)
      · have a : ε⁻¹ < ‖(y:ℂ)‖ := hy
        exact absurd h.2 (not_le.2 a)
    · by_cases h : ‖(y:ℂ)‖ < ε
      · exact mem_iUnion.2 ⟨0, h⟩
      · refine mem_iUnion.2 ⟨1, ?_⟩
        show ε⁻¹ < ‖(y:ℂ)‖
        by_contra h2
        exact hy ⟨not_lt.1 h, not_lt.1 h2⟩
  have hF2 : ({p, q} : Set K) = F :=
    Set.eq_of_subset_of_ncard_le (insert_subset pF (singleton_subset_iff.2 qF))
      (by rw [ncard_pair pq]; exact two) hF
  have lim0 : Tendsto ι l0 (𝓝 p) := by
    refine isCompact_univ.le_nhds_of_unique_clusterPt univ_mem fun x _ hx => ?_
    have xF := SurfaceTop.cluster_mem hι hr out0 hx
    rw [← hF2] at xF
    rcases xF with h | h
    · exact h
    · rw [mem_singleton_iff] at h
      exact (sep q (h ▸ hx) hq).elim
  have liminf' : Tendsto ι linf (𝓝 q) := by
    refine isCompact_univ.le_nhds_of_unique_clusterPt univ_mem fun x _ hx => ?_
    have xF := SurfaceTop.cluster_mem hι hr outinf hx
    rw [← hF2] at xF
    rcases xF with h | h
    · exact (sep p hp (h ▸ hx)).elim
    · exact mem_singleton_iff.1 h
  classical
  obtain ⟨g, ginf, gz, g0⟩ : ∃ g : OnePoint ℂ → K, g OnePoint.infty = q ∧
      (∀ (z : ℂ) (h : z ≠ 0), g (z : OnePoint ℂ) = ι ⟨z, h⟩) ∧ g ((0:ℂ) : OnePoint ℂ) = p :=
    ⟨fun w => Option.elim w q (fun z => if h : z = 0 then p else ι ⟨z, h⟩), rfl,
      fun z h => dif_neg h, dif_pos rfl⟩
  have gι : (fun z : ℂ => g (z : OnePoint ℂ)) ∘ Subtype.val = ι := funext fun y => gz y.1 y.2
  have cont : Continuous g := by
    rw [continuous_iff_continuousAt]
    intro w
    induction w using OnePoint.rec with
    | infty =>
      rw [OnePoint.continuousAt_infty', coclosedCompact_eq_cocompact, ginf, ← minf,
        tendsto_map'_iff]
      show Tendsto ((fun z : ℂ => g (z : OnePoint ℂ)) ∘ Subtype.val) linf (𝓝 q)
      rw [gι]
      exact liminf'
    | coe z =>
      rw [OnePoint.continuousAt_coe]
      by_cases hz : z = 0
      · subst hz
        rw [← continuousWithinAt_compl_self]
        show Tendsto (fun z : ℂ => g (z : OnePoint ℂ)) (𝓝[≠] (0:ℂ))
          (𝓝 (g ((0:ℂ) : OnePoint ℂ)))
        rw [g0, ← m0, tendsto_map'_iff, gι]
        exact lim0
      · have h : ContinuousOn (fun z : ℂ => g (z : OnePoint ℂ)) {0}ᶜ := by
          rw [continuousOn_iff_continuous_restrict]
          have re : Set.restrict {0}ᶜ (fun z : ℂ => g (z : OnePoint ℂ)) =
              fun y : ({0}ᶜ : Set ℂ) => ι ⟨y.1, y.2⟩ := funext fun y => gz y.1 y.2
          rw [re]
          exact hι.continuous.comp (continuous_subtype_val.subtype_mk _)
        exact h.continuousAt (isOpen_compl_singleton.mem_nhds hz)
  have pr : p ∉ range ι := by
    rw [hr]
    exact fun h => h pF
  have qr : q ∉ range ι := by
    rw [hr]
    exact fun h => h qF
  have gcoe : ∀ w : ℂ, g (w : OnePoint ℂ) ≠ q := by
    intro w h
    by_cases hw : w = 0
    · subst hw
      rw [g0] at h
      exact pq h
    · rw [gz w hw] at h
      exact qr ⟨_, h⟩
  have bij : Function.Bijective g := by
    constructor
    · intro a b h
      induction a using OnePoint.rec with
      | infty =>
        induction b using OnePoint.rec with
        | infty => rfl
        | coe w =>
          rw [ginf] at h
          exact absurd h.symm (gcoe w)
      | coe z =>
        induction b using OnePoint.rec with
        | infty =>
          rw [ginf] at h
          exact absurd h (gcoe z)
        | coe w =>
          by_cases hz : z = 0
          · by_cases hw : w = 0
            · rw [hz, hw]
            · rw [hz, g0, gz w hw] at h
              exact absurd ⟨_, h.symm⟩ pr
          · by_cases hw : w = 0
            · rw [hw, g0, gz z hz] at h
              exact absurd ⟨_, h⟩ pr
            · rw [gz z hz, gz w hw] at h
              have := Subtype.ext_iff.1 (hι.injective h)
              exact congrArg _ this
    · intro k
      by_cases hk : k ∈ F
      · rw [← hF2] at hk
        rcases hk with h | h
        · exact ⟨((0:ℂ) : OnePoint ℂ), g0.trans h.symm⟩
        · exact ⟨OnePoint.infty, ginf.trans (mem_singleton_iff.1 h).symm⟩
      · have : k ∈ range ι := by rw [hr]; exact hk
        obtain ⟨y, rfl⟩ := this
        exact ⟨((y.1 : ℂ) : OnePoint ℂ), gz y.1 y.2⟩
  have h : OnePoint ℂ ≃ₜ K :=
    Continuous.homeoOfEquivCompactToT2 (f := Equiv.ofBijective g bij) cont
  exact ⟨⟨p, q, pq, hF2.symm⟩, finrank_H1_onePoint K h.symm⟩

end ImplicitAtlas.Full.DM.Impl.HolomorphicFlowOrbit
