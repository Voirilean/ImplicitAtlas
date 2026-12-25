import Mathlib
import VirtualFundamentalClass.Impl.Homology.ChartOrientationExcision
import VirtualFundamentalClass.Impl.Homology.PunctureCongruence
import ImplicitAtlas.Impl.Homology.SurfaceTop.LocalRank.Pair.Basic

/-!
# Local homology of a surface at the centre of a chart

Hatcher §3.3, local homology by excision.  The rank-one computation of
`H₂(ℝ², ℝ² ∖ 0; ℚ)` is transported through the two open embeddings `φ.source ↪ ℝ²` and
`φ.source ↪ M`.  All small chart simplices at the centre represent the same relative class,
so the predicate `atPoint z x φ a` says that `z` is `a` times that class.
-/

open CategoryTheory TopCat AlgebraicTopology Set
open scoped Manifold ContDiff Topology

noncomputable section

namespace ImplicitAtlas.Impl.Homology.SurfaceTop

open VFC

namespace ChartRank

variable {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]

theorem chains_smul (f : C(X, Y)) (k : ℕ) (a : ℚ) (z : (CQ X).X k) :
    onChains k f (a • z) = a • onChains k f z := by
  unfold onChains
  exact map_smul _ _ _

theorem chain_eq_smul (σ : C(DeltaQ 2, X)) (a : ℚ) :
    (simplexChain σ a : (CQ X).X 2) = a • simplexChain σ 1 := by
  change (Finsupp.single σ a : C(DeltaQ 2, X) →₀ ℚ) = a • Finsupp.single σ 1
  rw [Finsupp.smul_single, smul_eq_mul, mul_one]

theorem sameOver_smul {A : Set X} {z w : (CQ X).X 2} (a : ℚ) (h : sameOver A z w) :
    sameOver A (a • z) (a • w) := by
  obtain ⟨b, u, rfl⟩ := h
  exact ⟨a • b, a • u, by rw [smul_add, smul_add, map_smul, chains_smul]⟩

theorem cycleOver_smul {A : Set X} {z : (CQ X).X 2} (a : ℚ) (h : cycleOver A z) :
    cycleOver A (a • z) := by
  intro k hk
  obtain ⟨v, hv⟩ := h k hk
  exact ⟨a • v, by rw [map_smul, hv, chains_smul]⟩

theorem cycleOver_of_sameOver {A : Set X} {z w : (CQ X).X 2} (h : sameOver A z w)
    (hz : cycleOver A z) : cycleOver A w := by
  intro k hk
  obtain rfl : k = 1 := by omega
  obtain ⟨b, u, rfl⟩ := h
  obtain ⟨v, hv⟩ := hz 1 rfl
  refine ⟨v + (CQ _).d 2 1 u, ?_⟩
  rw [map_add, map_add, hv, ChartExc.d_d_apply, add_zero, ChartExc.oc_d, ChartExc.oc_add]

theorem sameOver_iff_puncBdry (x : X) (z w : (CQ X).X 2) :
    sameOver {x} z w ↔ w - z ∈ VFC.puncBdry x 2 := by
  constructor
  · rintro ⟨b, u, h⟩
    exact ⟨b, u, by rw [h]; abel⟩
  · rintro ⟨b, u, h⟩
    exact ⟨b, u, by rw [sub_eq_iff_eq_add] at h; rw [h]; abel⟩

/-- Any two admissible chart simplices represent the same relative class at the centre. -/
theorem same_simplex (φ : PartialHomeomorph (Rn 2) X) {x : X} (h0 : 0 ∈ φ.source)
    (hx : φ 0 = x) {ε ε' : ℝ} (hε : 0 < ε) (hε' : 0 < ε') (σ σ' : C(DeltaQ 2, X))
    (hσ : ∀ u : DeltaQ 2, barySimplex ε u ∈ φ.source ∧ σ u = φ (barySimplex ε u))
    (hσ' : ∀ u : DeltaQ 2, barySimplex ε' u ∈ φ.source ∧ σ' u = φ (barySimplex ε' u))
    (a : ℚ) : sameOver {x} (simplexChain σ a) (simplexChain σ' a) := by
  rw [sameOver_iff_puncBdry]
  rcases le_total ε ε' with h | h
  · exact VFC.sigma_congr φ h0 hx hε h (fun u => (hσ' u).1) a σ σ' (fun u => (hσ u).2)
      (fun u => (hσ' u).2)
  · have := (VFC.puncBdry x 2).neg_mem (VFC.sigma_congr φ h0 hx hε' h (fun u => (hσ u).1) a σ' σ
      (fun u => (hσ' u).2) (fun u => (hσ u).2))
    rw [neg_sub] at this
    exact this

theorem atPoint_iff (φ : PartialHomeomorph (Rn 2) X) {x : X} (h0 : 0 ∈ φ.source)
    (hx : φ 0 = x) {ε : ℝ} (hε : 0 < ε) (σ : C(DeltaQ 2, X))
    (hσ : ∀ u : DeltaQ 2, barySimplex ε u ∈ φ.source ∧ σ u = φ (barySimplex ε u))
    (z : (CQ X).X 2) (a : ℚ) :
    atPoint z x φ a ↔ sameOver {x} (a • simplexChain σ 1) z := by
  have e := sameOver_equiv_rel (X := X) (q := 2) {x}
  rw [← chain_eq_smul]
  constructor
  · rintro ⟨ε', hε', τ, hτ, b, u, h⟩
    have h1 : sameOver {x} (simplexChain τ a) z := ⟨b, u, h⟩
    exact e.trans (same_simplex φ h0 hx hε hε' σ τ hσ hτ a) h1
  · rintro ⟨b, u, h⟩
    exact ⟨ε, hε, σ, hσ, b, u, h⟩

theorem continuous_bary (ε : ℝ) : Continuous fun u : DeltaQ 2 => (barySimplex ε u : Rn 2) := by
  refine (PiLp.continuous_equiv_symm 2 (fun _ : Fin 2 => ℝ)).comp (continuous_pi fun i => ?_)
  refine continuous_const.mul (Continuous.sub ?_ continuous_const)
  exact NNReal.continuous_coe.comp ((continuous_apply i.succ).comp continuous_subtype_val)

theorem exists_small (φ : PartialHomeomorph (Rn 2) X) (h0 : 0 ∈ φ.source) :
    ∃ ε : ℝ, 0 < ε ∧ ∀ u : DeltaQ 2, barySimplex ε u ∈ φ.source := by
  obtain ⟨r, hr, hb⟩ := Metric.isOpen_iff.1 φ.open_source 0 h0
  refine ⟨r / 4, by positivity, fun u => hb ?_⟩
  rw [mem_ball_zero_iff]
  have h1 : (barySimplex (r / 4) u : Rn 2) = (r / 4) • (barySimplex 1 u : Rn 2) := by
    ext i
    change r / 4 * _ = r / 4 * (1 * _)
    rw [one_mul]
  have h2 : ‖(barySimplex 1 u : Rn 2)‖ ≤ 2 := by
    have h3 : ∀ i : Fin 2, ‖(barySimplex 1 u : Rn 2) i‖ ≤ 1 := by
      intro i
      have hs : ∑ j, u.1 j = 1 := u.2
      have hle : u.1 i.succ ≤ 1 := by
        rw [← hs]
        exact Finset.single_le_sum (f := fun j => u.1 j) (fun j _ => zero_le _)
          (Finset.mem_univ _)
      have hle' : ((u.1 i.succ : NNReal) : ℝ) ≤ 1 := by exact_mod_cast hle
      have hnn : (0 : ℝ) ≤ ((u.1 i.succ : NNReal) : ℝ) := NNReal.coe_nonneg _
      change ‖(1 : ℝ) * (((u.1 i.succ : NNReal) : ℝ) - 1 / (((2 : ℕ) : ℝ) + 1))‖ ≤ 1
      rw [one_mul, Real.norm_eq_abs, abs_le]
      constructor <;> norm_num <;> linarith
    rw [EuclideanSpace.norm_eq]
    refine (Real.sqrt_le_left (by norm_num)).2 ?_
    rw [Fin.sum_univ_two]
    have h30 := h3 0
    have h31 := h3 1
    nlinarith [norm_nonneg ((barySimplex 1 u : Rn 2) 0),
      norm_nonneg ((barySimplex 1 u : Rn 2) 1)]
  rw [h1, norm_smul, Real.norm_of_nonneg (by positivity)]
  nlinarith

end ChartRank

open ChartRank

set_option maxHeartbeats 1600000 in
/-- Relative rank one at the centre of an arbitrary chart, given the planar computation. -/
theorem surface_point_rank_from_plane :
    (VFC.cycleOver {0} rankReferenceChain ∧
      ∀ z : (VFC.CQ (VFC.Rn 2)).X 2, VFC.cycleOver {0} z →
        ∃! a : ℚ, VFC.sameOver {0} (a • rankReferenceChain) z) →
    ∀ (M : Type) [TopologicalSpace M] [T2Space M] [SecondCountableTopology M] [ChartedSpace ℂ M]
      [IsManifold 𝓘(ℂ, ℂ) ω M],
      ∀ (x : M) (φ : PartialHomeomorph (VFC.Rn 2) M),
        0 ∈ φ.source → φ 0 = x →
        (∀ z : (VFC.CQ M).X 2, VFC.cycleOver {x} z →
          ∃! a : ℚ, VFC.atPoint z x φ a) ∧
        (∀ (z w : (VFC.CQ M).X 2) (a : ℚ), VFC.atPoint z x φ a →
          (VFC.atPoint w x φ a ↔ VFC.sameOver {x} z w)) ∧
        (∀ (z : (VFC.CQ M).X 2) (a : ℚ), VFC.atPoint z x φ a → VFC.cycleOver {x} z) ∧
        (∀ z : (VFC.CQ M).X 2, VFC.atPoint z x φ 1 →
          ∀ w : (VFC.CQ M).X 2, VFC.cycleOver {x} w →
          ∃! a : ℚ, VFC.sameOver {x} (a • z) w) := by
  rintro ⟨hcyc₀, hplane⟩ M _ _ _ _ _ x φ h0 hx
  obtain ⟨ε, hε, hsrc⟩ := exists_small φ h0
  let s : C(DeltaQ 2, ↥φ.source) :=
    ⟨fun u => ⟨barySimplex ε u, hsrc u⟩, (continuous_bary ε).subtype_mk _⟩
  let f : C(↥φ.source, M) :=
    ⟨fun v => φ v.1, φ.continuousOn.comp_continuous continuous_subtype_val (fun v => v.2)⟩
  have hf : Topology.IsOpenEmbedding f :=
    φ.open_target.isOpenEmbedding_subtypeVal.comp φ.toHomeomorphSourceTarget.isOpenEmbedding
  let j : C(↥φ.source, VFC.Rn 2) := ⟨Subtype.val, continuous_subtype_val⟩
  have hj : Topology.IsOpenEmbedding j := φ.open_source.isOpenEmbedding_subtypeVal
  let p : ↥φ.source := ⟨0, h0⟩
  have hfp : f p = x := hx
  have hjp : j p = 0 := rfl
  obtain ⟨S, hS⟩ : ∃ S : (CQ ↥φ.source).X 2, S = simplexChain s 1 := ⟨_, rfl⟩
  have hfS : onChains 2 f S = simplexChain (f.comp s) 1 := by
    rw [hS]
    exact VFC.onChains_single 2 _ _ _
  have hjS : onChains 2 j S = simplexChain (j.comp s) 1 := by
    rw [hS]
    exact VFC.onChains_single 2 _ _ _
  have hσ : ∀ u : DeltaQ 2, barySimplex ε u ∈ φ.source ∧ f.comp s u = φ (barySimplex ε u) :=
    fun u => ⟨hsrc u, rfl⟩
  have e := sameOver_equiv_rel (X := M) (q := 2) {x}
  have e0 := sameOver_equiv_rel (X := VFC.Rn 2) (q := 2) {0}
  have href : sameOver {(0 : VFC.Rn 2)} rankReferenceChain (onChains 2 j S) := by
    rw [hjS]
    exact same_simplex (PartialHomeomorph.refl (VFC.Rn 2)) (x := (0 : VFC.Rn 2))
      (Set.mem_univ _) rfl one_pos hε rankReferenceTriangle (j.comp s)
      (fun u => ⟨Set.mem_univ _, rfl⟩) (fun u => ⟨Set.mem_univ _, rfl⟩) 1
  have hpt : j ⁻¹' {(0 : VFC.Rn 2)} = {p} := by
    ext y
    simp only [Set.mem_preimage, Set.mem_singleton_iff]
    rw [← hjp]
    exact hj.isEmbedding.injective.eq_iff
  have hpt' : f ⁻¹' {x} = {p} := by
    ext y
    simp only [Set.mem_preimage, Set.mem_singleton_iff]
    rw [← hfp]
    exact hf.isEmbedding.injective.eq_iff
  have hcR : cycleOver {x} (simplexChain (f.comp s) 1 : (CQ M).X 2) := by
    have h1 : cycleOver {(0 : VFC.Rn 2)} (onChains 2 j S) := cycleOver_of_sameOver href hcyc₀
    have h2 := (ChartExc.cycleOver_map_iff hj.isEmbedding.injective _ S).1 h1
    rw [hpt, ← hpt'] at h2
    have h3 := (ChartExc.cycleOver_map_iff hf.isEmbedding.injective {x} S).2 h2
    rwa [hfS] at h3
  have hrank : ∀ z : (CQ M).X 2, cycleOver {x} z →
      ∃! a : ℚ, sameOver {x} (a • simplexChain (f.comp s) 1) z := by
    intro z hz
    obtain ⟨z', hz', hzs⟩ := ChartExc.excise hf (B := {x}) (N := {x}) isClosed_singleton
      (Set.singleton_subset_iff.2 ⟨p, hfp⟩) subset_rfl z hz
    have hjz : cycleOver {(0 : VFC.Rn 2)} (onChains 2 j z') := by
      refine (ChartExc.cycleOver_map_iff hj.isEmbedding.injective _ z').2 ?_
      rw [hpt, ← hpt']
      exact hz'
    have key : ∀ a : ℚ, sameOver {x} (a • simplexChain (f.comp s) 1) z ↔
        sameOver {(0 : VFC.Rn 2)} (a • rankReferenceChain) (onChains 2 j z') := by
      intro a
      have h1 : sameOver {x} (a • simplexChain (f.comp s) 1) (onChains 2 f z') ↔
          sameOver {p} (a • S) z' := by
        have := ChartExc.sameOver_pt_iff hf p (a • S) z'
        rw [chains_smul, hfS, hfp] at this
        exact this
      have h2 : sameOver {(0 : VFC.Rn 2)} (a • onChains 2 j S) (onChains 2 j z') ↔
          sameOver {p} (a • S) z' := by
        have := ChartExc.sameOver_pt_iff hj p (a • S) z'
        rw [chains_smul, hjp] at this
        exact this
      have h4 := sameOver_smul a href
      constructor
      · intro h
        exact e0.trans h4 (h2.2 (h1.1 (e.trans h (e.symm hzs))))
      · intro h
        exact e.trans (h1.2 (h2.1 (e0.trans (e0.symm h4) h))) hzs
    obtain ⟨a, ha, hu⟩ := hplane _ hjz
    exact ⟨a, (key a).2 ha, fun b hb => hu b ((key b).1 hb)⟩
  have hat : ∀ (z : (CQ M).X 2) (a : ℚ),
      atPoint z x φ a ↔ sameOver {x} (a • simplexChain (f.comp s) 1) z :=
    fun z a => atPoint_iff φ h0 hx hε (f.comp s) hσ z a
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro z hz
    obtain ⟨a, ha, hu⟩ := hrank z hz
    exact ⟨a, (hat z a).2 ha, fun b hb => hu b ((hat z b).1 hb)⟩
  · intro z w a hz
    rw [hat] at hz ⊢
    exact ⟨fun h => e.trans (e.symm hz) h, fun h => e.trans hz h⟩
  · intro z a hz
    exact cycleOver_of_sameOver ((hat z a).1 hz) (cycleOver_smul a hcR)
  · intro z hz w hw
    have h1 := (hat z 1).1 hz
    rw [one_smul] at h1
    have key : ∀ a : ℚ, sameOver {x} (a • z) w ↔
        sameOver {x} (a • simplexChain (f.comp s) 1) w := by
      intro a
      have h2 := sameOver_smul a h1
      exact ⟨fun h => e.trans h2 h, fun h => e.trans (e.symm h2) h⟩
    obtain ⟨a, ha, hu⟩ := hrank w hw
    exact ⟨a, (key a).2 ha, fun b hb => hu b ((key b).1 hb)⟩

end ImplicitAtlas.Impl.Homology.SurfaceTop
