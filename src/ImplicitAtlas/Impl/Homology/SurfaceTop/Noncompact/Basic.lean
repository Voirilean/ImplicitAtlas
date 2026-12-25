import Mathlib
import VirtualFundamentalClass.Specs.SingularHomology
import VirtualFundamentalClass.Specs.RelativeOrientation
import VirtualFundamentalClass.Impl.Homology.RelativeRestrictions
import VirtualFundamentalClass.Impl.Homology.SimplexConeContinuous
import ImplicitAtlas.Impl.Homology.MayerVietoris.Basic
import ImplicitAtlas.Impl.Homology.SurfaceTop.RelativeGeometry.Basic

/-!
# The second homology of a connected non-compact Riemann surface vanishes

Hatcher, *Algebraic Topology*, Proposition 3.29, at the level of singular chains.  A cycle `z`
is supported on a compact set `K`.  Its germ vanishes far away, hence everywhere, so that on the
compact closure of a neighbourhood `U` of `K` we have `z = ∂b + u` with `u` supported off the
closure.  Then `b` is a relative cycle for the frontier of `U`, and can be replaced by a chain
supported in the disjoint union of `U` and the exterior.  The part supported in `U` has boundary
`z`.
-/

noncomputable section
open scoped Manifold ContDiff Topology
open Set VFC

namespace ImplicitAtlas.Impl.Homology.SurfaceTop

open ImplicitAtlas.Impl.Homology.MayerVietoris

variable {X : Type} [TopologicalSpace X] {q : ℕ}

/-- All singular simplices of a chain lie in `S`. -/
def SimplexIn (S : Set X) (z : (CQ X).X q) : Prop :=
  ∀ σ ∈ (show C(DeltaQ q, X) →₀ ℚ from z).support, ∀ t, σ t ∈ S

theorem simplexIn_of_chainIn {S : Set X} {z : (CQ X).X q} (h : chainIn S z) : SimplexIn S z := by
  classical
  obtain ⟨u, rfl⟩ := h
  intro σ hσ t
  have h' : (show C(DeltaQ q, X) →₀ ℚ from onChains q (incl S) u) =
      Finsupp.mapDomain (fun τ : C(DeltaQ q, S) => (incl S).comp τ)
        (show C(DeltaQ q, S) →₀ ℚ from u) := onChains_eq q _ _
  have hσ' : σ ∈ (Finsupp.mapDomain (fun τ : C(DeltaQ q, S) => (incl S).comp τ)
      (show C(DeltaQ q, S) →₀ ℚ from u)).support := by
    rw [← h']
    exact hσ
  obtain ⟨τ, -, rfl⟩ := Finset.mem_image.1 (Finsupp.mapDomain_support hσ')
  exact (τ t).2

theorem chainIn_of_simplexIn {S : Set X} {z : (CQ X).X q} (h : SimplexIn S z) : chainIn S z := by
  let z' : C(DeltaQ q, X) →₀ ℚ := z
  let F : C(DeltaQ q, S) → C(DeltaQ q, X) := fun τ => (incl S).comp τ
  have hF : Function.Injective F := comp_incl_injective S q
  have hsupp : (z'.support : Set C(DeltaQ q, X)) ⊆ Set.range F := by
    intro σ hσ
    exact ⟨⟨fun t => ⟨σ t, h σ hσ t⟩, σ.continuous.subtype_mk _⟩, by ext t; rfl⟩
  let u : C(DeltaQ q, S) →₀ ℚ := Finsupp.comapDomain F z' hF.injOn
  have e : onChains q (incl S) u = z := by
    rw [onChains_eq]
    exact Finsupp.mapDomain_comapDomain F hF z' hsupp
  exact ⟨u, e.symm⟩

theorem chainIn_zero (S : Set X) : chainIn S (0 : (CQ X).X q) :=
  ⟨0, by unfold onChains; exact (map_zero _).symm⟩

theorem chainIn_mono {S T : Set X} (hST : S ⊆ T) {z : (CQ X).X q} (h : chainIn S z) :
    chainIn T z :=
  chainIn_of_simplexIn fun σ hσ t => hST (simplexIn_of_chainIn h σ hσ t)

theorem chainIn_sub {S : Set X} {a b : (CQ X).X q} (ha : chainIn S a) (hb : chainIn S b) :
    chainIn S (a - b) := by
  obtain ⟨u, rfl⟩ := ha
  obtain ⟨v, rfl⟩ := hb
  exact ⟨u - v, (onChains_sub q _ u v).symm⟩

theorem chainIn_d {S : Set X} {i j : ℕ} {z : (CQ X).X i} (h : chainIn S z) :
    chainIn S ((CQ X).d i j z) := by
  obtain ⟨u, rfl⟩ := h
  exact ⟨(CQ S).d i j u, d_onChains _ i j u⟩

theorem eq_zero_of_chainIn_disjoint {S T : Set X} (h : Disjoint S T) {z : (CQ X).X q}
    (hS : chainIn S z) (hT : chainIn T z) : z = 0 := by
  have h1 := simplexIn_of_chainIn hS
  have h2 := simplexIn_of_chainIn hT
  have : (show C(DeltaQ q, X) →₀ ℚ from z).support = ∅ := by
    rw [Finset.eq_empty_iff_forall_not_mem]
    intro σ hσ
    obtain ⟨t⟩ := (inferInstance : Nonempty (DeltaQ q))
    exact Set.disjoint_left.1 h (h1 σ hσ t) (h2 σ hσ t)
  exact Finsupp.support_eq_empty.1 this

/-- A chain supported in the union of two disjoint open sets splits. -/
theorem exists_split {S T : Set X} (hS : IsOpen S) (hT : IsOpen T) (h : Disjoint S T)
    {z : (CQ X).X q} (hz : chainIn (S ∪ T) z) :
    ∃ a b : (CQ X).X q, chainIn S a ∧ chainIn T b ∧ z = a + b := by
  classical
  let z' : C(DeltaQ q, X) →₀ ℚ := z
  let P : C(DeltaQ q, X) → Prop := fun σ => ∀ t, σ t ∈ S
  let a : (CQ X).X q := z'.filter P
  let b : (CQ X).X q := z'.filter (fun σ => ¬ P σ)
  refine ⟨a, b, chainIn_of_simplexIn ?_, chainIn_of_simplexIn ?_,
    (Finsupp.filter_pos_add_filter_neg z' P).symm⟩
  · intro σ hσ
    change σ ∈ (z'.filter P).support at hσ
    rw [Finsupp.support_filter, Finset.mem_filter] at hσ
    exact hσ.2
  · intro σ hσ t
    change σ ∈ (z'.filter (fun σ => ¬ P σ)).support at hσ
    rw [Finsupp.support_filter, Finset.mem_filter] at hσ
    have hu := simplexIn_of_chainIn hz σ hσ.1
    have hpre : IsPreconnected (range σ) := isPreconnected_range σ.continuous
    have hsub : range σ ⊆ S ∪ T := by
      rintro _ ⟨s, rfl⟩
      exact hu s
    rcases hpre.subset_or_subset hS hT h hsub with h' | h'
    · exact absurd (fun s => h' ⟨s, rfl⟩) hσ.2
    · exact h' ⟨t, rfl⟩

theorem connected_noncompact_surface_H2 :
    ∀ (M : Type) [TopologicalSpace M] [T2Space M] [SecondCountableTopology M] [ChartedSpace ℂ M]
      [IsManifold 𝓘(ℂ, ℂ) ω M] [ConnectedSpace M],
    ¬ IsCompact (Set.univ : Set M) → Subsingleton (VFC.HQ 2 M) := by
  intro M _ _ _ _ _ _ hnc
  suffices h : ∀ c : HQ 2 M, c = 0 from ⟨fun a b => (h a).trans (h b).symm⟩
  intro c
  obtain ⟨z, hz, rfl⟩ := cls_surj c
  rw [cls_eq_zero_iff]
  have : ∀ n, CompactSpace (DeltaQ n) := VFC.BaryCone.delta_compactSpace
  -- the compact support of the cycle and a relatively compact neighbourhood
  set K : Set M := ⋃ σ ∈ (show C(DeltaQ 2, M) →₀ ℚ from z).support, range σ with hKdef
  have hK : IsCompact K :=
    Finset.isCompact_biUnion _ fun σ _ => isCompact_range σ.continuous
  have : LocallyCompactSpace M := ChartedSpace.locallyCompactSpace ℂ M
  obtain ⟨U, hU, hKU, hUc⟩ := exists_isOpen_superset_and_isCompact_closure hK
  have hne : closure U ≠ univ := fun h => hnc (h ▸ hUc)
  obtain ⟨x, hx⟩ := (ne_univ_iff_exists_not_mem _).1 hne
  have hzK : SimplexIn K z := fun σ hσ t => mem_biUnion hσ ⟨t, rfl⟩
  have hzU : chainIn U z := chainIn_of_simplexIn fun σ hσ t => hKU (hzK σ hσ t)
  have hcyc : ∀ A : Set M, cycleOver A z := by
    intro A k hk
    obtain rfl : k = 1 := by omega
    change chainIn Aᶜ ((CQ M).d 2 1 z)
    rw [show (CQ M).d 2 1 z = 0 from hz]
    exact chainIn_zero _
  have hcyc0 : ∀ A : Set M, cycleOver A (0 : (CQ M).X 2) := by
    intro A k _
    change chainIn Aᶜ ((CQ M).d 2 k 0)
    rw [map_zero]
    exact chainIn_zero _
  -- the germ of the cycle vanishes everywhere
  have hx0 : sameOver {x} 0 z := by
    obtain ⟨u, hu⟩ : chainIn ({x}ᶜ : Set M) z :=
      chainIn_of_simplexIn fun σ hσ t (h : σ t = x) =>
        hx (subset_closure (hKU (h ▸ hzK σ hσ t)))
    refine ⟨0, u, ?_⟩
    rw [map_zero, zero_add, zero_add]
    exact hu
  have hgeom := surface_relative_geometry M
  have hpt : ∀ y : M, sameOver {y} 0 z :=
    hgeom.2 inferInstance 0 z (hcyc0 _) (hcyc _) x hx0
  have hcl : sameOver (closure U) 0 z := by
    have hF : germSection (closure U) (fun (y : M) (w : (CQ M).X 2) => sameOver {y} 0 w) := by
      refine ⟨fun y _ a b ha => ?_, fun y _ => ?_⟩
      · have e := sameOver_equiv_rel (X := M) (q := 2) {y}
        exact ⟨fun hb => e.trans (e.symm ha) hb, fun hab => e.trans ha hab⟩
      · exact ⟨univ, 0, isOpen_univ, mem_univ _, hcyc0 _,
          fun y' _ _ => (sameOver_equiv_rel (X := M) (q := 2) {y'}).refl 0⟩
    obtain ⟨z₀, -, -, huniq⟩ := (hgeom.1 _ hUc).2 _ hF
    have e := sameOver_equiv_rel (X := M) (q := 2) (closure U)
    exact e.trans (e.symm (huniq 0 (hcyc0 _)
      (fun y _ => (sameOver_equiv_rel (X := M) (q := 2) {y}).refl 0)))
      (huniq z (hcyc _) (fun y _ => hpt y))
  obtain ⟨b, u, hbu⟩ := hcl
  obtain ⟨uz, huV', hbu'⟩ : ∃ uz : (CQ M).X 2,
      chainIn (closure U)ᶜ uz ∧ (CQ M).d 3 2 b + uz = z :=
    ⟨_, ⟨u, rfl⟩, by
      rw [zero_add] at hbu
      exact hbu.symm⟩
  set V : Set M := (closure U)ᶜ with hVdef
  have huV : chainIn V uz := huV'
  have hdb : (CQ M).d 3 2 b = z - uz := eq_sub_of_add_eq hbu'
  -- the chain `b` is a relative cycle for the frontier
  set F : Set M := closure U \ U with hFdef
  have hF : IsCompact F := hUc.diff hU
  have hFc : Fᶜ = U ∪ V := by
    ext y
    simp only [hFdef, hVdef, mem_compl_iff, mem_diff, mem_union, not_and, not_not]
    constructor
    · intro h
      by_cases hy : y ∈ closure U
      · exact Or.inl (h hy)
      · exact Or.inr hy
    · rintro (h | h) hc
      · exact h
      · exact absurd hc h
  have hbF : cycleOver F b := by
    intro k hk
    obtain rfl : k = 2 := by omega
    change chainIn Fᶜ ((CQ M).d 3 2 b)
    rw [hdb, hFc]
    exact chainIn_sub (chainIn_mono subset_union_left hzU)
      (chainIn_mono subset_union_right huV)
  obtain ⟨c, w, hcw⟩ := (hgeom.1 F hF).1 3 (by omega) b hbF
  set w' : (CQ M).X 3 := onChains 3 (incl Fᶜ) w with hw'def
  have hw' : chainIn (U ∪ V) w' := hFc ▸ ⟨w, rfl⟩
  have hdw : (CQ M).d 3 2 w' = (CQ M).d 3 2 b := by
    have hcw' : b = 0 + (CQ M).d 4 3 c + w' := hcw
    rw [hcw', map_add, map_add, map_zero, d_d, zero_add, zero_add]
  have hdisj : Disjoint U V := disjoint_compl_right.mono_left subset_closure
  obtain ⟨a, v, ha, hv, hav⟩ := exists_split hU isClosed_closure.isOpen_compl hdisj hw'
  have h1 : z - (CQ M).d 3 2 a = uz + (CQ M).d 3 2 v := by
    have h2 : (CQ M).d 3 2 a + (CQ M).d 3 2 v = z - uz := by
      rw [← map_add, ← hav, hdw, hdb]
    rw [eq_sub_iff_add_eq] at h2
    rw [sub_eq_iff_eq_add, ← h2]
    abel
  have h0 : z - (CQ M).d 3 2 a = 0 := by
    refine eq_zero_of_chainIn_disjoint hdisj (chainIn_sub hzU (chainIn_d ha)) ?_
    rw [h1]
    exact chainIn_add V huV (chainIn_d hv)
  exact ⟨a, (sub_eq_zero.1 h0).symm⟩

end ImplicitAtlas.Impl.Homology.SurfaceTop
