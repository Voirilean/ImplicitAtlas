import ImplicitAtlas.Impl.Full.HA.ReliefConvention.KSheaf.Model

/-!
# Relative vanishing on manifolds with boundary and tame boundary submanifolds

Both `M` and `N` are locally homeomorphic to open subsets of convex subsets of `ℝⁿ`,
so `H_j(Y, Y ∖ Z) = 0` for `j > 2n` and every closed `Z`.
-/

noncomputable section
set_option linter.unusedSectionVars false

open CategoryTheory
open ImplicitAtlas.Full.HA ImplicitAtlas.Full.HA.SmallChains
open ImplicitAtlas.Full.HA.Impl.LocalExcision
open scoped Topology

namespace ImplicitAtlas.Impl.Full.HA.ReliefConvention.KSheafAux

variable (R : Type) [CommRing R]

/-- Every point has an open neighbourhood homeomorphic to an open subset of a convex
subset of `ℝⁿ`. -/
def Charted (n : ℕ) (Y : Type) [TopologicalSpace Y] : Prop :=
  ∀ y : Y, ∃ W : Set Y, IsOpen W ∧ y ∈ W ∧ ∃ P : Set (Eu n), Convex ℝ P ∧
    ∃ O : Set ↥P, IsOpen O ∧ Nonempty (↥W ≃ₜ ↥O)

theorem van_closed {n : ℕ} [NeZero n] {Y : Type} [TopologicalSpace Y] [T2Space Y]
    [LocallyCompactSpace Y] (h : Charted n Y) (Z : Set Y) (hZ : IsClosed Z) :
    Van R (2*n) Z := by
  refine van_closed_of_compact R (van_compact_of_local R fun y => ?_) Z hZ
  obtain ⟨W, hW, hyW, P, hP, O, hO, ⟨φ⟩⟩ := h y
  obtain ⟨L, hL, hyL, hLW⟩ := exists_compact_subset hW hyW
  refine ⟨L, hL, mem_interior_iff_mem_nhds.1 hyL, fun K hKL hK => ?_⟩
  have hKW : K ⊆ W := hKL.trans hLW
  refine van_of_open R hW hK.isClosed hKW ?_
  have hK1 : IsCompact (Subtype.val ⁻¹' K : Set ↥W) := by
    rw [Subtype.isCompact_iff, Subtype.image_preimage_coe, Set.inter_eq_right.2 hKW]
    exact hK
  have hK2 : IsCompact (φ '' (Subtype.val ⁻¹' K)) := hK1.image φ.continuous
  have hK3 : IsCompact (Subtype.val '' (φ '' (Subtype.val ⁻¹' K)) : Set ↥P) :=
    hK2.image continuous_subtype_val
  have h4 := van_restrict R hO hK3.isClosed (Subtype.coe_image_subset _ _)
    (van_model_compact R P hP _ hK3)
  rw [Set.preimage_image_eq _ Subtype.val_injective] at h4
  have h5 := van_preimage R φ _ h4
  rwa [φ.injective.preimage_image] at h5

theorem charted_manifold (n : ℕ) [NeZero n] (M : Type) [TopologicalSpace M]
    [ChartedSpace (EuclideanHalfSpace n) M] : Charted n M := by
  intro y
  let e := chartAt (EuclideanHalfSpace n) y
  refine ⟨e.source, e.open_source, mem_chart_source _ y, {x : Eu n | 0 ≤ x 0}, ?_,
    e.target, e.open_target, ⟨e.toHomeomorphSourceTarget⟩⟩
  exact (convex_Ici (0 : ℝ)).linear_preimage
    (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin n)).toLinearMap

theorem charted_tame (n : ℕ) [NeZero n] (M : Type) [TopologicalSpace M]
    [ChartedSpace (EuclideanHalfSpace n) M] (N : Set M)
    (hN : IsTameBoundarySubmanifold n M N) : Charted n ↥N := by
  intro z
  obtain ⟨_, _, hchart⟩ := hN
  obtain ⟨e, _, hze, V, hV, hzV, hVe, S, hS, hmem⟩ := hchart z.1
  have hP : Convex ℝ (Subtype.val '' S : Set (Eu n)) := by
    have h0 : Convex ℝ {x : Eu n | x 0 = 0} :=
      (convex_singleton (0 : ℝ)).linear_preimage
        (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin n)).toLinearMap
    simp only [tameModels, Set.mem_insert_iff, Set.mem_singleton_iff] at hS
    rcases hS with rfl | rfl | rfl
    · rw [Set.image_empty]
      exact convex_empty
    · have h1 : (Subtype.val '' {y : EuclideanHalfSpace n | y.1 0 = 0} : Set (Eu n)) =
          {x : Eu n | x 0 = 0} := by
        ext x
        constructor
        · rintro ⟨y, hy, rfl⟩
          exact hy
        · intro hx
          exact ⟨⟨x, le_of_eq (Eq.symm hx)⟩, hx, rfl⟩
      rw [h1]
      exact h0
    · have h1 : (Subtype.val ''
            {y : EuclideanHalfSpace n | y.1 0 = 0 ∧ ∃ h : 1 < n, 0 ≤ y.1 ⟨1, h⟩} :
            Set (Eu n)) =
          {x : Eu n | x 0 = 0} ∩ {x : Eu n | ∃ h : 1 < n, 0 ≤ x ⟨1, h⟩} := by
        ext x
        constructor
        · rintro ⟨y, hy, rfl⟩
          exact hy
        · intro hx
          exact ⟨⟨x, le_of_eq (Eq.symm hx.1)⟩, hx, rfl⟩
      rw [h1]
      refine h0.inter ?_
      by_cases h : 1 < n
      · have h2 : {x : Eu n | ∃ h : 1 < n, 0 ≤ x ⟨1, h⟩} = {x : Eu n | 0 ≤ x ⟨1, h⟩} := by
          ext x
          exact ⟨fun ⟨_, hx⟩ => hx, fun hx => ⟨h, hx⟩⟩
        rw [h2]
        exact (convex_Ici (0 : ℝ)).linear_preimage
          (EuclideanSpace.proj (𝕜 := ℝ) (⟨1, h⟩ : Fin n)).toLinearMap
      · have h2 : {x : Eu n | ∃ h : 1 < n, 0 ≤ x ⟨1, h⟩} = ∅ := by
          ext x
          exact ⟨fun ⟨h', _⟩ => absurd h' h, fun hx => hx.elim⟩
        rw [h2]
        exact convex_empty
  set P : Set (Eu n) := Subtype.val '' S with hPdef
  have hPH : ∀ p ∈ P, 0 ≤ p 0 := by
    rintro _ ⟨s, _, rfl⟩
    exact s.2
  let j : ↥P → EuclideanHalfSpace n := fun p => ⟨p.1, hPH p.1 p.2⟩
  have hj : Continuous j := Continuous.subtype_mk continuous_subtype_val _
  have hjS : ∀ p : ↥P, j p ∈ S := by
    intro p
    obtain ⟨s, hs, hsp⟩ := p.2
    have h1 : j p = s := Subtype.ext hsp.symm
    rw [h1]
    exact hs
  let O : Set ↥P := j ⁻¹' (e.target ∩ e.symm ⁻¹' V)
  have hO : IsOpen O := (e.isOpen_inter_preimage_symm hV).preimage hj
  refine ⟨Subtype.val ⁻¹' V, hV.preimage continuous_subtype_val, hzV, P, hP, O, hO, ⟨?_⟩⟩
  have hfS : ∀ w : ↥(Subtype.val ⁻¹' V : Set ↥N), e w.1.1 ∈ S :=
    fun w => (hmem _ w.2).1 w.1.2
  have hback : ∀ o : ↥O, e.symm (j o.1) ∈ N := by
    intro o
    refine (hmem _ o.2.2).2 ?_
    rw [e.right_inv o.2.1]
    exact hjS o.1
  refine
    { toFun := fun w => ⟨⟨(e w.1.1).1, ⟨e w.1.1, hfS w, rfl⟩⟩, ?_⟩
      invFun := fun o => ⟨⟨e.symm (j o.1), hback o⟩, o.2.2⟩
      left_inv := fun w => Subtype.ext (Subtype.ext (e.left_inv (hVe w.2)))
      right_inv := fun o => Subtype.ext (Subtype.ext (by
        have h := congrArg Subtype.val (e.right_inv o.2.1)
        exact h))
      continuous_toFun := ?_
      continuous_invFun := ?_ }
  · show e w.1.1 ∈ e.target ∩ e.symm ⁻¹' V
    refine ⟨e.map_source (hVe w.2), ?_⟩
    show e.symm (e w.1.1) ∈ V
    rw [e.left_inv (hVe w.2)]
    exact w.2
  · refine Continuous.subtype_mk (Continuous.subtype_mk ?_ _) _
    exact continuous_subtype_val.comp (e.continuousOn.comp_continuous
      (continuous_subtype_val.comp continuous_subtype_val) fun w => hVe w.2)
  · refine Continuous.subtype_mk (Continuous.subtype_mk ?_ _) _
    exact e.continuousOn_symm.comp_continuous (hj.comp continuous_subtype_val)
      fun o => o.2.1

end ImplicitAtlas.Impl.Full.HA.ReliefConvention.KSheafAux

end
