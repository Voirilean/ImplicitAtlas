import ImplicitAtlas.Specs.Full.SA.NeighborhoodShadow
import ImplicitAtlas.Impl.Full.XP.Completion.SteenrodAndComparison.NeighborhoodShadow.Comparison.Basic
import ImplicitAtlas.Impl.Full.XP.Completion.SteenrodAndComparison.NeighborhoodShadow.Comparison.Triangulation

/-!
# Combinatorial equivalence of finite polyhedra and abstract triangulations

A finite polyhedron in the sense of `ImplicitAtlas.Full.SA.FinitePolyhedron` is a space
homeomorphic to the barycentric realization of a finite simplicial complex on `Fin m`.
Conversely an abstract triangulation `Tri X` has a finite vertex type, which can be
relabeled by `Fintype.equivFin` to put it into the same normal form.

References: Munkres, *Elementary Differential Topology*, §7–§8 (finite simplicial complexes
and barycentric coordinate realizations); Pardon, arXiv:1309.2370, §5.0.
-/

noncomputable section
namespace ImplicitAtlas.Impl.Full.XP.Completion.SteenrodAndComparison.NeighborhoodShadow.Cofinal.TriangFromTube.Combinatorial

open ImplicitAtlas.Full.SA
open ImplicitAtlas.Impl.Full.XP.Completion.SteenrodAndComparison.NeighborhoodShadow.Comparison
open Finset

/-- Reindexing a triangulation by `Fintype.equivFin` gives a finite polyhedron
realization on `Fin m`. -/
theorem finitePolyhedron_of_tri {X : Type} [TopologicalSpace X] (T : Tri X) :
    FinitePolyhedron X := by
  classical
  let m := Fintype.card T.V
  let σ : T.V ≃ Fin m := Fintype.equivFin T.V
  let G : Finset (Finset (Fin m)) := T.F.image fun A => A.map σ.toEmbedding
  let F : Set (Set (Fin m)) := {S | ∃ A ∈ G, (A : Set (Fin m)) = S}
  have hG : ∀ B : Finset (Fin m), B ∈ G ↔ ∃ A ∈ T.F, A.map σ.toEmbedding = B := by
    intro B
    simp [G]
  have hFmem : ∀ B : Finset (Fin m), ((B : Set (Fin m)) ∈ F) ↔ B ∈ G := by
    intro B
    constructor
    · rintro ⟨A, hA, hAB⟩
      have hAB' : A = B := Finset.coe_inj.1 hAB
      rwa [hAB'] at hA
    · intro hB
      exact ⟨B, hB, rfl⟩
  refine ⟨m, F, ?_, ?_⟩
  · intro A hA D hD
    obtain ⟨B, hB, rfl⟩ := hA
    obtain ⟨C, hC, hCB⟩ := (hG B).1 hB
    subst hCB
    let E : Finset (Fin m) := (C.map σ.toEmbedding).filter (fun i => i ∈ D)
    have hEeq : (E : Set (Fin m)) = D := by
      ext i
      change i ∈ E ↔ i ∈ D
      simp only [E, Finset.mem_filter]
      exact ⟨fun h => h.2, fun h => ⟨hD h, h⟩⟩
    have hEsub : E.map σ.symm.toEmbedding ⊆ C := by
      intro v hv
      rw [Finset.mem_map] at hv
      obtain ⟨i, hi, rfl⟩ := hv
      have hi' : i ∈ C.map σ.toEmbedding := (Finset.mem_filter.1 hi).1
      rw [Finset.mem_map] at hi'
      obtain ⟨c, hc, hci⟩ := hi'
      rw [← hci]
      change σ.symm (σ c) ∈ C
      rw [Equiv.symm_apply_apply]
      exact hc
    have hEmap : E = (E.map σ.symm.toEmbedding).map σ.toEmbedding := by
      ext i
      constructor
      · intro hi
        exact Finset.mem_map.2 ⟨σ.symm i, Finset.mem_map.2 ⟨i, hi, rfl⟩,
          Equiv.apply_symm_apply σ i⟩
      · intro hi
        rw [Finset.mem_map] at hi
        obtain ⟨v, hv, rfl⟩ := hi
        rw [Finset.mem_map] at hv
        obtain ⟨j, hj, hjv⟩ := hv
        rw [← hjv]
        change σ (σ.symm j) ∈ E
        rw [Equiv.apply_symm_apply]
        exact hj
    exact ⟨E, (hG E).2 ⟨E.map σ.symm.toEmbedding, T.down C hC _ hEsub, hEmap.symm⟩, hEeq⟩
  · let hcoord : (T.V → ℝ) ≃ₜ (Fin m → ℝ) :=
      (Homeomorph.piCongrLeft (Y := fun _ : T.V => ℝ) σ.symm).symm
    have hsum : ∀ w : T.V → ℝ, ∑ i : Fin m, w (σ.symm i) = ∑ v : T.V, w v :=
      fun w => Equiv.sum_comp σ.symm w
    have hsupp : ∀ w : T.V → ℝ,
        supp (fun i : Fin m => w (σ.symm i)) = (supp w).map σ.toEmbedding := by
      intro w
      ext i
      simp only [mem_supp, Finset.mem_map]
      constructor
      · intro h
        exact ⟨σ.symm i, h, Equiv.apply_symm_apply σ i⟩
      · rintro ⟨v, hv, rfl⟩
        simpa [mem_supp, Equiv.symm_apply_apply] using hv
    have hsuppG : ∀ w : T.V → ℝ,
        supp (fun i : Fin m => w (σ.symm i)) ∈ G ↔ supp w ∈ T.F := by
      intro w
      rw [hsupp w, (hG _)]
      constructor
      · rintro ⟨A, hA, hEq⟩
        have hA' : A = supp w := Finset.map_inj.1 hEq
        rwa [hA'] at hA
      · intro hw
        exact ⟨supp w, hw, rfl⟩
    have hFiff : ∀ w : T.V → ℝ,
        ({i : Fin m | w (σ.symm i) ≠ 0} ∈ F) ↔ supp w ∈ T.F := by
      intro w
      have hset : {i : Fin m | w (σ.symm i) ≠ 0} =
          ((supp (fun i : Fin m => w (σ.symm i)) : Finset (Fin m)) : Set (Fin m)) := by
        ext i
        simp [supp]
      rw [hset, hFmem]
      exact hsuppG w
    have hiff : ∀ w : T.V → ℝ,
        (w ∈ realSet T.F) ↔
          ((∀ i, 0 ≤ w (σ.symm i)) ∧ (∑ i : Fin m, w (σ.symm i)) = 1 ∧
            {i | w (σ.symm i) ≠ 0} ∈ F) := by
      intro w
      change (∀ i, 0 ≤ w i) ∧ (∑ i, w i) = 1 ∧ supp w ∈ T.F ↔ _
      constructor
      · rintro ⟨h1, h2, h3⟩
        exact ⟨fun i => h1 (σ.symm i), by rw [hsum w]; exact h2, (hFiff w).2 h3⟩
      · rintro ⟨h1, h2, h3⟩
        exact ⟨fun v => by simpa using h1 (σ v), by rw [← hsum w]; exact h2, (hFiff w).1 h3⟩
    exact ⟨T.e.trans (Homeomorph.subtype hcoord hiff)⟩

/-- The two models of a finite polyhedron agree up to relabeling of vertices. -/
theorem proved :
    ∀ (X : Type) [TopologicalSpace X], FinitePolyhedron X ↔ Nonempty (Tri X) := by
  intro X _
  exact ⟨fun h => tri_of h, fun ⟨T⟩ => finitePolyhedron_of_tri T⟩

end ImplicitAtlas.Impl.Full.XP.Completion.SteenrodAndComparison.NeighborhoodShadow.Cofinal.TriangFromTube.Combinatorial
