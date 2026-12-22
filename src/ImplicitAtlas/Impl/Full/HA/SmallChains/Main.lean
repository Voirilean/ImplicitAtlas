import ImplicitAtlas.Impl.Full.HA.SmallChains.Mesh

/-! # The small simplices theorem (Hatcher, Proposition 2.21)

For an open cover, a chain whose boundary is small is a small chain plus a boundary.
-/
open CategoryTheory TopCat AlgebraicTopology
noncomputable section
namespace ImplicitAtlas.Full.HA
namespace SmallChains
set_option maxHeartbeats 2000000
set_option synthInstance.maxHeartbeats 1000000

variable (R : Type) [CommRing R] {X : Type} [TopologicalSpace X]

/-- The homotopy between `S ^ N` and the identity. -/
def Tsum (N q : ℕ) (z : singularChain R X q) : singularChain R X (q+1) :=
  ∑ i ∈ Finset.range N, Top R X q ((Sop R X q ^ i) z)

theorem bd_Sop_pow (n i : ℕ) (z : singularChain R X (n+1)) :
    bd R n ((Sop R X (n+1) ^ i) z) = (Sop R X n ^ i) (bd R n z) := by
  induction i with
  | zero => simp only [pow_zero, LinearMap.one_apply]
  | succ i ih =>
    rw [pow_succ', pow_succ', LinearMap.mul_apply, LinearMap.mul_apply, Sop_comm, ih]

theorem Tsum_telescope (N n : ℕ) (c : singularChain R X (n+1)) :
    bd R (n+1) (Tsum R N (n+1) c) + Tsum R N n (bd R n c) = (Sop R X (n+1) ^ N) c - c := by
  induction N with
  | zero => simp [Tsum]
  | succ N ih =>
    have h := homotopy R n X ((Sop R X (n+1) ^ N) c)
    rw [bd_Sop_pow] at h
    have hs : (Sop R X (n+1) ^ (N+1)) c = Sop R X (n+1) ((Sop R X (n+1) ^ N) c) := by
      rw [pow_succ', LinearMap.mul_apply]
    have e1 : Tsum R (N+1) (n+1) c =
        Tsum R N (n+1) c + Top R X (n+1) ((Sop R X (n+1) ^ N) c) := by
      unfold Tsum; rw [Finset.sum_range_succ]
    have e2 : Tsum R (N+1) n (bd R n c) =
        Tsum R N n (bd R n c) + Top R X n ((Sop R X n ^ N) (bd R n c)) := by
      unfold Tsum; rw [Finset.sum_range_succ]
    rw [e1, e2, map_add, add_add_add_comm, ih, h, hs]
    abel

end SmallChains

open SmallChains

set_option maxHeartbeats 2000000 in
/-- Small simplices theorem with coefficients in any commutative ring. -/
theorem smallSimplices_boundary :
  ∀ (R : Type) [CommRing R] (X : Type) [TopologicalSpace X] (κ : Type) (U : κ → Set X)
    (_ : ∀ k, IsOpen (U k)) (_ : ∀ x : X, ∃ k, x ∈ U k) (n : ℕ)
    (c : singularChain R X (n+1)),
    (((singularFunctor R).obj (TopCat.of X)).d (n+1) n).hom' c ∈
      Submodule.span R {y : singularChain R X n | ∃ σ : C(stdSimplex n, X),
        (∃ k, Set.range σ ⊆ U k) ∧ y = Finsupp.single σ (1 : R)} →
    ∃ s ∈ Submodule.span R {y : singularChain R X (n+1) | ∃ σ : C(stdSimplex (n+1), X),
        (∃ k, Set.range σ ⊆ U k) ∧ y = Finsupp.single σ (1 : R)},
      ∃ b : singularChain R X (n+2),
        c = s + (((singularFunctor R).obj (TopCat.of X)).d (n+2) (n+1)).hom' b := by
  intro R _ X _ κ U hU hcov n c hc
  have hc' : bd R n c ∈ Sm R U n := hc
  obtain ⟨N, hN⟩ := exists_pow_small R U hU hcov (n+1) c
  have hs : (Sop R X (n+1) ^ N) c - Tsum R N n (bd R n c) ∈ Sm R U (n+1) :=
    sub_mem (hN N le_rfl) (Submodule.sum_mem _ fun i _ =>
      Top_mem_Sm R U n _ (Sop_pow_mem_Sm R U n _ hc' i))
  refine ⟨_, hs, -Tsum R N (n+1) c, ?_⟩
  show c = _ + bd R (n+1) (-Tsum R N (n+1) c)
  have h : bd R (n+1) (Tsum R N (n+1) c) =
      ((Sop R X (n+1) ^ N) c - c) - Tsum R N n (bd R n c) :=
    eq_sub_of_add_eq (Tsum_telescope R N n c)
  rw [map_neg, h]
  abel

end ImplicitAtlas.Full.HA
end
