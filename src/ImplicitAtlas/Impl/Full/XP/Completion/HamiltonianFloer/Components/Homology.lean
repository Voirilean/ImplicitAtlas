import ImplicitAtlas.Impl.Homology.MayerVietoris.Basic
import ImplicitAtlas.Impl.Full.XP.Completion.HamiltonianFloer.Components.Topology

/-!
# Direct-sum rational singular homology decomposition for finite connected components

Constructs the linear equivalence `((c : ConnectedComponents X) → VFC.HQ k (Piece c)) ≃ₗ[ℚ] VFC.HQ k X`
compatible with the component inclusions `VFC.push k (compIncl c)`.
-/

noncomputable section
open scoped Classical Manifold Topology ContDiff
open CategoryTheory TopCat

namespace ImplicitAtlas.Impl.Full.XP.Completion.HamiltonianFloer.Components

section Homology

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {X : Type} [TopologicalSpace X] [ChartedSpace E X] [CompactSpace X]

/-- Direct-sum decomposition of rational singular homology over the finite connected components
of a compact manifold. -/
theorem pieceHomologyEquiv (k : ℕ) :
    haveI : Finite (ConnectedComponents X) := finite_connectedComponents E
    letI : Fintype (ConnectedComponents X) := Fintype.ofFinite (ConnectedComponents X)
    ∃ e : ((c : ConnectedComponents X) → ↥(VFC.HQ k (Piece E c))) ≃ₗ[ℚ] ↥(VFC.HQ k X),
      ∀ c (z : VFC.HQ k (Piece E c)),
        e (Pi.single c z) = VFC.push k (compIncl E c) z := by
  haveI : Finite (ConnectedComponents X) := finite_connectedComponents E
  letI : Fintype (ConnectedComponents X) := Fintype.ofFinite (ConnectedComponents X)
  let Φ : ((c : ConnectedComponents X) → ↥(VFC.HQ k (Piece E c))) →ₗ[ℚ] ↥(VFC.HQ k X) :=
    ∑ c : ConnectedComponents X,
      (((VFC.rationalH k).map (X := TopCat.of (Piece E c)) (Y := TopCat.of X)
        (compIncl E c)).hom).comp (LinearMap.proj c)
  have hΦ : ∀ a, Φ a = ∑ c : ConnectedComponents X, VFC.push k (compIncl E c) (a c) := by
    intro a
    simp only [Φ, LinearMap.coeFn_sum, Finset.sum_apply, LinearMap.comp_apply, LinearMap.proj_apply]
    rfl
  have hbij : Function.Bijective Φ := by
    have hfun : (Φ : ((c : ConnectedComponents X) → ↥(VFC.HQ k (Piece E c))) →
        ↥(VFC.HQ k X)) =
        fun a => ∑ c : ConnectedComponents X, VFC.push k (compIncl E c) (a c) :=
      funext hΦ
    rw [hfun]
    exact ImplicitAtlas.Impl.Homology.MayerVietoris.disjoint_bijective
      (compSet (X := X)) (compSet_isOpen E)
      (compSet_pairwise_disjoint (X := X)) (compSet_iUnion (X := X)) k
  refine ⟨LinearEquiv.ofBijective Φ hbij, ?_⟩
  intro c z
  change Φ (Pi.single c z) = VFC.push k (compIncl E c) z
  rw [hΦ]
  rw [Finset.sum_eq_single c]
  · simp only [Pi.single_eq_same]
  · intro d _ hdc
    rw [Pi.single_eq_of_ne hdc]
    exact map_zero ((VFC.rationalH k).map (X := TopCat.of (Piece E d)) (Y := TopCat.of X)
      (compIncl E d)).hom
  · intro hc
    exact absurd (Finset.mem_univ c) hc

end Homology

end ImplicitAtlas.Impl.Full.XP.Completion.HamiltonianFloer.Components
end
