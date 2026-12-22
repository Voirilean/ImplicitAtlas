import Mathlib
import ImplicitAtlas.Specs.Full.EL.NormalizedElliptic

/-!
# The nodal subspace is closed of finite codimension (Pardon, p. 145)

Pardon, arXiv:1309.2370v6, proof of Lemma B.5.2, bottom row of (B.5.8): "`W^{k,2}(C, V)` lies inside
`W^{k,2}(C̃, V)` as a closed subspace of finite codimension".  Here this is proved for the linear
constraints of `continuousNodalSubspace` (EL04N Specs): for *finitely many* bounded point
evaluations (nodes matched in the same fibre, marked points with a tangent subspace) the subspace
is closed (intersection of preimages of closed sets under continuous maps) and of finite codimension
(it is the kernel of a linear map to a finite dimensional space).  No analysis of Sobolev spaces
enters: only the boundedness of the evaluations, which is a hypothesis of the statement.
-/

noncomputable section
namespace ImplicitAtlas.Full.EL

variable {Surf A : Type*} {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- For finitely many nodes and marked points and **bounded** linear point evaluations, the nodal
subspace of continuous sections `W^{k,2}(C, V) ⊆ W^{k,2}(C̃, V)` is a closed subspace of finite
codimension (`NodalSubspaceClosedFiniteCodim`).  The finite codimension is at most
`|I|·rank V + Σ_j codim T_j`: the subspace is the kernel of
`ξ ↦ ((glue_i · ev⁺_i ξ - ev⁻_i ξ)_i, ([ev_{q_j} ξ] ∈ ℝ^ι / T_j)_j)`. -/
theorem nodalSubspaceClosedFiniteCodim {W : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W]
    {S : ChartSystem Surf A} {I J : Type*} [Finite I] [Finite J] (n : I → NodePair S ι)
    (evP evM : I → W →L[ℝ] (ι → ℝ)) (evQ : J → W →L[ℝ] (ι → ℝ)) (T : J → Submodule ℝ (ι → ℝ)) :
    NodalSubspaceClosedFiniteCodim n evP evM evQ T := by
  constructor
  · have h : (continuousNodalSubspace n evP evM evQ T : Set W) =
        (⋂ i, {ξ | Matrix.mulVec (n i).glue (evP i ξ) = evM i ξ}) ∩ ⋂ j, {ξ | evQ j ξ ∈ T j} := by
      ext ξ
      simp only [SetLike.mem_coe, mem_continuousNodalSubspace, Set.mem_inter_iff, Set.mem_iInter,
        Set.mem_setOf_eq]
    rw [h]
    refine IsClosed.inter (isClosed_iInter fun i => ?_) (isClosed_iInter fun j => ?_)
    · exact isClosed_eq ((Matrix.mulVecLin (n i).glue).toContinuousLinearMap.continuous.comp
        (evP i).continuous) (evM i).continuous
    · exact (Submodule.closed_of_finiteDimensional (T j)).preimage (evQ j).continuous
  · let Φ : W →ₗ[ℝ] (I → ι → ℝ) × (∀ j : J, (ι → ℝ) ⧸ T j) :=
      LinearMap.prod
        (LinearMap.pi fun i => (Matrix.mulVecLin (n i).glue).comp (evP i).toLinearMap -
          (evM i).toLinearMap)
        (LinearMap.pi fun j => (T j).mkQ.comp (evQ j).toLinearMap)
    have hker : LinearMap.ker Φ = continuousNodalSubspace n evP evM evQ T := by
      ext ξ
      rw [LinearMap.mem_ker, mem_continuousNodalSubspace]
      have e1 : (Φ ξ).1 = fun i => (n i).glue.mulVec (evP i ξ) - evM i ξ := rfl
      have e2 : (Φ ξ).2 = fun j => (T j).mkQ (evQ j ξ) := rfl
      rw [Prod.ext_iff, e1, e2]
      simp only [Prod.fst_zero, Prod.snd_zero, funext_iff, Pi.zero_apply, sub_eq_zero,
        Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero]
    rw [← hker]
    haveI : FiniteDimensional ℝ (LinearMap.range Φ) := inferInstance
    exact Module.Finite.equiv (LinearMap.quotKerEquivRange Φ).symm

end ImplicitAtlas.Full.EL
end
