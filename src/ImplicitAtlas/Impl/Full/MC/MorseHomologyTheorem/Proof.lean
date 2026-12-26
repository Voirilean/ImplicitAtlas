import ImplicitAtlas.Specs.Full.MC.SmallHamiltonian
import ImplicitAtlas.Specs.Full.MC.MorseCellFiltration
import ImplicitAtlas.Impl.Full.MC.MorseHomologyTheorem.CellAlgebra
import ImplicitAtlas.Impl.Full.MC.MorseHomologyTheorem.Computation
import ImplicitAtlas.Impl.Full.MC.MorseHomologyTheorem.RigidFinite.Proof
import ImplicitAtlas.Impl.Full.MC.MorseHomologyTheorem.Cells.Proof
import ImplicitAtlas.Impl.Full.MC.RationalCoefficients.Proof

/-!
# The Morse homology theorem (Pardon, last step of Theorem 10.7.1)

The signs of the descending cell filtration are used as the orientation transports of the
descending Morse complex; its homology is then the integral singular homology.
-/

noncomputable section
open CategoryTheory
open scoped Classical Manifold ContDiff
open ImplicitAtlas.Full ImplicitAtlas.Full.MC
set_option maxHeartbeats 1600000
set_option synthInstance.maxHeartbeats 200000

namespace ImplicitAtlas.Impl.Full.MC.MorseHomologyTheorem

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {X : Type} [TopologicalSpace X] [ChartedSpace E X]

/-- A Morse index never exceeds the dimension of the model space. -/
theorem index_le_model [FiniteDimensional ℝ E] (f : X → ℝ) (x : X) :
    morseIndex E f x ≤ Module.finrank ℝ E := by
  unfold morseIndex
  apply csSup_le
  · refine ⟨0, ⊥, by simp, ?_⟩
    intro v hv hne
    simp at hv
    exact (hne hv).elim
  · rintro k ⟨W, rfl, _⟩
    exact Submodule.finrank_le W

/-- The orientation module of the negative Hessian directions is free of rank one. -/
theorem hessianLine [FiniteDimensional ℝ E] {M : GW.ClosedSymplectic E X} (J : CompatibleJ M)
    (f : X → ℝ) (x : X) : Nonempty (negativeHessianLine J f x ≃ₗ[ℤ] ℤ) := by
  haveI : FiniteDimensional ℝ (TangentSpace 𝓘(ℝ, E) x) := inferInstanceAs (FiniteDimensional ℝ E)
  set H := ↥(hessianDirections J f x (Set.Iio 0)) with hH
  let b := Module.finBasis ℝ H
  have h1 : Module.finrank ℝ (EL.topRealForms H) = 1 := by
    have hne : b.det ≠ 0 := fun h => by
      have := b.det_self
      rw [h] at this
      simp at this
    exact finrank_eq_one b.det hne fun w => ⟨w b, (w.eq_smul_basis_det b).symm⟩
  have h2 : Module.finrank ℝ (Module.Dual ℝ (EL.topRealForms H)) = 1 := by
    rw [Subspace.dual_finrank_eq, h1]
  haveI : FiniteDimensional ℝ (Module.Dual ℝ (EL.topRealForms H)) :=
    Module.finite_of_finrank_eq_succ h2
  haveI : Nontrivial (Module.Dual ℝ (EL.topRealForms H)) :=
    Module.nontrivial_of_finrank_eq_succ h2
  obtain ⟨v, hv⟩ := exists_ne (0 : Module.Dual ℝ (EL.topRealForms H))
  exact ⟨EL.orientationEvalEquiv h2 v hv⟩

theorem proved :
    ∀ (E : Type) [NormedAddCommGroup E] [NormedSpace ℝ E] (X : Type) [TopologicalSpace X]
      [ChartedSpace E X] (M : GW.ClosedSymplectic E X), Comparison.StandardMorse M := by
  intro E _ _ X _ _ M
  haveI := M.symp.finite
  refine ⟨RationalCoefficients.proved, fun J f F hMS => ?_⟩
  refine ⟨(Cells.basics F hMS).hfin, fun I A _ lab e hlab hlabA => ?_⟩
  obtain ⟨C, ε, hε, hd⟩ := Cells.proved E X M J f F hMS I A lab e hlab hlabA
  have hcrit : ∀ q, (lab q).1 ∈ criticalLocus E f := fun q => by
    rw [hlab q]
    exact (e q).2
  have hidx : ∀ q p : I, vertexIndex E f lab q - vertexIndex E f lab p = 1 →
      morseIndex E f (lab q).1 = morseIndex E f (lab p).1 + 1 := by
    intro q p h
    unfold vertexIndex at h
    omega
  have hfin : ∀ q p : I, vertexIndex E f lab q - vertexIndex E f lab p = 1 →
      CompactSpace (MorseSpace J f 0 A (lab q) (lab p)) ∧
        DiscreteTopology (MorseSpace J f 0 A (lab q) (lab p)) := fun q p h =>
    RigidFinite.proved E X M J f F hMS A (lab q) (lab p) (hcrit q) (hcrit p) (hidx q p h)
  let b : ∀ p : I, negativeHessianLine J f (lab p).1 ≃ₗ[ℤ] ℤ := fun p =>
    Classical.choice (hessianLine J f (lab p).1)
  have hu : ∀ q p h u, IsUnit (ε q p h u) := fun q p h u => Int.isUnit_iff.mpr (hε q p h u)
  let T : Comparison.Descents J f lab :=
    { compact := fun q p h => (hfin q p h).1
      discrete := fun q p h => (hfin q p h).2
      basis := b
      transport := fun q p h u =>
        ((b q).trans (LinearEquiv.smulOfUnit (hu q p h u).unit)).trans (b p).symm }
  have hsign : ∀ p q (h : vertexIndex E f lab q - vertexIndex E f lab p = 1)
      (u : MorseSpace J f 0 A (lab q) (lab p)), T.data.sign p q h u = ε q p h u := by
    intro p q h u
    change b p ((b p).symm ((hu q p h u).unit • b q ((b q).symm 1))) = _
    simp [Units.smul_def]
  have hrc : ∀ q p : I, ∀ h : vertexIndex E f lab q - vertexIndex E f lab p = 1,
      reverseCount T.data q p = ∑ᶠ u : MorseSpace J f 0 A (lab q) (lab p), ε q p h u := by
    intro q p h
    unfold reverseCount morseCoefficient signedCount
    rw [dif_pos h]
    haveI := (hfin q p h).1
    haveI := (hfin q p h).2
    haveI : Finite (MorseSpace J f 0 A (lab q) (lab p)) := finite_of_compact_of_discrete
    haveI : Finite (T.data.space p q h) := this
    rw [← finsum_eq_sum_of_fintype]
    exact finsum_congr fun u => hsign p q h u
  obtain ⟨hc, hiso⟩ := CellAlgebra.proved (Comparison.chains X ℤ) I (vertexIndex E f lab)
    (fun _ => Int.natCast_nonneg _) C T.data (fun k q => by
      obtain ⟨c, hc, w, hw, he⟩ := hd k q
      refine ⟨c, hc, w, hw, ?_⟩
      rw [he]
      congr 2
      refine Finset.sum_congr rfl fun p _ => ?_
      rw [hrc q.1 p.1 (by have h1 := q.2; have h2 := p.2; omega)])
  exact ⟨T, Computation.proved E X M I (vertexIndex E f lab) (fun _ => Int.natCast_nonneg _)
    (fun p => Int.ofNat_le.mpr (index_le_model f _)) T.data hc hiso⟩

end ImplicitAtlas.Impl.Full.MC.MorseHomologyTheorem
end
