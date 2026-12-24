import ImplicitAtlas.Impl.Full.FC.CalculationStatement.Quotient

noncomputable section
open scoped Classical DirectSum TensorProduct
namespace ImplicitAtlas.Full.FC
set_option maxHeartbeats 1600000
set_option synthInstance.maxHeartbeats 300000

variable (X : WT.ClosedTarget) (v : Vertex X) [Fintype (orbits X v)] (l : liftData X v)

/-- The two successive actual MF counts, multiplied in the global
Novikov ring (which implements the recapping convolution). -/
def composedEntry (p r : orbits X v) : coeff X :=
  ∑ q, countEntry X v l p q * countEntry X v l q r

theorem differential_square_eval (c : chains X v) (r : orbits X v) :
    differential X v l (differential X v l c) r =
      ∑ p, c p * composedEntry X v l p r := by
  simp only [differential_eval, composedEntry, Finset.sum_mul, Finset.mul_sum, mul_assoc]
  exact Finset.sum_comm

/-- The exact matrix cancellation criterion has no square-zero premise.
The analytic MF comparison must verify it for the actual extended
component entries, not for an unrelated chosen matrix. -/
theorem square_zero_iff_matrix :
    (∀ c, differential X v l (differential X v l c) = 0) ↔
      ∀ p r, composedEntry X v l p r = 0 := by
  constructor
  · intro h p r
    have he := congrFun (h (fun q => if q = p then 1 else 0)) r
    rw [differential_square_eval X v l] at he
    rw [Finset.sum_eq_single p] at he
    · simpa using he
    · intro q _ hq
      simp [hq]
    · simp
  · intro h c
    funext r
    simp [differential_square_eval, h]

/-- Cancellation across disjoint connected components is automatic:
each intermediate orbit has either a vanishing incoming or
a vanishing outgoing actual count. -/
theorem composedEntry_otherComponent (p r : orbits X v)
    (h : (l.orbitEquiv p).1 ≠ (l.orbitEquiv r).1) :
    composedEntry X v l p r = 0 := by
  unfold composedEntry
  apply Finset.sum_eq_zero
  intro q _
  by_cases hpq : (l.orbitEquiv p).1 = (l.orbitEquiv q).1
  · rw [countEntry_otherComponent X v l q r (fun hqr => h (hpq.trans hqr)), mul_zero]
  · rw [countEntry_otherComponent X v l p q hpq, zero_mul]

theorem square_zero_of_component_cancellation
    (h : ∀ p r : orbits X v, (l.orbitEquiv p).1 = (l.orbitEquiv r).1 →
      composedEntry X v l p r = 0) :
    ∀ c, differential X v l (differential X v l c) = 0 := by
  apply (square_zero_iff_matrix X v l).mpr
  intro p r
  by_cases hp : (l.orbitEquiv p).1 = (l.orbitEquiv r).1
  · exact h p r hp
  · exact composedEntry_otherComponent X v l p r hp

/-- Separate the closed SPEC into existence and actual coefficient
cancellation plus an exact cycle projection. All are outputs to prove. -/
theorem calculationTheorem_of_cycleReadout
    (vertices : ∀ X : WT.ClosedTarget, Nonempty (Vertex X))
    (lifts : ∀ (X : WT.ClosedTarget) (v : Vertex X), Nonempty (liftData X v))
    (matrix : ∀ (X : WT.ClosedTarget) (v : Vertex X) [Fintype (orbits X v)]
      (l : liftData X v) (p r : orbits X v), composedEntry X v l p r = 0)
    (cycles : ∀ (X : WT.ClosedTarget) (v : Vertex X) [Fintype (orbits X v)]
      (l : liftData X v),
      ∃ q : LinearMap.ker (differentialLinear X v l) →ₗ[coeff X]
          TensorProduct ℤ (coeff X) (totalIntegral X),
        Function.Surjective q ∧ ∀ x, q x = 0 ↔ ∃ y, differential X v l y = x.val) :
    calculationTheorem := by
  intro X
  refine ⟨vertices X, ?_⟩
  intro v
  obtain ⟨l⟩ := lifts X v
  refine ⟨fintype_orbits_of_lift X v l, ⟨l⟩, ?_⟩
  intro inst l
  have hd := (square_zero_iff_matrix X v l).mpr (matrix X v l)
  exact ⟨hd, (floerH_equiv_iff X v l hd).mpr (cycles X v l)⟩

end ImplicitAtlas.Full.FC
end
