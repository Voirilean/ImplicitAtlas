import ImplicitAtlas.Impl.Full.FC.SphereCoefficients.Pairings

noncomputable section
open scoped Classical Manifold ContDiff Topology
namespace ImplicitAtlas.Full.FC
open FA
set_option maxHeartbeats 1200000
set_option synthInstance.maxHeartbeats 200000

variable (X : WT.ClosedTarget)

theorem firstPair_add (a b : periods X) : firstPair X (a+b) = firstPair X a + firstPair X b :=
  map_add (firstHom X) _ _

theorem areaPair_add (a b : periods X) : areaPair X (a+b) = areaPair X a + areaPair X b :=
  map_add (areaHom X) _ _

theorem coeff_add_apply (c d : coeff X) (a : periods X) : (c+d).val a = c.val a + d.val a := rfl

theorem coeff_zero_apply (a : periods X) : (0 : coeff X).val a = 0 := rfl

theorem coeff_one_apply (a : periods X) : (1 : coeff X).val a = if a = 0 then 1 else 0 := by
  change (novikovOne (Multiplicative.ofAdd a) : ℚ) = _
  unfold novikovOne
  split <;> rename_i h
  · have h' : a = 0 := h
    simp [h']
  · have h' : a ≠ 0 := h
    simp [h']

theorem coeff_mul_apply (c d : coeff X) (a : periods X) :
    (c*d).val a = ∑ᶠ b : periods X, c.val b * d.val (a-b) := by
  change (∑ᶠ b : periods X, c.val b * d.val (-b+a)) = _
  congr 1
  funext b
  rw [show -b+a = a-b by abel]

theorem coeff_nontrivial : Nontrivial (coeff X) := by
  refine ⟨1,0,fun h => ?_⟩
  have he := congrArg (fun c : coeff X => c.val (0 : periods X)) h
  change (1 : coeff X).val (0 : periods X) = (0 : coeff X).val (0 : periods X) at he
  rw [coeff_one_apply,coeff_zero_apply,if_pos rfl] at he
  exact one_ne_zero he

/-- The integral spherical group is not replaced by its period
image. Distinct classes (including torsion and equal periods)
give distinct monomials in the actual convolution ring. -/
def monomial (a : periods X) : coeff X :=
  HF.hfDelta (periodGrading X) (Multiplicative.ofAdd a)

theorem monomial_apply (a b : periods X) : (monomial X a).val b = if b = a then 1 else 0 := by
  change (HF.hfDelta (periodGrading X) (Multiplicative.ofAdd a)).val (Multiplicative.ofAdd b) = _
  unfold HF.hfDelta
  dsimp only
  split <;> rename_i h
  · have h' : b = a := h
    simp [h']
  · have h' : b ≠ a := h
    simp [h']

theorem monomial_mul (a b : periods X) :
    monomial X a * monomial X b = monomial X (a+b) :=
  HF.hfDelta_mul (periodGrading X) (Multiplicative.ofAdd a) (Multiplicative.ofAdd b)

theorem monomial_injective : Function.Injective (monomial X) := by
  intro a b h
  by_contra hn
  have he := congrArg (fun c : coeff X => c.val a) h
  change (monomial X a).val a = (monomial X b).val a at he
  rw [monomial_apply,monomial_apply,if_pos rfl,if_neg hn] at he
  exact one_ne_zero he

theorem monomial_degree (a : periods X) :
    monomial X a ∈ (coeffGraded X).piece (2 * firstPair X a) := by
  refine ⟨(monomial X a).property,?_⟩
  intro b hb
  have hn : b ≠ Multiplicative.ofAdd a :=
    fun h => hb (congrArg (periodGrading X).gr h)
  exact if_neg hn

/-- Ring and grading come from the actual FA convolution, not
from a fictitious field of Novikov coefficients. -/
theorem coeff_mul_comm (a b : coeff X) : a*b = b*a :=
  HF.hfConvComm (periodGrading X) a b

end ImplicitAtlas.Full.FC
end
