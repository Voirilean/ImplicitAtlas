import Mathlib
import ImplicitAtlas.Specs.Full.HF.FloerAtlas

/-!
# Basic facts on the HF05 definitions (card HF05, implementation helper)

Small bookkeeping lemmas linking the residual `ThickenedData.residual` of the `I`-thickened
`∂̄`-equation (10.3.1) to the equation `ThickenedData.Equation` of HF04, and the virtual dimension
`flowDimension` (Pardon p. 104) to the codimension of the stratum.  Everything substantial
(Prop. 10.3.3, Lemma 10.3.4, Thm. 10.3.5, Def. 10.4.1) is an obligation stated in `FloerAtlas.lean`.
-/

noncomputable section
open scoped Manifold ContDiff Topology
namespace ImplicitAtlas.Full.HF

/-! ### The virtual dimension -/

/-- On the top stratum (`codim 𝔰 = 0`) the virtual dimension is `gr(q) − gr(p) + dim σ − 1`. -/
theorem flowDimension_zero (gp gq : ℤ) (n : ℕ) :
    flowDimension gp gq n 0 = gq - gp + (n : ℤ) - 1 := by
  unfold flowDimension; push_cast; ring

/-- Passing from a stratum to a substratum of codimension `c` lowers the virtual dimension by `c`. -/
theorem flowDimension_sub_codim (gp gq : ℤ) (n c : ℕ) :
    flowDimension gp gq n c = flowDimension gp gq n 0 - (c : ℤ) := by
  unfold flowDimension; push_cast; ring

/-- Swapping the two orbits reflects the virtual dimension about `dim σ − 1 − codim 𝔰`. -/
theorem flowDimension_add_swap (gp gq : ℤ) (n c : ℕ) :
    flowDimension gp gq n c + flowDimension gq gp n c = 2 * (n : ℤ) - 2 - 2 * (c : ℤ) := by
  unfold flowDimension; push_cast; ring

/-! ### The residual of the `I`-thickened equation -/

section Residual
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {B : Type} [TopologicalSpace B] {I : ModelWithCorners ℝ E B}
  {M : Type} [TopologicalSpace M] [ChartedSpace B M]
  {Bm Cm : ℕ → Type} [∀ r, TopologicalSpace (Bm r)] [∀ r, TopologicalSpace (Cm r)]
  {EBm : ℕ → Type} [∀ r, NormedAddCommGroup (EBm r)] [∀ r, NormedSpace ℝ (EBm r)]
  {HBm : ℕ → Type} [∀ r, TopologicalSpace (HBm r)]
  {ECm : ℕ → Type} [∀ r, NormedAddCommGroup (ECm r)] [∀ r, NormedSpace ℝ (ECm r)]
  {HCm : ℕ → Type} [∀ r, TopologicalSpace (HCm r)]
  {IBm : ∀ r, ModelWithCorners ℝ (EBm r) (HBm r)} {ICm : ∀ r, ModelWithCorners ℝ (ECm r) (HCm r)}
  [∀ r, ChartedSpace (HBm r) (Bm r)] [∀ r, ChartedSpace (HCm r) (Cm r)]
  {U : ∀ r, 1 ≤ r → AN.FloerUniversalCurve r (Bm r) (Cm r) (IBm r) (ICm r)}
  {symp : AN.SymplecticStructure I M} {n : ℕ} {σ : AN.FloerHamiltonianSimplex symp n}
  {γm : σ.Orbit 0} {γp : σ.Orbit (Fin.last n)}
  {J : Finset (FloerThickeningIndex U σ γm γp)} {k : ℕ}

/-- The residual `ThickenedData.residual` vanishes identically iff the `I`-thickened trajectory
solves the `I`-thickened equation (10.3.1) `ThickenedData.Equation` of HF04: this is the definition
of the residual (the `α`-th terms `extendedTerm (d.termDomain α) (d.term α)` extended by zero off
`C_α`, summed over `α ∈ I`). -/
theorem ThickenedData.residual_eq_zero_iff (d : ThickenedData J k) :
    (∀ x : d.traj.tree.Preimage × ℂ, ThickenedData.residual d x = 0) ↔ d.Equation :=
  Iff.rfl

/-- The residual at a point of the domain of the `α`-th term. -/
theorem ThickenedData.residual_apply (d : ThickenedData J k)
    (x : d.traj.tree.Preimage × ℂ) :
    ThickenedData.residual d x = d.traj.dbar x + ∑ α ∈ Finset.univ, extendedTerm (d.termDomain α) (d.term α) x :=
  rfl

/-- Only a thickened solution, not arbitrary off-shell data, carries
the additional proof that the perturbed residual vanishes. -/
theorem ThickenedTrajectory.residual_zero (a : ThickenedTrajectory J k)
    (x : a.traj.tree.Preimage × ℂ) : a.toThickenedData.residual x = 0 :=
  (ThickenedData.residual_eq_zero_iff a.toThickenedData).mpr a.equation x

end Residual

end ImplicitAtlas.Full.HF
end
