import Mathlib
import ImplicitAtlas.Specs.Full.MC.SignedMorseCounts

/-!
# MC03-B · Matrix form of the Morse differential (implementation notes)

Pardon, arXiv:1309.2370v6: (7.8.1)–(7.8.2) p.73; Prop. 10.6.2 (iii) p.109.

Elementary "matrix" API for the free integral Morse complex of
`ImplicitAtlas.Full.MC.SignedMorseCounts`: how `morseDifferential` expands a generator and how it
reads on an arbitrary chain as the row-times-column sum over the critical points of index `i`.
These are the formulas behind the identification (Pardon (7.8.2)) of the Morse complex with the
dual of the descending complex. Everything here is a consequence of the definitions; the
sign-cancellation content (`cancellationStatement_of_boundary`, `morseSquare_eq_zero`) lives in
the SPEC file.
-/

namespace ImplicitAtlas.Full.MC

open scoped TensorProduct Classical

variable {P : Type} {ind : P → ℤ} [Fintype P] (D : RigidTrajectoryData P ind)

/-- The differential on a generator, as a `Finset.sum` over the critical points of index `i + 1`:
`d_i (p) = Σ_q c_{p,q} · q`. -/
theorem morseDifferential_expand (i : ℤ) (p : {p : P // ind p = i}) :
    morseDifferential D i (Finsupp.single p (1 : ℤ)) =
      ∑ q : {q : P // ind q = i + 1},
        morseEntry ind (morseCoefficient D) (p : P) (q : P) • Finsupp.single q (1 : ℤ) := by
  simp only [morseDifferential, Finsupp.linearCombination_single, one_smul]

/-- The descending differential on a generator of index `i + 1`:
`∂_{i+1} (q) = Σ_p n_{q,p} · p`. -/
theorem descendingDifferential_expand (n : P → P → ℤ) (i : ℤ) (q : {q : P // ind q = i + 1}) :
    descendingDifferential D n i (Finsupp.single q (1 : ℤ)) =
      ∑ p : {p : P // ind p = i},
        descendingEntry ind n (q : P) (p : P) • Finsupp.single p (1 : ℤ) := by
  simp only [descendingDifferential, Finsupp.linearCombination_single, one_smul]

/-- Matrix coefficients of the differential: the coefficient of `q` in `d_i (x)` is the
row-times-column product `Σ_p x_p · c_{p,q}` over the critical points `p` of index `i`
(the matrix `c_{p,q}` is `morseEntry ind (morseCoefficient D)`, supported on `ind q - ind p = 1`). -/
theorem morseDifferential_coeff (i : ℤ) (x : morseGroup D i) (q : {q : P // ind q = i + 1}) :
    morseDifferential D i x q =
      ∑ p : {p : P // ind p = i}, x p * morseEntry ind (morseCoefficient D) (p : P) (q : P) := by
  classical
  have hlin : morseDifferential D i x =
      ∑ p in x.support, x p • morseDifferential D i (Finsupp.single p (1 : ℤ)) := by
    unfold morseDifferential
    rw [Finsupp.linearCombination_apply]
    refine Finset.sum_congr rfl (fun p _ => ?_)
    rw [Finsupp.linearCombination_single, one_smul]
  rw [hlin, ← Finsupp.lapply_apply (R := ℤ), map_sum]
  rw [Finset.sum_subset (Finset.subset_univ x.support) (fun p _ hp => by
    have h1 : x p = 0 := by
      by_contra h
      exact hp (by simpa using h)
    simp [h1, Finsupp.lapply_apply])]
  refine Finset.sum_congr rfl (fun p _ => ?_)
  simp only [Finsupp.lapply_apply, Finsupp.smul_apply, Finsupp.coe_smul, Pi.smul_apply,
    smul_eq_mul, morseDifferential_single]

end ImplicitAtlas.Full.MC
