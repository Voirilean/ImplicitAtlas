import ImplicitAtlas.Specs.Full.MC.SignedMorseCounts

/-! Pardon (7.8.1) at a vertex. The intermediate summation in the square
of the differential is over one index level, not the full critical set. -/
noncomputable section
open scoped Classical
namespace ImplicitAtlas.Full.MC

variable {P : Type} [Fintype P] {ind : P → ℤ} (D : RigidTrajectoryData P ind)

theorem morseDifferentialSquare : MorseDifferentialSquareStatement D := by
  intro H i
  suffices (morseDifferential D (i+1)).comp (morseDifferential D i) = 0 by
    exact fun x => DFunLike.congr_fun this x
  apply Finsupp.lhom_ext'
  intro p
  apply LinearMap.ext_ring
  change morseDifferential D (i+1) (morseDifferential D i (Finsupp.single p 1)) = 0
  ext r
  let a : P → P → ℤ := morseEntry ind (morseCoefficient D)
  have step : morseDifferential D i (Finsupp.single p 1) =
      ∑ q : {q : P // ind q = i + 1}, a p q • Finsupp.single q (1 : ℤ) := by
    rw [morseDifferential, Finsupp.linearCombination_single, one_smul]
  change (Finsupp.lapply (R := ℤ) r) (morseDifferential D (i+1)
    (morseDifferential D i (Finsupp.single p 1))) = 0
  rw [step, map_sum, map_sum]
  simp only [map_smul, Finsupp.lapply_apply, morseDifferential_single, smul_eq_mul]
  let b := fun q : P => a p q * a q r
  change ∑ q : {q : P // ind q = i+1}, b q = 0
  have hz : ∑ q : {q : P // ¬ind q = i+1}, b q = 0 := by
    apply Finset.sum_eq_zero
    intro q _
    have h : ind q.val - ind p.val ≠ 1 := by
      have hp := p.property
      have hq := q.property
      omega
    simp [b, a, morseEntry, h]
  have hs := Fintype.sum_subtype_add_sum_subtype (fun q => ind q = i+1) b
  rw [hz, add_zero] at hs
  exact hs.trans (H p r)

def complexOfCancellation (hc : CancellationStatement D) :=
  morseComplex D (morseDifferentialSquare D (morseSquare_eq_zero D hc))

/-- Reverse source and target of the same oriented zero-dimensional
trajectory space when passing from cochain to chain conventions. -/
def reverseCount (q p : P) : ℤ := morseCoefficient D p q

theorem reverseCount_dual : MorseDualStatement D (reverseCount D) := by
  apply morseDualStatement_of_transpose
  intro p q h
  simp [reverseCount, morseEntry, h]

theorem reverseCount_square (hc : CancellationStatement D) (q r : P) :
    (∑ p : P, descendingEntry ind (reverseCount D) q p *
        descendingEntry ind (reverseCount D) p r) = 0 := by
  rw [descendingSquare_transpose]
  exact morseSquare_eq_zero D hc r q

end ImplicitAtlas.Full.MC
end
