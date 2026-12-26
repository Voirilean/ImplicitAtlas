import Mathlib
import ImplicitAtlas.Specs.Full.EQ.LocalizationStatement

/-!
Regression for the normalization of the MF model (Pardon arXiv:1309.2370v6, §8.7,
Lemma 8.7.7 and Definition 4.2.4).  The fundamental cycle of an MF resolution cell is the image of
a vector cycle representing the fundamental class, and a rescaled fundamental class is not
fundamental.  Hence the rescaling `(fundamentalCycle, constIso) ↦ (u⁻¹ ·, u⁻¹ ·)` which changed
`mfCoefficient` by `u` is no longer available.
-/

noncomputable section

namespace ImplicitAtlas.Full.VA

open CategoryTheory

theorem IsVectorFundamental.sub_one_smul_eq_zero {R : Type} [CommRing R] {ι : Type}
    [DecidableEq ι] {L : GA.Labels.{0, 0} ι} {I : Finset ι}
    {x : (vectorChains R L I).homology (GA.dimE L I)} {r : R}
    (h₁ : IsVectorFundamental R L I x) (h₂ : IsVectorFundamental R L I (r • x))
    (v : GA.ObsLine L I R) : (r - 1) • v = 0 := by
  have e := h₂ v
  rw [map_smul, h₁ v] at e
  rw [sub_smul, one_smul, sub_eq_zero]
  exact e

end ImplicitAtlas.Full.VA
end
