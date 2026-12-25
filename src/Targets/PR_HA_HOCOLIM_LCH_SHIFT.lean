import ImplicitAtlas.Specs.Full.XP.ProjectStatement
import ImplicitAtlas.Specs.Full.HA.IntervalTotalization
import ImplicitAtlas.Specs.Full.HA.CompactCechComparison
import ImplicitAtlas.Impl.Full.HA.HocolimSupport.Shift

noncomputable section
open CategoryTheory
open ImplicitAtlas.Full.HA ImplicitAtlas.Full.DR ImplicitAtlas.Full.HA.CompactCech

theorem verify_pr_ha_hocolim_lch_shift :
  ∀ (R X : Type) [CommRing R] [TopologicalSpace X], ∀ (F : KComplex R X) (p : ℤ), homK F → homK (objectwiseShift F p) :=
  ImplicitAtlas.Impl.Full.HA.HocolimSupport.homK_shift_general
