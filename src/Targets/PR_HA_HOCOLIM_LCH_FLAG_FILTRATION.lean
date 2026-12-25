import ImplicitAtlas.Specs.Full.XP.ProjectStatement
import ImplicitAtlas.Specs.Full.HA.IntervalTotalization
import ImplicitAtlas.Specs.Full.HA.CompactCechComparison
import ImplicitAtlas.Impl.Full.HA.HocolimSupport.FlagFiltration

noncomputable section
open CategoryTheory
open ImplicitAtlas.Full.HA ImplicitAtlas.Full.DR ImplicitAtlas.Full.HA.CompactCech

theorem verify_pr_ha_hocolim_lch_flag_filtration :
  ∀ (R X S : Type) [CommRing R] [TopologicalSpace X] [PartialOrder S] [Fintype S], ∀ (F : KDiagram R X S), ∃ (n : ℕ) (P : KFiltration (totalKDiagram F) n), ∀ j : Fin n, ∃ (p : ℕ) (σ : BarFlag S p), P.graded j = objectwiseShift (F.obj (σ 0) (σ (Fin.last p)) (σ.monotone (Fin.zero_le _))) (p : ℤ) :=
  ImplicitAtlas.Impl.Full.HA.HocolimSupport.bar_flag_filtration
