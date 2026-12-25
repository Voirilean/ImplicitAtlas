import ImplicitAtlas.Specs.Full.HA.RelativeDuality
import ImplicitAtlas.Impl.PhaseOne.Pair.Support.Result
import ImplicitAtlas.Impl.Full.XP.Completion.PairSheaf.Basic

open CategoryTheory CategoryTheory.Limits
open ImplicitAtlas ImplicitAtlas.PhaseOne ImplicitAtlas.Full.HA

theorem verify_XT3_TWO_CHART_SHEAF :
  ∀ {X : Type} [TopologicalSpace X] [CompactSpace X] [T2Space X] {d : ℤ}
    (A : Atlas X Bool d) (h : Proto A),
    (pairModel A h).isHomotopyKSheaf ∧
    ∀ x : X, ∃ (U : Set X) (N : ℤ), IsOpen U ∧ x ∈ U ∧
      ∀ (K : KSet X), K.1 ⊆ U → ∀ i : ℤ, i ≤ N → (pairModel A h).vanishes K i :=
  ImplicitAtlas.Impl.Full.XP.Completion.PairSheaf.proved
