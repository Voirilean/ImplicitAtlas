import ImplicitAtlas.Impl.Full.EQ.MFChainOps.CanonicalProduct
import ImplicitAtlas.Impl.Full.EQ.CanonicalLaws.Enumeration.Basic

open Set
open scoped TensorProduct
open ImplicitAtlas.Full.EQ ImplicitAtlas.Full.EQ.MFChainOps
open ImplicitAtlas.Full.EQ.MFChainOps.Canonical
open ImplicitAtlas.Full.HA (singularPair singularChain)

set_option maxHeartbeats 2000000
set_option synthInstance.maxHeartbeats 1000000

/-- §7.3 · 典范链级公式与新指标的枚举次序无关 -/
theorem verify_EQ_CANONICAL_LAW_ENUM :
  ∀ (R : Type) [CommRing R] {I I' : Type} (Y : MFSet I) (Y' : MFSet I') (A A' X X' : Type)
    [TopologicalSpace X] [TopologicalSpace X'] [LinearOrder A] [LinearOrder A']
    (T : Set X) (T' : Set X') (F F' : ObsSpace) (New : Type) [Fintype New]
    (κ : StepData R Y Y' A A' X X' T T' F F' New) (k : ℕ) (en en' : Fin k ≃ New) (n : ℕ),
    κ.canonical en n = κ.canonical en' n :=
  @ImplicitAtlas.Impl.Full.EQ.CanonicalLaws.Enumeration.proved
