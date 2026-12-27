import ImplicitAtlas.Impl.Full.EQ.MFChainOps.CanonicalProduct
import ImplicitAtlas.Impl.Full.EQ.CanonicalLaws.Composite.Basic

open Set
open scoped TensorProduct
open ImplicitAtlas.Full.EQ ImplicitAtlas.Full.EQ.MFChainOps
open ImplicitAtlas.Full.EQ.MFChainOps.Canonical
open ImplicitAtlas.Full.HA (singularPair singularChain)

set_option maxHeartbeats 2000000
set_option synthInstance.maxHeartbeats 1000000

/-- §7.3 · 两步典范公式合成为一步；换名与叉乘可交换 -/
theorem verify_EQ_CANONICAL_LAW_COMPOSE :
    (∀ (R : Type) [CommRing R] {I I' I'' : Type} (Y : MFSet I) (Y' : MFSet I') (Y'' : MFSet I'')
    (A A' A'' X X' X'' : Type) [TopologicalSpace X] [TopologicalSpace X'] [TopologicalSpace X'']
    [LinearOrder A] [LinearOrder A'] [LinearOrder A'']
    (T : Set X) (T' : Set X') (T'' : Set X'') (F F' F'' : ObsSpace)
    (New New' : Type) [Fintype New] [Fintype New']
    (κ : StepData R Y Y' A A' X X' T T' F F' New)
    (κ' : StepData R Y' Y'' A' A'' X' X'' T' T'' F' F'' New')
    (k k' : ℕ) (en : Fin k ≃ New) (en' : Fin k' ≃ New') (n : ℕ)
    (h : n + κ.degree + κ'.degree = n + (κ.comp κ').degree),
    (κ.comp κ').canonical (finSumFinEquiv.symm.trans (Equiv.sumCongr en en')) n =
      TensorProduct.map (pairCast R h).toLinearMap LinearMap.id ∘ₗ
        κ'.canonical en' (n + κ.degree) ∘ₗ κ.canonical en n) ∧
    (∀ {I : Type} (Y : MFSet I) (A C X E : Type) [TopologicalSpace X] [TopologicalSpace E]
    [LinearOrder A] [LinearOrder C] (e : A ↪ C) (a : A) (n N m : ℕ)
    (τ : singularChain ℤ E m),
    (relabel (Y := Y) (X := X × E) e N).comp (augmentedCross a n N τ) =
      (augmentedCross (e a) n N τ).comp (relabel e n)) :=
  @ImplicitAtlas.Impl.Full.EQ.CanonicalLaws.Composite.proved
