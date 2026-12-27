import ImplicitAtlas.Impl.Full.EQ.MFChainOps.CanonicalProduct
import ImplicitAtlas.Impl.Full.EQ.CanonicalLaws.ChainMap.Basic

open Set
open scoped TensorProduct
open ImplicitAtlas.Full.EQ ImplicitAtlas.Full.EQ.MFChainOps
open ImplicitAtlas.Full.EQ.MFChainOps.Canonical
open ImplicitAtlas.Full.HA (singularPair singularChain)

set_option maxHeartbeats 2000000
set_option synthInstance.maxHeartbeats 1000000

/-- §7.3 · 典范公式的自然性与链映射性质 -/
theorem verify_EQ_CANONICAL_LAW_CHAINMAP :
    (∀ (R : Type) [CommRing R] {I I' : Type} (Y : MFSet I) (Y' : MFSet I')
    (A A' X X' X₂ X₂' : Type) [TopologicalSpace X] [TopologicalSpace X'] [TopologicalSpace X₂]
    [TopologicalSpace X₂'] [LinearOrder A] [LinearOrder A']
    (T : Set X) (T' : Set X') (T₂ : Set X₂) (T₂' : Set X₂') (F F' F₂ F₂' : ObsSpace)
    (New : Type) [Fintype New]
    (κ : StepData R Y Y' A A' X X' T T' F F' New)
    (κ₂ : StepData R Y Y' A A' X₂ X₂' T₂ T₂' F₂ F₂' New)
    (_ : κ₂.φ = κ.φ) (_ : κ₂.e = κ.e) (_ : ∀ c, (κ₂.seed c).idx = (κ.seed c).idx)
    (ρ : ∀ c, (κ.seed c).obs.V ≃L[ℝ] (κ₂.seed c).obs.V)
    (_ : ∀ c, topCast R _ _ (ρ c) (κ.seed c).val = (κ₂.seed c).val)
    (f : C(X, X₂)) (hf : MapsTo f T T₂) (f' : C(X', X₂')) (hf' : MapsTo f' T' T₂')
    (ρF : F.V ≃L[ℝ] F₂.V) (ρF' : F'.V ≃L[ℝ] F₂'.V)
    (_ : ∀ x v, κ₂.g (f x, fun c => ρ c (v c)) = f' (κ.g (x, v)))
    (_ : ∀ u v, κ₂.obsEquiv (ρF u, fun c => ρ c (v c)) = ρF' (κ.obsEquiv (u, v)))
    (k : ℕ) (en : Fin k ≃ New) (n : ℕ) (h : n + κ.degree = n + κ₂.degree),
    TensorProduct.map (pairCast R h).toLinearMap LinearMap.id ∘ₗ
        TensorProduct.map (pushSpace R f' hf' (n + κ.degree)) (lineCast R F' F₂' ρF') ∘ₗ
        κ.canonical en n =
      κ₂.canonical en n ∘ₗ TensorProduct.map (pushSpace R f hf n) (lineCast R F F₂ ρF)) ∧
    (FaceOrientationWellPosed →
  ∀ (R : Type) [CommRing R] {I I' : Type} (Y : MFSet I) (Y' : MFSet I') (A A' X X' : Type)
    [TopologicalSpace X] [TopologicalSpace X'] [LinearOrder A] [LinearOrder A']
    (T : Set X) (T' : Set X') (F F' : ObsSpace) (New : Type) [Fintype New]
    (κ : StepData R Y Y' A A' X X' T T' F F' New)
    (_ : ∀ c, TensorProduct.map
      (((singularPair R ({0}ᶜ : Set (κ.seed c).obs.V)).d (κ.seed c).obs.dim
        ((κ.seed c).obs.dim - 1)).hom) LinearMap.id (κ.seed c).val = 0)
    (k : ℕ) (en : Fin k ≃ New),
    (∀ (n : ℕ) (h : n + 1 + κ.degree = n + κ.degree + 1),
      TensorProduct.map (pairDiff R T' (n + κ.degree)) LinearMap.id ∘ₗ
          TensorProduct.map (pairCast R h).toLinearMap LinearMap.id ∘ₗ κ.canonical en (n + 1) =
        κ.canonical en n ∘ₗ TensorProduct.map (pairDiff R T n) LinearMap.id) ∧
    (∀ (m : ℕ) (h : 0 + κ.degree = m + 1),
      TensorProduct.map (pairDiff R T' m) LinearMap.id ∘ₗ
          TensorProduct.map (pairCast R h).toLinearMap LinearMap.id ∘ₗ κ.canonical en 0 = 0)) :=
  @ImplicitAtlas.Impl.Full.EQ.CanonicalLaws.ChainMap.proved
