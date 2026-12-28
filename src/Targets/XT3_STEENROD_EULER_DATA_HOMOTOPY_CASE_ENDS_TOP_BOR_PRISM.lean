import ImplicitAtlas.Specs.Full.SA.CylinderTopComparison
import ImplicitAtlas.Impl.Full.HA.LocalCross.Basic
import ImplicitAtlas.Impl.Full.XP.Completion.SteenrodAndComparison.EulerData.Homotopy.CylinderEnds.Top.Boundary.InteriorPrism




open CategoryTheory TopologicalSpace
open ImplicitAtlas.Full ImplicitAtlas.Full.GA ImplicitAtlas.Full.HA ImplicitAtlas.Full.HA.SmallChains
open ImplicitAtlas.Full.GA.Impl.ReliefStalk ImplicitAtlas.Full.HA.Impl.LocalExcision
open scoped TensorProduct
noncomputable section

set_option maxHeartbeats 1600000
set_option synthInstance.maxHeartbeats 1000000

namespace BoundaryVerification

open ImplicitAtlas.Specs.Full.SA.CylinderTopComparison (gamma)

variable (R : Type) [CommRing R]

variable {M : Type} [TopologicalSpace M] [hT2 : T2Space M] {B : Set M}
include hT2

theorem verify_interior_value (hB : IsClosed B) (m : ℕ) (χ : PartialHomeomorph M (Half m))
    (hχ : ∀ z ∈ χ.source, z ∈ B ↔ (χ z).1.1 = 0)
    (V : Set ↥B) (x : ↥V) (hx : x.1.1 ∈ χ.source)
    (G : C(↥V × unitInterval, M)) (hG0 : ∀ w : ↥V, G (w, 0) = w.1.1)
    (σ : C(M, ℝ)) (τ₁ : ℝ) (hτ : 0 < τ₁) (hσG : ∀ w t, σ (G (w, t)) = τ₁ * t.1)
    (hσB : ∀ z ∈ B, σ z = 0) (hinj : Function.Injective G)
    (N₁ : Opens M) (hxN₁ : x.1.1 ∈ N₁)
    (a : singularChain R ↥B m) (b : singularChain R M (m+1))
    (hab : Data (B := B) (m+1) (N₁ : Set M) a b)
    (aV : singularChain R ↥V m)
    (haV : ImplicitAtlas.Full.GA.Impl.ReliefStalk.Rel R ({x}ᶜ : Set ↥V) m aV)
    (hcl : cl R ({x.1}ᶜ : Set ↥B) m (push R m (⟨Subtype.val, continuous_subtype_val⟩ : C(↥V, ↥B)) aV) =
      cl R ({x.1}ᶜ : Set ↥B) m a) :
    ∃ W : Opens M, x.1.1 ∈ W ∧ ∀ (μ : unitInterval), μ ≠ 0 → μ ≠ 1 → G (x, μ) ∈ W →
      ∃ hG : Set.MapsTo G {(x, μ)}ᶜ {G (x, μ)}ᶜ,
        cl R ({G (x, μ)}ᶜ : Set M) (m+1) b =
          (-1 : R)^m • HA.pointMap R (x, μ) (G (x, μ)) (m+1) G hG
            (HA.pointCross R (HA.Impl.ShuffleLeibniz.relativeShuffleLeibniz R) x μ m 1
              ((show HA.pointH R x m from cl R ({x}ᶜ : Set ↥V) m aV) ⊗ₜ[R]
                (show HA.pointH R μ 1 from cl R ({μ}ᶜ : Set unitInterval) 1 (gamma R)))) :=
  ImplicitAtlas.Impl.Full.XP.Completion.SteenrodAndComparison.EulerData.Homotopy.CylinderEnds.Top.Boundary.interior_value R hB m χ hχ V x hx G hG0 σ τ₁ hτ hσG hσB hinj N₁ hxN₁ a b hab aV haV hcl

end BoundaryVerification
