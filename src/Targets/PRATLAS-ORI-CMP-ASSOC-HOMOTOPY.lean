import ImplicitAtlas.Impl.Full.HA.CrossAssoc.Homotopy.Basic

open CategoryTheory
open ImplicitAtlas.Full.HA
open ImplicitAtlas.Full.HA.SmallChains (Pt push bd single)
open ImplicitAtlas.Impl.Full.HA.CrossAssoc.EZ (relCycles supportedOn)
open ImplicitAtlas.Impl.Full.HA.CrossAssoc.Homotopy

theorem verify_PRATLAS_ORI_CMP_ASSOC_HOMOTOPY :
    ∀ (R : Type) [CommRing R] {X Y Z : Type} [TopologicalSpace X] [TopologicalSpace Y]
      [TopologicalSpace Z] (x : X) (y : Y) (z : Z) (p q r : ℕ)
      (a : singularChain R X p) (b : singularChain R Y q) (c : singularChain R Z r),
      a ∈ relCycles R ({x}ᶜ : Set X) p → b ∈ relCycles R ({y}ᶜ : Set Y) q →
      c ∈ relCycles R ({z}ᶜ : Set Z) r →
      ∃ h : singularChain R (X × (Y × Z)) (p + q + r + 1),
      ∃ B : singularChain R (X × (Y × Z)) (p + q + r),
        bd R (p + q + r) h + B
          = push R (p + q + r) (assocMap X Y Z)
              (shuffleChain R (p + q) r (shuffleChain R p q a b) c)
            - cast (congrArg (singularChain R (X × (Y × Z))) (Nat.add_assoc p q r).symm)
                (shuffleChain R p (q + r) a (shuffleChain R q r b c))
        ∧ B ∈ supportedOn R ({(x, (y, z))}ᶜ : Set (X × (Y × Z))) (p + q + r) :=
  assocHomotopy
