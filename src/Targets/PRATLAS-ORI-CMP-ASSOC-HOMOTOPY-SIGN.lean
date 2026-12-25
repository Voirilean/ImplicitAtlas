import ImplicitAtlas.Impl.Full.HA.CrossAssoc.Homotopy.Signs

noncomputable section
open CategoryTheory
open ImplicitAtlas.Full.HA
open ImplicitAtlas.Full.HA.SmallChains (Pt push bd single)
open ImplicitAtlas.Impl.Full.HA.CrossAssoc.EZ (relCycles supportedOn)
open ImplicitAtlas.Impl.Full.HA.CrossAssoc.Homotopy

theorem verify_sign :
∀ (p q r : ℕ) (l : LeftPaths p q r) (s : RightPaths p q r),
  (∀ k, leftVertex l k = rightVertex s k) →
    l.1.invCount + l.2.invCount = s.1.invCount + s.2.invCount := invCount_assoc
