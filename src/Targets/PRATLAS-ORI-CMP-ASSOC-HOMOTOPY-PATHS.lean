import ImplicitAtlas.Impl.Full.HA.CrossAssoc.Homotopy.Paths

noncomputable section
open CategoryTheory
open ImplicitAtlas.Full.HA
open ImplicitAtlas.Full.HA.SmallChains (Pt push bd single)
open ImplicitAtlas.Impl.Full.HA.CrossAssoc.EZ (relCycles supportedOn)
open ImplicitAtlas.Impl.Full.HA.CrossAssoc.Homotopy

theorem verify_paths :
∀ p q r : ℕ, ∃ e : LeftPaths p q r ≃ RightPaths p q r,
  ∀ l k, leftVertex l k = rightVertex (e l) k := pathEquiv_exists
