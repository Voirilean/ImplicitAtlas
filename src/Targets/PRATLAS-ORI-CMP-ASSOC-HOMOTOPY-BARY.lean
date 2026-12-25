import ImplicitAtlas.Impl.Full.HA.CrossAssoc.Homotopy.Barycentric

noncomputable section
open CategoryTheory
open ImplicitAtlas.Full.HA
open ImplicitAtlas.Full.HA.SmallChains (Pt push bd single)
open ImplicitAtlas.Impl.Full.HA.CrossAssoc.EZ (relCycles supportedOn)
open ImplicitAtlas.Impl.Full.HA.CrossAssoc.Homotopy

theorem verify_bary :
∀ {X Y Z : Type} [TopologicalSpace X] [TopologicalSpace Y] [TopologicalSpace Z]
    (p q r : ℕ) (l : LeftPaths p q r) (s : RightPaths p q r)
    (a : C(ImplicitAtlas.Full.HA.stdSimplex p, X))
    (b : C(ImplicitAtlas.Full.HA.stdSimplex q, Y))
    (c : C(ImplicitAtlas.Full.HA.stdSimplex r, Z)),
    (∀ k, leftVertex l k = rightVertex s k) →
      (assocMap X Y Z).comp (shuffleSimplex l.2 (shuffleSimplex l.1 a b) c) =
        cast (congrArg (fun n => C(ImplicitAtlas.Full.HA.stdSimplex n, X × (Y × Z)))
          (Nat.add_assoc p q r).symm)
          (shuffleSimplex s.2 a (shuffleSimplex s.1 b c)) := simplex_assoc
