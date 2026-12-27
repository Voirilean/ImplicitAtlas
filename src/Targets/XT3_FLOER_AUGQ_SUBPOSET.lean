import ImplicitAtlas.Impl.Full.FA.AugmentedCoherence.AugQiso.Subposet
import ImplicitAtlas.Specs.Full.HA.HomotopyTensor

noncomputable section

open CategoryTheory
open ImplicitAtlas.Full

theorem verify_XT3_FLOER_AUGQ_SUBPOSET :
  ∀ {R : Type} [CommRing R] {S : Type} [PartialOrder S] [Fintype S] (F : HA.Diagram R S) (m : S),
    (∀ (a b : S) (h : a ≤ b), ¬ b ≤ m → ∀ q : ℤ, Subsingleton ((F.obj a b h).homology q)) →
    (∀ (a b b' : S) (h : a ≤ b) (h' : a ≤ b') (r : b' ≤ b), b ≤ m →
      HA.isQuasiIso (F.map h h' le_rfl r)) →
    HA.isQuasiIso (HA.vertexIncl F m) :=
  @ImplicitAtlas.Full.FA.AugmentedCoherence.AugQiso.vertexIncl_quasiIso_of_acyclic

end
