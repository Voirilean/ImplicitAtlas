import Mathlib
import ImplicitAtlas.Specs.PhaseOne
import ImplicitAtlas.Specs.Full.DM.UniversalChart
import ImplicitAtlas.Specs.Full.DM.ForgetStabilize

noncomputable section
namespace ImplicitAtlas.Full.DM

variable {n r : ℕ} {C D : Type} (l : Fin n ⊕ Fin r → C) (σ : Equiv.Perm (Fin r))
example (i : Fin n) : reorderAux l σ (Sum.inl i) = l (Sum.inl i) := rfl
example (j : Fin r) : reorderAux l σ (Sum.inr j) = l (Sum.inr (σ.symm j)) := rfl
example (p : C → D) : retained (reorderAux l σ) p = retained l p := rfl

end ImplicitAtlas.Full.DM
end
