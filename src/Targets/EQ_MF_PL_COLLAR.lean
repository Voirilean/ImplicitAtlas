import ImplicitAtlas.Specs.Full.EQ.ManifoldFaces
import ImplicitAtlas.Impl.Full.EQ.MFPLCollar.Main

open ImplicitAtlas.Full ImplicitAtlas.Full.EQ
open scoped Classical
set_option maxHeartbeats 6000000
set_option synthInstance.maxHeartbeats 2000000

theorem verify_EQ_MF_PL_COLLAR :
  ∀ (M : PLCellsData), M.IsPLCells →
    let B := M.emb '' {x : M.space | M.strat x ≠ M.top}
    let ins := fun (r : ℝ) (v : Euc M.amb) => (Fin.cons r v : Euc (M.amb+1))
    let W : Set (Euc (M.amb+1)) :=
      (ins 0 '' M.carrier) ∪ {v | ∃ x ∈ B, ∃ t ∈ Set.Icc (0 : ℝ) 1, v = ins t x}
    ∃ e : PLEquiv (Subtype.val : W → Euc (M.amb+1))
        (Subtype.val : M.carrier → Euc M.amb),
      ∀ (v : W) (x : Euc M.amb), x ∈ B → v.val = ins 1 x → (e.toEquiv v).val = x :=
  @ImplicitAtlas.Full.EQ.MFPLCollar.proved
