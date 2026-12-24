import ImplicitAtlas.Impl.Full.XP.TerminalAlgebra.SheafImages.FiniteFiberCover
import ImplicitAtlas.Impl.Full.XP.TerminalAlgebra.SheafImages.PartitionTuplePatches

open TopologicalSpace
open ImplicitAtlas.Full.HA

noncomputable section

namespace ImplicitAtlas.Full.XP.SheafImages

variable {R X : Type} [CommRing R] [TopologicalSpace X]

theorem verify_finiteFiber_tuple_patches : ∀ {V W : OpenCechCover X} (r : CoverRefinement V W)
    (hr : IsFiniteCechPartition r) {n : ℕ} (t : Fin n → V.ι),
    (⨆ u : {u : Fin n → W.ι // r.toFun ∘ u = t}, cechPatch W u.val) = cechPatch V t ∧
    ∀ (u v : {u : Fin n → W.ι // r.toFun ∘ u = t}), u ≠ v →
      cechPatch W u.val ⊓ cechPatch W v.val = ⊥ := by
  intro V W r hr n t
  exact finiteFiber_tuple_patches r hr t

end ImplicitAtlas.Full.XP.SheafImages
