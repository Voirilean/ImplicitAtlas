import ImplicitAtlas.Impl.Full.XP.TerminalAlgebra.SheafImages.FiniteFiberCover
import ImplicitAtlas.Impl.Full.XP.TerminalAlgebra.SheafImages.PartitionTupleSections

open TopologicalSpace
open ImplicitAtlas.Full.HA

noncomputable section

namespace ImplicitAtlas.Full.XP.SheafImages

variable {R X : Type} [CommRing R] [TopologicalSpace X]

theorem verify_finiteFiber_tuple_glue : ∀ (F : OpenModule R X) (hF : OpenSheafCondition F)
    {V W : OpenCechCover X} (r : CoverRefinement V W)
    (hr : IsFiniteCechPartition r) {n : ℕ} (t : Fin n → V.ι)
    (d : ∀ u : Fin n → W.ι, F.obj (cechPatch W u)),
    ∃! s : F.obj (cechPatch V t),
      ∀ (u : {u : Fin n → W.ι // r.toFun ∘ u = t})
        (h : cechPatch W u.val ≤ cechPatch V t),
        F.res (cechPatch V t) (cechPatch W u.val) h s = d u.val := by
  intro F hF V W r hr n t d
  exact finiteFiber_tuple_glue F hF r hr t d

end ImplicitAtlas.Full.XP.SheafImages
