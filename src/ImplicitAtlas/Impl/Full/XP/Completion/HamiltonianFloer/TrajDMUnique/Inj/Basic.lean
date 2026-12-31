import ImplicitAtlas.Specs.Full.HF.TrajDMUniqueSplit
import ImplicitAtlas.Impl.Full.XP.Completion.HamiltonianFloer.TrajDMUnique.Inj.TupleInj

/-!
# Entry Point for `XT3_HF_TRAJ_DM_UNIQUE_INJ`

Exports `proved : ImplicitAtlas.Full.HF.TrajDMUniqueSplit.CrossRatioInjectivityStep`.
-/

noncomputable section

namespace ImplicitAtlas.Impl.Full.XP.Completion.HamiltonianFloer.TrajDMUnique.Inj.Basic

theorem proved : ImplicitAtlas.Full.HF.TrajDMUniqueSplit.CrossRatioInjectivityStep :=
  ⟨ImplicitAtlas.Impl.Full.XP.Completion.HamiltonianFloer.TrajDMUnique.Inj.threeMarkMapExistsUnique,
   fun _n hn =>
     ImplicitAtlas.Impl.Full.XP.Completion.HamiltonianFloer.TrajDMUnique.Inj.canonicalCrossRatioTuple_injective hn⟩

end ImplicitAtlas.Impl.Full.XP.Completion.HamiltonianFloer.TrajDMUnique.Inj.Basic
