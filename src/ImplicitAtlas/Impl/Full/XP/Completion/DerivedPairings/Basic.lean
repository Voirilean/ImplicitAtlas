import ImplicitAtlas.Specs.Full.XP.ProjectStatementConvention
import ImplicitAtlas.Specs.Full.DR.RelativePairing
import ImplicitAtlas.Impl.Full.DR.FramedPartitions.Proof
import ImplicitAtlas.Impl.Full.DR.LocalDual.Laws
import ImplicitAtlas.Impl.Full.DR.DualSheaf.Proof
import ImplicitAtlas.Impl.Full.DR.DualTriangle.Proof
import ImplicitAtlas.Impl.Full.DR.DualNaturality.Proof
import ImplicitAtlas.Impl.Full.DR.CompactDuality.Proof
import ImplicitAtlas.Impl.Full.XP.TerminalAlgebra.DerivedModels.Proof

/-!
# DR.DerivedPairings: Pardon, A.9.11–12 and §5.4

Assembly of the previously proved parts:

* `XP.derived_models_proved` (field duality, resolutions, derived `Hom`, extension of scalars);
* `DR.FramedPartitions.proved` (existence and comparison of framed partitions);
* `DR.Frame.eval_change` (evaluation is compatible with changes of frames);
* `DR.DualSheaf.proved` (stalks of the dual sheaf and its restriction to closed subsets);
* `DR.CompactDuality.proved` (the comparison roof for a closed pair);
* `DR.DualTriangle.proved` and `DR.DualNaturality.proved` (the dual triangle and naturality).
-/

noncomputable section

namespace ImplicitAtlas.Impl.Full.XP.Completion.DerivedPairings

theorem compactPair (R : Type) [CommRing R] : ImplicitAtlas.Full.DR.compactPairStatement R := by
  intro X _ _ _ F
  obtain ⟨hex, hcmp⟩ := ImplicitAtlas.Full.DR.FramedPartitions.proved R X F
  refine ⟨hex, hcmp, fun S T a b M => ImplicitAtlas.Full.DR.Frame.eval_change a b M, fun M => ?_⟩
  obtain ⟨hstalk, hclosed⟩ := ImplicitAtlas.Full.DR.DualSheaf.proved R X F M
  exact ⟨hstalk, fun p => ⟨hclosed p, ImplicitAtlas.Full.DR.CompactDuality.proved R X F M p⟩⟩

theorem proved : ImplicitAtlas.Full.DR.DerivedPairings := by
  obtain ⟨hfield, hmodels⟩ := ImplicitAtlas.Full.XP.derived_models_proved
  refine ⟨hfield, fun R _ => ?_⟩
  obtain ⟨hres, hhom, hscalars⟩ := hmodels R
  obtain ⟨htri, hpair⟩ := ImplicitAtlas.Full.DR.DualNaturality.proved R
  exact ⟨hres, hhom, hscalars, compactPair R, ImplicitAtlas.Full.DR.DualTriangle.proved R,
    htri, hpair⟩

end ImplicitAtlas.Impl.Full.XP.Completion.DerivedPairings

end
