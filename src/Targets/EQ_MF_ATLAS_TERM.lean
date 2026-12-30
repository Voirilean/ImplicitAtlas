import ImplicitAtlas.Specs.Full.EQ.LocalizationStatement
import ImplicitAtlas.Impl.Full.EQ.MFAtlasTerm.Main

open ImplicitAtlas.Full ImplicitAtlas.Full.EQ
open scoped Classical
set_option maxHeartbeats 6000000
set_option synthInstance.maxHeartbeats 2000000

theorem verify_EQ_MF_ATLAS_TERM :
  ∀ {I X : Type} [TopologicalSpace X] [CompactSpace X] [T2Space X]
    {ι : Type} [DecidableEq ι] [Fintype ι] {d : ℤ}
    (A : GA.Atlas X ι d) (Y : MFSet I) (Jdx R : Type) [CommRing R]
    (U V : Finset ι) (hr : AugmentedHorizontal Y Jdx ↥(VA.deform A U V))
    (hb : AugmentedHorizontal Y Jdx ↥(VA.boundaryPart A U V))
    (_ : hr.indexOrder = hb.indexOrder),
    ∃ T : MFAtlasTerm A Y Jdx R U V, T.rel.horiz = hr ∧ T.bd.horiz = hb :=
  @ImplicitAtlas.Full.EQ.MFAtlasTerm.exists_term
