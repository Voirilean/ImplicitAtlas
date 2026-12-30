import ImplicitAtlas.Specs.Full.EQ.LocalizationStatement
import ImplicitAtlas.Impl.Full.EQ.MFLocalPush.Main

open ImplicitAtlas.Full ImplicitAtlas.Full.EQ
open scoped Classical
set_option maxHeartbeats 6000000
set_option synthInstance.maxHeartbeats 2000000

theorem verify_EQ_MF_LOCAL_PUSH :
  ∀ {I X : Type} [TopologicalSpace X] [CompactSpace X] [T2Space X]
    {ι : Type} [DecidableEq ι] [Fintype ι] {d : ℤ} {A : GA.Atlas X ι d}
    {Y : MFSet I} {Jdx R : Type} [CommRing R] {units : GA.UnitsAt A.lab R}
    (M : MFAtlasAssembly A Y Jdx R units)
    (O : MFObstructionModel Y Jdx R A.lab Finset.univ),
    (∀ U : Finset ι, (M.term U U).rel.horiz.indexOrder = O.raw.horiz.indexOrder) →
    Nonempty (MFLocalPush M O) :=
  @ImplicitAtlas.Full.EQ.MFLocalPush.exists_local_push
