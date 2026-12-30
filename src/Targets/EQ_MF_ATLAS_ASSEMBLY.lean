import ImplicitAtlas.Specs.Full.EQ.LocalizationStatement
import ImplicitAtlas.Impl.Full.EQ.MFAtlasAssembly.Main

open ImplicitAtlas.Full ImplicitAtlas.Full.EQ
open scoped Classical
set_option maxHeartbeats 6000000
set_option synthInstance.maxHeartbeats 2000000

theorem verify_EQ_MF_ATLAS_ASSEMBLY :
  ∀ {I X : Type} [TopologicalSpace X] [CompactSpace X] [T2Space X]
    {ι : Type} [DecidableEq ι] [Fintype ι] {d : ℤ}
    (A : GA.Atlas X ι d) (Y : MFSet I) (Jdx R : Type) [CommRing R]
    [o : LinearOrder Jdx] (units : GA.UnitsAt A.lab R),
    ∃ M : MFAtlasAssembly A Y Jdx R units, ∀ U V : Finset ι,
      (M.term U V).rel.horiz.indexOrder = o ∧
      (M.term U V).bd.horiz.indexOrder = o :=
  @ImplicitAtlas.Full.EQ.MFAtlasAssembly.exists_assembly
