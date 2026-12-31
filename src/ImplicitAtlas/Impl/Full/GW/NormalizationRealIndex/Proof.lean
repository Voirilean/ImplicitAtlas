import ImplicitAtlas.Impl.Full.GW.NormalizationRealIndex.Combine
import ImplicitAtlas.Impl.Full.GW.NormalizationIndexParts.FrameExistence.Basic
import ImplicitAtlas.Impl.Full.GW.NormalizationIndexParts.FrameDegree.Basic
import ImplicitAtlas.Impl.Full.GW.NormalizationIndexParts.OperatorExistence.Basic
import ImplicitAtlas.Impl.Full.GW.NormalizationIndexParts.KernelComparison.Basic
import ImplicitAtlas.Impl.Full.GW.NormalizationIndexParts.CokernelComparison.Basic

namespace ImplicitAtlas.Full.GW.NodalIndex

theorem normalization_real_index : NormalizationRealIndexStatement :=
  reduce_normalization_real_index
    (@ImplicitAtlas.Impl.Full.GW.NormalizationIndexParts.FrameExistence.Basic.proved)
    (@ImplicitAtlas.Impl.Full.GW.NormalizationIndexParts.FrameDegree.Basic.proved)
    (@ImplicitAtlas.Impl.Full.GW.NormalizationIndexParts.OperatorExistence.Basic.proved)
    (@ImplicitAtlas.Impl.Full.GW.NormalizationIndexParts.KernelComparison.Basic.proved)
    (@ImplicitAtlas.Impl.Full.GW.NormalizationIndexParts.CokernelComparison.Basic.proved)

end ImplicitAtlas.Full.GW.NodalIndex
