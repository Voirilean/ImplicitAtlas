# XT3_GROMOV_WITTEN_DM_CLASSIFY

Contract-Coverage: complete

Declarations: ImplicitAtlas.Impl.Full.GW.DMClassify.Basic.topologies, ImplicitAtlas.Impl.Full.GW.DMClassify.Basic.proved

Assumptions: 原合同中的任意拓扑空间 X，D : GraphMetrics X 及 D.DMCompatible。第一项对任意 g、k 和满足 CurvePatchHolomorphic 的 P 成立，第二项允许任意 g、n、r、σ。最终定理与锁定目标的量词及两个合取分量逐字比对一致。未改动规格、目标或上游模块。

Tests: LEAN 4fb32bf4-a05d-4e46-98ec-dfef8aae1c41 PASSED，SOURCE PASSED。目标 SHA256 ee3fde073b141028d3dd19712c57f13677fde3711f105fe0e294aa5a0a5962f5。Basic.lean SHA256 fbfeafb4293bad7f3b9d2980b134f8ce97b092df849c2a5154b55388fcd29594。笔记 SHA256 f1728c87dd400e9a6f1b70bc4def61c6d74fe04e221eec6c2fbb09e2e2e3f1eb。

按 Pardon 定义 9.1.1、9.1.3 与公式 (B.1.9) 核对。相容条件中的图册给出紧性和开映射，paired_lift 将底覆盖提升到总空间。两次紧空间到 Hausdorff 空间的连续恒等映射给出拓扑相等。任意全纯图的连续性随之成立。另选万有图册，用 atlas_of_cover 在原度量上建立比较，继而用 all_changes、Label.descend、reorder_cont 得到重排连续性。这里未混同两个图册。取 ℓ = r 的论证包含 r = 0。非稳定范围按上游 AssemblyContract.Stability 的用法显式 open private 引入 NoLoss.Rigid.Basic 中已证的 stableRange_of_isStable，由稳定代表排除定义域中的点。
