# XT3_FLOER_AUG_BDRY_CORNER_PROD 进度（因额度用完停下，未 finish）

本目录是现有源码副本，应放回 src/ImplicitAtlas/Impl/Full/FA/AugBoundaryCorner/Product/。

## 状态
- 单独过了平台 LEAN check：Chain, Rep, Vertex, Interchange, GeomAbs, Geom, Orient, Germ, PObs, PProd, Witness, Cycle, PValue, Assembly（Defs 是定稿陈述）。
- 未通过验证：Tail.lean、Final.lean、Main.lean。三者都没有 sorry。
  - Tail.lean：末段论证抽成对任意图册的引理 prod_tail。截到 `hresf` 之前约 2 分钟编完（只剩预期的未完目标）。
    原来的 hresf/hrr/hzPa 靠定义等价比对，编译不结束；现改为通用引理 tensor_restrict_apply，改完尚未得到编译结果。
  - Final.lean：主定理，末尾调用 prod_tail。拆分前的版本截到末段之前约 6 分钟编完，剩一处类型错误
    （p4 的 W，已加 `rw [eq_of_heq hW] at p4`，未复查）。拆分后的版本没编译过。
  - Main.lean：proved_of_transport 与 proved（用 TransportGeneral.proved），从未编译。

## 接手顺序
Tail → Final → Main 依次 check；过了再写 notes/<卡>.tex、review、finish。

## 踩过的坑
- 本环境 T2Space 实例搜索极慢：见 Final.lean 的 t2_normed；欧氏坐标用 toEuclidean。
- 整条大定理编不完时，截断证明并开 `set_option trace.profiler true in` 定位；set_option 要写在 doc comment 之前。
