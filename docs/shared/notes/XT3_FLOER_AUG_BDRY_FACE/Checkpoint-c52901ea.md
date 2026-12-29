# XT3_FLOER_AUG_BDRY_FACE 续接说明 c52901ea

专属 SID c52901ea-f4b1-47f7-b143-75117cd60543。当前仅为工作稿。锁定目标 SHA256 为 4d6f65eff38c06fade463afbd24007a1f4914de3a995177d08ac7d781f3b0eec，第 3 行 AugBoundaryStratum.Main 已在主线；第 4 行 AugBoundaryCorner.Value.Main 在该会话读取为 HTTP 404。正式验收必须等待真实模块，不能补桩、改目标或声明假设充作定理。

在卡属目录 src/ImplicitAtlas/Impl/Full/FA/AugBoundaryFace/ 下依次使用本共享目录各模块的 c52901ea 后缀副本，去掉 -c52901ea 后缀恢复 Lean 文件名。只取 Base、Values、Combined、Support 和最新的归约文件。不要一起使用共享目录旧稿或另引同名定义。Stage75300 是首次装配尚未通过的历史稿。共享 note-c52901ea.tex 与 review-c52901ea.md 是工作稿，供核对和修订。

数学路径见笔记。核心归约 from_corner 的完整类型是原始 CornerValueStatement → FaceResidueStatement。前提是上游卡的真实目标，本卡仍需以其主线证明实例化归约，交付无条件定理 ImplicitAtlas.Full.FA.AugBoundaryFace.proved。未取得该主线证明前不可报已集成。

## 当前依赖证据

2026-12-29 14:17 UTC 复查。XT3_FLOER_AUG_BDRY_CORNER_VALUE 的 Closure 与 P1 完成，STEP 为 BLOCKED。STEP 依赖中 STEP_ALG 与 STEP_FINAL 已完成，STEP_CORNER 仍 ACTIVE。项目检索 StepStatement、CornerValueStatement 所得主线角点声明只有定义。闭性和长度一的值不足以代替任意 p 及 p+1 的值。

真实上游卡的 targetCode 指定其导出声明为 ImplicitAtlas.Impl.Full.FA.AugBoundaryCorner.Value.proved。待其正式集成后，再在本卡 Main.lean 导入本卡 Top 模块与该真实模块，在命名空间 ImplicitAtlas.Full.FA.AugBoundaryFace 中以 from_corner 作用于上述声明，给出完全无条件的 proved，按锁定目标执行验收。此处只记录后续步骤，未写入缺失导入。
