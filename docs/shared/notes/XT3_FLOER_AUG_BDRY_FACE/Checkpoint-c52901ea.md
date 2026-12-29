# XT3_FLOER_AUG_BDRY_FACE 续接说明 c52901ea

专属 SID c52901ea-f4b1-47f7-b143-75117cd60543。当前仅为工作稿。锁定目标 SHA256 为 4d6f65eff38c06fade463afbd24007a1f4914de3a995177d08ac7d781f3b0eec，第 3 行 AugBoundaryStratum.Main 已在主线；第 4 行 AugBoundaryCorner.Value.Main 在该会话读取为 HTTP 404。正式验收必须等待真实模块，不能补桩、改目标或声明假设充作定理。

在卡属目录 src/ImplicitAtlas/Impl/Full/FA/AugBoundaryFace/ 下依次使用本共享目录各模块的 c52901ea 后缀副本，去掉 -c52901ea 后缀恢复 Lean 文件名。只取 Base、Values、Combined、Support 和最新的归约文件。不要一起使用共享目录旧稿或另引同名定义。Stage75300 是首次装配尚未通过的历史稿。共享 note-c52901ea.tex 与 review-c52901ea.md 是工作稿，供核对和修订。

数学路径见笔记。核心归约 from_corner 的完整类型是原始 CornerValueStatement → FaceResidueStatement。前提是上游卡的真实目标，本卡仍需以其主线证明实例化归约，交付无条件定理 ImplicitAtlas.Full.FA.AugBoundaryFace.proved。未取得该主线证明前不可报已集成。

## 当前依赖证据

2026-12-29 14:17 UTC 复查。XT3_FLOER_AUG_BDRY_CORNER_VALUE 的 Closure 与 P1 完成，STEP 为 BLOCKED。STEP 依赖中 STEP_ALG 与 STEP_FINAL 已完成，STEP_CORNER 仍 ACTIVE。项目检索 StepStatement、CornerValueStatement 所得主线角点声明只有定义。闭性和长度一的值不足以代替任意 p 及 p+1 的值。

真实上游卡的 targetCode 指定其导出声明为 ImplicitAtlas.Impl.Full.FA.AugBoundaryCorner.Value.proved。待其正式集成后，再在本卡 Main.lean 导入本卡 Top 模块与该真实模块，在命名空间 ImplicitAtlas.Full.FA.AugBoundaryFace 中以 from_corner 作用于上述声明，给出完全无条件的 proved，按锁定目标执行验收。此处只记录后续步骤，未写入缺失导入。

## 通过远程 Lean 检查的唯一版本（2026-12-29 14:23 UTC）

作业 2b4011c6-68b7-4df0-9cc8-04341385b0f3，LEAN scratch/Stage.lean，PASSED，服务退出码 0。原请求遇 HTTP 502 后只续查 log --follow，日志有平台 Attempt #2，未重复提交。工具链 leanprover/lean4:v4.16.0，virtual-fundamental-class@#212。五个卡属模块均已 Built。Top 的未执行备选分支产生 12 条 linter 警告（第 678–683 行，每行各两条）。保留原字节以便复验。明细见 Evidence-c52901ea.txt。

已核验声明 ImplicitAtlas.Full.FA.AugBoundaryFace.from_corner，输入 ImplicitAtlas.Full.FA.AugmentedCoherence.CornerValue.CornerValueStatement，结果 ImplicitAtlas.Full.FA.AugmentedCoherence.AugBoundaryClass.FaceResidueStatement。独立调用和公理核验见 StageCheck-c52901ea.lean。仅 propext、Classical.choice、Quot.sound。原卡的无条件 proved 和正式 finish 仍待真实上游。14:23 UTC 复核 VALUE 仍 BLOCKED，读取 Value/Main.lean 仍 404。本会话 ACTIVE，无未决作业。不可把历史 Stage75300 或 StageF04 当作通过版本。

### 文件清单与 SHA-256

共享文件名 → 会话内文件名。前五项位于卡属 AugBoundaryFace 目录。

- Base-c52901ea.lean → Base.lean  068fd925ee78069830dad8cd037df86ff86f9cbe60eea39fdf0e6c91360f6a7b
- Values-c52901ea.lean → Values.lean  a5bffd16fee5e9914f4e18e27dac7327228ba8224b4389f5cd45f2e8b2ffcc4f
- Combined-c52901ea.lean → Combined.lean  56372a3b41c91ba6b953a5b4ee654a580b235f512eba6cc34e8625a32e548389
- Support-c52901ea.lean → Support.lean  6b774a7639f08f345f5a3d173f698f831528b22d2ba84c25ca755d34c092dbcb
- Top-c52901ea.lean → Top.lean  9bf7761f4e18789de56a85760ce211af51b121c1413855f000f233d3ffeb2ae0
- StageCheck-c52901ea.lean → scratch/Stage.lean  c042e7a955a4256d4cd6beff2d5cdeefb43c05ce0ef30aeadeba79a30852d137
- note-c52901ea.tex → notes/XT3_FLOER_AUG_BDRY_FACE.tex  979e14421f6d5612e21250de83de705acf648028549acdf685073e91ee051bf0
- review-c52901ea.md → review.md  26e3bd85d5932f6821f734f11e58972ddf2e3b4938194a50ebe8302dbe9079d5
- Evidence-c52901ea.txt → Evidence.txt  401097ceed1a09d0d4dd5d9e3c82a49a16e8fe320e148c3ae234936fcaf61d94
