# XT3_FLOER_AUG_BDRY_FACE 归约第二版

SID c52901ea-f4b1-47f7-b143-75117cd60543。已通过受保护实现与独立调用的远端 Lean 检查。原卡未集成。

## 与旧稿的对应关系

第一版完整记录及 SHA-256 见 Checkpoint-c52901ea.md。第一版 Top-c52901ea.lean 与 Evidence-c52901ea.txt 保留。第二版复用 Base、Values、Combined、Support 与 StageCheck 原文件，改用下表 v2 的 Top、笔记、审阅和证据。原 Top 的第 674–683 行移除 first 和两个未执行分支，只保留第一分支的三步。笔记改为按已使用的支撑论证解释边界消失。

原作业 2b4011c6-68b7-4df0-9cc8-04341385b0f3 与新作业 a2734b91-7087-421e-a2f2-fe1b4a5ef721 均为 scratch/Stage.lean 的 LEAN 检查，均 PASSED。卡属文件警告由 12 降至 0，导入依赖的回放警告另计。两份原作业日志保存在该 SID 本地目录，字节数、哈希、偏移与关键行见 Evidence-v2-c52901ea.txt。

## 证明范围

from_corner 的完整类型为 ImplicitAtlas.Full.FA.AugmentedCoherence.CornerValue.CornerValueStatement → ImplicitAtlas.Full.FA.AugmentedCoherence.AugBoundaryClass.FaceResidueStatement。

'ImplicitAtlas.Full.FA.AugBoundaryFace.from_corner' depends on axioms: [propext, Classical.choice, Quot.sound]

上游 XT3_FLOER_AUG_BDRY_CORNER_VALUE 仍 BLOCKED，锁定目标第 4 行缺少 AugBoundaryCorner.Value.Main。须待其真正集成后，方可在本卡 Main 中以真实 ImplicitAtlas.Impl.Full.FA.AugBoundaryCorner.Value.proved 实例化 from_corner，交付无条件 ImplicitAtlas.Full.FA.AugBoundaryFace.proved 并进行正式 finish。

## 第二版清单

| 共享稿 | 目标位置 | SHA-256 |
| --- | --- | --- |
| Base-c52901ea.lean | Base.lean | 068fd925ee78069830dad8cd037df86ff86f9cbe60eea39fdf0e6c91360f6a7b |
| Values-c52901ea.lean | Values.lean | a5bffd16fee5e9914f4e18e27dac7327228ba8224b4389f5cd45f2e8b2ffcc4f |
| Combined-c52901ea.lean | Combined.lean | 56372a3b41c91ba6b953a5b4ee654a580b235f512eba6cc34e8625a32e548389 |
| Support-c52901ea.lean | Support.lean | 6b774a7639f08f345f5a3d173f698f831528b22d2ba84c25ca755d34c092dbcb |
| Top-v2-c52901ea.lean | Top.lean | 9e63c73434a8d4243159abfc4e28e5df35b059ec153859e26daa2b56d29e45fa |
| StageCheck-c52901ea.lean | scratch/Stage.lean | c042e7a955a4256d4cd6beff2d5cdeefb43c05ce0ef30aeadeba79a30852d137 |
| note-v2-c52901ea.tex | notes/XT3_FLOER_AUG_BDRY_FACE.tex | 63267cf13ba8ab358e7a39ae60837b7301ccf5b00524e14f53977dddb8723cc9 |
| review-v2-c52901ea.md | review.md | 0bcf3c14057a497bc2c8b1a84f9986437a770cc61c7c3bed9931a4b13d9cfc51 |
| Evidence-v2-c52901ea.txt | Evidence-v2.txt | a9375ed26232248f902c041d36a739c0a1bc100d79d9581304471fe6b891787e |
