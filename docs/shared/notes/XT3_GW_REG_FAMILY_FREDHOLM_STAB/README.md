# XT3_GW_REG_FAMILY_FREDHOLM_STAB 准备稿（仅供参考）

**性质**：这是领卡前写的准备代码，**没有经过本卡的 `finish` 验收**，不保证可直接用。目标声明
`FredholmParts.Stabilization := @…Fredholm.Stabilization.Basic.proved` 所需的装配文件 `Basic.lean` **还没写**。
请自行核对后取用，可以任意改写。

**环境**：Lean `leanprover/lean4:v4.16.0`；项目主线取检查当时（2026-12-31 至 2027-01-01 UTC）的版本；
上游依赖 `virtual-fundamental-class@#212`。

**建议路径**：`src/ImplicitAtlas/Impl/Full/GW/AtlasRegularity/GeometricFamily/Fredholm/Stabilization/<文件名>`。
各文件命名空间为 `…GeometricFamily.Fredholm.Stabilization.<模块名>`。

## 文件清单

“单独”指该文件原样作为一个 `scratch/` 文件做 `check --kind LEAN` 通过；“合并”指和别的模块拼成一个文件检查通过。

| 文件 | 行数 | sha256 前 12 位 | 检查方式与时间（UTC） | 主要内容 |
| --- | --- | --- | --- | --- |
| Target.lean | 837 | 402e4711548b | 单独，12-31 19:36 | `target_sq_of_smooth`：光滑目标截面落在 `TargetSq`（柱端按 e^{-s} 衰减） |
| Charts.lean | 112 | cf7f90680e69 | 单独，12-31 20:17 | `exists_chart`：给定覆盖 H 的纵向 model 与 chart |
| FamilyDbar.lean | 337 | 4c820e4533d9 | 单独，12-31 20:33 | `hasDerivAt_normalizedDbar_family`、`slice_deriv` |
| SpecL2.lean | 324 | 906c62ca34b2 | 单独，12-31 20:42 | `ae_identify`、`form_to_zero`：L² 收敛与 a.e. 辨认 |
| EtaSmooth.lean | 263 | 5cfafef7965c | 单独，12-31 21:02 | `target_form`：由 model target 构造输送后的光滑反线性截面 |
| NodeCont.lean | 367 | b86c39e24308 | 单独，12-31 21:20 | `section_continuous`：源侧 Sobolev 截面跨节点连续 |
| ModelLift.lean | 309 | 0ee95ae3e84c | 单独，12-31 22:26 | `lift_moving`：model 侧移动的提升 |
| ADomain.lean | 35 | 29c76bd6cd94 | 单独，12-31 22:29 | `exists_adomain`：由 `S.Same` 取规范化域 a、同构 e、参数与指数公式 |
| SectionC2.lean | 208 | 29d2b78fb352 | 单独，12-31 22:40 | `section_c2`：离节点 C² |
| Transport.lean | 163 | 77af8a013718 | 单独，12-31 22:49 | `deriv_transport` |
| DbarTransfer.lean | 63 | 9ef665a64aab | 单独，12-31 22:53 | `normalizedDbar_holo` |
| LambdaDeriv.lean | 329 | 563bdc7edb7b | 单独，12-31 23:11 | `exists_lambda_rep`、`hasDerivAt_rep`：λ 项的光滑表示与导数 |
| ModelTransport.lean | 131 | a9fafdc78362 | 单独，12-31 23:35 | `deriv_model_transport` |
| Local.lean | 183 | 51ebd2419ef4 | 单独，01-01 00:24（后又参与合并） | `local_rep` |
| Family.lean | 269 | 634f715bd65e | 合并，01-01 01:12 | `fam`、`family_at`、`v0`、`source_v0`：s ↦ exp(u_p, fld(ξ+sζ)) 在图表中的导数 |
| FamilyRoot.lean | 97 | 249cea7c9648 | 合并，01-01 01:12（改过签名后只做过合并检查） | `family_root`：含参隐函数（严格导数版） |
| Roots.lean | 310 | 365e8a24164f | 合并，01-01 01:12 | `exists_enum`、`central`、`transverse`、`moving_pts`：约束关联点及其一阶运动 |

合并检查的那一份是按 `Local, NodeCont, SectionC2, FamilyDbar, Family, FamilyRoot, Roots` 的顺序拼接的。

## 依赖顺序

- 除 `Roots.lean` 外，各文件之间互不 import（只 import 主线上已有模块）。
- `Roots.lean` import 了本目录的 `Family` 和 `FamilyRoot`，需要先把这两个文件放到建议路径下（或合并成一个文件）才能编译。

## 还缺什么

见 `DESIGN.md`：λ/残差装配、正则性、model 侧匹配、`Basic.lean`、笔记 `notes/<CODE>.tex`。这四步**都没有编译过任何代码**。

对命题本身的判断：按上述路线核对过假设，认为命题为真（切点约束去掉后仍满射）。这是人工判断，不是已编译的证明。
