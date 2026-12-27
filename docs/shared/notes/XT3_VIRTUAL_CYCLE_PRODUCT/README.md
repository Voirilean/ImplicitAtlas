# XT3_VIRTUAL_CYCLE_PRODUCT：父会话已验证的草稿

来源：父卡 XT3_VIRTUAL_CYCLE_PRODUCT 的会话 44ecbb28。拆卡后这些文件不在主线，子卡需要时自行复制到
自己的目录。文献：Pardon, arXiv:1309.2370v6, §6.3。

| 文件 | 内容 | 单文件检查 |
| --- | --- | --- |
| Atlas.lean | 乘积隐式图册 `productAtlas`、`prodChart`、相容性 | c0f81953 PASSED |
| Deformation.lean | 形变空间乘积 `prodDeform` 及 supp / boundary / deformMap / 群作用相容 | 70c5c845 PASSED |
| Pairing.lean | (6.3.2) `partialProductMap`，含分量公式、transfer、restrict | c363060e PASSED |
| Induced.lean | (6.3.1) `relProd` 与 `relProd_restrict` | 079085ed PASSED |
| ProductData.lean | `prodIsProduct`、`prodData`、`prodFormula`（摘自合并检查，需加强后的 Spec） | 6019f5f1 PASSED |

草稿之间按 `...VirtualCycle.Product.{Atlas,Deformation,Pairing}` 互相 import。子卡只拥有自己的目录
（`Product/<Name>/`），复制后要改模块名和命名空间；只能 import 依赖卡已合并的模块。

## 各子卡还差什么

- DEFORM：Atlas 部分直接可用；Deformation.lean 要从 `productAtlas` / `prodChart` 推广到任意满足
  `IsProductCharts` 的 `(P, chart)`。所用的 `prodChart_*` 引理恰好对应 `IsProductCharts` 的字段。
  目标里的 `hom` 方向是 `deform P ≃ₜ deform A × deform B`，其逆要满足 `IsProductDeformMap`。
- PARTIAL：Pairing.lean 同样推广到任意 `(P, chart)`。
- INDUCED：把 Induced.lean 里的 `partialProductMap` / `productAtlas` 换成抽象的自然族即可。
- BOUNDARY：新工作。`virtualBoundaryArrow` 是单射，所以 `bd` 由边界方块唯一确定。
- SHEAF：新工作，量很小。`obj K := tensorCx (F₁ (p₁K)) (F₂ (p₂K))`；空紧集处两边都是零复形。
- ASSOC：新工作。链层严格结合律见
  `ImplicitAtlas.Impl.Full.HA.CrossAssoc.Homotopy.push_assoc_shuffle`；还需要 `HA.ezArrow` 在图层面的结合律
  （可复用同一套格路组合引理）。

## 号的约定

(6.3.2) 在链分量上的号是 `(-1)^{m |y| + dim E_A · e}`，`m = d + dim E_A`，`|y| = e + dim E_B - q`。
后一项是常数（与链次数无关），由扩充 (4.2.14)、`s_*` (4.2.12) 和 0 次定向积三处相容性决定。
