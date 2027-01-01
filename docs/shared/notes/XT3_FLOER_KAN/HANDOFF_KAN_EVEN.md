# XT3_FLOER_KAN_EVEN 交接（粘合那一半）

放卡原因：面限制（字面限制 `F.face`）已转到卡 `XT3_FLOER_FACE_DATA`（进行中），
完成后本卡只剩相对粘合 `boundaryLifting π`。下面是已有与缺的部分。

## 已有（各文件单独 `check --kind LEAN` 通过，未做整卡验收）

原路径 `src/ImplicitAtlas/Impl/Full/FA/KanEven/Rel/`，副本在本目录：

| 副本 | 主要声明 | 内容 |
|---|---|---|
| `KanEvenRel_Lift.lean` | `exists_lift_rel`, `bdry_push_general` | 相对版 `SystemLift.exists_lift`：在向下封闭且 `H` 不变的子集 `S` 上给定链系统，延拓到全体 |
| `KanEvenRel_Lambda.lean` | `chainSystemSigned_rel` | 相对带符号 augmented chain system（Def. 7.5.3(iv)）。import `KanEven.Rel.Lift`，搬家时改路径 |
| `KanEvenRel_Cofibrant.lean` | `rel_cofibrantReplacement`, `exists_equivariant_rel`, `PhiRel` 系列 | 相对 cofibrant replacement |
| `KanEvenRel_Fund.lean` | `fundamental_rel` | 相对 `fundamentalMap` |

这四个文件不依赖面限制模块。它们的输入是抽象假设（`data`、`coh`、`faces`、`prods`、
`S` 上的已给数据），还没有在真实的边界数据 `b : LiftBoundary π σ` 上实例化过。

## 目标陈述草稿（均为 `sorry`，未证）

- `exists_chain_glue`：给定 `b`，构造 `d : ResolutionChainData E A ω n R`，
  底映射取 `σ`，各真面的链层限制等于 `b.part`。
- `exists_fund_glue`：在此之上补出 fundamental 层，得到 `ResolutionData`。

两条都带假设 `(∀ g : H, Even (E.gen.gr g)) ∨ (2 : R) = 0` 和 `UnitsAt`。
接口见同目录 `KanEven_Interface.lean`（`ResolutionChainFaceData`、`resolutionProj`）。

## 缺什么

对照 `AUDIT.md` 第 2 节第 3 步：

1. 边界数据的相容性：由 `b.part` 在各真面上的数据拼出 `t.n < n` 部分
   （子图册 `B`、`obsLabel`、`cycle`、`augData` 在公共面上一致）。
2. `GlueAtlas`：`t.n = n` 处的子图册与增广数据，在 `t.n < n` 上取给定值。
3. `GlueModules`：`relFModule`、`bdFModule`、`bdArrow`、`obstruction`、`sStarData`、
   `const`、`relAct` 及各 pinning 字段。
4. `GlueLambda` / `GlueCofibrant` / `GlueLift` / `GlueFund`：把上面四个代数模块
   接到第 2、3 步的具体对象上。
5. `HornOfBoundary`（`boundaryLifting → hornLifting`）：同目录已有
   `HornOfBoundary.lean`。

## 估计拆法（估计，未验证）

- A：边界数据拼合 + `GlueAtlas`（几何，量最大）。
- B：`GlueModules` + `GlueLambda`。
- C：`GlueCofibrant` + `GlueLift` + `GlueFund` + 装配。

合计估计 5000 行以上。A 依赖 `FACE_DATA` 合入后的具体定义。

## 奇偶性

只在链系统与 lift 的符号处使用，见下节。奇分次且 `2 ≠ 0` 时字面限制有反例
（`AUDIT.md` Finding B），`XT3_FLOER_KAN_ODD` 已取消。

依据：`/workspace/vl-grab/audit/w3-kan-review.md` §2 第 4 步与 §6（手算，未经 Lean 验证）。

## 问题出在哪里

(7.5.1) 的链方程右端，积项带符号 `(−1)^{k + gr(p)}`（依赖起点生成元 `p` 的次数），
面项带符号 `(−1)^{k}`。构造 `H` 等变的 `λ`、`λ̃` 时，要把在轨道代表 `p` 上选好的值
平移到 `h·p`。面映射与 `H` 严格交换，积映射也与 `H` 交换，唯一不平凡的是系数：
`gr(h·p) = gr(h) + gr(p)`。

## 两种情形下的同一个引理

需要的只是一条：对所有 `h : H`、生成元 `p`、整数 `k`，在 `R` 中

    (−1 : R)^{k + gr(h·p)} = (−1 : R)^{k + gr(p)}.

- 情形一 `∀ g : H, Even (gr g)`：指数之差是偶数 `gr(h)`，而 `(−1)^{偶数} = 1`。
- 情形二 `(2 : R) = 0`：`−1 = 1`，两边都等于 1。

因此目标里的析取假设只在这一个引理里做一次分类讨论，之后的归纳不再区分两种情形：
平移后的边界数据与直接在 `h·p` 上写出的边界数据相等，可以严格等变地选提升
（沿轨道代表定义，再用 `H` 在轨道上的自由性保证良定义）。

奇 `gr(h)` 且 `2 ≠ 0` 时上式变号，导出 `2·face λ = 0`，这正是反例机制
（见复核 §2–§4）；本卡不处理那一半。

## 面限制与奇偶无关

`FaceData.lean` 的字面限制只沿单纯形面映射拉回，不改变生成元和 `H` 作用，
所以不需要任何奇偶假设。奇偶只在相对粘合（`boundaryLifting π`）中使用。
