# XT3_FLOER_KAN_EVEN：C2（链层之后的补全）分析

## 结论
1. 不带边界的 C2 对所有 n 成立，单文件 `check --kind LEAN` 通过（未做整卡验收），见本目录 `KanEven_Extend.lean`：
   `chain_extends : (∀ g, Even (E.gen.gr g)) ∨ (2:R)=0 → ∀ d : ResolutionChainData E A ω n R, ∃ τ : ResolutionData E A ω R n, τ.toResolutionChainData = d`。
   定理陈述里没有单位元、H 自由之类的额外前提。
2. 父卡的 n=0 不需要新东西：已合入的 `ResolutionExistence.exists_resolutionData` 在只有单位元前提时就给出任意胞腔上的数据。
3. 还没做的是带边界的 C2：补出的 τ 在每个面上要严格等于给定的 `b.part`。`chain_extends` 不给这一点（(v)–(vi) 各项是任意选的）。

## 依赖 d 的字段
| 字段 | 与 d 绑定的方式 | 来源 |
|---|---|---|
| obstruction, obsIso, obstructionPinned | obj 同构于 augObs(d.augObsCoh)；面/积映射由 d.faceData、d.prodData 固定 | `FM.obstruction` / `FM.obsF` / `FM.obstructionPinned`；比较同构取 `Iso.refl` |
| obstruction_supp / _strata | 由支撑性质推出 | `augmented_isZero_of_not_supp` + `suppOfZero` |
| sStarData(_eq) | 由 d.relIso 与 `FM.push` 唯一确定 | `d.virtualPinned` + `push_face` / `push_prod` |
| replacement, replacementAct* | 只要求 π 与障碍模上的作用相容 | `AugmentedCoherence.act`（用 d.relAct_pinned、d.augData_seed_act、d.chain_invariant），再 `CofibrantExists.exists_equivariant` |
| lamSystem, pi_lamTilde, lamTilde_invariant | 沿 π 提升 s_*(d.chainSystem) | `KanEven.Rel.exists_lift_rel`（S 取空） |
| const … fundamental_invariant | 由上面各项决定可选范围 | `AugmentedCoherence.fundamental` |

奇偶 / 2=0 前提只用在提升 λ 这一步。已合入的 `SystemLift.exists_lift` 没有 2=0 分支，所以这里必须用相对版。

## 最小例子
空模空间、单轨道、R=ℤ/2 这些都是上面全称定理的实例（ℤ/2 时 2=0 直接满足），没有另外手算。
这只说明“有链层 d 就能补全”；链层 d 本身存在（C1）不在本分析范围内。

## 带边界版本要查的点
1. 字面相等依赖卡 `XT3_FLOER_FACE_DATA` 公开的 `FaceData.restrictData` 的实际定义，合入前写不出来。
2. 边界三元组上的障碍模必须直接用 `b.part` 的对象，内部三元组用典范对象，跨两者的面/积映射经 obsIso 搬运。（未验证）
3. 群作用的钉法是“存在图卡作用 φ”。φ 的唯一性已有主线引理 `ResolutionPinning.IsChartAct.unique`（需 `inc` 单射）。
   还没验证的是：全局 φ 限制到面上以后是否满足该面数据的 `IsChartAct`，从而与 `b.part` 里的 φ 相等。
4. λ、余纤维替换、基本映射的相对版引理已有（`KanEvenRel_*.lean`），但只在抽象假设下编过，没有接到真实的 `b` 上。

## 建议的拆法
C1（带边界的链层粘合）+ C2（带边界的补全，陈述草稿见 `KanEven_GlueStubs.lean.txt` 的 `exists_fund_glue`）。
`chain_extends` 可作为 C2 的 n=0 情形和内部构造的模板。两张都应在面限制卡合入后直接用 `restrictData` 书写。
