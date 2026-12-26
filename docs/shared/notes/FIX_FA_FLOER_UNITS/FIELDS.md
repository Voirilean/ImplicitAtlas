# FIX_FA_FLOER_UNITS 审计（dq-worker-9）

记号：【现成】有库引理；【构造】纸面判断不缺前提，Lean 没写，写的时候仍可能出问题；【未核】我没有核实。
hR := ∀ t s, GA.UnitsAt (A.atlas t s).atlas.lab R

## ResolutionAtlasData (i)-(ii)
| 字段 | 由什么给出 | 状态 |
|---|---|---|
| toSemiMap | σ 与 SimpBase 的面映射 | 构造 |
| pullbackDiagram / pullbackAtlas / pullbackOrientation | 沿 f 重指标（Def 7.2.4 末段）；库里只有空流空间特例 | 构造 |
| pullback_fmodule, pullback_pinned | 定义即得；恒等识别 | 构造 |
| B, B_finite | X(t) 紧 + A(t,top) 覆盖性取有限子覆盖；t 不在支集取空集 | 构造 |
| B_invariant | 生成元上 H 作用自由（GeneratorAction.free），按轨道代表平移；不需要 H 有限 | 构造 |

## ResolutionChainData (iii)-(iv)
| 字段 | 由什么给出 | 状态 |
|---|---|---|
| subAtlasB, _index, _chartHomeo, _isRestriction | 子指标限制；覆盖性由槽 t 本身传到各层 | 构造 |
| augData.ident | A.identification 限制到 B | 构造 |
| augData.valid | `cl_valid`（XP/Completion/VirtualCycle/Strata/Restriction.lean，由 stratified_lifts 推出） | 现成 |
| augData.units | hR + 限制保持 label（IsRestriction 第 2 条） | 现成 |
| augData.restrValid / faceValid | `restrictionValid_of_isSubatlas`；覆盖来自低层槽与 face 识别 | 现成+构造 |
| augData.restrCycle / faceCycle | 固定 [E_α] 的积，需 hR（Γ 平均）；无现成存在性引理 | 构造 |
| augData.faceSign / obsFaceSign | 符号选取 | 未核 |
| augCoh, augObsCoh, augPushCoh, faceData, prodData, virtualPinned | §7.3 的相容律。AugmentedFlow.lean 明写 "They are not proved here"；存在性打包在 `SStarFModuleStatement`（同文件 184 行，经 data₀.units 带 hR），库里没有证它的定理 | 未核（符号与 EZ 相容） |
| obsLabel, _spec, _act | restr/face/prod/chartAct 保 labelAt，对分解归纳 | 构造 |
| cycle, cycle_invariant | hR；按 label 固定一个 | 构造 |
| relFModule, relIso, relSupp | augRel 平移；t 不在支集时层集为空 | 构造 |
| relAct, _one, _mul, chain_invariant | H 自由，按轨道 | 构造 |
| chainSystem, mu, mu_closed, d_chain | Pardon 7.5.5 归纳；可解性要求 ∂(f*ω)=[μ]，即 prod_law/face_law 与 flowSign 一致 | 未核（最深处） |
| bdFModule, bdIso, bdArrow, bdArrow_eq | augBd / augArrow | 构造 |
| coneIso, pair_class, coneIso_pinned | 有 Supp 守卫；虚链锥同调 ≅ R⊗Γ(o)，需 hR；流空间空时两边为 0 | 构造 |

## ResolutionFundamentalData (v)-(vi)
| 字段 | 由什么给出 | 状态 |
|---|---|---|
| obstruction, obsIso, obstructionPinned, obstruction_supp | augObs | 构造（pinned 律同上未核符号） |
| obstruction_strata | 层集含于 X 的层集，D.strataFinite | 构造 |
| replacement | 余纤维替换；库里无一般存在性定理，任意交换环上可做 | 构造 |
| sStarData, sStarData_eq | AugmentedFlow.sStar；SStarFModuleStatement 未证 | 构造 |
| lamSystem, pi_lamTilde, lamTilde_invariant, replacementAct* | π 满拟同构 + 余纤维提升；H 按轨道 | 构造 |
| const, constIso, const_vanish, const_prod, const_face | 常值模 R | 构造 |
| topVectorCycle, fundamentalCycle(_closed,_eq) | 顶层 [E_B]；t 不在支集取 0 | 构造 |
| fundamentalMap | 沿余纤维延拓；边界上积给 1·1=1、面给 1，与 H_0 相容 | 构造 |
| fundamental_to_one, fundamental_invariant | 有 Supp 守卫；H 自由 | 构造 |

## 特殊情形
- t 不在支集：带结论的字段都有 Supp 守卫，其余接受零对象。
- 在支集但流空间为空：锥同调为 0；障碍复形 H_0=R（层偏序有顶元）。
- 多层 strata：归纳处理；符号见上面的"未核"。
- H 非平凡：作用自由，按轨道。
- R 为零环：hR 成立，模条件全部平凡，没有字段要求非零。

## XT3_FLOER_KAN
| 项 | 结论 |
|---|---|
| F.face, face_id, face_comp, toSemiMap_face, twistedCoefficientAt_face | 沿面映射重指标；构造 |
| 边界/horn 的链、Q、[[E]] 延拓 | 相对版本的同一归纳；构造（符号同上未核） |
| **边界/horn 的图册拼接** | **说不清**，见下 |
| DegenerateDiagonalRegular → DegenerateDiagonalUnit F | 系数由 ω 决定；退化 2-单形给 c²=c，c=±1 故 c=1。纸面推理，未形式化 |

**说不清的那一处。** `PullbackIdentification` 对每个 (t,s) 单独要求 f*A ≅ A，不要求这些同构与
restr/face/prod 识别可交换；而 `CornerIdentification` 有 restr_trans、prod_restr、prod_assoc 等相容公理。
填充 ρ 在内部三元组上的图册要同时与边界给定图册相容、又逐层同构于 A。若边界数据的同构不自然，
我不知道填充是否存在（没有构造出反例，也没有证明）。论文里 f*A 就是拉回本身，没有这个问题。
建议：给 PullbackIdentification 补 h、θ 与 restr/face/prod 的自然性字段（只加强数据；
`FundamentalToOneRegression` 里无任何层，新字段平凡）。若要并入本卡，ownedPaths 加
Specs/Full/FA/ResolutionAtlasData.lean 和 Impl/Full/FA/FundamentalToOneRegression/Main.lean。

## 改动范围核对
- 四个文件无误；Basic.lean 六条投影都要加参数。
- UNIT、COEFF、TWISTED、COEFF_REDUCE、DESCENT 的目标里没有 ResolutionData/FaceData 的存在性断言；
  Lemma781/782/783 的 FB、F'、FR' 是全称量化的给定数据。不用改。
- EQ.CircleLocalizationStatement 已带同一前提。

## 检查
- PatchCheck.lean：新 Prop、六条新投影、两张新目标恰为其合取项。PASSED，job 75c7738e。
- UnitsCounterexample.lean 末尾：旧反例数据不满足 hR（premise_fails）；ℚ 上任意图册满足 hR（premise_rat）；
  更早的空流空间反例数据满足 hR，且已有 nonempty_resolutionData。PASSED，job ebd4251e。

## stubs 的问题
AGENTS.md 规定桩同样禁止 sorry/axiom。ResolutionExistence.Main 和 ResolutionKan.Main 里的两条定理
没有证明，写不出合规的桩。建议先直接跑 check 看服务器是否编译这两个目标；需要桩的话得你定办法。
