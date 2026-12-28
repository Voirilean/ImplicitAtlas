# XT3_FLOER_AUG_BDRY_FACE 交接：面层残量陈述的三段归约（已机器核对）

会话 `893ca94e-04a2-44f5-aec4-cb752e79c8df`（hlxy）停笔记录。本文只做两件事：
(1) 说明本卡当前的**结构性阻塞**；(2) 把 `FaceResidueStatement`（Pardon arXiv:1309.2370v6,
(7.2.5)）拆成三条**互相独立、可并行**的陈述，并给出机器核对过的装配层。DRAFT.md 的符号核对与
「主证明」一节仍然有效，本文不重复。

## 1. 阻塞原因（不是命题有误）

卡 `XT3_FLOER_AUG_BDRY_FACE` 的 `dependsOn` 只有 `XT3_FLOER_AUG_BDRY_ALG`，但它的证明必须用两个
兄弟卡的产物：

* **E3 = `ResiduePointStatement`**：余维 1 闭层上残量的逐点判别。它不是任何卡的目标，目前只存在于
  STRATUM 会话草稿：`docs/shared/notes/XT3_FLOER_AUG_BDRY_STRATUM/Export.lean`（陈述，命名空间
  `ImplicitAtlas.Full.FA.AugBoundaryStratum`）与 `Detect.lean` 末尾的 `residuePoint`（证明草稿）。
* **`CornerValueStatement`**：`XT3_FLOER_AUG_BDRY_CORNER_VALUE` 的目标（定义已在主线
  `Impl/Full/FA/AugBoundaryCorner/Defs.lean`），该卡仍在活跃会话中，且 p ≥ 2 的角点切除还有缺口
  （见 `docs/shared/notes/XT3_FLOER_AUG_BDRY_CORNER_VALUE/README.md`）。

主线里没有可 import 的模块，所以本卡在兄弟卡合并前被领取就无法完成。维护卡
**`FIX_XT3_FLOER_AUG_BDRY_PROD_DEPS`**（MAINTENANCE，READY，优先级 2100）已经存在，方案正是给
FACE 补 `dependsOn`：`XT3_FLOER_AUG_BDRY_STRATUM` 与 `XT3_FLOER_AUG_BDRY_CORNER_VALUE`，并在
`src/Targets/XT3_FLOER_AUG_BDRY_FACE.lean` 里补 import（`AugBoundaryStratum.Main`、
`AugBoundaryCorner.Value.Main`）把前置关系机器锁定。**不要重复发布同用途的维护卡**；该维护卡目前
因目标卡处于活跃会话而无法领取，所以本会话选择放弃领取、把卡放回。

## 2. 三段归约（机器核对通过）

把 `FaceResidueStatement` 拆成三条陈述。记 `s := ⟨faceStratum c.F.X d (c.top X hX), hs⟩`
（`hs : faceStratum … ≠ c.top T hT`，故 `s` 是 `{a : c.F.X.Strata T // a ≠ c.top T hT}` 的元素，余维 1），
`κ := κ₀ + SystemLift.eps T d.k.val • f`。

**D0（闭性）** `FaceClosedStatement`：与父卡完全相同的假设下，

```lean
∃ e, resInr (c.below T hT) (fun x => x ≤ s) (fun _ _ h h' => h.trans h') (0 + 1 + 1)
      (flagD (c.below T hT) (0 + 1) (κ₀ + SystemLift.eps T d.k.val • f)) =
    inclSum (restrictDiagram (c.below T hT) (inP (fun x => x ≤ s)))
      (frontierInP (fun x => x ≤ s)) (0 + 1 + 1) e
```

**E3（逐点判别）** `ResiduePointStatement`：即 STRATUM 草稿 `Export.lean` 第 71--93 行的陈述，
原样使用，**不要在新 Specs 文件里再写一份**。

**D2（装配）**：`(hE3 : ResiduePointStatement) → (hCl : FaceClosedStatement) → FaceResidueStatement`。

装配层只有一行（无数学内容）：

```lean
theorem proved : FaceResidueStatement := D2.proved E3.proved D0.proved
```

### 已核对的关键事实

在会话里用 `check --kind LEAN` 验证过（作业 `601cb298-9a04-4d5f-88f0-4ed85e360c3f`，PASSED）：
把 D0 的结论 `hCl c d hT hX … hs` 直接喂给 `hE3 c T hT s hcod κ`，类型恰好对上，即

```lean
have h1 := hE3 c T hT ⟨faceStratum c.F.X d (c.top X hX), hs⟩ hcod
  (κ₀ + SystemLift.eps T d.k.val • f)          -- : (E3 的第一条前提) → (∀ 逐点…) → ResidueZero …
have h2 := hCl c d hT hX μ₀ x₀ h₀ μX xX hX' ν hν κ₀ hκ w hw f hf hs
have h3 := h1 h2                                -- 类型检查通过
```

也就是说 **D0 正是 E3 在面层上的第一条前提**，D2 只需再证 E3 的逐点前提（DRAFT.md「主证明」的 h2）。
另外：父卡陈述（`κ₀ + eps·f` 的残量为零）**蕴涵** D0——对 `resInr κ = inclSum a + flagD b` 取微分得
`flagD (resInr κ) = inclSum (flagD a)`。所以 D0 是父卡的必要步骤，不是额外假设。

## 3. D0 的证明路线（只需主线 + BDRY_ALG，可立即开工）

1. `κ₀` 闭：`resInr (flagD κ₀) = − inclSum (resInl κ₀)` 已是 frontier 项，用
   `Impl/Full/FA/AugBoundaryAlgebra/Residue/Basic.lean` 的 `resInr_flagD_eq`
   （`resInr (q+1) (flagD F q z) = inclSum … (resInl … q z) + flagD … (resInr … q z)`）。
2. 剩下要处理 `eps • flagD f`：`incl (flagD f) = flagD (incl f) = flagD (faceMap xX)
   = faceMap (augArrow (incl ν))`（`AugmentedFlow/Faces.lean` 的 `faceMap.comm`、`augArrow` 与
   `augRel` 的微分交换）。
3. 用 `resInr_inclSum_self` 把 `≠ top` 的部分拉回，再逐生成元（`flagGen_ext`）说明末项恰为 `s` 的旗上
   分量为零：X 侧旗的末项 `≠ top X`，面推前与推前后的层都严格低于 `s`（`Strata.lean` 的
   `faceStratum_le_iff`、`exists_faceStratum_eq`、`omits_of_le_face`）。
4. 现成零件：`docs/shared/notes/XT3_FLOER_AUG_BDRY_FACE/FlagParts.lean`（`flagComp`/`flagGen`、
   `flagComp_flagD`（任意 q）、`flagComp_flagD_eq_zero`、`inclSum_gen`、`inclSum_eq_reindexSum`、
   `inclSum_flagD_comm`、`flagComp_inclSum`、`resInr_gen`、`resInr_inclSum_self`）与
   `Strata.lean`，两者都已通过远端 LEAN 诊断，取回复用即可。

## 4. 建议

1. 先让维护卡 `FIX_XT3_FLOER_AUG_BDRY_PROD_DEPS` 落地（需 PROD 与 FACE 都不在活跃会话中）。
2. 之后重新领取 FACE，按第 2 节拆成 `CLOSED`（D0，可立即做）/ `POINT`（E3，STRATUM 落地后多为转写）/
   `ASSEMBLY`（D2，依赖 CORNER_VALUE）三张平铺子卡；`reductionFiles` 就是第 2 节的一行装配，
   `specFiles` 只需放 D0（E3 直接引用 `AugBoundaryStratum` 的那份陈述，避免重复契约）。
3. D2 的逐点计算仍按 `DRAFT.md`「主证明」：T 侧分量由 `CornerValueStatement` 在 `(T, p+1, τ_s)` 处给出，
   X 侧分量由 `incl f = faceMap xX` 与 `IsBasicClass X` 给出，两者用
   `AugBoundaryCorner.CoherenceFace.cornerCoherenceFace` 与 `AugBoundaryCorner.Point.relValueUnique`
   比较，收尾用 `cornerSign T (p+1) = (−1)^(p+1) · cornerSign X p` 与 `eps² = 1`。
