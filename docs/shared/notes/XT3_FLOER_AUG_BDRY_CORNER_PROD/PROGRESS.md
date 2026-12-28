# XT3_FLOER_AUG_BDRY_CORNER_PROD 进度（2026-12-28 20:25 UTC，会话 399d7a2d 第二次交接）

本目录是现有源码副本，应放回 `src/ImplicitAtlas/Impl/Full/FA/AugBoundaryCorner/Product/`。
**注意：本目录里的 `Final.lean` / `Tail.lean` 已由 20:20 的版本覆盖（比上一次交接新）。**
其余 16 个文件（Defs, Chain, Cycle, Assembly, Geom, GeomAbs, Germ, Interchange, Orient, PObs,
PProd, PValue, Rep, Vertex, Witness, Main）与工作区一致（Main.lean 从未通过编译）。

## 已确认通过 LEAN check 的模块（全部已进 build cache）

Chain, Rep, Vertex, Interchange, GeomAbs, Geom, Orient, Germ, PObs, PProd, Witness, Cycle,
PValue, Assembly, **Tail**（本次会话 31344a45 复核：10 s，PASSED）。

未通过：**Final.lean**（已修到只剩一步）、**Main.lean**（从未编译）。

## 本会话查清的关键性能陷阱（全部有实测依据）

诊断手法（推荐继续用）：把 `Final.lean` 拷到 `scratch/XX.lean`，在某个注释标记处截断，尾部换成
`  exact (0 : Nat)`（scratch 里也禁止 `sorry`），
`bash scripts/vl.sh check --session <SID> --kind LEAN --path scratch/XX.lean --wait --timeout 200`。
快=出错秒回，慢=卡死。想看某个假设的类型：插入 `have _dbg : (0 : Nat) = 1 := hcls`，
type-mismatch 消息会打印 hcls 的完整类型（但 job 日志上限约 213 KB，太长的会被截断）。

### 1. `obtain` 一次解构太多分量会爆炸（**曾把 Final 卡死在此**）

- `obtain ⟨IA, ..., hζA⟩ := factor_data ...`（29 个名字）→ 卡死 >160 s。
  改成三段就只剩 ~1 s：
  ```lean
  obtain ⟨IA, yA0, pfA, hyA, yA', hfA', hyA', φA, hφA, hdA, χA, hχA, wzA, wA, czA, cA, restA⟩ := factor_data ...
  obtain ⟨a1, a2, a3, a4, a5, a6, a7, restA2⟩ := restA
  obtain ⟨hNA, bA, zcA, hzcA, hzAc, hζA⟩ := restA2
  ```
- 同样处理了 B 因子（`restB` / `restB2`）、`witness` 的 18 名字（`cP, restP` + `p1..p7`）、
  `prod_isRestrictionOfProd` 的 13 名字（9 + `restR`）、
  `obtain ⟨_,_,_,_,_,hregP,_⟩ := id hrP`（+ `resthP`）。
- 这些改动**已经在新的 Final.lean 里**。

### 2. `rw [hcR, crossN_smul_left, smul_smul] at hcls` 会卡死

`hcls` 类型巨大，`rw` 的 `kabstract` 全项匹配会烧掉几分钟。
改用 `simp only [hcR, crossN_smul_left, smul_smul] at hcls` → 75 s 内通过。

### 3. `hcR` 的 LHS 用了 `let` 变量 `y0`，simp 匹配不上

`hcls` 里 `y0` 已经 let-展开成 `(regProd hcP IA IB (yA0, yB0))`，而 `have hcR : ... y0 ...`
写的是 `y0`，于是 `simp only [hcR]` 不触发（FY 的 dump 已证实）。
**已在新的 Final.lean 把 hcR 的语句里 `y0` 换成 `(regProd hcP IA IB (yA0, yB0))`**（证明不变）。

### 4. 还剩的一步（新的 Final.lean 当前报错点）

`Final.lean:660: simp only [hsign, one_smul] at hcls` → 报 `simp made no progress`。
即：经过第 2、3 条修正后 hcls 的标量形状与 `hsign` 的 LHS 仍不完全一致（多半差一个类型标注
`((paritySign (...) : ℤ) : c.R)` 或乘法的结合方式）。
下一步：dump 一次 hcls 的类型（方法见上），把 `hsign` 的 LHS 写成 hcls 里出现的那个标量，
或改成 `rw [show <hcls里的标量> = 1 from hsign] at hcls`。修好后即可只剩下面第 5 条。

### 5. 最后 `exact prod_tail AA BB PP ...`（60 个参数）还没验证

- 在 hcls 类型不对的情况下（FW，`unknown identifier hsign`）这个 `exact` 卡死 >200 s，
  很可能是**失败的类型合一爆炸**，hcls 正确后也许很快 —— 需要实测。
- 参数里的 `(by rw [hzcA, hzcB]; exact hbPe.symm)` 已改成
  `(by simp only [hzcA, hzcB]; exact hbPe.symm)`（rw 同样有匹配问题）。
- 若还是慢：把 `hbPe` 这一步先用 `have` 提出来，或给 `prod_tail` 传显式隐式参数。

### 6. Main.lean（139 行，从未编译）

`proved_of_transport` 调 `prod_ref_value`（20 个参数）和 `TransportGeneral.proved`（30+ 参数），
结尾 `refine Eq.trans (map_zsmul _ _ _) ?_ ; rfl`。最后的 `rfl` 是 `prodVirtual` 相关的
大项定义等价，**很可能也需要改写成显式引理**（参考 Tail 里 `tensor_restrict_apply` 的做法）。
Main.lean 的 `maxHeartbeats 8000000` / `synthInstance.maxHeartbeats 1000000` 也应该在
编译通过后降回默认（默认 200000 / 20000）；Final.lean 里 `maxHeartbeats 6000000 in` 同理。

## 接手顺序

1. 修 `hsign`（第 4 条，1 次 dump + 1 次 check，~3 min）。
2. 实测最后 `exact prod_tail`（第 5 条）。
3. Final.lean 通过后 check Main.lean，按需改写最后的 `rfl`。
4. 写 notes/<卡>.tex、review、`vl.sh finish --wait`（全部模块进 cache 后 acceptance 只需几分钟）。

## 时间线提醒

上一轮 acceptance（17:43）46 分钟是**卡死 + OOM kill**，不是缺前提；不要再带着卡死的
Final.lean 去跑 acceptance。

## 20:30 追加（hcls 的精确形状，已实测）

修正 hcR 之后，`simp only [hcR, crossN_smul_left, smul_smul] at hcls` 的**结果**是（dump 见下）：

```
hcls : homologyπ ζP =
  (HA.shiftSign c.R (chainShift AA * 0 + ↑(GA.dimE AA.lab Finset.univ) *
        (c.subB.atlas B sB).baseStrata.dim ⟨sB, _⟩) *
      (-1) ^ (GA.dimE AA.lab (Finset.univ \ IA) * GA.dimE BB.lab IB) *
    (-1) ^ (GA.dimE AA.lab (Finset.univ \ IA) * GA.regDim BB IB)) •
  crossN c.R _ (regProd hcP IA IB (yA0, yB0)) 0 (GA.regDim PP (productIndex IA IB))
    (GA.dimE PP.lab (Finset.univ \ productIndex IA IB)) _ hn
    (↑(paritySign (↑(GA.dimE (c.Atl.atlas A sA).atlas.lab
          (Finset.image (Resolution.incIdx c.e A sA) IA)) * cornerDim c.F.toFlowCategoryDiagram B sB)) • cP)
    (HA.pointMap c.R (0,0) 0 _ (prodOut AA BB PP Φ IA IB) hmc (crossN c.R _ 0 0 _ _ _ hdc vAR vBR))
```

即：**hcR 已经生效**，但 `crossN_smul_left` / `smul_smul` 没有生效（simp 的匹配器透明度不够：
`cP : GA.interiorLine ...` 是 `def`，而 `crossN_smul_left` 需要 `pointH R x p`）。
而 `rw [crossN_smul_left] at hcls` 又会像 rw hcR 一样卡死（>210 s 实测）。

推荐做法：先 `have` 一条专用引理，把 LHS 写成上面 dump 里那一项（两边都用 `cP`，这样 LHS 与 hcls
里的子项**语法相同**），再用 `simp only [hCS] at hcls`：

```lean
  have hCS : crossN c.R uA.leibniz (regProd hcP IA IB (yA0, yB0)) 0
        (GA.regDim PP (productIndex IA IB))
        (GA.dimE (PP).lab (Finset.univ \ productIndex IA IB)) _ hn
        ((↑(paritySign (...)) : c.R) • cP) vP0
      = (↑(paritySign (...)) : c.R) •
        crossN c.R uA.leibniz (regProd hcP IA IB (yA0, yB0)) 0 _ _ _ hn cP vP0 :=
    crossN_smul_left _ _ _ _ _ _ _ _ cP vP0      -- 内部用完整 isDefEq，能通过内部类转换
  simp only [hCS] at hcls
  simp only [smul_smul] at hcls
  simp only [hsign, one_smul] at hcls
```
（`hsign` 的 LHS 形如 `(shiftSign ... * (-1)^e1 * (-1)^e2) * ↑paritySign = 1`，与
`smul_smul` 归一化后的 `(S₁ * ↑paritySign) • ...` 应当能匹配；若仍不匹配，同样用 `have` 专用引理。）

之后只剩最后一句 `exact prod_tail AA BB PP ...`（60 参数），尚未验证是否快；若慢，可先用
`have hpk := prod_tail AA BB PP ...` 看是否卡在参数推断，必要时传显式隐式参数。

## 复现用文件

本会话的 scratch 文件（scratch/FJ, FK, FL, FM…GD, GE）只在会话工作区里，会话结束即消失；
但 `Final.lean`（= 修正后的 GA1）已写回主线工作区并同步到本目录。
