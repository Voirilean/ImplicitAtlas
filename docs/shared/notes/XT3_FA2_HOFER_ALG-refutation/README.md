# XT3_FA2_HOFER_ALG：锁定目标为假（FloerComparisonCriteria 第 (1) 项）

## 问题
`Specs/Full/EL/FloerHoferOrientation.lean` 的 `FloerComparisonCriteria` (1) 断言：有限维
A、B 中两个同构 f、g 若有一条由双射组成的连续路径相连，则
`orientationTransport f = orientationTransport g`。
这里作用对象是 `integralOrientation A`，即 A 上全体“奇、正齐次”整值函数。dim A ≥ 2 时
它能区分任意两条射线，所以该等式等价于 g = λ·f（λ>0），不是“保定向”。

反例：A = B = ℝ²，f = id，g = 剪切 (x,y) ↦ (x+y,y)，路径 (x,y) ↦ (x+ty,y)。
取 φ(x,y) = x 的符号（x=0 时取 y 的符号），则 φ(0,1)=1，φ(g⁻¹(0,1)) = φ(-1,1) = -1。

`Refute.lean` 内核通过（job cf73c345）：
`¬ FloerComparisonCriteria`、`¬ (卡目标)`、`¬ FloerHoferAnalysis`。
因此 XT3_FREDHOLM_ANALYSIS（含该合取项）当前也不可证。

## 建议修复（只改一个 Specs 文件）
论文 (C.13.22–24) 比较的是核、余核同构在行列式线上诱导的定向映射。把 (1) 改成与同卡
第一项 `FloerConjugationFrameIndependent` 相同的形式：两对同构 (f,f')、(g,g') 各有双射
路径时，
`orientationTransport (DetFrame.transport a c f f') = orientationTransport (DetFrame.transport a c g g')`。
第 (2) 项（范数 < 1 给出路径）不变。

`Fixed.lean` 末尾的 `FixedComparisonCriteria` 是可直接替换的定义原文；`proved_fixed` 已证出
卡目标的修订版（依赖 Stabilization/Core/Basic 的标架换算引理）。修复合并后本卡直接照抄即可。

检索：当前主线里 `FloerComparisonCriteria` 只有定义与 `FloerHoferAnalysis` 的合取引用，
没有下游证明使用第 (1) 项。
