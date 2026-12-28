# XT3_FA2_HOFER_LOCAL_LOOP：为何没有做、也没有拆

状态：以 OTHER 释放。没有发现目标命题的反例。以下是阅读定义后的非形式分析，均未经 Lean 验证。

## 目标实际要证什么

任意自传输 `t : FloerTransport m m` 有 `t.orientation h = refl`。`t.orientation` 是沿 Fredholm 算子路径
`t.path` 的定向传输，再用两端共轭比较闭合，即行列式丛在这一族 Floer 数据回路上的单值。
结论就是该丛的 w1 = 0（[FH93] Theorem 2 的内容；Pardon §C.13）。

## 两个假设给不出结论

`FloerOrientationCoherent`（传输可复合）和“逆传输存在”只说明自传输诱导的自同构构成群，
不能推出这个群平凡。

## 简单情形没有问题

数据恒定 `(stage t = m.stage, op t = m.op)` 时，端点丛自同构 σ_1 可以任取（例如 −id），
路径传输与端点共轭比较相互抵消，单值平凡。困难只在数据回路非平凡时出现。

## 一般情形缺什么

- 映射 u_t 在固定相对类里可以绕一个不可缩回路；端点的 J 也允许随数据变化
  （`FloerCylinderPath` 注释："Endpoint J's may vary between data sets"），端点的 H 固定。
- 需要沿回路给 u_t^*TM 一个与 J 相容的复平凡化，并处理回到起点时的粘合函数（c1 类可以非零）。
- 需要在该平凡化下证明各 D_t 与 D_0 只差（紧的或小的）零阶扰动：加权 Sobolev 空间上的紧性估计。
- 粘合非平凡时还要算规范变换在 det 上的符号：excision，或把规范变换铺到长区间的端部、
  利用核元素指数衰减的慢变估计（后者看起来更省，但同样要上述估计）。

我查到的现成工具：`Specs/Full/EL/DeterminantFamilies.lean` 的传输律（拼接、同伦不变、紧扰动比较，
是否都有可直接调用的已证版本未逐一核对）、`CompactFredholm/Stability`、FLOER_LIN 的连续性与指标不变性。
指标不变是局部常值论证，不控制单值。没有搜到上面几项全局分析设施。

## 为什么没拆

平铺子卡要能给出父卡的无 sorry 归约。按“把 t.path 同伦到某条共轭路径 + 复合”来拆，
纯算子论部分容易，但“这样的同伦存在”基本等价于原题，难点原样落进一张子卡。
要有实质的拆法，得先定义沿回路的复平凡化、规范粘合和加权空间上的零阶扰动等接口（分析类 SPEC），
再在这些接口上拆。是否新建这些 SPEC 由 maintain 决定。
