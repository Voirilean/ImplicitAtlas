# PPLUS 原合同复核

唯一会话为 10b7d43b-6f1d-44c0-8b29-43e5c6925200。锁定目标 SHA-256 为 e96648774df2a80bb8920f8440cd7da12070c8387d3176812ce1ee594879bf39，案例规范 SHA-256 为 02a346fe7b287f289b967982e23f594f88b1f61c4ba17c688068174dc182bd0a。目标是无附加前提的 point_pplus_proved，类型为 ProdPointPositiveStatement。

## 逐项核对

* 原文按项目共享的 Pardon 1309.2370v6 文本第 2209–2223、2449–2454、2740–2755 与 2875–2890 行。乘积的方向约定来自 (7.2.4)，点上的积来自 (6.3.2)–(6.3.3)。系统微分取 Definition 7.5.1 的正积项。文中省略了逐旗的系数追踪，采用项目的正交于边界的相对链读出。
* 公开草稿来源为共享 PROD 的 EZCoeff、ProdStrata、FComp，以及 FACE 的 Base、Values、Combined、Top-v2。只在本卡文件内摘取所需引理并适配，置于 Positive.EZ 与 Positive.Flag，去除面专属的计算。闭性、角点相干性和乘积值通过实际主线模块使用。
* 量词仍保留指定 μ、x、ν、κ、w、f 与 hs。代表元的修正由 beta_of_basic、normalized 和 relRead_exact 给出。积分母环只需 c.R 自带的 CommRing，无整环、非零、附加可定向性或稠密性要求。零环及空开层分别按模运算与全称量词处理。长度一的两种格路为 (1,0) 与 (0,1)，均使用对应顶点锥。两个因子都为正时不能漏掉交叉项 pq。
* 目标是差在点上取值为实际余边界，point_to_exact 由商映射的核给出具体存在量词。代码不需要把正长度以外的假设用作额外输入。没有改写 Specs、Targets 或上游模块。

## 剩余前提

当前辅助定理 Positive.from_corner 要求 CornerValueStatement。这是外部几何定理，包含输入锥及角点条件，对任意长度给出实际局部值。当前卡涉及 T 上 n+1 的正长度旗，单用长度一结论和闭性无法覆盖。等待真实主线模块 ImplicitAtlas.Impl.Full.FA.AugBoundaryCorner.Value.Main 导出 proved 后，在本卡文件末用其消去这个前提，另经原目标和正式验收。在此之前不得把归约算作原卡通过。

已交叉检查 AugCornerStepParts 中归纳塔的接口。StepAlgStatement 只返回局部锥闭链、初值和分解关系。StepFinalStatement 对最后一次下降使用点层恰等于下一层的条件。若目标总长度为 n+1 且 n≥1，首次从顶层降至余维一时，首点层严格小于该层。此时需要 StepCornerStatement 的严格不等式情形。即使 n=1，两条路径都已经用到这一次角点下降。不能仅将 StepFinal 套用多次，也没有开层稠密性前提。
