# PPLUS 原合同复核

唯一会话为 10b7d43b-6f1d-44c0-8b29-43e5c6925200。锁定目标 SHA-256 为 e96648774df2a80bb8920f8440cd7da12070c8387d3176812ce1ee594879bf39，案例规范 SHA-256 为 02a346fe7b287f289b967982e23f594f88b1f61c4ba17c688068174dc182bd0a。目标是无附加前提的 point_pplus_proved，类型为 ProdPointPositiveStatement。

## 逐项核对

* 原文按项目共享的 Pardon 1309.2370v6 文本第 2209–2223、2449–2454、2740–2755 与 2875–2890 行。乘积的方向约定来自 (7.2.4)，点上的积来自 (6.3.2)–(6.3.3)。系统微分取 Definition 7.5.1 的正积项。文中省略了逐旗的系数追踪，采用项目的对余边界取商的相对链读出。
* 公开草稿来源为共享 PROD 的 EZCoeff、ProdStrata、FComp，以及 FACE 的 Base、Values、Combined、Top-v2。只在本卡文件内摘取所需引理并适配，置于 Positive.EZ 与 Positive.Flag，去除面专属的计算。闭性、角点相干性和乘积值通过实际主线模块使用。
* 量词仍保留指定 μ、x、ν、κ、w、f 与 hs。代表元的修正由 beta_of_basic、normalized 和 relRead_exact 给出。系数环只需 c.R 自带的 CommRing，无整环、非零、附加可定向性或稠密性要求。零环及空开层分别按模运算与全称量词处理。长度一的两种格路为 (1,0) 与 (0,1)，均使用对应顶点锥。两个因子都为正时不能漏掉交叉项 pq。
* 目标是差在点上取值为实际余边界，point_to_exact 由商映射的核给出具体存在量词。代码不需要把正长度以外的假设用作额外输入。没有改写 Specs、Targets 或上游模块。

## 最终实现与独立核验

本次复核直接读取锁定目标、案例规范及 Pardon 原文，并逐项检查上游实现和归约的衔接。主线上 AugBoundaryCorner/Value/Main.lean 的 SHA-256 为 da556ca3c48f8f850d6b84f8599d7ea15aab2a4094a7f8eca097aeeeac1ddcf2。其第 33 行 proved 的类型是完整的 CornerValueStatement。它由 ClosedValue、P1Value 和 StepValue 经长度归纳提供。以此实例化 Positive.from_corner 后，唯一交付目标 ImplicitAtlas.Full.FA.AugBoundaryProd.point_pplus_proved 的类型正是 ImplicitAtlas.Full.FA.AugBoundaryProd.ProdPointPositiveStatement，无外置角点假设。

再次跟踪了三处可能失误。首先，Flag.source_value 在因子长度为零时改用 value_at_vertex，目标总旗在附加顶层后长度为 n+1，n=1 仍需完整角点定理。其次，on_product 通过 EZ.flagComp_prodMap 和自然性得到格路逆序的符号，sign_product 同时计入张量、余维和定向，compare_path 借两次符号平方等于一消去缩放。最后，Flag.point_to_exact 将零读出拉回商映射的核，得到原旗、原代表元差上的实际见证。卡面保留 0<n 和 κ 的闭性，归约无需单独用到这两项。交付范围限正长度积层逐点，不扩展到整个系统的构造。

最终实现 SHA-256 为 6d96ceab30ea8737d0eec2a1d0c57aacd70a57fa5429b45bbfbb4adf389e08fe。scratch/FinalCheck.lean 取原目标精确内容，追加对上游、归约、交付定理与验证定理的四项公理检查。

LEAN 作业 55253e81-e6ae-4fd1-abcc-2df263a7d347 检查通过，退出 0。四项均只依赖 propext、Classical.choice、Quot.sound。日志中 759 条 warning 均未指向本卡实现或检查文件。目标内容以平台 JSON 的 content 逐字提取并校验 SHA-256，未导入 Targets。
