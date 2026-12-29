# XT3_FLOER_AUG_PROD 独立签名核对

对照锁定目标 src/Targets/XT3_FLOER_AUG_PROD.lean（SHA-256 bed817f61bf963a68d38cf27bad90f6c3dcb30a673fa041f18c6d1de32c23df8）和 ResolutionPinning.lean 88–95 行。仅新增 Prod/Main.lean 与本卡笔记。目标直接以 @ImplicitAtlas.Full.FA.AugmentedCoherence.prodData 核对所有隐式参数、实例和结论。

* 保留 SemiBase.{0}, Generators.{0,0}, D, A、逐项有限性和任意 R : Type [CommRing R]。按原次序量化 data、coh、oc、pc 和 T,U,V,d；仅证明逐 d 的 Nonempty，无新的链级相容性、几何条件或代数假设。
* 查 Pardon arXiv:1309.2370v6 定义 6.3.1–2、7.3.2–3、A.7.5（项目文本 2199–2218、2518–2552、5765–5773）。已核对 Input/Main.lean 399–406、465–499 实际使用外积与图册识别。Natural/Main.lean 35–42 的两个自然性证明对同一 pin 成立。EZChain/Proof.lean 879–904 直接证明 (A.7.2) 的链映射性，分别代入相对与障碍图，无需假定完整 HomologicalAlgebra 包。SStar/Main.lean 821–850 以同一输入和这四个证明给最后一项。对照 Obstruction.lean 254–262，含移位、符号和目标的推前，无零映射替代。
* 边界核对 FModuleDef.lean 249–255。k=0 时 hl 强制左侧作用量严格增加，k=n 时 hr 强制右侧严格增加，n=0 时二者同时需要。无相应生成元就没有这种 d；证明没有从空集选取生成元，也不要求 k 为内点。无非零环、正虚维、分层非空或图册指标非空假设。
* 只使用已集成子模块；没有改动它们、Specs 或 Targets。声明不输出面相容性、全局 F-模公理或额外唯一性。
* Main.lean SHA-256 7be63c2fae25993e5ebd00c4e1ed2a5f5bf96a17e393a9a7dcaf828f857e8578。单文件检查 44f5ceb7-8832-4f0e-8558-36877cba509d PASSED，退出码 0；日志中该文件无警告。锁定目标及公理以正式验收为准。
