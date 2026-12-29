# XT3_FLOER_AUG_SIGNED — 数学与签名复核

核对锁定目标 src/Targets/XT3_FLOER_AUG_SIGNED.lean（SHA256 dc7eb9192e4d52725e57d6c251a21ad7fc48b1617bec27b3b9b633602b43dae7）。chainSystemSigned 的完整量词、参数及结论与验收签名逐字相同。未改目标、既有子模块、公共定义及依赖。新文件只导入已集成的 AugCone、AugBoundarySigned、AugLambdaInduct 的 Main。当前卡和旧 LAMBDA 的 splitReductionDraft 均为空。

原文对照 Pardon arXiv:1309.2370v6 第 63–66 页，定义 7.5.1、(7.5.1)、定义 7.5.3(iv)、命题 7.5.5 证明的三元组归纳及选择 λ 段。这里按锁定上链约定代表取 (−μ, λ)，类取 (−1)^vdim • oneSection。对虚维 0、1、−1 分别得正、负、负，奇维不能把符号移给局部钉定的比较映射。

逐项核对主线源码的归约。
1. augConePinned 在每个有支撑 t 上供应双射、钉定和唯一性。由 choose 获得一族 val，所有后续步骤都使用该族。
2. augBoundaryExtendSigned 接收双射和钉定。对严格下级的 TransGen 关系、支持及有符号锥类要求与 augLambdaInduct 的 hstep 一致。当前级给出闭 μ、映入边界和、dλ 等于同一边界和及有符号类代表。
3. augLambdaInduct 保留唯一性及原有 IsPinnedAct、作用律与自然性。其 sol_transport 以群作用保持虚维、符号平方为一处理类的搬运。奇次数元素存在时 bdry_odd 处理边界项，零定向时 bdry_vanish 与 sol_zero 处理零链。无支撑处无需锥同构。未假定群有限、全偶或系数环额外可逆性。
4. 结论依次为 λ 的 H 不变性、μ 闭、dλ=bμ、锥代表及其类、ConePinned、零定向蕴含 λ=0。范围限于原假设下的增广链系，不声称 μ 另有指定作用下的不变性，也不覆盖定义 7.5.3(v)–(vi)。

远端 LEAN 作业 3b298609-81b4-478c-b0da-63ffcebad8a4 已 PASSED。scratch/Verify.lean 由完整锁定目标直接附加两项 #print axioms 得到。chainSystemSigned 和 verify_XT3_FLOER_AUG_SIGNED 的结果均为 [propext, Classical.choice, Quot.sound]。日志中未见本卡实现或核验文件的警告。送验 Main.lean SHA256 a0c042d07ca97c7b4c1311ec1b9728a8e0ecf7f558c6ae806b8de7aedbfe289e。
