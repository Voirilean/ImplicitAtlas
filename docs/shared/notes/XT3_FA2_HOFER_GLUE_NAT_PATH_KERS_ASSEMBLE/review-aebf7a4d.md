# XT3_FA2_HOFER_GLUE_NAT_PATH_KERS_ASSEMBLE 审查

锁定目标签名（SHA-256 c4bb28255f3a8e748f5ecec64944550d0a7852c41f0cf7e89aca1cd67d012857）要求 Assemble.proved (h : FloerPathKersProjectionBridge) : FloerPathDeformKersStep。实现仅导入桥的公共规格，经它传递导入 FamilySplit，无实现层前置。

逐项对照 FloerPathKersProjectionBridge.lean 第 32–67 行和 FloerGluingPathDeformFamilySplit.lean 第 121–159 行。保留 Preglue 与 Linear 两个外层蕴含。固定四个模型、匹配与相等性、光滑性和两端行为、g 和 U₁,U₂ 后取阈值 g.L_geom，先于 L、端点同构和 L3Data。下界取自反性，故 L 恰好等于阈值时同样适用。桥直接返回完整依赖匹配，证明无关性消去下界证据的差异。k=6 或零维辅助空间无需特殊估计，不使用 RINV 或矛盾消去。本卡不验证桥的可满足性或整个 KERS。

Pardon arXiv:1309.2370v6 附录 C.13.2 (C.13.5) 和 C.13.3 (C.13.22) 附近提供核投影及连续变化的背景。阈值选择是项目内部规格间的逻辑推导。

远端检查 b2fc452e-058f-4b55-817e-8ca5a827e30e PASSED。scratch/Check.lean 导入正式实现并复现目标调用，#print axioms 仅有 propext、Classical.choice、Quot.sound。Basic.lean SHA-256 8bdae167377e5d3e9bb1f162b11b8785b8a416a81a7f437dbcb042adfc1fad7b。
