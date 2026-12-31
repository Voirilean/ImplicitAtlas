XT3_GW_REG_FAMILY_PLUMBING_TUBE
检查目标 SHA-256 f95f0169dab9d37470c940478d265ee910a3f7bbad1b3ffc97b205be5fba2c8e。
导出 ImplicitAtlas.Impl.Full.GW.AtlasRegularity.GeometricFamily.Plumbing.Tube.Basic.proved，类型恰为 ImplicitAtlas.Full.GW.AtlasPlumbing.TubeProblem。

对照 Pardon 1309.2370v6 附录 B.3 至 B.3.1、AtlasFamily.Tube.Good 和 AtlasPlumbing.TubeWindow、Adapted。
公共数据只取 Context、给定 Slice 与中心 IsModuliPoint。紧性、Hausdorff、流形结构、有限维、J 光滑和 J² = -1 均从已有数据读取。适配点取辅助像集，重复点合并，空集走既有局部加法。修正在切丛局部平凡化中计算，值和一阶纤维导数不变，中心处由法向核得到双向入射判别。两种端点映射分别构造对数和对称中点。平均运输在近对角线上是复线性同构，经共同中点取比保证交换互逆。开域同步缩小，闭区间包含端点。矩阵求逆和对数只在已证相应性质的邻域内使用。具体局部实现未找到直接文献出处，采用自研路线，不额外主张存在全局度量或联络。

未增加前提，未更换空间或切丛，不依赖同批其他实现或验收模块。正式源码从 Basic 传递导入本卡全部模块，单独复核通过后交平台执行目标及公理审计。

正式 LEAN 诊断 e4b0cf31-ec31-4086-b45c-1dbc28d22159，Basic.lean SHA-256 af11fe76d2369edfa5b300290578994d573d7db75129f6f6f34888ab3c842c0b，PASSED。Pair.smoothCoord 报告一条自动包含而未使用的有限维实例提示。锁定导出无额外参数。
