XT3_STEENROD_EULER_DATA_SIGN_TRANSPORT
SID 4aa18569-a9e4-4c88-8e22-1cf24c02b647

锁定目标 src/Targets/XT3_STEENROD_EULER_DATA_SIGN_TRANSPORT.lean，SHA256 6f350ae96afb65efacc1b5e2b64b81f36bf5a72e1c81697222709c2c27f5e9c2。
实现 ImplicitAtlas.Impl.Full.XP.Completion.SteenrodAndComparison.EulerData.Sign.Transport.proved 的类型正是 ∀ sign : ℕ → ℕ → ℤˣ, SectionSignTransport sign。除本声明外所有辅助定义及引理都私有。保留 R 及其 CommRing、可度量 Hausdorff 光滑底空间、n、r、光滑向量丛及全部实例、任意指标和 DecidableEq、紧零集截面与给定图册 A。依次引入虚类同伦、紧支 Euler 同伦、正则化、同一 sign 的正则情形。该结果仅为条件传递，不能据此声称存在符号或整个父命题成立。

原文 Pardon 1309.2370v6 第 44–45 页，定义 5.3.2、命题 5.3.4 及式 (5.3.3)。项目共享原文文本行 1928–1970。逐邻域检查了两个风险。一般正则化的轨迹未必落在任取的 U，故有必要时按已集成 Sign.Regularization 构造在 U 内另取扰动。全底空间的紧支等式不能直接在 U 上使用，故调用已集成 SmoothEuler.Euler.sectionClass_homotopy 对轨迹补集的相对同伦，再由拉回合成及扩大支撑导出 U 内紧支等式。保留合同的全局紧支同伦前提，证明未直接调用该较弱前提。

上积传递固定输入见证的左上闭链，用 Data.Cup 的交错上积和左因子闭时的带号 Leibniz 公式验证右上边界。对未保序的加细用有序不交并比较两端，核对支撑扩大所需的相对子族。只构造一个合适的正则端点积，不假定两端零集相同或上积唯一。式 (5.3.3) 使用同一 U、α、典范识别及两组端点限制。空零集允许空扰动族，n < r 从零次集中性直接消失，r = 0 的上边界按零子模处理。符号取 ±1、零系数环、p = 0 均不需消去因子。未更改契约或引入新前提。

核验记录。实现 SHA256 6ff1e48fbfcea504aec11615388e94061ae852b7d90b363de03ef2132ebcef98，笔记 SHA256 09a5414e877552457c8c66da1916013906f5f23fb1eb6aa6b9f46f08893ae543。作业 16704dc1-f646-4f65-999b-41a45bc4cc6a 通过。scratch/Signature.lean 单独导入正式模块，按目标精确类型调用并打印公理，直接检查到 propext、Classical.choice、Quot.sound。实现无警告，依赖存在既有 linter 警告。此前版本的类型类超时已经通过显式实例、开集原像和经典排中分类消除。仅 v3 草稿对应本次通过实现。
