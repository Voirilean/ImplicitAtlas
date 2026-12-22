import ImplicitAtlas.Specs.Full.SA.SectionComparisonCore

/-!
# SA08 汇点 A · 截面比较核心（实现入口）

本模块是 SPEC 卡 SA08A 的实现入口：契约陈述全部在
`ImplicitAtlas.Specs.Full.SA.SectionComparisonCore`（`SectionAgreement`、
`SectionModelComparison`、`SectionComparisonStatement`、`orientationClass`、
`frameSign`、`KernelSignIdentification`）。证明由父卡 SA08 及 XP 系列按 Pardon §5.3–5.4
与路线图 §7 组装；本文件只导入契约、不引入任何新定义（带隐式实例参数的陈述不做
re-export，以免实例推断卡住）。
-/
