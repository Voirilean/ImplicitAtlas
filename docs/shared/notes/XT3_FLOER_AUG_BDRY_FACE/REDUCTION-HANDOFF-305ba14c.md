# XT3_FLOER_AUG_BDRY_FACE 归约交接（会话 305ba14c）

本目录 `Reduction/` 是会话 `305ba14c-6414-46a4-9747-f1dc80b423cf` 重新整理并远端复验的
`from_corner : CornerValueStatement → FaceResidueStatement` 完整归约（来源：会话
`c52901ea-f4b1-47f7-b143-75117cd60543` 的已验稿 Base/Values/Combined/Support/Top-v2，
只把 import 改到 `ImplicitAtlas.Impl.Full.FA.AugBoundaryFace.Reduction.*`，
namespace 仍为 `ImplicitAtlas.Full.FA.AugBoundaryFace`，主定理仍名 `from_corner`）。

## 文件

| 文件 | 作用 |
| --- | --- |
| `Base.lean` | 面层序关系、旗分量/生成元、flagD、inclSum/resInr、角符号 |
| `Values.lean` | `refValue_scale`、面值运输 `faceValue` |
| `Combined.lean` | `atValue_scale`、`point_lift`、`sign_sq`、`Q/π`、`atValue_unique` |
| `Support.lean` | `faceMap_supp`、`faceClosed` |
| `Main.lean` | 逐点比较 `point_compare`、`source_value`、`on_lifted`、`from_corner` |

`Main.lean` 末尾：
`theorem from_corner (hCV : CornerValueStatement) : FaceResidueStatement`.

## 尚缺的上游

锁定目标 `src/Targets/XT3_FLOER_AUG_BDRY_FACE.lean` 还 import
`ImplicitAtlas.Impl.Full.FA.AugBoundaryCorner.Value.Main`（`XT3_FLOER_AUG_BDRY_CORNER_VALUE`
的产物 `ImplicitAtlas.Impl.Full.FA.AugBoundaryCorner.Value.proved : CornerValueStatement`）。
主线目前没有该文件：CORNER_VALUE 因 STEP_CORNER（ACTIVE）已 BLOCKED，且
STEP_CORNER 的旧拆分子卡 ORIENT/CHAIN 因不可变 spec `AugCornerStepCornerParts.lean`
的 `CornerSplitRel` 缺一元负号被判假（见其 refutation 笔记），需维护卡修 spec 才能继续。

## 本卡归约层（split reductionFiles）

`impl/../../../..`（见项目根）`src/ImplicitAtlas/Impl/Full/FA/AugBoundaryFace/Main.lean`：

```lean
import ImplicitAtlas.Impl.Full.FA.AugBoundaryCorner.Value.Main
import ImplicitAtlas.Impl.Full.FA.AugBoundaryFace.Reduction.Main
...
theorem proved : FaceResidueStatement :=
  from_corner ImplicitAtlas.Impl.Full.FA.AugBoundaryCorner.Value.proved
```

只要 `AugBoundaryCorner/Value/Main.lean` 落地且本归约进入主线，目标可直接通过。
