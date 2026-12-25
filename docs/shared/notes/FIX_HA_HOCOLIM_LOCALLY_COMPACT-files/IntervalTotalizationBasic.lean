/-
Copyright (c) 2025 Voirilean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import ImplicitAtlas.Specs.Full.HA.IntervalTotalization

/-!
# 区间图与逐紧集总化（Pardon A.7.1–A.8.1）—— 展开引理

本文件是 `ImplicitAtlas.Specs.Full.HA.IntervalTotalization` 的实现入口：
给出 `totalKDiagram` / `vertexInclK` / `diagramAt` / `diagramHomAt` 在对象级与态射级的
`rfl` 展开，以及 `homKDiagram` / `pureKDiagram` / `HocolimHomotopyKStatement` 的
`Iff.rfl` 改写。A.8.1 本身（`HocolimHomotopyKStatement R X S`）的证明留待后续 PROOF 卡
（论文路线：p-过滤的相伴分级 + A.2.11）。
-/

open scoped Classical DirectSum
open CategoryTheory

namespace ImplicitAtlas.Full.HA

variable {R : Type} [CommRing R] {X S : Type} [TopologicalSpace X] [PartialOrder S] [Fintype S]

/-- 逐紧集取值 `diagramAt F K` 在区间 `(a, b]` 上的对象就是 `F.obj a b h` 在 `K` 上的对象。 -/
theorem diagramAt_obj (F : KDiagram R X S) (K : KSet X) {a b : S} (h : a ≤ b) :
    (diagramAt F K).obj a b h = (F.obj a b h).obj K := rfl

/-- 逐紧集取值 `diagramAt F K` 的态射就是 `F.map h i l r` 在 `K` 上的分量。 -/
theorem diagramAt_map (F : KDiagram R X S) (K : KSet X) {a b c d : S} (h : a ≤ b) (i : c ≤ d)
    (l : a ≤ c) (r : d ≤ b) :
    (diagramAt F K).map h i l r = (F.map h i l r).app K := rfl

/-- 限制同伦图态射在 `(a, b]` 上的分量就是 K-复形的限制链映射 `res K L h`。 -/
theorem diagramHomAt_app (F : KDiagram R X S) {K L : KSet X} (h : L.1 ⊆ K.1) {a b : S}
    (h' : a ≤ b) :
    (diagramHomAt F h).app a b h' = (F.obj a b h').res K L h := rfl

/-- 对象级总化：`totalKDiagram F` 在紧集 `K` 上的对象是 `diagramAt F K` 的全总化。 -/
theorem totalKDiagram_obj (F : KDiagram R X S) (K : KSet X) :
    (totalKDiagram F).obj K = totalDiagram (diagramAt F K) := rfl

/-- 态射级总化：限制映射就是 `diagramHomAt F h` 诱导的全总化态射 `totalMap`。 -/
theorem totalKDiagram_res (F : KDiagram R X S) {K L : KSet X} (h : L.1 ⊆ K.1) :
    (totalKDiagram F).res K L h = totalMap (diagramHomAt F h) := rfl

/-- 对角顶点 `s` 的包含在紧集 `K` 上的分量就是 HA07 的 `vertexIncl (diagramAt F K) s`。 -/
theorem vertexInclK_app (F : KDiagram R X S) (s : S) (K : KSet X) :
    (vertexInclK F s).app K = vertexIncl (diagramAt F K) s := rfl

/-- `homKDiagram` 即逐区间为同伦 K-复形。 -/
theorem homKDiagram_iff (F : KDiagram R X S) :
    homKDiagram F ↔ ∀ a b : S, ∀ h : a ≤ b, homK (F.obj a b h) := Iff.rfl

/-- `pureKDiagram` 即逐区间为纯同伦 K-复形。 -/
theorem pureKDiagram_iff (F : KDiagram R X S) :
    pureKDiagram F ↔ ∀ a b : S, ∀ h : a ≤ b, pureK (F.obj a b h) := Iff.rfl

/-- A.8.1 的陈述按定义展开（按 Convention A.0.1 要求 `X` 为局部紧 Hausdorff 空间）。 -/
theorem hocolimHomotopyKStatement_iff :
    HocolimHomotopyKStatement R X S ↔
      ∀ [T2Space X] [LocallyCompactSpace X] (F : KDiagram R X S),
        homKDiagram F → homK (totalKDiagram F) := Iff.rfl

/-- `totalKDiagram` 是良定义的 K-复形：其 `res_id` / `res_comp` 由 `totalMap_id` /
`totalMap_comp` 与 `diagramHomAt_id` / `diagramHomAt_comp` 给出。 -/
theorem totalKDiagram_res_id (F : KDiagram R X S) (K : KSet X) :
    (totalKDiagram F).res K K (Set.Subset.refl K.1) = 𝟙 ((totalKDiagram F).obj K) :=
  (totalKDiagram F).res_id K

theorem totalKDiagram_res_comp (F : KDiagram R X S) {K L M : KSet X} (h : L.1 ⊆ K.1)
    (g : M.1 ⊆ L.1) :
    (totalKDiagram F).res K L h ≫ (totalKDiagram F).res L M g
      = (totalKDiagram F).res K M (g.trans h) :=
  (totalKDiagram F).res_comp K L M h g

end ImplicitAtlas.Full.HA
