# PR_HA_CECH_SPECTRAL 交接：Pardon A.4.13 超上同调谱序列（证明已写完，未集成）

## 现状

- 卡片 `PR_HA_CECH_SPECTRAL` 为 `CANCELED`。原因是同一次拆卡的兄弟卡 `PR_HA_CECH_CONE`
  累计 3 次 `INVALID_STATEMENT`，整个拆卡被回滚；**与本卡命题无关**。
- 源码在同级目录 `PR_HA_CECH_SPECTRAL-drafts/`（10 个模块，约 3100 行）。

## 验证到什么程度

- `vl.sh check --kind LEAN --path .../HyperSpectral/Proof.lean` 通过
  （job `b5bbc973`，2026-12-24T19:18:02Z，会话 `ba38710a`，回滚前）。
- **没有走 `finish`**：没有跑过 `src/Targets/PR_HA_CECH_SPECTRAL.lean` 的验收，也没有跑公理审计。
- 源码中 grep 不到 `sorry`、`admit`、`native_decide`、`unsafe`、`axiom` 声明。

## 顶层定理

`Proof.lean`：

```lean
namespace ImplicitAtlas.Full.XP
theorem cech_hyper_spectral (R : Type) [CommRing R] (X : Type) [TopologicalSpace X]
    [CompactSpace X] [T2Space X] :
    ImplicitAtlas.Full.HA.CompactCech.HypercohomologySpectralSequenceStatement R X
```

原卡目标就是 `verify_pr_ha_cech_spectral := cech_hyper_spectral`。
父卡 `PR_HA_CECH` 的目标合取式里也包含同一条陈述。

## 复用方法

模块之间的 `import` 假定它们位于
`src/ImplicitAtlas/Impl/Full/XP/TerminalAlgebra/CechPurity/HyperSpectral/`
（在父卡 `PR_HA_CECH` 的 `ownedPaths` 之内）。原样写入后重新 `check` 即可；
若放到别处，需要改各文件的 `import` 行。内部命名空间是
`ImplicitAtlas.Full.HA.CompactCech.HyperSS`（`ImplicitAtlas.CechColumn` 一带已有同名声明，不要改回短命名空间）。

## 模块（按依赖顺序）

| 模块 | 内容 |
| --- | --- |
| `Lists` | 有序指标表上的符号、边缘 `bd` 与 prism 列表引理 |
| `Filtered` | 带递减滤过的上链复形 `FC R`：`Z_r`、`B_r`、`E_r`、`d_r`、同伦、有界性、纯代数的页/分次件引理 |
| `Colimit` | 有向余极限 `Colim`，以及“余极限与子商交换”引理 `subquot` |
| `Cech` | Čech 总复形的实现、细化映射、prism 同伦、按内部次数滤过 `coverFC` |
| `Pages` | 抽象系统 `FSys`：有限紧覆盖上各页的有向余极限与 `d_r` |
| `PageIso` | `E_{r+1} ≅ H(E_r, d_r)` |
| `Spectral` | 组装 `SpectralSequence R` |
| `EOne` | `E1^{p,q} ≅ Ȟ^q(X;F^p)`，`d1` 带符号 `(-1)^{pq}`（`Int.negOnePow`） |
| `Conv` | 极限项滤过、`gr` 与 `E∞` 的同构、收敛性（一致有界） |
| `Proof` | 覆盖系统、拼装、顶层定理 |

## 证明路线

按内部次数（F 次数）滤过每个有限紧覆盖的 Čech 总复形；页定义为这些滤过复形的页
沿覆盖有向系统的余极限；细化选择的无关性由 prism 同伦给出（与滤过相容，从第 1 页起诱导相同的映射）；
收敛性来自 `F` 下有界给出的一致有界。

## 编译性能上的坑（复用或改写时注意）

远程 worker 内存约 6G，下面几条是为避免 OOM / elaborator 超时做的：

- `Sys` 的取值族 `V` 作参数传入，不做结构字段；
- 余极限类型用 `def` 配显式 instance，不用 `abbrev`；
- 页的数学放在纯 `FC` 引理里，余极限层只用抽象的 `subquot`；
- 下游文件对 `Sys.ι/lift/map`、`FC.cl/dE/mapE`、`FSys.dSys`、`phiE` 加 `attribute [local irreducible]`。
