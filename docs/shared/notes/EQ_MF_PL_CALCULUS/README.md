# MF 链 PL 演算（来自 FIX_EQ_MF_CHAIN_OPS，已单文件检查通过）

两个文件与 `src/ImplicitAtlas/Impl/Full/EQ/MFChainOps/` 下同名文件一致；卡合并后直接
`import ImplicitAtlas.Impl.Full.EQ.MFChainOps.PL` / `...Transport` 即可，不必复制。

- `PL.lean`（命名空间 `ImplicitAtlas.Full.EQ.MFChainOps`）
  - `exists_polytope_inter_preimage`：`{x ∈ conv A | L x ∈ conv B}` 仍是多胞形（极点 + Krein–Milman）
  - `IsPLMap.comp`、`IsPLMap.continuous_induced`、`isPLMap_val`、`isCompactPolyhedron_range`
  - `plSymm`、`plTrans`
- `Transport.lean`
  - `pullChart`（球图卡沿 PL 同胚拉回）、`pullChart_map`、`emb_mem_pullChart`、`mem_nhdsWithin_carrier`
  - `transport` 与 `transportWellPosed : TransportWellPosed`（无条件）
  - `isFaceOrientation_transport`、`isFaceOrientation_neg`
  - `orMod_hom_ext`、`orLift`、`specLinearMap_eq_orLift`
