# XT3_FLOER_AUG_BDRY_FACE 停工草稿（dq-worker-3）

## 状态
- 已编译通过：`src/ImplicitAtlas/Impl/Full/FA/AugBoundaryFace/Strata.lean`（job 71f16d65）、`FlagParts.lean`（job 9cd13c26，分量/生成元引理、flagComp_flagD(任意 q)、resInr/inclSum 引理）。本目录有副本。
- **未写**：辅助引理文件、`Assembly.lean`、`Main.lean`。
- 组装目标：`theorem faceResidue_of (hE3 : ResiduePointStatement) (hCV : CornerValueStatement) : FaceResidueStatement`。
- 交付名：`ImplicitAtlas.Full.FA.AugBoundaryFace.proved`（命名空间里没有 `Impl`）。
- 只缺两张前置卡：STRATUM（`ResiduePointStatement`，文本见 notes/XT3_FLOER_AUG_BDRY_STRATUM/Export.lean）、CORNER_VALUE（`CornerValueStatement`）。

## 现成引理
- `ImplicitAtlas.Impl.Full.FA.AugBoundaryCorner.Transport.proved`：.2.2.1 = FaceVirtualValue，.2.2.2 = GeomReference
- `...AugBoundaryCorner.CoherenceFace.cornerCoherenceFace`
- `ImplicitAtlas.Impl.Full.FA.AugBoundaryCorner.Point.relValueUnique`
- `...StratumTotal.stratumSupport` / `pushOp_res`；`...Cone.Pair.Squares.bd_subsingleton`
- `...TerminalAtlas.OrientationExistence.normalProductLaws`

## 辅助引理（待写）
0. vertexIncl 分量为零的 `p ≠ 0` 版本（用 `flagComp_gen_len`）。现有 `flagComp_vertexIncl_eq_zero` 要求 σ last ≠ s，X 侧 p≥1 时 σ last = top = s，用不上。
1. 推前在内点为零：`stratumSupport`（K := pointK x ⊆ openStratum t）+ `pushOp_res`，再 `closedK SA (pointK x.val) t = pointK x`。
2. 闭链工具：由元素造 0 次闭链；差边界则同类；类为零则在 d(-1)0 的像里。
3. 符号缩放：n*n=1 时 `IsRelValueAt z int → IsRelValueAt (n•z) int'`；`RefValue sx w c → RefValue (n•sx) w (n•c)`。
4. p=0：由 `IsBasicClass` 的锥闭链 W 的内点子句得 `IsRelValueAt`（用 `cyclesMap (coneIncl)` 和 `homologyπ_naturality`；内点处 bd 项子奇异）。
5. `evalAt h x n := mkQ(range d(-1)0) ∘ res ∘ extendMap (le_refl s) h ∘ castX`：evalAt_d = 0；a≠c 时 relMap 后为 0（`relMap_extend` 取 i'=le_refl）；a 相同时与原值一致；bdMap 非顶情形化为 relMap。
6. 自然性：`extendMap X ≫ faceVirtual h = faceVirtual(le_refl) ≫ extendMap T`（`FaceCoherent.natural` h (le_refl a) (le_refl a) h，消去 shiftCast）。

## 主证明（符号已核）
s := ⟨faceStratum d (top X), hs⟩，codim 1。
- **h2**：σ 末项为 s、(σ0).codim = p+1 ⇒ σ = face∘σX（`exists_faceStratum_eq`、`faceStratum_le_iff`）。τs := Fin.snoc (face∘σX) (top T)。x_X 由面嵌入满射（face_isRestriction 第 …2.1 项）取，层级由 `level_face`。
- T 侧 a：incl κ0 = −bdTop W1 − D(b_T + w)；顶点部分分量为零；`flagComp_flagD` 得 (−1)^p·mk(z_T)，z_T 来自 hCV(T,p+1,τs)，值 cornerSign T (p+1)•(1⊗cS_T)。huniq 用余维饱和，hzero 用 evalAt_zero。
- T 侧 b：incl f = faceMap xX；分量 = mk(res (faceVirtual y0'))，y0' := extX (xX 的 σX 分量)。
- X 侧：xX = relTop W2 − augArrow b − augRel.d r；d r 项由 `flagComp_flagD_eq_zero`（q=−1）消去。p≥1：分量 = −mk(z_X)，z_X 来自 hCV(X,σX,β:=b_X,κ:=ν)，z0 := −z_X。p=0：augArrow 项为零，z0 由 res W2 给出（引理 4），值 sectionValue σ = vdim.negOnePow•(1⊗ω) = −cornerSign X 0•(1⊗cS_X)。故 y0' 有 `HasRefValueAt`，sA := −cornerSign X p•(1⊗cS_X)。
- 相容性：`cornerCoherenceFace`（σ':=τs, x'=z'=x.val）得 V = (−eps)•cS_T；fP/mP 取 incIdx∘faceIdx 与 HEq 搬运，参照由 GeomReference，再用 FaceVirtualValue 得 z2，值 sB := −cornerSign X p•(1⊗V)。
- 收尾：cornerSign T (p+1) = (−1)^(p+1)·cornerSign X p；eps²=1；(−1)^p z_T 与 −eps z2 值相同，`relValueUnique` 同类 ⇒ mk = 0 ⇒ E3 要的 ∃ y。
- **h1**：D κ = eps•D f；D f 经 incl = faceMap(augArrow(incl ν))（`inclSum_flagD_comm`、faceMap.comm、augArrow∘ν）。用 `resInr_inclSum_self` 拉回 ≠top，再逐生成元（`flagGen_ext`）证 resInr_{≤s} 落在 frontier 的 inclSum 里（σ last ≠ top X，故所有面层都 < s）。
