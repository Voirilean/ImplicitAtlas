# FIX_EL_FLOER_TGT_COLLAR：改法、可实现性与重审

## 缺陷（主线 head #1344）
`FloerEL04Dictionary` 的核心数据在 `liftDeriv a y (∂₀)`（图卡 ∂₀ 的像）上读 (0,1) 形式，端和
`collar_tgt` 在柱面 ∂₀ 上读。collar 上 `liftDeriv` 是周期 1 坐标变换 `change` 导数的逆，两向量在开集上不同。
反例：`docs/shared/notes/XT3_FREDHOLM_ANALYSIS-liftderiv-refutation/`。

## 改法（只改三处表达式）
1. `FloerLocalCoefficients`：末参数 `floerTS (dlift z (planeDir 0))` → `floerTS (planeDir 0)`。
2. `FloerEL04Dictionary.tgt_compat`：`η (lift a y) (liftDeriv a y (planeDir 0))` → `η (lift a y) (planeDir 0)`。
3. `FloerEL04Dictionary.TgtCorr`：`ζ (dict.lift a y) (dict.liftDeriv a y (planeDir 0))` → `ζ (dict.lift a y) (planeDir 0)`。

测试函数里的 `dlift z (b - z)`、`smooth_lift`、`lift_diffeo`、`collar_tgt`、柱面端全部不动。

## 机器检查
- `FixTypecheck.lean`（本目录；主线定义逐字复制后只做上面三处替换）：类型检查通过，且含正面回归
  `FloerEL04Dictionary.collar_tgtCorr`：collar 上核心表达式 = `endData.tgtFrame` 乘端表达式
  （对周期的 ζ 逐点成立）。job 62d58444-c7b6-46a2-8237-c76524e8ad86 PASSED，公理仅 propext/choice/Quot.sound。
- 旧反证 `matches_false`、`bridge_false` 原样改接到新陈述：job e1bb5116-63f9-4180-8fec-c9a6eb082afe
  FAILED，恰好两处报错——`matches_false` 读核心关系的 `kc` 步、`bridge_false` 用 `TgtCorr` 的矛盾步，
  报错原因都是新陈述给出 `planeDir 0` 而非 `liftDeriv … (planeDir 0)`。

## 具体例子：各条件能同时满足（手审，未做 Lean 构造）

记号：PlaneCoord 的 (y0, y1) = (t, s)；ℂ ≅ ℝ²；对复数 c，`c_J := Re c + Im c · J`。

### Floer 数据
- 靶 T² = (ℝ/ℤ)²，标准辛形式与平坦相容 J；pt = 0。
- H = (λ/4π²)(2 − cos 2πx − cos 2πy)，0 < λ < 1，自治。常值轨道 pt 满足 ODE；时间 1 映射在 pt 的导数是
  转角 ±λ 的旋转，非退化。S := DX_H(pt) = ±λJ。
- p = q = 该轨道；path 为常值 (H, J)；k = 6；0 < δ < λ；map ≡ pt。`admissible`：本征值 2πn ∓ λ 的绝对值 ≥ λ > δ。
  `weighted`：常值映射，端对数坐标恒为 0。
- 连接：平坦图卡下 lc = 0，故 corrected = 0、torsion = 0。

### D
- Surf = S²，两图卡 z（`a=1`）与 w = 1/z（`a=2`），target = {|·| < 2}，core = {|·| < 3/2}。
  重叠 = {1/2 < |z| < 2}，开；图的相等关系 {zw = 1} 闭（分离）；光滑。
- 端参数 N ≥ 1，w>0 记为 h，0 < ε ≤ 1。负端（在图卡 1）：region = negative(−N)，
  change y = exp(2π(y1 + i y0))，excised = {|z| ≤ e^{−2π(N+h)}}，collar = {−N−h < y1 < −N}。
  正端（在图卡 2）：region = positive(N)，change y = exp(−2π(y1 + i y0))，excised = {|w| ≤ e^{−2π(N+h)}}。
  `ValidCollarGluing`：target 内、光滑、导数可逆、模周期单射、`change y ∈ excised ⟺ h ≤ distance y`、
  `frontier excised ⊆ change '' levelSet h`，均直接。两 filledDisc 不交。
- `src` 余圈取恒等。`tgt` 余圈 trans 1→2 = −e⁻¹ z̄_J² e（z ∈ 重叠），重叠不含切除盘，光滑可逆。
- 端算子：A(·,0) = ½，A(·,1) = −½J₀，B = −½S₀（J₀ = e⁻¹Je，S₀ = e⁻¹Se，e : ℝ² ≃ T_pt 使 J₀ 标准）。
  常系数，周期，在 extStrip 上椭圆；limit (a₀, a₁, b) = (A0, A1, B)；limit_elliptic 显然。
- 端 srcFrame = 1；端 tgtFrame：负端为乘 1/conj(change y)，正端为乘 −1/conj(change y)（周期、光滑、可逆）。
- 图卡算子：图卡 1：A_x = −πJ₀，A_y = π，B = χ·(−½ e⁻¹ z̄_J⁻¹ S e)；图卡 2（z 换成 −w）：A_x = −πJ₀，A_y = π，
  B = χ·(−½ e⁻¹ (−w̄)_J⁻¹ S e)。χ 为在切除盘内部截断、在穿孔域上为 1 的光滑函数。
  A 为常数，故 **在整个图卡目标（含切除盘）上椭圆**；B 光滑。
- `natural`：op_a = tgtFrame_a⁻¹ ∘ L_cyl ∘ (链式法则)，穿孔重叠上相容。`glue_natural`：
  collar 上 op_1 sc (change y) = tgtFrame_1(change y)⁻¹ e (op_end se y) = endData.tgtFrame y (op_end se y)。
- 谱数据：main，取 MainOrbitData 用同一 (T², J, H, pt)。极限的渐近算子
  a₁⁻¹(a₀u′ + bu) = J₀(u′ − S₀u) = J L_{X_H}，自伴、可逆，gap = λ。`weights`：δb ∈ (0,1)，δ < λ。
  `order`：6 ≤ 6。

### Dictionary
- endIdx：true ↦ 正端，false ↦ 负端；两端 main。tube：pt 附近的环面坐标；inTube 显然。
- endSrc/endTgt：frame ≡ e（相对管：toTube 为常值线性同构，有界 jet 显然）。
- lift_1 z = (arg z/2π, log|z|/2π)，lift_2 w = 同一柱面点（w = exp(−2π(s+it))）；liftDeriv 为其局部分支导数，可逆。
  模周期光滑、overlap 相容、模周期单射：它们是 ℂ^* ≅ 柱面的坐标。
- srcFrame_a ≡ e；**tgtFrame_1(z) = z̄_J ∘ e，tgtFrame_2(w) = (−w̄)_J ∘ e**（只要求在穿孔域光滑可逆）。
- disjoint_strips：{y1 > N} 与 {y1 < −N}。cover：|s| ≤ N 被两个穿孔 core 的 lift 覆盖，其余在条带。
  collar_lift：lift(change y) = y mod 1。collar_exact：穿孔图卡 1 的 s ∈ (−N−h, log2/2π)，只可能进负端条带且落在 collar；图卡 2 对称。
- collar_src：e⁻¹e = 1。collar_tgt：tgtFrame_1(change y)⁻¹ e = e⁻¹ z̄_J⁻¹ e = 负端 tgtFrame；正端同理。
- src_compat：ξ 周期 a.e.，lift 为局部微分同胚。tgt_compat：η_a = tgtFrame_a⁻¹ η(∂₀)，η_2 = trans η_1。

### MatchesDerivative
u 常值故 `uCoord` 光滑。测试函数 jet：值 e⁻¹w，导数 e⁻¹ Â ∘ floerTS ∘ dlift（Â : ℝ² → T_pt）。
右端 = ½(Â∂t − S w − J Â∂s)（du = 0，X(pt) = 0）。与 op_a、tgtFrame_a 的乘积逐项相等
（把 (∂x, ∂y) 换回 (∂t, ∂s) 即得 A_x, A_y；零阶项即 B 在穿孔域的值）。端上 dlift = id，直接相等。

### 三个专门问题
- **椭圆性**：成立。新约定下柱面 ∂₀ 标架相对图卡标架有因子 z̄（在切除盘边界绕数 −1，不能延拓），
  但 `tgtFrame` 只定义在穿孔域上、可自由吸收它；`D.op` 本身（含切除盘）保持为通常的 ∂̄。
- **tgt 余圈**：只在图卡重叠上要求；本例重叠不碰切除盘，无需延拓到整个盘。
- **collar_gluing / glue_natural**：成立，见上。

## 按新陈述重审（手审）
**FloerDerivativeWeakBridge：真。**
- `targetCarrier` 含 `AntiLinearForm` 与 `IsPeriodicAE`；`DerivativeFormula` 两端对 v 都反线性，故只需比 v = ∂₀。
- (⇒) 图卡上 s_a = srcFrame⁻¹ ξ∘lift（穿孔域 a.e.），ξ 局部 W^{k,2}、u 由第一合取项光滑，链式法则给出
  s_a 的弱 jet = 某仿射测试 jet；`MatchesDerivative` 把 op_a(jet) 换成 tgtFrame⁻¹ (主值 at ∂₀) =
  tgtFrame⁻¹ η(lift)(∂₀) = t.1 a。端上 lift = id 同理。弱方程 ⟺ a.e. 逐点方程。
- (⇐) `cover` 给出每个 y（模周期）落在某穿孔 core 的 lift 像或某端条带；lift 是局部微分同胚，零测集的像零测；
  周期性把结论搬回 patch 内的 y。
**FloerEL04Bridge：真（把握低于 WeakBridge）。**
- 原障碍消失：由 η ∈ tgtSections 定义 ζ(∂₀)（core 用 tgtFrame·η_a，条带用端 tgtFrame·η_end），
  core–core 重叠由 `tgt_compat` + `lift_inj`，core–条带由 `collar_exact` + `collar_tgt`，两条带不交；再反线性延拓。
- 反向由 ζ 定义元组：collar 条件即 `collar_tgtCorr`；切除盘边界附近的一致有界性来自 collar（端标架光滑到 h+ε）。
- 范数可比性是 B.4/C.4 的标准估计（标架 jet 有界、换管），未逐式核对。
**FloerThickeningAnalysis、FloerLinearizationAnalysis**：受本缺陷影响的只是其中的 WeakBridge（及 Section 中的
EL04Bridge），改后无新增障碍；其余合取项文本未变。
