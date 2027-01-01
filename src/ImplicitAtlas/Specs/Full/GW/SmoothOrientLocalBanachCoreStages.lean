import ImplicitAtlas.Specs.Full.GW.SmoothOrientGeometryLocalBanachStages

/-!
# XT3_GW_LOCAL_BANACH_CORE 三阶段平铺拆分契约

将 `LocalBanachCoreStage`（Pardon B.13 局部 Banach Fredholm 线性化核心族构造）平铺拆分为三张独立一级子卡：
1. `LocalBanachSliceStage`（`SLICE`）：收缩 `triv.U` 至路径连通邻域 `U ∈ 𝓝 x`，选取落入平行移动域 `jt.Ω` 的局部代表族 `FixedOrderSliceFamily`；
2. `LocalBanachModelsStage`（`MODELS`）：构造各点固定阶正则垂直模型 `(N z, b z, pkg z)` 与满足逐点传输公式及 `J / K` 共轭的 Banach 等价族 `TransportedModelFamily`；
3. `LocalBanachDerivStage`（`DERIV`）：证明共轭线性化算子族 `z ↦ R z ∘ (pkg z).D₀ ∘ (P z)⁻¹` 在 `U` 上关于算子范数连续。
-/

noncomputable section
open scoped Topology Manifold ContDiff
open Filter Set
open ImplicitAtlas.Full ImplicitAtlas.Full.DM ImplicitAtlas.Full.GW ImplicitAtlas.Full.GW.Vertical
open ImplicitAtlas.Full.GW.AtlasRegularityStages
open ImplicitAtlas.Full.GW.SmoothOrient ImplicitAtlas.Full.GW.SmoothOrient.IndexFrame
open ImplicitAtlas.Full.GW.SmoothOrient.IndexFrame.GeometryStages
open ImplicitAtlas.Full.GW.SmoothOrient.IndexFrame.GeometryLocalStages
open ImplicitAtlas.Full.GW.SmoothOrient.IndexFrame.GeometryLocalAnchorStages
open ImplicitAtlas.Full.GW.SmoothOrient.IndexFrame.GeometryLocalBanachStages

namespace ImplicitAtlas.Full.GW.SmoothOrient.IndexFrame.GeometryLocalBanachCoreStages
set_option maxHeartbeats 1200000

/-- 两个连续线性等价的乘积。 -/
def prodCLE {A B C D : Type*} [NormedAddCommGroup A] [NormedSpace ℝ A]
    [NormedAddCommGroup B] [NormedSpace ℝ B]
    [NormedAddCommGroup C] [NormedSpace ℝ C]
    [NormedAddCommGroup D] [NormedSpace ℝ D]
    (f : A ≃L[ℝ] C) (g : B ≃L[ℝ] D) : (A × B) ≃L[ℝ] (C × D) where
  toFun p := (f p.1, g p.2)
  invFun p := (f.symm p.1, g.symm p.2)
  left_inv p := Prod.ext (f.symm_apply_apply p.1) (g.symm_apply_apply p.2)
  right_inv p := Prod.ext (f.apply_symm_apply p.1) (g.apply_symm_apply p.2)
  map_add' p q := Prod.ext (map_add f p.1 q.1) (map_add g p.2 q.2)
  map_smul' r p := Prod.ext (map_smul f r p.1) (map_smul g r p.2)
  continuous_toFun := f.continuous.prodMap g.continuous
  continuous_invFun := f.symm.continuous.prodMap g.symm.continuous

section CoreSplitData
variable {g n m : ℕ} {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V]
  {X : Type} [TopologicalSpace X] [ChartedSpace V X] {W : ClosedSymplectic V X}
  {atlas : ThickeningAtlas} {J : TameJ W} {β : H₂ X}
  {ι : Type} [Fintype ι] {α : ι → ThickeningDatum g n atlas J}
  [TopologicalSpace ↥(locus J β α)]

/-- 收缩后的局部路径连通邻域与落入平行移动域 `jt.Ω` 的光滑代表族。 -/
structure FixedOrderSliceFamily {e : ChartOf J β α m} {x : ↥(locus J β α)}
    (jt : LocalJTransport W J) (triv : ThreeMarkChartFamily e x) where
  U : Set ↥(locus J β α)
  U_nhds : U ∈ 𝓝 x
  U_path : IsPathConnected U
  U_sub : U ⊆ triv.U
  r : ↥(locus J β α) → StableThickened J β α
  hclass : ∀ z ∈ U, (r z).classOf = z.val
  hnodes : ∀ z ∈ U, (r z).val.domain.curve.nodes = ∅
  hr₀ : r x = triv.r₀
  hr_out : ∀ z, z ∉ U → r z = triv.r₀
  iso : ∀ z, z ∈ U →
    MarkedCurve.Iso (r z).val.domain (dropAux (n := n) (r := 3) (triv.Q.obj (triv.a_Q (e z))).val)
  hparam : ∀ z ∈ U, (r z).val.param = triv.κ_Q (e z)
  hu : ∀ z (hz : z ∈ U) (c : (r z).val.domain.curve.C),
    (r z).val.u c = triv.U_Q (e z, (triv.Q.realise (triv.a_Q (e z)) ((iso z hz).hom c)).val)
  h_JΩ : ∀ z (hz : z ∈ U) (c : (r z).val.domain.curve.C),
    ((r z).val.u c,
      triv.r₀.val.u (triv.r₀.val.domain.curve.ν
        (triv.π_N (triv.Q.realise (triv.a_Q (e z)) ((iso z hz).hom c)).val))) ∈ jt.Ω
  h_JΩ_symm : ∀ z (hz : z ∈ U) (c : (r z).val.domain.curve.C),
    (triv.r₀.val.u (triv.r₀.val.domain.curve.ν
        (triv.π_N (triv.Q.realise (triv.a_Q (e z)) ((iso z hz).hom c)).val)),
      (r z).val.u c) ∈ jt.Ω

/-- 由纤维投影 `triv.π_N` 诱导的归一化曲线间光滑映射 `q_z : (sl.r z).N → triv.r₀.N`。 -/
def fibreNormMap {e : ChartOf J β α m} {x : ↥(locus J β α)}
    {jt : LocalJTransport W J} {triv : ThreeMarkChartFamily e x}
    (sl : FixedOrderSliceFamily jt triv) (z : ↥(locus J β α)) (hz : z ∈ sl.U) :
    (sl.r z).val.domain.curve.N → triv.r₀.val.domain.curve.N :=
  fun p =>
    triv.π_N (triv.Q.realise (triv.a_Q (e z)) ((sl.iso z hz).hom ((sl.r z).val.domain.curve.ν p))).val

/-- 各点固定阶正则垂直模型与由 `jt.trans` 及 `triv.π_N` 诱导的 Banach 传输等价族。 -/
structure TransportedModelFamily {e : ChartOf J β α m} {x : ↥(locus J β α)}
    (jt : LocalJTransport W J) (triv : ThreeMarkChartFamily e x)
    (sl : FixedOrderSliceFamily jt triv)
    (N₀ : Vertical.Model triv.r₀.val fixedOrder 2) (b₀ : Vertical.Chart N₀)
    (pkg₀ : VerticalFredholmPackage triv.r₀ N₀ b₀) where
  N : ∀ z, Vertical.Model (sl.r z).val fixedOrder 2
  b : ∀ z, Vertical.Chart (N z)
  hreg : ∀ z, (b z).regular
  pkg : ∀ z, VerticalFredholmPackage (sl.r z) (N z) (b z)
  P_U : ∀ z, (N z).U ≃L[ℝ] N₀.U
  P_E : ∀ z, (N z).E ≃L[ℝ] N₀.E
  R : ∀ z, (N z).Y ≃L[ℝ] N₀.Y
  hPU_transport : ∀ z (hz : z ∈ sl.U) (v : (N z).U) (c : (sl.r z).val.domain.curve.C),
    N₀.ξ (P_U z v)
      (triv.r₀.val.domain.curve.ν
        (triv.π_N (triv.Q.realise (triv.a_Q (e z)) ((sl.iso z hz).hom c)).val)) =
      jt.trans ((sl.r z).val.u c)
        (triv.r₀.val.u (triv.r₀.val.domain.curve.ν
          (triv.π_N (triv.Q.realise (triv.a_Q (e z)) ((sl.iso z hz).hom c)).val)))
        ((N z).ξ v c)
  hPE_coeff : ∀ z (ev : (N z).E), N₀.coeff (P_E z ev) = (N z).coeff ev
  hR_transport : ∀ z (hz : z ∈ sl.U) (y : (N z).Y) (p : (sl.r z).val.domain.curve.N)
      (w : ℂ),
    let qz := fibreNormMap sl z hz
    let dq := mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) qz p
    let a : ℂ := dq w
    let b : ℂ := dq (Complex.I * w)
    let w' : ℂ := ((2 : ℝ)⁻¹ : ℝ) • (a - Complex.I * b)
    N₀.η (R z y) (qz p) w' =
      jt.trans ((sl.r z).val.u ((sl.r z).val.domain.curve.ν p))
        (triv.r₀.val.u (triv.r₀.val.domain.curve.ν (qz p)))
        ((N z).η y p w)
  hJ_conj : ∀ z w,
    pkg₀.J₀.J (prodCLE (ContinuousLinearEquiv.refl ℝ (Base g n))
      (prodCLE (P_U z) (prodCLE (P_E z) (P_E z))) w) =
      prodCLE (ContinuousLinearEquiv.refl ℝ (Base g n))
        (prodCLE (P_U z) (prodCLE (P_E z) (P_E z))) ((pkg z).J₀.J w)
  hK_conj : ∀ z y, pkg₀.K₀.J (R z y) = R z ((pkg z).K₀.J y)

/-- 由 `P_U, P_E` 组装的总源空间 Banach 连续线性等价 `P z`。 -/
def TransportedModelFamily.P {e : ChartOf J β α m} {x : ↥(locus J β α)}
    {jt : LocalJTransport W J} {triv : ThreeMarkChartFamily e x}
    {sl : FixedOrderSliceFamily jt triv}
    {N₀ : Vertical.Model triv.r₀.val fixedOrder 2} {b₀ : Vertical.Chart N₀}
    {pkg₀ : VerticalFredholmPackage triv.r₀ N₀ b₀}
    (tm : TransportedModelFamily jt triv sl N₀ b₀ pkg₀)
    (z : ↥(locus J β α)) :
    (Base g n × (tm.N z).U × (tm.N z).E × (tm.N z).E) ≃L[ℝ]
      (Base g n × N₀.U × N₀.E × N₀.E) :=
  prodCLE (ContinuousLinearEquiv.refl ℝ (Base g n))
    (prodCLE (tm.P_U z) (prodCLE (tm.P_E z) (tm.P_E z)))

end CoreSplitData

/-- 子卡 1 目标（`SLICE`）：收缩邻域并选取落入平行移动域 `jt.Ω` 的局部光滑代表族。 -/
def LocalBanachSliceStage : Prop :=
  Statement (fun data β D =>
    AtRegular data β D (fun A m τR => letI := τR
      ∀ (e : ChartOf _ β (FinFam data A) m) (x : ↥(locus _ β (FinFam data A)))
        (jt : LocalJTransport _ _) (triv : ThreeMarkChartFamily e x),
        SmoothAt e x → Nonempty (FixedOrderSliceFamily jt triv)))

/-- 子卡 2 目标（`MODELS`）：构造固定阶正则垂直模型族及满足逐点传输公式与 `J / K` 共轭的 Banach 等价族。 -/
def LocalBanachModelsStage : Prop :=
  FixedModelStage →
  Statement (fun data β D =>
    AtRegular data β D (fun A m τR => letI := τR
      ∀ (e : ChartOf _ β (FinFam data A) m) (x : ↥(locus _ β (FinFam data A)))
        (jt : LocalJTransport _ _) (triv : ThreeMarkChartFamily e x)
        (sl : FixedOrderSliceFamily jt triv)
        (N₀ : Vertical.Model triv.r₀.val fixedOrder 2) (b₀ : Vertical.Chart N₀)
        (pkg₀ : VerticalFredholmPackage triv.r₀ N₀ b₀),
        SmoothAt e x → b₀.regular →
        Nonempty (TransportedModelFamily jt triv sl N₀ b₀ pkg₀)))

/-- 子卡 3 目标（`DERIV`）：证明共轭线性化算子族在收缩邻域 `sl.U` 上关于算子范数连续。 -/
def LocalBanachDerivStage : Prop :=
  Statement (fun data β D =>
    AtRegular data β D (fun A m τR => letI := τR
      ∀ (e : ChartOf _ β (FinFam data A) m) (x : ↥(locus _ β (FinFam data A)))
        (jt : LocalJTransport _ _) (triv : ThreeMarkChartFamily e x)
        (sl : FixedOrderSliceFamily jt triv)
        (N₀ : Vertical.Model triv.r₀.val fixedOrder 2) (b₀ : Vertical.Chart N₀)
        (pkg₀ : VerticalFredholmPackage triv.r₀ N₀ b₀)
        (tm : TransportedModelFamily jt triv sl N₀ b₀ pkg₀),
        SmoothAt e x → b₀.regular →
        ContinuousOn (fun z =>
          (tm.R z).toContinuousLinearMap.comp
            ((tm.pkg z).D₀.comp (tm.P z).symm.toContinuousLinearMap)) sl.U))

end ImplicitAtlas.Full.GW.SmoothOrient.IndexFrame.GeometryLocalBanachCoreStages
end
