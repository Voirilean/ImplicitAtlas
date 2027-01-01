import ImplicitAtlas.Specs.Full.GW.SmoothOrientGeometryLocalAnchorStages

/-!
# XT3_GW_REG_SMOOTH_ORIENT_SIGN_GEOMETRY_LOCAL_ANCHOR_BANACH 两阶段平铺拆分契约

将 `LocalBanachStage`（Pardon B.13 局部连续 Banach 空间与 Fredholm 线性化族构造）平铺拆分为两张独立一级子卡：
1. `LocalJTransportStage`（`J_TRANSPORT`）：闭辛流形与驯服近复结构 `(W, J)` 上的局部光滑 `J`-复线性平行移动族；
2. `LocalBanachCoreStage`（`CORE`）：给定 `LocalJTransportStage`、`FixedModelStage` 与 `ThreeMarkTrivStage`，构造局部连续 Banach Fredholm 线性化核心数据 `LocalBanachCore`（不含由 `D, I, K` 代数导出的 `C, contC, linear, hC`）。
-/

noncomputable section
open scoped Topology Manifold ContDiff
open Filter Set
open ImplicitAtlas.Full ImplicitAtlas.Full.GW ImplicitAtlas.Full.GW.Vertical
open ImplicitAtlas.Full.GW.AtlasRegularityStages
open ImplicitAtlas.Full.GW.SmoothOrient ImplicitAtlas.Full.GW.SmoothOrient.IndexFrame
open ImplicitAtlas.Full.GW.SmoothOrient.IndexFrame.GeometryStages
open ImplicitAtlas.Full.GW.SmoothOrient.IndexFrame.GeometryLocalStages
open ImplicitAtlas.Full.GW.SmoothOrient.IndexFrame.GeometryLocalAnchorStages
open ImplicitAtlas.Full.EL
open ImplicitAtlas.Impl.Full.XP.Completion.FredholmAnalysis.HoferLocal.PathIndependence.GaugeSign

namespace ImplicitAtlas.Full.GW.SmoothOrient.IndexFrame.GeometryLocalBanachStages
set_option maxHeartbeats 1200000

/-- 闭辛流形与驯服近复结构 `(W, J)` 上的局部光滑 `J`-复线性平行移动族。 -/
structure LocalJTransport {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V]
    {X : Type} [TopologicalSpace X] [ChartedSpace V X]
    (W : ClosedSymplectic V X) (J : TameJ W) where
  Ω : Set (X × X)
  open_Ω : IsOpen Ω
  diag_mem : ∀ x : X, (x, x) ∈ Ω
  trans : ∀ x y : X, TangentSpace 𝓘(ℝ, V) x ≃L[ℝ] TangentSpace 𝓘(ℝ, V) y
  trans_diag : ∀ x : X, trans x x = ContinuousLinearEquiv.refl ℝ (TangentSpace 𝓘(ℝ, V) x)
  trans_J : ∀ x y : X, (x, y) ∈ Ω → ∀ v : TangentSpace 𝓘(ℝ, V) x,
    trans x y (J.ac.endo x v) = J.ac.endo y (trans x y v)
  smooth :
    letI := W.symp.manifold
    ContMDiffOn (𝓘(ℝ, V).prod 𝓘(ℝ, V).tangent) 𝓘(ℝ, V).tangent ∞
      (fun p : X × TangentBundle 𝓘(ℝ, V) X =>
        (⟨p.1, trans p.2.1 p.1 p.2.2⟩ : TangentBundle 𝓘(ℝ, V) X))
      {p : X × TangentBundle 𝓘(ℝ, V) X | (p.2.1, p.1) ∈ Ω}

/-- 子卡 1 目标（`J_TRANSPORT`）：任意闭辛流形与驯服近复结构存在局部光滑 `J`-复线性平行移动族。 -/
def LocalJTransportStage : Prop :=
  ∀ {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V]
    {X : Type} [TopologicalSpace X] [ChartedSpace V X]
    (W : ClosedSymplectic V X) (J : TameJ W),
    Nonempty (LocalJTransport W J)

/-- 由实线性算子 `D` 与连续复结构 `(I, K)` 诱导的复线性部分 `C = ½(D - K ∘ D ∘ I)`。 -/
def complexLinearPart {E H : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup H] [NormedSpace ℝ H]
    (I : ContinuousComplexStruct E) (K : ContinuousComplexStruct H)
    (D : E →L[ℝ] H) : E →L[ℝ] H :=
  ((2 : ℝ)⁻¹ : ℝ) • (D - K.J.toContinuousLinearMap.comp (D.comp I.J.toContinuousLinearMap))

section CoreData
variable {g n m : ℕ} {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V]
  {X : Type} [TopologicalSpace X] [ChartedSpace V X] {W : ClosedSymplectic V X}
  {atlas : ThickeningAtlas} {J : TameJ W} {β : H₂ X}
  {ι : Type} [Fintype ι] {α : ι → ThickeningDatum g n atlas J}
  [TopologicalSpace ↥(locus J β α)]

/-- 见证图 `(e, x)` 附近的局部连续 Banach Fredholm 核心数据（`C` 及其连续性、复线性与半和恒等式由 `D, I, K` 导出）。 -/
structure LocalBanachCore (e : ChartOf J β α m) (x : ↥(locus J β α)) where
  U : Set ↥(locus J β α)
  U_nhds : U ∈ 𝓝 x
  U_path : IsPathConnected U
  U_sub : U ⊆ e.source
  E : Type
  H : Type
  [nE : NormedAddCommGroup E]
  [sE : NormedSpace ℝ E]
  [cE : CompleteSpace E]
  [nH : NormedAddCommGroup H]
  [sH : NormedSpace ℝ H]
  [cH : CompleteSpace H]
  I : ContinuousComplexStruct E
  K : ContinuousComplexStruct H
  D : ↥(locus J β α) → (E →L[ℝ] H)
  contD : ContinuousOn D U
  hD : ∀ z, fredholmCondition (D z)
  onto : ∀ z, Function.Surjective (D z)
  hC_fred : ∀ z, fredholmCondition (complexLinearPart I K (D z))
  compact : ∀ z, IsCompactOperator (complexLinearPart I K (D z) - D z)
  r : ↥(locus J β α) → StableThickened J β α
  hclass : ∀ z ∈ U, (r z).classOf = z.val
  hnodes : ∀ z ∈ U, (r z).val.domain.curve.nodes = ∅
  N : ∀ z, Vertical.Model (r z).val fixedOrder 2
  b : ∀ z, Vertical.Chart (N z)
  hreg : ∀ z ∈ U, (b z).regular
  P : ∀ z, (Base g n × (N z).U × (N z).E × (N z).E) ≃L[ℝ] E
  R : ∀ z, (N z).Y ≃L[ℝ] H
  hD_at : ∀ z ∈ U, ∀ u v ev t,
    D z (P z (u, v, ev, t)) = R z (fderiv ℝ (b z).F (b z).center (v, ev))
  hJ_at : ∀ z ∈ U, ∀ u v ev t, ∃ v' : (N z).U,
    I.J (P z (u, v, ev, t)) = P z (Complex.I • u, v', -t, ev) ∧
    ∀ c, (N z).ξ v' c = J.ac.endo ((r z).val.u c) ((N z).ξ v c)
  hK_at : ∀ z ∈ U, ∀ y p w,
    (N z).η ((R z).symm (K.J (R z y))) p w =
      J.ac.endo ((r z).val.u ((r z).val.domain.curve.ν p)) ((N z).η y p w)

attribute [instance] LocalBanachCore.nE LocalBanachCore.sE LocalBanachCore.cE
  LocalBanachCore.nH LocalBanachCore.sH LocalBanachCore.cH

end CoreData

/-- 子卡 2 目标（`CORE`）：给定局部 `J`-复线性平行移动、固定阶垂直模型与三点平凡化，构造局部 Banach Fredholm 核心族。 -/
def LocalBanachCoreStage : Prop :=
  LocalJTransportStage → FixedModelStage → ThreeMarkTrivStage →
  Statement (fun data β D =>
    AtRegular data β D (fun A m τR => letI := τR
      ∀ (e : ChartOf _ β (FinFam data A) m) (x : ↥(locus _ β (FinFam data A))),
        SmoothAt e x → Nonempty (LocalBanachCore e x)))

end ImplicitAtlas.Full.GW.SmoothOrient.IndexFrame.GeometryLocalBanachStages
end
