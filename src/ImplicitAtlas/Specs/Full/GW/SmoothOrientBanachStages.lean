import ImplicitAtlas.Specs.Full.GW.SmoothOrientChartStages

/-!
# XT3_GW_REG_SMOOTH_ORIENT_CHART_BANACH 二阶段拆分契约

将 `BanachSliceExists`（光滑正则点处的 Banach 切片构造）平铺拆分为两张独立子卡：
1. `BanachSlicePreExists`：构造不含核维数等式但满足局部满射性的 Banach 切片 `BanachSlicePre`；
2. `BanachSliceKerDim`：证明任意 `BanachSlicePre` 的线性化核维数等于正则轨迹的局部欧氏维数 `m`。
-/

noncomputable section
open scoped Manifold ContDiff
open ImplicitAtlas.Full ImplicitAtlas.Full.GW ImplicitAtlas.Full.GW.Vertical
open ImplicitAtlas.Full.DM
open ImplicitAtlas.Full.GW.AtlasRegularityStages
open ImplicitAtlas.Full.GW.SmoothOrient
open ImplicitAtlas.Full.GW.SmoothOrient.ChartStages
open Set Topology Filter

namespace ImplicitAtlas.Full.GW.SmoothOrient.BanachStages

/-- 不含 `finrank_ker`、但带局部满射性 `nhds_readout` 的 Banach 切片数据。 -/
structure BanachSlicePre {g n : ℕ} {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V]
    {X : Type} [TopologicalSpace X] [ChartedSpace V X] {W : ClosedSymplectic V X}
    {atlas : ThickeningAtlas} {J : TameJ W} {β : H₂ X}
    {ι : Type} [Fintype ι] {α : ι → ThickeningDatum g n atlas J}
    [TopologicalSpace ↥(locus J β α)]
    (x : ↥(locus J β α)) where
  E : Type
  [normE : NormedAddCommGroup E]
  [spaceE : NormedSpace ℝ E]
  [compE : CompleteSpace E]
  H : Type
  [normH : NormedAddCommGroup H]
  [spaceH : NormedSpace ℝ H]
  [compH : CompleteSpace H]
  B : Set E
  isOpen_B : IsOpen B
  zero_mem_B : (0 : E) ∈ B
  F : E → H
  F_zero : F 0 = 0
  contDiffOn_F : ContDiffOn ℝ 1 F B
  surj_fderiv : Function.Surjective (fderiv ℝ F 0)
  finDim_ker : FiniteDimensional ℝ (LinearMap.ker (fderiv ℝ F 0))
  ℓ : ℕ
  P : CurvePatch g (n + ℓ)
  Div : IncidenceDivisor V X
  hol_P : CurvePatchHolomorphic P
  b : E → P.B
  κ : E → Coeff α
  U : E × P.T → X
  contMDiffOn_b : ContMDiffOn 𝓘(ℝ, E) 𝓘(ℝ, BaseModel g (n + ℓ)) 1 b B
  contDiffOn_κ : ∀ φ : Coeff α →ₗ[ℝ] ℝ, ContDiffOn ℝ 1 (fun w => φ (κ w)) B
  readout : E → ↥(locus J β α)
  readout_zero : readout 0 = x
  continuousOn_readout : ContinuousOn readout {w ∈ B | F w = 0}
  injOn_readout : Set.InjOn readout {w ∈ B | F w = 0}
  nhds_readout : ∀ U ∈ 𝓝 (0 : E), readout '' (U ∩ {w ∈ B | F w = 0}) ∈ 𝓝 x
  rep_of_zero : ∀ w ∈ B, F w = 0 →
    ∃ (r : StableThickened J β α)
      (h : MarkedCurve.Iso r.val.domain (dropAux (P.obj (b w)).val)),
      r.classOf = (readout w).val ∧ r.val.param = κ w ∧
      ∀ c, r.val.u c = U (w, (P.realise (b w) (h.hom c)).val)
  smooth_zero : ∃ (r : StableThickened J β α)
      (h : MarkedCurve.Iso r.val.domain (dropAux (P.obj (b 0)).val)),
      r.classOf = x.val ∧ r.val.domain.curve.nodes = ∅ ∧
      TransverseToDivisor Div r.val.domain r.val.u ∧ r.val.param = κ 0 ∧
      ∀ c, r.val.u c = U (0, (P.realise (b 0) (h.hom c)).val)
  mark_zero : ∀ j : Fin ℓ, U (0, P.F.mark (Fin.natAdd n j) (b 0)) ∈ Div.interior
  extends_on : ∀ w ∈ B, ∀ p : P.T, P.F.proj p = b w →
    ∃ (N : Set (E × P.T)) (G : E × P.T → X),
      (w, p) ∈ N ∧ BanachExtends (V := V) P B b U G N
  deriv_inj_zero : ∀ δ : E, fderiv ℝ F 0 δ = 0 →
    mfderiv 𝓘(ℝ, E) 𝓘(ℝ, BaseModel g (n + ℓ)) b 0 δ = 0 →
    (∀ φ : Coeff α →ₗ[ℝ] ℝ, fderiv ℝ (fun w => φ (κ w)) 0 δ = 0) →
    (∀ p : P.T, P.F.proj p = b 0 →
      ∀ (N : Set (E × P.T)) (G : E × P.T → X), (0, p) ∈ N →
        BanachExtends (V := V) P B b U G N →
        mfderiv (𝓘(ℝ, E).prod 𝓘(ℝ, TotalModel g (n + ℓ))) 𝓘(ℝ, V) G (0, p)
          ((δ, 0) : E × TotalModel g (n + ℓ)) = 0) →
    δ = 0

attribute [instance] BanachSlicePre.normE BanachSlicePre.spaceE BanachSlicePre.compE
  BanachSlicePre.normH BanachSlicePre.spaceH BanachSlicePre.compH

section Items
variable {g n : ℕ} {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V]
  {X : Type} [TopologicalSpace X] [ChartedSpace V X] {W : ClosedSymplectic V X}
  {atlas : ThickeningAtlas} {J : TameJ W}
  {Idx : Type} [DecidableEq Idx] (data : Idx → ThickeningDatum g n atlas J)
  (β : H₂ X) (D : GraphMetrics X)

def BanachSlicePreExistsAt : Prop :=
  AtRegular data β D (fun A _ τR => letI := τR
    ∀ x : ↥(locus J β (FinFam data A)), x ∈ smoothPart J β (FinFam data A) →
      Nonempty (BanachSlicePre x))

def BanachSliceKerDimAt : Prop :=
  AtRegular data β D (fun A m τR => letI := τR
    ∀ x : ↥(locus J β (FinFam data A)), x ∈ smoothPart J β (FinFam data A) →
      ∀ s : BanachSlicePre x, Module.finrank ℝ (LinearMap.ker (fderiv ℝ s.F 0)) = m)

end Items

/-- 子卡 1 目标：在光滑正则点处构造 `BanachSlicePre`。 -/
def BanachSlicePreExists : Prop :=
  Statement (fun data β D => BanachSlicePreExistsAt data β D)

/-- 子卡 2 目标：证明 `BanachSlicePre` 的线性化核维数等于 `m`。 -/
def BanachSliceKerDim : Prop :=
  Statement (fun data β D => BanachSliceKerDimAt data β D)

end ImplicitAtlas.Full.GW.SmoothOrient.BanachStages
end
