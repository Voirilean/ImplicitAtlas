import ImplicitAtlas.Specs.Full.GW.SmoothOrientStages

/-!
# XT3_GW_REG_SMOOTH_ORIENT_CHART 四阶段拆分契约

将 `ChartExistence`（光滑定义域正则点处的见证图存在性）平铺拆分为四个独立子卡：
1. `BanachSliceExists`：在光滑正则点处构造 Banach 切片 `BanachSlice`；
2. `BanachSliceToChart`：Banach 隐函数定理将 `BanachSlice` 化为有限维 `C¹` 参数族 `SliceChartData`；
3. `OpenSmoothTransverse`：光滑性、除子横截性、标记点落入除子内部与导数单射性的开性；
4. `InvarianceOfDomainChart`：由局部欧氏 Hausdorff 空间的区域不变性将连续单射提升为 `PartialHomeomorph`。
-/

noncomputable section
open scoped Manifold ContDiff
open ImplicitAtlas.Full ImplicitAtlas.Full.GW ImplicitAtlas.Full.GW.Vertical
open ImplicitAtlas.Full.DM
open ImplicitAtlas.Full.GW.AtlasRegularityStages
open ImplicitAtlas.Full.GW.SmoothOrient
open Set Topology Filter

namespace ImplicitAtlas.Full.GW.SmoothOrient.ChartStages

/-- Banach 空间上的 `C¹` 纤维延拓条件，与 `SmoothOrient.Extends` 平行。 -/
def BanachExtends {g k : ℕ} {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V]
    {X : Type} [TopologicalSpace X] [ChartedSpace V X]
    {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (P : CurvePatch g k) (B : Set E) (b : E → P.B)
    (U G : E × P.T → X) (N : Set (E × P.T)) : Prop :=
  IsOpen N ∧
    ContMDiffOn (𝓘(ℝ, E).prod 𝓘(ℝ, TotalModel g k)) 𝓘(ℝ, V) 1 G N ∧
    ∀ q ∈ N, q.1 ∈ B → P.F.proj q.2 = b q.1 → G q = U q

/-- 光滑定义域正则点 `x` 附近的 Banach 切片数据。 -/
structure BanachSlice {g n : ℕ} {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V]
    {X : Type} [TopologicalSpace X] [ChartedSpace V X] {W : ClosedSymplectic V X}
    {atlas : ThickeningAtlas} {J : TameJ W} {β : H₂ X}
    {ι : Type} [Fintype ι] {α : ι → ThickeningDatum g n atlas J}
    [TopologicalSpace ↥(locus J β α)]
    (x : ↥(locus J β α)) (m : ℕ) where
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
  finrank_ker : Module.finrank ℝ (LinearMap.ker (fderiv ℝ F 0)) = m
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

attribute [instance] BanachSlice.normE BanachSlice.spaceE BanachSlice.compE
  BanachSlice.normH BanachSlice.spaceH BanachSlice.compH

/-- 经 Banach 隐函数定理得到的有限维 `C¹` 参数化族（在原点带光滑横截与导数单射见证）。 -/
structure SliceChartData {g n : ℕ} {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V]
    {X : Type} [TopologicalSpace X] [ChartedSpace V X] {W : ClosedSymplectic V X}
    {atlas : ThickeningAtlas} {J : TameJ W} {β : H₂ X}
    {ι : Type} [Fintype ι] {α : ι → ThickeningDatum g n atlas J}
    [TopologicalSpace ↥(locus J β α)]
    (x : ↥(locus J β α)) (m : ℕ) where
  O : Set (Par m)
  isOpen_O : IsOpen O
  zero_mem_O : (0 : Par m) ∈ O
  ψ : Par m → ↥(locus J β α)
  ψ_zero : ψ 0 = x
  continuousOn_ψ : ContinuousOn ψ O
  injOn_ψ : Set.InjOn ψ O
  ℓ : ℕ
  P : CurvePatch g (n + ℓ)
  Div : IncidenceDivisor V X
  hol_P : CurvePatchHolomorphic P
  b : Par m → P.B
  κ : Par m → Coeff α
  U : Par m × P.T → X
  contMDiffOn_b : ContMDiffOn 𝓘(ℝ, Par m) 𝓘(ℝ, BaseModel g (n + ℓ)) 1 b O
  contDiffOn_κ : ∀ φ : Coeff α →ₗ[ℝ] ℝ, ContDiffOn ℝ 1 (fun v => φ (κ v)) O
  rep_on : ∀ v ∈ O,
    ∃ (r : StableThickened J β α)
      (h : MarkedCurve.Iso r.val.domain (dropAux (P.obj (b v)).val)),
      r.classOf = (ψ v).val ∧ r.val.param = κ v ∧
      ∀ c, r.val.u c = U (v, (P.realise (b v) (h.hom c)).val)
  smooth_zero : ∃ (r : StableThickened J β α)
      (h : MarkedCurve.Iso r.val.domain (dropAux (P.obj (b 0)).val)),
      r.classOf = x.val ∧ r.val.domain.curve.nodes = ∅ ∧
      TransverseToDivisor Div r.val.domain r.val.u ∧ r.val.param = κ 0 ∧
      ∀ c, r.val.u c = U (0, (P.realise (b 0) (h.hom c)).val)
  mark_zero : ∀ j : Fin ℓ, U (0, P.F.mark (Fin.natAdd n j) (b 0)) ∈ Div.interior
  extends_on : ∀ v ∈ O, ∀ p : P.T, P.F.proj p = b v →
    ∃ (N : Set (Par m × P.T)) (G : Par m × P.T → X),
      (v, p) ∈ N ∧ Extends (V := V) P O b U G N
  deriv_inj_zero : ∀ δ : Par m,
    mfderiv 𝓘(ℝ, Par m) 𝓘(ℝ, BaseModel g (n + ℓ)) b 0 δ = 0 →
    (∀ φ : Coeff α →ₗ[ℝ] ℝ, fderiv ℝ (fun v => φ (κ v)) 0 δ = 0) →
    (∀ p : P.T, P.F.proj p = b 0 →
      ∀ (N : Set (Par m × P.T)) (G : Par m × P.T → X), (0, p) ∈ N →
        Extends (V := V) P O b U G N →
        mfderiv (𝓘(ℝ, Par m).prod 𝓘(ℝ, TotalModel g (n + ℓ))) 𝓘(ℝ, V) G (0, p)
          ((δ, 0) : Par m × TotalModel g (n + ℓ)) = 0) →
    δ = 0

/-- 在收缩开邻域 `O' ⊆ c.O` 上处处成立光滑性、除子横截性、标记点落入除子内部与导数单射性。 -/
def EveryPointWitness {g n : ℕ} {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V]
    {X : Type} [TopologicalSpace X] [ChartedSpace V X] {W : ClosedSymplectic V X}
    {atlas : ThickeningAtlas} {J : TameJ W} {β : H₂ X}
    {ι : Type} [Fintype ι] {α : ι → ThickeningDatum g n atlas J}
    [TopologicalSpace ↥(locus J β α)]
    {x : ↥(locus J β α)} {m : ℕ} (c : SliceChartData x m) (O' : Set (Par m)) : Prop :=
  IsOpen O' ∧ (0 : Par m) ∈ O' ∧ O' ⊆ c.O ∧
  (∀ v ∈ O', ∃ (r : StableThickened J β α)
      (h : MarkedCurve.Iso r.val.domain (dropAux (c.P.obj (c.b v)).val)),
    r.classOf = (c.ψ v).val ∧ r.val.domain.curve.nodes = ∅ ∧
    TransverseToDivisor c.Div r.val.domain r.val.u ∧ r.val.param = c.κ v ∧
    ∀ pt, r.val.u pt = c.U (v, (c.P.realise (c.b v) (h.hom pt)).val)) ∧
  (∀ v ∈ O', ∀ j : Fin c.ℓ, c.U (v, c.P.F.mark (Fin.natAdd n j) (c.b v)) ∈ c.Div.interior) ∧
  (∀ v ∈ O', ∀ δ : Par m,
    mfderiv 𝓘(ℝ, Par m) 𝓘(ℝ, BaseModel g (n + c.ℓ)) c.b v δ = 0 →
    (∀ φ : Coeff α →ₗ[ℝ] ℝ, fderiv ℝ (fun u => φ (c.κ u)) v δ = 0) →
    (∀ p : c.P.T, c.P.F.proj p = c.b v →
      ∀ (N : Set (Par m × c.P.T)) (G : Par m × c.P.T → X), (v, p) ∈ N →
        Extends (V := V) c.P c.O c.b c.U G N →
        mfderiv (𝓘(ℝ, Par m).prod 𝓘(ℝ, TotalModel g (n + c.ℓ))) 𝓘(ℝ, V) G (v, p)
          ((δ, 0) : Par m × TotalModel g (n + c.ℓ)) = 0) →
    δ = 0)

section Items
variable {g n : ℕ} {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V]
  {X : Type} [TopologicalSpace X] [ChartedSpace V X] {W : ClosedSymplectic V X}
  {atlas : ThickeningAtlas} {J : TameJ W}
  {Idx : Type} [DecidableEq Idx] (data : Idx → ThickeningDatum g n atlas J)
  (β : H₂ X) (D : GraphMetrics X)

def BanachSliceExistsAt : Prop :=
  AtRegular data β D (fun A m τR => letI := τR
    ∀ x : ↥(locus J β (FinFam data A)), x ∈ smoothPart J β (FinFam data A) →
      Nonempty (BanachSlice x m))

def InvarianceOfDomainChartAt : Prop :=
  AtRegular data β D (fun A m τR => letI := τR
    ∀ (x : ↥(locus J β (FinFam data A))) (O : Set (Par m))
      (ψ : Par m → ↥(locus J β (FinFam data A))),
      IsOpen O → (0 : Par m) ∈ O → ψ 0 = x → ContinuousOn ψ O → Set.InjOn ψ O →
      ∃ e : PartialHomeomorph ↥(locus J β (FinFam data A)) (Par m),
        x ∈ e.source ∧ e.target ⊆ O ∧ ∀ v ∈ e.target, e.symm v = ψ v)

end Items

/-- 子卡 1 目标：光滑正则点处存在 Banach 切片。 -/
def BanachSliceExists : Prop :=
  Statement (fun data β D => BanachSliceExistsAt data β D)

/-- 子卡 2 目标：由 Banach 隐函数定理将 `BanachSlice` 化为 `SliceChartData`。 -/
def BanachSliceToChart : Prop :=
  ∀ {g n : ℕ} {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V]
    {X : Type} [TopologicalSpace X] [ChartedSpace V X] {W : ClosedSymplectic V X}
    {atlas : ThickeningAtlas} {J : TameJ W} {β : H₂ X}
    {ι : Type} [Fintype ι] {α : ι → ThickeningDatum g n atlas J}
    [TopologicalSpace ↥(locus J β α)]
    {x : ↥(locus J β α)} {m : ℕ},
    BanachSlice x m → Nonempty (SliceChartData x m)

/-- 子卡 3 目标：光滑性、除子横截与导数单射在原点邻域上处处成立。 -/
def OpenSmoothTransverse : Prop :=
  ∀ {g n : ℕ} {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V]
    {X : Type} [TopologicalSpace X] [ChartedSpace V X] {W : ClosedSymplectic V X}
    {atlas : ThickeningAtlas} {J : TameJ W} {β : H₂ X}
    {ι : Type} [Fintype ι] {α : ι → ThickeningDatum g n atlas J}
    [TopologicalSpace ↥(locus J β α)]
    {x : ↥(locus J β α)} {m : ℕ} (c : SliceChartData x m),
    ∃ O' : Set (Par m), EveryPointWitness c O'

/-- 子卡 4 目标：由区域不变性将连续单射参数化提升为 `PartialHomeomorph`。 -/
def InvarianceOfDomainChart : Prop :=
  Statement (fun data β D => InvarianceOfDomainChartAt data β D)

end ImplicitAtlas.Full.GW.SmoothOrient.ChartStages
end
