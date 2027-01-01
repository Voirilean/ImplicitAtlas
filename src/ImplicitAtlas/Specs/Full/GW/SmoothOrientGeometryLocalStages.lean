import ImplicitAtlas.Specs.Full.GW.SmoothOrientGeometryStages
import ImplicitAtlas.Specs.Full.DM.GeometricCurveAtlas

/-!
# XT3_GW_REG_SMOOTH_ORIENT_SIGN_GEOMETRY_LOCAL 三阶段平铺拆分契约

将 `LocalStage`（Pardon B.13 三自由标记局部垂直模型族与锚点数据构造）平铺拆分为三张独立一级子卡：
1. `FixedModelStage`（`MODEL`）：光滑正则点处的固定阶（`k = 6, p = 2`）垂直模型存在性与复线性 Fredholm 算子包；
2. `ThreeMarkTrivStage`（`TRIV`）：见证图的三自由标记万有曲线族提升与局部光滑纤维平凡化；
3. `LocalAnchoredStage`（`ANCHOR`）：在 `FixedModelStage` 与 `ThreeMarkTrivStage` 之上构造局部连续 Banach 族、复/实正合列与同点兼容锚点数据，完成 `LocalStage`。
-/

noncomputable section
open scoped Manifold ContDiff Topology
open Filter Set
open ImplicitAtlas.Full ImplicitAtlas.Full.DM ImplicitAtlas.Full.GW ImplicitAtlas.Full.GW.Vertical
open ImplicitAtlas.Full.GW.AtlasRegularityStages
open ImplicitAtlas.Full.GW.SmoothOrient ImplicitAtlas.Full.GW.SmoothOrient.IndexFrame
open ImplicitAtlas.Full.GW.SmoothOrient.IndexFrame.GeometryStages
open ImplicitAtlas.Full.EL
open ImplicitAtlas.Impl.Full.XP.Completion.FredholmAnalysis.HoferLocal.PathIndependence.GaugeSign

namespace ImplicitAtlas.Full.GW.SmoothOrient.IndexFrame.GeometryLocalStages
set_option maxHeartbeats 1200000

/-- 固定 Sobolev 阶数 `k = 6`（与 `p = 2` 满足 `(k - 1) p = 10 > 2` 且覆盖 Pardon B.4 站立假设）。 -/
abbrev fixedOrder : ℕ := 6

/-- 光滑正则点固定阶垂直模型 `(N, b)` 上附带的复结构与复线性 Fredholm 算子包。 -/
structure VerticalFredholmPackage {g n : ℕ} {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V]
    {X : Type} [TopologicalSpace X] [ChartedSpace V X] {W : ClosedSymplectic V X}
    {atlas : ThickeningAtlas} {J : TameJ W} {β : H₂ X}
    {ι : Type} [Fintype ι] {α : ι → ThickeningDatum g n atlas J}
    (r : StableThickened J β α) (N : Vertical.Model r.val fixedOrder 2) (b : Vertical.Chart N) where
  J₀ : ContinuousComplexStruct (Base g n × N.U × N.E × N.E)
  K₀ : ContinuousComplexStruct N.Y
  D₀ : (Base g n × N.U × N.E × N.E) →L[ℝ] N.Y
  C₀ : (Base g n × N.U × N.E × N.E) →L[ℝ] N.Y
  hD₀ : ∀ u v e t, D₀ (u, v, e, t) = fderiv ℝ b.F b.center (v, e)
  hC₀ : ∀ w, (2 : ℝ) • C₀ w = D₀ w - K₀.J (D₀ (J₀.J w))
  hJ₀ : ∀ u v e t, ∃ v' : N.U,
    J₀.J (u, v, e, t) = (Complex.I • u, v', -t, e) ∧
    ∀ c, N.ξ v' c = J.ac.endo (r.val.u c) (N.ξ v c)
  hK₀ : ∀ y x w,
    N.η (K₀.J y) x w = J.ac.endo (r.val.u (r.val.domain.curve.ν x)) (N.η y x w)
  hFredD₀ : fredholmCondition D₀
  hFredC₀ : fredholmCondition C₀
  hComp₀ : IsCompactOperator (C₀ - D₀)

/-- 见证图 `(e, x)` 附近的三自由标记万有光滑曲线族与局部纤维平凡化数据。 -/
structure ThreeMarkChartFamily {g n m : ℕ} {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V]
    {X : Type} [TopologicalSpace X] [ChartedSpace V X] {W : ClosedSymplectic V X}
    {atlas : ThickeningAtlas} {J : TameJ W} {β : H₂ X}
    {ι : Type} [Fintype ι] {α : ι → ThickeningDatum g n atlas J}
    [TopologicalSpace ↥(locus J β α)]
    (e : ChartOf J β α m) (x : ↥(locus J β α)) where
  U : Set ↥(locus J β α)
  U_nhds : U ∈ 𝓝 x
  U_path : IsPathConnected U
  U_sub : U ⊆ e.source
  Q : CurvePatch g (n + 3)
  hQ : VersalPatch Q
  O_Q : Set (Par m)
  isOpen_O_Q : IsOpen O_Q
  mem_O_Q : e x ∈ O_Q
  O_Q_sub : O_Q ⊆ e.target
  img_sub_O_Q : e '' U ⊆ O_Q
  a_Q : Par m → Q.B
  κ_Q : Par m → Coeff α
  U_Q : Par m × Q.T → X
  contMDiffOn_a_Q : ContMDiffOn 𝓘(ℝ, Par m) 𝓘(ℝ, BaseModel g (n + 3)) 1 a_Q O_Q
  contDiffOn_κ_Q : ∀ φ : Coeff α →ₗ[ℝ] ℝ, ContDiffOn ℝ 1 (fun v => φ (κ_Q v)) O_Q
  rep_on : ∀ v ∈ O_Q,
    ∃ (r : StableThickened J β α)
      (h : MarkedCurve.Iso r.val.domain (dropAux (n := n) (r := 3) (Q.obj (a_Q v)).val)),
      r.classOf = (e.symm v).val ∧ r.val.domain.curve.nodes = ∅ ∧ r.val.param = κ_Q v ∧
      ∀ c, r.val.u c = U_Q (v, (Q.realise (a_Q v) (h.hom c)).val)
  extends_on : ∀ v ∈ O_Q, ∀ p : Q.T, Q.F.proj p = a_Q v →
    ∃ (N_ext : Set (Par m × Q.T)) (G : Par m × Q.T → X),
      (v, p) ∈ N_ext ∧ Extends (V := V) Q O_Q a_Q U_Q G N_ext
  r₀ : StableThickened J β α
  r₀_class : r₀.classOf = x.val
  r₀_smooth : r₀.val.domain.curve.nodes = ∅
  iso₀ : MarkedCurve.Iso r₀.val.domain (dropAux (n := n) (r := 3) (Q.obj (a_Q (e x))).val)
  r₀_param : r₀.val.param = κ_Q (e x)
  r₀_u : ∀ c, r₀.val.u c = U_Q (e x, (Q.realise (a_Q (e x)) (iso₀.hom c)).val)
  W_T : Set Q.T
  isOpen_W_T : IsOpen W_T
  fibre_sub_W_T : ∀ v ∈ O_Q, ∀ q : Q.T, Q.F.proj q = a_Q v → q ∈ W_T
  π_N : Q.T → r₀.val.domain.curve.N
  contMDiffOn_π_N : ContMDiffOn 𝓘(ℝ, TotalModel g (n + 3)) 𝓘(ℝ, ℂ) 1 π_N W_T
  π_N_central : ∀ c : r₀.val.domain.curve.C,
    r₀.val.domain.curve.ν (π_N (Q.realise (a_Q (e x)) (iso₀.hom c)).val) = c
  π_N_bij : ∀ v ∈ O_Q, Function.Bijective (fun q : Q.F.fibre (a_Q v) => π_N q.val)

/-- 子卡 1 目标（`MODEL`）：光滑正则点处存在固定阶 `k = 6, p = 2` 正则垂直模型，且任意此类模型均带有复线性 Fredholm 算子包。 -/
def FixedModelStage : Prop :=
  Statement (fun data β D =>
    AtRegular data β D (fun A _ _ =>
      ∀ (r : StableThickened _ β (FinFam data A)),
        r.classOf ∈ locus _ β (FinFam data A) →
        r.val.domain.curve.nodes = ∅ →
        (∃ (N : Vertical.Model r.val fixedOrder 2) (b : Vertical.Chart N), b.regular) ∧
        ∀ (N : Vertical.Model r.val fixedOrder 2) (b : Vertical.Chart N),
          b.regular → Nonempty (VerticalFredholmPackage r N b)))

/-- 子卡 2 目标（`TRIV`）：对每个满足 `SmoothAt e x` 的见证图与光滑正则点，构造三自由标记万有光滑曲线族与局部纤维平凡化。 -/
def ThreeMarkTrivStage : Prop :=
  Statement (fun data β D =>
    AtRegular data β D (fun A m τR => letI := τR
      ∀ (e : ChartOf _ β (FinFam data A) m) (x : ↥(locus _ β (FinFam data A))),
        SmoothAt e x → Nonempty (ThreeMarkChartFamily e x)))

/-- 子卡 3 目标（`ANCHOR`）：在固定阶垂直模型与三自由标记局部平凡化之上构造局部连续 Fredholm 族与兼容锚点，完成 `LocalStage`。 -/
def LocalAnchoredStage : Prop :=
  FixedModelStage → ThreeMarkTrivStage → LocalStage

end ImplicitAtlas.Full.GW.SmoothOrient.IndexFrame.GeometryLocalStages
end
