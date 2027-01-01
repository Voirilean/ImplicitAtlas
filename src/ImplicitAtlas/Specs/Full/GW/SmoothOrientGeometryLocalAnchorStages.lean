import ImplicitAtlas.Specs.Full.GW.SmoothOrientGeometryLocalStages

/-!
# XT3_GW_REG_SMOOTH_ORIENT_SIGN_GEOMETRY_LOCAL_ANCHOR 三阶段平铺拆分契约

将 `LocalAnchoredStage`（Pardon B.13 局部连续 Fredholm 模型族、正合列与同点兼容锚点）平铺拆分为三张独立一级子卡：
1. `LocalBanachStage`（`BANACH`）：局部连续 Banach 空间、连续 Fredholm 线性化族 `(D_z, C_z)` 与固定阶垂直模型标识 `(P_z, R_z)`；
2. `LocalExactStage`（`EXACT`）：复/实正合列 `(H0, H1, ι, ψ, q_map, π, θ, r_base)` 与同点两张见证图之间的正合列兼容性 `ExactCompatible`；
3. `LocalFrameStage`（`FRAME`）：连续核标架族 `frame : Q m d ≃ₗ[ℝ] operatorKernel (D z)` 及基底/系数/垂直核相容恒等式。
-/

noncomputable section
open scoped Topology
open Filter Set
open ImplicitAtlas.Full ImplicitAtlas.Full.GW ImplicitAtlas.Full.GW.Vertical
open ImplicitAtlas.Full.GW.AtlasRegularityStages
open ImplicitAtlas.Full.GW.SmoothOrient ImplicitAtlas.Full.GW.SmoothOrient.IndexFrame
open ImplicitAtlas.Full.GW.SmoothOrient.IndexFrame.GeometryStages
open ImplicitAtlas.Full.GW.SmoothOrient.IndexFrame.GeometryLocalStages
open ImplicitAtlas.Full.EL
open ImplicitAtlas.Impl.Full.XP.Completion.FredholmAnalysis.HoferLocal.PathIndependence.GaugeSign

namespace ImplicitAtlas.Full.GW.SmoothOrient.IndexFrame.GeometryLocalAnchorStages
set_option maxHeartbeats 1200000

section LocalData
variable {g n m : ℕ} {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V]
  {X : Type} [TopologicalSpace X] [ChartedSpace V X] {W : ClosedSymplectic V X}
  {atlas : ThickeningAtlas} {J : TameJ W} {β : H₂ X}
  {ι : Type} [Fintype ι] {α : ι → ThickeningDatum g n atlas J}
  [TopologicalSpace ↥(locus J β α)]

/-- 见证图 `(e, x)` 附近的局部连续 Banach 空间与 Fredholm 线性化族（含固定阶垂直模型标识）。 -/
structure LocalBanachFamily (e : ChartOf J β α m) (x : ↥(locus J β α)) where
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
  C : ↥(locus J β α) → (E →L[ℝ] H)
  contD : ContinuousOn D U
  contC : ContinuousOn C U
  hD : ∀ z, fredholmCondition (D z)
  onto : ∀ z, Function.Surjective (D z)
  hC_fred : ∀ z, fredholmCondition (C z)
  linear : ∀ z w, C z (I.J w) = K.J (C z w)
  compact : ∀ z, IsCompactOperator (C z - D z)
  hC : ∀ z, z ∈ U → ∀ w, (2 : ℝ) • C z w = D z w - K.J (D z (I.J w))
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

attribute [instance] LocalBanachFamily.nE LocalBanachFamily.sE LocalBanachFamily.cE
  LocalBanachFamily.nH LocalBanachFamily.sH LocalBanachFamily.cH

/-- 局部 Banach 族上各点的复/实正合列数据。 -/
structure LocalExactData (e : ChartOf J β α m) (x : ↥(locus J β α))
    (BF : LocalBanachFamily e x) where
  H0 : ↥(locus J β α) → Type
  H1 : ↥(locus J β α) → Type
  [addH0 : ∀ z, AddCommGroup (H0 z)]
  [modH0 : ∀ z, Module ℂ (H0 z)]
  [addH1 : ∀ z, AddCommGroup (H1 z)]
  [modH1 : ∀ z, Module ℂ (H1 z)]
  ι : ∀ z, H0 z →ₗ[ℂ] Marks
  hι : ∀ z ∈ BF.U, Function.Injective (ι z)
  ψ : ∀ z, Marks →ₗ[ℂ] Base g n
  h_exM : ∀ z ∈ BF.U, LinearMap.ker (ψ z) = LinearMap.range (ι z)
  q_map : ∀ z, Base g n →ₗ[ℂ] H1 z
  hq : ∀ z ∈ BF.U, Function.Surjective (q_map z)
  h_exB : ∀ z ∈ BF.U, LinearMap.ker (q_map z) = LinearMap.range (ψ z)
  π : ∀ z, LinearMap.ker (fderiv ℝ (BF.b z).F (BF.b z).center).toLinearMap →ₗ[ℝ] Par m
  θ : ∀ z, LinearMap.ker (fderiv ℝ (BF.b z).F (BF.b z).center).toLinearMap →ₗ[ℝ] Marks
  r_base : ∀ z, Par m →ₗ[ℝ] Base g n
  h_rel : ∀ z ∈ BF.U, ∀ w, r_base z (π z w) + ψ z (θ z w) = 0

/-- 同点 `z` 上两套局部正合列数据沿转移导数 `L` 的兼容性。 -/
def ExactCompatible {e₁ e₂ : ChartOf J β α m} {x₁ x₂ : ↥(locus J β α)}
    (BF₂ : LocalBanachFamily e₂ x₂) (BF₁ : LocalBanachFamily e₁ x₁)
    (ex₂ : LocalExactData e₂ x₂ BF₂) (ex₁ : LocalExactData e₁ x₁ BF₁)
    (z : ↥(locus J β α)) (L : Par m ≃ₗ[ℝ] Par m) : Prop :=
  letI := ex₁.addH0 z
  letI := ex₁.modH0 z
  letI := ex₁.addH1 z
  letI := ex₁.modH1 z
  letI := ex₂.addH0 z
  letI := ex₂.modH0 z
  letI := ex₂.addH1 z
  letI := ex₂.modH1 z
  ∃ (e0 : ex₁.H0 z ≃ₗ[ℂ] ex₂.H0 z) (e1 : ex₂.H1 z ≃ₗ[ℂ] ex₁.H1 z)
    (iso : ThickenedMap.Iso (BF₂.r z).val (BF₁.r z).val),
    (∀ u : Par m, e1 (ex₂.q_map z (ex₂.r_base z (L u))) = ex₁.q_map z (ex₁.r_base z u)) ∧
    ∀ (w₂ : LinearMap.ker (fderiv ℝ (BF₂.b z).F (BF₂.b z).center).toLinearMap)
      (w₁ : LinearMap.ker (fderiv ℝ (BF₁.b z).F (BF₁.b z).center).toLinearMap),
      (∀ c, (BF₁.N z).ξ w₁.1.1 (iso.hom.hom c) = (BF₂.N z).ξ w₂.1.1 c) →
      (BF₁.N z).coeff w₁.1.2 = (BF₂.N z).coeff w₂.1.2 →
      ex₂.π z w₂ = L (ex₁.π z w₁) ∧
        (ex₁.π z w₁ = 0 → ∃ h : ex₁.H0 z,
          ex₂.θ z w₂ = ex₂.ι z (e0 h) ∧ ex₁.θ z w₁ = ex₁.ι z h)

/-- 局部 Banach 族与正合列数据上的连续核标架族。 -/
structure LocalFrameData (e : ChartOf J β α m) (x : ↥(locus J β α))
    (BF : LocalBanachFamily e x)
    (coeffBasis : Par (Module.finrank ℝ (Coeff α)) ≃ₗ[ℝ] Coeff α)
    (ex : LocalExactData e x BF) where
  frame : ∀ z, Q m (Module.finrank ℝ (Coeff α)) ≃ₗ[ℝ] operatorKernel (BF.D z)
  contFrame : ∀ q, ContinuousOn (fun z => (frame z q).val) BF.U
  hFrame00 : ∀ z ∈ BF.U, ∀ t : Par (Module.finrank ℝ (Coeff α)),
    (frame z (0, 0, t)).val = BF.P z (0, 0, 0, (BF.N z).coeff.symm (coeffBasis t))
  hFrameExtra : ∀ z ∈ BF.U, ∀ q : Q m (Module.finrank ℝ (Coeff α)),
    ((BF.P z).symm (frame z q).val).2.2.2 = (BF.N z).coeff.symm (coeffBasis q.2.2)
  hFrameBase : ∀ z ∈ BF.U, ∀ (u : Par m) (p : Marks) (t : Par (Module.finrank ℝ (Coeff α))),
    ((BF.P z).symm (frame z (u, p, t)).val).1 = ex.r_base z u + ex.ψ z p
  hFrameKer : ∀ z ∈ BF.U,
    ∀ w : LinearMap.ker (fderiv ℝ (BF.b z).F (BF.b z).center).toLinearMap,
      (frame z (ex.π z w, ex.θ z w, 0)).val = BF.P z (0, w.1.1, w.1.2, 0)

end LocalData

/-- 子卡 1 目标（`BANACH`）：局部连续 Banach 空间与 Fredholm 线性化族构造。 -/
def LocalBanachStage : Prop :=
  FixedModelStage → ThreeMarkTrivStage →
  Statement (fun data β D =>
    AtRegular data β D (fun A m τR => letI := τR
      ∀ (e : ChartOf _ β (FinFam data A) m) (x : ↥(locus _ β (FinFam data A))),
        SmoothAt e x → Nonempty (LocalBanachFamily e x)))

/-- 子卡 2 目标（`EXACT`）：局部复/实正合列及同点两张见证图之间的兼容性。 -/
def LocalExactStage : Prop :=
  FixedModelStage → ThreeMarkTrivStage →
  Statement (fun data β D =>
    AtRegular data β D (fun A m τR => letI := τR
      (∀ (e f : ChartOf _ β (FinFam data A) m) z, SmoothAt e z → SmoothAt f z →
        TransitionPoint e f z) →
      (∀ (e : ChartOf _ β (FinFam data A) m) (x : ↥(locus _ β (FinFam data A)))
          (BF : LocalBanachFamily e x),
        SmoothAt e x → Nonempty (LocalExactData e x BF)) ∧
      ∀ (e₁ e₂ : ChartOf _ β (FinFam data A) m)
        (x₁ x₂ : ↥(locus _ β (FinFam data A)))
        (BF₁ : LocalBanachFamily e₁ x₁) (BF₂ : LocalBanachFamily e₂ x₂)
        (ex₁ : LocalExactData e₁ x₁ BF₁) (ex₂ : LocalExactData e₂ x₂ BF₂)
        (z : ↥(locus _ β (FinFam data A))) (L : Par m ≃ₗ[ℝ] Par m),
        SmoothAt e₁ x₁ → SmoothAt e₂ x₂ →
        z ∈ BF₁.U → z ∈ BF₂.U → SmoothAt e₁ z → SmoothAt e₂ z →
        Between e₁ e₂ z L →
        ExactCompatible BF₂ BF₁ ex₂ ex₁ z L))

/-- 子卡 3 目标（`FRAME`）：局部连续核标架族构造。 -/
def LocalFrameStage : Prop :=
  FixedModelStage → ThreeMarkTrivStage →
  Statement (fun data β D =>
    AtRegular data β D (fun A m τR => letI := τR
      ∀ (e : ChartOf _ β (FinFam data A) m) (x : ↥(locus _ β (FinFam data A)))
        (BF : LocalBanachFamily e x)
        (coeffBasis : Par (Module.finrank ℝ (Coeff (FinFam data A))) ≃ₗ[ℝ]
          Coeff (FinFam data A))
        (ex : LocalExactData e x BF),
        SmoothAt e x → Nonempty (LocalFrameData e x BF coeffBasis ex)))

end ImplicitAtlas.Full.GW.SmoothOrient.IndexFrame.GeometryLocalAnchorStages
end
