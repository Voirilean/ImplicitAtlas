import ImplicitAtlas.Specs.Full.GW.SmoothOrientBanachSolStages

/-!
# XT3_GW_REG_SMOOTH_ORIENT_CHART_BANACH_SOL_CORE 三阶段平铺拆分契约

将 `SmoothBanachCoreExists` 平铺拆分为三张独立子卡：
1. `SmoothBanachCoreTriv`（`CORE_TRIV`）：构造局部基图 `b₀` 与中心纤维附近的光滑纤维投影 `π_N`；
2. `SmoothBanachCoreOp`（`CORE_OP`）：基于 `SmoothFibreTriv` 构造 `C¹` 切片算子 `F`、光滑族 `(b, κ, U)` 与连续单射解映射 `toTuple`；
3. `SmoothBanachCoreNhds`（`CORE_NHDS`）：证明 `toTuple` 在原点处的局部邻域性质 `toTuple_nhds`。
-/

noncomputable section
open scoped Manifold ContDiff
open ImplicitAtlas.Full ImplicitAtlas.Full.GW ImplicitAtlas.Full.GW.Vertical
open ImplicitAtlas.Full.DM
open ImplicitAtlas.Full.GW.AtlasRegularityStages
open ImplicitAtlas.Full.GW.SmoothOrient
open ImplicitAtlas.Full.GW.SmoothOrient.ChartStages
open ImplicitAtlas.Full.GW.SmoothOrient.BanachStages
open ImplicitAtlas.Full.GW.SmoothOrient.BanachSolStages
open Set Topology Filter

namespace ImplicitAtlas.Full.GW.SmoothOrient.BanachCoreStages

/-- 从 `localModel`、`smoothPart` 与 `atlas.Holomorphic` 提取的光滑正则点基础切片数据。 -/
structure SmoothSliceSetup {g n : ℕ} {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V]
    {X : Type} [TopologicalSpace X] [ChartedSpace V X] {W : ClosedSymplectic V X}
    {atlas : ThickeningAtlas} {J : TameJ W} {β : H₂ X}
    {ι : Type} [Fintype ι] {α : ι → ThickeningDatum g n atlas J}
    [τR : TopologicalSpace ↥(locus J β α)]
    (x : ↥(locus J β α)) where
  τ : TopologicalSpace (ThickenedMapSpace J β α)
  τ_sub : τR = @instTopologicalSpaceSubtype _ (· ∈ locus J β α) τ
  locus_nhds : locus J β α ∈ @nhds _ τ x.val
  a : StableThickened J β α
  a_class : a.classOf = x.val
  a_smooth : a.val.domain.curve.nodes = ∅
  S : Slice a.val
  S_assembled : S.Assembled
  S_regular : S.RegularWith ⊤
  S_comp : S.Comparison τ x.val
  hol_P : CurvePatchHolomorphic S.P
  k : ℕ
  p : ℝ
  M : Model a.val k p
  ch : Chart M
  moving : S.Moving ch
  vert_surj : Function.Surjective (fun v : {w : M.U × M.E // ∀ i,
    M.ξ w.1 (S.stab.y i) ∈ S.stab.D.tangent (a.val.u (S.stab.y i))} =>
      fderiv ℝ ch.F ch.center v.val)

/-- 中心纤维附近的局部基图与光滑纤维投影（保持后 `ℓ` 个辅助标记点）。 -/
structure SmoothFibreTriv {g n : ℕ} {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V]
    {X : Type} [TopologicalSpace X] [ChartedSpace V X] {W : ClosedSymplectic V X}
    {atlas : ThickeningAtlas} {J : TameJ W} {β : H₂ X}
    {ι : Type} [Fintype ι] {α : ι → ThickeningDatum g n atlas J}
    [τR : TopologicalSpace ↥(locus J β α)]
    {x : ↥(locus J β α)} (setup : SmoothSliceSetup x) where
  Ω_B : Set (BaseModel g (n + setup.S.stab.ℓ))
  isOpen_Ω_B : IsOpen Ω_B
  zero_mem_Ω_B : (0 : BaseModel g (n + setup.S.stab.ℓ)) ∈ Ω_B
  b₀ : BaseModel g (n + setup.S.stab.ℓ) → setup.S.P.B
  b₀_zero : b₀ 0 = setup.S.s
  contMDiffOn_b₀ : ContMDiffOn
    𝓘(ℝ, BaseModel g (n + setup.S.stab.ℓ))
    𝓘(ℝ, BaseModel g (n + setup.S.stab.ℓ)) 1 b₀ Ω_B
  mfderiv_b₀_inj : Function.Injective
    (mfderiv 𝓘(ℝ, BaseModel g (n + setup.S.stab.ℓ))
      𝓘(ℝ, BaseModel g (n + setup.S.stab.ℓ)) b₀ 0)
  W_T : Set setup.S.P.T
  isOpen_W_T : IsOpen W_T
  fibre_sub_W_T : ∀ t ∈ Ω_B, ∀ q : setup.S.P.T, setup.S.P.F.proj q = b₀ t → q ∈ W_T
  π_N : setup.S.P.T → setup.a.val.domain.curve.N
  contMDiffOn_π_N : ContMDiffOn 𝓘(ℝ, TotalModel g (n + setup.S.stab.ℓ)) 𝓘(ℝ, ℂ) 1 π_N W_T
  π_N_central : ∀ c : setup.a.val.domain.curve.C,
    setup.a.val.domain.curve.ν (π_N (setup.S.P.realise setup.S.s (setup.S.iso.hom c)).val) = c
  π_N_mark : ∀ t ∈ Ω_B, ∀ j : Fin setup.S.stab.ℓ,
    setup.a.val.domain.curve.ν (π_N (setup.S.P.F.mark (Fin.natAdd n j) (b₀ t))) =
      setup.S.stab.y j
  /-- 投影在 `W_T` 上光滑，不只是 `C¹`；局部 PDE 算子要对 `π_N` 的导数再求导。 -/
  smooth_π_N : ContMDiffOn 𝓘(ℝ, TotalModel g (n + setup.S.stab.ℓ)) 𝓘(ℝ, ℂ) ∞ π_N W_T

/-- 不含 `toTuple_nhds` 的 Banach 切片核心算子与解映射数据。 -/
structure SmoothBanachOperator {g n : ℕ} {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V]
    {X : Type} [TopologicalSpace X] [ChartedSpace V X] {W : ClosedSymplectic V X}
    {atlas : ThickeningAtlas} {J : TameJ W} {β : H₂ X}
    {ι : Type} [Fintype ι] {α : ι → ThickeningDatum g n atlas J}
    [τR : TopologicalSpace ↥(locus J β α)]
    {x : ↥(locus J β α)} (setup : SmoothSliceSetup x)
    (triv : SmoothFibreTriv setup) where
  B : Set (BaseModel g (n + setup.S.stab.ℓ) × setup.M.U × setup.M.E)
  isOpen_B : IsOpen B
  zero_mem_B : (0 : BaseModel g (n + setup.S.stab.ℓ) × setup.M.U × setup.M.E) ∈ B
  F : (BaseModel g (n + setup.S.stab.ℓ) × setup.M.U × setup.M.E) →
    setup.M.Y × (Fin setup.S.stab.ℓ → Fin 2 → ℝ)
  F_zero : F 0 = 0
  contDiffOn_F : ContDiffOn ℝ 1 F B
  F_vert_pde : ∀ (u : setup.M.U) (e : setup.M.E),
    (fderiv ℝ F 0 (0, u, e)).1 = fderiv ℝ setup.ch.F setup.ch.center (u, e)
  F_vert_inc_indep : ∀ (u : setup.M.U) (e : setup.M.E),
    (fderiv ℝ F 0 (0, u, e)).2 = (fderiv ℝ F 0 (0, u, 0)).2
  F_vert_inc_ker : ∀ (u : setup.M.U),
    (fderiv ℝ F 0 (0, u, 0)).2 = 0 ↔
      ∀ i, setup.M.ξ u (setup.S.stab.y i) ∈
        setup.S.stab.D.tangent (setup.a.val.u (setup.S.stab.y i))
  F_vert_inc_surj :
    Function.Surjective (fun u : setup.M.U => (fderiv ℝ F 0 (0, u, 0)).2)
  b : (BaseModel g (n + setup.S.stab.ℓ) × setup.M.U × setup.M.E) → setup.S.P.B
  κ : (BaseModel g (n + setup.S.stab.ℓ) × setup.M.U × setup.M.E) → Coeff α
  U : (BaseModel g (n + setup.S.stab.ℓ) × setup.M.U × setup.M.E) × setup.S.P.T → X
  contMDiffOn_b : ContMDiffOn
    𝓘(ℝ, BaseModel g (n + setup.S.stab.ℓ) × setup.M.U × setup.M.E)
    𝓘(ℝ, BaseModel g (n + setup.S.stab.ℓ)) 1 b B
  contDiffOn_κ : ∀ φ : Coeff α →ₗ[ℝ] ℝ, ContDiffOn ℝ 1 (fun w => φ (κ w)) B
  smooth_zero : ∃ (r : StableThickened J β α)
      (h : MarkedCurve.Iso r.val.domain (dropAux (setup.S.P.obj (b 0)).val)),
      r.classOf = x.val ∧ r.val.domain.curve.nodes = ∅ ∧
      TransverseToDivisor setup.S.stab.D r.val.domain r.val.u ∧ r.val.param = κ 0 ∧
      ∀ c, r.val.u c = U (0, (setup.S.P.realise (b 0) (h.hom c)).val)
  mark_zero : ∀ j : Fin setup.S.stab.ℓ,
    U (0, setup.S.P.F.mark (Fin.natAdd n j) (b 0)) ∈ setup.S.stab.D.interior
  extends_on : ∀ w ∈ B, ∀ q : setup.S.P.T, setup.S.P.F.proj q = b w →
    ∃ (N : Set ((BaseModel g (n + setup.S.stab.ℓ) × setup.M.U × setup.M.E) × setup.S.P.T))
      (G : (BaseModel g (n + setup.S.stab.ℓ) × setup.M.U × setup.M.E) × setup.S.P.T → X),
      (w, q) ∈ N ∧ BanachExtends (V := V) setup.S.P B b U G N
  deriv_inj_zero : ∀ δ : BaseModel g (n + setup.S.stab.ℓ) × setup.M.U × setup.M.E,
    fderiv ℝ F 0 δ = 0 →
    mfderiv 𝓘(ℝ, BaseModel g (n + setup.S.stab.ℓ) × setup.M.U × setup.M.E)
      𝓘(ℝ, BaseModel g (n + setup.S.stab.ℓ)) b 0 δ = 0 →
    (∀ φ : Coeff α →ₗ[ℝ] ℝ, fderiv ℝ (fun w => φ (κ w)) 0 δ = 0) →
    (∀ q : setup.S.P.T, setup.S.P.F.proj q = b 0 →
      ∀ (N : Set ((BaseModel g (n + setup.S.stab.ℓ) × setup.M.U × setup.M.E) × setup.S.P.T))
        (G : (BaseModel g (n + setup.S.stab.ℓ) × setup.M.U × setup.M.E) × setup.S.P.T → X),
        (0, q) ∈ N →
        BanachExtends (V := V) setup.S.P B b U G N →
        mfderiv (𝓘(ℝ, BaseModel g (n + setup.S.stab.ℓ) × setup.M.U × setup.M.E).prod
          𝓘(ℝ, TotalModel g (n + setup.S.stab.ℓ))) 𝓘(ℝ, V) G (0, q)
          ((δ, 0) : (BaseModel g (n + setup.S.stab.ℓ) × setup.M.U × setup.M.E) ×
            TotalModel g (n + setup.S.stab.ℓ)) = 0) →
    δ = 0
  toTuple : (BaseModel g (n + setup.S.stab.ℓ) × setup.M.U × setup.M.E) →
    AN.GWTuple setup.S.input
  toTuple_zero : toTuple 0 = setup.S.center
  toTuple_base : ∀ w ∈ B, (toTuple w).base = b w
  toTuple_param : ∀ w ∈ B, setup.S.coeff (toTuple w).param = κ w
  toTuple_map : ∀ w ∈ B, ∀ z, (toTuple w).map z = U (w, z.val)
  toTuple_moduli_iff : ∀ w ∈ B, (toTuple w).IsModuliPoint setup.S.input ↔ F w = 0
  toTuple_continuousOn : ContinuousOn toTuple {w ∈ B | F w = 0}
  toTuple_injOn : Set.InjOn toTuple {w ∈ B | F w = 0}

section Items
variable {g n : ℕ} {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V]
  {X : Type} [TopologicalSpace X] [ChartedSpace V X] {W : ClosedSymplectic V X}
  {atlas : ThickeningAtlas} {J : TameJ W}
  {Idx : Type} [DecidableEq Idx] (data : Idx → ThickeningDatum g n atlas J)
  (β : H₂ X) (D : GraphMetrics X)

def SmoothBanachCoreTrivAt : Prop :=
  AtRegular data β D (fun A _ τR => letI := τR
    ∀ x : ↥(locus J β (FinFam data A)), x ∈ smoothPart J β (FinFam data A) →
      ∀ setup : SmoothSliceSetup x, Nonempty (SmoothFibreTriv setup))

def SmoothBanachCoreOpAt : Prop :=
  AtRegular data β D (fun A _ τR => letI := τR
    ∀ x : ↥(locus J β (FinFam data A)), x ∈ smoothPart J β (FinFam data A) →
      ∀ (setup : SmoothSliceSetup x) (triv : SmoothFibreTriv setup),
        Nonempty (SmoothBanachOperator setup triv))

def SmoothBanachCoreNhdsAt : Prop :=
  AtRegular data β D (fun A _ τR => letI := τR
    ∀ x : ↥(locus J β (FinFam data A)), x ∈ smoothPart J β (FinFam data A) →
      ∀ (setup : SmoothSliceSetup x) (triv : SmoothFibreTriv setup)
        (op : SmoothBanachOperator setup triv),
        ∀ (h₀ : setup.S.center.IsModuliPoint setup.S.input)
          (W : Set (BaseModel g (n + setup.S.stab.ℓ) × setup.M.U × setup.M.E)),
          W ∈ 𝓝 (0 : BaseModel g (n + setup.S.stab.ℓ) × setup.M.U × setup.M.E) →
          {t : setup.S.Solutions | ∃ w ∈ W ∩ {w ∈ op.B | op.F w = 0}, op.toTuple w = t.val} ∈
            𝓝 (⟨setup.S.center, h₀⟩ : setup.S.Solutions))

end Items

/-- 子卡 1 目标（`CORE_TRIV`）：构造中心纤维附近的局部基图与光滑纤维投影。 -/
def SmoothBanachCoreTriv : Prop :=
  Statement (fun data β D => SmoothBanachCoreTrivAt data β D)

/-- 子卡 2 目标（`CORE_OP`）：构造 `C¹` 切片算子与连续单射解映射。 -/
def SmoothBanachCoreOp : Prop :=
  Statement (fun data β D => SmoothBanachCoreOpAt data β D)

/-- 子卡 3 目标（`CORE_NHDS`）：证明解映射在中心点处的局部邻域性质 `toTuple_nhds`。 -/
def SmoothBanachCoreNhds : Prop :=
  Statement (fun data β D => SmoothBanachCoreNhdsAt data β D)

end ImplicitAtlas.Full.GW.SmoothOrient.BanachCoreStages
end
