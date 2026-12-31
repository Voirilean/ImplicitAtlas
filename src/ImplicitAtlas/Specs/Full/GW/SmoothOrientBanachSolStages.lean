import ImplicitAtlas.Specs.Full.GW.SmoothOrientBanachStages

/-!
# XT3_GW_REG_SMOOTH_ORIENT_CHART_BANACH_SOL 三阶段平铺拆分契约

将 `BanachSlicePreExists` 平铺拆分为三张独立子卡：
1. `SmoothBanachCoreExists`（`CORE`）：构造具体的 Banach 切片核心数据 `SmoothBanachCore`；
2. `SmoothBanachFredholm`（`FRED`）：证明 `fderiv ℝ c.F 0` 满射且核有限维；
3. `SmoothBanachReadout`（`READOUT`）：由 `SmoothBanachCore` 与 Fredholm 条件组装 `BanachSlicePre`。
-/

noncomputable section
open scoped Manifold ContDiff
open ImplicitAtlas.Full ImplicitAtlas.Full.GW ImplicitAtlas.Full.GW.Vertical
open ImplicitAtlas.Full.DM
open ImplicitAtlas.Full.GW.AtlasRegularityStages
open ImplicitAtlas.Full.GW.SmoothOrient
open ImplicitAtlas.Full.GW.SmoothOrient.ChartStages
open ImplicitAtlas.Full.GW.SmoothOrient.BanachStages
open Set Topology Filter

namespace ImplicitAtlas.Full.GW.SmoothOrient.BanachSolStages

/-- 光滑正则点处的具体 Banach 切片核心数据（不含 Fredholm 结论与最终 `readout` 组装）。 -/
structure SmoothBanachCore {g n : ℕ} {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V]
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
  B : Set (BaseModel g (n + S.stab.ℓ) × M.U × M.E)
  isOpen_B : IsOpen B
  zero_mem_B : (0 : BaseModel g (n + S.stab.ℓ) × M.U × M.E) ∈ B
  F : (BaseModel g (n + S.stab.ℓ) × M.U × M.E) → M.Y × (Fin S.stab.ℓ → Fin 2 → ℝ)
  F_zero : F 0 = 0
  contDiffOn_F : ContDiffOn ℝ 1 F B
  F_vert_pde : ∀ (u : M.U) (e : M.E),
    (fderiv ℝ F 0 (0, u, e)).1 = fderiv ℝ ch.F ch.center (u, e)
  F_vert_inc_indep : ∀ (u : M.U) (e : M.E),
    (fderiv ℝ F 0 (0, u, e)).2 = (fderiv ℝ F 0 (0, u, 0)).2
  F_vert_inc_ker : ∀ (u : M.U),
    (fderiv ℝ F 0 (0, u, 0)).2 = 0 ↔
      ∀ i, M.ξ u (S.stab.y i) ∈ S.stab.D.tangent (a.val.u (S.stab.y i))
  F_vert_inc_surj :
    Function.Surjective (fun u : M.U => (fderiv ℝ F 0 (0, u, 0)).2)
  b : (BaseModel g (n + S.stab.ℓ) × M.U × M.E) → S.P.B
  κ : (BaseModel g (n + S.stab.ℓ) × M.U × M.E) → Coeff α
  U : (BaseModel g (n + S.stab.ℓ) × M.U × M.E) × S.P.T → X
  contMDiffOn_b : ContMDiffOn
    𝓘(ℝ, BaseModel g (n + S.stab.ℓ) × M.U × M.E)
    𝓘(ℝ, BaseModel g (n + S.stab.ℓ)) 1 b B
  contDiffOn_κ : ∀ φ : Coeff α →ₗ[ℝ] ℝ, ContDiffOn ℝ 1 (fun w => φ (κ w)) B
  smooth_zero : ∃ (r : StableThickened J β α)
      (h : MarkedCurve.Iso r.val.domain (dropAux (S.P.obj (b 0)).val)),
      r.classOf = x.val ∧ r.val.domain.curve.nodes = ∅ ∧
      TransverseToDivisor S.stab.D r.val.domain r.val.u ∧ r.val.param = κ 0 ∧
      ∀ c, r.val.u c = U (0, (S.P.realise (b 0) (h.hom c)).val)
  mark_zero : ∀ j : Fin S.stab.ℓ,
    U (0, S.P.F.mark (Fin.natAdd n j) (b 0)) ∈ S.stab.D.interior
  extends_on : ∀ w ∈ B, ∀ q : S.P.T, S.P.F.proj q = b w →
    ∃ (N : Set ((BaseModel g (n + S.stab.ℓ) × M.U × M.E) × S.P.T))
      (G : (BaseModel g (n + S.stab.ℓ) × M.U × M.E) × S.P.T → X),
      (w, q) ∈ N ∧ BanachExtends (V := V) S.P B b U G N
  deriv_inj_zero : ∀ δ : BaseModel g (n + S.stab.ℓ) × M.U × M.E,
    fderiv ℝ F 0 δ = 0 →
    mfderiv 𝓘(ℝ, BaseModel g (n + S.stab.ℓ) × M.U × M.E)
      𝓘(ℝ, BaseModel g (n + S.stab.ℓ)) b 0 δ = 0 →
    (∀ φ : Coeff α →ₗ[ℝ] ℝ, fderiv ℝ (fun w => φ (κ w)) 0 δ = 0) →
    (∀ q : S.P.T, S.P.F.proj q = b 0 →
      ∀ (N : Set ((BaseModel g (n + S.stab.ℓ) × M.U × M.E) × S.P.T))
        (G : (BaseModel g (n + S.stab.ℓ) × M.U × M.E) × S.P.T → X),
        (0, q) ∈ N →
        BanachExtends (V := V) S.P B b U G N →
        mfderiv (𝓘(ℝ, BaseModel g (n + S.stab.ℓ) × M.U × M.E).prod
          𝓘(ℝ, TotalModel g (n + S.stab.ℓ))) 𝓘(ℝ, V) G (0, q)
          ((δ, 0) : (BaseModel g (n + S.stab.ℓ) × M.U × M.E) × TotalModel g (n + S.stab.ℓ)) = 0) →
    δ = 0
  toTuple : (BaseModel g (n + S.stab.ℓ) × M.U × M.E) → AN.GWTuple S.input
  toTuple_zero : toTuple 0 = S.center
  toTuple_base : ∀ w ∈ B, (toTuple w).base = b w
  toTuple_param : ∀ w ∈ B, S.coeff (toTuple w).param = κ w
  toTuple_map : ∀ w ∈ B, ∀ z, (toTuple w).map z = U (w, z.val)
  toTuple_moduli_iff : ∀ w ∈ B, (toTuple w).IsModuliPoint S.input ↔ F w = 0
  toTuple_continuousOn : ContinuousOn toTuple {w ∈ B | F w = 0}
  toTuple_injOn : Set.InjOn toTuple {w ∈ B | F w = 0}
  toTuple_nhds : ∀ (h₀ : S.center.IsModuliPoint S.input)
      (W : Set (BaseModel g (n + S.stab.ℓ) × M.U × M.E)),
      W ∈ 𝓝 (0 : BaseModel g (n + S.stab.ℓ) × M.U × M.E) →
      {t : S.Solutions | ∃ w ∈ W ∩ {w ∈ B | F w = 0}, toTuple w = t.val} ∈
        𝓝 (⟨S.center, h₀⟩ : S.Solutions)

section Items
variable {g n : ℕ} {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V]
  {X : Type} [TopologicalSpace X] [ChartedSpace V X] {W : ClosedSymplectic V X}
  {atlas : ThickeningAtlas} {J : TameJ W}
  {Idx : Type} [DecidableEq Idx] (data : Idx → ThickeningDatum g n atlas J)
  (β : H₂ X) (D : GraphMetrics X)

def SmoothBanachCoreExistsAt : Prop :=
  AtRegular data β D (fun A _ τR => letI := τR
    ∀ x : ↥(locus J β (FinFam data A)), x ∈ smoothPart J β (FinFam data A) →
      Nonempty (SmoothBanachCore x))

def SmoothBanachFredholmAt : Prop :=
  AtRegular data β D (fun A _ τR => letI := τR
    ∀ x : ↥(locus J β (FinFam data A)), x ∈ smoothPart J β (FinFam data A) →
      ∀ c : SmoothBanachCore x,
        Function.Surjective (fderiv ℝ c.F 0) ∧
          FiniteDimensional ℝ (LinearMap.ker (fderiv ℝ c.F 0)))

def SmoothBanachReadoutAt : Prop :=
  AtRegular data β D (fun A _ τR => letI := τR
    ∀ x : ↥(locus J β (FinFam data A)), x ∈ smoothPart J β (FinFam data A) →
      ∀ c : SmoothBanachCore x,
        Function.Surjective (fderiv ℝ c.F 0) →
        FiniteDimensional ℝ (LinearMap.ker (fderiv ℝ c.F 0)) →
        Nonempty (BanachSlicePre x))

end Items

/-- 子卡 1 目标（`CORE`）：构造光滑正则点处的 `SmoothBanachCore`。 -/
def SmoothBanachCoreExists : Prop :=
  Statement (fun data β D => SmoothBanachCoreExistsAt data β D)

/-- 子卡 2 目标（`FRED`）：证明 `SmoothBanachCore` 的线性化满射且核有限维。 -/
def SmoothBanachFredholm : Prop :=
  Statement (fun data β D => SmoothBanachFredholmAt data β D)

/-- 子卡 3 目标（`READOUT`）：由 `SmoothBanachCore` 与 Fredholm 条件组装 `BanachSlicePre`。 -/
def SmoothBanachReadout : Prop :=
  Statement (fun data β D => SmoothBanachReadoutAt data β D)

end ImplicitAtlas.Full.GW.SmoothOrient.BanachSolStages
end
