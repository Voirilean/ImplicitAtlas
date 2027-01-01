import ImplicitAtlas.Specs.Full.GW.SmoothOrientBanachCoreStages

/-!
# XT3_GW_REG_SMOOTH_ORIENT_CHART_BANACH_SOL_CORE_OP 三阶段平铺拆分契约

将 `SmoothBanachCoreOp` 平铺拆分为三张独立的一级子卡：
1. `SmoothBanachCoreOpGeom`（`OP_GEOM`）：构造光滑几何族 `(B_geom, b, κ, U)` 与余维二关联算子 `F_inc`；
2. `SmoothBanachCoreOpPde`（`OP_PDE`）：在 `SmoothBanachOpGeom` 之上构造 `C¹` 局部 PDE 算子 `F_pde`；
3. `SmoothBanachCoreOpTuple`（`OP_TUPLE`）：在 `SmoothBanachOpGeom` 与 `SmoothBanachOpPde` 之上构造连续单射解映射 `toTuple`。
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
open ImplicitAtlas.Full.GW.SmoothOrient.BanachCoreStages
open Set Topology Filter

namespace ImplicitAtlas.Full.GW.SmoothOrient.BanachCoreOpStages

/-- 阶段 1：几何族 `(B_geom, b, κ, U)` 与余维二关联算子 `F_inc`。 -/
structure SmoothBanachOpGeom {g n : ℕ} {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V]
    {X : Type} [TopologicalSpace X] [ChartedSpace V X] {W : ClosedSymplectic V X}
    {atlas : ThickeningAtlas} {J : TameJ W} {β : H₂ X}
    {ι : Type} [Fintype ι] {α : ι → ThickeningDatum g n atlas J}
    [τR : TopologicalSpace ↥(locus J β α)]
    {x : ↥(locus J β α)} (setup : SmoothSliceSetup x)
    (triv : SmoothFibreTriv setup) where
  B_geom : Set (BaseModel g (n + setup.S.stab.ℓ) × setup.M.U × setup.M.E)
  isOpen_B_geom : IsOpen B_geom
  zero_mem_B_geom : (0 : BaseModel g (n + setup.S.stab.ℓ) × setup.M.U × setup.M.E) ∈ B_geom
  b : (BaseModel g (n + setup.S.stab.ℓ) × setup.M.U × setup.M.E) → setup.S.P.B
  κ : (BaseModel g (n + setup.S.stab.ℓ) × setup.M.U × setup.M.E) → Coeff α
  U : (BaseModel g (n + setup.S.stab.ℓ) × setup.M.U × setup.M.E) × setup.S.P.T → X
  b_def : ∀ w, b w = triv.b₀ w.1
  κ_def : ∀ w, κ w = setup.M.coeff (setup.M.coeff.symm setup.a.val.param + w.2.2)
  U_def : ∀ w q, U (w, q) =
    vary setup.ch.toCoordinates w.2.1 (setup.a.val.domain.curve.ν (triv.π_N q))
  contMDiffOn_b : ContMDiffOn
    𝓘(ℝ, BaseModel g (n + setup.S.stab.ℓ) × setup.M.U × setup.M.E)
    𝓘(ℝ, BaseModel g (n + setup.S.stab.ℓ)) 1 b B_geom
  contDiffOn_κ : ∀ φ : Coeff α →ₗ[ℝ] ℝ, ContDiffOn ℝ 1 (fun w => φ (κ w)) B_geom
  smooth_zero : ∃ (r : StableThickened J β α)
      (h : MarkedCurve.Iso r.val.domain (dropAux (setup.S.P.obj (b 0)).val)),
      r.classOf = x.val ∧ r.val.domain.curve.nodes = ∅ ∧
      TransverseToDivisor setup.S.stab.D r.val.domain r.val.u ∧ r.val.param = κ 0 ∧
      ∀ c, r.val.u c = U (0, (setup.S.P.realise (b 0) (h.hom c)).val)
  mark_zero : ∀ j : Fin setup.S.stab.ℓ,
    U (0, setup.S.P.F.mark (Fin.natAdd n j) (b 0)) ∈ setup.S.stab.D.interior
  extends_on : ∀ w ∈ B_geom, ∀ q : setup.S.P.T, setup.S.P.F.proj q = b w →
    ∃ (N : Set ((BaseModel g (n + setup.S.stab.ℓ) × setup.M.U × setup.M.E) × setup.S.P.T))
      (G : (BaseModel g (n + setup.S.stab.ℓ) × setup.M.U × setup.M.E) × setup.S.P.T → X),
      (w, q) ∈ N ∧ BanachExtends (V := V) setup.S.P B_geom b U G N
  deriv_inj_zero_geom : ∀ δ : BaseModel g (n + setup.S.stab.ℓ) × setup.M.U × setup.M.E,
    mfderiv 𝓘(ℝ, BaseModel g (n + setup.S.stab.ℓ) × setup.M.U × setup.M.E)
      𝓘(ℝ, BaseModel g (n + setup.S.stab.ℓ)) b 0 δ = 0 →
    (∀ φ : Coeff α →ₗ[ℝ] ℝ, fderiv ℝ (fun w => φ (κ w)) 0 δ = 0) →
    (∀ q : setup.S.P.T, setup.S.P.F.proj q = b 0 →
      ∀ (N : Set ((BaseModel g (n + setup.S.stab.ℓ) × setup.M.U × setup.M.E) × setup.S.P.T))
        (G : (BaseModel g (n + setup.S.stab.ℓ) × setup.M.U × setup.M.E) × setup.S.P.T → X),
        (0, q) ∈ N →
        BanachExtends (V := V) setup.S.P B_geom b U G N →
        mfderiv (𝓘(ℝ, BaseModel g (n + setup.S.stab.ℓ) × setup.M.U × setup.M.E).prod
          𝓘(ℝ, TotalModel g (n + setup.S.stab.ℓ))) 𝓘(ℝ, V) G (0, q)
          ((δ, 0) : (BaseModel g (n + setup.S.stab.ℓ) × setup.M.U × setup.M.E) ×
            TotalModel g (n + setup.S.stab.ℓ)) = 0) →
    δ = 0
  F_inc : (BaseModel g (n + setup.S.stab.ℓ) × setup.M.U × setup.M.E) →
    (Fin setup.S.stab.ℓ → Fin 2 → ℝ)
  F_inc_zero : F_inc 0 = 0
  contDiffOn_F_inc : ContDiffOn ℝ 1 F_inc B_geom
  F_inc_vert_indep : ∀ (u : setup.M.U) (e : setup.M.E),
    fderiv ℝ F_inc 0 (0, u, e) = fderiv ℝ F_inc 0 (0, u, 0)
  F_inc_vert_ker : ∀ (u : setup.M.U),
    fderiv ℝ F_inc 0 (0, u, 0) = 0 ↔
      ∀ i, setup.M.ξ u (setup.S.stab.y i) ∈
        setup.S.stab.D.tangent (setup.a.val.u (setup.S.stab.y i))
  F_inc_vert_surj :
    Function.Surjective (fun u : setup.M.U => fderiv ℝ F_inc 0 (0, u, 0))
  F_inc_eq_zero_iff : ∀ w ∈ B_geom,
    F_inc w = 0 ↔ ∀ j : Fin setup.S.stab.ℓ,
      U (w, setup.S.P.F.mark (Fin.natAdd n j) (b w)) ∈ setup.S.stab.D.interior

/-- 阶段 2：局部 `C¹` PDE 算子 `F_pde`。 -/
structure SmoothBanachOpPde {g n : ℕ} {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V]
    {X : Type} [TopologicalSpace X] [ChartedSpace V X] {W : ClosedSymplectic V X}
    {atlas : ThickeningAtlas} {J : TameJ W} {β : H₂ X}
    {ι : Type} [Fintype ι] {α : ι → ThickeningDatum g n atlas J}
    [τR : TopologicalSpace ↥(locus J β α)]
    {x : ↥(locus J β α)} (setup : SmoothSliceSetup x)
    (triv : SmoothFibreTriv setup)
    (geom : SmoothBanachOpGeom setup triv) where
  B_pde : Set (BaseModel g (n + setup.S.stab.ℓ) × setup.M.U × setup.M.E)
  isOpen_B_pde : IsOpen B_pde
  zero_mem_B_pde : (0 : BaseModel g (n + setup.S.stab.ℓ) × setup.M.U × setup.M.E) ∈ B_pde
  B_pde_sub : B_pde ⊆ geom.B_geom
  /-- 中心交点组附近的开集：`F_pde` 只刻画交点仍落在这里的元组。远处的交点组（例如同一除子的
  几个标号取到同一个交点）不受扰动项的局部公式控制。 -/
  N_pts : Set (Fin (∑ i, (α i).r) → setup.S.P.T)
  isOpen_N_pts : IsOpen N_pts
  center_mem_N_pts : (fun i => (setup.S.center.pts i).1) ∈ N_pts
  F_pde : (BaseModel g (n + setup.S.stab.ℓ) × setup.M.U × setup.M.E) → setup.M.Y
  F_pde_zero : F_pde 0 = 0
  contDiffOn_F_pde : ContDiffOn ℝ 1 F_pde B_pde
  F_pde_vert : ∀ (u : setup.M.U) (e : setup.M.E),
    fderiv ℝ F_pde 0 (0, u, e) = fderiv ℝ setup.ch.F setup.ch.center (u, e)
  F_pde_eq_zero_iff : ∀ w ∈ B_pde, ∀ (t : AN.GWTuple setup.S.input),
    t.base = geom.b w →
    setup.S.coeff t.param = geom.κ w →
    (∀ z, t.map z = geom.U (w, z.val)) →
    (fun i => (t.pts i).1) ∈ N_pts →
    ∀ (hx : ∀ i, (t.pts i).1 ∈ setup.S.input.family.smoothLocus
      𝓘(ℝ, BaseModel g (n + setup.S.stab.ℓ)) 𝓘(ℝ, TotalModel g (n + setup.S.stab.ℓ))),
    (∀ i, t.map (t.pts i) ∈ (setup.S.input.Dpt i).interior) →
    (∀ i, ∃ z, (setup.S.input.geometry.norm t.base).ν z = t.pts i ∧
      AN.IsTransverseAt 𝓘(ℝ, ℂ)
        (fun q => t.map ((setup.S.input.geometry.norm t.base).ν q)) z (setup.S.input.Dpt i)) →
    (F_pde w = 0 ↔ t.Equation setup.S.input hx)

/-- 阶段 3：连续单射解映射 `toTuple` 与模空间刻画。 -/
structure SmoothBanachOpTuple {g n : ℕ} {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V]
    {X : Type} [TopologicalSpace X] [ChartedSpace V X] {W : ClosedSymplectic V X}
    {atlas : ThickeningAtlas} {J : TameJ W} {β : H₂ X}
    {ι : Type} [Fintype ι] {α : ι → ThickeningDatum g n atlas J}
    [τR : TopologicalSpace ↥(locus J β α)]
    {x : ↥(locus J β α)} (setup : SmoothSliceSetup x)
    (triv : SmoothFibreTriv setup)
    (geom : SmoothBanachOpGeom setup triv)
    (pde : SmoothBanachOpPde setup triv geom) where
  B : Set (BaseModel g (n + setup.S.stab.ℓ) × setup.M.U × setup.M.E)
  isOpen_B : IsOpen B
  zero_mem_B : (0 : BaseModel g (n + setup.S.stab.ℓ) × setup.M.U × setup.M.E) ∈ B
  B_sub : B ⊆ pde.B_pde
  toTuple : (BaseModel g (n + setup.S.stab.ℓ) × setup.M.U × setup.M.E) →
    AN.GWTuple setup.S.input
  toTuple_zero : toTuple 0 = setup.S.center
  toTuple_base : ∀ w ∈ B, (toTuple w).base = geom.b w
  toTuple_param : ∀ w ∈ B, setup.S.coeff (toTuple w).param = geom.κ w
  toTuple_map : ∀ w ∈ B, ∀ z, (toTuple w).map z = geom.U (w, z.val)
  toTuple_moduli_iff : ∀ w ∈ B,
    (toTuple w).IsModuliPoint setup.S.input ↔ (pde.F_pde w, geom.F_inc w) = 0
  toTuple_continuousOn : ContinuousOn toTuple {w ∈ B | (pde.F_pde w, geom.F_inc w) = 0}
  toTuple_injOn : Set.InjOn toTuple {w ∈ B | (pde.F_pde w, geom.F_inc w) = 0}

section Items
variable {g n : ℕ} {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V]
  {X : Type} [TopologicalSpace X] [ChartedSpace V X] {W : ClosedSymplectic V X}
  {atlas : ThickeningAtlas} {J : TameJ W}
  {Idx : Type} [DecidableEq Idx] (data : Idx → ThickeningDatum g n atlas J)
  (β : H₂ X) (D : GraphMetrics X)

def SmoothBanachCoreOpGeomAt : Prop :=
  AtRegular data β D (fun A _ τR => letI := τR
    ∀ x : ↥(locus J β (FinFam data A)), x ∈ smoothPart J β (FinFam data A) →
      ∀ (setup : SmoothSliceSetup x) (triv : SmoothFibreTriv setup),
        Nonempty (SmoothBanachOpGeom setup triv))

def SmoothBanachCoreOpPdeAt : Prop :=
  AtRegular data β D (fun A _ τR => letI := τR
    ∀ x : ↥(locus J β (FinFam data A)), x ∈ smoothPart J β (FinFam data A) →
      ∀ (setup : SmoothSliceSetup x) (triv : SmoothFibreTriv setup)
        (geom : SmoothBanachOpGeom setup triv),
        Nonempty (SmoothBanachOpPde setup triv geom))

def SmoothBanachCoreOpTupleAt : Prop :=
  AtRegular data β D (fun A _ τR => letI := τR
    ∀ x : ↥(locus J β (FinFam data A)), x ∈ smoothPart J β (FinFam data A) →
      ∀ (setup : SmoothSliceSetup x) (triv : SmoothFibreTriv setup)
        (geom : SmoothBanachOpGeom setup triv)
        (pde : SmoothBanachOpPde setup triv geom),
        Nonempty (SmoothBanachOpTuple setup triv geom pde))

end Items

/-- 子卡 1 目标（`OP_GEOM`）：构造光滑几何族与余维二关联算子。 -/
def SmoothBanachCoreOpGeom : Prop :=
  Statement (fun data β D => SmoothBanachCoreOpGeomAt data β D)

/-- 子卡 2 目标（`OP_PDE`）：构造局部 `C¹` PDE 算子。 -/
def SmoothBanachCoreOpPde : Prop :=
  Statement (fun data β D => SmoothBanachCoreOpPdeAt data β D)

/-- 子卡 3 目标（`OP_TUPLE`）：构造连续单射解映射 `toTuple`。 -/
def SmoothBanachCoreOpTuple : Prop :=
  Statement (fun data β D => SmoothBanachCoreOpTupleAt data β D)

end ImplicitAtlas.Full.GW.SmoothOrient.BanachCoreOpStages
end
