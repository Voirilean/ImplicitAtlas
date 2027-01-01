/-
仅供参考，未编译；仍以 PremiseCokernel 为前提，COKERNEL 已合入，应换成直接引用其 Main.proved。

XT3_GW_ATLAS_COVERING_POINT 总装草稿。本文件从未经过类型检查，里面的每一步都应当视为未核实。
改用已合入的结论时：import `Impl.Full.GW.CokernelComparison.Main`（其 `Main.proved` 的签名尚未核对），
删掉 `PremiseCokernel`/`Assembly`，把入口改成 `theorem proved : CoveringPointGoal`。
重指标引理照抄自已验收的 `CoveringReduction/Main.lean`（原声明是 `private`）。
-/
import ImplicitAtlas.Specs.Full.GW.AtlasCoverage
import ImplicitAtlas.Specs.Full.GW.GromovWitten
import ImplicitAtlas.Specs.Full.GW.AtlasRegularityStages
import ImplicitAtlas.Impl.Full.GW.AtlasCoverage.Basic
import ImplicitAtlas.Impl.Full.GW.DomainStabilization.Main
import ImplicitAtlas.Impl.Full.GW.OrbitChart.Main
import ImplicitAtlas.Impl.Full.GW.PerturbationExists.Main
import ImplicitAtlas.Impl.Full.GW.PerturbationExtension.Main
import ImplicitAtlas.Impl.Full.GW.ChartLinearization.Main
import ImplicitAtlas.Impl.Full.GW.VerticalCover.Main
import ImplicitAtlas.Impl.Full.GW.VerticalModel.Main
import ImplicitAtlas.Impl.Full.GW.VerticalCoords.Main
import ImplicitAtlas.Impl.Full.GW.VerticalRegularity.Charts
import ImplicitAtlas.Impl.Full.GW.VerticalRegularity.Vertical
import ImplicitAtlas.Impl.Full.GW.AtlasRegularity.HighOrder.Basic
import ImplicitAtlas.Impl.Full.GW.AtlasRegularity.SliceComparison.Stab.StableRange
import ImplicitAtlas.Impl.Full.GW.DMMetrics.Basic
import ImplicitAtlas.Impl.Full.GW.IsoLift.Basic
import ImplicitAtlas.Impl.Full.GW.ThickeningDatum.Geometry
import ImplicitAtlas.Impl.Full.DM.CurveIsomorphismClasses.Basic
import ImplicitAtlas.Impl.Full.DM.ForgetStabilize.Basic
import Mathlib.Geometry.Manifold.Metrizable
import ImplicitAtlas.Impl.Full.GW.AtlasRegularity.Change.Down.DerivCompat.BumpSpan

set_option autoImplicit false

noncomputable section

open ImplicitAtlas.Full ImplicitAtlas.Full.GW ImplicitAtlas.Full.DM
open scoped Manifold ContDiff

namespace ImplicitAtlas.Impl.Full.GW.CoveringPoint.Main

/-- XT3_GW_ATLAS_COKERNEL 锁定的结论。该卡合入后删掉本定义，
import `Impl.Full.GW.CokernelComparison.Main` 并改用 `CokernelComparison.Main.proved`。 -/
def PremiseCokernel : Prop :=
  ∀ {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V] {X : Type} [TopologicalSpace X]
    [ChartedSpace V X] (W : ClosedSymplectic V X) (atlas : ThickeningAtlas) (J : TameJ W)
    (β : H₂ X) (g n : ℕ), atlas.Holomorphic →
    ∀ a : StableMap J β g n, CokernelComparison (unthickened (atlas := atlas) a)

/-- 本卡 targetCode 要求的结论。 -/
def CoveringPointGoal : Prop :=
  ∀ {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V] {X : Type} [TopologicalSpace X]
    [ChartedSpace V X] (W : ClosedSymplectic V X) (atlas : ThickeningAtlas) (J : TameJ W)
    (β : H₂ X) (g n : ℕ), atlas.Holomorphic →
    ∀ a : StableMap J β g n, CoveringPoint (atlas := atlas) a

/-- 总装的条件形式。 -/
def Assembly : Prop := PremiseCokernel → CoveringPointGoal

/-- `HighOrder` 要求先给出 `D : GraphMetrics X` 与 `D.DMCompatible`（两份原稿都没有写出这一步构造）：
X 是紧 Hausdorff 流形，故可度量化；曲线度量取自 DM_METRICS。 -/
theorem exists_graphMetrics {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V] {X : Type}
    [TopologicalSpace X] [ChartedSpace V X] (W : ClosedSymplectic V X) :
    ∃ D : GraphMetrics X, D.DMCompatible := by
  haveI := W.compact
  haveI := W.hausdorff
  haveI := W.symp.finite
  haveI : TopologicalSpace.MetrizableSpace X := Manifold.metrizableSpace 𝓘(ℝ, V) X
  letI : MetricSpace X := TopologicalSpace.metrizableSpaceMetric X
  obtain ⟨D, hA, hc⟩ := ImplicitAtlas.Impl.Full.GW.DMMetrics.Basic.proved
  exact ⟨{ curves := D
           product := fun g k => letI := D.points g k; inferInstance
           compatible := fun g k => rfl }, hA, hc⟩

/-! ### 重指标与换装 -/

section Transport

variable {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V]
  {X : Type} [TopologicalSpace X] [ChartedSpace V X] {W : ClosedSymplectic V X}
  {atlas : ThickeningAtlas} {J : TameJ W} {β : H₂ X} {g n : ℕ}

/-- Reindexing the finite index type leaves `residual` unchanged. -/
private theorem residual_reindex {ι ι' : Type} [Fintype ι] [Fintype ι']
    {E : ι → Type} [∀ i, AddCommGroup (E i)] [∀ i, Module ℝ (E i)]
    {Y : Type} [AddCommGroup Y] [Module ℝ Y]
    (σ : ι' ≃ ι) (b : Y) (L : ∀ i, E i →ₗ[ℝ] Y) (e : ∀ i, E i) :
    GW.residual (E := fun j => E (σ j)) b (fun j => L (σ j)) (fun j => e (σ j)) =
      GW.residual b L e := by
  unfold GW.residual
  congr 1
  exact Fintype.sum_equiv σ _ _ (fun _ => rfl)

/-- Reindex a `ThickenedMap` along an equivalence `σ : ι' ≃ ι` of index types. -/
private def reindexThickenedMap {ι ι' : Type} [Fintype ι] [Fintype ι']
    {α : ι → ThickeningDatum g n atlas J} (σ : ι' ≃ ι)
    (b : ThickenedMap J β α) : ThickenedMap J β (α ∘ σ) where
  domain := b.domain
  u := b.u
  smooth := b.smooth
  incident j := b.incident (σ j)
  φ j := b.φ (σ j)
  identifies j := b.identifies (σ j)
  param j := b.param (σ j)
  equation := (residual_reindex σ _ (fun i => (α i).pulled b.domain b.u (b.φ i)) b.param).trans
    b.equation
  represents := b.represents

/-- Reindexing preserves `thickAut`. -/
private theorem thickAut_reindex {ι ι' : Type} [Fintype ι] [Fintype ι']
    {α : ι → ThickeningDatum g n atlas J} (σ : ι' ≃ ι) (b : ThickenedMap J β α) :
    thickAut (reindexThickenedMap σ b) = thickAut b := by
  ext τ
  simp only [thickAut, Set.mem_setOf_eq]
  constructor
  · rintro ⟨h1, h2, h3, h4⟩
    refine ⟨h1, h2, h3, fun i z => ?_⟩
    have hk : ∀ i', σ (σ.symm i) = i' → b.φ i' (τ z) = b.φ i' z := by
      rintro _ rfl
      exact h4 (σ.symm i) z
    exact hk i (σ.apply_symm_apply i)
  · rintro ⟨h1, h2, h3, h4⟩
    exact ⟨h1, h2, h3, fun j z => h4 (σ j) z⟩

/-- Reindexing preserves stability. -/
private theorem isStable_reindex {ι ι' : Type} [Fintype ι] [Fintype ι']
    {α : ι → ThickeningDatum g n atlas J} (σ : ι' ≃ ι) (b : ThickenedMap J β α)
    (hb : b.IsStable) : (reindexThickenedMap σ b).IsStable := by
  change (thickAut (reindexThickenedMap σ b)).Finite
  rw [thickAut_reindex]
  exact hb

/-- Linear equivalence of coefficient spaces induced by an index equivalence `σ : ι' ≃ ι`. -/
private def reindexCoeff {ι ι' : Type} [Fintype ι] [Fintype ι']
    {α : ι → ThickeningDatum g n atlas J} (σ : ι' ≃ ι) :
    Coeff α ≃ₗ[ℝ] Coeff (α ∘ σ) where
  toFun e j := e (σ j)
  invFun e i := cast (congrArg (fun k => (α k).E) (σ.apply_symm_apply i)) (e (σ.symm i))
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  left_inv e := funext fun i => by
    change cast (congrArg (fun k => (α k).E) (σ.apply_symm_apply i)) (e (σ (σ.symm i))) = e i
    have haux : ∀ (i' : ι) (h : i' = i), cast (congrArg (fun k => (α k).E) h) (e i') = e i := by
      rintro _ rfl; rfl
    exact haux (σ (σ.symm i)) (σ.apply_symm_apply i)
  right_inv e := funext fun j => by
    change cast (congrArg (fun k => (α k).E) (σ.apply_symm_apply (σ j))) (e (σ.symm (σ j))) = e j
    have haux : ∀ (j' : ι') (h : σ j' = σ j),
        cast (congrArg (fun k => (α k).E) h) (e j') = e j := by
      intro j' h
      have hj : j' = j := σ.injective h
      subst hj
      rfl
    exact haux (σ.symm (σ j)) (σ.apply_symm_apply (σ j))

/-- Reindexing preserves `Vertical.Regular`. -/
private theorem regular_reindex {ι ι' : Type} [Fintype ι] [Fintype ι']
    {α : ι → ThickeningDatum g n atlas J} (σ : ι' ≃ ι) {b : ThickenedMap J β α}
    (hb : Vertical.Regular b) : Vertical.Regular (reindexThickenedMap σ b) := by
  obtain ⟨k, p, M, ch, hreg⟩ := hb
  let b' := reindexThickenedMap σ b
  let H' : Vertical.Cover b' :=
    { count := M.H.count
      dim := M.H.dim
      frame := M.H.frame
      coord := M.H.coord
      smooth := M.H.smooth
      inv := M.H.inv
      core := M.H.core
      isOpen := M.H.isOpen
      compact := M.H.compact
      covers := M.H.covers
      center := M.H.center
      fits := M.H.fits }
  let M' : Vertical.Model b' k p :=
    { order := M.order
      H := H'
      U := M.U
      E := M.E
      coeff := M.coeff.trans (reindexCoeff σ)
      Y := M.Y
      ξ := M.ξ
      η := M.η
      source := M.source
      target := M.target
      snorm := M.snorm
      tnorm := M.tnorm }
  let c' : Vertical.Coordinates M' :=
    { exp := ch.exp
      based := ch.based
      smooth := ch.smooth
      linearization := ch.linearization
      transport := ch.transport
      complexLinear := ch.complexLinear
      identity := ch.identity
      smoothTransport := ch.smoothTransport
      radius := ch.radius
      isOpen := ch.isOpen
      zero_mem := ch.zero_mem
      continuousRep := ch.continuousRep }
  let φ' : M'.U → Vertical.Lifts b' := fun t j z => ch.φ t (σ j) z
  have hext : Vertical.Extends c' φ' := by
    refine ⟨?_, fun j => ⟨(ch.extendsMap.2 (σ j)).1, (ch.extendsMap.2 (σ j)).2⟩⟩
    funext j z
    exact congrFun (congrFun ch.extendsMap.1 (σ j)) z
  have heq : ∀ q : M'.U × M'.E, q.1 ∈ c'.radius → M'.η (ch.F q) = Vertical.raw c' φ' q := by
    intro q hq
    refine (ch.equation q hq).trans ?_
    funext z v
    unfold Vertical.raw
    dsimp only
    congr 1
    have hres := residual_reindex σ
      (normalizedDbar J b.domain.curve.surface b.domain.curve.ν (Vertical.vary ch.toCoordinates q.1))
      (fun i => (α i).pulled b.domain (Vertical.vary ch.toCoordinates q.1) (ch.φ q.1 i))
      (M.coeff q.2)
    exact congrFun (congrFun hres.symm z) v
  let ch' : Vertical.Chart M' :=
    { toCoordinates := c'
      φ := φ'
      extendsMap := hext
      F := ch.F
      equation := heq
      differentiable := ch.differentiable }
  have hcenter : ch'.center = ch.center := by
    refine Prod.ext rfl ?_
    change (M.coeff.trans (reindexCoeff σ)).symm (reindexCoeff σ b.param) = M.coeff.symm b.param
    rw [LinearEquiv.symm_trans_apply, LinearEquiv.symm_apply_apply]
  refine ⟨k, p, M', ch', ?_⟩
  change verticalRegular ch.F ch'.center (thickAut b')
  rw [hcenter, thickAut_reindex]
  exact hreg


variable (a : StableMap J β g n) (d : ThickeningDatum g n atlas J)
  (h : d.incident a.domain a.u) (φ : a.domain.curve.C → d.C)
  (hφ : d.IsFibreIdentification a.domain a.u h φ)
  {ι : Type} [Fintype ι] (σ : ι ≃ Unit)

/-- 第 10 步的 `b`。它的 `domain`、`u` 与 `a.domain`、`a.u`（也即 `unthickened a` 的）定义相等。 -/
def reindexed : ThickenedMap J β (singleData d ∘ σ) :=
  reindexThickenedMap σ (thickenedAtZero a d h φ hφ)

def toUnthickenedCover (H : Vertical.Cover (reindexed a d h φ hφ σ)) :
    Vertical.Cover (unthickened (atlas := atlas) a) :=
  { count := H.count, dim := H.dim, frame := H.frame, coord := H.coord, smooth := H.smooth,
    inv := H.inv, core := H.core, isOpen := H.isOpen, compact := H.compact,
    covers := H.covers, center := H.center, fits := H.fits }

/-- 反方向：`SmoothDirection` 里有一个 `∃ H : Cover _`，光滑逼近序列要搬回 `b`。 -/
def ofUnthickenedCover (H : Vertical.Cover (unthickened (atlas := atlas) a)) :
    Vertical.Cover (reindexed a d h φ hφ σ) :=
  { count := H.count, dim := H.dim, frame := H.frame, coord := H.coord, smooth := H.smooth,
    inv := H.inv, core := H.core, isOpen := H.isOpen, compact := H.compact,
    covers := H.covers, center := H.center, fits := H.fits }

/-- 唯一不能照搬的是 `E` / `coeff`：空指标族的系数空间是零空间，换成 `Fin 0 → ℝ`。 -/
def toUnthickenedModel {k : ℕ} {p : ℝ} (M : Vertical.Model (reindexed a d h φ hφ σ) k p) :
    Vertical.Model (unthickened (atlas := atlas) a) k p :=
  { order := M.order
    H := toUnthickenedCover a d h φ hφ σ M.H
    U := M.U
    E := Fin 0 → ℝ
    coeff :=
      { toFun := fun _ i => i.elim
        map_add' := fun _ _ => funext fun i => i.elim
        map_smul' := fun _ _ => funext fun i => i.elim
        invFun := fun _ => 0
        left_inv := fun _ => Subsingleton.elim _ _
        right_inv := fun _ => funext fun i => i.elim }
    Y := M.Y
    ξ := M.ξ
    η := M.η
    source := M.source
    target := M.target
    snorm := M.snorm
    tnorm := M.tnorm }

def toUnthickenedCoordinates {k : ℕ} {p : ℝ}
    {M : Vertical.Model (reindexed a d h φ hφ σ) k p} (c : Vertical.Coordinates M) :
    Vertical.Coordinates (toUnthickenedModel a d h φ hφ σ M) :=
  { exp := c.exp, based := c.based, smooth := c.smooth, linearization := c.linearization,
    transport := c.transport, complexLinear := c.complexLinear, identity := c.identity,
    smoothTransport := c.smoothTransport, radius := c.radius, isOpen := c.isOpen,
    zero_mem := c.zero_mem, continuousRep := c.continuousRep }

theorem linearizedDbar_toUnthickened {k : ℕ} {p : ℝ}
    {M : Vertical.Model (reindexed a d h φ hφ σ) k p} (c : Vertical.Coordinates M)
    (v : Vertical.Directions (reindexed a d h φ hφ σ)) :
    linearizedDbar (toUnthickenedCoordinates a d h φ hφ σ c) v = linearizedDbar c v :=
  rfl

theorem smoothDirection_reindexed {v : Vertical.Directions (reindexed a d h φ hφ σ)}
    (hv : SmoothDirection (unthickened (atlas := atlas) a) v) :
    SmoothDirection (reindexed a d h φ hφ σ) v := by
  obtain ⟨H, hH⟩ := hv
  exact ⟨ofUnthickenedCover a d h φ hφ σ H, hH⟩

end Transport

/-! ### 主证明（**未编译**） -/

set_option maxHeartbeats 1000000 in
theorem assembly : Assembly := by
  intro hCK V _ _ X _ _ W atlas J β g n hatlas a
  classical
  -- 第 1–2 步：除子与有限交点
  obtain ⟨D, r, hmeets, hstab⟩ :=
    ImplicitAtlas.Impl.Full.GW.DomainStabilization.Main.proved W J β g n a
  obtain ⟨e⟩ := ((meetsExactly_iff _ _ _ _).mp hmeets).2
  have hS : (a.u ⁻¹' D.carrier).Finite :=
    Set.finite_coe_iff.mp (Finite.of_equiv (Fin r) e.symm)
  obtain ⟨hl, hst⟩ := hstab e
  -- 第 3–4 步：加标记后的稳定曲线
  let B : MarkedCurve g (n + r) := MarkedCurve.mk (g := g) (n := n + r) a.domain.curve
    (Fin.append a.domain.mark fun i => (e.symm i).val) hl a.domain.genus_eq
  have hstable : DM.IsStable (markedRelation g (n + r)) B :=
    (ImplicitAtlas.Full.DM.isStable_iff g (n + r) B
      @ImplicitAtlas.Impl.Full.GW.IsoLift.Basic.proved).mpr hst
  let A : DM.StableMarked g (n + r) := ⟨B, hstable⟩
  have hr : markedRange g n r :=
    markedRange_iff.mpr
      (ImplicitAtlas.Impl.Full.GW.AtlasRegularity.SliceComparison.Stab.stableRange_of_isStable
        B hstable)
  -- 第 5–6 步：轨形图与纤维识别
  obtain ⟨F, hp, m₀, ⟨ι⟩⟩ :=
    ImplicitAtlas.Impl.Full.GW.OrbitChart.Main.proved atlas hatlas g n r hr A
  let φ : a.domain.curve.C → F.C := fun x => (F.realise m₀ (ι.hom x)).val
  -- 第 7–9 步：扰动与等变延拓
  have hCC : CokernelComparison (unthickened (atlas := atlas) a) :=
    hCK W atlas J β g n hatlas a
  obtain ⟨m, lam, hlam, hvanish, hsmooth⟩ :=
    ImplicitAtlas.Impl.Full.GW.PerturbationExists.Main.proved W atlas J β g n a
      (a.u ⁻¹' D.carrier) hS hCC
  obtain ⟨lamF, hpull⟩ :=
    ImplicitAtlas.Impl.Full.GW.PerturbationExtension.Main.proved W atlas J β g n a D r hr F hp φ
      hmeets ⟨e, hl, m₀, ι, fun _ => rfl⟩ m lam hlam hvanish
  let d : ThickeningDatum g n atlas J := datumOfExtension D hr F hp lamF
  have hinc : d.incident a.domain a.u := hmeets
  -- `rw [reindex_one]` 会让 `Eq` 的类型参数不类型正确，故只改指标
  have hmk : ∀ i, (DM.reindex (n := n) (F.obj m₀).val (1 : Equiv.Perm (Fin r))).mark i
      = (F.obj m₀).val.mark i := by
    intro i
    have h : DM.auxIndex n (1 : Equiv.Perm (Fin r)) i = i := by
      obtain ⟨z, rfl⟩ := (finSumFinEquiv (m := n) (n := r)).surjective i
      rw [DM.auxIndex_apply]
      cases z <;> rfl
    exact congrArg (F.obj m₀).val.mark h
  have hφ : d.IsFibreIdentification a.domain a.u hinc φ := by
    refine ⟨e, m₀, 1, ?_⟩
    exact ⟨{ lift := ι.lift, hom := ι.hom, hom_ν := ι.hom_ν
             hom_mark := fun i => (ι.hom_mark i).trans (hmk i).symm }, fun x => rfl⟩
  refine ⟨m, lam, hlam, hsmooth, D, r, hr, F, hp, lamF, hinc, φ, hφ, hpull, ?_⟩
  -- 第 10 步：换到 `FinFam (singleData d) univ`
  let Au : Finset Unit := Finset.univ
  let σ : ↥Au ≃ Unit := Equiv.subtypeUnivEquiv fun x => Finset.mem_univ x
  haveI : Nonempty ↥Au := ⟨σ.symm ()⟩
  let b : ThickenedMap J β (FinFam (fun _ : Unit => d) Au) := reindexed a d hinc φ hφ σ
  let bF : StableThickened J β (FinFam (fun _ : Unit => d) Au) :=
    ⟨b, ThickenedMap.isStable_of_nonempty b⟩
  -- 第 11 步：取 `C²` 图卡
  obtain ⟨D', hD⟩ := exists_graphMetrics W
  obtain ⟨H, -⟩ := ImplicitAtlas.Full.GW.Vertical.exists_cover b
  obtain ⟨k, M, ch, -⟩ :=
    ImplicitAtlas.Impl.Full.GW.AtlasRegularity.Change.Down.DerivCompat.exists_smooth_chart
      (fun _ : Unit => d)
      (ImplicitAtlas.Impl.Full.GW.AtlasRegularity.HighOrder.Basic.proved W atlas J β D' g n hD
        hatlas Unit (fun _ : Unit => d))
      Au bF H
  have hk2 : (2 : ℝ) < (k : ℝ) := by
    have h := M.order.2
    push_cast at h
    linarith
  have hk1 : 1 ≤ k := by
    have h : (1 : ℝ) ≤ (k : ℝ) := by linarith
    exact_mod_cast h
  have hadm : AdmissibleExponents k 2 := ⟨hk1, by norm_num, by linarith⟩
  -- 第 12 步：导数满射
  let M' := toUnthickenedModel a d hinc φ hφ σ M
  let c' := toUnthickenedCoordinates a d hinc φ hφ σ ch.toCoordinates
  have hSob : HitsSobolevCokernel M'.H k 2 c' lam :=
    ((hCC.2 k 2 M' c' M'.H k 2 hadm).2 m lam hlam).mpr (hsmooth k 2 M' c')
  have ha : bF.val.param = 0 := funext fun _ => rfl
  have hsurj : Function.Surjective (fderiv ℝ ch.F ch.center) := by
    intro y
    have hζ := (M.target (M.η y)).mp ⟨y, rfl⟩
    have hζS : SobolevForm M'.H k 2 (M.η y) := ⟨hζ.1, fun l i j => (hζ.2 l i j).1⟩
    obtain ⟨v, hv, e', w, hw, hwv, hwf⟩ := hSob (M.η y) hζS
    obtain ⟨u₀, hu₀⟩ : v ∈ Set.range M.ξ := (M.source v).mpr hv
    have hwU : ∀ i, ∃ u : M.U, M.ξ u = w i := fun i =>
      ImplicitAtlas.Impl.Full.GW.ChartLinearization.Main.mem_range_ξ_of_smoothDirection M (w i)
        (smoothDirection_reindexed a d hinc φ hφ σ (hw i))
    choose u hu using hwU
    have hu_tend : Filter.Tendsto u Filter.atTop (nhds u₀) := by
      rw [tendsto_iff_norm_sub_tendsto_zero]
      refine hwv.congr fun i => ?_
      have h : ‖u i - u₀‖ = M.H.norm k 2 (M.H.source (w i - v)) := by
        rw [M.snorm, map_sub, hu, hu₀]
        all_goals rfl
      exact h.symm
    haveI : Unique ↥Au := σ.unique
    let e'' : M.E :=
      M.coeff.symm (fun _ => freeObstructionIncl F.Γ m e')
    have hco : M.coeff e'' = fun _ => freeObstructionIncl F.Γ m e' :=
      M.coeff.apply_symm_apply _
    have h2 : M.η (fderiv ℝ ch.F ch.center (0, e'')) = lam e' := by
      refine (ImplicitAtlas.Impl.Full.GW.ChartLinearization.Main.fderiv_snd_eq_pulled_sum
        ha M ch e'').trans ?_
      rw [Fintype.sum_unique, hco]
      exact hpull e'
    let z : M.Y := y - fderiv ℝ ch.F ch.center (0, e'')
    have h1 : ∀ i, M.η (fderiv ℝ ch.F ch.center (u i, 0)) = linearizedDbar c' (w i) := by
      intro i
      refine (ImplicitAtlas.Impl.Full.GW.ChartLinearization.Main.fderiv_fst_eq_linearizedDbar
        ha M ch (u i)).trans ?_
      rw [hu i]
      all_goals rfl
    have h4 : M.η z = M.η y - lam e' := by
      show M.η (y - fderiv ℝ ch.F ch.center (0, e'')) = _
      rw [map_sub, h2]
      all_goals rfl
    have h3 : ∀ i, ‖fderiv ℝ ch.F ch.center (u i, 0) - z‖ =
        formNorm M'.H k 2 (linearizedDbar c' (w i) - (M.η y - lam e')) := by
      intro i
      have h : M.η (fderiv ℝ ch.F ch.center (u i, 0) - z) =
          linearizedDbar c' (w i) - (M.η y - lam e') := by
        rw [map_sub, h1 i, h4]
        all_goals rfl
      rw [M.tnorm, h]
      all_goals rfl
    have h5 : Filter.Tendsto (fun i => fderiv ℝ ch.F ch.center (u i, 0)) Filter.atTop
        (nhds z) := by
      rw [tendsto_iff_norm_sub_tendsto_zero]
      exact hwf.congr fun i => (h3 i).symm
    have h6 : Filter.Tendsto (fun i => fderiv ℝ ch.F ch.center (u i, 0)) Filter.atTop
        (nhds (fderiv ℝ ch.F ch.center (u₀, 0))) :=
      ((((fderiv ℝ ch.F ch.center).comp
        (ContinuousLinearMap.inl ℝ M.U M.E)).continuous).tendsto u₀).comp hu_tend
    have h7 : fderiv ℝ ch.F ch.center (u₀, 0) = z := tendsto_nhds_unique h6 h5
    refine ⟨(u₀, e''), ?_⟩
    have h8 : ((u₀, e'') : M.U × M.E) = (u₀, 0) + (0, e'') := by
      rw [Prod.mk_add_mk, add_zero, zero_add]
    rw [h8, map_add, h7]
    exact sub_add_cancel y _
  have hreg : Vertical.Regular b :=
    ⟨k, 2, M, ch, ch.criterion.mpr ⟨hsurj, thickAut_trivial bF⟩⟩
  have hreg_t : Vertical.Regular (thickenedAtZero a d hinc φ hφ) :=
    regular_reindex σ.symm (b := reindexed a d hinc φ hφ σ) hreg
  exact ⟨⟨thickenedAtZero a d hinc φ hφ, ThickenedMap.isStable_of_nonempty _⟩, rfl, hreg_t⟩

end ImplicitAtlas.Impl.Full.GW.CoveringPoint.Main
