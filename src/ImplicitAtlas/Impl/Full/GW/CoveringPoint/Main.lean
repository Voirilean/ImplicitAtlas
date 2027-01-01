import ImplicitAtlas.Specs.Full.GW.AtlasCoverage
import ImplicitAtlas.Specs.Full.GW.GromovWitten
import ImplicitAtlas.Impl.Full.GW.DomainStabilization.Main
import ImplicitAtlas.Impl.Full.GW.OrbitChart.Main
import ImplicitAtlas.Impl.Full.GW.CokernelComparison.Main
import ImplicitAtlas.Impl.Full.GW.PerturbationExists.Main
import ImplicitAtlas.Impl.Full.GW.PerturbationExtension.Main
import ImplicitAtlas.Impl.Full.GW.ChartLinearization.Main
import ImplicitAtlas.Impl.Full.GW.IsoLift.Basic
import ImplicitAtlas.Impl.Full.DM.CurveIsomorphismClasses.Basic
import ImplicitAtlas.Impl.Full.DM.ForgetStabilize.Basic
import ImplicitAtlas.Impl.Full.GW.AtlasRegularity.SliceComparison.Stab.StableRange
import ImplicitAtlas.Impl.Full.GW.VerticalCover.Main
import ImplicitAtlas.Impl.Full.GW.VerticalModel.Main
import ImplicitAtlas.Impl.Full.GW.VerticalCoords.Main
import ImplicitAtlas.Impl.Full.GW.AtlasRegularity.HighOrder.Lift.Basic
import ImplicitAtlas.Impl.Full.GW.AtlasRegularity.HighOrder.Dbar.Basic
import ImplicitAtlas.Impl.Full.GW.AtlasRegularity.HighOrder.Pert.Basic

/-!
# Pardon §9.2 · Pointwise covering (`XT3_GW_ATLAS_COVERING_POINT`)

Assembles `DomainStabilization`, `OrbitChart`, `CokernelComparison`, `PerturbationExists`,
`PerturbationExtension`, `ChartLinearization`, and the high-order vertical chart theorems
to prove `CoveringPoint (atlas := atlas) a` for every stable map `a` under `atlas.Holomorphic`.
-/

noncomputable section

open scoped Manifold ContDiff ENNReal Topology BigOperators
open Set Filter Metric
open ImplicitAtlas.Full ImplicitAtlas.Full.DM ImplicitAtlas.Full.GW ImplicitAtlas.Full.GW.Vertical
open ImplicitAtlas.Full.GW.AtlasRegularityHighOrder

namespace ImplicitAtlas.Impl.Full.GW.CoveringPoint.Main

variable {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V]
  {X : Type} [TopologicalSpace X] [ChartedSpace V X]
  {W : ClosedSymplectic V X} {atlas : ThickeningAtlas} {J : TameJ W}
  {β : H₂ X} {g n : ℕ}

/-- Repackage a `Vertical.Cover` between two `ThickenedMap`s with the same `domain` and `u`. -/
private def repackCover {ι₁ ι₂ : Type} [Fintype ι₁] [Fintype ι₂]
    {α₁ : ι₁ → ThickeningDatum g n atlas J} {α₂ : ι₂ → ThickeningDatum g n atlas J}
    {a₁ : ThickenedMap J β α₁} {a₂ : ThickenedMap J β α₂}
    (hd : a₁.domain = a₂.domain) (hu : HEq a₁.u a₂.u)
    (H : Vertical.Cover a₁) : Vertical.Cover a₂ := by
  cases a₁; cases a₂; cases hd; cases hu
  exact
    { count := H.count, dim := H.dim, frame := H.frame, coord := H.coord,
      smooth := H.smooth, inv := H.inv, core := H.core, isOpen := H.isOpen,
      compact := H.compact, covers := H.covers, center := H.center, fits := H.fits }

/-- Build a `W^{3,2}` vertical model and chart for `thickenedAtZero a d h φ hφ` by transferring
from `FinFam (singleData d) Finset.univ` (adaptation M5). -/
private theorem exists_singleData_chart (hHol : atlas.Holomorphic) (a : StableMap J β g n)
    (d : ThickeningDatum g n atlas J) (h : d.incident a.domain a.u)
    (φ : a.domain.curve.C → d.C) (hφ : d.IsFibreIdentification a.domain a.u h φ) :
    ∃ (M : Vertical.Model (thickenedAtZero a d h φ hφ) 3 2), Nonempty (Vertical.Chart M) := by
  let a₁ : ThickenedMap J β (singleData d) := thickenedAtZero a d h φ hφ
  let data : Unit → ThickeningDatum g n atlas J := singleData d
  let I : Finset Unit := Finset.univ
  haveI : Nonempty ↥I := ⟨⟨(), Finset.mem_univ ()⟩⟩
  let a_fin : ThickenedMap J β (FinFam data I) :=
    { domain := a.domain
      u := a.u
      smooth := a.hol.1
      incident _ := h
      φ _ := φ
      identifies _ := hφ
      param _ := 0
      equation := by
        rw [residual_zero_param]
        funext z v
        exact a.hol.2 z v
      represents := a.represents }
  let a_fin_st : StableThickened J β (FinFam data I) :=
    ⟨a_fin, ThickenedMap.isStable_of_nonempty a_fin⟩
  have hord : EL.evaluationOrder 3 (max 1 1) 2 :=
    ⟨by norm_num, by show (2 : ℝ) < ((3 : ℝ) - (1 : ℕ)) * 2; norm_num⟩
  have hord1 : EL.evaluationOrder 3 1 2 := hord
  obtain ⟨H', -, -⟩ := Vertical.exists_cover a_fin
  obtain ⟨M', -⟩ := Vertical.exists_model a_fin H' 3 2 hord1
  obtain ⟨c', O, hO_open, hO_zero, hO_smooth⟩ := Vertical.exists_coordinates M'
  obtain ⟨R₁, hR₁_open, hR₁_zero, hR₁_sub, φ', hExt₁, hφ_smooth₁⟩ :=
    AtlasRegularity.HighOrder.Lift.Basic.proved W atlas J β g n hHol Unit data I a_fin_st
      3 2 1 hord M' c' O hO_open hO_zero hO_smooth
  obtain ⟨R₂, hR₂_open, hR₂_zero, hR₂_sub, F_dbar, hFdbar_smooth, hFdbar_eq⟩ :=
    AtlasRegularity.HighOrder.Dbar.Basic.proved W atlas J β g n hHol Unit data I a_fin_st
      3 2 1 hord M' c' O hO_open hO_zero hO_smooth
  obtain ⟨R₃, hR₃_open, hR₃_zero, hR₃_sub, F_pert, hFpert_smooth, hFpert_eq⟩ :=
    AtlasRegularity.HighOrder.Pert.Basic.proved W atlas J β g n hHol Unit data I a_fin_st
      3 2 1 hord M' c' O hO_open hO_zero hO_smooth R₁ hR₁_open hR₁_zero hR₁_sub φ' hExt₁ hφ_smooth₁
  let R : Set M'.U := R₂ ∩ R₃
  have hR_open : IsOpen R := hR₂_open.inter hR₃_open
  have hR_zero : (0 : M'.U) ∈ R := ⟨hR₂_zero, hR₃_zero⟩
  have hR_sub_c : R ⊆ c'.radius := fun t ht => hR₂_sub ht.1
  have hR_sub_R₁ : R ⊆ R₁ := fun t ht => hR₃_sub ht.2
  let H : Vertical.Cover a₁ :=
    { count := M'.H.count, dim := M'.H.dim, frame := M'.H.frame, coord := M'.H.coord,
      smooth := M'.H.smooth, inv := M'.H.inv, core := M'.H.core, isOpen := M'.H.isOpen,
      compact := M'.H.compact, covers := M'.H.covers, center := M'.H.center, fits := M'.H.fits }
  let eIdx : Coeff (FinFam data I) ≃ₗ[ℝ] Coeff (singleData d) :=
    { toFun := fun f u => f ⟨u, Finset.mem_univ u⟩
      invFun := fun g i => g i.1
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl
      left_inv := fun f => funext fun ⟨u, hu⟩ => rfl
      right_inv := fun g => funext fun u => rfl }
  let M : Vertical.Model a₁ 3 2 :=
    { order := M'.order, H := H, U := M'.U, un := M'.un, us := M'.us, uc := M'.uc,
      E := M'.E, en := M'.en, es := M'.es, ef := M'.ef, coeff := M'.coeff.trans eIdx,
      Y := M'.Y, yn := M'.yn, ys := M'.ys, yc := M'.yc, ξ := M'.ξ, η := M'.η,
      source := M'.source, target := M'.target, snorm := M'.snorm, tnorm := M'.tnorm }
  let c : Vertical.Coordinates M :=
    { exp := c'.exp, based := c'.based, smooth := c'.smooth, linearization := c'.linearization,
      transport := c'.transport, complexLinear := c'.complexLinear, identity := c'.identity,
      smoothTransport := c'.smoothTransport, radius := R, isOpen := hR_open, zero_mem := hR_zero,
      continuousRep := fun t ht => c'.continuousRep t (hR_sub_c ht) }
  let φ_s : M.U → Lifts a₁ := fun t u => φ' t ⟨u, Finset.mem_univ u⟩
  have hExt : Extends c φ_s := by
    refine ⟨?_, fun u => ?_⟩
    · funext u
      exact congrFun hExt₁.1 ⟨u, Finset.mem_univ u⟩
    · refine ⟨(hExt₁.2 ⟨u, Finset.mem_univ u⟩).1.mono (Set.prod_mono Subset.rfl hR_sub_R₁),
        fun t ht => ?_⟩
      exact (hExt₁.2 ⟨u, Finset.mem_univ u⟩).2 t (hR_sub_R₁ ht)
  let F : M.U × M.E → M.Y := fun q => F_dbar q.1 + F_pert q
  have hF_diff : ContDiffOn ℝ 1 F (R ×ˢ Set.univ) := by
    have h1 : ContDiffOn ℝ 1 (fun q : M.U × M.E => F_dbar q.1) (R ×ˢ Set.univ) :=
      (hFdbar_smooth.of_le (by exact_mod_cast le_max_left 1 1)).comp
        contDiffOn_fst (fun q hq => hq.1.1)
    have h2 : ContDiffOn ℝ 1 F_pert (R ×ˢ Set.univ) :=
      (hFpert_smooth.of_le (by exact_mod_cast le_max_left 1 1)).mono
        (Set.prod_mono Set.inter_subset_right Subset.rfl)
    exact h1.add h2
  have hF_eq : ∀ q : M.U × M.E, q.1 ∈ R → M.η (F q) = raw c φ_s q := by
    intro q hq
    change M'.η (F_dbar q.1 + F_pert q) = raw c φ_s q
    rw [map_add, hFdbar_eq q.1 hq.1, hFpert_eq q hq.2]
    funext z v
    change c'.transport (a.u (a.domain.curve.ν z)) (M'.ξ q.1 (a.domain.curve.ν z))
        (normalizedDbar J a.domain.curve.surface a.domain.curve.ν (vary c' q.1) z v) +
      c'.transport (a.u (a.domain.curve.ν z)) (M'.ξ q.1 (a.domain.curve.ν z))
        (GW.residual 0 (fun i => (FinFam data I i).pulled a.domain (vary c' q.1) (φ' q.1 i))
          (M'.coeff q.2) z v) =
      c'.transport (a.u (a.domain.curve.ν z)) (M'.ξ q.1 (a.domain.curve.ν z))
        (GW.residual (normalizedDbar J a.domain.curve.surface a.domain.curve.ν (vary c q.1))
          (fun u => (singleData d u).pulled a.domain (vary c q.1) (φ_s q.1 u))
          (M.coeff q.2) z v)
    rw [← map_add]
    congr 1
    have hsum :
        (∑ i : ↥I, (FinFam data I i).pulled a.domain (vary c' q.1) (φ' q.1 i) (M'.coeff q.2 i)) =
        (∑ u : Unit, (singleData d u).pulled a.domain (vary c q.1) (φ_s q.1 u) (M.coeff q.2 u)) := by
      have huniqI : ∀ i : ↥I, i = ⟨(), Finset.mem_univ ()⟩ := fun ⟨u, _⟩ => by
        cases u; rfl
      haveI : Unique ↥I := ⟨⟨⟨(), Finset.mem_univ ()⟩⟩, huniqI⟩
      rw [Fintype.sum_unique, Fintype.sum_unique]
      rfl
    simp only [GW.residual, Pi.add_apply, Pi.zero_apply, zero_add]
    rw [hsum]
    rfl
  exact ⟨M, ⟨⟨c, φ_s, hExt, F, hF_eq, hF_diff⟩⟩⟩

/-- Adapt a `Model` and `Coordinates` on `thickenedAtZero` to `unthickened a` (adaptation M4). -/
private def unthickenedModel {a : StableMap J β g n} {d : ThickeningDatum g n atlas J}
    {h : d.incident a.domain a.u} {φ : a.domain.curve.C → d.C}
    {hφ : d.IsFibreIdentification a.domain a.u h φ} {k : ℕ} {p : ℝ}
    (M : Vertical.Model (thickenedAtZero a d h φ hφ) k p) :
    Vertical.Model (unthickened (atlas := atlas) a) k p where
  order := M.order
  H :=
    { count := M.H.count, dim := M.H.dim, frame := M.H.frame, coord := M.H.coord,
      smooth := M.H.smooth, inv := M.H.inv, core := M.H.core, isOpen := M.H.isOpen,
      compact := M.H.compact, covers := M.H.covers, center := M.H.center, fits := M.H.fits }
  U := M.U
  un := M.un
  us := M.us
  uc := M.uc
  E := Fin 0 → ℝ
  en := inferInstance
  es := inferInstance
  ef := inferInstance
  coeff :=
    { toFun := fun _ i => i.elim
      invFun := fun _ i => i.elim0
      map_add' := fun _ _ => funext fun i => i.elim
      map_smul' := fun _ _ => funext fun i => i.elim
      left_inv := fun _ => funext fun i => i.elim0
      right_inv := fun _ => funext fun i => i.elim }
  Y := M.Y
  yn := M.yn
  ys := M.ys
  yc := M.yc
  ξ := M.ξ
  η := M.η
  source := M.source
  target := M.target
  snorm := M.snorm
  tnorm := M.tnorm

private def unthickenedCoordinates {a : StableMap J β g n} {d : ThickeningDatum g n atlas J}
    {h : d.incident a.domain a.u} {φ : a.domain.curve.C → d.C}
    {hφ : d.IsFibreIdentification a.domain a.u h φ} {k : ℕ} {p : ℝ}
    {M : Vertical.Model (thickenedAtZero a d h φ hφ) k p} (c : Vertical.Coordinates M) :
    Vertical.Coordinates (unthickenedModel M) where
  exp := c.exp
  based := c.based
  smooth := c.smooth
  linearization := c.linearization
  transport := c.transport
  complexLinear := c.complexLinear
  identity := c.identity
  smoothTransport := c.smoothTransport
  radius := c.radius
  isOpen := c.isOpen
  zero_mem := c.zero_mem
  continuousRep := c.continuousRep

/-- Pardon §9.2 · Pointwise covering for every stable map under `atlas.Holomorphic`. -/
theorem proved :
    ∀ {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V] {X : Type} [TopologicalSpace X]
      [ChartedSpace V X] (W : ClosedSymplectic V X) (atlas : ThickeningAtlas) (J : TameJ W)
      (β : H₂ X) (g n : ℕ), atlas.Holomorphic →
      ∀ a : StableMap J β g n, CoveringPoint (atlas := atlas) a := by
  intro V _ _ X _ _ W atlas J β g n hHol a
  -- Step 1: Domain stabilization
  obtain ⟨D, r, hmeets, hstab⟩ := DomainStabilization.Main.proved W J β g n a
  -- Step 2: Finite intersection set `S` and bijection `e`
  obtain ⟨_, ⟨e⟩⟩ := (meetsExactly_iff D a.domain a.u r).mp hmeets
  let S : Set a.domain.curve.C := a.u ⁻¹' D.carrier
  haveI : Finite S := Finite.of_equiv (Fin r) e.symm
  have hS : S.Finite := Set.toFinite S
  -- Step 3: Deligne–Mumford stability of the curve with added marks
  obtain ⟨hl, hst_mc⟩ := hstab e
  let A_mc : MarkedCurve g (n + r) :=
    MarkedCurve.mk (g := g) (n := n + r) a.domain.curve
      (Fin.append a.domain.mark fun i => (e.symm i).val) hl a.domain.genus_eq
  have hst_dm : DM.IsStable (DM.markedRelation g (n + r)) A_mc :=
    (DM.isStable_iff g (n + r) A_mc IsoLift.Basic.proved).mpr hst_mc
  let A : DM.StableMarked g (n + r) := ⟨A_mc, hst_dm⟩
  -- Step 4: Marked stable range
  have hsr : DM.stableRange g (n + r) :=
    AtlasRegularity.SliceComparison.Stab.stableRange_of_isStable A_mc hst_dm
  have hr : markedRange g n r := markedRange_iff.mpr hsr
  -- Step 5: Orbit chart
  obtain ⟨F, hp, m₀, ⟨ι⟩⟩ := OrbitChart.Main.proved atlas hHol g n r hr A
  -- Step 6: Fibre map `φ`
  let φ : a.domain.curve.C → F.C := fun x => (F.realise m₀ (ι.hom x)).val
  -- Step 7: Cokernel comparison
  have hCC : CokernelComparison (unthickened (atlas := atlas) a) :=
    CokernelComparison.Main.proved W atlas J β g n hHol a
  -- Step 8: Perturbation supported away from special points and `S`
  obtain ⟨m, lam, hpert, hOD, hsmooth⟩ :=
    PerturbationExists.Main.proved W atlas J β g n a S hS hCC
  -- Step 9: Equivariant perturbation extension
  obtain ⟨lamF, hpull⟩ :=
    PerturbationExtension.Main.proved W atlas J β g n a D r hr F hp φ hmeets
      ⟨e, hl, m₀, ι, fun _ => rfl⟩ m lam hpert hOD
  let d : ThickeningDatum g n atlas J := datumOfExtension D hr F hp lamF
  have hd_inc : d.incident a.domain a.u := hmeets
  have hd_fib : d.IsFibreIdentification a.domain a.u hd_inc φ := by
    have hre := DM.reindex_one (n := n) (F.obj m₀).val
    refine ⟨e, m₀, 1, hre.symm ▸ ι, fun x => ?_⟩
    have hhom : ∀ (M₁ M₂ : MarkedCurve g (n + r)) (h : M₁ = M₂)
        (hc : M₁.curve = M₂.curve) (f : MarkedCurve.Iso A_mc M₁),
        (h ▸ f).hom x = cast (congrArg (fun C => C.C) hc) (f.hom x) := by
      intro M₁ M₂ h _ f; cases h; rfl
    change (F.realise m₀ (ι.hom x)).val = (F.realise m₀ ((hre.symm ▸ ι).hom x)).val
    rw [hhom _ _ hre.symm rfl ι]
    rfl
  -- Assemble `CoveringPoint a`
  refine ⟨m, lam, hpert, hsmooth, D, r, hr, F, hp, lamF, hd_inc, φ, hd_fib, hpull, ?_⟩
  -- Step 10: Build a `W^{3,2}` chart at `a₁ = thickenedAtZero a d hd_inc φ hd_fib`
  let a₁ : ThickenedMap J β (singleData d) := thickenedAtZero a d hd_inc φ hd_fib
  let a₁_st : StableThickened J β (singleData d) := ⟨a₁, ThickenedMap.isStable_of_nonempty a₁⟩
  refine ⟨a₁_st, rfl, ?_⟩
  obtain ⟨M, ⟨b⟩⟩ := exists_singleData_chart hHol a d hd_inc φ hd_fib
  refine ⟨3, 2, M, b, (b.criterion).mpr ⟨?_, thickAut_trivial a₁_st⟩⟩
  -- Step 12: Surjectivity of `fderiv ℝ b.F b.center`
  let M₀ := unthickenedModel M
  let c₀ := unthickenedCoordinates b.toCoordinates
  have hadm : AdmissibleExponents 3 2 := ⟨by norm_num, by norm_num, by norm_num⟩
  have hsob : HitsSobolevCokernel M₀.H 3 2 c₀ lam :=
    ((hCC.2 3 2 M₀ c₀ M₀.H 3 2 hadm).2 m lam hpert).mpr (hsmooth 3 2 M₀ c₀)
  have hF_cont : Continuous (fderiv ℝ b.F b.center) := (fderiv ℝ b.F b.center).continuous
  intro y
  let ζ : NormalizedSections J a.domain a.u := M.η y
  have hζ_sob : SobolevForm M₀.H 3 2 ζ := by
    have ht := (M.target ζ).mp ⟨y, rfl⟩
    exact ⟨ht.1, fun l i j => (ht.2 l i j).1⟩
  obtain ⟨v, hv_sob, e', w, hw_sm, hw_tend, hlin_tend⟩ := hsob ζ hζ_sob
  obtain ⟨u, hu⟩ := (M.source v).mpr hv_sob
  have hw_range : ∀ j, w j ∈ Set.range M.ξ := fun j => by
    obtain ⟨Hw, hHw⟩ := hw_sm j
    have hw_sm₁ : SmoothDirection a₁ (w j) :=
      ⟨repackCover (a₁ := unthickened (atlas := atlas) a) (a₂ := a₁) rfl HEq.rfl Hw, hHw⟩
    exact ChartLinearization.Main.mem_range_ξ_of_smoothDirection M (w j) hw_sm₁
  choose u_seq hu_seq using hw_range
  -- `u_seq → u` in `M.U`
  have hu_tend : Tendsto u_seq atTop (𝓝 u) := by
    rw [tendsto_iff_norm_sub_tendsto_zero]
    refine hw_tend.congr fun j => ?_
    change directionNorm M₀.H 3 2 (w j - v) = ‖u_seq j - u‖
    rw [M.snorm (u_seq j - u), map_sub, hu_seq j, hu]
    rfl
  -- Derivative in the `e`-direction gives `lam e'`
  let e'' : M.E := M.coeff.symm (fun _ => freeObstructionIncl F.Γ m e')
  have hye : M.η (fderiv ℝ b.F b.center (0, e'')) = lam e' := by
    have hM3 := ChartLinearization.Main.fderiv_snd_eq_pulled_sum (ha := rfl) M b e''
    rw [hM3, Fintype.sum_unique]
    change d.pulled a.domain a.u φ (M.coeff e'' ()) = lam e'
    have hcoeff : M.coeff e'' () = freeObstructionIncl F.Γ m e' :=
      congrFun (M.coeff.apply_symm_apply (fun _ => freeObstructionIncl F.Γ m e')) ()
    rw [hcoeff]
    exact hpull e'
  -- `fderiv b.F b.center (u_seq j, 0) → fderiv b.F b.center (u, 0)`
  have hlim₁ : Tendsto (fun j => fderiv ℝ b.F b.center (u_seq j, (0 : M.E))) atTop
      (𝓝 (fderiv ℝ b.F b.center (u, (0 : M.E)))) :=
    (hF_cont.comp (continuous_id.prod_mk continuous_const)).continuousAt.tendsto.comp hu_tend
  -- `fderiv b.F b.center (u_seq j, 0) → y - fderiv b.F b.center (0, e'')`
  have hlim₂ : Tendsto (fun j => fderiv ℝ b.F b.center (u_seq j, (0 : M.E))) atTop
      (𝓝 (y - fderiv ℝ b.F b.center ((0 : M.U), e''))) := by
    rw [tendsto_iff_norm_sub_tendsto_zero]
    refine hlin_tend.congr fun j => ?_
    let l₀ : NormalizedSections J (unthickened (atlas := atlas) a).domain
        (unthickened (atlas := atlas) a).u := ζ - lam e'
    change formNorm M₀.H 3 2 (linearizedDbar c₀ (w j) - l₀) =
      ‖fderiv ℝ b.F b.center (u_seq j, (0 : M.E)) - (y - fderiv ℝ b.F b.center ((0 : M.U), e''))‖
    rw [M.tnorm]
    have hη_eq :
        M.η (fderiv ℝ b.F b.center (u_seq j, (0 : M.E)) -
            (y - fderiv ℝ b.F b.center ((0 : M.U), e''))) =
        linearizedDbar c₀ (w j) - l₀ := by
      rw [map_sub, map_sub,
        ChartLinearization.Main.fderiv_fst_eq_linearizedDbar (ha := rfl) M b (u_seq j),
        hu_seq j, hye]
      rfl
    rw [hη_eq]
    rfl
  have hEq : fderiv ℝ b.F b.center (u, (0 : M.E)) = y - fderiv ℝ b.F b.center ((0 : M.U), e'') :=
    tendsto_nhds_unique hlim₁ hlim₂
  refine ⟨(u, e''), ?_⟩
  have hsplit : (u, e'') = (u, (0 : M.E)) + ((0 : M.U), e'') := by
    ext <;> simp
  rw [hsplit, map_add, hEq, sub_add_cancel]

end ImplicitAtlas.Impl.Full.GW.CoveringPoint.Main

end
