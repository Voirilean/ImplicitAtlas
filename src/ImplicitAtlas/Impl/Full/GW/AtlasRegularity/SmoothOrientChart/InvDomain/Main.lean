import ImplicitAtlas.Specs.Full.GW.SmoothOrientChartStages
import ImplicitAtlas.Impl.Full.WT.StableInput.Small
import ImplicitAtlas.Impl.Full.MC.SameDimensionOpen.Invariance

/-!
# XT3_GW_REG_SMOOTH_ORIENT_CHART_INV_DOMAIN

结合 `SameDimensionOpen.isOpen_image_of_injOn`（Brouwer 区域不变性）与局部欧氏 Hausdorff 性质，
将 `Par m` 的开集 `O` 到正则轨 `locus J β (FinFam data A)` 的连续单射 `ψ` 提升为
`PartialHomeomorph` 图 `e`。
-/

noncomputable section
open ImplicitAtlas.Full ImplicitAtlas.Full.GW ImplicitAtlas.Full.GW.Vertical
open ImplicitAtlas.Full.DM ImplicitAtlas.Full.GW.SmoothOrient
open ImplicitAtlas.Full.GW.SmoothOrient.ChartStages
open ImplicitAtlas.Full.GW.AtlasRegularityStages
open Set Topology Filter

namespace ImplicitAtlas.Impl.Full.GW.AtlasRegularity.SmoothOrientChart.InvDomain.Main

section Small
variable {g n : ℕ} {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V]
  {X : Type} [TopologicalSpace X] [ChartedSpace V X] {W : ClosedSymplectic V X}
  {atlas : ThickeningAtlas} {J : TameJ W} {β : H₂ X}
  {ι : Type} [Fintype ι] {α : ι → ThickeningDatum g n atlas J}

private theorem small_thickened : Small.{0} (ThickenedMapSpace J β α) := by
  classical
  let Code : Type := Σ c : ImplicitAtlas.Full.WT.CurveCode g n,
    (c.T → X) × (∀ i, c.T → (α i).C) × Coeff α
  let encode : ThickenedMapSpace J β α → Code := fun x =>
    let a := Quotient.out x
    let hc := ImplicitAtlas.Full.WT.exists_code a.val.domain
    let e := hc.choose_spec.some
    ⟨hc.choose, fun y => a.val.u (e.hom.symm y), fun i y => a.val.φ i (e.hom.symm y), a.val.param⟩
  have h_iso : ∀ {a b : StableThickened J β α} {ca cb : ImplicitAtlas.Full.WT.CurveCode g n}
      (ea : MarkedCurve.Iso a.val.domain ca.curve) (eb : MarkedCurve.Iso b.val.domain cb.curve),
      (⟨ca, fun y => a.val.u (ea.hom.symm y), fun i y => a.val.φ i (ea.hom.symm y),
          a.val.param⟩ : Code) =
        ⟨cb, fun y => b.val.u (eb.hom.symm y), fun i y => b.val.φ i (eb.hom.symm y),
          b.val.param⟩ →
      Nonempty (ThickenedMap.Iso a.val b.val) := by
    intro a b ca cb ea eb h
    obtain ⟨rfl, h2⟩ := Sigma.mk.inj_iff.mp h
    have h3 := eq_of_heq h2
    simp only [Prod.mk.injEq] at h3
    obtain ⟨hu, hφ, hp⟩ := h3
    refine ⟨{
      hom := ea.trans eb.symm
      u_eq := fun z => ?_
      φ_eq := fun i z => ?_
      param_eq := fun i => congrFun hp i }⟩
    · have hz := congrFun hu (ea.hom z)
      rw [Equiv.symm_apply_apply] at hz
      exact hz
    · have hz := congrFun (congrFun hφ i) (ea.hom z)
      rw [Equiv.symm_apply_apply] at hz
      exact hz
  refine small_of_injective (f := encode) fun x y hxy => ?_
  have h := h_iso (ImplicitAtlas.Full.WT.exists_code (Quotient.out x).val.domain).choose_spec.some
    (ImplicitAtlas.Full.WT.exists_code (Quotient.out y).val.domain).choose_spec.some hxy
  calc x = Quotient.mk _ (Quotient.out x) := (Quotient.out_eq x).symm
    _ = Quotient.mk _ (Quotient.out y) := Quotient.sound h
    _ = y := Quotient.out_eq y

end Small

private theorem partialHomeomorph_of_locallyEuclidean
    {Z : Type*} [TopologicalSpace Z] [T2Space Z] [Small.{0} Z]
    {m : ℕ}
    (hLoc : ∀ (Y : Type) [TopologicalSpace Y] (_ : Z ≃ₜ Y),
      AN.LocallyEuclideanOfDimension (Set.univ : Set Y) m)
    (x : Z) (O : Set (Par m)) (ψ : Par m → Z)
    (hO : IsOpen O) (h0 : (0 : Par m) ∈ O) (hψ0 : ψ 0 = x)
    (hcont : ContinuousOn ψ O) (hinj : Set.InjOn ψ O) :
    ∃ e : PartialHomeomorph Z (Par m),
      x ∈ e.source ∧ e.target ⊆ O ∧ ∀ v ∈ e.target, e.symm v = ψ v := by
  classical
  let Y : Type := Shrink.{0} Z
  let qEquiv : Z ≃ Y := equivShrink Z
  letI : TopologicalSpace Y := TopologicalSpace.induced qEquiv.symm inferInstance
  let q : Z ≃ₜ Y :=
    { toEquiv := qEquiv
      continuous_toFun := continuous_induced_rng.mpr (by
        change Continuous (fun z : Z => qEquiv.symm (qEquiv z))
        simpa using continuous_id)
      continuous_invFun := continuous_induced_dom }
  obtain ⟨U, hU_open, hqxU, _, ⟨φ⟩⟩ := hLoc Y q (q x) (Set.mem_univ _)
  let U_Z : Set Z := q ⁻¹' U
  have hUZ_open : IsOpen U_Z := hU_open.preimage q.continuous
  have hxUZ : x ∈ U_Z := hqxU
  let qU : ↥U_Z ≃ₜ ↥U :=
    { toFun := fun z => ⟨q z.1, z.2⟩
      invFun := fun y => ⟨q.symm y.1, by change q (q.symm y.1) ∈ U; rw [q.apply_symm_apply]; exact y.2⟩
      left_inv := fun z => Subtype.ext (q.symm_apply_apply z.1)
      right_inv := fun y => Subtype.ext (q.apply_symm_apply y.1)
      continuous_toFun := (q.continuous.comp continuous_subtype_val).subtype_mk _
      continuous_invFun := (q.symm.continuous.comp continuous_subtype_val).subtype_mk
        (fun y => by change q (q.symm y.1) ∈ U; rw [q.apply_symm_apply]; exact y.2) }
  let φ_Z : ↥U_Z ≃ₜ Par m := qU.trans φ
  let W : Set (Par m) := O ∩ ψ ⁻¹' U_Z
  have hW_open : IsOpen W := by
    rw [isOpen_iff_mem_nhds]
    intro v hv
    exact Filter.inter_mem (hO.mem_nhds hv.1)
      ((hcont.continuousAt (hO.mem_nhds hv.1)).preimage_mem_nhds (hUZ_open.mem_nhds hv.2))
  have h0W : (0 : Par m) ∈ W := ⟨h0, by simpa [hψ0] using hxUZ⟩
  obtain ⟨ε, hε, hεW⟩ := Metric.isOpen_iff.mp hW_open 0 h0W
  let r : ℝ := ε / 2
  have hr : 0 < r := half_pos hε
  let K : Set (Par m) := Metric.closedBall 0 r
  let B : Set (Par m) := Metric.ball 0 r
  have hBK : B ⊆ K := Metric.ball_subset_closedBall
  have hKW : K ⊆ W := fun v hv => hεW (by
    rw [Metric.mem_ball]
    exact lt_of_le_of_lt (Metric.mem_closedBall.mp hv) (half_lt_self hε))
  have hKO : K ⊆ O := hKW.trans Set.inter_subset_left
  have hKU : ∀ v ∈ K, ψ v ∈ U_Z := fun v hv => (hKW hv).2
  -- By invariance of domain in ℝ^m, ψ '' B is open in Z.
  let E : Par m ≃ₜ (Fin m → ℝ) := (EuclideanSpace.equiv (Fin m) ℝ).toHomeomorph
  let W_fin : Set (Fin m → ℝ) := E '' B
  have hWfin_open : IsOpen W_fin := E.isOpenMap _ Metric.isOpen_ball
  have hE_mem : ∀ u ∈ W_fin, E.symm u ∈ B := by
    rintro _ ⟨v, hv, rfl⟩
    simpa using hv
  let g : (Fin m → ℝ) → (Fin m → ℝ) := fun u =>
    if h : ψ (E.symm u) ∈ U_Z then E (φ_Z ⟨ψ (E.symm u), h⟩) else 0
  have hg_cont : ContinuousOn g W_fin := by
    rw [continuousOn_iff_continuous_restrict]
    have hψ_sub : Continuous (fun u : ↥W_fin => ψ (E.symm u.1)) := by
      have hc : ContinuousOn (fun u : Fin m → ℝ => ψ (E.symm u)) W_fin :=
        hcont.comp E.symm.continuous.continuousOn (fun u hu => hKO (hBK (hE_mem u hu)))
      exact continuousOn_iff_continuous_restrict.mp hc
    let f_sub : ↥W_fin → ↥U_Z := fun u => ⟨ψ (E.symm u.1), hKU _ (hBK (hE_mem u.1 u.2))⟩
    have hf_sub : Continuous f_sub := hψ_sub.subtype_mk _
    have hcomp : Continuous (fun u : ↥W_fin => E (φ_Z (f_sub u))) :=
      E.continuous.comp (φ_Z.continuous.comp hf_sub)
    refine hcomp.congr fun u => ?_
    change E (φ_Z ⟨ψ (E.symm u.1), _⟩) = g u.1
    simp only [g, dif_pos (hKU _ (hBK (hE_mem u.1 u.2)))]
  have hg_inj : Set.InjOn g W_fin := by
    intro u₁ hu₁ u₂ hu₂ hEq
    have h1 : ψ (E.symm u₁) ∈ U_Z := hKU _ (hBK (hE_mem u₁ hu₁))
    have h2 : ψ (E.symm u₂) ∈ U_Z := hKU _ (hBK (hE_mem u₂ hu₂))
    simp only [g, dif_pos h1, dif_pos h2] at hEq
    have hφeq := congrArg Subtype.val (φ_Z.injective (E.injective hEq))
    exact E.symm.injective (hinj (hKO (hBK (hE_mem u₁ hu₁))) (hKO (hBK (hE_mem u₂ hu₂))) hφeq)
  have hg_open : IsOpen (g '' W_fin) :=
    ImplicitAtlas.Impl.Full.MC.SameDimensionOpen.isOpen_image_of_injOn hWfin_open g hg_cont hg_inj
  have hψB_eq : ψ '' B = Subtype.val '' (φ_Z ⁻¹' (E ⁻¹' (g '' W_fin))) := by
    ext y
    constructor
    · rintro ⟨v, hv, rfl⟩
      have hvU : ψ v ∈ U_Z := hKU v (hBK hv)
      refine ⟨⟨ψ v, hvU⟩, ?_, rfl⟩
      refine ⟨E v, ⟨v, hv, rfl⟩, ?_⟩
      simp only [g, E.symm_apply_apply, dif_pos hvU]
    · rintro ⟨⟨y, hyU⟩, ⟨u, hu, hgu⟩, rfl⟩
      obtain ⟨v, hv, rfl⟩ := hu
      have hvU : ψ v ∈ U_Z := hKU v (hBK hv)
      simp only [g, E.symm_apply_apply, dif_pos hvU] at hgu
      have heq : ψ v = y := congrArg Subtype.val (φ_Z.injective (E.injective hgu))
      exact ⟨v, hv, heq⟩
  have hψB_open : IsOpen (ψ '' B) := by
    rw [hψB_eq]
    exact hUZ_open.isOpenMap_subtype_val _ ((hg_open.preimage E.continuous).preimage φ_Z.continuous)
  -- Compact-to-T2 homeomorphism on closedBall 0 r gives continuity of the inverse on ψ '' B.
  haveI : CompactSpace ↥K := isCompact_iff_compactSpace.mp (isCompact_closedBall 0 r)
  let ψK : ↥K → ↥(ψ '' K) := fun v => ⟨ψ v.1, ⟨v.1, v.2, rfl⟩⟩
  have hψK_cont : Continuous ψK :=
    (continuousOn_iff_continuous_restrict.mp (hcont.mono hKO)).subtype_mk _
  have hψK_bij : Function.Bijective ψK :=
    ⟨fun a b hab => Subtype.ext (hinj (hKO a.2) (hKO b.2) (congrArg Subtype.val hab)),
     fun ⟨_, v, hv, hy⟩ => ⟨⟨v, hv⟩, Subtype.ext hy⟩⟩
  let eK : ↥K ≃ ↥(ψ '' K) := Equiv.ofBijective ψK hψK_bij
  let hK : ↥K ≃ₜ ↥(ψ '' K) := Continuous.homeoOfEquivCompactToT2 (f := eK) hψK_cont
  have hK_symm_apply : ∀ v (hv : v ∈ K), (hK.symm ⟨ψ v, ⟨v, hv, rfl⟩⟩).1 = v := by
    intro v hv
    have := hK.symm_apply_apply ⟨v, hv⟩
    exact congrArg Subtype.val this
  let toFun : Z → Par m := fun y =>
    if h : y ∈ ψ '' K then (hK.symm ⟨y, h⟩).1 else 0
  have htoFun_ψ : ∀ v ∈ B, toFun (ψ v) = v := by
    intro v hv
    have hvK : v ∈ K := hBK hv
    have hmem : ψ v ∈ ψ '' K := ⟨v, hvK, rfl⟩
    simp only [toFun, dif_pos hmem]
    exact hK_symm_apply v hvK
  have htoFun_cont : ContinuousOn toFun (ψ '' B) := by
    rw [continuousOn_iff_continuous_restrict]
    let incl : ↥(ψ '' B) → ↥(ψ '' K) := fun y =>
      ⟨y.1, Set.image_mono hBK y.2⟩
    have hincl : Continuous incl := continuous_subtype_val.subtype_mk _
    have hcomp : Continuous (fun y : ↥(ψ '' B) => (hK.symm (incl y)).1) :=
      continuous_subtype_val.comp (hK.symm.continuous.comp hincl)
    refine hcomp.congr fun y => ?_
    change (hK.symm ⟨y.1, _⟩).1 = toFun y.1
    simp only [toFun, dif_pos (Set.image_mono hBK y.2)]
  let e : PartialHomeomorph Z (Par m) :=
    { toFun := toFun
      invFun := ψ
      source := ψ '' B
      target := B
      map_source' := by
        rintro _ ⟨v, hv, rfl⟩
        rw [htoFun_ψ v hv]
        exact hv
      map_target' := fun v hv => ⟨v, hv, rfl⟩
      left_inv' := by
        rintro _ ⟨v, hv, rfl⟩
        rw [htoFun_ψ v hv]
      right_inv' := fun v hv => htoFun_ψ v hv
      open_source := hψB_open
      open_target := Metric.isOpen_ball
      continuousOn_toFun := htoFun_cont
      continuousOn_invFun := hcont.mono (hBK.trans hKO) }
  exact ⟨e, ⟨0, Metric.mem_ball_self hr, hψ0⟩, hBK.trans hKO, fun _ _ => rfl⟩

/-- 主定理：由区域不变性与局部欧氏 Hausdorff 性质将连续单射提升为 `PartialHomeomorph` 图。 -/
theorem proved : InvarianceOfDomainChart := by
  intro V X _ _ _ _ W atlas J β D g n _ _ Idx _ data _ _ _ c _ τ _ hT2 A
  letI := τ A
  haveI : T2Space (ThickenedMapSpace J β (FinFam data A)) := hT2 A
  haveI : Small.{0} (ThickenedMapSpace J β (FinFam data A)) := small_thickened
  intro _ _ _ _ _ hLoc x O ψ hO h0 hψ0 hcont hinj
  exact partialHomeomorph_of_locallyEuclidean hLoc x O ψ hO h0 hψ0 hcont hinj

end ImplicitAtlas.Impl.Full.GW.AtlasRegularity.SmoothOrientChart.InvDomain.Main
end
