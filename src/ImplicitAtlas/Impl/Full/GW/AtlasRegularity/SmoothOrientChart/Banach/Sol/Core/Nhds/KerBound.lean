import ImplicitAtlas.Specs.Full.GW.SmoothOrientBanachCoreStages
import ImplicitAtlas.Impl.Full.WT.StableInput.Small
import ImplicitAtlas.Impl.Full.MC.SameDimensionOpen.Invariance
import ImplicitAtlas.Impl.Full.GW.AtlasRegularity.SmoothOrientChart.Banach.Sol.Fred.SubmersionEmbed
import ImplicitAtlas.Impl.Full.GW.AtlasRegularity.SmoothOrientChart.IFT.BanachIFT

/-!
# Surjectivity, Finite-Dimensionality, and Upper Dimension Bound for `SmoothBanachOperator`
-/

noncomputable section

open scoped ContDiff Topology
open ImplicitAtlas.Full ImplicitAtlas.Full.GW ImplicitAtlas.Full.GW.Vertical
open ImplicitAtlas.Full.DM ImplicitAtlas.Full.GW.SmoothOrient
open ImplicitAtlas.Full.GW.SmoothOrient.BanachCoreStages
open ImplicitAtlas.Impl.Full.GW.AtlasRegularity.SmoothOrientChart.Banach.Sol.Fred
open ImplicitAtlas.Impl.Full.GW.AtlasRegularity.SmoothOrientChart.IFT
open Set Filter

namespace ImplicitAtlas.Impl.Full.GW.AtlasRegularity.SmoothOrientChart.Banach.Sol.Core.Nhds.KerBound

section Helpers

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

/-- Vertical restriction of `fderiv ℝ op.F 0` is already surjective. -/
theorem surj_fderiv_vert [τR : TopologicalSpace ↥(locus J β α)]
    {x : ↥(locus J β α)} {setup : SmoothSliceSetup x} {triv : SmoothFibreTriv setup}
    (op : SmoothBanachOperator setup triv) :
    Function.Surjective (fun v : setup.M.U × setup.M.E => fderiv ℝ op.F 0 (0, v)) := by
  rintro ⟨y, z⟩
  obtain ⟨u₁, hu₁⟩ := op.F_vert_inc_surj z
  dsimp only at hu₁
  let y₁ : setup.M.Y := (fderiv ℝ op.F 0 (0, u₁, 0)).1
  obtain ⟨⟨⟨u₂, e₂⟩, hv₂⟩, hch⟩ := setup.vert_surj (y - y₁)
  dsimp only at hch
  have h2_pde : (fderiv ℝ op.F 0 (0, u₂, e₂)).1 = y - y₁ := by
    rw [op.F_vert_pde u₂ e₂]
    exact hch
  have h2_inc : (fderiv ℝ op.F 0 (0, u₂, e₂)).2 = 0 := by
    rw [op.F_vert_inc_indep u₂ e₂]
    exact (op.F_vert_inc_ker u₂).mpr hv₂
  refine ⟨(u₁ + u₂, e₂), ?_⟩
  dsimp only
  have hadd : ((0 : BaseModel g (n + setup.S.stab.ℓ)), u₁ + u₂, e₂) =
      ((0 : BaseModel g (n + setup.S.stab.ℓ)), u₁, 0) + (0, u₂, e₂) := by
    ext <;> simp
  rw [hadd, map_add]
  apply Prod.ext
  · change y₁ + (fderiv ℝ op.F 0 (0, u₂, e₂)).1 = y
    rw [h2_pde]
    abel
  · change (fderiv ℝ op.F 0 (0, u₁, 0)).2 + (fderiv ℝ op.F 0 (0, u₂, e₂)).2 = z
    rw [hu₁, h2_inc, add_zero]

theorem surj_fderiv_op [τR : TopologicalSpace ↥(locus J β α)]
    {x : ↥(locus J β α)} {setup : SmoothSliceSetup x} {triv : SmoothFibreTriv setup}
    (op : SmoothBanachOperator setup triv) :
    Function.Surjective (fderiv ℝ op.F 0) := by
  intro y
  obtain ⟨v, hv⟩ := surj_fderiv_vert op y
  exact ⟨(0, v), hv⟩

end Helpers

/-- Invariance of dimension inequality via Brouwer's invariance of domain. -/
private theorem le_of_continuousOn_injOn {a b : ℕ} {W : Set (Fin a → ℝ)}
    (hW_open : IsOpen W) (hW_ne : W.Nonempty)
    (g : (Fin a → ℝ) → (Fin b → ℝ)) (hg_cont : ContinuousOn g W) (hg_inj : Set.InjOn g W) :
    a ≤ b := by
  by_contra hlt
  push_neg at hlt
  let pad : (Fin b → ℝ) → (Fin a → ℝ) := fun y i =>
    if hi : i.val < b then y ⟨i.val, hi⟩ else 0
  have hpad_cont : Continuous pad := by
    refine continuous_pi fun i => ?_
    by_cases hi : i.val < b
    · simp only [pad, dif_pos hi]
      exact continuous_apply (⟨i.val, hi⟩ : Fin b)
    · simp only [pad, dif_neg hi]
      exact continuous_const
  have hpad_inj : Function.Injective pad := by
    intro y₁ y₂ h
    ext j
    let j' : Fin a := ⟨j.val, lt_trans j.isLt hlt⟩
    have hj := congrFun h j'
    simpa [pad, j', j.isLt] using hj
  have hopen : IsOpen ((pad ∘ g) '' W) :=
    ImplicitAtlas.Impl.Full.MC.SameDimensionOpen.isOpen_image_of_injOn hW_open (pad ∘ g)
      (hpad_cont.comp_continuousOn hg_cont) (hpad_inj.injOn.comp hg_inj (mapsTo_image g W))
  obtain ⟨u₀, hu₀⟩ := hW_ne
  have hmem : (pad ∘ g) u₀ ∈ (pad ∘ g) '' W := ⟨u₀, hu₀, rfl⟩
  obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.mp hopen _ hmem
  let j₀ : Fin a := ⟨b, hlt⟩
  let z₁ : Fin a → ℝ := Function.update ((pad ∘ g) u₀) j₀ (ε / 2)
  have hz₁_ball : z₁ ∈ Metric.ball ((pad ∘ g) u₀) ε := by
    rw [Metric.mem_ball, dist_pi_lt_iff hε]
    intro i
    by_cases hi : i = j₀
    · subst hi
      simp only [z₁, Function.update_self, Function.comp_apply, pad, j₀, lt_irrefl, ↓reduceDIte,
        dist_zero_right, Real.norm_of_nonneg (half_pos hε).le]
      exact half_lt_self hε
    · simp only [z₁, Function.update_of_ne hi, dist_self]
      exact hε
  obtain ⟨u₁, _, hu₁⟩ := hball hz₁_ball
  have hval := congrFun hu₁ j₀
  simp only [z₁, Function.update_self, Function.comp_apply, pad, j₀, lt_irrefl, ↓reduceDIte] at hval
  linarith

/-- Any continuous injection from a nonempty open set `W ⊆ ℝ^a` into `{w ∈ op.B | op.F w = 0}`
landing inside a sufficiently small ball around `0` forces `a ≤ m`. -/
private theorem le_dim_of_zero_locus_embed {g n : ℕ} {V : Type} [NormedAddCommGroup V]
    [NormedSpace ℝ V] {X : Type} [TopologicalSpace X] [ChartedSpace V X]
    {W_s : ClosedSymplectic V X} {atlas : ThickeningAtlas} {J : TameJ W_s} {β : H₂ X}
    {ι : Type} [Fintype ι] {α : ι → ThickeningDatum g n atlas J}
    [τR : TopologicalSpace ↥(locus J β α)] {m a : ℕ}
    (hLoc : ∀ (Y : Type) [TopologicalSpace Y] (_ : ↥(locus J β α) ≃ₜ Y),
      AN.LocallyEuclideanOfDimension (Set.univ : Set Y) m)
    {x : ↥(locus J β α)} {setup : SmoothSliceSetup x} {triv : SmoothFibreTriv setup}
    (op : SmoothBanachOperator setup triv)
    (h_embed : ∀ δ₁ : ℝ, 0 < δ₁ →
      ∃ (W : Set (Fin a → ℝ)) (γ : (Fin a → ℝ) → BaseModel g (n + setup.S.stab.ℓ) × setup.M.U × setup.M.E),
        IsOpen W ∧ W.Nonempty ∧
        (∀ v ∈ W, γ v ∈ Metric.closedBall 0 δ₁ ∧ γ v ∈ op.B ∧ op.F (γ v) = 0) ∧
        ContinuousOn γ W ∧ Set.InjOn γ W) :
    a ≤ m := by
  classical
  haveI : Small.{0} (ThickenedMapSpace J β α) := small_thickened
  let Z := ↥(locus J β α)
  let Y : Type := Shrink.{0} Z
  let qEquiv : Z ≃ Y := equivShrink Z
  letI : TopologicalSpace Y := TopologicalSpace.induced qEquiv.symm τR
  let q : Z ≃ₜ Y :=
    { toEquiv := qEquiv
      continuous_toFun := continuous_induced_rng.mpr (by
        change Continuous (fun z : Z => qEquiv.symm (qEquiv z))
        simpa using continuous_id)
      continuous_invFun := continuous_induced_dom }
  obtain ⟨U_Y, hUY_open, hqxU, _, ⟨φ⟩⟩ := hLoc Y q (q x) (Set.mem_univ _)
  let U_Z : Set Z := q ⁻¹' U_Y
  have hUZ_open : @IsOpen Z τR U_Z := hUY_open.preimage q.continuous
  have hxUZ : x ∈ U_Z := hqxU
  let qU : ↥U_Z ≃ₜ ↥U_Y :=
    { toFun := fun z => ⟨q z.1, z.2⟩
      invFun := fun y => ⟨q.symm y.1, by
        change q (q.symm y.1) ∈ U_Y; rw [q.apply_symm_apply]; exact y.2⟩
      left_inv := fun z => Subtype.ext (q.symm_apply_apply z.1)
      right_inv := fun y => Subtype.ext (q.apply_symm_apply y.1)
      continuous_toFun := (q.continuous.comp continuous_subtype_val).subtype_mk _
      continuous_invFun := (q.symm.continuous.comp continuous_subtype_val).subtype_mk
        (fun y => by change q (q.symm y.1) ∈ U_Y; rw [q.apply_symm_apply]; exact y.2) }
  let φ_Z : ↥U_Z ≃ₜ SmoothOrient.Par m := qU.trans φ
  letI : TopologicalSpace (ThickenedMapSpace J β α) := setup.τ
  obtain ⟨h0_mod, U_S, V', hUS_open, hV'_open, hc_mem, f_comp, hf_center, _⟩ := setup.S_comp
  have hUZ_sub : @IsOpen Z (@instTopologicalSpaceSubtype _ (· ∈ locus J β α) setup.τ) U_Z := by
    rwa [← setup.τ_sub]
  rw [isOpen_induced_iff] at hUZ_sub
  obtain ⟨W_open, hWopen_open, hWopen_eq⟩ := hUZ_sub
  obtain ⟨V₀, hV₀_sub, hV₀_open, hxV₀⟩ := mem_nhds_iff.mp setup.locus_nhds
  let V₁ : Set (ThickenedMapSpace J β α) := V' ∩ V₀ ∩ W_open
  have hV₁_open : @IsOpen _ setup.τ V₁ := (hV'_open.inter hV₀_open).inter hWopen_open
  have hxV₁ : x.val ∈ V₁ := by
    refine ⟨⟨?_, hxV₀⟩, ?_⟩
    · rw [← hf_center]
      exact (f_comp ⟨⟨setup.S.center, h0_mod⟩, hc_mem⟩).2
    · have : x ∈ Subtype.val ⁻¹' W_open := by rw [hWopen_eq]; exact hxUZ
      exact this
  let U₁_sub : Set ↥U_S := (fun z : ↥U_S => (f_comp z).val) ⁻¹' V₁
  have hU₁_sub_open : IsOpen U₁_sub :=
    hV₁_open.preimage (continuous_subtype_val.comp f_comp.continuous)
  let U₁ : Set setup.S.Solutions := Subtype.val '' U₁_sub
  have hU₁_open : IsOpen U₁ :=
    hUS_open.isOpenMap_subtype_val U₁_sub hU₁_sub_open
  have hU₁_center : (⟨setup.S.center, h0_mod⟩ : setup.S.Solutions) ∈ U₁ :=
    ⟨⟨⟨setup.S.center, h0_mod⟩, hc_mem⟩, by simpa [U₁_sub, hf_center] using hxV₁, rfl⟩
  rw [isOpen_induced_iff] at hU₁_open
  obtain ⟨U_tup, hUtup_open, hUtup_eq⟩ := hU₁_open
  have hcenter_tup : setup.S.center ∈ U_tup := by
    have : (⟨setup.S.center, h0_mod⟩ : setup.S.Solutions) ∈ Subtype.val ⁻¹' U_tup := by
      rw [hUtup_eq]; exact hU₁_center
    exact this
  have h0_zero : (0 : BaseModel g (n + setup.S.stab.ℓ) × setup.M.U × setup.M.E) ∈
      {w ∈ op.B | op.F w = 0} := ⟨op.zero_mem_B, op.F_zero⟩
  have hcont_at : ContinuousWithinAt op.toTuple {w ∈ op.B | op.F w = 0} 0 :=
    op.toTuple_continuousOn 0 h0_zero
  have hpre_nhds : op.toTuple ⁻¹' U_tup ∈ 𝓝[{w ∈ op.B | op.F w = 0}] 0 :=
    hcont_at (hUtup_open.mem_nhds (by simpa [op.toTuple_zero] using hcenter_tup))
  rw [Metric.mem_nhdsWithin_iff] at hpre_nhds
  obtain ⟨δ₂, hδ₂_pos, hδ₂_sub⟩ := hpre_nhds
  let δ₁ : ℝ := δ₂ / 2
  have hδ₁_pos : 0 < δ₁ := half_pos hδ₂_pos
  have hδ₁_tup : ∀ w, w ∈ Metric.closedBall 0 δ₁ → w ∈ op.B → op.F w = 0 → op.toTuple w ∈ U_tup := by
    intro w hwδ hwB hwF
    have hwball : w ∈ Metric.ball 0 δ₂ := by
      rw [Metric.mem_ball]
      exact lt_of_le_of_lt (Metric.mem_closedBall.mp hwδ) (half_lt_self hδ₂_pos)
    exact hδ₂_sub ⟨hwball, hwB, hwF⟩
  obtain ⟨W_dom, γ, hW_open, hW_ne, hγ_mem, hγ_cont, hγ_inj⟩ := h_embed δ₁ hδ₁_pos
  have hmem_all : ∀ v ∈ W_dom,
      ∃ (hmod : (op.toTuple (γ v)).IsModuliPoint setup.S.input)
        (hU : (⟨op.toTuple (γ v), hmod⟩ : setup.S.Solutions) ∈ U_S)
        (hloc : (f_comp ⟨⟨op.toTuple (γ v), hmod⟩, hU⟩).val ∈ locus J β α),
        (⟨(f_comp ⟨⟨op.toTuple (γ v), hmod⟩, hU⟩).val, hloc⟩ : Z) ∈ U_Z := by
    intro v hv
    obtain ⟨hδ, hB, hF⟩ := hγ_mem v hv
    have hmod : (op.toTuple (γ v)).IsModuliPoint setup.S.input := (op.toTuple_moduli_iff (γ v) hB).mpr hF
    have htup : op.toTuple (γ v) ∈ U_tup := hδ₁_tup (γ v) hδ hB hF
    have hU₁_mem : (⟨op.toTuple (γ v), hmod⟩ : setup.S.Solutions) ∈ U₁ := by
      rw [← hUtup_eq]; exact htup
    rcases hU₁_mem with ⟨⟨z, hzU⟩, hzV₁, hzEq⟩
    have hU : (⟨op.toTuple (γ v), hmod⟩ : setup.S.Solutions) ∈ U_S := by
      rw [← hzEq]; exact hzU
    have hV₁_mem : (f_comp ⟨⟨op.toTuple (γ v), hmod⟩, hU⟩).val ∈ V₁ := by
      have : (⟨⟨op.toTuple (γ v), hmod⟩, hU⟩ : ↥U_S) = ⟨z, hzU⟩ := Subtype.ext hzEq.symm
      rw [this]
      exact hzV₁
    have hloc : (f_comp ⟨⟨op.toTuple (γ v), hmod⟩, hU⟩).val ∈ locus J β α := hV₀_sub hV₁_mem.1.2
    have hUZ_mem : (⟨(f_comp ⟨⟨op.toTuple (γ v), hmod⟩, hU⟩).val, hloc⟩ : Z) ∈ U_Z := by
      rw [← hWopen_eq]
      exact hV₁_mem.2
    exact ⟨hmod, hU, hloc, hUZ_mem⟩
  let E_m : SmoothOrient.Par m ≃ₜ (Fin m → ℝ) := (EuclideanSpace.equiv (Fin m) ℝ).toHomeomorph
  let g_map : (Fin a → ℝ) → (Fin m → ℝ) := fun v =>
    if hv : v ∈ W_dom then
      let h := hmem_all v hv
      E_m (φ_Z ⟨⟨(f_comp ⟨⟨op.toTuple (γ v), h.choose⟩, h.choose_spec.choose⟩).val,
        h.choose_spec.choose_spec.choose⟩, h.choose_spec.choose_spec.choose_spec⟩)
    else 0
  have hg_cont : ContinuousOn g_map W_dom := by
    rw [continuousOn_iff_continuous_restrict]
    have hγ_sub : Continuous (fun v : ↥W_dom => op.toTuple (γ v.1)) :=
      continuousOn_iff_continuous_restrict.mp
        (op.toTuple_continuousOn.comp hγ_cont
          (fun v hv => ⟨(hγ_mem v hv).2.1, (hγ_mem v hv).2.2⟩))
    let f1 : ↥W_dom → ↥U_S := fun v =>
      let h := hmem_all v.1 v.2
      ⟨⟨op.toTuple (γ v.1), h.choose⟩, h.choose_spec.choose⟩
    have hf1_cont : Continuous f1 := (hγ_sub.subtype_mk _).subtype_mk _
    let f2 : ↥W_dom → Z := fun v =>
      let h := hmem_all v.1 v.2
      ⟨(f_comp (f1 v)).val, h.choose_spec.choose_spec.choose⟩
    have hf2_cont : @Continuous ↥W_dom Z _ τR f2 := by
      rw [setup.τ_sub]
      exact (continuous_subtype_val.comp (f_comp.continuous.comp hf1_cont)).subtype_mk _
    let f3 : ↥W_dom → ↥U_Z := fun v => ⟨f2 v, (hmem_all v.1 v.2).choose_spec.choose_spec.choose_spec⟩
    have hf3_cont : Continuous f3 := hf2_cont.subtype_mk _
    have hcomp : Continuous (fun v : ↥W_dom => E_m (φ_Z (f3 v))) :=
      E_m.continuous.comp (φ_Z.continuous.comp hf3_cont)
    refine hcomp.congr fun v => ?_
    show E_m (φ_Z (f3 v)) = g_map v.1
    simp only [g_map, dif_pos v.2, f3, f2, f1]
  have hg_inj : Set.InjOn g_map W_dom := by
    intro v₁ hv₁ v₂ hv₂ hEq
    simp only [g_map, dif_pos hv₁, dif_pos hv₂] at hEq
    have hZeq := congrArg Subtype.val (φ_Z.injective (E_m.injective hEq))
    have hVeq : f_comp ⟨⟨op.toTuple (γ v₁), (hmem_all v₁ hv₁).choose⟩,
          (hmem_all v₁ hv₁).choose_spec.choose⟩ =
        f_comp ⟨⟨op.toTuple (γ v₂), (hmem_all v₂ hv₂).choose⟩,
          (hmem_all v₂ hv₂).choose_spec.choose⟩ :=
      Subtype.ext (congrArg (fun z : Z => z.val) hZeq)
    have hUeq := f_comp.injective hVeq
    have hteq : op.toTuple (γ v₁) = op.toTuple (γ v₂) :=
      congrArg (fun z : ↥U_S => z.val.val) hUeq
    have hγeq : γ v₁ = γ v₂ :=
      op.toTuple_injOn ⟨(hγ_mem v₁ hv₁).2.1, (hγ_mem v₁ hv₁).2.2⟩
        ⟨(hγ_mem v₂ hv₂).2.1, (hγ_mem v₂ hv₂).2.2⟩ hteq
    exact hγ_inj hv₁ hv₂ hγeq
  exact le_of_continuousOn_injOn hW_open hW_ne g_map hg_cont hg_inj

theorem finDim_ker_op {g n : ℕ} {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V]
    {X : Type} [TopologicalSpace X] [ChartedSpace V X] {W : ClosedSymplectic V X}
    {atlas : ThickeningAtlas} {J : TameJ W} {β : H₂ X}
    {ι : Type} [Fintype ι] {α : ι → ThickeningDatum g n atlas J}
    [τR : TopologicalSpace ↥(locus J β α)] {m : ℕ}
    (hLoc : ∀ (Y : Type) [TopologicalSpace Y] (_ : ↥(locus J β α) ≃ₜ Y),
      AN.LocallyEuclideanOfDimension (Set.univ : Set Y) m)
    {x : ↥(locus J β α)} {setup : SmoothSliceSetup x} {triv : SmoothFibreTriv setup}
    (op : SmoothBanachOperator setup triv)
    (hsurj : Function.Surjective (fderiv ℝ op.F 0)) :
    FiniteDimensional ℝ (LinearMap.ker (fderiv ℝ op.F 0)) := by
  by_contra hinf
  have hle : m + 1 ≤ m := le_dim_of_zero_locus_embed hLoc op fun δ₁ hδ₁ => by
    obtain ⟨r, γ, hr_pos, hγ_mem, hγ_cont, hγ_inj⟩ :=
      exists_continuousOn_injOn_zero_locus op.isOpen_B op.zero_mem_B op.F_zero op.contDiffOn_F
        hsurj hinf (m + 1) δ₁ hδ₁
    exact ⟨Metric.ball 0 r, γ, Metric.isOpen_ball, ⟨0, Metric.mem_ball_self hr_pos⟩,
      fun v hv => hγ_mem v (Metric.ball_subset_closedBall hv),
      hγ_cont.mono Metric.ball_subset_closedBall,
      hγ_inj.mono Metric.ball_subset_closedBall⟩
  omega

theorem finrank_ker_le_op {g n : ℕ} {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V]
    {X : Type} [TopologicalSpace X] [ChartedSpace V X] {W : ClosedSymplectic V X}
    {atlas : ThickeningAtlas} {J : TameJ W} {β : H₂ X}
    {ι : Type} [Fintype ι] {α : ι → ThickeningDatum g n atlas J}
    [τR : TopologicalSpace ↥(locus J β α)] {m : ℕ}
    (hLoc : ∀ (Y : Type) [TopologicalSpace Y] (_ : ↥(locus J β α) ≃ₜ Y),
      AN.LocallyEuclideanOfDimension (Set.univ : Set Y) m)
    {x : ↥(locus J β α)} {setup : SmoothSliceSetup x} {triv : SmoothFibreTriv setup}
    (op : SmoothBanachOperator setup triv)
    (hsurj : Function.Surjective (fderiv ℝ op.F 0))
    (hfin : FiniteDimensional ℝ (LinearMap.ker (fderiv ℝ op.F 0))) :
    Module.finrank ℝ (LinearMap.ker (fderiv ℝ op.F 0)) ≤ m := by
  let r := Module.finrank ℝ (LinearMap.ker (fderiv ℝ op.F 0))
  obtain ⟨d⟩ := banach_ift op.isOpen_B op.zero_mem_B op.F_zero op.contDiffOn_F hsurj hfin (rfl : r = r)
  let E_r : SmoothOrient.Par r ≃ₜ (Fin r → ℝ) := (EuclideanSpace.equiv (Fin r) ℝ).toHomeomorph
  exact le_dim_of_zero_locus_embed (a := r) hLoc op fun δ₁ hδ₁ => by
    have hγ_cont : ContinuousAt d.γ 0 :=
      (d.contDiffOn_γ.continuousOn).continuousAt (d.isOpen_O.mem_nhds d.zero_mem_O)
    have hpre : d.γ ⁻¹' Metric.ball (0 : BaseModel g (n + setup.S.stab.ℓ) × setup.M.U × setup.M.E) δ₁ ∈
        𝓝 (0 : SmoothOrient.Par r) :=
      hγ_cont.preimage_mem_nhds (Metric.isOpen_ball.mem_nhds
        (by simpa [d.γ_zero] using Metric.mem_ball_self (x := (0 : BaseModel g (n + setup.S.stab.ℓ) × setup.M.U × setup.M.E)) hδ₁))
    have hW_nhds : d.O ∩ d.γ ⁻¹' Metric.ball (0 : BaseModel g (n + setup.S.stab.ℓ) × setup.M.U × setup.M.E) δ₁ ∈
        𝓝 (0 : SmoothOrient.Par r) :=
      Filter.inter_mem (d.isOpen_O.mem_nhds d.zero_mem_O) hpre
    obtain ⟨U, hU_sub, hU_open, h0U⟩ := mem_nhds_iff.mp hW_nhds
    refine ⟨E_r '' U, fun v => d.γ (E_r.symm v), E_r.isOpenMap U hU_open, ⟨E_r 0, 0, h0U, rfl⟩, ?_, ?_, ?_⟩
    · rintro _ ⟨u, hu, rfl⟩
      simp only [Homeomorph.symm_apply_apply]
      have hu' := hU_sub hu
      exact ⟨Metric.ball_subset_closedBall hu'.2, d.γ_mem u hu'.1, d.F_γ u hu'.1⟩
    · exact d.contDiffOn_γ.continuousOn.comp E_r.symm.continuous.continuousOn
        (by rintro _ ⟨u, hu, rfl⟩; simpa using (hU_sub hu).1)
    · intro v₁ hv₁ v₂ hv₂ hEq
      rcases hv₁ with ⟨u₁, hu₁, rfl⟩
      rcases hv₂ with ⟨u₂, hu₂, rfl⟩
      simp only [Homeomorph.symm_apply_apply] at hEq
      exact congrArg E_r (d.injOn_γ (hU_sub hu₁).1 (hU_sub hu₂).1 hEq)

end ImplicitAtlas.Impl.Full.GW.AtlasRegularity.SmoothOrientChart.Banach.Sol.Core.Nhds.KerBound
end
