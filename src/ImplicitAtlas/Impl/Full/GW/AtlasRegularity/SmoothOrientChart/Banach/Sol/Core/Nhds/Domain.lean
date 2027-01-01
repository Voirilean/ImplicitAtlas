import ImplicitAtlas.Specs.Full.GW.SmoothOrientBanachCoreStages
import ImplicitAtlas.Impl.Full.WT.StableInput.Small
import ImplicitAtlas.Impl.Full.MC.SameDimensionOpen.Invariance
import ImplicitAtlas.Impl.Full.GW.AtlasRegularity.SmoothOrientChart.IFT.BanachIFT

/-!
# Local Neighborhood Property from Kernel Dimension Equality

Given `op : SmoothBanachOperator setup triv` with `fderiv ℝ op.F 0` surjective,
finite-dimensional kernel, and `Module.finrank ℝ (LinearMap.ker (fderiv ℝ op.F 0)) = m`,
applies `BanachIFT` and Brouwer's invariance of domain (`SameDimensionOpen`) to prove
`toTuple_nhds`.
-/

noncomputable section

open scoped ContDiff Topology
open ImplicitAtlas.Full ImplicitAtlas.Full.GW ImplicitAtlas.Full.GW.Vertical
open ImplicitAtlas.Full.DM ImplicitAtlas.Full.GW.SmoothOrient
open ImplicitAtlas.Full.GW.SmoothOrient.BanachCoreStages
open ImplicitAtlas.Impl.Full.GW.AtlasRegularity.SmoothOrientChart.IFT
open Set Filter

namespace ImplicitAtlas.Impl.Full.GW.AtlasRegularity.SmoothOrientChart.Banach.Sol.Core.Nhds.Domain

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

end Helpers

set_option maxHeartbeats 800000 in
/-- Main topological theorem: once `finrank (ker (fderiv ℝ op.F 0)) = m`, `op.toTuple` maps
every neighborhood `W_nhds` of `0` in the zero locus onto a neighborhood of `setup.S.center`. -/
theorem toTuple_nhds_of_dim_eq {g n : ℕ} {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V]
    {X : Type} [TopologicalSpace X] [ChartedSpace V X] {W_s : ClosedSymplectic V X}
    {atlas : ThickeningAtlas} {J : TameJ W_s} {β : H₂ X}
    {ι : Type} [Fintype ι] {α : ι → ThickeningDatum g n atlas J}
    [τR : TopologicalSpace ↥(locus J β α)] {m : ℕ}
    (hLoc : ∀ (Y : Type) [TopologicalSpace Y] (_ : ↥(locus J β α) ≃ₜ Y),
      AN.LocallyEuclideanOfDimension (Set.univ : Set Y) m)
    {x : ↥(locus J β α)} {setup : SmoothSliceSetup x} {triv : SmoothFibreTriv setup}
    (op : SmoothBanachOperator setup triv)
    (hsurj : Function.Surjective (fderiv ℝ op.F 0))
    (hfin : FiniteDimensional ℝ (LinearMap.ker (fderiv ℝ op.F 0)))
    (hrank : Module.finrank ℝ (LinearMap.ker (fderiv ℝ op.F 0)) = m)
    (h₀ : setup.S.center.IsModuliPoint setup.S.input)
    (W_nhds : Set (BaseModel g (n + setup.S.stab.ℓ) × setup.M.U × setup.M.E))
    (hW_nhds : W_nhds ∈ 𝓝 (0 : BaseModel g (n + setup.S.stab.ℓ) × setup.M.U × setup.M.E)) :
    {t : setup.S.Solutions | ∃ w ∈ W_nhds ∩ {w ∈ op.B | op.F w = 0}, op.toTuple w = t.val} ∈
      𝓝 (⟨setup.S.center, h₀⟩ : setup.S.Solutions) := by
  classical
  haveI : Small.{0} (ThickenedMapSpace J β α) := small_thickened
  -- 1. Local Euclidean chart `φ_Z : ↥U_Z ≃ₜ SmoothOrient.Par m` around `x`.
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
  -- 2. Open neighborhood `V₁ ⊆ V' ∩ locus` in `setup.τ` and corresponding `U₁ ⊆ setup.S.Solutions`.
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
  -- 3. Banach IFT parametrization `γ : O → {w ∈ op.B | op.F w = 0}` with `O ⊆ Par m`.
  obtain ⟨d⟩ := banach_ift op.isOpen_B op.zero_mem_B op.F_zero op.contDiffOn_F hsurj hfin hrank
  have hγ_cont0 : ContinuousAt d.γ 0 :=
    (d.contDiffOn_γ.continuousOn).continuousAt (d.isOpen_O.mem_nhds d.zero_mem_O)
  have hpre_W : d.γ ⁻¹' W_nhds ∈ 𝓝 (0 : SmoothOrient.Par m) :=
    hγ_cont0.preimage_mem_nhds (by simpa [d.γ_zero] using hW_nhds)
  have hcomp_contOn : ContinuousOn (fun v => op.toTuple (d.γ v)) d.O :=
    op.toTuple_continuousOn.comp d.contDiffOn_γ.continuousOn (fun v hv => ⟨d.γ_mem v hv, d.F_γ v hv⟩)
  have hpre_Utup : (fun v => op.toTuple (d.γ v)) ⁻¹' U_tup ∈ 𝓝 (0 : SmoothOrient.Par m) :=
    (hcomp_contOn.continuousAt (d.isOpen_O.mem_nhds d.zero_mem_O)).preimage_mem_nhds
      (hUtup_open.mem_nhds (by simpa [d.γ_zero, op.toTuple_zero] using hcenter_tup))
  have hO_nhds : d.O ∩ d.γ ⁻¹' W_nhds ∩ (fun v => op.toTuple (d.γ v)) ⁻¹' U_tup ∈
      𝓝 (0 : SmoothOrient.Par m) :=
    Filter.inter_mem (Filter.inter_mem (d.isOpen_O.mem_nhds d.zero_mem_O) hpre_W) hpre_Utup
  obtain ⟨O₁, hO₁_sub, hO₁_open, h0O₁⟩ := mem_nhds_iff.mp hO_nhds
  -- 4. Compose `E_m.symm → d.γ → op.toTuple → f_comp → φ_Z → E_m` on `O_fin := E_m '' O₁`.
  let E_m : SmoothOrient.Par m ≃ₜ (Fin m → ℝ) := (EuclideanSpace.equiv (Fin m) ℝ).toHomeomorph
  let O_fin : Set (Fin m → ℝ) := E_m '' O₁
  have hOfin_open : IsOpen O_fin := E_m.isOpenMap O₁ hO₁_open
  have h0Ofin : E_m 0 ∈ O_fin := ⟨0, h0O₁, rfl⟩
  have hmem_all : ∀ v ∈ O₁,
      ∃ (hmod : (op.toTuple (d.γ v)).IsModuliPoint setup.S.input)
        (hU : (⟨op.toTuple (d.γ v), hmod⟩ : setup.S.Solutions) ∈ U_S)
        (hloc : (f_comp ⟨⟨op.toTuple (d.γ v), hmod⟩, hU⟩).val ∈ locus J β α),
        (⟨(f_comp ⟨⟨op.toTuple (d.γ v), hmod⟩, hU⟩).val, hloc⟩ : Z) ∈ U_Z := by
    intro v hv
    have hvO : v ∈ d.O := (hO₁_sub hv).1.1
    have hB : d.γ v ∈ op.B := d.γ_mem v hvO
    have hF : op.F (d.γ v) = 0 := d.F_γ v hvO
    have hmod : (op.toTuple (d.γ v)).IsModuliPoint setup.S.input := (op.toTuple_moduli_iff (d.γ v) hB).mpr hF
    have htup : op.toTuple (d.γ v) ∈ U_tup := (hO₁_sub hv).2
    have hU₁_mem : (⟨op.toTuple (d.γ v), hmod⟩ : setup.S.Solutions) ∈ U₁ := by
      rw [← hUtup_eq]; exact htup
    rcases hU₁_mem with ⟨⟨z, hzU⟩, hzV₁, hzEq⟩
    have hU : (⟨op.toTuple (d.γ v), hmod⟩ : setup.S.Solutions) ∈ U_S := by
      rw [← hzEq]; exact hzU
    have hV₁_mem : (f_comp ⟨⟨op.toTuple (d.γ v), hmod⟩, hU⟩).val ∈ V₁ := by
      have : (⟨⟨op.toTuple (d.γ v), hmod⟩, hU⟩ : ↥U_S) = ⟨z, hzU⟩ := Subtype.ext hzEq.symm
      rw [this]
      exact hzV₁
    have hloc : (f_comp ⟨⟨op.toTuple (d.γ v), hmod⟩, hU⟩).val ∈ locus J β α := hV₀_sub hV₁_mem.1.2
    have hUZ_mem : (⟨(f_comp ⟨⟨op.toTuple (d.γ v), hmod⟩, hU⟩).val, hloc⟩ : Z) ∈ U_Z := by
      rw [← hWopen_eq]
      exact hV₁_mem.2
    exact ⟨hmod, hU, hloc, hUZ_mem⟩
  let g_map : (Fin m → ℝ) → (Fin m → ℝ) := fun u =>
    if hu : E_m.symm u ∈ O₁ then
      let h := hmem_all (E_m.symm u) hu
      E_m (φ_Z ⟨⟨(f_comp ⟨⟨op.toTuple (d.γ (E_m.symm u)), h.choose⟩, h.choose_spec.choose⟩).val,
        h.choose_spec.choose_spec.choose⟩, h.choose_spec.choose_spec.choose_spec⟩)
    else 0
  have hOfin_symm : ∀ u ∈ O_fin, E_m.symm u ∈ O₁ := by
    rintro _ ⟨v, hv, rfl⟩; simpa using hv
  have hg_cont : ContinuousOn g_map O_fin := by
    rw [continuousOn_iff_continuous_restrict]
    have hγ_sub : Continuous (fun u : ↥O_fin => op.toTuple (d.γ (E_m.symm u.1))) :=
      continuousOn_iff_continuous_restrict.mp
        (hcomp_contOn.comp E_m.symm.continuous.continuousOn
          (fun u hu => (hO₁_sub (hOfin_symm u hu)).1.1))
    let f1 : ↥O_fin → ↥U_S := fun u =>
      let h := hmem_all (E_m.symm u.1) (hOfin_symm u.1 u.2)
      ⟨⟨op.toTuple (d.γ (E_m.symm u.1)), h.choose⟩, h.choose_spec.choose⟩
    have hf1_cont : Continuous f1 := (hγ_sub.subtype_mk _).subtype_mk _
    let f2 : ↥O_fin → Z := fun u =>
      let h := hmem_all (E_m.symm u.1) (hOfin_symm u.1 u.2)
      ⟨(f_comp (f1 u)).val, h.choose_spec.choose_spec.choose⟩
    have hf2_cont : @Continuous ↥O_fin Z _ τR f2 := by
      rw [setup.τ_sub]
      exact (continuous_subtype_val.comp (f_comp.continuous.comp hf1_cont)).subtype_mk _
    let f3 : ↥O_fin → ↥U_Z := fun u =>
      ⟨f2 u, (hmem_all (E_m.symm u.1) (hOfin_symm u.1 u.2)).choose_spec.choose_spec.choose_spec⟩
    have hf3_cont : Continuous f3 := hf2_cont.subtype_mk _
    have hcomp : Continuous (fun u : ↥O_fin => E_m (φ_Z (f3 u))) :=
      E_m.continuous.comp (φ_Z.continuous.comp hf3_cont)
    refine hcomp.congr fun u => ?_
    show E_m (φ_Z (f3 u)) = g_map u.1
    simp only [g_map, dif_pos (hOfin_symm u.1 u.2), f3, f2, f1]
  have hg_inj : Set.InjOn g_map O_fin := by
    intro u₁ hu₁ u₂ hu₂ hEq
    have h1 := hOfin_symm u₁ hu₁
    have h2 := hOfin_symm u₂ hu₂
    simp only [g_map, dif_pos h1, dif_pos h2] at hEq
    have hZeq := congrArg Subtype.val (φ_Z.injective (E_m.injective hEq))
    have hVeq : f_comp ⟨⟨op.toTuple (d.γ (E_m.symm u₁)), (hmem_all _ h1).choose⟩,
          (hmem_all _ h1).choose_spec.choose⟩ =
        f_comp ⟨⟨op.toTuple (d.γ (E_m.symm u₂)), (hmem_all _ h2).choose⟩,
          (hmem_all _ h2).choose_spec.choose⟩ :=
      Subtype.ext (congrArg (fun z : Z => z.val) hZeq)
    have hteq : op.toTuple (d.γ (E_m.symm u₁)) = op.toTuple (d.γ (E_m.symm u₂)) :=
      congrArg (fun z : ↥U_S => z.val.val) (f_comp.injective hVeq)
    have hv1O : E_m.symm u₁ ∈ d.O := (hO₁_sub h1).1.1
    have hv2O : E_m.symm u₂ ∈ d.O := (hO₁_sub h2).1.1
    have hγeq : d.γ (E_m.symm u₁) = d.γ (E_m.symm u₂) :=
      op.toTuple_injOn ⟨d.γ_mem _ hv1O, d.F_γ _ hv1O⟩ ⟨d.γ_mem _ hv2O, d.F_γ _ hv2O⟩ hteq
    exact E_m.symm.injective (d.injOn_γ hv1O hv2O hγeq)
  -- 5. By Brouwer's invariance of domain, `G := g_map '' O_fin` is open in `Fin m → ℝ`.
  let G : Set (Fin m → ℝ) := g_map '' O_fin
  have hG_open : IsOpen G :=
    ImplicitAtlas.Impl.Full.MC.SameDimensionOpen.isOpen_image_of_injOn hOfin_open g_map hg_cont hg_inj
  -- 6. Pull `G` back to an open neighborhood `U_sol'` of `⟨setup.S.center, h₀⟩` in `setup.S.Solutions`.
  let U_Z_sub : Set ↥U_Z := (fun z : ↥U_Z => E_m (φ_Z z)) ⁻¹' G
  have hUZsub_open : IsOpen U_Z_sub := hG_open.preimage (E_m.continuous.comp φ_Z.continuous)
  let U_Z' : Set Z := Subtype.val '' U_Z_sub
  have hUZ'_open : @IsOpen Z τR U_Z' := hUZ_open.isOpenMap_subtype_val U_Z_sub hUZsub_open
  have hUZ'_sub : @IsOpen Z (@instTopologicalSpaceSubtype _ (· ∈ locus J β α) setup.τ) U_Z' := by
    rwa [← setup.τ_sub]
  rw [isOpen_induced_iff] at hUZ'_sub
  obtain ⟨W_open', hWopen'_open, hWopen'_eq⟩ := hUZ'_sub
  let V₂ : Set (ThickenedMapSpace J β α) := V₁ ∩ W_open'
  have hV₂_open : @IsOpen _ setup.τ V₂ := hV₁_open.inter hWopen'_open
  let U₂_sub : Set ↥U_S := (fun z : ↥U_S => (f_comp z).val) ⁻¹' V₂
  have hU₂_sub_open : IsOpen U₂_sub :=
    hV₂_open.preimage (continuous_subtype_val.comp f_comp.continuous)
  let U₂ : Set setup.S.Solutions := Subtype.val '' U₂_sub
  have hU₂_open : IsOpen U₂ := hUS_open.isOpenMap_subtype_val U₂_sub hU₂_sub_open
  have hcenter_U₂ : (⟨setup.S.center, h₀⟩ : setup.S.Solutions) ∈ U₂ := by
    have h0eq : (⟨setup.S.center, h₀⟩ : setup.S.Solutions) = ⟨setup.S.center, h0_mod⟩ := rfl
    refine ⟨⟨⟨setup.S.center, h₀⟩, by simpa [h0eq] using hc_mem⟩, ?_, rfl⟩
    refine ⟨by simpa [U₁_sub, hf_center] using hxV₁, ?_⟩
    have hxUZ' : x ∈ U_Z' := by
      refine ⟨⟨x, hxUZ⟩, ?_, rfl⟩
      refine ⟨E_m 0, h0Ofin, ?_⟩
      simp only [g_map, Homeomorph.symm_apply_apply, dif_pos h0O₁]
      apply congrArg E_m
      apply congrArg φ_Z
      apply Subtype.ext
      apply Subtype.ext
      have h0t : op.toTuple (d.γ 0) = setup.S.center := by rw [d.γ_zero, op.toTuple_zero]
      have hpt : (⟨⟨op.toTuple (d.γ 0), (hmem_all 0 h0O₁).choose⟩,
            (hmem_all 0 h0O₁).choose_spec.choose⟩ : ↥U_S) =
          ⟨⟨setup.S.center, h0_mod⟩, hc_mem⟩ := Subtype.ext (Subtype.ext h0t)
      exact (congrArg (fun z => (f_comp z).val) hpt).trans hf_center
    have hxW' : x ∈ Subtype.val ⁻¹' W_open' := by rw [hWopen'_eq]; exact hxUZ'
    simpa [hf_center] using hxW'
  refine Filter.mem_of_superset (hU₂_open.mem_nhds hcenter_U₂) ?_
  intro t htU₂
  rcases htU₂ with ⟨⟨t', ht'U⟩, ht'V₂, rfl⟩
  have hloc_t : (f_comp ⟨t', ht'U⟩).val ∈ locus J β α := hV₀_sub ht'V₂.1.1.2
  have hz_mem : (⟨(f_comp ⟨t', ht'U⟩).val, hloc_t⟩ : Z) ∈ U_Z' := by
    rw [← hWopen'_eq]; exact ht'V₂.2
  rcases hz_mem with ⟨zU, hzG, hzEq⟩
  rcases hzG with ⟨u, huOfin, huEq⟩
  have hvO₁ : E_m.symm u ∈ O₁ := hOfin_symm u huOfin
  simp only [g_map, dif_pos hvO₁] at huEq
  have hZeq := congrArg Subtype.val (φ_Z.injective (E_m.injective huEq))
  have hVeq : f_comp ⟨⟨op.toTuple (d.γ (E_m.symm u)), (hmem_all _ hvO₁).choose⟩,
        (hmem_all _ hvO₁).choose_spec.choose⟩ = f_comp ⟨t', ht'U⟩ := by
    apply Subtype.ext
    have h1 : (⟨(f_comp ⟨⟨op.toTuple (d.γ (E_m.symm u)), (hmem_all _ hvO₁).choose⟩,
          (hmem_all _ hvO₁).choose_spec.choose⟩).val,
        (hmem_all _ hvO₁).choose_spec.choose_spec.choose⟩ : Z) = zU.1 := hZeq
    have h2 : zU.1 = ⟨(f_comp ⟨t', ht'U⟩).val, hloc_t⟩ := hzEq
    exact congrArg (Subtype.val : Z → ThickenedMapSpace J β α) (h1.trans h2)
  have hteq : op.toTuple (d.γ (E_m.symm u)) = t'.val :=
    congrArg (fun z : ↥U_S => z.val.val) (f_comp.injective hVeq)
  have hvO : E_m.symm u ∈ d.O := (hO₁_sub hvO₁).1.1
  exact ⟨d.γ (E_m.symm u), ⟨(hO₁_sub hvO₁).1.2, d.γ_mem _ hvO, d.F_γ _ hvO⟩, hteq⟩

end ImplicitAtlas.Impl.Full.GW.AtlasRegularity.SmoothOrientChart.Banach.Sol.Core.Nhds.Domain
end
