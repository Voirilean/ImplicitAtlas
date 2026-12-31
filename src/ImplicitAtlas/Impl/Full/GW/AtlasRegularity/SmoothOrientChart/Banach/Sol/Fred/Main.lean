import ImplicitAtlas.Specs.Full.GW.SmoothOrientBanachSolStages
import ImplicitAtlas.Impl.Full.WT.StableInput.Small
import ImplicitAtlas.Impl.Full.MC.SameDimensionOpen.Invariance
import ImplicitAtlas.Impl.Full.GW.AtlasRegularity.SmoothOrientChart.Banach.Sol.Fred.SubmersionEmbed

/-!
# XT3_GW_REG_SMOOTH_ORIENT_CHART_BANACH_SOL_FRED

对任意 `SmoothBanachCore` 证明线性化算子 `fderiv ℝ c.F 0` 满射且其核有限维：
1. 满射性直接由 `c.F_vert_inc_surj`、`c.vert_surj`、`c.F_vert_pde`、`c.F_vert_inc_indep`
   与 `c.F_vert_inc_ker` 通过两步线性分解得到；
2. 核有限维性由反证法得到：若 `ker (fderiv ℝ c.F 0)` 无限维，则利用 `SubmersionEmbed`
   在零点集 `{w ∈ c.B | c.F w = 0}` 内构造从 `ℝ^{m+1}` 紧球出发的连续单射，再经
   `c.toTuple`、`c.S_comp` 与正则轨迹的 `m` 维局部欧氏图卡得到 `ℝ^{m+1}` 开球到 `ℝ^m`
   的连续单射，与 Brouwer 区域不变性矛盾。
-/

noncomputable section

open scoped ContDiff Topology
open ImplicitAtlas.Full ImplicitAtlas.Full.GW ImplicitAtlas.Full.GW.Vertical
open ImplicitAtlas.Full.DM ImplicitAtlas.Full.GW.SmoothOrient
open ImplicitAtlas.Full.GW.SmoothOrient.ChartStages
open ImplicitAtlas.Full.GW.SmoothOrient.BanachStages
open ImplicitAtlas.Full.GW.SmoothOrient.BanachSolStages
open ImplicitAtlas.Full.GW.AtlasRegularityStages
open ImplicitAtlas.Impl.Full.GW.AtlasRegularity.SmoothOrientChart.Banach.Sol.Fred
open Set Filter

namespace ImplicitAtlas.Impl.Full.GW.AtlasRegularity.SmoothOrientChart.Banach.Sol.Fred.Main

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

private theorem surj_fderiv_core [τR : TopologicalSpace ↥(locus J β α)]
    {x : ↥(locus J β α)} (c : SmoothBanachCore x) :
    Function.Surjective (fderiv ℝ c.F 0) := by
  rintro ⟨y, z⟩
  obtain ⟨u₁, hu₁⟩ := c.F_vert_inc_surj z
  dsimp only at hu₁
  let y₁ : c.M.Y := (fderiv ℝ c.F 0 (0, u₁, 0)).1
  obtain ⟨⟨⟨u₂, e₂⟩, hv₂⟩, hch⟩ := c.vert_surj (y - y₁)
  dsimp only at hch
  have h2_pde : (fderiv ℝ c.F 0 (0, u₂, e₂)).1 = y - y₁ := by
    rw [c.F_vert_pde u₂ e₂]
    exact hch
  have h2_inc : (fderiv ℝ c.F 0 (0, u₂, e₂)).2 = 0 := by
    rw [c.F_vert_inc_indep u₂ e₂]
    exact (c.F_vert_inc_ker u₂).mpr hv₂
  refine ⟨(0, u₁ + u₂, e₂), ?_⟩
  have hadd : ((0 : BaseModel g (n + c.S.stab.ℓ)), u₁ + u₂, e₂) =
      ((0 : BaseModel g (n + c.S.stab.ℓ)), u₁, 0) + (0, u₂, e₂) := by
    ext <;> simp
  rw [hadd, map_add]
  apply Prod.ext
  · change y₁ + (fderiv ℝ c.F 0 (0, u₂, e₂)).1 = y
    rw [h2_pde]
    abel
  · change (fderiv ℝ c.F 0 (0, u₁, 0)).2 + (fderiv ℝ c.F 0 (0, u₂, e₂)).2 = z
    rw [hu₁, h2_inc, add_zero]

end Helpers

/-- Invariance of dimension inequality: a continuous injection from a nonempty open subset of `ℝ^a`
into `ℝ^b` forces `a ≤ b` via Brouwer's invariance of domain. -/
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

private theorem finDim_ker_core {g n : ℕ} {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V]
    {X : Type} [TopologicalSpace X] [ChartedSpace V X] {W : ClosedSymplectic V X}
    {atlas : ThickeningAtlas} {J : TameJ W} {β : H₂ X}
    {ι : Type} [Fintype ι] {α : ι → ThickeningDatum g n atlas J}
    [τR : TopologicalSpace ↥(locus J β α)]
    {m : ℕ}
    (hLoc : ∀ (Y : Type) [TopologicalSpace Y] (_ : ↥(locus J β α) ≃ₜ Y),
      AN.LocallyEuclideanOfDimension (Set.univ : Set Y) m)
    {x : ↥(locus J β α)} (c : SmoothBanachCore x)
    (hsurj : Function.Surjective (fderiv ℝ c.F 0)) :
    FiniteDimensional ℝ (LinearMap.ker (fderiv ℝ c.F 0)) := by
  classical
  by_contra hinf
  haveI : Small.{0} (ThickenedMapSpace J β α) := small_thickened
  -- 1. Local Euclidean chart `φ_Z : ↥U_Z ≃ₜ SmoothOrient.Par m` around `x` in `(↥(locus J β α), τR)`.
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
  -- 2. Open neighborhood `V₁ ⊆ V' ∩ locus` in `c.τ` whose points all lie in `U_Z`.
  letI : TopologicalSpace (ThickenedMapSpace J β α) := c.τ
  obtain ⟨h0_mod, U_S, V', hUS_open, hV'_open, hc_mem, f_comp, hf_center, _⟩ := c.S_comp
  have hUZ_sub : @IsOpen Z (@instTopologicalSpaceSubtype _ (· ∈ locus J β α) c.τ) U_Z := by
    rwa [← c.τ_sub]
  rw [isOpen_induced_iff] at hUZ_sub
  obtain ⟨W_open, hWopen_open, hWopen_eq⟩ := hUZ_sub
  obtain ⟨V₀, hV₀_sub, hV₀_open, hxV₀⟩ := mem_nhds_iff.mp c.locus_nhds
  let V₁ : Set (ThickenedMapSpace J β α) := V' ∩ V₀ ∩ W_open
  have hV₁_open : @IsOpen _ c.τ V₁ := (hV'_open.inter hV₀_open).inter hWopen_open
  have hxV₁ : x.val ∈ V₁ := by
    refine ⟨⟨?_, hxV₀⟩, ?_⟩
    · rw [← hf_center]
      exact (f_comp ⟨⟨c.S.center, h0_mod⟩, hc_mem⟩).2
    · have : x ∈ Subtype.val ⁻¹' W_open := by rw [hWopen_eq]; exact hxUZ
      exact this
  -- 3. Pull `V₁` back through `f_comp` to an open neighborhood `U_tup` of `c.S.center` in `GWTuple`.
  let U₁_sub : Set ↥U_S := (fun z : ↥U_S => (f_comp z).val) ⁻¹' V₁
  have hU₁_sub_open : IsOpen U₁_sub :=
    hV₁_open.preimage (continuous_subtype_val.comp f_comp.continuous)
  let U₁ : Set c.S.Solutions := Subtype.val '' U₁_sub
  have hU₁_open : IsOpen U₁ :=
    hUS_open.isOpenMap_subtype_val U₁_sub hU₁_sub_open
  have hU₁_center : (⟨c.S.center, h0_mod⟩ : c.S.Solutions) ∈ U₁ :=
    ⟨⟨⟨c.S.center, h0_mod⟩, hc_mem⟩, by simpa [U₁_sub, hf_center] using hxV₁, rfl⟩
  rw [isOpen_induced_iff] at hU₁_open
  obtain ⟨U_tup, hUtup_open, hUtup_eq⟩ := hU₁_open
  have hcenter_tup : c.S.center ∈ U_tup := by
    have : (⟨c.S.center, h0_mod⟩ : c.S.Solutions) ∈ Subtype.val ⁻¹' U_tup := by
      rw [hUtup_eq]; exact hU₁_center
    exact this
  -- 4. Find `δ₁ > 0` such that `w ∈ closedBall 0 δ₁ ∩ {w ∈ c.B | c.F w = 0} → c.toTuple w ∈ U_tup`.
  have h0_zero : (0 : BaseModel g (n + c.S.stab.ℓ) × c.M.U × c.M.E) ∈ {w ∈ c.B | c.F w = 0} :=
    ⟨c.zero_mem_B, c.F_zero⟩
  have hcont_at : ContinuousWithinAt c.toTuple {w ∈ c.B | c.F w = 0} 0 :=
    c.toTuple_continuousOn 0 h0_zero
  have hpre_nhds : c.toTuple ⁻¹' U_tup ∈ 𝓝[{w ∈ c.B | c.F w = 0}] 0 :=
    hcont_at (hUtup_open.mem_nhds (by simpa [c.toTuple_zero] using hcenter_tup))
  rw [Metric.mem_nhdsWithin_iff] at hpre_nhds
  obtain ⟨δ₂, hδ₂_pos, hδ₂_sub⟩ := hpre_nhds
  let δ₁ : ℝ := δ₂ / 2
  have hδ₁_pos : 0 < δ₁ := half_pos hδ₂_pos
  have hδ₁_tup : ∀ w, w ∈ Metric.closedBall 0 δ₁ → w ∈ c.B → c.F w = 0 → c.toTuple w ∈ U_tup := by
    intro w hwδ hwB hwF
    have hwball : w ∈ Metric.ball 0 δ₂ := by
      rw [Metric.mem_ball]
      exact lt_of_le_of_lt (Metric.mem_closedBall.mp hwδ) (half_lt_self hδ₂_pos)
    exact hδ₂_sub ⟨hwball, hwB, hwF⟩
  -- 5. Embed a compact `(m + 1)`-ball into `closedBall 0 δ₁ ∩ {w ∈ c.B | c.F w = 0}`.
  obtain ⟨r, γ, hr_pos, hγ_mem, hγ_cont, hγ_inj⟩ :=
    exists_continuousOn_injOn_zero_locus c.isOpen_B c.zero_mem_B c.F_zero c.contDiffOn_F
      hsurj hinf (m + 1) δ₁ hδ₁_pos
  -- 6. Compose `γ → c.toTuple → f_comp → φ_Z → Fin m → ℝ` on `Metric.ball 0 r`.
  let X_ball : Set (Fin (m + 1) → ℝ) := Metric.ball 0 r
  have hXball_sub : X_ball ⊆ Metric.closedBall 0 r := Metric.ball_subset_closedBall
  have hmem_all : ∀ v ∈ X_ball,
      ∃ (hmod : (c.toTuple (γ v)).IsModuliPoint c.S.input)
        (hU : (⟨c.toTuple (γ v), hmod⟩ : c.S.Solutions) ∈ U_S)
        (hloc : (f_comp ⟨⟨c.toTuple (γ v), hmod⟩, hU⟩).val ∈ locus J β α),
        (⟨(f_comp ⟨⟨c.toTuple (γ v), hmod⟩, hU⟩).val, hloc⟩ : Z) ∈ U_Z := by
    intro v hv
    obtain ⟨hδ, hB, hF⟩ := hγ_mem v (hXball_sub hv)
    have hmod : (c.toTuple (γ v)).IsModuliPoint c.S.input := (c.toTuple_moduli_iff (γ v) hB).mpr hF
    have htup : c.toTuple (γ v) ∈ U_tup := hδ₁_tup (γ v) hδ hB hF
    have hU₁_mem : (⟨c.toTuple (γ v), hmod⟩ : c.S.Solutions) ∈ U₁ := by
      rw [← hUtup_eq]; exact htup
    rcases hU₁_mem with ⟨⟨z, hzU⟩, hzV₁, hzEq⟩
    have hU : (⟨c.toTuple (γ v), hmod⟩ : c.S.Solutions) ∈ U_S := by
      rw [← hzEq]; exact hzU
    have hV₁_mem : (f_comp ⟨⟨c.toTuple (γ v), hmod⟩, hU⟩).val ∈ V₁ := by
      have : (⟨⟨c.toTuple (γ v), hmod⟩, hU⟩ : ↥U_S) = ⟨z, hzU⟩ := Subtype.ext hzEq.symm
      rw [this]
      exact hzV₁
    have hloc : (f_comp ⟨⟨c.toTuple (γ v), hmod⟩, hU⟩).val ∈ locus J β α := hV₀_sub hV₁_mem.1.2
    have hUZ_mem : (⟨(f_comp ⟨⟨c.toTuple (γ v), hmod⟩, hU⟩).val, hloc⟩ : Z) ∈ U_Z := by
      rw [← hWopen_eq]
      exact hV₁_mem.2
    exact ⟨hmod, hU, hloc, hUZ_mem⟩
  let E_m : SmoothOrient.Par m ≃ₜ (Fin m → ℝ) := (EuclideanSpace.equiv (Fin m) ℝ).toHomeomorph
  let g_map : (Fin (m + 1) → ℝ) → (Fin m → ℝ) := fun v =>
    if hv : v ∈ X_ball then
      let h := hmem_all v hv
      E_m (φ_Z ⟨⟨(f_comp ⟨⟨c.toTuple (γ v), h.choose⟩, h.choose_spec.choose⟩).val,
        h.choose_spec.choose_spec.choose⟩, h.choose_spec.choose_spec.choose_spec⟩)
    else 0
  have hg_cont : ContinuousOn g_map X_ball := by
    rw [continuousOn_iff_continuous_restrict]
    have hγ_sub : Continuous (fun v : ↥X_ball => c.toTuple (γ v.1)) :=
      continuousOn_iff_continuous_restrict.mp
        (c.toTuple_continuousOn.comp (hγ_cont.mono hXball_sub)
          (fun v hv => ⟨(hγ_mem v (hXball_sub hv)).2.1, (hγ_mem v (hXball_sub hv)).2.2⟩))
    let f1 : ↥X_ball → ↥U_S := fun v =>
      let h := hmem_all v.1 v.2
      ⟨⟨c.toTuple (γ v.1), h.choose⟩, h.choose_spec.choose⟩
    have hf1_cont : Continuous f1 := (hγ_sub.subtype_mk _).subtype_mk _
    let f2 : ↥X_ball → Z := fun v =>
      let h := hmem_all v.1 v.2
      ⟨(f_comp (f1 v)).val, h.choose_spec.choose_spec.choose⟩
    have hf2_cont : @Continuous ↥X_ball Z _ τR f2 := by
      rw [c.τ_sub]
      exact (continuous_subtype_val.comp (f_comp.continuous.comp hf1_cont)).subtype_mk _
    let f3 : ↥X_ball → ↥U_Z := fun v => ⟨f2 v, (hmem_all v.1 v.2).choose_spec.choose_spec.choose_spec⟩
    have hf3_cont : Continuous f3 := hf2_cont.subtype_mk _
    have hcomp : Continuous (fun v : ↥X_ball => E_m (φ_Z (f3 v))) :=
      E_m.continuous.comp (φ_Z.continuous.comp hf3_cont)
    refine hcomp.congr fun v => ?_
    show E_m (φ_Z (f3 v)) = g_map v.1
    simp only [g_map, dif_pos v.2, f3, f2, f1]
  have hg_inj : Set.InjOn g_map X_ball := by
    intro v₁ hv₁ v₂ hv₂ hEq
    simp only [g_map, dif_pos hv₁, dif_pos hv₂] at hEq
    have hZeq := congrArg Subtype.val (φ_Z.injective (E_m.injective hEq))
    have hVeq : f_comp ⟨⟨c.toTuple (γ v₁), (hmem_all v₁ hv₁).choose⟩,
          (hmem_all v₁ hv₁).choose_spec.choose⟩ =
        f_comp ⟨⟨c.toTuple (γ v₂), (hmem_all v₂ hv₂).choose⟩,
          (hmem_all v₂ hv₂).choose_spec.choose⟩ :=
      Subtype.ext (congrArg (fun z : Z => z.val) hZeq)
    have hUeq := f_comp.injective hVeq
    have hteq : c.toTuple (γ v₁) = c.toTuple (γ v₂) :=
      congrArg (fun z : ↥U_S => z.val.val) hUeq
    have hγeq : γ v₁ = γ v₂ :=
      c.toTuple_injOn ⟨(hγ_mem v₁ (hXball_sub hv₁)).2.1, (hγ_mem v₁ (hXball_sub hv₁)).2.2⟩
        ⟨(hγ_mem v₂ (hXball_sub hv₂)).2.1, (hγ_mem v₂ (hXball_sub hv₂)).2.2⟩ hteq
    exact hγ_inj (hXball_sub hv₁) (hXball_sub hv₂) hγeq
  have hle : m + 1 ≤ m :=
    le_of_continuousOn_injOn Metric.isOpen_ball ⟨0, Metric.mem_ball_self hr_pos⟩ g_map hg_cont hg_inj
  omega

/-- 主定理：对任意 `SmoothBanachCore`，线性化算子 `fderiv ℝ c.F 0` 满射且核有限维。 -/
theorem proved : SmoothBanachFredholm := by
  intro V X _ _ _ _ W atlas J β D g n _ _ Idx _ data _ _ _ c _ τ _ _ A
  intro _ _ _ _ _ hLoc x _ core
  have hsurj : Function.Surjective (fderiv ℝ core.F 0) := surj_fderiv_core core
  exact ⟨hsurj, finDim_ker_core hLoc core hsurj⟩

end ImplicitAtlas.Impl.Full.GW.AtlasRegularity.SmoothOrientChart.Banach.Sol.Fred.Main
end
