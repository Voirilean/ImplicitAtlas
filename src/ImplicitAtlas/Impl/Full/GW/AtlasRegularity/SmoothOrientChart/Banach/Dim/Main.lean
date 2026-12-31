import ImplicitAtlas.Specs.Full.GW.SmoothOrientBanachStages
import ImplicitAtlas.Impl.Full.WT.StableInput.Small
import ImplicitAtlas.Impl.Full.MC.SameDimensionOpen.Invariance
import ImplicitAtlas.Impl.Full.GW.AtlasRegularity.SmoothOrientChart.Banach.Dim.IFTLocalSurj

/-!
# XT3_GW_REG_SMOOTH_ORIENT_CHART_BANACH_DIM

利用 Banach 隐函数定理的局部满射性、读出映射的局部满射性 `nhds_readout`、
局部欧氏 Hausdorff 性质与 Brouwer 区域不变性，证明任意 `BanachSlicePre`
的线性化核维数等于正则轨迹的局部欧氏维数 `m`。
-/

noncomputable section

open scoped ContDiff Topology
open ImplicitAtlas.Full ImplicitAtlas.Full.GW ImplicitAtlas.Full.GW.Vertical
open ImplicitAtlas.Full.DM ImplicitAtlas.Full.GW.SmoothOrient
open ImplicitAtlas.Full.GW.SmoothOrient.ChartStages
open ImplicitAtlas.Full.GW.SmoothOrient.BanachStages
open ImplicitAtlas.Full.GW.AtlasRegularityStages
open Set Filter

namespace ImplicitAtlas.Impl.Full.GW.AtlasRegularity.SmoothOrientChart.Banach.Dim.Main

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

/-- Core topological dimension matching between a locally Euclidean space of dimension `m`
and a continuous injective locally-surjective parametrization from an open set of `Par k`. -/
private theorem dim_eq_of_locallyEuclidean_and_param
    {Z : Type*} [TopologicalSpace Z] [T2Space Z] [Small.{0} Z]
    {k m : ℕ}
    (hLoc : ∀ (Y : Type) [TopologicalSpace Y] (_ : Z ≃ₜ Y),
      AN.LocallyEuclideanOfDimension (Set.univ : Set Y) m)
    (x : Z) (O : Set (SmoothOrient.Par k)) (ψ : SmoothOrient.Par k → Z)
    (hO : IsOpen O) (h0 : (0 : SmoothOrient.Par k) ∈ O) (hψ0 : ψ 0 = x)
    (hcont : ContinuousOn ψ O) (hinj : Set.InjOn ψ O)
    (hnhds : ∀ U_O : Set (SmoothOrient.Par k),
      IsOpen U_O → (0 : SmoothOrient.Par k) ∈ U_O → U_O ⊆ O → ψ '' U_O ∈ 𝓝 x) :
    k = m := by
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
      invFun := fun y => ⟨q.symm y.1, by
        change q (q.symm y.1) ∈ U; rw [q.apply_symm_apply]; exact y.2⟩
      left_inv := fun z => Subtype.ext (q.symm_apply_apply z.1)
      right_inv := fun y => Subtype.ext (q.apply_symm_apply y.1)
      continuous_toFun := (q.continuous.comp continuous_subtype_val).subtype_mk _
      continuous_invFun := (q.symm.continuous.comp continuous_subtype_val).subtype_mk
        (fun y => by change q (q.symm y.1) ∈ U; rw [q.apply_symm_apply]; exact y.2) }
  let φ_Z : ↥U_Z ≃ₜ SmoothOrient.Par m := qU.trans φ
  let W_dom : Set (SmoothOrient.Par k) := O ∩ ψ ⁻¹' U_Z
  have hWdom_open : IsOpen W_dom := by
    rw [isOpen_iff_mem_nhds]
    intro v hv
    exact Filter.inter_mem (hO.mem_nhds hv.1)
      ((hcont.continuousAt (hO.mem_nhds hv.1)).preimage_mem_nhds (hUZ_open.mem_nhds hv.2))
  have h0W : (0 : SmoothOrient.Par k) ∈ W_dom := ⟨h0, by simpa [hψ0] using hxUZ⟩
  obtain ⟨ε, hε, hεW⟩ := Metric.isOpen_iff.mp hWdom_open 0 h0W
  let r : ℝ := ε / 2
  have hr : 0 < r := half_pos hε
  let K : Set (SmoothOrient.Par k) := Metric.closedBall 0 r
  let B_k : Set (SmoothOrient.Par k) := Metric.ball 0 r
  have hBK : B_k ⊆ K := Metric.ball_subset_closedBall
  have hKW : K ⊆ W_dom := fun v hv => hεW (by
    rw [Metric.mem_ball]
    exact lt_of_le_of_lt (Metric.mem_closedBall.mp hv) (half_lt_self hε))
  have hKO : K ⊆ O := hKW.trans Set.inter_subset_left
  have hKU : ∀ v ∈ K, ψ v ∈ U_Z := fun v hv => (hKW hv).2
  let E_k : SmoothOrient.Par k ≃ₜ (Fin k → ℝ) := (EuclideanSpace.equiv (Fin k) ℝ).toHomeomorph
  let E_m : SmoothOrient.Par m ≃ₜ (Fin m → ℝ) := (EuclideanSpace.equiv (Fin m) ℝ).toHomeomorph
  -- Direction 1: `k ≤ m` via the continuous injection `B_k → ℝ^m`.
  let W_k_fin : Set (Fin k → ℝ) := E_k '' B_k
  have hWk_open : IsOpen W_k_fin := E_k.isOpenMap _ Metric.isOpen_ball
  have hWk_ne : W_k_fin.Nonempty := ⟨E_k 0, 0, Metric.mem_ball_self hr, rfl⟩
  have hEk_mem : ∀ u ∈ W_k_fin, E_k.symm u ∈ B_k := by
    rintro _ ⟨v, hv, rfl⟩
    simpa using hv
  let g₁ : (Fin k → ℝ) → (Fin m → ℝ) := fun u =>
    if h : ψ (E_k.symm u) ∈ U_Z then E_m (φ_Z ⟨ψ (E_k.symm u), h⟩) else 0
  have hg₁_cont : ContinuousOn g₁ W_k_fin := by
    rw [continuousOn_iff_continuous_restrict]
    have hψ_sub : Continuous (fun u : ↥W_k_fin => ψ (E_k.symm u.1)) :=
      continuousOn_iff_continuous_restrict.mp
        (hcont.comp E_k.symm.continuous.continuousOn (fun u hu => hKO (hBK (hEk_mem u hu))))
    let f_sub : ↥W_k_fin → ↥U_Z := fun u => ⟨ψ (E_k.symm u.1), hKU _ (hBK (hEk_mem u.1 u.2))⟩
    have hcomp : Continuous (fun u : ↥W_k_fin => E_m (φ_Z (f_sub u))) :=
      E_m.continuous.comp (φ_Z.continuous.comp (hψ_sub.subtype_mk _))
    refine hcomp.congr fun u => ?_
    change E_m (φ_Z ⟨ψ (E_k.symm u.1), _⟩) = g₁ u.1
    simp only [g₁, dif_pos (hKU _ (hBK (hEk_mem u.1 u.2)))]
  have hg₁_inj : Set.InjOn g₁ W_k_fin := by
    intro u₁ hu₁ u₂ hu₂ hEq
    have h1 : ψ (E_k.symm u₁) ∈ U_Z := hKU _ (hBK (hEk_mem u₁ hu₁))
    have h2 : ψ (E_k.symm u₂) ∈ U_Z := hKU _ (hBK (hEk_mem u₂ hu₂))
    simp only [g₁, dif_pos h1, dif_pos h2] at hEq
    have hφeq := congrArg Subtype.val (φ_Z.injective (E_m.injective hEq))
    exact E_k.symm.injective (hinj (hKO (hBK (hEk_mem u₁ hu₁))) (hKO (hBK (hEk_mem u₂ hu₂))) hφeq)
  have hkm : k ≤ m := le_of_continuousOn_injOn hWk_open hWk_ne g₁ hg₁_cont hg₁_inj
  -- Direction 2: `m ≤ k` via the continuous inverse on a neighborhood of `x` inside `ψ '' B_k`.
  have hψBk_nhds : ψ '' B_k ∈ 𝓝 x :=
    hnhds B_k Metric.isOpen_ball (Metric.mem_ball_self hr) (hBK.trans hKO)
  obtain ⟨W_Z, hWZ_sub, hWZ_open, hxWZ⟩ := mem_nhds_iff.mp hψBk_nhds
  have hWZ_sub_K : W_Z ⊆ ψ '' K := hWZ_sub.trans (Set.image_mono hBK)
  haveI : CompactSpace ↥K := isCompact_iff_compactSpace.mp (isCompact_closedBall 0 r)
  let ψK : ↥K → ↥(ψ '' K) := fun v => ⟨ψ v.1, ⟨v.1, v.2, rfl⟩⟩
  have hψK_cont : Continuous ψK :=
    (continuousOn_iff_continuous_restrict.mp (hcont.mono hKO)).subtype_mk _
  have hψK_bij : Function.Bijective ψK :=
    ⟨fun a b hab => Subtype.ext (hinj (hKO a.2) (hKO b.2) (congrArg Subtype.val hab)),
     fun ⟨_, v, hv, hy⟩ => ⟨⟨v, hv⟩, Subtype.ext hy⟩⟩
  let hK : ↥K ≃ₜ ↥(ψ '' K) :=
    Continuous.homeoOfEquivCompactToT2 (f := Equiv.ofBijective ψK hψK_bij) hψK_cont
  let W_U : Set ↥U_Z := (Subtype.val : ↥U_Z → Z) ⁻¹' W_Z
  have hWU_open : IsOpen W_U := hWZ_open.preimage continuous_subtype_val
  let W_m_fin : Set (Fin m → ℝ) := (φ_Z.trans E_m) '' W_U
  have hWm_open : IsOpen W_m_fin := (φ_Z.trans E_m).isOpenMap _ hWU_open
  have hWm_ne : W_m_fin.Nonempty := ⟨(φ_Z.trans E_m) ⟨x, hxUZ⟩, ⟨x, hxUZ⟩, hxWZ, rfl⟩
  have hWm_mem : ∀ y ∈ W_m_fin, (φ_Z.symm (E_m.symm y)).1 ∈ ψ '' K := by
    rintro _ ⟨z, hz, rfl⟩
    have hinv : φ_Z.symm (E_m.symm ((φ_Z.trans E_m) z)) = z := by
      simp [Homeomorph.trans_apply]
    rw [hinv]
    exact hWZ_sub_K hz
  let g₂ : (Fin m → ℝ) → (Fin k → ℝ) := fun y =>
    if h : (φ_Z.symm (E_m.symm y)).1 ∈ ψ '' K then
      E_k (hK.symm ⟨(φ_Z.symm (E_m.symm y)).1, h⟩).1
    else 0
  have hg₂_cont : ContinuousOn g₂ W_m_fin := by
    rw [continuousOn_iff_continuous_restrict]
    let f₂ : ↥W_m_fin → ↥(ψ '' K) := fun y =>
      ⟨(φ_Z.symm (E_m.symm y.1)).1, hWm_mem y.1 y.2⟩
    have hf₂_cont : Continuous f₂ :=
      (continuous_subtype_val.comp (φ_Z.symm.continuous.comp
        (E_m.symm.continuous.comp continuous_subtype_val))).subtype_mk _
    have hcomp : Continuous (fun y : ↥W_m_fin => E_k (hK.symm (f₂ y)).1) :=
      E_k.continuous.comp (continuous_subtype_val.comp (hK.symm.continuous.comp hf₂_cont))
    refine hcomp.congr fun y => ?_
    change E_k (hK.symm ⟨(φ_Z.symm (E_m.symm y.1)).1, _⟩).1 = g₂ y.1
    simp only [g₂, dif_pos (hWm_mem y.1 y.2)]
  have hg₂_inj : Set.InjOn g₂ W_m_fin := by
    intro y₁ hy₁ y₂ hy₂ hEq
    have h1 := hWm_mem y₁ hy₁
    have h2 := hWm_mem y₂ hy₂
    simp only [g₂, dif_pos h1, dif_pos h2] at hEq
    have hKeq : hK.symm ⟨(φ_Z.symm (E_m.symm y₁)).1, h1⟩ =
        hK.symm ⟨(φ_Z.symm (E_m.symm y₂)).1, h2⟩ := Subtype.ext (E_k.injective hEq)
    have hZeq : (φ_Z.symm (E_m.symm y₁)).1 = (φ_Z.symm (E_m.symm y₂)).1 :=
      congrArg (fun p : ↥(ψ '' K) => p.1) (hK.symm.injective hKeq)
    exact E_m.symm.injective (φ_Z.symm.injective (Subtype.ext hZeq))
  have hmk : m ≤ k := le_of_continuousOn_injOn hWm_open hWm_ne g₂ hg₂_cont hg₂_inj
  exact le_antisymm hkm hmk

/-- 主定理：任意 `BanachSlicePre` 的线性化核维数等于正则轨迹的局部欧氏维数 `m`。 -/
theorem proved : BanachSliceKerDim := by
  intro V X _ _ _ _ W atlas J β D g n _ _ Idx _ data _ _ _ c _ τ _ hT2 A
  letI := τ A
  haveI : T2Space (ThickenedMapSpace J β (FinFam data A)) := hT2 A
  haveI : Small.{0} (ThickenedMapSpace J β (FinFam data A)) := small_thickened
  intro _ _ _ _ _ hLoc x _ s
  obtain ⟨O, γ, hO_open, h0_O, hγ0, hγ_mem_F, hγ_cont, hγ_inj, hγ_surj⟩ :=
    banach_ift_local_surj s.isOpen_B s.zero_mem_B s.F_zero s.contDiffOn_F s.surj_fderiv s.finDim_ker
  let ψ : SmoothOrient.Par (Module.finrank ℝ (LinearMap.ker (fderiv ℝ s.F 0))) →
      ↥(locus J β (FinFam data A)) := fun v => s.readout (γ v)
  have hψ0 : ψ 0 = x := by simp [ψ, hγ0, s.readout_zero]
  have hψ_cont : ContinuousOn ψ O :=
    s.continuousOn_readout.comp hγ_cont (fun v hv => hγ_mem_F v hv)
  have hψ_inj : Set.InjOn ψ O := by
    intro v₁ hv₁ v₂ hv₂ hEq
    exact hγ_inj hv₁ hv₂ (s.injOn_readout (hγ_mem_F v₁ hv₁) (hγ_mem_F v₂ hv₂) hEq)
  have hψ_nhds : ∀ U_O, IsOpen U_O → (0 : SmoothOrient.Par _) ∈ U_O → U_O ⊆ O →
      ψ '' U_O ∈ 𝓝 x := by
    intro U_O hUO_open h0_UO hUO_sub
    obtain ⟨V, hV_open, h0_V, hV_surj⟩ := hγ_surj U_O hUO_open h0_UO hUO_sub
    have hmem := s.nhds_readout V (hV_open.mem_nhds h0_V)
    refine Filter.mem_of_superset hmem ?_
    rintro _ ⟨w, ⟨hwV, hwB, hwF⟩, rfl⟩
    obtain ⟨v, hvU, rfl⟩ := hV_surj w hwV hwB hwF
    exact ⟨v, hvU, rfl⟩
  exact dim_eq_of_locallyEuclidean_and_param hLoc x O ψ hO_open h0_O hψ0 hψ_cont hψ_inj hψ_nhds

end ImplicitAtlas.Impl.Full.GW.AtlasRegularity.SmoothOrientChart.Banach.Dim.Main
end
