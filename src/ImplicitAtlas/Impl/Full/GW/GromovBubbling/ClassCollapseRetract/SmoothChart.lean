import ImplicitAtlas.Specs.Full.GW.StableMaps
import ImplicitAtlas.Impl.Full.GW.GromovBubbling.Neck.Coordinates

/-! Local holomorphic smooth coordinate charts on a curve patch, their shrinking, and
biholomorphic lifts between nearby normalizations. -/
noncomputable section
open scoped Manifold ContDiff Topology
open Filter

namespace ImplicitAtlas.Impl.Full.GW.GromovBubbling.ClassCollapseRetract

open ImplicitAtlas.Full ImplicitAtlas.Full.GW ImplicitAtlas.Full.DM ImplicitAtlas.Full.AN
open ImplicitAtlas.Impl.Full.GW.GromovBubbling.Neck

section FibreBasics

variable {g m : ℕ} (P : DM.CurvePatch g m) (b₀ : P.B)

/-- Points of `N_{b₀}` outside `branchPoints` map into the smooth locus of `P.T`. -/
theorem smooth_of_not_branchPoint {q : (P.obj b₀).val.curve.N}
    (hq : q ∉ (P.obj b₀).val.curve.branchPoints) :
    (P.realise b₀ ((P.obj b₀).val.curve.ν q)).val ∈ NodalSmooth P := by
  by_contra hns
  set p : P.F.fibre b₀ := P.realise b₀ ((P.obj b₀).val.curve.ν q) with hp
  obtain ⟨z, w, hzw, hlift⟩ := (P.geom.norm b₀).two_lifts p hns
  have hq_lift : (P.geom.norm b₀).ν (P.norm b₀ q) = p := (P.descent b₀ q).symm
  have hq_mem := (hlift (P.norm b₀ q)).mp hq_lift
  have hother : ∃ u : (P.geom.norm b₀).surface.carrier, u ≠ P.norm b₀ q ∧ (P.geom.norm b₀).ν u = p := by
    rcases hq_mem with hqz | hqw
    · exact ⟨w, by rw [hqz]; exact hzw.symm, (hlift w).mpr (Or.inr rfl)⟩
    · exact ⟨z, by rw [hqw]; exact hzw, (hlift z).mpr (Or.inl rfl)⟩
  obtain ⟨u, hu_ne, hu_eq⟩ := hother
  set q' : (P.obj b₀).val.curve.N := (P.norm b₀).symm u
  have hqq' : q ≠ q' := by
    intro heq
    apply hu_ne
    have := congrArg (P.norm b₀) heq
    simpa [q'] using this.symm
  have hν_eq : (P.obj b₀).val.curve.ν q = (P.obj b₀).val.curve.ν q' := by
    apply (P.realise b₀).injective
    rw [P.descent b₀ q', show P.norm b₀ q' = u from (P.norm b₀).apply_symm_apply u, hu_eq]
  exact hq ⟨q', hqq', hν_eq⟩

/-- Non-smooth points on the central fibre are finite (they correspond to nodes of `C_{b₀}`). -/
theorem finite_fibre_nodes : (P.F.fibre b₀ \ NodalSmooth P).Finite := by
  have hsub : P.F.fibre b₀ \ NodalSmooth P ⊆
      (fun x : (P.obj b₀).val.curve.C => (P.realise b₀ x).val) '' (P.obj b₀).val.curve.nodes := by
    intro y ⟨hyF, hyns⟩
    set p : P.F.fibre b₀ := ⟨y, hyF⟩
    obtain ⟨z, w, hzw, hlift⟩ := (P.geom.norm b₀).two_lifts p hyns
    refine ⟨(P.realise b₀).symm p, ?_, ?_⟩
    · refine ⟨(P.norm b₀).symm z, (P.norm b₀).symm w, ?_, ?_, ?_⟩
      · intro h; exact hzw ((P.norm b₀).symm.injective h)
      · apply (P.realise b₀).injective
        rw [P.descent, (P.norm b₀).apply_symm_apply, (P.realise b₀).apply_symm_apply]
        exact (hlift z).mpr (Or.inl rfl)
      · apply (P.realise b₀).injective
        rw [P.descent, (P.norm b₀).apply_symm_apply, (P.realise b₀).apply_symm_apply]
        exact (hlift w).mpr (Or.inr rfl)
    · exact congrArg Subtype.val ((P.realise b₀).apply_symm_apply p)
  exact ((P.obj b₀).val.curve.nodes_finite.image _).subset hsub

end FibreBasics

/-- A holomorphic smooth product chart `B0 × B(0, r) ≃ W ⊆ P.T` centered at a smooth point of the
central fibre `F_{b₀}`. -/
structure SmoothChart {g m : ℕ} (P : DM.CurvePatch g m) (b₀ : P.B) where
  B0 : Set P.B
  r : ℝ
  hr : 0 < r
  hB0 : IsOpen B0
  hb₀ : b₀ ∈ B0
  Φ : P.B → ℂ → P.T
  τ : P.T → ℂ
  W : Set P.T
  hW : IsOpen W
  hΦ_cont : ContinuousOn (fun q : P.B × ℂ => Φ q.1 q.2) (B0 ×ˢ Metric.ball 0 r)
  hτ_hol : ContMDiffOn 𝓘(ℂ, TotalModel g m) 𝓘(ℂ, ℂ) ω τ W
  hW_proj : ∀ y ∈ W, P.F.proj y ∈ B0
  hW_τ : ∀ y ∈ W, τ y ∈ Metric.ball (0 : ℂ) r
  hW_inv : ∀ y ∈ W, Φ (P.F.proj y) (τ y) = y
  hΦ_mem : ∀ b ∈ B0, ∀ t ∈ Metric.ball (0 : ℂ) r, Φ b t ∈ W
  hΦ_proj : ∀ b ∈ B0, ∀ t ∈ Metric.ball (0 : ℂ) r, P.F.proj (Φ b t) = b
  hΦ_smooth : ∀ b ∈ B0, ∀ t ∈ Metric.ball (0 : ℂ) r, Φ b t ∈ NodalSmooth P
  hΦ_τ : ∀ b ∈ B0, ∀ t ∈ Metric.ball (0 : ℂ) r, τ (Φ b t) = t
  hΦ_hol : ∀ b ∈ B0, ContMDiffOn 𝓘(ℂ, ℂ) 𝓘(ℂ, TotalModel g m) ω (Φ b) (Metric.ball 0 r)
  hΦ_inj : ∀ b ∈ B0, Set.InjOn (Φ b) (Metric.ball 0 r)

namespace SmoothChart

variable {g m : ℕ} {P : DM.CurvePatch g m} {b₀ : P.B}

/-- Shrink a `SmoothChart` to a smaller open base neighborhood `B1 ⊆ B0` and smaller radius `r1 ≤ r`. -/
def shrink (C : SmoothChart P b₀) (B1 : Set P.B) (hB1 : IsOpen B1) (hb1 : b₀ ∈ B1)
    (hB1_sub : B1 ⊆ C.B0) (r1 : ℝ) (hr1 : 0 < r1) (hr1_le : r1 ≤ C.r) :
    SmoothChart P b₀ where
  B0 := B1
  r := r1
  hr := hr1
  hB0 := hB1
  hb₀ := hb1
  Φ := C.Φ
  τ := C.τ
  W := C.W ∩ P.F.proj ⁻¹' B1 ∩ C.τ ⁻¹' Metric.ball 0 r1
  hW := by
    have h1 : IsOpen (C.W ∩ C.τ ⁻¹' Metric.ball 0 r1) :=
      C.hτ_hol.continuousOn.isOpen_inter_preimage C.hW Metric.isOpen_ball
    have h2 : C.W ∩ P.F.proj ⁻¹' B1 ∩ C.τ ⁻¹' Metric.ball 0 r1 =
        (C.W ∩ C.τ ⁻¹' Metric.ball 0 r1) ∩ P.F.proj ⁻¹' B1 := by
      ext y; simp only [Set.mem_inter_iff]; tauto
    rw [h2]
    exact h1.inter (hB1.preimage P.F.proj_continuous)
  hΦ_cont := C.hΦ_cont.mono (Set.prod_mono hB1_sub (Metric.ball_subset_ball hr1_le))
  hτ_hol := C.hτ_hol.mono (fun y hy => hy.1.1)
  hW_proj := fun _ hy => hy.1.2
  hW_τ := fun _ hy => hy.2
  hW_inv := fun y hy => C.hW_inv y hy.1.1
  hΦ_mem := fun b hb t ht => by
    have ht' : t ∈ Metric.ball (0 : ℂ) C.r := Metric.ball_subset_ball hr1_le ht
    refine ⟨⟨C.hΦ_mem b (hB1_sub hb) t ht', ?_⟩, ?_⟩
    · show P.F.proj (C.Φ b t) ∈ B1
      rw [C.hΦ_proj b (hB1_sub hb) t ht']; exact hb
    · show C.τ (C.Φ b t) ∈ Metric.ball 0 r1
      rw [C.hΦ_τ b (hB1_sub hb) t ht']; exact ht
  hΦ_proj := fun b hb t ht => C.hΦ_proj b (hB1_sub hb) t (Metric.ball_subset_ball hr1_le ht)
  hΦ_smooth := fun b hb t ht => C.hΦ_smooth b (hB1_sub hb) t (Metric.ball_subset_ball hr1_le ht)
  hΦ_τ := fun b hb t ht => C.hΦ_τ b (hB1_sub hb) t (Metric.ball_subset_ball hr1_le ht)
  hΦ_hol := fun b hb => (C.hΦ_hol b (hB1_sub hb)).mono (Metric.ball_subset_ball hr1_le)
  hΦ_inj := fun b hb => (C.hΦ_inj b (hB1_sub hb)).mono (Metric.ball_subset_ball hr1_le)

lemma shrink_W_subset (C : SmoothChart P b₀) (B1 : Set P.B) (hB1 : IsOpen B1) (hb1 : b₀ ∈ B1)
    (hB1_sub : B1 ⊆ C.B0) (r1 : ℝ) (hr1 : 0 < r1) (hr1_le : r1 ≤ C.r) :
    (C.shrink B1 hB1 hb1 hB1_sub r1 hr1 hr1_le).W ⊆ C.W :=
  fun _ hy => hy.1.1

end SmoothChart

/-- Construct a `SmoothChart` centered at any smooth point `c` of the central fibre `F_{b₀}`. -/
theorem exists_smooth_chart {g m : ℕ} (P : DM.CurvePatch g m) (b₀ : P.B) (c : P.T)
    (hcF : P.F.proj c = b₀) (hc : c ∈ NodalSmooth P) :
    ∃ C : SmoothChart P b₀, C.Φ b₀ 0 = c := by
  classical
  set χT := chartAt (TotalModel g m) c with hχT
  set χB := chartAt (BaseModel g m) b₀ with hχB
  set w0 : TotalModel g m := χT c with hw0
  set F : TotalModel g m → BaseModel g m := fun w => χB (P.F.proj (χT.symm w)) with hF
  have hw0t : w0 ∈ χT.target := mem_chart_target _ c
  have hχ0 : χT.symm w0 = c := χT.left_inv (mem_chart_source _ c)
  have hFa : AnalyticAt ℂ F w0 := by
    have h1 := P.hol c
    rw [contMDiffAt_iff] at h1
    have h2 := h1.2
    simp only [extChartAt, PartialHomeomorph.extend, modelWithCornersSelf_partialEquiv,
      PartialEquiv.trans_refl, modelWithCornersSelf_coe, Set.range_id] at h2
    rw [hcF] at h2
    exact (contDiffWithinAt_univ.1 h2).analyticAt
  have hsurj : Function.Surjective (fderiv ℂ F w0) := by
    have hd : MDifferentiableAt 𝓘(ℝ, TotalModel g m) 𝓘(ℝ, BaseModel g m) P.F.proj c :=
      (P.geom.projection c).mdifferentiableAt (by decide)
    have h1 : mfderiv 𝓘(ℝ, TotalModel g m) 𝓘(ℝ, BaseModel g m) P.F.proj c = fderiv ℝ F w0 := by
      rw [mfderiv, if_pos hd]
      simp only [writtenInExtChartAt, extChartAt, PartialHomeomorph.extend,
        modelWithCornersSelf_partialEquiv, PartialEquiv.trans_refl, modelWithCornersSelf_coe,
        Set.range_id, fderivWithin_univ, hcF]
      rfl
    have h2 : Function.Surjective (fderiv ℝ F w0) := h1 ▸ hc
    rwa [hFa.differentiableAt.fderiv_restrictScalars ℝ] at h2
  set A : TotalModel g m →L[ℂ] BaseModel g m := fderiv ℂ F w0 with hA
  have hker : Module.finrank ℂ (LinearMap.ker (A : TotalModel g m →ₗ[ℂ] BaseModel g m)) = 1 := by
    have h := LinearMap.finrank_range_add_finrank_ker (A : TotalModel g m →ₗ[ℂ] BaseModel g m)
    have hr : LinearMap.range (A : TotalModel g m →ₗ[ℂ] BaseModel g m) = ⊤ :=
      LinearMap.range_eq_top.2 hsurj
    rw [hr, finrank_top, Module.finrank_fin_fun, Module.finrank_fin_fun] at h
    omega
  obtain ⟨⟨v, hv⟩, hv0, hspan⟩ := finrank_eq_one_iff'.1 hker
  have hvne : v ≠ 0 := fun h => hv0 (Subtype.ext h)
  obtain ⟨i, hi⟩ : ∃ i, v i ≠ 0 := by
    by_contra h
    exact hvne (funext fun i => by_contra fun hi => h ⟨i, hi⟩)
  set L : TotalModel g m →L[ℂ] BaseModel g m × ℂ :=
    A.prod (ContinuousLinearMap.proj (R := ℂ) (φ := fun _ => ℂ) i) with hL
  have hLinj : Function.Injective (L : TotalModel g m →ₗ[ℂ] BaseModel g m × ℂ) := by
    refine (injective_iff_map_eq_zero _).2 fun u hu => ?_
    have h1 : A u = 0 := congrArg Prod.fst hu
    have h2 : u i = 0 := congrArg Prod.snd hu
    obtain ⟨l, hl⟩ := hspan ⟨u, h1⟩
    have h3 : l • v = u := congrArg Subtype.val hl
    have h4 : l * v i = 0 := by rw [← h2, ← h3]; rfl
    have h5 : l = 0 := (mul_eq_zero.1 h4).resolve_right hi
    rw [← h3, h5, zero_smul]
  have hdim : Module.finrank ℂ (TotalModel g m) = Module.finrank ℂ (BaseModel g m × ℂ) := by
    rw [Module.finrank_prod, Module.finrank_fin_fun, Module.finrank_fin_fun, Module.finrank_self]
  set Le : TotalModel g m ≃L[ℂ] BaseModel g m × ℂ :=
    (LinearEquiv.ofBijective (L : TotalModel g m →ₗ[ℂ] BaseModel g m × ℂ)
      ⟨hLinj, (LinearMap.injective_iff_surjective_of_finrank_eq_finrank hdim).1
        hLinj⟩).toContinuousLinearEquiv with hLe
  set G : TotalModel g m → BaseModel g m × ℂ := fun w => (F w, w i) with hG
  have hGa : AnalyticAt ℂ G w0 :=
    hFa.prod ((ContinuousLinearMap.proj (R := ℂ) (φ := fun _ => ℂ) i).analyticAt w0)
  have hGd : HasFDerivAt G (Le : TotalModel g m →L[ℂ] BaseModel g m × ℂ) w0 :=
    hFa.differentiableAt.hasFDerivAt.prod
      (ContinuousLinearMap.proj (R := ℂ) (φ := fun _ => ℂ) i).hasFDerivAt
  obtain ⟨e, hwe, hec, hbi⟩ :=
    ImplicitAtlas.Full.DM.Impl.Deformation.exists_biholo hGa Le hGd
  set t0 : ℂ := w0 i with ht0
  set u0 : BaseModel g m := χB b₀ with hu0
  have he0 : e w0 = (u0, t0) := by
    rw [hec]; simp only [hG, hF, hχ0, hcF, ← hu0, ← ht0]
  have hp0 : (u0, t0) ∈ e.target := he0 ▸ e.map_source hwe
  have hes0 : e.symm (u0, t0) = w0 := by rw [← he0, e.left_inv hwe]
  set Ω : Set (BaseModel g m × ℂ) := e.target ∩ e.symm ⁻¹' (χT.target ∩ χT.symm ⁻¹'
    (NodalSmooth P ∩ P.F.proj ⁻¹' χB.source)) with hΩ
  have hΩo : IsOpen Ω := by
    refine e.continuousOn_symm.isOpen_inter_preimage e.open_target ?_
    exact χT.continuousOn_symm.isOpen_inter_preimage χT.open_target
      ((isOpen_nodalSmooth P).inter (χB.open_source.preimage P.F.proj_continuous))
  have hΩ0 : (u0, t0) ∈ Ω := by
    refine ⟨hp0, ?_⟩
    show e.symm (u0, t0) ∈ χT.target ∩ χT.symm ⁻¹' _
    rw [hes0]
    refine ⟨hw0t, ?_⟩
    show χT.symm w0 ∈ NodalSmooth P ∩ P.F.proj ⁻¹' χB.source
    rw [hχ0]
    refine ⟨hc, ?_⟩
    show P.F.proj c ∈ χB.source
    rw [hcF]
    exact mem_chart_source _ _
  obtain ⟨V, I, hVo, hIo, hV0, hI0, hVI⟩ := isOpen_prod_iff.1 hΩo u0 t0 hΩ0
  obtain ⟨r, hr, hrI⟩ := Metric.isOpen_iff.1 hIo t0 hI0
  have hmem : ∀ u ∈ V, ∀ t ∈ Metric.ball (0 : ℂ) r, (u, t + t0) ∈ Ω := by
    intro u hu t ht
    refine hVI ⟨hu, hrI ?_⟩
    rw [Metric.mem_ball, dist_eq_norm] at ht ⊢
    rw [sub_zero] at ht
    rwa [add_sub_cancel_right]
  set Φ : P.B → ℂ → P.T := fun b t => χT.symm (e.symm (χB b, t + t0)) with hΦ
  set τ : P.T → ℂ := fun y => (e (χT y)).2 - t0 with hτ
  set B0 : Set P.B := χB.source ∩ χB ⁻¹' V with hB0
  have hB0o : IsOpen B0 := χB.continuousOn.isOpen_inter_preimage χB.open_source hVo
  have hb0B0 : b₀ ∈ B0 := ⟨mem_chart_source _ _, hV0⟩
  set W : Set P.T :=
    χT.source ∩ χT ⁻¹' (e.source ∩ e ⁻¹' (V ×ˢ Metric.ball t0 r)) with hW
  have hWo : IsOpen W := by
    refine χT.continuousOn.isOpen_inter_preimage χT.open_source ?_
    exact e.continuousOn.isOpen_inter_preimage e.open_source (hVo.prod Metric.isOpen_ball)
  have hW_e_mem : ∀ y ∈ W, e (χT y) ∈ Ω := by
    intro y hy
    exact hVI ⟨hy.2.2.1, hrI hy.2.2.2⟩
  have hW_proj : ∀ y ∈ W, P.F.proj y ∈ B0 := by
    intro y hy
    have hΩy := hW_e_mem y hy
    have hy_eq : χT.symm (e.symm (e (χT y))) = y := by
      rw [e.left_inv hy.2.1, χT.left_inv hy.1]
    have hsrc : P.F.proj y ∈ χB.source := by
      have := hΩy.2.2.2
      exact hy_eq ▸ this
    have hval : χB (P.F.proj y) ∈ V := by
      have h1 : e (χT y) = (χB (P.F.proj y), (χT y) i) := by
        rw [hec]; simp only [hG, hF, χT.left_inv hy.1]
      have h2 := hy.2.2.1
      rwa [h1] at h2
    exact ⟨hsrc, hval⟩
  have hW_τ : ∀ y ∈ W, τ y ∈ Metric.ball (0 : ℂ) r := by
    intro y hy
    have h2 : (e (χT y)).2 ∈ Metric.ball t0 r := hy.2.2.2
    rw [Metric.mem_ball, dist_eq_norm] at h2 ⊢
    simpa [hτ] using h2
  have hW_inv : ∀ y ∈ W, Φ (P.F.proj y) (τ y) = y := by
    intro y hy
    have h1 : e (χT y) = (χB (P.F.proj y), (χT y) i) := by
      rw [hec]; simp only [hG, hF, χT.left_inv hy.1]
    have h2 : (χB (P.F.proj y), τ y + t0) = e (χT y) := by
      simp only [hτ, sub_add_cancel, h1]
    simp only [hΦ, h2, e.left_inv hy.2.1, χT.left_inv hy.1]
  have hΦ_proj_sm : ∀ b ∈ B0, ∀ t ∈ Metric.ball (0 : ℂ) r,
      P.F.proj (Φ b t) = b ∧ Φ b t ∈ NodalSmooth P := by
    intro b hb t ht
    have h := hmem _ hb.2 t ht
    have h1 : Φ b t ∈ NodalSmooth P := h.2.2.1
    have h2 : P.F.proj (Φ b t) ∈ χB.source := h.2.2.2
    have h3 : χB (P.F.proj (Φ b t)) = χB b := by
      have h4 := e.right_inv h.1
      rw [hec] at h4
      exact congrArg Prod.fst h4
    exact ⟨χB.injOn h2 hb.1 h3, h1⟩
  have hΦ_mem : ∀ b ∈ B0, ∀ t ∈ Metric.ball (0 : ℂ) r, Φ b t ∈ W := by
    intro b hb t ht
    have h := hmem _ hb.2 t ht
    have hmem_src : Φ b t ∈ χT.source := χT.map_target h.2.1
    have hχ_eq : χT (Φ b t) = e.symm (χB b, t + t0) := χT.right_inv h.2.1
    refine ⟨hmem_src, ?_, ?_⟩
    · show χT (Φ b t) ∈ e.source
      rw [hχ_eq]; exact e.map_target h.1
    · show e (χT (Φ b t)) ∈ V ×ˢ Metric.ball t0 r
      rw [hχ_eq, e.right_inv h.1]
      refine ⟨hb.2, ?_⟩
      rw [Metric.mem_ball, dist_eq_norm] at ht ⊢
      simpa using ht
  have hΦ_τ : ∀ b ∈ B0, ∀ t ∈ Metric.ball (0 : ℂ) r, τ (Φ b t) = t := by
    intro b hb t ht
    have h := hmem _ hb.2 t ht
    simp only [hτ, hΦ, χT.right_inv h.2.1, e.right_inv h.1, add_sub_cancel_right]
  refine ⟨{
    B0 := B0
    r := r
    hr := hr
    hB0 := hB0o
    hb₀ := hb0B0
    Φ := Φ
    τ := τ
    W := W
    hW := hWo
    hΦ_cont := by
      have h1 : ContinuousOn (fun q : P.B × ℂ => (χB q.1, q.2 + t0)) (B0 ×ˢ Metric.ball 0 r) :=
        (χB.continuousOn.mono (fun _ h => h.1)).comp continuousOn_fst (fun _ h => h.1) |>.prod
          (continuousOn_snd.add continuousOn_const)
      have h2 : Set.MapsTo (fun q : P.B × ℂ => (χB q.1, q.2 + t0)) (B0 ×ˢ Metric.ball 0 r)
          e.target := fun q hq => (hmem _ hq.1.2 _ hq.2).1
      have h3 : ContinuousOn (fun q : P.B × ℂ => e.symm (χB q.1, q.2 + t0))
          (B0 ×ˢ Metric.ball 0 r) := e.continuousOn_symm.comp h1 h2
      have h4 : Set.MapsTo (fun q : P.B × ℂ => e.symm (χB q.1, q.2 + t0))
          (B0 ×ˢ Metric.ball 0 r) χT.target := fun q hq => (hmem _ hq.1.2 _ hq.2).2.1
      exact χT.continuousOn_symm.comp h3 h4
    hτ_hol := by
      intro y hy
      have h1 : ContMDiffAt 𝓘(ℂ, TotalModel g m) 𝓘(ℂ, TotalModel g m) ω χT y :=
        contMDiffOn_chart.contMDiffAt (χT.open_source.mem_nhds hy.1)
      have h2 : ContMDiffAt 𝓘(ℂ, TotalModel g m) 𝓘(ℂ, BaseModel g m × ℂ) ω e (χT y) :=
        (hbi.fwd _ hy.2.1).contDiffAt.contMDiffAt
      have h3 : ContMDiffAt 𝓘(ℂ, BaseModel g m × ℂ) 𝓘(ℂ, ℂ) ω (fun p : BaseModel g m × ℂ => p.2 - t0)
          (e (χT y)) :=
        ((contDiff_snd.sub contDiff_const).contDiffAt).contMDiffAt
      exact (h3.comp y (h2.comp y h1)).contMDiffWithinAt
    hW_proj := hW_proj
    hW_τ := hW_τ
    hW_inv := hW_inv
    hΦ_mem := hΦ_mem
    hΦ_proj := fun b hb t ht => (hΦ_proj_sm b hb t ht).1
    hΦ_smooth := fun b hb t ht => (hΦ_proj_sm b hb t ht).2
    hΦ_τ := hΦ_τ
    hΦ_hol := by
      intro b hb t ht
      have h := hmem _ hb.2 t ht
      have h1 : AnalyticAt ℂ (fun s : ℂ => e.symm (χB b, s + t0)) t :=
        (hbi.inv _ h.1).comp (f := fun s : ℂ => (χB b, s + t0))
          (analyticAt_const.prod (analyticAt_id.add analyticAt_const))
      have h2 : ContMDiffAt 𝓘(ℂ, TotalModel g m) 𝓘(ℂ, TotalModel g m) ω χT.symm
          (e.symm (χB b, t + t0)) :=
        contMDiffOn_chart_symm.contMDiffAt (χT.open_target.mem_nhds h.2.1)
      exact (h2.comp t h1.contDiffAt.contMDiffAt).contMDiffWithinAt
    hΦ_inj := by
      intro b hb s hs t ht hst
      have h1 := χT.symm.injOn (hmem _ hb.2 s hs).2.1 (hmem _ hb.2 t ht).2.1 hst
      have h2 := e.symm.injOn (hmem _ hb.2 s hs).1 (hmem _ hb.2 t ht).1 h1
      exact add_right_cancel (congrArg Prod.snd h2)
  }, ?_⟩
  simp only [hΦ, ← hu0, zero_add, hes0, hχ0]

/-- Given a `SmoothChart` `C` centered at `p_q = ν₀ q` (`q ∉ branchPoints`), and any `b ∈ C.B0`,
the projection `y ↦ C.Φ b₀ (C.τ y)` induces a biholomorphic `PartialHomeomorph` from
`S_b = {y : N_b | ν_b y ∈ C.W}` to `S_0 = {x : N_{b₀} | ν₀ x ∈ C.W}` covering `q`. -/
theorem smoothChart_biholo_lift {g m : ℕ} (P : DM.CurvePatch g m) (hP : CurvePatchHolomorphic P)
    (b₀ : P.B) (C : SmoothChart P b₀) (q : (P.obj b₀).val.curve.N)
    (hq : C.Φ b₀ 0 = (P.realise b₀ ((P.obj b₀).val.curve.ν q)).val)
    (b : P.B) (hb : b ∈ C.B0) :
    ∃ h : PartialHomeomorph (P.obj b).val.curve.N (P.obj b₀).val.curve.N,
      h.source = {y | (P.realise b ((P.obj b).val.curve.ν y)).val ∈ C.W} ∧
      ContMDiffOn 𝓘(ℂ, ℂ) 𝓘(ℂ, ℂ) ω h h.source ∧
      ContMDiffOn 𝓘(ℂ, ℂ) 𝓘(ℂ, ℂ) ω h.symm h.target ∧
      q ∈ h.target ∧
      ∀ y ∈ h.source,
        (P.realise b₀ ((P.obj b₀).val.curve.ν (h y))).val =
          C.Φ b₀ (C.τ (P.realise b ((P.obj b).val.curve.ν y)).val) := by
  -- Lift `C.Φ b` and `C.Φ b₀` to normalizations `N_b` and `N_{b₀}`
  obtain ⟨σb, hσb_hol, _, hσb_eq⟩ := exists_lift P hP b (C.Φ b) (Metric.ball 0 C.r)
    Metric.isOpen_ball (C.hΦ_hol b hb) (C.hΦ_inj b hb)
    (fun t ht => ⟨C.hΦ_proj b hb t ht, C.hΦ_smooth b hb t ht⟩)
  obtain ⟨σ0, hσ0_hol, _, hσ0_eq⟩ := exists_lift P hP b₀ (C.Φ b₀) (Metric.ball 0 C.r)
    Metric.isOpen_ball (C.hΦ_hol b₀ C.hb₀) (C.hΦ_inj b₀ C.hb₀)
    (fun t ht => ⟨C.hΦ_proj b₀ C.hb₀ t ht, C.hΦ_smooth b₀ C.hb₀ t ht⟩)
  set αb : ℂ → (P.obj b).val.curve.N := fun t => (P.norm b).symm (σb t)
  set α0 : ℂ → (P.obj b₀).val.curve.N := fun t => (P.norm b₀).symm (σ0 t)
  set emb_b : (P.obj b).val.curve.N → P.T := fun y => (P.realise b ((P.obj b).val.curve.ν y)).val
  set emb_0 : (P.obj b₀).val.curve.N → P.T := fun x => (P.realise b₀ ((P.obj b₀).val.curve.ν x)).val
  have hemb_b_hol : ContMDiff 𝓘(ℂ, ℂ) 𝓘(ℂ, TotalModel g m) ω emb_b := by
    have heq : emb_b = (fun z => ((P.geom.norm b).ν z).val) ∘ (P.norm b) := by
      funext y; simp only [emb_b, Function.comp_apply, P.descent]
    rw [heq]; exact (hP b).comp (P.norm b).contMDiff
  have hemb_0_hol : ContMDiff 𝓘(ℂ, ℂ) 𝓘(ℂ, TotalModel g m) ω emb_0 := by
    have heq : emb_0 = (fun z => ((P.geom.norm b₀).ν z).val) ∘ (P.norm b₀) := by
      funext x; simp only [emb_0, Function.comp_apply, P.descent]
    rw [heq]; exact (hP b₀).comp (P.norm b₀).contMDiff
  have hαb_hol : ContMDiffOn 𝓘(ℂ, ℂ) 𝓘(ℂ, ℂ) ω αb (Metric.ball 0 C.r) :=
    (P.norm b).symm.contMDiff.comp_contMDiffOn hσb_hol
  have hα0_hol : ContMDiffOn 𝓘(ℂ, ℂ) 𝓘(ℂ, ℂ) ω α0 (Metric.ball 0 C.r) :=
    (P.norm b₀).symm.contMDiff.comp_contMDiffOn hσ0_hol
  have hαb_eq : ∀ t ∈ Metric.ball (0 : ℂ) C.r, emb_b (αb t) = C.Φ b t := by
    intro t ht
    simp only [emb_b, αb, P.descent, (P.norm b).apply_symm_apply]
    exact hσb_eq t ht
  have hα0_eq : ∀ t ∈ Metric.ball (0 : ℂ) C.r, emb_0 (α0 t) = C.Φ b₀ t := by
    intro t ht
    simp only [emb_0, α0, P.descent, (P.norm b₀).apply_symm_apply]
    exact hσ0_eq t ht
  set Sb : Set (P.obj b).val.curve.N := emb_b ⁻¹' C.W
  set S0 : Set (P.obj b₀).val.curve.N := emb_0 ⁻¹' C.W
  have hSb_open : IsOpen Sb := C.hW.preimage hemb_b_hol.continuous
  have hS0_open : IsOpen S0 := C.hW.preimage hemb_0_hol.continuous
  set τb : (P.obj b).val.curve.N → ℂ := C.τ ∘ emb_b
  set τ0 : (P.obj b₀).val.curve.N → ℂ := C.τ ∘ emb_0
  have hτb_hol : ContMDiffOn 𝓘(ℂ, ℂ) 𝓘(ℂ, ℂ) ω τb Sb :=
    C.hτ_hol.comp hemb_b_hol.contMDiffOn (fun _ hy => hy)
  have hτ0_hol : ContMDiffOn 𝓘(ℂ, ℂ) 𝓘(ℂ, ℂ) ω τ0 S0 :=
    C.hτ_hol.comp hemb_0_hol.contMDiffOn (fun _ hx => hx)
  have hαb_τb : ∀ y ∈ Sb, αb (τb y) = y := by
    intro y hy
    have hτ_mem : τb y ∈ Metric.ball (0 : ℂ) C.r := C.hW_τ (emb_b y) hy
    have hproj : P.F.proj (emb_b y) = b := (P.realise b _).property
    have hval : emb_b (αb (τb y)) = emb_b y := by
      rw [hαb_eq _ hτ_mem, ← hproj]; exact C.hW_inv (emb_b y) hy
    have hsm : emb_b (αb (τb y)) ∈ NodalSmooth P := by
      rw [hαb_eq _ hτ_mem]; exact C.hΦ_smooth b hb _ hτ_mem
    have hν : (P.geom.norm b).ν (P.norm b (αb (τb y))) = (P.geom.norm b).ν (P.norm b y) := by
      apply Subtype.ext
      simpa only [emb_b, P.descent] using hval
    have hsm' : ((P.geom.norm b).ν (P.norm b (αb (τb y)))).val ∈ NodalSmooth P := by
      simpa only [emb_b, P.descent] using hsm
    exact (P.norm b).injective ((P.geom.norm b).unique_lift _ _ hsm' hν)
  have hα0_τ0 : ∀ x ∈ S0, α0 (τ0 x) = x := by
    intro x hx
    have hτ_mem : τ0 x ∈ Metric.ball (0 : ℂ) C.r := C.hW_τ (emb_0 x) hx
    have hproj : P.F.proj (emb_0 x) = b₀ := (P.realise b₀ _).property
    have hval : emb_0 (α0 (τ0 x)) = emb_0 x := by
      rw [hα0_eq _ hτ_mem]
      have hinv := C.hW_inv (emb_0 x) hx
      rwa [hproj] at hinv
    have hsm : emb_0 (α0 (τ0 x)) ∈ NodalSmooth P := by
      rw [hα0_eq _ hτ_mem]; exact C.hΦ_smooth b₀ C.hb₀ _ hτ_mem
    have hν : (P.geom.norm b₀).ν (P.norm b₀ (α0 (τ0 x))) = (P.geom.norm b₀).ν (P.norm b₀ x) := by
      apply Subtype.ext
      simpa only [emb_0, P.descent] using hval
    have hsm' : ((P.geom.norm b₀).ν (P.norm b₀ (α0 (τ0 x)))).val ∈ NodalSmooth P := by
      simpa only [emb_0, P.descent] using hsm
    exact (P.norm b₀).injective ((P.geom.norm b₀).unique_lift _ _ hsm' hν)
  have hto_maps : Set.MapsTo (α0 ∘ τb) Sb S0 := by
    intro y hy
    have hτ_mem : τb y ∈ Metric.ball (0 : ℂ) C.r := C.hW_τ (emb_b y) hy
    show emb_0 (α0 (τb y)) ∈ C.W
    rw [hα0_eq _ hτ_mem]
    exact C.hΦ_mem b₀ C.hb₀ _ hτ_mem
  have hinv_maps : Set.MapsTo (αb ∘ τ0) S0 Sb := by
    intro x hx
    have hτ_mem : τ0 x ∈ Metric.ball (0 : ℂ) C.r := C.hW_τ (emb_0 x) hx
    show emb_b (αb (τ0 x)) ∈ C.W
    rw [hαb_eq _ hτ_mem]
    exact C.hΦ_mem b hb _ hτ_mem
  have hleft : ∀ y ∈ Sb, (αb ∘ τ0) ((α0 ∘ τb) y) = y := by
    intro y hy
    have hτ_mem : τb y ∈ Metric.ball (0 : ℂ) C.r := C.hW_τ (emb_b y) hy
    show αb (C.τ (emb_0 (α0 (τb y)))) = y
    rw [hα0_eq _ hτ_mem, C.hΦ_τ b₀ C.hb₀ _ hτ_mem]
    exact hαb_τb y hy
  have hright : ∀ x ∈ S0, (α0 ∘ τb) ((αb ∘ τ0) x) = x := by
    intro x hx
    have hτ_mem : τ0 x ∈ Metric.ball (0 : ℂ) C.r := C.hW_τ (emb_0 x) hx
    show α0 (C.τ (emb_b (αb (τ0 x)))) = x
    rw [hαb_eq _ hτ_mem, C.hΦ_τ b hb _ hτ_mem]
    exact hα0_τ0 x hx
  have hfwd_hol : ContMDiffOn 𝓘(ℂ, ℂ) 𝓘(ℂ, ℂ) ω (α0 ∘ τb) Sb :=
    hα0_hol.comp hτb_hol (fun y hy => C.hW_τ (emb_b y) hy)
  have hinv_hol : ContMDiffOn 𝓘(ℂ, ℂ) 𝓘(ℂ, ℂ) ω (αb ∘ τ0) S0 :=
    hαb_hol.comp hτ0_hol (fun x hx => C.hW_τ (emb_0 x) hx)
  let h : PartialHomeomorph (P.obj b).val.curve.N (P.obj b₀).val.curve.N := {
    toFun := α0 ∘ τb
    invFun := αb ∘ τ0
    source := Sb
    target := S0
    map_source' := hto_maps
    map_target' := hinv_maps
    left_inv' := hleft
    right_inv' := hright
    open_source := hSb_open
    open_target := hS0_open
    continuousOn_toFun := hfwd_hol.continuousOn
    continuousOn_invFun := hinv_hol.continuousOn
  }
  refine ⟨h, rfl, hfwd_hol, hinv_hol, ?_, ?_⟩
  · show (P.realise b₀ ((P.obj b₀).val.curve.ν q)).val ∈ C.W
    rw [← hq]
    exact C.hΦ_mem b₀ C.hb₀ 0 (Metric.mem_ball_self C.hr)
  · intro y hy
    exact hα0_eq (τb y) (C.hW_τ (emb_b y) hy)

end ImplicitAtlas.Impl.Full.GW.GromovBubbling.ClassCollapseRetract
end
