import ImplicitAtlas.Specs.Full.DM.GromovBasis
import ImplicitAtlas.Impl.Full.DM.Deformation.NodeNormalForm.Basic

/-! Holomorphic coordinates on the total space of a curve patch near a smooth point and near a
node, and the lift of holomorphic discs in a fibre to its normalization. -/
noncomputable section
open scoped Manifold ContDiff Topology
open Filter

namespace ImplicitAtlas.Impl.Full.GW.GromovBubbling.Neck

open ImplicitAtlas.Full ImplicitAtlas.Full.DM

/-- A holomorphic map is differentiable for the underlying real structures. -/
theorem mdiff_real {G G' : Type*} [NormedAddCommGroup G] [NormedSpace ℂ G]
    [NormedAddCommGroup G'] [NormedSpace ℂ G'] {N N' : Type*} [TopologicalSpace N]
    [ChartedSpace G N] [TopologicalSpace N'] [ChartedSpace G' N'] {f : N → N'} {s : Set N} {x : N}
    (hf : ContMDiffOn 𝓘(ℂ, G) 𝓘(ℂ, G') ω f s) (hs : s ∈ 𝓝 x) :
    MDifferentiableAt 𝓘(ℝ, G) 𝓘(ℝ, G') f x := by
  have h := hf.contMDiffAt hs
  rw [contMDiffAt_iff] at h
  have h1 : ContMDiffAt 𝓘(ℝ, G) 𝓘(ℝ, G') 1 f x := by
    rw [contMDiffAt_iff]
    exact ⟨h.1, (h.2.restrict_scalars ℝ).of_le le_top⟩
  exact h1.mdifferentiableAt le_rfl

variable {g n : ℕ} (P : CurvePatch g n)

/-- The smooth locus of the family of a patch. -/
def NodalSmooth : Set P.T :=
  P.F.smoothLocus 𝓘(ℝ, BaseModel g n) 𝓘(ℝ, TotalModel g n)

theorem isOpen_nodalSmooth : IsOpen (NodalSmooth P) := P.geom.open_smooth

/-- Coordinates `(b, t)` near a smooth point, with `t` a holomorphic fibre coordinate. -/
theorem exists_smooth_coords (c : P.T) (hc : c ∈ NodalSmooth P) :
    ∃ (Φ : P.B → ℂ → P.T) (τ : P.T → ℂ) (W : Set P.T) (B0 : Set P.B) (r : ℝ),
      0 < r ∧ IsOpen W ∧ c ∈ W ∧ IsOpen B0 ∧ P.F.proj c ∈ B0 ∧ ContinuousAt τ c ∧ τ c = 0 ∧
      ContinuousAt (fun q : P.B × ℂ => Φ q.1 q.2) (P.F.proj c, 0) ∧ Φ (P.F.proj c) 0 = c ∧
      (∀ y ∈ W, Φ (P.F.proj y) (τ y) = y) ∧
      ∀ b ∈ B0, (∀ t ∈ Metric.ball (0 : ℂ) r, P.F.proj (Φ b t) = b ∧ Φ b t ∈ NodalSmooth P) ∧
        ContMDiffOn 𝓘(ℂ, ℂ) 𝓘(ℂ, TotalModel g n) ω (Φ b) (Metric.ball 0 r) ∧
        Set.InjOn (Φ b) (Metric.ball 0 r) := by
  classical
  set χT := chartAt (TotalModel g n) c with hχT
  set χB := chartAt (BaseModel g n) (P.F.proj c) with hχB
  set w0 : TotalModel g n := χT c with hw0
  set F : TotalModel g n → BaseModel g n := fun w => χB (P.F.proj (χT.symm w)) with hF
  have hw0t : w0 ∈ χT.target := mem_chart_target _ c
  have hχ0 : χT.symm w0 = c := χT.left_inv (mem_chart_source _ c)
  have hFa : AnalyticAt ℂ F w0 := by
    have h1 := P.hol c
    rw [contMDiffAt_iff] at h1
    have h2 := h1.2
    simp only [extChartAt, PartialHomeomorph.extend, modelWithCornersSelf_partialEquiv,
      PartialEquiv.trans_refl, modelWithCornersSelf_coe, Set.range_id] at h2
    exact (contDiffWithinAt_univ.1 h2).analyticAt
  have hsurj : Function.Surjective (fderiv ℂ F w0) := by
    have hd : MDifferentiableAt 𝓘(ℝ, TotalModel g n) 𝓘(ℝ, BaseModel g n) P.F.proj c :=
      (P.geom.projection c).mdifferentiableAt (by decide)
    have h1 : mfderiv 𝓘(ℝ, TotalModel g n) 𝓘(ℝ, BaseModel g n) P.F.proj c =
        fderiv ℝ F w0 := by
      rw [mfderiv, if_pos hd]
      simp only [writtenInExtChartAt, extChartAt, PartialHomeomorph.extend,
        modelWithCornersSelf_partialEquiv, PartialEquiv.trans_refl, modelWithCornersSelf_coe,
        Set.range_id, fderivWithin_univ]
      rfl
    have h2 : Function.Surjective (fderiv ℝ F w0) := h1 ▸ hc
    rwa [hFa.differentiableAt.fderiv_restrictScalars ℝ] at h2
  set A : TotalModel g n →L[ℂ] BaseModel g n := fderiv ℂ F w0 with hA
  have hker : Module.finrank ℂ (LinearMap.ker (A : TotalModel g n →ₗ[ℂ] BaseModel g n)) = 1 := by
    have h := LinearMap.finrank_range_add_finrank_ker (A : TotalModel g n →ₗ[ℂ] BaseModel g n)
    have hr : LinearMap.range (A : TotalModel g n →ₗ[ℂ] BaseModel g n) = ⊤ :=
      LinearMap.range_eq_top.2 hsurj
    rw [hr, finrank_top, Module.finrank_fin_fun, Module.finrank_fin_fun] at h
    omega
  obtain ⟨⟨v, hv⟩, hv0, hspan⟩ := finrank_eq_one_iff'.1 hker
  have hvne : v ≠ 0 := fun h => hv0 (Subtype.ext h)
  obtain ⟨i, hi⟩ : ∃ i, v i ≠ 0 := by
    by_contra h
    exact hvne (funext fun i => by_contra fun hi => h ⟨i, hi⟩)
  set L : TotalModel g n →L[ℂ] BaseModel g n × ℂ :=
    A.prod (ContinuousLinearMap.proj (R := ℂ) (φ := fun _ => ℂ) i) with hL
  have hLinj : Function.Injective (L : TotalModel g n →ₗ[ℂ] BaseModel g n × ℂ) := by
    refine (injective_iff_map_eq_zero _).2 fun u hu => ?_
    have h1 : A u = 0 := congrArg Prod.fst hu
    have h2 : u i = 0 := congrArg Prod.snd hu
    obtain ⟨l, hl⟩ := hspan ⟨u, h1⟩
    have h3 : l • v = u := congrArg Subtype.val hl
    have h4 : l * v i = 0 := by
      rw [← h2, ← h3]
      rfl
    have h5 : l = 0 := (mul_eq_zero.1 h4).resolve_right hi
    rw [← h3, h5, zero_smul]
  have hdim : Module.finrank ℂ (TotalModel g n) = Module.finrank ℂ (BaseModel g n × ℂ) := by
    rw [Module.finrank_prod, Module.finrank_fin_fun, Module.finrank_fin_fun, Module.finrank_self]
  set Le : TotalModel g n ≃L[ℂ] BaseModel g n × ℂ :=
    (LinearEquiv.ofBijective (L : TotalModel g n →ₗ[ℂ] BaseModel g n × ℂ)
      ⟨hLinj, (LinearMap.injective_iff_surjective_of_finrank_eq_finrank hdim).1
        hLinj⟩).toContinuousLinearEquiv with hLe
  set G : TotalModel g n → BaseModel g n × ℂ := fun w => (F w, w i) with hG
  have hGa : AnalyticAt ℂ G w0 :=
    hFa.prod ((ContinuousLinearMap.proj (R := ℂ) (φ := fun _ => ℂ) i).analyticAt w0)
  have hGd : HasFDerivAt G (Le : TotalModel g n →L[ℂ] BaseModel g n × ℂ) w0 := by
    have h : HasFDerivAt G L w0 :=
      hFa.differentiableAt.hasFDerivAt.prod
        (ContinuousLinearMap.proj (R := ℂ) (φ := fun _ => ℂ) i).hasFDerivAt
    exact h
  obtain ⟨e, hwe, hec, hbi⟩ :=
    ImplicitAtlas.Full.DM.Impl.Deformation.exists_biholo hGa Le hGd
  set t0 : ℂ := w0 i with ht0
  set u0 : BaseModel g n := χB (P.F.proj c) with hu0
  have he0 : e w0 = (u0, t0) := by
    rw [hec]
    simp only [hG, hF, hχ0, ← hu0, ← ht0]
  have hp0 : (u0, t0) ∈ e.target := he0 ▸ e.map_source hwe
  have hes0 : e.symm (u0, t0) = w0 := by
    rw [← he0, e.left_inv hwe]
  -- the open set of good coordinate values
  set Ω : Set (BaseModel g n × ℂ) := e.target ∩ e.symm ⁻¹' (χT.target ∩ χT.symm ⁻¹'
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
    exact ⟨hc, mem_chart_source _ _⟩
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
  have hcB0 : P.F.proj c ∈ B0 := ⟨mem_chart_source _ _, hV0⟩
  set W : Set P.T := (χT.source ∩ χT ⁻¹' e.source) ∩ P.F.proj ⁻¹' B0 with hW
  have hWo : IsOpen W :=
    (χT.continuousOn.isOpen_inter_preimage χT.open_source e.open_source).inter
      (hB0o.preimage P.F.proj_continuous)
  have hcW : c ∈ W := ⟨⟨mem_chart_source _ c, hwe⟩, hcB0⟩
  have hτc : τ c = 0 := by
    simp only [hτ, ← hw0, he0, sub_self]
  have hΦc : Φ (P.F.proj c) 0 = c := by
    simp only [hΦ, ← hu0, zero_add, hes0, hχ0]
  refine ⟨Φ, τ, W, B0, r, hr, hWo, hcW, hB0o, hcB0, ?_, hτc, ?_, hΦc, ?_, ?_⟩
  · have h1 : ContinuousAt (fun y => e (χT y)) c :=
      (e.continuousAt hwe).comp (χT.continuousAt (mem_chart_source _ c))
    exact (continuous_snd.continuousAt.comp h1).sub continuousAt_const
  · have h1 : ContinuousAt (fun q : P.B × ℂ => (χB q.1, q.2 + t0)) (P.F.proj c, 0) :=
      (ContinuousAt.comp (f := Prod.fst) (x := (P.F.proj c, (0 : ℂ)))
          (χB.continuousAt (mem_chart_source _ (P.F.proj c))) continuousAt_fst).prod
        (continuousAt_snd.add continuousAt_const)
    have h2 : ContinuousAt e.symm (χB (P.F.proj c), 0 + t0) := by
      rw [zero_add]
      exact e.continuousAt_symm hp0
    have h3 : ContinuousAt χT.symm (e.symm (χB (P.F.proj c), 0 + t0)) := by
      rw [zero_add, ← hu0, hes0]
      exact χT.continuousAt_symm hw0t
    exact h3.comp (f := fun q : P.B × ℂ => e.symm (χB q.1, q.2 + t0))
      (h2.comp (f := fun q : P.B × ℂ => (χB q.1, q.2 + t0)) h1)
  · intro y hy
    have h1 : e (χT y) = (χB (P.F.proj y), (χT y) i) := by
      rw [hec]
      simp only [hG, hF, χT.left_inv hy.1.1]
    have h2 : (χB (P.F.proj y), τ y + t0) = e (χT y) := by
      simp only [hτ, sub_add_cancel, h1]
    simp only [hΦ, h2, e.left_inv hy.1.2, χT.left_inv hy.1.1]
  · intro b hb
    have hΩb : ∀ t ∈ Metric.ball (0 : ℂ) r, (χB b, t + t0) ∈ Ω := hmem _ hb.2
    refine ⟨fun t ht => ?_, ?_, ?_⟩
    · have h := hΩb t ht
      have h1 : (χT.symm (e.symm (χB b, t + t0))) ∈ NodalSmooth P := h.2.2.1
      have h2 : P.F.proj (χT.symm (e.symm (χB b, t + t0))) ∈ χB.source := h.2.2.2
      have h3 : χB (P.F.proj (χT.symm (e.symm (χB b, t + t0)))) = χB b := by
        have h4 := e.right_inv h.1
        rw [hec] at h4
        exact congrArg Prod.fst h4
      exact ⟨χB.injOn h2 hb.1 h3, h1⟩
    · intro t ht
      have h := hΩb t ht
      have h1 : AnalyticAt ℂ (fun s : ℂ => e.symm (χB b, s + t0)) t :=
        (hbi.inv _ h.1).comp (f := fun s : ℂ => (χB b, s + t0))
          (analyticAt_const.prod (analyticAt_id.add analyticAt_const))
      have h2 : ContMDiffAt 𝓘(ℂ, TotalModel g n) 𝓘(ℂ, TotalModel g n) ω χT.symm
          (e.symm (χB b, t + t0)) :=
        contMDiffOn_chart_symm.contMDiffAt (χT.open_target.mem_nhds h.2.1)
      exact (h2.comp t h1.contDiffAt.contMDiffAt).contMDiffWithinAt
    · intro s hs t ht hst
      have h1 := χT.symm.injOn (hΩb s hs).2.1 (hΩb t ht).2.1 hst
      have h2 := e.symm.injOn (hΩb s hs).1 (hΩb t ht).1 h1
      exact add_right_cancel (congrArg Prod.snd h2)

/-- At a smooth point of a node chart, away from the two coordinate origins. -/
theorem mem_smooth_of_node {m : ℕ} (a : PartialHomeomorph P.T (ℂ × ℂ × (Fin m → ℂ)))
    (b : PartialHomeomorph P.B (ℂ × (Fin m → ℂ))) (hab : Set.MapsTo P.F.proj a.source b.source)
    (has : ContMDiffOn 𝓘(ℂ, ℂ × ℂ × (Fin m → ℂ)) 𝓘(ℂ, TotalModel g n) ω a.symm a.target)
    (hb : ContMDiffOn 𝓘(ℂ, BaseModel g n) 𝓘(ℂ, ℂ × (Fin m → ℂ)) ω b b.source)
    (hbs : ContMDiffOn 𝓘(ℂ, ℂ × (Fin m → ℂ)) 𝓘(ℂ, BaseModel g n) ω b.symm b.target)
    (hid : ∀ y ∈ a.source, b (P.F.proj y) = ((a y).1 * (a y).2.1, (a y).2.2))
    {v : ℂ × ℂ × (Fin m → ℂ)} (hv : v ∈ a.target) (h0 : v.1 ≠ 0 ∨ v.2.1 ≠ 0) :
    a.symm v ∈ NodalSmooth P := by
  set c : P.T := a.symm v with hc
  have hca : c ∈ a.source := a.map_target hv
  have hcb : P.F.proj c ∈ b.source := hab hca
  have hdp : MDifferentiableAt 𝓘(ℝ, TotalModel g n) 𝓘(ℝ, BaseModel g n) P.F.proj c :=
    (P.geom.projection c).mdifferentiableAt (by decide)
  have hda : MDifferentiableAt 𝓘(ℝ, ℂ × ℂ × (Fin m → ℂ)) 𝓘(ℝ, TotalModel g n) a.symm v :=
    mdiff_real has (a.open_target.mem_nhds hv)
  have hdb : MDifferentiableAt 𝓘(ℝ, BaseModel g n) 𝓘(ℝ, ℂ × (Fin m → ℂ)) b (P.F.proj c) :=
    mdiff_real hb (b.open_source.mem_nhds hcb)
  have hdbs : MDifferentiableAt 𝓘(ℝ, ℂ × (Fin m → ℂ)) 𝓘(ℝ, BaseModel g n) b.symm
      (b (P.F.proj c)) :=
    mdiff_real hbs (b.open_target.mem_nhds (b.map_source hcb))
  -- the derivative of the chart expression of the projection
  set q : ℂ × ℂ × (Fin m → ℂ) → ℂ × (Fin m → ℂ) := fun w => (w.1 * w.2.1, w.2.2) with hq
  let p1 : ℂ × ℂ × (Fin m → ℂ) →L[ℝ] ℂ := ContinuousLinearMap.fst ℝ ℂ (ℂ × (Fin m → ℂ))
  let p2 : ℂ × ℂ × (Fin m → ℂ) →L[ℝ] ℂ :=
    (ContinuousLinearMap.fst ℝ ℂ (Fin m → ℂ)).comp
      (ContinuousLinearMap.snd ℝ ℂ (ℂ × (Fin m → ℂ)))
  let p3 : ℂ × ℂ × (Fin m → ℂ) →L[ℝ] (Fin m → ℂ) :=
    (ContinuousLinearMap.snd ℝ ℂ (Fin m → ℂ)).comp
      (ContinuousLinearMap.snd ℝ ℂ (ℂ × (Fin m → ℂ)))
  have hqd : HasFDerivAt q ((v.1 • p2 + v.2.1 • p1).prod p3) v :=
    (p1.hasFDerivAt.mul p2.hasFDerivAt).prod p3.hasFDerivAt
  have hsq : Function.Surjective ((v.1 • p2 + v.2.1 • p1).prod p3) := by
    rintro ⟨z, s⟩
    rcases h0 with h | h
    · refine ⟨(0, z / v.1, s), Prod.ext ?_ rfl⟩
      show v.1 • (z / v.1) + v.2.1 • (0 : ℂ) = z
      rw [smul_zero, add_zero, smul_eq_mul, mul_div_cancel₀ _ h]
    · refine ⟨(z / v.2.1, 0, s), Prod.ext ?_ rfl⟩
      show v.1 • (0 : ℂ) + v.2.1 • (z / v.2.1) = z
      rw [smul_zero, zero_add, smul_eq_mul, mul_div_cancel₀ _ h]
  have hev : (fun w => b (P.F.proj (a.symm w))) =ᶠ[𝓝 v] q := by
    filter_upwards [a.open_target.mem_nhds hv] with w hw
    rw [hid _ (a.map_target hw), a.right_inv hw]
  have hcomp := hdb.hasMFDerivAt.comp v (hdp.hasMFDerivAt.comp v hda.hasMFDerivAt)
  have hq' : HasMFDerivAt 𝓘(ℝ, ℂ × ℂ × (Fin m → ℂ)) 𝓘(ℝ, ℂ × (Fin m → ℂ))
      (fun w => b (P.F.proj (a.symm w))) v ((v.1 • p2 + v.2.1 • p1).prod p3) :=
    (hqd.congr_of_eventuallyEq hev).hasMFDerivAt
  have heq := hasMFDerivAt_unique hcomp hq'
  have hinv : (fun y => b.symm (b y)) =ᶠ[𝓝 (P.F.proj c)] id := by
    filter_upwards [b.open_source.mem_nhds hcb] with y hy using b.left_inv hy
  have hcomp2 := hdbs.hasMFDerivAt.comp (P.F.proj c) hdb.hasMFDerivAt
  have hid' : HasMFDerivAt 𝓘(ℝ, BaseModel g n) 𝓘(ℝ, BaseModel g n) (fun y => b.symm (b y))
      (P.F.proj c) (ContinuousLinearMap.id ℝ (TangentSpace 𝓘(ℝ, BaseModel g n) (P.F.proj c))) :=
    (hasMFDerivAt_id (P.F.proj c)).congr_of_eventuallyEq hinv
  have heq2 := hasMFDerivAt_unique hcomp2 hid'
  intro w
  set D1 := mfderiv 𝓘(ℝ, BaseModel g n) 𝓘(ℝ, ℂ × (Fin m → ℂ)) b (P.F.proj c) with hD1
  set D2 := mfderiv 𝓘(ℝ, TotalModel g n) 𝓘(ℝ, BaseModel g n) P.F.proj c with hD2
  obtain ⟨u, hu⟩ := hsq (D1 w)
  set D3 := mfderiv 𝓘(ℝ, ℂ × ℂ × (Fin m → ℂ)) 𝓘(ℝ, TotalModel g n) a.symm v with hD3
  refine ⟨D3 u, ?_⟩
  have h1 : D1 (D2 (D3 u)) = D1 w := by
    have h := DFunLike.congr_fun heq u
    exact h.trans hu
  have h2 := DFunLike.congr_fun heq2 (D2 (D3 u))
  have h3 := DFunLike.congr_fun heq2 w
  exact h2.symm.trans ((congrArg _ h1).trans h3)

/-- A holomorphic disc in the smooth part of a fibre lifts to the normalization of the fibre. -/
theorem exists_lift (hP : ∀ b, ContMDiff 𝓘(ℂ, ℂ) 𝓘(ℂ, TotalModel g n) ω
      (fun z => ((P.geom.norm b).ν z).val)) (b : P.B) (Φ : ℂ → P.T) (D : Set ℂ) (hD : IsOpen D)
    (hΦ : ContMDiffOn 𝓘(ℂ, ℂ) 𝓘(ℂ, TotalModel g n) ω Φ D) (hinj : Set.InjOn Φ D)
    (hb : ∀ t ∈ D, P.F.proj (Φ t) = b ∧ Φ t ∈ NodalSmooth P) :
    ∃ σ : ℂ → (P.geom.norm b).surface.carrier,
      ContMDiffOn 𝓘(ℂ, ℂ) 𝓘(ℂ, ℂ) ω σ D ∧ Set.InjOn σ D ∧
      ∀ t ∈ D, ((P.geom.norm b).ν (σ t)).val = Φ t := by
  classical
  set S := (P.geom.norm b).surface with hS
  set ν : S.carrier → P.T := fun z => ((P.geom.norm b).ν z).val with hν
  haveI : Nonempty S.carrier := S.nonempty
  haveI : T2Space P.T := P.geom.total_hausdorff
  have hex : ∀ t ∈ D, ∃ z, ν z = Φ t := by
    intro t ht
    have hmem : Φ t ∈ P.F.fibre b := (hb t ht).1
    obtain ⟨z, hz⟩ := (P.geom.norm b).onto ⟨Φ t, hmem⟩
    exact ⟨z, congrArg Subtype.val hz⟩
  set σ : ℂ → S.carrier := fun t => if h : ∃ z, ν z = Φ t then h.choose else
    Classical.arbitrary _ with hσ
  have hσν : ∀ t ∈ D, ν (σ t) = Φ t := by
    intro t ht
    rw [hσ]
    simp only [dif_pos (hex t ht)]
    exact (hex t ht).choose_spec
  have hνc : Continuous ν := (hP b).continuous
  have hσc : ∀ t ∈ D, ContinuousAt σ t := by
    intro t0 ht0
    refine isCompact_univ.tendsto_nhds_of_unique_mapClusterPt (by simp) fun z _ hz => ?_
    have h1 : MapClusterPt (ν z) (𝓝 t0) (ν ∘ σ) := hz.continuousAt_comp hνc.continuousAt
    have h2 : Tendsto (ν ∘ σ) (𝓝 t0) (𝓝 (Φ t0)) := by
      have hc : ContinuousAt Φ t0 := (hΦ.continuousOn.continuousAt (hD.mem_nhds ht0))
      refine hc.tendsto.congr' ?_
      filter_upwards [hD.mem_nhds ht0] with t ht using (hσν t ht).symm
    have h3 : ν z = Φ t0 := eq_of_nhds_neBot (h1.clusterPt.mono h2)
    have h4 : (P.geom.norm b).ν z = (P.geom.norm b).ν (σ t0) :=
      Subtype.ext (h3.trans (hσν t0 ht0).symm)
    exact (P.geom.norm b).unique_lift z (σ t0) (show ν z ∈ NodalSmooth P from h3 ▸ (hb t0 ht0).2) h4
  refine ⟨σ, fun t0 ht0 => ContMDiffAt.contMDiffWithinAt ?_, ?_, hσν⟩
  · set z0 := σ t0 with hz0
    set χ := chartAt ℂ z0 with hχ
    set χT := chartAt (TotalModel g n) (Φ t0) with hχT
    set u0 : ℂ := χ z0 with hu0
    set h : ℂ → TotalModel g n := fun u => χT (ν (χ.symm u)) with hh
    have hu0t : u0 ∈ χ.target := mem_chart_target ℂ z0
    have hz0s : χ.symm u0 = z0 := χ.left_inv (mem_chart_source ℂ z0)
    have hνz0 : ν z0 = Φ t0 := hσν t0 ht0
    have hha : AnalyticAt ℂ h u0 := by
      have h1 : ContMDiffAt 𝓘(ℂ, ℂ) 𝓘(ℂ, TotalModel g n) ω (ν ∘ χ.symm) u0 :=
        (hP b _).comp u0 (contMDiffOn_chart_symm.contMDiffAt (χ.open_target.mem_nhds hu0t))
      have h2 : ContMDiffAt 𝓘(ℂ, TotalModel g n) 𝓘(ℂ, TotalModel g n) ω χT
          ((ν ∘ χ.symm) u0) := by
        refine contMDiffOn_chart.contMDiffAt (χT.open_source.mem_nhds ?_)
        show ν (χ.symm u0) ∈ χT.source
        rw [hz0s, hνz0]
        exact mem_chart_source _ _
      exact (contMDiffAt_iff_contDiffAt.1 (h2.comp u0 h1)).analyticAt
    have himm : deriv h u0 ≠ 0 := by
      have hd : MDifferentiableAt 𝓘(ℝ, ℂ) 𝓘(ℝ, TotalModel g n) ν z0 :=
        (P.geom.norm b).smooth.mdifferentiableAt (by decide)
      have h1 : mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, TotalModel g n) ν z0 = fderiv ℝ h u0 := by
        rw [mfderiv, if_pos hd]
        simp only [writtenInExtChartAt, extChartAt, PartialHomeomorph.extend,
          modelWithCornersSelf_partialEquiv, PartialEquiv.trans_refl, modelWithCornersSelf_coe,
          Set.range_id, fderivWithin_univ]
        simp only [hνz0]
        rfl
      have h2 : Function.Injective (fderiv ℝ h u0) := h1 ▸ (P.geom.norm b).immersion z0
      intro h0
      have h3 : fderiv ℂ h u0 = 0 := by
        rw [← deriv_fderiv, h0]
        ext
        simp
      have h4 : fderiv ℝ h u0 = 0 := by
        rw [hha.differentiableAt.fderiv_restrictScalars ℝ, h3]
        rfl
      have h5 : (1 : ℂ) = 0 := h2 (by rw [h4]; rfl)
      exact one_ne_zero h5
    obtain ⟨i, hi⟩ : ∃ i, deriv h u0 i ≠ 0 := by
      by_contra hc
      exact himm (funext fun i => by_contra fun hi => hc ⟨i, hi⟩)
    set k : ℂ → ℂ := fun u => h u i with hk
    have hka : AnalyticAt ℂ k u0 :=
      ((ContinuousLinearMap.proj (R := ℂ) (φ := fun _ => ℂ) i).analyticAt _).comp hha
    have hkd : HasDerivAt k (deriv h u0 i) u0 :=
      hasDerivAt_pi.1 hha.differentiableAt.hasDerivAt i
    set ke : ℂ ≃L[ℂ] ℂ := ContinuousLinearEquiv.unitsEquivAut ℂ (Units.mk0 _ hi) with hke
    have hkf : HasFDerivAt k (ke : ℂ →L[ℂ] ℂ) u0 := by
      refine hkd.hasFDerivAt.congr_fderiv ?_
      ext
      simp [hke, ContinuousLinearEquiv.unitsEquivAut]
    obtain ⟨θ, hθ, hθk, hbi⟩ :=
      ImplicitAtlas.Full.DM.Impl.Deformation.exists_biholo hka ke hkf
    have hσt : ContinuousAt σ t0 := hσc t0 ht0
    have hev : ∀ᶠ t in 𝓝 t0, t ∈ D ∧ σ t ∈ χ.source ∧ χ (σ t) ∈ θ.source ∧
        ν (σ t) ∈ χT.source := by
      have h1 : ∀ᶠ t in 𝓝 t0, σ t ∈ χ.source :=
        hσt.preimage_mem_nhds (χ.open_source.mem_nhds (mem_chart_source ℂ z0))
      have h2 : ∀ᶠ t in 𝓝 t0, χ (σ t) ∈ θ.source :=
        (ContinuousAt.comp (f := σ) (x := t0) (χ.continuousAt (mem_chart_source ℂ z0))
          hσt).preimage_mem_nhds
          (θ.open_source.mem_nhds hθ)
      have h3 : ∀ᶠ t in 𝓝 t0, ν (σ t) ∈ χT.source :=
        (hνc.continuousAt.comp hσt).preimage_mem_nhds
          (χT.open_source.mem_nhds (show ν (σ t0) ∈ χT.source from
            hνz0 ▸ mem_chart_source _ _))
      filter_upwards [hD.mem_nhds ht0, h1, h2, h3] with t a1 a2 a3 a4 using ⟨a1, a2, a3, a4⟩
    have heq : σ =ᶠ[𝓝 t0] fun t => χ.symm (θ.symm (χT (Φ t) i)) := by
      filter_upwards [hev] with t ht
      obtain ⟨htD, h1, h2, -⟩ := ht
      have h3 : θ (χ (σ t)) = χT (Φ t) i := by
        rw [hθk]
        show χT (ν (χ.symm (χ (σ t)))) i = χT (Φ t) i
        rw [χ.left_inv h1, hσν t htD]
      rw [← h3, θ.left_inv h2, χ.left_inv h1]
    refine ContMDiffAt.congr_of_eventuallyEq ?_ heq
    have hθ0 : θ u0 = χT (Φ t0) i := by
      rw [hθk]
      show χT (ν (χ.symm u0)) i = χT (Φ t0) i
      rw [hz0s, hνz0]
    have hA : ContMDiffAt 𝓘(ℂ, ℂ) 𝓘(ℂ, ℂ) ω (fun t => χT (Φ t) i) t0 := by
      have h1 : ContMDiffAt 𝓘(ℂ, TotalModel g n) 𝓘(ℂ, TotalModel g n) ω χT (Φ t0) :=
        contMDiffOn_chart.contMDiffAt (χT.open_source.mem_nhds (mem_chart_source _ _))
      have h2 := h1.comp t0 (hΦ.contMDiffAt (hD.mem_nhds ht0))
      exact (((ContinuousLinearMap.proj (R := ℂ) (φ := fun _ => ℂ) i).contDiff
        (n := ω)).contMDiff _).comp t0 h2
    have hB : ContMDiffAt 𝓘(ℂ, ℂ) 𝓘(ℂ, ℂ) ω θ.symm (χT (Φ t0) i) := by
      have h1 : χT (Φ t0) i ∈ θ.target := hθ0 ▸ θ.map_source hθ
      exact (hbi.inv _ h1).contDiffAt.contMDiffAt
    have hC : ContMDiffAt 𝓘(ℂ, ℂ) 𝓘(ℂ, ℂ) ω χ.symm (θ.symm (χT (Φ t0) i)) := by
      have h1 : θ.symm (χT (Φ t0) i) = u0 := by
        rw [← hθ0, θ.left_inv hθ]
      rw [h1]
      exact contMDiffOn_chart_symm.contMDiffAt (χ.open_target.mem_nhds hu0t)
    exact hC.comp t0 (hB.comp t0 hA)
  · intro s hs t ht hst
    have h := congrArg ν hst
    rw [hσν s hs, hσν t ht] at h
    exact hinj hs ht h

end ImplicitAtlas.Impl.Full.GW.GromovBubbling.Neck
end
