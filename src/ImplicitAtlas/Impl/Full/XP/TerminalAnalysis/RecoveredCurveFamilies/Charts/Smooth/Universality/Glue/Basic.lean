import ImplicitAtlas.Impl.Full.XP.TerminalAnalysis.RecoveredCurveFamilies.Charts.Smooth.Universality.MatchedCharts.CentralCoordinates.Basic

/-!
# Gluing a solution of the Cousin problem to a local classification

Kodaira–Spencer completeness (Manetti, Thm. I.50), the gluing step; Deligne–Mumford 1969 §1,
Lemma (1.4) for the openness of smoothness in the fibres.

The fibre maps `u_i` defined in matched product charts agree on overlaps, so they define a
holomorphic map of total spaces over a neighbourhood of `c`.  Its restriction to the central fibre
is the inverse of the given isomorphism.  Hence it is injective on nearby fibres (properness and
`u_i(·,c) = id`), its image is open and closed in the target fibre, and it lifts to a
biholomorphism of the normalizations.
-/

noncomputable section
open scoped Manifold ContDiff Topology
open Set Filter

namespace ImplicitAtlas.Impl.Full.XP.TerminalAnalysis.RecoveredCurveFamilies.Charts.Smooth.Universality

open ImplicitAtlas.Full ImplicitAtlas.Full.DM ImplicitAtlas.Full.GW

variable {g n : ℕ}

/-- If the normalization of a fibre maps injectively to the curve, the fibre is smooth. -/
theorem fibre_subset_smoothLocus_of_injective (P : CurveFamilyData g n) (t : P.B)
    (hν : Function.Injective (P.obj t).val.curve.ν) :
    P.F.proj ⁻¹' {t} ⊆ P.F.smoothLocus 𝓘(ℝ, BaseModel g n) 𝓘(ℝ, TotalModel g n) := by
  intro p hp
  by_contra h
  obtain ⟨z, w, hzw, hiff⟩ := (P.geom.norm t).two_lifts ⟨p, hp⟩ h
  have hz : (P.geom.norm t).ν z = ⟨p, hp⟩ := (hiff z).2 (Or.inl rfl)
  have hw : (P.geom.norm t).ν w = ⟨p, hp⟩ := (hiff w).2 (Or.inr rfl)
  have key : (P.obj t).val.curve.ν ((P.norm t).symm z)
      = (P.obj t).val.curve.ν ((P.norm t).symm w) := by
    apply (P.realise t).injective
    rw [P.descent, P.descent, Diffeomorph.apply_symm_apply, Diffeomorph.apply_symm_apply, hz, hw]
  exact hzw ((P.norm t).symm.injective (hν key))

/-- A fibre contained in the smooth locus has no nodes. -/
theorem injective_of_fibre_subset_smoothLocus (P : CurveFamilyData g n) (t : P.B)
    (h : P.F.proj ⁻¹' {t} ⊆ P.F.smoothLocus 𝓘(ℝ, BaseModel g n) 𝓘(ℝ, TotalModel g n)) :
    Function.Injective (P.obj t).val.curve.ν := by
  intro x y hxy
  have e : (P.geom.norm t).ν (P.norm t x) = (P.geom.norm t).ν (P.norm t y) := by
    rw [← P.descent, ← P.descent, hxy]
  exact (P.norm t).injective
    ((P.geom.norm t).unique_lift _ _ (h ((P.geom.norm t).ν (P.norm t x)).2) e)

/-- A neighbourhood of a fibre of a proper family contains the nearby fibres. -/
theorem fibre_tube (P : CurveFamilyData g n) (t : P.B) (O : Set P.T) (hO : IsOpen O)
    (h : P.F.proj ⁻¹' {t} ⊆ O) : ∃ N : Set P.B, IsOpen N ∧ t ∈ N ∧ P.F.proj ⁻¹' N ⊆ O := by
  haveI := P.geom.base_hausdorff
  haveI : LocallyCompactSpace P.B := ChartedSpace.locallyCompactSpace (BaseModel g n) P.B
  obtain ⟨L, hL, hLn⟩ := exists_compact_mem_nhds t
  have hC : IsCompact (P.F.proj ⁻¹' L \ O) := (P.proper L hL).diff hO
  have hI : IsClosed (P.F.proj '' (P.F.proj ⁻¹' L \ O)) :=
    (hC.image P.F.proj_continuous).isClosed
  refine ⟨interior L \ P.F.proj '' (P.F.proj ⁻¹' L \ O), isOpen_interior.sdiff hI,
    ⟨mem_interior_iff_mem_nhds.2 hLn, ?_⟩, ?_⟩
  · rintro ⟨y, hy, hyt⟩
    exact hy.2 (h hyt)
  · intro y hy
    by_contra hyO
    exact hy.2 ⟨y, ⟨interior_subset (s := L) hy.1, hyO⟩, rfl⟩

/-- The parametrization of a fibre by its normalization is holomorphic into the total space. -/
theorem contMDiff_fibre_parametrization (P : CurveFamilyData g n) (t : P.B) :
    ContMDiff 𝓘(ℂ, ℂ) 𝓘(ℂ, TotalModel g n) ω
      (fun z => (P.realise t ((P.obj t).val.curve.ν z)).val) := by
  have h := (P.holNorm t).comp (P.norm t).contMDiff
  intro z
  exact (h z).congr_of_eventuallyEq
    (Filter.Eventually.of_forall fun v => congrArg Subtype.val (P.descent t v))

/-- Without nodes the normalization map is a homeomorphism. -/
def curveHomeomorph (Γ : MarkedCurve g n) (h : Function.Injective Γ.curve.ν) :
    Γ.curve.N ≃ₜ Γ.curve.C :=
  Homeomorph.homeomorphOfContinuousOpen
    (Equiv.ofBijective Γ.curve.ν ⟨h, Γ.curve.ν_surjective⟩) Γ.curve.isQuotientMap.continuous
    (fun U hU => by
      change IsOpen (Γ.curve.ν '' U)
      rw [← Γ.curve.isQuotientMap.isOpen_preimage, preimage_image_eq U h]
      exact hU)

section Surfaces

variable {M N : Type*} [TopologicalSpace M] [ChartedSpace ℂ M] [IsManifold 𝓘(ℂ, ℂ) ω M]
  [TopologicalSpace N] [ChartedSpace ℂ N] [IsManifold 𝓘(ℂ, ℂ) ω N]

/-- A holomorphic map of Riemann surfaces is analytic in the preferred charts. -/
theorem analyticAt_inCharts (h : M → N) (hh : ContMDiff 𝓘(ℂ, ℂ) 𝓘(ℂ, ℂ) ω h) (x : M) :
    AnalyticAt ℂ (fun w => chartAt ℂ (h x) (h ((chartAt ℂ x).symm w))) (chartAt ℂ x x) := by
  let e₀ := chartAt ℂ x
  let e₁ := chartAt ℂ (h x)
  let s : Set ℂ := e₀.target ∩ e₀.symm ⁻¹' (h ⁻¹' e₁.source)
  have hs : IsOpen s := e₀.isOpen_inter_preimage_symm (e₁.open_source.preimage hh.continuous)
  have hx : e₀ x ∈ s := ⟨mem_chart_target _ _, by
    show h (e₀.symm (e₀ x)) ∈ e₁.source
    rw [e₀.left_inv (mem_chart_source _ x)]
    exact mem_chart_source _ _⟩
  have h1 : ContMDiffOn 𝓘(ℂ, ℂ) 𝓘(ℂ, ℂ) ω (fun w => h (e₀.symm w)) s :=
    hh.comp_contMDiffOn ((contMDiffOn_chart_symm (x := x)).mono inter_subset_left)
  have h2 : ContMDiffOn 𝓘(ℂ, ℂ) 𝓘(ℂ, ℂ) ω (fun w => e₁ (h (e₀.symm w))) s :=
    (contMDiffOn_chart (x := h x)).comp h1 fun w hw => hw.2
  exact ((contMDiffOn_iff_contDiffOn.1 h2).differentiableOn le_top).analyticAt (hs.mem_nhds hx)

/-- An injective holomorphic map of Riemann surfaces is open. -/
theorem isOpenMap_of_injective_holomorphic (h : M → N)
    (hh : ContMDiff 𝓘(ℂ, ℂ) 𝓘(ℂ, ℂ) ω h) (hinj : Function.Injective h) : IsOpenMap h := by
  refine isOpenMap_iff_nhds_le.2 fun x => ?_
  let e₀ := chartAt ℂ x
  let e₁ := chartAt ℂ (h x)
  let k : ℂ → ℂ := fun w => e₁ (h (e₀.symm w))
  have hk : AnalyticAt ℂ k (e₀ x) := analyticAt_inCharts h hh x
  have hx₀ : x ∈ e₀.source := mem_chart_source _ x
  have hev : ∀ᶠ y in 𝓝 x, y ∈ e₀.source ∧ h y ∈ e₁.source :=
    Filter.Eventually.and (e₀.open_source.mem_nhds hx₀)
      (hh.continuous.continuousAt.preimage_mem_nhds
        (e₁.open_source.mem_nhds (mem_chart_source _ _)))
  have hkx : k (e₀ x) = e₁ (h x) := by simp only [k, e₀.left_inv hx₀]
  rcases hk.eventually_constant_or_nhds_le_map_nhds with hc | ho
  · exfalso
    have hiso : ∀ᶠ y in 𝓝 x, y = x := by
      filter_upwards [hev, (e₀.continuousAt hx₀).eventually hc] with y hy hcy
      have h1 : k (e₀ y) = k (e₀ x) := hcy
      simp only [k, e₀.left_inv hy.1, e₀.left_inv hx₀] at h1
      exact hinj (e₁.injOn hy.2 (mem_chart_source _ _) h1)
    have ht : Tendsto e₀.symm (𝓝 (e₀ x)) (𝓝 x) := by
      have := e₀.continuousAt_symm (mem_chart_target ℂ x)
      rwa [ContinuousAt, e₀.left_inv hx₀] at this
    have hw : ∀ᶠ w in 𝓝 (e₀ x), w = e₀ x := by
      filter_upwards [ht.eventually hiso, e₀.open_target.mem_nhds (mem_chart_target ℂ x)]
        with w hw ht'
      rw [← e₀.right_inv ht', hw]
    have h3 : ∀ᶠ w in 𝓝[≠] (e₀ x), False := by
      filter_upwards [hw.filter_mono nhdsWithin_le_nhds, self_mem_nhdsWithin] with w h hne
      exact hne h
    exact h3.exists.elim fun _ h => h
  · have h1 : Filter.map h (𝓝 x) = Filter.map e₁.symm (Filter.map k (Filter.map e₀ (𝓝 x))) := by
      rw [Filter.map_map, Filter.map_map]
      refine Filter.map_congr ?_
      filter_upwards [hev] with y hy
      simp only [Function.comp_apply, k, e₀.left_inv hy.1, e₁.left_inv hy.2]
    rw [h1, e₀.map_nhds_eq hx₀]
    refine le_trans ?_ (Filter.map_mono ho)
    rw [hkx, e₁.symm.map_nhds_eq (e₁.map_source (mem_chart_source _ _)),
      e₁.left_inv (mem_chart_source _ _)]

/-- The inverse of a holomorphic homeomorphism of Riemann surfaces is holomorphic. -/
theorem contMDiff_symm_of_holomorphic (H : M ≃ₜ N) (hH : ContMDiff 𝓘(ℂ, ℂ) 𝓘(ℂ, ℂ) ω H) :
    ContMDiff 𝓘(ℂ, ℂ) 𝓘(ℂ, ℂ) ω H.symm := by
  intro y
  obtain ⟨x, rfl⟩ : ∃ x, H x = y := ⟨H.symm y, H.apply_symm_apply y⟩
  let e₀ := chartAt ℂ x
  let e₁ := chartAt ℂ (H x)
  let Fk : ℂ → ℂ := fun w => e₁ (H (e₀.symm w))
  let G : ℂ → ℂ := fun z => e₀ (H.symm (e₁.symm z))
  have hx₁ : H x ∈ e₁.source := mem_chart_source _ _
  have hG0 : G (e₁ (H x)) = e₀ x := by simp only [G, e₁.left_inv hx₁, H.symm_apply_apply]
  have hFk : AnalyticAt ℂ Fk (G (e₁ (H x))) := by
    rw [hG0]
    exact analyticAt_inCharts H hH x
  let s : Set ℂ := e₁.target ∩ e₁.symm ⁻¹' (H.symm ⁻¹' e₀.source)
  have hs : IsOpen s := e₁.isOpen_inter_preimage_symm (e₀.open_source.preimage H.symm.continuous)
  have hz₀ : e₁ (H x) ∈ s := ⟨e₁.map_source hx₁, by
    show H.symm (e₁.symm (e₁ (H x))) ∈ e₀.source
    rw [e₁.left_inv hx₁, H.symm_apply_apply]
    exact mem_chart_source _ _⟩
  have hGc : ContinuousOn G s :=
    e₀.continuousOn.comp (H.symm.continuous.comp_continuousOn
      (e₁.continuousOn_symm.mono inter_subset_left)) fun z hz => hz.2
  have hGan : AnalyticAt ℂ G (e₁ (H x)) := by
    refine analyticAt_of_rightInverse hFk ?_ ?_
    · filter_upwards [hs.mem_nhds hz₀] with z hz
      exact hGc.continuousAt (hs.mem_nhds hz)
    · filter_upwards [hs.mem_nhds hz₀] with z hz
      show e₁ (H (e₀.symm (e₀ (H.symm (e₁.symm z))))) = z
      rw [e₀.left_inv hz.2, H.apply_symm_apply, e₁.right_inv hz.1]
  have h1 : ContMDiffAt 𝓘(ℂ, ℂ) 𝓘(ℂ, ℂ) ω e₁ (H x) :=
    contMDiffOn_chart.contMDiffAt (e₁.open_source.mem_nhds hx₁)
  have h2 : ContMDiffAt 𝓘(ℂ, ℂ) 𝓘(ℂ, ℂ) ω G (e₁ (H x)) := hGan.contDiffAt.contMDiffAt
  have h3 : ContMDiffAt 𝓘(ℂ, ℂ) 𝓘(ℂ, ℂ) ω e₀.symm (G (e₁ (H x))) := by
    rw [hG0]
    exact contMDiffOn_chart_symm.contMDiffAt (e₀.open_target.mem_nhds (mem_chart_target _ _))
  refine (h3.comp (H x) (h2.comp (H x) h1)).congr_of_eventuallyEq ?_
  have ha : ∀ᶠ y in 𝓝 (H x), y ∈ e₁.source := e₁.open_source.mem_nhds hx₁
  have hb : ∀ᶠ y in 𝓝 (H x), H.symm y ∈ e₀.source := by
    refine H.symm.continuous.continuousAt.preimage_mem_nhds (e₀.open_source.mem_nhds ?_)
    rw [H.symm_apply_apply]
    exact mem_chart_source _ _
  filter_upwards [ha, hb] with y hy hy'
  show H.symm y = e₀.symm (e₀ (H.symm (e₁.symm (e₁ y))))
  rw [e₁.left_inv hy, e₀.left_inv hy']

end Surfaces

/-- Glue a solution of the Cousin problem in matched charts to a local classification. -/
theorem classification_of_cousin_solution :
  ∀ (g n : ℕ), stableRange g n → ∀ (F : CurveFamilyData g n) (b : F.B),
    (F.obj b).val.curve.nodes = ∅ →
    ∀ (Q : CurveFamilyData g n) (c : Q.B) (e : MarkedCurve.Iso (F.obj b).val (Q.obj c).val),
    ∀ (m : ℕ) (V : Set F.B) (V' : Set Q.B) (W : Fin m → Set F.T) (W' : Fin m → Set Q.T)
      (φ : Fin m → F.T → ℂ) (φ' : Fin m → Q.T → ℂ)
      (ψ : Fin m → ℂ → F.B → F.T) (ψ' : Fin m → ℂ → Q.B → Q.T),
    IsOpen V → b ∈ V → IsOpen V' → c ∈ V' →
    (∀ i, IsOpen (W i) ∧ W i ⊆ F.F.proj ⁻¹' V ∧
      ContMDiffOn 𝓘(ℂ, TotalModel g n) 𝓘(ℂ, ℂ) ω (φ i) (W i) ∧
      ContMDiffOn (𝓘(ℂ, ℂ).prod 𝓘(ℂ, BaseModel g n)) 𝓘(ℂ, TotalModel g n) ω
        (fun p : ℂ × F.B => ψ i p.1 p.2) (Metric.ball (0 : ℂ) 1 ×ˢ V) ∧
      (∀ z ∈ Metric.ball (0 : ℂ) 1, ∀ t ∈ V,
        ψ i z t ∈ W i ∧ F.F.proj (ψ i z t) = t ∧ φ i (ψ i z t) = z) ∧
      (∀ y ∈ W i, φ i y ∈ Metric.ball (0 : ℂ) 1 ∧ ψ i (φ i y) (F.F.proj y) = y)) →
    (∀ i, IsOpen (W' i) ∧ W' i ⊆ Q.F.proj ⁻¹' V' ∧
      ContMDiffOn 𝓘(ℂ, TotalModel g n) 𝓘(ℂ, ℂ) ω (φ' i) (W' i) ∧
      ContMDiffOn (𝓘(ℂ, ℂ).prod 𝓘(ℂ, BaseModel g n)) 𝓘(ℂ, TotalModel g n) ω
        (fun p : ℂ × Q.B => ψ' i p.1 p.2) (Metric.ball (0 : ℂ) 1 ×ˢ V') ∧
      (∀ z ∈ Metric.ball (0 : ℂ) 1, ∀ t ∈ V',
        ψ' i z t ∈ W' i ∧ Q.F.proj (ψ' i z t) = t ∧ φ' i (ψ' i z t) = z) ∧
      (∀ y ∈ W' i, φ' i y ∈ Metric.ball (0 : ℂ) 1 ∧ ψ' i (φ' i y) (Q.F.proj y) = y)) →
    (∀ y : F.T, F.F.proj y = b → ∃ i, ∃ z ∈ Metric.ball (0 : ℂ) (1/2), ψ i z b = y) →
    (∀ i, ∀ z ∈ Metric.ball (0 : ℂ) 1, ∀ x : (F.obj b).val.curve.C,
      (F.realise b x).val = ψ i z b → (Q.realise c (e.hom x)).val = ψ' i z c) →
    (∀ k : Fin n, ∃ i, (∀ t ∈ V, ψ i 0 t = F.F.mark k t) ∧ (∀ t ∈ V', ψ' i 0 t = Q.F.mark k t) ∧
      ∀ j, j ≠ i → (∀ t ∈ V, F.F.mark k t ∉ W j) ∧ (∀ t ∈ V', Q.F.mark k t ∉ W' j)) →
    ∀ (U : Set Q.B) (f : Q.B → F.B) (u : Fin m → ℂ → Q.B → ℂ),
      IsOpen U →
      c ∈ U →
      U ⊆ V' →
      f c = b →
      Set.MapsTo f U V →
      ContMDiffOn 𝓘(ℂ, BaseModel g n) 𝓘(ℂ, BaseModel g n) ω f U →
      (∀ i, ContMDiffOn (𝓘(ℂ, ℂ).prod 𝓘(ℂ, BaseModel g n)) 𝓘(ℂ, ℂ) ω
        (fun p : ℂ × Q.B => u i p.1 p.2) (Metric.ball (0 : ℂ) (3/4) ×ˢ U)) →
      (∀ i, ∀ z ∈ Metric.ball (0 : ℂ) (3/4), ∀ t ∈ U, u i z t ∈ Metric.ball (0 : ℂ) 1) →
      (∀ i, ∀ z ∈ Metric.ball (0 : ℂ) (3/4), u i z c = z) →
      (∀ (k : Fin n) (i : Fin m), (∀ t ∈ V, ψ i 0 t = F.F.mark k t) →
        (∀ t ∈ V', ψ' i 0 t = Q.F.mark k t) → ∀ t ∈ U, u i 0 t = 0) →
      (∀ i j, ∀ z ∈ Metric.ball (0 : ℂ) (3/4), ∀ z' ∈ Metric.ball (0 : ℂ) (3/4), ∀ t ∈ U,
        ψ' i z t = ψ' j z' t → ψ i (u i z t) (f t) = ψ j (u j z' t) (f t)) →
    Nonempty (LocalClassification F Q b c e) := by
  intro g n _ F b hnodes Q c e m V V' W W' φ φ' ψ ψ' _ _ _ hcV' h h' hcov hmatch hmarks
    U f u hUo hcU hUV' hfc hfV hf hu hu1 huc hu0 hcompat
  classical
  haveI := Q.geom.base_hausdorff
  haveI := Q.geom.total_hausdorff
  haveI := F.geom.total_hausdorff
  haveI := (F.obj b).val.curve.connected
  obtain ⟨x0⟩ : Nonempty (F.obj b).val.curve.C := inferInstance
  let y0 : F.T := (F.realise b x0).val
  have h34 : Metric.ball (0 : ℂ) (1/2) ⊆ Metric.ball (0 : ℂ) (3/4) :=
    Metric.ball_subset_ball (by norm_num)
  have h1b : Metric.ball (0 : ℂ) (1/2) ⊆ Metric.ball (0 : ℂ) 1 :=
    Metric.ball_subset_ball (by norm_num)
  let cov : Q.T → Fin m → Prop := fun y i => y ∈ W' i ∧ φ' i y ∈ Metric.ball (0 : ℂ) (3/4)
  let uT : Q.T → F.T := fun y =>
    if hy : ∃ i, cov y i then
      ψ hy.choose (u hy.choose (φ' hy.choose y) (Q.F.proj y)) (f (Q.F.proj y))
    else y0
  have hψ' : ∀ i, ∀ y ∈ W' i, ψ' i (φ' i y) (Q.F.proj y) = y := fun i y hy =>
    ((h' i).2.2.2.2.2 y hy).2
  have huT : ∀ i y, cov y i → Q.F.proj y ∈ U →
      uT y = ψ i (u i (φ' i y) (Q.F.proj y)) (f (Q.F.proj y)) := by
    intro i y hc hU
    have hex : ∃ j, cov y j := ⟨i, hc⟩
    have hj := hex.choose_spec
    simp only [uT, dif_pos hex]
    exact hcompat _ i _ hj.2 _ hc.2 _ hU ((hψ' _ y hj.1).trans (hψ' i y hc.1).symm)
  have hccov : ∀ y, Q.F.proj y = c → ∃ i, y ∈ W' i ∧ φ' i y ∈ Metric.ball (0 : ℂ) (1/2) := by
    intro y hy
    obtain ⟨x', hx'⟩ : ∃ x', (Q.realise c x').val = y :=
      ⟨(Q.realise c).symm ⟨y, hy⟩, by rw [Homeomorph.apply_symm_apply]⟩
    obtain ⟨i, z, hz, hψz⟩ :=
      hcov (F.realise b (e.hom.symm x')).val (F.realise b (e.hom.symm x')).2
    have h1 := hmatch i z (h1b hz) (e.hom.symm x') hψz.symm
    rw [Equiv.apply_symm_apply, hx'] at h1
    have h2 := (h' i).2.2.2.2.1 z (h1b hz) c hcV'
    refine ⟨i, h1 ▸ h2.1, ?_⟩
    rw [h1, h2.2.2]
    exact hz
  have hcentral : ∀ x : (F.obj b).val.curve.C,
      uT (Q.realise c (e.hom x)).val = (F.realise b x).val := by
    intro x
    obtain ⟨i, z, hz, hψz⟩ := hcov (F.realise b x).val (F.realise b x).2
    have h1 := hmatch i z (h1b hz) x hψz.symm
    have h2 := (h' i).2.2.2.2.1 z (h1b hz) c hcV'
    have hp : Q.F.proj (Q.realise c (e.hom x)).val = c := (Q.realise c (e.hom x)).2
    have hφ : φ' i (Q.realise c (e.hom x)).val = z := by rw [h1, h2.2.2]
    have hc : cov (Q.realise c (e.hom x)).val i :=
      ⟨h1 ▸ h2.1, by rw [hφ]; exact h34 hz⟩
    rw [huT i _ hc (by rw [hp]; exact hcU), hφ, hp, huc i z (h34 hz), hfc, hψz]
  -- neighbourhood on which every point is covered
  let O : Set Q.T := ⋃ i, W' i ∩ φ' i ⁻¹' Metric.ball (0 : ℂ) (3/4)
  have hO : IsOpen O := isOpen_iUnion fun i =>
    (h' i).2.2.1.continuousOn.isOpen_inter_preimage (h' i).1 Metric.isOpen_ball
  obtain ⟨N3, hN3o, hcN3, hN3⟩ := fibre_tube Q c O hO (fun y hy => by
    obtain ⟨i, hi1, hi2⟩ := hccov y hy
    exact mem_iUnion.2 ⟨i, hi1, h34 hi2⟩)
  let U0 : Set Q.B := U ∩ N3
  have hU0o : IsOpen U0 := hUo.inter hN3o
  have hcU0 : c ∈ U0 := ⟨hcU, hcN3⟩
  have hcovU0 : ∀ y, Q.F.proj y ∈ U0 → ∃ i, cov y i := fun y hy => by
    obtain ⟨i, hi⟩ := mem_iUnion.1 (hN3 hy.2)
    exact ⟨i, hi⟩
  have hsmooth : ContMDiffOn 𝓘(ℂ, TotalModel g n) 𝓘(ℂ, TotalModel g n) ω uT
      (Q.F.proj ⁻¹' U0) := by
    intro y hy
    obtain ⟨i, hc⟩ := hcovU0 y hy
    let Ω : Set Q.T := (W' i ∩ φ' i ⁻¹' Metric.ball (0 : ℂ) (3/4)) ∩ Q.F.proj ⁻¹' U
    have hΩ : IsOpen Ω :=
      ((h' i).2.2.1.continuousOn.isOpen_inter_preimage (h' i).1 Metric.isOpen_ball).inter
        (hUo.preimage Q.F.proj_continuous)
    have hyΩ : y ∈ Ω := ⟨hc, hy.1⟩
    have h1 : ContMDiffOn 𝓘(ℂ, TotalModel g n) 𝓘(ℂ, ℂ) ω (φ' i) Ω :=
      (h' i).2.2.1.mono fun y hy => hy.1.1
    have h2 : ContMDiffOn 𝓘(ℂ, TotalModel g n) 𝓘(ℂ, BaseModel g n) ω Q.F.proj Ω :=
      Q.hol.contMDiffOn
    have h4 : ContMDiffOn 𝓘(ℂ, TotalModel g n) 𝓘(ℂ, ℂ) ω
        (fun y => u i (φ' i y) (Q.F.proj y)) Ω :=
      (hu i).comp (h1.prod_mk h2) fun y hy => ⟨hy.1.2, hy.2⟩
    have h5 : ContMDiffOn 𝓘(ℂ, TotalModel g n) 𝓘(ℂ, BaseModel g n) ω
        (fun y => f (Q.F.proj y)) Ω := hf.comp h2 fun y hy => hy.2
    have h6 : ContMDiffOn 𝓘(ℂ, TotalModel g n) 𝓘(ℂ, TotalModel g n) ω
        (fun y => ψ i (u i (φ' i y) (Q.F.proj y)) (f (Q.F.proj y))) Ω :=
      (h i).2.2.2.1.comp (h4.prod_mk h5) fun y hy => ⟨hu1 i _ hy.1.2 _ hy.2, hfV hy.2⟩
    refine ((h6.contMDiffAt (hΩ.mem_nhds hyΩ)).congr_of_eventuallyEq ?_).contMDiffWithinAt
    filter_upwards [hΩ.mem_nhds hyΩ] with y' hy'
    exact huT i y' hy'.1 hy'.2
  have hover : ∀ y, Q.F.proj y ∈ U0 → F.F.proj (uT y) = f (Q.F.proj y) := by
    intro y hy
    obtain ⟨i, hc⟩ := hcovU0 y hy
    rw [huT i y hc hy.1]
    exact ((h i).2.2.2.2.1 _ (hu1 i _ hc.2 _ hy.1) _ (hfV hy.1)).2.1
  -- injectivity near a point of the central fibre
  have hloc : ∀ y, Q.F.proj y = c → ∃ Ω : Set Q.T, IsOpen Ω ∧ y ∈ Ω ∧ ∀ y1 ∈ Ω, ∀ y2 ∈ Ω,
      Q.F.proj y1 = Q.F.proj y2 → Q.F.proj y1 ∈ U0 → uT y1 = uT y2 → y1 = y2 := by
    intro y hy
    obtain ⟨i, hyW, hy2⟩ := hccov y hy
    set z0 := φ' i y with hz0def
    have hz0 : z0 ∈ Metric.ball (0 : ℂ) (3/4) := h34 hy2
    let χ := chartAt (BaseModel g n) c
    set x0 := χ c with hx0
    let h0 : ℂ × BaseModel g n → ℂ := fun p => u i p.1 (χ.symm p.2) - p.1
    have hm : ContMDiffAt 𝓘(ℂ, ℂ × BaseModel g n) 𝓘(ℂ, ℂ) ω
        (fun p : ℂ × BaseModel g n => u i p.1 (χ.symm p.2)) (z0, x0) := by
      rw [modelWithCornersSelf_prod, ← chartedSpaceSelf_prod]
      have h1 : ContMDiffAt (𝓘(ℂ, ℂ).prod 𝓘(ℂ, BaseModel g n))
          (𝓘(ℂ, ℂ).prod 𝓘(ℂ, BaseModel g n)) ω
          (fun p : ℂ × BaseModel g n => (p.1, χ.symm p.2)) (z0, x0) := by
        refine contMDiffAt_fst.prod_mk ?_
        have hs : ContMDiffAt 𝓘(ℂ, BaseModel g n) 𝓘(ℂ, BaseModel g n) ω χ.symm x0 :=
          contMDiffOn_chart_symm.contMDiffAt
            (χ.open_target.mem_nhds (mem_chart_target _ c))
        exact hs.comp (z0, x0) contMDiffAt_snd
      have h2 : ContMDiffAt (𝓘(ℂ, ℂ).prod 𝓘(ℂ, BaseModel g n)) 𝓘(ℂ, ℂ) ω
          (fun p : ℂ × Q.B => u i p.1 p.2) (z0, χ.symm x0) := by
        rw [show χ.symm x0 = c from χ.left_inv (mem_chart_source _ c)]
        exact (hu i).contMDiffAt ((Metric.isOpen_ball.prod hUo).mem_nhds ⟨hz0, hcU⟩)
      exact h2.comp (z0, x0) h1
    have hsm : ContDiffAt ℂ ω h0 (z0, x0) :=
      (contMDiffAt_iff_contDiffAt.1 hm).sub contDiffAt_fst
    have hsD := hsm.hasStrictFDerivAt (by exact le_top)
    set D := fderiv ℂ h0 (z0, x0) with hDdef
    have hD : ∀ w : ℂ, D (w, 0) = 0 := by
      have h1 := hsD.hasFDerivAt.comp z0 (hasFDerivAt_prod_mk_left (𝕜 := ℂ) z0 x0)
      have h2 : (fun z => h0 (z, x0)) =ᶠ[𝓝 z0] fun _ => (0 : ℂ) := by
        filter_upwards [Metric.isOpen_ball.mem_nhds hz0] with z hz
        show u i z (χ.symm (χ c)) - z = 0
        rw [χ.left_inv (mem_chart_source _ c), huc i z hz, sub_self]
      have h3 := h1.unique ((hasFDerivAt_const (0 : ℂ) z0).congr_of_eventuallyEq h2)
      intro w
      exact DFunLike.congr_fun h3 w
    have hev := hsD.isLittleO.def (show (0 : ℝ) < 1/2 by norm_num)
    obtain ⟨δ, hδ, hball⟩ := Metric.eventually_nhds_iff_ball.mp hev
    let Ω : Set Q.T := (W' i ∩ φ' i ⁻¹' (Metric.ball z0 δ ∩ Metric.ball (0 : ℂ) (3/4))) ∩
      Q.F.proj ⁻¹' (χ.source ∩ χ ⁻¹' Metric.ball x0 δ)
    have hΩ : IsOpen Ω :=
      ((h' i).2.2.1.continuousOn.isOpen_inter_preimage (h' i).1
        (Metric.isOpen_ball.inter Metric.isOpen_ball)).inter
        ((χ.isOpen_inter_preimage Metric.isOpen_ball).preimage Q.F.proj_continuous)
    refine ⟨Ω, hΩ, ?_, ?_⟩
    · refine ⟨⟨hyW, Metric.mem_ball_self hδ, hz0⟩, ?_⟩
      show Q.F.proj y ∈ χ.source ∩ χ ⁻¹' Metric.ball x0 δ
      rw [hy]
      exact ⟨mem_chart_source _ c, Metric.mem_ball_self hδ⟩
    · intro y1 h1 y2 h2 hp hU huv
      have hU2 : Q.F.proj y2 ∈ U0 := hp ▸ hU
      have e1 := huT i y1 ⟨h1.1.1, h1.1.2.2⟩ hU.1
      have e2 := huT i y2 ⟨h2.1.1, h2.1.2.2⟩ hU2.1
      rw [← hp] at e2
      have ew : u i (φ' i y1) (Q.F.proj y1) = u i (φ' i y2) (Q.F.proj y1) := by
        have a1 := ((h i).2.2.2.2.1 _ (hu1 i _ h1.1.2.2 _ hU.1) _ (hfV hU.1)).2.2
        have a2 := ((h i).2.2.2.2.1 (u i (φ' i y2) (Q.F.proj y1))
          (hu1 i _ h2.1.2.2 _ hU.1) _ (hfV hU.1)).2.2
        rw [← a1, ← a2, ← e1, ← e2, huv]
      have ez : φ' i y1 = φ' i y2 := by
        have ht : Q.F.proj y1 ∈ χ.source ∧ χ (Q.F.proj y1) ∈ Metric.ball x0 δ := h1.2
        have hp1 : (((φ' i y1, χ (Q.F.proj y1)), (φ' i y2, χ (Q.F.proj y1))) :
            (ℂ × BaseModel g n) × (ℂ × BaseModel g n)) ∈ Metric.ball ((z0, x0), (z0, x0)) δ := by
          rw [Metric.mem_ball, Prod.dist_eq, Prod.dist_eq, Prod.dist_eq]
          exact max_lt (max_lt h1.1.2.1 ht.2) (max_lt h2.1.2.1 ht.2)
        have key := hball _ hp1
        simp only at key
        have hd : ((φ' i y1, χ (Q.F.proj y1)) : ℂ × BaseModel g n) - (φ' i y2, χ (Q.F.proj y1))
            = (φ' i y1 - φ' i y2, 0) := by rw [Prod.mk_sub_mk, sub_self]
        have hh : h0 (φ' i y1, χ (Q.F.proj y1)) - h0 (φ' i y2, χ (Q.F.proj y1))
            = -(φ' i y1 - φ' i y2) := by
          show (u i (φ' i y1) (χ.symm (χ (Q.F.proj y1))) - φ' i y1)
            - (u i (φ' i y2) (χ.symm (χ (Q.F.proj y1))) - φ' i y2) = _
          rw [χ.left_inv ht.1, ew]
          ring
        rw [hd, hD, sub_zero, hh, norm_neg, Prod.norm_def, norm_zero,
          max_eq_left (norm_nonneg _)] at key
        have h00 : ‖φ' i y1 - φ' i y2‖ = 0 := by
          linarith [norm_nonneg (φ' i y1 - φ' i y2)]
        exact sub_eq_zero.1 (norm_eq_zero.1 h00)
      have r1 := hψ' i y1 h1.1.1
      have r2 := hψ' i y2 h2.1.1
      rw [← hp, ← ez] at r2
      exact r1.symm.trans r2
  -- injectivity on nearby fibres
  let Good : Set (Q.T × Q.T) := {p | Q.F.proj p.1 = Q.F.proj p.2 → Q.F.proj p.1 ∈ U0 →
    uT p.1 = uT p.2 → p.1 = p.2}
  have hcen : ∀ y1 y2 : Q.T, Q.F.proj y1 = c → (y1, y2) ∈ interior Good := by
    intro y1 y2 h1
    rw [mem_interior_iff_mem_nhds]
    by_cases h2 : Q.F.proj y2 = c
    · by_cases h12 : y1 = y2
      · obtain ⟨Ω, hΩ, hyΩ, hinj⟩ := hloc y1 h1
        refine mem_of_superset ((hΩ.prod hΩ).mem_nhds ⟨hyΩ, h12 ▸ hyΩ⟩) ?_
        rintro ⟨a1, a2⟩ ⟨ha1, ha2⟩
        exact hinj a1 ha1 a2 ha2
      · have hne : uT y1 ≠ uT y2 := by
          intro huv
          obtain ⟨x1, hx1⟩ : ∃ x, (Q.realise c (e.hom x)).val = y1 := by
            refine ⟨e.hom.symm ((Q.realise c).symm ⟨y1, h1⟩), ?_⟩
            rw [Equiv.apply_symm_apply, Homeomorph.apply_symm_apply]
          obtain ⟨x2, hx2⟩ : ∃ x, (Q.realise c (e.hom x)).val = y2 := by
            refine ⟨e.hom.symm ((Q.realise c).symm ⟨y2, h2⟩), ?_⟩
            rw [Equiv.apply_symm_apply, Homeomorph.apply_symm_apply]
          rw [← hx1, ← hx2, hcentral, hcentral] at huv
          have h3 : x1 = x2 := (F.realise b).injective (Subtype.ext huv)
          exact h12 (by rw [← hx1, ← hx2, h3])
        obtain ⟨A, B, hA, hB, hAy, hBy, hAB⟩ := t2_separation hne
        have hUo' : IsOpen (Q.F.proj ⁻¹' U0) := hU0o.preimage Q.F.proj_continuous
        have m1 : y1 ∈ Q.F.proj ⁻¹' U0 := by rw [mem_preimage, h1]; exact hcU0
        have m2 : y2 ∈ Q.F.proj ⁻¹' U0 := by rw [mem_preimage, h2]; exact hcU0
        have c1 := (hsmooth.continuousOn.continuousAt (hUo'.mem_nhds m1)).preimage_mem_nhds
          (hA.mem_nhds hAy)
        have c2 := (hsmooth.continuousOn.continuousAt (hUo'.mem_nhds m2)).preimage_mem_nhds
          (hB.mem_nhds hBy)
        refine mem_of_superset (prod_mem_nhds c1 c2) ?_
        rintro ⟨a1, a2⟩ ⟨ha1, ha2⟩ _ _ huv
        exact (Set.disjoint_left.1 hAB ha1 (huv ▸ ha2)).elim
    · have hne : c ≠ Q.F.proj y2 := fun hc => h2 hc.symm
      obtain ⟨A, B, hA, hB, hAy, hBy, hAB⟩ := t2_separation hne
      have c1 : Q.F.proj ⁻¹' A ∈ 𝓝 y1 :=
        (hA.preimage Q.F.proj_continuous).mem_nhds (by rw [mem_preimage, h1]; exact hAy)
      have c2 : Q.F.proj ⁻¹' B ∈ 𝓝 y2 := (hB.preimage Q.F.proj_continuous).mem_nhds hBy
      refine mem_of_superset (prod_mem_nhds c1 c2) ?_
      rintro ⟨a1, a2⟩ ⟨ha1, ha2⟩ hp
      have ha2' : Q.F.proj a1 ∈ B := by rw [hp]; exact ha2
      exact (Set.disjoint_left.1 hAB ha1 ha2').elim
  obtain ⟨N4, hN4o, hcN4, hinjN4⟩ : ∃ N : Set Q.B, IsOpen N ∧ c ∈ N ∧ ∀ y1 y2,
      Q.F.proj y1 = Q.F.proj y2 → Q.F.proj y1 ∈ N → Q.F.proj y1 ∈ U0 →
      uT y1 = uT y2 → y1 = y2 := by
    haveI : LocallyCompactSpace Q.B := ChartedSpace.locallyCompactSpace (BaseModel g n) Q.B
    obtain ⟨L, hL, hLn⟩ := exists_compact_mem_nhds c
    have hC : IsCompact ((Q.F.proj ⁻¹' L) ×ˢ (Q.F.proj ⁻¹' L) \ interior Good) :=
      ((Q.proper L hL).prod (Q.proper L hL)).diff isOpen_interior
    have hI := (hC.image (Q.F.proj_continuous.comp continuous_fst)).isClosed
    refine ⟨interior L \ (Q.F.proj ∘ Prod.fst) ''
        ((Q.F.proj ⁻¹' L) ×ˢ (Q.F.proj ⁻¹' L) \ interior Good), isOpen_interior.sdiff hI,
      ⟨mem_interior_iff_mem_nhds.2 hLn, ?_⟩, ?_⟩
    · rintro ⟨⟨y1, y2⟩, hy, h1⟩
      exact hy.2 (hcen y1 y2 h1)
    · intro y1 y2 hp hN hU huv
      have hG : (y1, y2) ∈ interior Good := by
        by_contra hG
        refine hN.2 ⟨(y1, y2), ⟨⟨?_, ?_⟩, hG⟩, rfl⟩
        · exact interior_subset (s := L) hN.1
        · show Q.F.proj y2 ∈ L
          rw [← hp]
          exact interior_subset (s := L) hN.1
      exact interior_subset (s := Good) hG hp hU huv
  -- smoothness of the nearby fibres
  have hνb : Function.Injective (F.obj b).val.curve.ν := by
    intro x y hxy
    by_contra hne
    have : (F.obj b).val.curve.ν x ∈ (F.obj b).val.curve.nodes := ⟨x, y, hne, rfl, hxy.symm⟩
    rw [hnodes] at this
    exact this
  have hνc : Function.Injective (Q.obj c).val.curve.ν := by
    intro x y hxy
    have key : ∀ w, (F.obj b).val.curve.ν (e.lift.symm w)
        = e.hom.symm ((Q.obj c).val.curve.ν w) := by
      intro w
      rw [eq_comm, Equiv.symm_apply_eq, e.hom_ν, Diffeomorph.apply_symm_apply]
    exact e.lift.symm.injective
      (hνb ((key x).trans ((congrArg e.hom.symm hxy).trans (key y).symm)))
  obtain ⟨N1, hN1o, hcN1, hN1⟩ := fibre_tube Q c _ Q.geom.open_smooth
    (fibre_subset_smoothLocus_of_injective Q c hνc)
  obtain ⟨N2, hN2o, hbN2, hN2⟩ := fibre_tube F b _ F.geom.open_smooth
    (fibre_subset_smoothLocus_of_injective F b hνb)
  let U' : Set Q.B := U0 ∩ N4 ∩ N1 ∩ (U ∩ f ⁻¹' N2)
  have hU'o : IsOpen U' :=
    ((hU0o.inter hN4o).inter hN1o).inter (hf.continuousOn.isOpen_inter_preimage hUo hN2o)
  have hcU' : c ∈ U' := ⟨⟨⟨hcU0, hcN4⟩, hcN1⟩, hcU, by rw [mem_preimage, hfc]; exact hbN2⟩
  have hU'U0 : U' ⊆ U0 := fun a ha => ha.1.1.1
  have hfib : ∀ a ∈ U', ∃ i : MarkedCurve.Iso (Q.obj a).val (F.obj (f a)).val,
      ∀ x, uT (Q.realise a x).val = (F.realise (f a) (i.hom x)).val := by
    intro a ha
    have haU0 : a ∈ U0 := hU'U0 ha
    have haU : a ∈ U := haU0.1
    have hνQ : Function.Injective (Q.obj a).val.curve.ν :=
      injective_of_fibre_subset_smoothLocus Q a fun y hy => hN1 (by
        rw [mem_preimage, mem_singleton_iff.1 hy]; exact ha.1.2)
    have hνF : Function.Injective (F.obj (f a)).val.curve.ν :=
      injective_of_fibre_subset_smoothLocus F (f a) fun y hy => hN2 (by
        rw [mem_preimage, mem_singleton_iff.1 hy]; exact ha.2.2)
    have hp : ∀ x, Q.F.proj (Q.realise a x).val = a := fun x => (Q.realise a x).2
    have hpU0 : ∀ x, Q.F.proj (Q.realise a x).val ∈ U0 := fun x => by rw [hp]; exact haU0
    have hmem : ∀ x, uT (Q.realise a x).val ∈ F.F.fibre (f a) := fun x => by
      show F.F.proj (uT (Q.realise a x).val) = f a
      rw [hover _ (hpU0 x), hp]
    let homf : (Q.obj a).val.curve.C → (F.obj (f a)).val.curve.C := fun x =>
      (F.realise (f a)).symm ⟨uT (Q.realise a x).val, hmem x⟩
    have hreal : ∀ x, (F.realise (f a) (homf x)).val = uT (Q.realise a x).val := fun x => by
      simp only [homf, Homeomorph.apply_symm_apply]
    have hhom_inj : Function.Injective homf := by
      intro x1 x2 hx
      have huv : uT (Q.realise a x1).val = uT (Q.realise a x2).val := by
        rw [← hreal, ← hreal, hx]
      have h3 := hinjN4 _ _ ((hp x1).trans (hp x2).symm)
        (by rw [hp]; exact ha.1.1.2) (hpU0 x1) huv
      exact (Q.realise a).injective (Subtype.ext h3)
    let EF := curveHomeomorph (F.obj (f a)).val hνF
    let EQ := curveHomeomorph (Q.obj a).val hνQ
    let L0 : (Q.obj a).val.curve.N → (F.obj (f a)).val.curve.N := fun z => EF.symm (homf (EQ z))
    have hνL : ∀ z, (F.obj (f a)).val.curve.ν (L0 z) = homf ((Q.obj a).val.curve.ν z) :=
      fun z => EF.apply_symm_apply _
    let α : (Q.obj a).val.curve.N → F.T := fun z =>
      uT (Q.realise a ((Q.obj a).val.curve.ν z)).val
    have hβα : ∀ z, (F.realise (f a) ((F.obj (f a)).val.curve.ν (L0 z))).val = α z := fun z => by
      rw [hνL, hreal]
    have hαsm : ContMDiff 𝓘(ℂ, ℂ) 𝓘(ℂ, TotalModel g n) ω α :=
      hsmooth.comp_contMDiff (contMDiff_fibre_parametrization Q a) fun z => hpU0 _
    have hL0sm : ContMDiff 𝓘(ℂ, ℂ) 𝓘(ℂ, ℂ) ω L0 := by
      intro z0
      obtain ⟨i, hc⟩ := hcovU0 _ (hpU0 ((Q.obj a).val.curve.ν z0))
      obtain ⟨A, fc, γ, -, -, hγ, -, hBγ⟩ := exists_fibre_coordinate F (f a) hνF 1 V (W i) (φ i)
        (ψ i) one_pos (hfV haU) (h i).1 (h i).2.2.1 (h i).2.2.2.1 (h i).2.2.2.2.1
        (h i).2.2.2.2.2
      let q : (Q.obj a).val.curve.N → Q.T := fun z => (Q.realise a ((Q.obj a).val.curve.ν z)).val
      have hq : Continuous q := (contMDiff_fibre_parametrization Q a).continuous
      let Ω : Set (Q.obj a).val.curve.N := q ⁻¹' (W' i ∩ φ' i ⁻¹' Metric.ball (0 : ℂ) (3/4))
      have hΩ : IsOpen Ω := ((h' i).2.2.1.continuousOn.isOpen_inter_preimage (h' i).1
        Metric.isOpen_ball).preimage hq
      have hz0 : z0 ∈ Ω := hc
      have hw : ∀ z ∈ Ω, α z ∈ W i ∧ φ i (α z) ∈ Metric.ball (0 : ℂ) 1 ∧
          ψ i (φ i (α z)) (f a) = α z := by
        intro z hz
        have hpz : Q.F.proj (q z) = a := hp _
        have hαz : α z = ψ i (u i (φ' i (q z)) a) (f a) := by
          have := huT i (q z) hz (by rw [hpz]; exact haU)
          rwa [hpz] at this
        have hw1 : u i (φ' i (q z)) a ∈ Metric.ball (0 : ℂ) 1 := hu1 i _ hz.2 a haU
        have h3 := (h i).2.2.2.2.1 _ hw1 (f a) (hfV haU)
        have hφ : φ i (α z) = u i (φ' i (q z)) a := by rw [hαz]; exact h3.2.2
        refine ⟨by rw [hαz]; exact h3.1, by rw [hφ]; exact hw1, by rw [hφ, hαz]⟩
      have hL : ∀ z ∈ Ω, L0 z = γ (φ i (α z)) := by
        intro z hz
        have h3 := hw z hz
        apply hνF
        apply (F.realise (f a)).injective
        apply Subtype.ext
        rw [hβα, (hBγ _ h3.2.1).2.2, h3.2.2]
      have hφα : ContMDiffAt 𝓘(ℂ, ℂ) 𝓘(ℂ, ℂ) ω (fun z => φ i (α z)) z0 :=
        ((h i).2.2.1.contMDiffAt ((h i).1.mem_nhds (hw z0 hz0).1)).comp z0 (hαsm z0)
      have hγ' : ContMDiffAt 𝓘(ℂ, ℂ) 𝓘(ℂ, ℂ) ω γ (φ i (α z0)) :=
        hγ.contMDiffAt (Metric.isOpen_ball.mem_nhds (hw z0 hz0).2.1)
      refine (hγ'.comp z0 hφα).congr_of_eventuallyEq ?_
      filter_upwards [hΩ.mem_nhds hz0] with z hz
      exact hL z hz
    have hL0inj : Function.Injective L0 := by
      intro z1 z2 hz
      have h3 : homf ((Q.obj a).val.curve.ν z1) = homf ((Q.obj a).val.curve.ν z2) := by
        rw [← hνL, ← hνL, hz]
      exact hνQ (hhom_inj h3)
    have hL0open : IsOpenMap L0 := isOpenMap_of_injective_holomorphic L0 hL0sm hL0inj
    have hL0surj : Function.Surjective L0 := by
      haveI := (F.obj (f a)).val.curve.connected
      haveI := (Q.obj a).val.curve.connected
      haveI : ConnectedSpace (F.obj (f a)).val.curve.N :=
        EF.symm.surjective.connectedSpace EF.symm.continuous
      haveI : Nonempty (Q.obj a).val.curve.N := ⟨EQ.symm (Classical.arbitrary _)⟩
      have hcl : IsClopen (range L0) :=
        ⟨(isCompact_range hL0sm.continuous).isClosed, hL0open.isOpen_range⟩
      exact range_eq_univ.1 (hcl.eq_univ (range_nonempty L0))
    let H : (Q.obj a).val.curve.N ≃ₜ (F.obj (f a)).val.curve.N :=
      Homeomorph.homeomorphOfContinuousOpen (Equiv.ofBijective L0 ⟨hL0inj, hL0surj⟩)
        hL0sm.continuous hL0open
    have hHsm : ContMDiff 𝓘(ℂ, ℂ) 𝓘(ℂ, ℂ) ω H := hL0sm
    let lift : (Q.obj a).val.curve.N ≃ₘ^ω⟮𝓘(ℂ, ℂ), 𝓘(ℂ, ℂ)⟯ (F.obj (f a)).val.curve.N :=
      { toEquiv := H.toEquiv
        contMDiff_toFun := hHsm
        contMDiff_invFun := contMDiff_symm_of_holomorphic H hHsm }
    have hhom_surj : Function.Surjective homf := by
      intro y
      obtain ⟨w, rfl⟩ := (F.obj (f a)).val.curve.ν_surjective y
      obtain ⟨z, rfl⟩ := hL0surj w
      exact ⟨_, (hνL z).symm⟩
    refine ⟨{ lift := lift
              hom := Equiv.ofBijective homf ⟨hhom_inj, hhom_surj⟩
              hom_ν := fun z => (hνL z).symm
              hom_mark := ?_ }, fun x => (hreal x).symm⟩
    intro k
    show homf ((Q.obj a).val.mark k) = (F.obj (f a)).val.mark k
    obtain ⟨i, hi, hi', -⟩ := hmarks k
    have haV' : a ∈ V' := hUV' haU
    apply (F.realise (f a)).injective
    apply Subtype.ext
    rw [hreal, F.mark, Q.mark]
    have h2 := (h' i).2.2.2.2.1 0 (Metric.mem_ball_self one_pos) a haV'
    have hc : cov (Q.F.mark k a) i := by
      rw [← hi' a haV']
      exact ⟨h2.1, by rw [h2.2.2]; exact Metric.mem_ball_self (by norm_num)⟩
    have hpm : Q.F.proj (Q.F.mark k a) = a := Q.F.mark_section k a
    rw [huT i _ hc (by rw [hpm]; exact haU), hpm, ← hi' a haV', h2.2.2, hu0 k i hi hi' a haU,
      hi (f a) (hfV haU)]
  exact ⟨{ U := U'
           isOpen := hU'o
           mem := hcU'
           f := f
           u := uT
           base_eq := hfc
           holBase := hf.mono fun a ha => (hU'U0 ha).1
           holTotal := hsmooth.mono (preimage_mono hU'U0)
           over := fun z hz => hover z (hU'U0 hz)
           fibre := hfib
           central := hcentral }⟩

end ImplicitAtlas.Impl.Full.XP.TerminalAnalysis.RecoveredCurveFamilies.Charts.Smooth.Universality
