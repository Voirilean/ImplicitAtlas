import ImplicitAtlas.Specs.Full.AN.NodalFamily

/-! Joint smooth representation of the pulled back linear perturbation in coordinates, and its
derivative along a path of marked points, maps and parameters. -/

noncomputable section

namespace ImplicitAtlas.Impl.Full.GW.AtlasRegularity.GeometricFamily.Fredholm.Stabilization.LambdaDeriv

open Set Filter Topology
open scoped Manifold ContDiff
open ImplicitAtlas.Full.AN

set_option maxHeartbeats 1000000

lemma contMDiffAt_pi_of {EP : Type*} [NormedAddCommGroup EP] [NormedSpace ℝ EP]
    {EC : Type*} [NormedAddCommGroup EC] [NormedSpace ℝ EC]
    {HC : Type*} [TopologicalSpace HC] {IC : ModelWithCorners ℝ EC HC}
    {C : Type*} [TopologicalSpace C] [ChartedSpace HC C] {r : ℕ}
    (f : EP → Fin r → C) (x : EP) (h : ∀ i, ContMDiffAt 𝓘(ℝ, EP) IC ∞ (fun p => f p i) x) :
    ContMDiffAt 𝓘(ℝ, EP) (ModelWithCorners.pi (fun _ : Fin r => IC)) ∞ f x := by
  rw [contMDiffAt_iff]
  refine ⟨continuousAt_pi.2 fun i => (h i).continuousAt, ?_⟩
  exact contDiffWithinAt_pi.2 fun i => (contMDiffAt_iff.1 (h i)).2

lemma contMDiff_const_section {P : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P] (e0 : P) :
    ContMDiff 𝓘(ℝ, P) 𝓘(ℝ, P).tangent ∞
      (fun y : P => (⟨y, e0⟩ : TangentBundle 𝓘(ℝ, P) P)) := by
  intro y
  rw [contMDiffAt_iff]
  refine ⟨?_, ?_⟩
  · have h : ContinuousAt (fun s : P => ((s, e0) : ModelProd P P)) y :=
      continuousAt_id.prod continuousAt_const
    exact (tangentBundleModelSpaceHomeomorph 𝓘(ℝ, P)).symm.continuous.continuousAt.comp h
  · simp only [extChartAt_model_space_eq_id, PartialEquiv.refl_symm, PartialEquiv.refl_coe,
      id_eq, modelWithCornersSelf_coe, range_id, contDiffWithinAt_univ, Function.comp_id]
    have heq : (extChartAt 𝓘(ℝ, P).tangent (⟨y, e0⟩ : TangentBundle 𝓘(ℝ, P) P) ∘
        (fun s => (⟨s, e0⟩ : TangentBundle 𝓘(ℝ, P) P))) = fun s => (s, e0) := by
      funext s
      refine Prod.ext rfl ?_
      change tangentCoordChange 𝓘(ℝ, P) s y s e0 = e0
      simp [tangentCoordChange, extChartAt_model_space_eq_id]
    rw [heq]
    exact contDiffAt_id.prod contDiffAt_const

variable {Mbar C : Type} [TopologicalSpace Mbar] [TopologicalSpace C] {m : ℕ}
  {F : NodalCurveFamily Mbar C m}
  {EM : Type} [NormedAddCommGroup EM] [NormedSpace ℝ EM]
  {HM : Type} [TopologicalSpace HM] {EC : Type} [NormedAddCommGroup EC] [NormedSpace ℝ EC]
  {HC : Type} [TopologicalSpace HC] {IM : ModelWithCorners ℝ EM HM}
  {IC : ModelWithCorners ℝ EC HC} [ChartedSpace HM Mbar] [ChartedSpace HC C]
  {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V]
  {X : Type} [TopologicalSpace X] [ChartedSpace V X]
  {J : AlmostComplexStructure 𝓘(ℝ, V) X} {r : ℕ}
  {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {P : Type} [NormedAddCommGroup P] [NormedSpace ℝ P]

/-- The open set of admissible coordinates of the marked points. -/
def pointSet (G : NodalGeometry F IM IC) (s : Mbar)
    (τ0 : Fin r → (G.norm s).surface.carrier) : Set (Fin r → ℂ) :=
  {σ | ∀ i, σ i ∈ (chartAt ℂ (τ0 i)).target ∧
    ((G.norm s).ν ((chartAt ℂ (τ0 i)).symm (σ i))).val ∈ F.smoothLocus IM IC}

lemma isOpen_pointSet (G : NodalGeometry F IM IC) (s : Mbar)
    (τ0 : Fin r → (G.norm s).surface.carrier) : IsOpen (pointSet G s τ0) := by
  have h : pointSet G s τ0 = ⋂ i, (fun σ : Fin r → ℂ => σ i) ⁻¹'
      ((chartAt ℂ (τ0 i)).target ∩ (chartAt ℂ (τ0 i)).symm ⁻¹'
        ((fun z => ((G.norm s).ν z).val) ⁻¹' F.smoothLocus IM IC)) := by
    ext σ
    simp [pointSet]
  rw [h]
  refine isOpen_iInter_of_finite fun i => IsOpen.preimage (continuous_apply i) ?_
  exact (chartAt ℂ (τ0 i)).isOpen_inter_preimage_symm
    (G.open_smooth.preimage (G.norm s).smooth.continuous)

set_option linter.unusedVariables false in
/-- The linear perturbation, read in coordinates, is one smooth function of the coordinates of
the marked points, of the curve parameter and of the target point, linear in the coefficient. -/
theorem exists_lambda_rep (G : NodalGeometry F IM IC) (L : NodalPerturbation G J r E) (s : Mbar)
    (κ : P → (G.norm s).surface.carrier) (D : Set P) (hD : IsOpen D)
    (hκ : ContMDiffOn 𝓘(ℝ, P) 𝓘(ℝ, ℂ) ∞ κ D) (e0 : P)
    (τ0 : Fin r → (G.norm s).surface.carrier) (c : X) :
    ∃ Φ : (Fin r → ℂ) × P × V → (E →L[ℝ] V),
      ContDiffOn ℝ ∞ Φ (pointSet G s τ0 ×ˢ (D ×ˢ (chartAt V c).target)) ∧
      ∀ σ ∈ pointSet G s τ0, ∀ y ∈ D, ∀ w ∈ (chartAt V c).target, ∀ (e : E)
        (ht : ∀ i, ((G.norm s).ν ((chartAt ℂ (τ0 i)).symm (σ i))).val ∈ F.smoothLocus IM IC ∧
          F.proj ((G.norm s).ν ((chartAt ℂ (τ0 i)).symm (σ i))).val = s),
        (mfderiv 𝓘(ℝ, V) 𝓘(ℝ, V) (chartAt V c) ((chartAt V c).symm w)
          (L.pullback e s (fun i => ((G.norm s).ν ((chartAt ℂ (τ0 i)).symm (σ i))).val) ht (κ y)
            ((chartAt V c).symm w) (mfderiv 𝓘(ℝ, P) 𝓘(ℝ, ℂ) κ y e0)) : V) = Φ (σ, y, w) e := by
  classical
  letI := G.total
  letI := J.manifold
  haveI : IsManifold IC 1 C := IsManifold.of_le (n := ∞) (mod_cast le_top)
  haveI : IsManifold 𝓘(ℝ, V) 1 X := IsManifold.of_le (n := ∞) (mod_cast le_top)
  haveI : IsManifold 𝓘(ℝ, ℂ) ∞ (G.norm s).surface.carrier := (G.norm s).surface.smooth
  haveI : IsManifold 𝓘(ℝ, ℂ) 1 (G.norm s).surface.carrier := IsManifold.of_le (n := ∞) (mod_cast le_top)
  set c₀ := chartAt V c with hc₀
  set ν' : (G.norm s).surface.carrier → C := fun z => ((G.norm s).ν z).val with hν'
  have hν : ContMDiff 𝓘(ℝ, ℂ) IC ∞ ν' := (G.norm s).smooth
  obtain ⟨U, hU, hUc, hUz⟩ := L.zero_near_nodes
  let b := Module.finBasis ℝ E
  have hg := fun j => L.smooth (b j)
  choose gg hgg hgeq using hg
  -- the composite curve normalization
  have hνκ : ContMDiffOn 𝓘(ℝ, P) IC ∞ (ν' ∘ κ) D := hν.comp_contMDiffOn hκ
  let q : (Fin r → ℂ) × P × V → (Fin r → C) × TangentBundle IC C × X := fun p =>
    (fun i => ν' ((chartAt ℂ (τ0 i)).symm (p.1 i)),
      tangentMapWithin 𝓘(ℝ, P) IC (ν' ∘ κ) D ⟨p.2.1, e0⟩, c₀.symm p.2.2)
  let frame : TangentBundle 𝓘(ℝ, V) X → V := fun z =>
    (tangentMapWithin 𝓘(ℝ, V) 𝓘(ℝ, V) c₀ c₀.source z).2
  let Gj : Fin (Module.finrank ℝ E) → (Fin r → ℂ) × P × V → V := fun j p => frame (gg j (q p))
  let Φ : (Fin r → ℂ) × P × V → (E →L[ℝ] V) := fun p =>
    if ν' (κ p.2.1) ∈ U then 0 else
      ∑ j, ContinuousLinearMap.smulRightL ℝ E V (b.coord j).toContinuousLinearMap (Gj j p)
  -- the value of the pieces at smooth points
  have hvert : ∀ y ∈ D, (tangentMapWithin 𝓘(ℝ, P) IC (ν' ∘ κ) D ⟨y, e0⟩ : TangentBundle IC C) =
      ⟨ν' (κ y), ((G.norm s).dν (κ y) (mfderiv 𝓘(ℝ, P) 𝓘(ℝ, ℂ) κ y e0)).val⟩ := by
    intro y hy
    have hκd : MDifferentiableAt 𝓘(ℝ, P) 𝓘(ℝ, ℂ) κ y :=
      (hκ.contMDiffAt (hD.mem_nhds hy)).mdifferentiableAt (by simp)
    have hνd : MDifferentiableAt 𝓘(ℝ, ℂ) IC ν' (κ y) := hν.mdifferentiableAt (by simp)
    have h1 : mfderivWithin 𝓘(ℝ, P) IC (ν' ∘ κ) D y = mfderiv 𝓘(ℝ, P) IC (ν' ∘ κ) y :=
      mfderivWithin_of_isOpen hD hy
    have h2 := mfderiv_comp y hνd hκd
    simp only [tangentMapWithin, h1, h2]
    rfl
  have hfib : ∀ σ ∈ pointSet G s τ0, ∀ y ∈ D, ν' (κ y) ∈ F.smoothLocus IM IC →
      F.InFibreProduct IM IC (fun i => ν' ((chartAt ℂ (τ0 i)).symm (σ i))) (ν' (κ y)) := by
    intro σ hσ y _ hy
    refine ⟨hy, fun i => ⟨(hσ i).2, ?_⟩⟩
    have h1 : F.proj (ν' ((chartAt ℂ (τ0 i)).symm (σ i))) = s :=
      ((G.norm s).ν ((chartAt ℂ (τ0 i)).symm (σ i))).property
    have h2 : F.proj (ν' (κ y)) = s := ((G.norm s).ν (κ y)).property
    rw [h1, h2]
  have hval : ∀ j, ∀ σ ∈ pointSet G s τ0, ∀ y ∈ D, ∀ w ∈ c₀.target,
      ∀ hy : ν' (κ y) ∈ F.smoothLocus IM IC, ∀ h : F.InFibreProduct IM IC
        (fun i => ν' ((chartAt ℂ (τ0 i)).symm (σ i))) (ν' (κ y)),
      gg j (q (σ, y, w)) = ⟨c₀.symm w, L.value (b j) ⟨(_, ν' (κ y)), h⟩ (c₀.symm w)
        ((G.norm s).dν (κ y) (mfderiv 𝓘(ℝ, P) 𝓘(ℝ, ℂ) κ y e0))⟩ := by
    intro j σ hσ y hy w _ _ h
    have := hgeq j _ _ h (c₀.symm w) ((G.norm s).dν (κ y) (mfderiv 𝓘(ℝ, P) 𝓘(ℝ, ℂ) κ y e0))
    rw [← this]
    simp only [q, hvert y hy]
  have hframe : ∀ (x : X) (u : TangentSpace 𝓘(ℝ, V) x), x ∈ c₀.source →
      frame ⟨x, u⟩ = (mfderiv 𝓘(ℝ, V) 𝓘(ℝ, V) c₀ x u : V) := by
    intro x u hx
    simp only [frame, tangentMapWithin]
    rw [mfderivWithin_of_isOpen c₀.open_source hx]
  have hsum : ∀ (e : E) (p : (Fin r → ℂ) × P × V),
      (∑ j, ContinuousLinearMap.smulRightL ℝ E V (b.coord j).toContinuousLinearMap (Gj j p)) e =
        ∑ j, b.repr e j • Gj j p := by
    intro e p
    rw [ContinuousLinearMap.sum_apply]
    rfl
  refine ⟨Φ, ?_, ?_⟩
  · rintro ⟨σ0, y0, w0⟩ ⟨hσ0, hy0, hw0⟩
    have hO : IsOpen (pointSet G s τ0 ×ˢ (D ×ˢ c₀.target)) :=
      (isOpen_pointSet G s τ0).prod (hD.prod c₀.open_target)
    refine ContDiffAt.contDiffWithinAt ?_
    have hcont : ContinuousOn (ν' ∘ κ) D := hνκ.continuousOn
    have hproj : Continuous (fun p : (Fin r → ℂ) × P × V => p.2.1) := continuous_fst.comp continuous_snd
    by_cases hmem : ν' (κ y0) ∈ U
    · have hopen : IsOpen (D ∩ (ν' ∘ κ) ⁻¹' U) := hcont.isOpen_inter_preimage hD hU
      have hev : Φ =ᶠ[𝓝 (σ0, y0, w0)] fun _ => 0 := by
        filter_upwards [(hopen.preimage hproj).mem_nhds (show (σ0, y0, w0) ∈ _ from ⟨hy0, hmem⟩)]
          with p hp
        exact if_pos hp.2
      exact contDiffAt_const.congr_of_eventuallyEq hev
    · have hsm0 : ν' (κ y0) ∈ F.smoothLocus IM IC := by
        by_contra h
        exact hmem (hUc h)
      set D1 : Set P := D ∩ (ν' ∘ κ) ⁻¹' F.smoothLocus IM IC with hD1
      have hD1o : IsOpen D1 := hcont.isOpen_inter_preimage hD G.open_smooth
      set O1 : Set ((Fin r → ℂ) × P × V) := pointSet G s τ0 ×ˢ (D1 ×ˢ c₀.target) with hO1
      have hO1o : IsOpen O1 := (isOpen_pointSet G s τ0).prod (hD1o.prod c₀.open_target)
      have h0 : (σ0, y0, w0) ∈ O1 := ⟨hσ0, ⟨hy0, hsm0⟩, hw0⟩
      -- smoothness of the curve
      have hq : ContMDiffOn 𝓘(ℝ, (Fin r → ℂ) × P × V)
          ((ModelWithCorners.pi (fun _ : Fin r => IC)).prod (IC.tangent.prod 𝓘(ℝ, V))) ∞ q O1 := by
        intro p hp
        refine ContMDiffAt.contMDiffWithinAt ?_
        refine ContMDiffAt.prod_mk ?_ (ContMDiffAt.prod_mk ?_ ?_)
        · refine contMDiffAt_pi_of _ _ fun i => ?_
          have hci : ContMDiffAt 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) ∞ (chartAt ℂ (τ0 i)).symm (p.1 i) :=
            (contMDiffOn_chart_symm (I := 𝓘(ℝ, ℂ)) (H := ℂ) (x := τ0 i) (n := ∞)).contMDiffAt
              ((chartAt ℂ (τ0 i)).open_target.mem_nhds (hp.1 i).1)
          have hpr : ContMDiffAt 𝓘(ℝ, (Fin r → ℂ) × P × V) 𝓘(ℝ, ℂ) ∞
              (fun p : (Fin r → ℂ) × P × V => p.1 i) p :=
            ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin r => ℂ) i).comp
              (ContinuousLinearMap.fst ℝ (Fin r → ℂ) (P × V))).contMDiff.contMDiffAt
          exact (hν.contMDiffAt).comp p (hci.comp p hpr)
        · have htm : ContMDiffOn 𝓘(ℝ, P).tangent IC.tangent ∞
              (tangentMapWithin 𝓘(ℝ, P) IC (ν' ∘ κ) D) (Bundle.TotalSpace.proj ⁻¹' D) :=
            hνκ.contMDiffOn_tangentMapWithin (m := ∞) (by simp) hD.uniqueMDiffOn
          have hopen : IsOpen (Bundle.TotalSpace.proj ⁻¹' D :
              Set (TangentBundle 𝓘(ℝ, P) P)) :=
            hD.preimage (FiberBundle.continuous_proj P (TangentSpace 𝓘(ℝ, P)))
          have hsec : ContMDiff 𝓘(ℝ, P) 𝓘(ℝ, P).tangent ∞
              (fun y : P => (⟨y, e0⟩ : TangentBundle 𝓘(ℝ, P) P)) := contMDiff_const_section e0
          have hpr : ContMDiffAt 𝓘(ℝ, (Fin r → ℂ) × P × V) 𝓘(ℝ, P) ∞
              (fun p : (Fin r → ℂ) × P × V => p.2.1) p :=
            ((ContinuousLinearMap.fst ℝ P V).comp
              (ContinuousLinearMap.snd ℝ (Fin r → ℂ) (P × V))).contMDiff.contMDiffAt
          have h2 := (hsec.contMDiffAt).comp p hpr
          exact (htm.contMDiffAt (hopen.mem_nhds (show p.2.1 ∈ D from hp.2.1.1))).comp p h2
        · have hci : ContMDiffAt 𝓘(ℝ, V) 𝓘(ℝ, V) ∞ c₀.symm p.2.2 :=
            (contMDiffOn_chart_symm (I := 𝓘(ℝ, V)) (H := V) (x := c) (n := ∞)).contMDiffAt
              (c₀.open_target.mem_nhds hp.2.2)
          have hpr : ContMDiffAt 𝓘(ℝ, (Fin r → ℂ) × P × V) 𝓘(ℝ, V) ∞
              (fun p : (Fin r → ℂ) × P × V => p.2.2) p :=
            ((ContinuousLinearMap.snd ℝ P V).comp
              (ContinuousLinearMap.snd ℝ (Fin r → ℂ) (P × V))).contMDiff.contMDiffAt
          exact hci.comp p hpr
      have hGj : ∀ j, ContDiffOn ℝ ∞ (Gj j) O1 := by
        intro j
        rw [← contMDiffOn_iff_contDiffOn]
        have hmaps : MapsTo q O1 {p : (Fin r → C) × TangentBundle IC C × X |
            F.InFibreProduct IM IC p.1 p.2.1.proj ∧
              p.2.1.snd ∈ F.vertical IM IC p.2.1.proj} := by
          rintro ⟨σ, y, w⟩ ⟨hσ, hy, _⟩
          have hv := hvert y hy.1
          refine ⟨?_, ?_⟩
          · simp only [q, hv]
            exact hfib σ hσ y hy.1 hy.2
          · have key : ∀ z : TangentBundle IC C, z = ⟨ν' (κ y),
                ((G.norm s).dν (κ y) (mfderiv 𝓘(ℝ, P) 𝓘(ℝ, ℂ) κ y e0)).val⟩ →
                z.snd ∈ F.vertical IM IC z.proj := by
              rintro z rfl
              exact ((G.norm s).dν (κ y) _).property
            exact key _ hv
        have hgq := (hgg j).comp hq hmaps
        have htm : ContMDiffOn 𝓘(ℝ, V).tangent 𝓘(ℝ, V).tangent ∞
            (tangentMapWithin 𝓘(ℝ, V) 𝓘(ℝ, V) c₀ c₀.source)
            (Bundle.TotalSpace.proj ⁻¹' c₀.source) :=
          (contMDiffOn_chart (I := 𝓘(ℝ, V)) (H := V) (x := c) (n := ∞)).contMDiffOn_tangentMapWithin
            (m := ∞) (by simp) c₀.open_source.uniqueMDiffOn
        have hfr : ContMDiffOn 𝓘(ℝ, V).tangent 𝓘(ℝ, V) ∞ frame
            (Bundle.TotalSpace.proj ⁻¹' c₀.source) :=
          (contMDiff_snd_tangentBundle_modelSpace V 𝓘(ℝ, V)).comp_contMDiffOn htm
        refine hfr.comp hgq ?_
        rintro ⟨σ, y, w⟩ ⟨hσ, hy, hw⟩
        show (gg j (q (σ, y, w))).proj ∈ c₀.source
        rw [hval j σ hσ y hy.1 w hw hy.2 (hfib σ hσ y hy.1 hy.2)]
        exact c₀.map_target hw
      have hsmooth : ContDiffOn ℝ ∞ (fun p => ∑ j,
          ContinuousLinearMap.smulRightL ℝ E V (b.coord j).toContinuousLinearMap (Gj j p)) O1 :=
        ContDiffOn.sum fun j _ =>
          (ContinuousLinearMap.smulRightL ℝ E V
            (b.coord j).toContinuousLinearMap).contDiff.comp_contDiffOn (hGj j)
      have hev : Φ =ᶠ[𝓝 (σ0, y0, w0)] fun p => ∑ j,
          ContinuousLinearMap.smulRightL ℝ E V (b.coord j).toContinuousLinearMap (Gj j p) := by
        filter_upwards [hO1o.mem_nhds h0] with p hp
        by_cases hpU : ν' (κ p.2.1) ∈ U
        · have hz : ∀ j, Gj j p = 0 := by
            intro j
            obtain ⟨σ, y, w⟩ := p
            obtain ⟨hσ, hy, hw⟩ := hp
            have hf := hfib σ hσ y hy.1 hy.2
            have hv0 : L.value (b j) ⟨(_, ν' (κ y)), hf⟩ (c₀.symm w) = 0 := hUz (b j) _ hpU _
            show frame (gg j (q (σ, y, w))) = 0
            rw [hval j σ hσ y hy.1 w hw hy.2 hf, hframe _ _ (c₀.map_target hw), hv0]
            exact map_zero (mfderiv 𝓘(ℝ, V) 𝓘(ℝ, V) c₀ (c₀.symm w))
          simp only [Φ, if_pos hpU, hz, map_zero, Finset.sum_const_zero]
        · exact if_neg hpU
      exact (hsmooth.contDiffAt (hO1o.mem_nhds h0)).congr_of_eventuallyEq hev
  · intro σ hσ y hy w hw e ht
    have hx : c₀.symm w ∈ c₀.source := c₀.map_target hw
    unfold NodalPerturbation.pullback
    dsimp only
    split
    · rename_i hsm
      have hf := hfib σ hσ y hy hsm
      set v' := (G.norm s).dν (κ y) (mfderiv 𝓘(ℝ, P) 𝓘(ℝ, ℂ) κ y e0) with hv'
      have hlin : ∀ e : E, L.value e ⟨(_, ν' (κ y)), hf⟩ (c₀.symm w) v' =
          ∑ j, b.repr e j • L.value (b j) ⟨(_, ν' (κ y)), hf⟩ (c₀.symm w) v' := by
        intro e
        let ev : E →ₗ[ℝ] V :=
          { toFun := fun e => L.value e ⟨(_, ν' (κ y)), hf⟩ (c₀.symm w) v'
            map_add' := fun a a' => by
              show L.value (a + a') ⟨(_, ν' (κ y)), hf⟩ (c₀.symm w) v' =
                L.value a ⟨(_, ν' (κ y)), hf⟩ (c₀.symm w) v' +
                  L.value a' ⟨(_, ν' (κ y)), hf⟩ (c₀.symm w) v'
              rw [show L.value (a + a') = L.value a + L.value a' from map_add L.value a a']
              rfl
            map_smul' := fun t a => by
              show L.value (t • a) ⟨(_, ν' (κ y)), hf⟩ (c₀.symm w) v' =
                t • L.value a ⟨(_, ν' (κ y)), hf⟩ (c₀.symm w) v'
              rw [show L.value (t • a) = t • L.value a from _root_.map_smul L.value t a]
              rfl }
        have h1 : ev e = ∑ j, b.repr e j • ev (b j) := by
          conv_lhs => rw [← b.sum_repr e]
          rw [map_sum]
          exact Finset.sum_congr rfl fun j _ => _root_.map_smul ev _ _
        exact h1
      show (mfderiv 𝓘(ℝ, V) 𝓘(ℝ, V) c₀ (c₀.symm w)
        (L.value e ⟨(_, ν' (κ y)), hf⟩ (c₀.symm w) v') : V) = Φ (σ, y, w) e
      by_cases hpU : ν' (κ y) ∈ U
      · have h0 : L.value e ⟨(_, ν' (κ y)), hf⟩ (c₀.symm w) = 0 := hUz e _ hpU _
        rw [h0]
        show _ = (if ν' (κ y) ∈ U then (0 : E →L[ℝ] V) else _) e
        rw [if_pos hpU]
        exact map_zero (mfderiv 𝓘(ℝ, V) 𝓘(ℝ, V) c₀ (c₀.symm w))
      · show _ = (if ν' (κ y) ∈ U then (0 : E →L[ℝ] V) else _) e
        rw [if_neg hpU, hsum, hlin e]
        have h1 := map_sum (mfderiv 𝓘(ℝ, V) 𝓘(ℝ, V) c₀ (c₀.symm w))
          (fun j => b.repr e j • L.value (b j) ⟨(_, ν' (κ y)), hf⟩ (c₀.symm w) v') Finset.univ
        refine h1.trans (Finset.sum_congr rfl fun j _ => ?_)
        refine (_root_.map_smul (mfderiv 𝓘(ℝ, V) 𝓘(ℝ, V) c₀ (c₀.symm w)) _ _).trans ?_
        congr 1
        show _ = frame (gg j (q (σ, y, w)))
        rw [hval j σ hσ y hy w hw hsm hf, hframe _ _ hx]
    · rename_i hsm
      have hpU : ν' (κ y) ∈ U := hUc hsm
      show _ = (if ν' (κ y) ∈ U then (0 : E →L[ℝ] V) else _) e
      rw [if_pos hpU]
      exact map_zero (mfderiv 𝓘(ℝ, V) 𝓘(ℝ, V) c₀ (c₀.symm w))

/-- Chain rule for the representation along a path. -/
lemma hasDerivAt_rep {Q : Type*} [NormedAddCommGroup Q] [NormedSpace ℝ Q]
    (Φ : Q → (E →L[ℝ] V)) (O : Set Q) (hO : IsOpen O) (hΦ : ContDiffOn ℝ ∞ Φ O)
    (p : ℝ → Q) (e : ℝ → E) (p' : Q) (e' : E) (hp : HasDerivAt p p' 0) (he : HasDerivAt e e' 0)
    (h0 : p 0 ∈ O) :
    HasDerivAt (fun t => Φ (p t) (e t)) (fderiv ℝ Φ (p 0) p' (e 0) + Φ (p 0) e') 0 := by
  have h1 : HasFDerivAt Φ (fderiv ℝ Φ (p 0)) (p 0) :=
    ((hΦ.contDiffAt (hO.mem_nhds h0)).differentiableAt (by simp)).hasFDerivAt
  exact (h1.comp_hasDerivAt (0 : ℝ) hp).clm_apply he

end ImplicitAtlas.Impl.Full.GW.AtlasRegularity.GeometricFamily.Fredholm.Stabilization.LambdaDeriv
