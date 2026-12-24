import ImplicitAtlas.Specs.Full.EL.EndSpectrum

/-! Bijectivity of the linearized Hamiltonian flow of a framed periodic orbit
(Pardon C.11, preliminary to Proposition C.11.1).

The derivative of the time-`s` flow map at the initial point, read in a chart,
solves a linear ordinary differential equation.  Its vanishing is therefore a
locally constant property of `s`; at `s = 0` the flow map is the identity. -/

noncomputable section

namespace ImplicitAtlas.Impl.Full.XP.TerminalAnalysis.RecoveredFredholm.Asymptotic.Transport

open ImplicitAtlas.Full.AN Set Filter
open ImplicitAtlas.Full.EL (OrbitFrame)
open scoped ContDiff Manifold Topology RealInnerProductSpace

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] {F : Type} [TopologicalSpace F]
  {I : ModelWithCorners ℝ E F} {M : Type} [TopologicalSpace M] [ChartedSpace F M]

section Field

variable [I.Boundaryless] [IsManifold I ∞ M] [FiniteDimensional ℝ E]
  (σ : SymplecticStructure I M) (H : ℝ → M → ℝ) (p : M)

/-- The two-form of the chart at `p`, as a bilinear map. -/
def formLin (z : E) : E →ₗ[ℝ] E →ₗ[ℝ] ℝ :=
  LinearMap.mk₂ ℝ (chartTwoForm I M σ.omega p z)
    (fun u u' w => by
      simp only [chartTwoForm]
      erw [map_add, map_add, LinearMap.add_apply])
    (fun c u w => by
      simp only [chartTwoForm]
      erw [map_smul, map_smul, LinearMap.smul_apply])
    (fun u w w' => by
      simp only [chartTwoForm]
      erw [map_add, map_add])
    (fun c u w => by
      simp only [chartTwoForm]
      erw [map_smul, map_smul])

/-- The two-form of the chart at `p`, as a continuous bilinear map. -/
def formCLM (z : E) : E →L[ℝ] E →L[ℝ] ℝ :=
  LinearMap.toContinuousLinearMap
    ((LinearMap.toContinuousLinearMap : (E →ₗ[ℝ] ℝ) ≃ₗ[ℝ] (E →L[ℝ] ℝ)).toLinearMap ∘ₗ
      formLin σ p z)

theorem formCLM_apply (z u w : E) :
    formCLM σ p z u w = chartTwoForm I M σ.omega p z u w := rfl

theorem contDiffOn_formCLM : ContDiffOn ℝ ∞ (formCLM σ p) (extChartAt I p).target :=
  contDiffOn_clm_apply.2 fun u => contDiffOn_clm_apply.2 fun w => σ.smooth p u w

/-- The Hamiltonian vector field read in the chart at `p`. -/
def fieldCoord (s : ℝ) (z : E) : E :=
  (formCLM σ p z).inverse (fderiv ℝ (fun z' => H s ((extChartAt I p).symm z')) z)

theorem mdifferentiableAt_chart {q : M} (hq : q ∈ (extChartAt I p).source) :
    MDifferentiableAt I 𝓘(ℝ, E) (extChartAt I p) q := by
  have h : q ∈ (chartAt F p).source := by rwa [extChartAt_source] at hq
  exact ((contMDiffOn_extChartAt (I := I) (n := ∞) (x := p)).contMDiffAt
    ((chartAt F p).open_source.mem_nhds h)).mdifferentiableAt (by norm_num)

theorem contMDiffAt_chart_symm {z : E} (hz : z ∈ (extChartAt I p).target) :
    ContMDiffAt 𝓘(ℝ, E) I ∞ (extChartAt I p).symm z :=
  (contMDiffOn_extChartAt_symm (I := I) (n := ∞) p).contMDiffAt
    ((isOpen_extChartAt_target p).mem_nhds hz)

/-- The inverse chart derivative is a left inverse of the chart derivative. -/
theorem dsymm_dchart {z : E} (hz : z ∈ (extChartAt I p).target) (X : E) :
    (mfderiv 𝓘(ℝ, E) I (extChartAt I p).symm z
      (mfderiv I 𝓘(ℝ, E) (extChartAt I p) ((extChartAt I p).symm z) X) : E) = X := by
  set e := extChartAt I p with he
  have hq : e.symm z ∈ e.source := e.map_target hz
  have hez : e (e.symm z) = z := e.right_inv hz
  have h1 : MDifferentiableAt I 𝓘(ℝ, E) e (e.symm z) := mdifferentiableAt_chart p hq
  have h2 : MDifferentiableAt 𝓘(ℝ, E) I e.symm (e (e.symm z)) := by
    rw [hez]
    exact (contMDiffAt_chart_symm p hz).mdifferentiableAt (by norm_num)
  have hid : (e.symm ∘ e) =ᶠ[𝓝 (e.symm z)] id := by
    filter_upwards [(isOpen_extChartAt_source p).mem_nhds hq] with x hx
    exact e.left_inv hx
  have h3 := mfderiv_comp (e.symm z) h2 h1
  rw [hid.mfderiv_eq, mfderiv_id] at h3
  have h4 := DFunLike.congr_fun h3 X
  have h5 : ∀ (a : E), a = z → ∀ Y : E,
      (mfderiv 𝓘(ℝ, E) I e.symm a Y : E) = mfderiv 𝓘(ℝ, E) I e.symm z Y := by
    rintro a rfl Y
    rfl
  exact (h5 _ hez _).symm.trans h4.symm

/-- The chart derivative is a left inverse of the inverse chart derivative. -/
theorem dchart_dsymm {z : E} (hz : z ∈ (extChartAt I p).target) (u : E) :
    (mfderiv I 𝓘(ℝ, E) (extChartAt I p) ((extChartAt I p).symm z)
      (mfderiv 𝓘(ℝ, E) I (extChartAt I p).symm z u) : E) = u := by
  set e := extChartAt I p with he
  have hq : e.symm z ∈ e.source := e.map_target hz
  have h1 : MDifferentiableAt I 𝓘(ℝ, E) e (e.symm z) := mdifferentiableAt_chart p hq
  have h2 : MDifferentiableAt 𝓘(ℝ, E) I e.symm z :=
    (contMDiffAt_chart_symm p hz).mdifferentiableAt (by norm_num)
  have hid : (e ∘ e.symm) =ᶠ[𝓝 z] id := by
    filter_upwards [(isOpen_extChartAt_target p).mem_nhds hz] with x hx
    exact e.right_inv hx
  have h3 := mfderiv_comp z h1 h2
  rw [hid.mfderiv_eq, mfderiv_id] at h3
  exact (DFunLike.congr_fun h3 u).symm

theorem formCLM_eq {z : E} (hz : z ∈ (extChartAt I p).target) (u w : E) :
    formCLM σ p z u w = σ.omega ((extChartAt I p).symm z)
      (mfderiv 𝓘(ℝ, E) I (extChartAt I p).symm z u)
      (mfderiv 𝓘(ℝ, E) I (extChartAt I p).symm z w) := by
  rw [formCLM_apply]
  unfold chartTwoForm
  dsimp only
  rw [mfderivWithin_of_isOpen (isOpen_extChartAt_target p) hz]

theorem exists_formEquiv {z : E} (hz : z ∈ (extChartAt I p).target) :
    ∃ φ : E ≃L[ℝ] (E →L[ℝ] ℝ), (φ : E →L[ℝ] (E →L[ℝ] ℝ)) = formCLM σ p z := by
  have hinj : Function.Injective (formCLM σ p z).toLinearMap := by
    rw [injective_iff_map_eq_zero]
    intro u hu
    have h : (mfderiv 𝓘(ℝ, E) I (extChartAt I p).symm z u : E) = 0 := by
      apply σ.nondegenerate ((extChartAt I p).symm z)
      intro Y
      have h0 := DFunLike.congr_fun (show formCLM σ p z u = 0 from hu)
        (mfderiv I 𝓘(ℝ, E) (extChartAt I p) ((extChartAt I p).symm z) Y)
      rw [formCLM_eq σ p hz] at h0
      have h1 := dsymm_dchart (I := I) p hz Y
      erw [h1] at h0
      exact h0
    have h2 := dchart_dsymm (I := I) p hz u
    erw [h, map_zero] at h2
    exact h2.symm
  have hdim : Module.finrank ℝ E = Module.finrank ℝ (E →L[ℝ] ℝ) := by
    rw [← (LinearMap.toContinuousLinearMap : (E →ₗ[ℝ] ℝ) ≃ₗ[ℝ] (E →L[ℝ] ℝ)).finrank_eq]
    exact Subspace.dual_finrank_eq.symm
  have hsurj := (LinearMap.injective_iff_surjective_of_finrank_eq_finrank hdim).1 hinj
  refine ⟨(LinearEquiv.ofBijective (formCLM σ p z).toLinearMap
    ⟨hinj, hsurj⟩).toContinuousLinearEquiv, ?_⟩
  apply ContinuousLinearMap.ext
  intro u
  rfl

theorem fieldCoord_eq (hH : ∀ s, ContMDiff I 𝓘(ℝ, ℝ) ∞ (H s)) (s : ℝ) {q : M}
    (hq : q ∈ (extChartAt I p).source) :
    fieldCoord σ H p s (extChartAt I p q) =
      mfderiv I 𝓘(ℝ, E) (extChartAt I p) q (hamiltonianField σ (H s) q) := by
  set e := extChartAt I p with he
  set z := e q with hzdef
  have hz : z ∈ e.target := e.map_source hq
  have key : formCLM σ p z
      (mfderiv I 𝓘(ℝ, E) e (e.symm z) (hamiltonianField σ (H s) (e.symm z))) =
      fderiv ℝ (fun z' => H s (e.symm z')) z := by
    apply ContinuousLinearMap.ext
    intro w
    rw [formCLM_eq σ p hz]
    have h1 := dsymm_dchart (I := I) p hz (hamiltonianField σ (H s) (e.symm z))
    erw [h1, hamiltonianField_spec]
    have h2 : MDifferentiableAt I 𝓘(ℝ, ℝ) (H s) (e.symm z) :=
      (hH s).mdifferentiableAt (by norm_num)
    have h3 : MDifferentiableAt 𝓘(ℝ, E) I e.symm z :=
      (contMDiffAt_chart_symm p hz).mdifferentiableAt (by norm_num)
    have h4 := mfderiv_comp z h2 h3
    rw [mfderiv_eq_fderiv] at h4
    exact (DFunLike.congr_fun h4 w).symm
  obtain ⟨φ, hφ⟩ := exists_formEquiv σ p hz
  have h6 : fieldCoord σ H p s z =
      mfderiv I 𝓘(ℝ, E) e (e.symm z) (hamiltonianField σ (H s) (e.symm z)) := by
    unfold fieldCoord
    rw [← he, ← key, ← hφ, ContinuousLinearMap.inverse_equiv]
    exact φ.symm_apply_apply _
  rw [h6]
  exact congrArg (fun a : M =>
    (show E from mfderiv I 𝓘(ℝ, E) e a (hamiltonianField σ (H s) a))) (e.left_inv hq)

theorem contDiffAt_fieldCoord
    (hH : ContMDiff (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℝ) ∞ (Function.uncurry H)) (s : ℝ) {z : E}
    (hz : z ∈ (extChartAt I p).target) :
    ContDiffAt ℝ ∞ (fun y : ℝ × E => fieldCoord σ H p y.1 y.2) (s, z) := by
  have hcomp : ContMDiffOn (𝓘(ℝ, ℝ).prod 𝓘(ℝ, E)) 𝓘(ℝ, ℝ) ∞
      (fun y : ℝ × E => H y.1 ((extChartAt I p).symm y.2))
      (univ ×ˢ (extChartAt I p).target) := by
    have h1 : ContMDiffOn (𝓘(ℝ, ℝ).prod 𝓘(ℝ, E)) (𝓘(ℝ, ℝ).prod I) ∞
        (fun y : ℝ × E => (y.1, (extChartAt I p).symm y.2))
        (univ ×ˢ (extChartAt I p).target) :=
      contMDiffOn_fst.prod_mk ((contMDiffOn_extChartAt_symm (I := I) (n := ∞) p).comp
        contMDiffOn_snd fun y hy => hy.2)
    exact hH.comp_contMDiffOn h1
  rw [← modelWithCornersSelf_prod, chartedSpaceSelf_prod] at hcomp
  have hh : ContDiffAt ℝ ∞ (fun y : ℝ × E => H y.1 ((extChartAt I p).symm y.2)) (s, z) :=
    hcomp.contDiffOn.contDiffAt
      ((isOpen_univ.prod (isOpen_extChartAt_target p)).mem_nhds ⟨mem_univ _, hz⟩)
  have hf : ContDiffAt ℝ ∞ (Function.uncurry fun (a : ℝ × E) (z' : E) =>
      H a.1 ((extChartAt I p).symm z')) ((s, z), z) := by
    have h2 : ContDiffAt ℝ ∞ (fun b : (ℝ × E) × E => (b.1.1, b.2)) ((s, z), z) :=
      (contDiffAt_fst.comp _ contDiffAt_fst).prod contDiffAt_snd
    exact ContDiffAt.comp (f := fun b : (ℝ × E) × E => (b.1.1, b.2)) ((s, z), z) hh h2
  have hd : ContDiffAt ℝ ∞
      (fun a : ℝ × E => fderiv ℝ (fun z' => H a.1 ((extChartAt I p).symm z')) a.2) (s, z) :=
    ContDiffAt.fderiv (n := ∞) hf contDiffAt_snd (by simp)
  obtain ⟨φ, hφ⟩ := exists_formEquiv σ p hz
  have hA : ContDiffAt ℝ ∞ (fun a : ℝ × E => formCLM σ p a.2) (s, z) :=
    ContDiffAt.comp (f := Prod.snd) (s, z)
      ((contDiffOn_formCLM σ p).contDiffAt ((isOpen_extChartAt_target p).mem_nhds hz))
      contDiffAt_snd
  have hinv : ContDiffAt ℝ ∞ (ContinuousLinearMap.inverse (R := ℝ) (M := E)
      (M₂ := E →L[ℝ] ℝ)) (formCLM σ p z) := by
    rw [← hφ]
    exact contDiffAt_map_inverse φ
  exact (ContDiffAt.comp (f := fun a : ℝ × E => formCLM σ p a.2) (s, z) hinv hA).clm_apply hd

end Field

/-- Injectivity of the derivative of the time-`t` flow map at the initial point. -/
theorem flow_mfderiv_injective [I.Boundaryless] [IsManifold I ∞ M] [FiniteDimensional ℝ E]
    {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    {σ : SymplecticStructure I M} {J : AlmostComplexStructure I M} {H : ℝ → M → ℝ}
    {γ : ℝ → M} (G : OrbitFrame σ J H γ V) (t : ℝ) (v : E)
    (hv : (mfderiv I I (G.flow t) (γ 0) v : E) = 0) : v = 0 := by
  set x0 := γ 0 with hx0
  set e0 := extChartAt I x0 with he0
  set y0 := e0 x0 with hy0
  have hy0t : y0 ∈ e0.target := mem_extChartAt_target x0
  have hψ0 : e0.symm y0 = x0 := e0.left_inv (mem_extChartAt_source x0)
  have hHs : ∀ s, ContMDiff I 𝓘(ℝ, ℝ) ∞ (H s) := fun s =>
    G.hSmooth.comp ((contMDiff_const (c := s)).prod_mk contMDiff_id)
  -- smoothness of the flow
  have hflow : ∀ a : ℝ × M, a ∈ G.region →
      ContMDiffAt (𝓘(ℝ, ℝ).prod I) I ∞ (Function.uncurry G.flow) a := fun a ha =>
    G.smooth.contMDiffAt (G.opened.mem_nhds ha)
  have hflowx : ∀ s : ℝ, ∀ x, (s, x) ∈ G.region → ContMDiffAt I I ∞ (G.flow s) x := by
    intro s x hx
    exact ContMDiffAt.comp (f := fun x' => (s, x')) x (hflow _ hx)
      (contMDiffAt_const.prod_mk contMDiffAt_id)
  -- the flow read in a chart at `p`
  have hU : ∀ p : M, IsOpen {a : ℝ × E | a.2 ∈ e0.target ∧ (a.1, e0.symm a.2) ∈ G.region ∧
      G.flow a.1 (e0.symm a.2) ∈ (extChartAt I p).source} := by
    intro p
    have h1 : ContinuousOn (fun a : ℝ × E => (a.1, e0.symm a.2)) (univ ×ˢ e0.target) :=
      continuousOn_fst.prod ((continuousOn_extChartAt_symm x0).comp continuousOn_snd
        fun a ha => ha.2)
    have h2 := h1.isOpen_inter_preimage (isOpen_univ.prod (isOpen_extChartAt_target x0)) G.opened
    have h3 : ContinuousOn (fun a : ℝ × E => G.flow a.1 (e0.symm a.2))
        ((univ ×ˢ e0.target) ∩ (fun a : ℝ × E => (a.1, e0.symm a.2)) ⁻¹' G.region) :=
      ContinuousOn.comp (g := Function.uncurry G.flow) (t := G.region) G.smooth.continuousOn
        (h1.mono inter_subset_left) fun a ha => ha.2
    have h4 := h3.isOpen_inter_preimage h2 (isOpen_extChartAt_source (I := I) p)
    have heq : {a : ℝ × E | a.2 ∈ e0.target ∧ (a.1, e0.symm a.2) ∈ G.region ∧
        G.flow a.1 (e0.symm a.2) ∈ (extChartAt I p).source} =
        ((univ ×ˢ e0.target) ∩ (fun a : ℝ × E => (a.1, e0.symm a.2)) ⁻¹' G.region) ∩
          (fun a : ℝ × E => G.flow a.1 (e0.symm a.2)) ⁻¹' (extChartAt I p).source := by
      ext a
      simp only [mem_setOf_eq, mem_inter_iff, mem_prod, mem_univ, true_and, mem_preimage,
        and_assoc]
    rw [heq]
    exact h4
  have hg : ∀ p : M, ∀ a : ℝ × E, a.2 ∈ e0.target → (a.1, e0.symm a.2) ∈ G.region →
      G.flow a.1 (e0.symm a.2) ∈ (extChartAt I p).source →
      ContDiffAt ℝ ∞ (fun b : ℝ × E => extChartAt I p (G.flow b.1 (e0.symm b.2))) a := by
    intro p a ha1 ha2 ha3
    have hm : ContMDiffAt (𝓘(ℝ, ℝ).prod 𝓘(ℝ, E)) (𝓘(ℝ, ℝ).prod I) ∞
        (fun b : ℝ × E => (b.1, e0.symm b.2)) a :=
      contMDiffAt_fst.prod_mk (ContMDiffAt.comp (f := Prod.snd) a
        (contMDiffAt_chart_symm x0 ha1) contMDiffAt_snd)
    have hf : ContMDiffAt (𝓘(ℝ, ℝ).prod 𝓘(ℝ, E)) I ∞
        (fun b : ℝ × E => G.flow b.1 (e0.symm b.2)) a :=
      ContMDiffAt.comp (f := fun b : ℝ × E => (b.1, e0.symm b.2)) a (hflow _ ha2) hm
    have hc : ContMDiffAt I 𝓘(ℝ, E) ∞ (extChartAt I p) (G.flow a.1 (e0.symm a.2)) := by
      have h : G.flow a.1 (e0.symm a.2) ∈ (chartAt F p).source := by
        rwa [extChartAt_source] at ha3
      exact (contMDiffOn_extChartAt (I := I) (n := ∞) (x := p)).contMDiffAt
        ((chartAt F p).open_source.mem_nhds h)
    have hcomp := ContMDiffAt.comp (f := fun b : ℝ × E => G.flow b.1 (e0.symm b.2)) a hc hf
    rw [← modelWithCornersSelf_prod, chartedSpaceSelf_prod] at hcomp
    exact hcomp.contDiffAt
  -- the derivative of the flow map, in the preferred chart at its image
  set P : ℝ → Prop := fun s =>
    fderiv ℝ (fun y => extChartAt I (G.flow s x0) (G.flow s (e0.symm y))) y0 v = 0 with hP
  have hslice : ∀ p : M, ∀ s : ℝ, G.flow s x0 ∈ (extChartAt I p).source →
      DifferentiableAt ℝ (fun y => extChartAt I p (G.flow s (e0.symm y))) y0 := by
    intro p s hs
    have h := hg p (s, y0) hy0t (by rw [hψ0]; exact G.along s) (by rw [hψ0]; exact hs)
    exact (ContDiffAt.comp (f := fun y : E => (s, y)) y0 h
      (contDiffAt_const.prod contDiffAt_id)).differentiableAt (by norm_num)
  -- the property does not depend on the chart at the image
  have hchange : ∀ p q : M, ∀ s : ℝ, G.flow s x0 ∈ (extChartAt I p).source →
      G.flow s x0 ∈ (extChartAt I q).source →
      fderiv ℝ (fun y => extChartAt I p (G.flow s (e0.symm y))) y0 v = 0 →
      fderiv ℝ (fun y => extChartAt I q (G.flow s (e0.symm y))) y0 v = 0 := by
    intro p q s hp hq h0
    set fp := fun y => extChartAt I p (G.flow s (e0.symm y)) with hfp
    set τ := fun z => extChartAt I q ((extChartAt I p).symm z) with hτ
    have hfp0 : fp y0 = extChartAt I p (G.flow s x0) := by simp only [hfp, hψ0]
    have hτd : DifferentiableAt ℝ τ (fp y0) := by
      have hz : extChartAt I p (G.flow s x0) ∈ (extChartAt I p).target :=
        (extChartAt I p).map_source hp
      have hl : (extChartAt I p).symm (extChartAt I p (G.flow s x0)) = G.flow s x0 :=
        (extChartAt I p).left_inv hp
      have h1 := contMDiffAt_chart_symm (I := I) (M := M) p hz
      have h2 : ContMDiffAt I 𝓘(ℝ, E) ∞ (extChartAt I q)
          ((extChartAt I p).symm (extChartAt I p (G.flow s x0))) := by
        rw [hl]
        have h : G.flow s x0 ∈ (chartAt F q).source := by rwa [extChartAt_source] at hq
        exact (contMDiffOn_extChartAt (I := I) (n := ∞) (x := q)).contMDiffAt
          ((chartAt F q).open_source.mem_nhds h)
      rw [hfp0]
      exact (ContMDiffAt.comp (f := (extChartAt I p).symm) _ h2 h1).contDiffAt.differentiableAt
        (by norm_num)
    have hcont : ContinuousAt (fun y => G.flow s (e0.symm y)) y0 := by
      have h1 : ContinuousAt e0.symm y0 := (contMDiffAt_chart_symm x0 hy0t).continuousAt
      have h2 : ContinuousAt (G.flow s) (e0.symm y0) := by
        rw [hψ0]; exact (hflowx s x0 (G.along s)).continuousAt
      exact ContinuousAt.comp (f := e0.symm) h2 h1
    have heq : (fun y => extChartAt I q (G.flow s (e0.symm y))) =ᶠ[𝓝 y0] τ ∘ fp := by
      have hmem : (extChartAt I p).source ∈ 𝓝 (G.flow s (e0.symm y0)) := by
        rw [hψ0]; exact (isOpen_extChartAt_source p).mem_nhds hp
      filter_upwards [hcont.preimage_mem_nhds hmem] with y hy
      simp only [Function.comp_apply, hτ, hfp, (extChartAt I p).left_inv hy]
    rw [heq.fderiv_eq, fderiv_comp y0 hτd (hslice p s hp), ContinuousLinearMap.comp_apply]
    change fderiv ℝ τ (fp y0) (fderiv ℝ fp y0 v) = 0
    rw [h0, map_zero]
  have hloc : ∀ s0 : ℝ, ∀ᶠ s in 𝓝 s0, P s = P s0 := by
    intro s0
    set p := G.flow s0 x0 with hp
    set g := fun b : ℝ × E => extChartAt I p (G.flow b.1 (e0.symm b.2)) with hgdef
    set U := {a : ℝ × E | a.2 ∈ e0.target ∧ (a.1, e0.symm a.2) ∈ G.region ∧
      G.flow a.1 (e0.symm a.2) ∈ (extChartAt I p).source} with hUdef
    have hUo : IsOpen U := hU p
    have h0U : (s0, y0) ∈ U :=
      ⟨hy0t, by rw [hψ0]; exact G.along s0, by rw [hψ0]; exact mem_extChartAt_source p⟩
    have hgU : ∀ a ∈ U, ContDiffAt ℝ ∞ g a := fun a ha => hg p a ha.1 ha.2.1 ha.2.2
    obtain ⟨δ, hδ, hball⟩ := Metric.isOpen_iff.1 hUo _ h0U
    have hmem : ∀ s ∈ Metric.ball s0 δ, (s, y0) ∈ U := by
      intro s hs
      apply hball
      rw [← ball_prod_same]
      exact ⟨hs, Metric.mem_ball_self hδ⟩
    -- the time derivative of the flow in the chart
    have hode : ∀ a ∈ U, fderiv ℝ g a (1, 0) = fieldCoord σ H p a.1 (g a) := by
      rintro ⟨s, y⟩ ha
      obtain ⟨_, ha2, ha3⟩ := ha
      set x := e0.symm y with hx
      set c := fun r => G.flow r x with hc
      have hcd : MDifferentiableAt 𝓘(ℝ, ℝ) I c s :=
        (ContMDiffAt.comp (f := fun r : ℝ => (r, x)) s (hflow _ ha2)
          (contMDiffAt_id.prod_mk contMDiffAt_const)).mdifferentiableAt (by norm_num)
      have hed : MDifferentiableAt I 𝓘(ℝ, E) (extChartAt I p) (c s) :=
        mdifferentiableAt_chart p ha3
      have hcomp := mfderiv_comp s hed hcd
      have hdiff : DifferentiableAt ℝ (extChartAt I p ∘ c) s :=
        (MDifferentiableAt.comp s hed hcd).differentiableAt
      have h1 : HasDerivAt (extChartAt I p ∘ c)
          (fieldCoord σ H p s (extChartAt I p (c s))) s := by
        have h2 := hdiff.hasDerivAt
        have h3 : deriv (extChartAt I p ∘ c) s =
            fieldCoord σ H p s (extChartAt I p (c s)) := by
          rw [fieldCoord_eq σ H p hHs s ha3, ← fderiv_deriv, ← mfderiv_eq_fderiv, hcomp]
          have h4 := G.ode s x ha2
          exact congrArg (mfderiv I 𝓘(ℝ, E) (extChartAt I p) (c s)) h4
        rw [h3] at h2
        exact h2
      have h5 : HasDerivAt (extChartAt I p ∘ c) (fderiv ℝ g (s, y) (1, 0)) s := by
        have h6 := ((hgU (s, y) ⟨‹_›, ha2, ha3⟩).differentiableAt (by norm_num)).hasFDerivAt
        have h7 : HasDerivAt (fun r : ℝ => (r, y)) ((1 : ℝ), (0 : E)) s :=
          (hasDerivAt_id s).prod (hasDerivAt_const s y)
        exact h6.comp_hasDerivAt s h7
      exact h5.unique h1
    -- the linear equation for the spatial derivative
    set W := fun s : ℝ => fderiv ℝ g (s, y0) (0, v) with hW
    set B := fun s : ℝ => fderiv ℝ (fieldCoord σ H p s) (g (s, y0)) with hB
    have htarget : ∀ a ∈ U, g a ∈ (extChartAt I p).target := fun a ha =>
      (extChartAt I p).map_source ha.2.2
    have hW' : ∀ s ∈ Metric.ball s0 δ, HasDerivAt W (B s (W s)) s := by
      intro s hs
      have ha := hmem s hs
      have hga := hgU _ ha
      have hD : HasFDerivAt (fderiv ℝ g) (fderiv ℝ (fderiv ℝ g) (s, y0)) (s, y0) :=
        ((hga.fderiv_right (m := ∞) (by simp)).differentiableAt (by norm_num)).hasFDerivAt
      set D2 := fderiv ℝ (fderiv ℝ g) (s, y0) with hD2
      have hev : ∀ᶠ b in 𝓝 (s, y0), HasFDerivAt g (fderiv ℝ g b) b := by
        filter_upwards [hUo.mem_nhds ha] with b hb
        exact ((hgU b hb).differentiableAt (by norm_num)).hasFDerivAt
      have hsymm : D2 (1, 0) (0, v) = D2 (0, v) (1, 0) :=
        second_derivative_symmetric_of_eventually hev hD _ _
      have h1 : HasDerivAt W (D2 (1, 0) (0, v)) s := by
        have h7 : HasDerivAt (fun r : ℝ => (r, y0)) ((1 : ℝ), (0 : E)) s :=
          (hasDerivAt_id s).prod (hasDerivAt_const s y0)
        have h8 : HasDerivAt (fun r : ℝ => fderiv ℝ g (r, y0)) (D2 (1, 0)) s :=
          hD.comp_hasDerivAt s h7
        have h9 := h8.clm_apply (hasDerivAt_const s ((0 : ℝ), v))
        simpa only [map_zero, add_zero] using h9
      have hL : HasFDerivAt (fun b : ℝ × E => fieldCoord σ H p b.1 b.2)
          (fderiv ℝ (fun b : ℝ × E => fieldCoord σ H p b.1 b.2) (s, g (s, y0)))
          (s, g (s, y0)) :=
        ((contDiffAt_fieldCoord σ H p G.hSmooth s (htarget _ ha)).differentiableAt
          (by norm_num)).hasFDerivAt
      set L := fderiv ℝ (fun b : ℝ × E => fieldCoord σ H p b.1 b.2) (s, g (s, y0)) with hLdef
      have hBL : B s = L.comp (ContinuousLinearMap.inr ℝ ℝ E) := by
        have h := hL.comp (g (s, y0)) (hasFDerivAt_prod_mk_right s (g (s, y0)))
        exact h.fderiv
      have hK : HasFDerivAt (fun b : ℝ × E => fieldCoord σ H p b.1 (g b))
          (L.comp ((ContinuousLinearMap.fst ℝ ℝ E).prod (fderiv ℝ g (s, y0)))) (s, y0) := by
        have hinner : HasFDerivAt (fun b : ℝ × E => (b.1, g b))
            ((ContinuousLinearMap.fst ℝ ℝ E).prod (fderiv ℝ g (s, y0))) (s, y0) :=
          hasFDerivAt_fst.prod (hga.differentiableAt (by norm_num)).hasFDerivAt
        exact HasFDerivAt.comp (f := fun b : ℝ × E => (b.1, g b)) (s, y0) hL hinner
      have hK' : HasFDerivAt (fun b : ℝ × E => fderiv ℝ g b (1, 0))
          (L.comp ((ContinuousLinearMap.fst ℝ ℝ E).prod (fderiv ℝ g (s, y0)))) (s, y0) := by
        refine hK.congr_of_eventuallyEq ?_
        filter_upwards [hUo.mem_nhds ha] with b hb
        exact hode b hb
      have hD' := hD.clm_apply (hasFDerivAt_const ((1 : ℝ), (0 : E)) (s, y0))
      have huniq := DFunLike.congr_fun (hD'.unique hK') ((0 : ℝ), v)
      simp only [ContinuousLinearMap.comp_zero, zero_add, ContinuousLinearMap.flip_apply,
        ContinuousLinearMap.comp_apply, ContinuousLinearMap.prod_apply,
        ContinuousLinearMap.coe_fst'] at huniq
      have hfin : D2 (1, 0) (0, v) = B s (W s) := by
        rw [hsymm, huniq, hBL]
        rfl
      rw [← hfin]
      exact h1
    have hWslice : ∀ s ∈ Metric.ball s0 δ, (P s ↔ W s = 0) := by
      intro s hs
      have ha := hmem s hs
      have hsp : G.flow s x0 ∈ (extChartAt I p).source := by
        have h := ha.2.2
        change G.flow s (e0.symm y0) ∈ (extChartAt I p).source at h
        rwa [hψ0] at h
      have hW2 : W s = fderiv ℝ (fun y => extChartAt I p (G.flow s (e0.symm y))) y0 v := by
        have h1 := ((hgU _ ha).differentiableAt (by norm_num)).hasFDerivAt
        have h2 := h1.comp y0 (hasFDerivAt_prod_mk_right s y0)
        have h3 : fderiv ℝ (fun y => extChartAt I p (G.flow s (e0.symm y))) y0 =
            (fderiv ℝ g (s, y0)).comp (ContinuousLinearMap.inr ℝ ℝ E) := h2.fderiv
        rw [h3]
        rfl
      rw [hW2]
      constructor
      · exact hchange _ p s (mem_extChartAt_source _) hsp
      · exact hchange p _ s hsp (mem_extChartAt_source _)
    -- uniqueness for the linear equation on a smaller interval
    have hsub : Icc (s0 - δ / 2) (s0 + δ / 2) ⊆ Metric.ball s0 δ := by
      intro s hs
      rw [Real.ball_eq_Ioo]
      exact ⟨by linarith [hs.1], by linarith [hs.2]⟩
    have hBcont : ContinuousOn B (Icc (s0 - δ / 2) (s0 + δ / 2)) := by
      intro s hs
      have ha := hmem s (hsub hs)
      have hgs : ContDiffAt ℝ ∞ (fun r : ℝ => g (r, y0)) s :=
        ContDiffAt.comp (f := fun r : ℝ => (r, y0)) s (hgU _ ha)
          (contDiffAt_id.prod contDiffAt_const)
      have hf : ContDiffAt ℝ ∞ (Function.uncurry fun (r : ℝ) (z : E) => fieldCoord σ H p r z)
          (s, g (s, y0)) := contDiffAt_fieldCoord σ H p G.hSmooth s (htarget _ ha)
      have h : ContDiffAt ℝ ∞ B s := ContDiffAt.fderiv (n := ∞) hf hgs (by simp)
      exact h.continuousAt.continuousWithinAt
    obtain ⟨C, hC⟩ := isCompact_Icc.exists_bound_of_continuousOn hBcont
    have hzero : ∀ s1 ∈ Ioo (s0 - δ / 2) (s0 + δ / 2), W s1 = 0 →
        ∀ s ∈ Ioo (s0 - δ / 2) (s0 + δ / 2), W s = 0 := by
      intro s1 hs1 h1 s hs
      have hlip : ∀ r ∈ Ioo (s0 - δ / 2) (s0 + δ / 2),
          LipschitzOnWith C.toNNReal (fun w => B r w) univ := by
        intro r hr
        have hn : ‖B r‖₊ ≤ C.toNNReal := by
          have h := hC r (Ioo_subset_Icc_self hr)
          rw [← norm_toNNReal]
          exact Real.toNNReal_le_toNNReal h
        exact ((B r).lipschitz.weaken hn).lipschitzOnWith
      have hf : ∀ r ∈ Ioo (s0 - δ / 2) (s0 + δ / 2),
          HasDerivAt W ((fun w => B r w) (W r)) r ∧ W r ∈ (univ : Set E) := fun r hr =>
        ⟨hW' r (hsub (Ioo_subset_Icc_self hr)), mem_univ _⟩
      have hz : ∀ r ∈ Ioo (s0 - δ / 2) (s0 + δ / 2),
          HasDerivAt (fun _ : ℝ => (0 : E)) ((fun w => B r w) ((fun _ : ℝ => (0 : E)) r)) r ∧
            (fun _ : ℝ => (0 : E)) r ∈ (univ : Set E) := fun r _ => by
        refine ⟨?_, mem_univ _⟩
        simpa only [map_zero] using hasDerivAt_const r (0 : E)
      exact ODE_solution_unique_of_mem_Ioo (s := fun _ => (univ : Set E)) hlip hs1 hf hz h1 hs
    have hs0 : s0 ∈ Ioo (s0 - δ / 2) (s0 + δ / 2) := ⟨by linarith, by linarith⟩
    filter_upwards [Ioo_mem_nhds hs0.1 hs0.2] with s hs
    apply propext
    rw [hWslice s (hsub (Ioo_subset_Icc_self hs)), hWslice s0 (hsub (Ioo_subset_Icc_self hs0))]
    exact ⟨fun h => hzero s hs h s0 hs0, fun h => hzero s0 hs0 h s hs⟩
  have hconst : IsLocallyConstant P := (IsLocallyConstant.iff_eventually_eq P).2 hloc
  have hPt : P t := by
    have hm : MDifferentiableAt I I (G.flow t) x0 :=
      (hflowx t x0 (G.along t)).mdifferentiableAt (by norm_num)
    have h := hm.mfderiv
    rw [I.range_eq_univ, fderivWithin_univ] at h
    exact (DFunLike.congr_fun h v).symm.trans hv
  have hP0 : P 0 := by
    rw [hconst.apply_eq_of_preconnectedSpace 0 t]
    exact hPt
  change fderiv ℝ (fun y => extChartAt I (G.flow 0 x0) (G.flow 0 (e0.symm y))) y0 v = 0 at hP0
  have hstart : G.flow 0 x0 = x0 := G.start x0 (G.along 0)
  rw [hstart, ← he0] at hP0
  have hid : (fun y => e0 (G.flow 0 (e0.symm y))) =ᶠ[𝓝 y0] id := by
    have h1 : ContinuousAt (fun y => ((0 : ℝ), e0.symm y)) y0 :=
      continuousAt_const.prod (contMDiffAt_chart_symm x0 hy0t).continuousAt
    have h2 : G.region ∈ 𝓝 ((0 : ℝ), e0.symm y0) := by
      rw [hψ0]; exact G.opened.mem_nhds (G.along 0)
    filter_upwards [h1.preimage_mem_nhds h2,
      (isOpen_extChartAt_target x0).mem_nhds hy0t] with y hy hyt
    rw [G.start _ hy]
    exact e0.right_inv hyt
  rw [hid.fderiv_eq, fderiv_id] at hP0
  exact hP0

/-- The framed linearized Hamiltonian flow is bijective at every time. -/
theorem transportBijective {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {F : Type} [TopologicalSpace F] (I : ModelWithCorners ℝ E F) (hI : Set.range I = Set.univ)
    {M : Type} [TopologicalSpace M] [ChartedSpace F M] [T2Space M] [SecondCountableTopology M]
    {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
    {σ : SymplecticStructure I M} {J : AlmostComplexStructure I M} {H : ℝ → M → ℝ}
    {γ : ℝ → M} (G : OrbitFrame σ J H γ V) : ∀ t, Function.Bijective (G.transport t) := by
  intro t
  haveI : I.Boundaryless := ⟨hI⟩
  haveI := σ.manifold
  haveI := σ.finite
  have hinj : Function.Injective (G.transport t) := by
    rw [injective_iff_map_eq_zero]
    intro w hw
    have h1 : (G.frame t).symm (mfderiv I I (G.flow t) (γ 0) (G.frame 0 w)) = 0 := hw
    have h2 := (G.frame t).symm.map_eq_zero_iff.1 h1
    have h3 := flow_mfderiv_injective G t (G.frame 0 w) h2
    exact (G.frame 0).map_eq_zero_iff.1 h3
  exact ⟨hinj, (LinearMap.injective_iff_surjective
    (f := (G.transport t).toLinearMap)).1 hinj⟩

end ImplicitAtlas.Impl.Full.XP.TerminalAnalysis.RecoveredFredholm.Asymptotic.Transport
