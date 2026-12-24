import ImplicitAtlas.Impl.Full.XP.TerminalAnalysis.RecoveredFredholm.Asymptotic.Spectral.Geometry.Basic

/-!
The linearized Hamiltonian flow preserves the symplectic form (Pardon, C.11.1, p. 188):
the connection `L_{X_H}` induced by the Hamiltonian flow is symplectic.  The computation is done
in charts: with `Ω` the chart form and `Z` the chart Hamiltonian field, the derivative of
`Ω (A u) (A v)` along the flow is `dΩ (Z, A u, A v)` plus the antisymmetrised Hessian of the
chart Hamiltonian, and both vanish.
-/

noncomputable section

namespace ImplicitAtlas.Impl.Full.XP.TerminalAnalysis.RecoveredFredholm.Asymptotic.Spectral

open ImplicitAtlas.Full.AN Set Filter
open ImplicitAtlas.Full.EL (OrbitFrame)
open ImplicitAtlas.Impl.Full.XP.TerminalAnalysis.RecoveredFredholm.Asymptotic.Transport
  (formCLM formCLM_apply formCLM_eq contDiffOn_formCLM fieldCoord exists_formEquiv fieldCoord_eq
    contDiffAt_fieldCoord mdifferentiableAt_chart contMDiffAt_chart_symm dsymm_dchart)
open scoped ContDiff Manifold Topology RealInnerProductSpace

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] {F : Type} [TopologicalSpace F]
  {I : ModelWithCorners ℝ E F} {M : Type} [TopologicalSpace M] [ChartedSpace F M]

/-- The symplectic form at equal base points. -/
theorem omega_point (σ : SymplecticStructure I M) {a q : M} (h : a = q) (X Y : E) :
    σ.omega a X Y = σ.omega q X Y := by
  subst h
  rfl

section Chart

variable [I.Boundaryless] [IsManifold I ∞ M] [FiniteDimensional ℝ E]
  (σ : SymplecticStructure I M) (p : M)

theorem hasFDerivAt_formCLM {z : E} (hz : z ∈ (extChartAt I p).target) :
    HasFDerivAt (formCLM σ p) (fderiv ℝ (formCLM σ p) z) z :=
  (((contDiffOn_formCLM σ p).contDiffAt
    ((isOpen_extChartAt_target p).mem_nhds hz)).differentiableAt (by norm_num)).hasFDerivAt

theorem fderiv_form_apply {z : E} (hz : z ∈ (extChartAt I p).target) (a b m : E) :
    fderiv ℝ (fun y => formCLM σ p y a b) z m = fderiv ℝ (formCLM σ p) z m a b := by
  have h := ((hasFDerivAt_formCLM σ p hz).clm_apply (hasFDerivAt_const a z)).clm_apply
    (hasFDerivAt_const b z)
  rw [h.fderiv]
  simp only [ContinuousLinearMap.comp_zero, zero_add, ContinuousLinearMap.flip_apply]

theorem fderiv_form_skew {z : E} (hz : z ∈ (extChartAt I p).target) (a b m : E) :
    fderiv ℝ (formCLM σ p) z m a b = -fderiv ℝ (formCLM σ p) z m b a := by
  have h : (fun y => formCLM σ p y a b) = fun y => -formCLM σ p y b a := by
    funext y
    simp only [formCLM_apply, chartTwoForm]
    exact σ.skew _ _ _
  rw [← fderiv_form_apply σ p hz a b m, ← fderiv_form_apply σ p hz b a m, h, fderiv_neg]
  rfl

/-- `dω = 0` read in the chart. -/
theorem form_closed {z : E} (hz : z ∈ (extChartAt I p).target) (a b c : E) :
    fderiv ℝ (formCLM σ p) z a b c + fderiv ℝ (formCLM σ p) z b c a +
      fderiv ℝ (formCLM σ p) z c a b = 0 := by
  have h := σ.closed p z hz a b c
  unfold ImplicitAtlas.Full.AN.extDeriv at h
  simp only [fderivWithin_of_isOpen (isOpen_extChartAt_target p) hz] at h
  rw [← fderiv_form_apply σ p hz b c a, ← fderiv_form_apply σ p hz c a b,
    ← fderiv_form_apply σ p hz a b c]
  exact h

variable (H : ℝ → M → ℝ)

theorem contDiffOn_coordH (hH : ∀ s, ContMDiff I 𝓘(ℝ, ℝ) ∞ (H s)) (s : ℝ) :
    ContDiffOn ℝ ∞ (fun z => H s ((extChartAt I p).symm z)) (extChartAt I p).target :=
  contMDiffOn_iff_contDiffOn.1 ((hH s).comp_contMDiffOn (contMDiffOn_extChartAt_symm p))

theorem form_field {z : E} (hz : z ∈ (extChartAt I p).target) (s : ℝ) :
    formCLM σ p z (fieldCoord σ H p s z) =
      fderiv ℝ (fun y => H s ((extChartAt I p).symm y)) z := by
  obtain ⟨φ, hφ⟩ := exists_formEquiv σ p hz
  unfold fieldCoord
  rw [← hφ, ContinuousLinearMap.inverse_equiv]
  exact φ.apply_symm_apply _

theorem form_fderiv_field
    (hH : ContMDiff (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℝ) ∞ (Function.uncurry H)) {z : E}
    (hz : z ∈ (extChartAt I p).target) (s : ℝ) (m k : E) :
    formCLM σ p z (fderiv ℝ (fieldCoord σ H p s) z m) k +
      fderiv ℝ (formCLM σ p) z m (fieldCoord σ H p s z) k =
      fderiv ℝ (fderiv ℝ (fun y => H s ((extChartAt I p).symm y))) z m k := by
  have hZ : HasFDerivAt (fieldCoord σ H p s) (fderiv ℝ (fieldCoord σ H p s) z) z := by
    have h : ContDiffAt ℝ ∞ (fun y : E => fieldCoord σ H p s y) z :=
      ContDiffAt.comp (f := fun y : E => (s, y)) z (contDiffAt_fieldCoord σ H p hH s hz)
        (contDiffAt_const.prod contDiffAt_id)
    exact (h.differentiableAt (by norm_num)).hasFDerivAt
  have h1 := (hasFDerivAt_formCLM σ p hz).clm_apply hZ
  have h2 : HasFDerivAt (fderiv ℝ (fun y => H s ((extChartAt I p).symm y)))
      ((formCLM σ p z).comp (fderiv ℝ (fieldCoord σ H p s) z) +
        (fderiv ℝ (formCLM σ p) z).flip (fieldCoord σ H p s z)) z := by
    refine h1.congr_of_eventuallyEq ?_
    filter_upwards [(isOpen_extChartAt_target p).mem_nhds hz] with y hy
    exact (form_field σ p H hy s).symm
  rw [h2.fderiv]
  rfl

theorem coordH_symm (hH : ∀ s, ContMDiff I 𝓘(ℝ, ℝ) ∞ (H s)) {z : E}
    (hz : z ∈ (extChartAt I p).target) (s : ℝ) (m k : E) :
    fderiv ℝ (fderiv ℝ (fun y => H s ((extChartAt I p).symm y))) z m k =
      fderiv ℝ (fderiv ℝ (fun y => H s ((extChartAt I p).symm y))) z k m := by
  have hc := contDiffOn_coordH p H hH s
  have hO := isOpen_extChartAt_target (I := I) p
  have hev : ∀ᶠ y in 𝓝 z, HasFDerivAt (fun y => H s ((extChartAt I p).symm y))
      (fderiv ℝ (fun y => H s ((extChartAt I p).symm y)) y) y := by
    filter_upwards [hO.mem_nhds hz] with y hy
    exact ((hc.contDiffAt (hO.mem_nhds hy)).differentiableAt (by norm_num)).hasFDerivAt
  have hD := (((hc.contDiffAt (hO.mem_nhds hz)).fderiv_right (m := ∞)
    (by simp)).differentiableAt (by norm_num)).hasFDerivAt
  exact second_derivative_symmetric_of_eventually hev hD m k

/-- The Lie derivative of the chart form along the chart Hamiltonian field vanishes. -/
theorem form_lie (hH : ContMDiff (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℝ) ∞ (Function.uncurry H)) {z : E}
    (hz : z ∈ (extChartAt I p).target) (s : ℝ) (a b : E) :
    fderiv ℝ (formCLM σ p) z (fieldCoord σ H p s z) a b +
      formCLM σ p z (fderiv ℝ (fieldCoord σ H p s) z a) b +
      formCLM σ p z a (fderiv ℝ (fieldCoord σ H p s) z b) = 0 := by
  have hHs : ∀ s, ContMDiff I 𝓘(ℝ, ℝ) ∞ (H s) := fun s =>
    hH.comp ((contMDiff_const (c := s)).prod_mk contMDiff_id)
  have h1 := form_fderiv_field σ p H hH hz s a b
  have h2 := form_fderiv_field σ p H hH hz s b a
  have hs := coordH_symm p H hHs hz s a b
  have hsk : formCLM σ p z a (fderiv ℝ (fieldCoord σ H p s) z b) =
      -formCLM σ p z (fderiv ℝ (fieldCoord σ H p s) z b) a := by
    simp only [formCLM_apply, chartTwoForm]
    exact σ.skew _ _ _
  have hk := fderiv_form_skew σ p hz b (fieldCoord σ H p s z) a
  have hc := form_closed σ p hz (fieldCoord σ H p s z) a b
  linarith

end Chart

/-- The framed linearized Hamiltonian flow preserves the symplectic form. -/
theorem transportSymplectic {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {F : Type} [TopologicalSpace F] (I : ModelWithCorners ℝ E F) (hI : Set.range I = Set.univ)
    {M : Type} [TopologicalSpace M] [ChartedSpace F M] [T2Space M] [SecondCountableTopology M]
    {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
    {σ : SymplecticStructure I M} {J : AlmostComplexStructure I M} {H : ℝ → M → ℝ}
    {γ : ℝ → M} (G : OrbitFrame σ J H γ V) (hb : ∀ t, Function.Bijective (G.transport t)) :
    ∀ t v w, σ.omega (γ t) (G.frame t (G.transport t v)) (G.frame t (G.transport t w)) =
      σ.omega (γ 0) (G.frame 0 v) (G.frame 0 w) := by
  intro t v w
  haveI : I.Boundaryless := ⟨hI⟩
  haveI := σ.manifold
  haveI := σ.finite
  set x0 := γ 0 with hx0
  set e0 := extChartAt I x0 with he0
  set y0 := e0 x0 with hy0
  have hy0t : y0 ∈ e0.target := mem_extChartAt_target x0
  have hψ0 : e0.symm y0 = x0 := e0.left_inv (mem_extChartAt_source x0)
  have hHs : ∀ s, ContMDiff I 𝓘(ℝ, ℝ) ∞ (H s) := fun s =>
    G.hSmooth.comp ((contMDiff_const (c := s)).prod_mk contMDiff_id)
  have hflow : ∀ a : ℝ × M, a ∈ G.region →
      ContMDiffAt (𝓘(ℝ, ℝ).prod I) I ∞ (Function.uncurry G.flow) a := fun a ha =>
    G.smooth.contMDiffAt (G.opened.mem_nhds ha)
  have hflowx : ∀ s : ℝ, ∀ x, (s, x) ∈ G.region → ContMDiffAt I I ∞ (G.flow s) x := by
    intro s x hx
    exact ContMDiffAt.comp (f := fun x' => (s, x')) x (hflow _ hx)
      (contMDiffAt_const.prod_mk contMDiffAt_id)
  set u : E := G.frame 0 v with hu
  set u' : E := G.frame 0 w with hu'
  set f : ℝ → ℝ := fun s =>
    σ.omega (γ s) (G.frame s (G.transport s v)) (G.frame s (G.transport s w)) with hf
  have hf' : ∀ s, HasDerivAt f 0 s := by
    intro s
    set p := G.flow s x0 with hp
    set g := fun b : ℝ × E => extChartAt I p (G.flow b.1 (e0.symm b.2)) with hgdef
    set U := {a : ℝ × E | a.2 ∈ e0.target ∧ (a.1, e0.symm a.2) ∈ G.region ∧
      G.flow a.1 (e0.symm a.2) ∈ (extChartAt I p).source} with hUdef
    have hUo : IsOpen U := by
      have h1 : ContinuousOn (fun a : ℝ × E => (a.1, e0.symm a.2)) (univ ×ˢ e0.target) :=
        continuousOn_fst.prod ((continuousOn_extChartAt_symm x0).comp continuousOn_snd
          fun a ha => ha.2)
      have h2 := h1.isOpen_inter_preimage (isOpen_univ.prod (isOpen_extChartAt_target x0))
        G.opened
      have h3 : ContinuousOn (fun a : ℝ × E => G.flow a.1 (e0.symm a.2))
          ((univ ×ˢ e0.target) ∩ (fun a : ℝ × E => (a.1, e0.symm a.2)) ⁻¹' G.region) :=
        ContinuousOn.comp (g := Function.uncurry G.flow) (t := G.region) G.smooth.continuousOn
          (h1.mono inter_subset_left) fun a ha => ha.2
      have h4 := h3.isOpen_inter_preimage h2 (isOpen_extChartAt_source (I := I) p)
      have heq : U =
          ((univ ×ˢ e0.target) ∩ (fun a : ℝ × E => (a.1, e0.symm a.2)) ⁻¹' G.region) ∩
            (fun a : ℝ × E => G.flow a.1 (e0.symm a.2)) ⁻¹' (extChartAt I p).source := by
        ext a
        simp only [hUdef, mem_setOf_eq, mem_inter_iff, mem_prod, mem_univ, true_and,
          mem_preimage, and_assoc]
      rw [heq]
      exact h4
    have hgU : ∀ a ∈ U, ContDiffAt ℝ ∞ g a := by
      intro a ha
      obtain ⟨ha1, ha2, ha3⟩ := ha
      have hm : ContMDiffAt (𝓘(ℝ, ℝ).prod 𝓘(ℝ, E)) (𝓘(ℝ, ℝ).prod I) ∞
          (fun b : ℝ × E => (b.1, e0.symm b.2)) a :=
        contMDiffAt_fst.prod_mk (ContMDiffAt.comp (f := Prod.snd) a
          (contMDiffAt_chart_symm x0 ha1) contMDiffAt_snd)
      have hfa : ContMDiffAt (𝓘(ℝ, ℝ).prod 𝓘(ℝ, E)) I ∞
          (fun b : ℝ × E => G.flow b.1 (e0.symm b.2)) a :=
        ContMDiffAt.comp (f := fun b : ℝ × E => (b.1, e0.symm b.2)) a (hflow _ ha2) hm
      have hc : ContMDiffAt I 𝓘(ℝ, E) ∞ (extChartAt I p) (G.flow a.1 (e0.symm a.2)) := by
        have h : G.flow a.1 (e0.symm a.2) ∈ (chartAt F p).source := by
          rwa [extChartAt_source] at ha3
        exact (contMDiffOn_extChartAt (I := I) (n := ∞) (x := p)).contMDiffAt
          ((chartAt F p).open_source.mem_nhds h)
      have hcomp := ContMDiffAt.comp (f := fun b : ℝ × E => G.flow b.1 (e0.symm b.2)) a hc hfa
      rw [← modelWithCornersSelf_prod, chartedSpaceSelf_prod] at hcomp
      exact hcomp.contDiffAt
    have hode : ∀ a ∈ U, fderiv ℝ g a (1, 0) = fieldCoord σ H p a.1 (g a) := by
      rintro ⟨r, y⟩ ha
      have ha' := ha
      obtain ⟨_, ha2, ha3⟩ := ha
      set x := e0.symm y with hx
      set c := fun q => G.flow q x with hc
      have hcd : MDifferentiableAt 𝓘(ℝ, ℝ) I c r :=
        (ContMDiffAt.comp (f := fun q : ℝ => (q, x)) r (hflow _ ha2)
          (contMDiffAt_id.prod_mk contMDiffAt_const)).mdifferentiableAt (by norm_num)
      have hed : MDifferentiableAt I 𝓘(ℝ, E) (extChartAt I p) (c r) :=
        mdifferentiableAt_chart p ha3
      have hcomp := mfderiv_comp r hed hcd
      have hdiff : DifferentiableAt ℝ (extChartAt I p ∘ c) r :=
        (MDifferentiableAt.comp r hed hcd).differentiableAt
      have h1 : HasDerivAt (extChartAt I p ∘ c)
          (fieldCoord σ H p r (extChartAt I p (c r))) r := by
        have h2 := hdiff.hasDerivAt
        have h3 : deriv (extChartAt I p ∘ c) r =
            fieldCoord σ H p r (extChartAt I p (c r)) := by
          rw [fieldCoord_eq σ H p hHs r ha3, ← fderiv_deriv, ← mfderiv_eq_fderiv, hcomp]
          have h4 := G.ode r x ha2
          exact congrArg (mfderiv I 𝓘(ℝ, E) (extChartAt I p) (c r)) h4
        rw [h3] at h2
        exact h2
      have h5 : HasDerivAt (extChartAt I p ∘ c) (fderiv ℝ g (r, y) (1, 0)) r := by
        have h6 := ((hgU (r, y) ha').differentiableAt (by norm_num)).hasFDerivAt
        have h7 : HasDerivAt (fun q : ℝ => (q, y)) ((1 : ℝ), (0 : E)) r :=
          (hasDerivAt_id r).prod (hasDerivAt_const r y)
        exact h6.comp_hasDerivAt r h7
      exact h5.unique h1
    have ha : (s, y0) ∈ U :=
      ⟨hy0t, by rw [hψ0]; exact G.along s, by rw [hψ0]; exact mem_extChartAt_source p⟩
    have hga := hgU _ ha
    have hzt : g (s, y0) ∈ (extChartAt I p).target := (extChartAt I p).map_source ha.2.2
    have h7 : HasDerivAt (fun r : ℝ => (r, y0)) ((1 : ℝ), (0 : E)) s :=
      (hasDerivAt_id s).prod (hasDerivAt_const s y0)
    have hz : HasDerivAt (fun r : ℝ => g (r, y0)) (fieldCoord σ H p s (g (s, y0))) s := by
      have h6 := (hga.differentiableAt (by norm_num)).hasFDerivAt
      have h8 := h6.comp_hasDerivAt s h7
      change HasDerivAt (fun r : ℝ => g (r, y0)) (fderiv ℝ g (s, y0) (1, 0)) s at h8
      rwa [hode (s, y0) ha] at h8
    set W := fun (a : E) (r : ℝ) => fderiv ℝ g (r, y0) (0, a) with hW
    have hW' : ∀ a : E,
        HasDerivAt (W a) (fderiv ℝ (fieldCoord σ H p s) (g (s, y0)) (W a s)) s := by
      intro a
      have hD : HasFDerivAt (fderiv ℝ g) (fderiv ℝ (fderiv ℝ g) (s, y0)) (s, y0) :=
        ((hga.fderiv_right (m := ∞) (by simp)).differentiableAt (by norm_num)).hasFDerivAt
      set D2 := fderiv ℝ (fderiv ℝ g) (s, y0) with hD2
      have hev : ∀ᶠ b in 𝓝 (s, y0), HasFDerivAt g (fderiv ℝ g b) b := by
        filter_upwards [hUo.mem_nhds ha] with b hb
        exact ((hgU b hb).differentiableAt (by norm_num)).hasFDerivAt
      have hsymm : D2 (1, 0) (0, a) = D2 (0, a) (1, 0) :=
        second_derivative_symmetric_of_eventually hev hD _ _
      have h1 : HasDerivAt (W a) (D2 (1, 0) (0, a)) s := by
        have h8 : HasDerivAt (fun r : ℝ => fderiv ℝ g (r, y0)) (D2 (1, 0)) s :=
          hD.comp_hasDerivAt s h7
        have h9 := h8.clm_apply (hasDerivAt_const s ((0 : ℝ), a))
        simpa only [map_zero, add_zero] using h9
      have hL : HasFDerivAt (fun b : ℝ × E => fieldCoord σ H p b.1 b.2)
          (fderiv ℝ (fun b : ℝ × E => fieldCoord σ H p b.1 b.2) (s, g (s, y0)))
          (s, g (s, y0)) :=
        ((contDiffAt_fieldCoord σ H p G.hSmooth s hzt).differentiableAt
          (by norm_num)).hasFDerivAt
      set L := fderiv ℝ (fun b : ℝ × E => fieldCoord σ H p b.1 b.2) (s, g (s, y0)) with hLdef
      have hBL : fderiv ℝ (fieldCoord σ H p s) (g (s, y0)) =
          L.comp (ContinuousLinearMap.inr ℝ ℝ E) := by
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
      have huniq := DFunLike.congr_fun (hD'.unique hK') ((0 : ℝ), a)
      simp only [ContinuousLinearMap.comp_zero, zero_add, ContinuousLinearMap.flip_apply,
        ContinuousLinearMap.comp_apply, ContinuousLinearMap.prod_apply,
        ContinuousLinearMap.coe_fst'] at huniq
      have hfin : D2 (1, 0) (0, a) = fderiv ℝ (fieldCoord σ H p s) (g (s, y0)) (W a s) := by
        rw [hsymm, huniq, hBL]
        rfl
      rw [← hfin]
      exact h1
    have hΩ : HasDerivAt (fun r => formCLM σ p (g (r, y0)))
        (fderiv ℝ (formCLM σ p) (g (s, y0)) (fieldCoord σ H p s (g (s, y0)))) s := by
      have h8 := HasFDerivAt.comp_hasDerivAt (f := fun r : ℝ => g (r, y0))
        (l := formCLM σ p) s (hasFDerivAt_formCLM σ p hzt) hz
      exact h8
    have hprod := (hΩ.clm_apply (hW' u)).clm_apply (hW' u')
    have hzero : HasDerivAt (fun r => formCLM σ p (g (r, y0)) (W u r) (W u' r)) 0 s := by
      have hl := form_lie σ p H G.hSmooth hzt s (W u s) (W u' s)
      refine hprod.congr_deriv ?_
      simp only [ContinuousLinearMap.add_apply]
      linarith
    refine hzero.congr_of_eventuallyEq ?_
    have hmemU : ∀ᶠ r in 𝓝 s, (r, y0) ∈ U :=
      (continuousAt_id.prod continuousAt_const :
        ContinuousAt (fun r : ℝ => (r, y0)) s).eventually (hUo.mem_nhds ha)
    filter_upwards [hmemU] with r hr
    set q := G.flow r x0 with hq
    have hqs : q ∈ (extChartAt I p).source := by
      have h := hr.2.2
      change G.flow r (e0.symm y0) ∈ (extChartAt I p).source at h
      rwa [hψ0] at h
    have hgr : g (r, y0) = extChartAt I p q := by
      show extChartAt I p (G.flow r (e0.symm y0)) = extChartAt I p q
      rw [hψ0]
    have hzr : g (r, y0) ∈ (extChartAt I p).target := by
      rw [hgr]
      exact (extChartAt I p).map_source hqs
    have hleft : (extChartAt I p).symm (g (r, y0)) = q := by
      rw [hgr]
      exact (extChartAt I p).left_inv hqs
    have hfl : MDifferentiableAt I I (G.flow r) x0 :=
      (hflowx r x0 (G.along r)).mdifferentiableAt (by norm_num)
    have hec : MDifferentiableAt I 𝓘(ℝ, E) (extChartAt I p) (G.flow r x0) :=
      mdifferentiableAt_chart p hqs
    have hcomp := mfderiv_comp x0 hec hfl
    have hm := (hec.comp x0 hfl).mfderiv
    rw [I.range_eq_univ, fderivWithin_univ] at hm
    have hW2 : ∀ a : E, W a r =
        mfderiv I 𝓘(ℝ, E) (extChartAt I p) q (mfderiv I I (G.flow r) x0 a) := by
      intro a
      have hslice : fderiv ℝ (fun y => g (r, y)) y0 =
          (fderiv ℝ g (r, y0)).comp (ContinuousLinearMap.inr ℝ ℝ E) :=
        (((hgU _ hr).differentiableAt (by norm_num)).hasFDerivAt.comp y0
          (hasFDerivAt_prod_mk_right r y0)).fderiv
      calc W a r = fderiv ℝ (fun y => g (r, y)) y0 a := by rw [hslice]; rfl
        _ = mfderiv I 𝓘(ℝ, E) (extChartAt I p ∘ G.flow r) x0 a :=
          (DFunLike.congr_fun hm a).symm
        _ = _ := DFunLike.congr_fun hcomp a
    have hd : ∀ X : E, (mfderiv 𝓘(ℝ, E) I (extChartAt I p).symm (g (r, y0))
        (mfderiv I 𝓘(ℝ, E) (extChartAt I p) q X) : E) = X := by
      intro X
      have h := dsymm_dchart (I := I) p hzr X
      rw [mfderiv_point I p hleft X] at h
      exact h
    have e1 : (G.frame r (G.transport r v) : E) = mfderiv I I (G.flow r) x0 u :=
      (G.frame r).apply_symm_apply _
    have e2 : (G.frame r (G.transport r w) : E) = mfderiv I I (G.flow r) x0 u' :=
      (G.frame r).apply_symm_apply _
    have hqγ : (extChartAt I p).symm (g (r, y0)) = γ r := hleft.trans (G.trajectory r)
    show σ.omega (γ r) (G.frame r (G.transport r v)) (G.frame r (G.transport r w)) =
      formCLM σ p (g (r, y0)) (W u r) (W u' r)
    rw [formCLM_eq σ p hzr, hW2 u, hW2 u']
    erw [hd, hd]
    rw [omega_point σ hqγ]
    exact congrArg₂ (fun X Y : E => σ.omega (γ r) X Y) e1 e2
  have hconst : f t = f 0 :=
    is_const_of_deriv_eq_zero (fun s => (hf' s).differentiableAt) (fun s => (hf' s).deriv) t 0
  have h0 : f 0 = σ.omega x0 (G.frame 0 v) (G.frame 0 w) := by
    have hT : G.transport 0 = ContinuousLinearMap.id ℝ V :=
      (geometryCoefficients I hI G hb).2.2.2
    simp only [hf, hT, ContinuousLinearMap.id_apply]
    rfl
  exact hconst.trans h0

end ImplicitAtlas.Impl.Full.XP.TerminalAnalysis.RecoveredFredholm.Asymptotic.Spectral
