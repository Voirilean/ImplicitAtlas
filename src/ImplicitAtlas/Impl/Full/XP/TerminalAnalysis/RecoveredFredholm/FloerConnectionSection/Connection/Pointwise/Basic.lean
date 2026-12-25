import Mathlib
import ImplicitAtlas.Specs.Full.EL.FloerCovariantDerivative

/-!
Pardon, arXiv:1309.2370, C.13.2 (pp. 192–193).  In every chart of the target the coordinate
almost complex structure squares to `-1`, the coordinate structure and the coordinate Hamiltonian
field are differentiable, and the corrected connection preserves the structure.
-/

noncomputable section

namespace ImplicitAtlas.Impl.Full.XP.TerminalAnalysis.RecoveredFredholm.FloerConnectionSection.Connection

open Set Filter Bundle ImplicitAtlas.Full.AN ImplicitAtlas.Full.EL
open scoped Manifold ContDiff Topology

variable (F : FloerCylinderInput) (a : F.target.M)

private theorem one_le_top : (1 : WithTop ℕ∞) ≤ ∞ := by exact_mod_cast le_top

private theorem top_add_one_le : (∞ : WithTop ℕ∞) + 1 ≤ ∞ := by exact_mod_cast le_top

private theorem target_open : IsOpen (F.localChart a).target := by
  haveI : F.target.I.Boundaryless := ⟨F.target.boundaryless⟩
  exact isOpen_extChartAt_target a

private theorem smooth_symm :
    ContMDiffOn 𝓘(ℝ, F.target.E) F.target.I ∞ (F.localChart a).symm (F.localChart a).target := by
  haveI := F.target.σ.manifold
  exact contMDiffOn_extChartAt_symm a

private theorem smooth_chart :
    ContMDiffOn F.target.I 𝓘(ℝ, F.target.E) ∞ (F.localChart a) (F.localChart a).source := by
  haveI := F.target.σ.manifold
  rw [extChartAt_source]
  exact contMDiffOn_extChartAt

variable {y : F.target.E}

private theorem symm_diff (hy : y ∈ (F.localChart a).target) :
    MDifferentiableAt 𝓘(ℝ, F.target.E) F.target.I (F.localChart a).symm y :=
  ((smooth_symm F a).contMDiffAt ((target_open F a).mem_nhds hy)).mdifferentiableAt one_le_top

private theorem chart_diff (hy : y ∈ (F.localChart a).target) :
    MDifferentiableAt F.target.I 𝓘(ℝ, F.target.E) (F.localChart a) ((F.localChart a).symm y) :=
  ((smooth_chart F a).contMDiffAt ((isOpen_extChartAt_source a).mem_nhds
    ((F.localChart a).map_target hy))).mdifferentiableAt one_le_top

private theorem to_from (hy : y ∈ (F.localChart a).target) (w : F.target.E) :
    F.toCoords a ((F.localChart a).symm y) (F.fromCoords a y w) = w := by
  have h : (F.localChart a) ∘ (F.localChart a).symm =ᶠ[𝓝 y] id := by
    filter_upwards [(target_open F a).mem_nhds hy] with z hz
    exact (F.localChart a).right_inv hz
  have hc := mfderiv_comp y (chart_diff F a hy) (symm_diff F a hy)
  rw [h.mfderiv_eq, mfderiv_id] at hc
  exact (DFunLike.congr_fun hc w).symm

private theorem from_to (hy : y ∈ (F.localChart a).target) (v : F.target.E) :
    F.fromCoords a y (F.toCoords a ((F.localChart a).symm y) v) = v := by
  haveI : FiniteDimensional ℝ F.target.E := F.target.σ.finite
  let A : F.target.E →ₗ[ℝ] F.target.E := (F.toCoords a ((F.localChart a).symm y)).toLinearMap
  let B : F.target.E →ₗ[ℝ] F.target.E := (F.fromCoords a y).toLinearMap
  have h : A.comp B = LinearMap.id := LinearMap.ext fun w => to_from F a hy w
  exact LinearMap.congr_fun (LinearMap.comp_eq_id_comm.1 h) v

private theorem complex_sq (s : ℝ) (hy : y ∈ (F.localChart a).target) (w : F.target.E) :
    F.complexAt s a y (F.complexAt s a y w) = -w := by
  change F.toCoords a ((F.localChart a).symm y)
    ((F.path.J s).endo ((F.localChart a).symm y) (F.fromCoords a y
      (F.toCoords a ((F.localChart a).symm y)
        ((F.path.J s).endo ((F.localChart a).symm y) (F.fromCoords a y w))))) = -w
  have h := from_to F a hy
    ((F.path.J s).endo ((F.localChart a).symm y) (F.fromCoords a y w))
  refine (congrArg (fun u => F.toCoords a ((F.localChart a).symm y)
    ((F.path.J s).endo ((F.localChart a).symm y) u)) h).trans ?_
  rw [(F.path.J s).sq, map_neg, to_from F a hy]

/-- The constant tangent section of the model space. -/
private theorem smooth_const_section (w : F.target.E) :
    ContMDiff 𝓘(ℝ, F.target.E) 𝓘(ℝ, F.target.E).tangent ∞
      (fun z : F.target.E => (⟨z, w⟩ : TangentBundle 𝓘(ℝ, F.target.E) F.target.E)) := by
  intro z
  rw [Bundle.contMDiffAt_totalSpace]
  refine ⟨contMDiffAt_id, ?_⟩
  have h : (fun x : F.target.E => (trivializationAt F.target.E
      (TangentSpace 𝓘(ℝ, F.target.E)) z
        (⟨x, w⟩ : TangentBundle 𝓘(ℝ, F.target.E) F.target.E)).2) = fun _ => w := by
    funext x
    simp [TangentBundle.trivializationAt_apply]
  change ContMDiffAt 𝓘(ℝ, F.target.E) 𝓘(ℝ, F.target.E) ∞
    (fun x : F.target.E => (trivializationAt F.target.E
      (TangentSpace 𝓘(ℝ, F.target.E)) z
        (⟨x, w⟩ : TangentBundle 𝓘(ℝ, F.target.E) F.target.E)).2) z
  rw [h]
  exact contMDiffAt_const

private theorem smooth_complex (s : ℝ) (w : F.target.E) :
    ContDiffOn ℝ ∞ (fun y => F.complexAt s a y w) (F.localChart a).target := by
  haveI := F.target.σ.manifold
  rw [← contMDiffOn_iff_contDiffOn]
  have ho := target_open F a
  have h1 := (smooth_symm F a).contMDiffOn_tangentMapWithin (m := ∞) top_add_one_le
    ho.uniqueMDiffOn
  have hP := h1.comp (smooth_const_section F w).contMDiffOn
    (s := (F.localChart a).target) (fun z hz => hz)
  have hJ : ContMDiff (𝓘(ℝ, ℝ).prod F.target.I.tangent) F.target.I.tangent ∞
      (fun q : ℝ × TangentBundle F.target.I F.target.M =>
        (⟨q.2.1, (F.path.J q.1).endo q.2.1 q.2.2⟩ : TangentBundle F.target.I F.target.M)) :=
    F.path.smoothJ
  have hQ := hJ.comp_contMDiffOn ((contMDiffOn_const (c := s)).prod_mk hP)
  have h2 := (smooth_chart F a).contMDiffOn_tangentMapWithin (m := ∞) top_add_one_le
    (isOpen_extChartAt_source a).uniqueMDiffOn
  have hR := h2.comp hQ (fun z hz => (F.localChart a).map_target hz)
  intro z hz
  have h := hR z hz
  rw [Bundle.contMDiffWithinAt_totalSpace] at h
  refine h.2.congr_of_mem (fun x hx => ?_) hz
  have e1 : mfderivWithin 𝓘(ℝ, F.target.E) F.target.I (F.localChart a).symm
      (F.localChart a).target x = F.fromCoords a x := mfderivWithin_of_isOpen ho hx
  have e2 : mfderivWithin F.target.I 𝓘(ℝ, F.target.E) (F.localChart a)
      (F.localChart a).source ((F.localChart a).symm x) =
        F.toCoords a ((F.localChart a).symm x) :=
    mfderivWithin_of_isOpen (isOpen_extChartAt_source a) ((F.localChart a).map_target hx)
  simp only [TangentBundle.trivializationAt_apply, Function.comp_apply, tangentMapWithin, e1, e2]
  simp
  rfl

private theorem complex_diff (s : ℝ) (hy : y ∈ (F.localChart a).target) :
    DifferentiableAt ℝ (F.complexAt s a) y := by
  haveI : FiniteDimensional ℝ F.target.E := F.target.σ.finite
  have h : ContDiffOn ℝ ∞ (F.complexAt s a) (F.localChart a).target :=
    contDiffOn_clm_apply.2 fun w => smooth_complex F a s w
  exact (h.contDiffAt ((target_open F a).mem_nhds hy)).differentiableAt one_le_top

/-- The two-form in coordinates, as a continuous bilinear map. -/
private def formMap (y : F.target.E) : F.target.E →L[ℝ] F.target.E →L[ℝ] ℝ :=
  haveI : FiniteDimensional ℝ F.target.E := F.target.σ.finite
  let A : F.target.E →ₗ[ℝ] F.target.E := (F.fromCoords a y).toLinearMap
  let B : LinearMap.BilinForm ℝ F.target.E := F.target.σ.omega ((F.localChart a).symm y)
  LinearMap.toContinuousLinearMap
    ((LinearMap.toContinuousLinearMap (𝕜 := ℝ) (E := F.target.E)
      (F' := ℝ)).toLinearMap.comp (B.compl₁₂ A A))

private theorem formMap_apply (y v w : F.target.E) :
    formMap F a y v w = F.target.σ.omega ((F.localChart a).symm y)
      (F.fromCoords a y v) (F.fromCoords a y w) := rfl

private theorem field_diff (z : ℝ × ℝ) (hy : y ∈ (F.localChart a).target) :
    DifferentiableAt ℝ (F.fieldAt z a) y := by
  haveI := F.target.σ.manifold
  haveI : FiniteDimensional ℝ F.target.E := F.target.σ.finite
  have ho := target_open F a
  set H : F.target.M → ℝ := fun m => F.path.H z.2 m z.1 with hH
  have hHs : ContMDiff F.target.I 𝓘(ℝ, ℝ) ∞ H :=
    F.path.smoothH.comp ((contMDiff_const (c := z)).prod_mk contMDiff_id)
  set h : F.target.E → ℝ := fun x => H ((F.localChart a).symm x) with hh
  have hhs : ContDiffOn ℝ ∞ h (F.localChart a).target :=
    contMDiffOn_iff_contDiffOn.1 (hHs.comp_contMDiffOn (smooth_symm F a))
  have hdh : DifferentiableAt ℝ (fderiv ℝ h) y :=
    ((hhs.contDiffAt (ho.mem_nhds hy)).fderiv_right (m := ∞) top_add_one_le).differentiableAt
      one_le_top
  have hΩs : ContDiffOn ℝ ∞ (formMap F a) (F.localChart a).target := by
    refine contDiffOn_clm_apply.2 fun v => contDiffOn_clm_apply.2 fun w => ?_
    refine (F.target.σ.smooth a v w).congr fun x hx => ?_
    have e : mfderivWithin 𝓘(ℝ, F.target.E) F.target.I (F.localChart a).symm
        (F.localChart a).target x = F.fromCoords a x := mfderivWithin_of_isOpen ho hx
    rw [formMap_apply, ← e]
    rfl
  -- invertibility of the coordinate two-form on the chart domain
  have hinv : ∀ x ∈ (F.localChart a).target,
      ∃ e : F.target.E ≃L[ℝ] (F.target.E →L[ℝ] ℝ), (e : F.target.E →L[ℝ] F.target.E →L[ℝ] ℝ) =
        formMap F a x := by
    intro x hx
    have hinj : Function.Injective (formMap F a x) := by
      refine (injective_iff_map_eq_zero _).2 fun v hv => ?_
      have h0 : F.fromCoords a x v = (0 : F.target.E) := by
        refine (F.target.σ.nondegenerate ((F.localChart a).symm x)) (F.fromCoords a x v)
          fun u => ?_
        have := DFunLike.congr_fun hv (F.toCoords a ((F.localChart a).symm x) u)
        rw [formMap_apply] at this
        have e := from_to F a hx u
        exact (congrArg _ e).symm.trans this
      have := to_from F a hx v
      rw [h0, map_zero] at this
      exact this.symm
    have hdim : Module.finrank ℝ F.target.E = Module.finrank ℝ (F.target.E →L[ℝ] ℝ) := by
      rw [← (LinearMap.toContinuousLinearMap (𝕜 := ℝ) (E := F.target.E)
        (F' := ℝ)).finrank_eq]
      exact (Subspace.dual_finrank_eq).symm
    let e := (LinearMap.linearEquivOfInjective (formMap F a x).toLinearMap hinj
      hdim).toContinuousLinearEquiv
    exact ⟨e, ContinuousLinearMap.ext fun v => rfl⟩
  have hfield : ∀ x ∈ (F.localChart a).target,
      F.fieldAt z a x = (formMap F a x).inverse (fderiv ℝ h x) := by
    intro x hx
    obtain ⟨e, he⟩ := hinv x hx
    have key : formMap F a x (F.fieldAt z a x) = fderiv ℝ h x := by
      refine ContinuousLinearMap.ext fun v => ?_
      have hd : fderiv ℝ h x v = mfderiv F.target.I 𝓘(ℝ, ℝ) H ((F.localChart a).symm x)
          (F.fromCoords a x v) := by
        have hc := mfderiv_comp x (I' := F.target.I) (g := H) (f := (F.localChart a).symm)
          ((hHs _).mdifferentiableAt one_le_top) (symm_diff F a hx)
        rw [mfderiv_eq_fderiv] at hc
        exact DFunLike.congr_fun hc v
      rw [hd, formMap_apply]
      have hX : F.fromCoords a x (F.fieldAt z a x) =
          hamiltonianField F.target.σ H ((F.localChart a).symm x) :=
        from_to F a hx _
      rw [hX]
      exact hamiltonianField_spec F.target.σ H ((F.localChart a).symm x) (F.fromCoords a x v)
    rw [← key, ← he, ContinuousLinearMap.inverse_equiv]
    exact (e.symm_apply_apply _).symm
  obtain ⟨e, he⟩ := hinv y hy
  have hI : DifferentiableAt ℝ (fun x => (formMap F a x).inverse) y := by
    have h1 : ContDiffAt ℝ ∞ ContinuousLinearMap.inverse (formMap F a y) := by
      rw [← he]
      exact contDiffAt_map_inverse e
    exact (h1.comp y (hΩs.contDiffAt (ho.mem_nhds hy))).differentiableAt one_le_top
  refine (hI.clm_apply hdh).congr_of_eventuallyEq ?_
  filter_upwards [ho.mem_nhds hy] with x hx
  exact hfield x hx

/-- **C.13.2 in one chart.** -/
theorem pointwise_identities :
    ∀ (F : FloerCylinderInput) (C : FloerConnectionData F) (z : ℝ × ℝ)
      (a : F.target.M) (y : F.target.E), y ∈ (F.localChart a).target →
      DifferentiableAt ℝ (F.fieldAt z a) y ∧
        DifferentiableAt ℝ (F.complexAt z.2 a) y ∧
        (∀ w, F.complexAt z.2 a y (F.complexAt z.2 a y w) = -w) ∧
        C.PreservesJ z.2 a y := by
  intro F C z a y hy
  have hJ := complex_diff F a z.2 hy
  have hsq := complex_sq F a z.2 hy
  refine ⟨field_diff F a z hy, hJ, hsq, C.preservesJ_of_identities z.2 a y hsq fun v w => ?_⟩
  have h1 := hJ.hasFDerivAt.clm_apply
    (hJ.hasFDerivAt.clm_apply (hasFDerivAt_const w y))
  have h2 : HasFDerivAt (fun x => F.complexAt z.2 a x (F.complexAt z.2 a x w))
      (0 : F.target.E →L[ℝ] F.target.E) y := by
    refine (hasFDerivAt_const (-w) y).congr_of_eventuallyEq ?_
    filter_upwards [(target_open F a).mem_nhds hy] with x hx
    exact complex_sq F a z.2 hx w
  have h3 := DFunLike.congr_fun (h1.unique h2) v
  simp only [ContinuousLinearMap.comp_zero, zero_add, ContinuousLinearMap.add_apply,
    ContinuousLinearMap.comp_apply, ContinuousLinearMap.flip_apply,
    ContinuousLinearMap.zero_apply] at h3
  exact eq_neg_of_add_eq_zero_right h3

end ImplicitAtlas.Impl.Full.XP.TerminalAnalysis.RecoveredFredholm.FloerConnectionSection.Connection
