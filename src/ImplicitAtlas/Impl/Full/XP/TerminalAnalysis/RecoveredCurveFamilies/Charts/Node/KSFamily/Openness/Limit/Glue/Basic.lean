import ImplicitAtlas.Impl.Full.XP.TerminalAnalysis.RecoveredCurveFamilies.Charts.Node.KSFamily.Openness.Limit.Normalize
import Mathlib

/-!
# Chart coefficients of lifts as functions on the total space

Deligne–Mumford 1969, §1, Lemma 1.4; Pardon, arXiv:1309.2370, Appendix B.1.3.

A lift takes the same value at all preimages of a point of the total space, so its coefficient in
a chart is a function on the fibre.  Compactness of the normalization makes it continuous along
the fibre, also into a node, and the inverse function theorem on the normalization makes it
holomorphic along any parametrised branch.  The remaining lemmas are the chart calculus used to
glue the Montel limits.
-/

noncomputable section
open scoped Manifold ContDiff Topology
open Set Filter Metric

namespace ImplicitAtlas.Impl.Full.XP.TerminalAnalysis.RecoveredCurveFamilies.Charts.Node.KSFamily.Openness.Limit

open ImplicitAtlas.Full ImplicitAtlas.Full.DM ImplicitAtlas.Full.GW
open ImplicitAtlas.Impl.Full.XP.TerminalAnalysis.RecoveredCurveFamilies.Charts.Smooth.KSFamily.Openness

/-! ## Chart calculus -/

section Generic

variable {H : Type*} [NormedAddCommGroup H] [NormedSpace ℂ H] {M : Type*} [TopologicalSpace M]
  [ChartedSpace H M] {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
  {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℂ E']

theorem gl_md (e : PartialHomeomorph M E) (h1 : ContMDiffOn 𝓘(ℂ, H) 𝓘(ℂ, E) ω e e.source)
    (h2 : ContMDiffOn 𝓘(ℂ, E) 𝓘(ℂ, H) ω e.symm e.target) :
    e.MDifferentiable 𝓘(ℂ, H) 𝓘(ℂ, E) :=
  ⟨h1.mdifferentiableOn le_top, h2.mdifferentiableOn le_top⟩

theorem gl_d_dsymm (e : PartialHomeomorph M E) (he : e.MDifferentiable 𝓘(ℂ, H) 𝓘(ℂ, E)) {p : M}
    (hp : p ∈ e.source) (c : E) :
    (mfderiv 𝓘(ℂ, H) 𝓘(ℂ, E) e p (mfderiv 𝓘(ℂ, E) 𝓘(ℂ, H) e.symm (e p) c) : E) = c := by
  have h := he.comp_symm_deriv (e.map_source hp)
  rw [e.left_inv hp] at h
  exact congrArg (fun L => L c) h

theorem gl_dsymm_d (e : PartialHomeomorph M E) (he : e.MDifferentiable 𝓘(ℂ, H) 𝓘(ℂ, E)) {p : M}
    (hp : p ∈ e.source) (X : H) :
    (mfderiv 𝓘(ℂ, E) 𝓘(ℂ, H) e.symm (e p) (mfderiv 𝓘(ℂ, H) 𝓘(ℂ, E) e p X) : H) = X :=
  congrArg (fun L => L X) (he.symm_comp_deriv hp)

theorem gl_factor (e : PartialHomeomorph M E) (h1 : ContMDiffOn 𝓘(ℂ, H) 𝓘(ℂ, E) ω e e.source)
    (h2 : ContMDiffOn 𝓘(ℂ, E) 𝓘(ℂ, H) ω e.symm e.target) (f : M → E') {s : Set M}
    (hs : IsOpen s) (hf : ContMDiffOn 𝓘(ℂ, H) 𝓘(ℂ, E') ω f s) :
    IsOpen (e.target ∩ e.symm ⁻¹' s) ∧
      ContDiffOn ℂ ω (fun c => f (e.symm c)) (e.target ∩ e.symm ⁻¹' s) ∧
      ∀ p ∈ s, p ∈ e.source → ∀ X : H, (mfderiv 𝓘(ℂ, H) 𝓘(ℂ, E') f p X : E') =
        fderiv ℂ (fun c => f (e.symm c)) (e p) (mfderiv 𝓘(ℂ, H) 𝓘(ℂ, E) e p X) := by
  have hO : IsOpen (e.target ∩ e.symm ⁻¹' s) := e.isOpen_inter_preimage_symm hs
  have hc : ContDiffOn ℂ ω (fun c => f (e.symm c)) (e.target ∩ e.symm ⁻¹' s) :=
    (ContMDiffOn.comp hf (h2.mono inter_subset_left) inter_subset_right).contDiffOn
  refine ⟨hO, hc, fun p hps hp X => ?_⟩
  have hmem : e p ∈ e.target ∩ e.symm ⁻¹' s := by
    refine ⟨e.map_source hp, ?_⟩
    show e.symm (e p) ∈ s
    rw [e.left_inv hp]
    exact hps
  have hτ : DifferentiableAt ℂ (fun c => f (e.symm c)) (e p) :=
    (hc.contDiffAt (hO.mem_nhds hmem)).differentiableAt le_top
  have hed : MDifferentiableAt 𝓘(ℂ, H) 𝓘(ℂ, E) e p :=
    (h1.contMDiffAt (e.open_source.mem_nhds hp)).mdifferentiableAt le_top
  have ev : f =ᶠ[𝓝 p] ((fun c => f (e.symm c)) ∘ e) := by
    have : ∀ᶠ y in 𝓝 p, y ∈ e.source := e.open_source.mem_nhds hp
    refine this.mono fun y hy => ?_
    show f y = f (e.symm (e y))
    rw [e.left_inv hy]
  have h3 := (hτ.hasFDerivAt.hasMFDerivAt).comp p hed.hasMFDerivAt
  have h4 := (h3.congr_of_eventuallyEq ev).mfderiv
  exact congrArg (fun L => L X) h4

/-- Convergence of tangent vectors read in one chart passes to any holomorphic map. -/
theorem gl_tendsto (e : PartialHomeomorph M E) (h1 : ContMDiffOn 𝓘(ℂ, H) 𝓘(ℂ, E) ω e e.source)
    (h2 : ContMDiffOn 𝓘(ℂ, E) 𝓘(ℂ, H) ω e.symm e.target) (f : M → E') {s : Set M}
    (hs : IsOpen s) (hf : ContMDiffOn 𝓘(ℂ, H) 𝓘(ℂ, E') ω f s) {α : Type*} {l : Filter α}
    (x : α → M) (X : α → H) (p : M) (Y : H) (hps : p ∈ s) (hp : p ∈ e.source)
    (hx : Tendsto x l (𝓝 p))
    (hX : Tendsto (fun k => (mfderiv 𝓘(ℂ, H) 𝓘(ℂ, E) e (x k) (X k) : E)) l
      (𝓝 (mfderiv 𝓘(ℂ, H) 𝓘(ℂ, E) e p Y))) :
    Tendsto (fun k => (mfderiv 𝓘(ℂ, H) 𝓘(ℂ, E') f (x k) (X k) : E')) l
      (𝓝 (mfderiv 𝓘(ℂ, H) 𝓘(ℂ, E') f p Y)) := by
  obtain ⟨hO, hc, hf'⟩ := gl_factor e h1 h2 f hs hf
  have hmem : e p ∈ e.target ∩ e.symm ⁻¹' s := by
    refine ⟨e.map_source hp, ?_⟩
    show e.symm (e p) ∈ s
    rw [e.left_inv hp]
    exact hps
  have hd : Tendsto (fun k => fderiv ℂ (fun c => f (e.symm c)) (e (x k))) l
      (𝓝 (fderiv ℂ (fun c => f (e.symm c)) (e p))) :=
    ((hc.continuousOn_fderiv_of_isOpen hO le_top).continuousAt (hO.mem_nhds hmem)).tendsto.comp
      ((e.continuousAt hp).tendsto.comp hx)
  have hR := (isBoundedBilinearMap_apply.continuous.tendsto (_, _)).comp (hd.prod_mk_nhds hX)
  rw [hf' p hps hp Y]
  refine hR.congr' ?_
  filter_upwards [hx.eventually (hs.mem_nhds hps), hx.eventually (e.open_source.mem_nhds hp)]
    with k hk1 hk2
  exact (hf' (x k) hk1 hk2 (X k)).symm

end Generic

/-- A differentiable function on a disc composed with a holomorphic coordinate. -/
theorem gl_comp_holo {M : Type*} [TopologicalSpace M] [ChartedSpace ℂ M] {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℂ E] [CompleteSpace E] {f : ℂ → E} {r : ℝ}
    (hf : DifferentiableOn ℂ f (ball 0 r)) {X : M → ℂ} {z : M}
    (hX : ContMDiffAt 𝓘(ℂ, ℂ) 𝓘(ℂ, ℂ) ω X z) (hz : ‖X z‖ < r) :
    ContMDiffAt 𝓘(ℂ, ℂ) 𝓘(ℂ, E) ω (fun u => f (X u)) z := by
  have h3 : ContDiffOn ℂ ω f (ball 0 r) :=
    (hf.analyticOnNhd isOpen_ball).contDiffOn isOpen_ball.uniqueDiffOn
  have h4 : ContDiffAt ℂ ω f (X z) :=
    h3.contDiffAt (isOpen_ball.mem_nhds (mem_ball_zero_iff.2 hz))
  exact h4.contMDiffAt.comp z hX

/-! ## Coefficients of a lift -/

section Lift

variable {g n : ℕ} {F : CurveFamilyData g n}

/-- A preimage of `p` in the normalization of the fibre over `a`. -/
def gl_inv (a : F.B) (p : F.T) : (F.geom.norm a).surface.carrier :=
  haveI := (F.geom.norm a).surface.nonempty
  Function.invFun (fun z => ((F.geom.norm a).ν z).val) p

theorem gl_nu_inv (a : F.B) (p : F.T) (hp : F.F.proj p = a) :
    ((F.geom.norm a).ν (gl_inv a p)).val = p := by
  haveI := (F.geom.norm a).surface.nonempty
  refine Function.invFun_eq (f := fun z => ((F.geom.norm a).ν z).val) ?_
  obtain ⟨z, hz⟩ := (F.geom.norm a).onto ⟨p, hp⟩
  exact ⟨z, congrArg Subtype.val hz⟩

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]

/-- The coefficient in the chart `Φ` of the lift, as a function on the total space. -/
def gl_Xi (Φ : PartialHomeomorph F.T E) (a : F.B) (ξ : LiftVec F a) (p : F.T) : E :=
  mfderiv 𝓘(ℂ, TotalModel g n) 𝓘(ℂ, E) Φ p (ξ (gl_inv a p))

theorem gl_Xi_nu (Φ : PartialHomeomorph F.T E) {a : F.B} {v : BaseModel g n} {ξ : LiftVec F a}
    (hl : IsLift F a v ξ) (z : (F.geom.norm a).surface.carrier) :
    gl_Xi Φ a ξ ((F.geom.norm a).ν z).val =
      mfderiv 𝓘(ℂ, TotalModel g n) 𝓘(ℂ, E) Φ ((F.geom.norm a).ν z).val (ξ z) := by
  have h : ξ (gl_inv a ((F.geom.norm a).ν z).val) = ξ z :=
    hl.compat _ _ (Subtype.ext (gl_nu_inv a _ ((F.geom.norm a).ν z).2))
  unfold gl_Xi
  rw [h]

/-- The derivative of a holomorphic map applied to a holomorphic tangent section. -/
theorem gl_mfderiv_section {N : Type*} [TopologicalSpace N] [ChartedSpace ℂ N]
    {E₁ E₂ : Type*} [NormedAddCommGroup E₁] [NormedSpace ℂ E₁] [NormedAddCommGroup E₂]
    [NormedSpace ℂ E₂] {T : Type*} [TopologicalSpace T] [ChartedSpace E₁ T]
    [IsManifold 𝓘(ℂ, E₁) ω T] {Ξ : N → TangentBundle 𝓘(ℂ, E₁) T}
    (hΞ : ContMDiff 𝓘(ℂ, ℂ) (𝓘(ℂ, E₁)).tangent ω Ξ)
    {φ : T → E₂} {U : Set T} (hU : IsOpen U) (hφ : ContMDiffOn 𝓘(ℂ, E₁) 𝓘(ℂ, E₂) ω φ U)
    {y : N} (hy : (Ξ y).proj ∈ U) :
    ContMDiffAt 𝓘(ℂ, ℂ) 𝓘(ℂ, E₂) ω
      (fun y => (mfderiv 𝓘(ℂ, E₁) 𝓘(ℂ, E₂) φ (Ξ y).proj (Ξ y).snd : E₂)) y := by
  have h1 := hφ.contMDiffOn_tangentMapWithin (m := ω) (by simp) hU.uniqueMDiffOn
  have hπ : Continuous (Bundle.TotalSpace.proj : TangentBundle 𝓘(ℂ, E₁) T → T) :=
    FiberBundle.continuous_proj _ _
  have h2 := (h1.contMDiffAt ((hU.preimage hπ).mem_nhds hy)).comp y (hΞ y)
  have h3 := ((Bundle.contMDiffAt_totalSpace _ _).mp h2).2
  refine h3.congr_of_eventuallyEq ?_
  have hev : ∀ᶠ y' in 𝓝 y, (Ξ y').proj ∈ U :=
    (hπ.comp hΞ.continuous).continuousAt.preimage_mem_nhds (hU.mem_nhds hy)
  filter_upwards [hev] with y' hy'
  show (show E₂ from mfderiv 𝓘(ℂ, E₁) 𝓘(ℂ, E₂) φ (Ξ y').proj (Ξ y').snd) = _
  rw [← mfderivWithin_of_isOpen hU hy']
  simp [TangentBundle.trivializationAt_apply, tangentMapWithin, mfld_simps]

theorem gl_lc_holo (Φ : PartialHomeomorph F.T E)
    (h1 : ContMDiffOn 𝓘(ℂ, TotalModel g n) 𝓘(ℂ, E) ω Φ Φ.source) {a : F.B} {v : BaseModel g n}
    {ξ : LiftVec F a} (hl : IsLift F a v ξ) {z : (F.geom.norm a).surface.carrier}
    (hz : ((F.geom.norm a).ν z).val ∈ Φ.source) :
    ContMDiffAt 𝓘(ℂ, ℂ) 𝓘(ℂ, E) ω (fun z => (mfderiv 𝓘(ℂ, TotalModel g n) 𝓘(ℂ, E) Φ
      ((F.geom.norm a).ν z).val (ξ z) : E)) z :=
  gl_mfderiv_section hl.holo Φ.open_source h1 (y := z) hz

/-- The coefficient is continuous along the fibre, also at the nodes. -/
theorem gl_Xi_tendsto (Φ : PartialHomeomorph F.T E)
    (h1 : ContMDiffOn 𝓘(ℂ, TotalModel g n) 𝓘(ℂ, E) ω Φ Φ.source) {a : F.B} {v : BaseModel g n}
    {ξ : LiftVec F a} (hl : IsLift F a v ξ) {α : Type*} {l : Filter α} (p : α → F.T) (q : F.T)
    (hp : Tendsto p l (𝓝 q)) (hfib : ∀ᶠ x in l, F.F.proj (p x) = a) (hq : q ∈ Φ.source) :
    Tendsto (fun x => gl_Xi Φ a ξ (p x)) l (𝓝 (gl_Xi Φ a ξ q)) := by
  letI := F.geom.total_hausdorff
  rw [tendsto_iff_ultrafilter]
  intro U hU
  set z : α → (F.geom.norm a).surface.carrier := fun x => gl_inv a (p x) with hz
  obtain ⟨z0, _, hz0⟩ := isCompact_univ.ultrafilter_le_nhds (U.map z) (by simp)
  have hzt : Tendsto z U (𝓝 z0) := hz0
  have hνc : Continuous fun z => ((F.geom.norm a).ν z).val := (F.holNorm a).continuous
  have hfibU : ∀ᶠ x in (U : Filter α), F.F.proj (p x) = a := hfib.filter_mono hU
  have hνz : ∀ᶠ x in (U : Filter α), ((F.geom.norm a).ν (z x)).val = p x :=
    hfibU.mono fun x hx => gl_nu_inv a _ hx
  have hq0 : ((F.geom.norm a).ν z0).val = q :=
    tendsto_nhds_unique (((hνc.tendsto z0).comp hzt).congr' hνz) (hp.mono_left hU)
  have h2 := (gl_lc_holo Φ h1 hl (z := z0) (by rw [hq0]; exact hq)).continuousAt.tendsto.comp hzt
  have h3 : gl_Xi Φ a ξ q =
      mfderiv 𝓘(ℂ, TotalModel g n) 𝓘(ℂ, E) Φ ((F.geom.norm a).ν z0).val (ξ z0) := by
    rw [← hq0]
    exact gl_Xi_nu Φ hl z0
  rw [h3]
  refine h2.congr' (hνz.mono fun x hx => ?_)
  show (mfderiv 𝓘(ℂ, TotalModel g n) 𝓘(ℂ, E) Φ ((F.geom.norm a).ν (z x)).val (ξ (z x)) : E) =
    gl_Xi Φ a ξ (p x)
  rw [← hx]
  exact (gl_Xi_nu Φ hl (z x)).symm

/-- A chart read on the normalization has injective derivative. -/
theorem gl_normal (a : F.B) (Φ : PartialHomeomorph F.T E)
    (h1 : ContMDiffOn 𝓘(ℂ, TotalModel g n) 𝓘(ℂ, E) ω Φ Φ.source)
    (h2 : ContMDiffOn 𝓘(ℂ, E) 𝓘(ℂ, TotalModel g n) ω Φ.symm Φ.target)
    (z0 : (F.geom.norm a).surface.carrier) (hz : ((F.geom.norm a).ν z0).val ∈ Φ.source) :
    ContDiffAt ℂ ω (fun u => Φ ((F.geom.norm a).ν ((chartAt ℂ z0).symm u)).val)
        (chartAt ℂ z0 z0) ∧
      Function.Injective (fderiv ℂ (fun u => Φ ((F.geom.norm a).ν ((chartAt ℂ z0).symm u)).val)
        (chartAt ℂ z0 z0)) := by
  set ν' : (F.geom.norm a).surface.carrier → F.T := fun z => ((F.geom.norm a).ν z).val with hν'
  have hhol : ContMDiff 𝓘(ℂ, ℂ) 𝓘(ℂ, TotalModel g n) ω ν' := F.holNorm a
  set ψ := chartAt ℂ z0 with hψ
  set u0 := ψ z0 with hu0
  have hz0s : z0 ∈ ψ.source := mem_chart_source ℂ z0
  have hu0t : u0 ∈ ψ.target := ψ.map_source hz0s
  have hψu : ψ.symm u0 = z0 := ψ.left_inv hz0s
  set W : Set (F.geom.norm a).surface.carrier := ν' ⁻¹' Φ.source with hW
  have hWo : IsOpen W := Φ.open_source.preimage hhol.continuous
  set O : Set ℂ := ψ.target ∩ ψ.symm ⁻¹' W with hO
  have hOo : IsOpen O := ψ.isOpen_inter_preimage_symm hWo
  have hu0O : u0 ∈ O := ⟨hu0t, by rw [mem_preimage, hψu]; exact hz⟩
  have hψs : ContMDiffOn 𝓘(ℂ, ℂ) 𝓘(ℂ, ℂ) ω ψ.symm ψ.target := contMDiffOn_chart_symm
  set N : ℂ → E := fun u => Φ (ν' (ψ.symm u)) with hN
  have hNc : ContDiffOn ℂ ω N O := by
    have h3 : ContMDiffOn 𝓘(ℂ, ℂ) 𝓘(ℂ, TotalModel g n) ω (fun u => ν' (ψ.symm u)) O :=
      hhol.comp_contMDiffOn (hψs.mono inter_subset_left)
    exact (h1.comp h3 (fun u hu => hu.2)).contDiffOn
  have hNat : ContDiffAt ℂ ω N u0 := hNc.contDiffAt (hOo.mem_nhds hu0O)
  refine ⟨hNat, ?_⟩
  have hmd := gl_md Φ h1 h2
  have hψd : MDifferentiableAt 𝓘(ℂ, ℂ) 𝓘(ℂ, ℂ) ψ.symm u0 :=
    (mdifferentiable_chart (I := 𝓘(ℂ, ℂ)) z0).mdifferentiableAt_symm hu0t
  have hνd : MDifferentiableAt 𝓘(ℂ, ℂ) 𝓘(ℂ, TotalModel g n) ν' (ψ.symm u0) :=
    (hhol _).mdifferentiableAt le_top
  have hΦd : MDifferentiableAt 𝓘(ℂ, TotalModel g n) 𝓘(ℂ, E) Φ (ν' (ψ.symm u0)) := by
    refine hmd.mdifferentiableAt ?_
    rw [hψu]
    exact hz
  have h3 := (hΦd.hasMFDerivAt.comp u0 (hνd.hasMFDerivAt.comp u0 hψd.hasMFDerivAt)).mfderiv
  have h4 : mfderiv 𝓘(ℂ, ℂ) 𝓘(ℂ, E) N u0 = fderiv ℂ N u0 := mfderiv_eq_fderiv
  have hi1 : Function.Injective (mfderiv 𝓘(ℂ, ℂ) 𝓘(ℂ, ℂ) ψ.symm u0) :=
    (mdifferentiable_chart (I := 𝓘(ℂ, ℂ)) z0).symm.mfderiv_injective hu0t
  have hi2 : Function.Injective
      (mfderiv 𝓘(ℂ, ℂ) 𝓘(ℂ, TotalModel g n) ν' (ψ.symm u0)) := by
    have h5 := hνd.hasMFDerivAt
    have h6 : HasMFDerivAt 𝓘(ℝ, ℂ) 𝓘(ℝ, TotalModel g n) ν' (ψ.symm u0)
        ((show ℂ →L[ℂ] TotalModel g n from
          mfderiv 𝓘(ℂ, ℂ) 𝓘(ℂ, TotalModel g n) ν' (ψ.symm u0)).restrictScalars ℝ) := by
      refine ⟨h5.1, ?_⟩
      have h := h5.2
      simp only [modelWithCornersSelf_coe, range_id, hasFDerivWithinAt_univ] at h ⊢
      exact h.restrictScalars ℝ
    have hr : Function.Injective
        (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, TotalModel g n) ν' (ψ.symm u0)) :=
      (F.geom.norm a).immersion (ψ.symm u0)
    rw [h6.mfderiv] at hr
    exact hr
  have hi3 : Function.Injective (mfderiv 𝓘(ℂ, TotalModel g n) 𝓘(ℂ, E) Φ (ν' (ψ.symm u0))) := by
    refine hmd.mfderiv_injective ?_
    rw [hψu]
    exact hz
  rw [← h4]
  intro s t hst
  have e1 := congrArg (fun L => L s) h3
  have e2 := congrArg (fun L => L t) h3
  exact hi1 (hi2 (hi3 (e1.symm.trans (hst.trans e2))))

/-- The coefficient is holomorphic along a parametrised branch of the fibre. -/
theorem gl_Xi_diff (a : F.B) {v : BaseModel g n} {ξ : LiftVec F a} (hl : IsLift F a v ξ)
    (Φ : PartialHomeomorph F.T E)
    (h1 : ContMDiffOn 𝓘(ℂ, TotalModel g n) 𝓘(ℂ, E) ω Φ Φ.source)
    (h2 : ContMDiffOn 𝓘(ℂ, E) 𝓘(ℂ, TotalModel g n) ω Φ.symm Φ.target)
    (ℓ : E →L[ℂ] ℂ) (r : ℂ → E) (x0 : ℂ) (hr : DifferentiableAt ℂ r x0)
    (hmem : ∀ᶠ x in 𝓝 x0, r x ∈ Φ.target ∧ F.F.proj (Φ.symm (r x)) = a ∧ ℓ (r x) = x)
    (hloc : ∀ᶠ q in 𝓝 (Φ.symm (r x0)), F.F.proj q = a → Φ q = r (ℓ (Φ q))) :
    DifferentiableAt ℂ (fun x => gl_Xi Φ a ξ (Φ.symm (r x))) x0 := by
  obtain ⟨hx0t, hx0f, hx0l⟩ := hmem.self_of_nhds
  obtain ⟨p0, hp0⟩ : ∃ p0, p0 = Φ.symm (r x0) := ⟨_, rfl⟩
  rw [← hp0] at hx0f hloc
  set z0 := gl_inv a p0 with hz0
  have hνz0 : ((F.geom.norm a).ν z0).val = p0 := gl_nu_inv a p0 hx0f
  have hp0s : p0 ∈ Φ.source := hp0 ▸ Φ.map_target hx0t
  obtain ⟨hNat, hinj⟩ := gl_normal a Φ h1 h2 z0 (by rw [hνz0]; exact hp0s)
  set ψ := chartAt ℂ z0 with hψ
  set u0 := ψ z0 with hu0
  set N : ℂ → E := fun u => Φ ((F.geom.norm a).ν (ψ.symm u)).val with hN
  have hz0s : z0 ∈ ψ.source := mem_chart_source ℂ z0
  have hψu : ψ.symm u0 = z0 := ψ.left_inv hz0s
  have hνc : Continuous fun z => ((F.geom.norm a).ν z).val := (F.holNorm a).continuous
  have hcu : ContinuousAt (fun u => ((F.geom.norm a).ν (ψ.symm u)).val) u0 :=
    hνc.continuousAt.comp (ψ.continuousAt_symm (ψ.map_source hz0s))
  have hcu0 : ((F.geom.norm a).ν (ψ.symm u0)).val = p0 := by rw [hψu, hνz0]
  set H : ℂ → ℂ := fun u => ℓ (N u) with hH
  have hHat : ContDiffAt ℂ ω H u0 := ℓ.contDiff.contDiffAt.comp u0 hNat
  have hNu0 : N u0 = r x0 := by
    show Φ ((F.geom.norm a).ν (ψ.symm u0)).val = r x0
    rw [hcu0, hp0]
    exact Φ.right_inv hx0t
  have hHu0 : H u0 = x0 := by
    show ℓ (N u0) = x0
    rw [hNu0, hx0l]
  have hev : N =ᶠ[𝓝 u0] fun u => r (H u) := by
    have h3 := hcu.tendsto
    rw [hcu0] at h3
    filter_upwards [h3.eventually hloc] with u hu
    exact hu ((F.geom.norm a).ν (ψ.symm u)).2
  have hHd : HasFDerivAt H (fderiv ℂ H u0) u0 := (hHat.differentiableAt le_top).hasFDerivAt
  have hrd : HasFDerivAt r (fderiv ℂ r x0) (H u0) := by rw [hHu0]; exact hr.hasFDerivAt
  have hcomp : HasFDerivAt N ((fderiv ℂ r x0).comp (fderiv ℂ H u0)) u0 :=
    (hrd.comp u0 hHd).congr_of_eventuallyEq hev
  have hHs : HasStrictDerivAt H (deriv H u0) u0 := hHat.hasStrictDerivAt le_top
  have hd : deriv H u0 ≠ 0 := by
    intro h0
    have h1' : fderiv ℂ H u0 1 = 0 := h0
    have : fderiv ℂ N u0 1 = fderiv ℂ N u0 0 := by
      rw [map_zero, hcomp.fderiv, ContinuousLinearMap.comp_apply, h1', map_zero]
    exact one_ne_zero (hinj this)
  set G := hHs.localInverse H (deriv H u0) u0 hd with hG
  have hGd : DifferentiableAt ℂ G x0 := by
    rw [← hHu0]
    exact (hHs.to_localInverse hd).hasDerivAt.differentiableAt
  have hGx0 : G x0 = u0 := by
    rw [← hHu0]
    exact (hHs.hasStrictFDerivAt_equiv hd).localInverse_apply_image
  have hright : ∀ᶠ x in 𝓝 x0, H (G x) = x := by
    rw [← hHu0]
    exact (hHs.hasStrictFDerivAt_equiv hd).eventually_right_inverse
  have hGt : Tendsto G (𝓝 x0) (𝓝 u0) := by
    have := hGd.continuousAt.tendsto
    rwa [hGx0] at this
  set S : ℂ → E := fun u => mfderiv 𝓘(ℂ, TotalModel g n) 𝓘(ℂ, E) Φ
    ((F.geom.norm a).ν (ψ.symm u)).val (ξ (ψ.symm u)) with hS
  have hSd : DifferentiableAt ℂ S u0 := by
    have h3 := gl_lc_holo Φ h1 hl (z := z0) (by rw [hνz0]; exact hp0s)
    have h4 : ContMDiffAt 𝓘(ℂ, ℂ) 𝓘(ℂ, ℂ) ω ψ.symm u0 :=
      (contMDiffOn_chart_symm (I := 𝓘(ℂ, ℂ)) (n := ω) (x := z0)).contMDiffAt
        (ψ.open_target.mem_nhds (ψ.map_source hz0s))
    rw [← hψu] at h3
    exact (h3.comp u0 h4).contDiffAt.differentiableAt le_top
  have hpt : Tendsto (fun x => ((F.geom.norm a).ν (ψ.symm (G x))).val) (𝓝 x0) (𝓝 p0) := by
    have := hcu.tendsto.comp hGt
    rwa [hcu0] at this
  have heq : (fun x => gl_Xi Φ a ξ (Φ.symm (r x))) =ᶠ[𝓝 x0] fun x => S (G x) := by
    filter_upwards [hright, hGt.eventually hev, hpt.eventually (Φ.open_source.mem_nhds hp0s)]
      with x e1 e2 e3
    have e4 : Φ ((F.geom.norm a).ν (ψ.symm (G x))).val = r x := by
      have e5 : N (G x) = r x := by rw [e2, e1]
      exact e5
    have e6 : ((F.geom.norm a).ν (ψ.symm (G x))).val = Φ.symm (r x) := by
      rw [← e4]
      exact (Φ.left_inv e3).symm
    show gl_Xi Φ a ξ (Φ.symm (r x)) = S (G x)
    rw [← e6]
    exact gl_Xi_nu Φ hl _
  have hSd' : DifferentiableAt ℂ S (G x0) := by rw [hGx0]; exact hSd
  exact (hSd'.comp x0 hGd).congr_of_eventuallyEq heq

/-- Preimages of a chart point are isolated in the normalization. -/
theorem gl_isolated (a : F.B) (Φ : PartialHomeomorph F.T E)
    (h1 : ContMDiffOn 𝓘(ℂ, TotalModel g n) 𝓘(ℂ, E) ω Φ Φ.source)
    (h2 : ContMDiffOn 𝓘(ℂ, E) 𝓘(ℂ, TotalModel g n) ω Φ.symm Φ.target)
    (z0 : (F.geom.norm a).surface.carrier) (hz : ((F.geom.norm a).ν z0).val ∈ Φ.source) :
    ∀ᶠ z in 𝓝[≠] z0, Φ ((F.geom.norm a).ν z).val ≠ Φ ((F.geom.norm a).ν z0).val := by
  obtain ⟨hNat, hinj⟩ := gl_normal a Φ h1 h2 z0 hz
  set ψ := chartAt ℂ z0 with hψ
  set u0 := ψ z0 with hu0
  set N : ℂ → E := fun u => Φ ((F.geom.norm a).ν (ψ.symm u)).val with hN
  have hz0s : z0 ∈ ψ.source := mem_chart_source ℂ z0
  have hd : HasDerivAt N (fderiv ℂ N u0 1) u0 :=
    (hNat.differentiableAt le_top).hasFDerivAt.hasDerivAt
  have hne : fderiv ℂ N u0 1 ≠ 0 := fun h => one_ne_zero (hinj (h.trans (map_zero _).symm))
  have h3 : ∀ᶠ u in 𝓝[≠] u0, N u ≠ N u0 := hd.eventually_ne hne
  have h4 : Tendsto ψ (𝓝[≠] z0) (𝓝[≠] u0) := by
    refine tendsto_nhdsWithin_iff.2 ⟨(ψ.continuousAt hz0s).tendsto.mono_left nhdsWithin_le_nhds,
      ?_⟩
    filter_upwards [self_mem_nhdsWithin,
      mem_nhdsWithin_of_mem_nhds (ψ.open_source.mem_nhds hz0s)] with z e1 e2
    exact fun h => e1 (ψ.injOn e2 hz0s h)
  filter_upwards [h4.eventually h3, mem_nhdsWithin_of_mem_nhds (ψ.open_source.mem_nhds hz0s)]
    with z e1 e2
  have e3 : N (ψ z) = Φ ((F.geom.norm a).ν z).val := by
    show Φ ((F.geom.norm a).ν (ψ.symm (ψ z))).val = _
    rw [ψ.left_inv e2]
  have e4 : N u0 = Φ ((F.geom.norm a).ν z0).val := by
    show Φ ((F.geom.norm a).ν (ψ.symm (ψ z0))).val = _
    rw [ψ.left_inv hz0s]
  rwa [e3, e4] at e1

/-- A section given near `z0` by holomorphic coefficients in a chart is holomorphic. -/
theorem gl_tangent_holo (b : F.B) (Φ : PartialHomeomorph F.T E)
    (h1 : ContMDiffOn 𝓘(ℂ, TotalModel g n) 𝓘(ℂ, E) ω Φ Φ.source)
    (h2 : ContMDiffOn 𝓘(ℂ, E) 𝓘(ℂ, TotalModel g n) ω Φ.symm Φ.target) (η : LiftVec F b)
    (C : (F.geom.norm b).surface.carrier → E) (z0 : (F.geom.norm b).surface.carrier)
    (hC : ContMDiffAt 𝓘(ℂ, ℂ) 𝓘(ℂ, E) ω C z0) (hz : ((F.geom.norm b).ν z0).val ∈ Φ.source)
    (heq : ∀ᶠ z in 𝓝 z0, η z = mfderiv 𝓘(ℂ, E) 𝓘(ℂ, TotalModel g n) Φ.symm
      (Φ ((F.geom.norm b).ν z).val) (C z)) :
    ContMDiffAt 𝓘(ℂ, ℂ) (𝓘(ℂ, TotalModel g n)).tangent ω
      (fun z => (⟨((F.geom.norm b).ν z).val, η z⟩ :
        TangentBundle 𝓘(ℂ, TotalModel g n) F.T)) z0 := by
  set ν' : (F.geom.norm b).surface.carrier → F.T := fun z => ((F.geom.norm b).ν z).val with hν'
  have hhol : ContMDiff 𝓘(ℂ, ℂ) 𝓘(ℂ, TotalModel g n) ω ν' := F.holNorm b
  have hs0 : ν' z0 ∈ Φ.source := hz
  have hev' : ∀ᶠ z in 𝓝 z0, ν' z ∈ Φ.source :=
    hhol.continuous.continuousAt.eventually (Φ.open_source.mem_nhds hs0)
  have c1 : ContMDiffAt 𝓘(ℂ, ℂ) 𝓘(ℂ, E) ω (fun z => Φ (ν' z)) z0 :=
    (h1.contMDiffAt (Φ.open_source.mem_nhds hs0)).comp z0 (hhol z0)
  have htb : ContMDiffAt 𝓘(ℂ, ℂ) (𝓘(ℂ, E)).tangent ω
      (fun z => (⟨Φ (ν' z), C z⟩ : TangentBundle 𝓘(ℂ, E) E)) z0 := by
    rw [Bundle.contMDiffAt_totalSpace]
    refine ⟨c1, hC.congr_of_eventuallyEq (Eventually.of_forall fun z => ?_)⟩
    show (trivializationAt E (TangentSpace 𝓘(ℂ, E)) (Φ (ν' z0))
      (⟨Φ (ν' z), C z⟩ : TangentBundle 𝓘(ℂ, E) E)).2 = C z
    rw [TangentBundle.trivializationAt_apply]
    simp
  have htm := h2.contMDiffOn_tangentMapWithin (m := ω) le_top Φ.open_target.uniqueMDiffOn
  have hopen : IsOpen ((Bundle.TotalSpace.proj : TangentBundle 𝓘(ℂ, E) E → E) ⁻¹' Φ.target) :=
    Φ.open_target.preimage (FiberBundle.continuous_proj _ _)
  have hcomp' := (htm.contMDiffAt (hopen.mem_nhds
    (show Φ (ν' z0) ∈ Φ.target from Φ.map_source hs0))).comp z0 htb
  refine hcomp'.congr_of_eventuallyEq ?_
  filter_upwards [hev', heq] with z hz1 hz2
  show (⟨ν' z, η z⟩ : TangentBundle 𝓘(ℂ, TotalModel g n) F.T) =
    tangentMapWithin 𝓘(ℂ, E) 𝓘(ℂ, TotalModel g n) Φ.symm Φ.target ⟨Φ (ν' z), C z⟩
  unfold tangentMapWithin
  rw [mfderivWithin_of_isOpen Φ.open_target (Φ.map_source hz1)]
  exact Bundle.TotalSpace.ext (Φ.left_inv hz1).symm (heq_of_eq hz2)

/-! ## The complex projection in charts -/

/-- A point through which the projection has a holomorphic local section is regular. -/
theorem gl_sub_section (q : F.T) (s : F.B → F.T)
    (hs : MDifferentiableAt 𝓘(ℂ, BaseModel g n) 𝓘(ℂ, TotalModel g n) s (F.F.proj q))
    (h0 : s (F.F.proj q) = q) (h : ∀ᶠ c in 𝓝 (F.F.proj q), F.F.proj (s c) = c) :
    Function.Surjective (mfderiv 𝓘(ℂ, TotalModel g n) 𝓘(ℂ, BaseModel g n) F.F.proj q) := by
  intro w
  have hp : MDifferentiableAt 𝓘(ℂ, TotalModel g n) 𝓘(ℂ, BaseModel g n) F.F.proj
      (s (F.F.proj q)) := (F.hol _).mdifferentiableAt le_top
  have h1 := hp.hasMFDerivAt.comp (F.F.proj q) hs.hasMFDerivAt
  have ev : (id : F.B → F.B) =ᶠ[𝓝 (F.F.proj q)] (F.F.proj ∘ s) := h.mono fun c hc => hc.symm
  have h2 := hasMFDerivAt_unique (h1.congr_of_eventuallyEq ev)
    (hasMFDerivAt_id (I := 𝓘(ℂ, BaseModel g n)) (F.F.proj q))
  have key : ∀ y : F.T, y = q → ∀ u : TotalModel g n,
      (mfderiv 𝓘(ℂ, TotalModel g n) 𝓘(ℂ, BaseModel g n) F.F.proj y u : BaseModel g n) = w →
      ∃ u' : TotalModel g n, (mfderiv 𝓘(ℂ, TotalModel g n) 𝓘(ℂ, BaseModel g n) F.F.proj q u' :
        BaseModel g n) = w := by
    rintro y rfl u hu
    exact ⟨u, hu⟩
  exact key _ h0 _ (congrArg (fun L => L w) h2)

/-- Points of a product chart are regular. -/
theorem gl_sub_prod {b : F.B} (Φ : PartialHomeomorph F.T (BaseModel g n × ℂ))
    (h2 : ContMDiffOn 𝓘(ℂ, BaseModel g n × ℂ) 𝓘(ℂ, TotalModel g n) ω Φ.symm Φ.target)
    (hbase : ∀ x ∈ Φ.source, F.F.proj x ∈ (chartAt (BaseModel g n) b).source ∧
      (Φ x).1 = chartAt (BaseModel g n) b (F.F.proj x))
    (q : F.T) (hq : q ∈ Φ.source) :
    Function.Surjective (mfderiv 𝓘(ℂ, TotalModel g n) 𝓘(ℂ, BaseModel g n) F.F.proj q) := by
  set cb := chartAt (BaseModel g n) b with hcb
  obtain ⟨hqs, hq1⟩ := hbase q hq
  set w := (Φ q).2 with hw
  have hpq : (cb (F.F.proj q), w) = Φ q := Prod.ext hq1.symm rfl
  have hcbd : ContMDiffAt 𝓘(ℂ, BaseModel g n) 𝓘(ℂ, BaseModel g n) ω cb (F.F.proj q) :=
    contMDiffOn_chart.contMDiffAt (cb.open_source.mem_nhds hqs)
  have hm : ContMDiffAt 𝓘(ℂ, BaseModel g n) 𝓘(ℂ, BaseModel g n × ℂ) ω (fun c => (cb c, w))
      (F.F.proj q) := hcbd.prod_mk_space contMDiffAt_const
  have hΦs : ContMDiffAt 𝓘(ℂ, BaseModel g n × ℂ) 𝓘(ℂ, TotalModel g n) ω Φ.symm
      (cb (F.F.proj q), w) := by
    rw [hpq]
    exact h2.contMDiffAt (Φ.open_target.mem_nhds (Φ.map_source hq))
  refine gl_sub_section q (fun c => Φ.symm (cb c, w)) ?_ ?_ ?_
  · exact (hΦs.comp (F.F.proj q) hm).mdifferentiableAt le_top
  · show Φ.symm (cb (F.F.proj q), w) = q
    rw [hpq]
    exact Φ.left_inv hq
  · have ht : ∀ᶠ c in 𝓝 (F.F.proj q), (cb c, w) ∈ Φ.target :=
      hm.continuousAt.preimage_mem_nhds (Φ.open_target.mem_nhds (by
        show (cb (F.F.proj q), w) ∈ Φ.target
        rw [hpq]
        exact Φ.map_source hq))
    have hc : ∀ᶠ c in 𝓝 (F.F.proj q), c ∈ cb.source := cb.open_source.mem_nhds hqs
    filter_upwards [ht, hc] with c h3 h4
    have h5 := Φ.map_target h3
    obtain ⟨h6, h7⟩ := hbase _ h5
    rw [Φ.right_inv h3] at h7
    exact cb.injOn h6 h4 h7.symm

/-- The derivative of the projection in a node chart. -/
theorem gl_drel {b : F.B} {U : Set F.B} (N : NodeChart F b U) {p : F.T} (hp : p ∈ N.a.source)
    (u : TotalModel g n) :
    (mfderiv 𝓘(ℂ, BaseModel g n) 𝓘(ℂ, ℂ × (Fin N.k → ℂ)) N.β (F.F.proj p)
        (mfderiv 𝓘(ℂ, TotalModel g n) 𝓘(ℂ, BaseModel g n) F.F.proj p u) : ℂ × (Fin N.k → ℂ)) =
      ((N.a p).2.1 * (show ℂ × ℂ × (Fin N.k → ℂ) from
          mfderiv 𝓘(ℂ, TotalModel g n) 𝓘(ℂ, ℂ × ℂ × (Fin N.k → ℂ)) N.a p u).1 +
        (N.a p).1 * (show ℂ × ℂ × (Fin N.k → ℂ) from
          mfderiv 𝓘(ℂ, TotalModel g n) 𝓘(ℂ, ℂ × ℂ × (Fin N.k → ℂ)) N.a p u).2.1,
        (show ℂ × ℂ × (Fin N.k → ℂ) from
          mfderiv 𝓘(ℂ, TotalModel g n) 𝓘(ℂ, ℂ × ℂ × (Fin N.k → ℂ)) N.a p u).2.2) := by
  obtain ⟨q0, hq0⟩ : ∃ q0, q0 = N.a p := ⟨_, rfl⟩
  have c1 : HasFDerivAt (fun q : ℂ × ℂ × (Fin N.k → ℂ) => q.1)
      (ContinuousLinearMap.fst ℂ ℂ (ℂ × (Fin N.k → ℂ))) q0 :=
    (ContinuousLinearMap.fst ℂ ℂ (ℂ × (Fin N.k → ℂ))).hasFDerivAt
  have c2 : HasFDerivAt (fun q : ℂ × ℂ × (Fin N.k → ℂ) => q.2.1)
      ((ContinuousLinearMap.fst ℂ ℂ (Fin N.k → ℂ)).comp
        (ContinuousLinearMap.snd ℂ ℂ (ℂ × (Fin N.k → ℂ)))) q0 :=
    ((ContinuousLinearMap.fst ℂ ℂ (Fin N.k → ℂ)).comp
      (ContinuousLinearMap.snd ℂ ℂ (ℂ × (Fin N.k → ℂ)))).hasFDerivAt
  have c3 : HasFDerivAt (fun q : ℂ × ℂ × (Fin N.k → ℂ) => q.2.2)
      ((ContinuousLinearMap.snd ℂ ℂ (Fin N.k → ℂ)).comp
        (ContinuousLinearMap.snd ℂ ℂ (ℂ × (Fin N.k → ℂ)))) q0 :=
    ((ContinuousLinearMap.snd ℂ ℂ (Fin N.k → ℂ)).comp
      (ContinuousLinearMap.snd ℂ ℂ (ℂ × (Fin N.k → ℂ)))).hasFDerivAt
  have hf := (c1.mul c2).prod c3
  have had : MDifferentiableAt 𝓘(ℂ, TotalModel g n) 𝓘(ℂ, ℂ × ℂ × (Fin N.k → ℂ)) N.a p :=
    (N.holo.contMDiffAt (N.a.open_source.mem_nhds hp)).mdifferentiableAt le_top
  have hβd : MDifferentiableAt 𝓘(ℂ, BaseModel g n) 𝓘(ℂ, ℂ × (Fin N.k → ℂ)) N.β (F.F.proj p) :=
    (N.holo_β.contMDiffAt (N.β.open_source.mem_nhds (N.base p hp).1)).mdifferentiableAt le_top
  have hpd : MDifferentiableAt 𝓘(ℂ, TotalModel g n) 𝓘(ℂ, BaseModel g n) F.F.proj p :=
    (F.hol p).mdifferentiableAt le_top
  have h1 := hβd.hasMFDerivAt.comp p hpd.hasMFDerivAt
  rw [hq0] at hf
  have h2 := hf.hasMFDerivAt.comp p had.hasMFDerivAt
  have ev : (N.β ∘ F.F.proj) =ᶠ[𝓝 p]
      ((fun q : ℂ × ℂ × (Fin N.k → ℂ) => (q.1 * q.2.1, q.2.2)) ∘ N.a) := by
    have : ∀ᶠ y in 𝓝 p, y ∈ N.a.source := N.a.open_source.mem_nhds hp
    exact this.mono fun y hy => (N.base y hy).2
  have h3 := hasMFDerivAt_unique h1 (h2.congr_of_eventuallyEq ev)
  refine (congrArg (fun L => L u) h3).trans ?_
  refine Prod.ext ?_ rfl
  show (N.a p).1 * (show ℂ × ℂ × (Fin N.k → ℂ) from
          mfderiv 𝓘(ℂ, TotalModel g n) 𝓘(ℂ, ℂ × ℂ × (Fin N.k → ℂ)) N.a p u).2.1 +
      (N.a p).2.1 * (show ℂ × ℂ × (Fin N.k → ℂ) from
          mfderiv 𝓘(ℂ, TotalModel g n) 𝓘(ℂ, ℂ × ℂ × (Fin N.k → ℂ)) N.a p u).1 = _
  exact add_comm _ _

/-- The two coordinates of a node chart satisfy the neck relation on lifts. -/
theorem gl_rel {b : F.B} {U : Set F.B} (N : NodeChart F b U) {a : F.B} {v : BaseModel g n}
    {ξ : LiftVec F a} (hl : IsLift F a v ξ) {p : F.T} (hp : p ∈ N.a.source)
    (hpf : F.F.proj p = a) :
    (mfderiv 𝓘(ℂ, BaseModel g n) 𝓘(ℂ, ℂ × (Fin N.k → ℂ)) N.β a v : ℂ × (Fin N.k → ℂ)) =
      ((N.a p).2.1 * (gl_Xi N.a a ξ p).1 + (N.a p).1 * (gl_Xi N.a a ξ p).2.1,
        (gl_Xi N.a a ξ p).2.2) := by
  have h := gl_drel N hp (ξ (gl_inv a p))
  have hv : (mfderiv 𝓘(ℂ, TotalModel g n) 𝓘(ℂ, BaseModel g n) F.F.proj p (ξ (gl_inv a p)) :
      BaseModel g n) = v := by
    have h1 := hl.proj (gl_inv a p)
    rw [gl_nu_inv a p hpf] at h1
    exact h1
  refine Eq.trans ?_ h
  refine Eq.trans ?_ (congrArg (fun t : BaseModel g n => (show ℂ × (Fin N.k → ℂ) from
    mfderiv 𝓘(ℂ, BaseModel g n) 𝓘(ℂ, ℂ × (Fin N.k → ℂ)) N.β (F.F.proj p) t)) hv.symm)
  exact congrArg (fun x => (show ℂ × (Fin N.k → ℂ) from
    mfderiv 𝓘(ℂ, BaseModel g n) 𝓘(ℂ, ℂ × (Fin N.k → ℂ)) N.β x v)) hpf.symm

/-- Off the node the points of a node chart are regular. -/
theorem gl_sub_node {b : F.B} {U : Set F.B} (N : NodeChart F b U) (q : F.T) (hq : q ∈ N.a.source)
    (h : (N.a q).1 ≠ 0 ∨ (N.a q).2.1 ≠ 0) :
    Function.Surjective (mfderiv 𝓘(ℂ, TotalModel g n) 𝓘(ℂ, BaseModel g n) F.F.proj q) := by
  obtain ⟨hqs, hq1⟩ := N.base q hq
  have hβd : ContMDiffAt 𝓘(ℂ, BaseModel g n) 𝓘(ℂ, ℂ × (Fin N.k → ℂ)) ω N.β (F.F.proj q) :=
    N.holo_β.contMDiffAt (N.β.open_source.mem_nhds hqs)
  have main : ∀ P : ℂ × (Fin N.k → ℂ) → ℂ × ℂ × (Fin N.k → ℂ), ContDiffAt ℂ ω P
      (N.β (F.F.proj q)) → P (N.β (F.F.proj q)) = N.a q →
      (∀ c : ℂ × (Fin N.k → ℂ), ((P c).1 * (P c).2.1, (P c).2.2) = c) →
      Function.Surjective (mfderiv 𝓘(ℂ, TotalModel g n) 𝓘(ℂ, BaseModel g n) F.F.proj q) := by
    intro P hP h0 hPc
    have hm : ContMDiffAt 𝓘(ℂ, BaseModel g n) 𝓘(ℂ, ℂ × ℂ × (Fin N.k → ℂ)) ω
        (fun c => P (N.β c)) (F.F.proj q) := hP.contMDiffAt.comp (F.F.proj q) hβd
    have has : ContMDiffAt 𝓘(ℂ, ℂ × ℂ × (Fin N.k → ℂ)) 𝓘(ℂ, TotalModel g n) ω N.a.symm
        (P (N.β (F.F.proj q))) := by
      rw [h0]
      exact N.holo_symm.contMDiffAt (N.a.open_target.mem_nhds (N.a.map_source hq))
    refine gl_sub_section q (fun c => N.a.symm (P (N.β c))) ?_ ?_ ?_
    · exact (has.comp (F.F.proj q) hm).mdifferentiableAt le_top
    · show N.a.symm (P (N.β (F.F.proj q))) = q
      rw [h0]
      exact N.a.left_inv hq
    · have ht : ∀ᶠ c in 𝓝 (F.F.proj q), P (N.β c) ∈ N.a.target :=
        hm.continuousAt.preimage_mem_nhds (N.a.open_target.mem_nhds (by
          show P (N.β (F.F.proj q)) ∈ N.a.target
          rw [h0]
          exact N.a.map_source hq))
      have hc : ∀ᶠ c in 𝓝 (F.F.proj q), c ∈ N.β.source := N.β.open_source.mem_nhds hqs
      filter_upwards [ht, hc] with c h3 h4
      have h5 := N.a.map_target h3
      obtain ⟨h6, h7⟩ := N.base _ h5
      rw [N.a.right_inv h3, hPc] at h7
      exact N.β.injOn h6 h4 h7
  have hprod : (N.a q).1 * (N.a q).2.1 = (N.β (F.F.proj q)).1 := by rw [hq1]
  have hsnd : (N.a q).2.2 = (N.β (F.F.proj q)).2 := by rw [hq1]
  rcases h with h | h
  · refine main (fun c => ((N.a q).1, c.1 / (N.a q).1, c.2)) ?_ ?_ ?_
    · exact (contDiffAt_const.prod ((contDiffAt_fst.div_const _).prod contDiffAt_snd))
    · refine Prod.ext rfl (Prod.ext ?_ hsnd.symm)
      show (N.β (F.F.proj q)).1 / (N.a q).1 = (N.a q).2.1
      rw [← hprod, mul_div_cancel_left₀ _ h]
    · intro c
      refine Prod.ext ?_ rfl
      show (N.a q).1 * (c.1 / (N.a q).1) = c.1
      rw [mul_div_cancel₀ _ h]
  · refine main (fun c => (c.1 / (N.a q).2.1, (N.a q).2.1, c.2)) ?_ ?_ ?_
    · exact ((contDiffAt_fst.div_const _).prod (contDiffAt_const.prod contDiffAt_snd))
    · refine Prod.ext ?_ (Prod.ext rfl hsnd.symm)
      show (N.β (F.F.proj q)).1 / (N.a q).2.1 = (N.a q).1
      rw [← hprod, mul_div_cancel_right₀ _ h]
    · intro c
      refine Prod.ext ?_ rfl
      show c.1 / (N.a q).2.1 * (N.a q).2.1 = c.1
      rw [div_mul_cancel₀ _ h]

end Lift

end ImplicitAtlas.Impl.Full.XP.TerminalAnalysis.RecoveredCurveFamilies.Charts.Node.KSFamily.Openness.Limit
