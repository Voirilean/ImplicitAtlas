import ImplicitAtlas.Impl.Full.XP.TerminalAnalysis.RecoveredCurveFamilies.Charts.Node.KSFamily.Gluing.Assembly.Data

/-!
# Underlying real structures, change of the model space, and the complex structure on the
tangent bundle
-/

noncomputable section
open scoped Manifold ContDiff Topology
open Set Filter TopologicalSpace

namespace ImplicitAtlas.Impl.Full.XP.TerminalAnalysis.RecoveredCurveFamilies.Charts.Node.KSFamily.Assembly

open ImplicitAtlas.Impl.Full.XP.TerminalAnalysis.RecoveredCurveFamilies.Charts.Smooth.KSFamily.Model

section RealOfComplex

variable {E E' M M' : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] [NormedAddCommGroup E']
  [NormedSpace ℂ E'] [TopologicalSpace M] [ChartedSpace E M] [TopologicalSpace M']
  [ChartedSpace E' M']

lemma contMDiffAt_real {f : M → M'} {x : M} (h : ContMDiffAt 𝓘(ℂ, E) 𝓘(ℂ, E') ω f x) :
    ContMDiffAt 𝓘(ℝ, E) 𝓘(ℝ, E') ∞ f x := by
  rw [contMDiffAt_iff] at h ⊢
  refine ⟨h.1, ?_⟩
  have h2 := h.2
  simp only [modelWithCornersSelf_coe, range_id, contDiffWithinAt_univ] at h2 ⊢
  exact (h2.restrict_scalars ℝ).of_le le_top

lemma contMDiff_real {f : M → M'} (h : ContMDiff 𝓘(ℂ, E) 𝓘(ℂ, E') ω f) :
    ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, E') ∞ f := fun x => contMDiffAt_real (h x)

variable (E M) in
lemma isManifold_real [IsManifold 𝓘(ℂ, E) ω M] : IsManifold 𝓘(ℝ, E) ∞ M := by
  refine manifold_of_transition fun e he e' he' z hz hy => ?_
  have h1 : ContMDiffAt 𝓘(ℂ, E) 𝓘(ℂ, E) ω e.symm z :=
    (contMDiffOn_symm_of_mem_maximalAtlas (IsManifold.subset_maximalAtlas he)).contMDiffAt
      (e.open_target.mem_nhds hz)
  have h2 : ContMDiffAt 𝓘(ℂ, E) 𝓘(ℂ, E) ω e' (e.symm z) :=
    (contMDiffOn_of_mem_maximalAtlas (IsManifold.subset_maximalAtlas he')).contMDiffAt
      (e'.open_source.mem_nhds hy)
  have h3 := h2.comp z h1
  exact ((contMDiffAt_iff_contDiffAt.1 h3).restrict_scalars ℝ).of_le le_top

end RealOfComplex

/-! ### Changing the model space along a continuous linear equivalence -/

section Rechart

variable {E F : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] [NormedAddCommGroup F]
  [NormedSpace ℂ F]

/-- The same space, charted in an isomorphic model. -/
def Re (_ : E ≃L[ℂ] F) (T : Type) : Type := T

variable (Λ : E ≃L[ℂ] F) (T : Type) [TopologicalSpace T]

instance : TopologicalSpace (Re Λ T) := inferInstanceAs (TopologicalSpace T)

instance [T2Space T] : T2Space (Re Λ T) := inferInstanceAs (T2Space T)

variable [ChartedSpace E T]

instance : ChartedSpace F (Re Λ T) where
  atlas := (fun e : PartialHomeomorph T E => e.transHomeomorph Λ.toHomeomorph) '' atlas E T
  chartAt x := (chartAt E (show T from x)).transHomeomorph Λ.toHomeomorph
  mem_chart_source x := mem_chart_source E (show T from x)
  chart_mem_atlas x := mem_image_of_mem _ (chart_mem_atlas E (show T from x))

instance [IsManifold 𝓘(ℂ, E) ω T] : IsManifold 𝓘(ℂ, F) ω (Re Λ T) := by
  refine manifold_of_transition ?_
  rintro _ ⟨f, hf, rfl⟩ _ ⟨f', hf', rfl⟩ z hz hy
  have h1 : ContMDiffAt 𝓘(ℂ, E) 𝓘(ℂ, E) ω f.symm (Λ.symm z) :=
    (contMDiffOn_symm_of_mem_maximalAtlas (IsManifold.subset_maximalAtlas hf)).contMDiffAt
      (f.open_target.mem_nhds hz)
  have h2 : ContMDiffAt 𝓘(ℂ, E) 𝓘(ℂ, E) ω f' (f.symm (Λ.symm z)) :=
    (contMDiffOn_of_mem_maximalAtlas (IsManifold.subset_maximalAtlas hf')).contMDiffAt
      (f'.open_source.mem_nhds hy)
  have h3 := contMDiffAt_iff_contDiffAt.1 (h2.comp (Λ.symm z) h1)
  exact Λ.contDiff.contDiffAt.comp z (h3.comp z Λ.symm.contDiff.contDiffAt)

instance [IsManifold 𝓘(ℂ, E) ω T] : IsManifold 𝓘(ℝ, F) ∞ (Re Λ T) := isManifold_real F (Re Λ T)

variable [IsManifold 𝓘(ℂ, E) ω T]

lemma toRe_hol : ContMDiff 𝓘(ℂ, E) 𝓘(ℂ, F) ω (fun x : T => (show Re Λ T from x)) := by
  intro x
  have h1 : ContMDiffAt 𝓘(ℂ, E) 𝓘(ℂ, E) ω (chartAt E x) x :=
    (contMDiffOn_chart (I := 𝓘(ℂ, E)) (x := x)).contMDiffAt
      ((chartAt E x).open_source.mem_nhds (mem_chart_source E x))
  have h2 : ContMDiffAt 𝓘(ℂ, E) 𝓘(ℂ, F) ω (fun y => Λ (chartAt E x y)) x :=
    Λ.contDiff.contMDiff.contMDiffAt.comp x h1
  have h3 : ContMDiffAt 𝓘(ℂ, F) 𝓘(ℂ, F) ω (chartAt F (show Re Λ T from x)).symm
      (Λ (chartAt E x x)) := by
    refine (contMDiffOn_chart_symm (I := 𝓘(ℂ, F)) (x := (show Re Λ T from x))).contMDiffAt
      ((chartAt F (show Re Λ T from x)).open_target.mem_nhds ?_)
    show Λ.symm (Λ (chartAt E x x)) ∈ (chartAt E x).target
    rw [Λ.symm_apply_apply]
    exact (chartAt E x).map_source (mem_chart_source E x)
  refine (ContMDiffAt.comp (g := (chartAt F (show Re Λ T from x)).symm)
    (f := fun y => Λ (chartAt E x y)) x h3 h2).congr_of_eventuallyEq ?_
  filter_upwards [(chartAt E x).open_source.mem_nhds (mem_chart_source E x)] with y hy
  show (show Re Λ T from y) = (show Re Λ T from (chartAt E x).symm (Λ.symm (Λ (chartAt E x y))))
  rw [Λ.symm_apply_apply, (chartAt E x).left_inv hy]

lemma ofRe_hol : ContMDiff 𝓘(ℂ, F) 𝓘(ℂ, E) ω (fun x : Re Λ T => (show T from x)) := by
  intro x
  set x0 : T := show T from x with hx0
  have hs : x ∈ (chartAt F x).source := mem_chart_source F x
  have h1 : ContMDiffAt 𝓘(ℂ, F) 𝓘(ℂ, F) ω (chartAt F x) x :=
    (contMDiffOn_chart (I := 𝓘(ℂ, F)) (x := x)).contMDiffAt ((chartAt F x).open_source.mem_nhds hs)
  have h2 : ContMDiffAt 𝓘(ℂ, F) 𝓘(ℂ, E) ω (fun y => Λ.symm (chartAt F x y)) x :=
    Λ.symm.contDiff.contMDiff.contMDiffAt.comp x h1
  have h3 : ContMDiffAt 𝓘(ℂ, E) 𝓘(ℂ, E) ω (chartAt E x0).symm (Λ.symm (chartAt F x x)) := by
    have e : Λ.symm (chartAt F x x) = chartAt E x0 x0 := Λ.symm_apply_apply _
    rw [e]
    exact (contMDiffOn_chart_symm (I := 𝓘(ℂ, E)) (x := x0)).contMDiffAt
      ((chartAt E x0).open_target.mem_nhds ((chartAt E x0).map_source (mem_chart_source E x0)))
  refine (ContMDiffAt.comp (g := (chartAt E x0).symm)
    (f := fun y => Λ.symm (chartAt F x y)) x h3 h2).congr_of_eventuallyEq ?_
  filter_upwards [(chartAt F x).open_source.mem_nhds hs] with y hy
  show (show T from y) = (chartAt E x0).symm (Λ.symm (Λ (chartAt E x0 (show T from y))))
  rw [Λ.symm_apply_apply, (chartAt E x0).left_inv (show (show T from y) ∈ (chartAt E x0).source
    from hy)]

end Rechart

/-! ### Multiplication by `i` on the tangent bundle of a complex manifold -/

section Jbundle

variable {E M : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] [TopologicalSpace M]
  [ChartedSpace E M] [IsManifold 𝓘(ℂ, E) ω M] [IsManifold 𝓘(ℝ, E) ∞ M]

/-- Multiplication by `i` on the tangent bundle. -/
def jbundle (p : TangentBundle 𝓘(ℝ, E) M) : TangentBundle 𝓘(ℝ, E) M :=
  ⟨p.proj, Complex.I • (show E from p.snd)⟩

lemma contMDiff_jbundle : ContMDiff (𝓘(ℝ, E)).tangent (𝓘(ℝ, E)).tangent ∞
    (jbundle (E := E) (M := M)) := by
  intro p0
  rw [Bundle.contMDiffAt_totalSpace]
  refine ⟨(Bundle.contMDiff_proj (IB := 𝓘(ℝ, E))
    (TangentSpace 𝓘(ℝ, E) : M → Type)).contMDiffAt, ?_⟩
  have hid := ((Bundle.contMDiffAt_totalSpace (IB := 𝓘(ℝ, E)) (IM := (𝓘(ℝ, E)).tangent) (n := ∞)
    (fun p : TangentBundle 𝓘(ℝ, E) M => p) p0).1 (contMDiffAt_id (x := p0))).2
  set J : E →L[ℝ] E := (Complex.I • ContinuousLinearMap.id ℂ E).restrictScalars ℝ with hJ
  refine (J.contMDiff.contMDiffAt.comp p0 hid).congr_of_eventuallyEq ?_
  have ho : ∀ᶠ p : TangentBundle 𝓘(ℝ, E) M in 𝓝 p0, p.proj ∈ (chartAt E p0.proj).source :=
    (FiberBundle.continuous_proj _ _).continuousAt.preimage_mem_nhds
      ((chartAt E p0.proj).open_source.mem_nhds (mem_chart_source E p0.proj))
  filter_upwards [ho] with p hp
  set c := p.proj with hc
  have hc1 : c ∈ (chartAt E c).source := mem_chart_source E c
  set f : E → E := fun x => chartAt E p0.proj ((chartAt E c).symm x) with hf
  have key : ∀ v : E,
      (trivializationAt E (TangentSpace 𝓘(ℝ, E) : M → Type) p0.proj ⟨c, v⟩).2 =
      (show E from fderiv ℝ f (chartAt E c c) v) := by
    intro v
    have h : (trivializationAt E (TangentSpace 𝓘(ℝ, E) : M → Type) p0.proj ⟨c, v⟩).2 =
        (show E from fderivWithin ℝ f (range (𝓘(ℝ, E))) (chartAt E c c) v) := rfl
    rw [h, modelWithCornersSelf_coe, range_id, fderivWithin_univ]
  have ht : DifferentiableAt ℂ f (chartAt E c c) := by
    have h1 : ContMDiffAt 𝓘(ℂ, E) 𝓘(ℂ, E) ω (chartAt E c).symm (chartAt E c c) :=
      (contMDiffOn_chart_symm (I := 𝓘(ℂ, E)) (x := c)).contMDiffAt
        ((chartAt E c).open_target.mem_nhds ((chartAt E c).map_source hc1))
    have h2 : ContMDiffAt 𝓘(ℂ, E) 𝓘(ℂ, E) ω (chartAt E p0.proj)
        ((chartAt E c).symm (chartAt E c c)) := by
      rw [(chartAt E c).left_inv hc1]
      exact (contMDiffOn_chart (I := 𝓘(ℂ, E)) (x := p0.proj)).contMDiffAt
        ((chartAt E p0.proj).open_source.mem_nhds hp)
    exact (contMDiffAt_iff_contDiffAt.1 (h2.comp (chartAt E c c) h1)).differentiableAt le_top
  have hd : fderiv ℝ f (chartAt E c c) = (fderiv ℂ f (chartAt E c c)).restrictScalars ℝ :=
    (ht.hasFDerivAt.restrictScalars ℝ).fderiv
  show (trivializationAt E (TangentSpace 𝓘(ℝ, E) : M → Type) p0.proj
        ⟨c, Complex.I • (show E from p.snd)⟩).2 =
    Complex.I • (trivializationAt E (TangentSpace 𝓘(ℝ, E) : M → Type) p0.proj ⟨c, p.snd⟩).2
  rw [key, key, hd]
  exact (fderiv ℂ f (chartAt E c c)).map_smul Complex.I _

end Jbundle

end ImplicitAtlas.Impl.Full.XP.TerminalAnalysis.RecoveredCurveFamilies.Charts.Node.KSFamily.Assembly
