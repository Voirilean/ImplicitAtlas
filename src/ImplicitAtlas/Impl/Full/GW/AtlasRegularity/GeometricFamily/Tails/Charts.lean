import Mathlib

/-!
# Chart lemmas for the tail estimates

Smoothness of holomorphic maps for the underlying real charts, smoothness into a finite
product of manifolds, the chart representative of a smooth family of tangent vectors, and the
chart representative of a logarithm field written in a moving frame.
-/

noncomputable section

open Set Filter Metric Bundle
open scoped Topology Manifold ContDiff

namespace ImplicitAtlas.Impl.Full.GW.AtlasRegularity.GeometricFamily.Tails

section Holomorphic

variable {E F M N : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    [NormedAddCommGroup F] [NormedSpace ℂ F]
    [TopologicalSpace M] [ChartedSpace E M] [TopologicalSpace N] [ChartedSpace F N]

theorem contMDiffAt_real_of_hol {f : M → N} {x : M}
    (hf : ContMDiffAt 𝓘(ℂ, E) 𝓘(ℂ, F) ω f x) :
    ContMDiffAt 𝓘(ℝ, E) 𝓘(ℝ, F) ∞ f x := by
  have h := (contMDiffAt_iff.mp hf).2
  have h' : ContDiffAt ℂ ω (writtenInExtChartAt 𝓘(ℂ, E) 𝓘(ℂ, F) x f)
      (extChartAt 𝓘(ℂ, E) x x) := by
    simpa [modelWithCornersSelf_coe, range_id, contDiffWithinAt_univ] using h
  have h'' : ContDiffAt ℝ ∞ (writtenInExtChartAt 𝓘(ℝ, E) 𝓘(ℝ, F) x f)
      (extChartAt 𝓘(ℝ, E) x x) := (h'.restrict_scalars ℝ).of_le le_top
  refine contMDiffAt_iff.mpr ⟨hf.continuousAt, ?_⟩
  exact h''.contDiffWithinAt

theorem contMDiffOn_real_of_hol {f : M → N} {s : Set M} (hs : IsOpen s)
    (hf : ContMDiffOn 𝓘(ℂ, E) 𝓘(ℂ, F) ω f s) : ContMDiffOn 𝓘(ℝ, E) 𝓘(ℝ, F) ∞ f s :=
  fun _ hx => (contMDiffAt_real_of_hol (hf.contMDiffAt (hs.mem_nhds hx))).contMDiffWithinAt

end Holomorphic

theorem mfderiv_hol_mul_I {S : Type*} [TopologicalSpace S] [ChartedSpace ℂ S]
    {f : ℂ → S} {z₀ : ℂ} (hf : ContMDiffAt 𝓘(ℂ, ℂ) 𝓘(ℂ, ℂ) ω f z₀) (w : ℂ) :
    (show ℂ from mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) f z₀
        (show TangentSpace 𝓘(ℝ, ℂ) z₀ from Complex.I * w)) =
      Complex.I * (show ℂ from mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) f z₀
        (show TangentSpace 𝓘(ℝ, ℂ) z₀ from w)) := by
  have hcd : ContDiffAt ℂ ω (writtenInExtChartAt 𝓘(ℂ, ℂ) 𝓘(ℂ, ℂ) z₀ f) z₀ := by
    have h := (contMDiffAt_iff.mp hf).2
    simpa [modelWithCornersSelf_coe, range_id, contDiffWithinAt_univ, extChartAt_model_space_eq_id]
      using h
  have hdiff_c : DifferentiableAt ℂ (writtenInExtChartAt 𝓘(ℂ, ℂ) 𝓘(ℂ, ℂ) z₀ f) z₀ :=
    hcd.differentiableAt (by simp)
  have hmd_r : MDifferentiableAt 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) f z₀ := by
    refine ⟨hf.continuousAt.continuousWithinAt, ?_⟩
    simpa [modelWithCornersSelf_coe, range_id, extChartAt_model_space_eq_id] using
      (hdiff_c.restrictScalars ℝ).differentiableWithinAt
  let L : ℂ →L[ℝ] ℂ := mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) f z₀
  have hmf : L = (fderiv ℂ (writtenInExtChartAt 𝓘(ℂ, ℂ) 𝓘(ℂ, ℂ) z₀ f) z₀).restrictScalars ℝ := by
    change mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) f z₀ = _
    rw [mfderiv, if_pos hmd_r]
    simpa [modelWithCornersSelf_coe, range_id, fderivWithin_univ, extChartAt_model_space_eq_id] using
      (hdiff_c.hasFDerivAt.restrictScalars ℝ).fderiv
  have h1 : L (Complex.I * w) =
      (fderiv ℂ (writtenInExtChartAt 𝓘(ℂ, ℂ) 𝓘(ℂ, ℂ) z₀ f) z₀).restrictScalars ℝ (Complex.I * w) :=
    congrArg (fun T : ℂ →L[ℝ] ℂ => T (Complex.I * w)) hmf
  have h2 : L w =
      (fderiv ℂ (writtenInExtChartAt 𝓘(ℂ, ℂ) 𝓘(ℂ, ℂ) z₀ f) z₀).restrictScalars ℝ w :=
    congrArg (fun T : ℂ →L[ℝ] ℂ => T w) hmf
  change L (Complex.I * w) = Complex.I * L w
  rw [h1, h2]
  change fderiv ℂ (writtenInExtChartAt 𝓘(ℂ, ℂ) 𝓘(ℂ, ℂ) z₀ f) z₀ (Complex.I • w) =
    Complex.I • fderiv ℂ (writtenInExtChartAt 𝓘(ℂ, ℂ) 𝓘(ℂ, ℂ) z₀ f) z₀ w
  exact map_smul _ Complex.I w

/-- A map into a finite product of copies of a manifold is smooth if its components are. -/
theorem contMDiffAt_pi_self {ι : Type*} [Fintype ι] {E F N M : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F]
    [TopologicalSpace N] [ChartedSpace E N] [TopologicalSpace M] [ChartedSpace F M]
    {f : N → ι → M} {x : N} (hf : ∀ i, ContMDiffAt 𝓘(ℝ, E) 𝓘(ℝ, F) ∞ (fun n => f n i) x) :
    ContMDiffAt 𝓘(ℝ, E) (ModelWithCorners.pi (fun _ : ι => 𝓘(ℝ, F))) ∞ f x := by
  rw [contMDiffAt_iff]
  refine ⟨continuousAt_pi.2 fun i => (hf i).continuousAt, ?_⟩
  refine contDiffWithinAt_pi.2 fun i => ?_
  exact (contMDiffAt_iff.mp (hf i)).2

section Vectors

variable {V X : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [TopologicalSpace X]
    [ChartedSpace V X] [IsManifold 𝓘(ℝ, V) ∞ X]

/-- The chart components of a smooth family of tangent vectors are smooth. -/
theorem contDiffOn_chartVec {c : PartialHomeomorph X V}
    (hc : c ∈ IsManifold.maximalAtlas 𝓘(ℝ, V) ∞ X)
    {N : Type*} [NormedAddCommGroup N] [NormedSpace ℝ N] {F : N → TangentBundle 𝓘(ℝ, V) X}
    {s : Set N} (hs : IsOpen s) (hF : ContMDiffOn 𝓘(ℝ, N) 𝓘(ℝ, V).tangent ∞ F s)
    (hm : ∀ n ∈ s, (F n).proj ∈ c.source) :
    ContDiffOn ℝ ∞
      (fun n => (show V from mfderiv 𝓘(ℝ, V) 𝓘(ℝ, V) c (F n).proj (F n).snd)) s := by
  have hc_smooth : ContMDiffOn 𝓘(ℝ, V) 𝓘(ℝ, V) ∞ c c.source :=
    contMDiffOn_of_mem_maximalAtlas hc
  have ht : ContMDiffOn 𝓘(ℝ, V).tangent 𝓘(ℝ, V).tangent ∞
      (tangentMap 𝓘(ℝ, V) 𝓘(ℝ, V) c) (Bundle.TotalSpace.proj ⁻¹' c.source) :=
    (hc_smooth.contMDiffOn_tangentMapWithin (m := ∞) (by simp) c.open_source.uniqueMDiffOn).congr
      (fun v hv => by
        simp only [tangentMap, tangentMapWithin]
        congr 1
        rw [mfderivWithin_eq_mfderiv (c.open_source.uniqueMDiffWithinAt hv)
          ((hc_smooth.mdifferentiableOn (by simp)).mdifferentiableAt (c.open_source.mem_nhds hv))])
  have h1 := ht.comp hF (fun n hn => hm n hn)
  have h2 := (contMDiff_tangentBundleModelSpaceHomeomorph
    (I := 𝓘(ℝ, V)) (n := ⊤)).comp_contMDiffOn h1
  rw [← modelWithCornersSelf_prod] at h2
  exact (contDiff_snd.comp_contDiffOn h2.contDiffOn).congr (fun _ _ => rfl)

end Vectors

section Field

variable {V R X P : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
    [NormedAddCommGroup R] [NormedSpace ℝ R] [FiniteDimensional ℝ R]
    [NormedAddCommGroup P] [NormedSpace ℝ P]
    [TopologicalSpace X] [ChartedSpace V X] [IsManifold 𝓘(ℝ, V) ∞ X]

/-- The domain on which the logarithm field has a chart representative. -/
def fieldDom (φ : PartialHomeomorph X V) (target : Set (X × X)) (y0 : P → X) (s : Set P) :
    Set (P × V) :=
  {q | q.1 ∈ s ∧ y0 q.1 ∈ φ.source ∧ q.2 ∈ φ.target ∧ (y0 q.1, φ.symm q.2) ∈ target}

/-- The field `frame (log (y0 z) (φ⁻¹ ξ))` is a smooth function of `(z, ξ)`. -/
theorem contDiffOn_field {φ : PartialHomeomorph X V}
    (hφ : φ ∈ IsManifold.maximalAtlas 𝓘(ℝ, V) ∞ X) (lg : X → X → V)
    {target : Set (X × X)} (htarget : IsOpen target)
    (hlg : ContMDiffOn (𝓘(ℝ, V).prod 𝓘(ℝ, V)) 𝓘(ℝ, V).tangent ∞
      (fun z : X × X => (⟨z.1, lg z.1 z.2⟩ : TangentBundle 𝓘(ℝ, V) X)) target)
    {y0 : P → X} {s : Set P} (hs : IsOpen s) (frame : P → V ≃ₗ[ℝ] R)
    (hΨ : ContMDiffOn 𝓘(ℝ, P × R) 𝓘(ℝ, V).tangent ∞
      (fun t : P × R => (⟨y0 t.1, (frame t.1).symm t.2⟩ : TangentBundle 𝓘(ℝ, V) X))
      (s ×ˢ univ)) :
    ContMDiffOn 𝓘(ℝ, P) 𝓘(ℝ, V) ∞ y0 s ∧ IsOpen (fieldDom φ target y0 s) ∧
      ContDiffOn ℝ ∞ (fun q : P × V => frame q.1 (lg (y0 q.1) (φ.symm q.2)))
        (fieldDom φ target y0 s) := by
  have hy0 : ContMDiffOn 𝓘(ℝ, P) 𝓘(ℝ, V) ∞ y0 s := by
    have hin : ContMDiff 𝓘(ℝ, P) 𝓘(ℝ, P × R) ∞ (fun z : P => (z, (0 : R))) :=
      (contDiff_id.prod contDiff_const).contMDiff
    have h := hΨ.comp hin.contMDiffOn (s := s) (fun z hz => ⟨hz, mem_univ _⟩)
    exact (contMDiff_proj (TangentSpace 𝓘(ℝ, V))).comp_contMDiffOn h
  have hfst : ContinuousOn (fun q : P × V => y0 q.1)
      (s ×ˢ (univ : Set V)) :=
    hy0.continuousOn.comp continuous_fst.continuousOn (fun q hq => hq.1)
  have hA : IsOpen ((s ×ˢ (univ : Set V)) ∩ (fun q : P × V => y0 q.1) ⁻¹' φ.source) :=
    hfst.isOpen_inter_preimage (hs.prod isOpen_univ) φ.open_source
  set A : Set (P × V) :=
    ((s ×ˢ (univ : Set V)) ∩ (fun q : P × V => y0 q.1) ⁻¹' φ.source) ∩
      (univ ×ˢ φ.target) with hAdef
  have hAo : IsOpen A := hA.inter (isOpen_univ.prod φ.open_target)
  have hpair : ContinuousOn (fun q : P × V => (y0 q.1, φ.symm q.2)) A := by
    refine ContinuousOn.prod ?_ ?_
    · exact hfst.mono (fun q hq => hq.1.1)
    · exact φ.continuousOn_symm.comp continuous_snd.continuousOn (fun q hq => hq.2.2)
  have hUeq : fieldDom φ target y0 s = A ∩ (fun q : P × V => (y0 q.1, φ.symm q.2)) ⁻¹' target := by
    ext q
    simp only [fieldDom, hAdef, mem_setOf_eq, mem_inter_iff, mem_prod, mem_univ, mem_preimage,
      and_true, true_and]
    tauto
  have hU : IsOpen (fieldDom φ target y0 s) := by
    rw [hUeq]; exact hpair.isOpen_inter_preimage hAo htarget
  refine ⟨hy0, hU, ?_⟩
  set U := fieldDom φ target y0 s with hUdef
  have hUs : ∀ q ∈ U, q.1 ∈ s := fun q hq => hq.1
  have hy1 : ContMDiffOn 𝓘(ℝ, P × V) 𝓘(ℝ, V) ∞ (fun q : P × V => y0 q.1) U :=
    hy0.comp (contDiff_fst.contMDiff.contMDiffOn) (fun q hq => hq.1)
  have hy2 : ContMDiffOn 𝓘(ℝ, P × V) 𝓘(ℝ, V) ∞ (fun q : P × V => φ.symm q.2) U :=
    (contMDiffOn_symm_of_mem_maximalAtlas hφ).comp (contDiff_snd.contMDiff.contMDiffOn)
      (fun q hq => hq.2.2.1)
  have hF : ContMDiffOn 𝓘(ℝ, P × V) 𝓘(ℝ, V).tangent ∞
      (fun q : P × V => (⟨y0 q.1, lg (y0 q.1) (φ.symm q.2)⟩ : TangentBundle 𝓘(ℝ, V) X)) U :=
    hlg.comp (hy1.prod_mk hy2) (fun q hq => hq.2.2.2)
  have hlam := contDiffOn_chartVec hφ hU hF (fun q hq => hq.2.1)
  set s' : Set P := s ∩ y0 ⁻¹' φ.source with hs'def
  have hs' : IsOpen s' := hy0.continuousOn.isOpen_inter_preimage hs φ.open_source
  let M : P → R →L[ℝ] V := fun z =>
    (show V →L[ℝ] V from mfderiv 𝓘(ℝ, V) 𝓘(ℝ, V) φ (y0 z)).comp
      (LinearMap.toContinuousLinearMap ((frame z).symm : R →ₗ[ℝ] V))
  have hM : ContDiffOn ℝ ∞ M s' := by
    refine contDiffOn_clm_apply.2 fun v => ?_
    have hin : ContMDiff 𝓘(ℝ, P) 𝓘(ℝ, P × R) ∞ (fun z : P => (z, v)) :=
      (contDiff_id.prod contDiff_const).contMDiff
    have h := hΨ.comp hin.contMDiffOn (s := s') (fun z hz => ⟨hz.1, mem_univ _⟩)
    exact contDiffOn_chartVec hφ hs' h (fun z hz => hz.2)
  have hMinv : ∀ z ∈ s', ∃ e : R ≃L[ℝ] V, (e : R →L[ℝ] V) = M z := by
    intro z hz
    have hmd_c : MDifferentiableAt 𝓘(ℝ, V) 𝓘(ℝ, V) φ (y0 z) :=
      ((contMDiffOn_of_mem_maximalAtlas hφ).mdifferentiableOn (by simp)).mdifferentiableAt
        (φ.open_source.mem_nhds hz.2)
    have hmd_cs : MDifferentiableAt 𝓘(ℝ, V) 𝓘(ℝ, V) φ.symm (φ (y0 z)) :=
      ((contMDiffOn_symm_of_mem_maximalAtlas hφ).mdifferentiableOn (by simp)).mdifferentiableAt
        (φ.open_target.mem_nhds (φ.map_source hz.2))
    have hev : (φ.symm ∘ φ) =ᶠ[𝓝 (y0 z)] id :=
      Filter.eventually_of_mem (φ.open_source.mem_nhds hz.2) (fun x hx => φ.left_inv hx)
    have hcomp : (mfderiv 𝓘(ℝ, V) 𝓘(ℝ, V) φ.symm (φ (y0 z))).comp
        (mfderiv 𝓘(ℝ, V) 𝓘(ℝ, V) φ (y0 z)) =
        ContinuousLinearMap.id ℝ (TangentSpace 𝓘(ℝ, V) (y0 z)) := by
      rw [← mfderiv_comp (y0 z) hmd_cs hmd_c]
      simpa [mfderiv_id] using hev.mfderiv_eq (I := 𝓘(ℝ, V)) (I' := 𝓘(ℝ, V))
    have hinj0 : Function.Injective
        (show V →L[ℝ] V from mfderiv 𝓘(ℝ, V) 𝓘(ℝ, V) φ (y0 z)) := by
      refine Function.LeftInverse.injective
        (g := (show V →L[ℝ] V from mfderiv 𝓘(ℝ, V) 𝓘(ℝ, V) φ.symm (φ (y0 z)))) ?_
      intro a
      exact DFunLike.congr_fun hcomp a
    have hinj : Function.Injective (M z).toLinearMap := by
      intro a b hab
      exact (frame z).symm.injective (hinj0 hab)
    have hfr : Module.finrank ℝ R = Module.finrank ℝ V := ((frame z).finrank_eq).symm
    have hsurj : Function.Surjective (M z).toLinearMap :=
      (LinearMap.injective_iff_surjective_of_finrank_eq_finrank hfr).1 hinj
    exact ⟨(LinearEquiv.ofBijective (M z).toLinearMap ⟨hinj, hsurj⟩).toContinuousLinearEquiv,
      ContinuousLinearMap.ext fun _ => rfl⟩
  haveI : CompleteSpace R := FiniteDimensional.complete ℝ R
  have hinv : ContDiffOn ℝ ∞ (fun z => ContinuousLinearMap.inverse (M z)) s' := by
    intro z hz
    obtain ⟨e, he⟩ := hMinv z hz
    have h1 : ContDiffAt ℝ ∞ (ContinuousLinearMap.inverse : (R →L[ℝ] V) → V →L[ℝ] R) (M z) := by
      rw [← he]; exact contDiffAt_map_inverse e
    exact (h1.comp z (hM.contDiffAt (hs'.mem_nhds hz))).contDiffWithinAt
  have hinvU : ContDiffOn ℝ ∞ (fun q : P × V => ContinuousLinearMap.inverse (M q.1)) U :=
    hinv.comp contDiff_fst.contDiffOn (fun q hq => ⟨hq.1, hq.2.1⟩)
  refine (hinvU.clm_apply hlam).congr fun q hq => ?_
  obtain ⟨e, he⟩ := hMinv q.1 ⟨hq.1, hq.2.1⟩
  have h2 : (show V from mfderiv 𝓘(ℝ, V) 𝓘(ℝ, V) φ (y0 q.1) (lg (y0 q.1) (φ.symm q.2))) =
      e (frame q.1 (lg (y0 q.1) (φ.symm q.2))) := by
    have h3 : M q.1 (frame q.1 (lg (y0 q.1) (φ.symm q.2))) =
        (show V from mfderiv 𝓘(ℝ, V) 𝓘(ℝ, V) φ (y0 q.1) (lg (y0 q.1) (φ.symm q.2))) := by
      show (show V →L[ℝ] V from mfderiv 𝓘(ℝ, V) 𝓘(ℝ, V) φ (y0 q.1))
        ((frame q.1).symm (frame q.1 (lg (y0 q.1) (φ.symm q.2)))) = _
      rw [LinearEquiv.symm_apply_apply]
      rfl
    rw [← h3, ← he]
    rfl
  show frame q.1 (lg (y0 q.1) (φ.symm q.2)) =
    ContinuousLinearMap.inverse (M q.1)
      (show V from mfderiv 𝓘(ℝ, V) 𝓘(ℝ, V) φ (y0 q.1) (lg (y0 q.1) (φ.symm q.2)))
  rw [h2, ← he, ContinuousLinearMap.inverse_equiv]
  exact (e.symm_apply_apply _).symm

end Field

end ImplicitAtlas.Impl.Full.GW.AtlasRegularity.GeometricFamily.Tails
