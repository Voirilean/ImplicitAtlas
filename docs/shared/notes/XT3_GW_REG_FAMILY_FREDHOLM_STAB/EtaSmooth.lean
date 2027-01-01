import ImplicitAtlas.Impl.Full.GW.VerticalRegularity.Charts
import ImplicitAtlas.Impl.Full.GW.AtlasRegularity.Change.Down.Inclusion.PlaneEmbed
import ImplicitAtlas.Specs.Full.GW.AtlasFamily
import Mathlib.Geometry.Manifold.MFDeriv.Atlas
import Mathlib.Geometry.Manifold.VectorBundle.Tangent

/-! Scratch: a model target element is a finite order smooth anti-linear form. -/

noncomputable section

open scoped Manifold ContDiff Topology ENNReal
open Set Filter Bundle
open ImplicitAtlas.Full ImplicitAtlas.Full.GW ImplicitAtlas.Full.GW.AtlasFamily
open ImplicitAtlas.Full.DM ImplicitAtlas.Full.EL ImplicitAtlas.Full.AN

namespace ImplicitAtlas.Impl.Full.GW.AtlasRegularity.GeometricFamily.Fredholm.Stabilization.EtaSmooth

set_option maxHeartbeats 2000000
set_option synthInstance.maxHeartbeats 200000

section

variable {gg nn : ℕ} {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V]
  {X : Type} [TopologicalSpace X] [ChartedSpace V X] {W : ClosedSymplectic V X}
  {atlas : ThickeningAtlas} {J : TameJ W} {β : H₂ X}
  {ι : Type} [Fintype ι] {α : ι → ThickeningDatum gg nn atlas J}

/-- Frame components of a model target element are smooth on the cores. -/
lemma comp_smooth {a : ThickenedMap J β α} {k l : ℕ} (M : Vertical.Model a k 2)
    (hl : l + 3 ≤ k) (y : M.Y) (d : Fin 2) (i : Fin M.H.count) :
    ContDiffOn ℝ (l : WithTop ℕ∞) (fun x => fun j => M.H.target (M.η y) d i j x) (M.H.core i) := by
  have h := (M.target (M.η y)).mp ⟨y, rfl⟩
  refine contDiffOn_pi.mpr fun j => ?_
  obtain ⟨hs, hc⟩ := h.2 d i j
  refine ImplicitAtlas.Impl.Full.GW.AtlasRegularity.Change.Down.Inclusion.contDiffOn_of_isChartSobolev_two
    (M.H.isOpen i) (k₀ := k-1) (by omega) ?_ hc
  rwa [ENNReal.ofReal_ofNat] at hs

/-- A model target element is a `C^l` section over the tangent bundle of the normalization. -/
lemma section_smooth {a : ThickenedMap J β α} {k l : ℕ} (M : Vertical.Model a k 2)
    (hl : l + 3 ≤ k) (y : M.Y) :
    letI := J.ac.manifold
    letI : IsManifold 𝓘(ℝ,ℂ) ∞ a.domain.curve.N := a.domain.curve.surface.smooth
    ContMDiff 𝓘(ℝ,ℂ).tangent 𝓘(ℝ,V).tangent (l : WithTop ℕ∞)
      (fun t : TangentBundle 𝓘(ℝ,ℂ) a.domain.curve.N =>
        (⟨a.u (a.domain.curve.ν t.proj), M.η y t.proj t.snd⟩ : TangentBundle 𝓘(ℝ,V) X)) := by
  letI := J.ac.manifold
  letI : IsManifold 𝓘(ℝ,ℂ) ∞ a.domain.curve.N := a.domain.curve.surface.smooth
  intro t0
  obtain ⟨i, hi, hc⟩ := M.H.covers t0.proj
  have hfit : ∀ z ∈ (M.H.coord i).source, M.H.coord i z ∈ M.H.core i →
      a.u (a.domain.curve.ν z) ∈ (chartAt V (M.H.center i)).source := by
    intro z hz hzc
    have := M.H.fits i (M.H.coord i z) (subset_closure hzc)
    rwa [(M.H.coord i).left_inv hz] at this
  have hbase : ContMDiffAt 𝓘(ℝ,ℂ).tangent 𝓘(ℝ,V) (l : WithTop ℕ∞)
      (fun t : TangentBundle 𝓘(ℝ,ℂ) a.domain.curve.N => a.u (a.domain.curve.ν t.proj)) t0 :=
    ((a.smooth.of_le (by exact_mod_cast le_top)).comp (contMDiff_proj _)).contMDiffAt
  let e := trivializationAt V (TangentSpace 𝓘(ℝ,V) : X → Type _) (M.H.center i)
  have he : (⟨a.u (a.domain.curve.ν t0.proj), M.η y t0.proj t0.snd⟩ : TangentBundle 𝓘(ℝ,V) X)
      ∈ e.source := by
    rw [e.mem_source]
    show a.u (a.domain.curve.ν t0.proj) ∈ e.baseSet
    rw [TangentBundle.trivializationAt_baseSet]
    exact hfit _ hi hc
  refine (e.contMDiffAt_iff
    (f := fun t : TangentBundle 𝓘(ℝ,ℂ) a.domain.curve.N =>
      (⟨a.u (a.domain.curve.ν t.proj), M.η y t.proj t.snd⟩ : TangentBundle 𝓘(ℝ,V) X))
    (x₀ := t0) he).mpr ⟨hbase, ?_⟩
  have hT : ContMDiffOn 𝓘(ℝ,ℂ).tangent 𝓘(ℝ,PlaneCoord).tangent (l : WithTop ℕ∞)
      (tangentMapWithin 𝓘(ℝ,ℂ) 𝓘(ℝ,PlaneCoord) (M.H.coord i) (M.H.coord i).source)
      (Bundle.TotalSpace.proj ⁻¹' (M.H.coord i).source) :=
    (M.H.smooth i).contMDiffOn_tangentMapWithin (by exact_mod_cast le_top)
      (M.H.coord i).open_source.uniqueMDiffOn
  have hopen : IsOpen (Bundle.TotalSpace.proj ⁻¹' (M.H.coord i).source :
      Set (TangentBundle 𝓘(ℝ,ℂ) a.domain.curve.N)) :=
    (M.H.coord i).open_source.preimage (FiberBundle.continuous_proj ℂ (TangentSpace 𝓘(ℝ,ℂ)))
  let wf : TangentBundle 𝓘(ℝ,ℂ) a.domain.curve.N → PlaneCoord := fun t =>
    (tangentMapWithin 𝓘(ℝ,ℂ) 𝓘(ℝ,PlaneCoord) (M.H.coord i) (M.H.coord i).source t).2
  have hw : ContMDiffAt 𝓘(ℝ,ℂ).tangent 𝓘(ℝ,PlaneCoord) (l : WithTop ℕ∞) wf t0 :=
    ((contMDiff_snd_tangentBundle_modelSpace PlaneCoord 𝓘(ℝ,PlaneCoord)).contMDiffAt).comp t0
      (hT.contMDiffAt (hopen.mem_nhds hi))
  have hco : ContMDiffAt 𝓘(ℝ,ℂ).tangent 𝓘(ℝ,PlaneCoord) (l : WithTop ℕ∞)
      (fun t : TangentBundle 𝓘(ℝ,ℂ) a.domain.curve.N => M.H.coord i t.proj) t0 :=
    (((M.H.smooth i).contMDiffAt ((M.H.coord i).open_source.mem_nhds hi)).of_le
      (by exact_mod_cast le_top)).comp t0 (contMDiff_proj _).contMDiffAt
  have hcd : ∀ d, ContMDiffAt 𝓘(ℝ,ℂ).tangent 𝓘(ℝ,V) (l : WithTop ℕ∞)
      (fun t : TangentBundle 𝓘(ℝ,ℂ) a.domain.curve.N =>
        M.H.frame.symm (fun j => M.H.target (M.η y) d i j (M.H.coord i t.proj))) t0 := by
    intro d
    have h1 : ContDiffAt ℝ (l : WithTop ℕ∞)
        (fun x => M.H.frame.symm (fun j => M.H.target (M.η y) d i j x)) (M.H.coord i t0.proj) :=
      M.H.frame.symm.contDiff.contDiffAt.comp _
        ((comp_smooth M hl y d i).contDiffAt ((M.H.isOpen i).mem_nhds hc))
    exact ContDiffAt.comp_contMDiffAt
      (f := fun t : TangentBundle 𝓘(ℝ,ℂ) a.domain.curve.N => M.H.coord i t.proj) (x := t0) h1 hco
  have hG := (((EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).contMDiff.contMDiffAt.comp t0 hw).smul
      (hcd 0)).add
    (((EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).contMDiff.contMDiffAt.comp t0 hw).smul (hcd 1))
  refine hG.congr_of_eventuallyEq ?_
  have hN : ∀ᶠ t : TangentBundle 𝓘(ℝ,ℂ) a.domain.curve.N in 𝓝 t0,
      t.proj ∈ (M.H.coord i).source ∧ M.H.coord i t.proj ∈ M.H.core i := by
    have : (M.H.coord i).source ∩ (M.H.coord i) ⁻¹' M.H.core i ∈ 𝓝 t0.proj :=
      ((M.H.coord i).isOpen_inter_preimage (M.H.isOpen i)).mem_nhds ⟨hi, hc⟩
    exact (FiberBundle.continuous_proj ℂ (TangentSpace 𝓘(ℝ,ℂ))).continuousAt.preimage_mem_nhds this
  filter_upwards [hN] with t ht
  obtain ⟨hz, hzc⟩ := ht
  have hsrc := hfit t.proj hz hzc
  have hfib : (e ⟨a.u (a.domain.curve.ν t.proj), M.η y t.proj t.snd⟩).2 =
      mfderiv 𝓘(ℝ,V) 𝓘(ℝ,V) (chartAt V (M.H.center i)) (a.u (a.domain.curve.ν t.proj))
        (M.η y t.proj t.snd) := by
    have hb : a.u (a.domain.curve.ν t.proj) ∈ e.baseSet := by
      rw [TangentBundle.trivializationAt_baseSet]; exact hsrc
    have h1 : e.continuousLinearMapAt ℝ (a.u (a.domain.curve.ν t.proj))
        = mfderiv 𝓘(ℝ,V) 𝓘(ℝ,V) (chartAt V (M.H.center i))
          (a.u (a.domain.curve.ν t.proj)) := by
      refine (TangentBundle.trivializationAt_continuousLinearMapAt (I := 𝓘(ℝ,V))
        hb).trans ?_
      have hd : MDifferentiableAt 𝓘(ℝ,V) 𝓘(ℝ,V) (chartAt V (M.H.center i))
          (a.u (a.domain.curve.ν t.proj)) :=
        mdifferentiableAt_atlas (chart_mem_atlas V (M.H.center i)) hsrc
      rw [hd.mfderiv]
      rfl
    have h2 := congrArg (fun L => L (M.η y t.proj t.snd)) h1
    simp only [Trivialization.continuousLinearMapAt_apply,
      Trivialization.coe_linearMapAt_of_mem _ hb] at h2
    rw [h2]
    rfl
  have hco1 : MDifferentiableAt 𝓘(ℝ,ℂ) 𝓘(ℝ,PlaneCoord) (M.H.coord i) t.proj :=
    ((M.H.smooth i).contMDiffAt ((M.H.coord i).open_source.mem_nhds hz)).mdifferentiableAt
      (by exact_mod_cast le_top)
  have hco2 : MDifferentiableAt 𝓘(ℝ,PlaneCoord) 𝓘(ℝ,ℂ) (M.H.coord i).symm (M.H.coord i t.proj) :=
    ((M.H.inv i).contMDiffAt ((M.H.coord i).open_target.mem_nhds
      ((M.H.coord i).map_source hz))).mdifferentiableAt (by exact_mod_cast le_top)
  have hw1 : wf t = mfderiv 𝓘(ℝ,ℂ) 𝓘(ℝ,PlaneCoord) (M.H.coord i) t.proj t.snd := by
    show mfderivWithin 𝓘(ℝ,ℂ) 𝓘(ℝ,PlaneCoord) (M.H.coord i) (M.H.coord i).source t.proj t.snd = _
    rw [mfderivWithin_of_isOpen (M.H.coord i).open_source hz]
  have hinv : mfderiv 𝓘(ℝ,PlaneCoord) 𝓘(ℝ,ℂ) (M.H.coord i).symm (M.H.coord i t.proj)
      (mfderiv 𝓘(ℝ,ℂ) 𝓘(ℝ,PlaneCoord) (M.H.coord i) t.proj t.snd) = t.snd := by
    have hcomp := mfderiv_comp t.proj hco2 hco1
    have hid : mfderiv 𝓘(ℝ,ℂ) 𝓘(ℝ,ℂ) ((M.H.coord i).symm ∘ M.H.coord i) t.proj =
        mfderiv 𝓘(ℝ,ℂ) 𝓘(ℝ,ℂ) (id : a.domain.curve.N → a.domain.curve.N) t.proj :=
      Filter.EventuallyEq.mfderiv_eq (by
        filter_upwards [(M.H.coord i).open_source.mem_nhds hz] with q hq
        exact (M.H.coord i).left_inv hq)
    rw [hid, mfderiv_id] at hcomp
    exact (congrArg (fun L => L t.snd) hcomp).symm
  have htar : ∀ d, mfderiv 𝓘(ℝ,V) 𝓘(ℝ,V) (chartAt V (M.H.center i))
      (a.u (a.domain.curve.ν t.proj))
      (M.η y t.proj (mfderiv 𝓘(ℝ,PlaneCoord) 𝓘(ℝ,ℂ) (M.H.coord i).symm (M.H.coord i t.proj)
        (planeDir d)))
      = M.H.frame.symm (fun j => M.H.target (M.η y) d i j (M.H.coord i t.proj)) := by
    intro d
    have key : ∀ z' : a.domain.curve.N, z' = t.proj → ∀ u : ℂ,
        mfderiv 𝓘(ℝ,V) 𝓘(ℝ,V) (chartAt V (M.H.center i)) (a.u (a.domain.curve.ν z'))
          (M.η y z' u)
          = mfderiv 𝓘(ℝ,V) 𝓘(ℝ,V) (chartAt V (M.H.center i)) (a.u (a.domain.curve.ν t.proj))
            (M.η y t.proj u) := by
      rintro _ rfl u; rfl
    apply M.H.frame.injective
    rw [M.H.frame.apply_symm_apply]
    funext j
    show _ = M.H.frame (mfderiv 𝓘(ℝ,V) 𝓘(ℝ,V) (chartAt V (M.H.center i))
      (a.u (a.domain.curve.ν ((M.H.coord i).symm (M.H.coord i t.proj))))
      (M.η y ((M.H.coord i).symm (M.H.coord i t.proj))
        (mfderiv 𝓘(ℝ,PlaneCoord) 𝓘(ℝ,ℂ) (M.H.coord i).symm (M.H.coord i t.proj)
          (planeDir d)))) j
    rw [key _ ((M.H.coord i).left_inv hz)]
  have hexp : ∀ q : PlaneCoord, q = q 0 • planeDir 0 + q 1 • planeDir 1 := by
    intro q; ext j; fin_cases j <;> simp [planeDir, EuclideanSpace.single_apply]
  obtain ⟨L, hL⟩ := (((M.target (M.η y)).mp ⟨y, rfl⟩).1 t.proj).1
  change (e ⟨a.u (a.domain.curve.ν t.proj), M.η y t.proj t.snd⟩).2 =
    (wf t 0) • M.H.frame.symm (fun j => M.H.target (M.η y) 0 i j (M.H.coord i t.proj)) +
    (wf t 1) • M.H.frame.symm (fun j => M.H.target (M.η y) 1 i j (M.H.coord i t.proj))
  rw [hfib, hw1, ← htar 0, ← htar 1]
  set q : PlaneCoord := mfderiv 𝓘(ℝ,ℂ) 𝓘(ℝ,PlaneCoord) (M.H.coord i) t.proj t.snd with hq
  set S := mfderiv 𝓘(ℝ,PlaneCoord) 𝓘(ℝ,ℂ) (M.H.coord i).symm (M.H.coord i t.proj) with hS
  set D := mfderiv 𝓘(ℝ,V) 𝓘(ℝ,V) (chartAt V (M.H.center i)) (a.u (a.domain.curve.ν t.proj))
  have hsnd : (t.snd : ℂ) = q 0 • (S (planeDir 0) : ℂ) + q 1 • (S (planeDir 1) : ℂ) := by
    have h3 : (S q : ℂ) = t.snd := hinv
    rw [← h3]
    conv_lhs => rw [hexp q]
    rw [map_add, map_smul, map_smul]
  let L' : ℂ →ₗ[ℝ] V := L
  have hL' : ∀ v : ℂ, M.η y t.proj v = L' v := fun v => congrFun hL v
  let D' : V →L[ℝ] V := D
  show D' (M.η y t.proj t.snd) = q 0 • D' (M.η y t.proj (S (planeDir 0))) +
    q 1 • D' (M.η y t.proj (S (planeDir 1)))
  rw [hL' t.snd, hL' (S (planeDir 0)), hL' (S (planeDir 1)), hsnd]
  simp only [map_add, _root_.map_smul]

end

/-- Transport a model target element to a parametrised surface. -/
lemma target_form {I : Context} (T : Tube I) (hT : T.Good) {gg nn : ℕ} {atlas : ThickeningAtlas}
    {ι : Type} [Fintype ι] {α : ι → ThickeningDatum gg nn atlas I.J}
    (a : ThickenedMap I.J I.β α) {k l : ℕ} (M : Vertical.Model a k 2) (hl : l + 3 ≤ k) (y : M.Y)
    {P : Type} [TopologicalSpace P] [ChartedSpace ℂ P] [IsManifold 𝓘(ℝ,ℂ) ∞ P]
    (f : P → a.domain.curve.N) (hf : ContMDiff 𝓘(ℂ,ℂ) 𝓘(ℂ,ℂ) ω f)
    (u : P → I.X) (hu : ContMDiff 𝓘(ℝ,ℂ) 𝓘(ℝ,I.V) ∞ u)
    (htar : ∀ z, (a.u (a.domain.curve.ν (f z)), u z) ∈ T.target) :
    letI := I.J.ac.manifold
    ∃ η : P → ℂ →L[ℝ] I.V,
      (∀ z (v : ℂ), η z v = T.pt (a.u (a.domain.curve.ν (f z))) (u z)
        (M.η y (f z) (mfderiv 𝓘(ℝ,ℂ) 𝓘(ℝ,ℂ) f z v))) ∧
      (∀ z (v : ℂ), η z (Complex.I * v) = -I.J.ac.endo (u z) (η z v)) ∧
      ContMDiff 𝓘(ℝ,ℂ).tangent 𝓘(ℝ,I.V).tangent (l : WithTop ℕ∞)
        (fun t : TangentBundle 𝓘(ℝ,ℂ) P => (⟨u t.proj, η t.proj t.snd⟩ : I.TX)) := by
  letI := I.J.ac.manifold
  letI : IsManifold 𝓘(ℝ,ℂ) ∞ a.domain.curve.N := a.domain.curve.surface.smooth
  have hfr := ImplicitAtlas.Full.GW.contMDiff_real_of_complex hf
  have hform := ((M.target (M.η y)).mp ⟨y, rfl⟩).1
  choose L hL using fun w => (hform w).1
  let D : P → ℂ →ₗ[ℝ] I.V := fun z =>
    let A : I.V →ₗ[ℝ] I.V := (T.pt (a.u (a.domain.curve.ν (f z))) (u z)).toLinearMap
    let B : ℂ →ₗ[ℝ] I.V := L (f z)
    let C : ℂ →L[ℝ] ℂ := mfderiv 𝓘(ℝ,ℂ) 𝓘(ℝ,ℂ) f z
    A ∘ₗ B ∘ₗ C.toLinearMap
  have h1 : ∀ z (v : ℂ), LinearMap.toContinuousLinearMap (D z) v =
      T.pt (a.u (a.domain.curve.ν (f z))) (u z)
        (M.η y (f z) (mfderiv 𝓘(ℝ,ℂ) 𝓘(ℝ,ℂ) f z v)) := by
    intro z v
    rw [hL (f z)]
    rfl
  refine ⟨fun z => LinearMap.toContinuousLinearMap (D z), h1, ?_, ?_⟩
  · intro z v
    rw [h1, h1]
    have hC : HasMFDerivAt 𝓘(ℂ,ℂ) 𝓘(ℂ,ℂ) f z (mfderiv 𝓘(ℂ,ℂ) 𝓘(ℂ,ℂ) f z) :=
      (hf.mdifferentiable le_top z).hasMFDerivAt
    have hR : HasMFDerivAt 𝓘(ℝ,ℂ) 𝓘(ℝ,ℂ) f z
        ((mfderiv 𝓘(ℂ,ℂ) 𝓘(ℂ,ℂ) f z).restrictScalars ℝ) :=
      ⟨hC.1, hC.2.restrictScalars ℝ⟩
    have hC2 : ∀ w : ℂ, mfderiv 𝓘(ℝ,ℂ) 𝓘(ℝ,ℂ) f z w = mfderiv 𝓘(ℂ,ℂ) 𝓘(ℂ,ℂ) f z w :=
      fun w => by rw [hR.mfderiv]; rfl
    have h2 := (hform (f z)).2 (mfderiv 𝓘(ℝ,ℂ) 𝓘(ℝ,ℂ) f z v)
    have key : mfderiv 𝓘(ℝ,ℂ) 𝓘(ℝ,ℂ) f z (Complex.I * v) =
        a.domain.curve.surface.j (f z) (mfderiv 𝓘(ℝ,ℂ) 𝓘(ℝ,ℂ) f z v) := by
      rw [hC2, hC2]
      exact _root_.map_smul (mfderiv 𝓘(ℂ,ℂ) 𝓘(ℂ,ℂ) f z) Complex.I (v : ℂ)
    have h3 : M.η y (f z) (mfderiv 𝓘(ℝ,ℂ) 𝓘(ℝ,ℂ) f z (Complex.I * v)) =
        -I.J.ac.endo (a.u (a.domain.curve.ν (f z)))
          (M.η y (f z) (mfderiv 𝓘(ℝ,ℂ) 𝓘(ℝ,ℂ) f z v)) := by
      rw [key]
      exact h2
    rw [h3]
    have hJ := ((hT.2.2.2.2.2.2.2 _ _ (htar z)).2.2.2
      (M.η y (f z) (mfderiv 𝓘(ℝ,ℂ) 𝓘(ℝ,ℂ) f z v))).2
    exact (map_neg (T.pt (a.u (a.domain.curve.ν (f z))) (u z)) _).trans (congrArg Neg.neg hJ)
  · have hsec := section_smooth M hl y
    have htm : ContMDiff 𝓘(ℝ,ℂ).tangent 𝓘(ℝ,ℂ).tangent (l : WithTop ℕ∞)
        (tangentMap 𝓘(ℝ,ℂ) 𝓘(ℝ,ℂ) f) := hfr.contMDiff_tangentMap (by exact_mod_cast le_top)
    have hs := hsec.comp htm
    have hy : ContMDiff 𝓘(ℝ,ℂ).tangent 𝓘(ℝ,I.V) (l : WithTop ℕ∞)
        (fun t : TangentBundle 𝓘(ℝ,ℂ) P => u t.proj) :=
      (hu.of_le (by exact_mod_cast le_top)).comp (contMDiff_proj _)
    have hpt := (hT.2.2.2.2.1.of_le (m := (l : WithTop ℕ∞))
      (by exact_mod_cast le_top)).comp_contMDiff (hs.prod_mk hy) (fun t => htar t.proj)
    convert hpt using 1
    funext t
    simp only [h1]
    rfl

end ImplicitAtlas.Impl.Full.GW.AtlasRegularity.GeometricFamily.Fredholm.Stabilization.EtaSmooth
