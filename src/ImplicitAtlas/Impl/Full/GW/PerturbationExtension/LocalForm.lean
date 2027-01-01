import ImplicitAtlas.Impl.Full.GW.PerturbationExtension.Bump
import ImplicitAtlas.Impl.Full.GW.PerturbationExtension.Retraction
import ImplicitAtlas.Impl.Full.GW.AtlasRegularity.SliceComparison.Build.TangentOps

/-!
# Local smooth `(0,1)`-form extension around a single point (Pardon Lemma 9.2.9)

Given a smooth `(0,1)`-form `η` on `a.domain.curve.N` and a regular unmarked point `z₀`,
extends `η` locally along `φ ∘ ν` via the retraction `r_loc`, applies the `(j, J)`-antilinear
projection, and cuts off smoothly in both `X` and `F.C`.
-/

noncomputable section
open scoped Manifold ContDiff Topology Bundle
open Set Filter Topology

namespace ImplicitAtlas.Impl.Full.GW.PerturbationExtension

open ImplicitAtlas.Full ImplicitAtlas.Full.GW ImplicitAtlas.Full.DM
open ImplicitAtlas.Impl.Full.GW.AtlasRegularity.SliceComparison.Build

section Helpers

/-- Smoothness of `tangentMap` on an open set `U` for a boundaryless manifold. -/
theorem contMDiffOn_tangentMap_open {E₁ M₁ E₂ M₂ : Type*}
    [NormedAddCommGroup E₁] [NormedSpace ℝ E₁] [TopologicalSpace M₁] [ChartedSpace E₁ M₁]
    [IsManifold 𝓘(ℝ, E₁) ∞ M₁]
    [NormedAddCommGroup E₂] [NormedSpace ℝ E₂] [TopologicalSpace M₂] [ChartedSpace E₂ M₂]
    [IsManifold 𝓘(ℝ, E₂) ∞ M₂]
    {f : M₁ → M₂} {U : Set M₁} (hU : IsOpen U) (hf : ContMDiffOn 𝓘(ℝ, E₁) 𝓘(ℝ, E₂) ∞ f U) :
    ContMDiffOn 𝓘(ℝ, E₁).tangent 𝓘(ℝ, E₂).tangent ∞
      (tangentMap 𝓘(ℝ, E₁) 𝓘(ℝ, E₂) f) (Bundle.TotalSpace.proj ⁻¹' U) := by
  have htm : ContMDiffOn 𝓘(ℝ, E₁).tangent 𝓘(ℝ, E₂).tangent ∞
      (tangentMapWithin 𝓘(ℝ, E₁) 𝓘(ℝ, E₂) f U) (Bundle.TotalSpace.proj ⁻¹' U) := by
    simpa using hf.contMDiffOn_tangentMapWithin (m := ∞) (by simp) hU.uniqueMDiffOn
  refine htm.congr fun p hp => ?_
  have hd : MDifferentiableAt 𝓘(ℝ, E₁) 𝓘(ℝ, E₂) f p.1 :=
    (hf.contMDiffAt (hU.mem_nhds hp)).mdifferentiableAt (by simp)
  have hm := mfderivWithin_eq_mfderiv (hU.uniqueMDiffWithinAt hp) hd
  ext
  · rfl
  · simp [tangentMap, tangentMapWithin, hm]

/-- On a normed space `E`, `trivializationAt E (TangentSpace 𝓘(ℝ, E)) 0` is the identity. -/
private theorem trivializationAt_self_apply {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (q : TangentBundle 𝓘(ℝ, E) E) :
    trivializationAt E (TangentSpace 𝓘(ℝ, E)) (0 : E) q = (q.1, q.2) := by
  rw [TangentBundle.trivializationAt_apply]
  have hid : (extChartAt 𝓘(ℝ, E) (0 : E) ∘ (extChartAt 𝓘(ℝ, E) q.1).symm) = id := by
    funext x; simp
  simp [hid, fderivWithin_univ]

/-- The fiber projection `(⟨y, u⟩ : TangentBundle 𝓘(ℝ, E) E) ↦ u` is smooth. -/
theorem contMDiff_tangentBundle_self_snd {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] :
    ContMDiff 𝓘(ℝ, E).tangent 𝓘(ℝ, E) ∞
      (fun p : TangentBundle 𝓘(ℝ, E) E => (p.2 : E)) := by
  let triv := trivializationAt E (TangentSpace 𝓘(ℝ, E)) (0 : E)
  have htriv : ContMDiff 𝓘(ℝ, E).tangent (𝓘(ℝ, E).prod 𝓘(ℝ, E)) ∞
      (fun p : TangentBundle 𝓘(ℝ, E) E => (p.1, p.2)) := by
    have h := (Trivialization.contMDiffOn (IB := 𝓘(ℝ, E)) (n := ∞) triv).congr fun q _ =>
      (trivializationAt_self_apply q).symm
    intro q
    exact h.contMDiffAt (triv.open_source.mem_nhds (mem_univ _))
  exact contMDiff_snd.comp htriv

/-- The map `(y, v) : E × E ↦ (⟨y, v⟩ : TangentBundle 𝓘(ℝ, E) E)` is smooth from `𝓘(ℝ, E).prod 𝓘(ℝ, E)`. -/
theorem contMDiff_prod_to_tangentBundle_self {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] :
    ContMDiff (𝓘(ℝ, E).prod 𝓘(ℝ, E)) 𝓘(ℝ, E).tangent ∞
      (fun p : E × E => (⟨p.1, p.2⟩ : TangentBundle 𝓘(ℝ, E) E)) := by
  let triv := trivializationAt E (TangentSpace 𝓘(ℝ, E)) (0 : E)
  have hsymm : ∀ p : E × E, triv.toPartialHomeomorph.symm p = ⟨p.1, p.2⟩ := by
    intro p
    have h := triv.toPartialHomeomorph.left_inv (x := (⟨p.1, p.2⟩ : TangentBundle 𝓘(ℝ, E) E))
      (mem_univ _)
    have hq : triv.toPartialHomeomorph ⟨p.1, p.2⟩ = p := trivializationAt_self_apply ⟨p.1, p.2⟩
    rwa [hq] at h
  have h := (Trivialization.contMDiffOn_symm (IB := 𝓘(ℝ, E)) (n := ∞) triv).congr fun p _ =>
    (hsymm p).symm
  intro p
  exact h.contMDiffAt (triv.open_target.mem_nhds ⟨mem_univ _, mem_univ _⟩)

/-- Local vector-valued linear form reconstructed from `H.target η` on chart `i`. -/
def localFormVec {V X : Type} [NormedAddCommGroup V] [NormedSpace ℝ V]
    [TopologicalSpace X] [ChartedSpace V X] {W : ClosedSymplectic V X}
    {atlas : ThickeningAtlas} {J : TameJ W} {β : H₂ X} {g n : ℕ}
    {a : StableMap J β g n}
    (H : Vertical.Cover (unthickened (atlas := atlas) a))
    (η : NormalizedSections J a.domain a.u) (i : Fin H.count) (y : EL.PlaneCoord) :
    EL.PlaneCoord →ₗ[ℝ] V where
  toFun u := ∑ l : Fin 2, u l • H.frame.symm (fun j => H.target η l i j y)
  map_add' u₁ u₂ := by simp only [PiLp.add_apply, add_smul, Finset.sum_add_distrib]
  map_smul' c u := by simp only [PiLp.smul_apply, smul_eq_mul, mul_smul, Finset.smul_sum, RingHom.id_apply]

theorem localFormVec_contDiffOn {V X : Type} [NormedAddCommGroup V] [NormedSpace ℝ V]
    [TopologicalSpace X] [ChartedSpace V X] {W : ClosedSymplectic V X}
    {atlas : ThickeningAtlas} {J : TameJ W} {β : H₂ X} {g n : ℕ}
    {a : StableMap J β g n}
    (H : Vertical.Cover (unthickened (atlas := atlas) a))
    (η : NormalizedSections J a.domain a.u)
    (hH : ∀ l i j, ContDiffOn ℝ ∞ (H.target η l i j) (H.core i)) (i : Fin H.count) :
    ContDiffOn ℝ ∞ (fun p : EL.PlaneCoord × EL.PlaneCoord => localFormVec H η i p.1 p.2)
      (H.core i ×ˢ Set.univ) := by
  change ContDiffOn ℝ ∞
    (fun p : EL.PlaneCoord × EL.PlaneCoord =>
      ∑ l : Fin 2, p.2 l • H.frame.symm (fun j => H.target η l i j p.1)) (H.core i ×ˢ Set.univ)
  refine ContDiffOn.sum fun l _ => ?_
  have h1 : ContDiffOn ℝ ∞ (fun p : EL.PlaneCoord × EL.PlaneCoord => p.2 l)
      (H.core i ×ˢ Set.univ) :=
    ((ContinuousLinearMap.proj (R := ℝ) l).comp
      (((WithLp.linearEquiv 2 ℝ (Fin 2 → ℝ)).toContinuousLinearMap).comp
        (ContinuousLinearMap.snd ℝ EL.PlaneCoord EL.PlaneCoord))).contDiff.contDiffOn
  have h2 : ContDiffOn ℝ ∞ (fun p : EL.PlaneCoord × EL.PlaneCoord =>
      fun j => H.target η l i j p.1) (H.core i ×ˢ Set.univ) :=
    contDiffOn_pi.mpr fun j => (hH l i j).comp contDiffOn_fst fun p hp => hp.1
  exact h1.smul (H.frame.symm.contDiff.contDiffOn.comp h2 fun _ _ => mem_univ _)

theorem localFormVec_eval {V X : Type} [NormedAddCommGroup V] [NormedSpace ℝ V]
    [TopologicalSpace X] [ChartedSpace V X] {W : ClosedSymplectic V X}
    {atlas : ThickeningAtlas} {J : TameJ W} {β : H₂ X} {g n : ℕ}
    {a : StableMap J β g n}
    (H : Vertical.Cover (unthickened (atlas := atlas) a))
    {η : NormalizedSections J a.domain a.u}
    (hform : Vertical.Form (unthickened (atlas := atlas) a) η)
    (i : Fin H.count) {z : a.domain.curve.N}
    (hz_src : z ∈ (H.coord i).source) (hz_core : H.coord i z ∈ H.core i)
    (v : TangentSpace 𝓘(ℝ, ℂ) z) :
    localFormVec H η i (H.coord i z)
        (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, EL.PlaneCoord) (H.coord i) z v) =
      mfderiv 𝓘(ℝ, V) 𝓘(ℝ, V) (chartAt V (H.center i)) (a.u (a.domain.curve.ν z)) (η z v) := by
  let u : EL.PlaneCoord := mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, EL.PlaneCoord) (H.coord i) z v
  have hu : u = ∑ l : Fin 2, u l • EL.planeDir l := by
    ext c; fin_cases c <;> simp [EL.planeDir, Fin.sum_univ_two]
  have hz_tgt : H.coord i z ∈ (H.coord i).target := (H.coord i).map_source hz_src
  have hcomp : mfderiv 𝓘(ℝ, EL.PlaneCoord) 𝓘(ℝ, ℂ) (H.coord i).symm (H.coord i z) u = v := by
    have hd1 : MDifferentiableAt 𝓘(ℝ, ℂ) 𝓘(ℝ, EL.PlaneCoord) (H.coord i) z :=
      ((H.smooth i).contMDiffAt ((H.coord i).open_source.mem_nhds hz_src)).mdifferentiableAt (by simp)
    have hd2 : MDifferentiableAt 𝓘(ℝ, EL.PlaneCoord) 𝓘(ℝ, ℂ) (H.coord i).symm (H.coord i z) :=
      ((H.inv i).contMDiffAt ((H.coord i).open_target.mem_nhds hz_tgt)).mdifferentiableAt (by simp)
    have hcc := mfderiv_comp z hd2 hd1
    have hev : ((H.coord i).symm ∘ H.coord i) =ᶠ[𝓝 z] id := by
      filter_upwards [(H.coord i).open_source.mem_nhds hz_src] with q hq
      exact (H.coord i).left_inv hq
    rw [hev.mfderiv_eq, mfderiv_id] at hcc
    exact (congrArg (fun L => L v) hcc).symm
  obtain ⟨L, hL⟩ := (hform z).1
  have hlin : mfderiv 𝓘(ℝ, V) 𝓘(ℝ, V) (chartAt V (H.center i)) (a.u (a.domain.curve.ν z)) (η z v) =
      ∑ l : Fin 2, u l •
        mfderiv 𝓘(ℝ, V) 𝓘(ℝ, V) (chartAt V (H.center i)) (a.u (a.domain.curve.ν z))
          (η z (mfderiv 𝓘(ℝ, EL.PlaneCoord) 𝓘(ℝ, ℂ) (H.coord i).symm (H.coord i z) (EL.planeDir l))) := by
    conv_lhs => rw [← hcomp, hu]
    simp only [map_sum, map_smul, hL]
  rw [hlin]
  change ∑ l : Fin 2, u l • H.frame.symm (fun j => H.target η l i j (H.coord i z)) = _
  refine Finset.sum_congr rfl fun l _ => ?_
  congr 1
  apply H.frame.injective
  rw [H.frame.apply_symm_apply]
  ext j
  change H.target η l i j (H.coord i z) = _
  simp only [Vertical.Cover.target, Vertical.Cover.components]
  have haux : ∀ z' : a.domain.curve.N, z' = z →
      H.frame (mfderiv 𝓘(ℝ, V) 𝓘(ℝ, V) (chartAt V (H.center i)) (a.u (a.domain.curve.ν z'))
        (η z' (mfderiv 𝓘(ℝ, EL.PlaneCoord) 𝓘(ℝ, ℂ) (H.coord i).symm (H.coord i z)
          (EL.planeDir l)))) j =
      H.frame (mfderiv 𝓘(ℝ, V) 𝓘(ℝ, V) (chartAt V (H.center i)) (a.u (a.domain.curve.ν z))
        (η z (mfderiv 𝓘(ℝ, EL.PlaneCoord) 𝓘(ℝ, ℂ) (H.coord i).symm (H.coord i z)
          (EL.planeDir l)))) j := by
    rintro _ rfl; rfl
  exact haux ((H.coord i).symm (H.coord i z)) ((H.coord i).left_inv hz_src)

end Helpers

section Patch

variable {V X : Type} [NormedAddCommGroup V] [NormedSpace ℝ V]
  [TopologicalSpace X] [ChartedSpace V X] {W : ClosedSymplectic V X}
  {atlas : ThickeningAtlas} {J : TameJ W} {β : H₂ X} {g n r : ℕ}

/-- A single compactly supported local extension patch on `F.C × X`. -/
structure LocalPatchData {a : StableMap J β g n} {D : IncidenceDivisor V X}
    {F : ThickeningFamily g n r} {φ : a.domain.curve.C → F.C}
    (fd : FibreData a D F φ) (η : NormalizedSections J a.domain a.u) where
  W_C : Set F.C
  hW_open : IsOpen W_C
  hW_sub : W_C ⊆ F.regular \ F.markedLocus
  χ_C : F.C → ℝ
  hχ_sm : ContMDiff 𝓘(ℝ, TotalModel g (n + r)) 𝓘(ℝ, ℝ) ∞ χ_C
  hχ_nn : ∀ c, 0 ≤ χ_C c
  B_C : Set F.C
  hB_open : IsOpen B_C
  hB_one : ∀ c ∈ B_C, χ_C c = 1
  hχ_comp : HasCompactSupport χ_C
  hχ_supp : tsupport χ_C ⊆ W_C
  form : AN.VerticalForms F.F 𝓘(ℝ, BaseModel g (n + r)) 𝓘(ℝ, TotalModel g (n + r)) 𝓘(ℝ, V) 0 X
  antilinear : ∀ p x v,
    form p x (F.geom.j p.val.2 p.property.1 v) = -J.ac.endo x (form p x v)
  smooth : letI := F.geom.total; letI := J.ac.manifold;
    AN.IsSmoothVerticalForm (fun p x => (χ_C p.val.2) • form p x)
  pullback_eq : ∀ z (hc : fd.liftMap z ∈ F.regular) v,
    fd.liftMap z ∈ W_C →
      form (F.atRegular (fd.liftMap z) hc) (a.u (a.domain.curve.ν z))
        ⟨mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, TotalModel g (n + r)) fd.liftMap z v,
          fd.liftMap_deriv_vertical z v⟩ = η z v

end Patch

end ImplicitAtlas.Impl.Full.GW.PerturbationExtension
