import ImplicitAtlas.Specs.Full.HF.TrajDMUniqueContSplit
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.FDeriv
import Mathlib.Geometry.Manifold.MFDeriv.FDeriv
import Mathlib.Geometry.Manifold.ContMDiff.Atlas
import Mathlib.Geometry.Manifold.ContMDiffMFDeriv
import Mathlib.Geometry.Manifold.VectorBundle.Tangent

/-!
# Local smooth submersion trivialization and pullback Beltrami coefficient

Near a smooth point `p₀` in the fibre over `b₀` of a `DM.CurvePatch 0 n`, we construct
a `C^3` local trivialization `Ψ : ball y₀ ρB ×ˢ ball 0 ρZ → W₀ ⊆ smoothLocus` with
inverse `(chartAt _ b₀ ∘ proj, π₂)`, pull back the vertical almost complex structure
`P.geom.j` to a `C^2` family `J : EB × ℂ → (ℂ →L[ℝ] ℂ)` with `J (y₀, 0) = I`, and
define the `C^2` Beltrami coefficient `μ (y, z) = (J (y, z) 1 - I) / (I - conj (J (y, z) 1))`.
-/

noncomputable section

open Set Metric Complex Filter Topology
open scoped Manifold ContDiff Classical
open ImplicitAtlas.Full

namespace ImplicitAtlas.Impl.Full.XP.Completion.HamiltonianFloer.TrajDMUnique.Cont.Isothermal

/-- Local smooth submersion trivialization of a `DM.CurvePatch 0 n` near a smooth point
`(b₀, p₀)`, together with the pulled-back vertical almost complex structure `J` and
Beltrami coefficient `μ`. -/
structure SmoothFibreTrivialization {n : ℕ} (P : DM.CurvePatch 0 n)
    (b₀ : P.B) (p₀ : P.T) where
  ρB : ℝ
  ρZ : ℝ
  hρB : 0 < ρB
  hρZ : 0 < ρZ
  Ψ : DM.BaseModel 0 n → ℂ → P.T
  π₂ : P.T → ℂ
  W₀ : Set P.T
  isOpen_W₀ : IsOpen W₀
  mem_W₀ : p₀ ∈ W₀
  W₀_smooth : W₀ ⊆ P.F.smoothLocus 𝓘(ℝ, DM.BaseModel 0 n) 𝓘(ℝ, DM.TotalModel 0 n)
  W₀_proj_source : ∀ p ∈ W₀, P.F.proj p ∈ (chartAt (DM.BaseModel 0 n) b₀).source
  Ψ_center : Ψ (chartAt (DM.BaseModel 0 n) b₀ b₀) 0 = p₀
  Ψ_contMDiff :
    letI := P.geom.total
    ContMDiffOn 𝓘(ℝ, DM.BaseModel 0 n × ℂ) 𝓘(ℝ, DM.TotalModel 0 n) 3
      (fun q => Ψ q.1 q.2)
      (Metric.ball (chartAt (DM.BaseModel 0 n) b₀ b₀) ρB ×ˢ Metric.ball (0 : ℂ) ρZ)
  π₂_contMDiff :
    letI := P.geom.total
    ContMDiffOn 𝓘(ℝ, DM.TotalModel 0 n) 𝓘(ℝ, ℂ) ∞ π₂ W₀
  Ψ_mem_W₀ : ∀ y ∈ Metric.ball (chartAt (DM.BaseModel 0 n) b₀ b₀) ρB,
    ∀ z ∈ Metric.ball (0 : ℂ) ρZ, Ψ y z ∈ W₀
  proj_Ψ : ∀ y ∈ Metric.ball (chartAt (DM.BaseModel 0 n) b₀ b₀) ρB,
    ∀ z ∈ Metric.ball (0 : ℂ) ρZ, chartAt (DM.BaseModel 0 n) b₀ (P.F.proj (Ψ y z)) = y
  π₂_Ψ : ∀ y ∈ Metric.ball (chartAt (DM.BaseModel 0 n) b₀ b₀) ρB,
    ∀ z ∈ Metric.ball (0 : ℂ) ρZ, π₂ (Ψ y z) = z
  W₀_mapsTo : ∀ p ∈ W₀,
    chartAt (DM.BaseModel 0 n) b₀ (P.F.proj p) ∈ Metric.ball (chartAt (DM.BaseModel 0 n) b₀ b₀) ρB ∧
    π₂ p ∈ Metric.ball (0 : ℂ) ρZ ∧
    Ψ (chartAt (DM.BaseModel 0 n) b₀ (P.F.proj p)) (π₂ p) = p
  J : DM.BaseModel 0 n × ℂ → ℂ →L[ℝ] ℂ
  J_sq : ∀ q ∈ Metric.ball (chartAt (DM.BaseModel 0 n) b₀ b₀) ρB ×ˢ Metric.ball (0 : ℂ) ρZ,
    ∀ v, J q (J q v) = -v
  J_im_pos : ∀ q ∈ Metric.ball (chartAt (DM.BaseModel 0 n) b₀ b₀) ρB ×ˢ Metric.ball (0 : ℂ) ρZ,
    0 < (J q 1).im
  J_den_ne : ∀ q ∈ Metric.ball (chartAt (DM.BaseModel 0 n) b₀ b₀) ρB ×ˢ Metric.ball (0 : ℂ) ρZ,
    Complex.I - starRingEnd ℂ (J q 1) ≠ 0
  J_center : J (chartAt (DM.BaseModel 0 n) b₀ b₀, 0) 1 = Complex.I
  J_vertical : ∀ y (hy : y ∈ Metric.ball (chartAt (DM.BaseModel 0 n) b₀ b₀) ρB),
    ∀ z (hz : z ∈ Metric.ball (0 : ℂ) ρZ),
    ∀ (v : P.F.vertical 𝓘(ℝ, DM.BaseModel 0 n) 𝓘(ℝ, DM.TotalModel 0 n) (Ψ y z)),
      mfderiv 𝓘(ℝ, DM.TotalModel 0 n) 𝓘(ℝ, ℂ) π₂ (Ψ y z)
        ((P.geom.j (Ψ y z) (W₀_smooth (Ψ_mem_W₀ y hy z hz)) v).val) =
      J (y, z) (mfderiv 𝓘(ℝ, DM.TotalModel 0 n) 𝓘(ℝ, ℂ) π₂ (Ψ y z) v.val)
  μ : DM.BaseModel 0 n × ℂ → ℂ
  μ_def : ∀ q, μ q = (J q 1 - Complex.I) / (Complex.I - starRingEnd ℂ (J q 1))
  μ_contDiffOn : ContDiffOn ℝ 2 μ
    (Metric.ball (chartAt (DM.BaseModel 0 n) b₀ b₀) ρB ×ˢ Metric.ball (0 : ℂ) ρZ)
  μ_center : μ (chartAt (DM.BaseModel 0 n) b₀ b₀, 0) = 0

/-- Helper: congruence of `P.geom.j` across equal basepoints in `P.T`. -/
private lemma j_val_congr {n : ℕ} (P : DM.CurvePatch 0 n)
    {p q : P.T} (hpq : p = q)
    (hp : p ∈ P.F.smoothLocus 𝓘(ℝ, DM.BaseModel 0 n) 𝓘(ℝ, DM.TotalModel 0 n))
    (hq : q ∈ P.F.smoothLocus 𝓘(ℝ, DM.BaseModel 0 n) 𝓘(ℝ, DM.TotalModel 0 n))
    (v : P.F.vertical 𝓘(ℝ, DM.BaseModel 0 n) 𝓘(ℝ, DM.TotalModel 0 n) p)
    (w : P.F.vertical 𝓘(ℝ, DM.BaseModel 0 n) 𝓘(ℝ, DM.TotalModel 0 n) q)
    (hvw : (v.val : DM.TotalModel 0 n) = (w.val : DM.TotalModel 0 n)) :
    ((P.geom.j p hp v).val : DM.TotalModel 0 n) = ((P.geom.j q hq w).val : DM.TotalModel 0 n) := by
  subst hpq
  have hv : v = w := Subtype.ext hvw
  rw [hv]

/-- Intermediate data from Stage 1 (inverse function theorem in charts), keeping `Ψ` and `π₂`
opaque to Stage 2. -/
private structure RawTrivialization {n : ℕ} (P : DM.CurvePatch 0 n)
    (b₀ : P.B) (p₀ : P.T) where
  ρ₁ : ℝ
  hρ₁ : 0 < ρ₁
  rX : ℝ
  hrX : 0 < rX
  Ψ : DM.BaseModel 0 n → ℂ → P.T
  π₂ : P.T → ℂ
  Ψ_center : Ψ (chartAt (DM.BaseModel 0 n) b₀ b₀) 0 = p₀
  π₂_center : π₂ p₀ = 0
  Ψ_in_U : ∀ y ∈ Metric.ball (chartAt (DM.BaseModel 0 n) b₀ b₀) ρ₁,
    ∀ z ∈ Metric.ball (0 : ℂ) ρ₁,
      chartAt (DM.TotalModel 0 n) p₀ (Ψ y z) ∈
        Metric.ball (chartAt (DM.TotalModel 0 n) p₀ p₀) rX ∧
      Ψ y z ∈ (chartAt (DM.TotalModel 0 n) p₀).source ∧
      P.F.proj (Ψ y z) ∈ (chartAt (DM.BaseModel 0 n) b₀).source ∧
      Ψ y z ∈ P.F.smoothLocus 𝓘(ℝ, DM.BaseModel 0 n) 𝓘(ℝ, DM.TotalModel 0 n) ∧
      chartAt (DM.BaseModel 0 n) b₀ (P.F.proj (Ψ y z)) = y ∧
      π₂ (Ψ y z) = z
  V₀_props : ∀ p ∈ (chartAt (DM.TotalModel 0 n) p₀).source,
    chartAt (DM.TotalModel 0 n) p₀ p ∈
      Metric.ball (chartAt (DM.TotalModel 0 n) p₀ p₀) rX →
      P.F.proj p ∈ (chartAt (DM.BaseModel 0 n) b₀).source ∧
      p ∈ P.F.smoothLocus 𝓘(ℝ, DM.BaseModel 0 n) 𝓘(ℝ, DM.TotalModel 0 n) ∧
      Ψ (chartAt (DM.BaseModel 0 n) b₀ (P.F.proj p)) (π₂ p) = p
  Ψ_contMDiff₁ :
    letI := P.geom.total
    ContMDiffOn 𝓘(ℝ, DM.BaseModel 0 n × ℂ) 𝓘(ℝ, DM.TotalModel 0 n) 3
      (fun q => Ψ q.1 q.2)
      (Metric.ball (chartAt (DM.BaseModel 0 n) b₀ b₀) ρ₁ ×ˢ Metric.ball (0 : ℂ) ρ₁)
  π₂_contMDiff_src :
    letI := P.geom.total
    ContMDiffOn 𝓘(ℝ, DM.TotalModel 0 n) 𝓘(ℝ, ℂ) ∞ π₂ (chartAt (DM.TotalModel 0 n) p₀).source
  z₀ : (P.geom.norm b₀).surface.carrier
  hz₀_val : ((P.geom.norm b₀).ν z₀).val = p₀
  π₂_dν₀ : ∀ c : ℂ,
    mfderiv 𝓘(ℝ, DM.TotalModel 0 n) 𝓘(ℝ, ℂ) π₂ p₀
      (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, DM.TotalModel 0 n) (fun q => ((P.geom.norm b₀).ν q).val) z₀ c) = c

private lemma exists_rawTrivialization {n : ℕ} (P : DM.CurvePatch 0 n)
    (b₀ : P.B) (p₀ : P.T) (hproj₀ : P.F.proj p₀ = b₀)
    (hsmooth₀ : p₀ ∈ P.F.smoothLocus 𝓘(ℝ, DM.BaseModel 0 n) 𝓘(ℝ, DM.TotalModel 0 n)) :
    Nonempty (RawTrivialization P b₀ p₀) := by
  letI : IsManifold 𝓘(ℝ, DM.BaseModel 0 n) ∞ P.B := P.geom.base
  letI : IsManifold 𝓘(ℝ, DM.TotalModel 0 n) ∞ P.T := P.geom.total
  letI : FiniteDimensional ℝ (DM.BaseModel 0 n) := P.geom.base_finite
  letI : FiniteDimensional ℝ (DM.TotalModel 0 n) := P.geom.total_finite
  letI : T2Space P.B := P.geom.base_hausdorff
  letI : T2Space P.T := P.geom.total_hausdorff
  let EB := DM.BaseModel 0 n
  let ET := DM.TotalModel 0 n
  let eB := chartAt EB b₀
  let eT := chartAt ET p₀
  let y₀ : EB := eB b₀
  let x₀ : ET := eT p₀
  have hb₀_src : b₀ ∈ eB.source := mem_chart_source EB b₀
  have hp₀_src : p₀ ∈ eT.source := mem_chart_source ET p₀
  have hx₀_tgt : x₀ ∈ eT.target := eT.map_source hp₀_src
  -- Projection in charts: `f = eB ∘ proj ∘ eT.symm`
  let f : ET → EB := fun x => eB (P.F.proj (eT.symm x))
  have hf_x₀ : f x₀ = y₀ := by
    simp only [f, x₀, y₀, eT.left_inv hp₀_src, hproj₀]
  have hproj_mdiff : ContMDiffAt 𝓘(ℝ, ET) 𝓘(ℝ, EB) ∞ P.F.proj p₀ :=
    P.geom.projection.contMDiffAt
  have hf_contDiffAt : ContDiffAt ℝ ∞ f x₀ := by
    have h1 := (contMDiffAt_iff.mp hproj_mdiff).2
    have h2 : ContDiffWithinAt ℝ ∞ (extChartAt 𝓘(ℝ, EB) (P.F.proj p₀) ∘ P.F.proj ∘
        (extChartAt 𝓘(ℝ, ET) p₀).symm) (Set.range 𝓘(ℝ, ET)) (extChartAt 𝓘(ℝ, ET) p₀ p₀) := h1
    rw [modelWithCornersSelf_coe, Set.range_id, contDiffWithinAt_univ] at h2
    have h3 : (extChartAt 𝓘(ℝ, EB) (P.F.proj p₀) ∘ P.F.proj ∘ (extChartAt 𝓘(ℝ, ET) p₀).symm) = f := by
      funext x
      simp only [f, Function.comp_apply, extChartAt, PartialEquiv.trans_apply,
        PartialEquiv.symm_symm, modelWithCornersSelf_coe, modelWithCornersSelf_coe_symm,
        id_eq, hproj₀]
      rfl
    have hx₀_ext : extChartAt 𝓘(ℝ, ET) p₀ p₀ = x₀ := rfl
    rw [h3, hx₀_ext] at h2
    exact h2
  -- Derivative `A = fderiv ℝ f x₀` coincides with `mfderiv P.F.proj p₀`
  let A : ET →L[ℝ] EB := fderiv ℝ f x₀
  have hA_eq : A = mfderiv 𝓘(ℝ, ET) 𝓘(ℝ, EB) P.F.proj p₀ := by
    have hd : MDifferentiableAt 𝓘(ℝ, ET) 𝓘(ℝ, EB) P.F.proj p₀ :=
      hproj_mdiff.mdifferentiableAt (by simp)
    rw [mfderiv, if_pos hd]
    have h3 : writtenInExtChartAt 𝓘(ℝ, ET) 𝓘(ℝ, EB) p₀ P.F.proj = f := by
      funext x
      simp only [writtenInExtChartAt, f, Function.comp_apply, extChartAt, PartialEquiv.trans_apply,
        PartialEquiv.symm_symm, modelWithCornersSelf_coe, modelWithCornersSelf_coe_symm,
        id_eq, hproj₀]
      rfl
    have hx₀_ext : extChartAt 𝓘(ℝ, ET) p₀ p₀ = x₀ := rfl
    rw [h3, hx₀_ext]
    change fderiv ℝ f x₀ = fderivWithin ℝ f (Set.range 𝓘(ℝ, ET)) x₀
    rw [modelWithCornersSelf_coe, Set.range_id, fderivWithin_univ]
  have hA_surj : Function.Surjective A := by
    rw [hA_eq]; exact hsmooth₀
  -- Vertical isomorphism `ℂ ≃ₗ[ℝ] ker A` via `P.geom.norm b₀`
  obtain ⟨z₀, hz₀⟩ := (P.geom.norm b₀).onto ⟨p₀, hproj₀⟩
  have hz₀_val : ((P.geom.norm b₀).ν z₀).val = p₀ := congrArg Subtype.val hz₀
  let dν₀ : ℂ →L[ℝ] ET :=
    (ContinuousLinearMap.id ℝ ET).comp
      (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ET) (fun q => ((P.geom.norm b₀).ν q).val) z₀)
  have hdν₀_vert : ∀ c : ℂ, dν₀ c ∈ LinearMap.ker A.toLinearMap := by
    intro c
    rw [LinearMap.mem_ker, ContinuousLinearMap.coe_coe, hA_eq]
    have hv := (P.geom.norm b₀).vertical z₀ c
    rw [hz₀_val] at hv
    exact hv
  have hdν₀_inj : Function.Injective dν₀ := by
    intro c₁ c₂ h
    exact (P.geom.norm b₀).immersion z₀ h
  have hdν₀_surj : ∀ v ∈ LinearMap.ker A.toLinearMap, ∃ c : ℂ, dν₀ c = v := by
    intro v hv
    rw [LinearMap.mem_ker, ContinuousLinearMap.coe_coe, hA_eq] at hv
    have hs : ((P.geom.norm b₀).ν z₀).val ∈ P.F.smoothLocus 𝓘(ℝ, EB) 𝓘(ℝ, ET) := by
      rwa [hz₀_val]
    have hv' : v ∈ P.F.vertical 𝓘(ℝ, EB) 𝓘(ℝ, ET) ((P.geom.norm b₀).ν z₀).val := by
      rwa [hz₀_val]
    exact (P.geom.norm b₀).spans z₀ hs v hv'
  obtain ⟨Q, hQ_dν₀⟩ : ∃ Q : ET →L[ℝ] ℂ, ∀ c : ℂ, Q (dν₀ c) = c := by
    let K : Submodule ℝ ET := LinearMap.ker A.toLinearMap
    let ιK : ℂ ≃ₗ[ℝ] K := LinearEquiv.ofBijective
      { toFun := fun c => ⟨dν₀ c, hdν₀_vert c⟩
        map_add' := fun c₁ c₂ => Subtype.ext (dν₀.map_add c₁ c₂)
        map_smul' := fun r c => Subtype.ext (dν₀.map_smul r c) }
      ⟨fun c₁ c₂ h => hdν₀_inj (congrArg Subtype.val h),
       fun ⟨v, hv⟩ => let ⟨c, hc⟩ := hdν₀_surj v hv; ⟨c, Subtype.ext hc⟩⟩
    obtain ⟨H, hKH⟩ := Submodule.exists_isCompl K
    let projK : ET →ₗ[ℝ] K := K.linearProjOfIsCompl H hKH
    refine ⟨(ιK.symm.toLinearMap.comp projK).toContinuousLinearMap, fun c => ?_⟩
    change ιK.symm (projK (dν₀ c)) = c
    have hmem : dν₀ c ∈ K := hdν₀_vert c
    have hprojK : projK (dν₀ c) = ⟨dν₀ c, hmem⟩ :=
      Submodule.linearProjOfIsCompl_apply_left hKH ⟨dν₀ c, hmem⟩
    rw [hprojK]
    exact ιK.symm_apply_apply c
  -- `L := A.prod Q : ET →L[ℝ] EB × ℂ` is a linear isomorphism
  let L : ET →L[ℝ] EB × ℂ := A.prod Q
  have hL_inj : Function.Injective L := by
    intro v₁ v₂ h
    have hsub : L (v₁ - v₂) = 0 := by rw [map_sub, h, sub_self]
    have hA0 : A (v₁ - v₂) = 0 := congrArg Prod.fst hsub
    have hQ0 : Q (v₁ - v₂) = 0 := congrArg Prod.snd hsub
    obtain ⟨c, hc⟩ := hdν₀_surj (v₁ - v₂) hA0
    have hc0 : c = 0 := by rw [← hQ_dν₀ c, hc, hQ0]
    rw [hc0, map_zero] at hc
    exact sub_eq_zero.mp hc.symm
  have hL_surj : Function.Surjective L := by
    intro ⟨u, c⟩
    obtain ⟨vH, hvH⟩ := hA_surj u
    refine ⟨vH + dν₀ (c - Q vH), Prod.ext ?_ ?_⟩
    · simp only [L, ContinuousLinearMap.prod_apply, map_add, Prod.fst_add, hvH]
      have h0 : A (dν₀ (c - Q vH)) = 0 := hdν₀_vert (c - Q vH)
      rw [h0, add_zero]
    · simp only [L, ContinuousLinearMap.prod_apply, map_add, Prod.snd_add, hQ_dν₀]
      ring
  let Le : ET ≃L[ℝ] EB × ℂ :=
    (LinearEquiv.ofBijective L.toLinearMap ⟨hL_inj, hL_surj⟩).toContinuousLinearEquiv
  have hLe_coe : (Le : ET →L[ℝ] EB × ℂ) = L := by
    ext v <;> rfl
  -- Apply inverse function theorem to `G x = (f x, Q (x - x₀))`
  let G : ET → EB × ℂ := fun x => (f x, Q (x - x₀))
  have hG_x₀ : G x₀ = (y₀, 0) := by simp [G, hf_x₀]
  have hG_contDiff : ContDiffAt ℝ ∞ G x₀ :=
    hf_contDiffAt.prod (Q.contDiff.contDiffAt.comp x₀ (contDiffAt_id.sub contDiffAt_const))
  have hG_strict : HasStrictFDerivAt G (Le : ET →L[ℝ] EB × ℂ) x₀ := by
    rw [hLe_coe]
    have hf_strict : HasStrictFDerivAt f A x₀ :=
      hf_contDiffAt.hasStrictFDerivAt (by simp)
    have hQ_strict : HasStrictFDerivAt (fun x => Q (x - x₀)) Q x₀ := by
      have h1 : HasStrictFDerivAt (fun x => x - x₀) (ContinuousLinearMap.id ℝ ET) x₀ := by
        simpa using (hasStrictFDerivAt_id x₀).sub (hasStrictFDerivAt_const x₀ x₀)
      simpa using Q.hasStrictFDerivAt.comp x₀ h1
    exact hf_strict.prod hQ_strict
  obtain ⟨Ψ_coord, hΨc_contDiff, hΨc_0, hleft_inv, hright_inv⟩ :
      ∃ Ψ_coord : EB × ℂ → ET,
        ContDiffAt ℝ ∞ Ψ_coord (y₀, 0) ∧
        Ψ_coord (y₀, 0) = x₀ ∧
        (∀ᶠ x in 𝓝 x₀, Ψ_coord (G x) = x) ∧
        (∀ᶠ q in 𝓝 (y₀, 0), G (Ψ_coord q) = q) := by
    refine ⟨hG_strict.localInverse G Le x₀, ?_, ?_, hG_strict.eventually_left_inverse, ?_⟩
    · rw [← hG_x₀]; exact hG_contDiff.to_localInverse hG_strict.hasFDerivAt (by simp)
    · rw [← hG_x₀]; exact hG_strict.localInverse_apply_image
    · rw [← hG_x₀]; exact hG_strict.eventually_right_inverse
  -- Open neighborhood `ball x₀ rX ⊆ eT.target` inside `smoothLocus ∩ proj⁻¹(eB.source)`
  have hU_open : IsOpen (eT.source ∩ P.F.proj ⁻¹' eB.source ∩ P.F.smoothLocus 𝓘(ℝ, EB) 𝓘(ℝ, ET)) :=
    (eT.open_source.inter (eB.open_source.preimage P.F.proj_continuous)).inter P.geom.open_smooth
  have hp₀_U : p₀ ∈ eT.source ∩ P.F.proj ⁻¹' eB.source ∩ P.F.smoothLocus 𝓘(ℝ, EB) 𝓘(ℝ, ET) :=
    ⟨⟨hp₀_src, by rwa [mem_preimage, hproj₀]⟩, hsmooth₀⟩
  have hVx_nhds : eT.target ∩ eT.symm ⁻¹' (eT.source ∩ P.F.proj ⁻¹' eB.source ∩
      P.F.smoothLocus 𝓘(ℝ, EB) 𝓘(ℝ, ET)) ∈ 𝓝 x₀ := by
    have h1 : eT.target ∈ 𝓝 x₀ := eT.open_target.mem_nhds hx₀_tgt
    have h2 : ContinuousAt eT.symm x₀ := eT.continuousOn_invFun.continuousAt h1
    have h3 : eT.symm ⁻¹' (eT.source ∩ P.F.proj ⁻¹' eB.source ∩
        P.F.smoothLocus 𝓘(ℝ, EB) 𝓘(ℝ, ET)) ∈ 𝓝 x₀ :=
      h2.preimage_mem_nhds (hU_open.mem_nhds (by rwa [show eT.symm x₀ = p₀ from eT.left_inv hp₀_src]))
    exact Filter.inter_mem h1 h3
  have hVx_all : {x | Ψ_coord (G x) = x} ∩ (eT.target ∩ eT.symm ⁻¹'
      (eT.source ∩ P.F.proj ⁻¹' eB.source ∩ P.F.smoothLocus 𝓘(ℝ, EB) 𝓘(ℝ, ET))) ∈ 𝓝 x₀ :=
    Filter.inter_mem hleft_inv hVx_nhds
  obtain ⟨rX, hrX, hballX⟩ := Metric.mem_nhds_iff.mp hVx_all
  -- Open ball `ball y₀ ρ₁ ×ˢ ball 0 ρ₁` where `Ψ_coord` is `C^3` and `G ∘ Ψ_coord = id`
  have hΨc_cont : ContinuousAt Ψ_coord (y₀, 0) := hΨc_contDiff.continuousAt
  have hΨc_ball : Ψ_coord ⁻¹' Metric.ball x₀ rX ∈ 𝓝 (y₀, 0) :=
    hΨc_cont.preimage_mem_nhds (isOpen_ball.mem_nhds (by rw [hΨc_0]; exact mem_ball_self hrX))
  have h3_le : (3 : WithTop ℕ∞) ≤ ∞ :=
    WithTop.coe_le_coe.mpr (le_top : (3 : ℕ∞) ≤ ⊤)
  have h3_ne : (3 : WithTop ℕ∞) ≠ ∞ := by
    intro h
    exact ENat.coe_ne_top 3 (WithTop.coe_injective h)
  obtain ⟨S_cd, hS_cd_nhds, hS_cd⟩ :=
    hΨc_contDiff.contDiffOn (m := 3) h3_le (fun h => absurd h h3_ne)
  have hQ_nhds : S_cd ∩ {q | G (Ψ_coord q) = q} ∩ Ψ_coord ⁻¹' Metric.ball x₀ rX ∈ 𝓝 (y₀, 0) :=
    Filter.inter_mem (Filter.inter_mem hS_cd_nhds hright_inv) hΨc_ball
  obtain ⟨ρ₁, hρ₁, hball₁⟩ := Metric.mem_nhds_iff.mp hQ_nhds
  have hprod₁ : Metric.ball y₀ ρ₁ ×ˢ Metric.ball (0 : ℂ) ρ₁ ⊆ Metric.ball (y₀, (0 : ℂ)) ρ₁ := by
    intro ⟨y, z⟩ ⟨hy, hz⟩
    rw [Metric.mem_ball, Prod.dist_eq]
    exact max_lt hy hz
  let Ψ : EB → ℂ → P.T := fun y z => eT.symm (Ψ_coord (y, z))
  let π₂ : P.T → ℂ := fun p => Q (eT p - x₀)
  have hΨ_contMDiff₁ : ContMDiffOn 𝓘(ℝ, EB × ℂ) 𝓘(ℝ, ET) 3 (fun q => Ψ q.1 q.2)
      (Metric.ball y₀ ρ₁ ×ˢ Metric.ball (0 : ℂ) ρ₁) := by
    have hΨc_on : ContDiffOn ℝ 3 Ψ_coord (Metric.ball y₀ ρ₁ ×ˢ Metric.ball (0 : ℂ) ρ₁) :=
      hS_cd.mono (fun q hq => (hball₁ (hprod₁ hq)).1.1)
    have heT_inv : ContMDiffOn 𝓘(ℝ, ET) 𝓘(ℝ, ET) 3 eT.symm eT.target :=
      contMDiffOn_chart_symm.of_le h3_le
    exact heT_inv.comp (contMDiffOn_iff_contDiffOn.mpr hΨc_on) fun q hq =>
      (hballX (hball₁ (hprod₁ hq)).2).2.1
  have hπ₂_contMDiff_src : ContMDiffOn 𝓘(ℝ, ET) 𝓘(ℝ, ℂ) ∞ π₂ eT.source := by
    have hQ_m : ContMDiff 𝓘(ℝ, ET) 𝓘(ℝ, ℂ) ∞ (fun x : ET => Q (x - x₀)) :=
      contMDiff_iff_contDiff.mpr (Q.contDiff.comp (contDiff_id.sub contDiff_const))
    exact hQ_m.comp_contMDiffOn contMDiffOn_chart
  have hπ₂_deriv_p₀ : mfderiv 𝓘(ℝ, ET) 𝓘(ℝ, ℂ) π₂ p₀ = Q := by
    have hd : MDifferentiableAt 𝓘(ℝ, ET) 𝓘(ℝ, ℂ) π₂ p₀ :=
      (hπ₂_contMDiff_src.contMDiffAt (eT.open_source.mem_nhds hp₀_src)).mdifferentiableAt (by simp)
    rw [mfderiv, if_pos hd]
    have hwr : writtenInExtChartAt 𝓘(ℝ, ET) 𝓘(ℝ, ℂ) p₀ π₂ =ᶠ[𝓝 x₀] fun x => Q (x - x₀) := by
      filter_upwards [eT.open_target.mem_nhds hx₀_tgt] with x hx
      simp only [writtenInExtChartAt, π₂, Function.comp_apply, extChartAt, PartialEquiv.trans_apply,
        PartialEquiv.symm_symm, modelWithCornersSelf_coe, modelWithCornersSelf_coe_symm, id_eq]
      change Q (eT (eT.symm x) - x₀) = Q (x - x₀)
      rw [eT.right_inv hx]
    have hx₀_ext : extChartAt 𝓘(ℝ, ET) p₀ p₀ = x₀ := rfl
    rw [hx₀_ext]
    change fderivWithin ℝ (writtenInExtChartAt 𝓘(ℝ, ET) 𝓘(ℝ, ℂ) p₀ π₂) (Set.range 𝓘(ℝ, ET)) x₀ = Q
    rw [modelWithCornersSelf_coe, Set.range_id, fderivWithin_univ, hwr.fderiv_eq]
    have hQ_d : HasFDerivAt (fun x => Q (x - x₀)) Q x₀ := by
      have h1 : HasFDerivAt (fun x => x - x₀) (ContinuousLinearMap.id ℝ ET) x₀ := by
        simpa using (hasFDerivAt_id x₀).sub (hasFDerivAt_const x₀ x₀)
      have h2 := Q.hasFDerivAt.comp x₀ h1
      simpa only [Function.comp_def, ContinuousLinearMap.comp_id] using h2
    exact hQ_d.fderiv
  exact ⟨{
    ρ₁ := ρ₁
    hρ₁ := hρ₁
    rX := rX
    hrX := hrX
    Ψ := Ψ
    π₂ := π₂
    Ψ_center := by
      change eT.symm (Ψ_coord (y₀, 0)) = p₀
      rw [hΨc_0]
      exact eT.left_inv hp₀_src
    π₂_center := by simp only [π₂, x₀, sub_self, map_zero]
    Ψ_in_U := fun y hy z hz => by
      have hq := hball₁ (hprod₁ (Set.mk_mem_prod hy hz))
      have hmemX : Ψ_coord (y, z) ∈ Metric.ball x₀ rX := hq.2
      have hx := hballX hmemX
      have hGeq : G (Ψ_coord (y, z)) = (y, z) := hq.1.2
      refine ⟨?_, hx.2.2.1.1, hx.2.2.1.2, hx.2.2.2, ?_, ?_⟩
      · change eT (eT.symm (Ψ_coord (y, z))) ∈ Metric.ball x₀ rX
        rw [eT.right_inv hx.2.1]
        exact hmemX
      · exact congrArg Prod.fst hGeq
      · have h2 := congrArg Prod.snd hGeq
        simp only [G, π₂, Ψ, eT.right_inv hx.2.1] at h2 ⊢
        exact h2
    V₀_props := fun p hp_src hp_ball => by
      change p ∈ eT.source at hp_src
      change eT p ∈ Metric.ball x₀ rX at hp_ball
      have hx := hballX hp_ball
      refine ⟨?_, ?_, ?_⟩
      · have h1 : P.F.proj (eT.symm (eT p)) ∈ eB.source := hx.2.2.1.2
        rwa [eT.left_inv hp_src] at h1
      · have h1 : eT.symm (eT p) ∈ P.F.smoothLocus 𝓘(ℝ, EB) 𝓘(ℝ, ET) := hx.2.2.2
        rwa [eT.left_inv hp_src] at h1
      · have hG : G (eT p) = (eB (P.F.proj p), π₂ p) := by
          simp only [G, f, π₂, eT.left_inv hp_src]
        change eT.symm (Ψ_coord (eB (P.F.proj p), π₂ p)) = p
        rw [← hG, hx.1, eT.left_inv hp_src]
    Ψ_contMDiff₁ := hΨ_contMDiff₁
    π₂_contMDiff_src := hπ₂_contMDiff_src
    z₀ := z₀
    hz₀_val := hz₀_val
    π₂_dν₀ := fun c => by
      rw [hπ₂_deriv_p₀]
      exact hQ_dν₀ c
  }⟩

set_option maxHeartbeats 400000 in
private lemma build_smoothFibreTrivialization {n : ℕ} (P : DM.CurvePatch 0 n)
    (b₀ : P.B) (p₀ : P.T) (hproj₀ : P.F.proj p₀ = b₀)
    (R : RawTrivialization P b₀ p₀) :
    Nonempty (SmoothFibreTrivialization P b₀ p₀) := by
  letI : IsManifold 𝓘(ℝ, DM.BaseModel 0 n) ∞ P.B := P.geom.base
  letI : IsManifold 𝓘(ℝ, DM.TotalModel 0 n) ∞ P.T := P.geom.total
  letI : FiniteDimensional ℝ (DM.BaseModel 0 n) := P.geom.base_finite
  letI : FiniteDimensional ℝ (DM.TotalModel 0 n) := P.geom.total_finite
  letI : T2Space P.B := P.geom.base_hausdorff
  letI : T2Space P.T := P.geom.total_hausdorff
  let EB := DM.BaseModel 0 n
  let ET := DM.TotalModel 0 n
  let eB := chartAt EB b₀
  let eT := chartAt ET p₀
  let y₀ : EB := eB b₀
  let x₀ : ET := eT p₀
  have hp₀_src : p₀ ∈ eT.source := mem_chart_source ET p₀
  have h1_le_3 : (1 : WithTop ℕ∞) ≤ 3 :=
    WithTop.coe_le_coe.mpr (by decide : (1 : ℕ∞) ≤ 3)
  have h2_le_inf : (2 : WithTop ℕ∞) ≤ ∞ :=
    WithTop.coe_le_coe.mpr (le_top : (2 : ℕ∞) ≤ ⊤)
  have h3_le : (3 : WithTop ℕ∞) ≤ ∞ :=
    WithTop.coe_le_coe.mpr (le_top : (3 : ℕ∞) ≤ ⊤)
  have hS₁_open : IsOpen (Metric.ball y₀ R.ρ₁ ×ˢ Metric.ball (0 : ℂ) R.ρ₁) :=
    isOpen_ball.prod isOpen_ball
  have hΨ_contAt : ∀ {y : EB} {z : ℂ}, y ∈ Metric.ball y₀ R.ρ₁ → z ∈ Metric.ball (0 : ℂ) R.ρ₁ →
      ContMDiffAt 𝓘(ℝ, EB × ℂ) 𝓘(ℝ, ET) 3 (fun q => R.Ψ q.1 q.2) (y, z) := fun hy hz =>
    R.Ψ_contMDiff₁.contMDiffAt (hS₁_open.mem_nhds (Set.mk_mem_prod hy hz))
  have hΨ_mdiffAt : ∀ {y : EB} {z : ℂ}, y ∈ Metric.ball y₀ R.ρ₁ → z ∈ Metric.ball (0 : ℂ) R.ρ₁ →
      MDifferentiableAt 𝓘(ℝ, EB × ℂ) 𝓘(ℝ, ET) (fun q => R.Ψ q.1 q.2) (y, z) := fun hy hz =>
    (hΨ_contAt hy hz).mdifferentiableAt h1_le_3
  have hΨy_mdiffAt : ∀ {y : EB} {z : ℂ}, y ∈ Metric.ball y₀ R.ρ₁ → z ∈ Metric.ball (0 : ℂ) R.ρ₁ →
      MDifferentiableAt 𝓘(ℝ, ℂ) 𝓘(ℝ, ET) (fun ζ => R.Ψ y ζ) z := fun {y} {z} hy hz => by
    have hinc : ContMDiffAt 𝓘(ℝ, ℂ) 𝓘(ℝ, EB × ℂ) 3 (fun ζ : ℂ => (y, ζ)) z :=
      contMDiffAt_const.prod_mk_space contMDiffAt_id
    exact ((hΨ_contAt hy hz).comp z hinc).mdifferentiableAt h1_le_3
  -- `mfderiv (R.Ψ y ·) z v = mfderiv (fun q => R.Ψ q.1 q.2) (y, z) (0, v)`
  have hΨ_slice_deriv : ∀ y ∈ Metric.ball y₀ R.ρ₁, ∀ z ∈ Metric.ball (0 : ℂ) R.ρ₁, ∀ v : ℂ,
      mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ET) (fun ζ => R.Ψ y ζ) z v =
        mfderiv 𝓘(ℝ, EB × ℂ) 𝓘(ℝ, ET) (fun q => R.Ψ q.1 q.2) (y, z) (0, v) := by
    intro y hy z hz v
    have hinc : MDifferentiableAt 𝓘(ℝ, ℂ) 𝓘(ℝ, EB × ℂ) (fun ζ : ℂ => (y, ζ)) z :=
      ((contMDiffAt_const (n := ∞)).prod_mk_space contMDiffAt_id).mdifferentiableAt (by simp)
    have hcomp := mfderiv_comp z (hΨ_mdiffAt hy hz) hinc
    have hinc_d : mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, EB × ℂ) (fun ζ : ℂ => (y, ζ)) z v = ((0 : EB), v) := by
      have hfd : HasFDerivAt (fun ζ : ℂ => (y, ζ))
          ((0 : ℂ →L[ℝ] EB).prod (ContinuousLinearMap.id ℝ ℂ)) z :=
        (hasFDerivAt_const y z).prod (hasFDerivAt_id z)
      rw [mfderiv_eq_fderiv, hfd.fderiv]
      rfl
    have h1 := congrArg (fun (T : ℂ →L[ℝ] TangentSpace 𝓘(ℝ, ET) (R.Ψ y z)) => T v) hcomp
    change mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ET) (fun ζ => R.Ψ y ζ) z v =
      mfderiv 𝓘(ℝ, EB × ℂ) 𝓘(ℝ, ET) (fun q => R.Ψ q.1 q.2) (y, z)
        (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, EB × ℂ) (fun ζ : ℂ => (y, ζ)) z v) at h1
    rw [hinc_d] at h1
    exact h1
  -- Verticality of `mfderiv (R.Ψ y ·) z`
  have hvert_Ψ : ∀ y ∈ Metric.ball y₀ R.ρ₁, ∀ z ∈ Metric.ball (0 : ℂ) R.ρ₁, ∀ v : ℂ,
      mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ET) (fun ζ => R.Ψ y ζ) z v ∈
        P.F.vertical 𝓘(ℝ, EB) 𝓘(ℝ, ET) (R.Ψ y z) := by
    intro y hy z hz v
    change mfderiv 𝓘(ℝ, ET) 𝓘(ℝ, EB) P.F.proj (R.Ψ y z)
      (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ET) (fun ζ => R.Ψ y ζ) z v) = 0
    have hproj_at : MDifferentiableAt 𝓘(ℝ, ET) 𝓘(ℝ, EB) P.F.proj (R.Ψ y z) :=
      P.geom.projection.contMDiffAt.mdifferentiableAt (by simp)
    have hcomp := mfderiv_comp z hproj_at (hΨy_mdiffAt hy hz)
    have hev : (P.F.proj ∘ fun ζ => R.Ψ y ζ) =ᶠ[𝓝 z] fun _ => eB.symm y := by
      filter_upwards [isOpen_ball.mem_nhds hz] with ζ hζ
      have hu := R.Ψ_in_U y hy ζ hζ
      simp only [Function.comp_apply]
      calc P.F.proj (R.Ψ y ζ) = eB.symm (eB (P.F.proj (R.Ψ y ζ))) := (eB.left_inv hu.2.2.1).symm
        _ = eB.symm y := by rw [hu.2.2.2.2.1]
    have hzero : mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, EB) (P.F.proj ∘ fun ζ => R.Ψ y ζ) z = 0 := by
      rw [hev.mfderiv_eq, mfderiv_const]
    have h1 := congrArg (fun (T : ℂ →L[ℝ] TangentSpace 𝓘(ℝ, EB) (P.F.proj (R.Ψ y z))) => T v) hcomp
    simp only [ContinuousLinearMap.comp_apply, hzero, ContinuousLinearMap.zero_apply] at h1
    exact h1.symm
  -- `mfderiv R.π₂ (R.Ψ y z) (mfderiv (R.Ψ y ·) z c) = c`
  have hπ₂_dΨ : ∀ y ∈ Metric.ball y₀ R.ρ₁, ∀ z ∈ Metric.ball (0 : ℂ) R.ρ₁, ∀ c : ℂ,
      mfderiv 𝓘(ℝ, ET) 𝓘(ℝ, ℂ) R.π₂ (R.Ψ y z) (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ET) (fun ζ => R.Ψ y ζ) z c) = c := by
    intro y hy z hz c
    have hu := R.Ψ_in_U y hy z hz
    have hπ₂_at : MDifferentiableAt 𝓘(ℝ, ET) 𝓘(ℝ, ℂ) R.π₂ (R.Ψ y z) :=
      (R.π₂_contMDiff_src.contMDiffAt (eT.open_source.mem_nhds hu.2.1)).mdifferentiableAt (by simp)
    have hcomp := mfderiv_comp z hπ₂_at (hΨy_mdiffAt hy hz)
    have hev : (R.π₂ ∘ fun ζ => R.Ψ y ζ) =ᶠ[𝓝 z] id := by
      filter_upwards [isOpen_ball.mem_nhds hz] with ζ hζ
      exact (R.Ψ_in_U y hy ζ hζ).2.2.2.2.2
    have hid : mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) (R.π₂ ∘ fun ζ => R.Ψ y ζ) z = ContinuousLinearMap.id ℝ ℂ := by
      rw [hev.mfderiv_eq, mfderiv_id]
      rfl
    have h1 := congrArg (fun (T : ℂ →L[ℝ] ℂ) => T c) hcomp
    simp only [ContinuousLinearMap.comp_apply, hid, ContinuousLinearMap.id_apply] at h1
    exact h1.symm
  -- Retract identity on `vertical (R.Ψ y z)`
  have hretract : ∀ y (hy : y ∈ Metric.ball y₀ R.ρ₁), ∀ z (hz : z ∈ Metric.ball (0 : ℂ) R.ρ₁),
      ∀ v : P.F.vertical 𝓘(ℝ, EB) 𝓘(ℝ, ET) (R.Ψ y z),
        mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ET) (fun ζ => R.Ψ y ζ) z
          (mfderiv 𝓘(ℝ, ET) 𝓘(ℝ, ℂ) R.π₂ (R.Ψ y z) v.val) = v.val := by
    intro y hy z hz v
    have hu := R.Ψ_in_U y hy z hz
    have hev_id : ((fun r : EB × ℂ => R.Ψ r.1 r.2) ∘ fun q : P.T => (eB (P.F.proj q), R.π₂ q)) =ᶠ[𝓝 (R.Ψ y z)] id := by
      have hsrc : eT.source ∈ 𝓝 (R.Ψ y z) := eT.open_source.mem_nhds hu.2.1
      have hball_pre : eT ⁻¹' Metric.ball x₀ R.rX ∈ 𝓝 (R.Ψ y z) :=
        (eT.continuousOn.continuousAt hsrc).preimage_mem_nhds (isOpen_ball.mem_nhds hu.1)
      filter_upwards [Filter.inter_mem hsrc hball_pre] with q ⟨hq_src, hq_ball⟩
      exact (R.V₀_props q hq_src hq_ball).2.2
    have hpair_at : MDifferentiableAt 𝓘(ℝ, ET) 𝓘(ℝ, EB × ℂ)
        (fun q => (eB (P.F.proj q), R.π₂ q)) (R.Ψ y z) := by
      have h1 : ContMDiffAt 𝓘(ℝ, ET) 𝓘(ℝ, EB) ∞ (fun q => eB (P.F.proj q)) (R.Ψ y z) :=
        (contMDiffOn_chart.contMDiffAt (eB.open_source.mem_nhds hu.2.2.1)).comp (R.Ψ y z)
          P.geom.projection.contMDiffAt
      have h2 : ContMDiffAt 𝓘(ℝ, ET) 𝓘(ℝ, ℂ) ∞ R.π₂ (R.Ψ y z) :=
        R.π₂_contMDiff_src.contMDiffAt (eT.open_source.mem_nhds hu.2.1)
      exact (h1.prod_mk_space h2).mdifferentiableAt (by simp)
    have hΨ_at : MDifferentiableAt 𝓘(ℝ, EB × ℂ) 𝓘(ℝ, ET) (fun r => R.Ψ r.1 r.2)
        (eB (P.F.proj (R.Ψ y z)), R.π₂ (R.Ψ y z)) := by
      rw [hu.2.2.2.2.1, hu.2.2.2.2.2]
      exact hΨ_mdiffAt hy hz
    have hcomp := mfderiv_comp (R.Ψ y z) hΨ_at hpair_at
    have hid : mfderiv 𝓘(ℝ, ET) 𝓘(ℝ, ET)
        ((fun r : EB × ℂ => R.Ψ r.1 r.2) ∘ fun q => (eB (P.F.proj q), R.π₂ q)) (R.Ψ y z) =
        ContinuousLinearMap.id ℝ (TangentSpace 𝓘(ℝ, ET) (R.Ψ y z)) := by
      rw [hev_id.mfderiv_eq, mfderiv_id]
    have h1 := congrArg (fun (T : TangentSpace 𝓘(ℝ, ET) (R.Ψ y z) →L[ℝ]
        TangentSpace 𝓘(ℝ, ET) (R.Ψ y z)) => T v.val) hcomp
    dsimp only at h1
    rw [hid, ContinuousLinearMap.id_apply] at h1
    change v.val = mfderiv 𝓘(ℝ, EB × ℂ) 𝓘(ℝ, ET) (fun r => R.Ψ r.1 r.2)
        (eB (P.F.proj (R.Ψ y z)), R.π₂ (R.Ψ y z))
        (mfderiv 𝓘(ℝ, ET) 𝓘(ℝ, EB × ℂ) (fun q => (eB (P.F.proj q), R.π₂ q)) (R.Ψ y z) v.val) at h1
    have hpair_val : mfderiv 𝓘(ℝ, ET) 𝓘(ℝ, EB × ℂ) (fun q => (eB (P.F.proj q), R.π₂ q)) (R.Ψ y z) v.val =
        ((0 : EB), mfderiv 𝓘(ℝ, ET) 𝓘(ℝ, ℂ) R.π₂ (R.Ψ y z) v.val) := by
      refine Prod.ext ?_ ?_
      · have hfst_m : MDifferentiableAt 𝓘(ℝ, EB × ℂ) 𝓘(ℝ, EB) Prod.fst
            (eB (P.F.proj (R.Ψ y z)), R.π₂ (R.Ψ y z)) :=
          (contMDiff_iff_contDiff.mpr (contDiff_fst (n := ∞))).contMDiffAt.mdifferentiableAt (by simp)
        have hc1 := mfderiv_comp (R.Ψ y z) hfst_m hpair_at
        have hfst_d : mfderiv 𝓘(ℝ, EB × ℂ) 𝓘(ℝ, EB) Prod.fst
            (eB (P.F.proj (R.Ψ y z)), R.π₂ (R.Ψ y z)) = ContinuousLinearMap.fst ℝ EB ℂ := by
          rw [mfderiv_eq_fderiv]
          exact (ContinuousLinearMap.fst ℝ EB ℂ).hasFDerivAt.fderiv
        have h1a := congrArg (fun (T : TangentSpace 𝓘(ℝ, ET) (R.Ψ y z) →L[ℝ] EB) => T v.val) hc1
        dsimp only at h1a
        rw [hfst_d] at h1a
        change mfderiv 𝓘(ℝ, ET) 𝓘(ℝ, EB) (Prod.fst ∘ fun q => (eB (P.F.proj q), R.π₂ q)) (R.Ψ y z) v.val =
            (mfderiv 𝓘(ℝ, ET) 𝓘(ℝ, EB × ℂ) (fun q => (eB (P.F.proj q), R.π₂ q)) (R.Ψ y z) v.val).1 at h1a
        rw [← h1a]
        have heB_m : MDifferentiableAt 𝓘(ℝ, EB) 𝓘(ℝ, EB) eB (P.F.proj (R.Ψ y z)) :=
          ((contMDiffOn_chart (n := ∞)).contMDiffAt (eB.open_source.mem_nhds hu.2.2.1)).mdifferentiableAt (by simp)
        have hc2 := mfderiv_comp (R.Ψ y z) heB_m (P.geom.projection.contMDiffAt.mdifferentiableAt (by simp))
        have hv0 : mfderiv 𝓘(ℝ, ET) 𝓘(ℝ, EB) P.F.proj (R.Ψ y z) v.val = 0 := v.property
        have h2a := congrArg (fun (T : TangentSpace 𝓘(ℝ, ET) (R.Ψ y z) →L[ℝ] EB) => T v.val) hc2
        change mfderiv 𝓘(ℝ, ET) 𝓘(ℝ, EB) (eB ∘ P.F.proj) (R.Ψ y z) v.val =
            mfderiv 𝓘(ℝ, EB) 𝓘(ℝ, EB) eB (P.F.proj (R.Ψ y z))
              (mfderiv 𝓘(ℝ, ET) 𝓘(ℝ, EB) P.F.proj (R.Ψ y z) v.val) at h2a
        rw [hv0, map_zero] at h2a
        exact h2a
      · have hsnd_m : MDifferentiableAt 𝓘(ℝ, EB × ℂ) 𝓘(ℝ, ℂ) Prod.snd
            (eB (P.F.proj (R.Ψ y z)), R.π₂ (R.Ψ y z)) :=
          (contMDiff_iff_contDiff.mpr (contDiff_snd (n := ∞))).contMDiffAt.mdifferentiableAt (by simp)
        have hc1 := mfderiv_comp (R.Ψ y z) hsnd_m hpair_at
        have hsnd_d : mfderiv 𝓘(ℝ, EB × ℂ) 𝓘(ℝ, ℂ) Prod.snd
            (eB (P.F.proj (R.Ψ y z)), R.π₂ (R.Ψ y z)) = ContinuousLinearMap.snd ℝ EB ℂ := by
          rw [mfderiv_eq_fderiv]
          exact (ContinuousLinearMap.snd ℝ EB ℂ).hasFDerivAt.fderiv
        have h1a := congrArg (fun (T : TangentSpace 𝓘(ℝ, ET) (R.Ψ y z) →L[ℝ] ℂ) => T v.val) hc1
        dsimp only at h1a
        rw [hsnd_d] at h1a
        exact h1a.symm
    rw [hpair_val, hu.2.2.2.2.1, hu.2.2.2.2.2] at h1
    rw [hΨ_slice_deriv y hy z hz]
    exact h1.symm
  -- Define pullback `J : EB × ℂ → ℂ →L[ℝ] ℂ`
  let J_fun : EB × ℂ → ℂ → ℂ := fun q v =>
    if hq : q ∈ Metric.ball y₀ R.ρ₁ ×ˢ Metric.ball (0 : ℂ) R.ρ₁ then
      mfderiv 𝓘(ℝ, ET) 𝓘(ℝ, ℂ) R.π₂ (R.Ψ q.1 q.2)
        ((P.geom.j (R.Ψ q.1 q.2) (R.Ψ_in_U q.1 hq.1 q.2 hq.2).2.2.2.1
          ⟨mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ET) (fun ζ => R.Ψ q.1 ζ) q.2 v,
           hvert_Ψ q.1 hq.1 q.2 hq.2 v⟩).val)
    else Complex.I * v
  let J : EB × ℂ → ℂ →L[ℝ] ℂ := fun q =>
    if hq : q ∈ Metric.ball y₀ R.ρ₁ ×ˢ Metric.ball (0 : ℂ) R.ρ₁ then
      ({ toFun := fun v => J_fun q v
         map_add' := fun v₁ v₂ => by
           simp only [J_fun, dif_pos hq]
           have hadd : (⟨mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ET) (fun ζ => R.Ψ q.1 ζ) q.2 (v₁ + v₂),
               hvert_Ψ q.1 hq.1 q.2 hq.2 (v₁ + v₂)⟩ :
               P.F.vertical 𝓘(ℝ, EB) 𝓘(ℝ, ET) (R.Ψ q.1 q.2)) =
             ⟨mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ET) (fun ζ => R.Ψ q.1 ζ) q.2 v₁,
               hvert_Ψ q.1 hq.1 q.2 hq.2 v₁⟩ +
             ⟨mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ET) (fun ζ => R.Ψ q.1 ζ) q.2 v₂,
               hvert_Ψ q.1 hq.1 q.2 hq.2 v₂⟩ := by
             ext; exact map_add _ _ _
           rw [hadd, map_add, Submodule.coe_add, map_add]
         map_smul' := fun r v => by
           simp only [J_fun, dif_pos hq, RingHom.id_apply]
           have hsm : (⟨mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ET) (fun ζ => R.Ψ q.1 ζ) q.2 (r • v),
               hvert_Ψ q.1 hq.1 q.2 hq.2 (r • v)⟩ :
               P.F.vertical 𝓘(ℝ, EB) 𝓘(ℝ, ET) (R.Ψ q.1 q.2)) =
             r • ⟨mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ET) (fun ζ => R.Ψ q.1 ζ) q.2 v,
               hvert_Ψ q.1 hq.1 q.2 hq.2 v⟩ := by
             ext; exact map_smul _ _ _
           rw [hsm, map_smul, Submodule.coe_smul, map_smul] } : ℂ →ₗ[ℝ] ℂ).toContinuousLinearMap
    else (ContinuousLinearMap.mul ℝ ℂ Complex.I)
  have hJ_apply : ∀ y (hy : y ∈ Metric.ball y₀ R.ρ₁), ∀ z (hz : z ∈ Metric.ball (0 : ℂ) R.ρ₁), ∀ v : ℂ,
      J (y, z) v = mfderiv 𝓘(ℝ, ET) 𝓘(ℝ, ℂ) R.π₂ (R.Ψ y z)
        ((P.geom.j (R.Ψ y z) (R.Ψ_in_U y hy z hz).2.2.2.1
          ⟨mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ET) (fun ζ => R.Ψ y ζ) z v, hvert_Ψ y hy z hz v⟩).val) := by
    intro y hy z hz v
    have hq : (y, z) ∈ Metric.ball y₀ R.ρ₁ ×ˢ Metric.ball (0 : ℂ) R.ρ₁ := Set.mk_mem_prod hy hz
    simp only [J, dif_pos hq, LinearMap.coe_toContinuousLinearMap', LinearMap.coe_mk,
      AddHom.coe_mk, J_fun]
  have hJ_vert : ∀ y (hy : y ∈ Metric.ball y₀ R.ρ₁), ∀ z (hz : z ∈ Metric.ball (0 : ℂ) R.ρ₁),
      ∀ (v : P.F.vertical 𝓘(ℝ, EB) 𝓘(ℝ, ET) (R.Ψ y z)),
        mfderiv 𝓘(ℝ, ET) 𝓘(ℝ, ℂ) R.π₂ (R.Ψ y z)
          ((P.geom.j (R.Ψ y z) (R.Ψ_in_U y hy z hz).2.2.2.1 v).val) =
        J (y, z) (mfderiv 𝓘(ℝ, ET) 𝓘(ℝ, ℂ) R.π₂ (R.Ψ y z) v.val) := by
    intro y hy z hz v
    rw [hJ_apply y hy z hz]
    have hsub : v = ⟨mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ET) (fun ζ => R.Ψ y ζ) z
        (mfderiv 𝓘(ℝ, ET) 𝓘(ℝ, ℂ) R.π₂ (R.Ψ y z) v.val),
        hvert_Ψ y hy z hz _⟩ := Subtype.ext (hretract y hy z hz v).symm
    conv_lhs => rw [hsub]
  have hJ_sq : ∀ q ∈ Metric.ball y₀ R.ρ₁ ×ˢ Metric.ball (0 : ℂ) R.ρ₁, ∀ v : ℂ,
      J q (J q v) = -v := by
    intro ⟨y, z⟩ ⟨hy, hz⟩ v
    let w : P.F.vertical 𝓘(ℝ, EB) 𝓘(ℝ, ET) (R.Ψ y z) :=
      ⟨mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ET) (fun ζ => R.Ψ y ζ) z v, hvert_Ψ y hy z hz v⟩
    have h1 : J (y, z) v = mfderiv 𝓘(ℝ, ET) 𝓘(ℝ, ℂ) R.π₂ (R.Ψ y z)
        ((P.geom.j (R.Ψ y z) (R.Ψ_in_U y hy z hz).2.2.2.1 w).val) :=
      hJ_apply y hy z hz v
    rw [h1, ← hJ_vert y hy z hz (P.geom.j (R.Ψ y z) (R.Ψ_in_U y hy z hz).2.2.2.1 w),
      P.geom.sq, Submodule.coe_neg, map_neg]
    exact congrArg Neg.neg (hπ₂_dΨ y hy z hz v)
  -- Value at `(y₀, 0)`: `J (y₀, 0) 1 = I`
  have hJ_center : J (y₀, 0) 1 = Complex.I := by
    have hy₀_mem : y₀ ∈ Metric.ball y₀ R.ρ₁ := mem_ball_self R.hρ₁
    have hz₀_mem : (0 : ℂ) ∈ Metric.ball (0 : ℂ) R.ρ₁ := mem_ball_self R.hρ₁
    let v₁ : P.F.vertical 𝓘(ℝ, EB) 𝓘(ℝ, ET) ((P.geom.norm b₀).ν R.z₀).val :=
      (P.geom.norm b₀).dν R.z₀ (1 : ℂ)
    have hsm_ν : ((P.geom.norm b₀).ν R.z₀).val ∈ P.F.smoothLocus 𝓘(ℝ, EB) 𝓘(ℝ, ET) := by
      rw [R.hz₀_val, ← R.Ψ_center]
      exact (R.Ψ_in_U y₀ hy₀_mem 0 hz₀_mem).2.2.2.1
    have hcompat := P.geom.compatible b₀ R.z₀ hsm_ν (1 : ℂ)
    have hcompat_val : ((P.geom.j ((P.geom.norm b₀).ν R.z₀).val hsm_ν v₁).val : ET) =
        mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ET) (fun q => ((P.geom.norm b₀).ν q).val) R.z₀ Complex.I := by
      have h1 := congrArg Subtype.val hcompat
      simpa only [v₁, AN.FibreNormalization.dν, AN.NormalizingSurface.j, mul_one, id_eq] using h1
    let v₁' : P.F.vertical 𝓘(ℝ, EB) 𝓘(ℝ, ET) (R.Ψ y₀ 0) :=
      ⟨mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ET) (fun q => ((P.geom.norm b₀).ν q).val) R.z₀ (1 : ℂ), by
        have heq : R.Ψ y₀ 0 = ((P.geom.norm b₀).ν R.z₀).val := R.Ψ_center.trans R.hz₀_val.symm
        exact heq.symm ▸ (P.geom.norm b₀).vertical R.z₀ (1 : ℂ)⟩
    have hπ₂_v₁' : (mfderiv 𝓘(ℝ, ET) 𝓘(ℝ, ℂ) R.π₂ (R.Ψ y₀ 0) v₁'.val : ℂ) = (1 : ℂ) := by
      change mfderiv 𝓘(ℝ, ET) 𝓘(ℝ, ℂ) R.π₂ (R.Ψ y₀ 0)
        (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ET) (fun q => ((P.geom.norm b₀).ν q).val) R.z₀ (1 : ℂ)) = (1 : ℂ)
      rw [R.Ψ_center]
      exact R.π₂_dν₀ (1 : ℂ)
    have hj_v₁' : ((P.geom.j (R.Ψ y₀ 0) (R.Ψ_in_U y₀ hy₀_mem 0 hz₀_mem).2.2.2.1 v₁').val : ET) =
        mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ET) (fun q => ((P.geom.norm b₀).ν q).val) R.z₀ Complex.I := by
      have heq : R.Ψ y₀ 0 = ((P.geom.norm b₀).ν R.z₀).val := R.Ψ_center.trans R.hz₀_val.symm
      exact (j_val_congr P heq _ hsm_ν v₁' v₁ rfl).trans hcompat_val
    have hJv := hJ_vert y₀ hy₀_mem 0 hz₀_mem v₁'
    change mfderiv 𝓘(ℝ, ET) 𝓘(ℝ, ℂ) R.π₂ (R.Ψ y₀ 0)
        ((P.geom.j (R.Ψ y₀ 0) (R.Ψ_in_U y₀ hy₀_mem 0 hz₀_mem).2.2.2.1 v₁').val : ET) =
      J (y₀, 0) (mfderiv 𝓘(ℝ, ET) 𝓘(ℝ, ℂ) R.π₂ (R.Ψ y₀ 0) v₁'.val : ℂ) at hJv
    rw [hπ₂_v₁', hj_v₁'] at hJv
    rw [← hJv, R.Ψ_center]
    exact R.π₂_dν₀ Complex.I
  -- Smoothness of `q ↦ J q 1` on `ball y₀ R.ρ₁ ×ˢ ball 0 R.ρ₁` via `P.geom.smooth_j`
  have hJ1_smooth : ContDiffOn ℝ 2 (fun q : EB × ℂ => J q 1)
      (Metric.ball y₀ R.ρ₁ ×ˢ Metric.ball (0 : ℂ) R.ρ₁) := by
    obtain ⟨g, hg_smooth, hg_eq⟩ := P.geom.smooth_j
    let S₁ : Set (EB × ℂ) := Metric.ball y₀ R.ρ₁ ×ˢ Metric.ball (0 : ℂ) R.ρ₁
    let sec : EB × ℂ → TangentBundle 𝓘(ℝ, EB × ℂ) (EB × ℂ) :=
      fun q => (tangentBundleModelSpaceHomeomorph 𝓘(ℝ, EB × ℂ)).symm (q, ((0 : EB), (1 : ℂ)))
    have hsec_m : ContMDiff 𝓘(ℝ, EB × ℂ) 𝓘(ℝ, EB × ℂ).tangent 2 sec := by
      refine (contMDiff_tangentBundleModelSpaceHomeomorph_symm (I := 𝓘(ℝ, EB × ℂ)) (n := (2 : ℕ∞))).comp ?_
      rw [contMDiff_iff]
      refine ⟨continuous_id.prod_mk continuous_const, fun _ _ => ?_⟩
      exact (contDiff_id.prod contDiff_const).contDiffOn
    have hΨ_tm : ContMDiffOn 𝓘(ℝ, EB × ℂ).tangent 𝓘(ℝ, ET).tangent 2
        (tangentMapWithin 𝓘(ℝ, EB × ℂ) 𝓘(ℝ, ET) (fun q => R.Ψ q.1 q.2) S₁)
        (Bundle.TotalSpace.proj ⁻¹' S₁) :=
      R.Ψ_contMDiff₁.contMDiffOn_tangentMapWithin
        (WithTop.coe_le_coe.mpr (by decide : (2 : ℕ∞) + 1 ≤ 3)) hS₁_open.uniqueMDiffOn
    have hγ_m : ContMDiffOn 𝓘(ℝ, EB × ℂ) 𝓘(ℝ, ET).tangent 2
        (fun q => tangentMapWithin 𝓘(ℝ, EB × ℂ) 𝓘(ℝ, ET) (fun r => R.Ψ r.1 r.2) S₁ (sec q)) S₁ :=
      hΨ_tm.comp hsec_m.contMDiffOn fun q hq => hq
    have hγ_eq : ∀ q ∈ S₁,
        tangentMapWithin 𝓘(ℝ, EB × ℂ) 𝓘(ℝ, ET) (fun r => R.Ψ r.1 r.2) S₁ (sec q) =
        ⟨R.Ψ q.1 q.2, mfderiv 𝓘(ℝ, EB × ℂ) 𝓘(ℝ, ET) (fun r => R.Ψ r.1 r.2) q (0, 1)⟩ := by
      intro q hq
      have hm : mfderivWithin 𝓘(ℝ, EB × ℂ) 𝓘(ℝ, ET) (fun r => R.Ψ r.1 r.2) S₁ q =
          mfderiv 𝓘(ℝ, EB × ℂ) 𝓘(ℝ, ET) (fun r => R.Ψ r.1 r.2) q :=
        mfderivWithin_eq_mfderiv (hS₁_open.uniqueMDiffWithinAt hq) (hΨ_mdiffAt hq.1 hq.2)
      have hsec_eq : sec q = ⟨q, ((0 : EB), (1 : ℂ))⟩ := rfl
      rw [hsec_eq]
      exact Bundle.TotalSpace.ext rfl (by simp only [tangentMapWithin, hm]; exact HEq.rfl)
    have hγ_maps : Set.MapsTo
        (fun q => tangentMapWithin 𝓘(ℝ, EB × ℂ) 𝓘(ℝ, ET) (fun r => R.Ψ r.1 r.2) S₁ (sec q)) S₁
        {p | p.proj ∈ P.F.smoothLocus 𝓘(ℝ, EB) 𝓘(ℝ, ET) ∧
          p.snd ∈ P.F.vertical 𝓘(ℝ, EB) 𝓘(ℝ, ET) p.proj} := by
      intro ⟨y, z⟩ hq
      dsimp only
      rw [hγ_eq (y, z) hq]
      refine ⟨(R.Ψ_in_U y hq.1 z hq.2).2.2.2.1, ?_⟩
      change mfderiv 𝓘(ℝ, EB × ℂ) 𝓘(ℝ, ET) (fun r => R.Ψ r.1 r.2) (y, z) (0, 1) ∈ _
      rw [← hΨ_slice_deriv y hq.1 z hq.2 1]
      exact hvert_Ψ y hq.1 z hq.2 1
    have hgγ_m : ContMDiffOn 𝓘(ℝ, EB × ℂ) 𝓘(ℝ, ET).tangent 2
        (fun q => g (tangentMapWithin 𝓘(ℝ, EB × ℂ) 𝓘(ℝ, ET) (fun r => R.Ψ r.1 r.2) S₁ (sec q))) S₁ :=
      (hg_smooth.of_le h2_le_inf).comp hγ_m hγ_maps
    have hπ₂_tm : ContMDiffOn 𝓘(ℝ, ET).tangent 𝓘(ℝ, ℂ).tangent 2
        (tangentMapWithin 𝓘(ℝ, ET) 𝓘(ℝ, ℂ) R.π₂ eT.source)
        (Bundle.TotalSpace.proj ⁻¹' eT.source) :=
      (R.π₂_contMDiff_src.of_le h3_le).contMDiffOn_tangentMapWithin
        (WithTop.coe_le_coe.mpr (by decide : (2 : ℕ∞) + 1 ≤ 3)) eT.open_source.uniqueMDiffOn
    have hgγ_maps : Set.MapsTo
        (fun q => g (tangentMapWithin 𝓘(ℝ, EB × ℂ) 𝓘(ℝ, ET) (fun r => R.Ψ r.1 r.2) S₁ (sec q))) S₁
        (Bundle.TotalSpace.proj ⁻¹' eT.source) := by
      intro ⟨y, z⟩ hq
      dsimp only [Set.mem_preimage]
      rw [hγ_eq (y, z) hq]
      have hv : mfderiv 𝓘(ℝ, EB × ℂ) 𝓘(ℝ, ET) (fun r => R.Ψ r.1 r.2) (y, z) (0, 1) ∈
          P.F.vertical 𝓘(ℝ, EB) 𝓘(ℝ, ET) (R.Ψ y z) := by
        rw [← hΨ_slice_deriv y hq.1 z hq.2 1]; exact hvert_Ψ y hq.1 z hq.2 1
      have hge := hg_eq (R.Ψ y z) (R.Ψ_in_U y hq.1 z hq.2).2.2.2.1 ⟨_, hv⟩
      change (g ⟨R.Ψ y z, mfderiv 𝓘(ℝ, EB × ℂ) 𝓘(ℝ, ET) (fun r => R.Ψ r.1 r.2) (y, z) (0, 1)⟩).proj ∈ eT.source
      rw [hge]
      exact (R.Ψ_in_U y hq.1 z hq.2).2.1
    have hcomp_m : ContMDiffOn 𝓘(ℝ, EB × ℂ) 𝓘(ℝ, ℂ).tangent 2
        (fun q => tangentMapWithin 𝓘(ℝ, ET) 𝓘(ℝ, ℂ) R.π₂ eT.source
          (g (tangentMapWithin 𝓘(ℝ, EB × ℂ) 𝓘(ℝ, ET) (fun r => R.Ψ r.1 r.2) S₁ (sec q)))) S₁ :=
      hπ₂_tm.comp hgγ_m hgγ_maps
    have hsnd_m : ContMDiff 𝓘(ℝ, ℂ).tangent 𝓘(ℝ, ℂ) 2
        (fun x : TangentBundle 𝓘(ℝ, ℂ) ℂ => (tangentBundleModelSpaceHomeomorph 𝓘(ℝ, ℂ) x).2) := by
      refine ContMDiff.comp ?_ (contMDiff_tangentBundleModelSpaceHomeomorph (I := 𝓘(ℝ, ℂ)) (n := (2 : ℕ∞)))
      rw [contMDiff_iff]
      refine ⟨continuous_snd, fun _ _ => ?_⟩
      exact contDiff_snd.contDiffOn
    have hfinal_m : ContMDiffOn 𝓘(ℝ, EB × ℂ) 𝓘(ℝ, ℂ) 2
        (fun q => (tangentMapWithin 𝓘(ℝ, ET) 𝓘(ℝ, ℂ) R.π₂ eT.source
          (g (tangentMapWithin 𝓘(ℝ, EB × ℂ) 𝓘(ℝ, ET) (fun r => R.Ψ r.1 r.2) S₁ (sec q)))).2) S₁ :=
      hsnd_m.comp_contMDiffOn hcomp_m
    have hfinal_eq : Set.EqOn
        (fun q => (tangentMapWithin 𝓘(ℝ, ET) 𝓘(ℝ, ℂ) R.π₂ eT.source
          (g (tangentMapWithin 𝓘(ℝ, EB × ℂ) 𝓘(ℝ, ET) (fun r => R.Ψ r.1 r.2) S₁ (sec q)))).2)
        (fun q => J q 1) S₁ := by
      intro ⟨y, z⟩ hq
      have hv : mfderiv 𝓘(ℝ, EB × ℂ) 𝓘(ℝ, ET) (fun r => R.Ψ r.1 r.2) (y, z) (0, 1) ∈
          P.F.vertical 𝓘(ℝ, EB) 𝓘(ℝ, ET) (R.Ψ y z) := by
        rw [← hΨ_slice_deriv y hq.1 z hq.2 1]; exact hvert_Ψ y hq.1 z hq.2 1
      have hge := hg_eq (R.Ψ y z) (R.Ψ_in_U y hq.1 z hq.2).2.2.2.1 ⟨_, hv⟩
      have hπ₂_md : MDifferentiableAt 𝓘(ℝ, ET) 𝓘(ℝ, ℂ) R.π₂ (R.Ψ y z) :=
        (R.π₂_contMDiff_src.contMDiffAt (eT.open_source.mem_nhds (R.Ψ_in_U y hq.1 z hq.2).2.1)).mdifferentiableAt
          (by simp)
      have hπ₂_eq : mfderivWithin 𝓘(ℝ, ET) 𝓘(ℝ, ℂ) R.π₂ eT.source (R.Ψ y z) =
          mfderiv 𝓘(ℝ, ET) 𝓘(ℝ, ℂ) R.π₂ (R.Ψ y z) :=
        mfderivWithin_eq_mfderiv (eT.open_source.uniqueMDiffWithinAt (R.Ψ_in_U y hq.1 z hq.2).2.1) hπ₂_md
      dsimp only
      rw [hγ_eq (y, z) hq, hge]
      simp only [tangentMapWithin, hπ₂_eq, hJ_apply y hq.1 z hq.2 (1 : ℂ)]
      have hsub : (⟨mfderiv 𝓘(ℝ, EB × ℂ) 𝓘(ℝ, ET) (fun r => R.Ψ r.1 r.2) (y, z) (0, 1), hv⟩ :
          P.F.vertical 𝓘(ℝ, EB) 𝓘(ℝ, ET) (R.Ψ y z)) =
        ⟨mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ET) (fun ζ => R.Ψ y ζ) z (1 : ℂ), hvert_Ψ y hq.1 z hq.2 1⟩ :=
        Subtype.ext (hΨ_slice_deriv y hq.1 z hq.2 1).symm
      rw [hsub]
    exact contMDiffOn_iff_contDiffOn.mp (hfinal_m.congr hfinal_eq.symm)
  -- Shrink `R.ρ₁` to `ρ > 0` so `(J q 1).im > 0` on `ball y₀ ρ ×ˢ ball 0 ρ`
  have hJ1_contAt : ContinuousAt (fun q : EB × ℂ => (J q 1).im) (y₀, 0) :=
    Complex.continuous_im.continuousAt.comp
      (hJ1_smooth.continuousOn.continuousAt
        (hS₁_open.mem_nhds (Set.mk_mem_prod (mem_ball_self R.hρ₁) (mem_ball_self R.hρ₁))))
  have him_nhds : {q : EB × ℂ | 0 < (J q 1).im} ∈ 𝓝 (y₀, 0) :=
    hJ1_contAt.preimage_mem_nhds (isOpen_Ioi.mem_nhds (by simp [hJ_center]))
  obtain ⟨ρ₂, hρ₂, hball₂⟩ := Metric.mem_nhds_iff.mp him_nhds
  set ρ : ℝ := min R.ρ₁ ρ₂
  have hρ_pos : 0 < ρ := lt_min R.hρ₁ hρ₂
  have hρ_le₁ : ρ ≤ R.ρ₁ := min_le_left _ _
  have hρ_le₂ : ρ ≤ ρ₂ := min_le_right _ _
  have hsub₁ : Metric.ball y₀ ρ ×ˢ Metric.ball (0 : ℂ) ρ ⊆
      Metric.ball y₀ R.ρ₁ ×ˢ Metric.ball (0 : ℂ) R.ρ₁ :=
    Set.prod_mono (ball_subset_ball hρ_le₁) (ball_subset_ball hρ_le₁)
  have hJ_im_pos : ∀ q ∈ Metric.ball y₀ ρ ×ˢ Metric.ball (0 : ℂ) ρ, 0 < (J q 1).im := by
    intro ⟨y, z⟩ ⟨hy, hz⟩
    apply hball₂
    rw [Metric.mem_ball, Prod.dist_eq]
    exact max_lt (lt_of_lt_of_le (mem_ball.mp hy) hρ_le₂) (lt_of_lt_of_le (mem_ball.mp hz) hρ_le₂)
  have hJ_den_ne : ∀ q ∈ Metric.ball y₀ ρ ×ˢ Metric.ball (0 : ℂ) ρ,
      Complex.I - starRingEnd ℂ (J q 1) ≠ 0 := by
    intro q hq h0
    have him := congrArg Complex.im h0
    simp only [Complex.sub_im, Complex.I_im, Complex.conj_im, Complex.zero_im] at him
    have hpos := hJ_im_pos q hq
    linarith
  -- Define `W₀` and verify openness & inverse identities
  let V₀ : Set P.T := eT.source ∩ eT ⁻¹' Metric.ball x₀ R.rX
  have hV₀_open : IsOpen V₀ :=
    eT.continuousOn.isOpen_inter_preimage eT.open_source isOpen_ball
  let W₀ : Set P.T := V₀ ∩ (fun p => eB (P.F.proj p)) ⁻¹' Metric.ball y₀ ρ ∩ R.π₂ ⁻¹' Metric.ball 0 ρ
  have hW₀_open : IsOpen W₀ := by
    have hcont_proj : ContinuousOn (fun p => eB (P.F.proj p)) V₀ :=
      eB.continuousOn.comp P.F.proj_continuous.continuousOn fun p hp => (R.V₀_props p hp.1 hp.2).1
    have hcont_π₂ : ContinuousOn R.π₂ V₀ :=
      (R.π₂_contMDiff_src.continuousOn).mono fun _ h => h.1
    have h1 : IsOpen (V₀ ∩ (fun p => eB (P.F.proj p)) ⁻¹' Metric.ball y₀ ρ) :=
      hcont_proj.isOpen_inter_preimage hV₀_open isOpen_ball
    exact (hcont_π₂.mono fun _ h => h.1).isOpen_inter_preimage h1 isOpen_ball
  have hp₀_W₀ : p₀ ∈ W₀ := by
    refine ⟨⟨⟨hp₀_src, ?_⟩, ?_⟩, ?_⟩
    · simp only [mem_preimage, x₀]; exact mem_ball_self R.hrX
    · simp only [mem_preimage, hproj₀, y₀]; exact mem_ball_self hρ_pos
    · simp only [mem_preimage, R.π₂_center]; exact mem_ball_self hρ_pos
  have hΨ_mem_W₀ : ∀ y ∈ Metric.ball y₀ ρ, ∀ z ∈ Metric.ball (0 : ℂ) ρ, R.Ψ y z ∈ W₀ := by
    intro y hy z hz
    have hu := R.Ψ_in_U y (ball_subset_ball hρ_le₁ hy) z (ball_subset_ball hρ_le₁ hz)
    refine ⟨⟨⟨hu.2.1, hu.1⟩, ?_⟩, ?_⟩
    · change eB (P.F.proj (R.Ψ y z)) ∈ Metric.ball y₀ ρ
      rw [show eB (P.F.proj (R.Ψ y z)) = y from hu.2.2.2.2.1]
      exact hy
    · simp only [mem_preimage, hu.2.2.2.2.2]; exact hz
  -- Beltrami coefficient `μ`
  let μ : EB × ℂ → ℂ := fun q => (J q 1 - Complex.I) / (Complex.I - starRingEnd ℂ (J q 1))
  have hμ_smooth : ContDiffOn ℝ 2 μ (Metric.ball y₀ ρ ×ˢ Metric.ball (0 : ℂ) ρ) := by
    have hJ1_on : ContDiffOn ℝ 2 (fun q : EB × ℂ => J q 1)
        (Metric.ball y₀ ρ ×ˢ Metric.ball (0 : ℂ) ρ) := hJ1_smooth.mono hsub₁
    have hnum : ContDiffOn ℝ 2 (fun q : EB × ℂ => J q 1 - Complex.I)
        (Metric.ball y₀ ρ ×ˢ Metric.ball (0 : ℂ) ρ) := hJ1_on.sub contDiffOn_const
    have hconj : ContDiffOn ℝ 2 (fun q : EB × ℂ => starRingEnd ℂ (J q 1))
        (Metric.ball y₀ ρ ×ˢ Metric.ball (0 : ℂ) ρ) :=
      Complex.conjCLE.contDiff.comp_contDiffOn hJ1_on
    have hden : ContDiffOn ℝ 2 (fun q : EB × ℂ => Complex.I - starRingEnd ℂ (J q 1))
        (Metric.ball y₀ ρ ×ˢ Metric.ball (0 : ℂ) ρ) := contDiffOn_const.sub hconj
    have hinv : ContDiffOn ℝ 2 (fun q : EB × ℂ => (Complex.I - starRingEnd ℂ (J q 1))⁻¹)
        (Metric.ball y₀ ρ ×ˢ Metric.ball (0 : ℂ) ρ) :=
      ((contDiffOn_inv (𝕜 := ℂ) (n := 2)).restrict_scalars ℝ).comp hden hJ_den_ne
    simpa only [μ, div_eq_mul_inv] using hnum.mul hinv
  have hμ_center : μ (y₀, 0) = 0 := by
    simp only [μ, hJ_center, sub_self, zero_div]
  exact ⟨{
    ρB := ρ
    ρZ := ρ
    hρB := hρ_pos
    hρZ := hρ_pos
    Ψ := R.Ψ
    π₂ := R.π₂
    W₀ := W₀
    isOpen_W₀ := hW₀_open
    mem_W₀ := hp₀_W₀
    W₀_smooth := fun p hp => (R.V₀_props p hp.1.1.1 hp.1.1.2).2.1
    W₀_proj_source := fun p hp => (R.V₀_props p hp.1.1.1 hp.1.1.2).1
    Ψ_center := R.Ψ_center
    Ψ_contMDiff := R.Ψ_contMDiff₁.mono hsub₁
    π₂_contMDiff := R.π₂_contMDiff_src.mono fun p hp => hp.1.1.1
    Ψ_mem_W₀ := hΨ_mem_W₀
    proj_Ψ := fun y hy z hz =>
      (R.Ψ_in_U y (ball_subset_ball hρ_le₁ hy) z (ball_subset_ball hρ_le₁ hz)).2.2.2.2.1
    π₂_Ψ := fun y hy z hz =>
      (R.Ψ_in_U y (ball_subset_ball hρ_le₁ hy) z (ball_subset_ball hρ_le₁ hz)).2.2.2.2.2
    W₀_mapsTo := fun p hp =>
      ⟨hp.1.2, hp.2, (R.V₀_props p hp.1.1.1 hp.1.1.2).2.2⟩
    J := J
    J_sq := fun q hq v => hJ_sq q (hsub₁ hq) v
    J_im_pos := hJ_im_pos
    J_den_ne := hJ_den_ne
    J_center := hJ_center
    J_vertical := fun y hy z hz v =>
      hJ_vert y (ball_subset_ball hρ_le₁ hy) z (ball_subset_ball hρ_le₁ hz) v
    μ := μ
    μ_def := fun _ => rfl
    μ_contDiffOn := hμ_smooth
    μ_center := hμ_center
  }⟩

/-- Existence of a local smooth submersion trivialization at any smooth point of a
`DM.CurvePatch 0 n`. -/
theorem exists_smoothFibreTrivialization {n : ℕ} (P : DM.CurvePatch 0 n)
    (b₀ : P.B) (p₀ : P.T) (hproj₀ : P.F.proj p₀ = b₀)
    (hsmooth₀ : p₀ ∈ P.F.smoothLocus 𝓘(ℝ, DM.BaseModel 0 n) 𝓘(ℝ, DM.TotalModel 0 n)) :
    Nonempty (SmoothFibreTrivialization P b₀ p₀) := by
  obtain ⟨R⟩ := exists_rawTrivialization P b₀ p₀ hproj₀ hsmooth₀
  exact build_smoothFibreTrivialization P b₀ p₀ hproj₀ R

end ImplicitAtlas.Impl.Full.XP.Completion.HamiltonianFloer.TrajDMUnique.Cont.Isothermal
