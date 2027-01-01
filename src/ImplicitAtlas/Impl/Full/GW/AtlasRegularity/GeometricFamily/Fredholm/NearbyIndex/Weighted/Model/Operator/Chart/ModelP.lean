import Mathlib
import ImplicitAtlas.Impl.Full.GW.AtlasRegularity.GeometricFamily.Fredholm.NearbyIndex.Weighted.Model.Operator.Chart.Fibre

/-!
# Parallel-transported differential `modelP` of the chart-local exponential map

Defines `modelDExp` and `modelP`, proves joint `C^∞` smoothness `contDiffOn_modelP`, linearity
in the direction slot, and `modelP_zero_snd : modelP (y, 0) (0, τ) = τ`.
-/

noncomputable section
open scoped Manifold ContDiff Topology
open ImplicitAtlas.Full ImplicitAtlas.Full.GW ImplicitAtlas.Full.GW.AtlasFamily
open ImplicitAtlas.Full.GW.AtlasFamily.FredholmParts.Index.Weighted.Model
open ImplicitAtlas.Full.AN ImplicitAtlas.Full.EL
open ImplicitAtlas.Impl.Full.GW.AtlasRegularity.GeometricFamily.TwoPaths.CoreDefect
open ImplicitAtlas.Impl.Full.GW.AtlasRegularity.GeometricFamily.Fredholm.NearbyIndex.Weighted.Model.Atlas
open Set Metric Topology Filter Bundle

namespace ImplicitAtlas.Impl.Full.GW.AtlasRegularity.GeometricFamily.Fredholm.NearbyIndex.Weighted.Model.Operator.Chart

set_option maxHeartbeats 4000000
set_option maxRecDepth 4000

variable {I : Context} {g : G I}

/-- Derivative of `modelExp` in `T_{modelExp t} X`. -/
def modelDExp (hg : g.Good) {p : g.D.P} (hp : p ∈ g.D.Ω) (a : ModelChart g p)
    (t v : PlaneCoord × I.R) : I.V :=
  mfderiv 𝓘(ℝ, PlaneCoord × I.R) 𝓘(ℝ, I.V) (modelExp hg hp a) t v

/-- Parallel-transported derivative of `modelExp`, expressed in `modelSrcTriv`. -/
def modelP (hg : g.Good) {p : g.D.P} (hp : p ∈ g.D.Ω) (a : ModelChart g p)
    (t v : PlaneCoord × I.R) : I.R :=
  modelSrcTriv hg hp a ((modelChart hg hp a).symm t.1)
    (g.tube.pt (modelExp hg hp a t) (modelU hg hp a t.1) (modelDExp hg hp a t v))

lemma contDiffOn_modelP (hg : g.Good) {p : g.D.P} (hp : p ∈ g.D.Ω) (a : ModelChart g p) :
    ContDiffOn ℝ ∞
      (fun q : (PlaneCoord × I.R) × (PlaneCoord × I.R) => modelP hg hp a q.1 q.2)
      (modelO hg hp a ×ˢ univ) := by
  letI := I.J.ac.manifold
  set S : Set ((PlaneCoord × I.R) × (PlaneCoord × I.R)) := modelO hg hp a ×ˢ univ
  have hS : IsOpen S := (isOpen_modelO hg hp a).prod isOpen_univ
  let m : (PlaneCoord × I.R) × (PlaneCoord × I.R) →
      TangentBundle 𝓘(ℝ, PlaneCoord × I.R) (PlaneCoord × I.R) := fun q => ⟨q.1, q.2⟩
  have hm : ContMDiff 𝓘(ℝ, (PlaneCoord × I.R) × (PlaneCoord × I.R))
      𝓘(ℝ, PlaneCoord × I.R).tangent ∞ m :=
    (contMDiff_tangentBundleModelSpaceHomeomorph_symm (I := 𝓘(ℝ, PlaneCoord × I.R))).comp
      (contDiff_fst.contMDiff.prod_mk_space contDiff_snd.contMDiff)
  have hF := (contMDiffOn_modelExp hg hp a).contMDiffOn_tangentMapWithin (m := ∞)
    (by simp) (isOpen_modelO hg hp a).uniqueMDiffOn
  have hFm := hF.comp (hm.contMDiffOn (s := S)) (fun _ hq => hq.1)
  have hs1 : ContMDiffOn 𝓘(ℝ, (PlaneCoord × I.R) × (PlaneCoord × I.R)) 𝓘(ℝ, I.V).tangent ∞
      (fun q => (⟨modelExp hg hp a q.1, modelDExp hg hp a q.1 q.2⟩ : I.TX)) S := by
    refine hFm.congr fun q hq => ?_
    exact (tangentMapWithin_of_isOpen (isOpen_modelO hg hp a) hq.1
      (mdifferentiableAt_modelExp hg hp a hq.1) _).symm
  have hfst : MapsTo (fun q : (PlaneCoord × I.R) × (PlaneCoord × I.R) => q.1.1) S
      (modelChart hg hp a).target := fun _ hq => hq.1.1.1
  have hU : ContMDiffOn 𝓘(ℝ, (PlaneCoord × I.R) × (PlaneCoord × I.R)) 𝓘(ℝ, I.V) ∞
      (fun q => modelU hg hp a q.1.1) S :=
    (contMDiffOn_modelU hg hp a).comp (contDiff_fst.comp contDiff_fst).contMDiff.contMDiffOn hfst
  have hs2 := hg.2.2.2.1.2.2.2.2.1.comp (hs1.prod_mk hU)
    (fun _ hq => (target_modelExp hg hp a hq.1).2)
  exact contDiffOn_srcTriv_snd_gen hg hp a hS (contDiff_fst.comp contDiff_fst).contDiffOn hfst hs2
    (fun _ _ => rfl)

lemma modelP_add (hg : g.Good) {p : g.D.P} (hp : p ∈ g.D.Ω) (a : ModelChart g p)
    (t v w : PlaneCoord × I.R) :
    modelP hg hp a t (v + w) = modelP hg hp a t v + modelP hg hp a t w := by
  unfold modelP modelDExp
  rw [map_add, map_add, map_add]

lemma modelP_smul (hg : g.Good) {p : g.D.P} (hp : p ∈ g.D.Ω) (a : ModelChart g p)
    (t : PlaneCoord × I.R) (r : ℝ) (v : PlaneCoord × I.R) :
    modelP hg hp a t (r • v) = r • modelP hg hp a t v := by
  unfold modelP modelDExp
  rw [map_smul, map_smul, map_smul]

lemma modelP_zero_snd (hg : g.Good) {p : g.D.P} (hp : p ∈ g.D.Ω) (a : ModelChart g p)
    {y : PlaneCoord} (hy : y ∈ (modelChart hg hp a).target) (τ : I.R) :
    modelP hg hp a (y, 0) (0, τ) = τ := by
  letI := I.J.ac.manifold
  have htube := hg.2.2.2.1
  set x0 : I.X := modelU hg hp a y
  set L : I.R ≃ₗ[ℝ] I.V := (modelSrcTriv hg hp a ((modelChart hg hp a).symm y)).symm
  haveI : FiniteDimensional ℝ I.V := Module.Finite.equiv L
  let Lc : I.R →L[ℝ] I.V := LinearEquiv.toContinuousLinearEquiv L
  let ι : I.R → PlaneCoord × I.R := fun σ => (y, σ)
  have hι : HasFDerivAt ι ((0 : I.R →L[ℝ] PlaneCoord).prod (ContinuousLinearMap.id ℝ I.R)) 0 :=
    (hasFDerivAt_const y (0 : I.R)).prod (hasFDerivAt_id (0 : I.R))
  have hcomp1 : mfderiv 𝓘(ℝ, I.R) 𝓘(ℝ, I.V) (modelExp hg hp a ∘ ι) 0 τ =
      modelDExp hg hp a (y, 0) (0, τ) := by
    have hmd := mdifferentiableAt_modelExp hg hp a (mem_modelO_zero hg hp a hy)
    have h1 := (hmd.hasMFDerivAt.comp (0 : I.R) hι.hasMFDerivAt).mfderiv
    have h2 := DFunLike.congr_fun h1 τ
    simpa [modelDExp] using h2
  have hexp_md : MDifferentiableAt 𝓘(ℝ, I.V) 𝓘(ℝ, I.V) (g.tube.exp x0) 0 := by
    have hmk : ContMDiffOn 𝓘(ℝ, I.V) 𝓘(ℝ, I.V).tangent ∞
        (fun v : I.V => (⟨x0, v⟩ : I.TX)) univ :=
      contMDiffOn_mk_const (I := I) x0 contDiffOn_id
    have hpre : IsOpen ((fun v : I.V => (⟨x0, v⟩ : I.TX)) ⁻¹' g.tube.source) := by
      simpa using hmk.continuousOn.isOpen_inter_preimage isOpen_univ htube.1
    have h0 : (0 : I.V) ∈ (fun v : I.V => (⟨x0, v⟩ : I.TX)) ⁻¹' g.tube.source :=
      (htube.2.2.2.2.2.1 x0).1
    have hsm : ContMDiffOn 𝓘(ℝ, I.V) 𝓘(ℝ, I.V) ∞ (g.tube.exp x0)
        ((fun v : I.V => (⟨x0, v⟩ : I.TX)) ⁻¹' g.tube.source) :=
      htube.2.2.1.comp (hmk.mono (subset_univ _)) (fun _ hv => hv)
    exact (hsm.contMDiffAt (hpre.mem_nhds h0)).mdifferentiableAt (by simp)
  have hcomp2 : mfderiv 𝓘(ℝ, I.R) 𝓘(ℝ, I.V) (modelExp hg hp a ∘ ι) 0 τ = L τ := by
    have heq : modelExp hg hp a ∘ ι = g.tube.exp x0 ∘ Lc := rfl
    rw [heq]
    have hexp_at : HasMFDerivAt 𝓘(ℝ, I.V) 𝓘(ℝ, I.V) (g.tube.exp x0) (Lc 0)
        (mfderiv 𝓘(ℝ, I.V) 𝓘(ℝ, I.V) (g.tube.exp x0) 0) := by
      rw [map_zero]
      exact hexp_md.hasMFDerivAt
    have h1 := (hexp_at.comp (0 : I.R) Lc.hasFDerivAt.hasMFDerivAt).mfderiv
    have h2 := DFunLike.congr_fun h1 τ
    rw [h2]
    change mfderiv 𝓘(ℝ, I.V) 𝓘(ℝ, I.V) (g.tube.exp x0) 0 (Lc τ) = L τ
    rw [(htube.2.2.2.2.2.1 x0).2.2.1 (Lc τ)]
    rfl
  unfold modelP
  rw [modelExp_zero, ← hcomp1, hcomp2, (htube.2.2.2.2.2.1 x0).2.2.2]
  exact (modelSrcTriv hg hp a ((modelChart hg hp a).symm y)).apply_symm_apply τ

lemma mulVec_single_apply {ι : Type*} [Fintype ι] [DecidableEq ι]
    (M : Matrix ι ι ℝ) (r c : ι) :
    M.mulVec (Pi.single c (1 : ℝ)) r = M r c := by
  simp only [Matrix.mulVec, dotProduct, Pi.single_apply, mul_ite, mul_one, mul_zero,
    Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]

lemma modelP_split (hg : g.Good) {p : g.D.P} (hp : p ∈ g.D.Ω) (a : ModelChart g p)
    (t : PlaneCoord × I.R) (w : PlaneCoord) (r : ℝ) (τ : I.R) :
    modelP hg hp a t (w, r • τ) = modelP hg hp a t (w, 0) + r • modelP hg hp a t (0, τ) := by
  have h : ((w, r • τ) : PlaneCoord × I.R) = (w, 0) + r • (0, τ) := by simp
  rw [h, modelP_add, modelP_smul]

lemma differentiableAt_modelP_field (hg : g.Good) {p : g.D.P} (hp : p ∈ g.D.Ω)
    (a : ModelChart g p) {y : PlaneCoord} (hy : y ∈ (modelChart hg hp a).target)
    (v : PlaneCoord × I.R) :
    DifferentiableAt ℝ (fun σ : I.R => modelP hg hp a (y, σ) v) 0 := by
  have hmem : (((y, (0 : I.R)), v) : (PlaneCoord × I.R) × (PlaneCoord × I.R)) ∈
      modelO hg hp a ×ˢ univ :=
    ⟨mem_modelO_zero hg hp a hy, mem_univ _⟩
  have hF : DifferentiableAt ℝ
      (fun q : (PlaneCoord × I.R) × (PlaneCoord × I.R) => modelP hg hp a q.1 q.2) ((y, 0), v) :=
    ((contDiffOn_modelP hg hp a).contDiffAt
      (((isOpen_modelO hg hp a).prod isOpen_univ).mem_nhds hmem)).differentiableAt (by simp)
  have hm : DifferentiableAt ℝ
      (fun σ : I.R => (((y, σ), v) : (PlaneCoord × I.R) × (PlaneCoord × I.R))) 0 :=
    ((differentiableAt_const y).prod (differentiableAt_id : DifferentiableAt ℝ id (0 : I.R))).prod
      (differentiableAt_const v)
  exact DifferentiableAt.comp
    (g := fun q : (PlaneCoord × I.R) × (PlaneCoord × I.R) => modelP hg hp a q.1 q.2) (0 : I.R) hF hm

lemma hasDerivAt_smul_modelP_snd (hg : g.Good) {p : g.D.P} (hp : p ∈ g.D.Ω) (a : ModelChart g p)
    {y : PlaneCoord} (hy : y ∈ (modelChart hg hp a).target) (σ τ : I.R) :
    HasDerivAt (fun s : ℝ => s • modelP hg hp a (y, s • σ) (0, τ)) τ 0 := by
  have hd := differentiableAt_modelP_field hg hp a hy (0, τ)
  have hray : HasDerivAt (fun s : ℝ => s • σ) σ 0 := by
    simpa using (hasDerivAt_id (0 : ℝ)).smul_const σ
  have hfd : HasFDerivAt (fun σ' : I.R => modelP hg hp a (y, σ') (0, τ))
      (fderiv ℝ (fun σ' : I.R => modelP hg hp a (y, σ') (0, τ)) 0) ((0 : ℝ) • σ) := by
    rw [zero_smul]
    exact hd.hasFDerivAt
  have hg_d := hfd.comp_hasDerivAt (0 : ℝ) hray
  have hprod := (hasDerivAt_id (0 : ℝ)).smul hg_d
  simpa [modelP_zero_snd hg hp a hy τ] using hprod

end ImplicitAtlas.Impl.Full.GW.AtlasRegularity.GeometricFamily.Fredholm.NearbyIndex.Weighted.Model.Operator.Chart
