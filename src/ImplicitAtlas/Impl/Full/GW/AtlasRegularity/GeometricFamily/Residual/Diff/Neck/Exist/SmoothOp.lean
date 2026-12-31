import ImplicitAtlas.Impl.Full.GW.AtlasRegularity.GeometricFamily.Residual.Zero.NeckGeom

/-!
# Smooth Two-Slot Tube Operator and Its Linearization (`SmoothOp`)

Defines the two-slot tubular exponential `exp2 g j (x, v)`, its parallel-transported differential
`tubeD2 g j`, the Cauchy-Riemann operator `nform2 g j c i`, and its explicit basis-expanded
`v`-directional derivative `dnform2 g j c i`.
-/

noncomputable section

open scoped Manifold ContDiff Topology BigOperators
open Set Filter
open ImplicitAtlas.Full ImplicitAtlas.Full.GW ImplicitAtlas.Full.GW.Vertical
open ImplicitAtlas.Full.GW.AtlasRegularityStages
open ImplicitAtlas.Full.GW.AtlasFamily ImplicitAtlas.Full.GW.AtlasFamilyResidual
open ImplicitAtlas.Full.AN ImplicitAtlas.Full.EL ImplicitAtlas.Full.DM
open ImplicitAtlas.Impl.Full.GW.AtlasRegularity.GeometricFamily.Residual.Lin.Core
open ImplicitAtlas.Impl.Full.GW.AtlasRegularity.GeometricFamily.Residual.Zero.NeckGeom
open ImplicitAtlas.Impl.Full.GW.AtlasRegularity.GeometricFamily.Plumbing

namespace ImplicitAtlas.Impl.Full.GW.AtlasRegularity.GeometricFamily.Residual.Diff.Neck.Exist

set_option maxHeartbeats 2000000
set_option maxRecDepth 4000

variable {I : Context}

/-- Standard basis vector in `I.R`. -/
def eR (β : G.UnitFrame (I := I)) : I.R := Pi.single β (1 : ℝ)

/-- Node-frame basis vector in `I.V`. -/
def eV (g : G I) (j : Fin g.D.N) (α : G.UnitFrame (I := I)) : I.V :=
  (g.nodeFrame j).symm (eR α)

/-- Two-slot tubular exponential: first move from `g.node j` by `x`, then parallel-transport
`(g.nodeFrame j).symm v` to `exp (node j) x` and exponentiate again. -/
def exp2 (g : G I) (j : Fin g.D.N) (q : I.V × I.R) : I.X :=
  let qx := g.tube.exp (g.node j) q.1
  g.tube.exp qx (g.tube.pt (g.node j) qx ((g.nodeFrame j).symm q.2))

/-- Open domain of `exp2 g j` in `I.V × I.R`. -/
def exp2Dom (g : G I) (j : Fin g.D.N) : Set (I.V × I.R) :=
  {q | q.1 ∈ expDom g (g.node j) ∧
    (⟨g.tube.exp (g.node j) q.1,
      g.tube.pt (g.node j) (g.tube.exp (g.node j) q.1) ((g.nodeFrame j).symm q.2)⟩ : I.TX)
      ∈ g.tube.source}

private lemma lift2_smooth {g : G I} (hg : g.Good) (j : Fin g.D.N) :
    letI := I.J.ac.manifold
    ContMDiffOn 𝓘(ℝ, I.V × I.R) 𝓘(ℝ, I.V).tangent ∞
      (fun q : I.V × I.R =>
        (⟨g.tube.exp (g.node j) q.1,
          g.tube.pt (g.node j) (g.tube.exp (g.node j) q.1) ((g.nodeFrame j).symm q.2)⟩ : I.TX))
      (expDom g (g.node j) ×ˢ univ) := by
  letI := I.J.ac.manifold
  letI : FiniteDimensional ℝ I.V := I.J.ac.finite
  let hL : I.R →L[ℝ] I.V :=
    LinearMap.toContinuousLinearMap (g.nodeFrame j).symm.toLinearMap
  have h1 : ContMDiff 𝓘(ℝ, I.V × I.R) 𝓘(ℝ, I.V).tangent ∞
      (fun q : I.V × I.R => (⟨g.node j, (g.nodeFrame j).symm q.2⟩ : I.TX)) := fun q =>
    (Preglue.Basic.fibre_iff (E := I.V × I.R) (V := I.V) (X := I.X) (g.node j)
      (fun a : I.V × I.R => hL a.2) q).mpr (hL.contDiff.comp contDiff_snd).contMDiff.contMDiffAt
  have h2 : ContMDiffOn 𝓘(ℝ, I.V × I.R) 𝓘(ℝ, I.V) ∞
      (fun q : I.V × I.R => g.tube.exp (g.node j) q.1) (expDom g (g.node j) ×ˢ univ) :=
    (exp_smooth hg (g.node j)).comp contDiff_fst.contMDiff.contMDiffOn (fun q hq => hq.1)
  have hpair := h1.contMDiffOn.prod_mk h2
  refine hg.2.2.2.1.2.2.2.2.1.comp hpair fun q hq => ?_
  exact (hg.2.2.2.1.2.2.2.2.2.2.1 ⟨g.node j, q.1⟩ hq.1).1

lemma exp2Dom_open {g : G I} (hg : g.Good) (j : Fin g.D.N) : IsOpen (exp2Dom g j) := by
  letI := I.J.ac.manifold
  have hopen1 : IsOpen (expDom g (g.node j) ×ˢ (univ : Set I.R)) :=
    (expDom_open hg (g.node j)).prod isOpen_univ
  have hcont := (lift2_smooth hg j).continuousOn
  have h := hcont.isOpen_inter_preimage hopen1 hg.2.2.2.1.1
  convert h using 1
  ext q
  simp [exp2Dom]

lemma exp2_smooth {g : G I} (hg : g.Good) (j : Fin g.D.N) :
    letI := I.J.ac.manifold
    ContMDiffOn 𝓘(ℝ, I.V × I.R) 𝓘(ℝ, I.V) ∞ (exp2 g j) (exp2Dom g j) := by
  letI := I.J.ac.manifold
  exact hg.2.2.2.1.2.2.1.comp ((lift2_smooth hg j).mono fun q hq => ⟨hq.1, mem_univ _⟩)
    (fun q hq => hq.2)

/-- Parallel-transported differential of `exp2 g j`, transported first to `exp (node j) x` and
then to `node j`. -/
def tubeD2 (g : G I) (j : Fin g.D.N) (q : (I.V × I.R) × (I.V × I.R)) : I.V :=
  letI := I.J.ac.manifold
  let qx := g.tube.exp (g.node j) q.1.1
  let qxv := exp2 g j q.1
  g.tube.pt qx (g.node j) (g.tube.pt qxv qx
    (mfderiv 𝓘(ℝ, I.V × I.R) 𝓘(ℝ, I.V) (exp2 g j) q.1 q.2))

lemma tubeD2_smooth {g : G I} (hg : g.Good) (j : Fin g.D.N) :
    ContDiffOn ℝ ∞ (tubeD2 g j) (exp2Dom g j ×ˢ univ) := by
  letI := I.J.ac.manifold
  letI : FiniteDimensional ℝ I.V := I.J.ac.finite
  intro q hq
  refine ContDiffAt.contDiffWithinAt ?_
  have ho := exp2Dom_open hg j
  have h1 := tangent_apply (P := (I.V × I.R) × (I.V × I.R)) (W := I.X) ho (exp2_smooth hg j) (p := q)
    (v := fun a : (I.V × I.R) × (I.V × I.R) =>
      (⟨a.1, a.2⟩ : TangentBundle 𝓘(ℝ, I.V × I.R) (I.V × I.R))) hq.1
    (tangent_make contDiffAt_fst contDiffAt_snd)
  have hqx : ContMDiffAt 𝓘(ℝ, (I.V × I.R) × (I.V × I.R)) 𝓘(ℝ, I.V) ∞
      (fun a : (I.V × I.R) × (I.V × I.R) => g.tube.exp (g.node j) a.1.1) q :=
    ((exp_smooth hg (g.node j)).contMDiffAt
      ((expDom_open hg (g.node j)).mem_nhds hq.1.1)).comp q
      (contDiff_fst.comp contDiff_fst).contMDiff.contMDiffAt
  have htar1 : ∀ᶠ a : (I.V × I.R) × (I.V × I.R) in 𝓝 q,
      (exp2 g j a.1, g.tube.exp (g.node j) a.1.1) ∈ g.tube.target := by
    filter_upwards [(ho.preimage continuous_fst).mem_nhds hq.1] with a ha
    have ht := (hg.2.2.2.1.2.2.2.2.2.2.1 _ ha.2).1
    exact (hg.2.2.2.1.2.2.2.2.2.2.2 _ _ ht).1
  have hstep1 := smooth_relative (P := (I.V × I.R) × (I.V × I.R)) hg.2.2.2.1.2.2.2.2.1
    (h1.prod_mk hqx) htar1
  have htar2 : ∀ᶠ a : (I.V × I.R) × (I.V × I.R) in 𝓝 q,
      (g.tube.exp (g.node j) a.1.1, g.node j) ∈ g.tube.target := by
    filter_upwards [(ho.preimage continuous_fst).mem_nhds hq.1] with a ha
    have ht := (hg.2.2.2.1.2.2.2.2.2.2.1 ⟨g.node j, a.1.1⟩ ha.1).1
    exact (hg.2.2.2.1.2.2.2.2.2.2.2 _ _ ht).1
  have hstep2 := smooth_relative (P := (I.V × I.R) × (I.V × I.R)) hg.2.2.2.1.2.2.2.2.1
    (hstep1.prod_mk (contMDiffAt_const (c := g.node j))) htar2
  exact contMDiffAt_iff_contDiffAt.mp
    ((Preglue.Basic.fibre_iff (E := (I.V × I.R) × (I.V × I.R)) (V := I.V) (X := I.X)
      (g.node j) (tubeD2 g j) q).mp hstep2)

/-- Two-slot Cauchy-Riemann operator in node-frame coordinates. -/
def nform2 (g : G I) (j : Fin g.D.N) (c : ℝ) (i : G.UnitFrame (I := I))
    (q : (I.V × I.R) × (I.V × I.R) × (I.V × I.R)) : ℝ :=
  frameL g j i ((1 / 2 : ℝ) • (tubeD2 g j (q.1, q.2.1) +
    c • endoL g j (tubeD2 g j (q.1, q.2.2))))

/-- Smooth basis coefficients for `nform2`. -/
def coeffU (g : G I) (j : Fin g.D.N) (i α : G.UnitFrame (I := I)) (q : I.V × I.R) : ℝ :=
  frameL g j i ((1 / 2 : ℝ) • tubeD2 g j (q, (eV g j α, 0)))

def coeffU' (g : G I) (j : Fin g.D.N) (c : ℝ) (i α : G.UnitFrame (I := I)) (q : I.V × I.R) : ℝ :=
  frameL g j i ((1 / 2 : ℝ) • (c • endoL g j (tubeD2 g j (q, (eV g j α, 0)))))

def coeffV (g : G I) (j : Fin g.D.N) (i β : G.UnitFrame (I := I)) (q : I.V × I.R) : ℝ :=
  frameL g j i ((1 / 2 : ℝ) • tubeD2 g j (q, (0, eR β)))

def coeffV' (g : G I) (j : Fin g.D.N) (c : ℝ) (i β : G.UnitFrame (I := I)) (q : I.V × I.R) : ℝ :=
  frameL g j i ((1 / 2 : ℝ) • (c • endoL g j (tubeD2 g j (q, (0, eR β)))))

lemma coeffU_smooth {g : G I} (hg : g.Good) (j : Fin g.D.N) (i α : G.UnitFrame (I := I)) :
    ContDiffOn ℝ ∞ (coeffU g j i α) (exp2Dom g j) :=
  (frameL g j i).contDiff.comp_contDiffOn
    (((tubeD2_smooth hg j).comp (contDiff_id.prod contDiff_const).contDiffOn
      fun _ hq => ⟨hq, mem_univ _⟩).const_smul (1 / 2 : ℝ))

lemma coeffU'_smooth {g : G I} (hg : g.Good) (j : Fin g.D.N) (c : ℝ) (i α : G.UnitFrame (I := I)) :
    ContDiffOn ℝ ∞ (coeffU' g j c i α) (exp2Dom g j) :=
  (frameL g j i).contDiff.comp_contDiffOn
    ((((endoL g j).contDiff.comp_contDiffOn
      ((tubeD2_smooth hg j).comp (contDiff_id.prod contDiff_const).contDiffOn
        fun _ hq => ⟨hq, mem_univ _⟩)).const_smul c).const_smul (1 / 2 : ℝ))

lemma coeffV_smooth {g : G I} (hg : g.Good) (j : Fin g.D.N) (i β : G.UnitFrame (I := I)) :
    ContDiffOn ℝ ∞ (coeffV g j i β) (exp2Dom g j) :=
  (frameL g j i).contDiff.comp_contDiffOn
    (((tubeD2_smooth hg j).comp (contDiff_id.prod contDiff_const).contDiffOn
      fun _ hq => ⟨hq, mem_univ _⟩).const_smul (1 / 2 : ℝ))

lemma coeffV'_smooth {g : G I} (hg : g.Good) (j : Fin g.D.N) (c : ℝ) (i β : G.UnitFrame (I := I)) :
    ContDiffOn ℝ ∞ (coeffV' g j c i β) (exp2Dom g j) :=
  (frameL g j i).contDiff.comp_contDiffOn
    ((((endoL g j).contDiff.comp_contDiffOn
      ((tubeD2_smooth hg j).comp (contDiff_id.prod contDiff_const).contDiffOn
        fun _ hq => ⟨hq, mem_univ _⟩)).const_smul c).const_smul (1 / 2 : ℝ))

/-- Directional derivative of `h : I.V × I.R → ℝ` in the `γ`-th fibre direction `(0, eR γ)`. -/
def d2 (h : I.V × I.R → ℝ) (q : I.V × I.R) (γ : G.UnitFrame (I := I)) : ℝ :=
  fderiv ℝ h q (0, eR γ)

lemma d2_smooth {g : G I} (hg : g.Good) (j : Fin g.D.N) {h : I.V × I.R → ℝ}
    (hh : ContDiffOn ℝ ∞ h (exp2Dom g j)) (γ : G.UnitFrame (I := I)) :
    ContDiffOn ℝ ∞ (fun q => d2 h q γ) (exp2Dom g j) := by
  have hfd := (hh.fderivWithin (exp2Dom_open hg j).uniqueDiffOn (m := ∞) (by simp)).clm_apply
    (contDiffOn_const (c := ((0 : I.V), eR γ)))
  exact hfd.congr fun q hq => by
    simp only [d2, fderivWithin_of_isOpen (exp2Dom_open hg j) hq]

private lemma sum_eR (v : I.R) : ∑ β : G.UnitFrame (I := I), v β • eR β = v := by
  ext γ
  simp [eR, Finset.sum_apply, Pi.single_apply]

private lemma sum_eV (g : G I) (j : Fin g.D.N) (x : I.V) :
    ∑ α : G.UnitFrame (I := I), g.nodeFrame j x α • eV g j α = x := by
  apply (g.nodeFrame j).injective
  rw [map_sum]
  have h : ∀ α, g.nodeFrame j (g.nodeFrame j x α • eV g j α) = g.nodeFrame j x α • eR α := fun α => by
    rw [map_smul, eV, LinearEquiv.apply_symm_apply]
  simp_rw [h]
  exact sum_eR (g.nodeFrame j x)

private lemma tubeD2_expand (g : G I) (j : Fin g.D.N) (q : I.V × I.R) (dx : I.V) (dv : I.R) :
    tubeD2 g j (q, (dx, dv)) =
      (∑ α : G.UnitFrame (I := I), g.nodeFrame j dx α • tubeD2 g j (q, (eV g j α, 0))) +
      (∑ β : G.UnitFrame (I := I), dv β • tubeD2 g j (q, (0, eR β))) := by
  letI := I.J.ac.manifold
  let L : (I.V × I.R) →ₗ[ℝ] I.V :=
    (g.tube.pt (g.tube.exp (g.node j) q.1) (g.node j)).toLinearMap.comp
      ((g.tube.pt (exp2 g j q) (g.tube.exp (g.node j) q.1)).toLinearMap.comp
        (mfderiv 𝓘(ℝ, I.V × I.R) 𝓘(ℝ, I.V) (exp2 g j) q).toLinearMap)
  have hL : ∀ p, tubeD2 g j (q, p) = L p := fun _ => rfl
  have hsplit : (dx, dv) =
      (∑ α : G.UnitFrame (I := I), g.nodeFrame j dx α • (eV g j α, (0 : I.R))) +
      (∑ β : G.UnitFrame (I := I), dv β • ((0 : I.V), eR β)) := by
    apply Prod.ext
    · simp [Prod.fst_sum, sum_eV]
    · simp [Prod.snd_sum, sum_eR]
  rw [hL, hsplit, map_add, map_sum, map_sum]
  congr 1 <;> refine Finset.sum_congr rfl fun _ _ => map_smul L _ _

/-- Exact basis expansion of `nform2`. -/
lemma nform2_expand (g : G I) (j : Fin g.D.N) (c : ℝ) (i : G.UnitFrame (I := I))
    (q : I.V × I.R) (dx₁ dx₂ : I.V) (dv₁ dv₂ : I.R) :
    nform2 g j c i (q, (dx₁, dv₁), (dx₂, dv₂)) =
      (∑ α, coeffU g j i α q * g.nodeFrame j dx₁ α) +
      (∑ β, coeffV g j i β q * dv₁ β) +
      (∑ α, coeffU' g j c i α q * g.nodeFrame j dx₂ α) +
      (∑ β, coeffV' g j c i β q * dv₂ β) := by
  unfold nform2 coeffU coeffU' coeffV coeffV'
  rw [tubeD2_expand g j q dx₁ dv₁, tubeD2_expand g j q dx₂ dv₂]
  simp only [smul_add, map_add, map_sum, Finset.smul_sum, map_smul, smul_eq_mul]
  ring_nf
  congr 1; congr 1; congr 1
  · refine Finset.sum_congr rfl fun _ _ => by ring
  · refine Finset.sum_congr rfl fun _ _ => by ring
  · refine Finset.sum_congr rfl fun _ _ => by ring
  · refine Finset.sum_congr rfl fun _ _ => by ring

/-- Explicit basis-expanded directional derivative of `nform2` in the `(v, dv₁, dv₂)` slots. -/
def dnform2 (g : G I) (j : Fin g.D.N) (c : ℝ) (i : G.UnitFrame (I := I))
    (x : I.V) (v w : I.R) (dx₁ dx₂ : I.V) (dv₁ dv₂ dw₁ dw₂ : I.R) : ℝ :=
  (∑ α, ∑ γ, d2 (coeffU g j i α) (x, v) γ * w γ * g.nodeFrame j dx₁ α) +
  (∑ β, ∑ γ, d2 (coeffV g j i β) (x, v) γ * w γ * dv₁ β) +
  (∑ α, ∑ γ, d2 (coeffU' g j c i α) (x, v) γ * w γ * g.nodeFrame j dx₂ α) +
  (∑ β, ∑ γ, d2 (coeffV' g j c i β) (x, v) γ * w γ * dv₂ β) +
  (∑ β, coeffV g j i β (x, v) * dw₁ β) +
  (∑ β, coeffV' g j c i β (x, v) * dw₂ β)

private lemma hasDerivAt_coeff_line {g : G I} (hg : g.Good) (j : Fin g.D.N)
    {h : I.V × I.R → ℝ} (hh : ContDiffOn ℝ ∞ h (exp2Dom g j))
    {x : I.V} {v w : I.R} (hq : (x, v) ∈ exp2Dom g j) :
    HasDerivAt (fun t : ℝ => h (x, v + t • w))
      (∑ γ : G.UnitFrame (I := I), d2 h (x, v) γ * w γ) 0 := by
  have hdiff : DifferentiableAt ℝ h (x, v) :=
    (hh.contDiffAt ((exp2Dom_open hg j).mem_nhds hq)).differentiableAt (by simp)
  have hline : HasDerivAt (fun t : ℝ => (x, v + t • w)) ((0 : I.V), w) 0 := by
    have h1 : HasDerivAt (fun _ : ℝ => x) (0 : I.V) 0 := hasDerivAt_const 0 x
    have h2 : HasDerivAt (fun t : ℝ => v + t • w) w 0 := by
      simpa using ((hasDerivAt_id (0 : ℝ)).smul_const w).const_add v
    exact h1.prod h2
  have hdiff' : HasFDerivAt h (fderiv ℝ h (x, v)) (x, v + (0 : ℝ) • w) := by
    simpa using hdiff.hasFDerivAt
  have hcomp : HasDerivAt (fun t : ℝ => h (x, v + t • w)) (fderiv ℝ h (x, v) (0, w)) 0 :=
    hdiff'.comp_hasDerivAt 0 hline
  have hexp : fderiv ℝ h (x, v) (0, w) = ∑ γ, d2 h (x, v) γ * w γ := by
    have hw : ((0 : I.V), w) = ∑ γ : G.UnitFrame (I := I), w γ • ((0 : I.V), eR γ) := by
      apply Prod.ext
      · simp [Prod.fst_sum]
      · simp [Prod.snd_sum, sum_eR]
    rw [hw, map_sum]
    refine Finset.sum_congr rfl fun γ _ => ?_
    rw [map_smul, smul_eq_mul, mul_comm]; rfl
  rwa [hexp] at hcomp

/-- Directional derivative of `nform2` along `t ↦ (v + t • w, dv₁ + t • dw₁, dv₂ + t • dw₂)` at `0`. -/
lemma hasDerivAt_nform2 {g : G I} (hg : g.Good) (j : Fin g.D.N) (c : ℝ) (i : G.UnitFrame (I := I))
    {x : I.V} {v w : I.R} (hq : (x, v) ∈ exp2Dom g j)
    (dx₁ dx₂ : I.V) (dv₁ dv₂ dw₁ dw₂ : I.R) :
    HasDerivAt
      (fun t : ℝ => nform2 g j c i ((x, v + t • w), (dx₁, dv₁ + t • dw₁), (dx₂, dv₂ + t • dw₂)))
      (dnform2 g j c i x v w dx₁ dx₂ dv₁ dv₂ dw₁ dw₂) 0 := by
  have heq : (fun t : ℝ =>
        nform2 g j c i ((x, v + t • w), (dx₁, dv₁ + t • dw₁), (dx₂, dv₂ + t • dw₂))) =
      fun t : ℝ =>
        (∑ α, coeffU g j i α (x, v + t • w) * g.nodeFrame j dx₁ α) +
        (∑ β, coeffV g j i β (x, v + t • w) * (dv₁ β + t * dw₁ β)) +
        (∑ α, coeffU' g j c i α (x, v + t • w) * g.nodeFrame j dx₂ α) +
        (∑ β, coeffV' g j c i β (x, v + t • w) * (dv₂ β + t * dw₂ β)) := by
    funext t
    rw [nform2_expand]
    simp [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
  rw [heq]
  have h1 : HasDerivAt (fun t : ℝ => ∑ α, coeffU g j i α (x, v + t • w) * g.nodeFrame j dx₁ α)
      (∑ α, ∑ γ, d2 (coeffU g j i α) (x, v) γ * w γ * g.nodeFrame j dx₁ α) 0 := by
    have hsum := HasDerivAt.sum fun α (_ : α ∈ Finset.univ) =>
      (hasDerivAt_coeff_line hg j (coeffU_smooth hg j i α) hq (w := w)).mul_const
        (g.nodeFrame j dx₁ α)
    convert hsum using 1
    refine Finset.sum_congr rfl fun α _ => (Finset.sum_mul _ _ _).symm
  have h2 : HasDerivAt (fun t : ℝ => ∑ β, coeffV g j i β (x, v + t • w) * (dv₁ β + t * dw₁ β))
      ((∑ β, ∑ γ, d2 (coeffV g j i β) (x, v) γ * w γ * dv₁ β) +
       (∑ β, coeffV g j i β (x, v) * dw₁ β)) 0 := by
    have hsum := HasDerivAt.sum fun β (_ : β ∈ Finset.univ) => by
      have hd1 := hasDerivAt_coeff_line hg j (coeffV_smooth hg j i β) hq (w := w)
      have hd2 : HasDerivAt (fun t : ℝ => dv₁ β + t * dw₁ β) (dw₁ β) 0 := by
        simpa using ((hasDerivAt_id (0 : ℝ)).mul_const (dw₁ β)).const_add (dv₁ β)
      exact hd1.mul hd2
    rw [← Finset.sum_add_distrib]
    convert hsum using 1
    refine Finset.sum_congr rfl fun β _ => ?_
    simp only [zero_smul, add_zero, zero_mul]
    rw [Finset.sum_mul]
  have h3 : HasDerivAt (fun t : ℝ => ∑ α, coeffU' g j c i α (x, v + t • w) * g.nodeFrame j dx₂ α)
      (∑ α, ∑ γ, d2 (coeffU' g j c i α) (x, v) γ * w γ * g.nodeFrame j dx₂ α) 0 := by
    have hsum := HasDerivAt.sum fun α (_ : α ∈ Finset.univ) =>
      (hasDerivAt_coeff_line hg j (coeffU'_smooth hg j c i α) hq (w := w)).mul_const
        (g.nodeFrame j dx₂ α)
    convert hsum using 1
    refine Finset.sum_congr rfl fun α _ => (Finset.sum_mul _ _ _).symm
  have h4 : HasDerivAt (fun t : ℝ => ∑ β, coeffV' g j c i β (x, v + t • w) * (dv₂ β + t * dw₂ β))
      ((∑ β, ∑ γ, d2 (coeffV' g j c i β) (x, v) γ * w γ * dv₂ β) +
       (∑ β, coeffV' g j c i β (x, v) * dw₂ β)) 0 := by
    have hsum := HasDerivAt.sum fun β (_ : β ∈ Finset.univ) => by
      have hd1 := hasDerivAt_coeff_line hg j (coeffV'_smooth hg j c i β) hq (w := w)
      have hd2 : HasDerivAt (fun t : ℝ => dv₂ β + t * dw₂ β) (dw₂ β) 0 := by
        simpa using ((hasDerivAt_id (0 : ℝ)).mul_const (dw₂ β)).const_add (dv₂ β)
      exact hd1.mul hd2
    rw [← Finset.sum_add_distrib]
    convert hsum using 1
    refine Finset.sum_congr rfl fun β _ => ?_
    simp only [zero_smul, add_zero, zero_mul]
    rw [Finset.sum_mul]
  have hall := ((h1.add h2).add h3).add h4
  convert hall using 1
  unfold dnform2
  ring

end ImplicitAtlas.Impl.Full.GW.AtlasRegularity.GeometricFamily.Residual.Diff.Neck.Exist
