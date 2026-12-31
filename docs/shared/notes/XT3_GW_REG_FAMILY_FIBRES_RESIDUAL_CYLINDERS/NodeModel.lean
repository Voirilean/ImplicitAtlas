import ImplicitAtlas.Specs.Full.GW.AtlasFamilyFibresResidual
import ImplicitAtlas.Impl.Full.GW.AtlasRegularity.GeometricFamily.Residual.Small.OldDecay
import ImplicitAtlas.Impl.Full.GW.AtlasRegularity.GeometricFamily.Residual.Small.TransportSmooth
import ImplicitAtlas.Impl.Full.GW.AtlasRegularity.GeometricFamily.Fibres.Spaces.Target.Assemble.Basic

/-!
# Smooth Node-Frame Model for Cylindrical Residuals

For each node `j : Fin g.D.N`, defines the open domain `nodeDom g j ⊆ I.R × I.R`, the smooth
exponential composition `nodeMap g j : I.R × I.R → I.X`, and the `C^∞` coefficient matrices
`matA1`, `matA2` obtained by transporting `mfderiv (nodeMap g j)` back along the two real
parallel transports `pt (nodeMap) (exp x₀ u)` and `pt (exp x₀ u) x₀`.

By `Tube.Good`, parallel transport commutes with `I.J.ac.endo`, so the almost complex structure
contributes only the constant node matrix `J0Mat g j`.
-/

noncomputable section

open scoped Manifold ContDiff Topology
open Set Filter
open ImplicitAtlas.Full ImplicitAtlas.Full.GW ImplicitAtlas.Full.GW.AtlasFamily
open ImplicitAtlas.Full.GW.AtlasFamilyFibres ImplicitAtlas.Full.GW.AtlasFamilyFibresResidual
open ImplicitAtlas.Full.GW.AtlasFamilyFibresPieces
open ImplicitAtlas.Full.AN ImplicitAtlas.Full.EL
open ImplicitAtlas.Impl.Full.GW.AtlasRegularity.GeometricFamily.Residual.Small
open ImplicitAtlas.Impl.Full.GW.AtlasRegularity.GeometricFamily.Fibres.Spaces.Target.Assemble

namespace ImplicitAtlas.Impl.Full.GW.AtlasRegularity.GeometricFamily.Fibres.Residual.Cylinders

set_option maxHeartbeats 2500000

variable {I : Context} (g : G I)

/-- Open domain in `I.R × I.R` where `exp (exp x₀ u) (pt x₀ (exp x₀ u) ξ)` is defined. -/
def nodeDom (j : Fin g.D.N) : Set (I.R × I.R) :=
  {q | (⟨g.node j, (g.nodeFrame j).symm q.1⟩ : I.TX) ∈ g.tube.source ∧
       (⟨g.tube.exp (g.node j) ((g.nodeFrame j).symm q.1),
         g.tube.pt (g.node j) (g.tube.exp (g.node j) ((g.nodeFrame j).symm q.1))
           ((g.nodeFrame j).symm q.2)⟩ : I.TX) ∈ g.tube.source}

/-- Two-step exponential map in the fixed node frame `g.nodeFrame j`. -/
def nodeMap (j : Fin g.D.N) (q : I.R × I.R) : I.X :=
  g.tube.exp (g.tube.exp (g.node j) ((g.nodeFrame j).symm q.1))
    (g.tube.pt (g.node j) (g.tube.exp (g.node j) ((g.nodeFrame j).symm q.1))
      ((g.nodeFrame j).symm q.2))

private def nodeFrameSymmCLM (j : Fin g.D.N) : I.R →L[ℝ] I.V := by
  letI : FiniteDimensional ℝ I.V := I.J.ac.finite
  exact LinearMap.toContinuousLinearMap (g.nodeFrame j).symm.toLinearMap

private def nodeFrameCLM (j : Fin g.D.N) : I.V →L[ℝ] I.R := by
  letI : FiniteDimensional ℝ I.V := I.J.ac.finite
  exact LinearMap.toContinuousLinearMap (g.nodeFrame j).toLinearMap

lemma nodeDom_isOpen {g : G I} (hg : g.Good) (j : Fin g.D.N) : IsOpen (nodeDom g j) := by
  letI := I.J.ac.manifold
  have htube := hg.2.2.2.1
  let U₁ : Set (I.R × I.R) := {q | (⟨g.node j, (g.nodeFrame j).symm q.1⟩ : I.TX) ∈ g.tube.source}
  have hmap1 : ContMDiff 𝓘(ℝ, I.R × I.R) 𝓘(ℝ, I.V).tangent ∞
      (fun q : I.R × I.R => (⟨g.node j, (g.nodeFrame j).symm q.1⟩ : I.TX)) :=
    contMDiff_tangent_mk_const (g.node j)
      ((nodeFrameSymmCLM g j).contDiff.comp contDiff_fst)
  have hU₁ : IsOpen U₁ := htube.1.preimage hmap1.continuous
  have hexp1 : ContMDiffOn 𝓘(ℝ, I.R × I.R) 𝓘(ℝ, I.V) ∞
      (fun q : I.R × I.R => g.tube.exp (g.node j) ((g.nodeFrame j).symm q.1)) U₁ :=
    htube.2.2.1.comp hmap1.contMDiffOn fun _ hq => hq
  have hmap2 : ContMDiff 𝓘(ℝ, I.R × I.R) 𝓘(ℝ, I.V).tangent ∞
      (fun q : I.R × I.R => (⟨g.node j, (g.nodeFrame j).symm q.2⟩ : I.TX)) :=
    contMDiff_tangent_mk_const (g.node j)
      ((nodeFrameSymmCLM g j).contDiff.comp contDiff_snd)
  have hpt : ContMDiffOn 𝓘(ℝ, I.R × I.R) 𝓘(ℝ, I.V).tangent ∞
      (fun q : I.R × I.R => (⟨g.tube.exp (g.node j) ((g.nodeFrame j).symm q.1),
        g.tube.pt (g.node j) (g.tube.exp (g.node j) ((g.nodeFrame j).symm q.1))
          ((g.nodeFrame j).symm q.2)⟩ : I.TX)) U₁ :=
    htube.2.2.2.2.1.comp (hmap2.contMDiffOn.prod_mk hexp1) fun q hq =>
      (htube.2.2.2.2.2.2.1 _ hq).1
  exact hpt.continuousOn.isOpen_inter_preimage hU₁ htube.1

lemma nodeMap_contMDiffOn {g : G I} (hg : g.Good) (j : Fin g.D.N) :
    letI := I.J.ac.manifold
    ContMDiffOn 𝓘(ℝ, I.R × I.R) 𝓘(ℝ, I.V) ∞ (nodeMap g j) (nodeDom g j) := by
  letI := I.J.ac.manifold
  have htube := hg.2.2.2.1
  have hmap1 : ContMDiff 𝓘(ℝ, I.R × I.R) 𝓘(ℝ, I.V).tangent ∞
      (fun q : I.R × I.R => (⟨g.node j, (g.nodeFrame j).symm q.1⟩ : I.TX)) :=
    contMDiff_tangent_mk_const (g.node j)
      ((nodeFrameSymmCLM g j).contDiff.comp contDiff_fst)
  have hexp1 : ContMDiffOn 𝓘(ℝ, I.R × I.R) 𝓘(ℝ, I.V) ∞
      (fun q : I.R × I.R => g.tube.exp (g.node j) ((g.nodeFrame j).symm q.1)) (nodeDom g j) :=
    htube.2.2.1.comp hmap1.contMDiffOn fun _ hq => hq.1
  have hmap2 : ContMDiff 𝓘(ℝ, I.R × I.R) 𝓘(ℝ, I.V).tangent ∞
      (fun q : I.R × I.R => (⟨g.node j, (g.nodeFrame j).symm q.2⟩ : I.TX)) :=
    contMDiff_tangent_mk_const (g.node j)
      ((nodeFrameSymmCLM g j).contDiff.comp contDiff_snd)
  have hpt : ContMDiffOn 𝓘(ℝ, I.R × I.R) 𝓘(ℝ, I.V).tangent ∞
      (fun q : I.R × I.R => (⟨g.tube.exp (g.node j) ((g.nodeFrame j).symm q.1),
        g.tube.pt (g.node j) (g.tube.exp (g.node j) ((g.nodeFrame j).symm q.1))
          ((g.nodeFrame j).symm q.2)⟩ : I.TX)) (nodeDom g j) :=
    htube.2.2.2.2.1.comp (hmap2.contMDiffOn.prod_mk hexp1) fun q hq =>
      (htube.2.2.2.2.2.2.1 _ hq.1).1
  exact htube.2.2.1.comp hpt fun _ hq => hq.2

/-- Transported directional derivative of `nodeMap g j` along `w : I.R × I.R`, read in
`g.nodeFrame j`, using the exact two-step parallel transport `pt base x₀ ∘ pt target base`. -/
def nodeCoeff (j : Fin g.D.N) (w : I.R × I.R) (q : I.R × I.R) : I.R :=
  letI := I.J.ac.manifold
  let u := (g.nodeFrame j).symm q.1
  let base := g.tube.exp (g.node j) u
  let target := nodeMap g j q
  let dv : I.V := mfderiv 𝓘(ℝ, I.R × I.R) 𝓘(ℝ, I.V) (nodeMap g j) q w
  g.nodeFrame j (g.tube.pt base (g.node j) (g.tube.pt target base dv))

/-- Constant tangent section `q ↦ ⟨q, w⟩` on a normed space is `C^∞`. -/
lemma contMDiff_tangentBundle_const {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] (w : E) :
    ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, E).tangent ∞
      (fun q : E => (⟨q, w⟩ : TangentBundle 𝓘(ℝ, E) E)) := by
  intro x₀
  rw [contMDiffAt_iff]
  let tr := trivializationAt E (TangentSpace 𝓘(ℝ, E)) x₀
  have htr_snd : ∀ q : E, (tr (⟨q, w⟩ : TangentBundle 𝓘(ℝ, E) E)).2 = w := fun q => by
    change tangentCoordChange 𝓘(ℝ, E) q x₀ q w = w
    simp [tangentCoordChange, extChartAt_model_space_eq_id]
  refine ⟨?_, ?_⟩
  · have hmem : (x₀, w) ∈ tr.target := ⟨mem_univ _, mem_univ _⟩
    have hcont : ContinuousAt
        (fun q : E => Bundle.TotalSpace.mk' E q (tr.symm q w)) x₀ :=
      ContinuousAt.comp (g := fun z : E × E => Bundle.TotalSpace.mk' E z.1 (tr.symm z.1 z.2))
        (f := fun q : E => (q, w))
        (tr.continuousOn_symm.continuousAt (tr.open_target.mem_nhds hmem))
        (continuousAt_id.prod continuousAt_const)
    have heq : (fun q : E => Bundle.TotalSpace.mk' E q (tr.symm q w)) =
        fun q : E => (⟨q, w⟩ : TangentBundle 𝓘(ℝ, E) E) := by
      funext q; refine Bundle.TotalSpace.ext rfl (heq_of_eq ?_)
      change tr.symm q w = w
      conv_lhs => rw [← htr_snd q]
      exact tr.symm_apply_apply_mk (mem_univ _) w
    rwa [heq] at hcont
  · simp only [writtenInExtChartAt, extChartAt_model_space_eq_id, PartialEquiv.refl_symm,
      PartialEquiv.refl_coe, id_eq, modelWithCornersSelf_coe, range_id, contDiffWithinAt_univ]
    have heq : (extChartAt 𝓘(ℝ, E).tangent (⟨x₀, w⟩ : TangentBundle 𝓘(ℝ, E) E) ∘
        (fun q : E => (⟨q, w⟩ : TangentBundle 𝓘(ℝ, E) E)) ∘ id) = fun q : E => (q, w) := by
      funext q; refine Prod.ext rfl (htr_snd q)
    rw [heq]
    exact (contDiff_id.prod contDiff_const).contDiffAt

lemma nodeCoeff_contDiffOn {g : G I} (hg : g.Good) (j : Fin g.D.N) (w : I.R × I.R) :
    ContDiffOn ℝ ∞ (nodeCoeff g j w) (nodeDom g j) := by
  letI := I.J.ac.manifold
  have htube := hg.2.2.2.1
  have hopen := nodeDom_isOpen hg j
  have hnm := nodeMap_contMDiffOn hg j
  have htan := hnm.contMDiffOn_tangentMapWithin (m := ∞) (by simp) hopen.uniqueMDiffOn
  have hsec : ContMDiff 𝓘(ℝ, I.R × I.R) 𝓘(ℝ, I.R × I.R).tangent ∞
      (fun q : I.R × I.R => (⟨q, w⟩ : TangentBundle 𝓘(ℝ, I.R × I.R) (I.R × I.R))) :=
    contMDiff_tangentBundle_const w
  have hdv_within : ContMDiffOn 𝓘(ℝ, I.R × I.R) 𝓘(ℝ, I.V).tangent ∞
      (fun q : I.R × I.R =>
        tangentMapWithin 𝓘(ℝ, I.R × I.R) 𝓘(ℝ, I.V) (nodeMap g j) (nodeDom g j) ⟨q, w⟩)
      (nodeDom g j) :=
    htan.comp hsec.contMDiffOn fun q hq => hq
  have hdv : ContMDiffOn 𝓘(ℝ, I.R × I.R) 𝓘(ℝ, I.V).tangent ∞
      (fun q : I.R × I.R =>
        (⟨nodeMap g j q, mfderiv 𝓘(ℝ, I.R × I.R) 𝓘(ℝ, I.V) (nodeMap g j) q w⟩ : I.TX))
      (nodeDom g j) := by
    refine hdv_within.congr fun q hq => ?_
    have hmd : MDifferentiableAt 𝓘(ℝ, I.R × I.R) 𝓘(ℝ, I.V) (nodeMap g j) q :=
      (hnm.contMDiffAt (hopen.mem_nhds hq)).mdifferentiableAt (by simp)
    change (⟨nodeMap g j q, mfderiv 𝓘(ℝ, I.R × I.R) 𝓘(ℝ, I.V) (nodeMap g j) q w⟩ : I.TX) =
      ⟨nodeMap g j q, mfderivWithin 𝓘(ℝ, I.R × I.R) 𝓘(ℝ, I.V) (nodeMap g j) (nodeDom g j) q w⟩
    rw [mfderivWithin_eq_mfderiv (hopen.uniqueMDiffWithinAt hq) hmd]
  have hmap1 : ContMDiff 𝓘(ℝ, I.R × I.R) 𝓘(ℝ, I.V).tangent ∞
      (fun q : I.R × I.R => (⟨g.node j, (g.nodeFrame j).symm q.1⟩ : I.TX)) :=
    contMDiff_tangent_mk_const (g.node j)
      ((nodeFrameSymmCLM g j).contDiff.comp contDiff_fst)
  have hexp1 : ContMDiffOn 𝓘(ℝ, I.R × I.R) 𝓘(ℝ, I.V) ∞
      (fun q : I.R × I.R => g.tube.exp (g.node j) ((g.nodeFrame j).symm q.1)) (nodeDom g j) :=
    htube.2.2.1.comp hmap1.contMDiffOn fun _ hq => hq.1
  have hpt1 : ContMDiffOn 𝓘(ℝ, I.R × I.R) 𝓘(ℝ, I.V).tangent ∞
      (fun q : I.R × I.R =>
        (⟨g.tube.exp (g.node j) ((g.nodeFrame j).symm q.1),
          g.tube.pt (nodeMap g j q) (g.tube.exp (g.node j) ((g.nodeFrame j).symm q.1))
            (mfderiv 𝓘(ℝ, I.R × I.R) 𝓘(ℝ, I.V) (nodeMap g j) q w)⟩ : I.TX)) (nodeDom g j) :=
    htube.2.2.2.2.1.comp (hdv.prod_mk hexp1) fun q hq =>
      (htube.2.2.2.2.2.2.2 _ _ (htube.2.2.2.2.2.2.1 _ hq.2).1).1
  have hpt2 : ContMDiffOn 𝓘(ℝ, I.R × I.R) 𝓘(ℝ, I.V).tangent ∞
      (fun q : I.R × I.R =>
        (⟨g.node j,
          g.tube.pt (g.tube.exp (g.node j) ((g.nodeFrame j).symm q.1)) (g.node j)
            (g.tube.pt (nodeMap g j q) (g.tube.exp (g.node j) ((g.nodeFrame j).symm q.1))
              (mfderiv 𝓘(ℝ, I.R × I.R) 𝓘(ℝ, I.V) (nodeMap g j) q w))⟩ : I.TX)) (nodeDom g j) :=
    htube.2.2.2.2.1.comp (hpt1.prod_mk contMDiffOn_const) fun q hq =>
      (htube.2.2.2.2.2.2.2 _ _ (htube.2.2.2.2.2.2.1 _ hq.1).1).1
  have hv_smooth : ContDiffOn ℝ ∞
      (fun q : I.R × I.R =>
        g.tube.pt (g.tube.exp (g.node j) ((g.nodeFrame j).symm q.1)) (g.node j)
          (g.tube.pt (nodeMap g j q) (g.tube.exp (g.node j) ((g.nodeFrame j).symm q.1))
            (mfderiv 𝓘(ℝ, I.R × I.R) 𝓘(ℝ, I.V) (nodeMap g j) q w))) (nodeDom g j) :=
    contDiffOn_snd_of_contMDiffOn_tangent hpt2
  exact (nodeFrameCLM g j).contDiff.comp_contDiffOn hv_smooth

/-- Matrix coefficient of `∂_d u₀` in the node-frame residual. -/
def matA1 (j : Fin g.D.N) (q : I.R × I.R) (r c : Component I) : ℝ :=
  nodeCoeff g j (Pi.single c 1, 0) q r

/-- Matrix coefficient of `∂_d ξ` in the node-frame residual. -/
def matA2 (j : Fin g.D.N) (q : I.R × I.R) (r c : Component I) : ℝ :=
  nodeCoeff g j (0, Pi.single c 1) q r

/-- Constant matrix of `I.J.ac.endo (g.node j)` in `g.nodeFrame j`. -/
def J0Mat (j : Fin g.D.N) (r c : Component I) : ℝ :=
  g.nodeFrame j (I.J.ac.endo (g.node j) ((g.nodeFrame j).symm (Pi.single c 1))) r

lemma matA1_contDiffOn {g : G I} (hg : g.Good) (j : Fin g.D.N) (r c : Component I) :
    ContDiffOn ℝ ∞ (fun q => matA1 g j q r c) (nodeDom g j) :=
  (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Component I => ℝ) r).contDiff.comp_contDiffOn
    (nodeCoeff_contDiffOn hg j (Pi.single c 1, 0))

lemma matA2_contDiffOn {g : G I} (hg : g.Good) (j : Fin g.D.N) (r c : Component I) :
    ContDiffOn ℝ ∞ (fun q => matA2 g j q r c) (nodeDom g j) :=
  (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Component I => ℝ) r).contDiff.comp_contDiffOn
    (nodeCoeff_contDiffOn hg j (0, Pi.single c 1))

lemma nodeCoeff_eq_sum (j : Fin g.D.N) (q : I.R × I.R) (du dξ : I.R) (r : Component I) :
    nodeCoeff g j (du, dξ) q r =
      (∑ c : Component I, matA1 g j q r c * du c) +
      (∑ c : Component I, matA2 g j q r c * dξ c) := by
  letI := I.J.ac.manifold
  have hw : (du, dξ) =
      (∑ c : Component I, du c • ((Pi.single c (1 : ℝ) : I.R), (0 : I.R))) +
      (∑ c : Component I, dξ c • ((0 : I.R), (Pi.single c (1 : ℝ) : I.R))) := by
    apply Prod.ext
    · ext i; simp [Prod.fst_sum, Finset.sum_apply, Pi.single_apply]
    · ext i; simp [Prod.snd_sum, Finset.sum_apply, Pi.single_apply]
  unfold matA1 matA2
  conv_lhs => unfold nodeCoeff; rw [hw]
  simp only [map_add, map_sum, _root_.map_smul, Finset.sum_apply, Pi.add_apply, Pi.smul_apply,
    smul_eq_mul, mul_comm]
  rfl

lemma J0Mat_mul (j : Fin g.D.N) (v : I.V) (r : Component I) :
    g.nodeFrame j (I.J.ac.endo (g.node j) v) r =
      ∑ c : Component I, J0Mat g j r c * g.nodeFrame j v c := by
  have hv : v = ∑ c : Component I, g.nodeFrame j v c • (g.nodeFrame j).symm (Pi.single c 1) := by
    apply (g.nodeFrame j).injective
    ext i
    simp [map_sum, _root_.map_smul, Finset.sum_apply, Pi.single_apply]
  conv_lhs => rw [hv]
  simp only [map_sum, _root_.map_smul, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, J0Mat,
    mul_comm]

/-- Directional component `D_d` in the node-frame residual formula. -/
def evalDir (j : Fin g.D.N) (q : I.R × I.R) (du dξ : I.R) (r : Component I) : ℝ :=
  (∑ c : Component I, matA1 g j q r c * du c) +
  (∑ c : Component I, matA2 g j q r c * dξ c)

/-- Explicit algebraic expression for `g.neckForm p (raw S p t x) j b y`. -/
def evalNeckExpr (j : Fin g.D.N) (u du0 du1 ξ dξ0 dξ1 : I.R) : Vec I := fun l =>
  match l.1 with
  | ⟨0, _⟩ =>
      (1 / 2 : ℝ) * (evalDir g j (u, ξ) du0 dξ0 l.2 -
        (2 * Real.pi) * ∑ c : Component I, J0Mat g j l.2 c * evalDir g j (u, ξ) du1 dξ1 c)
  | ⟨1, _⟩ =>
      (1 / 2 : ℝ) * (evalDir g j (u, ξ) du1 dξ1 l.2 +
        (2 * Real.pi)⁻¹ * ∑ c : Component I, J0Mat g j l.2 c * evalDir g j (u, ξ) du0 dξ0 c)

/-- Linearization of `evalDir` at `ξ = 0`. -/
def linDir (j : Fin g.D.N) (u du ξ dξ : I.R) (r : Component I) : ℝ :=
  (∑ c : Component I, ∑ k : Component I,
      fderiv ℝ (fun v => matA1 g j (u, v) r c) 0 (Pi.single k 1) * ξ k * du c) +
  (∑ c : Component I, matA2 g j (u, 0) r c * dξ c)

/-- Explicit algebraic expression for `g.neckForm p (variation S p t x) j b y`. -/
def linNeckExpr (j : Fin g.D.N) (u du0 du1 ξ dξ0 dξ1 : I.R) : Vec I := fun l =>
  match l.1 with
  | ⟨0, _⟩ =>
      (1 / 2 : ℝ) * (linDir g j u du0 ξ dξ0 l.2 -
        (2 * Real.pi) * ∑ c : Component I, J0Mat g j l.2 c * linDir g j u du1 ξ dξ1 c)
  | ⟨1, _⟩ =>
      (1 / 2 : ℝ) * (linDir g j u du1 ξ dξ1 l.2 +
        (2 * Real.pi)⁻¹ * ∑ c : Component I, J0Mat g j l.2 c * linDir g j u du0 ξ dξ0 c)

end ImplicitAtlas.Impl.Full.GW.AtlasRegularity.GeometricFamily.Fibres.Residual.Cylinders
