import ImplicitAtlas.Specs.Full.GW.AtlasFamilyNeck
import ImplicitAtlas.Impl.Full.GW.AtlasRegularity.GeometricFamily.TwoPaths.CoreDefect.Fibre
import ImplicitAtlas.Impl.Full.GW.AtlasRegularity.GeometricFamily.Residual.Zero.NeckGeom

/-!
# Node-frame exponential transport and zero-order linearization multiplier `neckR`

Fixes a node `j`, writes `X` for the tube coordinate around `g.node j`, `x = exp_n X`,
and `H(X, z) = exp_x (P_{n, x} (E⁻¹ z))`. Transporting `dH` back to the node via
`E ∘ P_{x, n} ∘ P_{H, x}` defines a smooth linear map `neckU (X, z) (dX, dz)` satisfying
`neckU (X, 0) (0, v) = v`. Differentiating `z ↦ neckU (X, z) (dX, 0)` at `z = 0` and
projecting with the node antilinear symbol produces `neckR j : Coeff I`, which vanishes
at `(0, 0)` and is smooth on a neighbourhood of `(0, 0)`.
-/
set_option maxHeartbeats 1500000

noncomputable section
open scoped Manifold ContDiff Topology
open ImplicitAtlas.Full ImplicitAtlas.Full.GW ImplicitAtlas.Full.GW.Vertical
open ImplicitAtlas.Full.GW.AtlasRegularityStages ImplicitAtlas.Full.GW.AtlasFamily
open ImplicitAtlas.Full.GW.AtlasFamilyNeck
open ImplicitAtlas.Impl.Full.GW.AtlasRegularity.GeometricFamily.TwoPaths.CoreDefect
open ImplicitAtlas.Impl.Full.GW.AtlasRegularity.GeometricFamily.Residual.Zero.NeckGeom
open Set Filter AN EL DM Bundle

namespace ImplicitAtlas.Impl.Full.GW.AtlasRegularity.GeometricFamily.TwoPaths.NeckDefect.Linearization

variable {I : Context} {g : G I}

local instance vfin_lin (I : Context) : FiniteDimensional ℝ I.V := I.J.ac.finite
local instance xmfd_lin (I : Context) : IsManifold 𝓘(ℝ, I.V) ∞ I.X := I.J.ac.manifold

/-- Base point `x = exp_n X` near node `j`. -/
def neckX (g : G I) (j : Fin g.D.N) (X : I.V) : I.X :=
  g.tube.exp (g.node j) X

/-- Vector `z` transported from the node frame to `T_{exp_n X} X`. -/
def neckV (g : G I) (j : Fin g.D.N) (X : I.V) (z : I.R) : I.V :=
  g.tube.pt (g.node j) (neckX g j X) ((g.nodeFrame j).symm z)

/-- The doubly-exponentialized map `H(X, z) = exp_{exp_n X}(P_{n, x} E⁻¹ z)`. -/
def neckH (g : G I) (j : Fin g.D.N) (q : I.V × I.R) : I.X :=
  g.tube.exp (neckX g j q.1) (neckV g j q.1 q.2)

/-- Open domain of `(X, z)` where `exp_n X` and `H(X, z)` both lie in `g.tube.source`. -/
def neckDom (g : G I) (j : Fin g.D.N) : Set (I.V × I.R) :=
  {q | q.1 ∈ expDom g (g.node j) ∧ (⟨neckX g j q.1, neckV g j q.1 q.2⟩ : I.TX) ∈ g.tube.source}

theorem neckV_zero (g : G I) (j : Fin g.D.N) (X : I.V) : neckV g j X 0 = 0 := by
  simp [neckV]

theorem neckH_zero (hg : g.Good) (j : Fin g.D.N) (X : I.V) :
    neckH g j (X, 0) = neckX g j X := by
  simp only [neckH, neckV_zero]
  exact (hg.2.2.2.1.2.2.2.2.2.1 (neckX g j X)).2.1

theorem mem_neckDom_zero (hg : g.Good) (j : Fin g.D.N) {X : I.V} (hX : X ∈ expDom g (g.node j)) :
    (X, (0 : I.R)) ∈ neckDom g j := by
  refine ⟨hX, ?_⟩
  rw [neckV_zero]
  exact (hg.2.2.2.1.2.2.2.2.2.1 (neckX g j X)).1

theorem neckX_target (hg : g.Good) (j : Fin g.D.N) {X : I.V} (hX : X ∈ expDom g (g.node j)) :
    (g.node j, neckX g j X) ∈ g.tube.target ∧ (neckX g j X, g.node j) ∈ g.tube.target := by
  have h1 : (g.node j, neckX g j X) ∈ g.tube.target :=
    (hg.2.2.2.1.2.2.2.2.2.2.1 ⟨g.node j, X⟩ hX).1
  exact ⟨h1, (hg.2.2.2.1.2.2.2.2.2.2.2 _ _ h1).1⟩

theorem neckH_target (hg : g.Good) (j : Fin g.D.N) {q : I.V × I.R} (hq : q ∈ neckDom g j) :
    (neckX g j q.1, neckH g j q) ∈ g.tube.target ∧ (neckH g j q, neckX g j q.1) ∈ g.tube.target := by
  have h1 : (neckX g j q.1, neckH g j q) ∈ g.tube.target :=
    (hg.2.2.2.1.2.2.2.2.2.2.1 ⟨neckX g j q.1, neckV g j q.1 q.2⟩ hq.2).1
  exact ⟨h1, (hg.2.2.2.1.2.2.2.2.2.2.2 _ _ h1).1⟩

theorem contMDiffOn_neckSec (hg : g.Good) (j : Fin g.D.N) :
    ContMDiffOn 𝓘(ℝ, I.V × I.R) 𝓘(ℝ, I.V).tangent ∞
      (fun q : I.V × I.R => (⟨neckX g j q.1, neckV g j q.1 q.2⟩ : I.TX))
      (expDom g (g.node j) ×ˢ univ) := by
  have h1 : ContMDiffOn 𝓘(ℝ, I.V × I.R) 𝓘(ℝ, I.V).tangent ∞
      (fun q : I.V × I.R => (⟨g.node j, (g.nodeFrame j).symm q.2⟩ : I.TX))
      (expDom g (g.node j) ×ˢ univ) := by
    have hl : ContDiff ℝ ∞ (fun q : I.V × I.R => (g.nodeFrame j).symm q.2) :=
      (LinearMap.toContinuousLinearMap (g.nodeFrame j).symm.toLinearMap).contDiff.comp contDiff_snd
    exact contMDiffOn_mk_const (g.node j) hl.contDiffOn
  have h2 : ContMDiffOn 𝓘(ℝ, I.V × I.R) 𝓘(ℝ, I.V) ∞
      (fun q : I.V × I.R => neckX g j q.1) (expDom g (g.node j) ×ˢ univ) :=
    (exp_smooth hg (g.node j)).comp contDiff_fst.contMDiff.contMDiffOn (fun q hq => hq.1)
  exact hg.2.2.2.1.2.2.2.2.1.comp (h1.prod_mk h2) (fun q hq => (neckX_target hg j hq.1).1)

theorem isOpen_neckDom (hg : g.Good) (j : Fin g.D.N) : IsOpen (neckDom g j) := by
  have hU : IsOpen (expDom g (g.node j) ×ˢ (univ : Set I.R)) :=
    (expDom_open hg (g.node j)).prod isOpen_univ
  have h := (contMDiffOn_neckSec hg j).continuousOn.isOpen_inter_preimage hU hg.2.2.2.1.1
  convert h using 1
  ext q; simp [neckDom]

theorem contMDiffOn_neckH (hg : g.Good) (j : Fin g.D.N) :
    ContMDiffOn 𝓘(ℝ, I.V × I.R) 𝓘(ℝ, I.V) ∞ (neckH g j) (neckDom g j) :=
  hg.2.2.2.1.2.2.1.comp
    ((contMDiffOn_neckSec hg j).mono fun _ hq => ⟨hq.1, mem_univ _⟩)
    (fun _ hq => hq.2)

theorem mdifferentiableAt_neckH (hg : g.Good) (j : Fin g.D.N) {q : I.V × I.R}
    (hq : q ∈ neckDom g j) :
    MDifferentiableAt 𝓘(ℝ, I.V × I.R) 𝓘(ℝ, I.V) (neckH g j) q :=
  ((contMDiffOn_neckH hg j).contMDiffAt ((isOpen_neckDom hg j).mem_nhds hq)).mdifferentiableAt
    (by simp)

/-- Derivative of `neckH`, transported back to `g.node j` and read in `g.nodeFrame j`. -/
def neckU (g : G I) (j : Fin g.D.N) (q dq : I.V × I.R) : I.R :=
  g.nodeFrame j (g.tube.pt (neckX g j q.1) (g.node j)
    (g.tube.pt (neckH g j q) (neckX g j q.1)
      (mfderiv 𝓘(ℝ, I.V × I.R) 𝓘(ℝ, I.V) (neckH g j) q dq)))

theorem neckU_add (g : G I) (j : Fin g.D.N) (q a b : I.V × I.R) :
    neckU g j q (a + b) = neckU g j q a + neckU g j q b := by
  unfold neckU
  rw [map_add, map_add, map_add, map_add]

theorem neckU_smul (g : G I) (j : Fin g.D.N) (q : I.V × I.R) (r : ℝ) (a : I.V × I.R) :
    neckU g j q (r • a) = r • neckU g j q a := by
  unfold neckU
  rw [map_smul, map_smul, map_smul, map_smul]

theorem neckU_zero_dir (g : G I) (j : Fin g.D.N) (q : I.V × I.R) :
    neckU g j q 0 = 0 := by
  unfold neckU
  rw [map_zero, map_zero, map_zero, map_zero]

theorem neckU_split (g : G I) (j : Fin g.D.N) (q : I.V × I.R) (dX : I.V) (s : ℝ) (dz : I.R) :
    neckU g j q (dX, s • dz) = neckU g j q (dX, 0) + s • neckU g j q (0, dz) := by
  have h : ((dX, s • dz) : I.V × I.R) = (dX, 0) + s • (0, dz) := by simp
  rw [h, neckU_add, neckU_smul]

theorem contDiffOn_neckU (hg : g.Good) (j : Fin g.D.N) :
    ContDiffOn ℝ ∞ (fun y : (I.V × I.R) × (I.V × I.R) => neckU g j y.1 y.2)
      (neckDom g j ×ˢ univ) := by
  set S : Set ((I.V × I.R) × (I.V × I.R)) := neckDom g j ×ˢ univ
  let m : (I.V × I.R) × (I.V × I.R) →
      TangentBundle 𝓘(ℝ, I.V × I.R) (I.V × I.R) := fun y => ⟨y.1, y.2⟩
  have hm : ContMDiff 𝓘(ℝ, (I.V × I.R) × (I.V × I.R)) 𝓘(ℝ, I.V × I.R).tangent ∞ m :=
    (contMDiff_tangentBundleModelSpaceHomeomorph_symm (I := 𝓘(ℝ, I.V × I.R))).comp
      ((contDiff_fst.contMDiff).prod_mk_space contDiff_snd.contMDiff)
  have hF := (contMDiffOn_neckH hg j).contMDiffOn_tangentMapWithin (m := ∞)
    (by simp) (isOpen_neckDom hg j).uniqueMDiffOn
  have hs1 : ContMDiffOn 𝓘(ℝ, (I.V × I.R) × (I.V × I.R)) 𝓘(ℝ, I.V).tangent ∞
      (fun y => (⟨neckH g j y.1,
        mfderiv 𝓘(ℝ, I.V × I.R) 𝓘(ℝ, I.V) (neckH g j) y.1 y.2⟩ : I.TX)) S := by
    refine (hF.comp (hm.contMDiffOn (s := S)) (fun y hy => hy.1)).congr fun y hy => ?_
    exact (tangentMapWithin_of_isOpen (isOpen_neckDom hg j) hy.1
      (mdifferentiableAt_neckH hg j hy.1) _).symm
  have hX : ContMDiffOn 𝓘(ℝ, (I.V × I.R) × (I.V × I.R)) 𝓘(ℝ, I.V) ∞
      (fun y => neckX g j y.1.1) S :=
    (exp_smooth hg (g.node j)).comp (contDiff_fst.comp contDiff_fst).contMDiff.contMDiffOn
      (fun y hy => hy.1.1)
  have hs2 := hg.2.2.2.1.2.2.2.2.1.comp (hs1.prod_mk hX) (fun y hy => (neckH_target hg j hy.1).2)
  have hs3 := hg.2.2.2.1.2.2.2.2.1.comp (hs2.prod_mk (contMDiffOn_const (c := g.node j)))
    (fun y hy => (neckX_target hg j hy.1.1).2)
  have hV : ContDiffOn ℝ ∞
      (fun y : (I.V × I.R) × (I.V × I.R) =>
        g.tube.pt (neckX g j y.1.1) (g.node j)
          (g.tube.pt (neckH g j y.1) (neckX g j y.1.1)
            (mfderiv 𝓘(ℝ, I.V × I.R) 𝓘(ℝ, I.V) (neckH g j) y.1 y.2))) S :=
    contDiffOn_snd_const (g.node j) hs3 (fun _ _ => rfl)
  exact (LinearMap.toContinuousLinearMap (g.nodeFrame j).toLinearMap).contDiff.comp_contDiffOn hV

/-- Vertical derivative at `z = 0` is the identity in the node frame. -/
theorem neckU_vertical_zero (hg : g.Good) (j : Fin g.D.N) {X : I.V}
    (hX : X ∈ expDom g (g.node j)) (v : I.R) :
    neckU g j (X, 0) (0, v) = v := by
  have hdom : (X, (0 : I.R)) ∈ neckDom g j := mem_neckDom_zero hg j hX
  let L : I.R →L[ℝ] I.V :=
    (LinearMap.toContinuousLinearMap (g.tube.pt (g.node j) (neckX g j X)).toLinearMap).comp
      (LinearMap.toContinuousLinearMap (g.nodeFrame j).symm.toLinearMap)
  have hcomp_eq : (fun z : I.R => neckH g j (X, z)) = fun z : I.R => g.tube.exp (neckX g j X) (L z) :=
    rfl
  have hexp_d : MDifferentiableAt 𝓘(ℝ, I.V) 𝓘(ℝ, I.V) (g.tube.exp (neckX g j X)) 0 := by
    have h0 : (0 : I.V) ∈ expDom g (neckX g j X) := (hg.2.2.2.1.2.2.2.2.2.1 _).1
    exact ((exp_smooth hg (neckX g j X)).contMDiffAt
      ((expDom_open hg _).mem_nhds h0)).mdifferentiableAt (by simp)
  have h1 : HasMFDerivAt 𝓘(ℝ, I.R) 𝓘(ℝ, I.V) (fun z : I.R => neckH g j (X, z)) 0
      ((mfderiv 𝓘(ℝ, I.V × I.R) 𝓘(ℝ, I.V) (neckH g j) (X, 0)).comp
        (ContinuousLinearMap.inr ℝ I.V I.R)) :=
    (mdifferentiableAt_neckH hg j hdom).hasMFDerivAt.comp 0
      (hasFDerivAt_prod_mk_right X (0 : I.R)).hasMFDerivAt
  have h2 : HasMFDerivAt 𝓘(ℝ, I.R) 𝓘(ℝ, I.V) (fun z : I.R => g.tube.exp (neckX g j X) (L z)) 0
      ((mfderiv 𝓘(ℝ, I.V) 𝓘(ℝ, I.V) (g.tube.exp (neckX g j X)) 0).comp L) := by
    have hL : HasMFDerivAt 𝓘(ℝ, I.R) 𝓘(ℝ, I.V) L 0 L := by
      simpa using L.hasFDerivAt.hasMFDerivAt
    have h0 : L 0 = 0 := map_zero L
    have hexp_d' : HasMFDerivAt 𝓘(ℝ, I.V) 𝓘(ℝ, I.V) (g.tube.exp (neckX g j X)) (L 0)
        (mfderiv 𝓘(ℝ, I.V) 𝓘(ℝ, I.V) (g.tube.exp (neckX g j X)) 0) := by
      rw [h0]; exact hexp_d.hasMFDerivAt
    exact hexp_d'.comp 0 hL
  have hderiv : mfderiv 𝓘(ℝ, I.V × I.R) 𝓘(ℝ, I.V) (neckH g j) (X, 0) (0, v) =
      mfderiv 𝓘(ℝ, I.V) 𝓘(ℝ, I.V) (g.tube.exp (neckX g j X)) 0 (L v) := by
    simpa [ContinuousLinearMap.comp_apply, ContinuousLinearMap.inr_apply] using
      DFunLike.congr_fun (hasMFDerivAt_unique h1 h2) v
  have hvert : mfderiv 𝓘(ℝ, I.V) 𝓘(ℝ, I.V) (g.tube.exp (neckX g j X)) 0 (L v) = L v :=
    (hg.2.2.2.1.2.2.2.2.2.1 (neckX g j X)).2.2.1 (L v)
  unfold neckU
  dsimp only
  rw [hderiv, hvert, neckH_zero hg j X, (hg.2.2.2.1.2.2.2.2.2.1 (neckX g j X)).2.2.2]
  have hinv := ((hg.2.2.2.1.2.2.2.2.2.2.2 _ _ (neckX_target hg j hX).1).2.2.2
    ((g.nodeFrame j).symm v)).1
  change g.nodeFrame j (g.tube.pt (neckX g j X) (g.node j)
    (g.tube.pt (g.node j) (neckX g j X) ((g.nodeFrame j).symm v))) = v
  rw [hinv, LinearEquiv.apply_symm_apply]

/-- Node complex structure in the node frame. -/
def neckJ (g : G I) (j : Fin g.D.N) : I.R →L[ℝ] I.R :=
  (LinearMap.toContinuousLinearMap (g.nodeFrame j).toLinearMap).comp
    ((I.J.ac.endo (g.node j)).comp
      (LinearMap.toContinuousLinearMap (g.nodeFrame j).symm.toLinearMap))

/-- Zero-order derivative `∂₂ neckU (X, 0) [·] (dX, 0)` as a continuous linear map `I.R →L[ℝ] I.R`. -/
def neckA (g : G I) (j : Fin g.D.N) (X dX : I.V) : I.R →L[ℝ] I.R :=
  fderiv ℝ (fun z : I.R => neckU g j (X, z) (dX, 0)) 0

/-- The companion direction `v_i` with `j (d e_i) = d v_i`. -/
def companionDir (a : Fin 2) : PlaneCoord :=
  if a = 0 then (-(2 * Real.pi)) • planeDir 1 else (2 * Real.pi)⁻¹ • planeDir 0

/-- The lower-order zero-order multiplier `R j (X, L) : I.R →L[ℝ] Values I`. -/
def neckR (g : G I) (j : Fin g.D.N) : Coeff I :=
  fun q =>
    ContinuousLinearMap.pi fun i : Row I =>
      (ContinuousLinearMap.proj (R := ℝ) i.2).comp
        ((1 / 2 : ℝ) • (neckA g j q.1 (q.2 (planeDir i.1)) +
          (neckJ g j).comp (neckA g j q.1 (q.2 (companionDir i.1)))))

theorem neckR_apply (g : G I) (j : Fin g.D.N) (q : I.V × (PlaneCoord →L[ℝ] I.V))
    (c : I.R) (i : Row I) :
    neckR g j q c i =
      ((1 / 2 : ℝ) • (neckA g j q.1 (q.2 (planeDir i.1)) c +
        neckJ g j (neckA g j q.1 (q.2 (companionDir i.1)) c))) i.2 := rfl

theorem neckA_zero_dir (g : G I) (j : Fin g.D.N) (X : I.V) : neckA g j X 0 = 0 := by
  unfold neckA
  have h : (fun z : I.R => neckU g j (X, z) (0, 0)) = fun _ => (0 : I.R) := by
    funext z; exact neckU_zero_dir g j (X, z)
  rw [h, fderiv_const]
  rfl

theorem neckR_zero (g : G I) (j : Fin g.D.N) : neckR g j 0 = 0 := by
  ext c i
  simp [neckR_apply, neckA_zero_dir]

theorem contDiffOn_neckA (hg : g.Good) (j : Fin g.D.N) :
    ContDiffOn ℝ ∞ (fun p : I.V × I.V => neckA g j p.1 p.2) (expDom g (g.node j) ×ˢ univ) := by
  let Φ : (I.V × I.V) × I.R → I.R := fun y => neckU g j (y.1.1, y.2) (y.1.2, 0)
  let W : Set ((I.V × I.V) × I.R) := {y | (y.1.1, y.2) ∈ neckDom g j}
  have hmap : ContDiff ℝ ∞ (fun y : (I.V × I.V) × I.R => ((y.1.1, y.2), (y.1.2, (0 : I.R)))) :=
    ((contDiff_fst.comp contDiff_fst).prod contDiff_snd).prod
      ((contDiff_snd.comp contDiff_fst).prod contDiff_const)
  have hW : IsOpen W :=
    (isOpen_neckDom hg j).preimage ((continuous_fst.comp continuous_fst).prod_mk continuous_snd)
  have hΦ : ContDiffOn ℝ ∞ Φ W :=
    (contDiffOn_neckU hg j).comp hmap.contDiffOn (fun y hy => ⟨hy, mem_univ _⟩)
  have hdΦ := hΦ.fderivWithin hW.uniqueDiffOn (m := ∞) (by simp)
  have hin : ContDiffOn ℝ ∞ (fun p : I.V × I.V => (p, (0 : I.R))) (expDom g (g.node j) ×ˢ univ) :=
    contDiffOn_id.prod contDiffOn_const
  have hmaps : MapsTo (fun p : I.V × I.V => (p, (0 : I.R))) (expDom g (g.node j) ×ˢ univ) W :=
    fun p hp => mem_neckDom_zero hg j hp.1
  have hcomp := (hdΦ.comp hin hmaps).clm_comp
    (contDiffOn_const (c := ContinuousLinearMap.inr ℝ (I.V × I.V) I.R))
  refine hcomp.congr fun p hp => ?_
  have hpW : (p, (0 : I.R)) ∈ W := hmaps hp
  have hdiffΦ : DifferentiableAt ℝ Φ (p, (0 : I.R)) :=
    (hΦ.contDiffAt (hW.mem_nhds hpW)).differentiableAt (by simp)
  have hchain : HasFDerivAt (fun z : I.R => Φ (p, z))
      ((fderiv ℝ Φ (p, (0 : I.R))).comp (ContinuousLinearMap.inr ℝ (I.V × I.V) I.R)) 0 :=
    hdiffΦ.hasFDerivAt.comp 0 (hasFDerivAt_prod_mk_right p (0 : I.R))
  change neckA g j p.1 p.2 =
    (fderivWithin ℝ Φ W (p, (0 : I.R))).comp (ContinuousLinearMap.inr ℝ (I.V × I.V) I.R)
  rw [fderivWithin_of_isOpen hW hpW]
  exact hchain.fderiv

theorem contDiffOn_neckR (hg : g.Good) (j : Fin g.D.N) :
    ∃ U ∈ 𝓝 (0 : I.V × (PlaneCoord →L[ℝ] I.V)), ContDiffOn ℝ ∞ (neckR g j) U := by
  refine ⟨expDom g (g.node j) ×ˢ univ,
    ((expDom_open hg (g.node j)).prod isOpen_univ).mem_nhds ⟨zero_dom hg (g.node j), mem_univ _⟩, ?_⟩
  rw [contDiffOn_clm_apply]
  intro c
  rw [contDiffOn_pi]
  intro i
  have heval : ∀ w : PlaneCoord,
      ContDiffOn ℝ ∞ (fun q : I.V × (PlaneCoord →L[ℝ] I.V) => neckA g j q.1 (q.2 w) c)
        (expDom g (g.node j) ×ˢ univ) := fun w => by
    have hq : ContDiffOn ℝ ∞ (fun q : I.V × (PlaneCoord →L[ℝ] I.V) => (q.1, q.2 w))
        (expDom g (g.node j) ×ˢ univ) :=
      contDiffOn_fst.prod ((ContinuousLinearMap.apply ℝ I.V w).contDiff.comp contDiff_snd).contDiffOn
    have hA : ContDiffOn ℝ ∞ (fun q : I.V × (PlaneCoord →L[ℝ] I.V) => neckA g j q.1 (q.2 w))
        (expDom g (g.node j) ×ˢ univ) :=
      (contDiffOn_neckA hg j).comp hq (fun q hq' => ⟨hq'.1, mem_univ _⟩)
    exact hA.clm_apply contDiffOn_const
  have hsum : ContDiffOn ℝ ∞ (fun q : I.V × (PlaneCoord →L[ℝ] I.V) =>
      (1 / 2 : ℝ) • (neckA g j q.1 (q.2 (planeDir i.1)) c +
        neckJ g j (neckA g j q.1 (q.2 (companionDir i.1)) c)))
      (expDom g (g.node j) ×ˢ univ) :=
    contDiffOn_const.smul ((heval (planeDir i.1)).add
      ((neckJ g j).contDiff.comp_contDiffOn (heval (companionDir i.1))))
  exact (ContinuousLinearMap.proj (R := ℝ) i.2).contDiff.comp_contDiffOn hsum

/-- Continuous linear map realizing `g.anchored p j b y : I.V → I.R`. -/
def anchCLM (g : G I) (p : g.D.P) (j : Fin g.D.N) (b : Bool) (y : PlaneCoord) : I.V →L[ℝ] I.R :=
  (LinearMap.toContinuousLinearMap (g.nodeFrame j).toLinearMap).comp
    (LinearMap.toContinuousLinearMap (g.tube.pt (g.u p (g.c.endPt p j b y)) (g.node j)).toLinearMap)

end ImplicitAtlas.Impl.Full.GW.AtlasRegularity.GeometricFamily.TwoPaths.NeckDefect.Linearization
