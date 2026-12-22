import ImplicitAtlas.Specs.Full.AN.Floer.FloerPerturbation
import ImplicitAtlas.Specs.Full.AN.PointwiseEquations

/-!
# Input for the local Hamiltonian Floer model
Pardon, arXiv:1309.2370v6, Appendix C.1 (i)–(v) and C.1.1–C.1.4, pp. 164–169.
The fixed choices are linked by dependent types. In particular the orbit labels used
by the stratum are precisely those of the finite-energy building. The equation
(C.1.1) is tested separately on these data.
-/

noncomputable section
open scoped Manifold ContDiff Classical Topology
namespace ImplicitAtlas.Full.AN
open FloerMorse GluingParams CylinderVariation

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {B : Type} [TopologicalSpace B]

/-- A single system of local choices for either Proposition 10.3.3 or 10.6.2.
The two stabilizing slices are part of S, distinct from the reindexed intersection
conditions. The marked subcurve uses the *same* ends, marks and stratum as the
deformation. The universal families can have different model spaces for each β. -/
structure FloerLocalInput (I : ModelWithCorners ℝ E B) (M : Type) [TopologicalSpace M]
    [ChartedSpace B M] where
  symp : SymplecticStructure I M
  n : ℕ
  k : ℕ
  σ : FloerHamiltonianSimplex symp n
  γminus : σ.Orbit 0
  γplus : σ.Orbit (Fin.last n)
  T : FloerCylinderTree k
  p : FloerMorsePath n k
  u : FloerSmoothBuilding σ T p γminus γplus
  st : FloerStratum n σ.Orbit
  Dm : FloerMorseDeformation σ.Orbit p u.orbit st
  ι : Type
  [finiteIndex : Fintype ι]
  S : FloerSlices u Dm ι
  D : FloerCylinderDeformation T p
  Csub : FloerMarkedSubcurve S D
  V : S.Obstructions
  Bm : ι → Type
  Cm : ι → Type
  [baseTop : ∀ β, TopologicalSpace (Bm β)]
  [curveTop : ∀ β, TopologicalSpace (Cm β)]
  EBm : ι → Type
  [baseGroup : ∀ β, NormedAddCommGroup (EBm β)]
  [baseSpace : ∀ β, NormedSpace ℝ (EBm β)]
  HBm : ι → Type
  [baseModelTop : ∀ β, TopologicalSpace (HBm β)]
  ECm : ι → Type
  [curveGroup : ∀ β, NormedAddCommGroup (ECm β)]
  [curveSpace : ∀ β, NormedSpace ℝ (ECm β)]
  HCm : ι → Type
  [curveModelTop : ∀ β, TopologicalSpace (HCm β)]
  IBm : ∀ β, ModelWithCorners ℝ (EBm β) (HBm β)
  ICm : ∀ β, ModelWithCorners ℝ (ECm β) (HCm β)
  [baseChart : ∀ β, ChartedSpace (HBm β) (Bm β)]
  [curveChart : ∀ β, ChartedSpace (HCm β) (Cm β)]
  U : ∀ β, FloerUniversalCurve (S.obstructionRanks β) (Bm β) (Cm β) (IBm β) (ICm β)
  /-- Includes the central identifications, obstruction vector and vertical forms. -/
  P : FloerPerturbation S D Csub U V

namespace FloerLocalInput

attribute [instance] finiteIndex baseTop curveTop baseGroup baseSpace baseModelTop
  curveGroup curveSpace curveModelTop baseChart curveChart

variable {I : ModelWithCorners ℝ E B} {M : Type} [TopologicalSpace M] [ChartedSpace B M]
  (L : FloerLocalInput I M)

abbrev Coefficients := FloerObstruction.Total L.V
abbrev Coordinates := L.S.LambdaCoordinates L.D
abbrev Weights := L.p.Nonconstant → FloerSimplex L.n

/-- Parameters for the map λ, including the unthickened case I = ∅.
With no summands there are no conditions from a marked identification. -/
def lambdaDomain : Set L.Coordinates :=
  L.S.lambdaDomain L.D ∩ ⋂ β, (L.P.pulled β).domain

theorem lambdaDomain_near :
    L.lambdaDomain ∈ 𝓝[L.S.lambdaDomain L.D] (L.S.lambdaOrigin L.D) :=
  Filter.inter_mem self_mem_nhdsWithin (Filter.iInter_mem.2 fun β => (L.P.pulled β).near)

theorem origin_in_lambdaDomain : L.S.lambdaOrigin L.D ∈ L.lambdaDomain :=
  ⟨L.S.lambdaOrigin_mem L.D, Set.mem_iInter.2 fun β => (L.P.pulled β).origin⟩

theorem mem_common [Nonempty L.ι] {z : L.Coordinates} (hz : z ∈ L.lambdaDomain) :
    z ∈ L.P.commonDomain := by
  obtain ⟨β⟩ := ‹Nonempty L.ι›
  have h := Set.mem_iInter.1 hz.2
  exact ⟨(L.P.fibreMap β).subset ((L.P.pulled β).subset (h β)), h⟩

/-- Gluing, cylinder, marked-point and transverse Morse coordinates.
The length condition restricts to long necks. No trajectory is chosen here. -/
structure Parameters where
  z : L.Coordinates
  admissible : z ∈ L.lambdaDomain
  small : L.D.Small (L.S.gluing L.D z admissible.1)
  w : L.Weights
  slice : ∀ i, w i ∈ L.Dm.sliceWithin i

def origin : L.Parameters where
  z := L.S.lambdaOrigin L.D
  admissible := L.origin_in_lambdaDomain
  small := ⟨fun _ h => (h rfl).elim, fun _ h => (lt_irrefl _ h).elim⟩
  w := L.p.origin
  slice := L.Dm.origin_mem_sliceWithin

def alpha (a : L.Parameters) : GluingParams L.T.nBubble L.k :=
  L.S.gluing L.D a.z a.admissible.1

theorem forced_zero (a : L.Parameters) (i : Fin (L.k - 1)) (hi : L.Dm.forcedBreak i) :
    (L.alpha a).main i = 0 := a.admissible.1.1.2 i hi

/-- The relation specifying ℓ_{α,w} on the glued axes. -/
def IsTrajectory (a : L.Parameters) (ℓ : Fin L.k → ℝ → FloerSimplex L.n) : Prop :=
  L.Dm.trajectory (L.alpha a).main a.w ℓ

theorem origin_trajectory : L.IsTrajectory L.origin L.p.line := L.Dm.trajectory_base

/-- The deformed holomorphic cylinder coordinate on the normalization. -/
def cylinder (a : L.Parameters) (q : L.T.Preimage) : Cylinder :=
  L.D.cylinderFamily a.z.2.2.1 (L.T.pieceOf q.1) q.1 q.2

theorem cylinder_origin (q : L.T.Preimage) :
    L.cylinder L.origin q = L.T.cylinder (L.T.pieceOf q.1) q.1 q.2 := by
  unfold cylinder
  change L.D.cylinderFamily 0 _ _ _ = _
  rw [L.D.initial]

theorem mark_origin (i : Fin L.S.markCount) :
    L.u.trajectoryMap ((L.S.intersection.pointOf i).1, L.origin.z.2.2.2 i) ∈
      L.S.intersection.thickSet i := L.S.intersection.incidence i

/-- The real one-form in (C.1.6), before projection with respect to J. The second
component in the vertical tensor model records the value on j_y v. -/
def lambdaForm (z : L.Coordinates) (q : L.T.Preimage) (m : M) :
    L.Coefficients →ₗ[ℝ] (TangentSpace 𝓘(ℝ, ℂ) q.2 →ₗ[ℝ] TangentSpace I m) where
  toFun e := (LinearMap.fst ℝ _ _).comp (L.P.perturbation z q m e)
  map_add' e f := by ext v; simp
  map_smul' r e := by ext v; simp

theorem lambdaForm_sum (z : L.Coordinates) (q : L.T.Preimage) (m : M)
    (e : L.Coefficients) (v : TangentSpace 𝓘(ℝ, ℂ) q.2) :
    L.lambdaForm z q m e v = ∑ β, ((L.P.pulled β).lift z q m (e β) v).1 := by
  change (L.P.perturbation z q m e v).1 = _
  rw [L.P.perturbation_apply, LinearMap.sum_apply, Prod.fst_sum]

theorem lambdaForm_ends (a : L.Parameters) (q : L.T.Preimage) (m : M)
    (hq : q ∈ L.D.bubbleEndRegion ∨ q ∈ L.D.mainEndRegion ∨ q ∈ L.D.neckRegion (L.alpha a))
    (e : L.Coefficients) : L.lambdaForm a.z q m e = 0 := by
  apply LinearMap.ext
  intro v
  cases isEmpty_or_nonempty L.ι with
  | inl h => simp [L.lambdaForm_sum]
  | inr h =>
    change (L.P.perturbation a.z q m e v).1 = 0
    rw [L.P.perturbation_eq_zero_of_ends a.z q m (L.mem_common a.admissible) hq e]
    rfl

/-- Joint smoothness as a section, tested on tangent vectors in the two-component
model of the pullback. This is a property to prove from the local construction. -/
def SmoothPerturbation : Prop := L.P.IsSmooth L.symp.manifold

/-- Pullback of the one-form dτ on the Hamiltonian time circle. In the cylinder
coordinate Z = exp(s + i t) the form is Im(dZ/Z)/(2π), since τ is in turns.
This avoids choosing a branch of arg. -/
def timeForm (a : L.Parameters) (q : L.T.Preimage) (v : TangentSpace 𝓘(ℝ, ℂ) q.2) : ℝ :=
  let Z := fun x : RiemannSphere => (L.cylinder a (q.1, x)).coord
  let dZ : ℂ →L[ℝ] ℂ := mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) Z q.2
  (dZ v / Z q.2).im / (2 * Real.pi)

def simplexPoint (a : L.Parameters) (ℓ : Fin L.k → ℝ → FloerSimplex L.n)
    (q : L.T.Preimage) : FloerSimplex L.n :=
  ℓ (L.T.pieceOf q.1) (L.cylinder a q).2

/-- Local expression on a retained branch. The caller specifies the locus and
requires the trajectory relation and matching across identifications separately. -/
def residual (a : L.Parameters) (ℓ : Fin L.k → ℝ → FloerSimplex L.n)
    (f : L.T.Preimage → M) (e : L.Coefficients) (q : L.T.Preimage) :
    TangentSpace 𝓘(ℝ, ℂ) q.2 → TangentSpace I (f q) :=
  floerResidual (sourceJ (S := L.S) (D := L.D) a.z q)
    ((L.σ.almostComplex (L.simplexPoint a ℓ q)).endo (f q))
    (mfderiv 𝓘(ℝ, ℂ) I (fun x => f (q.1, x)) q.2)
    (L.lambdaForm a.z q (f q) e) (L.timeForm a q)
    (hamiltonianField L.symp
      (fun m => L.σ.hamiltonian (L.simplexPoint a ℓ q) m
        (unitCircleToAngle.symm (L.cylinder a q).1)) (f q))

/-- Equation (C.1.1), branchwise on the normalization away from main punctures.
At bubble nodes the equation is tested on both branches. -/
def BaseEquation : Prop :=
  ∀ q : L.T.Preimage, q.2 ∈ cylinderDomain L.T.main L.T.negEnd L.T.posEnd (L.T.pieceOf q.1) q.1 →
    ∀ v, L.residual L.origin L.p.line L.u.value L.P.baseVector q v = 0

theorem residual_antilinear (a : L.Parameters) (ℓ : Fin L.k → ℝ → FloerSimplex L.n)
    (f : L.T.Preimage → M) (e : L.Coefficients) (q : L.T.Preimage) :
    IsAntilinear (sourceJ (S := L.S) (D := L.D) a.z q)
      ((L.σ.almostComplex (L.simplexPoint a ℓ q)).endo (f q)) (L.residual a ℓ f e q) := by
  apply isAntilinear_antilinearPart
    ((L.σ.almostComplex (L.simplexPoint a ℓ q)).endo (f q)).toLinearMap
    ((L.σ.almostComplex (L.simplexPoint a ℓ q)).sq (f q))
  intro v
  rw [sourceJ_sq a.z a.admissible.1 q v]
  simp only [timeForm, map_neg, neg_div, Complex.neg_im, mul_neg, neg_smul, neg_add]

end FloerLocalInput
end ImplicitAtlas.Full.AN
end
