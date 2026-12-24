import ImplicitAtlas.Specs.Full.HF.SphereNovikovAlgebra
import ImplicitAtlas.Specs.Full.HF.AugmentedMFResolution
import ImplicitAtlas.Impl.Full.MC.MorseSingularComparison.Model

noncomputable section
open scoped TensorProduct DirectSum
namespace ImplicitAtlas.Full.HF
open FA

section Homology
universe u
variable {S : Type} [Ring S] {G : GradedRingStr S}
  (C : DgModule.{0,u} S G)

theorem hfBoundaryCycle (x : C.toGradedModule.carrier) :
    C.d.toLinearMap x ∈ LinearMap.ker C.d.toLinearMap := C.d_sq x

theorem hfDifferentialDegree {i : ℤ} {x : C.toGradedModule.carrier}
    (hx : x ∈ C.toGradedModule.piece i) :
    C.d.toLinearMap x ∈ C.toGradedModule.piece (i+1) := C.d.homogeneous hx

abbrev hfBoundaries := (LinearMap.range C.d.toLinearMap).comap
  (LinearMap.ker C.d.toLinearMap).subtype

abbrev HF08VertexHomology := (LinearMap.ker C.d.toLinearMap) ⧸ hfBoundaries C

def hfHomologyPiece (i : ℤ) : AddSubgroup (HF08VertexHomology C) where
  carrier := {z | ∃ x : LinearMap.ker C.d.toLinearMap,
    x.val ∈ C.toGradedModule.piece i ∧ (hfBoundaries C).mkQ x = z}
  zero_mem' := ⟨0, (C.toGradedModule.piece i).zero_mem, map_zero _⟩
  add_mem' := by
    rintro _ _ ⟨x,hx,rfl⟩ ⟨y,hy,rfl⟩
    exact ⟨x+y, (C.toGradedModule.piece i).add_mem hx hy, map_add _ _ _⟩
  neg_mem' := by
    rintro _ ⟨x,hx,rfl⟩
    exact ⟨-x, (C.toGradedModule.piece i).neg_mem hx, map_neg _ _⟩

theorem hfPiece_smul {i j : ℤ} {s : S} {z : HF08VertexHomology C}
    (hs : s ∈ G.piece i) (hz : z ∈ hfHomologyPiece C j) :
    s • z ∈ hfHomologyPiece C (i+j) := by
  obtain ⟨x,hx,rfl⟩ := hz
  exact ⟨s • x, C.toGradedModule.smul_mem hs hx, map_smul _ _ _⟩

variable {C} {B : DgModule.{0,u} S G}

def hfCycleMap (f : DgModule.ChainMap C B) :
    LinearMap.ker C.d.toLinearMap →ₗ[S] LinearMap.ker B.d.toLinearMap :=
  (f.toHom.toLinearMap.comp (LinearMap.ker C.d.toLinearMap).subtype).codRestrict _ (by
    intro x
    change B.d.toLinearMap (f.toHom.toLinearMap x.val) = 0
    rw [← f.comm, LinearMap.mem_ker.mp x.property, map_zero])

def hfHomologyMap (f : DgModule.ChainMap C B) :
    HF08VertexHomology C →ₗ[S] HF08VertexHomology B :=
  Submodule.mapQ (hfBoundaries C) (hfBoundaries B) (hfCycleMap f) (by
    intro x hx
    obtain ⟨y,hy⟩ := (show x.val ∈ LinearMap.range C.d.toLinearMap from hx)
    exact ⟨f.toHom.toLinearMap y, (f.comm y).symm.trans (congrArg f.toHom.toLinearMap hy)⟩)

theorem hfHomologyMap_piece (f : DgModule.ChainMap C B) {i : ℤ}
    {z : HF08VertexHomology C} (hz : z ∈ hfHomologyPiece C i) :
    hfHomologyMap f z ∈ hfHomologyPiece B i := by
  obtain ⟨x,hx,rfl⟩ := hz
  refine ⟨hfCycleMap f x, ?_, rfl⟩
  simpa using f.toHom.homogeneous hx

theorem hfHomotopyInvariant {f g : DgModule.ChainMap C B}
    (h : DgModule.ChainHomotopic f g) : hfHomologyMap f = hfHomologyMap g := by
  obtain ⟨k,_,hk⟩ := h
  apply LinearMap.ext
  intro z
  obtain ⟨x,rfl⟩ := (hfBoundaries C).mkQ_surjective z
  change (hfBoundaries B).mkQ (hfCycleMap f x) = (hfBoundaries B).mkQ (hfCycleMap g x)
  rw [← sub_eq_zero, ← map_sub, ← LinearMap.mem_ker, Submodule.ker_mkQ]
  refine ⟨k x.val, ?_⟩
  change B.d.toLinearMap (k x.val) = f.toHom.toLinearMap x.val - g.toHom.toLinearMap x.val
  rw [hk, LinearMap.mem_ker.mp x.property, map_zero, add_zero]

end Homology

section Sphere
set_option maxHeartbeats 1200000
set_option synthInstance.maxHeartbeats 200000
open MC.Comparison
variable {X : Type} [TopologicalSpace X] (D : DiskChain) (x : X)
  (c : sphereGroup D x →+ ℤ) (a : sphereGroup D x →+ ℝ)

local notation "Λ" => HF08Novikov D x c a
local notation "Γ₀" => HF08SphereGrading D x c a

theorem hfDeltaDegree (b : sphereGroup D x) :
    hfDelta Γ₀ (Multiplicative.ofAdd b) ∈ (hfSphereGraded D x c a).piece (2 * c b) := by
  refine ⟨(hfDelta Γ₀ (Multiplicative.ofAdd b)).property, ?_⟩
  intro t ht
  exact if_neg (show t ≠ Multiplicative.ofAdd b from fun e => ht (congrArg (Γ₀).gr e))

abbrev hfSingularTerm (k : ℕ) := Λ ⊗[ℤ] ↥(HZ X k)
abbrev HF08SingularSum := ⨁ k : ℕ, hfSingularTerm D x c a k

def hfSingularDegree (n : ℤ) (z : HF08SingularSum D x c a) : Prop :=
  ∀ k, z k ∈ TensorDegree Γ₀ ↥(HZ X k) (n - (k : ℤ))

theorem hfTensorAction (s r : Λ) (k : ℕ) (y : HZ X k) :
    s • (r ⊗ₜ[ℤ] y) = (s * r) ⊗ₜ[ℤ] y := rfl

theorem hfSingular_smul {i j : ℤ} {s : Λ} {z : HF08SingularSum D x c a}
    (hs : s ∈ (hfSphereGraded D x c a).piece i) (hz : hfSingularDegree D x c a j z) :
    hfSingularDegree D x c a (i+j) (s • z) := by
  intro k
  change s • z k ∈ TensorDegree Γ₀ ↥(HZ X k) (i+j-k)
  have h := hz k
  generalize z k = w at h ⊢
  unfold TensorDegree at h
  induction h using Submodule.span_induction with
  | mem u hw =>
    obtain ⟨r,y,hr,rfl⟩ := hw
    rw [hfTensorAction, show i+j-(k : ℤ) = i+(j-k) by omega]
    exact Submodule.subset_span ⟨s*r, y, (hfSphereGraded D x c a).mul_mem hs hr, rfl⟩
  | zero => rw [smul_zero]; exact Submodule.zero_mem _
  | add u v _ _ hu hv => rw [smul_add]; exact Submodule.add_mem _ hu hv
  | smul n u _ hu => rw [smul_comm s n]; exact Submodule.smul_mem _ _ hu

theorem hfTorsionVanishes {A : Type} [AddCommGroup A] (r : Λ) (y : A)
    {n : ℤ} (hn : n ≠ 0) (hy : n • y = 0) :
    r ⊗ₜ[ℤ] y = 0 := by
  let t : Λ := (n : ℚ)⁻¹ • r
  have ht : n • t = r := by
    rw [← Int.cast_smul_eq_zsmul ℚ]
    exact smul_inv_smul₀ (by exact_mod_cast hn : (n : ℚ) ≠ 0) r
  rw [← ht, TensorProduct.smul_tmul, hy, TensorProduct.tmul_zero]

variable {Z : SemiBase.{0}} {P : Generators.{0,0} Z}
  {E : EquivariantFlowCategoryDiagram Z P (Multiplicative (sphereGroup D x))}
  {A : EquivariantCornerAtlas E}
  {orient : CornerAtlas.EquivariantCoherentOrientation E A}
  (F : EQ.MFResolutionFaceData (E := E) (A := A) («ω» := orient) (R := ℚ))
  (Ht : DgNerveDiagram.{0,1,0} (EQ.mfResolutionSemiBase F) (HF08Novikov D x c a) (hfSphereGraded D x c a))

abbrev HF08MFHomology (v : (EQ.mfResolutionSemiBase F).cell 0) :=
  HF08VertexHomology (Ht.vertexDg v)

def hfMFEdge (e : (EQ.mfResolutionSemiBase F).cell 1) :
    HF08MFHomology D x c a F Ht ((EQ.mfResolutionSemiBase F).vertex e) →ₗ[Λ]
    HF08MFHomology D x c a F Ht ((EQ.mfResolutionSemiBase F).lastVertex e) :=
  hfHomologyMap (Ht.edgeChainMap e)

/-- Theorem 10.7.1 at the specified vertex of the augmented resolution.
The geometric construction of this equivalence is a separate obligation. -/
def HF08MFBaseChangeStatement (v : (EQ.mfResolutionSemiBase F).cell 0) : Prop :=
  ∃ e : HF08MFHomology D x c a F Ht v ≃ₗ[Λ] HF08SingularSum D x c a,
    ∀ n z, z ∈ hfHomologyPiece (Ht.vertexDg v) n ↔ hfSingularDegree D x c a n (e z)

end Sphere
end ImplicitAtlas.Full.HF
end
