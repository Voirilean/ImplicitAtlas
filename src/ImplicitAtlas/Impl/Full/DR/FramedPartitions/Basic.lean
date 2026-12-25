import ImplicitAtlas.Specs.Full.DR.LocalDual
import ImplicitAtlas.Impl.Full.DR.LocalDual.Laws

/-!
# Local frames on closed pieces

Basic lemmas about `Frame`, `Frames`, `Frame.change`, and their behaviour under restriction.
These are used by the constructions of Pardon A.9.11--12.
-/
noncomputable section
open CategoryTheory TopologicalSpace Opposite
namespace ImplicitAtlas.Full.DR

namespace FramedAux

/-- A vector in a finite free module is the sum of its coordinates times the standard basis
vectors. -/
theorem pi_eq_sum_single {n : ℕ} {R : Type} [Semiring R] (v : Fin n → R) :
    v = ∑ i, v i • (Pi.single i (1 : R) : Fin n → R) := by
  funext j
  simp [Finset.sum_apply, Pi.single_apply]

/-- Two linear equivalences between finite free modules are equal if they agree on the
standard basis vectors. -/
theorem linearEquiv_eq_of_single {n m : ℕ} {R : Type} [Semiring R]
    (e f : (Fin n → R) ≃ₗ[R] (Fin m → R))
    (h : ∀ i, e (Pi.single i (1 : R)) = f (Pi.single i (1 : R))) : e = f := by
  apply LinearEquiv.ext
  intro v
  have hv := pi_eq_sum_single v
  calc e v = e (∑ i, v i • (Pi.single i (1 : R) : Fin n → R)) := congrArg e hv
    _ = ∑ i, v i • e (Pi.single i (1 : R)) := by simp only [map_sum, map_smul]
    _ = ∑ i, v i • f (Pi.single i (1 : R)) := by simp only [h]
    _ = f (∑ i, v i • (Pi.single i (1 : R) : Fin n → R)) := by simp only [map_sum, map_smul]
    _ = f v := (congrArg f hv).symm

end FramedAux

variable {R X : Type} [CommRing R] [TopologicalSpace X]
variable {F : HA.OnCompacts R X} {S T : Set X}

namespace Frame

/-- The fiber map of a restricted frame is the original fiber map. -/
theorem fiber_restrict (a : Frame F S) (h : T ⊆ S) (x : X) (hx : x ∈ T) :
    (a.restrict h).fiber x hx = a.fiber x (h hx) := by
  unfold Frame.fiber Frame.restrict
  congr 1

/-- The change of frame of restricted frames is the original change map. -/
theorem change_restrict (a : Frame F S) (b : Frame F T) (hS : T ⊆ S) (hT : T ⊆ T)
    (x : X) (hx : x ∈ T) :
    ((a.restrict hS).change (b.restrict hT) x hx hx) = a.change b x (hS hx) (hT hx) := by
  unfold Frame.change
  rw [fiber_restrict, fiber_restrict]

/-- Change of frames evaluated on a vector. -/
theorem change_apply (a : Frame F S) (b : Frame F T) (x : X) (hx : x ∈ S) (hy : x ∈ T)
    (z : Fin a.rank → R) :
    a.change b x hx hy z = b.fiber x hy ((a.fiber x hx).symm z) := rfl

/-- Applying the change map to the value of a section recovers the value in the other frame. -/
theorem change_sectionValue (a : Frame F S) (b : Frame F T) (K : KSet X) (hKS : K.1 ⊆ S)
    (hKT : K.1 ⊆ T) (x : X) (hx : x ∈ K.1) (z : F.obj K) :
    a.change b x (hKS hx) (hKT hx)
        (a.fiber x (hKS hx) (sectionValue F K x hx z)) =
      b.fiber x (hKT hx) (sectionValue F K x hx z) := by
  rw [change_apply, LinearEquiv.symm_apply_apply]

/-- Equality of section values is preserved if the change of frame is the same at the two
points. -/
theorem fibers_eq_iff_of_change_eq (a : Frame F S) (b : Frame F T) (K : KSet X)
    (hKS : K.1 ⊆ S) (hKT : K.1 ⊆ T) (x y : X) (hx : x ∈ K.1) (hy : y ∈ K.1)
    (hxy : a.change b x (hKS hx) (hKT hx) = a.change b y (hKS hy) (hKT hy))
    (z : F.obj K) :
    (a.fiber x (hKS hx) (sectionValue F K x hx z) =
        a.fiber y (hKS hy) (sectionValue F K y hy z)) ↔
      (b.fiber x (hKT hx) (sectionValue F K x hx z) =
        b.fiber y (hKT hy) (sectionValue F K y hy z)) := by
  have h1 := change_sectionValue a b K hKS hKT x hx z
  have h2 := change_sectionValue a b K hKS hKT y hy z
  constructor
  · intro h
    rw [← h1, ← h2, h, hxy]
  · intro h
    rw [← h1, ← h2] at h
    rw [hxy] at h
    exact (a.change b y (hKS hy) (hKT hy)).injective h

/-- The value of the change of frame on a standard basis vector is given by a locally constant
function on the compact overlap. -/
theorem change_single (a : Frame F S) (b : Frame F T) (K : KSet X)
    (hKS : K.1 ⊆ S) (hKT : K.1 ⊆ T) (x : X) (hx : x ∈ K.1) (i : Fin a.rank) :
    a.change b x (hKS hx) (hKT hx) (Pi.single i (1 : R)) =
      b.coord K hKT
        ((a.coord K hKS).symm (LocallyConstant.const ↥K.1 (Pi.single i (1 : R)))) ⟨x, hx⟩ := by
  set z : F.obj K := (a.coord K hKS).symm (LocallyConstant.const ↥K.1 (Pi.single i (1 : R)))
  have hz : a.coord K hKS z = LocallyConstant.const ↥K.1 (Pi.single i (1 : R)) :=
    LinearEquiv.apply_symm_apply _ _
  have hval : a.fiber x (hKS hx) (sectionValue F K x hx z) = Pi.single i (1 : R) := by
    rw [Frame.fiber_section]
    rw [hz]
    rfl
  rw [change_apply, ← hval, LinearEquiv.symm_apply_apply]
  exact Frame.fiber_section b K hKT z x hx

/-- The change of frame between two frames on compact pieces is locally constant on the
overlap. -/
theorem isLocallyConstant_change [CompactSpace X] [T2Space X]
    (a : Frame F S) (b : Frame F T) (K : KSet X) (hKS : K.1 ⊆ S) (hKT : K.1 ⊆ T) :
    IsLocallyConstant (fun x : ↥K.1 => a.change b x.val (hKS x.2) (hKT x.2)) := by
  intro U
  rw [isOpen_iff_forall_mem_open]
  intro x hx
  let z : Fin a.rank → F.obj K := fun i =>
    (a.coord K hKS).symm (LocallyConstant.const ↥K.1 (Pi.single i (1 : R)))
  let g : Fin a.rank → ↥K.1 → (Fin b.rank → R) := fun i y =>
    b.coord K hKT (z i) y
  have hg : ∀ i, IsLocallyConstant (g i) := fun i =>
    (b.coord K hKT (z i)).isLocallyConstant
  have hopen : ∀ i, IsOpen {y : ↥K.1 | g i y = g i x} := fun i =>
    hg i {g i x}
  have hxmem : x ∈ ⋂ i, {y : ↥K.1 | g i y = g i x} := by
    simp
  refine ⟨⋂ i, {y : ↥K.1 | g i y = g i x}, ?_, isOpen_iInter_of_finite hopen, hxmem⟩
  intro y hy
  change a.change b y.val (hKS y.2) (hKT y.2) ∈ U
  have hy' : ∀ i, g i y = g i x := by
    intro i
    exact Set.mem_iInter.mp hy i
  have heq : a.change b y.val (hKS y.2) (hKT y.2) = a.change b x.val (hKS x.2) (hKT x.2) := by
    apply FramedAux.linearEquiv_eq_of_single
    intro i
    rw [Frame.change_single a b K hKS hKT y.val y.2 i]
    rw [Frame.change_single a b K hKS hKT x.val x.2 i]
    exact hy' i
  rw [heq]
  exact hx


/-- The two-point compact set `{x, y}`. -/
def pairK (x y : X) : KSet X :=
  ⟨{x, y}, by
    have h : ({x, y} : Set X) = {x} ∪ {y} := by ext z; simp [or_comm]
    rw [h]
    exact isCompact_singleton.union isCompact_singleton⟩

/-- Pointwise comparison of section values at two points of an arbitrary compact set, under
constancy of the change of frame at those two points. -/
theorem fibers_eq_iff_of_change_eq_point (a : Frame F S) (b : Frame F T) (K : KSet X)
    (x y : X) (hxK : x ∈ K.1) (hyK : y ∈ K.1)
    (hxS : x ∈ S) (hyS : y ∈ S) (hxT : x ∈ T) (hyT : y ∈ T)
    (hxy : a.change b x hxS hxT = a.change b y hyS hyT) (z : F.obj K) :
    (a.fiber x hxS (sectionValue F K x hxK z) =
        a.fiber y hyS (sectionValue F K y hyK z)) ↔
      (b.fiber x hxT (sectionValue F K x hxK z) =
        b.fiber y hyT (sectionValue F K y hyK z)) := by
  let K' : KSet X := pairK x y
  have hsub : K'.1 ⊆ K.1 := by
    intro q hq
    simp only [K', pairK, Set.mem_insert_iff, Set.mem_singleton_iff] at hq
    rcases hq with rfl | rfl
    · exact hxK
    · exact hyK
  have hKS' : K'.1 ⊆ S := by
    intro q hq
    simp only [K', pairK, Set.mem_insert_iff, Set.mem_singleton_iff] at hq
    rcases hq with rfl | rfl
    · exact hxS
    · exact hyS
  have hKT' : K'.1 ⊆ T := by
    intro q hq
    simp only [K', pairK, Set.mem_insert_iff, Set.mem_singleton_iff] at hq
    rcases hq with rfl | rfl
    · exact hxT
    · exact hyT
  have hxK' : x ∈ K'.1 := by simp [K', pairK]
  have hyK' : y ∈ K'.1 := by simp [K', pairK]
  let z' : F.obj K' := F.res K K' hsub z
  have hxval : sectionValue F K' x hxK' z' = sectionValue F K x hxK z := by
    simpa [z'] using Frames.sectionValue_res K K' hsub z x hxK'
  have hyval : sectionValue F K' y hyK' z' = sectionValue F K y hyK z := by
    simpa [z'] using Frames.sectionValue_res K K' hsub z y hyK'
  have hxy' : a.change b x (hKS' hxK') (hKT' hxK') =
      a.change b y (hKS' hyK') (hKT' hyK') := by
    simpa using hxy
  have hmain := a.fibers_eq_iff_of_change_eq b K' hKS' hKT' x y hxK' hyK' hxy' z'
  have hAx : a.fiber x hxS (sectionValue F K x hxK z) =
      a.fiber x (hKS' hxK') (sectionValue F K' x hxK' z') := by
    rw [hxval]
  have hAy : a.fiber y hyS (sectionValue F K y hyK z) =
      a.fiber y (hKS' hyK') (sectionValue F K' y hyK' z') := by
    rw [hyval]
  have hBx : b.fiber x hxT (sectionValue F K x hxK z) =
      b.fiber x (hKT' hxK') (sectionValue F K' x hxK' z') := by
    rw [hxval]
  have hBy : b.fiber y hyT (sectionValue F K y hyK z) =
      b.fiber y (hKT' hyK') (sectionValue F K' y hyK' z') := by
    rw [hyval]
  rw [hAx, hAy, hBx, hBy]
  exact hmain

end Frame

end ImplicitAtlas.Full.DR
end
