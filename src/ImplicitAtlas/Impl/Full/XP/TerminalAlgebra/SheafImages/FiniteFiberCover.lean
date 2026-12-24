import ImplicitAtlas.Specs.Full.HA.OpenCechSupports
import ImplicitAtlas.Impl.Full.XP.TerminalAlgebra.SheafImages.Neighborhoods

open TopologicalSpace
open ImplicitAtlas.Full.HA

namespace ImplicitAtlas.Full.XP.SheafImages

variable {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]

/-- A refinement that expresses each original open as a finite disjoint union. -/
structure IsFiniteCechPartition {V W : OpenCechCover X}
    (r : CoverRefinement V W) : Prop where
  finite : ∀ a, (r.toFun ⁻¹' {a}).Finite
  disjoint : ∀ ⦃b c⦄, b ≠ c → r.toFun b = r.toFun c →
    Disjoint (W.set b : Set X) (W.set c : Set X)
  covers : ∀ a x, x ∈ V.set a → ∃ b, r.toFun b = a ∧ x ∈ W.set b

private theorem finite_point_neighborhoods [T2Space X] {I : Type} [Finite I]
    (p : I → X) (hp : Function.Injective p) (A : I → Opens X)
    (hA : ∀ i, p i ∈ A i) :
    ∃ B : I → Opens X, (∀ i, p i ∈ B i) ∧ (∀ i, B i ≤ A i) ∧
      Pairwise (fun i j => Disjoint (B i : Set X) (B j : Set X)) := by
  classical
  have sep (i j : I) (h : i ≠ j) :
      ∃ L R : Set X, IsOpen L ∧ IsOpen R ∧ p i ∈ L ∧ p j ∈ R ∧ Disjoint L R :=
    t2_separation (fun e => h (hp e))
  choose L R hL hR hi hj hd using sep
  let D (i : I) : Set X :=
    ⋂ j : {j : I // j ≠ i}, L i j.1 (Ne.symm j.2) ∩ R j.1 i j.2
  have hD (i : I) : IsOpen (D i) :=
    isOpen_iInter_of_finite fun j => (hL i j.1 (Ne.symm j.2)).inter (hR j.1 i j.2)
  refine ⟨fun i => ⟨(A i : Set X) ∩ D i, (A i).2.inter (hD i)⟩, ?_, ?_, ?_⟩
  · intro i
    exact ⟨hA i, Set.mem_iInter.mpr fun j => ⟨hi i j.1 (Ne.symm j.2), hj j.1 i j.2⟩⟩
  · exact fun i _ hx => hx.1
  · intro i j h
    apply Set.disjoint_left.mpr
    intro x hx hy
    exact Set.disjoint_left.mp (hd i j h)
      ((Set.mem_iInter.mp hx.2 ⟨j, Ne.symm h⟩).1)
      ((Set.mem_iInter.mp hy.2 ⟨i, h⟩).2)

private theorem local_fiber_partition [T2Space X] [T2Space Y] [LocallyCompactSpace Y]
    (f : C(X, Y)) (hf : ∀ L : KSet Y, IsCompact (f ⁻¹' L.1))
    (y : Y) (hfin : (f ⁻¹' {y}).Finite) (O : Opens Y) (hy : y ∈ O)
    (U : OpenCechCover X) :
    ∃ (N : Opens Y) (B : (f ⁻¹' {y} : Set X) → Opens X)
      (a : (f ⁻¹' {y} : Set X) → U.ι),
      y ∈ N ∧ N ≤ O ∧ (f ⁻¹' (N : Set Y)) ⊆ ⋃ i, (B i : Set X) ∧
        (∀ i, B i ≤ U.set (a i)) ∧
        Pairwise (fun i j => Disjoint (B i : Set X) (B j : Set X)) := by
  classical
  letI := hfin.fintype
  choose a ha using fun i : (f ⁻¹' {y} : Set X) => U.covers i.1
  obtain ⟨B, hB, hBU, hdis⟩ := finite_point_neighborhoods
    (fun i : (f ⁻¹' {y} : Set X) => i.1) Subtype.val_injective (fun i => U.set (a i)) ha
  let K : KSet Y := ⟨{y}, isCompact_singleton⟩
  let G : Opens X := ⟨⋃ i, (B i : Set X), isOpen_iUnion fun i => (B i).2⟩
  obtain ⟨N, hN, hpre⟩ := proper_neighborhoods f hf K G
    (fun x hx => Set.mem_iUnion.mpr ⟨⟨x, hx⟩, hB ⟨x, hx⟩⟩)
  exact ⟨N ⊓ O, B, a, ⟨hN (Set.mem_singleton y), hy⟩, inf_le_right,
    fun _ hx => hpre hx.1, hBU, hdis⟩

/-- The cofinality step of Pardon A.4.8, with a prescribed refinement on the base. -/
theorem finiteFiber_partition_refinement [T2Space X] [LocallyCompactSpace X]
    [T2Space Y] [LocallyCompactSpace Y]
    (f : C(X, Y)) (hf : ∀ L : KSet Y, IsCompact (f ⁻¹' L.1))
    (hfin : ∀ y : Y, (f ⁻¹' {y}).Finite) (V₀ : OpenCechCover Y) (U : OpenCechCover X) :
    ∃ (V : OpenCechCover Y) (_ : CoverRefinement V₀ V) (W : OpenCechCover X)
      (r : CoverRefinement (V.comap f) W), IsFiniteCechPartition r ∧
        Nonempty (CoverRefinement U W) := by
  classical
  choose v hv using V₀.covers
  choose N B a hy hNV hpre hBU hdis using fun y =>
    local_fiber_partition f hf y (hfin y) (V₀.set (v y)) (hv y) U
  let V : OpenCechCover Y := ⟨Y, N, fun y => ⟨y, hy y⟩⟩
  let P (y : Y) : Opens X := (V.comap f).set y
  let S (i : Σ y : Y, (f ⁻¹' {y} : Set X)) : Opens X := P i.1 ⊓ B i.1 i.2
  have hmem (y : Y) (x : X) (hx : x ∈ P y) :
      ∃ i : (f ⁻¹' {y} : Set X), x ∈ S ⟨y, i⟩ := by
    obtain ⟨i, hi⟩ := Set.mem_iUnion.mp (hpre y hx)
    exact ⟨i, hx, hi⟩
  let W : OpenCechCover X := ⟨_, S, fun x => by
    obtain ⟨i, hi⟩ := hmem (f x) x (hy (f x))
    exact ⟨⟨f x, i⟩, hi⟩⟩
  let r : CoverRefinement (V.comap f) W := ⟨Sigma.fst, fun _ => inf_le_left⟩
  refine ⟨V, ⟨v, hNV⟩, W, r, ⟨?_, ?_, ?_⟩, ⟨⟨fun i => a i.1 i.2, ?_⟩⟩⟩
  · intro y
    letI := (hfin y).fintype
    have he : r.toFun ⁻¹' {y} = Set.range (fun i : (f ⁻¹' {y} : Set X) => (⟨y, i⟩ : W.ι)) := by
      ext i
      rcases i with ⟨z, i⟩
      constructor
      · intro h
        have e : z = y := h
        subst z
        exact ⟨i, rfl⟩
      · rintro ⟨j, e⟩
        exact (congrArg Sigma.fst e).symm
    rw [he]
    exact Set.finite_range _
  · rintro ⟨y, i⟩ ⟨z, j⟩ hij e
    change y = z at e
    subst z
    have h : i ≠ j := fun e => hij (congrArg (fun k : (f ⁻¹' {y} : Set X) => (⟨y, k⟩ : W.ι)) e)
    exact (hdis y h).mono (fun _ hx => hx.2) (fun _ hx => hx.2)
  · intro y x hx
    obtain ⟨i, hi⟩ := hmem y x hx
    exact ⟨⟨y, i⟩, rfl, hi⟩
  · exact fun i => inf_le_right.trans (hBU i.1 i.2)

end ImplicitAtlas.Full.XP.SheafImages
