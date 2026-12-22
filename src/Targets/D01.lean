import ImplicitAtlas.Specs.ChartData

open scoped BigOperators
noncomputable section
namespace ImplicitAtlas

variable {ι : Type}


variable (T : ChartData ι) (P : Footprints T)

theorem verify_d01_haus (I : Finset ι) : T2Space (T.space I) := T.haus I
theorem verify_d01_open (I J : Finset ι) (h : I ⊆ J) :
    IsOpen (T.footprint I J) := T.isOpen_footprint I J h

theorem verify_d01_zero (I J : Finset ι) (y : T.space J) :
    y ∈ extraZero T I J ↔ ∀ a : ↥J, a.val ∉ I → T.coord J a y = 0 := Iff.rfl

theorem verify_d01_graph (I J : Finset ι) (y : T.space J) (x : T.space I) :
    Foot T P I J y x ↔
    ∃ (h : I ⊆ J) (z : y ∈ extraZero T I J),
      ((P.psi I J h : ↥(extraZero T I J) ≃ₜ ↥(T.footprint I J)) ⟨y,z⟩).val = x := Iff.rfl

variable [DecidableEq ι]

theorem verify_d01_compat : Compatible T P ↔
  (∀ I (x y : T.space I), Foot T P I I y x ↔ x = y) ∧
  (∀ I J K : Finset ι, I ⊆ J → J ⊆ K → ∀ z x,
    Foot T P I K z x ↔ ∃ y, Foot T P J K z y ∧ Foot T P I J y x) ∧
  (∀ (I J : Finset ι) (h : I ⊆ J) y x, Foot T P I J y x → ∀ a : ↥I,
    T.coord I a x = T.coord J ⟨a.val,h a.property⟩ y) ∧
  (∀ I, T.footprint I I = Set.univ) ∧
  (∀ I J K : Finset ι, I ⊆ J → I ⊆ K →
    T.footprint I J ∩ T.footprint I K = T.footprint I (J ∪ K)) ∧
  (∀ I J K : Finset ι, J ⊆ K → ∀ y x, Foot T P I J y x →
    (x ∈ T.footprint I K ↔ y ∈ T.footprint J K)) := Iff.rfl

theorem verify_d01_local (d : ℤ) (I J : Finset ι) (y : T.space J) :
    ProjectionAt T d I J y ↔
  ∃ (m : ℕ), (m : ℤ) = d + (∑ a ∈ I, (T.dim a : ℤ)) ∧
    ∃ e : PartialHomeomorph (T.space J) (VFC.Rn m × Obs T.dim (J \ I)),
      y ∈ e.source ∧ ∀ z ∈ e.source, ∀ a : ↥(J \ I),
        (e z).2 a = T.coord J ⟨a.val, (Finset.mem_sdiff.mp a.property).1⟩ z := Iff.rfl

theorem verify_d01_atlas (d : ℤ) : IsAtlas T P d ↔
  Compatible T P ∧
  (∀ I, IsOpen (T.reg I)) ∧
  (∀ I J y x, Foot T P I J y x → x ∈ T.reg I →
    y ∈ T.reg J ∧ ProjectionAt T d I J y) ∧
  (∀ x : T.space ∅, ∃ (I : Finset ι) (y : T.space I), y ∈ T.reg I ∧ Foot T P ∅ I y x) := Iff.rfl


variable {X : Type} [TopologicalSpace X] [CompactSpace X] [T2Space X]

theorem verify_d01_data (d : ℤ) (A : Atlas X ι d) :
    IsAtlas A.charts A.transitions d ∧
    ∀ x : X, (A.base : X ≃ₜ A.charts.space ∅).symm (A.base x) = x :=
  ⟨A.valid, A.base.symm_apply_apply⟩

end ImplicitAtlas
end
