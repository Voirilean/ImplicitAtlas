import VirtualFundamentalClass.Specs.BundleOrientation

/-!
# Topological implicit atlases

Pardon, Definition 3.1.1, with trivial covering groups and no boundary.
Only the subsets indexing charts need to be finite. Use a finite index type
when a construction requires the entire atlas to be finite.
-/

open scoped BigOperators

noncomputable section
namespace ImplicitAtlas

variable {ι : Type}

/-- Finite direct sum of the real obstruction spaces, in product coordinates. -/
abbrev Obs (k : ι → ℕ) (I : Finset ι) := (a : ↥I) → VFC.Rn (k a.val)

/-- Thickenings, Kuranishi coordinates, footprint opens and regular loci.
The value of the footprint outside inclusions is unused. -/
structure ChartData (ι : Type) where
  dim : ι → ℕ
  space : Finset ι → TopCat.{0}
  haus (I : Finset ι) : T2Space (space I)
  coord (I : Finset ι) (a : ↥I) : space I → VFC.Rn (dim a.val)
  continuous_coord (I : Finset ι) (a : ↥I) : Continuous (coord I a)
  footprint (I J : Finset ι) : Set (space I)
  isOpen_footprint (I J : Finset ι) (h : I ⊆ J) : IsOpen (footprint I J)
  reg (I : Finset ι) : Set (space I)

variable (T : ChartData ι)

/-- Vanishing of precisely the added coordinates is required. -/
def extraZero (I J : Finset ι) : Set (T.space J) :=
  {y | ∀ a : ↥J, a.val ∉ I → T.coord J a y = 0}

/-- For trivial groups, (v) equips each footprint map itself with an inverse. -/
structure Footprints (T : ChartData ι) where
  psi (I J : Finset ι) (h : I ⊆ J) : ↥(extraZero T I J) ≃ₜ ↥(T.footprint I J)

variable (P : Footprints T)

/-- Graph of the transition from the larger thickening to the smaller one. -/
def Foot (I J : Finset ι) (y : T.space J) (x : T.space I) : Prop :=
  ∃ (h : I ⊆ J) (z : y ∈ extraZero T I J), (P.psi I J h ⟨y, z⟩).val = x

variable [DecidableEq ι]

/-- Conditions (i)–(iv), with composition expressed as composition of graphs. -/
def Compatible : Prop :=
  (∀ I (x y : T.space I), Foot T P I I y x ↔ x = y) ∧
  (∀ I J K : Finset ι, I ⊆ J → J ⊆ K → ∀ z x,
    Foot T P I K z x ↔ ∃ y, Foot T P J K z y ∧ Foot T P I J y x) ∧
  (∀ (I J : Finset ι) (h : I ⊆ J) y x, Foot T P I J y x → ∀ a : ↥I,
    T.coord I a x = T.coord J ⟨a.val, h a.property⟩ y) ∧
  (∀ I, T.footprint I I = Set.univ) ∧
  (∀ I J K : Finset ι, I ⊆ J → I ⊆ K →
    T.footprint I J ∩ T.footprint I K = T.footprint I (J ∪ K)) ∧
  (∀ I J K : Finset ι, J ⊆ K → ∀ y x, Foot T P I J y x →
    (x ∈ T.footprint I K ↔ y ∈ T.footprint J K))

/-- Local model (ix). The integer equality excludes negative model dimensions. -/
def ProjectionAt (d : ℤ) (I J : Finset ι) (y : T.space J) : Prop :=
  ∃ (m : ℕ), (m : ℤ) = d + (∑ a ∈ I, (T.dim a : ℤ)) ∧
    ∃ e : PartialHomeomorph (T.space J) (VFC.Rn m × Obs T.dim (J \ I)),
      y ∈ e.source ∧ ∀ z ∈ e.source, ∀ a : ↥(J \ I),
        (e z).2 a = T.coord J ⟨a.val, (Finset.mem_sdiff.mp a.property).1⟩ z

/-- Transversality (vi)–(x) in addition to compatibility. Freeness (vii)
is automatic. Only lifts of regular points require the local model. -/
def IsAtlas (d : ℤ) : Prop :=
  Compatible T P ∧
  (∀ I, IsOpen (T.reg I)) ∧
  (∀ I J y x, Foot T P I J y x → x ∈ T.reg I →
    y ∈ T.reg J ∧ ProjectionAt T d I J y) ∧
  (∀ x : T.space ∅, ∃ (I : Finset ι) (y : T.space I), y ∈ T.reg I ∧ Foot T P ∅ I y x)

/-- A topological implicit atlas with a specified identification of its base. -/
structure Atlas (X : Type) [TopologicalSpace X] [CompactSpace X] [T2Space X]
    (ι : Type) [DecidableEq ι] (d : ℤ) where
  charts : ChartData ι
  transitions : Footprints charts
  base : X ≃ₜ charts.space ∅
  valid : IsAtlas charts transitions d

end ImplicitAtlas
end
