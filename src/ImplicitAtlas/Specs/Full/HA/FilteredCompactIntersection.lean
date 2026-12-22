import ImplicitAtlas.Specs.Full.HA.ModulePresheaves

/-!
# Filtered intersections of compact sets

Pardon A.1.8–A.1.10. A filtered family of compact sets (A.1.8) has a compact
intersection. Restriction to the intersection induces a canonical comparison
from the colimit of sections over the family (A.1.9, computed on the opposite
order) to sections over the intersection (A.1.10). Whether the comparison is an
isomorphism under the sheaf condition is the parent card's statement; here the
map is constructed and its value on every colimit structure map is proved.
-/

open CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite

noncomputable section

namespace ImplicitAtlas.Full.HA

variable {R X : Type} [CommRing R] [TopologicalSpace X]

/-- A.1.8. A nonempty family of compact sets in which any two members have a
common smaller member. No chain condition is imposed and members need not be
nonempty. -/
structure FilteredCompacts (X : Type) [TopologicalSpace X] where
  /-- The family, as a set of compact subsets. -/
  family : Set (KSet X)
  /-- The family is nonempty, so that the full intersection is compact. -/
  nonempty : family.Nonempty
  /-- Any two members have a common smaller member. -/
  directed : ∀ K ∈ family, ∀ L ∈ family, ∃ M ∈ family, M ≤ K ∧ M ≤ L

/-- Members of a filtered family, as a subtype of `KSet X`. -/
abbrev FilteredCompacts.members (A : FilteredCompacts X) := {K : KSet X // K ∈ A.family}

/-- The members of a filtered family, ordered by inclusion, form an ordered
subtype of `KSet X`. -/
def FilteredCompacts.inclusion (A : FilteredCompacts X) : A.members →o KSet X :=
  ⟨Subtype.val, fun _ _ h => h⟩

/-- A.1.8. The full intersection of a filtered family of compact sets is
compact: it is a closed subset of any member, since compact sets are closed in
a Hausdorff space. -/
def meetCompact [T2Space X] (A : FilteredCompacts X) : KSet X where
  val := ⋂ (K : A.members), (K : KSet X).1
  property := by
    obtain ⟨K₀, hK₀⟩ := A.nonempty
    refine IsCompact.of_isClosed_subset K₀.2 (isClosed_iInter fun K => IsCompact.isClosed
      (K : KSet X).2) (fun x hx => ?_)
    exact Set.mem_iInter.1 hx ⟨K₀, hK₀⟩

/-- The underlying set of the full intersection: the intersection of all
members. -/
theorem meetCompact_val [T2Space X] (A : FilteredCompacts X) :
    (meetCompact A).1 = ⋂ (K : A.members), (K : KSet X).1 := rfl

/-- Membership in the full intersection: a point lies in it iff it lies in
every member of the family. -/
theorem mem_meetCompact [T2Space X] (A : FilteredCompacts X) {x : X} :
    x ∈ (meetCompact A).1 ↔ ∀ K ∈ A.family, x ∈ K.1 := by
  rw [meetCompact_val]
  constructor
  · intro hx K hK
    exact Set.mem_iInter.1 hx ⟨K, hK⟩
  · intro hx
    exact Set.mem_iInter.2 fun K => hx K.1 K.2

/-- A.1.8. The full intersection is contained in every member. -/
theorem meetCompact_le [T2Space X] (A : FilteredCompacts X) (K : A.members) :
    meetCompact A ≤ (K : KSet X) := Set.iInter_subset _ K

/-- A.1.8. The full intersection is contained in every member of the family. -/
theorem meetCompact_le_of_mem [T2Space X] (A : FilteredCompacts X) {K : KSet X}
    (hK : K ∈ A.family) : meetCompact A ≤ K := meetCompact_le A ⟨K, hK⟩

/-- A.1.9. The restriction diagram of a compact module over the members of a
filtered family, taken on the opposite order. -/
def filteredDiagram (G : CompactModule R X) (A : FilteredCompacts X) :
    (A.members)ᵒᵖ ⥤ ModuleCat.{0} R :=
  (G.along A.inclusion).diagram

/-- A.1.9. Sections over a filtered family: the colimit of the restriction
diagram over the family. -/
def filteredSections (G : CompactModule R X) (A : FilteredCompacts X) : ModuleCat.{0} R :=
  colimit (filteredDiagram G A)

/-- A.1.10. The cocone over the restriction diagram given by restriction to the
full intersection. -/
def filteredCocone [T2Space X] (G : CompactModule R X) (A : FilteredCompacts X) :
    Cocone (filteredDiagram G A) where
  pt := G.obj (meetCompact A)
  ι :=
    { app := fun K => G.res K.unop (meetCompact A) (meetCompact_le A K.unop)
      naturality := by
        intro K L f
        exact G.res_comp K.unop L.unop (meetCompact A) (leOfHom f.unop)
          (meetCompact_le A L.unop) }

/-- A.1.10. The canonical comparison: restriction to the full intersection
induces a map from sections over the family to sections over the intersection. -/
def filteredComparison [T2Space X] (G : CompactModule R X) (A : FilteredCompacts X) :
    filteredSections G A ⟶ G.obj (meetCompact A) :=
  colimit.desc (filteredDiagram G A) (filteredCocone G A)

/-- A.1.10. The comparison map on the structure maps of the colimit: composed
with the structure map at a member `K`, it is the restriction from `K` to the
full intersection. -/
theorem filteredComparison_ι [T2Space X] (G : CompactModule R X) (A : FilteredCompacts X)
    (K : A.members) :
    colimit.ι (filteredDiagram G A) (op K) ≫ filteredComparison G A =
      G.res K (meetCompact A) (meetCompact_le A K) :=
  colimit.ι_desc (filteredCocone G A) (op K)

/-- A.1.10. The comparison map evaluated on a section coming from a member. -/
theorem filteredComparison_ι_apply [T2Space X] (G : CompactModule R X) (A : FilteredCompacts X)
    (K : A.members) (s : G.obj K) :
    filteredComparison G A (colimit.ι (filteredDiagram G A) (op K) s) =
      G.res K (meetCompact A) (meetCompact_le A K) s := by
  simpa using congrArg (fun f : (filteredDiagram G A).obj (op K) ⟶ G.obj (meetCompact A) => f s)
    (filteredComparison_ι G A K)

end ImplicitAtlas.Full.HA

end
