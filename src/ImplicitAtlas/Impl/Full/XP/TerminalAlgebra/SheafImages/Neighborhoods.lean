import ImplicitAtlas.Specs.Full.HA.SheafOperations
import Mathlib.Topology.Separation.Hausdorff
import Mathlib.Topology.Compactness.LocallyCompact

/-!
# Neighbourhoods of intersections and of inverse images of compact sets

Pardon, *Implicit ∞-categories and the foundations of symplectic topology*,
Lemma A.1.7 (a neighbourhood of a finite intersection of compact sets contains an
intersection of neighbourhoods) and Lemma A.3.2 (for a proper map, neighbourhoods
pulled back from the target are cofinal among neighbourhoods of the inverse image
of a compact set). Both are left as exercises in the paper, each based on the fact
that a compact Hausdorff space is normal. We work directly in locally compact
Hausdorff spaces, following the structure indicated in the paper: for A.1.7 an
induction over the length of the finite family whose binary step separates the
compact complement `A \ U` from `B`, and for A.3.2 a compact neighbourhood of the
compact set in the target from which the compact image of the complement of `U`
is removed.
-/

open CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite
open ImplicitAtlas.Full.HA
open scoped Topology

namespace ImplicitAtlas.Full.XP.SheafImages

/-- Membership in an intersection over `Fin (n + 1)` splits off the first member. -/
theorem mem_iInter_fin_succ {X : Type} {n : ℕ} {s : Fin (n + 1) → Set X} {x : X} :
    x ∈ ⋂ i, s i ↔ x ∈ s 0 ∩ ⋂ i : Fin n, s i.succ := by
  simp only [Set.mem_iInter, Set.mem_inter_iff, Fin.forall_fin_succ]

/-! ### Lemma A.1.7: intersections of neighbourhoods of compact sets -/

section A17

variable {X : Type} [TopologicalSpace X] [T2Space X]

/-- The binary step of A.1.7. Given compact sets `A`, `B` and an open set `U`
containing `A ∩ B`, the compact set `A \ U` is disjoint from the compact set `B`.
Separating them by disjoint open sets `V ⊇ A \ U` and `W ⊇ B`, the open sets
`U ∪ V ⊇ A` and `W ⊇ B` have intersection contained in `U`. -/
theorem exists_open_neighborhoods_inter_subset {A B U : Set X} (hA : IsCompact A)
    (hB : IsCompact B) (hU : IsOpen U) (h : A ∩ B ⊆ U) :
    ∃ V W : Set X, IsOpen V ∧ IsOpen W ∧ A ⊆ V ∧ B ⊆ W ∧ V ∩ W ⊆ U := by
  have hC : IsCompact (A \ U) := hA.diff hU
  have hCB : Disjoint (A \ U) B := by
    rw [Set.disjoint_iff_inter_eq_empty]
    ext x
    constructor
    · intro hx
      obtain ⟨⟨hxA, hxU⟩, hxB⟩ := hx
      exact hxU (h ⟨hxA, hxB⟩)
    · intro hx
      exact hx.elim
  obtain ⟨V, W, hVo, hWo, hCV, hBW, hVW⟩ := SeparatedNhds.of_isCompact_isCompact hC hB hCB
  refine ⟨U ∪ V, W, hU.union hVo, hWo, ?_, hBW, ?_⟩
  · intro x hxA
    by_cases hxU : x ∈ U
    · exact Set.mem_union_left _ hxU
    · exact Set.mem_union_right _ (hCV ⟨hxA, hxU⟩)
  · intro x hx
    rcases (Set.mem_union x U V).mp hx.1 with hxU | hxV
    · exact hxU
    · exact (Set.disjoint_left.mp hVW hxV hx.2).elim

/-- Splitting off the first member of a finite intersection, as an equality of
sets. -/
theorem iInter_fin_succ_eq {X : Type} {n : ℕ} (s : Fin (n + 1) → Set X) :
    (⋂ i, s i) = s 0 ∩ ⋂ i : Fin n, s i.succ :=
  Set.ext fun x => mem_iInter_fin_succ (x := x)

/-- Auxiliary induction underlying Lemma A.1.7: for a nonempty finite family of
compact sets, the intersection is compact and a neighbourhood of the intersection
contains an intersection of neighbourhoods. The induction is on the number of
compact sets, as in the paper, with `exists_open_neighborhoods_inter_subset` as
the binary step; compactness of the partial intersection is what the binary step
needs, and it is available in a Hausdorff space. -/
theorem intersection_neighborhoods_aux (X : Type) [TopologicalSpace X] [T2Space X]
    [LocallyCompactSpace X] : ∀ (n : ℕ) (K : Fin (n + 1) → KSet X),
      IsCompact (⋂ i, (K i).1) ∧ ∀ U : Opens X, (⋂ i, (K i).1) ⊆ U.1 →
        ∃ V : Fin (n + 1) → Opens X, (∀ i, (K i).1 ⊆ (V i).1) ∧ (⋂ i, (V i).1) ⊆ U.1 := by
  intro n
  induction n with
  | zero =>
    intro K
    refine ⟨?_, ?_⟩
    · rw [iInter_fin_succ_eq]
      exact (K 0).2.inter_right (isClosed_iInter fun i => (K i.succ).2.isClosed)
    · intro U h
      rw [iInter_fin_succ_eq] at h
      refine ⟨Fin.cons U Fin.elim0, fun i => ?_, ?_⟩
      · refine Fin.cases (fun x hx => h ⟨hx, Set.mem_iInter.2 fun j => isEmptyElim j⟩) ?_ i
        intro j
        exact isEmptyElim j
      · intro x hx
        have hx' := (mem_iInter_fin_succ
          (s := fun i => ((Fin.cons (α := fun _ => Opens X) U Fin.elim0) i).1) (x := x)).mp hx
        exact hx'.1
  | succ n ih =>
    intro K
    have hE : (⋂ i, (K i).1) = (⋂ i : Fin (n + 1), (K i.succ).1) ∩ (K 0).1 := by
      ext x
      simp only [mem_iInter_fin_succ (s := fun i => (K i).1), Set.mem_inter_iff, and_comm]
    have hA := (ih fun i => K i.succ).1
    refine ⟨?_, ?_⟩
    · rw [hE]
      exact hA.inter (K 0).2
    · intro U h
      rw [hE] at h
      obtain ⟨V, W, hVo, hWo, hAV, hBW, hVW⟩ :=
        exists_open_neighborhoods_inter_subset hA (K 0).2 U.2 h
      obtain ⟨V', hK'V', hi'⟩ := (ih fun i => K i.succ).2 ⟨V, hVo⟩ hAV
      refine ⟨Fin.cons ⟨W, hWo⟩ V', ?_, ?_⟩
      · intro i
        refine Fin.cases hBW (fun j => hK'V' j) i
      · intro x hx
        have hx' := (mem_iInter_fin_succ
          (s := fun i => ((Fin.cons (α := fun _ => Opens X) ⟨W, hWo⟩ V') i).1) (x := x)).mp hx
        have hx1 : x ∈ V := hi' hx'.2
        exact hVW ⟨hx1, hx'.1⟩

/-- Lemma A.1.7. A neighbourhood of an intersection of finitely many compact sets
contains an intersection of neighbourhoods of the compact sets, including for the
empty family: an open set containing the whole space is a neighbourhood of the
empty intersection. The nonempty families are covered by `intersection_neighborhoods_aux`. -/
theorem intersection_neighborhoods (X : Type) [TopologicalSpace X] [T2Space X]
    [LocallyCompactSpace X] : IntersectionNeighborhoodStatement X := by
  intro n
  cases n with
  | zero =>
    intro K U h
    exact ⟨Fin.elim0, fun i => isEmptyElim i, by simpa using h⟩
  | succ n =>
    intro K U h
    exact (intersection_neighborhoods_aux X n K).2 U h

end A17

/-! ### Lemma A.3.2: neighbourhoods of inverse images of compact sets -/

section A32

variable {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y] [T2Space Y]
  [LocallyCompactSpace Y]

/-- Lemma A.3.2. Let `f : X → Y` be a map with compact inverse images of compact sets
and let `Y` be locally compact Hausdorff. For a compact set `K ⊆ Y` and an open set
`U ⊆ X` containing `f ⁻¹' K` there is an open neighbourhood `V` of `K` in `Y` with
`f ⁻¹' V ⊆ U`. Following the paper, choose a compact neighbourhood `L` of `K`; the
set `f ⁻¹' L \ U` is compact, its image is closed in `Y` and misses `K`, and
`V` is the interior of `L` with that image removed. -/
theorem proper_neighborhoods (f : C(X, Y)) (hf : ∀ L : KSet Y, IsCompact (f ⁻¹' L.1)) :
    ProperNeighborhoodStatement (f := f) (hf := hf) := by
  intro K U h
  obtain ⟨O, hOo, hKO, hOc⟩ := exists_isOpen_superset_and_isCompact_closure K.2
  have hLc : IsCompact (closure O) := hOc
  have hKL : K.1 ⊆ interior (closure O) :=
    hKO.trans (interior_maximal subset_closure hOo)
  have hDc : IsCompact (f ⁻¹' closure O \ U.1) := (hf ⟨closure O, hLc⟩).diff U.2
  have hIm : IsClosed (f '' (f ⁻¹' closure O \ U.1)) := (hDc.image f.continuous).isClosed
  refine ⟨⟨interior (closure O) \ f '' (f ⁻¹' closure O \ U.1),
    isOpen_interior.sdiff hIm⟩, ?_, ?_⟩
  · intro y hy
    refine ⟨hKL hy, ?_⟩
    rintro ⟨x, hx, rfl⟩
    exact hx.2 (h hy)
  · intro x hx
    have hx' : f x ∈ interior (closure O) \ f '' (f ⁻¹' closure O \ U.1) := hx
    by_contra hxU
    have hfx : f x ∈ closure O := interior_subset hx'.1
    have hxD : x ∈ f ⁻¹' closure O \ U.1 := ⟨hfx, hxU⟩
    exact hx'.2 (Set.mem_image_of_mem f hxD)

end A32

end ImplicitAtlas.Full.XP.SheafImages
