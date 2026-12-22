import ImplicitAtlas.Specs.Full.HA.HomotopyDescent

noncomputable section
open CategoryTheory
namespace ImplicitAtlas.Full.HA

variable {R X : Type} [CommRing R] [TopologicalSpace X] (F : KComplex R X)

theorem resH_id (i : ℤ) (K : KSet X) :
    resH F i K K (Set.Subset.refl _) = 𝟙 _ := by
  rw [resH, F.res_id, HomologicalComplex.homologyMap_id]

theorem resH_comp (i : ℤ) (K L M : KSet X) (h : L.1 ⊆ K.1) (g : M.1 ⊆ L.1) :
    resH F i K L h ≫ resH F i L M g = resH F i K M (g.trans h) := by
  unfold resH
  rw [← HomologicalComplex.homologyMap_comp, F.res_comp]

theorem restrictK_pointValue (S : Set X) (x : S) :
    pointValue (restrictK F S) x = pointValue F x.val := by
  change F.obj (ambientK S ⟨{x}, isCompact_singleton⟩) =
    F.obj ⟨{x.val}, isCompact_singleton⟩
  apply congrArg F.obj
  apply Subtype.ext
  exact Set.image_singleton

theorem restrictK_weakLower (S : Set X) (h : weakLower F) :
    weakLower (restrictK F S) := by
  intro x
  obtain ⟨U, N, ho, hx, hv⟩ := h x.val
  refine ⟨Subtype.val ⁻¹' U, N, ho.preimage continuous_subtype_val, hx, ?_⟩
  intro K hK i hi
  exact hv (ambientK S K) (Set.image_subset_iff.mpr hK) i hi

/-- Only descent needs to be checked separately to restrict purity. -/
theorem restrictK_pure_of_homK (S : Set X) (h : pureK F)
    (hr : homK (restrictK F S)) : pureK (restrictK F S) := by
  refine ⟨hr, ?_, restrictK_weakLower F S h.2.2⟩
  intro x i hi
  exact Eq.mpr (congrArg (fun C : ComplexOf R => Subsingleton ↥(C.homology i))
    (restrictK_pointValue F S x)) (h.2.1 x.val i hi)

theorem strongLower_weakLower (h : strongLower F) : weakLower F := by
  intro x
  refine ⟨Set.univ, -1, isOpen_univ, Set.mem_univ x, ?_⟩
  exact fun K _ i hi => h K i (by omega)

/-- The H⁰ conclusion in A.5.3 follows from the other conclusion and A.2.12. -/
theorem sheafH_zero_of_lowest [T2Space X] [LocallyCompactSpace X]
    (hl : DescentStatement.lowest F 0) (hh : homK F) (hs : strongLower F) :
    sheafH F 0 :=
  hl hh fun K => hs K (0 - 1) (by decide)

end ImplicitAtlas.Full.HA
end
