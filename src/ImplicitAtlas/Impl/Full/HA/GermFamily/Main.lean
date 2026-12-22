import ImplicitAtlas.Impl.Full.HA.StalkKernel

/-! Pardon, Definitions A.1.2–3 and A.3.5(i).
The unit of sheafification on a sheaf is bijective on every open. -/

open CategoryTheory TopologicalSpace

namespace ImplicitAtlas.Full.HA.Impl.GermFamily

variable {R X : Type} [CommRing R] [TopologicalSpace X] {F : OpenModule R X}

/-- Use the sheaf condition on a specified union, including the empty cover. -/
private theorem glueOn (hF : OpenSheafCondition F)
    {U : Opens X} {I : Type} (V : I → Opens X) (h : ∀ i, V i ≤ U)
    (cover : (⨆ i, V i) = U) (a : ∀ i, F.obj (V i))
    (compat : ∀ i j, F.res _ (V i ⊓ V j) inf_le_left (a i) =
      F.res _ (V i ⊓ V j) inf_le_right (a j)) :
    ∃! b : F.obj U, ∀ i, F.res U (V i) (h i) b = a i := by
  subst U
  exact hF I V a compat

/-- Two sections with the same germs agree locally, hence globally. -/
private theorem germ_ext (hF : OpenSheafCondition F) {U : Opens X}
    {a b : F.obj U} (e : ∀ x : U, openGerm F U x.val x.property a =
      openGerm F U x.val x.property b) : a = b := by
  have localZero (x : U) :
      ∃ (V : Opens X) (_ : x.val ∈ V) (h : V ≤ U), F.res U V h (a - b) = 0 := by
    apply (StalkKernel.openGerm_eq_zero_iff F U x.val x.property (a - b)).mp
    exact (map_sub (openGerm F U x.val x.property).hom a b).trans (sub_eq_zero.mpr (e x))
  choose V hx h hv using localZero
  have cover : (⨆ x, V x) = U := by
    refine le_antisymm (iSup_le h) ?_
    intro y hy
    exact Opens.mem_iSup.mpr ⟨⟨y, hy⟩, hx ⟨y, hy⟩⟩
  have z := glueOn hF V h cover (fun _ => 0) (fun i j =>
    (map_zero (F.res _ (V i ⊓ V j) inf_le_left).hom).trans
      (map_zero (F.res _ (V i ⊓ V j) inf_le_right).hom).symm)
  exact sub_eq_zero.mp (z.unique hv (fun i => map_zero (F.res U (V i) (h i)).hom))

/-- Locally represented stalk families are exactly sections of a sheaf. -/
theorem germFamilyMap_bijective (hF : OpenSheafCondition F) (U : Opens X) :
    Function.Bijective (germFamilyMap F U) := by
  constructor
  · intro a b e
    exact germ_ext hF (fun x => congrFun (congrArg Subtype.val e) x)
  intro s
  choose W hx t ht using s.property
  let V := fun x : U => U ⊓ W x
  have h (x : U) : V x ≤ U := inf_le_left
  have mem (x : U) : x.val ∈ V x := ⟨x.property, hx x⟩
  have cover : (⨆ x, V x) = U := by
    refine le_antisymm (iSup_le h) ?_
    intro y hy
    exact Opens.mem_iSup.mpr ⟨⟨y, hy⟩, mem ⟨y, hy⟩⟩
  let a := fun x : U => F.res (W x) (V x) inf_le_right (t x)
  have rep (x : U) (y : X) (hy : y ∈ V x) :
      openGerm F (V x) y hy (a x) = s.val ⟨y, h x hy⟩ :=
    (openGerm_res F (show V x ≤ W x from inf_le_right) y hy (t x)).trans
      (ht x ⟨y, h x hy⟩ hy.2).symm
  have compat (i j : U) :
      F.res (V i) (V i ⊓ V j) inf_le_left (a i) =
      F.res (V j) (V i ⊓ V j) inf_le_right (a j) := by
    apply germ_ext hF
    intro y
    rw [openGerm_res F (show V i ⊓ V j ≤ V i from inf_le_left),
        openGerm_res F (show V i ⊓ V j ≤ V j from inf_le_right)]
    exact (rep i y.val y.property.1).trans (rep j y.val y.property.2).symm
  obtain ⟨b, hb, _⟩ := glueOn hF V h cover a compat
  refine ⟨b, Subtype.ext ?_⟩
  funext x
  change openGerm F U x.val x.property b = s.val x
  rw [← openGerm_res F (h x) x.val (mem x) b, hb x]
  exact rep x x.val (mem x)

end ImplicitAtlas.Full.HA.Impl.GermFamily
