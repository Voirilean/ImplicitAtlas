import ImplicitAtlas.Impl.Full.FA.FModuleDiagram.Arrows

/-! # Pardon, Definition 7.1.7 and the boundary map (7.1.7)

A stratum is sent to the ordered tensor product on the left of (7.1.6).
Coarsenings act by consecutive block maps. We remove the top only when the
triple belongs to the support and request only the colimit of this restriction.
-/

noncomputable section
namespace ImplicitAtlas.Full.FA.FModule
open CategoryTheory MonoidalCategory Limits
universe v u
variable {Z : SemiBase} {P : Generators Z} {C : Type u} [Category.{v} C] [MonoidalCategory C]
  {W : FModule C P} {t : FlowTriple P}

namespace Strata
variable {s s' s'' : Strata W t}

/-- The left side of (7.1.6). -/
def obj (s : Strata W t) : C := W.tensorFactors s.1

/-- The unique coarsening specifies the consecutive block decomposition. -/
def map (h : s ≤ s') : s.obj ⟶ s'.obj :=
  W.blockArrow (Classical.choice ((le_iff W s s').mp h))

theorem map_eq (h : s ≤ s') (c : FlowFactors.Coarsens s.1 s'.1) :
    map h = W.blockArrow c :=
  congrArg W.blockArrow ((Classical.choice ((le_iff W s s').mp h)).witness_unique c)

theorem map_id (s : Strata W t) : map (le_refl s) = 𝟙 s.obj :=
  (map_eq _ (FlowFactors.Coarsens.refl s.1)).trans (W.blockArrow_id s.1)

theorem map_elem (c : FlowFactors.Coarsens s.1 s'.1) (hc : c.IsProd ∨ c.IsFace)
    (h : s ≤ s') : map h = W.elemStep c hc :=
  (map_eq h c).trans (W.blockArrow_elem c hc)

theorem map_compose (h : s ≤ s') : map h ≫ W.compose s'.1 = W.compose s.1 :=
  (W.blockArrow_laws (Classical.choice ((le_iff W s s').mp h))).1

theorem map_comp (h : s ≤ s') (h' : s' ≤ s'') :
    map h ≫ map h' = map (h.trans h') := by
  obtain ⟨c⟩ := (le_iff W s s').mp h
  obtain ⟨d⟩ := (le_iff W s' s'').mp h'
  rw [map_eq h c, map_eq h' d, map_eq _ (c.trans d)]
  exact (W.blockArrow_laws c).2 d

/-- The induced subposet of non-top strata. -/
abbrev Boundary (W : FModule C P) (t : FlowTriple P) (h : W.Supp t) :=
  {s : Strata W t // s ≠ Strata.top W t h}

end Strata

variable (W : FModule C P) (t : FlowTriple P)

/-- The diagram indexed by all strata of a triple. -/
def strataDiagram : Strata W t ⥤ C where
  obj s := s.obj
  map f := Strata.map (leOfHom f)
  map_id s := Strata.map_id s
  map_comp f g := (Strata.map_comp (leOfHom f) (leOfHom g)).symm

theorem strataDiagram_obj (s : Strata W t) :
    (W.strataDiagram t).obj s = s.obj := rfl

theorem strataDiagram_map {s s' : Strata W t} (f : s ⟶ s') :
    (W.strataDiagram t).map f = Strata.map (leOfHom f) := rfl

variable (h : W.Supp t)

/-- Restrict the stratum diagram along the order embedding of the boundary. -/
def boundaryDiagram : Strata.Boundary W t h ⥤ C where
  obj s := s.val.obj
  map {s s'} f := Strata.map (show s.val ≤ s'.val from leOfHom f)
  map_id s := Strata.map_id s.val
  map_comp {s s' s''} f g :=
    (Strata.map_comp (show s.val ≤ s'.val from leOfHom f)
      (show s'.val ≤ s''.val from leOfHom g)).symm

/-- Cocone of all the composites (7.1.6) on the boundary. -/
def boundaryCocone : Cocone (W.boundaryDiagram t h) where
  pt := W.obj t
  ι :=
    { app := fun s => W.compose s.val.1
      naturality := by
        intro s s' f
        exact (Strata.map_compose (show s.val ≤ s'.val from leOfHom f)).trans
          (Category.comp_id _).symm }

theorem boundaryCocone_ι (s : Strata.Boundary W t h) :
    (W.boundaryCocone t h).ι.app s = W.compose s.val.1 := rfl

variable [HasColimit (W.boundaryDiagram t h)]

/-- Pardon (7.1.7). No monomorphism assumption on the structure maps. -/
def boundaryMap : colimit (W.boundaryDiagram t h) ⟶ W.obj t :=
  colimit.desc _ (W.boundaryCocone t h)

@[reassoc (attr := simp)]
theorem ι_boundaryMap (s : Strata.Boundary W t h) :
    colimit.ι (W.boundaryDiagram t h) s ≫ W.boundaryMap t h = W.compose s.val.1 :=
  colimit.ι_desc (W.boundaryCocone t h) s

theorem boundaryMap_unique (f : colimit (W.boundaryDiagram t h) ⟶ W.obj t)
    (hf : ∀ s, colimit.ι (W.boundaryDiagram t h) s ≫ f = W.compose s.val.1) :
    f = W.boundaryMap t h := by
  apply colimit.hom_ext
  intro s
  exact (hf s).trans (W.ι_boundaryMap t h s).symm

end ImplicitAtlas.Full.FA.FModule
end
