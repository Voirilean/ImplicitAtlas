import Mathlib
import ImplicitAtlas.Specs.Full.HA.ModulePresheaves
import ImplicitAtlas.Specs.Full.HA.Sheafification

/-!
# Stalk kernel lemma (Pardon A.1.2)

A germ over `V` vanishes iff the section vanishes on some neighbourhood of the point
contained in `V`.  The stalk is the colimit of the sections over the neighbourhoods of
the point; for the nontrivial direction we describe that colimit as `Module.DirectLimit`
of the directed system of neighbourhoods (ordered by reverse inclusion) and use
`Module.DirectLimit.of.zero_exact`.
-/

open CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite

noncomputable section

namespace ImplicitAtlas.Full.HA.Impl.StalkKernel

variable {R : Type} [CommRing R] {X : Type} [TopologicalSpace X] (F : OpenModule R X)

/-- Neighbourhoods of `y`, as a subtype of `Opens X`. -/
def Nbhds (y : X) : Type := {U : Opens X // y ∈ U.1}

/-- Neighbourhoods ordered by reverse inclusion. -/
@[reducible] instance (y : X) : Preorder (Nbhds y) :=
  { le U W := W.1 ≤ U.1
    lt U W := W.1 < U.1
    le_refl U := @le_rfl (Opens X) _ U.1
    le_trans U W T hUW hWT := @le_trans (Opens X) _ _ _ _ hWT hUW
    lt_iff_le_not_le U W := by
      show W.1 < U.1 ↔ W.1 ≤ U.1 ∧ ¬ U.1 ≤ W.1
      exact lt_iff_le_not_le }

instance (y : X) : DecidableEq (Nbhds y) := Classical.decEq (Nbhds y)

/-- Any two neighbourhoods are dominated by their intersection. -/
instance (y : X) : IsDirected (Nbhds y) (· ≤ ·) where
  directed U V := by
    refine ⟨⟨U.1 ⊓ V.1, Opens.mem_inf.mpr ⟨U.2, V.2⟩⟩, ?_, ?_⟩
    · show U.1 ⊓ V.1 ≤ U.1
      exact inf_le_left
    · show U.1 ⊓ V.1 ≤ V.1
      exact inf_le_right

/-- The diagram of sections over the neighbourhoods of `y`, as modules. -/
abbrev nbhdDiagram (y : X) : Nbhds y → Type := fun U => F.obj U.1

/-- Restriction along reverse inclusion of neighbourhoods, as a linear map. -/
def nbhdRes (y : X) (U V : Nbhds y) (h : U ≤ V) : nbhdDiagram F y U →ₗ[R] nbhdDiagram F y V :=
  (F.res U.1 V.1 h).hom

instance (y : X) : DirectedSystem (nbhdDiagram F y) (fun U V h => ⇑(nbhdRes F y U V h)) where
  map_self := by
    intro i x
    show (F.res i.1 i.1 le_rfl) x = x
    rw [show F.res i.1 i.1 le_rfl = 𝟙 (F.obj i.1) from F.res_id i.1, ModuleCat.id_apply]
  map_map := by
    intro i j k hij hjk x
    have h := congrArg (fun g : F.obj k.1 ⟶ F.obj i.1 => g.hom x) (F.res_comp k.1 j.1 i.1 hij hjk)
    simp only [ModuleCat.comp_apply] at h
    exact h

/-- A neighbourhood of `y` (as indexing `openAroundDiagram`) as an element of `Nbhds y`. -/
def toNbhds (y : X) (U : OpenAround ({y} : Set X)) : Nbhds y := ⟨U.1, U.2 (Set.mem_singleton y)⟩

/-- The cocone of the neighbourhood diagram with vertex the direct limit of its sections. -/
def nbhdCocone (y : X) : Cocone (openAroundDiagram F {y}) where
  pt := ModuleCat.of R (Module.DirectLimit (nbhdDiagram F y) (nbhdRes F y))
  ι :=
    { app := fun U => ModuleCat.ofHom
        (Module.DirectLimit.of R (Nbhds y) (nbhdDiagram F y) (nbhdRes F y) (toNbhds y (unop U)))
      naturality := by
        intro ⟨U, hU⟩ ⟨W, hW⟩ f
        have hle : W ≤ U := leOfHom (unop f)
        apply ModuleCat.hom_ext
        apply LinearMap.ext
        intro x
        show Module.DirectLimit.of R (Nbhds y) (nbhdDiagram F y) (nbhdRes F y) (toNbhds y ⟨W, hW⟩)
            ((F.res U W hle).hom x) =
          Module.DirectLimit.of R (Nbhds y) (nbhdDiagram F y) (nbhdRes F y) (toNbhds y ⟨U, hU⟩) x
        exact Module.DirectLimit.of_f (R := R) (G := nbhdDiagram F y)
          (f := nbhdRes F y)
          (i := toNbhds y ⟨U, hU⟩) (j := toNbhds y ⟨W, hW⟩) (hij := hle) (x := x) }

theorem openGerm_eq_zero_iff (V : Opens X) (y : X) (hy : y ∈ V) (a : F.obj V) :
    openGerm F V y hy a = 0 ↔ ∃ (W : Opens X) (hyW : y ∈ W) (hW : W ≤ V), F.res V W hW a = 0 := by
  constructor
  · intro hzero
    have h' : colimit.ι (openAroundDiagram F {y}) (op ⟨V, Set.singleton_subset_iff.mpr hy⟩) a = 0 :=
      hzero
    have h1 : ((colimit.ι (openAroundDiagram F {y}) (op ⟨V, Set.singleton_subset_iff.mpr hy⟩)) ≫
        colimit.desc (openAroundDiagram F {y}) (nbhdCocone F y)) a = 0 := by
      rw [ModuleCat.comp_apply, h']
      exact map_zero (colimit.desc (openAroundDiagram F {y}) (nbhdCocone F y)).hom
    rw [colimit.ι_desc] at h1
    have h2 : Module.DirectLimit.of R (Nbhds y) (nbhdDiagram F y) (nbhdRes F y)
        (toNbhds y ⟨V, Set.singleton_subset_iff.mpr hy⟩) a = 0 := h1
    obtain ⟨j, hij, hz⟩ := Module.DirectLimit.of.zero_exact h2
    exact ⟨j.1, j.2, hij, hz⟩
  · rintro ⟨W, hyW, hWV, hz⟩
    have h0 : openGerm F V y hy a = openGerm F W y hyW (F.res V W hWV a) :=
      (openGerm_res F hWV y hyW a).symm
    rw [h0, hz]
    exact map_zero (openGerm F W y hyW).hom

end ImplicitAtlas.Full.HA.Impl.StalkKernel
