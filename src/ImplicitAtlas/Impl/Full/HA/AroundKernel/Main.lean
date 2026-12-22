import Mathlib
import ImplicitAtlas.Specs.Full.HA.ModulePresheaves

/-!
# Neighbourhood-filter colimit calculus for arbitrary subsets (VO02DOP-B)

Generalises `Impl.Full.HA.StalkKernel` from points `y : X` to arbitrary subsets `S : Set X`:
every element of `aroundSections F S = colimit (openAroundDiagram F S)` is represented by a
section over some open neighbourhood of `S`, and such a representative vanishes in the
colimit iff it vanishes on a smaller neighbourhood of `S` contained in it.
-/

open CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite
open ImplicitAtlas.Full.HA

noncomputable section

namespace ImplicitAtlas.Full.HA.Impl.AroundKernel

variable {R : Type} [CommRing R] {X : Type} [TopologicalSpace X] (F : OpenModule R X)

/-- Open neighbourhoods of `S`, as a subtype of `Opens X`. -/
def Nbhds (S : Set X) : Type := {U : Opens X // S ⊆ U.1}

/-- Open neighbourhoods of `S` ordered by reverse inclusion. -/
@[reducible] instance (S : Set X) : Preorder (Nbhds S) :=
  { le U W := W.1 ≤ U.1
    lt U W := W.1 < U.1
    le_refl U := @le_rfl (Opens X) _ U.1
    le_trans U W T hUW hWT := @le_trans (Opens X) _ _ _ _ hWT hUW
    lt_iff_le_not_le U W := by
      show W.1 < U.1 ↔ W.1 ≤ U.1 ∧ ¬ U.1 ≤ W.1
      exact lt_iff_le_not_le }

instance (S : Set X) : DecidableEq (Nbhds S) := Classical.decEq (Nbhds S)

/-- The whole space is an open neighbourhood of `S`. -/
instance (S : Set X) : Nonempty (Nbhds S) := ⟨⟨⟨Set.univ, isOpen_univ⟩, Set.subset_univ S⟩⟩

/-- Any two open neighbourhoods of `S` are dominated by their intersection. -/
instance (S : Set X) : IsDirected (Nbhds S) (· ≤ ·) where
  directed U V := by
    refine ⟨⟨U.1 ⊓ V.1, Set.subset_inter U.2 V.2⟩, ?_, ?_⟩
    · show U.1 ⊓ V.1 ≤ U.1
      exact inf_le_left
    · show U.1 ⊓ V.1 ≤ V.1
      exact inf_le_right

/-- The diagram of sections over the open neighbourhoods of `S`, as modules. -/
abbrev nbhdDiagram (S : Set X) : Nbhds S → Type := fun U => F.obj U.1

/-- Restriction along reverse inclusion of neighbourhoods, as a linear map. -/
def nbhdRes (S : Set X) (U V : Nbhds S) (h : U ≤ V) :
    nbhdDiagram F S U →ₗ[R] nbhdDiagram F S V :=
  (F.res U.1 V.1 h).hom

instance (S : Set X) : DirectedSystem (nbhdDiagram F S) (fun U V h => ⇑(nbhdRes F S U V h)) where
  map_self := by
    intro i x
    show (F.res i.1 i.1 le_rfl) x = x
    rw [show F.res i.1 i.1 le_rfl = 𝟙 (F.obj i.1) from F.res_id i.1, ModuleCat.id_apply]
  map_map := by
    intro i j k hij hjk x
    have h := congrArg (fun g : F.obj k.1 ⟶ F.obj i.1 => g.hom x) (F.res_comp k.1 j.1 i.1 hij hjk)
    simp only [ModuleCat.comp_apply] at h
    exact h

/-- A neighbourhood of `S` (indexing `openAroundDiagram`) as an element of `Nbhds S`. -/
def toNbhds (S : Set X) (U : OpenAround S) : Nbhds S := ⟨U.1, U.2⟩

/-- An element of `Nbhds S` as an object of `OpenAround S`. -/
def toAround (S : Set X) (i : Nbhds S) : OpenAround S := ⟨i.1, i.2⟩

/-- The cocone of the neighbourhood diagram with vertex the direct limit of its sections. -/
def nbhdCocone (S : Set X) : Cocone (openAroundDiagram F S) where
  pt := ModuleCat.of R (Module.DirectLimit (nbhdDiagram F S) (nbhdRes F S))
  ι :=
    { app := fun U => ModuleCat.ofHom
        (Module.DirectLimit.of R (Nbhds S) (nbhdDiagram F S) (nbhdRes F S) (toNbhds S (unop U)))
      naturality := by
        intro ⟨U, hU⟩ ⟨W, hW⟩ f
        have hle : W ≤ U := leOfHom (unop f)
        apply ModuleCat.hom_ext
        apply LinearMap.ext
        intro x
        show Module.DirectLimit.of R (Nbhds S) (nbhdDiagram F S) (nbhdRes F S) (toNbhds S ⟨W, hW⟩)
            ((F.res U W hle).hom x) =
          Module.DirectLimit.of R (Nbhds S) (nbhdDiagram F S) (nbhdRes F S) (toNbhds S ⟨U, hU⟩) x
        exact Module.DirectLimit.of_f (R := R) (G := nbhdDiagram F S)
          (f := nbhdRes F S)
          (i := toNbhds S ⟨U, hU⟩) (j := toNbhds S ⟨W, hW⟩) (hij := hle) (x := x) }

/-- The colimit injections, as linear maps out of the sections over a neighbourhood of `S`. -/
def nbhdInj (S : Set X) (i : Nbhds S) :=
  (colimit.ι (openAroundDiagram F S) (op (toAround S i))).hom

theorem nbhdInj_comp (S : Set X) (i j : Nbhds S) (hij : i ≤ j) (x : nbhdDiagram F S i) :
    nbhdInj F S i x = nbhdInj F S j (nbhdRes F S i j hij x) := by
  have h' : toAround S j ≤ toAround S i := hij
  have f : op (toAround S i) ⟶ op (toAround S j) := Quiver.Hom.op (homOfLE h')
  have h := congrArg (fun g => g.hom x) (colimit.w (openAroundDiagram F S) f)
  simp only [ModuleCat.comp_apply] at h
  exact h.symm

/-- The colimit injections are compatible with the restriction maps. -/
def nbhdCompat (S : Set X) : ∀ (i j : Nbhds S) (hij : i ≤ j) (x : nbhdDiagram F S i),
    nbhdInj F S j (nbhdRes F S i j hij x) = nbhdInj F S i x :=
  fun i j hij x => (nbhdInj_comp F S i j hij x).symm

/-- The linear map from the direct limit back to the colimit, induced by the colimit
injections. -/
def nbhdLift (S : Set X) :=
  Module.DirectLimit.lift R (Nbhds S) (nbhdDiagram F S) (nbhdRes F S) (nbhdInj F S) (nbhdCompat F S)

theorem nbhdLift_of (S : Set X) (i : Nbhds S) (y : nbhdDiagram F S i) :
    nbhdLift F S (Module.DirectLimit.of R (Nbhds S) (nbhdDiagram F S) (nbhdRes F S) i y) =
      nbhdInj F S i y :=
  Module.DirectLimit.lift_of (R := R) (ι := Nbhds S) (G := nbhdDiagram F S) (f := nbhdRes F S)
    (nbhdInj F S) (nbhdCompat F S) y

/-- `nbhdLift` as a morphism of `ModuleCat`. -/
def nbhdLiftHom (S : Set X) :
    ModuleCat.of R (Module.DirectLimit (nbhdDiagram F S) (nbhdRes F S)) ⟶
      colimit (openAroundDiagram F S) :=
  ModuleCat.ofHom (nbhdLift F S)

/-- The composite `colimit → DirectLimit → colimit` is the identity. -/
theorem nbhdLift_desc (S : Set X) :
    (colimit.desc (openAroundDiagram F S) (nbhdCocone F S)) ≫ nbhdLiftHom F S =
      𝟙 (colimit (openAroundDiagram F S)) := by
  apply colimit.hom_ext
  intro j
  rw [← Category.assoc, colimit.ι_desc]
  apply ModuleCat.hom_ext
  apply LinearMap.ext
  intro x
  show nbhdLift F S (Module.DirectLimit.of R (Nbhds S) (nbhdDiagram F S) (nbhdRes F S)
      (toNbhds S (unop j)) x) = (colimit.ι (openAroundDiagram F S) j).hom x
  exact nbhdLift_of F S (toNbhds S (unop j)) x

/-- (a) Every element of `aroundSections F S` is represented by a section over an open
neighbourhood of `S`. -/
theorem exists_rep (S : Set X) (a : aroundSections F S) :
    ∃ (V : Opens X) (h : S ⊆ V.1) (b : F.obj V),
      colimit.ι (openAroundDiagram F S) (op ⟨V, h⟩) b = a := by
  have h1 : a = nbhdLift F S ((colimit.desc (openAroundDiagram F S) (nbhdCocone F S)).hom a) := by
    have h := congrArg
      (fun g : colimit (openAroundDiagram F S) ⟶ colimit (openAroundDiagram F S) => g.hom a)
      (nbhdLift_desc F S)
    exact h.symm
  obtain ⟨i, y, hy⟩ := Module.DirectLimit.exists_of (R := R) (G := nbhdDiagram F S)
    (f := nbhdRes F S) ((colimit.desc (openAroundDiagram F S) (nbhdCocone F S)).hom a)
  refine ⟨i.1, i.2, y, ?_⟩
  show nbhdInj F S i y = a
  rw [← nbhdLift_of F S i y, hy]
  exact h1.symm

/-- Restriction from `V` to a smaller neighbourhood `W` does not change the represented
element. -/
theorem around_ι_res (S : Set X) {V W : Opens X} (hV : S ⊆ V.1) (hW : S ⊆ W.1) (hWV : W ≤ V)
    (b : F.obj V) :
    colimit.ι (openAroundDiagram F S) (op ⟨W, hW⟩) (F.res V W hWV b) =
      colimit.ι (openAroundDiagram F S) (op ⟨V, hV⟩) b :=
  (nbhdInj_comp F S ⟨V, hV⟩ ⟨W, hW⟩ hWV b).symm

/-- (b) A section over a neighbourhood `V ⊇ S` represents zero iff it vanishes on some
neighbourhood `W` of `S` contained in `V`. -/
theorem around_eq_zero_iff (S : Set X) (V : Opens X) (h : S ⊆ V.1) (b : F.obj V) :
    colimit.ι (openAroundDiagram F S) (op ⟨V, h⟩) b = 0 ↔
      ∃ (W : Opens X) (_ : S ⊆ W.1) (hW : W ≤ V), F.res V W hW b = 0 := by
  constructor
  · intro hzero
    have h1 : ((colimit.ι (openAroundDiagram F S) (op ⟨V, h⟩)) ≫
        colimit.desc (openAroundDiagram F S) (nbhdCocone F S)) b = 0 := by
      rw [ModuleCat.comp_apply, hzero]
      exact map_zero _
    rw [colimit.ι_desc] at h1
    have h2 : Module.DirectLimit.of R (Nbhds S) (nbhdDiagram F S) (nbhdRes F S)
        (toNbhds S ⟨V, h⟩) b = 0 := h1
    obtain ⟨j, hij, hz⟩ := Module.DirectLimit.of.zero_exact h2
    exact ⟨j.1, j.2, hij, hz⟩
  · rintro ⟨W, hW, hWV, hz⟩
    rw [← around_ι_res F S h hW hWV b, hz]
    exact map_zero _

end ImplicitAtlas.Full.HA.Impl.AroundKernel
