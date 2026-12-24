import ImplicitAtlas.Specs.Full.HA.SheafOperations
import ImplicitAtlas.Impl.Full.HA.SheafOperations.Basic

/-!
# Pardon A.3.3 · Direct images of open sheaves and of homotopy-open complexes

Pardon (arXiv:1309.2370v6, Lemma A.3.3): for a continuous map `f : X → Y` the direct image
`f_*F` of a sheaf `F` of `R`-modules on `X` is a sheaf on `Y`, without any properness assumption;
and if `F` is *homotopy open* (A.2.2: the augmented product totalization of `OpenDescent` is
acyclic for every family of open sets), then so is `f_*F`, because the augmented totalization of a
family `U = (U_a)` of open sets of `Y` **is** the augmented totalization of the family
`f⁻¹U = (f⁻¹U_a)` of open sets of `X`.

## Dictionary

| Pardon A.3.3 | Lean |
| --- | --- |
| `f⁻¹(⋂_i U_{t i}) = ⋂_i f⁻¹U_{t i}` (finite intersections of the cover) | `comap_patch` |
| `(f_*F)(patch U t) = F(patch f⁻¹U t)` | `directOpenComplex_obj_patch` |
| the differentials of the augmented totalizations agree on every tuple and degree | `differential_directOpenComplex` |
| `f_*F` is a sheaf | `direct_open_sections` (via `HA.directOpenStatement`) |
| `f_*F` is homotopy open | `direct_hom_open` (via `HA.directHomOpenStatement`) |

The mainline statements `HA.directOpenStatement` and `HA.directHomOpenStatement`
(`src/ImplicitAtlas/Impl/Full/HA/SheafOperations/Basic.lean`) are restated here under the
signature fixed by `Targets.PR_HA_IMAGES_DIRECT_OPEN`; the `rfl` lemmas record the mechanism
of the proof (passing the boundary preimage along the identified totalizations).
-/

open CategoryTheory TopologicalSpace Opposite
open ImplicitAtlas.Full.HA

namespace ImplicitAtlas.Full.XP.SheafImages

section Pullback

variable {R X Y : Type} [CommRing R] [TopologicalSpace X] [TopologicalSpace Y] (f : C(X, Y))

/-- A.3.3. The inverse image of a finite intersection of members of a family is the finite
intersection of the inverse images; for the empty tuple this says that the inverse image of the
union (the augmentation) is the union of the inverse images. -/
theorem comap_patch {A : Type} (U : A → Opens Y) {n : ℕ} (t : Fin n → A) :
    Opens.comap f (OpenDescent.patch U t) =
      OpenDescent.patch (fun a => Opens.comap f (U a)) t := rfl

/-- The direct image complex evaluated on a patch of the family `U` is `F` on the patch of the
pulled back family. -/
theorem directOpenComplex_obj_patch (F : OpenComplex R X) {A : Type} (U : A → Opens Y) {n : ℕ}
    (t : Fin n → A) :
    (directOpenComplex f F).obj (op (OpenDescent.patch U t)) =
      F.obj (op (OpenDescent.patch (fun a => Opens.comap f (U a)) t)) := rfl

/-- For every tuple and every degree, the differential of the augmented totalization of the
direct image complex for the family `U` is the differential of the augmented totalization of
`F` for the pulled back family `f⁻¹U`. -/
theorem differential_directOpenComplex (F : OpenComplex R X) {A : Type} (U : A → Opens Y) (q : ℤ)
    (z : OpenDescent.total (directOpenComplex f F) U q) (n : ℕ) (t : Fin n → A) :
    OpenDescent.differential (directOpenComplex f F) U q z n t =
      OpenDescent.differential F (fun a => Opens.comap f (U a)) q z n t := rfl

end Pullback

/-- A.3.3. The direct image of a sheaf of `R`-modules is a sheaf of `R`-modules. -/
theorem direct_open_sections {R X Y : Type} [CommRing R] [TopologicalSpace X] [TopologicalSpace Y]
    [T2Space X] [LocallyCompactSpace X] [T2Space Y] [LocallyCompactSpace Y]
    (f : C(X, Y)) (F : OpenModule R X) : DirectOpenStatement (f := f) (F := F) :=
  directOpenStatement f F

/-- A.3.3. The direct image of a homotopy open complex is homotopy open: a cycle `z` of the
augmented totalization of a family `U` in `Y` is a cycle for `f⁻¹U` in `X`, and its primitive
is a primitive of `z`. -/
theorem direct_hom_open {R X Y : Type} [CommRing R] [TopologicalSpace X] [TopologicalSpace Y]
    [T2Space X] [LocallyCompactSpace X] [T2Space Y] [LocallyCompactSpace Y]
    (f : C(X, Y)) (F : OpenComplex R X) : DirectHomOpenStatement f F :=
  directHomOpenStatement f F

end ImplicitAtlas.Full.XP.SheafImages
