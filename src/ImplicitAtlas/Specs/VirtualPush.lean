import ImplicitAtlas.Specs.VirtualCochains
import ImplicitAtlas.Specs.PartialPush

/-!
# The obstruction pushforward of the global virtual cochains

Pardon, arXiv:1309.2370, Definition 4.2.6, the canonical map (4.2.12) (p. 36), with the maps
(4.2.7)–(4.2.8) (pp. 35–36): "(4.2.12) is given by (4.2.7) on the `p = 0` part of the hocolim
and is zero on the rest."  Fixed finite atlas without boundary, trivial covering groups, the
constant rational orientation coefficients of D16, and the compact set `K = X` (so the support
is the zero set of the obstruction vector).

For a complex `Z` and a homotopy diagram `F` (D21) over a finite poset, a *cone* is a family of
chain maps `ψ_{a,b} : F_{a,b} ⟶ Z` with `F.map ≫ ψ_{c,d} = ψ_{a,b}` for every contraction
`[a,b] ⊇ [c,d]`.  The map `barConeMap ψ : barTotal F ⟶ Z` is `ψ` on the column `p = 0` and zero
on the columns `p ≥ 1` (the `0`-simplex `(s)` contributes `ψ_{s,s}`).

## What is defined

* `HomDiagramCone F Z`, `HomDiagramCone.term`: the cone, and its component at a strict chain.
* `barColumnPush`, `barColPushStep`, `barConeComp`, `barConeGraded`, `barConeMap`: the induced map
  `barTotal F ⟶ Z`.
* `virtualCone A`: the cone of the maps `partialPush A I J` (D20) over the whole-space diagram
  `virtualDiagram A ⟨univ, _⟩`, and `virtualPush A : barTotal (virtualDiagram A ⟨univ, _⟩) ⟶
  chainRegrade (d + dim E_A) (relativeChains {w ≠ 0})`, the pushforward (4.2.12).

## What is proved

* `barConeMap` is a chain map: on column `0` the total differential is the internal one and
  `ψ` is a chain map; on column `1` the horizontal boundary is the alternating sum of the two
  face maps, and the two terms cancel by the cone condition (`barColumnPush_horizontal`, the
  statement that the two ends cancel via `partialTransition_push`); on columns `≥ 2` all
  components land in positive columns, where the map is zero (`barConeGraded_d`).
* `virtualPush_zero`: on a summand `σ : BarFlag _ 0` of column zero it is `partialPush`;
  `virtualPush_succ`: it is zero on every summand of a positive column.

## What is not asserted

The shift `d + dim E_A` of the regrading is kept on the target; the homology of the target
(`H_•(E, A) ≅ ℚ`, (4.2.3)) and any virtual-class functional or quasi-isomorphism statement
are not made.  Only the compact set `K = X` is considered, and `virtualPush` is not shown to be
compatible with restrictions to smaller `K` (the target does not depend on `K`).
-/

open CategoryTheory
noncomputable section
namespace ImplicitAtlas
open scoped Classical DirectSum

/-! ### Cones over homotopy diagrams and the induced map of total complexes -/

section Cone

variable {S : Type} [PartialOrder S] [Fintype S] {F : HomDiagram S}
  {Z : CochainComplex (ModuleCat.{0} ℚ) ℤ}

/-- A cone over a homotopy diagram: chain maps into a fixed complex that are compatible with the
structure maps. -/
structure HomDiagramCone (F : HomDiagram S) (Z : CochainComplex (ModuleCat.{0} ℚ) ℤ) where
  app (a b : S) (h : a ≤ b) : F.obj a b h ⟶ Z
  naturality {a b c d : S} (h : a ≤ b) (i : c ≤ d) (l : a ≤ c) (r : d ≤ b) :
    F.map h i l r ≫ app c d i = app a b h

/-- The component of a cone at the summand of a strict chain. -/
def HomDiagramCone.term (ψ : HomDiagramCone F Z) {p : ℕ} (σ : BarFlag S p) :
    barTerm F σ ⟶ Z :=
  ψ.app (σ 0) (σ (Fin.last p)) (σ.monotone (Fin.zero_le _))

/-- The cone condition for the face maps of a chain. -/
theorem barFaceMap_cone (ψ : HomDiagramCone F Z) {p : ℕ} (σ : BarFlag S (p + 1))
    (i : Fin (p + 2)) (a : ℤ) (x : (barTerm F σ).X a) :
    (ψ.term (barFace σ i)).f a ((barFaceMap F σ i).f a x) = (ψ.term σ).f a x := by
  have h : barFaceMap F σ i ≫ ψ.term (barFace σ i) = ψ.term σ :=
    ψ.naturality (σ.monotone (Fin.zero_le (Fin.last (p + 1))))
      ((barFace σ i).monotone (Fin.zero_le (Fin.last p)))
      (σ.monotone (Fin.zero_le (i.succAbove 0)))
      (σ.monotone (Fin.le_last (i.succAbove (Fin.last p))))
  have e1 : (ψ.term (barFace σ i)).f a ((barFaceMap F σ i).f a x) =
      ((barFaceMap F σ i ≫ ψ.term (barFace σ i)).f a) x := by
    rw [HomologicalComplex.comp_f, ModuleCat.comp_apply]
  rw [e1]
  exact congrArg (fun g : barTerm F σ ⟶ Z => (g.f a) x) h

/-- The map on the column `0` in internal degree `a`, acting on each summand. -/
def barColumnPush (ψ : HomDiagramCone F Z) (a : ℤ) : BarColumn F 0 a →ₗ[ℚ] ↥(Z.X a) :=
  DirectSum.toModule ℚ (BarFlag S 0) ↥(Z.X a) fun σ => ((ψ.term σ).f a).hom

theorem barColumnPush_in (ψ : HomDiagramCone F Z) (a : ℤ) (σ : BarFlag S 0)
    (x : (barTerm F σ).X a) :
    barColumnPush ψ a (barIn F 0 a σ x) = (ψ.term σ).f a x := by
  simp only [barColumnPush, barIn, DirectSum.toModule_lof]

/-- The map on the column `0` commutes with the internal differential. -/
theorem barColumnPush_internal (ψ : HomDiagramCone F Z) (a b : ℤ) (y : BarColumn F 0 a) :
    barColumnPush ψ b (barInternal F 0 a b y) = Z.d a b (barColumnPush ψ a y) := by
  have key : (barColumnPush ψ b).comp (barInternal F 0 a b) =
      (Z.d a b).hom.comp (barColumnPush ψ a) := by
    refine DirectSum.linearMap_ext ℚ fun σ => LinearMap.ext fun x => ?_
    show barColumnPush ψ b (barInternal F 0 a b (barIn F 0 a σ x)) =
      Z.d a b (barColumnPush ψ a (barIn F 0 a σ x))
    rw [barInternal_in, barColumnPush_in, barColumnPush_in, cochainHom_comm (ψ.term σ)]
  exact LinearMap.congr_fun key y

/-- The horizontal boundary of column `1` is killed by the map on column `0`: the two face terms
cancel by the cone condition. -/
theorem barColumnPush_horizontal (ψ : HomDiagramCone F Z) (a : ℤ) (y : BarColumn F (0 + 1) a) :
    barColumnPush ψ a (barHorizontal F 0 a y) = 0 := by
  have key : (barColumnPush ψ a).comp (barHorizontal F 0 a) = 0 := by
    refine DirectSum.linearMap_ext ℚ fun σ => LinearMap.ext fun x => ?_
    show barColumnPush ψ a (barHorizontal F 0 a (barIn F (0 + 1) a σ x)) = 0
    rw [barHorizontal_in, map_sum, Fin.sum_univ_two]
    simp only [map_smul, barColumnPush_in, barFaceMap_cone]
    simp
  exact LinearMap.congr_fun key y

/-- The map on column `0` followed by the identification `a = b` of degrees. -/
def barColPushStep (ψ : HomDiagramCone F Z) {a b : ℤ} (e : a = b) :
    BarColumn F 0 a →ₗ[ℚ] ↥(Z.X b) := by
  subst e
  exact barColumnPush ψ a

theorem barColPushStep_rfl (ψ : HomDiagramCone F Z) (a : ℤ) :
    barColPushStep ψ (rfl : a = a) = barColumnPush ψ a := rfl

theorem barColPushStep_internal (ψ : HomDiagramCone F Z) {a b a' b' : ℤ} (e : a = b)
    (e' : a' = b') (y : BarColumn F 0 a) :
    barColPushStep ψ e' (barInternal F 0 a a' y) = Z.d b b' (barColPushStep ψ e y) := by
  subst e
  subst e'
  exact barColumnPush_internal ψ a a' y

theorem barColPushStep_barHStep (ψ : HomDiagramCone F Z) {a b c : ℤ} (e : a = b) (e' : b = c)
    (y : BarColumn F (0 + 1) a) : barColPushStep ψ e' (barHStep F 0 e y) = 0 := by
  subst e
  subst e'
  rw [barHStep_apply, cast_eq]
  exact barColumnPush_horizontal ψ a y

theorem barColPushStep_cast (ψ : HomDiagramCone F Z) {a b : ℤ} (e : a = b) (e' : b = a)
    (y : BarColumn F 0 b) :
    barColPushStep ψ e (cast (congrArg (BarColumn F 0) e') y) = barColumnPush ψ b y := by
  subst e
  rw [cast_eq]
  rfl

/-- The components of the map `barTotal F ⟶ Z`: `ψ` on column `0`, zero on columns `p ≥ 1`. -/
def barConeComp (ψ : HomDiagramCone F Z) (q : ℤ) :
    (p : ℕ) → BarColumn F p (q + (p : ℤ)) →ₗ[ℚ] ↥(Z.X q)
  | 0 => barColPushStep ψ (show q + ((0 : ℕ) : ℤ) = q by simp)
  | _ + 1 => 0

/-- The map of the graded pieces of the total complex. -/
def barConeGraded (ψ : HomDiagramCone F Z) (q : ℤ) : BarGraded F q →ₗ[ℚ] ↥(Z.X q) :=
  DirectSum.toModule ℚ ℕ ↥(Z.X q) (barConeComp ψ q)

theorem barConeGraded_in_zero (ψ : HomDiagramCone F Z) (q : ℤ)
    (y : BarColumn F 0 (q + ((0 : ℕ) : ℤ))) :
    barConeGraded ψ q (barTotalIn F 0 q y) =
      barColPushStep ψ (show q + ((0 : ℕ) : ℤ) = q by simp) y := by
  simp only [barConeGraded, barTotalIn, DirectSum.toModule_lof]
  rfl

theorem barConeGraded_in_succ (ψ : HomDiagramCone F Z) (q : ℤ) (p : ℕ)
    (y : BarColumn F (p + 1) (q + ((p + 1 : ℕ) : ℤ))) :
    barConeGraded ψ q (barTotalIn F (p + 1) q y) = 0 := by
  simp only [barConeGraded, barTotalIn, DirectSum.toModule_lof]
  rfl

theorem barConeGraded_d (ψ : HomDiagramCone F Z) (q : ℤ) (x : BarGraded F q) :
    barConeGraded ψ (q + 1) (barD F q x) = Z.d q (q + 1) (barConeGraded ψ q x) := by
  have key : (barConeGraded ψ (q + 1)).comp (barD F q) =
      (Z.d q (q + 1)).hom.comp (barConeGraded ψ q) := by
    refine DirectSum.linearMap_ext ℚ fun p => LinearMap.ext fun y => ?_
    show barConeGraded ψ (q + 1) (barD F q (barTotalIn F p q y)) =
      Z.d q (q + 1) (barConeGraded ψ q (barTotalIn F p q y))
    cases p with
    | zero =>
      rw [barD, LinearMap.add_apply, barHor_in_zero, barVer_in, pow_zero, one_smul, zero_add,
        barConeGraded_in_zero, barConeGraded_in_zero]
      exact barColPushStep_internal ψ _ _ y
    | succ p =>
      have h1 : barConeGraded ψ (q + 1)
          (barTotalIn F p (q + 1) (barHStep F p (bar_succ_eq q p) y)) = 0 := by
        cases p with
        | zero =>
          rw [barConeGraded_in_zero]
          exact barColPushStep_barHStep ψ _ _ y
        | succ p => exact barConeGraded_in_succ ψ _ _ _
      rw [barD, LinearMap.add_apply, barHor_in_succ, barVer_in, map_add, map_smul, h1,
        barConeGraded_in_succ, barConeGraded_in_succ, smul_zero, add_zero, map_zero]
  exact LinearMap.congr_fun key x

/-- The map of total complexes induced by a cone: `ψ` on column `0`, zero elsewhere. -/
def barConeMap (ψ : HomDiagramCone F Z) : barTotal F ⟶ Z where
  f q := ModuleCat.ofHom (barConeGraded ψ q)
  comm' := by
    intro i j hij
    simp only [ComplexShape.up_Rel] at hij
    subst hij
    rw [barTotal_d]
    apply ModuleCat.hom_ext
    apply LinearMap.ext
    intro x
    exact (barConeGraded_d ψ i x).symm

end Cone

/-! ### The pushforward of the global virtual cochains over the whole space -/

section Push

variable {X : Type} [TopologicalSpace X] [CompactSpace X] [T2Space X]
  {ι : Type} [DecidableEq ι] [Fintype ι] {d : ℤ} (A : Atlas X ι d)

/-- The maps `partialPush A I J` form a cone over the diagram of partial virtual cochains over
the whole space; the cone condition is `partialTransition_push`. -/
def virtualCone : HomDiagramCone (virtualDiagram A ⟨Set.univ, isCompact_univ⟩)
    ((chainRegrade (d + ∑ a : ι, (A.charts.dim a : ℤ))).obj
      (relativeChains {w : (a : ι) → VFC.Rn (A.charts.dim a) | w ≠ 0})) where
  app I J _ := partialPush A I J
  naturality _ i l r := partialTransition_push A l i r

/-- The pushforward of the global virtual cochains over the whole space to the chains of
`(E_A, E_A ∖ 0)`, regraded by `d + dim E_A` (Pardon, (4.2.12) for `K = X`): `partialPush` on
the `p = 0` part of the homotopy colimit and zero on the rest. -/
def virtualPush : barTotal (virtualDiagram A ⟨Set.univ, isCompact_univ⟩) ⟶
    (chainRegrade (d + ∑ a : ι, (A.charts.dim a : ℤ))).obj
      (relativeChains {w : (a : ι) → VFC.Rn (A.charts.dim a) | w ≠ 0}) :=
  barConeMap (virtualCone A)

/-- On a summand of column zero the pushforward is `partialPush`. -/
theorem virtualPush_zero (q : ℤ) (σ : BarFlag (Finset ι) 0)
    (x : (barTerm (virtualDiagram A ⟨Set.univ, isCompact_univ⟩) σ).X q) :
    (virtualPush A).f q (barTotalIn (virtualDiagram A ⟨Set.univ, isCompact_univ⟩) 0 q
      (cast (congrArg (BarColumn (virtualDiagram A ⟨Set.univ, isCompact_univ⟩) 0)
        (show q = q + ((0 : ℕ) : ℤ) by simp))
        (barIn (virtualDiagram A ⟨Set.univ, isCompact_univ⟩) 0 q σ x))) =
    (partialPush A (σ 0) (σ (Fin.last 0))).f q x := by
  show barConeGraded (virtualCone A) q (barTotalIn _ 0 q _) = _
  rw [barConeGraded_in_zero,
    barColPushStep_cast (virtualCone A) (show q + ((0 : ℕ) : ℤ) = q by simp)
      (show q = q + ((0 : ℕ) : ℤ) by simp), barColumnPush_in]
  rfl

/-- The pushforward vanishes on every summand of a positive column. -/
theorem virtualPush_succ (p : ℕ) (q : ℤ) (σ : BarFlag (Finset ι) (p + 1))
    (x : (barTerm (virtualDiagram A ⟨Set.univ, isCompact_univ⟩) σ).X (q + ((p + 1 : ℕ) : ℤ))) :
    (virtualPush A).f q (barTotalIn (virtualDiagram A ⟨Set.univ, isCompact_univ⟩) (p + 1) q
      (barIn (virtualDiagram A ⟨Set.univ, isCompact_univ⟩) (p + 1) _ σ x)) = 0 :=
  barConeGraded_in_succ (virtualCone A) q p _

end Push

end ImplicitAtlas
end
