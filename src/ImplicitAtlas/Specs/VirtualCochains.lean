import ImplicitAtlas.Specs.BarTotal
import ImplicitAtlas.Specs.VirtualDiagram

/-!
# The global virtual cochains as a presheaf on compact sets

Pardon, arXiv:1309.2370, Definition 4.2.6, equations (4.2.9)–(4.2.10) (p. 36), together with
Definition A.7.2, equation (A.7.1) (p. 128), for one fixed finite atlas without boundary and with
trivial covering groups.

For a compact set `K` the virtual cochains over `K` are the homotopy colimit (the total complex
`barTotal`, D25) of the homotopy diagram `virtualDiagram A K` of partial virtual cochains (D20).
For `L ⊆ K` the restriction `res K L` is induced, on every direct summand
`(partialVirtual A (σ 0) (σ (last p))).obj K` of the chain `σ`, by the restriction map of the
presheaf `partialVirtual A (σ 0) (σ (last p))` (D16).  With trivial covering groups the
normalisation factor of the group coinvariants is `1`, so no scalar appears.

## What is defined

* `HomDiagramMap F G`: a morphism of homotopy diagrams over a finite poset, i.e. chain maps
  `F.obj a b h ⟶ G.obj a b h` commuting with the structure maps; `HomDiagramMap.id` and
  `HomDiagramMap.comp`.
* `barColumnMap`, `barGradedMap`, `barTotalMap φ : barTotal F ⟶ barTotal G`: the induced chain
  map of the total complexes, acting summand by summand.
* `virtualRes A K L h : HomDiagramMap (virtualDiagram A K) (virtualDiagram A L)`: the
  restriction maps of the partial virtual cochains.
* `virtualCochains A : KPresheaf X`, with `obj K = barTotal (virtualDiagram A K)`.

## What is proved

* `barTotalMap` is a chain map: it commutes with the internal differential (the maps of the
  morphism of diagrams are chain maps, `barColumnMap_internal`) and with the horizontal boundary
  (naturality with the structure maps, `barFaceMap_natural`, `barColumnMap_horizontal`), hence
  with the total differential (`barGradedMap_d`).
* `barTotalMap_id`, `barTotalMap_comp`: functoriality.
* `virtualRes` is natural by `partialTransition_res` (D20), and `res_id`, `res_comp` of the
  presheaf follow from those of `partialVirtual`; `virtualCochains_res` gives the explicit
  formula on a summand.

## What is not asserted

No locally oriented, descent, purity or comparison statement; no map is claimed to be a
quasi-isomorphism.  Only a fixed finite atlas without boundary and with trivial groups is used.
-/

open CategoryTheory
noncomputable section
namespace ImplicitAtlas
open scoped Classical DirectSum

/-! ### Morphisms of homotopy diagrams -/

section Maps

variable {S : Type} [PartialOrder S] [Fintype S] {F G H : HomDiagram S}

/-- A morphism of homotopy diagrams: chain maps compatible with the structure maps. -/
structure HomDiagramMap (F G : HomDiagram S) where
  app (a b : S) (h : a ≤ b) : F.obj a b h ⟶ G.obj a b h
  naturality {a b c d : S} (h : a ≤ b) (i : c ≤ d) (l : a ≤ c) (r : d ≤ b) :
    F.map h i l r ≫ app c d i = app a b h ≫ G.map h i l r

/-- The identity morphism of a homotopy diagram. -/
def HomDiagramMap.id (F : HomDiagram S) : HomDiagramMap F F where
  app _ _ _ := 𝟙 _
  naturality _ _ _ _ := by rw [Category.comp_id, Category.id_comp]

/-- Composition of morphisms of homotopy diagrams. -/
def HomDiagramMap.comp (φ : HomDiagramMap F G) (ψ : HomDiagramMap G H) : HomDiagramMap F H where
  app a b h := φ.app a b h ≫ ψ.app a b h
  naturality h i l r := by
    rw [← Category.assoc, φ.naturality, Category.assoc, ψ.naturality, Category.assoc]

/-- Two morphisms of homotopy diagrams with the same components are equal. -/
theorem HomDiagramMap.ext' {φ ψ : HomDiagramMap F G}
    (h : ∀ a b hab, φ.app a b hab = ψ.app a b hab) : φ = ψ := by
  cases φ
  cases ψ
  congr
  funext a b hab
  exact h a b hab

/-- The component of a morphism of homotopy diagrams at the summand of a strict chain. -/
def HomDiagramMap.term (φ : HomDiagramMap F G) {p : ℕ} (σ : BarFlag S p) :
    barTerm F σ ⟶ barTerm G σ :=
  φ.app (σ 0) (σ (Fin.last p)) (σ.monotone (Fin.zero_le _))

/-- A chain map commutes with the differentials, elementwise. -/
theorem cochainHom_comm {C D : CochainComplex (ModuleCat.{0} ℚ) ℤ} (f : C ⟶ D) (a b : ℤ)
    (y : C.X a) : D.d a b (f.f a y) = f.f b (C.d a b y) := by
  rw [← ModuleCat.comp_apply, HomologicalComplex.Hom.comm, ModuleCat.comp_apply]

/-- The map on the column `p` in internal degree `a`, acting on each summand. -/
def barColumnMap (φ : HomDiagramMap F G) (p : ℕ) (a : ℤ) :
    BarColumn F p a →ₗ[ℚ] BarColumn G p a :=
  DirectSum.toModule ℚ (BarFlag S p) (BarColumn G p a) fun σ =>
    (barIn G p a σ).comp ((φ.term σ).f a).hom

theorem barColumnMap_in (φ : HomDiagramMap F G) (p : ℕ) (a : ℤ) (σ : BarFlag S p)
    (x : (barTerm F σ).X a) :
    barColumnMap φ p a (barIn F p a σ x) = barIn G p a σ ((φ.term σ).f a x) := by
  simp only [barColumnMap, barIn, DirectSum.toModule_lof, LinearMap.comp_apply]

/-- The map on columns commutes with the internal differential. -/
theorem barColumnMap_internal (φ : HomDiagramMap F G) (p : ℕ) (a b : ℤ) (y : BarColumn F p a) :
    barColumnMap φ p b (barInternal F p a b y) = barInternal G p a b (barColumnMap φ p a y) := by
  have key : (barColumnMap φ p b).comp (barInternal F p a b) =
      (barInternal G p a b).comp (barColumnMap φ p a) := by
    refine DirectSum.linearMap_ext ℚ fun σ => LinearMap.ext fun x => ?_
    show barColumnMap φ p b (barInternal F p a b (barIn F p a σ x)) =
      barInternal G p a b (barColumnMap φ p a (barIn F p a σ x))
    rw [barInternal_in, barColumnMap_in, barColumnMap_in, barInternal_in,
      cochainHom_comm (φ.term σ)]
  exact LinearMap.congr_fun key y

/-- Naturality of a morphism of diagrams with respect to the face maps of a chain. -/
theorem barFaceMap_natural (φ : HomDiagramMap F G) {p : ℕ} (σ : BarFlag S (p + 1))
    (i : Fin (p + 2)) (a : ℤ) (x : (barTerm F σ).X a) :
    (φ.term (barFace σ i)).f a ((barFaceMap F σ i).f a x) =
      (barFaceMap G σ i).f a ((φ.term σ).f a x) := by
  have h : barFaceMap F σ i ≫ φ.term (barFace σ i) = φ.term σ ≫ barFaceMap G σ i :=
    φ.naturality (σ.monotone (Fin.zero_le (Fin.last (p + 1))))
      ((barFace σ i).monotone (Fin.zero_le (Fin.last p)))
      (σ.monotone (Fin.zero_le (i.succAbove 0)))
      (σ.monotone (Fin.le_last (i.succAbove (Fin.last p))))
  have e1 : (φ.term (barFace σ i)).f a ((barFaceMap F σ i).f a x) =
      ((barFaceMap F σ i ≫ φ.term (barFace σ i)).f a) x := by
    rw [HomologicalComplex.comp_f, ModuleCat.comp_apply]
  have e2 : (barFaceMap G σ i).f a ((φ.term σ).f a x) =
      ((φ.term σ ≫ barFaceMap G σ i).f a) x := by
    rw [HomologicalComplex.comp_f, ModuleCat.comp_apply]
  rw [e1, e2]
  exact congrArg (fun g : barTerm F σ ⟶ barTerm G (barFace σ i) => (g.f a) x) h

/-- The map on columns commutes with the horizontal boundary. -/
theorem barColumnMap_horizontal (φ : HomDiagramMap F G) (p : ℕ) (a : ℤ)
    (y : BarColumn F (p + 1) a) :
    barColumnMap φ p a (barHorizontal F p a y) =
      barHorizontal G p a (barColumnMap φ (p + 1) a y) := by
  have key : (barColumnMap φ p a).comp (barHorizontal F p a) =
      (barHorizontal G p a).comp (barColumnMap φ (p + 1) a) := by
    refine DirectSum.linearMap_ext ℚ fun σ => LinearMap.ext fun x => ?_
    show barColumnMap φ p a (barHorizontal F p a (barIn F (p + 1) a σ x)) =
      barHorizontal G p a (barColumnMap φ (p + 1) a (barIn F (p + 1) a σ x))
    rw [barHorizontal_in, barColumnMap_in, barHorizontal_in, map_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [map_smul, barColumnMap_in, barFaceMap_natural]
  exact LinearMap.congr_fun key y

theorem barColumnMap_barHStep (φ : HomDiagramMap F G) (p : ℕ) {a b : ℤ} (e : a = b)
    (y : BarColumn F (p + 1) a) :
    barColumnMap φ p b (barHStep F p e y) = barHStep G p e (barColumnMap φ (p + 1) a y) := by
  subst e
  simp only [barHStep_apply, cast_eq]
  exact barColumnMap_horizontal φ p a y

/-- The map of the graded pieces of the total complexes, acting on each column. -/
def barGradedMap (φ : HomDiagramMap F G) (q : ℤ) : BarGraded F q →ₗ[ℚ] BarGraded G q :=
  DirectSum.toModule ℚ ℕ (BarGraded G q) fun p =>
    (barTotalIn G p q).comp (barColumnMap φ p (q + (p : ℤ)))

theorem barGradedMap_in (φ : HomDiagramMap F G) (q : ℤ) (p : ℕ)
    (y : BarColumn F p (q + (p : ℤ))) :
    barGradedMap φ q (barTotalIn F p q y) = barTotalIn G p q (barColumnMap φ p _ y) := by
  simp only [barGradedMap, barTotalIn, DirectSum.toModule_lof, LinearMap.comp_apply]

theorem barGradedMap_hor (φ : HomDiagramMap F G) (q : ℤ) (x : BarGraded F q) :
    barGradedMap φ (q + 1) (barHor F q x) = barHor G q (barGradedMap φ q x) := by
  have key : (barGradedMap φ (q + 1)).comp (barHor F q) =
      (barHor G q).comp (barGradedMap φ q) := by
    refine DirectSum.linearMap_ext ℚ fun p => LinearMap.ext fun y => ?_
    show barGradedMap φ (q + 1) (barHor F q (barTotalIn F p q y)) =
      barHor G q (barGradedMap φ q (barTotalIn F p q y))
    cases p with
    | zero => rw [barHor_in_zero, map_zero, barGradedMap_in, barHor_in_zero]
    | succ p =>
      rw [barHor_in_succ, barGradedMap_in, barGradedMap_in, barHor_in_succ,
        barColumnMap_barHStep]
  exact LinearMap.congr_fun key x

theorem barGradedMap_ver (φ : HomDiagramMap F G) (q : ℤ) (x : BarGraded F q) :
    barGradedMap φ (q + 1) (barVer F q x) = barVer G q (barGradedMap φ q x) := by
  have key : (barGradedMap φ (q + 1)).comp (barVer F q) =
      (barVer G q).comp (barGradedMap φ q) := by
    refine DirectSum.linearMap_ext ℚ fun p => LinearMap.ext fun y => ?_
    show barGradedMap φ (q + 1) (barVer F q (barTotalIn F p q y)) =
      barVer G q (barGradedMap φ q (barTotalIn F p q y))
    rw [barVer_in, map_smul, barGradedMap_in, barGradedMap_in, barVer_in, barColumnMap_internal]
  exact LinearMap.congr_fun key x

theorem barGradedMap_d (φ : HomDiagramMap F G) (q : ℤ) (x : BarGraded F q) :
    barGradedMap φ (q + 1) (barD F q x) = barD G q (barGradedMap φ q x) := by
  simp only [barD, LinearMap.add_apply, map_add, barGradedMap_hor, barGradedMap_ver]

/-- The chain map of total complexes induced by a morphism of homotopy diagrams. -/
def barTotalMap (φ : HomDiagramMap F G) : barTotal F ⟶ barTotal G where
  f q := ModuleCat.ofHom (barGradedMap φ q)
  comm' := by
    intro i j hij
    simp only [ComplexShape.up_Rel] at hij
    subst hij
    rw [barTotal_d, barTotal_d]
    apply ModuleCat.hom_ext
    apply LinearMap.ext
    intro x
    exact (barGradedMap_d φ i x).symm

theorem barColumnMap_id (F : HomDiagram S) (p : ℕ) (a : ℤ) (y : BarColumn F p a) :
    barColumnMap (HomDiagramMap.id F) p a y = y := by
  have key : barColumnMap (HomDiagramMap.id F) p a = LinearMap.id := by
    refine DirectSum.linearMap_ext ℚ fun σ => LinearMap.ext fun x => ?_
    show barColumnMap (HomDiagramMap.id F) p a (barIn F p a σ x) = barIn F p a σ x
    rw [barColumnMap_in]
    rfl
  exact LinearMap.congr_fun key y

theorem barColumnMap_comp (φ : HomDiagramMap F G) (ψ : HomDiagramMap G H) (p : ℕ) (a : ℤ)
    (y : BarColumn F p a) :
    barColumnMap (φ.comp ψ) p a y = barColumnMap ψ p a (barColumnMap φ p a y) := by
  have key : barColumnMap (φ.comp ψ) p a = (barColumnMap ψ p a).comp (barColumnMap φ p a) := by
    refine DirectSum.linearMap_ext ℚ fun σ => LinearMap.ext fun x => ?_
    show barColumnMap (φ.comp ψ) p a (barIn F p a σ x) =
      barColumnMap ψ p a (barColumnMap φ p a (barIn F p a σ x))
    rw [barColumnMap_in, barColumnMap_in, barColumnMap_in]
    rfl
  exact LinearMap.congr_fun key y

theorem barGradedMap_id (F : HomDiagram S) (q : ℤ) (x : BarGraded F q) :
    barGradedMap (HomDiagramMap.id F) q x = x := by
  have key : barGradedMap (HomDiagramMap.id F) q = LinearMap.id := by
    refine DirectSum.linearMap_ext ℚ fun p => LinearMap.ext fun y => ?_
    show barGradedMap (HomDiagramMap.id F) q (barTotalIn F p q y) = barTotalIn F p q y
    rw [barGradedMap_in, barColumnMap_id]
  exact LinearMap.congr_fun key x

theorem barGradedMap_comp (φ : HomDiagramMap F G) (ψ : HomDiagramMap G H) (q : ℤ)
    (x : BarGraded F q) :
    barGradedMap (φ.comp ψ) q x = barGradedMap ψ q (barGradedMap φ q x) := by
  have key : barGradedMap (φ.comp ψ) q = (barGradedMap ψ q).comp (barGradedMap φ q) := by
    refine DirectSum.linearMap_ext ℚ fun p => LinearMap.ext fun y => ?_
    show barGradedMap (φ.comp ψ) q (barTotalIn F p q y) =
      barGradedMap ψ q (barGradedMap φ q (barTotalIn F p q y))
    rw [barGradedMap_in, barGradedMap_in, barGradedMap_in, barColumnMap_comp]
  exact LinearMap.congr_fun key x

theorem barTotalMap_id (F : HomDiagram S) :
    barTotalMap (HomDiagramMap.id F) = 𝟙 (barTotal F) := by
  refine HomologicalComplex.hom_ext _ _ fun q => ?_
  apply ModuleCat.hom_ext
  apply LinearMap.ext
  intro x
  exact barGradedMap_id F q x

theorem barTotalMap_comp (φ : HomDiagramMap F G) (ψ : HomDiagramMap G H) :
    barTotalMap (φ.comp ψ) = barTotalMap φ ≫ barTotalMap ψ := by
  refine HomologicalComplex.hom_ext _ _ fun q => ?_
  apply ModuleCat.hom_ext
  apply LinearMap.ext
  intro x
  exact barGradedMap_comp φ ψ q x

end Maps

/-! ### The presheaf of global virtual cochains -/

section Virtual

variable {X : Type} [TopologicalSpace X] [CompactSpace X] [T2Space X]
  {ι : Type} [DecidableEq ι] [Fintype ι] {d : ℤ} (A : Atlas X ι d)

/-- The restriction maps of the partial virtual cochains form a morphism of homotopy diagrams
`virtualDiagram A K ⟶ virtualDiagram A L` for `L ⊆ K`; naturality is `partialTransition_res`. -/
def virtualRes (K L : KSet X) (h : L.1 ⊆ K.1) :
    HomDiagramMap (virtualDiagram A K) (virtualDiagram A L) where
  app I J _ := (partialVirtual A I J).res K L h
  naturality _ i l r := partialTransition_res A l i r K L h

/-- The global virtual cochains as a presheaf on compact sets (Pardon, Def. 4.2.6, (4.2.9)–
(4.2.10); trivial covering groups, normalisation factor `1`): the homotopy colimit of the
diagram of partial virtual cochains, with restriction acting summand by summand. -/
def virtualCochains : KPresheaf X where
  obj K := barTotal (virtualDiagram A K)
  res K L h := barTotalMap (virtualRes A K L h)
  res_id K := by
    have e : virtualRes A K K (Set.Subset.refl _) = HomDiagramMap.id _ :=
      HomDiagramMap.ext' fun I J _ => (partialVirtual A I J).res_id K
    dsimp only
    rw [e]
    exact barTotalMap_id _
  res_comp K L M h g := by
    have e : (virtualRes A K L h).comp (virtualRes A L M g) = virtualRes A K M (g.trans h) :=
      HomDiagramMap.ext' fun I J _ => (partialVirtual A I J).res_comp K L M h g
    dsimp only
    rw [← barTotalMap_comp, e]

/-- The restriction of the global virtual cochains acts on a summand by the restriction of the
partial virtual cochains of the first and last entry of the chain. -/
theorem virtualCochains_res (K L : KSet X) (h : L.val ⊆ K.val) (p : ℕ) (q : ℤ)
    (σ : BarFlag (Finset ι) p) (x : (barTerm (virtualDiagram A K) σ).X (q + (p : ℤ))) :
    ((virtualCochains A).res K L h).f q
      (barTotalIn (virtualDiagram A K) p q (barIn (virtualDiagram A K) p _ σ x)) =
    barTotalIn (virtualDiagram A L) p q (barIn (virtualDiagram A L) p _ σ
      (((partialVirtual A (σ 0) (σ (Fin.last p))).res K L h).f (q + (p : ℤ)) x)) := by
  show barGradedMap (virtualRes A K L h) q
      (barTotalIn (virtualDiagram A K) p q (barIn (virtualDiagram A K) p _ σ x)) = _
  rw [barGradedMap_in, barColumnMap_in]
  rfl

end Virtual

end ImplicitAtlas
end
