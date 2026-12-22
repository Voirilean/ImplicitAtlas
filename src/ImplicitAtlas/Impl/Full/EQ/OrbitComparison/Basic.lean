import Mathlib
import ImplicitAtlas.Specs.Full.EQ.CircleVirtual
import ImplicitAtlas.Specs.Full.VA.OrientedComparison
import ImplicitAtlas.Specs.Full.VA.VirtualFunctional

/-!
# Orbit-space comparison: topology, direct and inverse images (Pardon §8.5)

* `X/S¹` is Hausdorff and `π : X → X/S¹` is proper (`orbitSpace_t2`, `orbitSupport_isCompact`);
* `π_*` on module K-presheaves is `HA.directCompact`, on K-complexes it is `orbitPullback` (EQ03);
  `π^*` on Čech cohomology is the pullback of Definition A.4.21 (`orbitCechPull`);
* the canonical degree-zero identification of (8.5.1)/(8.5.10): `H⁰` of the Gysin comparison
  followed by `π_*` of the identification of Pardon §4.3 (`orbitIdentification`);
* the absolute comparison map (8.4.9) on the homotopy colimits (`circleCompareVirtualAbs`).
-/

open CategoryTheory TopologicalSpace

noncomputable section

namespace ImplicitAtlas.Full.EQ

set_option maxHeartbeats 1600000
set_option synthInstance.maxHeartbeats 800000

/-! ## The orbit space is Hausdorff -/

section Orbit

variable {X : Type} [TopologicalSpace X] (a : Rotation X)

/-- The largest invariant subset of an open set is open, by compactness of `S¹`. -/
theorem isOpen_orbitCore {W : Set X} (hW : IsOpen W) :
    IsOpen {x : X | ∀ t : Circle, a.act t x ∈ W} := by
  have hc : IsClosed {p : Circle × X | a.act p.1 p.2 ∈ Wᶜ} :=
    hW.isClosed_compl.preimage a.continuous_act
  have h2 : IsClosed (Prod.snd '' {p : Circle × X | a.act p.1 p.2 ∈ Wᶜ}) :=
    isClosedMap_snd_of_compactSpace _ hc
  have e : {x : X | ∀ t : Circle, a.act t x ∈ W} =
      (Prod.snd '' {p : Circle × X | a.act p.1 p.2 ∈ Wᶜ})ᶜ := by
    ext x
    constructor
    · rintro h ⟨⟨t, y⟩, hy, rfl⟩
      exact hy (h t)
    · intro h t
      by_contra ht
      exact h ⟨(t, x), ht, rfl⟩
  rw [e]
  exact h2.isOpen_compl

/-- The image in `X/S¹` of the invariant core of an open set is open. -/
theorem isOpen_orbitImage {W : Set X} (hW : IsOpen W) :
    IsOpen (orbitProjection a '' {x : X | ∀ t : Circle, a.act t x ∈ W}) := by
  have hsat : orbitProjection a ⁻¹' (orbitProjection a '' {x : X | ∀ t : Circle, a.act t x ∈ W}) =
      {x : X | ∀ t : Circle, a.act t x ∈ W} := by
    apply Set.Subset.antisymm
    · rintro z ⟨w, hw, hwz⟩ t
      obtain ⟨s, rfl⟩ := (orbitProjection_eq a w z).mp hwz
      rw [← a.act_mul]
      exact hw (t * s)
    · exact fun z hz => ⟨z, hz, rfl⟩
  have h : IsOpen (orbitProjection a ⁻¹'
      (orbitProjection a '' {x : X | ∀ t : Circle, a.act t x ∈ W})) := by
    rw [hsat]
    exact isOpen_orbitCore a hW
  exact h

instance orbitSpace_t2 [CompactSpace X] [T2Space X] : T2Space (Orbits a) := by
  constructor
  intro p q hpq
  obtain ⟨x, rfl⟩ := orbitProjection_surjective a p
  obtain ⟨y, rfl⟩ := orbitProjection_surjective a q
  have hcompact : ∀ z : X, IsCompact (Set.range fun t : Circle => a.act t z) := fun z =>
    isCompact_range (a.continuous_act.comp (continuous_id.prod_mk continuous_const))
  have hdisj : Disjoint (Set.range fun t : Circle => a.act t x)
      (Set.range fun t : Circle => a.act t y) := by
    rw [Set.disjoint_left]
    rintro z ⟨t, rfl⟩ ⟨s, hs⟩
    exact hpq (((orbitProjection_eq a x (a.act t x)).mpr ⟨t, rfl⟩).trans
      ((orbitProjection_eq a y (a.act t x)).mpr ⟨s, hs⟩).symm)
  obtain ⟨U, V, hU, hV, hxU, hyV, hUV⟩ :=
    SeparatedNhds.of_isCompact_isCompact (hcompact x) (hcompact y) hdisj
  refine ⟨_, _, isOpen_orbitImage a hU, isOpen_orbitImage a hV,
    ⟨x, fun t => hxU ⟨t, rfl⟩, rfl⟩, ⟨y, fun t => hyV ⟨t, rfl⟩, rfl⟩, ?_⟩
  rw [Set.disjoint_left]
  rintro r ⟨z, hz, rfl⟩ ⟨w, hw, hwz⟩
  obtain ⟨s, hs⟩ := (orbitProjection_eq a w z).mp hwz
  have hzU : z ∈ U := by
    have h1 := hz 1
    rwa [a.act_one] at h1
  have hzV : z ∈ V := hs ▸ hw s
  exact Set.disjoint_left.mp hUV hzU hzV

/-! ## `π_*` and `π^*` -/

variable [CompactSpace X] [T2Space X]

/-- `π⁻¹(L)` is compact for compact `L ⊆ X/S¹`. -/
theorem orbitSupport_isCompact (L : KSet (Orbits a)) : IsCompact (orbitSupport a L.1) :=
  HA.CompactCech.preimage_isCompact (orbitProjection a) L

variable (R : Type) [CommRing R]

/-- `π_*` of a module K-presheaf: `(π_*G)(L) = G(π⁻¹L)`. -/
def orbitModulePush (G : HA.CompactModule R X) : HA.CompactModule R (Orbits a) :=
  HA.directCompact (orbitProjection a) (HA.CompactCech.preimage_isCompact (orbitProjection a)) G

/-- `π_*` of a module placed in degree zero is `π_* G` placed in degree zero. -/
theorem orbitPullback_moduleKComplex (G : HA.CompactModule R X) :
    orbitPullback a R (HA.CompactCech.moduleKComplex G) (orbitSupport_isCompact a) =
      HA.CompactCech.moduleKComplex (orbitModulePush a R G) := rfl

/-- `orbitPullback` is the proper direct image `π_*` of Definition A.3.1. -/
theorem orbitPullback_eq_directK (F : HA.KComplex R X) :
    orbitPullback a R F (orbitSupport_isCompact a) =
      HA.directK (orbitProjection a) (HA.CompactCech.preimage_isCompact (orbitProjection a)) F :=
  rfl

/-- `π^* : Ȟ^q(X/S¹; π_*F) → Ȟ^q(X; F)` (Definition A.4.21). -/
def orbitCechPull (F : HA.KComplex R X)
    (hcmp : ∀ L : KSet (Orbits a), IsCompact (orbitSupport a L.1)) (q : ℤ) :
    HA.CompactCech.compactCechH (orbitPullback a R F hcmp) q →ₗ[R]
      HA.CompactCech.compactCechH F q :=
  HA.CompactCech.pullback (orbitProjection a) F q

/-! ## The canonical degree-zero identification -/

/-- `H⁰V → π_*G`: the comparison `u : V → π_*F` on `H⁰`, followed by `π_*` of the
identification `j : H⁰F → G`. -/
def orbitIdentification {V : HA.KComplex R (Orbits a)} {F : HA.KComplex R X}
    {G : HA.CompactModule R X}
    {hcmp : ∀ L : KSet (Orbits a), IsCompact (orbitSupport a L.1)}
    (u : HA.KArrow V (orbitPullback a R F hcmp))
    (j : HA.KArrow (HA.degreeZero F) (HA.CompactCech.moduleKComplex G)) :
    HA.KArrow (HA.degreeZero V) (HA.CompactCech.moduleKComplex (orbitModulePush a R G)) :=
  HA.KArrow.comp (HA.CompactCech.zeroKMap u) (orbitPullbackArrow j a hcmp)

theorem orbitIdentification_zerothMap {V : HA.KComplex R (Orbits a)} {F : HA.KComplex R X}
    {G : HA.CompactModule R X}
    {hcmp : ∀ L : KSet (Orbits a), IsCompact (orbitSupport a L.1)}
    (u : HA.KArrow V (orbitPullback a R F hcmp))
    (j : HA.KArrow (HA.degreeZero F) (HA.CompactCech.moduleKComplex G)) (L : KSet (Orbits a)) :
    VA.zerothMap (orbitIdentification a R u j) L =
      HomologicalComplex.homologyMap (u.app L) 0 ≫
        VA.zerothMap j ⟨orbitSupport a L.1, hcmp L⟩ := by
  unfold VA.zerothMap
  show (HomologicalComplex.singleObjXSelf (ComplexShape.up ℤ) 0 ((V.obj L).homology 0)).inv ≫
      ((HomologicalComplex.single (ModuleCat.{0} R) (ComplexShape.up ℤ) 0).map
          (HomologicalComplex.homologyMap (u.app L) 0) ≫
        j.app ⟨orbitSupport a L.1, hcmp L⟩).f 0 ≫
      (HomologicalComplex.singleObjXSelf (ComplexShape.up ℤ) 0
        (G.obj ⟨orbitSupport a L.1, hcmp L⟩)).hom =
    HomologicalComplex.homologyMap (u.app L) 0 ≫
      ((HomologicalComplex.singleObjXSelf (ComplexShape.up ℤ) 0
          ((F.obj ⟨orbitSupport a L.1, hcmp L⟩).homology 0)).inv ≫
        (j.app ⟨orbitSupport a L.1, hcmp L⟩).f 0 ≫
        (HomologicalComplex.singleObjXSelf (ComplexShape.up ℤ) 0
          (G.obj ⟨orbitSupport a L.1, hcmp L⟩)).hom)
  rw [HomologicalComplex.comp_f, HomologicalComplex.single_map_f_self]
  simp only [Category.assoc, Iso.inv_hom_id_assoc]
  rfl

/-- If the comparison is bijective on `H⁰` and `j` is an identification, the composite is one. -/
theorem orbitIdentification_zerothIso {V : HA.KComplex R (Orbits a)} {F : HA.KComplex R X}
    {G : HA.CompactModule R X}
    {hcmp : ∀ L : KSet (Orbits a), IsCompact (orbitSupport a L.1)}
    (u : HA.KArrow V (orbitPullback a R F hcmp))
    (j : HA.KArrow (HA.degreeZero F) (HA.CompactCech.moduleKComplex G))
    (hu : ∀ L : KSet (Orbits a),
      Function.Bijective (HomologicalComplex.homologyMap (u.app L) 0))
    (hj : VA.ZerothIso j) : VA.ZerothIso (orbitIdentification a R u j) := by
  intro L
  rw [orbitIdentification_zerothMap]
  exact (hj _).comp (hu L)

end Orbit

/-! ## The absolute comparison (8.4.9) on the homotopy colimits -/

section Absolute

variable {X : Type} [TopologicalSpace X] [CompactSpace X] [T2Space X]
  {ι : Type} [DecidableEq ι] [Fintype ι] {d : ℤ}
  {A : GA.Atlas X ι d} {C : CircleAtlas A} [CompactSpace (Orbits C.base)]
  {R : Type} [CommRing R] {h : GA.UnitsAt A.lab R}
  {hcmp : ∀ K : KSet (Orbits C.base), IsCompact (orbitSupport C.base K.1)}
  (P : CirclePartial A C R h hcmp)

/-- The intervalwise absolute comparison (8.4.9) at `K`. -/
def circleCompareAbsDiagramHom (K : KSet (Orbits C.base)) :
    HA.DiagramHom (circleAbsDiagram P K)
      (VA.absDiagram A R h ⟨orbitSupport C.base K.1, hcmp K⟩) where
  app I J _ := (P.compareAbs I J).app K
  naturality hab i l r := by
    show (circleAbsDiagram P K).map hab i l r ≫ (P.compareAbs _ _).app K =
      (P.compareAbs _ _).app K ≫
        (VA.absDiagram A R h ⟨orbitSupport C.base K.1, hcmp K⟩).map hab i l r
    rw [VA.absDiagram_map A R h ⟨orbitSupport C.base K.1, hcmp K⟩ _ _ _ _ hab i l r,
      circleAbsDiagram_map P K _ _ _ _ hab i l r, circleCompSmul, circleSmulComp,
      show (P.absTransfer l i r).app K ≫ (P.compareAbs _ _).app K =
          (P.compareAbs _ _).app K ≫
            (VA.absTransfer A R _ _ l i r).app ⟨orbitSupport C.base K.1, hcmp K⟩ from
        (congrArg (fun u : HA.KArrow _ _ => u.app K) (P.compareAbsTransfer l i r)).symm]

theorem circleCompareAbsDiagramHom_restriction {K L : KSet (Orbits C.base)} (hKL : L.1 ⊆ K.1) :
    HA.DiagramHom.comp (circleAbsDiagramHom P hKL) (circleCompareAbsDiagramHom P L) =
      HA.DiagramHom.comp (circleCompareAbsDiagramHom P K)
        (VA.absDiagramRes A R h ⟨orbitSupport C.base K.1, hcmp K⟩ ⟨orbitSupport C.base L.1, hcmp L⟩
          (fun x hx => hKL hx)) := by
  refine HA.DiagramHom.ext _ _ fun I J e => ?_
  exact (P.compareAbs I J).naturality K L hKL

/-- (8.4.9), absolute: `C^{S¹,vir}(−;A) → π_* C^vir(−;A)`. -/
def circleCompareVirtualAbs :
    HA.KArrow (circleVirtualAbs P) (orbitPullback C.base R (VA.virtualAbs A R h) hcmp) where
  app K := HA.totalMap (circleCompareAbsDiagramHom P K)
  naturality K L hKL := by
    change HA.totalMap (circleAbsDiagramHom P hKL) ≫ HA.totalMap (circleCompareAbsDiagramHom P L) =
      HA.totalMap (circleCompareAbsDiagramHom P K) ≫
        HA.totalMap (VA.absDiagramRes A R h ⟨orbitSupport C.base K.1, hcmp K⟩
          ⟨orbitSupport C.base L.1, hcmp L⟩ (fun x hx => hKL hx))
    rw [← HA.totalMap_comp, ← HA.totalMap_comp, circleCompareAbsDiagramHom_restriction]

end Absolute

end ImplicitAtlas.Full.EQ

end
