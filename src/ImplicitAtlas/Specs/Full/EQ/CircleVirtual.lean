import Mathlib
import ImplicitAtlas.Specs.PhaseOne
import ImplicitAtlas.Specs.Full.EQ.CircleAtlas
import ImplicitAtlas.Specs.Full.VA.AtlasProduct
import ImplicitAtlas.Specs.Full.VA.VirtualPresheaves
import ImplicitAtlas.Specs.Full.VA.WeightedIntervals
import ImplicitAtlas.Specs.Full.VA.TwistedPartial
import ImplicitAtlas.Specs.Full.HA.IntervalTotalization

/-!
# S¹-equivariant virtual cochains on the orbit space

Pardon, Definition 8.4.2, (8.4.7)–(8.4.16), and the diagram (8.0.3).

For an S¹-space `X` with a finite S¹-equivariant implicit atlas with boundary (`CircleAtlas C`)
the complexes `C^{S¹,vir}_•(K;A)^{IJ}`, `C^{S¹,vir}_•(K rel ∂;A)^{IJ}` (8.4.7) and
`C^{S¹,vir}_•(K;A)`, `C^{S¹,vir}_•(K rel ∂;A)` (8.4.8) are defined exactly as in
Definitions 4.2.5–4.2.6 (the VA constructions `partialRel`, `partialAbs`, `virtualRel`,
`virtualAbs` of `VA.VirtualPresheaves`), except that `C^{S¹}_{•−1}` (8.4.6, the Dress
complex `Dress.equivChain` of EQ01) replaces `C_•` in (4.2.4)–(4.2.5).  Compact sets of the
orbit space are replaced by their inverse images under `π : X → X/S¹` (`orbitSupport`), so the
complexes are K-presheaves on `X/S¹` (`KComplex R (Orbits C.base)`).

The data of (8.4.7)–(8.4.12) is packaged in the structure `CirclePartial`: the IJ-terms, the
relative-to-absolute maps (8.4.10), the transfers (8.4.12) and the comparison maps (8.4.9)
induced by the Gysin map (8.4.1), with exactly the compatibilities asserted in Def. 8.4.2.
On top of it we construct the two homotopy colimits (8.4.8) — the weighted interval colimit
`HA.totalDiagram` (Def. A.7.2, as in `VA.virtualRel`) and the K-diagram colimit
`HA.totalKDiagram` of HA08A — the maps (8.4.13), and we
package the virtual comparison maps (8.4.9) in `CircleVirtual`, and state (8.0.3) degree by degree
(`PushGysinDegreeStatement`, `PushGysinCircleStatement`)
together with the compatibility with enlargement (8.4.15)–(8.4.16) and with the exterior
product of VA08A.  Existence (`CirclePartialStatement`, `CircleVirtualStatement`) and the
homotopy K-sheaf property are propositions; they are not assumed anywhere.
-/

open CategoryTheory

noncomputable section

namespace ImplicitAtlas.Full.EQ

/-! ## Scalar multiplication on morphisms of complexes of modules -/

theorem circleSmulComp {R : Type} [CommRing R] {C D E : CochainComplex (ModuleCat.{0} R) ℤ}
    (r : R) (f : C ⟶ D) (g : D ⟶ E) : (r • f) ≫ g = r • (f ≫ g) := by
  ext q; simp

theorem circleCompSmul {R : Type} [CommRing R] {C D E : CochainComplex (ModuleCat.{0} R) ℤ}
    (r : R) (f : C ⟶ D) (g : D ⟶ E) : f ≫ (r • g) = r • (f ≫ g) := by
  ext q; simp

/-! ## Target-level definitions -/

section Target

variable {X : Type} [TopologicalSpace X]

/-- π⁻¹(K) ⊆ X for a subset `K` of the orbit space `X/S¹ = Orbits a` (π = `orbitProjection`):
compact sets of the quotient are replaced by their inverse images (Def. 8.4.2). -/
def orbitSupport (a : Rotation X) (K : Set (Orbits a)) : Set X :=
  fun x => Quot.mk (fun x y : X => ∃ t : Circle, a.act t x = y) x ∈ K

theorem mem_orbitSupport {a : Rotation X} {K : Set (Orbits a)} {x : X} :
    x ∈ orbitSupport a K ↔ Quot.mk (fun x y : X => ∃ t : Circle, a.act t x = y) x ∈ K := Iff.rfl

/-- The chain degree of `C^{S¹}_{•−1}` (8.4.6) entering the IJ-term (8.4.7) in cochain degree `q`:
`C^{S¹}_{d + dim E_A − q − 1}`, i.e. Dress total degree `d + dim E_A − q` (the degree of the
ordinary chains in (4.2.4)), with q-degree at least `1`. -/
def circleChainDegree (d : ℤ) (n : ℕ) (q : ℤ) : ℤ := d + (n : ℤ) - q - 1

/-- The shape of the canonical square (8.0.3): `f` is the S¹-equivariant pushforward `s*₋`,
`g` the comparison (induced by the Gysin map), `h` the map `π_!` (S¹ acting trivially on `E_A`)
and `l` the ordinary pushforward `s*₋`. -/
def pushGysinSquare {A B C D : Type} (f : A → B) (g : A → C) (h : B → D) (l : C → D) : Prop :=
  ∀ z, h (f z) = l (g z)

end Target

/-! ## Pullback of K-complexes along π : X → X/S¹ -/

section Pullback

variable {X : Type} [TopologicalSpace X]

/-- Replace a compact set of `X/S¹` by its inverse image: a K-complex on `X` becomes a K-complex
on the orbit space (Def. 8.4.2: "complexes of K-presheaves on X/S¹"). -/
def orbitPullback (a : Rotation X) (R : Type) [CommRing R] (F : HA.KComplex R X)
    (hcmp : ∀ K : KSet (Orbits a), IsCompact (orbitSupport a K.1)) : HA.KComplex R (Orbits a) where
  obj K := F.obj ⟨orbitSupport a K.1, hcmp K⟩
  res K L h := F.res _ _ fun x hx => h hx
  res_id K := F.res_id _
  res_comp K L M h g := F.res_comp _ _ _ _ _

/-- An arrow of K-complexes on `X` induces an arrow between the pullbacks. -/
def orbitPullbackArrow {R : Type} [CommRing R] {F G : HA.KComplex R X} (u : HA.KArrow F G)
    (a : Rotation X) (hcmp : ∀ K : KSet (Orbits a), IsCompact (orbitSupport a K.1)) :
    HA.KArrow (orbitPullback a R F hcmp) (orbitPullback a R G hcmp) where
  app K := u.app ⟨orbitSupport a K.1, hcmp K⟩
  naturality K L h := u.naturality _ _ fun x hx => h hx

end Pullback

/-! ## Def. 8.4.2 (8.4.7)–(8.4.12): the S¹-equivariant IJ-terms and their structure maps -/

section CirclePartial

variable {X : Type} [TopologicalSpace X] [CompactSpace X] [T2Space X]
  {ι : Type} [DecidableEq ι] [Fintype ι] {d : ℤ}

/-- The full orbit space `X/S¹`, as a compact set. -/
def fullOrbitSupport (a : Rotation X) [CompactSpace (Orbits a)] : KSet (Orbits a) :=
  ⟨Set.univ, isCompact_univ⟩

/-- Def. 8.4.2, (8.4.7)–(8.4.12).  The S¹-equivariant virtual cochain complexes of the circle
atlas `C`, as complexes of K-presheaves on `X/S¹` (compact sets replaced by `π⁻¹(K)`).

* `rel I J` is `C^{S¹,vir}_•(− rel ∂;A)^{IJ}` and `abs I J` is `C^{S¹,vir}_•(−;A)^{IJ}` of (8.4.7):
the construction of Def. 4.2.5, (4.2.4)–(4.2.5), i.e. of `VA.partialRel`/`VA.partialAbs`, with the
chains `C_{d+dimE_A−•}(X_{I,J,A}, X_{I,J,A} \ X^K_{I,J,A})` replaced by
`C^{S¹}_{d+dimE_A−•−1}(X_{I,J,A}, X_{I,J,A} \ X^K_{I,J,A})` (chain degree `circleChainDegree`),
on the `S¹`-space `X_{I,J,A} = VA.deform A I J` with the rotation `C.deformRotation I J`
(which commutes with `Γ_A` by `deform_commutes`), with the same twisted coefficients `o^∨_{E_A}`
and the same `Γ_A`-invariants.  The order normalisation `(#Γ_{J\J'})⁻¹` of (4.2.9) is applied
below through `VA.weightRight`.
* `incl I J` is (8.4.10), `relTransfer`/`absTransfer` are (8.4.12) for `I ≤ I' ≤ J' ≤ J`.
* `compareRel`/`compareAbs` are the comparison maps (8.4.9) with the ordinary virtual cochains
`VA.partialRel`/`VA.partialAbs` (pulled back to `X/S¹`), induced by the Gysin map (8.4.1).
* `minus` is `s*₋ C^{S¹}_{−•−1}(E;A)` and `push I J` is (8.4.11). -/
structure CirclePartial (A : GA.Atlas X ι d) (C : CircleAtlas A) [CompactSpace (Orbits C.base)]
    (R : Type) [CommRing R] (h : GA.UnitsAt A.lab R)
    (hcmp : ∀ K : KSet (Orbits C.base), IsCompact (orbitSupport C.base K.1)) where
  /-- (8.4.7): `C^{S¹,vir}_•(− rel ∂;A)^{IJ}`. -/
  rel (I J : Finset ι) : HA.KComplex R (Orbits C.base)
  /-- (8.4.7): `C^{S¹,vir}_•(−;A)^{IJ}`. -/
  abs (I J : Finset ι) : HA.KComplex R (Orbits C.base)
  /-- (8.4.10): `C^{S¹,vir}(− rel ∂;A)^{IJ} → C^{S¹,vir}(−;A)^{IJ}`. -/
  incl (I J : Finset ι) : HA.KArrow (rel I J) (abs I J)
  /-- (8.4.12): `C^{S¹,vir}(− rel ∂;A)^{IJ} → C^{S¹,vir}(− rel ∂;A)^{I'J'}` for `I ≤ I' ≤ J' ≤ J`. -/
  relTransfer {I J I' J' : Finset ι} (a : I ≤ I') (b : I' ≤ J') (c : J' ≤ J) :
      HA.KArrow (rel I J) (rel I' J')
  /-- (8.4.12): the absolute version. -/
  absTransfer {I J I' J' : Finset ι} (a : I ≤ I') (b : I' ≤ J') (c : J' ≤ J) :
      HA.KArrow (abs I J) (abs I' J')
  relTransfer_id (I J : Finset ι) (e : I ≤ J) (K : KSet (Orbits C.base)) (a : I ≤ I) (c : J ≤ J) :
      (relTransfer a e c).app K = 𝟙 ((rel I J).obj K)
  absTransfer_id (I J : Finset ι) (e : I ≤ J) (K : KSet (Orbits C.base)) (a : I ≤ I) (c : J ≤ J) :
      (absTransfer a e c).app K = 𝟙 ((abs I J).obj K)
  relTransfer_comp (K : KSet (Orbits C.base)) {I J I' J' I'' J'' : Finset ι}
      (a : I ≤ I') (b : I' ≤ J') (c : J' ≤ J) (a' : I' ≤ I'') (b' : I'' ≤ J'') (c' : J'' ≤ J') :
      (relTransfer a b c).app K ≫ (relTransfer a' b' c').app K = (relTransfer (a.trans a') b' (c'.trans c)).app K
  absTransfer_comp (K : KSet (Orbits C.base)) {I J I' J' I'' J'' : Finset ι}
      (a : I ≤ I') (b : I' ≤ J') (c : J' ≤ J) (a' : I' ≤ I'') (b' : I'' ≤ J'') (c' : J'' ≤ J') :
      (absTransfer a b c).app K ≫ (absTransfer a' b' c').app K = (absTransfer (a.trans a') b' (c'.trans c)).app K
  /-- (8.4.10) is compatible with (8.4.12). -/
  incl_transfer {I J I' J' : Finset ι} (a : I ≤ I') (b : I' ≤ J') (c : J' ≤ J) :
      HA.KArrow.comp (incl I J) (absTransfer a b c) = HA.KArrow.comp (relTransfer a b c) (incl I' J')
  /-- (8.4.9): comparison with `VA.partialRel A R I J` on `π⁻¹(K)`. -/
  compareRel (I J : Finset ι) :
      HA.KArrow (rel I J) (orbitPullback C.base R (VA.partialRel A R I J) hcmp)
  /-- (8.4.9): comparison with `VA.partialAbs A R I J` on `π⁻¹(K)`. -/
  compareAbs (I J : Finset ι) :
      HA.KArrow (abs I J) (orbitPullback C.base R (VA.partialAbs A R I J) hcmp)
  /-- (8.4.9) is compatible with (8.4.10). -/
  compareIncl (I J : Finset ι) :
      HA.KArrow.comp (incl I J) (compareAbs I J) =
        HA.KArrow.comp (compareRel I J) (orbitPullbackArrow (VA.partialIncl A R I J) C.base hcmp)
  /-- (8.4.9) is compatible with (8.4.12). -/
  compareRelTransfer {I J I' J' : Finset ι} (a : I ≤ I') (b : I' ≤ J') (c : J' ≤ J) :
      HA.KArrow.comp (compareRel I J) (orbitPullbackArrow (VA.relTransfer A R I J a b c) C.base hcmp) =
        HA.KArrow.comp (relTransfer a b c) (compareRel I' J')
  /-- (8.4.9) is compatible with (8.4.12), absolute version. -/
  compareAbsTransfer {I J I' J' : Finset ι} (a : I ≤ I') (b : I' ≤ J') (c : J' ≤ J) :
      HA.KArrow.comp (compareAbs I J) (orbitPullbackArrow (VA.absTransfer A R I J a b c) C.base hcmp) =
        HA.KArrow.comp (absTransfer a b c) (compareAbs I' J')
  /-- `C^{S¹}_•(E;A)`: the obstruction chains `VA.vectorChains R A.lab Finset.univ` with the
  equivariant chains `C^{S¹}_{•−1}` of (8.4.6) in place of `C_•`; its regrading by
  `HA.regradeFunctor R (d + dimE)` is `s*₋ C^{S¹}_{−•−1}(E;A)` (cochain degree `q` ↔ chain
  degree `dimE_A − q − 1`). -/
  minus : ChainComplex (ModuleCat.{0} R) ℕ
  /-- (8.4.11): `C^{S¹,vir}_{d+•}(X rel ∂;A)^{IJ} → s*₋ C^{S¹}_{−•−1}(E;A)`. -/
  push (I J : Finset ι) : (rel I J).obj (fullOrbitSupport C.base) ⟶
      (HA.regradeFunctor R (d + (GA.dimE A.lab Finset.univ : ℤ))).obj minus
  /-- (8.4.11) is compatible with (8.4.12). -/
  push_transfer {I J I' J' : Finset ι} (a : I ≤ I') (b : I' ≤ J') (c : J' ≤ J) :
      (relTransfer a b c).app (fullOrbitSupport C.base) ≫ push I' J' = push I J

variable (A : GA.Atlas X ι d) (C : CircleAtlas A) [CompactSpace (Orbits C.base)]
  (R : Type) [CommRing R] (h : GA.UnitsAt A.lab R)
  (hcmp : ∀ K : KSet (Orbits C.base), IsCompact (orbitSupport C.base K.1))

/-- The homotopy colimit of the IJ-terms, Def. 8.4.2 (8.4.8), exists. -/
def CirclePartialStatement : Prop := Nonempty (CirclePartial A C R h hcmp)

end CirclePartial

section Virtual

variable {X : Type} [TopologicalSpace X] [CompactSpace X] [T2Space X]
  {ι : Type} [DecidableEq ι] [Fintype ι] {d : ℤ}
  {A : GA.Atlas X ι d} {C : CircleAtlas A} [CompactSpace (Orbits C.base)]
  {R : Type} [CommRing R] {h : GA.UnitsAt A.lab R}
  {hcmp : ∀ K : KSet (Orbits C.base), IsCompact (orbitSupport C.base K.1)}
  (P : CirclePartial A C R h hcmp)

/-! ### The interval diagrams of the IJ-terms -/

/-- Scaling an arrow of K-complexes by a scalar (the weight `(#Γ_{J\J'})⁻¹`). -/
def scaleKArrow (r : R) {F G : HA.KComplex R (Orbits C.base)} (u : HA.KArrow F G) : HA.KArrow F G where
  app K := r • u.app K
  naturality K L h := by
    rw [circleSmulComp, circleCompSmul, ← u.naturality K L h]

/-- The raw interval diagram at `K` of the relative S¹ IJ-terms (maps of (8.4.12), unweighted). -/
def circleRawRelDiagram (K : KSet (Orbits C.base)) : HA.Diagram R (Finset ι) where
  obj I J _ := (P.rel I J).obj K
  map {_ J _ J'} _ e' a b := (P.relTransfer a e' b).app K
  map_id {_ _} e := P.relTransfer_id _ _ e K _ _
  map_comp {_ _ _ _ _ _} _ e' e'' a b c f := P.relTransfer_comp K a e' b c e'' f

/-- The raw interval diagram at `K` of the absolute S¹ IJ-terms. -/
def circleRawAbsDiagram (K : KSet (Orbits C.base)) : HA.Diagram R (Finset ι) where
  obj I J _ := (P.abs I J).obj K
  map {_ J _ J'} _ e' a b := (P.absTransfer a e' b).app K
  map_id {_ _} e := P.absTransfer_id _ _ e K _ _
  map_comp {_ _ _ _ _ _} _ e' e'' a b c f := P.absTransfer_comp K a e' b c e'' f

/-- (8.4.8) with the normalisation of (4.2.9): the weighted interval diagram at `K`. -/
def circleRelDiagram (K : KSet (Orbits C.base)) : HA.Diagram R (Finset ι) :=
  VA.weightRight A.lab R h (circleRawRelDiagram P K)

/-- (8.4.8) with the normalisation of (4.2.9): the weighted interval diagram at `K`, absolute. -/
def circleAbsDiagram (K : KSet (Orbits C.base)) : HA.Diagram R (Finset ι) :=
  VA.weightRight A.lab R h (circleRawAbsDiagram P K)

theorem circleRelDiagram_obj (K : KSet (Orbits C.base)) (I J : Finset ι) (e : I ≤ J) :
    (circleRelDiagram P K).obj I J e = (P.rel I J).obj K := rfl

theorem circleAbsDiagram_obj (K : KSet (Orbits C.base)) (I J : Finset ι) (e : I ≤ J) :
    (circleAbsDiagram P K).obj I J e = (P.abs I J).obj K := rfl

theorem circleRelDiagram_map (K : KSet (Orbits C.base)) (I J I' J' : Finset ι)
    (e : I ≤ J) (e' : I' ≤ J') (a : I ≤ I') (b : J' ≤ J) :
    (circleRelDiagram P K).map e e' a b =
      VA.transitionWeight A.lab R h J J' • (P.relTransfer a e' b).app K := rfl

theorem circleAbsDiagram_map (K : KSet (Orbits C.base)) (I J I' J' : Finset ι)
    (e : I ≤ J) (e' : I' ≤ J') (a : I ≤ I') (b : J' ≤ J) :
    (circleAbsDiagram P K).map e e' a b =
      VA.transitionWeight A.lab R h J J' • (P.absTransfer a e' b).app K := rfl

/-! ### The homotopy colimits (8.4.8) as K-complexes on `X/S¹` -/

/-- Restriction of the weighted relative diagram from `K` to `L`. -/
def circleRelDiagramHom {K L : KSet (Orbits C.base)} (hKL : L.1 ⊆ K.1) :
    HA.DiagramHom (circleRelDiagram P K) (circleRelDiagram P L) where
  app I J _ := (P.rel I J).res K L hKL
  naturality hab i l r := by
    dsimp only
    rw [circleRelDiagram_map P K _ _ _ _ hab i l r, circleRelDiagram_map P L _ _ _ _ hab i l r,
      circleCompSmul, circleSmulComp, ← (P.relTransfer l i r).naturality K L hKL]

/-- Restriction of the weighted absolute diagram from `K` to `L`. -/
def circleAbsDiagramHom {K L : KSet (Orbits C.base)} (hKL : L.1 ⊆ K.1) :
    HA.DiagramHom (circleAbsDiagram P K) (circleAbsDiagram P L) where
  app I J _ := (P.abs I J).res K L hKL
  naturality hab i l r := by
    dsimp only
    rw [circleAbsDiagram_map P K _ _ _ _ hab i l r, circleAbsDiagram_map P L _ _ _ _ hab i l r,
      circleCompSmul, circleSmulComp, ← (P.absTransfer l i r).naturality K L hKL]

theorem circleRelDiagramHom_id (K : KSet (Orbits C.base)) :
    circleRelDiagramHom P (Set.Subset.refl K.1) = HA.DiagramHom.id (circleRelDiagram P K) := by
  refine HA.DiagramHom.ext _ _ fun I J e => ?_
  exact (P.rel I J).res_id K

theorem circleAbsDiagramHom_id (K : KSet (Orbits C.base)) :
    circleAbsDiagramHom P (Set.Subset.refl K.1) = HA.DiagramHom.id (circleAbsDiagram P K) := by
  refine HA.DiagramHom.ext _ _ fun I J e => ?_
  exact (P.abs I J).res_id K

theorem circleRelDiagramHom_comp {K L M : KSet (Orbits C.base)} (hk : L.1 ⊆ K.1) (hm : M.1 ⊆ L.1) :
    HA.DiagramHom.comp (circleRelDiagramHom P hk) (circleRelDiagramHom P hm) =
      circleRelDiagramHom P (hm.trans hk) := by
  refine HA.DiagramHom.ext _ _ fun I J e => ?_
  exact (P.rel I J).res_comp K L M hk hm

theorem circleAbsDiagramHom_comp {K L M : KSet (Orbits C.base)} (hk : L.1 ⊆ K.1) (hm : M.1 ⊆ L.1) :
    HA.DiagramHom.comp (circleAbsDiagramHom P hk) (circleAbsDiagramHom P hm) =
      circleAbsDiagramHom P (hm.trans hk) := by
  refine HA.DiagramHom.ext _ _ fun I J e => ?_
  exact (P.abs I J).res_comp K L M hk hm

/-- Def. 8.4.2 (8.4.8): `C^{S¹,vir}_•(− rel ∂;A)`, the homotopy colimit of the weighted interval
diagram (Def. A.7.2, `HA.totalDiagram`), as a K-complex on `X/S¹`. -/
def circleVirtualRel : HA.KComplex R (Orbits C.base) where
  obj K := HA.totalDiagram (circleRelDiagram P K)
  res K L hKL := HA.totalMap (circleRelDiagramHom P hKL)
  res_id K := by
    dsimp only
    rw [circleRelDiagramHom_id]
    exact HA.totalMap_id (circleRelDiagram P K)
  res_comp K L M hKL hLM := by
    dsimp only
    rw [← HA.totalMap_comp, circleRelDiagramHom_comp]

/-- Def. 8.4.2 (8.4.8): `C^{S¹,vir}_•(−;A)`, the absolute homotopy colimit. -/
def circleVirtualAbs : HA.KComplex R (Orbits C.base) where
  obj K := HA.totalDiagram (circleAbsDiagram P K)
  res K L hKL := HA.totalMap (circleAbsDiagramHom P hKL)
  res_id K := by
    dsimp only
    rw [circleAbsDiagramHom_id]
    exact HA.totalMap_id (circleAbsDiagram P K)
  res_comp K L M hKL hLM := by
    dsimp only
    rw [← HA.totalMap_comp, circleAbsDiagramHom_comp]

theorem circleVirtualRel_obj (K : KSet (Orbits C.base)) :
    (circleVirtualRel P).obj K = HA.totalDiagram (circleRelDiagram P K) := rfl

theorem circleVirtualAbs_obj (K : KSet (Orbits C.base)) :
    (circleVirtualAbs P).obj K = HA.totalDiagram (circleAbsDiagram P K) := rfl

/-! ### (8.4.13): relative to absolute on the homotopy colimits -/

/-- The intervalwise relative-to-absolute map (8.4.10) at `K`. -/
def circleInclDiagramHom (K : KSet (Orbits C.base)) :
    HA.DiagramHom (circleRelDiagram P K) (circleAbsDiagram P K) where
  app I J _ := (P.incl I J).app K
  naturality hab i l r := by
    rw [circleRelDiagram_map P K _ _ _ _ hab i l r, circleAbsDiagram_map P K _ _ _ _ hab i l r,
      circleCompSmul, circleSmulComp,
      show (P.relTransfer l i r).app K ≫ (P.incl _ _).app K =
          (P.incl _ _).app K ≫ (P.absTransfer l i r).app K from
        (congrArg (fun u : HA.KArrow _ _ => u.app K) (P.incl_transfer l i r)).symm]

theorem circleInclDiagramHom_restriction {K L : KSet (Orbits C.base)} (hKL : L.1 ⊆ K.1) :
    HA.DiagramHom.comp (circleRelDiagramHom P hKL) (circleInclDiagramHom P L) =
      HA.DiagramHom.comp (circleInclDiagramHom P K) (circleAbsDiagramHom P hKL) := by
  refine HA.DiagramHom.ext _ _ fun I J e => ?_
  exact (P.incl I J).naturality K L hKL

/-- (8.4.13): `C^{S¹,vir}(− rel ∂;A) → C^{S¹,vir}(−;A)`. -/
def circleVirtualIncl : HA.KArrow (circleVirtualRel P) (circleVirtualAbs P) where
  app K := HA.totalMap (circleInclDiagramHom P K)
  naturality K L hKL := by
    change HA.totalMap (circleRelDiagramHom P hKL) ≫ HA.totalMap (circleInclDiagramHom P L) =
      HA.totalMap (circleInclDiagramHom P K) ≫ HA.totalMap (circleAbsDiagramHom P hKL)
    rw [← HA.totalMap_comp, ← HA.totalMap_comp, circleInclDiagramHom_restriction]

/-! ### The comparison maps (8.4.9) on the homotopy colimits -/

/-- The ordinary weighted relative diagram `VA.relDiagram A R h` at the inverse image of `K`. -/
def circleOrdinaryRelDiagram (K : KSet (Orbits C.base)) : HA.Diagram R (Finset ι) :=
  VA.relDiagram A R h ⟨orbitSupport C.base K.1, hcmp K⟩

/-- The intervalwise comparison (8.4.9) at `K`. -/
def circleCompareRelDiagramHom (K : KSet (Orbits C.base)) :
    HA.DiagramHom (circleRelDiagram P K) (circleOrdinaryRelDiagram (h := h) (hcmp := hcmp) K) where
  app I J _ := (P.compareRel I J).app K
  naturality hab i l r := by
    show (circleRelDiagram P K).map hab i l r ≫ (P.compareRel _ _).app K =
      (P.compareRel _ _).app K ≫
        (VA.relDiagram A R h ⟨orbitSupport C.base K.1, hcmp K⟩).map hab i l r
    rw [VA.relDiagram_map A R h ⟨orbitSupport C.base K.1, hcmp K⟩ _ _ _ _ hab i l r,
      circleRelDiagram_map P K _ _ _ _ hab i l r, circleCompSmul, circleSmulComp,
      show (P.relTransfer l i r).app K ≫ (P.compareRel _ _).app K =
          (P.compareRel _ _).app K ≫
            (VA.relTransfer A R _ _ l i r).app ⟨orbitSupport C.base K.1, hcmp K⟩ from
        (congrArg (fun u : HA.KArrow _ _ => u.app K) (P.compareRelTransfer l i r)).symm]

theorem circleCompareRelDiagramHom_restriction {K L : KSet (Orbits C.base)} (hKL : L.1 ⊆ K.1) :
    HA.DiagramHom.comp (circleRelDiagramHom P hKL) (circleCompareRelDiagramHom P L) =
      HA.DiagramHom.comp (circleCompareRelDiagramHom P K)
        (VA.relDiagramRes A R h ⟨orbitSupport C.base K.1, hcmp K⟩ ⟨orbitSupport C.base L.1, hcmp L⟩
          (fun x hx => hKL hx)) := by
  refine HA.DiagramHom.ext _ _ fun I J e => ?_
  exact (P.compareRel I J).naturality K L hKL


/-! ### The second homotopy colimit: the K-diagram of HA08A -/

/-- The structure maps (8.4.12) with the normalisation of (4.2.9), as an arrow of K-complexes:
its component at `K` is the map of the weighted interval diagram `circleRelDiagram P K`. -/
def circleWeightedRelArrow {a b c d : Finset ι} (h : a ≤ b) (i : c ≤ d) (l : a ≤ c) (r : d ≤ b) :
    HA.KArrow (P.rel a b) (P.rel c d) where
  app K := (circleRelDiagram P K).map h i l r
  naturality K L hKL := ((circleRelDiagramHom P hKL).naturality h i l r).symm

/-- (8.4.8) through `HA.KDiagram`: the weighted diagram `K ↦ ((I,J) ↦ C^{S¹,vir}(K rel ∂;A)^{IJ})`,
with structure maps `(#Γ_{J\J'})⁻¹` times (8.4.12). -/
def circleWeightedRelKDiagram : HA.KDiagram R (Orbits C.base) (Finset ι) where
  obj a b _ := P.rel a b
  map h i l r := circleWeightedRelArrow P h i l r
  map_id K {a b} h := (circleRelDiagram P K).map_id h
  map_comp K {a b c d e f} h i j l r l' r' := (circleRelDiagram P K).map_comp h i j l r l' r'

/-- `HA.totalKDiagram` (HA08A) of the weighted K-diagram: the second model of (8.4.8). -/
def circleVirtualRelK : HA.KComplex R (Orbits C.base) :=
  HA.totalKDiagram (circleWeightedRelKDiagram P)

/-- The two homotopy colimit models of (8.4.8) agree on objects. -/
theorem circleVirtualRelK_obj (K : KSet (Orbits C.base)) :
    (circleVirtualRelK P).obj K = HA.totalDiagram (circleRelDiagram P K) := rfl

/-! ### (8.4.14) and the virtual data -/

/-- The virtual-level data of Def. 8.4.2 for a `CirclePartial P`. -/
structure CircleVirtual (P : CirclePartial A C R h hcmp) where
  /-- (8.4.14): `C^{S¹,vir}_{d+•}(X rel ∂;A) → s*₋ C^{S¹}_{−•−1}(E;A)`. -/
  pushVirtual : (circleVirtualRel P).obj (fullOrbitSupport C.base) ⟶
      (HA.regradeFunctor R (d + (GA.dimE A.lab Finset.univ : ℤ))).obj P.minus
  /-- (8.4.14) is the homotopy colimit of (8.4.11): compatibility on the vertices of the bar
  construction (`HA.vertexIncl`). -/
  pushVirtual_vertex (s : Finset ι) :
      HA.vertexIncl (circleRelDiagram P (fullOrbitSupport C.base)) s ≫ pushVirtual = P.push s s
  /-- (8.4.9) for the homotopy colimits (8.4.8): comparison of `C^{S¹,vir}(− rel ∂;A)` with
  `VA.virtualRel A R h` pulled back to `X/S¹`. -/
  compareVirtualRel : HA.KArrow (circleVirtualRel P) (orbitPullback C.base R (VA.virtualRel A R h) hcmp)
  /-- (8.4.9) on the homotopy colimits (8.4.8) is induced by (8.4.9) on the IJ-terms. -/
  compareVirtualRel_app (K : KSet (Orbits C.base)) :
      compareVirtualRel.app K = HA.totalMap (circleCompareRelDiagramHom P K)

/-- (8.4.14) and (8.4.9) on the homotopy colimits exist. -/
def CircleVirtualStatement (P : CirclePartial A C R h hcmp) : Prop :=
  Nonempty (CircleVirtual P)

end Virtual

/-! ## (8.0.3) and the compatibility statements -/

section Statements

variable (R : Type) [CommRing R]

/-- (8.0.3) in cochain degree `q`: the square
`C^{S¹,vir}_{d+q}(X rel ∂;A) → C^{S¹}_{dimE_A−q−1}(E_A,E_A\0;o^∨_{E_A})^{Γ_A}`,
`C^vir_{d+q}(X rel ∂;A) → C_{dimE_A−q}(E_A,E_A\0;o^∨_{E_A})^{Γ_A}` commutes. -/
def PushGysinDegreeStatement {Sc Tc Uc Vc : CochainComplex (ModuleCat.{0} R) ℤ}
    (top : Sc ⟶ Tc) (left : Sc ⟶ Uc) (right : Tc ⟶ Vc) (bottom : Uc ⟶ Vc) (q : ℤ) : Prop :=
  pushGysinSquare (top.f q).hom (left.f q).hom (right.f q).hom (bottom.f q).hom

/-- (8.0.3): the canonical diagram commutes in every degree. -/
def PushGysinStatement {Sc Tc Uc Vc : CochainComplex (ModuleCat.{0} R) ℤ}
    (top : Sc ⟶ Tc) (left : Sc ⟶ Uc) (right : Tc ⟶ Vc) (bottom : Uc ⟶ Vc) : Prop :=
  ∀ q, PushGysinDegreeStatement R top left right bottom q

theorem pushGysinDegreeStatement_iff {Sc Tc Uc Vc : CochainComplex (ModuleCat.{0} R) ℤ}
    (top : Sc ⟶ Tc) (left : Sc ⟶ Uc) (right : Tc ⟶ Vc) (bottom : Uc ⟶ Vc) (q : ℤ) :
    PushGysinDegreeStatement R top left right bottom q ↔
      ∀ z, (right.f q).hom ((top.f q).hom z) = (bottom.f q).hom ((left.f q).hom z) := Iff.rfl

theorem pushGysinStatement_iff {Sc Tc Uc Vc : CochainComplex (ModuleCat.{0} R) ℤ}
    (top : Sc ⟶ Tc) (left : Sc ⟶ Uc) (right : Tc ⟶ Vc) (bottom : Uc ⟶ Vc) :
    PushGysinStatement R top left right bottom ↔
      ∀ (q : ℤ) (z), (right.f q).hom ((top.f q).hom z) = (bottom.f q).hom ((left.f q).hom z) := Iff.rfl

variable {X : Type} [TopologicalSpace X] [CompactSpace X] [T2Space X]
  {ι : Type} [DecidableEq ι] [Fintype ι] {d : ℤ}
  {A : GA.Atlas X ι d} {C : CircleAtlas A} [CompactSpace (Orbits C.base)]
  {h : GA.UnitsAt A.lab R}
  {hcmp : ∀ K : KSet (Orbits C.base), IsCompact (orbitSupport C.base K.1)}
  {P : CirclePartial A C R h hcmp}

/-- (8.0.3) for the circle atlas `C`: `π_!` (S¹ acts trivially on `E_A`), the ordinary virtual
pushforward `s*₋`, the S¹-equivariant pushforward (8.4.14) and the comparison (8.4.9)/(8.0.2). -/
def PushGysinCircleStatement (v : CircleVirtual P)
    (piBang : P.minus ⟶ VA.vectorChains R A.lab Finset.univ)
    (pushOrd : (orbitPullback C.base R (VA.virtualRel A R h) hcmp).obj (fullOrbitSupport C.base) ⟶
      (HA.regradeFunctor R (d + (GA.dimE A.lab Finset.univ : ℤ))).obj (VA.vectorChains R A.lab Finset.univ)) :
    Prop :=
  PushGysinStatement R v.pushVirtual (v.compareVirtualRel.app (fullOrbitSupport C.base))
    ((HA.regradeFunctor R (d + (GA.dimE A.lab Finset.univ : ℤ))).map piBang) pushOrd

/-- The S¹-equivariant pushforward is compatible with the comparison (8.4.9) and the ordinary
pushforward (8.0.3), degree by degree, as an unfolding of `PushGysinCircleStatement`. -/
theorem pushGysinCircleStatement_iff (v : CircleVirtual P)
    (piBang : P.minus ⟶ VA.vectorChains R A.lab Finset.univ)
    (pushOrd : (orbitPullback C.base R (VA.virtualRel A R h) hcmp).obj (fullOrbitSupport C.base) ⟶
      (HA.regradeFunctor R (d + (GA.dimE A.lab Finset.univ : ℤ))).obj (VA.vectorChains R A.lab Finset.univ)) :
    PushGysinCircleStatement R v piBang pushOrd ↔
      ∀ (q : ℤ) (z), (((HA.regradeFunctor R (d + (GA.dimE A.lab Finset.univ : ℤ))).map piBang).f q).hom
          ((v.pushVirtual.f q).hom z) =
        (pushOrd.f q).hom (((v.compareVirtualRel.app (fullOrbitSupport C.base)).f q).hom z) :=
  Iff.rfl

/-- Degree range forced by (8.4.7): `C^{S¹,vir}(K rel ∂;A)^{IJ}` in cochain degree `q` is built from
chains of degree `circleChainDegree d dimE_A q`, so it vanishes when that degree is negative. -/
def CircleDegreeShapeStatement (P : CirclePartial A C R h hcmp) : Prop :=
  ∀ (I J : Finset ι) (K : KSet (Orbits C.base)) (q : ℤ),
      circleChainDegree d (GA.dimE A.lab Finset.univ) q < 0 →
      ∀ z : ((P.rel I J).obj K).X q, z = 0

/-- The homotopy K-sheaf property (Appendix A.7) of the S¹-equivariant virtual cochains on `X/S¹`. -/
def CircleHomotopyKStatement (P : CirclePartial A C R h hcmp) : Prop :=
  HA.homK (circleVirtualRel P) ∧ HA.homK (circleVirtualAbs P)

/- Compatibility of the S¹-equivariant pushforward with the vertex inclusions (8.4.11) is the
proposition-valued field `pushVirtual_vertex` of `CircleVirtual`; its degree-wise form enters
`PushGysinCircleStatement` below for (8.0.3). -/

/-- Compatibility of the enlargement maps (8.4.15)–(8.4.16) (S¹-equivariant) with the ordinary
enlargement maps (4.2.13)–(4.2.14) through the comparison (8.4.9): the square
`V₁ ⊗ W → V₂`, `O₁ ⊗ W → O₂` commutes, where `compare₁ : V₁ → O₁`, `compare₂ : V₂ → O₂` are
comparisons of (8.4.9)/(8.0.2) and `W` carries `C_{−•}(E;A'\A)` (`VA.vectorMinus R A.lab (univ \ A'\A)`). -/
def CircleEnlargementCompatibilityStatement {V₁ V₂ W O₁ O₂ : CochainComplex (ModuleCat.{0} R) ℤ}
    (compare₁ : V₁ ⟶ O₁) (compare₂ : V₂ ⟶ O₂) (ext : HA.tensorCx V₁ W ⟶ V₂)
    (extOrd : HA.tensorCx O₁ W ⟶ O₂) : Prop :=
  HA.tensorMap compare₁ (𝟙 W) ≫ extOrd = ext ≫ compare₂

/-- Project interface for a product compatibility square through the specified comparison maps.
The actual bottom input map is the tensor of the two given comparisons. Pardon
(8.4.2)–(8.4.4) provides the one-sided product with ordinary chains (where the second
comparison is the identity); this general diagram predicate does not assert that a product
of two equivariant virtual complexes has been constructed. -/
def CircleProductCompatibilityStatement {V₁ V₂ V₁₂ O₁ O₂ O₁₂ : CochainComplex (ModuleCat.{0} R) ℤ}
    (compare₁ : V₁ ⟶ O₁) (compare₂ : V₂ ⟶ O₂) (compare₁₂ : V₁₂ ⟶ O₁₂)
    (ez : HA.tensorCx V₁ V₂ ⟶ V₁₂) (e : HA.tensorCx O₁ O₂ ⟶ O₁₂) : Prop :=
  HA.tensorMap compare₁ compare₂ ≫ e = ez ≫ compare₁₂

end Statements

end ImplicitAtlas.Full.EQ

end
