import Mathlib
import ImplicitAtlas.Specs.Full.GA.OrientationExistence
import ImplicitAtlas.Specs.Full.GA.BoundaryRestriction
import ImplicitAtlas.Impl.Full.GA.QuotientFootprints.Basic

/-!
# Edge transport and independence of the lift (Pardon Def. 4.1.3, (A.6.3))

`edgeLine` identifies the interior chart line of `A` at a boundary point with the chart line
of the boundary atlas (through the order swap of the two boundary hypersurfaces, one degree
lower).  `viaEdge` transports an orientation along an edge, and `edgeOrbit` shows the transport
does not depend on the chosen lift of the base point to a chart.
-/

open CategoryTheory TopologicalSpace

noncomputable section
namespace ImplicitAtlas.Full.GA

set_option maxHeartbeats 12000000
set_option synthInstance.maxHeartbeats 2000000

variable {X : Type} [TopologicalSpace X] {R : Type} [CommRing R]

namespace Impl.BoundaryExact

section PointMap

variable {Y Z : Type} [TopologicalSpace Y] [TopologicalSpace Z]

variable {S : Type} [CommRing S]

/-- `eqToHom` on elements is transport along the equality of carriers. -/
theorem pointMap_comp' (x : X) (y : Y) (z : Z) (n : ℕ) (f : C(X, Y)) (g : C(Y, Z))
    (hf : Set.MapsTo f {x}ᶜ {y}ᶜ) (hg : Set.MapsTo g {y}ᶜ {z}ᶜ) :
    (HA.pointMap R y z n g hg).comp (HA.pointMap R x y n f hf)
      = HA.pointMap R x z n (g.comp f) (hg.comp hf) := by
  unfold HA.pointMap
  rw [← HA.pairMap_comp, HomologicalComplex.homologyMap_comp]
  rfl

theorem pointMap_comp_apply' (x : X) (y : Y) (z : Z) (n : ℕ) (f : C(X, Y)) (g : C(Y, Z))
    (hf : Set.MapsTo f {x}ᶜ {y}ᶜ) (hg : Set.MapsTo g {y}ᶜ {z}ᶜ) (a : HA.pointH R x n) :
    HA.pointMap R y z n g hg (HA.pointMap R x y n f hf a)
      = HA.pointMap R x z n (g.comp f) (hg.comp hf) a := by
  show ((HA.pointMap R y z n g hg).comp (HA.pointMap R x y n f hf)) a = _
  rw [pointMap_comp']

theorem pointMap_congr' (x : X) (y : Y) (n : ℕ) {f g : C(X, Y)} (h : f = g)
    (hf : Set.MapsTo f {x}ᶜ {y}ᶜ) (hg : Set.MapsTo g {x}ᶜ {y}ᶜ) :
    HA.pointMap R x y n f hf = HA.pointMap R x y n g hg := by
  subst h
  rfl

/-- Pointwise transport along an equality of degrees of a point homology. -/
def castPt {Y : Type} [TopologicalSpace Y] (S : Type) [CommRing S] (x : Y) {k' k : ℕ}
    (hk : k' = k) (v : ↥(HA.pointH S x k')) : ↥(HA.pointH S x k) :=
  Eq.mpr (congrArg (fun n => ↥(HA.pointH S x n)) hk.symm) v

theorem pointMap_deg' (x : X) (y : Y) {k' k : ℕ} (hk : k' = k) (f : C(X, Y))
    (hf : Set.MapsTo f {x}ᶜ {y}ᶜ) (v : ↥(HA.pointH R x k')) :
    HA.pointMap R x y k f hf (castPt R x hk v) = castPt R y hk (HA.pointMap R x y k' f hf v) := by
  subst hk
  rfl


/-- Pushing an element cast through a casted linear equivalence: domain cast. -/
theorem coe_mpr_domain {S : Type} [CommRing S] {L L' L'' : ModuleCat S}
    (h : L = L') (E : ↥L' ≃ₗ[S] ↥L'') (v : ↥L) :
    (Eq.mpr (congrArg (fun t : ModuleCat S => ↥t ≃ₗ[S] ↥L'') h) E) v =
      E (Eq.mpr (congrArg (fun t : ModuleCat S => ↥t) h.symm) v) := by
  subst h
  rfl

/-- Pushing an element cast through a casted linear equivalence: codomain cast. -/
theorem coe_mpr_cod {S : Type} [CommRing S] {L L' L'' : ModuleCat S}
    (h : L'' = L') (E : ↥L ≃ₗ[S] ↥L') (v : ↥L) :
    (Eq.mpr (congrArg (fun t : ModuleCat S => ↥L ≃ₗ[S] ↥t) h) E) v =
      Eq.mpr (congrArg (fun t : ModuleCat S => ↥t) h) (E v) := by
  subst h
  rfl

/-- The cast along an equality of objects is the inverse of `eqToHom` on elements. -/
theorem eqToHom_mpr {S : Type} [CommRing S] {L L' : ModuleCat S} (h : L = L') (v : ↥L') :
    (eqToHom h).hom (Eq.mpr (congrArg (fun t : ModuleCat S => ↥t) h) v) = v := by
  subst h
  rfl

/-- `eqToHom` applied to a cast along the inverse equality (the form `castPt` produces). -/
theorem eqToHom_symm_mpr {S : Type} [CommRing S] {L L' : ModuleCat S} (h : L = L') (v : ↥L') :
    (eqToHom (Eq.symm h)).hom v = Eq.mpr (congrArg (fun t : ModuleCat S => ↥t) h) v := by
  subst h
  rfl

/-- `eqToHom` on elements is the element cast along the symmetric equality. -/
theorem eqToHom_eq_cast {S : Type} [CommRing S] {L L' : ModuleCat S} (h : L = L') (v : ↥L) :
    (eqToHom h).hom v = Eq.mpr (congrArg (fun t : ModuleCat S => ↥t) h.symm) v := by
  subst h
  rfl

/-- Cast along one chart-line equality followed by the inverse of another cancels. -/
theorem mpr_eqToHom2 {S : Type} [CommRing S] {C L L' : ModuleCat S} (h : L = C) (h' : L' = C)
    (v : ↥L) :
    Eq.mpr (congrArg (fun t : ModuleCat S => ↥t) h') ((eqToHom h).hom v) =
      Eq.mpr (congrArg (fun t : ModuleCat S => ↥t) (h'.trans h.symm)) v := by
  subst h'
  subst h
  rfl
end PointMap

section Edge
variable {ι : Type} [DecidableEq ι] [CompactSpace X] [T2Space X] {d : ℤ}

/-- The order swap between the two kinds of boundary-regular points. -/
def edgeSwap (A : Atlas X ι d) (h : BoundaryRestrictionValid A) (I : Finset ι) :
    BoundaryRegular A I ≃ₜ (boundaryAtlas A h).Regular I :=
  { toFun := fun z => ⟨⟨z.val.val, z.property⟩, z.val.property⟩
    invFun := fun z => ⟨⟨z.val.val, z.property⟩, z.val.property⟩
    left_inv := fun _ => rfl
    right_inv := fun _ => rfl
    continuous_toFun := ((continuous_subtype_val.comp continuous_subtype_val).subtype_mk _).subtype_mk _
    continuous_invFun := ((continuous_subtype_val.comp continuous_subtype_val).subtype_mk _).subtype_mk _ }

/-- The swap as a continuous map. -/
def edgeSwapMap (A : Atlas X ι d) (h : BoundaryRestrictionValid A) (I : Finset ι) :
    C(BoundaryRegular A I, (boundaryAtlas A h).Regular I) :=
  ⟨edgeSwap A h I, (edgeSwap A h I).continuous_toFun⟩

theorem edgeSwap_mapsTo (A : Atlas X ι d) (h : BoundaryRestrictionValid A) (I : Finset ι)
    (v : BoundaryRegular A I) :
    Set.MapsTo (edgeSwapMap A h I) ({v}ᶜ : Set (BoundaryRegular A I))
      ({edgeSwap A h I v}ᶜ : Set ((boundaryAtlas A h).Regular I)) := by
  intro z hz hzv
  exact hz ((edgeSwap A h I).injective hzv)

/-- The boundary-atlas action commutes with the swap. -/
theorem edgeSwap_comp (A : Atlas X ι d) (h : BoundaryRestrictionValid A) (I : Finset ι)
    (g : Gamma A.lab I) :
    (regCont (boundaryAtlas A h) I g).comp (edgeSwapMap A h I)
      = (edgeSwapMap A h I).comp (bdCont A I g) := by
  ext v
  rfl

theorem regDim_boundaryAtlas (A : Atlas X ι d) (h : BoundaryRestrictionValid A) (I : Finset ι) :
    regDim (boundaryAtlas A h) I = regDim A I - 1 := by
  change (d - 1 + (dimE A.lab I : ℤ)).toNat = (d + (dimE A.lab I : ℤ)).toNat - 1
  omega

/-- The edge map on point homology: the order swap of the two boundary hypersurfaces
through `y`, read in degree `regDim A I - 1` of the boundary atlas. -/
def edgeMapPt (A : Atlas X ι d) (h : BoundaryRestrictionValid A) (R : Type) [CommRing R]
    (I : Finset ι) (y : (boundaryAtlas A h).Regular I) :
    ↥(HA.pointH R (⟨⟨y.val.val, y.property⟩, y.val.property⟩ : BoundaryRegular A I) (regDim A I - 1))
      ≃ₗ[R] ↥(HA.pointH R y (regDim A I - 1)) :=
  HA.pointHomeomorph R (edgeSwap A h I) ⟨⟨y.val.val, y.property⟩, y.val.property⟩ (regDim A I - 1)

/-- **Pardon Def. 4.1.3 (A.6.3)**: the chart line of the boundary atlas at a boundary point is the
interior chart line of `A`, one degree lower, through the order swap of the two boundary
hypersurfaces (edge transposition), acting on point homology. -/
def edgeLine (A : Atlas X ι d) (h : BoundaryRestrictionValid A) (R : Type) [CommRing R]
    (I : Finset ι) (y : (boundaryAtlas A h).Regular I) :
    ↥(chartLine A I ⟨y.val.val, y.property⟩ R) ≃ₗ[R] ↥(chartLine (boundaryAtlas A h) I y R) := by
  let f : BoundaryRegular A I ≃ₜ (boundaryAtlas A h).Regular I :=
    { toFun := fun z => ⟨⟨z.val.val, z.property⟩, z.val.property⟩
      invFun := fun z => ⟨⟨z.val.val, z.property⟩, z.val.property⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl
      continuous_toFun := ((continuous_subtype_val.comp continuous_subtype_val).subtype_mk _).subtype_mk _
      continuous_invFun := ((continuous_subtype_val.comp continuous_subtype_val).subtype_mk _).subtype_mk _ }
  have hd : regDim (boundaryAtlas A h) I = regDim A I - 1 := by
    change (d - 1 + (dimE A.lab I : ℤ)).toNat = (d + (dimE A.lab I : ℤ)).toNat - 1
    omega
  have hn : y.val ∉ (boundaryAtlas A h).charts.bd I := by exact fun h0 => h0
  rw [chartLine_of_bd A I ⟨y.val.val, y.property⟩ y.val.property R,
      chartLine_of_not_bd (boundaryAtlas A h) I y hn R]
  rw [show interiorLine (boundaryAtlas A h) I y R = HA.pointH R y (regDim A I - 1) from
    congrArg (HA.pointH R y) hd]
  exact HA.pointHomeomorph R f (⟨⟨y.val.val,y.property⟩,y.val.property⟩ : BoundaryRegular A I)
    (regDim A I - 1)

/-- `edgeLine` on elements: the chart-line casts are stripped, the swap acts on point
homology and the degree is transported with `regDim (boundaryAtlas A h) I = regDim A I - 1`. -/
theorem edgeLine_apply (A : Atlas X ι d) (h : BoundaryRestrictionValid A) (R : Type) [CommRing R]
    (I : Finset ι) (y : (boundaryAtlas A h).Regular I)
    (a : ↥(chartLine A I ⟨y.val.val, y.property⟩ R)) :
    edgeLine A h R I y a =
      Eq.mpr (congrArg (fun t : ModuleCat R => ↥t)
        (chartLine_of_not_bd (boundaryAtlas A h) I y (fun h0 => h0) R))
        (castPt R y (Eq.symm (regDim_boundaryAtlas A h I))
          (edgeMapPt A h R I y
            (Eq.mpr (congrArg (fun t : ModuleCat R => ↥t)
              (Eq.symm (chartLine_of_bd A I ⟨y.val.val, y.property⟩ y.val.property R))) a))) := by
  calc edgeLine A h R I y a
      = (Eq.mpr (congrArg (fun t : ModuleCat R => ↥t ≃ₗ[R] ↥(chartLine (boundaryAtlas A h) I y R))
          (chartLine_of_bd A I ⟨y.val.val, y.property⟩ y.val.property R))
        (Eq.mpr (congrArg (fun t : ModuleCat R =>
            ↥(boundaryLine A I ⟨y.val.val, y.property⟩ y.val.property R) ≃ₗ[R] ↥t)
          (chartLine_of_not_bd (boundaryAtlas A h) I y (fun h0 => h0) R))
          (Eq.mpr (congrArg (fun t : ModuleCat R =>
              ↥(boundaryLine A I ⟨y.val.val, y.property⟩ y.val.property R) ≃ₗ[R] ↥t)
            (congrArg (HA.pointH R y) (regDim_boundaryAtlas A h I)))
            (HA.pointHomeomorph R (edgeSwap A h I)
              (⟨⟨y.val.val, y.property⟩, y.val.property⟩ : BoundaryRegular A I) (regDim A I - 1))))) a := rfl
    _ = (Eq.mpr (congrArg (fun t : ModuleCat R =>
            ↥(boundaryLine A I ⟨y.val.val, y.property⟩ y.val.property R) ≃ₗ[R] ↥t)
          (chartLine_of_not_bd (boundaryAtlas A h) I y (fun h0 => h0) R))
        (Eq.mpr (congrArg (fun t : ModuleCat R =>
            ↥(boundaryLine A I ⟨y.val.val, y.property⟩ y.val.property R) ≃ₗ[R] ↥t)
          (congrArg (HA.pointH R y) (regDim_boundaryAtlas A h I)))
          (HA.pointHomeomorph R (edgeSwap A h I)
            (⟨⟨y.val.val, y.property⟩, y.val.property⟩ : BoundaryRegular A I) (regDim A I - 1))))
        (Eq.mpr (congrArg (fun t : ModuleCat R => ↥t)
          (Eq.symm (chartLine_of_bd A I ⟨y.val.val, y.property⟩ y.val.property R))) a) :=
      coe_mpr_domain (chartLine_of_bd A I ⟨y.val.val, y.property⟩ y.val.property R) _ _
    _ = Eq.mpr (congrArg (fun t : ModuleCat R => ↥t)
          (chartLine_of_not_bd (boundaryAtlas A h) I y (fun h0 => h0) R))
        ((Eq.mpr (congrArg (fun t : ModuleCat R =>
              ↥(boundaryLine A I ⟨y.val.val, y.property⟩ y.val.property R) ≃ₗ[R] ↥t)
            (congrArg (HA.pointH R y) (regDim_boundaryAtlas A h I)))
          (HA.pointHomeomorph R (edgeSwap A h I)
            (⟨⟨y.val.val, y.property⟩, y.val.property⟩ : BoundaryRegular A I) (regDim A I - 1)))
          (Eq.mpr (congrArg (fun t : ModuleCat R => ↥t)
            (Eq.symm (chartLine_of_bd A I ⟨y.val.val, y.property⟩ y.val.property R))) a)) :=
      coe_mpr_cod (chartLine_of_not_bd (boundaryAtlas A h) I y (fun h0 => h0) R) _ _
    _ = Eq.mpr (congrArg (fun t : ModuleCat R => ↥t)
          (chartLine_of_not_bd (boundaryAtlas A h) I y (fun h0 => h0) R))
        (Eq.mpr (congrArg (fun t : ModuleCat R => ↥t)
          (congrArg (HA.pointH R y) (regDim_boundaryAtlas A h I)))
          (HA.pointHomeomorph R (edgeSwap A h I)
            (⟨⟨y.val.val, y.property⟩, y.val.property⟩ : BoundaryRegular A I) (regDim A I - 1)
            (Eq.mpr (congrArg (fun t : ModuleCat R => ↥t)
              (Eq.symm (chartLine_of_bd A I ⟨y.val.val, y.property⟩ y.val.property R))) a))) :=
      congrArg (fun X : ↥(interiorLine (boundaryAtlas A h) I y R) =>
        Eq.mpr (congrArg (fun t : ModuleCat R => ↥t)
          (chartLine_of_not_bd (boundaryAtlas A h) I y (fun h0 => h0) R)) X)
        (coe_mpr_cod (congrArg (HA.pointH R y) (regDim_boundaryAtlas A h I)) _ _)
    _ = _ := rfl

/-- The core of the naturality of the edge map on point homology: the chart transport of the
boundary atlas commutes with the order swap, factoring `regCont ∘ edgeSwap` through
`edgeSwap ∘ bdCont` and the boundary transport. -/
theorem edgeMapPt_naturality_core (A : Atlas X ι d) (h : BoundaryRestrictionValid A) (R : Type)
    [CommRing R] (I : Finset ι) (y : (boundaryAtlas A h).Regular I) (g : Gamma A.lab I)
    (a : ↥(chartLine A I ⟨y.val.val, y.property⟩ R)) :
    HA.pointMap R y ((boundaryAtlas A h).regularAct I g y) (regDim A I - 1)
        (regCont (boundaryAtlas A h) I g) (regCont_mapsTo_any (boundaryAtlas A h) I y g)
        (edgeMapPt A h R I y
          (Eq.mpr (congrArg (fun t : ModuleCat R => ↥t)
            (Eq.symm (chartLine_of_bd A I ⟨y.val.val, y.property⟩ y.val.property R))) a)) =
      edgeMapPt A h R I ((boundaryAtlas A h).regularAct I g y)
        (boundaryTransport A R I ⟨y.val.val, y.property⟩ y.val.property g
          ((eqToHom (chartLine_of_bd A I ⟨y.val.val, y.property⟩ y.val.property R)).hom a)) := by
  have m1 : Set.MapsTo ⇑((regCont (boundaryAtlas A h) I g).comp (edgeSwapMap A h I))
      {(⟨⟨y.val.val, y.property⟩, y.val.property⟩ : BoundaryRegular A I)}ᶜ
      {(boundaryAtlas A h).regularAct I g y}ᶜ :=
    (regCont_mapsTo_any (boundaryAtlas A h) I y g).comp (edgeSwap_mapsTo A h I _)
  have m2 : Set.MapsTo ⇑((edgeSwapMap A h I).comp (bdCont A I g))
      {(⟨⟨y.val.val, y.property⟩, y.val.property⟩ : BoundaryRegular A I)}ᶜ
      {(boundaryAtlas A h).regularAct I g y}ᶜ :=
    (edgeSwap_mapsTo A h I _).comp (bdCont_mapsTo_any A I ⟨y.val.val, y.property⟩ y.val.property g)
  calc HA.pointMap R y ((boundaryAtlas A h).regularAct I g y) (regDim A I - 1)
        (regCont (boundaryAtlas A h) I g) (regCont_mapsTo_any (boundaryAtlas A h) I y g)
        (edgeMapPt A h R I y
          (Eq.mpr (congrArg (fun t : ModuleCat R => ↥t)
            (Eq.symm (chartLine_of_bd A I ⟨y.val.val, y.property⟩ y.val.property R))) a))
    = HA.pointMap R y ((boundaryAtlas A h).regularAct I g y) (regDim A I - 1)
        (regCont (boundaryAtlas A h) I g) (regCont_mapsTo_any (boundaryAtlas A h) I y g)
        (HA.pointMap R (⟨⟨y.val.val, y.property⟩, y.val.property⟩ : BoundaryRegular A I) y
          (regDim A I - 1) (edgeSwapMap A h I)
          (edgeSwap_mapsTo A h I (⟨⟨y.val.val, y.property⟩, y.val.property⟩ : BoundaryRegular A I))
          (Eq.mpr (congrArg (fun t : ModuleCat R => ↥t)
            (Eq.symm (chartLine_of_bd A I ⟨y.val.val, y.property⟩ y.val.property R))) a)) := rfl
    _ = HA.pointMap R (⟨⟨y.val.val, y.property⟩, y.val.property⟩ : BoundaryRegular A I)
          ((boundaryAtlas A h).regularAct I g y) (regDim A I - 1)
          ((regCont (boundaryAtlas A h) I g).comp (edgeSwapMap A h I))
          m1
          (Eq.mpr (congrArg (fun t : ModuleCat R => ↥t)
            (Eq.symm (chartLine_of_bd A I ⟨y.val.val, y.property⟩ y.val.property R))) a) :=
        pointMap_comp_apply' (⟨⟨y.val.val, y.property⟩, y.val.property⟩ : BoundaryRegular A I) y
          ((boundaryAtlas A h).regularAct I g y) (regDim A I - 1) (edgeSwapMap A h I)
          (regCont (boundaryAtlas A h) I g)
          (edgeSwap_mapsTo A h I (⟨⟨y.val.val, y.property⟩, y.val.property⟩ : BoundaryRegular A I))
          (regCont_mapsTo_any (boundaryAtlas A h) I y g) _
    _ = HA.pointMap R (⟨⟨y.val.val, y.property⟩, y.val.property⟩ : BoundaryRegular A I)
          ((boundaryAtlas A h).regularAct I g y) (regDim A I - 1)
          ((edgeSwapMap A h I).comp (bdCont A I g))
          m2
          (Eq.mpr (congrArg (fun t : ModuleCat R => ↥t)
            (Eq.symm (chartLine_of_bd A I ⟨y.val.val, y.property⟩ y.val.property R))) a) := by
      rw [pointMap_congr' (⟨⟨y.val.val, y.property⟩, y.val.property⟩ : BoundaryRegular A I)
        ((boundaryAtlas A h).regularAct I g y) (regDim A I - 1) (edgeSwap_comp A h I g) m1 m2]
    _ = HA.pointMap R
          (⟨A.regularAct I g ⟨y.val.val, y.property⟩,
            A.charts.bd_act I g (⟨y.val.val, y.property⟩ : A.Regular I).val y.val.property⟩ :
              BoundaryRegular A I)
          ((boundaryAtlas A h).regularAct I g y) (regDim A I - 1) (edgeSwapMap A h I)
          (edgeSwap_mapsTo A h I
            (⟨A.regularAct I g ⟨y.val.val, y.property⟩,
              A.charts.bd_act I g (⟨y.val.val, y.property⟩ : A.Regular I).val y.val.property⟩ :
                BoundaryRegular A I))
          (HA.pointMap R (⟨⟨y.val.val, y.property⟩, y.val.property⟩ : BoundaryRegular A I)
            (⟨A.regularAct I g ⟨y.val.val, y.property⟩,
              A.charts.bd_act I g (⟨y.val.val, y.property⟩ : A.Regular I).val y.val.property⟩ :
                BoundaryRegular A I) (regDim A I - 1) (bdCont A I g)
            (bdCont_mapsTo_any A I ⟨y.val.val, y.property⟩ y.val.property g)
            (Eq.mpr (congrArg (fun t : ModuleCat R => ↥t)
              (Eq.symm (chartLine_of_bd A I ⟨y.val.val, y.property⟩ y.val.property R))) a)) := (
      pointMap_comp_apply' (⟨⟨y.val.val, y.property⟩, y.val.property⟩ : BoundaryRegular A I)
        (⟨A.regularAct I g ⟨y.val.val, y.property⟩,
          A.charts.bd_act I g (⟨y.val.val, y.property⟩ : A.Regular I).val y.val.property⟩ :
            BoundaryRegular A I) ((boundaryAtlas A h).regularAct I g y) (regDim A I - 1)
        (bdCont A I g) (edgeSwapMap A h I)
        (bdCont_mapsTo_any A I ⟨y.val.val, y.property⟩ y.val.property g)
        (edgeSwap_mapsTo A h I
          (⟨A.regularAct I g ⟨y.val.val, y.property⟩,
            A.charts.bd_act I g (⟨y.val.val, y.property⟩ : A.Regular I).val y.val.property⟩ :
              BoundaryRegular A I)) _).symm
    _ = HA.pointMap R
          (⟨A.regularAct I g ⟨y.val.val, y.property⟩,
            A.charts.bd_act I g (⟨y.val.val, y.property⟩ : A.Regular I).val y.val.property⟩ :
              BoundaryRegular A I)
          ((boundaryAtlas A h).regularAct I g y) (regDim A I - 1) (edgeSwapMap A h I)
          (edgeSwap_mapsTo A h I
            (⟨A.regularAct I g ⟨y.val.val, y.property⟩,
              A.charts.bd_act I g (⟨y.val.val, y.property⟩ : A.Regular I).val y.val.property⟩ :
                BoundaryRegular A I))
          (HA.pointMap R (⟨⟨y.val.val, y.property⟩, y.val.property⟩ : BoundaryRegular A I)
            (⟨A.regularAct I g ⟨y.val.val, y.property⟩,
              A.charts.bd_act I g (⟨y.val.val, y.property⟩ : A.Regular I).val y.val.property⟩ :
                BoundaryRegular A I) (regDim A I - 1) (bdCont A I g)
            (bdCont_mapsTo_any A I ⟨y.val.val, y.property⟩ y.val.property g)
            ((eqToHom (chartLine_of_bd A I ⟨y.val.val, y.property⟩ y.val.property R)).hom a)) := by
      rw [eqToHom_eq_cast (chartLine_of_bd A I ⟨y.val.val, y.property⟩ y.val.property R) a]
    _ = edgeMapPt A h R I ((boundaryAtlas A h).regularAct I g y)
          (boundaryTransport A R I ⟨y.val.val, y.property⟩ y.val.property g
            ((eqToHom (chartLine_of_bd A I ⟨y.val.val, y.property⟩ y.val.property R)).hom a)) := rfl

/-- **Def. 4.1.3** (naturality of the edge line): the chart transports commute with `edgeLine`. -/
theorem edgeLine_naturality (A : Atlas X ι d) (h : BoundaryRestrictionValid A) (R : Type)
    [CommRing R] (I : Finset ι) (y : (boundaryAtlas A h).Regular I) (g : Gamma A.lab I)
    (a : ↥(chartLine A I ⟨y.val.val, y.property⟩ R)) :
    chartTransport (boundaryAtlas A h) R I y g (edgeLine A h R I y a) =
      edgeLine A h R I ((boundaryAtlas A h).regularAct I g y)
        (chartTransport A R I ⟨y.val.val, y.property⟩ g a) := by
  rw [chartTransport_of_not_bd (boundaryAtlas A h) R I y (fun h0 => h0) g,
    chartTransport_of_bd A R I ⟨y.val.val, y.property⟩ y.val.property g]
  simp only [LinearMap.comp_apply]
  rw [edgeLine_apply A h R I y a]
  rw [eqToHom_mpr (chartLine_of_not_bd (boundaryAtlas A h) I y (fun h0 => h0) R) _]
  have hIT : ⇑(interiorTransport (boundaryAtlas A h) R I y g)
      (castPt R y (Eq.symm (regDim_boundaryAtlas A h I))
        (edgeMapPt A h R I y
          (Eq.mpr (congrArg (fun t : ModuleCat R => ↥t)
            (Eq.symm (chartLine_of_bd A I ⟨y.val.val, y.property⟩ y.val.property R))) a))) =
      castPt R ((boundaryAtlas A h).regularAct I g y) (Eq.symm (regDim_boundaryAtlas A h I))
        (HA.pointMap R y ((boundaryAtlas A h).regularAct I g y) (regDim A I - 1)
          (regCont (boundaryAtlas A h) I g) (regCont_mapsTo_any (boundaryAtlas A h) I y g)
          (edgeMapPt A h R I y
            (Eq.mpr (congrArg (fun t : ModuleCat R => ↥t)
              (Eq.symm (chartLine_of_bd A I ⟨y.val.val, y.property⟩ y.val.property R))) a))) := by
    show HA.pointMap R y ((boundaryAtlas A h).regularAct I g y) (regDim (boundaryAtlas A h) I)
        (regCont (boundaryAtlas A h) I g) (regCont_mapsTo_any (boundaryAtlas A h) I y g) _ = _
    exact pointMap_deg' y ((boundaryAtlas A h).regularAct I g y)
      (Eq.symm (regDim_boundaryAtlas A h I)) (regCont (boundaryAtlas A h) I g)
      (regCont_mapsTo_any (boundaryAtlas A h) I y g) _
  have core := edgeMapPt_naturality_core A h R I y g a
  rw [hIT, core]
  rw [eqToHom_symm_mpr (chartLine_of_not_bd (boundaryAtlas A h) I ((boundaryAtlas A h).regularAct I g y)
    ((regularAct_mem_bd_iff (boundaryAtlas A h) I y g).not.mpr (fun h0 => h0)) R) _]
  rw [edgeLine_apply A h R I ((boundaryAtlas A h).regularAct I g y) _]
  have step : Eq.mpr (congrArg (fun t : ModuleCat R => ↥t)
        (Eq.symm (chartLine_of_bd A I
          ⟨((boundaryAtlas A h).regularAct I g y).val.val,
            ((boundaryAtlas A h).regularAct I g y).property⟩
          ((boundaryAtlas A h).regularAct I g y).val.property R)))
        ((eqToHom (Eq.symm (chartLine_of_bd A I (A.regularAct I g ⟨y.val.val, y.property⟩)
          (A.charts.bd_act I g (⟨y.val.val, y.property⟩ : A.Regular I).val y.val.property) R))).hom
          (boundaryTransport A R I ⟨y.val.val, y.property⟩ y.val.property g
            ((eqToHom (chartLine_of_bd A I ⟨y.val.val, y.property⟩ y.val.property R)).hom a))) =
      boundaryTransport A R I ⟨y.val.val, y.property⟩ y.val.property g
        ((eqToHom (chartLine_of_bd A I ⟨y.val.val, y.property⟩ y.val.property R)).hom a) :=
    mpr_eqToHom2 (Eq.symm (chartLine_of_bd A I (A.regularAct I g ⟨y.val.val, y.property⟩)
        (A.charts.bd_act I g (⟨y.val.val, y.property⟩ : A.Regular I).val y.val.property) R))
      (Eq.symm (chartLine_of_bd A I ⟨((boundaryAtlas A h).regularAct I g y).val.val,
        ((boundaryAtlas A h).regularAct I g y).property⟩
        ((boundaryAtlas A h).regularAct I g y).val.property R)) _
  rw [step]
/-- (A.6.3): transport of an orientation along an edge, through the boundary chart. -/
def viaEdge (A : Atlas X ι d) (h : BoundaryRestrictionValid A) (O : OrientationSystem X R)
    (Obd : OrientationSystem ↥A.boundary R) (e : OrientationIdentification A R O)
    (eb : OrientationIdentification (boundaryAtlas A h) R Obd) (x : ↥A.boundary)
    (I : Finset ι) (y : (boundaryAtlas A h).Regular I)
    (p : Foot (boundaryAtlas A h).transitions ∅ I y.val ((boundaryAtlas A h).base x)) :
    O.fiber x.val ≃ₗ[R] Obd.fiber x :=
  (e I x.val ⟨y.val.val, y.property⟩
      (by obtain ⟨i, j, k⟩ := p; exact ⟨i, j, congrArg Subtype.val k⟩)).trans
    ((LinearEquiv.arrowCongr (LinearEquiv.refl R (ObsLine A.lab I R)) (edgeLine A h R I y)).trans
      (eb I x y p).symm)

/-- The edge transport is independent of the lift of the base point to a chart. -/
theorem edgeOrbit (A : Atlas X ι d) (h : BoundaryRestrictionValid A) (O : OrientationSystem X R)
    (Obd : OrientationSystem ↥A.boundary R) (e : OrientationIdentification A R O)
    (he : CompatibleIdentification A R O e)
    (eb : OrientationIdentification (boundaryAtlas A h) R Obd)
    (heb : CompatibleIdentification (boundaryAtlas A h) R Obd eb) (x : ↥A.boundary)
    (I : Finset ι) (y z : (boundaryAtlas A h).Regular I)
    (p : Foot (boundaryAtlas A h).transitions ∅ I y.val ((boundaryAtlas A h).base x))
    (q : Foot (boundaryAtlas A h).transitions ∅ I z.val ((boundaryAtlas A h).base x)) :
    viaEdge A h O Obd e eb x I y p = viaEdge A h O Obd e eb x I z q := by
  obtain ⟨i, j, k⟩ := p
  obtain ⟨i', j', k'⟩ := q
  obtain ⟨⟨zv, zbd⟩, zreg⟩ := z
  have hf : Foot A.transitions ∅ I y.val.val (A.base x.val) := ⟨i, j, congrArg Subtype.val k⟩
  have hq : Foot A.transitions ∅ I (⟨zv, zbd⟩ : ↥(A.charts.bd I)).val (A.base x.val) :=
    ⟨i', j', congrArg Subtype.val k'⟩
  have hqB : Foot (boundaryAtlas A h).transitions ∅ I
      (⟨⟨zv, zbd⟩, zreg⟩ : (boundaryAtlas A h).Regular I).val ((boundaryAtlas A h).base x) :=
    ⟨i', j', k'⟩
  obtain ⟨g, hg, hact⟩ := (Foot.fibre (boundaryAtlas A h).transitions i ⟨i, j, k⟩).mp hqB
  have hzv : A.charts.act I g y.val.val = zv := congrArg Subtype.val hact
  subst hzv
  have hz : (boundaryAtlas A h).regularAct I g y
      = (⟨⟨A.charts.act I g y.val.val, zbd⟩, zreg⟩ : (boundaryAtlas A h).Regular I) := rfl
  have hz' : A.regularAct I g ⟨y.val.val, y.property⟩
      = (⟨A.charts.act I g y.val.val, zreg⟩ : A.Regular I) := rfl
  have hAC : ∀ (y : (boundaryAtlas A h).Regular I)
      (φ : ObsLine A.lab I R →ₗ[R] chartLine A I ⟨y.val.val, y.property⟩ R) (w : ObsLine A.lab I R),
      LinearEquiv.arrowCongr (LinearEquiv.refl R (ObsLine A.lab I R)) (edgeLine A h R I y) φ w
        = edgeLine A h R I y (φ w) := by
    intro y φ w
    rfl
  ext v
  show (eb I x y ⟨i, j, k⟩).symm
      (LinearEquiv.arrowCongr (LinearEquiv.refl R (ObsLine A.lab I R)) (edgeLine A h R I y)
        ((e I x.val ⟨y.val.val, y.property⟩ hf) v))
    = (eb I x ⟨⟨A.charts.act I g y.val.val, zbd⟩, zreg⟩ ⟨i', j', k'⟩).symm
      (LinearEquiv.arrowCongr (LinearEquiv.refl R (ObsLine A.lab I R))
        (edgeLine A h R I ⟨⟨A.charts.act I g y.val.val, zbd⟩, zreg⟩)
        ((e I x.val ⟨A.charts.act I g y.val.val, zreg⟩ hq) v))
  obtain ⟨u, hu⟩ : ∃ u : Obd.fiber x, u = (eb I x y ⟨i, j, k⟩).symm
      (LinearEquiv.arrowCongr (LinearEquiv.refl R (ObsLine A.lab I R)) (edgeLine A h R I y)
        ((e I x.val ⟨y.val.val, y.property⟩ hf) v)) := ⟨_, rfl⟩
  rw [← hu]
  have huy : ∀ w : ObsLine A.lab I R, (eb I x y ⟨i, j, k⟩) u w
      = edgeLine A h R I y ((e I x.val ⟨y.val.val, y.property⟩ hf) v w) := by
    intro w
    rw [hu, LinearEquiv.apply_symm_apply]
    exact hAC y _ w
  have key : ∀ w : ObsLine A.lab I R,
      (eb I x ⟨⟨A.charts.act I g y.val.val, zbd⟩, zreg⟩ ⟨i', j', k'⟩) u
          ((obsLineAction A.lab I g).hom w)
        = edgeLine A h R I ⟨⟨A.charts.act I g y.val.val, zbd⟩, zreg⟩
            ((e I x.val ⟨A.charts.act I g y.val.val, zreg⟩ hq) v
              ((obsLineAction A.lab I g).hom w)) := by
    intro w
    have E2 := heb.2.1.1 I x y ⟨i, j, k⟩ g
      (⟨i', j', k'⟩ : Foot (boundaryAtlas A h).transitions ∅ I
        ((boundaryAtlas A h).regularAct I g y).val ((boundaryAtlas A h).base x)) u w
    rw [huy w,
      edgeLine_naturality A h R I y g ((e I x.val ⟨y.val.val, y.property⟩ hf) v w)] at E2
    have E1 := he.2.1.1 I x.val ⟨y.val.val, y.property⟩ hf g hq v w
    rw [← E1] at E2
    exact E2
  have hinv : ∀ w : ObsLine A.lab I R,
      (obsLineAction A.lab I g).hom ((obsLineAction A.lab I g⁻¹).hom w) = w := by
    intro w
    have h1 : ((obsLineAction A.lab I (g * g⁻¹) : ObsLine A.lab I R ⟶ ObsLine A.lab I R))
        = CategoryTheory.CategoryStruct.comp (obsLineAction A.lab I g⁻¹) (obsLineAction A.lab I g) :=
      obsLineAction_mul A.lab I g g⁻¹
    rw [mul_inv_cancel, obsLineAction_one] at h1
    have h2 := congrArg (fun h : ObsLine A.lab I R ⟶ ObsLine A.lab I R => h.hom w) h1
    simp only [ModuleCat.comp_apply, ModuleCat.id_apply] at h2
    exact h2.symm
  have hfin : ∀ w : ObsLine A.lab I R,
      (eb I x ⟨⟨A.charts.act I g y.val.val, zbd⟩, zreg⟩ ⟨i', j', k'⟩) u w
        = edgeLine A h R I ⟨⟨A.charts.act I g y.val.val, zbd⟩, zreg⟩
            ((e I x.val ⟨A.charts.act I g y.val.val, zreg⟩ hq) v w) := by
    intro w
    have hk := key ((obsLineAction A.lab I g⁻¹).hom w)
    rw [hinv w] at hk
    exact hk
  refine (eb I x ⟨⟨A.charts.act I g y.val.val, zbd⟩, zreg⟩ ⟨i', j', k'⟩).injective ?_
  rw [LinearEquiv.apply_symm_apply]
  ext w
  exact (hfin w).trans (hAC _ _ w).symm

end Edge

end Impl.BoundaryExact

end ImplicitAtlas.Full.GA

end

