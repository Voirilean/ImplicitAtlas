import Mathlib
import ImplicitAtlas.Specs.Full.GA.OrientationSystem
import ImplicitAtlas.Specs.Full.VA.OrientedComparison
import ImplicitAtlas.Impl.Full.VA.VirtualScalars.ChainCoeff

/-!
Pardon, *Implicit atlases and integral virtual fundamental classes* (arXiv:1309.2370v6), §4.3 and
Convention 7.0.1: the local description (4.3.1) of degree zero virtual cochains over a ground ring
`R`, for orientation data given over `ℤ`.

The orientation system `R ⊗ 𝔬` is not constructed as a new object.  A value of the identification is
an element of `R ⊗_ℤ 𝔬_x`, and an integral local homology class is compared with its image over
`R` by the change of coefficients of chains (`IsCoeffClass`).

`IsConeValueAt` is the local description of the class of a global cycle of the cone of
`C_•vir(∂X) → C_•vir(X rel ∂)` at a point `x`, read on slice representatives: an interior regular
point reads the relative component, a boundary regular point reads the boundary component (outward
normal first, (A.6.3)).  The two clauses quantify their chain degrees independently.
-/

noncomputable section

namespace ImplicitAtlas.Full.GA

/-- `c'` is the image of the integral class `c` under `ℤ → R`: they are the classes of cycles
related by the change of coefficients of chains. -/
def IsCoeffClass (R : Type) [CommRing R] {B : Type} [TopologicalSpace B] (S : Set B) (n : ℕ)
    (c : (HA.singularPair ℤ S).homology n) (c' : (HA.singularPair R S).homology n) : Prop :=
  ∃ (z : (HA.singularPair ℤ S).cycles n) (z' : (HA.singularPair R S).cycles n),
    ((HA.singularPair ℤ S).homologyπ n).hom z = c ∧
      ((HA.singularPair R S).homologyπ n).hom z' = c' ∧
      ((HA.singularPair R S).iCycles n).hom z' =
        VA.relCoeff ℤ R S n (((HA.singularPair ℤ S).iCycles n).hom z)

/-- The value at `x`, in `R ⊗_ℤ 𝔬_x`, of an element of `R ⊗_ℤ Γ(𝔬)`. -/
def sectionValue {X : Type} [TopologicalSpace X] (O : OrientationSystem X ℤ) (R : Type) [CommRing R]
    (x : X) : TensorProduct ℤ R ↥((HA.sheafifyOpen O.openModule).obj ⊤) →ₗ[ℤ]
      TensorProduct ℤ R ↥(O.fiber x) :=
  TensorProduct.map LinearMap.id
    (AddMonoidHom.toIntLinearMap
      { toFun := fun s => s.val ⟨x, trivial⟩
        map_zero' := rfl
        map_add' := fun _ _ => rfl })

end ImplicitAtlas.Full.GA

namespace ImplicitAtlas.Full.VA

open CategoryTheory
open scoped Classical TensorProduct

variable {X : Type} [TopologicalSpace X] [CompactSpace X] [T2Space X]
  {ι : Type} [DecidableEq ι] [Fintype ι] {d : ℤ} (A : GA.Atlas X ι d)
  (R : Type) [CommRing R] (h : GA.UnitsAt A.lab R)

/-- The point `x` as a compact set. -/
abbrev pointK (x : X) : KSet X := ⟨{x}, isCompact_singleton⟩

/-- The local description (4.3.1) at `x` of the class of a global degree zero cycle `W` of the cone
of `C_•vir(∂X) → C_•vir(X rel ∂)`.  `int` and `bdv` prescribe the functional `w ↦ η(w)` at
interior and at boundary regular points `y` over `x`: whenever the restriction of `[W]` to `{x}`
is represented on the slice at `y`, the local homology class of that representative, paired with
`w × v`, is `η(w) × v`. -/
def IsConeValueAt (u : GA.NormalProductLaws A R)
    (W : (HA.cone ((virtualBoundaryArrow A R h).app ⟨Set.univ, isCompact_univ⟩)).cycles 0)
    (x : X)
    (int : ∀ (I : Finset ι) (y : A.Regular I), GA.Foot A.transitions ∅ I y.val (A.base x) →
      y.val ∉ A.charts.bd I → GA.ObsLine A.lab I R → GA.interiorLine A I y R → Prop)
    (bdv : ∀ (I : Finset ι) (y : GA.BoundaryRegular A I),
      GA.Foot A.transitions ∅ I y.val.val (A.base x) → GA.ObsLine A.lab I R →
      GA.boundaryLine A I y.val y.property R → Prop) : Prop :=
  (∀ (I : Finset ι) (y : A.Regular I) (p : GA.Foot A.transitions ∅ I y.val (A.base x))
      (hy : y.val ∉ A.charts.bd I)
      (hN : (chainIndex (chainShift A)).f
        (GA.regDim A I + GA.dimE A.lab (Finset.univ \ I)) = 0)
      (b : (sliceChains A R I (pointK x)).X
        (GA.regDim A I + GA.dimE A.lab (Finset.univ \ I)))
      (Wx : (HA.cone ((virtualBoundaryArrow A R h).app (pointK x))).cycles 0),
      (((HA.cone ((virtualBoundaryArrow A R h).app (pointK x))).iCycles 0).hom Wx).2 =
        ((HA.vertexIncl (relDiagram A R h (pointK x)) I).f 0).hom
          (((twistedChains A R I I (pointK x)).extendXIso (chainIndex (chainShift A)) hN).inv.hom
            (((sliceChainMap A R I (pointK x)).f _).hom b)) →
      (HomologicalComplex.homologyMap
          ((HA.kCone (virtualBoundaryArrow A R h)).res ⟨Set.univ, isCompact_univ⟩ (pointK x)
            (Set.subset_univ _)) 0).hom
          (((HA.cone ((virtualBoundaryArrow A R h).app ⟨Set.univ, isCompact_univ⟩)).homologyπ
            0).hom W) =
        ((HA.cone ((virtualBoundaryArrow A R h).app (pointK x))).homologyπ 0).hom Wx →
      ∀ (w : GA.ObsLine A.lab I R) (c : GA.interiorLine A I y R), int I y p hy w c →
      ∀ (v : GA.ObsLine A.lab (Finset.univ \ I) R)
        (ζ : (slicePair A R I y).cycles
          (GA.regDim A I + GA.dimE A.lab (Finset.univ \ I))),
        ((slicePair A R I y).iCycles
            (GA.regDim A I + GA.dimE A.lab (Finset.univ \ I))).hom ζ =
          ((evalChains A.lab Finset.univ _ (sliceChainAct A R I (pointK x))
              (obsCross A R u I w v) ≫
            toPoint (sliceSupport A I (pointK x)) (y, 0)
              (slice_point_mem A I (pointK x) x (Set.mem_singleton x) y p)).f
              (GA.regDim A I + GA.dimE A.lab (Finset.univ \ I))).hom b →
        ((slicePair A R I y).homologyπ
            (GA.regDim A I + GA.dimE A.lab (Finset.univ \ I))).hom ζ =
          HA.pointCross R u.leibniz y (0 : GA.E A.lab (Finset.univ \ I))
            (GA.regDim A I) (GA.dimE A.lab (Finset.univ \ I)) (c ⊗ₜ[R] v)) ∧
  (∀ (I : Finset ι) (y : GA.BoundaryRegular A I)
      (p : GA.Foot A.transitions ∅ I y.val.val (A.base x))
      (hM : (chainIndex (chainShift A)).f
        (GA.regDim A I - 1 + GA.dimE A.lab (Finset.univ \ I)) = 1)
      (a : (boundarySliceChains A R I (pointK x)).X
        (GA.regDim A I - 1 + GA.dimE A.lab (Finset.univ \ I)))
      (Wx : (HA.cone ((virtualBoundaryArrow A R h).app (pointK x))).cycles 0),
      (((HA.cone ((virtualBoundaryArrow A R h).app (pointK x))).iCycles 0).hom Wx).1 =
        ((HA.vertexIncl (bdDiagram A R h (pointK x)) I).f (0 + 1)).hom
          (((boundaryChains A R I I (pointK x)).extendXIso (chainIndex (chainShift A)) hM).inv.hom
            (((boundarySliceChainMap A R I (pointK x)).f _).hom a)) →
      (HomologicalComplex.homologyMap
          ((HA.kCone (virtualBoundaryArrow A R h)).res ⟨Set.univ, isCompact_univ⟩ (pointK x)
            (Set.subset_univ _)) 0).hom
          (((HA.cone ((virtualBoundaryArrow A R h).app ⟨Set.univ, isCompact_univ⟩)).homologyπ
            0).hom W) =
        ((HA.cone ((virtualBoundaryArrow A R h).app (pointK x))).homologyπ 0).hom Wx →
      ∀ (w : GA.ObsLine A.lab I R) (c : GA.boundaryLine A I y.val y.property R),
        bdv I y p w c →
      ∀ (v : GA.ObsLine A.lab (Finset.univ \ I) R)
        (ζ : (boundarySlicePair A R I y).cycles
          (GA.regDim A I - 1 + GA.dimE A.lab (Finset.univ \ I))),
        ((boundarySlicePair A R I y).iCycles
            (GA.regDim A I - 1 + GA.dimE A.lab (Finset.univ \ I))).hom ζ =
          ((evalChains A.lab Finset.univ _ (boundarySliceChainAct A R I (pointK x))
              (obsCross A R u I w v) ≫
            toPoint (boundarySliceSupport A I (pointK x)) (y, 0)
              (boundarySlice_point_mem A I (pointK x) x (Set.mem_singleton x) y p)).f
              (GA.regDim A I - 1 + GA.dimE A.lab (Finset.univ \ I))).hom a →
        ((boundarySlicePair A R I y).homologyπ
            (GA.regDim A I - 1 + GA.dimE A.lab (Finset.univ \ I))).hom ζ =
          HA.pointCross R u.leibniz y (0 : GA.E A.lab (Finset.univ \ I))
            (GA.regDim A I - 1) (GA.dimE A.lab (Finset.univ \ I)) (c ⊗ₜ[R] v))

end ImplicitAtlas.Full.VA
end
