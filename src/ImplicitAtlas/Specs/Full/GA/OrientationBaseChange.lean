import Mathlib
import ImplicitAtlas.Specs.Full.GA.OrientationSystem
import ImplicitAtlas.Specs.Full.VA.OrientedComparison
import ImplicitAtlas.Impl.Full.VA.VirtualScalars.ChainCoeff

/-!
Pardon, *Implicit atlases and integral virtual fundamental classes* (arXiv:1309.2370v6), §4.3 and
Convention 7.0.1: the local description (4.3.1) of degree zero virtual cochains over a ground ring
`R`, for orientation data given over `ℤ`.

The orientation system with coefficients `R` enters through its global sections `coeffSections`
(Convention 7.0.1: coefficients are taken in the sheaf, not on the module of integral sections; the
two differ when `R` has torsion and `X` is not orientable).  A value of the identification is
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

/-- Convention 7.0.1: the global sections `Γ(X; 𝔬 ⊗ R)` of the orientation sheaf with
coefficients in `R`: the families `s x ∈ R ⊗_ℤ 𝔬_x` which are locally finite sums
`∑ rᵢ ⊗ aᵢ` with `aᵢ` local sections of `𝔬`.  (Since `𝔬` has rank one, such a sum is locally a
single `r ⊗ a`.) -/
def coeffSections {X : Type} [TopologicalSpace X] (O : OrientationSystem X ℤ) (R : Type) [CommRing R] :
    Submodule R (∀ x : X, TensorProduct ℤ R ↥(O.fiber x)) where
  carrier := {s | ∀ x : X, ∃ (V : TopologicalSpace.Opens X) (_ : x ∈ V) (k : ℕ) (r : Fin k → R)
      (a : Fin k → O.openModule.obj V), ∀ (y : X) (hy : y ∈ V),
      s y = ∑ i, r i ⊗ₜ[ℤ] (HA.openGerm O.openModule V y hy) (a i)}
  zero_mem' x := ⟨⊤, trivial, 0, Fin.elim0, fun i => i.elim0, fun _ _ => by simp⟩
  add_mem' := by
    intro s t hs ht x
    obtain ⟨V, hx, k, r, a, ha⟩ := hs x
    obtain ⟨W, hx', l, q, b, hb⟩ := ht x
    refine ⟨V ⊓ W, ⟨hx, hx'⟩, k + l, Fin.append r q,
      Fin.append (fun i => O.openModule.res V _ inf_le_left (a i))
        (fun j => O.openModule.res W _ inf_le_right (b j)), ?_⟩
    intro y hy
    rw [Pi.add_apply, ha y hy.1, hb y hy.2, Fin.sum_univ_add]
    simp only [Fin.append_left, Fin.append_right, HA.openGerm_res]
  smul_mem' := by
    intro c s hs x
    obtain ⟨V, hx, k, r, a, ha⟩ := hs x
    refine ⟨V, hx, k, fun i => c * r i, a, fun y hy => ?_⟩
    rw [Pi.smul_apply, ha y hy, Finset.smul_sum]
    exact Finset.sum_congr rfl fun i _ => TensorProduct.smul_tmul' c (r i) _

/-- The value at `x`, in `R ⊗_ℤ 𝔬_x`, of a section of `𝔬 ⊗ R`. -/
def sectionValue {X : Type} [TopologicalSpace X] (O : OrientationSystem X ℤ) (R : Type) [CommRing R]
    (x : X) : coeffSections O R →ₗ[R] TensorProduct ℤ R ↥(O.fiber x) :=
  (LinearMap.proj x).comp (coeffSections O R).subtype

/-- The section `1 ⊗ s` of `𝔬 ⊗ R` given by a section `s` of `𝔬`. -/
def oneSection {X : Type} [TopologicalSpace X] (O : OrientationSystem X ℤ) (R : Type) [CommRing R]
    (s : ∀ x : X, O.fiber x) (hs : IsSection O Set.univ (fun x => s x.val)) : coeffSections O R :=
  ⟨fun x => (1 : R) ⊗ₜ[ℤ] s x, fun x => by
    obtain ⟨V, hx, a, ha⟩ := hs ⟨x, Set.mem_univ x⟩
    refine ⟨V, hx, 1, fun _ => 1, fun _ => a, fun y hy => ?_⟩
    rw [Fin.sum_univ_one]
    exact congrArg (fun z => (1 : R) ⊗ₜ[ℤ] z) (ha ⟨y, Set.mem_univ y⟩ hy)⟩

theorem sectionValue_oneSection {X : Type} [TopologicalSpace X] (O : OrientationSystem X ℤ)
    (R : Type) [CommRing R] (s : ∀ x : X, O.fiber x)
    (hs : IsSection O Set.univ (fun x => s x.val)) (x : X) :
    sectionValue O R x (oneSection O R s hs) = (1 : R) ⊗ₜ[ℤ] s x := rfl

/-- A section of `𝔬 ⊗ R` is determined by its values. -/
theorem coeffSections_ext {X : Type} [TopologicalSpace X] (O : OrientationSystem X ℤ)
    (R : Type) [CommRing R] {s t : coeffSections O R}
    (h : ∀ x, sectionValue O R x s = sectionValue O R x t) : s = t :=
  Subtype.ext (funext h)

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

