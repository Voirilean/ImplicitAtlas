import Mathlib
import ImplicitAtlas.Specs.Full.SA.SectionEuler

/-!
# Pardon §5.3, (5.3.3): canonical frames of the section atlas of the cylinder `B × [0,1]`

The atlas `boundaryAtlas S φ` of a section `S` of the pullback of `E` to `B × [0,1]` is an atlas with
boundary. This file states the two facts about its orientation needed for (5.3.3). Both are `Prop`
definitions; nothing is assumed.

* `CylinderOrientationStatement`: there are `(O, θ, e)` with `e` compatible, `θ` continuous, and `e`
  canonical at interior points. The frame relation is the one of `IsCanonicalSectionFrame` for the
  base `B × ℝ`: `ε × e_I(t)(w)` in `ℝ^r × X_I^reg` goes to `(θ(t)(ε) × [ℝ]) × w` in
  `(chart of B × ℝ) × E_I`, where `[ℝ]` is the standard generator.
* `CylinderEndFrameStatement`: for any such `(O, θ, e)`, the frames at the boundary points of the
  two ends are the canonical ones of `S(·,0)` and `S(·,1)`, up to one sign `σ` at the bottom and
  `-σ` at the top.
-/

open CategoryTheory TopologicalSpace Opposite Bundle
open scoped Manifold ContDiff Topology TensorProduct

noncomputable section
namespace ImplicitAtlas.Full.SA

set_option synthInstance.maxHeartbeats 1000000
set_option maxHeartbeats 1000000

variable (R : Type) [CommRing R]

section Cylinder
variable {B : Type} [TopologicalSpace B] [T2Space B] {n r : ℕ}
  [ChartedSpace (VFC.Rn n) B] [IsManifold 𝓘(ℝ, VFC.Rn n) ∞ B]
  {E : B → Type} [∀ x, AddCommGroup (E x)] [∀ x, Module ℝ (E x)]
  [TopologicalSpace (TotalSpace (VFC.Rn r) E)] [∀ x, TopologicalSpace (E x)]
  [FiberBundle (VFC.Rn r) E] [VectorBundle ℝ (VFC.Rn r) E]
  [ContMDiffVectorBundle ∞ (VFC.Rn r) E 𝓘(ℝ, VFC.Rn n)]
  {ι : Type} [DecidableEq ι]
  (S : ContMDiffSection (𝓘(ℝ, VFC.Rn n).prod (𝓡∂ 1)) (VFC.Rn r) ∞
    (CylBundle (E := E) 𝓘(ℝ, VFC.Rn n)))
  (φ : ι → ThickeningDatum (𝓘(ℝ, VFC.Rn n).prod (𝓡∂ 1)) r
    (CylBundle (E := E) 𝓘(ℝ, VFC.Rn n)))

/-- `S` is the product of `s` near the bottom and of `s'` near the top. -/
def IsCylCollar (s s' : VFC.Sec n r E) : Prop :=
  (∀ (x : B) (t : Set.Icc (0 : ℝ) 1), t.val ≤ 1 / 3 → S (x, t) = s x) ∧
    (∀ (x : B) (t : Set.Icc (0 : ℝ) 1), 2 / 3 ≤ t.val → S (x, t) = s' x)

/-- The top end `1 ∈ [0,1]`. -/
def cylEndOne : Set.Icc (0 : ℝ) 1 := ⟨1, Set.right_mem_Icc.2 zero_le_one⟩

/-- The point of `B` under a zero of the cylinder section. -/
def cylZeroBase : C(↥(famZeros S), B) :=
  ⟨fun x => x.val.1, continuous_fst.comp continuous_subtype_val⟩

/-- Fibre identifications `o_{X,x} ≅ Hom(o_{E_x}, o_{B,x})` over the zeros of the cylinder. -/
abbrev CylFibreComparison (O : GA.OrientationSystem ↥(famZeros S) R) :=
  ∀ x : ↥(famZeros S), O.fiber x ≃ₗ[R]
    (vectorOrientation R r (E x.val.1) →ₗ[R] vectorOrientation R n (TangentFibre n B x.val.1))

/-- The identifications are continuous: locally constant sections of `o_B ⊗ o_E^∨` on `B`
restrict to sections of `o_X` over the zeros of the cylinder. -/
def IsCylStalkComparison (O : GA.OrientationSystem ↥(famZeros S) R)
    (θ : CylFibreComparison R S O) : Prop :=
  ∀ (V : Opens B) (σ : homFamilies R n r (E := E) (ContinuousMap.id B) V)
    (x : ↥(famZeros S)) (_ : x.val.1 ∈ V),
    ∃ (W : Opens B) (hWV : W ≤ V) (_ : x.val.1 ∈ W)
      (a : O.openModule.obj (preOpen (cylZeroBase S) W)),
      ∀ (z : ↥(famZeros S)) (hz : z.val.1 ∈ W),
        θ z (HA.openGerm O.openModule (preOpen (cylZeroBase S) W) z hz a) =
          σ.1 ⟨z.val.1, hWV hz⟩

variable [CompactSpace ↥(famZeros S)]
  (hv : (famPre S φ).Valid
    ((Module.finrank ℝ (VFC.Rn n × EuclideanSpace ℝ (Fin 1)) : ℤ) - r))

/-- The point of `(B × [0,1]) × E_I` underlying a regular point of the cylinder atlas. -/
def cylPoint (I : Finset ι) (y : (boundaryAtlas S φ hv).Regular I) :
    (B × Set.Icc (0 : ℝ) 1) × Obs (famDim φ) I :=
  Subtype.val (show ↥(famSpace S φ I) from Subtype.val y)

/-- **The canonical frames at interior points** of the cylinder atlas. -/
def IsCylInteriorFrame (l : HA.RelativeShuffleLeibniz R)
    (O : GA.OrientationSystem ↥(famZeros S) R) (θ : CylFibreComparison R S O)
    (e : GA.OrientationIdentification (boundaryAtlas S φ hv) R O) : Prop :=
  ∀ (I : Finset ι) (x : ↥(famZeros S)) (y : (boundaryAtlas S φ hv).Regular I)
    (p : GA.Foot (boundaryAtlas S φ hv).transitions ∅ I y.val ((boundaryAtlas S φ hv).base x))
    (hy : y.val ∉ (boundaryAtlas S φ hv).charts.bd I)
    (e₀ : Trivialization (VFC.Rn r) (TotalSpace.proj : TotalSpace (VFC.Rn r) E → B))
    [MemTrivializationAtlas e₀] (hx : x.val.1 ∈ e₀.baseSet)
    (M : Opens (VFC.Rn r × (boundaryAtlas S φ hv).Regular I)) (hyM : ((0 : VFC.Rn r), y) ∈ M)
    (ψ : C(M, (B × Set.Icc (0 : ℝ) 1) × Obs (famDim φ) I)) (_hψ : Topology.IsOpenEmbedding ψ)
    (_h0 : ∀ m : M, m.val.1 = 0 → ψ m = cylPoint S φ hv I m.val.2)
    (_hbase : ∀ m : M, (ψ m).1.1 ∈ e₀.baseSet ∧
      (ψ m).1.1 ∈ (chartAt (VFC.Rn n) x.val.1).source)
    (_heq : ∀ m : M, (e₀ (TotalSpace.mk' (VFC.Rn r) (ψ m).1.1
      (famEq S φ I (ψ m).1 (ψ m).2))).2 = m.val.1)
    (ιM : C(M, VFC.Rn r × (boundaryAtlas S φ hv).Regular I)) (_hιM : ∀ m : M, ιM m = m.val)
    (χ : C(M, (VFC.Rn n × VFC.Rn 1) × GA.E (boundaryAtlas S φ hv).lab I))
    (_hχ : ∀ m : M, χ m =
      ((chartAt (VFC.Rn n) x.val.1 (ψ m).1.1 - chartAt (VFC.Rn n) x.val.1 x.val.1,
          EuclideanSpace.single (0 : Fin 1) (((ψ m).1.2 : ℝ) - (x.val.2 : ℝ))), (ψ m).2))
    (hincl : Set.MapsTo ιM {(⟨(0, y), hyM⟩ : M)}ᶜ {((0 : VFC.Rn r), y)}ᶜ)
    (hchart : Set.MapsTo χ {(⟨(0, y), hyM⟩ : M)}ᶜ
      {(((0 : VFC.Rn n), (0 : VFC.Rn 1)), (0 : GA.E (boundaryAtlas S φ hv).lab I))}ᶜ)
    (k : ℕ) (h1 : r + GA.regDim (boundaryAtlas S φ hv) I = k)
    (h2 : n + 1 + GA.dimE (boundaryAtlas S φ hv).lab I = k)
    (t : O.fiber x) (w : GA.ObsLine (boundaryAtlas S φ hv).lab I R)
    (ε : vectorOrientation R r (E x.val.1))
    (a : HA.pointH R (⟨(0, y), hyM⟩ : M) k),
    HA.pointMap R (⟨(0, y), hyM⟩ : M) ((0 : VFC.Rn r), y) k ιM hincl a =
      HA.relCast R (congrArg (HA.pointH R ((0 : VFC.Rn r), y)) h1)
        (HA.pointCross R l (0 : VFC.Rn r) y r (GA.regDim (boundaryAtlas S φ hv) I)
          (HA.relCast R (vectorOrientation_eq R r (VFC.Rn r))
              (orientationMap R r (e₀.continuousLinearEquivAt ℝ x.val.1 hx) ε) ⊗ₜ[R]
            (eqToHom (GA.chartLine_of_not_bd (boundaryAtlas S φ hv) I y hy R)).hom
              (e I x y p t w))) →
    HA.pointMap R (⟨(0, y), hyM⟩ : M)
        (((0 : VFC.Rn n), (0 : VFC.Rn 1)), (0 : GA.E (boundaryAtlas S φ hv).lab I))
        k χ hchart a =
      HA.relCast R
        (congrArg (HA.pointH R
          (((0 : VFC.Rn n), (0 : VFC.Rn 1)), (0 : GA.E (boundaryAtlas S φ hv).lab I))) h2)
        (HA.pointCross R l ((0 : VFC.Rn n), (0 : VFC.Rn 1))
          (0 : GA.E (boundaryAtlas S φ hv).lab I) (n + 1) (GA.dimE (boundaryAtlas S φ hv).lab I)
          (HA.pointCross R l (0 : VFC.Rn n) (0 : VFC.Rn 1) n 1
              (HA.relCast R (vectorOrientation_eq R n (VFC.Rn n))
                  (orientationMap R n
                    ((trivializationAt (VFC.Rn n) (TangentFibre n B)
                        x.val.1).continuousLinearEquivAt ℝ x.val.1
                      (FiberBundle.mem_baseSet_trivializationAt (VFC.Rn n) (TangentFibre n B)
                        x.val.1))
                    (θ x t ε)) ⊗ₜ[R]
                HA.relCast R (vectorOrientation_eq R 1 (VFC.Rn 1)) (standardGenerator R 1)) ⊗ₜ[R]
            w))

/-- **The canonical frames at the end `t₀`**, up to the sign `σ`: the frame condition of
`IsCanonicalSectionFrame` for the section `S(·,t₀)` of `B`, whose charts are the boundary charts
`∂X_I^reg` of the cylinder atlas over `t₀`. -/
def IsCylEndFrame (l : HA.RelativeShuffleLeibniz R) (t₀ : Set.Icc (0 : ℝ) 1) (σ : ℤˣ)
    (O : GA.OrientationSystem ↥(famZeros S) R) (θ : CylFibreComparison R S O)
    (e : GA.OrientationIdentification (boundaryAtlas S φ hv) R O) : Prop :=
  ∀ (I : Finset ι) (x : ↥(famZeros S)) (_hx0 : x.val.2 = t₀)
    (y : GA.BoundaryRegular (boundaryAtlas S φ hv) I)
    (p : GA.Foot (boundaryAtlas S φ hv).transitions ∅ I y.val.val
      ((boundaryAtlas S φ hv).base x))
    (e₀ : Trivialization (VFC.Rn r) (TotalSpace.proj : TotalSpace (VFC.Rn r) E → B))
    [MemTrivializationAtlas e₀] (hx : x.val.1 ∈ e₀.baseSet)
    (M : Opens (VFC.Rn r × GA.BoundaryRegular (boundaryAtlas S φ hv) I))
    (hyM : ((0 : VFC.Rn r), y) ∈ M)
    (_hM : ∀ m : M, (cylPoint S φ hv I m.val.2.val).1.2 = t₀)
    (ψ : C(M, B × Obs (famDim φ) I)) (_hψ : Topology.IsOpenEmbedding ψ)
    (_h0 : ∀ m : M, m.val.1 = 0 → ψ m =
      ((cylPoint S φ hv I m.val.2.val).1.1, (cylPoint S φ hv I m.val.2.val).2))
    (_hbase : ∀ m : M, (ψ m).1 ∈ e₀.baseSet ∧ (ψ m).1 ∈ (chartAt (VFC.Rn n) x.val.1).source)
    (_heq : ∀ m : M, (e₀ (TotalSpace.mk' (VFC.Rn r) (ψ m).1
      (famEq S φ I ((ψ m).1, t₀) (ψ m).2))).2 = m.val.1)
    (ιM : C(M, VFC.Rn r × GA.BoundaryRegular (boundaryAtlas S φ hv) I))
    (_hιM : ∀ m : M, ιM m = m.val)
    (χ : C(M, VFC.Rn n × GA.E (boundaryAtlas S φ hv).lab I))
    (_hχ : ∀ m : M, χ m =
      (chartAt (VFC.Rn n) x.val.1 (ψ m).1 - chartAt (VFC.Rn n) x.val.1 x.val.1, (ψ m).2))
    (hincl : Set.MapsTo ιM {(⟨(0, y), hyM⟩ : M)}ᶜ {((0 : VFC.Rn r), y)}ᶜ)
    (hchart : Set.MapsTo χ {(⟨(0, y), hyM⟩ : M)}ᶜ
      {((0 : VFC.Rn n), (0 : GA.E (boundaryAtlas S φ hv).lab I))}ᶜ)
    (k : ℕ) (h1 : r + (GA.regDim (boundaryAtlas S φ hv) I - 1) = k)
    (h2 : n + GA.dimE (boundaryAtlas S φ hv).lab I = k)
    (t : O.fiber x) (w : GA.ObsLine (boundaryAtlas S φ hv).lab I R)
    (ε : vectorOrientation R r (E x.val.1))
    (a : HA.pointH R (⟨(0, y), hyM⟩ : M) k),
    HA.pointMap R (⟨(0, y), hyM⟩ : M) ((0 : VFC.Rn r), y) k ιM hincl a =
      HA.relCast R (congrArg (HA.pointH R ((0 : VFC.Rn r), y)) h1)
        (HA.pointCross R l (0 : VFC.Rn r) y r (GA.regDim (boundaryAtlas S φ hv) I - 1)
          (HA.relCast R (vectorOrientation_eq R r (VFC.Rn r))
              (orientationMap R r (e₀.continuousLinearEquivAt ℝ x.val.1 hx) ε) ⊗ₜ[R]
            (eqToHom (GA.chartLine_of_bd (boundaryAtlas S φ hv) I y.val y.property R)).hom
              (e I x y.val p t w))) →
    HA.pointMap R (⟨(0, y), hyM⟩ : M)
        ((0 : VFC.Rn n), (0 : GA.E (boundaryAtlas S φ hv).lab I)) k χ hchart a =
      HA.relCast R
        (congrArg (HA.pointH R ((0 : VFC.Rn n), (0 : GA.E (boundaryAtlas S φ hv).lab I))) h2)
        (HA.pointCross R l (0 : VFC.Rn n) (0 : GA.E (boundaryAtlas S φ hv).lab I) n
          (GA.dimE (boundaryAtlas S φ hv).lab I)
          (HA.relCast R (vectorOrientation_eq R n (VFC.Rn n))
              (orientationMap R n
                ((trivializationAt (VFC.Rn n) (TangentFibre n B)
                    x.val.1).continuousLinearEquivAt ℝ x.val.1
                  (FiberBundle.mem_baseSet_trivializationAt (VFC.Rn n) (TangentFibre n B)
                    x.val.1))
                (θ x t ε)) ⊗ₜ[R]
            ((σ : ℤ) • w)))

/-- **Claim** (orientation of the cylinder atlas). -/
def CylinderOrientationStatement : Prop :=
  ∀ l : HA.RelativeShuffleLeibniz R,
    ∃ (O : GA.OrientationSystem ↥(famZeros S) R) (θ : CylFibreComparison R S O)
      (e : GA.OrientationIdentification (boundaryAtlas S φ hv) R O),
      IsCylStalkComparison R S O θ ∧ IsCylInteriorFrame R S φ hv l O θ e ∧
        GA.CompatibleIdentification (boundaryAtlas S φ hv) R O e

/-- **Claim** (the two ends): canonical frames with opposite signs. -/
def CylinderEndFrameStatement : Prop :=
  ∀ (l : HA.RelativeShuffleLeibniz R) (O : GA.OrientationSystem ↥(famZeros S) R)
    (θ : CylFibreComparison R S O)
    (e : GA.OrientationIdentification (boundaryAtlas S φ hv) R O),
    IsCylStalkComparison R S O θ → IsCylInteriorFrame R S φ hv l O θ e →
    GA.CompatibleIdentification (boundaryAtlas S φ hv) R O e →
    ∃ σ : ℤˣ, IsCylEndFrame R S φ hv l cylBot σ O θ e ∧
      IsCylEndFrame R S φ hv l cylEndOne (-σ) O θ e

end Cylinder

end ImplicitAtlas.Full.SA

end
