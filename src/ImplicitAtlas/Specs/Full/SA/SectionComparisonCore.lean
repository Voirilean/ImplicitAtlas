import ImplicitAtlas.Specs.Full.SA.NeighborhoodShadow
import ImplicitAtlas.Specs.Full.SA.SectionEuler
import ImplicitAtlas.Specs.Full.SA.DerivedVirtualClass
import ImplicitAtlas.Specs.Full.SA.SteenrodChains
import ImplicitAtlas.Specs.Full.SA.RelativeSteenrodCone
import ImplicitAtlas.Specs.Full.SA.LocalNerveSystem
import ImplicitAtlas.Specs.Full.SA.SectionAtlas
import ImplicitAtlas.Specs.Full.SA.ThomEuler

/-!
# SA08 汇点 A · 截面比较核心（SPEC）

Pardon §5.3–5.4 与路线图 §7 的截面比较核心。本文件只做陈述：

* `SectionAgreement`：锁定的 target（路线图 §7 `neighborhoodShadow([S]^vir) = [S]^vir_pert`）；
* `SectionModelComparison` / `SectionComparisonStatement`：Pardon 的相对 Steenrod 虚拟类
  （Def. 5.4.2，系数在定向层 `o_S` 的局部模型中）对每个允许的图册选择提升为同一个
  常系数 Steenrod 类 `z`，且 `z` 与截面符合；`n < r` 时单列 VFC 的 `negativeTheorem`；
* `orientationClass` / `KernelSignIdentification`：VFC 的“核基在前”符号 `kernelSign` 与
  Prop. 5.3.4 典范标架给出的定向 `o_B = θ(t)(o_E)` 的识别。

全部 `…Statement` / `…Identification` 均为待证 claim，不含任何构造。
-/

noncomputable section

namespace ImplicitAtlas.Full.SA

open CategoryTheory Bundle

open scoped Manifold ContDiff

/-! ### 截面符合（锁定的 target） -/

section Agreement

variable {B : Type} [TopologicalSpace B] {n r : ℕ} [ChartedSpace (VFC.Rn n) B]
  [IsManifold 𝓘(ℝ, VFC.Rn n) ∞ B] {E : B → Type} [∀ x, AddCommGroup (E x)]
  [∀ x, Module ℝ (E x)] [TopologicalSpace (TotalSpace (VFC.Rn r) E)]
  [∀ x, TopologicalSpace (E x)] [FiberBundle (VFC.Rn r) E] [VectorBundle ℝ (VFC.Rn r) E]
  [ContMDiffVectorBundle ∞ (VFC.Rn r) E 𝓘(ℝ, VFC.Rn n)]
variable (oB : ∀ x : B, Orientation ℝ (TangentSpace 𝓘(ℝ, VFC.Rn n) x) (Fin n))
  (oE : ∀ x : B, Orientation ℝ (E x) (Fin r))

/-- **Definition** (roadmap §7, `neighborhoodShadow([S]^vir) = [S]^vir_perturbation`): the
Steenrod class `z` of the zero set `S = zeros s` *agrees with the section* when its window
shadow (SA07, `IsWindowShadow`) is the perturbation virtual class `v`, which realizes every
localized perturbation through every fundamental representative (upstream `VFC.realizes`, so
`VFC.classTheorem` gives uniqueness and the regular-point reduction), and is the unique such
class, ambient class included.  This is the locked target; the shape must not change. -/
def SectionAgreement (s : VFC.Sec n r E) (d : ℕ) (z : SteenrodH ℚ ↥(VFC.zeros s) (d : ℤ)) :
    Prop :=
  ∃ v : VFC.LocalClass d (VFC.zeros s), IsWindowShadow d (VFC.zeros s) z v ∧
    VFC.realizes oB oE s v ∧
    ∀ w : VFC.LocalClass d (VFC.zeros s), VFC.realizes oB oE s w →
      v = w ∧ VFC.ambient s v = VFC.ambient s w

end Agreement

/-! ### 局部模型与常系数模型的比较（路线图 §7） -/

section Cast

variable {S : Type} [TopologicalSpace S]

/-- Transport of a Steenrod class along an equality of degrees (bookkeeping only). -/
def castSteenrodH {k l : ℤ} (h : k = l) (z : SteenrodH ℚ S k) : SteenrodH ℚ S l :=
  cast (congrArg (fun j => (SteenrodH ℚ S j : Type)) h) z

end Cast

section Comparison

variable {B : Type} [TopologicalSpace B] [T2Space B] [SecondCountableTopology B] [CompactSpace B]
  {n r : ℕ} [ChartedSpace (VFC.Rn n) B] [IsManifold 𝓘(ℝ, VFC.Rn n) ∞ B] {E : B → Type}
  [∀ x, AddCommGroup (E x)] [∀ x, Module ℝ (E x)] [TopologicalSpace (TotalSpace (VFC.Rn r) E)]
  [∀ x, TopologicalSpace (E x)] [FiberBundle (VFC.Rn r) E] [VectorBundle ℝ (VFC.Rn r) E]
  [ContMDiffVectorBundle ∞ (VFC.Rn r) E 𝓘(ℝ, VFC.Rn n)]
variable (oB : ∀ x : B, Orientation ℝ (TangentSpace 𝓘(ℝ, VFC.Rn n) x) (Fin n))
  (oE : ∀ x : B, Orientation ℝ (E x) (Fin r))
variable {ι : Type} [DecidableEq ι] [Fintype ι] (s : VFC.Sec n r E) [CompactSpace ↥(VFC.zeros s)]
  (A : SectionDataAtlas s ι) (h : GA.UnitsAt A.toGA.lab ℚ)
  (O : GA.OrientationSystem ↥(VFC.zeros s) ℚ) [CompactSpace ↥A.toGA.boundary]

/-- The comparison, for one choice of atlas data, between Pardon's local Steenrod model of the
section atlas with coefficients in the orientation sheaf `o_S` (SA05, Def. 5.4.2) and the
constant-coefficient Steenrod model of SA04/SA07 on `S = zeros s`: a degree-wise family which
trivializes `o_S` through `o_B ⊗ o_E^∨` (Prop. 5.3.4), is an isomorphism in every degree, and
intertwines the absolute → relative maps of the two models for the pair `(S, ∂S)`. -/
structure SectionModelComparison (I : VirtualInput A.toGA ℚ h O) (W : VirtualResolution I) where
  κ : (k : ℤ) → (localSteenrod ℚ W.S.B).homology (-k) ⟶ SteenrodH ℚ ↥(VFC.zeros s) k
  κrel : (k : ℤ) →
    relativeSteenrodH ℚ (W.T.lift.pushforward ℚ) k ⟶ relativeSteenrodChainsH ℚ A.toGA.boundary k
  iso : ∀ k, IsIso (κ k)
  toRelative : ∀ k, κ k ≫ steenrodChainsToRelative ℚ A.toGA.boundary k =
    steenrodToRelative ℚ (W.T.lift.pushforward ℚ) k ≫ κrel k

/-- **Claim** (Pardon §5.4.2, Prop. 5.3.4 and roadmap §7, `pardonShadow_eq_localClass`).
Under exactly the applicability conditions of the upstream section theorem (`orientedPair`,
compact zero set, `perturbations`, `d + r = n`):

* in strictly negative degree (`n < r`) the assertion is the upstream `negativeTheorem` and the
  negative degree is not truncated to `0`;
* for every `d` with `d + r = n` there is a single Steenrod class `z` of `S` with
  `SectionAgreement oB oE s d z`, and for **every** allowed choice of atlas data — Prop. 5.3.4's
  `l O θ e` satisfying `IsStalkComparison`, `IsCanonicalSectionFrame`,
  `CompatibleIdentification`, any units `h'`, any `VirtualInput` `I'` with `I'.e = e`, any
  `VirtualResolution` `W` — the comparison `SectionModelComparison` exists, and the relative
  virtual class `[S]^vir = z_rel` of Def. 5.4.2 (`IsVirtualClass`) lifts to an absolute class
  `z_loc` of the local model which the comparison carries to that same `z`.

The existence of the comparison and the agreement are conclusions, never hypotheses. -/
def SectionComparisonStatement : Prop :=
  VFC.orientedPair oB oE → IsCompact (VFC.zeros s) → VFC.perturbations s →
    (n < r → VFC.negativeTheorem s) ∧
    ∀ d : ℕ, ∀ hdr : d + r = n,
      ∃ z : SteenrodH ℚ ↥(VFC.zeros s) (d : ℤ), SectionAgreement oB oE s d z ∧
        ∀ (l : HA.RelativeShuffleLeibniz ℚ) (O' : GA.OrientationSystem ↥(VFC.zeros s) ℚ)
          (θ : FibreComparison ℚ s O') (e : GA.OrientationIdentification A.toGA ℚ O'),
          IsStalkComparison ℚ s O' θ → IsCanonicalSectionFrame ℚ s A l O' θ e →
            GA.CompatibleIdentification A.toGA ℚ O' e →
            ∀ (h' : GA.UnitsAt A.toGA.lab ℚ) (I' : VirtualInput A.toGA ℚ h' O') (hI : I'.e = e)
              (W : VirtualResolution I'),
              Nonempty (SectionModelComparison s A h' O' I' W) ∧
              ∀ z_rel : ↥(relativeSteenrodH ℚ (W.T.lift.pushforward ℚ) ((n : ℤ) - r)),
                IsVirtualClass W z_rel →
                ∃ (C : SectionModelComparison s A h' O' I' W)
                  (z_loc : ↥((localSteenrod ℚ W.S.B).homology (-((n : ℤ) - r)))),
                  steenrodToRelative ℚ (W.T.lift.pushforward ℚ) ((n : ℤ) - r) z_loc = z_rel ∧
                  C.κ ((n : ℤ) - r) z_loc = castSteenrodH (by omega) z

end Comparison

/-! ### 核基在前的符号与 Prop. 5.3.4 的典范标架 -/

section KernelSign

variable (R : Type) [CommRing R]
variable {B : Type} [TopologicalSpace B] [T2Space B] {n r : ℕ} [ChartedSpace (VFC.Rn n) B]
  [IsManifold 𝓘(ℝ, VFC.Rn n) ∞ B] {E : B → Type} [∀ x, AddCommGroup (E x)]
  [∀ x, Module ℝ (E x)] [TopologicalSpace (TotalSpace (VFC.Rn r) E)]
  [∀ x, TopologicalSpace (E x)] [FiberBundle (VFC.Rn r) E] [VectorBundle ℝ (VFC.Rn r) E]
  [ContMDiffVectorBundle ∞ (VFC.Rn r) E 𝓘(ℝ, VFC.Rn n)]
variable (oB : ∀ x : B, Orientation ℝ (TangentSpace 𝓘(ℝ, VFC.Rn n) x) (Fin n))
  (oE : ∀ x : B, Orientation ℝ (E x) (Fin r))
variable {ι : Type} [DecidableEq ι] (s : VFC.Sec n r E) [CompactSpace ↥(VFC.zeros s)]
  (A : SectionDataAtlas s ι) {d : ℕ}

/-- The local orientation class (Pardon A.6.2 at the origin) carried by a basis-orientation `o`
of the model fibre `ℝ^m`: the standard generator when the standard basis is `o`-positive, its
negative otherwise. -/
def orientationClass (m : ℕ) (o : Orientation ℝ (VFC.Rn m) (Fin m)) :
    vectorOrientation R m (VFC.Rn m) := by
  classical
  exact (if VFC.frameSign (EuclideanSpace.basisFun (Fin m) ℝ).toBasis o = 1 then (1 : R)
    else (-1 : R)) • standardGenerator R m

/-- **Claim** (Pardon §5.3, (5.3.1) and Prop. 5.3.4; upstream `VFC.kernelSign`,
`VFC.zeroChart`).  For canonical-orientation data of Prop. 5.3.4, at every point `x` of the zero
set carrying a `d`-chart `φ` with kernel sign `a`, and for every witness `(b, v, w)` of the
kernel-first sign (kernel basis `dφ(∂₁), …, dφ(∂_d)` first, then lifts `v` of the fibre basis
`b`):

* the fibre orientation `oE` and the orientation `oB` of `T_xB` are read as local orientation
  classes `ε` and `θ x t ε` of a single element `t` of the orientation system `O` at `x`:
  `o_B = θ(x)(t)(o_E)`, the identification of the canonical frames;
* the kernel sign `a` is the sign of the kernel-first frame `w` against `o_B` times the sign of
  `b` against the fibre orientation — the convention of (5.3.1) read with the kernel first. -/
def KernelSignIdentification (l : HA.RelativeShuffleLeibniz R)
    (O : GA.OrientationSystem ↥(VFC.zeros s) R) (θ : FibreComparison R s O)
    (e : GA.OrientationIdentification A.toGA R O) : Prop :=
  IsStalkComparison R s O θ → IsCanonicalSectionFrame R s A l O θ e →
    GA.CompatibleIdentification A.toGA R O e →
    ∀ (x : ↥(VFC.zeros s)) (φ : PartialHomeomorph (VFC.Rn d) ↥(VFC.zeros s)) (a : ℚ),
      VFC.zeroChart oB oE s x φ a →
      ∀ (hd : d + r = n) (b : Basis (Fin r) ℝ (VFC.Rn r)) (v : Fin r → VFC.Rn n)
        (w : Basis (Fin n) ℝ (VFC.Rn n)),
        (∀ j, VFC.vertical s x.val (v j) = b j) →
        (∀ i : Fin (d + r), w (Fin.cast hd i) =
          Fin.append (fun j : Fin d => fderiv ℝ (fun y => chartAt (VFC.Rn n) x.val (φ y).val) 0
            (EuclideanSpace.single j 1)) v i) →
        ∃ (t : O.fiber x) (ε : vectorOrientation R r (E x.val)),
          orientationMap R r ((trivializationAt (VFC.Rn r) E x.val).continuousLinearEquivAt ℝ x.val
              (FiberBundle.mem_baseSet_trivializationAt (VFC.Rn r) E x.val)) ε =
            orientationClass R r (VFC.fibreOrientation oE x.val) ∧
          orientationMap R n
              ((trivializationAt (VFC.Rn n) (TangentFibre n B) x.val).continuousLinearEquivAt ℝ
              x.val (FiberBundle.mem_baseSet_trivializationAt (VFC.Rn n) (TangentFibre n B) x.val))
              (θ x t ε) =
            orientationClass R n (oB x.val) ∧
          a = VFC.frameSign w (oB x.val) * VFC.frameSign b (VFC.fibreOrientation oE x.val)

end KernelSign

end ImplicitAtlas.Full.SA

end
