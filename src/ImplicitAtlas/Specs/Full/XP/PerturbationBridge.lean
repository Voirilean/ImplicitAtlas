/-
XP02 · Pardon §5.3.4、§5.4.2、路线图 §7 —— 实际截面提升与逐邻域类的闭合比较（SPEC）

本文件只定义关系 `isSectionLift` 与命题 `comparePerturbations`（以及若干可直接证明的
引理），不假设命题成立。论文位置见 `notes/XP02.tex`。
-/
import Mathlib.Tactic
import ImplicitAtlas.Specs.SectionRegular
import ImplicitAtlas.Specs.Full.SA.ThomEuler
import ImplicitAtlas.Specs.Full.SA.SectionComparison

/-! # XP02：由实际截面图册产生的 Steenrod 类 -/

open Bundle
open scoped Manifold ContDiff

namespace ImplicitAtlas.Full.XP

/-! ## 零集的紧性（Pardon 5.3.4：`s⁻¹(0)` 紧） -/

section ZerosCompact

variable {B : Type} [TopologicalSpace B] [CompactSpace B] {n r : ℕ}
  [ChartedSpace (VFC.Rn n) B] [IsManifold 𝓘(ℝ, VFC.Rn n) ∞ B]
  {E : B → Type} [∀ x, AddCommGroup (E x)] [∀ x, Module ℝ (E x)]
  [TopologicalSpace (TotalSpace (VFC.Rn r) E)] [∀ x, TopologicalSpace (E x)]
  [FiberBundle (VFC.Rn r) E] [VectorBundle ℝ (VFC.Rn r) E]
  [ContMDiffVectorBundle ∞ (VFC.Rn r) E 𝓘(ℝ, VFC.Rn n)]

/-- The zero set of a section is, definitionally, the preimage of the zero section of the
total space under the map `x ↦ (x, s x)`. -/
theorem zeros_eq_preimage (s : VFC.Sec n r E) :
    VFC.zeros s = (fun x => (⟨x, s x⟩ : TotalSpace (VFC.Rn r) E)) ⁻¹' SA.zeroSectionSet r := rfl

/-- The zero set of a smooth section is closed (preimage of the closed zero section). -/
theorem isClosed_zeros (s : VFC.Sec n r E) : IsClosed (VFC.zeros s) := by
  rw [zeros_eq_preimage]
  exact IsClosed.preimage (s.contMDiff.continuous)
    (isOpen_compl_iff.mp (SA.isOpen_compl_zeroSectionSet r))

/-- Pardon 5.3.4 assumes `s⁻¹(0)` compact; over a compact base this is automatic. -/
theorem compactSpace_zeros (s : VFC.Sec n r E) : CompactSpace ↥(VFC.zeros s) :=
  isCompact_iff_compactSpace.mp (isClosed_zeros s).isCompact

end ZerosCompact

/-! ## 实际截面图册（P01/P02）与无边性 -/

section Boundaryless

variable {B : Type} [TopologicalSpace B] [T2Space B] [CompactSpace B] {n r : ℕ}
  [ChartedSpace (VFC.Rn n) B] [IsManifold 𝓘(ℝ, VFC.Rn n) ∞ B]
  {E : B → Type} [∀ x, AddCommGroup (E x)] [∀ x, Module ℝ (E x)]
  [TopologicalSpace (TotalSpace (VFC.Rn r) E)] [∀ x, TopologicalSpace (E x)]
  [FiberBundle (VFC.Rn r) E] [VectorBundle ℝ (VFC.Rn r) E]
  [ContMDiffVectorBundle ∞ (VFC.Rn r) E 𝓘(ℝ, VFC.Rn n)]

/-- Def. 5.3.1: the implicit atlas of a section has trivial covering groups, hence no
boundary; its boundary is literally empty. -/
theorem sectionAtlas_boundary_eq (m : ℕ) (s : VFC.Sec n r E) (A : SA.SectionDataAtlas s (Fin m))
    [CompactSpace ↥(VFC.zeros s)] : A.toGA.boundary = ∅ := by
  have h : A.toGA.Boundaryless := GA.ofTrivial_boundaryless _
  have h2 : A.toGA.charts.bd ∅ = ∅ := h ∅
  show A.toGA.base ⁻¹' A.toGA.charts.bd ∅ = ∅
  rw [h2, Set.preimage_empty]

/-- The boundary of a section atlas is compact (it is empty). -/
theorem compactSpace_sectionBoundary (m : ℕ) (s : VFC.Sec n r E) (A : SA.SectionDataAtlas s (Fin m))
    [CompactSpace ↥(VFC.zeros s)] : CompactSpace ↥A.toGA.boundary := by
  rw [sectionAtlas_boundary_eq m s A]
  exact Finite.compactSpace

end Boundaryless

/-! ## 提升关系 `isSectionLift`（Pardon 5.3.4、5.4.2；路线图 §7） -/

section Lift

variable {B : Type} [TopologicalSpace B] [T2Space B] [SecondCountableTopology B] [CompactSpace B]
  {n r : ℕ} [ChartedSpace (VFC.Rn n) B] [IsManifold 𝓘(ℝ, VFC.Rn n) ∞ B]
  {E : B → Type} [∀ x, AddCommGroup (E x)] [∀ x, Module ℝ (E x)]
  [TopologicalSpace (TotalSpace (VFC.Rn r) E)] [∀ x, TopologicalSpace (E x)]
  [FiberBundle (VFC.Rn r) E] [VectorBundle ℝ (VFC.Rn r) E]
  [ContMDiffVectorBundle ∞ (VFC.Rn r) E 𝓘(ℝ, VFC.Rn n)]
  (oB : ∀ x : B, Orientation ℝ (TangentSpace 𝓘(ℝ, VFC.Rn n) x) (Fin n))
  (oE : ∀ x : B, Orientation ℝ (E x) (Fin r))

/-- **Def. (XP02, relative to a fixed actual atlas).** The class `z` of the zero set is
*produced* from the finite section atlas `A : SectionDataAtlas s (Fin m)` by the following
chain, each link an equality or a hypothesis of Pardon:

* Prop. 5.3.4: the orientation sheaf of the atlas is trivialized by the fibre comparison `θ`
  with `e` (stalk comparison `o_X = o_B ⊗ o_E^∨`, canonical frames, compatibility with the
  atlas transitions, and the identification of canonical frames relative to the given
  orientations `oB`, `oE`: `o_B = θ(x)(t)(o_E)`, i.e. `SA.KernelSignIdentification`), and the
  virtual input `I` *uses* that identification: `I.e = e`.
* Def. 5.4.2: `z_rel` is the relative Steenrod virtual class of the resolution `W`
  (`IsVirtualClass W z_rel`), in virtual degree `dim B − dim E = (n : ℤ) − r`.
* The atlas has no boundary (5.3.1), so the relative class is the image of an absolute local
  class `z_loc`: `steenrodToRelative z_loc = z_rel`.
* The constant-coefficient class `z` is the image of `z_loc` under the model comparison `C`
  of `SA.SectionModelComparison` (an isomorphism commuting with both relative maps), in the
  degree `d` with `d + r = n`: `C.κ _ z_loc = castSteenrodH (by omega) z`.

The comparison enters only as *data* constrained by `SectionModelComparison`; nothing here
asserts its existence. -/
def SectionLiftAt (oB : ∀ x : B, Orientation ℝ (TangentSpace 𝓘(ℝ, VFC.Rn n) x) (Fin n))
    (oE : ∀ x : B, Orientation ℝ (E x) (Fin r)) (s : VFC.Sec n r E) (d : ℕ) (hd : d + r = n)
    (z : SA.SteenrodH ℚ ↥(VFC.zeros s) (d : ℤ)) {m : ℕ} (A : SA.SectionDataAtlas s (Fin m))
    [CompactSpace ↥(VFC.zeros s)] : Prop := by
  haveI : CompactSpace ↥A.toGA.boundary := compactSpace_sectionBoundary m s A
  exact
    ∃ (l : HA.RelativeShuffleLeibniz ℚ) (O : GA.OrientationSystem ↥(VFC.zeros s) ℚ)
      (θ : SA.FibreComparison ℚ s O) (e : GA.OrientationIdentification A.toGA ℚ O),
      SA.IsStalkComparison ℚ s O θ ∧ SA.IsCanonicalSectionFrame ℚ s A l O θ e ∧
        GA.CompatibleIdentification A.toGA ℚ O e ∧
        SA.KernelSignIdentification (R := ℚ) (oB := oB) (oE := oE) (s := s) (A := A) (d := d)
          l O θ e ∧
        ∃ (h : GA.UnitsAt A.toGA.lab ℚ) (I : SA.VirtualInput A.toGA ℚ h O) (hI : I.e = e)
          (W : SA.VirtualResolution I) (C : SA.SectionModelComparison s A h O I W)
          (z_rel : ↥(SA.relativeSteenrodH ℚ (W.T.lift.pushforward ℚ) ((n : ℤ) - r)))
          (z_loc : ↥((SA.localSteenrod ℚ W.S.B).homology (-((n : ℤ) - r)))),
          SA.IsVirtualClass W z_rel ∧
            SA.steenrodToRelative ℚ (W.T.lift.pushforward ℚ) ((n : ℤ) - r) z_loc = z_rel ∧
            C.κ ((n : ℤ) - r) z_loc = SA.castSteenrodH (by omega) z

/-- **Def. (XP02).** `z` is a *section lift* of the section `s` in degree `d` (`d + r = n`) under
the base orientation `oB` and the bundle orientation `oE` iff it is produced (as in
`SectionLiftAt`) by an *actual* finite section atlas of P01/P02: a `SectionDataAtlas` whose
underlying thickenings satisfy the covering condition `regularCover` (P01) and hence the atlas
axioms (P02). The chain terminates in `z` only through the virtual class of Def. 5.4.2 and the
trivialization of Prop. 5.3.4; it mentions neither `VFC.realizes` nor neighbourhood classes. -/
def isSectionLift (oB : ∀ x : B, Orientation ℝ (TangentSpace 𝓘(ℝ, VFC.Rn n) x) (Fin n))
    (oE : ∀ x : B, Orientation ℝ (E x) (Fin r)) (s : VFC.Sec n r E) (d : ℕ) (hd : d + r = n)
    (z : SA.SteenrodH ℚ ↥(VFC.zeros s) (d : ℤ)) : Prop := by
  haveI : CompactSpace ↥(VFC.zeros s) := compactSpace_zeros s
  exact ∃ (m : ℕ) (A : SA.SectionDataAtlas s (Fin m)),
    regularCover s (SA.toThickening A.datum) ∧ SectionLiftAt oB oE s d hd z A

end Lift

/-- **XP02 (Pardon 5.3.4, 5.4.2; roadmap §7).** For every oriented compact base and oriented
bundle, every section `s` and every `d` with `d + r = n`: a Steenrod class produced by an
actual finite section atlas exists, and every produced class casts the same neighbourhood
shadow as the perturbation classes of the upstream project (`SA.SectionAgreement`). This is a
project extension (not a statement of Pardon); negative virtual dimension is SA08's. -/
def comparePerturbations : Prop :=
  (∀ {B : Type} [TopologicalSpace B] [T2Space B] [SecondCountableTopology B] [CompactSpace B]
    {n r : ℕ} [ChartedSpace (VFC.Rn n) B] [IsManifold 𝓘(ℝ, VFC.Rn n) ∞ B]
    {E : B → Type} [∀ x, AddCommGroup (E x)] [∀ x, Module ℝ (E x)]
    [TopologicalSpace (TotalSpace (VFC.Rn r) E)] [∀ x, TopologicalSpace (E x)]
    [FiberBundle (VFC.Rn r) E] [VectorBundle ℝ (VFC.Rn r) E]
    [ContMDiffVectorBundle ∞ (VFC.Rn r) E 𝓘(ℝ, VFC.Rn n)]
    (oB : ∀ x : B, Orientation ℝ (TangentSpace 𝓘(ℝ, VFC.Rn n) x) (Fin n))
    (oE : ∀ x : B, Orientation ℝ (E x) (Fin r)), VFC.orientedPair oB oE →
    ∀ (s : VFC.Sec n r E) (d : ℕ) (hd : d + r = n),
      (∃ z, isSectionLift oB oE s d hd z) ∧
      ∀ z, isSectionLift oB oE s d hd z → SA.SectionAgreement oB oE s d z)

end ImplicitAtlas.Full.XP
