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

/-! ## 比较映射的归一化（Pardon 5.3.4、(5.0.2)、A.9.6、A.9.11）

`SA.SectionModelComparison` 只要求 `κ` 是与相对映射交换的某个同构，任何可逆标量倍仍满足全部
字段。这里把 `κ` 钉死为由定向平凡化诱导的典范常系数模型同构：局部模型向量 `m` 与定向生成元
`t` 配对，单形生成元 `(σ, m)` 映到 `⟨m, t⟩ • σ`。 -/

section ConstantModel

open CategoryTheory

variable {X : Type} [TopologicalSpace X] {F : HA.CompactModule ℚ X}
  (S : SA.DualSetup F (ModuleCat.of ℚ ℚ)) (t : ∀ x : X, HA.compactStalk F x)

/-- The coordinate `⟨m, t(x)⟩` of a model vector `m` of the piece `v` of `T` on the germ `t x`,
at a point `x` of the closure of `v`. -/
noncomputable def modelCoordinate (T : S.B.Refines) (v : ↥T.val.parts) (x : X) (hx : x ∈ closure v.val) :
    S.B.model (S.B.key T v) →ₗ[ℚ] ℚ :=
  LinearMap.applyₗ (t x) ∘ₗ
    SA.germPair F (ModuleCat.of ℚ ℚ) S.B S.θ S.ev (S.B.key T v) x (S.B.incl T v hx)

/-- `T` is fine for `t`: on the closure of every piece the coordinates of `t` are constant. -/
def IsFineFor (T : S.B.Refines) : Prop :=
  ∀ (v : ↥T.val.parts) (x y : X) (hx : x ∈ closure v.val) (hy : y ∈ closure v.val),
    modelCoordinate S t T v x hx = modelCoordinate S t T v y hy

/-- The refinements of the base partition which are fine for `t`. -/
abbrev FineRefines := {T : S.B.Refines // IsFineFor S t T}

/-- The inclusion of the fine refinements into all refinements. -/
def fineInclusion : FineRefines S t →o S.B.Refines := OrderHom.Subtype.val _

/-- The fine refinements, seen as partitions of `X`. -/
def fineForget : FineRefines S t →o SA.Pieces X := S.B.forget.comp (fineInclusion S t)

/-- The degree `-p` chains of the local system on the refinement `T`, as transport chains. -/
noncomputable def localChain (A : SA.AdaptedPartition ℚ X) (T : A.Refines) : (p : ℕ) →
    SA.transportGroup ℚ (A.transport T) p →ₗ[ℚ]
      ((SA.localNerveSystem ℚ A).obj T).X (-(p : ℤ))
  | 0 => LinearMap.id
  | _ + 1 => LinearMap.id

/-- `e` is the constant-model map determined by `t`: it sends the generator `(σ, m)` to
`⟨m, t⟩ • σ` (the constant-coefficient comparison `(S, r) ↦ r • S` of
`SA.ConstantModelStatement`, after trivialising the local system by `t`). -/
def IsConstantModelMap
    (e : SA.InverseComplex.Hom ((SA.localNerveSystem ℚ S.B).reindex (fineInclusion S t))
      ((SA.nerveSystem ℚ X).reindex (fineForget S t))) : Prop :=
  ∀ (T : FineRefines S t) (p : ℕ) (σ : SA.nerveFaces T.val.val p)
    (m : (S.B.transport T.val).fiber (SA.transportMin σ)) (x : X)
    (hx : x ∈ closure (SA.transportMin σ).val),
    SA.nerveCoordinates ℚ T.val.val p
        ((e.app T).f (-(p : ℤ)) (localChain S.B T.val p (DirectSum.lof ℚ _ _ σ m))) =
      modelCoordinate S t T.val (SA.transportMin σ) x hx m • Finsupp.single σ 1

end ConstantModel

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

/-- `u ∈ o_{S,x}` is the generator prescribed by the orientations (Prop. 5.3.4): read in the
trivialisations, `θ(x)(u)` carries the orientation class of `E_x` to that of `T_xB`, i.e.
`o_B = θ(x)(u)(o_E)`. -/
def IsOrientedGenerator (s : VFC.Sec n r E) [CompactSpace ↥(VFC.zeros s)]
    (O : GA.OrientationSystem ↥(VFC.zeros s) ℚ) (θ : SA.FibreComparison ℚ s O)
    (x : ↥(VFC.zeros s)) (u : O.fiber x) : Prop :=
  ∃ (ε : SA.vectorOrientation ℚ r (E x.val))
    (η : SA.vectorOrientation ℚ n (SA.TangentFibre n B x.val)),
    SA.orientationMap ℚ r ((trivializationAt (VFC.Rn r) E x.val).continuousLinearEquivAt ℝ x.val
        (FiberBundle.mem_baseSet_trivializationAt (VFC.Rn r) E x.val)) ε =
      SA.orientationClass ℚ r (VFC.fibreOrientation oE x.val) ∧
    SA.orientationMap ℚ n
        ((trivializationAt (VFC.Rn n) (SA.TangentFibre n B) x.val).continuousLinearEquivAt ℝ x.val
          (FiberBundle.mem_baseSet_trivializationAt (VFC.Rn n) (SA.TangentFibre n B) x.val)) η =
      SA.orientationClass ℚ n (oB x.val) ∧
    θ x u ε = η

/-- **Normalisation of the model comparison** (Pardon 5.3.4, (5.0.2), A.9.6, A.9.11). `C.κ` is the
comparison induced by the oriented trivialisation:

* `t` is the germ of the orientation generator of `oB`, `oE`, `θ` (`IsOrientedGenerator`);
* on the refinements of `W.S.B.base` which are fine for `t`, a map of inverse systems `e` sends
  `(σ, m)` to `⟨m, t⟩ • σ`;
* restriction of the constant-coefficient classes to these refinements is injective in cohomology
  (cofinal restriction, A.9.7), so that the last condition determines `C.κ`;
* `C.κ` followed by restriction is restriction followed by the map induced by `e`. -/
def IsNormalisedComparison (s : VFC.Sec n r E) [CompactSpace ↥(VFC.zeros s)] {m : ℕ}
    (A : SA.SectionDataAtlas s (Fin m)) [CompactSpace ↥A.toGA.boundary]
    {h : GA.UnitsAt A.toGA.lab ℚ} {O : GA.OrientationSystem ↥(VFC.zeros s) ℚ}
    (θ : SA.FibreComparison ℚ s O) {I : SA.VirtualInput A.toGA ℚ h O}
    {W : SA.VirtualResolution I} (C : SA.SectionModelComparison s A h O I W) : Prop :=
  ∃ t : ∀ x : ↥(VFC.zeros s), HA.compactStalk (VA.orientationSections O ∅) x,
    (∀ x, IsOrientedGenerator oB oE s O θ x
      (VA.valueAt O ∅ ⟨{x}, isCompact_singleton⟩ x (Set.mem_singleton x) (t x))) ∧
    (∀ k : ℤ, CategoryTheory.Mono (HomologicalComplex.homologyMap
      (SA.limitRestriction (SA.nerveSystem ℚ ↥(VFC.zeros s)) (fineForget W.S t)) (-k))) ∧
    ∃ e, IsConstantModelMap W.S t e ∧
      ∀ k : ℤ, CategoryTheory.CategoryStruct.comp (C.κ k) (HomologicalComplex.homologyMap
          (SA.limitRestriction (SA.nerveSystem ℚ ↥(VFC.zeros s)) (fineForget W.S t)) (-k)) =
        HomologicalComplex.homologyMap
          (CategoryTheory.CategoryStruct.comp
            (SA.limitRestriction (SA.localNerveSystem ℚ W.S.B) (fineInclusion W.S t))
            (SA.derivedLimitMap e)) (-k)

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
* `C` is normalised (`IsNormalisedComparison`): `C.κ` is the constant-model comparison induced by
  the oriented trivialisation, not an arbitrary isomorphism.

The comparison enters only as *data* constrained by `SectionModelComparison` and
`IsNormalisedComparison`; nothing here asserts its existence. -/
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
            IsNormalisedComparison oB oE s A θ C ∧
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

