/-
XP02 · Pardon §§5.3–5.4 —— `comparePerturbations` 的三步分解（SPEC，仅陈述）。

`SectionLiftAt` 的数据链分成三件事：数据存在（Prop. 5.3.4、Def. 5.4.2、P01/P02），
归一化比较存在（(5.0.2)、A.9.6、A.9.7、A.9.11），归一化比较给出的类与扰动类一致
（§5.4.2、路线图 §7）。本文件不假设其中任何一条成立。
-/
import ImplicitAtlas.Specs.Full.XP.PerturbationBridge
import ImplicitAtlas.Specs.Full.SA.SteenrodAndComparisonStatement

open Bundle
open scoped Manifold ContDiff

namespace ImplicitAtlas.Full.XP

/-- Every geometric section input has admissible atlas data: a section atlas with the covering
condition, the orientation data of Prop. 5.3.4, a virtual input using that identification, a
resolution, its relative virtual class and an absolute lift of it. -/
def PerturbationDataExists : Prop :=
  ∀ {B : Type} [TopologicalSpace B] [T2Space B] [SecondCountableTopology B] [CompactSpace B]
    {n r : ℕ} [ChartedSpace (VFC.Rn n) B] [IsManifold 𝓘(ℝ, VFC.Rn n) ∞ B]
    {E : B → Type} [∀ x, AddCommGroup (E x)] [∀ x, Module ℝ (E x)]
    [TopologicalSpace (TotalSpace (VFC.Rn r) E)] [∀ x, TopologicalSpace (E x)]
    [FiberBundle (VFC.Rn r) E] [VectorBundle ℝ (VFC.Rn r) E]
    [ContMDiffVectorBundle ∞ (VFC.Rn r) E 𝓘(ℝ, VFC.Rn n)]
    (oB : ∀ x : B, Orientation ℝ (TangentSpace 𝓘(ℝ, VFC.Rn n) x) (Fin n))
    (oE : ∀ x : B, Orientation ℝ (E x) (Fin r)), VFC.orientedPair oB oE →
    ∀ (s : VFC.Sec n r E) [CompactSpace ↥(VFC.zeros s)] (d : ℕ), d + r = n →
      ∃ (m : ℕ) (A : SA.SectionDataAtlas s (Fin m)),
        regularCover s (SA.toThickening A.datum) ∧
        ∀ [CompactSpace ↥A.toGA.boundary],
        ∃ (l : HA.RelativeShuffleLeibniz ℚ) (O : GA.OrientationSystem ↥(VFC.zeros s) ℚ)
          (θ : SA.FibreComparison ℚ s O) (e : GA.OrientationIdentification A.toGA ℚ O),
          SA.IsStalkComparison ℚ s O θ ∧ SA.IsCanonicalSectionFrame ℚ s A l O θ e ∧
          GA.CompatibleIdentification A.toGA ℚ O e ∧
          SA.KernelSignIdentification (R := ℚ) (oB := oB) (oE := oE) (s := s) (A := A) (d := d)
            l O θ e ∧
          ∃ (h : GA.UnitsAt A.toGA.lab ℚ) (I : SA.VirtualInput A.toGA ℚ h O) (_ : I.e = e)
            (W : SA.VirtualResolution I)
            (z_rel : ↥(SA.relativeSteenrodH ℚ (W.T.lift.pushforward ℚ) ((n : ℤ) - r)))
            (z_loc : ↥((SA.localSteenrod ℚ W.S.B).homology (-((n : ℤ) - r)))),
            SA.IsVirtualClass W z_rel ∧
              SA.steenrodToRelative ℚ (W.T.lift.pushforward ℚ) ((n : ℤ) - r) z_loc = z_rel

/-- For all admissible data there is a normalised model comparison. -/
def NormalisedComparisonExists : Prop :=
  ∀ {B : Type} [TopologicalSpace B] [T2Space B] [SecondCountableTopology B] [CompactSpace B]
    {n r : ℕ} [ChartedSpace (VFC.Rn n) B] [IsManifold 𝓘(ℝ, VFC.Rn n) ∞ B]
    {E : B → Type} [∀ x, AddCommGroup (E x)] [∀ x, Module ℝ (E x)]
    [TopologicalSpace (TotalSpace (VFC.Rn r) E)] [∀ x, TopologicalSpace (E x)]
    [FiberBundle (VFC.Rn r) E] [VectorBundle ℝ (VFC.Rn r) E]
    [ContMDiffVectorBundle ∞ (VFC.Rn r) E 𝓘(ℝ, VFC.Rn n)]
    (oB : ∀ x : B, Orientation ℝ (TangentSpace 𝓘(ℝ, VFC.Rn n) x) (Fin n))
    (oE : ∀ x : B, Orientation ℝ (E x) (Fin r)), VFC.orientedPair oB oE →
    ∀ (s : VFC.Sec n r E) [CompactSpace ↥(VFC.zeros s)] (d : ℕ), d + r = n →
      ∀ (m : ℕ) (A : SA.SectionDataAtlas s (Fin m)),
        regularCover s (SA.toThickening A.datum) →
        ∀ [CompactSpace ↥A.toGA.boundary]
          (l : HA.RelativeShuffleLeibniz ℚ) (O : GA.OrientationSystem ↥(VFC.zeros s) ℚ)
          (θ : SA.FibreComparison ℚ s O) (e : GA.OrientationIdentification A.toGA ℚ O),
          SA.IsStalkComparison ℚ s O θ → SA.IsCanonicalSectionFrame ℚ s A l O θ e →
          GA.CompatibleIdentification A.toGA ℚ O e →
          SA.KernelSignIdentification (R := ℚ) (oB := oB) (oE := oE) (s := s) (A := A) (d := d)
            l O θ e →
          ∀ (h : GA.UnitsAt A.toGA.lab ℚ) (I : SA.VirtualInput A.toGA ℚ h O), I.e = e →
            ∀ W : SA.VirtualResolution I,
              ∃ C : SA.SectionModelComparison s A h O I W,
                IsNormalisedComparison oB oE s A θ C

/-- For all admissible data, the class produced by a normalised comparison from the virtual
class agrees with the section (`SA.SectionAgreement`). -/
def NormalisedAgreement : Prop :=
  ∀ {B : Type} [TopologicalSpace B] [T2Space B] [SecondCountableTopology B] [CompactSpace B]
    {n r : ℕ} [ChartedSpace (VFC.Rn n) B] [IsManifold 𝓘(ℝ, VFC.Rn n) ∞ B]
    {E : B → Type} [∀ x, AddCommGroup (E x)] [∀ x, Module ℝ (E x)]
    [TopologicalSpace (TotalSpace (VFC.Rn r) E)] [∀ x, TopologicalSpace (E x)]
    [FiberBundle (VFC.Rn r) E] [VectorBundle ℝ (VFC.Rn r) E]
    [ContMDiffVectorBundle ∞ (VFC.Rn r) E 𝓘(ℝ, VFC.Rn n)]
    (oB : ∀ x : B, Orientation ℝ (TangentSpace 𝓘(ℝ, VFC.Rn n) x) (Fin n))
    (oE : ∀ x : B, Orientation ℝ (E x) (Fin r)), VFC.orientedPair oB oE →
    ∀ (s : VFC.Sec n r E) [CompactSpace ↥(VFC.zeros s)] (d : ℕ) (hd : d + r = n),
      ∀ (m : ℕ) (A : SA.SectionDataAtlas s (Fin m)),
        regularCover s (SA.toThickening A.datum) →
        ∀ [CompactSpace ↥A.toGA.boundary]
          (l : HA.RelativeShuffleLeibniz ℚ) (O : GA.OrientationSystem ↥(VFC.zeros s) ℚ)
          (θ : SA.FibreComparison ℚ s O) (e : GA.OrientationIdentification A.toGA ℚ O),
          SA.IsStalkComparison ℚ s O θ → SA.IsCanonicalSectionFrame ℚ s A l O θ e →
          GA.CompatibleIdentification A.toGA ℚ O e →
          SA.KernelSignIdentification (R := ℚ) (oB := oB) (oE := oE) (s := s) (A := A) (d := d)
            l O θ e →
          ∀ (h : GA.UnitsAt A.toGA.lab ℚ) (I : SA.VirtualInput A.toGA ℚ h O), I.e = e →
            ∀ (W : SA.VirtualResolution I) (C : SA.SectionModelComparison s A h O I W),
              IsNormalisedComparison oB oE s A θ C →
              ∀ (z_rel : ↥(SA.relativeSteenrodH ℚ (W.T.lift.pushforward ℚ) ((n : ℤ) - r)))
                (z_loc : ↥((SA.localSteenrod ℚ W.S.B).homology (-((n : ℤ) - r)))),
                SA.IsVirtualClass W z_rel →
                SA.steenrodToRelative ℚ (W.T.lift.pushforward ℚ) ((n : ℤ) - r) z_loc = z_rel →
                ∀ z : SA.SteenrodH ℚ ↥(VFC.zeros s) (d : ℤ),
                  C.κ ((n : ℤ) - r) z_loc =
                      SA.castSteenrodH (show (d : ℤ) = (n : ℤ) - r by omega) z →
                    SA.SectionAgreement oB oE s d z

end ImplicitAtlas.Full.XP
