import ImplicitAtlas.Specs.Full.SA.SteenrodAndComparisonStatement
import ImplicitAtlas.Impl.Full.XP.Completion.SteenrodAndComparison.SectionComparisonProof.Model.Basic
import ImplicitAtlas.Impl.Full.XP.Completion.SteenrodAndComparison.SectionComparisonProof.Frame.Basic

open CategoryTheory TopologicalSpace Opposite Bundle
open scoped Manifold ContDiff Topology TensorProduct
open ImplicitAtlas ImplicitAtlas.Full ImplicitAtlas.Full.SA

noncomputable section

namespace ImplicitAtlas.Impl.Full.XP.Completion.SteenrodAndComparison.SectionComparisonProof.Match.Core

/-- The choice data entering the proof of Proposition 5.3.4: an admissible atlas choice, a
virtual resolution, its relative virtual class, and an absolute lift. -/
structure SectionMatchChoice
    {B : Type} [TopologicalSpace B] [T2Space B] {n r : ℕ} [ChartedSpace (VFC.Rn n) B]
    [IsManifold 𝓘(ℝ, VFC.Rn n) ∞ B] {E : B → Type} [∀ x, AddCommGroup (E x)]
    [∀ x, Module ℝ (E x)] [TopologicalSpace (TotalSpace (VFC.Rn r) E)] [∀ x, TopologicalSpace (E x)]
    [FiberBundle (VFC.Rn r) E] [VectorBundle ℝ (VFC.Rn r) E]
    [ContMDiffVectorBundle ∞ (VFC.Rn r) E 𝓘(ℝ, VFC.Rn n)]
    (oB : ∀ x : B, Orientation ℝ (TangentSpace 𝓘(ℝ, VFC.Rn n) x) (Fin n))
    (oE : ∀ x : B, Orientation ℝ (E x) (Fin r))
    {ι : Type} [DecidableEq ι] [Fintype ι]
    (s : VFC.Sec n r E) [CompactSpace ↥(VFC.zeros s)] (A : SectionDataAtlas s ι)
    [CompactSpace ↥A.toGA.boundary] : Type 3 where
  hor : VFC.orientedPair oB oE
  hcompact : IsCompact (VFC.zeros s)
  hpert : VFC.perturbations s
  l : HA.RelativeShuffleLeibniz ℚ
  O : GA.OrientationSystem ↥(VFC.zeros s) ℚ
  θ : FibreComparison ℚ s O
  e : GA.OrientationIdentification A.toGA ℚ O
  hst : IsStalkComparison ℚ s O θ
  hcf : IsCanonicalSectionFrame ℚ s A l O θ e
  hci : GA.CompatibleIdentification A.toGA ℚ O e
  h' : GA.UnitsAt A.toGA.lab ℚ
  I' : VirtualInput A.toGA ℚ h' O
  hI : I'.e = e
  W : VirtualResolution I'
  z_rel : ↥(relativeSteenrodH ℚ (W.T.lift.pushforward ℚ) ((n : ℤ) - r))
  hV : IsVirtualClass W z_rel
  z_loc : ↥((localSteenrod ℚ W.S.B).homology (-((n : ℤ) - r)))
  hlift : steenrodToRelative ℚ (W.T.lift.pushforward ℚ) ((n : ℤ) - r) z_loc = z_rel

section Defs

variable {B : Type} [TopologicalSpace B] [T2Space B] {n r : ℕ} [ChartedSpace (VFC.Rn n) B]
  [IsManifold 𝓘(ℝ, VFC.Rn n) ∞ B] {E : B → Type} [∀ x, AddCommGroup (E x)]
  [∀ x, Module ℝ (E x)] [TopologicalSpace (TotalSpace (VFC.Rn r) E)] [∀ x, TopologicalSpace (E x)]
  [FiberBundle (VFC.Rn r) E] [VectorBundle ℝ (VFC.Rn r) E]
  [ContMDiffVectorBundle ∞ (VFC.Rn r) E 𝓘(ℝ, VFC.Rn n)]
  {oB : ∀ x : B, Orientation ℝ (TangentSpace 𝓘(ℝ, VFC.Rn n) x) (Fin n)}
  {oE : ∀ x : B, Orientation ℝ (E x) (Fin r)}
  {ι : Type} [DecidableEq ι] [Fintype ι]
  {s : VFC.Sec n r E} [CompactSpace ↥(VFC.zeros s)] {A : SectionDataAtlas s ι}
  [CompactSpace ↥A.toGA.boundary]

/-- A global generator of the orientation coefficients from the completed Frame card. -/
noncomputable def SectionMatchChoice.gen (D : SectionMatchChoice oB oE s A) :
    ↥((VA.orientationSections D.O (∅ : Set ↥(VFC.zeros s))).obj
      (VA.fullSupport ↥(VFC.zeros s))) :=
  Classical.choose
    (ImplicitAtlas.Impl.Full.XP.Completion.SteenrodAndComparison.SectionComparisonProof.Frame.proved
      B n r E oB oE s D.hor D.O D.θ D.hst)

/-- The canonical model comparison produced by the completed Model card, for the data of a
`SectionMatchChoice`. -/
noncomputable def SectionMatchChoice.canonical (D : SectionMatchChoice oB oE s A) :
    SectionModelComparison s A D.h' D.O D.I' D.W :=
  ImplicitAtlas.Impl.Full.XP.Completion.SteenrodAndComparison.SectionComparisonProof.Model.sectionModel
    s A D.h' D.O D.I' D.W D.gen
    (ImplicitAtlas.Impl.Full.XP.Completion.SteenrodAndComparison.SectionComparisonProof.Model.isGenerator_of_valueAt
      s D.O D.gen fun x =>
        (Classical.choose_spec
          (ImplicitAtlas.Impl.Full.XP.Completion.SteenrodAndComparison.SectionComparisonProof.Frame.proved
            B n r E oB oE s D.hor D.O D.θ D.hst) x).1)

/-- The constant-coefficient Steenrod class attached to the choice data: the comparison image
of the absolute local lift. -/
noncomputable def SectionMatchChoice.z (D : SectionMatchChoice oB oE s A)
    (d : ℕ) (hdr : d + r = n) :
    SteenrodH ℚ ↥(VFC.zeros s) (d : ℤ) :=
  castSteenrodH (by omega : ((n : ℤ) - r) = (d : ℤ))
    (D.canonical.κ ((n : ℤ) - r) D.z_loc)

end Defs

end ImplicitAtlas.Impl.Full.XP.Completion.SteenrodAndComparison.SectionComparisonProof.Match.Core
end

namespace ImplicitAtlas.Impl.Full.XP.Completion.SteenrodAndComparison.SectionComparisonProof.Match.Core

/-- XP02 step 1 for a general Hausdorff base: admissible choice data exist (atlas orientation,
virtual input, resolution, virtual class and an absolute lift). -/
def SectionMatchDataAll : Prop :=
  ∀ (B : Type) [TopologicalSpace B] [T2Space B] (n r : ℕ) [ChartedSpace (VFC.Rn n) B]
  [IsManifold 𝓘(ℝ, VFC.Rn n) ∞ B] (E : B → Type) [∀ x, AddCommGroup (E x)]
  [∀ x, Module ℝ (E x)] [TopologicalSpace (TotalSpace (VFC.Rn r) E)] [∀ x, TopologicalSpace (E x)]
  [FiberBundle (VFC.Rn r) E] [VectorBundle ℝ (VFC.Rn r) E]
  [ContMDiffVectorBundle ∞ (VFC.Rn r) E 𝓘(ℝ, VFC.Rn n)]
  (oB : ∀ x : B, Orientation ℝ (TangentSpace 𝓘(ℝ, VFC.Rn n) x) (Fin n))
  (oE : ∀ x : B, Orientation ℝ (E x) (Fin r)) (ι : Type) [DecidableEq ι] [Fintype ι]
  (s : VFC.Sec n r E) [CompactSpace ↥(VFC.zeros s)] (A : SectionDataAtlas s ι)
  [CompactSpace ↥A.toGA.boundary],
  VFC.orientedPair oB oE → IsCompact (VFC.zeros s) → VFC.perturbations s →
    Nonempty (SectionMatchChoice oB oE s A)

/-- Prop. 5.3.4 agreement for the canonical comparison class of any choice datum, up to a
universal sign depending only on `(n, r)`: the chain-duality convention behind `D.z` and the
convention behind `VFC.realizes` differ by such a sign (cf. `SectionSignRegularCase`). -/
def SectionMatchAgreementFor (sign : ℕ → ℕ → ℤˣ) : Prop :=
  ∀ (B : Type) [TopologicalSpace B] [T2Space B] (n r : ℕ) [ChartedSpace (VFC.Rn n) B]
  [IsManifold 𝓘(ℝ, VFC.Rn n) ∞ B] (E : B → Type) [∀ x, AddCommGroup (E x)]
  [∀ x, Module ℝ (E x)] [TopologicalSpace (TotalSpace (VFC.Rn r) E)] [∀ x, TopologicalSpace (E x)]
  [FiberBundle (VFC.Rn r) E] [VectorBundle ℝ (VFC.Rn r) E]
  [ContMDiffVectorBundle ∞ (VFC.Rn r) E 𝓘(ℝ, VFC.Rn n)]
  (oB : ∀ x : B, Orientation ℝ (TangentSpace 𝓘(ℝ, VFC.Rn n) x) (Fin n))
  (oE : ∀ x : B, Orientation ℝ (E x) (Fin r)) (ι : Type) [DecidableEq ι] [Fintype ι]
  (s : VFC.Sec n r E) [CompactSpace ↥(VFC.zeros s)] (A : SectionDataAtlas s ι)
  [CompactSpace ↥A.toGA.boundary],
  VFC.orientedPair oB oE → IsCompact (VFC.zeros s) → VFC.perturbations s →
    ∀ d : ℕ, ∀ hdr : d + r = n, ∀ D : SectionMatchChoice oB oE s A,
      SectionAgreement oB oE s d (((sign n r : ℤ)) • D.z d hdr)

/-- Prop. 5.3.4 agreement: one sign function serves all bases, bundles, sections and data. -/
def SectionMatchAgreementAll : Prop :=
  ∃ sign : ℕ → ℕ → ℤˣ, SectionMatchAgreementFor sign

/-- The comparison-lifting clause of Prop. 5.3.4 for the canonical comparison class. -/
def SectionMatchComparisonAll : Prop :=
  ∀ (B : Type) [TopologicalSpace B] [T2Space B] (n r : ℕ) [ChartedSpace (VFC.Rn n) B]
  [IsManifold 𝓘(ℝ, VFC.Rn n) ∞ B] (E : B → Type) [∀ x, AddCommGroup (E x)]
  [∀ x, Module ℝ (E x)] [TopologicalSpace (TotalSpace (VFC.Rn r) E)] [∀ x, TopologicalSpace (E x)]
  [FiberBundle (VFC.Rn r) E] [VectorBundle ℝ (VFC.Rn r) E]
  [ContMDiffVectorBundle ∞ (VFC.Rn r) E 𝓘(ℝ, VFC.Rn n)]
  (oB : ∀ x : B, Orientation ℝ (TangentSpace 𝓘(ℝ, VFC.Rn n) x) (Fin n))
  (oE : ∀ x : B, Orientation ℝ (E x) (Fin r)) (ι : Type) [DecidableEq ι] [Fintype ι]
  (s : VFC.Sec n r E) [CompactSpace ↥(VFC.zeros s)] (A : SectionDataAtlas s ι)
  [CompactSpace ↥A.toGA.boundary],
  VFC.orientedPair oB oE → IsCompact (VFC.zeros s) → VFC.perturbations s →
    ∀ d : ℕ, ∀ hdr : d + r = n, ∀ D : SectionMatchChoice oB oE s A,
      ∀ (l : HA.RelativeShuffleLeibniz ℚ) (O' : GA.OrientationSystem ↥(VFC.zeros s) ℚ)
        (θ : FibreComparison ℚ s O') (e : GA.OrientationIdentification A.toGA ℚ O'),
        IsStalkComparison ℚ s O' θ → IsCanonicalSectionFrame ℚ s A l O' θ e →
          GA.CompatibleIdentification A.toGA ℚ O' e →
          ∀ (h' : GA.UnitsAt A.toGA.lab ℚ) (I' : VirtualInput A.toGA ℚ h' O') (hI : I'.e = e)
            (W : VirtualResolution I'),
            ∀ z_rel : ↥(relativeSteenrodH ℚ (W.T.lift.pushforward ℚ) ((n : ℤ) - r)),
              IsVirtualClass W z_rel →
              ∃ (C : SectionModelComparison s A h' O' I' W)
                (z_loc : ↥((localSteenrod ℚ W.S.B).homology (-((n : ℤ) - r)))),
                steenrodToRelative ℚ (W.T.lift.pushforward ℚ) ((n : ℤ) - r) z_loc = z_rel ∧
                C.κ ((n : ℤ) - r) z_loc = castSteenrodH (by omega) (D.z d hdr)

end ImplicitAtlas.Impl.Full.XP.Completion.SteenrodAndComparison.SectionComparisonProof.Match.Core
