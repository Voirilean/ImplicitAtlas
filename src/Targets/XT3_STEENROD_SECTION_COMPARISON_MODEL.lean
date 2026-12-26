import ImplicitAtlas.Specs.Full.SA.SteenrodAndComparisonStatement
import ImplicitAtlas.Impl.Full.XP.Completion.SteenrodAndComparison.SectionComparisonProof.Model.Basic

open CategoryTheory TopologicalSpace Opposite Bundle
open scoped Manifold ContDiff Topology TensorProduct
open ImplicitAtlas ImplicitAtlas.Full ImplicitAtlas.Full.SA

theorem verify_XT3_STEENROD_SECTION_COMPARISON_MODEL :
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
    ∀ d : ℕ, d + r = n →
        ∀ (l : HA.RelativeShuffleLeibniz ℚ) (O' : GA.OrientationSystem ↥(VFC.zeros s) ℚ)
          (θ : FibreComparison ℚ s O') (e : GA.OrientationIdentification A.toGA ℚ O'),
          IsStalkComparison ℚ s O' θ → IsCanonicalSectionFrame ℚ s A l O' θ e →
            GA.CompatibleIdentification A.toGA ℚ O' e →
            ∀ (h' : GA.UnitsAt A.toGA.lab ℚ) (I' : VirtualInput A.toGA ℚ h' O') (hI : I'.e = e)
              (W : VirtualResolution I'),
              Nonempty (SectionModelComparison s A h' O' I' W) :=
  ImplicitAtlas.Impl.Full.XP.Completion.SteenrodAndComparison.SectionComparisonProof.Model.proved
