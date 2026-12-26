import ImplicitAtlas.Specs.Full.SA.SteenrodAndComparisonStatement
import ImplicitAtlas.Impl.Full.XP.Completion.SteenrodAndComparison.SectionComparisonProof.Frame.Basic

open CategoryTheory TopologicalSpace Opposite Bundle
open scoped Manifold ContDiff Topology TensorProduct
open ImplicitAtlas ImplicitAtlas.Full ImplicitAtlas.Full.SA

theorem verify_XT3_STEENROD_SECTION_COMPARISON_MODEL_FRAME :
    ∀ (B : Type) [TopologicalSpace B] [T2Space B] (n r : ℕ) [ChartedSpace (VFC.Rn n) B]
    [IsManifold 𝓘(ℝ, VFC.Rn n) ∞ B] (E : B → Type) [∀ x, AddCommGroup (E x)]
    [∀ x, Module ℝ (E x)] [TopologicalSpace (TotalSpace (VFC.Rn r) E)] [∀ x, TopologicalSpace (E x)]
    [FiberBundle (VFC.Rn r) E] [VectorBundle ℝ (VFC.Rn r) E]
    [ContMDiffVectorBundle ∞ (VFC.Rn r) E 𝓘(ℝ, VFC.Rn n)]
    (oB : ∀ x : B, Orientation ℝ (TangentSpace 𝓘(ℝ, VFC.Rn n) x) (Fin n))
    (oE : ∀ x : B, Orientation ℝ (E x) (Fin r))
    (s : VFC.Sec n r E) [CompactSpace ↥(VFC.zeros s)],
    VFC.orientedPair oB oE →
    ∀ (O' : GA.OrientationSystem ↥(VFC.zeros s) ℚ) (θ : FibreComparison ℚ s O'),
      IsStalkComparison ℚ s O' θ →
      ∃ a : ↥((VA.orientationSections O' (∅ : Set ↥(VFC.zeros s))).obj
          (VA.fullSupport ↥(VFC.zeros s))),
        ∀ x : ↥(VFC.zeros s),
          Function.Bijective (fun c : ℚ => c •
              (VA.valueAt O' ∅ (VA.fullSupport ↥(VFC.zeros s)) x (Set.mem_univ x)).hom a) ∧
          ∃ ε : vectorOrientation ℚ r (E x.val),
            orientationMap ℚ r ((trivializationAt (VFC.Rn r) E x.val).continuousLinearEquivAt ℝ
                x.val (FiberBundle.mem_baseSet_trivializationAt (VFC.Rn r) E x.val)) ε =
              orientationClass ℚ r (VFC.fibreOrientation oE x.val) ∧
            orientationMap ℚ n
                ((trivializationAt (VFC.Rn n) (TangentFibre n B) x.val).continuousLinearEquivAt ℝ
                x.val (FiberBundle.mem_baseSet_trivializationAt (VFC.Rn n) (TangentFibre n B) x.val))
                (θ x ((VA.valueAt O' ∅ (VA.fullSupport ↥(VFC.zeros s)) x (Set.mem_univ x)).hom a) ε) =
              orientationClass ℚ n (oB x.val) :=
  ImplicitAtlas.Impl.Full.XP.Completion.SteenrodAndComparison.SectionComparisonProof.Frame.proved
