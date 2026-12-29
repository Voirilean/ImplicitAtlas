import ImplicitAtlas.Specs.Full.SA.SteenrodAndComparisonStatement

open CategoryTheory TopologicalSpace Opposite Bundle
open scoped Manifold ContDiff Topology TensorProduct

noncomputable section
namespace ImplicitAtlas.Full.SA

/-- Data produced by the compactly supported transverse perturbation in the proof of
Pardon, Proposition 5.3.4. The compact zero track is explicit for the homotopy theorem. -/
structure RegularizedSectionData {B : Type} [TopologicalSpace B] {n r : ℕ}
    [ChartedSpace (VFC.Rn n) B] [IsManifold 𝓘(ℝ, VFC.Rn n) ∞ B]
    (E : B → Type) [∀ x, AddCommGroup (E x)] [∀ x, Module ℝ (E x)]
    [TopologicalSpace (TotalSpace (VFC.Rn r) E)] [∀ x, TopologicalSpace (E x)]
    [FiberBundle (VFC.Rn r) E] [VectorBundle ℝ (VFC.Rn r) E]
    [ContMDiffVectorBundle ∞ (VFC.Rn r) E 𝓘(ℝ, VFC.Rn n)]
    (s : VFC.Sec n r E) where
  endpoint : VFC.Sec n r E
  endpoint_compact : IsCompact (VFC.zeros endpoint)
  endpoint_regular : VFC.regular endpoint
  homotopy : SectionHomotopy r E
  start : ∀ b, homotopy.val (b, 0) = s b
  finish : ∀ b, homotopy.val (b, 1) = endpoint b
  track_compact :
    compactZeroTrack (zeroSectionSet r (E := E)) (homotopy.toMap r)

/-- Uniform existence of compact-zero-track regularizations for the section domain of
Proposition 5.3.4. -/
def SectionSignRegularization : Prop :=
  ∀ (B : Type) [TopologicalSpace B] [T2Space B] [MetrizableSpace B] (n r : ℕ)
    [ChartedSpace (VFC.Rn n) B] [IsManifold 𝓘(ℝ, VFC.Rn n) ∞ B]
    (E : B → Type) [∀ x, AddCommGroup (E x)] [∀ x, Module ℝ (E x)]
    [TopologicalSpace (TotalSpace (VFC.Rn r) E)] [∀ x, TopologicalSpace (E x)]
    [FiberBundle (VFC.Rn r) E] [VectorBundle ℝ (VFC.Rn r) E]
    [ContMDiffVectorBundle ∞ (VFC.Rn r) E 𝓘(ℝ, VFC.Rn n)]
    (s : VFC.Sec n r E) [CompactSpace ↥(VFC.zeros s)],
    Nonempty (RegularizedSectionData E s)

/-- The regular-section clause with a fixed dimension-dependent sign. -/
def SectionSignRegularCaseFor (sign : ℕ → ℕ → ℤˣ) : Prop :=
  ∀ (R : Type) [CommRing R] (B : Type) [TopologicalSpace B] [T2Space B]
    [MetrizableSpace B] (n r : ℕ)
    [ChartedSpace (VFC.Rn n) B] [IsManifold 𝓘(ℝ, VFC.Rn n) ∞ B]
    (E : B → Type) [∀ x, AddCommGroup (E x)] [∀ x, Module ℝ (E x)]
    [TopologicalSpace (TotalSpace (VFC.Rn r) E)] [∀ x, TopologicalSpace (E x)]
    [FiberBundle (VFC.Rn r) E] [VectorBundle ℝ (VFC.Rn r) E]
    [ContMDiffVectorBundle ∞ (VFC.Rn r) E 𝓘(ℝ, VFC.Rn n)]
    (ι : Type) [DecidableEq ι] (s : VFC.Sec n r E)
    [CompactSpace ↥(VFC.zeros s)] (A : SectionDataAtlas s ι),
    VFC.regular s → VirtualEulerStatement R s A (sign n r)

/-- Existence of the uniform sign and its regular-section comparison. -/
def SectionSignRegularCase : Prop :=
  ∃ sign : ℕ → ℕ → ℤˣ, SectionSignRegularCaseFor sign

/-- Conditional transfer of the regular-section comparison through (5.3.3) and compact Euler
homotopy invariance. The three proof inputs remain independent, non-equivalent subgoals. -/
def SectionSignTransport (sign : ℕ → ℕ → ℤˣ) : Prop :=
  ∀ (R : Type) [CommRing R] (B : Type) [TopologicalSpace B] [T2Space B]
    [MetrizableSpace B] (n r : ℕ)
    [ChartedSpace (VFC.Rn n) B] [IsManifold 𝓘(ℝ, VFC.Rn n) ∞ B]
    (E : B → Type) [∀ x, AddCommGroup (E x)] [∀ x, Module ℝ (E x)]
    [TopologicalSpace (TotalSpace (VFC.Rn r) E)] [∀ x, TopologicalSpace (E x)]
    [FiberBundle (VFC.Rn r) E] [VectorBundle ℝ (VFC.Rn r) E]
    [ContMDiffVectorBundle ∞ (VFC.Rn r) E 𝓘(ℝ, VFC.Rn n)]
    (ι : Type) [DecidableEq ι] (s : VFC.Sec n r E)
    [CompactSpace ↥(VFC.zeros s)] (A : SectionDataAtlas s ι),
    VirtualHomotopyStatement R s A →
    CompactEulerHomotopyStatement R r E →
    SectionSignRegularization →
    SectionSignRegularCaseFor sign →
    VirtualEulerStatement R s A (sign n r)

end ImplicitAtlas.Full.SA
end
