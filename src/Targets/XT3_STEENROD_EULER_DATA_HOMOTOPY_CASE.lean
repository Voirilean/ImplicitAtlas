import ImplicitAtlas.Specs.Full.SA.SteenrodAndComparisonStatement
import ImplicitAtlas.Impl.Full.XP.Completion.SteenrodAndComparison.EulerData.Homotopy.Case.Basic

open CategoryTheory TopologicalSpace Opposite Bundle
open scoped Manifold ContDiff Topology TensorProduct
open ImplicitAtlas ImplicitAtlas.Full ImplicitAtlas.Full.SA

set_option maxHeartbeats 1000000
set_option synthInstance.maxHeartbeats 1000000

/-- (5.3.3) 光滑同伦情形：边界关系与典范定向抵消 -/
theorem verify_XT3_STEENROD_EULER_DATA_HOMOTOPY_CASE :
  ∀ (R : Type) [CommRing R] (B : Type) [TopologicalSpace B] [T2Space B] [MetrizableSpace B] (n r : ℕ)
    [ChartedSpace (VFC.Rn n) B] [IsManifold 𝓘(ℝ, VFC.Rn n) ∞ B]
    (E : B → Type) [∀ x, AddCommGroup (E x)] [∀ x, Module ℝ (E x)]
    [TopologicalSpace (TotalSpace (VFC.Rn r) E)] [∀ x, TopologicalSpace (E x)]
    [FiberBundle (VFC.Rn r) E] [VectorBundle ℝ (VFC.Rn r) E]
    [ContMDiffVectorBundle ∞ (VFC.Rn r) E 𝓘(ℝ, VFC.Rn n)]
    (ι : Type) [DecidableEq ι] (s : VFC.Sec n r E) [CompactSpace ↥(VFC.zeros s)]
    (A : SectionDataAtlas s ι)
    (s' : VFC.Sec n r E) [CompactSpace ↥(VFC.zeros s')]
    (S : ContMDiffSection (𝓘(ℝ, VFC.Rn n).prod (𝓡∂ 1)) (VFC.Rn r) ∞
      (CylBundle (E := E) 𝓘(ℝ, VFC.Rn n))),
    (∀ (x : B) (t : Set.Icc (0 : ℝ) 1), t.val ≤ 1 / 3 → S (x, t) = s x) →
    (∀ (x : B) (t : Set.Icc (0 : ℝ) 1), 2 / 3 ≤ t.val → S (x, t) = s' x) →
    IsCompact {q : B × Set.Icc (0 : ℝ) 1 | S q = 0} →
  ∀ (ι' : Type) [DecidableEq ι'] (A' : SectionDataAtlas s' ι') (l : HA.RelativeShuffleLeibniz R)
    (O : GA.OrientationSystem ↥(VFC.zeros s) R) (θ : FibreComparison R s O)
    (e : GA.OrientationIdentification A.toGA R O)
    (O' : GA.OrientationSystem ↥(VFC.zeros s') R) (θ' : FibreComparison R s' O')
    (e' : GA.OrientationIdentification A'.toGA R O'),
    IsStalkComparison R s O θ → IsCanonicalSectionFrame R s A l O θ e →
    GA.CompatibleIdentification A.toGA R O e →
    IsStalkComparison R s' O' θ' → IsCanonicalSectionFrame R s' A' l O' θ' e' →
    GA.CompatibleIdentification A'.toGA R O' e' →
  ∀ (h : GA.UnitsAt A.toGA.lab R) (h' : GA.UnitsAt A'.toGA.lab R)
    (v : HA.compactCechH (VA.orientationComplex O A.toGA.boundary) ((n : ℤ) - r) →ₗ[R] R)
    (v' : HA.compactCechH (VA.orientationComplex O' A'.toGA.boundary) ((n : ℤ) - r) →ₗ[R] R),
    VA.IsVFCWith A.toGA R h O e v → VA.IsVFCWith A'.toGA R h' O' e' v' →
  ∀ (p : ℕ), p + r = n → ∀ (U : Opens B)
    (_ : ∀ q : B × Set.Icc (0 : ℝ) 1, S q = 0 → q.1 ∈ U)
    (hU : ∀ x : ↥(VFC.zeros s), x.val ∈ U) (hU' : ∀ x : ↥(VFC.zeros s'), x.val ∈ U)
    ψ ψ' Φ Φ', IsComparisonHom R s O θ U hU ψ → IsComparisonHom R s' O' θ' U hU' ψ' →
    HA.CompactCech.IsOpenCompactComparison O.openModule p Φ →
    HA.CompactCech.IsOpenCompactComparison O'.openModule p Φ' →
  ∀ (α : RelCechH (homOrientation R n r (E := E) (openIncl U)) ⊥ p) a a' b b',
    IsRestriction R s A O U hU p ψ Φ α a → IsRestriction R s' A' O' U hU' p ψ' Φ' α a' →
    HEq a b → HEq a' b' → v b = v' b' :=
  @ImplicitAtlas.Impl.Full.XP.Completion.SteenrodAndComparison.EulerData.Homotopy.Case.proved
