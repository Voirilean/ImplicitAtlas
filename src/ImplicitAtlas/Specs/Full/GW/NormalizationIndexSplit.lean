import ImplicitAtlas.Specs.Full.GW.TameGeometry
import ImplicitAtlas.Impl.Full.GW.StableMaps.Basic
import ImplicitAtlas.Specs.Full.EL.NormalizedElliptic
import ImplicitAtlas.Impl.Full.XP.Completion.HamiltonianFloer.Components.Topology
import ImplicitAtlas.Specs.Full.DM.CurveFamilyData

/-! The two comparisons for the index calculation on the compact normalization
(Pardon B.5.2, B.10). All conditions on frames are in the smooth bundle B.
The identification with the actual pullback is used only in the degree theorem. -/
noncomputable section
open scoped Manifold ContDiff Topology
open ImplicitAtlas.Full.EL ImplicitAtlas.Full.DM
open ImplicitAtlas.Impl.Full.XP.Completion.HamiltonianFloer.Components
open ImplicitAtlas.Full.AN.SingHom
namespace ImplicitAtlas.Full.GW.NodalIndex

variable {V X : Type} [NormedAddCommGroup V] [NormedSpace ℝ V]
  [TopologicalSpace X] [ChartedSpace V X] {M : ClosedSymplectic V X}
  {A ι : Type} [Fintype A] [Fintype ι] [DecidableEq ι]

def HolomorphicCharts (Γ : NodalCurve) (B : CompactNormalizedBundle Γ.N A ι) : Prop :=
  (∀ a : A,
    IsOpen (B.S.chart a).source ∧
    ContMDiffOn 𝓘(ℂ, ℂ) 𝓘(ℂ, ℂ) ω
      (fun z : Γ.N => ((B.S.chart a z 0 : ℝ) : ℂ) +
        ((B.S.chart a z 1 : ℝ) : ℂ) * Complex.I) (B.S.chart a).source ∧
    ContMDiffOn 𝓘(ℂ, ℂ) 𝓘(ℂ, ℂ) ω
      (fun w : ℂ => (B.S.chart a).symm ![w.re,w.im])
      {w : ℂ | ![w.re,w.im] ∈ (B.S.chart a).target})

def PullbackIdentification (J : TameJ M) (Γ : NodalCurve) (u : Γ.C → X)
    (B : CompactNormalizedBundle Γ.N A ι) : Prop :=
  letI := J.ac.manifold
  ∃ e : ∀ (_ : A) (z : Γ.N), (ι → ℝ) ≃L[ℝ] TangentSpace 𝓘(ℝ, V) (u (Γ.ν z)),
    (∀ a (v : ι → ℝ), ContinuousOn (fun z : Γ.N =>
      (⟨u (Γ.ν z), e a z v⟩ : TangentBundle 𝓘(ℝ, V) X)) (B.S.chart a).source) ∧
    (∀ a b z, z ∈ (B.S.chart a).source → z ∈ (B.S.chart b).source →
      ∀ v, e b z (Matrix.mulVec (B.T.trans a b z) v) = e a z v) ∧
    ∀ a z, z ∈ (B.S.chart a).source → ∀ v,
      e a z (Matrix.mulVec (B.J.J a (B.S.chart a z)) v) = J.ac.endo (u (Γ.ν z)) (e a z v)

abbrev Divisors (Γ : NodalCurve) (n : ℕ) :=
  ∀ K : ConnectedComponents Γ.N, Fin n → (Piece ℂ K →₀ ℤ)

variable {Γ : NodalCurve} {n : ℕ}

def totalDegree (d : Divisors Γ n) : ℤ :=
  ∑ᶠ K, ∑ j, (d K j).sum (fun _ m => m)

abbrev FrameFamily (Γ : NodalCurve) (A ι : Type) (n : ℕ) :=
  A → Γ.N → (Fin n → ℂ) → (ι → ℝ)

/-- A smooth identification with the sum of the line bundles O(d_j).
In a centered holomorphic coordinate t at p the distinguished section is
t^d times a smooth nonzero local frame. Negative powers are only evaluated
off the center. On overlaps the regular factors change by the degree-zero,
nonvanishing holomorphic ratio of the local defining functions and the smooth
transition of B. No holomorphic structure on B is prescribed in advance. -/
def SplitFrames (Γ : NodalCurve) (B : CompactNormalizedBundle Γ.N A ι)
    (d : Divisors Γ n) (τ : FrameFamily Γ A ι n) : Prop :=
  ∀ K : ConnectedComponents Γ.N,
    ∀ p : Piece ℂ K, ∃ (a : A) (U : Set (Piece ℂ K))
      (e : Piece ℂ K → ((Fin n → ℂ) ≃ₗ[ℝ] (ι → ℝ))),
      IsOpen U ∧ p ∈ U ∧ U ⊆ (chartAt ℂ p).source ∧
      (∀ q ∈ U, q.val ∈ (B.S.chart a).source) ∧
      (∀ v, ContMDiffOn 𝓘(ℝ, ℂ) 𝓘(ℝ, ι → ℝ) ∞ (fun q => e q v) U) ∧
      (∀ q ∈ U, ∀ v, e q (Complex.I • v) =
        Matrix.mulVec (B.J.J a (B.S.chart a q.val)) (e q v)) ∧
      (∀ q ∈ U, q ≠ p → ∀ j, d K j q = 0) ∧
      ∀ q ∈ U, (q ≠ p ∨ ∀ j, d K j p = 0) →
        ∀ b, q.val ∈ (B.S.chart b).source → ∀ v,
          τ b q.val v = Matrix.mulVec (B.T.trans a b q.val)
            (e q (fun j => (chartAt ℂ p q - chartAt ℂ p p) ^ (d K j p) * v j))

abbrev Functions (d : Divisors Γ n) :=
  ∀ K : ConnectedComponents Γ.N, ∀ j : Fin n, ↥(diffSpace (Piece ℂ K) 0 (d K j))

abbrev DualForms (d : Divisors Γ n) :=
  ∀ K : ConnectedComponents Γ.N, ∀ j : Fin n,
    Module.Dual ℂ (diffSpace (Piece ℂ K) 1 (fun p => -d K j p))

/-- The very same bundles and coordinates, with only the connection changed.
The new operator kills all constant complex combinations of the columns,
including the columns multiplied by i. This determines the real order-zero
coefficient on the complement of the finite exceptional set. -/
def SplitOperator (Γ : NodalCurve) (B : CompactNormalizedBundle Γ.N A ι)
    (d : Divisors Γ n) (τ : FrameFamily Γ A ι n) (k : ℕ)
    {W Y : Type} [NormedAddCommGroup W] [NormedSpace ℝ W]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    (RW : SobolevRealization B.S B.T k 2 W) (RY : SobolevRealization B.S B.F (k-1) 2 Y)
    (D₀ : W →L[ℝ] Y) : Prop :=
  ∃ (C : BundleConnection B.S B.T) (h : C.IsSmooth),
    let B₀ : CompactNormalizedBundle Γ.N A ι := { B with Γ := C, smoothΓ := h }
    ActsAsOperator B₀ k RW RY D₀ ∧
    ∀ (K : ConnectedComponents Γ.N) (p : Piece ℂ K), (∀ j, d K j p = 0) →
      ∀ a, p.val ∈ (B.S.chart a).source → ∀ v : Fin n → ℂ,
        (B₀.localOperator a).applySmooth (fun y => τ a ((B.S.chart a).symm y) v)
          (B.S.chart a p.val) = 0

/-- 1a. Smooth splitting into divisor lines. -/
def FrameExistence : Prop :=
  ∀ (Γ : NodalCurve) {A ι : Type} [Fintype A] [Fintype ι] [DecidableEq ι]
    (B : CompactNormalizedBundle Γ.N A ι), HolomorphicCharts Γ B →
    ∀ n : ℕ, Module.finrank ℝ (ι → ℝ) = 2 * n →
      ∃ (d : Divisors Γ n) (τ : FrameFamily Γ A ι n), SplitFrames Γ B d τ

/-- 1b. Comparison with winding for every given fundamental cycle. -/
def FrameDegree : Prop :=
  ∀ {V X : Type} [NormedAddCommGroup V] [NormedSpace ℝ V] [TopologicalSpace X]
    [ChartedSpace V X] {M : ClosedSymplectic V X} (J : TameJ M)
    (Γ : NodalCurve) (u : Γ.C → X), Γ.IsSmooth 𝓘(ℝ,V) u →
    ∀ {A ι : Type} [Fintype A] [Fintype ι] [DecidableEq ι]
      (B : CompactNormalizedBundle Γ.N A ι), HolomorphicCharts Γ B →
      PullbackIdentification J Γ u B →
    ∀ (F : Chern.Frames J) (hf : Continuous (u ∘ Γ.ν)) (z : Chain 2 Γ.N)
      (hz : z ∈ relCycles (∅ : Set Γ.N) 2),
      AN.IsFundamentalClass Γ.surface (relClass z hz) →
    ∀ (d : Divisors Γ F.n) (τ : FrameFamily Γ A ι F.n), SplitFrames Γ B d τ →
      (totalDegree d : ℝ) = Chern.onChain F (pushChain ⟨u ∘ Γ.ν, hf⟩ 2 z)

/-- 2a. A connection realizing the split operator, and compact difference. -/
def OperatorExistence : Prop :=
  ∀ (Γ : NodalCurve) {A ι : Type} [Fintype A] [Fintype ι] [DecidableEq ι]
    (B : CompactNormalizedBundle Γ.N A ι), HolomorphicCharts Γ B →
    ∀ {n : ℕ} (d : Divisors Γ n) (τ : FrameFamily Γ A ι n), SplitFrames Γ B d τ →
    ∀ k : ℕ, IsStandingOrder k →
    ∀ (W Y : Type) [NormedAddCommGroup W] [NormedSpace ℝ W] [CompleteSpace W]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y] [CompleteSpace Y]
    (RW : SobolevRealization B.S B.T k 2 W) (RY : SobolevRealization B.S B.F (k-1) 2 Y)
    (D : W →L[ℝ] Y), ActsAsOperator B k RW RY D →
      ∃ D₀ : W →L[ℝ] Y, SplitOperator Γ B d τ k RW RY D₀ ∧ IsCompactOperator (D - D₀)

/-- 2b. Smooth kernel sections in a divisor frame. -/
def KernelComparison : Prop :=
  ∀ (Γ : NodalCurve) {A ι : Type} [Fintype A] [Fintype ι] [DecidableEq ι]
    (B : CompactNormalizedBundle Γ.N A ι), HolomorphicCharts Γ B →
    ∀ {n : ℕ} (d : Divisors Γ n) (τ : FrameFamily Γ A ι n), SplitFrames Γ B d τ →
    ∀ k : ℕ, IsStandingOrder k →
    ∀ (W Y : Type) [NormedAddCommGroup W] [NormedSpace ℝ W] [CompleteSpace W]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y] [CompleteSpace Y]
    (RW : SobolevRealization B.S B.T k 2 W) (RY : SobolevRealization B.S B.F (k-1) 2 Y)
    (D₀ : W →L[ℝ] Y), SplitOperator Γ B d τ k RW RY D₀ →
      Nonempty ((LinearMap.ker D₀.toLinearMap) ≃ₗ[ℝ] Functions d)

/-- 2c. Duality against the opposite divisor. -/
def CokernelComparison : Prop :=
  ∀ (Γ : NodalCurve) {A ι : Type} [Fintype A] [Fintype ι] [DecidableEq ι]
    (B : CompactNormalizedBundle Γ.N A ι), HolomorphicCharts Γ B →
    ∀ {n : ℕ} (d : Divisors Γ n) (τ : FrameFamily Γ A ι n), SplitFrames Γ B d τ →
    ∀ k : ℕ, IsStandingOrder k →
    ∀ (W Y : Type) [NormedAddCommGroup W] [NormedSpace ℝ W] [CompleteSpace W]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y] [CompleteSpace Y]
    (RW : SobolevRealization B.S B.T k 2 W) (RY : SobolevRealization B.S B.F (k-1) 2 Y)
    (D₀ : W →L[ℝ] Y), SplitOperator Γ B d τ k RW RY D₀ →
      Nonempty ((Y ⧸ LinearMap.range D₀.toLinearMap) ≃ₗ[ℝ] DualForms d)

end ImplicitAtlas.Full.GW.NodalIndex
end
