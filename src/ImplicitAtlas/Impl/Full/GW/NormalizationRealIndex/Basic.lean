import ImplicitAtlas.Specs.Full.GW.TameGeometry
import ImplicitAtlas.Impl.Full.GW.StableMaps.Basic
import ImplicitAtlas.Specs.Full.EL.NormalizedElliptic

/-! Real index of the Cauchy–Riemann operator on the compact normalization.
Pardon, arXiv:1309.2370v6, Appendix B.4–5, Lemma B.5.2 and (B.5.8).
The operator is defined on all sections before matching nodes. -/

noncomputable section
open scoped Manifold ContDiff
open ImplicitAtlas.Full.EL
namespace ImplicitAtlas.Full.GW.NodalIndex

variable {V X : Type} [NormedAddCommGroup V] [NormedSpace ℝ V]
  [TopologicalSpace X] [ChartedSpace V X] {M : ClosedSymplectic V X}
  {A ι : Type} [Fintype A] [Fintype ι] [DecidableEq ι]

/-- Plane coordinates are holomorphic for the given normalization.
The represented complex vector bundle is the actual pullback of TX.
All conditions on a frame apply only on the specified chart. -/
def PullbackGeometry (J : TameJ M) (Γ : NodalCurve) (u : Γ.C → X)
    (B : CompactNormalizedBundle Γ.N A ι) : Prop :=
  letI := J.ac.manifold
  (∀ a : A,
    IsOpen (B.S.chart a).source ∧
    ContMDiffOn 𝓘(ℂ, ℂ) 𝓘(ℂ, ℂ) ω
      (fun z : Γ.N => ((B.S.chart a z 0 : ℝ) : ℂ) +
        ((B.S.chart a z 1 : ℝ) : ℂ) * Complex.I) (B.S.chart a).source ∧
    ContMDiffOn 𝓘(ℂ, ℂ) 𝓘(ℂ, ℂ) ω
      (fun w : ℂ => (B.S.chart a).symm ![w.re,w.im])
      {w : ℂ | ![w.re,w.im] ∈ (B.S.chart a).target}) ∧
  ∃ e : ∀ (_ : A) (z : Γ.N), (ι → ℝ) ≃L[ℝ] TangentSpace 𝓘(ℝ, V) (u (Γ.ν z)),
    (∀ a (v : ι → ℝ), ContinuousOn (fun z : Γ.N =>
      (⟨u (Γ.ν z), e a z v⟩ : TangentBundle 𝓘(ℝ, V) X)) (B.S.chart a).source) ∧
    (∀ a b z, z ∈ (B.S.chart a).source → z ∈ (B.S.chart b).source →
      ∀ v, e b z (Matrix.mulVec (B.T.trans a b z) v) = e a z v) ∧
    ∀ a z, z ∈ (B.S.chart a).source → ∀ v,
      e a z (Matrix.mulVec (B.J.J a (B.S.chart a z)) v) = J.ac.endo (u (Γ.ν z)) (e a z v)

/-- Real Riemann–Roch for the pullback on the normalization. The map
need not solve the nonlinear equation. No Fredholm hypothesis is used. -/
def NormalizationRealIndexStatement : Prop :=
  ∀ {V X : Type} [NormedAddCommGroup V] [NormedSpace ℝ V] [TopologicalSpace X]
    [ChartedSpace V X] {M : ClosedSymplectic V X} (J : TameJ M)
    (Γ : NodalCurve) (u : Γ.C → X) (β : H₂ X) (c : ℤ),
    Γ.IsSmooth 𝓘(ℝ,V) u → PushesCurveClass Γ.surface Γ.ν u β → FirstChernNumber J β c →
    ∀ {A ι : Type} [Fintype A] [Fintype ι] [DecidableEq ι]
      (B : CompactNormalizedBundle Γ.N A ι), PullbackGeometry J Γ u B →
    ∀ k : ℕ, IsStandingOrder k →
    ∀ (W Y : Type) [NormedAddCommGroup W] [NormedSpace ℝ W] [CompleteSpace W]
      [NormedAddCommGroup Y] [NormedSpace ℝ Y] [CompleteSpace Y]
      (RW : SobolevRealization B.S B.T k 2 W) (RY : SobolevRealization B.S B.F (k-1) 2 Y)
      (D : W →L[ℝ] Y), ActsAsOperator B k RW RY D →
    let r : ℤ := Module.finrank ℝ V
    let m := (1 - Γ.arithmeticGenus) * r + 2*c
    fredholmCondition D ∧ operatorIndex D = m + (Γ.numNodes : ℤ) * r

end ImplicitAtlas.Full.GW.NodalIndex
end
