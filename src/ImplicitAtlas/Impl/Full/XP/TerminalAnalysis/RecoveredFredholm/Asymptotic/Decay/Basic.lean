import ImplicitAtlas.Specs.Full.EL.AsymptoticAnalysis
import ImplicitAtlas.Impl.Full.XP.TerminalAnalysis.RecoveredFredholm.Asymptotic.Decay.Energy
import ImplicitAtlas.Impl.Full.XP.TerminalAnalysis.RecoveredFredholm.Asymptotic.Decay.Maximum
import ImplicitAtlas.Impl.Full.XP.TerminalAnalysis.RecoveredFredholm.Asymptotic.Decay.Local

/-!
# Exponential decay of small Floer cylinders (C.11.1)

The energy convexity, the scalar maximum principle and the interior estimates, with the same
asymptotic operator and a common smallness threshold.
-/

noncomputable section
open MeasureTheory ImplicitAtlas.Full.AN ImplicitAtlas.Full.EL
open scoped ContDiff Manifold RealInnerProductSpace

namespace ImplicitAtlas.Impl.Full.XP.TerminalAnalysis.RecoveredFredholm.Asymptotic.Decay

/-- **Proposition C.11.1.** -/
theorem decayClaim {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {F : Type} [TopologicalSpace F] (I : ModelWithCorners ℝ E F) (hI : Set.range I = Set.univ)
    {M : Type} [TopologicalSpace M] [ChartedSpace F M] [T2Space M] [SecondCountableTopology M]
    {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V] [Nontrivial V]
    {σ : SymplecticStructure I M} {J : AlmostComplexStructure I M} {H : ℝ → M → ℝ}
    {γ : ℝ → M} (G : OrbitFrame σ J H γ V) : G.decayClaim := by
  intro hG A gap hA hg e ρ he μ hμ
  obtain ⟨ε₁, hε₁, hε₁ρ, henergy⟩ := cylinderEnergy I hI G hG A gap hA hg e ρ he μ hμ
  obtain ⟨ε₂, hε₂, hε₂ρ, C, hC, hlocal⟩ := cylinderInterior I hI G hG A gap hA hg e ρ he μ hμ
  refine ⟨min ε₁ ε₂, lt_min hε₁ hε₂, (min_le_left _ _).trans hε₁ρ, C, hC, fun r hr ξ hξ => ?_⟩
  have restrict : ∀ {ε : ℝ}, min ε₁ ε₂ ≤ ε → SmallFloerCylinder σ J H e r ε ξ := fun h =>
    ⟨hξ.1, hξ.2.1, fun x hx => ⟨(hξ.2.2.1 x hx).1, (hξ.2.2.1 x hx).2.trans_le h⟩, hξ.2.2.2⟩
  obtain ⟨hc, hs, hb, hd⟩ := henergy r hr ξ (restrict (min_le_left _ _))
  have hmax := scalarDecay r hr (fun s => circleNorm ξ s) μ gap hg.1
    (fun s => Real.sqrt_nonneg _) hc hs hb hd
  refine hlocal r hr ξ (restrict (min_le_right _ _)) fun s hs' => ?_
  refine (hmax s hs').trans (le_of_eq ?_)
  cases r <;> rfl

end ImplicitAtlas.Impl.Full.XP.TerminalAnalysis.RecoveredFredholm.Asymptotic.Decay
