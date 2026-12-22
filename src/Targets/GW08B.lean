import Mathlib
import ImplicitAtlas.Specs.PhaseOne
import ImplicitAtlas.Specs.Full.GW.AtlasCoverage
import ImplicitAtlas.Specs.Full.GW.JPath

noncomputable section
namespace ImplicitAtlas.Full.GW
open DM

/-- The parameterised moduli space `M̄^β_{g,n}(X, J_{[0,1]})` of Lemma 9.3.2: a time `s ∈ [0,1]`
together with a stable map for `p.value s`. -/
example {E X : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace X] [ChartedSpace E X]
    {M : ClosedSymplectic E X} (p : TamePath M) (β : H₂ X) (g n : ℕ) (s : Set.Icc (0 : ℝ) 1)
    (x : StableMapSpace (p.value s) β g n) : jPathEndIncl p β g n s x = ⟨s, x⟩ := rfl

/-- **Lemma 9.3.2**, atlas part: the parameterised space carries a compact Hausdorff topology with
a finite implicit atlas with boundary (end data `pull₀`, `pull₁`, virtual class functionals `v₀`,
`v₁`, cobordism relation, end classes). -/
example {E X : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace X] [ChartedSpace E X]
    {M : ClosedSymplectic E X} (p : TamePath M) (β : H₂ X) (g n : ℕ) (d : ℤ) (ι : Type)
    [DecidableEq ι] [Fintype ι] [Small.{0} (ParameterizedStableMapSpace p β g n)]
    (Y : Type) [TopologicalSpace Y] [CompactSpace Y] [T2Space Y]
    {W₀ : Type} [AddCommGroup W₀] [Module ℚ W₀] (v₀ : W₀ →ₗ[ℚ] ℚ)
    {W₁ : Type} [AddCommGroup W₁] [Module ℚ W₁] (v₁ : W₁ →ₗ[ℚ] ℚ)
    {G₀ G₁ : KPresheaf Y} (hGG : G₀ = G₁) (pull₀ : CechH G₀ d →ₗ[ℚ] W₀)
    (pull₁ : CechH G₁ d →ₗ[ℚ] W₁) : Prop :=
  JPathAtlasStatement p β g n d ι Y v₀ v₁ hGG pull₀ pull₁

/-- The endpoints of the path are `J₀ = p.value 0` and `J₁ = p.value 1`. -/
example {E X : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace X] [ChartedSpace E X]
    {M : ClosedSymplectic E X} (p : TamePath M) : TameJ M :=
  p.value jPathTimeOne

end ImplicitAtlas.Full.GW
end
