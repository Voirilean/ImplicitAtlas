import Mathlib
import ImplicitAtlas.Specs.PhaseOne
import ImplicitAtlas.Specs.Full.GW.AtlasCoverage
import ImplicitAtlas.Specs.Full.GW.GWClass

noncomputable section
namespace ImplicitAtlas.Full.GW
open CategoryTheory

/-- (9.2.4): virtual dimension `vdim = dim M̄_{g,n} + (1-g)·dim X + 2·⟨c₁(X), β⟩` as an integer. -/
example (g n realDimX : ℕ) (c : ℤ) : gwDegree g n realDimX c = virtualDimension g n realDimX c := rfl

/-- `tautological`: the map `M̄_{g,n}(X) → D × Xⁿ`, `u ↦ (pt, (u(l_i))_i)` (Def. 9.3.1). -/
example {C X D : Type} {n : ℕ} (st : D) (l : Fin n → C) (u : C → X) :
    tautological st l u = (st, fun i => u (l i)) := rfl

/-- Duality: a functional on the source paired with a Čech pullback (Def. 9.3.1 pushforward). -/
example {M Y : Type} [TopologicalSpace M] [CompactSpace M] [T2Space M]
    [TopologicalSpace Y] [CompactSpace Y] [T2Space Y] {q : ℤ}
    (F : KPresheaf M) (G : KPresheaf Y)
    (pull : CechH G q →ₗ[ℚ] CechH F q) (vfc : CechH F q →ₗ[ℚ] ℚ) (η : CechH G q) :
    pushedFunctional (q := q) F G pull vfc η = vfc (pull η) := rfl

/-- (9.3.1): the Gromov–Witten class is the pushforward of the virtual class functional. -/
example {Y : Type} [TopologicalSpace Y] [CompactSpace Y] [T2Space Y] {q : ℤ} {W : Type}
    [AddCommGroup W] [Module ℚ W] (G : KPresheaf Y) (pull : CechH G q →ₗ[ℚ] W) (vfc : W →ₗ[ℚ] ℚ)
    (η : CechH G q) : gwClass G pull vfc η = vfc (pull η) := rfl

/-- The Def. 9.3.1 package for one implicit atlas: functionals `vfc`, the pullbacks along the
stabilization × evaluation map, and the comparison between consecutive footprints. -/
example {E X : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace X] [ChartedSpace E X]
    {M : ClosedSymplectic E X} (atlas : ThickeningAtlas) (J : TameJ M) (β : H₂ X) (g n : ℕ)
    (D : GraphMetrics X) (c : ℤ) (Dm : Type) [TopologicalSpace Dm] [CompactSpace Dm] [T2Space Dm]
    [CompactSpace X] [T2Space X] (pt : DM.StableMarked g n → Dm) (Idx : Type) [DecidableEq Idx]
    (data : Idx → ThickeningDatum g n atlas J) (τ : ∀ I : Finset Idx, TopologicalSpace (GWSpace data β I))
    (hs : ∀ I : Finset Idx, Small.{0} (GWSpace data β I)) (h : ChartLaws data β hs τ)
    (hst : ForgetStableStatement data β) (hb : ForgetBijection hst) (hf : FootLaws data β hs h hst hb)
    (hA : AtlasLaws data β hs h (gwFootprints data β hs h hst hb hf) (gwDegree g n (Module.finrank ℝ E) c))
    (hcompact : @CompactSpace _ (chartTop data β hs τ ∅)) (hc : Covering data β hst) : Type 1 :=
  GWClassDataAt atlas J β g n c data (τ := τ) hs h hst hb hf hA hcompact hc (Dm × (Fin n → X))

/-- **Definition 9.3.1**: the pushforward formula holds for the actual stabilization × evaluation map. -/
example {E X : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace X] [ChartedSpace E X]
    [CompactSpace X] [T2Space X] {M : ClosedSymplectic E X} (atlas : ThickeningAtlas) (J : TameJ M)
    (β : H₂ X) (g n : ℕ) (D : GraphMetrics X) (c : ℤ) (Dm : Type) [TopologicalSpace Dm]
    [CompactSpace Dm] [T2Space Dm] (pt : DM.StableMarked g n → Dm)
    (t : TopologicalSpace (StableMapSpace J β g n)) : Prop :=
  GWClassStatement atlas J β g n D c Dm pt t

end ImplicitAtlas.Full.GW
end
