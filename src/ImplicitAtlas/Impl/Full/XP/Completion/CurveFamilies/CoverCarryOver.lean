import ImplicitAtlas.Impl.Full.XP.Completion.CurveFamilies.CoverRecordIso
import ImplicitAtlas.Impl.Full.XP.Completion.CurveFamilies.CoverRetain

noncomputable section
open scoped Manifold ContDiff Topology
open Set Filter TopologicalSpace
open ImplicitAtlas.Full ImplicitAtlas.Full.DM ImplicitAtlas.Full.GW ImplicitAtlas.Full.AN
open ImplicitAtlas.Impl.Full.XP.TerminalAnalysis.RecoveredCurveFamilies.Charts.Smooth.KSFamily.Model
open ImplicitAtlas.Impl.Full.XP.TerminalAnalysis.RecoveredCurveFamilies.Charts.Smooth.KSFamily.Model.Setup
open ImplicitAtlas.Impl.Full.XP.TerminalAnalysis.RecoveredCurveFamilies.Charts.Node.KSFamily.Assembly
open ImplicitAtlas.Impl.Full.XP.TerminalAnalysis.RecoveredCurveFamilies.Charts.Node.KSFamily
namespace ImplicitAtlas.Impl.Full.XP.Completion.CurveFamilies.Covers

variable {r : ℕ} {Γ : StableMarked 0 r} (C : Cfg 0 r Γ) (b : C.B)
  {q : Fin r → RiemannSphere} {hi : Function.Injective q} {hr : 3 ≤ r}
  (i : MarkedCurve.Iso (C.obj b).val (target q hi hr).val)

variable {F : Type} {n d : ℕ}
variable {b' : C.B} {q' : Fin r → RiemannSphere} {hi' : Function.Injective q'} {hr' : 3 ≤ r}
  (i' : MarkedCurve.Iso (C.obj b').val (target q' hi' hr').val)
  {M M' : Type} [TopologicalSpace M] [TopologicalSpace M'] [ChartedSpace ℂ M]
  [ChartedSpace ℂ M'] [T2Space M] [T2Space M'] [Nonempty M] [Nonempty M']
  {V W : F → Set Γ.val.curve.N} {s : Finset Γ.val.curve.N}
  {p : M → RiemannSphere} {p' : M' → RiemannSphere}
  {μ : Fin n → M} {μ' : Fin n → M'} {c : Records C F s n d}
  {t t' : Fin C.δ → Fin d → ℂ} {a : Site C → Fin d → ℂ → M} {a' : Site C → Fin d → ℂ → M'}
  {u : F → Fin d → Γ.val.curve.N → M} {u' : F → Fin d → Γ.val.curve.N → M'}

variable {T : Type} [TopologicalSpace T] [ChartedSpace ℂ T]

theorem carry_over
    (hb : buffered (centres C) C.ρ) (he : C.S.ρ = C.ρ) (hV : catalogue C V W s)
    (hp : ContMDiff 𝓘(ℂ,ℂ) 𝓘(ℂ,ℂ) ω p) (hf : ∀ x, (p ⁻¹' {x}).Finite)
    (hT : ∀ x : ↥((Set.range q)ᶜ : Set RiemannSphere),
      ∃ T : Trivialization (Fin d) (restricted p (Set.range q)ᶜ), x ∈ T.baseSet)
    (hp' : ContMDiff 𝓘(ℂ,ℂ) 𝓘(ℂ,ℂ) ω p') (hf' : ∀ x, (p' ⁻¹' {x}).Finite)
    (hT' : ∀ x : ↥((Set.range q')ᶜ : Set RiemannSphere),
      ∃ T : Trivialization (Fin d) (restricted p' (Set.range q')ᶜ), x ∈ T.baseSet)
    (h : carries C b i V W s p μ c t a u) (h' : carries C b' i' V W s p' μ' c t' a' u')
    (f : PartialHomeomorph M T) (g : LiftedSite C c.1 → PartialHomeomorph ℂ T)
    (hfs : f.source = exterior (centres C) C.ρ (backdrop C b i) p)
    (hfh : ContMDiffOn 𝓘(ℂ,ℂ) 𝓘(ℂ,ℂ) ω f f.source)
    (hfhi : ContMDiffOn 𝓘(ℂ,ℂ) 𝓘(ℂ,ℂ) ω f.symm f.target)
    (hfg : ∀ x ∈ exterior (centres C) C.ρ (backdrop C b i) p, ∀ k z,
        z ∈ cap (exponent C c.1 k) (limitRadius C k.1) → (f x = g k z ↔
          z ∈ collar (exponent C c.1 k) (C.ρ/2) (limitRadius C k.1) ∧ a k.1 k.2.val z = x)) :
    ∃ f' : PartialHomeomorph M' T,
      f'.source = exterior (centres C) C.ρ (backdrop C b' i') p' ∧ f'.target = f.target ∧
      ContMDiffOn 𝓘(ℂ,ℂ) 𝓘(ℂ,ℂ) ω f' f'.source ∧
      ContMDiffOn 𝓘(ℂ,ℂ) 𝓘(ℂ,ℂ) ω f'.symm f'.target ∧
      ∀ x ∈ exterior (centres C) C.ρ (backdrop C b' i') p', ∀ k z,
        z ∈ cap (exponent C c.1 k) (limitRadius C k.1) → (f' x = g k z ↔
          z ∈ collar (exponent C c.1 k) (C.ρ/2) (limitRadius C k.1) ∧ a' k.1 k.2.val z = x) := by
  obtain ⟨G,hs,ht,hh,hh',hv,hv'⟩ :=
    record_iso C b i i' hb he hV hp hf hT hp' hf' hT' h h'
  exact retain_exterior (h := g) (a := fun k => a k.1 k.2.val)
    (a' := fun k => a' k.1 k.2.val) (D := fun k =>
      collar (exponent C c.1 k) (C.ρ/2) (limitRadius C k.1))
    (H := fun k => cap (exponent C c.1 k) (limitRadius C k.1))
    G hs ht hh hh' hv hv' f hfs hfh hfhi hfg

end ImplicitAtlas.Impl.Full.XP.Completion.CurveFamilies.Covers
