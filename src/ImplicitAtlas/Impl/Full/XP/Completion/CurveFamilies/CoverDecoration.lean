import ImplicitAtlas.Impl.Full.XP.Completion.CurveFamilies.CoverViewsDiscs
import ImplicitAtlas.Impl.Full.XP.Completion.CurveFamilies.CoverViewsNeck
import ImplicitAtlas.Impl.Full.XP.Completion.CurveFamilies.CoverSealPull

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
variable {M : Type} [TopologicalSpace M] [ChartedSpace ℂ M] [T2Space M]
  {p : M → RiemannSphere} {d : ℕ}

abbrev Decoration (d : ℕ) := (Fin C.δ ⊕ Fin r) → Equiv.Perm (Fin d) × Finset (Fin d)

def cycles (D : Decoration C d) : Site C → Equiv.Perm (Fin d)
  | .inl _ => 1
  | .inr (.inl (e,_)) => (D (.inl e)).1
  | .inr (.inr l) => (D (.inr l)).1

def selected (D : Decoration C d) : Site C → Finset (Fin d)
  | .inl _ => Finset.univ
  | .inr (.inl (e,_)) => (D (.inl e)).2
  | .inr (.inr l) => (D (.inr l)).2

abbrev LiftedSite (D : Decoration C d) := Ports (selected C D)
abbrev exponent (D : Decoration C d) := speeds (cycles C D) (selected C D)

def atlas_lifts (p : M → RiemannSphere) (D : Decoration C d)
    (t : Fin C.δ → Fin d → ℂ) (u : Site C → Fin d → ℂ → M) : Prop :=
  (∀ l : Fin C.m, disc_sheets p (2*C.ρ) (pane C b i (.inl l)) 1 Finset.univ (u (.inl l))) ∧
  (∀ l : Fin r, disc_sheets p (2*C.ρ) (pane C b i (.inr (.inr l)))
      (D (.inr l)).1 (D (.inr l)).2 (u (.inr (.inr l))) ∧
    ∀ k ∈ (D (.inr l)).2, ∀ z ∈ cap (degreeAt (D (.inr l)).1 k) (2*C.ρ),
      ContMDiffAt 𝓘(ℂ,ℂ) 𝓘(ℂ,ℂ) ω (u (.inr (.inr l)) k) z) ∧
  (∀ e : Fin C.δ, linked C b i (edge C b i e) p (D (.inl e)).1 (D (.inl e)).2
    (t e) (fun v => u (.inr (.inl (e,v))))) ∧
  (∀ j : Site C, on_rim p C.ρ (limitRadius C j) (view C b i j)
    (cycles C D j) (selected C D j) (u j))

theorem chart_lifts [CompactSpace M] (hb : buffered (centres C) C.ρ) (he : C.S.ρ = C.ρ)
    (hp : ContMDiff 𝓘(ℂ,ℂ) 𝓘(ℂ,ℂ) ω p) (hf : ∀ x, (p ⁻¹' {x}).Finite)
    (hT : ∀ x : ↥((Set.range q)ᶜ : Set RiemannSphere),
      ∃ T : Trivialization (Fin d) (restricted p (Set.range q)ᶜ), x ∈ T.baseSet) :
    ∃ (D : Decoration C d) (t : Fin C.δ → Fin d → ℂ) (u : Site C → Fin d → ℂ → M),
      atlas_lifts C b i p D t u := by
  classical
  choose a ha ha' using schiffer_lifts C b i hb he hp hf hT
  choose P L s hs hh hs' using mark_lifts C b i hb he hp hf hT
  choose Q K t c hc hc' using fun e => paired_lifts C b i (edge C b i e) hp hf hT
  let D : Decoration C d := Sum.elim (fun e => (Q e,K e)) (fun l => (P l,L l))
  let u : Site C → Fin d → ℂ → M := Sum.elim a (Sum.elim (fun j => c j.1 j.2) s)
  refine ⟨D,t,u,ha,fun l => ⟨hs l,hh l⟩,hc,?_⟩
  rintro (l|⟨e,v⟩|l)
  · exact ha' l
  · exact hc' e v
  exact hs' l

end ImplicitAtlas.Impl.Full.XP.Completion.CurveFamilies.Covers
