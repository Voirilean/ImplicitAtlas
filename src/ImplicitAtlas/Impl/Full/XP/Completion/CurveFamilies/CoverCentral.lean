import ImplicitAtlas.Impl.Full.XP.Completion.CurveFamilies.CoverDecoration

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

variable [CompactSpace M] [IsManifold 𝓘(ℂ,ℂ) ω M]

/-- Simultaneous capping of a cover of an actual smooth plumbing.
The returned complex manifold can have several connected components.
Only the projection to the fixed normalization is retained on the exterior. -/
theorem central_surface (hb : buffered (centres C) C.ρ)
    (hp : Continuous p) (hs : Function.Surjective p)
    {D : Decoration C d} {t : Fin C.δ → Fin d → ℂ} {u : Site C → Fin d → ℂ → M}
    (hu : atlas_lifts C b i p D t u) :
    ∃ (T : Type) (_ : TopologicalSpace T) (_ : T2Space T) (_ : CompactSpace T)
      (_ : ChartedSpace ℂ T) (_ : IsManifold 𝓘(ℂ,ℂ) ω T)
      (f : PartialHomeomorph M T) (h : LiftedSite C D → PartialHomeomorph ℂ T),
      f.source = exterior (centres C) C.ρ (backdrop C b i) p ∧
      (∀ k, (h k).source = cap (exponent C D k) (limitRadius C k.1)) ∧
      ContMDiffOn 𝓘(ℂ,ℂ) 𝓘(ℂ,ℂ) ω f f.source ∧
      ContMDiffOn 𝓘(ℂ,ℂ) 𝓘(ℂ,ℂ) ω f.symm f.target ∧
      (∀ k, ContMDiffOn 𝓘(ℂ,ℂ) 𝓘(ℂ,ℂ) ω (h k) (h k).source ∧
        ContMDiffOn 𝓘(ℂ,ℂ) 𝓘(ℂ,ℂ) ω (h k).symm (h k).target) ∧
      (∀ x ∈ exterior (centres C) C.ρ (backdrop C b i) p, ∀ k z,
        z ∈ cap (exponent C D k) (limitRadius C k.1) → (f x = h k z ↔
          z ∈ collar (exponent C D k) (C.ρ/2) (limitRadius C k.1) ∧ u k.1 k.2.val z = x)) ∧
      Pairwise (fun j k => Disjoint (h j).target (h k).target) ∧
      f.target ∪ (⋃ j, (h j).target) = univ := by
  haveI : Nonempty Γ.val.curve.N := C.ne
  exact seal_pull hp hs C.H.pos hb (fun l => (radius_bounds C l).1)
    (fun l => (radius_bounds C l).2) (backdrop_open C b i hb)
    ((backdrop_cont C b i).mono (screen_sub C b)) ((backdrop_inj C b i).mono (screen_sub C b))
    (view_match C b i) (view_boundary C b i hb) hu.2.2.2

end ImplicitAtlas.Impl.Full.XP.Completion.CurveFamilies.Covers
