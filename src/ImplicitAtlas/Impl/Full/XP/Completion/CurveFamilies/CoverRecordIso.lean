import ImplicitAtlas.Impl.Full.XP.Completion.CurveFamilies.CoverRecord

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

theorem backdrop_open_on (U : Set Γ.val.curve.N) (hu : U ⊆ screen C) (ho : IsOpen U) :
    IsOpen (backdrop C b i '' U) := by
  have he : backdrop C b i '' U =
      i.lift '' ((C.Q b).f '' (show Set (Fib C.S (C.t b)) from U)) := by rw [image_image];rfl
  rw [he]
  exact i.lift.toHomeomorph.isOpenMap _
    ((C.Q b).f.isOpen_image_of_subset_source ho (hu.trans (screen_sub C b)))

variable {b' : C.B} {q' : Fin r → RiemannSphere} {hi' : Function.Injective q'} {hr' : 3 ≤ r}
  (i' : MarkedCurve.Iso (C.obj b').val (target q' hi' hr').val)
  {M M' : Type} [TopologicalSpace M] [TopologicalSpace M'] [ChartedSpace ℂ M]
  [ChartedSpace ℂ M'] [T2Space M] [T2Space M'] [Nonempty M] [Nonempty M']
  {V W : F → Set Γ.val.curve.N} {s : Finset Γ.val.curve.N}
  {p : M → RiemannSphere} {p' : M' → RiemannSphere}
  {μ : Fin n → M} {μ' : Fin n → M'} {c : Records C F s n d}
  {t t' : Fin C.δ → Fin d → ℂ} {a : Site C → Fin d → ℂ → M} {a' : Site C → Fin d → ℂ → M'}
  {u : F → Fin d → Γ.val.curve.N → M} {u' : F → Fin d → Γ.val.curve.N → M'}

/-- Identical finite records yield the same exterior, including the
specified lifted collars. The marked sphere and the smoothing can vary. -/
theorem record_iso
    (hb : buffered (centres C) C.ρ) (he : C.S.ρ = C.ρ) (hV : catalogue C V W s)
    (hp : ContMDiff 𝓘(ℂ,ℂ) 𝓘(ℂ,ℂ) ω p) (hf : ∀ x, (p ⁻¹' {x}).Finite)
    (hT : ∀ x : ↥((Set.range q)ᶜ : Set RiemannSphere),
      ∃ T : Trivialization (Fin d) (restricted p (Set.range q)ᶜ), x ∈ T.baseSet)
    (hp' : ContMDiff 𝓘(ℂ,ℂ) 𝓘(ℂ,ℂ) ω p') (hf' : ∀ x, (p' ⁻¹' {x}).Finite)
    (hT' : ∀ x : ↥((Set.range q')ᶜ : Set RiemannSphere),
      ∃ T : Trivialization (Fin d) (restricted p' (Set.range q')ᶜ), x ∈ T.baseSet)
    (h : carries C b i V W s p μ c t a u) (h' : carries C b' i' V W s p' μ' c t' a' u') :
    ∃ G : PartialHomeomorph M M',
      G.source = exterior (centres C) C.ρ (backdrop C b i) p ∧
      G.target = exterior (centres C) C.ρ (backdrop C b' i') p' ∧
      ContMDiffOn 𝓘(ℂ,ℂ) 𝓘(ℂ,ℂ) ω G G.source ∧
      ContMDiffOn 𝓘(ℂ,ℂ) 𝓘(ℂ,ℂ) ω G.symm G.target ∧
      (∀ k : LiftedSite C c.1, ∀ z ∈ collar (exponent C c.1 k) (C.ρ/2) (limitRadius C k.1),
        G (a k.1 k.2.val z) = a' k.1 k.2.val z) ∧
      (∀ k : LiftedSite C c.1, ∀ z ∈ collar (exponent C c.1 k) (C.ρ/2) (limitRadius C k.1),
        G.symm (a' k.1 k.2.val z) = a k.1 k.2.val z) := by
  have ho := lower_open C.H.pos hb (backdrop_open_on C b i) hp.continuous
  have ho' := lower_open C.H.pos hb (backdrop_open_on C b' i') hp'.continuous
  obtain ⟨G,hs,ht,hh,hhi,hg,hg'⟩ :=
    compare_iso C.H.pos hb (fun j => (radius_bounds C j).1) (fun j => (radius_bounds C j).2)
      ((backdrop_inj C b i).mono (screen_sub C b)) (view_match C b i) h.1.2.2.2
      (view_match C b' i') h'.1.2.2.2 ((backdrop_inj C b' i').mono (screen_sub C b'))
      (fun j => ⟨(hV.2.1 j).1,(hV.2.1 j).2.1,(hV.2.1 j).2.2.2.1⟩) hV.1 hV.2.2
      hT hT' hp hf hp' hf'
      (fun _ hy => backdrop_hol C b i (screen_sub C b hy) (screen_outer C he hy))
      (fun _ hy => backdrop_hol C b' i' (screen_sub C b' hy) (screen_outer C he hy))
      (screen_regular C b i hb) (screen_regular C b' i' hb)
      h.2.1 h'.2.1 h.2.2.2.1 h'.2.2.2.1 (h.2.2.2.2.trans h'.2.2.2.2.symm) ho ho'
      ((backdrop_open C b i hb).preimage hp.continuous)
      ((backdrop_open C b' i' hb).preimage hp'.continuous)
  exact ⟨G,hs,ht,hh,hhi,hg.2,hg'.2⟩

end ImplicitAtlas.Impl.Full.XP.Completion.CurveFamilies.Covers
