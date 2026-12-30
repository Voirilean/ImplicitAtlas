import ImplicitAtlas.Impl.Full.XP.Completion.CurveFamilies.CoverFitSurface
import ImplicitAtlas.Impl.Full.XP.Completion.CurveFamilies.CoverRecordsBound
import ImplicitAtlas.Impl.Full.XP.Completion.CurveFamilies.CoverRecover

noncomputable section
open scoped Manifold ContDiff Topology
open Set Filter TopologicalSpace
open ImplicitAtlas.Full ImplicitAtlas.Full.DM ImplicitAtlas.Full.GW ImplicitAtlas.Full.AN
open ImplicitAtlas.Impl.Full.XP.TerminalAnalysis.RecoveredCurveFamilies.Charts.Smooth.KSFamily.Model
open ImplicitAtlas.Impl.Full.XP.TerminalAnalysis.RecoveredCurveFamilies.Charts.Smooth.KSFamily.Model.Setup
open ImplicitAtlas.Impl.Full.XP.TerminalAnalysis.RecoveredCurveFamilies.Charts.Node.KSFamily.Assembly
open ImplicitAtlas.Impl.Full.XP.TerminalAnalysis.RecoveredCurveFamilies.Charts.Node.KSFamily
namespace ImplicitAtlas.Impl.Full.XP.Completion.CurveFamilies.Covers

variable {g n r d : ℕ} {Γ : StableMarked 0 r} (C : Cfg 0 r Γ)
  {F : Type} (V W : F → Set Γ.val.curve.N) (s : Finset Γ.val.curve.N)
  (c : Records C F s n d)

def central_for (g : ℕ) {G m : ℕ} (A : StableMarked G (n+m))
    (u : LiftedSite C c.1 → PartialHomeomorph ℂ A.val.curve.N) : Prop :=
  ∀ (Z : StableMarked g n) (hn : Z.val.curve.nodes = ∅)
    (b : C.B) (q : Fin r → RiemannSphere) (hi : Function.Injective q) (hr : 3 ≤ r)
    (i : MarkedCurve.Iso (C.obj b).val (target q hi hr).val)
    (p : Z.val.curve.N → RiemannSphere)
    (t : Fin C.δ → Fin d → ℂ) (a : Site C → Fin d → ℂ → Z.val.curve.N)
    (w : F → Fin d → Γ.val.curve.N → Z.val.curve.N),
    ContMDiff 𝓘(ℂ,ℂ) 𝓘(ℂ,ℂ) ω p → (∀ y, (p ⁻¹' {y}).Finite) →
    (∀ z : ↥((range q)ᶜ : Set RiemannSphere),
      ∃ T : Trivialization (Fin d) (restricted p (range q)ᶜ), z ∈ T.baseSet) →
    carries C b i V W s p (fun j => (normalizeSmooth Z.val.curve hn).symm (Z.val.mark j)) c t a w →
    ∃ f : PartialHomeomorph Z.val.curve.N A.val.curve.N,
      cap_record C f u (exterior (centres C) C.ρ (backdrop C b i) p) a

theorem central_record (hb : buffered (centres C) C.ρ) (he : C.S.ρ = C.ρ)
    (hV : catalogue C V W s) (h : Realized C V W s g c) :
    ∃ (G m l : ℕ) (A : StableMarked G (n+m)) (R : Cfg G (n+m) A)
      (u : LiftedSite C c.1 → PartialHomeomorph ℂ A.val.curve.N)
      (β : Fin R.δ ≃ NodeIndex C c.1) (α : Fin R.m ≃ Shift C d ⊕ Fin l),
      fitted C R u β α c.2.1 ∧ central_for C V W s c g A u := by
  obtain ⟨b,x,Z,hn,q,hi,hr,i,p,t,a,w,_,hp,hfin,hps,hT,hc⟩ := h
  haveI := smooth_normalization Z hn
  obtain ⟨T,τ,ht,hk,χ,hM,f,u,hfs,hus,hf,hfi,hu,hfu,hd,hcov⟩ :=
    central_surface C b i hb hp.continuous hps hc.1
  haveI : Nonempty T := Nonempty.map f inferInstance
  have hq := quotient_connected C b i hb hp.continuous hc.1 hfs hus hfu hcov hd
  have hφ : Function.Injective c.2.1 := by
    intro j k hj
    apply (normalizeSmooth Z.val.curve hn).symm.injective.comp Z.val.legal.1
    exact (hc.2.2.1 j).symm.trans ((congrArg (fun z => tip C c.1 a
      (markIndex C c.1 z) 0) hj).trans (hc.2.2.1 k))
  have hcap : cap_record C f u (exterior (centres C) C.ρ (backdrop C b i) p) a :=
    ⟨hfs,hf,hfi,hu,hfu,hcov⟩
  obtain ⟨G,m,l,A,R,v,β,α,k,hfit,hk'⟩ := fit_surface C u hus hd hq c.2.1 hφ hcap
  refine ⟨G,m,l,A,R,v,β,α,hfit,?_⟩
  intro Y hn' b' q' hi' hr' i' p' t' a' w' hp' hfin' hT' hc'
  haveI := smooth_normalization Y hn'
  obtain ⟨k',h₁,h₂,h₃,h₄,h₅⟩ := carry_over C b i i' hb he hV hp hfin hT hp' hfin' hT'
    hc hc' k v hk'.1 hk'.2.1 hk'.2.2.1 hk'.2.2.2.2.1
  refine ⟨k',h₁,h₃,h₄,hk'.2.2.2.1,h₅,?_⟩
  rw [h₂]
  exact hk'.2.2.2.2.2

end ImplicitAtlas.Impl.Full.XP.Completion.CurveFamilies.Covers
