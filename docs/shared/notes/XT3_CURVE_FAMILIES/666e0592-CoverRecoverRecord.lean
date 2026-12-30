import ImplicitAtlas.Impl.Full.XP.Completion.CurveFamilies.CoverCentralRecord
import ImplicitAtlas.Impl.Full.XP.Completion.CurveFamilies.CoverGlueIso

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

theorem recover_record (hb : buffered (centres C) C.ρ) (he : C.S.ρ = C.ρ) (hr' : C.ρ < 1)
    (hV : catalogue C V W s) (h : Realized C V W s g c) :
    ∃ U ∈ 𝓝 C.b0, ∃ (G m : ℕ) (A : StableMarked G (n+m)) (R : Cfg G (n+m) A)
      (K : Set R.B), IsCompact K ∧ ∀ b ∈ U, ∀ x : StableClasses g n, tracked C V W s c b x →
      ∃ z ∈ K, ∃ (Z : StableMarked g n) (hn : Z.val.curve.nodes = ∅),
        DMcoarsePoint _ Z = x ∧ recovers R z Z hn := by
  obtain ⟨G,m,l,A,R,u,β,α,hf,hu⟩ := central_record C V W s c hb he hV h
  obtain ⟨U,hU,K,hK,hz⟩ := compact_coordinates C R β α
  refine ⟨U,hU,G,m,A,R,K,hK,?_⟩
  rintro b hbu x ⟨Z,hn,q,hi,hr,i,p,t,a,w,hx,hp,hfin,hps,hT,hc⟩
  haveI := smooth_normalization Z hn
  have ht : roots C (D := c.1) b t := fun e => (hc.1.2.2.1 e).1
  obtain ⟨z,hz',ha⟩ := hz b hbu t ht
  obtain ⟨f,hcap⟩ := hu Z hn b q hi hr i p t a w hp hfin hT hc
  obtain ⟨L,hl,hl'⟩ := outer_map C hcap hf.2.2.1 hf.2.2.2.2.1
  obtain ⟨e,he'⟩ := glue_isomorphism C R u β α hf ha hl hl' i hc.1 hcap hb he hp hfin hr' hps
  refine ⟨z,hz',Z,hn,hx,open_node C R β α ha ht (punctured C b i),e,?_⟩
  intro j
  exact (he' j).trans (hc.2.2.1 j)

end ImplicitAtlas.Impl.Full.XP.Completion.CurveFamilies.Covers
