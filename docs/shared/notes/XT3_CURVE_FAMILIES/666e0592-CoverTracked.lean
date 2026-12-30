import ImplicitAtlas.Impl.Full.XP.Completion.CurveFamilies.CoverCarryOver
import ImplicitAtlas.Impl.Full.XP.Completion.CurveFamilies.CoverReduction

noncomputable section
open scoped Manifold ContDiff Topology
open Set Filter TopologicalSpace
open ImplicitAtlas.Full ImplicitAtlas.Full.DM ImplicitAtlas.Full.GW ImplicitAtlas.Full.AN
open ImplicitAtlas.Impl.Full.XP.TerminalAnalysis.RecoveredCurveFamilies.Charts.Smooth.KSFamily.Model
open ImplicitAtlas.Impl.Full.XP.TerminalAnalysis.RecoveredCurveFamilies.Charts.Smooth.KSFamily.Model.Setup
open ImplicitAtlas.Impl.Full.XP.TerminalAnalysis.RecoveredCurveFamilies.Charts.Node.KSFamily.Assembly
open ImplicitAtlas.Impl.Full.XP.TerminalAnalysis.RecoveredCurveFamilies.Charts.Node.KSFamily
namespace ImplicitAtlas.Impl.Full.XP.Completion.CurveFamilies.Covers

open ImplicitAtlas.Full.DM.Impl.TerminalAnalysis
variable {g n r d : ℕ} {Γ : StableMarked 0 r} (C : Cfg 0 r Γ)
  {F : Type} (V W : F → Set Γ.val.curve.N) (s : Finset Γ.val.curve.N)

def tracked (c : Records C F s n d) (b : C.B) (x : StableClasses g n) : Prop :=
  ∃ (A : StableMarked g n) (hn : A.val.curve.nodes = ∅)
      (q : Fin r → RiemannSphere) (hi : Function.Injective q) (hr : 3 ≤ r)
      (i : MarkedCurve.Iso (C.obj b).val (target q hi hr).val)
      (p : A.val.curve.N → RiemannSphere)
      (t : Fin C.δ → Fin d → ℂ) (a : Site C → Fin d → ℂ → A.val.curve.N)
      (u : F → Fin d → Γ.val.curve.N → A.val.curve.N),
    DMcoarsePoint _ A = x ∧ ContMDiff 𝓘(ℂ,ℂ) 𝓘(ℂ,ℂ) ω p ∧
    (∀ y, (p ⁻¹' {y}).Finite) ∧ Function.Surjective p ∧
    (∀ z : ↥((range q)ᶜ : Set RiemannSphere),
      ∃ T : Trivialization (Fin d) (restricted p (range q)ᶜ), z ∈ T.baseSet) ∧
    carries C b i V W s p (fun j => (normalizeSmooth A.val.curve hn).symm (A.val.mark j)) c t a u

theorem track (hb : buffered (centres C) C.ρ) (he : C.S.ρ = C.ρ) (hV : catalogue C V W s)
    (b : C.B) (x : StableClasses g n) (hx : above x (DMcoarsePoint _ (C.obj b)) d) :
    ∃ c : Records C F s n d, tracked C V W s c b x := by
  obtain ⟨A,hn,q,hi,hr,p,rfl,hbq,hp,hfin,hps,hq,hT⟩ := hx
  obtain ⟨i⟩ := markedIso_iff_nonemptyIso.mp ((DMcoarsePoint_eq _ (C.obj b)
    (target q hi hr)).mp hbq.symm)
  have hm := (normalizeSmooth A.val.curve hn).symm.injective.comp A.val.legal.1
  obtain ⟨c,t,a,u,h⟩ := get_record C b i hb he hV hp hfin hT _ hm hq
  exact ⟨c,A,hn,q,hi,hr,i,p,t,a,u,rfl,hp,hfin,hps,hT,h⟩

def Realized (g : ℕ) (c : Records C F s n d) : Prop :=
  ∃ b, ∃ x : StableClasses g n, tracked C V W s c b x

theorem uniform_parameters [Finite F]
    (h : ∀ c : Records C F s n d, Realized C V W s g c →
      ∃ U ∈ 𝓝 C.b0, ∃ (m : ℕ) (P : CurveFamilyData g (n+m)) (K : Set P.B), IsCompact K ∧
        ∀ b ∈ U, ∀ x, tracked C V W s c b x →
        ∃ z ∈ K, ∃ a : Stabilization (n := n) (r := m) (P.obj z).val,
          DMcoarsePoint _ a.target = x) :
    ∃ U ∈ 𝓝 C.b0, ∃ (k : ℕ) (m : Fin k → ℕ) (P : ∀ i, CurveFamilyData g (n+m i))
      (K : ∀ i, Set (P i).B), (∀ i, IsCompact (K i)) ∧
      ∀ b ∈ U, ∀ (x : StableClasses g n) (c : Records C F s n d), tracked C V W s c b x →
        ∃ (i : Fin k) (z : (P i).B), z ∈ K i ∧
          ∃ a : Stabilization (n := n) (r := m i) ((P i).obj z).val, DMcoarsePoint _ a.target = x := by
  classical
  let J := {c : Records C F s n d // Realized C V W s g c}
  haveI : Finite (Records C F s n d) := finite_records C s
  let e := (Finite.equivFin J).symm
  choose U hU m P K hk hs using fun i => h (e i).val (e i).property
  refine ⟨⋂ i, U i,iInter_mem.mpr hU,_,m,P,K,hk,?_⟩
  intro b hb x c hc
  let j : J := ⟨c,b,x,hc⟩
  obtain ⟨i,hi⟩ := e.surjective j
  have hi' : (e i).val = c := congrArg Subtype.val hi
  exact ⟨i,hs i b (mem_iInter.mp hb i) x (hi'.symm ▸ hc)⟩

end ImplicitAtlas.Impl.Full.XP.Completion.CurveFamilies.Covers
