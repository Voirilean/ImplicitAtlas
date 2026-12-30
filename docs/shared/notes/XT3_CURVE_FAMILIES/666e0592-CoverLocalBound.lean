import ImplicitAtlas.Impl.Full.XP.Completion.CurveFamilies.ForgetAux
import ImplicitAtlas.Impl.Full.XP.Completion.CurveFamilies.CoverTarget
import ImplicitAtlas.Impl.Full.XP.Completion.CurveFamilies.CoverRepresent

noncomputable section
open scoped Topology
open Set Filter TopologicalSpace
open ImplicitAtlas.Full ImplicitAtlas.Full.DM ImplicitAtlas.Full.GW
namespace ImplicitAtlas.Impl.Full.XP.Completion.CurveFamilies

open ImplicitAtlas.Full.DM.Impl.TerminalAnalysis ImplicitAtlas.Full.AN
open scoped Manifold ContDiff
namespace Covers

variable {g n r d : ℕ}

def above (x : StableClasses g n) (y : StableClasses 0 r) (d : ℕ) : Prop :=
  ∃ (A : StableMarked g n) (hn : A.val.curve.nodes = ∅)
      (q : Fin r → RiemannSphere) (hq : Function.Injective q) (hr : 3 ≤ r)
      (F : A.val.curve.N → RiemannSphere),
    DMcoarsePoint _ A = x ∧ DMcoarsePoint _ (target q hq hr) = y ∧
    ContMDiff 𝓘(ℂ,ℂ) 𝓘(ℂ,ℂ) ω F ∧
    (∀ t, (F ⁻¹' {t}).Finite) ∧ Function.Surjective F ∧
    (∀ j, F ((normalizeSmooth A.val.curve hn).symm (A.val.mark j)) ∈ Set.range q) ∧
    ∀ z : ↥((Set.range q)ᶜ : Set RiemannSphere),
      ∃ T : Trivialization (Fin d) (restricted F (Set.range q)ᶜ), z ∈ T.baseSet

theorem smooth_above {x : StableClasses g n} (hx : x ∈ smoothClasses g n) :
    ∃ r ≤ 3*g+n+4, ∃ d ≤ g+1, 3 ≤ r ∧ 0 < d ∧ ∃ y : StableClasses 0 r, above x y d := by
  obtain ⟨A,hA,rfl⟩ := hx
  obtain ⟨r,q,F,d,hr,hr',hq,hF,hf,hs,hm,hd,hd',ht⟩ := represent A hA
  exact ⟨r,hr',d,hd',hr,hd,_,A,hA,q,hq,hr,F,rfl,rfl,hF,hf,hs,hm,ht⟩

theorem family_image (hg : stableRange g n) (m : ℕ) (P : CurveFamilyData g (n+m))
    {K : Set P.B} (hk : IsCompact K) :
    letI := WT.dmTopology g n
    ∃ L : Set (StableClasses g n), IsCompact L ∧
      ∀ b ∈ K, ∀ s : Stabilization (n := n) (r := m) (P.obj b).val, DMcoarsePoint _ s.target ∈ L := by
  letI := WT.dmTopology g n
  letI := WT.dmTopology g (n+m)
  have hm : stableRange g (n+m) := by unfold stableRange at hg ⊢;omega
  obtain ⟨f,hc,hf⟩ := forget_aux hg m
  exact ⟨_,hk.image (hc.comp (analytic_base hm P)),fun b hb s => ⟨b,hb,hf _ s⟩⟩

def bounded_lifts (g n r d : ℕ) : Prop :=
  letI := WT.dmTopology 0 r
  ∀ y : StableClasses 0 r, ∃ V ∈ 𝓝 y,
    ∃ (k : ℕ) (m : Fin k → ℕ) (P : ∀ i, CurveFamilyData g (n + m i)) (K : ∀ i, Set (P i).B),
      (∀ i, IsCompact (K i)) ∧
      ∀ (x : StableClasses g n) (z : StableClasses 0 r), z ∈ V → above x z d →
        ∃ (i : Fin k) (b : (P i).B), b ∈ K i ∧
          ∃ s : Stabilization (n := n) (r := m i) ((P i).obj b).val, DMcoarsePoint _ s.target = x

theorem bound_one (hg : stableRange g n) (hr : 3 ≤ r) (h : bounded_lifts g n r d) :
    letI := WT.dmTopology g n
    ∃ L : Set (StableClasses g n), IsCompact L ∧
      ∀ (x : StableClasses g n) (z : StableClasses 0 r), above x z d → x ∈ L := by
  classical
  letI := WT.dmTopology g n
  letI := WT.dmTopology 0 r
  haveI := compact_rational r (by unfold stableRange;omega)
  have hh : ∀ y : StableClasses 0 r, ∃ V ∈ 𝓝 y,
      ∃ L : Set (StableClasses g n), IsCompact L ∧
        ∀ (x : StableClasses g n) (z : StableClasses 0 r), z ∈ V → above x z d → x ∈ L := by
    intro y
    obtain ⟨V,hV,k,m,P,K,hK,hs⟩ := h y
    choose L hc hl using fun i => family_image hg (m i) (P i) (hK i)
    refine ⟨V,hV,_,(finite_univ : (univ : Set (Fin k)).Finite).isCompact_biUnion
      (fun i _ => hc i),?_⟩
    intro x z hz hx
    obtain ⟨i,b,hb,s,rfl⟩ := hs x z hz hx
    exact mem_iUnion₂.mpr ⟨i,mem_univ _,hl i b hb s⟩
  choose V hV L hc hs using hh
  obtain ⟨t,_,ht⟩ := (isCompact_univ (X := StableClasses 0 r)).elim_nhds_subcover V
    (fun y _ => hV y)
  refine ⟨_,t.finite_toSet.isCompact_biUnion (fun y _ => hc y),?_⟩
  intro x z hx
  obtain ⟨y,hy,hz⟩ := mem_iUnion₂.mp (ht (mem_univ z))
  exact mem_iUnion₂.mpr ⟨y,hy,hs y x z hz hx⟩

end Covers

end ImplicitAtlas.Impl.Full.XP.Completion.CurveFamilies
