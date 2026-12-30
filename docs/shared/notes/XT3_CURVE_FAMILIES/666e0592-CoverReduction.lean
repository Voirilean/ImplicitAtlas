import ImplicitAtlas.Impl.Full.XP.Completion.CurveFamilies.CoverLocalBound

noncomputable section
open scoped Topology
open Set Filter TopologicalSpace
open ImplicitAtlas.Full ImplicitAtlas.Full.DM ImplicitAtlas.Full.GW
namespace ImplicitAtlas.Impl.Full.XP.Completion.CurveFamilies

namespace Covers

variable {g n : ℕ}

theorem smooth_limits (hg : stableRange g n)
    (h : ∀ r ≤ 3*g+n+4, ∀ d ≤ g+1, 3 ≤ r → 0 < d → bounded_lifts g n r d) :
    letI := WT.dmTopology g n
    ∀ l : Filter (StableClasses g n), l.NeBot → smoothClasses g n ∈ l → ∃ x, ClusterPt x l := by
  classical
  letI := WT.dmTopology g n
  let I := Fin (3*g+n+4+1) × Fin (g+1+1)
  have H : ∀ i : I, ∃ L : Set (StableClasses g n), IsCompact L ∧
      (3 ≤ i.1.val → 0 < i.2.val →
      ∀ (x : StableClasses g n) (z : StableClasses 0 i.1.val), above x z i.2.val → x ∈ L) := by
    intro i
    by_cases hp : 3 ≤ i.1.val ∧ 0 < i.2.val
    · obtain ⟨L,hL,hh⟩ := bound_one hg hp.1
        (h _ (Nat.le_of_lt_succ i.1.isLt) _ (Nat.le_of_lt_succ i.2.isLt) hp.1 hp.2)
      exact ⟨L,hL,fun _ _ => hh⟩
    exact ⟨∅,isCompact_empty,fun a b => False.elim (hp ⟨a,b⟩)⟩
  choose L hc hs using H
  have hc' := (finite_univ : (univ : Set I).Finite).isCompact_biUnion (fun i _ => hc i)
  intro l hl hm
  have hm' : (⋃ i ∈ (univ : Set I), L i) ∈ l := by
    apply mem_of_superset hm
    intro x hx
    obtain ⟨r,hr,d,hd,k,e,z,hz⟩ := smooth_above hx
    let i : I := (⟨r,Nat.lt_succ_of_le hr⟩,⟨d,Nat.lt_succ_of_le hd⟩)
    exact mem_iUnion₂.mpr ⟨i,mem_univ _,hs i k e x z hz⟩
  obtain ⟨x,_,hx⟩ := hc' (f := l) (le_principal_iff.mpr hm')
  exact ⟨x,hx⟩

end Covers

theorem after_covers
    (h : ∀ g n, stableRange g n → (n = 0 ∨ (g = 1 ∧ n = 1)) →
      ∀ r ≤ 3*g+n+4, ∀ d ≤ g+1, 3 ≤ r → 0 < d → Covers.bounded_lifts g n r d) :
    ImplicitAtlas.Full.DM.CurveFamilies :=
  after_bridge fun g n hg hm => Covers.smooth_limits hg (h g n hg hm)

end ImplicitAtlas.Impl.Full.XP.Completion.CurveFamilies
