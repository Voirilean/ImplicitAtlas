import ImplicitAtlas.Impl.Full.XP.Completion.CurveFamilies.AllForget

noncomputable section
open scoped Topology
open Set Filter TopologicalSpace
open ImplicitAtlas.Full ImplicitAtlas.Full.DM ImplicitAtlas.Full.GW
namespace ImplicitAtlas.Impl.Full.XP.Completion.CurveFamilies

open ImplicitAtlas.Impl.Full.GW.GromovSeparated
variable {g n : ℕ}

/-- Continuity of stabilization after dropping auxiliary marks, before
any compactness of the original moduli space has been proved. -/
theorem forget_aux (hg : stableRange g n) (r : ℕ) :
    letI := WT.dmTopology g n
    letI := WT.dmTopology g (n+r)
    ∃ f : StableClasses g (n+r) → StableClasses g n, Continuous f ∧
      ∀ B : StableMarked g (n+r), ∀ s : Stabilization (n := n) (r := r) B.val,
        f (DMcoarsePoint _ B) = DMcoarsePoint _ s.target := by
  induction r with
  | zero =>
    letI := WT.dmTopology g n
    letI := WT.dmTopology g (n+0)
    refine ⟨id,continuous_id,fun B s => ?_⟩
    let e : MarkedCurve.Iso (dropAux (n := n) (r := 0) B.val) B.val :=
      identIso (X := dropAux (n := n) (r := 0) B.val) B.val.legal (fun _ => rfl)
    exact target_eq (B := B) (C := s.target) (Contraction.iso e) s.contracts
  | succ r ih =>
    letI := WT.dmTopology g n
    letI := WT.dmTopology g (n+r)
    letI := WT.dmTopology g (n+r+1)
    letI := WT.dmTopology g (n+(r+1))
    letI := pointedTopology g (n+r)
    have hk : stableRange g (n+r) := by unfold stableRange at hg ⊢;omega
    obtain ⟨f,hc,hf⟩ := ih
    let π := UniversalCurve.coarseProjQuot (markedRelation g (n+r))
    refine ⟨f ∘ π ∘ forgetLast hk,hc.comp ((proj_cont _ _).comp (forget_all hk)),?_⟩
    intro B u
    obtain ⟨s⟩ := stabilization hk 1 B.val
    obtain ⟨t⟩ := stabilization hg r s.target.val
    let i : Fin n ↪ Fin (n+r) := ⟨Fin.castAdd r,Fin.castAdd_injective n r⟩
    have ht : Contraction (dropAux (n := n) (r := r+1) B.val) t.target.val
        (t.contract ∘ s.contract) :=
      contraction_trans (contraction_restrict s.contracts i) t.contracts
    have he : π (forgetLast hk (DMcoarsePoint _ B)) = DMcoarsePoint _ s.target :=
      congrArg π (forgetLast_apply hk B s)
    exact (congrArg f he).trans ((hf s.target t).trans
      (target_eq (B := t.target) (C := u.target) ht u.contracts))

theorem compact_rational (n : ℕ) (h : stableRange 0 n) :
    @CompactSpace _ (WT.dmTopology 0 n) := by
  refine compact_induction (versal_cover 0) ?_ (fun _ k => add_all k) n h
  intro m hm hmin
  have he : m = 3 := by unfold stableRange at hm;omega
  subst m
  exact compact_sphere

end ImplicitAtlas.Impl.Full.XP.Completion.CurveFamilies
