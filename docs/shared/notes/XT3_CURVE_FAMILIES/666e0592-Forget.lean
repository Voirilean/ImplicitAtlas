import ImplicitAtlas.Impl.Full.XP.Completion.CurveFamilies.Family
import ImplicitAtlas.Impl.Full.XP.Completion.CurveFamilies.Projection

/-! The forgetful map on classes is continuous and open. Its restriction to
each actual family has a continuous total-space contraction. -/
noncomputable section
open ImplicitAtlas.Full ImplicitAtlas.Full.GW ImplicitAtlas.Full.DM
open ImplicitAtlas.Impl.Full.GW.GromovSeparated
namespace ImplicitAtlas.Impl.Full.XP.Completion.CurveFamilies

variable {g n r : ℕ} {D : CurveMetrics} {A : CurveCharts}

theorem forgetOpen
    (ha : ∀ k (h : stableRange g k), atlasComparison D (A g k h))
    (hl : ∀ k, stableRange g k → lastSectionComparison D g k)
    (hg : stableRange g n) (r : ℕ) :
    letI := D.curves g n
    letI := D.curves g (n+r)
    ∃ f : StableClasses g (n+r) → StableClasses g n, Continuous f ∧ IsOpenMap f ∧
      ∀ B : StableMarked g (n+r), ∀ s : Stabilization (n := n) (r := r) B.val,
        f (DMcoarsePoint _ B) = DMcoarsePoint _ s.target := by
  induction r with
  | zero =>
    letI := D.curves g n
    letI := D.curves g (n+0)
    refine ⟨id, continuous_id, (fun _ h => by rwa [Set.image_id]), fun B s => ?_⟩
    let e : MarkedCurve.Iso (dropAux (n := n) (r := 0) B.val) B.val :=
      identIso (X := dropAux (n := n) (r := 0) B.val) B.val.legal (fun _ => rfl)
    exact target_eq (B := B) (C := s.target) (Contraction.iso e) s.contracts
  | succ r ih =>
    letI := D.curves g n
    letI := D.curves g (n+r)
    letI := D.curves g (n+r+1)
    letI := D.curves g (n+(r+1))
    letI := D.points g (n+r)
    have hk : stableRange g (n+r) := by unfold stableRange at hg ⊢; omega
    obtain ⟨e, he⟩ := hl _ hk
    obtain ⟨f, hc, ho, hf⟩ := ih
    let π := UniversalCurve.coarseProjQuot (markedRelation g (n+r))
    have hπ : Continuous π := (ha _ hk).2.2.2.2.1
    refine ⟨f ∘ π ∘ e, hc.comp (hπ.comp e.continuous),
      ho.comp ((projection_open (ha _ hk)).comp e.isOpenMap), ?_⟩
    intro B u
    obtain ⟨s⟩ := exists_stabilization hk (hl _ hk) B
    obtain ⟨t⟩ := stabilize hl hg r s.target
    let i : Fin n ↪ Fin (n+r) := ⟨Fin.castAdd r, Fin.castAdd_injective n r⟩
    have ht : Contraction (dropAux (n := n) (r := r+1) B.val) t.target.val
        (t.contract ∘ s.contract) :=
      contraction_trans (contraction_restrict s.contracts i) t.contracts
    exact (congrArg f (he B s).2).trans ((hf s.target t).trans
      (target_eq (B := t.target) (C := u.target) ht u.contracts))

theorem forget
    (ha : ∀ k (h : stableRange g k), atlasComparison D (A g k h))
    (hl : ∀ k, stableRange g k → lastSectionComparison D g k)
    (hg : stableRange g n) (hk : stableRange g (n+r))
    (hr : ∀ σ : Equiv.Perm (Fin r), letI := D.curves g (n+r)
      Continuous (reorderClass (g := g) (n := n) σ)) :
    forgetComparison D A g n r hg hk := by
  letI := D.curves g n
  letI := D.curves g (n+r)
  obtain ⟨f, hc, _, hf⟩ := forgetOpen ha hl hg r
  refine ⟨hr, ⟨f, hc, hf, ?_, ?_⟩, forgetStatement hl n r⟩
  · intro σ
    funext x
    obtain ⟨B, rfl⟩ := Quotient.exists_rep x
    obtain ⟨s⟩ := stabilize hl hg r B
    obtain ⟨t⟩ := stabilize hl hg r (reindexStable B σ)
    exact (hf _ t).trans ((target_eq_aux t s (DM.auxiliaryClass_reindex B σ)).trans (hf _ s).symm)
  · intro x
    let P := A g (n+r) hk x
    letI := P.geom.base_hausdorff
    let s := fun b : P.B => Classical.choice (stabilize hl hg r (P.obj b))
    obtain ⟨F, _⟩ := family P.asFamily s
    exact ⟨F, fun b => hf (P.obj b) (F.stab b)⟩

end ImplicitAtlas.Impl.Full.XP.Completion.CurveFamilies
