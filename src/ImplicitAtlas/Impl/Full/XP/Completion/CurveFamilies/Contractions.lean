import ImplicitAtlas.Impl.Full.GW.GromovSeparated.Forget
import ImplicitAtlas.Impl.Full.GW.IsoLift.Basic
import ImplicitAtlas.Impl.Full.DM.TerminalAnalysis.RigidificationExistence

/-! Forgetting ordered auxiliary markings. Pardon, Definitions 9.1.1 and 9.2.1.
The geometric input in the induction is just the last-section comparison.
No existence or uniqueness of multi-step stabilizations is assumed. -/
noncomputable section
open ImplicitAtlas.Full ImplicitAtlas.Full.GW ImplicitAtlas.Full.DM
open ImplicitAtlas.Impl.Full.GW.GromovSeparated
open ImplicitAtlas.Full.DM.Impl.StableComponents
namespace ImplicitAtlas.Impl.Full.XP.Completion.CurveFamilies

variable {g n r : ℕ} {D : CurveMetrics}

theorem rigidify : ∀ g n (C : MarkedCurve g n), Nonempty (Rigidification C) :=
  ImplicitAtlas.Full.DM.Impl.TerminalAnalysis.rigidificationExistence

theorem universal (hg : stableRange g n) (h : lastSectionComparison D g n) :
    UniversalProjectionStatement g n := by
  letI := D.curves g (n+1)
  letI := D.points g n
  have hs := exists_stabilization hg h
  obtain ⟨e, he⟩ := h
  exact fun _ => ⟨e.toEquiv, fun B => ⟨hs B, he B⟩⟩

theorem uniqueTarget {A : MarkedCurve g n} {B C : StableMarked g n}
    {p : A.curve.C → B.val.curve.C} {q : A.curve.C → C.val.curve.C}
    (hp : Contraction A B.val p) (hq : Contraction A C.val q) :
    ∃! e : MarkedCurve.Iso B.val C.val, e.hom ∘ p = q := by
  obtain ⟨e, he⟩ := iso_of_contractions hp hq (fun _ => ()) (fun _ => ())
    (fun K h => (noUnstableRational_of_isStable g n B.val B.property K h).elim)
    (fun K h => (noUnstableRational_of_isStable g n C.val C.property K h).elim)
    (fun _ => rfl)
  refine ⟨e, funext he, fun f hf => ?_⟩
  have hhom : f.hom = e.hom := by
    apply Equiv.ext
    intro y
    obtain ⟨x, rfl⟩ := hp.onto y
    exact (congrFun hf x).trans (he x).symm
  have hl := ImplicitAtlas.Impl.Full.GW.IsoLift.Basic.proved f e hhom
  exact MarkedCurve.Iso.ext (fun x => by rw [hl])

theorem target_eq {A : MarkedCurve g n} {B C : StableMarked g n}
    {p : A.curve.C → B.val.curve.C} {q : A.curve.C → C.val.curve.C}
    (hp : Contraction A B.val p) (hq : Contraction A C.val q) :
    DMcoarsePoint _ B = DMcoarsePoint _ C := by
  obtain ⟨e, _, _⟩ := uniqueTarget (B := B) (C := C) hp hq
  exact (DMcoarsePoint_eq _ _ _).mpr (markedIso_iff_nonemptyIso.mpr ⟨e⟩)

theorem target_eq_aux {A B : StableMarked g (n+r)}
    (s : Stabilization (n := n) (r := r) A.val) (t : Stabilization (n := n) (r := r) B.val)
    (h : auxiliaryClass (n := n) (r := r) A = auxiliaryClass B) :
    DMcoarsePoint _ s.target = DMcoarsePoint _ t.target := by
  obtain ⟨σ, ⟨e⟩⟩ := (DM.auxiliaryClass_eq_iff (n := n) (r := r) A B).mp h
  let i : Fin n ↪ Fin (n+r) := ⟨Fin.castAdd r, Fin.castAdd_injective n r⟩
  have e' : MarkedCurve.Iso (dropAux (n := n) B.val) (dropAux (n := n) A.val) := by
    rw [← dropAux_reindex B.val σ]
    exact restrictIso e i
  exact target_eq (B := s.target) (C := t.target) (contraction_comp_iso e' s.contracts) t.contracts

theorem stabilize (hl : ∀ k, stableRange g k → lastSectionComparison D g k)
    (hg : stableRange g n) (r : ℕ) (B : StableMarked g (n+r)) :
    Nonempty (Stabilization (n := n) (r := r) B.val) := by
  induction r with
  | zero =>
    let e : MarkedCurve.Iso (dropAux (n := n) (r := 0) B.val) B.val :=
      identIso (X := dropAux (n := n) (r := 0) B.val) B.val.legal (fun _ => rfl)
    exact ⟨⟨hg, B, e.hom, Contraction.iso e⟩⟩
  | succ r ih =>
    have hk : stableRange g (n+r) := by unfold stableRange at *; omega
    obtain ⟨s⟩ := exists_stabilization hk (hl _ hk) B
    obtain ⟨t⟩ := ih s.target
    let i : Fin n ↪ Fin (n+r) := ⟨Fin.castAdd r, Fin.castAdd_injective n r⟩
    exact ⟨⟨hg, t.target, t.contract ∘ s.contract,
      contraction_trans (contraction_restrict s.contracts i) t.contracts⟩⟩

theorem forgetStatement (hl : ∀ k, stableRange g k → lastSectionComparison D g k) (n r : ℕ) :
    ForgetStabilizeStatement g n r := by
  intro hg
  constructor
  · intro x
    obtain ⟨y, rfl⟩ := Quotient.exists_rep x
    obtain ⟨B, rfl⟩ := Quotient.exists_rep y
    obtain ⟨s⟩ := stabilize hl hg r B
    refine ⟨DMcoarsePoint _ s.target, ⟨B, s, rfl, rfl⟩, ?_⟩
    rintro _ ⟨C, t, h, rfl⟩
    exact target_eq_aux t s h
  · intro B
    obtain ⟨s⟩ := stabilize hl hg r B
    exact ⟨s, fun t => uniqueTarget (B := s.target) (C := t.target) s.contracts t.contracts⟩

end ImplicitAtlas.Impl.Full.XP.Completion.CurveFamilies
