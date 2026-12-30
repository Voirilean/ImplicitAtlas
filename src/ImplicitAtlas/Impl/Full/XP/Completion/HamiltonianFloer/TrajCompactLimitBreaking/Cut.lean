import ImplicitAtlas.Impl.Full.XP.Completion.HamiltonianFloer.TrajCompactLimitBreaking.Graph
set_option synthInstance.maxHeartbeats 300000
set_option maxHeartbeats 1800000
noncomputable section
open scoped Classical Manifold Topology ContDiff ENNReal NNReal
open Filter MeasureTheory
namespace ImplicitAtlas.Impl.Full.XP.Completion.HamiltonianFloer.TrajCompactLimitBreaking
open ImplicitAtlas.Full ImplicitAtlas.Full.HF ImplicitAtlas.Full.HF.HamiltonianFloerSplit
open ImplicitAtlas.Full.HF.TrajectoriesSplit ImplicitAtlas.Full.HF.TrajCompactSplit
open ImplicitAtlas.Full.HF.TrajCompactLimitSplit

section
variable {k l : ℕ} {P : Fin k → Fin l} {s : Fin k → ℝ}

def Deep (P : Fin k → Fin l) (s : Fin k → ℝ)
    (j : Fin (k+1)) (R : ℝ) (p : Fin l) (t : ℝ) : Prop :=
  (∀ i : Fin k, i.val < j.val → P i ≤ p ∧ (P i = p → R < t - s i)) ∧
  (∀ i : Fin k, j.val ≤ i.val → p ≤ P i ∧ (P i = p → t - s i < -R))

def Ordered (P : Fin k → Fin l) (s : Fin k → ℝ) : Prop :=
  ∀ i i', i ≤ i' → P i = P i' → s i ≤ s i'

theorem ordered_of_adj (hp : Monotone P)
    (h : ∀ (i : Fin k) (h : i.val + 1 < k), P i = P ⟨i.val+1,h⟩ → s i ≤ s ⟨i.val+1,h⟩) :
    Ordered P s := by
  cases k
  · exact fun i => Fin.elim0 i
  intro i i' hi
  induction i' using Fin.induction with
  | zero => intro; have : i = 0 := le_antisymm hi (Fin.zero_le _); rw [this]
  | succ t ih =>
    intro he
    by_cases ht : i ≤ t.castSucc
    · have hp' : P i = P t.castSucc := le_antisymm (hp ht)
        ((hp (Fin.castSucc_le_succ t)).trans_eq he.symm)
      exact (ih ht hp').trans (h t.castSucc t.succ.isLt (hp'.symm.trans he))
    · have : i = t.succ := by
        change i.val ≤ t.val + 1 at hi
        change ¬i.val ≤ t.val at ht
        exact Fin.ext (show i.val = t.val + 1 by omega)
      rw [this]

theorem deep_of_adj (hp : Monotone P) (hs : Ordered P s)
    (j : Fin (k+1)) (R : ℝ) (p : Fin l) (t : ℝ)
    (hl : ∀ i : Fin k, i.val + 1 = j.val → P i ≤ p ∧ (P i = p → R < t - s i))
    (hr : ∀ i : Fin k, i.val = j.val → p ≤ P i ∧ (P i = p → t - s i < -R)) :
    Deep P s j R p t := by
  constructor
  · intro i hi
    let a : Fin k := ⟨j.val - 1, by omega⟩
    have hia : i ≤ a := by change i.val ≤ j.val - 1; omega
    obtain ⟨hle, hlt⟩ := hl a (by dsimp [a]; omega)
    refine ⟨(hp hia).trans hle, fun he => ?_⟩
    have ha : P a = p := le_antisymm hle (he.symm.trans_le (hp hia))
    linarith [hlt ha, hs i a hia (he.trans ha.symm)]
  · intro i hi
    let a : Fin k := ⟨j.val, by omega⟩
    have hai : a ≤ i := hi
    obtain ⟨hle, hlt⟩ := hr a rfl
    refine ⟨hle.trans (hp hai), fun he => ?_⟩
    have ha : P a = p := le_antisymm ((hp hai).trans_eq he) hle
    linarith [hlt ha, hs a i hai (ha.trans he.symm)]
end

variable {E X : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace X] [ChartedSpace E X] {M : GW.ClosedSymplectic E X} {n : ℕ}
  {σ : AN.FloerHamiltonianSimplex M.symp n}
  {γm : σ.Orbit 0} {γp : σ.Orbit (Fin.last n)}
  {D : GraphMetric (GraphSpace X n)} {x : ℕ → FloerModuli σ γm γp}
  {S : FloerMarkedSeq D x} {Dom : FloerDomainLimit S} {ML : FloerMorseLimit S Dom}

def DeepQ (Dom : FloerDomainLimit S) (m : ℕ) (j : Fin (Dom.k+1)) (R : ℝ)
    (q : (S.rep (Dom.ψ₁ m)).1.2.tree.Preimage) :=
  let T := (S.rep (Dom.ψ₁ m)).1.2.tree
  Deep (Dom.pieceIdx m) (Dom.sShift m) j R (T.pieceOf q.1) (coords T q).2

theorem ordered_eventually (Dom : FloerDomainLimit S) :
    ∀ᶠ m in atTop, Ordered (Dom.pieceIdx m) (Dom.sShift m) := by
  have aux : ∀ᶠ m in atTop, ∀ (i : Fin Dom.k) (h : i.val+1 < Dom.k),
      Dom.pieceIdx m i = Dom.pieceIdx m ⟨i.val+1,h⟩ →
      Dom.sShift m i ≤ Dom.sShift m ⟨i.val+1,h⟩ := by
    refine eventually_all.mpr fun i => ?_
    by_cases h : i.val+1 < Dom.k
    · filter_upwards [Dom.sShift_gap i h 0] with m hm h' he
      exact (sub_pos.mp (hm he)).le
    · exact Eventually.of_forall fun _ h' => (h h').elim
  exact aux.mono fun m hm => ordered_of_adj (Dom.pieceIdx_mono m) hm

theorem deep_at_mark (Dom : FloerDomainLimit S) (j : Fin (Dom.k+1))
    {φ : ℕ → ℕ} (hφ : Tendsto φ atTop atTop)
    (q : ∀ m, (S.rep (Dom.ψ₁ (φ m))).1.2.tree.Preimage)
    (hq : ∀ m, Valid (S.rep (Dom.ψ₁ (φ m))).1.2.tree (q m))
    (hz : letI := D.curves.points 0 (2 + S.r)
      Tendsto (fun m => (S.L (Dom.ψ₁ (φ m))).point (q m)) atTop (𝓝 (atMark Dom j)))
    (R : ℝ) : ∀ᶠ m in atTop, DeepQ Dom (φ m) j R (q m) := by
  letI := D.curves.points 0 (2 + S.r)
  let T := fun m => (S.rep (Dom.ψ₁ (φ m))).1.2.tree
  let p := fun m => (T m).pieceOf (q m).1
  let t := fun m => (coords (T m) (q m)).2
  have hl : ∀ᶠ m in atTop, ∀ i : Fin Dom.k, i.val+1 = j.val →
      Dom.pieceIdx (φ m) i ≤ p m ∧
        (Dom.pieceIdx (φ m) i = p m → R < t m - Dom.sShift (φ m) i) := by
    refine eventually_all.mpr fun i => ?_
    by_cases he : i.val+1 = j.val
    · have hj : j = i.succ := Fin.ext he.symm
      have hz' := hz
      rw [hj, ← posPoint_eq] at hz'
      by_cases hi : i.val+1 < Dom.k
      · obtain ⟨hb, ht, -⟩ := Dom.breakingNode_tendsto i hi φ hφ q hq hz'
        filter_upwards [hb, ht R] with m hm hs _
        exact ⟨hm.1, fun e => hs e.symm⟩
      · let k' : Fin Dom.k := ⟨Dom.k-1, by have := Dom.tree.one_le; omega⟩
        have hi' : i = k' := Fin.ext (by dsimp [k']; omega)
        rw [hi'] at hz'
        obtain ⟨hb, ht⟩ := Dom.posEnd_tendsto φ hφ q hq hz'
        filter_upwards [hb, ht R] with m hm hs _
        rw [hi']
        exact ⟨hm, fun e => hs e.symm⟩
    · exact Eventually.of_forall fun _ h => (he h).elim
  have hr : ∀ᶠ m in atTop, ∀ i : Fin Dom.k, i.val = j.val →
      p m ≤ Dom.pieceIdx (φ m) i ∧
        (Dom.pieceIdx (φ m) i = p m → t m - Dom.sShift (φ m) i < -R) := by
    refine eventually_all.mpr fun i => ?_
    by_cases he : i.val = j.val
    · have hj : j = i.castSucc := Fin.ext he.symm
      have hz' := hz
      by_cases hi : i.val = 0
      · let k' : Fin Dom.k := ⟨0, by have := Dom.tree.one_le; omega⟩
        have hi' : i = k' := Fin.ext hi
        rw [hj, ← negPoint_eq, hi'] at hz'
        obtain ⟨hb, ht⟩ := Dom.negEnd_tendsto φ hφ q hq hz'
        filter_upwards [hb, ht (-R)] with m hm hs _
        rw [hi']
        exact ⟨hm, fun e => hs e.symm⟩
      · let a : Fin Dom.k := ⟨i.val - 1, by omega⟩
        have ha : a.val + 1 = i.val := by dsimp [a]; omega
        have hj' : j = a.succ := Fin.ext (he.symm.trans ha.symm)
        rw [hj', ← posPoint_eq] at hz'
        have ha' := ha.trans_lt i.isLt
        obtain ⟨hb, -, ht⟩ := Dom.breakingNode_tendsto a ha' φ hφ q hq hz'
        filter_upwards [hb, ht (-R)] with m hm hs _
        rw [show i = ⟨a.val+1,ha'⟩ from Fin.ext ha.symm]
        exact ⟨hm.2, fun e => hs e.symm⟩
    · exact Eventually.of_forall fun _ h => (he h).elim
  filter_upwards [hl,hr,hφ.eventually (ordered_eventually Dom)] with m l r ho
  exact deep_of_adj (Dom.pieceIdx_mono _) ho j R (p m) (t m) l r

end ImplicitAtlas.Impl.Full.XP.Completion.HamiltonianFloer.TrajCompactLimitBreaking
end

