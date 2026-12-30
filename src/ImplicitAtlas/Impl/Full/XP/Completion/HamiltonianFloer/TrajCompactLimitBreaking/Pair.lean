import ImplicitAtlas.Impl.Full.XP.Completion.HamiltonianFloer.TrajCompactLimitBreaking.Bubble

/-! Surjectivity rules out an unobserved piece between two points deep in the same neck. -/

set_option synthInstance.maxHeartbeats 300000
set_option maxHeartbeats 1800000
noncomputable section
open scoped Classical Manifold Topology ContDiff ENNReal NNReal
open Filter MeasureTheory
namespace ImplicitAtlas.Impl.Full.XP.Completion.HamiltonianFloer.TrajCompactLimitBreaking
open ImplicitAtlas.Full ImplicitAtlas.Full.HF ImplicitAtlas.Full.HF.HamiltonianFloerSplit
open ImplicitAtlas.Full.HF.TrajectoriesSplit ImplicitAtlas.Full.HF.TrajCompactSplit
open ImplicitAtlas.Full.HF.TrajCompactLimitSplit

variable {E X : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace X] [ChartedSpace E X] {M : GW.ClosedSymplectic E X} {n : ℕ}
  {σ : AN.FloerHamiltonianSimplex M.symp n}
  {γm : σ.Orbit 0} {γp : σ.Orbit (Fin.last n)}
  {D : GraphMetric (GraphSpace X n)} {x : ℕ → FloerModuli σ γm γp}
  {S : FloerMarkedSeq D x} {Dom : FloerDomainLimit S} {ML : FloerMorseLimit S Dom}

variable {A : DM.CurveCharts}

theorem loop_at {U : AN.Cylinder → X} {γ : AN.AngleCircle → X} {l : Filter ℝ}
    (h : AN.TendstoLoopUniformly U γ l) (t : AN.AngleCircle) :
    Tendsto (fun s => U (t,s)) l (𝓝 (γ t)) := by
  letI : Fact (0 < 2 * Real.pi) := ⟨by positivity⟩
  refine tendsto_nhds.mpr fun V ho hV => ?_
  let W : Set (X × AN.AngleCircle) := {q | q.1 ∈ V ∨ q.2 ≠ t}
  have htc : IsClosed ({t} : Set AN.AngleCircle) := by
    rw [← Metric.closedBall_zero]
    exact Metric.isClosed_ball
  have hw : IsOpen W := (ho.preimage continuous_fst).union (htc.isOpen_compl.preimage continuous_snd)
  have hg : ∀ t', (γ t', t') ∈ W := by
    intro t'
    by_cases he : t' = t
    · subst t'; exact Or.inl hV
    · exact Or.inr he
  filter_upwards [h W hw hg] with s hs
  exact (hs t).resolve_right (not_not.mpr rfl)

theorem dist_limit_left (D : GraphMetric (GraphSpace X n)) {Y : Type*} {l : Filter Y} [l.NeBot]
    {u v : Y → X} {a b : X} {ε : ℝ} (hu : Tendsto u l (𝓝 a)) (hv : Tendsto v l (𝓝 b))
    (h : ∀ᶠ y in l, rho D (u y) (v y) < ε) : rho D a b ≤ ε :=
  le_of_tendsto ((rho_cont D).continuousAt.tendsto.comp (hu.prod_mk_nhds hv))
    (h.mono fun _ he => he.le)

theorem deep_plus {k l : ℕ} {P : Fin k → Fin l} {s : Fin k → ℝ}
    {j : Fin (k+1)} {p q : Fin l} {u v R : ℝ}
    (hu : Deep P s j R p u) (hv : Deep P s j R q v) (hp : p < q) :
    (∀ a, u ≤ a → Deep P s j R p a) ∧ (∀ b, b ≤ v → Deep P s j R q b) := by
  constructor
  · intro a ha
    refine ⟨fun i hi => ⟨(hu.1 i hi).1, fun he => ?_⟩, fun i hi =>
      ⟨(hu.2 i hi).1, fun he => ?_⟩⟩
    · linarith [(hu.1 i hi).2 he]
    · exact (not_le_of_gt hp ((hv.2 i hi).1.trans_eq he)).elim
  · intro b hb
    refine ⟨fun i hi => ⟨(hv.1 i hi).1, fun he => ?_⟩, fun i hi =>
      ⟨(hv.2 i hi).1, fun he => ?_⟩⟩
    · exact (not_le_of_gt hp (he.symm.trans_le (hu.1 i hi).1)).elim
    · linarith [(hv.2 i hi).2 he]

theorem deep_adjacent {k l : ℕ} {P : Fin k → Fin l} {s : Fin k → ℝ}
    {j : Fin (k+1)} {p q : Fin l} {u v R : ℝ} (surj : Function.Surjective P)
    (hu : Deep P s j R p u) (hv : Deep P s j R q v) (hp : p < q) :
    p.succ = q.castSucc := by
  by_contra h
  have hlt : p.val + 1 < q.val := by
    change p.val < q.val at hp
    exact lt_of_le_of_ne hp (fun he => h (Fin.ext he))
  obtain ⟨i,hi⟩ := surj ⟨p.val+1, hlt.trans q.isLt⟩
  rcases lt_or_ge i.val j.val with he | he
  · have h1 := (hu.1 i he).1
    rw [hi] at h1
    exact Nat.not_succ_le_self _ h1
  · have h1 := (hv.2 i he).1
    rw [hi] at h1
    exact not_le_of_gt hlt h1

theorem pair_bound {k l : ℕ} {P : Fin k → Fin l} {s : Fin k → ℝ}
    (a : FloerTrajectory σ γm γp l) {j : Fin (k+1)} {p q : Fin l}
    {u v R ε : ℝ} (he : 0 < ε) (surj : Function.Surjective P)
    (hosc : ∀ p u v, Deep P s j R p u → Deep P s j R p v →
      ∀ t, rho D (mainVal a p (t,u)) (mainVal a p (t,v)) < ε)
    (hu : Deep P s j R p u) (hv : Deep P s j R q v)
    (t : AN.AngleCircle) :
    rho D (mainVal a p (t,u)) (mainVal a q (t,v)) ≤ ε + ε := by
  have aux : ∀ (i b : Fin l) (x y : ℝ), i < b → Deep P s j R i x → Deep P s j R b y →
      rho D (mainVal a i (t,x)) (mainVal a b (t,y)) ≤ ε + ε := by
    intro i b x y hi hx hy
    obtain ⟨hl,hr⟩ := deep_plus hx hy hi
    have heq := deep_adjacent surj hx hy hi
    have h1 : rho D (mainVal a i (t,x)) ((a.building.orbit i.succ).angleLoop t) ≤ ε :=
      dist_limit_left D tendsto_const_nhds (loop_at (a.building.asymptotic_pos i) t)
        ((eventually_ge_atTop x).mono fun z hz => hosc i x z hx (hl z hz) t)
    have h2 : rho D ((a.building.orbit b.castSucc).angleLoop t) (mainVal a b (t,y)) ≤ ε :=
      dist_limit_left D (loop_at (a.building.asymptotic_neg b) t) tendsto_const_nhds
        ((eventually_le_atBot y).mono fun z hz => hosc b z y (hr z hz) hy t)
    rw [heq] at h1
    exact (rho_tri D _ _ _).trans (add_le_add h1 h2)
  rcases lt_trichotomy p q with h | h | h
  · exact aux p q u v h hu hv
  · subst q
    exact (hosc _ _ _ hu hv t).le.trans (le_add_of_nonneg_right he.le)
  · rw [rho_symm]; exact aux q p v u h hv hu

end ImplicitAtlas.Impl.Full.XP.Completion.HamiltonianFloer.TrajCompactLimitBreaking
end

