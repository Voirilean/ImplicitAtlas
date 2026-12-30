import ImplicitAtlas.Impl.Full.XP.Completion.HamiltonianFloer.TrajCompactLimitBreaking.Cut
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

theorem deep_unique {k l : ℕ} {P : Fin k → Fin l} {s : Fin k → ℝ}
    {j j' : Fin (k+1)} {p : Fin l} {t : ℝ}
    (h : Deep P s j 0 p t) (h' : Deep P s j' 0 p t) : j = j' := by
  have aux : ∀ a b : Fin (k+1), Deep P s a 0 p t → Deep P s b 0 p t → a ≤ b := by
    intro a b ha hb
    by_contra! hlt
    let i : Fin k := ⟨b.val, by omega⟩
    obtain ⟨hl, hs⟩ := ha.1 i hlt
    obtain ⟨hr, ht⟩ := hb.2 i le_rfl
    have he := le_antisymm hl hr
    linarith [hs he, ht he]
  exact le_antisymm (aux _ _ h h') (aux _ _ h' h)

theorem deep_weaken {k l : ℕ} {P : Fin k → Fin l} {s : Fin k → ℝ}
    {j : Fin (k+1)} {p : Fin l} {t R R' : ℝ}
    (h : Deep P s j R p t) (hr : R' ≤ R) : Deep P s j R' p t :=
  ⟨fun i hi => ⟨(h.1 i hi).1, fun e => hr.trans_lt ((h.1 i hi).2 e)⟩,
   fun i hi => ⟨(h.2 i hi).1, fun e => ((h.2 i hi).2 e).trans_le (neg_le_neg hr)⟩⟩

/-- Sequences deep in a moving neck cannot accumulate in any other fibre region. -/
theorem identify_deep (Dom : FloerDomainLimit S) (j : Fin (Dom.k+1))
    {φ : ℕ → ℕ} (hφ : Tendsto φ atTop atTop)
    (q : ∀ m, (S.rep (Dom.ψ₁ (φ m))).1.2.tree.Preimage)
    (hq : ∀ m, Valid (S.rep (Dom.ψ₁ (φ m))).1.2.tree (q m))
    (hd : ∀ R : ℝ, ∀ᶠ m in atTop, DeepQ Dom (φ m) j R (q m))
    (q₀ : Dom.tree.Preimage)
    (hz : letI := D.curves.points 0 (2 + S.r)
      Tendsto (fun m => (S.L (Dom.ψ₁ (φ m))).point (q m)) atTop (𝓝 (Dom.L_lim.point q₀))) :
    Dom.L_lim.point q₀ = atMark Dom j := by
  letI := D.curves.points 0 (2 + S.r)
  rcases point_cases Dom q₀ with ⟨i, hi⟩ | ⟨j', hj⟩
  · obtain ⟨hp, -, ht⟩ := Dom.punctured_tendsto i q₀ hi φ hφ q hq hz
    let t := (Dom.tree.cylinder i q₀.1 q₀.2).2
    obtain ⟨m, h1, h2, h3, h4⟩ := (hp.and ((hd (|t|+1)).and
      ((ht.eventually (Iio_mem_nhds (show t < |t| + 1 by linarith [le_abs_self t]))).and
      (ht.eventually (Ioi_mem_nhds (show -(|t|+1) < t by linarith [neg_le_abs t])))))).exists
    rcases lt_or_ge i.val j.val with h | h
    · exact (lt_asymm ((h2.1 i h).2 h1.symm) h3).elim
    · exact (lt_asymm ((h2.2 i h).2 h1.symm) h4).elim
  · rw [hj] at hz
    obtain ⟨m, hm, hm'⟩ := ((hd 0).and (deep_at_mark Dom j' hφ q hq hz 0)).exists
    rwa [deep_unique hm hm']

/-- On a sufficiently deep collar all points are simultaneously close to the marked
universal point and the vertex of the Morse path. -/
theorem neck_uniform (dm : Genus0DMData D.curves A) (ML : FloerMorseLimit S Dom)
    (j : Fin (Dom.k+1)) (ε : ℝ) (he : 0 < ε) (W : Set (AN.FloerSimplex n))
    (hw : IsOpen W) (hv : AN.FloerSimplex.vertex (ML.line.vertex j) ∈ W) :
    letI := D.curves.points 0 (2 + S.r)
    ∃ R : ℝ, 0 < R ∧ ∀ᶠ m in atTop,
      ∀ q : (S.rep (ML.seq m)).1.2.tree.Preimage,
        Valid (S.rep (ML.seq m)).1.2.tree q →
        DeepQ Dom (ML.ψ₂ m) j R q →
        dist ((S.L (ML.seq m)).point q) (atMark Dom j) < ε ∧ (obs S (ML.seq m) q).1.2.2 ∈ W := by
  letI := D.curves.points 0 (2 + S.r)
  by_contra h
  push_neg at h
  have hchoose := fun i : ℕ => frequently_atTop.mp
    (not_eventually.mp (h ((i : ℝ) + 1) (by positivity))) i
  simp only [not_forall, not_and] at hchoose
  choose φ hφ q hq hd bad using hchoose
  have ht : Tendsto φ atTop atTop := tendsto_atTop_mono hφ tendsto_id
  obtain ⟨q₀, ψ, hψ, hz⟩ := point_cluster dm Dom (ML.seq_strictMono.tendsto_atTop.comp ht) q
  have hρ := ht.comp hψ.tendsto_atTop
  have heq := identify_deep Dom j (ML.ψ₂_mono.tendsto_atTop.comp hρ)
    (fun m => q (ψ m)) (fun m => hq (ψ m)) (by
      intro R
      filter_upwards [(tendsto_natCast_atTop_atTop.comp hψ.tendsto_atTop).eventually
        (eventually_ge_atTop R)] with m hm
      exact deep_weaken (hd (ψ m)) (by change R ≤ (ψ m : ℝ) at hm; linarith)) q₀ hz
  rw [heq] at hz
  have hl := ML.markPoint_morse_tendsto j (φ ∘ ψ) hρ
    (fun m => q (ψ m)) (fun m => hq (ψ m)) hz
  obtain ⟨m, hm, hm'⟩ := ((Metric.tendsto_nhds.mp hz ε he).and
    (hl.eventually (hw.mem_nhds hv))).exists
  exact bad (ψ m) hm hm'

end ImplicitAtlas.Impl.Full.XP.Completion.HamiltonianFloer.TrajCompactLimitBreaking
end

