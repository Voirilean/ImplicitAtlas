import ImplicitAtlas.Impl.Full.XP.Completion.CurveFamilies.Principal

/-! Uniform absolute majorants for the parameter series on an
arbitrary set of points of an overlap. -/
noncomputable section
open Set Metric Filter
open scoped Topology
open ImplicitAtlas.Impl.Full.XP.TerminalAnalysis.RecoveredCurveFamilies.Charts.Smooth.Universality.Cousin
namespace ImplicitAtlas.Impl.Full.XP.Completion.CurveFamilies.Majorant
variable {P Q : Type*} {E F : Type}
  [NormedAddCommGroup E] [NormedSpace ℂ E] [CompleteSpace E]
  [NormedAddCommGroup F] [NormedSpace ℂ F] [CompleteSpace F]

def absBound (S : Set P) (f : P → ℂ → E) (b : ℝ) : Prop :=
  (∀ p ∈ S, DifferentiableOn ℂ (f p) (ball 0 1)) ∧
  ∃ β : ℕ → ℝ, (∀ n, 0 ≤ β n) ∧ (∀ N, ∑ k ∈ Finset.range N, β k ≤ b) ∧ Maj S f β

namespace absBound
variable {S : Set P} {f g : P → ℂ → E} {a b : ℝ}

omit [CompleteSpace E] in
theorem mono (h : absBound S f a) (hab : a ≤ b) : absBound S f b := by
  obtain ⟨hd,β,hβ,hb,hf⟩ := h
  exact ⟨hd,β,hβ,fun N => (hb N).trans hab,hf⟩

omit [CompleteSpace E] in
theorem reindex (h : absBound S f a) {T : Set Q} (p : Q → P) (hp : MapsTo p T S) :
    absBound T (fun q => f (p q)) a := by
  obtain ⟨hd,β,hβ,hb,hf⟩ := h
  exact ⟨fun q hq => hd _ (hp hq),β,hβ,hb,fun q hq => hf _ (hp hq)⟩

theorem norm (h : absBound S f a) {p : P} (hp : p ∈ S) {t : ℂ} (ht : t ∈ ball (0 : ℂ) 1) :
    ‖f p t‖ ≤ a := by
  obtain ⟨hd,β,hβ,hb,hf⟩ := h
  have hs := hasSum_cf (hd p hp) ht
  refine le_of_tendsto hs.tendsto_sum_nat.norm (Eventually.of_forall fun N => ?_)
  refine (norm_sum_le _ _).trans ((Finset.sum_le_sum ?_).trans (hb N))
  intro k _
  rw [norm_smul,norm_pow]
  exact (mul_le_of_le_one_left (norm_nonneg _) (pow_le_one₀ (norm_nonneg _)
    (mem_ball_zero_iff.mp ht).le)).trans ((hf p hp).2 k)

theorem add (h : absBound S f a) (h' : absBound S g b) :
    absBound S (fun p t => f p t + g p t) (a+b) := by
  obtain ⟨hd,β,hn,hb,hf⟩ := h
  obtain ⟨hd',β',hn',hb',hg⟩ := h'
  refine ⟨fun p hp => (hd p hp).add (hd' p hp),fun k => β k + β' k,
    fun k => add_nonneg (hn k) (hn' k),fun N => ?_,hf.add hg⟩
  rw [Finset.sum_add_distrib]
  exact add_le_add (hb N) (hb' N)

theorem sub (h : absBound S f a) (h' : absBound S g b) :
    absBound S (fun p t => f p t - g p t) (a+b) := by
  obtain ⟨hd,β,hn,hb,hf⟩ := h
  obtain ⟨hd',β',hn',hb',hg⟩ := h'
  refine ⟨fun p hp => (hd p hp).sub (hd' p hp),fun k => β k + β' k,
    fun k => add_nonneg (hn k) (hn' k),fun N => ?_,hf.sub hg⟩
  rw [Finset.sum_add_distrib]
  exact add_le_add (hb N) (hb' N)

theorem apply {L : P → E →L[ℂ] F} {C : ℝ} (h : absBound S f a) (hC : 0 ≤ C)
    (hl : ∀ p ∈ S, ‖L p‖ ≤ C) : absBound S (fun p t => L p (f p t)) (C*a) := by
  obtain ⟨hd,β,hn,hb,hf⟩ := h
  refine ⟨fun p hp => (L p).differentiable.comp_differentiableOn (hd p hp),
    fun k => C * β k,fun k => mul_nonneg hC (hn k),fun N => ?_,?_⟩
  · rw [← Finset.mul_sum]
    exact mul_le_mul_of_nonneg_left (hb N) hC
  intro p hp
  refine ⟨((L p).analyticAt _).comp (f := f p) (hf p hp).1,fun k => ?_⟩
  rw [cf_clm (L p) (hf p hp).1]
  exact ((L p).le_opNorm _).trans (mul_le_mul (hl p hp) ((hf p hp).2 k) (norm_nonneg _) hC)

theorem pair {g : P → ℂ → F} (h : absBound S f a) (h' : absBound S g b) :
    absBound S (fun p t => (f p t,g p t)) (a+b) := by
  obtain ⟨hd,β,hn,hb,hf⟩ := h
  obtain ⟨hd',β',hn',hb',hg⟩ := h'
  refine ⟨fun p hp => (hd p hp).prod (hd' p hp),fun k => β k + β' k,
    fun k => add_nonneg (hn k) (hn' k),fun N => ?_,?_⟩
  · rw [Finset.sum_add_distrib]
    exact add_le_add (hb N) (hb' N)
  intro p hp
  have ha : AnalyticAt ℂ (fun t => (f p t,g p t)) 0 := (hf p hp).1.prod (hg p hp).1
  refine ⟨ha,fun k => ?_⟩
  have h1 : cf k (f p) = (cf k (fun t => (f p t,g p t))).1 :=
    cf_clm (ContinuousLinearMap.fst ℂ E F) ha k
  have h2 : cf k (g p) = (cf k (fun t => (f p t,g p t))).2 :=
    cf_clm (ContinuousLinearMap.snd ℂ E F) ha k
  rw [Prod.norm_def,← h1,← h2]
  exact max_le (((hf p hp).2 k).trans (le_add_of_nonneg_right (hn' k)))
    (((hg p hp).2 k).trans (le_add_of_nonneg_left (hn k)))

end absBound
end ImplicitAtlas.Impl.Full.XP.Completion.CurveFamilies.Majorant
