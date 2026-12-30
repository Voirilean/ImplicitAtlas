import ImplicitAtlas.Impl.Full.XP.Completion.CurveFamilies.UniformTaylor

/-! Uniform first and second order bounds for an arbitrary family
of truncations, using absolute coefficient majorants. -/
noncomputable section
open Set Metric Filter
open scoped Topology
open ImplicitAtlas.Impl.Full.XP.TerminalAnalysis.RecoveredCurveFamilies.Charts.Smooth.Universality.Cousin
namespace ImplicitAtlas.Impl.Full.XP.Completion.CurveFamilies.Majorant
variable {I P Q : Type} {E F : Type}
  [NormedAddCommGroup E] [NormedSpace ℂ E] [CompleteSpace E]
  [NormedAddCommGroup F] [NormedSpace ℂ F] [CompleteSpace F]

def small (l : Filter I) (δ : I → ℝ) (d : ℕ) (S : Set P) (u : I → P → ℂ → E) : Prop :=
  ∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ i in l, absBound S (u i) (C * (δ i)^d)

variable {l : Filter I} {δ : I → ℝ} {d : ℕ} {S : Set P} {u v : I → P → ℂ → E}

namespace small

omit [CompleteSpace E] in
theorem congr (hu : small l δ d S u) (h : ∀ᶠ i in l, ∀ p ∈ S, ∀ t, u i p t = v i p t) :
    small l δ d S v := by
  obtain ⟨C,hC,hb⟩ := hu
  refine ⟨C,hC,?_⟩
  filter_upwards [hb,h] with i hi he
  obtain ⟨hd,β,hn,hb',hm⟩ := hi
  have e : ∀ p ∈ S, u i p = v i p := fun p hp => funext (he p hp)
  exact ⟨fun p hp => (e p hp) ▸ hd p hp,β,hn,hb',fun p hp => (e p hp) ▸ hm p hp⟩

omit [CompleteSpace E] in
theorem reindex (hu : small l δ d S u) {T : Set Q} (p : Q → P) (hp : MapsTo p T S) :
    small l δ d T (fun i q => u i (p q)) := by
  obtain ⟨C,hC,hb⟩ := hu
  exact ⟨C,hC,hb.mono fun _ h => h.reindex p hp⟩

theorem add (hu : small l δ d S u) (hv : small l δ d S v) :
    small l δ d S (fun i p t => u i p t + v i p t) := by
  obtain ⟨C,hC,hb⟩ := hu
  obtain ⟨C',hC',hb'⟩ := hv
  refine ⟨C+C',add_nonneg hC hC',?_⟩
  filter_upwards [hb,hb'] with i hi hi'
  rw [add_mul]
  exact hi.add hi'

theorem sub (hu : small l δ d S u) (hv : small l δ d S v) :
    small l δ d S (fun i p t => u i p t - v i p t) := by
  obtain ⟨C,hC,hb⟩ := hu
  obtain ⟨C',hC',hb'⟩ := hv
  refine ⟨C+C',add_nonneg hC hC',?_⟩
  filter_upwards [hb,hb'] with i hi hi'
  rw [add_mul]
  exact hi.sub hi'

theorem pair {w : I → P → ℂ → F} (hu : small l δ d S u) (hw : small l δ d S w) :
    small l δ d S (fun i p t => (u i p t,w i p t)) := by
  obtain ⟨C,hC,hb⟩ := hu
  obtain ⟨C',hC',hb'⟩ := hw
  refine ⟨C+C',add_nonneg hC hC',?_⟩
  filter_upwards [hb,hb'] with i hi hi'
  rw [add_mul]
  exact hi.pair hi'

theorem apply {L : P → E →L[ℂ] F} {C : ℝ} (hu : small l δ d S u) (hC : 0 ≤ C)
    (hL : ∀ p ∈ S, ‖L p‖ ≤ C) : small l δ d S (fun i p t => L p (u i p t)) := by
  obtain ⟨B,hB,hb⟩ := hu
  refine ⟨C*B,mul_nonneg hC hB,?_⟩
  filter_upwards [hb] with i hi
  rw [mul_assoc]
  exact hi.apply hC hL

omit [CompleteSpace E] in
theorem lower (hu : small l δ 2 S u) (hδ : Tendsto δ l (𝓝 0))
    (hn : ∀ᶠ i in l, 0 ≤ δ i) : small l δ 1 S u := by
  obtain ⟨C,hC,hb⟩ := hu
  refine ⟨C,hC,?_⟩
  filter_upwards [hb,hn,hδ.eventually (gt_mem_nhds zero_lt_one)] with i hi h₀ h₁
  refine hi.mono (mul_le_mul_of_nonneg_left ?_ hC)
  rw [pow_one,sq]
  exact mul_le_of_le_one_right h₀ (le_of_lt h₁)

theorem second {K : Set E} {f : E → F} {x : P → E}
    (hu : small l δ 1 S u) (hδ : Tendsto δ l (𝓝 0)) (hk : IsCompact K)
    (hx : MapsTo x S K) (hf : AnalyticOnNhd ℂ f K) :
    small l δ 2 S (fun i p t => f (x p + u i p t) - f (x p) - fderiv ℂ f (x p) (u i p t)) := by
  obtain ⟨C,r,hC,hr,he⟩ := quadratic hk hf
  obtain ⟨B,hB,hb⟩ := hu
  have ht : Tendsto (fun i => B * (δ i)^1) l (𝓝 0) := by
    simpa using hδ.const_mul B
  refine ⟨C*B^2,by positivity,?_⟩
  filter_upwards [hb,ht.eventually (gt_mem_nhds hr)] with i hi hi'
  exact (he hx hi (le_of_lt hi')).mono (by exact le_of_eq (by ring))

end small
end ImplicitAtlas.Impl.Full.XP.Completion.CurveFamilies.Majorant
