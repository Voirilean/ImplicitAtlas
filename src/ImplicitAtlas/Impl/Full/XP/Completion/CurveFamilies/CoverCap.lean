import ImplicitAtlas.Impl.Full.XP.Completion.CurveFamilies.CoverEnd

noncomputable section
open scoped Topology Real
open Set Filter TopologicalSpace
namespace ImplicitAtlas.Impl.Full.XP.Completion.CurveFamilies.Covers

open Metric

variable {M X : Type*} [TopologicalSpace M] [TopologicalSpace X]
  [T2Space M] [T2Space X] [CompactSpace M]
  {p : M → X} {q : ℂ → X} {u : ℂ → M} {b : ℝ} {e : ℕ}

def cap (e : ℕ) (b : ℝ) := (fun z : ℂ => z ^ e) ⁻¹' ball 0 b

theorem cap_open : IsOpen (cap e b) := isOpen_ball.preimage (continuous_id.pow e)

theorem cap_zero (he : 0 < e) (hb : 0 < b) : (0 : ℂ) ∈ cap e b := by
  simp only [cap,mem_preimage,zero_pow he.ne']
  exact mem_ball_self hb

theorem cap_punctured {z : ℂ} :
    z ∈ rootDomain e (ringDomain 0 b) ↔ z ∈ cap e b ∧ z ≠ 0 := by
  exact ⟨fun h => ⟨mem_ball_zero_iff.mpr h.2.2,h.1⟩,
    fun h => ⟨h.2,norm_pos_iff.mpr (pow_ne_zero e h.2),mem_ball_zero_iff.mp h.1⟩⟩

theorem cap_extension (he : 0 < e) (hb : 0 < b)
    (hp : Continuous p) (hf : (p ⁻¹' {q 0}).Finite)
    (hc : ContinuousAt q 0) (hi : InjOn q (ball 0 b))
    (hu : ContinuousOn u (rootDomain e (ringDomain 0 b)))
    (hj : InjOn u (rootDomain e (ringDomain 0 b)))
    (hm : ∀ z ∈ rootDomain e (ringDomain 0 b), p (u z) = q (z ^ e)) :
    ∃ v : ℂ → M, EqOn v u (rootDomain e (ringDomain 0 b)) ∧
      ContinuousOn v (cap e b) ∧ InjOn v (cap e b) ∧
      ∀ z ∈ cap e b, p (v z) = q (z ^ e) := by
  have h0 := cap_zero he hb
  have hD : rootDomain e (ringDomain 0 b) ∈ 𝓝[≠] (0 : ℂ) := by
    filter_upwards [self_mem_nhdsWithin,nhdsWithin_le_nhds (cap_open.mem_nhds h0)] with z hz hz'
    exact cap_punctured.mpr ⟨hz',hz⟩
  have henv : ∀ᶠ z in 𝓝[≠] (0 : ℂ), ContinuousAt u z := by
    filter_upwards [hD] with z hz
    exact hu.continuousAt ((rootDomain_open (ringDomain_open _ _)).mem_nhds hz)
  have ht : Tendsto (p ∘ u) (𝓝[≠] (0 : ℂ)) (𝓝 (q 0)) := by
    have hpow : Tendsto (fun z : ℂ => z ^ e) (𝓝[≠] 0) (𝓝 0) := by
      have h := ((continuous_id (X := ℂ)).pow e).tendsto 0
      simpa [zero_pow he.ne'] using h.mono_left (nhdsWithin_le_nhds (s := ({0}ᶜ : Set ℂ)))
    apply (hc.tendsto.comp hpow).congr'
    filter_upwards [hD] with z hz
    exact (hm z hz).symm
  obtain ⟨x,hx,hx'⟩ := end_limit hp hf ht henv
  let v : ℂ → M := fun z => if z = 0 then x else u z
  have hv : EqOn v u (rootDomain e (ringDomain 0 b)) := fun z hz => if_neg hz.1
  have hproj : ∀ z ∈ cap e b, p (v z) = q (z ^ e) := by
    intro z hz
    by_cases h : z = 0
    · subst z
      simp [v,zero_pow he.ne',hx]
    have h' := cap_punctured.mpr ⟨hz,h⟩
    rw [hv h',hm z h']
  refine ⟨v,hv,?_,?_,hproj⟩
  · intro z hz
    apply ContinuousAt.continuousWithinAt
    by_cases h : z = 0
    · subst z
      intro V hV
      have hV' : V ∈ 𝓝 x := by simpa [v] using hV
      have hm := eventually_nhdsWithin_iff.mp (show ∀ᶠ w in 𝓝[≠] (0 : ℂ), u w ∈ V from hx' hV')
      change v ⁻¹' V ∈ 𝓝 (0 : ℂ)
      filter_upwards [hm] with w hw
      by_cases hw' : w = 0
      · subst w
        exact (show v 0 ∈ V from mem_of_mem_nhds hV)
      exact (show v w ∈ V by simpa [v,hw'] using hw hw')
    have h' := cap_punctured.mpr ⟨hz,h⟩
    have hnh := (rootDomain_open (ringDomain_open _ _)).mem_nhds h'
    exact (hu.continuousAt hnh).congr (by filter_upwards [hnh] with w hw;exact (hv hw).symm)
  intro z hz w hw h
  have heq := hi (show z^e ∈ ball 0 b from hz) (show w^e ∈ ball 0 b from hw)
    ((hproj z hz).symm.trans ((congrArg p h).trans (hproj w hw)))
  by_cases h0z : z = 0
  · subst z
    rw [zero_pow he.ne'] at heq
    exact (Classical.byContradiction fun hne => pow_ne_zero e hne heq.symm : w = 0).symm
  have h0w : w ≠ 0 := by
    intro hw'
    rw [hw',zero_pow he.ne'] at heq
    exact pow_ne_zero e h0z heq
  have hz' := cap_punctured.mpr ⟨hz,h0z⟩
  have hw' := cap_punctured.mpr ⟨hw,h0w⟩
  exact hj hz' hw' ((hv hz').symm.trans (h.trans (hv hw')))

end ImplicitAtlas.Impl.Full.XP.Completion.CurveFamilies.Covers
