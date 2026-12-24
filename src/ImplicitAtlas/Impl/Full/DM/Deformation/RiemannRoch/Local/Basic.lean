import ImplicitAtlas.Specs.Full.DM.CurveFamilyData
import Mathlib.Analysis.Complex.RemovableSingularity

/-!
# Twisting by one point

For `E = D + [p]` the leading coefficient at `p` fits into an exact sequence
`0 → diffSpace M k D → diffSpace M k E → ℂ`, so the dimension jumps by at most one.
-/

noncomputable section
open scoped Manifold ContDiff Topology
open ImplicitAtlas.Full.DM Filter

namespace ImplicitAtlas.Full.DM.Impl.Deformation.RiemannRoch

section
variable {M : Type} [TopologicalSpace M] [ChartedSpace ℂ M]

/-- The chart factor is `1` at the centre of the chart. -/
theorem chartFactor_center (p : M) : chartFactor M p (chartAt ℂ p p) = 1 := by
  have hp : (chartAt ℂ p).symm (chartAt ℂ p p) = p :=
    (chartAt ℂ p).left_inv (mem_chart_source ℂ p)
  unfold chartFactor
  rw [hp]
  have h : (fun w => chartAt ℂ p ((chartAt ℂ p).symm w)) =ᶠ[𝓝 (chartAt ℂ p p)] id := by
    filter_upwards [(chartAt ℂ p).open_target.mem_nhds (mem_chart_target ℂ p)] with w hw
    exact (chartAt ℂ p).right_inv hw
  rw [h.deriv_eq]
  exact deriv_id _

/-- Near the centre and away from it, the chart inverse misses the centre point. -/
theorem eventually_symm_ne (p : M) :
    ∀ᶠ z in 𝓝[≠] (chartAt ℂ p p), (chartAt ℂ p).symm z ≠ p ∧ z - chartAt ℂ p p ≠ 0 := by
  have ht : ∀ᶠ z in 𝓝[≠] (chartAt ℂ p p), z ∈ (chartAt ℂ p).target :=
    nhdsWithin_le_nhds ((chartAt ℂ p).open_target.mem_nhds (mem_chart_target ℂ p))
  filter_upwards [ht, self_mem_nhdsWithin] with z hz hne
  refine ⟨fun h => hne ?_, sub_ne_zero.mpr hne⟩
  have := congrArg (chartAt ℂ p) h
  rwa [(chartAt ℂ p).right_inv hz] at this

/-- Changing the value at `p` does not affect the germs at other points. -/
theorem hasOrderBound_update_of_ne [T1Space M] [DecidableEq M] {k : ℕ} {D E : M → ℤ} {q : M → ℂ}
    {p x : M} (hx : x ≠ p) (hDE : E x = D x) (c : ℂ) (h : HasOrderBound M k D q x) :
    HasOrderBound M k E (Function.update q p c) x := by
  obtain ⟨g, hg, hq⟩ := h
  refine ⟨g, hg, ?_⟩
  have hcont : ContinuousAt (chartAt ℂ x).symm (chartAt ℂ x x) :=
    (chartAt ℂ x).continuousAt_symm (mem_chart_target ℂ x)
  have hne : ∀ᶠ z in 𝓝 (chartAt ℂ x x), (chartAt ℂ x).symm z ≠ p := by
    refine hcont.eventually_ne ?_
    rw [(chartAt ℂ x).left_inv (mem_chart_source ℂ x)]
    exact hx
  filter_upwards [hq, hne] with z hz hz'
  rw [Function.update_of_ne hz', hz, hDE]

/-- Uniqueness of the leading coefficient. -/
theorem leading_unique {z0 : ℂ} {m : ℤ} {f g1 g2 : ℂ → ℂ} (h1 : AnalyticAt ℂ g1 z0)
    (h2 : AnalyticAt ℂ g2 z0) (hz : ∀ᶠ z in 𝓝[≠] z0, z - z0 ≠ 0)
    (e1 : ∀ᶠ z in 𝓝[≠] z0, f z = (z - z0) ^ m * g1 z)
    (e2 : ∀ᶠ z in 𝓝[≠] z0, f z = (z - z0) ^ m * g2 z) : g1 z0 = g2 z0 := by
  have h : g1 =ᶠ[𝓝[≠] z0] g2 := by
    filter_upwards [hz, e1, e2] with z hz a b
    exact mul_left_cancel₀ (zpow_ne_zero m hz) (a.symm.trans b)
  exact tendsto_nhds_unique_of_eventuallyEq (h1.continuousAt.tendsto.mono_left nhdsWithin_le_nhds)
    (h2.continuousAt.tendsto.mono_left nhdsWithin_le_nhds) h

/-- An analytic function vanishing at `z0` is divisible by `z - z0`. -/
theorem analyticAt_factor {z0 : ℂ} {g : ℂ → ℂ} (hg : AnalyticAt ℂ g z0) (h0 : g z0 = 0) :
    ∃ g1 : ℂ → ℂ, AnalyticAt ℂ g1 z0 ∧ ∀ z, g z = (z - z0) * g1 z := by
  obtain ⟨r, hr, hball⟩ := hg.exists_ball_analyticOnNhd
  have hd : DifferentiableOn ℂ (dslope g z0) (Metric.ball z0 r) :=
    (Complex.differentiableOn_dslope (Metric.ball_mem_nhds z0 hr)).mpr hball.differentiableOn
  refine ⟨dslope g z0, hd.analyticAt (Metric.ball_mem_nhds z0 hr), fun z => ?_⟩
  have h := sub_smul_dslope g z0 z
  rw [smul_eq_mul, h0, sub_zero] at h
  exact h.symm

end

/-- **Twisting by one point.** For `E = D + [p]` the two spaces are simultaneously finite
dimensional, and the dimension grows by one exactly when some element of the larger space has a
nonzero leading coefficient at `p`. -/
theorem diffSpace_step (M : Type) [TopologicalSpace M] [T2Space M] [ChartedSpace ℂ M]
    [IsManifold 𝓘(ℂ, ℂ) ω M] (k : ℕ) (D E : M → ℤ) (p : M) (hp : E p = D p + 1)
    (hne : ∀ x, x ≠ p → E x = D x) :
    (FiniteDimensional ℂ (diffSpace M k D) ↔ FiniteDimensional ℂ (diffSpace M k E)) ∧
    (FiniteDimensional ℂ (diffSpace M k D) →
      ((∃ q ∈ diffSpace M k E, ¬ ∃ h : ℂ → ℂ, AnalyticAt ℂ h (chartAt ℂ p p) ∧
          ∀ᶠ z in 𝓝[≠] (chartAt ℂ p p),
            q ((chartAt ℂ p).symm z) * chartFactor M p z ^ k =
              (z - chartAt ℂ p p) ^ (-D p) * h z) →
        Module.finrank ℂ (diffSpace M k E) = Module.finrank ℂ (diffSpace M k D) + 1) ∧
      ((¬ ∃ q ∈ diffSpace M k E, ¬ ∃ h : ℂ → ℂ, AnalyticAt ℂ h (chartAt ℂ p p) ∧
          ∀ᶠ z in 𝓝[≠] (chartAt ℂ p p),
            q ((chartAt ℂ p).symm z) * chartFactor M p z ^ k =
              (z - chartAt ℂ p p) ^ (-D p) * h z) →
        Module.finrank ℂ (diffSpace M k E) = Module.finrank ℂ (diffSpace M k D))) := by
  classical
  set z0 := chartAt ℂ p p with hz0
  set e := chartAt ℂ p with he
  have hpz : e.symm z0 = p := e.left_inv (mem_chart_source ℂ p)
  have hcf : chartFactor M p z0 = 1 := chartFactor_center p
  have hpn : ∀ᶠ z in 𝓝[≠] z0, e.symm z ≠ p ∧ z - z0 ≠ 0 := eventually_symm_ne p
  have hsplit : ∀ (z : ℂ), z - z0 ≠ 0 → ∀ c : ℂ,
      (z - z0) ^ (-E p) * ((z - z0) * c) = (z - z0) ^ (-D p) * c := by
    intro z hz c
    have hexp : -D p = -E p + 1 := by rw [hp]; ring
    rw [hexp, zpow_add_one₀ hz]; ring
  -- the leading coefficient
  have hex : ∀ q : diffSpace M k E, ∃ h : ℂ → ℂ, AnalyticAt ℂ h z0 ∧
      ∀ᶠ z in 𝓝 z0, q.1 (e.symm z) * chartFactor M p z ^ k = (z - z0) ^ (-E p) * h z :=
    fun q => q.2 p
  choose H hHa hHe using hex
  have huniq : ∀ (q : diffSpace M k E) (g : ℂ → ℂ), AnalyticAt ℂ g z0 →
      (∀ᶠ z in 𝓝[≠] z0, q.1 (e.symm z) * chartFactor M p z ^ k = (z - z0) ^ (-E p) * g z) →
      H q z0 = g z0 := fun q g hg hq =>
    leading_unique (f := fun z => q.1 (e.symm z) * chartFactor M p z ^ k) (hHa q) hg
      (hpn.mono fun z hz => hz.2) ((hHe q).filter_mono nhdsWithin_le_nhds) hq
  let lc : diffSpace M k E →ₗ[ℂ] ℂ :=
    { toFun := fun q => H q z0
      map_add' := fun a b => by
        refine huniq (a + b) (fun z => H a z + H b z) ((hHa a).add (hHa b)) ?_
        filter_upwards [(hHe a).filter_mono nhdsWithin_le_nhds,
          (hHe b).filter_mono nhdsWithin_le_nhds] with z x y
        rw [Submodule.coe_add, Pi.add_apply, add_mul, x, y, mul_add]
      map_smul' := fun c a => by
        refine huniq (c • a) (fun z => c * H a z) (analyticAt_const.mul (hHa a)) ?_
        filter_upwards [(hHe a).filter_mono nhdsWithin_le_nhds] with z x
        rw [Submodule.coe_smul, Pi.smul_apply, smul_eq_mul, mul_assoc, x]
        ring }
  -- the inclusion, with the value at `p` renormalized
  have hmemE : ∀ q ∈ diffSpace M k D, Function.update q p 0 ∈ diffSpace M k E := by
    intro q hq x
    by_cases hx : x = p
    · subst hx
      obtain ⟨g, hg, hqg⟩ := hq x
      refine ⟨fun z => (z - z0) * g z, (analyticAt_id.sub analyticAt_const).mul hg, ?_⟩
      have hall : ∀ᶠ z in 𝓝 z0, z ≠ z0 →
          Function.update q x 0 (e.symm z) * chartFactor M x z ^ k =
            (z - z0) ^ (-E x) * ((z - z0) * g z) := by
        have h1 := eventually_nhdsWithin_iff.mp hpn
        filter_upwards [h1, hqg] with z a b hz
        rw [Function.update_of_ne (a hz).1, hsplit z (a hz).2]
        exact b
      filter_upwards [hall] with z hz
      by_cases hzz : z = z0
      · subst hzz
        rw [← hz0, ← he, hpz]
        simp
      · exact hz hzz
    · exact hasOrderBound_update_of_ne hx (hne x hx) 0 (hq x)
  let ι : diffSpace M k D →ₗ[ℂ] diffSpace M k E :=
    { toFun := fun q => ⟨Function.update q.1 p 0, hmemE q.1 q.2⟩
      map_add' := fun a b => by
        apply Subtype.ext
        funext x
        by_cases hx : x = p
        · subst hx; simp
        · simp [Function.update_of_ne hx]
      map_smul' := fun c a => by
        apply Subtype.ext
        funext x
        by_cases hx : x = p
        · subst hx; simp
        · simp [Function.update_of_ne hx] }
  have hinj : Function.Injective ι := by
    rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
    intro q hq
    have hu : Function.update q.1 p 0 = 0 := congrArg Subtype.val hq
    have hoff : ∀ x, x ≠ p → q.1 x = 0 := fun x hx => by
      have := congrFun hu x
      rwa [Function.update_of_ne hx] at this
    apply Subtype.ext
    funext x
    by_cases hx : x = p
    swap
    · exact hoff x hx
    subst hx
    obtain ⟨g, hg, hqg⟩ := q.2 x
    have h0 : g z0 = 0 := by
      refine (leading_unique (f := fun _ => (0 : ℂ)) (m := -D x) (g2 := fun _ => 0) hg
        analyticAt_const (hpn.mono fun z hz => hz.2) ?_ (by simp))
      filter_upwards [hpn, hqg.filter_mono nhdsWithin_le_nhds] with z a b
      rw [← b, hoff _ a.1, zero_mul]
    have := hqg.self_of_nhds
    rw [← hz0, ← he, hpz, hcf, one_pow, mul_one, h0, mul_zero] at this
    exact this
  -- the range of the inclusion is the kernel of the leading coefficient
  have hiff : ∀ q : diffSpace M k E, (∃ h : ℂ → ℂ, AnalyticAt ℂ h z0 ∧
      ∀ᶠ z in 𝓝[≠] z0, q.1 (e.symm z) * chartFactor M p z ^ k = (z - z0) ^ (-D p) * h z) ↔
      lc q = 0 := by
    intro q
    constructor
    · rintro ⟨g, hg, hqg⟩
      have h := huniq q (fun z => (z - z0) * g z) ((analyticAt_id.sub analyticAt_const).mul hg) (by
        filter_upwards [hpn, hqg] with z a b
        rw [hsplit z a.2]; exact b)
      change H q z0 = 0
      rw [h]
      simp
    · intro hq
      obtain ⟨g, hg, hfac⟩ := analyticAt_factor (hHa q) hq
      refine ⟨g, hg, ?_⟩
      filter_upwards [hpn, (hHe q).filter_mono nhdsWithin_le_nhds] with z a b
      rw [b, hfac z, hsplit z a.2]
  have hrange : LinearMap.range ι = LinearMap.ker lc := by
    apply le_antisymm
    · rintro _ ⟨r, rfl⟩
      rw [LinearMap.mem_ker, ← hiff]
      obtain ⟨g, hg, hrg⟩ := r.2 p
      refine ⟨g, hg, ?_⟩
      filter_upwards [hpn, hrg.filter_mono nhdsWithin_le_nhds] with z a b
      change Function.update r.1 p 0 (e.symm z) * chartFactor M p z ^ k = _
      rw [Function.update_of_ne a.1]; exact b
    · intro q hq
      rw [LinearMap.mem_ker] at hq
      obtain ⟨g, hg, hfac⟩ := analyticAt_factor (hHa q) hq
      set v : ℂ := (0 : ℂ) ^ (-D p) * g z0 with hv
      have hq0 : q.1 p = 0 := by
        have := (hHe q).self_of_nhds
        have h0 : H q z0 = 0 := hq
        rwa [hpz, hcf, one_pow, mul_one, h0, mul_zero] at this
      have hmemD : Function.update q.1 p v ∈ diffSpace M k D := by
        intro x
        by_cases hx : x = p
        · subst hx
          refine ⟨g, hg, ?_⟩
          have hall : ∀ᶠ z in 𝓝 z0, z ≠ z0 →
              Function.update q.1 x v (e.symm z) * chartFactor M x z ^ k =
                (z - z0) ^ (-D x) * g z := by
            have h1 := eventually_nhdsWithin_iff.mp hpn
            filter_upwards [h1, hHe q] with z a b hz
            rw [Function.update_of_ne (a hz).1, b, hfac z, hsplit z (a hz).2]
          filter_upwards [hall] with z hz
          by_cases hzz : z = z0
          · subst hzz
            rw [← hz0, ← he, hpz, hcf, one_pow, mul_one, Function.update_self, sub_self]
          · exact hz hzz
        · exact hasOrderBound_update_of_ne hx (hne x hx).symm v (q.2 x)
      refine ⟨⟨_, hmemD⟩, ?_⟩
      apply Subtype.ext
      change Function.update (Function.update q.1 p v) p 0 = q.1
      rw [Function.update_idem, ← hq0, Function.update_eq_self]
  have eD : diffSpace M k D ≃ₗ[ℂ] LinearMap.ker lc :=
    (LinearEquiv.ofInjective ι hinj).trans (LinearEquiv.ofEq _ _ hrange)
  have hfin : FiniteDimensional ℂ (diffSpace M k D) → FiniteDimensional ℂ (diffSpace M k E) := by
    intro _
    have h1 : Module.Finite ℂ (LinearMap.ker lc) := Module.Finite.equiv eD
    refine ⟨Submodule.fg_of_fg_map_of_fg_inf_ker lc (IsNoetherian.noetherian _) ?_⟩
    rw [top_inf_eq]
    exact Module.Finite.iff_fg.1 h1
  refine ⟨⟨hfin, fun _ => FiniteDimensional.of_injective ι hinj⟩, fun hD => ?_⟩
  have := hfin hD
  have hrank := lc.finrank_range_add_finrank_ker
  rw [← eD.finrank_eq] at hrank
  constructor
  · rintro ⟨q, hqm, hq⟩
    have hq' : lc ⟨q, hqm⟩ ≠ 0 := fun h => hq ((hiff ⟨q, hqm⟩).mpr h)
    have htop : LinearMap.range lc = ⊤ := by
      rw [eq_top_iff]
      intro c _
      refine ⟨(c / lc ⟨q, hqm⟩) • ⟨q, hqm⟩, ?_⟩
      rw [map_smul, smul_eq_mul, div_mul_cancel₀ c hq']
    rw [htop, finrank_top, Module.finrank_self] at hrank
    omega
  · intro hno
    have hzero : lc = 0 := by
      ext q
      by_contra h
      exact hno ⟨q.1, q.2, fun hh => h ((hiff q).mp hh)⟩
    have hr : Module.finrank ℂ (LinearMap.range lc) = 0 := by
      rw [hzero, LinearMap.range_zero, finrank_bot]
    omega

end ImplicitAtlas.Full.DM.Impl.Deformation.RiemannRoch
