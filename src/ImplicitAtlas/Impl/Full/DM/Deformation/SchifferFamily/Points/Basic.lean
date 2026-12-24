import ImplicitAtlas.Impl.Full.DM.Deformation.RiemannRoch.Basic

/-!
# Schiffer points

ACG II, Ch. XI §2.  For a compact connected Riemann surface `M` of genus `g` and a finite set `S`
with `2g + |S| ≥ 3` there are `m = 3g - 3 + |S|` points off `S` whose polar parts are linearly
independent in `H¹(T(-S))`: a meromorphic vector field with at most simple poles at these points,
regular elsewhere and vanishing on `S`, has zero polar parts.

Everything is deduced from Riemann–Roch.  A nonzero meromorphic `1`-form `ω` exists, and
multiplication by a nonzero meromorphic differential identifies the spaces `diffSpace`.  Hence
`deg (ω) = 2g - 2`, spaces of functions for divisors of negative degree vanish, and the quadratic
differentials with simple poles on `S` form a space of dimension `m`.  The points are chosen so that
the evaluations at them form a basis of its dual.
-/

noncomputable section
open scoped Manifold ContDiff Topology
open ImplicitAtlas.Full ImplicitAtlas.Full.DM Filter

namespace ImplicitAtlas.Full.DM.Impl.Deformation

open RiemannRoch

namespace SchifferPoints

variable {M : Type} [TopologicalSpace M] [T2Space M] [ChartedSpace ℂ M]
  [IsManifold 𝓘(ℂ, ℂ) ω M]

/-- Coefficient of a `k`-differential in the chart at `p`. -/
def coeff (k : ℤ) (f : M → ℂ) (p : M) (z : ℂ) : ℂ :=
  f ((chartAt ℂ p).symm z) * chartFactor M p z ^ k

omit [T2Space M] [IsManifold 𝓘(ℂ, ℂ) ω M] in
theorem coeff_cen (k : ℤ) (f : M → ℂ) (p : M) : coeff k f p (chartAt ℂ p p) = f p := by
  unfold coeff
  rw [chartFactor_center, one_zpow, mul_one, (chartAt ℂ p).left_inv (mem_chart_source ℂ p)]

omit [T2Space M] in
theorem factor_trans {p j : M} {z : ℂ} (hz : z ∈ chartDom p j) :
    chartFactor M p z = chartFactor M j (chartTrans p j z) * deriv (chartTrans p j) z := by
  have h := formCoeff_trans hz (fun _ : M => (1 : ℂ))
  simpa [formCoeff] using h

omit [T2Space M] in
theorem factor_ne {p : M} {z : ℂ} (hz : z ∈ (chartAt ℂ p).target) : chartFactor M p z ≠ 0 := by
  obtain ⟨u, hu⟩ : ∃ u, (chartAt ℂ p).symm z = u := ⟨_, rfl⟩
  have hzu : z ∈ chartDom p u := ⟨hz, by rw [Set.mem_preimage, hu]; exact mem_chart_source ℂ u⟩
  have hτ : chartTrans p u z = chartAt ℂ u u := by rw [chartTrans, hu]
  rw [factor_trans hzu, hτ, chartFactor_center, one_mul]
  have huz : chartTrans p u z ∈ chartDom u p := by
    rw [hτ]
    refine ⟨mem_chart_target ℂ u, ?_⟩
    show (chartAt ℂ u).symm (chartAt ℂ u u) ∈ (chartAt ℂ p).source
    rw [(chartAt ℂ u).left_inv (mem_chart_source ℂ u), ← hu]
    exact (chartAt ℂ p).map_target hz
  have hid : chartTrans u p ∘ chartTrans p u =ᶠ[𝓝 z] id := by
    filter_upwards [(isOpen_chartDom p u).mem_nhds hzu] with w hw
    show chartAt ℂ p ((chartAt ℂ u).symm (chartAt ℂ u ((chartAt ℂ p).symm w))) = w
    rw [(chartAt ℂ u).left_inv hw.2, (chartAt ℂ p).right_inv hw.1]
  have h1 := hid.deriv_eq
  rw [deriv_id, deriv_comp z (differentiableAt_chartTrans huz)
    (differentiableAt_chartTrans hzu)] at h1
  intro h0
  rw [h0, mul_zero] at h1
  exact zero_ne_one h1

omit [T2Space M] [IsManifold 𝓘(ℂ, ℂ) ω M] in
theorem target_punct (p : M) :
    ∀ᶠ z in 𝓝[≠] (chartAt ℂ p p), z ∈ (chartAt ℂ p).target :=
  nhdsWithin_le_nhds ((chartAt ℂ p).open_target.mem_nhds (mem_chart_target ℂ p))

omit [T2Space M] [IsManifold 𝓘(ℂ, ℂ) ω M] in
theorem source_punct (p : M) : ∀ᶠ y in 𝓝[≠] p, y ∈ (chartAt ℂ p).source :=
  nhdsWithin_le_nhds ((chartAt ℂ p).open_source.mem_nhds (mem_chart_source ℂ p))

omit [T2Space M] [IsManifold 𝓘(ℂ, ℂ) ω M] in
theorem tendsto_symm_punct (p : M) :
    Tendsto (chartAt ℂ p).symm (𝓝[≠] (chartAt ℂ p p)) (𝓝[≠] p) := by
  refine tendsto_nhdsWithin_iff.mpr ⟨?_, ?_⟩
  · have h : ContinuousAt (chartAt ℂ p).symm (chartAt ℂ p p) :=
      (chartAt ℂ p).continuousAt_symm (mem_chart_target ℂ p)
    have e := (chartAt ℂ p).left_inv (mem_chart_source ℂ p)
    rw [ContinuousAt, e] at h
    exact h.mono_left nhdsWithin_le_nhds
  · filter_upwards [eventually_symm_ne p] with z hz
    exact hz.1

omit [T2Space M] [IsManifold 𝓘(ℂ, ℂ) ω M] in
theorem tendsto_chart_punct (p : M) :
    Tendsto (chartAt ℂ p) (𝓝[≠] p) (𝓝[≠] (chartAt ℂ p p)) := by
  refine tendsto_nhdsWithin_iff.mpr ⟨?_, ?_⟩
  · exact ((chartAt ℂ p).continuousAt (mem_chart_source ℂ p)).mono_left nhdsWithin_le_nhds
  · filter_upwards [source_punct p, self_mem_nhdsWithin] with y hy hne
    exact fun h => hne ((chartAt ℂ p).injOn hy (mem_chart_source ℂ p) h)

omit [T2Space M] [IsManifold 𝓘(ℂ, ℂ) ω M] in
theorem punct_neBot (p : M) : (𝓝[≠] p).NeBot := (tendsto_symm_punct p).neBot

omit [T2Space M] [IsManifold 𝓘(ℂ, ℂ) ω M] in
theorem of_chart_punct {p : M} {P : M → Prop}
    (h : ∀ᶠ z in 𝓝[≠] (chartAt ℂ p p), P ((chartAt ℂ p).symm z)) : ∀ᶠ y in 𝓝[≠] p, P y := by
  filter_upwards [(tendsto_chart_punct p).eventually h, source_punct p] with y hy hys
  rwa [(chartAt ℂ p).left_inv hys] at hy

omit [ChartedSpace ℂ M] [IsManifold 𝓘(ℂ, ℂ) ω M] in
theorem punct_notMem (T : Finset M) (p : M) : ∀ᶠ y in 𝓝[≠] p, y ∉ T := by
  classical
  have : ∀ᶠ y in 𝓝[≠] p, y ∈ ((T.erase p : Set M))ᶜ :=
    nhdsWithin_le_nhds ((T.erase p).finite_toSet.isClosed.isOpen_compl.mem_nhds (by simp))
  filter_upwards [this, self_mem_nhdsWithin] with y hy hne h
  exact hy (Finset.mem_coe.mpr (Finset.mem_erase.mpr ⟨hne, h⟩))

theorem analyticAt_zpow' {f : ℂ → ℂ} {z : ℂ} (hf : AnalyticAt ℂ f z) (h0 : f z ≠ 0) (n : ℤ) :
    AnalyticAt ℂ (fun w => f w ^ n) z := by
  cases n with
  | ofNat m => simpa using hf.pow m
  | negSucc m =>
    simp only [zpow_negSucc]
    exact (hf.pow (m + 1)).inv (pow_ne_zero _ h0)

/-- If the coefficient at `p` is analytic on a punctured neighbourhood, then at every nearby point
the coefficient in the preferred chart is analytic at the centre. -/
theorem nearby (k : ℤ) (f : M → ℂ) (p : M) {G : ℂ → ℂ}
    (hG : ∀ᶠ z in 𝓝[≠] (chartAt ℂ p p), AnalyticAt ℂ G z ∧ coeff k f p z = G z) :
    ∀ᶠ y in 𝓝[≠] p, ∃ H : ℂ → ℂ, AnalyticAt ℂ H (chartAt ℂ y y) ∧
      coeff k f y =ᶠ[𝓝 (chartAt ℂ y y)] H := by
  obtain ⟨U, hUo, hcU, hU⟩ := mem_nhdsWithin.mp hG
  have hV : IsOpen (U \ {chartAt ℂ p p}) := hUo.sdiff isClosed_singleton
  have h1 : ∀ᶠ z in 𝓝[≠] (chartAt ℂ p p), z ∈ U \ {chartAt ℂ p p} := by
    filter_upwards [nhdsWithin_le_nhds (hUo.mem_nhds hcU), self_mem_nhdsWithin] with z a b
    exact ⟨a, b⟩
  filter_upwards [(tendsto_chart_punct p).eventually h1, source_punct p] with y hy hys
  have hyd : chartAt ℂ y y ∈ chartDom y p := ⟨mem_chart_target ℂ y, by
    rw [Set.mem_preimage, (chartAt ℂ y).left_inv (mem_chart_source ℂ y)]
    exact hys⟩
  have hτ : chartTrans y p (chartAt ℂ y y) = chartAt ℂ p y := by
    rw [chartTrans, (chartAt ℂ y).left_inv (mem_chart_source ℂ y)]
  have hmem : chartTrans y p (chartAt ℂ y y) ∈ U \ {chartAt ℂ p p} := by
    rw [hτ]
    exact hy
  have hd : deriv (chartTrans y p) (chartAt ℂ y y) ≠ 0 := by
    intro h0
    have := factor_trans hyd
    rw [chartFactor_center, h0, mul_zero] at this
    exact one_ne_zero this
  refine ⟨fun w => G (chartTrans y p w) * deriv (chartTrans y p) w ^ k, ?_, ?_⟩
  · have hGa : AnalyticAt ℂ G (chartTrans y p (chartAt ℂ y y)) := (hU ⟨hmem.1, hmem.2⟩).1
    exact (hGa.comp (analyticAt_chartTrans hyd)).mul
      (analyticAt_zpow' (analyticAt_deriv_chartTrans hyd) hd _)
  · filter_upwards [(isOpen_chartDom y p).mem_nhds hyd,
      (analyticAt_chartTrans hyd).continuousAt.tendsto.eventually (hV.mem_nhds hmem)] with w hw hwV
    have e1 : (chartAt ℂ p).symm (chartTrans y p w) = (chartAt ℂ y).symm w :=
      (chartAt ℂ p).left_inv hw.2
    show f ((chartAt ℂ y).symm w) * chartFactor M y w ^ k =
      G (chartTrans y p w) * deriv (chartTrans y p) w ^ k
    rw [← (hU ⟨hwV.1, hwV.2⟩).2]
    unfold coeff
    rw [e1, factor_trans hw, mul_zpow, mul_assoc]

/-- `ord_p f ≥ -D p` on punctured neighbourhoods (the values at single points are ignored). -/
def Mer (k : ℤ) (D : M → ℤ) (f : M → ℂ) : Prop :=
  ∀ p, ∃ h : ℂ → ℂ, AnalyticAt ℂ h (chartAt ℂ p p) ∧
    ∀ᶠ z in 𝓝[≠] (chartAt ℂ p p), coeff k f p z = (z - chartAt ℂ p p) ^ (-D p) * h z

omit [T2Space M] [IsManifold 𝓘(ℂ, ℂ) ω M] in
theorem mem_iff {k : ℕ} {D : M → ℤ} {q : M → ℂ} :
    q ∈ diffSpace M k D ↔ ∀ p, ∃ h : ℂ → ℂ, AnalyticAt ℂ h (chartAt ℂ p p) ∧
      ∀ᶠ z in 𝓝 (chartAt ℂ p p), coeff k q p z = (z - chartAt ℂ p p) ^ (-D p) * h z := by
  simp only [coeff, zpow_natCast]
  exact Iff.rfl

omit [T2Space M] [IsManifold 𝓘(ℂ, ℂ) ω M] in
theorem mer_of_mem {k : ℕ} {D : M → ℤ} {q : M → ℂ} (hq : q ∈ diffSpace M k D) :
    Mer (k : ℤ) D q := fun p => by
  obtain ⟨h, hh, e⟩ := mem_iff.mp hq p
  exact ⟨h, hh, nhdsWithin_le_nhds e⟩

omit [T2Space M] [IsManifold 𝓘(ℂ, ℂ) ω M] in
theorem mer_mono {k : ℤ} {D E : M → ℤ} {f : M → ℂ} (hf : Mer k D f) (hDE : ∀ x, D x ≤ E x) :
    Mer k E f := fun p => by
  obtain ⟨h, hh, e⟩ := hf p
  obtain ⟨d, hd⟩ : ∃ d : ℕ, E p = D p + d := ⟨(E p - D p).toNat, by have := hDE p; omega⟩
  refine ⟨fun z => (z - chartAt ℂ p p) ^ d * h z,
    ((analyticAt_id.sub analyticAt_const).pow d).mul hh, ?_⟩
  filter_upwards [e, eventually_symm_ne p] with z a b
  rw [a, ← mul_assoc, ← zpow_natCast, ← zpow_add₀ b.2,
    show -E p + (d : ℤ) = -D p by omega]

omit [T2Space M] [IsManifold 𝓘(ℂ, ℂ) ω M] in
theorem mer_analytic {k : ℤ} {D : M → ℤ} {f : M → ℂ} (hf : Mer k D f) (p : M) :
    ∃ G : ℂ → ℂ, ∀ᶠ z in 𝓝[≠] (chartAt ℂ p p), AnalyticAt ℂ G z ∧ coeff k f p z = G z := by
  obtain ⟨h, hh, e⟩ := hf p
  refine ⟨fun z => (z - chartAt ℂ p p) ^ (-D p) * h z, ?_⟩
  filter_upwards [nhdsWithin_le_nhds hh.eventually_analyticAt, e, self_mem_nhdsWithin]
    with z ha he hne
  have hl : AnalyticAt ℂ (fun w => w - chartAt ℂ p p) z := analyticAt_id.sub analyticAt_const
  exact ⟨(analyticAt_zpow' hl (sub_ne_zero.mpr hne) _).mul ha, he⟩

/-- A meromorphic germ family is represented by an element of `diffSpace`. -/
theorem normalize (k : ℕ) (D : M →₀ ℤ) (f : M → ℂ) (hf : Mer (k : ℤ) D f) :
    ∃ q ∈ diffSpace M k D, ∀ p, ∀ᶠ y in 𝓝[≠] p, q y = f y := by
  classical
  obtain ⟨q, hq⟩ : ∃ q : M → ℂ, ∀ y, q y =
      if D y = 0 then limUnder (𝓝[≠] (chartAt ℂ y y)) (coeff k f y) else 0 :=
    ⟨_, fun _ => rfl⟩
  have near : ∀ p, ∀ᶠ y in 𝓝[≠] p, q y = f y := by
    intro p
    obtain ⟨G, hG⟩ := mer_analytic hf p
    have hD : ∀ᶠ y in 𝓝[≠] p, D y = 0 :=
      (punct_notMem D.support p).mono fun y hy => Finsupp.not_mem_support_iff.mp hy
    filter_upwards [nearby k f p hG, hD] with y hy h0
    obtain ⟨H, hH, e⟩ := hy
    have hv : H (chartAt ℂ y y) = f y := by rw [← e.self_of_nhds, coeff_cen]
    have ht : Tendsto (coeff k f y) (𝓝[≠] (chartAt ℂ y y)) (𝓝 (f y)) := by
      rw [← hv]
      exact (hH.continuousAt.tendsto.mono_left nhdsWithin_le_nhds).congr'
        (nhdsWithin_le_nhds e.symm)
    rw [hq, if_pos h0]
    exact ht.limUnder_eq
  refine ⟨q, mem_iff.mpr fun p => ?_, near⟩
  obtain ⟨h, hh, e⟩ := hf p
  refine ⟨h, hh, ?_⟩
  have hp : ∀ᶠ z in 𝓝[≠] (chartAt ℂ p p),
      coeff k q p z = (z - chartAt ℂ p p) ^ (-D p) * h z := by
    filter_upwards [(tendsto_symm_punct p).eventually (near p), e] with z a b
    rw [← b]
    unfold coeff
    rw [a]
  have h0 : coeff k q p (chartAt ℂ p p) =
      (chartAt ℂ p p - chartAt ℂ p p) ^ (-D p) * h (chartAt ℂ p p) := by
    rw [coeff_cen, sub_self, hq]
    by_cases hDp : D p = 0
    · rw [if_pos hDp, hDp, neg_zero, zpow_zero, one_mul]
      refine Tendsto.limUnder_eq ?_
      refine (hh.continuousAt.tendsto.mono_left nhdsWithin_le_nhds).congr' ?_
      filter_upwards [e] with z hz
      rw [hz, hDp, neg_zero, zpow_zero, one_mul]
    · rw [if_neg hDp, zero_zpow _ (neg_ne_zero.mpr hDp), zero_mul]
  filter_upwards [eventually_nhdsWithin_iff.mp hp] with z hz
  by_cases hzc : z = chartAt ℂ p p
  · rw [hzc]
    exact h0
  · exact hz hzc

omit [T2Space M] [IsManifold 𝓘(ℂ, ℂ) ω M] in
/-- Elements of `diffSpace` are determined by their values on punctured neighbourhoods. -/
theorem ext_of_punct {k : ℕ} {D : M → ℤ} {q r : M → ℂ} (hq : q ∈ diffSpace M k D)
    (hr : r ∈ diffSpace M k D) (h : ∀ p, ∀ᶠ y in 𝓝[≠] p, q y = r y) : q = r := by
  funext p
  obtain ⟨a, ha, ea⟩ := mem_iff.mp hq p
  obtain ⟨b, hb, eb⟩ := mem_iff.mp hr p
  have hab : a (chartAt ℂ p p) = b (chartAt ℂ p p) := by
    refine leading_unique (m := -D p) (f := coeff k q p) ha hb
      ((eventually_symm_ne p).mono fun z hz => hz.2) (nhdsWithin_le_nhds ea) ?_
    filter_upwards [(tendsto_symm_punct p).eventually (h p), nhdsWithin_le_nhds eb] with z x y
    rw [← y]
    unfold coeff
    rw [x]
  have e1 := ea.self_of_nhds
  have e2 := eb.self_of_nhds
  rw [coeff_cen] at e1 e2
  rw [e1, e2, hab]

theorem order_le {c : ℂ} {a b : ℤ} {h u : ℂ → ℂ} (hh : AnalyticAt ℂ h c) (hu : AnalyticAt ℂ u c)
    (hu0 : u c ≠ 0) (e : ∀ᶠ z in 𝓝[≠] c, (z - c) ^ a * h z = (z - c) ^ b * u z) : a ≤ b := by
  by_contra hab
  obtain ⟨d, hd⟩ : ∃ d : ℕ, a = b + ((d + 1 : ℕ) : ℤ) := ⟨(a - b - 1).toNat, by omega⟩
  have h1 : u =ᶠ[𝓝[≠] c] fun z => (z - c) ^ (d + 1) * h z := by
    filter_upwards [e, self_mem_nhdsWithin] with z hz hne
    have hz' : z - c ≠ 0 := sub_ne_zero.mpr hne
    refine mul_left_cancel₀ (zpow_ne_zero b hz') ?_
    rw [← hz, hd, zpow_add₀ hz', zpow_natCast, mul_assoc]
  have h2 := tendsto_nhds_unique_of_eventuallyEq
    (hu.continuousAt.tendsto.mono_left nhdsWithin_le_nhds)
    ((((continuousAt_id.sub continuousAt_const).pow (d + 1)).mul
      hh.continuousAt).tendsto.mono_left nhdsWithin_le_nhds) h1
  apply hu0
  rw [h2]
  simp

/-- `N` is the divisor of the meromorphic `k`-differential `f`. -/
def HasDiv (k : ℤ) (f : M → ℂ) (N : M → ℤ) : Prop :=
  ∀ p, ∃ u : ℂ → ℂ, AnalyticAt ℂ u (chartAt ℂ p p) ∧ u (chartAt ℂ p p) ≠ 0 ∧
    ∀ᶠ z in 𝓝[≠] (chartAt ℂ p p), coeff k f p z = (z - chartAt ℂ p p) ^ (N p) * u z

omit [T2Space M] [IsManifold 𝓘(ℂ, ℂ) ω M] in
theorem coeff_ne_of_div {k : ℤ} {f : M → ℂ} {p : M} {n : ℤ} {u : ℂ → ℂ}
    (hu : AnalyticAt ℂ u (chartAt ℂ p p)) (hu0 : u (chartAt ℂ p p) ≠ 0)
    (e : ∀ᶠ z in 𝓝[≠] (chartAt ℂ p p), coeff k f p z = (z - chartAt ℂ p p) ^ n * u z) :
    ∀ᶠ y in 𝓝[≠] p, f y ≠ 0 := by
  refine of_chart_punct ?_
  filter_upwards [e, nhdsWithin_le_nhds (hu.continuousAt.eventually_ne hu0),
    eventually_symm_ne p] with z a b c h
  have h0 : coeff k f p z = 0 := by
    unfold coeff
    rw [h, zero_mul]
  rw [a] at h0
  exact mul_ne_zero (zpow_ne_zero _ c.2) b h0

omit [T2Space M] [IsManifold 𝓘(ℂ, ℂ) ω M] in
theorem HasDiv.ne {k : ℤ} {f : M → ℂ} {N : M → ℤ} (h : HasDiv k f N) (p : M) :
    ∀ᶠ y in 𝓝[≠] p, f y ≠ 0 := by
  obtain ⟨u, hu, hu0, e⟩ := h p
  exact coeff_ne_of_div hu hu0 e

theorem exists_div [CompactSpace M] [ConnectedSpace M] {k : ℕ} {D : M → ℤ} {q : M → ℂ}
    (hq : q ∈ diffSpace M k D) (h0 : q ≠ 0) : ∃ N : M →₀ ℤ, HasDiv (k : ℤ) q N := by
  have dich : ∀ p, (∀ᶠ y in 𝓝[≠] p, q y = 0) ∨ ∃ (n : ℤ) (u : ℂ → ℂ),
      AnalyticAt ℂ u (chartAt ℂ p p) ∧ u (chartAt ℂ p p) ≠ 0 ∧
      ∀ᶠ z in 𝓝[≠] (chartAt ℂ p p), coeff k q p z = (z - chartAt ℂ p p) ^ n * u z := by
    intro p
    obtain ⟨h, hh, e⟩ := mer_of_mem hq p
    by_cases hz : ∀ᶠ z in 𝓝 (chartAt ℂ p p), h z = 0
    · left
      refine of_chart_punct ?_
      filter_upwards [e, nhdsWithin_le_nhds hz, target_punct p] with z a b hzt
      rw [b, mul_zero] at a
      exact (mul_eq_zero.mp a).resolve_right (zpow_ne_zero _ (factor_ne hzt))
    · right
      obtain ⟨n, u, hu, hu0, eu⟩ := hh.exists_eventuallyEq_pow_smul_nonzero_iff.mpr hz
      refine ⟨-D p + n, u, hu, hu0, ?_⟩
      filter_upwards [e, nhdsWithin_le_nhds eu, eventually_symm_ne p] with z a b d
      rw [a, b, smul_eq_mul, zpow_add₀ d.2, zpow_natCast, mul_assoc]
  have notboth : ∀ p, (∃ (n : ℤ) (u : ℂ → ℂ), AnalyticAt ℂ u (chartAt ℂ p p) ∧
      u (chartAt ℂ p p) ≠ 0 ∧ ∀ᶠ z in 𝓝[≠] (chartAt ℂ p p),
        coeff k q p z = (z - chartAt ℂ p p) ^ n * u z) → ∀ᶠ y in 𝓝[≠] p, q y ≠ 0 := by
    rintro p ⟨n, u, hu, hu0, e⟩
    exact coeff_ne_of_div hu hu0 e
  obtain ⟨Z, hZdef⟩ : ∃ Z : Set M, Z = {p | ∀ᶠ y in 𝓝[≠] p, q y = 0} := ⟨_, rfl⟩
  have hZm : ∀ p, p ∈ Z ↔ ∀ᶠ y in 𝓝[≠] p, q y = 0 := fun p => by rw [hZdef]; rfl
  have hZo : IsOpen Z := by
    refine isOpen_iff_mem_nhds.mpr fun p hp => ?_
    have h1 : ∀ᶠ y in 𝓝 p, y ≠ p → q y = 0 := eventually_nhdsWithin_iff.mp ((hZm p).mp hp)
    filter_upwards [h1.eventually_nhds] with y hy
    by_cases hyp : y = p
    · rw [hyp]
      exact hp
    · refine (hZm y).mpr (nhdsWithin_le_nhds ?_)
      filter_upwards [hy, isOpen_ne.mem_nhds hyp] with w a b
      exact a b
  have hZc : IsOpen Zᶜ := by
    refine isOpen_iff_mem_nhds.mpr fun p hp => ?_
    have h1 := notboth p ((dich p).resolve_left (fun h => hp ((hZm p).mpr h)))
    have h2 : ∀ᶠ y in 𝓝 p, y ≠ p → q y ≠ 0 := eventually_nhdsWithin_iff.mp h1
    filter_upwards [h2.eventually_nhds] with y hy
    by_cases hyp : y = p
    · rw [hyp]
      exact hp
    · intro hyZ
      have h3 : ∀ᶠ w in 𝓝[≠] y, q w ≠ 0 := by
        refine nhdsWithin_le_nhds ?_
        filter_upwards [hy, isOpen_ne.mem_nhds hyp] with w a b
        exact a b
      have := punct_neBot y
      obtain ⟨w, a, b⟩ := (((hZm y).mp hyZ).and h3).exists
      exact b a
  have hZ : Z = ∅ := by
    rcases isClopen_iff.mp ⟨isOpen_compl_iff.mp hZc, hZo⟩ with h | h
    · exact h
    · exfalso
      apply h0
      refine ext_of_punct hq (zero_mem _) fun p => ?_
      exact (hZm p).mp (h ▸ Set.mem_univ p)
  have all : ∀ p, ∃ (n : ℤ) (u : ℂ → ℂ), AnalyticAt ℂ u (chartAt ℂ p p) ∧
      u (chartAt ℂ p p) ≠ 0 ∧ ∀ᶠ z in 𝓝[≠] (chartAt ℂ p p),
        coeff k q p z = (z - chartAt ℂ p p) ^ n * u z := fun p => (dich p).resolve_left (fun h => by
    have : p ∈ Z := (hZm p).mpr h
    rw [hZ] at this
    exact this)
  have hne : ∀ p, ∀ᶠ y in 𝓝[≠] p, q y ≠ 0 := fun p => notboth p (all p)
  choose n u hu hu0 eu using all
  have near0 : ∀ p, ∀ᶠ y in 𝓝[≠] p, n y = 0 := by
    intro p
    obtain ⟨G, hG⟩ := mer_analytic (mer_of_mem hq) p
    filter_upwards [nearby k q p hG, hne p] with y hy hqy
    obtain ⟨H, hH, e⟩ := hy
    have hv : H (chartAt ℂ y y) ≠ 0 := by rwa [← e.self_of_nhds, coeff_cen]
    have e' : ∀ᶠ z in 𝓝[≠] (chartAt ℂ y y), (z - chartAt ℂ y y) ^ (n y) * u y z =
        (z - chartAt ℂ y y) ^ (0 : ℤ) * H z := by
      filter_upwards [eu y, nhdsWithin_le_nhds e] with z a b
      rw [← a, b, zpow_zero, one_mul]
    have h1 := order_le (hu y) hH hv e'
    have h2 := order_le hH (hu y) (hu0 y) (e'.mono fun z h => h.symm)
    omega
  have hfin : (Function.support n).Finite := by
    have : ∀ p, ∃ U : Set M, IsOpen U ∧ p ∈ U ∧ ∀ y ∈ U, y ≠ p → n y = 0 := by
      intro p
      obtain ⟨U, a, b, c⟩ := mem_nhdsWithin.mp (near0 p)
      exact ⟨U, a, b, fun y hy hne => c ⟨hy, hne⟩⟩
    choose U hUo hpU hU using this
    obtain ⟨t, ht⟩ := isCompact_univ.elim_finite_subcover U hUo
      (fun p _ => Set.mem_iUnion.mpr ⟨p, hpU p⟩)
    refine t.finite_toSet.subset fun y hy => ?_
    obtain ⟨p, hp, hyU⟩ := Set.mem_iUnion₂.mp (ht (Set.mem_univ y))
    by_contra hnt
    exact hy (hU p y hyU (fun e => hnt (e ▸ hp)))
  exact ⟨Finsupp.ofSupportFinite n hfin, fun p => ⟨u p, hu p, hu0 p, eu p⟩⟩

/-- Multiplication by a meromorphic `j`-differential with divisor `N`. -/
theorem mul_equiv {j : ℕ} {w : M → ℂ} {N : M →₀ ℤ} (hw : HasDiv (j : ℤ) w N) (k : ℕ)
    (D : M →₀ ℤ) : Nonempty (diffSpace M k D ≃ₗ[ℂ] diffSpace M (k + j) ⇑(D - N)) := by
  have hmul : ∀ q ∈ diffSpace M k D, Mer ((k + j : ℕ) : ℤ) ⇑(D - N) (fun y => q y * w y) := by
    intro q hq p
    obtain ⟨h, hh, e⟩ := mer_of_mem hq p
    obtain ⟨u, hu, _, eu⟩ := hw p
    refine ⟨fun z => h z * u z, hh.mul hu, ?_⟩
    filter_upwards [e, eu, target_punct p, eventually_symm_ne p] with z a b hzt d
    have hc := factor_ne hzt
    have : coeff ((k + j : ℕ) : ℤ) (fun y => q y * w y) p z = coeff k q p z * coeff j w p z := by
      unfold coeff
      rw [Nat.cast_add, zpow_add₀ hc]
      ring
    rw [this, a, b, Finsupp.sub_apply, show -(D p - N p) = -D p + N p by ring, zpow_add₀ d.2]
    ring
  have hdiv : ∀ r ∈ diffSpace M (k + j) ⇑(D - N), Mer (k : ℤ) D (fun y => r y / w y) := by
    intro r hr p
    obtain ⟨h, hh, e⟩ := mer_of_mem hr p
    obtain ⟨u, hu, hu0, eu⟩ := hw p
    refine ⟨fun z => h z / u z, hh.div hu hu0, ?_⟩
    filter_upwards [e, eu, target_punct p, eventually_symm_ne p,
      nhdsWithin_le_nhds (hu.continuousAt.eventually_ne hu0)] with z a b hzt d hun
    have hc := factor_ne hzt
    have : coeff (k : ℤ) (fun y => r y / w y) p z =
        coeff ((k + j : ℕ) : ℤ) r p z / coeff j w p z := by
      unfold coeff
      rw [Nat.cast_add, zpow_add₀ hc]
      have hcj : chartFactor M p z ^ (j : ℤ) ≠ 0 := zpow_ne_zero _ hc
      rw [← mul_assoc, mul_div_mul_right _ _ hcj, div_mul_eq_mul_div]
    have hN : (z - chartAt ℂ p p) ^ (N p) ≠ 0 := zpow_ne_zero _ d.2
    rw [this, a, b, Finsupp.sub_apply, show -(D p - N p) = N p + -D p by ring, zpow_add₀ d.2,
      mul_assoc, mul_div_mul_left _ _ hN, mul_div_assoc]
  have hL : ∀ q : diffSpace M k D, ∃ s ∈ diffSpace M (k + j) ⇑(D - N),
      ∀ p, ∀ᶠ y in 𝓝[≠] p, s y = q.1 y * w y :=
    fun q => normalize (k + j) (D - N) _ (hmul q.1 q.2)
  choose L hLm hLe using hL
  have hadd : ∀ a b, L (a + b) = L a + L b := by
    intro a b
    refine ext_of_punct (hLm _) (add_mem (hLm a) (hLm b)) fun p => ?_
    filter_upwards [hLe (a + b) p, hLe a p, hLe b p] with y h1 h2 h3
    rw [Pi.add_apply, h1, h2, h3]
    show (a.1 y + b.1 y) * w y = _
    ring
  have hsmul : ∀ (t : ℂ) a, L (t • a) = t • L a := by
    intro t a
    refine ext_of_punct (hLm _) (Submodule.smul_mem _ t (hLm a)) fun p => ?_
    filter_upwards [hLe (t • a) p, hLe a p] with y h1 h2
    rw [Pi.smul_apply, h1, h2]
    show (t * a.1 y) * w y = t * (a.1 y * w y)
    ring
  let Λ : diffSpace M k D →ₗ[ℂ] diffSpace M (k + j) ⇑(D - N) :=
    { toFun := fun q => ⟨L q, hLm q⟩
      map_add' := fun a b => Subtype.ext (hadd a b)
      map_smul' := fun t a => Subtype.ext (hsmul t a) }
  refine ⟨LinearEquiv.ofBijective Λ ⟨?_, ?_⟩⟩
  · refine (injective_iff_map_eq_zero Λ).mpr fun q hq => ?_
    have h0 : L q = 0 := congrArg Subtype.val hq
    refine Subtype.ext (ext_of_punct q.2 (zero_mem _) fun p => ?_)
    filter_upwards [hLe q p, hw.ne p] with y h1 h2
    rw [h0, Pi.zero_apply] at h1
    exact (mul_eq_zero.mp h1.symm).resolve_right h2
  · intro r
    obtain ⟨s, hs, es⟩ := normalize k D _ (hdiv r.1 r.2)
    refine ⟨⟨s, hs⟩, Subtype.ext (ext_of_punct (hLm _) r.2 fun p => ?_)⟩
    filter_upwards [hLe ⟨s, hs⟩ p, es p, hw.ne p] with y h1 h2 h3
    show L ⟨s, hs⟩ y = r.1 y
    rw [h1, h2, div_mul_cancel₀ _ h3]

/-! ### Consequences of Riemann–Roch -/

/-- The degree of a divisor. -/
def deg : (M →₀ ℤ) →+ ℤ := Finsupp.liftAddHom fun _ => AddMonoidHom.id ℤ

/-- The reduced divisor of a finite set. -/
def ind (s : Finset M) : M →₀ ℤ := ∑ x ∈ s, Finsupp.single x 1

omit [TopologicalSpace M] [T2Space M] [ChartedSpace ℂ M] [IsManifold 𝓘(ℂ, ℂ) ω M] in
theorem deg_single (x : M) (n : ℤ) : deg (Finsupp.single x n) = n := by
  simp [deg]

omit [TopologicalSpace M] [T2Space M] [ChartedSpace ℂ M] [IsManifold 𝓘(ℂ, ℂ) ω M] in
theorem deg_ind (s : Finset M) : deg (ind s) = s.card := by
  simp [ind, map_sum, deg_single]

omit [TopologicalSpace M] [T2Space M] [ChartedSpace ℂ M] [IsManifold 𝓘(ℂ, ℂ) ω M] in
theorem ind_apply [DecidableEq M] (s : Finset M) (x : M) : ind s x = if x ∈ s then 1 else 0 := by
  unfold ind
  rw [Finsupp.finset_sum_apply]
  simp [Finsupp.single_apply]

section Global

variable [CompactSpace M] [ConnectedSpace M]

theorem rr (D : M →₀ ℤ) :
    (Module.finrank ℂ (diffSpace M 0 D) : ℤ) - Module.finrank ℂ (diffSpace M 1 ⇑(-D)) =
      deg D + 1 - Module.finrank ℂ (diffSpace M 1 (0 : M → ℤ)) :=
  (riemannRoch M D).2.2.2

theorem finrank_const : Module.finrank ℂ (diffSpace M 0 (0 : M → ℤ)) = 1 := by
  refine finrank_eq_one (⟨fun _ => 1, one_mem_diffSpace⟩ : diffSpace M 0 (0 : M → ℤ)) ?_ ?_
  · intro h
    obtain ⟨x⟩ : Nonempty M := inferInstance
    exact one_ne_zero (congrFun (congrArg Subtype.val h) x)
  · rintro ⟨f, hf⟩
    obtain ⟨c, hc⟩ := exists_const_of_mem hf
    refine ⟨c, Subtype.ext ?_⟩
    funext x
    show c * 1 = f x
    rw [mul_one]
    exact (congrFun hc x).symm

theorem eq_zero_of_deg_neg (E : M →₀ ℤ) (hE : deg E < 0) : ∀ f ∈ diffSpace M 0 E, f = 0 := by
  intro f hf
  by_contra h0
  obtain ⟨N, hN⟩ := exists_div hf h0
  have h1 : Module.finrank ℂ (diffSpace M 0 N) = 1 := by
    obtain ⟨e⟩ := mul_equiv hN 0 N
    rw [sub_self] at e
    exact e.finrank_eq.trans finrank_const
  have h2 : Module.finrank ℂ (diffSpace M 1 ⇑(-N)) =
      Module.finrank ℂ (diffSpace M 1 (0 : M → ℤ)) := by
    obtain ⟨e⟩ := mul_equiv hN 1 0
    rw [zero_sub] at e
    exact e.finrank_eq.symm
  have h3 := rr N
  have h4 : ∀ p, 0 ≤ (N + E) p := by
    intro p
    obtain ⟨h, hh, e⟩ := mer_of_mem hf p
    obtain ⟨u, hu, hu0, eu⟩ := hN p
    have : -E p ≤ N p := by
      refine order_le hh hu hu0 ?_
      filter_upwards [e, eu] with z a b
      rw [← a]
      exact b
    rw [Finsupp.add_apply]
    omega
  have h5 : 0 ≤ deg (N + E) := Finset.sum_nonneg fun p _ => h4 p
  rw [map_add] at h5
  rw [h1, h2] at h3
  push_cast at h3
  omega

end Global

end SchifferPoints

open SchifferPoints in
/-- **Schiffer points** (ACG II, Ch. XI §2). -/
theorem exists_schiffer_points (M : Type) [TopologicalSpace M] [T2Space M] [CompactSpace M]
    [ConnectedSpace M] [ChartedSpace ℂ M] [IsManifold 𝓘(ℂ, ℂ) ω M] (S : Finset M)
    (hS : 3 ≤ 2 * Module.finrank ℂ (diffSpace M 1 0) + S.card) :
    ∃ p : Fin (3 * Module.finrank ℂ (diffSpace M 1 0) + S.card - 3) → M,
      Function.Injective p ∧ (∀ i, p i ∉ S) ∧
      ∀ (v : Fin (3 * Module.finrank ℂ (diffSpace M 1 0) + S.card - 3) → ℂ)
        (ξ : M → ℂ),
        (∀ x, (∀ i, p i ≠ x) → ∃ h : ℂ → ℂ, AnalyticAt ℂ h (chartAt ℂ x x) ∧
          (∀ᶠ z in 𝓝 (chartAt ℂ x x), ξ ((chartAt ℂ x).symm z) / chartFactor M x z = h z) ∧
          (x ∈ S → h (chartAt ℂ x x) = 0)) →
        (∀ i, ∃ h : ℂ → ℂ, AnalyticAt ℂ h (chartAt ℂ (p i) (p i)) ∧
          ∀ᶠ z in 𝓝[≠] (chartAt ℂ (p i) (p i)),
            ξ ((chartAt ℂ (p i)).symm z) / chartFactor M (p i) z =
              v i / (z - chartAt ℂ (p i) (p i)) + h z) →
        v = 0 := by
  classical
  -- a nonzero meromorphic `1`-form and its divisor
  obtain ⟨x0⟩ : Nonempty M := inferInstance
  obtain ⟨A, hAdef⟩ : ∃ A : M →₀ ℤ, A = Finsupp.single x0 2 := ⟨_, rfl⟩
  have hA : 0 < Module.finrank ℂ (diffSpace M 1 ⇑A) := by
    have h := rr (-A)
    rw [neg_neg, map_neg] at h
    have : deg A = 2 := by rw [hAdef, deg_single]
    omega
  obtain ⟨w, hw, hw0⟩ : ∃ w ∈ diffSpace M 1 ⇑A, w ≠ 0 := by
    have : Nontrivial (diffSpace M 1 ⇑A) := Module.nontrivial_of_finrank_pos hA
    obtain ⟨⟨w, hw⟩, h0⟩ := exists_ne (0 : diffSpace M 1 ⇑A)
    exact ⟨w, hw, fun h => h0 (Subtype.ext h)⟩
  obtain ⟨K, hK⟩ := exists_div hw hw0
  have mulK : ∀ (k : ℕ) (D : M →₀ ℤ), Module.finrank ℂ (diffSpace M k D) =
      Module.finrank ℂ (diffSpace M (k + 1) ⇑(D - K)) :=
    fun k D => (mul_equiv hK k D).some.finrank_eq
  have hdegK : deg K = 2 * (Module.finrank ℂ (diffSpace M 1 (0 : M → ℤ)) : ℤ) - 2 := by
    have h1 : Module.finrank ℂ (diffSpace M 0 K) =
        Module.finrank ℂ (diffSpace M 1 (0 : M → ℤ)) := by
      have := mulK 0 K
      rw [sub_self] at this
      exact this
    have h2 : Module.finrank ℂ (diffSpace M 1 ⇑(-K)) = 1 := by
      have := mulK 0 0
      rw [zero_sub] at this
      exact this.symm.trans finrank_const
    have h := rr K
    rw [h1, h2] at h
    push_cast at h
    omega
  -- quadratic differentials with simple poles on `S`
  have hfd : FiniteDimensional ℂ (diffSpace M 2 ⇑(ind S)) := by
    obtain ⟨a⟩ := mul_equiv hK 0 (ind S + K + K)
    obtain ⟨b⟩ := mul_equiv hK 1 (ind S + K)
    rw [add_sub_cancel_right] at a b
    have := (riemannRoch M (ind S + K + K)).1
    exact Module.Finite.equiv (a.trans b)
  have hQ : Module.finrank ℂ (diffSpace M 2 ⇑(ind S)) =
      3 * Module.finrank ℂ (diffSpace M 1 (0 : M → ℤ)) + S.card - 3 := by
    have e1 : Module.finrank ℂ (diffSpace M 0 ⇑(ind S + K + K)) =
        Module.finrank ℂ (diffSpace M 2 ⇑(ind S)) := by
      have a := mulK 0 (ind S + K + K)
      rw [add_sub_cancel_right] at a
      have b := mulK 1 (ind S + K)
      rw [add_sub_cancel_right] at b
      exact a.trans b
    have e2 : Module.finrank ℂ (diffSpace M 1 ⇑(-(ind S + K + K))) = 0 := by
      have a := mulK 0 (-(ind S) - K)
      have : -(ind S) - K - K = -(ind S + K + K) := by abel
      rw [this] at a
      have z : Module.finrank ℂ (diffSpace M 0 ⇑(-(ind S) - K)) = 0 := by
        have hz := eq_zero_of_deg_neg (-(ind S) - K)
          (by rw [map_sub, map_neg, deg_ind, hdegK]; omega)
        have : diffSpace M 0 ⇑(-(ind S) - K) = ⊥ := (Submodule.eq_bot_iff _).mpr hz
        rw [this, finrank_bot]
      exact a.symm.trans z
    have h := rr (ind S + K + K)
    rw [e1, e2, map_add, map_add, deg_ind, hdegK] at h
    push_cast at h
    omega
  -- points whose evaluations form a basis of the dual
  obtain ⟨T, hT⟩ : ∃ T : Finset M, T = S ∪ K.support := ⟨_, rfl⟩
  let ev : M → Module.Dual ℂ (diffSpace M 2 ⇑(ind S)) :=
    fun y => (LinearMap.proj y).comp (diffSpace M 2 ⇑(ind S)).subtype
  have hspan : Submodule.span ℂ (ev '' (↑T)ᶜ) = ⊤ := by
    have h0 : (Submodule.span ℂ (ev '' (↑T)ᶜ)).dualCoannihilator = ⊥ := by
      refine (Submodule.eq_bot_iff _).mpr fun q hq => ?_
      rw [Submodule.mem_dualCoannihilator] at hq
      refine Subtype.ext (ext_of_punct (k := 2) q.2 (zero_mem _) fun x => ?_)
      filter_upwards [punct_notMem T x] with y hy
      exact hq (ev y) (Submodule.subset_span ⟨y, hy, rfl⟩)
    have := Subspace.dualCoannihilator_dualAnnihilator_eq
      (W := Submodule.span ℂ (ev '' (↑T)ᶜ))
    rw [h0, Submodule.dualAnnihilator_bot] at this
    exact this.symm
  obtain ⟨b, hbs, hbspan, hbli⟩ := exists_linearIndependent ℂ (ev '' (↑T)ᶜ)
  rw [hspan] at hbspan
  have : Finite b := hbli.finite
  have : Fintype b := Fintype.ofFinite b
  have hcard : Fintype.card b =
      3 * Module.finrank ℂ (diffSpace M 1 (0 : M → ℤ)) + S.card - 3 := by
    have bas : Basis b ℂ (Module.Dual ℂ (diffSpace M 2 ⇑(ind S))) :=
      Basis.mk hbli (by rw [Subtype.range_coe, hbspan])
    rw [← Module.finrank_eq_card_basis bas, Subspace.dual_finrank_eq, hQ]
  have e : Fin (3 * Module.finrank ℂ (diffSpace M 1 (0 : M → ℤ)) + S.card - 3) ≃ b :=
    (Fintype.equivFinOfCardEq hcard).symm
  have hex : ∀ φ : b, ∃ y, y ∉ T ∧ ev y = φ.1 := fun φ => by
    obtain ⟨y, hy, h⟩ := hbs φ.2
    exact ⟨y, hy, h⟩
  choose pt hpt hev using hex
  obtain ⟨p, hp⟩ : ∃ p : Fin (3 * Module.finrank ℂ (diffSpace M 1 (0 : M → ℤ)) + S.card - 3) → M,
      ∀ i, p i = pt (e i) := ⟨_, fun _ => rfl⟩
  have inj : Function.Injective p := by
    intro i j h
    apply e.injective
    apply Subtype.ext
    rw [← hev (e i), ← hev (e j), ← hp, ← hp, h]
  have hpT : ∀ i, p i ∉ S ∧ p i ∉ K.support := by
    intro i
    have h := hpt (e i)
    rw [← hp, hT, Finset.mem_union, not_or] at h
    exact h
  have hvan : ∀ q : diffSpace M 2 ⇑(ind S), (∀ i, (q : M → ℂ) (p i) = 0) → q = 0 := by
    intro q hq
    refine (Module.forall_dual_apply_eq_zero_iff ℂ q).mp fun φ => ?_
    have h : Submodule.span ℂ b ≤ LinearMap.ker (Module.Dual.eval ℂ _ q) := by
      refine Submodule.span_le.mpr fun ψ hψ => ?_
      have h1 := hq (e.symm ⟨ψ, hψ⟩)
      rw [hp, e.apply_symm_apply] at h1
      show ψ q = 0
      have h2 := DFunLike.congr_fun (hev ⟨ψ, hψ⟩) q
      exact h2.symm.trans h1
    exact h (hbspan ▸ Submodule.mem_top)
  refine ⟨p, inj, fun i => (hpT i).1, fun v ξ hreg hpole => ?_⟩
  obtain ⟨P, hP⟩ : ∃ P : Finset M, P = Finset.univ.image p := ⟨_, rfl⟩
  have hPmem : ∀ i, p i ∈ P := fun i => by
    rw [hP]
    exact Finset.mem_image_of_mem p (Finset.mem_univ i)
  have hPcard : P.card = 3 * Module.finrank ℂ (diffSpace M 1 (0 : M → ℤ)) + S.card - 3 := by
    rw [hP, Finset.card_image_of_injective _ inj, Finset.card_univ, Fintype.card_fin]
  obtain ⟨E, hE⟩ : ∃ E : M →₀ ℤ, E = -K - ind S + ind P := ⟨_, rfl⟩
  have hf : Mer ((0 : ℕ) : ℤ) E (fun y => ξ y * w y) := by
    intro x
    obtain ⟨u, hu, _, eu⟩ := hK x
    have split : ∀ᶠ z in 𝓝[≠] (chartAt ℂ x x), coeff ((0 : ℕ) : ℤ) (fun y => ξ y * w y) x z =
        (ξ ((chartAt ℂ x).symm z) / chartFactor M x z) * coeff ((1 : ℕ) : ℤ) w x z := by
      filter_upwards [target_punct x] with z hz
      have := factor_ne hz
      unfold coeff
      rw [Nat.cast_zero, zpow_zero, mul_one, Nat.cast_one, zpow_one, div_mul_eq_mul_div,
        eq_div_iff this]
      ring
    have hEx : E x = -K x - ind S x + ind P x := by
      rw [hE, Finsupp.add_apply, Finsupp.sub_apply, Finsupp.neg_apply]
    by_cases hx : x ∈ P
    · rw [hP, Finset.mem_image] at hx
      obtain ⟨i, _, rfl⟩ := hx
      obtain ⟨h, hh, eh⟩ := hpole i
      have hKp : K (p i) = 0 := Finsupp.not_mem_support_iff.mp (hpT i).2
      have hexp : -E (p i) = -1 := by
        rw [hEx, ind_apply, ind_apply, if_neg (hpT i).1, if_pos (hPmem i), hKp]
        ring
      refine ⟨fun z => (v i + (z - chartAt ℂ (p i) (p i)) * h z) * u z,
        (analyticAt_const.add ((analyticAt_id.sub analyticAt_const).mul hh)).mul hu, ?_⟩
      filter_upwards [split, eh, eu, eventually_symm_ne (p i)] with z a b d n
      have hn := n.2
      rw [a, b, d, hKp, hexp, zpow_zero, zpow_neg_one, one_mul, div_add' _ _ _ hn]
      ring
    · have hnx : ∀ i, p i ≠ x := fun i h => hx (h ▸ hPmem i)
      obtain ⟨h, hh, eh, hS0⟩ := hreg x hnx
      by_cases hxS : x ∈ S
      · obtain ⟨h1, hh1, e1⟩ := analyticAt_factor hh (hS0 hxS)
        have hexp : -E x = 1 + K x := by
          rw [hEx, ind_apply, ind_apply, if_pos hxS, if_neg hx]
          ring
        refine ⟨fun z => h1 z * u z, hh1.mul hu, ?_⟩
        filter_upwards [split, nhdsWithin_le_nhds eh, eu, eventually_symm_ne x] with z a b d n
        rw [a, b, d, e1, hexp, zpow_add₀ n.2, zpow_one]
        ring
      · have hexp : -E x = K x := by
          rw [hEx, ind_apply, ind_apply, if_neg hxS, if_neg hx]
          ring
        refine ⟨fun z => h z * u z, hh.mul hu, ?_⟩
        filter_upwards [split, nhdsWithin_le_nhds eh, eu] with z a b d
        rw [a, b, d, hexp]
        ring
  obtain ⟨r, hr, er⟩ := normalize 0 E _ hf
  have hdegE : deg E = (Module.finrank ℂ (diffSpace M 1 (0 : M → ℤ)) : ℤ) - 1 := by
    rw [hE, map_add, map_sub, map_neg, deg_ind, deg_ind, hPcard, hdegK]
    omega
  have hiE : Module.finrank ℂ (diffSpace M 1 ⇑(-E)) = 0 := by
    have a := mulK 1 (-E)
    have : -E - K = ind S - ind P := by rw [hE]; abel
    rw [this] at a
    have hb : diffSpace M 2 ⇑(ind S - ind P) = ⊥ := by
      refine (Submodule.eq_bot_iff _).mpr fun q' hq' => ?_
      have hm : Mer ((2 : ℕ) : ℤ) (ind S) q' := by
        refine mer_mono (mer_of_mem hq') fun x => ?_
        rw [Finsupp.sub_apply, ind_apply P]
        split_ifs <;> omega
      obtain ⟨q2, hq2, e2⟩ := normalize 2 (ind S) q' hm
      have hz : (⟨q2, hq2⟩ : diffSpace M 2 ⇑(ind S)) = 0 := by
        refine hvan _ fun i => ?_
        show q2 (p i) = 0
        obtain ⟨h2, hh2, eq2⟩ := mem_iff.mp hq2 (p i)
        obtain ⟨h', hh', eq'⟩ := mem_iff.mp hq' (p i)
        have hS0 : ind S (p i) = 0 := by rw [ind_apply, if_neg (hpT i).1]
        have hexp : (ind S - ind P) (p i) = -1 := by
          rw [Finsupp.sub_apply, hS0, ind_apply, if_pos (hPmem i)]
          ring
        have heq : h2 (chartAt ℂ (p i) (p i)) =
            (chartAt ℂ (p i) (p i) - chartAt ℂ (p i) (p i)) * h' (chartAt ℂ (p i) (p i)) := by
          have : h2 =ᶠ[𝓝[≠] (chartAt ℂ (p i) (p i))]
              fun z => (z - chartAt ℂ (p i) (p i)) * h' z := by
            filter_upwards [nhdsWithin_le_nhds eq2, nhdsWithin_le_nhds eq',
              (tendsto_symm_punct (p i)).eventually (e2 (p i))] with z a b d
            rw [hS0, neg_zero, zpow_zero, one_mul] at a
            rw [hexp, neg_neg, zpow_one] at b
            rw [← a, ← b]
            unfold coeff
            rw [d]
          exact tendsto_nhds_unique_of_eventuallyEq
            (hh2.continuousAt.tendsto.mono_left nhdsWithin_le_nhds)
            (((continuousAt_id.sub continuousAt_const).mul
              hh'.continuousAt).tendsto.mono_left nhdsWithin_le_nhds) this
        have h0 := eq2.self_of_nhds
        rw [coeff_cen, hS0, neg_zero, zpow_zero, one_mul] at h0
        rw [h0, heq, sub_self, zero_mul]
      have hq20 : q2 = 0 := congrArg Subtype.val hz
      refine ext_of_punct hq' (zero_mem _) fun x => ?_
      filter_upwards [e2 x] with y hy
      rw [← hy, hq20]
    have a' : Module.finrank ℂ (diffSpace M 1 ⇑(-E)) =
        Module.finrank ℂ (diffSpace M 2 ⇑(ind S - ind P)) := a
    rw [a', hb, finrank_bot]
  have hr0 : r = 0 := by
    have h := rr E
    have l0 : Module.finrank ℂ (diffSpace M 0 E) = 0 := by
      rw [hiE, hdegE] at h
      omega
    have : FiniteDimensional ℂ (diffSpace M 0 E) := (riemannRoch M E).1
    have hb : diffSpace M 0 E = ⊥ := Submodule.finrank_eq_zero.mp l0
    exact (Submodule.eq_bot_iff _).mp hb r hr
  funext i
  show v i = 0
  obtain ⟨h, hh, eh⟩ := hpole i
  have h1 : (fun z => v i + (z - chartAt ℂ (p i) (p i)) * h z)
      =ᶠ[𝓝[≠] (chartAt ℂ (p i) (p i))] fun _ => 0 := by
    filter_upwards [(tendsto_symm_punct (p i)).eventually (er (p i)), eh,
      (tendsto_symm_punct (p i)).eventually (hK.ne (p i)), eventually_symm_ne (p i)] with z a b d n
    rw [hr0, Pi.zero_apply] at a
    have hξ : ξ ((chartAt ℂ (p i)).symm z) = 0 := (mul_eq_zero.mp a.symm).resolve_right d
    rw [hξ, zero_div] at b
    have : (z - chartAt ℂ (p i) (p i)) * (v i / (z - chartAt ℂ (p i) (p i)) + h z) = 0 := by
      rw [← b, mul_zero]
    rwa [mul_add, mul_div_cancel₀ _ n.2] at this
  have h2 := tendsto_nhds_unique_of_eventuallyEq
    ((continuousAt_const.add ((continuousAt_id.sub continuousAt_const).mul
      hh.continuousAt)).tendsto.mono_left nhdsWithin_le_nhds)
    (tendsto_const_nhds (x := (0 : ℂ))) h1
  simpa using h2

end ImplicitAtlas.Full.DM.Impl.Deformation

end
