import ImplicitAtlas.Impl.Full.DM.Deformation.RiemannRoch.Basic

/-!
# The degree of the canonical divisor and `h¹` of the sheaf of vector fields vanishing at marks

Forster, *Lectures on Riemann Surfaces*, §16–17.  A meromorphic differential with divisor `Q`
multiplies `diffSpace M j E` isomorphically onto `diffSpace M j' (E - Q)`.  Together with
Riemann–Roch this gives `deg K = 2g - 2`, shows that a nonzero function has degree zero, and hence
`dim Ω(K + S) = 3g - 3 + n` for a canonical divisor `K` and `n` marked points `S` with
`2g - 2 + n > 0`.
-/

noncomputable section
open scoped Manifold ContDiff Topology
open Filter Set Metric
open ImplicitAtlas.Full ImplicitAtlas.Full.DM ImplicitAtlas.Full.DM.Impl.Deformation
  ImplicitAtlas.Full.DM.Impl.Deformation.RiemannRoch
  ImplicitAtlas.Full.DM.Impl.Deformation.RiemannRoch.ResidueAux
  ImplicitAtlas.Full.DM.Impl.Deformation.RiemannRoch.MittagLeffler
  ImplicitAtlas.Full.DM.Impl.Deformation.RiemannRoch.MittagLeffler.SolveAux

namespace ImplicitAtlas.Full.DM.Impl.Universality.VectorH1

variable {M : Type} [TopologicalSpace M] [ChartedSpace ℂ M]

/-! ## Coefficients of differentials -/

/-- The coefficient of a `k`-differential in the chart at `p`. -/
def rep (k : ℕ) (q : M → ℂ) (p : M) (z : ℂ) : ℂ :=
  q ((chartAt ℂ p).symm z) * chartFactor M p z ^ k

theorem rep_center (k : ℕ) (q : M → ℂ) (p : M) : rep k q p (chartAt ℂ p p) = q p := by
  unfold rep
  rw [(chartAt ℂ p).left_inv (mem_chart_source ℂ p), chartFactor_center, one_pow, mul_one]

theorem rep_add (k : ℕ) (q r : M → ℂ) (p : M) (z : ℂ) :
    rep k (q + r) p z = rep k q p z + rep k r p z := by
  unfold rep
  rw [Pi.add_apply, add_mul]

theorem rep_smul (k : ℕ) (a : ℂ) (q : M → ℂ) (p : M) (z : ℂ) :
    rep k (a • q) p z = a * rep k q p z := by
  unfold rep
  rw [Pi.smul_apply, smul_eq_mul, mul_assoc]

/-! ## Punctured neighbourhoods -/

theorem eventually_nhds_of_punctured {c : ℂ} {P : ℂ → Prop} (h : ∀ᶠ z in 𝓝[≠] c, P z) :
    ∀ᶠ z in 𝓝[≠] c, ∀ᶠ w in 𝓝 z, P w := by
  rw [eventually_nhdsWithin_iff] at h ⊢
  filter_upwards [h.eventually_nhds] with z hz hzc
  filter_upwards [hz, isOpen_compl_singleton.mem_nhds hzc] with w hw hwc using hw hwc

theorem eventually_punctured_and_center {c : ℂ} {P : ℂ → Prop} (h : ∀ᶠ z in 𝓝[≠] c, P z)
    (hc : P c) : ∀ᶠ z in 𝓝 c, P z := by
  rw [eventually_nhdsWithin_iff] at h
  filter_upwards [h] with z hz
  by_cases hzc : z = c
  · rw [hzc]; exact hc
  · exact hz hzc

theorem tendsto_chart_punctured (p : M) :
    Tendsto (chartAt ℂ p) (𝓝[≠] p) (𝓝[≠] (chartAt ℂ p p)) := by
  refine tendsto_nhdsWithin_iff.2
    ⟨((chartAt ℂ p).continuousAt (mem_chart_source ℂ p)).tendsto.mono_left nhdsWithin_le_nhds, ?_⟩
  filter_upwards [nhdsWithin_le_nhds ((chartAt ℂ p).open_source.mem_nhds (mem_chart_source ℂ p)),
    self_mem_nhdsWithin] with y hy hne h
  exact hne ((chartAt ℂ p).injOn hy (mem_chart_source ℂ p) h)

variable [IsManifold 𝓘(ℂ, ℂ) ω M]

/-- A property of the chart coordinate at `p` near the centre holds near every nearby point, read
through the transition map. -/
theorem eventually_near (p : M) {P : ℂ → Prop} (h : ∀ᶠ z in 𝓝[≠] (chartAt ℂ p p), P z) :
    ∀ᶠ y in 𝓝[≠] p, y ∈ (chartAt ℂ p).source ∧
      ∀ᶠ w in 𝓝 (chartAt ℂ y y), w ∈ dom p y ∧ P (tr p y w) := by
  filter_upwards [(tendsto_chart_punctured p).eventually (eventually_nhds_of_punctured h),
    nhdsWithin_le_nhds ((chartAt ℂ p).open_source.mem_nhds (mem_chart_source ℂ p))] with y hy hs
  refine ⟨hs, ?_⟩
  have hsy : (chartAt ℂ y).symm (chartAt ℂ y y) = y :=
    (chartAt ℂ y).left_inv (mem_chart_source ℂ y)
  have hdom : chartAt ℂ y y ∈ dom p y := ⟨mem_chart_target ℂ y, by
    rw [mem_preimage, hsy]; exact hs⟩
  have htr : tr p y (chartAt ℂ y y) = chartAt ℂ p y := by
    show chartAt ℂ p ((chartAt ℂ y).symm (chartAt ℂ y y)) = chartAt ℂ p y
    rw [hsy]
  have hcont := (tr_analytic p y hdom).continuousAt
  filter_upwards [(isOpen_dom p y).mem_nhds hdom,
    hcont.tendsto.eventually (p := P) (htr.symm ▸ hy)] with w hw hw'
  exact ⟨hw, hw'⟩

theorem rep_trans (k : ℕ) (q : M → ℂ) {p y : M} {w : ℂ} (hw : w ∈ dom p y) :
    rep k q y w = rep k q p (tr p y w) * deriv (tr p y) w ^ k := by
  unfold rep
  rw [tr_symm p y hw, factor_comp p y hw, mul_pow, mul_assoc]

theorem deriv_tr_ne {p y : M} {w : ℂ} (hw : w ∈ dom p y) : deriv (tr p y) w ≠ 0 :=
  right_ne_zero_of_mul_eq_one (deriv_tr_mul (x := y) (x' := p) hw)

theorem chartFactor_ne {p : M} {z : ℂ} (hz : z ∈ (chartAt ℂ p).target) :
    chartFactor M p z ≠ 0 := by
  have hu : z ∈ dom ((chartAt ℂ p).symm z) p := ⟨hz, mem_chart_source ℂ _⟩
  have e : chartFactor M p z = deriv (tr ((chartAt ℂ p).symm z) p) z := rfl
  rw [e]
  exact deriv_tr_ne hu

/-- Near the centre of the chart at `p`, the points avoid a finite set away from the centre. -/
theorem eventually_clean [T2Space M] (p : M) {F : Set M} (hF : F.Finite) :
    ∀ᶠ z in 𝓝[≠] (chartAt ℂ p p), z ∈ (chartAt ℂ p).target ∧ (chartAt ℂ p).symm z ∉ F ∧
      (chartAt ℂ p).symm z ≠ p := by
  have hC : IsClosed (F \ {p}) := (hF.subset diff_subset).isClosed
  have hcont : ContinuousAt (chartAt ℂ p).symm (chartAt ℂ p p) :=
    (chartAt ℂ p).continuousAt_symm (mem_chart_target ℂ p)
  have h1 : ∀ᶠ z in 𝓝 (chartAt ℂ p p), (chartAt ℂ p).symm z ∉ F \ {p} := by
    refine hcont.tendsto.eventually (hC.isOpen_compl.mem_nhds ?_)
    rw [(chartAt ℂ p).left_inv (mem_chart_source ℂ p)]
    exact fun h => h.2 rfl
  filter_upwards [nhdsWithin_le_nhds h1, eventually_symm_ne p,
    nhdsWithin_le_nhds ((chartAt ℂ p).open_target.mem_nhds (mem_chart_target ℂ p))] with z a b c
  exact ⟨c, fun h => a ⟨h, b.1⟩, b.1⟩

/-! ## Meromorphic multipliers -/

/-- A meromorphic `m`-differential given by its chart coefficients, with divisor `Q`. -/
structure Mero (M : Type) [TopologicalSpace M] [ChartedSpace ℂ M] where
  m : ℤ
  Φ : M → ℂ → ℂ
  Q : M → ℤ
  fin : (Function.support Q).Finite
  trans : ∀ p y w, w ∈ dom p y → Φ y w = Φ p (tr p y w) * deriv (tr p y) w ^ m
  normal : ∀ p, ∃ u : ℂ → ℂ, AnalyticAt ℂ u (chartAt ℂ p p) ∧ u (chartAt ℂ p p) ≠ 0 ∧
    ∀ᶠ z in 𝓝[≠] (chartAt ℂ p p), Φ p z = (z - chartAt ℂ p p) ^ (Q p) * u z

namespace Mero

def inv (q : Mero M) : Mero M where
  m := -q.m
  Φ p z := (q.Φ p z)⁻¹
  Q p := -q.Q p
  fin := by
    have h : Function.support (fun p => -q.Q p) = Function.support q.Q := by
      ext p; simp
    rw [h]; exact q.fin
  trans p y w hw := by
    show (q.Φ y w)⁻¹ = (q.Φ p (tr p y w))⁻¹ * deriv (tr p y) w ^ (-q.m)
    rw [q.trans p y w hw, mul_inv, zpow_neg]
  normal p := by
    obtain ⟨u, hu, h0, e⟩ := q.normal p
    refine ⟨fun z => (u z)⁻¹, hu.inv h0, inv_ne_zero h0, ?_⟩
    filter_upwards [e] with z hz
    rw [hz, mul_inv, zpow_neg]

theorem eventually_ne (q : Mero M) (p : M) :
    ∀ᶠ z in 𝓝[≠] (chartAt ℂ p p), q.Φ p z ≠ 0 := by
  obtain ⟨u, hu, h0, e⟩ := q.normal p
  filter_upwards [e, nhdsWithin_le_nhds (hu.continuousAt.eventually_ne h0),
    self_mem_nhdsWithin] with z hz hz' hne
  rw [hz]
  exact mul_ne_zero (zpow_ne_zero _ (sub_ne_zero.2 hne)) hz'

end Mero

/-- Multiplication by a meromorphic differential, with removable singularities filled in. -/
def mulFun (q : Mero M) (j : ℕ) (E : M → ℤ) (r : M → ℂ) (y : M) : ℂ :=
  if E y - q.Q y = 0 then limUnder (𝓝[≠] (chartAt ℂ y y)) (fun w => rep j r y w * q.Φ y w) else 0

variable [T2Space M]

omit [IsManifold 𝓘(ℂ, ℂ) ω M] [T2Space M] in
theorem expand (q : Mero M) (j : ℕ) (E : M → ℤ) {r : M → ℂ} (hr : r ∈ diffSpace M j E) (p : M) :
    ∃ H : ℂ → ℂ, AnalyticAt ℂ H (chartAt ℂ p p) ∧
      ∀ᶠ z in 𝓝[≠] (chartAt ℂ p p),
        rep j r p z * q.Φ p z = (z - chartAt ℂ p p) ^ (-(E p - q.Q p)) * H z := by
  obtain ⟨h, hh, e⟩ := hr p
  obtain ⟨u, hu, -, eu⟩ := q.normal p
  refine ⟨fun z => h z * u z, hh.mul hu, ?_⟩
  filter_upwards [nhdsWithin_le_nhds e, eu, self_mem_nhdsWithin] with z a b hz
  have h0 : z - chartAt ℂ p p ≠ 0 := sub_ne_zero.2 hz
  unfold rep
  rw [a, b, show -(E p - q.Q p) = -E p + q.Q p by ring, zpow_add₀ h0]
  ring

omit [IsManifold 𝓘(ℂ, ℂ) ω M] [T2Space M] in
theorem tendsto_mulFun (q : Mero M) (j : ℕ) (E : M → ℤ) {r : M → ℂ} (hr : r ∈ diffSpace M j E)
    (y : M) (h : E y - q.Q y = 0) :
    Tendsto (fun w => rep j r y w * q.Φ y w) (𝓝[≠] (chartAt ℂ y y)) (𝓝 (mulFun q j E r y)) := by
  obtain ⟨H, hH, e⟩ := expand q j E hr y
  have ht : Tendsto (fun w => rep j r y w * q.Φ y w) (𝓝[≠] (chartAt ℂ y y))
      (𝓝 (H (chartAt ℂ y y))) := by
    refine (hH.continuousAt.tendsto.mono_left nhdsWithin_le_nhds).congr' ?_
    filter_upwards [e] with w hw
    rw [hw, h, neg_zero, zpow_zero, one_mul]
  have e2 : mulFun q j E r y = H (chartAt ℂ y y) := by
    unfold mulFun
    rw [if_pos h]
    exact ht.limUnder_eq
  rw [e2]
  exact ht

theorem mulFun_spec (q : Mero M) (j j' : ℕ) (hjj : (j' : ℤ) = j + q.m) (E : M → ℤ)
    (hE : (Function.support E).Finite) {r : M → ℂ} (hr : r ∈ diffSpace M j E) (p : M) :
    ∃ H : ℂ → ℂ, AnalyticAt ℂ H (chartAt ℂ p p) ∧
      (∀ᶠ z in 𝓝 (chartAt ℂ p p),
        rep j' (mulFun q j E r) p z = (z - chartAt ℂ p p) ^ (-(E p - q.Q p)) * H z) ∧
      ∀ᶠ z in 𝓝[≠] (chartAt ℂ p p), rep j' (mulFun q j E r) p z = rep j r p z * q.Φ p z := by
  obtain ⟨H, hH, e⟩ := expand q j E hr p
  have hpunct : ∀ᶠ z in 𝓝[≠] (chartAt ℂ p p),
      rep j' (mulFun q j E r) p z = rep j r p z * q.Φ p z := by
    filter_upwards [e, eventually_nhds_of_punctured e, eventually_clean p (hE.union q.fin),
      nhdsWithin_le_nhds hH.eventually_analyticAt] with z hz hzn hcl hHan
    obtain ⟨ht, hF, hne⟩ := hcl
    obtain ⟨y, hy⟩ : ∃ y, y = (chartAt ℂ p).symm z := ⟨_, rfl⟩
    rw [← hy] at hF hne
    have hEy : E y = 0 := by
      by_contra h; exact hF (Or.inl h)
    have hQy : q.Q y = 0 := by
      by_contra h; exact hF (Or.inr h)
    have hcond : E y - q.Q y = 0 := by rw [hEy, hQy, sub_zero]
    have hsy : (chartAt ℂ y).symm (chartAt ℂ y y) = y :=
      (chartAt ℂ y).left_inv (mem_chart_source ℂ y)
    have hyp : y ∈ (chartAt ℂ p).source := hy ▸ (chartAt ℂ p).map_target ht
    have hdom : chartAt ℂ y y ∈ dom p y := ⟨mem_chart_target ℂ y, by
      rw [mem_preimage, hsy]; exact hyp⟩
    have htr : tr p y (chartAt ℂ y y) = z := by
      show chartAt ℂ p ((chartAt ℂ y).symm (chartAt ℂ y y)) = z
      rw [hsy, hy, (chartAt ℂ p).right_inv ht]
    have han := tr_analytic p y hdom
    have hlim : Tendsto (fun w => rep j r y w * q.Φ y w) (𝓝[≠] (chartAt ℂ y y))
        (𝓝 ((z - chartAt ℂ p p) ^ (-(E p - q.Q p)) * H z
          * deriv (tr p y) (chartAt ℂ y y) ^ (j' : ℤ))) := by
      have h1 : ∀ᶠ w in 𝓝 (chartAt ℂ y y), rep j r y w * q.Φ y w
          = rep j r p (tr p y w) * q.Φ p (tr p y w) * deriv (tr p y) w ^ (j' : ℤ) := by
        filter_upwards [(isOpen_dom p y).mem_nhds hdom] with w hw
        rw [rep_trans j r hw, q.trans p y w hw, hjj, zpow_add₀ (deriv_tr_ne hw), zpow_natCast]
        ring
      have h2 : ∀ᶠ w in 𝓝 (chartAt ℂ y y), rep j r p (tr p y w) * q.Φ p (tr p y w)
          = (tr p y w - chartAt ℂ p p) ^ (-(E p - q.Q p)) * H (tr p y w) :=
        han.continuousAt.tendsto.eventually
          (p := fun v => rep j r p v * q.Φ p v = (v - chartAt ℂ p p) ^ (-(E p - q.Q p)) * H v)
          (htr.symm ▸ hzn)
      have hzc : z - chartAt ℂ p p ≠ 0 := by
        refine sub_ne_zero.2 fun h => hne ?_
        rw [hy, h]
        exact (chartAt ℂ p).left_inv (mem_chart_source ℂ p)
      have hHz : ContinuousAt H z := hHan.continuousAt
      have hc : ContinuousAt (fun w => (tr p y w - chartAt ℂ p p) ^ (-(E p - q.Q p))
          * H (tr p y w) * deriv (tr p y) w ^ (j' : ℤ)) (chartAt ℂ y y) := by
        refine (ContinuousAt.mul ?_ ?_).mul ?_
        · exact (han.continuousAt.sub continuousAt_const).zpow₀ _ (Or.inl (by rw [htr]; exact hzc))
        · exact ContinuousAt.comp (g := H) (by rwa [htr]) han.continuousAt
        · exact (analyticAt_deriv han).continuousAt.zpow₀ _ (Or.inl (deriv_tr_ne hdom))
      have hv := hc.tendsto.mono_left (nhdsWithin_le_nhds (s := {chartAt ℂ y y}ᶜ))
      rw [htr] at hv
      refine hv.congr' (nhdsWithin_le_nhds ?_)
      filter_upwards [h1, h2] with w a b
      rw [a, b]
    have hval : mulFun q j E r y = (z - chartAt ℂ p p) ^ (-(E p - q.Q p)) * H z
        * deriv (tr p y) (chartAt ℂ y y) ^ (j' : ℤ) := by
      unfold mulFun
      rw [if_pos hcond]
      exact hlim.limUnder_eq
    have hcf : chartFactor M p z * deriv (tr p y) (chartAt ℂ y y) = 1 := by
      have h := factor_comp p y hdom
      rw [chartFactor_center, htr] at h
      exact h.symm
    rw [hz]
    show mulFun q j E r ((chartAt ℂ p).symm z) * chartFactor M p z ^ j' = _
    rw [← hy, hval, zpow_natCast, mul_assoc, ← mul_pow, mul_comm (deriv _ _), hcf, one_pow,
      mul_one]
  refine ⟨H, hH, ?_, hpunct⟩
  refine eventually_punctured_and_center ?_ ?_
  · filter_upwards [hpunct, e] with z a b
    rw [a, b]
  rw [rep_center, sub_self]
  by_cases h : E p - q.Q p = 0
  · have ht : Tendsto (fun w => rep j r p w * q.Φ p w) (𝓝[≠] (chartAt ℂ p p))
        (𝓝 (H (chartAt ℂ p p))) := by
      refine (hH.continuousAt.tendsto.mono_left nhdsWithin_le_nhds).congr' ?_
      filter_upwards [e] with w hw
      rw [hw, h, neg_zero, zpow_zero, one_mul]
    rw [h, neg_zero, zpow_zero, one_mul]
    exact tendsto_nhds_unique (tendsto_mulFun q j E hr p h) ht
  · rw [zero_zpow _ (neg_ne_zero.2 h), zero_mul]
    exact if_neg h

theorem mulFun_mem (q : Mero M) (j j' : ℕ) (hjj : (j' : ℤ) = j + q.m) (E F : M → ℤ)
    (hE : (Function.support E).Finite) (hF : ∀ p, F p = E p - q.Q p) {r : M → ℂ}
    (hr : r ∈ diffSpace M j E) : mulFun q j E r ∈ diffSpace M j' F := by
  intro p
  obtain ⟨H, hH, e, -⟩ := mulFun_spec q j j' hjj E hE hr p
  refine ⟨H, hH, ?_⟩
  rw [hF p]
  exact e

def mulL (q : Mero M) (j j' : ℕ) (hjj : (j' : ℤ) = j + q.m) (E F : M → ℤ)
    (hE : (Function.support E).Finite) (hF : ∀ p, F p = E p - q.Q p) :
    diffSpace M j E →ₗ[ℂ] diffSpace M j' F where
  toFun r := ⟨mulFun q j E r.1, mulFun_mem q j j' hjj E F hE hF r.2⟩
  map_add' r s := by
    refine Subtype.ext (funext fun y => ?_)
    show mulFun q j E (r.1 + s.1) y = mulFun q j E r.1 y + mulFun q j E s.1 y
    by_cases h : E y - q.Q y = 0
    · refine tendsto_nhds_unique (tendsto_mulFun q j E ((diffSpace M j E).add_mem r.2 s.2) y h) ?_
      refine ((tendsto_mulFun q j E r.2 y h).add (tendsto_mulFun q j E s.2 y h)).congr fun w => ?_
      rw [rep_add, add_mul]
    · simp only [mulFun, if_neg h, add_zero]
  map_smul' a r := by
    refine Subtype.ext (funext fun y => ?_)
    show mulFun q j E (a • r.1) y = a * mulFun q j E r.1 y
    by_cases h : E y - q.Q y = 0
    · refine tendsto_nhds_unique (tendsto_mulFun q j E ((diffSpace M j E).smul_mem a r.2) y h) ?_
      refine ((tendsto_mulFun q j E r.2 y h).const_mul a).congr fun w => ?_
      rw [rep_smul, mul_assoc]
    · simp only [mulFun, if_neg h, mul_zero]

theorem mulFun_left_inv (q q' : Mero M) (j j' : ℕ) (hjj : (j' : ℤ) = j + q.m) (E F : M → ℤ)
    (hE : (Function.support E).Finite) (hF : ∀ p, F p = E p - q.Q p)
    (hQ : ∀ p, q'.Q p = -q.Q p) (hΦ : ∀ p z, q'.Φ p z = (q.Φ p z)⁻¹) {r : M → ℂ}
    (hr : r ∈ diffSpace M j E) : mulFun q' j' F (mulFun q j E r) = r := by
  funext y
  have hcond : F y - q'.Q y = E y := by rw [hF, hQ]; ring
  by_cases h : E y = 0
  swap
  · obtain ⟨g, -, e⟩ := hr y
    have h0 : r y = 0 := by
      have h1 := e.self_of_nhds
      have h2 : rep j r y (chartAt ℂ y y) = r y := rep_center j r y
      unfold rep at h2
      rw [h2, sub_self, zero_zpow _ (neg_ne_zero.2 h), zero_mul] at h1
      exact h1
    unfold mulFun
    rw [if_neg (by rw [hcond]; exact h), h0]
  obtain ⟨g, hg, e⟩ := hr y
  have ht : Tendsto (fun w => rep j r y w) (𝓝[≠] (chartAt ℂ y y)) (𝓝 (r y)) := by
    have hc : ContinuousAt (rep j r y) (chartAt ℂ y y) := by
      refine hg.continuousAt.congr ?_
      filter_upwards [e] with w hw
      unfold rep
      rw [hw, h, neg_zero, zpow_zero, one_mul]
    have h1 := hc.tendsto.mono_left (nhdsWithin_le_nhds (s := {chartAt ℂ y y}ᶜ))
    rwa [rep_center] at h1
  obtain ⟨-, -, -, hpunct⟩ := mulFun_spec q j j' hjj E hE hr y
  have ht' : Tendsto (fun w => rep j' (mulFun q j E r) y w * q'.Φ y w) (𝓝[≠] (chartAt ℂ y y))
      (𝓝 (r y)) := by
    refine ht.congr' ?_
    filter_upwards [hpunct, q.eventually_ne y] with w a b
    rw [a, hΦ, mul_inv_cancel_right₀ b]
  unfold mulFun
  rw [if_pos (by rw [hcond]; exact h)]
  exact ht'.limUnder_eq

/-- Multiplication by a meromorphic differential is an isomorphism. -/
theorem finrank_mul (q : Mero M) (j j' : ℕ) (hjj : (j' : ℤ) = j + q.m) (E F : M → ℤ)
    (hE : (Function.support E).Finite) (hF : ∀ p, F p = E p - q.Q p) :
    Module.finrank ℂ (diffSpace M j E) = Module.finrank ℂ (diffSpace M j' F) := by
  have hFf : (Function.support F).Finite := by
    refine (hE.union q.fin).subset fun p hp => ?_
    by_contra h
    rw [mem_union, not_or] at h
    have h1 : E p = 0 := by by_contra h1; exact h.1 h1
    have h2 : q.Q p = 0 := by by_contra h2; exact h.2 h2
    exact hp (by rw [hF, h1, h2, sub_zero])
  have hjj' : (j : ℤ) = j' + q.inv.m := by
    show (j : ℤ) = j' + -q.m
    omega
  have hF' : ∀ p, E p = F p - q.inv.Q p := fun p => by
    show E p = F p - -q.Q p
    rw [hF]; ring
  refine LinearEquiv.finrank_eq (LinearEquiv.ofLinear (mulL q j j' hjj E F hE hF)
    (mulL q.inv j' j hjj' F E hFf hF') (LinearMap.ext fun t => Subtype.ext ?_)
    (LinearMap.ext fun r => Subtype.ext ?_))
  · show mulFun q j E (mulFun q.inv j' F t.1) = t.1
    exact mulFun_left_inv q.inv q j' j hjj' F E hFf hF' (fun p => (neg_neg _).symm)
      (fun p z => (inv_inv _).symm) t.2
  · show mulFun q.inv j' F (mulFun q j E r.1) = r.1
    exact mulFun_left_inv q q.inv j j' hjj E F hE hF (fun p => rfl) (fun p z => rfl) r.2

/-! ## Divisors of nonzero meromorphic differentials -/

theorem order_eq_zero {c : ℂ} {n : ℤ} {u h : ℂ → ℂ} (hu : ContinuousAt u c) (hu0 : u c ≠ 0)
    (hh : ContinuousAt h c) (e : ∀ᶠ w in 𝓝[≠] c, (w - c) ^ n * u w = h w) :
    (n < 0 → False) ∧ (0 < n → h c = 0) := by
  have hsub : Tendsto (fun w : ℂ => w - c) (𝓝[≠] c) (𝓝 0) := by
    have h1 : Tendsto (fun w : ℂ => w - c) (𝓝 c) (𝓝 (c - c)) := tendsto_id.sub_const c
    rw [sub_self] at h1
    exact h1.mono_left nhdsWithin_le_nhds
  have hpow : ∀ k : ℕ, k ≠ 0 → Tendsto (fun w : ℂ => (w - c) ^ k) (𝓝[≠] c) (𝓝 0) := by
    intro k hk
    have := hsub.pow k
    rwa [zero_pow hk] at this
  have hut := hu.tendsto.mono_left (nhdsWithin_le_nhds (s := {c}ᶜ))
  have hht := hh.tendsto.mono_left (nhdsWithin_le_nhds (s := {c}ᶜ))
  constructor
  · intro hn
    obtain ⟨k, hk⟩ : ∃ k : ℕ, n = -(k : ℤ) := ⟨(-n).toNat, by omega⟩
    have h1 : Tendsto u (𝓝[≠] c) (𝓝 (0 * h c)) := by
      refine ((hpow k (by omega)).mul hht).congr' ?_
      filter_upwards [e, self_mem_nhdsWithin] with w hw hne
      have h0 : w - c ≠ 0 := sub_ne_zero.2 hne
      rw [← hw, hk, zpow_neg, zpow_natCast, ← mul_assoc, mul_inv_cancel₀ (pow_ne_zero _ h0),
        one_mul]
    rw [zero_mul] at h1
    exact hu0 (tendsto_nhds_unique hut h1)
  · intro hn
    obtain ⟨k, hk⟩ : ∃ k : ℕ, n = (k : ℤ) := ⟨n.toNat, by omega⟩
    have h1 : Tendsto h (𝓝[≠] c) (𝓝 (0 * u c)) := by
      refine ((hpow k (by omega)).mul hut).congr' ?_
      filter_upwards [e] with w hw
      rw [← hw, hk, zpow_natCast]
    rw [zero_mul] at h1
    exact tendsto_nhds_unique hht h1

omit [IsManifold 𝓘(ℂ, ℂ) ω M] [T2Space M] in
theorem finite_support_of_punctured [CompactSpace M] {Q : M → ℤ}
    (h : ∀ p, ∀ᶠ y in 𝓝[≠] p, Q y = 0) : (Function.support Q).Finite := by
  have h' : ∀ p, ∃ U ∈ 𝓝 p, ∀ y ∈ U, y ≠ p → Q y = 0 := by
    intro p
    obtain ⟨U, hU, hUs⟩ := (eventually_nhdsWithin_iff.1 (h p)).exists_mem
    exact ⟨U, hU, fun y hy hne => hUs y hy hne⟩
  choose U hU hQ using h'
  obtain ⟨t, -, ht⟩ := isCompact_univ.elim_nhds_subcover U (fun p _ => hU p)
  refine t.finite_toSet.subset fun y hy => ?_
  obtain ⟨p, hp, hyp⟩ := mem_iUnion₂.1 (ht (mem_univ y))
  by_contra hne
  exact hy (hQ p y hyp (fun h => hne (h ▸ hp)))

/-- A nonzero meromorphic differential on a compact connected surface has a finite divisor. -/
theorem exists_mero [CompactSpace M] [ConnectedSpace M] (k : ℕ) (Dq : M → ℤ)
    (hDq : (Function.support Dq).Finite) {q : M → ℂ} (hq : q ∈ diffSpace M k Dq) (h0 : q ≠ 0) :
    ∃ μ : Mero M, μ.m = k ∧ (∀ p z, μ.Φ p z = rep k q p z) ∧ ∀ p, -Dq p ≤ μ.Q p := by
  have hexp : ∀ p, ∃ h : ℂ → ℂ, AnalyticAt ℂ h (chartAt ℂ p p) ∧
      (∀ᶠ z in 𝓝 (chartAt ℂ p p), rep k q p z = (z - chartAt ℂ p p) ^ (-Dq p) * h z) :=
    fun p => hq p
  choose h hh he using hexp
  have hdich : ∀ p, (∀ᶠ z in 𝓝 (chartAt ℂ p p), h p z = 0) ∨
      ∀ᶠ z in 𝓝[≠] (chartAt ℂ p p), rep k q p z ≠ 0 := by
    intro p
    rcases (hh p).eventually_eq_zero_or_eventually_ne_zero with h1 | h1
    · exact Or.inl h1
    · refine Or.inr ?_
      filter_upwards [h1, nhdsWithin_le_nhds (he p), self_mem_nhdsWithin] with z a b c
      rw [b]
      exact mul_ne_zero (zpow_ne_zero _ (sub_ne_zero.2 c)) a
  set S : Set M := {p | ∀ᶠ z in 𝓝[≠] (chartAt ℂ p p), rep k q p z = 0} with hS
  have hSo : IsOpen S := by
    rw [isOpen_iff_mem_nhds]
    intro p hp
    have hpun : ∀ᶠ y in 𝓝[≠] p, y ∈ S := by
      filter_upwards [eventually_near p (P := fun z => rep k q p z = 0) hp] with y hy
      show ∀ᶠ w in 𝓝[≠] (chartAt ℂ y y), rep k q y w = 0
      refine nhdsWithin_le_nhds ?_
      filter_upwards [hy.2] with w hw
      rw [rep_trans k q hw.1, hw.2, zero_mul]
    rw [eventually_nhdsWithin_iff] at hpun
    filter_upwards [hpun] with y hy
    by_cases hyp : y = p
    · exact hyp ▸ hp
    · exact hy hyp
  have hSc : IsOpen Sᶜ := by
    rw [isOpen_iff_mem_nhds]
    intro p hp
    have hne : ∀ᶠ z in 𝓝[≠] (chartAt ℂ p p), rep k q p z ≠ 0 := by
      refine (hdich p).resolve_left fun h1 => hp ?_
      show ∀ᶠ z in 𝓝[≠] (chartAt ℂ p p), rep k q p z = 0
      refine nhdsWithin_le_nhds ?_
      filter_upwards [h1, he p] with z a b
      rw [b, a, mul_zero]
    have hpun : ∀ᶠ y in 𝓝[≠] p, y ∈ Sᶜ := by
      filter_upwards [eventually_near p (P := fun z => rep k q p z ≠ 0) hne] with y hy hyS
      have h1 : ∀ᶠ w in 𝓝[≠] (chartAt ℂ y y), False := by
        have hyS' : ∀ᶠ w in 𝓝[≠] (chartAt ℂ y y), rep k q y w = 0 := hyS
        filter_upwards [hyS', nhdsWithin_le_nhds hy.2] with w a b
        rw [rep_trans k q b.1] at a
        exact mul_ne_zero b.2 (pow_ne_zero _ (deriv_tr_ne b.1)) a
      exact (h1.exists).choose_spec
    rw [eventually_nhdsWithin_iff] at hpun
    filter_upwards [hpun] with y hy
    by_cases hyp : y = p
    · exact hyp ▸ hp
    · exact hy hyp
  have hSe : S = ∅ := by
    rcases isClopen_iff.1 (⟨isOpen_compl_iff.1 hSc, hSo⟩ : IsClopen S) with h1 | h1
    · exact h1
    refine absurd (funext fun y => ?_) h0
    have hy0 : y ∈ S := h1 ▸ mem_univ y
    have hy : ∀ᶠ z in 𝓝[≠] (chartAt ℂ y y), rep k q y z = 0 := hy0
    have e1 := (he y).self_of_nhds
    rw [rep_center, sub_self] at e1
    by_cases hD : Dq y = 0
    · have h2 : Tendsto (h y) (𝓝[≠] (chartAt ℂ y y)) (𝓝 0) := by
        refine tendsto_const_nhds.congr' ?_
        filter_upwards [hy, nhdsWithin_le_nhds (he y)] with z a b
        rw [b, hD, neg_zero, zpow_zero, one_mul] at a
        exact a.symm
      have h3 := tendsto_nhds_unique
        ((hh y).continuousAt.tendsto.mono_left nhdsWithin_le_nhds) h2
      rw [e1, h3, mul_zero]
      rfl
    · rw [e1, zero_zpow _ (neg_ne_zero.2 hD), zero_mul]
      rfl
  have hne : ∀ p, ∀ᶠ z in 𝓝[≠] (chartAt ℂ p p), rep k q p z ≠ 0 := by
    intro p
    refine (hdich p).resolve_left fun h1 => ?_
    have hp : p ∈ S := by
      show ∀ᶠ z in 𝓝[≠] (chartAt ℂ p p), rep k q p z = 0
      refine nhdsWithin_le_nhds ?_
      filter_upwards [h1, he p] with z a b
      rw [b, a, mul_zero]
    rw [hSe] at hp
    exact hp
  have hnorm : ∀ p, ∃ n : ℤ, -Dq p ≤ n ∧ ∃ u : ℂ → ℂ, AnalyticAt ℂ u (chartAt ℂ p p) ∧
      u (chartAt ℂ p p) ≠ 0 ∧
      ∀ᶠ z in 𝓝[≠] (chartAt ℂ p p), rep k q p z = (z - chartAt ℂ p p) ^ n * u z := by
    intro p
    have hnz : ¬ ∀ᶠ z in 𝓝 (chartAt ℂ p p), h p z = 0 := by
      intro h1
      have h2 : ∀ᶠ z in 𝓝[≠] (chartAt ℂ p p), False := by
        filter_upwards [hne p, nhdsWithin_le_nhds h1, nhdsWithin_le_nhds (he p)] with z a b c
        exact a (by rw [c, b, mul_zero])
      exact h2.exists.choose_spec
    obtain ⟨n, u, hu, hu0, e⟩ := (hh p).exists_eventuallyEq_pow_smul_nonzero_iff.2 hnz
    refine ⟨n - Dq p, by omega, u, hu, hu0, ?_⟩
    filter_upwards [nhdsWithin_le_nhds (he p), nhdsWithin_le_nhds e, self_mem_nhdsWithin]
      with z a b c
    have h0 : z - chartAt ℂ p p ≠ 0 := sub_ne_zero.2 c
    rw [a, b, smul_eq_mul, show (n : ℤ) - Dq p = -Dq p + n by ring, zpow_add₀ h0, zpow_natCast]
    ring
  choose Q hQ u hu hu0 hn using hnorm
  have hQf : (Function.support Q).Finite := by
    refine finite_support_of_punctured fun p => ?_
    have hP : ∀ᶠ z in 𝓝[≠] (chartAt ℂ p p), rep k q p z ≠ 0 := hne p
    have hclean : ∀ᶠ y in 𝓝[≠] p, Dq y = 0 := by
      have hc : IsClosed (Function.support Dq \ {p}) := (hDq.subset diff_subset).isClosed
      filter_upwards [nhdsWithin_le_nhds (hc.isOpen_compl.mem_nhds fun h => h.2 rfl),
        self_mem_nhdsWithin] with y a b
      by_contra hD
      exact a ⟨hD, b⟩
    filter_upwards [eventually_near p (P := fun z => rep k q p z ≠ 0) hP, hclean] with y hy hD
    have hnz : rep k q y (chartAt ℂ y y) ≠ 0 := by
      have h1 := hy.2.self_of_nhds
      rw [rep_trans k q h1.1]
      exact mul_ne_zero h1.2 (pow_ne_zero _ (deriv_tr_ne h1.1))
    have e1 : ∀ᶠ z in 𝓝 (chartAt ℂ y y), rep k q y z = h y z := by
      filter_upwards [he y] with z hz
      rw [hz, hD, neg_zero, zpow_zero, one_mul]
    have hh0 : h y (chartAt ℂ y y) ≠ 0 := by rwa [← e1.self_of_nhds]
    have e2 : ∀ᶠ z in 𝓝[≠] (chartAt ℂ y y), (z - chartAt ℂ y y) ^ Q y * u y z = h y z := by
      filter_upwards [hn y, nhdsWithin_le_nhds e1] with z a b
      rw [← a, b]
    have h2 := order_eq_zero (hu y).continuousAt (hu0 y) (hh y).continuousAt e2
    rcases lt_trichotomy (Q y) 0 with h3 | h3 | h3
    · exact (h2.1 h3).elim
    · exact h3
    · exact absurd (h2.2 h3) hh0
  exact ⟨⟨k, fun p z => rep k q p z, Q, hQf,
    fun p y w hw => by rw [zpow_natCast]; exact rep_trans k q hw,
    fun p => ⟨u p, hu p, hu0 p, hn p⟩⟩, rfl, fun _ _ => rfl, hQ⟩

/-! ## Degrees -/

variable [CompactSpace M] [ConnectedSpace M]

/-- The degree of a finitely supported divisor. -/
def deg (Q : M → ℤ) (h : (Function.support Q).Finite) : ℤ :=
  (Finsupp.ofSupportFinite Q h).sum fun _ m => m

theorem rr (D : M → ℤ) (hD : (Function.support D).Finite) :
    (Module.finrank ℂ (diffSpace M 0 D) : ℤ) - Module.finrank ℂ (diffSpace M 1 (fun p => -D p)) =
      deg D hD + 1 - Module.finrank ℂ (diffSpace M 1 (0 : M → ℤ)) := by
  have h := (riemannRoch M (Finsupp.ofSupportFinite D hD)).2.2.2
  simpa only [Finsupp.ofSupportFinite_coe] using h

theorem one_finrank : Module.finrank ℂ (diffSpace M 0 (0 : M → ℤ)) = 1 :=
  (riemannRoch_base M).2.1

theorem supp_zero : (Function.support (0 : M → ℤ)).Finite := by
  simp

/-- The canonical divisor has degree `2g - 2`. -/
theorem deg_canonical (μ : Mero M) (hμ : μ.m = 1) :
    deg μ.Q μ.fin = 2 * (Module.finrank ℂ (diffSpace M 1 (0 : M → ℤ)) : ℤ) - 2 := by
  have hjj : ((1 : ℕ) : ℤ) = ((0 : ℕ) : ℤ) + μ.m := by rw [hμ]; norm_num
  have h1 : Module.finrank ℂ (diffSpace M 0 μ.Q) = Module.finrank ℂ (diffSpace M 1 (0 : M → ℤ)) :=
    finrank_mul μ 0 1 hjj μ.Q 0 μ.fin (fun p => by simp)
  have h2 : Module.finrank ℂ (diffSpace M 0 (0 : M → ℤ)) =
      Module.finrank ℂ (diffSpace M 1 (fun p => -μ.Q p)) :=
    finrank_mul μ 0 1 hjj 0 (fun p => -μ.Q p) supp_zero (fun p => by simp)
  have h3 := rr μ.Q μ.fin
  rw [h1, ← h2, one_finrank] at h3
  push_cast at h3
  omega

/-- A nonzero meromorphic function has as many zeros as poles. -/
theorem deg_function (μ : Mero M) (hμ : μ.m = 0) : deg μ.Q μ.fin = 0 := by
  have h1 : Module.finrank ℂ (diffSpace M 0 μ.Q) = Module.finrank ℂ (diffSpace M 0 (0 : M → ℤ)) :=
    finrank_mul μ 0 0 (by rw [hμ]; norm_num) μ.Q 0 μ.fin (fun p => by simp)
  have h2 : Module.finrank ℂ (diffSpace M 1 (0 : M → ℤ)) =
      Module.finrank ℂ (diffSpace M 1 (fun p => -μ.Q p)) :=
    finrank_mul μ 1 1 (by rw [hμ]; norm_num) 0 (fun p => -μ.Q p) supp_zero (fun p => by simp)
  have h3 := rr μ.Q μ.fin
  rw [h1, ← h2, one_finrank] at h3
  push_cast at h3
  omega

/-- A nonzero meromorphic `1`-form exists. -/
theorem exists_form : ∃ (Dw : M → ℤ) (w : M → ℂ), (Function.support Dw).Finite ∧
    w ∈ diffSpace M 1 Dw ∧ w ≠ 0 := by
  obtain ⟨p0⟩ := (inferInstance : Nonempty M)
  set D : M →₀ ℤ := Finsupp.single p0 (-2) with hD
  obtain ⟨-, f1, -, e⟩ := riemannRoch M D
  have hsum : D.sum (fun _ m => m) = -2 := by
    rw [hD, Finsupp.sum_single_index rfl]
  rw [hsum] at e
  have hpos : 0 < Module.finrank ℂ (diffSpace M 1 (fun p => -D p)) := by omega
  have := Module.nontrivial_of_finrank_pos hpos
  obtain ⟨w, hw⟩ := exists_ne (0 : diffSpace M 1 (fun p => -D p))
  refine ⟨fun p => -D p, w.1, ?_, w.2, fun h => hw (Subtype.ext h)⟩
  refine D.support.finite_toSet.subset fun p hp => ?_
  rw [Finset.mem_coe, Finsupp.mem_support_iff]
  intro h
  exact hp (by simp [h])

/-- The dimension of the space dual to `H¹(T(-S))`. -/
theorem finrank_dual (μ : Mero M) (hμ : μ.m = 1) (S : M → ℤ) (hS : (Function.support S).Finite)
    (hS0 : ∀ p, 0 ≤ S p) (hpos : 0 < 2 * (Module.finrank ℂ (diffSpace M 1 (0 : M → ℤ)) : ℤ) - 2
      + deg S hS) (D : M → ℤ) (hD : ∀ p, D p = -(μ.Q p + S p))
    (hDf : (Function.support D).Finite) :
    FiniteDimensional ℂ (diffSpace M 1 (fun p => -D p)) ∧
      (Module.finrank ℂ (diffSpace M 1 (fun p => -D p)) : ℤ) =
        3 * (Module.finrank ℂ (diffSpace M 1 (0 : M → ℤ)) : ℤ) - 3 + deg S hS := by
  have hdeg : deg D hDf = -(deg μ.Q μ.fin + deg S hS) := by
    have h : Finsupp.ofSupportFinite D hDf =
        -(Finsupp.ofSupportFinite μ.Q μ.fin + Finsupp.ofSupportFinite S hS) := by
      ext p
      simp only [Finsupp.coe_neg, Finsupp.coe_add, Pi.neg_apply, Pi.add_apply,
        Finsupp.ofSupportFinite_coe]
      exact hD p
    unfold deg
    rw [h, Finsupp.sum_neg_index (fun _ => rfl),
      Finsupp.sum_add_index' (fun _ => neg_zero) (fun _ _ _ => neg_add _ _)]
    simp only [Finsupp.sum, Finset.sum_neg_distrib]
    ring
  have hl : Module.finrank ℂ (diffSpace M 0 D) = 0 := by
    have hbot : diffSpace M 0 D = ⊥ := by
      rw [Submodule.eq_bot_iff]
      intro f hf
      by_contra h0
      obtain ⟨ν, hν, -, hge⟩ := exists_mero 0 D hDf hf h0
      have h1 := deg_function ν (by simpa using hν)
      have h2 : -deg D hDf ≤ deg ν.Q ν.fin := by
        have h3 : 0 ≤ (Finsupp.ofSupportFinite ν.Q ν.fin + Finsupp.ofSupportFinite D hDf).sum
            fun _ m => m := by
          unfold Finsupp.sum
          refine Finset.sum_nonneg fun p _ => ?_
          have := hge p
          simp only [Finsupp.coe_add, Pi.add_apply, Finsupp.ofSupportFinite_coe]
          omega
        rw [Finsupp.sum_add_index' (fun _ => rfl) (fun _ _ _ => rfl)] at h3
        unfold deg
        omega
      rw [hdeg, deg_canonical μ hμ] at h2
      omega
    rw [hbot]
    exact finrank_bot ℂ (M → ℂ)
  have h := rr D hDf
  rw [hl, hdeg, deg_canonical μ hμ] at h
  refine ⟨?_, by push_cast at h; omega⟩
  have h2 := (riemannRoch M (Finsupp.ofSupportFinite D hDf)).2.1
  simpa only [Finsupp.ofSupportFinite_coe] using h2

end ImplicitAtlas.Full.DM.Impl.Universality.VectorH1
