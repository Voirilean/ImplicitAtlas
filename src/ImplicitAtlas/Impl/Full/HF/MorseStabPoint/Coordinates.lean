import Mathlib

/-! Real coordinates for the rank-one foliation in Pardon, Lemma 10.6.4. -/
noncomputable section
open scoped Classical Manifold Topology ContDiff
open Filter Set
namespace ImplicitAtlas.Full.HF.MorseStabPoint

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]

theorem cexpand (z : ℂ) : z = z.re • (1 : ℂ) + z.im • Complex.I := by
  simp [Complex.real_smul]

theorem coord_inj (D : ℂ →L[ℝ] ℝ) (h : D Complex.I ≠ 0) :
    Function.Injective (D.prod Complex.reCLM) := by
  intro x y he
  have h₁ : D x = D y := congrArg Prod.fst he
  have h₂ : x.re = y.re := congrArg Prod.snd he
  have hf (z : ℂ) : D z = z.re * D 1 + z.im * D Complex.I := by
    conv => lhs; rw [cexpand z, map_add, map_smul, map_smul, smul_eq_mul, smul_eq_mul]
  rw [hf x, hf y, h₂] at h₁
  exact Complex.ext h₂ (mul_right_cancel₀ h (add_left_cancel h₁))

theorem rank_kernel (A : ℂ →L[ℝ] E) (L : E →L[ℝ] ℝ)
    (h : ¬ Function.Injective A) (hn : L (A Complex.I) ≠ 0)
    (w : ℂ) (hw : L (A w) = 0) : A w = 0 := by
  unfold Function.Injective at h
  push_neg at h
  obtain ⟨x, y, hxy, ne⟩ := h
  let v := x - y
  have hv : A v = 0 := by simp [v, hxy]
  have hinj := coord_inj (L.comp A) hn
  have hv' : v.re ≠ 0 := by
    intro e
    apply sub_ne_zero.mpr ne
    apply hinj
    change (L (A v), v.re) = (L (A 0), (0 : ℂ).re)
    simp only [hv, e, map_zero, Complex.zero_re]
  have he : w = (w.re / v.re) • v := by
    apply hinj
    change (L (A w), w.re) = (L (A ((w.re / v.re) • v)), Complex.re ((w.re / v.re) • v))
    rw [hw, map_smul, hv, smul_zero, map_zero, Complex.smul_re, smul_eq_mul,
      div_mul_cancel₀ _ hv']
  rw [he, map_smul, hv, smul_zero]

theorem coords {q : ℂ → ℝ} {z : ℂ} (hq : ContDiffAt ℝ 1 q z)
    (hne : fderiv ℝ q z Complex.I ≠ 0) :
    ∃ g : ℝ × ℝ → ℂ, ContDiffAt ℝ 1 g (q z, z.re) ∧
      (∀ᶠ w in 𝓝 z, g (q w,w.re) = w) ∧
      (∀ᶠ y in 𝓝 (q z,z.re), (q (g y), (g y).re) = y) := by
  let F := fun w : ℂ => (q w, w.re)
  let A := (fderiv ℝ q z).prod Complex.reCLM
  have hi : Function.Injective A := coord_inj _ hne
  have hs : Function.Surjective A := by
    apply (LinearMap.injective_iff_surjective_of_finrank_eq_finrank
      (f := A.toLinearMap) _).mp hi
    simp [Complex.finrank_real_complex, Module.finrank_prod]
  let B := (LinearEquiv.ofBijective A.toLinearMap ⟨hi, hs⟩).toContinuousLinearEquiv
  have hd : HasFDerivAt F (B : ℂ →L[ℝ] ℝ × ℝ) z :=
    (hq.differentiableAt le_rfl).hasFDerivAt.prod Complex.reCLM.hasFDerivAt
  have hf : ContDiffAt ℝ 1 F z := hq.prod Complex.reCLM.contDiff.contDiffAt
  have h := hf.hasStrictFDerivAt' hd le_rfl
  exact ⟨hf.localInverse hd le_rfl, hf.to_localInverse hd le_rfl,
    h.eventually_left_inverse, h.eventually_right_inverse⟩

theorem const_ball {f : ℝ → E} {s r : ℝ}
    (h : ∀ t ∈ Metric.ball s r, HasFDerivAt f (0 : ℝ →L[ℝ] E) t)
    {a b : ℝ} (ha : a ∈ Metric.ball s r) (hb : b ∈ Metric.ball s r) : f a = f b := by
  refine (convex_ball s r).is_const_of_fderivWithin_eq_zero (𝕜 := ℝ)
    (fun t ht => (h t ht).differentiableAt.differentiableWithinAt) (fun t ht => ?_) ha hb
  rw [fderivWithin_of_isOpen Metric.isOpen_ball ht, (h t ht).fderiv]

/-- Rank one makes the map constant on each slice of the coordinate box. -/
theorem factor {v : ℂ → E} {z : ℂ} (L : E →L[ℝ] ℝ)
    (hv : ContDiffAt ℝ 1 v z)
    (hr : ∀ᶠ w in 𝓝 z, ¬ Function.Injective (fderiv ℝ v w))
    {q : ℂ → ℝ} (hq : q = L ∘ v) (hne : fderiv ℝ q z Complex.I ≠ 0)
    {g : ℝ × ℝ → ℂ} (hg : ContDiffAt ℝ 1 g (q z, z.re))
    (hl : ∀ᶠ w in 𝓝 z, g (q w,w.re) = w)
    (hi : ∀ᶠ y in 𝓝 (q z,z.re), (q (g y), (g y).re) = y) :
    ∀ᶠ w in 𝓝 z, v w = v (g (q w,z.re)) := by
  have hc : ContDiffAt ℝ 1 q z := by rw [hq]; exact L.contDiff.contDiffAt.comp z hv
  have ht : Tendsto g (𝓝 (q z,z.re)) (𝓝 z) := by
    convert hg.continuousAt.tendsto using 2
    exact hl.self_of_nhds.symm
  have hn : ∀ᶠ w in 𝓝 z, fderiv ℝ q w Complex.I ≠ 0 :=
    by
      have hc' : ContinuousAt (fun w => fderiv ℝ q w Complex.I) z :=
        (ContinuousLinearMap.apply ℝ ℝ Complex.I).continuous.continuousAt.comp
          (hc.fderiv_right (m := 0) (by simp)).continuousAt
      exact hc'.eventually_ne hne
  have hy : ∀ᶠ y in 𝓝 (q z,z.re),
      HasFDerivAt (fun t : ℝ => v (g (y.1,t))) (0 : ℝ →L[ℝ] E) y.2 := by
    filter_upwards [hg.eventually (by simp), ht.eventually (hv.eventually (by simp)),
      ht.eventually hr, ht.eventually hn, eventually_eventually_nhds.mpr hi] with y dy dv hR hN hI
    let b := fun t : ℝ => (y.1,t)
    have db : DifferentiableAt ℝ b y.2 := (differentiableAt_const _).prod differentiableAt_id
    have dg : DifferentiableAt ℝ (g ∘ b) y.2 := (dy.differentiableAt le_rfl).comp _ db
    have dV := (dv.differentiableAt le_rfl).hasFDerivAt
    have dQ : HasFDerivAt q (L.comp (fderiv ℝ v (g y))) (g y) := by
      rw [hq]; exact L.hasFDerivAt.comp _ dV
    have hconst : q ∘ (g ∘ b) =ᶠ[𝓝 y.2] (fun _ => y.1) := by
      filter_upwards [db.continuousAt.eventually hI] with t ht'
      exact congrArg Prod.fst ht'
    have dz := (dQ.comp y.2 dg.hasFDerivAt).congr_of_eventuallyEq hconst.symm
    have hzero := dz.unique (hasFDerivAt_const y.1 y.2)
    have hmap := dV.comp y.2 dg.hasFDerivAt
    have hcomp : (fderiv ℝ v (g y)).comp (fderiv ℝ (g ∘ b) y.2) = 0 := by
      apply ContinuousLinearMap.ext
      intro r
      exact rank_kernel _ L hR (by rwa [dQ.fderiv] at hN) _ (DFunLike.congr_fun hzero r)
    rw [hcomp] at hmap
    exact hmap
  obtain ⟨r, hr', hball⟩ := Metric.eventually_nhds_iff.mp hy
  filter_upwards [hl, (hc.continuousAt.prod Complex.continuous_re.continuousAt).eventually
    (Metric.ball_mem_nhds (q z,z.re) hr')] with w hw hw'
  have hw'' : dist (q w) (q z) < r ∧ dist w.re z.re < r := max_lt_iff.mp hw'
  calc
    _ = v (g (q w,w.re)) := by rw [hw]
    _ = _ := const_ball (f := fun t => v (g (q w,t)))
      (fun t ht' => @hball (q w,t) (max_lt hw''.1 ht')) hw''.2 (Metric.mem_ball_self hr')

/-! ### Parametrizing a straight leaf -/

/-- The inverse-coordinate parametrization has constant velocity on a fibre
when the transverse differential is fixed there. -/
theorem straight {q : ℂ → ℝ} {z v : ℂ} (hq : ContDiffAt ℝ 1 q z)
    (hne : fderiv ℝ q z Complex.I ≠ 0) (hv : fderiv ℝ q z v = 0) (hv' : v.re = 1)
    {g : ℝ × ℝ → ℂ} (hg : ContDiffAt ℝ 1 g (q z,z.re))
    (hl : g (q z,z.re) = z)
    (hi : ∀ᶠ y in 𝓝 (q z,z.re), (q (g y), (g y).re) = y)
    (hd : ∀ᶠ w in 𝓝 z, q w = q z → fderiv ℝ q w = fderiv ℝ q z) :
    ∀ᶠ r : ℝ in 𝓝 0, q (z + r • v) = q z := by
  let b := fun r : ℝ => (q z, z.re + r)
  let p := g ∘ b
  have hb : Tendsto b (𝓝 0) (𝓝 (q z,z.re)) := by
    have hc : Continuous b := by unfold b; fun_prop
    simpa [b] using hc.continuousAt (x := 0) |>.tendsto
  have hp : Tendsto p (𝓝 0) (𝓝 z) := by
    have h := hg.continuousAt.tendsto.comp hb
    rw [hl] at h
    exact h
  have ht : ∀ᶠ r : ℝ in 𝓝 0, HasDerivAt p v r := by
    filter_upwards [hb.eventually (hg.eventually (by simp)), hp.eventually (hq.eventually (by simp)),
      hb.eventually (eventually_eventually_nhds.mpr hi), hp.eventually hd] with r hg' hq' hi' hd'
    have db : DifferentiableAt ℝ b r := by unfold b; fun_prop
    have dp : DifferentiableAt ℝ p r := (hg'.differentiableAt le_rfl).comp r db
    have he : ∀ᶠ t in 𝓝 r, (q (p t), (p t).re) = b t := db.continuousAt.eventually hi'
    have eq₁ : q ∘ p =ᶠ[𝓝 r] fun _ => q z := he.mono fun _ e => congrArg Prod.fst e
    have eq₂ : Complex.re ∘ p =ᶠ[𝓝 r] fun t => z.re + t := he.mono fun _ e => congrArg Prod.snd e
    have h1 := ((hq'.differentiableAt le_rfl).hasFDerivAt.comp_hasDerivAt r dp.hasDerivAt).unique
      ((hasDerivAt_const r (q z)).congr_of_eventuallyEq eq₁)
    have h2 := (Complex.reCLM.hasFDerivAt.comp_hasDerivAt r dp.hasDerivAt).unique
      (((hasDerivAt_id' r).const_add z.re).congr_of_eventuallyEq eq₂)
    have heq : deriv p r = v := by
      apply coord_inj _ hne
      change (fderiv ℝ q z (deriv p r), (deriv p r).re) = (fderiv ℝ q z v, v.re)
      rw [hv, hv', ← hd' eq₁.self_of_nhds, h1]
      exact Prod.ext rfl h2
    exact heq ▸ dp.hasDerivAt
  obtain ⟨ρ,hρ,hball⟩ := Metric.eventually_nhds_iff.mp ht
  filter_upwards [Metric.ball_mem_nhds (0:ℝ) hρ, hb.eventually hi] with r hr he
  have hconst : p r - r • v = p 0 - (0:ℝ) • v := by
    refine const_ball (f := fun t => p t - t • v) ?_ hr (Metric.mem_ball_self hρ)
    intro t ht'
    have d := (hball ht').sub ((hasDerivAt_id' t).smul_const v)
    have e := d.hasFDerivAt
    simp only [one_smul, sub_self] at e
    convert e using 1
    apply ContinuousLinearMap.ext
    intro a
    simp
  have hp0 : p 0 = z := by simp [p,b,hl]
  rw [hp0, zero_smul, sub_zero] at hconst
  rw [← sub_eq_iff_eq_add.mp hconst]
  exact congrArg Prod.fst he

/-- A nonzero tangent and its image under an almost complex structure
determine the two real coefficients in (10.6.3). -/
theorem independent (J : E →L[ℝ] E) (hsq : ∀ v, J (J v) = -v)
    {a : E} (ha : a ≠ 0) {s t : ℝ} (he : s • J a = t • a) : s = 0 ∧ t = 0 := by
  have hh := congrArg J he
  rw [map_smul, hsq, smul_neg, map_smul] at hh
  have hz : (s ^ 2 + t ^ 2) • a = 0 := by
    rw [add_smul, sq, sq, mul_smul, mul_smul, ← he, smul_comm t s, ← hh, smul_neg, add_neg_cancel]
  have h := (smul_eq_zero.mp hz).resolve_right ha
  constructor <;> nlinarith [sq_nonneg s, sq_nonneg t]

theorem determine (J : E →L[ℝ] E) (hsq : ∀ v, J (J v) = -v)
    {a : E} (ha : a ≠ 0) (D D' : ℂ →L[ℝ] ℝ)
    (h : D 1 • J a - D Complex.I • a = D' 1 • J a - D' Complex.I • a) :
    D = D' := by
  have he : (D 1 - D' 1) • J a = (D Complex.I - D' Complex.I) • a := by
    rw [sub_smul, sub_smul]
    rw [sub_eq_iff_eq_add] at h
    rw [h]
    abel
  obtain ⟨h1,hI⟩ := independent J hsq ha he
  ext w
  rw [cexpand w, map_add, map_add, map_smul, map_smul, map_smul, map_smul,
    sub_eq_zero.mp h1, sub_eq_zero.mp hI]

/-! The foliation on the regular set of a rank-one autonomous cylinder. -/
set_option maxHeartbeats 1000000
variable {X : Type} [TopologicalSpace X] [ChartedSpace E X] [IsManifold 𝓘(ℝ, E) ∞ X]
local notation "Ic" => 𝓘(ℝ, ℂ)
local notation "Ix" => 𝓘(ℝ, E)


omit [IsManifold 𝓘(ℝ, E) ∞ X] in
theorem chart_smooth {u : ℂ → X} {z : ℂ} (hu : ContMDiffAt Ic Ix ∞ u z) :
    ContDiffAt ℝ 1 (chartAt E (u z) ∘ u) z := by
  have h := (contMDiffAt_iff.mp hu).2
  simp only [modelWithCornersSelf_coe, Set.range_id, contDiffWithinAt_univ] at h
  exact h.of_le (by simp)

omit [IsManifold 𝓘(ℝ, E) ∞ X] in
theorem chart_deriv {u : ℂ → X} {z : ℂ} (hu : MDifferentiableAt Ic Ix u z) :
    (mfderiv Ic Ix u z : ℂ →L[ℝ] E) = fderiv ℝ (chartAt E (u z) ∘ u) z := by
  unfold mfderiv
  rw [if_pos hu]
  simp only [modelWithCornersSelf_coe, Set.range_id, fderivWithin_univ]
  rfl

theorem chart_rank {u : ℂ → X} (hu : ContMDiff Ic Ix ∞ u)
    (hr : ∀ w, ¬ Function.Injective (mfderiv Ic Ix u w)) (z : ℂ) :
    ∀ᶠ w in 𝓝 z, ¬ Function.Injective (fderiv ℝ (chartAt E (u z) ∘ u) w) := by
  let c := chartAt E (u z)
  filter_upwards [hu.continuous.continuousAt.eventually
    (c.open_source.eventually_mem (mem_chart_source E (u z)))] with w hw
  have hd : MDifferentiableAt Ix Ix c (u w) :=
    mdifferentiableAt_atlas (chart_mem_atlas E (u z)) hw
  have h := mfderiv_comp w hd ((hu w).mdifferentiableAt (by simp))
  rw [mfderiv_eq_fderiv] at h
  rw [h]
  exact fun hi => hr w (fun _ _ he => hi (congrArg (mfderiv Ix Ix c (u w)) he))

def du (u : ℂ → X) (w : ℂ) : ℂ →L[ℝ] E := mfderiv Ic Ix u w

/-- Local version of (10.6.3). The scalar coordinate is a projection of a target
chart. The Floer equation then fixes both of its partial derivatives on a fibre. -/
theorem leaf_local {u : ℂ → X} (hu : ContMDiff Ic Ix ∞ u)
    (hr : ∀ w, ¬ Function.Injective (mfderiv Ic Ix u w))
    (J : X → E →L[ℝ] E) (hsq : ∀ x a, J x (J x a) = -a) (B : X → E)
    (he : ∀ w, J (u w) (du u w (1 : ℂ)) - du u w Complex.I = B (u w))
    {z : ℂ} (L : E →L[ℝ] ℝ) {q : ℂ → ℝ} (hq : q = L ∘ (chartAt E (u z) ∘ u))
    (hn : fderiv ℝ q z Complex.I ≠ 0)
    (v : ℂ) (hv : fderiv ℝ q z v = 0) (hv' : v.re = 1) :
    ∀ᶠ r : ℝ in 𝓝 0, u (z + r • v) = u z ∧ fderiv ℝ q (z + r • v) = fderiv ℝ q z := by
  have hc : ContDiffAt ℝ 1 q z := by
    rw [hq]; exact L.contDiff.contDiffAt.comp z (chart_smooth (hu z))
  obtain ⟨g,hg,hl,hi⟩ := coords hc hn
  let b := fun t : ℝ => (t,z.re)
  let φ := u ∘ (g ∘ b)
  have hgz : g (q z, z.re) = z := hl.self_of_nhds
  have dφ : MDifferentiableAt 𝓘(ℝ, ℝ) Ix φ (q z) := by
    have db : DifferentiableAt ℝ b (q z) := by unfold b; fun_prop
    have dg : DifferentiableAt ℝ (g ∘ b) (q z) :=
      DifferentiableAt.comp (f := b) (q z) (hg.differentiableAt le_rfl) db
    exact ((hu _).mdifferentiableAt (by simp)).comp (q z) dg.mdifferentiableAt
  have hf : u =ᶠ[𝓝 z] φ ∘ q := by
    let c := chartAt E (u z)
    have ht : Tendsto (g ∘ b ∘ q) (𝓝 z) (𝓝 z) := by
      have hb : Tendsto (b ∘ q) (𝓝 z) (𝓝 (q z,z.re)) :=
        (hc.continuousAt.prod (continuousAt_const (y := z.re))).tendsto
      have h := hg.continuousAt.tendsto.comp hb
      rw [hgz] at h
      exact h
    have hs := hu.continuous.continuousAt.eventually
      (c.open_source.eventually_mem (mem_chart_source E (u z)))
    filter_upwards [factor L (chart_smooth (hu z)) (chart_rank hu hr z) hq hn hg hl hi,
      hs, ht.eventually hs] with w hw hw₁ hw₂
    exact c.injOn hw₁ hw₂ hw
  let a : E := mfderiv 𝓘(ℝ, ℝ) Ix φ (q z) (1 : ℝ)
  have hdf : ∀ᶠ w in 𝓝 z, q w = q z → u w = u z ∧
      ∀ t : ℂ, du u w t = fderiv ℝ q w t • a := by
    filter_upwards [hc.eventually (by simp), eventually_eventually_nhds.mpr hf] with w hw hfw
    intro e
    refine ⟨hfw.self_of_nhds.trans ((congrArg φ e).trans hf.self_of_nhds.symm), ?_⟩
    intro t
    have hφ : MDifferentiableAt 𝓘(ℝ, ℝ) Ix φ (q w) := by rwa [e]
    have hcomp := mfderiv_comp w hφ ((hw.differentiableAt le_rfl).mdifferentiableAt)
    rw [mfderiv_eq_fderiv] at hcomp
    have hh : u =ᶠ[𝓝 w] φ ∘ q := hfw
    unfold du
    rw [hh.mfderiv_eq, hcomp]
    let A : ℝ →L[ℝ] E := mfderiv 𝓘(ℝ, ℝ) Ix φ (q w)
    change A (fderiv ℝ q w t) = _
    have hA : A 1 = a := by unfold A a; rw [e]; rfl
    rw [← hA, ← map_smul, smul_eq_mul, mul_one]
  have ha : a ≠ 0 := by
    intro h
    have hz := (hdf.self_of_nhds rfl).2 Complex.I
    unfold du at hz
    rw [h, smul_zero, chart_deriv ((hu z).mdifferentiableAt (by simp))] at hz
    apply hn
    rw [hq, fderiv_comp _ L.differentiableAt ((chart_smooth (hu z)).differentiableAt le_rfl),
      L.fderiv, ContinuousLinearMap.comp_apply]
    exact (congrArg L hz).trans (map_zero _)
  have hs : ∀ᶠ w in 𝓝 z, q w = q z → fderiv ℝ q w = fderiv ℝ q z := by
    have he' (w : ℂ) (e : u w = u z)
        (d : ∀ t : ℂ, du u w t = fderiv ℝ q w t • a) :
        fderiv ℝ q w 1 • J (u z) a - fderiv ℝ q w Complex.I • a = B (u z) := by
      have h := he w
      rw [d, d, map_smul, e] at h
      exact h
    filter_upwards [hdf] with w hw
    intro e
    exact determine (J (u z)) (hsq _) ha _ _
      ((he' w (hw e).1 (hw e).2).trans (he' z rfl (hdf.self_of_nhds rfl).2).symm)
  have ht : Tendsto (fun r : ℝ => z + r • v) (𝓝 0) (𝓝 z) := by
    simpa using ((continuous_const.add (continuous_id.smul continuous_const) :
      Continuous (fun r : ℝ => z + r • v)).tendsto 0)
  filter_upwards [straight hc hn hv hv' hg hgz hi hs, ht.eventually hdf, ht.eventually hs]
    with r hr hd he'
  exact ⟨(hd hr).1, he' hr⟩

/-! ### Continuation along the cylinder -/
variable [T2Space X]

/-- The leaf cannot stop at a finite point. At such a point both the map
and the transverse differential still have their original values. -/
theorem complete_leaf {u : ℂ → X} (hu : ContMDiff Ic Ix ∞ u)
    (hr : ∀ w, ¬ Function.Injective (mfderiv Ic Ix u w))
    (J : X → E →L[ℝ] E) (hsq : ∀ x a, J x (J x a) = -a) (B : X → E)
    (he : ∀ w, J (u w) (du u w (1 : ℂ)) - du u w Complex.I = B (u w))
    {z : ℂ} (hn : mfderiv Ic Ix u z Complex.I ≠ 0) :
    ∃ v : ℂ, v.re = 1 ∧ ∀ r : ℝ, u (z + r • v) = u z := by
  let f := chartAt E (u z) ∘ u
  have hd : fderiv ℝ f z Complex.I ≠ 0 := by
    rw [chart_deriv ((hu z).mdifferentiableAt (by simp))] at hn
    exact hn
  obtain ⟨L, _, hL⟩ := exists_dual_vector ℝ _ hd
  let q := L ∘ f
  let D := fderiv ℝ q z
  have hD : D Complex.I ≠ 0 := by
    unfold D q
    rw [fderiv_comp _ L.differentiableAt ((chart_smooth (hu z)).differentiableAt le_rfl),
      L.fderiv, ContinuousLinearMap.comp_apply, hL]
    simpa using (norm_ne_zero_iff.mpr hd)
  let v := (1 : ℂ) - (D 1 / D Complex.I) • Complex.I
  have hv : D v = 0 := by
    rw [show v = (1:ℂ) - (D 1 / D Complex.I) • Complex.I from rfl, map_sub, map_smul, smul_eq_mul, div_mul_cancel₀ _ hD, sub_self]
  have hv' : v.re = 1 := by simp [v,Complex.smul_re]
  let p := fun r : ℝ => z + r • v
  have cp : Continuous p := by unfold p; fun_prop
  let A := {r : ℝ | u (p r) = u z ∧ fderiv ℝ q (p r) = D}
  have ho : IsOpen A := by
    refine isOpen_iff_mem_nhds.mpr fun r hr' => ?_
    obtain ⟨hu',hd'⟩ := (show u (p r) = u z ∧ fderiv ℝ q (p r) = D from hr')
    have hl := leaf_local hu hr J hsq B he (z := p r) L
      (q := q) (by rw [hu']) (by rw [hd']; exact hD) v (by rw [hd']; exact hv) hv'
    have hsub : Tendsto (fun t : ℝ => t - r) (𝓝 r) (𝓝 0) := by
      simpa using (continuous_id.sub continuous_const : Continuous (fun t : ℝ => t - r)).tendsto r
    filter_upwards [hsub.eventually hl] with t ht
    have hpt : p r + (t - r) • v = p t := by simp only [p,sub_smul]; abel
    rw [hpt] at ht
    exact ⟨ht.1.trans hu', ht.2.trans hd'⟩
  have hc : IsClosed A := by
    refine isClosed_of_closure_subset fun r hr' => ?_
    have hf := mem_closure_iff_frequently.mp hr'
    have hu' : u (p r) = u z :=
      tendsto_nhds_unique_of_frequently_eq ((hu.continuous.comp cp).tendsto r)
        tendsto_const_nhds (hf.mono fun _ h => h.1)
    have hq : ContDiffAt ℝ 1 q (p r) := by
      unfold q f
      rw [← hu']
      exact L.contDiff.contDiffAt.comp _ (chart_smooth (hu _))
    exact ⟨hu', tendsto_nhds_unique_of_frequently_eq
      ((hq.fderiv_right (m := 0) (by simp)).continuousAt.tendsto.comp (cp.tendsto r))
      tendsto_const_nhds (hf.mono fun _ h => h.2)⟩
  have hall : A = Set.univ := (show IsClopen A from ⟨hc,ho⟩).eq_univ
    ⟨0, by simp [A,p,D]⟩
  exact ⟨v,hv',fun t => (show t ∈ A by rw [hall]; trivial).1⟩

omit [T2Space X] in
theorem direction_open {u : ℂ → X} {z : ℂ} (hu : ContMDiffAt Ic Ix ∞ u z)
    (hu' : ∀ᶠ w in 𝓝 z, MDifferentiableAt Ic Ix u w)
    {a : ℂ} (hn : mfderiv Ic Ix u z a ≠ 0) :
    ∀ᶠ w in 𝓝 z, mfderiv Ic Ix u w a ≠ 0 := by
  let c := chartAt E (u z)
  have hc : ContinuousAt (fun w => fderiv ℝ (c ∘ u) w a) z :=
    (ContinuousLinearMap.apply ℝ E a).continuous.continuousAt.comp
      ((chart_smooth hu).fderiv_right (m := 0) (by simp)).continuousAt
  have hn' : fderiv ℝ (c ∘ u) z a ≠ 0 := by
    rw [chart_deriv (hu.mdifferentiableAt (by simp))] at hn
    exact hn
  filter_upwards [hu', hc.eventually_ne hn', hu.continuousAt.eventually
    (c.open_source.eventually_mem (mem_chart_source E (u z)))] with w dw hw cw
  have hd : MDifferentiableAt Ix Ix c (u w) :=
    mdifferentiableAt_atlas (chart_mem_atlas E (u z)) cw
  intro h
  have he := mfderiv_comp w hd dw
  rw [mfderiv_eq_fderiv] at he
  apply hw
  rw [he]
  exact (congrArg (mfderiv Ix Ix c (u w)) h).trans (map_zero _)

theorem angular_zero {u : ℂ → X} (hu : ContMDiff Ic Ix ∞ u)
    (hr : ∀ w, ¬ Function.Injective (mfderiv Ic Ix u w))
    (J : X → E →L[ℝ] E) (hsq : ∀ x a, J x (J x a) = -a) (B : X → E)
    (he : ∀ w, J (u w) (du u w (1 : ℂ)) - du u w Complex.I = B (u w))
    (y : X) (ht : ∀ z v : ℂ, v.re = 1 → Tendsto (fun r : ℝ => u (z + r • v)) atTop (𝓝 y))
    (z : ℂ) : mfderiv Ic Ix u z Complex.I = 0 := by
  by_contra hn
  have hf : u =ᶠ[𝓝 z] fun _ => y := by
    filter_upwards [direction_open (hu z) (Eventually.of_forall
      fun w => (hu w).mdifferentiableAt (by simp)) hn] with w hw
    obtain ⟨v,hv,he'⟩ := complete_leaf hu hr J hsq B he hw
    exact tendsto_nhds_unique tendsto_const_nhds ((ht w v hv).congr he')
  apply hn
  rw [hf.mfderiv_eq, mfderiv_const]
  rfl

omit [T2Space X] in
theorem const_angular {u : ℂ → X} (hu : ContMDiff Ic Ix ∞ u)
    (h : ∀ w, mfderiv Ic Ix u w Complex.I = 0) (s : ℝ) (t t' : ℝ) :
    u ((s : ℂ) + t • Complex.I) = u ((s : ℂ) + t' • Complex.I) := by
  let b := fun a : ℝ => (s : ℂ) + a • Complex.I
  have db (a : ℝ) : HasDerivAt b Complex.I a := by
    simpa only [one_smul] using ((hasDerivAt_id' a).smul_const Complex.I).const_add (s : ℂ)
  have hl : IsLocallyConstant (u ∘ b) := by
    intro S
    refine isOpen_iff_mem_nhds.mpr fun a ha => ?_
    let c := chartAt E (u (b a))
    have hs : ∀ᶠ r in 𝓝 a, u (b r) ∈ c.source :=
      (hu.continuous.continuousAt.comp (db a).continuousAt).eventually
        (c.open_source.eventually_mem (mem_chart_source E (u (b a))))
    obtain ⟨ρ,hρ,hball⟩ := Metric.eventually_nhds_iff.mp hs
    have hzero : ∀ r ∈ Metric.ball a ρ,
        HasFDerivAt (c ∘ u ∘ b) (0 : ℝ →L[ℝ] E) r := by
      intro r hr'
      have dc : MDifferentiableAt Ix Ix c (u (b r)) :=
        mdifferentiableAt_atlas (chart_mem_atlas E _) (hball hr')
      have dh := dc.hasMFDerivAt.comp (b r) ((hu _).mdifferentiableAt (by simp)).hasMFDerivAt
      have d := (hasMFDerivAt_iff_hasFDerivAt.mp dh).comp_hasDerivAt r (db r)
      have hz : ((mfderiv Ix Ix c (u (b r))).comp (mfderiv Ic Ix u (b r))) Complex.I = 0 :=
        (congrArg (mfderiv Ix Ix c (u (b r))) (h (b r))).trans (map_zero _)
      have d' : HasDerivAt (c ∘ u ∘ b) (0 : E) r := by
        convert d using 1
        exact hz.symm
      convert d'.hasFDerivAt using 1
      apply ContinuousLinearMap.ext
      intro w
      simp
    filter_upwards [Metric.ball_mem_nhds a hρ] with r hr'
    have he : (u ∘ b) r = (u ∘ b) a :=
      c.injOn (hball hr') hs.self_of_nhds (const_ball hzero hr' (Metric.mem_ball_self hρ))
    exact (show (u ∘ b) r ∈ S from he.symm ▸ (show (u ∘ b) a ∈ S from ha))
  exact hl.apply_eq_of_preconnectedSpace t t'

end ImplicitAtlas.Full.HF.MorseStabPoint
end
