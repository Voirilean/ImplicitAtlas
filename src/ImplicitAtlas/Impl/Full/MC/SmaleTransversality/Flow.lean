import ImplicitAtlas.Impl.Full.MC.SmaleTransversality.Shear

/-!
# Facts about smooth flows and the decaying directions of a gradient flow
-/

noncomputable section
open scoped Manifold ContDiff Topology
open Set Filter Bundle

set_option maxHeartbeats 1600000

namespace ImplicitAtlas.Impl.Full.MC.SmaleTransversality

open ImplicitAtlas.Full ImplicitAtlas.Full.MC
open ImplicitAtlas.Impl.Full.MC.GradientFlowExistence

attribute [local instance 2000] t2_normed

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] {X : Type} [TopologicalSpace X]
  [ChartedSpace E X] [IsManifold 𝓘(ℝ, E) ∞ X]

/-- An open set containing a segment contains an open interval containing it. -/
theorem exists_Ioo_of_uIcc {K : Set ℝ} (hK : IsOpen K) {T : ℝ} (h : uIcc 0 T ⊆ K) :
    ∃ a b : ℝ, uIcc 0 T ⊆ Ioo a b ∧ Ioo a b ⊆ K := by
  obtain ⟨δ, hδ, hsub⟩ := (isCompact_uIcc (a := (0 : ℝ)) (b := T)).exists_thickening_subset_open hK h
  refine ⟨min 0 T - δ, max 0 T + δ, fun t ht => ?_, fun t ht => hsub ?_⟩
  · rw [uIcc, mem_Icc] at ht
    change min 0 T ≤ t ∧ t ≤ max 0 T at ht
    exact ⟨by linarith [ht.1], by linarith [ht.2]⟩
  · rw [Metric.mem_thickening_iff]
    refine ⟨max (min 0 T) (min t (max 0 T)), ?_, ?_⟩
    · change min 0 T ≤ _ ∧ _ ≤ max 0 T
      exact ⟨le_max_left _ _, max_le min_le_max (min_le_right _ _)⟩
    · rw [Real.dist_eq, abs_lt]
      have h1 := ht.1
      have h2 := ht.2
      have hmm : min 0 T ≤ max 0 T := min_le_max
      rcases le_total t (min 0 T) with h3 | h3
      · rw [min_eq_left (h3.trans hmm), max_eq_left h3]
        constructor <;> linarith
      rcases le_total t (max 0 T) with h4 | h4
      · rw [min_eq_left h4, max_eq_right h3]
        constructor <;> linarith
      · rw [min_eq_right h4, max_eq_right hmm]
        constructor <;> linarith

/-- A complete smooth flow of a vector field. -/
structure SmoothFlow (V : ∀ x : X, TangentSpace 𝓘(ℝ, E) x) where
  act : ℝ → X → X
  initial : ∀ x, act 0 x = x
  integral : ∀ x, IsIntegralCurve (fun t => act t x) V
  compose : ∀ s t x, act (s + t) x = act s (act t x)
  smooth : ContMDiff (𝓘(ℝ, ℝ).prod 𝓘(ℝ, E)) 𝓘(ℝ, E) ∞ (fun z : ℝ × X => act z.1 z.2)

/-- Smoothness of a vector field as a section of the tangent bundle. -/
abbrev SmoothField (V : ∀ x : X, TangentSpace 𝓘(ℝ, E) x) : Prop :=
  ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, E).tangent ∞ (fun x => (⟨x, V x⟩ : TangentBundle 𝓘(ℝ, E) X))

theorem exists_smoothFlow [FiniteDimensional ℝ E] [CompactSpace X] [T2Space X]
    (V : ∀ x : X, TangentSpace 𝓘(ℝ, E) x) (hV : SmoothField V) : Nonempty (SmoothFlow V) := by
  obtain ⟨φ, h1, h2, h3, h4⟩ := exists_flow V hV
  exact ⟨⟨φ, h1, h2, h3, h4⟩⟩

namespace SmoothFlow

variable {V W : ∀ x : X, TangentSpace 𝓘(ℝ, E) x} (φ : SmoothFlow V) (ψ : SmoothFlow W)

theorem smooth_act (t : ℝ) : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, E) ∞ (φ.act t) :=
  φ.smooth.comp ((contMDiff_const (c := t)).prod_mk contMDiff_id)

theorem mdiff_act (t : ℝ) (x : X) : MDifferentiableAt 𝓘(ℝ, E) 𝓘(ℝ, E) (φ.act t) x :=
  ((φ.smooth_act t) x).mdifferentiableAt (by exact_mod_cast le_top)

theorem neg_act (t : ℝ) (x : X) : φ.act (-t) (φ.act t x) = x := by
  rw [← φ.compose, neg_add_cancel, φ.initial]

theorem act_neg (t : ℝ) (x : X) : φ.act t (φ.act (-t) x) = x := by
  rw [← φ.compose, add_neg_cancel, φ.initial]

theorem push (t : ℝ) (x : X) :
    (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) (φ.act t) x (V x) : E) = V (φ.act t x) := by
  have key : ∀ y : X, y = φ.act 0 x →
      (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) (φ.act t) y (V y) : E) = V (φ.act (0 + t) x) := by
    rintro y rfl
    have h1 := (φ.mdiff_act t (φ.act 0 x)).hasMFDerivAt.comp (0 : ℝ) (φ.integral x 0)
    have h2 := (φ.integral x).comp_add t 0
    have e : (φ.act t ∘ fun s => φ.act s x) = ((fun s => φ.act s x) ∘ fun s => s + t) := by
      funext s
      show φ.act t (φ.act s x) = φ.act (s + t) x
      rw [add_comm, φ.compose]
    rw [e] at h1
    have h3 := DFunLike.congr_fun (hasMFDerivAt_unique h1 h2) (1 : ℝ)
    change (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) (φ.act t) (φ.act 0 x) ((1 : ℝ) • V (φ.act 0 x)) : E) =
      (1 : ℝ) • (V (φ.act (0 + t) x) : E) at h3
    rwa [one_smul, one_smul] at h3
  have h := key x (φ.initial x).symm
  rw [zero_add] at h
  exact h

theorem inv_deriv (t : ℝ) (x : X) (v : TangentSpace 𝓘(ℝ, E) x) :
    (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) (φ.act (-t)) (φ.act t x)
      (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) (φ.act t) x v) : E) = v := by
  have h := mfderiv_comp x (φ.mdiff_act (-t) (φ.act t x)) (φ.mdiff_act t x)
  have e : φ.act (-t) ∘ φ.act t = id := funext fun y => φ.neg_act t y
  rw [e, mfderiv_id] at h
  exact (DFunLike.congr_fun h v).symm

theorem eq_of_integral [T2Space X] (hV : SmoothField V) {u : ℝ → X} {a b t0 : ℝ}
    (h0 : t0 ∈ Ioo a b) (hu : IsIntegralCurveOn u V (Ioo a b)) :
    ∀ t ∈ Ioo a b, u t = φ.act (t - t0) (u t0) := by
  haveI : IsManifold 𝓘(ℝ, E) 1 X := IsManifold.of_le (n := ∞) (by exact_mod_cast le_top)
  have hw : IsIntegralCurve (fun s => φ.act (s - t0) (u t0)) V := by
    have h := (φ.integral (u t0)).comp_add (-t0)
    have e : ((fun t => φ.act t (u t0)) ∘ fun t => t + -t0) = fun s => φ.act (s - t0) (u t0) := by
      funext s
      simp [sub_eq_add_neg]
    rwa [e] at h
  exact isIntegralCurveOn_Ioo_eqOn_of_contMDiff_boundaryless h0
    (hV.of_le (by exact_mod_cast le_top)) hu (hw.isIntegralCurveOn _)
    (by simp [φ.initial])

/-- Flows agree along orbit segments on which the vector fields agree. -/
theorem eq_of_mem [T2Space X] (hW : SmoothField W) {O : Set X} (hO : IsOpen O)
    (h : ∀ y ∈ O, (V y : E) = W y) (x : X) (t : ℝ) (hx : ∀ s ∈ uIcc 0 t, φ.act s x ∈ O) :
    ψ.act t x = φ.act t x := by
  have hc : Continuous fun s => φ.act s x :=
    φ.smooth.continuous.comp (continuous_id.prod_mk continuous_const)
  obtain ⟨a, b, hab, hK⟩ := exists_Ioo_of_uIcc (hO.preimage hc) (T := t) hx
  have hu : IsIntegralCurveOn (fun s => φ.act s x) W (Ioo a b) := by
    intro s hs
    have e : (W (φ.act s x) : E) = V (φ.act s x) := (h _ (hK hs)).symm
    have h1 := φ.integral x s
    have e' : W (φ.act s x) = V (φ.act s x) := e
    rw [e']
    exact h1
  have h0 := ψ.eq_of_integral hW (hab left_mem_uIcc) hu t (hab right_mem_uIcc)
  rw [h0, sub_zero, φ.initial]

theorem eq_near [T2Space X] (hW : SmoothField W) {O : Set X} (hO : IsOpen O)
    (h : ∀ y ∈ O, (V y : E) = W y) (x : X) (t : ℝ) (hx : ∀ s ∈ uIcc 0 t, φ.act s x ∈ O) :
    ∀ᶠ z in 𝓝 x, ψ.act t z = φ.act t z := by
  have hz : ∀ᶠ z in 𝓝 x, ∀ s ∈ uIcc 0 t, φ.act s z ∈ O := by
    refine (isCompact_uIcc (a := (0 : ℝ)) (b := t)).eventually_forall_of_forall_eventually
      fun s hs => ?_
    have hc : Continuous fun z : X × ℝ => φ.act z.2 z.1 :=
      φ.smooth.continuous.comp (continuous_snd.prod_mk continuous_fst)
    exact hc.continuousAt.preimage_mem_nhds (hO.mem_nhds (hx s hs))
  filter_upwards [hz] with z hz
  exact φ.eq_of_mem ψ hW hO h z t hz

theorem hasDerivAt_comp {f : X → ℝ} (hf : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, ℝ) ∞ f) (x : X) (t : ℝ) :
    HasDerivAt (fun s => f (φ.act s x))
      (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, ℝ) f (φ.act t x) (V (φ.act t x)) : ℝ) t := by
  have h := ((hf (φ.act t x)).mdifferentiableAt
    (by exact_mod_cast le_top)).hasMFDerivAt.comp t (φ.integral x t)
  rw [hasMFDerivAt_iff_hasFDerivAt] at h
  have h2 := h.hasDerivAt
  refine h2.congr_deriv ?_
  change (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, ℝ) f (φ.act t x) ((1 : ℝ) • V (φ.act t x)) : ℝ) = _
  rw [one_smul]

/-- If `df(V) = ρ ∘ f` with `0 ≤ ρ ≤ 1` and `ρ = 1` on `[α, β]`, the flow shifts levels
inside that window. -/
theorem level_add {f : X → ℝ} (hf : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, ℝ) ∞ f) {ρ : ℝ → ℝ}
    (hV : ∀ y, (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, ℝ) f y (V y) : ℝ) = ρ (f y))
    (h0 : ∀ s, 0 ≤ ρ s) (h1 : ∀ s, ρ s ≤ 1) {α β : ℝ} (h2 : ∀ s ∈ Icc α β, ρ s = 1)
    (x : X) (r : ℝ) (hx : f x ∈ Icc α β) (hr : f x + r ∈ Icc α β) :
    f (φ.act r x) = f x + r := by
  set h : ℝ → ℝ := fun s => f (φ.act s x) with hh
  have hd : ∀ t, HasDerivAt h (ρ (h t)) t := fun t => by
    have h := φ.hasDerivAt_comp hf x t
    rwa [hV] at h
  have hdiff : Differentiable ℝ h := fun t => (hd t).differentiableAt
  have hmono : Monotone h := monotone_of_deriv_nonneg hdiff fun t => by
    rw [(hd t).deriv]; exact h0 _
  have hmono' : Monotone fun t => t - h t := by
    refine monotone_of_deriv_nonneg (differentiable_id.sub hdiff) fun t => ?_
    have e : HasDerivAt (fun t => t - h t) (1 - ρ (h t)) t := (hasDerivAt_id' t).sub (hd t)
    rw [e.deriv]
    linarith [h1 (h t)]
  have h00 : h 0 = f x := by rw [hh]; simp only [φ.initial]
  have mvt : ∀ a b : ℝ, a < b → (∀ c ∈ Ioo a b, ρ (h c) = 1) → h b - h a = b - a := by
    intro a b hab hρ
    obtain ⟨c, hc, he⟩ := exists_hasDerivAt_eq_slope h (fun t => ρ (h t)) hab
      hdiff.continuous.continuousOn fun t _ => hd t
    rw [hρ c hc] at he
    have h3 : b - a ≠ 0 := (sub_pos.mpr hab).ne'
    field_simp at he
    linarith
  change h r = f x + r
  rcases lt_trichotomy r 0 with hr0 | hr0 | hr0
  · have := mvt r 0 hr0 fun c hc => by
      refine h2 _ ⟨?_, ?_⟩
      · have e1 : h r ≤ h c := hmono hc.1.le
        have e2 : r - h r ≤ 0 - h 0 := hmono' hr0.le
        have e3 : h 0 - h c ≤ 0 - c := by
          have := hmono' hc.2.le
          simp only at this
          linarith
        rw [h00] at e2 e3
        linarith [hr.1, hc.1]
      · have e1 : h c ≤ h 0 := hmono hc.2.le
        rw [h00] at e1
        exact e1.trans hx.2
    rw [h00] at this
    linarith
  · subst hr0; rw [h00, add_zero]
  · have := mvt 0 r hr0 fun c hc => by
      refine h2 _ ⟨?_, ?_⟩
      · have e1 : h 0 ≤ h c := hmono hc.1.le
        rw [h00] at e1
        exact hx.1.trans e1
      · have e2 : c - h c ≥ 0 - h 0 := hmono' hc.1.le
        have e3 : h c - h 0 ≤ c - 0 := by
          have := hmono' hc.1.le
          simp only at this
          linarith
        rw [h00] at e3
        linarith [hr.2, hc.2]
    rw [h00] at this
    linarith

/-- Partial derivatives of the flow in time and space. -/
theorem mfderiv_joint (z : ℝ × X) (s : ℝ) (v : TangentSpace 𝓘(ℝ, E) z.2) :
    (mfderiv (𝓘(ℝ, ℝ).prod 𝓘(ℝ, E)) 𝓘(ℝ, E) (fun z : ℝ × X => φ.act z.1 z.2) z (s, v) : E) =
      s • (V (φ.act z.1 z.2) : E) +
        (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) (φ.act z.1) z.2 v : E) := by
  have h := mfderiv_prod_eq_add_apply (I := 𝓘(ℝ, ℝ)) (I' := 𝓘(ℝ, E)) (I'' := 𝓘(ℝ, E))
    (f := fun z : ℝ × X => φ.act z.1 z.2) (p := z) (v := (s, v))
    ((φ.smooth z).mdifferentiableAt (by exact_mod_cast le_top))
  refine h.trans ?_
  have h1 : (mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, E) (fun t => φ.act t z.2) z.1 s : E) =
      s • (V (φ.act z.1 z.2) : E) := by
    have e := (φ.integral z.2 z.1).mfderiv
    rw [e]
    rfl
  exact congrArg₂ (fun a b : E => a + b) h1 rfl

/-- Derivative of the flow applied along a differentiable curve of times and points. -/
theorem hasMFDerivAt_along {r : ℝ → ℝ} {u : ℝ → X} {t r' : ℝ} {u' : E}
    (hr : HasDerivAt r r' t)
    (hu : HasMFDerivAt 𝓘(ℝ, ℝ) 𝓘(ℝ, E) u t ((1 : ℝ →L[ℝ] ℝ).smulRight u')) :
    HasMFDerivAt 𝓘(ℝ, ℝ) 𝓘(ℝ, E) (fun t => φ.act (r t) (u t)) t
      ((1 : ℝ →L[ℝ] ℝ).smulRight
        (r' • (V (φ.act (r t) (u t)) : E) +
          (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) (φ.act (r t)) (u t) u' : E))) := by
  have hrm : MDifferentiableAt 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) r t := hr.differentiableAt.mdifferentiableAt
  have hpair := hrm.prod_mk hu.mdifferentiableAt
  have hjoint : MDifferentiableAt (𝓘(ℝ, ℝ).prod 𝓘(ℝ, E)) 𝓘(ℝ, E)
      (fun z : ℝ × X => φ.act z.1 z.2) (r t, u t) :=
    (φ.smooth _).mdifferentiableAt (by exact_mod_cast le_top)
  have hcomp := hjoint.hasMFDerivAt.comp t hpair.hasMFDerivAt
  refine hcomp.congr_mfderiv ?_
  refine ContinuousLinearMap.ext_ring ?_
  have h1 : (mfderiv 𝓘(ℝ, ℝ) (𝓘(ℝ, ℝ).prod 𝓘(ℝ, E)) (fun t => (r t, u t)) t (1 : ℝ) : ℝ × E) =
      (r', u') := by
    rw [hrm.mfderiv_prod hu.mdifferentiableAt, hu.mfderiv]
    refine Prod.ext ?_ ?_
    · change (mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) r t (1 : ℝ) : ℝ) = r'
      rw [mfderiv_eq_fderiv, hr.hasFDerivAt.fderiv]
      exact one_smul ℝ r'
    · change (1 : ℝ) • u' = u'
      rw [one_smul]
  change (mfderiv (𝓘(ℝ, ℝ).prod 𝓘(ℝ, E)) 𝓘(ℝ, E) (fun z : ℝ × X => φ.act z.1 z.2) (r t, u t)
      (mfderiv 𝓘(ℝ, ℝ) (𝓘(ℝ, ℝ).prod 𝓘(ℝ, E)) (fun t => (r t, u t)) t (1 : ℝ)) : E) = _
  have h2 := φ.mfderiv_joint (r t, u t) r' u'
  rw [h1]
  refine h2.trans ?_
  exact (one_smul ℝ (α := E) _).symm

/-- A flow line of `V = g • W` with `df(W) = 1` is a reparametrised flow line of `W`. -/
theorem reparam [T2Space X] (hW : SmoothField W) {f : X → ℝ}
    (hf : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, ℝ) ∞ f) {O : Set X} (hO : IsOpen O) (g : X → ℝ)
    (hVW : ∀ y ∈ O, (V y : E) = g y • (W y : E))
    (hdf : ∀ y ∈ O, (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, ℝ) f y (W y) : ℝ) = (1 : ℝ))
    (x : X) (T : ℝ) (hT : ∀ s ∈ uIcc 0 T, φ.act s x ∈ O) :
    φ.act T x = ψ.act (f (φ.act T x) - f x) x := by
  haveI : IsManifold 𝓘(ℝ, E) 1 X := IsManifold.of_le (n := ∞) (by exact_mod_cast le_top)
  have hc : Continuous fun s => φ.act s x :=
    φ.smooth.continuous.comp (continuous_id.prod_mk continuous_const)
  obtain ⟨a, b, hab, hK⟩ := exists_Ioo_of_uIcc (hO.preimage hc) (T := T) hT
  set r : ℝ → ℝ := fun t => -(f (φ.act t x) - f x) with hr
  set σ : ℝ → X := fun t => ψ.act (r t) (φ.act t x) with hσ
  have hzero : IsIntegralCurveOn σ (fun y => (0 : TangentSpace 𝓘(ℝ, E) y)) (Ioo a b) := by
    intro t ht
    have hmem : φ.act t x ∈ O := hK ht
    have hrd : HasDerivAt r (-(g (φ.act t x))) t := by
      have h := ((φ.hasDerivAt_comp hf x t).sub_const (f x)).neg
      refine h.congr_deriv ?_
      have e : V (φ.act t x) = g (φ.act t x) • W (φ.act t x) := hVW _ hmem
      rw [e, _root_.map_smul, hdf _ hmem, smul_eq_mul, mul_one]
    have h := ψ.hasMFDerivAt_along hrd (u := fun t => φ.act t x) (u' := V (φ.act t x))
      (φ.integral x t)
    refine h.congr_mfderiv ?_
    refine ContinuousLinearMap.ext_ring ?_
    change (1 : ℝ) • (-(g (φ.act t x)) • (W (ψ.act (r t) (φ.act t x)) : E) +
        (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) (ψ.act (r t)) (φ.act t x) (V (φ.act t x)) : E)) =
      (1 : ℝ) • (0 : E)
    have e : V (φ.act t x) = g (φ.act t x) • W (φ.act t x) := hVW _ hmem
    have e2 : (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) (ψ.act (r t)) (φ.act t x) (V (φ.act t x)) : E) =
        g (φ.act t x) • (W (ψ.act (r t) (φ.act t x)) : E) := by
      rw [e, _root_.map_smul]
      exact congrArg (fun z : E => g (φ.act t x) • z) (ψ.push (r t) (φ.act t x))
    rw [e2, neg_smul, neg_add_cancel]
  have hconst : IsIntegralCurveOn (fun _ => x) (fun y => (0 : TangentSpace 𝓘(ℝ, E) y))
      (Ioo a b) := by
    intro t _
    refine (hasMFDerivAt_const (I := 𝓘(ℝ, ℝ)) (I' := 𝓘(ℝ, E)) x t).congr_mfderiv ?_
    refine ContinuousLinearMap.ext_ring ?_
    exact (one_smul ℝ (0 : E)).symm
  have h0 : σ 0 = x := by
    have e : r 0 = 0 := by rw [hr]; simp [φ.initial]
    rw [hσ]
    simp only [e, φ.initial, ψ.initial]
  have hz : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, E).tangent 1
      (fun y => (⟨y, (0 : TangentSpace 𝓘(ℝ, E) y)⟩ : TangentBundle 𝓘(ℝ, E) X)) :=
    Bundle.contMDiff_zeroSection ℝ (TangentSpace 𝓘(ℝ, E) : X → Type _)
  have heq := isIntegralCurveOn_Ioo_eqOn_of_contMDiff_boundaryless (hab left_mem_uIcc) hz hzero
    hconst h0 (hab right_mem_uIcc)
  have h1 : ψ.act (r T) (φ.act T x) = x := heq
  have h2 := ψ.neg_act (r T) (φ.act T x)
  rw [h1] at h2
  have e : -r T = f (φ.act T x) - f x := by rw [hr]; simp
  rw [← e]
  exact h2.symm

end SmoothFlow

/-! ### Decaying directions -/

section Gradient

variable (M : GW.ClosedSymplectic E X) (J : CompatibleJ M) (f : X → ℝ) (F : GradientFlow J f)

/-- The gradient flow as a smooth flow of the gradient field. -/
def gflow : SmoothFlow (fun x => MC.gradient J f x) where
  act := F.act
  initial := F.initial
  integral x := (gradientLine_iff M J f _).mp (F.solves x)
  compose := F.compose
  smooth := F.smooth

/-- The squared length of the gradient. -/
def gsq (x : X) : ℝ := mfderiv 𝓘(ℝ, E) 𝓘(ℝ, ℝ) f x (MC.gradient J f x)

theorem gsq_eq (x : X) : gsq M J f x = metric J x (MC.gradient J f x) (MC.gradient J f x) :=
  (gradient_spec J f x (MC.gradient J f x)).symm

theorem metric_self_nonneg (x : X) (v : TangentSpace 𝓘(ℝ, E) x) : 0 ≤ metric J x v v := by
  rcases eq_or_ne v 0 with h | h
  · have e : metric J x v v = 0 := by
      unfold metric
      rw [h]
      exact LinearMap.BilinForm.zero_left _
    exact e.ge
  · exact (metric_pos J x v h).le

theorem gsq_nonneg (x : X) : 0 ≤ gsq M J f x := by
  rw [gsq_eq]
  exact metric_self_nonneg M J x _

theorem gsq_eq_zero_iff (hf : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, ℝ) ∞ f) (x : X) :
    gsq M J f x = 0 ↔ x ∈ criticalLocus E f := by
  rw [mem_criticalLocus_iff M J f hf]
  constructor
  · intro h
    by_contra h'
    exact (metric_pos J x _ h').ne' ((gsq_eq M J f x).symm.trans h)
  · intro h
    unfold gsq
    rw [h]
    exact map_zero _

theorem metric_add_le (x : X) (v w : TangentSpace 𝓘(ℝ, E) x) :
    metric J x (v + w) (v + w) ≤ 2 * metric J x v v + 2 * metric J x w w := by
  have h := metric_self_nonneg M J x (v - w)
  have e : ∀ a b : TangentSpace 𝓘(ℝ, E) x, metric J x (a + b) (a + b) =
      metric J x a a + metric J x a b + (metric J x b a + metric J x b b) := by
    intro a b
    unfold metric
    have h1 : J.val.ac.endo x (a + b) = J.val.ac.endo x a + J.val.ac.endo x b := map_add _ _ _
    rw [h1]
    simp only [map_add, LinearMap.add_apply]
    ring
  have en : ∀ a b : TangentSpace 𝓘(ℝ, E) x, metric J x a (-b) = -metric J x a b := by
    intro a b
    unfold metric
    have h1 : J.val.ac.endo x (-b) = -(J.val.ac.endo x b) := map_neg _ _
    rw [h1, map_neg]
  have en' : ∀ a b : TangentSpace 𝓘(ℝ, E) x, metric J x (-a) b = -metric J x a b := by
    intro a b
    unfold metric
    rw [map_neg]
    rfl
  rw [sub_eq_add_neg, e, en, en', en, en'] at h
  rw [e]
  linarith

theorem decaying_zero (l : Filter ℝ) (x : X) :
    (0 : TangentSpace 𝓘(ℝ, E) x) ∈ decaying F l x := by
  refine Tendsto.congr (fun t => ?_) (tendsto_const_nhds (x := (0 : ℝ)))
  show (0 : ℝ) = metric J (F.act t x) _ _
  unfold metric
  rw [map_zero]
  exact (LinearMap.BilinForm.zero_left _).symm

/-- The decaying directions form a subspace. -/
def decSub (l : Filter ℝ) (x : X) : Submodule ℝ (TangentSpace 𝓘(ℝ, E) x) where
  carrier := decaying F l x
  zero_mem' := decaying_zero M J f F l x
  add_mem' := by
    intro v w hv hw
    have h : Tendsto (fun t =>
        2 * metric J (F.act t x) (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) (F.act t) x v)
          (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) (F.act t) x v) +
        2 * metric J (F.act t x) (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) (F.act t) x w)
          (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) (F.act t) x w)) l (𝓝 0) := by
      have h := (Tendsto.const_mul (2 : ℝ) hv).add (Tendsto.const_mul (2 : ℝ) hw)
      rw [mul_zero, add_zero] at h
      exact h
    refine squeeze_zero (fun t => metric_self_nonneg M J _ _) (fun t => ?_) h
    have e : mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) (F.act t) x (v + w) =
        mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) (F.act t) x v + mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) (F.act t) x w :=
      map_add _ _ _
    rw [e]
    exact metric_add_le M J _ _ _
  smul_mem' := by
    intro r v hv
    have h : Tendsto (fun t =>
        r ^ 2 * metric J (F.act t x) (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) (F.act t) x v)
          (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) (F.act t) x v)) l (𝓝 0) := by
      have h := Tendsto.const_mul (r ^ 2) hv
      rw [mul_zero] at h
      exact h
    refine h.congr fun t => ?_
    have e : mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) (F.act t) x (r • v) =
        r • mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) (F.act t) x v := _root_.map_smul _ _ _
    show r ^ 2 * metric J (F.act t x) (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) (F.act t) x v)
        (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) (F.act t) x v) =
      metric J (F.act t x) (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) (F.act t) x (r • v))
        (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) (F.act t) x (r • v))
    rw [e]
    unfold metric
    have h1 : ∀ (y : X) (a : TangentSpace 𝓘(ℝ, E) y),
        J.val.ac.endo y (r • a) = r • J.val.ac.endo y a := fun y a => _root_.map_smul _ _ _
    rw [h1, _root_.map_smul, _root_.map_smul, LinearMap.smul_apply, smul_eq_mul, smul_eq_mul]
    ring

theorem leafTangent_eq (l : Filter ℝ) (x : X) : leafTangent F l x = decSub M J f F l x :=
  Submodule.span_eq (decSub M J f F l x)

theorem mem_decSub {l : Filter ℝ} {x : X} {v : TangentSpace 𝓘(ℝ, E) x} :
    v ∈ decSub M J f F l x ↔ v ∈ decaying F l x := Iff.rfl

/-- Flow invariance of the decaying directions. -/
theorem decaying_push {l : Filter ℝ} (s : ℝ) (hl : Tendsto (fun t => t + s) l l) (x : X)
    (v : TangentSpace 𝓘(ℝ, E) x) (hv : v ∈ decaying F l x) :
    (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) (F.act s) x v : TangentSpace 𝓘(ℝ, E) (F.act s x)) ∈
      decaying F l (F.act s x) := by
  have h := Tendsto.comp hv hl
  refine h.congr fun t => ?_
  have hd := mfderiv_comp x ((gflow M J f F).mdiff_act t ((gflow M J f F).act s x))
    ((gflow M J f F).mdiff_act s x)
  have e : (gflow M J f F).act t ∘ (gflow M J f F).act s = (gflow M J f F).act (t + s) :=
    funext fun y => ((gflow M J f F).compose t s y).symm
  rw [e] at hd
  have hv' := DFunLike.congr_fun hd v
  have hp : F.act (t + s) x = F.act t (F.act s x) := F.compose t s x
  show metric J (F.act (t + s) x) (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) (F.act (t + s)) x v)
      (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) (F.act (t + s)) x v) =
    metric J (F.act t (F.act s x))
      (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) (F.act t) (F.act s x) (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) (F.act s) x v))
      (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) (F.act t) (F.act s x) (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) (F.act s) x v))
  have hk : ∀ (y z : X) (a b : E), y = z → a = b →
      metric J y a a = metric J z b b := by
    rintro y z a b rfl rfl
    rfl
  exact hk _ _ _ _ hp hv'

theorem continuous_gsq [FiniteDimensional ℝ E] (hf : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, ℝ) ∞ f) :
    ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, ℝ) ∞ (gsq M J f) := by
  intro x
  have hgs := contMDiff_gradient M J f hf
  have hjg : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, E).tangent ∞
      (fun x => (⟨x, J.val.ac.endo x (MC.gradient J f x)⟩ : TangentBundle 𝓘(ℝ, E) X)) :=
    J.val.ac.smooth (fun x => MC.gradient J f x) hgs
  have h := contMDiffAt_omega M (IN := 𝓘(ℝ, E))
    (P := fun x => (⟨x, MC.gradient J f x⟩ : TangentBundle 𝓘(ℝ, E) X))
    (Q := fun x => J.val.ac.endo x (MC.gradient J f x)) (n0 := x) (hgs x) (hjg x)
  refine h.congr_of_eventuallyEq (Eventually.of_forall fun y => ?_)
  exact gsq_eq M J f y

/-- The gradient decays along an orbit converging to a critical point. -/
theorem gradient_decaying [FiniteDimensional ℝ E] (hf : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, ℝ) ∞ f)
    {l : Filter ℝ} {x q : X} (hq : q ∈ criticalLocus E f)
    (hx : Tendsto (fun t => F.act t x) l (𝓝 q)) :
    MC.gradient J f x ∈ decaying F l x := by
  have h1 : Tendsto (fun t => gsq M J f (F.act t x)) l (𝓝 (gsq M J f q)) :=
    ((continuous_gsq M J f hf).continuous.tendsto q).comp hx
  rw [(gsq_eq_zero_iff M J f hf q).mpr hq] at h1
  refine h1.congr fun t => ?_
  have hp : (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) (F.act t) x (MC.gradient J f x) : E) =
      MC.gradient J f (F.act t x) := (gflow M J f F).push t x
  rw [gsq_eq]
  have hk : ∀ (y : X) (a b : E), a = b → metric J y a a = metric J y b b := by
    rintro y a b rfl
    rfl
  exact hk _ _ _ hp.symm

/-- Decaying directions only depend on the flow and metric near the orbit. -/
theorem decaying_congr (J' : CompatibleJ M) (F' : GradientFlow J' f) (l : Filter ℝ) (x : X)
    (h : ∀ᶠ t in l, (∀ᶠ z in 𝓝 x, F'.act t z = F.act t z) ∧
      ∀ v : TangentSpace 𝓘(ℝ, E) (F.act t x),
        (J'.val.ac.endo (F.act t x) v : E) = J.val.ac.endo (F.act t x) v) :
    decaying F' l x = decaying F l x := by
  ext v
  refine tendsto_congr' ?_
  filter_upwards [h] with t ht
  have e1 : F'.act t =ᶠ[𝓝 x] F.act t := ht.1
  have e2 : F'.act t x = F.act t x := e1.self_of_nhds
  have e3 := e1.mfderiv_eq (I := 𝓘(ℝ, E)) (I' := 𝓘(ℝ, E))
  have e4 : (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) (F'.act t) x v : E) =
      mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) (F.act t) x v := DFunLike.congr_fun e3 v
  show metric J' (F'.act t x) (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) (F'.act t) x v)
      (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) (F'.act t) x v) =
    metric J (F.act t x) (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) (F.act t) x v)
      (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) (F.act t) x v)
  have hk : ∀ (y z : X) (a b : E), y = z → a = b →
      (∀ v : TangentSpace 𝓘(ℝ, E) z, (J'.val.ac.endo z v : E) = J.val.ac.endo z v) →
      metric J' y a a = metric J z b b := by
    rintro y z a b rfl rfl hz
    unfold metric
    exact congrArg (M.symp.omega y a) (hz a)
  exact hk _ _ _ _ e2 e4 ht.2

end Gradient

end ImplicitAtlas.Impl.Full.MC.SmaleTransversality
