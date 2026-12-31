import ImplicitAtlas.Impl.Full.XP.Completion.HamiltonianFloer.TrajCompactLocalGraph.MorseFlow

/-!
# Global smooth lift of rescaled Morse paths to the `n`-torus `(ℝ / ℤ)^n`

Constructs:
1. A smooth function `Q : ℝ × ℝ → ℝ` with `s * (1 - s) * y * Q s y = π sin(π s y) - π s sin(π y)`.
2. The smooth `1`-periodic nested simplex map `angleSimplex n : (Fin n → ℝ) → AN.FloerSimplex n`
   defined by `x_k(u) = ∏_{j ≥ k} sin²(π u_j)` (with `x_n = 1`).
3. The smooth `1`-periodic autonomous vector field
   `angleVel n u k = (1/2) * sin(2π u_k) * Q (sin²(π u_k)) (x_{k+1}(u))` on `(ℝ / ℤ)^n`
   lifting the Morse velocity `π sin(π x_k)`.
4. An explicit smooth global lift `liftAngles r ℓ : ℝ → (Fin n → ℝ)` for every rescaled Morse
   path `IsRescaledMorsePath r ℓ` satisfying `angleSimplex n (liftAngles r ℓ s) = ℓ s` and
   `(liftAngles r ℓ · k)' = (r / (2π)) * angleVel n (liftAngles r ℓ s) k` for all `s ∈ ℝ`.
-/

noncomputable section

open scoped Classical Manifold ContDiff Topology
open Set Filter MeasureTheory

set_option synthInstance.maxHeartbeats 200000
set_option maxHeartbeats 800000

namespace ImplicitAtlas.Impl.Full.XP.Completion.HamiltonianFloer.TrajCompactLocalGraph.MorseLift

open ImplicitAtlas.Full ImplicitAtlas.Full.HF.TrajCompactSplit
open ImplicitAtlas.Impl.Full.XP.Completion.HamiltonianFloer.TrajCompactLocalGraph.MorseFlow

private theorem t2_normed_local (V : Type) [NormedAddCommGroup V] : T2Space V := by
  refine ⟨fun x y h => ?_⟩
  have hd : 0 < dist x y := dist_pos.mpr h
  exact ⟨Metric.ball x (dist x y / 2), Metric.ball y (dist x y / 2), Metric.isOpen_ball,
    Metric.isOpen_ball, Metric.mem_ball_self (by positivity),
    Metric.mem_ball_self (by positivity), Metric.ball_disjoint_ball (by linarith only [hd])⟩

attribute [local instance 2000] t2_normed_local

/-! ### 1. Smoothness of parameter-dependent integrals on `[0, 1]` -/

theorem hasFDerivAt_intervalIntegral_Icc {E F : Type}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
    {f : E × ℝ → F} (hf : ContDiff ℝ 1 f) (x₀ : E) :
    HasFDerivAt (fun x => ∫ t in (0 : ℝ)..1, f (x, t))
      (∫ t in (0 : ℝ)..1, (fderiv ℝ f (x₀, t)).comp (ContinuousLinearMap.inl ℝ E ℝ)) x₀ := by
  haveI : CompleteSpace F := FiniteDimensional.complete ℝ F
  haveI : SecondCountableTopologyEither ℝ F := ⟨Or.inl inferInstance⟩
  haveI : SecondCountableTopologyEither ℝ (E →L[ℝ] F) := ⟨Or.inl inferInstance⟩
  have heq1 : (fun x => ∫ t in (0 : ℝ)..1, f (x, t)) =
      fun x => ∫ t in Set.Ioc (0 : ℝ) 1, f (x, t) :=
    funext fun x => intervalIntegral.integral_of_le zero_le_one
  have heq2 : (∫ t in (0 : ℝ)..1, (fderiv ℝ f (x₀, t)).comp (ContinuousLinearMap.inl ℝ E ℝ)) =
      ∫ t in Set.Ioc (0 : ℝ) 1, (fderiv ℝ f (x₀, t)).comp (ContinuousLinearMap.inl ℝ E ℝ) :=
    intervalIntegral.integral_of_le zero_le_one
  rw [heq1, heq2]
  have hK : IsCompact (Metric.closedBall x₀ 1 ×ˢ Set.Icc (0 : ℝ) 1) :=
    (isCompact_closedBall x₀ 1).prod isCompact_Icc
  have hfd_cont : Continuous (fun p : E × ℝ =>
      (fderiv ℝ f p).comp (ContinuousLinearMap.inl ℝ E ℝ)) :=
    ((ContinuousLinearMap.compL ℝ E (E × ℝ) F).flip (ContinuousLinearMap.inl ℝ E ℝ)).continuous.comp
      (hf.continuous_fderiv le_rfl)
  obtain ⟨C, hC⟩ := hK.exists_bound_of_continuousOn hfd_cont.continuousOn
  have hdiff : ∀ x t, HasFDerivAt (fun y => f (y, t))
      ((fderiv ℝ f (x, t)).comp (ContinuousLinearMap.inl ℝ E ℝ)) x := fun x t => by
    have h1 := (hf.differentiable le_rfl (x, t)).hasFDerivAt
    have h2 : HasFDerivAt (fun y : E => (y, t)) (ContinuousLinearMap.inl ℝ E ℝ) x :=
      (hasFDerivAt_id (𝕜 := ℝ) x).prod (hasFDerivAt_const (𝕜 := ℝ) t x)
    exact h1.comp x h2
  have hmeas_F : ∀ x : E, AEStronglyMeasurable (fun t : ℝ => f (x, t)) (volume.restrict (Set.Ioc (0 : ℝ) 1)) :=
    fun x => (hf.continuous.comp (continuous_const.prod_mk continuous_id)).aestronglyMeasurable
  have hint_F : Integrable (fun t : ℝ => f (x₀, t)) (volume.restrict (Set.Ioc (0 : ℝ) 1)) :=
    (hf.continuous.comp (continuous_const.prod_mk continuous_id)).integrableOn_Ioc
  have hmeas_F' : AEStronglyMeasurable
      (fun t : ℝ => (fderiv ℝ f (x₀, t)).comp (ContinuousLinearMap.inl ℝ E ℝ))
      (volume.restrict (Set.Ioc (0 : ℝ) 1)) :=
    (hfd_cont.comp (continuous_const.prod_mk continuous_id)).aestronglyMeasurable
  have h_res := hasFDerivAt_integral_of_dominated_of_fderiv_le
    (μ := volume.restrict (Set.Ioc (0 : ℝ) 1))
    (F := fun x t => f (x, t))
    (F' := fun x t => (fderiv ℝ f (x, t)).comp (ContinuousLinearMap.inl ℝ E ℝ))
    (bound := fun _ => C)
    (ε := 1)
    zero_lt_one
    (Eventually.of_forall hmeas_F)
    hint_F
    hmeas_F'
    ((ae_restrict_mem measurableSet_Ioc).mono fun t ht x hx =>
      hC (x, t) ⟨Metric.ball_subset_closedBall hx, ht.1.le, ht.2⟩)
    (integrableOn_const.mpr (Or.inr measure_Ioc_lt_top))
    (ae_of_all _ fun t x _ => hdiff x t)
  exact h_res

theorem contDiff_intervalIntegral_Icc_nat {E : Type}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] :
    ∀ (m : ℕ) {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
      (f : E × ℝ → F), ContDiff ℝ m f →
      ContDiff ℝ m (fun x => ∫ t in (0 : ℝ)..1, f (x, t))
  | 0, F, _, _, _, f, hf => by
    rw [Nat.cast_zero, contDiff_zero] at hf ⊢
    exact intervalIntegral.continuous_parametric_intervalIntegral_of_continuous' (f := fun x t => f (x, t)) hf 0 1
  | m + 1, F, _, _, _, f, hf => by
    rw [Nat.cast_succ, contDiff_succ_iff_fderiv]
    have hf1 : ContDiff ℝ 1 f := hf.of_le (by norm_cast; omega)
    have hfd : ∀ x, fderiv ℝ (fun y => ∫ t in (0 : ℝ)..1, f (y, t)) x =
        ∫ t in (0 : ℝ)..1, (fderiv ℝ f (x, t)).comp (ContinuousLinearMap.inl ℝ E ℝ) :=
      fun x => (hasFDerivAt_intervalIntegral_Icc hf1 x).fderiv
    refine ⟨fun x => (hasFDerivAt_intervalIntegral_Icc hf1 x).differentiableAt, ?_⟩
    rw [show fderiv ℝ (fun y => ∫ t in (0 : ℝ)..1, f (y, t)) =
      fun x => ∫ t in (0 : ℝ)..1, (fderiv ℝ f (x, t)).comp (ContinuousLinearMap.inl ℝ E ℝ)
      from funext hfd]
    have hcd : ContDiff ℝ m (fun p : E × ℝ =>
        (fderiv ℝ f p).comp (ContinuousLinearMap.inl ℝ E ℝ)) :=
      ((ContinuousLinearMap.compL ℝ E (E × ℝ) F).flip (ContinuousLinearMap.inl ℝ E ℝ)).contDiff.comp
        ((contDiff_succ_iff_fderiv.mp (by rwa [Nat.cast_succ] at hf)).2.2)
    exact ⟨fun h => absurd h (by simp),
      contDiff_intervalIntegral_Icc_nat m
        (fun p : E × ℝ => (fderiv ℝ f p).comp (ContinuousLinearMap.inl ℝ E ℝ)) hcd⟩

theorem contDiff_intervalIntegral_Icc {E F : Type}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
    {f : E × ℝ → F} (hf : ContDiff ℝ ∞ f) :
    ContDiff ℝ ∞ (fun x => ∫ t in (0 : ℝ)..1, f (x, t)) :=
  contDiff_infty.mpr fun m => contDiff_intervalIntegral_Icc_nat m f (hf.of_le (by exact_mod_cast le_top))

/-! ### 2. Smooth quotient `Q(s, y)` for `π sin(π s y) - π s sin(π y)` -/

/-- Auxiliary smooth function `sinc(π w) = ∫₀¹ cos(π w v) dv`. -/
def sincPi (w : ℝ) : ℝ :=
  ∫ v in (0 : ℝ)..1, Real.cos (Real.pi * w * v)

theorem mul_sincPi (w : ℝ) : Real.pi * w * sincPi w = Real.sin (Real.pi * w) := by
  unfold sincPi
  rw [← intervalIntegral.integral_const_mul]
  have hderiv : ∀ v ∈ Set.uIcc (0 : ℝ) 1,
      HasDerivAt (fun t => Real.sin (Real.pi * w * t)) (Real.pi * w * Real.cos (Real.pi * w * v)) v := by
    intro v _
    have h1 : HasDerivAt (fun t => Real.pi * w * t) (Real.pi * w) v := by
      simpa using (hasDerivAt_id v).const_mul (Real.pi * w)
    exact (Real.hasDerivAt_sin (Real.pi * w * v)).comp v h1 |>.congr_deriv (by ring)
  have hint : IntervalIntegrable (fun v => Real.pi * w * Real.cos (Real.pi * w * v)) volume 0 1 :=
    (Continuous.intervalIntegrable (by fun_prop) 0 1)
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint]
  simp

theorem hasDerivAt_sincPi (w : ℝ) :
    HasDerivAt sincPi (-Real.pi * ∫ v in (0 : ℝ)..1, v * Real.sin (Real.pi * w * v)) w := by
  have hf : ContDiff ℝ 1 (fun p : ℝ × ℝ => Real.cos (Real.pi * p.1 * p.2)) :=
    (Real.contDiff_cos.comp ((contDiff_const.mul contDiff_fst).mul contDiff_snd)).of_le
      (by exact_mod_cast le_top)
  have h := hasFDerivAt_intervalIntegral_Icc hf w
  have h1 : HasDerivAt sincPi
      ((∫ v in (0 : ℝ)..1, (fderiv ℝ (fun p : ℝ × ℝ => Real.cos (Real.pi * p.1 * p.2)) (w, v)).comp
        (ContinuousLinearMap.inl ℝ ℝ ℝ)) 1) w := h.hasDerivAt
  refine h1.congr_deriv ?_
  have hpt : ∀ v : ℝ,
      ((fderiv ℝ (fun p : ℝ × ℝ => Real.cos (Real.pi * p.1 * p.2)) (w, v)).comp
        (ContinuousLinearMap.inl ℝ ℝ ℝ)) (1 : ℝ) = -(Real.pi * (v * Real.sin (Real.pi * w * v))) := by
    intro v
    have hd : HasDerivAt (fun x => Real.cos (Real.pi * x * v))
        (-(Real.pi * (v * Real.sin (Real.pi * w * v)))) w := by
      have ha : HasDerivAt (fun x => Real.pi * x * v) (Real.pi * v) w := by
        simpa using ((hasDerivAt_id w).const_mul Real.pi).mul_const v
      have hc := (Real.hasDerivAt_cos (Real.pi * w * v)).comp w ha
      exact hc.congr_deriv (by ring)
    have hinl : HasFDerivAt (fun x : ℝ => (x, v)) (ContinuousLinearMap.inl ℝ ℝ ℝ) w :=
      (hasFDerivAt_id (𝕜 := ℝ) w).prod (hasFDerivAt_const (𝕜 := ℝ) v w)
    have hcomp : HasFDerivAt (fun x => Real.cos (Real.pi * x * v))
        ((fderiv ℝ (fun p : ℝ × ℝ => Real.cos (Real.pi * p.1 * p.2)) (w, v)).comp
          (ContinuousLinearMap.inl ℝ ℝ ℝ)) w := by
      change HasFDerivAt ((fun p : ℝ × ℝ => Real.cos (Real.pi * p.1 * p.2)) ∘ fun x => (x, v)) _ w
      exact ((hf.differentiable le_rfl (w, v)).hasFDerivAt).comp w hinl
    simpa using congrArg (fun L : ℝ →L[ℝ] ℝ => L 1) (hcomp.unique hd.hasFDerivAt)
  have hcont_L : Continuous (fun v : ℝ =>
      (fderiv ℝ (fun p : ℝ × ℝ => Real.cos (Real.pi * p.1 * p.2)) (w, v)).comp
        (ContinuousLinearMap.inl ℝ ℝ ℝ)) :=
    ((ContinuousLinearMap.compL ℝ ℝ (ℝ × ℝ) ℝ).flip (ContinuousLinearMap.inl ℝ ℝ ℝ)).continuous.comp
      ((hf.continuous_fderiv le_rfl).comp (continuous_const.prod_mk continuous_id))
  have hcomm := (ContinuousLinearMap.apply ℝ ℝ (1 : ℝ)).intervalIntegral_comp_comm
    (hcont_L.intervalIntegrable (μ := volume) 0 1)
  have hcomm' : (∫ v in (0 : ℝ)..1,
      (fderiv ℝ (fun p : ℝ × ℝ => Real.cos (Real.pi * p.1 * p.2)) (w, v)).comp
        (ContinuousLinearMap.inl ℝ ℝ ℝ)) (1 : ℝ) =
      ∫ v in (0 : ℝ)..1,
        ((fderiv ℝ (fun p : ℝ × ℝ => Real.cos (Real.pi * p.1 * p.2)) (w, v)).comp
          (ContinuousLinearMap.inl ℝ ℝ ℝ)) (1 : ℝ) := hcomm.symm
  rw [hcomm']
  simp only [hpt, intervalIntegral.integral_neg, intervalIntegral.integral_const_mul]
  ring

/-- Smooth function `Q(s, y)` satisfying `s * (1 - s) * y * Q s y = π sin(π s y) - π s sin(π y)`. -/
def Q (s y : ℝ) : ℝ :=
  Real.pi ^ 3 * y *
    ∫ u in (0 : ℝ)..1, ∫ v in (0 : ℝ)..1, v * Real.sin (Real.pi * ((s + u * (1 - s)) * y) * v)

theorem contDiff_Q : ContDiff ℝ ∞ (fun p : ℝ × ℝ => Q p.1 p.2) := by
  have hintegrand : ContDiff ℝ ∞ (fun p : ((ℝ × ℝ) × ℝ) × ℝ =>
      p.2 * Real.sin (Real.pi * ((p.1.1.1 + p.1.2 * (1 - p.1.1.1)) * p.1.1.2) * p.2)) := by
    have hs : ContDiff ℝ ∞ (fun p : ((ℝ × ℝ) × ℝ) × ℝ => p.1.1.1) :=
      contDiff_fst.comp (contDiff_fst.comp contDiff_fst)
    have hy : ContDiff ℝ ∞ (fun p : ((ℝ × ℝ) × ℝ) × ℝ => p.1.1.2) :=
      contDiff_snd.comp (contDiff_fst.comp contDiff_fst)
    have hu : ContDiff ℝ ∞ (fun p : ((ℝ × ℝ) × ℝ) × ℝ => p.1.2) :=
      contDiff_snd.comp contDiff_fst
    have hv : ContDiff ℝ ∞ (fun p : ((ℝ × ℝ) × ℝ) × ℝ => p.2) := contDiff_snd
    exact hv.mul (Real.contDiff_sin.comp
      ((contDiff_const.mul ((hs.add (hu.mul (contDiff_const.sub hs))).mul hy)).mul hv))
  have hinner : ContDiff ℝ ∞ (fun q : (ℝ × ℝ) × ℝ =>
      ∫ v in (0 : ℝ)..1, v * Real.sin (Real.pi * ((q.1.1 + q.2 * (1 - q.1.1)) * q.1.2) * v)) :=
    contDiff_intervalIntegral_Icc (E := (ℝ × ℝ) × ℝ) (F := ℝ) hintegrand
  have houter : ContDiff ℝ ∞ (fun p : ℝ × ℝ =>
      ∫ u in (0 : ℝ)..1, ∫ v in (0 : ℝ)..1,
        v * Real.sin (Real.pi * ((p.1 + u * (1 - p.1)) * p.2) * v)) :=
    contDiff_intervalIntegral_Icc (E := ℝ × ℝ) (F := ℝ) hinner
  exact (contDiff_const.mul contDiff_snd).mul houter

theorem mul_Q_eq (s y : ℝ) :
    s * (1 - s) * y * Q s y = Real.pi * Real.sin (Real.pi * (s * y)) - Real.pi * s * Real.sin (Real.pi * y) := by
  have hderiv : ∀ u ∈ Set.uIcc (0 : ℝ) 1,
      HasDerivAt (fun t => sincPi ((s + t * (1 - s)) * y))
        (-Real.pi * (1 - s) * y *
          ∫ v in (0 : ℝ)..1, v * Real.sin (Real.pi * ((s + u * (1 - s)) * y) * v)) u := by
    intro u _
    have harg : HasDerivAt (fun t => (s + t * (1 - s)) * y) ((1 - s) * y) u := by
      have h1 : HasDerivAt (fun t => s + t * (1 - s)) (1 - s) u := by
        simpa using ((hasDerivAt_id u).mul_const (1 - s)).const_add s
      exact (h1.mul_const y).congr_deriv (by ring)
    have hc := (hasDerivAt_sincPi ((s + u * (1 - s)) * y)).comp u harg
    exact hc.congr_deriv (by ring)
  have hcont_inner : Continuous (fun u : ℝ =>
      ∫ v in (0 : ℝ)..1, v * Real.sin (Real.pi * ((s + u * (1 - s)) * y) * v)) :=
    intervalIntegral.continuous_parametric_intervalIntegral_of_continuous' (by fun_prop) 0 1
  have hint : IntervalIntegrable (fun u => -Real.pi * (1 - s) * y *
      ∫ v in (0 : ℝ)..1, v * Real.sin (Real.pi * ((s + u * (1 - s)) * y) * v)) volume 0 1 :=
    (continuous_const.mul hcont_inner).intervalIntegrable 0 1
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint
  rw [intervalIntegral.integral_const_mul] at hftc
  have hsub : sincPi (s * y) - sincPi y =
      Real.pi * (1 - s) * y *
        ∫ u in (0 : ℝ)..1, ∫ v in (0 : ℝ)..1,
          v * Real.sin (Real.pi * ((s + u * (1 - s)) * y) * v) := by
    have h0 : (s + (0 : ℝ) * (1 - s)) * y = s * y := by ring
    have h1 : (s + (1 : ℝ) * (1 - s)) * y = y := by ring
    rw [h0, h1] at hftc
    linarith only [hftc]
  have h1 := mul_sincPi (s * y)
  have h2 := mul_sincPi y
  unfold Q
  calc s * (1 - s) * y *
        (Real.pi ^ 3 * y *
          ∫ u in (0 : ℝ)..1, ∫ v in (0 : ℝ)..1,
            v * Real.sin (Real.pi * ((s + u * (1 - s)) * y) * v))
      = Real.pi ^ 2 * s * y *
        (Real.pi * (1 - s) * y *
          ∫ u in (0 : ℝ)..1, ∫ v in (0 : ℝ)..1,
            v * Real.sin (Real.pi * ((s + u * (1 - s)) * y) * v)) := by ring
    _ = Real.pi ^ 2 * s * y * (sincPi (s * y) - sincPi y) := by rw [hsub]
    _ = Real.pi * (Real.pi * (s * y) * sincPi (s * y)) - Real.pi * s * (Real.pi * y * sincPi y) := by ring
    _ = Real.pi * Real.sin (Real.pi * (s * y)) - Real.pi * s * Real.sin (Real.pi * y) := by rw [h1, h2]

/-! ### 3. Nested `1`-periodic simplex map `angleSimplex` and autonomous vector field `angleVel` -/

/-- Tail product `∏_{j ≥ m} sin²(π u_j)` (equals `1` for `m = n`). -/
def angleSimplexTail (n : ℕ) (u : Fin n → ℝ) (m : ℕ) : ℝ :=
  ∏ j : Fin n, if m ≤ j.val then (Real.sin (Real.pi * u j)) ^ 2 else 1

theorem angleSimplexTail_eq_one_of_ge (n : ℕ) (u : Fin n → ℝ) {m : ℕ} (hm : n ≤ m) :
    angleSimplexTail n u m = 1 := by
  unfold angleSimplexTail
  refine Finset.prod_eq_one fun j _ => ?_
  rw [if_neg (by omega)]

theorem angleSimplexTail_step (n : ℕ) (u : Fin n → ℝ) (k : Fin n) :
    angleSimplexTail n u k.val =
      (Real.sin (Real.pi * u k)) ^ 2 * angleSimplexTail n u (k.val + 1) := by
  unfold angleSimplexTail
  rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ k)]
  rw [if_pos le_rfl]
  congr 1
  rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ k)]
  rw [if_neg (by omega), one_mul]
  refine Finset.prod_congr rfl fun j hj => ?_
  have hne : j.val ≠ k.val := fun h => (Finset.mem_erase.mp hj).1 (Fin.ext h)
  by_cases h1 : k.val ≤ j.val
  · rw [if_pos h1, if_pos (by omega)]
  · rw [if_neg h1, if_neg (by omega)]

theorem angleSimplexTail_mem_Icc (n : ℕ) (u : Fin n → ℝ) (m : ℕ) :
    0 ≤ angleSimplexTail n u m ∧ angleSimplexTail n u m ≤ 1 := by
  unfold angleSimplexTail
  constructor
  · exact Finset.prod_nonneg fun j _ => by split_ifs <;> positivity
  · exact Finset.prod_le_one (fun j _ => by split_ifs <;> positivity) fun j _ => by
      split_ifs
      · exact Real.sin_sq_le_one _
      · exact le_rfl

theorem angleSimplexTail_mono (n : ℕ) (u : Fin n → ℝ) {m₁ m₂ : ℕ} (hm : m₁ ≤ m₂) :
    angleSimplexTail n u m₁ ≤ angleSimplexTail n u m₂ := by
  unfold angleSimplexTail
  refine Finset.prod_le_prod (fun j _ => by split_ifs <;> positivity) fun j _ => ?_
  by_cases h2 : m₂ ≤ j.val
  · rw [if_pos (hm.trans h2), if_pos h2]
  · rw [if_neg h2]
    split_ifs
    · exact Real.sin_sq_le_one _
    · exact le_rfl

theorem angleSimplexTail_periodic (n : ℕ) (u u' : Fin n → ℝ) (m : ℕ)
    (h : ∀ j, ∃ k : ℤ, u' j = u j + k) :
    angleSimplexTail n u' m = angleSimplexTail n u m := by
  unfold angleSimplexTail
  refine Finset.prod_congr rfl fun j _ => ?_
  split_ifs
  · obtain ⟨k, hk⟩ := h j
    have hsin : (Real.sin (Real.pi * u' j)) ^ 2 = (Real.sin (Real.pi * u j)) ^ 2 := by
      rw [hk, mul_add, mul_comm Real.pi (k : ℝ), Real.sin_add_int_mul_pi, mul_pow]
      have h1 : ((-1 : ℝ) ^ k) ^ 2 = 1 := by
        rw [← zpow_natCast, ← zpow_mul, mul_comm k ((2 : ℕ) : ℤ), zpow_mul]
        norm_num
      rw [h1, one_mul]
    exact hsin
  · rfl

theorem contDiff_angleSimplexTail (n : ℕ) (m : ℕ) :
    ContDiff ℝ ∞ (fun u : Fin n → ℝ => angleSimplexTail n u m) := by
  unfold angleSimplexTail
  have hfin : ∀ s : Finset (Fin n),
      ContDiff ℝ ∞ (fun u : Fin n → ℝ => ∏ j ∈ s, if m ≤ j.val then (Real.sin (Real.pi * u j)) ^ 2 else 1) := by
    intro s
    induction s using Finset.induction_on with
    | empty => simpa using (contDiff_const : ContDiff ℝ ∞ (fun _ : Fin n → ℝ => (1 : ℝ)))
    | @insert a s ha ih =>
      have h1 : ContDiff ℝ ∞ (fun u : Fin n → ℝ => if m ≤ a.val then (Real.sin (Real.pi * u a)) ^ 2 else 1) := by
        split_ifs
        · exact (Real.contDiff_sin.comp (contDiff_const.mul (contDiff_apply ℝ ℝ a))).pow 2
        · exact contDiff_const
      simpa [Finset.prod_insert ha] using h1.mul ih
  exact hfin Finset.univ

/-- Smooth `1`-periodic map `(Fin n → ℝ) → AN.FloerSimplex n` with `x_k(u) = ∏_{j ≥ k} sin²(π u_j)`. -/
def angleSimplex (n : ℕ) (u : Fin n → ℝ) : AN.FloerSimplex n :=
  ⟨fun k => angleSimplexTail n u k.val,
    ⟨fun _ _ h => angleSimplexTail_mono n u h, fun k => angleSimplexTail_mem_Icc n u k.val⟩⟩

theorem angleSimplex_periodic (n : ℕ) (u u' : Fin n → ℝ)
    (h : ∀ j, ∃ k : ℤ, u' j = u j + k) :
    angleSimplex n u' = angleSimplex n u := by
  apply Subtype.ext
  funext k
  exact angleSimplexTail_periodic n u u' k.val h

theorem contDiff_angleSimplex_val (n : ℕ) :
    ContDiff ℝ ∞ (fun u : Fin n → ℝ => (angleSimplex n u).val) :=
  contDiff_pi.mpr fun k => contDiff_angleSimplexTail n k.val

/-- Smooth `1`-periodic autonomous vector field on `(ℝ / ℤ)^n` lifting the Morse flow
(normalized for the rescaling factor `a = r / (2π)`). -/
def angleVel (n : ℕ) (u : Fin n → ℝ) (k : Fin n) : ℝ :=
  (1 / 2) * Real.sin (2 * Real.pi * u k) *
    Q ((Real.sin (Real.pi * u k)) ^ 2) (angleSimplexTail n u (k.val + 1))

theorem angleVel_periodic (n : ℕ) (u u' : Fin n → ℝ)
    (h : ∀ j, ∃ m : ℤ, u' j = u j + m) :
    angleVel n u' = angleVel n u := by
  funext k
  unfold angleVel
  obtain ⟨m, hm⟩ := h k
  have hsin2 : Real.sin (2 * Real.pi * u' k) = Real.sin (2 * Real.pi * u k) := by
    rw [hm, mul_add]
    simpa [mul_comm, mul_assoc] using Real.sin_add_int_mul_two_pi (2 * Real.pi * u k) m
  have hsin1 : (Real.sin (Real.pi * u' k)) ^ 2 = (Real.sin (Real.pi * u k)) ^ 2 := by
    rw [hm, mul_add, mul_comm Real.pi (m : ℝ), Real.sin_add_int_mul_pi, mul_pow]
    have h1 : ((-1 : ℝ) ^ m) ^ 2 = 1 := by
      rw [← zpow_natCast, ← zpow_mul, mul_comm m ((2 : ℕ) : ℤ), zpow_mul]
      norm_num
    rw [h1, one_mul]
  rw [hsin2, hsin1, angleSimplexTail_periodic n u u' (k.val + 1) h]

theorem contDiff_angleVel (n : ℕ) :
    ContDiff ℝ ∞ (angleVel n) := by
  refine contDiff_pi.mpr fun k => ?_
  unfold angleVel
  have h1 : ContDiff ℝ ∞ (fun u : Fin n → ℝ => (1 / 2 : ℝ) * Real.sin (2 * Real.pi * u k)) :=
    contDiff_const.mul (Real.contDiff_sin.comp (contDiff_const.mul (contDiff_apply ℝ ℝ k)))
  have h2 : ContDiff ℝ ∞ (fun u : Fin n → ℝ => (Real.sin (Real.pi * u k)) ^ 2) :=
    (Real.contDiff_sin.comp (contDiff_const.mul (contDiff_apply ℝ ℝ k))).pow 2
  have h3 : ContDiff ℝ ∞ (fun u : Fin n → ℝ => angleSimplexTail n u (k.val + 1)) :=
    contDiff_angleSimplexTail n (k.val + 1)
  exact h1.mul (contDiff_Q.comp (h2.prod h3))

/-! ### 4. Explicit global smooth lift `liftAngles r ℓ` of any rescaled Morse path -/

/-- Extended coordinate `extCoord ℓ s m`: equals `(ℓ s).val m` for `m < n` and `1` for `m ≥ n`. -/
def extCoord {n : ℕ} (ℓ : ℝ → AN.FloerSimplex n) (s : ℝ) (m : ℕ) : ℝ :=
  if h : m < n then (ℓ s).val ⟨m, h⟩ else 1

theorem extCoord_mem_Icc {n : ℕ} (ℓ : ℝ → AN.FloerSimplex n) (s : ℝ) (m : ℕ) :
    0 ≤ extCoord ℓ s m ∧ extCoord ℓ s m ≤ 1 := by
  unfold extCoord
  split_ifs with h
  · exact (ℓ s).property.2 ⟨m, h⟩
  · exact ⟨zero_le_one, le_rfl⟩

theorem extCoord_mono {n : ℕ} (ℓ : ℝ → AN.FloerSimplex n) (s : ℝ) {m₁ m₂ : ℕ} (hm : m₁ ≤ m₂) :
    extCoord ℓ s m₁ ≤ extCoord ℓ s m₂ := by
  unfold extCoord
  split_ifs with h1 h2
  · exact (ℓ s).property.1 (show (⟨m₁, h1⟩ : Fin n) ≤ ⟨m₂, h2⟩ from hm)
  · exact ((ℓ s).property.2 ⟨m₁, h1⟩).2
  · omega
  · exact le_rfl

theorem extCoord_eq_morseFlow1 {n : ℕ} {r : ℝ} {ℓ : ℝ → AN.FloerSimplex n}
    (hℓ : IsRescaledMorsePath r ℓ) (s : ℝ) (m : ℕ) :
    extCoord ℓ s m = morseFlow1 (r * s) (extCoord ℓ 0 m) := by
  unfold extCoord
  split_ifs with h
  · have hflow := isRescaledMorsePath_eq_morseFlow hℓ 0 s
    rw [zero_add] at hflow
    exact congrArg (fun p : AN.FloerSimplex n => p.val ⟨m, h⟩) hflow
  · exact (morseFlow1_one (r * s)).symm

theorem hasDerivAt_extCoord {n : ℕ} {r : ℝ} {ℓ : ℝ → AN.FloerSimplex n}
    (hℓ : IsRescaledMorsePath r ℓ) (s : ℝ) (m : ℕ) :
    HasDerivAt (fun s' => extCoord ℓ s' m) (r * (Real.pi * Real.sin (Real.pi * extCoord ℓ s m))) s := by
  unfold extCoord
  split_ifs with h
  · simpa [AN.FloerSimplex.velocity] using hℓ.2.2.2 s ⟨m, h⟩
  · simpa [Real.sin_pi] using hasDerivAt_const s (1 : ℝ)

theorem contDiff_extCoord {n : ℕ} {r : ℝ} {ℓ : ℝ → AN.FloerSimplex n}
    (hℓ : IsRescaledMorsePath r ℓ) (m : ℕ) :
    ContDiff ℝ ∞ (fun s => extCoord ℓ s m) := by
  unfold extCoord
  split_ifs with h
  · exact ((contDiff_apply ℝ ℝ (⟨m, h⟩ : Fin n)).comp (hℓ.2.2.1.of_le le_top))
  · exact contDiff_const

/-- Explicit global smooth lift of a rescaled Morse path `ℓ` into `(Fin n → ℝ)`. -/
def liftAngles {n : ℕ} (ℓ : ℝ → AN.FloerSimplex n) (s : ℝ) (k : Fin n) : ℝ :=
  let a0 := extCoord ℓ 0 k.val
  let b0 := extCoord ℓ 0 (k.val + 1)
  if a0 = 0 then 0
  else if a0 = b0 then 1 / 2
  else
    let q := extCoord ℓ s k.val / extCoord ℓ s (k.val + 1)
    (1 / Real.pi) * Real.arctan (Real.sqrt (q / (1 - q)))

private theorem sin_sq_arctan_sqrt {q : ℝ} (hq0 : 0 < q) (hq1 : q < 1) :
    (Real.sin (Real.arctan (Real.sqrt (q / (1 - q))))) ^ 2 = q := by
  rw [Real.sin_arctan]
  have h1q : 0 < 1 - q := by linarith only [hq1]
  have hrat : 0 < q / (1 - q) := div_pos hq0 h1q
  rw [div_pow, Real.sq_sqrt hrat.le, Real.sq_sqrt (by positivity : 0 ≤ 1 + q / (1 - q))]
  have h1q_ne : 1 - q ≠ 0 := h1q.ne'
  field_simp [h1q_ne]

theorem sin_sq_liftAngles {n : ℕ} {r : ℝ} {ℓ : ℝ → AN.FloerSimplex n}
    (hℓ : IsRescaledMorsePath r ℓ) (s : ℝ) (k : Fin n) :
    (Real.sin (Real.pi * liftAngles ℓ s k)) ^ 2 * extCoord ℓ s (k.val + 1) = extCoord ℓ s k.val := by
  unfold liftAngles
  dsimp only
  have ha_ge : 0 ≤ extCoord ℓ 0 k.val := (extCoord_mem_Icc ℓ 0 k.val).1
  have hab : extCoord ℓ 0 k.val ≤ extCoord ℓ 0 (k.val + 1) := extCoord_mono ℓ 0 (Nat.le_succ _)
  have hb_le : extCoord ℓ 0 (k.val + 1) ≤ 1 := (extCoord_mem_Icc ℓ 0 (k.val + 1)).2
  split_ifs with ha0 hab_eq
  · have hls : extCoord ℓ s k.val = 0 := by
      rw [extCoord_eq_morseFlow1 hℓ s k.val, ha0, morseFlow1_zero]
    simp [hls]
  · have hls : extCoord ℓ s k.val = extCoord ℓ s (k.val + 1) := by
      rw [extCoord_eq_morseFlow1 hℓ s k.val, extCoord_eq_morseFlow1 hℓ s (k.val + 1), hab_eq]
    rw [show Real.pi * (1 / 2 : ℝ) = Real.pi / 2 by ring, Real.sin_pi_div_two]
    simp [hls]
  · have ha_pos : 0 < extCoord ℓ 0 k.val := lt_of_le_of_ne ha_ge (Ne.symm ha0)
    have hab_lt : extCoord ℓ 0 k.val < extCoord ℓ 0 (k.val + 1) := lt_of_le_of_ne hab hab_eq
    have ha_s_pos : 0 < extCoord ℓ s k.val := by
      rw [extCoord_eq_morseFlow1 hℓ s k.val]
      calc (0 : ℝ) = morseFlow1 (r * s) 0 := (morseFlow1_zero (r * s)).symm
        _ < morseFlow1 (r * s) (extCoord ℓ 0 k.val) :=
          morseFlow1_strictMono (r * s) le_rfl ha_pos (hab.trans hb_le)
    have hab_s_lt : extCoord ℓ s k.val < extCoord ℓ s (k.val + 1) := by
      rw [extCoord_eq_morseFlow1 hℓ s k.val, extCoord_eq_morseFlow1 hℓ s (k.val + 1)]
      exact morseFlow1_strictMono (r * s) ha_ge hab_lt hb_le
    have hb_s_pos : 0 < extCoord ℓ s (k.val + 1) := ha_s_pos.trans hab_s_lt
    set q : ℝ := extCoord ℓ s k.val / extCoord ℓ s (k.val + 1)
    have hq0 : 0 < q := div_pos ha_s_pos hb_s_pos
    have hq1 : q < 1 := (div_lt_one hb_s_pos).mpr hab_s_lt
    have hpi_mul : Real.pi * ((1 / Real.pi) * Real.arctan (Real.sqrt (q / (1 - q)))) =
        Real.arctan (Real.sqrt (q / (1 - q))) := by
      field_simp [Real.pi_pos.ne']
    rw [hpi_mul, sin_sq_arctan_sqrt hq0 hq1]
    exact div_mul_cancel₀ _ hb_s_pos.ne'

theorem angleSimplexTail_liftAngles {n : ℕ} {r : ℝ} {ℓ : ℝ → AN.FloerSimplex n}
    (hℓ : IsRescaledMorsePath r ℓ) (s : ℝ) :
    ∀ m : ℕ, m ≤ n → angleSimplexTail n (liftAngles ℓ s) m = extCoord ℓ s m := by
  suffices h : ∀ d m : ℕ, m + d = n → angleSimplexTail n (liftAngles ℓ s) m = extCoord ℓ s m from
    fun m hm => h (n - m) m (Nat.add_sub_of_le hm)
  intro d
  induction d with
  | zero =>
    intro m hm
    have hmn : m = n := by omega
    rw [hmn, angleSimplexTail_eq_one_of_ge n _ le_rfl]
    simp [extCoord]
  | succ d ih =>
    intro m hm
    have hlt : m < n := by omega
    let k : Fin n := ⟨m, hlt⟩
    have hstep := angleSimplexTail_step n (liftAngles ℓ s) k
    have hrec := ih (m + 1) (by omega)
    change angleSimplexTail n (liftAngles ℓ s) k.val = _
    rw [hstep, hrec]
    exact sin_sq_liftAngles hℓ s k

theorem angleSimplex_liftAngles {n : ℕ} {r : ℝ} {ℓ : ℝ → AN.FloerSimplex n}
    (hℓ : IsRescaledMorsePath r ℓ) (s : ℝ) :
    angleSimplex n (liftAngles ℓ s) = ℓ s := by
  apply Subtype.ext
  funext k
  change angleSimplexTail n (liftAngles ℓ s) k.val = (ℓ s).val k
  rw [angleSimplexTail_liftAngles hℓ s k.val k.isLt.le]
  simp [extCoord, k.isLt]

theorem contDiff_liftAngles {n : ℕ} {r : ℝ} {ℓ : ℝ → AN.FloerSimplex n}
    (hℓ : IsRescaledMorsePath r ℓ) :
    ContDiff ℝ ∞ (liftAngles ℓ) := by
  refine contDiff_pi.mpr fun k => ?_
  unfold liftAngles
  dsimp only
  split_ifs with ha0 hab_eq
  · exact contDiff_const
  · exact contDiff_const
  · have ha_ge : 0 ≤ extCoord ℓ 0 k.val := (extCoord_mem_Icc ℓ 0 k.val).1
    have hab : extCoord ℓ 0 k.val ≤ extCoord ℓ 0 (k.val + 1) := extCoord_mono ℓ 0 (Nat.le_succ _)
    have hb_le : extCoord ℓ 0 (k.val + 1) ≤ 1 := (extCoord_mem_Icc ℓ 0 (k.val + 1)).2
    have ha_pos : 0 < extCoord ℓ 0 k.val := lt_of_le_of_ne ha_ge (Ne.symm ha0)
    have hab_lt : extCoord ℓ 0 k.val < extCoord ℓ 0 (k.val + 1) := lt_of_le_of_ne hab hab_eq
    have hbounds : ∀ s : ℝ, 0 < extCoord ℓ s k.val ∧ extCoord ℓ s k.val < extCoord ℓ s (k.val + 1) := fun s => by
      constructor
      · rw [extCoord_eq_morseFlow1 hℓ s k.val]
        calc (0 : ℝ) = morseFlow1 (r * s) 0 := (morseFlow1_zero (r * s)).symm
          _ < morseFlow1 (r * s) (extCoord ℓ 0 k.val) :=
            morseFlow1_strictMono (r * s) le_rfl ha_pos (hab.trans hb_le)
      · rw [extCoord_eq_morseFlow1 hℓ s k.val, extCoord_eq_morseFlow1 hℓ s (k.val + 1)]
        exact morseFlow1_strictMono (r * s) ha_ge hab_lt hb_le
    have hq_cd : ContDiff ℝ ∞ (fun s => extCoord ℓ s k.val / extCoord ℓ s (k.val + 1)) :=
      (contDiff_extCoord hℓ k.val).div (contDiff_extCoord hℓ (k.val + 1))
        fun s => ((hbounds s).1.trans (hbounds s).2).ne'
    have hrat_cd : ContDiff ℝ ∞ (fun s =>
        (extCoord ℓ s k.val / extCoord ℓ s (k.val + 1)) /
          (1 - extCoord ℓ s k.val / extCoord ℓ s (k.val + 1))) :=
      hq_cd.div (contDiff_const.sub hq_cd) fun s => by
        have hlt := (div_lt_one ((hbounds s).1.trans (hbounds s).2)).mpr (hbounds s).2
        linarith only [hlt]
    have hsqrt_cd : ContDiff ℝ ∞ (fun s =>
        Real.sqrt ((extCoord ℓ s k.val / extCoord ℓ s (k.val + 1)) /
          (1 - extCoord ℓ s k.val / extCoord ℓ s (k.val + 1)))) := by
      rw [contDiff_iff_contDiffAt]
      intro s
      have hb_pos := (hbounds s).1.trans (hbounds s).2
      have hq_pos : 0 < extCoord ℓ s k.val / extCoord ℓ s (k.val + 1) := div_pos (hbounds s).1 hb_pos
      have hq_lt1 : extCoord ℓ s k.val / extCoord ℓ s (k.val + 1) < 1 := (div_lt_one hb_pos).mpr (hbounds s).2
      have hne : (extCoord ℓ s k.val / extCoord ℓ s (k.val + 1)) /
          (1 - extCoord ℓ s k.val / extCoord ℓ s (k.val + 1)) ≠ 0 :=
        (div_pos hq_pos (by linarith only [hq_lt1])).ne'
      have hsq_eq : Real.sqrt = fun x : ℝ => x ^ (1 / 2 : ℝ) := funext Real.sqrt_eq_rpow
      rw [hsq_eq]
      have hcd_rpow : ContDiffAt ℝ ∞ (fun x : ℝ => x ^ (1 / 2 : ℝ))
          ((extCoord ℓ s k.val / extCoord ℓ s (k.val + 1)) /
            (1 - extCoord ℓ s k.val / extCoord ℓ s (k.val + 1))) :=
        contDiffAt_infty.mpr fun m => Real.contDiffAt_rpow_const (n := m) (Or.inl hne)
      exact hcd_rpow.comp s hrat_cd.contDiffAt
    exact contDiff_const.mul (Real.contDiff_arctan.comp hsqrt_cd)

theorem hasDerivAt_liftAngles {n : ℕ} {r : ℝ} {ℓ : ℝ → AN.FloerSimplex n}
    (hℓ : IsRescaledMorsePath r ℓ) (s : ℝ) (k : Fin n) :
    HasDerivAt (fun s' => liftAngles ℓ s' k)
      ((r / (2 * Real.pi)) * angleVel n (liftAngles ℓ s) k) s := by
  have hpi : 0 < Real.pi := Real.pi_pos
  have hpi_ne : Real.pi ≠ 0 := hpi.ne'
  have hdiff : DifferentiableAt ℝ (fun s' => liftAngles ℓ s' k) s :=
    ((contDiff_apply ℝ ℝ k).comp (contDiff_liftAngles hℓ)).differentiable (by exact_mod_cast le_top) s
  refine hdiff.hasDerivAt.congr_deriv ?_
  -- Check the three cases of `liftAngles ℓ · k`:
  have ha_ge : 0 ≤ extCoord ℓ 0 k.val := (extCoord_mem_Icc ℓ 0 k.val).1
  have hab : extCoord ℓ 0 k.val ≤ extCoord ℓ 0 (k.val + 1) := extCoord_mono ℓ 0 (Nat.le_succ _)
  have hb_le : extCoord ℓ 0 (k.val + 1) ≤ 1 := (extCoord_mem_Icc ℓ 0 (k.val + 1)).2
  by_cases ha0 : extCoord ℓ 0 k.val = 0
  · have hconst : (fun s' => liftAngles ℓ s' k) = fun _ => 0 := funext fun s' => by
      simp [liftAngles, ha0]
    rw [hconst, deriv_const]
    unfold angleVel
    simp [liftAngles, ha0]
  · by_cases hab_eq : extCoord ℓ 0 k.val = extCoord ℓ 0 (k.val + 1)
    · have hb0 : extCoord ℓ 0 (k.val + 1) ≠ 0 := by rwa [← hab_eq]
      have hconst : (fun s' => liftAngles ℓ s' k) = fun _ => 1 / 2 := funext fun s' => by
        simp [liftAngles, ha0, hab_eq, hb0]
      rw [hconst, deriv_const]
      unfold angleVel
      have hval : liftAngles ℓ s k = 1 / 2 := by simp [liftAngles, ha0, hab_eq, hb0]
      rw [hval, show 2 * Real.pi * (1 / 2 : ℝ) = Real.pi by ring, Real.sin_pi]
      ring
    · -- Interior case `0 < a(s) < b(s) ≤ 1`: differentiate `sin²(π u_k(s)) = a(s) / b(s)`!
      have ha_pos : 0 < extCoord ℓ 0 k.val := lt_of_le_of_ne ha_ge (Ne.symm ha0)
      have hab_lt : extCoord ℓ 0 k.val < extCoord ℓ 0 (k.val + 1) := lt_of_le_of_ne hab hab_eq
      have ha_s_pos : 0 < extCoord ℓ s k.val := by
        rw [extCoord_eq_morseFlow1 hℓ s k.val]
        calc (0 : ℝ) = morseFlow1 (r * s) 0 := (morseFlow1_zero (r * s)).symm
          _ < morseFlow1 (r * s) (extCoord ℓ 0 k.val) :=
            morseFlow1_strictMono (r * s) le_rfl ha_pos (hab.trans hb_le)
      have hab_s_lt : extCoord ℓ s k.val < extCoord ℓ s (k.val + 1) := by
        rw [extCoord_eq_morseFlow1 hℓ s k.val, extCoord_eq_morseFlow1 hℓ s (k.val + 1)]
        exact morseFlow1_strictMono (r * s) ha_ge hab_lt hb_le
      have hb_s_pos : 0 < extCoord ℓ s (k.val + 1) := ha_s_pos.trans hab_s_lt
      have hb_s_ne : extCoord ℓ s (k.val + 1) ≠ 0 := hb_s_pos.ne'
      set u := liftAngles ℓ s k
      set q := extCoord ℓ s k.val / extCoord ℓ s (k.val + 1)
      have hq0 : 0 < q := div_pos ha_s_pos hb_s_pos
      have hq1 : q < 1 := (div_lt_one hb_s_pos).mpr hab_s_lt
      have hu_eq : u = (1 / Real.pi) * Real.arctan (Real.sqrt (q / (1 - q))) := by
        simp [u, q, liftAngles, ha0, hab_eq]
      have hsin2_pos : 0 < Real.sin (2 * Real.pi * u) := by
        have harg : 2 * Real.pi * u = 2 * Real.arctan (Real.sqrt (q / (1 - q))) := by
          rw [hu_eq]; field_simp [hpi_ne]; ring
        rw [harg]
        have hsqrt_pos : 0 < Real.sqrt (q / (1 - q)) := Real.sqrt_pos.mpr (div_pos hq0 (by linarith only [hq1]))
        have hat0 : 0 < Real.arctan (Real.sqrt (q / (1 - q))) := by
          simpa [Real.arctan_zero] using Real.arctan_strictMono hsqrt_pos
        have hat1 : Real.arctan (Real.sqrt (q / (1 - q))) < Real.pi / 2 := Real.arctan_lt_pi_div_two _
        exact Real.sin_pos_of_pos_of_lt_pi (by linarith only [hat0]) (by linarith only [hat1])
      -- Derivative of `s' ↦ sin²(π liftAngles ℓ s' k)`:
      have hLHS : HasDerivAt (fun s' => (Real.sin (Real.pi * liftAngles ℓ s' k)) ^ 2)
          (Real.pi * Real.sin (2 * Real.pi * u) * deriv (fun s' => liftAngles ℓ s' k) s) s := by
        have h1 := hdiff.hasDerivAt.const_mul Real.pi
        have h2 := (Real.hasDerivAt_sin (Real.pi * u)).comp s h1
        have h3 := h2.pow 2
        refine h3.congr_deriv ?_
        have h2sin : Real.sin (2 * Real.pi * u) = 2 * Real.sin (Real.pi * u) * Real.cos (Real.pi * u) := by
          rw [show 2 * Real.pi * u = 2 * (Real.pi * u) by ring, Real.sin_two_mul]
        simp only [Function.comp_apply]
        change _ = _
        rw [h2sin]
        ring
      -- Derivative of `s' ↦ extCoord ℓ s' k.val / extCoord ℓ s' (k.val + 1)`:
      have hfun_eq : (fun s' => (Real.sin (Real.pi * liftAngles ℓ s' k)) ^ 2) =
          fun s' => extCoord ℓ s' k.val / extCoord ℓ s' (k.val + 1) := by
        funext s'
        have hb' : 0 < extCoord ℓ s' (k.val + 1) := by
          have ha' : 0 < extCoord ℓ s' k.val := by
            rw [extCoord_eq_morseFlow1 hℓ s' k.val]
            calc (0 : ℝ) = morseFlow1 (r * s') 0 := (morseFlow1_zero (r * s')).symm
              _ < morseFlow1 (r * s') (extCoord ℓ 0 k.val) :=
                morseFlow1_strictMono (r * s') le_rfl ha_pos (hab.trans hb_le)
          have hlt' : extCoord ℓ s' k.val < extCoord ℓ s' (k.val + 1) := by
            rw [extCoord_eq_morseFlow1 hℓ s' k.val, extCoord_eq_morseFlow1 hℓ s' (k.val + 1)]
            exact morseFlow1_strictMono (r * s') ha_ge hab_lt hb_le
          exact ha'.trans hlt'
        exact eq_div_of_mul_eq hb'.ne' (sin_sq_liftAngles hℓ s' k)
      have hRHS : HasDerivAt (fun s' => extCoord ℓ s' k.val / extCoord ℓ s' (k.val + 1))
          ((r * (Real.pi * Real.sin (Real.pi * extCoord ℓ s k.val)) * extCoord ℓ s (k.val + 1) -
            extCoord ℓ s k.val * (r * (Real.pi * Real.sin (Real.pi * extCoord ℓ s (k.val + 1))))) /
            (extCoord ℓ s (k.val + 1)) ^ 2) s :=
        (hasDerivAt_extCoord hℓ s k.val).div (hasDerivAt_extCoord hℓ s (k.val + 1)) hb_s_ne
      rw [hfun_eq] at hLHS
      have heq_deriv := hLHS.unique hRHS
      -- Now substitute `extCoord ℓ s k.val = sin²(π u) * extCoord ℓ s (k.val + 1)` and `mul_Q_eq`:
      set y := extCoord ℓ s (k.val + 1)
      have hs_sq : (Real.sin (Real.pi * u)) ^ 2 = q := by
        have h := sin_sq_liftAngles hℓ s k
        exact eq_div_of_mul_eq hb_s_ne h
      have hxy : extCoord ℓ s k.val = (Real.sin (Real.pi * u)) ^ 2 * y := (sin_sq_liftAngles hℓ s k).symm
      have htail : angleSimplexTail n (liftAngles ℓ s) (k.val + 1) = y :=
        angleSimplexTail_liftAngles hℓ s (k.val + 1) k.isLt
      have hQ := mul_Q_eq ((Real.sin (Real.pi * u)) ^ 2) y
      have hsin_sq_prod : (Real.sin (Real.pi * u)) ^ 2 * (1 - (Real.sin (Real.pi * u)) ^ 2) =
          (1 / 4) * (Real.sin (2 * Real.pi * u)) ^ 2 := by
        have h1 : 1 - (Real.sin (Real.pi * u)) ^ 2 = (Real.cos (Real.pi * u)) ^ 2 := by
          linarith only [Real.sin_sq_add_cos_sq (Real.pi * u)]
        have h2 : Real.sin (2 * Real.pi * u) = 2 * Real.sin (Real.pi * u) * Real.cos (Real.pi * u) := by
          rw [show 2 * Real.pi * u = 2 * (Real.pi * u) by ring, Real.sin_two_mul]
        rw [h1, h2]
        ring
      have hRHS_simp :
          (r * (Real.pi * Real.sin (Real.pi * extCoord ℓ s k.val)) * y -
            extCoord ℓ s k.val * (r * (Real.pi * Real.sin (Real.pi * y)))) / y ^ 2 =
          r * ((1 / 4) * (Real.sin (2 * Real.pi * u)) ^ 2 * Q ((Real.sin (Real.pi * u)) ^ 2) y) := by
        rw [hxy]
        have hnum : r * (Real.pi * Real.sin (Real.pi * ((Real.sin (Real.pi * u)) ^ 2 * y))) * y -
            (Real.sin (Real.pi * u)) ^ 2 * y * (r * (Real.pi * Real.sin (Real.pi * y))) =
            r * y * (Real.pi * Real.sin (Real.pi * ((Real.sin (Real.pi * u)) ^ 2 * y)) -
              Real.pi * (Real.sin (Real.pi * u)) ^ 2 * Real.sin (Real.pi * y)) := by ring
        rw [hnum, ← hQ, hsin_sq_prod]
        field_simp [hb_s_ne]
        ring
      rw [hRHS_simp] at heq_deriv
      unfold angleVel
      rw [htail]
      have hfac_ne : Real.pi * Real.sin (2 * Real.pi * u) ≠ 0 :=
        mul_ne_zero hpi_ne hsin2_pos.ne'
      apply mul_left_cancel₀ hfac_ne
      rw [heq_deriv]
      field_simp [hpi_ne]
      ring

end ImplicitAtlas.Impl.Full.XP.Completion.HamiltonianFloer.TrajCompactLocalGraph.MorseLift
end
