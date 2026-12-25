import ImplicitAtlas.Specs.Full.EL.AsymptoticAnalysis

noncomputable section
open MeasureTheory Set Function ImplicitAtlas.Full.AN ImplicitAtlas.Full.EL
open scoped ContDiff Manifold RealInnerProductSpace ENNReal Interval

namespace ImplicitAtlas.Impl.Full.XP.TerminalAnalysis.RecoveredFredholm.Asymptotic.Decay

private theorem vec_cont : Continuous (fun p : ℝ × ℝ => (!₂[p.1,p.2] : PlaneCoord)) := by
  have he : (fun p : ℝ × ℝ => (!₂[p.1,p.2] : PlaneCoord)) =
      fun p => p.1 • planeDir 0 + p.2 • planeDir 1 := by
    funext p
    ext i
    fin_cases i
    · change p.1 = p.1 * (1:ℝ) + p.2 * 0
      ring
    · change p.2 = p.1 * (0:ℝ) + p.2 * 1
      ring
  rw [he]
  exact (continuous_fst.smul continuous_const).add (continuous_snd.smul continuous_const)

private theorem time_mem (r : CylinderRegion) (x : PlaneCoord)
    (hd : 1 ≤ r.distance x) (q : ℝ) (hq : q ∈ Icc (0:ℝ) 1) (t : ℝ) :
    (!₂[t,x 1 + q - 1/2] : PlaneCoord) ∈ cylinderDomain r := by
  cases r with
  | positive a =>
      change 1 ≤ x 1 - a at hd
      change a ≤ x 1 + q - 1/2
      linarith [hq.1]
  | negative b =>
      change 1 ≤ b - x 1 at hd
      change x 1 + q - 1/2 ≤ b
      linarith [hq.2]
  | finite a b =>
      change 1 ≤ min (x 1 - a) (b - x 1) at hd
      obtain ⟨h1,h2⟩ := le_min_iff.mp hd
      change a ≤ x 1 + q - 1/2 ∧ x 1 + q - 1/2 ≤ b
      exact ⟨by linarith [hq.1], by linarith [hq.2]⟩

private theorem decay_nonneg (r : CylinderRegion) (μ gap s L R : ℝ)
    (hL : 0 ≤ L) (hR : 0 ≤ R) : 0 ≤ r.decayBound μ gap s L R := by
  cases r <;> simp only [CylinderRegion.decayBound] <;> positivity

private theorem exp_shift (a u v : ℝ) (h : |u-v| ≤ 1) :
    Real.exp (a*u) ≤ Real.exp |a| * Real.exp (a*v) := by
  rw [← Real.exp_add]
  apply Real.exp_le_exp.mpr
  have h1 : a * (u-v) ≤ |a| := calc
    a*(u-v) ≤ |a*(u-v)| := le_abs_self _
    _ = |a| * |u-v| := abs_mul _ _
    _ ≤ |a| * 1 := mul_le_mul_of_nonneg_left h (abs_nonneg _)
    _ = |a| := mul_one _
  calc a*u = a*(u-v) + a*v := by ring
    _ ≤ |a| + a*v := add_le_add_right h1 _

private theorem decay_shift (r : CylinderRegion) (μ gap s t L R : ℝ)
    (hL : 0 ≤ L) (hR : 0 ≤ R) (h : |s-t| ≤ 1) :
    r.decayBound μ gap s L R ≤ Real.exp |μ*gap| * r.decayBound μ gap t L R := by
  have hb (a : ℝ) :
      Real.exp (-μ*gap*(s-a)) ≤ Real.exp |μ*gap| * Real.exp (-μ*gap*(t-a)) := by
    have hab : |(s-a)-(t-a)| ≤ 1 := by
      convert h using 1 <;> ring
    simpa [neg_mul, abs_neg] using exp_shift (-μ*gap) (s-a) (t-a) hab
  have hc (b : ℝ) :
      Real.exp (-μ*gap*(b-s)) ≤ Real.exp |μ*gap| * Real.exp (-μ*gap*(b-t)) := by
    have hab : |(b-s)-(b-t)| ≤ 1 := by
      have he : (b-s)-(b-t) = -(s-t) := by ring
      rw [he, abs_neg]
      exact h
    simpa [neg_mul, abs_neg] using exp_shift (-μ*gap) (b-s) (b-t) hab
  cases r with
  | positive a =>
      simpa [CylinderRegion.decayBound, mul_assoc] using mul_le_mul_of_nonneg_right (hb a) hL
  | negative b =>
      simpa [CylinderRegion.decayBound, mul_assoc] using mul_le_mul_of_nonneg_right (hc b) hR
  | finite a b =>
      simpa [CylinderRegion.decayBound, mul_add, mul_assoc] using
        add_le_add (mul_le_mul_of_nonneg_right (hb a) hL) (mul_le_mul_of_nonneg_right (hc b) hR)

private theorem interval_window {f : ℝ → ℝ} (hp : Periodic f 1) (a : ℝ) :
    (∫ t in Icc (0 : ℝ) 1, f (t + a)) = ∫ t in Ioc (0 : ℝ) 1, f t := by
  rw [integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le (by norm_num : (0:ℝ) ≤ 1),
    intervalIntegral.integral_comp_add_right]
  have he : (1:ℝ) + a = a + 1 := add_comm _ _
  rw [zero_add, he, hp.intervalIntegral_add_eq a 0, zero_add,
    intervalIntegral.integral_of_le (by norm_num : (0:ℝ) ≤ 1)]

private theorem squareIntegral (f : PlaneCoord → ℝ) (hf : ContinuousOn f localSquare) :
    (∫ q in localSquare, f q) =
      ∫ s in Icc (0:ℝ) 1, ∫ t in Icc (0:ℝ) 1, f !₂[t,s] := by
  let e : PlaneCoord ≃ᵐ ℝ × ℝ :=
    (EuclideanSpace.measurableEquiv (Fin 2)).trans MeasurableEquiv.finTwoArrow
  let U : Set ℝ := Icc 0 1
  have hpres : MeasurePreserving e volume ((volume : Measure ℝ).prod volume) := by
    have h1 := EuclideanSpace.volume_preserving_measurableEquiv (Fin 2)
    have h2 := measurePreserving_finTwoArrow (volume : Measure ℝ)
    rw [← volume_pi] at h2
    exact h2.comp h1
  have hx (p : ℝ × ℝ) : e.symm p = (!₂[p.1,p.2] : PlaneCoord) := by
    ext i
    fin_cases i <;> rfl
  have hy : e.symm ⁻¹' localSquare = U ×ˢ U := by
    ext p
    change e.symm p ∈ localSquare ↔ p ∈ U ×ˢ U
    rw [hx]
    rfl
  have hsq : localSquare = e ⁻¹' (U ×ˢ U) := by
    ext q
    change q ∈ localSquare ↔ e q ∈ U ×ˢ U
    rw [← hy]
    change q ∈ localSquare ↔ e.symm (e q) ∈ localSquare
    rw [e.symm_apply_apply]
  have hm : MeasurableSet localSquare := by
    rw [hsq]
    exact (measurableSet_Icc.prod measurableSet_Icc).preimage e.measurable
  have hrestr := (hpres.symm e).restrict_preimage hm
  rw [hy] at hrestr
  have hi : Integrable (fun p : ℝ × ℝ => f (e.symm p))
      (((volume : Measure ℝ).restrict U).prod ((volume : Measure ℝ).restrict U)) := by
    rw [Measure.prod_restrict]
    apply ContinuousOn.integrableOn_compact (isCompact_Icc.prod isCompact_Icc)
    have hfc : ContinuousOn (fun p : ℝ × ℝ => f (!₂[p.1,p.2] : PlaneCoord)) (U ×ˢ U) :=
      hf.comp vec_cont.continuousOn (fun p hp => by exact hp)
    exact hfc.congr (fun p _ => congrArg f (hx p))
  have h := hrestr.integral_comp e.symm.measurableEmbedding f
  rw [← Measure.prod_restrict] at h
  rw [integral_prod_symm _ hi] at h
  simpa only [U, hx] using h.symm

theorem circleToSquare {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    (μ gap : ℝ) (r : CylinderRegion) (ξ : PlaneCoord → V)
    (hcont : ContinuousOn ξ (cylinderDomain r))
    (hperiod : ∀ x ∈ cylinderDomain r, ξ (x + planeDir 0) = ξ x)
    (hc : ∀ s ∈ ({s : ℝ | !₂[0,s] ∈ cylinderDomain r}), circleNorm ξ s ≤
          r.decayBound μ gap s (endpointNorms r ξ).1 (endpointNorms r ξ).2) :
    ∀ x ∈ cylinderDomain r, 1 ≤ r.distance x →
      Real.sqrt (∫ q in localSquare, ‖ξ (x + q - localCentre)‖ ^ 2) ≤
      Real.exp |μ * gap| *
        r.decayBound μ gap (x 1) (endpointNorms r ξ).1 (endpointNorms r ξ).2 := by
  intro x hx hd
  let L := (endpointNorms r ξ).1
  let R := (endpointNorms r ξ).2
  have hL : 0 ≤ L := by cases r <;> simp [L, endpointNorms, circleNorm, Real.sqrt_nonneg]
  have hR : 0 ≤ R := by cases r <;> simp [R, endpointNorms, circleNorm, Real.sqrt_nonneg]
  let B := Real.exp |μ*gap| * r.decayBound μ gap (x 1) L R
  have hB : 0 ≤ B := mul_nonneg (Real.exp_pos _).le (decay_nonneg r μ gap _ L R hL hR)
  let f : PlaneCoord → ℝ := fun q => ‖ξ (x + q - localCentre)‖ ^ 2
  have hcoord (t s : ℝ) : x + (!₂[t,s] : PlaneCoord) - localCentre =
      !₂[x 0 + t - 1/2, x 1 + s - 1/2] := by
    ext i
    fin_cases i <;> rfl
  have hmaps : MapsTo (fun q : PlaneCoord => x + q - localCentre) localSquare (cylinderDomain r) := by
    intro q hq
    have he : q = (!₂[q 0,q 1] : PlaneCoord) := by ext i; fin_cases i <;> rfl
    change x + q - localCentre ∈ cylinderDomain r
    rw [he, hcoord]
    exact time_mem r x hd (q 1) hq.2 _
  have hf : ContinuousOn f localSquare :=
    (hcont.comp ((continuous_const.add continuous_id).sub continuous_const).continuousOn hmaps).norm.pow 2
  have hslice (s : ℝ) (hs : s ∈ Icc (0:ℝ) 1) :
      (∫ t in Icc (0:ℝ) 1, f !₂[t,s]) ≤ B^2 := by
    let y := x 1 + s - 1/2
    let g : ℝ → ℝ := fun t => ‖ξ !₂[t,y]‖ ^ 2
    have hg : Continuous g := (hcont.comp_continuous
      (vec_cont.comp (continuous_id.prod_mk continuous_const))
      (fun t => time_mem r x hd s hs t)).norm.pow 2
    have hper : Periodic g 1 := by
      intro t
      have he : (!₂[t+1,y] : PlaneCoord) = !₂[t,y] + planeDir 0 := by
        ext i
        fin_cases i
        · change t+1 = t+1
          rfl
        · change y = y+0
          ring
      change ‖ξ !₂[t+1,y]‖ ^ 2 = ‖ξ !₂[t,y]‖ ^ 2
      rw [he, hperiod _ (time_mem r x hd s hs t)]
    have hge : (fun t : ℝ => f !₂[t,s]) = fun t => g (t + (x 0 - 1/2)) := by
      funext t
      have he : x 0 + t - 1/2 = t + (x 0 - 1/2) := by ring
      simp only [f, hcoord, g, y, he]
    rw [hge, interval_window hper]
    have hin : 0 ≤ ∫ t in Ioc (0:ℝ) 1, g t := by
      exact integral_nonneg (fun _ => sq_nonneg _)
    have hcn : circleNorm ξ y ≤ B := by
      refine (hc y (time_mem r x hd s hs 0)).trans ?_
      apply decay_shift r μ gap y (x 1) L R hL hR
      change |x 1 + s - 1/2 - x 1| ≤ 1
      rw [abs_le]
      exact ⟨by linarith [hs.1],by linarith [hs.2]⟩
    have hsq : circleNorm ξ y ^ 2 = ∫ t in Ioc (0:ℝ) 1, g t := by
      unfold circleNorm orbitMeasure
      exact Real.sq_sqrt hin
    rw [← hsq]
    exact pow_le_pow_left₀ (Real.sqrt_nonneg _) hcn 2
  have hfprod : ContinuousOn (fun p : ℝ × ℝ => f (!₂[p.1,p.2] : PlaneCoord))
      ((Icc (0:ℝ) 1) ×ˢ (Icc (0:ℝ) 1)) :=
    hf.comp vec_cont.continuousOn (fun p hp => hp)
  have hintProd : IntegrableOn (fun p : ℝ × ℝ => f (!₂[p.1,p.2] : PlaneCoord))
      ((Icc (0:ℝ) 1) ×ˢ (Icc (0:ℝ) 1)) ((volume : Measure ℝ).prod volume) :=
    hfprod.integrableOn_compact (isCompact_Icc.prod isCompact_Icc)
  have hint : IntegrableOn (fun s => ∫ t in Icc (0:ℝ) 1, f !₂[t,s]) (Icc (0:ℝ) 1) := by
    unfold IntegrableOn at hintProd
    rw [← Measure.prod_restrict] at hintProd
    exact hintProd.integral_prod_right
  have h := setIntegral_mono_on hint
    (integrableOn_const.mpr (Or.inr (by rw [Real.volume_Icc]; exact ENNReal.ofReal_lt_top)))
    measurableSet_Icc hslice
  rw [setIntegral_const, Real.volume_Icc] at h
  norm_num at h
  change Real.sqrt (∫ q in localSquare, f q) ≤ B
  rw [squareIntegral f hf]
  exact (Real.sqrt_le_iff).mpr ⟨hB,h⟩

end ImplicitAtlas.Impl.Full.XP.TerminalAnalysis.RecoveredFredholm.Asymptotic.Decay
