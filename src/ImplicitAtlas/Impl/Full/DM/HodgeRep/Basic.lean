import ImplicitAtlas.Impl.Full.DM.HodgeRep.Forms
import ImplicitAtlas.Specs.Full.DM.CurveFamilyData

/-!
# A real Čech cocycle is represented by the real part of a holomorphic one-form

Orthogonal projection (Forster, *Lectures on Riemann Surfaces*, §19): take smooth primitives of the
cocycle, subtract the projection of their differential onto the closure of the exact forms, apply
Weyl's lemma on each disc and glue the resulting local primitives.
-/

open scoped Manifold ContDiff Topology InnerProductSpace
open MeasureTheory Metric Set Filter
open ImplicitAtlas.Full.DM.Impl.RiemannDipole
open ImplicitAtlas.Full.DM.Impl.RiemannPeriods (Cocycle)

set_option maxHeartbeats 1600000
set_option synthInstance.maxHeartbeats 200000

noncomputable section
namespace ImplicitAtlas.Full.DM.Impl.HodgeRep

variable {M : Type} [TopologicalSpace M] [ChartedSpace ℂ M]

/-- Members of a family with the prescribed differences have the same gradient. -/
theorem grad_coord_shift (K : Cocycle M) (g : K.ι → M → ℝ)
    (gb : ∀ i k, ∀ y ∈ K.U i ∩ K.U k, g i y - g k y = K.b i k y) (x : M) {i k : K.ι} {z : ℂ}
    (hz : z ∈ (chartAt ℂ x).target) (hi : (chartAt ℂ x).symm z ∈ K.U i)
    (hk : (chartAt ℂ x).symm z ∈ K.U k) :
    grad (coord x (g i)) z = grad (coord x (g k)) z := by
  have h1 : ∀ᶠ y in 𝓝 ((chartAt ℂ x).symm z),
      g i y = g k y + K.b i k ((chartAt ℂ x).symm z) := by
    filter_upwards [(K.isOpen i).mem_nhds hi, (K.isOpen k).mem_nhds hk,
      K.lc i k _ ⟨hi, hk⟩] with y h1 h2 h3
    have := gb i k y ⟨h1, h2⟩
    linarith
  have ev : coord x (g i) =ᶠ[𝓝 z]
      fun w => coord x (g k) w + K.b i k ((chartAt ℂ x).symm z) :=
    ((chartAt ℂ x).continuousAt_symm hz).eventually h1
  rw [grad_congr ev]
  simp only [grad, fderiv_add_const]

/-- Constants approximating a continuous function in `L²` of a disc converge to its value. -/
theorem tendsto_const_of_sq {a : ℂ} {δ : ℝ} (hδ : 0 < δ) {e : ℂ → ℝ}
    (he : ContinuousOn e (closedBall a δ)) (d : ℕ → ℝ)
    (h : Tendsto (fun n => ∫ z in ball a δ, (d n - e z) ^ 2) atTop (𝓝 0)) :
    Tendsto d atTop (𝓝 (e a)) := by
  set μ : Measure ℂ := volume.restrict (ball a δ) with hμ
  have μfin : IsFiniteMeasure μ :=
    ⟨by rw [hμ, Measure.restrict_apply_univ]; exact measure_ball_lt_top⟩
  set V := (volume (ball a δ)).toReal with hV
  have V0 : 0 < V := ENNReal.toReal_pos (measure_ball_pos volume a hδ).ne' measure_ball_lt_top.ne
  have cint : ∀ k : ℝ, ∫ _ : ℂ, k ∂μ = V * k := fun k => by
    rw [integral_const, smul_eq_mul, hμ, Measure.restrict_apply_univ]
  have j : ∀ k : ℝ, Integrable (fun z => (k - e z) ^ 2) μ := fun k =>
    integrableOn_ball_of_continuousOn ((continuousOn_const.sub he).pow 2)
  have cmp : ∀ s t : ℝ, V * (s - t) ^ 2 ≤
      2 * (∫ z, (s - e z) ^ 2 ∂μ) + 2 * ∫ z, (t - e z) ^ 2 ∂μ := by
    intro s t
    have h1 : ∫ _ : ℂ, (s - t) ^ 2 ∂μ ≤ ∫ z, (2 * (s - e z) ^ 2 + 2 * (t - e z) ^ 2) ∂μ := by
      refine integral_mono (integrable_const _) (((j s).const_mul 2).add ((j t).const_mul 2))
        fun z => ?_
      nlinarith [sq_nonneg ((s - e z) + (t - e z))]
    rw [cint, integral_add ((j s).const_mul 2) ((j t).const_mul 2), integral_mul_left,
      integral_mul_left] at h1
    exact h1
  have cau : CauchySeq d := by
    refine Metric.cauchySeq_iff.2 fun ε hε => ?_
    have η : 0 < ε ^ 2 * V / 4 := by positivity
    obtain ⟨N, hN⟩ := eventually_atTop.1 (h.eventually_lt_const η)
    refine ⟨N, fun m hm n hn => ?_⟩
    have h1 := cmp (d m) (d n)
    have B := hN m hm
    have C := hN n hn
    have pos : 0 < ε ^ 2 * V := by positivity
    have : V * (d m - d n) ^ 2 < V * ε ^ 2 := by nlinarith
    have := lt_of_mul_lt_mul_left this V0.le
    rw [Real.dist_eq]
    exact abs_lt_of_sq_lt_sq this hε.le
  obtain ⟨l, hl⟩ := cauchySeq_tendsto_of_complete cau
  have zero : ∫ z, (l - e z) ^ 2 ∂μ = 0 := by
    have ub : ∀ n, ∫ z, (l - e z) ^ 2 ∂μ ≤
        2 * (V * (l - d n) ^ 2) + 2 * ∫ z, (d n - e z) ^ 2 ∂μ := by
      intro n
      have h1 : ∫ z, (l - e z) ^ 2 ∂μ ≤
          ∫ z, (2 * (l - d n) ^ 2 + 2 * (d n - e z) ^ 2) ∂μ := by
        refine integral_mono (j l) ((integrable_const _).add ((j (d n)).const_mul 2)) fun z => ?_
        nlinarith [sq_nonneg ((l - d n) - (d n - e z))]
      rw [integral_add (integrable_const _) ((j (d n)).const_mul 2), integral_mul_left,
        integral_mul_left, cint] at h1
      exact h1
    have t : Tendsto (fun n => 2 * (V * (l - d n) ^ 2) + 2 * ∫ z, (d n - e z) ^ 2 ∂μ)
        atTop (𝓝 0) := by
      have t1 := ((((tendsto_const_nhds (x := l)).sub hl).pow 2).const_mul V).const_mul 2
      have t2 := h.const_mul 2
      simpa using t1.add t2
    exact le_antisymm (ge_of_tendsto t (Eventually.of_forall ub))
      (integral_nonneg fun z => sq_nonneg _)
  have ae : (fun z => (l - e z) ^ 2) =ᵐ[μ] 0 :=
    (integral_eq_zero_iff_of_nonneg (fun z => sq_nonneg _) (j l)).1 zero
  have eq : EqOn e (fun _ => l) (ball a δ) := by
    refine Measure.eqOn_open_of_ae_eq (μ := volume) ?_ isOpen_ball
      (he.mono ball_subset_closedBall) continuousOn_const
    filter_upwards [ae] with z hz
    have : l - e z = 0 := (pow_eq_zero_iff two_ne_zero).1 hz
    linarith
  rw [eq (mem_ball_self hδ)]
  exact hl

/-- A family with the prescribed differences which is locally the real part of a holomorphic
function yields the holomorphic one-form. -/
theorem representative_of_family [IsManifold 𝓘(ℂ, ℂ) ω M] (K : Cocycle M) (G : K.ι → M → ℝ)
    (hb : ∀ i j, ∀ x ∈ K.U i ∩ K.U j, G i x - G j x = K.b i j x)
    (hH : ∀ i, ∀ x ∈ K.U i, ∃ H : ℂ → ℂ, AnalyticAt ℂ H (chartAt ℂ x x) ∧
      ∀ᶠ z in 𝓝 (chartAt ℂ x x), coord x (G i) z = (H z).re) :
    ∃ q ∈ diffSpace M 1 0, ∃ G : K.ι → M → ℝ,
      (∀ i, ∀ x ∈ K.U i, ∃ H : ℂ → ℂ, AnalyticAt ℂ H (chartAt ℂ x x) ∧
        ∀ᶠ z in 𝓝 (chartAt ℂ x x), deriv H z = q ((chartAt ℂ x).symm z) * chartFactor M x z ∧
          G i ((chartAt ℂ x).symm z) = (H z).re) ∧
      ∀ i j, ∀ x ∈ K.U i ∩ K.U j, G i x - G j x = K.b i j x := by
  set q : M → ℂ := fun y => starRingEnd ℂ (grad (coord y (G (K.ix y))) (chartAt ℂ y y)) with hq
  have main : ∀ i, ∀ x ∈ K.U i, ∃ H : ℂ → ℂ, AnalyticAt ℂ H (chartAt ℂ x x) ∧
      ∀ᶠ z in 𝓝 (chartAt ℂ x x), deriv H z = q ((chartAt ℂ x).symm z) * chartFactor M x z ∧
        G i ((chartAt ℂ x).symm z) = (H z).re := by
    intro i x hx
    obtain ⟨H, Ha, He⟩ := hH i x hx
    refine ⟨H, Ha, ?_⟩
    have hxt : chartAt ℂ x x ∈ (chartAt ℂ x).target := mem_chart_target ℂ x
    have hU : ∀ᶠ z in 𝓝 (chartAt ℂ x x), (chartAt ℂ x).symm z ∈ K.U i := by
      have h1 : ∀ᶠ y in 𝓝 ((chartAt ℂ x).symm (chartAt ℂ x x)), y ∈ K.U i := by
        rw [(chartAt ℂ x).left_inv (mem_chart_source ℂ x)]
        exact (K.isOpen i).mem_nhds hx
      exact ((chartAt ℂ x).continuousAt_symm hxt).eventually h1
    filter_upwards [(chartAt ℂ x).open_target.mem_nhds hxt, hU, Ha.eventually_analyticAt,
      He.eventually_nhds] with z hz hzU hHz hev
    refine ⟨?_, hev.self_of_nhds⟩
    set y := (chartAt ℂ x).symm z with hy
    have hys : y ∈ (chartAt ℂ y).source := mem_chart_source ℂ y
    have hzov : z ∈ ov x y := ⟨hz, hys⟩
    have htr : tr x y z = chartAt ℂ y y := rfl
    have hyt : chartAt ℂ y y ∈ (chartAt ℂ y).target := mem_chart_target ℂ y
    have hsy : (chartAt ℂ y).symm (chartAt ℂ y y) = y := (chartAt ℂ y).left_inv hys
    have shift : grad (coord y (G (K.ix y))) (chartAt ℂ y y) =
        grad (coord y (G i)) (chartAt ℂ y y) :=
      grad_coord_shift K G hb y hyt (by rw [hsy]; exact K.mem_ix y) (by rw [hsy]; exact hzU)
    have hdiff : DifferentiableAt ℝ (coord y (G i)) (chartAt ℂ y y) := by
      obtain ⟨H', Ha', He'⟩ := hH i y hzU
      have h1 : DifferentiableAt ℝ H' (chartAt ℂ y y) := Ha'.differentiableAt.restrictScalars ℝ
      exact (Complex.reCLM.differentiableAt.comp _ h1).congr_of_eventuallyEq He'
    have e1 := grad_coord_tr (x := x) (y := y) (w := G i) hzov (by rw [htr]; exact hdiff)
    have e2 : grad (coord x (G i)) z = starRingEnd ℂ (deriv H z) := by
      rw [grad_congr hev]
      exact grad_re_holomorphic hHz.differentiableAt.hasDerivAt
    rw [e2, htr] at e1
    have e3 := congrArg (starRingEnd ℂ) e1
    rw [map_mul, starRingEnd_self_apply, starRingEnd_self_apply] at e3
    have e4 : chartFactor M x z = deriv (tr x y) z := rfl
    rw [e3, e4, mul_comm, ← shift]
  refine ⟨q, fun p => ?_, G, main, hb⟩
  obtain ⟨H, Ha, He⟩ := main (K.ix p) p (K.mem_ix p)
  have Hd : AnalyticOnNhd ℂ H {z | AnalyticAt ℂ H z} := fun _ h => h
  refine ⟨deriv H, Hd.deriv _ Ha, ?_⟩
  filter_upwards [He] with z hz
  rw [pow_one, ← hz.1]
  simp

/-- A real Čech cocycle on a compact Riemann surface is represented by the real parts of local
primitives of a holomorphic one-form. -/
theorem holomorphicRepresentative (M : Type) [TopologicalSpace M] [T2Space M] [CompactSpace M]
    [ChartedSpace ℂ M] [IsManifold 𝓘(ℂ, ℂ) ω M] (K : Cocycle M) :
    ∃ q ∈ diffSpace M 1 0, ∃ G : K.ι → M → ℝ,
      (∀ i, ∀ x ∈ K.U i, ∃ H : ℂ → ℂ, AnalyticAt ℂ H (chartAt ℂ x x) ∧
        ∀ᶠ z in 𝓝 (chartAt ℂ x x), deriv H z = q ((chartAt ℂ x).symm z) * chartFactor M x z ∧
          G i ((chartAt ℂ x).symm z) = (H z).re) ∧
      ∀ i j, ∀ x ∈ K.U i ∩ K.U j, G i x - G j x = K.b i j x := by
  rcases isEmpty_or_nonempty M with hM | ⟨⟨p⟩⟩
  · exact representative_of_family K (fun _ _ => 0) (fun _ _ x => (hM.false x).elim)
      (fun _ x => (hM.false x).elim)
  obtain ⟨A, hA⟩ := exists_atlas_sub K p
  obtain ⟨g, gb, gs⟩ := exists_primitives K A hA
  have Vo : ∀ (i : K.ι) (x : M), IsOpen ((chartAt ℂ x).target ∩ (chartAt ℂ x).symm ⁻¹' K.U i) :=
    fun i x => (chartAt ℂ x).isOpen_inter_preimage_symm (K.isOpen i)
  have gV : ∀ (i : K.ι) (x : M), ContDiffOn ℝ ∞ (coord x (g i))
      ((chartAt ℂ x).target ∩ (chartAt ℂ x).symm ⁻¹' K.U i) :=
    fun i x z hz => (gs i x z hz.1 hz.2).contDiffWithinAt
  have gd : ∀ (i : K.ι) (x : M), ∀ z ∈ (chartAt ℂ x).target, (chartAt ℂ x).symm z ∈ K.U i →
      DifferentiableAt ℝ (coord x (g i)) z := fun i x z hz hi =>
    (gs i x z hz hi).differentiableAt (by exact_mod_cast le_top)
  -- the differential of the smooth primitives is a global one-form
  let α : Form M :=
    { v := fun x z => grad (coord x (g (K.ix ((chartAt ℂ x).symm z)))) z
      cont := fun x z hz => by
        set i := K.ix ((chartAt ℂ x).symm z) with hi
        have hmem : z ∈ (chartAt ℂ x).target ∩ (chartAt ℂ x).symm ⁻¹' K.U i := ⟨hz, K.mem_ix _⟩
        have h1 : ContinuousAt (grad (coord x (g i))) z :=
          (continuousOn_grad (Vo i x) (gV i x)).continuousAt ((Vo i x).mem_nhds hmem)
        refine (h1.congr ?_).continuousWithinAt
        filter_upwards [(Vo i x).mem_nhds hmem] with w hw
        exact grad_coord_shift K g gb x hw.1 hw.2 (K.mem_ix _)
      compat := fun x y z hz => by
        have hq : (chartAt ℂ y).symm (tr x y z) = (chartAt ℂ x).symm z :=
          (chartAt ℂ y).left_inv hz.2
        show grad (coord x (g (K.ix ((chartAt ℂ x).symm z)))) z =
          starRingEnd ℂ (deriv (tr x y) z) *
            grad (coord y (g (K.ix ((chartAt ℂ y).symm (tr x y z))))) (tr x y z)
        rw [hq]
        exact grad_coord_tr hz (gd _ y _ (tr_mem hz).1 (by rw [hq]; exact K.mem_ix _)) }
  -- orthogonal projection onto the closure of the exact forms
  set a : A.Space := emb A α with ha
  set R : Submodule ℝ A.Space := (LinearMap.range A.T).topologicalClosure with hR
  haveI : CompleteSpace R :=
    (Submodule.isClosed_topologicalClosure (LinearMap.range A.T)).completeSpace_coe
  have mem : (orthogonalProjection R a : A.Space) ∈
      closure (LinearMap.range A.T : Set A.Space) := by
    rw [← Submodule.topologicalClosure_coe]
    exact (orthogonalProjection R a).2
  obtain ⟨s, hs, slim⟩ := mem_closure_iff_seq_limit.1 mem
  choose u hu using fun n => LinearMap.mem_range.1 (hs n)
  set β : A.Space := (orthogonalProjection R a : A.Space) with hβ
  have Tlim : Tendsto (fun n => A.T (u n)) atTop (𝓝 β) := slim.congr fun n => (hu n).symm
  have orth : ∀ w : smoothFns M, ⟪a - β, A.T w⟫_ℝ = 0 := fun w =>
    orthogonalProjection_inner_eq_zero (K := R) a (A.T w)
      (Submodule.le_topologicalClosure _ (LinearMap.mem_range_self _ w))
  have Tc : ∀ ε > 0, ∃ N, ∀ m ≥ N, ∀ n ≥ N, ‖A.T (u n - u m)‖ ^ 2 < ε := by
    intro ε hε
    obtain ⟨N, hN⟩ := Metric.cauchySeq_iff.1 Tlim.cauchySeq _ (Real.sqrt_pos.2 hε)
    refine ⟨N, fun m hm n hn => ?_⟩
    have h := hN n hn m hm
    rw [dist_eq_norm, ← map_sub A.T] at h
    calc ‖A.T (u n - u m)‖ ^ 2 < Real.sqrt ε ^ 2 :=
          pow_lt_pow_left₀ h (norm_nonneg _) two_ne_zero
      _ = ε := Real.sq_sqrt hε.le
  -- regularity on each disc
  have disc : ∀ i : Fin A.n, ∃ (F : ℂ → ℝ) (c : ℕ → ℝ),
      (∃ P : ℂ → ℂ, DifferentiableOn ℂ P (ball (A.z i) (3 * A.r i / 2)) ∧
        F = fun z => coord (A.x i) (g (K.ix (A.x i))) z - (P z).re) ∧
      Tendsto (fun n => ∫ z in ball (A.z i) (A.r i), (coord (A.x i) (u n) z - c n - F z) ^ 2)
        atTop (𝓝 0) := by
    intro i
    set x := A.x i with hx
    set z0 := A.z i with hz0
    set r := A.r i with hr
    set τ := K.ix x with hτ
    set U := (chartAt ℂ x).target ∩ (chartAt ℂ x).symm ⁻¹' K.U τ with hU
    have Uo : IsOpen U := Vo τ x
    have sub2 : closedBall z0 (2 * r) ⊆ U := fun z hz => ⟨A.hsub i hz, hA i z hz⟩
    have r0 : 0 < r := A.hr i
    set h0 : ℂ → ℝ := coord x (g τ) with hh0
    set k : ℕ → ℂ → ℝ := fun n z => h0 z - coord x (u n) z with hk
    have ks : ∀ n, ContDiffOn ℝ ∞ (k n) U := fun n =>
      (gV τ x).sub (((u n).2 x).mono inter_subset_left)
    set B := ball z0 (2 * r) with hB
    have Bsub : B ⊆ closedBall z0 (2 * r) := ball_subset_closedBall
    have BU : B ⊆ U := Bsub.trans sub2
    have gradk : ∀ n, ∀ z ∈ U, grad (k n) z = grad h0 z - grad (coord x (u n)) z := fun n z hz =>
      grad_sub (gd τ x z hz.1 hz.2) (Smooth.diffAt (u n).2 x hz.1)
    set b : ℕ → ℝ := fun n => ⨍ z in B, k n z with hbdef
    have diffg : ∀ m n, ∀ z ∈ B, grad (k m) z - grad (k n) z =
        grad (coord x ((u n - u m : smoothFns M) : M → ℝ)) z := by
      intro m n z hz
      have e : grad (coord x ((u n - u m : smoothFns M) : M → ℝ)) z =
          grad (coord x (u n)) z - grad (coord x (u m)) z :=
        grad_sub (Smooth.diffAt (u n).2 x (BU hz).1) (Smooth.diffAt (u m).2 x (BU hz).1)
      rw [e, gradk m z (BU hz), gradk n z (BU hz)]
      ring
    have hgc : ∀ ε > 0, ∃ N, ∀ m ≥ N, ∀ n ≥ N,
        ∫ z in B, ‖grad (k m) z - grad (k n) z‖ ^ 2 < ε := by
      intro ε hε
      obtain ⟨N, hN⟩ := Tc ε hε
      refine ⟨N, fun m hm n hn => lt_of_le_of_lt ?_ (hN m hm n hn)⟩
      have e : ∫ z in B, ‖grad (k m) z - grad (k n) z‖ ^ 2 =
          ∫ z in B, ‖grad (coord x ((u n - u m : smoothFns M) : M → ℝ)) z‖ ^ 2 :=
        setIntegral_congr_fun measurableSet_ball fun z hz => by
          show ‖grad (k m) z - grad (k n) z‖ ^ 2 =
            ‖grad (coord x ((u n - u m : smoothFns M) : M → ℝ)) z‖ ^ 2
          rw [diffg m n z hz]
      rw [e]
      exact A.energy_le x measurableSet_ball (isCompact_closedBall _ _) Bsub (A.hsub i) _
    have kd : ∀ n, ∀ z ∈ closedBall z0 (2 * r), DifferentiableAt ℝ (k n) z := fun n z hz =>
      differentiableAt_of_smooth Uo (ks n) (sub2 hz)
    have kc : ∀ n, ContinuousOn (k n) (closedBall z0 (2 * r)) := fun n =>
      (ks n).continuousOn.mono sub2
    have hbc : ∀ ε > 0, ∃ N, ∀ m ≥ N, ∀ n ≥ N,
        ∫ z in B, ((k m z - b m) - (k n z - b n)) ^ 2 < ε := by
      intro ε hε
      obtain ⟨N, hN⟩ := hgc (ε / (8 * (2 * r) ^ 2)) (by positivity)
      refine ⟨N, fun m hm n hn => ?_⟩
      have P := poincare_disc (h := fun z => k m z - k n z) (a := z0) (r := 2 * r) (by positivity)
        (fun z hz => (kd m z hz).sub (kd n z hz))
        ((continuousOn_grad Uo ((ks m).sub (ks n))).mono sub2)
      have i1 : IntegrableOn (k m) B := integrableOn_ball_of_continuousOn (kc m)
      have i2 : IntegrableOn (k n) B := integrableOn_ball_of_continuousOn (kc n)
      have avg : (⨍ z in B, (k m z - k n z)) = b m - b n := by
        show (⨍ z in B, (k m z - k n z)) = (⨍ z in B, k m z) - ⨍ z in B, k n z
        rw [average_eq, average_eq, average_eq, ← smul_sub, ← integral_sub i1 i2]
      have e1 : ∫ z in B, ((k m z - b m) - (k n z - b n)) ^ 2 =
          ∫ z in B, ((k m z - k n z) - ⨍ w in B, (k m w - k n w)) ^ 2 := by
        refine setIntegral_congr_fun measurableSet_ball fun z _ => ?_
        show ((k m z - b m) - (k n z - b n)) ^ 2 =
          ((k m z - k n z) - ⨍ w in B, (k m w - k n w)) ^ 2
        rw [avg]
        ring
      have e2 : ∫ z in B, ‖grad (fun w => k m w - k n w) z‖ ^ 2 =
          ∫ z in B, ‖grad (k m) z - grad (k n) z‖ ^ 2 :=
        setIntegral_congr_fun measurableSet_ball fun z hz => by
          show ‖grad (fun w => k m w - k n w) z‖ ^ 2 = ‖grad (k m) z - grad (k n) z‖ ^ 2
          rw [grad_sub (kd m z (Bsub hz)) (kd n z (Bsub hz))]
      rw [e1]
      refine lt_of_le_of_lt P ?_
      rw [e2]
      have h := hN m hm n hn
      rw [lt_div_iff₀ (by positivity)] at h
      linarith
    have heqc : ∀ φ : ℂ → ℝ, ContDiff ℝ ∞ φ → HasCompactSupport φ → tsupport φ ⊆ B →
        Tendsto (fun n => ∫ z in B, ⟪grad (k n) z, grad φ z⟫_ℝ) atTop (𝓝 0) := by
      intro φ hφ hc hsub
      have htx : tsupport φ ⊆ (chartAt ℂ x).target := hsub.trans (Bsub.trans (A.hsub i))
      have hs : Smooth (ext x φ) := smooth_ext x hφ hc htx
      set w : smoothFns M := ⟨ext x φ, hs⟩ with hw
      have hgφ : ContinuousOn (grad φ) (closedBall z0 (2 * r)) :=
        (continuousOn_grad isOpen_univ hφ.contDiffOn).mono (subset_univ _)
      have j : ∀ v : Form M, IntegrableOn (fun z => ⟪v.v x z, grad φ z⟫_ℝ) B := fun v =>
        ((((v.cont x).mono (A.hsub i)).inner hgφ).integrableOn_compact
          (isCompact_closedBall _ _)).mono_set Bsub
      have pair : ∀ v : Form M, ⟪emb A v, A.T w⟫_ℝ = ∫ z in B, ⟪v.v x z, grad φ z⟫_ℝ := fun v =>
        inner_emb_ext A v x measurableSet_ball (isCompact_closedBall _ _) Bsub (A.hsub i) hc
          hsub hs
      have e : ∀ n, ∫ z in B, ⟪grad (k n) z, grad φ z⟫_ℝ = ⟪a - A.T (u n), A.T w⟫_ℝ := by
        intro n
        have e1 : ⟪a, A.T w⟫_ℝ = ∫ z in B, ⟪α.v x z, grad φ z⟫_ℝ := pair α
        have e2 : ⟪A.T (u n), A.T w⟫_ℝ =
            ∫ z in B, ⟪(gradForm (u n)).v x z, grad φ z⟫_ℝ := pair (gradForm (u n))
        rw [inner_sub_left, e1, e2, ← integral_sub (j α) (j (gradForm (u n)))]
        refine setIntegral_congr_fun measurableSet_ball fun z hz => ?_
        show ⟪grad (k n) z, grad φ z⟫_ℝ =
          ⟪α.v x z, grad φ z⟫_ℝ - ⟪grad (coord x (u n)) z, grad φ z⟫_ℝ
        have eα : α.v x z = grad h0 z :=
          grad_coord_shift K g gb x (BU hz).1 (K.mem_ix _) (BU hz).2
        rw [eα, gradk n z (BU hz), inner_sub_left]
      have t : Tendsto (fun n => ⟪a - A.T (u n), A.T w⟫_ℝ) atTop (𝓝 ⟪a - β, A.T w⟫_ℝ) :=
        (tendsto_const_nhds.sub Tlim).inner tendsto_const_nhds
      rw [orth] at t
      exact t.congr fun n => (e n).symm
    obtain ⟨P, hP, lim⟩ := planar_regularity (c := z0) (δ := r) r0 Uo sub2 k b ks hgc hbc heqc
    refine ⟨fun z => h0 z - (P z).re, fun n => - b n, ⟨P, hP, rfl⟩, ?_⟩
    refine lim.congr fun n => ?_
    refine setIntegral_congr_fun measurableSet_ball fun z _ => ?_
    show (h0 z - coord x (u n) z - b n - (P z).re) ^ 2 =
      (coord x (u n) z - (-b n) - (h0 z - (P z).re)) ^ 2
    ring
  choose F c hF hlim using disc
  have Fc : ∀ i, ContinuousOn (F i) (closedBall (A.z i) (A.r i)) := by
    intro i
    obtain ⟨P, hP, e⟩ := hF i
    have r0 := A.hr i
    have s1 : closedBall (A.z i) (A.r i) ⊆
        (chartAt ℂ (A.x i)).target ∩ (chartAt ℂ (A.x i)).symm ⁻¹' K.U (K.ix (A.x i)) := by
      intro z hz
      have h2 : z ∈ closedBall (A.z i) (2 * A.r i) :=
        closedBall_subset_closedBall (by linarith) hz
      exact ⟨A.hsub i h2, hA i z h2⟩
    have s2 : closedBall (A.z i) (A.r i) ⊆ ball (A.z i) (3 * A.r i / 2) :=
      closedBall_subset_ball (by linarith)
    rw [e]
    exact ((gV _ _).continuousOn.mono s1).sub
      (Complex.continuous_re.comp_continuousOn (hP.continuousOn.mono s2))
  -- the constants agree asymptotically on overlaps
  have overlap : ∀ i j, ∀ q ∈ A.D i ∩ A.D j,
      Tendsto (fun n => c j n - c i n) atTop
        (𝓝 (F i (chartAt ℂ (A.x i) q) - F j (chartAt ℂ (A.x j) q))) := by
    rintro i j q ⟨hqi, hqj⟩
    set a0 := chartAt ℂ (A.x j) q with ha0
    have hat : a0 ∈ (chartAt ℂ (A.x j)).target := (chartAt ℂ (A.x j)).map_source hqj.1
    have hsa : (chartAt ℂ (A.x j)).symm a0 = q := (chartAt ℂ (A.x j)).left_inv hqj.1
    have haov : a0 ∈ ov (A.x j) (A.x i) := ⟨hat, by rw [mem_preimage, hsa]; exact hqi.1⟩
    have htr : tr (A.x j) (A.x i) a0 = chartAt ℂ (A.x i) q := by
      show chartAt ℂ (A.x i) ((chartAt ℂ (A.x j)).symm a0) = _
      rw [hsa]
    have hopen : IsOpen ((ov (A.x j) (A.x i) ∩ tr (A.x j) (A.x i) ⁻¹' ball (A.z i) (A.r i)) ∩
        ball (A.z j) (A.r j)) :=
      ((differentiableOn_tr (A.x j) (A.x i)).continuousOn.isOpen_inter_preimage (isOpen_ov _ _)
        isOpen_ball).inter isOpen_ball
    have hmem : a0 ∈ (ov (A.x j) (A.x i) ∩ tr (A.x j) (A.x i) ⁻¹' ball (A.z i) (A.r i)) ∩
        ball (A.z j) (A.r j) := ⟨⟨haov, by rw [mem_preimage, htr]; exact hqi.2⟩, hqj.2⟩
    obtain ⟨δ, δ0, hδ⟩ := Metric.nhds_basis_closedBall.mem_iff.1 (hopen.mem_nhds hmem)
    obtain ⟨C, C0, hC⟩ := exists_change_bound (A.x j) (A.x i) (a := a0) (δ := δ)
      (fun z hz => (hδ hz).1.1)
    have Δj : ball a0 δ ⊆ ball (A.z j) (A.r j) := fun z hz =>
      (hδ (ball_subset_closedBall hz)).2
    have Δov : closedBall a0 δ ⊆ ov (A.x j) (A.x i) := fun z hz => (hδ hz).1.1
    have Δi : MapsTo (tr (A.x j) (A.x i)) (closedBall a0 δ) (ball (A.z i) (A.r i)) :=
      fun z hz => (hδ hz).1.2
    set e : ℂ → ℝ := fun z => F i (tr (A.x j) (A.x i) z) - F j z with he
    have trc : ContinuousOn (tr (A.x j) (A.x i)) (closedBall a0 δ) :=
      (differentiableOn_tr _ _).continuousOn.mono Δov
    have ec : ContinuousOn e (closedBall a0 δ) :=
      ((Fc i).comp trc (Δi.mono_right ball_subset_closedBall)).sub
        ((Fc j).mono fun z hz => ball_subset_closedBall (hδ hz).2)
    have ea : e a0 = F i (chartAt ℂ (A.x i) q) - F j a0 := by
      show F i (tr (A.x j) (A.x i) a0) - F j a0 = _
      rw [htr]
    rw [← ea]
    refine tendsto_const_of_sq δ0 ec _ ?_
    have fc : ∀ (k : Fin A.n) (n : ℕ),
        ContinuousOn (fun w => (coord (A.x k) (u n) w - c k n - F k w) ^ 2)
          (closedBall (A.z k) (A.r k)) := fun k n =>
      (((((u n).2 (A.x k)).continuousOn.mono (A.closedBall_sub k)).sub continuousOn_const).sub
        (Fc k)).pow 2
    have bound : ∀ n, ∫ z in ball a0 δ, (c j n - c i n - e z) ^ 2 ≤
        2 * (∫ z in ball (A.z j) (A.r j), (coord (A.x j) (u n) z - c j n - F j z) ^ 2) +
          2 * (C * ∫ w in ball (A.z i) (A.r i), (coord (A.x i) (u n) w - c i n - F i w) ^ 2) := by
      intro n
      have gj : IntegrableOn (fun w => (coord (A.x j) (u n) w - c j n - F j w) ^ 2)
          (ball (A.z j) (A.r j)) := integrableOn_ball_of_continuousOn (fc j n)
      have gi : IntegrableOn (fun w => (coord (A.x i) (u n) w - c i n - F i w) ^ 2)
          (ball (A.z i) (A.r i)) := integrableOn_ball_of_continuousOn (fc i n)
      have i1 : IntegrableOn (fun w => (coord (A.x j) (u n) w - c j n - F j w) ^ 2)
          (ball a0 δ) := gj.mono_set Δj
      have i2 : IntegrableOn (fun z => (coord (A.x i) (u n) (tr (A.x j) (A.x i) z) - c i n -
          F i (tr (A.x j) (A.x i) z)) ^ 2) (ball a0 δ) :=
        integrableOn_ball_of_continuousOn
          ((fc i n).comp trc (Δi.mono_right ball_subset_closedBall))
      have i3 : IntegrableOn (fun z => (c j n - c i n - e z) ^ 2) (ball a0 δ) :=
        integrableOn_ball_of_continuousOn ((continuousOn_const.sub ec).pow 2)
      have le : ∫ z in ball a0 δ, (c j n - c i n - e z) ^ 2 ≤
          ∫ z in ball a0 δ, (2 * (coord (A.x j) (u n) z - c j n - F j z) ^ 2 +
            2 * (coord (A.x i) (u n) (tr (A.x j) (A.x i) z) - c i n -
              F i (tr (A.x j) (A.x i) z)) ^ 2) := by
        refine setIntegral_mono_on i3 ((i1.const_mul 2).add (i2.const_mul 2)) measurableSet_ball
          fun z hz => ?_
        have h1 : coord (A.x j) (u n) z = coord (A.x i) (u n) (tr (A.x j) (A.x i) z) :=
          coord_eq_tr _ (Δov (ball_subset_closedBall hz))
        show (c j n - c i n - (F i (tr (A.x j) (A.x i) z) - F j z)) ^ 2 ≤ _
        rw [h1]
        nlinarith [sq_nonneg ((coord (A.x i) (u n) (tr (A.x j) (A.x i) z) - c j n - F j z) +
          (coord (A.x i) (u n) (tr (A.x j) (A.x i) z) - c i n - F i (tr (A.x j) (A.x i) z)))]
      rw [integral_add (i1.const_mul 2) (i2.const_mul 2), integral_mul_left,
        integral_mul_left] at le
      refine le.trans (add_le_add (mul_le_mul_of_nonneg_left ?_ zero_le_two)
        (mul_le_mul_of_nonneg_left ?_ zero_le_two))
      · exact setIntegral_mono_set gj (Eventually.of_forall fun _ => sq_nonneg _) Δj.eventuallyLE
      · exact hC (fun w => (coord (A.x i) (u n) w - c i n - F i w) ^ 2) (ball (A.z i) (A.r i))
          (fun _ => sq_nonneg _) gi (Δi.mono_left ball_subset_closedBall)
    have t : Tendsto (fun n =>
        2 * (∫ z in ball (A.z j) (A.r j), (coord (A.x j) (u n) z - c j n - F j z) ^ 2) +
          2 * (C * ∫ w in ball (A.z i) (A.r i), (coord (A.x i) (u n) w - c i n - F i w) ^ 2))
        atTop (𝓝 0) := by
      have := ((hlim j).const_mul 2).add (((hlim i).const_mul C).const_mul 2)
      simpa using this
    exact squeeze_zero (fun n => integral_nonneg fun _ => sq_nonneg _) bound t
  -- normalise the constants class by class
  let Rel : Fin A.n → Fin A.n → Prop := fun i j =>
    ∃ l : ℝ, Tendsto (fun n => c i n - c j n) atTop (𝓝 l)
  have eqv : Equivalence Rel :=
    { refl := fun i => ⟨0, by simp⟩
      symm := fun ⟨l, h⟩ => ⟨-l, h.neg.congr fun n => by ring⟩
      trans := fun ⟨l, h⟩ ⟨l', h'⟩ => ⟨l + l', (h.add h').congr fun n => by ring⟩ }
  let st : Setoid (Fin A.n) := ⟨Rel, eqv⟩
  set rep : Fin A.n → Fin A.n := fun i => (Quotient.mk st i).out with hrep
  have hrel : ∀ i, Rel i (rep i) := fun i => eqv.symm (Quotient.mk_out (s := st) i)
  choose e he using hrel
  have glue : ∀ i j, ∀ q ∈ A.D i ∩ A.D j,
      F i (chartAt ℂ (A.x i) q) + e i = F j (chartAt ℂ (A.x j) q) + e j := by
    intro i j q hq
    have t := overlap i j q hq
    have hij : Rel i j :=
      ⟨-(F i (chartAt ℂ (A.x i) q) - F j (chartAt ℂ (A.x j) q)),
        t.neg.congr fun n => by ring⟩
    have hr : rep i = rep j := congrArg Quotient.out (Quotient.sound (s := st) hij)
    have t' : Tendsto (fun n => c j n - c i n) atTop (𝓝 (e j - e i)) := by
      have h := (he j).sub (he i)
      rw [← hr] at h
      exact h.congr fun n => by ring
    have := tendsto_nhds_unique t t'
    linarith
  choose ι hι using A.exists_mem_D
  set φ : M → ℝ := fun q => F (ι q) (chartAt ℂ (A.x (ι q)) q) + e (ι q) with hφ
  have φD : ∀ i, ∀ q ∈ A.D i, φ q = F i (chartAt ℂ (A.x i) q) + e i := fun i q hq =>
    glue (ι q) i q ⟨hι q, hq⟩
  have DU : ∀ j, ∀ y ∈ A.D j, y ∈ K.U (K.ix (A.x j)) := by
    intro j y hy
    have h1 : chartAt ℂ (A.x j) y ∈ closedBall (A.z j) (2 * A.r j) :=
      ball_subset_closedBall (ball_subset_ball (by linarith [A.hr j]) hy.2)
    have h2 := hA j _ h1
    rwa [(chartAt ℂ (A.x j)).left_inv hy.1] at h2
  refine representative_of_family K (fun i y => g i y - φ y) (fun i j y hy => ?_)
    (fun i x hx => ?_)
  · have := gb i j y hy
    show (g i y - φ y) - (g j y - φ y) = K.b i j y
    linarith
  obtain ⟨j, hj⟩ := A.exists_mem_D x
  obtain ⟨P, hP, hFP⟩ := hF j
  have hxt : chartAt ℂ x x ∈ (chartAt ℂ x).target := mem_chart_target ℂ x
  have hsa : (chartAt ℂ x).symm (chartAt ℂ x x) = x := (chartAt ℂ x).left_inv (mem_chart_source ℂ x)
  have haov : chartAt ℂ x x ∈ ov x (A.x j) := ⟨hxt, by rw [mem_preimage, hsa]; exact hj.1⟩
  have htr : tr x (A.x j) (chartAt ℂ x x) = chartAt ℂ (A.x j) x := by
    show chartAt ℂ (A.x j) ((chartAt ℂ x).symm (chartAt ℂ x x)) = _
    rw [hsa]
  refine ⟨fun z => P (tr x (A.x j) z) + ((K.b i (K.ix (A.x j)) x - e j : ℝ) : ℂ), ?_, ?_⟩
  · have h1 : AnalyticAt ℂ P (tr x (A.x j) (chartAt ℂ x x)) :=
      (hP.analyticOnNhd isOpen_ball) _ (by
        rw [htr]
        exact ball_subset_ball (by linarith [A.hr j]) hj.2)
    have h2 : AnalyticAt ℂ (tr x (A.x j)) (chartAt ℂ x x) :=
      ((differentiableOn_tr x (A.x j)).analyticOnNhd (isOpen_ov _ _)) _ haov
    exact (h1.comp h2).add analyticAt_const
  have near : ∀ᶠ y in 𝓝 x, y ∈ K.U i ∧ y ∈ A.D j ∧
      K.b i (K.ix (A.x j)) y = K.b i (K.ix (A.x j)) x := by
    filter_upwards [(K.isOpen i).mem_nhds hx, (A.isOpen_D j).mem_nhds hj,
      K.lc i (K.ix (A.x j)) x ⟨hx, DU j x hj⟩] with y h1 h2 h3
    exact ⟨h1, h2, h3⟩
  have near' : ∀ᶠ z in 𝓝 (chartAt ℂ x x), (chartAt ℂ x).symm z ∈ K.U i ∧
      (chartAt ℂ x).symm z ∈ A.D j ∧
      K.b i (K.ix (A.x j)) ((chartAt ℂ x).symm z) = K.b i (K.ix (A.x j)) x := by
    rw [← hsa] at near
    have h := ((chartAt ℂ x).continuousAt_symm hxt).eventually near
    rwa [hsa] at h
  filter_upwards [near'] with z hz
  obtain ⟨h1, h2, h3⟩ := hz
  set y := (chartAt ℂ x).symm z with hy
  have e1 : coord (A.x j) (g (K.ix (A.x j))) (chartAt ℂ (A.x j) y) = g (K.ix (A.x j)) y := by
    show g (K.ix (A.x j)) ((chartAt ℂ (A.x j)).symm (chartAt ℂ (A.x j) y)) = _
    rw [(chartAt ℂ (A.x j)).left_inv h2.1]
  have e2 := gb i (K.ix (A.x j)) y ⟨h1, DU j y h2⟩
  have e3 : F j (chartAt ℂ (A.x j) y) =
      g (K.ix (A.x j)) y - (P (chartAt ℂ (A.x j) y)).re := by
    rw [hFP, ← e1]
  have e4 : tr x (A.x j) z = chartAt ℂ (A.x j) y := rfl
  show g i y - φ y = (P (tr x (A.x j) z) + ((K.b i (K.ix (A.x j)) x - e j : ℝ) : ℂ)).re
  rw [φD j y h2, e3, e4, Complex.add_re, Complex.ofReal_re, ← h3, ← e2]
  ring

end ImplicitAtlas.Full.DM.Impl.HodgeRep
end
