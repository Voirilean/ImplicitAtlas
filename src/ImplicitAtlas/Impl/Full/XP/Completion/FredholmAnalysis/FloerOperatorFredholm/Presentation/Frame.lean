import Mathlib
import ImplicitAtlas.Impl.Full.XP.Completion.FredholmAnalysis.FloerOperatorFredholm.Presentation.Geometry

/-! A global unitary periodic frame of the pull back of the tangent bundle along a Floer
cylinder whose ends are constant: transport along the asymptotic loop, monodromy correction,
transport along the cylinder, and Gram-Schmidt. -/

noncomputable section

namespace ImplicitAtlas.Impl.Full.XP.Completion.FredholmAnalysis.FloerOperatorFredholm.Presentation

open Set Filter
open ImplicitAtlas.Full.EL ImplicitAtlas.Full.AN
open ImplicitAtlas.Impl.Full.XP.TerminalAnalysis.RecoveredFredholm.FloerEndMap
open ImplicitAtlas.Impl.Full.XP.TerminalAnalysis.RecoveredFredholm.Asymptotic.Transport
open scoped ContDiff Manifold Topology RealInnerProductSpace

section Steps

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]

/-- Uniformly small transport steps for a periodic family of projections. -/
theorem exists_small (P K : ℝ × ℝ → V →L[ℝ] V) (hP : Continuous P) (hK : Continuous K)
    (hPper : ∀ t θ, P (t + 1, θ) = P (t, θ)) (hKper : ∀ t θ, K (t + 1, θ) = K (t, θ))
    (a b C : ℝ) : ∃ M : ℕ, 0 < M ∧ ∀ t, ∀ θ ∈ Icc a b, ∀ θ' ∈ Icc a b, |θ' - θ| ≤ C / M →
      ‖P (t, θ') - P (t, θ)‖ + ‖K (t, θ') - K (t, θ)‖ * ‖K (t, θ)‖ < 1 := by
  set S : Set (ℝ × ℝ) := Icc (0 : ℝ) 1 ×ˢ Icc a b with hS
  have hSc : IsCompact S := isCompact_Icc.prod isCompact_Icc
  obtain ⟨Kb, hKb⟩ := hSc.exists_bound_of_continuousOn hK.continuousOn
  set Kc : ℝ := max Kb 0 with hKc
  have hKc0 : 0 ≤ Kc := le_max_right _ _
  set ε : ℝ := 1 / (2 * (Kc + 1)) with hε
  have hε0 : 0 < ε := by positivity
  have huc := hSc.uniformContinuousOn_of_continuous (hP.prod_mk hK).continuousOn
  obtain ⟨δ, hδ0, hδ⟩ := Metric.uniformContinuousOn_iff.1 huc ε hε0
  obtain ⟨M, hM⟩ := exists_nat_gt (max (|C| / δ) 1)
  have hM1 : (1 : ℝ) < M := (le_max_right _ _).trans_lt hM
  have hM0 : (0 : ℝ) < M := zero_lt_one.trans hM1
  refine ⟨M, by exact_mod_cast hM0, fun t θ hθ θ' hθ' hd => ?_⟩
  have hCM : C / M < δ := by
    have h1 : |C| / δ < M := (le_max_left _ _).trans_lt hM
    have h2 : |C| < M * δ := (div_lt_iff₀ hδ0).1 h1
    rw [div_lt_iff₀ hM0, mul_comm]
    exact (le_abs_self C).trans_lt h2
  have red : ∀ (Q : ℝ × ℝ → V →L[ℝ] V), (∀ t θ, Q (t + 1, θ) = Q (t, θ)) → ∀ θ,
      Q (Int.fract t, θ) = Q (t, θ) := by
    intro Q hQ θ
    have h : Function.Periodic (fun t => Q (t, θ)) 1 := fun t => hQ t θ
    have h2 := h.sub_int_mul_eq (x := t) ⌊t⌋
    rw [mul_one] at h2
    exact h2
  have hm1 : (Int.fract t, θ) ∈ S := ⟨⟨Int.fract_nonneg t, (Int.fract_lt_one t).le⟩, hθ⟩
  have hm2 : (Int.fract t, θ') ∈ S := ⟨⟨Int.fract_nonneg t, (Int.fract_lt_one t).le⟩, hθ'⟩
  have hdist : dist (Int.fract t, θ') (Int.fract t, θ) < δ := by
    rw [Prod.dist_eq]
    simp only [dist_self, Real.dist_eq]
    rw [max_eq_right (abs_nonneg _)]
    exact hd.trans_lt hCM
  have h := hδ _ hm2 _ hm1 hdist
  rw [Prod.dist_eq] at h
  have h1 : ‖P (Int.fract t, θ') - P (Int.fract t, θ)‖ < ε := by
    rw [← dist_eq_norm]
    exact (le_max_left _ _).trans_lt h
  have h2 : ‖K (Int.fract t, θ') - K (Int.fract t, θ)‖ < ε := by
    rw [← dist_eq_norm]
    exact (le_max_right _ _).trans_lt h
  have h3 : ‖K (Int.fract t, θ)‖ ≤ Kc := (hKb _ hm1).trans (le_max_left _ _)
  rw [red P hPper, red P hPper] at h1
  rw [red K hKper, red K hKper] at h2
  rw [red K hKper] at h3
  have h4 : ‖K (t, θ') - K (t, θ)‖ * ‖K (t, θ)‖ ≤ ε * Kc :=
    mul_le_mul h2.le h3 (norm_nonneg _) hε0.le
  have h5 : ε + ε * Kc = 1 / 2 := by
    rw [hε]
    field_simp
    ring
  linarith

/-- A function which is periodic near the integers descends to a smooth periodic function. -/
theorem contDiff_fract (f : ℝ → V) (hf : ContDiff ℝ ∞ f)
    (h : ∀ x ∈ Ioo (-(1 / 4) : ℝ) (1 / 4), f (x + 1) = f x) :
    ContDiff ℝ ∞ (fun t => f (Int.fract t)) := by
  refine contDiff_iff_contDiffAt.2 fun t0 => ?_
  have h0 := Int.floor_add_fract t0
  have h1 := Int.fract_nonneg t0
  have h2 := Int.fract_lt_one t0
  by_cases hmid : Int.fract t0 ∈ Ioo (1 / 8 : ℝ) (7 / 8)
  · refine (hf.comp (contDiff_id.sub contDiff_const (g := fun _ => (⌊t0⌋ : ℝ)))).contDiffAt
      |>.congr_of_eventuallyEq ?_
    have hn : Ioo (⌊t0⌋ : ℝ) (⌊t0⌋ + 1) ∈ 𝓝 t0 :=
      Ioo_mem_nhds (by linarith [hmid.1]) (by linarith [hmid.2])
    filter_upwards [hn] with t ht
    have e : ⌊t⌋ = ⌊t0⌋ := Int.floor_eq_iff.2 ⟨ht.1.le, ht.2⟩
    show f (Int.fract t) = f (t - ⌊t0⌋)
    rw [Int.fract, e]
  · obtain ⟨n, hn⟩ : ∃ n : ℤ, |t0 - n| ≤ 1 / 8 := by
      rcases le_or_lt (Int.fract t0) (1 / 8) with hc | hc
      · refine ⟨⌊t0⌋, ?_⟩
        rw [abs_le]
        constructor <;> linarith
      · have hc' : 7 / 8 ≤ Int.fract t0 := by
          by_contra hcon
          exact hmid ⟨hc, not_le.1 hcon⟩
        refine ⟨⌊t0⌋ + 1, ?_⟩
        push_cast
        rw [abs_le]
        constructor <;> linarith
    refine (hf.comp (contDiff_id.sub contDiff_const (g := fun _ => (n : ℝ)))).contDiffAt
      |>.congr_of_eventuallyEq ?_
    have hn' := abs_le.1 hn
    have hN : Ioo ((n : ℝ) - 1 / 4) (n + 1 / 4) ∈ 𝓝 t0 :=
      Ioo_mem_nhds (by linarith [hn'.1]) (by linarith [hn'.2])
    filter_upwards [hN] with t ht
    show f (Int.fract t) = f (t - n)
    rcases le_or_lt (n : ℝ) t with hc | hc
    · have e : ⌊t⌋ = n := Int.floor_eq_iff.2 ⟨hc, by linarith [ht.2]⟩
      rw [Int.fract, e]
    · have e : ⌊t⌋ = n - 1 := Int.floor_eq_iff.2
        ⟨by push_cast; linarith [ht.1], by push_cast; linarith⟩
      rw [Int.fract, e]
      have := h (t - n) ⟨by linarith [ht.1], by linarith⟩
      rw [← this]
      congr 1
      push_cast
      ring

end Steps

/-- The point of the plane with time `t` and longitudinal coordinate `θ`. -/
def pt (t θ : ℝ) : PlaneCoord := t • planeDir 0 + θ • planeDir 1

theorem pt_zero (t θ : ℝ) : pt t θ 0 = t := by
  simp [pt, planeDir]

theorem pt_one (t θ : ℝ) : pt t θ 1 = θ := by
  simp [pt, planeDir]

theorem pt_eta (y : PlaneCoord) : pt (y 0) (y 1) = y := by
  apply (WithLp.equiv 2 (Fin 2 → ℝ)).injective
  funext i
  fin_cases i
  · exact pt_zero _ _
  · exact pt_one _ _

theorem pt_add_one (t θ : ℝ) : pt (t + 1) θ = pt t θ + planeDir 0 := by
  unfold pt
  rw [add_smul, one_smul]
  abel

theorem contDiff_coord (i : Fin 2) : ContDiff ℝ ∞ (fun y : PlaneCoord => y i) :=
  (EuclideanSpace.proj (𝕜 := ℝ) i).contDiff

theorem contDiff_pt {D : Type*} [NormedAddCommGroup D] [NormedSpace ℝ D] {a b : D → ℝ}
    (ha : ContDiff ℝ ∞ a) (hb : ContDiff ℝ ∞ b) : ContDiff ℝ ∞ (fun y => pt (a y) (b y)) :=
  (ha.smul contDiff_const).add (hb.smul contDiff_const)

section Loop

variable {X : FloerCylinderInput} (B : Emb X)

theorem lin_base {d : ℕ} {s0 : ℝ} {x0 : X.target.M} (Bx : Cd d ≃L[ℝ] Eu X)
    (hBx : ∀ v, Jc s0 x0 (Bx v) = Bx (J0 d v)) :
    Lin (J0 d) (Pr B x0) (Kr B s0 x0) ((Phi B x0).comp (Bx : Cd d →L[ℝ] Eu X)) := by
  refine ⟨fun v => ?_, fun v => ?_, (Phi_inj B x0).comp Bx.injective⟩
  · show Phi B x0 (linv (Phi B x0) (Phi B x0 (Bx v))) = Phi B x0 (Bx v)
    rw [linv_Phi]
  · show Phi B x0 (Jc s0 x0 (linv (Phi B x0) (Phi B x0 (Bx v)))) = Phi B x0 (Bx (J0 d v))
    rw [linv_Phi, hBx]

set_option maxHeartbeats 1600000 in
/-- A smooth periodic complex frame along a periodic loop. -/
theorem exists_loopFrame (γ : ℝ → X.target.M) (hγ : ContMDiff 𝓘(ℝ, ℝ) X.target.I ∞ γ)
    (hper : ∀ t, γ (t + 1) = γ t) (s0 : ℝ) {d : ℕ} (Bx : Cd d ≃L[ℝ] Eu X)
    (hBx : ∀ v, Jc s0 (γ 0) (Bx v) = Bx (J0 d v)) :
    ∃ W : ℝ → Cd d →L[ℝ] EuclideanSpace ℝ (Fin B.N), ContDiff ℝ ∞ W ∧
      (∀ t, W (t + 1) = W t) ∧
      ∀ t, Lin (J0 d) (Pr B (γ t)) (Kr B s0 (γ t)) (W t) := by
  set x0 := γ 0 with hx0
  set W0 : Cd d →L[ℝ] EuclideanSpace ℝ (Fin B.N) := (Phi B x0).comp (Bx : Cd d →L[ℝ] Eu X)
    with hW0
  have h0lin : Lin (J0 d) (Pr B x0) (Kr B s0 x0) W0 := lin_base B Bx hBx
  set P : ℝ → EuclideanSpace ℝ (Fin B.N) →L[ℝ] EuclideanSpace ℝ (Fin B.N) :=
    fun θ => Pr B (γ θ) with hPd
  set K : ℝ → EuclideanSpace ℝ (Fin B.N) →L[ℝ] EuclideanSpace ℝ (Fin B.N) :=
    fun θ => Kr B s0 (γ θ) with hKd
  have hPs : ContDiff ℝ ∞ P := contDiff_Pr B hγ
  have hKs : ContDiff ℝ ∞ K := contDiff_Kr B hγ contDiff_const
  have hPper : ∀ θ, P (θ + 1) = P θ := fun θ => by simp only [hPd, hper]
  have hKper : ∀ θ, K (θ + 1) = K θ := fun θ => by simp only [hKd, hper]
  have hgeo : ∀ θ, Geo (P θ) (K θ) := fun θ => geo B s0 (γ θ)
  -- transport from the base point to the point at the ramped time
  obtain ⟨M, hM0, hM⟩ := exists_small (fun p => P p.2) (fun p => K p.2)
    (hPs.continuous.comp continuous_snd) (hKs.continuous.comp continuous_snd)
    (fun _ _ => rfl) (fun _ _ => rfl) 0 1 1
  have hMr : (0 : ℝ) < M := by exact_mod_cast hM0
  set θ1 : ℕ → ℝ → ℝ := fun m t => (m : ℝ) / M * ramp t with hθ1
  set W1 : ℝ → Cd d →L[ℝ] EuclideanSpace ℝ (Fin B.N) := fun t =>
    tr (J0 d) (fun m t => P (θ1 m t)) (fun m t => K (θ1 m t)) (fun _ => W0) M t with hW1d
  have hθ10 : ∀ t, θ1 0 t = 0 := fun t => by simp [hθ1]
  have hθ1M : ∀ t, θ1 M t = ramp t := fun t => by simp [hθ1, hMr.ne']
  have hθ1mem : ∀ m ≤ M, ∀ t, θ1 m t ∈ Icc (0 : ℝ) 1 := by
    intro m hm t
    have h1 : (m : ℝ) / M ≤ 1 := by
      rw [div_le_one hMr]
      exact_mod_cast hm
    have h2 := ramp_mem t
    exact ⟨mul_nonneg (by positivity) h2.1, mul_le_one₀ h1 h2.1 h2.2⟩
  have hW1lin : ∀ t, Lin (J0 d) (P (ramp t)) (K (ramp t)) (W1 t) := by
    intro t
    have h := tr_lin (J0_J0 d) (P := fun m t => P (θ1 m t)) (K := fun m t => K (θ1 m t))
      (W0 := fun _ => W0) M (fun m t => hgeo _) (fun t => by
        simp only [hθ10]
        exact h0lin) (fun m hm t => by
        have hd : |θ1 (m + 1) t - θ1 m t| ≤ 1 / M := by
          have e : θ1 (m + 1) t - θ1 m t = ramp t / M := by
            simp only [hθ1]
            push_cast
            ring
          rw [e, abs_of_nonneg (div_nonneg (ramp_mem t).1 hMr.le)]
          exact div_le_div_of_nonneg_right (ramp_mem t).2 hMr.le
        exact hM 0 _ (hθ1mem m hm.le t) _ (hθ1mem (m + 1) hm t) hd) M le_rfl t
    simp only [hθ1M] at h
    exact h
  have hW1s : ContDiff ℝ ∞ W1 := by
    refine contDiff_tr (fun m => ?_) (fun m => ?_) contDiff_const M
    · exact hPs.comp (contDiff_const.mul contDiff_ramp)
    · exact hKs.comp (contDiff_const.mul contDiff_ramp)
  have hW1low : ∀ t ≤ (1 / 4 : ℝ), W1 t = W0 := by
    intro t ht
    have e : ∀ m, θ1 m t = 0 := fun m => by simp [hθ1, ramp_zero ht]
    refine tr_const (J0_J0 d) (P := fun m t => P (θ1 m t)) (K := fun m t => K (θ1 m t))
      (W0 := fun _ => W0) (y := t) (by
        simp only [hθ10]
        exact h0lin) M (fun m _ => by simp only [e, and_self]) M le_rfl
  have hW1high : ∀ t, (3 / 4 : ℝ) ≤ t → W1 t = W1 1 := by
    intro t ht
    have e : ∀ m, θ1 m t = θ1 m 1 := fun m => by
      simp only [hθ1, ramp_one ht, ramp_one (by norm_num : (3 / 4 : ℝ) ≤ 1)]
    exact tr_congr (J := J0 d) (P := fun m t => P (θ1 m t)) (K := fun m t => K (θ1 m t))
      (W0 := fun _ => W0) (P' := fun m t => P (θ1 m t)) (K' := fun m t => K (θ1 m t))
      (W0' := fun _ => W0) (y := t) (y' := 1) rfl M (fun m _ => by simp only [e, and_self])
      M le_rfl
  -- the monodromy
  set We := W1 1 with hWe
  have hγ1 : γ 1 = x0 := by
    have h := hper 0
    rwa [zero_add] at h
  have hWelin : Lin (J0 d) (Pr B x0) (Kr B s0 x0) We := by
    have h := hW1lin 1
    rw [ramp_one (by norm_num : (3 / 4 : ℝ) ≤ 1)] at h
    simp only [hPd, hKd, hγ1] at h
    exact h
  set R : Cd d →L[ℝ] Cd d :=
    ((Bx.symm : Eu X →L[ℝ] Cd d).comp (linv (Phi B x0))).comp We with hRd
  have hR : ∀ v, Phi B x0 (Bx (R v)) = We v := by
    intro v
    show Phi B x0 (Bx (Bx.symm (linv (Phi B x0) (We v)))) = We v
    rw [ContinuousLinearEquiv.apply_symm_apply]
    exact hWelin.proj v
  have hRJ : ∀ v, R (J0 d v) = J0 d (R v) := by
    intro v
    apply Bx.injective
    apply Phi_inj B x0
    rw [hR, ← hWelin.cplx, ← hR v]
    show Phi B x0 (Jc s0 x0 (linv (Phi B x0) (Phi B x0 (Bx (R v))))) = _
    rw [linv_Phi, hBx]
  have hRinj : Function.Injective R := by
    intro a b hab
    apply hWelin.inj
    rw [← hR a, ← hR b, hab]
  obtain ⟨u, hu⟩ := isUnit_of_injective R hRinj
  have hcomm : Commute ((u⁻¹ : (Cd d →L[ℝ] Cd d)ˣ) : Cd d →L[ℝ] Cd d) (J0 d) := by
    refine Commute.units_inv_left ?_
    rw [hu]
    exact ContinuousLinearMap.ext hRJ
  obtain ⟨Q, hQs, hQu, hQ1, hQS, hQJ⟩ :=
    commPath (J0 d) _ (J0_sq d) (u⁻¹).isUnit hcomm
  set W2 : ℝ → Cd d →L[ℝ] EuclideanSpace ℝ (Fin B.N) := fun t => (W1 t).comp (Q t) with hW2d
  have hW2s : ContDiff ℝ ∞ W2 := hW1s.clm_comp hQs
  have hQinj : ∀ t, Function.Injective (Q t) := by
    intro t a b hab
    obtain ⟨w, hw⟩ := hQu t
    have h : ∀ z, (↑w⁻¹ : Cd d →L[ℝ] Cd d) (Q t z) = z := by
      intro z
      have h2 := DFunLike.congr_fun w.inv_mul z
      rw [← hw]
      exact h2
    rw [← h a, ← h b, hab]
  have hW2lin : ∀ t, Lin (J0 d) (P (ramp t)) (K (ramp t)) (W2 t) := by
    intro t
    refine ⟨fun v => (hW1lin t).proj _, fun v => ?_, (hW1lin t).inj.comp (hQinj t)⟩
    show K (ramp t) (W1 t (Q t v)) = W1 t (Q t (J0 d v))
    rw [(hW1lin t).cplx]
    exact congrArg (W1 t) (DFunLike.congr_fun (hQJ t) v).symm
  have hW2low : ∀ t ≤ (1 / 4 : ℝ), W2 t = W0 := by
    intro t ht
    refine ContinuousLinearMap.ext fun v => ?_
    show W1 t (Q t v) = W0 v
    rw [hW1low t ht, hQ1 t ht, ContinuousLinearMap.one_apply]
  have hW2high : ∀ t, (3 / 4 : ℝ) ≤ t → W2 t = W0 := by
    intro t ht
    refine ContinuousLinearMap.ext fun v => ?_
    show W1 t (Q t v) = Phi B x0 (Bx v)
    rw [hW1high t ht, hQS t ht, ← hR]
    have h : R ((↑u⁻¹ : Cd d →L[ℝ] Cd d) v) = v := by
      rw [← hu]
      exact DFunLike.congr_fun u.mul_inv v
    rw [h]
  -- transport from the point at the ramped time to the point at the time itself
  set β : ContDiffBump (1 / 2 : ℝ) := ⟨3 / 4, 3 / 2, by norm_num, by norm_num⟩ with hβ
  obtain ⟨N, hN0, hN⟩ := exists_small (fun p => P p.2) (fun p => K p.2)
    (hPs.continuous.comp continuous_snd) (hKs.continuous.comp continuous_snd)
    (fun _ _ => rfl) (fun _ _ => rfl) (-1) 2 2
  have hNr : (0 : ℝ) < N := by exact_mod_cast hN0
  set θ2 : ℕ → ℝ → ℝ := fun m t => ramp t + (m : ℝ) / N * (β t * (t - ramp t)) with hθ2
  set W3 : ℝ → Cd d →L[ℝ] EuclideanSpace ℝ (Fin B.N) := fun t =>
    tr (J0 d) (fun m t => P (θ2 m t)) (fun m t => K (θ2 m t)) W2 N t with hW3d
  have hθ20 : ∀ t, θ2 0 t = ramp t := fun t => by simp [hθ2]
  have hsupp : ∀ t, β t ≠ 0 → t ∈ Ioo (-1 : ℝ) 2 := by
    intro t ht
    have h : t ∈ Function.support β := ht
    rw [β.support_eq, Metric.mem_ball, Real.dist_eq, abs_lt] at h
    have e : β.rOut = 3 / 2 := rfl
    rw [e] at h
    exact ⟨by linarith [h.1], by linarith [h.2]⟩
  have habs : ∀ t, |β t * (t - ramp t)| ≤ 2 := by
    intro t
    by_cases ht : β t = 0
    · rw [ht, zero_mul, abs_zero]
      norm_num
    · have h := hsupp t ht
      have h2 := ramp_mem t
      rw [abs_mul, abs_of_nonneg β.nonneg]
      have h3 : |t - ramp t| ≤ 2 := by
        rw [abs_le]
        exact ⟨by linarith [h.1, h2.2], by linarith [h.2, h2.1]⟩
      calc β t * |t - ramp t| ≤ 1 * 2 := mul_le_mul β.le_one h3 (abs_nonneg _) zero_le_one
        _ = 2 := one_mul _
  have hθ2mem : ∀ m ≤ N, ∀ t, θ2 m t ∈ Icc (-1 : ℝ) 2 := by
    intro m hm t
    set l : ℝ := (m : ℝ) / N * β t with hl
    have hl0 : 0 ≤ l := mul_nonneg (by positivity) β.nonneg
    have hl1 : l ≤ 1 := by
      have h1 : (m : ℝ) / N ≤ 1 := by
        rw [div_le_one hNr]
        exact_mod_cast hm
      exact mul_le_one₀ h1 β.nonneg β.le_one
    have e : θ2 m t = (1 - l) * ramp t + l * t := by
      simp only [hθ2, hl]
      ring
    have h2 := ramp_mem t
    by_cases ht : β t = 0
    · have : l = 0 := by rw [hl, ht, mul_zero]
      rw [e, this]
      exact ⟨by linarith [h2.1], by linarith [h2.2]⟩
    · have h := hsupp t ht
      rw [e]
      have m1 := mul_nonneg (sub_nonneg.2 hl1) h2.1
      have m2 := mul_le_mul_of_nonneg_left h2.2 (sub_nonneg.2 hl1)
      have m3 := mul_le_mul_of_nonneg_left h.1.le hl0
      have m4 := mul_le_mul_of_nonneg_left h.2.le hl0
      constructor
      · linarith
      · linarith
  have hW3lin : ∀ t ∈ Icc (-(1 / 4) : ℝ) (5 / 4), Lin (J0 d) (P t) (K t) (W3 t) := by
    intro t ht
    have h := tr_lin (J0_J0 d) (P := fun m t => P (θ2 m t)) (K := fun m t => K (θ2 m t))
      (W0 := W2) N (fun m t => hgeo _) (fun t => by
        simp only [hθ20]
        exact hW2lin t) (fun m hm t => by
        have hd : |θ2 (m + 1) t - θ2 m t| ≤ 2 / N := by
          have e : θ2 (m + 1) t - θ2 m t = β t * (t - ramp t) / N := by
            simp only [hθ2]
            push_cast
            ring
          rw [e, abs_div, abs_of_nonneg hNr.le]
          exact div_le_div_of_nonneg_right (habs t) hNr.le
        exact hN 0 _ (hθ2mem m hm.le t) _ (hθ2mem (m + 1) hm t) hd) N le_rfl t
    have hb : β t = 1 := by
      refine β.one_of_mem_closedBall ?_
      have e : β.rIn = 3 / 4 := rfl
      rw [Metric.mem_closedBall, Real.dist_eq, e, abs_le]
      exact ⟨by linarith [ht.1], by linarith [ht.2]⟩
    have hθ : θ2 N t = t := by
      simp only [hθ2, hb, one_mul, div_self hNr.ne']
      ring
    simp only [hθ] at h
    exact h
  have hW3s : ContDiff ℝ ∞ W3 := by
    have hθs : ∀ m, ContDiff ℝ ∞ (θ2 m) := fun m =>
      contDiff_ramp.add (contDiff_const.mul (β.contDiff.mul (contDiff_id.sub contDiff_ramp)))
    exact contDiff_tr (fun m => hPs.comp (hθs m)) (fun m => hKs.comp (hθs m)) hW2s N
  have hW3per : ∀ x ∈ Ioo (-(1 / 4) : ℝ) (1 / 4), W3 (x + 1) = W3 x := by
    intro x hx
    have hr0 : ramp x = 0 := ramp_zero hx.2.le
    have hr1 : ramp (x + 1) = 1 := ramp_one (by linarith [hx.1])
    have hb : ∀ z ∈ Icc (-(1 / 4) : ℝ) (5 / 4), β z = 1 := by
      intro z hz
      refine β.one_of_mem_closedBall ?_
      have e : β.rIn = 3 / 4 := rfl
      rw [Metric.mem_closedBall, Real.dist_eq, e, abs_le]
      exact ⟨by linarith [hz.1], by linarith [hz.2]⟩
    have hb0 : β x = 1 := hb x ⟨hx.1.le, by linarith [hx.2]⟩
    have hb1 : β (x + 1) = 1 := hb (x + 1) ⟨by linarith [hx.1], by linarith [hx.2]⟩
    have hθ : ∀ m, θ2 m (x + 1) = θ2 m x + 1 := by
      intro m
      simp only [hθ2, hr0, hr1, hb0, hb1]
      ring
    have h0 : W2 (x + 1) = W2 x := by
      rw [hW2high (x + 1) (by linarith [hx.1]), hW2low x hx.2.le]
    exact tr_congr (J := J0 d) (P := fun m t => P (θ2 m t)) (K := fun m t => K (θ2 m t))
      (W0 := W2) (P' := fun m t => P (θ2 m t)) (K' := fun m t => K (θ2 m t))
      (W0' := W2) (y := x + 1) (y' := x) h0 N (fun m _ => by
        simp only [hθ, hPper, hKper, and_self]) N le_rfl
  refine ⟨fun t => W3 (Int.fract t), contDiff_fract W3 hW3s hW3per, fun t => ?_, fun t => ?_⟩
  · show W3 (Int.fract (t + 1)) = W3 (Int.fract t)
    rw [Int.fract_add_one]
  · have h := hW3lin (Int.fract t)
      ⟨by linarith [Int.fract_nonneg t], by linarith [Int.fract_lt_one t]⟩
    have e : γ (Int.fract t) = γ t := by
      have hp : Function.Periodic γ 1 := hper
      have h2 := hp.sub_int_mul_eq (x := t) ⌊t⌋
      rw [mul_one] at h2
      exact h2
    simp only [hPd, hKd, e] at h
    exact h

end Loop

section Cylinder

variable {X : FloerCylinderInput}

theorem lift_add_period (y : PlaneCoord) : X.liftMap (y + planeDir 0) = X.liftMap y := by
  simp only [FloerCylinderInput.liftMap, FloerCylinderMap.outward, if_true]
  have h0 : (y + planeDir 0) 0 = y 0 + 1 := by simp [planeDir]
  have h1 : (y + planeDir 0) 1 = y 1 := by simp [planeDir]
  rw [h0, h1]
  congr 1
  have hper : ((y 0 + (1 : ℝ) : ℝ) : FloerTime) = (y 0 : FloerTime) := by
    rw [AddCircle.coe_add, AddCircle.coe_period (p := (1 : ℝ)), add_zero]
  rw [hper]

set_option maxHeartbeats 800000 in
/-- A cutoff of the longitudinal coordinate: the identity on `[-T, T]`, constant outside
`[-T-1, T+1]`. -/
theorem exists_cut (T : ℝ) (hT : 0 < T) : ∃ c : ℝ → ℝ, ContDiff ℝ ∞ c ∧
    (∀ s, |s| ≤ T → c s = s) ∧ (∀ s, T ≤ s → T ≤ c s) ∧ (∀ s, s ≤ -T → c s ≤ -T) ∧
    (∀ s, |c s| ≤ T + 1) ∧ (∀ s, T + 1 ≤ s → c s = c (T + 1)) ∧
    ∀ s, s ≤ -(T + 1) → c s = c (-(T + 1)) := by
  set β : ContDiffBump (0 : ℝ) := ⟨T, T + 1, hT, by linarith⟩ with hβ
  set c : ℝ → ℝ := fun s => ∫ x in (0 : ℝ)..s, β x with hc
  have hβc : Continuous (β : ℝ → ℝ) := β.continuous
  have hint : ∀ a b : ℝ, IntervalIntegrable (β : ℝ → ℝ) MeasureTheory.volume a b :=
    fun a b => hβc.intervalIntegrable a b
  have hder : ∀ s, HasDerivAt c (β s) s := fun s =>
    intervalIntegral.integral_hasDerivAt_right (hint _ _)
      (hβc.stronglyMeasurableAtFilter _ _) hβc.continuousAt
  have hsm : ContDiff ℝ ∞ c := by
    refine contDiff_infty_iff_deriv.2 ⟨fun s => (hder s).differentiableAt, ?_⟩
    have e : deriv c = β := funext fun s => (hder s).deriv
    rw [e]
    exact β.contDiff
  have hsub : ∀ a b : ℝ, c b - c a = ∫ x in a..b, β x := fun a b =>
    intervalIntegral.integral_interval_sub_left (hint _ _) (hint _ _)
  have hmono : Monotone c := by
    intro a b hab
    have h : 0 ≤ ∫ x in a..b, β x :=
      intervalIntegral.integral_nonneg hab fun x _ => β.nonneg
    have := hsub a b
    linarith
  have hid : ∀ s, |s| ≤ T → c s = s := by
    intro s hs
    have h : EqOn (β : ℝ → ℝ) (fun _ => (1 : ℝ)) (uIcc 0 s) := by
      intro x hx
      refine β.one_of_mem_closedBall ?_
      have e : β.rIn = T := rfl
      rw [Metric.mem_closedBall, Real.dist_eq, sub_zero, e]
      have h1 := abs_sub_left_of_mem_uIcc hx
      rw [sub_zero, sub_zero] at h1
      exact h1.trans hs
    show (∫ x in (0 : ℝ)..s, β x) = s
    rw [intervalIntegral.integral_congr h, intervalIntegral.integral_const, sub_zero,
      smul_eq_mul, mul_one]
  have hzero : ∀ x : ℝ, T + 1 ≤ |x| → β x = 0 := by
    intro x hx
    refine β.zero_of_le_dist ?_
    have e : β.rOut = T + 1 := rfl
    rw [Real.dist_eq, sub_zero, e]
    exact hx
  have hhigh : ∀ s, T + 1 ≤ s → c s = c (T + 1) := by
    intro s hs
    have h : EqOn (β : ℝ → ℝ) (fun _ => (0 : ℝ)) (uIcc (T + 1) s) := by
      intro x hx
      rw [uIcc_of_le hs] at hx
      exact hzero x (hx.1.trans (le_abs_self x))
    have h2 := hsub (T + 1) s
    rw [intervalIntegral.integral_congr h, intervalIntegral.integral_zero, sub_eq_zero] at h2
    exact h2
  have hlow : ∀ s, s ≤ -(T + 1) → c s = c (-(T + 1)) := by
    intro s hs
    have h : EqOn (β : ℝ → ℝ) (fun _ => (0 : ℝ)) (uIcc s (-(T + 1))) := by
      intro x hx
      rw [uIcc_of_le hs] at hx
      exact hzero x (le_trans (by linarith [hx.2]) (neg_le_abs x))
    have h2 := hsub s (-(T + 1))
    rw [intervalIntegral.integral_congr h, intervalIntegral.integral_zero, sub_eq_zero] at h2
    exact h2.symm
  have htop : c (T + 1) ≤ T + 1 := by
    have h : (∫ x in (0 : ℝ)..(T + 1), β x) ≤ ∫ _ in (0 : ℝ)..(T + 1), (1 : ℝ) :=
      intervalIntegral.integral_mono_on (by linarith) (hint _ _) intervalIntegrable_const
        fun x _ => β.le_one
    rw [intervalIntegral.integral_const, sub_zero, smul_eq_mul, mul_one] at h
    exact h
  have hbot : -(T + 1) ≤ c (-(T + 1)) := by
    have h : (∫ x in (-(T + 1))..(0 : ℝ), β x) ≤ ∫ _ in (-(T + 1))..(0 : ℝ), (1 : ℝ) :=
      intervalIntegral.integral_mono_on (by linarith) (hint _ _) intervalIntegrable_const
        fun x _ => β.le_one
    rw [intervalIntegral.integral_const, smul_eq_mul, mul_one] at h
    have h2 := hsub (-(T + 1)) 0
    have h0 : c 0 = 0 := intervalIntegral.integral_same
    rw [h0] at h2
    linarith
  refine ⟨c, hsm, hid, fun s hs => ?_, fun s hs => ?_, fun s => ?_, hhigh, hlow⟩
  · have h := hmono hs
    rwa [hid T (by rw [abs_of_pos hT])] at h
  · have h := hmono hs
    rwa [hid (-T) (by rw [abs_neg, abs_of_pos hT])] at h
  · rw [abs_le]
    constructor
    · rcases le_total s (-(T + 1)) with h | h
      · rw [hlow s h]
        exact hbot
      · exact hbot.trans (hmono h)
    · rcases le_total (T + 1) s with h | h
      · rw [hhigh s h]
        exact htop
      · exact (hmono h).trans htop

/-- The data of a smooth periodic unitary frame of `u^*TM` which is independent of the
longitudinal coordinate near both ends. -/
structure CylFrame (X : FloerCylinderInput) (R : ℝ) where
  d : ℕ
  T : ℝ
  pos : 0 < T
  le : R ≤ T
  jplus : ∀ s, T ≤ s → X.path.J s = X.path.plus
  jminus : ∀ s, s ≤ -T → X.path.J s = X.path.minus
  F : PlaneCoord → Cd d ≃L[ℝ] X.target.E
  smooth : ∀ (a : X.target.M) (v : Cd d) (y : PlaneCoord),
    X.liftMap y ∈ (extChartAt X.target.I a).source →
    ContDiffAt ℝ ∞ (fun y => toC X a (X.liftMap y) (F y v)) y
  periodic : ∀ y v, F (y + planeDir 0) v = F y v
  cplx : ∀ y v, (show X.target.E from (X.path.J (y 1)).endo (X.liftMap y) (F y v)) =
    F y (J0 d v)
  unitary : ∀ y v w, X.target.σ.omega (X.liftMap y) (F y v) (F y (J0 d w)) = ⟪v, w⟫
  tail_pos : ∀ y v, T ≤ y 1 → F y v = F (pt (y 0) T) v
  tail_neg : ∀ y v, y 1 ≤ -T → F y v = F (pt (y 0) (-T)) v

variable (B : Emb X)

/-- The tangent vectors of the Euclidean representatives, as a linear map. -/
def Vm (x : X.target.M) : EuclideanSpace ℝ (Fin B.N) →L[ℝ] X.target.E :=
  ((coordA X).symm : Eu X →L[ℝ] X.target.E).comp (linv (Phi B x))

theorem Vm_apply (x : X.target.M) (w : EuclideanSpace ℝ (Fin B.N)) : Vm B x w = vec B x w := rfl

theorem J_Vm {d : ℕ} {s : ℝ} {x : X.target.M}
    {W : Cd d →L[ℝ] EuclideanSpace ℝ (Fin B.N)} (h : Lin (J0 d) (Pr B x) (Kr B s x) W)
    (v : Cd d) : (show X.target.E from (X.path.J s).endo x (Vm B x (W v))) =
      Vm B x (W (J0 d v)) := by
  have h1 : Jc s x (linv (Phi B x) (W v)) = linv (Phi B x) (W (J0 d v)) := by
    have h2 := congrArg (linv (Phi B x)) (h.cplx v)
    rw [show Kr B s x (W v) = Phi B x (Jc s x (linv (Phi B x) (W v))) from rfl, linv_Phi] at h2
    exact h2
  have h3 := congrArg (coordA X).symm h1
  rw [Jc_apply, ContinuousLinearEquiv.symm_apply_apply] at h3
  exact h3

theorem Vm_inj {d : ℕ} {s : ℝ} {x : X.target.M}
    {W : Cd d →L[ℝ] EuclideanSpace ℝ (Fin B.N)} (h : Lin (J0 d) (Pr B x) (Kr B s x) W) :
    Function.Injective (fun v => Vm B x (W v)) := by
  intro a b hab
  apply h.inj
  have h1 : linv (Phi B x) (W a) = linv (Phi B x) (W b) := (coordA X).symm.injective hab
  rw [← h.proj a, ← h.proj b]
  exact congrArg (Phi B x) h1

theorem omega_chart {a x : X.target.M} (hx : x ∈ (extChartAt X.target.I a).source)
    (v w : X.target.E) :
    formCLM X.target.σ a (extChartAt X.target.I a x) (toC X a x v) (toC X a x w) =
      X.target.σ.omega x v w := by
  rw [formCLM_eq X.target.σ a ((extChartAt X.target.I a).map_source hx)]
  have key : ∀ p : X.target.M, p = x → ∀ v' w' : X.target.E,
      X.target.σ.omega p v' w' = X.target.σ.omega x v' w' := by
    rintro p rfl v' w'
    rfl
  refine (key _ ((extChartAt X.target.I a).left_inv hx) _ _).trans ?_
  show X.target.σ.omega x (fromC X a (extChartAt X.target.I a x) (toC X a x v))
    (fromC X a (extChartAt X.target.I a x) (toC X a x w)) = _
  rw [fromC_toC hx, fromC_toC hx]

set_option maxHeartbeats 1600000 in
/-- A smooth periodic complex linear frame along the cylinder, constant near the ends. -/
theorem exists_cylLin (B : Emb X) (hu : ContMDiff 𝓘(ℝ, PlaneCoord) X.target.I ∞ X.liftMap)
    (R : ℝ) (hR : ∀ y : PlaneCoord, R ≤ |y 1| →
      X.liftMap y = if 0 ≤ y 1 then X.p.loop (y 0 : FloerTime) else X.q.loop (y 0 : FloerTime)) :
    ∃ (d : ℕ) (T : ℝ) (W : PlaneCoord → Cd d →L[ℝ] EuclideanSpace ℝ (Fin B.N)),
      0 < T ∧ R ≤ T ∧ (∀ s, T ≤ s → X.path.J s = X.path.plus) ∧
      (∀ s, s ≤ -T → X.path.J s = X.path.minus) ∧ ContDiff ℝ ∞ W ∧
      (∀ y, Lin (J0 d) (Pr B (X.liftMap y)) (Kr B (y 1) (X.liftMap y)) (W y)) ∧
      (∀ y, W (y + planeDir 0) = W y) ∧
      (∀ (y : PlaneCoord) (s : ℝ), T ≤ y 1 → T ≤ s →
        X.liftMap y = X.liftMap (pt (y 0) s) ∧ W y = W (pt (y 0) s)) ∧
      (∀ (y : PlaneCoord) (s : ℝ), y 1 ≤ -T → s ≤ -T →
        X.liftMap y = X.liftMap (pt (y 0) s) ∧ W y = W (pt (y 0) s)) ∧
      Module.finrank ℝ (Cd d) = Module.finrank ℝ X.target.E := by
  obtain ⟨T, hT0, hRT, hjp, hjm⟩ : ∃ T : ℝ, 0 < T ∧ R ≤ T ∧
      (∀ s, T ≤ s → X.path.J s = X.path.plus) ∧ ∀ s, s ≤ -T → X.path.J s = X.path.minus := by
    obtain ⟨S1, hS1⟩ := eventually_atBot.1 X.path.atMinus
    obtain ⟨S2, hS2⟩ := eventually_atTop.1 X.path.atPlus
    have h0 := le_max_right (max R (max (-S1) S2)) 0
    have h1 := le_max_left (max R (max (-S1) S2)) 0
    have h2 := le_max_left R (max (-S1) S2)
    have h3 := le_max_right R (max (-S1) S2)
    have h4 := le_max_left (-S1) S2
    have h5 := le_max_right (-S1) S2
    refine ⟨max (max R (max (-S1) S2)) 0 + 1, by linarith, by linarith, fun s hs => ?_,
      fun s hs => ?_⟩
    · exact (hS2 s (by linarith)).2
    · exact (hS1 s (by linarith)).2
  -- the asymptotic loop at the negative end
  set γ : ℝ → X.target.M := fun t => X.q.loop (t : FloerTime) with hγd
  have hγ : ContMDiff 𝓘(ℝ, ℝ) X.target.I ∞ γ := X.q.smooth
  have hγper : ∀ t, γ (t + 1) = γ t := fun t => by
    have e : ((t + (1 : ℝ) : ℝ) : FloerTime) = (t : FloerTime) := by
      rw [AddCircle.coe_add, AddCircle.coe_period (p := (1 : ℝ)), add_zero]
    simp only [hγd, e]
  have hbot : ∀ t θ, θ ≤ -T → X.liftMap (pt t θ) = γ t := by
    intro t θ hθ
    have h1 : R ≤ |pt t θ 1| := by
      rw [pt_one, abs_of_nonpos (by linarith)]
      linarith
    rw [hR _ h1, pt_one, if_neg (by linarith), pt_zero]
  have htop : ∀ t θ, T ≤ θ → X.liftMap (pt t θ) = X.p.loop (t : FloerTime) := by
    intro t θ hθ
    have h1 : R ≤ |pt t θ 1| := by
      rw [pt_one, abs_of_nonneg (by linarith)]
      linarith
    rw [hR _ h1, pt_one, if_pos (by linarith), pt_zero]
  obtain ⟨d, Bx, hBx⟩ := exists_cbasis (Jc (-T) (γ 0)) (Jc_Jc (-T) (γ 0))
  obtain ⟨Wq, hWqs, hWqper, hWqlin⟩ := exists_loopFrame B γ hγ hγper (-T) Bx hBx
  obtain ⟨c, hcs, hcid, hcp, hcm, hcb, hchi, hclo⟩ := exists_cut T hT0
  -- transport along the cylinder
  obtain ⟨Pg, hPgd⟩ : ∃ Pg : ℝ × ℝ →
      EuclideanSpace ℝ (Fin B.N) →L[ℝ] EuclideanSpace ℝ (Fin B.N),
      Pg = fun p => Pr B (X.liftMap (pt p.1 p.2)) := ⟨_, rfl⟩
  obtain ⟨Kg, hKgd⟩ : ∃ Kg : ℝ × ℝ →
      EuclideanSpace ℝ (Fin B.N) →L[ℝ] EuclideanSpace ℝ (Fin B.N),
      Kg = fun p => Kr B p.2 (X.liftMap (pt p.1 p.2)) := ⟨_, rfl⟩
  have hYg : ContMDiff 𝓘(ℝ, ℝ × ℝ) X.target.I ∞ (fun p : ℝ × ℝ => X.liftMap (pt p.1 p.2)) :=
    hu.comp (contDiff_pt contDiff_fst contDiff_snd).contMDiff
  have hPgs : Continuous Pg := by
    rw [hPgd]
    exact (contDiff_Pr B hYg).continuous
  have hKgs : Continuous Kg := by
    rw [hKgd]
    exact (contDiff_Kr B hYg contDiff_snd).continuous
  have hper : ∀ t θ, X.liftMap (pt (t + 1) θ) = X.liftMap (pt t θ) := fun t θ => by
    rw [pt_add_one, lift_add_period]
  obtain ⟨M, hM0, hM⟩ := exists_small Pg Kg hPgs hKgs
    (fun t θ => by simp only [hPgd, hper]) (fun t θ => by simp only [hKgd, hper])
    (-(T + 1)) (T + 1) (2 * T + 2)
  have hMr : (0 : ℝ) < M := by exact_mod_cast hM0
  obtain ⟨θ, hθd⟩ : ∃ θ : ℕ → PlaneCoord → ℝ,
      θ = fun (m : ℕ) (y : PlaneCoord) => -T + (m : ℝ) / M * (c (y 1) + T) := ⟨_, rfl⟩
  obtain ⟨W, hWd⟩ : ∃ W : PlaneCoord → Cd d →L[ℝ] EuclideanSpace ℝ (Fin B.N),
      W = fun y : PlaneCoord => tr (J0 d) (fun m (y : PlaneCoord) => Pg (y 0, θ m y))
        (fun m (y : PlaneCoord) => Kg (y 0, θ m y)) (fun y : PlaneCoord => Wq (y 0)) M y :=
    ⟨_, rfl⟩
  have hθmem : ∀ m ≤ M, ∀ y, θ m y ∈ Icc (-(T + 1)) (T + 1) := by
    intro m hm y
    set l : ℝ := (m : ℝ) / M with hl
    have hl0 : 0 ≤ l := by positivity
    have hl1 : l ≤ 1 := by
      rw [hl, div_le_one hMr]
      exact_mod_cast hm
    have h := abs_le.1 (hcb (y 1))
    have e : θ m y = (1 - l) * (-T) + l * c (y 1) := by
      simp only [hθd, hl]
      ring
    rw [e]
    have m1 := mul_le_mul_of_nonneg_left h.1 hl0
    have m2 := mul_le_mul_of_nonneg_left h.2 hl0
    have m3 := mul_le_mul_of_nonneg_right hl1 hT0.le
    constructor
    · linarith
    · linarith
  have h0lin : ∀ y : PlaneCoord, Lin (J0 d) (Pg (y 0, θ 0 y)) (Kg (y 0, θ 0 y))
      (Wq (y 0)) := by
    intro y
    have e : θ 0 y = -T := by simp [hθd]
    simp only [hPgd, hKgd, e, hbot _ _ le_rfl]
    exact hWqlin _
  have hgeo : ∀ m y, Geo (Pg (y 0, θ m y)) (Kg (y 0, θ m y)) := by
    intro m y
    simp only [hPgd, hKgd]
    exact geo B (θ m y) (X.liftMap (pt (y 0) (θ m y)))
  have hWlin0 : ∀ y, Lin (J0 d) (Pg (y 0, c (y 1))) (Kg (y 0, c (y 1))) (W y) := by
    intro y
    have h := tr_lin (J0_J0 d) (P := fun (m : ℕ) (y : PlaneCoord) => Pg (y 0, θ m y))
      (K := fun (m : ℕ) (y : PlaneCoord) => Kg (y 0, θ m y)) (W0 := fun y : PlaneCoord => Wq (y 0)) M
      hgeo h0lin (fun m hm y => by
        have hd : |θ (m + 1) y - θ m y| ≤ (2 * T + 2) / M := by
          have e : θ (m + 1) y - θ m y = (c (y 1) + T) / M := by
            simp only [hθd]
            push_cast
            ring
          rw [e, abs_div, abs_of_nonneg hMr.le]
          refine div_le_div_of_nonneg_right ?_ hMr.le
          have h := abs_le.1 (hcb (y 1))
          rw [abs_le]
          exact ⟨by linarith [h.1], by linarith [h.2]⟩
        exact hM (y 0) _ (hθmem m hm.le y) _ (hθmem (m + 1) hm y) hd) M le_rfl y
    have e : θ M y = c (y 1) := by
      simp only [hθd, div_self hMr.ne']
      ring
    simp only [e] at h
    rw [show W y = tr (J0 d) (fun (m : ℕ) (y : PlaneCoord) => Pg (y 0, θ m y)) (fun (m : ℕ) (y : PlaneCoord) => Kg (y 0, θ m y))
      (fun y : PlaneCoord => Wq (y 0)) M y from congrFun hWd y]
    exact h
  have hpoint : ∀ y : PlaneCoord, X.liftMap (pt (y 0) (c (y 1))) = X.liftMap y ∧
      X.path.J (c (y 1)) = X.path.J (y 1) := by
    intro y
    by_cases h : |y 1| ≤ T
    · rw [hcid _ h, pt_eta]
      exact ⟨rfl, rfl⟩
    · rcases le_or_lt 0 (y 1) with hs | hs
      · rw [abs_of_nonneg hs, not_le] at h
        have h1 := hcp _ h.le
        refine ⟨?_, by rw [hjp _ h1, hjp _ h.le]⟩
        have e := htop (y 0) (y 1) h.le
        rw [pt_eta] at e
        rw [htop _ _ h1, e]
      · rw [abs_of_neg hs, not_le] at h
        have h' : y 1 ≤ -T := by linarith
        have h1 := hcm _ h'
        refine ⟨?_, by rw [hjm _ h1, hjm _ h']⟩
        have e := hbot (y 0) (y 1) h'
        rw [pt_eta] at e
        rw [hbot _ _ h1, e]
  have hWlin : ∀ y, Lin (J0 d) (Pr B (X.liftMap y)) (Kr B (y 1) (X.liftMap y)) (W y) := by
    intro y
    have h := hWlin0 y
    have e1 : Pg (y 0, c (y 1)) = Pr B (X.liftMap y) := by
      simp only [hPgd, (hpoint y).1]
    have e2 : Kg (y 0, c (y 1)) = Kr B (y 1) (X.liftMap y) := by
      simp only [hKgd, (hpoint y).1]
      refine ContinuousLinearMap.ext fun w => ?_
      show Phi B _ (Jc (c (y 1)) _ _) = Phi B _ (Jc (y 1) _ _)
      rw [Jc_apply, Jc_apply, (hpoint y).2]
    rwa [e1, e2] at h
  have hWs : ContDiff ℝ ∞ W := by
    rw [hWd]
    have hθs : ∀ m, ContDiff ℝ ∞ (θ m) := fun m => by
      have e : θ m = fun y : PlaneCoord => -T + (m : ℝ) / M * (c (y 1) + T) := by
        rw [hθd]
      rw [e]
      exact contDiff_const.add (contDiff_const.mul
        ((hcs.comp (contDiff_coord 1)).add contDiff_const))
    have hY : ∀ m, ContMDiff 𝓘(ℝ, PlaneCoord) X.target.I ∞
        (fun y => X.liftMap (pt (y 0) (θ m y))) := fun m =>
      hu.comp (contDiff_pt (contDiff_coord 0) (hθs m)).contMDiff
    refine contDiff_tr (fun m => ?_) (fun m => ?_) (hWqs.comp (contDiff_coord 0)) M
    · simp only [hPgd]
      exact contDiff_Pr B (hY m)
    · simp only [hKgd]
      exact contDiff_Kr B (hY m) (hθs m)
  have hcongr : ∀ y y' : PlaneCoord, (∀ m, θ m y = θ m y') →
      Wq (y 0) = Wq (y' 0) →
      (∀ z, X.liftMap (pt (y 0) z) = X.liftMap (pt (y' 0) z)) → W y = W y' := by
    intro y y' h1 h2 h3
    have hPK : ∀ m ≤ M, Pg (y 0, θ m y) = Pg (y' 0, θ m y') ∧
        Kg (y 0, θ m y) = Kg (y' 0, θ m y') := by
      intro m _
      simp only [hPgd, hKgd, h1, h3, and_self]
    have h := tr_congr (J := J0 d) (P := fun (m : ℕ) (y : PlaneCoord) => Pg (y 0, θ m y))
      (K := fun (m : ℕ) (y : PlaneCoord) => Kg (y 0, θ m y)) (W0 := fun y : PlaneCoord => Wq (y 0))
      (P' := fun (m : ℕ) (y : PlaneCoord) => Pg (y 0, θ m y)) (K' := fun (m : ℕ) (y : PlaneCoord) => Kg (y 0, θ m y))
      (W0' := fun y : PlaneCoord => Wq (y 0)) (y := y) (y' := y') h2 M hPK M le_rfl
    rw [show W y = tr (J0 d) (fun (m : ℕ) (y : PlaneCoord) => Pg (y 0, θ m y)) (fun (m : ℕ) (y : PlaneCoord) => Kg (y 0, θ m y))
      (fun y : PlaneCoord => Wq (y 0)) M y from congrFun hWd y,
      show W y' = tr (J0 d) (fun (m : ℕ) (y : PlaneCoord) => Pg (y 0, θ m y)) (fun (m : ℕ) (y : PlaneCoord) => Kg (y 0, θ m y))
      (fun y : PlaneCoord => Wq (y 0)) M y' from congrFun hWd y']
    exact h
  have hWper : ∀ y, W (y + planeDir 0) = W y := by
    intro y
    have h0 : (y + planeDir 0) 0 = y 0 + 1 := by simp [planeDir]
    have h1 : (y + planeDir 0) 1 = y 1 := by simp [planeDir]
    refine hcongr _ _ (fun m => by simp only [hθd, h1])
      (by rw [h0, hWqper]) (fun z => by rw [h0, hper])
  have hWtail : ∀ (y : PlaneCoord) (s : ℝ), c (y 1) = c s → W y = W (pt (y 0) s) := by
    intro y s h
    refine hcongr _ _ (fun m => by simp only [hθd, pt_one, h])
      (by rw [pt_zero]) (fun z => by rw [pt_zero])
  have hdim : Module.finrank ℝ (Cd d) = Module.finrank ℝ X.target.E :=
    Bx.toLinearEquiv.finrank_eq.trans (coordA X).toLinearEquiv.finrank_eq.symm
  refine ⟨d, T + 1, W, by linarith, by linarith, fun s hs => hjp s (by linarith),
    fun s hs => hjm s (by linarith), hWs, hWlin, hWper, fun y s hy hs => ?_,
    fun y s hy hs => ?_, hdim⟩
  · have h1 := htop (y 0) (y 1) (by linarith)
    rw [pt_eta] at h1
    have h2 := htop (y 0) s (by linarith)
    refine ⟨h1.trans h2.symm, ?_⟩
    rw [hWtail y (T + 1) (hchi _ hy), hWtail (pt (y 0) s) (T + 1)
      (by rw [pt_one]; exact hchi _ hs), pt_zero]
  · have h1 := hbot (y 0) (y 1) (by linarith)
    rw [pt_eta] at h1
    have h2 := hbot (y 0) s (by linarith)
    refine ⟨h1.trans h2.symm, ?_⟩
    rw [hWtail y (-(T + 1)) (hclo _ hy), hWtail (pt (y 0) s) (-(T + 1))
      (by rw [pt_one]; exact hclo _ hs), pt_zero]

set_option maxHeartbeats 1600000 in
/-- The global unitary frame. -/
theorem exists_cylFrame (hu : ContMDiff 𝓘(ℝ, PlaneCoord) X.target.I ∞ X.liftMap) (R : ℝ)
    (hR : ∀ y : PlaneCoord, R ≤ |y 1| →
      X.liftMap y = if 0 ≤ y 1 then X.p.loop (y 0 : FloerTime) else X.q.loop (y 0 : FloerTime)) :
    Nonempty (CylFrame X R) := by
  obtain ⟨B⟩ := exists_emb X
  obtain ⟨d, T, W, hT0, hRT, hjp, hjm, hWs, hWlin, hWper, hpos, hneg', hdim⟩ :=
    exists_cylLin B hu R hR
  -- the hermitian metric in the frame
  set Fm : PlaneCoord → Cd d →L[ℝ] X.target.E := fun y =>
    (Vm B (X.liftMap y)).comp (W y) with hFmd
  have hJF : ∀ y v, (show X.target.E from (X.path.J (y 1)).endo (X.liftMap y) (Fm y v)) =
      Fm y (J0 d v) := fun y v => J_Vm B (hWlin y) v
  have hFinj : ∀ y, Function.Injective (Fm y) := fun y => Vm_inj B (hWlin y)
  set Bf : PlaneCoord → Cd d →L[ℝ] Cd d →L[ℝ] ℝ := fun y =>
    LinearMap.toContinuousLinearMap
      ((LinearMap.toContinuousLinearMap : (Cd d →ₗ[ℝ] ℝ) ≃ₗ[ℝ] (Cd d →L[ℝ] ℝ)).toLinearMap ∘ₗ
        LinearMap.compl₁₂ (X.target.σ.omega (X.liftMap y)) (Fm y).toLinearMap
          ((Fm y).comp (J0 d)).toLinearMap) with hBfd
  have hBf : ∀ y v w, Bf y v w = X.target.σ.omega (X.liftMap y) (Fm y v) (Fm y (J0 d w)) :=
    fun _ _ _ => rfl
  have hcomp : ∀ y (v w : Cd d),
      X.target.σ.omega (X.liftMap y) (Fm y (J0 d v)) (Fm y (J0 d w)) =
        X.target.σ.omega (X.liftMap y) (Fm y v) (Fm y w) := by
    intro y v w
    rw [← hJF y v, ← hJF y w]
    exact (X.path.compatible (y 1)).2 _ _ _
  have hneg : ∀ y (v : Cd d), Fm y (J0 d (J0 d v)) = -Fm y v := fun y v => by
    rw [J0_J0, map_neg]
  have hBsym : ∀ y v w, Bf y v w = Bf y w v := by
    intro y v w
    rw [hBf, hBf, ← hcomp y v (J0 d w), hneg, map_neg]
    exact (X.target.σ.skew _ _ _).symm ▸ by
      rw [neg_neg]
  have hBpos : ∀ y v, v ≠ 0 → 0 < Bf y v v := by
    intro y v hv
    rw [hBf, ← hJF]
    refine (X.path.compatible (y 1)).1 _ _ fun h => hv ?_
    exact hFinj y (by rw [map_zero]; exact h)
  have hBinv : ∀ y v w, Bf y (J0 d v) (J0 d w) = Bf y v w := by
    intro y v w
    rw [hBf, hBf]
    exact hcomp y v (J0 d w)
  have hBs : ContDiff ℝ ∞ Bf := by
    refine contDiff_iff_contDiffAt.2 fun y => ?_
    set a := X.liftMap y with ha
    have hy : X.liftMap y ∈ (extChartAt X.target.I a).source := mem_extChartAt_source _
    set L : PlaneCoord → Cd d →L[ℝ] X.target.E := fun w =>
      (((coordA X).symm : Eu X →L[ℝ] X.target.E).comp
        (linv (Gc B a (extChartAt X.target.I a (X.liftMap w))))).comp (W w) with hLd
    have hLs : ContDiffAt ℝ ∞ L y :=
      (contDiffAt_const.clm_comp (contDiffAt_linv_Gc B hu hy)).clm_comp hWs.contDiffAt
    set Om : PlaneCoord → X.target.E →L[ℝ] X.target.E →L[ℝ] ℝ := fun w =>
      formCLM X.target.σ a (extChartAt X.target.I a (X.liftMap w)) with hOmd
    have hOms : ContDiffAt ℝ ∞ Om y := by
      have h := (contDiffOn_formCLM X.target.σ a).contDiffAt ((isOpen_extChartAt_target a).mem_nhds
        ((extChartAt X.target.I a).map_source hy))
      exact h.comp (f := fun w => extChartAt X.target.I a (X.liftMap w)) y (contDiffAt_chart hu hy)
    have hbl : ∀ (A C : Type) [NormedAddCommGroup A] [NormedSpace ℝ A] [NormedAddCommGroup C]
        [NormedSpace ℝ C],
        IsBoundedLinearMap ℝ (fun S : A →L[ℝ] C →L[ℝ] ℝ => S.flip) := by
      intro A C _ _ _ _
      refine { map_add := ?_, map_smul := ?_, bound := ?_ }
      · intro S S'
        exact ContinuousLinearMap.ext fun _ => ContinuousLinearMap.ext fun _ => rfl
      · intro r S
        exact ContinuousLinearMap.ext fun _ => ContinuousLinearMap.ext fun _ => rfl
      · refine ⟨1, one_pos, fun S => ?_⟩
        rw [one_mul]
        exact (ContinuousLinearMap.opNorm_flip S).le
    have hflip : ∀ (A C : Type) [NormedAddCommGroup A] [NormedSpace ℝ A] [NormedAddCommGroup C]
        [NormedSpace ℝ C] (G : PlaneCoord → A →L[ℝ] C →L[ℝ] ℝ),
        ContDiffAt ℝ ∞ G y → ContDiffAt ℝ ∞ (fun w => (G w).flip) y := by
      intro A C _ _ _ _ G hG
      have h : ContDiff ℝ ∞ (fun S : A →L[ℝ] C →L[ℝ] ℝ => S.flip) := (hbl A C).contDiff
      exact h.contDiffAt.comp y hG
    have h1 : ContDiffAt ℝ ∞ (fun w => (Om w).comp (L w)) y := hOms.clm_comp hLs
    have h2 := hflip _ _ _ h1
    have h3 : ContDiffAt ℝ ∞ (fun w => ((Om w).comp (L w)).flip.comp ((L w).comp (J0 d))) y :=
      h2.clm_comp (hLs.clm_comp contDiffAt_const)
    refine (hflip _ _ _ h3).congr_of_eventuallyEq ?_
    filter_upwards [eventually_source hu hy] with w hw
    refine ContinuousLinearMap.ext fun v => ContinuousLinearMap.ext fun z => ?_
    show Bf w v z = Om w (L w v) (L w (J0 d z))
    have e : ∀ q, L w q = toC X a (X.liftMap w) (Fm w q) := fun q =>
      (toC_vec B hw (W w q)).symm
    rw [hBf, e, e, hOmd]
    exact (omega_chart hw _ _).symm
  -- Gram-Schmidt
  set ev : Fin 2 × Fin d → Cd d := fun p => EuclideanSpace.single p 1 with hevd
  have hdec : ∀ n < 2 * d, n % 2 < 2 ∧ n / 2 < d := fun n hn =>
    ⟨Nat.mod_lt _ (by norm_num), by omega⟩
  set a : ℕ → Cd d := fun n =>
    if h : n < 2 * d then ev (⟨n % 2, (hdec n h).1⟩, ⟨n / 2, (hdec n h).2⟩) else 0 with had
  have henc : ∀ p : Fin 2 × Fin d, 2 * p.2.val + p.1.val < 2 * d := fun p => by
    have h1 := p.1.isLt
    have h2 := p.2.isLt
    omega
  have haenc : ∀ p : Fin 2 × Fin d, a (2 * p.2.val + p.1.val) = ev p := by
    intro p
    have h1 := p.1.isLt
    simp only [had, dif_pos (henc p)]
    refine congrArg ev (Prod.ext (Fin.ext ?_) (Fin.ext ?_))
    · show (2 * p.2.val + p.1.val) % 2 = p.1.val
      omega
    · show (2 * p.2.val + p.1.val) / 2 = p.2.val
      omega
  have hevli : LinearIndependent ℝ ev := by
    have h := (EuclideanSpace.basisFun (Fin 2 × Fin d) ℝ).toBasis.linearIndependent
    have e : (EuclideanSpace.basisFun (Fin 2 × Fin d) ℝ).toBasis = ev := by
      funext p
      rw [OrthonormalBasis.coe_toBasis, EuclideanSpace.basisFun_apply]
    rwa [e] at h
  have hali : LinearIndependent ℝ (fun i : Fin (2 * d) => a i) := by
    set f : Fin (2 * d) → Fin 2 × Fin d := fun i =>
      (⟨i.val % 2, (hdec _ i.isLt).1⟩, ⟨i.val / 2, (hdec _ i.isLt).2⟩) with hfd
    have hf : Function.Injective f := by
      intro i j h
      have h1 : i.val % 2 = j.val % 2 := congrArg (fun p => p.1.val) h
      have h2 : i.val / 2 = j.val / 2 := congrArg (fun p => p.2.val) h
      exact Fin.ext (by omega)
    have e : (fun i : Fin (2 * d) => a i) = ev ∘ f := by
      funext i
      simp only [had, dif_pos i.isLt, hfd, Function.comp_apply]
    rw [e]
    exact hevli.comp f hf
  have hJev : ∀ k : Fin d, J0 d (ev (0, k)) = ev (1, k) := by
    intro k
    apply (WithLp.equiv 2 (Fin 2 × Fin d → ℝ)).injective
    funext p
    obtain ⟨i, k'⟩ := p
    rw [J0_ofLp]
    have hev : ∀ q r : Fin 2 × Fin d, WithLp.equiv 2 (Fin 2 × Fin d → ℝ) (ev q) r =
        if r = q then 1 else 0 := fun q r => EuclideanSpace.single_apply q 1 r
    fin_cases i
    · show (J0m d).mulVec (WithLp.equiv 2 _ (ev (0, k))) (0, k') =
        WithLp.equiv 2 _ (ev (1, k)) (0, k')
      rw [J0m_mulVec_zero, hev, hev, if_neg (by simp), if_neg (by simp), neg_zero]
    · show (J0m d).mulVec (WithLp.equiv 2 _ (ev (0, k))) (1, k') =
        WithLp.equiv 2 _ (ev (1, k)) (1, k')
      rw [J0m_mulVec_one, hev, hev]
      simp
  have haJ : ∀ k < d, a (2 * k + 1) = J0 d (a (2 * k)) := by
    intro k hk
    have h1 := haenc (1, ⟨k, hk⟩)
    have h0 := haenc (0, ⟨k, hk⟩)
    simp only [Fin.val_one, Fin.val_zero, add_zero] at h1 h0
    rw [h1, h0, hJev]
  set o : ℕ → PlaneCoord → Cd d := fun k y => gsVec (Bf y) a k with hod
  have hortho : ∀ y, ∀ j < 2 * d, ∀ k < 2 * d, Bf y (o j y) (o k y) = if j = k then 1 else 0 := by
    intro y j hj k hk
    rcases le_total j k with h | h
    · exact (gs_ortho (Bf y) (hBsym y) (hBpos y) a (2 * d) hali k hk).1 j h
    · rw [hBsym, (gs_ortho (Bf y) (hBsym y) (hBpos y) a (2 * d) hali j hj).1 k h]
      simp only [eq_comm]
  have hopair : ∀ y, ∀ k < d, o (2 * k + 1) y = J0 d (o (2 * k) y) := fun y =>
    gs_pair (Bf y) (hBsym y) (hBpos y) (J0 d) (J0_J0 d) (hBinv y) a d hali haJ
  have hos : ∀ k < 2 * d, ContDiff ℝ ∞ (o k) := fun k hk =>
    contDiff_gs' Bf hBs hBsym hBpos (fun _ => a) (2 * d) (fun _ _ => contDiff_const)
      (fun _ => hali) k hk
  set G : PlaneCoord → Cd d →L[ℝ] Cd d := fun y =>
    ∑ p : Fin 2 × Fin d,
      (EuclideanSpace.proj (𝕜 := ℝ) p).smulRight (o (2 * p.2.val + p.1.val) y) with hGd
  have hG : ∀ y v, G y v = ∑ p : Fin 2 × Fin d, v p • o (2 * p.2.val + p.1.val) y := by
    intro y v
    simp only [hGd, ContinuousLinearMap.sum_apply]
    rfl
  have hGs : ContDiff ℝ ∞ G := by
    refine ContDiff.sum fun p _ => ?_
    exact (ContinuousLinearMap.smulRightL ℝ (Cd d) (Cd d)
      (EuclideanSpace.proj (𝕜 := ℝ) p)).contDiff.comp (hos _ (henc p))
  have hGB : ∀ y v w, Bf y (G y v) (G y w) = ⟪v, w⟫ := by
    intro y v w
    rw [hG, hG]
    simp only [map_sum, map_smul, ContinuousLinearMap.sum_apply,
      ContinuousLinearMap.smul_apply, smul_eq_mul]
    rw [PiLp.inner_apply]
    refine Finset.sum_congr rfl fun p _ => ?_
    rw [Finset.sum_eq_single p]
    · rw [hortho y _ (henc p) _ (henc p), if_pos rfl]
      simp [mul_comm]
    · intro q _ hq
      rw [hortho y _ (henc q) _ (henc p), if_neg, mul_zero]
      intro h
      apply hq
      have h1 := p.1.isLt
      have h2 := q.1.isLt
      exact Prod.ext (Fin.ext (by omega)) (Fin.ext (by omega))
    · exact fun h => absurd (Finset.mem_univ p) h
  have hGev : ∀ y q, G y (ev q) = o (2 * q.2.val + q.1.val) y := by
    intro y q
    have hev : ∀ r : Fin 2 × Fin d, ev q r = if r = q then 1 else 0 := fun r =>
      EuclideanSpace.single_apply q 1 r
    rw [hG, Finset.sum_eq_single q]
    · rw [hev, if_pos rfl, one_smul]
    · intro r _ hr
      rw [hev, if_neg hr, zero_smul]
    · exact fun h => absurd (Finset.mem_univ q) h
  have hGJ : ∀ y v, G y (J0 d v) = J0 d (G y v) := by
    intro y
    have h : ((G y).comp (J0 d)).toLinearMap = ((J0 d).comp (G y)).toLinearMap := by
      refine (EuclideanSpace.basisFun (Fin 2 × Fin d) ℝ).toBasis.ext fun p => ?_
      have e : (EuclideanSpace.basisFun (Fin 2 × Fin d) ℝ).toBasis p = ev p := by
        rw [OrthonormalBasis.coe_toBasis, EuclideanSpace.basisFun_apply]
      rw [e]
      show G y (J0 d (ev p)) = J0 d (G y (ev p))
      obtain ⟨i, k⟩ := p
      fin_cases i
      · show G y (J0 d (ev (0, k))) = J0 d (G y (ev (0, k)))
        rw [hJev, hGev, hGev]
        simp only [Fin.val_one, Fin.val_zero, add_zero]
        exact hopair y k k.isLt
      · show G y (J0 d (ev (1, k))) = J0 d (G y (ev (1, k)))
        have e1 : J0 d (ev (1, k)) = -ev (0, k) := by rw [← hJev, J0_J0]
        rw [e1, map_neg, hGev, hGev]
        simp only [Fin.val_one, Fin.val_zero, add_zero]
        rw [hopair y k k.isLt, J0_J0]
    exact fun v => LinearMap.congr_fun h v
  have hGinj : ∀ y, Function.Injective (G y) := by
    intro y
    refine (injective_iff_map_eq_zero _).2 fun v hv => ?_
    have h := hGB y v v
    rw [hv, map_zero] at h
    exact inner_self_eq_zero.1 h.symm
  have hinj : ∀ y, Function.Injective ((Fm y).comp (G y)).toLinearMap := fun y =>
    (hFinj y).comp (hGinj y)
  set F : PlaneCoord → Cd d ≃L[ℝ] X.target.E := fun y =>
    (LinearMap.linearEquivOfInjective _ (hinj y) hdim).toContinuousLinearEquiv with hFd
  have hF : ∀ y v, F y v = Fm y (G y v) := fun _ _ => rfl
  have hGper : ∀ y, G (y + planeDir 0) = G y ∧ Fm (y + planeDir 0) = Fm y := by
    intro y
    have hFm : Fm (y + planeDir 0) = Fm y := by
      simp only [hFmd, lift_add_period, hWper]
    have h1 : (y + planeDir 0) 1 = y 1 := by simp [planeDir]
    have hB : Bf (y + planeDir 0) = Bf y := by
      refine ContinuousLinearMap.ext fun v => ContinuousLinearMap.ext fun w => ?_
      rw [hBf, hBf, hFm]
      have key : ∀ p q : X.target.M, p = q → ∀ v' w' : X.target.E,
          X.target.σ.omega p v' w' = X.target.σ.omega q v' w' := by
        rintro p _ rfl v' w'
        rfl
      exact key _ _ (lift_add_period y) _ _
    exact ⟨by simp only [hGd, hod, hB], hFm⟩
  have hGtail : ∀ (y : PlaneCoord) (s : ℝ), X.liftMap y = X.liftMap (pt (y 0) s) →
      W y = W (pt (y 0) s) → G y = G (pt (y 0) s) ∧ Fm y = Fm (pt (y 0) s) := by
    intro y s h1 h3
    have hFm : Fm y = Fm (pt (y 0) s) := by
      have key : ∀ p q : X.target.M, p = q → Vm B p = Vm B q := by
        rintro p _ rfl
        rfl
      simp only [hFmd, h3, key _ _ h1]
    have hB : Bf y = Bf (pt (y 0) s) := by
      refine ContinuousLinearMap.ext fun v => ContinuousLinearMap.ext fun w => ?_
      rw [hBf, hBf, hFm]
      have key : ∀ p q : X.target.M, p = q → ∀ v' w' : X.target.E,
          X.target.σ.omega p v' w' = X.target.σ.omega q v' w' := by
        rintro p _ rfl v' w'
        rfl
      exact key _ _ h1 _ _
    exact ⟨by simp only [hGd, hod, hB], hFm⟩
  refine ⟨{ d := d, T := T, pos := hT0, le := hRT, jplus := hjp, jminus := hjm,
            F := F, smooth := ?_, periodic := ?_, cplx := ?_, unitary := ?_,
            tail_pos := ?_, tail_neg := ?_ }⟩
  · intro a0 v y hy
    have hFs : ContDiffAt ℝ ∞ (fun w =>
        (coordA X).symm (linv (Gc B a0 (extChartAt X.target.I a0 (X.liftMap w)))
          (W w (G w v)))) y :=
      (coordA X).symm.contDiff.contDiffAt.comp y
        ((contDiffAt_linv_Gc B hu hy).clm_apply
          (hWs.contDiffAt.clm_apply (hGs.contDiffAt.clm_apply contDiffAt_const)))
    refine hFs.congr_of_eventuallyEq ?_
    filter_upwards [eventually_source hu hy] with w hw
    exact toC_vec B hw (W w (G w v))
  · intro y v
    rw [hF, hF, (hGper y).1, (hGper y).2]
  · intro y v
    rw [hF, hF, hJF, hGJ]
  · intro y v w
    rw [hF, hF, hGJ, ← hBf, hGB]
  · intro y v hy
    obtain ⟨h1, h3⟩ := hpos y T hy le_rfl
    have h := hGtail y T h1 h3
    rw [hF, hF, h.1, h.2]
  · intro y v hy
    obtain ⟨h1, h3⟩ := hneg' y (-T) hy le_rfl
    have h := hGtail y (-T) h1 h3
    rw [hF, hF, h.1, h.2]

end Cylinder

end ImplicitAtlas.Impl.Full.XP.Completion.FredholmAnalysis.FloerOperatorFredholm.Presentation
