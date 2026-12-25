import ImplicitAtlas.Specs.Full.EL.AsymptoticAnalysis
import Mathlib.Analysis.Calculus.MeanValue

/-! Uniform Taylor estimates in the remainder terms of C.11.4 and C.11.9. -/
noncomputable section
set_option synthInstance.maxSize 2048
set_option maxRecDepth 4096
set_option maxHeartbeats 2000000
set_option synthInstance.maxHeartbeats 500000
open MeasureTheory Set Metric
open ImplicitAtlas.Full.AN ImplicitAtlas.Full.EL
open scoped ContDiff Manifold RealInnerProductSpace

namespace ImplicitAtlas.Impl.Full.XP.TerminalAnalysis.RecoveredFredholm.Asymptotic.Decay.EnergyIneq

variable {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V]

/-- Squared orbit L² norm, using precisely the orbit measure of the asymptotic specification. -/
def orbitEnergy (f : ℝ → V) : ℝ :=
  ∫ t : ℝ, ‖f t‖ ^ 2 ∂orbitMeasure

/-- The actual asymptotic linear operator on a smooth orbit. -/
def orbitT (L K : ℝ → V →L[ℝ] V) (f : ℝ → V) (t : ℝ) : V :=
  L t (deriv f t) + K t (f t)

/-- Uniform first- and second-order estimates on the half-ball and one compact orbit period.
The (v)-direction estimates apply to every test vector, without a derivative bound on it. -/
structure RemainderBounds (B : ℝ × V → V →L[ℝ] V) (Q : ℝ × V → V)
    (r₀ c : ℝ) : Prop where
  nonneg : 0 ≤ c
  B_bound : ∀ t ∈ Icc (0 : ℝ) 1, ∀ v : V, ‖v‖ ≤ r₀ / 2 →
    ‖B (t,v)‖ ≤ c * ‖v‖
  Q_bound : ∀ t ∈ Icc (0 : ℝ) 1, ∀ v : V, ‖v‖ ≤ r₀ / 2 →
    ‖Q (t,v)‖ ≤ c * ‖v‖ ^ 2
  DtB_bound : ∀ t ∈ Icc (0 : ℝ) 1, ∀ v : V, ‖v‖ ≤ r₀ / 2 →
    ‖fderiv ℝ B (t,v) (1,0)‖ ≤ c * ‖v‖
  DvB_bound : ∀ t ∈ Icc (0 : ℝ) 1, ∀ v : V, ‖v‖ ≤ r₀ / 2 → ∀ w : V,
    ‖fderiv ℝ B (t,v) (0,w)‖ ≤ c * ‖w‖
  DvQ_bound : ∀ t ∈ Icc (0 : ℝ) 1, ∀ v : V, ‖v‖ ≤ r₀ / 2 → ∀ w : V,
    ‖fderiv ℝ Q (t,v) (0,w)‖ ≤ c * ‖v‖ * ‖w‖

private def tube (r : ℝ) : Set (ℝ × V) := {p | ‖p.2‖ < r}
private def periodBall (r : ℝ) : Set (ℝ × V) := Icc (0 : ℝ) 1 ×ˢ closedBall (0 : V) r

private theorem tube_open (r : ℝ) : IsOpen (tube (V := V) r) :=
  isOpen_lt continuous_snd.norm continuous_const

private theorem periodBall_subset {s r : ℝ} (h : s < r) :
    periodBall (V := V) s ⊆ tube r := by
  intro p hp
  exact lt_of_le_of_lt (by simpa [dist_zero_right] using hp.2) h

private theorem periodBall_convex (r : ℝ) : Convex ℝ (periodBall (V := V) r) :=
  (convex_Icc 0 1).prod (convex_closedBall 0 r)

private theorem periodBall_mem {t : ℝ} {v : V} {r : ℝ}
    (ht : t ∈ Icc (0:ℝ) 1) (hv : ‖v‖ ≤ r) : (t,v) ∈ periodBall r :=
  ⟨ht, by simpa [dist_zero_right] using hv⟩

private theorem periodBall_norm {p : ℝ × V} {r : ℝ}
    (h : p ∈ periodBall r) : ‖p.2‖ ≤ r := by
  simpa [dist_zero_right] using h.2

private theorem periodBall_time {p : ℝ × V} {r : ℝ}
    (h : p ∈ periodBall r) : p.1 ∈ Icc (0:ℝ) 1 := h.1

private theorem norm_vertical (v : V) : ‖((0:ℝ), v)‖ = ‖v‖ := by
  simp [Prod.norm_def, max_eq_right (norm_nonneg v)]

private theorem norm_horizontal : ‖((1:ℝ), (0:V))‖ = 1 := by
  simp [Prod.norm_def]

private theorem norm_vertical_sub (t : ℝ) (v : V) :
    ‖(t,v) - (t,(0:V))‖ = ‖v‖ := by
  simp [Prod.norm_def, max_eq_right (norm_nonneg v)]

section Generic
variable {W : Type} [NormedAddCommGroup W] [NormedSpace ℝ W]

private theorem diff_tube {H : ℝ × V → W} {r : ℝ}
    (hH : ContDiffOn ℝ ∞ H (tube r)) (p : ℝ × V) (hp : p ∈ tube r) :
    DifferentiableAt ℝ H p :=
  (hH.contDiffAt ((tube_open r).mem_nhds hp)).differentiableAt (by simp)

private theorem diff_fderiv_tube {H : ℝ × V → W} {r : ℝ}
    (hH : ContDiffOn ℝ ∞ H (tube r)) :
    ContDiffOn ℝ ∞ (fderiv ℝ H) (tube r) :=
  hH.fderiv_of_isOpen (tube_open r) (by simp)

/-- The horizontal derivative vanishes on the zero section, by its actual chain rule. -/
private theorem horizontal_zero {H : ℝ × V → W} {r : ℝ} (hr : 0 < r)
    (hH : ContDiffOn ℝ ∞ H (tube r)) (h0 : ∀ t : ℝ, H (t,0) = 0) (t : ℝ) :
    fderiv ℝ H (t,0) (1,0) = 0 := by
  have hp : (t,(0:V)) ∈ tube r := by simpa [tube] using hr
  have hD := (diff_tube hH (t,0) hp).hasFDerivAt
  have hpath := (hasFDerivAt_id (𝕜 := ℝ) t).prod
    (hasFDerivAt_const (𝕜 := ℝ) (0 : V) t)
  have hcomp := hD.comp t hpath
  have heq : (fun s : ℝ => H (s, (0:V))) = fun _ => (0:W) := funext h0
  have hl : fderiv ℝ (fun s : ℝ => H (s, (0:V))) t =
      (fderiv ℝ H (t,0)).comp ((ContinuousLinearMap.id ℝ ℝ).prod (0 : ℝ →L[ℝ] V)) := hcomp.fderiv
  rw [heq, fderiv_const] at hl
  have h := congrArg (fun D : ℝ →L[ℝ] W => D 1) hl.symm
  simpa using h

/-- Vanishing of the vertical derivative of the slice implies vanishing of the
full derivative on vectors tangent to the vertical factor. -/
private theorem vertical_zero {H : ℝ × V → W} {r : ℝ} (hr : 0 < r)
    (hH : ContDiffOn ℝ ∞ H (tube r))
    (h0 : ∀ t : ℝ, fderiv ℝ (fun v : V => H (t,v)) 0 = 0)
    (t : ℝ) (w : V) : fderiv ℝ H (t,0) (0,w) = 0 := by
  have hp : (t,(0:V)) ∈ tube r := by simpa [tube] using hr
  have hD := (diff_tube hH (t,0) hp).hasFDerivAt
  have hpath := (hasFDerivAt_const (𝕜 := ℝ) t (0:V)).prod
    (hasFDerivAt_id (𝕜 := ℝ) (0:V))
  have hcomp := hD.comp (0:V) hpath
  have hl : fderiv ℝ (fun v : V => H (t,v)) 0 =
      (fderiv ℝ H (t,0)).comp ((0 : V →L[ℝ] ℝ).prod (ContinuousLinearMap.id ℝ V)) := hcomp.fderiv
  rw [h0] at hl
  have h := congrArg (fun D : V →L[ℝ] W => D w) hl.symm
  simpa using h

private theorem fderiv_zero {H : ℝ × V → W} {r : ℝ} (hr : 0 < r)
    (hH : ContDiffOn ℝ ∞ H (tube r))
    (h0 : ∀ t : ℝ, H (t,0) = 0)
    (hv : ∀ t : ℝ, fderiv ℝ (fun v : V => H (t,v)) 0 = 0)
    (t : ℝ) : fderiv ℝ H (t,0) = 0 := by
  apply ContinuousLinearMap.ext
  intro p
  rcases p with ⟨s,w⟩
  have he : (s,w) = s • ((1:ℝ),(0:V)) + ((0:ℝ),w) := by
    ext <;> simp
  rw [he, map_add, _root_.map_smul, horizontal_zero hr hH h0 t, vertical_zero hr hH hv t w]
  simp

private theorem compact_first_bound [FiniteDimensional ℝ V] {H : ℝ × V → W} {r : ℝ}
    (hr : 0 < r) (hH : ContDiffOn ℝ ∞ H (tube r)) :
    ∃ C : ℝ, 0 ≤ C ∧
      (∀ p ∈ periodBall (V := V) (r/2), ‖fderiv ℝ H p‖ ≤ C) := by
  have hK : IsCompact (periodBall (V := V) (r/2)) :=
    isCompact_Icc.prod (isCompact_closedBall 0 (r/2))
  have hsub : periodBall (V := V) (r/2) ⊆ tube r := periodBall_subset (by linarith)
  have hD := diff_fderiv_tube hH
  obtain ⟨C,hC⟩ := hK.exists_bound_of_continuousOn (f := fderiv ℝ H) (hD.continuousOn.mono hsub)
  exact ⟨max 0 C, le_max_left _ _, fun p hp => (hC p hp).trans (le_max_right _ _)⟩

private theorem diff_estimate {H : ℝ × V → W} {r C : ℝ} (hr : 0 < r)
    (hH : ContDiffOn ℝ ∞ H (tube r))
    (hD : ∀ p ∈ periodBall (V := V) (r/2), ‖fderiv ℝ H p‖ ≤ C)
    (t : ℝ) (ht : t ∈ Icc (0:ℝ) 1) (v : V) (hv : ‖v‖ ≤ r/2) :
    ‖H (t,v) - H (t,0)‖ ≤ C * ‖v‖ := by
  have hsub : periodBall (V := V) (r/2) ⊆ tube r := periodBall_subset (by linarith)
  have hm := (periodBall_convex (V := V) (r/2)).norm_image_sub_le_of_norm_fderiv_le
    (fun p hp => diff_tube hH p (hsub hp)) hD
    (periodBall_mem ht (v := (0:V)) (by simpa using (show 0 ≤ r/2 by linarith)))
    (periodBall_mem ht hv)
  simpa [norm_vertical_sub] using hm

private theorem smooth_diff_bound [FiniteDimensional ℝ V] {H : ℝ × V → W} {r : ℝ}
    (hr : 0 < r) (hH : ContDiffOn ℝ ∞ H (tube r)) :
    ∃ C : ℝ, 0 ≤ C ∧
      ∀ t ∈ Icc (0:ℝ) 1, ∀ v : V, ‖v‖ ≤ r/2 →
        ‖H (t,v) - H (t,0)‖ ≤ C * ‖v‖ := by
  obtain ⟨C,hC,hD⟩ := compact_first_bound hr hH
  exact ⟨C,hC,diff_estimate hr hH hD⟩

end Generic

theorem remainderBounds_exist [FiniteDimensional ℝ V]
    (B : ℝ × V → V →L[ℝ] V) (Q : ℝ × V → V)
    (r₀ : ℝ) (hr₀ : 0 < r₀)
    (hRem : ContDiffOn ℝ ∞ B {p : ℝ × V | ‖p.2‖ < r₀} ∧
      ContDiffOn ℝ ∞ Q {p : ℝ × V | ‖p.2‖ < r₀} ∧
      (∀ t : ℝ, B (t,0) = 0 ∧ Q (t,0) = 0 ∧
        fderiv ℝ (fun v : V => Q (t,v)) 0 = 0)) :
    ∃ c : ℝ, RemainderBounds B Q r₀ c := by
  obtain ⟨hB,hQ,hZ⟩ := hRem
  change ContDiffOn ℝ ∞ B (tube r₀) at hB
  change ContDiffOn ℝ ∞ Q (tube r₀) at hQ
  obtain ⟨CB,hCB,hDB⟩ := compact_first_bound hr₀ hB
  obtain ⟨CDB,hCDB,hDDB⟩ := smooth_diff_bound hr₀ (diff_fderiv_tube hB)
  obtain ⟨CDQ,hCDQ,hDDQ⟩ := smooth_diff_bound hr₀ (diff_fderiv_tube hQ)
  let c := max CB (max CDB CDQ)
  have hc : 0 ≤ c := hCB.trans (le_max_left _ _)
  have hDB' : ∀ p ∈ periodBall (V := V) (r₀/2), ‖fderiv ℝ B p‖ ≤ c :=
    fun p hp => (hDB p hp).trans (le_max_left _ _)
  have hDDB' : ∀ t ∈ Icc (0:ℝ) 1, ∀ v : V, ‖v‖ ≤ r₀/2 →
      ‖fderiv ℝ B (t,v) - fderiv ℝ B (t,0)‖ ≤ c * ‖v‖ :=
    fun t ht v hv => (hDDB t ht v hv).trans
      (mul_le_mul_of_nonneg_right ((le_max_left CDB CDQ).trans (le_max_right _ _)) (norm_nonneg _))
  have hDDQ' : ∀ t ∈ Icc (0:ℝ) 1, ∀ v : V, ‖v‖ ≤ r₀/2 →
      ‖fderiv ℝ Q (t,v) - fderiv ℝ Q (t,0)‖ ≤ c * ‖v‖ :=
    fun t ht v hv => (hDDQ t ht v hv).trans
      (mul_le_mul_of_nonneg_right ((le_max_right CDB CDQ).trans (le_max_right _ _)) (norm_nonneg _))
  have hDQsmall : ∀ t ∈ Icc (0:ℝ) 1, ∀ v : V, ‖v‖ ≤ r₀/2 →
      ‖fderiv ℝ Q (t,v)‖ ≤ c * ‖v‖ := by
    intro t ht v hv
    have h := hDDQ' t ht v hv
    rw [fderiv_zero hr₀ hQ (fun t => (hZ t).2.1) (fun t => (hZ t).2.2) t, sub_zero] at h
    exact h
  refine ⟨c, hc, ?_, ?_, ?_, ?_, ?_⟩
  · intro t ht v hv
    have h := diff_estimate hr₀ hB hDB' t ht v hv
    simpa [(hZ t).1] using h
  · intro t ht v hv
    -- Restrict the mean-value argument to the smaller ball of radius ‖v‖.
    -- All points of that ball retain the same uniform DQ estimate.
    have hsub : periodBall (V := V) ‖v‖ ⊆ tube r₀ :=
      periodBall_subset (by linarith)
    have hbnd : ∀ p ∈ periodBall (V := V) ‖v‖, ‖fderiv ℝ Q p‖ ≤ c * ‖v‖ := by
      intro p hp
      have hpn := periodBall_norm hp
      exact (hDQsmall p.1 (periodBall_time hp) p.2 (hpn.trans hv)).trans
        (mul_le_mul_of_nonneg_left hpn hc)
    have hm := (periodBall_convex (V := V) ‖v‖).norm_image_sub_le_of_norm_fderiv_le
      (fun p hp => diff_tube hQ p (hsub hp)) hbnd
      (periodBall_mem ht (v := (0:V)) (by simpa using norm_nonneg v))
      (periodBall_mem ht (le_refl ‖v‖))
    rw [(hZ t).2.1, sub_zero, norm_vertical_sub] at hm
    calc
      _ ≤ (c * ‖v‖) * ‖v‖ := hm
      _ = _ := by ring
  · intro t ht v hv
    have h := hDDB' t ht v hv
    have hz := horizontal_zero hr₀ hB (fun t => (hZ t).1) t
    have hp := (fderiv ℝ B (t,v) - fderiv ℝ B (t,0)).le_opNorm ((1:ℝ),(0:V))
    rw [ContinuousLinearMap.sub_apply, hz, sub_zero, norm_horizontal, mul_one] at hp
    exact hp.trans h
  · intro t ht v hv w
    have hp := (fderiv ℝ B (t,v)).le_opNorm ((0:ℝ),w)
    rw [norm_vertical] at hp
    exact hp.trans (mul_le_mul_of_nonneg_right (hDB' _ (periodBall_mem ht hv)) (norm_nonneg w))
  · intro t ht v hv w
    have hp := (fderiv ℝ Q (t,v)).le_opNorm ((0:ℝ),w)
    rw [norm_vertical] at hp
    exact hp.trans (mul_le_mul_of_nonneg_right (hDQsmall t ht v hv) (norm_nonneg w))

end ImplicitAtlas.Impl.Full.XP.TerminalAnalysis.RecoveredFredholm.Asymptotic.Decay.EnergyIneq
