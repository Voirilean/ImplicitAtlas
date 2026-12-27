import Mathlib
import ImplicitAtlas.Specs.Full.EL.FloerNormContinuityPieces
import ImplicitAtlas.Impl.Full.XP.TerminalAnalysis.RecoveredFredholm.FloerEndMap.Topology.Diff
import ImplicitAtlas.Impl.Full.XP.TerminalAnalysis.RecoveredFredholm.FloerConnectionSection.Model.Multiplier.Basic

/-! Local continuity of multiplication by `Φ(y₀, f y)` (C.13.2). -/

open private enorm_restrict sobolev_restrict enorm_const_mul sobolev_const_mul from
  ImplicitAtlas.Impl.Full.XP.TerminalAnalysis.RecoveredFredholm.FloerConnectionSection.Model.Multiplier.Basic
open private isSobolev_of_enorm_ne_top from
  ImplicitAtlas.Impl.Full.XP.TerminalAnalysis.RecoveredFredholm.FloerEndMap.Topology.Diff

noncomputable section

set_option autoImplicit false

namespace ImplicitAtlas.Impl.Full.XP.Completion.FredholmAnalysis.FloerLinearization.Continuity.Norms.Mult

open MeasureTheory Set Filter Metric ImplicitAtlas.Full.EL
open ImplicitAtlas.Impl.Full.XP.TerminalAnalysis.RecoveredFredholm
open scoped ContDiff ENNReal Topology

/-- The matrix with entries `w`, as a linear map depending linearly on the entries. -/
def matLin (a l : ℕ) : (Fin (a * l) → ℝ) →ₗ[ℝ] ((Fin a → ℝ) →L[ℝ] (Fin l → ℝ)) where
  toFun w := ContinuousLinearMap.pi fun j =>
    ∑ i, w (finProdFinEquiv (i, j)) • ContinuousLinearMap.proj (R := ℝ) (φ := fun _ => ℝ) i
  map_add' w w' := by
    refine ContinuousLinearMap.ext fun v => funext fun j => ?_
    simp [add_mul, Finset.sum_add_distrib]
  map_smul' c w := by
    refine ContinuousLinearMap.ext fun v => funext fun j => ?_
    simp [mul_assoc, Finset.mul_sum]

theorem matLin_apply (a l : ℕ) (w : Fin (a * l) → ℝ) (v : Fin a → ℝ) (j : Fin l) :
    matLin a l w v j = ∑ i, w (finProdFinEquiv (i, j)) * v i := by
  simp [matLin]

/-- The entries of a linear map. -/
def entries (a l : ℕ) (T : (Fin a → ℝ) →L[ℝ] (Fin l → ℝ)) : Fin (a * l) → ℝ :=
  fun p => T (Pi.single (finProdFinEquiv.symm p).1 1) (finProdFinEquiv.symm p).2

theorem matLin_entries (a l : ℕ) (T : (Fin a → ℝ) →L[ℝ] (Fin l → ℝ)) (v : Fin a → ℝ) :
    matLin a l (entries a l T) v = T v := by
  funext j
  rw [matLin_apply]
  have hv : v = ∑ i, v i • (Pi.single i (1 : ℝ) : Fin a → ℝ) := by
    funext k
    simp [Finset.sum_apply, Pi.single_apply]
  conv_rhs => rw [hv]
  rw [map_sum, Finset.sum_apply]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [_root_.map_smul, Pi.smul_apply, smul_eq_mul, mul_comm]
  simp only [entries, Equiv.symm_apply_apply]

theorem local_continuity : FloerLocalMultiplierContinuity := by
  intro n a l k hk U V hU hV hVU W K hW hK hKW Φ hΦ R hR ε hε
  obtain ⟨d, hd, hsub⟩ := hVU.1.exists_cthickening_subset_open hU hVU.2
  have hd3 : 0 < d / 3 := by linarith
  set U1 : Set PlaneCoord := thickening (2 * d / 3) (closure V) with hU1
  set U2 : Set PlaneCoord := thickening (d / 3) (closure V) with hU2
  have hU1o : IsOpen U1 := isOpen_thickening
  have hU2o : IsOpen U2 := isOpen_thickening
  have hrel : ∀ r : ℝ, IsCompact (closure (thickening r (closure V))) := fun r =>
    hVU.1.cthickening.of_isClosed_subset isClosed_closure
      (closure_thickening_subset_cthickening _ _)
  have hU1U : IsChartRelCompact U1 U :=
    ⟨hrel _, (closure_thickening_subset_cthickening _ _).trans
      ((cthickening_mono (by linarith) _).trans hsub)⟩
  have hU2U1 : IsChartRelCompact U2 U1 :=
    ⟨hrel _, (closure_thickening_subset_cthickening _ _).trans
      (cthickening_subset_thickening' (by linarith) (by linarith) _)⟩
  have hVU2 : IsChartRelCompact V U2 := ⟨hVU.1, self_subset_thickening hd3 _⟩
  have hU1sub : U1 ⊆ U := subset_closure.trans hU1U.2
  have hU2sub : U2 ⊆ U1 := subset_closure.trans hU2U1.2
  have hVsub2 : V ⊆ U2 := subset_closure.trans hVU2.2
  set Ψ : ℝ × (Fin n → ℝ) → Fin (a * l) → ℝ := fun z => entries a l (Φ z) with hΨdef
  have hΨ : ContDiffOn ℝ ∞ Ψ W := by
    refine contDiffOn_pi.2 fun p => ?_
    exact (contDiff_apply ℝ ℝ (finProdFinEquiv.symm p).2).comp_contDiffOn
      (hΦ.clm_apply contDiffOn_const)
  obtain ⟨η0, hη0, C, hC, hcomp⟩ := FloerEndMap.Topo.compositionDiffBound n (a * l) k hk U U1
    hU hU1o hU1U W K hW hK hKW Ψ hΨ R hR
  obtain ⟨Ce, hCe, hemb⟩ := FloerEndMap.Topo.embed (k := k) hU1o hU2o hU2U1 hk
  set K' : Set (ℝ × (Fin (a * l) → ℝ)) :=
    ((fun y : PlaneCoord => y 0) '' closure U2) ×ˢ closedBall (0 : Fin (a * l) → ℝ) Ce with hK'
  have h0 : Continuous (fun y : PlaneCoord => y 0) := by fun_prop
  have hK'c : IsCompact K' :=
    (IsCompact.image (hrel _) h0).prod (isCompact_closedBall _ _)
  let L : (Fin (a * l) → ℝ) →L[ℝ] ((Fin a → ℝ) →L[ℝ] (Fin l → ℝ)) :=
    LinearMap.toContinuousLinearMap (matLin a l)
  set Φ' : ℝ × (Fin (a * l) → ℝ) → (Fin a → ℝ) →L[ℝ] (Fin l → ℝ) := fun z => L z.2 with hΦ'
  have hΦ'c : ContDiffOn ℝ ∞ Φ' univ := (L.contDiff.comp contDiff_snd).contDiffOn
  obtain ⟨C', hC', hmul⟩ := FloerConnectionSection.Model.Multiplier.linearMultiplier (a * l) a l k hk
    U2 V hU2o hV hVU2 univ K' isOpen_univ hK'c (subset_univ _) Φ' hΦ'c ((a * l : ℕ) : ℝ≥0∞)
    (ENNReal.natCast_ne_top _)
  set C1 : ℝ := C.toReal with hC1
  set C2 : ℝ := C'.toReal with hC2
  have hC10 : 0 ≤ C1 := ENNReal.toReal_nonneg
  have hC20 : 0 ≤ C2 := ENNReal.toReal_nonneg
  set t : ℝ := ε / (C2 + 1) with ht
  have ht0 : 0 < t := div_pos hε (by linarith)
  set η : ℝ := min η0 (t / (C1 + 1)) with hη
  have hη0' : 0 < η := lt_min hη0 (div_pos ht0 (by linarith))
  refine ⟨η, hη0', fun f f₁ g hf hf₁ hfK hf₁K hR1 hdiff hg => ?_⟩
  set D : Fin (a * l) → PlaneCoord → ℝ :=
    fun p y => Ψ (y 0, f y) p - Ψ (y 0, f₁ y) p with hD
  have hcomp' := hcomp f₁ f hf₁ hf hf₁K hR1
    (hdiff.trans (ENNReal.ofReal_le_ofReal (min_le_left _ _)))
  have hS : ∑ p, chartSobolevENorm U1 k 2 (D p) ≤ ENNReal.ofReal t := by
    refine hcomp'.trans ?_
    refine (mul_le_mul_left' hdiff C).trans ?_
    rw [← ENNReal.ofReal_toReal hC, ← hC1, ← ENNReal.ofReal_mul hC10]
    refine ENNReal.ofReal_le_ofReal ?_
    calc C1 * η ≤ C1 * (t / (C1 + 1)) := mul_le_mul_of_nonneg_left (min_le_right _ _) hC10
      _ ≤ (C1 + 1) * (t / (C1 + 1)) :=
        mul_le_mul_of_nonneg_right (by linarith) (div_pos ht0 (by linarith)).le
      _ = t := by
        have : C1 + 1 ≠ 0 := by linarith
        field_simp
  have hDp : ∀ p, chartSobolevENorm U1 k 2 (D p) ≤ ENNReal.ofReal t := fun p =>
    (Finset.single_le_sum (f := fun p => chartSobolevENorm U1 k 2 (D p))
      (fun _ _ => zero_le _) (Finset.mem_univ p)).trans hS
  have hDsob : ∀ p, IsChartSobolev U1 k 2 (D p) := fun p =>
    isSobolev_of_enorm_ne_top (ne_top_of_le_ne_top ENNReal.ofReal_ne_top (hDp p))
  have hDc : ∀ p, ContinuousOn (D p) U := by
    intro p
    have hg1 : ∀ u : PlaneCoord → Fin n → ℝ, ContinuousOn u U → (∀ y ∈ U, (y 0, u y) ∈ K) →
        ContinuousOn (fun y => Ψ (y 0, u y) p) U := fun u hu huK =>
      ((continuous_apply p).comp_continuousOn hΨ.continuousOn).comp
        (h0.continuousOn.prod hu) fun y hy => hKW (huK y hy)
    exact (hg1 f hf hfK).sub (hg1 f₁ hf₁ hf₁K)
  set F : PlaneCoord → Fin (a * l) → ℝ := fun y p => t⁻¹ * D p y with hF
  have hFn : ∀ p, chartSobolevENorm U1 k 2 (fun y => F y p) ≤ ENNReal.ofReal 1 := by
    intro p
    show chartSobolevENorm U1 k 2 (fun y => t⁻¹ * D p y) ≤ _
    rw [enorm_const_mul hU1o _ (hDsob p), abs_of_pos (inv_pos.2 ht0)]
    refine (mul_le_mul_left' (hDp p) _).trans_eq ?_
    rw [← ENNReal.ofReal_mul (inv_pos.2 ht0).le, inv_mul_cancel₀ ht0.ne']
  have hFsob : ∀ p, IsChartSobolev U1 k 2 (fun y => F y p) := fun p =>
    sobolev_const_mul _ (hDsob p)
  have hFc : ∀ p, ContinuousOn (fun y => F y p) U1 := fun p =>
    continuousOn_const.mul ((hDc p).mono hU1sub)
  have hFcont : ContinuousOn F U2 := continuousOn_pi.2 fun p => (hFc p).mono hU2sub
  have hFK : ∀ y ∈ U2, (y 0, F y) ∈ K' := by
    intro y hy
    refine ⟨⟨y, subset_closure hy, rfl⟩, ?_⟩
    rw [mem_closedBall_zero_iff, pi_norm_le_iff_of_nonneg hCe.le]
    intro p
    have := hemb _ (hFc p) 1 zero_le_one (hFn p) y hy
    rwa [mul_one] at this
  have hFR : (∑ p, chartSobolevENorm U2 k 2 (fun y => F y p)) ≤ ((a * l : ℕ) : ℝ≥0∞) := by
    refine (Finset.sum_le_sum fun p _ =>
      (enorm_restrict hU1o hU2o hU2sub (hFsob p)).trans (hFn p)).trans_eq ?_
    simp
  have hg2 : ∀ i, IsChartSobolev U2 k 2 (fun y => g y i) := fun i =>
    sobolev_restrict hU2o (hU2sub.trans hU1sub) (hg i)
  obtain ⟨hqs, hqn⟩ := hmul F g hFcont hFK hFR hg2
  have eq : ∀ j, (fun y => (Φ (y 0, f y) - Φ (y 0, f₁ y)) (g y) j) =
      fun y => t * Φ' (y 0, F y) (g y) j := by
    intro j
    funext y
    have e1 : F y = t⁻¹ • (entries a l (Φ (y 0, f y)) - entries a l (Φ (y 0, f₁ y))) := rfl
    have e2 : Φ' (y 0, F y) (g y) = matLin a l (F y) (g y) := rfl
    rw [e2, e1, _root_.map_smul, map_sub, ContinuousLinearMap.smul_apply,
      ContinuousLinearMap.sub_apply, ContinuousLinearMap.sub_apply, matLin_entries,
      matLin_entries, Pi.smul_apply, smul_eq_mul, ← mul_assoc, mul_inv_cancel₀ ht0.ne', one_mul]
  refine ⟨fun j => ?_, ?_⟩
  · rw [eq j]
    exact sobolev_const_mul _ (hqs j)
  · have en : ∀ j, chartSobolevENorm V k 2 (fun y => (Φ (y 0, f y) - Φ (y 0, f₁ y)) (g y) j) =
        ENNReal.ofReal t * chartSobolevENorm V k 2 (fun y => Φ' (y 0, F y) (g y) j) := by
      intro j
      rw [eq j, enorm_const_mul hV _ (hqs j), abs_of_pos ht0]
    simp only [en]
    rw [← Finset.mul_sum]
    have hsum : (∑ i, chartSobolevENorm U2 k 2 (fun y => g y i)) ≤
        ∑ i, chartSobolevENorm U k 2 (fun y => g y i) :=
      Finset.sum_le_sum fun i _ => enorm_restrict hU hU2o (hU2sub.trans hU1sub) (hg i)
    refine (mul_le_mul_left' (hqn.trans (mul_le_mul_left' hsum C')) _).trans ?_
    rw [← mul_assoc]
    refine mul_le_mul_right' ?_ _
    rw [← ENNReal.ofReal_toReal hC', ← hC2, ← ENNReal.ofReal_mul ht0.le]
    refine ENNReal.ofReal_le_ofReal ?_
    calc t * C2 ≤ t * (C2 + 1) := mul_le_mul_of_nonneg_left (by linarith) ht0.le
      _ = ε := by
        have : C2 + 1 ≠ 0 := by linarith
        rw [ht]
        field_simp

end ImplicitAtlas.Impl.Full.XP.Completion.FredholmAnalysis.FloerLinearization.Continuity.Norms.Mult

end
