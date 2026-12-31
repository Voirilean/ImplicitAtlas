import ImplicitAtlas.Impl.Full.GW.AtlasRegularity.GeometricFamily.Residual.Diff.Points.ImplicitC2
import ImplicitAtlas.Impl.Full.GW.AtlasRegularity.GeometricFamily.Residual.Diff.Points.CoreFieldReg
import ImplicitAtlas.Impl.Full.GW.AtlasRegularity.GeometricFamily.Residual.Diff.Points.CoreFieldEvalB

/-!
# Uniform `C²` Evaluation of Linear Core Fields

Combines `CoreFieldReg` and `CoreFieldEvalB` to prove `linear_core_eval_c2`.
-/

noncomputable section

open scoped Topology ENNReal
open Set Metric Filter ContinuousLinearMap
open ImplicitAtlas.Full.GW.AtlasFamily
open ImplicitAtlas.Full.EL

namespace ImplicitAtlas.Impl.Full.GW.AtlasRegularity.GeometricFamily.Residual.Diff.Points

section CoreFieldEval

private lemma linear_core_eval_c2_of_B_d1 {E X F : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    {L : X →ₗ[ℝ] (E → F)} {C : ℝ} (hC : 0 ≤ C)
    (B₀ : E → (X →L[ℝ] F))
    (B₁ : E → (E →L[ℝ] (X →L[ℝ] F)))
    (B₂ : E → (E →L[ℝ] E →L[ℝ] (X →L[ℝ] F)))
    (hB₀_apply : ∀ z ∈ ball (0 : E) 1, ∀ ξ : X, B₀ z ξ = L ξ z)
    (hB₀_norm : ∀ z ∈ ball (0 : E) 1, ‖B₀ z‖ ≤ C)
    (hB₁_norm : ∀ z ∈ ball (0 : E) 1, ‖B₁ z‖ ≤ C)
    (hB₂_cont : ContinuousOn B₂ (ball (0 : E) 1))
    (hB₁_has : ∀ z ∈ ball (0 : E) 1, HasFDerivAt B₁ (B₂ z) z)
    (hB₀_has : ∀ z ∈ ball (0 : E) 1, HasFDerivAt B₀ (B₁ z) z) :
    ContDiffOn ℝ 2 (fun q : X × E => L q.1 q.2) (univ ×ˢ ball (0 : E) 1) ∧
    (∀ q ∈ (univ ×ˢ ball (0 : E) 1 : Set (X × E)),
      HasFDerivAt (fun p : X × E => L p.1 p.2)
        ((B₀ q.2).comp (ContinuousLinearMap.fst ℝ X E) +
         (((ContinuousLinearMap.id ℝ (X →L[ℝ] F)).flip q.1).comp
           ((B₁ q.2).comp (ContinuousLinearMap.snd ℝ X E)))) q) ∧
    ∀ (ξ : X) (z : E), z ∈ ball (0 : E) 1 →
      ‖L ξ z‖ ≤ C * ‖ξ‖ ∧
      ‖partialX (fun q : X × E => L q.1 q.2) (ξ, z)‖ ≤ C ∧
      ‖partialY (fun q : X × E => L q.1 q.2) (ξ, z)‖ ≤ C * ‖ξ‖ := by
  have hB₁_c1 : ContDiffOn ℝ 1 B₁ (ball (0 : E) 1) := by
    have h : ContDiffOn ℝ ((0 : ℕ∞) + 1) B₁ (ball (0 : E) 1) := by
      rw [contDiffOn_succ_iff_fderivWithin isOpen_ball.uniqueDiffOn]
      refine ⟨fun z hz => (hB₁_has z hz).differentiableAt.differentiableWithinAt, by simp, ?_⟩
      exact contDiffOn_zero.mpr (hB₂_cont.congr fun z hz => by
        rw [fderivWithin_of_isOpen isOpen_ball hz, (hB₁_has z hz).fderiv])
    simpa using h
  have hB₀_c2 : ContDiffOn ℝ 2 B₀ (ball (0 : E) 1) := by
    have h : ContDiffOn ℝ ((1 : ℕ∞) + 1) B₀ (ball (0 : E) 1) := by
      rw [contDiffOn_succ_iff_fderivWithin isOpen_ball.uniqueDiffOn]
      refine ⟨fun z hz => (hB₀_has z hz).differentiableAt.differentiableWithinAt, by simp, ?_⟩
      exact hB₁_c1.congr fun z hz => by
        rw [fderivWithin_of_isOpen isOpen_ball hz, (hB₀_has z hz).fderiv]
    simpa using h
  have hh_eq : EqOn (fun q : X × E => L q.1 q.2)
      (fun q => (B₀ q.2) q.1) (univ ×ˢ ball (0 : E) 1) :=
    fun q hq => (hB₀_apply q.2 hq.2 q.1).symm
  have hh_c2 : ContDiffOn ℝ 2 (fun q : X × E => L q.1 q.2) (univ ×ˢ ball (0 : E) 1) := by
    have hbil : ContDiff ℝ 2 (fun p : (X →L[ℝ] F) × X => p.1 p.2) :=
      isBoundedBilinearMap_apply.contDiff.of_le le_top
    have hcomp : ContDiffOn ℝ 2 (fun q : X × E => (B₀ q.2, q.1)) (univ ×ˢ ball (0 : E) 1) :=
      (hB₀_c2.comp contDiffOn_snd (fun _ hq => hq.2)).prod contDiffOn_fst
    exact (hbil.comp_contDiffOn hcomp).congr hh_eq
  have hU_open : IsOpen (univ ×ˢ ball (0 : E) 1 : Set (X × E)) := isOpen_univ.prod isOpen_ball
  have hh_has : ∀ q ∈ (univ ×ˢ ball (0 : E) 1 : Set (X × E)),
      HasFDerivAt (fun p : X × E => L p.1 p.2)
        ((B₀ q.2).comp (ContinuousLinearMap.fst ℝ X E) +
         (((ContinuousLinearMap.id ℝ (X →L[ℝ] F)).flip q.1).comp
           ((B₁ q.2).comp (ContinuousLinearMap.snd ℝ X E)))) q := by
    intro q hq
    have hbil := isBoundedBilinearMap_apply (𝕜 := ℝ) (E := X) (F := F) |>.hasFDerivAt (B₀ q.2, q.1)
    have hpair : HasFDerivAt (fun p : X × E => (B₀ p.2, p.1))
        (((B₁ q.2).comp (ContinuousLinearMap.snd ℝ X E)).prod
          (ContinuousLinearMap.fst ℝ X E)) q :=
      ((hB₀_has q.2 hq.2).comp q hasFDerivAt_snd).prod hasFDerivAt_fst
    have hcomp := hbil.comp q hpair
    have hfeq : (fun p : X × E => L p.1 p.2) =ᶠ[𝓝 q] fun p => (B₀ p.2) p.1 := by
      filter_upwards [hU_open.mem_nhds hq] with p hp
      exact hh_eq hp
    have hdeq : ((isBoundedBilinearMap_apply (𝕜 := ℝ) (E := X) (F := F)).deriv (B₀ q.2, q.1)).comp
        (((B₁ q.2).comp (ContinuousLinearMap.snd ℝ X E)).prod
          (ContinuousLinearMap.fst ℝ X E)) =
        (B₀ q.2).comp (ContinuousLinearMap.fst ℝ X E) +
        (((ContinuousLinearMap.id ℝ (X →L[ℝ] F)).flip q.1).comp
          ((B₁ q.2).comp (ContinuousLinearMap.snd ℝ X E))) := by
      apply ContinuousLinearMap.ext
      rintro ⟨dξ, dz⟩
      simp [IsBoundedBilinearMap.deriv_apply]
    rw [hdeq] at hcomp
    exact hcomp.congr_of_eventuallyEq hfeq
  refine ⟨hh_c2, hh_has, fun ξ z hz => ?_⟩
  have hq_mem : (ξ, z) ∈ (univ ×ˢ ball (0 : E) 1 : Set (X × E)) := ⟨trivial, hz⟩
  have hL0 : ‖L ξ z‖ ≤ C * ‖ξ‖ := by
    rw [← hB₀_apply z hz ξ]
    exact (le_opNorm (B₀ z) ξ).trans (mul_le_mul_of_nonneg_right (hB₀_norm z hz) (norm_nonneg ξ))
  have hpx : partialX (fun q : X × E => L q.1 q.2) (ξ, z) = B₀ z := by
    ext dξ
    simp [partialX, (hh_has (ξ, z) hq_mem).fderiv]
  have hpy : ‖partialY (fun q : X × E => L q.1 q.2) (ξ, z)‖ ≤ C * ‖ξ‖ := by
    refine opNorm_le_bound _ (mul_nonneg hC (norm_nonneg ξ)) fun dz => ?_
    have hev : partialY (fun q : X × E => L q.1 q.2) (ξ, z) dz = B₁ z dz ξ := by
      simp [partialY, (hh_has (ξ, z) hq_mem).fderiv]
    rw [hev]
    calc ‖B₁ z dz ξ‖ ≤ ‖B₁ z dz‖ * ‖ξ‖ := le_opNorm _ ξ
      _ ≤ (‖B₁ z‖ * ‖dz‖) * ‖ξ‖ := by gcongr; exact le_opNorm _ dz
      _ ≤ (C * ‖dz‖) * ‖ξ‖ := by gcongr; exact hB₁_norm z hz
      _ = C * ‖ξ‖ * ‖dz‖ := by ring
  exact ⟨hL0, by rw [hpx]; exact hB₀_norm z hz, hpy⟩

private lemma hasFDerivAt_eventually_bound {E Y : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    {f : E → Y} {f' : E →L[ℝ] Y} {z : E}
    (hf : HasFDerivAt f f' z) {c' : ℝ} (hc' : 0 < c') :
    (∀ᶠ h₂ in 𝓝 (0 : E), ‖f (z + h₂) - f z - f' h₂‖ ≤ c' * ‖h₂‖) ∧
    (∀ᶠ h₂ in 𝓝 (0 : E), ‖f (z + h₂) - f z‖ ≤ c') := by
  refine ⟨(Asymptotics.isLittleO_iff.mp (hasFDerivAt_iff_isLittleO_nhds_zero.mp hf)) hc', ?_⟩
  have ht := Metric.tendsto_nhds.mp hf.continuousAt.tendsto c' hc'
  have hadd : Filter.Tendsto (fun h₂ : E => z + h₂) (𝓝 0) (𝓝 z) := by
    have h := (continuous_const.add continuous_id : Continuous (fun h₂ : E => z + h₂)).continuousAt (x := (0 : E))
    simpa using h.tendsto
  filter_upwards [hadd.eventually ht] with h₂ hh₂
  rw [dist_eq_norm] at hh₂
  exact hh₂.le

set_option maxHeartbeats 800000 in
private lemma linear_core_eval_c2_of_B_d2 {E X F : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    {L : X →ₗ[ℝ] (E → F)} {C : ℝ} (hC : 0 ≤ C)
    (B₀ : E → (X →L[ℝ] F))
    (B₁ : E → (E →L[ℝ] (X →L[ℝ] F)))
    (B₂ : E → (E →L[ℝ] E →L[ℝ] (X →L[ℝ] F)))
    (hB₁_norm : ∀ z ∈ ball (0 : E) 1, ‖B₁ z‖ ≤ C)
    (hB₂_norm : ∀ z ∈ ball (0 : E) 1, ∀ v₁ v₂ : E, ∀ ξ : X,
      ‖B₂ z v₁ v₂ ξ‖ ≤ C * ‖ξ‖ * ‖v₁‖ * ‖v₂‖)
    (hB₁_has : ∀ z ∈ ball (0 : E) 1, HasFDerivAt B₁ (B₂ z) z)
    (hB₀_has : ∀ z ∈ ball (0 : E) 1, HasFDerivAt B₀ (B₁ z) z)
    (hh_has : ∀ q ∈ (univ ×ˢ ball (0 : E) 1 : Set (X × E)),
      HasFDerivAt (fun p : X × E => L p.1 p.2)
        ((B₀ q.2).comp (ContinuousLinearMap.fst ℝ X E) +
         (((ContinuousLinearMap.id ℝ (X →L[ℝ] F)).flip q.1).comp
           ((B₁ q.2).comp (ContinuousLinearMap.snd ℝ X E)))) q)
    (ξ : X) (z : E) (hz : z ∈ ball (0 : E) 1) :
    ‖iteratedFDeriv ℝ 2 (fun q : X × E => L q.1 q.2) (ξ, z)‖ ≤
      (2 + ‖ξ‖) * C := by
  rw [norm_iteratedFDeriv_two_eq (fun q : X × E => L q.1 q.2) (ξ, z)]
  have hU_open : IsOpen (univ ×ˢ ball (0 : E) 1 : Set (X × E)) := isOpen_univ.prod isOpen_ball
  let Dh : (X × E) → ((X × E) →L[ℝ] F) := fun q =>
    (B₀ q.2).comp (ContinuousLinearMap.fst ℝ X E) +
    (((ContinuousLinearMap.id ℝ (X →L[ℝ] F)).flip q.1).comp
      ((B₁ q.2).comp (ContinuousLinearMap.snd ℝ X E)))
  have hfeq : fderiv ℝ (fun p : X × E => L p.1 p.2) =ᶠ[𝓝 (ξ, z)] Dh := by
    filter_upwards [hU_open.mem_nhds ⟨trivial, hz⟩] with q hq
    exact (hh_has q hq).fderiv
  rw [hfeq.fderiv_eq]
  have h2C : 0 ≤ (2 + ‖ξ‖) * C := mul_nonneg (by positivity) hC
  let g₂ : (X × E) → (X × E) → F := fun v₁ v₂ =>
    B₁ z v₁.2 v₂.1 + B₂ z v₁.2 v₂.2 ξ + B₁ z v₂.2 v₁.1
  have hg₂_bd : ∀ v₁ v₂ : X × E, ‖g₂ v₁ v₂‖ ≤ (2 + ‖ξ‖) * C * ‖v₁‖ * ‖v₂‖ := fun v₁ v₂ => by
    have hv1x : ‖v₁.1‖ ≤ ‖v₁‖ := norm_fst_le v₁
    have hv1z : ‖v₁.2‖ ≤ ‖v₁‖ := norm_snd_le v₁
    have hv2x : ‖v₂.1‖ ≤ ‖v₂‖ := norm_fst_le v₂
    have hv2z : ‖v₂.2‖ ≤ ‖v₂‖ := norm_snd_le v₂
    have h1 : ‖B₁ z v₁.2 v₂.1‖ ≤ C * ‖v₁‖ * ‖v₂‖ := by
      calc ‖B₁ z v₁.2 v₂.1‖ ≤ ‖B₁ z v₁.2‖ * ‖v₂.1‖ := le_opNorm _ _
        _ ≤ (‖B₁ z‖ * ‖v₁.2‖) * ‖v₂.1‖ := by gcongr; exact le_opNorm _ _
        _ ≤ (C * ‖v₁‖) * ‖v₂‖ := by gcongr; exact hB₁_norm z hz
        _ = C * ‖v₁‖ * ‖v₂‖ := by ring
    have h2 : ‖B₂ z v₁.2 v₂.2 ξ‖ ≤ C * ‖ξ‖ * ‖v₁‖ * ‖v₂‖ := by
      calc ‖B₂ z v₁.2 v₂.2 ξ‖ ≤ C * ‖ξ‖ * ‖v₁.2‖ * ‖v₂.2‖ := hB₂_norm z hz v₁.2 v₂.2 ξ
        _ ≤ C * ‖ξ‖ * ‖v₁‖ * ‖v₂‖ := by gcongr
    have h3 : ‖B₁ z v₂.2 v₁.1‖ ≤ C * ‖v₁‖ * ‖v₂‖ := by
      calc ‖B₁ z v₂.2 v₁.1‖ ≤ ‖B₁ z v₂.2‖ * ‖v₁.1‖ := le_opNorm _ _
        _ ≤ (‖B₁ z‖ * ‖v₂.2‖) * ‖v₁.1‖ := by gcongr; exact le_opNorm _ _
        _ ≤ (C * ‖v₂‖) * ‖v₁‖ := by gcongr; exact hB₁_norm z hz
        _ = C * ‖v₁‖ * ‖v₂‖ := by ring
    calc ‖B₁ z v₁.2 v₂.1 + B₂ z v₁.2 v₂.2 ξ + B₁ z v₂.2 v₁.1‖
        ≤ ‖B₁ z v₁.2 v₂.1‖ + ‖B₂ z v₁.2 v₂.2 ξ‖ + ‖B₁ z v₂.2 v₁.1‖ :=
          (norm_add_le _ _).trans (add_le_add_right (norm_add_le _ _) _)
      _ ≤ C * ‖v₁‖ * ‖v₂‖ + C * ‖ξ‖ * ‖v₁‖ * ‖v₂‖ + C * ‖v₁‖ * ‖v₂‖ := by gcongr
      _ = (2 + ‖ξ‖) * C * ‖v₁‖ * ‖v₂‖ := by ring
  obtain ⟨D₂, hD₂⟩ := linear_core_eval_mkB₂ h2C g₂
    (fun v₁ v₂ w₂ => by simp only [g₂, Prod.fst_add, Prod.snd_add, map_add, add_apply]; abel)
    (fun a v₁ v₂ => by simp only [g₂, Prod.smul_fst, Prod.smul_snd, map_smul, smul_apply, smul_add])
    (fun v₁ w₁ v₂ => by simp only [g₂, Prod.fst_add, Prod.snd_add, map_add, add_apply]; abel)
    (fun a v₁ v₂ => by simp only [g₂, Prod.smul_fst, Prod.smul_snd, map_smul, smul_apply, smul_add])
    hg₂_bd
  have hDh_has : HasFDerivAt Dh D₂ (ξ, z) := by
    rw [hasFDerivAt_iff_isLittleO_nhds_zero, Asymptotics.isLittleO_iff]
    intro c hc
    have hpos : 0 < 3 * (1 + ‖ξ‖) := by positivity
    let c' : ℝ := c / (3 * (1 + ‖ξ‖))
    have hc' : 0 < c' := div_pos hc hpos
    have h0_ev : ∀ᶠ h₂ in 𝓝 (0 : E), ‖B₀ (z + h₂) - B₀ z - B₁ z h₂‖ ≤ c' * ‖h₂‖ :=
      (hasFDerivAt_eventually_bound (hB₀_has z hz) hc').1
    obtain ⟨h1_ev, hcont_ev⟩ :=
      hasFDerivAt_eventually_bound (E := E) (Y := E →L[ℝ] (X →L[ℝ] F)) (hB₁_has z hz) hc'
    have hsnd : Filter.Tendsto (Prod.snd : X × E → E) (𝓝 (0 : X × E)) (𝓝 0) :=
      continuous_snd.continuousAt
    filter_upwards [hsnd.eventually h0_ev, hsnd.eventually h1_ev, hsnd.eventually hcont_ev] with
      h hh0 hh1 hhcont
    refine opNorm_le_bound _ (mul_nonneg hc.le (norm_nonneg h)) fun v => ?_
    have hDh_apply : ∀ q v, Dh q v = B₀ q.2 v.1 + B₁ q.2 v.2 q.1 := fun _ _ => rfl
    have hev : (Dh ((ξ, z) + h) - Dh (ξ, z) - D₂ h) v =
        (B₀ (z + h.2) - B₀ z - B₁ z h.2) v.1 +
        (B₁ (z + h.2) - B₁ z - B₂ z h.2) v.2 ξ +
        (B₁ (z + h.2) - B₁ z) v.2 h.1 := by
      simp only [ContinuousLinearMap.sub_apply, hDh_apply, hD₂, g₂,
        Prod.fst_add, Prod.snd_add, map_add]
      abel
    rw [hev]
    have h1n : ‖(B₀ (z + h.2) - B₀ z - B₁ z h.2) v.1‖ ≤ c' * ‖h‖ * ‖v‖ := by
      have ha : ‖B₀ (z + h.2) - B₀ z - B₁ z h.2‖ ≤ c' * ‖h‖ :=
        hh0.trans (mul_le_mul_of_nonneg_left (norm_snd_le h) hc'.le)
      exact (le_opNorm _ _).trans (mul_le_mul ha (norm_fst_le v) (norm_nonneg _) (by positivity))
    have h2n : ‖(B₁ (z + h.2) - B₁ z - B₂ z h.2) v.2 ξ‖ ≤ c' * ‖ξ‖ * ‖h‖ * ‖v‖ := by
      have ha : ‖B₁ (z + h.2) - B₁ z - B₂ z h.2‖ ≤ c' * ‖h‖ :=
        hh1.trans (mul_le_mul_of_nonneg_left (norm_snd_le h) hc'.le)
      have hb : ‖(B₁ (z + h.2) - B₁ z - B₂ z h.2) v.2‖ ≤ c' * ‖h‖ * ‖v‖ :=
        (le_opNorm _ _).trans (mul_le_mul ha (norm_snd_le v) (norm_nonneg _) (by positivity))
      calc ‖(B₁ (z + h.2) - B₁ z - B₂ z h.2) v.2 ξ‖
          ≤ ‖(B₁ (z + h.2) - B₁ z - B₂ z h.2) v.2‖ * ‖ξ‖ := le_opNorm _ _
        _ ≤ (c' * ‖h‖ * ‖v‖) * ‖ξ‖ := mul_le_mul_of_nonneg_right hb (norm_nonneg _)
        _ = c' * ‖ξ‖ * ‖h‖ * ‖v‖ := by ring
    have h3n : ‖(B₁ (z + h.2) - B₁ z) v.2 h.1‖ ≤ c' * ‖h‖ * ‖v‖ := by
      have hb : ‖(B₁ (z + h.2) - B₁ z) v.2‖ ≤ c' * ‖v‖ :=
        (le_opNorm _ _).trans (mul_le_mul hhcont (norm_snd_le v) (norm_nonneg _) hc'.le)
      calc ‖(B₁ (z + h.2) - B₁ z) v.2 h.1‖
          ≤ ‖(B₁ (z + h.2) - B₁ z) v.2‖ * ‖h.1‖ := le_opNorm _ _
        _ ≤ (c' * ‖v‖) * ‖h‖ := mul_le_mul hb (norm_fst_le h) (norm_nonneg _) (by positivity)
        _ = c' * ‖h‖ * ‖v‖ := by ring
    calc ‖(B₀ (z + h.2) - B₀ z - B₁ z h.2) v.1 +
            (B₁ (z + h.2) - B₁ z - B₂ z h.2) v.2 ξ +
            (B₁ (z + h.2) - B₁ z) v.2 h.1‖
        ≤ ‖(B₀ (z + h.2) - B₀ z - B₁ z h.2) v.1‖ +
          ‖(B₁ (z + h.2) - B₁ z - B₂ z h.2) v.2 ξ‖ +
          ‖(B₁ (z + h.2) - B₁ z) v.2 h.1‖ :=
          (norm_add_le _ _).trans (add_le_add_right (norm_add_le _ _) _)
      _ ≤ c' * ‖h‖ * ‖v‖ + c' * ‖ξ‖ * ‖h‖ * ‖v‖ + c' * ‖h‖ * ‖v‖ :=
          add_le_add (add_le_add h1n h2n) h3n
      _ = c' * (2 + ‖ξ‖) * ‖h‖ * ‖v‖ := by ring
      _ ≤ c' * (3 * (1 + ‖ξ‖)) * ‖h‖ * ‖v‖ := by
          gcongr; linarith [norm_nonneg ξ]
      _ = c * ‖h‖ * ‖v‖ := by
          have : c' * (3 * (1 + ‖ξ‖)) = c := div_mul_cancel₀ c hpos.ne'
          rw [this]
  rw [hDh_has.fderiv]
  refine opNorm_le_bound _ h2C fun v₁ => ?_
  refine opNorm_le_bound _ (mul_nonneg h2C (norm_nonneg v₁)) fun v₂ => ?_
  rw [hD₂ v₁ v₂]
  exact hg₂_bd v₁ v₂

private lemma linear_core_eval_c2_aux {E X F : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    (L : X →ₗ[ℝ] (E → F)) {C : ℝ} (hC : 0 ≤ C)
    (hc3 : ∀ ξ : X, ContDiffOn ℝ 3 (L ξ) (ball (0 : E) 1))
    (hbd : ∀ ξ : X, ∀ z ∈ ball (0 : E) 1, ∀ l : ℕ, l ≤ 3 →
      ‖iteratedFDeriv ℝ l (L ξ) z‖ ≤ C * ‖ξ‖) :
    ContDiffOn ℝ 2 (fun q : X × E => L q.1 q.2) (univ ×ˢ ball (0 : E) 1) ∧
    ∀ (ξ : X) (z : E), z ∈ ball (0 : E) 1 →
      ‖L ξ z‖ ≤ C * ‖ξ‖ ∧
      ‖partialX (fun q : X × E => L q.1 q.2) (ξ, z)‖ ≤ C ∧
      ‖partialY (fun q : X × E => L q.1 q.2) (ξ, z)‖ ≤ C * ‖ξ‖ ∧
      ‖iteratedFDeriv ℝ 2 (fun q : X × E => L q.1 q.2) (ξ, z)‖ ≤
        (2 + ‖ξ‖) * C := by
  have hL0 : ∀ ξ : X, ∀ z ∈ ball (0 : E) 1, ‖L ξ z‖ ≤ C * ‖ξ‖ := fun ξ z hz => by
    have h0 := hbd ξ z hz 0 (by omega); rw [norm_iteratedFDeriv_zero] at h0; exact h0
  have hL1 : ∀ ξ : X, ∀ z ∈ ball (0 : E) 1, ‖fderiv ℝ (L ξ) z‖ ≤ C * ‖ξ‖ := fun ξ z hz => by
    rw [norm_fderiv_eq_norm_iteratedFDeriv_one]; exact hbd ξ z hz 1 (by omega)
  have hL2 : ∀ ξ : X, ∀ z ∈ ball (0 : E) 1, ‖fderiv ℝ (fderiv ℝ (L ξ)) z‖ ≤ C * ‖ξ‖ := fun ξ z hz => by
    rw [← norm_iteratedFDeriv_two_eq]; exact hbd ξ z hz 2 (by omega)
  obtain ⟨hdiff0, hdiff1, hfd1_lip, hfd2_lip⟩ := linear_core_eval_diff_lip L hc3 hbd
  obtain ⟨B₀, hB₀_apply, hB₀_norm⟩ := linear_core_eval_exists_B₀ L hC hL0
  obtain ⟨B₁, hB₁_apply, hB₁_norm⟩ := linear_core_eval_exists_B₁ L hC hdiff0 hL1
  obtain ⟨B₂, hB₂_apply, hB₂_norm⟩ := linear_core_eval_exists_B₂ L hC hdiff0 hdiff1 hL2
  have hB₂_cont := linear_core_eval_B₂_cont hC B₂ hB₂_apply hfd2_lip
  have hB₁_has := linear_core_eval_B₁_has hC B₁ B₂ hB₁_apply hB₂_apply hdiff1 hfd2_lip
  have hB₀_has := linear_core_eval_B₀_has hC B₀ B₁ hB₀_apply hB₁_apply hdiff0 hfd1_lip
  obtain ⟨hh_c2, hh_has, hpart1⟩ := linear_core_eval_c2_of_B_d1 hC B₀ B₁ B₂
    hB₀_apply hB₀_norm hB₁_norm hB₂_cont hB₁_has hB₀_has
  refine ⟨hh_c2, fun ξ z hz => ?_⟩
  obtain ⟨h0, hx, hy⟩ := hpart1 ξ z hz
  exact ⟨h0, hx, hy, linear_core_eval_c2_of_B_d2 hC B₀ B₁ B₂ hB₁_norm hB₂_norm
    hB₁_has hB₀_has hh_has ξ z hz⟩

/-- Given a linear map `L : X →ₗ[ℝ] (PlaneCoord → F)` whose outputs are `C³` on `disk 1` with
uniform `C³` bounds `≤ C * ‖ξ‖`, the joint evaluation map `(ξ, z) ↦ L ξ z` is `C²` on
`univ ×ˢ disk 1` with explicit `C`-dependent bounds on its derivatives. -/
theorem linear_core_eval_c2 {X F : Type*}
    [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    (L : X →ₗ[ℝ] (PlaneCoord → F)) {C : ℝ} (hC : 0 ≤ C)
    (hc3 : ∀ ξ : X, ContDiffOn ℝ 3 (L ξ) (disk 1))
    (hbd : ∀ ξ : X, ∀ z ∈ disk 1, ∀ l : ℕ, l ≤ 3 →
      ‖iteratedFDeriv ℝ l (L ξ) z‖ ≤ C * ‖ξ‖) :
    ContDiffOn ℝ 2 (fun q : X × PlaneCoord => L q.1 q.2) (univ ×ˢ disk 1) ∧
    ∀ (ξ : X) (z : PlaneCoord), z ∈ disk 1 →
      ‖L ξ z‖ ≤ C * ‖ξ‖ ∧
      ‖partialX (fun q : X × PlaneCoord => L q.1 q.2) (ξ, z)‖ ≤ C ∧
      ‖partialY (fun q : X × PlaneCoord => L q.1 q.2) (ξ, z)‖ ≤ C * ‖ξ‖ ∧
      ‖iteratedFDeriv ℝ 2 (fun q : X × PlaneCoord => L q.1 q.2) (ξ, z)‖ ≤
        (2 + ‖ξ‖) * C :=
  linear_core_eval_c2_aux L hC hc3 hbd

end CoreFieldEval

end ImplicitAtlas.Impl.Full.GW.AtlasRegularity.GeometricFamily.Residual.Diff.Points
