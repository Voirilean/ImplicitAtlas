import Mathlib
import ImplicitAtlas.Specs.Full.GW.AtlasFamilyCoreCompose
import ImplicitAtlas.Impl.Full.EL.SobolevChartEmbedding.Mollifier
import ImplicitAtlas.Impl.Full.GW.AtlasRegularity.GeometricFamily.Fibres.Insert.WeakJet
import ImplicitAtlas.Impl.Full.GW.AtlasRegularity.Change.Down.Inclusion.PlaneSobolev

/-!
# Weak Product Rule for `C^1` Multipliers, Compact Uniform Continuity, and `Args` Geometry

Supporting lemmas for `XT3_GW_REG_FAMILY_RESIDUAL_DIFF_CORE_COMPOSE_INNER`:
1. `chartWeakDeriv_mul_C1`: product rule `∂_d (a * f) = ∂_d a * f + a * ∂_d f` when `a` is `C^1`
   on an open set `U` and `f` has weak derivative `g`, proved via Friedrichs mollification.
2. `compact_uniform_continuity`: uniform continuity of a continuous map on an open neighborhood
   of a compact subset of a metric space.
3. Openness and convexity of `Hood q n ρ`.
4. Finite-dimensional basis decomposition of the `(Vec n) × (PlaneCoord →L[ℝ] Vec n)` fiber
   inside `Args P E q n`.
5. `iteratedFDeriv` differentiation and first-two-argument symmetry.
-/

noncomputable section

open MeasureTheory Filter Metric Set Topology
open scoped ContDiff BigOperators
open ImplicitAtlas.Full.EL
open ImplicitAtlas.Full.EL.Impl.SobolevChartEmbedding.RieszKernel
open ImplicitAtlas.Full.EL.Impl.SobolevChartEmbedding.Mollifier
open ImplicitAtlas.Full.GW.AtlasFamilyResidualDiff
open ImplicitAtlas.Full.GW.AtlasFamilyCoreCalculus
open ImplicitAtlas.Full.GW.AtlasFamilyCoreCompose
open ImplicitAtlas.Impl.Full.GW.AtlasRegularity.GeometricFamily.Fibres.Insert

namespace ImplicitAtlas.Impl.Full.GW.AtlasRegularity.GeometricFamily.Residual.Diff.Core.Compose.Fin

/-! ### 1. Weak product rule for `C¹` multipliers -/

private lemma integral_abs_mul_le_sup {U K : Set PlaneCoord} (hU : IsOpen U)
    {u v : PlaneCoord → ℝ} {δ : ℝ} (_hδ : 0 ≤ δ)
    (hsupp : ∀ x, x ∉ K → v x = 0)
    (hbound : ∀ x ∈ K, |u x| ≤ δ)
    (hv : IntegrableOn v U volume)
    (huv : IntegrableOn (fun x => u x * v x) U volume) :
    |∫ x in U, u x * v x| ≤ δ * ∫ x in U, |v x| := by
  calc |∫ x in U, u x * v x|
      ≤ ∫ x in U, |u x * v x| := abs_integral_le_integral_abs
    _ ≤ ∫ x in U, δ * |v x| := by
        refine setIntegral_mono_on huv.norm (hv.norm.const_mul δ) hU.measurableSet fun x _ => ?_
        rw [abs_mul]
        by_cases hx : x ∈ K
        · exact mul_le_mul_of_nonneg_right (hbound x hx) (abs_nonneg _)
        · simp [hsupp x hx]
    _ = δ * ∫ x in U, |v x| := integral_mul_left δ _

theorem chartWeakDeriv_mul_C1 {U : Set PlaneCoord} (hU : IsOpen U) {a : PlaneCoord → ℝ}
    (ha : ContDiffOn ℝ 1 a U) (d : Fin 2) {f g : PlaneCoord → ℝ}
    (h : chartWeakDeriv U (planeDir d) f g) :
    chartWeakDeriv U (planeDir d) (fun x => a x * f x)
      (fun x => fderiv ℝ a x (planeDir d) * f x + a x * g x) := by
  have ha_cont : ContinuousOn a U := ha.continuousOn
  have hda_cont : ContinuousOn (fun x => fderiv ℝ a x (planeDir d)) U :=
    (ha.continuousOn_fderiv_of_isOpen hU le_rfl).clm_apply continuousOn_const
  have hloc1 : LocallyIntegrableOn (fun x => a x * f x) U volume :=
    h.1.continuousOn_mul ha_cont hU.isLocallyClosed
  have hloc2 : LocallyIntegrableOn (fun x => fderiv ℝ a x (planeDir d) * f x + a x * g x) U volume :=
    (h.1.continuousOn_mul hda_cont hU.isLocallyClosed).add
      (h.2.1.continuousOn_mul ha_cont hU.isLocallyClosed)
  refine ⟨hloc1, hloc2, fun φ hφ => ?_⟩
  rcases (tsupport φ).eq_empty_or_nonempty with hemp | hne
  · have hφ0 : ∀ x, φ x = 0 := fun x =>
      image_eq_zero_of_nmem_tsupport (by simp [hemp])
    have hdφ0 : ∀ x, fderiv ℝ φ x (planeDir d) = 0 := fun x => by
      have : φ = fun _ => (0 : ℝ) := funext hφ0
      simp [this]
    simp [hφ0, hdφ0]
  · obtain ⟨r, hr_pos, hr_sub⟩ := hφ.2.1.exists_thickening_subset_open hU hφ.2.2
    set V : Set PlaneCoord := thickening (r / 2) (tsupport φ) with hVdef
    have hV_open : IsOpen V := isOpen_thickening
    have hK_sub_clV : tsupport φ ⊆ closure V :=
      (self_subset_thickening (by positivity) _).trans subset_closure
    have hclV_sub_cthick : closure V ⊆ cthickening (r / 2) (tsupport φ) :=
      closure_minimal (thickening_subset_cthickening _ _) isClosed_cthickening
    have hclV_sub_U : closure V ⊆ U :=
      hclV_sub_cthick.trans ((cthickening_subset_thickening' (by positivity) (by linarith) _).trans hr_sub)
    have hclV_compact : IsCompact (closure V) :=
      (hφ.2.1.isBounded.cthickening.isCompact_closure.of_isClosed_subset isClosed_closure
        (hclV_sub_cthick.trans subset_closure))
    have hVU : IsChartRelCompact V U := ⟨hclV_compact, hclV_sub_U⟩
    obtain ⟨_, _, _, hconv⟩ := mollify_chartWordDeriv U hU 1 a ha V hV_open hVU
    have hφd : IsChartTestFunction U (fun x => fderiv ℝ φ x (planeDir d)) := by
      refine ⟨fun m => ?_, hφ.2.1.of_isClosed_subset isClosed_closure (tsupport_fderiv_apply_subset _),
        (tsupport_fderiv_apply_subset _).trans hφ.2.2⟩
      exact ((hφ.1 (m + 1)).fderiv_right (by norm_cast : (m : WithTop ℕ∞) + 1 ≤ (m + 1 : ℕ))).clm_apply
        contDiff_const
    have hfφd : IntegrableOn (fun x => f x * fderiv ℝ φ x (planeDir d)) U volume :=
      hφd.integrableOn_mul hU h.1
    have hfφ : IntegrableOn (fun x => f x * φ x) U volume :=
      hφ.integrableOn_mul hU h.1
    have hgφ : IntegrableOn (fun x => g x * φ x) U volume :=
      hφ.integrableOn_mul hU h.2.1
    have hLHS_int : IntegrableOn (fun x => (a x * f x) * fderiv ℝ φ x (planeDir d)) U volume :=
      hφd.integrableOn_mul hU hloc1
    have hRHS_int : IntegrableOn (fun x => (fderiv ℝ a x (planeDir d) * f x + a x * g x) * φ x) U volume :=
      hφ.integrableOn_mul hU hloc2
    set I : ℝ := (∫ x in U, |f x * fderiv ℝ φ x (planeDir d)|) +
      (∫ x in U, |f x * φ x|) + (∫ x in U, |g x * φ x|) with hIdef
    have hI_nn : 0 ≤ I := by
      have h1 : 0 ≤ ∫ x in U, |f x * fderiv ℝ φ x (planeDir d)| :=
        integral_nonneg fun _ => abs_nonneg _
      have h2 : 0 ≤ ∫ x in U, |f x * φ x| := integral_nonneg fun _ => abs_nonneg _
      have h3 : 0 ≤ ∫ x in U, |g x * φ x| := integral_nonneg fun _ => abs_nonneg _
      linarith
    set diff : ℝ := (∫ x in U, (a x * f x) * fderiv ℝ φ x (planeDir d)) +
      ∫ x in U, (fderiv ℝ a x (planeDir d) * f x + a x * g x) * φ x with hdiff
    suffices hdiff0 : diff = 0 by linarith
    by_contra hne0
    have hpos : 0 < |diff| := abs_pos.mpr hne0
    set δ : ℝ := |diff| / (2 * (I + 1)) with hδdef
    have hδpos : 0 < δ := div_pos hpos (by linarith)
    have hev0 := hconv [] (by simp) δ hδpos
    have hev1 := hconv [planeDir d] (by simp) δ hδpos
    have hev_all : ∀ᶠ ε in 𝓝[>] (0 : ℝ), 0 < ε ∧
        (∀ x ∈ closure V, |mollify U ε a x - a x| < δ) ∧
        (∀ x ∈ closure V, |fderiv ℝ (mollify U ε a) x (planeDir d) - fderiv ℝ a x (planeDir d)| < δ) := by
      filter_upwards [self_mem_nhdsWithin, hev0, hev1] with ε hε h0 h1
      refine ⟨hε, fun x hx => ?_, fun x hx => ?_⟩
      · simpa [chartWordDeriv] using h0 x hx
      · simpa [chartWordDeriv] using h1 x hx
    obtain ⟨ε, hεpos, hε0, hε1⟩ := hev_all.exists
    set aε : PlaneCoord → ℝ := mollify U ε a with haεdef
    have haε_sm : ContDiffOn ℝ ∞ aε U := by
      refine (contDiff_infty.2 fun m =>
        mollify_contDiff U hU ε hεpos a (ha_cont.locallyIntegrableOn hU.measurableSet) m).contDiffOn
    have hsm := chartWeakDeriv_mul_smooth hU haε_sm d h
    have hsm_eq := hsm.2.2 φ hφ
    have hsm_LHS : IntegrableOn (fun x => (aε x * f x) * fderiv ℝ φ x (planeDir d)) U volume :=
      hφd.integrableOn_mul hU hsm.1
    have hsm_RHS : IntegrableOn (fun x => (fderiv ℝ aε x (planeDir d) * f x + aε x * g x) * φ x) U volume :=
      hφ.integrableOn_mul hU hsm.2.1
    have hsub1 : ∫ x in U, (aε x - a x) * (f x * fderiv ℝ φ x (planeDir d)) =
        (∫ x in U, (aε x * f x) * fderiv ℝ φ x (planeDir d)) -
        ∫ x in U, (a x * f x) * fderiv ℝ φ x (planeDir d) := by
      rw [← integral_sub hsm_LHS hLHS_int]
      refine setIntegral_congr_fun hU.measurableSet fun x _ => by ring
    have hsub2_int1 : IntegrableOn (fun x => (fderiv ℝ aε x (planeDir d) - fderiv ℝ a x (planeDir d)) *
        (f x * φ x)) U volume := by
      have hc : ContinuousOn (fun x => fderiv ℝ aε x (planeDir d) - fderiv ℝ a x (planeDir d)) U :=
        (((haε_sm.of_le (by norm_cast)).continuousOn_fderiv_of_isOpen hU le_rfl).clm_apply
          continuousOn_const).sub hda_cont
      have hloc := h.1.continuousOn_mul hc hU.isLocallyClosed
      have hi := hφ.integrableOn_mul hU hloc
      exact hi.congr_fun (fun x _ => by ring) hU.measurableSet
    have hsub2_int2 : IntegrableOn (fun x => (aε x - a x) * (g x * φ x)) U volume := by
      have hc : ContinuousOn (fun x => aε x - a x) U := haε_sm.continuousOn.sub ha_cont
      have hloc := h.2.1.continuousOn_mul hc hU.isLocallyClosed
      have hi := hφ.integrableOn_mul hU hloc
      exact hi.congr_fun (fun x _ => by ring) hU.measurableSet
    have hsub2 : (∫ x in U, (fderiv ℝ aε x (planeDir d) - fderiv ℝ a x (planeDir d)) * (f x * φ x)) +
        (∫ x in U, (aε x - a x) * (g x * φ x)) =
        (∫ x in U, (fderiv ℝ aε x (planeDir d) * f x + aε x * g x) * φ x) -
        ∫ x in U, (fderiv ℝ a x (planeDir d) * f x + a x * g x) * φ x := by
      rw [← integral_add hsub2_int1 hsub2_int2, ← integral_sub hsm_RHS hRHS_int]
      refine setIntegral_congr_fun hU.measurableSet fun x _ => by ring
    have hdiff_eq : -diff = (∫ x in U, (aε x - a x) * (f x * fderiv ℝ φ x (planeDir d))) +
        ((∫ x in U, (fderiv ℝ aε x (planeDir d) - fderiv ℝ a x (planeDir d)) * (f x * φ x)) +
         (∫ x in U, (aε x - a x) * (g x * φ x))) := by
      rw [hsub1, hsub2, hdiff]
      linarith [hsm_eq]
    have hb1 : |∫ x in U, (aε x - a x) * (f x * fderiv ℝ φ x (planeDir d))| ≤
        δ * ∫ x in U, |f x * fderiv ℝ φ x (planeDir d)| := by
      refine integral_abs_mul_le_sup hU hδpos.le (K := closure V) ?_ (fun x hx => (hε0 x hx).le) hfφd ?_
      · intro x hx
        have hx' : x ∉ tsupport (fun y => fderiv ℝ φ y (planeDir d)) :=
          fun hm => hx (hK_sub_clV (tsupport_fderiv_apply_subset _ hm))
        simp [image_eq_zero_of_nmem_tsupport hx']
      · exact IntegrableOn.congr_fun (hsm_LHS.sub hLHS_int) (fun x _ => by simp only [Pi.sub_apply]; ring) hU.measurableSet
    have hb2 : |∫ x in U, (fderiv ℝ aε x (planeDir d) - fderiv ℝ a x (planeDir d)) * (f x * φ x)| ≤
        δ * ∫ x in U, |f x * φ x| := by
      refine integral_abs_mul_le_sup hU hδpos.le (K := closure V) ?_ (fun x hx => (hε1 x hx).le) hfφ hsub2_int1
      intro x hx
      have hx' : x ∉ tsupport φ := fun hm => hx (hK_sub_clV hm)
      simp [image_eq_zero_of_nmem_tsupport hx']
    have hb3 : |∫ x in U, (aε x - a x) * (g x * φ x)| ≤ δ * ∫ x in U, |g x * φ x| := by
      refine integral_abs_mul_le_sup hU hδpos.le (K := closure V) ?_ (fun x hx => (hε0 x hx).le) hgφ hsub2_int2
      intro x hx
      have hx' : x ∉ tsupport φ := fun hm => hx (hK_sub_clV hm)
      simp [image_eq_zero_of_nmem_tsupport hx']
    have habs_le : |diff| ≤ δ * I := by
      have h1 : |diff| = |-diff| := (abs_neg diff).symm
      rw [h1, hdiff_eq]
      calc |(_ + (_ + _))|
          ≤ |∫ x in U, (aε x - a x) * (f x * fderiv ℝ φ x (planeDir d))| +
            |(∫ x in U, (fderiv ℝ aε x (planeDir d) - fderiv ℝ a x (planeDir d)) * (f x * φ x)) +
              ∫ x in U, (aε x - a x) * (g x * φ x)| := abs_add_le _ _
        _ ≤ |∫ x in U, (aε x - a x) * (f x * fderiv ℝ φ x (planeDir d))| +
            (|∫ x in U, (fderiv ℝ aε x (planeDir d) - fderiv ℝ a x (planeDir d)) * (f x * φ x)| +
              |∫ x in U, (aε x - a x) * (g x * φ x)|) := by
              gcongr; exact abs_add_le _ _
        _ ≤ δ * (∫ x in U, |f x * fderiv ℝ φ x (planeDir d)|) +
            (δ * (∫ x in U, |f x * φ x|) + δ * (∫ x in U, |g x * φ x|)) := by linarith
        _ = δ * I := by rw [hIdef]; ring
    have hlt : δ * I < |diff| := by
      rw [hδdef]
      have hden : 0 < 2 * (I + 1) := by linarith
      rw [div_mul_eq_mul_div, div_lt_iff₀ hden]
      nlinarith
    linarith

/-! ### 2. Compact uniform continuity in metric spaces -/

theorem compact_uniform_continuity {α β : Type*} [PseudoMetricSpace α] [PseudoMetricSpace β]
    {K U : Set α} (hK : IsCompact K) (hU : IsOpen U) (hKU : K ⊆ U)
    {φ : α → β} (hφ : ContinuousOn φ U) {ε : ℝ} (hε : 0 < ε) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ a ∈ K, ∀ b : α, dist b a < δ → b ∈ U ∧ dist (φ b) (φ a) < ε := by
  have hlocal : ∀ a ∈ K, ∃ r : ℝ, 0 < r ∧ ball a (2 * r) ⊆ U ∧
      ∀ b ∈ ball a (2 * r), dist (φ b) (φ a) < ε / 2 := by
    intro a ha
    have haU : a ∈ U := hKU ha
    obtain ⟨r₁, hr₁, hball₁⟩ := Metric.isOpen_iff.1 hU a haU
    have hca : ContinuousAt φ a := hφ.continuousAt (hU.mem_nhds haU)
    obtain ⟨r₂, hr₂, hball₂⟩ := Metric.continuousAt_iff.1 hca (ε / 2) (half_pos hε)
    refine ⟨min r₁ r₂ / 2, by positivity, ?_, ?_⟩
    · intro b hb
      apply hball₁
      simp only [mem_ball] at hb ⊢
      have : 2 * (min r₁ r₂ / 2) ≤ r₁ := by linarith [min_le_left r₁ r₂]
      linarith
    · intro b hb
      apply hball₂
      simp only [mem_ball] at hb ⊢
      have : 2 * (min r₁ r₂ / 2) ≤ r₂ := by linarith [min_le_right r₁ r₂]
      linarith
  choose r hr_pos hr_sub hr_dist using hlocal
  have hcov : K ⊆ ⋃ a : K, ball a.1 (r a.1 a.2) := fun a ha =>
    mem_iUnion.2 ⟨⟨a, ha⟩, mem_ball_self (hr_pos a ha)⟩
  obtain ⟨s, hs⟩ := hK.elim_finite_subcover (fun a : K => ball a.1 (r a.1 a.2))
    (fun _ => isOpen_ball) hcov
  rcases s.eq_empty_or_nonempty with hemp | hne
  · refine ⟨1, one_pos, fun a ha => ?_⟩
    have := hs ha
    simp [hemp] at this
  · set δ := s.inf' hne (fun a : K => r a.1 a.2)
    have hδpos : 0 < δ := (Finset.lt_inf'_iff hne).2 fun a _ => hr_pos a.1 a.2
    refine ⟨δ, hδpos, fun a ha b hba => ?_⟩
    have hmem := hs ha
    simp only [mem_iUnion] at hmem
    obtain ⟨c, hc_mem, hac⟩ := hmem
    have hδle : δ ≤ r c.1 c.2 := Finset.inf'_le (fun a : K => r a.1 a.2) hc_mem
    have ha2 : a ∈ ball c.1 (2 * r c.1 c.2) := by
      simp only [mem_ball] at hac ⊢; linarith [hr_pos c.1 c.2]
    have hb2 : b ∈ ball c.1 (2 * r c.1 c.2) := by
      simp only [mem_ball] at hac ⊢
      calc dist b c.1 ≤ dist b a + dist a c.1 := dist_triangle b a c.1
        _ < δ + r c.1 c.2 := add_lt_add hba hac
        _ ≤ 2 * r c.1 c.2 := by linarith
    refine ⟨hr_sub c.1 c.2 hb2, ?_⟩
    calc dist (φ b) (φ a) ≤ dist (φ b) (φ c.1) + dist (φ c.1) (φ a) := dist_triangle _ _ _
      _ = dist (φ b) (φ c.1) + dist (φ a) (φ c.1) := by rw [dist_comm (φ c.1) (φ a)]
      _ < ε / 2 + ε / 2 := add_lt_add (hr_dist c.1 c.2 b hb2) (hr_dist c.1 c.2 a ha2)
      _ = ε := add_halves ε

/-! ### 3. Openness and convexity of `Hood` -/

theorem hood_isOpen {P E : Type} [NormedAddCommGroup P] [NormedSpace ℝ P]
    [NormedAddCommGroup E] [NormedSpace ℝ E] (q n : ℕ) (ρ : ℝ) :
    IsOpen (Hood (P := P) (E := E) q n ρ) := by
  have h1 : IsOpen {a : Args P E q n | ‖a.1‖ < ρ} :=
    isOpen_lt (continuous_norm.comp continuous_fst) continuous_const
  have h2 : IsOpen {a : Args P E q n | a.2.1 ∈ ball (0 : PlaneCoord) (1 + ρ)} :=
    isOpen_ball.preimage (continuous_fst.comp continuous_snd)
  have h3 : IsOpen {a : Args P E q n | ‖a.2.2.1‖ < ρ} :=
    isOpen_lt (continuous_norm.comp (continuous_fst.comp (continuous_snd.comp continuous_snd)))
      continuous_const
  have h4 : IsOpen {a : Args P E q n | ∀ j : Fin q, a.2.2.2.1 j ∈ ball (0 : PlaneCoord) (1 + ρ)} := by
    have : {a : Args P E q n | ∀ j : Fin q, a.2.2.2.1 j ∈ ball (0 : PlaneCoord) (1 + ρ)} =
        ⋂ j : Fin q, {a : Args P E q n | a.2.2.2.1 j ∈ ball (0 : PlaneCoord) (1 + ρ)} := by
      ext a; simp
    rw [this]
    refine isOpen_iInter_of_finite fun j => isOpen_ball.preimage ?_
    exact (continuous_apply j).comp
      (continuous_fst.comp (continuous_snd.comp (continuous_snd.comp continuous_snd)))
  have h5 : IsOpen {a : Args P E q n | ‖a.2.2.2.2.1‖ < ρ} :=
    isOpen_lt (continuous_norm.comp
      (continuous_fst.comp (continuous_snd.comp (continuous_snd.comp (continuous_snd.comp continuous_snd)))))
      continuous_const
  have h6 : IsOpen {a : Args P E q n | ‖a.2.2.2.2.2‖ < ρ} :=
    isOpen_lt (continuous_norm.comp
      (continuous_snd.comp (continuous_snd.comp (continuous_snd.comp (continuous_snd.comp continuous_snd)))))
      continuous_const
  exact h1.inter (h2.inter (h3.inter (h4.inter (h5.inter h6))))

theorem hood_convex {P E : Type} [NormedAddCommGroup P] [NormedSpace ℝ P]
    [NormedAddCommGroup E] [NormedSpace ℝ E] (q n : ℕ) (ρ : ℝ) :
    Convex ℝ (Hood (P := P) (E := E) q n ρ) := by
  intro a ha b hb s t hs ht hst
  have hball_conv : ∀ (V : Type) [NormedAddCommGroup V] [NormedSpace ℝ V] {R : ℝ}
      {x y : V}, ‖x‖ < R → ‖y‖ < R → ‖s • x + t • y‖ < R := by
    intro V _ _ R x y hx hy
    have hmem := (convex_ball (0 : V) R) (by simpa using hx) (by simpa using hy) hs ht hst
    simpa using hmem
  refine ⟨hball_conv P ha.1 hb.1,
    (convex_ball (0 : PlaneCoord) (1 + ρ)) ha.2.1 hb.2.1 hs ht hst,
    hball_conv E ha.2.2.1 hb.2.2.1,
    fun j => (convex_ball (0 : PlaneCoord) (1 + ρ)) (ha.2.2.2.1 j) (hb.2.2.2.1 j) hs ht hst,
    hball_conv (Vec n) ha.2.2.2.2.1 hb.2.2.2.2.1,
    hball_conv (PlaneCoord →L[ℝ] Vec n) ha.2.2.2.2.2 hb.2.2.2.2.2⟩

/-! ### 4. Basis decomposition of the `Vec n × (PlaneCoord →L[ℝ] Vec n)` fiber -/

/-- Construct a continuous linear map `PlaneCoord →L[ℝ] Vec n` from its values on
`planeDir 0` and `planeDir 1`. -/
def mkCLM {n : ℕ} (v : Fin 2 → Vec n) : PlaneCoord →L[ℝ] Vec n :=
  ∑ d : Fin 2, (EuclideanSpace.proj d).smulRight (v d)

theorem mkCLM_apply {n : ℕ} (v : Fin 2 → Vec n) (y : PlaneCoord) :
    mkCLM v y = ∑ d : Fin 2, (y d) • v d := by
  simp [mkCLM, ContinuousLinearMap.sum_apply, ContinuousLinearMap.smulRight_apply]

theorem mkCLM_apply_planeDir {n : ℕ} (v : Fin 2 → Vec n) (d : Fin 2) :
    mkCLM v (planeDir d) = v d := by
  rw [mkCLM_apply]
  fin_cases d <;> simp [Fin.sum_univ_two, planeDir, EuclideanSpace.single_apply]

theorem mkCLM_eq_self {n : ℕ} (L : PlaneCoord →L[ℝ] Vec n) :
    mkCLM (fun d => L (planeDir d)) = L := by
  ext y i
  have hy : y = y 0 • planeDir 0 + y 1 • planeDir 1 := by
    ext j
    fin_cases j <;> simp [planeDir, EuclideanSpace.single_apply]
  conv_rhs => rw [hy]
  rw [map_add, _root_.map_smul, _root_.map_smul, mkCLM_apply, Fin.sum_univ_two]

theorem norm_mkCLM_le {n : ℕ} (v : Fin 2 → Vec n) :
    ‖mkCLM v‖ ≤ ∑ d : Fin 2, ‖v d‖ := by
  refine ContinuousLinearMap.opNorm_le_bound _ (Finset.sum_nonneg fun _ _ => norm_nonneg _) fun y => ?_
  rw [mkCLM_apply]
  calc ‖∑ d : Fin 2, (y d) • v d‖
      ≤ ∑ d : Fin 2, ‖(y d) • v d‖ := norm_sum_le _ _
    _ = ∑ d : Fin 2, |y d| * ‖v d‖ := by simp [norm_smul]
    _ ≤ ∑ d : Fin 2, ‖y‖ * ‖v d‖ := by
        refine Finset.sum_le_sum fun d _ => mul_le_mul_of_nonneg_right ?_ (norm_nonneg _)
        rw [EuclideanSpace.norm_eq]
        have hsq : (y d) ^ 2 ≤ ∑ j : Fin 2, ‖y j‖ ^ 2 := by
          fin_cases d <;> simp [Fin.sum_univ_two, sq_nonneg]
        simpa [Real.sqrt_sq_eq_abs] using Real.sqrt_le_sqrt hsq
    _ = (∑ d : Fin 2, ‖v d‖) * ‖y‖ := by rw [← Finset.mul_sum, mul_comm]

theorem mkCLM_add {n : ℕ} (v w : Fin 2 → Vec n) :
    mkCLM (v + w) = mkCLM v + mkCLM w := by
  ext y i
  simp [mkCLM_apply, Fin.sum_univ_two]
  ring

theorem mkCLM_smul {n : ℕ} (c : ℝ) (v : Fin 2 → Vec n) :
    mkCLM (c • v) = c • mkCLM v := by
  ext y i
  simp [mkCLM_apply, Fin.sum_univ_two]
  ring

theorem mkCLM_zero {n : ℕ} : mkCLM (0 : Fin 2 → Vec n) = 0 := by
  ext y i
  simp [mkCLM_apply]

/-- Canonical basis vector in the `Vec n` slot of `Args P E q n`. -/
def eVec {P E : Type} [NormedAddCommGroup P] [NormedAddCommGroup E] {q n : ℕ}
    (i : Fin n) : Args P E q n :=
  (0, 0, 0, 0, Pi.single i 1, 0)

/-- Canonical basis vector in the `PlaneCoord →L[ℝ] Vec n` slot of `Args P E q n`. -/
def eGrad {P E : Type} [NormedAddCommGroup P] [NormedAddCommGroup E] {q n : ℕ}
    (d : Fin 2) (i : Fin n) : Args P E q n :=
  (0, 0, 0, 0, 0, mkCLM (Pi.single d (Pi.single i 1)))

/-- Injection of `(v, L)` into the last two slots of `Args P E q n`. -/
def injJet {P E : Type} [NormedAddCommGroup P] [NormedAddCommGroup E] {q n : ℕ}
    (v : Vec n) (L : PlaneCoord →L[ℝ] Vec n) : Args P E q n :=
  (0, 0, 0, 0, v, L)

theorem injJet_eq_sum {P E : Type} [NormedAddCommGroup P] [NormedSpace ℝ P]
    [NormedAddCommGroup E] [NormedSpace ℝ E] {q n : ℕ}
    (v : Vec n) (L : PlaneCoord →L[ℝ] Vec n) :
    injJet (P := P) (E := E) (q := q) v L =
      (∑ i : Fin n, v i • eVec i) +
      ∑ d : Fin 2, ∑ i : Fin n, L (planeDir d) i • eGrad d i := by
  have hv : v = ∑ i : Fin n, v i • (Pi.single i (1 : ℝ) : Vec n) := by
    ext j; simp [Finset.sum_apply, Pi.single_apply]
  have hL : L = ∑ d : Fin 2, ∑ i : Fin n, L (planeDir d) i • mkCLM (Pi.single d (Pi.single i 1)) := by
    conv_lhs => rw [← mkCLM_eq_self L]
    ext y j
    rw [mkCLM_apply]
    simp only [ContinuousLinearMap.coe_sum', ContinuousLinearMap.coe_smul',
      Finset.sum_apply, Pi.smul_apply, smul_eq_mul, mkCLM_apply]
    simp [Fin.sum_univ_two, Pi.single_apply]
    ring
  apply Prod.ext
  · simp [injJet, eVec, eGrad, Prod.fst_sum]
  apply Prod.ext
  · simp [injJet, eVec, eGrad, Prod.fst_sum, Prod.snd_sum]
  apply Prod.ext
  · simp [injJet, eVec, eGrad, Prod.fst_sum, Prod.snd_sum]
  apply Prod.ext
  · simp [injJet, eVec, eGrad, Prod.fst_sum, Prod.snd_sum]
  apply Prod.ext
  · simpa [injJet, eVec, eGrad, Prod.fst_sum, Prod.snd_sum] using hv
  · simpa [injJet, eVec, eGrad, Prod.fst_sum, Prod.snd_sum] using hL

/-! ### 5. `iteratedFDeriv` differentiation and symmetry -/

theorem hasFDerivAt_iteratedFDeriv_apply {F G : Type*}
    [NormedAddCommGroup F] [NormedSpace ℝ F] [NormedAddCommGroup G] [NormedSpace ℝ G]
    {U : Set F} (hU : IsOpen U) {A : F → G} {N : ℕ} (hA : ContDiffOn ℝ (N : WithTop ℕ∞) A U)
    {a : F} (ha : a ∈ U) (m : ℕ) (v : Fin m → F) (hm : m + 1 ≤ N) :
    HasFDerivAt (fun x => iteratedFDeriv ℝ m A x v)
      ((iteratedFDeriv ℝ (m + 1) A a).toContinuousLinearMap (Fin.cons (α := fun _ => F) 0 v) 0) a := by
  have hAt : ContDiffAt ℝ (m + 1 : ℕ) A a :=
    (hA.contDiffAt (hU.mem_nhds ha)).of_le (by exact_mod_cast hm)
  have hdiff : DifferentiableAt ℝ (iteratedFDeriv ℝ m A) a :=
    (hAt.iteratedFDeriv_right (m := 1) (by rw [add_comm]; exact_mod_cast le_rfl)).differentiableAt le_rfl
  have heval : HasFDerivAt (fun x => iteratedFDeriv ℝ m A x v)
      ((ContinuousMultilinearMap.apply ℝ (fun _ : Fin m => F) G v).comp
        (fderiv ℝ (iteratedFDeriv ℝ m A) a)) a :=
    (ContinuousMultilinearMap.apply ℝ (fun _ : Fin m => F) G v).hasFDerivAt.comp a hdiff.hasFDerivAt
  suffices heq : (iteratedFDeriv ℝ (m + 1) A a).toContinuousLinearMap (Fin.cons (α := fun _ => F) 0 v) 0 =
      (ContinuousMultilinearMap.apply ℝ (fun _ : Fin m => F) G v).comp
        (fderiv ℝ (iteratedFDeriv ℝ m A) a) by
    rwa [heq]
  ext h
  simp only [ContinuousMultilinearMap.toContinuousLinearMap_apply,
    ContinuousLinearMap.comp_apply, ContinuousMultilinearMap.apply_apply]
  have hupd : Function.update (Fin.cons (α := fun _ => F) (0 : F) v) 0 h = Fin.cons (α := fun _ => F) h v := by
    ext i; cases i using Fin.cases <;> simp [Fin.succ_ne_zero]
  rw [hupd, iteratedFDeriv_succ_apply_left]
  simp

theorem iteratedFDeriv_swap_first_two {F G : Type*}
    [NormedAddCommGroup F] [NormedSpace ℝ F] [NormedAddCommGroup G] [NormedSpace ℝ G]
    {U : Set F} (hU : IsOpen U) {A : F → G} {N : ℕ} (hA : ContDiffOn ℝ (N : WithTop ℕ∞) A U)
    {a : F} (ha : a ∈ U) (m : ℕ) (u w : F) (v : Fin m → F) (hm : m + 2 ≤ N) :
    iteratedFDeriv ℝ (m + 2) A a (Fin.cons (α := fun _ => F) u (Fin.cons (α := fun _ => F) w v)) =
      iteratedFDeriv ℝ (m + 2) A a (Fin.cons (α := fun _ => F) w (Fin.cons (α := fun _ => F) u v)) := by
  let φ : F → G := fun x => iteratedFDeriv ℝ m A x v
  have hφ : ContDiffAt ℝ 2 φ a := by
    have hAt : ContDiffAt ℝ (m + 2 : ℕ) A a :=
      (hA.contDiffAt (hU.mem_nhds ha)).of_le (by exact_mod_cast hm)
    have hit : ContDiffAt ℝ 2 (iteratedFDeriv ℝ m A) a :=
      hAt.iteratedFDeriv_right (m := 2) (by rw [add_comm]; exact_mod_cast le_rfl)
    exact (ContinuousMultilinearMap.apply ℝ (fun _ : Fin m => F) G v).contDiff.contDiffAt.comp a hit
  have hsym := hφ.isSymmSndFDerivAt (by simp) u w
  have hf1 : ∀ x ∈ U, ∀ q : F, fderiv ℝ φ x q =
      iteratedFDeriv ℝ (m + 1) A x (Fin.cons (α := fun _ => F) q v) := fun x hx q => by
    have h := (hasFDerivAt_iteratedFDeriv_apply hU hA hx m v (by omega)).fderiv
    have := congrArg (fun L => L q) h
    have hupd : Function.update (Fin.cons (α := fun _ => F) (0 : F) v) 0 q =
        Fin.cons (α := fun _ => F) q v := by
      ext i; refine Fin.cases ?_ ?_ i <;> simp [Fin.succ_ne_zero]
    simpa [φ, hupd] using this
  have hf2 : ∀ (p q : F), fderiv ℝ (fderiv ℝ φ) a p q =
      iteratedFDeriv ℝ (m + 2) A a (Fin.cons (α := fun _ => F) p (Fin.cons (α := fun _ => F) q v)) := by
    intro p q
    have hev : (fun x => fderiv ℝ φ x q) =ᶠ[𝓝 a]
        (fun x => iteratedFDeriv ℝ (m + 1) A x (Fin.cons (α := fun _ => F) q v)) := by
      filter_upwards [hU.mem_nhds ha] with x hx
      exact hf1 x hx q
    have h1 : HasFDerivAt (fun x => fderiv ℝ φ x q)
        ((ContinuousLinearMap.apply ℝ G q).comp (fderiv ℝ (fderiv ℝ φ) a)) a := by
      have hdd : DifferentiableAt ℝ (fderiv ℝ φ) a :=
        (hφ.fderiv_right (m := 1) (by norm_cast)).differentiableAt le_rfl
      exact (ContinuousLinearMap.apply ℝ G q).hasFDerivAt.comp a hdd.hasFDerivAt
    have h2 : HasFDerivAt (fun x => fderiv ℝ φ x q)
        ((iteratedFDeriv ℝ (m + 2) A a).toContinuousLinearMap
          (Fin.cons (α := fun _ => F) 0 (Fin.cons (α := fun _ => F) q v)) 0) a :=
      (hasFDerivAt_iteratedFDeriv_apply hU hA ha (m + 1) (Fin.cons (α := fun _ => F) q v)
        (by omega)).congr_of_eventuallyEq hev
    have heq := congrArg (fun L => L p) (h1.unique h2)
    have hupd : Function.update (Fin.cons (α := fun _ => F) (0 : F) (Fin.cons (α := fun _ => F) q v)) 0 p =
        Fin.cons (α := fun _ => F) p (Fin.cons (α := fun _ => F) q v) := by
      ext i; refine Fin.cases ?_ ?_ i <;> simp [Fin.succ_ne_zero]
    simpa [hupd] using heq
  rw [← hf2 u w, ← hf2 w u]
  exact hsym

end ImplicitAtlas.Impl.Full.GW.AtlasRegularity.GeometricFamily.Residual.Diff.Core.Compose.Fin
