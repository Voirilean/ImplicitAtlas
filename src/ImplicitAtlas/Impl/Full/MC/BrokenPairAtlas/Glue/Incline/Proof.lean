import Mathlib

/-! The linearised λ-lemma: transverse subspaces enter every narrow unstable cone. -/

noncomputable section
open Set Filter Topology
open scoped NNReal RealInnerProductSpace

set_option maxHeartbeats 800000

namespace ImplicitAtlas.Impl.Full.MC.BrokenPairAtlas.Glue.Incline

theorem proved :
    ∀ (E1 E2 : Type) [NormedAddCommGroup E1] [InnerProductSpace ℝ E1] [FiniteDimensional ℝ E1]
      [NormedAddCommGroup E2] [InnerProductSpace ℝ E2] [FiniteDimensional ℝ E2]
      (μ : ℝ), 0 < μ → ∀ (A1 : E1 →L[ℝ] E1) (A2 : E2 →L[ℝ] E2),
      (∀ v : E1, μ * ‖v‖ ^ 2 ≤ inner (𝕜 := ℝ) (A1 v) v) →
      (∀ w : E2, inner (𝕜 := ℝ) (A2 w) w ≤ -(μ * ‖w‖ ^ 2)) →
      ∀ B : ℝ → (E1 × E2 →L[ℝ] E1 × E2), Continuous B → Tendsto B atTop (𝓝 0) →
      ∀ P : Submodule ℝ (E1 × E2),
        (∀ w : ℝ → E1 × E2, (∀ t ∈ Ici (0 : ℝ),
            HasDerivWithinAt w ((A1 (w t).1, A2 (w t).2) + B t (w t)) (Ici 0) t) →
          w 0 ∈ P → Tendsto w atTop (𝓝 0) → w 0 = 0) →
      ∀ η : ℝ, 0 < η → ∃ t0 : ℝ, 0 ≤ t0 ∧
        ∀ w : ℝ → E1 × E2, (∀ t ∈ Ici (0 : ℝ),
            HasDerivWithinAt w ((A1 (w t).1, A2 (w t).2) + B t (w t)) (Ici 0) t) →
          w 0 ∈ P → ∀ t : ℝ, t0 ≤ t → ‖(w t).2‖ ≤ η * ‖(w t).1‖ := by
  intro E1 E2 _ _ _ _ _ _ μ hμ A1 A2 h1 h2 B hBc hB P hP η hη
  let L : ℝ → (E1 × E2 →L[ℝ] E1 × E2) := fun t => A1.prodMap A2 + B t
  have hLc : Continuous L := continuous_const.add hBc
  let Sol : (ℝ → E1 × E2) → Prop := fun w =>
    ∀ t ∈ Ici (0 : ℝ), HasDerivWithinAt w (L t (w t)) (Ici 0) t
  -- forward uniqueness
  have huniq : ∀ w : ℝ → E1 × E2, Sol w → ∀ a, 0 ≤ a → w a = 0 → ∀ t, a ≤ t → w t = 0 := by
    intro w hw a ha h0 t ht
    have hnL : Continuous fun s => ‖L s‖ :=
      (continuous_norm (E := E1 × E2 →L[ℝ] E1 × E2)).comp hLc
    obtain ⟨K, hK'⟩ := (isCompact_Icc : IsCompact (Icc a t)).exists_bound_of_continuousOn
      hnL.continuousOn
    have hK : ∀ s ∈ Icc a t, ‖L s‖ ≤ K := fun s hs => (le_abs_self _).trans (hK' s hs)
    have hc : ContinuousOn w (Icc a t) := fun s hs =>
      ((hw s (ha.trans hs.1)).continuousWithinAt).mono fun r hr => ha.trans hr.1
    have hd : ∀ s ∈ Ico a t, HasDerivWithinAt w (L s (w s)) (Ici s) s := fun s hs =>
      (hw s (ha.trans hs.1)).mono (Ici_subset_Ici.2 (ha.trans hs.1))
    have h := norm_le_gronwallBound_of_norm_deriv_right_le (δ := 0) (K := K) (ε := 0) hc hd
      (by rw [h0, norm_zero])
      (fun s hs => by
        rw [add_zero]
        exact ((L s).le_opNorm (w s)).trans
          (mul_le_mul_of_nonneg_right (hK s (Ico_subset_Icc_self hs)) (norm_nonneg _)))
      t (right_mem_Icc.2 ht)
    rw [gronwallBound_ε0_δ0] at h
    exact norm_le_zero_iff.1 h
  -- the initial values in `P` which admit a solution
  let S : Submodule ℝ (E1 × E2) :=
    { carrier := {v | v ∈ P ∧ ∃ w, Sol w ∧ w 0 = v}
      zero_mem' := ⟨P.zero_mem, fun _ => 0, fun t _ => by
        rw [map_zero]; exact hasDerivWithinAt_const _ _ _, rfl⟩
      add_mem' := by
        rintro a b ⟨ha, u, hu, rfl⟩ ⟨hb, v, hv, rfl⟩
        refine ⟨P.add_mem ha hb, fun t => u t + v t, fun t ht => ?_, rfl⟩
        rw [map_add]
        exact (hu t ht).add (hv t ht)
      smul_mem' := by
        rintro c a ⟨ha, u, hu, rfl⟩
        refine ⟨P.smul_mem c ha, fun t => c • u t, fun t ht => ?_, rfl⟩
        rw [map_smul]
        exact (hu t ht).const_smul c }
  let b := Module.finBasis ℝ S
  have hbs : ∀ i, ∃ w, Sol w ∧ w 0 = (b i : E1 × E2) := fun i => (b i).2.2
  choose u hu hu0 using hbs
  let U : (Fin (Module.finrank ℝ S) → ℝ) → ℝ → E1 × E2 := fun c t => ∑ i, c i • u i t
  have hU : ∀ c, Sol (U c) := by
    intro c t ht
    have h : HasDerivWithinAt (U c) (∑ i, c i • L t (u i t)) (Ici 0) t :=
      HasDerivWithinAt.sum fun i _ => (hu i t ht).const_smul (c i)
    have e : (∑ i, c i • L t (u i t)) = L t (U c t) := by
      simp only [U, map_sum, map_smul]
    rwa [e] at h
  have hU0 : ∀ c, U c 0 = ((b.equivFun.symm c : S) : E1 × E2) := by
    intro c
    rw [Basis.equivFun_symm_apply, AddSubmonoidClass.coe_finset_sum]
    exact Finset.sum_congr rfl fun i _ => by rw [hu0]; rfl
  have hrep : ∀ w, Sol w → w 0 ∈ P → ∃ c, ∀ t, 0 ≤ t → w t = U c t := by
    intro w hw h0
    have hm : w 0 ∈ S := ⟨h0, w, hw, rfl⟩
    refine ⟨b.equivFun ⟨w 0, hm⟩, fun t ht => ?_⟩
    have hd : Sol (fun t => w t - U (b.equivFun ⟨w 0, hm⟩) t) := fun s hs => by
      rw [map_sub]
      exact (hw s hs).sub (hU _ s hs)
    have h00 : w 0 - U (b.equivFun ⟨w 0, hm⟩) 0 = 0 := by
      rw [hU0, LinearEquiv.symm_apply_apply]
      exact sub_self _
    exact sub_eq_zero.1 (huniq _ hd 0 le_rfl h00 t ht)
  -- smallness of the perturbation
  set C : ℝ := 1 + (1 + η ^ 2) / (2 * η) with hCd
  have hC : 0 < C := by positivity
  have hD : 0 < 2 * (1 + 2 / η) := by positivity
  set ε : ℝ := min (μ / C) (μ / (2 * (1 + 2 / η))) with hεd
  have hε : 0 < ε := lt_min (div_pos hμ hC) (div_pos hμ hD)
  have hεC : ε * C ≤ μ := (le_div_iff₀ hC).1 (min_le_left _ _)
  have hεD : ε * (2 * (1 + 2 / η)) ≤ μ := (le_div_iff₀ hD).1 (min_le_right _ _)
  have hBn : Tendsto (fun t => ‖B t‖) atTop (𝓝 0) := by
    have h : Tendsto (fun t => ‖B t‖) atTop (𝓝 ‖(0 : E1 × E2 →L[ℝ] E1 × E2)‖) :=
      ((continuous_norm (E := E1 × E2 →L[ℝ] E1 × E2)).tendsto 0).comp hB
    have h0 : ‖(0 : E1 × E2 →L[ℝ] E1 × E2)‖ = 0 := ContinuousLinearMap.opNorm_zero
    rw [h0] at h
    exact h
  obtain ⟨T0, hT0⟩ : ∃ T0, ∀ t ≥ T0, ‖B t‖ ≤ ε :=
    eventually_atTop.1 (hBn.eventually (ge_mem_nhds hε))
  set T : ℝ := max T0 0 with hTd
  have hT : ∀ t, T ≤ t → ‖B t‖ ≤ ε := fun t ht => hT0 t ((le_max_left _ _).trans ht)
  have hT00 : 0 ≤ T := le_max_right _ _
  have hest : ∀ t, T ≤ t → ∀ x : E1 × E2,
      ⟪x.2, (L t x).2⟫ ≤ -(μ * ‖x.2‖ ^ 2) + ‖x.2‖ * (ε * (‖x.1‖ + ‖x.2‖)) ∧
      μ * ‖x.1‖ ^ 2 - ‖x.1‖ * (ε * (‖x.1‖ + ‖x.2‖)) ≤ ⟪x.1, (L t x).1⟫ := by
    intro t ht x
    have hx : ‖x‖ ≤ ‖x.1‖ + ‖x.2‖ := by
      rw [Prod.norm_def]
      exact max_le (le_add_of_nonneg_right (norm_nonneg _))
        (le_add_of_nonneg_left (norm_nonneg _))
    have hBx : ‖B t x‖ ≤ ε * (‖x.1‖ + ‖x.2‖) :=
      ((B t).le_opNorm x).trans (mul_le_mul (hT t ht) hx (norm_nonneg _) hε.le)
    have hB1 : ‖(B t x).1‖ ≤ ε * (‖x.1‖ + ‖x.2‖) := (norm_fst_le _).trans hBx
    have hB2 : ‖(B t x).2‖ ≤ ε * (‖x.1‖ + ‖x.2‖) := (norm_snd_le _).trans hBx
    have e1 : (L t x).1 = A1 x.1 + (B t x).1 := rfl
    have e2 : (L t x).2 = A2 x.2 + (B t x).2 := rfl
    constructor
    · rw [e2, inner_add_right, real_inner_comm (A2 x.2) x.2]
      exact add_le_add (h2 _)
        ((real_inner_le_norm _ _).trans (mul_le_mul_of_nonneg_left hB2 (norm_nonneg _)))
    · rw [e1, inner_add_right, real_inner_comm (A1 x.1) x.1, sub_eq_add_neg]
      refine add_le_add (h1 _) ?_
      have h := (abs_le.1 (abs_real_inner_le_norm x.1 (B t x).1)).1
      exact (neg_le_neg (mul_le_mul_of_nonneg_left hB1 (norm_nonneg _))).trans h
  have hsq1 : ∀ w, Sol w → ∀ t, 0 < t →
      HasDerivAt (fun s => ‖(w s).1‖ ^ 2) (2 * ⟪(w t).1, (L t (w t)).1⟫) t := by
    intro w hw t ht
    have h := (hw t ht.le).hasDerivAt (Ici_mem_nhds ht)
    have hf : HasDerivAt (fun s => (w s).1) (L t (w t)).1 t :=
      (ContinuousLinearMap.fst ℝ E1 E2).hasFDerivAt.comp_hasDerivAt t h
    have hi := hf.inner ℝ hf
    simp only [real_inner_self_eq_norm_sq] at hi
    refine hi.congr_deriv ?_
    rw [real_inner_comm (w t).1 (L t (w t)).1]
    ring
  have hsq2 : ∀ w, Sol w → ∀ t, 0 < t →
      HasDerivAt (fun s => ‖(w s).2‖ ^ 2) (2 * ⟪(w t).2, (L t (w t)).2⟫) t := by
    intro w hw t ht
    have h := (hw t ht.le).hasDerivAt (Ici_mem_nhds ht)
    have hf : HasDerivAt (fun s => (w s).2) (L t (w t)).2 t :=
      (ContinuousLinearMap.snd ℝ E1 E2).hasFDerivAt.comp_hasDerivAt t h
    have hi := hf.inner ℝ hf
    simp only [real_inner_self_eq_norm_sq] at hi
    refine hi.congr_deriv ?_
    rw [real_inner_comm (w t).2 (L t (w t)).2]
    ring
  have hcw : ∀ w, Sol w → ∀ a, 0 ≤ a → ContinuousOn w (Ici a) := fun w hw a ha s hs =>
    ((hw s (ha.trans hs)).continuousWithinAt).mono (Ici_subset_Ici.2 ha)
  -- the cone is forward invariant
  have hinv : ∀ w, Sol w → ∀ a, T ≤ a → ‖(w a).2‖ < η * ‖(w a).1‖ →
      ∀ t, a ≤ t → ‖(w t).2‖ ≤ η * ‖(w t).1‖ := by
    intro w hw a ha hlt t ht
    have ha0 : 0 ≤ a := hT00.trans ha
    have hg : ∀ s ∈ interior (Ici a),
        HasDerivAt (fun s => ‖(w s).2‖ ^ 2 - η ^ 2 * ‖(w s).1‖ ^ 2)
          (2 * ⟪(w s).2, (L s (w s)).2⟫ - η ^ 2 * (2 * ⟪(w s).1, (L s (w s)).1⟫)) s := by
      intro s hs
      rw [interior_Ici] at hs
      have hs0 : 0 < s := lt_of_le_of_lt ha0 hs
      exact (hsq2 w hw s hs0).sub ((hsq1 w hw s hs0).const_mul _)
    have hgc : ContinuousOn (fun s => ‖(w s).2‖ ^ 2 - η ^ 2 * ‖(w s).1‖ ^ 2) (Ici a) := by
      have hc := hcw w hw a ha0
      exact (hc.snd.norm.pow 2).sub (continuousOn_const.mul (hc.fst.norm.pow 2))
    have hanti : AntitoneOn (fun s => ‖(w s).2‖ ^ 2 - η ^ 2 * ‖(w s).1‖ ^ 2) (Ici a) := by
      refine antitoneOn_of_deriv_nonpos (convex_Ici a) hgc
        (fun s hs => (hg s hs).differentiableAt.differentiableWithinAt) fun s hs => ?_
      rw [(hg s hs).deriv]
      rw [interior_Ici] at hs
      obtain ⟨e2, e1⟩ := hest s (ha.trans (le_of_lt hs)) (w s)
      set r1 := ‖(w s).1‖ with hr1
      set r2 := ‖(w s).2‖ with hr2
      have hr10 : 0 ≤ r1 := norm_nonneg _
      have hr20 : 0 ≤ r2 := norm_nonneg _
      have ham : r1 * r2 ≤ (r2 ^ 2 + η ^ 2 * r1 ^ 2) / (2 * η) := by
        rw [le_div_iff₀ (by positivity)]
        nlinarith [sq_nonneg (r2 - η * r1)]
      have h3 : r2 ^ 2 + η ^ 2 * r1 ^ 2 + (1 + η ^ 2) * (r1 * r2) ≤
          C * (r2 ^ 2 + η ^ 2 * r1 ^ 2) := by
        have h := mul_le_mul_of_nonneg_left ham (show 0 ≤ 1 + η ^ 2 by positivity)
        have e : C * (r2 ^ 2 + η ^ 2 * r1 ^ 2) = (r2 ^ 2 + η ^ 2 * r1 ^ 2) +
            (1 + η ^ 2) * ((r2 ^ 2 + η ^ 2 * r1 ^ 2) / (2 * η)) := by
          rw [hCd]; ring
        rw [e]
        linarith
      have h4 : ε * (r2 ^ 2 + η ^ 2 * r1 ^ 2 + (1 + η ^ 2) * (r1 * r2)) ≤
          μ * (r2 ^ 2 + η ^ 2 * r1 ^ 2) :=
        calc _ ≤ ε * (C * (r2 ^ 2 + η ^ 2 * r1 ^ 2)) := mul_le_mul_of_nonneg_left h3 hε.le
          _ = (ε * C) * (r2 ^ 2 + η ^ 2 * r1 ^ 2) := by ring
          _ ≤ μ * (r2 ^ 2 + η ^ 2 * r1 ^ 2) := mul_le_mul_of_nonneg_right hεC (by positivity)
      have e1' := mul_le_mul_of_nonneg_left e1 (sq_nonneg η)
      nlinarith [e2, e1', h4]
    have h := hanti ((mem_Ici.2 le_rfl)) (show t ∈ Ici a from ht) ht
    simp only at h
    have h0 : ‖(w a).2‖ ^ 2 < (η * ‖(w a).1‖) ^ 2 :=
      pow_lt_pow_left₀ hlt (norm_nonneg _) two_ne_zero
    refine (sq_le_sq₀ (norm_nonneg _) (mul_nonneg hη.le (norm_nonneg _))).1 ?_
    rw [mul_pow] at h0 ⊢
    linarith
  -- every non-zero solution from `P` enters the cone
  have henter : ∀ c : Fin (Module.finrank ℝ S) → ℝ, c ≠ 0 →
      ∃ a, T ≤ a ∧ ‖(U c a).2‖ < η * ‖(U c a).1‖ := by
    intro c hc
    have h0 : U c 0 ≠ 0 := by
      rw [hU0]
      intro h
      apply hc
      have e : b.equivFun.symm c = 0 := Subtype.ext h
      have e' := congrArg b.equivFun e
      rwa [LinearEquiv.apply_symm_apply, map_zero] at e' 
    have hne : ¬ Tendsto (U c) atTop (𝓝 0) := fun h =>
      h0 (hP _ (hU c) (by rw [hU0]; exact (b.equivFun.symm c).2.1) h)
    have hex : ∃ a, T ≤ a ∧ ‖(U c a).2‖ ≤ (η / 2) * ‖(U c a).1‖ := by
      by_contra hcon
      push_neg at hcon
      set w := U c with hwd
      have hw : Sol w := hU c
      have hr : ∀ s, T ≤ s → ‖(w s).1‖ ≤ (2 / η) * ‖(w s).2‖ := by
        intro s hs
        have h := hcon s hs
        rw [div_mul_eq_mul_div, le_div_iff₀ hη]
        nlinarith
      have hg : ∀ s ∈ interior (Ici T),
          HasDerivAt (fun s => ‖(w s).2‖ ^ 2 * Real.exp (μ * s))
            (2 * ⟪(w s).2, (L s (w s)).2⟫ * Real.exp (μ * s) +
              ‖(w s).2‖ ^ 2 * (Real.exp (μ * s) * (μ * 1))) s := by
        intro s hs
        rw [interior_Ici] at hs
        exact (hsq2 w hw s (lt_of_le_of_lt hT00 hs)).mul
          (((hasDerivAt_id s).const_mul μ).exp)
      have hgc : ContinuousOn (fun s => ‖(w s).2‖ ^ 2 * Real.exp (μ * s)) (Ici T) :=
        ((hcw w hw T hT00).snd.norm.pow 2).mul
          (Real.continuous_exp.comp (continuous_const.mul continuous_id)).continuousOn
      have hanti : AntitoneOn (fun s => ‖(w s).2‖ ^ 2 * Real.exp (μ * s)) (Ici T) := by
        refine antitoneOn_of_deriv_nonpos (convex_Ici T) hgc
          (fun s hs => (hg s hs).differentiableAt.differentiableWithinAt) fun s hs => ?_
        rw [(hg s hs).deriv]
        rw [interior_Ici] at hs
        have hsT : T ≤ s := le_of_lt hs
        have e2 := (hest s hsT (w s)).1
        have h1' := hr s hsT
        have hr20 : 0 ≤ ‖(w s).2‖ := norm_nonneg _
        have h3 : ‖(w s).2‖ * (ε * (‖(w s).1‖ + ‖(w s).2‖)) ≤
            ε * (1 + 2 / η) * ‖(w s).2‖ ^ 2 := by
          have h4 : ‖(w s).1‖ + ‖(w s).2‖ ≤ (1 + 2 / η) * ‖(w s).2‖ := by
            rw [add_mul, one_mul]
            linarith
          calc _ ≤ ‖(w s).2‖ * (ε * ((1 + 2 / η) * ‖(w s).2‖)) :=
                mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left h4 hε.le) hr20
            _ = _ := by ring
        have h5 : ε * (2 * (1 + 2 / η)) * ‖(w s).2‖ ^ 2 ≤ μ * ‖(w s).2‖ ^ 2 :=
          mul_le_mul_of_nonneg_right hεD (sq_nonneg _)
        have h6 : 2 * ⟪(w s).2, (L s (w s)).2⟫ + μ * ‖(w s).2‖ ^ 2 ≤ 0 := by
          nlinarith [e2, h3, h5]
        have h7 := mul_nonpos_of_nonpos_of_nonneg h6 (Real.exp_pos (μ * s)).le
        nlinarith [h7]
      have hlim2 : Tendsto (fun s => ‖(w s).2‖) atTop (𝓝 0) := by
        have hsqlim : Tendsto (fun s => ‖(w s).2‖ ^ 2) atTop (𝓝 0) := by
          set K := ‖(w T).2‖ ^ 2 * Real.exp (μ * T) with hKd
          have hK : Tendsto (fun s => K * Real.exp (-(μ * s))) atTop (𝓝 0) := by
            have h := Real.tendsto_exp_neg_atTop_nhds_zero.comp
              (tendsto_id.const_mul_atTop hμ)
            simpa using h.const_mul K
          refine squeeze_zero' (Eventually.of_forall fun _ => sq_nonneg _) ?_ hK
          filter_upwards [eventually_ge_atTop T] with s hs
          have h := hanti (mem_Ici.2 le_rfl) (show s ∈ Ici T from hs) hs
          simp only at h
          rw [Real.exp_neg, ← div_eq_mul_inv, le_div_iff₀ (Real.exp_pos _)]
          exact h
        have h := (Real.continuous_sqrt.tendsto 0).comp hsqlim
        rw [Real.sqrt_zero] at h
        exact h.congr fun s => Real.sqrt_sq (norm_nonneg _)
      have hlim1 : Tendsto (fun s => ‖(w s).1‖) atTop (𝓝 0) := by
        have h := hlim2.const_mul (2 / η)
        rw [mul_zero] at h
        refine squeeze_zero' (Eventually.of_forall fun _ => norm_nonneg _) ?_ h
        filter_upwards [eventually_ge_atTop T] with s hs using hr s hs
      exact hne ((tendsto_zero_iff_norm_tendsto_zero.2 hlim1).prod_mk_nhds
        (tendsto_zero_iff_norm_tendsto_zero.2 hlim2))
    obtain ⟨a, ha, h⟩ := hex
    refine ⟨a, ha, ?_⟩
    have hwa : U c a ≠ 0 := by
      intro hz
      refine hne (tendsto_const_nhds.congr' ?_)
      filter_upwards [eventually_ge_atTop a] with s hs
      exact (huniq _ (hU c) a (hT00.trans ha) hz s hs).symm
    have h1' : 0 < ‖(U c a).1‖ := by
      rw [norm_pos_iff]
      intro hz
      rw [hz, norm_zero, mul_zero, norm_le_zero_iff] at h
      exact hwa (Prod.ext hz h)
    exact h.trans_lt (mul_lt_mul_of_pos_right (half_lt_self hη) h1')
  -- compactness of the unit sphere of coefficients
  have hcont : ∀ t, Continuous fun c => U c t := fun t =>
    continuous_finset_sum _ fun i _ => (continuous_apply i).smul continuous_const
  have hne : ∀ c ∈ Metric.sphere (0 : Fin (Module.finrank ℝ S) → ℝ) 1, c ≠ 0 := by
    intro c hc h
    rw [h] at hc
    simp at hc
  choose! a ha hlt using fun c hc => henter c (hne c hc)
  obtain ⟨F, hF, hcov⟩ := (isCompact_sphere (0 : Fin (Module.finrank ℝ S) → ℝ) 1).elim_nhds_subcover
    (fun c => {d | ‖(U d (a c)).2‖ < η * ‖(U d (a c)).1‖}) (fun c hc =>
      (isOpen_lt (hcont (a c)).snd.norm (continuous_const.mul (hcont (a c)).fst.norm)).mem_nhds
        (hlt c hc))
  refine ⟨T + ∑ c ∈ F, |a c|,
    add_nonneg hT00 (Finset.sum_nonneg fun _ _ => abs_nonneg _), ?_⟩
  intro w hw h0 t ht
  obtain ⟨c, hc⟩ := hrep w hw h0
  have htT : T ≤ t :=
    (le_add_of_nonneg_right (Finset.sum_nonneg fun _ _ => abs_nonneg _)).trans ht
  rw [hc t (hT00.trans htT)]
  by_cases hc0 : c = 0
  · have e : U c t = 0 := by simp [U, hc0]
    simp [e]
  have hn : 0 < ‖c‖ := norm_pos_iff.2 hc0
  set d := ‖c‖⁻¹ • c with hdd
  have hd : d ∈ Metric.sphere (0 : Fin (Module.finrank ℝ S) → ℝ) 1 := by
    rw [mem_sphere_zero_iff_norm, hdd, norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ hn.ne']
  obtain ⟨e, he, hde⟩ := mem_iUnion₂.1 (hcov hd)
  have hae : a e ≤ t := by
    have h := Finset.single_le_sum (f := fun c => |a c|) (fun _ _ => abs_nonneg _) he
    linarith [le_abs_self (a e)]
  have h := hinv _ (hU d) (a e) (ha e (hF e he)) hde t hae
  have hUd : U d t = ‖c‖⁻¹ • U c t := by
    simp only [U, hdd, Pi.smul_apply, smul_eq_mul, Finset.smul_sum, smul_smul]
  rw [hUd] at h
  simp only [Prod.smul_fst, Prod.smul_snd, norm_smul, norm_inv, norm_norm] at h
  have h' := mul_le_mul_of_nonneg_left h hn.le
  rw [mul_inv_cancel_left₀ hn.ne'] at h'
  have e' : ‖c‖ * (η * (‖c‖⁻¹ * ‖(U c t).1‖)) = η * ‖(U c t).1‖ := by
    field_simp
  rwa [e'] at h'

end ImplicitAtlas.Impl.Full.MC.BrokenPairAtlas.Glue.Incline
