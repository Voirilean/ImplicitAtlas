import ImplicitAtlas.Impl.Full.GW.CokernelComparison.ChartWithCover

/-!
# Fredholm property and finite-dimensional cokernel at `(M.H, 6, 2)`

Compares `sobolevOp M c M.H 6 2` with `Du` of a same-cover `W^{6,2}` chart `f₆` via a compact
zero-order difference, deducing finite-dimensional cokernel at `(M.H, 6, 2)`.
-/

noncomputable section

open scoped Manifold ContDiff ENNReal BigOperators Topology
open Set Filter MeasureTheory
open ImplicitAtlas.Full ImplicitAtlas.Full.EL ImplicitAtlas.Full.GW ImplicitAtlas.Full.GW.Vertical
open ImplicitAtlas.Full.GW.Vertical.Impl
open ImplicitAtlas.Full.GW.AtlasRegularityHighOrder
open ImplicitAtlas.Full.EL.Impl.SobolevChartBanach
open ImplicitAtlas.Full.EL.Impl.SobolevChartCalculus
open ImplicitAtlas.Full.EL.Impl.SobolevSectionsBanach.Algebra
open ImplicitAtlas.Impl.Full.XP.Completion.FredholmAnalysis
open ImplicitAtlas.Impl.Full.GW.AtlasRegularity.Change.Up
open ImplicitAtlas.Impl.Full.GW.AtlasRegularity.Change.Down.ClosedRange
open ImplicitAtlas.Impl.Full.GW.AtlasRegularity.HighOrder.Dbar
open ImplicitAtlas.Impl.Full.GW.AtlasRegularity.SmoothOrientChart.Banach.Sol.Core.NhdsIndex

namespace ImplicitAtlas.Impl.Full.GW.CokernelComparison

variable {g n : ℕ} {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V]
  {X : Type} [TopologicalSpace X] [ChartedSpace V X] {W : ClosedSymplectic V X}
  {atlas : ThickeningAtlas} {J : TameJ W} {β : H₂ X}

set_option maxHeartbeats 800000 in
/-- Comparing `sobolevOp M c M.H 6 2` with the vertical linearization `Du` of a `W^{6,2}` chart `f₆`
on the SAME cover `M₆.H = M.H`: the difference is zero-order, hence compact, yielding a
finite-dimensional cokernel for `sobolevOp M c M.H 6 2`. -/
theorem finite_cokernel_k6_of_sameCover (hHol : atlas.Holomorphic) (a : StableMap J β g n)
    {k₀ : ℕ} {p₀ : ℝ} (M : Vertical.Model (unthickened (atlas := atlas) a) k₀ p₀)
    (c : Vertical.Coordinates M)
    (M₆ : Vertical.Model (unthickened (atlas := atlas) a) 6 2) (f₆ : Vertical.Chart M₆)
    (hH : M₆.H = M.H) :
    FiniteDimensional ℝ
      (FormBanach M.H 6 2 (admissible_isSobolevExponent admissible_six_two) ⧸
        LinearMap.range (sobolevOp M c M.H 6 2 admissible_six_two).toLinearMap) := by
  classical
  rcases M₆ with ⟨order₆, H₆, U₆, E₆, coeff₆, Y₆, ξ₆, η₆, source₆, target₆, snorm₆, tnorm₆⟩
  dsimp only at hH; subst hH
  let M₆ : Vertical.Model (unthickened (atlas := atlas) a) 6 2 :=
    { order := order₆, H := M.H, U := U₆, E := E₆, coeff := coeff₆, Y := Y₆,
      ξ := ξ₆, η := η₆, source := source₆, target := target₆, snorm := snorm₆, tnorm := tnorm₆ }
  letI := M₆.un; letI := M₆.us; letI := M₆.uc
  letI := M₆.yn; letI := M₆.ys; letI := M₆.yc
  have hp := admissible_isSobolevExponent admissible_six_two
  let eU := modelSourceEquiv M₆
  let eY := modelTargetEquiv M₆
  let S : M₆.U →L[ℝ] M₆.Y :=
    eY.symm.toContinuousLinearMap.comp
      ((sobolevOp M c M.H 6 2 admissible_six_two).comp eU.symm.toContinuousLinearMap)
  let Du : M₆.U →L[ℝ] M₆.Y :=
    (fderiv ℝ f₆.F f₆.center).comp (ContinuousLinearMap.inl ℝ M₆.U M₆.E)
  have hDu_fred : fredholmCondition Du := chart_vertical_fredholm hHol M₆ f₆
  -- Step 1: Zero-order `W^{5,2}` bound on `(S - Du) u` for every smooth `u : M₆.U`.
  have hcomp_bd : ∀ (l : Fin 2) (ic : Fin M.H.count) (j : Fin M.H.dim),
      ∃ C_c : ℝ, 0 ≤ C_c ∧ ∀ (w : Directions (unthickened (atlas := atlas) a))
        (hw : SmoothDirection (unthickened (atlas := atlas) a) w),
        let u := eU (sourceBanachMk M.H 6 2 admissible_six_two w (smoothDirection_sobolev hw M.H 6 (by norm_num)))
        chartSobolevNorm (M.H.core ic) 5 2 (M.H.target (M₆.η ((S - Du) u)) l ic j) ≤
          C_c * M.H.norm 5 2 (M.H.source (M₆.ξ u)) := by
    intro l ic j
    have hD : IsOpen (chartDomain M.H ic) := isOpen_chartDomain M.H ic
    have hrc : IsChartRelCompact (M.H.core ic) (chartDomain M.H ic) := core_relCompact_chartDomain M.H ic
    have hsub : M.H.core ic ⊆ chartDomain M.H ic := fun y hy => hrc.2 (subset_closure hy)
    choose C0 hC0 hbd0 using fun j' : Fin M.H.dim =>
      scalar_mul_sobolev_bound hD (M.H.isOpen ic) hrc 5 hp
        (fun y => dbarLinA M c ic l j j' y - dbarLinA M₆ f₆.toCoordinates ic l j j' y)
        (fun r => (contDiffOn_dbarLinA M c ic l j j' r).sub (contDiffOn_dbarLinA M₆ f₆.toCoordinates ic l j j' r))
    refine ⟨∑ j' : Fin M.H.dim, C0 j', Finset.sum_nonneg fun j' _ => (hC0 j').le, fun w hw => ?_⟩
    intro u
    have hu_symm : eU.symm u =
        sourceBanachMk M.H 6 2 admissible_six_two w (smoothDirection_sobolev hw M.H 6 (by norm_num)) :=
      eU.symm_apply_apply _
    have hξu : M₆.ξ u = w := by
      have h1 := modelSourceEquiv_symm_val M₆ u
      rw [hu_symm] at h1; exact h1.symm
    have hS_ae : M.H.target (M₆.η (S u)) l ic j =ᵐ[volume.restrict (M.H.core ic)]
        M.H.target (linearizedDbar c w) l ic j := by
      have h1 : eY (S u) = toFormBanach M.H 6 hp (linearizedDbar c w)
          (smoothForm_sobolev (linearizedDbar_smoothForm M c hw) M.H 6 (by norm_num)) := by
        change eY (eY.symm (sobolevOp M c M.H 6 2 admissible_six_two (eU.symm u))) = _
        rw [eY.apply_symm_apply, hu_symm]
        exact sobolevOp_smooth M c M.H 6 2 admissible_six_two hw
      have h2 := congrFun (congrArg Subtype.val h1) (l, ic, j)
      have hS_sob : SobolevForm M.H 6 2 (M₆.η (S u)) :=
        let h := (M₆.target (M₆.η (S u))).1 ⟨S u, rfl⟩; ⟨h.1, fun l' i' j' => (h.2 l' i' j').1⟩
      exact (toChartW_eq_iff (hS_sob.2 l ic j)
        ((smoothForm_sobolev (linearizedDbar_smoothForm M c hw) M.H 6 (by norm_num)).2 l ic j)).1 h2
    have hdiff_ae : M.H.target (M₆.η ((S - Du) u)) l ic j =ᵐ[volume.restrict (M.H.core ic)]
        fun y => ∑ j' : Fin M.H.dim,
          (dbarLinA M c ic l j j' y - dbarLinA M₆ f₆.toCoordinates ic l j j' y) *
            M.H.source (M₆.ξ u) ic j' y := by
      filter_upwards [ae_restrict_mem (M.H.isOpen ic).measurableSet, hS_ae] with y hy hSy
      have hlin := linearizedDbar_target M c hw ic l j (hsub hy)
      have hfder := target_fderiv_eq M₆ f₆ u l ic j hy (fun i => i.elim)
      simp only [Finset.univ_eq_empty, Finset.sum_empty, add_zero] at hfder
      have hfder' : M.H.target (M₆.η (Du u)) l ic j y = _ := hfder
      have hsub_t : M.H.target (M₆.η ((S - Du) u)) l ic j y =
          M.H.target (M₆.η (S u)) l ic j y - M.H.target (M₆.η (Du u)) l ic j y := by
        simp only [ContinuousLinearMap.sub_apply, map_sub, Cover.target, Cover.components, Pi.sub_apply]
      rw [hsub_t, hSy, hlin, hfder']
      unfold linFormula
      rw [hξu]
      have hJD : jDomChart M₆ ic l y = jDomChart M ic l y := rfl
      have hJM : jMat M₆ ic y = jMat M ic y := rfl
      rw [hJD, hJM]
      change _ = ∑ j' : Fin M.H.dim,
        (dbarLinA M c ic l j j' y - dbarLinA M₆ f₆.toCoordinates ic l j j' y) * M.H.source w ic j' y
      simp only [sub_mul, Finset.sum_sub_distrib]; ring
    have hsrc5 : ∀ j' : Fin M.H.dim,
        IsChartSobolev (M.H.core ic) 5 2 (M.H.source (M₆.ξ u) ic j') ∧
        chartSobolevNorm (M.H.core ic) 5 2 (M.H.source (M₆.ξ u) ic j') ≤
          M.H.norm 5 2 (M.H.source (M₆.ξ u)) := fun j' => by
      have hs6 : IsChartSobolev (M.H.core ic) 6 2 (M.H.source (M₆.ξ u) ic j') := by
        have h := ((M₆.source (M₆.ξ u)).1 ⟨u, rfl⟩ ic j').1; rwa [ofReal_two] at h
      refine ⟨isChartSobolev_of_le (by omega) hs6, ?_⟩
      unfold Cover.norm; rw [ofReal_two]
      exact (Finset.single_le_sum (f := fun j₁ => chartSobolevNorm (M.H.core ic) 5 2 (M.H.source (M₆.ξ u) ic j₁))
        (fun _ _ => ENNReal.toReal_nonneg) (Finset.mem_univ j')).trans
        (Finset.single_le_sum (f := fun i₁ => ∑ j₁, chartSobolevNorm (M.H.core i₁) 5 2 (M.H.source (M₆.ξ u) i₁ j₁))
          (fun _ _ => Finset.sum_nonneg fun _ _ => ENNReal.toReal_nonneg) (Finset.mem_univ ic))
    have hterm : ∀ j' : Fin M.H.dim,
        IsChartSobolev (M.H.core ic) 5 2 (fun y =>
          (dbarLinA M c ic l j j' y - dbarLinA M₆ f₆.toCoordinates ic l j j' y) * M.H.source (M₆.ξ u) ic j' y) ∧
        chartSobolevNorm (M.H.core ic) 5 2 (fun y =>
          (dbarLinA M c ic l j j' y - dbarLinA M₆ f₆.toCoordinates ic l j j' y) * M.H.source (M₆.ξ u) ic j' y) ≤
          C0 j' * M.H.norm 5 2 (M.H.source (M₆.ξ u)) := fun j' => by
      have h1 := hbd0 j' (M.H.source (M₆.ξ u) ic j') (by rw [ofReal_two]; exact (hsrc5 j').1)
      rw [ofReal_two] at h1
      exact ⟨h1.1, h1.2.trans (mul_le_mul_of_nonneg_left (hsrc5 j').2 (hC0 j').le)⟩
    have hsum_gen : ∀ s : Finset (Fin M.H.dim),
        IsChartSobolev (M.H.core ic) 5 2 (fun y => ∑ j' ∈ s,
          (dbarLinA M c ic l j j' y - dbarLinA M₆ f₆.toCoordinates ic l j j' y) * M.H.source (M₆.ξ u) ic j' y) ∧
        chartSobolevNorm (M.H.core ic) 5 2 (fun y => ∑ j' ∈ s,
          (dbarLinA M c ic l j j' y - dbarLinA M₆ f₆.toCoordinates ic l j j' y) * M.H.source (M₆.ξ u) ic j' y) ≤
          (∑ j' ∈ s, C0 j') * M.H.norm 5 2 (M.H.source (M₆.ξ u)) := fun s => by
      induction s using Finset.induction_on with
      | empty =>
        simp only [Finset.sum_empty, zero_mul]
        exact ⟨⟨_, zeroJet _ _ _⟩, le_of_eq (chartNorm_zero (M.H.core ic) (M.H.isOpen ic) 5 2 isSobolevExponent_two)⟩
      | @insert j₀ s hj₀ ih =>
        have heq : (fun y => ∑ j' ∈ insert j₀ s,
            (dbarLinA M c ic l j j' y - dbarLinA M₆ f₆.toCoordinates ic l j j' y) * M.H.source (M₆.ξ u) ic j' y) =
            fun y => (dbarLinA M c ic l j j₀ y - dbarLinA M₆ f₆.toCoordinates ic l j j₀ y) * M.H.source (M₆.ξ u) ic j₀ y +
              ∑ j' ∈ s, (dbarLinA M c ic l j j' y - dbarLinA M₆ f₆.toCoordinates ic l j j' y) * M.H.source (M₆.ξ u) ic j' y :=
          funext fun y => Finset.sum_insert hj₀
        rw [heq, Finset.sum_insert hj₀, add_mul]
        obtain ⟨G₁, hG₁⟩ := (hterm j₀).1; obtain ⟨G₂, hG₂⟩ := ih.1
        exact ⟨⟨_, addJet (M.H.core ic) (M.H.isOpen ic) 5 2 isSobolevExponent_two _ _ G₁ G₂ hG₁ hG₂⟩,
          (chartNorm_add_le (M.H.core ic) (M.H.isOpen ic) 5 2 isSobolevExponent_two _ _ (hterm j₀).1 ih.1).trans
            (add_le_add (hterm j₀).2 ih.2)⟩
    have htgt_sob : IsChartSobolev (M.H.core ic) 5 2 (M.H.target (M₆.η ((S - Du) u)) l ic j) := by
      have h := (((M₆.target (M₆.η ((S - Du) u))).1 ⟨(S - Du) u, rfl⟩).2 l ic j).1
      rwa [ofReal_two] at h
    rw [(chartCalculus.1 (M.H.core ic) (M.H.isOpen ic) 5 2 isSobolevExponent_two _ _ hdiff_ae htgt_sob).2.2]
    exact (hsum_gen Finset.univ).2
  choose C_c hCc hbd_c using hcomp_bd
  let C_tot : ℝ := ∑ l : Fin 2, ∑ ic : Fin M.H.count, ∑ j : Fin M.H.dim, C_c l ic j
  have hCtot_nn : 0 ≤ C_tot := Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => hCc _ _ _
  have hbd_smooth : ∀ (w : Directions (unthickened (atlas := atlas) a))
      (hw : SmoothDirection (unthickened (atlas := atlas) a) w),
      let u := eU (sourceBanachMk M.H 6 2 admissible_six_two w (smoothDirection_sobolev hw M.H 6 (by norm_num)))
      ‖(S - Du) u‖ ≤ C_tot * M.H.norm 5 2 (M.H.source (M₆.ξ u)) := fun w hw => by
    intro u
    rw [M₆.tnorm ((S - Du) u)]
    have hsum : ∑ l : Fin 2, M.H.norm 5 2 (M.H.target (M₆.η ((S - Du) u)) l) ≤
        ∑ l : Fin 2, ∑ ic : Fin M.H.count, ∑ j : Fin M.H.dim,
          C_c l ic j * M.H.norm 5 2 (M.H.source (M₆.ξ u)) :=
      Finset.sum_le_sum fun l _ => Finset.sum_le_sum fun ic _ => Finset.sum_le_sum fun j _ => by
        rw [ofReal_two]; exact hbd_c l ic j w hw
    exact hsum.trans (le_of_eq (by simp only [← Finset.sum_mul]; rfl))
  -- Step 2: Extend the `W^{5,2}` bound to all `u : M₆.U` by density of smooth directions.
  have hbd_all : ∀ u : M₆.U, ‖(S - Du) u‖ ≤ C_tot * M.H.norm 5 2 (M.H.source (M₆.ξ u)) := by
    intro u
    refine le_of_forall_pos_le_add fun ε hε => ?_
    set K : ℝ := ‖S - Du‖ + C_tot + 1
    have hK : 0 < K := by positivity
    obtain ⟨w, hw, hclose⟩ := smooth_dense_direction M.H 6 admissible_six_two
      ((M₆.source (M₆.ξ u)).1 ⟨u, rfl⟩) (div_pos hε hK)
    let uw : M₆.U := eU (sourceBanachMk M.H 6 2 admissible_six_two w (smoothDirection_sobolev hw M.H 6 (by norm_num)))
    have hξuw : M₆.ξ uw = w := by
      have h1 := modelSourceEquiv_symm_val M₆ uw; rw [eU.symm_apply_apply] at h1; exact h1.symm
    have hdu : ‖u - uw‖ < ε / K := by
      rw [norm_sub_rev, M₆.snorm (uw - u), map_sub, hξuw]; exact hclose
    have h5_sub : M.H.norm 5 2 (M.H.source (M₆.ξ (uw - u))) ≤ ‖u - uw‖ := by
      rw [norm_sub_rev, M₆.snorm (uw - u)]
      exact Finset.sum_le_sum fun ic _ => Finset.sum_le_sum fun j _ =>
        (chartSobolevNorm_le_of_order_le (M.H.isOpen ic) (by omega) hp
          ((M₆.source (M₆.ξ (uw - u))).1 ⟨uw - u, rfl⟩ ic j).1).2
    have h5_tri : M.H.norm 5 2 (M.H.source (M₆.ξ uw)) ≤
        M.H.norm 5 2 (M.H.source (M₆.ξ u)) + M.H.norm 5 2 (M.H.source (M₆.ξ (uw - u))) := by
      unfold Cover.norm; rw [← Finset.sum_add_distrib]
      refine Finset.sum_le_sum fun ic _ => ?_
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_le_sum fun j _ => ?_
      have heq : M.H.source (M₆.ξ uw) ic j =
          fun y => M.H.source (M₆.ξ u) ic j y + M.H.source (M₆.ξ (uw - u)) ic j y := funext fun y => by
        rw [show M₆.ξ uw = M₆.ξ u + M₆.ξ (uw - u) by rw [← map_add, add_sub_cancel]]
        exact components_add M.H _ _ ic j y
      rw [heq]
      exact chartNorm_add_le (M.H.core ic) (M.H.isOpen ic) 5 (ENNReal.ofReal 2) hp _ _
        (chartSobolevNorm_le_of_order_le (M.H.isOpen ic) (by omega) hp
          ((M₆.source (M₆.ξ u)).1 ⟨u, rfl⟩ ic j).1).1
        (chartSobolevNorm_le_of_order_le (M.H.isOpen ic) (by omega) hp
          ((M₆.source (M₆.ξ (uw - u))).1 ⟨uw - u, rfl⟩ ic j).1).1
    have htri : ‖(S - Du) u‖ ≤ ‖(S - Du) (u - uw)‖ + ‖(S - Du) uw‖ := by
      have h1 : (S - Du) u = (S - Du) (u - uw) + (S - Du) uw := by rw [← map_add, sub_add_cancel]
      rw [h1]; exact norm_add_le _ _
    have h1 := ((S - Du).le_opNorm (u - uw)).trans (mul_le_mul_of_nonneg_left hdu.le (norm_nonneg _))
    have h2 := (hbd_smooth w hw).trans (mul_le_mul_of_nonneg_left (h5_tri.trans (add_le_add_left (h5_sub.trans hdu.le) _)) hCtot_nn)
    have h3 : (‖S - Du‖ + C_tot) * (ε / K) ≤ ε := by
      have hle : ‖S - Du‖ + C_tot ≤ K := by dsimp only [K]; linarith
      calc (‖S - Du‖ + C_tot) * (ε / K) ≤ K * (ε / K) := mul_le_mul_of_nonneg_right hle (div_nonneg hε.le hK.le)
        _ = ε := mul_div_cancel₀ ε hK.ne'
    linarith
  -- Step 3: Compactness of `S - Du`, Fredholmness of `S`, and finite-dimensional cokernel of `sobolevOp`.
  letI : IsManifold 𝓘(ℝ, V) ∞ X := J.ac.manifold
  letI : FiniteDimensional ℝ V := J.ac.finite
  have hK : IsCompactOperator (fun u : M₆.U => (S - Du) u) :=
    compact_diff_isCompact M₆ (S - Du) ⟨C_tot, hCtot_nn, hbd_all⟩ (model_rellich M₆)
  have hS_fred : fredholmCondition S := by
    have h := (CompactFredholm.Stability.compact_stable Du (S - Du) hDu_fred hK).1
    rwa [add_sub_cancel] at h
  exact finite_cokernel_of_conj (sobolevOp M c M.H 6 2 admissible_six_two) eU eY hS_fred.2.2

/-- Finite-dimensional cokernel of `sobolevOp M c M.H 6 2` for any vertical model `M` and
coordinates `c` at `unthickened a`. -/
theorem finite_cokernel_k6 (hHol : atlas.Holomorphic) (a : StableMap J β g n)
    {k₀ : ℕ} {p₀ : ℝ} (M : Vertical.Model (unthickened (atlas := atlas) a) k₀ p₀)
    (c : Vertical.Coordinates M) :
    FiniteDimensional ℝ
      (FormBanach M.H 6 2 (admissible_isSobolevExponent admissible_six_two) ⧸
        LinearMap.range (sobolevOp M c M.H 6 2 admissible_six_two).toLinearMap) := by
  obtain ⟨M₆, hH, ⟨f₆⟩⟩ := exists_chart_with_cover hHol a M.H
  exact finite_cokernel_k6_of_sameCover hHol a M c M₆ f₆ hH

end ImplicitAtlas.Impl.Full.GW.CokernelComparison

end
