import ImplicitAtlas.Impl.Full.GW.AtlasRegularity.GeometricFamily.Fibres.Spaces.Sobolev.CylShift

/-!
# Uniform Interior Cylinder Sobolev Bounds and Seam Symmetry

Proves uniform-in-region `C^{k-2}` interior exponential decay bounds on `CylinderRegion.strip`
from `HasPieceNormSq`, together with `seam` point-reflection derivative symmetry.
-/

set_option maxHeartbeats 800000

noncomputable section
open scoped Manifold ContDiff BigOperators
open ImplicitAtlas.Full ImplicitAtlas.Full.GW ImplicitAtlas.Full.GW.Vertical
open ImplicitAtlas.Full.GW.AtlasRegularityStages ImplicitAtlas.Full.GW.AtlasFamily
open ImplicitAtlas.Full.GW.AtlasFamilyFibres
open ImplicitAtlas.Impl.Full.GW.AtlasRegularity.GeometricFamily.Fibres.Insert
open MeasureTheory Set Topology Filter AN EL DM

namespace ImplicitAtlas.Impl.Full.GW.AtlasRegularity.GeometricFamily.Fibres.Spaces.Sobolev

/-! ### 1. Main uniform interior cylinder Sobolev bound -/

theorem cyl_interior_sobolev_bound {ι : Type*} [Fintype ι]
    (k : ℕ) (hk : 3 ≤ k) (δ : ℝ) (hδ0 : 0 < δ) :
    ∃ C : ℝ, 0 < C ∧ ∀ (reg : CylinderRegion) (f : PlaneCoord → ι → ℝ)
      (c : ι → ℝ) (s : ℝ),
      ContinuousOn f reg.strip →
      IsPeriodicIn reg f →
      HasPieceNormSq reg 0 k δ c f s →
      ∀ y : PlaneCoord, Metric.ball y (1 / 16 : ℝ) ⊆ reg.strip →
        ContDiffOn ℝ ((k - 2 : ℕ) : WithTop ℕ∞) (fun z => f z - c)
          (Metric.ball y (1 / 16 : ℝ)) ∧
        ∀ l : ℕ, l + 2 ≤ k →
          ‖iteratedFDeriv ℝ l (fun z => f z - c) y‖ ≤
            C * Real.exp (-δ * reg.distance y) * Real.sqrt s := by
  have hrel : IsChartRelCompact (Metric.ball (0 : PlaneCoord) (1 / 32 : ℝ))
      (Metric.ball (0 : PlaneCoord) (1 / 16 : ℝ)) :=
    ⟨(isCompact_closedBall (0 : PlaneCoord) (1 / 32 : ℝ)).of_isClosed_subset
      isClosed_closure Metric.closure_ball_subset_closedBall,
      Metric.closure_ball_subset_closedBall.trans (Metric.closedBall_subset_ball (by norm_num))⟩
  obtain ⟨C₀, hC₀, hloc⟩ := local_sobolev_vec_bound (ι := ι)
    (Metric.ball (0 : PlaneCoord) (1 / 16 : ℝ)) (Metric.ball (0 : PlaneCoord) (1 / 32 : ℝ))
    Metric.isOpen_ball Metric.isOpen_ball hrel k hk
  let C := C₀ * Real.sqrt (3 * Real.exp (δ / 8))
  have hC : 0 < C := mul_pos hC₀ (Real.sqrt_pos.mpr (by positivity))
  refine ⟨C, hC, fun reg f c s hcont hper ⟨G, hG, hwf, hs⟩ y hball => ?_⟩
  let h : PlaneCoord → ι → ℝ := fun z => f z - c
  let G' : List (Fin 2) → PlaneCoord → ι → ℝ := fun w z => if w = [] then f z - c else G w z
  have hG' : HasCovJet reg.strip 0 k h G' := hasCovJet_sub_const reg.isOpen_strip hG c
  have hmap : ∀ u ∈ Metric.ball (0 : PlaneCoord) (1 / 16 : ℝ), y + u ∈ reg.strip := by
    intro u hu
    refine hball ?_
    simpa [Metric.mem_ball, dist_eq_norm] using hu
  have hcont_s : ContinuousOn (fun u => h (y + u)) (Metric.ball (0 : PlaneCoord) (1 / 16 : ℝ)) :=
    (hcont.sub continuousOn_const).comp (continuous_const.add continuous_id).continuousOn hmap
  have hG_s : HasCovJet (Metric.ball (0 : PlaneCoord) (1 / 16 : ℝ)) 0 k
      (fun u => h (y + u)) (fun w u => G' w (y + u)) :=
    hasCovJet_comp_add_left Metric.isOpen_ball reg.isOpen_strip y hmap hG'
  obtain ⟨hint_ball, hval_ball⟩ := strip_ball_integral_bound hδ0 hper hG hwf hs y hball
  let E : PlaneCoord → ℝ := fun z => ∑ j ∈ Finset.range (k + 1), (pieceJets c f G z j) ^ 2
  have hmp : MeasurePreserving (Homeomorph.addLeft y) volume volume :=
    measurePreserving_add_left volume y
  have hpre_eq : (Homeomorph.addLeft y) ⁻¹' Metric.ball y (1 / 16 : ℝ) =
      Metric.ball (0 : PlaneCoord) (1 / 16 : ℝ) := by
    ext u; simp [Metric.mem_ball, dist_eq_norm]
  have hpj_eq : (fun u => ∑ j ∈ Finset.range (k + 1),
      (pieceJets 0 (fun z => h (y + z)) (fun w z => G' w (y + z)) u j) ^ 2) =
      E ∘ Homeomorph.addLeft y := by
    funext u
    show (∑ j ∈ Finset.range (k + 1),
      (pieceJets 0 (fun z => h (y + z)) (fun w z => G' w (y + z)) u j) ^ 2) =
      ∑ j ∈ Finset.range (k + 1), (pieceJets c f G (y + u) j) ^ 2
    refine Finset.sum_congr rfl fun j _ => ?_
    have h1 := pieceJets_sub_const_eq c f G (y + u) j
    cases j <;> simp [pieceJets, covTensorNormSq, h, G'] at h1 ⊢
  have hint_s : IntegrableOn (fun u => ∑ j ∈ Finset.range (k + 1),
      (pieceJets 0 (fun z => h (y + z)) (fun w z => G' w (y + z)) u j) ^ 2)
      (Metric.ball (0 : PlaneCoord) (1 / 16 : ℝ)) volume := by
    rw [hpj_eq, ← hpre_eq]
    exact (hmp.integrableOn_comp_preimage (Homeomorph.addLeft y).measurableEmbedding).mpr hint_ball
  obtain ⟨hcd_s, hbd_s⟩ := hloc (fun u => h (y + u)) (fun w u => G' w (y + u)) hcont_s hG_s hint_s
  have hcd_y : ContDiffOn ℝ ((k - 2 : ℕ) : WithTop ℕ∞) h (Metric.ball y (1 / 16 : ℝ)) := by
    have hsub_map : Set.MapsTo (fun z : PlaneCoord => z - y)
        (Metric.ball y (1 / 16 : ℝ)) (Metric.ball (0 : PlaneCoord) (1 / 16 : ℝ)) := by
      intro z hz; simpa [Metric.mem_ball, dist_eq_norm] using hz
    have hsub : ContDiffOn ℝ ((k - 2 : ℕ) : WithTop ℕ∞) (fun z : PlaneCoord => z - y)
        (Metric.ball y (1 / 16 : ℝ)) := contDiffOn_id.sub contDiffOn_const
    exact (hcd_s.comp hsub hsub_map).congr fun z _ => by simp
  refine ⟨hcd_y, fun l hl => ?_⟩
  have h0_mem : (0 : PlaneCoord) ∈ closure (Metric.ball (0 : PlaneCoord) (1 / 32 : ℝ)) :=
    subset_closure (Metric.mem_ball_self (by norm_num))
  have hle0 := hbd_s 0 h0_mem l hl
  rw [iteratedFDeriv_comp_add_left l h y 0, add_zero] at hle0
  have hint_eq : (∫ u in Metric.ball (0 : PlaneCoord) (1 / 16 : ℝ),
      ∑ j ∈ Finset.range (k + 1),
        (pieceJets 0 (fun z => h (y + z)) (fun w z => G' w (y + z)) u j) ^ 2) =
      ∫ z in Metric.ball y (1 / 16 : ℝ), E z := by
    rw [hpj_eq, ← hpre_eq]
    exact hmp.setIntegral_preimage_emb (Homeomorph.addLeft y).measurableEmbedding E _
  rw [hint_eq] at hle0
  have hs_nn : 0 ≤ s := by
    have hE_nn : ∀ z, 0 ≤ E z := fun z => Finset.sum_nonneg fun _ _ => sq_nonneg _
    rw [hs]
    exact add_nonneg (Finset.sum_nonneg fun _ _ => sq_nonneg _)
      (integral_nonneg fun z => mul_nonneg (hE_nn z) (Real.exp_pos _).le)
  have hsqrt : Real.sqrt (∫ z in Metric.ball y (1 / 16 : ℝ), E z) ≤
      Real.sqrt (3 * Real.exp (δ / 8)) * Real.exp (-δ * reg.distance y) * Real.sqrt s := by
    calc Real.sqrt (∫ z in Metric.ball y (1 / 16 : ℝ), E z)
        ≤ Real.sqrt (3 * Real.exp (δ / 8) * Real.exp (-2 * δ * reg.distance y) * s) :=
          Real.sqrt_le_sqrt hval_ball
      _ = Real.sqrt (3 * Real.exp (δ / 8)) *
            Real.sqrt (Real.exp (-2 * δ * reg.distance y)) * Real.sqrt s := by
          rw [Real.sqrt_mul (by positivity), Real.sqrt_mul (by positivity)]
      _ = Real.sqrt (3 * Real.exp (δ / 8)) * Real.exp (-δ * reg.distance y) * Real.sqrt s := by
          congr 2
          rw [show -2 * δ * reg.distance y = (-δ * reg.distance y) + (-δ * reg.distance y) by ring,
            Real.exp_add, Real.sqrt_mul_self (Real.exp_pos _).le]
  calc ‖iteratedFDeriv ℝ l h y‖
      ≤ C₀ * Real.sqrt (∫ z in Metric.ball y (1 / 16 : ℝ), E z) := hle0
    _ ≤ C₀ * (Real.sqrt (3 * Real.exp (δ / 8)) * Real.exp (-δ * reg.distance y) * Real.sqrt s) :=
        mul_le_mul_of_nonneg_left hsqrt hC₀.le
    _ = C * Real.exp (-δ * reg.distance y) * Real.sqrt s := by dsimp only [C]; ring

/-! ### 2. Seam point-reflection symmetry for `iteratedFDeriv` -/

lemma fderiv_comp_sub_left {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    (h : PlaneCoord → F) (s₀ y : PlaneCoord) :
    fderiv ℝ (fun z => h (s₀ - z)) y = -fderiv ℝ h (s₀ - y) := by
  by_cases hd : DifferentiableAt ℝ h (s₀ - y)
  · have hsub : HasFDerivAt (fun z : PlaneCoord => s₀ - z)
        (-ContinuousLinearMap.id ℝ PlaneCoord) y := by
      simpa using (hasFDerivAt_const (𝕜 := ℝ) s₀ y).sub (hasFDerivAt_id (𝕜 := ℝ) y)
    have hcomp := (hd.hasFDerivAt.comp y hsub).fderiv
    simpa [ContinuousLinearMap.comp_neg] using hcomp
  · have hnd : ¬ DifferentiableAt ℝ (fun z => h (s₀ - z)) y := by
      intro h'
      have hsub : DifferentiableAt ℝ (fun z : PlaneCoord => s₀ - z) (s₀ - y) :=
        (differentiableAt_const s₀).sub differentiableAt_id
      have h'' : DifferentiableAt ℝ (fun z => h (s₀ - z)) (s₀ - (s₀ - y)) := by
        simpa [sub_sub_cancel] using h'
      have hc := h''.comp (s₀ - y) hsub
      exact hd (by simpa [Function.comp_def, sub_sub_cancel] using hc)
    rw [fderiv_zero_of_not_differentiableAt hd, fderiv_zero_of_not_differentiableAt hnd, neg_zero]

lemma iteratedFDeriv_comp_sub_left {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] :
    ∀ (l : ℕ) (f : PlaneCoord → F) (s₀ y : PlaneCoord),
      iteratedFDeriv ℝ l (fun z => f (s₀ - z)) y =
        (-1 : ℝ) ^ l • iteratedFDeriv ℝ l f (s₀ - y)
  | 0, f, s₀, y => by ext v; simp [iteratedFDeriv_zero_apply]
  | l + 1, f, s₀, y => by
    have hfun : iteratedFDeriv ℝ l (fun z => f (s₀ - z)) =
        fun z => (-1 : ℝ) ^ l • iteratedFDeriv ℝ l f (s₀ - z) := by
      funext z; exact iteratedFDeriv_comp_sub_left l f s₀ z
    rw [iteratedFDeriv_succ_eq_comp_left, iteratedFDeriv_succ_eq_comp_left]
    simp only [Function.comp_apply, hfun]
    rcases Nat.even_or_odd l with ⟨m, hm⟩ | ⟨m, hm⟩
    · have h1 : (-1 : ℝ) ^ l = 1 := by rw [hm, ← two_mul, pow_mul]; norm_num
      have h2 : (-1 : ℝ) ^ (l + 1) = -1 := by rw [pow_succ, h1]; ring
      rw [h1, h2]
      simp only [one_smul, neg_one_smul, fderiv_comp_sub_left]
      exact ((continuousMultilinearCurryLeftEquiv ℝ (fun _ : Fin (l + 1) => PlaneCoord) F).symm
        ).toLinearMap.map_neg _
    · have h1 : (-1 : ℝ) ^ l = -1 := by rw [hm, pow_succ, pow_mul]; norm_num
      have h2 : (-1 : ℝ) ^ (l + 1) = 1 := by rw [pow_succ, h1]; ring
      rw [h1, h2]
      simp only [one_smul, neg_one_smul, fderiv_neg, fderiv_comp_sub_left, neg_neg]

lemma norm_iteratedFDeriv_comp_seam {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    (a : ℂ) (f : PlaneCoord → F) (y : PlaneCoord) (l : ℕ) :
    ‖iteratedFDeriv ℝ l (fun z => f (seam a z)) y‖ = ‖iteratedFDeriv ℝ l f (seam a y)‖ := by
  let s₀ : PlaneCoord := !₂[twist a, 6 * length a]
  have hseam : ∀ z, seam a z = s₀ - z := by
    intro z; ext i; fin_cases i <;> simp [s₀, seam, plane]
  have heq : (fun z => f (seam a z)) = fun z => f (s₀ - z) := by
    funext z; rw [hseam]
  rw [heq, hseam y, iteratedFDeriv_comp_sub_left, norm_smul, Real.norm_eq_abs, abs_pow,
    abs_neg, abs_one, one_pow, one_mul]

lemma distance_bubbleNeck_seam (a : ℂ) (y : PlaneCoord) :
    (PieceKind.bubbleNeck (length a)).region.distance (seam a y) =
      (PieceKind.bubbleNeck (length a)).region.distance y := by
  change min ((seam a y) 1 - 0) (6 * length a - (seam a y) 1) =
    min (y 1 - 0) (6 * length a - y 1)
  have hy1 : (seam a y) 1 = 6 * length a - y 1 := by simp [seam, plane]
  rw [hy1, sub_zero, sub_zero, sub_sub_cancel]
  exact min_comm _ _

end ImplicitAtlas.Impl.Full.GW.AtlasRegularity.GeometricFamily.Fibres.Spaces.Sobolev
