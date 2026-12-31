import Mathlib
import ImplicitAtlas.Impl.Full.GW.AtlasRegularity.GeometricFamily.Residual.Small.TransportSmooth
import ImplicitAtlas.Impl.Full.GW.AtlasRegularity.GeometricFamily.Residual.Small.CutoffBounds
import ImplicitAtlas.Impl.Full.GW.AtlasRegularity.GeometricFamily.Residual.Small.OldDecay

/-!
# Half-Neck Smooth Matrix & Remainder Bounds (`HalfNeckPrep`)

Defines `flatLeft`, `matLeft`, `vecLeft` on the left half-neck (`0 ≤ y 1 ≤ 3S`) without piecewise
branches, and proves uniform-in-`S` smoothness, `1`-periodicity, and `partialWord` bounds
(`halfNeck_bounds`) for all sufficiently large `S ≥ S₀`.
-/

noncomputable section

open scoped Manifold ContDiff
open ImplicitAtlas.Full ImplicitAtlas.Full.GW ImplicitAtlas.Full.GW.AtlasFamily
open ImplicitAtlas.Full.AN ImplicitAtlas.Full.EL Set Topology Filter

namespace ImplicitAtlas.Impl.Full.GW.AtlasRegularity.GeometricFamily.Residual.Small

/-- Flattened map on the left half-neck: `χ (S - y 1) • oldPlane g j b y`. -/
def flatLeft {I : Context} (g : G I) (j : Fin g.D.N) (b : Bool) (S : ℝ) (y : PlaneCoord) : I.V :=
  g.blend.χ (S - y 1) • oldPlane g j b y

/-- Smooth transport-cutoff matrix on the left half-neck. -/
def matLeft {I : Context} (g : G I) (j : Fin g.D.N) (b : Bool) (S : ℝ)
    (y : PlaneCoord) (i l : G.UnitFrame (I := I)) : ℝ :=
  (1 - g.blend.χ (y 1 - S)) * transportMat g j (oldPlane g j b y, flatLeft g j b S y) i l

/-- Smooth constant-transport remainder vector on the left half-neck. -/
def vecLeft {I : Context} (g : G I) (j : Fin g.D.N) (b : Bool) (v_n : I.R) (S : ℝ)
    (y : PlaneCoord) (i : G.UnitFrame (I := I)) : ℝ :=
  (1 - g.blend.χ (y 1 - S)) *
    ((∑ l : G.UnitFrame (I := I),
      transportMat g j (oldPlane g j b y, flatLeft g j b S y) i l * v_n l) - v_n i)

lemma partialWord_prod_open {E₁ E₂ : Type*} [NormedAddCommGroup E₁] [NormedSpace ℝ E₁]
    [NormedAddCommGroup E₂] [NormedSpace ℝ E₂] {U : Set PlaneCoord} (hU : IsOpen U)
    {f₁ : PlaneCoord → E₁} {f₂ : PlaneCoord → E₂}
    (hf₁ : ContDiffOn ℝ ∞ f₁ U) (hf₂ : ContDiffOn ℝ ∞ f₂ U) (w : List (Fin 2)) :
    ∀ y ∈ U, partialWord w (fun z => (f₁ z, f₂ z)) y = (partialWord w f₁ y, partialWord w f₂ y) := by
  induction w with
  | nil => intro y _; rfl
  | cons d w ih =>
    intro y hy
    have hev : partialWord w (fun z => (f₁ z, f₂ z)) =ᶠ[𝓝 y]
        fun z => (partialWord w f₁ z, partialWord w f₂ z) := by
      filter_upwards [hU.mem_nhds hy] with z hz; exact ih z hz
    simp only [partialWord, hev.fderiv_eq]
    have h1 := ((partialWord_contDiffOn_open hU hf₁ w).contDiffAt (hU.mem_nhds hy)).differentiableAt (by simp)
    have h2 := ((partialWord_contDiffOn_open hU hf₂ w).contDiffAt (hU.mem_nhds hy)).differentiableAt (by simp)
    have hprod := (h1.hasFDerivAt.prod h2.hasFDerivAt).fderiv
    rw [hprod]; rfl

lemma partialWord_pi_apply_open {ι : Type} [Fintype ι] {U : Set PlaneCoord} (hU : IsOpen U)
    {f : PlaneCoord → ι → ℝ} (hf : ContDiffOn ℝ ∞ f U) (w : List (Fin 2)) (i : ι) :
    ∀ y ∈ U, partialWord w f y i = partialWord w (fun z => f z i) y := by
  induction w with
  | nil => intro y _; rfl
  | cons d w ih =>
    intro y hy
    have hev : partialWord w (fun z => f z i) =ᶠ[𝓝 y] fun z => partialWord w f z i := by
      filter_upwards [hU.mem_nhds hy] with z hz; exact (ih z hz).symm
    simp only [partialWord, hev.fderiv_eq]
    have h1 := ((partialWord_contDiffOn_open hU hf w).contDiffAt (hU.mem_nhds hy)).differentiableAt (by simp)
    have hp : HasFDerivAt (fun z => partialWord w f z i)
        ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : ι => ℝ) i).comp (fderiv ℝ (partialWord w f) y)) y :=
      (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : ι => ℝ) i).hasFDerivAt.comp y h1.hasFDerivAt
    rw [hp.fderiv]; rfl

lemma oldPlane_mem_source_strip {I : Context} (g : G I) (hg : g.Good) (j : Fin g.D.N) (b : Bool)
    {ε : ℝ} (hε : 0 < ε) (hold_smooth : ContDiffOn ℝ ∞ (oldPlane g j b) {y : PlaneCoord | -ε < y 1})
    (hold_per : ∀ y : PlaneCoord, -ε < y 1 → oldPlane g j b (y + planeDir 0) = oldPlane g j b y) :
    ∃ ε' : ℝ, 0 < ε' ∧ ε' ≤ ε ∧
      ∀ y : PlaneCoord, -ε' < y 1 → (⟨g.node j, oldPlane g j b y⟩ : I.TX) ∈ g.tube.source := by
  letI := I.J.ac.manifold
  have hp0 : (0 : g.D.P) ∈ g.D.Ω := hg.1.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have hpre := hg.2.2.2.2.1.2.2 0 hp0
  have htube := hg.2.2.2.1
  have hnonneg : ∀ y : PlaneCoord, 0 ≤ y 1 → (⟨g.node j, oldPlane g j b y⟩ : I.TX) ∈ g.tube.source := by
    intro y hy
    have hvalid : valid ((0 : g.D.P).1 j) (y 1) := by simpa [valid] using hy
    have hsrc := ((hpre.2.2.2 j).2 b y hvalid).2.1
    have hfl : g.flat 0 j b (y 1, y 0) = oldPlane g j b y := by
      simp [G.flat, oldPlane]
    rwa [hfl] at hsrc
  have hold_per_int : ∀ (m : ℤ) (y : PlaneCoord), -ε < y 1 →
      oldPlane g j b (y + (m : ℝ) • planeDir 0) = oldPlane g j b y := by
    intro m
    have h1 : ∀ (r : ℝ) (y : PlaneCoord), (y + r • planeDir 0) 1 = y 1 := fun r y => by
      simp [planeDir, EuclideanSpace.single_apply]
    induction m using Int.induction_on with
    | hz => intro y _; simp
    | hp n ih =>
      intro y hy
      have hstep : y + (((n : ℤ) + 1 : ℤ) : ℝ) • planeDir 0 =
          (y + ((n : ℤ) : ℝ) • planeDir 0) + planeDir 0 := by
        push_cast; rw [add_smul, one_smul, add_assoc]
      rw [hstep, hold_per _ (by rw [h1]; exact hy), ih y hy]
    | hn n ih =>
      intro y hy
      have hstep : y + (((-(n : ℤ) : ℤ) : ℝ) • planeDir 0) =
          (y + (((-(n : ℤ) - 1 : ℤ) : ℝ) • planeDir 0)) + planeDir 0 := by
        push_cast; rw [sub_smul, one_smul]; abel
      have hprev := hold_per (y + (((-(n : ℤ) - 1 : ℤ) : ℝ) • planeDir 0)) (by rw [h1]; exact hy)
      rw [← hstep, ih y hy] at hprev; exact hprev.symm
  let U₀ : Set PlaneCoord := {y : PlaneCoord | -ε < y 1}
  have hU₀ : IsOpen U₀ :=
    isOpen_lt continuous_const (EuclideanSpace.proj (1 : Fin 2) : PlaneCoord →L[ℝ] ℝ).continuous
  have hmk_cont : Continuous (fun v : I.V => (⟨g.node j, v⟩ : I.TX)) :=
    (contMDiff_tangent_mk_const (g.node j) contDiff_id).continuous
  let W : Set PlaneCoord := {y ∈ U₀ | (⟨g.node j, oldPlane g j b y⟩ : I.TX) ∈ g.tube.source}
  have hW_open : IsOpen W :=
    (hmk_cont.comp_continuousOn hold_smooth.continuousOn).isOpen_inter_preimage hU₀ htube.1
  let K : Set PlaneCoord := (fun t : ℝ => plane 0 t) '' Icc (0 : ℝ) 1
  have hplane0_cont : Continuous (fun t : ℝ => plane 0 t) := by
    rw [continuous_pi_iff]; intro i; fin_cases i
    · simpa [plane] using continuous_id
    · simpa [plane] using continuous_const
  have hK_cpt : IsCompact K := isCompact_Icc.image hplane0_cont
  have hK_sub : K ⊆ W := by
    rintro _ ⟨t, _, rfl⟩
    exact ⟨by simp [U₀, plane, hε], hnonneg _ (by simp [plane])⟩
  obtain ⟨δ, hδ_pos, hthick⟩ := hK_cpt.exists_thickening_subset_open hW_open hK_sub
  refine ⟨min (ε / 2) (δ / 2), lt_min (half_pos hε) (half_pos hδ_pos),
    (min_le_left _ _).trans (by linarith), fun y hy => ?_⟩
  by_cases hy0 : 0 ≤ y 1
  · exact hnonneg y hy0
  · push_neg at hy0
    let m : ℤ := ⌊y 0⌋
    let y' : PlaneCoord := y + ((-m : ℤ) : ℝ) • planeDir 0
    have hy'1 : y' 1 = y 1 := by simp [y', planeDir, EuclideanSpace.single_apply]
    have hy'0 : y' 0 ∈ Icc (0 : ℝ) 1 := by
      have h0 : y' 0 = y 0 - (m : ℝ) := by
        simp [y', planeDir, EuclideanSpace.single_apply, sub_eq_add_neg]
      rw [h0]; exact ⟨sub_nonneg.mpr (Int.floor_le _), le_of_lt (by linarith [Int.lt_floor_add_one (y 0)])⟩
    have hdist : dist y' (plane 0 (y' 0)) < δ := by
      rw [dist_eq_norm, EuclideanSpace.norm_eq]
      have h0 : (y' - plane 0 (y' 0)) 0 = 0 := by simp [plane]
      have h1 : (y' - plane 0 (y' 0)) 1 = y 1 := by simp [plane, hy'1]
      rw [Fin.sum_univ_two, h0, h1]
      simp only [Real.norm_eq_abs, abs_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true,
        zero_pow, zero_add, sq_abs, Real.sqrt_sq_eq_abs]
      rw [abs_of_neg hy0]
      have : min (ε / 2) (δ / 2) ≤ δ / 2 := min_le_right _ _
      linarith
    have hy'_mem : y' ∈ Metric.thickening δ K :=
      Metric.mem_thickening_iff.mpr ⟨plane 0 (y' 0), ⟨y' 0, hy'0, rfl⟩, hdist⟩
    have heq : oldPlane g j b y' = oldPlane g j b y :=
      hold_per_int (-m) y (by linarith [min_le_left (ε / 2) (δ / 2)])
    rw [← heq]; exact (hthick hy'_mem).2

set_option maxHeartbeats 800000 in
/-- Uniform-in-`S` smoothness, periodicity, and `partialWord` bounds on `matLeft` and `vecLeft`. -/
theorem halfNeck_bounds {I : Context} (g : G I) (hg : g.Good)
    (j : Fin g.D.N) (b : Bool) (v_n : I.R) :
    ∃ S₀ M K : ℝ, 4 < S₀ ∧ 0 ≤ M ∧ 0 ≤ K ∧
      ∀ S : ℝ, S₀ ≤ S →
        ∃ ε' : ℝ, 0 < ε' ∧
          (∀ i l, ContDiffOn ℝ ∞ (fun y => matLeft g j b S y i l) {y : PlaneCoord | -ε' < y 1}) ∧
          ContDiffOn ℝ ∞ (vecLeft g j b v_n S) {y : PlaneCoord | -ε' < y 1} ∧
          (∀ y : PlaneCoord, -ε' < y 1 →
            (∀ i l, matLeft g j b S (y + planeDir 0) i l = matLeft g j b S y i l) ∧
            vecLeft g j b v_n S (y + planeDir 0) = vecLeft g j b v_n S y) ∧
          (∀ w : List (Fin 2), w.length ≤ g.D.k → ∀ y : PlaneCoord, 0 ≤ y 1 →
            (∀ i l, |partialWord w (fun z => matLeft g j b S z i l) y| ≤ M) ∧
            ∀ i, |partialWord w (vecLeft g j b v_n S) y i| ≤ K * Real.exp (-y 1)) := by
  haveI : FiniteDimensional ℝ I.V := I.J.ac.finite
  obtain ⟨ε, hε_pos, _, hold_smooth, hold_per, C, hC_nn, hC_bound⟩ := oldPlane_smooth_and_decay g hg j b
  obtain ⟨ε', hε'_pos, hε'_le, hsrc_strip⟩ := oldPlane_mem_source_strip g hg j b hε_pos hold_smooth hold_per
  obtain ⟨r₀, hr₀_pos, hr₀_src, htrans_smooth⟩ := transportMat_smooth g hg j
  obtain ⟨Cχ, hCχ_nn, hCχ_bdd⟩ := pregluingCutoff_iteratedDeriv_bound g.blend g.D.k
  let V : Set (I.V × I.V) := Metric.ball 0 r₀ ×ˢ Metric.ball 0 r₀
  let B : Set (I.V × I.V) := Metric.closedBall ((0 : I.V), (0 : I.V)) (r₀ / 2)
  have hV_open : IsOpen V := Metric.isOpen_ball.prod Metric.isOpen_ball
  have hB_cpt : IsCompact B := isCompact_closedBall _ _
  have hB_sub : B ⊆ V := fun q hq => by
    rw [Metric.mem_closedBall, Prod.dist_eq, max_le_iff] at hq
    exact ⟨Metric.mem_ball.mpr (hq.1.trans_lt (half_lt_self hr₀_pos)),
      Metric.mem_ball.mpr (hq.2.trans_lt (half_lt_self hr₀_pos))⟩
  let F_vec : G.UnitFrame (I := I) → I.V × I.V → ℝ := fun i q =>
    (∑ l : G.UnitFrame (I := I), transportMat g j q i l * v_n l) - v_n i
  have hF_vec_smooth : ∀ i, ContDiffOn ℝ ∞ (F_vec i) V := fun i =>
    (ContDiffOn.sum fun l _ => (htrans_smooth i l).mul contDiffOn_const).sub contDiffOn_const
  have hF_vec_zero : ∀ i, F_vec i (0, 0) = 0 := fun i => by
    dsimp only [F_vec]
    have h0 : (⟨g.node j, (0 : I.V)⟩ : I.TX) ∈ g.tube.source := hr₀_src 0 (Metric.mem_ball_self hr₀_pos)
    simp only [transportMat_diag hg j h0, ite_mul, one_mul, zero_mul,
      Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte, sub_self]
  have hbdd_on_B : ∀ {F : I.V × I.V → ℝ}, ContDiffOn ℝ ∞ F V →
      ∃ CF : ℝ, 0 ≤ CF ∧ ∀ n ≤ g.D.k, ∀ q ∈ B, ‖iteratedFDeriv ℝ n F q‖ ≤ CF := by
    intro F hF
    have h1 : ∀ n : ℕ, ∃ c : ℝ, 0 ≤ c ∧ ∀ q ∈ B, ‖iteratedFDeriv ℝ n F q‖ ≤ c := by
      intro n
      have hcont : ContinuousOn (fun q => ‖iteratedFDeriv ℝ n F q‖) B :=
        ((hF.continuousOn_iteratedFDerivWithin (WithTop.coe_le_coe.mpr le_top) hV_open.uniqueDiffOn).mono
          hB_sub).norm.congr fun q hq => by
            rw [iteratedFDerivWithin_of_isOpen _ hV_open (hB_sub hq)]
      obtain ⟨c, hc⟩ := hB_cpt.exists_bound_of_continuousOn hcont
      refine ⟨max c 0, le_max_right _ _, fun q hq => ?_⟩
      have := hc q hq; rw [Real.norm_of_nonneg (norm_nonneg _)] at this
      exact this.trans (le_max_left _ _)
    choose c hc0 hc using h1
    exact ⟨∑ n ∈ Finset.range (g.D.k + 1), c n, Finset.sum_nonneg fun n _ => hc0 n, fun n hn q hq =>
      (hc n q hq).trans (Finset.single_le_sum (fun m _ => hc0 m) (Finset.mem_range.mpr (Nat.lt_succ_of_le hn)))⟩
  choose CF_mat hCF_mat0 hCF_mat using fun i l => hbdd_on_B (htrans_smooth i l)
  choose CF_vec hCF_vec0 hCF_vec using fun i => hbdd_on_B (hF_vec_smooth i)
  let CF : ℝ := (∑ i : G.UnitFrame (I := I), ∑ l : G.UnitFrame (I := I), CF_mat i l) +
    ∑ i : G.UnitFrame (I := I), CF_vec i
  have hCF0 : 0 ≤ CF := add_nonneg (Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun l _ => hCF_mat0 i l)
    (Finset.sum_nonneg fun i _ => hCF_vec0 i)
  have hCF_mat_le : ∀ i l n, n ≤ g.D.k → ∀ q ∈ B, ‖iteratedFDeriv ℝ n (fun q => transportMat g j q i l) q‖ ≤ CF :=
    fun i l n hn q hq => (hCF_mat i l n hn q hq).trans <|
      (Finset.single_le_sum (fun l' _ => hCF_mat0 i l') (Finset.mem_univ l)).trans <|
      (Finset.single_le_sum (fun i' _ => Finset.sum_nonneg fun l' _ => hCF_mat0 i' l') (Finset.mem_univ i)).trans
        (le_add_of_nonneg_right (Finset.sum_nonneg fun i' _ => hCF_vec0 i'))
  have hCF_vec_le : ∀ i n, n ≤ g.D.k → ∀ q ∈ B, ‖iteratedFDeriv ℝ n (F_vec i) q‖ ≤ CF :=
    fun i n hn q hq => (hCF_vec i n hn q hq).trans <|
      (Finset.single_le_sum (fun i' _ => hCF_vec0 i') (Finset.mem_univ i)).trans
        (le_add_of_nonneg_left (Finset.sum_nonneg fun i' _ => Finset.sum_nonneg fun l' _ => hCF_mat0 i' l'))
  let Cφ : ℝ := max C ((2 : ℝ) ^ g.D.k * Cχ * C)
  have hCφ0 : 0 ≤ Cφ := le_trans hC_nn (le_max_left _ _)
  let M_T : ℝ := (g.D.k + 1 : ℝ) ^ g.D.k * CF * (max Cφ 1) ^ g.D.k
  have hMT0 : 0 ≤ M_T := by positivity
  let K_W : ℝ := max M_T (CF * Cφ)
  have hKW0 : 0 ≤ K_W := le_trans hMT0 (le_max_left _ _)
  let M : ℝ := max 1 ((2 : ℝ) ^ g.D.k * (Cχ + 1) * M_T)
  let K : ℝ := (2 : ℝ) ^ g.D.k * (Cχ + 1) * K_W
  let R₀ : ℝ := max 2 (Real.log (2 * (C + 1) / r₀) + 1)
  let S₀ : ℝ := max 5 (R₀ + 3)
  refine ⟨S₀, M, K, lt_of_lt_of_le (by norm_num) (le_max_left _ _),
    le_trans zero_le_one (le_max_left _ _), by positivity, fun S hS => ?_⟩
  have hS_gt : R₀ + 1 < S - 1 := by linarith [le_max_right (5 : ℝ) (R₀ + 3)]
  let U : Set PlaneCoord := {y : PlaneCoord | -ε' < y 1}
  let UL : Set PlaneCoord := {y : PlaneCoord | -ε' < y 1 ∧ y 1 < S - 1}
  let UR : Set PlaneCoord := {y : PlaneCoord | R₀ < y 1}
  have hUL_open : IsOpen UL :=
    (isOpen_lt continuous_const (EuclideanSpace.proj (1 : Fin 2) : PlaneCoord →L[ℝ] ℝ).continuous).inter
      (isOpen_lt (EuclideanSpace.proj (1 : Fin 2) : PlaneCoord →L[ℝ] ℝ).continuous continuous_const)
  have hUR_open : IsOpen UR :=
    isOpen_lt continuous_const (EuclideanSpace.proj (1 : Fin 2) : PlaneCoord →L[ℝ] ℝ).continuous
  have hU_sub_old : U ⊆ {y : PlaneCoord | -ε < y 1} := fun y hy => lt_of_le_of_lt (neg_le_neg hε'_le) hy
  have hUR_sub_U : UR ⊆ U := fun y hy => by
    have : (0 : ℝ) < y 1 := lt_of_lt_of_le (by linarith [le_max_left (2 : ℝ) (Real.log (2 * (C + 1) / r₀) + 1)]) (le_of_lt hy)
    change -ε' < y 1; linarith
  let ψ₁ : ℝ → ℝ := fun x => 1 - g.blend.χ x
  have hψ₁_smooth : ContDiff ℝ ∞ ψ₁ := contDiff_const.sub g.blend.smooth
  have hψ₁_bdd : ∀ n ≤ g.D.k, ∀ x : ℝ, |iteratedDeriv n ψ₁ x| ≤ Cχ + 1 := by
    intro n hn x
    cases n with
    | zero =>
      simp only [iteratedDeriv_zero, ψ₁]
      have h0 := hCχ_bdd 0 (Nat.zero_le _) x; rw [iteratedDeriv_zero] at h0
      have h1 : |(1 : ℝ)| = 1 := abs_one
      linarith [abs_sub (1 : ℝ) (g.blend.χ x)]
    | succ m =>
      have heq : iteratedDeriv (m + 1) ψ₁ x = -iteratedDeriv (m + 1) g.blend.χ x := by
        rw [iteratedDeriv_eq_iterate, iteratedDeriv_eq_iterate]
        have h1 : deriv ψ₁ = fun t => -deriv g.blend.χ t := by
          funext t; simpa [ψ₁] using ((hasDerivAt_const t (1 : ℝ)).sub
            (g.blend.smooth.differentiable (by simp) t).hasDerivAt).deriv
        rw [Function.iterate_succ_apply, Function.iterate_succ_apply, h1]
        have hiter : ∀ k : ℕ, deriv^[k] (fun t => -deriv g.blend.χ t) =
            fun t => -deriv^[k] (deriv g.blend.χ) t := by
          intro k; induction k with
          | zero => rfl
          | succ k' ih =>
            funext t
            rw [Function.iterate_succ_apply', Function.iterate_succ_apply', ih]
            exact deriv.neg
        exact congrFun (hiter m) x
      rw [heq, abs_neg]; exact (hCχ_bdd (m + 1) hn x).trans (by linarith)
  have hUL_mat : ∀ y ∈ UL, ∀ i l, matLeft g j b S y i l = if i = l then 1 else 0 := fun y hy i l => by
    have hχ1 : g.blend.χ (S - y 1) = 1 := g.blend.one_of_one_le _ (by linarith [hy.2])
    have hχ0 : g.blend.χ (y 1 - S) = 0 := g.blend.zero_of_nonpos _ (by linarith [hy.2])
    simp only [matLeft, flatLeft, hχ1, hχ0, one_smul, sub_zero, one_mul]
    exact transportMat_diag hg j (hsrc_strip y hy.1) i l
  have hUL_vec : ∀ y ∈ UL, vecLeft g j b v_n S y = 0 := fun y hy => by
    ext i
    have hχ1 : g.blend.χ (S - y 1) = 1 := g.blend.one_of_one_le _ (by linarith [hy.2])
    have hχ0 : g.blend.χ (y 1 - S) = 0 := g.blend.zero_of_nonpos _ (by linarith [hy.2])
    simp only [vecLeft, flatLeft, hχ1, hχ0, one_smul, sub_zero, one_mul, Pi.zero_apply]
    simp [transportMat_diag hg j (hsrc_strip y hy.1)]
  let φ_S : PlaneCoord → I.V × I.V := fun y => (oldPlane g j b y, flatLeft g j b S y)
  have hflat_cd : ContDiffOn ℝ ∞ (flatLeft g j b S) U :=
    (g.blend.smooth.comp (contDiff_const.sub (EuclideanSpace.proj (1 : Fin 2) : PlaneCoord →L[ℝ] ℝ).contDiff)).contDiffOn.smul
      (hold_smooth.mono hU_sub_old)
  have hφ_cd : ContDiffOn ℝ ∞ φ_S UR :=
    (hold_smooth.mono (hUR_sub_U.trans hU_sub_old)).prod (hflat_cd.mono hUR_sub_U)
  have hφ_maps_B : MapsTo φ_S UR B := fun y hy => by
    have hy0 : 0 ≤ y 1 := le_of_lt (lt_of_lt_of_le (by linarith [le_max_left (2 : ℝ) (Real.log (2 * (C + 1) / r₀) + 1)]) (le_of_lt hy))
    have hlog : Real.log (2 * (C + 1) / r₀) < y 1 := lt_of_le_of_lt (by linarith [le_max_right (2 : ℝ) (Real.log (2 * (C + 1) / r₀) + 1)]) hy
    have hexp_lt : C * Real.exp (-y 1) ≤ r₀ / 2 := by
      have hpos : 0 < 2 * (C + 1) / r₀ := by positivity
      have he : 2 * (C + 1) / r₀ < Real.exp (y 1) := by
        rw [← Real.exp_log hpos]; exact Real.exp_lt_exp.mpr hlog
      have h1 : (C + 1) * Real.exp (-y 1) < r₀ / 2 := by
        rw [Real.exp_neg, ← div_eq_mul_inv, div_lt_iff₀ (Real.exp_pos _)]
        have := (div_lt_iff₀ hr₀_pos).mp he; linarith
      have h2 : C * Real.exp (-y 1) ≤ (C + 1) * Real.exp (-y 1) :=
        mul_le_mul_of_nonneg_right (by linarith) (Real.exp_nonneg _)
      linarith
    have h1 : ‖oldPlane g j b y‖ ≤ r₀ / 2 := (hC_bound y hy0).1.trans hexp_lt
    have h2 : ‖flatLeft g j b S y‖ ≤ r₀ / 2 := by
      dsimp only [flatLeft]; rw [norm_smul, Real.norm_of_nonneg (g.blend.nonneg _)]
      exact (mul_le_of_le_one_left (norm_nonneg _) (g.blend.le_one _)).trans h1
    rw [Metric.mem_closedBall, Prod.dist_eq, dist_zero_right, dist_zero_right, max_le_iff]
    exact ⟨h1, h2⟩
  have hψ₁_comp_cd : ContDiff ℝ ∞ (fun z : PlaneCoord => ψ₁ (z 1 - S)) :=
    hψ₁_smooth.comp ((EuclideanSpace.proj (1 : Fin 2) : PlaneCoord →L[ℝ] ℝ).contDiff.sub contDiff_const)
  have hUR_mat_cd : ∀ i l, ContDiffOn ℝ ∞ (fun y => matLeft g j b S y i l) UR := fun i l =>
    hψ₁_comp_cd.contDiffOn.mul ((htrans_smooth i l).comp hφ_cd (hφ_maps_B.mono_right hB_sub))
  have hUR_vec_cd : ContDiffOn ℝ ∞ (vecLeft g j b v_n S) UR := by
    rw [contDiffOn_pi]; intro i
    exact hψ₁_comp_cd.contDiffOn.mul ((hF_vec_smooth i).comp hφ_cd (hφ_maps_B.mono_right hB_sub))
  refine ⟨ε', hε'_pos, ?_, ?_, ?_, ?_⟩
  · intro i l y hy
    rcases lt_or_ge (y 1) (S - 1) with hlt | hge
    · exact ((contDiffOn_const (c := if i = l then (1 : ℝ) else 0)).congr
        fun z hz => hUL_mat z hz i l).contDiffWithinAt ⟨hy, hlt⟩ |>
        fun h => (h.contDiffAt (hUL_open.mem_nhds ⟨hy, hlt⟩)).contDiffWithinAt
    · exact ((hUR_mat_cd i l).contDiffAt (hUR_open.mem_nhds (by change R₀ < y 1; linarith))).contDiffWithinAt
  · intro y hy
    rcases lt_or_ge (y 1) (S - 1) with hlt | hge
    · exact ((contDiffOn_const (c := (0 : I.R))).congr
        fun z hz => hUL_vec z hz).contDiffWithinAt ⟨hy, hlt⟩ |>
        fun h => (h.contDiffAt (hUL_open.mem_nhds ⟨hy, hlt⟩)).contDiffWithinAt
    · exact (hUR_vec_cd.contDiffAt (hUR_open.mem_nhds (by change R₀ < y 1; linarith))).contDiffWithinAt
  · intro y hy
    have h1 : (y + planeDir 0) 1 = y 1 := by simp [planeDir, EuclideanSpace.single_apply]
    have hp := hold_per y (hU_sub_old hy)
    have hfl : flatLeft g j b S (y + planeDir 0) = flatLeft g j b S y := by simp [flatLeft, h1, hp]
    exact ⟨fun i l => by simp [matLeft, h1, hp, hfl], by ext i; simp [vecLeft, h1, hp, hfl]⟩
  · intro w hw y hy0
    have hyU : y ∈ U := by change -ε' < y 1; linarith
    rcases lt_or_ge (y 1) (S - 1) with hlt | hge
    · have hyUL : y ∈ UL := ⟨hyU, hlt⟩
      refine ⟨fun i l => ?_, fun i => ?_⟩
      · have hev : (fun z => matLeft g j b S z i l) =ᶠ[𝓝 y] fun _ => if i = l then (1 : ℝ) else 0 := by
          filter_upwards [hUL_open.mem_nhds hyUL] with z hz; exact hUL_mat z hz i l
        rw [(partialWord_eventuallyEq hev w).eq_of_nhds]
        cases w with
        | nil =>
          simp only [partialWord]; split_ifs
          · rw [abs_one]; exact le_max_left _ _
          · rw [abs_zero]; exact le_trans zero_le_one (le_max_left _ _)
        | cons d u =>
          have h0 : ∀ (v : List (Fin 2)) (c : ℝ), v ≠ [] →
              ∀ z : PlaneCoord, partialWord v (fun _ : PlaneCoord => c) z = 0 := by
            intro v c hv; induction v with
            | nil => exact absurd rfl hv
            | cons e v' ih =>
              intro z; cases v' with
              | nil => simp [partialWord, fderiv_const_apply]
              | cons e' v'' =>
                have hz : partialWord (e' :: v'') (fun _ : PlaneCoord => c) = fun _ => 0 :=
                  funext fun z' => ih (List.cons_ne_nil _ _) z'
                rw [partialWord, hz]; simp [fderiv_const_apply]
          rw [h0 (d :: u) _ (List.cons_ne_nil _ _) y, abs_zero]
          exact le_trans zero_le_one (le_max_left _ _)
      · have hev : vecLeft g j b v_n S =ᶠ[𝓝 y] fun _ => (0 : I.R) := by
          filter_upwards [hUL_open.mem_nhds hyUL] with z hz; exact hUL_vec z hz
        have hz0 : ∀ (v : List (Fin 2)) (z : PlaneCoord),
            partialWord v (fun _ : PlaneCoord => (0 : I.R)) z = 0 := by
          intro v; induction v with
          | nil => intro z; rfl
          | cons e v' ih =>
            intro z
            have hfun : partialWord v' (fun _ : PlaneCoord => (0 : I.R)) = fun _ => 0 := funext ih
            simp [partialWord, hfun, fderiv_const_apply]
        rw [(partialWord_eventuallyEq hev w).eq_of_nhds, hz0 w y]
        simp only [Pi.zero_apply, abs_zero]; positivity
    · have hyUR : y ∈ UR := by change R₀ < y 1; linarith
      have hD0 : 0 ≤ Real.exp (-y 1) := Real.exp_nonneg _
      have hD1 : Real.exp (-y 1) ≤ 1 := Real.exp_le_one_iff.mpr (by linarith)
      have hφ_bdd : ∀ u : List (Fin 2), 1 ≤ u.length → u.length ≤ g.D.k →
          ‖partialWord u φ_S y‖ ≤ Cφ * Real.exp (-y 1) := by
        intro u hu1 huk
        rw [partialWord_prod_open hUR_open (hold_smooth.mono (hUR_sub_U.trans hU_sub_old)) (hflat_cd.mono hUR_sub_U) u y hyUR,
          Prod.norm_def, max_le_iff]
        refine ⟨((hC_bound y hy0).2 u hu1 huk).trans
          (mul_le_mul_of_nonneg_right (le_max_left _ _) hD0), ?_⟩
        have hsm := norm_partialWord_smul_le hUR_open
          ((g.blend.smooth.comp (contDiff_const.sub (EuclideanSpace.proj (1 : Fin 2) : PlaneCoord →L[ℝ] ℝ).contDiff)).contDiffOn)
          (hold_smooth.mono (hUR_sub_U.trans hU_sub_old)) (w := u) hyUR hCχ_nn (mul_nonneg hC_nn hD0)
          (fun v hv => by
            have := partialWord_comp_coord1_bound g.blend.smooth hCχ_nn hCχ_bdd S (-1) (by norm_num) (hv.trans huk) y
            simpa [sub_eq_add_neg] using this)
          (fun v hv => by
            cases v with
            | nil => exact (hC_bound y hy0).1
            | cons d v' => exact (hC_bound y hy0).2 (d :: v') (by simp) (hv.trans huk))
        have hlen : ((leibnizTerms u).length : ℝ) ≤ (2 : ℝ) ^ g.D.k := by
          rw [leibnizTerms_length, Nat.cast_pow, Nat.cast_ofNat]
          exact pow_le_pow_right₀ (by norm_num) huk
        calc ‖partialWord u (flatLeft g j b S) y‖
            ≤ ((leibnizTerms u).length : ℝ) * Cχ * (C * Real.exp (-y 1)) := hsm
          _ ≤ (2 : ℝ) ^ g.D.k * Cχ * (C * Real.exp (-y 1)) :=
              mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hlen hCχ_nn) (by positivity)
          _ = ((2 : ℝ) ^ g.D.k * Cχ * C) * Real.exp (-y 1) := by ring
          _ ≤ Cφ * Real.exp (-y 1) := mul_le_mul_of_nonneg_right (le_max_right _ _) hD0
      have hψ₁_pw : ∀ u : List (Fin 2), u.length ≤ g.D.k →
          |partialWord u (fun z => ψ₁ (z 1 - S)) y| ≤ Cχ + 1 := fun u hu => by
        have := partialWord_comp_coord1_bound hψ₁_smooth (by linarith) hψ₁_bdd (-S) 1 (by norm_num) hu y
        simpa [sub_eq_add_neg, add_comm] using this
      have hlen_w : ((leibnizTerms w).length : ℝ) ≤ (2 : ℝ) ^ g.D.k := by
        rw [leibnizTerms_length, Nat.cast_pow, Nat.cast_ofNat]
        exact pow_le_pow_right₀ (by norm_num) hw
      refine ⟨fun i l => ?_, fun i => ?_⟩
      · have hT_bdd : ∀ u : List (Fin 2), u.length ≤ w.length →
            ‖partialWord u (fun z => transportMat g j (φ_S z) i l) y‖ ≤ M_T := by
          intro u hu
          rw [Real.norm_eq_abs]
          have hcb := partialWord_comp_bound hUR_open hV_open (htrans_smooth i l) hφ_cd
            (hφ_maps_B.mono_right hB_sub) hCF0 hCφ0 hD0 hD1 hyUR
            (fun n hn => hCF_mat_le i l n hn (φ_S y) (hφ_maps_B hyUR)) hφ_bdd (hu.trans hw)
          have hif : (if u = [] then (1 : ℝ) else Real.exp (-y 1)) ≤ 1 := by split_ifs <;> linarith
          have hp1 : (g.D.k + 1 : ℝ) ^ u.length ≤ (g.D.k + 1 : ℝ) ^ g.D.k :=
            pow_le_pow_right₀ (by linarith) (hu.trans hw)
          have hp2 : (max Cφ 1) ^ u.length ≤ (max Cφ 1) ^ g.D.k :=
            pow_le_pow_right₀ (le_max_right _ _) (hu.trans hw)
          calc |partialWord u (fun z => transportMat g j (φ_S z) i l) y|
              ≤ (g.D.k + 1 : ℝ) ^ u.length * CF * (max Cφ 1) ^ u.length * 1 :=
                hcb.trans (mul_le_mul_of_nonneg_left hif (by positivity))
            _ ≤ M_T := by
                rw [mul_one]; exact mul_le_mul (mul_le_mul_of_nonneg_right hp1 hCF0) hp2 (by positivity) (by positivity)
        have hsm := norm_partialWord_smul_le hUR_open hψ₁_comp_cd.contDiffOn
          ((htrans_smooth i l).comp hφ_cd (hφ_maps_B.mono_right hB_sub)) (w := w) hyUR
          (by linarith) hMT0 (fun u hu => hψ₁_pw u (hu.trans hw)) hT_bdd
        rw [Real.norm_eq_abs] at hsm
        exact hsm.trans ((mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hlen_w (by linarith)) hMT0).trans
          (le_max_right _ _))
      · rw [partialWord_pi_apply_open hUR_open hUR_vec_cd w i y hyUR]
        have hW_bdd : ∀ u : List (Fin 2), u.length ≤ w.length →
            ‖partialWord u (fun z => F_vec i (φ_S z)) y‖ ≤ K_W * Real.exp (-y 1) := by
          intro u hu
          rw [Real.norm_eq_abs]
          cases u with
          | nil =>
            simp only [partialWord]
            have hmv : ‖F_vec i (φ_S y) - F_vec i (0, 0)‖ ≤ CF * ‖φ_S y - (0, 0)‖ := by
              exact Convex.norm_image_sub_le_of_norm_hasFDerivWithin_le
                (fun q hq => (((hF_vec_smooth i).differentiableOn (by simp) q (hB_sub hq)).differentiableAt
                  (hV_open.mem_nhds (hB_sub hq))).hasFDerivAt.hasFDerivWithinAt)
                (fun q hq => by
                  refine ContinuousLinearMap.opNorm_le_bound _ hCF0 fun v => ?_
                  have h1 := ContinuousMultilinearMap.le_opNorm (iteratedFDeriv ℝ 1 (F_vec i) q) ![v]
                  rw [iteratedFDeriv_one_apply] at h1
                  have hvn : ∏ k : Fin 1, ‖(![v] : Fin 1 → I.V × I.V) k‖ = ‖v‖ := by simp
                  rw [hvn] at h1
                  have hk6 : 6 ≤ g.D.k := hg.1.2.2.2.2.2.2.2.2.1
                  exact h1.trans (mul_le_mul_of_nonneg_right (hCF_vec_le i 1 (by omega) q hq) (norm_nonneg v)))
                (convex_closedBall _ _)
                (Metric.mem_closedBall_self (by positivity)) (hφ_maps_B hyUR)
            have h0eq : ((0 : I.V), (0 : I.V)) = (0 : I.V × I.V) := rfl
            rw [hF_vec_zero, sub_zero, h0eq, sub_zero, Real.norm_eq_abs] at hmv
            have hφ0 : ‖φ_S y‖ ≤ Cφ * Real.exp (-y 1) := by
              rw [Prod.norm_def, max_le_iff]
              refine ⟨(hC_bound y hy0).1.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) hD0), ?_⟩
              dsimp only [φ_S, flatLeft]; rw [norm_smul, Real.norm_of_nonneg (g.blend.nonneg _)]
              exact ((mul_le_of_le_one_left (norm_nonneg _) (g.blend.le_one _)).trans (hC_bound y hy0).1).trans
                (mul_le_mul_of_nonneg_right (le_max_left _ _) hD0)
            exact hmv.trans ((mul_le_mul_of_nonneg_left hφ0 hCF0).trans
              (by rw [← mul_assoc]; exact mul_le_mul_of_nonneg_right (le_max_right _ _) hD0))
          | cons d u' =>
            have hcb := partialWord_comp_bound hUR_open hV_open (hF_vec_smooth i) hφ_cd
              (hφ_maps_B.mono_right hB_sub) hCF0 hCφ0 hD0 hD1 hyUR
              (fun n hn => hCF_vec_le i n hn (φ_S y) (hφ_maps_B hyUR)) hφ_bdd (hu.trans hw)
            simp only [List.cons_ne_nil, ↓reduceIte] at hcb
            have hp1 : (g.D.k + 1 : ℝ) ^ (d :: u').length ≤ (g.D.k + 1 : ℝ) ^ g.D.k :=
              pow_le_pow_right₀ (by linarith) (hu.trans hw)
            have hp2 : (max Cφ 1) ^ (d :: u').length ≤ (max Cφ 1) ^ g.D.k :=
              pow_le_pow_right₀ (le_max_right _ _) (hu.trans hw)
            exact hcb.trans (mul_le_mul_of_nonneg_right
              ((mul_le_mul (mul_le_mul_of_nonneg_right hp1 hCF0) hp2 (by positivity) (by positivity)).trans
                (le_max_left _ _)) hD0)
        have hsm := norm_partialWord_smul_le hUR_open hψ₁_comp_cd.contDiffOn
          ((hF_vec_smooth i).comp hφ_cd (hφ_maps_B.mono_right hB_sub)) (w := w) hyUR
          (by linarith) (mul_nonneg hKW0 hD0) (fun u hu => hψ₁_pw u (hu.trans hw)) hW_bdd
        rw [Real.norm_eq_abs] at hsm
        have hsm' : |partialWord w (fun z => vecLeft g j b v_n S z i) y| ≤
            ((leibnizTerms w).length : ℝ) * (Cχ + 1) * (K_W * Real.exp (-y 1)) := by
          have hfun_eq : (fun z => vecLeft g j b v_n S z i) =
              fun z => ψ₁ (z 1 - S) • F_vec i (φ_S z) := by
            funext z; rfl
          rwa [hfun_eq]
        have hstep1 : ((leibnizTerms w).length : ℝ) * (Cχ + 1) * (K_W * Real.exp (-y 1)) ≤
            ((2 : ℝ) ^ g.D.k * (Cχ + 1)) * (K_W * Real.exp (-y 1)) :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hlen_w (by linarith))
            (mul_nonneg hKW0 hD0)
        have hstep2 : ((2 : ℝ) ^ g.D.k * (Cχ + 1)) * (K_W * Real.exp (-y 1)) =
            K * Real.exp (-y 1) := by
          dsimp only [K]; rw [← mul_assoc]
        exact (hsm'.trans hstep1).trans_eq hstep2

end ImplicitAtlas.Impl.Full.GW.AtlasRegularity.GeometricFamily.Residual.Small
