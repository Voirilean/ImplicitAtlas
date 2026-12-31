import ImplicitAtlas.Impl.Full.GW.AtlasRegularity.GeometricFamily.TwoPaths.NeckDefect.Commutator.Algebra
import ImplicitAtlas.Impl.Full.GW.AtlasRegularity.GeometricFamily.TwoPaths.NeckDefect.Commutator.Germ

/-!
# Smoothness and Exponential Decay Bounds for `M_mat` and `K_mat` (Pardon B.7.3–4)

Proves `eventually_bounds`: for any `R` satisfying `Formula w R`, there exists `C > 0` such that
eventually for `p` near `0`, every smoothed node `j` (`p.1 j ≠ 0`) satisfies
`Bounds I (g.D.k - 1) C (p.1 j) (M_mat g R p j) (K_mat g p j)`.
-/

set_option maxHeartbeats 1600000

noncomputable section
open scoped Manifold ContDiff Topology
open ImplicitAtlas.Full ImplicitAtlas.Full.GW ImplicitAtlas.Full.GW.Vertical
open ImplicitAtlas.Full.GW.AtlasRegularityStages ImplicitAtlas.Full.GW.AtlasFamily
open ImplicitAtlas.Full.GW.AtlasFamilyNeck ImplicitAtlas.Full.GW.AtlasPlumbing
open ImplicitAtlas.Impl.Full.GW.AtlasRegularity.GeometricFamily.Fibres.Insert
open Set Filter AN EL DM

namespace ImplicitAtlas.Impl.Full.GW.AtlasRegularity.GeometricFamily.TwoPaths.NeckDefect.Commutator

variable {I : Context} {g : G I}

/-! ### 1. Linear-map, product, and bilinear derivative helpers -/

private theorem norm_iteratedFDeriv_clm_comp_le {E F G : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    [NormedAddCommGroup G] [NormedSpace ℝ G]
    (L : F →L[ℝ] G) {f : E → F} {x : E} (hf : ContDiffAt ℝ ∞ f x) (l : ℕ) :
    ‖iteratedFDeriv ℝ l (fun z => L (f z)) x‖ ≤ ‖L‖ * ‖iteratedFDeriv ℝ l f x‖ := by
  have h := L.iteratedFDeriv_comp_left (f := f) (x := x) (i := l) hf (by exact_mod_cast le_top)
  change ‖iteratedFDeriv ℝ l (L ∘ f) x‖ ≤ _
  rw [h]
  exact L.norm_compContinuousMultilinearMap_le (iteratedFDeriv ℝ l f x)

private theorem iteratedFDeriv_add_at' {E : Type}
    [NormedAddCommGroup E] [NormedSpace ℝ E] :
    ∀ (l : ℕ) {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F]
      {f₁ f₂ : E → F} {x : E},
      ContDiffAt ℝ (l : ℕ) f₁ x → ContDiffAt ℝ (l : ℕ) f₂ x →
      iteratedFDeriv ℝ l (fun z => f₁ z + f₂ z) x =
        iteratedFDeriv ℝ l f₁ x + iteratedFDeriv ℝ l f₂ x := by
  intro l
  induction l with
  | zero =>
    intro F _ _ f₁ f₂ x _ _
    ext m; simp [iteratedFDeriv_zero_apply]
  | succ l ih =>
    intro F _ _ f₁ f₂ x hf₁ hf₂
    ext m
    simp only [ContinuousMultilinearMap.add_apply, iteratedFDeriv_succ_apply_left]
    have hne : (((l + 1 : ℕ) : WithTop ℕ∞)) ≠ ∞ := by simp
    have hle : ((l : ℕ) : WithTop ℕ∞) ≤ ((l + 1 : ℕ) : WithTop ℕ∞) := by
      exact_mod_cast Nat.le_succ l
    have heq : iteratedFDeriv ℝ l (fun z => f₁ z + f₂ z) =ᶠ[𝓝 x]
        fun z => iteratedFDeriv ℝ l f₁ z + iteratedFDeriv ℝ l f₂ z := by
      filter_upwards [hf₁.eventually hne, hf₂.eventually hne] with z h1 h2
      exact ih (h1.of_le hle) (h2.of_le hle)
    rw [heq.fderiv_eq]
    have h1l : (1 : WithTop ℕ∞) + (l : ℕ) ≤ ((l + 1 : ℕ) : WithTop ℕ∞) := by
      exact_mod_cast (show 1 + l ≤ l + 1 by omega)
    rw [fderiv_add ((hf₁.iteratedFDeriv_right (m := 1) h1l).differentiableAt le_rfl)
      ((hf₂.iteratedFDeriv_right (m := 1) h1l).differentiableAt le_rfl)]
    simp

private theorem iteratedFDeriv_sub_at' {E : Type}
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    (l : ℕ) {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {f₁ f₂ : E → F} {x : E}
    (hf₁ : ContDiffAt ℝ ∞ f₁ x) (hf₂ : ContDiffAt ℝ ∞ f₂ x) :
    iteratedFDeriv ℝ l (fun z => f₁ z - f₂ z) x =
      iteratedFDeriv ℝ l f₁ x - iteratedFDeriv ℝ l f₂ x := by
  have heq : (fun z => f₁ z - f₂ z) = fun z => f₁ z + (-f₂ z) := by
    ext z; exact sub_eq_add_neg _ _
  rw [heq, iteratedFDeriv_add_at' l (hf₁.of_le (by exact_mod_cast le_top))
    (hf₂.neg.of_le (by exact_mod_cast le_top)),
    show (fun z => -f₂ z) = -f₂ from rfl, iteratedFDeriv_neg_apply, sub_eq_add_neg]

private theorem norm_iteratedFDeriv_prod_le {E F₁ F₂ : Type}
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F₁] [NormedSpace ℝ F₁]
    [NormedAddCommGroup F₂] [NormedSpace ℝ F₂]
    {f₁ : E → F₁} {f₂ : E → F₂} {x : E}
    (hf₁ : ContDiffAt ℝ ∞ f₁ x) (hf₂ : ContDiffAt ℝ ∞ f₂ x) (l : ℕ) :
    ‖iteratedFDeriv ℝ l (fun z => (f₁ z, f₂ z)) x‖ ≤
      ‖iteratedFDeriv ℝ l f₁ x‖ + ‖iteratedFDeriv ℝ l f₂ x‖ := by
  have heq : (fun z => (f₁ z, f₂ z)) =
      fun z => ContinuousLinearMap.inl ℝ F₁ F₂ (f₁ z) + ContinuousLinearMap.inr ℝ F₁ F₂ (f₂ z) := by
    ext z <;> simp
  have h1cd : ContDiffAt ℝ (l : ℕ) (fun z => ContinuousLinearMap.inl ℝ F₁ F₂ (f₁ z)) x :=
    ((ContinuousLinearMap.inl ℝ F₁ F₂).contDiff.contDiffAt.comp x hf₁).of_le (by exact_mod_cast le_top)
  have h2cd : ContDiffAt ℝ (l : ℕ) (fun z => ContinuousLinearMap.inr ℝ F₁ F₂ (f₂ z)) x :=
    ((ContinuousLinearMap.inr ℝ F₁ F₂).contDiff.contDiffAt.comp x hf₂).of_le (by exact_mod_cast le_top)
  rw [heq, iteratedFDeriv_add_at' l h1cd h2cd]
  have h1 := norm_iteratedFDeriv_clm_comp_le (ContinuousLinearMap.inl ℝ F₁ F₂) hf₁ l
  have h2 := norm_iteratedFDeriv_clm_comp_le (ContinuousLinearMap.inr ℝ F₁ F₂) hf₂ l
  have hinl : ‖ContinuousLinearMap.inl ℝ F₁ F₂‖ ≤ 1 :=
    ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun v => by simp [Prod.norm_def]
  have hinr : ‖ContinuousLinearMap.inr ℝ F₁ F₂‖ ≤ 1 :=
    ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun v => by simp [Prod.norm_def]
  calc ‖iteratedFDeriv ℝ l (fun z => ContinuousLinearMap.inl ℝ F₁ F₂ (f₁ z)) x +
          iteratedFDeriv ℝ l (fun z => ContinuousLinearMap.inr ℝ F₁ F₂ (f₂ z)) x‖
      ≤ ‖iteratedFDeriv ℝ l (fun z => ContinuousLinearMap.inl ℝ F₁ F₂ (f₁ z)) x‖ +
          ‖iteratedFDeriv ℝ l (fun z => ContinuousLinearMap.inr ℝ F₁ F₂ (f₂ z)) x‖ := norm_add_le _ _
    _ ≤ ‖ContinuousLinearMap.inl ℝ F₁ F₂‖ * ‖iteratedFDeriv ℝ l f₁ x‖ +
          ‖ContinuousLinearMap.inr ℝ F₁ F₂‖ * ‖iteratedFDeriv ℝ l f₂ x‖ := add_le_add h1 h2
    _ ≤ 1 * ‖iteratedFDeriv ℝ l f₁ x‖ + 1 * ‖iteratedFDeriv ℝ l f₂ x‖ :=
        add_le_add (mul_le_mul_of_nonneg_right hinl (norm_nonneg _))
          (mul_le_mul_of_nonneg_right hinr (norm_nonneg _))
    _ = ‖iteratedFDeriv ℝ l f₁ x‖ + ‖iteratedFDeriv ℝ l f₂ x‖ := by ring

private theorem norm_iteratedFDeriv_bilinear_decay {E F₁ F₂ G : Type}
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F₁] [NormedSpace ℝ F₁]
    [NormedAddCommGroup F₂] [NormedSpace ℝ F₂]
    [NormedAddCommGroup G] [NormedSpace ℝ G]
    (B : F₁ →L[ℝ] F₂ →L[ℝ] G) (hB : ∀ u v, ‖B u v‖ ≤ 1 * ‖u‖ * ‖v‖)
    {f : E → F₁} {h : E → F₂} {x : E}
    (hf : ContDiffAt ℝ ∞ f x) (hh : ContDiffAt ℝ ∞ h x)
    {n : ℕ} {C₁ C₂ : ℝ} (hC₁ : 0 ≤ C₁) (hC₂ : 0 ≤ C₂)
    (hf_b : ∀ i ≤ n, ‖iteratedFDeriv ℝ i f x‖ ≤ C₁)
    (hh_b : ∀ i ≤ n, ‖iteratedFDeriv ℝ i h x‖ ≤ C₂)
    {l : ℕ} (hl : l ≤ n) :
    ‖iteratedFDeriv ℝ l (fun z => B (f z) (h z)) x‖ ≤
      (2 ^ n : ℝ) * C₁ * C₂ := by
  have hbil := norm_iteratedFDeriv_bilinear_le l B zero_le_one hB hf hh
  have hsum : ∑ i ∈ Finset.range (l + 1),
      (l.choose i : ℝ) * ‖iteratedFDeriv ℝ i f x‖ * ‖iteratedFDeriv ℝ (l - i) h x‖ ≤
      (2 ^ n : ℝ) * (C₁ * C₂) := by
    calc ∑ i ∈ Finset.range (l + 1),
          (l.choose i : ℝ) * ‖iteratedFDeriv ℝ i f x‖ * ‖iteratedFDeriv ℝ (l - i) h x‖
        ≤ ∑ i ∈ Finset.range (l + 1), (l.choose i : ℝ) * C₁ * C₂ := by
          refine Finset.sum_le_sum fun i hi => ?_
          have hil : i ≤ l := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
          have hnn : 0 ≤ (l.choose i : ℝ) := Nat.cast_nonneg _
          exact mul_le_mul (mul_le_mul_of_nonneg_left (hf_b i (le_trans hil hl)) hnn)
            (hh_b (l - i) (by omega)) (norm_nonneg _) (mul_nonneg hnn hC₁)
      _ = (∑ i ∈ Finset.range (l + 1), (l.choose i : ℝ)) * (C₁ * C₂) := by
          rw [Finset.sum_mul]; refine Finset.sum_congr rfl fun i _ => by ring
      _ = (2 ^ l : ℝ) * (C₁ * C₂) := by
          rw [← Nat.cast_sum, Nat.sum_range_choose, Nat.cast_pow, Nat.cast_ofNat]
      _ ≤ (2 ^ n : ℝ) * (C₁ * C₂) := by
          refine mul_le_mul_of_nonneg_right ?_ (mul_nonneg hC₁ hC₂)
          exact pow_le_pow_right₀ (by norm_num) hl
  calc ‖iteratedFDeriv ℝ l (fun z => B (f z) (h z)) x‖
      ≤ 1 * ((2 ^ n : ℝ) * (C₁ * C₂)) :=
        le_trans hbil (mul_le_mul_of_nonneg_left hsum zero_le_one)
    _ = (2 ^ n : ℝ) * C₁ * C₂ := by ring

private theorem norm_iteratedFDeriv_clm_comp_bound {E F G : Type}
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    [NormedAddCommGroup G] [NormedSpace ℝ G]
    (L : F →L[ℝ] G) {C : ℝ} (hC : 0 ≤ C) (hL : ∀ v, ‖L v‖ ≤ C * ‖v‖)
    {f : E → F} {x : E} (hf : ContDiffAt ℝ ∞ f x) (l : ℕ) :
    ‖iteratedFDeriv ℝ l (fun z => L (f z)) x‖ ≤ C * ‖iteratedFDeriv ℝ l f x‖ := by
  change ‖iteratedFDeriv ℝ l (L ∘ f) x‖ ≤ C * ‖iteratedFDeriv ℝ l f x‖
  rw [L.iteratedFDeriv_comp_left hf (by exact_mod_cast le_top)]
  exact ContinuousMultilinearMap.opNorm_le_bound (mul_nonneg hC (norm_nonneg _)) fun m => by
    calc ‖L (iteratedFDeriv ℝ l f x m)‖
        ≤ C * ‖iteratedFDeriv ℝ l f x m‖ := hL _
      _ ≤ C * (‖iteratedFDeriv ℝ l f x‖ * ∏ i, ‖m i‖) :=
          mul_le_mul_of_nonneg_left (ContinuousMultilinearMap.le_opNorm _ _) hC
      _ = C * ‖iteratedFDeriv ℝ l f x‖ * ∏ i, ‖m i‖ := by ring

private def flipCLM (E₁ E₂ F : Type)
    [NormedAddCommGroup E₁] [NormedSpace ℝ E₁] [FiniteDimensional ℝ E₁]
    [NormedAddCommGroup E₂] [NormedSpace ℝ E₂] [FiniteDimensional ℝ E₂]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F] :
    (E₁ →L[ℝ] (E₂ →L[ℝ] F)) →L[ℝ] (E₂ →L[ℝ] (E₁ →L[ℝ] F)) :=
  LinearMap.toContinuousLinearMap
    { toFun := fun L => L.flip
      map_add' := fun _ _ => by ext v u; rfl
      map_smul' := fun _ _ => by ext v u; rfl }

/-! ### 2. Uniform bounds for `K_mat` -/

theorem K_mat_bounds (g : G I) (n : ℕ) :
    ∃ C : ℝ, 0 < C ∧ ∀ (p : g.D.P) (j : Fin g.D.N) (b : Bool),
      ContDiffOn ℝ ∞ (K_mat g p j b) (interior (p.1 j)) ∧
      ∀ y ∈ interior (p.1 j), ∀ l ≤ n,
        (y 1 ∉ Icc (4 * length (p.1 j) - 1) (4 * length (p.1 j)) →
          iteratedFDeriv ℝ l (K_mat g p j b) y = 0) ∧
        ‖iteratedFDeriv ℝ l (K_mat g p j b) y‖ ≤ C := by
  obtain ⟨Cχ, hCχ_nn, hCχ⟩ := norm_iteratedFDeriv_blend_shift_le g (n + 1)
  let LK : Fin g.D.N → (PlaneCoord →L[ℝ] ℝ) →L[ℝ] Mat I := fun j =>
    (ContinuousLinearMap.compL ℝ I.R (PlaneCoord →L[ℝ] I.R) (Values I) (symbolCLM g j)).comp
      (ContinuousLinearMap.smulRightL ℝ PlaneCoord I.R)
  let C : ℝ := 1 + (∑ j : Fin g.D.N, ‖LK j‖) * Cχ
  have hC_pos : 0 < C := by
    dsimp only [C]
    have hnn : 0 ≤ (∑ j : Fin g.D.N, ‖LK j‖) * Cχ :=
      mul_nonneg (Finset.sum_nonneg fun j _ => norm_nonneg (LK j)) hCχ_nn
    linarith
  refine ⟨C, hC_pos, ?_⟩
  intro p j b
  have hK_eq : K_mat g p j b = fun z => LK j (fderiv ℝ (rhoF g (p.1 j)) z) := by
    ext z v i; rfl
  have hrho_sm : ContDiff ℝ ∞ (fderiv ℝ (rhoF g (p.1 j))) :=
    (contDiff_rhoF g (p.1 j)).fderiv_right (by exact_mod_cast le_top)
  refine ⟨?_, ?_⟩
  · rw [hK_eq]
    exact ((LK j).contDiff.comp hrho_sm).contDiffOn
  · intro y _ l hl
    refine ⟨?_, ?_⟩
    · intro hnot
      have hlt_or_gt : y 1 < 4 * length (p.1 j) - 1 ∨ 4 * length (p.1 j) < y 1 := by
        by_contra h; push_neg at h; exact hnot ⟨h.1, h.2⟩
      have hev : K_mat g p j b =ᶠ[𝓝 y] fun _ => (0 : Mat I) := by
        rcases hlt_or_gt with hlt | hgt
        · have hopen : IsOpen {z : PlaneCoord | z 1 < 4 * length (p.1 j) - 1} :=
            isOpen_lt (ContinuousLinearMap.continuous (EuclideanSpace.proj 1)) continuous_const
          filter_upwards [hopen.mem_nhds hlt] with z hz
          rw [hK_eq]; dsimp only
          rw [fderiv_rhoF_eq_zero_of_not_mem g (p.1 j) (fun h => not_lt.mpr h.1 hz), map_zero]
        · have hopen : IsOpen {z : PlaneCoord | 4 * length (p.1 j) < z 1} :=
            isOpen_lt continuous_const (ContinuousLinearMap.continuous (EuclideanSpace.proj 1))
          filter_upwards [hopen.mem_nhds hgt] with z hz
          rw [hK_eq]; dsimp only
          rw [fderiv_rhoF_eq_zero_of_not_mem g (p.1 j) (fun h => not_lt.mpr h.2 hz), map_zero]
      rw [eventuallyEq_iteratedFDeriv hev l]
      cases l with
      | zero => ext; simp
      | succ l' => rw [iteratedFDeriv_const_of_ne (Nat.succ_ne_zero l')]; rfl
    · rw [hK_eq]
      have h1 := norm_iteratedFDeriv_clm_comp_le (LK j) (hrho_sm.contDiffAt (x := y)) l
      rw [norm_iteratedFDeriv_fderiv] at h1
      have h2 : ‖iteratedFDeriv ℝ (l + 1) (rhoF g (p.1 j)) y‖ ≤ Cχ :=
        hCχ (4 * length (p.1 j)) (l + 1) (Nat.succ_le_succ hl) y
      have h3 : ‖LK j‖ ≤ ∑ k : Fin g.D.N, ‖LK k‖ :=
        Finset.single_le_sum (fun k _ => norm_nonneg (LK k)) (Finset.mem_univ j)
      calc ‖iteratedFDeriv ℝ l (fun z => LK j (fderiv ℝ (rhoF g (p.1 j)) z)) y‖
          ≤ ‖LK j‖ * ‖iteratedFDeriv ℝ (l + 1) (rhoF g (p.1 j)) y‖ := h1
        _ ≤ (∑ k : Fin g.D.N, ‖LK k‖) * Cχ :=
            mul_le_mul h3 h2 (norm_nonneg _) (Finset.sum_nonneg fun k _ => norm_nonneg (LK k))
        _ ≤ C := by dsimp only [C]; linarith

/-! ### 3. Vanishing of `M_mat` outside `[S - 1, 4S]` and decay bounds on `[S - 1, 4S]` -/

private theorem M_mat_eventuallyEq_zero_of_lt (hg : g.Good) {R : Fin g.D.N → Coeff I}
    {p : g.D.P} (hp : p ∈ g.D.Ω) (j : Fin g.D.N) (ha : p.1 j ≠ 0) (b : Bool)
    {y : PlaneCoord} (hy0 : 0 < y 1) (hy1 : y 1 < length (p.1 j) - 1) :
    M_mat g R p j b =ᶠ[𝓝 y] fun _ => (0 : Mat I) := by
  have hS : 4 < length (p.1 j) := ((hg.2.2.1.2 p hp).2.2 j).1 ha
  have hopen : IsOpen {z : PlaneCoord | 0 < z 1 ∧ z 1 < length (p.1 j) - 1} :=
    (isOpen_lt continuous_const (ContinuousLinearMap.continuous (EuclideanSpace.proj 1))).inter
      (isOpen_lt (ContinuousLinearMap.continuous (EuclideanSpace.proj 1)) continuous_const)
  filter_upwards [hopen.mem_nhds ⟨hy0, hy1⟩] with z hz
  have hT_ev : T g p j b =ᶠ[𝓝 z] fun _ => ContinuousLinearMap.id ℝ I.R := by
    filter_upwards [hopen.mem_nhds hz] with w hw
    exact T_eq_id_of_lt_sub_one hg hp j ha b hw.1 hw.2.le
  have hT_z : T g p j b z = ContinuousLinearMap.id ℝ I.R :=
    T_eq_id_of_lt_sub_one hg hp j ha b hz.1 hz.2.le
  have hdT_z : fderiv ℝ (T g p j b) z = 0 := by
    rw [hT_ev.fderiv_eq, fderiv_const_apply]
  have hx_ev : position g p j b =ᶠ[𝓝 z] position g 0 j b := by
    filter_upwards [hopen.mem_nhds hz] with w hw
    unfold position G.flat
    simp only [ha, ↓reduceIte, show (0 : g.D.P).1 j = 0 from rfl]
    rw [preglue_eq_sum g.blend (by linarith)]
    have h1 : 1 ≤ length (p.1 j) - w 1 := by linarith [hw.2]
    have h2 : length (p.1 j) - (bubbleSeamPoint (length (p.1 j)) (twist (p.1 j)) (w 1, w 0)).1 ≤ 0 := by
      simp only [bubbleSeamPoint, bubbleSeam]; linarith [hw.2]
    rw [g.blend.one_of_one_le _ h1, g.blend.zero_of_nonpos _ h2, one_smul, zero_smul, add_zero]
  have hTf_z : Tform g p j b z = ContinuousLinearMap.id ℝ (Values I) := by
    ext f i; simp [Tform, formMap, hT_z]
  have hflip0 : (0 : PlaneCoord →L[ℝ] (I.R →L[ℝ] I.R)).flip = 0 := by ext v u; rfl
  unfold M_mat; dsimp only
  rw [hdT_z, hflip0, hx_ev.self_of_nhds, hx_ev.fderiv_eq, hT_z, hTf_z]
  ext v i
  simp

private theorem M_mat_eventuallyEq_zero_of_gt {R : Fin g.D.N → Coeff I}
    {p : g.D.P} (j : Fin g.D.N) (b : Bool)
    {y : PlaneCoord} (hy4 : 4 * length (p.1 j) < y 1) :
    M_mat g R p j b =ᶠ[𝓝 y] fun _ => (0 : Mat I) := by
  have hopen : IsOpen {z : PlaneCoord | 4 * length (p.1 j) < z 1} :=
    isOpen_lt continuous_const (ContinuousLinearMap.continuous (EuclideanSpace.proj 1))
  filter_upwards [hopen.mem_nhds hy4] with z hz
  unfold M_mat; dsimp only
  rw [rho_eq_zero_of_ge g (p.1 j) hz.le, zero_smul]

/-- Uniform smoothness and `O(exp (-y 1))` derivative bounds for `M_mat` on a fixed node `j` and
branch `b`, valid whenever `S = length (p.1 j) ≥ S₀`. -/
theorem M_mat_bounds_node (hg : g.Good) {R : Fin g.D.N → Coeff I}
    (j : Fin g.D.N) (b : Bool) (n : ℕ)
    (hR0 : R j 0 = 0) {U : Set (I.V × (PlaneCoord →L[ℝ] I.V))}
    (hU : U ∈ 𝓝 (0 : I.V × (PlaneCoord →L[ℝ] I.V)))
    (hR_sm : ContDiffOn ℝ ∞ (R j) U) :
    ∃ (C S₀ : ℝ), 0 < C ∧ 4 < S₀ ∧ ∀ (p : g.D.P), p ∈ g.D.Ω → p.1 j ≠ 0 →
      S₀ ≤ length (p.1 j) →
      ContDiffOn ℝ ∞ (M_mat g R p j b) (interior (p.1 j)) ∧
      ∀ y ∈ interior (p.1 j), ∀ l ≤ n,
        (y 1 < length (p.1 j) - 1 → iteratedFDeriv ℝ l (M_mat g R p j b) y = 0) ∧
        ‖iteratedFDeriv ℝ l (M_mat g R p j b) y‖ ≤ C * Real.exp (-y 1) := by
  haveI : FiniteDimensional ℝ I.V := I.J.ac.finite
  obtain ⟨rT, hrT_pos, hrT_sm⟩ := exists_contDiffOn_transportGerm hg j
  obtain ⟨rR, hrR_pos, hrR_sub⟩ := Metric.mem_nhds_iff.mp hU
  have hrR_sm : ContDiffOn ℝ ∞ (R j) (Metric.ball 0 rR) := hR_sm.mono hrR_sub
  obtain ⟨C₀, hC₀1, hC₀⟩ := position_zero_decay hg j b (n + 1)
  obtain ⟨Cp, hCp1, hCp⟩ := position_p_decay hg j b (n + 1)
  obtain ⟨Cχ, hCχ_nn, hCχ⟩ := norm_iteratedFDeriv_blend_shift_le g n
  let A : ℝ := 2 * (C₀ + Cp) + 1
  have hA1 : 1 ≤ A := by dsimp only [A]; linarith
  obtain ⟨CT, MT, hCT_nn, hMT_nn, hT_comp⟩ :=
    exists_comp_decay_on_ball (r := rT) (r' := rT / 2) (by positivity) (by linarith) hrT_sm (n + 1) hA1
  obtain ⟨CR, MR, hCR_nn, hMR_nn, hR_comp⟩ :=
    exists_comp_decay_on_ball (r := rR) (r' := rR / 2) (by positivity) (by linarith) hrR_sm n hA1
  let rmin : ℝ := min (rT / 2) (rR / 2)
  have hrmin_pos : 0 < rmin := lt_min (by positivity) (by positivity)
  let S₀ : ℝ := max 5 (2 + Real.log (A / rmin))
  have hS₀4 : 4 < S₀ := lt_of_lt_of_le (by norm_num) (le_max_left _ _)
  let L₁ : (PlaneCoord →L[ℝ] (I.R →L[ℝ] I.R)) →L[ℝ] Mat I :=
    (ContinuousLinearMap.compL ℝ I.R (PlaneCoord →L[ℝ] I.R) (Values I) (symbolCLM g j)).comp
      (flipCLM PlaneCoord I.R I.R)
  have hL₁_bound : ∀ A : PlaneCoord →L[ℝ] (I.R →L[ℝ] I.R), ‖L₁ A‖ ≤ ‖symbolCLM g j‖ * ‖A‖ := fun A =>
    ContinuousLinearMap.opNorm_le_bound _ (mul_nonneg (norm_nonneg (symbolCLM g j)) (norm_nonneg A)) fun v => by
      have hflip : ‖A.flip v‖ ≤ ‖A‖ * ‖v‖ :=
        ContinuousLinearMap.opNorm_le_bound _ (mul_nonneg (norm_nonneg A) (norm_nonneg v)) fun u => by
          calc ‖A.flip v u‖ = ‖A u v‖ := rfl
            _ ≤ ‖A u‖ * ‖v‖ := ContinuousLinearMap.le_opNorm (A u) v
            _ ≤ (‖A‖ * ‖u‖) * ‖v‖ := mul_le_mul_of_nonneg_right (ContinuousLinearMap.le_opNorm A u) (norm_nonneg v)
            _ = ‖A‖ * ‖v‖ * ‖u‖ := by ring
      calc ‖L₁ A v‖ = ‖symbolCLM g j (A.flip v)‖ := rfl
        _ ≤ ‖symbolCLM g j‖ * ‖A.flip v‖ := ContinuousLinearMap.le_opNorm (symbolCLM g j) (A.flip v)
        _ ≤ ‖symbolCLM g j‖ * (‖A‖ * ‖v‖) := mul_le_mul_of_nonneg_left hflip (norm_nonneg (symbolCLM g j))
        _ = ‖symbolCLM g j‖ * ‖A‖ * ‖v‖ := by ring
  let Bcomp₁ : Mat I →L[ℝ] (I.R →L[ℝ] I.R) →L[ℝ] Mat I :=
    ContinuousLinearMap.compL ℝ I.R I.R (Values I)
  let Bcomp₂ : (Values I →L[ℝ] Values I) →L[ℝ] Mat I →L[ℝ] Mat I :=
    ContinuousLinearMap.compL ℝ I.R (Values I) (Values I)
  let Bsmul : ℝ →L[ℝ] Mat I →L[ℝ] Mat I := ContinuousLinearMap.lsmul ℝ ℝ
  let BT_bound : ℝ := MT + CT
  have hBT_nn : 0 ≤ BT_bound := add_nonneg hMT_nn hCT_nn
  let C_inner : ℝ := ‖symbolCLM g j‖ * CT +
    (2 ^ n : ℝ) * CR * BT_bound +
    (2 ^ n : ℝ) * (‖formMapCLM I‖ * BT_bound) * CR
  have hCi_nn : 0 ≤ C_inner := by
    dsimp only [C_inner]
    exact add_nonneg (add_nonneg (mul_nonneg (norm_nonneg (symbolCLM g j)) hCT_nn) (by positivity))
      (mul_nonneg (mul_nonneg (by positivity) (mul_nonneg (norm_nonneg (formMapCLM I)) hBT_nn)) hCR_nn)
  let C : ℝ := 1 + (2 ^ n : ℝ) * Cχ * C_inner
  have hC_pos : 0 < C := by
    dsimp only [C]
    have hnn : 0 ≤ (2 ^ n : ℝ) * Cχ * C_inner := by positivity
    linarith
  refine ⟨C, S₀, hC_pos, hS₀4, ?_⟩
  intro p hp ha hS_ge
  have hS : 4 < length (p.1 j) := lt_of_lt_of_le hS₀4 hS_ge
  -- Pointwise ContDiffAt and derivative bounds at any `y ∈ interior (p.1 j)`
  have hpt : ∀ y ∈ interior (p.1 j),
      ContDiffAt ℝ ∞ (M_mat g R p j b) y ∧
      ∀ l ≤ n, (y 1 < length (p.1 j) - 1 → iteratedFDeriv ℝ l (M_mat g R p j b) y = 0) ∧
        ‖iteratedFDeriv ℝ l (M_mat g R p j b) y‖ ≤ C * Real.exp (-y 1) := by
    intro y hy
    by_cases hlt : y 1 < length (p.1 j) - 1
    · have hev := M_mat_eventuallyEq_zero_of_lt (R := R) hg hp j ha b hy.1 hlt
      refine ⟨contDiffAt_const.congr_of_eventuallyEq hev, fun l _ => ?_⟩
      have h0 : iteratedFDeriv ℝ l (M_mat g R p j b) y = 0 := by
        rw [eventuallyEq_iteratedFDeriv hev l]
        cases l with
        | zero => ext; simp
        | succ l' => rw [iteratedFDeriv_const_of_ne (Nat.succ_ne_zero l')]; rfl
      exact ⟨fun _ => h0, by rw [h0, norm_zero]; positivity⟩
    · by_cases hgt : 4 * length (p.1 j) < y 1
      · have hev := M_mat_eventuallyEq_zero_of_gt (R := R) (p := p) j b hgt
        refine ⟨contDiffAt_const.congr_of_eventuallyEq hev, fun l _ => ?_⟩
        have h0 : iteratedFDeriv ℝ l (M_mat g R p j b) y = 0 := by
          rw [eventuallyEq_iteratedFDeriv hev l]
          cases l with
          | zero => ext; simp
          | succ l' => rw [iteratedFDeriv_const_of_ne (Nat.succ_ne_zero l')]; rfl
        exact ⟨fun h => absurd h hlt, by rw [h0, norm_zero]; positivity⟩
      · push_neg at hlt hgt
        have hy1 : 1 ≤ y 1 := by linarith
        have hy5 : y 1 < 5 * length (p.1 j) - 1 := by linarith
        have ht_le1 : Real.exp (-y 1) ≤ 1 := Real.exp_le_one_iff.mpr (by linarith)
        have hAt_le : A * Real.exp (-y 1) ≤ rmin := by
          have hlog : Real.log (A / rmin) ≤ y 1 := by
            have : 2 + Real.log (A / rmin) ≤ S₀ := le_max_right _ _
            linarith
          have hexp : Real.exp (-y 1) ≤ rmin / A := by
            calc Real.exp (-y 1) ≤ Real.exp (-Real.log (A / rmin)) :=
                  Real.exp_le_exp.mpr (by linarith)
              _ = (Real.exp (Real.log (A / rmin)))⁻¹ := Real.exp_neg _
              _ = (A / rmin)⁻¹ := by rw [Real.exp_log (div_pos (by linarith) hrmin_pos)]
              _ = rmin / A := inv_div A rmin
          have hmul := mul_le_mul_of_nonneg_left hexp (show 0 ≤ A by linarith)
          rwa [mul_div_cancel₀ _ (by linarith : A ≠ 0)] at hmul
        have hx0_cd := (hC₀ y hy1).1
        have hxp_cd := (hCp p hp ha y hy1 hy5).1
        -- 1. Bounds on `w(z) = (x_0 z, x_p z)` and `T = transportGerm ∘ w`
        let w : PlaneCoord → I.V × I.V := fun z => (position g 0 j b z, position g p j b z)
        have hw_cd : ContDiffAt ℝ ∞ w y := hx0_cd.prod hxp_cd
        have hw_b : ∀ m ≤ n + 1, ‖iteratedFDeriv ℝ m w y‖ ≤ A * Real.exp (-y 1) := by
          intro m hm
          have h1 := norm_iteratedFDeriv_prod_le hx0_cd hxp_cd m
          have h2 := (hC₀ y hy1).2 m hm
          have h3 := (hCp p hp ha y hy1 hy5).2 m hm
          have hexp_nn := (Real.exp_pos (-y 1)).le
          calc ‖iteratedFDeriv ℝ m w y‖
              ≤ C₀ * Real.exp (-y 1) + Cp * Real.exp (-y 1) := by linarith
            _ = (C₀ + Cp) * Real.exp (-y 1) := by ring
            _ ≤ A * Real.exp (-y 1) := mul_le_mul_of_nonneg_right (by dsimp only [A]; linarith) hexp_nn
        have hw0 : ‖w y‖ ≤ A * Real.exp (-y 1) := by
          simpa [norm_iteratedFDeriv_zero] using hw_b 0 (Nat.zero_le _)
        have hT_res := hT_comp (Real.exp_pos _).le ht_le1 hw_cd hw0
          (le_trans hAt_le (min_le_left _ _)) (fun m _ hm => hw_b m hm)
        have hopen5 : IsOpen {z : PlaneCoord | 0 < z 1 ∧ z 1 < 5 * length (p.1 j)} :=
          (isOpen_lt continuous_const (ContinuousLinearMap.continuous (EuclideanSpace.proj 1))).inter
            (isOpen_lt (ContinuousLinearMap.continuous (EuclideanSpace.proj 1)) continuous_const)
        have hT_ev : T g p j b =ᶠ[𝓝 y] transportGerm g j ∘ w := by
          filter_upwards [hopen5.mem_nhds ⟨by linarith, by linarith⟩] with z hz
          exact T_eq_transportGerm hg hp j ha b hz.1 hz.2
        have hT_cd : ContDiffAt ℝ ∞ (T g p j b) y := hT_res.1.congr_of_eventuallyEq hT_ev
        have hT_b_all : ∀ i ≤ n, ‖iteratedFDeriv ℝ i (T g p j b) y‖ ≤ BT_bound := by
          intro i hi
          rw [eventuallyEq_iteratedFDeriv hT_ev i]
          cases i with
          | zero =>
            rw [norm_iteratedFDeriv_zero]
            have := hT_res.2.1; dsimp only [BT_bound]; linarith
          | succ i' =>
            have h1 := hT_res.2.2.2 (i' + 1) (Nat.succ_pos _) (by omega)
            have h2 : CT * Real.exp (-y 1) ≤ CT := by nlinarith [hCT_nn, ht_le1]
            dsimp only [BT_bound]; linarith
        -- 2. Bounds on `R_0` and `R_p`
        let jet0 : PlaneCoord → I.V × (PlaneCoord →L[ℝ] I.V) :=
          fun z => (position g 0 j b z, fderiv ℝ (position g 0 j b) z)
        let jetp : PlaneCoord → I.V × (PlaneCoord →L[ℝ] I.V) :=
          fun z => (position g p j b z, fderiv ℝ (position g p j b) z)
        have hjet0_cd : ContDiffAt ℝ ∞ jet0 y :=
          hx0_cd.prod (hx0_cd.fderiv_right (by exact_mod_cast le_top))
        have hjetp_cd : ContDiffAt ℝ ∞ jetp y :=
          hxp_cd.prod (hxp_cd.fderiv_right (by exact_mod_cast le_top))
        have hjet0_b : ∀ m ≤ n, ‖iteratedFDeriv ℝ m jet0 y‖ ≤ A * Real.exp (-y 1) := by
          intro m hm
          have h1 := norm_iteratedFDeriv_prod_le hx0_cd (hx0_cd.fderiv_right (by exact_mod_cast le_top)) m
          rw [norm_iteratedFDeriv_fderiv] at h1
          have h2 := (hC₀ y hy1).2 m (by omega)
          have h3 := (hC₀ y hy1).2 (m + 1) (by omega)
          calc ‖iteratedFDeriv ℝ m jet0 y‖
              ≤ (C₀ + C₀) * Real.exp (-y 1) := by linarith
            _ ≤ A * Real.exp (-y 1) := mul_le_mul_of_nonneg_right (by dsimp only [A]; linarith) (Real.exp_pos _).le
        have hjetp_b : ∀ m ≤ n, ‖iteratedFDeriv ℝ m jetp y‖ ≤ A * Real.exp (-y 1) := by
          intro m hm
          have h1 := norm_iteratedFDeriv_prod_le hxp_cd (hxp_cd.fderiv_right (by exact_mod_cast le_top)) m
          rw [norm_iteratedFDeriv_fderiv] at h1
          have h2 := (hCp p hp ha y hy1 hy5).2 m (by omega)
          have h3 := (hCp p hp ha y hy1 hy5).2 (m + 1) (by omega)
          calc ‖iteratedFDeriv ℝ m jetp y‖
              ≤ (Cp + Cp) * Real.exp (-y 1) := by linarith
            _ ≤ A * Real.exp (-y 1) := mul_le_mul_of_nonneg_right (by dsimp only [A]; linarith) (Real.exp_pos _).le
        have hR0_res := hR_comp (Real.exp_pos _).le ht_le1 hjet0_cd
          (by simpa [norm_iteratedFDeriv_zero] using hjet0_b 0 (Nat.zero_le _))
          (le_trans hAt_le (min_le_right _ _)) (fun m _ hm => hjet0_b m hm)
        have hRp_res := hR_comp (Real.exp_pos _).le ht_le1 hjetp_cd
          (by simpa [norm_iteratedFDeriv_zero] using hjetp_b 0 (Nat.zero_le _))
          (le_trans hAt_le (min_le_right _ _)) (fun m _ hm => hjetp_b m hm)
        have hR0_b : ∀ i ≤ n, ‖iteratedFDeriv ℝ i (R j ∘ jet0) y‖ ≤ CR * Real.exp (-y 1) := by
          intro i hi
          cases i with
          | zero => simpa [norm_iteratedFDeriv_zero] using hR0_res.2.2.1 hR0
          | succ i' => exact hR0_res.2.2.2 (i' + 1) (Nat.succ_pos _) hi
        have hRp_b : ∀ i ≤ n, ‖iteratedFDeriv ℝ i (R j ∘ jetp) y‖ ≤ CR * Real.exp (-y 1) := by
          intro i hi
          cases i with
          | zero => simpa [norm_iteratedFDeriv_zero] using hRp_res.2.2.1 hR0
          | succ i' => exact hRp_res.2.2.2 (i' + 1) (Nat.succ_pos _) hi
        -- 3. Combine the three terms and multiply by `rhoF`
        let term1 : PlaneCoord → Mat I := fun z => L₁ (fderiv ℝ (T g p j b) z)
        let term2 : PlaneCoord → Mat I := fun z => Bcomp₁ ((R j ∘ jetp) z) (T g p j b z)
        let term3 : PlaneCoord → Mat I := fun z => Bcomp₂ (formMapCLM I (T g p j b z)) ((R j ∘ jet0) z)
        let inner : PlaneCoord → Mat I := fun z => term1 z + term2 z - term3 z
        have hM_eq : M_mat g R p j b = fun z => Bsmul (rhoF g (p.1 j) z) (inner z) := by
          ext z v i; rfl
        have ht1_cd : ContDiffAt ℝ ∞ term1 y :=
          L₁.contDiff.contDiffAt.comp y (hT_cd.fderiv_right (by exact_mod_cast le_top))
        have ht2_cd : ContDiffAt ℝ ∞ term2 y :=
          Bcomp₁.isBoundedBilinearMap.contDiff.comp_contDiffAt y (hRp_res.1.prod hT_cd)
        have hTf_cd : ContDiffAt ℝ ∞ (fun z => formMapCLM I (T g p j b z)) y :=
          (formMapCLM I).contDiff.contDiffAt.comp y hT_cd
        have ht3_cd : ContDiffAt ℝ ∞ term3 y :=
          Bcomp₂.isBoundedBilinearMap.contDiff.comp_contDiffAt y (hTf_cd.prod hR0_res.1)
        have hinner_cd : ContDiffAt ℝ ∞ inner y := (ht1_cd.add ht2_cd).sub ht3_cd
        have hrho_cd : ContDiffAt ℝ ∞ (rhoF g (p.1 j)) y := (contDiff_rhoF g (p.1 j)).contDiffAt
        refine ⟨by rw [hM_eq]; exact Bsmul.isBoundedBilinearMap.contDiff.comp_contDiffAt y (hrho_cd.prod hinner_cd), ?_⟩
        intro l hl
        refine ⟨fun h => absurd h (not_lt.mpr hlt), ?_⟩
        have hinner_b : ∀ i ≤ n, ‖iteratedFDeriv ℝ i inner y‖ ≤ C_inner * Real.exp (-y 1) := by
          intro i hi
          have hadd_sub : iteratedFDeriv ℝ i inner y =
              iteratedFDeriv ℝ i term1 y + iteratedFDeriv ℝ i term2 y - iteratedFDeriv ℝ i term3 y := by
            rw [show inner = fun z => (term1 z + term2 z) - term3 z from rfl,
              iteratedFDeriv_sub_at' i (ht1_cd.add ht2_cd) ht3_cd,
              iteratedFDeriv_add_at' i (ht1_cd.of_le (by exact_mod_cast le_top))
                (ht2_cd.of_le (by exact_mod_cast le_top))]
          rw [hadd_sub]
          have hb1 : ‖iteratedFDeriv ℝ i term1 y‖ ≤ (‖symbolCLM g j‖ * CT) * Real.exp (-y 1) := by
            have h1 := norm_iteratedFDeriv_clm_comp_bound L₁ (norm_nonneg (symbolCLM g j)) hL₁_bound
              (hT_cd.fderiv_right (by exact_mod_cast le_top)) i
            rw [norm_iteratedFDeriv_fderiv, eventuallyEq_iteratedFDeriv hT_ev (i + 1)] at h1
            have h2 := hT_res.2.2.2 (i + 1) (Nat.succ_pos _) (Nat.succ_le_succ hi)
            calc ‖iteratedFDeriv ℝ i term1 y‖
                ≤ ‖symbolCLM g j‖ * (CT * Real.exp (-y 1)) :=
                  le_trans h1 (mul_le_mul_of_nonneg_left h2 (norm_nonneg (symbolCLM g j)))
              _ = (‖symbolCLM g j‖ * CT) * Real.exp (-y 1) := by ring
          have hb2 : ‖iteratedFDeriv ℝ i term2 y‖ ≤
              ((2 ^ n : ℝ) * CR * BT_bound) * Real.exp (-y 1) := by
            have := norm_iteratedFDeriv_bilinear_decay Bcomp₁
              (fun u v => by rw [one_mul]; exact ContinuousLinearMap.opNorm_comp_le u v)
              hRp_res.1 hT_cd
              (mul_nonneg hCR_nn (Real.exp_pos _).le) hBT_nn hRp_b hT_b_all hi
            linarith [show (2 ^ n : ℝ) * (CR * Real.exp (-y 1)) * BT_bound =
              ((2 ^ n : ℝ) * CR * BT_bound) * Real.exp (-y 1) by ring]
          have hTf_b : ∀ m ≤ n, ‖iteratedFDeriv ℝ m (fun z => formMapCLM I (T g p j b z)) y‖ ≤
              ‖formMapCLM I‖ * BT_bound := fun m hm =>
            le_trans (norm_iteratedFDeriv_clm_comp_le (formMapCLM I) hT_cd m)
              (mul_le_mul_of_nonneg_left (hT_b_all m hm) (norm_nonneg (formMapCLM I)))
          have hb3 : ‖iteratedFDeriv ℝ i term3 y‖ ≤
              ((2 ^ n : ℝ) * (‖formMapCLM I‖ * BT_bound) * CR) * Real.exp (-y 1) := by
            have := norm_iteratedFDeriv_bilinear_decay Bcomp₂
              (fun u v => by rw [one_mul]; exact ContinuousLinearMap.opNorm_comp_le u v)
              hTf_cd hR0_res.1
              (mul_nonneg (norm_nonneg (formMapCLM I)) hBT_nn) (mul_nonneg hCR_nn (Real.exp_pos _).le)
              hTf_b hR0_b hi
            linarith [show (2 ^ n : ℝ) * (‖formMapCLM I‖ * BT_bound) * (CR * Real.exp (-y 1)) =
              ((2 ^ n : ℝ) * (‖formMapCLM I‖ * BT_bound) * CR) * Real.exp (-y 1) by ring]
          calc ‖iteratedFDeriv ℝ i term1 y + iteratedFDeriv ℝ i term2 y - iteratedFDeriv ℝ i term3 y‖
              ≤ ‖iteratedFDeriv ℝ i term1 y + iteratedFDeriv ℝ i term2 y‖ + ‖iteratedFDeriv ℝ i term3 y‖ :=
                norm_sub_le _ _
            _ ≤ ‖iteratedFDeriv ℝ i term1 y‖ + ‖iteratedFDeriv ℝ i term2 y‖ + ‖iteratedFDeriv ℝ i term3 y‖ :=
                add_le_add_right (norm_add_le _ _) _
            _ ≤ C_inner * Real.exp (-y 1) := by dsimp only [C_inner]; linarith
        rw [hM_eq]
        have hfin := norm_iteratedFDeriv_bilinear_decay Bsmul
          (fun c v => by
            rw [one_mul]
            exact ContinuousLinearMap.opNorm_le_bound _ (mul_nonneg (norm_nonneg c) (norm_nonneg v)) fun u => by
              change ‖c • v u‖ ≤ ‖c‖ * ‖v‖ * ‖u‖
              rw [norm_smul, mul_assoc]
              exact mul_le_mul_of_nonneg_left (ContinuousLinearMap.le_opNorm v u) (norm_nonneg c))
          hrho_cd hinner_cd
          hCχ_nn (mul_nonneg hCi_nn (Real.exp_pos _).le)
          (fun i hi => hCχ (4 * length (p.1 j)) i hi y) hinner_b hl
        calc ‖iteratedFDeriv ℝ l (fun z => Bsmul (rhoF g (p.1 j) z) (inner z)) y‖
            ≤ ((2 ^ n : ℝ) * Cχ * C_inner) * Real.exp (-y 1) := by
              linarith [show (2 ^ n : ℝ) * Cχ * (C_inner * Real.exp (-y 1)) =
                ((2 ^ n : ℝ) * Cχ * C_inner) * Real.exp (-y 1) by ring]
          _ ≤ C * Real.exp (-y 1) :=
              mul_le_mul_of_nonneg_right (by dsimp only [C]; linarith) (Real.exp_pos _).le
  exact ⟨fun y hy => (hpt y hy).1.contDiffWithinAt, fun y hy => (hpt y hy).2⟩

/-! ### 4. Assembly of `Bounds` eventually near `p = 0` -/

theorem eventually_bounds (hg : g.Good) {R : Fin g.D.N → Coeff I}
    (hR : ∀ j, R j 0 = 0 ∧ ∃ U ∈ 𝓝 (0 : I.V × (PlaneCoord →L[ℝ] I.V)), ContDiffOn ℝ ∞ (R j) U) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ p in 𝓝 (0 : g.D.P), ∀ j, p.1 j ≠ 0 →
      Bounds I (g.D.k - 1) C (p.1 j) (M_mat g R p j) (K_mat g p j) := by
  obtain ⟨CK, hCK_pos, hK⟩ := K_mat_bounds g (g.D.k - 1)
  have hM_all : ∀ (jb : Fin g.D.N × Bool),
      ∃ (C S₀ : ℝ), 0 < C ∧ 4 < S₀ ∧ ∀ (p : g.D.P), p ∈ g.D.Ω → p.1 jb.1 ≠ 0 →
        S₀ ≤ length (p.1 jb.1) →
        ContDiffOn ℝ ∞ (M_mat g R p jb.1 jb.2) (interior (p.1 jb.1)) ∧
        ∀ y ∈ interior (p.1 jb.1), ∀ l ≤ g.D.k - 1,
          (y 1 < length (p.1 jb.1) - 1 → iteratedFDeriv ℝ l (M_mat g R p jb.1 jb.2) y = 0) ∧
          ‖iteratedFDeriv ℝ l (M_mat g R p jb.1 jb.2) y‖ ≤ C * Real.exp (-y 1) := by
    intro ⟨j, b⟩
    obtain ⟨hR0, U, hU, hR_sm⟩ := hR j
    exact M_mat_bounds_node hg j b (g.D.k - 1) hR0 hU hR_sm
  choose CM SM hCM_pos hSM4 hM_node using hM_all
  let C : ℝ := CK + ∑ jb : Fin g.D.N × Bool, CM jb
  let Smax : ℝ := 5 + ∑ jb : Fin g.D.N × Bool, SM jb
  have hC_pos : 0 < C := by
    have : 0 ≤ ∑ jb : Fin g.D.N × Bool, CM jb := Finset.sum_nonneg fun jb _ => (hCM_pos jb).le
    dsimp only [C]; linarith
  refine ⟨C, hC_pos, ?_⟩
  have hΩ_nhds : g.D.Ω ∈ 𝓝 (0 : g.D.P) :=
    hg.1.2.2.2.2.2.2.2.2.2.2.2.2.1.mem_nhds hg.1.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  let δ : ℝ := Real.exp (-6 * Smax)
  have hδ_pos : 0 < δ := Real.exp_pos _
  have hsmall_nhds : {p : g.D.P | ∀ j, ‖p.1 j‖ < δ} ∈ 𝓝 (0 : g.D.P) := by
    have hcont : Continuous (fun p : g.D.P => p.1) := continuous_fst
    have hopen : IsOpen {p : g.D.P | ∀ j, ‖p.1 j‖ < δ} := by
      have : {p : g.D.P | ∀ j, ‖p.1 j‖ < δ} = ⋂ j : Fin g.D.N, {p : g.D.P | ‖p.1 j‖ < δ} := by
        ext p; simp
      rw [this]
      exact isOpen_iInter_of_finite fun j =>
        isOpen_lt ((continuous_apply j).comp hcont).norm continuous_const
    exact hopen.mem_nhds fun j => by simpa using hδ_pos
  filter_upwards [hΩ_nhds, hsmall_nhds] with p hp hsmall
  intro j ha b
  have hS_ge : SM (j, b) ≤ length (p.1 j) := by
    have hnorm_pos : 0 < ‖p.1 j‖ := norm_pos_iff.mpr ha
    have hlog : Real.log ‖p.1 j‖ < -6 * Smax := by
      have h1 := Real.log_lt_log hnorm_pos (hsmall j)
      rwa [Real.log_exp] at h1
    have hSmax_ge : SM (j, b) ≤ Smax := by
      have h1 : SM (j, b) ≤ ∑ jb : Fin g.D.N × Bool, SM jb :=
        Finset.single_le_sum (fun jb _ => by linarith [hSM4 jb]) (Finset.mem_univ (j, b))
      dsimp only [Smax]; linarith
    unfold length
    linarith
  obtain ⟨hM_sm, hM_b⟩ := hM_node (j, b) p hp ha hS_ge
  obtain ⟨hK_sm, hK_b⟩ := hK p j b
  have hCM_le : CM (j, b) ≤ C := by
    have h1 : CM (j, b) ≤ ∑ jb : Fin g.D.N × Bool, CM jb :=
      Finset.single_le_sum (fun jb _ => (hCM_pos jb).le) (Finset.mem_univ (j, b))
    dsimp only [C]; linarith
  have hCK_le : CK ≤ C := by
    have : 0 ≤ ∑ jb : Fin g.D.N × Bool, CM jb := Finset.sum_nonneg fun jb _ => (hCM_pos jb).le
    dsimp only [C]; linarith
  refine ⟨hM_sm, hK_sm, fun y hy l hl => ?_⟩
  obtain ⟨hM0, hM_dec⟩ := hM_b y hy l hl
  obtain ⟨hK0, hK_bd⟩ := hK_b y hy l hl
  exact ⟨hM0, le_trans hM_dec (mul_le_mul_of_nonneg_right hCM_le (Real.exp_pos _).le),
    hK0, le_trans hK_bd hCK_le⟩

end ImplicitAtlas.Impl.Full.GW.AtlasRegularity.GeometricFamily.TwoPaths.NeckDefect.Commutator
