import ImplicitAtlas.Impl.Full.EL.CylindricalFredholm.KernelRange.Jets
import ImplicitAtlas.Impl.Full.EL.CylindricalFredholm.Realization.Op.Ends

/-!
# Tools for the estimate on an end

Bounds for Leibniz expansions in terms of the derivatives of the coefficient, the two sided cut off,
and extension by zero of jets vanishing near the start of the end.
-/

noncomputable section
namespace ImplicitAtlas.Impl.Full.EL.CylindricalFredholm.KernelRange
open ImplicitAtlas.Full.EL MeasureTheory Filter Set Matrix
open ImplicitAtlas.Impl.Full.EL.CylindricalFredholm.Realization.Op
open ImplicitAtlas.Impl.Full.XP.TerminalAnalysis.RecoveredFredholm.Elliptic.Normalization
  (extWd_congr extWd_unique extMem_idx)
open scoped ENNReal Topology ContDiff

/-! ### The geometry of an end -/

def sg : EndDirection → ℝ
  | .positive => 1
  | .negative => -1

theorem sg_cases (dir : EndDirection) : sg dir = 1 ∨ sg dir = -1 := by
  cases dir
  · exact Or.inl rfl
  · exact Or.inr rfl

theorem abs_sg (dir : EndDirection) : |sg dir| = 1 := by
  cases dir <;> simp [sg]

theorem end_distance (dir : EndDirection) (N : ℝ) (y : PlaneCoord) :
    (dir.region N).distance y = sg dir * (y 1 - N) := by
  cases dir <;> simp [EndDirection.region, CylinderRegion.distance, sg]

theorem end_strip (dir : EndDirection) (N : ℝ) :
    (dir.region N).strip = {y : PlaneCoord | 0 < sg dir * (y 1 - N)} := by
  cases dir
  · ext y
    show N < y 1 ↔ 0 < 1 * (y 1 - N)
    rw [one_mul, sub_pos]
  · ext y
    show y 1 < N ↔ 0 < -1 * (y 1 - N)
    constructor <;> intro h <;> linarith

theorem end_extStrip (dir : EndDirection) (N : ℝ) :
    (dir.region (dir.extend N)).strip = {y : PlaneCoord | -1 < sg dir * (y 1 - N)} := by
  cases dir
  · ext y
    show N - 1 < y 1 ↔ -1 < 1 * (y 1 - N)
    constructor <;> intro h <;> linarith
  · ext y
    show y 1 < N + 1 ↔ -1 < -1 * (y 1 - N)
    constructor <;> intro h <;> linarith

theorem end_period (dir : EndDirection) (N : ℝ) (y : PlaneCoord) (h0 : y 0 ∈ Ico (0:ℝ) 1)
    (h1 : 0 < sg dir * (y 1 - N)) : y ∈ (dir.region N).period := by
  cases dir
  · simp only [sg, one_mul, sub_pos] at h1
    exact ⟨h0.1, h0.2, h1.le⟩
  · simp only [sg] at h1
    exact ⟨h0.1, h0.2, show y 1 ≤ N by linarith⟩

/-! ### Derivative bounds -/

theorem deriv_eq_of_eqOn {f g : PlaneCoord → ℝ} {s : Set PlaneCoord} (hs : IsOpen s)
    (h : EqOn f g s) {x : PlaneCoord} (hx : x ∈ s) (m : ℕ) :
    iteratedFDeriv ℝ m f x = iteratedFDeriv ℝ m g x := by
  rw [← iteratedFDerivWithin_of_isOpen m hs hx, ← iteratedFDerivWithin_of_isOpen m hs hx]
  exact iteratedFDerivWithin_congr h hx m

theorem norm_deriv_dir {U : Set PlaneCoord} (hU : IsOpen U) {c : PlaneCoord → ℝ}
    (hc : SmoothOnAll U c) {v : PlaneCoord} (hv : ‖v‖ ≤ 1) {x : PlaneCoord} (hx : x ∈ U) (j : ℕ) :
    ‖iteratedFDeriv ℝ j (fun y => fderiv ℝ c y v) x‖ ≤ ‖iteratedFDeriv ℝ (j + 1) c x‖ := by
  have hf : ContDiffAt ℝ (j : ℕ∞) (fderiv ℝ c) x :=
    (((hc (j + 1)).contDiffAt (hU.mem_nhds hx)).fderiv_right (m := (j : ℕ∞))
      (by exact_mod_cast le_rfl))
  have e : (fun y => fderiv ℝ c y v) =
      (ContinuousLinearMap.apply ℝ ℝ v) ∘ fderiv ℝ c := rfl
  rw [e]
  rw [(ContinuousLinearMap.apply ℝ ℝ v).iteratedFDeriv_comp_left hf le_rfl]
  refine (ContinuousLinearMap.norm_compContinuousMultilinearMap_le _ _).trans ?_
  rw [norm_iteratedFDeriv_fderiv]
  refine le_trans (mul_le_mul_of_nonneg_right ?_ (norm_nonneg _)) (one_mul _).le
  refine ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun L => ?_
  rw [one_mul, ContinuousLinearMap.apply_apply]
  refine (L.le_opNorm v).trans ?_
  exact (mul_le_mul_of_nonneg_left hv (norm_nonneg _)).trans (mul_one _).le

theorem norm_planeDir (d : Fin 2) : ‖planeDir d‖ ≤ 1 := by
  simp [planeDir]

/-- A Leibniz expansion is bounded by the derivatives of its coefficient. -/
theorem terms_bound {U : Set PlaneCoord} (hU : IsOpen U) {α : PlaneCoord → ℝ}
    (hα : SmoothOnAll U α) {n : ℕ} {ab : ℕ × ℕ} (hab : ab.1 + ab.2 ≤ n) {x : PlaneCoord}
    (hx : x ∈ U) {B : ℝ} (hB : 0 ≤ B) (h : ∀ m ≤ n, ‖iteratedFDeriv ℝ m α x‖ ≤ B)
    (G : ℕ × ℕ → PlaneCoord → ℝ) :
    |evalTerms (termsXY α ab.2 ab.1) G x| ≤
      2 ^ n * B * ∑ cd ∈ chartMultiIndices n, |G cd x| := by
  -- the coefficients are iterated directional derivatives
  let P : ℕ → LeibnizTerm → Prop := fun m t => SmoothOnAll U t.1 ∧
    ∀ j, ‖iteratedFDeriv ℝ j t.1 x‖ ≤ ‖iteratedFDeriv ℝ (m + j) α x‖
  have step : ∀ (v : PlaneCoord), ‖v‖ ≤ 1 → ∀ (e : ℕ × ℕ → ℕ × ℕ) (L : List LeibnizTerm) (m : ℕ),
      (∀ t ∈ L, ∃ q ≤ m, P q t) → ∀ t ∈ stepTerms v e L, ∃ q ≤ m + 1, P q t := by
    intro v hv e L m hL t ht
    rcases List.mem_append.1 ht with ht | ht
    · obtain ⟨s, hs, rfl⟩ := List.mem_map.1 ht
      obtain ⟨q, hq, a, b⟩ := hL s hs
      exact ⟨q, by omega, a, b⟩
    · obtain ⟨s, hs, rfl⟩ := List.mem_map.1 ht
      obtain ⟨q, hq, a, b⟩ := hL s hs
      refine ⟨q + 1, by omega, a.dir hU v, fun j => ?_⟩
      refine (norm_deriv_dir hU a hv hx j).trans ((b (j + 1)).trans (le_of_eq ?_))
      rw [show q + (j + 1) = q + 1 + j by omega]
  have len : ∀ (v : PlaneCoord) (e : ℕ × ℕ → ℕ × ℕ) (L : List LeibnizTerm),
      (stepTerms v e L).length = 2 * L.length := by
    intro v e L
    simp [stepTerms, two_mul]
  have hy : ∀ j, (∀ t ∈ termsY α j, ∃ q ≤ j, P q t) ∧ (termsY α j).length = 2 ^ j := by
    intro j
    induction j with
    | zero =>
      refine ⟨fun t ht => ?_, rfl⟩
      simp only [termsY, List.mem_singleton] at ht
      subst ht
      exact ⟨0, le_rfl, hα, fun j => by rw [Nat.zero_add]⟩
    | succ j ih =>
      refine ⟨step _ (norm_planeDir 1) _ _ _ ih.1, ?_⟩
      rw [termsY, len, ih.2, pow_succ']
  have hxy : ∀ i j, (∀ t ∈ termsXY α j i, ∃ q ≤ j + i, P q t) ∧
      (termsXY α j i).length = 2 ^ (j + i) := by
    intro i
    induction i with
    | zero => exact fun j => hy j
    | succ i ih =>
      intro j
      refine ⟨step _ (norm_planeDir 0) _ _ _ (ih j).1, ?_⟩
      rw [termsXY, len, (ih j).2, ← pow_succ']
      exact congrArg _ (by omega)
  have idx : ∀ t ∈ termsXY α ab.2 ab.1, t.2 ∈ chartMultiIndices n := by
    intro t ht
    have hi := index_termsXY α ab.2 ab.1 t ht
    exact extMem_idx.mpr (by omega)
  have bnd : ∀ t ∈ termsXY α ab.2 ab.1, |t.1 x| ≤ B := by
    intro t ht
    obtain ⟨q, hq, -, b⟩ := (hxy ab.1 ab.2).1 t ht
    have := b 0
    rw [norm_iteratedFDeriv_zero, Real.norm_eq_abs, add_zero] at this
    exact this.trans (h q (by omega))
  set S : ℝ := ∑ cd ∈ chartMultiIndices n, |G cd x| with hS
  have S0 : 0 ≤ S := Finset.sum_nonneg fun _ _ => abs_nonneg _
  have main : ∀ L : List LeibnizTerm, (∀ t ∈ L, |t.1 x| ≤ B) →
      (∀ t ∈ L, t.2 ∈ chartMultiIndices n) → |evalTerms L G x| ≤ L.length * (B * S) := by
    intro L
    induction L with
    | nil => simp [evalTerms]
    | cons t L ih =>
      intro h1 h2
      have e : evalTerms (t :: L) G x = t.1 x * G t.2 x + evalTerms L G x := by
        simp [evalTerms]
      have a : |t.1 x * G t.2 x| ≤ B * S := by
        rw [abs_mul]
        exact mul_le_mul (h1 t (List.mem_cons_self _ _))
          (Finset.single_le_sum (f := fun cd => |G cd x|) (fun _ _ => abs_nonneg _)
            (h2 t (List.mem_cons_self _ _))) (abs_nonneg _) hB
      have b := ih (fun s hs => h1 s (List.mem_cons_of_mem _ hs))
        (fun s hs => h2 s (List.mem_cons_of_mem _ hs))
      rw [e, List.length_cons]
      push_cast
      rw [add_mul, one_mul, add_comm (_ * _) (B * S)]
      exact (abs_add _ _).trans (add_le_add a b)
  refine (main _ bnd idx).trans ?_
  have le : (termsXY α ab.2 ab.1).length ≤ 2 ^ n := by
    rw [(hxy ab.1 ab.2).2]
    exact Nat.pow_le_pow_right (by norm_num) (by omega)
  have le' : ((termsXY α ab.2 ab.1).length : ℝ) ≤ 2 ^ n := by exact_mod_cast le
  rw [mul_assoc]
  exact mul_le_mul_of_nonneg_right le' (mul_nonneg hB S0)

theorem terms_meas {U : Set PlaneCoord} (hU : IsOpen U) {α : PlaneCoord → ℝ}
    (hα : SmoothOnAll U α) {n : ℕ} {ab : ℕ × ℕ} (hab : ab.1 + ab.2 ≤ n)
    {G : ℕ × ℕ → PlaneCoord → ℝ}
    (hG : ∀ cd : ℕ × ℕ, cd.1 + cd.2 ≤ n → AEStronglyMeasurable (G cd) (volume.restrict U)) :
    AEStronglyMeasurable (evalTerms (termsXY α ab.2 ab.1) G) (volume.restrict U) := by
  refine evalTerms_aemeasurable hU.measurableSet _ (fun t ht => ?_) G fun t ht => ?_
  · exact (smooth_termsXY hU hα ab.2 ab.1 t ht 0).continuousOn
  · have hi := index_termsXY α ab.2 ab.1 t ht
    exact hG t.2 (by omega)

theorem jet_meas {U : Set PlaneCoord} (hU : IsOpen U) {n : ℕ} (hn : 1 ≤ n) {f : PlaneCoord → ℝ}
    {F : ℕ × ℕ → PlaneCoord → ℝ} (hF : IsWordJet U n f F) (ab : ℕ × ℕ) (hab : ab.1 + ab.2 ≤ n) :
    AEStronglyMeasurable (F ab) (volume.restrict U) := by
  by_cases h : ab = (0, 0)
  · subst h
    have := hF.step hU (m := (0, 0)) (m' := (1, 0)) (extMem_idx.mpr (by simp))
      (extMem_idx.mpr (by simpa using hn)) (word_x (0, 0))
    exact this.1.aestronglyMeasurable
  · have hw : chartDirectionWord ab ≠ [] := by
      intro hw
      apply h
      simp only [chartDirectionWord, List.append_eq_nil, List.replicate_eq_nil] at hw
      exact Prod.ext hw.1 hw.2
    have := hF ab (extMem_idx.mpr hab)
    obtain ⟨v, w, e⟩ := List.exists_cons_of_ne_nil hw
    rw [e] at this
    obtain ⟨g, -, hd⟩ := this
    exact hd.2.1.aestronglyMeasurable

/-! ### Extension by zero -/

theorem weak_restrict {U W : Set PlaneCoord} (hU : IsOpen U) (hW : IsOpen W) (hWU : W ⊆ U)
    {v : PlaneCoord} {f g : PlaneCoord → ℝ} (h : chartWeakDeriv U v f g) :
    chartWeakDeriv W v f g := by
  refine ⟨h.1.mono_set hWU, h.2.1.mono_set hWU, fun φ hφ => ?_⟩
  have hφU : IsChartTestFunction U φ := ⟨hφ.1, hφ.2.1, hφ.2.2.trans hWU⟩
  have z1 : ∀ x ∉ W, φ x = 0 := fun x hx =>
    image_eq_zero_of_nmem_tsupport fun hm => hx (hφ.2.2 hm)
  have z2 : ∀ x ∉ W, fderiv ℝ φ x v = 0 := by
    intro x hx
    have : fderiv ℝ φ x = 0 := by
      by_contra hh
      exact hx (hφ.2.2 (support_fderiv_subset ℝ hh))
    simp [this]
  have key := h.2.2 φ hφU
  rw [setIntegral_eq_of_subset_of_forall_diff_eq_zero hU.measurableSet hWU
      (fun x hx => by rw [z2 x hx.2, mul_zero]),
    setIntegral_eq_of_subset_of_forall_diff_eq_zero hU.measurableSet hWU
      (fun x hx => by rw [z1 x hx.2, mul_zero])] at key
  exact key

theorem word_restrict {U W : Set PlaneCoord} (hU : IsOpen U) (hW : IsOpen W) (hWU : W ⊆ U) :
    ∀ (w : List PlaneCoord) (f g : PlaneCoord → ℝ), chartWeakDerivWord U w f g →
      chartWeakDerivWord W w f g
  | [], _, _, h => ae_restrict_of_ae_restrict_of_subset hWU h
  | _ :: w, f, _, ⟨h, h1, h2⟩ => ⟨h, word_restrict hU hW hWU w f h h1, weak_restrict hU hW hWU h2⟩

theorem word_zero (U : Set PlaneCoord) (w : List PlaneCoord) :
    chartWeakDerivWord U w (fun _ => 0) (fun _ => 0) := by
  induction w with
  | nil => exact Filter.EventuallyEq.rfl
  | cons v w ih => exact ⟨_, ih, weakConst U v 0⟩

theorem word_target {U : Set PlaneCoord} {w : List PlaneCoord} {f g g' : PlaneCoord → ℝ}
    (h : chartWeakDerivWord U w f g) (e : g =ᵐ[volume.restrict U] g') :
    chartWeakDerivWord U w f g' := by
  cases w with
  | nil => exact Filter.EventuallyEq.trans h e
  | cons v w =>
    obtain ⟨c, h1, h2⟩ := h
    exact ⟨c, h1, extWd_congr h2 Filter.EventuallyEq.rfl e⟩

variable (σ N : ℝ)

theorem continuous_dist : Continuous fun y : PlaneCoord => σ * (y 1 - N) :=
  continuous_const.mul ((continuous_coord 1).sub continuous_const)

theorem contDiff_dist : ContDiff ℝ ∞ fun y : PlaneCoord => σ * (y 1 - N) :=
  contDiff_const.mul ((contDiff_coord 1).sub contDiff_const)

theorem weak_extend {T : ℝ} (hT : 0 < T) {v : PlaneCoord} {h g : PlaneCoord → ℝ}
    (hd : chartWeakDeriv {y : PlaneCoord | 0 < σ * (y 1 - N)} v h g)
    (hz : ∀ y : PlaneCoord, σ * (y 1 - N) < T → h y = 0)
    (gz : ∀ y : PlaneCoord, σ * (y 1 - N) < T → g y = 0) : chartWeakDeriv univ v h g := by
  set d : PlaneCoord → ℝ := fun y => σ * (y 1 - N) with hdd
  set S : Set PlaneCoord := {y | 0 < d y} with hS
  have hSo : IsOpen S := isOpen_lt continuous_const (continuous_dist σ N)
  have li : ∀ q : PlaneCoord → ℝ, LocallyIntegrableOn q S volume →
      (∀ y, d y < T → q y = 0) → LocallyIntegrableOn q univ volume := by
    intro q hq qz
    rw [locallyIntegrableOn_univ]
    intro x
    by_cases hx : d x < T
    · have ho : IsOpen {y : PlaneCoord | d y < T} :=
        isOpen_lt (continuous_dist σ N) continuous_const
      refine ⟨{y | d y < T}, ho.mem_nhds hx, ?_⟩
      exact integrableOn_zero.congr_fun (fun y hy => (qz y hy).symm) ho.measurableSet
    · have hxS : x ∈ S := lt_of_lt_of_le hT (not_lt.1 hx)
      obtain ⟨t, ht, hi⟩ := hq x hxS
      rw [hSo.nhdsWithin_eq hxS] at ht
      exact ⟨t, ht, hi⟩
  refine ⟨li h hd.1 hz, li g hd.2.1 gz, fun φ hφ => ?_⟩
  set ψ : PlaneCoord → ℝ := fun y => Real.smoothTransition ((d y - T / 4) * (4 / T)) with hψ
  have ψs : ContDiff ℝ ∞ ψ :=
    Real.smoothTransition.contDiff.comp
      (((contDiff_dist σ N).sub contDiff_const).mul contDiff_const)
  have ψ1 : ∀ y, T / 2 ≤ d y → ψ y = 1 := by
    intro y hy
    refine Real.smoothTransition.one_of_one_le ?_
    rw [← mul_div_assoc, le_div_iff₀ hT]
    linarith
  have ψ0 : ∀ y, d y ≤ T / 4 → ψ y = 0 := by
    intro y hy
    refine Real.smoothTransition.zero_of_nonpos ?_
    exact mul_nonpos_of_nonpos_of_nonneg (by linarith) (by positivity)
  have htest : IsChartTestFunction S (fun y => ψ y * φ y) := by
    refine ⟨fun m => (contDiff_infty.1 ψs m).mul (hφ.1 m), hφ.2.1.mul_left, ?_⟩
    have h1 : tsupport (fun y => ψ y * φ y) ⊆ {y | T / 4 ≤ d y} := by
      refine closure_minimal (fun y hy => ?_) (isClosed_le continuous_const (continuous_dist σ N))
      by_contra hc
      exact hy (by simp [ψ0 y (le_of_lt (not_le.1 hc))])
    intro y hy
    exact lt_of_lt_of_le (by positivity : (0:ℝ) < T / 4) (h1 hy)
  have key := hd.2.2 _ htest
  rw [Measure.restrict_univ]
  have e1 : (∫ x in S, h x * (fderiv ℝ (fun y => ψ y * φ y) x) v) =
      ∫ x, h x * (fderiv ℝ φ x) v := by
    rw [← integral_indicator hSo.measurableSet]
    refine integral_congr_ae (Eventually.of_forall fun x => ?_)
    by_cases hx : d x < T
    · simp only [indicator, hz x hx, zero_mul, ite_self]
    · have hx' : T ≤ d x := not_lt.1 hx
      have hxS : x ∈ S := lt_of_lt_of_le hT hx'
      rw [indicator_of_mem hxS]
      have ev : (fun y => ψ y * φ y) =ᶠ[𝓝 x] φ := by
        have ho : IsOpen {y : PlaneCoord | T / 2 < d y} :=
          isOpen_lt continuous_const (continuous_dist σ N)
        filter_upwards [ho.mem_nhds (show T / 2 < d x by linarith)] with y hy
        rw [ψ1 y (le_of_lt hy), one_mul]
      rw [ev.fderiv_eq]
  have e2 : (∫ x in S, g x * (ψ x * φ x)) = ∫ x, g x * φ x := by
    rw [← integral_indicator hSo.measurableSet]
    refine integral_congr_ae (Eventually.of_forall fun x => ?_)
    by_cases hx : d x < T
    · simp only [indicator, gz x hx, zero_mul, ite_self]
    · have hx' : T ≤ d x := not_lt.1 hx
      have hxS : x ∈ S := lt_of_lt_of_le hT hx'
      rw [indicator_of_mem hxS, ψ1 x (by linarith), one_mul]
  rw [e1, e2] at key
  exact key

theorem word_extend {T : ℝ} (hT : 0 < T) {f : PlaneCoord → ℝ}
    (fz : ∀ y : PlaneCoord, σ * (y 1 - N) < T → f y = 0) :
    ∀ (w : List PlaneCoord) (g : PlaneCoord → ℝ), (∀ y : PlaneCoord, σ * (y 1 - N) < T → g y = 0) →
      chartWeakDerivWord {y : PlaneCoord | 0 < σ * (y 1 - N)} w f g →
      chartWeakDerivWord univ w f g
  | [], g, gz, h => by
    have hSo : IsOpen {y : PlaneCoord | 0 < σ * (y 1 - N)} :=
      isOpen_lt continuous_const (continuous_dist σ N)
    have h' := (ae_restrict_iff' hSo.measurableSet).1 h
    show f =ᵐ[volume.restrict univ] g
    rw [Measure.restrict_univ]
    filter_upwards [h'] with y hy
    by_cases hs : 0 < σ * (y 1 - N)
    · exact hy hs
    · have : σ * (y 1 - N) < T := lt_of_le_of_lt (not_lt.1 hs) hT
      rw [fz y this, gz y this]
  | v :: w, g, gz, ⟨h, h1, h2⟩ => by
    set d : PlaneCoord → ℝ := fun y => σ * (y 1 - N) with hdd
    set S : Set PlaneCoord := {y | 0 < d y} with hS
    set W : Set PlaneCoord := {y | 0 < d y ∧ d y < T} with hW
    have hSo : IsOpen S := isOpen_lt continuous_const (continuous_dist σ N)
    have hWo : IsOpen W := hSo.inter (isOpen_lt (continuous_dist σ N) continuous_const)
    have hWS : W ⊆ S := fun y hy => hy.1
    have f0 : f =ᵐ[volume.restrict W] fun _ => 0 :=
      (ae_restrict_iff' hWo.measurableSet).2 (Eventually.of_forall fun y hy => fz y hy.2)
    have h0 : h =ᵐ[volume.restrict W] fun _ => 0 :=
      weakWordUnique_ae W hWo w f (fun _ => 0) h (fun _ => 0) f0
        (word_restrict hSo hWo hWS w f h h1) (word_zero W w)
    set h' : PlaneCoord → ℝ := fun y => if d y < T then 0 else h y with hh'
    have eh : h =ᵐ[volume.restrict S] h' := by
      have a := (ae_restrict_iff' hWo.measurableSet).1 h0
      refine (ae_restrict_iff' hSo.measurableSet).2 ?_
      filter_upwards [a] with y hy hyS
      by_cases hyT : d y < T
      · rw [hh']
        simp only [if_pos hyT]
        exact hy ⟨hyS, hyT⟩
      · rw [hh']
        simp only [if_neg hyT]
    have hz' : ∀ y : PlaneCoord, σ * (y 1 - N) < T → h' y = 0 := fun y hy => by
      simp only [hh', hdd, if_pos hy]
    exact ⟨h', word_extend hT fz w h' hz' (word_target h1 eh),
      weak_extend σ N hT (extWd_congr h2 eh Filter.EventuallyEq.rfl) hz' gz⟩

theorem jet_extend {T : ℝ} (hT : 0 < T) {n : ℕ} {f : PlaneCoord → ℝ}
    {F : ℕ × ℕ → PlaneCoord → ℝ}
    (hF : IsWordJet {y : PlaneCoord | 0 < σ * (y 1 - N)} n f F)
    (fz : ∀ y : PlaneCoord, σ * (y 1 - N) < T → f y = 0)
    (Fz : ∀ ab : ℕ × ℕ, ∀ y : PlaneCoord, σ * (y 1 - N) < T → F ab y = 0) :
    IsWordJet univ n f F := fun ab hab =>
  word_extend σ N hT fz _ _ (Fz ab) (hF ab hab)

/-! ### The two sided cut off -/

/-- `1` for distance in `[T + 1, T']`, `0` outside `[T, T' + 1]`. -/
def chi (T T' : ℝ) (y : PlaneCoord) : ℝ :=
  Real.smoothTransition (σ * (y 1 - N) - T) * Real.smoothTransition (T' + 1 - σ * (y 1 - N))

theorem chi_contDiff (T T' : ℝ) : ContDiff ℝ ∞ (chi σ N T T') :=
  (Real.smoothTransition.contDiff.comp ((contDiff_dist σ N).sub contDiff_const)).mul
    (Real.smoothTransition.contDiff.comp (contDiff_const.sub (contDiff_dist σ N)))

theorem chi_smooth (T T' : ℝ) (U : Set PlaneCoord) : SmoothOnAll U (chi σ N T T') := fun m =>
  (contDiff_infty.1 (chi_contDiff σ N T T') m).contDiffOn

theorem chi_zero_low {T T' : ℝ} {y : PlaneCoord} (h : σ * (y 1 - N) ≤ T) : chi σ N T T' y = 0 := by
  rw [chi, Real.smoothTransition.zero_of_nonpos (by linarith), zero_mul]

theorem chi_zero_high {T T' : ℝ} {y : PlaneCoord} (h : T' + 1 ≤ σ * (y 1 - N)) :
    chi σ N T T' y = 0 := by
  rw [chi, Real.smoothTransition.zero_of_nonpos (x := T' + 1 - _) (by linarith), mul_zero]

theorem chi_one {T T' : ℝ} {y : PlaneCoord} (h1 : T + 1 ≤ σ * (y 1 - N))
    (h2 : σ * (y 1 - N) ≤ T') : chi σ N T T' y = 1 := by
  rw [chi, Real.smoothTransition.one_of_one_le (by linarith),
    Real.smoothTransition.one_of_one_le (by linarith), one_mul]

theorem chi_deriv_low {T T' : ℝ} {y : PlaneCoord} (h : σ * (y 1 - N) < T) (m : ℕ) :
    iteratedFDeriv ℝ m (chi σ N T T') y = 0 := by
  have ho : IsOpen {z : PlaneCoord | σ * (z 1 - N) < T} :=
    isOpen_lt (continuous_dist σ N) continuous_const
  rw [deriv_eq_of_eqOn ho (g := fun _ => 0) (fun z hz => chi_zero_low σ N (le_of_lt hz)) h m,
    iteratedFDeriv_zero_fun]
  rfl

theorem chi_deriv_high {T T' : ℝ} {y : PlaneCoord} (h : T' + 1 < σ * (y 1 - N)) (m : ℕ) :
    iteratedFDeriv ℝ m (chi σ N T T') y = 0 := by
  have ho : IsOpen {z : PlaneCoord | T' + 1 < σ * (z 1 - N)} :=
    isOpen_lt continuous_const (continuous_dist σ N)
  rw [deriv_eq_of_eqOn ho (g := fun _ => 0) (fun z hz => chi_zero_high σ N (le_of_lt hz)) h m,
    iteratedFDeriv_zero_fun]
  rfl

theorem chi_deriv_mid {T T' : ℝ} {y : PlaneCoord} (h1 : T + 1 < σ * (y 1 - N))
    (h2 : σ * (y 1 - N) < T') (m : ℕ) : iteratedFDeriv ℝ (m + 1) (chi σ N T T') y = 0 := by
  have ho : IsOpen {z : PlaneCoord | T + 1 < σ * (z 1 - N) ∧ σ * (z 1 - N) < T'} :=
    (isOpen_lt continuous_const (continuous_dist σ N)).inter
      (isOpen_lt (continuous_dist σ N) continuous_const)
  rw [deriv_eq_of_eqOn ho (g := fun _ => 1)
      (fun z hz => chi_one σ N (le_of_lt hz.1) (le_of_lt hz.2)) ⟨h1, h2⟩ (m + 1),
    iteratedFDeriv_const_of_ne (by omega)]
  rfl

theorem transition_bound (j : ℕ) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ x, ‖iteratedFDeriv ℝ j Real.smoothTransition x‖ ≤ K := by
  cases j with
  | zero =>
    refine ⟨1, zero_le_one, fun x => ?_⟩
    rw [norm_iteratedFDeriv_zero, Real.norm_of_nonneg (Real.smoothTransition.nonneg x)]
    exact Real.smoothTransition.le_one x
  | succ j =>
    have hc : HasCompactSupport (fderiv ℝ Real.smoothTransition) := by
      refine HasCompactSupport.intro (isCompact_Icc (a := (-1:ℝ)) (b := 2)) fun x hx => ?_
      rcases not_and_or.1 hx with h | h
      · have : Real.smoothTransition =ᶠ[𝓝 x] fun _ => 0 := by
          filter_upwards [isOpen_Iio.mem_nhds (show x < 0 by linarith [not_le.1 h])] with z hz
          exact Real.smoothTransition.zero_of_nonpos (le_of_lt hz)
        rw [this.fderiv_eq]
        simp
      · have : Real.smoothTransition =ᶠ[𝓝 x] fun _ => 1 := by
          filter_upwards [isOpen_Ioi.mem_nhds (show 1 < x by linarith [not_le.1 h])] with z hz
          exact Real.smoothTransition.one_of_one_le (le_of_lt hz)
        rw [this.fderiv_eq]
        simp
    have cd : ContDiff ℝ ∞ (fderiv ℝ Real.smoothTransition) :=
      (Real.smoothTransition.contDiff (n := (⊤ : ℕ∞))).fderiv_right (by simp)
    obtain ⟨K, hK⟩ := (hc.iteratedFDeriv (𝕜 := ℝ) j).exists_bound_of_continuous
      ((contDiff_infty.1 cd j).continuous_iteratedFDeriv le_rfl)
    refine ⟨max K 0, le_max_right _ _, fun x => ?_⟩
    rw [← norm_iteratedFDeriv_fderiv]
    exact (hK x).trans (le_max_left _ _)

/-- The derivatives of the cut off are bounded independently of the parameters. -/
theorem chi_bound (n : ℕ) : ∃ K : ℝ, 0 ≤ K ∧ ∀ (σ N T T' : ℝ), |σ| = 1 → ∀ m ≤ n, ∀ x,
    ‖iteratedFDeriv ℝ m (chi σ N T T') x‖ ≤ K := by
  have h := fun j => transition_bound j
  choose B hB0 hB using h
  set M : ℝ := ∑ j ∈ Finset.range (n + 1), B j with hM
  have M0 : 0 ≤ M := Finset.sum_nonneg fun _ _ => hB0 _
  have BM : ∀ j ≤ n, B j ≤ M := fun j hj =>
    Finset.single_le_sum (f := B) (fun _ _ => hB0 _) (Finset.mem_range.2 (by omega))
  refine ⟨∑ m ∈ Finset.range (n + 1), ∑ i ∈ Finset.range (m + 1), (m.choose i : ℝ) * (M * M),
    Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ =>
      mul_nonneg (Nat.cast_nonneg _) (mul_nonneg M0 M0), fun σ N T T' hσ m hm x => ?_⟩
  -- one factor: a shifted transition composed with a linear map of norm one
  have factor : ∀ (τ c : ℝ), |τ| = 1 → ∀ j ≤ n, ∀ z : PlaneCoord,
      ‖iteratedFDeriv ℝ j (fun y : PlaneCoord => Real.smoothTransition (τ * y 1 + c)) z‖ ≤ M := by
    intro τ c hτ j hj z
    set L : PlaneCoord →L[ℝ] ℝ := τ • (EuclideanSpace.proj 1 : PlaneCoord →L[ℝ] ℝ) with hL
    have Ln : ‖L‖ ≤ 1 := by
      refine ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun y => ?_
      rw [one_mul, hL]
      simp only [ContinuousLinearMap.coe_smul', Pi.smul_apply, smul_eq_mul, norm_mul,
        Real.norm_eq_abs, hτ, one_mul]
      exact abs_coord_le y 1
    set s : ℝ → ℝ := fun t => Real.smoothTransition (t + c) with hs
    have ss : ContDiff ℝ (j : ℕ∞) s :=
      Real.smoothTransition.contDiff.comp (contDiff_id.add contDiff_const)
    have e : (fun y : PlaneCoord => Real.smoothTransition (τ * y 1 + c)) = s ∘ L := rfl
    rw [e, L.iteratedFDeriv_comp_right ss z le_rfl]
    refine (ContinuousMultilinearMap.norm_compContinuousLinearMap_le _ _).trans ?_
    rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin, hs, iteratedFDeriv_comp_add_right]
    refine le_trans (mul_le_mul (hB j _) (pow_le_one₀ (norm_nonneg _) Ln)
      (pow_nonneg (norm_nonneg _) _) (hB0 _)) ?_
    rw [mul_one]
    exact BM j hj
  have e1 : (fun y : PlaneCoord => Real.smoothTransition (σ * (y 1 - N) - T)) =
      fun y => Real.smoothTransition (σ * y 1 + (-(σ * N) - T)) := by
    funext y
    ring_nf
  have e2 : (fun y : PlaneCoord => Real.smoothTransition (T' + 1 - σ * (y 1 - N))) =
      fun y => Real.smoothTransition ((-σ) * y 1 + (T' + 1 + σ * N)) := by
    funext y
    ring_nf
  have c1 : ContDiff ℝ (m : ℕ∞) fun y : PlaneCoord =>
      Real.smoothTransition (σ * (y 1 - N) - T) :=
    Real.smoothTransition.contDiff.comp
      ((contDiff_infty.1 (contDiff_dist σ N) m).sub contDiff_const)
  have c2 : ContDiff ℝ (m : ℕ∞) fun y : PlaneCoord =>
      Real.smoothTransition (T' + 1 - σ * (y 1 - N)) :=
    Real.smoothTransition.contDiff.comp
      (contDiff_const.sub (contDiff_infty.1 (contDiff_dist σ N) m))
  refine (norm_iteratedFDeriv_mul_le (N := (m : ℕ∞)) c1 c2 x le_rfl).trans ?_
  refine le_trans (Finset.sum_le_sum fun i hi => ?_)
    (Finset.single_le_sum (f := fun m => ∑ i ∈ Finset.range (m + 1), (m.choose i : ℝ) * (M * M))
      (fun _ _ => Finset.sum_nonneg fun _ _ =>
        mul_nonneg (Nat.cast_nonneg _) (mul_nonneg M0 M0)) (Finset.mem_range.2 (by omega : m < n + 1)))
  rw [Finset.mem_range] at hi
  rw [mul_assoc, e1, e2]
  exact mul_le_mul_of_nonneg_left (mul_le_mul (factor σ _ hσ i (by omega) x)
    (factor (-σ) _ (by rwa [abs_neg]) (m - i) (by omega) x) (norm_nonneg _) M0) (Nat.cast_nonneg _)

end ImplicitAtlas.Impl.Full.EL.CylindricalFredholm.KernelRange
end
