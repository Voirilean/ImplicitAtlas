import ImplicitAtlas.Specs.Full.EL.WeakDerivatives
import ImplicitAtlas.Impl.Full.EL.SobolevChartEmbedding.SmoothEstimate
import ImplicitAtlas.Impl.Full.XP.TerminalAnalysis.RecoveredFredholm.LocalChart.Riesz.Basic
import ImplicitAtlas.Impl.Full.XP.TerminalAnalysis.RecoveredFredholm.LocalChart.LogPotential.Basic

/-!
# Interior Hölder estimate for smooth functions in a planar chart

For `(k - ℓ) p > 2` the derivatives of order at most `ℓ` of a smooth function are Hölder
continuous on a relatively compact `V`, with a constant controlled by the `W^{k,p}(W)` chart
norm (Pardon v6, (B.1.7); Evans 5.6.2 and 5.6.3).  The exponent is `α = 1 - 2 / ((k - ℓ) p)`, except for `p > 2` where `1 - 2 / p` (not larger) is used.

Three ranges are treated separately.  For `p > 2` the two point Morrey inequality is applied to
the derivatives of a cut off function.  For `p ≤ 2` and `k ≥ ℓ + 3` the derivatives of order
`ℓ + 1` are bounded by the interior estimate, so those of order `ℓ` are Lipschitz.  For `p ≤ 2`
and `k = ℓ + 2` the logarithmic potential estimate is applied, after lowering `p = 2` to `3/2`
on the compact support of the cut off.  Far apart points are handled by the supremum bound.

The word derivative and cut off lemmas are copied from
`SobolevChartEmbedding/SmoothEstimate.lean`, where they are private.
-/

noncomputable section

namespace ImplicitAtlas.Impl.Full.XP.TerminalAnalysis.RecoveredFredholm.LocalChart.Morrey

open MeasureTheory Metric Set
open scoped ENNReal NNReal Topology ContDiff
open ImplicitAtlas.Full.EL
open ImplicitAtlas.Full.EL.Impl.SobolevChartEmbedding.RieszKernel
open ImplicitAtlas.Impl.Full.XP.TerminalAnalysis.RecoveredFredholm.LocalChart.Riesz
open ImplicitAtlas.Impl.Full.XP.TerminalAnalysis.RecoveredFredholm.LocalChart.LogPotential

/-- **Interior Hölder estimate**: there are `C > 0` and an exponent `0 < α ≤ 1 - 2 / ((k - ℓ) p)`
such that every derivative of order at most `ℓ` of a smooth function on `W` with finite
`W^{k,p}(W)` chart norm is `α`-Hölder on `closure V`, with constant `C` times that norm. -/
def SmoothHolderEstimate (W V : Set PlaneCoord) (k ℓ : ℕ) (p : ℝ≥0∞) : Prop :=
  ∃ C α : ℝ, 0 < C ∧ 0 < α ∧ α ≤ 1 - 2 / (((k : ℝ) - ℓ) * p.toReal) ∧
    ∀ u : PlaneCoord → ℝ, (∀ m : ℕ, ContDiffOn ℝ m u W) →
      (∀ ab ∈ chartMultiIndices k,
        Memℒp (chartWordDeriv (chartDirectionWord ab) u) p (volume.restrict W)) →
      ∀ x ∈ closure V, ∀ y ∈ closure V, ∀ j : ℕ, j ≤ ℓ →
        ‖iteratedFDeriv ℝ j u x - iteratedFDeriv ℝ j u y‖ ≤
          C * ‖x - y‖ ^ α *
            (chartJetNormPow W k p (fun ab => chartWordDeriv (chartDirectionWord ab) u) ^
              (1 / p.toReal)).toReal

/-! ### Word derivatives on an open set -/

private theorem diffAt {W : Set PlaneCoord} (hW : IsOpen W) {f : PlaneCoord → ℝ}
    (hf : ContDiffOn ℝ ∞ f W) {x : PlaneCoord} (hx : x ∈ W) : DifferentiableAt ℝ f x :=
  ((contDiffOn_infty.1 hf 1).differentiableOn (by norm_num)).differentiableAt (hW.mem_nhds hx)

private theorem word_contDiffOn {W : Set PlaneCoord} (hW : IsOpen W) {f : PlaneCoord → ℝ}
    (hf : ContDiffOn ℝ ∞ f W) : ∀ w : List PlaneCoord, ContDiffOn ℝ ∞ (chartWordDeriv w f) W
  | [] => hf
  | _ :: w =>
    ((word_contDiffOn hW hf w).fderiv_of_isOpen hW (m := ∞) le_rfl).clm_apply contDiffOn_const

private theorem word_contDiff {f : PlaneCoord → ℝ} (hf : ContDiff ℝ ∞ f) (w : List PlaneCoord) :
    ContDiff ℝ ∞ (chartWordDeriv w f) :=
  contDiffOn_univ.1 (word_contDiffOn isOpen_univ hf.contDiffOn w)

private theorem word_eqOn {W : Set PlaneCoord} (hW : IsOpen W) {f g : PlaneCoord → ℝ}
    (h : EqOn f g W) : ∀ w : List PlaneCoord, EqOn (chartWordDeriv w f) (chartWordDeriv w g) W
  | [] => h
  | v :: w => fun x hx => by
      have he : chartWordDeriv w f =ᶠ[𝓝 x] chartWordDeriv w g :=
        Filter.eventuallyEq_of_mem (hW.mem_nhds hx) (word_eqOn hW h w)
      show fderiv ℝ (chartWordDeriv w f) x v = fderiv ℝ (chartWordDeriv w g) x v
      rw [he.fderiv_eq]

private theorem word_append (f : PlaneCoord → ℝ) (w' : List PlaneCoord) :
    ∀ w : List PlaneCoord,
      chartWordDeriv (w ++ w') f = chartWordDeriv w (chartWordDeriv w' f)
  | [] => rfl
  | v :: w => by
      show (fun x => fderiv ℝ (chartWordDeriv (w ++ w') f) x v)
        = fun x => fderiv ℝ (chartWordDeriv w (chartWordDeriv w' f)) x v
      rw [word_append f w' w]

private theorem word_add {W : Set PlaneCoord} (hW : IsOpen W) {f g : PlaneCoord → ℝ}
    (hf : ContDiffOn ℝ ∞ f W) (hg : ContDiffOn ℝ ∞ g W) :
    ∀ w : List PlaneCoord,
      EqOn (chartWordDeriv w (f + g)) (chartWordDeriv w f + chartWordDeriv w g) W
  | [] => fun _ _ => rfl
  | v :: w => fun x hx => by
      have he : chartWordDeriv w (f + g) =ᶠ[𝓝 x] chartWordDeriv w f + chartWordDeriv w g :=
        Filter.eventuallyEq_of_mem (hW.mem_nhds hx) (word_add hW hf hg w)
      show fderiv ℝ (chartWordDeriv w (f + g)) x v
        = fderiv ℝ (chartWordDeriv w f) x v + fderiv ℝ (chartWordDeriv w g) x v
      rw [he.fderiv_eq]
      show fderiv ℝ (fun y => chartWordDeriv w f y + chartWordDeriv w g y) x v = _
      rw [fderiv_add (diffAt hW (word_contDiffOn hW hf w) hx)
        (diffAt hW (word_contDiffOn hW hg w) hx)]
      rfl

private theorem word_swap {W : Set PlaneCoord} (hW : IsOpen W) {f : PlaneCoord → ℝ}
    (hf : ContDiffOn ℝ ∞ f W) (u v : PlaneCoord) :
    EqOn (chartWordDeriv [u, v] f) (chartWordDeriv [v, u] f) W := by
  intro x hx
  show fderiv ℝ (fun y => fderiv ℝ f y v) x u = fderiv ℝ (fun y => fderiv ℝ f y u) x v
  have hd : DifferentiableAt ℝ (fderiv ℝ f) x :=
    (((contDiffOn_infty.1 hf 2).fderiv_of_isOpen hW (m := 1) (by norm_num)).differentiableOn
      le_rfl).differentiableAt (hW.mem_nhds hx)
  have hs : fderiv ℝ (fderiv ℝ f) x u v = fderiv ℝ (fderiv ℝ f) x v u :=
    second_derivative_symmetric_of_eventually (f := f) (f' := fderiv ℝ f)
      (Filter.eventually_of_mem (hW.mem_nhds hx) fun y hy => (diffAt hW hf hy).hasFDerivAt)
      hd.hasFDerivAt u v
  rw [fderiv_clm_apply hd (differentiableAt_const _),
    fderiv_clm_apply hd (differentiableAt_const _)]
  simpa using hs

private theorem word_perm {W : Set PlaneCoord} (hW : IsOpen W) {w₁ w₂ : List PlaneCoord}
    (h : w₁.Perm w₂) : ∀ f : PlaneCoord → ℝ, ContDiffOn ℝ ∞ f W →
      EqOn (chartWordDeriv w₁ f) (chartWordDeriv w₂ f) W := by
  induction h with
  | nil => exact fun f _ x _ => rfl
  | @cons v l₁ l₂ _ ih =>
      intro f hf x hx
      have he : chartWordDeriv l₁ f =ᶠ[𝓝 x] chartWordDeriv l₂ f :=
        Filter.eventuallyEq_of_mem (hW.mem_nhds hx) (ih f hf)
      show fderiv ℝ (chartWordDeriv l₁ f) x v = fderiv ℝ (chartWordDeriv l₂ f) x v
      rw [he.fderiv_eq]
  | swap a b l =>
      intro f hf x hx
      exact word_swap hW (word_contDiffOn hW hf l) b a hx
  | trans _ _ ih₁ ih₂ => exact fun f hf => (ih₁ f hf).trans (ih₂ f hf)

/-! ### Words in the two coordinate directions -/

private theorem mem_multi {n : ℕ} {ab : ℕ × ℕ} :
    ab ∈ chartMultiIndices n ↔ ab.1 + ab.2 ≤ n := by
  simp only [chartMultiIndices, Finset.mem_filter, Finset.mem_product, Finset.mem_range]
  omega

private theorem fin_two_cases (v : Fin 2) : v = 0 ∨ v = 1 := by
  revert v
  decide

private theorem dirWord_snoc_zero (a b : ℕ) :
    (chartDirectionWord (a, b) ++ [planeDir 0]).Perm (chartDirectionWord (a + 1, b)) := by
  have h : List.replicate (a + 1) (planeDir 0) = List.replicate a (planeDir 0) ++ [planeDir 0] :=
    List.replicate_succ'
  simp only [chartDirectionWord]
  rw [h, List.append_assoc, List.append_assoc]
  exact List.Perm.append_left _ List.perm_append_comm

private theorem dirWord_snoc_one (a b : ℕ) :
    chartDirectionWord (a, b) ++ [planeDir 1] = chartDirectionWord (a, b + 1) := by
  have h : List.replicate (b + 1) (planeDir 1) = List.replicate b (planeDir 1) ++ [planeDir 1] :=
    List.replicate_succ'
  simp only [chartDirectionWord]
  rw [h, List.append_assoc]

private theorem dirWord_perm : ∀ (w : List (Fin 2)) (a b : ℕ),
    ∃ c d : ℕ, c + d = a + b + w.length ∧
      (chartDirectionWord (a, b) ++ w.map planeDir).Perm (chartDirectionWord (c, d))
  | [], a, b => ⟨a, b, by simp, by simp⟩
  | v :: w, a, b => by
      have happ : chartDirectionWord (a, b) ++ (v :: w).map planeDir
          = (chartDirectionWord (a, b) ++ [planeDir v]) ++ w.map planeDir := by simp
      rcases fin_two_cases v with rfl | rfl
      · obtain ⟨c, d, hcd, h⟩ := dirWord_perm w (a + 1) b
        refine ⟨c, d, by simp only [List.length_cons]; omega, ?_⟩
        rw [happ]
        exact ((dirWord_snoc_zero a b).append_right _).trans h
      · obtain ⟨c, d, hcd, h⟩ := dirWord_perm w a (b + 1)
        refine ⟨c, d, by simp only [List.length_cons]; omega, ?_⟩
        rw [happ, dirWord_snoc_one]
        exact h

private theorem dirWord_eq_map (a b : ℕ) :
    chartDirectionWord (a, b)
      = (List.replicate a (0 : Fin 2) ++ List.replicate b 1).map planeDir := by
  simp [chartDirectionWord]

/-- The sum of the absolute values of the coordinate derivatives of order at most `n`. -/
private def jetSum (n : ℕ) (u : PlaneCoord → ℝ) (x : PlaneCoord) : ℝ :=
  ∑ ab ∈ chartMultiIndices n, |chartWordDeriv (chartDirectionWord ab) u x|

private theorem jetSum_nonneg (n : ℕ) (u : PlaneCoord → ℝ) (x : PlaneCoord) : 0 ≤ jetSum n u x :=
  Finset.sum_nonneg fun _ _ => abs_nonneg _

private theorem jetSum_mono {n n' : ℕ} (h : n ≤ n') (u : PlaneCoord → ℝ) (x : PlaneCoord) :
    jetSum n u x ≤ jetSum n' u x :=
  Finset.sum_le_sum_of_subset_of_nonneg
    (fun _ hab => mem_multi.2 (le_trans (mem_multi.1 hab) h)) fun _ _ _ => abs_nonneg _

private theorem word_le_jetSum {W : Set PlaneCoord} (hW : IsOpen W) {u : PlaneCoord → ℝ}
    (hu : ContDiffOn ℝ ∞ u W) (w : List (Fin 2)) {x : PlaneCoord} (hx : x ∈ W) :
    |chartWordDeriv (w.map planeDir) u x| ≤ jetSum w.length u x := by
  obtain ⟨c, d, hcd, h⟩ := dirWord_perm w 0 0
  have h' : (w.map planeDir).Perm (chartDirectionWord (c, d)) := by
    simpa [chartDirectionWord] using h
  rw [word_perm hW h' u hu hx]
  exact Finset.single_le_sum (s := chartMultiIndices w.length)
    (f := fun ab => |chartWordDeriv (chartDirectionWord ab) u x|) (fun _ _ => abs_nonneg _)
    (mem_multi.2 (by simp only; omega) : (c, d) ∈ chartMultiIndices w.length)

private theorem jetSum_deriv_le {W : Set PlaneCoord} (hW : IsOpen W) {u : PlaneCoord → ℝ}
    (hu : ContDiffOn ℝ ∞ u W) (v : Fin 2) {x : PlaneCoord} (hx : x ∈ W) (n : ℕ) :
    jetSum n (chartWordDeriv [planeDir v] u) x ≤ jetSum (n + 1) u x := by
  let s : ℕ × ℕ → ℕ × ℕ := fun ab => if v = 0 then (ab.1 + 1, ab.2) else (ab.1, ab.2 + 1)
  have hv := fin_two_cases v
  have hs : ∀ ab : ℕ × ℕ,
      |chartWordDeriv (chartDirectionWord ab) (chartWordDeriv [planeDir v] u) x|
        = |chartWordDeriv (chartDirectionWord (s ab)) u x| := by
    rintro ⟨a, b⟩
    rw [← word_append]
    congr 1
    rcases hv with rfl | rfl
    · have hsv : s (a, b) = (a + 1, b) := by simp [s]
      rw [hsv]
      exact word_perm hW (dirWord_snoc_zero a b) u hu hx
    · have hsv : s (a, b) = (a, b + 1) := by simp [s]
      rw [hsv, dirWord_snoc_one]
  have hinj : Set.InjOn s (chartMultiIndices n) := by
    rintro ⟨a, b⟩ _ ⟨c, d⟩ _ h
    rcases hv with rfl | rfl <;> simpa [s, Prod.ext_iff] using h
  have hsub : (chartMultiIndices n).image s ⊆ chartMultiIndices (n + 1) := by
    intro ab hab
    obtain ⟨⟨c, d⟩, hcd, rfl⟩ := Finset.mem_image.1 hab
    rw [mem_multi] at hcd ⊢
    simp only at hcd
    rcases hv with rfl | rfl <;> simp [s] <;> omega
  unfold jetSum
  rw [Finset.sum_congr rfl fun ab _ => hs ab,
    ← Finset.sum_image (f := fun ab => |chartWordDeriv (chartDirectionWord ab) u x|) hinj]
  exact Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ => abs_nonneg _

/-! ### A pointwise Leibniz bound -/

private theorem leibniz_bound {W : Set PlaneCoord} (hW : IsOpen W) :
    ∀ (n : ℕ) (φ : PlaneCoord → ℝ), ContDiff ℝ ∞ φ → HasCompactSupport φ →
      ∃ C : ℝ, 0 ≤ C ∧ ∀ u : PlaneCoord → ℝ, ContDiffOn ℝ ∞ u W → ∀ w : List (Fin 2),
        w.length = n → ∀ x ∈ W, |chartWordDeriv (w.map planeDir) (φ * u) x| ≤ C * jetSum n u x
  | 0, φ, hφ, hφc => by
      obtain ⟨B, hB⟩ := hφ.continuous.bounded_above_of_compact_support hφc
      refine ⟨max B 0, le_max_right _ _, fun u _ w hw x _ => ?_⟩
      have hw0 : w = [] := List.length_eq_zero.1 hw
      have h0 : chartMultiIndices 0 = {(0, 0)} := by decide
      subst hw0
      have hj : jetSum 0 u x = |u x| := by
        unfold jetSum
        rw [h0, Finset.sum_singleton]
        rfl
      rw [hj]
      show |φ x * u x| ≤ max B 0 * |u x|
      rw [abs_mul]
      refine mul_le_mul_of_nonneg_right (le_trans ?_ (le_max_left _ _)) (abs_nonneg _)
      simpa using hB x
  | n + 1, φ, hφ, hφc => by
      have h1 : ∀ v : Fin 2, ∃ C : ℝ, 0 ≤ C ∧ ∀ u : PlaneCoord → ℝ, ContDiffOn ℝ ∞ u W →
          ∀ w : List (Fin 2), w.length = n → ∀ x ∈ W,
            |chartWordDeriv (w.map planeDir) (chartWordDeriv [planeDir v] φ * u) x|
              ≤ C * jetSum n u x := fun v =>
        leibniz_bound hW n _ (word_contDiff hφ _) (hφc.fderiv_apply ℝ (planeDir v))
      choose C₁ hC₁ hb₁ using h1
      obtain ⟨C₂, hC₂, hb₂⟩ := leibniz_bound hW n φ hφ hφc
      refine ⟨C₁ 0 + C₁ 1 + C₂, add_nonneg (add_nonneg (hC₁ 0) (hC₁ 1)) hC₂,
        fun u hu w hw x hx => ?_⟩
      obtain rfl | ⟨w₀, v, rfl⟩ := List.eq_nil_or_concat w
      · simp at hw
      have hw₀ : w₀.length = n := by simpa using hw
      set φ' := chartWordDeriv [planeDir v] φ with hφ'
      set u' := chartWordDeriv [planeDir v] u with hu'
      have hφ'c : ContDiffOn ℝ ∞ φ' W := (word_contDiff hφ _).contDiffOn
      have hu'c : ContDiffOn ℝ ∞ u' W := word_contDiffOn hW hu _
      have hstep : EqOn (chartWordDeriv [planeDir v] (φ * u)) (φ' * u + φ * u') W := by
        intro y hy
        show fderiv ℝ (φ * u) y (planeDir v)
          = fderiv ℝ φ y (planeDir v) * u y + φ y * fderiv ℝ u y (planeDir v)
        have hm : fderiv ℝ (φ * u) y = fderiv ℝ (fun z => φ z * u z) y := rfl
        rw [hm, fderiv_mul (diffAt hW hφ.contDiffOn hy) (diffAt hW hu hy)]
        simp only [ContinuousLinearMap.add_apply, ContinuousLinearMap.coe_smul', Pi.smul_apply,
          smul_eq_mul]
        ring
      have hsplit : chartWordDeriv ((w₀.concat v).map planeDir) (φ * u) x
          = chartWordDeriv (w₀.map planeDir) (φ' * u) x
            + chartWordDeriv (w₀.map planeDir) (φ * u') x := by
        have hcc : (w₀.concat v).map planeDir = w₀.map planeDir ++ [planeDir v] := by simp
        rw [hcc, word_append]
        rw [word_eqOn hW hstep (w₀.map planeDir) hx]
        exact word_add hW (hφ'c.mul hu) (hφ.contDiffOn.mul hu'c) (w₀.map planeDir) hx
      rw [hsplit]
      have e1 := hb₁ v u hu w₀ hw₀ x hx
      have e2 := hb₂ u' hu'c w₀ hw₀ x hx
      have e3 : C₁ v ≤ C₁ 0 + C₁ 1 := by
        rcases fin_two_cases v with rfl | rfl
        · exact le_add_of_nonneg_right (hC₁ 1)
        · exact le_add_of_nonneg_left (hC₁ 0)
      calc _ ≤ |chartWordDeriv (w₀.map planeDir) (φ' * u) x|
              + |chartWordDeriv (w₀.map planeDir) (φ * u') x| := abs_add _ _
        _ ≤ C₁ v * jetSum n u x + C₂ * jetSum n u' x := add_le_add e1 e2
        _ ≤ (C₁ 0 + C₁ 1) * jetSum (n + 1) u x + C₂ * jetSum (n + 1) u x :=
            add_le_add
              (mul_le_mul e3 (jetSum_mono (Nat.le_succ n) _ _) (jetSum_nonneg _ _ _)
                (add_nonneg (hC₁ 0) (hC₁ 1)))
              (mul_le_mul_of_nonneg_left (jetSum_deriv_le hW hu v hx n) hC₂)
        _ = _ := by ring


private theorem word_tsupport (g : PlaneCoord → ℝ) :
    ∀ w : List PlaneCoord, tsupport (chartWordDeriv w g) ⊆ tsupport g
  | [] => subset_rfl
  | v :: w => by
      refine closure_minimal (fun y hy => word_tsupport g w ?_) (isClosed_tsupport _)
      refine support_fderiv_subset ℝ (f := chartWordDeriv w g) ?_
      intro h
      apply hy
      show fderiv ℝ (chartWordDeriv w g) y v = 0
      rw [h]
      rfl

private theorem word_compact {g : PlaneCoord → ℝ} (hc : HasCompactSupport g)
    (w : List PlaneCoord) : HasCompactSupport (chartWordDeriv w g) :=
  IsCompact.of_isClosed_subset hc (isClosed_tsupport _) (word_tsupport g w)


private theorem cutoff {W K : Set PlaneCoord} (hW : IsOpen W) (hK : IsCompact K) (hKW : K ⊆ W) :
    ∃ χ : PlaneCoord → ℝ, ∃ O : Set PlaneCoord, ContDiff ℝ ∞ χ ∧ HasCompactSupport χ ∧
      tsupport χ ⊆ W ∧ IsOpen O ∧ K ⊆ O ∧ EqOn χ 1 O := by
  obtain ⟨δ, hδ, hsub⟩ := hK.exists_cthickening_subset_open hW hKW
  have hd : Disjoint (thickening δ K)ᶜ (cthickening (δ / 2) K) :=
    disjoint_compl_left_iff_subset.2 (cthickening_subset_thickening' hδ (half_lt_self hδ) K)
  obtain ⟨f, hf0, hf1, -⟩ := exists_smooth_zero_one_of_isClosed
    (modelWithCornersSelf ℝ PlaneCoord) (M := PlaneCoord) isOpen_thickening.isClosed_compl
    isClosed_cthickening hd
  have hts : tsupport (f : PlaneCoord → ℝ) ⊆ cthickening δ K := by
    refine closure_minimal (fun y hy => ?_) isClosed_cthickening
    refine thickening_subset_cthickening _ _ (by_contra fun h => hy ?_)
    exact hf0 h
  refine ⟨f, thickening (δ / 2) K, f.contMDiff.contDiff,
    IsCompact.of_isClosed_subset hK.cthickening (isClosed_tsupport _) hts, hts.trans hsub,
    isOpen_thickening, self_subset_thickening (half_pos hδ) K, fun y hy => ?_⟩
  exact hf1 (thickening_subset_cthickening _ _ hy)

/-! ### Norms of multilinear maps on the plane -/

private theorem abs_coord_le' (v : PlaneCoord) (k : Fin 2) : |v k| ≤ ‖v‖ := by
  rw [EuclideanSpace.norm_eq]
  refine Real.le_sqrt_of_sq_le ?_
  have := Finset.single_le_sum (s := Finset.univ) (f := fun i => ‖v i‖ ^ 2)
    (fun i _ => sq_nonneg _) (Finset.mem_univ k)
  simpa only [Real.norm_eq_abs] using this

private theorem coord_expand (v : PlaneCoord) : v = ∑ i : Fin 2, v i • planeDir i := by
  have := (EuclideanSpace.basisFun (Fin 2) ℝ).sum_repr v
  simpa [planeDir] using this.symm

private theorem opNorm_le_dirs {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    (L : PlaneCoord →L[ℝ] F) : ‖L‖ ≤ ∑ i : Fin 2, ‖L (planeDir i)‖ := by
  refine ContinuousLinearMap.opNorm_le_bound _ (Finset.sum_nonneg fun _ _ => norm_nonneg _)
    fun v => ?_
  have h : L v = ∑ i : Fin 2, v i • L (planeDir i) := by
    conv_lhs => rw [coord_expand v]
    rw [map_sum]
    exact Finset.sum_congr rfl fun i _ => L.map_smul _ _
  rw [h, Finset.sum_mul]
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun i _ => ?_)
  rw [norm_smul, Real.norm_eq_abs, mul_comm ‖L (planeDir i)‖]
  exact mul_le_mul_of_nonneg_right (abs_coord_le' v i) (norm_nonneg _)

private theorem cmm_le_dirs {j : ℕ}
    (T : ContinuousMultilinearMap ℝ (fun _ : Fin j => PlaneCoord) ℝ) :
    ‖T‖ ≤ ∑ v : Fin j → Fin 2, |T fun i => planeDir (v i)| := by
  refine ContinuousMultilinearMap.opNorm_le_bound
    (Finset.sum_nonneg fun _ _ => abs_nonneg _) fun m => ?_
  have hm : m = fun i => ∑ k : Fin 2, (m i) k • planeDir k :=
    funext fun i => coord_expand (m i)
  have expand : T m = ∑ v : Fin j → Fin 2,
      (∏ i, (m i) (v i)) • T (fun i => planeDir (v i)) := by
    conv_lhs => rw [hm]
    rw [ContinuousMultilinearMap.map_sum]
    exact Finset.sum_congr rfl fun v _ => ContinuousMultilinearMap.map_smul_univ _ _ _
  rw [expand]
  refine le_trans (norm_sum_le _ _) ?_
  rw [Finset.sum_mul]
  refine Finset.sum_le_sum fun v _ => ?_
  rw [norm_smul, Real.norm_eq_abs, Real.norm_eq_abs, mul_comm]
  refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg _)
  rw [Finset.abs_prod]
  exact Finset.prod_le_prod (fun _ _ => abs_nonneg _) fun i _ => abs_coord_le' (m i) (v i)

/-- The gradient of a word derivative is controlled by the words one letter longer. -/
private theorem norm_fderiv_word (w : List PlaneCoord) (f : PlaneCoord → ℝ) (z : PlaneCoord) :
    ‖fderiv ℝ (chartWordDeriv w f) z‖ ≤
      ∑ i : Fin 2, |chartWordDeriv (planeDir i :: w) f z| :=
  (opNorm_le_dirs _).trans (le_of_eq (Finset.sum_congr rfl fun _ _ => Real.norm_eq_abs _))

/-- The Hessian of a word derivative is controlled by the words two letters longer. -/
private theorem norm_fderiv_fderiv_word (w : List PlaneCoord) (f : PlaneCoord → ℝ)
    (hf : ContDiff ℝ ∞ f) (z : PlaneCoord) :
    ‖fderiv ℝ (fderiv ℝ (chartWordDeriv w f)) z‖ ≤
      ∑ i' : Fin 2, ∑ i : Fin 2, |chartWordDeriv (planeDir i' :: planeDir i :: w) f z| := by
  have hg : ContDiff ℝ ∞ (chartWordDeriv w f) := word_contDiff hf w
  have hd : DifferentiableAt ℝ (fderiv ℝ (chartWordDeriv w f)) z :=
    ((contDiff_infty.1 hg 2).fderiv_right (m := 1) (by norm_num)).differentiable
      le_rfl |>.differentiableAt
  have happ : ∀ i i' : Fin 2,
      fderiv ℝ (fderiv ℝ (chartWordDeriv w f)) z (planeDir i') (planeDir i)
        = chartWordDeriv (planeDir i' :: planeDir i :: w) f z := by
    intro i i'
    show _ = fderiv ℝ (fun y => fderiv ℝ (chartWordDeriv w f) y (planeDir i)) z (planeDir i')
    rw [fderiv_clm_apply hd (differentiableAt_const _)]
    simp
  refine (opNorm_le_dirs _).trans (Finset.sum_le_sum fun i' _ => ?_)
  refine (opNorm_le_dirs _).trans (le_of_eq (Finset.sum_congr rfl fun i _ => ?_))
  rw [happ, Real.norm_eq_abs]

/-- Far apart points are controlled by the supremum bound, so it suffices to estimate at small
distances. -/
private theorem of_near (W V : Set PlaneCoord) (hW : IsOpen W) (hV : IsOpen V)
    (hVW : IsChartRelCompact V W) (k ℓ : ℕ) (p : ℝ≥0∞) (hp : IsSobolevExponent p)
    (hkℓ : ChartSobolevPointwiseCondition k ℓ p) (α : ℝ) (hα0 : 0 < α)
    (hα : α ≤ 1 - 2 / (((k : ℝ) - ℓ) * p.toReal)) (δ : ℝ) (hδ : 0 < δ)
    (near : ∃ C₁ : ℝ, 0 ≤ C₁ ∧ ∀ u : PlaneCoord → ℝ, (∀ m : ℕ, ContDiffOn ℝ m u W) →
      (∀ ab ∈ chartMultiIndices k,
        Memℒp (chartWordDeriv (chartDirectionWord ab) u) p (volume.restrict W)) →
      ∀ x ∈ closure V, ∀ y ∈ closure V, 0 < ‖x - y‖ → ‖x - y‖ ≤ δ → ∀ j : ℕ, j ≤ ℓ →
        ‖iteratedFDeriv ℝ j u x - iteratedFDeriv ℝ j u y‖ ≤
          C₁ * ‖x - y‖ ^ α *
            (chartJetNormPow W k p (fun ab => chartWordDeriv (chartDirectionWord ab) u) ^
              (1 / p.toReal)).toReal) :
    SmoothHolderEstimate W V k ℓ p := by
  obtain ⟨C₁, hC₁, hnear⟩ := near
  obtain ⟨Cs, hCs, hsup⟩ :=
    ImplicitAtlas.Full.EL.Impl.SobolevChartEmbedding.SmoothEstimate.smoothInteriorEstimate
      W V hW hV hVW k ℓ p hp hkℓ
  have hδα : 0 < δ ^ α := Real.rpow_pos_of_pos hδ α
  set C₂ : ℝ := 2 * Cs * (δ ^ α)⁻¹ with hC₂
  have hC₂0 : 0 ≤ C₂ := by
    rw [hC₂]
    exact mul_nonneg (mul_nonneg zero_le_two hCs.le) (inv_nonneg.2 hδα.le)
  refine ⟨C₁ + C₂ + 1, α, by linarith, hα0, hα, fun u hu hLp x hx y hy j hj => ?_⟩
  set J : ℝ := (chartJetNormPow W k p (fun ab => chartWordDeriv (chartDirectionWord ab) u) ^
    (1 / p.toReal)).toReal with hJ
  have hJ0 : 0 ≤ J := ENNReal.toReal_nonneg
  have hpow : 0 ≤ ‖x - y‖ ^ α := Real.rpow_nonneg (norm_nonneg _) α
  have hmono : ∀ c : ℝ, c ≤ C₁ + C₂ + 1 →
      c * ‖x - y‖ ^ α * J ≤ (C₁ + C₂ + 1) * ‖x - y‖ ^ α * J := fun c hc =>
    mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hc hpow) hJ0
  rcases eq_or_lt_of_le (norm_nonneg (x - y)) with h0 | h0
  · have hxy : x = y := sub_eq_zero.1 (norm_eq_zero.1 h0.symm)
    rw [hxy, sub_self (iteratedFDeriv ℝ j u y), norm_zero]
    exact mul_nonneg (mul_nonneg (by linarith) (Real.rpow_nonneg (norm_nonneg _) α)) hJ0
  by_cases hd : ‖x - y‖ ≤ δ
  · exact (hnear u hu hLp x hx y hy h0 hd j hj).trans (hmono C₁ (by linarith))
  · have hfar : δ ^ α ≤ ‖x - y‖ ^ α :=
      Real.rpow_le_rpow hδ.le (le_of_not_ge hd) hα0.le
    have h1 := hsup u hu hLp x hx j hj
    have h2 := hsup u hu hLp y hy j hj
    rw [← hJ] at h1 h2
    have h3 : 2 * Cs * J ≤ C₂ * ‖x - y‖ ^ α * J := by
      refine mul_le_mul_of_nonneg_right ?_ hJ0
      have h4 : C₂ * δ ^ α = 2 * Cs := by
        rw [hC₂, mul_assoc, inv_mul_cancel₀ hδα.ne', mul_one]
      rw [← h4]
      exact mul_le_mul_of_nonneg_left hfar hC₂0
    calc ‖iteratedFDeriv ℝ j u x - iteratedFDeriv ℝ j u y‖
        ≤ ‖iteratedFDeriv ℝ j u x‖ + ‖iteratedFDeriv ℝ j u y‖ := norm_sub_le _ _
      _ ≤ Cs * J + Cs * J := add_le_add h1 h2
      _ = 2 * Cs * J := by ring
      _ ≤ C₂ * ‖x - y‖ ^ α * J := h3
      _ ≤ (C₁ + C₂ + 1) * ‖x - y‖ ^ α * J := hmono C₂ (by linarith)

/-- **Interior Hölder estimate for smooth functions** (Pardon (B.1.7)): for `(k - ℓ) p > 2`. -/
theorem smoothHolderEstimate (W V : Set PlaneCoord) (hW : IsOpen W) (hV : IsOpen V)
    (hVW : IsChartRelCompact V W) (k ℓ : ℕ) (p : ℝ≥0∞) (hp : IsSobolevExponent p)
    (hkℓ : ChartSobolevPointwiseCondition k ℓ p) : SmoothHolderEstimate W V k ℓ p := by
  have hp1 : 1 ≤ p := hp.1.le
  have hp0 : p ≠ 0 := (lt_trans one_pos hp.1).ne'
  have hpt : p ≠ ⊤ := hp.2.ne
  have hpr1 : 1 < p.toReal := by
    have := (ENNReal.toReal_lt_toReal ENNReal.one_ne_top hpt).2 hp.1
    simpa using this
  have hpr : 0 < p.toReal := lt_trans one_pos hpr1
  have hkℓ' : 2 < ((k : ℝ) - ℓ) * p.toReal := hkℓ
  have hℓk : ℓ < k := by
    have h0 : 0 < (k : ℝ) - ℓ := by
      by_contra h
      have := mul_nonpos_of_nonpos_of_nonneg (not_lt.1 h) hpr.le
      linarith
    exact_mod_cast sub_pos.1 h0
  have hm1 : 1 ≤ (k : ℝ) - ℓ := by
    have : (ℓ : ℝ) + 1 ≤ k := by exact_mod_cast hℓk
    linarith
  have hmp : 0 < ((k : ℝ) - ℓ) * p.toReal := by linarith
  set α : ℝ := 1 - 2 / (((k : ℝ) - ℓ) * p.toReal) with hα
  have hα0 : 0 < α := by
    have : 2 / (((k : ℝ) - ℓ) * p.toReal) < 1 := (div_lt_one hmp).2 hkℓ'
    rw [hα]
    linarith
  have hα1 : α ≤ 1 := by
    have : 0 ≤ 2 / (((k : ℝ) - ℓ) * p.toReal) := div_nonneg zero_le_two hmp.le
    rw [hα]
    linarith
  obtain ⟨δ₀, hδ₀, hsub⟩ := hVW.1.exists_cthickening_subset_open hW hVW.2
  have hV₁K : closure (thickening (δ₀ / 2) (closure V)) ⊆ cthickening δ₀ (closure V) :=
    (closure_thickening_subset_cthickening _ _).trans (cthickening_mono (by linarith) _)
  have hV₁W : IsChartRelCompact (thickening (δ₀ / 2) (closure V)) W :=
    ⟨(hVW.1.cthickening).of_isClosed_subset isClosed_closure hV₁K, hV₁K.trans hsub⟩
  obtain ⟨χ, O, hχ, hχc, hχW, hO, hKO, hχ1⟩ := cutoff hW hV₁W.1 hV₁W.2
  have hVV₁ : closure V ⊆ thickening (δ₀ / 2) (closure V) :=
    self_subset_thickening (half_pos hδ₀) _
  have hVO : closure V ⊆ O := hVV₁.trans (subset_closure.trans hKO)
  have hlb : ∀ n : ℕ, ∃ C : ℝ, 0 ≤ C ∧ ∀ u : PlaneCoord → ℝ, ContDiffOn ℝ ∞ u W →
      ∀ w : List (Fin 2), w.length = n → ∀ x ∈ W,
        |chartWordDeriv (w.map planeDir) (χ * u) x| ≤ C * jetSum n u x := fun n =>
    leibniz_bound hW n χ hχ hχc
  choose CL hCL hLb using hlb
  set L : ℝ := ∑ n ∈ Finset.range (k + 1), CL n with hL
  have hL0 : 0 ≤ L := Finset.sum_nonneg fun n _ => hCL n
  set N : ℝ := ((chartMultiIndices k).card : ℝ) with hN
  have hN0 : 0 ≤ N := Nat.cast_nonneg _
  -- the facts on the cut off function
  have facts : ∀ u : PlaneCoord → ℝ, (∀ m : ℕ, ContDiffOn ℝ m u W) →
      (∀ ab ∈ chartMultiIndices k,
        Memℒp (chartWordDeriv (chartDirectionWord ab) u) p (volume.restrict W)) →
      ContDiff ℝ ∞ (χ * u) ∧ HasCompactSupport (χ * u) ∧
      (∀ j : ℕ, ∀ z ∈ O, iteratedFDeriv ℝ j u z = iteratedFDeriv ℝ j (χ * u) z) ∧
      (∀ w : List (Fin 2), w.length ≤ k → ∀ z,
        |chartWordDeriv (w.map planeDir) (χ * u) z| ≤
          L * (tsupport χ).indicator (jetSum k u) z) ∧
      AEStronglyMeasurable (jetSum k u) (volume.restrict W) ∧
      eLpNorm (jetSum k u) p (volume.restrict W) ≤ ENNReal.ofReal
        (N * (chartJetNormPow W k p (fun ab => chartWordDeriv (chartDirectionWord ab) u) ^
          (1 / p.toReal)).toReal) := by
    intro u hu hLp
    have huW : ContDiffOn ℝ ∞ u W := contDiffOn_infty.2 hu
    set J : ℝ≥0∞ := chartJetNormPow W k p (fun ab => chartWordDeriv (chartDirectionWord ab) u)
      ^ (1 / p.toReal) with hJ
    have hsing : ∀ ab ∈ chartMultiIndices k,
        eLpNorm (chartWordDeriv (chartDirectionWord ab) u) p (volume.restrict W) ≤ J := by
      intro ab hab
      rw [eLpNorm_eq_lintegral_rpow_enorm hp0 hpt, hJ]
      refine ENNReal.rpow_le_rpow ?_ (by positivity)
      exact Finset.single_le_sum (s := chartMultiIndices k)
        (f := fun ab => ∫⁻ x in W,
          ‖chartWordDeriv (chartDirectionWord ab) u x‖ₑ ^ p.toReal)
        (fun _ _ => zero_le _) hab
    have hJt : J ≠ ⊤ := by
      refine (ENNReal.rpow_lt_top_of_nonneg (by positivity) ?_).ne
      refine (ENNReal.sum_lt_top.2 fun ab hab => ?_).ne
      exact lintegral_rpow_enorm_lt_top_of_eLpNorm_lt_top hp0 hpt (hLp ab hab).2
    have hutc : ContDiff ℝ ∞ (χ * u) := by
      refine contDiff_iff_contDiffAt.2 fun y => ?_
      by_cases hy : y ∈ tsupport χ
      · exact hχ.contDiffAt.mul (huW.contDiffAt (hW.mem_nhds (hχW hy)))
      · have h0 : χ =ᶠ[𝓝 y] 0 := not_mem_tsupport_iff_eventuallyEq.1 hy
        refine (contDiffAt_const (c := (0 : ℝ))).congr_of_eventuallyEq ?_
        filter_upwards [h0] with z hz
        show χ z * u z = 0
        rw [hz, Pi.zero_apply, zero_mul]
    have huts : tsupport (χ * u) ⊆ tsupport χ := tsupport_mul_subset_left
    have hmeas : ∀ ab ∈ chartMultiIndices k, AEStronglyMeasurable
        (fun y => |chartWordDeriv (chartDirectionWord ab) u y|) (volume.restrict W) := by
      intro ab hab
      simpa only [Real.norm_eq_abs] using (hLp ab hab).1.norm
    have he : jetSum k u = ∑ ab ∈ chartMultiIndices k,
        fun y => |chartWordDeriv (chartDirectionWord ab) u y| := by
      funext y
      rw [Finset.sum_apply]
      rfl
    refine ⟨hutc, hχc.mul_right, fun j z hz => ?_, fun w hw z => ?_, ?_, ?_⟩
    · have hEq : EqOn u (χ * u) O := fun y hy => by
        show u y = χ y * u y
        rw [hχ1 hy, Pi.one_apply, one_mul]
      rw [← iteratedFDerivWithin_of_isOpen j hO hz, ← iteratedFDerivWithin_of_isOpen j hO hz]
      exact iteratedFDerivWithin_congr hEq hz j
    · by_cases hz : z ∈ tsupport χ
      · rw [indicator_of_mem hz]
        have h1 := hLb w.length u huW w rfl z (hχW hz)
        refine h1.trans (mul_le_mul ?_ (jetSum_mono hw u z) (jetSum_nonneg _ _ _) hL0)
        exact Finset.single_le_sum (fun n _ => hCL n) (Finset.mem_range.2 (by omega))
      · have h0 : chartWordDeriv (w.map planeDir) (χ * u) z = 0 := by
          apply image_eq_zero_of_nmem_tsupport
          exact fun h => hz (huts (word_tsupport _ _ h))
        rw [h0, abs_zero, indicator_of_not_mem hz, mul_zero]
    · rw [he]
      exact Finset.aestronglyMeasurable_sum' _ hmeas
    · rw [ENNReal.ofReal_mul hN0, ENNReal.ofReal_toReal hJt, hN, ENNReal.ofReal_natCast, he]
      refine (eLpNorm_sum_le hmeas hp1).trans ?_
      rw [← nsmul_eq_mul, ← Finset.sum_const]
      refine Finset.sum_le_sum fun ab hab => ?_
      have habs : eLpNorm (fun y => |chartWordDeriv (chartDirectionWord ab) u y|) p
          (volume.restrict W) = eLpNorm (chartWordDeriv (chartDirectionWord ab) u) p
          (volume.restrict W) := by
        simpa only [Real.norm_eq_abs] using
          eLpNorm_norm (p := p) (μ := volume.restrict W)
            (chartWordDeriv (chartDirectionWord ab) u)
      rw [habs]
      exact hsing ab hab
  -- reduction to the derivatives of the cut off function in the basis directions
  have reduce : ∀ u : PlaneCoord → ℝ, ContDiff ℝ ∞ (χ * u) →
      (∀ j : ℕ, ∀ z ∈ O, iteratedFDeriv ℝ j u z = iteratedFDeriv ℝ j (χ * u) z) →
      ∀ x ∈ closure V, ∀ y ∈ closure V, ∀ j ≤ ℓ, ∀ B : ℝ, 0 ≤ B →
      (∀ w : List (Fin 2), w.length = j →
        |chartWordDeriv (w.map planeDir) (χ * u) x -
          chartWordDeriv (w.map planeDir) (χ * u) y| ≤ B) →
      ‖iteratedFDeriv ℝ j u x - iteratedFDeriv ℝ j u y‖ ≤ 2 ^ ℓ * B := by
    intro u hutc hder x hx y hy j hj B hB h
    rw [hder j x (hVO hx), hder j y (hVO hy)]
    refine (cmm_le_dirs _).trans ?_
    have h1 : ∀ v : Fin j → Fin 2,
        |(iteratedFDeriv ℝ j (χ * u) x - iteratedFDeriv ℝ j (χ * u) y)
          fun i => planeDir (v i)| ≤ B := by
      intro v
      have he : (List.ofFn fun i => planeDir (v i)) = (List.ofFn v).map planeDir := by
        rw [List.map_ofFn]
        rfl
      rw [ContinuousMultilinearMap.sub_apply,
        ← chartWordDeriv_ofFn (χ * u) (fun m => contDiff_infty.1 hutc m),
        ← chartWordDeriv_ofFn (χ * u) (fun m => contDiff_infty.1 hutc m), he]
      exact h _ (by simp)
    refine (Finset.sum_le_sum fun v _ => h1 v).trans ?_
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fun, Fintype.card_fin,
      Fintype.card_fin, nsmul_eq_mul]
    push_cast
    exact mul_le_mul_of_nonneg_right (pow_le_pow_right₀ one_le_two hj) hB
  have hmin : 0 < min (δ₀ / 4) 1 := lt_min (by linarith) one_pos
  rcases lt_or_ge (2 : ℝ≥0∞) p with h2 | h2
  · -- `p > 2`: the two point Morrey inequality, with the exponent `1 - 2 / p`
    obtain ⟨CM, hCM, hM⟩ := morreyTwoPoint p hp h2
    have hP2 : 2 < p.toReal := by
      have := (ENNReal.toReal_lt_toReal ENNReal.ofNat_ne_top hpt).2 h2
      simpa using this
    have hβ0 : 0 < 1 - 2 / p.toReal := by
      have : 2 / p.toReal < 1 := (div_lt_one hpr).2 hP2
      linarith
    have hβα : 1 - 2 / p.toReal ≤ 1 - 2 / (((k : ℝ) - ℓ) * p.toReal) :=
      sub_le_sub_left (div_le_div_of_nonneg_left zero_le_two hpr
        (le_mul_of_one_le_left hpr.le hm1)) 1
    refine of_near W V hW hV hVW k ℓ p hp hkℓ _ hβ0 hβα _ hmin ?_
    refine ⟨2 ^ ℓ * (CM * (2 * L * N)), by positivity,
      fun u hu hLp x hx y hy h0 hd j hj => ?_⟩
    obtain ⟨hutc, huk, hder, hword, hmeas, hnorm⟩ := facts u hu hLp
    set J : ℝ := (chartJetNormPow W k p (fun ab => chartWordDeriv (chartDirectionWord ab) u) ^
      (1 / p.toReal)).toReal with hJ
    have hJ0 : 0 ≤ J := ENNReal.toReal_nonneg
    have hB : 0 ≤ CM * ‖x - y‖ ^ (1 - 2 / p.toReal) * (2 * L * N * J) :=
      mul_nonneg (mul_nonneg hCM.le (Real.rpow_nonneg (norm_nonneg _) _))
        (mul_nonneg (mul_nonneg (mul_nonneg zero_le_two hL0) hN0) hJ0)
    refine (reduce u hutc hder x hx y hy j hj _ hB fun w hw => ?_).trans (le_of_eq (by ring))
    set g := chartWordDeriv (w.map planeDir) (χ * u) with hg
    have hgc : ContDiff ℝ ∞ g := word_contDiff hutc _
    have hgk : HasCompactSupport g := word_compact huk _
    have h1 := hM g (contDiff_infty.1 hgc 1) hgk x y
    rw [Real.norm_eq_abs] at h1
    have hgrad : ∀ z, ‖fderiv ℝ g z‖ ≤ (2 * L) * W.indicator (jetSum k u) z := by
      intro z
      refine (norm_fderiv_word _ _ z).trans ?_
      have hi : ∀ i : Fin 2, |chartWordDeriv (planeDir i :: w.map planeDir) (χ * u) z| ≤
          L * W.indicator (jetSum k u) z := by
        intro i
        have h3 := hword (i :: w) (by simp only [List.length_cons]; omega) z
        rw [List.map_cons] at h3
        refine h3.trans (mul_le_mul_of_nonneg_left ?_ hL0)
        exact indicator_le_indicator_of_subset hχW (fun _ => jetSum_nonneg _ _ _) z
      refine (Finset.sum_le_sum fun i _ => hi i).trans (le_of_eq ?_)
      rw [Fin.sum_univ_two]
      ring
    have h4 : eLpNorm (fun z => ‖fderiv ℝ g z‖) p volume ≤ ENNReal.ofReal (2 * L * (N * J)) := by
      have h5 : eLpNorm (fun z => ‖fderiv ℝ g z‖) p volume
          ≤ eLpNorm ((2 * L : ℝ) • W.indicator (jetSum k u)) p volume := by
        refine eLpNorm_mono_real fun z => ?_
        rw [norm_norm]
        exact hgrad z
      refine h5.trans ?_
      rw [eLpNorm_const_smul, eLpNorm_indicator_eq_eLpNorm_restrict hW.measurableSet,
        Real.enorm_eq_ofReal (mul_nonneg zero_le_two hL0),
        ENNReal.ofReal_mul (mul_nonneg zero_le_two hL0)]
      exact mul_le_mul_left' hnorm _
    have h6 : (eLpNorm (fun z => ‖fderiv ℝ g z‖) p volume).toReal ≤ 2 * L * N * J := by
      refine (ENNReal.toReal_mono ENNReal.ofReal_ne_top h4).trans (le_of_eq ?_)
      rw [ENNReal.toReal_ofReal (mul_nonneg (mul_nonneg zero_le_two hL0) (mul_nonneg hN0 hJ0))]
      ring
    exact h1.trans (mul_le_mul_of_nonneg_left h6
      (mul_nonneg hCM.le (Real.rpow_nonneg (norm_nonneg _) _)))
  by_cases hk3 : ℓ + 3 ≤ k
  · -- `p ≤ 2` and `k ≥ ℓ + 3`: the derivatives of order `ℓ + 1` are bounded
    have hkℓ1 : ChartSobolevPointwiseCondition k (ℓ + 1) p := by
      show 2 < ((k : ℝ) - ((ℓ + 1 : ℕ) : ℝ)) * p.toReal
      have h3 : (ℓ : ℝ) + 3 ≤ k := by exact_mod_cast hk3
      have h4 : (2 : ℝ) ≤ (k : ℝ) - ((ℓ + 1 : ℕ) : ℝ) := by
        push_cast
        linarith
      calc (2 : ℝ) = 2 * 1 := by ring
        _ < 2 * p.toReal := mul_lt_mul_of_pos_left hpr1 two_pos
        _ ≤ _ := mul_le_mul_of_nonneg_right h4 hpr.le
    obtain ⟨C₂, hC₂, hsup⟩ :=
      ImplicitAtlas.Full.EL.Impl.SobolevChartEmbedding.SmoothEstimate.smoothInteriorEstimate
        W _ hW isOpen_thickening hV₁W k (ℓ + 1) p hp hkℓ1
    refine of_near W V hW hV hVW k ℓ p hp hkℓ α hα0 le_rfl _ hmin ?_
    refine ⟨C₂, hC₂.le, fun u hu hLp x hx y hy h0 hd j hj => ?_⟩
    obtain ⟨hutc, -, hder, -, -, -⟩ := facts u hu hLp
    set J : ℝ := (chartJetNormPow W k p (fun ab => chartWordDeriv (chartDirectionWord ab) u) ^
      (1 / p.toReal)).toReal with hJ
    have hJ0 : 0 ≤ J := ENNReal.toReal_nonneg
    have hd1 : ‖x - y‖ ≤ 1 := hd.trans (min_le_right _ _)
    have hd4 : ‖x - y‖ ≤ δ₀ / 4 := hd.trans (min_le_left _ _)
    have hball : ball y (δ₀ / 2) ⊆ thickening (δ₀ / 2) (closure V) := fun z hz =>
      mem_thickening_iff.2 ⟨y, hy, hz⟩
    have hballO : ball y (δ₀ / 2) ⊆ O := hball.trans (subset_closure.trans hKO)
    have hxb : x ∈ ball y (δ₀ / 2) := by
      rw [mem_ball, dist_eq_norm]
      linarith
    rw [hder j x (hVO hx), hder j y (hVO hy)]
    have hdiff : ∀ z ∈ ball y (δ₀ / 2),
        DifferentiableAt ℝ (iteratedFDeriv ℝ j (χ * u)) z := fun z _ =>
      ((contDiff_infty.1 hutc (j + 1)).differentiable_iteratedFDeriv (m := j)
        (by exact_mod_cast Nat.lt_succ_self j)).differentiableAt
    have hbound : ∀ z ∈ ball y (δ₀ / 2),
        ‖fderiv ℝ (iteratedFDeriv ℝ j (χ * u)) z‖ ≤ C₂ * J := by
      intro z hz
      rw [norm_fderiv_iteratedFDeriv, ← hder (j + 1) z (hballO hz)]
      exact hsup u hu hLp z (subset_closure (hball hz)) (j + 1) (by omega)
    have h1 := (convex_ball y (δ₀ / 2)).norm_image_sub_le_of_norm_fderiv_le hdiff hbound
      (mem_ball_self (half_pos hδ₀)) hxb
    refine h1.trans ?_
    have h2' : ‖x - y‖ ≤ ‖x - y‖ ^ α := by
      conv_lhs => rw [← Real.rpow_one ‖x - y‖]
      exact Real.rpow_le_rpow_of_exponent_ge h0 hd1 hα1
    calc C₂ * J * ‖x - y‖ ≤ C₂ * J * ‖x - y‖ ^ α :=
          mul_le_mul_of_nonneg_left h2' (mul_nonneg hC₂.le hJ0)
      _ = C₂ * ‖x - y‖ ^ α * J := by ring
  · -- `p ≤ 2` and `k = ℓ + 2`: the logarithmic potential estimate
    have hpr2 : p.toReal ≤ 2 := by
      have := (ENNReal.toReal_le_toReal hpt ENNReal.ofNat_ne_top).2 h2
      simpa using this
    have hk2 : k = ℓ + 2 := by
      have h3 : ℓ + 1 < k := by
        have h4 : (1 : ℝ) < (k : ℝ) - ℓ := by
          by_contra h
          have := mul_le_mul (not_lt.1 h) hpr2 hpr.le zero_le_one
          linarith
        have h5 : (ℓ : ℝ) + 1 < k := by linarith
        exact_mod_cast h5
      omega
    have hm2 : (k : ℝ) - ℓ = 2 := by
      rw [hk2]
      push_cast
      ring
    have hαp : α = 1 - 1 / p.toReal := by
      rw [hα, hm2]
      field_simp
      ring
    obtain ⟨q, hq, hq2, hqp, hαq⟩ : ∃ q : ℝ≥0∞, IsSobolevExponent q ∧ q < 2 ∧ q ≤ p ∧
        α ≤ 2 - 2 / q.toReal := by
      rcases lt_or_eq_of_le h2 with h3 | h3
      · refine ⟨p, hp, h3, le_rfl, ?_⟩
        have h4 : 1 / p.toReal ≤ 1 := (div_le_one hpr).2 hpr1.le
        have h5 : 2 / p.toReal = 2 * (1 / p.toReal) := by ring
        rw [hαp, h5]
        linarith
      · have h4 : p.toReal = 2 := by rw [h3]; simp
        have h32 : (ENNReal.ofReal (3 / 2)).toReal = 3 / 2 :=
          ENNReal.toReal_ofReal (by norm_num)
        have h32lt : ENNReal.ofReal (3 / 2) < 2 :=
          (ENNReal.toReal_lt_toReal ENNReal.ofReal_ne_top ENNReal.ofNat_ne_top).1
            (by rw [h32, ENNReal.toReal_ofNat]; norm_num)
        refine ⟨ENNReal.ofReal (3 / 2), ⟨ENNReal.one_lt_ofReal.2 (by norm_num),
          ENNReal.ofReal_lt_top⟩, h32lt, h3 ▸ h32lt.le, ?_⟩
        rw [hαp, h4, h32]
        norm_num
    obtain ⟨CR, hCR, hR⟩ := logPotentialTwoPoint q hq hq2 α hα0 hαq
    have hqt : q ≠ ⊤ := hq.2.ne
    have hq0 : q ≠ 0 := (lt_trans one_pos hq.1).ne'
    have hsuppfin : volume (tsupport χ) ≠ ⊤ := hχc.measure_lt_top.ne
    set Vc : ℝ≥0∞ := (volume.restrict (tsupport χ)) univ ^ (1 / q.toReal - 1 / p.toReal)
      with hVc
    have hexp0 : 0 ≤ 1 / q.toReal - 1 / p.toReal := by
      have h3 : q.toReal ≤ p.toReal := ENNReal.toReal_mono hpt hqp
      have h4 : 0 < q.toReal := ENNReal.toReal_pos hq0 hqt
      exact sub_nonneg.2 (one_div_le_one_div_of_le h4 h3)
    have hVct : Vc ≠ ⊤ := by
      refine (ENNReal.rpow_lt_top_of_nonneg hexp0 ?_).ne
      rwa [Measure.restrict_apply_univ]
    refine of_near W V hW hV hVW k ℓ p hp hkℓ α hα0 le_rfl _ hmin ?_
    refine ⟨2 ^ ℓ * (CR * (4 * L * N * Vc.toReal)), by positivity,
      fun u hu hLp x hx y hy h0 hd j hj => ?_⟩
    obtain ⟨hutc, huk, hder, hword, hmeas, hnorm⟩ := facts u hu hLp
    set J : ℝ := (chartJetNormPow W k p (fun ab => chartWordDeriv (chartDirectionWord ab) u) ^
      (1 / p.toReal)).toReal with hJ
    have hJ0 : 0 ≤ J := ENNReal.toReal_nonneg
    have hd1 : ‖x - y‖ ≤ 1 := hd.trans (min_le_right _ _)
    have hB : 0 ≤ CR * ‖x - y‖ ^ α * (4 * L * N * Vc.toReal * J) :=
      mul_nonneg (mul_nonneg hCR.le (Real.rpow_nonneg (norm_nonneg _) α))
        (mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg (by norm_num) hL0) hN0)
          ENNReal.toReal_nonneg) hJ0)
    refine (reduce u hutc hder x hx y hy j hj _ hB fun w hw => ?_).trans (le_of_eq (by ring))
    set g := chartWordDeriv (w.map planeDir) (χ * u) with hg
    have hgc : ContDiff ℝ ∞ g := word_contDiff hutc _
    have hgk : HasCompactSupport g := word_compact huk _
    have h1 := hR g (contDiff_infty.1 hgc 2) hgk x y hd1
    rw [Real.norm_eq_abs] at h1
    have hhess : ∀ z, ‖fderiv ℝ (fderiv ℝ g) z‖ ≤
        (4 * L) * (tsupport χ).indicator (jetSum k u) z := by
      intro z
      refine (norm_fderiv_fderiv_word _ _ hutc z).trans ?_
      have hi : ∀ i' i : Fin 2,
          |chartWordDeriv (planeDir i' :: planeDir i :: w.map planeDir) (χ * u) z| ≤
            L * (tsupport χ).indicator (jetSum k u) z := by
        intro i' i
        have h3 := hword (i' :: i :: w) (by simp only [List.length_cons]; omega) z
        rwa [List.map_cons, List.map_cons] at h3
      refine (Finset.sum_le_sum fun i' _ => Finset.sum_le_sum fun i _ => hi i' i).trans
        (le_of_eq ?_)
      rw [Fin.sum_univ_two, Fin.sum_univ_two]
      ring
    have h4 : eLpNorm (fun z => ‖fderiv ℝ (fderiv ℝ g) z‖) q volume ≤
        ENNReal.ofReal (4 * L) * (ENNReal.ofReal (N * J) * Vc) := by
      have h5 : eLpNorm (fun z => ‖fderiv ℝ (fderiv ℝ g) z‖) q volume
          ≤ eLpNorm ((4 * L : ℝ) • (tsupport χ).indicator (jetSum k u)) q volume := by
        refine eLpNorm_mono_real fun z => ?_
        exact (norm_norm (fderiv ℝ (fderiv ℝ g) z)).le.trans (hhess z)
      refine h5.trans ?_
      rw [eLpNorm_const_smul,
        eLpNorm_indicator_eq_eLpNorm_restrict (isClosed_tsupport χ).measurableSet,
        Real.enorm_eq_ofReal (mul_nonneg (by norm_num) hL0)]
      refine mul_le_mul_left' ?_ _
      have hmono : volume.restrict (tsupport χ) ≤ volume.restrict W :=
        Measure.restrict_mono hχW le_rfl
      refine (eLpNorm_le_eLpNorm_mul_rpow_measure_univ hqp
        (hmeas.mono_measure hmono)).trans ?_
      exact mul_le_mul_right' ((eLpNorm_mono_measure _ hmono).trans hnorm) _
    have h6 : (eLpNorm (fun z => ‖fderiv ℝ (fderiv ℝ g) z‖) q volume).toReal ≤
        4 * L * N * Vc.toReal * J := by
      refine (ENNReal.toReal_mono (ENNReal.mul_ne_top ENNReal.ofReal_ne_top
        (ENNReal.mul_ne_top ENNReal.ofReal_ne_top hVct)) h4).trans (le_of_eq ?_)
      rw [ENNReal.toReal_mul, ENNReal.toReal_mul,
        ENNReal.toReal_ofReal (mul_nonneg (by norm_num) hL0),
        ENNReal.toReal_ofReal (mul_nonneg hN0 hJ0)]
      ring
    exact h1.trans (mul_le_mul_of_nonneg_left h6
      (mul_nonneg hCR.le (Real.rpow_nonneg (norm_nonneg _) α)))

end ImplicitAtlas.Impl.Full.XP.TerminalAnalysis.RecoveredFredholm.LocalChart.Morrey
