import Mathlib
import ImplicitAtlas.Specs.Full.EL.WeakDerivatives
import ImplicitAtlas.Impl.Full.EL.SobolevChartEmbedding.RieszKernel

/-!
# Interior Sobolev estimate for smooth functions in a chart (card PRA01-LC-SIE)

For `(k - ℓ) p > 2` the `C^ℓ` norm on a relatively compact `V` of a smooth function on the open
set `W` is bounded by its `W^{k,p}(W)` chart norm (Pardon v6, (B.1.7), (C.1.10), §C.4).

Proof: multiply by a cutoff, represent a compactly supported function by the Riesz potential of
its gradient (integration along rays and polar coordinates), iterate, and apply the bound for the
iterated kernel.
-/

noncomputable section

namespace ImplicitAtlas.Full.EL.Impl.SobolevChartEmbedding.SmoothEstimate

open MeasureTheory Metric Set
open scoped ENNReal NNReal Topology ContDiff
open ImplicitAtlas.Full.EL.Impl.SobolevChartEmbedding.RieszKernel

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

/-! ### The one step representation inequality -/

/-- A compactly supported `C^1` function on the plane is bounded by the Riesz potential of its
gradient. -/
private theorem enorm_le_riesz {g : PlaneCoord → ℝ} (hg : ContDiff ℝ 1 g)
    (hc : HasCompactSupport g) (x : PlaneCoord) :
    ‖g x‖ₑ ≤ ∫⁻ y, ENNReal.ofReal ‖x - y‖⁻¹ * ‖fderiv ℝ g y‖ₑ := by
  set e : ℂ ≃ₗᵢ[ℝ] PlaneCoord := Complex.orthonormalBasisOneI.repr with he
  set d : ℝ → PlaneCoord := fun θ => e (Complex.polarCoord.symm (1, θ)) with hd
  have hdn : ∀ θ, ‖d θ‖ = 1 := fun θ => by
    simp only [hd, LinearIsometryEquiv.norm_map, Complex.norm_eq_abs,
      Complex.polarCoord_symm_abs, abs_one]
  have hsmul : ∀ t θ : ℝ, Complex.polarCoord.symm (t, θ)
      = t • Complex.polarCoord.symm (1, θ) := by
    intro t θ
    rw [Complex.polarCoord_symm_apply, Complex.polarCoord_symm_apply, Complex.real_smul]
    simp
  have hed : ∀ t θ : ℝ, e (Complex.polarCoord.symm (t, θ)) = t • d θ := fun t θ => by
    rw [hsmul, _root_.map_smul]
  have hfc : Continuous (fderiv ℝ g) := hg.continuous_fderiv le_rfl
  obtain ⟨R, -, hR⟩ := (show Bornology.IsBounded (tsupport g) from
    hc.isBounded).subset_ball_lt 0 (0 : PlaneCoord)
  have hray : ∀ θ : ℝ, ‖g x‖ₑ ≤ ∫⁻ t in Ioi (0 : ℝ), ‖fderiv ℝ g (x + t • d θ)‖ₑ := by
    intro θ
    set h : ℝ → ℝ := fun t => g (x + t • d θ) with hh
    have hline : ContDiff ℝ 1 (fun t : ℝ => x + t • d θ) :=
      contDiff_const.add (contDiff_id.smul contDiff_const)
    have h1 : ContDiff ℝ 1 h := hg.comp hline
    have h2 : HasCompactSupport h := by
      refine HasCompactSupport.intro (isCompact_Icc (a := -(R + ‖x‖)) (b := R + ‖x‖))
        fun t ht => ?_
      show g (x + t • d θ) = 0
      apply image_eq_zero_of_nmem_tsupport
      intro hmem
      have hlt := mem_ball_zero_iff.1 (hR hmem)
      have htd : ‖t • d θ‖ = |t| := by rw [norm_smul, hdn, mul_one, Real.norm_eq_abs]
      have htri : ‖t • d θ‖ ≤ ‖x + t • d θ‖ + ‖x‖ := by
        have := norm_sub_le (x + t • d θ) x
        rwa [add_sub_cancel_left] at this
      apply ht
      rw [mem_Icc, ← abs_le]
      linarith
    have h3 : ∀ t, deriv h t = fderiv ℝ g (x + t • d θ) (d θ) := by
      intro t
      have hl : HasDerivAt (fun t : ℝ => x + t • d θ) (d θ) t := by
        simpa using ((hasDerivAt_id t).smul_const (d θ)).const_add x
      exact ((hg.differentiable le_rfl _).hasFDerivAt.comp_hasDerivAt t hl).deriv
    have h4 := h2.integral_Ioi_deriv_eq h1 0
    have h5 : h 0 = g x := by simp [hh]
    rw [h5] at h4
    rw [← enorm_neg (g x), ← h4]
    refine le_trans (enorm_integral_le_lintegral_enorm _) (lintegral_mono fun t => ?_)
    rw [h3, ← ofReal_norm_eq_enorm, ← ofReal_norm_eq_enorm]
    refine ENNReal.ofReal_le_ofReal ?_
    simpa [hdn] using (fderiv ℝ g (x + t • d θ)).le_opNorm (d θ)
  set G : ℝ × ℝ → ℝ≥0∞ := fun q => ‖fderiv ℝ g (x + q.1 • d q.2)‖ₑ with hG
  have hGm : Measurable G := by
    have hdc : Continuous d := by
      have : Continuous fun θ : ℝ => Complex.polarCoord.symm (1, θ) := by
        simp only [Complex.polarCoord_symm_apply]
        fun_prop
      exact e.continuous.comp this
    exact (hfc.comp (continuous_const.add
      (continuous_fst.smul (hdc.comp continuous_snd)))).enorm.measurable
  have h6 : ‖g x‖ₑ ≤ ∫⁻ θ in Ioo (-Real.pi) Real.pi, ∫⁻ t in Ioi (0 : ℝ), G (t, θ) := by
    refine le_trans ?_ (lintegral_mono fun θ => hray θ)
    rw [setLIntegral_const, Real.volume_Ioo]
    refine le_mul_of_one_le_right' ?_
    rw [ENNReal.one_le_ofReal]
    linarith [Real.pi_gt_three]
  have h7 : (∫⁻ θ in Ioo (-Real.pi) Real.pi, ∫⁻ t in Ioi (0 : ℝ), G (t, θ))
      = ∫⁻ q in polarCoord.target, G q := by
    rw [polarCoord_target, Measure.volume_eq_prod, ← Measure.prod_restrict,
      lintegral_prod_symm _ hGm.aemeasurable]
  set f : ℂ → ℝ≥0∞ := fun w => ENNReal.ofReal ‖w‖⁻¹ * ‖fderiv ℝ g (x + e w)‖ₑ with hf
  have h8 : (∫⁻ q in polarCoord.target, G q) = ∫⁻ w, f w := by
    rw [← Complex.lintegral_comp_polarCoord_symm f]
    refine setLIntegral_congr_fun polarCoord.open_target.measurableSet
      (Filter.Eventually.of_forall fun q hq => ?_)
    have hq1 : 0 < q.1 := by
      rw [polarCoord_target] at hq
      exact hq.1
    have hn : ‖Complex.polarCoord.symm q‖ = q.1 := by
      rw [Complex.norm_eq_abs, Complex.polarCoord_symm_abs, abs_of_pos hq1]
    have hq2 : e (Complex.polarCoord.symm q) = q.1 • d q.2 := hed q.1 q.2
    simp only [hf, hG, hn, hq2, smul_eq_mul]
    rw [← mul_assoc, ← ENNReal.ofReal_mul hq1.le, mul_inv_cancel₀ hq1.ne', ENNReal.ofReal_one,
      one_mul]
  have h9 : (∫⁻ w, f w) = ∫⁻ y, ENNReal.ofReal ‖x - y‖⁻¹ * ‖fderiv ℝ g y‖ₑ := by
    have hmp : MeasurePreserving (fun w : ℂ => x + e w) volume volume :=
      (measurePreserving_add_left volume x).comp e.measurePreserving
    have hm : Measurable fun y : PlaneCoord =>
        ENNReal.ofReal ‖x - y‖⁻¹ * ‖fderiv ℝ g y‖ₑ :=
      (((measurable_const.sub measurable_id).norm.inv).ennreal_ofReal).mul hfc.enorm.measurable
    rw [← hmp.lintegral_comp hm]
    refine lintegral_congr fun w => ?_
    have hxw : ‖x - (x + e w)‖ = ‖w‖ := by
      rw [sub_add_cancel_left, norm_neg, e.norm_map]
    simp only [hf, hxw]
  calc ‖g x‖ₑ ≤ _ := h6
    _ = _ := h7
    _ = _ := h8
    _ = _ := h9

/-! ### Iteration -/

/-- The sum of `|∂^w g|` over all words `w` of length `m` in the coordinate directions. -/
private def wordSum : ℕ → (PlaneCoord → ℝ) → PlaneCoord → ℝ
  | 0, g => fun x => |g x|
  | m + 1, g => fun x =>
      wordSum m (chartWordDeriv [planeDir 0] g) x + wordSum m (chartWordDeriv [planeDir 1] g) x

private theorem wordSum_nonneg :
    ∀ (m : ℕ) (g : PlaneCoord → ℝ) (x : PlaneCoord), 0 ≤ wordSum m g x
  | 0, _, _ => abs_nonneg _
  | m + 1, _, x => add_nonneg (wordSum_nonneg m _ x) (wordSum_nonneg m _ x)

private theorem kernel_add_le (z₀ : PlaneCoord) (r : ℝ) {g₁ g₂ : PlaneCoord → ℝ}
    (h1 : ∀ y, 0 ≤ g₁ y) (h2 : ∀ y, 0 ≤ g₂ y) :
    ∀ (m : ℕ) (x : PlaneCoord), rieszKernelENN z₀ r m g₁ x + rieszKernelENN z₀ r m g₂ x
      ≤ rieszKernelENN z₀ r m (fun y => g₁ y + g₂ y) x
  | 0, x => by
      show ‖g₁ x‖ₑ + ‖g₂ x‖ₑ ≤ ‖g₁ x + g₂ x‖ₑ
      rw [Real.enorm_eq_ofReal (h1 x), Real.enorm_eq_ofReal (h2 x),
        Real.enorm_eq_ofReal (add_nonneg (h1 x) (h2 x)), ENNReal.ofReal_add (h1 x) (h2 x)]
  | m + 1, x => by
      show (∫⁻ y in ball z₀ r, ENNReal.ofReal ‖x - y‖⁻¹ * rieszKernelENN z₀ r m g₁ y)
          + (∫⁻ y in ball z₀ r, ENNReal.ofReal ‖x - y‖⁻¹ * rieszKernelENN z₀ r m g₂ y)
          ≤ ∫⁻ y in ball z₀ r, ENNReal.ofReal ‖x - y‖⁻¹
              * rieszKernelENN z₀ r m (fun y => g₁ y + g₂ y) y
      refine le_trans (le_lintegral_add _ _) (lintegral_mono fun y => ?_)
      show ENNReal.ofReal ‖x - y‖⁻¹ * rieszKernelENN z₀ r m g₁ y
          + ENNReal.ofReal ‖x - y‖⁻¹ * rieszKernelENN z₀ r m g₂ y
          ≤ ENNReal.ofReal ‖x - y‖⁻¹ * rieszKernelENN z₀ r m (fun y => g₁ y + g₂ y) y
      rw [← mul_add]
      exact mul_le_mul_left' (kernel_add_le z₀ r h1 h2 m y) _

private theorem enorm_clm_le (L : PlaneCoord →L[ℝ] ℝ) :
    ‖L‖ₑ ≤ ‖L (planeDir 0)‖ₑ + ‖L (planeDir 1)‖ₑ := by
  have hco : ∀ (v : PlaneCoord) (i : Fin 2), |v i| ≤ ‖v‖ := by
    intro v i
    rw [EuclideanSpace.norm_eq]
    refine Real.le_sqrt_of_sq_le ?_
    have := Finset.single_le_sum (s := Finset.univ) (f := fun i : Fin 2 => ‖v i‖ ^ 2)
      (fun i _ => sq_nonneg _) (Finset.mem_univ i)
    simpa only [Real.norm_eq_abs] using this
  have h : ‖L‖ ≤ ‖L (planeDir 0)‖ + ‖L (planeDir 1)‖ := by
    refine L.opNorm_le_bound (add_nonneg (norm_nonneg _) (norm_nonneg _)) fun v => ?_
    have hv : v = v 0 • planeDir 0 + v 1 • planeDir 1 := by
      have := (EuclideanSpace.basisFun (Fin 2) ℝ).sum_repr v
      simpa [planeDir, Fin.sum_univ_two] using this.symm
    have hL : L v = v 0 * L (planeDir 0) + v 1 * L (planeDir 1) := by
      conv_lhs => rw [hv]
      rw [_root_.map_add, _root_.map_smul, _root_.map_smul, smul_eq_mul, smul_eq_mul]
    simp only [Real.norm_eq_abs]
    rw [hL]
    refine le_trans (abs_add _ _) ?_
    rw [abs_mul, abs_mul, add_mul, mul_comm |L (planeDir 0)|, mul_comm |L (planeDir 1)|]
    exact add_le_add (mul_le_mul_of_nonneg_right (hco v 0) (abs_nonneg _))
      (mul_le_mul_of_nonneg_right (hco v 1) (abs_nonneg _))
  rw [← ofReal_norm_eq_enorm, ← ofReal_norm_eq_enorm, ← ofReal_norm_eq_enorm,
    ← ENNReal.ofReal_add (norm_nonneg _) (norm_nonneg _)]
  exact ENNReal.ofReal_le_ofReal h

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

private theorem enorm_le_kernel (z₀ : PlaneCoord) (r : ℝ) :
    ∀ (m : ℕ) (g : PlaneCoord → ℝ), ContDiff ℝ ∞ g → HasCompactSupport g →
      tsupport g ⊆ ball z₀ r → ∀ x, ‖g x‖ₑ ≤ rieszKernelENN z₀ r m (wordSum m g) x
  | 0, g, _, _, _, x => by
      show ‖g x‖ₑ ≤ ‖|g x|‖ₑ
      rw [← Real.norm_eq_abs, enorm_norm]
  | m + 1, g, hg, hc, hs, x => by
      have h1 := enorm_le_riesz (contDiff_infty.1 hg 1) hc x
      have h2 : (∫⁻ y, ENNReal.ofReal ‖x - y‖⁻¹ * ‖fderiv ℝ g y‖ₑ)
          = ∫⁻ y in ball z₀ r, ENNReal.ofReal ‖x - y‖⁻¹ * ‖fderiv ℝ g y‖ₑ := by
        rw [← lintegral_indicator measurableSet_ball]
        refine lintegral_congr fun y => ?_
        by_cases hy : y ∈ ball z₀ r
        · rw [indicator_of_mem hy]
        · rw [indicator_of_not_mem hy]
          have h0 : fderiv ℝ g y = 0 := fderiv_of_not_mem_tsupport ℝ fun h => hy (hs h)
          simp [h0]
      rw [h2] at h1
      refine h1.trans ?_
      show (∫⁻ y in ball z₀ r, ENNReal.ofReal ‖x - y‖⁻¹ * ‖fderiv ℝ g y‖ₑ)
        ≤ ∫⁻ y in ball z₀ r, ENNReal.ofReal ‖x - y‖⁻¹
            * rieszKernelENN z₀ r m (wordSum (m + 1) g) y
      refine lintegral_mono fun y => mul_le_mul_left' ?_ _
      have hrec : ∀ i : Fin 2, ‖chartWordDeriv [planeDir i] g y‖ₑ
          ≤ rieszKernelENN z₀ r m (wordSum m (chartWordDeriv [planeDir i] g)) y := fun i =>
        enorm_le_kernel z₀ r m _ (word_contDiff hg _) (word_compact hc _)
          ((word_tsupport g _).trans hs) y
      refine (enorm_clm_le (fderiv ℝ g y)).trans ?_
      refine (add_le_add (hrec 0) (hrec 1)).trans ?_
      exact kernel_add_le z₀ r (wordSum_nonneg m _) (wordSum_nonneg m _) m y

private theorem wordSum_le {u : PlaneCoord → ℝ} (hu : ContDiff ℝ ∞ u) :
    ∀ (m : ℕ) (w : List (Fin 2)) (y : PlaneCoord),
      wordSum m (chartWordDeriv (w.map planeDir) u) y
        ≤ 2 ^ m * jetSum (m + w.length) u y
  | 0, w, y => by
      rw [pow_zero, one_mul, zero_add]
      exact word_le_jetSum isOpen_univ hu.contDiffOn w (mem_univ y)
  | m + 1, w, y => by
      have h : ∀ i : Fin 2,
          wordSum m (chartWordDeriv [planeDir i] (chartWordDeriv (w.map planeDir) u)) y
            ≤ 2 ^ m * jetSum (m + 1 + w.length) u y := by
        intro i
        have he : chartWordDeriv [planeDir i] (chartWordDeriv (w.map planeDir) u)
            = chartWordDeriv ((i :: w).map planeDir) u := rfl
        have hl : m + (i :: w).length = m + 1 + w.length := by
          simp only [List.length_cons]
          omega
        rw [he, ← hl]
        exact wordSum_le hu m (i :: w) y
      show wordSum m (chartWordDeriv [planeDir 0] (chartWordDeriv (w.map planeDir) u)) y
          + wordSum m (chartWordDeriv [planeDir 1] (chartWordDeriv (w.map planeDir) u)) y ≤ _
      refine (add_le_add (h 0) (h 1)).trans (le_of_eq ?_)
      rw [pow_succ]
      ring

/-! ### The estimate -/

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

/-- **Interior Sobolev estimate for smooth functions**: for `(k - ℓ) p > 2`, all derivatives of
order at most `ℓ` on `closure V` are bounded by the `W^{k,p}(W)` chart norm. -/
theorem smoothInteriorEstimate (W V : Set PlaneCoord) (hW : IsOpen W) (_hV : IsOpen V)
    (hVW : IsChartRelCompact V W) (k ℓ : ℕ) (p : ℝ≥0∞) (hp : IsSobolevExponent p)
    (hkℓ : ChartSobolevPointwiseCondition k ℓ p) :
    ∃ C : ℝ, 0 < C ∧ ∀ u : PlaneCoord → ℝ, (∀ m : ℕ, ContDiffOn ℝ m u W) →
      (∀ ab ∈ chartMultiIndices k,
        Memℒp (chartWordDeriv (chartDirectionWord ab) u) p (volume.restrict W)) →
      ∀ x ∈ closure V, ∀ j : ℕ, j ≤ ℓ →
        ‖iteratedFDeriv ℝ j u x‖ ≤
          C * (chartJetNormPow W k p (fun ab => chartWordDeriv (chartDirectionWord ab) u) ^
            (1 / p.toReal)).toReal := by
  have hp1 : 1 ≤ p := hp.1.le
  have hp0 : p ≠ 0 := (lt_trans one_pos hp.1).ne'
  have hpt : p ≠ ⊤ := hp.2.ne
  have hpr : 0 < p.toReal := ENNReal.toReal_pos hp0 hpt
  have hkℓ' : 2 < ((k : ℝ) - ℓ) * p.toReal := hkℓ
  have hℓk : ℓ < k := by
    have h0 : 0 < (k : ℝ) - ℓ := by
      by_contra h
      have := mul_nonpos_of_nonpos_of_nonneg (not_lt.1 h) hpr.le
      linarith
    exact_mod_cast sub_pos.1 h0
  have hmp : ∀ j ≤ ℓ, 2 < ((k - j : ℕ) : ℝ≥0∞) * p := by
    intro j hj
    rw [← ENNReal.toReal_lt_toReal (by simp) (ENNReal.mul_ne_top (by simp) hpt),
      ENNReal.toReal_mul, ENNReal.toReal_nat, ENNReal.toReal_ofNat,
      Nat.cast_sub (hj.trans hℓk.le)]
    refine lt_of_lt_of_le hkℓ' (mul_le_mul_of_nonneg_right ?_ hpr.le)
    have : (j : ℝ) ≤ ℓ := by exact_mod_cast hj
    linarith
  obtain ⟨χ, O, hχ, hχc, hχW, hO, hKO, hχ1⟩ := cutoff hW hVW.1 hVW.2
  obtain ⟨r, -, hr⟩ := (show Bornology.IsBounded (tsupport χ) from
    hχc.isBounded).subset_ball_lt 0 (0 : PlaneCoord)
  have hker : ∀ m : ℕ, ∃ C : ℝ≥0∞, C < ⊤ ∧ (2 < (m : ℝ≥0∞) * p → ∀ g : PlaneCoord → ℝ,
      AEMeasurable (fun y => ‖g y‖ₑ) (volume.restrict (ball (0 : PlaneCoord) r)) →
      ∀ x ∈ closedBall (0 : PlaneCoord) r, rieszKernelENN 0 r m g x ≤
        C * (∫⁻ y in ball (0 : PlaneCoord) r, ‖g y‖ₑ ^ p.toReal) ^ (1 / p.toReal)) := by
    intro m
    by_cases h : 2 < (m : ℝ≥0∞) * p
    · obtain ⟨C, hC, hb⟩ := rieszKernelENN_le 0 (r := r) p hp m h
      exact ⟨C, hC, fun _ => hb⟩
    · exact ⟨0, ENNReal.zero_lt_top, fun h' => absurd h' h⟩
  choose Ck hCk hkb using hker
  have hlb : ∀ n : ℕ, ∃ C : ℝ, 0 ≤ C ∧ ∀ u : PlaneCoord → ℝ, ContDiffOn ℝ ∞ u W →
      ∀ w : List (Fin 2), w.length = n → ∀ x ∈ W,
        |chartWordDeriv (w.map planeDir) (χ * u) x| ≤ C * jetSum n u x := fun n =>
    leibniz_bound hW n χ hχ hχc
  choose CL hCL hLb using hlb
  set L : ℝ := ∑ n ∈ Finset.range (k + 1), CL n with hL
  have hL0 : 0 ≤ L := Finset.sum_nonneg fun n _ => hCL n
  set N : ℝ := ((chartMultiIndices k).card : ℝ) with hN
  have hN0 : 0 ≤ N := Nat.cast_nonneg _
  set Kc : ℕ → ℝ≥0∞ := fun m =>
    Ck m * (ENNReal.ofReal (2 ^ m * (N * L)) * ((chartMultiIndices k).card : ℝ≥0∞)) with hKc
  have hKct : ∀ m, Kc m ≠ ⊤ := fun m =>
    ENNReal.mul_ne_top (hCk m).ne
      (ENNReal.mul_ne_top ENNReal.ofReal_ne_top (ENNReal.natCast_ne_top _))
  set B : ℝ := ∑ j ∈ Finset.range (ℓ + 1), 2 ^ j * (2 ^ j * (Kc (k - j)).toReal) with hB
  have hB0 : 0 ≤ B := Finset.sum_nonneg fun j _ =>
    mul_nonneg (by positivity) (mul_nonneg (by positivity) ENNReal.toReal_nonneg)
  refine ⟨B + 1, by linarith, fun u hu hLp x hx j hj => ?_⟩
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
  set ut : PlaneCoord → ℝ := χ * u with hut
  have hutc : ContDiff ℝ ∞ ut := by
    refine contDiff_iff_contDiffAt.2 fun y => ?_
    by_cases hy : y ∈ tsupport χ
    · exact hχ.contDiffAt.mul (huW.contDiffAt (hW.mem_nhds (hχW hy)))
    · have h0 : χ =ᶠ[𝓝 y] 0 := not_mem_tsupport_iff_eventuallyEq.1 hy
      refine (contDiffAt_const (c := (0 : ℝ))).congr_of_eventuallyEq ?_
      filter_upwards [h0] with z hz
      show χ z * u z = 0
      rw [hz, Pi.zero_apply, zero_mul]
  have huts : tsupport ut ⊆ tsupport χ := tsupport_mul_subset_left
  have hutk : HasCompactSupport ut := hχc.mul_right
  -- every derivative of order `k` of the cut off function is controlled by `u`
  have hjet : ∀ y, jetSum k ut y ≤ (N * L) * W.indicator (jetSum k u) y := by
    intro y
    have hterm : ∀ ab ∈ chartMultiIndices k,
        |chartWordDeriv (chartDirectionWord ab) ut y| ≤ L * W.indicator (jetSum k u) y := by
      rintro ⟨a, b⟩ hab
      have hab' : a + b ≤ k := mem_multi.1 hab
      by_cases hy : y ∈ W
      · rw [indicator_of_mem hy, dirWord_eq_map]
        have h1 := hLb (a + b) u huW (List.replicate a (0 : Fin 2) ++ List.replicate b 1)
          (by simp) y hy
        refine h1.trans (mul_le_mul ?_ (jetSum_mono hab' u y) (jetSum_nonneg _ _ _) hL0)
        exact Finset.single_le_sum (fun n _ => hCL n) (Finset.mem_range.2 (by omega))
      · have h0 : chartWordDeriv (chartDirectionWord (a, b)) ut y = 0 := by
          apply image_eq_zero_of_nmem_tsupport
          exact fun h => hy (hχW (huts (word_tsupport _ _ h)))
        rw [h0, abs_zero, indicator_of_not_mem hy, mul_zero]
    calc jetSum k ut y ≤ ∑ _ab ∈ chartMultiIndices k, L * W.indicator (jetSum k u) y :=
          Finset.sum_le_sum hterm
      _ = (N * L) * W.indicator (jetSum k u) y := by
          rw [Finset.sum_const, nsmul_eq_mul, hN, mul_assoc]
  have hmeas : ∀ ab ∈ chartMultiIndices k, AEStronglyMeasurable
      (fun y => |chartWordDeriv (chartDirectionWord ab) u y|) (volume.restrict W) := by
    intro ab hab
    simpa only [Real.norm_eq_abs] using (hLp ab hab).1.norm
  have hjetLp : eLpNorm (jetSum k u) p (volume.restrict W)
      ≤ ((chartMultiIndices k).card : ℝ≥0∞) * J := by
    have he : jetSum k u = ∑ ab ∈ chartMultiIndices k,
        fun y => |chartWordDeriv (chartDirectionWord ab) u y| := by
      funext y
      rw [Finset.sum_apply]
      rfl
    rw [he]
    refine (eLpNorm_sum_le hmeas hp1).trans ?_
    rw [← nsmul_eq_mul, ← Finset.sum_const]
    refine Finset.sum_le_sum fun ab hab => ?_
    have habs : eLpNorm (fun y => |chartWordDeriv (chartDirectionWord ab) u y|) p
        (volume.restrict W) = eLpNorm (chartWordDeriv (chartDirectionWord ab) u) p
        (volume.restrict W) := by
      simpa only [Real.norm_eq_abs] using
        eLpNorm_norm (p := p) (μ := volume.restrict W) (chartWordDeriv (chartDirectionWord ab) u)
    rw [habs]
    exact hsing ab hab
  -- the pointwise bound for every derivative of order at most `ℓ`
  have hbound : ∀ w : List (Fin 2), w.length = j → ∀ z ∈ closedBall (0 : PlaneCoord) r,
      |chartWordDeriv (w.map planeDir) ut z| ≤ (Kc (k - j)).toReal * J.toReal := by
    intro w hw z hz
    set g := chartWordDeriv (w.map planeDir) ut with hg
    set m := k - j with hm
    have hgc : ContDiff ℝ ∞ g := word_contDiff hutc _
    have hgk : HasCompactSupport g := word_compact hutk _
    have hgs : tsupport g ⊆ ball (0 : PlaneCoord) r := (word_tsupport _ _).trans (huts.trans hr)
    have h1 := enorm_le_kernel 0 r m g hgc hgk hgs z
    have hmk : m + w.length = k := by
      rw [hw, hm]
      omega
    have hle : ∀ y, wordSum m g y ≤ 2 ^ m * (N * L) * W.indicator (jetSum k u) y := by
      intro y
      have h2 := wordSum_le hutc m w y
      rw [hmk] at h2
      refine h2.trans ?_
      rw [mul_assoc]
      exact mul_le_mul_of_nonneg_left (hjet y) (by positivity)
    have hwm : AEMeasurable (fun y => ‖wordSum m g y‖ₑ)
        (volume.restrict (ball (0 : PlaneCoord) r)) := by
      have hcont : ∀ (n : ℕ) (f : PlaneCoord → ℝ), ContDiff ℝ ∞ f → Continuous (wordSum n f) := by
        intro n
        induction n with
        | zero => exact fun f hf => hf.continuous.abs
        | succ n ih =>
            exact fun f hf => (ih _ (word_contDiff hf _)).add (ih _ (word_contDiff hf _))
      exact (hcont m g hgc).enorm.measurable.aemeasurable
    have h3 := hkb m (hmp j hj) (wordSum m g) hwm z hz
    rw [← eLpNorm_eq_lintegral_rpow_enorm hp0 hpt] at h3
    have h4 : eLpNorm (wordSum m g) p (volume.restrict (ball (0 : PlaneCoord) r))
        ≤ ENNReal.ofReal (2 ^ m * (N * L))
          * (((chartMultiIndices k).card : ℝ≥0∞) * J) := by
      refine (eLpNorm_mono_measure _ Measure.restrict_le_self).trans ?_
      have h5 : eLpNorm (wordSum m g) p volume
          ≤ eLpNorm ((2 ^ m * (N * L) : ℝ) • W.indicator (jetSum k u)) p volume := by
        refine eLpNorm_mono_real fun y => ?_
        rw [Real.norm_of_nonneg (wordSum_nonneg _ _ _)]
        exact hle y
      refine h5.trans ?_
      rw [eLpNorm_const_smul, eLpNorm_indicator_eq_eLpNorm_restrict hW.measurableSet,
        Real.enorm_eq_ofReal (mul_nonneg (by positivity) (mul_nonneg hN0 hL0))]
      exact mul_le_mul_left' hjetLp _
    have h6 : ‖g z‖ₑ ≤ Kc m * J := by
      refine h1.trans (h3.trans ?_)
      refine (mul_le_mul_left' h4 (Ck m)).trans (le_of_eq ?_)
      simp only [hKc, mul_assoc]
    have h7 := ENNReal.toReal_mono (ENNReal.mul_ne_top (hKct m) hJt) h6
    rwa [toReal_enorm, ENNReal.toReal_mul, Real.norm_eq_abs] at h7
  have hxχ : x ∈ tsupport χ := by
    refine subset_tsupport _ ?_
    rw [Function.mem_support, hχ1 (hKO hx)]
    exact one_ne_zero
  have hxr : x ∈ closedBall (0 : PlaneCoord) r := ball_subset_closedBall (hr hxχ)
  have hder : iteratedFDeriv ℝ j u x = iteratedFDeriv ℝ j ut x := by
    have hEq : EqOn u ut O := fun y hy => by
      show u y = χ y * u y
      rw [hχ1 hy, Pi.one_apply, one_mul]
    rw [← iteratedFDerivWithin_of_isOpen j hO (hKO hx),
      ← iteratedFDerivWithin_of_isOpen j hO (hKO hx)]
    exact iteratedFDerivWithin_congr hEq (hKO hx) j
  have hsum : (∑ v : Fin j → Fin 2,
      |chartWordDeriv (List.ofFn fun i => planeDir (v i)) ut x|)
      ≤ 2 ^ j * ((Kc (k - j)).toReal * J.toReal) := by
    have h1 : ∀ v : Fin j → Fin 2,
        |chartWordDeriv (List.ofFn fun i => planeDir (v i)) ut x|
          ≤ (Kc (k - j)).toReal * J.toReal := by
      intro v
      have he : (List.ofFn fun i => planeDir (v i)) = (List.ofFn v).map planeDir := by
        rw [List.map_ofFn]
        rfl
      rw [he]
      exact hbound _ (by simp) x hxr
    refine (Finset.sum_le_sum fun v _ => h1 v).trans (le_of_eq ?_)
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fun, Fintype.card_fin, Fintype.card_fin,
      nsmul_eq_mul]
    push_cast
    ring
  rw [hder]
  refine (norm_iteratedFDeriv_le j ut (fun m => contDiff_infty.1 hutc m) x).trans ?_
  refine (mul_le_mul_of_nonneg_left hsum (by positivity)).trans ?_
  have hterm : 2 ^ j * (2 ^ j * (Kc (k - j)).toReal) ≤ B :=
    Finset.single_le_sum (s := Finset.range (ℓ + 1))
      (f := fun j => 2 ^ j * (2 ^ j * (Kc (k - j)).toReal))
      (fun j _ => mul_nonneg (by positivity) (mul_nonneg (by positivity) ENNReal.toReal_nonneg))
      (Finset.mem_range.2 (by omega))
  have he : (2 : ℝ) ^ j * (2 ^ j * ((Kc (k - j)).toReal * J.toReal))
      = (2 ^ j * (2 ^ j * (Kc (k - j)).toReal)) * J.toReal := by ring
  rw [he]
  exact mul_le_mul_of_nonneg_right (by linarith) ENNReal.toReal_nonneg

end ImplicitAtlas.Full.EL.Impl.SobolevChartEmbedding.SmoothEstimate
end
