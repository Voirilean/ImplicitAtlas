import ImplicitAtlas.Impl.Full.EL.CylindricalFredholm.KernelRange.Extend
import ImplicitAtlas.Impl.Full.EL.CylindricalFredholm.Bounded.End
import ImplicitAtlas.Impl.Full.EL.CylindricalFredholm.Bounded.Basic

/-!
# The estimate on one end of the variable coefficient operator

Far out on an end the coefficients are close to those of the translation invariant limit, so the
higher order estimate for the limit operator, applied to the cut off remainder, controls the jet of
the remainder there by the jet of the image, the constant at infinity and the jet on a compact
window.
-/

noncomputable section
namespace ImplicitAtlas.Impl.Full.EL.CylindricalFredholm.KernelRange
open ImplicitAtlas.Full.EL MeasureTheory Filter Set Matrix
open ImplicitAtlas.Impl.Full.EL.CylindricalFredholm.Realization.Op
open ImplicitAtlas.Impl.Full.EL.CylindricalFredholm.Bounded
  (endJet_word endJet_memLp weakEquation_unique)
open ImplicitAtlas.Impl.Full.XP.TerminalAnalysis.RecoveredFredholm.Elliptic.Normalization
  (extWd_congr extWd_unique extMem_idx)
open ImplicitAtlas.Full.EL.Impl.SobolevChartCalculus (weakMultiplier)
open scoped ENNReal Topology ContDiff

variable {ι : Type} [Fintype ι] [DecidableEq ι]

local notation "μs" => Measure.restrict (volume : Measure PlaneCoord) strip01

/-! ### `L²` norms of restrictions -/

theorem l2_indicator {A : Set PlaneCoord} (hA : MeasurableSet A) (g : PlaneCoord → ℝ) :
    l2 (A.indicator g) = (eLpNorm g 2 (volume.restrict (A ∩ strip01))).toReal := by
  unfold l2
  rw [eLpNorm_indicator_eq_eLpNorm_restrict hA, Measure.restrict_restrict hA]

theorem memℒp_indicator {A B : Set PlaneCoord} (hA : MeasurableSet A) {g : PlaneCoord → ℝ}
    (hg : Memℒp g 2 (volume.restrict B)) (hAB : A ∩ strip01 ⊆ B) :
    Memℒp (A.indicator g) 2 μs := by
  rw [memℒp_indicator_iff_restrict hA, Measure.restrict_restrict hA]
  exact hg.mono_measure (Measure.restrict_mono hAB le_rfl)

theorem l2_indicator_mono {A B : Set PlaneCoord} (hAB : A ⊆ B) {g : PlaneCoord → ℝ}
    (hg : Memℒp (B.indicator g) 2 μs) (hA : MeasurableSet A) : l2 (A.indicator g) ≤
      l2 (B.indicator g) := by
  have e : A.indicator g = A.indicator (B.indicator g) := by
    rw [indicator_indicator, inter_eq_left.2 hAB]
  rw [e]
  unfold l2
  exact ENNReal.toReal_mono hg.2.ne (eLpNorm_indicator_le _)

/-- The norm on an increasing or decreasing family of sets converges. -/
theorem l2_tendsto_indicator {A : ℕ → Set PlaneCoord} {B : Set PlaneCoord}
    (hA : ∀ n, MeasurableSet (A n)) (hB : MeasurableSet B) {g : PlaneCoord → ℝ}
    {C : Set PlaneCoord} (hg : Memℒp (C.indicator g) 2 μs) (hAC : ∀ n, A n ⊆ C) (hBC : B ⊆ C)
    (h : ∀ y, ∀ᶠ n in atTop, (y ∈ A n ↔ y ∈ B)) :
    Tendsto (fun n => l2 ((A n).indicator g)) atTop (𝓝 (l2 (B.indicator g))) := by
  have key : ∀ D : Set PlaneCoord, MeasurableSet D → D ⊆ C →
      Memℒp (D.indicator g) 2 μs := by
    intro D hD hDC
    have e : D.indicator g = D.indicator (C.indicator g) := by
      rw [indicator_indicator, inter_eq_left.2 hDC]
    rw [e]
    exact hg.indicator hD
  have form : ∀ D : Set PlaneCoord, MeasurableSet D → D ⊆ C →
      l2 (D.indicator g) = Real.sqrt (∫ y in strip01, (D.indicator g y) ^ 2) := by
    intro D hD hDC
    rw [← Real.sqrt_sq (l2_nonneg _), ← l2_sq (key D hD hDC)]
    congr 1
    exact integral_congr_ae (Eventually.of_forall fun y => by
      simp only [Real.norm_eq_abs, sq_abs])
  rw [form B hB hBC]
  simp only [fun n => form (A n) (hA n) (hAC n)]
  refine (Real.continuous_sqrt.tendsto _).comp ?_
  refine tendsto_integral_of_dominated_convergence (fun y => (C.indicator g y) ^ 2)
    (fun n => ((key (A n) (hA n) (hAC n)).1.pow 2)) hg.integrable_sq (fun n => ?_) ?_
  · refine Eventually.of_forall fun y => ?_
    show ‖((A n).indicator g y) ^ 2‖ ≤ (C.indicator g y) ^ 2
    rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
    by_cases hy : y ∈ A n
    · rw [indicator_of_mem hy, indicator_of_mem (hAC n hy)]
    · rw [indicator_of_not_mem hy]
      simpa using sq_nonneg _
  · refine Eventually.of_forall fun y => tendsto_const_nhds.congr' ?_
    filter_upwards [h y] with n hn
    have : (A n).indicator g y = B.indicator g y := by
      by_cases hy : y ∈ B
      · rw [indicator_of_mem hy, indicator_of_mem (hn.2 hy)]
      · rw [indicator_of_not_mem hy, indicator_of_not_mem (fun c => hy (hn.1 c))]
    rw [this]

/-! ### Small tools -/

theorem eval_le {U : Set PlaneCoord} (hU : IsOpen U) {α : PlaneCoord → ℝ}
    (hα : SmoothOnAll U α) {n : ℕ} {ab : ℕ × ℕ} (hab : ab.1 + ab.2 ≤ n) {x : PlaneCoord}
    (hx : x ∈ U) {B : ℝ} (hB : 0 ≤ B) {G : ℕ × ℕ → PlaneCoord → ℝ}
    (h : (∃ cd ∈ chartMultiIndices n, G cd x ≠ 0) → ∀ m ≤ n, ‖iteratedFDeriv ℝ m α x‖ ≤ B) :
    |evalTerms (termsXY α ab.2 ab.1) G x| ≤
      2 ^ n * B * ∑ cd ∈ chartMultiIndices n, |G cd x| := by
  by_cases hg : ∃ cd ∈ chartMultiIndices n, G cd x ≠ 0
  · exact terms_bound hU hα hab hx hB (h hg) G
  · have z : ∑ cd ∈ chartMultiIndices n, |G cd x| = 0 := by
      refine Finset.sum_eq_zero fun cd hcd => ?_
      have : G cd x = 0 := by
        by_contra c
        exact hg ⟨cd, hcd, c⟩
      rw [this, abs_zero]
    have := terms_bound hU hα hab hx
      (B := ∑ m ∈ Finset.range (n + 1), ‖iteratedFDeriv ℝ m α x‖)
      (Finset.sum_nonneg fun _ _ => norm_nonneg _)
      (fun m hm => Finset.single_le_sum (f := fun m => ‖iteratedFDeriv ℝ m α x‖)
        (fun _ _ => norm_nonneg _) (Finset.mem_range.2 (by omega))) G
    rw [z, mul_zero] at this ⊢
    exact this

theorem eval_zero_open {O : Set PlaneCoord} (hO : IsOpen O) {α : PlaneCoord → ℝ}
    (h : EqOn α (fun _ => 0) O) {y : PlaneCoord} (hy : y ∈ O) (ab : ℕ × ℕ)
    (G : ℕ × ℕ → PlaneCoord → ℝ) : evalTerms (termsXY α ab.2 ab.1) G y = 0 := by
  have hs : SmoothOnAll O α := fun m => (contDiffOn_const (c := (0:ℝ))).congr h
  have z : ∀ m ≤ ab.1 + ab.2, ‖iteratedFDeriv ℝ m α y‖ ≤ 0 := fun m _ => by
    rw [deriv_eq_of_eqOn hO h hy m, iteratedFDeriv_zero_fun]
    simp
  have := terms_bound hO hs (le_refl (ab.1 + ab.2)) hy le_rfl z G
  rw [mul_zero, zero_mul] at this
  exact abs_eq_zero.1 (le_antisymm this (abs_nonneg _))

/-- The derivatives of a smooth periodic function of the angle are bounded. -/
theorem angle_bound {a : ℝ → ℝ} (ha : ContDiff ℝ ∞ a) (hp : Function.Periodic a 1) (n : ℕ) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ m ≤ n, ∀ x : PlaneCoord,
      ‖iteratedFDeriv ℝ m (fun y : PlaneCoord => a (y 0)) x‖ ≤ K := by
  obtain ⟨K, hK, hb⟩ := (derBdd_angle ha hp n).uniform (fun _ => zero_le_one)
  exact ⟨K, hK, fun m hm x => (hb m hm x (mem_univ _)).trans (mul_one K).le⟩

theorem mul_bound {U : Set PlaneCoord} (hU : IsOpen U) {a b : PlaneCoord → ℝ}
    (ha : SmoothOnAll U a) (hb : SmoothOnAll U b) {n : ℕ} {A B : ℝ} (hA : 0 ≤ A) {x : PlaneCoord}
    (hx : x ∈ U) (h1 : ∀ m ≤ n, ‖iteratedFDeriv ℝ m a x‖ ≤ A)
    (h2 : ∀ m ≤ n, ‖iteratedFDeriv ℝ m b x‖ ≤ B) {m : ℕ} (hm : m ≤ n) :
    ‖iteratedFDeriv ℝ m (fun y => a y * b y) x‖ ≤ 2 ^ n * (A * B) := by
  have e : ∀ (f : PlaneCoord → ℝ) (j : ℕ),
      iteratedFDerivWithin ℝ j f U x = iteratedFDeriv ℝ j f x := fun f j =>
    iteratedFDerivWithin_of_isOpen j hU hx
  have B0 : 0 ≤ B := (norm_nonneg _).trans (h2 0 (Nat.zero_le _))
  rw [← e]
  refine (norm_iteratedFDerivWithin_mul_le (N := (m : WithTop ℕ∞)) (ha m) (hb m)
    hU.uniqueDiffOn hx le_rfl).trans ?_
  have : ∑ i ∈ Finset.range (m + 1), (m.choose i : ℝ) * (A * B) ≤ 2 ^ n * (A * B) := by
    rw [← Finset.sum_mul]
    refine mul_le_mul_of_nonneg_right ?_ (mul_nonneg hA B0)
    have c : ∑ i ∈ Finset.range (m + 1), (m.choose i : ℝ) = 2 ^ m := by
      exact_mod_cast Nat.sum_range_choose m
    rw [c]
    exact pow_le_pow_right₀ one_le_two hm
  refine le_trans (Finset.sum_le_sum fun i hi => ?_) this
  rw [Finset.mem_range] at hi
  rw [e, e, mul_assoc]
  exact mul_le_mul_of_nonneg_left
    (mul_le_mul (h1 i (by omega)) (h2 (m - i) (by omega)) (norm_nonneg _) hA) (Nat.cast_nonneg _)

theorem jet_sub {U : Set PlaneCoord} (hU : IsOpen U) {n : ℕ} {f g : PlaneCoord → ℝ}
    {F G : ℕ × ℕ → PlaneCoord → ℝ} (hf : IsWordJet U n f F) (hg : IsWordJet U n g G) :
    IsWordJet U n (fun x => f x - g x) (fun ab x => F ab x - G ab x) := by
  have h := hf.add hU (hg.smul hU (-1))
  have e : (fun ab x => F ab x + -1 * G ab x) = fun ab x => F ab x - G ab x := by
    funext ab x
    ring
  rw [e] at h
  exact h.congr_fun (Eventually.of_forall fun x => by ring)

theorem jet_restrict_set {U W : Set PlaneCoord} (hU : IsOpen U) (hW : IsOpen W) (hWU : W ⊆ U)
    {n : ℕ} {f : PlaneCoord → ℝ} {F : ℕ × ℕ → PlaneCoord → ℝ} (h : IsWordJet U n f F) :
    IsWordJet W n f F := fun ab hab => word_restrict hU hW hWU _ _ _ (h ab hab)

theorem evalTerms_zero_one (α : PlaneCoord → ℝ) (G : ℕ × ℕ → PlaneCoord → ℝ) (y : PlaneCoord) :
    evalTerms (termsXY α 0 0) G y = α y * G (0, 0) y ∧
    evalTerms (termsXY α 0 1) G y =
      α y * G (1, 0) y + fderiv ℝ α y (planeDir 0) * G (0, 0) y ∧
    evalTerms (termsXY α 1 0) G y =
      α y * G (0, 1) y + fderiv ℝ α y (planeDir 1) * G (0, 0) y := by
  refine ⟨?_, ?_, ?_⟩ <;>
    simp [termsXY, termsY, stepTerms, evalTerms, mul_comm]

theorem chi_angle (σ N T T' : ℝ) (y : PlaneCoord) :
    fderiv ℝ (chi σ N T T') y (planeDir 0) = 0 := by
  have hd : DifferentiableAt ℝ (chi σ N T T') y :=
    (chi_contDiff σ N T T').differentiable (by simp) y
  have e : (fun t : ℝ => chi σ N T T' (y + t • planeDir 0)) = fun _ => chi σ N T T' y := by
    funext t
    have : (y + t • planeDir 0 : PlaneCoord) 1 = y 1 := by
      simp [planeDir, EuclideanSpace.single_apply]
    simp only [chi, this]
  have h1 : HasDerivAt (fun t : ℝ => chi σ N T T' (y + t • planeDir 0))
      (fderiv ℝ (chi σ N T T') y (planeDir 0)) 0 := by
    have hl : HasDerivAt (fun t : ℝ => y + t • planeDir 0) (planeDir 0) 0 := by
      simpa using ((hasDerivAt_id (0:ℝ)).smul_const (planeDir 0)).const_add y
    have hf : HasFDerivAt (chi σ N T T') (fderiv ℝ (chi σ N T T') y)
        (y + (0:ℝ) • planeDir 0) := by
      simpa using hd.hasFDerivAt
    exact hf.comp_hasDerivAt 0 hl
  rw [e] at h1
  exact h1.unique (hasDerivAt_const _ _)

/-! ### The estimate -/

set_option maxHeartbeats 1600000 in
theorem end_estimate {D : CylindricalEllipticData ι} {k : ℕ} {δb δm : ℝ}
    (hD : D.Admissible k δb δm) (e : D.E) :
    ∃ T C : ℝ, 0 < T ∧ 0 ≤ C ∧ ∀ c : ι → ℝ, ((D.endData e).spectral.isMain → c = 0) →
      ∀ ρ η : PlaneCoord → ι → ℝ, IsEndSobolevVec (D.endData e).region k ρ →
      (D.endData e).op.WeakEquation (D.endData e).region.strip
        (fun y => c + Real.exp (-(D.endWeight δb δm e) * (D.endData e).region.distance y) • ρ y)
        η →
      ∀ G : ι → ℕ × ℕ → PlaneCoord → ℝ,
        (∀ i, HasEndWeakJet (D.endData e).region k (fun y => ρ y i) (G i)) →
      ∀ E : ι → ℕ × ℕ → PlaneCoord → ℝ,
        (∀ i, HasEndWeakJet (D.endData e).region (k - 1)
          (fun y => (Real.exp (D.endWeight δb δm e * (D.endData e).region.distance y) • η y) i)
          (E i)) →
      (∑ i, ∑ ab ∈ chartMultiIndices k, l2 (Set.indicator
          {y | T + 1 < sg (D.endData e).direction * (y 1 - (D.endData e).start)} (G i ab))) ≤
        C * ((∑ i, ∑ ab ∈ chartMultiIndices (k - 1),
              l2 (Set.indicator (D.endData e).region.strip (E i ab))) + (∑ i, |c i|) +
          ∑ i, ∑ ab ∈ chartMultiIndices (k - 1),
            l2 (Set.indicator {y | T ≤ sg (D.endData e).direction * (y 1 - (D.endData e).start) ∧
              sg (D.endData e).direction * (y 1 - (D.endData e).start) ≤ T + 1} (G i ab))) := by
  have hen := hD.ends e
  have hk6 : 6 ≤ k := hD.order
  obtain ⟨n, rfl⟩ : ∃ n, k = n + 1 := ⟨k - 1, by omega⟩
  simp only [Nat.add_sub_cancel]
  set en := D.endData e with hen_def
  set δ := D.endWeight δb δm e with hδ_def
  set N := en.start with hN
  set σ := sg en.direction with hσ_def
  have hσ : σ = 1 ∨ σ = -1 := sg_cases _
  set κ := σ * δ with hκ
  set L := en.limit with hL
  set S : Set PlaneCoord := {y | 0 < σ * (y 1 - N)} with hSdef
  have hStr : en.region.strip = S := end_strip en.direction N
  have hdist : ∀ y, en.region.distance y = σ * (y 1 - N) := end_distance en.direction N
  have hSo : IsOpen S := isOpen_lt continuous_const (continuous_dist σ N)
  have hSm : MeasurableSet S := hSo.measurableSet
  have hext : S ⊆ en.extStrip := by
    intro y hy
    show y ∈ (en.direction.region (en.direction.extend N)).strip
    rw [end_extStrip]
    have : 0 < σ * (y 1 - N) := hy
    show -1 < σ * (y 1 - N)
    linarith
  have hperS : S ∩ strip01 ⊆ en.region.period := fun y hy =>
    end_period en.direction N y hy.2 hy.1
  have hinv : ∀ y : PlaneCoord, y + planeDir 0 ∈ S ↔ y ∈ S := by
    intro y
    have : (y + planeDir 0 : PlaneCoord) 1 = y 1 := by
      simp [planeDir, EuclideanSpace.single_apply]
    show 0 < σ * ((y + planeDir 0) 1 - N) ↔ 0 < σ * (y 1 - N)
    rw [this]
  -- the limit operator
  obtain ⟨h₁, h₀, -⟩ := end_circle D (n + 1) δb δm hD e σ hσ
  obtain ⟨K, hK0, hK⟩ := end_smooth D (n + 1) δb δm hD e σ hσ
  obtain ⟨Cj, hCj0, hCj⟩ := jet_cylinder L κ h₁ h₀ hK0 hK n
  obtain ⟨Cb, hCb0, hCb⟩ := end_bound hD e
  obtain ⟨Kχ, hKχ0, hKχ⟩ := chi_bound (n + 1)
  -- the coefficients
  have cA : ∀ (d : Fin 2) i j, SmoothOnAll S (fun y => en.op.A y d i j) := fun d i j m =>
    (hen.elliptic.1 d i j m).mono hext
  have cB : ∀ i j, SmoothOnAll S (fun y => en.op.B y i j) := fun i j m =>
    (hen.elliptic.2.1 i j m).mono hext
  have sa₁ : ∀ i j, ContDiff ℝ ∞ fun t => L.a₁ t i j := L.smooth_a₁.2
  have sa₀ : ∀ i j, ContDiff ℝ ∞ fun t => L.a₀ t i j := L.smooth_a₀.2
  have sb : ∀ i j, ContDiff ℝ ∞ fun t => L.b t i j := L.smooth_b.2
  -- the inverse of the limit leading coefficient
  have sinv : ∀ i j, ContDiff ℝ ∞ fun t => (L.a₁ t)⁻¹ i j := fun i j =>
    contDiffOn_univ.1 (contDiffOn_inv (fun a b => (sa₁ a b).contDiffOn) (fun t _ => h₁ t) i j)
  have pinv : ∀ i j, Function.Periodic (fun t => (L.a₁ t)⁻¹ i j) 1 := fun i j t => by
    simp only [L.smooth_a₁.1 t]
  have binv : ∃ B1 : ℝ, 0 ≤ B1 ∧ ∀ i j, ∀ m ≤ n, ∀ x : PlaneCoord,
      ‖iteratedFDeriv ℝ m (fun y : PlaneCoord => (L.a₁ (y 0))⁻¹ i j) x‖ ≤ B1 := by
    have h := fun p : ι × ι => angle_bound (sinv p.1 p.2) (pinv p.1 p.2) n
    choose B hB0 hB using h
    refine ⟨∑ p, B p, Finset.sum_nonneg fun _ _ => hB0 _, fun i j m hm x => ?_⟩
    exact (hB (i, j) m hm x).trans
      (Finset.single_le_sum (f := B) (fun _ _ => hB0 _) (Finset.mem_univ (i, j)))
  obtain ⟨B1, hB10, hB1⟩ := binv
  -- the leading coefficient in the normal direction is bounded
  have bA : ∃ B2 : ℝ, 0 ≤ B2 ∧ ∀ i j, ∀ m ≤ n, ∀ x ∈ S,
      ‖iteratedFDeriv ℝ m (fun y => en.op.A y 1 i j) x‖ ≤ B2 := by
    have h : ∀ p : ι × ι, ∃ B : ℝ, 0 ≤ B ∧ ∀ m ≤ n + 1, ∀ x ∈ S,
        ‖iteratedFDeriv ℝ m (fun y => en.op.A y 1 p.1 p.2) x‖ ≤ B := by
      intro p
      have hb : DerBdd S (fun _ => 1) (n + 1) (fun y => en.op.A y 1 p.1 p.2) := by
        refine derBdd_of_converges (ℓ := fun t => L.a₁ t p.1 p.2) hσ (sa₁ _ _)
          (fun t => by simp only [L.smooth_a₁.1 t]) (fun m => ?_) (fun y hy => ?_)
          (fun m hm ε hε => ?_)
        · refine (hen.elliptic.1 1 p.1 p.2 m).mono fun y hy => ?_
          show y ∈ (en.direction.region (en.direction.extend N)).strip
          rw [end_extStrip]
          exact hy
        · exact congrFun (congrFun (hen.periodic_A y (hStr ▸ hy) 1) p.1) p.2
        · obtain ⟨R, hR⟩ := hen.converges_a₁ p.1 p.2 m hm ε hε
          exact ⟨R, fun y hy hRy => hR y (hStr ▸ hy) (by rw [hdist]; exact hRy)⟩
      obtain ⟨B, hB0, hB⟩ := hb.uniform (fun _ => zero_le_one)
      exact ⟨B, hB0, fun m hm x hx => (hB m hm x hx).trans (mul_one B).le⟩
    choose B hB0 hB using h
    refine ⟨∑ p, B p, Finset.sum_nonneg fun _ _ => hB0 _, fun i j m hm x hx => ?_⟩
    exact (hB (i, j) m (by omega) x hx).trans
      (Finset.single_le_sum (f := B) (fun _ _ => hB0 _) (Finset.mem_univ (i, j)))
  obtain ⟨B2, hB20, hB2⟩ := bA
  -- the differences with the limit
  set α1 : ι → ι → PlaneCoord → ℝ := fun i j y => L.a₁ (y 0) i j - en.op.A y 1 i j with hα1
  set α0 : ι → ι → PlaneCoord → ℝ := fun i j y => L.a₀ (y 0) i j - en.op.A y 0 i j with hα0
  set β : ι → ι → PlaneCoord → ℝ := fun i j y => L.b (y 0) i j - en.op.B y i j with hβ
  have s1 : ∀ i j, SmoothOnAll S (α1 i j) := fun i j m =>
    (smoothOnAll_angle (sa₁ i j) m).mono (subset_univ _) |>.sub (cA 1 i j m)
  have s0 : ∀ i j, SmoothOnAll S (α0 i j) := fun i j m =>
    (smoothOnAll_angle (sa₀ i j) m).mono (subset_univ _) |>.sub (cA 0 i j m)
  have sβ : ∀ i j, SmoothOnAll S (β i j) := fun i j m =>
    (smoothOnAll_angle (sb i j) m).mono (subset_univ _) |>.sub (cB i j m)
  have sκ : ∀ i j, SmoothOnAll S (fun y => -κ * α1 i j y) := fun i j m =>
    contDiffOn_const.mul (s1 i j m)
  set I : ℝ := (Fintype.card ι : ℝ) with hI
  set M : ℝ := ((chartMultiIndices n).card : ℝ) with hM
  have I0 : 0 ≤ I := Nat.cast_nonneg _
  have Mn : 0 ≤ M := Nat.cast_nonneg _
  set c1 : ℝ := I * M * 2 ^ n * B1 with hc1
  have c10 : 0 ≤ c1 := mul_nonneg (mul_nonneg (mul_nonneg I0 Mn) (pow_nonneg zero_le_two _)) hB10
  set Q : ℝ := Cj * c1 * M * I * 2 ^ n * M * (3 + |κ|) with hQ
  have Q0 : 0 ≤ Q := by
    have : (0:ℝ) ≤ 3 + |κ| := by positivity
    exact mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg hCj0 c10) Mn) I0)
      (pow_nonneg zero_le_two _)) Mn) this
  set ε : ℝ := 1 / (2 * (Q + 1)) with hε
  have ε0 : 0 < ε := by positivity
  have Qε : Q * ε ≤ 1 / 2 := by
    rw [hε, mul_one_div, div_le_iff₀ (by positivity)]
    linarith
  -- choice of the start of the far region
  have far : ∃ T : ℝ, 0 < T ∧ ∀ i j, ∀ m ≤ n, ∀ x ∈ S, T ≤ σ * (x 1 - N) →
      ‖iteratedFDeriv ℝ m (α1 i j) x‖ ≤ ε ∧ ‖iteratedFDeriv ℝ m (α0 i j) x‖ ≤ ε ∧
      ‖iteratedFDeriv ℝ m (β i j) x‖ ≤ ε := by
    have neg : ∀ (a b : PlaneCoord → ℝ) (m : ℕ) (x : PlaneCoord),
        ‖iteratedFDeriv ℝ m (fun y => a y - b y) x‖ =
          ‖iteratedFDeriv ℝ m (fun y => b y - a y) x‖ := by
      intro a b m x
      have e : (fun y => a y - b y) = -(fun y => b y - a y) := by
        funext y
        simp
      rw [e, iteratedFDeriv_neg_apply, norm_neg]
    have h : ∀ p : ι × ι × Fin (n + 1), ∃ R : ℝ, ∀ x ∈ S, R ≤ σ * (x 1 - N) →
        ‖iteratedFDeriv ℝ p.2.2 (α1 p.1 p.2.1) x‖ ≤ ε ∧
        ‖iteratedFDeriv ℝ p.2.2 (α0 p.1 p.2.1) x‖ ≤ ε ∧
        ‖iteratedFDeriv ℝ p.2.2 (β p.1 p.2.1) x‖ ≤ ε := by
      intro p
      have hm : (p.2.2 : ℕ) ≤ n + 1 := by omega
      obtain ⟨R1, h1⟩ := hen.converges_a₁ p.1 p.2.1 p.2.2 hm ε ε0
      obtain ⟨R0, h0⟩ := hen.converges_a₀ p.1 p.2.1 p.2.2 hm ε ε0
      obtain ⟨Rb, hb⟩ := hen.converges_b p.1 p.2.1 p.2.2 hm ε ε0
      refine ⟨|R1| + |R0| + |Rb|, fun x hx hR => ?_⟩
      have hx' : x ∈ en.region.strip := hStr ▸ hx
      have hd := hdist x
      have a1 := abs_nonneg R1
      have a0 := abs_nonneg R0
      have ab := abs_nonneg Rb
      refine ⟨?_, ?_, ?_⟩
      · rw [hα1, neg]
        exact h1 x hx' (by rw [hd]; linarith [le_abs_self R1])
      · rw [hα0, neg]
        exact h0 x hx' (by rw [hd]; linarith [le_abs_self R0])
      · rw [hβ, neg]
        exact hb x hx' (by rw [hd]; linarith [le_abs_self Rb])
    choose R hR using h
    refine ⟨1 + ∑ p, |R p|, by positivity, fun i j m hm x hx hT => ?_⟩
    refine hR (i, j, ⟨m, by omega⟩) x hx ?_
    have := Finset.single_le_sum (f := fun p => |R p|) (fun _ _ => abs_nonneg _)
      (Finset.mem_univ (i, j, (⟨m, by omega⟩ : Fin (n + 1))))
    linarith [le_abs_self (R (i, j, ⟨m, by omega⟩))]
  obtain ⟨T, T0, hT⟩ := far
  set c2 : ℝ := 2 ^ n * (2 ^ n * (B2 * Kχ)) with hc2
  have c20 : 0 ≤ c2 := by positivity
  set c0 : ℝ := 2 ^ n * Kχ with hc0
  have c00 : 0 ≤ c0 := by positivity
  set X : ℝ := 2 * (Cj * c1 * M) * (c0 + c0 * (I * M * Cb) + I * c2) with hX
  have X0 : 0 ≤ X := by
    have : 0 ≤ c0 + c0 * (I * M * Cb) + I * c2 := by
      have := mul_nonneg c00 (mul_nonneg (mul_nonneg I0 Mn) hCb0)
      have := mul_nonneg I0 c20
      linarith
    exact mul_nonneg (mul_nonneg zero_le_two (mul_nonneg (mul_nonneg hCj0 c10) Mn)) this
  refine ⟨T, X, T0, X0, fun c hc ρ η hρ heq G hG E hE => ?_⟩
  -- jets of the data
  rw [hStr] at heq
  simp only [hStr, hdist] at heq hE ⊢
  have jG : ∀ i, IsWordJet S (n + 1) (fun y => ρ y i) (G i) := fun i =>
    hStr ▸ endJet_word (hG i)
  have jE : ∀ i, IsWordJet S n (fun y => (Real.exp (δ * (σ * (y 1 - N))) • η y) i) (E i) :=
    fun i => hStr ▸ endJet_word (hE i)
  have LG : ∀ i, ∀ ab ∈ chartMultiIndices (n + 1), Memℒp (S.indicator (G i ab)) 2 μs :=
    fun i ab hab => memℒp_indicator hSm (endJet_memLp (by omega) (hG i) hab) hperS
  have LE : ∀ i, ∀ ab ∈ chartMultiIndices n, Memℒp (S.indicator (E i ab)) 2 μs :=
    fun i ab hab => memℒp_indicator hSm (endJet_memLp (by omega) (hE i) hab) hperS
  -- the constant at infinity
  have zero0 : ∀ m, IsEndSobolevVec en.region m (fun (_ : PlaneCoord) (_ : ι) => (0:ℝ)) := by
    intro m i
    refine ⟨Eventually.of_forall fun _ => rfl, fun _ _ => 0, fun ab hab => ⟨?_, ?_⟩⟩
    · exact IsWordJet.zero _ m ab hab
    · simp
  have znorm : endSobolevNormVec en.region (n + 1)
      (fun (_ : PlaneCoord) (_ : ι) => (0:ℝ)) = 0 := by
    refine Finset.sum_eq_zero fun i _ => ?_
    have hz : HasEndWeakJet (en.direction.region N) (n + 1) (fun _ => (0:ℝ)) (fun _ _ => 0) :=
      fun ab hab => ⟨IsWordJet.zero _ _ ab hab, by simp⟩
    refine (endNorm_eq hz).trans ?_
    simp [endJetNormPow]
  obtain ⟨η2, ⟨du2, hdu2, hη2⟩, -, sob2, bnd2⟩ := hCb c hc (fun _ _ => 0) (zero0 _)
  simp only [← hen_def, ← hδ_def, hStr, hdist] at hdu2 hη2 sob2 bnd2
  have d2 : ∀ (d : Fin 2) i, (fun y => du2 d y i) =ᵐ[volume.restrict S] fun _ => 0 := by
    intro d i
    have h := hdu2 d i
    have ec : (fun y : PlaneCoord =>
        (c + Real.exp (-δ * (σ * (y 1 - N))) • (fun (_ : ι) => (0:ℝ))) i) =
        fun _ => c i := by
      funext y
      simp
    rw [ec] at h
    exact extWd_unique hSo h (weakConst S (planeDir d) (c i))
  have e2 : ∀ i, (fun y => η2 y i) =ᵐ[volume.restrict S] fun y => ∑ j, en.op.B y i j * c j := by
    intro i
    filter_upwards [ae_all_iff.2 fun d => ae_all_iff.2 fun j => d2 d j] with y hy
    have z : ∀ d, (fun j => du2 d y j) = 0 := fun d => funext fun j => hy d j
    have zu : (c + Real.exp (-δ * (σ * (y 1 - N))) • (fun (_ : ι) => (0:ℝ))) = c := by
      funext j
      simp
    rw [hη2 y, zu]
    simp only [ChartFirstOrder.onJet, z, mulVec_zero, Finset.sum_const_zero, zero_add]
    rfl
  -- its jet
  have hHc : ∀ i, ∃ Hc : ℕ × ℕ → PlaneCoord → ℝ, HasEndWeakJet en.region n
      (fun y => (Real.exp (δ * (σ * (y 1 - N))) • η2 y) i) Hc := by
    intro i
    have := (sob2 i).2
    simpa only [Nat.add_sub_cancel] using this
  choose Hc hHc using hHc
  have jHc : ∀ i, IsWordJet S n (fun y => (Real.exp (δ * (σ * (y 1 - N))) • η2 y) i) (Hc i) :=
    fun i => hStr ▸ endJet_word (hHc i)
  have LHc : ∀ i, ∀ ab ∈ chartMultiIndices n, Memℒp (S.indicator (Hc i ab)) 2 μs :=
    fun i ab hab => memℒp_indicator hSm (endJet_memLp (by omega) (hHc i) hab) hperS
  have nHc : ∀ i, ∀ ab ∈ chartMultiIndices n, l2 (S.indicator (Hc i ab)) ≤ Cb * ∑ j, |c j| := by
    intro i ab hab
    have h1 := (endNorm_jet (hHc i) fun ab' hab' =>
      (endJet_memLp (by omega) (hHc i) hab').1).1 ab hab
    have h2 : endSobolevNorm en.region n
        (fun y => (Real.exp (δ * (σ * (y 1 - N))) • η2 y) i) ≤ Cb * ∑ j, |c j| := by
      rw [Nat.add_sub_cancel] at bnd2
      rw [znorm, add_zero] at bnd2
      refine le_trans ?_ bnd2
      exact Finset.single_le_sum (f := fun i => endSobolevNorm en.region n
        (fun y => (Real.exp (δ * (σ * (y 1 - N))) • η2 y) i))
        (fun _ _ => ENNReal.toReal_nonneg) (Finset.mem_univ i)
    refine le_trans ?_ (h1.trans h2)
    rw [l2_indicator hSm]
    exact ENNReal.toReal_mono (endJet_memLp (by omega) (hHc i) hab).2.ne
      (eLpNorm_mono_measure _ (Measure.restrict_mono hperS le_rfl))
  -- strong form of the equation
  obtain ⟨η1, ⟨du, hdu, hη1⟩, weq1, -, -⟩ := hCb c hc ρ hρ
  simp only [← hen_def, ← hδ_def, hStr, hdist] at hdu hη1 weq1
  have eη : η =ᵐ[volume.restrict S] η1 := weakEquation_unique en.op hSo heq weq1
  set w : PlaneCoord → ℝ := fun y => Real.exp (-δ * (σ * (y 1 - N))) with hw
  have ws : SmoothOnAll S w := fun m =>
    (contDiff_infty.1 (Real.contDiff_exp.comp (contDiff_const.mul (contDiff_dist σ N))) m
      ).contDiffOn
  have wd : ∀ (y v : PlaneCoord), fderiv ℝ w y v = w y * (-δ * (σ * v 1)) := by
    intro y v
    have h1 : HasFDerivAt (fun z : PlaneCoord => -δ * (σ * (z 1 - N)))
        ((-δ) • (σ • (EuclideanSpace.proj 1 : PlaneCoord →L[ℝ] ℝ))) y :=
      (((EuclideanSpace.proj 1 : PlaneCoord →L[ℝ] ℝ).hasFDerivAt.sub_const N).const_mul σ
        ).const_mul (-δ)
    rw [hw, h1.exp.fderiv]
    simp [mul_assoc]
  have dρ : ∀ (d : Fin 2) i (m : ℕ × ℕ), m ∈ chartMultiIndices (n + 1) →
      chartDirectionWord m = [planeDir d] →
      chartWeakDeriv S (planeDir d) (fun y => ρ y i) (G i m) := by
    intro d i m hm hwm
    have h := (jG i).step hSo (v := planeDir d) (m := (0, 0)) (m' := m)
      (extMem_idx.mpr (Nat.zero_le _)) hm (by rw [hwm]; rfl)
    exact extWd_congr h (jG i).ae_zero.symm EventuallyEq.rfl
  have duE : ∀ (d : Fin 2) i (m : ℕ × ℕ), m ∈ chartMultiIndices (n + 1) →
      chartDirectionWord m = [planeDir d] →
      (fun y => du d y i) =ᵐ[volume.restrict S]
        fun y => w y * G i m y + ρ y i * (w y * (-δ * (σ * planeDir d 1))) := by
    intro d i m hm hwm
    have h1 := weakMultiplier S hSo (planeDir d) w (fun y => ρ y i) (G i m) ws (dρ d i m hm hwm)
    have h2 := weakAdd hSo (weakConst S (planeDir d) (c i)) h1
    have h3 := extWd_unique hSo (hdu d i) (show chartWeakDeriv S (planeDir d)
      (fun y => (c + w y • ρ y) i) (fun y => 0 + (w y * G i m y + ρ y i * fderiv ℝ w y (planeDir d)))
      from h2)
    exact h3.trans (Eventually.of_forall fun y => by simp only [zero_add, wd])
  have m10 : ((1:ℕ), (0:ℕ)) ∈ chartMultiIndices (n + 1) := extMem_idx.mpr (by simp)
  have m01 : ((0:ℕ), (1:ℕ)) ∈ chartMultiIndices (n + 1) := extMem_idx.mpr (by simp)
  have du0 : ∀ i, (fun y => du 0 y i) =ᵐ[volume.restrict S] fun y => w y * G i (1, 0) y := by
    intro i
    refine (duE 0 i (1, 0) m10 rfl).trans (Eventually.of_forall fun y => ?_)
    have : (planeDir 0 : PlaneCoord) 1 = 0 := by simp [planeDir, EuclideanSpace.single_apply]
    simp only [this, mul_zero, add_zero]
  have du1 : ∀ i, (fun y => du 1 y i) =ᵐ[volume.restrict S]
      fun y => w y * (G i (0, 1) y - κ * ρ y i) := by
    intro i
    refine (duE 1 i (0, 1) m01 rfl).trans (Eventually.of_forall fun y => ?_)
    have : (planeDir 1 : PlaneCoord) 1 = 1 := by simp [planeDir, EuclideanSpace.single_apply]
    simp only [this, hκ]
    ring
  -- the equation for the remainder
  set h : ι → PlaneCoord → ℝ := fun i y => (Real.exp (δ * (σ * (y 1 - N))) • η y) i -
    (Real.exp (δ * (σ * (y 1 - N))) • η2 y) i with hh
  set J : ι → ℕ × ℕ → PlaneCoord → ℝ := fun i ab y => E i ab y - Hc i ab y with hJ
  have jJ : ∀ i, IsWordJet S n (h i) (J i) := fun i => jet_sub hSo (jE i) (jHc i)
  have eqn : ∀ᵐ y ∂(volume.restrict S), ∀ i, h i y =
      ∑ j, (en.op.A y 0 i j * G j (1, 0) y + en.op.A y 1 i j * G j (0, 1) y +
        (en.op.B y i j - κ * en.op.A y 1 i j) * ρ y j) := by
    filter_upwards [eη, ae_all_iff.2 du0, ae_all_iff.2 du1, ae_all_iff.2 e2] with y a b0 b1 d i
    have ww : Real.exp (δ * (σ * (y 1 - N))) * w y = 1 := by
      rw [hw, ← Real.exp_add]
      simp
    have z0 : (fun j => du 0 y j) = fun j => w y * G j (1, 0) y := funext b0
    have z1 : (fun j => du 1 y j) = fun j => w y * (G j (0, 1) y - κ * ρ y j) := funext b1
    have v1 : η y i = (∑ j, en.op.A y 0 i j * (w y * G j (1, 0) y)) +
        (∑ j, en.op.A y 1 i j * (w y * (G j (0, 1) y - κ * ρ y j))) +
        ∑ j, en.op.B y i j * (c j + w y * ρ y j) := by
      rw [a, hη1 y]
      simp only [ChartFirstOrder.onJet, Fin.sum_univ_two, z0, z1, Pi.add_apply]
      rfl
    have v2 : η2 y i = ∑ j, en.op.B y i j * c j := d i
    show Real.exp (δ * (σ * (y 1 - N))) * η y i - Real.exp (δ * (σ * (y 1 - N))) * η2 y i = _
    rw [v1, v2, ← mul_sub, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib,
      ← Finset.sum_sub_distrib, Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    linear_combination (en.op.A y 0 i j * G j (1, 0) y +
      en.op.A y 1 i j * (G j (0, 1) y - κ * ρ y j) + en.op.B y i j * ρ y j) * ww
  -- the main estimate for every upper cut off
  have main : ∀ T' : ℝ, T + 1 ≤ T' →
      (∑ i, ∑ ab ∈ chartMultiIndices (n + 1), l2 (Set.indicator
        {y | T + 1 < σ * (y 1 - N) ∧ σ * (y 1 - N) < T'} (G i ab))) ≤
      X * ((∑ i, ∑ ab ∈ chartMultiIndices n, l2 (S.indicator (E i ab))) + (∑ i, |c i|) +
        ∑ i, ∑ ab ∈ chartMultiIndices n, l2 (Set.indicator
          {y | T ≤ σ * (y 1 - N) ∧ σ * (y 1 - N) ≤ T + 1} (G i ab))) +
      X * ∑ i, ∑ ab ∈ chartMultiIndices n,
        l2 (Set.indicator {y | T' ≤ σ * (y 1 - N)} (G i ab)) := by
    intro T' hT'
    set χ := chi σ N T T' with hχ
    have χs : ∀ U, SmoothOnAll U χ := chi_smooth σ N T T'
    set f : ι → PlaneCoord → ℝ := fun i y => χ y * ρ y i with hf
    set F : ι → ℕ × ℕ → PlaneCoord → ℝ :=
      fun i ab => evalTerms (termsXY χ ab.2 ab.1) (G i) with hF
    have χb : ∀ m ≤ n + 1, ∀ x, ‖iteratedFDeriv ℝ m χ x‖ ≤ Kχ := fun m hm x =>
      hKχ σ N T T' (abs_sg _) m hm x
    have Fz : ∀ i, ∀ ab : ℕ × ℕ, ∀ y : PlaneCoord,
        σ * (y 1 - N) < T ∨ T' + 1 < σ * (y 1 - N) → F i ab y = 0 := by
      intro i ab y hy
      have z : ∀ m ≤ ab.1 + ab.2, ‖iteratedFDeriv ℝ m χ y‖ ≤ 0 := by
        intro m _
        rcases hy with hy | hy
        · rw [hχ, chi_deriv_low σ N hy, norm_zero]
        · rw [hχ, chi_deriv_high σ N hy, norm_zero]
      have := terms_bound isOpen_univ (χs univ) (le_refl (ab.1 + ab.2)) (mem_univ y) le_rfl z (G i)
      rw [mul_zero, zero_mul] at this
      exact abs_eq_zero.1 (le_antisymm this (abs_nonneg _))
    have jF : ∀ i, IsWordJet univ (n + 1) (f i) (F i) := fun i => by
      refine jet_extend σ N T0 ((jG i).mul hSo (χs S)) (fun y hy => ?_) (fun ab y hy => ?_)
      · show χ y * ρ y i = 0
        rw [hχ, chi_zero_low σ N (le_of_lt hy), zero_mul]
      · exact Fz i ab y (Or.inl hy)
    -- the sets used
    set W : Set PlaneCoord := {y | T ≤ σ * (y 1 - N) ∧ σ * (y 1 - N) ≤ T + 1} with hW
    set V : Set PlaneCoord := {y | T' ≤ σ * (y 1 - N)} with hV
    set O : Set PlaneCoord := {y | T + 1 < σ * (y 1 - N) ∧ σ * (y 1 - N) < T'} with hO
    have hWm : MeasurableSet W :=
      ((isClosed_le continuous_const (continuous_dist σ N)).inter
        (isClosed_le (continuous_dist σ N) continuous_const)).measurableSet
    have hVm : MeasurableSet V :=
      (isClosed_le continuous_const (continuous_dist σ N)).measurableSet
    have hOo : IsOpen O := (isOpen_lt continuous_const (continuous_dist σ N)).inter
      (isOpen_lt (continuous_dist σ N) continuous_const)
    have WS : W ⊆ S := fun y hy => lt_of_lt_of_le T0 hy.1
    have VS : V ⊆ S := fun y (hy : T' ≤ σ * (y 1 - N)) => show 0 < σ * (y 1 - N) by linarith
    have OS : O ⊆ S := fun y hy => show 0 < σ * (y 1 - N) by linarith [hy.1]
    have LW : ∀ i, ∀ ab ∈ chartMultiIndices (n + 1), Memℒp (W.indicator (G i ab)) 2 μs :=
      fun i ab hab => memℒp_indicator hWm (endJet_memLp (by omega) (hG i) hab)
        fun y hy => hperS ⟨WS hy.1, hy.2⟩
    have LV : ∀ i, ∀ ab ∈ chartMultiIndices (n + 1), Memℒp (V.indicator (G i ab)) 2 μs :=
      fun i ab hab => memℒp_indicator hVm (endJet_memLp (by omega) (hG i) hab)
        fun y hy => hperS ⟨VS hy.1, hy.2⟩
    have up : ∀ cd ∈ chartMultiIndices n, cd ∈ chartMultiIndices (n + 1) := fun cd h =>
      extMem_idx.mpr ((extMem_idx.mp h).trans (Nat.le_succ _))
    have low : ∀ y : PlaneCoord, y ∉ S → σ * (y 1 - N) < T := fun y hy =>
      lt_of_le_of_lt (not_lt.1 hy) T0
    -- the cut off jet
    have FL : ∀ i, ∀ ab : ℕ × ℕ, ab.1 + ab.2 ≤ n + 1 → Memℒp (F i ab) 2 μs := by
      intro i ab hab
      have m : AEStronglyMeasurable (F i ab) μs := by
        have := jet_meas isOpen_univ (by omega : 1 ≤ n + 1) (jF i) ab hab
        rw [Measure.restrict_univ] at this
        exact this.restrict
      refine (l2_evalTerms (S := chartMultiIndices (n + 1))
        (G := fun cd => S.indicator (G i cd)) (K := 2 ^ (n + 1) * Kχ) (by positivity) m
        (LG i) fun y => ?_).1
      by_cases hy : y ∈ S
      · simp only [indicator_of_mem hy]
        exact terms_bound isOpen_univ (χs univ) hab (mem_univ y) hKχ0 (fun m hm => χb m hm y) (G i)
      · rw [Fz i ab y (Or.inl (low y hy)), abs_zero]
        exact mul_nonneg (by positivity) (Finset.sum_nonneg fun _ _ => abs_nonneg _)
    set R : ℝ := |N| + T' + 2 with hR
    have R0 : 0 ≤ R := by
      have := abs_nonneg N
      linarith
    have per : ∀ i, (fun x => f i (x + planeDir 0)) =ᵐ[volume.restrict univ] f i := by
      intro i
      rw [Measure.restrict_univ]
      have h1 : ∀ᵐ y ∂(volume.restrict S), ρ (y + planeDir 0) i = ρ y i := hStr ▸ (hρ i).1
      filter_upwards [(ae_restrict_iff' hSm).1 h1] with y hy
      have c1' : χ (y + planeDir 0) = χ y := by
        have : (y + planeDir 0 : PlaneCoord) 1 = y 1 := by
          simp [planeDir, EuclideanSpace.single_apply]
        simp only [hχ, chi, this]
      show χ (y + planeDir 0) * ρ (y + planeDir 0) i = χ y * ρ y i
      rw [c1']
      by_cases hs : y ∈ S
      · rw [hy hs]
      · rw [show χ y = 0 from chi_zero_low σ N (le_of_lt (low y hs)), zero_mul, zero_mul]
    have cyl : ∀ i, ∀ ab : ℕ × ℕ, ab.1 + ab.2 ≤ n + 1 → Cyl2 R (F i ab) := by
      intro i ab hab
      refine ⟨?_, ?_, Eventually.of_forall fun y hy => Fz i ab y ?_, (FL i ab hab).integrable_sq⟩
      · have := jet_meas isOpen_univ (by omega : 1 ≤ n + 1) (jF i) ab hab
        rwa [Measure.restrict_univ] at this
      · have := (jF i).periodic isOpen_univ (planeDir 0) (fun x => by simp) (per i)
          (extMem_idx.mpr hab)
        rwa [Measure.restrict_univ] at this
      · have h1 : T' + 2 ≤ |σ * (y 1 - N)| := by
          rw [abs_mul, show |σ| = 1 from abs_sg _, one_mul]
          have := abs_sub_abs_le_abs_sub (y 1) N
          linarith
        rcases le_abs.1 h1 with h | h
        · exact Or.inr (by linarith)
        · exact Or.inl (by linarith)
    -- the terms of the cut off equation
    set dχ : PlaneCoord → ℝ := fun y => fderiv ℝ χ y (planeDir 1) with hdχ
    have sdχ : SmoothOnAll univ dχ := (χs univ).dir isOpen_univ (planeDir 1)
    set Ad : ι → ι → PlaneCoord → ℝ := fun l j y => en.op.A y 1 l j * dχ y with hAd
    have sAd : ∀ l j, SmoothOnAll S (Ad l j) := fun l j m =>
      (cA 1 l j m).mul ((sdχ m).mono (subset_univ _))
    have dχ0 : ∀ y : PlaneCoord, σ * (y 1 - N) < T ∨
        (T + 1 < σ * (y 1 - N) ∧ σ * (y 1 - N) < T') → dχ y = 0 := by
      intro y hy
      have : iteratedFDeriv ℝ 1 χ y = 0 := by
        rcases hy with hy | hy
        · exact chi_deriv_low σ N hy 1
        · exact chi_deriv_mid σ N hy.1 hy.2 0
      have z : fderiv ℝ χ y = 0 := by
        refine ContinuousLinearMap.ext fun v => ?_
        have h := iteratedFDeriv_one_apply (𝕜 := ℝ) (f := χ) (x := y) (fun _ => v)
        rw [this] at h
        simpa using h.symm
      simp only [hdχ, z, ContinuousLinearMap.zero_apply]
    have ev0 : ∀ (L' : List LeibnizTerm) (G' : ℕ × ℕ → PlaneCoord → ℝ) (y : PlaneCoord),
        (∀ cd, G' cd y = 0) → evalTerms L' G' y = 0 := by
      intro L' G' y h
      refine List.sum_eq_zero fun x hx => ?_
      obtain ⟨t, -, rfl⟩ := List.mem_map.1 hx
      rw [h, mul_zero]
    set TT0 : ι → ℕ × ℕ → PlaneCoord → ℝ :=
      fun l ab => evalTerms (termsXY χ ab.2 ab.1) (J l) with hTT0
    set TT1 : ι → ι → ℕ × ℕ → PlaneCoord → ℝ :=
      fun l j ab => evalTerms (termsXY (Ad l j) ab.2 ab.1) (G j) with hTT1
    set TT2 : ι → ι → ℕ × ℕ → PlaneCoord → ℝ :=
      fun l j ab => evalTerms (termsXY (α1 l j) ab.2 ab.1) (fun cd => F j (cd + (0, 1))) with hTT2
    set TT3 : ι → ι → ℕ × ℕ → PlaneCoord → ℝ :=
      fun l j ab => evalTerms (termsXY (α0 l j) ab.2 ab.1) (fun cd => F j (cd + (1, 0))) with hTT3
    set TT4 : ι → ι → ℕ × ℕ → PlaneCoord → ℝ :=
      fun l j ab => evalTerms (termsXY (β l j) ab.2 ab.1) (F j) with hTT4
    set TT5 : ι → ι → ℕ × ℕ → PlaneCoord → ℝ :=
      fun l j ab => evalTerms (termsXY (fun y => -κ * α1 l j y) ab.2 ab.1) (F j) with hTT5
    have lowo : IsOpen {z : PlaneCoord | σ * (z 1 - N) < T} :=
      isOpen_lt (continuous_dist σ N) continuous_const
    have χlow : EqOn χ (fun _ => 0) {z : PlaneCoord | σ * (z 1 - N) < T} :=
      fun z hz => chi_zero_low σ N (le_of_lt hz)
    have j0 : ∀ l, IsWordJet univ n (fun y => χ y * h l y) (TT0 l) := by
      intro l
      refine jet_extend σ N T0 ((jJ l).mul hSo (χs S)) (fun y hy => ?_) (fun ab y hy => ?_)
      · rw [show χ y = 0 from χlow hy, zero_mul]
      · exact eval_zero_open lowo χlow hy ab (J l)
    have Adz : ∀ l j, ∀ y : PlaneCoord, (σ * (y 1 - N) < T ∨
        (T + 1 < σ * (y 1 - N) ∧ σ * (y 1 - N) < T')) → ∀ ab : ℕ × ℕ, TT1 l j ab y = 0 := by
      intro l j y hy ab
      refine eval_zero_open (O := {z | σ * (z 1 - N) < T ∨
          (T + 1 < σ * (z 1 - N) ∧ σ * (z 1 - N) < T')}) (lowo.union hOo) (fun z hz => ?_) hy ab
        (G j)
      show en.op.A z 1 l j * dχ z = 0
      rw [dχ0 z hz, mul_zero]
    have j1 : ∀ l j, IsWordJet univ n (fun y => Ad l j y * ρ y j) (TT1 l j) := by
      intro l j
      refine jet_extend σ N T0 (((jG j).mono (Nat.le_succ n)).mul hSo (sAd l j))
        (fun y hy => ?_) (fun ab y hy => Adz l j y (Or.inl hy) ab)
      show en.op.A y 1 l j * dχ y * ρ y j = 0
      rw [dχ0 y (Or.inl hy), mul_zero, zero_mul]
    -- terms with coefficients small far out
    have shiftF : ∀ j (d : ℕ × ℕ), d = (1, 0) ∨ d = (0, 1) →
        IsWordJet univ n (F j d) (fun ab => F j (ab + d)) := by
      intro j d hd
      rcases hd with rfl | rfl
      · simpa using (jF j).shift isOpen_univ 0
      · simpa using (jF j).shift isOpen_univ 1
    have Fzd : ∀ j (d : ℕ × ℕ), ∀ y : PlaneCoord, σ * (y 1 - N) < T →
        ∀ cd, F j (cd + d) y = 0 := fun j d y hy cd => Fz j (cd + d) y (Or.inl hy)
    have small : ∀ (α g : PlaneCoord → ℝ) (Gg : ℕ × ℕ → PlaneCoord → ℝ), SmoothOnAll S α →
        IsWordJet univ n g Gg → (∀ y : PlaneCoord, σ * (y 1 - N) < T → g y = 0) →
        (∀ y : PlaneCoord, σ * (y 1 - N) < T → ∀ cd, Gg cd y = 0) →
        IsWordJet univ n (fun y => α y * g y)
          (fun ab => evalTerms (termsXY α ab.2 ab.1) Gg) := by
      intro α g Gg hα hg gz Ggz
      refine jet_extend σ N T0 ((jet_restrict_set isOpen_univ hSo (subset_univ _) hg).mul hSo hα)
        (fun y hy => ?_) (fun ab y hy => ev0 _ Gg y (Ggz y hy))
      rw [gz y hy, mul_zero]
    have j2 : ∀ l j, IsWordJet univ n (fun y => α1 l j y * F j (0, 1) y) (TT2 l j) := fun l j =>
      small (α1 l j) _ _ (s1 l j) (shiftF j (0, 1) (Or.inr rfl))
        (fun y hy => Fz j (0, 1) y (Or.inl hy)) (Fzd j (0, 1))
    have j3 : ∀ l j, IsWordJet univ n (fun y => α0 l j y * F j (1, 0) y) (TT3 l j) := fun l j =>
      small (α0 l j) _ _ (s0 l j) (shiftF j (1, 0) (Or.inl rfl))
        (fun y hy => Fz j (1, 0) y (Or.inl hy)) (Fzd j (1, 0))
    have fz : ∀ j, ∀ y : PlaneCoord, σ * (y 1 - N) < T → f j y = 0 := fun j y hy => by
      show χ y * ρ y j = 0
      rw [show χ y = 0 from χlow hy, zero_mul]
    have j4 : ∀ l j, IsWordJet univ n (fun y => β l j y * f j y) (TT4 l j) := fun l j =>
      small (β l j) _ _ (sβ l j) ((jF j).mono (Nat.le_succ n)) (fz j)
        (fun y hy cd => Fz j cd y (Or.inl hy))
    have j5 : ∀ l j, IsWordJet univ n (fun y => -κ * α1 l j y * f j y) (TT5 l j) := fun l j =>
      small (fun y => -κ * α1 l j y) _ _ (sκ l j) ((jF j).mono (Nat.le_succ n)) (fz j)
        (fun y hy cd => Fz j cd y (Or.inl hy))
    set Rf : ι → PlaneCoord → ℝ := fun l y => χ y * h l y + ∑ j, (Ad l j y * ρ y j +
      α1 l j y * F j (0, 1) y + α0 l j y * F j (1, 0) y + β l j y * f j y +
      -κ * α1 l j y * f j y) with hRf
    set RJ : ι → ℕ × ℕ → PlaneCoord → ℝ := fun l ab y => TT0 l ab y + ∑ j, (TT1 l j ab y +
      TT2 l j ab y + TT3 l j ab y + TT4 l j ab y + TT5 l j ab y) with hRJ
    have jR : ∀ l, IsWordJet univ n (Rf l) (RJ l) := fun l =>
      (j0 l).add isOpen_univ (IsWordJet.sum isOpen_univ Finset.univ _ _ fun j _ =>
        ((((j1 l j).add isOpen_univ (j2 l j)).add isOpen_univ (j3 l j)).add isOpen_univ
          (j4 l j)).add isOpen_univ (j5 l j))
    set iv : ι → ι → PlaneCoord → ℝ := fun i l y => (L.a₁ (y 0))⁻¹ i l with hiv
    have siv : ∀ i l, SmoothOnAll univ (iv i l) := fun i l => smoothOnAll_angle (sinv i l)
    set H : ι → ℕ × ℕ → PlaneCoord → ℝ := fun i ab y =>
      ∑ l, evalTerms (termsXY (iv i l) ab.2 ab.1) (RJ l) y with hH
    have jH : ∀ i, IsWordJet univ n (fun y => ∑ l, iv i l y * Rf l y) (H i) := fun i =>
      IsWordJet.sum isOpen_univ Finset.univ _ _ fun l _ => (jR l).mul isOpen_univ (siv i l)
    -- the cut off equation
    have ident : ∀ i, (fun y => ∑ l, iv i l y * Rf l y) =ᵐ[volume.restrict univ] PJ L κ F i := by
      intro i
      rw [Measure.restrict_univ]
      have g00 : ∀ᵐ y ∂(volume.restrict S), ∀ j, ρ y j = G j (0, 0) y :=
        ae_all_iff.2 fun j => (jG j).ae_zero
      filter_upwards [(ae_restrict_iff' hSm).1 eqn, (ae_restrict_iff' hSm).1 g00] with y h1 h2
      have F00 : ∀ j, F j (0, 0) y = χ y * G j (0, 0) y := fun j =>
        (evalTerms_zero_one χ (G j) y).1
      have F10 : ∀ j, F j (1, 0) y = χ y * G j (1, 0) y := fun j => by
        refine (evalTerms_zero_one χ (G j) y).2.1.trans ?_
        rw [show fderiv ℝ χ y (planeDir 0) = 0 from chi_angle σ N T T' y, zero_mul, add_zero]
      have F01 : ∀ j, F j (0, 1) y = χ y * G j (0, 1) y + dχ y * G j (0, 0) y := fun j =>
        (evalTerms_zero_one χ (G j) y).2.2
      by_cases hy : y ∈ S
      · have r : ∀ l, Rf l y = ∑ j, (L.a₁ (y 0) l j * F j (0, 1) y +
            L.a₀ (y 0) l j * F j (1, 0) y +
            (L.b (y 0) l j - κ * L.a₁ (y 0) l j) * F j (0, 0) y) := by
          intro l
          simp only [hRf]
          rw [h1 hy l, Finset.mul_sum, ← Finset.sum_add_distrib]
          refine Finset.sum_congr rfl fun j _ => ?_
          rw [F00, F10, F01, show f j y = χ y * ρ y j from rfl, h2 hy j]
          simp only [hAd, hα1, hα0, hβ]
          ring
        set v00 : ι → ℝ := fun j => F j (0, 0) y with h00
        set v10 : ι → ℝ := fun j => F j (1, 0) y with h10
        set v01 : ι → ℝ := fun j => F j (0, 1) y with h01
        have det1 : IsUnit (L.a₁ (y 0)).det := isUnit_iff_ne_zero.2 (h₁ _)
        have r' : (fun l => Rf l y) = L.a₁ (y 0) *ᵥ v01 + L.a₀ (y 0) *ᵥ v10 +
            (L.b (y 0) - κ • L.a₁ (y 0)) *ᵥ v00 := by
          funext l
          rw [r l]
          simp only [Pi.add_apply, mulVec, dotProduct, Finset.sum_add_distrib, Matrix.sub_apply,
            Matrix.smul_apply, smul_eq_mul, h00, h10, h01]
        have key : (L.a₁ (y 0))⁻¹ *ᵥ (fun l => Rf l y) =
            v01 + M0 L (y 0) *ᵥ v10 + N0 L κ (y 0) *ᵥ v00 := by
          rw [r', mulVec_add, mulVec_add, mulVec_mulVec, mulVec_mulVec, mulVec_mulVec,
            nonsing_inv_mul _ det1, one_mulVec, Matrix.mul_sub, Matrix.mul_smul,
            nonsing_inv_mul _ det1]
          rfl
        show ((L.a₁ (y 0))⁻¹ *ᵥ (fun l => Rf l y)) i = PJ L κ F i y
        rw [key]
        rfl
      · have d0 : σ * (y 1 - N) < T := low y hy
        have z : ∀ ab : ℕ × ℕ, ∀ j, F j ab y = 0 := fun ab j => Fz j ab y (Or.inl d0)
        have r : ∀ l, Rf l y = 0 := by
          intro l
          simp only [hRf]
          rw [show χ y = 0 from χlow d0, zero_mul, zero_add]
          refine Finset.sum_eq_zero fun j _ => ?_
          rw [z, z, fz j y d0, show Ad l j y = 0 by
            show en.op.A y 1 l j * dχ y = 0
            rw [dχ0 y (Or.inl d0), mul_zero]]
          ring
        simp only [r, mul_zero, Finset.sum_const_zero, PJ, Pw, z]
        simp
    have jP : ∀ i, IsWordJet univ n (PJ L κ F i) (H i) := fun i => (jH i).congr_fun (ident i)
    -- the `L²` bounds
    set C0 : ℝ := ∑ i, |c i| with hC0
    have C00 : 0 ≤ C0 := Finset.sum_nonneg fun _ _ => abs_nonneg _
    set ee : ι → ℝ := fun l => ∑ cd ∈ chartMultiIndices n, l2 (S.indicator (E l cd)) with hee
    set gg : ι → ℝ := fun j => ∑ cd ∈ chartMultiIndices n, l2 (W.indicator (G j cd)) with hgg
    set vv : ι → ℝ := fun j => ∑ cd ∈ chartMultiIndices n, l2 (V.indicator (G j cd)) with hvv
    set jk : ι → ℝ := fun j => ∑ ab ∈ chartMultiIndices (n + 1), l2 (F j ab) with hjk
    have jk0 : ∀ j, 0 ≤ jk j := fun j => Finset.sum_nonneg fun _ _ => l2_nonneg _
    have meas : ∀ (g : PlaneCoord → ℝ) (Gg : ℕ × ℕ → PlaneCoord → ℝ), IsWordJet univ n g Gg →
        ∀ cd ∈ chartMultiIndices n, AEStronglyMeasurable (Gg cd) μs := by
      intro g Gg hg cd hcd
      have := jet_meas isOpen_univ (by omega : 1 ≤ n) hg cd (extMem_idx.mp hcd)
      rw [Measure.restrict_univ] at this
      exact this.restrict
    have χk : ∀ (y : PlaneCoord), ∀ m ≤ n, ‖iteratedFDeriv ℝ m χ y‖ ≤ Kχ := fun y m hm =>
      χb m (by omega) y
    have b0 : ∀ l, ∀ cd ∈ chartMultiIndices n, Memℒp (TT0 l cd) 2 μs ∧
        l2 (TT0 l cd) ≤ c0 * (ee l + M * (Cb * C0)) := by
      intro l cd hcd
      have LJ : ∀ ab ∈ chartMultiIndices n, Memℒp (S.indicator (J l ab)) 2 μs ∧
          l2 (S.indicator (J l ab)) ≤ l2 (S.indicator (E l ab)) + Cb * C0 := by
        intro ab hab
        have e1 : S.indicator (J l ab) =
            fun y => S.indicator (E l ab) y - S.indicator (Hc l ab) y := by
          funext y
          exact congrFun (indicator_sub S (E l ab) (Hc l ab)) y
        rw [e1]
        refine ⟨(LE l ab hab).sub (LHc l ab hab), ?_⟩
        exact (l2_sub_le (LE l ab hab) (LHc l ab hab)).trans (add_le_add le_rfl (nHc l ab hab))
      have t := l2_evalTerms (S := chartMultiIndices n) (E := TT0 l cd)
        (G := fun ab => S.indicator (J l ab)) (K := c0) c00 (meas _ _ (j0 l) cd hcd)
        (fun ab hab => (LJ ab hab).1) fun y => by
          by_cases hy : y ∈ S
          · simp only [indicator_of_mem hy]
            exact terms_bound isOpen_univ (χs univ) (extMem_idx.mp hcd) (mem_univ y) hKχ0
              (χk y) (J l)
          · have z : TT0 l cd y = 0 := eval_zero_open lowo χlow (low y hy) cd (J l)
            rw [z, abs_zero]
            exact mul_nonneg c00 (Finset.sum_nonneg fun _ _ => abs_nonneg _)
      refine ⟨t.1, t.2.trans (mul_le_mul_of_nonneg_left ?_ c00)⟩
      refine (Finset.sum_le_sum fun ab hab => (LJ ab hab).2).trans (le_of_eq ?_)
      rw [Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul]
    have dχb : ∀ y : PlaneCoord, ∀ m ≤ n, ‖iteratedFDeriv ℝ m dχ y‖ ≤ Kχ := fun y m hm =>
      (norm_deriv_dir isOpen_univ (χs univ) (norm_planeDir 1) (mem_univ y) m).trans
        (χb (m + 1) (by omega) y)
    have b1 : ∀ l j, ∀ cd ∈ chartMultiIndices n, Memℒp (TT1 l j cd) 2 μs ∧
        l2 (TT1 l j cd) ≤ c2 * (gg j + vv j) := by
      intro l j cd hcd
      set G' : ℕ × ℕ → PlaneCoord → ℝ :=
        fun ab y => |W.indicator (G j ab) y| + |V.indicator (G j ab) y| with hG'
      have LG' : ∀ ab ∈ chartMultiIndices n, Memℒp (G' ab) 2 μs ∧
          l2 (G' ab) ≤ l2 (W.indicator (G j ab)) + l2 (V.indicator (G j ab)) := by
        intro ab hab
        have a := (LW j ab (up ab hab)).norm
        have b := (LV j ab (up ab hab)).norm
        refine ⟨a.add b, (l2_add_le a b).trans (le_of_eq ?_)⟩
        unfold l2
        rw [eLpNorm_norm, eLpNorm_norm]
      have t := l2_evalTerms (S := chartMultiIndices n) (E := TT1 l j cd) (G := G') (K := c2) c20
        (meas _ _ (j1 l j) cd hcd) (fun ab hab => (LG' ab hab).1) fun y => by
          have nn : 0 ≤ c2 * ∑ ab ∈ chartMultiIndices n, |G' ab y| :=
            mul_nonneg c20 (Finset.sum_nonneg fun _ _ => abs_nonneg _)
          by_cases hz : σ * (y 1 - N) < T ∨
              (T + 1 < σ * (y 1 - N) ∧ σ * (y 1 - N) < T')
          · rw [Adz l j y hz, abs_zero]
            exact nn
          have h1 : T ≤ σ * (y 1 - N) := not_lt.1 fun c => hz (Or.inl c)
          have hyS : y ∈ S := lt_of_lt_of_le T0 h1
          have hyWV : y ∈ W ∨ y ∈ V := by
            by_cases a : σ * (y 1 - N) ≤ T + 1
            · exact Or.inl ⟨h1, a⟩
            · exact Or.inr (not_lt.1 fun c => hz (Or.inr ⟨not_le.1 a, c⟩))
          have bd : ∀ m ≤ n, ‖iteratedFDeriv ℝ m (Ad l j) y‖ ≤ 2 ^ n * (B2 * Kχ) := fun m hm =>
            mul_bound hSo (cA 1 l j) (fun m => (sdχ m).mono (subset_univ _)) hB20 hyS
              (fun m hm => hB2 l j m hm y hyS) (dχb y) hm
          refine (terms_bound hSo (sAd l j) (extMem_idx.mp hcd) hyS
            (by positivity : (0:ℝ) ≤ 2 ^ n * (B2 * Kχ)) bd (G j)).trans ?_
          refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun ab _ => ?_) c20
          rw [abs_of_nonneg (add_nonneg (abs_nonneg _) (abs_nonneg _) : 0 ≤ G' ab y)]
          rcases hyWV with a | a
          · simp only [hG', indicator_of_mem a]
            exact le_add_of_nonneg_right (abs_nonneg _)
          · simp only [hG', indicator_of_mem a]
            exact le_add_of_nonneg_left (abs_nonneg _)
      refine ⟨t.1, t.2.trans (mul_le_mul_of_nonneg_left ?_ c20)⟩
      refine (Finset.sum_le_sum fun ab hab => (LG' ab hab).2).trans (le_of_eq ?_)
      rw [Finset.sum_add_distrib]
    have bs : ∀ (α : PlaneCoord → ℝ) (Gg Q' : ℕ × ℕ → PlaneCoord → ℝ) (g : PlaneCoord → ℝ)
        (B : ℝ) (j : ι), SmoothOnAll S α → 0 ≤ B →
        (∀ y ∈ S, T ≤ σ * (y 1 - N) → ∀ m ≤ n, ‖iteratedFDeriv ℝ m α y‖ ≤ B) →
        (∀ y : PlaneCoord, σ * (y 1 - N) < T → ∀ cd, Gg cd y = 0) →
        IsWordJet univ n g Q' → Q' = (fun ab => evalTerms (termsXY α ab.2 ab.1) Gg) →
        (∀ cd ∈ chartMultiIndices n, Memℒp (Gg cd) 2 μs ∧ l2 (Gg cd) ≤ jk j) →
        ∀ cd ∈ chartMultiIndices n, Memℒp (Q' cd) 2 μs ∧ l2 (Q' cd) ≤ 2 ^ n * B * (M * jk j) := by
      intro α Gg Q' g B j hα hB hb Gz hj hQ' hG cd hcd
      have B0 : 0 ≤ 2 ^ n * B := mul_nonneg (pow_nonneg zero_le_two _) hB
      have t := l2_evalTerms (S := chartMultiIndices n) (E := Q' cd) (G := Gg) (K := 2 ^ n * B) B0
        (meas _ _ hj cd hcd) (fun ab hab => (hG ab hab).1) fun y => by
          rw [hQ']
          show |evalTerms (termsXY α cd.2 cd.1) Gg y| ≤ _
          by_cases hz : σ * (y 1 - N) < T
          · rw [show evalTerms (termsXY α cd.2 cd.1) Gg y = 0 from ev0 _ Gg y (Gz y hz), abs_zero]
            exact mul_nonneg B0 (Finset.sum_nonneg fun _ _ => abs_nonneg _)
          have h1 : T ≤ σ * (y 1 - N) := not_lt.1 hz
          have hyS : y ∈ S := lt_of_lt_of_le T0 h1
          exact terms_bound hSo hα (extMem_idx.mp hcd) hyS hB (hb y hyS h1) Gg
      refine ⟨t.1, t.2.trans (mul_le_mul_of_nonneg_left ?_ B0)⟩
      refine (Finset.sum_le_sum fun ab hab => (hG ab hab).2).trans (le_of_eq ?_)
      rw [Finset.sum_const, nsmul_eq_mul]
    have Fjk : ∀ j, ∀ ab : ℕ × ℕ, ab.1 + ab.2 ≤ n + 1 → Memℒp (F j ab) 2 μs ∧ l2 (F j ab) ≤ jk j :=
      fun j ab hab => ⟨FL j ab hab, Finset.single_le_sum (f := fun ab => l2 (F j ab))
        (fun _ _ => l2_nonneg _) (extMem_idx.mpr hab)⟩
    have Fs : ∀ j (d : ℕ × ℕ), d.1 + d.2 ≤ 1 → ∀ cd ∈ chartMultiIndices n,
        Memℒp (F j (cd + d)) 2 μs ∧ l2 (F j (cd + d)) ≤ jk j := by
      intro j d hd cd hcd
      refine Fjk j _ ?_
      have := extMem_idx.mp hcd
      simp only [Prod.fst_add, Prod.snd_add]
      omega
    have F0 : ∀ j, ∀ cd ∈ chartMultiIndices n, Memℒp (F j cd) 2 μs ∧ l2 (F j cd) ≤ jk j :=
      fun j cd hcd => Fjk j cd ((extMem_idx.mp hcd).trans (Nat.le_succ n))
    have κb : ∀ l j, ∀ y ∈ S, T ≤ σ * (y 1 - N) → ∀ m ≤ n,
        ‖iteratedFDeriv ℝ m (fun y => -κ * α1 l j y) y‖ ≤ |κ| * ε := by
      intro l j y hy hyT m hm
      have hc : ContDiffAt ℝ m (α1 l j) y := (s1 l j m).contDiffAt (hSo.mem_nhds hy)
      have e1 : (fun y => -κ * α1 l j y) = (-κ) • α1 l j := rfl
      rw [e1, iteratedFDeriv_const_smul_apply hc, norm_smul, norm_neg, Real.norm_eq_abs]
      exact mul_le_mul_of_nonneg_left (hT l j m hm y hy hyT).1 (abs_nonneg _)
    set ρR : ι → ℝ := fun l => c0 * (ee l + M * (Cb * C0)) +
      ∑ j, (c2 * (gg j + vv j) + 2 ^ n * ε * M * (3 + |κ|) * jk j) with hρR
    have bR : ∀ l, ∀ cd ∈ chartMultiIndices n, Memℒp (RJ l cd) 2 μs ∧ l2 (RJ l cd) ≤ ρR l := by
      intro l cd hcd
      have b2 := fun j => bs (α1 l j) (fun cd => F j (cd + (0, 1))) (TT2 l j) _ ε j (s1 l j) ε0.le
        (fun y hy hyT m hm => (hT l j m hm y hy hyT).1) (Fzd j (0, 1)) (j2 l j) rfl
        (Fs j (0, 1) (by simp)) cd hcd
      have b3 := fun j => bs (α0 l j) (fun cd => F j (cd + (1, 0))) (TT3 l j) _ ε j (s0 l j) ε0.le
        (fun y hy hyT m hm => (hT l j m hm y hy hyT).2.1) (Fzd j (1, 0)) (j3 l j) rfl
        (Fs j (1, 0) (by simp)) cd hcd
      have b4 := fun j => bs (β l j) (F j) (TT4 l j) _ ε j (sβ l j) ε0.le
        (fun y hy hyT m hm => (hT l j m hm y hy hyT).2.2)
        (fun y hy cd => Fz j cd y (Or.inl hy)) (j4 l j) rfl (F0 j) cd hcd
      have b5 := fun j => bs (fun y => -κ * α1 l j y) (F j) (TT5 l j) _ (|κ| * ε) j (sκ l j)
        (mul_nonneg (abs_nonneg _) ε0.le) (κb l j)
        (fun y hy cd => Fz j cd y (Or.inl hy)) (j5 l j) rfl (F0 j) cd hcd
      have one : ∀ j, Memℒp (fun y => TT1 l j cd y + TT2 l j cd y + TT3 l j cd y +
            TT4 l j cd y + TT5 l j cd y) 2 μs ∧
          l2 (fun y => TT1 l j cd y + TT2 l j cd y + TT3 l j cd y + TT4 l j cd y +
            TT5 l j cd y) ≤ c2 * (gg j + vv j) + 2 ^ n * ε * M * (3 + |κ|) * jk j := by
        intro j
        have m1 := (b1 l j cd hcd).1
        have m2 := (b2 j).1
        have m3 := (b3 j).1
        have m4 := (b4 j).1
        have m5 := (b5 j).1
        have s2 : Memℒp (fun y => TT1 l j cd y + TT2 l j cd y) 2 μs := m1.add m2
        have s3 : Memℒp (fun y => TT1 l j cd y + TT2 l j cd y + TT3 l j cd y) 2 μs := s2.add m3
        have s4 : Memℒp (fun y => TT1 l j cd y + TT2 l j cd y + TT3 l j cd y + TT4 l j cd y)
            2 μs := s3.add m4
        refine ⟨s4.add m5, ?_⟩
        have t1 := l2_add_le s4 m5
        have t2 := l2_add_le s3 m4
        have t3 := l2_add_le s2 m3
        have t4 := l2_add_le m1 m2
        have u1 := (b1 l j cd hcd).2
        have u2 := (b2 j).2
        have u3 := (b3 j).2
        have u4 := (b4 j).2
        have u5 := (b5 j).2
        have ee' : 2 ^ n * ε * M * (3 + |κ|) * jk j = 2 ^ n * ε * (M * jk j) +
            2 ^ n * ε * (M * jk j) + 2 ^ n * ε * (M * jk j) + 2 ^ n * (|κ| * ε) * (M * jk j) := by
          ring
        rw [ee']
        linarith
      have m0 := (b0 l cd hcd).1
      have ms : Memℒp (fun y => ∑ j, (TT1 l j cd y + TT2 l j cd y + TT3 l j cd y +
          TT4 l j cd y + TT5 l j cd y)) 2 μs := memℒp_finset_sum _ fun j _ => (one j).1
      refine ⟨m0.add ms, ?_⟩
      refine (l2_add_le m0 ms).trans (add_le_add (b0 l cd hcd).2 ?_)
      exact (l2_sum_le _ fun j _ => (one j).1).trans (Finset.sum_le_sum fun j _ => (one j).2)
    have bH : ∀ i, ∀ ab ∈ chartMultiIndices n, Memℒp (H i ab) 2 μs ∧
        l2 (H i ab) ≤ ∑ l, 2 ^ n * B1 * (M * ρR l) := by
      intro i ab hab
      have one : ∀ l, Memℒp (evalTerms (termsXY (iv i l) ab.2 ab.1) (RJ l)) 2 μs ∧
          l2 (evalTerms (termsXY (iv i l) ab.2 ab.1) (RJ l)) ≤ 2 ^ n * B1 * (M * ρR l) := by
        intro l
        have B0 : (0:ℝ) ≤ 2 ^ n * B1 := mul_nonneg (pow_nonneg zero_le_two _) hB10
        have mE : AEStronglyMeasurable (evalTerms (termsXY (iv i l) ab.2 ab.1) (RJ l)) μs :=
          meas _ _ ((jR l).mul isOpen_univ (siv i l)) ab hab
        have t := l2_evalTerms (S := chartMultiIndices n) (G := RJ l) (K := 2 ^ n * B1) B0 mE
          (fun cd hcd => (bR l cd hcd).1) fun y =>
            terms_bound isOpen_univ (siv i l) (extMem_idx.mp hab) (mem_univ y) hB10
              (fun m hm => hB1 i l m hm y) (RJ l)
        refine ⟨t.1, t.2.trans (mul_le_mul_of_nonneg_left ?_ B0)⟩
        refine (Finset.sum_le_sum fun cd hcd => (bR l cd hcd).2).trans (le_of_eq ?_)
        rw [Finset.sum_const, nsmul_eq_mul]
      exact ⟨memℒp_finset_sum _ fun l _ => (one l).1,
        (l2_sum_le _ fun l _ => (one l).1).trans (Finset.sum_le_sum fun l _ => (one l).2)⟩
    have est := hCj R R0 f F H jF cyl jP fun i ab hab => (bH i ab (extMem_idx.mpr hab)).1
    -- absorption
    set Z : ℝ := jn (n + 1) F with hZ
    have Zs : ∑ j, jk j = Z := rfl
    have nH : jn n H ≤ c1 * M * ∑ l, ρR l := by
      refine (Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun ab hab => (bH i ab hab).2).trans
        (le_of_eq ?_)
      rw [Finset.sum_const, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, nsmul_eq_mul,
        ← Finset.mul_sum, ← Finset.mul_sum, ← hI, ← hM, hc1]
      ring
    have sρ : ∑ l, ρR l = c0 * (∑ l, ee l) + c0 * (I * M * Cb) * C0 + I * c2 * (∑ j, gg j) +
        I * c2 * (∑ j, vv j) + I * 2 ^ n * ε * M * (3 + |κ|) * Z := by
      simp only [hρR]
      rw [← Zs]
      simp only [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const, Finset.card_univ,
        nsmul_eq_mul, ← hI]
      ring
    have Z0 : 0 ≤ Z := jn_nonneg _ _
    have E0 : 0 ≤ ∑ l, ee l := Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => l2_nonneg _
    have G0 : 0 ≤ ∑ j, gg j := Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => l2_nonneg _
    have V0 : 0 ≤ ∑ j, vv j := Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => l2_nonneg _
    have Zle : Z ≤ X * ((∑ l, ee l) + C0 + ∑ j, gg j) + X * ∑ j, vv j := by
      set P0 : ℝ := c0 * (∑ l, ee l) + c0 * (I * M * Cb) * C0 + I * c2 * (∑ j, gg j) +
        I * c2 * (∑ j, vv j) with hP0
      have a : Z ≤ Cj * c1 * M * P0 + Q * ε * Z := by
        refine est.trans ((mul_le_mul_of_nonneg_left (nH) hCj0).trans (le_of_eq ?_))
        rw [sρ, hQ, hP0]
        ring
      have b : Z ≤ 2 * (Cj * c1 * M) * P0 := by
        have := mul_le_mul_of_nonneg_right Qε Z0
        linarith
      have k1 : 0 ≤ c0 * (I * M * Cb) := mul_nonneg c00 (mul_nonneg (mul_nonneg I0 Mn) hCb0)
      have k2 : 0 ≤ I * c2 := mul_nonneg I0 c20
      set w : ℝ := c0 + c0 * (I * M * Cb) + I * c2 with hw'
      have c : P0 ≤ w * ((∑ l, ee l) + C0 + (∑ j, gg j) + ∑ j, vv j) := by
        have t1 : c0 * (∑ l, ee l) ≤ w * ∑ l, ee l :=
          mul_le_mul_of_nonneg_right (by linarith) E0
        have t2 : c0 * (I * M * Cb) * C0 ≤ w * C0 := mul_le_mul_of_nonneg_right (by linarith) C00
        have t3 : I * c2 * (∑ j, gg j) ≤ w * ∑ j, gg j :=
          mul_le_mul_of_nonneg_right (by linarith) G0
        have t4 : I * c2 * (∑ j, vv j) ≤ w * ∑ j, vv j :=
          mul_le_mul_of_nonneg_right (by linarith) V0
        rw [mul_add, mul_add, mul_add, hP0]
        linarith
      have d : 0 ≤ 2 * (Cj * c1 * M) := mul_nonneg zero_le_two (mul_nonneg (mul_nonneg hCj0 c10) Mn)
      refine b.trans ((mul_le_mul_of_nonneg_left c d).trans (le_of_eq ?_))
      rw [hX]
      ring
    -- conclusion
    refine le_trans (Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun ab hab => ?_) Zle
    have eq1 : G i ab =ᵐ[volume.restrict O] F i ab := by
      have a := jet_restrict_set hSo hOo OS (jG i)
      have b := jet_restrict_set isOpen_univ hOo (subset_univ _) (jF i)
      have b' : IsWordJet O (n + 1) (fun y => ρ y i) (F i) := by
        refine b.congr_fun ((ae_restrict_iff' hOo.measurableSet).2 (Eventually.of_forall
          fun y hy => ?_))
        show χ y * ρ y i = ρ y i
        rw [show χ y = 1 from chi_one σ N hy.1.le hy.2.le, one_mul]
      exact weakWordUnique_ae O hOo _ _ _ _ _ EventuallyEq.rfl (a ab hab) (b' ab hab)
    have m := FL i ab (extMem_idx.mp hab)
    rw [l2_indicator hOo.measurableSet,
      eLpNorm_congr_ae (ae_restrict_of_ae_restrict_of_subset inter_subset_left eq1)]
    exact ENNReal.toReal_mono m.2.ne
      (eLpNorm_mono_measure _ (Measure.restrict_mono inter_subset_right le_rfl))
  -- let the upper cut off go to infinity
  set B : Set PlaneCoord := {y | T + 1 < σ * (y 1 - N)} with hB
  set A : ℕ → Set PlaneCoord :=
    fun m => {y | T + 1 < σ * (y 1 - N) ∧ σ * (y 1 - N) < T + 1 + m} with hA
  set V : ℕ → Set PlaneCoord := fun m => {y | T + 1 + m ≤ σ * (y 1 - N)} with hV
  have Bm : MeasurableSet B := (isOpen_lt continuous_const (continuous_dist σ N)).measurableSet
  have Am : ∀ m, MeasurableSet (A m) := fun m =>
    ((isOpen_lt continuous_const (continuous_dist σ N)).inter
      (isOpen_lt (continuous_dist σ N) continuous_const)).measurableSet
  have Vm : ∀ m, MeasurableSet (V m) := fun m =>
    (isClosed_le continuous_const (continuous_dist σ N)).measurableSet
  have BS : B ⊆ S := fun y (hy : T + 1 < σ * (y 1 - N)) => show 0 < σ * (y 1 - N) by linarith
  have AS : ∀ m, A m ⊆ S := fun m y hy => BS hy.1
  have VS : ∀ m, V m ⊆ S := fun m y (hy : T + 1 + (m:ℝ) ≤ σ * (y 1 - N)) =>
    show 0 < σ * (y 1 - N) by
      have : (0:ℝ) ≤ m := Nat.cast_nonneg m
      linarith
  have large : ∀ y : PlaneCoord, ∀ᶠ m : ℕ in atTop, σ * (y 1 - N) < T + 1 + m := by
    intro y
    obtain ⟨m0, hm0⟩ := exists_nat_gt (σ * (y 1 - N) - T - 1)
    filter_upwards [eventually_ge_atTop m0] with m hm
    have : (m0:ℝ) ≤ m := by exact_mod_cast hm
    linarith
  have limA : Tendsto (fun m => ∑ i, ∑ ab ∈ chartMultiIndices (n + 1),
        l2 ((A m).indicator (G i ab))) atTop
      (𝓝 (∑ i, ∑ ab ∈ chartMultiIndices (n + 1), l2 (B.indicator (G i ab)))) := by
    refine tendsto_finset_sum _ fun i _ => tendsto_finset_sum _ fun ab hab => ?_
    refine l2_tendsto_indicator Am Bm (LG i ab hab) AS BS fun y => ?_
    filter_upwards [large y] with m hm
    exact ⟨fun h => h.1, fun h => ⟨h, hm⟩⟩
  have limV : Tendsto (fun m => ∑ i, ∑ ab ∈ chartMultiIndices n,
      l2 ((V m).indicator (G i ab))) atTop (𝓝 0) := by
    have z : (0:ℝ) = ∑ i : ι, ∑ ab ∈ chartMultiIndices n,
        l2 ((∅ : Set PlaneCoord).indicator (G i ab)) := by
      refine (Finset.sum_eq_zero fun i _ => Finset.sum_eq_zero fun ab _ => ?_).symm
      rw [indicator_empty]
      simp [l2]
    rw [z]
    refine tendsto_finset_sum _ fun i _ => tendsto_finset_sum _ fun ab hab => ?_
    refine l2_tendsto_indicator Vm MeasurableSet.empty
      (LG i ab (extMem_idx.mpr ((extMem_idx.mp hab).trans (Nat.le_succ n)))) VS (empty_subset _)
      fun y => ?_
    filter_upwards [large y] with m hm
    exact ⟨fun (h : T + 1 + (m:ℝ) ≤ σ * (y 1 - N)) => absurd h (not_le.2 hm),
      fun h => h.elim⟩
  have bound := fun m : ℕ => main (T + 1 + m) (le_add_of_nonneg_right (Nat.cast_nonneg m))
  have lim := le_of_tendsto_of_tendsto' limA ((limV.const_mul X).const_add _) bound
  rwa [mul_zero, add_zero] at lim

end ImplicitAtlas.Impl.Full.EL.CylindricalFredholm.KernelRange
end
