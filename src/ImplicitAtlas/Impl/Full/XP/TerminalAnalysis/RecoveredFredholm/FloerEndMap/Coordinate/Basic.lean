import ImplicitAtlas.Specs.Full.EL.FloerWeightedMaps
import ImplicitAtlas.Impl.Full.EL.FloerCompactify
import ImplicitAtlas.Impl.Full.EL.SobolevChartCalculus.WeakMultiplier.Basic
import ImplicitAtlas.Impl.Full.XP.TerminalAnalysis.RecoveredFredholm.Elliptic.Local.Regularity.Bootstrap.Basic

/-! Pardon, arXiv:1309.2370, C.4.1 and C.13.2: eventual tube containment of a compactified
Floer cylinder, and the equivalence of the weighted tail bound for the logarithmic coordinates
with the finite jet condition for a smooth connection on the orbit bundle. -/

noncomputable section

namespace ImplicitAtlas.Impl.Full.XP.TerminalAnalysis.RecoveredFredholm.FloerEndMap

open MeasureTheory Set Filter ImplicitAtlas.Full.EL ImplicitAtlas.Full.AN
open ImplicitAtlas.Full.EL.Impl.SobolevChartCalculus (weakMultiplier)
open ImplicitAtlas.Impl.Full.XP.TerminalAnalysis.RecoveredFredholm.Elliptic.Local.Regularity.Bootstrap
  (deriv_congr deriv_comm word_unique testDir indices_mem)
open scoped ENNReal ContDiff Topology Manifold

/-! ### Eventual tube containment -/

theorem eventually_inTube {T : FloerTarget} {p q : FloerEnd T} (u : FloerCylinderMap T p q)
    (b : Bool) (A : FloerTube (floerOrbitAt p q b)) : ∀ᶠ N : ℝ in atTop, u.inTube b A N := by
  have hopen : IsOpen {z : T.M × FloerTime | z.1 ∈ A.image z.2} := by
    have hm : IsOpenMap (fun z : ℝ × T.M => (z.2, (z.1 : FloerTime))) :=
      (IsOpenMap.id.prodMap QuotientAddGroup.isOpenMap_coe).comp
        (Homeomorph.prodComm ℝ T.M).isOpenMap
    have e : {z : T.M × FloerTime | z.1 ∈ A.image z.2} =
        (fun z : ℝ × T.M => (z.2, (z.1 : FloerTime))) ''
          {z | z.2 ∈ A.image (z.1 : FloerTime)} := by
      ext ⟨x, t⟩
      constructor
      · intro h
        obtain ⟨r, rfl⟩ := QuotientAddGroup.mk_surjective t
        exact ⟨(r, x), h, rfl⟩
      · rintro ⟨⟨r, x'⟩, h, he⟩
        cases he
        exact h
    rw [e]
    exact hm _ A.openImage
  have hloop : ∀ t, (floerOrbitAt p q b).loop t ∈ A.image t := fun t => by
    have h := (A.log_exp t 0 (A.zero t)).1
    rwa [A.center] at h
  cases b with
  | true =>
    have h := tendstoLoop_of_angle u.positive _ hopen hloop
    obtain ⟨M, hM⟩ := eventually_atTop.mp h
    filter_upwards [eventually_ge_atTop M] with N hN y hy
    exact hM (y 1) (hN.trans hy) (y 0 : FloerTime)
  | false =>
    have h := tendstoLoop_of_angle u.negative _ hopen hloop
    obtain ⟨M, hM⟩ := eventually_atBot.mp h
    filter_upwards [eventually_ge_atTop (-M)] with N hN y hy
    exact hM (-(y 1)) (by linarith) (y 0 : FloerTime)

/-! ### The weighted classes on one end -/

/-- Periodic in the circle variable, measurable on the strip and square integrable with the
exponential weight on one period. -/
def WeightedL2 (δ N : ℝ) (h : PlaneCoord → ℝ) : Prop :=
  Function.Periodic h (planeDir 0) ∧
  AEStronglyMeasurable h (volume.restrict (endStrip N)) ∧
  (∫⁻ y in endPeriod N, ENNReal.ofReal ((h y) ^ 2 * Real.exp (2 * δ * y 1))) < ⊤

/-- All weak derivatives up to order `n` lie in the weighted class. -/
def WeightedSob (δ N : ℝ) : ℕ → (PlaneCoord → ℝ) → Prop
  | 0, h => WeightedL2 δ N h
  | n + 1, h => WeightedL2 δ N h ∧ ∀ d : Fin 2, ∃ g,
      chartWeakDeriv (endStrip N) (planeDir d) h g ∧ WeightedSob δ N n g

/-- Smooth one-periodic coefficient in the circle variable. -/
def IsCircleCoeff (c : ℝ → ℝ) : Prop := ContDiff ℝ ∞ c ∧ Function.Periodic c 1

theorem isOpen_endStrip (N : ℝ) : IsOpen (endStrip N) :=
  isOpen_lt continuous_const (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).continuous

theorem level_null (N : ℝ) : volume {y : PlaneCoord | y 1 = N} = 0 := by
  have h0 : volume {y : PlaneCoord | y 1 = 0} = 0 := by
    have e : {y : PlaneCoord | y 1 = 0} =
        (LinearMap.ker (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).toLinearMap :
          Set PlaneCoord) := by
      ext y
      simp
    rw [e]
    refine Measure.addHaar_submodule volume _ fun h => ?_
    have : planeDir 1 ∈ LinearMap.ker (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).toLinearMap :=
      h ▸ Submodule.mem_top
    simp [planeDir] at this
  have e : {y : PlaneCoord | y 1 = N} =
      (fun y => y + (-N) • planeDir 1) ⁻¹' {y : PlaneCoord | y 1 = 0} := by
    ext y
    have : (y + (-N) • planeDir 1) 1 = y 1 - N := by
      simp [planeDir, sub_eq_add_neg]
    show y 1 = N ↔ (y + (-N) • planeDir 1) 1 = 0
    rw [this, sub_eq_zero]
  rw [e, measure_preimage_add_right]
  exact h0

theorem period_le (N : ℝ) : volume.restrict (endPeriod N) ≤ volume.restrict (endStrip N) := by
  refine Measure.restrict_mono_ae ?_
  have : ∀ᵐ y : PlaneCoord, y 1 ≠ N := by
    rw [ae_iff]
    simpa using level_null N
  filter_upwards [this] with y hy
  intro hm
  exact lt_of_le_of_ne hm.2.2 (Ne.symm hy)

theorem l2_congr {δ N : ℝ} {h h' : PlaneCoord → ℝ} (hh : WeightedL2 δ N h)
    (p : Function.Periodic h' (planeDir 0)) (e : h =ᵐ[volume.restrict (endStrip N)] h') :
    WeightedL2 δ N h' := by
  refine ⟨p, hh.2.1.congr e, lt_of_eq_of_lt (lintegral_congr_ae ?_) hh.2.2⟩
  filter_upwards [e.filter_mono (ae_mono (period_le N))] with y hy
  rw [hy]

theorem l2_zero (δ N : ℝ) : WeightedL2 δ N 0 :=
  ⟨fun _ => rfl, aestronglyMeasurable_zero, by simp⟩

theorem l2_meas {δ N : ℝ} {h : PlaneCoord → ℝ} (hh : WeightedL2 δ N h) :
    AEMeasurable (fun y => ENNReal.ofReal ((h y) ^ 2 * Real.exp (2 * δ * y 1)))
      (volume.restrict (endPeriod N)) := by
  have m := (hh.2.1.mono_measure (period_le N)).aemeasurable
  refine ENNReal.measurable_ofReal.comp_aemeasurable ((m.pow_const 2).mul ?_)
  exact (Real.continuous_exp.comp (continuous_const.mul
    (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).continuous)).aemeasurable

theorem l2_add {δ N : ℝ} {h g : PlaneCoord → ℝ} (hh : WeightedL2 δ N h)
    (hg : WeightedL2 δ N g) : WeightedL2 δ N (h + g) := by
  refine ⟨hh.1.add hg.1, hh.2.1.add hg.2.1, ?_⟩
  have bound : ∀ y : PlaneCoord,
      ENNReal.ofReal (((h + g) y) ^ 2 * Real.exp (2 * δ * y 1)) ≤
      2 * ENNReal.ofReal ((h y) ^ 2 * Real.exp (2 * δ * y 1)) +
        2 * ENNReal.ofReal ((g y) ^ 2 * Real.exp (2 * δ * y 1)) := by
    intro y
    have two : (2 : ℝ≥0∞) = ENNReal.ofReal 2 := by norm_num
    rw [two, ← ENNReal.ofReal_mul (by norm_num), ← ENNReal.ofReal_mul (by norm_num),
      ← ENNReal.ofReal_add (by positivity) (by positivity)]
    refine ENNReal.ofReal_le_ofReal ?_
    simp only [Pi.add_apply]
    nlinarith [mul_nonneg (Real.exp_pos (2 * δ * y 1)).le (sq_nonneg (h y - g y))]
  refine lt_of_le_of_lt (lintegral_mono bound) ?_
  rw [lintegral_add_left' ((l2_meas hh).const_mul 2), lintegral_const_mul'' 2 (l2_meas hh),
    lintegral_const_mul'' 2 (l2_meas hg)]
  have two : (2 : ℝ≥0∞) ≠ ⊤ := by norm_num
  exact ENNReal.add_lt_top.mpr ⟨(ENNReal.mul_ne_top two hh.2.2.ne).lt_top,
    (ENNReal.mul_ne_top two hg.2.2.ne).lt_top⟩

theorem l2_mul {δ N : ℝ} {c : ℝ → ℝ} (hc : IsCircleCoeff c) {h : PlaneCoord → ℝ}
    (hh : WeightedL2 δ N h) : WeightedL2 δ N (fun y => c (y 0) * h y) := by
  have hcont : Continuous fun y : PlaneCoord => c (y 0) :=
    hc.1.continuous.comp (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).continuous
  obtain ⟨C, hC⟩ : ∃ C : ℝ, ∀ x, |c x| ≤ C := by
    have := (hc.2.compact_of_continuous one_ne_zero hc.1.continuous).isBounded
    obtain ⟨C, hC⟩ := this.exists_norm_le
    exact ⟨C, fun x => hC _ ⟨x, rfl⟩⟩
  refine ⟨fun y => ?_, hcont.aestronglyMeasurable.mul hh.2.1, ?_⟩
  · have e : (y + planeDir 0) 0 = y 0 + 1 := by simp [planeDir]
    show c ((y + planeDir 0) 0) * h (y + planeDir 0) = c (y 0) * h y
    rw [e, hc.2 (y 0), hh.1 y]
  · have bound : ∀ y : PlaneCoord,
        ENNReal.ofReal ((c (y 0) * h y) ^ 2 * Real.exp (2 * δ * y 1)) ≤
        ENNReal.ofReal (C ^ 2) * ENNReal.ofReal ((h y) ^ 2 * Real.exp (2 * δ * y 1)) := by
      intro y
      rw [← ENNReal.ofReal_mul (sq_nonneg C), mul_pow, mul_assoc]
      refine ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right ?_ (by positivity))
      exact sq_le_sq' (neg_le_of_abs_le (hC _)) (le_of_abs_le (hC _))
    refine lt_of_le_of_lt (lintegral_mono bound) ?_
    rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    exact (ENNReal.mul_ne_top ENNReal.ofReal_ne_top hh.2.2.ne).lt_top

theorem weak_zero (U : Set PlaneCoord) (v : PlaneCoord) : chartWeakDeriv U v 0 0 :=
  ⟨(locallyIntegrable_const (0 : ℝ)).locallyIntegrableOn U,
    (locallyIntegrable_const (0 : ℝ)).locallyIntegrableOn U, fun φ _ => by simp⟩

theorem weak_add {U : Set PlaneCoord} (hU : IsOpen U) {v : PlaneCoord}
    {f₁ g₁ f₂ g₂ : PlaneCoord → ℝ} (h₁ : chartWeakDeriv U v f₁ g₁)
    (h₂ : chartWeakDeriv U v f₂ g₂) : chartWeakDeriv U v (f₁ + f₂) (g₁ + g₂) := by
  refine ⟨h₁.1.add h₂.1, h₁.2.1.add h₂.2.1, fun φ hφ => ?_⟩
  have hψ := testDir hφ v
  have a₁ := hψ.integrableOn_mul hU h₁.1
  have a₂ := hψ.integrableOn_mul hU h₂.1
  have b₁ := hφ.integrableOn_mul hU h₁.2.1
  have b₂ := hφ.integrableOn_mul hU h₂.2.1
  simp only [Pi.add_apply, add_mul]
  rw [integral_add a₁ a₂, integral_add b₁ b₂, h₁.2.2 φ hφ, h₂.2.2 φ hφ, neg_add]

theorem sob_l2 {δ N : ℝ} : ∀ (n : ℕ) (h : PlaneCoord → ℝ), WeightedSob δ N n h → WeightedL2 δ N h
  | 0, _, hh => hh
  | _ + 1, _, hh => hh.1

theorem sob_down {δ N : ℝ} :
    ∀ (n : ℕ) (h : PlaneCoord → ℝ), WeightedSob δ N (n + 1) h → WeightedSob δ N n h
  | 0, _, hh => hh.1
  | n + 1, _, hh => ⟨hh.1, fun d => by
      obtain ⟨g, hd, hg⟩ := hh.2 d
      exact ⟨g, hd, sob_down n g hg⟩⟩

theorem sob_le {δ N : ℝ} {m n : ℕ} (hmn : m ≤ n) {h : PlaneCoord → ℝ}
    (hh : WeightedSob δ N n h) : WeightedSob δ N m h := by
  induction hmn with
  | refl => exact hh
  | step _ ih => exact ih (sob_down _ _ hh)

theorem sob_zero (δ N : ℝ) : ∀ n, WeightedSob δ N n 0
  | 0 => l2_zero δ N
  | n + 1 => ⟨l2_zero δ N, fun _ => ⟨0, weak_zero _ _, sob_zero δ N n⟩⟩

theorem sob_add {δ N : ℝ} : ∀ (n : ℕ) (h g : PlaneCoord → ℝ),
    WeightedSob δ N n h → WeightedSob δ N n g → WeightedSob δ N n (h + g)
  | 0, _, _, hh, hg => l2_add hh hg
  | n + 1, _, _, hh, hg => ⟨l2_add hh.1 hg.1, fun d => by
      obtain ⟨h', hd, hh'⟩ := hh.2 d
      obtain ⟨g', gd, hg'⟩ := hg.2 d
      exact ⟨h' + g', weak_add (isOpen_endStrip N) hd gd, sob_add n h' g' hh' hg'⟩⟩

theorem sob_sum {δ N : ℝ} {ι : Type*} (s : Finset ι) (n : ℕ) (h : ι → PlaneCoord → ℝ)
    (hh : ∀ j ∈ s, WeightedSob δ N n (h j)) :
    WeightedSob δ N n (fun y => ∑ j ∈ s, h j y) := by
  have e : (fun y => ∑ j ∈ s, h j y) = ∑ j ∈ s, h j := by
    funext y
    rw [Finset.sum_apply]
  rw [e]
  exact Finset.sum_induction _ (WeightedSob δ N n) (fun a b => sob_add n a b) (sob_zero δ N n) hh

theorem sob_mul {δ N : ℝ} : ∀ (n : ℕ) (c : ℝ → ℝ), IsCircleCoeff c → ∀ h : PlaneCoord → ℝ,
    WeightedSob δ N n h → WeightedSob δ N n (fun y => c (y 0) * h y)
  | 0, _, hc, _, hh => l2_mul hc hh
  | n + 1, c, hc, h, hh => ⟨l2_mul hc hh.1, fun d => by
      obtain ⟨g, hd, hg⟩ := hh.2 d
      have ha : ∀ r : ℕ, ContDiffOn ℝ r (fun y : PlaneCoord => c (y 0)) (endStrip N) := fun r =>
        ((hc.1.of_le (by exact_mod_cast le_top)).comp
          (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).contDiff).contDiffOn
      have hm := weakMultiplier (endStrip N) (isOpen_endStrip N) (planeDir d)
        (fun y => c (y 0)) h g ha hd
      have hper : Function.Periodic (deriv c) 1 := fun x => by
        have e : (fun z => c (z + 1)) = c := funext hc.2
        rw [← deriv_comp_add_const, e]
      have he : IsCircleCoeff (fun x => deriv c x * (planeDir d) 0) :=
        ⟨((contDiff_infty_iff_deriv.mp hc.1).2).mul contDiff_const,
          fun x => by simp only [hper x]⟩
      refine ⟨_, hm, ?_⟩
      have e : (fun x : PlaneCoord => c (x 0) * g x +
            h x * (fderiv ℝ (fun y : PlaneCoord => c (y 0)) x) (planeDir d)) =
          (fun y => c (y 0) * g y) +
            (fun y => (fun x => deriv c x * (planeDir d) 0) (y 0) * h y) := by
        funext x
        have hf : HasFDerivAt (fun y : PlaneCoord => c (y 0))
            ((deriv c (x 0)) • (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2))) x :=
          ((hc.1.differentiable (by simp)) (x 0)).hasDerivAt.comp_hasFDerivAt x
            (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).hasFDerivAt
        rw [hf.fderiv]
        show c (x 0) * g x + h x * (deriv c (x 0) * (planeDir d) 0) =
          c (x 0) * g x + deriv c (x 0) * (planeDir d) 0 * h x
        ring
      rw [e]
      exact sob_add n _ _ (sob_mul n c hc g hg) (sob_mul n _ he h (sob_down n h hh))⟩

theorem sob_congr {δ N : ℝ} {n : ℕ} {h h' : PlaneCoord → ℝ} (hh : WeightedSob δ N n h)
    (p : Function.Periodic h' (planeDir 0)) (e : h =ᵐ[volume.restrict (endStrip N)] h') :
    WeightedSob δ N n h' := by
  cases n with
  | zero => exact l2_congr hh p e
  | succ n => exact ⟨l2_congr hh.1 p e, fun d => by
      obtain ⟨g, hd, hg⟩ := hh.2 d
      exact ⟨g, deriv_congr hd e EventuallyEq.rfl, hg⟩⟩

/-! ### Words of weak derivatives -/

theorem sob_word {δ N : ℝ} {n : ℕ} {h : PlaneCoord → ℝ} (hh : WeightedSob δ N n h) :
    ∀ l : List (Fin 2), l.length ≤ n → ∃ g,
      chartWeakDerivWord (endStrip N) (l.map planeDir) h g ∧ WeightedSob δ N (n - l.length) g
  | [], _ => ⟨h, EventuallyEq.rfl, hh⟩
  | d :: l, hl => by
      simp only [List.length_cons] at hl
      obtain ⟨g, hw, hg⟩ := sob_word hh l (by omega)
      have e : n - l.length = (n - (l.length + 1)) + 1 := by omega
      rw [e] at hg
      obtain ⟨g', hd, hg'⟩ := hg.2 d
      exact ⟨g', ⟨g, hw, hd⟩, hg'⟩

theorem word_split {U : Set PlaneCoord} {l₂ : List PlaneCoord} {f : PlaneCoord → ℝ} :
    ∀ (l₁ : List PlaneCoord) (g : PlaneCoord → ℝ), chartWeakDerivWord U (l₁ ++ l₂) f g →
      ∃ m, chartWeakDerivWord U l₂ f m ∧ chartWeakDerivWord U l₁ m g
  | [], g, h => ⟨g, h, EventuallyEq.rfl⟩
  | _ :: l₁, _, ⟨k, hk, hd⟩ => by
      obtain ⟨m, hm, hk'⟩ := word_split l₁ k hk
      exact ⟨m, hm, k, hk', hd⟩

theorem word_comm {U : Set PlaneCoord} {v w : PlaneCoord} {h₀ h₁ : PlaneCoord → ℝ}
    (hd : chartWeakDeriv U w h₀ h₁) :
    ∀ (a : ℕ) (g₀ g₁ : PlaneCoord → ℝ), chartWeakDerivWord U (List.replicate a v) h₀ g₀ →
      chartWeakDerivWord U (List.replicate a v) h₁ g₁ → chartWeakDeriv U w g₀ g₁
  | 0, _, _, e₀, e₁ => deriv_congr hd e₀ e₁
  | a + 1, _, _, ⟨k₀, hk₀, d₀⟩, ⟨k₁, hk₁, d₁⟩ =>
      deriv_comm d₀ (word_comm hd a k₀ k₁ hk₀ hk₁) d₁

/-- A jet in the sense of the tail bound gives all mixed derivatives in every order. -/
theorem tail_sob {δ N : ℝ} {k : ℕ} {f : PlaneCoord → ℝ} {G : ℕ × ℕ → PlaneCoord → ℝ}
    (hG : ∀ ab ∈ chartMultiIndices k,
      chartWeakDerivMulti (endStrip N) ab f (G ab) ∧ WeightedL2 δ N (G ab)) :
    ∀ m a b : ℕ, a + b + m ≤ k → WeightedSob δ N m (G (a, b)) := by
  have hi : ∀ a b : ℕ, a + b ≤ k → (a, b) ∈ chartMultiIndices k := fun a b h =>
    indices_mem.mpr h
  intro m
  induction m with
  | zero => intro a b h; exact (hG _ (hi a b (by omega))).2
  | succ m ih =>
    intro a b h
    have h0 := hG _ (hi a b (by omega))
    refine ⟨h0.2, fun d => ?_⟩
    fin_cases d
    · have h1 := hG _ (hi (a + 1) b (by omega))
      obtain ⟨g, hg, hd⟩ : ∃ g,
          chartWeakDerivWord (endStrip N) (chartDirectionWord (a, b)) f g ∧
          chartWeakDeriv (endStrip N) (planeDir 0) g (G (a + 1, b)) := h1.1
      exact ⟨_, deriv_congr hd (word_unique (isOpen_endStrip N) _ _ _ _ hg h0.1)
        EventuallyEq.rfl, ih (a + 1) b (by omega)⟩
    · have h1 := hG _ (hi a (b + 1) (by omega))
      obtain ⟨h₁, hw₁, hwa₁⟩ := word_split (l₂ := List.replicate (b + 1) (planeDir 1))
        (List.replicate a (planeDir 0)) _ h1.1
      obtain ⟨h₀, hw₀, hd₀⟩ : ∃ h₀,
          chartWeakDerivWord (endStrip N) (List.replicate b (planeDir 1)) f h₀ ∧
          chartWeakDeriv (endStrip N) (planeDir 1) h₀ h₁ := hw₁
      obtain ⟨m₀, hm₀, hwa₀⟩ := word_split (l₂ := List.replicate b (planeDir 1))
        (List.replicate a (planeDir 0)) _ h0.1
      have hd : chartWeakDeriv (endStrip N) (planeDir 1) m₀ h₁ :=
        deriv_congr hd₀ (word_unique (isOpen_endStrip N) _ _ _ _ hw₀ hm₀) EventuallyEq.rfl
      exact ⟨_, word_comm hd a _ _ hwa₀ hwa₁, ih a (b + 1) (by omega)⟩

/-! ### The connection jet -/

/-- A chosen weak derivative in the weighted class of order `m`, if one exists. -/
def weakStep (δ N : ℝ) (m : ℕ) (d : Fin 2) (h : PlaneCoord → ℝ) : PlaneCoord → ℝ :=
  open Classical in
  if H : ∃ g, chartWeakDeriv (endStrip N) (planeDir d) h g ∧ WeightedSob δ N m g then H.choose
  else 0

/-- The covariant jet of `f` for the connection `Γ`. -/
def connJet {T : FloerTarget} {p : FloerEnd T} {A : FloerTube p} (Γ : FloerOrbitConnection A)
    (δ N : ℝ) (k : ℕ) (f : PlaneCoord → Fin A.n → ℝ) :
    List (Fin 2) → PlaneCoord → Fin A.n → ℝ
  | [] => f
  | d :: w => fun y i =>
      weakStep δ N (k - (w.length + 1)) d (fun z => connJet Γ δ N k f w z i) y +
        if d = 0 then (Γ.coeff (y 0 : FloerTime)).mulVec (connJet Γ δ N k f w y) i else 0

theorem floerCoordinateAnalysis : ImplicitAtlas.Full.EL.FloerCoordinateAnalysis := by
  intro X b A
  refine ⟨eventually_inTube X.map b A, fun N _ hin Γ => ?_⟩
  have per : ∀ i, Function.Periodic (fun y => X.map.logAt b A y i) (planeDir 0) := by
    intro i y
    have e0 : (y + planeDir 0) 0 = y 0 + 1 := by simp [planeDir]
    have e1 : (y + planeDir 0) 1 = y 1 := by simp [planeDir]
    have ec : (((y 0 + 1 : ℝ)) : FloerTime) = ((y 0 : ℝ) : FloerTime) :=
      AddCircle.coe_add_period 1 (y 0)
    simp only [FloerCylinderMap.logAt, FloerCylinderMap.outward, e0, e1, ec]
  have hc : ∀ i j, IsCircleCoeff (fun t : ℝ => Γ.coeff (t : FloerTime) i j) := fun i j =>
    ⟨Γ.smooth i j, fun t => by
      show Γ.coeff ((t + 1 : ℝ) : FloerTime) i j = Γ.coeff (t : FloerTime) i j
      rw [AddCircle.coe_add_period 1 t]⟩
  have corr : ∀ (m : ℕ) (τ : ℝ) (v : PlaneCoord → Fin A.n → ℝ),
      (∀ j, WeightedSob X.δ N m (fun y => v y j)) → ∀ i,
      WeightedSob X.δ N m (fun y => ∑ j, (τ * Γ.coeff (y 0 : FloerTime) i j) * v y j) := by
    intro m τ v hv i
    refine sob_sum _ _ _ fun j _ => ?_
    have hτ : IsCircleCoeff (fun t : ℝ => τ * Γ.coeff (t : FloerTime) i j) :=
      ⟨contDiff_const.mul (hc i j).1, fun t => congrArg (τ * ·) ((hc i j).2 t)⟩
    exact sob_mul m _ hτ _ (hv j)
  constructor
  · rintro ⟨_, G, hG, hfin⟩
    have hGL : ∀ i, ∀ ab ∈ chartMultiIndices X.k,
        chartWeakDerivMulti (endStrip N) ab (fun y => X.map.logAt b A y i) (G i ab) ∧
          WeightedL2 X.δ N (G i ab) := by
      intro i ab hab
      have h := hG i ab hab
      refine ⟨h.1, h.2.1, h.2.2, lt_of_le_of_lt ?_ hfin⟩
      refine le_trans ?_ (Finset.single_le_sum (fun j _ => zero_le _) (Finset.mem_univ i))
      exact Finset.single_le_sum (f := fun ab => ∫⁻ y in endPeriod N,
        ENNReal.ofReal ((G i ab y) ^ 2 * Real.exp (2 * X.δ * y 1))) (fun _ _ => zero_le _) hab
    have base : ∀ i, WeightedSob X.δ N X.k (fun y => X.map.logAt b A y i) := by
      intro i
      have h00 : ((0, 0) : ℕ × ℕ) ∈ chartMultiIndices X.k := indices_mem.mpr (by omega)
      refine sob_congr (tail_sob (hGL i) X.k 0 0 (by omega)) (per i) ?_
      have h : (fun y => X.map.logAt b A y i) =ᵐ[volume.restrict (endStrip N)] G i (0, 0) :=
        (hGL i _ h00).1
      exact h.symm
    have spec : ∀ w : List (Fin 2), w.length < X.k →
        (∀ i, WeightedSob X.δ N (X.k - w.length)
          (fun y => connJet Γ X.δ N X.k (X.map.logAt b A) w y i)) → ∀ d i,
        chartWeakDeriv (endStrip N) (planeDir d)
          (fun y => connJet Γ X.δ N X.k (X.map.logAt b A) w y i)
          (weakStep X.δ N (X.k - (w.length + 1)) d
            (fun y => connJet Γ X.δ N X.k (X.map.logAt b A) w y i)) ∧
        WeightedSob X.δ N (X.k - (w.length + 1))
          (weakStep X.δ N (X.k - (w.length + 1)) d
            (fun y => connJet Γ X.δ N X.k (X.map.logAt b A) w y i)) := by
      intro w hw hs d i
      have e : X.k - w.length = (X.k - (w.length + 1)) + 1 := by omega
      have h := hs i
      rw [e] at h
      have H := h.2 d
      unfold weakStep
      rw [dif_pos H]
      exact H.choose_spec
    have jet : ∀ w : List (Fin 2), w.length ≤ X.k → ∀ i,
        WeightedSob X.δ N (X.k - w.length)
          (fun y => connJet Γ X.δ N X.k (X.map.logAt b A) w y i) := by
      intro w
      induction w with
      | nil => intro _ i; exact base i
      | cons d w ih =>
        intro hw i
        simp only [List.length_cons] at hw ⊢
        have hs := ih (by omega)
        have h1 := (spec w (by omega) hs d i).2
        have h2 := corr (X.k - (w.length + 1)) (if d = 0 then 1 else 0)
          (connJet Γ X.δ N X.k (X.map.logAt b A) w) (fun j => sob_le (by omega) (hs j)) i
        have e : (fun y => connJet Γ X.δ N X.k (X.map.logAt b A) (d :: w) y i) =
            weakStep X.δ N (X.k - (w.length + 1)) d
              (fun y => connJet Γ X.δ N X.k (X.map.logAt b A) w y i) +
            fun y => ∑ j, ((if d = 0 then (1 : ℝ) else 0) * Γ.coeff (y 0 : FloerTime) i j) *
              connJet Γ X.δ N X.k (X.map.logAt b A) w y j := by
          funext y
          simp only [connJet, Pi.add_apply]
          congr 1
          split_ifs <;> simp [Matrix.mulVec, dotProduct]
        rw [e]
        exact sob_add _ _ _ h1 h2
    refine ⟨connJet Γ X.δ N X.k (X.map.logAt b A), rfl,
      fun w hw i => sob_l2 _ _ (jet w hw i), fun w hw d i => ?_⟩
    have h := (spec w hw (jet w hw.le) d i).1
    have e : (fun y => connJet Γ X.δ N X.k (X.map.logAt b A) (d :: w) y i -
          if d = 0 then (Γ.coeff (y 0 : FloerTime)).mulVec
            (connJet Γ X.δ N X.k (X.map.logAt b A) w y) i else 0) =
        weakStep X.δ N (X.k - (w.length + 1)) d
          (fun y => connJet Γ X.δ N X.k (X.map.logAt b A) w y i) := by
      funext y
      simp only [connJet, add_sub_cancel_right]
    rw [e]
    exact h
  · rintro ⟨F, hF0, hL, hD⟩
    have all : ∀ (m : ℕ) (w : List (Fin 2)), w.length + m ≤ X.k → ∀ i,
        WeightedSob X.δ N m (fun y => F w y i) := by
      intro m
      induction m with
      | zero => intro w hw i; exact hL w (by omega) i
      | succ m ih =>
        intro w hw i
        refine ⟨hL w (by omega) i, fun d => ⟨_, hD w (by omega) d i, ?_⟩⟩
        have h1 := ih (d :: w) (by simp only [List.length_cons]; omega) i
        have h2 := corr m (-(if d = 0 then 1 else 0)) (F w) (fun j => ih w (by omega) j) i
        have e : (fun y => F (d :: w) y i -
              if d = 0 then (Γ.coeff (y 0 : FloerTime)).mulVec (F w y) i else 0) =
            (fun y => F (d :: w) y i) + fun y =>
              ∑ j, (-(if d = 0 then (1 : ℝ) else 0) * Γ.coeff (y 0 : FloerTime) i j) *
                F w y j := by
          funext y
          simp only [Pi.add_apply]
          split_ifs <;>
            simp [Matrix.mulVec, dotProduct, Finset.sum_neg_distrib, sub_eq_add_neg]
        rw [e]
        exact sob_add _ _ _ h1 h2
    have base : ∀ i, WeightedSob X.δ N X.k (fun y => X.map.logAt b A y i) := fun i => by
      have h := all X.k [] (by simp) i
      rwa [hF0] at h
    have ex : ∀ (i : Fin A.n) (ab : ℕ × ℕ), ∃ g : PlaneCoord → ℝ,
        ab ∈ chartMultiIndices X.k →
          chartWeakDerivMulti (endStrip N) ab (fun y => X.map.logAt b A y i) g ∧
            WeightedL2 X.δ N g := by
      intro i ab
      by_cases h : ab ∈ chartMultiIndices X.k
      · have hab : ab.1 + ab.2 ≤ X.k := indices_mem.mp h
        obtain ⟨g, hw, hg⟩ := sob_word (base i)
          (List.replicate ab.1 0 ++ List.replicate ab.2 1) (by simpa using hab)
        refine ⟨g, fun _ => ⟨?_, sob_l2 _ _ hg⟩⟩
        simpa only [chartWeakDerivMulti, chartDirectionWord, List.map_append,
          List.map_replicate] using hw
      · exact ⟨0, fun h' => absurd h' h⟩
    choose G hG using ex
    refine ⟨hin, G, fun i ab hab => ⟨(hG i ab hab).1, (hG i ab hab).2.1, (hG i ab hab).2.2.1⟩, ?_⟩
    exact ENNReal.sum_lt_top.mpr fun i _ =>
      ENNReal.sum_lt_top.mpr fun ab hab => (hG i ab hab).2.2.2

end ImplicitAtlas.Impl.Full.XP.TerminalAnalysis.RecoveredFredholm.FloerEndMap
end
