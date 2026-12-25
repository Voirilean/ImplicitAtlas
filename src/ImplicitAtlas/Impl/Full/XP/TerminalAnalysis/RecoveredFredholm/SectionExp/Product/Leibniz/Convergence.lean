import Mathlib
import ImplicitAtlas.Specs.Full.EL.NormalizedSobolev
import ImplicitAtlas.Impl.Full.EL.SobolevChartEmbedding.Mollifier
import ImplicitAtlas.Impl.Full.XP.TerminalAnalysis.RecoveredFredholm.SectionExp.Product.Hoelder.Basic

/-!
# Strong `L^p` convergence of products of mollifications (Pardon B.1.6, Adams–Fournier 4.39)

Each factor `h i` lies in `L^p ∩ L^{q i}` with `q i ≥ p` (possibly `∞`) and `∑ 1 / q i = 1 / p`.
The factors with finite exponent converge in `L^{q i}`, so their product converges in `L^p`.
The factors with `q i = ∞` are uniformly bounded and converge in `L^p`; the product of the finite
factors is a fixed `L^p` function, and truncating it gives the convergence of the whole product.
-/

noncomputable section
open MeasureTheory Filter
open scoped ENNReal NNReal Topology
open ImplicitAtlas.Full.EL
open ImplicitAtlas.Full.EL.Impl.SobolevChartEmbedding.Mollifier

namespace ImplicitAtlas.Impl.Full.XP.TerminalAnalysis.RecoveredFredholm.SectionExp.Product.Leibniz

open ImplicitAtlas.Impl.Full.XP.TerminalAnalysis.RecoveredFredholm.SectionExp.Product.Hoelder
  (eLpNorm_prod_le)

variable {m : ℕ}

/-- The `j`-th term of the telescoping decomposition of `∏ a - ∏ b`. -/
def telFactor (a b : Fin m → PlaneCoord → ℝ) (j i : Fin m) (y : PlaneCoord) : ℝ :=
  if i < j then a i y else if i = j then a i y - b i y else b i y

theorem tel_sum (a b : Fin m → PlaneCoord → ℝ) (y : PlaneCoord) :
    (∑ j, ∏ i, telFactor a b j i y) = (∏ i, a i y) - ∏ i, b i y := by
  let P : ℕ → ℝ := fun n => ∏ i : Fin m, if i.val < n then a i y else b i y
  have step : ∀ j : Fin m, (∏ i, telFactor a b j i y) = P (j.val + 1) - P j.val := by
    intro j
    have h1 : ∀ i ∈ Finset.univ.erase j, (if i.val < j.val + 1 then a i y else b i y) =
        telFactor a b j i y := by
      intro i hi
      have hij : i ≠ j := Finset.ne_of_mem_erase hi
      have hv : i.val ≠ j.val := fun h => hij (Fin.ext h)
      unfold telFactor
      by_cases h : i < j
      · have : i.val < j.val := h
        rw [if_pos h, if_pos (by omega)]
      · have : ¬ i.val < j.val := h
        rw [if_neg h, if_neg hij, if_neg (by omega)]
    have h2 : ∀ i ∈ Finset.univ.erase j, (if i.val < j.val then a i y else b i y) =
        telFactor a b j i y := by
      intro i hi
      have hij : i ≠ j := Finset.ne_of_mem_erase hi
      unfold telFactor
      by_cases h : i < j
      · have : i.val < j.val := h
        rw [if_pos h, if_pos this]
      · have : ¬ i.val < j.val := h
        rw [if_neg h, if_neg hij, if_neg this]
    have e1 : P (j.val + 1) = a j y * ∏ i ∈ Finset.univ.erase j, telFactor a b j i y := by
      simp only [P]
      rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ j), if_pos (by omega),
        Finset.prod_congr rfl h1]
    have e2 : P j.val = b j y * ∏ i ∈ Finset.univ.erase j, telFactor a b j i y := by
      simp only [P]
      rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ j), if_neg (by omega),
        Finset.prod_congr rfl h2]
    rw [e1, e2, ← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ j), ← sub_mul]
    congr 1
    unfold telFactor
    rw [if_neg (lt_irrefl j), if_pos rfl]
  simp only [step]
  rw [Fin.sum_univ_eq_sum_range (fun n => P (n + 1) - P n) m, Finset.sum_range_sub]
  congr 1
  exact Finset.prod_congr rfl fun i _ => if_pos i.isLt

theorem telFactor_measurable {μ : Measure PlaneCoord} {a b : Fin m → PlaneCoord → ℝ}
    (ha : ∀ i, AEStronglyMeasurable (a i) μ) (hb : ∀ i, AEStronglyMeasurable (b i) μ)
    (j i : Fin m) : AEStronglyMeasurable (telFactor a b j i) μ := by
  unfold telFactor
  split_ifs
  · exact ha i
  · exact (ha i).sub (hb i)
  · exact hb i

/-- A single telescoping term tends to zero when the other factors stay bounded. -/
theorem term_tendsto {μ : Measure PlaneCoord} (V : Set PlaneCoord) (hμ : μ = volume.restrict V)
    (p : ℝ≥0∞) (hp : 1 ≤ p) (j : Fin m) (r : Fin m → ℝ≥0∞) (hr : ∀ i, 1 ≤ r i)
    (hrs : ∑ i, 1 / (r i).toReal = 1 / p.toReal) (a : ℝ → Fin m → PlaneCoord → ℝ)
    (b : Fin m → PlaneCoord → ℝ) (C : Fin m → ℝ≥0∞) (hC : ∀ i, C i ≠ ∞)
    (hother : ∀ᶠ ε in 𝓝[>] (0 : ℝ), ∀ i, i ≠ j →
      (Memℒp (a ε i) (r i) μ ∧ eLpNorm (a ε i) (r i) μ ≤ C i) ∧
        (Memℒp (b i) (r i) μ ∧ eLpNorm (b i) (r i) μ ≤ C i))
    (hj : ∀ᶠ ε in 𝓝[>] (0 : ℝ), Memℒp (fun y => a ε j y - b j y) (r j) μ)
    (hd : Tendsto (fun ε => eLpNorm (fun y => a ε j y - b j y) (r j) μ) (𝓝[>] 0) (𝓝 0)) :
    Tendsto (fun ε => eLpNorm (fun y => ∏ i, telFactor (a ε) b j i y) p μ) (𝓝[>] 0) (𝓝 0) := by
  set K : ℝ≥0∞ := ∏ i ∈ Finset.univ.erase j, C i with hK
  have hKtop : K ≠ ∞ := (ENNReal.prod_lt_top fun i _ => (hC i).lt_top).ne
  have hlim : Tendsto (fun ε => K * eLpNorm (fun y => a ε j y - b j y) (r j) μ)
      (𝓝[>] 0) (𝓝 0) := by
    have := ENNReal.Tendsto.const_mul (a := K) hd (Or.inr hKtop)
    rwa [mul_zero] at this
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hlim
    (Eventually.of_forall fun _ => bot_le) ?_
  filter_upwards [hother, hj] with ε ho hje
  have hmem : ∀ i, Memℒp (telFactor (a ε) b j i) (r i) μ := by
    intro i
    by_cases hij : i = j
    · subst hij
      have : telFactor (a ε) b i i = fun y => a ε i y - b i y := by
        funext y
        rw [telFactor, if_neg (lt_irrefl i), if_pos rfl]
      rw [this]
      exact hje
    · unfold telFactor
      split_ifs
      exacts [(ho i hij).1.1, (ho i hij).2.1]
  have hH : eLpNorm (fun y => ∏ i, telFactor (a ε) b j i y) p μ ≤
      ∏ i, eLpNorm (telFactor (a ε) b j i) (r i) μ := by
    subst hμ
    exact eLpNorm_prod_le m V p hp r hr hrs _ hmem
  refine hH.trans ?_
  rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ j), mul_comm K]
  refine mul_le_mul' (le_of_eq ?_) (Finset.prod_le_prod' fun i hi => ?_)
  · refine congrArg (fun f => eLpNorm f (r j) μ) ?_
    funext y
    rw [telFactor, if_neg (lt_irrefl j), if_pos rfl]
  · have hij : i ≠ j := Finset.ne_of_mem_erase hi
    by_cases h : i < j
    · have : telFactor (a ε) b j i = a ε i := by
        funext y
        rw [telFactor, if_pos h]
      rw [this]
      exact (ho i hij).1.2
    · have : telFactor (a ε) b j i = b i := by
        funext y
        rw [telFactor, if_neg h, if_neg hij]
      rw [this]
      exact (ho i hij).2.2

/-- If every telescoping term tends to zero, so does the difference of the products. -/
theorem prod_tendsto_of_terms {μ : Measure PlaneCoord} (p : ℝ≥0∞) (hp : 1 ≤ p)
    (a : ℝ → Fin m → PlaneCoord → ℝ) (b : Fin m → PlaneCoord → ℝ)
    (ha : ∀ᶠ ε in 𝓝[>] (0 : ℝ), ∀ i, AEStronglyMeasurable (a ε i) μ)
    (hb : ∀ i, AEStronglyMeasurable (b i) μ)
    (h : ∀ j, Tendsto (fun ε => eLpNorm (fun y => ∏ i, telFactor (a ε) b j i y) p μ)
      (𝓝[>] 0) (𝓝 0)) :
    Tendsto (fun ε => eLpNorm (fun y => (∏ i, a ε i y) - ∏ i, b i y) p μ) (𝓝[>] 0) (𝓝 0) := by
  have hs : Tendsto (fun ε => ∑ j, eLpNorm (fun y => ∏ i, telFactor (a ε) b j i y) p μ)
      (𝓝[>] 0) (𝓝 0) := by
    have := tendsto_finset_sum Finset.univ fun j _ => h j
    rwa [Finset.sum_const_zero] at this
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hs
    (Eventually.of_forall fun _ => bot_le) ?_
  filter_upwards [ha] with ε hae
  have e : (fun y => (∏ i, a ε i y) - ∏ i, b i y) =
      ∑ j, fun y => ∏ i, telFactor (a ε) b j i y := by
    funext y
    rw [Finset.sum_apply, tel_sum]
  rw [e]
  exact eLpNorm_sum_le (fun j _ => Finset.aestronglyMeasurable_prod' Finset.univ
    (fun i _ => telFactor_measurable hae hb j i) |>.congr
      (Eventually.of_forall fun y => by simp)) hp

/-- A fixed `L^p` function times a uniformly bounded sequence tending to zero in `L^p`. -/
theorem mul_tendsto_zero {μ : Measure PlaneCoord} (p : ℝ≥0∞) (hp : 1 ≤ p) (hpt : p ≠ ∞)
    (F : PlaneCoord → ℝ) (hF : Memℒp F p μ) (G : ℝ → PlaneCoord → ℝ) (K : ℝ) (hK : 0 ≤ K)
    (hG : ∀ᶠ ε in 𝓝[>] (0 : ℝ), AEStronglyMeasurable (G ε) μ ∧ ∀ᵐ y ∂μ, ‖G ε y‖ ≤ K)
    (hlim : Tendsto (fun ε => eLpNorm (G ε) p μ) (𝓝[>] 0) (𝓝 0)) :
    Tendsto (fun ε => eLpNorm (fun y => F y * G ε y) p μ) (𝓝[>] 0) (𝓝 0) := by
  rw [ENNReal.tendsto_nhds_zero]
  intro δ hδ
  by_cases hδt : δ = ∞
  · exact Eventually.of_forall fun _ => hδt ▸ le_top
  have hδr : 0 < δ.toReal := ENNReal.toReal_pos hδ.ne' hδt
  set F' := hF.1.mk F with hF'
  have hFF' : F =ᵐ[μ] F' := hF.1.ae_eq_mk
  have hF'm : StronglyMeasurable F' := hF.1.stronglyMeasurable_mk
  have hF'p : Memℒp F' p μ := hF.ae_eq hFF'
  obtain ⟨M, hM, htail⟩ := hF'p.eLpNorm_indicator_norm_ge_pos_le hF'm
    (ε := δ.toReal / (2 * (K + 1))) (by positivity)
  set S : Set PlaneCoord := {x | M ≤ ‖F' x‖₊} with hS
  have hsmall : ∀ᶠ ε in 𝓝[>] (0 : ℝ),
      eLpNorm (G ε) p μ ≤ ENNReal.ofReal (δ.toReal / (2 * (M + 1))) :=
    ENNReal.tendsto_nhds_zero.mp hlim _ (ENNReal.ofReal_pos.mpr (by positivity))
  filter_upwards [hG, hsmall] with ε hGε hGs
  have hbound : ∀ᵐ y ∂μ, ‖F y * G ε y‖ ≤ ‖(M : ℝ) * ‖G ε y‖ + K * ‖S.indicator F' y‖‖ := by
    filter_upwards [hFF', hGε.2] with y hy hGy
    have h0 : 0 ≤ (M : ℝ) * ‖G ε y‖ + K * ‖S.indicator F' y‖ :=
      add_nonneg (mul_nonneg hM.le (norm_nonneg _)) (mul_nonneg hK (norm_nonneg _))
    rw [Real.norm_of_nonneg h0, norm_mul, hy]
    by_cases hyS : y ∈ S
    · rw [Set.indicator_of_mem hyS]
      have h1 : ‖F' y‖ * ‖G ε y‖ ≤ K * ‖F' y‖ := by
        rw [mul_comm K]
        exact mul_le_mul_of_nonneg_left hGy (norm_nonneg _)
      exact h1.trans (le_add_of_nonneg_left (mul_nonneg hM.le (norm_nonneg _)))
    · have hlt : ‖F' y‖ ≤ M := by
        have : ¬ M ≤ ‖F' y‖₊ := hyS
        exact_mod_cast (not_le.mp this).le
      rw [Set.indicator_of_not_mem hyS, norm_zero, mul_zero, add_zero]
      exact mul_le_mul_of_nonneg_right hlt (norm_nonneg _)
  refine (eLpNorm_mono_ae hbound).trans ?_
  have hSm : MeasurableSet S :=
    measurableSet_le measurable_const hF'm.measurable.nnnorm.coe_nnreal_real
  have m1 : AEStronglyMeasurable (fun y => (M : ℝ) * ‖G ε y‖) μ := hGε.1.norm.const_mul _
  have m2 : AEStronglyMeasurable (fun y => K * ‖S.indicator F' y‖) μ :=
    ((hF'm.indicator hSm).norm.aestronglyMeasurable).const_mul _
  have n1 : eLpNorm (fun y => (M : ℝ) * ‖G ε y‖) p μ ≤
      ENNReal.ofReal M * eLpNorm (G ε) p μ := by
    refine eLpNorm_le_mul_eLpNorm_of_ae_le_mul (Eventually.of_forall fun y => le_of_eq ?_) p
    rw [norm_mul, norm_norm, Real.norm_of_nonneg hM.le]
  have n2 : eLpNorm (fun y => K * ‖S.indicator F' y‖) p μ ≤
      ENNReal.ofReal K * eLpNorm (S.indicator F') p μ := by
    refine eLpNorm_le_mul_eLpNorm_of_ae_le_mul (Eventually.of_forall fun y => le_of_eq ?_) p
    rw [norm_mul, norm_norm, Real.norm_of_nonneg hK]
  have half : ∀ A : ℝ, 0 ≤ A → A * (δ.toReal / (2 * (A + 1))) ≤ δ.toReal / 2 := by
    intro A hA
    rw [mul_div_assoc', div_le_div_iff₀ (by positivity) (by norm_num)]
    nlinarith
  calc eLpNorm (fun y => (M : ℝ) * ‖G ε y‖ + K * ‖S.indicator F' y‖) p μ
      ≤ eLpNorm (fun y => (M : ℝ) * ‖G ε y‖) p μ +
        eLpNorm (fun y => K * ‖S.indicator F' y‖) p μ := eLpNorm_add_le m1 m2 hp
    _ ≤ ENNReal.ofReal M * ENNReal.ofReal (δ.toReal / (2 * (M + 1))) +
        ENNReal.ofReal K * ENNReal.ofReal (δ.toReal / (2 * (K + 1))) :=
      add_le_add (n1.trans (mul_le_mul_left' hGs _)) (n2.trans (mul_le_mul_left' htail _))
    _ ≤ ENNReal.ofReal (δ.toReal / 2) + ENNReal.ofReal (δ.toReal / 2) := by
      refine add_le_add ?_ ?_
      · rw [← ENNReal.ofReal_mul hM.le]
        exact ENNReal.ofReal_le_ofReal (half M hM.le)
      · rw [← ENNReal.ofReal_mul hK]
        exact ENNReal.ofReal_le_ofReal (half K hK)
    _ = δ := by
      rw [← ENNReal.ofReal_add (by positivity) (by positivity), add_halves,
        ENNReal.ofReal_toReal hδt]

theorem mollify_bound {V : Set PlaneCoord} (hV : IsOpen V) {ε : ℝ} (hε : 0 < ε) {p s : ℝ≥0∞}
    (hp : 1 ≤ p) (hs : 1 ≤ s) {g : PlaneCoord → ℝ} (hgp : Memℒp g p (volume.restrict V))
    (hgs : Memℒp g s (volume.restrict V)) :
    Memℒp (mollify V ε g) s (volume.restrict V) ∧
      eLpNorm (mollify V ε g) s (volume.restrict V) ≤ eLpNorm g s (volume.restrict V) := by
  have hloc : LocallyIntegrableOn g V volume :=
    locallyIntegrableOn_of_locallyIntegrable_restrict (hgp.locallyIntegrable hp)
  have hc : Continuous (mollify V ε g) := (mollify_contDiff V hV ε hε g hloc 0).continuous
  have hle : eLpNorm (mollify V ε g) s (volume.restrict V) ≤ eLpNorm g s (volume.restrict V) :=
    (eLpNorm_mono_measure _ Measure.restrict_le_self).trans
      (mollify_eLpNorm_le V hV ε hε s hs g hgs)
  exact ⟨⟨hc.aestronglyMeasurable, hle.trans_lt hgs.2⟩, hle⟩

theorem one_top (μ : Measure PlaneCoord) :
    Memℒp (fun _ => (1 : ℝ)) ∞ μ ∧ eLpNorm (fun _ => (1 : ℝ)) ∞ μ ≤ 1 := by
  refine ⟨memℒp_top_const 1, ?_⟩
  rw [eLpNorm_exponent_top]
  have := eLpNormEssSup_le_of_ae_bound (μ := μ) (f := fun _ => (1 : ℝ)) (C := 1)
    (Eventually.of_forall fun _ => by simp)
  simpa using this

theorem ae_bound_of_top {μ : Measure PlaneCoord} {f : PlaneCoord → ℝ} {c : ℝ≥0∞} (hc : c ≠ ∞)
    (h : eLpNorm f ∞ μ ≤ c) : ∀ᵐ y ∂μ, ‖f y‖ ≤ c.toReal := by
  rw [eLpNorm_exponent_top] at h
  filter_upwards [ae_le_eLpNormEssSup (f := f) (μ := μ)] with y hy
  have := ENNReal.toReal_mono hc (hy.trans h)
  simpa using this

/-- Products of mollifications converge strongly in `L^p`. -/
theorem mollifiedProductTendsto (V : Set PlaneCoord) (hV : IsOpen V) (m : ℕ) (p : ℝ≥0∞)
    (hp : IsSobolevExponent p) (q : Fin m → ℝ≥0∞) (hq : ∀ i : Fin m, p ≤ q i)
    (hs : ∑ i, 1 / (q i).toReal = 1 / p.toReal) (h : Fin m → PlaneCoord → ℝ)
    (hpMem : ∀ i, Memℒp (h i) p (volume.restrict V))
    (hqMem : ∀ i, Memℒp (h i) (q i) (volume.restrict V)) :
    Tendsto (fun ε : ℝ => eLpNorm (fun y => (∏ i, mollify V ε (h i) y) - ∏ i, h i y) p
      (volume.restrict V)) (𝓝[>] 0) (𝓝 0) := by
  set μ := volume.restrict V with hμ
  have hp1 : 1 ≤ p := hp.1.le
  have hpt : p ≠ ∞ := hp.2.ne
  have hq1 : ∀ i, 1 ≤ q i := fun i => hp1.trans (hq i)
  have pos : ∀ᶠ ε in 𝓝[>] (0 : ℝ), 0 < ε := eventually_mem_nhdsWithin
  -- the factors with finite exponent
  set a : ℝ → Fin m → PlaneCoord → ℝ := fun ε i =>
    if q i = ∞ then fun _ => 1 else mollify V ε (h i) with ha
  set b : Fin m → PlaneCoord → ℝ := fun i => if q i = ∞ then fun _ => 1 else h i with hb
  -- the factors with infinite exponent
  set a' : ℝ → Fin m → PlaneCoord → ℝ := fun ε i =>
    if q i = ∞ then mollify V ε (h i) else fun _ => 1 with ha'
  set b' : Fin m → PlaneCoord → ℝ := fun i => if q i = ∞ then h i else fun _ => 1 with hb'
  set C : Fin m → ℝ≥0∞ := fun i => if q i = ∞ then 1 else eLpNorm (h i) (q i) μ with hC
  set C' : Fin m → ℝ≥0∞ := fun i => if q i = ∞ then eLpNorm (h i) ∞ μ else 1 with hC'
  have hCt : ∀ i, C i ≠ ∞ := fun i => by
    simp only [hC]
    split_ifs
    exacts [ENNReal.one_ne_top, (hqMem i).2.ne]
  have hC't : ∀ i, C' i ≠ ∞ := fun i => by
    simp only [hC']
    split_ifs with hi
    · have := (hqMem i).2
      rw [hi] at this
      exact this.ne
    · exact ENNReal.one_ne_top
  have abound : ∀ ε, 0 < ε → ∀ i,
      (Memℒp (a ε i) (q i) μ ∧ eLpNorm (a ε i) (q i) μ ≤ C i) := by
    intro ε hε i
    simp only [ha, hC]
    split_ifs with hi
    · rw [hi]
      exact one_top μ
    · exact mollify_bound hV hε hp1 (hq1 i) (hpMem i) (hqMem i)
  have bbound : ∀ i, Memℒp (b i) (q i) μ ∧ eLpNorm (b i) (q i) μ ≤ C i := by
    intro i
    simp only [hb, hC]
    split_ifs with hi
    · rw [hi]
      exact one_top μ
    · exact ⟨hqMem i, le_rfl⟩
  have a'bound : ∀ ε, 0 < ε → ∀ i,
      (Memℒp (a' ε i) ∞ μ ∧ eLpNorm (a' ε i) ∞ μ ≤ C' i) := by
    intro ε hε i
    simp only [ha', hC']
    split_ifs with hi
    · have hm := hqMem i
      rw [hi] at hm
      exact mollify_bound hV hε hp1 le_top (hpMem i) hm
    · exact one_top μ
  have b'bound : ∀ i, Memℒp (b' i) ∞ μ ∧ eLpNorm (b' i) ∞ μ ≤ C' i := by
    intro i
    simp only [hb', hC']
    split_ifs with hi
    · have hm := hqMem i
      rw [hi] at hm
      exact ⟨hm, le_rfl⟩
    · exact one_top μ
  -- convergence of the finite product
  have hF : Tendsto (fun ε => eLpNorm (fun y => (∏ i, a ε i y) - ∏ i, b i y) p μ)
      (𝓝[>] 0) (𝓝 0) := by
    refine prod_tendsto_of_terms p hp1 a b (pos.mono fun ε hε i => (abound ε hε i).1.1)
      (fun i => (bbound i).1.1) fun j => ?_
    refine term_tendsto V hμ p hp1 j q hq1 hs a b C hCt
      (pos.mono fun ε hε i _ => ⟨abound ε hε i, bbound i⟩)
      (pos.mono fun ε hε => (abound ε hε j).1.sub (bbound j).1) ?_
    by_cases hj : q j = ∞
    · have : ∀ ε, (fun y => a ε j y - b j y) = fun _ => 0 := fun ε => by
        funext y
        simp only [ha, hb, if_pos hj, sub_self]
      simp only [this, eLpNorm_zero']
      exact tendsto_const_nhds
    · have : ∀ ε, (fun y => a ε j y - b j y) = fun y => mollify V ε (h j) y - h j y := fun ε => by
        funext y
        simp only [ha, hb, if_neg hj]
      simp only [this]
      exact mollify_tendsto_eLpNorm V hV (q j)
        ⟨lt_of_lt_of_le hp.1 (hq j), lt_top_iff_ne_top.mpr hj⟩ (h j) (hqMem j)
  -- convergence of the bounded product
  have hGd : Tendsto (fun ε => eLpNorm (fun y => (∏ i, a' ε i y) - ∏ i, b' i y) p μ)
      (𝓝[>] 0) (𝓝 0) := by
    refine prod_tendsto_of_terms p hp1 a' b' (pos.mono fun ε hε i => (a'bound ε hε i).1.1)
      (fun i => (b'bound i).1.1) fun j => ?_
    by_cases hj : q j = ∞
    · set r : Fin m → ℝ≥0∞ := fun i => if i = j then p else ∞ with hr
      have hr1 : ∀ i, 1 ≤ r i := fun i => by
        simp only [hr]
        split_ifs
        exacts [hp1, le_top]
      have hrs : ∑ i, 1 / (r i).toReal = 1 / p.toReal := by
        rw [Finset.sum_eq_single j]
        · simp only [hr, if_true]
        · intro i _ hi
          simp only [hr, if_neg hi, ENNReal.top_toReal, div_zero]
        · exact fun h => (h (Finset.mem_univ j)).elim
      have hrj : r j = p := if_pos rfl
      have hri : ∀ i, i ≠ j → r i = ∞ := fun i hi => if_neg hi
      have ea : ∀ ε, a' ε j = mollify V ε (h j) := fun ε => by simp only [ha', if_pos hj]
      have eb : b' j = h j := by simp only [hb', if_pos hj]
      have mj : ∀ ε, 0 < ε → Memℒp (fun y => a' ε j y - b' j y) (r j) μ := fun ε hε => by
        rw [ea, eb, hrj]
        exact (mollify_bound hV hε hp1 hp1 (hpMem j) (hpMem j)).1.sub (hpMem j)
      refine term_tendsto V hμ p hp1 j r hr1 hrs a' b' C' hC't
        (pos.mono fun ε hε i hi => by rw [hri i hi]; exact ⟨a'bound ε hε i, b'bound i⟩)
        (pos.mono mj) ?_
      have : ∀ ε, (fun y => a' ε j y - b' j y) = fun y => mollify V ε (h j) y - h j y :=
        fun ε => by rw [ea, eb]
      simp only [this, hrj]
      exact mollify_tendsto_eLpNorm V hV p hp (h j) (hpMem j)
    · have : ∀ ε, (fun y => ∏ i, telFactor (a' ε) b' j i y) = fun _ => 0 := fun ε => by
        funext y
        refine Finset.prod_eq_zero (Finset.mem_univ j) ?_
        rw [telFactor, if_neg (lt_irrefl j), if_pos rfl]
        simp only [ha', hb', if_neg hj, sub_self]
      simp only [this, eLpNorm_zero']
      exact tendsto_const_nhds
  -- the uniform bound of the bounded product
  set K : ℝ := ∏ i, (C' i).toReal with hK
  have hK0 : 0 ≤ K := Finset.prod_nonneg fun i _ => ENNReal.toReal_nonneg
  have prodB : ∀ f : Fin m → PlaneCoord → ℝ, (∀ i, eLpNorm (f i) ∞ μ ≤ C' i) →
      ∀ᵐ y ∂μ, ‖∏ i, f i y‖ ≤ K := by
    intro f hf
    have := ae_all_iff.mpr fun i => ae_bound_of_top (hC't i) (hf i)
    filter_upwards [this] with y hy
    rw [norm_prod]
    exact Finset.prod_le_prod (fun i _ => norm_nonneg _) fun i _ => hy i
  have meas : ∀ f : Fin m → PlaneCoord → ℝ, (∀ i, AEStronglyMeasurable (f i) μ) →
      AEStronglyMeasurable (fun y => ∏ i, f i y) μ := fun f hf =>
    (Finset.aestronglyMeasurable_prod' Finset.univ fun i _ => hf i).congr
      (Eventually.of_forall fun y => by simp)
  -- the fixed finite product
  set F : PlaneCoord → ℝ := fun y => ∏ i, b i y with hFdef
  have hFp : Memℒp F p μ := by
    refine ⟨meas b fun i => (bbound i).1.1, ?_⟩
    refine (eLpNorm_prod_le m V p hp1 q hq1 hs b fun i => (bbound i).1).trans_lt ?_
    exact ENNReal.prod_lt_top fun i _ => (bbound i).1.2
  have hmul : Tendsto (fun ε => eLpNorm (fun y => F y * ((∏ i, a' ε i y) - ∏ i, b' i y)) p μ)
      (𝓝[>] 0) (𝓝 0) := by
    refine mul_tendsto_zero p hp1 hpt F hFp _ (K + K) (add_nonneg hK0 hK0) ?_ hGd
    filter_upwards [pos] with ε hε
    refine ⟨(meas _ fun i => (a'bound ε hε i).1.1).sub (meas _ fun i => (b'bound i).1.1), ?_⟩
    filter_upwards [prodB _ fun i => (a'bound ε hε i).2, prodB _ fun i => (b'bound i).2]
      with y h1 h2
    exact (norm_sub_le _ _).trans (add_le_add h1 h2)
  have h1 : Tendsto (fun ε => ENNReal.ofReal K *
      eLpNorm (fun y => (∏ i, a ε i y) - ∏ i, b i y) p μ) (𝓝[>] 0) (𝓝 0) := by
    have := ENNReal.Tendsto.const_mul (a := ENNReal.ofReal K) hF (Or.inr ENNReal.ofReal_ne_top)
    rwa [mul_zero] at this
  have hsum := h1.add hmul
  rw [add_zero] at hsum
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hsum
    (Eventually.of_forall fun _ => bot_le) ?_
  filter_upwards [pos] with ε hε
  have split : (fun y => (∏ i, mollify V ε (h i) y) - ∏ i, h i y) = fun y =>
      ((∏ i, a ε i y) - ∏ i, b i y) * (∏ i, a' ε i y) +
        F y * ((∏ i, a' ε i y) - ∏ i, b' i y) := by
    funext y
    have e1 : (∏ i, mollify V ε (h i) y) = (∏ i, a ε i y) * ∏ i, a' ε i y := by
      rw [← Finset.prod_mul_distrib]
      refine Finset.prod_congr rfl fun i _ => ?_
      simp only [ha, ha']
      split_ifs <;> simp
    have e2 : (∏ i, h i y) = (∏ i, b i y) * ∏ i, b' i y := by
      rw [← Finset.prod_mul_distrib]
      refine Finset.prod_congr rfl fun i _ => ?_
      simp only [hb, hb']
      split_ifs <;> simp
    rw [e1, e2, hFdef]
    ring
  have mF := meas (a ε) fun i => (abound ε hε i).1.1
  have mb := meas b fun i => (bbound i).1.1
  have mG := meas (a' ε) fun i => (a'bound ε hε i).1.1
  have mb' := meas b' fun i => (b'bound i).1.1
  rw [split]
  refine (eLpNorm_add_le ((mF.sub mb).mul mG) (mb.mul (mG.sub mb')) hp1).trans
    (add_le_add ?_ le_rfl)
  refine eLpNorm_le_mul_eLpNorm_of_ae_le_mul ?_ p
  filter_upwards [prodB _ fun i => (a'bound ε hε i).2] with y hy
  rw [Pi.mul_apply, norm_mul, mul_comm K]
  exact mul_le_mul_of_nonneg_left hy (norm_nonneg _)

end ImplicitAtlas.Impl.Full.XP.TerminalAnalysis.RecoveredFredholm.SectionExp.Product.Leibniz
