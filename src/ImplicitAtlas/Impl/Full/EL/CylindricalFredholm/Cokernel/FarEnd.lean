import ImplicitAtlas.Impl.Full.EL.CylindricalFredholm.Cokernel.Far

/-!
# Solving a target element far out on an end

The cut off solution of the limit operator on the cylinder, its error and the two estimates of the
error: smallness of the coefficient part and compactness of the cut off part
(Pardon, arXiv:1309.2370v6, B.5.2 and C.4).
-/

noncomputable section
namespace ImplicitAtlas.Impl.Full.EL.CylindricalFredholm.Cokernel
open ImplicitAtlas.Full.EL MeasureTheory Filter Set Matrix Metric KernelRange
open ImplicitAtlas.Impl.Full.EL.CylindricalFredholm.Realization.Op
open ImplicitAtlas.Impl.Full.XP.TerminalAnalysis.RecoveredFredholm.Elliptic.Normalization
  (extMem_idx extWd_congr)
open scoped ENNReal Topology ContDiff

variable {ι : Type} [Fintype ι] [DecidableEq ι]
variable {D : CylindricalEllipticData ι} {k : ℕ} {δb δm : ℝ}

/-! ### The two parts of the error -/

/-- The part of the error coming from the difference of the coefficients and their limit. -/
def farErr (D : CylindricalEllipticData ι) (e : D.E) (T κ : ℝ)
    (H : ι → ℕ × ℕ → PlaneCoord → ℝ) (y : PlaneCoord) : ι → ℝ := fun i =>
  ∑ j, (cut D e (T - 1) y *
        ((D.endData e).op.A y 1 i j - (D.endData e).limit.a₁ (y 0) i j) *
        (H j (0, 1) y - κ * H j (0, 0) y) +
      cut D e (T - 1) y * ((D.endData e).op.A y 0 i j - (D.endData e).limit.a₀ (y 0) i j) *
        H j (1, 0) y +
      cut D e (T - 1) y * ((D.endData e).op.B y i j - (D.endData e).limit.b (y 0) i j) *
        H j (0, 0) y)

/-- The part of the error coming from the derivative of the cut off. -/
def farComp (D : CylindricalEllipticData ι) (e : D.E) (T : ℝ) (u : PlaneCoord → ι → ℝ)
    (y : PlaneCoord) : ι → ℝ :=
  fderiv ℝ (cut D e (T - 1)) y (planeDir 1) • ((D.endData e).op.A y 1 *ᵥ u y)

theorem chart_sum {U : Set PlaneCoord} (hU : IsOpen U) {m : ℕ} {α : Type*} (s : Finset α)
    (f : α → PlaneCoord → ℝ) (hf : ∀ t ∈ s, IsChartSobolev U m 2 (f t)) :
    IsChartSobolev U m 2 (fun y => ∑ t ∈ s, f t y) ∧
      chartSobolevNorm U m 2 (fun y => ∑ t ∈ s, f t y) ≤
        (chartMultiIndices m).card * ∑ t ∈ s, chartSobolevNorm U m 2 (f t) := by
  classical
  have hex : ∀ t ∈ s, ∃ G, HasChartWeakJet U m 2 (f t) G := hf
  choose! G hG using hex
  have hj : HasChartWeakJet U m 2 (fun y => ∑ t ∈ s, f t y)
      (fun ab y => ∑ t ∈ s, G t ab y) := fun ab hab =>
    ⟨IsWordJet.sum hU s f G (fun t ht ab hab => (hG t ht ab hab).1) ab hab,
      memℒp_finset_sum _ fun t ht => (hG t ht ab hab).2⟩
  refine ⟨⟨_, hj⟩, (cnorm_le_sum hU hj).trans ?_⟩
  have h1 : ∀ ab ∈ chartMultiIndices m,
      (eLpNorm (fun y => ∑ t ∈ s, G t ab y) 2 (volume.restrict U)).toReal ≤
        ∑ t ∈ s, chartSobolevNorm U m 2 (f t) := by
    intro ab hab
    have h2 : ∀ t ∈ s, Memℒp (G t ab) 2 (volume.restrict U) := fun t ht => (hG t ht ab hab).2
    have h3 := lp_le_sum s (fun t => G t ab) (volume.restrict U) h2 zero_le_one
      (E := fun y => ∑ t ∈ s, G t ab y) (memℒp_finset_sum _ h2).1
      (Eventually.of_forall fun y => by
        rw [one_mul]
        exact Finset.abs_sum_le_sum_abs _ _)
    refine h3.2.trans ?_
    rw [one_mul]
    exact Finset.sum_le_sum fun t ht =>
      (le_cnorm hU (hf t ht) (fun cd hcd => (hG t ht cd hcd).1) hab).2
  refine (Finset.sum_le_sum h1).trans (le_of_eq ?_)
  rw [Finset.sum_const, nsmul_eq_mul]

/-! ### Smallness far out -/

set_option maxHeartbeats 1000000 in
theorem farErr_small (hD : D.Admissible k δb δm) (e : D.E) (κ MH : ℝ) (ε : ℝ) (hε : 0 < ε) :
    ∃ R : ℝ, ∀ T : ℝ, R ≤ T → ∀ u : PlaneCoord → ι → ℝ, (∀ y, u (y + planeDir 0) = u y) →
      ∀ H : ι → ℕ × ℕ → PlaneCoord → ℝ, (∀ i, IsWordJet univ k (fun y => u y i) (H i)) →
      (∀ i, ∀ ab ∈ chartMultiIndices k, Memℒp (H i ab) 2 (volume.restrict strip01) ∧
        (eLpNorm (H i ab) 2 (volume.restrict strip01)).toReal ≤ MH) →
      IsEndSobolevVec (D.endData e).region (k - 1) (farErr D e T κ H) ∧
        endSobolevNormVec (D.endData e).region (k - 1) (farErr D e T κ H) ≤ ε := by
  classical
  have hk6 : 6 ≤ k := hD.order
  have hen := hD.ends e
  set en := D.endData e with hen_def
  set L := en.limit with hL
  set S : Set PlaneCoord := en.region.strip with hS
  have hSo : IsOpen S := en.region.isOpen_strip
  have hext : S ⊆ en.extStrip :=
    ImplicitAtlas.Impl.Full.EL.CylindricalFredholm.Bounded.strip_subset_extStrip e
  obtain ⟨K, hK0, hK⟩ := cut_bound (D := D) (k - 1)
  set I : Finset (ℕ × ℕ) := chartMultiIndices (k - 1) with hI
  set J : Finset (ι × (ℕ × ℕ)) := Finset.univ ×ˢ chartMultiIndices k with hJ
  set K2 : ℝ := 2 ^ (k - 1) * (2 ^ (k - 1) * K) * I.card * (3 + |κ|) with hK2
  have K20 : 0 ≤ K2 :=
    mul_nonneg (mul_nonneg (mul_nonneg (pow_nonneg zero_le_two _)
      (mul_nonneg (pow_nonneg zero_le_two _) hK0)) (Nat.cast_nonneg _))
      (add_nonneg zero_le_three (abs_nonneg _))
  set C4 : ℝ := Fintype.card ι * (I.card * (K2 * (J.card * max MH 0))) with hC4
  have C40 : 0 ≤ C4 :=
    mul_nonneg (Nat.cast_nonneg _) (mul_nonneg (Nat.cast_nonneg _)
      (mul_nonneg K20 (mul_nonneg (Nat.cast_nonneg _) (le_max_right _ _))))
  set ε1 : ℝ := ε / (C4 + 1) with hε1
  have ε10 : 0 < ε1 := div_pos hε (add_pos_of_nonneg_of_pos C40 one_pos)
  -- the coefficient differences are small far out
  set δ : Fin 3 → ι → ι → PlaneCoord → ℝ := fun p i j y =>
    if p = 0 then en.op.A y 1 i j - L.a₁ (y 0) i j
    else if p = 1 then en.op.A y 0 i j - L.a₀ (y 0) i j
    else en.op.B y i j - L.b (y 0) i j with hδ
  have hconv : ∀ q : Fin 3 × ι × ι × Fin k, ∃ R : ℝ, ∀ y ∈ S, R ≤ en.region.distance y →
      ‖iteratedFDeriv ℝ (q.2.2.2 : ℕ) (δ q.1 q.2.1 q.2.2.1) y‖ ≤ ε1 := by
    rintro ⟨p, i, j, n⟩
    have hn : (n : ℕ) ≤ k := n.2.le
    fin_cases p
    · have e1 : δ 0 i j = fun y => en.op.A y 1 i j - L.a₁ (y 0) i j := by
        funext y
        simp [hδ]
      show ∃ R : ℝ, ∀ y ∈ S, R ≤ en.region.distance y →
        ‖iteratedFDeriv ℝ (n : ℕ) (δ 0 i j) y‖ ≤ ε1
      rw [e1]
      exact hen.converges_a₁ i j n hn ε1 ε10
    · have e1 : δ 1 i j = fun y => en.op.A y 0 i j - L.a₀ (y 0) i j := by
        funext y
        simp [hδ]
      show ∃ R : ℝ, ∀ y ∈ S, R ≤ en.region.distance y →
        ‖iteratedFDeriv ℝ (n : ℕ) (δ 1 i j) y‖ ≤ ε1
      rw [e1]
      exact hen.converges_a₀ i j n hn ε1 ε10
    · have e1 : δ 2 i j = fun y => en.op.B y i j - L.b (y 0) i j := by
        funext y
        have h1 : (2 : Fin 3) ≠ 0 := by decide
        have h2 : (2 : Fin 3) ≠ 1 := by decide
        simp [hδ, h1, h2]
      show ∃ R : ℝ, ∀ y ∈ S, R ≤ en.region.distance y →
        ‖iteratedFDeriv ℝ (n : ℕ) (δ 2 i j) y‖ ≤ ε1
      rw [e1]
      exact hen.converges_b i j n hn ε1 ε10
  choose Rq hRq using hconv
  set R0 : ℝ := ∑ q, |Rq q| with hR0
  refine ⟨R0 + 1, fun T hT u hup H hH hL2 => ?_⟩
  -- smoothness of the coefficients
  have cA : ∀ (d : Fin 2) i j, SmoothOnAll S (fun y => en.op.A y d i j) := fun d i j m =>
    (hen.elliptic.1 d i j m).mono hext
  have cB : ∀ i j, SmoothOnAll S (fun y => en.op.B y i j) := fun i j m =>
    (hen.elliptic.2.1 i j m).mono hext
  have sA : ∀ (f : ℝ → ℝ), ContDiff ℝ ∞ f → SmoothOnAll S (fun y => f (y 0)) := fun f hf m =>
    ((smoothOnAll_angle hf) m).mono (subset_univ _)
  have sδ : ∀ p i j, SmoothOnAll S (δ p i j) := by
    intro p i j
    have h1 : SmoothOnAll S (fun y => en.op.A y 1 i j - L.a₁ (y 0) i j) := fun m =>
      (cA 1 i j m).sub (sA _ (L.smooth_a₁.2 i j) m)
    have h2 : SmoothOnAll S (fun y => en.op.A y 0 i j - L.a₀ (y 0) i j) := fun m =>
      (cA 0 i j m).sub (sA _ (L.smooth_a₀.2 i j) m)
    have h3 : SmoothOnAll S (fun y => en.op.B y i j - L.b (y 0) i j) := fun m =>
      (cB i j m).sub (sA _ (L.smooth_b.2 i j) m)
    simp only [hδ]
    split_ifs
    exacts [h1, h2, h3]
  set c : Fin 3 → ι → ι → PlaneCoord → ℝ := fun p i j y =>
    cut D e (T - 1) y * δ p i j y with hc
  have sc : ∀ p i j, SmoothOnAll S (c p i j) := fun p i j m =>
    ((cut_smooth e (T - 1) S) m).mul (sδ p i j m)
  set B : ℝ := 2 ^ (k - 1) * (K * ε1) with hB
  have B00 : 0 ≤ B := mul_nonneg (pow_nonneg zero_le_two _) (mul_nonneg hK0 ε10.le)
  have hcB : ∀ p i j, ∀ x ∈ S, ∀ m ≤ k - 1, ‖iteratedFDeriv ℝ m (c p i j) x‖ ≤ B := by
    intro p i j x hx m hm
    by_cases hd : T - 1 ≤ en.region.distance x
    · refine mul_bound hSo (cut_smooth e (T - 1) S) (sδ p i j) hK0 hx
        (fun m hm => hK e (T - 1) m hm x) (fun n hn => ?_) hm
      have hnk : n < k := by omega
      have h1 := hRq (p, i, j, ⟨n, hnk⟩) x hx
      refine h1 ?_
      have h2 : |Rq (p, i, j, ⟨n, hnk⟩)| ≤ R0 :=
        Finset.single_le_sum (f := fun q => |Rq q|) (fun _ _ => abs_nonneg _) (Finset.mem_univ _)
      linarith [le_abs_self (Rq (p, i, j, ⟨n, hnk⟩))]
    · set V : Set PlaneCoord := {y | en.region.distance y < T - 1} with hV
      have hVo : IsOpen V := isOpen_lt en.region.continuous_distance continuous_const
      have hxV : x ∈ V := not_le.1 hd
      have h1 : EqOn (c p i j) (fun _ => 0) V := by
        intro y hy
        have : cut D e (T - 1) y = 0 := cut_zero e (by rw [← hen_def]; exact le_of_lt hy)
        simp only [hc, this, zero_mul]
      have h2 := iteratedFDerivWithin_congr (𝕜 := ℝ) h1 hxV m
      rw [iteratedFDerivWithin_of_isOpen m hVo hxV,
        iteratedFDerivWithin_of_isOpen m hVo hxV] at h2
      rw [h2, iteratedFDeriv_zero_fun, Pi.zero_apply, norm_zero]
      exact B00
  -- the jets
  have hk1 : k - 1 + 1 = k := by omega
  have hHS : ∀ i, IsWordJet S k (fun y => u y i) (H i) := fun i =>
    jet_restrict_set isOpen_univ hSo (subset_univ _) (hH i)
  have h01 : ∀ j, IsWordJet S (k - 1) (H j (0, 1)) (fun cd => H j (cd + (0, 1))) := fun j =>
    jet_shifts hSo (hHS j) 1 (0, 1) rfl (by omega)
  have h10 : ∀ j, IsWordJet S (k - 1) (H j (1, 0)) (fun cd => H j (cd + (1, 0))) := fun j =>
    jet_shifts hSo (hHS j) 1 (1, 0) rfl (by omega)
  have h00 : ∀ j, IsWordJet S (k - 1) (H j (0, 0)) (H j) := fun j =>
    ((hHS j).mono (by omega)).congr_fun (hHS j).ae_zero
  set F : Fin 3 → ι → PlaneCoord → ℝ := fun p j y =>
    if p = 0 then H j (0, 1) y - κ * H j (0, 0) y
    else if p = 1 then H j (1, 0) y else H j (0, 0) y with hF
  set FJ : Fin 3 → ι → ℕ × ℕ → PlaneCoord → ℝ := fun p j cd y =>
    if p = 0 then H j (cd + (0, 1)) y - κ * H j cd y
    else if p = 1 then H j (cd + (1, 0)) y else H j cd y with hFJ
  have hFj : ∀ p j, IsWordJet S (k - 1) (F p j) (FJ p j) := by
    intro p j
    have a : IsWordJet S (k - 1) (fun y => H j (0, 1) y - κ * H j (0, 0) y)
        (fun cd y => H j (cd + (0, 1)) y - κ * H j cd y) :=
      jet_sub hSo (h01 j) ((h00 j).smul hSo κ)
    have h1 : (1 : Fin 3) ≠ 0 := by decide
    have h2 : (2 : Fin 3) ≠ 0 := by decide
    have h3 : (2 : Fin 3) ≠ 1 := by decide
    fin_cases p
    · simp only [hF, hFJ]
      exact a
    · simp only [hF, hFJ, Fin.mk_one, h1, if_false, if_true]
      exact h10 j
    · show IsWordJet S (k - 1) (F 2 j) (FJ 2 j)
      simp only [hF, hFJ, h2, h3, if_false]
      exact h00 j
  set PJ : ι → ℕ × ℕ → PlaneCoord → ℝ := fun i ab y =>
    ∑ j, ∑ p, evalTerms (termsXY (c p i j) ab.2 ab.1) (FJ p j) y with hPJ
  have hPeq : ∀ i y, farErr D e T κ H y i = ∑ j, ∑ p, c p i j y * F p j y := by
    intro i y
    refine Finset.sum_congr rfl fun j _ => ?_
    have h1 : (1 : Fin 3) ≠ 0 := by decide
    have h2 : (2 : Fin 3) ≠ 0 := by decide
    have h3 : (2 : Fin 3) ≠ 1 := by decide
    rw [Fin.sum_univ_three]
    simp only [hc, hF, hδ, h1, h2, h3, if_true, if_false, ← hen_def, ← hL]
  have hPj : ∀ i, IsWordJet S (k - 1) (fun y => farErr D e T κ H y i) (PJ i) := by
    intro i
    have h1 : IsWordJet S (k - 1) (fun y => ∑ j, ∑ p, c p i j y * F p j y) (PJ i) := by
      refine IsWordJet.sum hSo Finset.univ (fun j y => ∑ p, c p i j y * F p j y)
        (fun j ab y => ∑ p, evalTerms (termsXY (c p i j) ab.2 ab.1) (FJ p j) y) fun j _ => ?_
      refine IsWordJet.sum hSo Finset.univ (fun p y => c p i j y * F p j y)
        (fun p ab => evalTerms (termsXY (c p i j) ab.2 ab.1) (FJ p j)) fun p _ => ?_
      exact (hFj p j).mul hSo (sc p i j)
    exact h1.congr_fun (Eventually.of_forall fun y => (hPeq i y).symm)
  -- pointwise bound
  have hpt : ∀ i, ∀ ab ∈ I, ∀ y ∈ S, |PJ i ab y| ≤ (K2 * ε1) * ∑ t ∈ J, |H t.1 t.2 y| := by
    intro i ab hab y hy
    have habk : ab.1 + ab.2 ≤ k - 1 := extMem_idx.mp hab
    set Sj : ι → ℝ := fun j => ∑ cd ∈ chartMultiIndices k, |H j cd y| with hSj
    have hSj0 : ∀ j, 0 ≤ Sj j := fun j => Finset.sum_nonneg fun _ _ => abs_nonneg _
    have hle : ∀ j (cd : ℕ × ℕ), cd.1 + cd.2 ≤ k → |H j cd y| ≤ Sj j := fun j cd h =>
      Finset.single_le_sum (f := fun cd => |H j cd y|) (fun _ _ => abs_nonneg _) (extMem_idx.mpr h)
    have hFJb : ∀ p j, ∀ cd ∈ I, |FJ p j cd y| ≤ (if p = 0 then 1 + |κ| else 1) * Sj j := by
      intro p j cd hcd
      have h1 : cd.1 + cd.2 ≤ k - 1 := extMem_idx.mp hcd
      have a1 : |H j (cd + (0, 1)) y| ≤ Sj j :=
        hle j _ (by simp only [Prod.fst_add, Prod.snd_add]; omega)
      have a2 : |H j (cd + (1, 0)) y| ≤ Sj j :=
        hle j _ (by simp only [Prod.fst_add, Prod.snd_add]; omega)
      have a3 : |H j cd y| ≤ Sj j := hle j _ (by omega)
      by_cases hp0 : p = 0
      · simp only [hFJ, hp0, if_true]
        refine (abs_sub _ _).trans ?_
        rw [abs_mul, add_mul, one_mul]
        exact add_le_add a1 (mul_le_mul_of_nonneg_left a3 (abs_nonneg _))
      · simp only [hFJ, hp0, if_false, one_mul]
        split_ifs
        exacts [a2, a3]
    have hterm : ∀ j p, |evalTerms (termsXY (c p i j) ab.2 ab.1) (FJ p j) y| ≤
        2 ^ (k - 1) * B * (I.card * ((if p = 0 then 1 + |κ| else 1) * Sj j)) := by
      intro j p
      refine (terms_bound hSo (sc p i j) habk hy B00 (hcB p i j y hy) (FJ p j)).trans ?_
      refine mul_le_mul_of_nonneg_left ?_ (mul_nonneg (pow_nonneg zero_le_two _) B00)
      refine (Finset.sum_le_sum (hFJb p j)).trans (le_of_eq ?_)
      rw [Finset.sum_const, nsmul_eq_mul]
    have hsum : ∀ j, ∑ p, |evalTerms (termsXY (c p i j) ab.2 ab.1) (FJ p j) y| ≤
        (K2 * ε1) * Sj j := by
      intro j
      refine (Finset.sum_le_sum fun p _ => hterm j p).trans (le_of_eq ?_)
      have h1 : (1 : Fin 3) ≠ 0 := by decide
      have h2 : (2 : Fin 3) ≠ 0 := by decide
      rw [Fin.sum_univ_three]
      simp only [h1, h2, if_true, if_false, hB, hK2]
      ring
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    refine (Finset.sum_le_sum fun j _ => (Finset.abs_sum_le_sum_abs _ _).trans (hsum j)).trans
      (le_of_eq ?_)
    rw [hJ, Finset.sum_product, Finset.mul_sum]
  -- norms over one period
  have hper01 : volume.restrict en.region.period ≤ volume.restrict strip01 := by
    obtain ⟨σ, -, -, -, -, hp⟩ := region_affine en.direction en.start
    refine Measure.restrict_mono (fun y hy => ?_) le_rfl
    exact ⟨(hp y hy).1, (hp y hy).2.1⟩
  have hHl : ∀ t ∈ J, Memℒp (H t.1 t.2) 2 (volume.restrict en.region.period) ∧
      (eLpNorm (H t.1 t.2) 2 (volume.restrict en.region.period)).toReal ≤ max MH 0 := by
    intro t ht
    have h1 := hL2 t.1 t.2 (Finset.mem_product.1 ht).2
    refine ⟨h1.1.mono_measure hper01, le_trans ?_ (le_max_left _ 0)⟩
    exact (ENNReal.toReal_mono h1.1.eLpNorm_ne_top (eLpNorm_mono_measure _ hper01)).trans h1.2
  have hPm : ∀ i, ∀ ab ∈ I, AEStronglyMeasurable (PJ i ab)
      (volume.restrict en.region.period) := fun i ab hab =>
    (jet_meas hSo (by omega) (hPj i) ab (extMem_idx.mp hab)).mono_measure (period_le_strip _ _)
  have hPl : ∀ i, ∀ ab ∈ I, Memℒp (PJ i ab) 2 (volume.restrict en.region.period) ∧
      (eLpNorm (PJ i ab) 2 (volume.restrict en.region.period)).toReal ≤
        (K2 * ε1) * (J.card * max MH 0) := by
    intro i ab hab
    have h1 := lp_le_sum J (fun t => H t.1 t.2) _ (fun t ht => (hHl t ht).1)
      (mul_nonneg K20 ε10.le) (hPm i ab hab) (by
        have h2 : ∀ᵐ y ∂volume.restrict en.region.period, y ∈ S :=
          (ae_restrict_mem hSo.measurableSet).filter_mono (ae_mono (period_le_strip _ _))
        exact h2.mono fun y hy => hpt i ab hab y hy)
    refine ⟨h1.1, h1.2.trans (mul_le_mul_of_nonneg_left ?_ (mul_nonneg K20 ε10.le))⟩
    refine (Finset.sum_le_sum fun t ht => (hHl t ht).2).trans (le_of_eq ?_)
    rw [Finset.sum_const, nsmul_eq_mul]
  have hjet : ∀ i, HasEndWeakJet en.region (k - 1) (fun y => farErr D e T κ H y i) (PJ i) := by
    intro i ab hab
    refine ⟨hPj i ab hab, ?_⟩
    have h1 := (hPl i ab hab).1.2
    rw [eLpNorm_eq_lintegral_rpow_enorm (by norm_num) (by norm_num)] at h1
    have h2 := (ENNReal.rpow_lt_top_iff_of_pos (by norm_num)).1 h1
    simpa [enorm_eq_nnnorm] using h2
  have hperiodic : ∀ i, IsEndPeriodic en.region (fun y => farErr D e T κ H y i) := by
    intro i
    have h1 : ∀ᵐ y : PlaneCoord, ∀ j, ∀ ab ∈ chartMultiIndices k,
        H j ab (y + planeDir 0) = H j ab y := by
      refine ae_all_iff.2 fun j => (ae_ball_iff (chartMultiIndices k).countable_toSet).2
        fun ab hab => ?_
      exact word_periodic (hH j ab hab) fun y => by rw [hup]
    filter_upwards [ae_restrict_of_ae h1, ae_restrict_mem hSo.measurableSet] with y hy hyS
    have e1 : (y + planeDir 0 : PlaneCoord) 0 = y 0 + 1 := by
      have := shift_coord y 1
      rwa [one_smul] at this
    have hA := hen.periodic_A y hyS
    have hB' := hen.periodic_B y hyS
    have m00 : ((0:ℕ), (0:ℕ)) ∈ chartMultiIndices k := extMem_idx.mpr (by simp)
    have m10 : ((1:ℕ), (0:ℕ)) ∈ chartMultiIndices k := extMem_idx.mpr (by simp; omega)
    have m01 : ((0:ℕ), (1:ℕ)) ∈ chartMultiIndices k := extMem_idx.mpr (by simp; omega)
    have p1 : L.a₁ (y 0 + 1) = L.a₁ (y 0) := L.smooth_a₁.1 (y 0)
    have p0 : L.a₀ (y 0 + 1) = L.a₀ (y 0) := L.smooth_a₀.1 (y 0)
    have pb : L.b (y 0 + 1) = L.b (y 0) := L.smooth_b.1 (y 0)
    refine Finset.sum_congr rfl fun j _ => ?_
    simp only [← hen_def, ← hL, cut_periodic, e1, p1, p0, pb, hA, hB', hy j _ m00, hy j _ m10,
      hy j _ m01]
  refine ⟨fun i => ⟨hperiodic i, PJ i, hjet i⟩, ?_⟩
  have hnorm : ∀ i, endSobolevNorm en.region (k - 1) (fun y => farErr D e T κ H y i) ≤
      I.card * ((K2 * ε1) * (J.card * max MH 0)) := by
    intro i
    refine (endNorm_jet (hjet i) (hPm i)).2.trans ?_
    refine (Finset.sum_le_sum fun ab hab => (hPl i ab hab).2).trans (le_of_eq ?_)
    rw [Finset.sum_const, nsmul_eq_mul]
  have h1 : endSobolevNormVec en.region (k - 1) (farErr D e T κ H) ≤ C4 * ε1 := by
    refine (Finset.sum_le_sum fun i _ => hnorm i).trans (le_of_eq ?_)
    rw [Finset.sum_const, nsmul_eq_mul, Finset.card_univ, hC4]
    ring
  refine h1.trans ?_
  rw [hε1, mul_div_assoc', div_le_iff₀ (add_pos_of_nonneg_of_pos C40 one_pos)]
  nlinarith

/-! ### Compactness of the cut off part -/

theorem deriv_transition_zero {x : ℝ} (h : x < 0 ∨ 1 < x) :
    _root_.deriv Real.smoothTransition x = 0 := by
  rcases h with h | h
  · have e : Real.smoothTransition =ᶠ[𝓝 x] fun _ => 0 := by
      filter_upwards [isOpen_Iio.mem_nhds h] with z hz
      exact Real.smoothTransition.zero_of_nonpos (le_of_lt hz)
    rw [e.deriv_eq, _root_.deriv_const]
  · have e : Real.smoothTransition =ᶠ[𝓝 x] fun _ => 1 := by
      filter_upwards [isOpen_Ioi.mem_nhds h] with z hz
      exact Real.smoothTransition.one_of_one_le (le_of_lt hz)
    rw [e.deriv_eq, _root_.deriv_const]

theorem farComp_periodic (hD : D.Admissible k δb δm) (e : D.E) {T : ℝ} (hT : 3 ≤ T)
    {u : PlaneCoord → ι → ℝ} (hu : ∀ y, u (y + planeDir 0) = u y) (y : PlaneCoord) :
    farComp D e T u (y + planeDir 0) = farComp D e T u y := by
  have hd := distance_shift (D := D) e y 1
  rw [one_smul] at hd
  unfold farComp
  rw [cut_fderiv, cut_fderiv, hd, hu]
  by_cases hy : y ∈ (D.endData e).region.strip
  · rw [(hD.ends e).periodic_A y hy]
  · have h1 : (D.endData e).region.distance y ≤ 0 := by
      have h2 : (D.endData e).region.distance y =
          sg (D.endData e).direction * (y 1 - (D.endData e).start) := end_distance _ _ y
      have h3 : (D.endData e).region.strip =
          {y : PlaneCoord | 0 < sg (D.endData e).direction * (y 1 - (D.endData e).start)} :=
        end_strip _ _
      rw [h3] at hy
      rw [h2]
      exact not_lt.1 hy
    have h4 : _root_.deriv Real.smoothTransition
        ((D.endData e).region.distance y - (T - 1)) = 0 :=
      deriv_transition_zero (Or.inl (by linarith))
    rw [h4, zero_mul, zero_smul, zero_smul]

set_option maxHeartbeats 1000000 in
theorem farComp_compact (hD : D.Admissible k δb δm) (e : D.E) {T : ℝ} (hT : 3 ≤ T) (MH : ℝ)
    (u : ℕ → PlaneCoord → ι → ℝ) (hup : ∀ n y, u n (y + planeDir 0) = u n y)
    (H : ℕ → ι → ℕ × ℕ → PlaneCoord → ℝ)
    (hH : ∀ n i, IsWordJet univ k (fun y => u n y i) (H n i))
    (hL : ∀ n i, ∀ ab ∈ chartMultiIndices k, Memℒp (H n i ab) 2 (volume.restrict strip01) ∧
      (eLpNorm (H n i ab) 2 (volume.restrict strip01)).toReal ≤ MH) :
    ∃ ms : ℕ → ℕ, StrictMono ms ∧ ∀ ε : ℝ, 0 < ε → ∃ N : ℕ, ∀ a b, N ≤ a → N ≤ b →
      IsEndSobolevVec (D.endData e).region (k - 1)
          (farComp D e T (u (ms a)) - farComp D e T (u (ms b))) ∧
        endSobolevNormVec (D.endData e).region (k - 1)
          (farComp D e T (u (ms a)) - farComp D e T (u (ms b))) < ε := by
  classical
  have hk6 : 6 ≤ k := hD.order
  have hen := hD.ends e
  set en := D.endData e with hen_def
  set N := en.start with hN
  set σ := sg en.direction with hσ_def
  have hσ : σ = 1 ∨ σ = -1 := sg_cases _
  set S : Set PlaneCoord := en.region.strip with hS
  have hStr : S = {y | 0 < σ * (y 1 - N)} := end_strip en.direction N
  have hdist : ∀ y, en.region.distance y = σ * (y 1 - N) := end_distance en.direction N
  have hSo : IsOpen S := en.region.isOpen_strip
  have hext : S ⊆ en.extStrip :=
    ImplicitAtlas.Impl.Full.EL.CylindricalFredholm.Bounded.strip_subset_extStrip e
  set y₀ : PlaneCoord := pt (1 / 2) (N + σ * (T - 1 / 2)) with hy₀
  have y00 : y₀ 0 = 1 / 2 := by simp [hy₀, pt, planeDir, EuclideanSpace.single_apply]
  have y01 : y₀ 1 = N + σ * (T - 1 / 2) := by simp [hy₀, pt, planeDir, EuclideanSpace.single_apply]
  set ρ : ℝ := 19 / 20 with hρ
  set U : Set PlaneCoord := ball y₀ 1 with hU
  have hUo : IsOpen U := isOpen_ball
  have hnorm : ∀ y : PlaneCoord, ‖y - y₀‖ ^ 2 = (y 0 - y₀ 0) ^ 2 + (y 1 - y₀ 1) ^ 2 := by
    intro y
    rw [PiLp.norm_sq_eq_of_L2, Fin.sum_univ_two, Real.norm_eq_abs, Real.norm_eq_abs, sq_abs,
      sq_abs]
    rfl
  set w : PlaneCoord → ℝ := fun y =>
    theta (y 0) * fderiv ℝ (cut D e (T - 1)) y (planeDir 1) with hw
  have ws : ContDiff ℝ ∞ w :=
    (theta_contDiff.comp (contDiff_coord 0)).mul
      (((cut_contDiff e (T - 1)).fderiv_right (m := ∞) (by simp)).clm_apply contDiff_const)
  have wz : ∀ y ∉ closedBall y₀ ρ, w y = 0 := by
    intro y hy
    rw [mem_closedBall, dist_eq_norm, not_le] at hy
    have h1 : ρ ^ 2 < ‖y - y₀‖ ^ 2 := by
      have : 0 ≤ ρ := by norm_num [hρ]
      nlinarith
    rw [hnorm, y00, y01] at h1
    by_cases h0 : -(1 / 4) < y 0 ∧ y 0 < 5 / 4
    · have h2 : (y 0 - 1 / 2) ^ 2 ≤ (3 / 4) ^ 2 := by
        nlinarith [h0.1, h0.2]
      have h3 : (1 / 2 : ℝ) ^ 2 < (y 1 - (N + σ * (T - 1 / 2))) ^ 2 := by
        rw [hρ] at h1
        nlinarith
      have h4 : (1 / 2 : ℝ) ^ 2 < (σ * (y 1 - N) - (T - 1 / 2)) ^ 2 := by
        have e1 : (σ * (y 1 - N) - (T - 1 / 2)) ^ 2 = (y 1 - (N + σ * (T - 1 / 2))) ^ 2 := by
          rcases hσ with h | h <;> rw [h] <;> ring
        rw [e1]
        exact h3
      have h5 : σ * (y 1 - N) - (T - 1) < 0 ∨ 1 < σ * (y 1 - N) - (T - 1) := by
        by_contra hc
        push_neg at hc
        nlinarith [hc.1, hc.2]
      have h6 : fderiv ℝ (cut D e (T - 1)) y (planeDir 1) = 0 := by
        rw [cut_fderiv, ← hen_def, hdist, deriv_transition_zero h5, zero_mul]
      simp only [hw, h6, mul_zero]
    · have h2 : theta (y 0) = 0 := by
        refine theta_zero ?_
        rcases not_and_or.1 h0 with h | h
        · exact Or.inl (not_lt.1 h)
        · exact Or.inr (not_lt.1 h)
      simp only [hw, h2, zero_mul]
  have hKS : closedBall y₀ 1 ⊆ S := by
    intro y hy
    rw [mem_closedBall, dist_eq_norm] at hy
    have h1 := (abs_coord_le (y - y₀) 1).trans hy
    have e1 : (y - y₀ : PlaneCoord) 1 = y 1 - (N + σ * (T - 1 / 2)) := by
      rw [← y01]
      rfl
    rw [e1] at h1
    obtain ⟨h2, h3⟩ := abs_le.1 h1
    rw [hStr]
    show 0 < σ * (y 1 - N)
    rcases hσ with h | h <;> rw [h] at h2 h3 ⊢ <;> linarith
  set c : ι → ι → PlaneCoord → ℝ := fun i j y => w y * en.op.A y 1 i j with hc
  have hKρ : closedBall y₀ ρ ⊆ U := closedBall_subset_ball (by norm_num [hρ])
  have cz : ∀ i j, ∀ y ∉ closedBall y₀ ρ, c i j y = 0 := fun i j y hy => by
    simp only [hc, wz y hy, zero_mul]
  have ct : ∀ i j, IsChartTestFunction U (c i j) := by
    intro i j
    refine ⟨fun m => ?_, ?_, ?_⟩
    · refine contDiff_iff_contDiffAt.2 fun x => ?_
      by_cases hx : x ∈ S
      · exact ((contDiff_infty.1 ws m).contDiffAt).mul
          (((hen.elliptic.1 1 i j m).mono hext).contDiffAt (hSo.mem_nhds hx))
      · have hx' : x ∈ (closedBall y₀ ρ)ᶜ := fun h =>
          hx (hKS (closedBall_subset_closedBall (by norm_num [hρ]) h))
        have h1 : c i j =ᶠ[𝓝 x] fun _ => 0 := by
          filter_upwards [isClosed_ball.isOpen_compl.mem_nhds hx'] with z hz
          exact cz i j z hz
        exact contDiffAt_const.congr_of_eventuallyEq h1
    · exact HasCompactSupport.intro (isCompact_closedBall y₀ ρ) (cz i j)
    · refine (closure_minimal (fun y hy => ?_) isClosed_ball).trans hKρ
      by_contra h
      exact hy (cz i j y h)
  -- periodic representatives of the jets
  set H' : ℕ → ι → ℕ × ℕ → PlaneCoord → ℝ := fun n i ab y => H n i ab (fold y) with hH'
  have hae : ∀ n i, ∀ ab ∈ chartMultiIndices k, H' n i ab =ᵐ[volume] H n i ab := by
    intro n i ab hab
    exact fold_ae (word_periodic (hH n i ab hab) fun y => by rw [hup])
  have hH'j : ∀ n i, IsWordJet U k (fun y => u n y i) (H' n i) := by
    intro n i ab hab
    have h1 := jet_restrict_set isOpen_univ hUo (subset_univ _) (hH n i) ab hab
    exact word_target h1 (ae_restrict_of_ae (hae n i ab hab).symm)
  set T3 : Finset ℤ := {-1, 0, 1} with hT3
  have hUs : U ⊆ ⋃ m ∈ T3, slab m := by
    intro y hy
    rw [hU, mem_ball, dist_eq_norm] at hy
    have h1 := (abs_coord_le (y - y₀) 0).trans_lt hy
    have e1 : (y - y₀ : PlaneCoord) 0 = y 0 - 1 / 2 := by
      rw [← y00]
      rfl
    rw [e1] at h1
    obtain ⟨h2, h3⟩ := abs_lt.1 h1
    have h4 : (-1:ℤ) ≤ ⌊y 0⌋ := Int.le_floor.2 (by push_cast; linarith)
    have h5 : ⌊y 0⌋ < 2 := Int.floor_lt.2 (by push_cast; linarith)
    refine mem_iUnion₂.2 ⟨⌊y 0⌋, ?_, rfl⟩
    simp only [hT3, Finset.mem_insert, Finset.mem_singleton]
    omega
  set BU : ℝ≥0∞ := 3 * ENNReal.ofReal MH ^ (2:ℝ) with hBU
  have BUt : BU ≠ ⊤ := ENNReal.mul_ne_top (by simp)
    (ENNReal.rpow_ne_top_of_nonneg (by norm_num) ENNReal.ofReal_ne_top)
  have hHU : ∀ n i, ∀ ab ∈ chartMultiIndices k, Memℒp (H' n i ab) 2 (volume.restrict U) ∧
      (eLpNorm (H' n i ab) 2 (volume.restrict U)).toReal ≤ (BU ^ (1 / 2 : ℝ)).toReal := by
    intro n i ab hab
    have hm : AEStronglyMeasurable (H' n i ab) volume := by
      refine AEStronglyMeasurable.congr ?_ (hae n i ab hab).symm
      exact word_aesm (hH n i ab hab)
        (by
          have h1 := (hH n i).ae_zero
          rw [Measure.restrict_univ] at h1
          have h2 : AEStronglyMeasurable (H n i (0, 0)) volume := by
            have h00 : ((0:ℕ), (0:ℕ)) ∈ chartMultiIndices k := extMem_idx.mpr (by simp)
            have h3 := jet_meas isOpen_univ (by omega) (hH n i) (0, 0) (by simp)
            rwa [Measure.restrict_univ] at h3
          exact h2.congr h1.symm)
    refine lp_of_lintegral_rpow hm.restrict BUt ?_
    have hper : ∀ y, ‖H' n i ab (y + planeDir 0)‖ₑ ^ (2:ℝ) = ‖H' n i ab y‖ₑ ^ (2:ℝ) := by
      intro y
      simp only [hH', fold_add_period]
    have h01 : ∫⁻ y in strip01, ‖H' n i ab y‖ₑ ^ (2:ℝ) ≤ ENNReal.ofReal MH ^ (2:ℝ) := by
      have e1 : ∫⁻ y in strip01, ‖H' n i ab y‖ₑ ^ (2:ℝ) =
          ∫⁻ y in strip01, ‖H n i ab y‖ₑ ^ (2:ℝ) := by
        refine setLIntegral_congr_fun measurableSet_strip01 (Eventually.of_forall fun y hy => ?_)
        simp only [hH', fold_of_mem_strip hy]
      rw [e1]
      exact lintegral_rpow_of_lp (hL n i ab hab).1 (hL n i ab hab).2
    refine (lintegral_mono' (Measure.restrict_mono hUs le_rfl) le_rfl).trans ?_
    rw [lintegral_biUnion_finset (fun a _ b _ hab => ?_) (fun m _ => measurableSet_slab m)]
    · rw [Finset.sum_congr rfl fun m _ => lintegral_slab hper m, Finset.sum_const, hBU]
      have : T3.card = 3 := by decide
      rw [this, nsmul_eq_mul]
      exact mul_le_mul_left' h01 _
    · exact Set.disjoint_left.2 fun y ha hb => hab (ha.symm.trans hb)
  -- a common subsequence
  obtain ⟨ms, hms, hP⟩ := ImplicitAtlas.Impl.Full.EL.CylindricalFredholm.Bounded.exists_common_subseq
    (J := ι × ι)
    (fun q ns => ∀ ε : ℝ, 0 < ε → ∃ M : ℕ, ∀ a b, M ≤ a → M ≤ b →
      IsChartSobolev U (k - 1) 2 (fun y => c q.1 q.2 y * (u (ns a) y q.2 - u (ns b) y q.2)) ∧
        chartSobolevNorm U (k - 1) 2
          (fun y => c q.1 q.2 y * (u (ns a) y q.2 - u (ns b) y q.2)) < ε)
    (fun q ns _ => by
      obtain ⟨φ, hφ, h⟩ := rellich hUo (m := k) (by omega) (ct q.1 q.2)
        (fun n y => u (ns n) y q.2) (fun n => H' (ns n) q.2) (fun n => hH'j (ns n) q.2)
        (fun n ab hab => (hHU (ns n) q.2 ab hab).1) _
        (fun n ab hab => (hHU (ns n) q.2 ab hab).2)
      exact ⟨φ, hφ, h⟩)
    (fun q ns ms' hms' h ε hε => by
      obtain ⟨M, hM⟩ := h ε hε
      exact ⟨M, fun a b ha hb => hM (ms' a) (ms' b) (ha.trans (hms'.id_le a))
        (hb.trans (hms'.id_le b))⟩)
  obtain ⟨Cp, hCp0, hCp⟩ := per_bound (D := D) e (k - 1)
  refine ⟨ms, hms, fun ε hε => ?_⟩
  set I : ℝ := ((chartMultiIndices (k - 1)).card : ℝ) with hI
  have I0 : 0 ≤ I := Nat.cast_nonneg _
  set n : ℝ := (Fintype.card ι : ℝ) with hn
  have n0 : 0 ≤ n := Nat.cast_nonneg _
  set C5 : ℝ := Cp * (I * (n * (I * n))) with hC5
  have C50 : 0 ≤ C5 :=
    mul_nonneg hCp0 (mul_nonneg I0 (mul_nonneg n0 (mul_nonneg I0 n0)))
  set ε1 : ℝ := ε / (C5 + 1) with hε1
  have ε10 : 0 < ε1 := div_pos hε (add_pos_of_nonneg_of_pos C50 one_pos)
  have hM : ∀ q : ι × ι, ∃ M : ℕ, ∀ a b, M ≤ a → M ≤ b →
      IsChartSobolev U (k - 1) 2 (fun y => c q.1 q.2 y * (u (ms a) y q.2 - u (ms b) y q.2)) ∧
        chartSobolevNorm U (k - 1) 2
          (fun y => c q.1 q.2 y * (u (ms a) y q.2 - u (ms b) y q.2)) < ε1 :=
    fun q => hP q ε1 ε10
  choose M hM using hM
  refine ⟨∑ q, M q, fun a b ha hb => ?_⟩
  have hMq : ∀ q, M q ≤ ∑ q, M q := fun q =>
    Finset.single_le_sum (f := M) (fun _ _ => Nat.zero_le _) (Finset.mem_univ q)
  set v : PlaneCoord → ι → ℝ := fun y i =>
    ∑ j, c i j y * (u (ms a) y j - u (ms b) y j) with hv
  have hvU : ∀ i, IsChartSobolev U (k - 1) 2 (fun y => v y i) ∧
      chartSobolevNorm U (k - 1) 2 (fun y => v y i) ≤ I * (n * ε1) := by
    intro i
    have h1 := chart_sum hUo (m := k - 1) Finset.univ
      (fun j y => c i j y * (u (ms a) y j - u (ms b) y j))
      (fun j _ => (hM (i, j) a b ((hMq _).trans ha) ((hMq _).trans hb)).1)
    refine ⟨h1.1, h1.2.trans (mul_le_mul_of_nonneg_left ?_ I0)⟩
    refine (Finset.sum_le_sum fun j _ =>
      (hM (i, j) a b ((hMq _).trans ha) ((hMq _).trans hb)).2.le).trans (le_of_eq ?_)
    rw [Finset.sum_const, nsmul_eq_mul, Finset.card_univ]
  have vz : ∀ y ∉ closedBall y₀ ρ, v y = 0 := by
    intro y hy
    funext i
    exact Finset.sum_eq_zero fun j _ => by rw [cz i j y hy, zero_mul]
  have hvn : chartSobolevNormVec U (k - 1) 2 v ≤ n * (I * (n * ε1)) := by
    refine (Finset.sum_le_sum fun i _ => (hvU i).2).trans (le_of_eq ?_)
    rw [Finset.sum_const, nsmul_eq_mul, Finset.card_univ]
  have h1 := vec_univ hUo (isClosed_ball (x := y₀) (ε := ρ)) hKρ (fun i => (hvU i).1) vz
  have h2 := hCp y₀ ρ (by norm_num [hρ]) v vz h1.1
  set Qd : PlaneCoord → ι → ℝ := farComp D e T (u (ms a)) - farComp D e T (u (ms b)) with hQd
  have hQp : ∀ y, Qd (y + planeDir 0) = Qd y := by
    intro y
    simp only [hQd, Pi.sub_apply, farComp_periodic hD e hT (hup _)]
  have hvQ : v = fun y => theta (y 0) • Qd y := by
    funext y i
    simp only [hv, hQd, hc, hw, farComp, ← hen_def, Pi.sub_apply, Pi.smul_apply, smul_eq_mul,
      Matrix.mulVec, dotProduct]
    rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib, Finset.mul_sum]
    exact Finset.sum_congr rfl fun j _ => by ring
  have hper : per v = Qd := by
    rw [hvQ]
    exact per_theta hQp
  rw [hper] at h2
  refine ⟨h2.1, h2.2.trans_lt ?_⟩
  have h3 : Cp * chartSobolevNormVec univ (k - 1) 2 v ≤ C5 * ε1 := by
    have h4 : chartSobolevNormVec univ (k - 1) 2 v ≤ I * (n * (I * (n * ε1))) :=
      h1.2.trans (mul_le_mul_of_nonneg_left hvn I0)
    refine (mul_le_mul_of_nonneg_left h4 hCp0).trans (le_of_eq ?_)
    rw [hC5]
    ring
  refine h3.trans_lt ?_
  rw [hε1, mul_div_assoc', div_lt_iff₀ (add_pos_of_nonneg_of_pos C50 one_pos)]
  nlinarith

/-! ### The solution far out -/

set_option maxHeartbeats 2000000 in
theorem far_end (hD : D.Admissible k δb δm) (e : D.E) (M ε : ℝ) (hε : 0 < ε) (T₁ : ℝ) :
    ∃ T : ℝ, T₁ ≤ T ∧ ∀ η : ℕ → TgtTuple D, (∀ n, η n ∈ tgtSections D k δb δm) →
      (∀ n, tgtNorm D k δb δm (η n) ≤ M) →
      ∃ s : ℕ → SrcTuple D, (∀ n, s n ∈ srcSections D k δb δm) ∧
      ∃ P Q : ℕ → PlaneCoord → ι → ℝ,
        (∀ n θ, IsWeakImage D δb δm (s n) θ →
          (∀ a, θ.1 a =ᵐ[volume.restrict (D.puncturedTarget a)] 0) ∧
          (∀ e', e' ≠ e → θ.2 e' =ᵐ[volume.restrict (D.endData e').region.strip] 0) ∧
          tgtWeighted D δb δm θ e =ᵐ[volume.restrict (D.endData e).region.strip]
            fun y => cut D e T y • tgtWeighted D δb δm (η n) e y + P n y + Q n y) ∧
        (∀ n, IsEndSobolevVec (D.endData e).region (k - 1) (P n) ∧
          endSobolevNormVec (D.endData e).region (k - 1) (P n) ≤ ε) ∧
        (∀ ns : ℕ → ℕ, StrictMono ns → ∃ ms : ℕ → ℕ, StrictMono ms ∧ ∀ ε' : ℝ, 0 < ε' →
          ∃ N : ℕ, ∀ a b, N ≤ a → N ≤ b →
            IsEndSobolevVec (D.endData e).region (k - 1) (Q (ns (ms a)) - Q (ns (ms b))) ∧
            endSobolevNormVec (D.endData e).region (k - 1)
              (Q (ns (ms a)) - Q (ns (ms b))) < ε') := by
  classical
  have hk6 : 6 ≤ k := hD.order
  have hen := hD.ends e
  set en := D.endData e with hen_def
  set N := en.start with hN
  set σ := sg en.direction with hσ_def
  have hσ : σ = 1 ∨ σ = -1 := sg_cases _
  set dw := D.endWeight δb δm e with hdw
  set κ := σ * dw with hκ
  set L := en.limit with hL
  set S : Set PlaneCoord := en.region.strip with hS
  have hStr : S = {y | 0 < σ * (y 1 - N)} := end_strip en.direction N
  have hdist : ∀ y, en.region.distance y = σ * (y 1 - N) := end_distance en.direction N
  have hSo : IsOpen S := en.region.isOpen_strip
  obtain ⟨B, hB0, hB⟩ := datum_jets hD e
  obtain ⟨Cs, hCs, hsolve⟩ := cylinder_solve D k δb δm hD e σ hσ
  set I := chartMultiIndices (k - 1) with hI
  set Bg : ℝ≥0∞ := ∑ _i : ι, ∑ _ab ∈ I, ENNReal.ofReal (B * M) ^ (2:ℝ) with hBg
  have Bgt : Bg ≠ ⊤ := (ENNReal.sum_lt_top.2 fun _ _ => ENNReal.sum_lt_top.2 fun _ _ =>
    (ENNReal.rpow_ne_top_of_nonneg (by norm_num) ENNReal.ofReal_ne_top).lt_top).ne
  have CBt : Cs * Bg ≠ ⊤ := ENNReal.mul_ne_top hCs Bgt
  set MH : ℝ := ((Cs * Bg) ^ (1 / 2 : ℝ)).toReal with hMH
  obtain ⟨R, hR⟩ := farErr_small hD e κ MH ε hε
  obtain ⟨wc, εc, hgl⟩ := exists_gluing hD e
  set T : ℝ := max T₁ (max R (max (wc + 1) 3)) with hT
  have hT1 : T₁ ≤ T := le_max_left _ _
  have hTR : R ≤ T := (le_max_left _ _).trans (le_max_right _ _)
  have hTw : wc + 1 ≤ T := ((le_max_left _ _).trans (le_max_right _ _)).trans (le_max_right _ _)
  have hT3 : 3 ≤ T := ((le_max_right _ _).trans (le_max_right _ _)).trans (le_max_right _ _)
  refine ⟨T, hT1, fun η hη hM => ?_⟩
  -- the solutions
  have hsol : ∀ n, ∃ (g : PlaneCoord → ι → ℝ) (u : PlaneCoord → ι → ℝ)
      (H : ι → ℕ × ℕ → PlaneCoord → ℝ),
      (∀ᵐ y ∂volume.restrict S, L.a₁ (y 0) *ᵥ g y = cut D e T y • tgtWeighted D δb δm (η n) e y) ∧
      (∀ y, u (y + planeDir 0) = u y) ∧ (Dinf L κ).WeakEquation univ u g ∧
      (∀ i, IsWordJet univ k (fun y => u y i) (H i)) ∧
      (∀ i, ∀ ab ∈ chartMultiIndices k, Memℒp (H i ab) 2 (volume.restrict strip01) ∧
        (eLpNorm (H i ab) 2 (volume.restrict strip01)).toReal ≤ MH) := by
    intro n
    have hw := (hη n).2.1 e
    have hwM : endSobolevNormVec en.region (k - 1) (tgtWeighted D δb δm (η n) e) ≤ M := by
      refine le_trans ?_ (hM n)
      have h1 : 0 ≤ D.puncturedSobolevNorm (k - 1) 2 (η n).1 :=
        Finset.sum_nonneg fun _ _ => cnorm_nonneg _ _ _
      have h2 : endSobolevNormVec en.region (k - 1) (tgtWeighted D δb δm (η n) e) ≤
          ∑ e, endSobolevNormVec (D.endData e).region (k - 1) (tgtWeighted D δb δm (η n) e) :=
        Finset.single_le_sum (f := fun e => endSobolevNormVec (D.endData e).region (k - 1)
          (tgtWeighted D δb δm (η n) e))
          (fun _ _ => Finset.sum_nonneg fun _ _ => ENNReal.toReal_nonneg) (Finset.mem_univ e)
      unfold tgtNorm
      linarith
    obtain ⟨g, hgp, hgm, hmul, G, hG⟩ := hB T (by linarith) _ hw M hwM
    obtain ⟨u, H, hup, hweq, hHj, hHb⟩ := hsolve g hgp hgm G
      (fun i ab hab => ⟨(hG i ab hab).1, (hG i ab hab).2.1⟩)
    refine ⟨g, u, H, hmul, hup, hweq, hHj, fun i ab hab => ?_⟩
    have hum : AEStronglyMeasurable (fun y => u y i) volume := by
      have h1 := hweq.1
      rw [locallyIntegrableOn_univ] at h1
      exact (continuous_apply i).comp_aestronglyMeasurable h1.aestronglyMeasurable
    have hHm : AEStronglyMeasurable (H i ab) volume := word_aesm (hHj i ab hab) hum
    refine lp_of_lintegral_rpow hHm.restrict CBt ?_
    have h1 : ∫⁻ y in strip01, ‖H i ab y‖ₑ ^ (2:ℝ) ≤
        ∑ i, ∑ ab ∈ chartMultiIndices k, ∫⁻ y in strip01, ‖H i ab y‖ₑ ^ (2:ℝ) :=
      (Finset.single_le_sum (f := fun ab => ∫⁻ y in strip01, ‖H i ab y‖ₑ ^ (2:ℝ))
        (fun _ _ => zero_le _) hab).trans
        (Finset.single_le_sum (f := fun i => ∑ ab ∈ chartMultiIndices k,
          ∫⁻ y in strip01, ‖H i ab y‖ₑ ^ (2:ℝ)) (fun _ _ => zero_le _) (Finset.mem_univ i))
    refine h1.trans (hHb.trans (mul_le_mul_left' ?_ _))
    exact Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun ab hab =>
      lintegral_rpow_of_lp (hG i ab hab).2.1 (hG i ab hab).2.2
  choose g u H hmul hup hweq hHj hHb using hsol
  set ρs : ℕ → PlaneCoord → ι → ℝ := fun n y => cut D e (T - 1) y • u n y with hρs
  set s : ℕ → SrcTuple D := fun n => (0, 0, Pi.single e (ρs n)) with hs
  have hsmem : ∀ n, s n ∈ srcSections D k δb δm := by
    intro n
    refine ⟨ImplicitAtlas.Impl.Full.EL.CylindricalFredholm.Bounded.core_mem_zero D.src k,
      fun _ _ => rfl, fun e' => ?_, fun e' => ?_⟩
    · by_cases h : e' = e
      · rw [h]
        have h1 : (s n).2.2 e = ρs n := by simp only [hs, Pi.single_eq_same]
        rw [h1, ← hen_def]
        intro i
        have hper : IsEndPeriodic en.region (fun y => ρs n y i) :=
          Eventually.of_forall fun y => by
            simp only [hρs, Pi.smul_apply, cut_periodic, hup]
        have hJS : IsWordJet S k (fun y => u n y i) (H n i) :=
          jet_restrict_set isOpen_univ hSo (subset_univ _) (hHj n i)
        have hρj := hJS.mul hSo (cut_smooth e (T - 1) S)
        refine ⟨hper, _, fun ab hab => ⟨hρj ab hab, ?_⟩⟩
        obtain ⟨K, hK0, hK⟩ := cut_bound (D := D) k
        have hper01 : volume.restrict en.region.period ≤ volume.restrict strip01 := by
          obtain ⟨σ', -, -, -, -, hp⟩ := region_affine en.direction en.start
          refine Measure.restrict_mono (fun y hy => ?_) le_rfl
          exact ⟨(hp y hy).1, (hp y hy).2.1⟩
        have habk : ab.1 + ab.2 ≤ k := extMem_idx.mp hab
        have h2 := lp_le_sum (chartMultiIndices k) (H n i) (volume.restrict en.region.period)
          (fun cd hcd => (hHb n i cd hcd).1.mono_measure hper01)
          (K := 2 ^ k * K) (by positivity)
          (E := evalTerms (termsXY (cut D e (T - 1)) ab.2 ab.1) (H n i))
          ((jet_meas hSo (by omega) hρj ab habk).mono_measure (period_le_strip _ _))
          (by
            have h3 : ∀ᵐ y ∂volume.restrict en.region.period, y ∈ S :=
              (ae_restrict_mem hSo.measurableSet).filter_mono (ae_mono (period_le_strip _ _))
            exact h3.mono fun y hy => terms_bound hSo (cut_smooth e (T - 1) S) habk hy hK0
              (fun m hm => hK e (T - 1) m hm y) (H n i))
        have h4 := h2.1.2
        rw [eLpNorm_eq_lintegral_rpow_enorm (by norm_num) (by norm_num)] at h4
        have h5 := (ENNReal.rpow_lt_top_iff_of_pos (by norm_num)).1 h4
        simpa [enorm_eq_nnnorm] using h5
      · have h1 : (s n).2.2 e' = 0 := Pi.single_eq_of_ne h _
        rw [h1]
        exact ImplicitAtlas.Impl.Full.EL.CylindricalFredholm.Bounded.endVec_zero
    · filter_upwards [ae_restrict_mem (D.endData e').isOpen_collar.measurableSet] with y hy
      have h0 : srcEndExpr D δb δm (s n) e' y = 0 := by
        have h1 : (s n).2.2 e' y = 0 := by
          by_cases h : e' = e
          · rw [h] at hy ⊢
            have h2 : (s n).2.2 e = ρs n := by simp only [hs, Pi.single_eq_same]
            have h3 : y ∈ (D.endData e).region.collarStrip wc := hgl.collar_eq ▸ hy
            have h4 : cut D e (T - 1) y = 0 := cut_zero e (by
              have := h3.2
              linarith)
            rw [h2]
            simp only [hρs, h4, zero_smul]
          · have h2 : (s n).2.2 e' = 0 := Pi.single_eq_of_ne h _
            rw [h2]
            rfl
        unfold srcEndExpr
        rw [h1, smul_zero, add_zero]
        rfl
      rw [h0, Matrix.mulVec_zero]
      rfl
  refine ⟨s, hsmem, fun n => farErr D e T κ (H n), fun n => farComp D e T (u n), ?_, ?_, ?_⟩
  rotate_left
  · exact fun n => hR T hTR (u n) (hup n) (H n) (hHj n) (hHb n)
  · intro ns _
    exact farComp_compact hD e hT3 MH (fun m => u (ns m)) (fun m => hup (ns m))
      (fun m => H (ns m)) (fun m => hHj (ns m)) (fun m => hHb (ns m))
  intro n θ hθ
  have zero_image : ∀ (P : ChartFirstOrder ι) (U : Set PlaneCoord), IsOpen U →
      ∀ v η : PlaneCoord → ι → ℝ, v = 0 → P.WeakEquation U v η → η =ᵐ[volume.restrict U] 0 := by
    intro P U hU v η' hv h
    subst hv
    have z := ImplicitAtlas.Impl.Full.EL.CylindricalFredholm.Bounded.weakEquation_smul P 0 h
    rw [zero_smul, zero_smul] at z
    exact ImplicitAtlas.Impl.Full.EL.CylindricalFredholm.Bounded.weakEquation_unique P hU h z
  refine ⟨fun a => ?_, fun e' he' => ?_, ?_⟩
  · exact zero_image (D.op a) _ (hD.isOpen_puncturedTarget a) ((s n).1 a) (θ.1 a) rfl (hθ.1 a)
  · refine zero_image (D.endData e').op _ (D.endData e').region.isOpen_strip
      (srcEndExpr D δb δm (s n) e') (θ.2 e') ?_ (hθ.2 e')
    funext y
    have h2 : (s n).2.2 e' = 0 := Pi.single_eq_of_ne he' _
    unfold srcEndExpr
    rw [h2]
    show (0 : ι → ℝ) + _ • (0 : ι → ℝ) = 0
    rw [smul_zero, add_zero]
  -- the image on the end
  set α : PlaneCoord → ℝ := fun y => Real.exp (-dw * en.region.distance y) * cut D e (T - 1) y
    with hα
  have αs : ContDiff ℝ ∞ α :=
    (Real.contDiff_exp.comp (contDiff_const.mul (contDiff_distance e))).mul
      (cut_contDiff e (T - 1))
  have hsrc : srcEndExpr D δb δm (s n) e = fun y => α y • u n y := by
    funext y
    have h2 : (s n).2.2 e = ρs n := by simp only [hs, Pi.single_eq_same]
    unfold srcEndExpr
    rw [h2]
    show (0 : ι → ℝ) + Real.exp (-dw * en.region.distance y) • (cut D e (T - 1) y • u n y) =
      α y • u n y
    rw [zero_add, smul_smul]
  have hJS : ∀ i, IsWordJet S k (fun y => u n y i) (H n i) := fun i =>
    jet_restrict_set isOpen_univ hSo (subset_univ _) (hHj n i)
  set F : ι → ℕ × ℕ → PlaneCoord → ℝ := fun i ab => evalTerms (termsXY α ab.2 ab.1) (H n i)
    with hF
  have hFj : ∀ i, IsWordJet S k (fun y => α y * u n y i) (F i) := fun i =>
    (hJS i).mul hSo (fun m => (contDiff_infty.1 αs m).contDiffOn)
  set du : Fin 2 → PlaneCoord → ι → ℝ := fun d y i => if d = 0 then F i (1, 0) y else F i (0, 1) y
    with hdu
  have hduw : ∀ d i, chartWeakDeriv S (planeDir d) (fun y => (α y • u n y) i)
      (fun y => du d y i) := by
    intro d i
    have h1 := jet_first hSo (hFj i) (by omega)
    fin_cases d
    · exact h1.1
    · have e1 : (fun y => du 1 y i) = F i (0, 1) := by
        funext y
        simp [hdu]
      show chartWeakDeriv S (planeDir 1) (fun y => α y * u n y i) (fun y => du 1 y i)
      rw [e1]
      exact h1.2
  have hw1 := weakEquation_of_weakDeriv en.op hSo
    (ImplicitAtlas.Impl.Full.EL.CylindricalFredholm.Bounded.end_smooth hD e)
    (fun y => α y • u n y) du (fun y => en.op.onJet y (α y • u n y) (fun d => du d y)) hduw
    (Eventually.of_forall fun _ => rfl)
  have hθe : θ.2 e =ᵐ[volume.restrict S]
      fun y => en.op.onJet y (α y • u n y) (fun d => du d y) := by
    have h1 := hθ.2 e
    rw [hsrc] at h1
    exact ImplicitAtlas.Impl.Full.EL.CylindricalFredholm.Bounded.weakEquation_unique
      en.op hSo h1 hw1
  -- the equation of the limit operator
  obtain ⟨h₁, -, -⟩ := end_circle D k δb δm hD e σ hσ
  have hP : (Dinf L κ).SmoothEllipticOn univ :=
    smoothElliptic_Dinf L κ h₁ fun t ξ h => by
      rw [add_comm]
      exact hen.limit_elliptic t ξ h
  set du' : Fin 2 → PlaneCoord → ι → ℝ := fun d y i =>
    if d = 0 then H n i (1, 0) y else H n i (0, 1) y with hdu'
  have hdu'w : ∀ d i, chartWeakDeriv univ (planeDir d) (fun y => u n y i)
      (fun y => du' d y i) := by
    intro d i
    have h1 := jet_first isOpen_univ (hHj n i) (by omega)
    fin_cases d
    · exact h1.1
    · have e1 : (fun y => du' 1 y i) = H n i (0, 1) := by
        funext y
        simp [hdu']
      show chartWeakDeriv univ (planeDir 1) (fun y => u n y i) (fun y => du' 1 y i)
      rw [e1]
      exact h1.2
  have hw2 := weakEquation_of_weakDeriv (Dinf L κ) isOpen_univ hP (u n) du'
    (fun y => (Dinf L κ).onJet y (u n y) (fun d => du' d y)) hdu'w
    (Eventually.of_forall fun _ => rfl)
  have hg := ImplicitAtlas.Impl.Full.EL.CylindricalFredholm.Bounded.weakEquation_unique
    (Dinf L κ) isOpen_univ (hweq n) hw2
  rw [Measure.restrict_univ] at hg
  have h00 : ∀ᵐ y : PlaneCoord, ∀ i, u n y i = H n i (0, 0) y := by
    refine ae_all_iff.2 fun i => ?_
    have h1 := (hHj n i).ae_zero
    rwa [Measure.restrict_univ] at h1
  filter_upwards [hθe, ae_restrict_of_ae hg, ae_restrict_of_ae h00, hmul n,
    ae_restrict_mem hSo.measurableSet] with y e1 e2 e3 e4 hyS
  set p : ℝ := Real.exp (dw * en.region.distance y) with hp
  set q : ℝ := Real.exp (-dw * en.region.distance y) with hq
  have hpq : ∀ x : ℝ, p * (q * x) = x := by
    intro x
    rw [← mul_assoc, hp, hq, ← Real.exp_add,
      show dw * en.region.distance y + -dw * en.region.distance y = 0 by ring, Real.exp_zero,
      one_mul]
  set ψ : ℝ := cut D e (T - 1) y with hψ
  set ψ1 : ℝ := fderiv ℝ (cut D e (T - 1)) y (planeDir 1) with hψ1
  have hχψ : cut D e T y • tgtWeighted D δb δm (η n) e y =
      ψ • (cut D e T y • tgtWeighted D δb δm (η n) e y) := by
    by_cases h : en.region.distance y ≤ T
    · rw [cut_zero e (by rw [← hen_def]; exact h), zero_smul, smul_zero]
    · have : ψ = 1 := cut_one e (by
        rw [← hen_def]
        linarith [not_le.1 h])
      rw [this, one_smul]
  -- derivatives of the weighted cut off
  have hdd : HasFDerivAt en.region.distance
      (σ • (EuclideanSpace.proj 1 : PlaneCoord →L[ℝ] ℝ)) y := by
    have h0 : HasFDerivAt (fun z : PlaneCoord => z 1)
        (EuclideanSpace.proj 1 : PlaneCoord →L[ℝ] ℝ) y :=
      (EuclideanSpace.proj 1 : PlaneCoord →L[ℝ] ℝ).hasFDerivAt
    have h1 := (h0.sub_const N).const_mul σ
    exact h1.congr_of_eventuallyEq (Eventually.of_forall hdist)
  have hψd : HasFDerivAt (cut D e (T - 1)) (fderiv ℝ (cut D e (T - 1)) y) y :=
    ((cut_contDiff e (T - 1)).differentiable (by simp) y).hasFDerivAt
  have hαd := ((hdd.const_mul (-dw)).exp).mul hψd
  have hαv : ∀ v : PlaneCoord, fderiv ℝ α y v =
      q * fderiv ℝ (cut D e (T - 1)) y v + ψ * (q * (-dw * (σ * v 1))) := by
    intro v
    have h1 : HasFDerivAt α _ y := hαd
    rw [h1.fderiv]
    simp [hq, hψ]
  have ψ0 : fderiv ℝ (cut D e (T - 1)) y (planeDir 0) = 0 := by
    rw [cut_fderiv]
    have : (planeDir 0 : PlaneCoord) 1 = 0 := by simp [planeDir, EuclideanSpace.single_apply]
    rw [this, mul_zero, mul_zero]
  have α0 : fderiv ℝ α y (planeDir 0) = 0 := by
    rw [hαv, ψ0]
    have : (planeDir 0 : PlaneCoord) 1 = 0 := by simp [planeDir, EuclideanSpace.single_apply]
    rw [this]
    ring
  have α1 : fderiv ℝ α y (planeDir 1) = q * (-κ * ψ + ψ1) := by
    rw [hαv]
    have : (planeDir 1 : PlaneCoord) 1 = 1 := by simp [planeDir, EuclideanSpace.single_apply]
    rw [this, hκ, hψ1]
    ring
  set v : ι → ℝ := u n y with hv
  set h0 : ι → ℝ := fun i => H n i (1, 0) y with hh0
  set h1 : ι → ℝ := fun i => H n i (0, 1) y with hh1
  have hv00 : (fun i => H n i (0, 0) y) = v := funext fun i => (e3 i).symm
  have du0 : du 0 y = (q * ψ) • h0 := by
    funext i
    have h2 := (evalTerms_zero_one α (H n i) y).2.1
    show F i (1, 0) y = (q * ψ) * h0 i
    rw [hF]
    show evalTerms (termsXY α 0 1) (H n i) y = (q * ψ) * h0 i
    rw [h2, α0, zero_mul, add_zero]
  have du1 : du 1 y = (q * ψ) • h1 + (q * (-κ * ψ + ψ1)) • v := by
    funext i
    have h2 := (evalTerms_zero_one α (H n i) y).2.2
    have h3 : du 1 y i = F i (0, 1) y := by simp [hdu]
    rw [h3, hF]
    show evalTerms (termsXY α 1 0) (H n i) y =
      (q * ψ) * h1 i + (q * (-κ * ψ + ψ1)) * v i
    rw [h2, α1, ← e3 i]
  set A0 := en.op.A y 0 with hA0
  set A1 := en.op.A y 1 with hA1
  set Bm := en.op.B y with hBm
  set a1 := L.a₁ (y 0) with ha1
  set a0 := L.a₀ (y 0) with ha0
  set bm := L.b (y 0) with hbm
  have E1 : p • en.op.onJet y (α y • v) (fun d => du d y) =
      ψ • (A0 *ᵥ h0 + A1 *ᵥ (h1 - κ • v) + Bm *ᵥ v) + ψ1 • (A1 *ᵥ v) := by
    have h2 : α y = q * ψ := rfl
    unfold ChartFirstOrder.onJet
    rw [Fin.sum_univ_two]
    beta_reduce
    rw [du0, du1, h2, ← hA0, ← hA1, ← hBm]
    simp only [Matrix.mulVec_add, Matrix.mulVec_smul, Matrix.mulVec_sub, smul_add, smul_sub,
      smul_smul, hpq]
    module
  have E2 : cut D e T y • tgtWeighted D δb δm (η n) e y =
      ψ • (a0 *ᵥ h0 + a1 *ᵥ (h1 - κ • v) + bm *ᵥ v) := by
    rw [hχψ, ← e4]
    have hg' : g n y = M0 L (y 0) *ᵥ h0 + h1 + N0 L κ (y 0) *ᵥ v := by
      rw [e2]
      unfold ChartFirstOrder.onJet
      rw [Fin.sum_univ_two, Dinf_A_zero, Dinf_A_one, one_mulVec]
      rfl
    have hinv : a1 * a1⁻¹ = 1 := mul_nonsing_inv _ (isUnit_iff_ne_zero.2 (h₁ _))
    rw [hg']
    congr 1
    simp only [M0, N0, ← ha1, ← ha0, ← hbm, Matrix.mulVec_add, Matrix.sub_mulVec,
      Matrix.mulVec_sub, Matrix.mulVec_mulVec, ← Matrix.mul_assoc, hinv, Matrix.one_mul,
      Matrix.smul_mulVec_assoc, one_mulVec, Matrix.mulVec_smul]
    abel
  have E3 : farErr D e T κ (H n) y =
      ψ • ((A1 - a1) *ᵥ (h1 - κ • v) + (A0 - a0) *ᵥ h0 + (Bm - bm) *ᵥ v) := by
    funext i
    have h2 : ∀ j, H n j (0, 0) y = v j := fun j => (e3 j).symm
    simp only [farErr, ← hen_def, ← hL, ← hA0, ← hA1, ← hBm, ← ha1, ← ha0, ← hbm, ← hψ, h2,
      Pi.smul_apply, Pi.add_apply, smul_eq_mul, Matrix.mulVec, dotProduct, Matrix.sub_apply,
      Pi.sub_apply, hh0, hh1]
    rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib, Finset.mul_sum]
    exact Finset.sum_congr rfl fun j _ => by ring
  have E4 : farComp D e T (u n) y = ψ1 • (A1 *ᵥ v) := rfl
  have E0 : tgtWeighted D δb δm θ e y = p • θ.2 e y := rfl
  rw [E0, e1, E1, E2, E3, E4]
  simp only [Matrix.sub_mulVec, Matrix.mulVec_sub, Matrix.mulVec_smul]
  module

end ImplicitAtlas.Impl.Full.EL.CylindricalFredholm.Cokernel
end
