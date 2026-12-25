import Mathlib
import ImplicitAtlas.Impl.Full.XP.TerminalAnalysis.RecoveredFredholm.FloerEndMap.Tube.Comp.Mollify
import ImplicitAtlas.Impl.Full.EL.SobolevChartEmbedding.InteriorEstimate
import ImplicitAtlas.Impl.Full.XP.TerminalAnalysis.RecoveredFredholm.SectionExp.Product.Embedding.Subcritical.Words

noncomputable section
open ImplicitAtlas.Full.EL MeasureTheory Filter
open ImplicitAtlas.Full.EL.Impl.SobolevChartEmbedding.RieszKernel
open ImplicitAtlas.Full.EL.Impl.SobolevChartEmbedding.InteriorEstimate
open ImplicitAtlas.Impl.Full.XP.TerminalAnalysis.RecoveredFredholm.SectionExp.Product.Embedding.Subcritical
open scoped ContDiff ENNReal Topology
namespace ImplicitAtlas.Impl.Full.XP.TerminalAnalysis.RecoveredFredholm.FloerEndMap.Tube.Comp

private theorem word_standard {h : PlaneCoord → ℝ} (hsm : ∀ r : ℕ, ContDiff ℝ r h) :
    ∀ w : List (Fin 2), ∃ ab : ℕ × ℕ, ab.1 + ab.2 = w.length ∧
      chartWordDeriv (w.map planeDir) h = chartWordDeriv (chartDirectionWord ab) h
  | [] => ⟨(0,0), rfl, rfl⟩
  | d :: w => by
    obtain ⟨⟨a,b⟩,hs,he⟩ := word_standard hsm w
    fin_cases d
    · refine ⟨(a+1,b), by simp at hs ⊢; omega, ?_⟩
      change (fun x => fderiv ℝ (chartWordDeriv (w.map planeDir) h) x (planeDir 0)) = _
      rw [he, (wordDerivativeStep h hsm a b).2.1]
    · refine ⟨(a,b+1), by simp at hs ⊢; omega, ?_⟩
      change (fun x => fderiv ℝ (chartWordDeriv (w.map planeDir) h) x (planeDir 1)) = _
      rw [he, (wordDerivativeStep h hsm a b).2.2]

private theorem time_smooth : ContDiff ℝ ∞ (fun y : PlaneCoord => y 0) :=
  (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).contDiff

private theorem input_derivative_bound {n r : ℕ} {f : PlaneCoord → Fin n → ℝ}
    (hf : ContDiff ℝ ∞ f) (x : PlaneCoord) (M N : ℝ) (hM : 0 ≤ M) (hN : 0 ≤ N)
    (ht : ‖iteratedFDeriv ℝ r (fun y : PlaneCoord => y 0) x‖ ≤ M)
    (hi : ∀ i, ‖iteratedFDeriv ℝ r (fun y => f y i) x‖ ≤ N) :
    ‖iteratedFDeriv ℝ r (fun y : PlaneCoord => (y 0, f y)) x‖ ≤ M + N := by
  let g : PlaneCoord → ℝ × (Fin n → ℝ) := fun y => (y 0, f y)
  have hg : ContDiff ℝ ∞ g := time_smooth.prod hf
  have hfst : ∀ v : Fin r → PlaneCoord,
    (iteratedFDeriv ℝ r g x v).1 = iteratedFDeriv ℝ r (fun y : PlaneCoord => y 0) x v := by
    intro v
    have h := ContinuousLinearMap.iteratedFDeriv_comp_left (x := x) (i := r)
      (ContinuousLinearMap.fst ℝ ℝ (Fin n → ℝ)) hg.contDiffAt
      (by exact WithTop.coe_le_coe.mpr le_top)
    exact (DFunLike.congr_fun h v).symm
  have hsnd : ∀ (i : Fin n) (v : Fin r → PlaneCoord),
    (iteratedFDeriv ℝ r g x v).2 i = iteratedFDeriv ℝ r (fun y => f y i) x v := by
    intro i v
    let P : ℝ × (Fin n → ℝ) →L[ℝ] ℝ :=
      (ContinuousLinearMap.proj i).comp (ContinuousLinearMap.snd ℝ ℝ (Fin n → ℝ))
    have h := ContinuousLinearMap.iteratedFDeriv_comp_left (x := x) (i := r) P hg.contDiffAt
      (by exact WithTop.coe_le_coe.mpr le_top)
    exact (DFunLike.congr_fun h v).symm
  change ‖iteratedFDeriv ℝ r g x‖ ≤ M + N
  refine ContinuousMultilinearMap.opNorm_le_bound (add_nonneg hM hN) fun v => ?_
  rw [Prod.norm_def, max_le_iff]
  have hprod : 0 ≤ ∏ i, ‖v i‖ := Finset.prod_nonneg fun _ _ => norm_nonneg _
  constructor
  · rw [hfst]
    exact (ContinuousMultilinearMap.le_opNorm _ v).trans
      (mul_le_mul_of_nonneg_right (ht.trans (le_add_of_nonneg_right hN)) hprod)
  · apply (pi_norm_le_iff_of_nonneg (mul_nonneg (add_nonneg hM hN) hprod)).2
    intro i
    rw [hsnd]
    exact (ContinuousMultilinearMap.le_opNorm _ v).trans
      (mul_le_mul_of_nonneg_right ((hi i).trans (le_add_of_nonneg_left hM)) hprod)

private theorem ofReal_input_sq {E : Type} [NormedAddCommGroup E] (a : E) :
    ENNReal.ofReal (‖a‖ ^ (2 : ℕ)) = (‖a‖₊ : ℝ≥0∞) ^ (2 : ℝ) := by
  rw [ENNReal.ofReal_pow (norm_nonneg _) 2, show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num, ENNReal.rpow_natCast]
  change ENNReal.ofReal (↑‖a‖₊ : ℝ) ^ 2 = _
  rw [ENNReal.ofReal_coe_nnreal]

private theorem normPow_le {U : Set PlaneCoord} (hU : IsOpen U) (k : ℕ)
    (h : PlaneCoord → ℝ) (hs : ContDiff ℝ ∞ h) (R : ℝ≥0∞) (hR : R ≠ ⊤)
    (hn : chartSobolevENorm U k 2 h ≤ R) :
    IsChartSobolev U k 2 h ∧ ∀ ab ∈ chartMultiIndices k,
      (∫⁻ y in U, ENNReal.ofReal (‖chartWordDeriv (chartDirectionWord ab) h y‖^2)) ≤ R^(2:ℝ) := by
  have hjet : ∃ G, HasChartWeakJet U k 2 h G := by
    by_contra hn'
    push_neg at hn'
    have ht : chartSobolevNormPow U k 2 h = ⊤ := by
      unfold chartSobolevNormPow
      simp [hn']
    have htop : chartSobolevENorm U k 2 h = ⊤ := by
      unfold chartSobolevENorm
      rw [ht]
      exact ENNReal.top_rpow_of_pos (by norm_num)
    exact hR (top_le_iff.mp (htop ▸ hn))
  obtain ⟨G,hG⟩ := hjet
  refine ⟨⟨G,hG⟩, ?_⟩
  have hE : chartJetNormPow U k 2 G ^ (1 / (2:ℝ≥0∞).toReal) ≤ R := by
    rw [← weakJetNormAgreement_ae U hU k 2 h G hG]
    exact hn
  have hpow := ENNReal.rpow_le_rpow hE (by norm_num : 0 ≤ (2:ℝ))
  rw [← ENNReal.rpow_mul] at hpow
  norm_num [ENNReal.rpow_one] at hpow
  intro ab hab
  have hEq : chartWordDeriv (chartDirectionWord ab) h =ᵐ[volume.restrict U] G ab :=
    weakWordUnique_ae U hU _ h h _ _ Filter.EventuallyEq.rfl
      (smoothWordWeak hU hs (chartDirectionWord ab)).2 (hG ab hab).1
  calc
    _ = ∫⁻ y in U, (‖G ab y‖₊ : ℝ≥0∞) ^ (2:ℝ) := by
      apply lintegral_congr_ae
      filter_upwards [hEq] with y hy
      rw [hy, ofReal_input_sq]
    _ ≤ chartJetNormPow U k 2 G := by
      unfold chartJetNormPow
      simpa only [ENNReal.toReal_ofNat] using Finset.single_le_sum
        (f := fun b => ∫⁻ y in U, (‖G b y‖₊ : ℝ≥0∞) ^ (2:ℝ))
        (fun _ _ => zero_le _) hab
    _ ≤ _ := by simpa using hpow

theorem smoothInputBounds :
    ∀ (n k : ℕ) (hk : 4 ≤ k) (U V : Set PlaneCoord)
      (hU : IsOpen U) (hV : IsOpen V) (hVU : IsChartRelCompact V U)
      (R : ℝ≥0∞) (hR : R ≠ ⊤),
      ∃ L : ℝ, 0 ≤ L ∧ ∃ B : ℝ≥0∞, B ≠ ⊤ ∧
        ∀ f : PlaneCoord → Fin n → ℝ, ContDiff ℝ ∞ f →
          (∑ i, chartSobolevENorm U k 2 (fun y => f y i)) ≤ R →
          let g : PlaneCoord → ℝ × (Fin n → ℝ) := fun y => (y 0, f y)
          ContDiff ℝ ∞ g ∧
          (∀ x ∈ V, ∀ r : ℕ, r ≤ k - 2 → ‖iteratedFDeriv ℝ r g x‖ ≤ L) ∧
          (∀ r : ℕ, r ≤ k →
            (∫⁻ x in V, (‖iteratedFDeriv ℝ r g x‖₊ : ℝ≥0∞) ^ (2 : ℝ)) ≤ B) := by
  classical
  intro n k hk U V hU hV hVU R hR
  have hVsub : V ⊆ U := subset_closure.trans hVU.2
  have hVfin : volume V ≠ ⊤ := ((measure_mono subset_closure).trans_lt hVU.1.measure_lt_top).ne
  have h2 : IsSobolevExponent 2 := ⟨by norm_num, ENNReal.ofNat_ne_top.lt_top⟩
  have hk2 : 2 ≤ k := by omega
  have hcond : ChartSobolevPointwiseCondition k (k-2) 2 := by
    unfold ChartSobolevPointwiseCondition
    rw [Nat.cast_sub hk2, ENNReal.toReal_ofNat]
    norm_num
  obtain ⟨C,hC,hest⟩ := interiorChartEstimate U hU k (k-2) 2 h2 hcond V hV hVU
  have htB : ∀ r : ℕ, ∃ M : ℝ, ∀ x ∈ closure V,
      ‖iteratedFDeriv ℝ r (fun y : PlaneCoord => y 0) x‖ ≤ M := by
    intro r
    exact hVU.1.exists_bound_of_continuousOn
      (ContDiff.continuous_iteratedFDeriv (by exact WithTop.coe_le_coe.mpr le_top) time_smooth).continuousOn
  choose M hM using htB
  let M0 : ℝ := ∑ r ∈ Finset.range (k+1), max 0 (M r)
  have hM0 : 0 ≤ M0 := Finset.sum_nonneg (fun _ _ => le_max_left _ _)
  have ht0 : ∀ x ∈ V, ∀ r ≤ k, ‖iteratedFDeriv ℝ r (fun y : PlaneCoord => y 0) x‖ ≤ M0 := by
    intro x hx r hr
    exact ((hM r x (subset_closure hx)).trans (le_max_right _ _)).trans
      (Finset.single_le_sum (f := fun j => max 0 (M j)) (fun _ _ => le_max_left _ _) (Finset.mem_range.mpr (by omega : r < k+1)))
  let N : ℝ := 1 + ∑ r ∈ Finset.range (k+1), (Fintype.card (Fin r → Fin 2) : ℝ)
  have hN0 : 0 ≤ N := by dsimp [N]; positivity
  have hN : ∀ r ≤ k, (Fintype.card (Fin r → Fin 2) : ℝ) ≤ N := by
    intro r hr
    have hh := Finset.single_le_sum (f := fun j => (Fintype.card (Fin j → Fin 2) : ℝ))
      (s := Finset.range (k+1)) (fun _ _ => by positivity)
      (Finset.mem_range.mpr (by omega : r < k+1))
    dsimp [N]
    linarith
  let F0 : ℝ := (2:ℝ)^k * N
  have hF0 : 0 ≤ F0 := by dsimp [F0]; positivity
  let D : ℝ := M0 + F0
  have hD : 0 ≤ D := add_nonneg hM0 hF0
  let T : ℝ≥0∞ := ∑ i : Fin n, ∑ ab ∈ chartMultiIndices k, R ^ (2:ℝ)
  have hT : T ≠ ⊤ := ENNReal.sum_ne_top.2 fun _ _ =>
    ENNReal.sum_ne_top.2 fun _ _ => ENNReal.rpow_ne_top_of_nonneg (by norm_num) hR
  refine ⟨M0 + C * R.toReal, add_nonneg hM0 (mul_nonneg hC.le ENNReal.toReal_nonneg),
    ENNReal.ofReal (D^2) * (volume V + T),
    ENNReal.mul_ne_top ENNReal.ofReal_ne_top (ENNReal.add_ne_top.2 ⟨hVfin,hT⟩), ?_⟩
  intro f hf hn
  have hfi : ∀ i, ContDiff ℝ ∞ (fun y => f y i) := contDiff_pi.mp hf
  have hni : ∀ i, chartSobolevENorm U k 2 (fun y => f y i) ≤ R := fun i =>
    (Finset.single_le_sum (f := fun i => chartSobolevENorm U k 2 (fun y => f y i))
      (fun _ _ => zero_le _) (Finset.mem_univ i)).trans hn
  let W : Fin n → ℕ × ℕ → PlaneCoord → ℝ := fun i ab => chartWordDeriv (chartDirectionWord ab) (fun y => f y i)
  have hW : ∀ i ab, ContDiff ℝ ∞ (W i ab) := fun i ab =>
    (smoothWordWeak hU (hfi i) (chartDirectionWord ab)).1
  have hscalar : ∀ i, IsChartSobolev U k 2 (fun y => f y i) ∧ ∀ ab ∈ chartMultiIndices k,
      (∫⁻ y in U, ENNReal.ofReal (‖W i ab y‖^2)) ≤ R ^ (2:ℝ) := fun i =>
    normPow_le hU k _ (hfi i) R hR (hni i)
  refine ⟨time_smooth.prod hf, ?_, ?_⟩
  · intro x hx r hr
    apply input_derivative_bound hf x M0 (C * R.toReal) hM0 (mul_nonneg hC.le ENNReal.toReal_nonneg)
      (ht0 x hx r (by omega))
    intro i
    exact ((hest _ (hscalar i).1 ((contDiff_infty.mp (hfi i) (k-2)).contDiffOn)
      x (subset_closure hx)).2 r hr).trans
      (mul_le_mul_of_nonneg_left (ENNReal.toReal_mono hR (hni i)) hC.le)
  · intro r hr
    let Z : PlaneCoord → ℝ≥0∞ := fun y => 1 + ∑ i : Fin n,
      ∑ ab ∈ chartMultiIndices k, ENNReal.ofReal (‖W i ab y‖ ^ 2)
    have hZbound : (∫⁻ y in V, Z y) ≤ volume V + T := by
      have hmeas : ∀ i ab, Measurable fun y => ENNReal.ofReal (‖W i ab y‖^2) := by
        intro i ab
        simpa [pow_two] using (((hW i ab).continuous.norm.measurable.mul
          (hW i ab).continuous.norm.measurable).ennreal_ofReal)
      have hmi : ∀ i : Fin n, Measurable fun y => ∑ ab ∈ chartMultiIndices k,
          ENNReal.ofReal (‖W i ab y‖^2) := fun i =>
        Finset.measurable_sum _ fun ab _ => hmeas i ab
      unfold Z
      rw [lintegral_add_left measurable_const, lintegral_const, one_mul, Measure.restrict_apply_univ,
        lintegral_finset_sum Finset.univ (fun i _ => hmi i)]
      apply add_le_add_left
      unfold T
      apply Finset.sum_le_sum
      intro i _
      rw [lintegral_finset_sum _ (fun ab _ => hmeas i ab)]
      exact Finset.sum_le_sum fun ab hab =>
        (lintegral_mono_set hVsub).trans ((hscalar i).2 ab hab)
    have hpoint : ∀ x ∈ V, ENNReal.ofReal
        (‖iteratedFDeriv ℝ r (fun y : PlaneCoord => (y 0, f y)) x‖^2) ≤
        ENNReal.ofReal (D^2) * Z x := by
      intro x hx
      let S : ℝ := 1 + ∑ i : Fin n, ∑ ab ∈ chartMultiIndices k, ‖W i ab x‖^2
      have hS1 : 1 ≤ S := by
        dsimp [S]
        have hsum : 0 ≤ ∑ i : Fin n, ∑ ab ∈ chartMultiIndices k, ‖W i ab x‖^2 :=
          Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _
        exact le_add_of_nonneg_right hsum
      have hS0 : 0 ≤ S := by linarith
      let H := Real.sqrt S
      have hH : 1 ≤ H := (Real.le_sqrt (by norm_num) hS0).2 (by norm_num; exact hS1)
      have hH0 : 0 ≤ H := by linarith
      have hcanon : ∀ i ab, ab ∈ chartMultiIndices k → ‖W i ab x‖ ≤ H := by
        intro i ab hab
        apply (Real.le_sqrt (norm_nonneg _) hS0).2
        have hh1 : ‖W i ab x‖^2 ≤ ∑ ab' ∈ chartMultiIndices k, ‖W i ab' x‖^2 :=
          Finset.single_le_sum (f := fun ab' => ‖W i ab' x‖^2) (fun _ _ => sq_nonneg _) hab
        have hh2 : (∑ ab' ∈ chartMultiIndices k, ‖W i ab' x‖^2) ≤
          ∑ i' : Fin n, ∑ ab' ∈ chartMultiIndices k, ‖W i' ab' x‖^2 :=
          Finset.single_le_sum (f := fun i' => ∑ ab' ∈ chartMultiIndices k, ‖W i' ab' x‖^2) (fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _) (Finset.mem_univ i)
        exact (hh1.trans hh2).trans (le_add_of_nonneg_left zero_le_one)
      have hfir : ∀ i, ‖iteratedFDeriv ℝ r (fun y => f y i) x‖ ≤ F0 * H := by
        intro i
        have hs := contDiff_infty.mp (hfi i)
        refine (norm_iteratedFDeriv_le r _ hs x).trans ?_
        have hw : ∀ v : Fin r → Fin 2,
            |chartWordDeriv (List.ofFn fun a => planeDir (v a)) (fun y => f y i) x| ≤ H := by
          intro v
          obtain ⟨ab,hab,he⟩ := word_standard hs (List.ofFn v)
          have hmem : ab ∈ chartMultiIndices k := by
            simp only [List.length_ofFn] at hab
            simp only [chartMultiIndices, Finset.mem_filter, Finset.mem_product, Finset.mem_range]
            omega
          have he' : List.ofFn (fun a => planeDir (v a)) = (List.ofFn v).map planeDir :=
            (List.map_ofFn v planeDir).symm
          rw [he',he]
          exact hcanon i ab hmem
        calc
          _ ≤ (2:ℝ)^r * ∑ _v : Fin r → Fin 2, H :=
            mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun v _ => hw v) (by positivity)
          _ = (2:ℝ)^r * ((Fintype.card (Fin r → Fin 2) : ℝ) * H) := by simp
          _ ≤ F0 * H := by
            dsimp [F0]
            rw [mul_assoc]
            exact mul_le_mul (pow_le_pow_right₀ (by norm_num) hr)
              (mul_le_mul_of_nonneg_right (hN r hr) hH0) (by positivity) (by positivity)
      have hbe : ‖iteratedFDeriv ℝ r (fun y : PlaneCoord => (y 0, f y)) x‖ ≤ D * H :=
        (input_derivative_bound hf x M0 (F0*H) hM0 (mul_nonneg hF0 hH0) (ht0 x hx r hr) hfir).trans (by
          dsimp [D]
          nlinarith [mul_nonneg hM0 (sub_nonneg.mpr hH)])
      have hsq : ‖iteratedFDeriv ℝ r (fun y : PlaneCoord => (y 0, f y)) x‖ ^ (2:ℕ) ≤ D^2*S :=
        (pow_le_pow_left₀ (norm_nonneg _) hbe 2).trans_eq (by rw [mul_pow]; dsimp [H]; rw [Real.sq_sqrt hS0])
      have hh := ENNReal.ofReal_le_ofReal hsq
      rw [ENNReal.ofReal_mul (sq_nonneg _)] at hh
      have hS : ENNReal.ofReal S = Z x := by
        dsimp [S,Z]
        rw [ENNReal.ofReal_add (by norm_num) (Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _),
          ENNReal.ofReal_one, ENNReal.ofReal_sum_of_nonneg (fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _)]
        congr 1
        apply Finset.sum_congr rfl
        intro i _
        exact ENNReal.ofReal_sum_of_nonneg (fun _ _ => sq_nonneg _)
      rwa [hS] at hh
    calc
      _ = ∫⁻ x in V, ENNReal.ofReal (‖iteratedFDeriv ℝ r (fun y : PlaneCoord => (y 0, f y)) x‖^2) := by
        apply lintegral_congr
        intro x
        exact (ofReal_input_sq _).symm
      _ ≤ ∫⁻ x in V, ENNReal.ofReal (D^2) * Z x := setLIntegral_mono' hV.measurableSet hpoint
      _ = ENNReal.ofReal (D^2) * ∫⁻ x in V, Z x :=
        lintegral_const_mul' _ _ ENNReal.ofReal_ne_top
      _ ≤ _ := mul_le_mul_left' hZbound _

end ImplicitAtlas.Impl.Full.XP.TerminalAnalysis.RecoveredFredholm.FloerEndMap.Tube.Comp
end
