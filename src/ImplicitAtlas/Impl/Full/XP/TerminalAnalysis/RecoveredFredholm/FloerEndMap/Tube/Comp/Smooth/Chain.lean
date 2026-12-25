import Mathlib
import ImplicitAtlas.Specs.Full.EL.NormalizedSobolev

noncomputable section
open ImplicitAtlas.Full.EL MeasureTheory Filter
open scoped ContDiff ENNReal Topology
namespace ImplicitAtlas.Impl.Full.XP.TerminalAnalysis.RecoveredFredholm.FloerEndMap.Tube.Comp

private theorem highPart_unique {k r : ℕ} (hk : 4 ≤ k) (hr : r ≤ k)
    (c : OrderedFinpartition r) (i j : Fin c.length)
    (hi : k - 2 < c.partSize i) (hj : k - 2 < c.partSize j) : i = j := by
  classical
  by_contra hij
  have hs : ∑ a : Fin c.length, c.partSize a = r := by
    simpa [Fintype.card_sigma] using Fintype.card_congr c.equivSigma
  have hh : c.partSize i + c.partSize j ≤ r := by
    calc
      _ = ∑ a ∈ ({i,j} : Finset (Fin c.length)), c.partSize a := by simp [hij]
      _ ≤ ∑ a : Fin c.length, c.partSize a := Finset.sum_le_sum_of_subset_of_nonneg
        (Finset.subset_univ _) (fun a _ _ => Nat.zero_le _)
      _ = r := hs
  omega

private theorem partition_product_bound {k r : ℕ} (hk : 4 ≤ k) (hr : r ≤ k)
    (c : OrderedFinpartition r) (a : ℕ → ℝ) (D H : ℝ)
    (hD : 1 ≤ D) (hH : 1 ≤ H) (ha0 : ∀ s, 0 ≤ a s)
    (hlo : ∀ s ≤ k - 2, a s ≤ D) (hhi : ∀ s ≤ k, a s ≤ H) :
    (∏ i : Fin c.length, a (c.partSize i)) ≤ D ^ k * H := by
  classical
  have hD0 : 0 ≤ D := by linarith
  by_cases hex : ∃ i : Fin c.length, k - 2 < c.partSize i
  · obtain ⟨i,hi⟩ := hex
    have hlow : ∀ j ∈ (Finset.univ : Finset (Fin c.length)).erase i,
        a (c.partSize j) ≤ D := by
      intro j hj
      apply hlo
      by_contra h
      exact (Finset.mem_erase.mp hj).1 (highPart_unique hk hr c j i (by omega) hi)
    have hpr : (∏ j ∈ (Finset.univ : Finset (Fin c.length)).erase i, a (c.partSize j)) ≤ D ^ k := by
      calc
        _ ≤ ∏ j ∈ (Finset.univ : Finset (Fin c.length)).erase i, D :=
          Finset.prod_le_prod (fun j _ => ha0 _) hlow
        _ = D ^ ((Finset.univ : Finset (Fin c.length)).erase i).card := by simp
        _ ≤ D ^ k := by
          apply pow_le_pow_right₀ hD
          have hh := Finset.card_le_card (Finset.erase_subset i (Finset.univ : Finset (Fin c.length)))
          simp only [Finset.card_univ, Fintype.card_fin] at hh
          exact hh.trans (c.length_le.trans hr)
    rw [← Finset.prod_erase_mul Finset.univ (fun j => a (c.partSize j)) (Finset.mem_univ i)]
    exact mul_le_mul hpr (hhi _ ((c.partSize_le i).trans hr)) (ha0 _) (pow_nonneg hD0 _)
  · push_neg at hex
    calc
      _ ≤ ∏ j : Fin c.length, D :=
        Finset.prod_le_prod (fun j _ => ha0 _) (fun j _ => hlo _ (hex j))
      _ = D ^ c.length := by simp
      _ ≤ D ^ k := pow_le_pow_right₀ hD (c.length_le.trans hr)
      _ ≤ D ^ k * H := le_mul_of_one_le_right (pow_nonneg hD0 _) hH

private theorem compact_derivative_bound {E F : Type} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F]
    (φ : E → F) (hφ : ContDiff ℝ ∞ φ) (hc : HasCompactSupport φ) (r : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ y, ‖iteratedFDeriv ℝ r φ y‖ ≤ C := by
  have hcont : Continuous (iteratedFDeriv ℝ r φ) :=
    ContDiff.continuous_iteratedFDeriv (by exact WithTop.coe_le_coe.mpr le_top) hφ
  obtain ⟨C,hC⟩ := hc.isCompact.exists_bound_of_continuousOn hcont.continuousOn
  refine ⟨max 0 C, le_max_left _ _, fun y => ?_⟩
  by_cases hy : y ∈ tsupport φ
  · exact (hC y hy).trans (le_max_right _ _)
  · have hzero : iteratedFDeriv ℝ r φ y = 0 := by
      by_contra hn
      exact hy (support_iteratedFDeriv_subset r hn)
    rw [hzero, norm_zero]
    exact le_max_left _ _

private theorem ofReal_norm_sq {E : Type} [NormedAddCommGroup E] (a : E) :
    ENNReal.ofReal (‖a‖ ^ (2 : ℕ)) = (‖a‖₊ : ℝ≥0∞) ^ (2 : ℝ) := by
  rw [ENNReal.ofReal_pow (norm_nonneg _) 2, show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num, ENNReal.rpow_natCast]
  change ENNReal.ofReal (↑‖a‖₊ : ℝ) ^ 2 = _
  rw [ENNReal.ofReal_coe_nnreal]

theorem smoothChainPointwise :
    ∀ (n m k : ℕ) (hk : 4 ≤ k) (Φ : ℝ × (Fin n → ℝ) → Fin m → ℝ)
      (hΦ : ContDiff ℝ ∞ Φ) (hcs : HasCompactSupport Φ) (L : ℝ) (hL : 0 ≤ L),
      ∃ A : ℝ≥0∞, A ≠ ⊤ ∧
        ∀ (g : PlaneCoord → ℝ × (Fin n → ℝ)), ContDiff ℝ ∞ g →
          ∀ x : PlaneCoord, (∀ r : ℕ, r ≤ k - 2 → ‖iteratedFDeriv ℝ r g x‖ ≤ L) →
          ∀ r : ℕ, r ≤ k →
            (‖iteratedFDeriv ℝ r (Φ ∘ g) x‖₊ : ℝ≥0∞) ^ (2 : ℝ) ≤
              A * (1 + ∑ s ∈ Finset.range (k + 1),
                (‖iteratedFDeriv ℝ s g x‖₊ : ℝ≥0∞) ^ (2 : ℝ)) := by
  classical
  intro n m k hk Φ hΦ hcs L hL
  choose C hC0 hC using fun r : ℕ => compact_derivative_bound Φ hΦ hcs r
  let M : ℝ := 1 + ∑ j ∈ Finset.range (k+1), C j
  have hM : 0 ≤ M := by
    dsimp [M]
    exact add_nonneg zero_le_one (Finset.sum_nonneg fun j _ => hC0 j)
  have hMmax : ∀ j ≤ k, ∀ y, ‖iteratedFDeriv ℝ j Φ y‖ ≤ M := by
    intro j hj y
    have hh := Finset.single_le_sum (f := C) (s := Finset.range (k+1))
      (fun i _ => hC0 i) (Finset.mem_range.mpr (by omega : j < k+1))
    exact (hC j y).trans (by dsimp [M]; linarith)
  let N : ℝ := 1 + ∑ j ∈ Finset.range (k+1), (Fintype.card (OrderedFinpartition j) : ℝ)
  have hN : 0 ≤ N := by dsimp [N]; positivity
  have hNmax : ∀ r ≤ k, (Fintype.card (OrderedFinpartition r) : ℝ) ≤ N := by
    intro r hr
    have hh := Finset.single_le_sum (f := fun j => (Fintype.card (OrderedFinpartition j) : ℝ))
      (s := Finset.range (k+1)) (fun i _ => by positivity)
      (Finset.mem_range.mpr (by omega : r < k+1))
    dsimp [N]
    linarith
  let D : ℝ := max 1 L
  have hD : 1 ≤ D := le_max_left _ _
  have hD0 : 0 ≤ D := by linarith
  let K : ℝ := N * M * D ^ k
  have hK0 : 0 ≤ K := by dsimp [K]; positivity
  refine ⟨ENNReal.ofReal (K^2), ENNReal.ofReal_ne_top, ?_⟩
  intro g hg x hlo r hr
  let a : ℕ → ℝ := fun s => ‖iteratedFDeriv ℝ s g x‖
  have ha0 : ∀ s, 0 ≤ a s := fun _ => norm_nonneg _
  let S : ℝ := 1 + ∑ s ∈ Finset.range (k+1), (a s)^2
  have hS1 : 1 ≤ S := by
    dsimp [S]
    have hh : 0 ≤ ∑ s ∈ Finset.range (k+1), (a s)^2 := Finset.sum_nonneg (fun _ _ => sq_nonneg _)
    linarith
  have hS0 : 0 ≤ S := by linarith
  let H : ℝ := Real.sqrt S
  have hH : 1 ≤ H := (Real.le_sqrt (by norm_num) hS0).2 (by norm_num; exact hS1)
  have hH0 : 0 ≤ H := by linarith
  have hhi : ∀ s ≤ k, a s ≤ H := by
    intro s hs
    apply (Real.le_sqrt (ha0 s) hS0).2
    have hh := Finset.single_le_sum (f := fun i => (a i)^2) (s := Finset.range (k+1))
      (fun i _ => sq_nonneg _) (Finset.mem_range.mpr (by omega : s < k+1))
    change a s ^ 2 ≤ ∑ i ∈ Finset.range (k+1), a i ^ 2 at hh
    exact hh.trans (by dsimp [S]; linarith)
  have hlo' : ∀ s ≤ k-2, a s ≤ D := fun s hs => (hlo s hs).trans (le_max_right _ _)
  have hbound : ‖iteratedFDeriv ℝ r (Φ ∘ g) x‖ ≤ K * H := by
    rw [iteratedFDeriv_comp hΦ.contDiffAt hg.contDiffAt (by exact WithTop.coe_le_coe.mpr le_top)]
    change ‖∑ c : OrderedFinpartition r, c.compAlongOrderedFinpartition
      (iteratedFDeriv ℝ c.length Φ (g x)) (fun i => iteratedFDeriv ℝ (c.partSize i) g x)‖ ≤ _
    calc
      _ ≤ ∑ c : OrderedFinpartition r, ‖c.compAlongOrderedFinpartition
        (iteratedFDeriv ℝ c.length Φ (g x)) (fun i => iteratedFDeriv ℝ (c.partSize i) g x)‖ :=
        norm_sum_le _ _
      _ ≤ ∑ _c : OrderedFinpartition r, M * (D ^ k * H) := by
        apply Finset.sum_le_sum
        intro c _
        refine (c.norm_compAlongOrderedFinpartition_le _ _).trans ?_
        exact mul_le_mul (hMmax c.length (c.length_le.trans hr) (g x))
          (partition_product_bound hk hr c a D H hD hH ha0 hlo' hhi)
          (Finset.prod_nonneg fun _ _ => norm_nonneg _) hM
      _ = (Fintype.card (OrderedFinpartition r) : ℝ) * (M * (D ^ k * H)) := by simp
      _ ≤ K * H := by
        calc
          _ ≤ N * (M * (D ^ k * H)) :=
            mul_le_mul_of_nonneg_right (hNmax r hr) (by positivity)
          _ = K * H := by dsimp [K]; ring
  have hsq : ‖iteratedFDeriv ℝ r (Φ ∘ g) x‖ ^ (2 : ℕ) ≤ K^2 * S := by
    calc
      _ ≤ (K * H)^2 := by
        exact pow_le_pow_left₀ (norm_nonneg _) hbound 2
      _ = K^2 * S := by rw [mul_pow]; dsimp [H]; rw [Real.sq_sqrt hS0]
  have hh := ENNReal.ofReal_le_ofReal hsq
  rw [ofReal_norm_sq, ENNReal.ofReal_mul (sq_nonneg _)] at hh
  have hsum : ENNReal.ofReal S =
      1 + ∑ s ∈ Finset.range (k+1), (‖iteratedFDeriv ℝ s g x‖₊ : ℝ≥0∞) ^ (2 : ℝ) := by
    dsimp [S, a]
    rw [ENNReal.ofReal_add (by norm_num) (Finset.sum_nonneg fun _ _ => sq_nonneg _),
      ENNReal.ofReal_one, ENNReal.ofReal_sum_of_nonneg (fun _ _ => sq_nonneg _)]
    simp only [ofReal_norm_sq]
  rwa [hsum] at hh

end ImplicitAtlas.Impl.Full.XP.TerminalAnalysis.RecoveredFredholm.FloerEndMap.Tube.Comp
end
