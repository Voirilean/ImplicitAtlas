import Mathlib
import ImplicitAtlas.Specs.Full.EL.FloerNormContinuityPieces
import ImplicitAtlas.Impl.Full.XP.TerminalAnalysis.RecoveredFredholm.FloerEndMap.Tube.Comp.Extend
import ImplicitAtlas.Impl.Full.XP.TerminalAnalysis.RecoveredFredholm.FloerEndMap.Tube.Comp.Mollify
import ImplicitAtlas.Impl.Full.XP.TerminalAnalysis.RecoveredFredholm.FloerEndMap.Tube.Comp.Smooth.Input
import ImplicitAtlas.Impl.Full.XP.TerminalAnalysis.RecoveredFredholm.FloerEndMap.Tube.Comp.Closed

/-!
# Uniform Sobolev composition bound (Pardon §C.4, §C.13)

Proves `FloerUniformCompositionBound`: for a smooth function `Φ` on an open neighborhood `W` of a
compact set `K`, the `W^{k,2}(V)` norm of `y ↦ Φ (y 0, f y)` is bounded by `C * M`, where `M` is
the `C^k` bound of `Φ` on `K` and `C` depends only on `(n, k, U, V, K, R)`.
-/

noncomputable section

open ImplicitAtlas.Full.EL MeasureTheory Filter Metric Set
open ImplicitAtlas.Full.EL.Impl.SobolevChartEmbedding.RieszKernel (chartWordDeriv chartWordDeriv_eq_iteratedFDeriv)
open ImplicitAtlas.Full.EL.Impl.SobolevChartEmbedding.Mollifier
open ImplicitAtlas.Full.EL.Impl.SobolevChartBanach
open ImplicitAtlas.Impl.Full.XP.TerminalAnalysis.RecoveredFredholm.Elliptic.Normalization
open ImplicitAtlas.Impl.Full.XP.TerminalAnalysis.RecoveredFredholm.FloerEndMap.Tube.Comp
open scoped ContDiff ENNReal Topology

namespace ImplicitAtlas.Impl.Full.XP.Completion.FredholmAnalysis.FloerLinearization.Continuity.Norms.Comp

private theorem index_mem {k a b : ℕ} :
    (a, b) ∈ chartMultiIndices k ↔ a + b ≤ k := by
  simp [chartMultiIndices]
  omega

private theorem highPart_unique {k r : ℕ} (hk : 4 ≤ k) (hr : r ≤ k)
    (c : OrderedFinpartition r) (i j : Fin c.length)
    (hi : k - 2 < c.partSize i) (hj : k - 2 < c.partSize j) : i = j := by
  classical
  by_contra hij
  have hs : ∑ a : Fin c.length, c.partSize a = r := by
    simpa [Fintype.card_sigma] using Fintype.card_congr c.equivSigma
  have hh : c.partSize i + c.partSize j ≤ r := by
    calc
      _ = ∑ a ∈ ({i, j} : Finset (Fin c.length)), c.partSize a := by simp [hij]
      _ ≤ ∑ a : Fin c.length, c.partSize a := Finset.sum_le_sum_of_subset_of_nonneg
        (Finset.subset_univ _) (fun _ _ _ => Nat.zero_le _)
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
  · obtain ⟨i, hi⟩ := hex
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

private theorem ofReal_norm_sq {E : Type} [NormedAddCommGroup E] (a : E) :
    ENNReal.ofReal (‖a‖ ^ (2 : ℕ)) = (‖a‖₊ : ℝ≥0∞) ^ (2 : ℝ) := by
  rw [ENNReal.ofReal_pow (norm_nonneg _) 2, show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num,
    ENNReal.rpow_natCast]
  change ENNReal.ofReal (↑‖a‖₊ : ℝ) ^ 2 = _
  rw [ENNReal.ofReal_coe_nnreal]

private theorem scalarWord_bound_real {u : PlaneCoord → ℝ}
    (hu : ContDiff ℝ ∞ u) (ab : ℕ × ℕ) (x : PlaneCoord) :
    ‖chartWordDeriv (chartDirectionWord ab) u x‖ ≤
      ‖iteratedFDeriv ℝ (ab.1 + ab.2) u x‖ := by
  let w := chartDirectionWord ab
  have hwlen : w.length = ab.1 + ab.2 := by simp [w, chartDirectionWord]
  have hwUnit (i : Fin w.length) : ‖w.get i‖ = 1 := by
    have hi := List.get_mem w i
    change w.get i ∈ List.replicate ab.1 (planeDir 0) ++
      List.replicate ab.2 (planeDir 1) at hi
    rcases List.mem_append.mp hi with h | h
    · rw [(List.mem_replicate.mp h).2, planeDir, EuclideanSpace.norm_single]
      norm_num
    · rw [(List.mem_replicate.mp h).2, planeDir, EuclideanSpace.norm_single]
      norm_num
  change ‖chartWordDeriv w u x‖ ≤ _
  rw [chartWordDeriv_eq_iteratedFDeriv w u (fun _ => hu.of_le (by exact_mod_cast le_top)),
    ← hwlen]
  have hp : (∏ i : Fin w.length, ‖w.get i‖) = 1 :=
    Finset.prod_eq_one fun i _ => hwUnit i
  have hh := (iteratedFDeriv ℝ w.length u x).le_opNorm (fun i => w.get i)
  rwa [hp, mul_one] at hh

/-- Pointwise chain-rule bound with constant linear in `M'`, requiring the derivative bound on `Φ'`
only at the point `g x`. -/
private theorem chainPointwise_linear (n k : ℕ) (hk : 4 ≤ k) (L : ℝ) :
    let N : ℝ := 1 + ∑ j ∈ Finset.range (k + 1), (Fintype.card (OrderedFinpartition j) : ℝ)
    let K0 : ℝ := N * (max 1 L) ^ k
    0 ≤ K0 ∧
    ∀ (Φ' : ℝ × (Fin n → ℝ) → ℝ), ContDiff ℝ ∞ Φ' →
      ∀ (M' : ℝ), 0 ≤ M' →
      ∀ (g : PlaneCoord → ℝ × (Fin n → ℝ)), ContDiff ℝ ∞ g →
      ∀ (x : PlaneCoord),
        (∀ r ≤ k, ‖iteratedFDeriv ℝ r Φ' (g x)‖ ≤ M') →
        (∀ r ≤ k - 2, ‖iteratedFDeriv ℝ r g x‖ ≤ L) →
        ∀ r ≤ k,
          (‖iteratedFDeriv ℝ r (Φ' ∘ g) x‖₊ : ℝ≥0∞) ^ (2 : ℝ) ≤
            ENNReal.ofReal ((K0 * M') ^ 2) *
              (1 + ∑ s ∈ Finset.range (k + 1),
                (‖iteratedFDeriv ℝ s g x‖₊ : ℝ≥0∞) ^ (2 : ℝ)) := by
  classical
  dsimp only
  set N : ℝ := 1 + ∑ j ∈ Finset.range (k + 1), (Fintype.card (OrderedFinpartition j) : ℝ)
  set D : ℝ := max 1 L
  set K0 : ℝ := N * D ^ k
  have hD : 1 ≤ D := le_max_left _ _
  have hD0 : 0 ≤ D := by linarith
  have hN : 0 ≤ N := by dsimp [N]; positivity
  have hNmax : ∀ r ≤ k, (Fintype.card (OrderedFinpartition r) : ℝ) ≤ N := by
    intro r hr
    have hh := Finset.single_le_sum
      (f := fun j => (Fintype.card (OrderedFinpartition j) : ℝ))
      (s := Finset.range (k + 1)) (fun _ _ => by positivity)
      (Finset.mem_range.mpr (by omega : r < k + 1))
    dsimp [N]
    linarith
  have hK0 : 0 ≤ K0 := by dsimp [K0]; positivity
  refine ⟨hK0, fun Φ' hΦ' M' hM' g hg x hΦM hlo r hr => ?_⟩
  let a : ℕ → ℝ := fun s => ‖iteratedFDeriv ℝ s g x‖
  have ha0 : ∀ s, 0 ≤ a s := fun _ => norm_nonneg _
  let S : ℝ := 1 + ∑ s ∈ Finset.range (k + 1), (a s) ^ 2
  have hS1 : 1 ≤ S := by
    dsimp [S]
    have hh : 0 ≤ ∑ s ∈ Finset.range (k + 1), (a s) ^ 2 :=
      Finset.sum_nonneg fun _ _ => sq_nonneg _
    linarith
  have hS0 : 0 ≤ S := by linarith
  let H : ℝ := Real.sqrt S
  have hH : 1 ≤ H := (Real.le_sqrt (by norm_num) hS0).2 (by norm_num; exact hS1)
  have hhi : ∀ s ≤ k, a s ≤ H := by
    intro s hs
    apply (Real.le_sqrt (ha0 s) hS0).2
    have hh := Finset.single_le_sum (f := fun i => (a i) ^ 2) (s := Finset.range (k + 1))
      (fun _ _ => sq_nonneg _) (Finset.mem_range.mpr (by omega : s < k + 1))
    change a s ^ 2 ≤ ∑ i ∈ Finset.range (k + 1), a i ^ 2 at hh
    exact hh.trans (by dsimp [S]; linarith)
  have hlo' : ∀ s ≤ k - 2, a s ≤ D := fun s hs => (hlo s hs).trans (le_max_right _ _)
  have hbound : ‖iteratedFDeriv ℝ r (Φ' ∘ g) x‖ ≤ (K0 * M') * H := by
    rw [iteratedFDeriv_comp hΦ'.contDiffAt hg.contDiffAt (by exact WithTop.coe_le_coe.mpr le_top)]
    change ‖∑ c : OrderedFinpartition r, c.compAlongOrderedFinpartition
      (iteratedFDeriv ℝ c.length Φ' (g x)) (fun i => iteratedFDeriv ℝ (c.partSize i) g x)‖ ≤ _
    calc
      _ ≤ ∑ c : OrderedFinpartition r, ‖c.compAlongOrderedFinpartition
        (iteratedFDeriv ℝ c.length Φ' (g x)) (fun i => iteratedFDeriv ℝ (c.partSize i) g x)‖ :=
        norm_sum_le _ _
      _ ≤ ∑ _c : OrderedFinpartition r, M' * (D ^ k * H) := by
        apply Finset.sum_le_sum
        intro c _
        refine (c.norm_compAlongOrderedFinpartition_le _ _).trans ?_
        exact mul_le_mul (hΦM c.length (c.length_le.trans hr))
          (partition_product_bound hk hr c a D H hD hH ha0 hlo' hhi)
          (Finset.prod_nonneg fun _ _ => norm_nonneg _) hM'
      _ = (Fintype.card (OrderedFinpartition r) : ℝ) * (M' * (D ^ k * H)) := by simp
      _ ≤ (K0 * M') * H := by
        have hH0 : 0 ≤ H := by linarith
        calc
          _ ≤ N * (M' * (D ^ k * H)) :=
            mul_le_mul_of_nonneg_right (hNmax r hr) (by positivity)
          _ = (K0 * M') * H := by dsimp [K0]; ring
  have hsq : ‖iteratedFDeriv ℝ r (Φ' ∘ g) x‖ ^ (2 : ℕ) ≤ (K0 * M') ^ 2 * S := by
    calc
      _ ≤ ((K0 * M') * H) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) hbound 2
      _ = (K0 * M') ^ 2 * S := by rw [mul_pow]; dsimp [H]; rw [Real.sq_sqrt hS0]
  have hh := ENNReal.ofReal_le_ofReal hsq
  rw [ofReal_norm_sq, ENNReal.ofReal_mul (sq_nonneg _)] at hh
  have hsum : ENNReal.ofReal S =
      1 + ∑ s ∈ Finset.range (k + 1), (‖iteratedFDeriv ℝ s g x‖₊ : ℝ≥0∞) ^ (2 : ℝ) := by
    dsimp [S, a]
    rw [ENNReal.ofReal_add (by norm_num) (Finset.sum_nonneg fun _ _ => sq_nonneg _),
      ENNReal.ofReal_one, ENNReal.ofReal_sum_of_nonneg (fun _ _ => sq_nonneg _)]
    simp only [ofReal_norm_sq]
  rwa [hsum] at hh

/-- Mollification of `f` with the original `W^{k,2}` bound, `L²` convergence, and uniform
convergence on `closure V`. -/
private theorem compositionMollifyUniform (n k : ℕ) (U V : Set PlaneCoord) (hU : IsOpen U)
    (hV : IsOpen V) (hVU : IsChartRelCompact V U) (R : ℝ≥0∞) (hR : R ≠ ⊤)
    (f : PlaneCoord → Fin n → ℝ) (hf : ContinuousOn f U)
    (hnorm : (∑ i, chartSobolevENorm U k 2 (fun y => f y i)) ≤ R) :
    ∃ fs : ℕ → PlaneCoord → Fin n → ℝ,
      (∀ a, ContDiff ℝ ∞ (fs a)) ∧
      (∀ a, (∑ i, chartSobolevENorm V k 2 (fun y => fs a y i)) ≤ R) ∧
      (∀ i, Tendsto (fun a => eLpNorm (fun y => fs a y i - f y i) 2 (volume.restrict V))
        atTop (𝓝 0)) ∧
      (∀ δ : ℝ, 0 < δ → ∀ᶠ a in atTop, ∀ x ∈ closure V, ∀ i, |fs a x i - f x i| < δ) := by
  have h2 : IsSobolevExponent 2 := ⟨by norm_num, ENNReal.ofNat_ne_top.lt_top⟩
  have hVsub : V ⊆ U := subset_closure.trans hVU.2
  have h00 : ((0, 0) : ℕ × ℕ) ∈ chartMultiIndices k := by simp [chartMultiIndices]
  have hjet : ∀ i, ∃ G, HasChartWeakJet U k 2 (fun y => f y i) G := by
    intro i
    have hlt : chartSobolevENorm U k 2 (fun y => f y i) < ⊤ :=
      lt_of_le_of_lt ((Finset.single_le_sum
        (f := fun i => chartSobolevENorm U k 2 (fun y => f y i))
        (fun _ _ => zero_le _) (Finset.mem_univ i)).trans hnorm) hR.lt_top
    by_contra h
    push_neg at h
    apply hlt.ne
    have htop : chartSobolevNormPow U k 2 (fun y => f y i) = ⊤ := by
      unfold chartSobolevNormPow
      simp [h]
    unfold chartSobolevENorm
    rw [htop]
    exact ENNReal.top_rpow_of_pos (by norm_num)
  choose G hG using hjet
  obtain ⟨δ, hδ, _, ε₀, hε₀, hb⟩ := exists_radius hU hVU
  set ε : ℕ → ℝ := fun a => ε₀ / ((a + 2 : ℕ) : ℝ) with hεdef
  have hε : ∀ a, ε a ∈ Ioo (0 : ℝ) ε₀ := by
    intro a
    have hpos : (0 : ℝ) < ((a + 2 : ℕ) : ℝ) := by positivity
    refine ⟨div_pos hε₀ hpos, (div_lt_iff₀ hpos).2 ?_⟩
    have h1 : (1 : ℝ) < ((a + 2 : ℕ) : ℝ) := by exact_mod_cast (by omega : 1 < a + 2)
    nlinarith
  have hεt : Tendsto ε atTop (𝓝[>] 0) := by
    refine tendsto_nhdsWithin_iff.2 ⟨?_, Eventually.of_forall fun a => (hε a).1⟩
    exact (tendsto_const_div_atTop_nhds_zero_nat ε₀).comp (tendsto_add_atTop_nat 2)
  have hloc : ∀ i, LocallyIntegrableOn (fun y => f y i) U volume := fun i =>
    ((continuous_apply i).comp_continuousOn hf).locallyIntegrableOn hU.measurableSet
  have hsm : ∀ a i, ContDiff ℝ ∞ (mollify U (ε a) (fun y => f y i)) := fun a i =>
    contDiff_infty.2 fun m => mollify_contDiff U hU _ (hε a).1 _ (hloc i) m
  refine ⟨fun a y i => mollify U (ε a) (fun z => f z i) y,
    fun a => contDiff_pi.2 fun i => hsm a i, fun a => ?_, fun i => ?_, fun d hd => ?_⟩
  · refine le_trans (Finset.sum_le_sum fun i _ => ?_) hnorm
    change chartSobolevENorm V k 2 (mollify U (ε a) (fun z => f z i)) ≤
      chartSobolevENorm U k 2 (fun z => f z i)
    unfold chartSobolevENorm
    refine ENNReal.rpow_le_rpow ?_ (by norm_num)
    conv_rhs => unfold chartSobolevNormPow
    refine le_iInf₂ fun H hH => ?_
    set g := mollify U (ε a) (fun z => f z i) with hg
    set G' : ℕ × ℕ → PlaneCoord → ℝ := fun ab => chartWordDeriv (chartDirectionWord ab) g
    have hbound : ∀ ab ∈ chartMultiIndices k,
        eLpNorm (G' ab) 2 (volume.restrict V) ≤ eLpNorm (H ab) 2 (volume.restrict U) := by
      intro ab hab
      have hcongr : G' ab =ᵐ[volume.restrict V] mollify U (ε a) (H ab) := by
        refine ae_restrict_of_forall_mem hV.measurableSet fun x hx => ?_
        exact mollify_word hU (hε a).1 (W := thickening (δ / 4) (closure V)) isOpen_thickening
          (fun y hy => (hb (ε a) (hε a) y hy).trans inter_subset_left) _ _ _ (hH ab hab).1 x
          (self_subset_thickening (by positivity) _ (subset_closure hx))
      rw [eLpNorm_congr_ae hcongr]
      exact (eLpNorm_mono_measure _ Measure.restrict_le_self).trans
        (mollify_eLpNorm_le U hU (ε a) (hε a).1 2 h2.1.le (H ab) (hH ab hab).2)
    have hG' : HasChartWeakJet V k 2 g G' := by
      intro ab hab
      obtain ⟨hc, hw⟩ := smoothWordWeak hV (hsm a i) (chartDirectionWord ab)
      exact ⟨hw, hc.continuous.aestronglyMeasurable,
        lt_of_le_of_lt (hbound ab hab) (hH ab hab).2.eLpNorm_lt_top⟩
    refine le_trans (iInf₂_le G' hG') ?_
    unfold chartJetNormPow
    refine Finset.sum_le_sum fun ab hab => ?_
    rw [lintegral_nnnorm_rpow_eq _ h2, lintegral_nnnorm_rpow_eq _ h2]
    exact ENNReal.rpow_le_rpow (hbound ab hab) ENNReal.toReal_nonneg
  · have hfG : (fun y => f y i) =ᵐ[volume.restrict U] G i (0, 0) := (hG i _ h00).1
    have hmol : ∀ a, mollify U (ε a) (fun y => f y i) = mollify U (ε a) (G i (0, 0)) := by
      intro a
      funext x
      refine integral_congr_ae ?_
      filter_upwards [ae_mono (Measure.restrict_mono (goodSet_subset (U := U) (hε a).1) le_rfl)
        hfG] with y hy
      rw [hy]
    have ht := (mollify_tendsto_eLpNorm U hU 2 h2 (G i (0, 0)) (hG i _ h00).2).comp hεt
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds ht
      (fun _ => zero_le _) fun a => ?_
    have hcongr : (fun y => mollify U (ε a) (fun z => f z i) y - f y i)
        =ᵐ[volume.restrict V] fun y => mollify U (ε a) (G i (0, 0)) y - G i (0, 0) y := by
      filter_upwards [ae_mono (Measure.restrict_mono hVsub le_rfl) hfG] with y hy
      rw [hmol a, hy]
    change eLpNorm (fun y => mollify U (ε a) (fun z => f z i) y - f y i) 2 (volume.restrict V) ≤ _
    rw [eLpNorm_congr_ae hcongr]
    exact eLpNorm_mono_measure _ (Measure.restrict_mono hVsub le_rfl)
  · have hcomp : ∀ i : Fin n, ∀ᶠ a in atTop,
        ∀ x ∈ closure V, |mollify U (ε a) (fun z => f z i) x - f x i| < d := by
      intro i
      have hci : ContDiffOn ℝ (0 : ℕ) (fun z => f z i) U :=
        contDiffOn_zero.mpr ((continuous_apply i).comp_continuousOn hf)
      obtain ⟨_, _, _, hunif⟩ := mollify_chartWordDeriv U hU 0 (fun z => f z i) hci V hV hVU
      have h0 := hεt.eventually (hunif [] (by simp) d hd)
      filter_upwards [h0] with a ha x hx
      simpa [chartWordDeriv] using ha x hx
    have hall := Filter.eventually_all.mpr hcomp
    filter_upwards [hall] with a ha x hx i
    exact ha i x hx

/-- Open neighborhood of `K` inside `W` on which all derivatives of `Φ` up to order `k` are
bounded by `M + ε`. -/
private theorem exists_open_deriv_nbhd {n k : ℕ} {W K : Set (ℝ × (Fin n → ℝ))}
    (hW : IsOpen W) (hKW : K ⊆ W) {Φ : ℝ × (Fin n → ℝ) → ℝ} (hΦ : ContDiffOn ℝ ∞ Φ W)
    {M ε : ℝ} (hε : 0 < ε) (hM : ∀ r ≤ k, ∀ z ∈ K, ‖iteratedFDeriv ℝ r Φ z‖ ≤ M) :
    ∃ W₁ : Set (ℝ × (Fin n → ℝ)), IsOpen W₁ ∧ K ⊆ W₁ ∧ W₁ ⊆ W ∧
      ∀ r ≤ k, ∀ z ∈ W₁, ‖iteratedFDeriv ℝ r Φ z‖ ≤ M + ε := by
  let W₁ : Set (ℝ × (Fin n → ℝ)) :=
    W ∩ ⋂ r ∈ Finset.range (k + 1), {z | ‖iteratedFDeriv ℝ r Φ z‖ < M + ε}
  have hcont : ∀ r ≤ k, ContinuousOn (fun z => ‖iteratedFDeriv ℝ r Φ z‖) W := by
    intro r _
    have h1 : ContinuousOn (iteratedFDerivWithin ℝ r Φ W) W :=
      hΦ.continuousOn_iteratedFDerivWithin (by exact_mod_cast le_top) hW.uniqueDiffOn
    have h2 : ContinuousOn (iteratedFDeriv ℝ r Φ) W :=
      h1.congr fun z hz => (iteratedFDerivWithin_of_isOpen r hW hz).symm
    exact h2.norm
  have hW₁ : IsOpen W₁ := by
    rw [isOpen_iff_mem_nhds]
    intro z hz
    have hzW : z ∈ W := hz.1
    have hmem : ∀ r ∈ Finset.range (k + 1),
        {w | ‖iteratedFDeriv ℝ r Φ w‖ < M + ε} ∈ 𝓝 z := by
      intro r hr
      have hrk : r ≤ k := Nat.lt_succ_iff.mp (Finset.mem_range.mp hr)
      have hca : ContinuousAt (fun w => ‖iteratedFDeriv ℝ r Φ w‖) z :=
        (hcont r hrk).continuousAt (hW.mem_nhds hzW)
      have hlt : ‖iteratedFDeriv ℝ r Φ z‖ < M + ε := by
        have := hz.2
        simp only [mem_iInter, mem_setOf_eq] at this
        exact this r hr
      exact hca.preimage_mem_nhds (Iio_mem_nhds hlt)
    exact Filter.inter_mem (hW.mem_nhds hzW) ((Filter.biInter_finset_mem _).mpr hmem)
  refine ⟨W₁, hW₁, fun z hz => ?_, inter_subset_left, fun r hr z hz => ?_⟩
  · refine ⟨hKW hz, ?_⟩
    simp only [mem_iInter, mem_setOf_eq]
    intro r hr
    exact lt_of_le_of_lt (hM r (Nat.lt_succ_iff.mp (Finset.mem_range.mp hr)) z hz) (by linarith)
  · have := hz.2
    simp only [mem_iInter, mem_setOf_eq] at this
    exact (this r (Finset.mem_range.mpr (by omega : r < k + 1))).le

theorem proved : FloerUniformCompositionBound := by
  classical
  intro n k hk U V hU hV hVU K hK R hR
  have hcV : IsCompact (closure V) := hVU.1
  have hcVU : closure V ⊆ U := hVU.2
  obtain ⟨Mset, hMset, hVM, hMU⟩ := exists_compact_between hcV hU hcVU
  set V0 := interior Mset with hV0def
  have hV0 : IsOpen V0 := isOpen_interior
  have hclV0 : closure V0 ⊆ Mset := closure_minimal interior_subset hMset.isClosed
  have hV0U : IsChartRelCompact V0 U :=
    ⟨hMset.of_isClosed_subset isClosed_closure hclV0, hclV0.trans hMU⟩
  have hVV0 : IsChartRelCompact V V0 := ⟨hcV, hVM⟩
  have hVsubV0 : V ⊆ V0 := subset_closure.trans hVM
  have hVsubU : V ⊆ U := subset_closure.trans hcVU
  obtain ⟨L, _, B, hB, hInput⟩ := smoothInputBounds n k hk V0 V hV0 hV hVV0 R hR
  have hVfin : volume V ≠ ⊤ :=
    ((measure_mono subset_closure).trans_lt hcV.measure_lt_top).ne
  set N : ℝ := 1 + ∑ j ∈ Finset.range (k + 1), (Fintype.card (OrderedFinpartition j) : ℝ)
  set K0 : ℝ := N * (max 1 L) ^ k
  obtain ⟨hK0, hChain⟩ := chainPointwise_linear n k hk L
  set S_int : ℝ≥0∞ := volume V + ∑ _s ∈ Finset.range (k + 1), B
  have hS_int : S_int ≠ ⊤ :=
    ENNReal.add_ne_top.mpr ⟨hVfin, ENNReal.sum_ne_top.mpr fun _ _ => hB⟩
  set D_base : ℝ≥0∞ := ENNReal.ofReal (K0 ^ 2) * S_int
  have hD_base : D_base ≠ ⊤ := ENNReal.mul_ne_top ENNReal.ofReal_ne_top hS_int
  set K_base : ℝ≥0∞ := ∑ _ab ∈ chartMultiIndices k, D_base
  have hK_base : K_base ≠ ⊤ := ENNReal.sum_ne_top.mpr fun _ _ => hD_base
  set C_enn : ℝ≥0∞ := K_base ^ (1 / (2 : ℝ))
  have hC_enn : C_enn ≠ ⊤ := ENNReal.rpow_ne_top_of_nonneg (by positivity) hK_base
  set C : ℝ := C_enn.toReal
  have hC0 : 0 ≤ C := ENNReal.toReal_nonneg
  have hCof : ENNReal.ofReal C = C_enn := ENNReal.ofReal_toReal hC_enn
  refine ⟨C, hC0, fun W hW hKW Φ hΦ M hM hΦM f hf hfK hnorm => ?_⟩
  haveI : IsFiniteMeasure (volume.restrict V) := ⟨by
    simpa [Measure.restrict_apply_univ] using hVfin.lt_top⟩
  have hfV : ContinuousOn f V := hf.mono hVsubU
  have h0 : Continuous (fun y : PlaneCoord => y 0) := by fun_prop
  have hgraph : ContinuousOn (fun y : PlaneCoord => (y 0, f y)) V := h0.continuousOn.prod hfV
  have hcont : ContinuousOn (fun y => Φ (y 0, f y)) V :=
    hΦ.continuousOn.comp hgraph fun y hy => hKW (hfK y (hVsubU hy))
  have hmem : Memℒp (fun y => Φ (y 0, f y)) 2 (volume.restrict V) := by
    obtain ⟨B₀, hB₀⟩ := hK.exists_bound_of_continuousOn (hΦ.continuousOn.mono hKW)
    refine Memℒp.of_bound (hcont.aestronglyMeasurable hV.measurableSet) B₀ ?_
    filter_upwards [ae_restrict_mem hV.measurableSet] with y hy
    exact hB₀ _ (hfK y (hVsubU hy))
  obtain ⟨fs, hfs, hfsR, hfsL, hfsU⟩ :=
    compositionMollifyUniform n k U V0 hU hV0 hV0U R hR f hf hnorm
  have hstep : ∀ ε : ℝ, 0 < ε →
      IsChartSobolev V k 2 (fun y => Φ (y 0, f y)) ∧
      chartSobolevENorm V k 2 (fun y => Φ (y 0, f y)) ≤ ENNReal.ofReal (C * (M + ε)) := by
    intro ε hε
    set M' : ℝ := M + ε
    have hM' : 0 ≤ M' := by dsimp [M']; linarith
    obtain ⟨W₁, hW₁, hKW₁, hW₁W, hΦM'⟩ := exists_open_deriv_nbhd hW hKW hΦ hε hΦM
    obtain ⟨ρ, hρ, hρsub⟩ := hK.exists_cthickening_subset_open hW₁ hKW₁
    set K₁ : Set (ℝ × (Fin n → ℝ)) := cthickening (ρ / 2) K
    have hK₁ : IsCompact K₁ := hK.cthickening
    have hK₁W₁ : K₁ ⊆ W₁ := (cthickening_mono (by linarith) K).trans hρsub
    have hΦ1 : ContDiffOn ℝ ∞ (fun z (_ : Fin 1) => Φ z) W₁ :=
      contDiffOn_pi.2 fun _ => hΦ.mono hW₁W
    obtain ⟨Φ1', L_lip, hΦ1', _, hLip1, heq1⟩ :=
      smoothCompactExtension n 1 W₁ K₁ hW₁ hK₁ hK₁W₁ (fun z _ => Φ z) hΦ1
    let Φ' : ℝ × (Fin n → ℝ) → ℝ := fun z => Φ1' z 0
    have hΦ' : ContDiff ℝ ∞ Φ' :=
      (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 1 => ℝ) (0 : Fin 1)).contDiff.comp hΦ1'
    have heq : ∀ z ∈ K₁, Φ' z = Φ z := fun z hz => congrFun (heq1 z hz) 0
    have hΦ'M : ∀ z ∈ thickening (ρ / 2) K, ∀ r ≤ k, ‖iteratedFDeriv ℝ r Φ' z‖ ≤ M' := by
      intro z hz r hr
      have h1 : iteratedFDeriv ℝ r Φ' z =
          iteratedFDerivWithin ℝ r Φ' (thickening (ρ / 2) K) z :=
        (iteratedFDerivWithin_of_isOpen r isOpen_thickening hz).symm
      have h2 : iteratedFDerivWithin ℝ r Φ' (thickening (ρ / 2) K) z =
          iteratedFDerivWithin ℝ r Φ (thickening (ρ / 2) K) z :=
        iteratedFDerivWithin_congr (fun w hw => heq w (thickening_subset_cthickening _ _ hw)) hz r
      have h3 : iteratedFDerivWithin ℝ r Φ (thickening (ρ / 2) K) z =
          iteratedFDeriv ℝ r Φ z :=
        iteratedFDerivWithin_of_isOpen r isOpen_thickening hz
      rw [h1, h2, h3]
      exact hΦM' r hr z (hK₁W₁ (thickening_subset_cthickening _ _ hz))
    have hev := hfsU (ρ / 2) (half_pos hρ)
    rw [Filter.eventually_atTop] at hev
    obtain ⟨a₀, ha₀⟩ := hev
    have hin : ∀ a : ℕ, ∀ y ∈ V, (y 0, fs (a + a₀) y) ∈ thickening (ρ / 2) K := by
      intro a y hy
      rw [Metric.mem_thickening_iff]
      refine ⟨(y 0, f y), hfK y (hVsubU hy), ?_⟩
      rw [Prod.dist_eq, dist_self]
      refine max_lt (half_pos hρ) ?_
      rw [dist_pi_lt_iff (half_pos hρ)]
      intro i
      rw [Real.dist_eq]
      exact ha₀ (a + a₀) (Nat.le_add_left a₀ a) y (subset_closure (hVsubV0 hy)) i
    have hbound_a : ∀ a : ℕ,
        IsChartSobolev V k 2 (fun y => Φ' (y 0, fs (a + a₀) y)) ∧
        chartSobolevENorm V k 2 (fun y => Φ' (y 0, fs (a + a₀) y)) ≤
          ENNReal.ofReal (C * M') := by
      intro a
      obtain ⟨hgs, hlo, hhi⟩ := hInput (fs (a + a₀)) (hfs (a + a₀)) (hfsR (a + a₀))
      let g : PlaneCoord → ℝ × (Fin n → ℝ) := fun y => (y 0, fs (a + a₀) y)
      let u : PlaneCoord → ℝ := Φ' ∘ g
      have hu : ContDiff ℝ ∞ u := hΦ'.comp hgs
      let Lf (s : ℕ) (x : PlaneCoord) : ℝ≥0∞ :=
        (‖iteratedFDeriv ℝ s g x‖₊ : ℝ≥0∞) ^ (2 : ℝ)
      have hLm (s : ℕ) : Measurable (Lf s) :=
        ((hgs.continuous_iteratedFDeriv (m := s) (by exact_mod_cast le_top)).enorm.measurable).pow_const _
      have hInt (r : ℕ) (hr : r ≤ k) :
          (∫⁻ x in V, (‖iteratedFDeriv ℝ r u x‖₊ : ℝ≥0∞) ^ (2 : ℝ)) ≤
            ENNReal.ofReal (M' ^ 2) * D_base := by
        calc
          _ ≤ ∫⁻ x in V, ENNReal.ofReal ((K0 * M') ^ 2) *
                (1 + ∑ s ∈ Finset.range (k + 1), Lf s x) := by
            apply lintegral_mono_ae
            filter_upwards [ae_restrict_mem hV.measurableSet] with x hx
            exact hChain Φ' hΦ' M' hM' g hgs x (hΦ'M (g x) (hin a x hx)) (hlo x hx) r hr
          _ = ENNReal.ofReal ((K0 * M') ^ 2) *
                (volume V + ∑ s ∈ Finset.range (k + 1), ∫⁻ x in V, Lf s x) := by
            rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top, lintegral_add_left measurable_const,
              lintegral_finset_sum _ (fun s _ => hLm s), lintegral_const, one_mul,
              Measure.restrict_apply_univ]
          _ ≤ ENNReal.ofReal ((K0 * M') ^ 2) * S_int := by
            apply mul_le_mul_left'
            apply add_le_add_left
            exact Finset.sum_le_sum fun s hs =>
              hhi s (Nat.lt_succ_iff.mp (Finset.mem_range.mp hs))
          _ = ENNReal.ofReal (M' ^ 2) * D_base := by
            dsimp [D_base]
            rw [mul_pow, mul_comm (K0 ^ 2), ENNReal.ofReal_mul (sq_nonneg M'), mul_assoc]
      let G : ℕ × ℕ → PlaneCoord → ℝ := fun ab => chartWordDeriv (chartDirectionWord ab) u
      have hG (ab : ℕ × ℕ) : ContDiff ℝ ∞ (G ab) ∧ chartWeakDerivMulti V ab u (G ab) :=
        smoothWordWeak hV hu _
      have hGInt (ab : ℕ × ℕ) (hab : ab ∈ chartMultiIndices k) :
          (∫⁻ x in V, (‖G ab x‖₊ : ℝ≥0∞) ^ (2 : ℝ)) ≤ ENNReal.ofReal (M' ^ 2) * D_base := by
        refine le_trans ?_ (hInt (ab.1 + ab.2) (index_mem.mp hab))
        apply lintegral_mono
        intro x
        apply ENNReal.rpow_le_rpow _ (by norm_num)
        exact ENNReal.coe_le_coe.mpr (scalarWord_bound_real hu ab x)
      have hGmem (ab : ℕ × ℕ) (hab : ab ∈ chartMultiIndices k) :
          Memℒp (G ab) 2 (volume.restrict V) := by
        refine ⟨(hG ab).1.continuous.measurable.aestronglyMeasurable, ?_⟩
        rw [eLpNorm_eq_lintegral_rpow_enorm (by norm_num) (by simp)]
        apply lt_top_iff_ne_top.mpr
        apply ENNReal.rpow_ne_top_of_nonneg (by positivity)
        have hne : ENNReal.ofReal (M' ^ 2) * D_base ≠ ⊤ :=
          ENNReal.mul_ne_top ENNReal.ofReal_ne_top hD_base
        have hh := (hGInt ab hab).trans_lt hne.lt_top
        simpa using hh.ne
      have hJet : HasChartWeakJet V k 2 u G := fun ab hab => ⟨(hG ab).2, hGmem ab hab⟩
      refine ⟨⟨G, hJet⟩, ?_⟩
      unfold chartSobolevENorm
      rw [show (1 / (2 : ℝ≥0∞).toReal) = 1 / (2 : ℝ) by norm_num]
      have hpow_le : chartSobolevNormPow V k 2 u ≤ ENNReal.ofReal (M' ^ 2) * K_base := by
        refine (iInf₂_le G hJet).trans ?_
        unfold chartJetNormPow
        calc
          _ ≤ ∑ _ab ∈ chartMultiIndices k, ENNReal.ofReal (M' ^ 2) * D_base :=
            Finset.sum_le_sum fun ab hab => by simpa using hGInt ab hab
          _ = ENNReal.ofReal (M' ^ 2) * K_base := by
            dsimp [K_base]; rw [Finset.mul_sum]
      calc
        chartSobolevNormPow V k 2 u ^ (1 / (2 : ℝ))
            ≤ (ENNReal.ofReal (M' ^ 2) * K_base) ^ (1 / (2 : ℝ)) :=
          ENNReal.rpow_le_rpow hpow_le (by norm_num)
        _ = ENNReal.ofReal (M' ^ 2) ^ (1 / (2 : ℝ)) * C_enn :=
          ENNReal.mul_rpow_of_nonneg _ _ (by norm_num)
        _ = ENNReal.ofReal M' * C_enn := by
          congr 1
          rw [ENNReal.ofReal_pow hM' 2, show (2 : ℕ) = (2 : ℕ) from rfl,
            ← ENNReal.rpow_natCast, ← ENNReal.rpow_mul]
          norm_num
        _ = ENNReal.ofReal (C * M') := by
          rw [← hCof, mul_comm, ← ENNReal.ofReal_mul hC0]
    have hfsm : ∀ a i, AEStronglyMeasurable (fun y => fs (a + a₀) y i - f y i) (volume.restrict V) := by
      intro a i
      have h1 : Continuous (fun y => fs (a + a₀) y i) :=
        (continuous_apply i).comp (hfs (a + a₀)).continuous
      have h2 : ContinuousOn (fun y => f y i) V := (continuous_apply i).comp_continuousOn hfV
      exact h1.aestronglyMeasurable.sub (h2.aestronglyMeasurable hV.measurableSet)
    have hle : ∀ a, eLpNorm (fun y => Φ' (y 0, fs (a + a₀) y) - Φ (y 0, f y)) 2
          (volume.restrict V) ≤ ENNReal.ofReal L_lip *
          ∑ i, eLpNorm (fun y => fs (a + a₀) y i - f y i) 2 (volume.restrict V) := by
      intro a
      let g : PlaneCoord → ℝ := fun y => ∑ i, ‖fs (a + a₀) y i - f y i‖
      have hg0 : ∀ y, 0 ≤ g y := fun y => Finset.sum_nonneg fun _ _ => norm_nonneg _
      have h1 : eLpNorm (fun y => Φ' (y 0, fs (a + a₀) y) - Φ (y 0, f y)) 2 (volume.restrict V) ≤
          ENNReal.ofReal L_lip * eLpNorm g 2 (volume.restrict V) := by
        refine eLpNorm_le_mul_eLpNorm_of_ae_le_mul ?_ 2
        filter_upwards [ae_restrict_mem hV.measurableSet] with y hy
        rw [Real.norm_of_nonneg (hg0 y),
          ← heq _ (thickening_subset_cthickening _ _
            (self_subset_thickening (half_pos hρ) K (hfK y (hVsubU hy))))]
        have h2 : ‖Φ' (y 0, fs (a + a₀) y) - Φ' (y 0, f y)‖ ≤
            ‖Φ1' (y 0, fs (a + a₀) y) - Φ1' (y 0, f y)‖ :=
          norm_le_pi_norm (Φ1' (y 0, fs (a + a₀) y) - Φ1' (y 0, f y)) 0
        have h3 := hLip1.norm_sub_le (y 0, fs (a + a₀) y) (y 0, f y)
        have h4 : ‖((y 0, fs (a + a₀) y) : ℝ × (Fin n → ℝ)) - (y 0, f y)‖ ≤ g y := by
          rw [Prod.norm_def]
          refine max_le (by simpa using hg0 y) ?_
          refine (pi_norm_le_iff_of_nonneg (hg0 y)).2 fun i => ?_
          exact Finset.single_le_sum (f := fun i => ‖fs (a + a₀) y i - f y i‖)
            (fun _ _ => norm_nonneg _) (Finset.mem_univ i)
        exact h2.trans (h3.trans (mul_le_mul_of_nonneg_left h4 L_lip.coe_nonneg))
      refine h1.trans (mul_le_mul_left' ?_ _)
      have h5 : g = ∑ i, fun y => ‖fs (a + a₀) y i - f y i‖ := by funext y; simp [g]
      rw [h5]
      refine (eLpNorm_sum_le (fun i _ => (hfsm a i).norm) (by norm_num)).trans
        (Finset.sum_le_sum fun i _ => le_of_eq (eLpNorm_norm _))
    have hlim : Tendsto (fun a => eLpNorm (fun y => Φ' (y 0, fs (a + a₀) y) - Φ (y 0, f y)) 2
        (volume.restrict V)) atTop (𝓝 0) := by
      have h1 : Tendsto (fun a => ∑ i, eLpNorm (fun y => fs (a + a₀) y i - f y i) 2
          (volume.restrict V)) atTop (𝓝 0) := by
        have h2 : ∀ i, Tendsto (fun a => eLpNorm (fun y => fs (a + a₀) y i - f y i) 2
            (volume.restrict V)) atTop (𝓝 0) := fun i =>
          tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
            ((hfsL i).comp (tendsto_add_atTop_nat a₀))
            (fun _ => zero_le _)
            (fun a => eLpNorm_mono_measure _ (Measure.restrict_mono hVsubV0 le_rfl))
        simpa using tendsto_finset_sum Finset.univ fun i _ => h2 i
      have h3 : Tendsto (fun a => ENNReal.ofReal L_lip *
          ∑ i, eLpNorm (fun y => fs (a + a₀) y i - f y i) 2 (volume.restrict V)) atTop (𝓝 0) := by
        have h4 := ENNReal.Tendsto.const_mul (a := ENNReal.ofReal (L_lip : ℝ)) h1
          (Or.inr ENNReal.ofReal_ne_top)
        rwa [mul_zero] at h4
      exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds h3
        (fun _ => zero_le _) hle
    exact compositionWeakClosed V hV k (ENNReal.ofReal (C * M')) ENNReal.ofReal_ne_top
      (fun y => Φ (y 0, f y)) (fun a y => Φ' (y 0, fs (a + a₀) y))
      hmem (fun a => (hbound_a a).1) (fun a => (hbound_a a).2) hlim
  refine ⟨(hstep 1 one_pos).1, ?_⟩
  have htend : Tendsto (fun ε : ℝ => ENNReal.ofReal (C * (M + ε))) (𝓝[>] 0)
      (𝓝 (ENNReal.ofReal (C * M))) := by
    have h1 : Tendsto (fun ε : ℝ => C * (M + ε)) (𝓝[>] 0) (𝓝 (C * M)) := by
      have hcont_ε : Continuous (fun ε : ℝ => C * (M + ε)) := by fun_prop
      simpa using (hcont_ε.continuousAt (x := (0 : ℝ))).tendsto.mono_left nhdsWithin_le_nhds
    exact ENNReal.tendsto_ofReal h1
  exact ge_of_tendsto htend (eventually_nhdsWithin_of_forall fun ε hε => (hstep ε hε).2)

end ImplicitAtlas.Impl.Full.XP.Completion.FredholmAnalysis.FloerLinearization.Continuity.Norms.Comp

end
