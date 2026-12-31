import ImplicitAtlas.Impl.Full.XP.Completion.HamiltonianFloer.TrajCompactLimitMorse.MorseFlow
import ImplicitAtlas.Impl.Full.XP.Completion.HamiltonianFloer.TrajCompactLimitMorse.IntegralHelper
import ImplicitAtlas.Specs.Full.HF.TrajCompactSplit

/-!
# Telescoping Lower Bounds for `morseVariationOn`

Relates the 2D Lebesgue integral `morseVariationOn` on cylinder collars to the coordinate-sum
variation `coordSum (ℓ(b)) - coordSum (ℓ(a))` via Fubini and the Fundamental Theorem of Calculus.
-/

set_option synthInstance.maxHeartbeats 300000
set_option maxHeartbeats 1800000

noncomputable section

open scoped Classical Manifold Topology ContDiff ENNReal NNReal
open Set Filter MeasureTheory

namespace ImplicitAtlas.Impl.Full.XP.Completion.HamiltonianFloer.TrajCompactLimitMorse

open ImplicitAtlas.Full ImplicitAtlas.Full.HF ImplicitAtlas.Full.HF.HamiltonianFloerSplit
open ImplicitAtlas.Full.HF.TrajectoriesSplit ImplicitAtlas.Full.HF.TrajCompactSplit

variable {E X : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace X] [ChartedSpace E X] {M : GW.ClosedSymplectic E X} {n : ℕ}
  {σ : AN.FloerHamiltonianSimplex M.symp n}
  {γm : σ.Orbit 0} {γp : σ.Orbit (Fin.last n)}

/-- Nonnegativity of `morseVelocityNorm` along any `AN.FloerMorsePath`. -/
theorem morseVelocityNorm_nonneg {l : ℕ} (L : AN.FloerMorsePath n l) (p : Fin l) (s : ℝ) :
    0 ≤ morseVelocityNorm (L.line p) s := by
  unfold morseVelocityNorm AN.FloerSimplex.velocity
  refine Finset.sum_nonneg fun j _ => ?_
  have hb := (L.line p s).property.2 j
  exact mul_nonneg Real.pi_pos.le
    (Real.sin_nonneg_of_nonneg_of_le_pi (mul_nonneg Real.pi_pos.le hb.1)
      (by nlinarith [Real.pi_pos, hb.2]))

/-- Derivative of `coordSum (L.line p s)` equals `morseVelocityNorm (L.line p) s`. -/
theorem hasDerivAt_coordSum_line {l : ℕ} (L : AN.FloerMorsePath n l) (p : Fin l) (s : ℝ) :
    HasDerivAt (fun u => coordSum (L.line p u)) (morseVelocityNorm (L.line p) s) s := by
  unfold coordSum morseVelocityNorm
  exact HasDerivAt.sum fun j _ => L.flow p s j

/-- Continuity of `morseVelocityNorm` along any `AN.FloerMorsePath`. -/
theorem continuous_morseVelocityNorm {l : ℕ} (L : AN.FloerMorsePath n l) (p : Fin l) :
    Continuous (morseVelocityNorm (L.line p)) := by
  unfold morseVelocityNorm AN.FloerSimplex.velocity
  refine continuous_finset_sum _ fun j _ => ?_
  have hcont : Continuous (fun s => (L.line p s).val j) :=
    (continuous_apply j).comp (L.smooth p).continuous
  exact continuous_const.mul (Real.continuous_sin.comp (continuous_const.mul hcont))

/-- Per-piece summand of `morseVariationOn`. -/
private noncomputable def pieceVar {l : ℕ} (a : FloerTrajectoryData σ γm γp l)
    (p : Fin l) (S : Set a.tree.Preimage) : ℝ≥0∞ :=
  let dom : Set (ℝ × ℝ) :=
    {q | q.1 ∈ Set.Ico (0 : ℝ) (2 * Real.pi) ∧
      (a.tree.main p, ((a.tree.mainEquiv p).symm ((q.1 : AN.AngleCircle), q.2)).1) ∈ S}
  ∫⁻ q in dom, ENNReal.ofReal ((1 / (2 * Real.pi)) * morseVelocityNorm (a.line.line p) q.2)

private lemma morseVariationOn_eq_sum {l : ℕ} (a : FloerTrajectoryData σ γm γp l)
    (S : Set a.tree.Preimage) :
    morseVariationOn σ a S = ∑ p : Fin l, pieceVar a p S := rfl

/-- Fundamental lower bound on a closed `s`-interval `[c, d]` of a single piece. -/
theorem pieceVar_ge_Icc {l : ℕ} (a : FloerTrajectoryData σ γm γp l)
    (p : Fin l) (S : Set a.tree.Preimage) {c d : ℝ} (hcd : c ≤ d)
    (hS : ∀ t ∈ Set.Ico (0 : ℝ) (2 * Real.pi), ∀ s ∈ Set.Icc c d,
      (a.tree.main p, ((a.tree.mainEquiv p).symm ((t : AN.AngleCircle), s)).1) ∈ S) :
    ENNReal.ofReal (coordSum (a.line.line p d) - coordSum (a.line.line p c)) ≤
      pieceVar a p S := by
  let f : ℝ → ℝ := morseVelocityNorm (a.line.line p)
  have hf_cont : Continuous f := continuous_morseVelocityNorm a.line p
  have hf_nn : ∀ s, 0 ≤ f s := morseVelocityNorm_nonneg a.line p
  have hsub : Set.Ico (0 : ℝ) (2 * Real.pi) ×ˢ Set.Icc c d ⊆
      {q : ℝ × ℝ | q.1 ∈ Set.Ico (0 : ℝ) (2 * Real.pi) ∧
        (a.tree.main p, ((a.tree.mainEquiv p).symm ((q.1 : AN.AngleCircle), q.2)).1) ∈ S} :=
    fun q hq => ⟨hq.1, hS q.1 hq.1 q.2 hq.2⟩
  have hmono : ∫⁻ q in Set.Ico (0 : ℝ) (2 * Real.pi) ×ˢ Set.Icc c d,
      ENNReal.ofReal ((1 / (2 * Real.pi)) * f q.2) ≤ pieceVar a p S :=
    MeasureTheory.lintegral_mono_set hsub
  rw [lintegral_prod_Ico_Icc_eq hf_cont hf_nn hcd (hasDerivAt_coordSum_line a.line p)] at hmono
  exact hmono

theorem pieceVar_ge_Ioo {l : ℕ} (a : FloerTrajectoryData σ γm γp l)
    (p : Fin l) (S : Set a.tree.Preimage) {c d : ℝ} (hcd : c < d)
    (hS : ∀ t ∈ Set.Ico (0 : ℝ) (2 * Real.pi), ∀ s, c < s → s < d →
      (a.tree.main p, ((a.tree.mainEquiv p).symm ((t : AN.AngleCircle), s)).1) ∈ S) :
    ENNReal.ofReal (coordSum (a.line.line p d) - coordSum (a.line.line p c)) ≤
      pieceVar a p S := by
  let ε : ℕ → ℝ := fun k => (d - c) / (3 * ((k : ℝ) + 1))
  have hdc : 0 < d - c := sub_pos.mpr hcd
  have hε_pos : ∀ k, 0 < ε k := fun k => by positivity
  have hε_tend : Tendsto ε atTop (𝓝 0) := by
    have h1 : Tendsto (fun k : ℕ => (3 : ℝ) * ((k : ℝ) + 1)) atTop atTop :=
      Tendsto.const_mul_atTop (by norm_num)
        (tendsto_natCast_atTop_atTop.atTop_add (tendsto_const_nhds (x := (1 : ℝ))))
    exact (tendsto_const_nhds (x := d - c)).div_atTop h1
  have hcd_le : ∀ k, c + ε k ≤ d - ε k := fun k => by
    dsimp [ε]
    have hk : (1 : ℝ) ≤ (k : ℝ) + 1 := by linarith [Nat.cast_nonneg (α := ℝ) k]
    have hpos : 0 < 3 * ((k : ℝ) + 1) := by positivity
    rw [le_sub_iff_add_le, add_assoc, ← two_mul, ← le_sub_iff_add_le']
    rw [mul_div_assoc', div_le_iff₀ hpos]
    nlinarith
  have hbound : ∀ k, ENNReal.ofReal (coordSum (a.line.line p (d - ε k)) -
      coordSum (a.line.line p (c + ε k))) ≤ pieceVar a p S := fun k =>
    pieceVar_ge_Icc a p S (hcd_le k) fun t ht s hs =>
      hS t ht s (by linarith [hs.1, hε_pos k]) (by linarith [hs.2, hε_pos k])
  have hcont : Continuous (fun s => coordSum (a.line.line p s)) :=
    continuous_coordSum.comp (Continuous.subtype_mk (a.line.smooth p).continuous _)
  have ht1 : Tendsto (fun k => coordSum (a.line.line p (d - ε k))) atTop
      (𝓝 (coordSum (a.line.line p d))) := by
    have hsub : Tendsto (fun k => d - ε k) atTop (𝓝 (d - 0)) :=
      (tendsto_const_nhds (x := d)).sub hε_tend
    rw [sub_zero] at hsub
    exact (hcont.tendsto d).comp hsub
  have ht2 : Tendsto (fun k => coordSum (a.line.line p (c + ε k))) atTop
      (𝓝 (coordSum (a.line.line p c))) := by
    have hadd : Tendsto (fun k => c + ε k) atTop (𝓝 (c + 0)) :=
      (tendsto_const_nhds (x := c)).add hε_tend
    rw [add_zero] at hadd
    exact (hcont.tendsto c).comp hadd
  exact le_of_tendsto (ENNReal.tendsto_ofReal (ht1.sub ht2)) (Eventually.of_forall hbound)

theorem pieceVar_ge_Iio {l : ℕ} (a : FloerTrajectoryData σ γm γp l)
    (p : Fin l) (S : Set a.tree.Preimage) (b : ℝ)
    (hS : ∀ t ∈ Set.Ico (0 : ℝ) (2 * Real.pi), ∀ s, s < b →
      (a.tree.main p, ((a.tree.mainEquiv p).symm ((t : AN.AngleCircle), s)).1) ∈ S) :
    ENNReal.ofReal (coordSum (a.line.line p b) - (a.line.vertex p.castSucc).val) ≤
      pieceVar a p S := by
  have hbound : ∀ k : ℕ, ENNReal.ofReal (coordSum (a.line.line p b) -
      coordSum (a.line.line p (b - (k : ℝ) - 1))) ≤ pieceVar a p S := fun k =>
    pieceVar_ge_Ioo a p S (by linarith [Nat.cast_nonneg (α := ℝ) k]) fun t ht s _ hsb =>
      hS t ht s hsb
  have ht_arg : Tendsto (fun k : ℕ => b - (k : ℝ) - 1) atTop atBot := by
    have h1 : Tendsto (fun k : ℕ => -((k : ℝ))) atTop atBot :=
      tendsto_neg_atTop_atBot.comp tendsto_natCast_atTop_atTop
    have h2 : Tendsto (fun k : ℕ => (b - 1) + -((k : ℝ))) atTop atBot :=
      Filter.tendsto_atBot_add_const_left atTop (b - 1) h1
    exact h2.congr fun k => by ring
  have ht_sum : Tendsto (fun k : ℕ => coordSum (a.line.line p (b - (k : ℝ) - 1))) atTop
      (𝓝 ((a.line.vertex p.castSucc).val : ℝ)) := by
    rw [← coordSum_vertex (a.line.vertex p.castSucc)]
    exact (continuous_coordSum.tendsto _).comp ((a.line.leftLimit p).comp ht_arg)
  exact le_of_tendsto
    (ENNReal.tendsto_ofReal ((tendsto_const_nhds (x := coordSum (a.line.line p b))).sub ht_sum))
    (Eventually.of_forall hbound)

theorem pieceVar_ge_Ioi {l : ℕ} (a : FloerTrajectoryData σ γm γp l)
    (p : Fin l) (S : Set a.tree.Preimage) (c : ℝ)
    (hS : ∀ t ∈ Set.Ico (0 : ℝ) (2 * Real.pi), ∀ s, c < s →
      (a.tree.main p, ((a.tree.mainEquiv p).symm ((t : AN.AngleCircle), s)).1) ∈ S) :
    ENNReal.ofReal ((a.line.vertex p.succ).val - coordSum (a.line.line p c)) ≤
      pieceVar a p S := by
  have hbound : ∀ k : ℕ, ENNReal.ofReal (coordSum (a.line.line p (c + (k : ℝ) + 1)) -
      coordSum (a.line.line p c)) ≤ pieceVar a p S := fun k =>
    pieceVar_ge_Ioo a p S (by linarith [Nat.cast_nonneg (α := ℝ) k]) fun t ht s hcs _ =>
      hS t ht s hcs
  have ht_arg : Tendsto (fun k : ℕ => c + (k : ℝ) + 1) atTop atTop := by
    have h2 : Tendsto (fun k : ℕ => (c + 1) + (k : ℝ)) atTop atTop :=
      Filter.tendsto_atTop_add_const_left atTop (c + 1) tendsto_natCast_atTop_atTop
    exact h2.congr fun k => by ring
  have ht_sum : Tendsto (fun k : ℕ => coordSum (a.line.line p (c + (k : ℝ) + 1))) atTop
      (𝓝 ((a.line.vertex p.succ).val : ℝ)) := by
    rw [← coordSum_vertex (a.line.vertex p.succ)]
    exact (continuous_coordSum.tendsto _).comp ((a.line.rightLimit p).comp ht_arg)
  exact le_of_tendsto
    (ENNReal.tendsto_ofReal (ht_sum.sub (tendsto_const_nhds (x := coordSum (a.line.line p c)))))
    (Eventually.of_forall hbound)

theorem pieceVar_ge_univ {l : ℕ} (a : FloerTrajectoryData σ γm γp l)
    (p : Fin l) (S : Set a.tree.Preimage)
    (hS : ∀ t ∈ Set.Ico (0 : ℝ) (2 * Real.pi), ∀ s : ℝ,
      (a.tree.main p, ((a.tree.mainEquiv p).symm ((t : AN.AngleCircle), s)).1) ∈ S) :
    ENNReal.ofReal ((a.line.vertex p.succ).val - (a.line.vertex p.castSucc).val) ≤
      pieceVar a p S := by
  have hbound : ∀ k : ℕ, ENNReal.ofReal (coordSum (a.line.line p (k : ℝ)) -
      (a.line.vertex p.castSucc).val) ≤ pieceVar a p S := fun k =>
    pieceVar_ge_Iio a p S (k : ℝ) fun t ht s _ => hS t ht s
  have ht_sum : Tendsto (fun k : ℕ => coordSum (a.line.line p (k : ℝ))) atTop
      (𝓝 ((a.line.vertex p.succ).val : ℝ)) := by
    rw [← coordSum_vertex (a.line.vertex p.succ)]
    exact (continuous_coordSum.tendsto _).comp ((a.line.rightLimit p).comp tendsto_natCast_atTop_atTop)
  exact le_of_tendsto
    (ENNReal.tendsto_ofReal (ht_sum.sub (tendsto_const_nhds (x := ((a.line.vertex p.castSucc).val : ℝ)))))
    (Eventually.of_forall hbound)

/-! ### Telescoping over consecutive pieces -/

private lemma sum_vertex_diff {l : ℕ} (v : Fin (l + 1) → Fin (n + 1)) (a b : ℕ)
    (hab : a ≤ b) (hb : b ≤ l) :
    ∑ p ∈ Finset.univ.filter (fun p : Fin l => a ≤ p.val ∧ p.val < b),
      (((v p.succ).val : ℝ) - ((v p.castSucc).val : ℝ)) =
      ((v ⟨b, by omega⟩).val : ℝ) - ((v ⟨a, by omega⟩).val : ℝ) := by
  induction b with
  | zero =>
    have ha : a = 0 := by omega
    subst ha
    have hemp : Finset.univ.filter (fun p : Fin l => 0 ≤ p.val ∧ p.val < 0) = ∅ := by
      ext p; simp
    rw [hemp, Finset.sum_empty, sub_self]
  | succ b ih =>
    rcases eq_or_lt_of_le hab with rfl | hlt
    · have hemp : Finset.univ.filter (fun p : Fin l => b + 1 ≤ p.val ∧ p.val < b + 1) = ∅ := by
        ext p; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.not_mem_empty,
          iff_false]; omega
      rw [hemp, Finset.sum_empty, sub_self]
    · let pb : Fin l := ⟨b, by omega⟩
      have hsplit : Finset.univ.filter (fun p : Fin l => a ≤ p.val ∧ p.val < b + 1) =
          insert pb (Finset.univ.filter (fun p : Fin l => a ≤ p.val ∧ p.val < b)) := by
        ext p
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert]
        constructor
        · intro ⟨h1, h2⟩
          by_cases hpb : p.val = b
          · exact Or.inl (Fin.ext hpb)
          · exact Or.inr ⟨h1, by omega⟩
        · rintro (rfl | ⟨h1, h2⟩)
          · exact ⟨by dsimp [pb]; omega, by dsimp [pb]; omega⟩
          · exact ⟨h1, by omega⟩
      have hnotmem : pb ∉ Finset.univ.filter (fun p : Fin l => a ≤ p.val ∧ p.val < b) := by
        simp [pb]
      rw [hsplit, Finset.sum_insert hnotmem, ih (by omega) (by omega)]
      have h1 : pb.castSucc = ⟨b, by omega⟩ := Fin.ext rfl
      have h2 : pb.succ = ⟨b + 1, by omega⟩ := Fin.ext rfl
      rw [h1, h2]
      ring

private lemma ofReal_sum_nonneg {ι : Type*} (s : Finset ι) (f : ι → ℝ)
    (hf : ∀ i ∈ s, 0 ≤ f i) :
    ENNReal.ofReal (∑ i ∈ s, f i) = ∑ i ∈ s, ENNReal.ofReal (f i) :=
  ENNReal.ofReal_sum_of_nonneg hf

/-- Telescoping lower bound at the negative end (`j = 0`). -/
theorem morseVariationOn_ge_negEnd {l : ℕ} (a : FloerTrajectoryData σ γm γp l)
    (S : Set a.tree.Preimage) (p₀ : Fin l) (s₀ : ℝ)
    (hS : ∀ (p : Fin l) (t : ℝ), t ∈ Set.Ico (0 : ℝ) (2 * Real.pi) → ∀ s : ℝ,
      (p < p₀ ∨ (p = p₀ ∧ s < s₀)) →
      (a.tree.main p, ((a.tree.mainEquiv p).symm ((t : AN.AngleCircle), s)).1) ∈ S) :
    ENNReal.ofReal (coordSum (a.line.line p₀ s₀)) ≤ morseVariationOn σ a S := by
  rw [morseVariationOn_eq_sum]
  let A : Finset (Fin l) := Finset.univ.filter (fun p : Fin l => 0 ≤ p.val ∧ p.val < p₀.val)
  have hp₀_not : p₀ ∉ A := by simp [A]
  have hsub : insert p₀ A ⊆ Finset.univ := Finset.subset_univ _
  calc ENNReal.ofReal (coordSum (a.line.line p₀ s₀))
      = ENNReal.ofReal ((coordSum (a.line.line p₀ s₀) - (a.line.vertex p₀.castSucc).val) +
          ∑ p ∈ A, (((a.line.vertex p.succ).val : ℝ) - ((a.line.vertex p.castSucc).val : ℝ))) := by
        rw [sum_vertex_diff a.line.vertex 0 p₀.val (Nat.zero_le _) p₀.isLt.le]
        have h0 : a.line.vertex ⟨0, by omega⟩ = 0 := a.line.first
        have hp0 : (⟨p₀.val, by omega⟩ : Fin (l + 1)) = p₀.castSucc := Fin.ext rfl
        rw [h0, hp0]
        simp
    _ = ENNReal.ofReal (coordSum (a.line.line p₀ s₀) - (a.line.vertex p₀.castSucc).val) +
          ∑ p ∈ A, ENNReal.ofReal (((a.line.vertex p.succ).val : ℝ) - ((a.line.vertex p.castSucc).val : ℝ)) := by
        have hnn1 : 0 ≤ coordSum (a.line.line p₀ s₀) - (a.line.vertex p₀.castSucc).val := by
          rw [sub_nonneg, ← coordSum_vertex]
          exact coordSum_mono fun j => (floerMorsePath_between_vertices a.line p₀ s₀ j).1
        have hnn2 : ∀ p ∈ A, 0 ≤ ((a.line.vertex p.succ).val : ℝ) - ((a.line.vertex p.castSucc).val : ℝ) := by
          intro p _
          have hord := a.line.ordered (Fin.castSucc_le_succ p)
          exact sub_nonneg.mpr (Nat.cast_le.mpr hord)
        rw [ENNReal.ofReal_add hnn1 (Finset.sum_nonneg hnn2), ofReal_sum_nonneg A _ hnn2]
    _ ≤ pieceVar a p₀ S + ∑ p ∈ A, pieceVar a p S := by
        refine add_le_add ?_ (Finset.sum_le_sum fun p hp => ?_)
        · exact pieceVar_ge_Iio a p₀ S s₀ fun t ht s hs => hS p₀ t ht s (Or.inr ⟨rfl, hs⟩)
        · have hlt : p < p₀ := (Finset.mem_filter.mp hp).2.2
          exact pieceVar_ge_univ a p S fun t ht s => hS p t ht s (Or.inl hlt)
    _ = ∑ p ∈ insert p₀ A, pieceVar a p S := by rw [Finset.sum_insert hp₀_not]
    _ ≤ ∑ p : Fin l, pieceVar a p S := Finset.sum_le_sum_of_subset hsub

/-- Telescoping lower bound at the positive end (`j = Fin.last k`). -/
theorem morseVariationOn_ge_posEnd {l : ℕ} (a : FloerTrajectoryData σ γm γp l)
    (S : Set a.tree.Preimage) (p₀ : Fin l) (s₀ : ℝ)
    (hS : ∀ (p : Fin l) (t : ℝ), t ∈ Set.Ico (0 : ℝ) (2 * Real.pi) → ∀ s : ℝ,
      (p₀ < p ∨ (p = p₀ ∧ s₀ < s)) →
      (a.tree.main p, ((a.tree.mainEquiv p).symm ((t : AN.AngleCircle), s)).1) ∈ S) :
    ENNReal.ofReal ((n : ℝ) - coordSum (a.line.line p₀ s₀)) ≤ morseVariationOn σ a S := by
  rw [morseVariationOn_eq_sum]
  let A : Finset (Fin l) := Finset.univ.filter (fun p : Fin l => p₀.val + 1 ≤ p.val ∧ p.val < l)
  have hp₀_not : p₀ ∉ A := by simp [A]
  have hsub : insert p₀ A ⊆ Finset.univ := Finset.subset_univ _
  calc ENNReal.ofReal ((n : ℝ) - coordSum (a.line.line p₀ s₀))
      = ENNReal.ofReal (((a.line.vertex p₀.succ).val - coordSum (a.line.line p₀ s₀)) +
          ∑ p ∈ A, (((a.line.vertex p.succ).val : ℝ) - ((a.line.vertex p.castSucc).val : ℝ))) := by
        rw [sum_vertex_diff a.line.vertex (p₀.val + 1) l p₀.isLt le_rfl]
        have hl : a.line.vertex ⟨l, by omega⟩ = Fin.last n := a.line.last
        have hp0 : (⟨p₀.val + 1, by omega⟩ : Fin (l + 1)) = p₀.succ := Fin.ext rfl
        rw [hl, hp0]
        simp [Fin.last]
    _ = ENNReal.ofReal ((a.line.vertex p₀.succ).val - coordSum (a.line.line p₀ s₀)) +
          ∑ p ∈ A, ENNReal.ofReal (((a.line.vertex p.succ).val : ℝ) - ((a.line.vertex p.castSucc).val : ℝ)) := by
        have hnn1 : 0 ≤ (a.line.vertex p₀.succ).val - coordSum (a.line.line p₀ s₀) := by
          rw [sub_nonneg, ← coordSum_vertex]
          exact coordSum_mono fun j => (floerMorsePath_between_vertices a.line p₀ s₀ j).2
        have hnn2 : ∀ p ∈ A, 0 ≤ ((a.line.vertex p.succ).val : ℝ) - ((a.line.vertex p.castSucc).val : ℝ) := by
          intro p _
          have hord := a.line.ordered (Fin.castSucc_le_succ p)
          exact sub_nonneg.mpr (Nat.cast_le.mpr hord)
        rw [ENNReal.ofReal_add hnn1 (Finset.sum_nonneg hnn2), ofReal_sum_nonneg A _ hnn2]
    _ ≤ pieceVar a p₀ S + ∑ p ∈ A, pieceVar a p S := by
        refine add_le_add ?_ (Finset.sum_le_sum fun p hp => ?_)
        · exact pieceVar_ge_Ioi a p₀ S s₀ fun t ht s hs => hS p₀ t ht s (Or.inr ⟨rfl, hs⟩)
        · have hgt : p₀ < p := by
            have := (Finset.mem_filter.mp hp).2.1
            change p₀.val < p.val; omega
          exact pieceVar_ge_univ a p S fun t ht s => hS p t ht s (Or.inl hgt)
    _ = ∑ p ∈ insert p₀ A, pieceVar a p S := by rw [Finset.sum_insert hp₀_not]
    _ ≤ ∑ p : Fin l, pieceVar a p S := Finset.sum_le_sum_of_subset hsub

/-- Telescoping lower bound across an interior breaking neck between `(p₁, s₁)` and `(p₂, s₂)`. -/
theorem morseVariationOn_ge_between {l : ℕ} (a : FloerTrajectoryData σ γm γp l)
    (S : Set a.tree.Preimage) (p₁ p₂ : Fin l) (s₁ s₂ : ℝ)
    (hp : p₁ ≤ p₂) (hs : p₁ = p₂ → s₁ < s₂)
    (hS : ∀ (p : Fin l) (t : ℝ), t ∈ Set.Ico (0 : ℝ) (2 * Real.pi) → ∀ s : ℝ,
      (p₁ ≤ p ∧ (p₁ = p → s₁ < s)) →
      (p ≤ p₂ ∧ (p = p₂ → s < s₂)) →
      (a.tree.main p, ((a.tree.mainEquiv p).symm ((t : AN.AngleCircle), s)).1) ∈ S) :
    ENNReal.ofReal (coordSum (a.line.line p₂ s₂) - coordSum (a.line.line p₁ s₁)) ≤
      morseVariationOn σ a S := by
  rw [morseVariationOn_eq_sum]
  rcases eq_or_lt_of_le hp with rfl | hlt
  · have h1 := pieceVar_ge_Ioo a p₁ S (hs rfl) fun t ht s h1 h2 =>
      hS p₁ t ht s ⟨le_rfl, fun _ => h1⟩ ⟨le_rfl, fun _ => h2⟩
    exact h1.trans (Finset.single_le_sum (f := fun p => pieceVar a p S)
      (fun _ _ => zero_le _) (Finset.mem_univ p₁))
  · let A : Finset (Fin l) := Finset.univ.filter (fun p : Fin l => p₁.val + 1 ≤ p.val ∧ p.val < p₂.val)
    have hp₁_not : p₁ ∉ A := by simp [A]
    have hp₂_not : p₂ ∉ A := by simp [A]
    have hne : p₁ ≠ p₂ := ne_of_lt hlt
    have hp₁_not' : p₁ ∉ insert p₂ A := by simp [hne, hp₁_not]
    have hsub : insert p₁ (insert p₂ A) ⊆ Finset.univ := Finset.subset_univ _
    have hnn1 : 0 ≤ (a.line.vertex p₁.succ).val - coordSum (a.line.line p₁ s₁) := by
      rw [sub_nonneg, ← coordSum_vertex]
      exact coordSum_mono fun j => (floerMorsePath_between_vertices a.line p₁ s₁ j).2
    have hnn2 : 0 ≤ coordSum (a.line.line p₂ s₂) - (a.line.vertex p₂.castSucc).val := by
      rw [sub_nonneg, ← coordSum_vertex]
      exact coordSum_mono fun j => (floerMorsePath_between_vertices a.line p₂ s₂ j).1
    have hnnA : ∀ p ∈ A, 0 ≤ ((a.line.vertex p.succ).val : ℝ) - ((a.line.vertex p.castSucc).val : ℝ) := by
      intro p _
      have hord := a.line.ordered (Fin.castSucc_le_succ p)
      exact sub_nonneg.mpr (Nat.cast_le.mpr hord)
    calc ENNReal.ofReal (coordSum (a.line.line p₂ s₂) - coordSum (a.line.line p₁ s₁))
        = ENNReal.ofReal (((a.line.vertex p₁.succ).val - coordSum (a.line.line p₁ s₁)) +
            ((coordSum (a.line.line p₂ s₂) - (a.line.vertex p₂.castSucc).val) +
            ∑ p ∈ A, (((a.line.vertex p.succ).val : ℝ) - ((a.line.vertex p.castSucc).val : ℝ)))) := by
          rw [sum_vertex_diff a.line.vertex (p₁.val + 1) p₂.val hlt p₂.isLt.le]
          have h1 : (⟨p₁.val + 1, by omega⟩ : Fin (l + 1)) = p₁.succ := Fin.ext rfl
          have h2 : (⟨p₂.val, by omega⟩ : Fin (l + 1)) = p₂.castSucc := Fin.ext rfl
          rw [h1, h2]
          congr 1; ring
      _ = ENNReal.ofReal ((a.line.vertex p₁.succ).val - coordSum (a.line.line p₁ s₁)) +
            (ENNReal.ofReal (coordSum (a.line.line p₂ s₂) - (a.line.vertex p₂.castSucc).val) +
            ∑ p ∈ A, ENNReal.ofReal (((a.line.vertex p.succ).val : ℝ) - ((a.line.vertex p.castSucc).val : ℝ))) := by
          rw [ENNReal.ofReal_add hnn1 (add_nonneg hnn2 (Finset.sum_nonneg hnnA)),
            ENNReal.ofReal_add hnn2 (Finset.sum_nonneg hnnA),
            ofReal_sum_nonneg A _ hnnA]
      _ ≤ pieceVar a p₁ S + (pieceVar a p₂ S + ∑ p ∈ A, pieceVar a p S) := by
          refine add_le_add ?_ (add_le_add ?_ (Finset.sum_le_sum fun p hp => ?_))
          · exact pieceVar_ge_Ioi a p₁ S s₁ fun t ht s hs1 =>
              hS p₁ t ht s ⟨le_rfl, fun _ => hs1⟩ ⟨hlt.le, fun h => (hne h).elim⟩
          · exact pieceVar_ge_Iio a p₂ S s₂ fun t ht s hs2 =>
              hS p₂ t ht s ⟨hlt.le, fun h => (hne h).elim⟩ ⟨le_rfl, fun _ => hs2⟩
          · have hp_mem := (Finset.mem_filter.mp hp).2
            have hp1 : p₁ < p := by change p₁.val < p.val; omega
            have hp2 : p < p₂ := hp_mem.2
            exact pieceVar_ge_univ a p S fun t ht s =>
              hS p t ht s ⟨hp1.le, fun h => (ne_of_lt hp1 h).elim⟩
                ⟨hp2.le, fun h => (ne_of_lt hp2 h).elim⟩
      _ = ∑ p ∈ insert p₁ (insert p₂ A), pieceVar a p S := by
          rw [Finset.sum_insert hp₁_not', Finset.sum_insert hp₂_not]
      _ ≤ ∑ p : Fin l, pieceVar a p S := Finset.sum_le_sum_of_subset hsub

end ImplicitAtlas.Impl.Full.XP.Completion.HamiltonianFloer.TrajCompactLimitMorse
end
