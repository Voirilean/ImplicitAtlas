import ImplicitAtlas.Impl.Full.XP.TerminalAnalysis.RecoveredFredholm.FloerEndMap.Tube.Comp.Mollify

noncomputable section
open ImplicitAtlas.Full.EL MeasureTheory Filter
open scoped ContDiff ENNReal Topology
namespace ImplicitAtlas.Impl.Full.XP.TerminalAnalysis.RecoveredFredholm.FloerEndMap.Tube.Comp
open ImplicitAtlas.Full.EL.Impl.SobolevChartEmbedding.RieszKernel

private theorem index_mem {k a b : ℕ} :
    (a,b) ∈ chartMultiIndices k ↔ a + b ≤ k := by
  simp [chartMultiIndices]
  omega

private theorem coordinateSmooth {m : ℕ} {u : PlaneCoord → Fin m → ℝ}
    (hu : ContDiff ℝ ∞ u) (j : Fin m) : ContDiff ℝ ∞ (fun x => u x j) :=
  (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin m => ℝ) j).contDiff.comp hu

/-- The canonical word only evaluates the derivative on unit vectors,
and coordinate projection has norm at most one for the Pi norm. -/
private theorem scalarWord_bound {m : ℕ} {u : PlaneCoord → Fin m → ℝ}
    (hu : ContDiff ℝ ∞ u) (j : Fin m) (ab : ℕ × ℕ) (x : PlaneCoord) :
    ‖chartWordDeriv (chartDirectionWord ab) (fun y => u y j) x‖ ≤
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
  let p : (Fin m → ℝ) →L[ℝ] ℝ :=
    ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin m => ℝ) j
  have hcomp := p.iteratedFDeriv_comp_left (hu.contDiffAt : ContDiffAt ℝ ∞ u x) (i := w.length) (by exact_mod_cast le_top)
  change iteratedFDeriv ℝ w.length (fun y => u y j) x =
    p.compContinuousMultilinearMap (iteratedFDeriv ℝ w.length u x) at hcomp
  change ‖chartWordDeriv w (fun y => u y j) x‖ ≤ _
  rw [chartWordDeriv_eq_iteratedFDeriv w _ (fun n => (coordinateSmooth hu j).of_le (by exact_mod_cast le_top)),
    hcomp, ← hwlen]
  change ‖(iteratedFDeriv ℝ w.length u x (fun i => w.get i)) j‖ ≤ _
  refine (norm_le_pi_norm _ j).trans ?_
  have hp : (∏ i : Fin w.length, ‖w.get i‖) = 1 := by
    apply Finset.prod_eq_one
    intro i hi
    exact hwUnit i
  have hh := (iteratedFDeriv ℝ w.length u x).le_opNorm (fun i => w.get i)
  rw [hp, mul_one] at hh
  exact hh

set_option maxHeartbeats 1000000 in
theorem smoothOutputBounds :
  ∀ (n m k : ℕ) (V : Set PlaneCoord) (hV : IsOpen V)
      (hVfin : volume V ≠ ⊤) (A B : ℝ≥0∞) (hA : A ≠ ⊤) (hB : B ≠ ⊤),
      ∃ C : ℝ≥0∞, C ≠ ⊤ ∧
        ∀ (g : PlaneCoord → ℝ × (Fin n → ℝ)) (u : PlaneCoord → Fin m → ℝ),
          ContDiff ℝ ∞ g → ContDiff ℝ ∞ u →
          (∀ r : ℕ, r ≤ k →
            (∫⁻ x in V, (‖iteratedFDeriv ℝ r g x‖₊ : ℝ≥0∞) ^ (2 : ℝ)) ≤ B) →
          (∀ x ∈ V, ∀ r : ℕ, r ≤ k →
            (‖iteratedFDeriv ℝ r u x‖₊ : ℝ≥0∞) ^ (2 : ℝ) ≤
              A * (1 + ∑ s ∈ Finset.range (k + 1),
                (‖iteratedFDeriv ℝ s g x‖₊ : ℝ≥0∞) ^ (2 : ℝ))) →
          (∀ j, IsChartSobolev V k 2 (fun y => u y j)) ∧
          (∑ j, chartSobolevENorm V k 2 (fun y => u y j)) ≤ C := by
  classical
  intro n m k V hV hVfin A B hA hB
  let D := A * (volume V + ∑ _s ∈ Finset.range (k + 1), B)
  have hD : D ≠ ⊤ := ENNReal.mul_ne_top hA
    (ENNReal.add_ne_top.mpr ⟨hVfin, ENNReal.sum_ne_top.mpr (fun _ _ => hB)⟩)
  let K := ∑ _ab ∈ chartMultiIndices k, D
  have hK : K ≠ ⊤ := ENNReal.sum_ne_top.mpr (fun _ _ => hD)
  let C : ℝ≥0∞ := ∑ _j : Fin m, K ^ (1 / (2 : ℝ))
  refine ⟨C, ENNReal.sum_ne_top.mpr (fun _ _ =>
    ENNReal.rpow_ne_top_of_nonneg (by norm_num) hK), ?_⟩
  intro g u hg hu hgb hua
  let L (s : ℕ) (x : PlaneCoord) : ℝ≥0∞ :=
    (‖iteratedFDeriv ℝ s g x‖₊ : ℝ≥0∞) ^ (2 : ℝ)
  have hLm (s : ℕ) : Measurable (L s) := by
    exact ((hg.continuous_iteratedFDeriv (m := s) (by exact_mod_cast le_top)).enorm.measurable).pow_const _
  have hInt (r : ℕ) (hr : r ≤ k) :
      (∫⁻ x in V, (‖iteratedFDeriv ℝ r u x‖₊ : ℝ≥0∞) ^ (2 : ℝ)) ≤ D := by
    calc
      _ ≤ ∫⁻ x in V, A * (1 + ∑ s ∈ Finset.range (k + 1), L s x) := by
        apply lintegral_mono_ae
        filter_upwards [ae_restrict_mem hV.measurableSet] with x hx
        exact hua x hx r hr
      _ = A * (volume V + ∑ s ∈ Finset.range (k + 1), ∫⁻ x in V, L s x) := by
        rw [lintegral_const_mul' _ _ hA, lintegral_add_left measurable_const,
          lintegral_finset_sum _ (fun s _ => hLm s), lintegral_const, one_mul,
          Measure.restrict_apply_univ]
      _ ≤ D := by
        unfold D
        apply mul_le_mul_left'
        apply add_le_add_left
        exact Finset.sum_le_sum (fun s hs =>
          hgb s (Nat.lt_succ_iff.mp (Finset.mem_range.mp hs)))
  let G (j : Fin m) (ab : ℕ × ℕ) : PlaneCoord → ℝ :=
    chartWordDeriv (chartDirectionWord ab) (fun y => u y j)
  have hG (j : Fin m) (ab : ℕ × ℕ) :
      ContDiff ℝ ∞ (G j ab) ∧
      chartWeakDerivMulti V ab (fun y => u y j) (G j ab) :=
    smoothWordWeak hV (coordinateSmooth hu j) _
  have hGInt (j : Fin m) (ab : ℕ × ℕ) (hab : ab ∈ chartMultiIndices k) :
      (∫⁻ x in V, (‖G j ab x‖₊ : ℝ≥0∞) ^ (2 : ℝ)) ≤ D := by
    refine le_trans ?_ (hInt (ab.1 + ab.2) (index_mem.mp hab))
    apply lintegral_mono
    intro x
    apply ENNReal.rpow_le_rpow _ (by norm_num)
    exact ENNReal.coe_le_coe.mpr (scalarWord_bound hu j ab x)
  have hGmem (j : Fin m) (ab : ℕ × ℕ) (hab : ab ∈ chartMultiIndices k) :
      Memℒp (G j ab) 2 (volume.restrict V) := by
    refine ⟨(hG j ab).1.continuous.measurable.aestronglyMeasurable, ?_⟩
    rw [eLpNorm_eq_lintegral_rpow_enorm (by norm_num) (by simp)]
    apply lt_top_iff_ne_top.mpr
    apply ENNReal.rpow_ne_top_of_nonneg (by positivity)
    have hh := (hGInt j ab hab).trans_lt (lt_top_iff_ne_top.mpr hD)
    simpa using hh.ne
  have hJet (j : Fin m) : HasChartWeakJet V k 2 (fun y => u y j) (G j) :=
    fun ab hab => ⟨(hG j ab).2, hGmem j ab hab⟩
  refine ⟨fun j => ⟨G j,hJet j⟩, ?_⟩
  unfold C
  apply Finset.sum_le_sum
  intro j hj
  unfold chartSobolevENorm
  rw [show (1 / (2 : ℝ≥0∞).toReal) = 1 / (2 : ℝ) by norm_num]
  apply ENNReal.rpow_le_rpow _ (by norm_num)
  apply (iInf₂_le (G j) (hJet j)).trans
  unfold chartJetNormPow K
  apply Finset.sum_le_sum
  intro ab hab
  simpa using hGInt j ab hab

end ImplicitAtlas.Impl.Full.XP.TerminalAnalysis.RecoveredFredholm.FloerEndMap.Tube.Comp
end
