import ImplicitAtlas.Impl.Full.GW.CokernelComparison.OperatorExtAux

/-!
# Bounded extension of `linearizedDbar` to `W^{k,p} → W^{k-1,p}`

Proves that `linearizedDbar c` extends uniquely from smooth directions to a bounded linear operator
`sobolevOp H k p hadm M c : Source H k p hp →L[ℝ] ↥(FormSpace H k p hp)`, characterizes
`IsSobolevValue H k p c`, and discharges the first two conjuncts of `SobolevFredholm H k p c`.
-/

noncomputable section

open scoped Manifold ContDiff ENNReal BigOperators Topology
open Set Filter MeasureTheory
open ImplicitAtlas.Full ImplicitAtlas.Full.EL ImplicitAtlas.Full.GW ImplicitAtlas.Full.GW.Vertical
open ImplicitAtlas.Full.GW.Vertical.Impl
open ImplicitAtlas.Full.EL.Impl.SobolevChartBanach
open ImplicitAtlas.Full.EL.Impl.SobolevChartCalculus
open ImplicitAtlas.Full.EL.Impl.SobolevSectionsBanach.Algebra
open ImplicitAtlas.Impl.Full.GW.AtlasRegularity.HighOrder.Dbar
open ImplicitAtlas.Impl.Full.GW.AtlasRegularity.Change.Up
open ImplicitAtlas.Impl.Full.GW.AtlasRegularity.Change.Down.ClosedRange
open ImplicitAtlas.Impl.Full.XP.TerminalAnalysis.RecoveredFredholm.Elliptic.Cylindrical.Rellich
open ImplicitAtlas.Impl.Full.XP.TerminalAnalysis.RecoveredFredholm.Elliptic.Normalization

namespace ImplicitAtlas.Impl.Full.GW.CokernelComparison

variable {g n : ℕ} {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V]
  {X : Type} [TopologicalSpace X] [ChartedSpace V X] {W : ClosedSymplectic V X}
  {atlas : ThickeningAtlas} {J : TameJ W} {β : H₂ X}
  {ι : Type} [Fintype ι] {α : ι → ThickeningDatum g n atlas J}
  {a : ThickenedMap J β α}

/-- Uniform boundedness of `linearizedDbar c` on smooth directions in the model cover `M.H`. -/
theorem linearizedDbar_bound_model {k₀ : ℕ} {p₀ : ℝ} (M : Model a k₀ p₀) (c : Coordinates M)
    (k : ℕ) (hk : 1 ≤ k) {p : ℝ} (hp1 : 1 < p) :
    ∃ C : ℝ, 0 < C ∧ ∀ w : Directions a, SmoothDirection a w →
      formNorm M.H k p (linearizedDbar c w) ≤ C * directionNorm M.H k p w := by
  set p' : ℝ≥0∞ := ENNReal.ofReal p
  have hp : IsSobolevExponent p' := ⟨ENNReal.one_lt_ofReal.2 hp1, ENNReal.ofReal_lt_top⟩
  have hcomp : ∀ (l : Fin 2) (i : Fin M.H.count) (j : Fin M.H.dim),
      ∃ C : ℝ, 0 < C ∧ ∀ w : Directions a, SmoothDirection a w →
        chartSobolevNorm (M.H.core i) (k - 1) p' (M.H.target (linearizedDbar c w) l i j) ≤
          C * directionNorm M.H k p w := by
    intro l i j
    have hD := isOpen_chartDomain M.H i
    have hrel := core_relCompact_chartDomain M.H i
    have hsub : M.H.core i ⊆ chartDomain M.H i := subset_closure.trans hrel.2
    have hJM_cd : ∀ (m : Fin 2) (j' : Fin M.H.dim) (r : ℕ),
        ContDiffOn ℝ r (fun y => (1 / 2 : ℝ) * (jDomChart M i l y m * jMat M i y j j')) (chartDomain M.H i) :=
      fun m j' r => by
        let pm : PlaneCoord →L[ℝ] ℝ := EuclideanSpace.proj m
        have h1 : ContDiffOn ℝ r (fun y => jDomChart M i l y m) (chartDomain M.H i) :=
          (pm.contDiff.comp_contDiffOn ((contDiffOn_jDomChart M i l).mono Set.inter_subset_left)).of_le
            (WithTop.coe_le_coe.mpr le_top)
        have h2 : ContDiffOn ℝ r (fun y => jMat M i y j j') (chartDomain M.H i) :=
          contDiffOn_pi.1 (contDiffOn_pi.1 (contDiffOn_jMat M i r) j) j'
        exact contDiffOn_const.mul (h1.mul h2)
    choose C1 hC1 hbd1 using fun (m : Fin 2) (j' : Fin M.H.dim) =>
      scalar_mul_sobolev_bound hD (M.H.isOpen i) hrel (k - 1) hp _ (hJM_cd m j')
    choose C0 hC0 hbd0 using fun (j' : Fin M.H.dim) =>
      scalar_mul_sobolev_bound hD (M.H.isOpen i) hrel (k - 1) hp (dbarLinA M c i l j j')
        (contDiffOn_dbarLinA M c i l j j')
    let Ctot : ℝ := 1 + ∑ m : Fin 2, ∑ j' : Fin M.H.dim, C1 m j' + ∑ j' : Fin M.H.dim, C0 j'
    have hCtot : 0 < Ctot := by
      have h1 : 0 ≤ ∑ m : Fin 2, ∑ j' : Fin M.H.dim, C1 m j' :=
        Finset.sum_nonneg fun m _ => Finset.sum_nonneg fun j' _ => (hC1 m j').le
      have h2 : 0 ≤ ∑ j' : Fin M.H.dim, C0 j' := Finset.sum_nonneg fun j' _ => (hC0 j').le
      dsimp only [Ctot]; linarith
    refine ⟨Ctot, hCtot, fun w hw => ?_⟩
    have hw_sob : SobolevDirection M.H k p w := smoothDirection_sobolev hw M.H k hp1
    have hnorm_le_dir : ∀ j', chartSobolevNorm (M.H.core i) k p' (M.H.source w i j') ≤ directionNorm M.H k p w :=
      fun j' => by
        unfold directionNorm Cover.norm
        exact (Finset.single_le_sum (f := fun j₁ => chartSobolevNorm (M.H.core i) k p' (M.H.source w i j₁))
          (fun _ _ => ENNReal.toReal_nonneg) (Finset.mem_univ j')).trans
          (Finset.single_le_sum (f := fun i₁ => ∑ j₁, chartSobolevNorm (M.H.core i₁) k p' (M.H.source w i₁ j₁))
            (fun _ _ => Finset.sum_nonneg fun _ _ => ENNReal.toReal_nonneg) (Finset.mem_univ i))
    have hfd_sob : ∀ (m : Fin 2) (j' : Fin M.H.dim),
        IsChartSobolev (M.H.core i) (k - 1) p' (fun y => fderiv ℝ (M.H.source w i j') y (planeDir m)) ∧
        chartSobolevNorm (M.H.core i) (k - 1) p' (fun y => fderiv ℝ (M.H.source w i j') y (planeDir m)) ≤
          directionNorm M.H k p w := fun m j' => by
      have h1 := chartSobolevNorm_fderiv_le (M.H.isOpen i) hD hsub hk hp
        ((smoothDirection_contDiffOn hw M.H i j').of_le (WithTop.coe_le_coe.mpr le_top)) (hw_sob i j').1 m
      exact ⟨h1.1, h1.2.trans (hnorm_le_dir j')⟩
    have hlow_sob : ∀ j' : Fin M.H.dim,
        IsChartSobolev (M.H.core i) (k - 1) p' (M.H.source w i j') ∧
        chartSobolevNorm (M.H.core i) (k - 1) p' (M.H.source w i j') ≤ directionNorm M.H k p w := fun j' => by
      have h1 := chartSobolevNorm_le_of_order_le (M.H.isOpen i) (Nat.sub_le k 1) hp (hw_sob i j').1
      exact ⟨h1.1, h1.2.trans (hnorm_le_dir j')⟩
    -- Express `M.H.target (linearizedDbar c w) l i j` as a finite sum of `W^{k-1,p}` terms on `M.H.core i`.
    let t0 : PlaneCoord → ℝ := fun y => (1 / 2 : ℝ) * fderiv ℝ (M.H.source w i j) y (planeDir l)
    let t1 : Fin 2 × Fin M.H.dim → PlaneCoord → ℝ := fun q y =>
      ((1 / 2 : ℝ) * (jDomChart M i l y q.1 * jMat M i y j q.2)) * fderiv ℝ (M.H.source w i q.2) y (planeDir q.1)
    let t2 : Fin M.H.dim → PlaneCoord → ℝ := fun j' y => dbarLinA M c i l j j' y * M.H.source w i j' y
    have ht0 : IsChartSobolev (M.H.core i) (k - 1) p' t0 ∧
        chartSobolevNorm (M.H.core i) (k - 1) p' t0 ≤ directionNorm M.H k p w := by
      obtain ⟨G, hG⟩ := (hfd_sob l j).1
      refine ⟨⟨_, smulJet (M.H.core i) (k - 1) p' (1 / 2) _ G hG⟩, ?_⟩
      rw [chartNorm_smul (M.H.core i) (M.H.isOpen i) (k - 1) p' hp (1 / 2) _ (hfd_sob l j).1]
      have hnn : 0 ≤ chartSobolevNorm (M.H.core i) (k - 1) p' (fun y => fderiv ℝ (M.H.source w i j) y (planeDir l)) :=
        ENNReal.toReal_nonneg
      have habs : |(1 / 2 : ℝ)| = 1 / 2 := by norm_num
      rw [habs]; linarith [(hfd_sob l j).2]
    have ht1 : ∀ q : Fin 2 × Fin M.H.dim, IsChartSobolev (M.H.core i) (k - 1) p' (t1 q) ∧
        chartSobolevNorm (M.H.core i) (k - 1) p' (t1 q) ≤ C1 q.1 q.2 * directionNorm M.H k p w := fun q =>
      ⟨(hbd1 q.1 q.2 _ (hfd_sob q.1 q.2).1).1,
       (hbd1 q.1 q.2 _ (hfd_sob q.1 q.2).1).2.trans (mul_le_mul_of_nonneg_left (hfd_sob q.1 q.2).2 (hC1 q.1 q.2).le)⟩
    have ht2 : ∀ j' : Fin M.H.dim, IsChartSobolev (M.H.core i) (k - 1) p' (t2 j') ∧
        chartSobolevNorm (M.H.core i) (k - 1) p' (t2 j') ≤ C0 j' * directionNorm M.H k p w := fun j' =>
      ⟨(hbd0 j' _ (hlow_sob j').1).1,
       (hbd0 j' _ (hlow_sob j').1).2.trans (mul_le_mul_of_nonneg_left (hlow_sob j').2 (hC0 j').le)⟩
    have hsum_gen : ∀ {κ : Type} [DecidableEq κ] (s : Finset κ) (f : κ → PlaneCoord → ℝ) (B : κ → ℝ),
        (∀ q ∈ s, IsChartSobolev (M.H.core i) (k - 1) p' (f q) ∧ chartSobolevNorm (M.H.core i) (k - 1) p' (f q) ≤ B q) →
        IsChartSobolev (M.H.core i) (k - 1) p' (fun y => ∑ q ∈ s, f q y) ∧
        chartSobolevNorm (M.H.core i) (k - 1) p' (fun y => ∑ q ∈ s, f q y) ≤ ∑ q ∈ s, B q := by
      intro κ _ s f B hf
      induction s using Finset.induction_on with
      | empty =>
        simp only [Finset.sum_empty]
        exact ⟨⟨_, zeroJet _ _ _⟩, le_of_eq (chartNorm_zero (M.H.core i) (M.H.isOpen i) (k - 1) p' hp)⟩
      | @insert q₀ s hq₀ ih =>
        have h1 := hf q₀ (Finset.mem_insert_self q₀ s)
        have h2 := ih fun q hq => hf q (Finset.mem_insert_of_mem hq)
        have heq : (fun y => ∑ q ∈ insert q₀ s, f q y) = fun y => f q₀ y + ∑ q ∈ s, f q y :=
          funext fun y => Finset.sum_insert hq₀
        rw [heq, Finset.sum_insert hq₀]
        obtain ⟨G₁, hG₁⟩ := h1.1; obtain ⟨G₂, hG₂⟩ := h2.1
        exact ⟨⟨_, addJet (M.H.core i) (M.H.isOpen i) (k - 1) p' hp _ _ G₁ G₂ hG₁ hG₂⟩,
          (chartNorm_add_le (M.H.core i) (M.H.isOpen i) (k - 1) p' hp _ _ h1.1 h2.1).trans (add_le_add h1.2 h2.2)⟩
    have hs1 := hsum_gen Finset.univ t1 (fun q => C1 q.1 q.2 * directionNorm M.H k p w) (fun q _ => ht1 q)
    have hs2 := hsum_gen Finset.univ t2 (fun j' => C0 j' * directionNorm M.H k p w) (fun j' _ => ht2 j')
    have hae : (fun y => (t0 y + ∑ q : Fin 2 × Fin M.H.dim, t1 q y) + ∑ j' : Fin M.H.dim, t2 j' y) =ᵐ[volume.restrict (M.H.core i)]
        M.H.target (linearizedDbar c w) l i j :=
      (ae_restrict_iff' (M.H.isOpen i).measurableSet).2 (Eventually.of_forall fun y hy => by
        rw [linearizedDbar_target M c hw i l j (hsub hy)]
        dsimp only [linFormula, t0, t1, t2]
        rw [Fintype.sum_prod_type (f := fun q : Fin 2 × Fin M.H.dim =>
          (1 / 2 : ℝ) * (jDomChart M i l y q.1 * jMat M i y j q.2) *
            fderiv ℝ (M.H.source w i q.2) y (planeDir q.1))]
        simp only [mul_add, Finset.mul_sum, mul_assoc])
    have ⟨G0, hG0⟩ := ht0.1; have ⟨G1, hG1⟩ := hs1.1; have ⟨G2, hG2⟩ := hs2.1
    have h01 : IsChartSobolev (M.H.core i) (k - 1) p' (fun y => t0 y + ∑ q, t1 q y) :=
      ⟨_, addJet (M.H.core i) (M.H.isOpen i) (k - 1) p' hp _ _ G0 G1 hG0 hG1⟩
    have ⟨G01, hG01⟩ := h01
    have htot_sob : IsChartSobolev (M.H.core i) (k - 1) p'
        (fun y => (t0 y + ∑ q, t1 q y) + ∑ j', t2 j' y) :=
      ⟨_, addJet (M.H.core i) (M.H.isOpen i) (k - 1) p' hp _ _ G01 G2 hG01 hG2⟩
    rw [← (chartCalculus.1 (M.H.core i) (M.H.isOpen i) (k - 1) p' hp _ _ hae htot_sob).2.2]
    have hle1 := chartNorm_add_le (M.H.core i) (M.H.isOpen i) (k - 1) p' hp _ _ h01 hs2.1
    have hle2 := chartNorm_add_le (M.H.core i) (M.H.isOpen i) (k - 1) p' hp _ _ ht0.1 hs1.1
    have hsum1_eq : ∑ q : Fin 2 × Fin M.H.dim, C1 q.1 q.2 * directionNorm M.H k p w =
        (∑ m : Fin 2, ∑ j' : Fin M.H.dim, C1 m j') * directionNorm M.H k p w := by
      rw [Fintype.sum_prod_type]; simp only [← Finset.sum_mul]
    have hsum2_eq : ∑ j' : Fin M.H.dim, C0 j' * directionNorm M.H k p w =
        (∑ j' : Fin M.H.dim, C0 j') * directionNorm M.H k p w := (Finset.sum_mul ..).symm
    have hcomb := hle1.trans (add_le_add (hle2.trans (add_le_add ht0.2 hs1.2)) hs2.2)
    rw [hsum1_eq, hsum2_eq] at hcomb
    exact hcomb.trans (le_of_eq (by dsimp only [Ctot]; ring))
  choose Cij hCij hbd using hcomp
  refine ⟨∑ l, ∑ i, ∑ j, Cij l i j + 1,
    add_pos_of_nonneg_of_pos (Finset.sum_nonneg fun l _ => Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun j _ => (hCij l i j).le) zero_lt_one,
    fun w hw => ?_⟩
  have hnn : 0 ≤ directionNorm M.H k p w := by
    unfold directionNorm Cover.norm
    exact Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => ENNReal.toReal_nonneg
  calc formNorm M.H k p (linearizedDbar c w)
      ≤ ∑ l, ∑ i, ∑ j, Cij l i j * directionNorm M.H k p w :=
        Finset.sum_le_sum fun l _ => Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => hbd l i j w hw
    _ = (∑ l, ∑ i, ∑ j, Cij l i j) * directionNorm M.H k p w := by simp only [← Finset.sum_mul]
    _ ≤ (∑ l, ∑ i, ∑ j, Cij l i j + 1) * directionNorm M.H k p w := by nlinarith

/-- Uniform boundedness of `linearizedDbar c` on smooth directions for any cover `H`. -/
theorem linearizedDbar_bound {k₀ : ℕ} {p₀ : ℝ} (M : Model a k₀ p₀) (c : Coordinates M)
    (H : Cover a) (k : ℕ) (hk : 1 ≤ k) {p : ℝ} (hp1 : 1 < p) :
    ∃ C : ℝ, 0 < C ∧ ∀ w : Directions a, SmoothDirection a w →
      formNorm H k p (linearizedDbar c w) ≤ C * directionNorm H k p w := by
  obtain ⟨Cm, hCm, hbm⟩ := linearizedDbar_bound_model M c k hk hp1
  obtain ⟨Cs, hCs, hbs⟩ := cover_source_bound H M.H k hp1
  obtain ⟨Ct, hCt, hbt⟩ := cover_target_bound M.H H k hp1
  refine ⟨Ct * Cm * Cs, by positivity, fun w hw => ?_⟩
  have h1 := (hbt (linearizedDbar c w) (smoothForm_sobolev (linearizedDbar_smoothForm M c hw) M.H k hp1)).2
  have h2 := hbm w hw
  have h3 := (hbs w (smoothDirection_sobolev hw H k hp1)).2
  exact h1.trans ((mul_le_mul_of_nonneg_left (h2.trans (mul_le_mul_of_nonneg_left h3 hCm.le)) hCt.le).trans
    (le_of_eq (by ring)))

/-- Unconditional triangle inequality for `formNorm` (even when `ζ` is not Sobolev, since
non-Sobolev components have `chartSobolevNorm = 0`). -/
theorem formNorm_le_add_sub (H : Cover a) (k : ℕ) {p : ℝ} (hp1 : 1 < p)
    {η : NormalizedSections J a.domain a.u} (hη : SobolevForm H k p η)
    (ζ : NormalizedSections J a.domain a.u) :
    formNorm H k p ζ ≤ formNorm H k p η + formNorm H k p (η - ζ) := by
  set p' : ℝ≥0∞ := ENNReal.ofReal p
  have hp : IsSobolevExponent p' := ⟨ENNReal.one_lt_ofReal.2 hp1, ENNReal.ofReal_lt_top⟩
  have hp0 : 0 < p'.toReal := ENNReal.toReal_pos (zero_lt_one.trans hp.1).ne' hp.2.ne
  unfold formNorm Cover.norm
  simp only [← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun l _ => Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => ?_
  by_cases hsob : IsChartSobolev (H.core i) (k - 1) p' (H.target ζ l i j)
  · have hsub_eq : H.target (η - ζ) l i j = fun y => H.target η l i j y - H.target ζ l i j y := funext fun y => by
      rw [sub_eq_add_neg, ← neg_one_smul ℝ ζ, target_add, target_smul]; ring
    have hdiff_sob : IsChartSobolev (H.core i) (k - 1) p' (H.target (η - ζ) l i j) := by
      rw [hsub_eq]; exact isChartSobolev_sub (H.isOpen i) hp (hη.2 l i j) hsob
    have hrec : H.target ζ l i j = fun y => H.target η l i j y + (-1 : ℝ) * H.target (η - ζ) l i j y :=
      funext fun y => by rw [hsub_eq]; ring
    have hneg_sob : IsChartSobolev (H.core i) (k - 1) p' (fun y => (-1 : ℝ) * H.target (η - ζ) l i j y) := by
      obtain ⟨G, hG⟩ := hdiff_sob; exact ⟨_, smulJet (H.core i) (k - 1) p' (-1) _ G hG⟩
    rw [hrec]
    refine (chartNorm_add_le (H.core i) (H.isOpen i) (k - 1) p' hp _ _ (hη.2 l i j) hneg_sob).trans ?_
    rw [chartNorm_smul (H.core i) (H.isOpen i) (k - 1) p' hp (-1) _ hdiff_sob, abs_neg, abs_one, one_mul]
  · have hpow : chartSobolevNormPow (H.core i) (k - 1) p' (H.target ζ l i j) = ⊤ := by
      unfold chartSobolevNormPow
      refine iInf_eq_top.2 fun G => iInf_eq_top.2 fun hG => (hsob ⟨G, hG⟩).elim
    have h0 : chartSobolevNorm (H.core i) (k - 1) p' (H.target ζ l i j) = 0 := by
      simp [chartSobolevNorm, chartSobolevENorm, hpow, ENNReal.top_rpow_of_pos (inv_pos.2 hp0)]
    rw [h0]; exact add_nonneg ENNReal.toReal_nonneg ENNReal.toReal_nonneg

end ImplicitAtlas.Impl.Full.GW.CokernelComparison

end
