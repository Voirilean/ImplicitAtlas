import ImplicitAtlas.Impl.Full.EL.SobolevChartCalculus.Basic
import ImplicitAtlas.Impl.Full.EL.SobolevSectionsBanach.Algebra
import ImplicitAtlas.Impl.Full.XP.TerminalAnalysis.RecoveredFredholm.SectionAtlas.ChartGeometry.Basic

/-!
# Local expressions of Sobolev sections are locally Sobolev on the full chart targets

Pardon, arXiv:1309.2370v6, §B.4 and Remark C.4.2.  A Sobolev section is only required to lie in
`W^{k,p}` of the cores.  Since the chart changes and the transition matrices are smooth, its local
expression in the chart `a` is in `W^{k,p}_loc` of the whole target of `a`.

The constant in `localPieces` is existential *after* the functions, as in the statement of the
card; it is not claimed to be uniform.
-/

noncomputable section

namespace ImplicitAtlas.Impl.Full.XP.TerminalAnalysis.RecoveredFredholm.SectionAtlas.LocalTargets

open ImplicitAtlas.Full.EL ImplicitAtlas.Full.EL.Impl.SobolevChartCalculus
open ImplicitAtlas.Full.EL.Impl.SobolevSectionsBanach.Algebra
open ImplicitAtlas.Impl.Full.XP.TerminalAnalysis.RecoveredFredholm.SectionAtlas.ChartGeometry
open MeasureTheory
open scoped ENNReal

variable {Surf A ι : Type} [Fintype ι]

/-- If `g` is almost everywhere, on each member of a finite cover, a smooth frame change of the
pullback by a smooth chart change of a `W^{k,p}` function, then `g` is in `W^{k,p}`. -/
theorem localPieces {κ : Type} [Fintype κ] (k : ℕ) (p : ℝ≥0∞) (hp : IsSobolevExponent p)
    (U : Set PlaneCoord) (hU : IsOpen U) (Ω : κ → Set PlaneCoord) (hΩ : ∀ j, IsOpen (Ω j))
    (Φ : κ → PlaneCoord → PlaneCoord) (hΦ : ∀ j (r : ℕ), ContDiffOn ℝ r (Φ j) (Ω j))
    (hinv : ∀ j, HasSmoothChartInverse (Ω j) (Φ j)) (V' : κ → Set PlaneCoord)
    (hV' : ∀ j, IsOpen (V' j)) (hm : ∀ j, Set.MapsTo (Φ j) (Ω j) (V' j))
    (Bv : κ → Set PlaneCoord) (hB : ∀ j, IsOpen (Bv j) ∧ IsChartRelCompact (Bv j) (Ω j))
    (M : κ → PlaneCoord → Matrix ι ι ℝ)
    (hM : ∀ j (r : ℕ), ContDiffOn ℝ r (fun z i i' => M j z i i') (Ω j))
    (f : κ → PlaneCoord → ι → ℝ) (hf : ∀ j, IsChartSobolevVec (V' j) k p (f j))
    (g : PlaneCoord → ι → ℝ)
    (hag : ∀ (j : κ) (i : ι), (fun z => g z i) =ᵐ[volume.restrict (Bv j)]
      (fun z => (M j z).mulVec (f j (Φ j z)) i))
    (hcov : U ⊆ ⋃ j, Bv j) :
    IsChartSobolevVec U k p g ∧
      ∃ C : ℝ, 0 < C ∧ chartSobolevNormVec U k p g ≤ C * ∑ j, chartSobolevNormVec (V' j) k p (f j) := by
  have hpiece : ∀ j, ∃ D : ℝ, 0 < D ∧
      IsChartSobolevVec (Bv j) k p (fun z => (M j z).mulVec (f j (Φ j z))) ∧
      chartSobolevNormVec (Bv j) k p (fun z => (M j z).mulVec (f j (Φ j z))) ≤
        D * chartSobolevNormVec (V' j) k p (f j) := by
    intro j
    obtain ⟨C₂, hC₂, V'', hV'', hrel, -, h2⟩ := chartCalculus.2.1 ι (Ω j) (V' j) (hΩ j) (hV' j)
      (Φ j) (hΦ j) (hm j) (hinv j) k p hp (Bv j) (hB j).1 (hB j).2
    obtain ⟨C₃, hC₃, h3⟩ := chartCalculus.2.2.1 ι (Ω j) (hΩ j) (M j) (hM j) k p hp (Bv j)
      (hB j).1 (hB j).2
    have hsub : V'' ⊆ V' j := subset_closure.trans hrel.2
    have hfV : IsChartSobolevVec V'' k p (f j) :=
      isChartSobolevVec_restrict (V' j) V'' hV'' hsub k p (hf j)
    obtain ⟨hcomp, hcompn⟩ := h2 (f j) hfV
    obtain ⟨hmul, hmuln⟩ := h3 _ hcomp
    refine ⟨C₃ * C₂, mul_pos hC₃ hC₂, hmul, hmuln.trans ?_⟩
    rw [mul_assoc]
    refine mul_le_mul_of_nonneg_left (hcompn.trans ?_) hC₃.le
    exact mul_le_mul_of_nonneg_left
      (chartSobolevNormVec_restrict (V' j) V'' hV'' hsub k p (hf j)) hC₂.le
  choose D hD hDs hDn using hpiece
  have hg : ∀ j i, IsChartSobolev (Bv j) k p (fun z => g z i) ∧
      chartSobolevNorm (Bv j) k p (fun z => g z i) ≤ D j * chartSobolevNormVec (V' j) k p (f j) := by
    intro j i
    obtain ⟨h1, -, h1n⟩ := chartCalculus.1 (Bv j) (hB j).1 k p hp _ _ (hag j i).symm (hDs j i)
    refine ⟨h1, ?_⟩
    rw [← h1n]
    refine le_trans ?_ (hDn j)
    unfold chartSobolevNormVec
    exact Finset.single_le_sum (f := fun i =>
      chartSobolevNorm (Bv j) k p fun z => (M j z).mulVec (f j (Φ j z)) i)
      (fun _ _ => ENNReal.toReal_nonneg) (Finset.mem_univ i)
  have hglue : ∀ i, IsChartSobolev U k p (fun z => g z i) ∧ ∃ C : κ → ℝ, (∀ j, 0 < C j) ∧
      chartSobolevNorm U k p (fun z => g z i) ≤
        ∑ j, C j * chartSobolevNorm (Bv j) k p (fun z => g z i) := fun i =>
    chartCalculus.2.2.2 κ U hU Bv (fun j => (hB j).1) hcov k p hp (fun _ z => g z i)
      (fun j => (hg j i).1) (fun z => g z i) (fun _ => Filter.EventuallyEq.refl _ _)
  refine ⟨fun i => (hglue i).1, ?_⟩
  choose C hC hCn using fun i => (hglue i).2
  have hN : ∀ j, 0 ≤ chartSobolevNormVec (V' j) k p (f j) := fun j =>
    Finset.sum_nonneg fun _ _ => ENNReal.toReal_nonneg
  have hE0 : ∀ j, 0 ≤ ∑ i, C i j * D j := fun j =>
    Finset.sum_nonneg fun i _ => (mul_pos (hC i j) (hD j)).le
  refine ⟨1 + ∑ j, ∑ i, C i j * D j,
    add_pos_of_pos_of_nonneg one_pos (Finset.sum_nonneg fun j _ => hE0 j), ?_⟩
  calc chartSobolevNormVec U k p g
      ≤ ∑ i, ∑ j, C i j * D j * chartSobolevNormVec (V' j) k p (f j) := by
        refine Finset.sum_le_sum fun i _ => (hCn i).trans (Finset.sum_le_sum fun j _ => ?_)
        rw [mul_assoc]
        exact mul_le_mul_of_nonneg_left (hg j i).2 (hC i j).le
    _ = ∑ j, (∑ i, C i j * D j) * chartSobolevNormVec (V' j) k p (f j) := by
        rw [Finset.sum_comm]
        exact Finset.sum_congr rfl fun j _ => (Finset.sum_mul _ _ _).symm
    _ ≤ ∑ j, (1 + ∑ j, ∑ i, C i j * D j) * chartSobolevNormVec (V' j) k p (f j) := by
        refine Finset.sum_le_sum fun j _ => mul_le_mul_of_nonneg_right ?_ (hN j)
        exact le_add_of_nonneg_of_le zero_le_one
          (Finset.single_le_sum (f := fun j => ∑ i, C i j * D j) (fun j _ => hE0 j)
            (Finset.mem_univ j))
    _ = (1 + ∑ j, ∑ i, C i j * D j) * ∑ j, chartSobolevNormVec (V' j) k p (f j) :=
        (Finset.mul_sum _ _ _).symm

/-- The local expressions of a Sobolev section are in `W^{k,p}_loc` of the whole chart target. -/
theorem sectionsLocalOnTargets [TopologicalSpace Surf] [Fintype A] [DecidableEq ι]
    (S : ChartSystem Surf A) (T : BundleCocycle S ι) (hS : SmoothNormalizedAtlas S T) (k : ℕ)
    (p : ℝ≥0∞) (hp : IsSobolevExponent p) {s : SectionFamily A ι}
    (hs : s ∈ sobolevSections S T k p) (a : A) :
    IsChartSobolevLocVec (S.chart a).target k p (s a) := by
  intro i V hV hVrel
  obtain ⟨n, Bv, b, hBv, hcov⟩ := exists_ball_refinement (S.chart a).target (S.isOpen_target a)
    (fun b => coreChangeSet S S b a) (fun b => isOpen_coreChangeSet S T hS S T hS b a)
    (closure V) hVrel.1 hVrel.2 (hVrel.2.trans (target_subset_iUnion_coreChangeSet S S a))
  have hΩsub : ∀ j, coreChangeSet S S (b j) a ⊆
      ((S.chart a).symm.trans (S.chart (b j))).source := by
    intro j y hy
    rw [PartialEquiv.trans_source, PartialEquiv.symm_source]
    exact ⟨hy.1, hy.2.1⟩
  have hBsrc : ∀ j, Bv j ⊆ ((S.chart a).symm.trans (S.chart (b j))).source := fun j =>
    subset_closure.trans (((hBv j).2.2.trans Set.inter_subset_right).trans (hΩsub j))
  refine (localPieces (ι := ι) (κ := Fin n) k p hp V hV
    (fun j => coreChangeSet S S (b j) a)
    (fun j => isOpen_coreChangeSet S T hS S T hS (b j) a)
    (fun j y => S.chart (b j) ((S.chart a).symm y))
    (fun j r => ((hS.2 a (b j)).1 r).mono (hΩsub j))
    (fun j => change_hasSmoothChartInverse S T hS S T hS (isSmoothChange_self S T hS a (b j)) _
      (isOpen_coreChangeSet S T hS S T hS (b j) a) (hΩsub j))
    (fun j => S.core (b j)) (fun j => S.isOpen_core (b j)) (fun j y hy => hy.2.2)
    Bv (fun j => ⟨(hBv j).1, (hBv j).2.1, (hBv j).2.2.trans Set.inter_subset_right⟩)
    (fun j z => T.trans (b j) a ((S.chart a).symm z))
    (fun j r => (smooth_matrix_change S S (isSmoothChange_self S T hS (b j) a)
      (fun a' b' x => T.trans a' b' x) (fun r => (hS.2 (b j) a).2 r) r).mono (hΩsub j))
    (fun j => s (b j)) (fun j => hs.2 (b j)) (s a) ?_
    (subset_closure.trans hcov)).1 i
  intro j i'
  have h := ae_restrict_of_ae_restrict_of_subset (hBsrc j) (hs.1 a (b j))
  filter_upwards [h, ae_restrict_mem (hBv j).1.measurableSet] with y hy hyB
  have hsrc := hBsrc j hyB
  rw [PartialEquiv.trans_source, PartialEquiv.symm_source] at hsrc
  have ha : (S.chart a).symm y ∈ (S.chart a).source := (S.chart a).map_target hsrc.1
  have hb : (S.chart a).symm y ∈ (S.chart (b j)).source := hsrc.2
  rw [hy, Matrix.mulVec_mulVec, T.trans_comp a (b j) a _ ha hb ha, T.trans_self a _ ha,
    Matrix.one_mulVec]

end ImplicitAtlas.Impl.Full.XP.TerminalAnalysis.RecoveredFredholm.SectionAtlas.LocalTargets
