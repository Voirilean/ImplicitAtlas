import Mathlib
import ImplicitAtlas.Impl.Full.XP.Completion.FredholmAnalysis.FloerLinearization.Continuity.Norms.TgtTail.Main
import ImplicitAtlas.Impl.Full.XP.Completion.FredholmAnalysis.FloerModels.Complete
import ImplicitAtlas.Impl.Full.EL.SobolevChartCalculus.AE
import ImplicitAtlas.Impl.Full.XP.Completion.FredholmAnalysis.FloerLinearization.Continuity.Operator.Tail.Reps
import ImplicitAtlas.Impl.Full.XP.Completion.FredholmAnalysis.FloerLinearization.Continuity.Operator.Tail.PieceSub

/-! The weighted tail of a component of a form, as a seminorm on the target space, and the
representatives of the source space which are prescribed on an open set. -/

noncomputable section

set_option autoImplicit false

namespace ImplicitAtlas.Impl.Full.XP.Completion.FredholmAnalysis.FloerLinearization.Continuity.Operator.Tail

open MeasureTheory Set Filter Metric ImplicitAtlas.Full.AN ImplicitAtlas.Full.EL
open ImplicitAtlas.Impl.Full.XP.TerminalAnalysis.RecoveredFredholm.FloerEndMap
open ImplicitAtlas.Impl.Full.XP.TerminalAnalysis.RecoveredFredholm.FloerConnectionSection.Model
open ImplicitAtlas.Impl.Full.XP.Completion.FredholmAnalysis
open scoped Manifold ContDiff Topology ENNReal

theorem tail_add {n : ℕ} {k : ℕ} {δ N : ℝ} {f f' : PlaneCoord → Fin n → ℝ}
    (hf : IsFloerTail k δ N f) (hf' : IsFloerTail k δ N f') :
    floerTailNorm k δ N (fun y => f y + f' y) ≤
      floerTailNorm k δ N f + floerTailNorm k δ N f' := by
  obtain ⟨G, hG, hfin⟩ := Seminorm.isFloerTail_iff_jetQ.1 hf
  obtain ⟨G', hG', hfin'⟩ := Seminorm.isFloerTail_iff_jetQ.1 hf'
  rw [Seminorm.floerTailNorm_eq (Seminorm.jet_add hG hG'), Seminorm.floerTailNorm_eq hG,
    Seminorm.floerTailNorm_eq hG', ← ENNReal.toReal_add hfin.ne hfin'.ne]
  exact ENNReal.toReal_mono (ENNReal.add_ne_top.2 ⟨hfin.ne, hfin'.ne⟩)
    (Seminorm.jetQ_add_le hG hG')

section Form

variable {x : FloerOperatorDatum} (c : FloerNormChoice x.raw) (b : Bool) (d : Fin 2)

/-- The weighted tail of the tube coordinates of the component `d` of a form on the end `b`. -/
def tailForm (η : FloerForms x.raw) : ℝ :=
  floerTailNorm (x.raw.k - 1) x.raw.δ c.cut
    (x.raw.tubeExpr b (c.tube b) (fun y => η y (planeDir d)))

theorem tailForm_nonneg (η : FloerForms x.raw) : 0 ≤ tailForm c b d η := ENNReal.toReal_nonneg

theorem tailForm_le (η : FloerForms x.raw) : tailForm c b d η ≤ c.targetNorm η := by
  unfold tailForm FloerNormChoice.targetNorm
  refine (FloerModels.tail_le_alongNorm (x := x) (c := c) (m := x.raw.k - 1) b
    (fun y => η y (planeDir d))).trans ?_
  exact Finset.single_le_sum (s := Finset.univ)
    (f := fun d : Fin 2 => c.alongNorm (x.raw.k - 1) x.raw.δ (fun y => η y (planeDir d)))
    (fun _ _ => FloerModels.alongNorm_nonneg (c := c) (m := x.raw.k - 1) _) (Finset.mem_univ d)

theorem tailForm_add {η η' : FloerForms x.raw} (h : η ∈ c.targetCarrier)
    (h' : η' ∈ c.targetCarrier) :
    tailForm c b d (η + η') ≤ tailForm c b d η + tailForm c b d η' := by
  unfold tailForm
  have e : x.raw.tubeExpr b (c.tube b) (fun y => (η + η') y (planeDir d)) =
      fun y => x.raw.tubeExpr b (c.tube b) (fun y => η y (planeDir d)) y +
        x.raw.tubeExpr b (c.tube b) (fun y => η' y (planeDir d)) y :=
    Seminorm.tubeExpr_add b (c.tube b) (fun y => η y (planeDir d)) (fun y => η' y (planeDir d))
  rw [e]
  exact tail_add ((h.2.2 d).2 b) ((h'.2.2 d).2 b)

variable {Y : Type} [NormedAddCommGroup Y] [NormedSpace ℝ Y] (mt : FloerTargetModel x Y)

/-- The tail of an element of the target space, computed on some representative. -/
def tauY (z : Y) : ℝ :=
  tailForm mt.choice b d (mt.isRealization.exists_rep z).choose

theorem tauY_eq {z : Y} {η : FloerForms x.raw} (h : mt.rel z η) :
    tauY b d mt z = tailForm mt.choice b d η := by
  unfold tauY
  obtain ⟨η', hη'⟩ : ∃ η', η' = (mt.isRealization.exists_rep z).choose := ⟨_, rfl⟩
  have h' : mt.rel z η' := hη' ▸ (mt.isRealization.exists_rep z).choose_spec
  rw [← hη']
  have key : ∀ (η₁ η₂ : FloerForms x.raw), mt.rel z η₁ → mt.rel z η₂ →
      tailForm mt.choice b d η₁ ≤ tailForm mt.choice b d η₂ := by
    intro η₁ η₂ h1 h2
    have h3 := mt.isRealization.rel_add _ _ _ _ h1 (mt.isRealization.rel_smul (-1 : ℝ) _ _ h2)
    rw [neg_one_smul, add_neg_cancel] at h3
    have h4 := mt.isRealization.norm_rep _ _ h3
    rw [norm_zero] at h4
    have h5 : tailForm mt.choice b d (η₁ + (-1 : ℝ) • η₂) ≤ 0 :=
      (tailForm_le mt.choice b d _).trans h4.ge
    have e : η₂ + (η₁ + (-1 : ℝ) • η₂) = η₁ := by
      rw [neg_one_smul]
      abel
    have h6 := tailForm_add mt.choice b d (mt.isRealization.rep_mem _ _ h2)
      (mt.isRealization.rep_mem _ _ h3)
    rw [e] at h6
    linarith
  exact le_antisymm (key η' η h' h) (key η η' h h')

theorem tauY_add (z z' : Y) : tauY b d mt (z + z') ≤ tauY b d mt z + tauY b d mt z' := by
  obtain ⟨η, h⟩ := mt.isRealization.exists_rep z
  obtain ⟨η', h'⟩ := mt.isRealization.exists_rep z'
  rw [tauY_eq b d mt h, tauY_eq b d mt h',
    tauY_eq b d mt (mt.isRealization.rel_add _ _ _ _ h h')]
  exact tailForm_add mt.choice b d (mt.isRealization.rep_mem _ _ h)
    (mt.isRealization.rep_mem _ _ h')

theorem tauY_le (z : Y) : tauY b d mt z ≤ ‖z‖ := by
  obtain ⟨η, h⟩ := mt.isRealization.exists_rep z
  rw [tauY_eq b d mt h, mt.isRealization.norm_rep _ _ h]
  exact tailForm_le mt.choice b d η

theorem tauY_zero : tauY b d mt (0 : Y) = 0 :=
  le_antisymm ((tauY_le b d mt 0).trans (by rw [norm_zero])) (tailForm_nonneg _ _ _ _)

/-- The difference of two representatives represents the difference. -/
theorem rel_sub {z z' : Y} {η η' : FloerForms x.raw} (h : mt.rel z η) (h' : mt.rel z' η') :
    mt.rel (z - z') (fun y => η y - η' y) := by
  have h3 := mt.isRealization.rel_add _ _ _ _ h (mt.isRealization.rel_smul (-1 : ℝ) _ _ h')
  have e1 : z + (-1 : ℝ) • z' = z - z' := by
    rw [neg_one_smul, sub_eq_add_neg]
  have e2 : η + (-1 : ℝ) • η' = fun y => η y - η' y := by
    funext y
    show η y + (-1 : ℝ) • η' y = η y - η' y
    rw [neg_one_smul, sub_eq_add_neg]
  rwa [e1, e2] at h3

end Form

/-! ### Representatives of the source prescribed on a set -/

section Source

variable {x : FloerOperatorDatum} (c : FloerNormChoice x.raw)

theorem carrier_congr {ξ ξ' : FloerAlong x.raw} (h : ∀ᵐ y : PlaneCoord, ξ y = ξ' y)
    (hξ : ξ ∈ c.sourceCarrier) : ξ' ∈ c.sourceCarrier := by
  refine ⟨?_, ?_, ?_⟩
  · have h1 := (measurePreserving_add_right volume (planeDir 0)).quasiMeasurePreserving.ae h
    filter_upwards [hξ.1, h, h1] with y e1 e2 e3
    rw [← e3, ← e2, e1]
  · intro P i
    have hae : (fun y => P.expr ξ y i) =ᵐ[volume.restrict P.region]
        (fun y => P.expr ξ' y i) := by
      refine ae_restrict_of_ae (h.mono fun y hy => ?_)
      show P.expr ξ y i = P.expr ξ' y i
      unfold FloerPatch.expr
      rw [hy]
    exact (ImplicitAtlas.Full.EL.Impl.SobolevChartCalculus.aeInvariant P.region P.isOpen_region
      _ 2 two_exp2 _ _ hae (hξ.2.1 P i)).1
  · intro b
    obtain ⟨G, hG, hfin⟩ := hξ.2.2 b
    refine ⟨G, fun i ab hab => ⟨?_, (hG i ab hab).2⟩, hfin⟩
    obtain ⟨E, hE⟩ := Norms.TgtTail.refl_iso b
    have h1 := E.measurePreserving.quasiMeasurePreserving.ae h
    have hae : (fun y => x.raw.tubeExpr b (c.tube b) ξ y i) =ᵐ[volume.restrict (endStrip c.cut)]
        (fun y => x.raw.tubeExpr b (c.tube b) ξ' y i) := by
      refine ae_restrict_of_ae (h1.mono fun y hy => ?_)
      show x.raw.tubeExpr b (c.tube b) ξ y i = x.raw.tubeExpr b (c.tube b) ξ' y i
      unfold FloerCylinderInput.tubeExpr
      rw [← hE] at hy
      rw [hy]
    exact Tube.word_congr_left hae _ _ (hG i ab hab).1

variable {W : Type} [NormedAddCommGroup W] [NormedSpace ℝ W] (ms : FloerSourceModel x W)

/-- A representative may be replaced on a measurable set by a function equal to it almost
everywhere there. -/
theorem exists_rep_on {w : W} {ξ : FloerAlong x.raw} (hξ : ms.rel w ξ) {S : Set PlaneCoord}
    (hS : MeasurableSet S) (F : FloerAlong x.raw) (hF : ∀ᵐ y ∂(volume.restrict S), ξ y = F y) :
    ∃ ξ' : FloerAlong x.raw, ms.rel w ξ' ∧ ∀ y ∈ S, ξ' y = F y := by
  classical
  have h : ∀ᵐ y : PlaneCoord, ξ y = S.piecewise F ξ y := by
    rw [ae_restrict_iff' hS] at hF
    filter_upwards [hF] with y hy
    by_cases h : y ∈ S
    · rw [piecewise_eq_of_mem _ _ _ h]
      exact hy h
    · rw [piecewise_eq_of_not_mem _ _ _ h]
  refine ⟨S.piecewise F ξ, ms.ae_rep w ξ _ hξ h (carrier_congr ms.choice h
    (ms.isRealization.rep_mem _ _ hξ)), fun y hy => piecewise_eq_of_mem _ _ _ hy⟩

end Source

/-- Continuous (`C^2`) representatives of all components. -/
theorem sob_rep {k m : ℕ} (hk : 4 ≤ k) {O : Set PlaneCoord} (hO : IsOpen O)
    {f : PlaneCoord → Fin m → ℝ} (hf : ∀ i, IsChartSobolev O k 2 (fun y => f y i)) :
    ∃ c : PlaneCoord → Fin m → ℝ, ContinuousOn c O ∧
      (∀ i, (fun y => f y i) =ᵐ[volume.restrict O] fun y => c y i) ∧
      (∀ i, IsChartSobolev O k 2 (fun y => c y i)) ∧
      (∀ i, chartSobolevENorm O k 2 (fun y => c y i) =
        chartSobolevENorm O k 2 (fun y => f y i)) := by
  have hpc : ChartSobolevPointwiseCondition k 2 (2 : ℝ≥0∞) := by
    unfold ChartSobolevPointwiseCondition
    have h2 : (2 : ℝ≥0∞).toReal = 2 := by norm_num
    have : (4 : ℝ) ≤ k := by exact_mod_cast hk
    rw [h2]
    push_cast
    linarith
  have h : ∀ i, ∃ R : PlaneCoord → ℝ, ContDiffOn ℝ 2 R O ∧
      (fun y => f y i) =ᵐ[volume.restrict O] R := fun i =>
    ImplicitAtlas.Impl.Full.XP.TerminalAnalysis.RecoveredFredholm.LocalChart.Representative.representativeEmbedding
      O hO k 2 2 two_exp2 hpc _ (hf i)
  choose R hR hae using h
  refine ⟨fun y i => R i y, continuousOn_pi.2 fun i => (hR i).continuousOn, hae, fun i => ?_,
    fun i => ?_⟩
  · exact (ImplicitAtlas.Full.EL.Impl.SobolevChartCalculus.aeInvariant O hO k 2 two_exp2 _ _
      (hae i) (hf i)).1
  · exact enorm_congr_ae hO (hae i) (hf i)

end ImplicitAtlas.Impl.Full.XP.Completion.FredholmAnalysis.FloerLinearization.Continuity.Operator.Tail
end
