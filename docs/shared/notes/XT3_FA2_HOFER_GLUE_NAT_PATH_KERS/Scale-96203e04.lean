import ImplicitAtlas.Impl.Full.XP.Completion.FredholmAnalysis.HoferGluing.Naturality.PathDeform.Family.Kers.Positive
noncomputable section
set_option maxHeartbeats 2400000
set_option synthInstance.maxHeartbeats 100000
namespace ImplicitAtlas.Impl.Full.XP.Completion.FredholmAnalysis.HoferGluing.Naturality.PathDeform.Family.Kers

open Set Filter Topology MeasureTheory
open ImplicitAtlas.Full.EL ImplicitAtlas.Full.EL.FamilyDet ImplicitAtlas.Full.AN
open ImplicitAtlas.Impl.Full.XP.Completion.FredholmAnalysis
open ImplicitAtlas.Impl.Full.XP.Completion.FredholmAnalysis.FloerModels
open ImplicitAtlas.Impl.Full.XP.Completion.FredholmAnalysis.HoferLocal.PathIndependence.UnitaryLoop.UnitaryReplacement.SameStage
open ImplicitAtlas.Impl.Full.XP.TerminalAnalysis.RecoveredFredholm.FloerConnectionSection.Model
open ImplicitAtlas.Impl.Full.XP.Completion.FredholmAnalysis.HoferLocal.Coherence
open scoped Manifold

open ImplicitAtlas.Impl.Full.XP.TerminalAnalysis.RecoveredFredholm.FloerEndMap

attribute [local instance] FloerDataFamily.normedWs FloerDataFamily.spaceWs
  FloerDataFamily.normedYs FloerDataFamily.spaceYs
variable {T : FloerTarget} {p q : FloerEnd T} {k : ℕ} {δ : ℝ}
  {m n : FloerModelledDatum T p q k δ} {t : FloerTransport m n}

open ImplicitAtlas.Impl.Full.XP.Completion.FredholmAnalysis.HoferGluing
open ImplicitAtlas.Impl.Full.XP.Completion.FredholmAnalysis.HoferGluing.Associativity.TripleLinear
open ImplicitAtlas.Impl.Full.XP.TerminalAnalysis.RecoveredFredholm.DeterminantFamily.Correction
open ImplicitAtlas.Impl.Full.XP.Completion.FredholmAnalysis.FloerLinearization.Index

open ImplicitAtlas.Impl.Full.XP.Completion.FredholmAnalysis.HoferGluing.Naturality.PathDeform.Family.L3
open ImplicitAtlas.Full.EL.FloerGluingAssoc
open ImplicitAtlas.Impl.Full.XP.Completion.FredholmAnalysis.HoferGluing.Preglue
open ImplicitAtlas.Impl.Full.XP.Completion.FredholmAnalysis.HoferGluing.ChoiceIndep.Neck
  (floerMetric_nonneg' floerMetric_add_sq_le)

theorem budget_smul (D : FloerModelledDatum T p q k δ) (L M a : ℝ) (x y : D.W) :
    budget D L M (a • x) (a • y) = a^2 * budget D L M x y := by
  have hsm (ξ : PlaneCoord → T.E) :
      density D (a • ξ) = fun z => a^2 * density D ξ z :=
    funext fun z => sq_smul D z (ξ z) a
  have he (v : D.W) : energy D (a • v) = a^2 * energy D v := by
    obtain ⟨ξ,hξ⟩ := D.src.isRealization.exists_rep v
    have ha := D.src.isRealization.rel_smul a _ _ hξ
    rw [show energy D (a • v) = ∫ z in fundStrip, density D (a • ξ) z from
        l2InnerVal_eq _ _ _ _ _ ha ha,
      show energy D v = ∫ z in fundStrip, density D ξ z from l2InnerVal_eq _ _ _ _ _ hξ hξ,
      hsm,integral_mul_left]
  have ht (v : D.W) : tail D (L-2) (a • v) = a^2 * tail D (L-2) v := by
    obtain ⟨ξ,hξ⟩ := D.src.isRealization.exists_rep v
    have ha := D.src.isRealization.rel_smul a _ _ hξ
    rw [tail_eq D _ ha,tail_eq D _ hξ,hsm,←integral_mul_left]
    refine setIntegral_congr_fun measurableSet_fundStrip fun z _ => ?_
    by_cases h : z ∈ far (L-2) <;> simp [h]
  unfold budget
  rw [← smul_sub,he,he,ht,ht]
  ring

variable {F : FloerDataFamily m n t.W t.Y t.entry t.exit t.entry' t.exit' (fun s => (t.path s).1)}
  (U : UniformCompactStab t F) (γ : unitInterval → unitInterval) (d : ℝ)

open ImplicitAtlas.Full.EL.FloerGluingAssoc

variable {U γ d} (V : LocalFrame U γ d)

open scoped ContDiff
variable {r : FloerEnd T} {m' n' : FloerModelledDatum T q r k δ}
  {t' : FloerTransport m' n'}
  {F' : FloerDataFamily m' n' t'.W t'.Y t'.entry t'.exit t'.entry' t'.exit' (fun s => (t'.path s).1)}
  {U' : UniformCompactStab t' F'} (Z : LocalFrame U' γ d)

open Local

theorem lower_smul (M c L a : ℝ) (x y : (Aux U.n × V.D.W) × (Aux U'.n × Z.D.W)) :
    lowerBound V Z M c L (a • x) (a • y) = a^2 * lowerBound V Z M c L x y := by
  have hj (x : (Aux U.n × V.D.W) × (Aux U'.n × Z.D.W)) :
      joined V Z (a • x) = a • joined V Z x :=
    map_smul (auxJoinEquiv U.n U'.n) a (x.1.1,x.2.1)
  unfold lowerBound
  rw [hj,hj]
  simp only [Prod.smul_fst,Prod.smul_snd,budget_smul, _root_.map_smul,LinearMap.smul_apply,
    smul_eq_mul]
  ring

theorem relative_gap (s₀ : unitInterval) (hs₀ : γ s₀ = γ 0)
    (hle : d ≤ F.minWeight) (hle' : d ≤ F'.minWeight)
    (M : ℝ) (hM : 1 ≤ M) (hv : Continuous (energy V.D)) (hz : Continuous (energy Z.D)) :
    ∃ ε : ℝ, 0 < ε ∧ ∃ N : ℝ, ∀ᶠ s in 𝓝 s₀,
      ∀ c L : ℝ, 2 ≤ c → N ≤ L-c →
      ∀ x z, V.diag s x = 0 → Z.diag s z = 0 → (x,z) ≠ 0 →
      ∀ y, ‖y - (x,z)‖ ≤ ε * ‖(x,z)‖ → 0 < lowerBound V Z M c L (x,z) y := by
  obtain ⟨ε,hε,N,h⟩ := lower_gap V Z s₀ hs₀ hle hle' M hM hv hz
  refine ⟨ε,hε,N,?_⟩
  filter_upwards [h] with s hs
  intro c L hc hL x z hx hz' hne y hy
  let a := ‖(x,z)‖⁻¹
  have hn := norm_pos_iff.mpr hne
  have ha : 0 < a := inv_pos.mpr hn
  have hnorm : ‖a • (x,z)‖ = 1 := by
    rw [norm_smul,Real.norm_of_nonneg ha.le]
    exact inv_mul_cancel₀ hn.ne'
  have hdiff : ‖a • y - a • (x,z)‖ ≤ ε := by
    rw [← smul_sub,norm_smul,Real.norm_of_nonneg ha.le]
    exact (mul_le_mul_of_nonneg_left hy ha.le).trans_eq (by
      rw [mul_left_comm,show a * ‖(x,z)‖ = 1 from inv_mul_cancel₀ hn.ne',mul_one])
  have hp := hs c L hc hL (a • x) (a • z) (by rw [_root_.map_smul,hx,smul_zero])
    (by rw [_root_.map_smul,hz',smul_zero]) hnorm (a • y) hdiff
  change 0 < lowerBound V Z M c L (a • (x,z)) (a • y) at hp
  rw [lower_smul] at hp
  exact pos_of_mul_pos_right hp (sq_nonneg a)

end ImplicitAtlas.Impl.Full.XP.Completion.FredholmAnalysis.HoferGluing.Naturality.PathDeform.Family.Kers
end
