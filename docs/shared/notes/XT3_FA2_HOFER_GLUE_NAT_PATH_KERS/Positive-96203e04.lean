import ImplicitAtlas.Impl.Full.XP.Completion.FredholmAnalysis.HoferGluing.Naturality.PathDeform.Family.Kers.Compare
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

private def kers_t2 (α : Type*) [MetricSpace α] : T2Space α := inferInstance

def joined (x : (Aux U.n × V.D.W) × (Aux U'.n × Z.D.W)) :=
  auxJoinEquiv U.n U'.n (x.1.1,x.2.1)

def lowerBound (M : ℝ) (_c L : ℝ)
    (x y : (Aux U.n × V.D.W) × (Aux U'.n × Z.D.W)) : ℝ :=
  2*M*(ImplicitAtlas.Full.EL.stdAuxInnerProduct (U.n + U'.n)).inner (joined V Z x) (joined V Z y) +
    (budget V.D L M x.1.2 y.1.2 + budget Z.D L M x.2.2 y.2.2)

theorem lower_gap (s₀ : unitInterval) (hs₀ : γ s₀ = γ 0)
    (hle : d ≤ F.minWeight) (hle' : d ≤ F'.minWeight)
    (M : ℝ) (hM : 1 ≤ M) (hv : Continuous (energy V.D)) (hz : Continuous (energy Z.D)) :
    ∃ ε : ℝ, 0 < ε ∧ ∃ N : ℝ, ∀ᶠ s in 𝓝 s₀,
      ∀ c L : ℝ, 2 ≤ c → N ≤ L-c →
      ∀ x z, V.diag s x = 0 → Z.diag s z = 0 → ‖(x,z)‖ = 1 →
      ∀ y, ‖y - (x,z)‖ ≤ ε → 0 < lowerBound V Z M c L (x,z) y := by
  apply pair_gap V Z s₀ hs₀ hle hle'
  intro u w _ _ hn x y c L hx hy hc hL
  have hl : Tendsto L atTop atTop := tendsto_atTop_mono
    (fun n => sub_le_self (L n) (show 0 ≤ c n by linarith [hc n])) hL
  have h1 := budget_limit V.D hv M hx.fst_nhds.snd_nhds hy.fst_nhds.snd_nhds hl
  have h2 := budget_limit Z.D hz M hx.snd_nhds.snd_nhds hy.snd_nhds.snd_nhds hl
  let I₀ := ImplicitAtlas.Full.EL.stdAuxInnerProduct (U.n + U'.n)
  haveI : T2Space (Aux (U.n + U'.n)) := kers_t2 _
  haveI : T2Space (Aux U.n × Aux U'.n) := kers_t2 _
  let BI : Aux (U.n + U'.n) →L[ℝ] Aux (U.n + U'.n) →L[ℝ] ℝ :=
    LinearMap.toContinuousLinearMap
      { toFun := fun a => LinearMap.toContinuousLinearMap (I₀.inner a)
        map_add' := fun a b => by ext c; simp [map_add]
        map_smul' := fun r a => by ext c; simp [_root_.map_smul] }
  let eJ : (Aux U.n × Aux U'.n) →L[ℝ] Aux (U.n + U'.n) :=
    LinearMap.toContinuousLinearMap (auxJoinEquiv U.n U'.n).toLinearMap

  have hj : Continuous (joined V Z) :=
    eJ.continuous.comp ((continuous_fst.comp continuous_fst).prod_mk
      (continuous_fst.comp continuous_snd))
  have hcBI : Continuous (fun v : Aux (U.n+U'.n) × Aux (U.n+U'.n) => BI v.1 v.2) :=
    (BI.continuous.comp continuous_fst).clm_apply continuous_snd
  have hji := (hcBI.tendsto _).comp (((hj.tendsto _).comp hx).prod_mk_nhds ((hj.tendsto _).comp hy))
  have ht := (hji.const_mul (2*M)).add (h1.add h2)
  apply ht.eventually
  apply lt_mem_nhds
  change 0 < 2*M*I₀.inner (joined V Z (u,w)) (joined V Z (u,w)) +
    (energy V.D u.2 + energy Z.D w.2)
  by_contra! h
  have hm : 0 < 2*M := by linarith
  have hu := energy_nonneg V.D u.2
  have hw := energy_nonneg Z.D w.2
  have hi := I₀.nonneg (joined V Z (u,w))
  have hh := mul_nonneg hm.le hi
  have hua := (energy_zero_iff V.D u.2).mp (by linarith)
  have hwa := (energy_zero_iff Z.D w.2).mp (by linarith)
  have hj0 := (I₀.pos (joined V Z (u,w))).mp (by nlinarith)
  have ha : (u.1,w.1) = (0,0) :=
    (auxJoinEquiv U.n U'.n).injective (hj0.trans (map_zero _).symm)
  have he : (u,w) = 0 :=
    Prod.ext (Prod.ext (Prod.mk.inj ha).1 hua) (Prod.ext (Prod.mk.inj ha).2 hwa)
  rw [he,norm_zero] at hn
  exact zero_ne_one hn

end ImplicitAtlas.Impl.Full.XP.Completion.FredholmAnalysis.HoferGluing.Naturality.PathDeform.Family.Kers
end
