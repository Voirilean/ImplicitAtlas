import ImplicitAtlas.Impl.Full.XP.Completion.FredholmAnalysis.HoferGluing.Naturality.PathDeform.Family.Kers.Gain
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

variable {p' q' : FloerEnd T} {δ' : ℝ}
    (D : FloerModelledDatum T p q k δ)

def budget (L M : ℝ) (x z : D.W) :=
  energy D x - tail D (L-2) x -
  4*M^2 * (energy D (x-z) + (tail D (L-2) x + tail D (L-2) z))

theorem budget_limit (h : Continuous (energy D)) (M : ℝ)
    {u : D.W} {x z : ℕ → D.W} {L : ℕ → ℝ}
    (hx : Tendsto x atTop (𝓝 u)) (hz : Tendsto z atTop (𝓝 u)) (hL : Tendsto L atTop atTop) :
    Tendsto (fun n => budget D (L n) M (x n) (z n)) atTop (𝓝 (energy D u)) := by
  have ht : Tendsto (fun n => L n - 2) atTop atTop := by
    refine tendsto_atTop.2 fun b => ?_
    filter_upwards [hL.eventually (eventually_ge_atTop (b+2))] with n hn
    linarith
  have htx := tail_varying D h hx ht
  have htz := tail_varying D h hz ht
  have hlim := (((h.tendsto _).comp hx).sub htx).sub
    ((((h.tendsto _).comp (hx.sub hz)).add (htx.add htz)).const_mul (4*M^2))
  rw [sub_self,(energy_zero_iff D 0).mpr rfl,zero_add,zero_add,mul_zero,sub_zero,sub_zero] at hlim
  exact hlim

theorem gain_integral (b : Bool) (L M : ℝ)
    {u v : D.W} {ξ ζ : PlaneCoord → T.E} (hu : D.src.rel u ξ) (hv : D.src.rel v ζ) :
    Integrable (fun y => gain D L M ξ ζ (y - axial b L)) (volume.restrict fundStrip) ∧
    (∫ y in fundStrip, gain D L M ξ ζ (y - axial b L)) = budget D L M u v := by
  have hi {x : D.W} {α : PlaneCoord → T.E} (h : D.src.rel x α) :
      Integrable (density D α) (volume.restrict fundStrip) := floerMetric_integrableOn _ _ _ _ _ h h
  have ht := (hi hu).indicator (far_meas (L-2))
  have ht' := (hi hv).indicator (far_meas (L-2))
  have hd := rel_diff D hu hv
  have h1 : IntegrableOn (gain D L M ξ ζ) fundStrip volume :=
    ((hi hu).sub ht).sub (((hi hd).add (ht.add ht')).const_mul _)
  have he : (∫ y in fundStrip, gain D L M ξ ζ y) = budget D L M u v := by
    unfold budget gain energy
    rw [tail_eq D _ hu,tail_eq D _ hv,l2InnerVal_eq _ _ _ _ _ hu hu,l2InnerVal_eq _ _ _ _ _ hd hd]
    have hsub := integral_sub ((hi hu).sub ht) (((hi hd).add (ht.add ht')).const_mul (4*M^2))
    have hadd := integral_add (hi hd) (ht.add ht')
    simp only [Pi.sub_apply,Pi.add_apply] at hsub hadd
    rw [hsub,integral_sub (hi hu) ht,integral_mul_left,hadd,integral_add ht ht']
    rfl
  have hstrip : (fun y : PlaneCoord => y + -axial b L) ⁻¹' fundStrip = fundStrip := by
    ext y
    simp [fundStrip,axial_zero]
  have hmp := measurePreserving_add_right (volume : Measure PlaneCoord) (-axial b L)
  have hmb := (MeasurableEquiv.addRight (-axial b L)).measurableEmbedding
  have hii := (hmp.integrableOn_comp_preimage hmb (s := fundStrip)).mpr h1
  have heq := hmp.setIntegral_preimage_emb hmb (gain D L M ξ ζ) fundStrip
  rw [hstrip] at hii heq
  simp only [sub_eq_add_neg]
  exact ⟨hii,heq.trans he⟩

end ImplicitAtlas.Impl.Full.XP.Completion.FredholmAnalysis.HoferGluing.Naturality.PathDeform.Family.Kers
end
