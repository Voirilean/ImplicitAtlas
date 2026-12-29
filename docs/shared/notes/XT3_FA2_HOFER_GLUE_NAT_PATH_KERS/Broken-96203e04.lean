import ImplicitAtlas.Impl.Full.XP.Completion.FredholmAnalysis.HoferGluing.Naturality.PathDeform.Family.Kers.Actual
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
variable {F : FloerDataFamily m n t.W t.Y t.entry t.exit t.entry' t.exit' (fun s => (t.path s).1)}
  (U : UniformCompactStab t F) (γ : unitInterval → unitInterval) (d : ℝ)

open ImplicitAtlas.Full.EL.FloerGluingAssoc

variable {U γ d} (V : LocalFrame U γ d)

open scoped ContDiff
open scoped ENNReal
private theorem floerTailBound_mono_weight {n k : ℕ} {δ₁ δ₂ N : ℝ} {f : PlaneCoord → Fin n → ℝ}
    {bound : ℝ≥0∞} (hδ : δ₁ ≤ δ₂) (hN : 0 ≤ N)
    (h : FloerTailBound k δ₂ N f bound) : FloerTailBound k δ₁ N f bound := by
  obtain ⟨G, hG, hlt⟩ := h
  refine ⟨G, hG, lt_of_le_of_lt ?_ hlt⟩
  refine Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun ab _ => ?_
  refine setLIntegral_mono' (by
    exact ((isClosed_le continuous_const (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).continuous).measurableSet).inter
      ((measurableSet_lt (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).continuous.measurable measurable_const).inter
        (isClosed_le continuous_const (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).continuous).measurableSet))
    fun y hy => ?_
  refine ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left ?_ (sq_nonneg _))
  exact Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right (by linarith) (hN.trans hy.2.2))

private theorem change_source {R R' : ℕ} (S : FloerStage T p q k δ R)
    (S' : FloerStage T p q k d R') (hm : S.map = S'.map) (hle : d ≤ δ)
    (c : FloerNormChoice S.includeData.1.raw) (ξ : PlaneCoord → T.E)
    (h : ξ ∈ c.sourceCarrier) :
    ∃ c' : FloerNormChoice S'.includeData.1.raw, ξ ∈ c'.sourceCarrier := by
  cases S
  cases S'
  dsimp only at hm
  subst hm
  refine ⟨{
      cut := c.cut, zero_le_cut := c.zero_le_cut, tube := c.tube,
      inTube := c.inTube, m := c.m,
      patch := fun i => ⟨(c.patch i).base,(c.patch i).dim,(c.patch i).frame,
        (c.patch i).region,(c.patch i).isOpen_region,(c.patch i).isCompact_closure,(c.patch i).inPatch⟩,
      covers := c.covers },h.1,fun P => h.2.1 ⟨P.base,P.dim,P.frame,P.region,P.isOpen_region,
    P.isCompact_closure,P.inPatch⟩,fun b => ?_⟩
  exact (isFloerTail_iff_bound _ _ _ _).mpr
    (floerTailBound_mono_weight hle c.zero_le_cut ((isFloerTail_iff_bound _ _ _ _).mp (h.2.2 b)))

theorem source_transfer (D : FloerModelledDatum T p q k δ) (G : FloerModelledDatum T p q k d)
    (hm : D.stage.map = G.stage.map) (hle : d ≤ δ)
    (u : D.W) (ξ : PlaneCoord → T.E) (hξ : D.src.rel u ξ) :
    ∃ w : G.W, G.src.rel w ξ := by
  obtain ⟨c,hc⟩ := change_source D.stage G.stage hm hle D.src.choice ξ
    (D.src.isRealization.rep_mem _ _ hξ)
  obtain ⟨Z,_,_,_,r,hr⟩ := FloerModels.proved.1 G.stage.includeData.1 c
  obtain ⟨e,he,_⟩ := FloerModels.proved.2.2.1 G.stage.includeData.1 Z G.W r G.src
  obtain ⟨z,hz⟩ := r.isRealization.surj ξ (by rwa [hr])
  exact ⟨e z,he z ξ hz⟩

private theorem transfer_equation {R R' : ℕ} (S : FloerStage T p q k δ R)
    (S' : FloerStage T p q k d R') (hp : S.path = S'.path) (hm : S.map = S'.map)
    (C : FloerConnectionData S'.includeData.1.raw) :
    ∃ C' : FloerConnectionData S.includeData.1.raw, ∀ ξ η,
      FloerWeakEquation C' .trajectory ξ η → FloerWeakEquation C .trajectory ξ η := by
  cases S
  cases S'
  dsimp only at hp hm
  subst hp
  subst hm
  exact ⟨⟨C.lc,C.smooth,C.changes,C.symmetric,C.metric⟩,fun _ _ h P =>
    h ⟨P.base,P.dim,P.frame,P.region,P.isOpen_region,P.isCompact_closure,P.inPatch⟩⟩

/-- Every original broken kernel vector admits a representative in the local
frame, with no assumption that transports commute with the gluing shifts. -/
theorem broken_kernel (s : unitInterval) (hle : d ≤ F.weight (γ s))
    (hm : (F.stage (γ s)).map = V.D.stage.map)
    (x : stabilizedKernel (t.path (γ s)).1 U.L.toLinearMap)
    (ξ : PlaneCoord → T.E) (hξ : (F.src (γ s)).rel (F.Φ (γ s) x.1.2) ξ) :
    ∃ u : V.D.W, V.D.src.rel u ξ ∧ V.diag s (x.1.1,u) = 0 := by
  obtain ⟨u,hu⟩ := source_transfer (datum t F (γ s)) V.D hm hle _ ξ hξ
  refine ⟨u,hu,?_⟩
  have hx : U.L x.1.1 + (t.path (γ s)).1 x.1.2 = 0 := x.2
  apply_fun F.Ψ (γ s) at hx
  have hOp := congrArg (fun f : t.W →L[ℝ] t.Y => f x.1.2) (F.path_eq (γ s))
  dsimp only at hOp
  rw [hOp,conjugated_apply,ContinuousLinearEquiv.symm_symm,map_add,
    ContinuousLinearEquiv.apply_symm_apply,map_zero] at hx
  obtain ⟨β,hβ,hβ',_⟩ := V.stab s x.1.1
  obtain ⟨α,hα⟩ := V.D.tgt.isRealization.exists_rep (V.A s u)
  obtain ⟨C,hC⟩ := V.op s
  obtain ⟨C',hC'⟩ := transfer_equation (F.stage (γ s)) (V.X s) (V.path s).symm (V.map s).symm C
  have hneg := (F.tgt (γ s)).isRealization.rel_smul (-1:ℝ) _ _ hβ'
  rw [neg_one_smul,neg_one_smul,← eq_neg_of_add_eq_zero_right hx] at hneg
  have he := floerWeakEquation_unique_ae C ((V.D.src.choice.tube true).frame (0 : FloerTime)).symm
    (hC _ _ _ hu hα).2 (hC' _ _ ((F.models (γ s)).weak C' hξ hneg))
  have hae : AEEqOnPlane α (-β) := by
    filter_upwards [he] with y hy
    ext v
    have hh := congrArg (fun f : PlaneCoord →L[ℝ] T.E => f v) hy
    apply (V.σ s y).injective
    simpa only [push, Pi.neg_apply, ContinuousLinearMap.neg_apply, ContinuousLinearMap.comp_apply,
      ContinuousLinearEquiv.coe_coe, map_neg] using hh
  change V.B s x.1.1 + V.A s u = 0
  have hneg' := V.D.tgt.isRealization.rel_smul (-1:ℝ) _ _ hβ
  rw [neg_one_smul,neg_one_smul] at hneg'
  rw [V.D.tgt.rel_injective (targetModel_rel_of_ae _ hα hae) hneg',add_neg_cancel]

end ImplicitAtlas.Impl.Full.XP.Completion.FredholmAnalysis.HoferGluing.Naturality.PathDeform.Family.Kers
end
