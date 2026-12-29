import ImplicitAtlas.Impl.Full.XP.Completion.FredholmAnalysis.HoferGluing.Naturality.PathDeform.Family.L3.Shift
noncomputable section
set_option maxHeartbeats 1000000
set_option synthInstance.maxHeartbeats 100000
namespace ImplicitAtlas.Impl.Full.XP.Completion.FredholmAnalysis.HoferGluing.Naturality.PathDeform.Family.L3

open Set Filter Topology MeasureTheory
open ImplicitAtlas.Full.EL ImplicitAtlas.Full.EL.FamilyDet ImplicitAtlas.Full.AN
open ImplicitAtlas.Impl.Full.XP.Completion.FredholmAnalysis
open ImplicitAtlas.Impl.Full.XP.Completion.FredholmAnalysis.FloerModels
open ImplicitAtlas.Impl.Full.XP.Completion.FredholmAnalysis.HoferLocal.PathIndependence.UnitaryLoop.UnitaryReplacement.SameStage
open ImplicitAtlas.Impl.Full.XP.TerminalAnalysis.RecoveredFredholm.FloerConnectionSection.Model
open ImplicitAtlas.Impl.Full.XP.Completion.FredholmAnalysis.HoferLocal.Coherence
open scoped Manifold

variable {T : FloerTarget} {p q p' q' : FloerEnd T} {k : ℕ} {δ δ' : ℝ}
  (m : FloerModelledDatum T p q k δ) (n : FloerModelledDatum T p' q' k δ')

open scoped ContDiff ENNReal
open ImplicitAtlas.Full.EL.Impl.SobolevChartCalculus (matrixMultiplier)
open ImplicitAtlas.Impl.Full.XP.Completion.FredholmAnalysis.FloerLinearization.Index
open ImplicitAtlas.Impl.Full.XP.TerminalAnalysis.RecoveredFredholm.FloerEndMap
open ImplicitAtlas.Impl.Full.XP.TerminalAnalysis.RecoveredFredholm.FloerEndMap.Tube

private lemma isFloerTail_of_eq_zero_on {n m : ℕ} {δ R : ℝ} {q : PlaneCoord → Fin n → ℝ}
    (hq : ∀ y ∈ endStrip R, q y = 0) : IsFloerTail m δ R q := by
  refine ⟨fun _ _ _ => 0, fun i ab _ => ⟨?_, fun _ => rfl, aestronglyMeasurable_const⟩, ?_⟩
  · refine HoferGluing.Associativity.TripleGeom.chartWeakDerivWord_ae_zero (endStrip R) (chartDirectionWord ab) ?_
    filter_upwards [ae_restrict_mem (Seminorm.isOpen_endStrip' R).measurableSet] with y hy
    simp [hq y hy]
  · simp only [floerTailJetPow, zero_pow two_ne_zero, zero_mul, ENNReal.ofReal_zero,
      lintegral_zero, Finset.sum_const_zero, ENNReal.zero_lt_top]

theorem mul_mem {x : FloerOperatorDatum} {Y : Type} [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    (M : FloerTargetModel x Y) (f : PlaneCoord → ℝ) (hf : ContDiff ℝ ∞ f)
    (hp : ∀ y, f (y + planeDir 0) = f y)
    (η : FloerForms x.raw) (hη : η ∈ M.choice.targetCarrier)
    (R : ℝ) (hs : ∀ y : PlaneCoord, R ≤ |y 1| → η y = 0) :
    (fun y => f y • η y) ∈ M.choice.targetCarrier := by
  obtain ⟨c,hc⟩ := exists_largeCut_choice M.choice R
  obtain ⟨Y',_,_,_,M',hM⟩ := FloerModels.proved.2.1 x c
  obtain ⟨e,he,_⟩ := FloerModels.proved.2.2.2 x Y' Y M' M
  suffices hc' : (fun y => f y • η y) ∈ c.targetCarrier by
    rw [← hM] at hc'
    obtain ⟨w,hw⟩ := M'.isRealization.surj _ hc'
    exact M.isRealization.rep_mem _ _ (he w _ hw)
  have two_exp' : IsSobolevExponent (2 : ℝ≥0∞) := ⟨by norm_num, by norm_num⟩
  have hm := mem_targetCarrier_iff.mp hη
  refine mem_targetCarrier_iff.mpr ⟨?_, ?_, fun d => ⟨?_, ?_, ?_⟩⟩
  · filter_upwards [hm.1] with y hy
    simp only [hp, hy]
  · filter_upwards [hm.2.1] with y hy v
    simp only [ContinuousLinearMap.smul_apply, hy v, _root_.map_smul, smul_neg]
  · filter_upwards [hm.1] with y hy
    show (f (y + planeDir 0) • η (y + planeDir 0)) (planeDir d) = _
    rw [hp, hy]
    rfl
  · -- Local `W^{k-1,2}` on every patch `P` via `matrixMultiplier`
    intro P
    have hP := (hm.2.2 d).2.1 P
    obtain ⟨C, -, hmult⟩ := matrixMultiplier (Fin P.dim) Set.univ isOpen_univ
      (fun y => f y • (1 : Matrix (Fin P.dim) (Fin P.dim) ℝ))
      (fun r => contDiffOn_pi.mpr fun i => contDiffOn_pi.mpr fun j => by
        by_cases hij : i = j
        · subst hij
          simpa using ((hf).of_le (by exact_mod_cast le_top)).contDiffOn
        · simp [hij, contDiffOn_const])
      (x.raw.k - 1) 2 two_exp' P.region P.isOpen_region ⟨P.isCompact_closure, subset_univ _⟩
    have hres := (hmult (P.expr (component x d η)) hP).1
    have heq : (fun y => (f y • (1 : Matrix (Fin P.dim) (Fin P.dim) ℝ)).mulVec
        (P.expr (component x d η) y)) =
        P.expr (component x d (fun y => f y • η y)) := by
      funext y; funext i
      simp only [Matrix.mulVec, dotProduct, Matrix.smul_apply, Matrix.one_apply, smul_eq_mul,
        mul_ite, mul_one, mul_zero, ite_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte]
      unfold FloerPatch.expr
      dsimp only [component, LinearMap.coe_mk, AddHom.coe_mk]
      simp only [ContinuousLinearMap.smul_apply, _root_.map_smul, Pi.smul_apply, smul_eq_mul]
    rwa [heq] at hres
  · intro b
    refine isFloerTail_of_eq_zero_on fun y hy => ?_
    have h1 : R ≤ y 1 := (le_max_right _ _).trans (hc.trans (le_of_lt hy))
    have h2 : R ≤ |reflectAt b y 1| := by
      cases b with
      | true => exact h1.trans (le_abs_self _)
      | false =>
        have e1 : reflectAt false y 1 = -(y 1) := by simp [reflectAt, planeDir]; ring
        rw [e1, abs_neg]
        exact h1.trans (le_abs_self _)
    simp only [FloerCylinderInput.tubeExpr, component, LinearMap.coe_mk, AddHom.coe_mk,
      hs _ h2, smul_zero, ContinuousLinearMap.zero_apply, map_zero]

theorem band_multiplier (R : ℝ) (f : PlaneCoord → ℝ) (hf : ContDiff ℝ ∞ f)
    (hp : ∀ y, f (y + planeDir 0) = f y) :
    ∃ A : band m.tgt R →L[ℝ] band m.tgt R, ∀ (x : band m.tgt R)
      (η : PlaneCoord → (PlaneCoord →L[ℝ] T.E)), m.tgt.rel x η →
      m.tgt.rel (A x) (fun y => f y • η y) := by
  obtain ⟨A,hA⟩ := band_transform m m R 0 f
    (fun η hη hs => by simpa only [add_zero] using mul_mem m.tgt f hf hp η hη R hs)
  have hband (w : band m.tgt R) : A w ∈ band m.tgt R := by
    obtain ⟨η,hη,hs⟩ := w.property
    refine ⟨_, hA w η hη, fun y hy => ?_⟩
    rw [add_zero, hs y hy, smul_zero]
  refine ⟨A.codRestrict _ hband, fun w η hη => ?_⟩
  simpa only [add_zero] using hA w η hη

end ImplicitAtlas.Impl.Full.XP.Completion.FredholmAnalysis.HoferGluing.Naturality.PathDeform.Family.L3
end
