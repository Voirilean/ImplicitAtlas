import ImplicitAtlas.Impl.Full.XP.Completion.FredholmAnalysis.HoferGluing.Naturality.PathDeform.Family.L3.Agreement
import ImplicitAtlas.Impl.Full.XP.Completion.FredholmAnalysis.HoferLocal.PathIndependence.UnitaryLoop.UnitaryReplacement.Homotopy.LocalTransport

/-! # Weak shift identities and cancellation of the two errors -/

noncomputable section
set_option maxHeartbeats 2400000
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

open ImplicitAtlas.Impl.Full.XP.TerminalAnalysis.RecoveredFredholm.FloerEndMap

attribute [local instance] FloerDataFamily.normedWs FloerDataFamily.spaceWs
  FloerDataFamily.normedYs FloerDataFamily.spaceYs
variable {T : FloerTarget} {p q : FloerEnd T} {k : ℕ} {δ : ℝ}
  {m n : FloerModelledDatum T p q k δ} {t : FloerTransport m n}

open ImplicitAtlas.Impl.Full.XP.Completion.FredholmAnalysis.HoferGluing
open ImplicitAtlas.Impl.Full.XP.Completion.FredholmAnalysis.HoferGluing.Associativity.TripleLinear
open ImplicitAtlas.Impl.Full.XP.TerminalAnalysis.RecoveredFredholm.DeterminantFamily.Correction
open ImplicitAtlas.Impl.Full.XP.Completion.FredholmAnalysis.FloerLinearization.Index

variable {F : FloerDataFamily m n t.W t.Y t.entry t.exit t.entry' t.exit' (fun s => (t.path s).1)}
  (U : UniformCompactStab t F) (γ : unitInterval → unitInterval) (d : ℝ)

open ImplicitAtlas.Full.EL.FloerGluingAssoc

variable {U γ d} (V : LocalFrame U γ d)

open scoped ContDiff

theorem orient_not (b : Bool) (t : ℝ) : orient (!b) t = -orient b t := by
  cases b <;> simp [orient]

theorem orient_sub (b : Bool) (t L : ℝ) :
    orient b (t - orient b L) = orient b t - L := by
  cases b <;> simp [orient]
  ring

theorem orient_neck (b : Bool) (t c : ℝ)
    (ht : -c-1 ≤ orient b t ∧ orient b t ≤ -c) (hc : 2 ≤ c) : |t| < c+2 := by
  rcases ht with ⟨hl,hr⟩
  cases b <;> simp only [orient,Bool.false_eq_true,↓reduceIte] at hl hr <;>
    rw [abs_lt] <;> constructor <;> linarith

def bump (b : Bool) (L c t : ℝ) := deriv (stepUp (L-c-1)) (orient b t + L)

theorem bump_ne {b : Bool} {L c t : ℝ} (h : bump b L c t ≠ 0) :
    -c-1 ≤ orient b t ∧ orient b t ≤ -c := by
  by_contra hn
  apply h
  apply deriv_stepUp_zero_outside
  by_contra h'
  push_neg at h'
  exact hn ⟨by linarith,by linarith⟩

theorem deriv_sign (b : Bool) (L c t : ℝ) (hL : c+4 ≤ L) (hc : 2 ≤ c)
    (h : bump b L c t ≠ 0) :
    deriv (collar b c) t / 2 = -(bump b L c t * (deriv absSmooth (t - orient b L) / 2)) := by
  obtain ⟨h₁,h₂⟩ := bump_ne h
  rw [collar_deriv b L]
  change orient b (bump b L c t) / 2 = _
  cases b
  · change -t ≤ -c at h₂
    have e : absSmooth =ᶠ[𝓝 (t - -L)] id := by
      filter_upwards [isOpen_Ioi.mem_nhds (by linarith : 2 < t - -L)] with u hu
      exact absSmooth_of_two_le (le_of_lt hu)
    change -(bump false L c t) / 2 =
      -(bump false L c t * (deriv absSmooth (t - -L) / 2))
    rw [e.deriv_eq,deriv_id]; ring
  · change t ≤ -c at h₂
    have e : absSmooth =ᶠ[𝓝 (t - L)] fun u => -u := by
      filter_upwards [isOpen_Iio.mem_nhds (by linarith : t - L < -2)] with u hu
      exact absSmooth_of_le_neg_two (le_of_lt hu)
    change bump true L c t / 2 =
      -(bump true L c t * (deriv absSmooth (t - L) / 2))
    rw [e.deriv_eq,(hasDerivAt_id' (t-L)).neg.deriv]; ring

def wide (b : Bool) (L : ℝ) (σ : PlaneCoord → (T.E ≃L[ℝ] T.E)) (η : Form T) : Form T :=
  fun y => push σ η (y - axial b L)

def incoming (b : Bool) (c L : ℝ) (η : Form T) : Form T :=
  fun y => deriv (stepUp (L-c-1)) (orient (!b) (y 1)) • η (y - axial (!b) (2*L))

theorem wide_incoming (b : Bool) (c L : ℝ) (hc : 2 ≤ c)
    (σ τ : PlaneCoord → (T.E ≃L[ℝ] T.E)) (h : Overlap σ τ c L b)
    (η : Form T) (y : PlaneCoord) :
    wide (!b) L τ (incoming (!b) c L η) y =
      bump b L c (y 1) • wide b L σ η y := by
  have ho : orient b ((y - axial (!b) L) 1) = orient b (y 1) + L := by
    change orient b (y 1 - orient (!b) L) = _
    cases b <;> simp [orient]
    ring
  have hv : y - axial (!b) L - axial b (2 * L) = y - axial b L := by
    ext i; fin_cases i
    · change y 0 - 0 - 0 = y 0 - 0; ring
    · change y 1 - orient (!b) L - orient b (2*L) = y 1 - orient b L
      cases b <;> simp [orient] <;> ring
  unfold wide incoming push
  simp only [Bool.not_not, ho, hv]
  by_cases h0 : bump b L c (y 1) = 0
  · unfold bump at h0
    simp only [bump,h0,zero_smul,ContinuousLinearMap.comp_zero]
  · rw [h y (orient_neck b _ _ (bump_ne h0) hc)]
    ext w
    simp only [bump,ContinuousLinearMap.comp_apply,ContinuousLinearMap.smul_apply,_root_.map_smul]

theorem incoming_keep (b : Bool) (c L : ℝ) (hc : 2 ≤ c)
    (τ : PlaneCoord → (T.E ≃L[ℝ] T.E)) (η : Form T) (y : PlaneCoord) :
    collar b c (y 1) • wide b L τ (incoming b c L η) y = wide b L τ (incoming b c L η) y := by
  by_cases h : -c ≤ orient b (y 1)
  · rw [show collar b c (y 1) = 1 from stepUp_one_of_le (by linarith), one_smul]
  · have he : deriv (stepUp (L-c-1)) (orient (!b) ((y - axial b L) 1)) = 0 := by
      apply deriv_stepUp_zero_outside
      rw [orient_not]
      right
      change _ < -orient b (y 1 - orient b L)
      rw [orient_sub]
      linarith
    simp only [wide,push,incoming,he,zero_smul,ContinuousLinearMap.comp_zero,smul_zero]

variable {p' q' : FloerEnd T}

theorem comm_shift (s : unitInterval) (G : FloerModelledDatum T p' q' k d)
    (b : Bool) (c L : ℝ) (hc : 2 ≤ c) (hL : c+4 ≤ L)
    (hmap : ShiftMap (V.X s).map G.stage.map b c L)
    (hpath : ShiftPath (V.X s).path G.stage.path b c L)
    (ξ : PlaneCoord → T.E) (y : PlaneCoord) :
    commForm G.stage.includeData.1.raw (collar b c) (fun z => ξ (z-axial b L)) y =
      -(bump b L c (y 1) • commForm (V.X s).includeData.1.raw absSmooth ξ (y-axial b L)) := by
  by_cases h0 : bump b L c (y 1) = 0
  · have hz : deriv (collar b c) (y 1) = 0 := by
      rw [collar_deriv b L]
      change orient b (bump b L c (y 1)) = 0
      cases b <;> simp [orient,h0]
    simp only [commForm,hz,h0,zero_div,zero_smul,neg_zero]
  have hy : y 1 ∈ zone b c := by
    change -c-2 < orient b (y 1)
    linarith [(bump_ne h0).1]
  have hJ : G.stage.includeData.1.raw.path.J (y 1) =
      (V.X s).includeData.1.raw.path.J ((y - axial b L) 1) := (hpath _ hy).2
  have hu : G.stage.includeData.1.raw.liftMap y =
      (V.X s).includeData.1.raw.liftMap (y - axial b L) := by
    change G.stage.map.u ((y 0 : FloerTime),y 1) =
      (V.X s).map.u (((y-axial b L) 0 : FloerTime),(y-axial b L) 1)
    rw [show (y-axial b L) 0 = y 0 from sub_zero _]
    exact hmap _ hy _
  have he : deriv (collar b c) (y 1) / 2 =
      -(bump b L c (y 1) * (deriv absSmooth ((y - axial b L) 1) / 2)) :=
    deriv_sign b L c _ hL hc h0
  let act (J : AlmostComplexStructure T.I T.M) (z : T.M) : T.E :=
    J.endo z (ξ (y - axial b L))
  have hact :
      (G.stage.includeData.1.raw.path.J (y 1)).endo (G.stage.includeData.1.raw.liftMap y)
        (ξ (y - axial b L)) =
      ((V.X s).includeData.1.raw.path.J ((y - axial b L) 1)).endo
        ((V.X s).includeData.1.raw.liftMap (y - axial b L)) (ξ (y - axial b L)) :=
    congrArg₂ act hJ hu
  simp only [commForm,he,neg_smul,smul_smul,hact]

end ImplicitAtlas.Impl.Full.XP.Completion.FredholmAnalysis.HoferGluing.Naturality.PathDeform.Family.L3
end

noncomputable section
set_option maxHeartbeats 2400000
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

open ImplicitAtlas.Impl.Full.XP.TerminalAnalysis.RecoveredFredholm.FloerEndMap

attribute [local instance] FloerDataFamily.normedWs FloerDataFamily.spaceWs
  FloerDataFamily.normedYs FloerDataFamily.spaceYs
variable {T : FloerTarget} {p q : FloerEnd T} {k : ℕ} {δ : ℝ}
  {m n : FloerModelledDatum T p q k δ} {t : FloerTransport m n}

open ImplicitAtlas.Impl.Full.XP.Completion.FredholmAnalysis.HoferGluing
open ImplicitAtlas.Impl.Full.XP.Completion.FredholmAnalysis.HoferGluing.Associativity.TripleLinear
open ImplicitAtlas.Impl.Full.XP.TerminalAnalysis.RecoveredFredholm.DeterminantFamily.Correction
open ImplicitAtlas.Impl.Full.XP.Completion.FredholmAnalysis.FloerLinearization.Index

variable {F : FloerDataFamily m n t.W t.Y t.entry t.exit t.entry' t.exit' (fun s => (t.path s).1)}
  (U : UniformCompactStab t F) (γ : unitInterval → unitInterval) (d : ℝ)

open ImplicitAtlas.Full.EL.FloerGluingAssoc

variable {U γ d} (V : LocalFrame U γ d)

open scoped ContDiff

theorem wide_ae (b : Bool) (L : ℝ) (σ : PlaneCoord → T.E ≃L[ℝ] T.E)
    {η θ : Form T} (h : AEEqOnPlane η θ) :
    AEEqOnPlane (wide b L σ η) (wide b L σ θ) := by
  filter_upwards [Seminorm.ae_shift (-axial b L) h] with y hy
  simp only [wide,push,sub_eq_add_neg,hy]

theorem wide_sub_add (b : Bool) (L : ℝ) (σ : PlaneCoord → T.E ≃L[ℝ] T.E)
    (η θ ζ : Form T) (y : PlaneCoord) :
    wide b L σ (η + θ - ζ) y =
      wide b L σ η y + wide b L σ θ y - wide b L σ ζ y := by
  ext a
  simp only [wide,push,Pi.sub_apply,Pi.add_apply,ContinuousLinearMap.comp_apply,
    ContinuousLinearMap.add_apply,ContinuousLinearMap.sub_apply,map_add,_root_.map_sub]

theorem wide_stab (s : unitInterval) (b : Bool) (L c : ℝ)
    (hc : 2 ≤ c) (hL : U.R_supp + 3 ≤ L) (β : Form T)
    (hβ : ∀ y : PlaneCoord, U.R_supp ≤ |y 1| → β y = 0) (y : PlaneCoord) :
    collar b c (y 1) • wide b L (V.σ s) β y =
      floerCut (orient b (y 1)) • wide b L (V.σ s) β y := by
  rcases le_or_gt 2 (orient b (y 1)) with h | h
  · rw [show collar b c (y 1) = 1 from stepUp_one_of_le (by linarith),
      show floerCut (orient b (y 1)) = 1 from Real.smoothTransition.one_of_one_le (by linarith)]
  · have hz : U.R_supp ≤ |(y - axial b L) 1| := by
      change U.R_supp ≤ |y 1 - orient b L|
      cases b
      · change -y 1 < 2 at h
        change U.R_supp ≤ |y 1 - -L|
        linarith [le_abs_self (y 1 - -L)]
      · change y 1 < 2 at h
        change U.R_supp ≤ |y 1 - L|
        linarith [neg_le_abs (y 1 - L)]
    simp only [wide,push,hβ _ hz,ContinuousLinearMap.comp_zero,smul_zero]

theorem wide_diag (s : unitInterval) (b : Bool) (c L : ℝ) (hc : 2 ≤ c)
    (hL : U.R_supp + 3 ≤ L)
    (x : Aux U.n × V.D.W) (v w : V.D.Y) (h : V.diag s x - v = w)
    (α β κ ζ η : Form T) (hα : V.D.tgt.rel (V.A s x.2) α)
    (hβ : V.D.tgt.rel (V.B s x.1) β)
    (hsβ : ∀ y : PlaneCoord, U.R_supp ≤ |y 1| → β y = 0)
    (hv : V.D.tgt.rel v (incoming b c L κ)) (hw : V.D.tgt.rel w ζ)
    (he : ∀ y, wide b L (V.σ s) ζ y = part b (y 1) • η y) :
    ∀ᵐ y ∂volume, floerCut (orient b (y 1)) • wide b L (V.σ s) β y +
        collar b c (y 1) • wide b L (V.σ s) α y -
        wide b L (V.σ s) (incoming b c L κ) y = part b (y 1) • η y := by
  have hv' : V.D.tgt.rel (V.diag s x - v) (β + α - incoming b c L κ) :=
    FloerOperatorBound.target_sub _ (V.D.tgt.isRealization.rel_add _ _ _ _ hβ hα) hv
  rw [h] at hv'
  filter_upwards [wide_ae b L (V.σ s) (targetModel_rel_ae_eq _ hv' hw)] with y hy
  have keep : collar b c (y 1) • (part b (y 1) • η y) = part b (y 1) • η y := by
    rcases le_or_gt (-1) (orient b (y 1)) with h|h
    · rw [show collar b c (y 1) = 1 from stepUp_one_of_le (by linarith),one_smul]
    · rw [part_zero b _ h,zero_smul,smul_zero]
  have hh := congrArg (collar b c (y 1) • ·) hy
  dsimp only at hh
  rw [wide_sub_add,he,keep,smul_sub,smul_add,wide_stab V s b L c hc hL β hsβ y,
    incoming_keep b c L hc] at hh
  exact hh

variable {p' q' : FloerEnd T}

theorem cut_output (s : unitInterval) (G : FloerModelledDatum T p' q' k d)
    (b : Bool) (c L : ℝ) (hc : 2 ≤ c) (hL : c+4 ≤ L)
    (hmap : ShiftMap (V.X s).map G.stage.map b c L)
    (hpath : ShiftPath (V.X s).path G.stage.path b c L)
    (τ : PlaneCoord → (T.E ≃L[ℝ] T.E)) (hov : Overlap (V.σ s) τ c L b)
    (w : V.D.W) (ξ : PlaneCoord → T.E) (hξ : V.D.src.rel w ξ)
    (α κ : Form T) (hα : V.D.tgt.rel (V.A s w) α) (hκ : V.D.tgt.rel (V.K s w) κ)
    (u : G.W) (hu : G.src.rel u (fun y => collar b c (y 1) • ξ (y - axial b L))) :
    G.tgt.rel (G.op u) (fun y =>
      collar b c (y 1) • wide b L (V.σ s) α y -
        wide (!b) L τ (incoming (!b) c L κ) y) := by
  obtain ⟨C,hC⟩ := V.op s
  obtain ⟨hmem,hw⟩ := hC _ _ _ hξ hα
  obtain ⟨C'⟩ := G.models.1
  have hcut := floerWeakEquation_shiftCutoff (x_a := (V.X s).includeData.1)
    (x_b := G.stage.includeData.1) rfl C C' (orient b L) (smooth_collar b c)
    (zone_open b c) (collar_supp b c)
    (fun t ht => ⟨heq_of_eq (hpath t ht).1, heq_of_eq (hpath t ht).2,
      fun a => heq_of_eq (hmap t ht a)⟩) hmem le_rfl hw
  obtain ⟨ζ,hζ⟩ := G.tgt.isRealization.exists_rep (G.op u)
  have he := floerWeakEquation_unique_ae C' ((G.src.choice.tube true).frame (0 : FloerTime)).symm
    (G.models.weak C' hu hζ) hcut
  have hK := V.comm s w ξ κ hξ hκ
  refine targetModel_rel_of_ae _ hζ ?_
  filter_upwards [he, Seminorm.ae_shift (-axial b L) hK] with y hy hk
  let m : Form T := commForm G.stage.includeData.1.raw (collar b c) (fun z => ξ (z-axial b L))
  let n : Form T := commForm (V.X s).includeData.1.raw absSmooth ξ
  have hm : m y = -(bump b L c (y 1) • n (y-axial b L)) :=
    comm_shift V s G b c L hc hL hmap hpath ξ y
  have hkw : wide b L (V.σ s) κ y = n (y - axial b L) := by
    unfold wide
    rw [sub_eq_add_neg]
    exact hk
  change ζ y = collar b c (y 1) • wide b L (V.σ s) α y + m y at hy
  rw [hy,hm,wide_incoming b c L hc _ _ hov,hkw]
  simp only [sub_eq_add_neg]

end ImplicitAtlas.Impl.Full.XP.Completion.FredholmAnalysis.HoferGluing.Naturality.PathDeform.Family.L3
end

noncomputable section
set_option maxHeartbeats 2400000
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

open ImplicitAtlas.Impl.Full.XP.TerminalAnalysis.RecoveredFredholm.FloerEndMap

attribute [local instance] FloerDataFamily.normedWs FloerDataFamily.spaceWs
  FloerDataFamily.normedYs FloerDataFamily.spaceYs
variable {T : FloerTarget} {p q : FloerEnd T} {k : ℕ} {δ : ℝ}
  {m n : FloerModelledDatum T p q k δ} {t : FloerTransport m n}

open ImplicitAtlas.Impl.Full.XP.Completion.FredholmAnalysis.HoferGluing
open ImplicitAtlas.Impl.Full.XP.Completion.FredholmAnalysis.HoferGluing.Associativity.TripleLinear
open ImplicitAtlas.Impl.Full.XP.TerminalAnalysis.RecoveredFredholm.DeterminantFamily.Correction
open ImplicitAtlas.Impl.Full.XP.Completion.FredholmAnalysis.FloerLinearization.Index

variable {F : FloerDataFamily m n t.W t.Y t.entry t.exit t.entry' t.exit' (fun s => (t.path s).1)}
  (U : UniformCompactStab t F) (γ : unitInterval → unitInterval) (d : ℝ)

open ImplicitAtlas.Full.EL.FloerGluingAssoc

variable {U γ d} (V : LocalFrame U γ d)

open scoped ContDiff

variable {r : FloerEnd T} {m' n' : FloerModelledDatum T q r k δ}
  {t' : FloerTransport m' n'}
  {F' : FloerDataFamily m' n' t'.W t'.Y t'.entry t'.exit t'.entry' t'.exit' (fun s => (t'.path s).1)}
  {U' : UniformCompactStab t' F'} (Z : LocalFrame U' γ d)

private theorem sum_pieces {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (t : ℝ) (a b d e f g y : E)
    (h : a + b - e = part true t • y)
    (h' : d + f - g = part false t • y) :
    (a + d) + ((b - g) + (f - e)) = y := by
  calc
    _ = (a + b - e) + (d + f - g) := by abel
    _ = y := by
      rw [h,h',← add_smul]
      have he : part true t + part false t = 1 := by
        change stepUp 0 t + (1 - stepUp 0 t) = 1; ring
      rw [he,one_smul]

theorem pair_solve (s : unitInterval)
    {δ' : ℝ} (D : FloerModelledDatum T p r k δ') (G : FloerModelledDatum T p r k d)
    (hG : G.stage.map = D.stage.map) (hG' : G.stage.path = D.stage.path)
    (h₁ : δ' = F.weight (γ s)) (h₂ : δ' = F'.weight (γ s))
    (c L : ℝ) (hc : 2 ≤ c) (hL : c+4 ≤ L)
    (hL₁ : U.R_supp + 3 ≤ L) (hL₂ : U'.R_supp + 3 ≤ L)
    (hm : ShiftMap V.D.stage.map D.stage.map true c L)
    (hm' : ShiftMap Z.D.stage.map D.stage.map false c L)
    (hm₁ : (F.stage (γ s)).map = V.D.stage.map)
    (hm₂ : (F'.stage (γ s)).map = Z.D.stage.map)
    (hp : ShiftPath (F.stage (γ s)).path D.stage.path true c L)
    (hp' : ShiftPath (F'.stage (γ s)).path D.stage.path false c L)
    (hov : Overlap (V.σ s) (Z.σ s) c L true)
    (R : ℕ) (hs : IsSmoothEndConstantAt V.D R) (hs' : IsSmoothEndConstantAt Z.D R)
    (hsolve : Coupled V Z c L s)
    (M : Aux (U.n + U'.n) →ₗ[ℝ] G.Y)
    (hM : ∀ a a' θ θ', (F.tgt (γ s)).rel (F.Ψ (γ s) (U.L a)) θ →
      (F'.tgt (γ s)).rel (F'.Ψ (γ s) (U'.L a')) θ' →
      G.tgt.rel (M (Fin.append a a')) (cutSum (T := T) L θ θ'))
    (η : Form T) (N : ℝ) (hsη : ∀ y : PlaneCoord, N ≤ |y 1| → η y = 0)
    (hη : η ∈ D.tgt.choice.targetCarrier) :
    ∃ a w, G.tgt.rel (M a + G.op w) η := by
  obtain ⟨v,ζ,hζ,hv⟩ := split_rhs V s D h₁ true c L hc
    (by rw [hm₁]; exact hm) (fun t ht => (hp _ ht).2) η hη N hsη
  obtain ⟨v',ζ',hζ',hv'⟩ := split_rhs Z s D h₂ false c L hc
    (by rw [hm₂]; exact hm') (fun t ht => (hp' _ ht).2) η hη N hsη
  obtain ⟨E,E',hE,hE',hpair⟩ := hsolve
  obtain ⟨x,x',hx,hx'⟩ := hpair v v'
  obtain ⟨ξ,hξ⟩ := V.D.src.isRealization.exists_rep x.2
  obtain ⟨ξ',hξ'⟩ := Z.D.src.isRealization.exists_rep x'.2
  obtain ⟨α,hα⟩ := V.D.tgt.isRealization.exists_rep (V.A s x.2)
  obtain ⟨α',hα'⟩ := Z.D.tgt.isRealization.exists_rep (Z.A s x'.2)
  obtain ⟨κ,hκ⟩ := V.D.tgt.isRealization.exists_rep (V.K s x.2)
  obtain ⟨κ',hκ'⟩ := Z.D.tgt.isRealization.exists_rep (Z.K s x'.2)
  obtain ⟨β,hβ,hβr,hsβ⟩ := V.stab s x.1
  obtain ⟨β',hβ',hβr',hsβ'⟩ := Z.stab s x'.1
  have hr := wide_diag V s true c L hc hL₁ x _ _ hx α β κ' ζ η hα hβ hsβ
    (hE' _ _ hκ') hζ hv
  have hr' := wide_diag Z s false c L hc hL₂ x' _ _ hx' α' β' κ ζ' η hα' hβ' hsβ'
    (hE _ _ hκ) hζ' hv'
  obtain ⟨A,_,hA,_,_⟩ := mkEndConstNormChoice V.D R hs
    (G.src.choice.tube true) (V.D.src.choice.tube false)
  obtain ⟨B,_,_,hB,_⟩ := mkEndConstNormChoice Z.D R hs'
    (Z.D.src.choice.tube true) (G.src.choice.tube false)
  obtain ⟨w,hw⟩ := source_shift V.D G true c L hc (by linarith) rfl A
    (heq_of_eq hA) (by rw [hG]; exact hm) hξ
  obtain ⟨w',hw'⟩ := source_shift Z.D G false c L hc (by linarith) rfl B
    (heq_of_eq hB) (by rw [hG]; exact hm') hξ'
  have hu := cut_output V s G true c L hc hL
    (by rw [V.map,hm₁,hG]; exact hm)
    (by rw [V.path,hG']; exact hp) (Z.σ s) hov _ ξ hξ α κ hα hκ w hw
  have hu' := cut_output Z s G false c L hc hL
    (by rw [Z.map,hm₂,hG]; exact hm')
    (by rw [Z.path,hG']; exact hp') (V.σ s) (fun y hy => (hov y hy).symm)
    _ ξ' hξ' α' κ' hα' hκ' w' hw'
  refine ⟨Fin.append x.1 x'.1,w+w',?_⟩
  rw [map_add]
  refine targetModel_rel_of_ae _ (G.tgt.isRealization.rel_add _ _ _ _
    (hM _ _ _ _ hβr hβr') (G.tgt.isRealization.rel_add _ _ _ _ hu hu')) ?_
  filter_upwards [hr,hr'] with y hy hy'
  have e : y + !₂[0,L] = y - axial false L := by
    ext i; fin_cases i <;> simp [axial,orient,sub_eq_add_neg]
  simp only [Pi.add_apply,cutSum,e]
  exact sum_pieces (y 1) _ _ _ _ _ _ (η y) hy hy'

end ImplicitAtlas.Impl.Full.XP.Completion.FredholmAnalysis.HoferGluing.Naturality.PathDeform.Family.L3
end
