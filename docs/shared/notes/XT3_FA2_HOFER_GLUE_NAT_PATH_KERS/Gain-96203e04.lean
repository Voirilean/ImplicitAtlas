import ImplicitAtlas.Impl.Full.XP.Completion.FredholmAnalysis.HoferGluing.Naturality.PathDeform.Family.Kers.Energy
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
private theorem floerCut_mem_Icc (x : ℝ) : 0 ≤ floerCut x ∧ floerCut x ≤ 1 := by
  unfold floerCut
  exact ⟨Real.smoothTransition.nonneg _, Real.smoothTransition.le_one _⟩

private theorem floerCut_zero_of_le_one {x : ℝ} (hx : x ≤ 1) : floerCut x = 0 := by
  unfold floerCut
  exact Real.smoothTransition.zero_of_nonpos (by linarith)

private theorem floerCut_one_of_two_le {x : ℝ} (hx : 2 ≤ x) : floerCut x = 1 := by
  unfold floerCut
  exact Real.smoothTransition.one_of_one_le (by linarith)

def sq (D : FloerModelledDatum T p q k δ) (y : PlaneCoord) (v : T.E) :=
  D.stage.includeData.1.raw.floerMetric (y 1) (floerPoint D.stage.map y) v v

theorem sq_nn (D : FloerModelledDatum T p q k δ) (y : PlaneCoord) (v : T.E) :
    0 ≤ sq D y v := floerMetric_nonneg' _ _ _ _

theorem sq_smul (D : FloerModelledDatum T p q k δ) (y : PlaneCoord) (v : T.E) (a : ℝ) :
    sq D y (a • v) = a^2 * sq D y v := by
  simp only [sq,FloerCylinderInput.floerMetric,_root_.map_smul,LinearMap.smul_apply,smul_eq_mul]
  ring

theorem sq_zero (D : FloerModelledDatum T p q k δ) (y : PlaneCoord) :
    sq D y 0 = 0 := by simp [sq,FloerCylinderInput.floerMetric]

theorem sq_add (D : FloerModelledDatum T p q k δ) (y : PlaneCoord) (u v : T.E) :
    sq D y (u+v) ≤ 2 * (sq D y u + sq D y v) := by
  have h := floerMetric_add_sq_le D.stage.includeData.1.raw (y 1) (floerPoint D.stage.map y) u v
  unfold sq; linarith

variable {p' q' : FloerEnd T} {δ' : ℝ}
    (D : FloerModelledDatum T p q k δ) (G : FloerModelledDatum T p' q' k δ')
    (b : Bool) (c L M : ℝ)

def ComparableOn : Prop :=
  ∀ y : PlaneCoord, y 1 ∈ zone b c → ∀ v : T.E,
    sq D (y - axial b L) v ≤ M * sq G y v ∧ sq G y v ≤ M * sq D (y - axial b L) v

def gain (L M : ℝ) (ξ ζ : PlaneCoord → T.E) (y : PlaneCoord) :=
  density D ξ y - (far (L-2)).indicator (density D ξ) y -
  4*M^2 * (density D (ξ-ζ) y + ((far (L-2)).indicator (density D ξ) y +
    (far (L-2)).indicator (density D ζ) y))

def narrow (b : Bool) (L : ℝ) (ξ : PlaneCoord → T.E) (y : PlaneCoord) :=
  floerCut (orient b (y 1)) • ξ (y - axial b L)

def wide (b : Bool) (c L : ℝ) (ζ : PlaneCoord → T.E) (y : PlaneCoord) :=
  collar b c (y 1) • ζ (y - axial b L)

theorem gain_bound (hc : 2 ≤ c) (hM : 1 ≤ M) (h : ComparableOn D G b c L M)
    (ξ ζ : PlaneCoord → T.E) (y : PlaneCoord) :
    gain D L M ξ ζ (y - axial b L) ≤ M * (sq G y (narrow b L ξ y) -
      2 * sq G y (narrow b L ξ y - wide b c L ζ y)) := by
  let z := y - axial b L
  have h0 : 0 ≤ M := zero_le_one.trans hM
  have hn : 0 ≤ density D (ξ-ζ) z := density_nonneg D _ _
  have hx := density_nonneg D ξ z
  have hz := density_nonneg D ζ z
  have hfc := floerCut_mem_Icc (orient b (y 1))
  have hcol : 0 ≤ collar b c (y 1) ∧ collar b c (y 1) ≤ 1 :=
    ⟨Real.smoothTransition.nonneg _,Real.smoothTransition.le_one _⟩
  unfold gain
  by_cases hfar : z ∈ far (L-2)
  · rw [Set.indicator_of_mem hfar,Set.indicator_of_mem hfar,sub_self]
    have hcut (a : ℝ) (ha : -1 ≤ a ∧ a ≤ 1) (ha' : a ≠ 0 → y 1 ∈ zone b c)
        (η : PlaneCoord → T.E) : sq G y (a • η z) ≤ M * density D η z := by
      by_cases ha0 : a = 0
      · rw [ha0,zero_smul,sq_zero]; exact mul_nonneg h0 (density_nonneg _ _ _)
      rw [sq_smul]
      exact (mul_le_of_le_one_left (sq_nn _ _ _) (by nlinarith [ha.1,ha.2] : a^2 ≤ 1)).trans
        (h y (ha' ha0) _).2
    have hp := hcut _ ⟨by linarith [hfc.1],hfc.2⟩ (fun h' => by
      change -c-2 < orient b (y 1)
      exact lt_of_not_ge fun hb => h' (floerCut_zero_of_le_one (by linarith))) ξ
    have hw := hcut (-collar b c (y 1)) ⟨by linarith [hcol.2],by linarith [hcol.1]⟩
      (fun h' => collar_supp b c (subset_tsupport _ (neg_ne_zero.mp h'))) ζ
    rw [neg_smul] at hw
    have hd : sq G y (narrow b L ξ y - wide b c L ζ y) ≤
        2 * (M*density D ξ z + M*density D ζ z) := by
      rw [sub_eq_add_neg]
      exact (sq_add _ _ _ _).trans (mul_le_mul_of_nonneg_left (add_le_add hp hw) (by norm_num))
    linarith [mul_le_mul_of_nonneg_left hd h0,
      mul_nonneg h0 (sq_nn G y (narrow b L ξ y)),mul_nonneg (sq_nonneg M) hn]
  · have ht : 2 ≤ orient b (y 1) := by
      have ha : |z 1| < L-2 := lt_of_not_ge hfar
      change |y 1 - orient b L| < L-2 at ha
      cases b <;> simp only [orient,Bool.false_eq_true,↓reduceIte] at ha ⊢ <;>
        linarith [(abs_lt.mp ha).1,(abs_lt.mp ha).2]
    have hh := h y (show -c-2 < orient b (y 1) by linarith)
    rw [Set.indicator_of_not_mem hfar,Set.indicator_of_not_mem hfar]
    unfold narrow wide
    rw [floerCut_one_of_two_le ht,show collar b c (y 1) = 1 from stepUp_one_of_le
      (by linarith),one_smul,one_smul]
    have h1 : density D ξ z ≤ M * sq G y (ξ z) := (hh (ξ z)).1
    have h2 : sq G y (ξ z-ζ z) ≤ M * density D (ξ-ζ) z := (hh (ξ z-ζ z)).2
    linarith [mul_le_mul_of_nonneg_left h2 h0,mul_nonneg (sq_nonneg M) hn]

end ImplicitAtlas.Impl.Full.XP.Completion.FredholmAnalysis.HoferGluing.Naturality.PathDeform.Family.Kers
end
