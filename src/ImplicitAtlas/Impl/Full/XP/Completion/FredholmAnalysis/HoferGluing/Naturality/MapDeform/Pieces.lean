import ImplicitAtlas.Impl.Full.XP.Completion.FredholmAnalysis.HoferGluing.Naturality.MapDeform.Outside
noncomputable section
set_option maxHeartbeats 1600000
set_option synthInstance.maxHeartbeats 200000
namespace ImplicitAtlas.Impl.Full.XP.Completion.FredholmAnalysis.HoferGluing.Naturality.MapDeform
open ImplicitAtlas.Impl.Full.XP.Completion.FredholmAnalysis.HoferGluing.ChoiceIndep.Tube.Ctrl.Anal
open MeasureTheory Set Filter Topology
open ImplicitAtlas.Full.EL ImplicitAtlas.Full.EL.FamilyDet ImplicitAtlas.Full.AN
open ImplicitAtlas.Impl.Full.XP.Completion.FredholmAnalysis
open ImplicitAtlas.Impl.Full.XP.Completion.FredholmAnalysis.FloerModels
open ImplicitAtlas.Impl.Full.XP.Completion.FredholmAnalysis.HoferGluing.Preglue
open ImplicitAtlas.Impl.Full.XP.Completion.FredholmAnalysis.HoferGluing.ChoiceIndep.Tube.Geom
open ImplicitAtlas.Impl.Full.XP.Completion.FredholmAnalysis.HoferGluing.ChoiceIndep.Neck
open ImplicitAtlas.Impl.Full.XP.TerminalAnalysis.RecoveredFredholm
open ImplicitAtlas.Impl.Full.XP.TerminalAnalysis.RecoveredFredholm.FloerEndMap
open ImplicitAtlas.Impl.Full.XP.Completion.FredholmAnalysis.HoferLocal.Coherence
open ImplicitAtlas.Full.EL.FamilyDet
open scoped ENNReal ContDiff Manifold
open ImplicitAtlas.Impl.Full.XP.TerminalAnalysis.RecoveredFredholm.FloerConnectionSection.Model
variable {T : FloerTarget} {p q r : FloerEnd T} {k : ℕ} {δ : ℝ}

private theorem exterior_src {a b : T.E} {c : ℝ} {P : Prop} [Decidable P]
    (hc : c = 1) (he : P → b = a) :
    c • (if P then b else a) = a := by
  rw [hc,one_smul]
  split_ifs with h
  · exact he h
  · rfl

private theorem exterior_tgt {c d s r : ℝ} {P : Prop} [Decidable P]
    {A : T.E →L[ℝ] T.E} {η : PlaneCoord →L[ℝ] T.E}
    (h : r = s) (he : c * (1 - neckCut17 s) = d)
    (ha : d ≠ 0 → P → ∀ v, A v = v) :
    c • (if P then A.comp ((1-neckCut17 r) • η) else (1-neckCut17 r) • η) = d • η := by
  rw [h]
  split_ifs with h'
  · apply ContinuousLinearMap.ext
    intro v
    simp only [ContinuousLinearMap.smul_apply,ContinuousLinearMap.comp_apply,_root_.map_smul,← mul_smul]
    rw [he]
    by_cases hd : d = 0
    · rw [hd,zero_smul,zero_smul]
    rw [ha hd h']
  · rw [← mul_smul,he]

variable
    {m₁ : FloerModelledDatum T p q k δ} {m₂ : FloerModelledDatum T q r k δ}
    {hm : m₁.stage.path.matches m₂.stage.path}
    {A₁ A₂ : FloerTube q} {S_q : ConstOrbitSetup m₁ A₁}
    {G : FixedGluingConstants m₁ m₂ A₁ S_q}
    {P : TubeDeformThreshold m₁ m₂ A₁ A₂}
    {Q₁ : EndTailThreshold m₁ A₁} {Q₂ : PosEndTailThreshold m₂ A₁}
    {L : ℝ} {hL_nd : neckDeformMinL P ≤ L}
    {hL_R : (max m₁.R m₂.R : ℝ) ≤ L / 2 - 4}
    {hL_tail : max (max Q₁.N Q₂.N) (G.M_all + 8) ≤ L / 2 - 4}
    {hUq_def : ∀ τ : unitInterval, neckDeformStage P L hL_nd τ ∈ G.V_iso}
    {hUq_t1 : tail1Stage Q₁ (L / 2 - 4)
      (max_le ((le_max_left _ _).trans ((le_max_left _ _).trans hL_tail))
        (by linarith only [hL_tail, G.hM_all_ge, le_max_right (max Q₁.N Q₂.N) (G.M_all + 8)])) ∈ G.V_iso}
    {hUq_t2 : tail2Stage m₁ Q₂ (L / 2 - 4)
      (max_le ((le_max_right _ _).trans ((le_max_left _ _).trans hL_tail))
        (by linarith only [hL_tail, G.hM_all_ge, le_max_right (max Q₁.N Q₂.N) (G.M_all + 8)])) ∈ G.V_iso}
    {qf : QFactoredDeformFamily m₁ m₂ hm A₁ A₂ S_q P L hL_nd
      (fun τ => (G.hV_iso _ (hUq_def τ)).choose)}
    (D : GluedSplitData m₁ m₂ hm A₁ A₂ S_q G P Q₁ Q₂ L hL_nd hL_R hL_tail hUq_def hUq_t1 hUq_t2 qf)

-- Split maps coincide with translation off the neck, as in EndpointL2.
theorem split_exteriors :
    (∀ w, ExtendsW m₁ qf.F₀.d₁.glued {s | 1 < s+L} L (D.splitW w).1 w) ∧
    (∀ w, ExtendsW m₂ qf.F₀.d₁.glued {s | s+(-L) < -1} (-L) (D.splitW w).2 w) ∧
    (∀ v, ExtendsY m₁ qf.F₀.d₁.glued outerP L (D.splitY v).1 v) ∧
    ∀ v, ExtendsY m₂ qf.F₀.d₁.glued outerN (-L) (D.splitY v).2 v := by
  have H := mk_gluedCollarProps m₁ m₂ hm A₁ A₂ S_q G P Q₁ Q₂ L hL_nd hL_R hL_tail hUq_def hUq_t1 hUq_t2 qf
  refine ⟨?_,?_,?_,?_⟩
  · intro w ξ hξ
    refine ⟨_,(D.splitW_rep w ξ hξ).1,?_⟩
    intro z hz
    have hz' : 1 ≤ z 1 + L := (show 1 < z 1+L from hz).le
    have he : (z + L • planeDir 1) 1 = z 1 + L := by simp [planeDir]
    exact exterior_src (T := T) (floerStep_one_of_one_le hz')
      (fun hlt => H.hT1_src_id (z + L • planeDir 1) (by rw [he]; exact hz') hlt _)
  · intro w ξ hξ
    refine ⟨_,(D.splitW_rep w ξ hξ).2,?_⟩
    intro z hz
    have hz' : z 1-L ≤ -1 := (show z 1+(-L) < -1 from hz).le
    have he : (z + (-L) • planeDir 1) 1 = z 1-L := by simp [planeDir]; ring
    exact exterior_src (T := T) (show 1 - floerStep (z 1-L) = 1 by
      rw [floerStep_zero_of_le_neg_one hz',sub_zero])
      (fun hlt => H.hT2_src_id (z + (-L) • planeDir 1) (by rw [he]; exact hz') hlt _)
  · intro v η hη
    have h := (D.splitY_rep v _ hη).1
    refine targetModel_rel_of_ae _ h (Filter.Eventually.of_forall fun z => ?_)
    have hz : (z + L • planeDir 1) 1 = z 1 + L := by simp [planeDir]
    refine exterior_tgt (T := T) hz (show floerStep (z 1+L) * (1-neckCut17 (z 1+L)) =
      outerP (z 1+L) from rfl) ?_
    intro hd hlt x
    have hp : 1 ≤ z 1 + L := (lt_of_not_ge fun h => hd (outerP_zero h)).le
    exact H.hT1_tgt_id (z + L • planeDir 1) (by rw [hz]; exact hp) hlt x
  · intro v η hη
    have h := (D.splitY_rep v _ hη).2
    refine targetModel_rel_of_ae _ h (Filter.Eventually.of_forall fun z => ?_)
    have hz : (z + (-L) • planeDir 1) 1 = z 1-L := by simp [planeDir]; ring
    refine exterior_tgt (T := T) hz (show (1-floerStep (z 1-L)) * (1-neckCut17 (z 1-L)) =
      outerN (z 1-L) from rfl) ?_
    intro hd hlt x
    have hn : z 1-L ≤ -1 := (lt_of_not_ge fun h => hd (outerN_zero h)).le
    exact H.hT2_tgt_id (z + (-L) • planeDir 1) (by rw [hz]; exact hn) hlt x

end ImplicitAtlas.Impl.Full.XP.Completion.FredholmAnalysis.HoferGluing.Naturality.MapDeform
end
