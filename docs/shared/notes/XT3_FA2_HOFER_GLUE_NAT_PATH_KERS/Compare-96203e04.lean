import ImplicitAtlas.Impl.Full.XP.Completion.FredholmAnalysis.HoferGluing.Naturality.PathDeform.Family.Kers.Pair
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

variable {p' q' : FloerEnd T} {d δ' : ℝ}

theorem compare_shift (D : FloerModelledDatum T p q k d)
    (G : FloerModelledDatum T p' q' k δ') (b : Bool) (c L M : ℝ)
    (a s : unitInterval) (hp : D.stage.path = (F.stage a).path)
    (hm : ShiftMap D.stage.map G.stage.map b c L)
    (hj : ShiftPath (F.stage s).path G.stage.path b c L)
    (hM : ∀ (a b : unitInterval) (s : ℝ) (x : T.M) (v : T.E),
      (F.stage a).includeData.1.raw.floerMetric s x v v ≤
      M * (F.stage b).includeData.1.raw.floerMetric s x v v) :
    ComparableOn D G b c L M := by
  intro y hy v
  let z := y - axial b L
  have h0 : z 0 = y 0 := by change y 0 - 0 = y 0; ring
  have h1 : z 1 = y 1 - orient b L := rfl
  have hu : floerPoint G.stage.map y = floerPoint D.stage.map z := by
    change G.stage.map.u ((y 0 : FloerTime),y 1) = D.stage.map.u ((z 0 : FloerTime),z 1)
    rw [h0,h1]; exact hm _ hy _
  have hd : sq D z v = (F.stage a).includeData.1.raw.floerMetric (z 1) (floerPoint D.stage.map z) v v := by
    change T.σ.omega _ v ((D.stage.path.J (z 1)).endo (floerPoint D.stage.map z) v) = _
    rw [hp]; rfl
  have hg : sq G y v = (F.stage s).includeData.1.raw.floerMetric (z 1) (floerPoint D.stage.map z) v v := by
    change T.σ.omega (floerPoint G.stage.map y) v ((G.stage.path.J (y 1)).endo (floerPoint G.stage.map y) v) = _
    rw [hu,(hj _ hy).2,← h1]; rfl
  change sq D z v ≤ _ ∧ _ ≤ M * sq D z v
  rw [hd,hg]
  exact ⟨hM _ _ _ _ _,hM _ _ _ _ _⟩
theorem narrow_shift
    (D : FloerModelledDatum T p q k d) (G : FloerModelledDatum T p' q' k d)
    (b : Bool) (c L : ℝ) (hc : 2 ≤ c) (hL : 0 ≤ L)
    (horb : floerOrbitAt p q b = floerOrbitAt p' q' b)
    (A : FloerNormChoice D.stage.includeData.1.raw)
    (ht : HEq (A.tube b) (G.src.choice.tube b))
    (hm : ShiftMap D.stage.map G.stage.map b c L)
    {w ξ} (hw : D.src.rel w ξ) :
    ∃ u, G.src.rel u (narrow b L ξ) := by
  have hcutEq : narrow b L ξ = fun y => collar b (-2) (y 1) • ξ (y - axial b L) := by
    funext y
    unfold narrow floerCut collar stepUp
    rw [show -(-2:ℝ)-1 = 1 by norm_num]
  rw [hcutEq]
  let x := D.stage.includeData.1
  let g := G.stage.includeData.1
  let f : FloerAlong g.raw := fun y => collar b (-2) (y 1) • ξ (y - axial b L)
  have hk : 4 ≤ k := (by norm_num : 4 ≤ 6).trans D.stage.small.1
  have hξ := D.src.isRealization.rep_mem _ _ hw
  have hper : IsPeriodicAE f := by
    have hsh := (measurePreserving_add_right volume (-axial b L)).quasiMeasurePreserving.ae hξ.1
    filter_upwards [hsh] with z hz
    have h1 : (z + planeDir 0) 1 = z 1 := by simp [planeDir]
    have he : z + planeDir 0 - axial b L = (z - axial b L) + planeDir 0 := by abel
    simp only [f, h1, he]; rw [sub_eq_add_neg,hz]
  have hloc : g.raw.IsLocalSobolev k f :=
    isLocalSobolev_shiftCutoff (X_a := x.raw) (X_b := g.raw) rfl rfl k (orient b L)
      (smooth_collar b (-2)) (zone_open b c) (by
        refine (collar_supp b (-2)).trans ?_
        intro u hu
        change -(-2:ℝ)-2 < orient b u at hu
        change -c-2 < orient b u; linarith) hm hξ.2.1
  refine G.src.isRealization.surj _ ⟨hper,hloc,fun a => ?_⟩
  by_cases hab : a = b
  · subst a
    have hξ' := alongSet_change D.src.choice A k hk le_rfl hξ
    have ho : (if b then orient b L else -orient b L) = L := by cases b <;> simp [orient]
    refine isFloerTail_of_shift_far (x_a := x) (x_b := g) rfl rfl rfl hk le_rfl
      b (heq_of_eq horb) A G.src.choice ht (orient b L) (ho.symm ▸ hL)
      (hξ'.2.2 b) hper hloc 2 ?_
    intro y hy
    rw [ho]
    have hzone : orient b (y 1) ∈ zone b c := by
      change -c-2 < orient b (orient b (y 1))
      cases b <;> simp only [orient, Bool.false_eq_true, ↓reduceIte,neg_neg] <;> linarith
    have hu := hm _ hzone (y 0 : FloerTime)
    have hcut : collar b (-2) ((reflectAt b y) 1) = 1 := by
      apply stepUp_one_of_le
      rw [show orient b ((reflectAt b y) 1) = y 1 from reflectAt_same_coord1 b y]
      linarith
    refine ⟨heq_of_eq ?_,heq_of_eq ?_⟩
    · change G.stage.map.outward b y = D.stage.map.outward b (y + !₂[0,-L])
      have h0 : (y + !₂[0,-L]) 0 = y 0 := by change y 0 + 0 = y 0; ring
      have h1 : (y + !₂[0,-L]) 1 = y 1 - L := by change y 1 + -L = y 1 - L; ring
      cases b <;> simp only [FloerCylinderMap.outward,Bool.false_eq_true,↓reduceIte,h0,h1,orient] at hu ⊢
      · rw [show -(y 1 - L) = -y 1 - -L by ring]; exact hu
      · exact hu
    · have he : reflectAt b y - axial b L = reflectAt b (y + !₂[0,-L]) := by
        cases b <;> ext i <;> fin_cases i <;> simp [reflectAt,axial,orient,planeDir] <;> ring
      simp only [f,hcut,one_smul,he]
  · have hab' : a = !b := by cases a <;> cases b <;> simp_all only [not_true_eq_false, Bool.not_true, Bool.not_false]
    subst a
    refine isFloerTail_of_zero_far (x := g) hk le_rfl G.src.choice (!b) f hper hloc (c+1) ?_
    intro y hy
    have hcut : collar b (-2) ((reflectAt (!b) y) 1) = 0 := by
      apply stepUp_zero_of_le
      rw [show orient b ((reflectAt (!b) y) 1) = -y 1 from reflectAt_not_coord1 b y]
      linarith
    simp only [f,hcut,zero_smul]

end ImplicitAtlas.Impl.Full.XP.Completion.FredholmAnalysis.HoferGluing.Naturality.PathDeform.Family.Kers
end
