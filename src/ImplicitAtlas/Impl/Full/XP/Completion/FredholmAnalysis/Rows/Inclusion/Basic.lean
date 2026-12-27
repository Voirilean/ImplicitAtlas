import ImplicitAtlas.Impl.Full.XP.Completion.FredholmAnalysis.Rows.Inclusion.Dense
import ImplicitAtlas.Impl.Full.EL.CylindricalFredholm.Bounded.Basic

/-!
# The ordinary rows, the two vertical maps and their comparison (Pardon (B.5.7)–(B.5.8))

The ordinary rows are the complete seminormed spaces of representatives of `Spaces`, the ordinary
operator is built in `Operator`, the weighted rows are `boundedRealization`, the vertical maps are
descended from the representative-level maps (`Maps`), and the density of the target inclusion is
proved in `Dense`.
-/

noncomputable section

namespace ImplicitAtlas.Impl.Full.XP.Completion.FredholmAnalysis.Rows.Inclusion

open ImplicitAtlas.Full.EL
open ImplicitAtlas.Impl.Full.EL.CylindricalFredholm (boundedRealization)
open ImplicitAtlas.Impl.Full.EL.CylindricalFredholm.Bounded

/-- The comparison realization of the ordinary and the cylindrical rows. -/
theorem proved : PullbackNormBound → WeightedInclusionStatement := by
  intro hpb ι _ _ D k δb δm hD hext
  choose discOp hdisc using hext
  obtain ⟨R⟩ := boundedRealization ι D k δb δm hD
  obtain ⟨opO, hopO⟩ := exists_ordOp hD hpb discOp hdisc
  have hS := (ordSrcData hD hpb).isRealization
  have hT := (ordTgtData hD).isRealization
  obtain ⟨C1, -, hinc1⟩ := incSrc_bound hD hpb
  obtain ⟨C2, -, hinc2⟩ := incTgt_bound hD hpb
  obtain ⟨incS, hincS⟩ := exists_clm_of_rep hS R.isRealizationS (incSrcRep D δb δm)
    (incSrcRep_add D δb δm) (incSrcRep_smul D δb δm) (fun s hs => (hinc1 s hs).1) C1
    (fun s hs => (hinc1 s hs).2)
  obtain ⟨incT, hincT⟩ := exists_clm_of_rep hT R.isRealizationT (incTgtRep D)
    (incTgtRep_add D) (incTgtRep_smul D) (fun s hs => (hinc2 s hs).1) C2
    (fun s hs => (hinc2 s hs).2)
  have hSinj : Function.Injective incS := by
    refine (injective_iff_map_eq_zero incS).2 fun z hz => ?_
    obtain ⟨u, hu⟩ := hS.exists_rep z
    have h0 := R.isRealizationS.norm_rep _ _ (hincS z u hu)
    rw [hz, norm_zero] at h0
    have h1 := src_null hD hpb (hS.rep_mem _ _ hu) h0.symm
    exact norm_eq_zero.1 ((hS.norm_rep _ _ hu).trans h1)
  have hTinj : Function.Injective incT := by
    refine (injective_iff_map_eq_zero incT).2 fun z hz => ?_
    obtain ⟨η, hη⟩ := hT.exists_rep z
    have h0 := R.isRealizationT.norm_rep _ _ (hincT z η hη)
    rw [hz, norm_zero] at h0
    have h1 := tgt_null hD hpb (hT.rep_mem _ _ hη) h0.symm
    exact norm_eq_zero.1 ((hT.norm_rep _ _ hη).trans h1)
  have hsub : ∀ (a b : R.Xt) (s t : TgtTuple D), R.relT a s → R.relT b t →
      ‖a - b‖ = tgtNorm D k δb δm (s - t) := by
    intro a b s t ha hb
    have h := R.isRealizationT.rel_add _ _ _ _ ha (R.isRealizationT.rel_smul (-1) _ _ hb)
    rw [neg_one_smul ℝ b, neg_one_smul ℝ t, ← sub_eq_add_neg, ← sub_eq_add_neg] at h
    exact R.isRealizationT.norm_rep _ _ h
  have hdense : DenseRange incT := by
    refine Metric.denseRange_iff.2 fun x r hr => ?_
    obtain ⟨t, ht⟩ := R.isRealizationT.exists_rep x
    obtain ⟨η, hη, hlt⟩ := incTgt_approx hD t (R.isRealizationT.rep_mem _ _ ht) r hr
    obtain ⟨y, hy⟩ := hT.surj η hη
    refine ⟨y, ?_⟩
    rw [dist_eq_norm, hsub _ _ _ _ ht (hincT y η hy)]
    exact hlt
  have hcomm : ∀ x, R.op (incS x) = incT (opO x) := by
    intro x
    obtain ⟨u, hu⟩ := hS.exists_rep x
    obtain ⟨η, hη⟩ := hT.exists_rep (opO x)
    obtain ⟨t, ht⟩ := R.isRealizationT.exists_rep (R.op (incS x))
    have h1 := R.realizes _ _ _ (hincS x u hu) ht
    have h2 := (hopO x u η hu hη).1
    have h3 := weakImage_null hD h1 h2
    have h4 := hsub _ _ _ _ ht (hincT _ η hη)
    rw [h3, norm_eq_zero, sub_eq_zero] at h4
    exact h4
  exact ⟨{
    XsOrd := (ordSrcData hD hpb).Space
    XtOrd := (ordTgtData hD).Space
    XsW := R.Xs
    XtW := R.Xt
    groupSOrd := inferInstance
    spaceSOrd := inferInstance
    completeSOrd := inferInstance
    groupTOrd := inferInstance
    spaceTOrd := inferInstance
    completeTOrd := inferInstance
    groupSW := inferInstance
    spaceSW := inferInstance
    completeSW := inferInstance
    groupTW := inferInstance
    spaceTW := inferInstance
    completeTW := inferInstance
    relSOrd := (ordSrcData hD hpb).rel
    relTOrd := (ordTgtData hD).rel
    relSW := R.relS
    relTW := R.relT
    classSOrd := hS
    classTOrd := hT
    classSW := R.isRealizationS
    classTW := R.isRealizationT
    discOp := discOp
    discOp_extension := hdisc
    opOrd := opO
    opW := R.op
    realizesOrd := fun x u η hx hη => (hopO x u η hx hη).1
    realizesOrdDisc := fun x u η hx hη => (hopO x u η hx hη).2
    realizesW := R.realizes
    incS := incS
    incT := incT
    incS_rep := hincS
    incT_rep := hincT
    incS_injective := hSinj
    incT_injective := hTinj
    incT_dense := hdense
    commute := hcomm }⟩

end ImplicitAtlas.Impl.Full.XP.Completion.FredholmAnalysis.Rows.Inclusion
end
