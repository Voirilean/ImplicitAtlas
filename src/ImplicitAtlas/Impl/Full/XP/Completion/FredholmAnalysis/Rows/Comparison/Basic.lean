import ImplicitAtlas.Specs.Full.EL.EllipticFredholm
import ImplicitAtlas.Impl.Full.EL.EllipticFredholm.RowComparison
import ImplicitAtlas.Impl.Full.EL.CylindricalFredholm.Bounded.Basic
import ImplicitAtlas.Impl.Full.EL.CylindricalFredholm.KernelRange.Basic
import ImplicitAtlas.Impl.Full.EL.CylindricalFredholm.Cokernel.Basic
import ImplicitAtlas.Impl.Full.XP.Completion.FredholmAnalysis.CompactFredholm.Stability.Proof
import ImplicitAtlas.Impl.Full.XP.TerminalAnalysis.RecoveredFredholm.Elliptic.Cylindrical.FredholmTools.Basic
import ImplicitAtlas.Impl.Full.XP.Completion.FredholmAnalysis.Rows.Evaluations.Basic

/-!
# Fredholm property and comparison of the two full rows

Pardon, arXiv:1309.2370v6, Lemma B.5.2 pp. 145–146 and Section C.4 p. 174.

The weighted operator of an arbitrary comparison realization is conjugate to the operator of the
bounded cylindrical realization, hence Fredholm; the weighted full row follows by restriction to
the constrained subspace, a finite rank perturbation and a finite dimensional extension.  By node
lifting the range of the ordinary full row is the preimage of the weighted range, and its kernel
and cokernel inject into the weighted ones.
-/

noncomputable section

namespace ImplicitAtlas.Impl.Full.XP.Completion.FredholmAnalysis.Rows.Comparison

open ImplicitAtlas.Full.EL MeasureTheory Filter
open ImplicitAtlas.Impl.Full.EL.CylindricalFredholm
  (boundedRealization isClosed_range_and_finiteDimensional_ker finiteDimensional_coker)
open ImplicitAtlas.Impl.Full.EL.CylindricalFredholm.Bounded (tgtNorm_eq_zero_of_ae weakImage_null)
open ImplicitAtlas.Impl.Full.XP.TerminalAnalysis.RecoveredFredholm.Elliptic.Cylindrical.FredholmTools
  (isCompactOperator_of_finiteDimensional_range fredholmCondition_comp_continuousLinearEquiv)

/-- Two Banach realizations of the same normed space of representatives are isomorphic. -/
theorem exists_class_equiv {T X Y : Type} [AddCommGroup T] [Module ℝ T]
    [NormedAddCommGroup X] [NormedSpace ℝ X] [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    {rel : X → T → Prop} {rel' : Y → T → Prop} {carrier : Set T} {nrm : T → ℝ}
    (h : IsClassRealization X rel carrier nrm) (h' : IsClassRealization Y rel' carrier nrm) :
    ∃ e : X ≃L[ℝ] Y, ∀ x t, rel x t → rel' (e x) t := by
  choose t ht using h.exists_rep
  choose f hf using fun x => h'.surj (t x) (h.rep_mem _ _ (ht x))
  have hf' : ∀ x s, rel x s → rel' (f x) s := by
    intro x s hs
    have hd : rel 0 (t x + (-1 : ℝ) • s) := by
      have h1 := h.rel_add _ _ _ _ (ht x) (h.rel_smul (-1) _ _ hs)
      rwa [neg_one_smul ℝ x, add_neg_cancel] at h1
    have hd0 : nrm (t x + (-1 : ℝ) • s) = 0 := by rw [← h.norm_rep _ _ hd, norm_zero]
    obtain ⟨z, hz⟩ := h'.surj _ (h.rep_mem _ _ hd)
    have hz0 : z = 0 := by rw [← norm_eq_zero, h'.norm_rep _ _ hz, hd0]
    rw [hz0] at hz
    have h2 := h'.rel_add _ _ _ _ (hf x) (h'.rel_smul (-1) _ _ hz)
    rw [smul_zero, add_zero] at h2
    have e : t x + (-1 : ℝ) • (t x + (-1 : ℝ) • s) = s := by
      rw [neg_one_smul, neg_one_smul]
      abel
    rwa [e] at h2
  have hadd : ∀ x y, f (x + y) = f x + f y := fun x y =>
    h'.unique _ _ _ (hf' _ _ (h.rel_add _ _ _ _ (ht x) (ht y)))
      (h'.rel_add _ _ _ _ (hf x) (hf y))
  have hsmul : ∀ (c : ℝ) x, f (c • x) = c • f x := fun c x =>
    h'.unique _ _ _ (hf' _ _ (h.rel_smul c _ _ (ht x))) (h'.rel_smul c _ _ (hf x))
  have hnorm : ∀ x, ‖f x‖ = ‖x‖ := fun x => by
    rw [h'.norm_rep _ _ (hf x), h.norm_rep _ _ (ht x)]
  let g : X →ₗ[ℝ] Y := ⟨⟨f, hadd⟩, hsmul⟩
  have hinj : Function.Injective g := by
    refine LinearMap.ker_eq_bot.1 ((Submodule.eq_bot_iff _).2 fun x hx => ?_)
    have h0 : f x = 0 := hx
    rw [← norm_eq_zero, ← hnorm, h0, norm_zero]
  have hsurj : Function.Surjective g := by
    intro y
    obtain ⟨s, hs⟩ := h'.exists_rep y
    obtain ⟨x, hx⟩ := h.surj s (h'.rep_mem _ _ hs)
    exact ⟨x, h'.unique _ _ _ (hf' x s hx) hs⟩
  let e : X ≃ₗᵢ[ℝ] Y := ⟨LinearEquiv.ofBijective g ⟨hinj, hsurj⟩, hnorm⟩
  exact ⟨e.toContinuousLinearEquiv, hf'⟩

variable {ι : Type} [Fintype ι] [DecidableEq ι] (L : LinearizedDatum ι) {k : ℕ} {δb δm : ℝ}

/-- The weighted operator of any comparison realization is Fredholm. -/
theorem opW_fredholm (hD : L.data.Admissible k δb δm)
    (R : ComparisonRealization L.data k δb δm) : fredholmCondition R.opW := by
  obtain ⟨X⟩ := boundedRealization ι L.data k δb δm hD
  obtain ⟨es, hes⟩ := exists_class_equiv R.classSW X.isRealizationS
  obtain ⟨et, het⟩ := exists_class_equiv R.classTW X.isRealizationT
  have hker := isClosed_range_and_finiteDimensional_ker ι L.data k δb δm hD X
  have hX : fredholmCondition X.op :=
    ⟨hker.1, hker.2, finiteDimensional_coker ι L.data k δb δm hD X⟩
  have hcomm : ∀ x, X.op (es x) = et (R.opW x) := by
    intro x
    obtain ⟨s, hs⟩ := R.classSW.exists_rep x
    obtain ⟨η, hη⟩ := R.classTW.exists_rep (R.opW x)
    obtain ⟨η', hη'⟩ := X.isRealizationT.exists_rep (X.op (es x))
    have h0 := weakImage_null hD (X.realizes (es x) s η' (hes x s hs) hη')
      (R.realizesW x s η hs hη)
    have hd := X.isRealizationT.rel_add _ _ _ _ hη'
      (X.isRealizationT.rel_smul (-1) _ _ (het _ _ hη))
    rw [neg_one_smul, neg_one_smul, ← sub_eq_add_neg, ← sub_eq_add_neg] at hd
    have hz : X.op (es x) - et (R.opW x) = 0 := by
      rw [← norm_eq_zero, X.isRealizationT.norm_rep _ _ hd, h0]
    exact sub_eq_zero.1 hz
  have e : R.opW = (et.symm : X.Xt →L[ℝ] R.XtW).comp
      (X.op.comp (es : R.XsW →L[ℝ] X.Xs)) := by
    refine ContinuousLinearMap.ext fun x => ?_
    show R.opW x = et.symm (X.op (es x))
    rw [hcomm, et.symm_apply_apply]
  rw [e]
  exact fredholmCondition_comp_continuousLinearEquiv X.op hX es et.symm

/-- Two weighted target elements realizing the same finite dimensional terms coincide. -/
theorem eq_of_finiteTermImage (hD : L.data.Admissible k δb δm)
    (R : ComparisonRealization L.data k δb δm) {v : Fin L.r → ι → ℝ} {b : L.E}
    {y y' : R.XtW} {η η' : TgtTuple L.data} (h : R.relTW y η) (h' : R.relTW y' η')
    (hi : IsFiniteTermImage L v b η) (hi' : IsFiniteTermImage L v b η') : y = y' := by
  have hd := R.classTW.rel_add _ _ _ _ h (R.classTW.rel_smul (-1) _ _ h')
  have h0 : tgtNorm L.data k δb δm (η + (-1 : ℝ) • η') = 0 := by
    refine tgtNorm_eq_zero_of_ae hD (fun a => ?_) (fun e => ?_)
    · filter_upwards [hi.1 a, hi'.1 a] with z e1 e2
      show η.1 a z + (-1 : ℝ) • η'.1 a z = 0
      rw [e1, e2, neg_one_smul, add_neg_cancel]
    · filter_upwards [hi.2 e, hi'.2 e] with z e1 e2
      show η.2 e z + (-1 : ℝ) • η'.2 e z = 0
      rw [e1, e2, smul_zero, add_zero]
  have hz : y + (-1 : ℝ) • y' = 0 := by rw [← norm_eq_zero, R.classTW.norm_rep _ _ hd, h0]
  rwa [neg_one_smul, ← sub_eq_add_neg, sub_eq_zero] at hz

/-- The constrained subspace of a row is closed of finite codimension. -/
theorem subspace_closed_finiteCodim {T X : Type} [NormedAddCommGroup X] [NormedSpace ℝ X]
    {rep : X → T → Prop} {trace : T → SectionFamily L.data.A ι × (L.data.E → ι → ℝ)}
    {I : Type} [Finite I] {n : I → RowNode L.data} (E : RowEvaluations L X rep trace n) :
    IsClosed (E.subspace : Set X) ∧ FiniteDimensional ℝ (X ⧸ E.subspace) := by
  have := Fintype.ofFinite I
  refine ⟨?_, ?_⟩
  · have e : (E.subspace : Set X) =
        (⋂ i, {x | Matrix.mulVec (n i).glue (E.plus i x) = E.minus i x}) ∩
          ⋂ j, {x | E.marks.ev j x ∈ L.tangent j} := by
      ext x
      simp only [SetLike.mem_coe, RowEvaluations.mem_subspace_iff, Set.mem_inter_iff,
        Set.mem_iInter, Set.mem_setOf_eq]
    rw [e]
    refine IsClosed.inter (isClosed_iInter fun i => ?_) (isClosed_iInter fun j => ?_)
    · exact isClosed_eq (Continuous.matrix_mulVec continuous_const (E.plus i).continuous)
        (E.minus i).continuous
    · exact (Submodule.closed_of_finiteDimensional (L.tangent j)).preimage
        (E.marks.ev j).continuous
  · let Φ : X →ₗ[ℝ] (I → ι → ℝ) × (I → ι → ℝ) × (Fin L.nD ⊕ Fin L.nH → ι → ℝ) :=
      (LinearMap.pi fun i => (E.plus i).toLinearMap).prod
        ((LinearMap.pi fun i => (E.minus i).toLinearMap).prod
          (LinearMap.pi fun j => (E.marks.ev j).toLinearMap))
    have hΦ : LinearMap.ker Φ ≤ E.subspace := by
      intro x hx
      have h0 : Φ x = 0 := hx
      have hp : ∀ i, E.plus i x = 0 := fun i => congrFun (congrArg Prod.fst h0) i
      have hm : ∀ i, E.minus i x = 0 := fun i =>
        congrFun (congrArg (fun p => p.2.1) h0) i
      have he : ∀ j, E.marks.ev j x = 0 := fun j =>
        congrFun (congrArg (fun p => p.2.2) h0) j
      rw [RowEvaluations.mem_subspace_iff]
      refine ⟨fun i => ?_, fun j => ?_⟩
      · rw [hp, hm, Matrix.mulVec_zero]
      · rw [he]
        exact Submodule.zero_mem _
    have : FiniteDimensional ℝ (X ⧸ LinearMap.ker Φ) :=
      (LinearMap.quotKerEquivRange Φ).symm.finiteDimensional
    refine Module.Finite.of_surjective
      ((LinearMap.ker Φ).mapQ E.subspace LinearMap.id hΦ) fun q => ?_
    obtain ⟨x, rfl⟩ := Submodule.Quotient.mk_surjective _ q
    exact ⟨Submodule.Quotient.mk x, rfl⟩

/-- The weighted full row is Fredholm. -/
theorem weighted_row_fredholm (hD : L.data.Admissible k δb δm)
    (R : ComparisonRealization L.data k δb δm) {I : Type} [Finite I] {n : I → RowNode L.data}
    (EW : RowEvaluations L R.XsW (wRep L k δb δm R) (weightedTrace L.data) n)
    (FW : FiniteTermMap L R.relTW (fun η => η) EW.marks.evCross) :
    fredholmCondition (fullRow L R.opW EW.subspace FW.toFun) := by
  obtain ⟨hScl, hSfin⟩ := subspace_closed_finiteCodim L EW
  set S := EW.subspace with hS
  have : CompleteSpace S := hScl.completeSpace_coe
  have h1 : fredholmCondition (R.opW.comp S.subtypeL) :=
    (CompactFredholm.Stability.proved.2.2 R.XsW R.XtW R.opW S hScl hSfin
      (opW_fredholm L hD R)).1
  set K : S →L[ℝ] R.XtW :=
    FW.toFun.comp ((ContinuousLinearMap.inl ℝ R.XsW L.E).comp S.subtypeL) with hKdef
  have hK : IsCompactOperator K := by
    refine isCompactOperator_of_finiteDimensional_range K ?_
    let c : S →ₗ[ℝ] (Fin L.r → ι → ℝ) :=
      LinearMap.pi fun i => (EW.marks.evCross i).toLinearMap ∘ₗ S.subtype
    have hker : LinearMap.ker c ≤ LinearMap.ker K.toLinearMap := by
      intro z hz
      have hc : (fun i => EW.marks.evCross i z.1) = 0 := by
        funext i
        exact congrFun (show c z = 0 from hz) i
      show FW.toFun (z.1, 0) = 0
      obtain ⟨η, hη⟩ := R.classTW.exists_rep (FW.toFun (z.1, 0))
      have h00 : R.relTW 0 0 := by
        have h := R.classTW.rel_smul 0 _ _ hη
        rwa [zero_smul, zero_smul] at h
      have h3 : IsFiniteTermImage L (fun i => EW.marks.evCross i z.1) 0
          (0 : TgtTuple L.data) := by
        rw [hc]
        refine ⟨fun a => Eventually.of_forall fun y => ?_,
          fun e => Eventually.of_forall fun _ => rfl⟩
        simp [LinearizedDatum.finiteTerms]
      exact eq_of_finiteTermImage L hD R hη h00 (FW.spec _ _ η hη) h3
    have : FiniteDimensional ℝ (S ⧸ LinearMap.ker c) :=
      (LinearMap.quotKerEquivRange c).symm.finiteDimensional
    have e : LinearMap.range K.toLinearMap =
        LinearMap.range ((LinearMap.ker c).liftQ K.toLinearMap hker) :=
      (Submodule.range_liftQ _ _ _).symm
    rw [e]
    infer_instance
  have h2 : fredholmCondition (R.opW.comp S.subtypeL + K) :=
    (CompactFredholm.Stability.proved.1 S R.XtW _ K h1 hK).1
  have h3 := (CompactFredholm.Stability.proved.2.1 S R.XtW L.E _
    (FW.toFun.comp (ContinuousLinearMap.inr ℝ R.XsW L.E)) h2).1
  have e : fullRow L R.opW S FW.toFun =
      (R.opW.comp S.subtypeL + K).coprod
        (FW.toFun.comp (ContinuousLinearMap.inr ℝ R.XsW L.E)) := by
    refine ContinuousLinearMap.ext fun z => ?_
    show R.opW z.1.1 + FW.toFun (z.1.1, z.2) =
      (R.opW z.1.1 + FW.toFun (z.1.1, 0)) + FW.toFun (0, z.2)
    rw [add_assoc, ← _root_.map_add, Prod.mk_add_mk, add_zero, zero_add]
  rw [e]
  exact h3

/-- The evaluations of the two rows are compatible with the vertical map of the sources. -/
theorem evaluations_compatible (R : ComparisonRealization L.data k δb δm) {I : Type}
    {n : I → RowNode L.data}
    (EO : RowEvaluations L R.XsOrd (ordRep L k δb δm R) (ordinaryTrace L.data) n)
    (EW : RowEvaluations L R.XsW (wRep L k δb δm R) (weightedTrace L.data) n) :
    (∀ i x, EW.plus i (R.incS x) = EO.plus i x) ∧
    (∀ i x, EW.minus i (R.incS x) = EO.minus i x) ∧
    (∀ j x, EW.marks.ev j (R.incS x) = EO.marks.ev j x) ∧
    ∀ i x, EW.marks.evCross i (R.incS x) = EO.marks.evCross i x := by
  have hval : ∀ (br : RowNodeBranch L.data) (u : OrdinaryTuple L.data) (v w : ι → ℝ),
      br.IsValue (ordinaryTrace L.data u).1 (ordinaryTrace L.data u).2 v →
      br.IsValue (weightedTrace L.data (incSrcRep L.data δb δm u)).1
        (weightedTrace L.data (incSrcRep L.data δb δm u)).2 w → w = v := by
    intro br u v w hv hw
    cases br with
    | core pt chart mem inCore =>
      have hv' : IsPointValue L.data.S u.1 chart pt v := hv
      have hw' : IsPointValue L.data.S u.1 chart pt w := hw
      exact pointValue_unique hw' hv'
    | bubbleEnd e notMain =>
      have hm : ordinaryEndModel L.data δb δm e = none :=
        Rows.Evaluations.ordinaryEndModel_bubble e notMain
      have hv' : v = u.2 e 0 := hv
      have hw' : w = (match ordinaryEndModel L.data δb δm e with
        | none => u.2 e 0
        | some _ => 0) := hw
      rw [hm] at hw'
      exact hw'.trans hv'.symm
  have hrep : ∀ x, ∃ u : OrdinaryTuple L.data, R.relSOrd x u ∧
      R.relSW (R.incS x) (incSrcRep L.data δb δm u) := fun x => by
    obtain ⟨u, hu⟩ := R.classSOrd.exists_rep x
    exact ⟨u, hu, R.incS_rep x u hu⟩
  refine ⟨fun i x => ?_, fun i x => ?_, fun j x => ?_, fun i x => ?_⟩
  · obtain ⟨u, hu, hw⟩ := hrep x
    exact hval (n i).plus u _ _ (EO.plus_spec i x u hu)
      (EW.plus_spec i (R.incS x) (incSrcRep L.data δb δm u) hw)
  · obtain ⟨u, hu, hw⟩ := hrep x
    exact hval (n i).minus u _ _ (EO.minus_spec i x u hu)
      (EW.minus_spec i (R.incS x) (incSrcRep L.data δb δm u) hw)
  · obtain ⟨u, hu, hw⟩ := hrep x
    have h1 : IsPointValue L.data.S u.1 (L.mark j).chart (L.mark j).pt
        (EW.marks.ev j (R.incS x)) :=
      EW.marks.eval j (R.incS x) u.1 ⟨incSrcRep L.data δb δm u, hw, rfl⟩
    have h2 : IsPointValue L.data.S u.1 (L.mark j).chart (L.mark j).pt (EO.marks.ev j x) :=
      EO.marks.eval j x u.1 ⟨u, hu, rfl⟩
    exact pointValue_unique h1 h2
  · obtain ⟨u, hu, hw⟩ := hrep x
    have h1 : IsPointValue L.data.S u.1 (L.crossing i).chart (L.crossing i).pt
        (EW.marks.evCross i (R.incS x)) :=
      EW.marks.evalCross i (R.incS x) u.1 ⟨incSrcRep L.data δb δm u, hw, rfl⟩
    have h2 : IsPointValue L.data.S u.1 (L.crossing i).chart (L.crossing i).pt
        (EO.marks.evCross i x) :=
      EO.marks.evalCross i x u.1 ⟨u, hu, rfl⟩
    exact pointValue_unique h1 h2

/-- A row which lifts into a Fredholm row along injective vertical maps is Fredholm. -/
theorem fredholm_of_lift {W Y V Z : Type} [NormedAddCommGroup W] [NormedSpace ℝ W]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y] [NormedAddCommGroup V] [NormedSpace ℝ V]
    [NormedAddCommGroup Z] [NormedSpace ℝ Z] (DO : W →L[ℝ] Y) (DW : V →L[ℝ] Z)
    (i : W →L[ℝ] V) (j : Y →L[ℝ] Z) (h : ∀ x, DW (i x) = j (DO x))
    (hi : Function.Injective i) (hj : Function.Injective j) (hDW : fredholmCondition DW)
    (lift : ∀ v, DW v ∈ Set.range j → v ∈ Set.range i) : fredholmCondition DO := by
  have hrange : Set.range DO = j ⁻¹' Set.range DW := by
    ext t
    constructor
    · rintro ⟨z, rfl⟩
      exact ⟨i z, h z⟩
    · rintro ⟨w, hw⟩
      obtain ⟨z, hz⟩ := lift w ⟨t, hw.symm⟩
      refine ⟨z, hj ?_⟩
      rw [← h z, hz, hw]
  refine ⟨?_, ?_, ?_⟩
  · rw [hrange]
    exact hDW.1.preimage j.continuous
  · have := hDW.2.1
    let f : LinearMap.ker DO.toLinearMap →ₗ[ℝ] LinearMap.ker DW.toLinearMap :=
      LinearMap.codRestrict _ (i.toLinearMap ∘ₗ (LinearMap.ker DO.toLinearMap).subtype)
        (fun z => by
          show DW (i z.1) = 0
          have h0 : DO z.1 = 0 := z.2
          rw [h, h0, _root_.map_zero])
    exact FiniteDimensional.of_injective f
      (fun a b hab => Subtype.ext (hi (congrArg Subtype.val hab)))
  · have := hDW.2.2
    let g : (Y ⧸ LinearMap.range DO.toLinearMap) →ₗ[ℝ] (Z ⧸ LinearMap.range DW.toLinearMap) :=
      (LinearMap.range DO.toLinearMap).mapQ _ j.toLinearMap (by
        rintro t ⟨z, rfl⟩
        exact ⟨i z, h z⟩)
    refine FiniteDimensional.of_injective g (LinearMap.ker_eq_bot.1 ?_)
    refine (Submodule.eq_bot_iff _).2 fun q hq => ?_
    obtain ⟨t, rfl⟩ := Submodule.Quotient.mk_surjective _ q
    have ht : j t ∈ LinearMap.range DW.toLinearMap := by
      have h0 := LinearMap.mem_ker.1 hq
      rwa [Submodule.mapQ_apply, Submodule.Quotient.mk_eq_zero] at h0
    have ht' : t ∈ Set.range DO := by
      rw [hrange]
      exact ht
    exact (Submodule.Quotient.mk_eq_zero _).2 ht'

/-- The finite dimensional terms of the two rows commute with the vertical maps. -/
theorem terms_compatible (hD : L.data.Admissible k δb δm)
    (R : ComparisonRealization L.data k δb δm)
    {crossO : Fin L.r → R.XsOrd →L[ℝ] (ι → ℝ)} {crossW : Fin L.r → R.XsW →L[ℝ] (ι → ℝ)}
    (FO : FiniteTermMap L R.relTOrd (incTgtRep L.data) crossO)
    (FW : FiniteTermMap L R.relTW (fun η => η) crossW)
    (hc : ∀ i x, crossW i (R.incS x) = crossO i x) (x : R.XsOrd) (b : L.E) :
    FW.toFun (R.incS x, b) = R.incT (FO.toFun (x, b)) := by
  obtain ⟨η, hη⟩ := R.classTOrd.exists_rep (FO.toFun (x, b))
  obtain ⟨η', hη'⟩ := R.classTW.exists_rep (FW.toFun (R.incS x, b))
  have h1 : IsFiniteTermImage L (fun i => crossO i x) b (incTgtRep L.data η) := FO.spec x b η hη
  have h2 : IsFiniteTermImage L (fun i => crossW i (R.incS x)) b η' := FW.spec _ _ η' hη'
  have e : (fun i => crossW i (R.incS x)) = fun i => crossO i x := funext fun i => hc i x
  rw [e] at h2
  exact eq_of_finiteTermImage L hD R hη' (R.incT_rep _ η hη) h2 h1

/-- The finite dimensional terms of the weighted row come from the ordinary target. -/
theorem terms_mem_range (hD : L.data.Admissible k δb δm)
    (R : ComparisonRealization L.data k δb δm)
    {crossW : Fin L.r → R.XsW →L[ℝ] (ι → ℝ)}
    (FW : FiniteTermMap L R.relTW (fun η => η) crossW) (y : R.XsW) (b : L.E) :
    FW.toFun (y, b) ∈ Set.range R.incT := by
  have hc : IsCoreForm L.data (L.finiteTerms (fun i => crossW i y) b) :=
    Rows.Evaluations.coreForm_finiteTerms L _ b
  obtain ⟨τ, hτ1, hτ2⟩ : ∃ τ : OrdinaryTuple L.data,
      τ.1 = L.finiteTerms (fun i => crossW i y) b ∧ τ.2 = 0 :=
    ⟨(L.finiteTerms (fun i => crossW i y) b, 0), rfl, rfl⟩
  have h0 := Rows.Evaluations.zero_mem_of_class R.classTOrd
  have hτ : τ ∈ ordinaryTgtSections L.data k δb δm := by
    refine ⟨?_, ?_, fun e => ?_⟩
    · rw [hτ1]
      exact Rows.Evaluations.coreForm_section hD hc (k - 1)
    · rw [hτ2]
      exact h0.2.1
    · have hinc : (incTgtRep L.data τ).2 = (incTgtRep L.data (0 : OrdinaryTuple L.data)).2 := by
        unfold incTgtRep
        simp only [hτ2]
        rfl
      filter_upwards [h0.2.2 e, ae_restrict_mem (L.data.endData e).isOpen_collar.measurableSet]
        with z hz hzc
      rw [hinc, hτ1]
      exact (hc.2.2 e z hzc).trans hz
  obtain ⟨t, ht⟩ := R.classTOrd.surj τ hτ
  obtain ⟨η', hη'⟩ := R.classTW.exists_rep (FW.toFun (y, b))
  have himg : IsFiniteTermImage L (fun i => crossW i y) b (incTgtRep L.data τ) := by
    refine ⟨fun a => Eventually.of_forall fun z => congrFun (congrFun hτ1 a) z,
      fun e => Eventually.of_forall fun z => ?_⟩
    have h2 : τ.2 e = 0 := congrFun hτ2 e
    unfold incTgtRep
    dsimp only
    rw [h2]
    generalize (L.data.endData e).spectral = sp
    cases sp with
    | bubble J A => simp [bubbleTargetPull]
    | main m => rfl
  exact ⟨t, (eq_of_finiteTermImage L hD R hη' (R.incT_rep t τ ht) (FW.spec _ _ η' hη') himg).symm⟩

/-- **Lemma B.5.2**: the two full rows are Fredholm and compared. -/
theorem proved : LinearizedPerturbationAnalysis →
    ∀ (ι : Type) [Fintype ι] [DecidableEq ι] (L : LinearizedDatum ι) (k : ℕ) (δb δm : ℝ),
      L.data.Admissible k δb δm → L.endDecay →
      ∀ R : ComparisonRealization L.data k δb δm, ConstrainedComparison L k δb δm R := by
  intro hL ι _ _ L k δb δm hD hdecay R I _ n EO EW FO FW
  have hlift : NodalLifting L k δb δm R := (hL ι L k δb δm hD hdecay R).2
  obtain ⟨hP, hM, hQ, hQc⟩ := evaluations_compatible L R EO EW
  have hFT := terms_compatible L hD R FO FW hQc
  have hFR := terms_mem_range L hD R FW
  have hfredW := weighted_row_fredholm L hD R EW FW
  have hfredO : fredholmCondition (fullRow L R.opOrd EO.subspace FO.toFun) := by
    have hiff : ∀ x, R.incS x ∈ EW.subspace ↔ x ∈ EO.subspace := by
      intro x
      rw [RowEvaluations.mem_subspace_iff, RowEvaluations.mem_subspace_iff]
      simp only [hP, hM, hQ]
    have hsub : ∀ x ∈ EO.subspace, R.incS x ∈ EW.subspace := fun x hx => (hiff x).2 hx
    refine fredholm_of_lift _ (fullRow L R.opW EW.subspace FW.toFun)
      (fullInclusion L R.incS EO.subspace EW.subspace hsub) R.incT (fun z => ?_)
      (fullInclusion_injective L R.incS EO.subspace EW.subspace hsub R.incS_injective)
      R.incT_injective hfredW (fun w hw => ?_)
    · show R.opW (R.incS z.1.1) + FW.toFun (R.incS z.1.1, z.2) =
        R.incT (R.opOrd z.1.1 + FO.toFun (z.1.1, z.2))
      rw [R.commute, hFT, _root_.map_add]
    · obtain ⟨t, ht⟩ := hw
      obtain ⟨t', ht'⟩ := hFR w.1.1 w.2
      have ht2 : R.opW w.1.1 + FW.toFun (w.1.1, w.2) = R.incT t := ht.symm
      have hop : R.opW w.1.1 ∈ Set.range R.incT := by
        refine ⟨t - t', ?_⟩
        rw [_root_.map_sub, ← ht2, ht']
        abel
      obtain ⟨x, hx⟩ := hlift w.1.1 hop
      have hmem : x ∈ EO.subspace := by
        refine (hiff x).1 ?_
        rw [hx]
        exact w.1.2
      exact ⟨(⟨x, hmem⟩, w.2), Prod.ext (Subtype.ext hx) rfl⟩
  exact comparison_of_geometric_inputs L R EO EW FO FW hP hM hQ hFT hFR hlift hfredO hfredW

end ImplicitAtlas.Impl.Full.XP.Completion.FredholmAnalysis.Rows.Comparison

end
