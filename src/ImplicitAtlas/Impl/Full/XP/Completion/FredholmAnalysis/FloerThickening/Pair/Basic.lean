import ImplicitAtlas.Specs.Full.EL.FloerThickeningDerivative
import ImplicitAtlas.Impl.Full.XP.Completion.FredholmAnalysis.Rows.Basic
import ImplicitAtlas.Impl.Full.XP.Completion.FredholmAnalysis.FloerThickening.Spatial.Basic
import ImplicitAtlas.Impl.Full.XP.Completion.FredholmAnalysis.CompactFredholm.Stability.Proof

/-!
# The thickened operator pair

Pardon, arXiv:1309.2370v6, C.11 and (C.13.10–11).  A model exists: the weighted rows, the point
evaluations, the finite dimensional terms and the zeroth order multiplier.  For every model the
multiplier is determined by its values, hence compact; the finite terms have finite rank; the
holomorphic operator is the constrained row extended by the obstruction space, and every
operator on the line to the thickened one differs from it by a compact operator.
-/

noncomputable section

namespace ImplicitAtlas.Impl.Full.XP.Completion.FredholmAnalysis.FloerThickening.Pair

set_option synthInstance.maxHeartbeats 200000

open MeasureTheory Set ImplicitAtlas.Full.EL ImplicitAtlas.Full.AN
open ImplicitAtlas.Impl.Full.XP.Completion.FredholmAnalysis

variable {ι : Type} [Fintype ι] [DecidableEq ι]

theorem contDiff_bubbleParam (dir : EndDirection) (N : ℝ) (m : ℕ∞) :
    ContDiff ℝ m (bubbleParam dir N) := by
  have h0 : ContDiff ℝ m (fun y : PlaneCoord => y 0) :=
    (EuclideanSpace.proj (0 : Fin 2) : PlaneCoord →L[ℝ] ℝ).contDiff
  have h1 : ContDiff ℝ m (fun y : PlaneCoord => y 1) :=
    (EuclideanSpace.proj (1 : Fin 2) : PlaneCoord →L[ℝ] ℝ).contDiff
  have hd : ContDiff ℝ m (fun y : PlaneCoord => (dir.region N).distance y) := by
    cases dir with
    | positive => exact h1.sub contDiff_const
    | negative => exact contDiff_const.sub h1
  have hr : ContDiff ℝ m (fun y : PlaneCoord => Real.exp (-(dir.region N).distance y)) :=
    hd.neg.exp
  have hθ : ContDiff ℝ m (fun y : PlaneCoord => -dir.outwardSign * (2 * Real.pi) * y 0) :=
    contDiff_const.mul h0
  refine (EuclideanSpace.equiv (Fin 2) ℝ).symm.contDiff.comp (contDiff_pi.2 fun i => ?_)
  fin_cases i
  · exact hr.mul hθ.cos
  · exact hr.mul hθ.sin

/-- A bubble end of a linearized datum has a disc operator in the sense of jets. -/
theorem disc_extension (L : LinearizedDatum ι) (e : L.data.E) :
    ∃ discOp : ChartFirstOrder ι, (L.data.endData e).HasBubbleDiscOperator discOp := by
  unfold CylindricalEnd.HasBubbleDiscOperator
  cases hsp : (L.data.endData e).spectral with
  | main m => exact ⟨(L.data.endData e).op, trivial⟩
  | bubble J A =>
    obtain ⟨P, B, hP, -, -, hu⟩ := (L.ends e).filled J A hsp
    refine ⟨P, hP, fun y hy v dv => ?_⟩
    set p := bubbleParam (L.data.endData e).direction (L.data.endData e).start y with hp
    set ℓ : PlaneCoord →L[ℝ] (ι → ℝ) :=
      ∑ j : Fin 2, (EuclideanSpace.proj j : PlaneCoord →L[ℝ] ℝ).smulRight (dv j) with hℓ
    set u : PlaneCoord → ι → ℝ := fun z => v + ℓ (z - p) with hudef
    have hsm : ∀ m : ℕ, ContDiffOn ℝ m u bubbleDisc := fun m =>
      (contDiff_const.add (ℓ.contDiff.comp (contDiff_id.sub contDiff_const))).contDiffOn
    have hup : u p = v := by simp [hudef]
    have hfu : ∀ z, HasFDerivAt u ℓ z := fun z => by
      have h := ℓ.hasFDerivAt.comp z ((hasFDerivAt_id z).sub_const p)
      exact h.const_add v
    have hℓj : ∀ w : PlaneCoord, ℓ w = ∑ j : Fin 2, w j • dv j := fun w => by
      rw [hℓ, ContinuousLinearMap.sum_apply]
      rfl
    have hℓd : ∀ d : Fin 2, ℓ (planeDir d) = dv d := fun d => by
      rw [hℓj]
      fin_cases d <;> simp [Fin.sum_univ_two, planeDir]
    have hpar : DifferentiableAt ℝ
        (bubbleParam (L.data.endData e).direction (L.data.endData e).start) y :=
      (contDiff_bubbleParam _ _ 1).differentiable le_rfl y
    have h := hu u hsm y hy
    have hl : (L.data.endData e).op.applySmooth
          (u ∘ bubbleParam (L.data.endData e).direction (L.data.endData e).start) y =
        (L.data.endData e).op.onJet y v (cylinderJet (L.data.endData e) y dv) := by
      unfold ChartFirstOrder.applySmooth
      have hfd : fderiv ℝ (u ∘ bubbleParam (L.data.endData e).direction
            (L.data.endData e).start) y =
          ℓ.comp (fderiv ℝ (bubbleParam (L.data.endData e).direction
            (L.data.endData e).start) y) :=
        ((hfu _).comp y hpar.hasFDerivAt).fderiv
      rw [show (u ∘ bubbleParam (L.data.endData e).direction (L.data.endData e).start) y = v
        from hup, hfd]
      exact congrArg ((L.data.endData e).op.onJet y v) (funext fun d => hℓj _)
    have hr : bubbleTargetPull (L.data.endData e).direction (L.data.endData e).start J
          (P.applySmooth u) y =
        bubbleTargetPull (L.data.endData e).direction (L.data.endData e).start J
          (fun _ => P.onJet p v dv) y := by
      have ha : P.applySmooth u p = P.onJet p v dv := by
        unfold ChartFirstOrder.applySmooth
        rw [hup, (hfu p).fderiv]
        exact congrArg (P.onJet p v) (funext hℓd)
      unfold bubbleTargetPull
      simp only [← hp, ha]
    rw [← hl, ← hr]
    exact h

variable (L : LinearizedDatum ι) {k : ℕ} {δb δm : ℝ}

/-- The finite dimensional terms have finite rank. -/
theorem finite_range (hD : L.data.Admissible k δb δm)
    (R : ComparisonRealization L.data k δb δm) {cross : Fin L.r → R.XsW →L[ℝ] (ι → ℝ)}
    (FW : FiniteTermMap L R.relTW (fun η => η) cross) :
    FiniteDimensional ℝ (LinearMap.range FW.toFun.toLinearMap) := by
  let c : R.XsW × L.E →ₗ[ℝ] (Fin L.r → ι → ℝ) × L.E :=
    (LinearMap.pi fun i => (cross i).toLinearMap ∘ₗ LinearMap.fst ℝ R.XsW L.E).prod
      (LinearMap.snd ℝ R.XsW L.E)
  have hker : LinearMap.ker c ≤ LinearMap.ker FW.toFun.toLinearMap := by
    intro z hz
    have hz' : c z = 0 := hz
    have hc : (fun i => cross i z.1) = 0 := funext fun i =>
      congrFun (congrArg Prod.fst hz') i
    have hb : z.2 = 0 := congrArg Prod.snd hz'
    show FW.toFun z = 0
    obtain ⟨η, hη⟩ := R.classTW.exists_rep (FW.toFun (z.1, z.2))
    have h00 : R.relTW 0 0 := by
      have h := R.classTW.rel_smul 0 _ _ hη
      rwa [zero_smul, zero_smul] at h
    have h3 : IsFiniteTermImage L (fun i => cross i z.1) z.2 (0 : TgtTuple L.data) := by
      rw [hc, hb]
      refine ⟨fun a => Filter.Eventually.of_forall fun y => ?_,
        fun e => Filter.Eventually.of_forall fun _ => rfl⟩
      simp [LinearizedDatum.finiteTerms]
    exact Rows.Comparison.eq_of_finiteTermImage L hD R hη h00 (FW.spec _ _ η hη) h3
  have : FiniteDimensional ℝ ((R.XsW × L.E) ⧸ LinearMap.ker c) :=
    (LinearMap.quotKerEquivRange c).symm.finiteDimensional
  have e : LinearMap.range FW.toFun.toLinearMap =
      LinearMap.range ((LinearMap.ker c).liftQ FW.toFun.toLinearMap hker) :=
    (Submodule.range_liftQ _ _ _).symm
  rw [e]
  infer_instance

/-- The index does not change under a linear change of the source variables. -/
theorem index_precomp {V W Y : Type} [NormedAddCommGroup V] [NormedSpace ℝ V]
    [NormedAddCommGroup W] [NormedSpace ℝ W] [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    (T : W →L[ℝ] Y) (e : V ≃L[ℝ] W) :
    operatorIndex (T.comp (e : V →L[ℝ] W)) = operatorIndex T := by
  have hr : LinearMap.range (T.comp (e : V →L[ℝ] W)).toLinearMap =
      LinearMap.range T.toLinearMap := by
    refine le_antisymm (fun y hy => ?_) (fun y hy => ?_)
    · obtain ⟨x, rfl⟩ := hy
      exact ⟨e x, rfl⟩
    · obtain ⟨x, rfl⟩ := hy
      refine ⟨e.symm x, ?_⟩
      show T (e (e.symm x)) = T x
      rw [e.apply_symm_apply]
  have hk : LinearMap.ker (T.comp (e : V →L[ℝ] W)).toLinearMap =
      (LinearMap.ker T.toLinearMap).map (e.symm.toLinearEquiv : W →ₗ[ℝ] V) := by
    ext x
    constructor
    · intro hx
      exact ⟨e x, hx, e.symm_apply_apply x⟩
    · rintro ⟨w, hw, rfl⟩
      show T (e (e.symm w)) = 0
      rw [e.apply_symm_apply]
      exact hw
  unfold operatorIndex
  rw [hk, LinearEquiv.finrank_map_eq, hr]

/-- The constrained row extended by the obstruction space. -/
theorem hol_fredholm (hD : L.data.Admissible k δb δm) {g : Thickening.ChartData L} {b : ℕ}
    {n : Fin b → RowNode L.data} (M : ThickeningModel g k δb δm n) :
    fredholmCondition M.hol ∧
      operatorIndex M.hol =
        operatorIndex (M.R.opW.comp (RowEvaluations.subspace L M.ev).subtypeL) +
          (Module.finrank ℝ L.E : ℤ) := by
  obtain ⟨hScl, hSfin⟩ := Rows.Comparison.subspace_closed_finiteCodim L M.ev
  have : CompleteSpace (RowEvaluations.subspace L M.ev) := hScl.completeSpace_coe
  set A : M.W →L[ℝ] M.R.XtW := M.R.opW.comp (RowEvaluations.subspace L M.ev).subtypeL with hA
  have h1 : fredholmCondition A :=
    (CompactFredholm.Stability.proved.2.2 M.R.XsW M.R.XtW M.R.opW _ hScl hSfin
      (Rows.Comparison.opW_fredholm L hD M.R)).1
  have h2 := CompactFredholm.Stability.proved.2.1 M.W M.R.XtW L.E A 0 h1
  set c : (L.E × M.W) ≃L[ℝ] (M.W × L.E) := ContinuousLinearEquiv.prodComm ℝ L.E M.W with hc
  have e : M.hol = (A.coprod (0 : L.E →L[ℝ] M.R.XtW)).comp
      (c : (L.E × M.W) →L[ℝ] (M.W × L.E)) := by
    refine ContinuousLinearMap.ext fun z => ?_
    show M.R.opW z.2.val = M.R.opW z.2.val + 0
    rw [add_zero]
  refine ⟨?_, ?_⟩
  · rw [e]
    exact ImplicitAtlas.Impl.Full.XP.TerminalAnalysis.RecoveredFredholm.Elliptic.Cylindrical.FredholmTools.fredholmCondition_comp_continuousLinearEquiv
      (A.coprod (0 : L.E →L[ℝ] M.R.XtW)) h2.1 c (ContinuousLinearEquiv.refl ℝ M.R.XtW)
  · rw [e, index_precomp]
    exact h2.2

/-- **The thickened operator pair** (C.11, C.13.10–11). -/
theorem proved :
    ∀ (ι : Type) [Fintype ι] [DecidableEq ι] (L : LinearizedDatum ι)
      (g : Thickening.ChartData L) (k : ℕ) (δb δm : ℝ) (b : ℕ)
      (n : Fin b → RowNode L.data),
      L.data.Admissible k δb δm → g.Legal → g.Nodal n →
        (∃ (M : ThickeningModel g k δb δm n) (D Dhol : L.E × M.W →L[ℝ] M.R.XtW),
          IsThickenedFloerPair M D Dhol) ∧
        ∀ (M : ThickeningModel g k δb δm n) (D Dhol : L.E × M.W →L[ℝ] M.R.XtW),
          IsThickenedFloerPair M D Dhol →
            FiniteDimensional ℝ ↥(LinearMap.range M.finite.toLinearMap) ∧
            IsCompactOperator M.spatial ∧ IsCompactOperator (D - Dhol) ∧
            fredholmCondition Dhol ∧ fredholmCondition D ∧
            operatorIndex D = operatorIndex Dhol ∧
            operatorIndex Dhol =
              operatorIndex (M.R.opW.comp (RowEvaluations.subspace L M.ev).subtypeL) +
                (Module.finrank ℝ L.E : ℤ) ∧
            ∀ t ∈ Set.Icc (0 : ℝ) 1,
              fredholmCondition (M.path t) ∧ operatorIndex (M.path t) = operatorIndex Dhol := by
  intro ι _ _ L g k δb δm b n hD hg hn
  refine ⟨?_, ?_⟩
  · obtain ⟨R⟩ := Rows.Inclusion.proved Rows.Pullback.proved ι L.data k δb δm hD
      (disc_extension L)
    have hmark := fun p (hp : p.pt ∈ L.data.coreSurf) =>
      Rows.Evaluations.weighted_point R hD (MarkedPoint.chart p) (MarkedPoint.pt p)
        (MarkedPoint.mem p) hp
    choose ev hev using fun j => hmark (L.mark j) (L.mark_mem_core j)
    choose evc hevc using fun i => hmark (L.crossing i) (L.crossing_mem_core i)
    choose plus hplus using fun i => Rows.Evaluations.weighted_node R hD (n i).plus
    choose minus hminus using fun i => Rows.Evaluations.weighted_node R hD (n i).minus
    obtain ⟨W⟩ : Nonempty (RowEvaluations L R.XsW (wRep L k δb δm R)
        (weightedTrace L.data) n) := by
      refine ⟨{ marks := { ev := ev, eval := ?_, evCross := evc, evalCross := ?_ },
                plus := plus, minus := minus, plus_spec := hplus, minus_spec := hminus }⟩
      · rintro j x s ⟨u, hu, rfl⟩
        exact hev j x u hu
      · rintro i x s ⟨u, hu, rfl⟩
        exact hevc i x u hu
    obtain ⟨F⟩ := Rows.Evaluations.weighted_terms L hD R W.marks.evCross
    obtain ⟨S, -, hS⟩ := Spatial.proved ι L g k δb δm hD hg R
    let M : ThickeningModel g k δb δm n := ⟨R, W, F, S, hS⟩
    exact ⟨M, M.path 1, M.hol, hg, hn, rfl, rfl⟩
  · intro M D Dhol h
    have hfin : FiniteDimensional ℝ ↥(LinearMap.range M.finite.toLinearMap) := by
      have := finite_range L hD M.R M.fin
      have hle : LinearMap.range M.finite.toLinearMap ≤
          LinearMap.range M.fin.toFun.toLinearMap := by
        rintro _ ⟨z, rfl⟩
        exact ⟨_, rfl⟩
      exact Submodule.finiteDimensional_of_le hle
    have hspat : IsCompactOperator M.spatial := by
      obtain ⟨S, hSc, hS⟩ := Spatial.proved ι L g k δb δm hD hg M.R
      have e : M.spatial = S := by
        refine ContinuousLinearMap.ext fun w => ?_
        obtain ⟨s, hs⟩ := M.R.classSW.exists_rep w
        obtain ⟨η, hη⟩ := M.R.classTW.exists_rep (M.spatial w)
        obtain ⟨η', hη'⟩ := M.R.classTW.exists_rep (S w)
        have h1 := M.spec w s η hs hη
        have h2 := hS w s η' hs hη'
        have hd := M.R.classTW.rel_add _ _ _ _ hη (M.R.classTW.rel_smul (-1) _ _ hη')
        have h0 : tgtNorm L.data k δb δm (η + (-1 : ℝ) • η') = 0 := by
          refine ImplicitAtlas.Impl.Full.EL.CylindricalFredholm.Bounded.tgtNorm_eq_zero_of_ae hD (fun a => ?_) (fun e => ?_)
          · filter_upwards [h1.1 a, h2.1 a] with y e1 e2
            show η.1 a y + (-1 : ℝ) • η'.1 a y = 0
            rw [e1, e2, neg_one_smul, add_neg_cancel]
          · filter_upwards [h1.2 e, h2.2 e] with y e1 e2
            show η.2 e y + (-1 : ℝ) • η'.2 e y = 0
            rw [e1, e2, smul_zero, add_zero]
        have hz : M.spatial w + (-1 : ℝ) • S w = 0 := by
          rw [← norm_eq_zero, M.R.classTW.norm_rep _ _ hd, h0]
        rwa [neg_one_smul, ← sub_eq_add_neg, sub_eq_zero] at hz
      rw [e]
      exact hSc
    have hfc : IsCompactOperator M.finite := by
      have := hfin
      exact ImplicitAtlas.Impl.Full.XP.TerminalAnalysis.RecoveredFredholm.Elliptic.Cylindrical.FredholmTools.isCompactOperator_of_finiteDimensional_range
        M.finite hfin
    have hchange : IsCompactOperator M.change :=
      (hspat.comp_clm M.vec).add hfc
    have hdiff : D - Dhol = M.change := h.difference
    obtain ⟨hF, hI⟩ := hol_fredholm L hD M
    have hDh : Dhol = M.hol := h.2.2.2
    have : CompleteSpace L.E := FiniteDimensional.complete ℝ L.E
    have : CompleteSpace M.W :=
      (Rows.Comparison.subspace_closed_finiteCodim L M.ev).1.completeSpace_coe
    have hpath : ∀ t : ℝ, fredholmCondition (M.path t) ∧
        operatorIndex (M.path t) = operatorIndex M.hol := fun t =>
      CompactFredholm.Stability.compact_stable M.hol (t • M.change) hF (hchange.smul t)
    have hD1 : D = M.path 1 := h.2.2.1
    refine ⟨hfin, hspat, hdiff ▸ hchange, hDh ▸ hF, hD1 ▸ (hpath 1).1, ?_, hDh ▸ hI,
      fun t _ => hDh ▸ hpath t⟩
    rw [hD1, hDh]
    exact (hpath 1).2

end ImplicitAtlas.Impl.Full.XP.Completion.FredholmAnalysis.FloerThickening.Pair

end
