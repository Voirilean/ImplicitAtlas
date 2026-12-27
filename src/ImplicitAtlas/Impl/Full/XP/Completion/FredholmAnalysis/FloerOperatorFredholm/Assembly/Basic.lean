import ImplicitAtlas.Specs.Full.EL.FloerDerivative
import ImplicitAtlas.Impl.Full.XP.Completion.FredholmAnalysis.Rows.Basic
import ImplicitAtlas.Impl.Full.XP.Completion.FredholmAnalysis.FloerBridge.Basic
import ImplicitAtlas.Impl.Full.XP.Completion.FredholmAnalysis.FloerThickening.Bridge.Basic
import ImplicitAtlas.Impl.Full.XP.TerminalAnalysis.RecoveredFredholm.Elliptic.Cylindrical.FredholmTools.Basic

/-!
# Fredholmness of the linearized Floer operator from an EL04 cylindrical presentation

Given an admissible EL04 cylindrical elliptic presentation `D` of a Floer operator datum `x`
whose dictionary `d` matches the linearized Floer derivative with respect to a connection `C`,
any bounded linear realization `A : W →L[ℝ] Y` of the weak Floer derivative equations on
complete Floer source/target models satisfies `fredholmCondition A` (Pardon, arXiv:1309.2370v6,
C.11, C.13.4).

The proof conjugates the Lockhart–McOwen Fredholm realization `r.op : r.Xs →L[ℝ] r.Xt` from
`Rows.cylindrical` by the topological linear isomorphisms `r.Xs ≃L[ℝ] W` and `r.Xt ≃L[ℝ] Y`
from `FloerBridge.proved`, identifies `A` with this conjugate via `FloerThickening.Bridge.proved`
and `RealizesFloerDerivativeOn.weakImage_iff`, and transfers Fredholmness via
`FredholmTools.fredholmCondition_comp_continuousLinearEquiv`.
-/

noncomputable section

namespace ImplicitAtlas.Impl.Full.XP.Completion.FredholmAnalysis.FloerOperatorFredholm.Assembly

open MeasureTheory Set Filter Finset ImplicitAtlas.Full.EL ImplicitAtlas.Full.AN
open ImplicitAtlas.Impl.Full.XP.Completion.FredholmAnalysis.FloerBridge
open ImplicitAtlas.Impl.Full.XP.Completion.FredholmAnalysis.FloerModels
open ImplicitAtlas.Impl.Full.XP.TerminalAnalysis.RecoveredFredholm.FloerConnectionSection.Model
open ImplicitAtlas.Impl.Full.XP.TerminalAnalysis.RecoveredFredholm.Elliptic.Cylindrical
open scoped ENNReal Topology ContDiff Manifold Matrix

private theorem exists_src_corr
    {x : FloerOperatorDatum} {ι : Type} [Fintype ι] [DecidableEq ι]
    {D : CylindricalEllipticData ι} {δb : ℝ}
    (hA : D.Admissible x.raw.k δb x.raw.δ)
    (dict : FloerEL04Dictionary x.raw D)
    {W : Type} [NormedAddCommGroup W] [NormedSpace ℝ W]
    (ms : FloerSourceModel x W)
    {s : SrcTuple D} (hs : s ∈ srcSections D x.raw.k δb x.raw.δ) :
    ∃ ξ ∈ ms.choice.sourceCarrier, dict.SrcCorr δb x.raw.δ ξ s := by
  set δ : ℝ := x.raw.δ with hδ
  have h4 := four_le_order x
  have hk1 : 1 ≤ x.raw.k := le_trans (by norm_num) h4
  set fr : BridgeFrames dict :=
    { T := D.src
      smoothT := hA.smoothSrc
      P := dict.srcFrame
      smoothP := dict.smooth_srcFrame
      Fr := fun b => (dict.endSrc b).frame
      smoothFr := dict.smooth_endSrcFrame
      periodicFr := fun b => (dict.endSrc b).periodic_frame
      M := fun b => (endD dict b).srcFrame
      M_eq := fun _ => Or.inl rfl
      collar := fun b y hy v => dict.collar_src b y hy v
      compat := fun w => dict.src_compat (fun _ => w) (Eventually.of_forall fun _ => rfl) }
    with hfr
  obtain ⟨c, hct, hN1, -, -⟩ := exists_choice dict
  have hN : ∀ b, sig dict b ≤ c.cut := fun b => by linarith [hN1 b]
  have hE : ∀ e y, srcEndExpr D δb δ s e y =
      Real.exp (-(δ * (D.endData e).region.distance y)) • s.2.2 e y := by
    intro e y
    unfold srcEndExpr
    rw [hs.2.1 e (main_end e dict), weight_end dict, zero_add, neg_mul]
  have hcol : ∀ b, ∀ᵐ y ∂(volume.restrict (endD dict b).collar),
      s.1 (endD dict b).chartIdx ((endD dict b).change y) =
        (fr.M b y).mulVec (Real.exp (-(δ * (reg dict b).distance y)) •
          s.2.2 (dict.endIdx b) y) := by
    intro b
    filter_upwards [hs.2.2.2 (dict.endIdx b)] with y hy
    rw [hE] at hy
    exact hy
  obtain ⟨ξ, hξp, hξl, hξt, hcore, hend⟩ := section_of_tuple fr hA hk1 (δ := δ) (N := c.cut)
    hN dict.endSrc (fun _ _ => rfl) s.1 hs.1.1 hs.1.2
    (fun b => s.2.2 (dict.endIdx b)) (fun b i => hs.2.2.1 (dict.endIdx b) i) hcol
  have hmemc : ξ ∈ alongSet x c x.raw.k := by
    refine ⟨Eventually.of_forall fun y => hξp y, hξl, fun b => ?_⟩
    rw [hct]
    exact hξt b
  refine ⟨ξ, alongSet_change c ms.choice _ h4 le_rfl hmemc, fun a => ?_, fun b => ?_⟩
  · filter_upwards [hcore a] with z hz
    show s.1 a z = (dict.srcFrame a z).symm (ξ (dict.lift a z))
    rw [hz]
    exact ((dict.srcFrame a z).symm_apply_apply _).symm
  · filter_upwards [hend b] with y hy
    rw [hE]
    show _ = ((dict.endSrc b).frame y).symm (ξ y)
    rw [hy]
    exact (((dict.endSrc b).frame y).symm_apply_apply _).symm

private theorem exists_tgt_corr
    {x : FloerOperatorDatum} {ι : Type} [Fintype ι] [DecidableEq ι]
    {D : CylindricalEllipticData ι} {δb : ℝ}
    (hA : D.Admissible x.raw.k δb x.raw.δ)
    (dict : FloerEL04Dictionary x.raw D)
    {Y : Type} [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    (mt : FloerTargetModel x Y)
    {η : TgtTuple D} (hη : η ∈ tgtSections D x.raw.k δb x.raw.δ) :
    ∃ ζ ∈ mt.choice.targetCarrier, dict.TgtCorr ζ η := by
  set δ : ℝ := x.raw.δ with hδ
  have h4 := four_le_pred_order x
  have hmk : x.raw.k - 1 ≤ x.raw.k := Nat.sub_le _ _
  have hk1 : 1 ≤ x.raw.k - 1 := le_trans (by norm_num) h4
  set S := targetSpace mt.choice with hS
  set fr : BridgeFrames dict :=
    { T := D.tgt
      smoothT := hA.smoothTgt
      P := dict.tgtFrame
      smoothP := dict.smooth_tgtFrame
      Fr := fun b => (dict.endTgt b).frame
      smoothFr := dict.smooth_endTgtFrame
      periodicFr := fun b => (dict.endTgt b).periodic_frame
      M := fun b => (endD dict b).tgtFrame
      M_eq := fun _ => Or.inr rfl
      collar := fun b y hy v => dict.collar_tgt b y hy v
      compat := fun w => by
        have hp : Function.Periodic (fun _ : PlaneCoord => w) (planeDir 0) := fun _ => rfl
        have h := dict.tgt_compat (antiForm x fun _ => w)
          (Eventually.of_forall fun y => antiForm_periodic hp y) (antiForm_antilinear _)
        have e : (fun a y => (dict.tgtFrame a y).symm
              (antiForm x (fun _ => w) (dict.lift a y) (planeDir 0))) =
            fun a y => (dict.tgtFrame a y).symm w := by
          funext a y
          rw [antiForm_zero]
        rwa [e] at h }
    with hfr
  obtain ⟨c, hct, hN1, hJp, hJm⟩ := exists_choice dict
  have hN : ∀ b, sig dict b ≤ c.cut := fun b => by linarith [hN1 b]
  have hwt : ∀ e y, tgtWeighted D δb δ η e y =
      Real.exp (δ * (D.endData e).region.distance y) • η.2 e y := by
    intro e y
    unfold tgtWeighted
    rw [weight_end dict]
  have hcancel : ∀ (t : ℝ) (v : ι → ℝ), Real.exp (-t) • Real.exp t • v = v := by
    intro t v
    rw [smul_smul, ← Real.exp_add, neg_add_cancel, Real.exp_zero, one_smul]
  have hcol : ∀ b, ∀ᵐ y ∂(volume.restrict (endD dict b).collar),
      η.1 (endD dict b).chartIdx ((endD dict b).change y) =
        (fr.M b y).mulVec (Real.exp (-(δ * (reg dict b).distance y)) •
          tgtWeighted D δb δ η (dict.endIdx b) y) := by
    intro b
    filter_upwards [hη.2.2 (dict.endIdx b)] with y hy
    rw [hwt]
    refine hy.trans (congrArg _ ?_)
    exact (hcancel _ _).symm
  obtain ⟨ξ, hξp, hξl, hξt, hcore, hend⟩ := section_of_tuple fr hA (m := x.raw.k - 1) hk1
    (δ := δ) (N := c.cut) hN dict.endTgt (fun _ _ => rfl) η.1 hη.1.1 hη.1.2
    (fun b => tgtWeighted D δb δ η (dict.endIdx b))
    (fun b i => hη.2.1 (dict.endIdx b) i) hcol
  have hin : ∀ (b : Bool) (y : PlaneCoord), c.cut - 1 / 2 ≤ y 1 →
      x.raw.map.outward b y ∈ (c.tube b).image (y 0 : FloerTime) := by
    intro b y hy
    have hs : reflectAt b y ∈ (reg dict b).strip := by
      rw [mem_strip, reflect_reflect]
      linarith [hN1 b]
    have h := dict.inTube b _ hs
    rw [liftMap_reflect, reflectAt_apply_zero] at h
    rw [hct]
    exact h
  have htl : ∀ b, IsFloerTail (x.raw.k - 1) x.raw.δ c.cut
      (x.raw.tubeExpr b (c.tube b) ξ) := by
    intro b
    rw [hct]
    exact hξt b
  have h0 : ξ ∈ alongSet x c (x.raw.k - 1) :=
    ⟨Eventually.of_forall fun y => hξp y, hξl, htl⟩
  have h1 : jField x.raw ξ ∈ alongSet x c (x.raw.k - 1) :=
    ⟨Eventually.of_forall fun y => jField_periodic x.raw hξp y,
      jField_local x h4 hmk ξ hξl,
      fun b => jField_tail x c h4 hmk hJp hJm hin ξ hξp hξl b (htl b)⟩
  have hζc : antiForm x ξ ∈ c.targetCarrier := by
    refine mem_targetCarrier_iff.2 ⟨Eventually.of_forall fun y => antiForm_periodic hξp y,
      antiForm_antilinear ξ, fun d => ?_⟩
    show component x d (antiForm x ξ) ∈ alongSet x c (x.raw.k - 1)
    fin_cases d
    · have e : component x 0 (antiForm x ξ) = ξ := funext fun y => antiForm_zero ξ y
      show component x 0 (antiForm x ξ) ∈ _
      rw [e]
      exact h0
    · have e : component x 1 (antiForm x ξ) = jField x.raw ξ :=
        funext fun y => antiForm_one ξ y
      show component x 1 (antiForm x ξ) ∈ _
      rw [e]
      exact h1
  have hζS : antiForm x ξ ∈ mt.choice.targetCarrier := by
    have hmem : antiForm x ξ ∈ (targetSpace mt.choice).sub := by
      rw [targetSpace_sub mt.choice c]
      exact hζc
    exact hmem
  refine ⟨antiForm x ξ, hζS, fun a => ?_, fun b => ?_⟩
  · filter_upwards [hcore a] with z hz
    rw [antiForm_zero, hz]
    exact ((dict.tgtFrame a z).symm_apply_apply _).symm
  · filter_upwards [hend b] with y hy
    rw [antiForm_zero, hy]
    refine Eq.trans ?_ (((dict.endTgt b).frame y).symm_apply_apply _).symm
    show _ = Real.exp (-(δ * (reg dict b).distance y)) • tgtWeighted D δb δ η (dict.endIdx b) y
    rw [hwt]
    exact (hcancel _ _).symm

attribute [local instance] CylindricalFredholmRealization.normedS
  CylindricalFredholmRealization.spaceS CylindricalFredholmRealization.completeS
  CylindricalFredholmRealization.normedT CylindricalFredholmRealization.spaceT
  CylindricalFredholmRealization.completeT

theorem proved :
    ∀ (x : FloerOperatorDatum) (ι : Type) [Fintype ι] [DecidableEq ι]
      (D : CylindricalEllipticData ι) (d : FloerEL04Dictionary x.raw D) (δb : ℝ),
      D.Admissible x.raw.k δb x.raw.δ →
      ∀ (C : FloerConnectionData x.raw), d.MatchesDerivative C →
      ∀ (W Y : Type)
        [NormedAddCommGroup W] [NormedSpace ℝ W] [CompleteSpace W]
        [NormedAddCommGroup Y] [NormedSpace ℝ Y] [CompleteSpace Y]
        (ms : FloerSourceModel x W) (mt : FloerTargetModel x Y) (A : W →L[ℝ] Y),
        RealizesFloerDerivativeOn ms mt A → fredholmCondition A := by
  intro x ι _ _ D d δb ha C hc W Y _ _ _ _ _ _ ms mt A hA
  obtain ⟨r⟩ := Rows.cylindrical ι D x.raw.k δb x.raw.δ ha
  obtain ⟨⟨es, hes, _⟩, ⟨et, het, _⟩⟩ := FloerBridge.proved x ι D d δb ha r W Y ms mt
  have hA_eq : A = (et : r.Xt →L[ℝ] Y).comp (r.op.comp (es.symm : W →L[ℝ] r.Xs)) := by
    ext w
    set u : r.Xs := es.symm w with hu
    obtain ⟨s, hs⟩ := r.isRealizationS.exists_rep u
    obtain ⟨t, ht⟩ := r.isRealizationT.exists_rep (r.op u)
    have hs_mem := r.isRealizationS.rep_mem u s hs
    have ht_mem := r.isRealizationT.rep_mem (r.op u) t ht
    have hweak : IsWeakImage D δb x.raw.δ s t := r.realizes u s t hs ht
    obtain ⟨ξ, hξc, hξs⟩ := exists_src_corr ha d ms hs_mem
    obtain ⟨ζ, hζc, hζt⟩ := exists_tgt_corr ha d mt ht_mem
    have hms_rel : ms.rel w ξ := by
      have h := hes u s ξ hs hξs hξc
      rwa [hu, es.apply_symm_apply] at h
    have hmt_et : mt.rel (et (r.op u)) ζ := het (r.op u) t ζ ht hζt hζc
    have hmt_A : mt.rel (A w) ζ :=
      (hA.weakImage_iff FloerThickening.Bridge.proved ha hc hms_rel hζc hs_mem ht_mem hξs hζt).mp
        hweak
    exact mt.rel_injective hmt_A hmt_et
  rw [hA_eq]
  exact FredholmTools.fredholmCondition_comp_continuousLinearEquiv r.op r.fredholm es.symm et

end ImplicitAtlas.Impl.Full.XP.Completion.FredholmAnalysis.FloerOperatorFredholm.Assembly

end
