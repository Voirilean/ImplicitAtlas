import ImplicitAtlas.Impl.Full.GW.NodalIndexTransfer.Bump

/-! Transfer from the core representatives of a Sobolev realization to the
specified evaluation charts. No pointwise equality of a.e. classes is assumed. -/

noncomputable section
namespace ImplicitAtlas.Full.GW.NodalIndex

open ImplicitAtlas.Full.EL
open ImplicitAtlas.Impl.Full.XP.TerminalAnalysis.RecoveredFredholm
open Elliptic.Normalization
open MeasureTheory Set

variable {Surf A ι : Type} [Fintype A] [Fintype ι] [DecidableEq ι]
  (B : CompactNormalizedBundle Surf A ι)
  {k : ℕ} {W : Type} [NormedAddCommGroup W] [NormedSpace ℝ W]
  (RW : SobolevRealization B.S B.T k 2 W)

theorem realize_bump (a : A) (f : PlaneCoord → ℝ) (v : ι → ℝ)
    (hf : IsChartTestFunction (B.S.chart a).target f) :
    ∃ w : W, ∀ (b : A) (z : Surf) (e : W →L[ℝ] (ι → ℝ)),
      IsPointEvaluation B.S RW.sec b z e.toLinearMap →
        e w = bumpValue B a f v b z := by
  letI := gluedTopology B.S
  have hs := smoothNormalizedAtlas_glued B.S B.hasOpenOverlaps B.smoothAtlas B.T B.smoothT
  obtain ⟨w, hw⟩ := RW.surj _ (bumpSection_mem B a f v hf k)
  refine ⟨w, fun b z e he => ?_⟩
  obtain ⟨c, hc, hz⟩ := B.S.core_cover z
  have hv : IsPointValue B.S (RW.sec w) c z (bumpValue B a f v c z) := by
    have hsub : B.S.core c ⊆ (B.S.chart c).target :=
      subset_closure.trans (B.S.relCompact_core c).2
    refine ⟨hc, bumpSection B a f v c, B.S.core c, B.S.isOpen_core c, hz, hsub,
      ?_, hw c, ?_⟩
    · exact continuousOn_pi.mpr fun i =>
        (bumpSection_smooth B a f v hf c i 0).continuousOn.mono hsub
    · unfold bumpSection
      rw [(B.S.chart c).left_inv hc]
  have hb := (he w).1
  rw [bumpValue_change B a f v c b z hc hb]
  exact pointValue_unique (he w)
    (SectionPoint.pointValue_change B.S B.T hs (RW.mem w).1 c b z _ hv hb)

/-- Prescribe one value while vanishing at every other point of a finite set. -/
theorem isolate_value (F : Set Surf) (hF : F.Finite)
    (a : A) (x : Surf) (e : W →L[ℝ] (ι → ℝ))
    (he : IsPointEvaluation B.S RW.sec a x e.toLinearMap) (v : ι → ℝ) :
    ∃ w : W, e w = v ∧ ∀ (b : A) (z : Surf) (d : W →L[ℝ] (ι → ℝ)),
      IsPointEvaluation B.S RW.sec b z d.toLinearMap → z ∈ F → z ≠ x → d w = 0 := by
  letI := gluedTopology B.S
  haveI := t2Space_glued B.S B.hasOpenOverlaps B.smoothAtlas B.separatedAtlas
  let O := (B.S.chart a).target ∩ (B.S.chart a).symm ⁻¹' (F \ {x})ᶜ
  have hO : IsOpen O := (continuousOn_chart_symm B.S a).isOpen_inter_preimage
    (B.S.isOpen_target a) (show (F \ {x}).Finite from hF.diff).isClosed.isOpen_compl
  have hx := (he 0).1
  have hm : B.S.chart a x ∈ O := by
    refine ⟨(B.S.chart a).map_source hx, ?_⟩
    show (B.S.chart a).symm (B.S.chart a x) ∈ (F \ {x})ᶜ
    rw [(B.S.chart a).left_inv hx]
    exact fun h => h.2 rfl
  obtain ⟨f, hf, U, _, hU, h1⟩ := Elliptic.Local.Regularity.Bootstrap.exists_cutoff
    (isCompact_singleton (x := B.S.chart a x)) hO (singleton_subset_iff.mpr hm)
  obtain ⟨w, hw⟩ := realize_bump B RW a f v ⟨hf.1, hf.2.1, hf.2.2.trans inter_subset_left⟩
  refine ⟨w, ?_, fun b z d hd hz hn => ?_⟩
  · have hfx : f (B.S.chart a x) = 1 := h1 (hU (mem_singleton _))
    rw [hw a x e he]
    simp only [bumpValue, if_pos hx, hfx, one_smul, B.T.trans_self a x hx, Matrix.one_mulVec]
  · rw [hw b z d hd]
    by_cases ha : z ∈ (B.S.chart a).source
    · have h0 : f (B.S.chart a z) = 0 := by
        by_contra h
        have hbad := (hf.2.2 (subset_closure (show B.S.chart a z ∈ Function.support f from h))).2
        change (B.S.chart a).symm (B.S.chart a z) ∈ (F \ {x})ᶜ at hbad
        rw [(B.S.chart a).left_inv ha] at hbad
        exact hbad ⟨hz, hn⟩
      simp only [bumpValue, if_pos ha, h0, zero_smul, Matrix.mulVec_zero]
    · simp only [bumpValue, if_neg ha]

end ImplicitAtlas.Full.GW.NodalIndex
end
