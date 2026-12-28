import Mathlib
import ImplicitAtlas.Impl.Full.XP.Completion.FredholmAnalysis.FloerLinearization.Continuity.Operator.Tail.Local
import ImplicitAtlas.Impl.Full.XP.Completion.FredholmAnalysis.FloerLinearization.Continuity.Operator.Tail.StageEq
import ImplicitAtlas.Impl.Full.XP.Completion.FredholmAnalysis.FloerLinearization.Continuity.Trivialization.Open.Main

/-! The data of points of `u₀` and `u₁` lie in the domain of the composite coefficient. -/

noncomputable section

set_option autoImplicit false
set_option maxHeartbeats 2000000
set_option maxSynthPendingDepth 3
set_option synthInstance.maxHeartbeats 400000

namespace ImplicitAtlas.Impl.Full.XP.Completion.FredholmAnalysis.FloerLinearization.Continuity.Operator.Tail

open MeasureTheory Set Filter Metric ImplicitAtlas.Full.AN ImplicitAtlas.Full.EL
open ImplicitAtlas.Impl.Full.XP.Completion.FredholmAnalysis.FloerLinearization.Continuity.Operator.CoreEst
  (jetIx theta inpt jθ cPhi cA cJ0 pts tsC fblk fblk_packF tsC_packF domZ cPhi_equiv)
open ImplicitAtlas.Impl.Full.XP.Completion.FredholmAnalysis.FloerLinearization.Continuity.Norms.TgtTail
  (Ex ex eS)
open ImplicitAtlas.Impl.Full.XP.Completion.FredholmAnalysis.FloerLinearization.Continuity.Norms.TgtPatch
  (complex_apply)
open ImplicitAtlas.Impl.Full.XP.Completion.FredholmAnalysis.FloerLinearization.Continuity.Trivialization.Open
  (isUnit_diag)
open scoped Manifold ContDiff Topology

theorem bij_of_isUnit {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {f : E →L[ℝ] E}
    (h : IsUnit f) : Function.Bijective f := by
  obtain ⟨u, rfl⟩ := h
  exact (ContinuousLinearEquiv.ofUnit u).bijective

theorem WT_mem {T : FloerTarget} {p q : FloerEnd T} {k : ℕ} {δ : ℝ} (R : FloerRealTransport T)
    (P₀ P₁ : FloerCylinderPath T p q) (u₁ : FloerCylinderMap T p q) (h₁ : P₁.admissible k δ)
    (a b : T.M) {d : ℕ} (e : T.E ≃L[ℝ] (Fin d → ℝ)) {o : FloerEnd T} (A : FloerTube o)
    (ΩM : Set (ℝ × (Fin A.n → ℝ))) (F : Fin (bDim A.n) → ℝ) (p₀ p₁ : T.M)
    (h : AtPoint a b A F p₀ p₁ p₁) (hΩ : (bT 0 F, bV 0 F) ∈ ΩM)
    (hd : (p₀, p₁) ∈ R.diagNbhd)
    (h01 : IsUnit (R.complexMap (P₀.J (bT 1 F)) (P₁.J (bT 1 F)) p₀ p₁)) :
    F ∈ WT R P₀ P₁ u₁ h₁ a b e A ΩM := by
  haveI : FiniteDimensional ℝ T.E := T.σ.finite
  set X₁ : FloerCylinderInput := inpt P₁ u₁ h₁ with hX₁
  have c0 : Tail.cpt0 X₁ b A F = extChartAt T.I b p₀ := h.cpt0 P₁ u₁ h₁
  have c1 : Tail.cpt1 X₁ a A F = extChartAt T.I a p₁ := h.cpt1 P₁ u₁ h₁
  have c2 : Tail.cpt X₁ a A F = extChartAt T.I a p₁ := h.cpt P₁ u₁ h₁
  have hex : ∀ u : T.M, u ∈ A.image (bT 0 F : FloerTime) → ∀ v : Fin A.n → ℝ,
      v = A.log (bT 0 F : FloerTime) u →
      v ∈ A.dom (bT 0 F : FloerTime) ∧ Ex A (bT 0 F) v = u := by
    rintro u hu v rfl
    exact A.exp_log _ u hu
  have m0 : (bT 0 F, bV 0 F) ∈ eS A b := by
    refine ⟨(hex p₀ h.img0 _ h.v0).1, ?_⟩
    show Ex A (bT 0 F) (bV 0 F) ∈ (extChartAt T.I b).source
    rw [(hex p₀ h.img0 _ h.v0).2]
    exact h.src0
  have m1 : (bT 0 F, bV 1 F) ∈ eS A a := by
    refine ⟨(hex p₁ h.img1 _ h.v1).1, ?_⟩
    show Ex A (bT 0 F) (bV 1 F) ∈ (extChartAt T.I a).source
    rw [(hex p₁ h.img1 _ h.v1).2]
    exact h.src1
  have m2 : (bT 0 F, bV 2 F) ∈ eS A a := by
    refine ⟨(hex p₁ h.img2 _ h.v2).1, ?_⟩
    show Ex A (bT 0 F) (bV 2 F) ∈ (extChartAt T.I a).source
    rw [(hex p₁ h.img2 _ h.v2).2]
    exact h.src2
  have hW0 : F ∈ Tail.W0 X₁ R a b A ΩM := by
    refine ⟨m0, m1, m2, hΩ, ?_, ?_, ?_⟩
    · show (Tail.cpt0 X₁ b A F, Tail.cpt X₁ a A F) ∈ trDom R b a
      rw [c0, c2]
      refine ⟨(extChartAt T.I b).map_source h.src0, (extChartAt T.I a).map_source h.src1, ?_⟩
      show ((extChartAt T.I b).symm (extChartAt T.I b p₀),
        (extChartAt T.I a).symm (extChartAt T.I a p₁)) ∈ R.diagNbhd
      rw [(extChartAt T.I b).left_inv h.src0, (extChartAt T.I a).left_inv h.src1]
      exact hd
    · show (Tail.cpt1 X₁ a A F, Tail.cpt X₁ a A F) ∈ trDom R a a
      rw [c1, c2]
      refine ⟨(extChartAt T.I a).map_source h.src1, (extChartAt T.I a).map_source h.src1, ?_⟩
      show ((extChartAt T.I a).symm (extChartAt T.I a p₁),
        (extChartAt T.I a).symm (extChartAt T.I a p₁)) ∈ R.diagNbhd
      exact R.diag_mem _
    · show IsUnit (chartTr R a a (Tail.cpt1 X₁ a A F, Tail.cpt X₁ a A F))
      rw [c1, c2]
      exact isUnit_chartTr X₁ R a p₁ p₁ h.src1 h.src1 (by rw [R.map_diag]; exact isUnit_one)
  obtain ⟨θ, hθ⟩ : ∃ θ, θ = ThetaT P₁ u₁ h₁ a A P₁ h₁ u₁ (LamT A F) := ⟨_, rfl⟩
  have hθ' : θ = jetIx X₁ (theta X₁ a ((bT 0 F, bT 1 F), extChartAt T.I a p₁)) := by
    rw [hθ]
    show jetIx X₁ (theta X₁ a (hJm a A (LamT A F))) = _
    have q : hJm a A (LamT A F) = ((bT 0 F, bT 1 F), extChartAt T.I a p₁) := by
      show ((bT 0 F, bT 1 F), Tail.cpt X₁ a A F) = _
      rw [c2]
    rw [q]
  have hpts : pts X₁ e (Tail.parg X₁ a e A F, θ) =
      (extChartAt T.I a p₁, extChartAt T.I a p₁) := by
    refine Prod.ext ?_ ?_
    · show e.symm (fblk 0 (Tail.parg X₁ a e A F)) = _
      unfold Tail.parg
      rw [fblk_packF]
      show e.symm (e (Tail.cpt1 X₁ a A F)) = _
      rw [c1, e.symm_apply_apply]
    · show e.symm (fblk 1 (Tail.parg X₁ a e A F)) = _
      unfold Tail.parg
      rw [fblk_packF]
      show e.symm (e (Tail.cpt X₁ a A F)) = _
      rw [c2, e.symm_apply_apply]
  have hjθ : jθ X₁ (Tail.parg X₁ a e A F, θ) =
      X₁.complexAt (bT 1 F) a (extChartAt T.I a p₁) := by
    show ((jetIx X₁).symm θ).1 = _
    rw [hθ', (jetIx X₁).symm_apply_apply]
    rfl
  have ht1 : extChartAt T.I a p₁ ∈ (X₁.localChart a).target := (extChartAt T.I a).map_source h.src1
  have hsm : tsC 1 (Tail.parg X₁ a e A F) = bT 1 F := by
    unfold Tail.parg
    rw [tsC_packF]
    rfl
  have hb : Function.Bijective (R.complexMap (P₁.J (bT 1 F)) (X₁.path.J (bT 1 F)) p₁ p₁) :=
    bij_of_isUnit (isUnit_diag R (P₁.compatible _) (P₁.compatible _) p₁)
  have hZ : (Tail.parg X₁ a e A F, θ) ∈ domZ X₁ R X₁.path a e := by
    refine ⟨?_, ?_, ?_⟩
    · rw [hpts]
      refine ⟨ht1, ht1, ?_⟩
      show ((extChartAt T.I a).symm (extChartAt T.I a p₁),
        (extChartAt T.I a).symm (extChartAt T.I a p₁)) ∈ R.diagNbhd
      exact R.diag_mem _
    · rw [hpts, hjθ]
      exact ImplicitAtlas.Impl.Full.XP.TerminalAnalysis.RecoveredFredholm.FloerConnectionSection.Connection.exists_equiv
        X₁ (bT 1 F) a ht1
    · have hPhi : cPhi X₁ R X₁.path a e (Tail.parg X₁ a e A F, θ) =
          floerChartComplexTransport R a
            (floerChartJ (P₁.J (bT 1 F)) a (extChartAt T.I a p₁))
            (X₁.complexAt (bT 1 F) a (extChartAt T.I a p₁))
            (extChartAt T.I a p₁) (extChartAt T.I a p₁) := by
        have hA : cA X₁ R a e (Tail.parg X₁ a e A F, θ) =
            floerChartTransport R a (extChartAt T.I a p₁) (extChartAt T.I a p₁) := by
          unfold CoreEst.cA
          rw [hpts]
          rfl
        have hJ0 : cJ0 X₁ X₁.path a e (Tail.parg X₁ a e A F, θ) =
            floerChartJ (P₁.J (bT 1 F)) a (extChartAt T.I a p₁) := by
          unfold CoreEst.cJ0
          rw [hpts]
          show floerChartJ (P₁.J (tsC 1 (Tail.parg X₁ a e A F))) a _ = _
          rw [hsm]
        unfold CoreEst.cPhi
        rw [hA, hjθ, hJ0]
        rfl
      rw [hPhi]
      exact cPhi_equiv X₁ R (P₁.J (bT 1 F)) (bT 1 F) a p₁ p₁ h.src1 h.src1 hb
  have hTc : ∀ w, Tail.Tc X₁ R P₀ a b e A F θ w =
      T.toCoords a p₁ (R.complexMap (P₀.J (bT 1 F)) (P₁.J (bT 1 F)) p₀ p₁
        (T.fromCoords b p₀ w)) := by
    intro w
    have hj : ∀ w, jθ X₁ (Tail.parg X₁ a e A F, θ) (T.toCoords a p₁ w) =
        T.toCoords a p₁ ((show T.E →L[ℝ] T.E from (P₁.J (bT 1 F)).endo p₁) w) := by
      intro w
      rw [hjθ]
      exact complex_apply X₁ (bT 1 F) a p₁ h.src1 w
    unfold Tail.Tc
    rw [c0, c2]
    exact chartComplex_apply X₁ R b a p₀ p₁ P₀.J P₁.J (bT 1 F) h.src0 h.src1 _ hj w
  have hTu : IsUnit (Tail.Tc X₁ R P₀ a b e A F θ) := by
    have hi : Function.Injective (Tail.Tc X₁ R P₀ a b e A F θ) := by
      intro w w' hw
      rw [hTc, hTc] at hw
      have h1 := congrArg (T.fromCoords a p₁) hw
      rw [fc_tc X₁ a p₁ h.src1, fc_tc X₁ a p₁ h.src1] at h1
      have h2 : T.fromCoords b p₀ w = T.fromCoords b p₀ w' := (bij_of_isUnit h01).1 h1
      have h3 := congrArg (T.toCoords b p₀) h2
      rwa [tc_fc X₁ b p₀ h.src0, tc_fc X₁ b p₀ h.src0] at h3
    let L : T.E ≃L[ℝ] T.E := (LinearEquiv.ofInjectiveEndo
      (Tail.Tc X₁ R P₀ a b e A F θ).toLinearMap hi).toContinuousLinearEquiv
    exact ⟨ContinuousLinearEquiv.toUnit L, by ext w; rfl⟩
  rw [hθ] at hZ hTu
  exact ⟨hW0, hW0, hZ, hTu⟩

end ImplicitAtlas.Impl.Full.XP.Completion.FredholmAnalysis.FloerLinearization.Continuity.Operator.Tail
end
