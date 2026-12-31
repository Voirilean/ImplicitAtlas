import ImplicitAtlas.Impl.Full.GW.NormalizationIndexParts.FrameExistence.HermitianSplit.LocalFrame

/-!
# Bump-localized smooth perturbations of sections in `range P`

Constructs globally smooth sections `bumpPerturb F c` supported in a local-frame ball
`closedBall F.center (2 * F.radius)` and lying in `range P`, together with section addition
and zero sections.
-/

noncomputable section

namespace ImplicitAtlas.Impl.Full.GW.NormalizationIndexParts.FrameExistence.HermitianSplit

open scoped ContDiff BigOperators
open ImplicitAtlas.Full.EL ImplicitAtlas.Full.GW ImplicitAtlas.Full.GW.NodalIndex.FrameParts

/-- A globally smooth section supported in chart `a`'s frame ball `closedBall center (2 * radius)`. -/
def bumpPerturb {Γ : NodalCurve} {A ι : Type} [Fintype A] [Fintype ι] [DecidableEq ι]
    {B : CompactNormalizedBundle Γ.N A ι} {g : HermitianMetric B} {r : ℕ}
    {P : SmoothHermitianProj Γ B g r} {a : A} (F : LocalFrame P a) (c : Fin r → ℝ) :
    SmoothSection Γ B :=
  let ψ : ContDiffBump F.center := ⟨F.radius, 2 * F.radius, F.radius_pos, by linarith [F.radius_pos]⟩
  { val := fun b z =>
      by classical
      exact if z ∈ (B.S.chart a).source then
        ψ (B.S.chart a z) • (B.T.trans a b z).mulVec (∑ j : Fin r, c j • F.frame j (B.S.chart a z))
      else 0
    compat := fun b₁ b₂ z hb₁ hb₂ => by
      classical
      by_cases ha : z ∈ (B.S.chart a).source
      · simp only [if_pos ha, Matrix.mulVec_smul, Matrix.mulVec_mulVec]
        rw [B.T.trans_comp a b₁ b₂ z ha hb₁ hb₂]
      · simp [ha]
    smooth := fun b => by
      classical
      have hchg : ContDiffOn ℝ ∞ (B.S.change b a) (B.S.overlap b a) :=
        contDiffOn_infty_of_nat (fun m => B.smoothAtlas m b a)
      have hψ : ContDiffOn ℝ ∞ (fun y => ψ (B.S.change b a y)) (B.S.overlap b a) :=
        ψ.contDiff.comp_contDiffOn hchg
      have hTab : ContDiffOn ℝ ∞ (fun y => fun i j => B.T.trans a b ((B.S.chart b).symm y) i j)
          (B.S.overlap b a) := by
        have hTba : ContDiffOn ℝ ∞ (fun y => fun i j => B.T.trans a b ((B.S.chart a).symm y) i j)
            (B.S.overlap a b) :=
          contDiffOn_infty_of_nat (fun m => B.smoothT m a b)
        have hcomp := hTba.comp hchg (fun y hy => by
          rw [overlap_mem_iff] at hy ⊢
          refine ⟨(B.S.chart a).map_source hy.2, ?_⟩
          rw [ChartSystem.change, (B.S.chart a).left_inv hy.2]
          exact (B.S.chart b).map_target hy.1)
        refine hcomp.congr fun y hy => ?_
        have hy' := (overlap_mem_iff B.S b a y).1 hy
        simp [ChartSystem.change, (B.S.chart a).left_inv hy'.2]
      have hsum : ContDiffOn ℝ ∞ (fun y => ∑ j : Fin r, c j • F.frame j (B.S.change b a y))
          (B.S.overlap b a) :=
        ContDiffOn.sum fun j _ =>
          contDiffOn_const.smul ((F.frame_smooth j).comp hchg fun y hy => change_mem_target B.S hy)
      have hbody : ContDiffOn ℝ ∞ (fun y => ψ (B.S.change b a y) •
          (B.T.trans a b ((B.S.chart b).symm y)).mulVec
            (∑ j : Fin r, c j • F.frame j (B.S.change b a y))) (B.S.overlap b a) :=
        hψ.smul (contDiffOn_mulVec hTab hsum)
      have hext := contDiffOn_extZero_of_support_in_compact B b a
        (isCompact_closedBall F.center (2 * F.radius)) F.ball_subset hbody
        (fun y _ hnot => by
          have hnot_ball : B.S.change b a y ∉ Metric.ball F.center ψ.rOut :=
            fun h => hnot (Metric.ball_subset_closedBall h)
          rw [← ψ.support_eq] at hnot_ball
          have hψ0 : ψ (B.S.change b a y) = 0 := by
            by_contra hne; exact hnot_ball (Function.mem_support.2 hne)
          rw [hψ0, zero_smul])
      refine hext.congr fun y hy => ?_
      by_cases hov : y ∈ B.S.overlap b a
      · rw [if_pos hov]
        have hsrc : (B.S.chart b).symm y ∈ (B.S.chart a).source := ((overlap_mem_iff B.S b a y).1 hov).2
        simp [hsrc, ChartSystem.change]
      · rw [if_neg hov]
        have hnot_src : (B.S.chart b).symm y ∉ (B.S.chart a).source :=
          fun h => hov ((overlap_mem_iff B.S b a y).2 ⟨hy, h⟩)
        simp [hnot_src] }

lemma bumpPerturb_in_range {Γ : NodalCurve} {A ι : Type} [Fintype A] [Fintype ι] [DecidableEq ι]
    {B : CompactNormalizedBundle Γ.N A ι} {g : HermitianMetric B} {r : ℕ}
    {P : SmoothHermitianProj Γ B g r} {a : A} (F : LocalFrame P a) (c : Fin r → ℝ)
    (b : A) (z : Γ.N) (hb : z ∈ (B.S.chart b).source) :
    (P.proj b z).mulVec ((bumpPerturb F c).val b z) = (bumpPerturb F c).val b z := by
  classical
  dsimp only [bumpPerturb]
  split_ifs with ha
  · have hPsum : (P.proj a z).mulVec (∑ j : Fin r, c j • F.frame j (B.S.chart a z)) =
        ∑ j : Fin r, c j • F.frame j (B.S.chart a z) := by
      rw [mulVec_finset_sum]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [Matrix.mulVec_smul]
      have hmem := (B.S.chart a).map_source ha
      have h := F.frame_in_range j (B.S.chart a z) hmem
      rw [(B.S.chart a).left_inv ha] at h
      rw [h]
    rw [Matrix.mulVec_smul, Matrix.mulVec_mulVec, P.compat a b z ha hb, ← Matrix.mulVec_mulVec, hPsum]
  · exact Matrix.mulVec_zero _

lemma bumpPerturb_eq_zero_outside {Γ : NodalCurve} {A ι : Type} [Fintype A] [Fintype ι]
    [DecidableEq ι] {B : CompactNormalizedBundle Γ.N A ι} {g : HermitianMetric B} {r : ℕ}
    {P : SmoothHermitianProj Γ B g r} {a : A} (F : LocalFrame P a) (c : Fin r → ℝ)
    (b : A) (z : Γ.N)
    (hout : z ∉ (B.S.chart a).symm '' Metric.closedBall F.center (2 * F.radius)) :
    (bumpPerturb F c).val b z = 0 := by
  classical
  dsimp only [bumpPerturb]
  split_ifs with ha
  · have hnot_cb : B.S.chart a z ∉ Metric.closedBall F.center (2 * F.radius) := by
      intro hmem
      exact hout ⟨B.S.chart a z, hmem, (B.S.chart a).left_inv ha⟩
    let ψ : ContDiffBump F.center := ⟨F.radius, 2 * F.radius, F.radius_pos, by linarith [F.radius_pos]⟩
    have hnot_ball : B.S.chart a z ∉ Metric.ball F.center ψ.rOut :=
      fun h => hnot_cb (Metric.ball_subset_closedBall h)
    rw [← ψ.support_eq] at hnot_ball
    have hψ0 : ψ (B.S.chart a z) = 0 := by
      by_contra hne; exact hnot_ball (Function.mem_support.2 hne)
    rw [hψ0, zero_smul]
  · rfl

lemma bumpPerturb_val_on_inner {Γ : NodalCurve} {A ι : Type} [Fintype A] [Fintype ι] [DecidableEq ι]
    {B : CompactNormalizedBundle Γ.N A ι} {g : HermitianMetric B} {r : ℕ}
    {P : SmoothHermitianProj Γ B g r} {a : A} (F : LocalFrame P a) (c : Fin r → ℝ)
    {y : PlaneCoord} (hy : y ∈ Metric.closedBall F.center F.radius) :
    (bumpPerturb F c).val a ((B.S.chart a).symm y) = ∑ j : Fin r, c j • F.frame j y := by
  classical
  have hy_big : y ∈ Metric.closedBall F.center (2 * F.radius) :=
    Metric.closedBall_subset_closedBall (by linarith [F.radius_pos]) hy
  have hy_tgt : y ∈ (B.S.chart a).target := F.ball_subset hy_big
  have hsrc : (B.S.chart a).symm y ∈ (B.S.chart a).source := (B.S.chart a).map_target hy_tgt
  dsimp only [bumpPerturb]
  rw [if_pos hsrc, (B.S.chart a).right_inv hy_tgt, B.T.trans_self a _ hsrc, Matrix.one_mulVec]
  let ψ : ContDiffBump F.center := ⟨F.radius, 2 * F.radius, F.radius_pos, by linarith [F.radius_pos]⟩
  have h1 : ψ y = 1 := ψ.one_of_mem_closedBall hy
  rw [h1, one_smul]

def addSection {Γ : NodalCurve} {A ι : Type} [Fintype A] [Fintype ι] [DecidableEq ι]
    {B : CompactNormalizedBundle Γ.N A ι} (s t : SmoothSection Γ B) : SmoothSection Γ B where
  val a z := s.val a z + t.val a z
  compat a b z ha hb := by
    dsimp only
    rw [Matrix.mulVec_add, s.compat a b z ha hb, t.compat a b z ha hb]
  smooth a := (s.smooth a).add (t.smooth a)

def zeroSection {Γ : NodalCurve} {A ι : Type} [Fintype A] [Fintype ι] [DecidableEq ι]
    (B : CompactNormalizedBundle Γ.N A ι) : SmoothSection Γ B where
  val _ _ := 0
  compat _ _ _ _ _ := by simp
  smooth _ := contDiffOn_const

end ImplicitAtlas.Impl.Full.GW.NormalizationIndexParts.FrameExistence.HermitianSplit
