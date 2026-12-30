import ImplicitAtlas.Impl.Full.XP.Completion.HamiltonianFloer.CappedGeometry.AreaAction.DiskIntegral
import ImplicitAtlas.Impl.Full.GW.GromovEnergyBound.Basic

/-!
# Symplectic area homomorphism on `H₂(X; ℤ)` and the smooth disk difference formula

Constructs the additive homomorphism `omegaHom M : GW.H₂ X →+ ℝ` from
`GromovEnergyBound.Target.exists_class_value` and proves that for any `D : DiskChain`,
any `l : NullLoop M x`, and any two smooth caps `SmoothDisk M u f`, `SmoothDisk M v g`
of `l.loop`,
`omegaHom M (gluedClass D v u) = diskArea M g - diskArea M f`.
-/

set_option maxSynthPendingDepth 3

noncomputable section

open scoped Manifold ContDiff Topology
open Set Metric Filter MeasureTheory intervalIntegral VFC
open ImplicitAtlas.Full ImplicitAtlas.Full.GW ImplicitAtlas.Full.HF
open ImplicitAtlas.Full.AN.SingHom
open ImplicitAtlas.Impl.Full.GW.GromovEnergyBound.Forms
open ImplicitAtlas.Impl.Full.GW.GromovEnergyBound.Chains
open ImplicitAtlas.Impl.Full.GW.GromovEnergyBound.Target
open ImplicitAtlas.Impl.Full.GW.GromovEnergyBound.Source
open ImplicitAtlas.Impl.Full.GW.GromovEnergyBound.Basic
open ImplicitAtlas.Impl.Full.XP.Completion.HamiltonianFloer.CappedGeometry.AreaAction.DiskIntegral

namespace ImplicitAtlas.Impl.Full.XP.Completion.HamiltonianFloer.CappedGeometry.AreaAction.AreaPeriod

private abbrev GoodAtlas := ImplicitAtlas.Impl.Full.GW.GromovEnergyBound.Mesh.Good

/-! ### Subdivision helpers in degree `0` and `1` -/

theorem Sp_zero_deg {Y : Type} [TopologicalSpace Y] (m : ℕ) (c : (CQ Y).X 0) :
    Sp Y 0 m c = c := by
  induction m generalizing c with
  | zero => rfl
  | succ m ih =>
    rw [Sp_succ, Sd_spec.2.1 Y c, ih]

theorem ev_dL1 {Y : Type} [TopologicalSpace Y] (F : Y → ℝ) (τ : C(DeltaQ 1, Y)) :
    ev (fun p : C(DeltaQ 0, Y) => F (p (vtx 0 0))) (dL 0 (simplexChain τ 1)) =
      F (τ (vtx 1 1)) - F (τ (vtx 1 0)) := by
  have hs : ∀ (i : Fin 2) (l : Fin 1),
      (τ.comp (BarySubdiv.cofaceTop 0 i)) (vtx 0 l) = τ (vtx 1 (i.succAbove l)) := by
    intro i l
    rw [ContinuousMap.comp_apply, cofaceTop_vtx]
  have h2 : ∀ g : Fin (0 + 2) → ℝ, ∑ i, g i = g 0 + g 1 := fun g => Fin.sum_univ_two g
  rw [dL_simplex, map_sum]
  simp only [_root_.map_smul, ev_simplex, hs]
  rw [h2]
  have a0 : (0 : Fin 2).succAbove (0 : Fin 1) = 1 := rfl
  have a1 : (1 : Fin 2).succAbove (0 : Fin 1) = 0 := rfl
  have e0 : ((0 : Fin 2) : ℕ) = 0 := rfl
  have e1 : ((1 : Fin 2) : ℕ) = 1 := rfl
  rw [a0, a1, e0, e1]
  simp only [Rat.smul_def]
  push_cast
  ring

/-! ### Homological symplectic area homomorphism `H₂(X; ℤ) →+ ℝ` -/

section Homomorphism

variable {E X : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MetricSpace X] [ChartedSpace E X] [IsManifold 𝓘(ℝ, E) ∞ X]

/-- Eventual value of `valX M gX` on iterated barycentric subdivisions of a cycle representing `β`. -/
def omegaVal (M : GW.ClosedSymplectic E X) (gX : GoodAtlas E X) (β : GW.H₂ X) : ℝ :=
  let rep := Classical.choose (Submodule.Quotient.mk_surjective _ β)
  Classical.choose (exists_class_value M gX rep.1 (relChains_empty 1 rep.2))

theorem omegaVal_spec (M : GW.ClosedSymplectic E X) (gX : GoodAtlas E X)
    (w : Chain 2 X) (hw : w ∈ relCycles (∅ : Set X) 2) :
    ∀ᶠ m in atTop, ev (valX M gX) (Sp X 2 m (toQ 2 w)) = omegaVal M gX (relClass w hw) := by
  let β := relClass w hw
  let rep := Classical.choose (Submodule.Quotient.mk_surjective _ β)
  have hrep : Submodule.Quotient.mk rep = β :=
    Classical.choose_spec (Submodule.Quotient.mk_surjective _ β)
  have hC := Classical.choose_spec (exists_class_value M gX rep.1 (relChains_empty 1 rep.2))
  have heq : relClass w hw = relClass rep.1 rep.2 := hrep.symm
  have h1 := (Submodule.Quotient.eq _).1 heq
  rw [Submodule.mem_comap] at h1
  obtain ⟨b1, ⟨τ, rfl⟩, α, hα, hsum⟩ := Submodule.mem_sup.1 h1
  have hα0 : α = 0 := relChains_empty 2 hα
  rw [hα0, add_zero] at hsum
  have hw_eq : w = rep.1 + boundary 3 τ := by
    have : boundary 3 τ = w - rep.1 := hsum
    rw [this]; abel
  exact hC w τ hw_eq

def omegaHomWith (M : GW.ClosedSymplectic E X) (gX : GoodAtlas E X) : GW.H₂ X →+ ℝ where
  toFun := omegaVal M gX
  map_zero' := by
    have h0 : (0 : GW.H₂ X) = relClass (0 : Chain 2 X) (Submodule.zero_mem _) := rfl
    have hev := omegaVal_spec M gX 0 (Submodule.zero_mem _)
    obtain ⟨m, hm⟩ := hev.exists
    rw [h0, ← hm, map_zero, map_zero, map_zero]
  map_add' β1 β2 := by
    obtain ⟨⟨w1, hw1⟩, rfl⟩ := Submodule.Quotient.mk_surjective _ β1
    obtain ⟨⟨w2, hw2⟩, rfl⟩ := Submodule.Quotient.mk_surjective _ β2
    have h1 := omegaVal_spec M gX w1 hw1
    have h2 := omegaVal_spec M gX w2 hw2
    have h12 := omegaVal_spec M gX (w1 + w2) (Submodule.add_mem _ hw1 hw2)
    obtain ⟨m, ⟨hm1, hm2⟩, hm12⟩ := ((h1.and h2).and h12).exists
    change omegaVal M gX (relClass w1 hw1 + relClass w2 hw2) =
      omegaVal M gX (relClass w1 hw1) + omegaVal M gX (relClass w2 hw2)
    have hadd : relClass w1 hw1 + relClass w2 hw2 =
        relClass (w1 + w2) (Submodule.add_mem _ hw1 hw2) := rfl
    rw [hadd, ← hm12, ← hm1, ← hm2, map_add, map_add, map_add]

/-! ### Local coboundary identity for a `SmoothDisk` -/

def edgeDiff (M : GW.ClosedSymplectic E X) (gX : GoodAtlas E X) (f : ℂ → X) (a b : ℂ) : ℝ :=
  Fx M gX (f a) (f a) (f b) -
    pathInt (one M (gX.idx (f a))) (fun s => chartAt E (gX.idx (f a)) (f (seg a b s)))

private theorem pull_one_closed_sub (M : GW.ClosedSymplectic E X) (gX : GoodAtlas E X)
    {f : ℂ → X} {β : ℂ → ℂ →L[ℝ] ℝ} {R' : ℝ}
    (hfsm : ∀ z ∈ ball (0 : ℂ) R', ContMDiffAt 𝓘(ℝ, ℂ) 𝓘(ℝ, E) 2 f z)
    (hβsm : ContDiff ℝ 1 β)
    (hβd : ∀ z ∈ ball (0 : ℂ) R', ∀ a b : ℂ,
      fderiv ℝ β z a b - fderiv ℝ β z b a = diskDensity M f z * det2 a b)
    {p0 : ℂ} {r : ℝ} (hB_sub : ball p0 r ⊆ ball (0 : ℂ) R')
    (hB_dist : ∀ w ∈ ball p0 r, dist (f w) (f p0) < gX.δ₁) :
    let y := f p0
    let x := gX.idx y
    let U : ℂ → E := fun w => chartAt E x (f w)
    Closed (fun w => pull U (one M x) w - β w) (ball p0 r) := by
  intro y x U
  have hnear : ∀ w ∈ ball p0 r, f w ∈ (chartAt E x).source ∧ U w ∈ Bx gX y := fun w hw =>
    ImplicitAtlas.Impl.Full.GW.GromovEnergyBound.Target.near_source gX y (f w)
      ((hB_dist w hw).trans_le gX.δ₁le)
  have hU2 : ∀ w ∈ ball p0 r, ContDiffAt ℝ 2 U w := fun w hw => by
    have h1 : ContMDiffAt 𝓘(ℝ, E) 𝓘(ℝ, E) 2 (extChartAt 𝓘(ℝ, E) x) (f w) :=
      (contMDiffAt_extChartAt' (hnear w hw).1).of_le
        (WithTop.coe_le_coe.2 (le_top : (2 : ℕ∞) ≤ ⊤))
    exact (h1.comp w (hfsm w (hB_sub hw))).contDiffAt
  have hs1 : ∀ w ∈ ball p0 r, ContDiffAt ℝ 1 (pull U (one M x)) w := fun w hw =>
    pull_smooth (hU2 w hw) (one_smooth M gX y (hnear w hw).2)
  refine ⟨fun w hw => (hs1 w hw).sub (hβsm.contDiffAt), fun w hw u v => ?_⟩
  have hd1 : DifferentiableAt ℝ (pull U (one M x)) w := (hs1 w hw).differentiableAt le_rfl
  have hd2 : DifferentiableAt ℝ β w := hβsm.contDiffAt.differentiableAt le_rfl
  have hsub : fderiv ℝ (fun z => pull U (one M x) z - β z) w =
      fderiv ℝ (pull U (one M x)) w - fderiv ℝ β w := fderiv_sub hd1 hd2
  rw [hsub]
  simp only [ContinuousLinearMap.sub_apply]
  have hp := pull_d (hU2 w hw) (one_smooth M gX y (hnear w hw).2) u v
  rw [one_d M gX y (hnear w hw).2] at hp
  set B : ℂ →L[ℝ] ℂ →L[ℝ] ℝ :=
    (form M x (U w)).bilinearComp (fderiv ℝ U w) (fderiv ℝ U w) with hB
  have hBa : ∀ s t, B s t = form M x (U w) (fderiv ℝ U w s) (fderiv ℝ U w t) := fun _ _ => rfl
  have hskew : ∀ s t, B s t = -B t s := fun s t =>
    form_skew M x ((chartAt E x).map_source (hnear w hw).1) _ _
  have hpull_eq : form M x (U w) (fderiv ℝ U w u) (fderiv ℝ U w v) =
      diskDensity M f w * det2 u v := by
    rw [← hBa, skew_det2 hskew, hBa, ← diskDensity_eq_form M (hfsm w (hB_sub hw)) (hnear w hw).1]
    ring
  have hβeq := hβd w (hB_sub hw) u v
  linarith

private theorem triangle_coboundary (M : GW.ClosedSymplectic E X) (gX : GoodAtlas E X)
    {f : ℂ → X} {β : ℂ → ℂ →L[ℝ] ℝ} {R' δ : ℝ}
    (_h1R' : 1 < R') (hδpos : 0 < δ) (hδR' : 2 * δ < (R' - 1) / 2)
    (hfsm : ∀ z ∈ ball (0 : ℂ) R', ContMDiffAt 𝓘(ℝ, ℂ) 𝓘(ℝ, E) 2 f z)
    (hβsm : ContDiff ℝ 1 β)
    (hβd : ∀ z ∈ ball (0 : ℂ) R', ∀ a b : ℂ,
      fderiv ℝ β z a b - fderiv ℝ β z b a = diskDensity M f z * det2 a b)
    (huc : ∀ w1 ∈ closedBall (0 : ℂ) ((1 + R') / 2), ∀ w2 ∈ closedBall (0 : ℂ) ((1 + R') / 2),
      dist w1 w2 < 2 * δ → dist (f w1) (f w2) < min gX.δ gX.δ₁)
    {p0 p1 p2 : ℂ} (hp0 : p0 ∈ closedBall (0 : ℂ) 1)
    (h10 : dist p1 p0 < δ) (h20 : dist p2 p0 < δ) (h21 : dist p2 p1 < δ) :
    V3 M gX (f p0) (f p1) (f p2) =
      (segInt β p0 p1 + edgeDiff M gX f p0 p1) +
      (segInt β p1 p2 + edgeDiff M gX f p1 p2) -
      (segInt β p0 p2 + edgeDiff M gX f p0 p2) := by
  have hB_sub_cl : ball p0 (2 * δ) ⊆ closedBall (0 : ℂ) ((1 + R') / 2) := by
    intro w hw
    have hp0' : dist p0 0 ≤ 1 := Metric.mem_closedBall.mp hp0
    have hw' : dist w p0 < 2 * δ := Metric.mem_ball.mp hw
    exact Metric.mem_closedBall.mpr (by linarith [dist_triangle w p0 0])
  have hB_sub : ball p0 (2 * δ) ⊆ ball (0 : ℂ) R' :=
    hB_sub_cl.trans (closedBall_subset_ball (by linarith))
  have hp0_cl : p0 ∈ closedBall (0 : ℂ) ((1 + R') / 2) :=
    hB_sub_cl (mem_ball_self (by positivity))
  have hB_dist : ∀ w ∈ ball p0 (2 * δ), dist (f w) (f p0) < gX.δ₁ := fun w hw =>
    (huc w (hB_sub_cl hw) p0 hp0_cl (Metric.mem_ball.mp hw)).trans_le (min_le_right _ _)
  set y := f p0
  set x := gX.idx y
  set U : ℂ → E := fun w => chartAt E x (f w)
  have hcl := pull_one_closed_sub M gX hfsm hβsm hβd hB_sub hB_dist
  have hp0m : p0 ∈ ball p0 (2 * δ) := mem_ball_self (by positivity)
  have hp1m : p1 ∈ ball p0 (2 * δ) := Metric.mem_ball.mpr (by linarith [h10])
  have hp2m : p2 ∈ ball p0 (2 * δ) := Metric.mem_ball.mpr (by linarith [h20])
  have hloop0 := loop_closed hcl (convex_ball p0 (2 * δ)) isOpen_ball hp0m hp1m hp2m
  -- Expand loop_closed into pathInt equality
  have hnear : ∀ w ∈ ball p0 (2 * δ), f w ∈ (chartAt E x).source ∧ U w ∈ Bx gX y := fun w hw =>
    ImplicitAtlas.Impl.Full.GW.GromovEnergyBound.Target.near_source gX y (f w)
      ((hB_dist w hw).trans_le gX.δ₁le)
  have hU_sm : ∀ w ∈ ball p0 (2 * δ), ContDiffAt ℝ 1 U w := fun w hw => by
    have h1 : ContMDiffAt 𝓘(ℝ, E) 𝓘(ℝ, E) 2 (extChartAt 𝓘(ℝ, E) x) (f w) :=
      (contMDiffAt_extChartAt' (hnear w hw).1).of_le
        (WithTop.coe_le_coe.2 (le_top : (2 : ℕ∞) ≤ ⊤))
    exact ((h1.comp w (hfsm w (hB_sub hw))).contDiffAt).of_le (by norm_num)
  have hpull_cont : ContinuousOn (pull U (one M x)) (ball p0 (2 * δ)) := fun w hw => by
    have h1 : ContDiffAt ℝ 2 U w := by
      have hm : ContMDiffAt 𝓘(ℝ, E) 𝓘(ℝ, E) 2 (extChartAt 𝓘(ℝ, E) x) (f w) :=
        (contMDiffAt_extChartAt' (hnear w hw).1).of_le
          (WithTop.coe_le_coe.2 (le_top : (2 : ℕ∞) ≤ ⊤))
      exact (hm.comp w (hfsm w (hB_sub hw))).contDiffAt
    exact (pull_smooth h1 (one_smooth M gX y (hnear w hw).2)).continuousAt.continuousWithinAt
  have hβ_cont : ContinuousOn β (ball p0 (2 * δ)) := hβsm.continuous.continuousOn
  have hseg_eq : ∀ a b : ℂ, a ∈ ball p0 (2 * δ) → b ∈ ball p0 (2 * δ) →
      segInt (fun w => pull U (one M x) w - β w) a b =
        pathInt (one M x) (fun s => U (seg a b s)) - segInt β a b := by
    intro a b ha hb
    have hgp := good_seg (convex_ball p0 (2 * δ)) ha hb
    rw [segInt_eq, pathInt_sub hgp hpull_cont hβ_cont, segInt_eq]
    congr 1
    exact (pathInt_pull (fun s hs => (hU_sm _ (hgp.mem s hs)).differentiableAt le_rfl)
      (fun s _ => (seg_deriv a b s).differentiableAt)).symm
  have hloop0' : segInt (fun w => pull U (one M x) w - β w) p0 p1 +
      segInt (fun w => pull U (one M x) w - β w) p1 p2 -
      segInt (fun w => pull U (one M x) w - β w) p0 p2 = 0 := hloop0
  rw [hseg_eq p0 p1 hp0m hp1m, hseg_eq p1 p2 hp1m hp2m, hseg_eq p0 p2 hp0m hp2m] at hloop0'
  -- Transfer edgeDiff from base `f a` to base `y = f p0`
  have htrans : ∀ a b : ℂ, dist a p0 < δ → dist b p0 < δ → dist b a < δ →
      edgeDiff M gX f a b =
        Fx M gX y (f a) (f b) - pathInt (one M x) (fun s => U (seg a b s)) := by
    intro a b ha hb hba
    have ha_cl : a ∈ closedBall (0 : ℂ) ((1 + R') / 2) :=
      hB_sub_cl (Metric.mem_ball.mpr (by linarith))
    have hb_cl : b ∈ closedBall (0 : ℂ) ((1 + R') / 2) :=
      hB_sub_cl (Metric.mem_ball.mpr (by linarith))
    have hfay : dist (f a) y < gX.δ :=
      (huc a ha_cl p0 hp0_cl (by linarith)).trans_le (min_le_left _ _)
    have hfba : dist (f b) (f a) < gX.δ :=
      (huc b hb_cl a ha_cl (by linarith)).trans_le (min_le_left _ _)
    obtain ⟨H, hH⟩ := ImplicitAtlas.Impl.Full.GW.GromovEnergyBound.Target.transfer M gX (f a) y hfay
    have hfaa : dist (f a) (f a) < gX.δ := by rw [dist_self]; exact gX.δpos
    obtain ⟨e0, e1, ec, ed, es⟩ := edge_facts (E := E) gX (f a) (f a) (f b) hfaa hfba
    have h1 := hH (edge (E := E) gX (f a) (f b)) ec ed es
    rw [e0, e1] at h1
    have hseg_cl : ∀ s ∈ Icc (0 : ℝ) 1, seg a b s ∈ closedBall (0 : ℂ) ((1 + R') / 2) := fun s hs =>
      hB_sub_cl ((convex_ball p0 (2 * δ)).add_smul_sub_mem
        (Metric.mem_ball.mpr (by linarith)) (Metric.mem_ball.mpr (by linarith)) hs)
    have hseg_da : ∀ s ∈ Icc (0 : ℝ) 1, dist (seg a b s) a < 2 * δ := fun s hs => by
      rw [seg, dist_eq_norm, add_sub_cancel_left, norm_smul, Real.norm_eq_abs, abs_of_nonneg hs.1]
      have : ‖b - a‖ < δ := by rwa [← dist_eq_norm]
      have h1 : s * ‖b - a‖ ≤ 1 * ‖b - a‖ := mul_le_mul_of_nonneg_right hs.2 (norm_nonneg _)
      linarith
    have hseg_R' : ∀ s ∈ Icc (0 : ℝ) 1, seg a b s ∈ ball (0 : ℂ) R' := fun s hs =>
      closedBall_subset_ball (by linarith) (hseg_cl s hs)
    have hseg_df : ∀ s ∈ Icc (0 : ℝ) 1, dist (f (seg a b s)) (f a) < gX.δ₁ := fun s hs =>
      (huc _ (hseg_cl s hs) a ha_cl (hseg_da s hs)).trans_le (min_le_right _ _)
    have h2 := hH (fun s => f (seg a b s))
      (fun s hs => (hfsm _ (hseg_R' s hs)).continuousAt.comp (seg_contDiff a b).continuous.continuousAt)
      hseg_df
      (fun s hs => by
        have hns := ImplicitAtlas.Impl.Full.GW.GromovEnergyBound.Target.near_source gX (f a)
          (f (seg a b s)) ((hseg_df s hs).trans_le gX.δ₁le)
        have hch : ContMDiffAt 𝓘(ℝ, E) 𝓘(ℝ, E) 2 (extChartAt 𝓘(ℝ, E) (gX.idx (f a))) (f (seg a b s)) :=
          (contMDiffAt_extChartAt' hns.1).of_le (WithTop.coe_le_coe.2 (le_top : (2 : ℕ∞) ≤ ⊤))
        have hfc : ContMDiffAt 𝓘(ℝ, ℂ) 𝓘(ℝ, E) 2 f (seg a b s) := hfsm _ (hseg_R' s hs)
        have hcomp : ContDiffAt ℝ 2 (fun w => chartAt E (gX.idx (f a)) (f w)) (seg a b s) :=
          (hch.comp (seg a b s) hfc).contDiffAt
        exact (hcomp.of_le (by norm_num)).comp s
          ((seg_contDiff a b).contDiffAt.of_le (WithTop.coe_le_coe.2 (le_top : (1 : ℕ∞) ≤ ⊤))))
    simp only [seg_zero, seg_one] at h2
    unfold edgeDiff Fx
    linarith
  have ht01 := htrans p0 p1 (by rw [dist_self]; exact hδpos) h10 h10
  have ht12 := htrans p1 p2 h10 h20 h21
  have ht02 := htrans p0 p2 (by rw [dist_self]; exact hδpos) h20 h20
  unfold V3
  linarith

private theorem boundary_arc_identity (M : GW.ClosedSymplectic E X) (gX : GoodAtlas E X)
    {f : ℂ → X} {β : ℂ → ℂ →L[ℝ] ℝ} {R' δ : ℝ}
    (_h1R' : 1 < R') (hδpos : 0 < δ) (hδR' : 2 * δ < (R' - 1) / 2)
    (hfsm : ∀ z ∈ ball (0 : ℂ) R', ContMDiffAt 𝓘(ℝ, ℂ) 𝓘(ℝ, E) 2 f z)
    (hβsm : ContDiff ℝ 1 β)
    (hβd : ∀ z ∈ ball (0 : ℂ) R', ∀ a b : ℂ,
      fderiv ℝ β z a b - fderiv ℝ β z b a = diskDensity M f z * det2 a b)
    (huc : ∀ w1 ∈ closedBall (0 : ℂ) ((1 + R') / 2), ∀ w2 ∈ closedBall (0 : ℂ) ((1 + R') / 2),
      dist w1 w2 < 2 * δ → dist (f w1) (f w2) < min gX.δ gX.δ₁)
    {s0 s1 : ℝ} (hs : |s1 - s0| < δ / (2 * Real.pi)) :
    let a := unitRay s0
    let b := unitRay s1
    let arc : ℝ → ℂ := fun t => unitRay (s0 + t * (s1 - s0))
    segInt β a b + edgeDiff M gX f a b =
      Fx M gX (f a) (f a) (f b) -
      pathInt (one M (gX.idx (f a))) (fun t => chartAt E (gX.idx (f a)) (f (arc t))) +
      ∫ s in s0..s1, β (unitRay s) ((2 * Real.pi * Complex.I) * unitRay s) := by
  intro a b arc
  have ha_cl1 : a ∈ closedBall (0 : ℂ) 1 := by
    simp only [a, Metric.mem_closedBall, dist_zero_right, unitRay_norm, le_rfl]
  have hB_sub_cl : ball a (2 * δ) ⊆ closedBall (0 : ℂ) ((1 + R') / 2) := by
    intro w hw
    have ha' : dist a 0 ≤ 1 := Metric.mem_closedBall.mp ha_cl1
    have hw' : dist w a < 2 * δ := Metric.mem_ball.mp hw
    exact Metric.mem_closedBall.mpr (by linarith [dist_triangle w a 0])
  have hB_sub : ball a (2 * δ) ⊆ ball (0 : ℂ) R' :=
    hB_sub_cl.trans (closedBall_subset_ball (by linarith))
  have ha_cl : a ∈ closedBall (0 : ℂ) ((1 + R') / 2) :=
    hB_sub_cl (mem_ball_self (by positivity))
  have hB_dist : ∀ w ∈ ball a (2 * δ), dist (f w) (f a) < gX.δ₁ := fun w hw =>
    (huc w (hB_sub_cl hw) a ha_cl (Metric.mem_ball.mp hw)).trans_le (min_le_right _ _)
  -- Estimate `dist (unitRay s) (unitRay s0) ≤ 2π |s - s0|`
  have hray_lip : ∀ s : ℝ, dist (unitRay s) (unitRay s0) ≤ 2 * Real.pi * |s - s0| := by
    intro s
    have hnorm : ∀ r : ℝ, ‖(2 * Real.pi * Complex.I) * unitRay r‖ ≤ 2 * Real.pi := by
      intro r
      rw [norm_mul, norm_mul, norm_mul, Complex.norm_ofNat, Complex.norm_real,
        Real.norm_of_nonneg Real.pi_pos.le, Complex.norm_I, unitRay_norm]
      simp
    have hlip := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le
      (f := unitRay) (f' := fun r => (2 * Real.pi * Complex.I) * unitRay r)
      (s := univ) (C := 2 * Real.pi)
      (fun r _ => (hasDerivAt_unitRay r).hasDerivWithinAt)
      (fun r _ => hnorm r) convex_univ (mem_univ s0) (mem_univ s)
    simpa [dist_eq_norm, Real.norm_eq_abs] using hlip
  have harc_mem : ∀ t ∈ Icc (0 : ℝ) 1, arc t ∈ ball a (2 * δ) := by
    intro t ht
    have h1 := hray_lip (s0 + t * (s1 - s0))
    have h2 : |s0 + t * (s1 - s0) - s0| = t * |s1 - s0| := by
      rw [add_sub_cancel_left, abs_mul, abs_of_nonneg ht.1]
    have h3 : 2 * Real.pi * |s1 - s0| < δ := by
      have hpi : 0 < 2 * Real.pi := by positivity
      exact (lt_div_iff₀' hpi).mp hs
    have h4 : t * |s1 - s0| ≤ |s1 - s0| := by
      have := mul_le_mul_of_nonneg_right ht.2 (abs_nonneg (s1 - s0))
      linarith
    have h5 : 2 * Real.pi * (t * |s1 - s0|) ≤ 2 * Real.pi * |s1 - s0| :=
      mul_le_mul_of_nonneg_left h4 (by positivity)
    rw [h2] at h1
    exact Metric.mem_ball.mpr (by dsimp only [arc, a]; linarith)
  have harc_sm : ContDiff ℝ ∞ arc := by
    have hlin : ContDiff ℝ ∞ (fun t : ℝ => ((2 * Real.pi * (s0 + t * (s1 - s0)) : ℝ) : ℂ) * Complex.I) :=
      (Complex.ofRealCLM.contDiff.comp (contDiff_const.mul (contDiff_const.add
        (contDiff_id.mul contDiff_const)))).mul contDiff_const
    have hcexp : ContDiff ℝ ∞ (fun t : ℝ => Complex.exp (((2 * Real.pi * (s0 + t * (s1 - s0)) : ℝ) : ℂ) * Complex.I)) :=
      Complex.contDiff_exp.comp hlin
    simpa [arc, unitRay_eq_exp] using hcexp
  have hgp_arc : GoodPath (ball a (2 * δ)) arc :=
    ⟨harc_mem, fun t _ => (harc_sm.contDiffAt).of_le (by exact_mod_cast le_top)⟩
  have hb_mem : b ∈ ball a (2 * δ) := by
    have := harc_mem 1 (right_mem_Icc.mpr zero_le_one)
    simpa [arc, b] using this
  have hgp_seg : GoodPath (ball a (2 * δ)) (seg a b) :=
    good_seg (convex_ball a (2 * δ)) (mem_ball_self (by positivity)) hb_mem
  set x := gX.idx (f a)
  set U : ℂ → E := fun w => chartAt E x (f w)
  have hcl := pull_one_closed_sub M gX hfsm hβsm hβd hB_sub hB_dist
  obtain ⟨H, hH⟩ := hcl.exists_potential (convex_ball a (2 * δ)) isOpen_ball
  have hpot_seg := hH (seg a b) hgp_seg
  have hpot_arc := hH arc hgp_arc
  have harc0 : arc 0 = a := by simp [arc, a]
  have harc1 : arc 1 = b := by simp [arc, b]
  rw [seg_zero, seg_one] at hpot_seg
  rw [harc0, harc1] at hpot_arc
  have hnear : ∀ w ∈ ball a (2 * δ), f w ∈ (chartAt E x).source ∧ U w ∈ Bx gX (f a) := fun w hw =>
    ImplicitAtlas.Impl.Full.GW.GromovEnergyBound.Target.near_source gX (f a) (f w)
      ((hB_dist w hw).trans_le gX.δ₁le)
  have hU_sm : ∀ w ∈ ball a (2 * δ), ContDiffAt ℝ 2 U w := fun w hw => by
    have h1 : ContMDiffAt 𝓘(ℝ, E) 𝓘(ℝ, E) 2 (extChartAt 𝓘(ℝ, E) x) (f w) :=
      (contMDiffAt_extChartAt' (hnear w hw).1).of_le
        (WithTop.coe_le_coe.2 (le_top : (2 : ℕ∞) ≤ ⊤))
    exact (h1.comp w (hfsm w (hB_sub hw))).contDiffAt
  have hpull_cont : ContinuousOn (pull U (one M x)) (ball a (2 * δ)) := fun w hw =>
    (pull_smooth (hU_sm w hw) (one_smooth M gX (f a) (hnear w hw).2)).continuousAt.continuousWithinAt
  have hβ_cont : ContinuousOn β (ball a (2 * δ)) := hβsm.continuous.continuousOn
  rw [pathInt_sub hgp_seg hpull_cont hβ_cont] at hpot_seg
  rw [pathInt_sub hgp_arc hpull_cont hβ_cont] at hpot_arc
  have hp1 : pathInt (one M x) (fun t => U (seg a b t)) = pathInt (pull U (one M x)) (seg a b) :=
    pathInt_pull (fun t ht => ((hU_sm _ (hgp_seg.mem t ht)).of_le (by norm_num)).differentiableAt le_rfl)
      (fun t _ => (seg_deriv a b t).differentiableAt)
  have hp2 : pathInt (one M x) (fun t => U (arc t)) = pathInt (pull U (one M x)) arc :=
    pathInt_pull (fun t ht => ((hU_sm _ (hgp_arc.mem t ht)).of_le (by norm_num)).differentiableAt le_rfl)
      (fun t ht => (hgp_arc.hasDerivAt ht).differentiableAt)
  -- Evaluate `pathInt β arc` as `∫ s in s0..s1, ...`
  have harc_int : pathInt β arc =
      ∫ s in s0..s1, β (unitRay s) ((2 * Real.pi * Complex.I) * unitRay s) := by
    have hderiv : ∀ t : ℝ, HasDerivAt arc
        ((s1 - s0) • ((2 * Real.pi * Complex.I) * unitRay (s0 + t * (s1 - s0)))) t := by
      intro t
      have hlin : HasDerivAt (fun r : ℝ => s0 + r * (s1 - s0)) (s1 - s0) t := by
        simpa using ((hasDerivAt_id t).mul_const (s1 - s0)).const_add s0
      exact (hasDerivAt_unitRay (s0 + t * (s1 - s0))).scomp t hlin
    have hrew : pathInt β arc =
        ∫ t in (0 : ℝ)..1, (s1 - s0) *
          β (unitRay (s0 + t * (s1 - s0)))
            ((2 * Real.pi * Complex.I) * unitRay (s0 + t * (s1 - s0))) := by
      unfold pathInt
      refine intervalIntegral.integral_congr fun t _ => ?_
      rw [(hderiv t).deriv, _root_.map_smul, smul_eq_mul]
    rw [hrew]
    set ψ : ℝ → ℝ := fun s => β (unitRay s) ((2 * Real.pi * Complex.I) * unitRay s)
    by_cases hne : s1 - s0 = 0
    · have heq : s1 = s0 := sub_eq_zero.mp hne
      subst heq
      simp
    · have hsub := intervalIntegral.integral_comp_mul_add (f := ψ) (a := (0 : ℝ)) (b := 1)
        (c := s1 - s0) (d := s0) hne
      rw [smul_eq_mul] at hsub
      rw [intervalIntegral.integral_const_mul]
      have hmul : (s1 - s0) * ((s1 - s0)⁻¹ * ∫ x in (s1 - s0) * 0 + s0..(s1 - s0) * 1 + s0, ψ x) =
          ∫ x in s0..s1, ψ x := by
        rw [← mul_assoc, mul_inv_cancel₀ hne, one_mul]
        congr 1 <;> ring
      rw [← hmul]
      congr 1
      have hrew2 : (fun t : ℝ => β (unitRay (s0 + t * (s1 - s0)))
          ((2 * Real.pi * Complex.I) * unitRay (s0 + t * (s1 - s0)))) =
          fun t : ℝ => ψ ((s1 - s0) * t + s0) := by
        funext t
        have harg : s0 + t * (s1 - s0) = (s1 - s0) * t + s0 := by ring
        rw [harg]
      rw [hrew2]
      exact hsub
  unfold edgeDiff
  rw [segInt_eq, hp1]
  rw [hp2]
  linarith

/-! ### Main Stokes comparison theorem for two smooth caps of the same loop -/

theorem omegaHomWith_gluedClass (M : GW.ClosedSymplectic E X) (gX : GoodAtlas E X)
    (D : DiskChain) {x : X} (l : NullLoop M x) (u v : Cap l.loop) (f g : ℂ → X)
    (hf : SmoothDisk M u f) (hg : SmoothDisk M v g) :
    omegaHomWith M gX (gluedClass D v u) = diskArea M g - diskArea M f := by
  obtain ⟨Rf, βf, h1Rf, hfsm, hβfsm, hβfd, hβfint⟩ := exists_disk_primitive M hf
  obtain ⟨Rg, βg, h1Rg, hgsm, hβgsm, hβgd, hβgint⟩ := exists_disk_primitive M hg
  have hfc_cl : ContinuousOn f (closedBall (0 : ℂ) ((1 + Rf) / 2)) := fun z hz =>
    (hfsm z (closedBall_subset_ball (by linarith) hz)).continuousAt.continuousWithinAt
  have hgc_cl : ContinuousOn g (closedBall (0 : ℂ) ((1 + Rg) / 2)) := fun z hz =>
    (hgsm z (closedBall_subset_ball (by linarith) hz)).continuousAt.continuousWithinAt
  have hεpos : 0 < min gX.δ gX.δ₁ := lt_min gX.δpos gX.δ₁pos
  obtain ⟨df, hdfpos, hucf⟩ := Metric.uniformContinuousOn_iff.1
    ((isCompact_closedBall (0 : ℂ) ((1 + Rf) / 2)).uniformContinuousOn_of_continuous hfc_cl)
    (min gX.δ gX.δ₁) hεpos
  obtain ⟨dg, hdgpos, hucg⟩ := Metric.uniformContinuousOn_iff.1
    ((isCompact_closedBall (0 : ℂ) ((1 + Rg) / 2)).uniformContinuousOn_of_continuous hgc_cl)
    (min gX.δ gX.δ₁) hεpos
  set δ := min (min (df / 2) (dg / 2)) (min ((Rf - 1) / 8) ((Rg - 1) / 8)) with hδdef
  have hδpos : 0 < δ := lt_min (lt_min (half_pos hdfpos) (half_pos hdgpos))
    (lt_min (by linarith) (by linarith))
  have hδRf : 2 * δ < (Rf - 1) / 2 := by
    have : δ ≤ (Rf - 1) / 8 := (min_le_right _ _).trans (min_le_left _ _)
    linarith
  have hδRg : 2 * δ < (Rg - 1) / 2 := by
    have : δ ≤ (Rg - 1) / 8 := (min_le_right _ _).trans (min_le_right _ _)
    linarith
  have hucf' : ∀ w1 ∈ closedBall (0 : ℂ) ((1 + Rf) / 2), ∀ w2 ∈ closedBall (0 : ℂ) ((1 + Rf) / 2),
      dist w1 w2 < 2 * δ → dist (f w1) (f w2) < min gX.δ gX.δ₁ := fun w1 h1 w2 h2 hd => by
    have : δ ≤ df / 2 := (min_le_left _ _).trans (min_le_left _ _)
    exact hucf w1 h1 w2 h2 (by linarith)
  have hucg' : ∀ w1 ∈ closedBall (0 : ℂ) ((1 + Rg) / 2), ∀ w2 ∈ closedBall (0 : ℂ) ((1 + Rg) / 2),
      dist w1 w2 < 2 * δ → dist (g w1) (g w2) < min gX.δ gX.δ₁ := fun w1 h1 w2 h2 hd => by
    have : δ ≤ dg / 2 := (min_le_left _ _).trans (min_le_right _ _)
    exact hucg w1 h1 w2 h2 (by linarith)
  -- Open cover of `CappingDisk` by balls of radius `δ / 2`
  have hUo : ∀ i : CappingDisk, IsOpen (Metric.ball i (δ / 2)) := fun _ => isOpen_ball
  have hUc : ∀ y : CappingDisk, ∃ i : CappingDisk, y ∈ Metric.ball i (δ / 2) := fun y =>
    ⟨y, mem_ball_self (half_pos hδpos)⟩
  have hsmallD : ∀ᶠ m in atTop, Carried
      (fun ρ : C(DeltaQ 2, CappingDisk) => (∃ i : CappingDisk, range ρ ⊆ Metric.ball i (δ / 2)) ∧
        range ρ ⊆ univ)
      (Sp CappingDisk 2 m (toQ 2 D.chain)) :=
    eventually_small _ hUo hUc ((carried_any _).mono fun _ _ => subset_univ _)
  -- Also require `Sp (DeltaQ 1) 1 m (simplexChain id 1)` to have mesh `< δ / (4π)`
  have hmesh_rim : ∀ᶠ m in atTop,
      2 * ((((1 : ℕ) : ℝ) / (((1 : ℕ) : ℝ) + 1)) ^ m * 1) < δ / (2 * Real.pi) := by
    have hpow := tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num : (0 : ℝ) ≤ ((1 : ℕ) : ℝ) / (((1 : ℕ) : ℝ) + 1))
      (by norm_num : ((1 : ℕ) : ℝ) / (((1 : ℕ) : ℝ) + 1) < 1)
    have hpos : 0 < δ / (4 * Real.pi) := by positivity
    filter_upwards [hpow.eventually (gt_mem_nhds hpos)] with m hm
    have hpi : 0 < Real.pi := Real.pi_pos
    rw [mul_one]
    have h2 : δ / (4 * Real.pi) = (δ / (2 * Real.pi)) / 2 := by ring
    linarith
  have hval_ev := omegaVal_spec M gX (diskChain D v - diskChain D u) (gluedCycle D v u)
  obtain ⟨m, ⟨hm_small, hm_mesh⟩, hm_val⟩ := ((hsmallD.and hmesh_rim).and hval_ev).exists
  -- Rewrite LHS at this `m`
  change omegaVal M gX (relClass (diskChain D v - diskChain D u) (gluedCycle D v u)) =
    diskArea M g - diskArea M f
  rw [← hm_val]
  unfold diskChain
  rw [map_sub, map_sub, map_sub, toQ_push, toQ_push, Sp_natural, Sp_natural, ev_onL, ev_onL]
  set c2 : (CQ CappingDisk).X 2 := Sp CappingDisk 2 m (toQ 2 D.chain)
  set Wf : CappingDisk → CappingDisk → ℝ := fun a b => segInt βf a.1 b.1 + edgeDiff M gX f a.1 b.1
  set Wg : CappingDisk → CappingDisk → ℝ := fun a b => segInt βg a.1 b.1 + edgeDiff M gX g a.1 b.1
  have htri_f : ev (fun σ => valX M gX (u.val.comp σ)) c2 =
      (ev (fun e : C(DeltaQ 1, CappingDisk) => Wf (e (vtx 1 0)) (e (vtx 1 1))) ∘ₗ dL 1) c2 := by
    refine eq_of_carried hm_small _ _ fun σ hσ => ?_
    obtain ⟨i, hi⟩ := hσ.1
    have hdist : ∀ j k : Fin 3, dist (σ (vtx 2 j)).1 (σ (vtx 2 k)).1 < δ := by
      intro j k
      have hj : dist (σ (vtx 2 j)) i < δ / 2 := hi (mem_range_self _)
      have hk : dist (σ (vtx 2 k)) i < δ / 2 := hi (mem_range_self _)
      have := dist_triangle_right (σ (vtx 2 j)) (σ (vtx 2 k)) i
      exact lt_of_le_of_lt this (by linarith)
    rw [ev_simplex, LinearMap.comp_apply, ev_dL2]
    change V3 M gX (u.val (σ (vtx 2 0))) (u.val (σ (vtx 2 1))) (u.val (σ (vtx 2 2))) =
      Wf (σ (vtx 2 1)) (σ (vtx 2 2)) - Wf (σ (vtx 2 0)) (σ (vtx 2 2)) + Wf (σ (vtx 2 0)) (σ (vtx 2 1))
    rw [← hf.1, ← hf.1, ← hf.1]
    have h0cl : (σ (vtx 2 0)).1 ∈ closedBall (0 : ℂ) 1 := by
      simpa [Metric.mem_closedBall] using (σ (vtx 2 0)).2
    have h := triangle_coboundary M gX h1Rf hδpos hδRf hfsm hβfsm hβfd hucf' h0cl
      (hdist 1 0) (hdist 2 0) (hdist 2 1)
    dsimp only [Wf]
    linarith
  have htri_g : ev (fun σ => valX M gX (v.val.comp σ)) c2 =
      (ev (fun e : C(DeltaQ 1, CappingDisk) => Wg (e (vtx 1 0)) (e (vtx 1 1))) ∘ₗ dL 1) c2 := by
    refine eq_of_carried hm_small _ _ fun σ hσ => ?_
    obtain ⟨i, hi⟩ := hσ.1
    have hdist : ∀ j k : Fin 3, dist (σ (vtx 2 j)).1 (σ (vtx 2 k)).1 < δ := by
      intro j k
      have hj : dist (σ (vtx 2 j)) i < δ / 2 := hi (mem_range_self _)
      have hk : dist (σ (vtx 2 k)) i < δ / 2 := hi (mem_range_self _)
      have := dist_triangle_right (σ (vtx 2 j)) (σ (vtx 2 k)) i
      exact lt_of_le_of_lt this (by linarith)
    rw [ev_simplex, LinearMap.comp_apply, ev_dL2]
    change V3 M gX (v.val (σ (vtx 2 0))) (v.val (σ (vtx 2 1))) (v.val (σ (vtx 2 2))) =
      Wg (σ (vtx 2 1)) (σ (vtx 2 2)) - Wg (σ (vtx 2 0)) (σ (vtx 2 2)) + Wg (σ (vtx 2 0)) (σ (vtx 2 1))
    rw [← hg.1, ← hg.1, ← hg.1]
    have h0cl : (σ (vtx 2 0)).1 ∈ closedBall (0 : ℂ) 1 := by
      simpa [Metric.mem_closedBall] using (σ (vtx 2 0)).2
    have h := triangle_coboundary M gX h1Rg hδpos hδRg hgsm hβgsm hβgd hucg' h0cl
      (hdist 1 0) (hdist 2 0) (hdist 2 1)
    dsimp only [Wg]
    linarith
  rw [htri_g, htri_f]
  -- Simplify `dL 1 c2` to `onL 1 γ_rim b1`
  set γ_rim : C(DeltaQ 1, CappingDisk) := rim.comp (toStd 1)
  set b1 : (CQ (DeltaQ 1)).X 1 := Sp (DeltaQ 1) 1 m (simplexChain (ContinuousMap.id (DeltaQ 1)) 1)
  have hd_eq : dL 1 c2 = onL 1 γ_rim b1 := by
    change dL 1 (Sp CappingDisk 2 m (toQ 2 D.chain)) = _
    rw [Sp_d, toQ_boundary, D.oriented, toQ_single, one_zsmul]
    have h1 : simplexChain γ_rim 1 = onL 1 γ_rim (simplexChain (ContinuousMap.id (DeltaQ 1)) 1) := by
      rw [onL_simplex, ContinuousMap.comp_id]
    rw [show rim.comp (toStd 1) = γ_rim from rfl, h1, Sp_natural]
  simp only [LinearMap.comp_apply]
  rw [hd_eq, ev_onL, ev_onL, ← LinearMap.sub_apply]
  -- Define antiderivative `F(s) = ∫ t in 0..s, (ψg t - ψf t)`
  set ψf : ℝ → ℝ := fun s => βf (unitRay s) ((2 * Real.pi * Complex.I) * unitRay s)
  set ψg : ℝ → ℝ := fun s => βg (unitRay s) ((2 * Real.pi * Complex.I) * unitRay s)
  have hψf_cont : Continuous ψf := by
    have hr : Continuous unitRay :=
      continuous_subtype_val.comp (Circle.exp.continuous.comp (continuous_const.mul continuous_id))
    exact (hβfsm.continuous.comp hr).clm_apply (continuous_const.mul hr)
  have hψg_cont : Continuous ψg := by
    have hr : Continuous unitRay :=
      continuous_subtype_val.comp (Circle.exp.continuous.comp (continuous_const.mul continuous_id))
    exact (hβgsm.continuous.comp hr).clm_apply (continuous_const.mul hr)
  set F : DeltaQ 1 → ℝ := fun q => ∫ s in (0 : ℝ)..(co q 1 : ℝ), (ψg s - ψf s)
  have hmesh1 := Sp_mesh m (ContinuousMap.id (DeltaQ 1)) 1 zero_le_one (mesh_id 1)
  have hdiff_ev :
      (ev (fun τ : C(DeltaQ 1, DeltaQ 1) =>
          Wg ((γ_rim.comp τ) (vtx 1 0)) ((γ_rim.comp τ) (vtx 1 1))) -
        ev (fun τ : C(DeltaQ 1, DeltaQ 1) =>
          Wf ((γ_rim.comp τ) (vtx 1 0)) ((γ_rim.comp τ) (vtx 1 1)))) b1 =
      (ev (fun p : C(DeltaQ 0, DeltaQ 1) => F (p (vtx 0 0))) ∘ₗ dL 0) b1 := by
    refine eq_of_carried hmesh1 _ _ fun τ hτ => ?_
    rw [LinearMap.sub_apply, ev_simplex, ev_simplex, LinearMap.comp_apply, ev_dL1]
    set s0 : ℝ := (co (τ (vtx 1 0)) 1 : ℝ)
    set s1 : ℝ := (co (τ (vtx 1 1)) 1 : ℝ)
    have hγ : ∀ q : DeltaQ 1, (γ_rim q).1 = unitRay (co q 1 : ℝ) := fun _ => rfl
    have hdist_s : |s1 - s0| < δ / (2 * Real.pi) := by
      have hr : (0 : ℝ) ≤ (((1 : ℕ) : ℝ) / (((1 : ℕ) : ℝ) + 1)) ^ m * 1 := by positivity
      have hmd := mesh_dist hτ hr (by positivity : 0 < δ / (2 * Real.pi)) hm_mesh (vtx 1 1) (vtx 1 0)
      have hle : dist (co (τ (vtx 1 1)) 1) (co (τ (vtx 1 0)) 1) ≤
          dist (α := Param 1) (τ (vtx 1 1)) (τ (vtx 1 0)) := dist_le_pi_dist _ _ 1
      have hlt := lt_of_le_of_lt hle hmd
      rwa [NNReal.dist_eq] at hlt
    have hfg_ray : ∀ s : ℝ, f (unitRay s) = g (unitRay s) := by
      intro s
      set z : LoopCircle := ⟨unitRay s, unitRay_norm s⟩
      have hf1 : f (unitRay s) = u.val (boundaryPoint z) := hf.1 (boundaryPoint z)
      have hg1 : g (unitRay s) = v.val (boundaryPoint z) := hg.1 (boundaryPoint z)
      rw [hf1, hg1, u.property z, v.property z]
    have hbf := boundary_arc_identity M gX h1Rf hδpos hδRf hfsm hβfsm hβfd hucf' hdist_s
    have hbg := boundary_arc_identity M gX h1Rg hδpos hδRg hgsm hβgsm hβgd hucg' hdist_s
    have heq_f_g_1 : Fx M gX (g (unitRay s0)) (g (unitRay s0)) (g (unitRay s1)) =
        Fx M gX (f (unitRay s0)) (f (unitRay s0)) (f (unitRay s1)) := by
      rw [hfg_ray s0, hfg_ray s1]
    have heq_f_g_2 :
        pathInt (one M (gX.idx (g (unitRay s0))))
          (fun t => chartAt E (gX.idx (g (unitRay s0))) (g (unitRay (s0 + t * (s1 - s0))))) =
        pathInt (one M (gX.idx (f (unitRay s0))))
          (fun t => chartAt E (gX.idx (f (unitRay s0))) (f (unitRay (s0 + t * (s1 - s0))))) := by
      rw [hfg_ray s0]
      congr 1
      funext t
      rw [hfg_ray (s0 + t * (s1 - s0))]
    have hF_sub : F (τ (vtx 1 1)) - F (τ (vtx 1 0)) =
        (∫ s in s0..s1, ψg s) - ∫ s in s0..s1, ψf s := by
      dsimp only [F]
      rw [← intervalIntegral.integral_sub (hψg_cont.intervalIntegrable _ _)
        (hψf_cont.intervalIntegrable _ _)]
      have hadd := intervalIntegral.integral_add_adjacent_intervals
        ((hψg_cont.sub hψf_cont).intervalIntegrable (μ := volume) 0 s0)
        ((hψg_cont.sub hψf_cont).intervalIntegrable (μ := volume) s0 s1)
      linarith
    dsimp only [Wg, Wf, ContinuousMap.comp_apply]
    rw [hγ, hγ, hbg, hbf, heq_f_g_1, heq_f_g_2, hF_sub]
    ring
  rw [hdiff_ev, LinearMap.comp_apply]
  change ev (fun p : C(DeltaQ 0, DeltaQ 1) => F (p (vtx 0 0)))
    (dL 0 (Sp (DeltaQ 1) 1 m (simplexChain (ContinuousMap.id (DeltaQ 1)) 1))) = _
  rw [Sp_d, Sp_zero_deg, ev_dL1]
  simp only [ContinuousMap.id_apply, F, vtx_co, if_pos rfl, if_neg (by decide : (1 : Fin 2) ≠ 0),
    ite_true, NNReal.coe_one, NNReal.coe_zero, intervalIntegral.integral_same, sub_zero,
    intervalIntegral.integral_sub (hψg_cont.intervalIntegrable _ _) (hψf_cont.intervalIntegrable _ _)]
  rw [hβgint, hβfint]

end Homomorphism

/-- Existence of the symplectic area homomorphism `Φ : H₂(X; ℤ) →+ ℝ` matching
`diskArea M g - diskArea M f` on every pair of smooth caps of the same smooth loop. -/
theorem exists_omegaHom
    {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {X : Type} [TopologicalSpace X] [ChartedSpace E X]
    (M : GW.ClosedSymplectic E X) :
    ∃ Φ : GW.H₂ X →+ ℝ,
      ∀ (D : DiskChain) {x : X} (l : NullLoop M x) (u v : Cap l.loop) (f g : ℂ → X),
        SmoothDisk M u f → SmoothDisk M v g →
        Φ (gluedClass D v u) = diskArea M g - diskArea M f := by
  haveI := M.symp.manifold
  haveI := M.hausdorff
  haveI := M.compact
  haveI : SecondCountableTopology X := ChartedSpace.secondCountable_of_sigmaCompact E X
  letI : MetricSpace X := TopologicalSpace.metrizableSpaceMetric X
  obtain ⟨gX, _⟩ := ImplicitAtlas.Impl.Full.GW.GromovEnergyBound.Mesh.exists_good E X 1 one_pos
  exact ⟨omegaHomWith M gX, fun D _ l u v f g hf hg =>
    omegaHomWith_gluedClass M gX D l u v f g hf hg⟩

end ImplicitAtlas.Impl.Full.XP.Completion.HamiltonianFloer.CappedGeometry.AreaAction.AreaPeriod
end
