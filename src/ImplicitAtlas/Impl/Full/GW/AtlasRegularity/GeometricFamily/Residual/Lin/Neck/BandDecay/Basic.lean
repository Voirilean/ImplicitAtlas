import ImplicitAtlas.Specs.Full.GW.AtlasFamilyLinearNeckV2
import ImplicitAtlas.Impl.Full.GW.AtlasRegularity.GeometricFamily.Residual.Lin.Neck.BandDecay.Match

/-!
# Pardon (B.6.3) · Pointwise `O(e^{-S})` Decay on Neck Transition Bands

Proves `ImplicitAtlas.Full.GW.AtlasFamilyLinearNeckV2.FiniteNeckBandPointwiseDecay`:
on both transition bands `[S - 1, S + 1]` and `[5S - 1, 5S + 1]` of a finite bubble neck
(`p.1 j ≠ 0`), the linearized residual `g.neckForm p (kernelDefect w p x) j true` and its
covariant jet `G w` up to order `g.D.k - 1` satisfy pointwise `frameNormSq ≤ C * exp (-2 * S)`
a.e. on the period rectangle, uniformly as `p → 0`.
-/

noncomputable section

set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxRecDepth 4000

open scoped Manifold ContDiff Topology
open Set Filter MeasureTheory
open ImplicitAtlas.Full ImplicitAtlas.Full.GW ImplicitAtlas.Full.GW.Vertical
open ImplicitAtlas.Full.GW.AtlasRegularityStages
open ImplicitAtlas.Full.GW.AtlasFamily ImplicitAtlas.Full.GW.AtlasFamilyResidual
open ImplicitAtlas.Full.GW.AtlasFamilyLinearNeck ImplicitAtlas.Full.GW.AtlasFamilyLinearNeckV2
open ImplicitAtlas.Full.AN ImplicitAtlas.Full.EL ImplicitAtlas.Full.DM
open ImplicitAtlas.Impl.Full.GW.AtlasRegularity.GeometricFamily.Residual.Lin.Core
open ImplicitAtlas.Impl.Full.GW.AtlasRegularity.GeometricFamily.Residual.Zero.NeckGeom
open ImplicitAtlas.Impl.Full.GW.AtlasRegularity.GeometricFamily.Residual.Zero.Neck
open ImplicitAtlas.Impl.Full.GW.AtlasRegularity.GeometricFamily.Residual.Zero.NeckBound
open ImplicitAtlas.Impl.Full.GW.AtlasRegularity.GeometricFamily.Residual.Zero.Analytic
open ImplicitAtlas.Impl.Full.GW.AtlasRegularity.GeometricFamily.Plumbing
open ImplicitAtlas.Impl.Full.GW.AtlasRegularity.GeometricFamily.Fibres.Insert
open ImplicitAtlas.Impl.Full.GW.AtlasRegularity.GeometricFamily.Residual.Lin.Neck.BandDecay.Model
open ImplicitAtlas.Impl.Full.GW.AtlasRegularity.GeometricFamily.Residual.Lin.Neck.BandDecay.Small
open ImplicitAtlas.Impl.Full.GW.AtlasRegularity.GeometricFamily.Residual.Lin.Neck.BandDecay.Match

namespace ImplicitAtlas.Impl.Full.GW.AtlasRegularity.GeometricFamily.Residual.Lin.Neck.BandDecay.Basic

variable {I : Context} {g : G I} {w : W g}

/-! ### 1. Restricting `HasCovJet` to an open subset and shifting into `closedBall 0 3` -/

private lemma chartWeakCovWord_zero_mono {ι : Type*} [Fintype ι] {U V : Set PlaneCoord}
    (hVU : V ⊆ U) (hV : MeasurableSet V) {f : PlaneCoord → ι → ℝ} :
    ∀ (u : List (Fin 2)) (h : PlaneCoord → ι → ℝ),
      chartWeakCovWord U 0 u f h → chartWeakCovWord V 0 u f h
  | [], _, h => ae_restrict_of_ae_restrict_of_subset hVU h
  | _ :: u, _, ⟨h_prev, hprev, hd⟩ =>
    ⟨h_prev, chartWeakCovWord_zero_mono hVU hV u h_prev hprev,
      (chartWeakCovDeriv_zero_iff _ _ _).mpr fun i =>
        chartWeakDeriv_subset hVU hV ((chartWeakCovDeriv_zero_iff _ _ _).mp hd i)⟩

private lemma hasCovJet_zero_mono {ι : Type*} [Fintype ι] {U V : Set PlaneCoord}
    (hVU : V ⊆ U) (hV : MeasurableSet V) {k : ℕ} {f : PlaneCoord → ι → ℝ}
    {G : List (Fin 2) → PlaneCoord → ι → ℝ} (hG : HasCovJet U 0 k f G) :
    HasCovJet V 0 k f G := fun word hw =>
  chartWeakCovWord_zero_mono hVU hV word (G word) (hG word hw)

private lemma disc_sub_int' (y : PlaneCoord) (n : ℤ) :
    disc (y - (n : ℝ) • planeDir 0) = disc y := by
  rw [disc_eq_exp, disc_eq_exp]
  have h0 : (y - (n : ℝ) • planeDir 0) 0 = y 0 - (n : ℝ) := by
    simp [planeDir, EuclideanSpace.single_apply]
  have h1 : (y - (n : ℝ) • planeDir 0) 1 = y 1 := by
    simp [planeDir, EuclideanSpace.single_apply]
  rw [h0, h1]
  have hexp : (-(y 1 : ℂ) + -(2 * Real.pi * ((y 0 - (n : ℝ) : ℝ) : ℂ)) * Complex.I) =
      (-(y 1 : ℂ) + -(2 * Real.pi * (y 0 : ℂ)) * Complex.I) +
        (n : ℂ) * (2 * Real.pi * Complex.I) := by
    push_cast; ring
  rw [hexp, Complex.exp_add, Complex.exp_int_mul_two_pi_mul_I, mul_one]

private lemma ldom_sub_int {x : w.K} {j : Fin g.D.N} {b : Bool} {ε : ℝ} {z : PlaneCoord}
    (n : ℤ) (hz : (ε, z - (n : ℝ) • planeDir 0) ∈ ldom g w x j b) :
    (ε, z) ∈ ldom g w x j b := by
  have hshift_z1 : (z - (n : ℝ) • planeDir 0) 1 = z 1 := by
    simp [planeDir, EuclideanSpace.single_apply]
  have hvb : vb g j b (ε, z - (n : ℝ) • planeDir 0) = vb g j b (ε, z) := by rw [vb_period]
  have hξ : ξb g w x j b (ε, z - (n : ℝ) • planeDir 0) = ξb g w x j b (ε, z) := by
    unfold ξb; dsimp only; rw [disc_sub_int', hvb, hshift_z1]
  have hvt : vt g w x j b ((ε, 0), z - (n : ℝ) • planeDir 0) = vt g w x j b ((ε, 0), z) := by
    unfold vt; dsimp only; rw [hvb, hξ]
  have hmem : ((ε, 0), z - (n : ℝ) • planeDir 0) ∈ tdom g w x j b := hz
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · refine ⟨by simpa [disc_sub_int'] using hmem.1.1,
      by simpa [disc_sub_int'] using hmem.1.2.1,
      by simpa [hvb] using hmem.1.2.2.1,
      by simpa [disc_sub_int', hvb] using hmem.1.2.2.2⟩
  · dsimp only; rw [← hvb, ← hξ]; exact hmem.2.1
  · dsimp only; rw [← hvb, ← hξ]; exact hmem.2.2.1
  · dsimp only; rw [← hvt]; exact hmem.2.2.2.1
  · dsimp only; rw [← hvt, ← hvb]; exact hmem.2.2.2.2

private lemma shift_mem_closedBall3 {z : PlaneCoord} (hz1 : |z 1| ≤ 2) :
    z - ((Int.floor (z 0) : ℤ) : ℝ) • planeDir 0 ∈ Metric.closedBall (0 : PlaneCoord) 3 := by
  set n : ℤ := Int.floor (z 0)
  set z' := z - (n : ℝ) • planeDir 0
  have h0 : z' 0 = z 0 - (n : ℝ) := by simp [z', planeDir, EuclideanSpace.single_apply]
  have h1 : z' 1 = z 1 := by simp [z', planeDir, EuclideanSpace.single_apply]
  have h0_lo : 0 ≤ z' 0 := by rw [h0]; linarith [Int.floor_le (z 0)]
  have h0_hi : z' 0 ≤ 1 := by rw [h0]; linarith [Int.lt_floor_add_one (z 0)]
  have hsq : ‖z'‖ ^ 2 ≤ 3 ^ 2 := by
    rw [EuclideanSpace.norm_eq, Real.sq_sqrt (Finset.sum_nonneg fun _ _ => sq_nonneg _),
      Fin.sum_univ_two]
    have ha : ‖z' 0‖ ^ 2 ≤ 1 := by
      rw [Real.norm_eq_abs, sq_abs]; nlinarith
    have hb : ‖z' 1‖ ^ 2 ≤ 4 := by
      rw [Real.norm_eq_abs, sq_abs, h1]
      have := sq_le_sq.mpr (by simpa using hz1 : |z 1| ≤ |2|)
      linarith
    linarith
  rw [Metric.mem_closedBall, dist_zero_right]
  nlinarith [norm_nonneg z']

private lemma ldom_strip_eventually (hg : g.Good) {x : w.K} {j : Fin g.D.N}
    (hSmooth : NodeBranchSmoothAt g w x j) (b : Bool) :
    ∀ᶠ ε in 𝓝 (0 : ℝ), ∀ z : PlaneCoord, |z 1| ≤ 2 → (ε, z) ∈ ldom g w x j b := by
  have hsub : ({(0 : ℝ)} : Set ℝ) ×ˢ Metric.closedBall (0 : PlaneCoord) 3 ⊆ ldom g w x j b := by
    rintro ⟨ε, z⟩ ⟨hε, _⟩
    rw [mem_singleton_iff] at hε
    subst hε
    exact zero_mem_ldom hg w x j b z
  obtain ⟨u, v, hu, _, h0u, hKv, huv⟩ :=
    generalized_tube_lemma (isCompact_singleton (x := (0 : ℝ)))
      (isCompact_closedBall (0 : PlaneCoord) 3) (ldom_open hg hSmooth b) hsub
  filter_upwards [hu.mem_nhds (h0u (mem_singleton _))] with ε hε z hz1
  exact ldom_sub_int (Int.floor (z 0)) (huv ⟨hε, hKv (shift_mem_closedBall3 hz1)⟩)

private lemma dirDerivWord_neg (h : PlaneCoord → ℝ) :
    ∀ word : List (Fin 2), dirDerivWord word (fun y => -h y) = fun y => -dirDerivWord word h y
  | [] => rfl
  | d :: word => by
    funext y
    change fderiv ℝ (dirDerivWord word (fun y => -h y)) y (planeDir d) =
      -(fderiv ℝ (dirDerivWord word h) y (planeDir d))
    rw [dirDerivWord_neg h word, fderiv_neg, ContinuousLinearMap.neg_apply]

/-! ### 2. Main theorem: `FiniteNeckBandPointwiseDecay` -/

theorem proved : FiniteNeckBandPointwiseDecay := by
  intro I g w σ hg hw _ x j hSmooth
  letI : FiniteDimensional ℝ I.V := I.J.ac.finite
  set k := g.D.k - 1
  choose M hM0 hM using fun (b : Bool) (a : Fin 2) (i : Fin (Module.finrank ℝ I.V)) =>
    Lb_small hg hSmooth b a (cst a) i k
  set M0 : ℝ := ∑ b : Bool, ∑ a : Fin 2, ∑ i : Fin (Module.finrank ℝ I.V), M b a i
  have hMle : ∀ b a i, M b a i ≤ M0 := fun b a i => by
    refine le_trans ?_ (Finset.single_le_sum
      (f := fun b => ∑ a : Fin 2, ∑ i : Fin (Module.finrank ℝ I.V), M b a i)
      (fun _ _ => Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => hM0 _ _ _)
      (Finset.mem_univ b))
    refine le_trans ?_ (Finset.single_le_sum
      (f := fun a => ∑ i : Fin (Module.finrank ℝ I.V), M b a i)
      (fun _ _ => Finset.sum_nonneg fun _ _ => hM0 _ _ _) (Finset.mem_univ a))
    exact Finset.single_le_sum (f := fun i => M b a i) (fun _ _ => hM0 _ _ _) (Finset.mem_univ i)
  have hM0_nonneg : 0 ≤ M0 :=
    Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => hM0 _ _ _
  set C : ℝ := (Fintype.card (Fin 2 × G.UnitFrame (I := I)) : ℝ) * M0 ^ 2
  refine ⟨C, mul_nonneg (Nat.cast_nonneg _) (sq_nonneg _), ?_⟩
  have ht : Tendsto (fun p : g.D.P => ‖p.1 j‖ ^ (1/6 : ℝ)) (𝓝 0) (𝓝 0) := by
    have hc : Continuous (fun p : g.D.P => ‖p.1 j‖ ^ (1/6 : ℝ)) :=
      (((continuous_apply j).comp continuous_fst).norm).rpow_const
        (fun _ => Or.inr (by norm_num))
    have h0 := hc.tendsto 0
    have e : ‖(0 : g.D.P).1 j‖ ^ (1/6 : ℝ) = 0 := by
      rw [show (0 : g.D.P).1 j = 0 from rfl, norm_zero, Real.zero_rpow (by norm_num)]
    rwa [e] at h0
  have hall_small : ∀ᶠ ε in 𝓝 (0 : ℝ), ∀ b a i, ∀ z ∈ Metric.closedBall (0 : PlaneCoord) 3,
      ∀ word : List (Fin 2), word.length ≤ k →
        |dirDerivWord word (fun y => Lb g w x j b a (cst a) i (ε, y)) z| ≤ M b a i * |ε| :=
    eventually_all.mpr fun b => eventually_all.mpr fun a => eventually_all.mpr fun i => hM b a i
  have hall_dom : ∀ᶠ ε in 𝓝 (0 : ℝ), ∀ b : Bool, ∀ z : PlaneCoord, |z 1| ≤ 2 →
      (ε, z) ∈ ldom g w x j b :=
    eventually_all.mpr fun b => ldom_strip_eventually hg hSmooth b
  filter_upwards [omega_nhds hg, hw.2.2.2.2.2, line_domains hw,
    ht.eventually (hall_small.and hall_dom)] with p hp hgood hline hε_all ha
  have hεp : ‖p.1 j‖ ^ (1/6 : ℝ) = Real.exp (-length (p.1 j)) := by
    rw [Real.rpow_def_of_pos (norm_pos_iff.mpr ha)]
    unfold length; congr 1; ring
  have hsmall_p := hε_all.1
  have hdom_p := hε_all.2
  rw [hεp] at hsmall_p hdom_p
  set S := length (p.1 j)
  set ε := Real.exp (-S)
  set f := g.neckForm p (kernelDefect w p x) j true
  have hS : 4 < S := ((hg.2.2.1.2 p hp).2.2 j).1 ha
  have hεpos : 0 < ε := Real.exp_pos (-S)
  have hEq := hgood.2.1
  have hins := hgood.2.2.1 x
  have hline_x := hline (w.pre p x)
  have hC_eq : (Fintype.card (Fin 2 × G.UnitFrame (I := I)) : ℝ) * (M0 * ε) ^ 2 =
      C * Real.exp (-2 * S) := by
    have hεsq : ε ^ 2 = Real.exp (-2 * S) := by
      rw [show ε = Real.exp (-S) from rfl, sq, ← Real.exp_add]; congr 1; ring
    calc (Fintype.card (Fin 2 × G.UnitFrame (I := I)) : ℝ) * (M0 * ε) ^ 2
        = ((Fintype.card (Fin 2 × G.UnitFrame (I := I)) : ℝ) * M0 ^ 2) * ε ^ 2 := by ring
      _ = C * Real.exp (-2 * S) := by rw [hεsq]
  -- Left open sub-strip `U_L = {y | S - 2 < y 1 < S + 2}`
  let U_L : Set PlaneCoord := {y | S - 2 < y 1 ∧ y 1 < S + 2}
  have hUL_open : IsOpen U_L :=
    (isOpen_lt continuous_const coord1_cont).inter (isOpen_lt coord1_cont continuous_const)
  have hUL_sub : U_L ⊆ (PieceKind.bubbleNeck S).region.strip := fun y hy =>
    ⟨by linarith [hy.1], by linarith [hy.2]⟩
  have hf_L : ∀ y ∈ U_L, ∀ l : Fin 2 × G.UnitFrame (I := I),
      f y l = Lb g w x j true l.1 (cst l.1) l.2 (ε, y - plane S 0) := by
    intro y hy l
    have hz1 : |(y - plane S 0) 1| ≤ 2 := by
      rw [show (y - plane S 0) 1 = y 1 - S by simp [plane], abs_le]
      exact ⟨by linarith [hy.1], by linarith [hy.2]⟩
    exact lin_left hg hSmooth hp hEq hins hline_x ha (by linarith [hy.1]) (by linarith [hy.2])
      (hdom_p true _ hz1) l.1 l.2
  have hf_L_smooth : ∀ l : Fin 2 × G.UnitFrame (I := I), ContDiffOn ℝ ∞ (fun y => f y l) U_L := by
    intro l
    have h1 : ContDiffOn ℝ ∞ (fun y => Lb g w x j true l.1 (cst l.1) l.2 (ε, y - plane S 0)) U_L :=
      (Lb_smooth hg hSmooth true l.1 (cst l.1) l.2).comp
        (contDiff_const.prod (contDiff_id.sub contDiff_const)).contDiffOn fun y hy => by
          refine hdom_p true _ ?_
          rw [show (y - plane S 0) 1 = y 1 - S by simp [plane], abs_le]
          exact ⟨by linarith [hy.1], by linarith [hy.2]⟩
    exact h1.congr fun y hy => hf_L y hy l
  have hbound_L : ∀ y ∈ U_L, ∀ word : List (Fin 2), word.length ≤ k →
      ∀ l : Fin 2 × G.UnitFrame (I := I), |classicalJet f word y l| ≤ M0 * ε := by
    intro y hy word hw_len l
    unfold classicalJet
    rw [dirDerivWord_eqOn hUL_open (fun y' hy' => hf_L y' hy' l) word hy]
    rw [congrFun (dirDerivWord_comp_sub (plane S 0)
      (fun z => Lb g w x j true l.1 (cst l.1) l.2 (ε, z)) word) y]
    set z := y - plane S 0
    have hz1 : |z 1| ≤ 2 := by
      rw [show z 1 = y 1 - S by simp [z, plane], abs_le]
      exact ⟨by linarith [hy.1], by linarith [hy.2]⟩
    set n : ℤ := Int.floor (z 0)
    have hper_eq : EqOn (fun z' => Lb g w x j true l.1 (cst l.1) l.2 (ε, z'))
        (fun z' => Lb g w x j true l.1 (cst l.1) l.2 (ε, z' - (n : ℝ) • planeDir 0))
        {z' : PlaneCoord | -2 < z' 1 ∧ z' 1 < 2} := fun z' hz' =>
      (Lb_period hg hSmooth true l.1 (cst l.1) l.2 n
        (hdom_p true z' (abs_le.mpr ⟨by linarith [hz'.1], by linarith [hz'.2]⟩))).symm
    have hW_open : IsOpen {z' : PlaneCoord | -2 < z' 1 ∧ z' 1 < 2} :=
      (isOpen_lt continuous_const coord1_cont).inter (isOpen_lt coord1_cont continuous_const)
    have hz_W : z ∈ {z' : PlaneCoord | -2 < z' 1 ∧ z' 1 < 2} := by
      change -2 < (y - plane S 0) 1 ∧ (y - plane S 0) 1 < 2
      rw [show (y - plane S 0) 1 = y 1 - S by simp [plane]]
      exact ⟨by linarith [hy.1], by linarith [hy.2]⟩
    rw [dirDerivWord_eqOn hW_open hper_eq word hz_W,
      congrFun (dirDerivWord_comp_sub ((n : ℝ) • planeDir 0)
        (fun z' => Lb g w x j true l.1 (cst l.1) l.2 (ε, z')) word) z]
    have hb := hsmall_p true l.1 l.2 (z - (n : ℝ) • planeDir 0)
      (shift_mem_closedBall3 hz1) word hw_len
    rw [abs_of_pos hεpos] at hb
    exact hb.trans (mul_le_mul_of_nonneg_right (hMle true l.1 l.2) hεpos.le)
  -- Right open sub-strip `U_R = {y | 5S - 2 < y 1 < 5S + 2}`
  let d : PlaneCoord := plane (5 * S) (twist (p.1 j))
  let U_R : Set PlaneCoord := {y | 5 * S - 2 < y 1 ∧ y 1 < 5 * S + 2}
  have hUR_open : IsOpen U_R :=
    (isOpen_lt continuous_const coord1_cont).inter (isOpen_lt coord1_cont continuous_const)
  have hUR_sub : U_R ⊆ (PieceKind.bubbleNeck S).region.strip := fun y hy =>
    ⟨by linarith [hy.1], by linarith [hy.2]⟩
  have hf_R : ∀ y ∈ U_R, ∀ l : Fin 2 × G.UnitFrame (I := I),
      f y l = -Lb g w x j false l.1 (cst l.1) l.2 (ε, d - y) := by
    intro y hy l
    have hz1 : |(d - y) 1| ≤ 2 := by
      rw [show (d - y) 1 = 5 * S - y 1 by simp [d, plane], abs_le]
      exact ⟨by linarith [hy.2], by linarith [hy.1]⟩
    exact lin_right hg hSmooth hp hEq hins hline_x ha (by linarith [hy.1]) (by linarith [hy.2])
      (hdom_p false _ hz1) l.1 l.2
  have hf_R_smooth : ∀ l : Fin 2 × G.UnitFrame (I := I), ContDiffOn ℝ ∞ (fun y => f y l) U_R := by
    intro l
    have h1 : ContDiffOn ℝ ∞ (fun y => -Lb g w x j false l.1 (cst l.1) l.2 (ε, d - y)) U_R :=
      ((Lb_smooth hg hSmooth false l.1 (cst l.1) l.2).comp
        (contDiff_const.prod (contDiff_const.sub contDiff_id)).contDiffOn fun y hy => by
          refine hdom_p false _ ?_
          dsimp only [id_eq]
          rw [show (d - y) 1 = 5 * S - y 1 by simp [d, plane], abs_le]
          exact ⟨by linarith [hy.2], by linarith [hy.1]⟩).neg
    exact h1.congr fun y hy => hf_R y hy l
  have hbound_R : ∀ y ∈ U_R, ∀ word : List (Fin 2), word.length ≤ k →
      ∀ l : Fin 2 × G.UnitFrame (I := I), |classicalJet f word y l| ≤ M0 * ε := by
    intro y hy word hw_len l
    unfold classicalJet
    rw [dirDerivWord_eqOn hUR_open (fun y' hy' => hf_R y' hy' l) word hy,
      congrFun (dirDerivWord_neg _ word) y, abs_neg]
    have href := dir_reflect (fun z => Lb g w x j false l.1 (cst l.1) l.2 (ε, z)) d word
    have hval : |dirDerivWord word (fun y' => Lb g w x j false l.1 (cst l.1) l.2 (ε, d - y')) y| =
        |dirDerivWord word (fun z => Lb g w x j false l.1 (cst l.1) l.2 (ε, z)) (d - y)| := by
      rcases href with h | h
      · rw [congrFun h y]
      · rw [congrFun h y, abs_neg]
    rw [hval]
    set z := d - y
    have hz1 : |z 1| ≤ 2 := by
      rw [show z 1 = 5 * S - y 1 by simp [z, d, plane], abs_le]
      exact ⟨by linarith [hy.2], by linarith [hy.1]⟩
    set n : ℤ := Int.floor (z 0)
    have hper_eq : EqOn (fun z' => Lb g w x j false l.1 (cst l.1) l.2 (ε, z'))
        (fun z' => Lb g w x j false l.1 (cst l.1) l.2 (ε, z' - (n : ℝ) • planeDir 0))
        {z' : PlaneCoord | -2 < z' 1 ∧ z' 1 < 2} := fun z' hz' =>
      (Lb_period hg hSmooth false l.1 (cst l.1) l.2 n
        (hdom_p false z' (abs_le.mpr ⟨by linarith [hz'.1], by linarith [hz'.2]⟩))).symm
    have hW_open : IsOpen {z' : PlaneCoord | -2 < z' 1 ∧ z' 1 < 2} :=
      (isOpen_lt continuous_const coord1_cont).inter (isOpen_lt coord1_cont continuous_const)
    have hz_W : z ∈ {z' : PlaneCoord | -2 < z' 1 ∧ z' 1 < 2} := by
      change -2 < (d - y) 1 ∧ (d - y) 1 < 2
      rw [show (d - y) 1 = 5 * S - y 1 by simp [d, plane]]
      exact ⟨by linarith [hy.2], by linarith [hy.1]⟩
    rw [dirDerivWord_eqOn hW_open hper_eq word hz_W,
      congrFun (dirDerivWord_comp_sub ((n : ℝ) • planeDir 0)
        (fun z' => Lb g w x j false l.1 (cst l.1) l.2 (ε, z')) word) z]
    have hb := hsmall_p false l.1 l.2 (z - (n : ℝ) • planeDir 0)
      (shift_mem_closedBall3 hz1) word hw_len
    rw [abs_of_pos hεpos] at hb
    exact hb.trans (mul_le_mul_of_nonneg_right (hMle false l.1 l.2) hεpos.le)
  -- Combine a.e. jet uniqueness on `U_L` and `U_R` over the period rectangle
  dsimp only
  intro G hG
  have hG_L := hasCovJet_zero_mono hUL_sub hUL_open.measurableSet hG
  have hG_R := hasCovJet_zero_mono hUR_sub hUR_open.measurableSet hG
  have hcl_L := hasCovJet_classical hUL_open hf_L_smooth k
  have hcl_R := hasCovJet_classical hUR_open hf_R_smooth k
  have huniq_L : ∀ᵐ y ∂(volume.restrict U_L), ∀ word ∈ words k, G word y = classicalJet f word y := by
    rw [eventually_all_finset]
    intro word hw_mem
    have hlen : word.length ≤ k := by
      unfold words at hw_mem
      rw [Finset.mem_biUnion] at hw_mem
      rcases hw_mem with ⟨m, hm, hw_im⟩
      rw [Finset.mem_image] at hw_im
      rcases hw_im with ⟨v, _, rfl⟩
      rw [List.length_ofFn]
      exact Nat.lt_succ_iff.mp (Finset.mem_range.mp hm)
    exact HasCovJet.ae_unique hUL_open EventuallyEq.rfl hG_L hcl_L word hlen
  have huniq_R : ∀ᵐ y ∂(volume.restrict U_R), ∀ word ∈ words k, G word y = classicalJet f word y := by
    rw [eventually_all_finset]
    intro word hw_mem
    have hlen : word.length ≤ k := by
      unfold words at hw_mem
      rw [Finset.mem_biUnion] at hw_mem
      rcases hw_mem with ⟨m, hm, hw_im⟩
      rw [Finset.mem_image] at hw_im
      rcases hw_im with ⟨v, _, rfl⟩
      rw [List.length_ofFn]
      exact Nat.lt_succ_iff.mp (Finset.mem_range.mp hm)
    exact HasCovJet.ae_unique hUR_open EventuallyEq.rfl hG_R hcl_R word hlen
  have hae_L : ∀ᵐ y ∂(volume.restrict (PieceKind.bubbleNeck S).region.period),
      y ∈ U_L → ∀ word ∈ words k, G word y = classicalJet f word y := by
    rw [ae_restrict_iff' hUL_open.measurableSet] at huniq_L
    exact ae_restrict_of_ae huniq_L
  have hae_R : ∀ᵐ y ∂(volume.restrict (PieceKind.bubbleNeck S).region.period),
      y ∈ U_R → ∀ word ∈ words k, G word y = classicalJet f word y := by
    rw [ae_restrict_iff' hUR_open.measurableSet] at huniq_R
    exact ae_restrict_of_ae huniq_R
  filter_upwards [hae_L, hae_R] with y hyL hyR hband
  rcases hband with hL | hR
  · have hy_in : y ∈ U_L := ⟨by linarith [hL.1], by linarith [hL.2]⟩
    constructor
    · rw [← hC_eq]
      exact frameNormSq_le fun l => hbound_L y hy_in [] (Nat.zero_le _) l
    · intro word hw_len
      rw [hyL hy_in word (mem_words hw_len), ← hC_eq]
      exact frameNormSq_le fun l => hbound_L y hy_in word hw_len l
  · have hy_in : y ∈ U_R := ⟨by linarith [hR.1], by linarith [hR.2]⟩
    constructor
    · rw [← hC_eq]
      exact frameNormSq_le fun l => hbound_R y hy_in [] (Nat.zero_le _) l
    · intro word hw_len
      rw [hyR hy_in word (mem_words hw_len), ← hC_eq]
      exact frameNormSq_le fun l => hbound_R y hy_in word hw_len l

end ImplicitAtlas.Impl.Full.GW.AtlasRegularity.GeometricFamily.Residual.Lin.Neck.BandDecay.Basic
end
