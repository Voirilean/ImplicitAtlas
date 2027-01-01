import Mathlib
import ImplicitAtlas.Specs.Full.GW.AtlasFamilyResidualNeckRem
import ImplicitAtlas.Impl.Full.GW.AtlasRegularity.GeometricFamily.Residual.Diff.Neck.Exist.Basic
import ImplicitAtlas.Impl.Full.GW.AtlasRegularity.GeometricFamily.Residual.Diff.Neck.Rem.Sobolev.BaseDecay

/-!
# Constant-Jet Vanishing of `remOp (Ψ j)` at the Node (`ConstVanish`)

From `NeckRemFormula I g w R Ψ` together with `g.Good` and `w.Good`, proves:
1. `zero_mem_K_and_ball`: `(0 : JetBase I) ∈ K j` for every `j`, and there exists `η > 0`
   such that `Metric.closedBall (0 : JetBase I) η ×ˢ Metric.closedBall (0 : JetField I) ρ ⊆ U j`.
2. `endCutoffField_sourceSq`: at `p = 0`, constructs smooth cutoff end-fields supported inside
   `g.c.pair 0 j '' ann 0 (Real.exp (-1))` with prescribed constant asymptotics `Pi.single m 1`.
3. `remOp_zero_const_vanish`: there exists `r₀ > 0` (`r₀ ≤ ρ / 4`) such that for every `j`
   and all `c_u, c_v : I.R` with `‖c_u‖ ≤ r₀` and `‖c_v‖ ≤ r₀`,
   `remOp (Ψ j) (0 : JetBase I) (c_u, 0) (c_v, 0) = 0`.
-/

noncomputable section

open ImplicitAtlas.Full ImplicitAtlas.Full.GW ImplicitAtlas.Full.GW.AtlasFamily
open ImplicitAtlas.Full.GW.AtlasFamilyNeck ImplicitAtlas.Full.GW.AtlasFamilyResidualDiff
open ImplicitAtlas.Full.GW.AtlasFamilyResidualNeck ImplicitAtlas.Full.GW.AtlasFamilyResidualNeckRem
open ImplicitAtlas.Full.AN ImplicitAtlas.Full.EL
open ImplicitAtlas.Impl.Full.GW.AtlasRegularity.GeometricFamily.Residual.Small
open ImplicitAtlas.Impl.Full.GW.AtlasRegularity.GeometricFamily.Residual.Zero.Neck
open ImplicitAtlas.Impl.Full.GW.AtlasRegularity.GeometricFamily.Residual.Diff.Neck.Exist
open Set MeasureTheory Filter
open scoped Topology ContDiff Classical BigOperators

namespace ImplicitAtlas.Impl.Full.GW.AtlasRegularity.GeometricFamily.Residual.Diff.Neck.Rem.Sobolev

set_option maxHeartbeats 2400000
set_option synthInstance.maxHeartbeats 80000
set_option maxRecDepth 4000

variable {I : Context}

private lemma t2Space_of_metric_cv {α : Type*} [MetricSpace α] : T2Space α :=
  ⟨fun x y hxy => by
    refine ⟨Metric.ball x (dist x y / 2), Metric.ball y (dist x y / 2),
      Metric.isOpen_ball, Metric.isOpen_ball,
      Metric.mem_ball_self (half_pos (dist_pos.mpr hxy)),
      Metric.mem_ball_self (half_pos (dist_pos.mpr hxy)),
      Set.disjoint_left.mpr fun z hzx hzy => ?_⟩
    rw [Metric.mem_ball] at hzx hzy
    linarith [dist_triangle x z y, dist_comm z x]⟩

/-- Operator-norm bound on `fderiv ℝ f y` from the two directional derivatives `partialWord [0], [1]`. -/
lemma norm_fderiv_le_of_partialWord {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : PlaneCoord → E} {y : PlaneCoord} {M : ℝ} (hM : 0 ≤ M)
    (h0 : ‖partialWord [0] f y‖ ≤ M) (h1 : ‖partialWord [1] f y‖ ≤ M) :
    ‖fderiv ℝ f y‖ ≤ 2 * M := by
  refine ContinuousLinearMap.opNorm_le_bound _ (by linarith) fun v => ?_
  have hv : v = v 0 • planeDir 0 + v 1 • planeDir 1 := by
    ext i; fin_cases i <;> simp [planeDir]
  have hv0 : |v 0| ≤ ‖v‖ := by
    have hsq : (v 0) ^ 2 ≤ ‖v‖ ^ 2 := by
      rw [EuclideanSpace.norm_eq, Real.sq_sqrt (Finset.sum_nonneg fun _ _ => sq_nonneg _),
        Fin.sum_univ_two]
      simp [Real.norm_eq_abs, sq_abs]
      positivity
    simpa [Real.sqrt_sq_eq_abs] using Real.sqrt_le_sqrt hsq
  have hv1 : |v 1| ≤ ‖v‖ := by
    have hsq : (v 1) ^ 2 ≤ ‖v‖ ^ 2 := by
      rw [EuclideanSpace.norm_eq, Real.sq_sqrt (Finset.sum_nonneg fun _ _ => sq_nonneg _),
        Fin.sum_univ_two]
      simp [Real.norm_eq_abs, sq_abs]
      positivity
    simpa [Real.sqrt_sq_eq_abs] using Real.sqrt_le_sqrt hsq
  calc ‖fderiv ℝ f y v‖
      = ‖v 0 • fderiv ℝ f y (planeDir 0) + v 1 • fderiv ℝ f y (planeDir 1)‖ := by
        conv_lhs => rw [hv]; rw [map_add, _root_.map_smul, _root_.map_smul]
    _ ≤ ‖v 0 • fderiv ℝ f y (planeDir 0)‖ + ‖v 1 • fderiv ℝ f y (planeDir 1)‖ := norm_add_le _ _
    _ = |v 0| * ‖partialWord [0] f y‖ + |v 1| * ‖partialWord [1] f y‖ := by
        simp [norm_smul, Real.norm_eq_abs, partialWord]
    _ ≤ ‖v‖ * M + ‖v‖ * M :=
        add_le_add (mul_le_mul hv0 h0 (norm_nonneg _) (norm_nonneg v))
          (mul_le_mul hv1 h1 (norm_nonneg _) (norm_nonneg v))
    _ = 2 * M * ‖v‖ := by ring

/-- `(0 : JetBase I) ∈ K j` for every `j`, with a uniform closed-ball neighborhood inside `U j`. -/
theorem zero_mem_K_and_ball {g : G I} (hg : g.Good)
    {K : Fin g.D.N → Set (JetBase I)} {U : Fin g.D.N → Set (JetBase I × JetField I)} {ρ : ℝ}
    (_hρ : 0 < ρ)
    (hKU : ∀ j, IsCompact (K j) ∧ IsOpen (U j) ∧
      Set.prod (K j) (Metric.closedBall (0 : JetField I) ρ) ⊆ U j)
    (hK0 : ∀ j b, ∀ y ∈ AtlasFamilyNeck.interior ((0 : g.D.P).1 j),
      (AtlasFamilyNeck.position g 0 j b y,
        fderiv ℝ (AtlasFamilyNeck.position g 0 j b) y) ∈ K j) :
    (∀ j, (0 : JetBase I) ∈ K j) ∧
    ∃ η : ℝ, 0 < η ∧ ∀ j,
      Metric.closedBall (0 : JetBase I) η ×ˢ Metric.closedBall (0 : JetField I) ρ ⊆ U j := by
  letI : FiniteDimensional ℝ I.V := I.J.ac.finite
  haveI : T2Space (JetBase I) := t2Space_of_metric_cv
  haveI : ProperSpace (JetField I) := inferInstance
  have hp0 : (0 : g.D.P) ∈ g.D.Ω := hg.1.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have hk1 : 1 ≤ g.D.k := by have := hg.1.2.2.2.2.2.2.2.2.1; omega
  obtain ⟨C, hC_pos, hC_dec⟩ := flatPlane_uniform_decay g hg
  have h0K : ∀ j : Fin g.D.N, (0 : JetBase I) ∈ K j := by
    intro j
    have h0j : (0 : g.D.P).1 j = 0 := rfl
    let seq : ℕ → JetBase I := fun n =>
      let y : PlaneCoord := plane ((n : ℝ) + 1) 0
      (AtlasFamilyNeck.position g 0 j true y, fderiv ℝ (AtlasFamilyNeck.position g 0 j true) y)
    have hmem : ∀ n : ℕ, seq n ∈ K j := fun n =>
      hK0 j true (plane ((n : ℝ) + 1) 0) ⟨by simp [plane]; positivity, Or.inl h0j⟩
    have htend : Tendsto seq atTop (𝓝 (0 : JetBase I)) := by
      rw [tendsto_zero_iff_norm_tendsto_zero]
      have hbound : ∀ n : ℕ, ‖seq n‖ ≤ (2 * C) * Real.exp (-((n : ℝ) + 1)) := by
        intro n
        let y : PlaneCoord := plane ((n : ℝ) + 1) 0
        have hy_strip : y ∈ (neckKind g 0 j).region.strip := by
          simp [neckKind, h0j, PieceKind.region, CylinderRegion.strip, y, plane]; positivity
        have hd : (neckKind g 0 j).region.distance y = (n : ℝ) + 1 := by
          simp [neckKind, h0j, PieceKind.region, CylinderRegion.distance, y, plane]
        have hpos_eq : AtlasFamilyNeck.position g 0 j true = flatPlane g 0 j true := rfl
        have h0 := hC_dec 0 hp0 j true (Or.inl h0j) y hy_strip [] (Nat.zero_le _)
        have hd0 := hC_dec 0 hp0 j true (Or.inl h0j) y hy_strip [0] hk1
        have hd1 := hC_dec 0 hp0 j true (Or.inl h0j) y hy_strip [1] hk1
        rw [hd] at h0 hd0 hd1
        have hfd := norm_fderiv_le_of_partialWord (mul_nonneg hC_pos.le (Real.exp_pos _).le) hd0 hd1
        rw [Prod.norm_def, max_le_iff]
        refine ⟨?_, ?_⟩
        · change ‖flatPlane g 0 j true y‖ ≤ _
          have h0' : ‖flatPlane g 0 j true y‖ ≤ C * Real.exp (-((n : ℝ) + 1)) := h0
          linarith [mul_nonneg hC_pos.le (Real.exp_pos (-((n : ℝ) + 1))).le]
        · change ‖fderiv ℝ (flatPlane g 0 j true) y‖ ≤ _
          linarith
      refine squeeze_zero (fun _ => norm_nonneg _) hbound ?_
      have h1 : Tendsto (fun n : ℕ => -((n : ℝ) + 1)) atTop atBot :=
        tendsto_neg_atTop_atBot.comp (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
      have h2 : Tendsto (fun n : ℕ => (2 * C) * Real.exp (-((n : ℝ) + 1))) atTop (𝓝 ((2 * C) * 0)) :=
        (Real.tendsto_exp_atBot.comp h1).const_mul (2 * C)
      rw [mul_zero] at h2
      exact h2
    exact (hKU j).1.isClosed.mem_of_tendsto htend (Eventually.of_forall hmem)
  refine ⟨h0K, ?_⟩
  have hη_j : ∀ j : Fin g.D.N, ∃ η : ℝ, 0 < η ∧
      Metric.closedBall (0 : JetBase I) η ×ˢ Metric.closedBall (0 : JetField I) ρ ⊆ U j := by
    intro j
    have hsub : ({(0 : JetBase I)} : Set _) ×ˢ Metric.closedBall (0 : JetField I) ρ ⊆ U j := by
      rintro ⟨xb, u⟩ ⟨hxb, hu⟩
      have hxb0 : xb = 0 := mem_singleton_iff.mp hxb
      subst hxb0
      exact (hKU j).2.2 ⟨h0K j, hu⟩
    obtain ⟨V, W, hVo, _, h0V, hρW, hVW⟩ :=
      generalized_tube_lemma isCompact_singleton (isCompact_closedBall (0 : JetField I) ρ)
        (hKU j).2.1 hsub
    obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.mp hVo 0 (h0V rfl)
    refine ⟨ε / 2, half_pos hε, fun q hq => hVW ⟨hball (Metric.closedBall_subset_ball (half_lt_self hε) hq.1), hρW hq.2⟩⟩
  choose ηj hηj_pos hηj_sub using hη_j
  by_cases hN : (Finset.univ : Finset (Fin g.D.N)).Nonempty
  · let η := Finset.univ.inf' hN ηj
    have hη_pos : 0 < η := (Finset.lt_inf'_iff hN).mpr fun j _ => hηj_pos j
    refine ⟨η, hη_pos, fun j q hq => hηj_sub j ⟨?_, hq.2⟩⟩
    exact Metric.closedBall_subset_closedBall (Finset.inf'_le ηj (Finset.mem_univ j)) hq.1
  · refine ⟨1, zero_lt_one, fun j => False.elim (hN ⟨j, Finset.mem_univ j⟩)⟩

/-! ### 2. Smooth cutoff end-fields at `p = 0` -/

/-- Smooth cutoff end-field on `g.D.C 0` supported inside `ann 0 (exp (-1))` of node `j`,
equal to `(g.nodeFrame j).symm (Pi.single m 1)` at the node and on `y 1 ≥ 3`. -/
def endCutoffField (g : G I) (j : Fin g.D.N) (m : G.UnitFrame (I := I)) : g.Field 0 :=
  fun q =>
    @ite _ (q = g.c.pair 0 j 0) (Classical.propDecidable _)
      ((g.nodeFrame j).symm (Pi.single m (1 : ℝ) : I.R))
      (@ite _ (∃ z ∈ ann 0 (Real.exp (-1)), g.c.pair 0 j z = q) (Classical.propDecidable _)
        (let z := g.c.xy j q.val
         let s := -Real.log (max ‖z.1‖ ‖z.2‖)
         g.tube.pt (g.node j) (g.u 0 q)
           ((g.nodeFrame j).symm ((1 - g.cut.b (s - 2)) • (Pi.single m (1 : ℝ) : I.R))))
        0)

private lemma chartWeakCovWord_congr_f {ι : Type*} [Fintype ι] {U : Set PlaneCoord}
    {f₁ f₂ : PlaneCoord → ι → ℝ} (hf : f₁ =ᵐ[volume.restrict U] f₂) :
    ∀ (w : List (Fin 2)) (h : PlaneCoord → ι → ℝ),
      chartWeakCovWord U 0 w f₁ h → chartWeakCovWord U 0 w f₂ h
  | [], _, h => hf.symm.trans h
  | _ :: w, _, ⟨g, hg, dg, hdg, heq⟩ => ⟨g, chartWeakCovWord_congr_f hf w g hg, dg, hdg, heq⟩

private lemma partialWord_const_real (c : ℝ) :
    ∀ (w : List (Fin 2)), w ≠ [] → ∀ y : PlaneCoord, partialWord w (fun _ : PlaneCoord => c) y = 0
  | [], h, _ => absurd rfl h
  | [_], _, _ => by simp [partialWord, fderiv_const]
  | _ :: d' :: w', _, _ => by
    have h0 : partialWord (d' :: w') (fun _ : PlaneCoord => c) = fun _ => 0 :=
      funext (partialWord_const_real c (d' :: w') (List.cons_ne_nil _ _))
    rw [partialWord, h0]
    simp [fderiv_const]

private lemma endCutoffField_neckField_self {g : G I} (hg : g.Good) (j : Fin g.D.N)
    (m : G.UnitFrame (I := I)) (b : Bool) {y : PlaneCoord} (hy : 0 ≤ y 1) :
    g.neckField 0 (endCutoffField g j m) j b y =
      (1 - g.cut.b (y 1 - 2)) • (Pi.single m (1 : ℝ) : I.R) := by
  have hp0 : (0 : g.D.P) ∈ g.D.Ω := hg.1.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have h0j : (0 : g.D.P).1 j = 0 := rfl
  have hwide : y ∈ wide ((0 : g.D.P).1 j) := ⟨by linarith, Or.inl h0j⟩
  have hnode := (hg.2.2.1.2 0 hp0).2.2 j
  have hend : g.c.endPt 0 j b y = g.c.pair 0 j (box 0 b y) := by
    simpa [h0j] using ((hnode.2.2.2 b).2 y hwide).1
  have hnd : ‖disc y‖ = Real.exp (-y 1) := Small.norm_disc y
  have hnd_lt2 : Complex.abs (disc y) < 2 := by
    rw [← Complex.norm_eq_abs, hnd]; exact (Real.exp_le_one_iff.mpr (by linarith)).trans_lt (by norm_num)
  have hbox_ann2 : box 0 b y ∈ ann 0 2 := by
    cases b <;> simp [box, ann, hnd_lt2]
  have hxy_end : g.c.xy j (g.c.endPt 0 j b y).val = box 0 b y := by
    rw [hend]; exact hnode.2.2.1 (box 0 b y) (h0j ▸ hbox_ann2)
  have h0_ann2 : (0 : ℂ × ℂ) ∈ ann 0 2 := by simp [ann]
  have hbox_ne0 : box 0 b y ≠ 0 := by
    intro h0
    have hdisc0 : disc y = 0 := by
      cases b
      · exact congrArg Prod.snd h0
      · exact congrArg Prod.fst h0
    have : (0 : ℝ) = Real.exp (-y 1) := by rw [← hnd, hdisc0, norm_zero]
    linarith [Real.exp_pos (-y 1)]
  have hne_pair0 : g.c.endPt 0 j b y ≠ g.c.pair 0 j 0 := by
    intro heq
    have h1 := congrArg (fun q : g.D.C 0 => g.c.xy j q.val) heq
    dsimp only at h1
    rw [hxy_end, hnode.2.2.1 0 (h0j ▸ h0_ann2)] at h1
    exact hbox_ne0 h1
  unfold G.neckField G.anchored endCutoffField
  rw [if_neg hne_pair0]
  by_cases hy1 : 1 < y 1
  · have hnd_lt : Complex.abs (disc y) < Real.exp (-1) := by
      rw [← Complex.norm_eq_abs, hnd]; exact Real.exp_lt_exp.mpr (by linarith)
    have hbox_ann : box 0 b y ∈ ann 0 (Real.exp (-1)) := by
      cases b <;> simp [box, ann, hnd_lt, Real.exp_pos]
    have hex : ∃ z ∈ ann 0 (Real.exp (-1)), g.c.pair 0 j z = g.c.endPt 0 j b y :=
      ⟨box 0 b y, hbox_ann, hend.symm⟩
    rw [if_pos hex]
    dsimp only
    rw [hxy_end]
    have hmax : max ‖(box 0 b y).1‖ ‖(box 0 b y).2‖ = Real.exp (-y 1) := by
      cases b <;> simp [box, hnd, (Real.exp_pos _).le]
    have hs : -Real.log (max ‖(box 0 b y).1‖ ‖(box 0 b y).2‖) = y 1 := by
      rw [hmax, Real.log_exp, neg_neg]
    rw [hs]
    have hpre := ((hg.2.2.2.2.1.2.2 0 hp0).2.2.2 j).2 b y ⟨hy, Or.inl h0j⟩
    have htar : (g.node j, g.u 0 (g.c.endPt 0 j b y)) ∈ g.tube.target := by
      have h1 := (hg.2.2.2.1.2.2.2.2.2.2.1 ⟨g.node j, g.flat 0 j b (y 1, y 0)⟩ hpre.2.1).1
      rwa [← hpre.1] at h1
    have hpt := (hg.2.2.2.1.2.2.2.2.2.2.2 _ _ htar).2.2.2
    rw [(hpt _).1, (g.nodeFrame j).apply_symm_apply]
  · push_neg at hy1
    have hnotex : ¬ ∃ z ∈ ann 0 (Real.exp (-1)), g.c.pair 0 j z = g.c.endPt 0 j b y := by
      rintro ⟨z, hz, hzq⟩
      have hlt2 : Real.exp (-1 : ℝ) < 2 :=
        (Real.exp_le_one_iff.mpr (by norm_num)).trans_lt (by norm_num)
      have hz2 : z ∈ ann 0 2 := ⟨hz.1, hz.2.1.trans hlt2, hz.2.2.trans hlt2⟩
      have hzeq : z = box 0 b y := by
        have h1 := congrArg (fun q : g.D.C 0 => g.c.xy j q.val) hzq
        dsimp only at h1
        rw [hnode.2.2.1 z (h0j ▸ hz2), hxy_end] at h1; exact h1
      have hlt : Real.exp (-y 1) < Real.exp (-1) := by
        rw [← hnd, Complex.norm_eq_abs]
        cases b
        · have : z.2 = disc y := by rw [hzeq]; rfl
          rw [← this]; exact hz.2.2
        · have : z.1 = disc y := by rw [hzeq]; rfl
          rw [← this]; exact hz.2.1
      linarith [Real.exp_lt_exp.mp hlt]
    rw [if_neg hnotex, map_zero, map_zero]
    rw [g.cut.left (y 1 - 2) (by linarith), sub_self, zero_smul]

/-- `endCutoffField g j m` lies in `g.SourceSq 0 _ 0 _` for some finite norm squared `r`. -/
lemma endCutoffField_sourceSq {g : G I} (hg : g.Good) (j : Fin g.D.N) (m : G.UnitFrame (I := I)) :
    ∃ r : ℝ, g.SourceSq 0 (endCutoffField g j m) 0 r := by
  have hp0 : (0 : g.D.P) ∈ g.D.Ω := hg.1.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have hcore0 := hg.2.1.2 0 hp0
  have hnode0 := hg.2.2.1.2 0 hp0
  have hlt1 : Real.exp (-1 : ℝ) < 1 := Real.exp_lt_one_iff.mpr (by norm_num)
  have hlt2 : Real.exp (-1 : ℝ) < 2 := hlt1.trans (by norm_num)
  have hzero_of_not_mid : ∀ q : g.D.C 0, q ∉ g.c.middle 0 (Real.exp (-1)) →
      endCutoffField g j m q = 0 := by
    intro q hq
    have h0_mid : g.c.pair 0 j 0 ∈ g.c.middle 0 (Real.exp (-1)) :=
      ⟨j, 0, ⟨by simp, by simp [Real.exp_pos], by simp [Real.exp_pos]⟩, rfl⟩
    have hne0 : q ≠ g.c.pair 0 j 0 := fun h => hq (h ▸ h0_mid)
    have hnot : ¬ ∃ z ∈ ann 0 (Real.exp (-1)), g.c.pair 0 j z = q := by
      rintro ⟨z, hz, rfl⟩; exact hq ⟨j, z, hz, rfl⟩
    simp [endCutoffField, hne0, hnot]
  have htip : ∀ i, endCutoffField g j m (g.tip 0 i) ∈ g.D.S.stab.D.tangent (g.u 0 (g.tip 0 i)) := by
    intro i
    have hmem_core : g.tip 0 i ∈ g.c.core 0 := hcore0.2.2.2.2.2.2.2 (Fin.natAdd I.n i)
    have hnot_mid : g.tip 0 i ∉ g.c.middle 0 (Real.exp (-1)) := by
      rintro ⟨l, z, hz, hzq⟩
      exact hmem_core ⟨l, z, ⟨hz.1, hz.2.1.trans hlt1, hz.2.2.trans hlt1⟩, hzq⟩
    rw [hzero_of_not_mid _ hnot_mid]
    exact Submodule.zero_mem _
  have hcore_zero : ∀ i : Fin g.c.m, CompactSq g.D.k (g.coreField 0 (endCutoffField g j m) i) 0 := by
    intro i
    have heq : ∀ z ∈ disk 2, g.coreField 0 (endCutoffField g j m) i z = 0 := by
      intro z hz
      have hnot : g.c.pos 0 i z ∉ g.c.middle 0 (Real.exp (-1)) :=
        Set.disjoint_left.mp hcore0.2.2.1 ⟨i, z, hz, rfl⟩
      simp [G.coreField, hzero_of_not_mid _ hnot]
    have hJ0 : HasCovJet (disk 2) 0 g.D.k (g.coreField 0 (endCutoffField g j m) i) (fun _ _ _ => 0) := by
      intro w
      induction w with
      | nil =>
        intro _
        filter_upwards [ae_restrict_mem Metric.isOpen_ball.measurableSet] with z hz
        exact heq z hz
      | cons d w ih =>
        intro hlen
        refine ⟨fun _ _ => 0, ih (Nat.le_of_succ_le hlen), fun _ _ => 0, fun a => ?_,
          Eventually.of_forall fun _ => by simp⟩
        simpa using chartWeakDeriv_of_contDiffOn Metric.isOpen_ball (contDiffOn_const (c := (0 : ℝ))) d
    refine ⟨continuousOn_const.congr heq, fun _ _ _ => 0, hJ0, ?_, ?_⟩
    · have h0 : ∀ z ∈ disk 1, (∑ l ∈ Finset.range (g.D.k + 1),
          (pieceJets 0 (g.coreField 0 (endCutoffField g j m) i) (fun _ _ _ => 0) z l) ^ 2) *
          Real.exp (2 * 0 * (0 : ℝ)) = 0 := by
        intro z hz
        have h1 : g.coreField 0 (endCutoffField g j m) i z = 0 :=
          heq z (Metric.ball_subset_ball (by norm_num) hz)
        have hsum0 : ∑ l ∈ Finset.range (g.D.k + 1),
            (pieceJets 0 (g.coreField 0 (endCutoffField g j m) i) (fun _ _ _ => 0) z l) ^ 2 = 0 := by
          refine Finset.sum_eq_zero fun l _ => ?_
          cases l with
          | zero => simp [pieceJets, h1, frameNormSq]
          | succ _ => simp [pieceJets, covTensorNormSq, frameNormSq]
        simp [hsum0]
      exact (integrableOn_zero : IntegrableOn (fun _ : PlaneCoord => (0 : ℝ)) (disk 1) volume).congr_fun
        (fun z hz => (h0 z hz).symm) Metric.isOpen_ball.measurableSet
    · unfold weightedIntegral
      have h0 : ∀ z ∈ disk 1, (∑ l ∈ Finset.range (g.D.k + 1),
          (pieceJets 0 (g.coreField 0 (endCutoffField g j m) i) (fun _ _ _ => 0) z l) ^ 2) *
          Real.exp (2 * 0 * (0 : ℝ)) = 0 := by
        intro z hz
        have h1 : g.coreField 0 (endCutoffField g j m) i z = 0 :=
          heq z (Metric.ball_subset_ball (by norm_num) hz)
        have hsum0 : ∑ l ∈ Finset.range (g.D.k + 1),
            (pieceJets 0 (g.coreField 0 (endCutoffField g j m) i) (fun _ _ _ => 0) z l) ^ 2 = 0 := by
          refine Finset.sum_eq_zero fun l _ => ?_
          cases l with
          | zero => simp [pieceJets, h1, frameNormSq]
          | succ _ => simp [pieceJets, covTensorNormSq, frameNormSq]
        simp [hsum0]
      dsimp only
      rw [setIntegral_congr_fun (by exact Metric.isOpen_ball.measurableSet : MeasurableSet (disk 1)) h0]
      simp [frameNormSq]
  -- Now construct `CylSq` for every `j'`
  have hcyl_all : ∀ j' : Fin g.D.N, ∃ bj : ℝ,
      CylSq true g.D.k g.D.δ ((0 : g.D.P).1 j') (g.neckField 0 (endCutoffField g j m) j')
        (g.nodeFrame j' (endCutoffField g j m (g.c.pair 0 j' 0))) bj := by
    intro j'
    have h0j' : (0 : g.D.P).1 j' = 0 := rfl
    by_cases hjj : j' = j
    · subst j'
      have hval_node : g.nodeFrame j (endCutoffField g j m (g.c.pair 0 j 0)) = Pi.single m (1 : ℝ) := by
        simp [endCutoffField]
      rw [hval_node]
      let f0 : PlaneCoord → I.R := fun y => (1 - g.cut.b (y 1 - 2)) • (Pi.single m (1 : ℝ) : I.R)
      have hf0_cd : ContDiff ℝ ∞ f0 :=
        (contDiff_const.sub (g.cut.smooth.comp
          ((EuclideanSpace.proj (1 : Fin 2) : PlaneCoord →L[ℝ] ℝ).contDiff.sub contDiff_const))).smul
          contDiff_const
      let J0 : List (Fin 2) → PlaneCoord → I.R := fun w y i => partialWord w (fun z => f0 z i) y
      have hpiece : ∀ b : Bool, ∃ s : ℝ,
          ContinuousOn (g.neckField 0 (endCutoffField g j m) j b) {y | valid 0 (y 1)} ∧
          IsPeriodicIn PieceKind.bubbleEnd.region (g.neckField 0 (endCutoffField g j m) j b) ∧
          PieceKind.bubbleEnd.IsConstant (g.neckField 0 (endCutoffField g j m) j b) (Pi.single m 1) ∧
          HasPieceNormSq PieceKind.bubbleEnd.region 0 g.D.k g.D.δ (Pi.single m 1)
            (g.neckField 0 (endCutoffField g j m) j b) s := by
        intro b
        have heq_val : ∀ y : PlaneCoord, 0 ≤ y 1 → g.neckField 0 (endCutoffField g j m) j b y = f0 y :=
          fun y hy => endCutoffField_neckField_self hg j m b hy
        have hcont : ContinuousOn (g.neckField 0 (endCutoffField g j m) j b) {y | valid 0 (y 1)} :=
          hf0_cd.continuous.continuousOn.congr fun y hy => heq_val y hy.1
        have hper : IsPeriodicIn PieceKind.bubbleEnd.region (g.neckField 0 (endCutoffField g j m) j b) := by
          filter_upwards [ae_restrict_mem PieceKind.bubbleEnd.region.isOpen_strip.measurableSet] with y hy
          have hy1 : 0 < y 1 := hy
          have hy1' : 0 < (y + planeDir 0) 1 := by simp [planeDir, EuclideanSpace.single_apply, hy1]
          rw [heq_val _ hy1'.le, heq_val _ hy1.le]
          simp [f0, planeDir, EuclideanSpace.single_apply]
        have hconst : PieceKind.bubbleEnd.IsConstant (g.neckField 0 (endCutoffField g j m) j b)
            (Pi.single m 1) := by
          intro ε hε
          refine ⟨3, fun y hy0 hy3 => ?_⟩
          rw [heq_val y hy0.le]
          simp [f0, g.cut.right (y 1 - 2) (by linarith), hε]
        have hJ_cov : HasCovJet PieceKind.bubbleEnd.region.strip 0 g.D.k
            (g.neckField 0 (endCutoffField g j m) j b) J0 := by
          have hJ_f0 : HasCovJet PieceKind.bubbleEnd.region.strip 0 g.D.k f0 J0 :=
            hasCovJet_of_contDiffOn_nat PieceKind.bubbleEnd.region.isOpen_strip fun a =>
              (((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ => ℝ) a).contDiff.comp hf0_cd).contDiffOn.of_le
                (WithTop.coe_le_coe.mpr le_top))
          have hae_eq : f0 =ᵐ[volume.restrict PieceKind.bubbleEnd.region.strip]
              g.neckField 0 (endCutoffField g j m) j b := by
            filter_upwards [ae_restrict_mem PieceKind.bubbleEnd.region.isOpen_strip.measurableSet] with y hy
            exact (heq_val y (le_of_lt hy)).symm
          exact fun w hw => chartWeakCovWord_congr_f hae_eq w _ (hJ_f0 w hw)
        -- Integrability on `P0`: vanishes identically for `y 1 > 3`, continuous on compact `[0,1] × [0,3]`
        let P0 := PieceKind.bubbleEnd.region.period
        let K3 : Set PlaneCoord := planeProdEquiv ⁻¹' (Icc (0 : ℝ) 1 ×ˢ Icc 0 3)
        have hK3_cpt : IsCompact K3 := by
          have hcont_symm : Continuous planeProdEquiv.symm :=
            (EuclideanSpace.equiv (Fin 2) ℝ).symm.continuous.comp
              (continuous_pi fun i => by fin_cases i; exact continuous_fst; exact continuous_snd)
          have h := ((isCompact_Icc (a := (0 : ℝ)) (b := 1)).prod
            (isCompact_Icc (a := (0 : ℝ)) (b := 3))).image hcont_symm
          convert h using 1; ext y; constructor
          · intro hy; exact ⟨planeProdEquiv y, hy, planeProdEquiv.symm_apply_apply y⟩
          · rintro ⟨q, hq, rfl⟩; simp only [K3, mem_preimage, planeProdEquiv.apply_symm_apply]; exact hq
        have hf0_gt3 : ∀ y : PlaneCoord, 3 < y 1 → ∀ w : List (Fin 2), w ≠ [] → ∀ a, J0 w y a = 0 := by
          intro y hy3 w hw a
          have hev : (fun z => f0 z a) =ᶠ[𝓝 y] fun _ => (Pi.single m (1 : ℝ) : I.R) a := by
            filter_upwards [(isOpen_lt continuous_const coord1_cont).mem_nhds hy3] with z hz
            simp [f0, g.cut.right (z 1 - 2) (by linarith)]
          dsimp only [J0]
          rw [(Small.partialWord_eventuallyEq hev w).eq_of_nhds]
          exact partialWord_const_real ((Pi.single m (1 : ℝ) : I.R) a) w hw y
        let G0 : PlaneCoord → ℝ := fun y =>
          (∑ l ∈ Finset.range (g.D.k + 1), (pieceJets (Pi.single m 1) f0 J0 y l) ^ 2) *
            Real.exp (2 * g.D.δ * PieceKind.bubbleEnd.region.distance y)
        have hG0_cont : Continuous G0 := by
          refine Continuous.mul (continuous_finset_sum _ fun l _ => (Continuous.pow ?_ 2))
            (Real.continuous_exp.comp (continuous_const.mul PieceKind.bubbleEnd.region.continuous_distance))
          cases l with
          | zero =>
            exact Continuous.sqrt (continuous_finset_sum _ fun a _ =>
              ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ => ℝ) a).continuous.comp
                hf0_cd.continuous |>.sub continuous_const).pow 2)
          | succ n =>
            refine Continuous.sqrt (continuous_finset_sum _ fun u _ => continuous_finset_sum _ fun a _ => ?_)
            have hsm : ContDiffOn ℝ ∞ (partialWord (List.ofFn u) (fun z => f0 z a)) univ :=
              partialWord_contDiffOn_open isOpen_univ
                ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ => ℝ) a).contDiff.comp hf0_cd).contDiffOn _
            exact (continuous_iff_continuousOn_univ.mpr hsm.continuousOn).pow 2
        have hG0_int_P0 : IntegrableOn G0 P0 volume := by
          haveI : T2Space PlaneCoord := t2Space_of_metric_cv
          have hP0_meas : MeasurableSet P0 := measurableSet_period_pos 0
          have h1 : IntegrableOn G0 (P0 ∩ K3) volume :=
            (hG0_cont.continuousOn.integrableOn_compact hK3_cpt).mono_set inter_subset_right
          have h2 : IntegrableOn G0 (P0 \ K3) volume := by
            refine (integrableOn_zero : IntegrableOn (fun _ : PlaneCoord => (0 : ℝ)) (P0 \ K3) volume).congr_fun
              (fun y hy => ?_) (hP0_meas.diff hK3_cpt.isClosed.measurableSet)
            have hy3 : 3 < y 1 := by
              by_contra hle; push_neg at hle
              exact hy.2 ⟨⟨hy.1.1, hy.1.2.1.le⟩, ⟨hy.1.2.2, hle⟩⟩
            have hsum0 : ∑ l ∈ Finset.range (g.D.k + 1), (pieceJets (Pi.single m 1) f0 J0 y l) ^ 2 = 0 := by
              refine Finset.sum_eq_zero fun l _ => ?_
              cases l with
              | zero =>
                have hf1 : f0 y = Pi.single m (1 : ℝ) := by
                  simp [f0, g.cut.right (y 1 - 2) (by linarith)]
                simp [pieceJets, hf1, frameNormSq]
              | succ n =>
                have hzero : ∀ (d : Fin 2) (w' : List (Fin 2)) (a : G.UnitFrame (I := I)),
                    J0 (d :: w') y a = 0 := fun d w' a =>
                  hf0_gt3 y hy3 (d :: w') (List.cons_ne_nil _ _) a
                simp [pieceJets, covTensorNormSq, frameNormSq, hzero, Real.sqrt_zero]
            simp [G0, hsum0]
          have hunion : P0 = (P0 ∩ K3) ∪ (P0 \ K3) := (inter_union_diff P0 K3).symm
          rw [hunion]; exact h1.union h2
        have hint : IntegrableOn (fun y => (∑ l ∈ Finset.range (g.D.k + 1),
            (pieceJets (Pi.single m 1) (g.neckField 0 (endCutoffField g j m) j b) J0 y l) ^ 2) *
            Real.exp (2 * g.D.δ * PieceKind.bubbleEnd.region.distance y)) P0 volume := by
          refine hG0_int_P0.congr_fun (fun y hy => ?_) (measurableSet_period_pos 0)
          dsimp only [G0]
          congr 1; refine Finset.sum_congr rfl fun l _ => ?_
          cases l with
          | zero => simp [pieceJets, heq_val y hy.2.2]
          | succ _ => rfl
        exact ⟨frameNormSq (Pi.single m (1 : ℝ)) +
            weightedIntegral (volume.restrict P0) g.D.k g.D.δ PieceKind.bubbleEnd.region.distance
              (pieceJets (Pi.single m 1) (g.neckField 0 (endCutoffField g j m) j b) J0),
          hcont, hper, hconst, J0, hJ_cov, hint, rfl⟩
      obtain ⟨s1, hs1⟩ := hpiece true
      obtain ⟨s2, hs2⟩ := hpiece false
      refine ⟨s1 + s2, ?_⟩
      simp only [CylSq, h0j', ↓reduceIte]
      exact ⟨s1, s2, hs1, hs2, rfl⟩
    · -- `j' ≠ j`: field is identically 0 on node `j'`
      have hdisj := hnode0.2.1 j j' (Ne.symm hjj)
      have h0_in_j' : g.c.pair 0 j' 0 ∈ g.c.pair 0 j' '' ann 0 2 := ⟨0, by simp [ann], rfl⟩
      have hnode_zero : endCutoffField g j m (g.c.pair 0 j' 0) = 0 := by
        have hne0 : g.c.pair 0 j' 0 ≠ g.c.pair 0 j 0 := fun heq =>
          Set.disjoint_left.mp hdisj ⟨0, by simp [ann], rfl⟩ (heq ▸ h0_in_j')
        have hnot : ¬ ∃ z ∈ ann 0 (Real.exp (-1)), g.c.pair 0 j z = g.c.pair 0 j' 0 := by
          rintro ⟨z, hz, hzq⟩
          exact Set.disjoint_left.mp hdisj ⟨z, ⟨hz.1, hz.2.1.trans hlt2, hz.2.2.trans hlt2⟩, hzq⟩ h0_in_j'
        simp [endCutoffField, hne0, hnot]
      have hneck_zero : ∀ b y, valid 0 (y 1) → g.neckField 0 (endCutoffField g j m) j' b y = 0 := by
        intro b y hy
        have hwide : y ∈ wide ((0 : g.D.P).1 j') := ⟨by linarith [hy.1], Or.inl h0j'⟩
        have hend : g.c.endPt 0 j' b y = g.c.pair 0 j' (box 0 b y) := by
          simpa [h0j'] using (((hnode0.2.2 j').2.2.2 b).2 y hwide).1
        have hnd : ‖disc y‖ = Real.exp (-y 1) := Small.norm_disc y
        have hnd_lt2 : Complex.abs (disc y) < 2 := by
          rw [← Complex.norm_eq_abs, hnd]; exact (Real.exp_le_one_iff.mpr (by linarith [hy.1])).trans_lt (by norm_num)
        have hbox2 : box 0 b y ∈ ann 0 2 := by cases b <;> simp [box, ann, hnd_lt2]
        have hin_j' : g.c.endPt 0 j' b y ∈ g.c.pair 0 j' '' ann 0 2 := ⟨box 0 b y, hbox2, hend.symm⟩
        have hne0 : g.c.endPt 0 j' b y ≠ g.c.pair 0 j 0 := fun heq =>
          Set.disjoint_left.mp hdisj ⟨0, by simp [ann], rfl⟩ (heq ▸ hin_j')
        have hnot : ¬ ∃ z ∈ ann 0 (Real.exp (-1)), g.c.pair 0 j z = g.c.endPt 0 j' b y := by
          rintro ⟨z, hz, hzq⟩
          exact Set.disjoint_left.mp hdisj ⟨z, ⟨hz.1, hz.2.1.trans hlt2, hz.2.2.trans hlt2⟩, hzq⟩ hin_j'
        simp [G.neckField, G.anchored, endCutoffField, hne0, hnot]
      have hpiece0 : ∀ b : Bool,
          ContinuousOn (g.neckField 0 (endCutoffField g j m) j' b) {y | valid 0 (y 1)} ∧
          IsPeriodicIn PieceKind.bubbleEnd.region (g.neckField 0 (endCutoffField g j m) j' b) ∧
          PieceKind.bubbleEnd.IsConstant (g.neckField 0 (endCutoffField g j m) j' b) 0 ∧
          HasPieceNormSq PieceKind.bubbleEnd.region 0 g.D.k g.D.δ 0
            (g.neckField 0 (endCutoffField g j m) j' b) 0 := by
        intro b
        refine ⟨continuousOn_const.congr (fun y hy => hneck_zero b y hy),
          by
            filter_upwards [ae_restrict_mem PieceKind.bubbleEnd.region.isOpen_strip.measurableSet] with y hy
            have hy1 : 0 < y 1 := hy
            have hy1' : 0 < (y + planeDir 0) 1 := by simp [planeDir, EuclideanSpace.single_apply, hy1]
            rw [hneck_zero b _ ⟨hy1'.le, Or.inl rfl⟩, hneck_zero b _ ⟨hy1.le, Or.inl rfl⟩],
          by
            intro ε hε
            exact ⟨0, fun y hy0 _ => by rw [hneck_zero b y ⟨hy0.le, Or.inl rfl⟩]; simpa⟩,
          ⟨fun _ _ _ => 0, ?_, ?_, ?_⟩⟩
        · intro w; induction w with
          | nil =>
            intro _
            filter_upwards [ae_restrict_mem PieceKind.bubbleEnd.region.isOpen_strip.measurableSet] with y hy
            exact hneck_zero b y ⟨le_of_lt hy, Or.inl rfl⟩
          | cons d w ih =>
            intro hlen
            refine ⟨fun _ _ => 0, ih (Nat.le_of_succ_le hlen), fun _ _ => 0, fun a => ?_,
              Eventually.of_forall fun _ => by simp⟩
            simpa using chartWeakDeriv_of_contDiffOn PieceKind.bubbleEnd.region.isOpen_strip
              (contDiffOn_const (c := (0 : ℝ))) d
        · have h0 : ∀ y ∈ PieceKind.bubbleEnd.region.period,
              (∑ l ∈ Finset.range (g.D.k + 1),
                (pieceJets 0 (g.neckField 0 (endCutoffField g j m) j' b) (fun _ _ _ => 0) y l) ^ 2) *
                Real.exp (2 * g.D.δ * PieceKind.bubbleEnd.region.distance y) = 0 := by
            intro y hy
            have hy0 : 0 ≤ y 1 := hy.2.2
            have hsum0 : ∑ l ∈ Finset.range (g.D.k + 1),
                (pieceJets 0 (g.neckField 0 (endCutoffField g j m) j' b) (fun _ _ _ => 0) y l) ^ 2 = 0 := by
              refine Finset.sum_eq_zero fun l _ => ?_
              cases l with
              | zero => simp [pieceJets, hneck_zero b y ⟨hy0, Or.inl rfl⟩, frameNormSq]
              | succ _ => simp [pieceJets, covTensorNormSq, frameNormSq]
            simp [hsum0]
          exact (integrableOn_zero : IntegrableOn (fun _ : PlaneCoord => (0 : ℝ))
            PieceKind.bubbleEnd.region.period volume).congr_fun
            (fun y hy => (h0 y hy).symm) (measurableSet_period_pos 0)
        · unfold weightedIntegral
          have h0 : ∀ y ∈ PieceKind.bubbleEnd.region.period,
              (∑ l ∈ Finset.range (g.D.k + 1),
                (pieceJets 0 (g.neckField 0 (endCutoffField g j m) j' b) (fun _ _ _ => 0) y l) ^ 2) *
                Real.exp (2 * g.D.δ * PieceKind.bubbleEnd.region.distance y) = 0 := by
            intro y hy
            have hy0 : 0 ≤ y 1 := hy.2.2
            have hsum0 : ∑ l ∈ Finset.range (g.D.k + 1),
                (pieceJets 0 (g.neckField 0 (endCutoffField g j m) j' b) (fun _ _ _ => 0) y l) ^ 2 = 0 := by
              refine Finset.sum_eq_zero fun l _ => ?_
              cases l with
              | zero => simp [pieceJets, hneck_zero b y ⟨hy0, Or.inl rfl⟩, frameNormSq]
              | succ _ => simp [pieceJets, covTensorNormSq, frameNormSq]
            simp [hsum0]
          change 0 = frameNormSq (0 : I.R) +
            ∫ x in (CylinderRegion.positive 0).period,
              (∑ l ∈ Finset.range (g.D.k + 1),
                (pieceJets 0 (g.neckField 0 (endCutoffField g j m) j' b) (fun _ _ _ => 0) x l) ^ 2) *
                Real.exp (2 * g.D.δ * PieceKind.bubbleEnd.region.distance x)
          rw [setIntegral_congr_fun (measurableSet_period_pos 0) h0]
          simp [frameNormSq]
      refine ⟨0, ?_⟩
      simp only [CylSq, h0j', ↓reduceIte, hnode_zero, map_zero]
      exact ⟨0, 0, hpiece0 true, hpiece0 false, by ring⟩
  choose b hb using hcyl_all
  exact ⟨‖(0 : g.D.S.E)‖ ^ 2 + (∑ _i : Fin g.c.m, (0 : ℝ)) + ∑ j', b j',
    htip, fun _ => 0, b, hcore_zero, hb, rfl⟩

/-! ### 3. Constant-jet vanishing `remOp (Ψ j) 0 (c_u, 0) (c_v, 0) = 0` -/

private lemma eq_zero_of_tendsto_and_inWeightedL2_pos {δ : ℝ} (hδ : 0 < δ)
    {f : PlaneCoord → ℝ} {L : ℝ}
    (hl2 : IntegrableOn (fun y => (f y) ^ 2 * Real.exp (2 * δ * y 1))
      (CylinderRegion.positive 0).period volume)
    (hlim : ∀ ε : ℝ, 0 < ε → ∃ S : ℝ, ∀ y : PlaneCoord, S ≤ y 1 → |f y - L| < ε) :
    L = 0 := by
  by_contra hne
  have hpos : 0 < |L| / 2 := half_pos (abs_pos.mpr hne)
  obtain ⟨S, hS⟩ := hlim (|L| / 2) hpos
  let S₁ : ℝ := max S 0
  have hS₁0 : 0 ≤ S₁ := le_max_right _ _
  have hlow : ∀ y : PlaneCoord, S₁ ≤ y 1 → (|L| / 2) ^ 2 ≤ (f y) ^ 2 * Real.exp (2 * δ * y 1) := by
    intro y hy
    have hdiff := hS y ((le_max_left S 0).trans hy)
    have hfy : |L| / 2 ≤ |f y| := by
      have := abs_sub_abs_le_abs_sub L (f y)
      rw [abs_sub_comm] at this
      linarith
    have hsq : (|L| / 2) ^ 2 ≤ (f y) ^ 2 := by
      rw [← sq_abs (f y)]
      exact pow_le_pow_left₀ hpos.le hfy 2
    have hexp : 1 ≤ Real.exp (2 * δ * y 1) :=
      Real.one_le_exp (mul_nonneg (mul_nonneg zero_le_two hδ.le) (hS₁0.trans hy))
    nlinarith [sq_nonneg (|L| / 2)]
  let I_tot : ℝ := ∫ y in (CylinderRegion.positive 0).period, (f y) ^ 2 * Real.exp (2 * δ * y 1)
  let M : ℝ := max 1 ((I_tot + 1) / ((|L| / 2) ^ 2))
  have hM_pos : 0 < M := lt_of_lt_of_le one_pos (le_max_left _ _)
  let Q : Set PlaneCoord := (CylinderRegion.finite S₁ (S₁ + M)).period
  have hQ_sub : Q ⊆ (CylinderRegion.positive 0).period := fun y hy =>
    ⟨hy.1, hy.2.1, hS₁0.trans hy.2.2.1⟩
  have hQ_meas : MeasurableSet Q := measurableSet_period_finite S₁ (S₁ + M)
  have hQ_vol : volume Q = ENNReal.ofReal M := by
    have h := volume_period_finite_eq (a := S₁) (b := S₁ + M) (by linarith)
    simpa [Q] using h
  have hconst_int : IntegrableOn (fun _ : PlaneCoord => (|L| / 2) ^ 2) Q volume :=
    integrableOn_const.mpr (Or.inr (by rw [hQ_vol]; exact ENNReal.ofReal_lt_top))
  have h1 : (∫ _ in Q, (|L| / 2) ^ 2) ≤ ∫ y in Q, (f y) ^ 2 * Real.exp (2 * δ * y 1) :=
    setIntegral_mono_on hconst_int (hl2.mono_set hQ_sub) hQ_meas fun y hy => hlow y hy.2.2.1
  have h2 : (∫ y in Q, (f y) ^ 2 * Real.exp (2 * δ * y 1)) ≤ I_tot :=
    setIntegral_mono_set hl2
      (Eventually.of_forall fun y => mul_nonneg (sq_nonneg _) (Real.exp_pos _).le)
      (Eventually.of_forall hQ_sub)
  have h3 : (∫ _ in Q, (|L| / 2) ^ 2) = M * (|L| / 2) ^ 2 := by
    rw [setIntegral_const, hQ_vol, ENNReal.toReal_ofReal hM_pos.le, smul_eq_mul]
  have h4 : (I_tot + 1) / ((|L| / 2) ^ 2) ≤ M := le_max_right _ _
  have h5 : I_tot + 1 ≤ M * (|L| / 2) ^ 2 := (div_le_iff₀ (pow_pos hpos 2)).mp h4
  linarith

/-- Constant-jet vanishing at the node: `remOp (Ψ j) 0 (c_u, 0) (c_v, 0) = 0` for small `c_u, c_v`. -/
theorem remOp_zero_const_vanish {g : G I} {w : W g} (hg : g.Good) (hw : w.Good)
    {R : ℝ} {Ψ : Fin g.D.N → JetBase I × JetField I → Values I}
    {K : Fin g.D.N → Set (JetBase I)} {U : Fin g.D.N → Set (JetBase I × JetField I)} {ρ : ℝ}
    (hR : 0 < R) (hρ : 0 < ρ)
    (hKU : ∀ j, IsCompact (K j) ∧ IsOpen (U j) ∧
      Set.prod (K j) (Metric.closedBall (0 : JetField I) ρ) ⊆ U j ∧
      ContDiffOn ℝ ∞ (Ψ j) (U j))
    (h0_K : ∀ j b, ∀ y ∈ AtlasFamilyNeck.interior ((0 : g.D.P).1 j),
      (AtlasFamilyNeck.position g 0 j b y,
        fderiv ℝ (AtlasFamilyNeck.position g 0 j b) y) ∈ K j)
    (h0_rem : ∀ ξ : (w.f 0).X, ‖ξ‖ ≤ R → ∀ h : (w.f 0).X, ‖h‖ ≤ R → ∀ j b,
      ∀ y ∈ AtlasFamilyNeck.interior ((0 : g.D.P).1 j),
        g.neckForm 0 (remForm w 0 ξ h) j b y =
          remOp (Ψ j)
            (AtlasFamilyNeck.position g 0 j b y, fderiv ℝ (AtlasFamilyNeck.position g 0 j b) y)
            (g.neckField 0 (w.fld 0 ξ) j b y, fderiv ℝ (g.neckField 0 (w.fld 0 ξ) j b) y)
            (g.neckField 0 (w.fld 0 h) j b y, fderiv ℝ (g.neckField 0 (w.fld 0 h) j b) y)) :
    ∃ r₀ : ℝ, 0 < r₀ ∧ r₀ ≤ ρ / 4 ∧
      ∀ j : Fin g.D.N, ∀ c_u c_v : I.R, ‖c_u‖ ≤ r₀ → ‖c_v‖ ≤ r₀ →
        remOp (Ψ j) (0 : JetBase I) (c_u, 0) (c_v, 0) = 0 := by
  have hp0 : (0 : g.D.P) ∈ g.D.Ω := hg.1.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have hδ0 : 0 < g.D.δ := hg.1.2.2.2.2.2.2.2.2.2.1
  have hk1 : 1 ≤ g.D.k := by have := hg.1.2.2.2.2.2.2.2.2.1; omega
  have hsp0 : w.SpacesAt 0 := (hw.2.2.2.2.2.self_of_nhds).1
  obtain ⟨R_ex, hRex_pos, hev_ex⟩ := Exist.Basic.proved I g w hg hw
  have hex0 := hev_ex.self_of_nhds
  obtain ⟨h0K, _⟩ := zero_mem_K_and_ball hg hρ (fun j => ⟨(hKU j).1, (hKU j).2.1, (hKU j).2.2.1⟩) h0_K
  obtain ⟨C_dec, hCdec_pos, hC_dec⟩ := flatPlane_uniform_decay g hg
  -- Lift each basis cutoff field to `(w.f 0).X`
  have hbasis : ∀ (j : Fin g.D.N) (m : G.UnitFrame (I := I)),
      ∃ ξ : (w.f 0).X, w.fld 0 ξ = endCutoffField g j m ∧ w.coeff 0 ξ = 0 := fun j m =>
    (hsp0.1 (endCutoffField g j m) 0).mpr (endCutoffField_sourceSq hg j m)
  choose ξb hξb_fld _ using hbasis
  let Bnorm : ℝ := 1 + ∑ j : Fin g.D.N, ∑ m : G.UnitFrame (I := I), ‖ξb j m‖
  have hBnorm_pos : 0 < Bnorm := by
    have hnn : 0 ≤ ∑ j : Fin g.D.N, ∑ m : G.UnitFrame (I := I), ‖ξb j m‖ :=
      Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => norm_nonneg _
    dsimp only [Bnorm]; linarith
  let r₀ : ℝ := min (ρ / 4) (min R R_ex / Bnorm)
  have hr₀_pos : 0 < r₀ := lt_min (by positivity) (div_pos (lt_min hR hRex_pos) hBnorm_pos)
  refine ⟨r₀, hr₀_pos, min_le_left _ _, fun j c_u c_v hcu hcv => ?_⟩
  let L : I.R → (w.f 0).X := fun c => ∑ m : G.UnitFrame (I := I), c m • ξb j m
  have hL_norm : ∀ c : I.R, ‖c‖ ≤ r₀ → ‖L c‖ ≤ min R R_ex := by
    intro c hc
    have hsum_le : ∑ m : G.UnitFrame (I := I), ‖ξb j m‖ ≤ Bnorm := by
      have h1 : ∑ m : G.UnitFrame (I := I), ‖ξb j m‖ ≤
          ∑ j' : Fin g.D.N, ∑ m : G.UnitFrame (I := I), ‖ξb j' m‖ :=
        Finset.single_le_sum (fun _ _ => Finset.sum_nonneg fun _ _ => norm_nonneg _) (Finset.mem_univ j)
      dsimp only [Bnorm]; linarith
    have hc_le : ‖c‖ ≤ min R R_ex / Bnorm := hc.trans (min_le_right _ _)
    calc ‖L c‖ ≤ ∑ m : G.UnitFrame (I := I), ‖c m • ξb j m‖ := norm_sum_le _ _
      _ = ∑ m : G.UnitFrame (I := I), |c m| * ‖ξb j m‖ := by
          refine Finset.sum_congr rfl fun m _ => by rw [norm_smul, Real.norm_eq_abs]
      _ ≤ ∑ m : G.UnitFrame (I := I), ‖c‖ * ‖ξb j m‖ :=
          Finset.sum_le_sum fun m _ => mul_le_mul_of_nonneg_right
            (by rw [← Real.norm_eq_abs]; exact norm_le_pi_norm c m) (norm_nonneg _)
      _ = ‖c‖ * ∑ m : G.UnitFrame (I := I), ‖ξb j m‖ := (Finset.mul_sum _ _ _).symm
      _ ≤ (min R R_ex / Bnorm) * Bnorm :=
          mul_le_mul hc_le hsum_le (Finset.sum_nonneg fun _ _ => norm_nonneg _) (by positivity)
      _ = min R R_ex := div_mul_cancel₀ _ hBnorm_pos.ne'
  let ξ := L c_u
  let h := L c_v
  have hξ_R : ‖ξ‖ ≤ R := (hL_norm c_u hcu).trans (min_le_left _ _)
  have hξ_ex : ‖ξ‖ ≤ R_ex := (hL_norm c_u hcu).trans (min_le_right _ _)
  have hh_R : ‖h‖ ≤ R := (hL_norm c_v hcv).trans (min_le_left _ _)
  -- On `y 1 > 3`, `g.neckField 0 (w.fld 0 (L c)) j true` is constant `= c`
  have hL_neck : ∀ (c : I.R) (y : PlaneCoord), 3 < y 1 →
      g.neckField 0 (w.fld 0 (L c)) j true y = c ∧
      fderiv ℝ (g.neckField 0 (w.fld 0 (L c)) j true) y = 0 := by
    intro c y hy3
    have hval : ∀ z : PlaneCoord, 3 < z 1 → g.neckField 0 (w.fld 0 (L c)) j true z = c := by
      intro z hz
      have hlin : g.neckField 0 (w.fld 0 (L c)) j true z =
          ∑ m : G.UnitFrame (I := I), c m • g.neckField 0 (w.fld 0 (ξb j m)) j true z := by
        simp only [L, map_sum, _root_.map_smul, G.neckField, G.anchored, LinearMap.sum_apply,
          LinearMap.smul_apply, Pi.smul_apply, Finset.sum_apply]
      rw [hlin]
      funext a
      simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
      have hterm : ∀ m : G.UnitFrame (I := I),
          c m * g.neckField 0 (w.fld 0 (ξb j m)) j true z a =
            if a = m then c m else 0 := by
        intro m
        rw [hξb_fld j m, endCutoffField_neckField_self hg j m true (by linarith),
          g.cut.right (z 1 - 2) (by linarith), sub_zero, one_smul]
        by_cases ham : a = m
        · subst ham; simp
        · simp [Pi.single_eq_of_ne ham, ham]
      simp_rw [hterm]
      simp
    refine ⟨hval y hy3, ?_⟩
    have hev : g.neckField 0 (w.fld 0 (L c)) j true =ᶠ[𝓝 y] fun _ => c := by
      filter_upwards [(isOpen_lt continuous_const coord1_cont).mem_nhds hy3] with z hz using hval z hz
    rw [hev.fderiv_eq, fderiv_const]; rfl
  -- Extract `IntegrableOn` of `(g.neckForm 0 (remForm w 0 ξ h) j true · i)^2 * exp(2δ y₁)` on `P0`
  have hpiece_l2 : ∀ (η : g.Form 0) (s : ℝ),
      CylSq false (g.D.k - 1) g.D.δ 0 (g.neckForm 0 η j) 0 s →
      ∀ i : Row I, InWeightedL2 (CylinderRegion.positive 0) g.D.δ
        (fun y => g.neckForm 0 η j true y i) := by
    intro η s hcyl i
    simp only [CylSq, ↓reduceIte] at hcyl
    rcases hcyl with ⟨x, _, ⟨hcont, _, _, ⟨J, _, hint, _⟩⟩, _, _⟩
    have hmeas : AEStronglyMeasurable (fun y => g.neckForm 0 η j true y i)
        (volume.restrict (CylinderRegion.positive 0).period) := by
      have hr : (neckKind g 0 j).region = CylinderRegion.positive 0 := by
        simp [neckKind, PieceKind.region]
      rw [← hr]
      exact aestronglyMeasurable_on_period_of_continuousOn_strip (ae_mem_strip_neckKind hg hp0 j)
        (((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Row I => ℝ) i).continuous.comp_continuousOn hcont).mono
          fun y hy => ⟨le_of_lt (by simpa [neckKind, PieceKind.region, CylinderRegion.strip] using hy), Or.inl rfl⟩)
    refine ⟨hmeas, hint.mono' ((hmeas.pow 2).mul
      (Real.continuous_exp.comp (continuous_const.mul (CylinderRegion.positive 0).continuous_distance)).aestronglyMeasurable)
      (Eventually.of_forall fun y => ?_)⟩
    rw [Real.norm_of_nonneg (mul_nonneg (sq_nonneg _) (Real.exp_pos _).le)]
    refine mul_le_mul_of_nonneg_right ?_ (Real.exp_pos _).le
    have h0_mem : (0 : ℕ) ∈ Finset.range (g.D.k - 1 + 1) := Finset.mem_range.mpr (Nat.zero_lt_succ _)
    have hle := Finset.single_le_sum
      (f := fun l => (pieceJets 0 (g.neckForm 0 η j true) J y l) ^ 2)
      (fun _ _ => sq_nonneg _) h0_mem
    refine le_trans ?_ hle
    simp only [pieceJets, Pi.zero_apply, sub_zero, frameNormSq,
      Real.sq_sqrt (Finset.sum_nonneg fun _ _ => sq_nonneg _)]
    exact Finset.single_le_sum (f := fun l => (g.neckForm 0 η j true y l) ^ 2)
      (fun _ _ => sq_nonneg _) (Finset.mem_univ i)
  have h1_cyl : ∃ s, CylSq false (g.D.k - 1) g.D.δ 0 (g.neckForm 0 (w.form 0 ((w.f 0).F (ξ + h))) j) 0 s := by
    rcases (hsp0.2.2.2.1 ((w.f 0).F (ξ + h))).2 with ⟨_, b, _, hb, _⟩
    exact ⟨b j, hb j⟩
  have h2_cyl : ∃ s, CylSq false (g.D.k - 1) g.D.δ 0 (g.neckForm 0 (w.form 0 ((w.f 0).F ξ)) j) 0 s := by
    rcases (hsp0.2.2.2.1 ((w.f 0).F ξ)).2 with ⟨_, b, _, hb, _⟩
    exact ⟨b j, hb j⟩
  have h3_cyl : ∃ s, CylSq false (g.D.k - 1) g.D.δ 0 (g.neckForm 0 (diffForm w 0 ξ h) j) 0 s := by
    rcases hex0 ξ hξ_ex h with ⟨b, hb⟩
    exact ⟨b j, hb j⟩
  rcases h1_cyl with ⟨s1, hs1⟩
  rcases h2_cyl with ⟨s2, hs2⟩
  rcases h3_cyl with ⟨s3, hs3⟩
  have hrem_l2 : ∀ i : Row I,
      IntegrableOn (fun y => (g.neckForm 0 (remForm w 0 ξ h) j true y i) ^ 2 *
          Real.exp (2 * g.D.δ * y 1))
        (CylinderRegion.positive 0).period volume := by
    intro i
    have hpt : ∀ y, g.neckForm 0 (remForm w 0 ξ h) j true y i =
        (g.neckForm 0 (w.form 0 ((w.f 0).F (ξ + h))) j true y i +
          -(g.neckForm 0 (w.form 0 ((w.f 0).F ξ)) j true y i)) +
          -(g.neckForm 0 (diffForm w 0 ξ h) j true y i) := by
      intro y
      simp only [remForm, G.neckForm, G.anchored, map_sub, Pi.sub_apply]
      ring
    have hneg : ∀ f : PlaneCoord → ℝ, InWeightedL2 (CylinderRegion.positive 0) g.D.δ f →
        InWeightedL2 (CylinderRegion.positive 0) g.D.δ (fun y => -(f y)) := fun f hf =>
      ⟨hf.1.neg, by simpa [neg_sq] using hf.2⟩
    have hl2 := inWeightedL2_add
      (inWeightedL2_add (hpiece_l2 _ s1 hs1 i) (hneg _ (hpiece_l2 _ s2 hs2 i)))
      (hneg _ (hpiece_l2 _ s3 hs3 i))
    simp_rw [hpt]
    simpa [CylinderRegion.distance] using hl2.2
  -- Show `xb ↦ remOp (Ψ j) xb (c_u, 0) (c_v, 0)` is continuous at `0 : JetBase I`
  have hcont_rem : ContinuousAt (fun xb : JetBase I => remOp (Ψ j) xb (c_u, 0) (c_v, 0)) 0 := by
    have hcu_ball : ((c_u, (0 : PlaneCoord →L[ℝ] I.R)) : JetField I) ∈ Metric.closedBall 0 ρ := by
      simp only [Metric.mem_closedBall, dist_zero_right, Prod.norm_def, norm_zero, max_le_iff]
      exact ⟨hcu.trans (by linarith [min_le_left (ρ / 4) (min R R_ex / Bnorm)]), hρ.le⟩
    have hcuv_ball : ((c_u, (0 : PlaneCoord →L[ℝ] I.R)) + (c_v, (0 : PlaneCoord →L[ℝ] I.R)) : JetField I) ∈
        Metric.closedBall 0 ρ := by
      have hsum_norm : ‖((c_u, (0 : PlaneCoord →L[ℝ] I.R)) + (c_v, (0 : PlaneCoord →L[ℝ] I.R)) : JetField I)‖ ≤
          ‖c_u‖ + ‖c_v‖ := by
        calc ‖((c_u, (0 : PlaneCoord →L[ℝ] I.R)) + (c_v, (0 : PlaneCoord →L[ℝ] I.R)) : JetField I)‖
            = ‖((c_u + c_v, (0 : PlaneCoord →L[ℝ] I.R)) : JetField I)‖ := by simp
          _ = ‖c_u + c_v‖ := by simp [Prod.norm_def, norm_nonneg]
          _ ≤ ‖c_u‖ + ‖c_v‖ := norm_add_le _ _
      simp only [Metric.mem_closedBall, dist_zero_right]
      linarith [hsum_norm, hcu, hcv, min_le_left (ρ / 4) (min R R_ex / Bnorm)]
    have hmem1 : ((0 : JetBase I), (c_u, (0 : PlaneCoord →L[ℝ] I.R)) + (c_v, 0)) ∈ U j :=
      (hKU j).2.2.1 ⟨h0K j, hcuv_ball⟩
    have hmem0 : ((0 : JetBase I), (c_u, (0 : PlaneCoord →L[ℝ] I.R))) ∈ U j :=
      (hKU j).2.2.1 ⟨h0K j, hcu_ball⟩
    have hc1 : ContinuousAt (fun xb : JetBase I => Ψ j (xb, (c_u, 0) + (c_v, 0))) 0 :=
      ((hKU j).2.2.2.continuousOn.continuousAt ((hKU j).2.1.mem_nhds hmem1)).comp
        (f := fun xb : JetBase I => (xb, (c_u, (0 : PlaneCoord →L[ℝ] I.R)) + (c_v, 0)))
        (continuousAt_id.prod continuousAt_const)
    have hc0 : ContinuousAt (fun xb : JetBase I => Ψ j (xb, (c_u, 0))) 0 :=
      ((hKU j).2.2.2.continuousOn.continuousAt ((hKU j).2.1.mem_nhds hmem0)).comp
        (f := fun xb : JetBase I => (xb, (c_u, (0 : PlaneCoord →L[ℝ] I.R))))
        (continuousAt_id.prod continuousAt_const)
    have hD_eq : (fun xb : JetBase I => fderiv ℝ (fun q => Ψ j (xb, q)) (c_u, 0) (c_v, 0)) =ᶠ[𝓝 0]
        fun xb => fderiv ℝ (Ψ j) (xb, (c_u, 0)) (0, (c_v, 0)) := by
      have hpre : IsOpen {xb : JetBase I | (xb, (c_u, (0 : PlaneCoord →L[ℝ] I.R))) ∈ U j} :=
        (hKU j).2.1.preimage (continuous_id.prod_mk continuous_const)
      filter_upwards [hpre.mem_nhds hmem0] with xb hxb
      have hd : DifferentiableAt ℝ (Ψ j) (xb, (c_u, 0)) :=
        ((hKU j).2.2.2.contDiffAt ((hKU j).2.1.mem_nhds hxb)).differentiableAt (by simp)
      have hinr : HasFDerivAt (fun q : JetField I => (xb, q))
          (ContinuousLinearMap.inr ℝ (JetBase I) (JetField I)) (c_u, 0) :=
        (hasFDerivAt_const xb (c_u, 0)).prod (hasFDerivAt_id (c_u, 0))
      change fderiv ℝ (Ψ j ∘ fun q => (xb, q)) (c_u, 0) (c_v, 0) = _
      rw [(hd.hasFDerivAt.comp (c_u, 0) hinr).fderiv]; rfl
    have hcD : ContinuousAt (fun xb : JetBase I => fderiv ℝ (fun q => Ψ j (xb, q)) (c_u, 0) (c_v, 0)) 0 := by
      refine ContinuousAt.congr ?_ hD_eq.symm
      have hDF : ContDiffOn ℝ ∞
          (fun q => fderiv ℝ (Ψ j) q (0, (c_v, (0 : PlaneCoord →L[ℝ] I.R)))) (U j) :=
        ((hKU j).2.2.2.fderiv_of_isOpen (hKU j).2.1 (by simp)).clm_apply contDiffOn_const
      exact (hDF.continuousOn.continuousAt ((hKU j).2.1.mem_nhds hmem0)).comp
        (f := fun xb : JetBase I => (xb, (c_u, (0 : PlaneCoord →L[ℝ] I.R))))
        (continuousAt_id.prod continuousAt_const)
    exact (hc1.sub hc0).sub hcD
  -- Conclude coordinatewise
  funext i
  refine eq_zero_of_tendsto_and_inWeightedL2_pos hδ0 (hrem_l2 i) fun ε hε => ?_
  have hci : ContinuousAt (fun xb : JetBase I => remOp (Ψ j) xb (c_u, 0) (c_v, 0) i) 0 :=
    ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Row I => ℝ) i).continuous.continuousAt).comp hcont_rem
  obtain ⟨δb, hδb_pos, hδb⟩ := Metric.continuousAt_iff.mp hci ε hε
  let S : ℝ := max 4 (Real.log (2 * C_dec / δb) + 1)
  refine ⟨S, fun y hyS => ?_⟩
  have hy4 : 4 ≤ y 1 := (le_max_left _ _).trans hyS
  have hy3 : 3 < y 1 := by linarith
  have hy_int : y ∈ AtlasFamilyNeck.interior ((0 : g.D.P).1 j) := ⟨by linarith, Or.inl rfl⟩
  rw [h0_rem ξ hξ_R h hh_R j true y hy_int, (hL_neck c_u y hy3).1, (hL_neck c_u y hy3).2,
    (hL_neck c_v y hy3).1, (hL_neck c_v y hy3).2]
  have hxb_lt : ‖(AtlasFamilyNeck.position g 0 j true y,
      fderiv ℝ (AtlasFamilyNeck.position g 0 j true) y)‖ < δb := by
    have hy_strip : y ∈ (neckKind g 0 j).region.strip := by
      rw [neckKind_strip_eq_interior]; exact hy_int
    have hd : (neckKind g 0 j).region.distance y = y 1 := by
      simp [neckKind, PieceKind.region, CylinderRegion.distance]
    have h0 := hC_dec 0 hp0 j true (Or.inl rfl) y hy_strip [] (Nat.zero_le _)
    have hd0 := hC_dec 0 hp0 j true (Or.inl rfl) y hy_strip [0] hk1
    have hd1 := hC_dec 0 hp0 j true (Or.inl rfl) y hy_strip [1] hk1
    rw [hd] at h0 hd0 hd1
    have hfd := norm_fderiv_le_of_partialWord (mul_nonneg hCdec_pos.le (Real.exp_pos _).le) hd0 hd1
    have hxb_le : ‖(AtlasFamilyNeck.position g 0 j true y,
        fderiv ℝ (AtlasFamilyNeck.position g 0 j true) y)‖ ≤ (2 * C_dec) * Real.exp (-y 1) := by
      rw [Prod.norm_def, max_le_iff]
      refine ⟨?_, ?_⟩
      · change ‖flatPlane g 0 j true y‖ ≤ _
        have h0' : ‖flatPlane g 0 j true y‖ ≤ C_dec * Real.exp (-y 1) := h0
        linarith [mul_nonneg hCdec_pos.le (Real.exp_pos (-y 1)).le]
      · change ‖fderiv ℝ (flatPlane g 0 j true) y‖ ≤ _; linarith
    have hlog : Real.log (2 * C_dec / δb) < y 1 := by
      have : Real.log (2 * C_dec / δb) + 1 ≤ S := le_max_right _ _
      linarith
    have hexp_lt : (2 * C_dec) * Real.exp (-y 1) < δb := by
      have h1 : 2 * C_dec / δb < Real.exp (y 1) := by
        rw [← Real.exp_log (by positivity : 0 < 2 * C_dec / δb)]
        exact Real.exp_lt_exp.mpr hlog
      rw [Real.exp_neg, ← div_eq_mul_inv, div_lt_iff₀ (Real.exp_pos _)]
      have h2 := (div_lt_iff₀ hδb_pos).mp h1
      linarith [mul_comm (Real.exp (y 1)) δb]
    exact lt_of_le_of_lt hxb_le hexp_lt
  simpa [Real.dist_eq, dist_zero_right] using hδb (by simpa [dist_zero_right] using hxb_lt)

end ImplicitAtlas.Impl.Full.GW.AtlasRegularity.GeometricFamily.Residual.Diff.Neck.Rem.Sobolev
