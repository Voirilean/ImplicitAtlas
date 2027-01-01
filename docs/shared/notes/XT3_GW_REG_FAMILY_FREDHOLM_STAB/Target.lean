import ImplicitAtlas.Impl.Full.GW.AtlasRegularity.GeometricFamily.Plumbing.Nodes.Annuli
import ImplicitAtlas.Impl.Full.GW.AtlasRegularity.GeometricFamily.Plumbing.Preglue.Surface
import ImplicitAtlas.Impl.Full.GW.AtlasRegularity.GeometricFamily.Residual.Small.WeightedSplit
import ImplicitAtlas.Impl.Full.GW.AtlasRegularity.GeometricFamily.Residual.Diff.Neck.Exist.WeakJetComp

/-! Scratch: finite-order smooth cylinder fields have finite weighted target norms. -/

noncomputable section

open scoped Manifold ContDiff Topology
open Set Filter MeasureTheory
open ImplicitAtlas.Full ImplicitAtlas.Full.GW ImplicitAtlas.Full.GW.AtlasFamily
open ImplicitAtlas.Full.AN ImplicitAtlas.Full.EL ImplicitAtlas.Full.DM
open ImplicitAtlas.Impl.Full.GW.AtlasRegularity.GeometricFamily.Residual.Small
open ImplicitAtlas.Impl.Full.GW.AtlasRegularity.GeometricFamily.Residual.Diff.Neck.Exist
open ImplicitAtlas.Impl.Full.GW.AtlasRegularity.GeometricFamily.Plumbing.Nodes

namespace ImplicitAtlas.Impl.Full.GW.AtlasRegularity.GeometricFamily.Fredholm.Stabilization.Target

set_option maxHeartbeats 2000000
set_option synthInstance.maxHeartbeats 200000

/-- A cylinder coordinate direction, pushed forward to the disc plane. -/
def vf (d : Fin 2) (s : ℂ) : ℂ := logDisc (planeDir d) * s

def word (F : ℂ → ℝ) : List (Fin 2) → ℂ → ℝ
  | [] => F
  | d :: w => fun s => fderiv ℝ (word F w) s (vf d s)

lemma vf_zero (d : Fin 2) : vf d 0 = 0 := mul_zero _

lemma word_zero {F : ℂ → ℝ} (h0 : F 0 = 0) : ∀ w, word F w 0 = 0
  | [] => h0
  | d :: w => by
      show fderiv ℝ (word F w) 0 (vf d 0) = 0
      rw [vf_zero, map_zero]

lemma word_contDiffOn {F : ℂ → ℝ} {r : ℝ} {m : ℕ}
    (hF : ContDiffOn ℝ (m : WithTop ℕ∞) F (Metric.ball 0 r)) :
    ∀ (w : List (Fin 2)) (p : ℕ), p + w.length ≤ m →
      ContDiffOn ℝ (p : WithTop ℕ∞) (word F w) (Metric.ball 0 r)
  | [], p, h => hF.of_le (by exact_mod_cast (by simpa using h : p ≤ m))
  | d :: w, p, h => by
      have ih := word_contDiffOn hF w (p+1) (by simp at h; omega)
      have h1 : ContDiffOn ℝ (p : WithTop ℕ∞) (fderiv ℝ (word F w)) (Metric.ball 0 r) :=
        ih.fderiv_of_isOpen Metric.isOpen_ball (by exact_mod_cast le_rfl)
      have h2 : ContDiffOn ℝ (p : WithTop ℕ∞) (vf d) (Metric.ball 0 r) :=
        (contDiff_const.mul contDiff_id).contDiffOn
      exact h1.clm_apply h2

lemma partialWord_disc {F : ℂ → ℝ} {r : ℝ} {m : ℕ}
    (hF : ContDiffOn ℝ (m : WithTop ℕ∞) F (Metric.ball 0 r)) :
    ∀ (w : List (Fin 2)), w.length ≤ m → ∀ y : PlaneCoord, disc y ∈ Metric.ball (0:ℂ) r →
      partialWord w (fun z => F (disc z)) y = word F w (disc y)
  | [], _, _, _ => rfl
  | d :: w, h, y, hy => by
      have hw : w.length + 1 ≤ m := by simpa using h
      have hO : IsOpen (disc ⁻¹' Metric.ball (0:ℂ) r) :=
        Metric.isOpen_ball.preimage disc_smooth.continuous
      have heq : partialWord w (fun z => F (disc z)) =ᶠ[𝓝 y] fun z => word F w (disc z) :=
        eventually_of_mem (hO.mem_nhds hy) fun z hz =>
          partialWord_disc hF w (by omega) z hz
      have hdiff : DifferentiableAt ℝ (word F w) (disc y) :=
        ((word_contDiffOn hF w 1 (by omega)).differentiableOn (by exact_mod_cast le_rfl)).differentiableAt
          (Metric.isOpen_ball.mem_nhds hy)
      show fderiv ℝ (partialWord w (fun z => F (disc z))) y (planeDir d) =
        fderiv ℝ (word F w) (disc y) (vf d (disc y))
      rw [heq.fderiv_eq, show (fun z => word F w (disc z)) = word F w ∘ disc from rfl,
        fderiv_comp y hdiff (disc_smooth.differentiable (by exact_mod_cast le_top) y),
        ContinuousLinearMap.comp_apply, d_disc]
      rfl

lemma word_bound {F : ℂ → ℝ} {r : ℝ} {m : ℕ} (hr : 0 < r) (h0 : F 0 = 0)
    (hF : ContDiffOn ℝ (m : WithTop ℕ∞) F (Metric.ball 0 r)) (w : List (Fin 2))
    (hw : w.length + 1 ≤ m) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ s : ℂ, ‖s‖ ≤ r/2 → |word F w s| ≤ C * ‖s‖ := by
  have hsub : Metric.closedBall (0:ℂ) (r/2) ⊆ Metric.ball 0 r :=
    Metric.closedBall_subset_ball (by linarith)
  have h1 := word_contDiffOn hF w 1 (by omega)
  have hc : ContinuousOn (fderiv ℝ (word F w)) (Metric.ball 0 r) :=
    h1.continuousOn_fderiv_of_isOpen Metric.isOpen_ball (by exact_mod_cast le_rfl)
  obtain ⟨C, hC⟩ :=
    (isCompact_closedBall (0:ℂ) (r/2)).exists_bound_of_continuousOn (hc.mono hsub)
  refine ⟨max C 0, le_max_right _ _, fun s hs => ?_⟩
  have hdiff : ∀ x ∈ Metric.closedBall (0:ℂ) (r/2), DifferentiableAt ℝ (word F w) x :=
    fun x hx => (h1.differentiableOn (by exact_mod_cast le_rfl)).differentiableAt
      (Metric.isOpen_ball.mem_nhds (hsub hx))
  have hs' : s ∈ Metric.closedBall (0:ℂ) (r/2) := by simpa using hs
  have h := (convex_closedBall (0:ℂ) (r/2)).norm_image_sub_le_of_norm_fderiv_le hdiff
    (fun x hx => (hC x hx).trans (le_max_left C 0))
    (Metric.mem_closedBall_self (by linarith)) hs'
  simpa [word_zero h0 w, Real.norm_eq_abs] using h

lemma partialWord_germ {f g : PlaneCoord → ℝ} {x : PlaneCoord} :
    ∀ (w : List (Fin 2)), f =ᶠ[𝓝 x] g → partialWord w f =ᶠ[𝓝 x] partialWord w g
  | [], h => h
  | d :: w, h => by
      have ih := partialWord_germ w h
      exact ih.fderiv.mono fun y hy => by
        show fderiv ℝ (partialWord w f) y (planeDir d) = fderiv ℝ (partialWord w g) y (planeDir d)
        rw [hy]

lemma sq_pieceJets {ι : Type} [Fintype ι] {f : PlaneCoord → ι → ℝ}
    {G : List (Fin 2) → PlaneCoord → ι → ℝ} (hG : G [] = f) (x : PlaneCoord) (j : ℕ) :
    (pieceJets 0 f G x j)^2 = ∑ w : Fin j → Fin 2, ∑ i, (G (List.ofFn w) x i)^2 := by
  cases j with
  | zero =>
      simp only [pieceJets, sub_zero]
      rw [Real.sq_sqrt]
      · simp [frameNormSq, hG]
      · exact Finset.sum_nonneg fun i _ => sq_nonneg _
  | succ j =>
      simp only [pieceJets]
      rw [Real.sq_sqrt]
      · rfl
      · exact Finset.sum_nonneg fun w _ => Finset.sum_nonneg fun i _ => sq_nonneg _

def jetsOf {ι : Type} (f : PlaneCoord → ι → ℝ) : List (Fin 2) → PlaneCoord → ι → ℝ :=
  fun w y i => partialWord w (fun z => f z i) y

lemma continuousOn_jetSum {ι : Type} [Fintype ι] {m : ℕ} {f : PlaneCoord → ι → ℝ}
    {U : Set PlaneCoord} (hU : IsOpen U)
    (hf : ∀ i, ContDiffOn ℝ (m : WithTop ℕ∞) (fun y => f y i) U) :
    ContinuousOn (fun x => ∑ j ∈ Finset.range (m-1+1), (pieceJets 0 f (jetsOf f) x j)^2) U := by
  refine continuousOn_finset_sum _ fun j hj => ?_
  have hlen : ∀ w : Fin j → Fin 2, (List.ofFn w).length ≤ m := fun w => by
    rw [List.length_ofFn]
    exact (Nat.le_of_lt_succ (Finset.mem_range.mp hj)).trans (Nat.sub_le _ _)
  have : (fun x => (pieceJets 0 f (jetsOf f) x j)^2) =
      fun x => ∑ w : Fin j → Fin 2, ∑ i, (jetsOf f (List.ofFn w) x i)^2 :=
    funext fun x => sq_pieceJets (G := jetsOf f) (f := f) rfl x j
  rw [this]
  refine continuousOn_finset_sum _ fun w _ => continuousOn_finset_sum _ fun i _ => ?_
  exact ((partialWord_contDiffOn_nat hU (hf i) _ (hlen w)).continuousOn).pow 2

lemma jetsOf_cov {ι : Type} [Fintype ι] {m : ℕ} {f : PlaneCoord → ι → ℝ}
    {U : Set PlaneCoord} (hU : IsOpen U)
    (hf : ∀ i, ContDiffOn ℝ (m : WithTop ℕ∞) (fun y => f y i) U) :
    HasCovJet U 0 (m-1) f (jetsOf f) :=
  fun w hw => hasCovJet_of_contDiffOn_nat hU hf w (hw.trans (Nat.sub_le _ _))

def box2 (a b : ℝ) : Set PlaneCoord := (fun q : ℝ × ℝ => !₂[q.1, q.2]) '' (Icc 0 1 ×ˢ Icc a b)

lemma isCompact_box2 (a b : ℝ) : IsCompact (box2 a b) := by
  refine (isCompact_Icc.prod isCompact_Icc).image ?_
  exact (PiLp.continuous_equiv_symm 2 _).comp (continuous_pi fun i => by
    fin_cases i
    exacts [continuous_fst, continuous_snd])

lemma mem_box2 {a b : ℝ} {x : PlaneCoord} (h0 : x 0 ∈ Icc (0:ℝ) 1) (h1 : x 1 ∈ Icc a b) :
    x ∈ box2 a b := by
  refine ⟨(x 0, x 1), ⟨h0, h1⟩, ?_⟩
  ext i
  fin_cases i <;> rfl

lemma continuous_coord1 : Continuous fun x : PlaneCoord => x 1 :=
  (EuclideanSpace.proj (1 : Fin 2)).continuous

/-- A half cylinder end whose field extends over the node and vanishes there. -/
lemma endPiece {ι : Type} [Fintype ι] {δ : ℝ} (hδ : δ < 1) {m : ℕ} (hm : 1 ≤ m)
    {f : PlaneCoord → ι → ℝ} {U : Set PlaneCoord} (hU : IsOpen U)
    (hsub : {y : PlaneCoord | 0 ≤ y 1} ⊆ U)
    (hf : ∀ i, ContDiffOn ℝ (m : WithTop ℕ∞) (fun y => f y i) U)
    (F : ι → ℂ → ℝ) {r : ℝ} (hr : 0 < r)
    (hF : ∀ i, ContDiffOn ℝ (m : WithTop ℕ∞) (F i) (Metric.ball 0 r))
    (h0 : ∀ i, F i 0 = 0) (R : ℝ)
    (hfF : ∀ y : PlaneCoord, R < y 1 → ∀ i, f y i = F i (disc y)) :
    ∃ s, HasPieceNormSq (CylinderRegion.positive 0) 0 (m-1) δ 0 f s := by
  have hstrip : (CylinderRegion.positive 0).strip ⊆ U := fun y (hy : 0 < y 1) => hsub (le_of_lt hy)
  have hstripO := CylinderRegion.isOpen_strip (CylinderRegion.positive 0)
  have hjet : HasCovJet (CylinderRegion.positive 0).strip 0 (m-1) f (jetsOf f) :=
    jetsOf_cov hstripO (fun i => (hf i).mono hstrip)
  have hdec : ∀ (w : List (Fin 2)) (i : ι), ∃ A : ℝ, 0 ≤ A ∧ (w.length ≤ m-1 →
      ∀ x : PlaneCoord, x 0 ∈ Icc (0:ℝ) 1 → 0 ≤ x 1 → |jetsOf f w x i| ≤ A * Real.exp (-x 1)) := by
    intro w i
    by_cases hw : w.length ≤ m-1
    swap
    · exact ⟨0, le_rfl, fun h => absurd h hw⟩
    have hw1 : w.length + 1 ≤ m := by omega
    obtain ⟨C, hC0, hC⟩ := word_bound hr (h0 i) (hF i) w hw1
    set R' : ℝ := max (max (R+1) 0) (-Real.log (r/2)) with hR'
    have hcont : ContinuousOn (fun x => jetsOf f w x i) U :=
      (partialWord_contDiffOn_nat hU (hf i) w (by omega)).continuousOn
    have hK : box2 0 R' ⊆ U := by
      rintro x ⟨q, ⟨-, hq⟩, rfl⟩
      exact hsub hq.1
    obtain ⟨B, hB⟩ := (isCompact_box2 0 R').exists_bound_of_continuousOn (hcont.mono hK)
    refine ⟨max (max B 0 * Real.exp R') C, le_trans hC0 (le_max_right _ _),
      fun _ x hx0 hx1 => ?_⟩
    by_cases hxR : x 1 ≤ R'
    · have h1 : ‖jetsOf f w x i‖ ≤ B := hB x (mem_box2 hx0 ⟨hx1, hxR⟩)
      calc |jetsOf f w x i| ≤ max B 0 := by
            rw [← Real.norm_eq_abs]; exact h1.trans (le_max_left _ _)
        _ = max B 0 * Real.exp R' * Real.exp (-R') := by
            rw [mul_assoc, ← Real.exp_add, add_neg_cancel, Real.exp_zero, mul_one]
        _ ≤ max B 0 * Real.exp R' * Real.exp (-x 1) := by
            refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (by linarith)) ?_
            exact mul_nonneg (le_max_right _ _) (Real.exp_pos _).le
        _ ≤ max (max B 0 * Real.exp R') C * Real.exp (-x 1) :=
            mul_le_mul_of_nonneg_right (le_max_left _ _) (Real.exp_pos _).le
    · push_neg at hxR
      have hR1 : R + 1 ≤ R' := le_trans (le_max_left _ _) (le_max_left _ _)
      have hlog : -Real.log (r/2) ≤ R' := le_max_right _ _
      have hnorm : ∀ y : PlaneCoord, R' < y 1 → ‖disc y‖ ≤ r/2 := by
        intro y hy
        rw [disc_norm]
        calc Real.exp (-y 1) ≤ Real.exp (Real.log (r/2)) := Real.exp_le_exp.mpr (by linarith)
          _ = r/2 := Real.exp_log (by linarith)
      have hopen : IsOpen {y : PlaneCoord | R' < y 1} :=
        isOpen_lt continuous_const continuous_coord1
      have hmem : disc x ∈ Metric.ball (0:ℂ) r := by
        rw [Metric.mem_ball, dist_zero_right]
        exact lt_of_le_of_lt (hnorm x hxR) (by linarith)
      have heq : jetsOf f w x i = partialWord w (fun z => F i (disc z)) x := by
        have : (fun z => f z i) =ᶠ[𝓝 x] fun z => F i (disc z) :=
          eventually_of_mem (hopen.mem_nhds hxR) fun z (hz : R' < z 1) =>
            hfF z (by linarith) i
        exact (partialWord_germ w this).eq_of_nhds
      rw [heq, partialWord_disc (hF i) w (by omega) x hmem]
      calc |word (F i) w (disc x)| ≤ C * ‖disc x‖ := hC _ (hnorm x hxR)
        _ = C * Real.exp (-x 1) := by rw [disc_norm]
        _ ≤ max (max B 0 * Real.exp R') C * Real.exp (-x 1) :=
            mul_le_mul_of_nonneg_right (le_max_right _ _) (Real.exp_pos _).le
  choose A hA0 hA using hdec
  set T : ℝ := ∑ j ∈ Finset.range (m-1+1), ∑ w : Fin j → Fin 2, ∑ i, (A (List.ofFn w) i)^2 with hT
  have hdist : ∀ x : PlaneCoord, (CylinderRegion.positive 0).distance x = x 1 := fun x => by
    simp [CylinderRegion.distance]
  have hbound : ∀ x ∈ (CylinderRegion.positive 0).period,
      (∑ j ∈ Finset.range (m-1+1), (pieceJets 0 f (jetsOf f) x j)^2) *
        Real.exp (2*δ*(CylinderRegion.positive 0).distance x)
        ≤ T * Real.exp (-2*(1-δ)*x 1) := by
    intro x hx
    have hx0 : 0 ≤ x 0 := hx.1
    have hx0' : x 0 < 1 := hx.2.1
    have hx1 : (0:ℝ) ≤ x 1 := hx.2.2
    have hsum : (∑ j ∈ Finset.range (m-1+1), (pieceJets 0 f (jetsOf f) x j)^2)
        ≤ T * Real.exp (-x 1)^2 := by
      rw [hT, Finset.sum_mul]
      refine Finset.sum_le_sum fun j hj => ?_
      rw [sq_pieceJets (G := jetsOf f) (f := f) rfl, Finset.sum_mul]
      refine Finset.sum_le_sum fun w _ => ?_
      rw [Finset.sum_mul]
      refine Finset.sum_le_sum fun i _ => ?_
      have hlen : (List.ofFn w).length ≤ m-1 := by
        rw [List.length_ofFn]; exact Nat.le_of_lt_succ (Finset.mem_range.mp hj)
      have h := hA (List.ofFn w) i hlen x ⟨hx0, hx0'.le⟩ hx1
      rw [← mul_pow]
      exact sq_le_sq' (neg_le_of_abs_le h) (le_of_abs_le h)
    rw [hdist]
    refine (mul_le_mul_of_nonneg_right hsum (Real.exp_pos _).le).trans_eq ?_
    rw [mul_assoc, ← Real.exp_nat_mul, ← Real.exp_add]
    congr 2
    push_cast
    ring
  have hP : (CylinderRegion.positive 0).period ⊆ U := fun x hx => hsub hx.2.2
  have hcont : ContinuousOn (fun x =>
      (∑ j ∈ Finset.range (m-1+1), (pieceJets 0 f (jetsOf f) x j)^2) *
        Real.exp (2*δ*(CylinderRegion.positive 0).distance x)) U := by
    refine (continuousOn_jetSum hU hf).mul ?_
    simp only [hdist]
    exact (Real.continuous_exp.comp (continuous_const.mul continuous_coord1)).continuousOn
  have hint : Integrable (fun x =>
      (∑ j ∈ Finset.range (m-1+1), (pieceJets 0 f (jetsOf f) x j)^2) *
        Real.exp (2*δ*(CylinderRegion.positive 0).distance x))
      (volume.restrict (CylinderRegion.positive 0).period) := by
    refine Integrable.mono' (g := fun x : PlaneCoord => T * Real.exp (-2*(1-δ)*x 1))
      ((integrableOn_exp_period hδ).const_mul T) ?_ ?_
    · exact (hcont.mono hP).aestronglyMeasurable (measurableSet_period_pos 0)
    · refine (ae_restrict_iff' (measurableSet_period_pos 0)).2 (Eventually.of_forall fun x hx => ?_)
      rw [Real.norm_of_nonneg (mul_nonneg (Finset.sum_nonneg fun j _ => sq_nonneg _)
        (Real.exp_pos _).le)]
      exact hbound x hx
  exact ⟨_, jetsOf f, hjet, hint, rfl⟩

/-- A finite neck: only finite-order smoothness is needed. -/
lemma neckPiece {ι : Type} [Fintype ι] (δ : ℝ) {m : ℕ} (hm : 1 ≤ m) {S : ℝ}
    {f : PlaneCoord → ι → ℝ} {U : Set PlaneCoord} (hU : IsOpen U)
    (hsub : {y : PlaneCoord | 0 ≤ y 1 ∧ y 1 ≤ 6*S} ⊆ U)
    (hf : ∀ i, ContDiffOn ℝ (m : WithTop ℕ∞) (fun y => f y i) U) :
    ∃ s, HasPieceNormSq (CylinderRegion.finite 0 (6*S)) 0 (m-1) δ 0 f s := by
  have hstrip : (CylinderRegion.finite 0 (6*S)).strip ⊆ U :=
    fun y hy => hsub ⟨le_of_lt hy.1, le_of_lt hy.2⟩
  have hstripO := CylinderRegion.isOpen_strip (CylinderRegion.finite 0 (6*S))
  have hjet : HasCovJet (CylinderRegion.finite 0 (6*S)).strip 0 (m-1) f (jetsOf f) :=
    jetsOf_cov hstripO (fun i => (hf i).mono hstrip)
  have hperiod : (CylinderRegion.finite 0 (6*S)).period ⊆ box2 0 (6*S) := fun x hx =>
    mem_box2 ⟨hx.1, le_of_lt hx.2.1⟩ hx.2.2
  have hK : box2 0 (6*S) ⊆ U := by
    rintro x ⟨q, ⟨-, hq⟩, rfl⟩
    exact hsub hq
  have hcont : ContinuousOn (fun x =>
      (∑ j ∈ Finset.range (m-1+1), (pieceJets 0 f (jetsOf f) x j)^2) *
        Real.exp (2*δ*(CylinderRegion.finite 0 (6*S)).distance x)) U :=
    (continuousOn_jetSum hU hf).mul
      (Real.continuous_exp.comp (continuous_const.mul
        (CylinderRegion.continuous_distance _))).continuousOn
  have hint := ((hcont.mono hK).integrableOn_compact (isCompact_box2 0 (6*S))
    (μ := volume)).mono_set hperiod
  exact ⟨_, jetsOf f, hjet, hint, rfl⟩

/-- A compact part: the unit disc inside the chart disc of radius two. -/
lemma corePiece {ι : Type} [Fintype ι] {m : ℕ} (hm : 1 ≤ m) {f : PlaneCoord → ι → ℝ}
    (hf : ∀ i, ContDiffOn ℝ (m : WithTop ℕ∞) (fun y => f y i) (disk 2)) :
    ∃ r, CompactSq (m-1) f r := by
  have hdo : IsOpen (disk 2) := Metric.isOpen_ball
  have hfc : ContinuousOn f (disk 2) := continuousOn_pi.mpr fun i => (hf i).continuousOn
  have hjet : HasCovJet (disk 2) 0 (m-1) f (jetsOf f) := jetsOf_cov hdo hf
  have hsub : Metric.closedBall (0:PlaneCoord) 1 ⊆ disk 2 :=
    Metric.closedBall_subset_ball (by norm_num)
  have hcont : ContinuousOn (fun x =>
      (∑ j ∈ Finset.range (m-1+1), (pieceJets 0 f (jetsOf f) x j)^2) *
        Real.exp (2*0*(fun _ : PlaneCoord => (0:ℝ)) x)) (disk 2) :=
    (continuousOn_jetSum hdo hf).mul continuousOn_const
  have hint : IntegrableOn (fun x =>
      (∑ j ∈ Finset.range (m-1+1), (pieceJets 0 f (jetsOf f) x j)^2) *
        Real.exp (2*0*(fun _ : PlaneCoord => (0:ℝ)) x)) (disk 1) volume :=
    ((hcont.mono hsub).integrableOn_compact (isCompact_closedBall _ _)).mono_set
      Metric.ball_subset_closedBall
  exact ⟨_, hfc, jetsOf f, hjet, hint, rfl⟩

lemma disc_shift (y : PlaneCoord) : disc (y + planeDir 0) = disc y := by
  have h0 : (y + planeDir 0) 0 = y 0 + 1 := by simp [planeDir]
  have h1 : (y + planeDir 0) 1 = y 1 := by simp [planeDir]
  have hl : logDisc (y + planeDir 0) = logDisc y - 2 * Real.pi * Complex.I := by
    apply Complex.ext
    · change -((y + planeDir 0) 1) = (logDisc y - 2*Real.pi*Complex.I).re
      rw [h1]; simp [logDisc]
    · change -(2*Real.pi*((y + planeDir 0) 0)) = (logDisc y - 2*Real.pi*Complex.I).im
      rw [h0]; simp [logDisc]; ring
  rw [disc_exp, disc_exp, hl, Complex.exp_sub, Complex.exp_two_pi_mul_I, div_one]


/-! ## Sections of finite order -/

section Geometry

open Bundle
open ImplicitAtlas.Impl.Full.GW.AtlasRegularity.GeometricFamily.Plumbing.Preglue.Basic
  (local_inverse one_axis inc cmp cmp_inc inc_cmp inc_zero inc_mem box_zero contDiff_cmp
    contDiff_inc triv_fibre)

lemma tangent_pair {m : WithTop ℕ∞} {P F : Type} [NormedAddCommGroup P] [NormedSpace ℝ P]
    [NormedAddCommGroup F] [NormedSpace ℝ F] {α β : P → F} {O : Set P}
    (hα : ContDiffOn ℝ m α O) (hβ : ContDiffOn ℝ m β O) :
    ContMDiffOn 𝓘(ℝ,P) 𝓘(ℝ,F).tangent m
      (fun n => (⟨α n, β n⟩ : TangentBundle 𝓘(ℝ,F) F)) O := by
  intro n₀ hn₀
  rw [contMDiffWithinAt_totalSpace]
  refine ⟨hα.contMDiffOn n₀ hn₀, ?_⟩
  refine (hβ.contMDiffOn n₀ hn₀).congr (fun n _ => ?_) ?_
  · change tangentCoordChange 𝓘(ℝ, F) (α n) (α n₀) (α n) (β n) = β n
    simp [tangentCoordChange, extChartAt_model_space_eq_id]
  · change tangentCoordChange 𝓘(ℝ, F) (α n₀) (α n₀) (α n₀) (β n₀) = β n₀
    simp [tangentCoordChange, extChartAt_model_space_eq_id]

lemma section_of_map {m : ℕ} {P F Y : Type} [NormedAddCommGroup P] [NormedSpace ℝ P]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [TopologicalSpace Y] [ChartedSpace ℂ Y]
    [IsManifold 𝓘(ℝ,ℂ) ∞ Y] {M : F → Y} {U : Set F} (hU : IsOpen U)
    (hM : ContMDiffOn 𝓘(ℝ,F) 𝓘(ℝ,ℂ) ((m+1 : ℕ) : WithTop ℕ∞) M U)
    {α β : P → F} {O : Set P} (hα : ContDiffOn ℝ (m : WithTop ℕ∞) α O)
    (hβ : ContDiffOn ℝ (m : WithTop ℕ∞) β O) (hm : MapsTo α O U) :
    ContMDiffOn 𝓘(ℝ,P) 𝓘(ℝ,ℂ).tangent (m : WithTop ℕ∞)
      (fun n => (⟨M (α n), mfderiv 𝓘(ℝ,F) 𝓘(ℝ,ℂ) M (α n) (β n)⟩ :
        TangentBundle 𝓘(ℝ,ℂ) Y)) O := by
  have htm := hM.contMDiffOn_tangentMapWithin (m := (m : WithTop ℕ∞))
    (by exact_mod_cast le_rfl) hU.uniqueMDiffOn
  have h := htm.comp (tangent_pair hα hβ) (fun n hn => hm hn)
  refine h.congr fun n hn => ?_
  simp only [Function.comp_apply, tangentMapWithin]
  rw [mfderivWithin_of_isOpen hU (hm hn)]

lemma fibre_smooth {m : WithTop ℕ∞} {P V X : Type} [NormedAddCommGroup P] [NormedSpace ℝ P]
    [NormedAddCommGroup V] [NormedSpace ℝ V] [TopologicalSpace X] [ChartedSpace V X]
    [IsManifold 𝓘(ℝ,V) ∞ X] (x : X) {f : P → V} {O : Set P}
    (h : ContMDiffOn 𝓘(ℝ,P) 𝓘(ℝ,V).tangent m
      (fun y => (⟨x, f y⟩ : TangentBundle 𝓘(ℝ,V) X)) O) :
    ContDiffOn ℝ m f O := by
  apply ContMDiffOn.contDiffOn
  intro y hy
  have h' := h y hy
  rw [contMDiffWithinAt_totalSpace] at h'
  simpa only [triv_fibre] using h'.2

/-- Reading a section of finite order in a smooth moving frame. -/
lemma frame_read {m : WithTop ℕ∞} (hm : m ≤ ∞) {EX X : Type} [NormedAddCommGroup EX]
    [NormedSpace ℝ EX] [TopologicalSpace X] [ChartedSpace EX X] [IsManifold 𝓘(ℝ, EX) ∞ X]
    {R : Type} [NormedAddCommGroup R] [NormedSpace ℝ R] [FiniteDimensional ℝ R]
    {u₀ : PlaneCoord → X} {A : PlaneCoord → EX ≃ₗ[ℝ] R} {D : Set PlaneCoord} (hD : IsOpen D)
    (hsec : ContMDiffOn 𝓘(ℝ, PlaneCoord × R) 𝓘(ℝ, EX).tangent ∞
      (fun t => (⟨u₀ t.1, (A t.1).symm t.2⟩ : TangentBundle 𝓘(ℝ, EX) X)) (D ×ˢ univ))
    {σ : PlaneCoord → EX}
    (hσ : ContMDiffOn 𝓘(ℝ, PlaneCoord) 𝓘(ℝ, EX).tangent m
      (fun n => (⟨u₀ n, σ n⟩ : TangentBundle 𝓘(ℝ, EX) X)) D) :
    ContDiffOn ℝ m (fun n => A n (σ n)) D := by
  intro n₀ hn₀
  apply ContDiffAt.contDiffWithinAt
  let x₀ := u₀ n₀
  let e := trivializationAt EX (TangentSpace 𝓘(ℝ, EX) : X → Type _) x₀
  have hinc : ∀ t : R, ContMDiff 𝓘(ℝ, PlaneCoord) 𝓘(ℝ, PlaneCoord × R) ∞
      (fun z : PlaneCoord => (z, t)) :=
    fun t => (contDiff_id.prod contDiff_const).contMDiff
  have hsect : ∀ t : R, ContMDiffOn 𝓘(ℝ, PlaneCoord) 𝓘(ℝ, EX).tangent ∞
      (fun z => (⟨u₀ z, (A z).symm t⟩ : TangentBundle 𝓘(ℝ, EX) X)) D :=
    fun t => hsec.comp (hinc t).contMDiffOn fun z hz => ⟨hz, mem_univ _⟩
  have hu : ContMDiffOn 𝓘(ℝ, PlaneCoord) 𝓘(ℝ, EX) ∞ u₀ D :=
    (Bundle.contMDiff_proj (TangentSpace 𝓘(ℝ, EX) : X → Type _)).comp_contMDiffOn (hsect 0)
  let V := D ∩ u₀ ⁻¹' e.baseSet
  have hV : IsOpen V := hu.continuousOn.isOpen_inter_preimage hD e.open_baseSet
  have hz₀V : n₀ ∈ V := ⟨hn₀, mem_baseSet_trivializationAt EX
    (TangentSpace 𝓘(ℝ, EX) : X → Type _) x₀⟩
  have hsnd : ContMDiffOn 𝓘(ℝ, EX).tangent 𝓘(ℝ, EX) ∞
      (fun p : TangentBundle 𝓘(ℝ, EX) X => (e p).2) e.source :=
    (contMDiffOn_snd (s := univ)).comp (e.contMDiffOn (IB := 𝓘(ℝ, EX)) (n := ∞))
      fun _ _ => mem_univ _
  let B : PlaneCoord → R →L[ℝ] EX := fun z =>
    LinearMap.toContinuousLinearMap
      ((show EX →ₗ[ℝ] EX from e.linearMapAt ℝ (u₀ z)).comp (A z).symm.toLinearMap)
  have hB : ∀ z ∈ V, ∀ t, B z t = (e ⟨u₀ z, (A z).symm t⟩).2 := by
    intro z hz t
    exact congrFun (e.coe_linearMapAt_of_mem (R := ℝ) hz.2) ((A z).symm t)
  have hBcd : ContDiffOn ℝ ∞ B V := by
    refine contDiffOn_clm_apply.2 fun t => ?_
    have h1 : ContMDiffOn 𝓘(ℝ, PlaneCoord) 𝓘(ℝ, EX) ∞
        (fun z => (e ⟨u₀ z, (A z).symm t⟩).2) V :=
      hsnd.comp ((hsect t).mono inter_subset_left) fun z hz => e.mem_source.2 hz.2
    exact h1.contDiffOn.congr fun z hz => hB z hz t
  have hE : ∀ z ∈ V, ∃ E : R ≃L[ℝ] EX, B z = (E : R →L[ℝ] EX) ∧
      ∀ v : EX, E (A z v) = (e ⟨u₀ z, v⟩).2 := by
    intro z hz
    let E₁ : R ≃L[ℝ] EX := (A z).symm.toContinuousLinearEquiv
    let E₂ : EX ≃L[ℝ] EX := e.continuousLinearEquivAt ℝ (u₀ z) hz.2
    refine ⟨E₁.trans E₂, ?_, fun v => ?_⟩
    · ext t
      rw [hB z hz t]
      rfl
    · show E₂ ((A z).symm (A z v)) = _
      rw [(A z).symm_apply_apply]
      rfl
  have hread : ContDiffOn ℝ m (fun n => (e ⟨u₀ n, σ n⟩).2) V := by
    have h1 : ContMDiffOn 𝓘(ℝ, PlaneCoord) 𝓘(ℝ, EX) m (fun n => (e ⟨u₀ n, σ n⟩).2) V :=
      (hsnd.of_le hm).comp (hσ.mono inter_subset_left) fun n hn => e.mem_source.2 hn.2
    exact h1.contDiffOn
  have hinv : ContDiffAt ℝ ∞ (fun n => ContinuousLinearMap.inverse (B n)) n₀ := by
    obtain ⟨E, hBE, -⟩ := hE _ hz₀V
    have h2 : ContDiffAt ℝ ∞ (ContinuousLinearMap.inverse : (R →L[ℝ] EX) → _) (B n₀) := by
      rw [hBE]
      exact contDiffAt_map_inverse E
    exact h2.comp n₀ (hBcd.contDiffAt (hV.mem_nhds hz₀V))
  refine ((hinv.of_le hm).clm_apply
    (hread.contDiffAt (hV.mem_nhds hz₀V))).congr_of_eventuallyEq ?_
  filter_upwards [hV.mem_nhds hz₀V] with n hn
  obtain ⟨E, hBE, hEA⟩ := hE n hn
  rw [hBE, ContinuousLinearMap.inverse_equiv, ← hEA (σ n)]
  exact (E.symm_apply_apply _).symm

lemma tube_diag {I : Context} (g : G I) (hg : g.Good) (x : I.X) : (x, x) ∈ g.tube.target := by
  letI := I.J.ac.manifold
  have h6 := hg.2.2.2.1.2.2.2.2.2.1 x
  have h7 := (hg.2.2.2.1.2.2.2.2.2.2.1 _ h6.1).1
  change (x, g.tube.exp x 0) ∈ g.tube.target at h7
  rwa [h6.2.1] at h7

open Classical in
theorem target_sq_of_smooth {I : Context} (g : G I) (hg : g.Good) (p : g.D.P) (hp : p ∈ g.D.Ω)
    (η : g.D.Riem p → ℂ →L[ℝ] I.V)
    (hanti : ∀ z (v : ℂ), η z (Complex.I * v) =
      -I.J.ac.endo (g.u p ((g.D.norm p).ν z)) (η z v))
    (hsm : letI := I.J.ac.manifold
      ContMDiff 𝓘(ℝ,ℂ).tangent 𝓘(ℝ,I.V).tangent (g.D.k : WithTop ℕ∞)
        (fun t : TangentBundle 𝓘(ℝ,ℂ) (g.D.Riem p) =>
          (⟨g.u p ((g.D.norm p).ν t.1), η t.1 t.2⟩ : I.TX))) :
    ∃ r, g.TargetSq p
      (fun z => if ((g.D.norm p).ν z).val ∈ g.D.reg then ⇑(η z) else 0) r := by
  letI : TopologicalSpace I.Mod := I.τ I.B
  letI := I.J.ac.manifold
  letI := I.J.ac.finite
  set h : g.Form p := fun z => if ((g.D.norm p).ν z).val ∈ g.D.reg then ⇑(η z) else 0 with hh
  have hhreg : ∀ z, ((g.D.norm p).ν z).val ∈ g.D.reg → h z = ⇑(η z) := fun z hz => if_pos hz
  have hc := hg.2.1
  have hn := hg.2.2.1
  have hP := hg.2.2.2.2.1
  obtain ⟨-,-,-,-,-,-,-,-,hk6,-,hδ1,-⟩ := hg.1
  have hk1 : 1 ≤ g.D.k := le_trans (by norm_num) hk6
  have htO : IsOpen g.tube.target := hg.2.2.2.1.2.1
  have hUs : ContMDiff 𝓘(ℝ,ℂ) 𝓘(ℝ,I.V) ∞ (fun z => g.u p ((g.D.norm p).ν z)) :=
    (hP.2.2 p hp).1
  have hcore : ∀ i, ∃ a, CompactSq (g.D.k-1) (g.coreForm p h i) a := by
    intro i
    refine corePiece hk1 (fun l => ?_)
    have hM : ContMDiffOn 𝓘(ℝ,PlaneCoord) 𝓘(ℝ,ℂ) ((g.D.k+1 : ℕ) : WithTop ℕ∞)
        (g.c.patch p i) (disk 2) :=
      (((hc.2 p hp).2.2.2.1 i).1).of_le (by exact_mod_cast le_top)
    have hsec := section_of_map (m := g.D.k) (P := PlaneCoord) Metric.isOpen_ball hM
      (α := fun z => z) (β := fun _ => planeDir l.1) contDiffOn_id contDiffOn_const
      (mapsTo_id _)
    have hσ : ContMDiffOn 𝓘(ℝ,PlaneCoord) 𝓘(ℝ,I.V).tangent (g.D.k : WithTop ℕ∞)
        (fun z => (⟨g.u 0 (g.c.pos 0 i z), η (g.c.patch p i z)
          (g.deriv p (g.c.patch p i) z (planeDir l.1))⟩ : I.TX)) (disk 2) := by
      refine (hsm.comp_contMDiffOn hsec).congr fun z hz => ?_
      rw [← (hP.2.2 p hp).2.1 i z hz]
      rfl
    have hr := frame_read (m := (g.D.k : WithTop ℕ∞)) (by exact_mod_cast le_top)
      (u₀ := fun z => g.u 0 (g.c.pos 0 i z)) (A := g.frame i) Metric.isOpen_ball
      (hP.2.1 i) hσ
    refine (contDiffOn_pi.1 hr l.2).congr fun z hz => ?_
    have hreg := (((hc.2 p hp).2.2.2.1 i).2 z hz).1
    change g.frame i z (h (g.c.patch p i z)
      (g.deriv p (g.c.patch p i) z (planeDir l.1))) l.2 = _
    rw [hhreg _ hreg]
  have hneck : ∀ j, ∃ b, CylSq false (g.D.k-1) g.D.δ (p.1 j) (g.neckForm p h j) 0 b := by
    intro j
    have hN := (hn.2 p hp).2.2 j
    have hcyl : ∀ b, ContMDiffOn 𝓘(ℝ,PlaneCoord) 𝓘(ℝ,ℂ) ∞ (g.c.cyl p j b) (wide (p.1 j)) ∧
        ∀ y ∈ wide (p.1 j), g.c.endPt p j b y = g.c.pair p j (box (p.1 j) b y) ∧
          (g.c.endPt p j b y).val ∈ g.D.reg := fun b =>
      ⟨(hN.2.2.2 b).1, fun y hy => ⟨((hN.2.2.2 b).2 y hy).1, ((hN.2.2.2 b).2 y hy).2.1⟩⟩
    have hwO : IsOpen (wide (p.1 j)) := by
      have h1 : IsOpen {y : PlaneCoord | -1/4 < y 1} :=
        isOpen_lt continuous_const continuous_coord1
      by_cases ha : p.1 j = 0
      · have : wide (p.1 j) = {y | -1/4 < y 1} := by ext y; simp [wide, ha]
        rw [this]; exact h1
      · have : wide (p.1 j) = {y | -1/4 < y 1} ∩ {y | y 1 < 6 * length (p.1 j) + 1/4} := by
          ext y; simp [wide, ha]
        rw [this]; exact h1.inter (isOpen_lt continuous_coord1 continuous_const)
    have hvw : ∀ y : PlaneCoord, valid (p.1 j) (y 1) → y ∈ wide (p.1 j) := by
      intro y hy
      refine ⟨by have := hy.1; linarith, hy.2.imp id (fun h => by linarith)⟩
    have hper : ∀ b, ∀ y ∈ wide (p.1 j),
        g.c.cyl p j b (y + planeDir 0) = g.c.cyl p j b y := by
      intro b y hy
      have hy' : y + planeDir 0 ∈ wide (p.1 j) := by
        have h1 : (y + planeDir 0) 1 = y 1 := by simp [planeDir]
        simpa only [wide, mem_setOf_eq, h1] using hy
      have e1 := ((hcyl b).2 y hy).1
      have e2 := ((hcyl b).2 (y + planeDir 0) hy').1
      have hbox : box (p.1 j) b (y + planeDir 0) = box (p.1 j) b y := by
        simp only [box, disc_shift]
      refine (g.D.norm p).unique_lift _ _ ((hcyl b).2 (y + planeDir 0) hy').2 ?_
      exact e2.trans ((congrArg (g.c.pair p j) hbox).trans e1.symm)
    have hdper : ∀ b, ∀ y ∈ wide (p.1 j), ∀ v,
        g.deriv p (g.c.cyl p j b) (y + planeDir 0) v = g.deriv p (g.c.cyl p j b) y v := by
      intro b y hy v
      have hy' : y + planeDir 0 ∈ wide (p.1 j) := by
        have h1 : (y + planeDir 0) 1 = y 1 := by simp [planeDir]
        simpa only [wide, mem_setOf_eq, h1] using hy
      have heq : (g.c.cyl p j b ∘ fun z => z + planeDir 0) =ᶠ[𝓝 y] g.c.cyl p j b := by
        filter_upwards [hwO.mem_nhds hy] with z hz using hper b z hz
      have htd : DifferentiableAt ℝ (fun z : PlaneCoord => z + planeDir 0) y :=
        differentiableAt_id.add (differentiableAt_const _)
      have hcd : MDifferentiableAt 𝓘(ℝ,PlaneCoord) 𝓘(ℝ,ℂ) (g.c.cyl p j b) (y + planeDir 0) :=
        ((hcyl b).1.contMDiffAt (hwO.mem_nhds hy')).mdifferentiableAt (by exact_mod_cast le_top)
      have e1 := DFunLike.congr_fun
        (heq.mfderiv_eq (I := 𝓘(ℝ,PlaneCoord)) (I' := 𝓘(ℝ,ℂ))) v
      have e2 := DFunLike.congr_fun (mfderiv_comp y hcd htd.mdifferentiableAt) v
      have e3 : mfderiv 𝓘(ℝ,PlaneCoord) 𝓘(ℝ,PlaneCoord) (fun z => z + planeDir 0) y v = v := by
        rw [mfderiv_eq_fderiv, fderiv_add_const, fderiv_id']
        rfl
      refine Eq.trans ?_ (e2.symm.trans e1)
      change mfderiv 𝓘(ℝ,PlaneCoord) 𝓘(ℝ,ℂ) (g.c.cyl p j b) (y + planeDir 0) v
        = mfderiv 𝓘(ℝ,PlaneCoord) 𝓘(ℝ,ℂ) (g.c.cyl p j b) (y + planeDir 0)
          (mfderiv 𝓘(ℝ,PlaneCoord) 𝓘(ℝ,PlaneCoord) (fun z => z + planeDir 0) y v)
      rw [e3]
    have hfper : ∀ b, ∀ y ∈ wide (p.1 j),
        g.neckForm p h j b (y + planeDir 0) = g.neckForm p h j b y := by
      intro b y hy
      funext l
      simp only [G.neckForm, G.anchored, Cover.endPt, hper b y hy, hdper b y hy]
    have hIP : ∀ b (r : CylinderRegion), r.strip ⊆ wide (p.1 j) →
        IsPeriodicIn r (g.neckForm p h j b) := fun b r hr =>
      (ae_restrict_iff' (CylinderRegion.isOpen_strip r).measurableSet).2
        (ae_of_all _ fun y hy => hfper b y (hr hy))
    set W : Bool → Set PlaneCoord := fun b =>
      wide (p.1 j) ∩ (fun y => (g.u p (g.c.endPt p j b y), g.node j)) ⁻¹' g.tube.target with hW
    have hWO : ∀ b, IsOpen (W b) := fun b =>
      ((hUs.comp_contMDiffOn (hcyl b).1).continuousOn.prod continuousOn_const
        ).isOpen_inter_preimage hwO htO
    have hvalidW : ∀ b, ∀ y : PlaneCoord, valid (p.1 j) (y 1) → y ∈ W b := by
      intro b y hy
      refine ⟨hvw y hy, ?_⟩
      obtain ⟨hx, hsrc, -⟩ := ((hP.2.2 p hp).2.2.2 j).2 b y hy
      have h7 := (hg.2.2.2.1.2.2.2.2.2.2.1 _ hsrc).1
      change (g.node j, g.tube.exp (g.node j) (g.flat p j b (y 1, y 0))) ∈ g.tube.target at h7
      rw [← hx] at h7
      exact (hg.2.2.2.1.2.2.2.2.2.2.2 _ _ h7).1
    have hfield : ∀ b (l : Fin 2 × G.UnitFrame (I := I)),
        ContDiffOn ℝ (g.D.k : WithTop ℕ∞) (fun y => g.neckForm p h j b y l) (W b) := by
      intro b l
      have hM : ContMDiffOn 𝓘(ℝ,PlaneCoord) 𝓘(ℝ,ℂ) ((g.D.k+1 : ℕ) : WithTop ℕ∞)
          (g.c.cyl p j b) (wide (p.1 j)) := (hcyl b).1.of_le (by exact_mod_cast le_top)
      have hsec := section_of_map (m := g.D.k) (P := PlaneCoord) hwO hM
        (α := fun z => z) (β := fun _ => planeDir l.1) contDiffOn_id contDiffOn_const
        (mapsTo_id _)
      have hσ := (hsm.comp_contMDiffOn hsec).mono (show W b ⊆ wide (p.1 j) from inter_subset_left)
      have hpt := ((hg.2.2.2.1.2.2.2.2.1).of_le
        (show (g.D.k : WithTop ℕ∞) ≤ ∞ by exact_mod_cast le_top)).comp
        (hσ.prod_mk (contMDiffOn_const (c := g.node j))) (fun y hy => hy.2)
      have hfib := fibre_smooth (g.node j) hpt
      have hL := (LinearMap.toContinuousLinearMap (g.nodeFrame j).toLinearMap).contDiff.comp_contDiffOn
        hfib
      refine (contDiffOn_pi.1 hL l.2).congr fun y hy => ?_
      have hreg := ((hcyl b).2 y hy.1).2
      change g.nodeFrame j (g.tube.pt (g.u p (g.c.endPt p j b y)) (g.node j)
        (h (g.c.cyl p j b y) (g.deriv p (g.c.cyl p j b) y (planeDir l.1)))) l.2 = _
      rw [hhreg _ hreg]
      rfl
    have hcont : ∀ b, ContinuousOn (g.neckForm p h j b) {y | valid (p.1 j) (y 1)} := fun b =>
      continuousOn_pi.2 fun l => (hfield b l).continuousOn.mono fun y hy => hvalidW b y hy
    by_cases ha : p.1 j = 0
    swap
    · have hsub : {y : PlaneCoord | 0 ≤ y 1 ∧ y 1 ≤ 6*length (p.1 j)} ⊆ W true :=
        fun y hy => hvalidW true y ⟨hy.1, Or.inr hy.2⟩
      obtain ⟨s, hs⟩ := neckPiece g.D.δ hk1 (hWO true) hsub (fun l => hfield true l)
      refine ⟨s, ?_⟩
      unfold CylSq
      dsimp only
      rw [if_neg ha]
      refine ⟨0, hcont true, hIP true _ ?_, by simp, hs⟩
      intro y (hy : y ∈ (CylinderRegion.finite 0 (6*length (p.1 j))).strip)
      exact hvw y ⟨le_of_lt hy.1, Or.inr (le_of_lt hy.2)⟩
    have hend : ∀ b, ∃ s, HasPieceNormSq (CylinderRegion.positive 0) 0 (g.D.k-1) g.D.δ 0
        (g.neckForm p h j b) s := by
      intro b
      haveI : T2Space g.D.S.P.T := g.D.S.P.geom.total_hausdorff
      have hQ : IsOpen (g.c.pair p j '' ann 0 2) := by
        have := hN.2.1
        change IsOpen (g.c.pair p j '' ann (p.1 j) 2) at this
        rwa [ha] at this
      have hgP : ∀ w ∈ ann 0 2, g.c.xy j (g.c.pair p j w).val = w := by
        intro w hw
        exact hN.2.2.1 w (by rw [ha]; exact hw)
      have hgc : ContinuousOn (fun q : g.D.C p => g.c.xy j q.val) (g.c.pair p j '' ann 0 2) :=
        (hn.1 j).1.continuousOn.comp continuous_subtype_val.continuousOn
          (by rintro q ⟨w, hw, rfl⟩; exact ⟨p, hp, w, by rw [ha]; exact hw, rfl⟩)
      have hPc : ContinuousOn (fun w => g.c.pair p j w) (ann 0 2) := by
        have h2 : ContinuousOn (fun w => (g.c.pair p j w).val) (ann 0 2) :=
          (hn.1 j).2.continuousOn.comp (continuous_const.prod_mk continuous_id).continuousOn
            (fun w hw => ⟨hp, show w ∈ ann (p.1 j) 2 by rw [ha]; exact hw⟩)
        exact continuousOn_iff_continuous_restrict.mpr
          (continuous_induced_rng.mpr (continuousOn_iff_continuous_restrict.mp h2))
      have hfin : ((g.D.norm p).ν ⁻¹' {g.c.pair p j 0}).Finite := by
        have hns : (g.c.pair p j 0).val ∉ g.D.reg :=
          ((hn.2 p hp).1 (g.c.pair p j 0)).2 ⟨j, ha, rfl⟩
        obtain ⟨z1, z2, -, hz12⟩ := (g.D.norm p).two_lifts _ hns
        exact (Set.toFinite {z1, z2}).subset (fun q hq => (hz12 q).1 hq)
      have h20 : ‖(0:ℂ)‖ < 2 := by simp
      obtain ⟨ζ, hζ, haxis⟩ := one_axis (g.D.norm p).ν (g.D.norm p).continuous
        (g.D.norm p).onto (fun w => g.c.pair p j w) (fun q => g.c.xy j q.val) hQ hgc hgP hPc
        hfin b 0 h20
      set O : Set (g.D.Riem p) := (g.D.norm p).ν ⁻¹' (g.c.pair p j '' ann 0 2) with hOdef
      have hO : IsOpen O := hQ.preimage (g.D.norm p).continuous
      have hm : inc b 0 ∈ ann 0 2 := inc_mem h20
      have hζO : ζ ∈ O := ⟨_, hm, hζ.symm⟩
      have hgzs : ContMDiffOn 𝓘(ℝ,ℂ) 𝓘(ℝ,ℂ × ℂ) ∞
          (fun z => g.c.xy j ((g.D.norm p).ν z).val) O :=
        (hn.1 j).1.comp (g.D.norm p).smooth.contMDiffOn (by
          rintro z ⟨w, hw, e⟩
          exact ⟨p, hp, w, by rw [ha]; exact hw, congrArg Subtype.val e⟩)
      set f : g.D.Riem p → ℂ := fun z => cmp b (g.c.xy j ((g.D.norm p).ν z).val) with hfdef
      have hfs : ContMDiffOn 𝓘(ℝ,ℂ) 𝓘(ℝ,ℂ) ∞ f O :=
        (contDiff_cmp b).contMDiff.comp_contMDiffOn hgzs
      have hfζ : f ζ = 0 := by
        change cmp b (g.c.xy j ((g.D.norm p).ν ζ).val) = 0
        rw [hζ, hgP _ hm, cmp_inc]
      have hPb : ContMDiffOn 𝓘(ℝ,ℂ) 𝓘(ℝ,TotalModel I.g (I.n+g.D.S.stab.ℓ)) ∞
          (fun s => (g.c.pair p j (inc b s)).val) (Metric.ball 0 2) := by
        have h1 : ContMDiff 𝓘(ℝ,ℂ) 𝓘(ℝ,g.D.P × (ℂ × ℂ)) ∞
            (fun s : ℂ => (p, inc b s)) := (contDiff_const.prod (contDiff_inc b)).contMDiff
        exact (hn.1 j).2.comp h1.contMDiffOn (fun s hs => ⟨hp,
          show inc b s ∈ ann (p.1 j) 2 by rw [ha]; exact inc_mem (mem_ball_zero_iff.mp hs)⟩)
      have heq : (fun z => ((g.D.norm p).ν z).val) =ᶠ[𝓝 ζ]
          (fun s => (g.c.pair p j (inc b s)).val) ∘ f := by
        filter_upwards [hO.mem_nhds hζO, haxis] with z hzO hz0
        obtain ⟨w, hw, e⟩ := hzO
        have hgw : g.c.xy j ((g.D.norm p).ν z).val = w := by rw [← e]; exact hgP w hw
        have hzero : cmp (!b) w = 0 := by rw [← hgw]; exact hz0
        change ((g.D.norm p).ν z).val
          = (g.c.pair p j (inc b (cmp b (g.c.xy j ((g.D.norm p).ν z).val)))).val
        rw [hgw, inc_cmp hzero, e]
      have hfd : MDifferentiableAt 𝓘(ℝ,ℂ) 𝓘(ℝ,ℂ) f ζ :=
        (hfs.contMDiffAt (hO.mem_nhds hζO)).mdifferentiableAt (by exact_mod_cast le_top)
      have hPd : MDifferentiableAt 𝓘(ℝ,ℂ) 𝓘(ℝ,TotalModel I.g (I.n+g.D.S.stab.ℓ))
          (fun s => (g.c.pair p j (inc b s)).val) (f ζ) := by
        have hmem : f ζ ∈ Metric.ball (0:ℂ) 2 := by rw [hfζ]; simp
        exact (hPb.contMDiffAt (Metric.isOpen_ball.mem_nhds hmem)).mdifferentiableAt
          (by exact_mod_cast le_top)
      have hinj : Function.Injective (mfderiv 𝓘(ℝ,ℂ) 𝓘(ℝ,ℂ) f ζ) := by
        intro v w e
        apply (g.D.norm p).immersion ζ
        have e1 := heq.mfderiv_eq (I := 𝓘(ℝ,ℂ))
          (I' := 𝓘(ℝ,TotalModel I.g (I.n+g.D.S.stab.ℓ)))
        have e2 := mfderiv_comp ζ hPd hfd
        rw [e2] at e1
        have ev := DFunLike.congr_fun e1 v
        have ew := DFunLike.congr_fun e1 w
        exact ev.trans ((congrArg _ e).trans ew.symm)
      have hbij : Function.Bijective (mfderiv 𝓘(ℝ,ℂ) 𝓘(ℝ,ℂ) f ζ) := by
        refine ⟨hinj, ?_⟩
        have key : ∀ F' : ℂ →L[ℝ] ℂ, Function.Injective F' → Function.Surjective F' :=
          fun F' h => LinearMap.surjective_of_injective (f := F'.toLinearMap) h
        exact key (mfderiv 𝓘(ℝ,ℂ) 𝓘(ℝ,ℂ) f ζ) hinj
      obtain ⟨κ, hκ, hκx, hfκ, -⟩ := local_inverse (E := ℂ) (F := ℂ) hO hζO hfs hbij
      rw [hfζ] at hκ hκx hfκ
      have hκc : Tendsto κ (𝓝 0) (𝓝 ζ) := by
        have := hκ.continuousAt.tendsto
        rwa [hκx] at this
      have h1 : ∀ᶠ s in 𝓝 (0:ℂ), κ s ∈ O := hκc.eventually (hO.mem_nhds hζO)
      have h2 : ∀ᶠ s in 𝓝 (0:ℂ), cmp (!b) (g.c.xy j ((g.D.norm p).ν (κ s)).val) = 0 :=
        hκc.eventually haxis
      obtain ⟨u, hu, hκu⟩ := (contMDiffAt_iff_contMDiffOn_nhds
        (n := ((g.D.k+1 : ℕ) : WithTop ℕ∞))
        (by exact_mod_cast ENat.coe_ne_top (g.D.k+1))).1
        (hκ.of_le (show ((g.D.k+1 : ℕ) : WithTop ℕ∞) ≤ ∞ by exact_mod_cast le_top))
      have h4 : ∀ᶠ s in 𝓝 (0:ℂ), (g.u p ((g.D.norm p).ν (κ s)), g.node j) ∈ g.tube.target := by
        have hca : ContinuousAt (fun s => (g.u p ((g.D.norm p).ν (κ s)), g.node j)) 0 :=
          (ContinuousAt.comp (g := fun z => g.u p ((g.D.norm p).ν z))
            hUs.continuous.continuousAt hκ.continuousAt).prod continuousAt_const
        have hmem : (g.u p ((g.D.norm p).ν (κ 0)), g.node j) ∈ g.tube.target := by
          have hnode : g.u p (g.c.pair p j 0) = g.node j := ((hP.2.2 p hp).2.2.2 j).1 ha
          rw [hκx, hζ, inc_zero]
          change (g.u p (g.c.pair p j 0), g.node j) ∈ g.tube.target
          rw [hnode]
          exact tube_diag g hg _
        exact hca.eventually_mem (htO.mem_nhds hmem)
      obtain ⟨r, hr, hall⟩ := Metric.eventually_nhds_iff_ball.1
        (h1.and (h2.and (hfκ.and (h4.and (show ∀ᶠ s in 𝓝 (0:ℂ), s ∈ u from hu)))))
      have hκr : ContMDiffOn 𝓘(ℝ,ℂ) 𝓘(ℝ,ℂ) ((g.D.k+1 : ℕ) : WithTop ℕ∞) κ (Metric.ball 0 r) :=
        hκu.mono (fun s hs => (hall s hs).2.2.2.2)
      set F : Fin 2 × G.UnitFrame (I := I) → ℂ → ℝ := fun l s =>
        g.nodeFrame j (g.tube.pt (g.u p ((g.D.norm p).ν (κ s))) (g.node j)
          (η (κ s) (mfderiv 𝓘(ℝ,ℂ) 𝓘(ℝ,ℂ) κ s (vf l.1 s)))) l.2 with hFdef
      have hF : ∀ l, ContDiffOn ℝ (g.D.k : WithTop ℕ∞) (F l) (Metric.ball 0 r) := by
        intro l
        have hsec := section_of_map (m := g.D.k) (P := ℂ) Metric.isOpen_ball hκr
          (α := fun z => z) (β := fun s => vf l.1 s) contDiffOn_id
          (show ContDiffOn ℝ (g.D.k : WithTop ℕ∞) (fun s => vf l.1 s) (Metric.ball 0 r) from
            (contDiff_const.mul contDiff_id).contDiffOn) (mapsTo_id _)
        have hσ := hsm.comp_contMDiffOn hsec
        have hpt := ((hg.2.2.2.1.2.2.2.2.1).of_le
          (show (g.D.k : WithTop ℕ∞) ≤ ∞ by exact_mod_cast le_top)).comp
          (hσ.prod_mk (contMDiffOn_const (c := g.node j))) (fun s hs => (hall s hs).2.2.2.1)
        have hfib := fibre_smooth (g.node j) hpt
        have hL := (LinearMap.toContinuousLinearMap
          (g.nodeFrame j).toLinearMap).contDiff.comp_contDiffOn hfib
        exact contDiffOn_pi.1 hL l.2
      have hF0 : ∀ l, F l 0 = 0 := by
        intro l
        simp only [hFdef, vf_zero]
        have e0 : mfderiv 𝓘(ℝ,ℂ) 𝓘(ℝ,ℂ) κ 0 (0 : ℂ) = (0 : ℂ) :=
          (mfderiv 𝓘(ℝ,ℂ) 𝓘(ℝ,ℂ) κ 0).map_zero
        rw [e0, map_zero, map_zero, map_zero]
        rfl
      have hrep : ∀ y : PlaneCoord, max 0 (-Real.log r) < y 1 →
          disc y ∈ Metric.ball (0:ℂ) r ∧ y ∈ wide (p.1 j) ∧
          g.c.endPt p j b y = (g.D.norm p).ν (κ (disc y)) ∧ g.c.cyl p j b y = κ (disc y) := by
        intro y hy
        have hy0 : 0 < y 1 := lt_of_le_of_lt (le_max_left _ _) hy
        have hdr : disc y ∈ Metric.ball (0:ℂ) r := by
          rw [mem_ball_zero_iff, disc_norm]
          have : Real.exp (-(y 1)) < Real.exp (Real.log r) :=
            Real.exp_lt_exp.2 (by have := lt_of_le_of_lt (le_max_right _ _) hy; linarith)
          rwa [Real.exp_log hr] at this
        have hyw : y ∈ wide (p.1 j) := ⟨by linarith, Or.inl ha⟩
        obtain ⟨hO', hax, hfκ', -, -⟩ := hall _ hdr
        obtain ⟨w, hw, e⟩ := hO'
        have hgw : g.c.xy j ((g.D.norm p).ν (κ (disc y))).val = w := by rw [← e]; exact hgP w hw
        have hzero : cmp (!b) w = 0 := by rw [← hgw]; exact hax
        have hcw : cmp b w = disc y := by rw [← hgw]; exact hfκ'
        have hinc : inc b (disc y) = w := by rw [← hcw]; exact inc_cmp hzero
        have hνκ : (g.D.norm p).ν (κ (disc y)) = g.c.pair p j (inc b (disc y)) := by
          rw [hinc]; exact e.symm
        have hep : g.c.endPt p j b y = (g.D.norm p).ν (κ (disc y)) := by
          rw [((hcyl b).2 y hyw).1, hνκ, ha, box_zero]
        exact ⟨hdr, hyw, hep, (g.D.norm p).unique_lift _ _ ((hcyl b).2 y hyw).2 hep⟩
      have hfF : ∀ y : PlaneCoord, max 0 (-Real.log r) < y 1 → ∀ l,
          g.neckForm p h j b y l = F l (disc y) := by
        intro y hy l
        obtain ⟨hdr, hyw, hep, hck⟩ := hrep y hy
        have hderiv : g.deriv p (g.c.cyl p j b) y (planeDir l.1)
            = mfderiv 𝓘(ℝ,ℂ) 𝓘(ℝ,ℂ) κ (disc y) (vf l.1 (disc y)) := by
          have hopen : IsOpen {z : PlaneCoord | max 0 (-Real.log r) < z 1} :=
            isOpen_lt continuous_const continuous_coord1
          have heqc : g.c.cyl p j b =ᶠ[𝓝 y] κ ∘ disc := by
            filter_upwards [hopen.mem_nhds hy] with z hz using (hrep z hz).2.2.2
          have hκd : MDifferentiableAt 𝓘(ℝ,ℂ) 𝓘(ℝ,ℂ) κ (disc y) :=
            (hκr.contMDiffAt (Metric.isOpen_ball.mem_nhds hdr)).mdifferentiableAt
              (by exact_mod_cast Nat.succ_le_succ (Nat.zero_le _))
          have hdd : MDifferentiableAt 𝓘(ℝ,PlaneCoord) 𝓘(ℝ,ℂ) disc y :=
            ((disc_smooth.differentiable (by exact_mod_cast le_top)) y).mdifferentiableAt
          have e1 := DFunLike.congr_fun
            (heqc.mfderiv_eq (I := 𝓘(ℝ,PlaneCoord)) (I' := 𝓘(ℝ,ℂ))) (planeDir l.1)
          have e2 := DFunLike.congr_fun (mfderiv_comp y hκd hdd) (planeDir l.1)
          refine e1.trans (e2.trans ?_)
          change mfderiv 𝓘(ℝ,ℂ) 𝓘(ℝ,ℂ) κ (disc y)
            (mfderiv 𝓘(ℝ,PlaneCoord) 𝓘(ℝ,ℂ) disc y (planeDir l.1)) = _
          rw [mfderiv_eq_fderiv]
          change mfderiv 𝓘(ℝ,ℂ) 𝓘(ℝ,ℂ) κ (disc y) (fderiv ℝ disc y (planeDir l.1)) = _
          rw [d_disc]
          rfl
        change g.nodeFrame j (g.tube.pt (g.u p (g.c.endPt p j b y)) (g.node j)
          (h (g.c.cyl p j b y) (g.deriv p (g.c.cyl p j b) y (planeDir l.1)))) l.2 = _
        rw [hhreg _ ((hcyl b).2 y hyw).2, hderiv, hep, hck]
      have hsub : {y : PlaneCoord | 0 ≤ y 1} ⊆ W b := fun y hy => hvalidW b y ⟨hy, Or.inl ha⟩
      exact endPiece hδ1 hk1 (hWO b) hsub (fun l => hfield b l) F hr hF hF0
        (max 0 (-Real.log r)) hfF
    obtain ⟨x, hx⟩ := hend true
    obtain ⟨y, hy⟩ := hend false
    have hstrip : (CylinderRegion.positive 0).strip ⊆ wide (p.1 j) := by
      intro z (hz : (0:ℝ) < z 1)
      exact ⟨by linarith, Or.inl ha⟩
    refine ⟨x + y, ?_⟩
    unfold CylSq
    dsimp only
    rw [if_pos ha]
    exact ⟨x, y, ⟨hcont true, hIP true _ hstrip, by simp, hx⟩,
      ⟨hcont false, hIP false _ hstrip, by simp, hy⟩, rfl⟩
  choose a ha using hcore
  choose b hb using hneck
  refine ⟨(∑ i, a i) + ∑ j, b j, ?_, a, b, ha, hb, rfl⟩
  intro z
  refine ⟨?_, ?_, ?_⟩
  · by_cases hz : ((g.D.norm p).ν z).val ∈ g.D.reg
    · exact ⟨(η z).toLinearMap, hhreg z hz⟩
    · exact ⟨0, if_neg hz⟩
  · intro hz
    exact if_neg hz
  · intro v
    by_cases hz : ((g.D.norm p).ν z).val ∈ g.D.reg
    · rw [hhreg z hz]
      exact hanti z v
    · have h0 : h z = 0 := if_neg hz
      rw [h0]
      simp

end Geometry

end ImplicitAtlas.Impl.Full.GW.AtlasRegularity.GeometricFamily.Fredholm.Stabilization.Target
