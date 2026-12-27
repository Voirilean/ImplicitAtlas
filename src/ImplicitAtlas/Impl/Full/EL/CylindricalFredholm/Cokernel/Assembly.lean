import ImplicitAtlas.Impl.Full.EL.CylindricalFredholm.Cokernel.Sources

/-!
# The partition of unity of the parametrix

The weights of the discs of the compact part and of the discs of the ends, and the identities
saying that together with the cut off functions of the ends they sum to one.
-/

noncomputable section
namespace ImplicitAtlas.Impl.Full.EL.CylindricalFredholm.Cokernel
open ImplicitAtlas.Full.EL MeasureTheory Filter Set Matrix Metric KernelRange
open ImplicitAtlas.Impl.Full.EL.CylindricalFredholm.Realization.Op
open ImplicitAtlas.Impl.Full.XP.TerminalAnalysis.RecoveredFredholm.Elliptic.Normalization
open scoped ENNReal Topology ContDiff Manifold Classical

variable {ι : Type} [Fintype ι] [DecidableEq ι]
variable {D : CylindricalEllipticData ι} {k : ℕ} {δb δm : ℝ}

/-! ### Linearity -/

theorem chartSection_add (a c : D.A) (T : BundleCocycle D.S ι) (h₁ h₂ : PlaneCoord → ι → ℝ) :
    chartSection D a T (h₁ + h₂) c = chartSection D a T h₁ c + chartSection D a T h₂ c := by
  funext z
  unfold chartSection
  simp only [Pi.add_apply]
  split_ifs
  · rw [Matrix.mulVec_add]
  · rw [add_zero]

theorem pull_add (e : D.E) (w ε : ℝ) (a : D.A) (T : BundleCocycle D.S ι)
    (Fr : PlaneCoord → Matrix ι ι ℝ) (ρ : ℝ) (h₁ h₂ : PlaneCoord → ι → ℝ) :
    pull D e w ε a T Fr ρ (h₁ + h₂) =
      pull D e w ε a T Fr ρ h₁ + pull D e w ε a T Fr ρ h₂ := by
  funext y
  unfold pull
  simp only [Pi.add_apply, chartSection_add]
  split_ifs
  · rw [Matrix.mulVec_add, smul_add]
  · rw [add_zero]

theorem push_add (e : D.E) (y₀ : PlaneCoord) (r : ℝ) (τ : PlaneCoord → PlaneCoord)
    (Fr : PlaneCoord → Matrix ι ι ℝ) (v w : PlaneCoord → ι → ℝ) :
    push D e y₀ r τ Fr (v + w) = push D e y₀ r τ Fr v + push D e y₀ r τ Fr w := by
  funext z
  unfold push
  simp only [Pi.add_apply]
  split_ifs
  · rw [Matrix.mulVec_add]
  · rw [add_zero]

theorem vec_sub {U : Set PlaneCoord} (hU : IsOpen U) {m : ℕ} {f g : PlaneCoord → ι → ℝ}
    (hf : IsChartSobolevVec U m 2 f) (hg : IsChartSobolevVec U m 2 g) :
    IsChartSobolevVec U m 2 (f - g) := by
  intro i
  obtain ⟨F, hF⟩ := hf i
  obtain ⟨G, hG⟩ := hg i
  have h := jet_sub hU (n := m) (fun ab hab => (hF ab hab).1) (fun ab hab => (hG ab hab).1)
  exact ⟨_, fun ab hab => ⟨h ab hab, (hF ab hab).2.sub (hG ab hab).2⟩⟩

theorem endVec_sum (e : D.E) {m : ℕ} (hm : 1 ≤ m) {α : Type*} (s : Finset α)
    (f : α → PlaneCoord → ι → ℝ)
    (hf : ∀ t ∈ s, IsEndSobolevVec (D.endData e).region m (f t)) :
    IsEndSobolevVec (D.endData e).region m (∑ t ∈ s, f t) ∧
      endSobolevNormVec (D.endData e).region m (∑ t ∈ s, f t) ≤
        ∑ t ∈ s, endSobolevNormVec (D.endData e).region m (f t) := by
  induction s using Finset.cons_induction with
  | empty =>
    rw [Finset.sum_empty, Finset.sum_empty]
    exact ⟨ImplicitAtlas.Impl.Full.EL.CylindricalFredholm.Bounded.endVec_zero,
      le_of_eq (ImplicitAtlas.Impl.Full.EL.CylindricalFredholm.Bounded.endNormVec_zero hm)⟩
  | cons a s ha ih =>
    rw [Finset.sum_cons, Finset.sum_cons]
    have h1 := hf a (Finset.mem_cons_self _ _)
    obtain ⟨h2, h3⟩ := ih fun t ht => hf t (Finset.mem_cons_of_mem ht)
    exact ⟨ImplicitAtlas.Impl.Full.EL.CylindricalFredholm.Bounded.endVec_add hm h1 h2,
      (ImplicitAtlas.Impl.Full.EL.CylindricalFredholm.Bounded.endNormVec_add hm h1 h2).trans
        (add_le_add le_rfl h3)⟩

/-! ### The cut off functions of the ends together -/

theorem cap_sum (hD : D.Admissible k δb δm) {w ε : D.E → ℝ} (hg : ∀ e, Gluing D e (w e) (ε e))
    {p : D.Surf} {e : D.E} (hp : p ∈ (D.endData e).filledDiscSurf) :
    ∑ e', capFn D e' (w e') (ε e') p = capFn D e (w e) (ε e) p := by
  refine Finset.sum_eq_single e (fun e' _ h => ?_) fun h => absurd (Finset.mem_univ _) h
  by_contra hc
  have h1 := capSupp_sub e' (hg e') (a := w e' / 4) (by linarith [(hg e').w_pos])
    (capFn_support e' (hg e') hc)
  exact Set.disjoint_left.1 (hD.ends_disjoint h) h1 hp

theorem cap_filled {w ε : D.E → ℝ} (hg : ∀ e, Gluing D e (w e) (ε e)) {p : D.Surf} {e : D.E}
    (hp : capFn D e (w e) (ε e) p ≠ 0) : p ∈ (D.endData e).filledDiscSurf :=
  capSupp_sub e (hg e) (a := w e / 4) (by linarith [(hg e).w_pos]) (capFn_support e (hg e) hp)

theorem cap_collar (hD : D.Admissible k δb δm) {w ε : D.E → ℝ}
    (hg : ∀ e, Gluing D e (w e) (ε e)) (e : D.E) {y : PlaneCoord}
    (hy : y ∈ (D.endData e).collar) :
    ∑ e', capFn D e' (w e') (ε e')
        ((D.S.chart (D.endData e).chartIdx).symm ((D.endData e).change y)) =
      lam (w e) ((D.endData e).region.distance y) := by
  rw [cap_sum hD hg (e := e) ⟨_, Or.inr ⟨y, hy, rfl⟩, rfl⟩]
  rw [(hg e).collar_eq] at hy
  have h1 := (hg e).ε_pos
  exact capFn_change e (hg e) ⟨by linarith [hy.1], by linarith [hy.2]⟩

/-! ### The weights of the compact part -/

section Core

variable {nc : ℕ} (D) (w ε : D.E → ℝ) (a : Fin nc → D.A) (x : Fin nc → PlaneCoord)
  (r : Fin nc → ℝ)

def coreWt (j : Fin nc) (p : D.Surf) : ℝ :=
  chartBump D (a j) (x j) (r j) p *
      (∏ i ∈ Finset.univ.filter (· < j), (1 - chartBump D (a i) (x i) (r i) p)) *
    (1 - ∑ e, capFn D e (w e) (ε e) p)

def coreCut (j : Fin nc) (y : PlaneCoord) : ℝ :=
  if y ∈ ball (x j) (r j) then coreWt D w ε a x r j ((D.S.chart (a j)).symm y) else 0

variable {D w ε a x r}

theorem coreWt_zero (hr : ∀ j, 0 < r j) (j : Fin nc) {p : D.Surf}
    (h : p ∈ (D.S.chart (a j)).source → D.S.chart (a j) p ∉ ball (x j) (r j / 2)) :
    coreWt D w ε a x r j p = 0 := by
  have : chartBump D (a j) (x j) (r j) p = 0 := by
    by_contra hc
    obtain ⟨h1, h2⟩ := chartBump_support (hr j) hc
    exact h h1 h2
  unfold coreWt
  rw [this, zero_mul, zero_mul]

theorem coreCut_zero (hr : ∀ j, 0 < r j) (hx : ∀ j, closedBall (x j) (r j) ⊆
    (D.S.chart (a j)).target) (j : Fin nc) {y : PlaneCoord}
    (hy : y ∉ closedBall (x j) (r j / 2)) : coreCut D w ε a x r j y = 0 := by
  unfold coreCut
  split_ifs with h
  · have hyt := hx j (ball_subset_closedBall h)
    refine coreWt_zero hr j fun _ hc => hy ?_
    rw [(D.S.chart (a j)).right_inv hyt] at hc
    exact ball_subset_closedBall hc
  · rfl

theorem coreCut_chart (hr : ∀ j, 0 < r j) (j : Fin nc) {p : D.Surf}
    (hp : p ∈ (D.S.chart (a j)).source) :
    coreCut D w ε a x r j (D.S.chart (a j) p) = coreWt D w ε a x r j p := by
  unfold coreCut
  split_ifs with h
  · rw [(D.S.chart (a j)).left_inv hp]
  · refine (coreWt_zero hr j fun _ hc => h (ball_subset_ball ?_ hc)).symm
    have := hr j
    linarith

theorem coreWt_smooth (hD : D.Admissible k δb δm) (hg : ∀ e, Gluing D e (w e) (ε e))
    (hfr : ∀ e, frontier (D.endData e).excised ⊆
      (D.endData e).change '' (D.endData e).region.levelSet (w e))
    (hr : ∀ j, 0 < r j) (hx : ∀ j, closedBall (x j) (r j) ⊆ (D.S.chart (a j)).target)
    (j : Fin nc) (c : D.A) {z : PlaneCoord} (hz : z ∈ (D.S.chart c).target) :
    ContDiffAt ℝ ∞ (fun z => coreWt D w ε a x r j ((D.S.chart c).symm z)) z := by
  unfold coreWt
  refine ContDiffAt.mul (ContDiffAt.mul (chartBump_smooth hD (hr j) (hx j) c hz) ?_)
    (contDiffAt_const.sub (ContDiffAt.sum fun e _ =>
      capFn_smooth hD e (hg e) (hfr e) c hz))
  exact contDiffAt_prod fun i _ => contDiffAt_const.sub (chartBump_smooth hD (hr i) (hx i) c hz)

theorem coreCut_contDiff (hD : D.Admissible k δb δm) (hg : ∀ e, Gluing D e (w e) (ε e))
    (hfr : ∀ e, frontier (D.endData e).excised ⊆
      (D.endData e).change '' (D.endData e).region.levelSet (w e))
    (hr : ∀ j, 0 < r j) (hx : ∀ j, closedBall (x j) (r j) ⊆ (D.S.chart (a j)).target)
    (j : Fin nc) : ContDiff ℝ ∞ (coreCut D w ε a x r j) := by
  refine contDiff_iff_contDiffAt.2 fun y => ?_
  by_cases hy : y ∈ closedBall (x j) (r j / 2)
  · have hyb : y ∈ ball (x j) (r j) :=
      closedBall_subset_ball (by linarith [hr j]) hy
    refine (coreWt_smooth hD hg hfr hr hx j (a j)
      (hx j (ball_subset_closedBall hyb))).congr_of_eventuallyEq ?_
    filter_upwards [isOpen_ball.mem_nhds hyb] with z hz
    unfold coreCut
    rw [if_pos hz]
  · refine (contDiffAt_const (c := (0:ℝ))).congr_of_eventuallyEq ?_
    filter_upwards [isClosed_ball.isOpen_compl.mem_nhds hy] with z hz
    exact coreCut_zero hr hx j hz

theorem coreWt_sum (hD : D.Admissible k δb δm) (hg : ∀ e, Gluing D e (w e) (ε e))
    (hr : ∀ j, 0 < r j)
    (hcov : ∀ p : D.Surf, (∀ e, p ∉ capOne D e (w e) (ε e)) →
      ∃ j, p ∈ (D.S.chart (a j)).source ∧ D.S.chart (a j) p ∈ ball (x j) (r j / 4))
    (p : D.Surf) : ∑ j, coreWt D w ε a x r j p = 1 - ∑ e, capFn D e (w e) (ε e) p := by
  set f : Fin nc → ℝ := fun i => chartBump D (a i) (x i) (r i) p with hf
  set c : ℝ := 1 - ∑ e, capFn D e (w e) (ε e) p with hc
  have h1 := Finset.prod_one_sub_ordered Finset.univ f
  have h2 : (∏ i, (1 - f i)) * c = 0 := by
    by_cases h : ∃ e, p ∈ capOne D e (w e) (ε e)
    · obtain ⟨e, he⟩ := h
      have h3 := capFn_one e (hg e) he
      have h4 := cap_sum hD hg (cap_filled hg (p := p) (e := e) (by rw [h3]; exact one_ne_zero))
      rw [hc, h4, h3, sub_self, mul_zero]
    · push_neg at h
      obtain ⟨j, hj1, hj2⟩ := hcov p h
      have h3 : f j = 1 := by
        show chartBump D (a j) (x j) (r j) p = 1
        unfold chartBump
        rw [if_pos hj1]
        exact bmp_one (hr j) (ball_subset_closedBall hj2)
      rw [Finset.prod_eq_zero (Finset.mem_univ j) (by rw [h3, sub_self]), zero_mul]
  have h5 : ∑ j, coreWt D w ε a x r j p =
      (∑ j, f j * ∏ i ∈ Finset.univ.filter (· < j), (1 - f i)) * c := by
    rw [Finset.sum_mul]
    rfl
  have h6 : ∑ j, f j * ∏ i ∈ Finset.univ.filter (· < j), (1 - f i) = 1 - ∏ i, (1 - f i) := by
    rw [h1]
    ring
  rw [h5, h6, sub_mul, one_mul, h2, sub_zero]

end Core

/-! ### The weights of an end -/

def perS (b : PlaneCoord → ℝ) (y : PlaneCoord) : ℝ := per (fun z (_ : Unit) => b z) y ()

theorem perS_eq {b : PlaneCoord → ℝ} {x y : PlaneCoord} {r : ℝ} (hr8 : r ≤ 1 / 8)
    (hb : ∀ z ∉ closedBall x (3 * r / 4), b z = 0) {n : ℤ}
    (h : |(y + (n : ℝ) • planeDir 0 - x : PlaneCoord) 0| < 3 / 4) :
    perS b y = b (y + (n : ℝ) • planeDir 0) :=
  congrFun (per_eq_shift (ι := Unit) (f := fun z _ => b z) hr8
    (fun z hz => funext fun _ => hb z hz) h) ()

theorem exists_window (x y : PlaneCoord) :
    ∃ n : ℤ, |(y + (n : ℝ) • planeDir 0 - x : PlaneCoord) 0| < 3 / 4 := by
  refine ⟨round (x 0 - y 0), ?_⟩
  have h1 := abs_sub_round (x 0 - y 0)
  have e : (y + (round (x 0 - y 0) : ℝ) • planeDir 0 - x : PlaneCoord) 0 =
      (round (x 0 - y 0) : ℝ) - (x 0 - y 0) := by
    have : (y + (round (x 0 - y 0) : ℝ) • planeDir 0 - x : PlaneCoord) 0 =
        (y + (round (x 0 - y 0) : ℝ) • planeDir 0 : PlaneCoord) 0 - x 0 := rfl
    rw [this, shift_coord]
    ring
  rw [e]
  rw [abs_sub_comm] at h1
  exact lt_of_le_of_lt h1 (by norm_num)

theorem perS_contDiff {b : PlaneCoord → ℝ} {x : PlaneCoord} {r : ℝ} (hr8 : r ≤ 1 / 8)
    (hb : ∀ z ∉ closedBall x (3 * r / 4), b z = 0) (hbs : ContDiff ℝ ∞ b) :
    ContDiff ℝ ∞ (perS b) := by
  refine contDiff_iff_contDiffAt.2 fun y => ?_
  obtain ⟨n, hn⟩ := exists_window x y
  set V : Set PlaneCoord := {z | |(z + (n : ℝ) • planeDir 0 - x : PlaneCoord) 0| < 3 / 4} with hV
  have hVo : IsOpen V := by
    have : Continuous fun z : PlaneCoord => (z + (n : ℝ) • planeDir 0 - x : PlaneCoord) 0 :=
      (continuous_coord 0).comp ((continuous_id.add continuous_const).sub continuous_const)
    exact isOpen_lt this.abs continuous_const
  refine (hbs.comp (contDiff_id.add contDiff_const)).contDiffAt.congr_of_eventuallyEq
    (f := fun z => b (z + (n : ℝ) • planeDir 0)) ?_
  filter_upwards [hVo.mem_nhds hn] with z hz
  exact perS_eq hr8 hb hz

theorem perS_nonneg_le {b : PlaneCoord → ℝ} {x : PlaneCoord} {r : ℝ} (hr8 : r ≤ 1 / 8)
    (hb : ∀ z ∉ closedBall x (3 * r / 4), b z = 0) (h0 : ∀ z, 0 ≤ b z) (h1 : ∀ z, b z ≤ 1)
    (y : PlaneCoord) : 0 ≤ perS b y ∧ perS b y ≤ 1 := by
  obtain ⟨n, hn⟩ := exists_window x y
  rw [perS_eq hr8 hb hn]
  exact ⟨h0 _, h1 _⟩

theorem perS_int (b : PlaneCoord → ℝ) (y : PlaneCoord) (n : ℤ) :
    perS b (y + (n : ℝ) • planeDir 0) = perS b y :=
  int_periodic (S := univ) (fun _ _ _ => mem_univ _) (f := perS b)
    (fun z _ => congrFun (per_periodic (fun z (_ : Unit) => b z) z) ()) (mem_univ y) n

theorem bmp_supp {x : PlaneCoord} {r : ℝ} (hr : 0 < r) (z : PlaneCoord)
    (hz : z ∉ closedBall x (3 * r / 4)) : bmp x r z = 0 :=
  bmp_zero hr fun h => hz (closedBall_subset_closedBall (by linarith) (ball_subset_closedBall h))

section Mid

variable {m : ℕ} (D) (e : D.E) (w T : ℝ) (x : Fin m → PlaneCoord) (r : Fin m → ℝ)

def midP (l : Fin m) (z : PlaneCoord) : ℝ :=
  (∏ i ∈ Finset.univ.filter (· < l), (1 - perS (bmp (x i) (r i)) z)) *
    lam w ((D.endData e).region.distance z) * (1 - cut D e T z)

def midCut (l : Fin m) (z : PlaneCoord) : ℝ := bmp (x l) (r l) z * midP D e w T x r l z

def midPhi (l : Fin m) (z : PlaneCoord) : ℝ :=
  perS (bmp (x l) (r l)) z * midP D e w T x r l z

variable {D e w T x r}

theorem midP_int (l : Fin m) (y : PlaneCoord) (n : ℤ) :
    midP D e w T x r l (y + (n : ℝ) • planeDir 0) = midP D e w T x r l y := by
  unfold midP cut
  simp only [perS_int, distance_int]

theorem midCut_zero (hr : ∀ l, 0 < r l) (l : Fin m) {z : PlaneCoord}
    (hz : z ∉ closedBall (x l) (r l / 2)) : midCut D e w T x r l z = 0 := by
  unfold midCut
  rw [bmp_zero (hr l) fun h => hz (ball_subset_closedBall h), zero_mul]

theorem midCut_contDiff (hr : ∀ l, 0 < r l) (hr8 : ∀ l, r l ≤ 1 / 8) (l : Fin m) :
    ContDiff ℝ ∞ (midCut D e w T x r l) := by
  refine (bmp_contDiff _ _).mul ((ContDiff.mul (contDiff_prod fun i _ => ?_) ?_).mul ?_)
  · exact contDiff_const.sub
      (perS_contDiff (hr8 i) (bmp_supp (hr i)) (bmp_contDiff _ _))
  · exact (lam_contDiff w).comp (contDiff_distance e)
  · exact contDiff_const.sub (cut_contDiff e T)

theorem midPhi_sum (hw : 0 < w) (hr : ∀ l, 0 < r l) (hr8 : ∀ l, r l ≤ 1 / 8)
    (hcov : ∀ y, w / 4 ≤ (D.endData e).region.distance y →
      (D.endData e).region.distance y ≤ T + 1 →
      ∃ l, ∃ n : ℤ, y + (n : ℝ) • planeDir 0 ∈ ball (x l) (r l / 4))
    (z : PlaneCoord) : ∑ l, midPhi D e w T x r l z =
      lam w ((D.endData e).region.distance z) * (1 - cut D e T z) := by
  set f : Fin m → ℝ := fun i => perS (bmp (x i) (r i)) z with hf
  set c : ℝ := lam w ((D.endData e).region.distance z) * (1 - cut D e T z) with hc
  have h2 : (∏ i, (1 - f i)) * c = 0 := by
    by_cases h : c = 0
    · rw [h, mul_zero]
    obtain ⟨k1, k2⟩ := mul_ne_zero_iff.1 h
    have d1 : w / 4 ≤ (D.endData e).region.distance z := by
      by_contra hh
      exact k1 (lam_zero hw (not_le.1 hh).le)
    have d2 : (D.endData e).region.distance z ≤ T + 1 := by
      by_contra hh
      exact k2 (by rw [cut_one e (not_le.1 hh).le, sub_self])
    obtain ⟨l, n, hn⟩ := hcov z d1 d2
    have h1 : |(z + (n : ℝ) • planeDir 0 - x l : PlaneCoord) 0| < 3 / 4 :=
      near_of_ball (hr8 l) (hr l) (ball_subset_closedBall
        (ball_subset_ball (by linarith [hr l]) hn))
    have h3 : f l = 1 := by
      show perS (bmp (x l) (r l)) z = 1
      rw [perS_eq (hr8 l) (bmp_supp (hr l)) h1]
      exact bmp_one (hr l) (ball_subset_closedBall hn)
    rw [Finset.prod_eq_zero (Finset.mem_univ l) (by rw [h3, sub_self]), zero_mul]
  have h5 : ∑ l, midPhi D e w T x r l z =
      (∑ j, f j * ∏ i ∈ Finset.univ.filter (· < j), (1 - f i)) * c := by
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun l _ => ?_
    unfold midPhi midP
    simp only [hf, hc]
    ring
  have h6 : ∑ j, f j * ∏ i ∈ Finset.univ.filter (· < j), (1 - f i) = 1 - ∏ i, (1 - f i) := by
    rw [Finset.prod_one_sub_ordered Finset.univ f]
    ring
  rw [h5, h6, sub_mul, one_mul, h2, sub_zero]

theorem midCut_shift (hr : ∀ l, 0 < r l) (hr8 : ∀ l, r l ≤ 1 / 8) (l : Fin m)
    {y : PlaneCoord} {n : ℤ}
    (h : |(y + (n : ℝ) • planeDir 0 - x l : PlaneCoord) 0| < 3 / 4) :
    midCut D e w T x r l (y + (n : ℝ) • planeDir 0) = midPhi D e w T x r l y := by
  unfold midCut midPhi
  rw [midP_int, perS_eq (hr8 l) (bmp_supp (hr l)) h]

theorem per_mid (hr : ∀ l, 0 < r l) (hr8 : ∀ l, r l ≤ 1 / 8) (l : Fin m)
    {h : PlaneCoord → ι → ℝ} {y : PlaneCoord}
    (hp : ∀ n : ℤ, h (y + (n : ℝ) • planeDir 0) = h y) :
    per (fun z => midCut D e w T x r l z • h z) y = midPhi D e w T x r l y • h y := by
  obtain ⟨n, hn⟩ := exists_window (x l) y
  have v0 : ∀ z ∉ closedBall (x l) (3 * r l / 4), midCut D e w T x r l z • h z = 0 := by
    intro z hz
    rw [midCut_zero hr l fun hc => hz (closedBall_subset_closedBall (by linarith [hr l]) hc),
      zero_smul]
  rw [per_eq_shift (hr8 l) v0 hn]
  simp only [midCut_shift hr hr8 l hn, hp n]

end Mid

end ImplicitAtlas.Impl.Full.EL.CylindricalFredholm.Cokernel
end
