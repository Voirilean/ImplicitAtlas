import ImplicitAtlas.Impl.Full.EL.CylindricalFredholm.Cokernel.Glue

/-!
# The cut off functions and the finite covers of the parametrix

The cut off functions of the ends on the surface, the finite family of discs covering the compact
part, and the finite family of discs covering a bounded piece of every end (Pardon,
arXiv:1309.2370v6, B.5.2).
-/

noncomputable section
namespace ImplicitAtlas.Impl.Full.EL.CylindricalFredholm.Cokernel
open ImplicitAtlas.Full.EL MeasureTheory Filter Set Matrix Metric KernelRange
open ImplicitAtlas.Impl.Full.EL.CylindricalFredholm.Realization.Op
open ImplicitAtlas.Impl.Full.XP.TerminalAnalysis.RecoveredFredholm.Elliptic.Normalization
open scoped ENNReal Topology ContDiff Manifold Classical

variable {ι : Type} [Fintype ι] [DecidableEq ι]
variable {D : CylindricalEllipticData ι} {k : ℕ} {δb δm : ℝ}

/-! ### The longitudinal coordinate of an end -/

theorem strip_eq (e : D.E) :
    (D.endData e).region.strip = {y | 0 < (D.endData e).region.distance y} := by
  obtain ⟨σ, -, h1, h2, -⟩ := region_affine (D.endData e).direction (D.endData e).start
  have h3 : (D.endData e).region.strip = {y | 0 < σ * (y 1 - (D.endData e).start)} := h2
  have h4 : ∀ y, (D.endData e).region.distance y = σ * (y 1 - (D.endData e).start) := h1
  rw [h3]
  ext y
  simp only [mem_setOf_eq, h4]

theorem dist_lip (e : D.E) (y z : PlaneCoord) :
    |(D.endData e).region.distance y - (D.endData e).region.distance z| ≤ ‖y - z‖ := by
  obtain ⟨σ, hσ, h1, -, -⟩ := region_affine (D.endData e).direction (D.endData e).start
  have h4 : ∀ y, (D.endData e).region.distance y = σ * (y 1 - (D.endData e).start) := h1
  have e1 : (D.endData e).region.distance y - (D.endData e).region.distance z =
      σ * (y - z : PlaneCoord) 1 := by
    have : (y - z : PlaneCoord) 1 = y 1 - z 1 := rfl
    rw [h4, h4, this]
    ring
  have e2 : |σ| = 1 := by
    rcases hσ with h | h <;> rw [h] <;> norm_num
  rw [e1, abs_mul, e2, one_mul]
  exact abs_coord_le _ 1

theorem distance_int (e : D.E) (y : PlaneCoord) (n : ℤ) :
    (D.endData e).region.distance (y + (n : ℝ) • planeDir 0) =
      (D.endData e).region.distance y :=
  distance_shift e y n

theorem band_compact (e : D.E) (a b : ℝ) :
    IsCompact {y : PlaneCoord | (a ≤ (D.endData e).region.distance y ∧
      (D.endData e).region.distance y ≤ b) ∧ 0 ≤ y 0 ∧ y 0 ≤ 1} := by
  obtain ⟨σ, hσ, h1, -, -⟩ := region_affine (D.endData e).direction (D.endData e).start
  have h4 : ∀ y, (D.endData e).region.distance y = σ * (y 1 - (D.endData e).start) := h1
  have dc := (contDiff_distance (D := D) e).continuous
  refine isCompact_of_isClosed_isBounded ?_ ?_
  · exact ((isClosed_le continuous_const dc).inter (isClosed_le dc continuous_const)).inter
      ((isClosed_le continuous_const (continuous_coord 0)).inter
        (isClosed_le (continuous_coord 0) continuous_const))
  · refine (isBounded_closedBall (x := (0 : PlaneCoord))
      (r := 1 + (|(D.endData e).start| + |a| + |b|))).subset fun y hy => ?_
    obtain ⟨⟨ha, hb⟩, h0, h1'⟩ := hy
    rw [mem_closedBall_zero_iff, EuclideanSpace.norm_eq]
    have s2 : |y 1 - (D.endData e).start| ≤ |a| + |b| := by
      have s3 : |y 1 - (D.endData e).start| = |(D.endData e).region.distance y| := by
        rw [h4, abs_mul]
        rcases hσ with h | h <;> rw [h] <;> simp
      rw [s3, abs_le]
      refine ⟨?_, ?_⟩
      · have := neg_abs_le a
        have := abs_nonneg b
        linarith
      · have := le_abs_self b
        have := abs_nonneg a
        linarith
    have s4 : |y 1| ≤ |(D.endData e).start| + |a| + |b| := by
      have := abs_add (y 1 - (D.endData e).start) (D.endData e).start
      rw [sub_add_cancel] at this
      linarith
    have s5 : |y 0| ≤ 1 := by
      rw [abs_of_nonneg h0]
      exact h1'
    have R0 : 0 ≤ |(D.endData e).start| + |a| + |b| :=
      add_nonneg (add_nonneg (abs_nonneg _) (abs_nonneg _)) (abs_nonneg _)
    refine Real.sqrt_le_iff.2 ⟨by linarith, ?_⟩
    rw [Fin.sum_univ_two, Real.norm_eq_abs, Real.norm_eq_abs]
    have q0 : |y 0| ^ 2 ≤ 1 ^ 2 := pow_le_pow_left (abs_nonneg _) s5 2
    have q1 : |y 1| ^ 2 ≤ (|(D.endData e).start| + |a| + |b|) ^ 2 :=
      pow_le_pow_left (abs_nonneg _) s4 2
    nlinarith

theorem fold_eq (y : PlaneCoord) : fold y = y + ((-⌊y 0⌋ : ℤ) : ℝ) • planeDir 0 := by
  unfold fold
  rw [Int.cast_neg, neg_smul, sub_eq_add_neg]

theorem fold_coord (y : PlaneCoord) : 0 ≤ (fold y) 0 ∧ (fold y) 0 ≤ 1 := by
  have e : (fold y) 0 = y 0 - ⌊y 0⌋ := by
    rw [fold_eq, shift_coord, Int.cast_neg, ← sub_eq_add_neg]
  rw [e]
  have h1 := Int.floor_le (y 0)
  have h2 := Int.lt_floor_add_one (y 0)
  exact ⟨by linarith, by linarith⟩

theorem fold_distance (e : D.E) (y : PlaneCoord) :
    (D.endData e).region.distance (fold y) = (D.endData e).region.distance y := by
  rw [fold_eq, distance_int]

/-! ### The collar -/

theorem exists_gluing' (hD : D.Admissible k δb δm) (e : D.E) : ∃ w ε : ℝ, Gluing D e w ε ∧
    frontier (D.endData e).excised ⊆
      (D.endData e).change '' (D.endData e).region.levelSet w := by
  obtain ⟨w, ε, hw, hε, hε1, hrest⟩ := (hD.ends e).collar_gluing
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13⟩ := hrest
  exact ⟨w, ε, ⟨hw, hε, hε1, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12⟩, h13⟩

theorem band_image (e : D.E) {w ε : ℝ} (hg : Gluing D e w ε) {a b : ℝ} (ha : -ε < a)
    (hb : b < w + ε) :
    IsCompact ((D.endData e).change '' {y | a ≤ (D.endData e).region.distance y ∧
      (D.endData e).region.distance y ≤ b}) ∧
    (D.endData e).change '' {y | a ≤ (D.endData e).region.distance y ∧
      (D.endData e).region.distance y ≤ b} ⊆ (D.S.chart (D.endData e).chartIdx).target := by
  set S : Set PlaneCoord := {y | a ≤ (D.endData e).region.distance y ∧
    (D.endData e).region.distance y ≤ b} with hS
  have sub : S ⊆ (D.endData e).region.extCollarStrip w ε := fun y hy =>
    ⟨lt_of_lt_of_le ha hy.1, lt_of_le_of_lt hy.2 hb⟩
  have eq : (D.endData e).change '' S = (D.endData e).change ''
      {y : PlaneCoord | (a ≤ (D.endData e).region.distance y ∧
        (D.endData e).region.distance y ≤ b) ∧ 0 ≤ y 0 ∧ y 0 ≤ 1} := by
    refine Subset.antisymm ?_ (image_subset _ fun y hy => hy.1)
    rintro z ⟨y, hy, rfl⟩
    have h1 : fold y ∈ S := by
      show a ≤ (D.endData e).region.distance (fold y) ∧ _
      rw [fold_distance]
      exact hy
    refine ⟨fold y, ⟨h1, fold_coord y⟩, ?_⟩
    exact (hg.inj _ (sub h1) _ (sub hy)).2 ⟨_, fold_eq y⟩
  refine ⟨?_, ?_⟩
  · rw [eq]
    exact (band_compact e a b).image_of_continuousOn
      ((hg.smooth 0).continuousOn.mono fun y hy => sub hy.1)
  · rintro z ⟨y, hy, rfl⟩
    exact hg.mem y (sub hy)

theorem change_open (e : D.E) {w ε : ℝ} (hg : Gluing D e w ε) {V : Set PlaneCoord}
    (hV : IsOpen V) (hVe : V ⊆ (D.endData e).region.extCollarStrip w ε) :
    IsOpen ((D.endData e).change '' V) := by
  rw [isOpen_iff_mem_nhds]
  rintro z ⟨y, hy, rfl⟩
  obtain ⟨r₀, hr₀, τ, h⟩ := exists_ballChart e hg (hVe hy)
  obtain ⟨r₁, hr₁, h1⟩ := Metric.isOpen_iff.1 hV y hy
  have hr : 0 < min r₀ r₁ := lt_min hr₀ hr₁
  obtain ⟨hb, -⟩ := h _ (min_le_left r₀ r₁)
  refine mem_of_superset ((hb.open_image _ le_rfl).mem_nhds
    (mem_image_of_mem _ (mem_ball_self hr))) (image_subset _ ?_)
  exact (ball_subset_ball (min_le_right _ _)).trans h1

/-! ### The cut off function of an end on the surface -/

def lam (w s : ℝ) : ℝ := Real.smoothTransition ((s - w / 4) / (w / 4))

theorem lam_zero {w s : ℝ} (hw : 0 < w) (h : s ≤ w / 4) : lam w s = 0 :=
  Real.smoothTransition.zero_of_nonpos
    (div_nonpos_of_nonpos_of_nonneg (by linarith) (by linarith))

theorem lam_one {w s : ℝ} (hw : 0 < w) (h : w / 2 ≤ s) : lam w s = 1 :=
  Real.smoothTransition.one_of_one_le (by
    rw [le_div_iff₀ (show (0:ℝ) < w / 4 by linarith)]
    linarith)

theorem lam_contDiff (w : ℝ) : ContDiff ℝ ∞ (lam w) :=
  Real.smoothTransition.contDiff.comp ((contDiff_id.sub contDiff_const).div_const _)

def capFn (D : CylindricalEllipticData ι) (e : D.E) (w ε : ℝ) (p : D.Surf) : ℝ :=
  if p ∈ (D.endData e).excisedSurf then 1
  else if h : ∃ y, y ∈ (D.endData e).region.extCollarStrip w ε ∧
      (D.S.chart (D.endData e).chartIdx).symm ((D.endData e).change y) = p
    then lam w ((D.endData e).region.distance h.choose) else 0

theorem capFn_nonneg (e : D.E) (w ε : ℝ) (p : D.Surf) : 0 ≤ capFn D e w ε p := by
  unfold capFn
  split_ifs
  exacts [zero_le_one, Real.smoothTransition.nonneg _, le_rfl]

theorem capFn_le_one (e : D.E) (w ε : ℝ) (p : D.Surf) : capFn D e w ε p ≤ 1 := by
  unfold capFn
  split_ifs
  exacts [le_rfl, Real.smoothTransition.le_one _, zero_le_one]

theorem capFn_change (e : D.E) {w ε : ℝ} (hg : Gluing D e w ε) {y : PlaneCoord}
    (hy : y ∈ (D.endData e).region.extCollarStrip w ε) :
    capFn D e w ε ((D.S.chart (D.endData e).chartIdx).symm ((D.endData e).change y)) =
      lam w ((D.endData e).region.distance y) := by
  unfold capFn
  split_ifs with h1 h2
  · obtain ⟨x, hx, hxy⟩ := h1
    have e1 : x = (D.endData e).change y :=
      (D.S.chart (D.endData e).chartIdx).symm.injOn ((D.endData e).excised_sub hx)
        (hg.mem y hy) hxy
    have e2 : w ≤ (D.endData e).region.distance y := (hg.excised y hy).1 (e1 ▸ hx)
    rw [lam_one hg.w_pos (by linarith [hg.w_pos])]
  · have h3 := h2.choose_spec
    have e1 : (D.endData e).change h2.choose = (D.endData e).change y :=
      (D.S.chart (D.endData e).chartIdx).symm.injOn (hg.mem _ h3.1) (hg.mem y hy) h3.2
    obtain ⟨m, hm⟩ := (hg.inj _ h3.1 y hy).1 e1
    rw [hm, distance_int]
  · exact absurd ⟨y, hy, rfl⟩ h2

def capSupp (D : CylindricalEllipticData ι) (e : D.E) (w a : ℝ) : Set D.Surf :=
  (D.S.chart (D.endData e).chartIdx).symm '' ((D.endData e).excised ∪
    (D.endData e).change '' {y | a ≤ (D.endData e).region.distance y ∧
      (D.endData e).region.distance y ≤ w})

theorem capSupp_compact (e : D.E) {w ε a : ℝ} (hg : Gluing D e w ε) (ha : -ε < a) :
    letI := gluedTopology D.S
    IsCompact (capSupp D e w a) := by
  letI := gluedTopology D.S
  have h := band_image e hg ha (show w < w + ε by linarith [hg.ε_pos])
  exact compact_chart (D := D) _ ((D.endData e).isCompact_excised.union h.1)
    (union_subset (D.endData e).excised_sub h.2)

theorem capFn_support (e : D.E) {w ε : ℝ} (hg : Gluing D e w ε) {p : D.Surf}
    (h : capFn D e w ε p ≠ 0) : p ∈ capSupp D e w (w / 4) := by
  unfold capFn at h
  split_ifs at h with h1 h2
  · obtain ⟨x, hx, rfl⟩ := h1
    exact ⟨x, Or.inl hx, rfl⟩
  · have h3 := h2.choose_spec
    have d4 : w / 4 ≤ (D.endData e).region.distance h2.choose := by
      by_contra hc
      exact h (lam_zero hg.w_pos (not_le.1 hc).le)
    have dw : (D.endData e).region.distance h2.choose ≤ w := by
      by_contra hc
      exact h1 ⟨_, (hg.excised _ h3.1).2 (not_le.1 hc).le, h3.2⟩
    exact ⟨_, Or.inr ⟨_, ⟨d4, dw⟩, rfl⟩, h3.2⟩
  · exact absurd rfl h

theorem capSupp_sub (e : D.E) {w ε a : ℝ} (hg : Gluing D e w ε) (ha : 0 < a) :
    capSupp D e w a ⊆ (D.endData e).filledDiscSurf := by
  rintro p ⟨x, hx, rfl⟩
  refine ⟨x, ?_, rfl⟩
  rcases hx with hx | ⟨y, hy, rfl⟩
  · exact Or.inl hx
  rcases lt_or_eq_of_le hy.2 with h | h
  · refine Or.inr ⟨y, ?_, rfl⟩
    rw [hg.collar_eq]
    exact ⟨lt_of_lt_of_le ha hy.1, h⟩
  · have hext : y ∈ (D.endData e).region.extCollarStrip w ε :=
      ⟨by linarith [hy.1, hg.ε_pos], by linarith [hg.ε_pos]⟩
    exact Or.inl ((hg.excised y hext).2 h.ge)

theorem cap_disjoint (hD : D.Admissible k δb δm) {w ε : D.E → ℝ}
    (hg : ∀ e, Gluing D e (w e) (ε e)) {e e' : D.E} (h : e ≠ e') {p : D.Surf}
    (hp : capFn D e (w e) (ε e) p ≠ 0) : capFn D e' (w e') (ε e') p = 0 := by
  by_contra hc
  have h1 := capSupp_sub e (hg e) (a := w e / 4) (by linarith [(hg e).w_pos])
    (capFn_support e (hg e) hp)
  have h2 := capSupp_sub e' (hg e') (a := w e' / 4) (by linarith [(hg e').w_pos])
    (capFn_support e' (hg e') hc)
  exact Set.disjoint_left.1 (hD.ends_disjoint h) h1 h2

def capOne (D : CylindricalEllipticData ι) (e : D.E) (w ε : ℝ) : Set D.Surf :=
  (D.S.chart (D.endData e).chartIdx).symm '' (interior (D.endData e).excised ∪
    (D.endData e).change '' {y | w / 2 < (D.endData e).region.distance y ∧
      (D.endData e).region.distance y < w + ε})

theorem capFn_one (e : D.E) {w ε : ℝ} (hg : Gluing D e w ε) {p : D.Surf}
    (hp : p ∈ capOne D e w ε) : capFn D e w ε p = 1 := by
  obtain ⟨x, hx | ⟨y, hy, rfl⟩, rfl⟩ := hp
  · unfold capFn
    rw [if_pos ⟨x, interior_subset hx, rfl⟩]
  · rw [capFn_change e hg ⟨by linarith [hy.1, hg.w_pos, hg.ε_pos], hy.2⟩,
      lam_one hg.w_pos hy.1.le]

theorem capOne_open (hD : D.Admissible k δb δm) (e : D.E) {w ε : ℝ} (hg : Gluing D e w ε) :
    letI := gluedTopology D.S
    IsOpen (capOne D e w ε) := by
  letI := gluedTopology D.S
  set V : Set PlaneCoord := {y | w / 2 < (D.endData e).region.distance y ∧
    (D.endData e).region.distance y < w + ε} with hV
  have dc := (contDiff_distance (D := D) e).continuous
  have hVo : IsOpen V := (isOpen_lt continuous_const dc).inter (isOpen_lt dc continuous_const)
  have hVe : V ⊆ (D.endData e).region.extCollarStrip w ε := fun y hy =>
    ⟨by linarith [hy.1, hg.w_pos, hg.ε_pos], hy.2⟩
  set O : Set PlaneCoord := interior (D.endData e).excised ∪ (D.endData e).change '' V with hO
  have hOo : IsOpen O := isOpen_interior.union (change_open e hg hVo hVe)
  have hOt : O ⊆ (D.S.chart (D.endData e).chartIdx).target := by
    refine union_subset (interior_subset.trans (D.endData e).excised_sub) ?_
    rintro z ⟨y, hy, rfl⟩
    exact hg.mem y (hVe hy)
  show IsOpen ((D.S.chart (D.endData e).chartIdx).symm '' O)
  rw [(D.S.chart (D.endData e).chartIdx).symm_image_eq_source_inter_preimage hOt]
  exact isOpen_chart_preimage D.S hD.openOverlaps hD.smoothAtlas _ O hOo

theorem capFn_smooth (hD : D.Admissible k δb δm) (e : D.E) {w ε : ℝ} (hg : Gluing D e w ε)
    (hfr : frontier (D.endData e).excised ⊆
      (D.endData e).change '' (D.endData e).region.levelSet w)
    (c : D.A) {z : PlaneCoord} (hz : z ∈ (D.S.chart c).target) :
    ContDiffAt ℝ ∞ (fun z => capFn D e w ε ((D.S.chart c).symm z)) z := by
  letI := gluedTopology D.S
  haveI := t2Space_glued D.S hD.openOverlaps hD.smoothAtlas hD.separatedAtlas
  have hw := hg.w_pos
  have hε := hg.ε_pos
  set b := (D.endData e).chartIdx with hb
  by_cases hp : (D.S.chart c).symm z ∈ capSupp D e w (w / 4)
  swap
  · have ho : IsOpen ((D.S.chart c).target ∩
        (D.S.chart c).symm ⁻¹' (capSupp D e w (w / 4))ᶜ) :=
      (continuousOn_chart_symm D.S c).isOpen_inter_preimage (D.S.isOpen_target c)
        (capSupp_compact e hg (by linarith)).isClosed.isOpen_compl
    refine (contDiffAt_const (c := (0:ℝ))).congr_of_eventuallyEq ?_
    filter_upwards [ho.mem_nhds ⟨hz, hp⟩] with z' hz'
    by_contra hne
    exact hz'.2 (capFn_support e hg hne)
  have h2 : (D.S.chart c).symm z ∈ capOne D e w ε ∨
      ∃ y ∈ (D.endData e).region.extCollarStrip w ε,
        (D.S.chart b).symm ((D.endData e).change y) = (D.S.chart c).symm z := by
    obtain ⟨x, hx, hxp⟩ := hp
    rcases hx with hx | ⟨y, hy, rfl⟩
    · by_cases hi : x ∈ interior (D.endData e).excised
      · exact Or.inl ⟨x, Or.inl hi, hxp⟩
      · obtain ⟨y, hy, rfl⟩ := hfr ⟨subset_closure hx, hi⟩
        have hyw : (D.endData e).region.distance y = w := hy
        exact Or.inr ⟨y, ⟨by rw [hyw]; linarith, by rw [hyw]; linarith⟩, hxp⟩
    · exact Or.inr ⟨y, ⟨by linarith [hy.1], by linarith [hy.2]⟩, hxp⟩
  rcases h2 with h2 | ⟨y₀, hy₀, hp₀⟩
  · have ho : IsOpen ((D.S.chart c).target ∩ (D.S.chart c).symm ⁻¹' capOne D e w ε) :=
      (continuousOn_chart_symm D.S c).isOpen_inter_preimage (D.S.isOpen_target c)
        (capOne_open hD e hg)
    refine (contDiffAt_const (c := (1:ℝ))).congr_of_eventuallyEq ?_
    filter_upwards [ho.mem_nhds ⟨hz, h2⟩] with z' hz'
    exact capFn_one e hg hz'.2
  obtain ⟨r₀, hr₀, τ, hr⟩ := exists_ballChart e hg hy₀
  obtain ⟨hbc, hball⟩ := hr r₀ le_rfl
  set Ω := (D.endData e).change '' ball y₀ r₀ with hΩd
  have hΩ : IsOpen Ω := hbc.open_image r₀ le_rfl
  have hzc : z ∈ D.S.overlap c b :=
    mem_overlap.2 ⟨hz, hp₀ ▸ (D.S.chart b).map_target (hg.mem y₀ hy₀)⟩
  have hch : D.S.change c b z = (D.endData e).change y₀ := by
    show D.S.chart b ((D.S.chart c).symm z) = _
    rw [← hp₀]
    exact (D.S.chart b).right_inv (hg.mem y₀ hy₀)
  have hcont : ∀ m : ℕ, ContDiffOn ℝ m (D.S.change c b) (D.S.overlap c b) := fun m =>
    hD.smoothAtlas m c b
  have hW : IsOpen (D.S.overlap c b ∩ D.S.change c b ⁻¹' Ω) :=
    (hcont 0).continuousOn.isOpen_inter_preimage (hD.openOverlaps c b) hΩ
  have hzW : z ∈ D.S.overlap c b ∩ D.S.change c b ⁻¹' Ω :=
    ⟨hzc, show D.S.change c b z ∈ Ω from hch ▸ mem_image_of_mem _ (mem_ball_self hr₀)⟩
  have heq : ∀ z' ∈ D.S.overlap c b ∩ D.S.change c b ⁻¹' Ω,
      capFn D e w ε ((D.S.chart c).symm z') =
        lam w ((D.endData e).region.distance (τ (D.S.change c b z'))) := by
    intro z' hz'
    obtain ⟨y', hy', e'⟩ := hz'.2
    have e1 : τ (D.S.change c b z') = y' := by rw [← e', hbc.left y' hy']
    have e2 : (D.S.chart c).symm z' = (D.S.chart b).symm ((D.endData e).change y') := by
      rw [e']
      exact ((D.S.chart b).left_inv (mem_overlap.1 hz'.1).2).symm
    rw [e1, e2]
    exact capFn_change e hg (hball hy')
  refine ContDiffAt.congr_of_eventuallyEq ?_
    (Filter.eventuallyEq_of_mem (hW.mem_nhds hzW) heq)
  refine contDiffAt_infty.2 fun m => ?_
  have h1 : ContDiffAt ℝ m (D.S.change c b) z :=
    (hcont m).contDiffAt ((hD.openOverlaps c b).mem_nhds hzc)
  have h3 : ContDiffAt ℝ m τ (D.S.change c b z) := (hbc.smooth m).contDiffAt (hΩ.mem_nhds hzW.2)
  exact ((contDiff_infty.1 ((lam_contDiff w).comp (contDiff_distance e)) m).contDiffAt).comp z
    (h3.comp z h1)

/-! ### Bumps -/

def bmp (x : PlaneCoord) (r : ℝ) (y : PlaneCoord) : ℝ :=
  Real.smoothTransition ((r ^ 2 / 4 - ‖y - x‖ ^ 2) / (3 * r ^ 2 / 16))

theorem bmp_contDiff (x : PlaneCoord) (r : ℝ) : ContDiff ℝ ∞ (bmp x r) :=
  Real.smoothTransition.contDiff.comp ((contDiff_const.sub
    ((contDiff_norm_sq ℝ).comp (contDiff_id.sub contDiff_const))).div_const _)

theorem bmp_nonneg (x : PlaneCoord) (r : ℝ) (y : PlaneCoord) : 0 ≤ bmp x r y :=
  Real.smoothTransition.nonneg _

theorem bmp_le_one (x : PlaneCoord) (r : ℝ) (y : PlaneCoord) : bmp x r y ≤ 1 :=
  Real.smoothTransition.le_one _

theorem bmp_one {x : PlaneCoord} {r : ℝ} (hr : 0 < r) {y : PlaneCoord}
    (hy : y ∈ closedBall x (r / 4)) : bmp x r y = 1 := by
  rw [mem_closedBall, dist_eq_norm] at hy
  refine Real.smoothTransition.one_of_one_le ?_
  have h1 : ‖y - x‖ ^ 2 ≤ (r / 4) ^ 2 := pow_le_pow_left (norm_nonneg _) hy 2
  rw [le_div_iff₀ (by positivity : (0:ℝ) < 3 * r ^ 2 / 16)]
  nlinarith

theorem bmp_zero {x : PlaneCoord} {r : ℝ} (hr : 0 < r) {y : PlaneCoord}
    (hy : y ∉ ball x (r / 2)) : bmp x r y = 0 := by
  rw [mem_ball, dist_eq_norm, not_lt] at hy
  refine Real.smoothTransition.zero_of_nonpos (div_nonpos_of_nonpos_of_nonneg ?_ (by positivity))
  have h1 : (r / 2) ^ 2 ≤ ‖y - x‖ ^ 2 := pow_le_pow_left (by positivity) hy 2
  nlinarith

def chartBump (D : CylindricalEllipticData ι) (a : D.A) (x : PlaneCoord) (r : ℝ) (p : D.Surf) :
    ℝ :=
  if p ∈ (D.S.chart a).source then bmp x r (D.S.chart a p) else 0

theorem chartBump_nonneg (a : D.A) (x : PlaneCoord) (r : ℝ) (p : D.Surf) :
    0 ≤ chartBump D a x r p := by
  unfold chartBump
  split_ifs
  exacts [bmp_nonneg _ _ _, le_rfl]

theorem chartBump_le_one (a : D.A) (x : PlaneCoord) (r : ℝ) (p : D.Surf) :
    chartBump D a x r p ≤ 1 := by
  unfold chartBump
  split_ifs
  exacts [bmp_le_one _ _ _, zero_le_one]

theorem chartBump_support {a : D.A} {x : PlaneCoord} {r : ℝ} (hr : 0 < r) {p : D.Surf}
    (h : chartBump D a x r p ≠ 0) :
    p ∈ (D.S.chart a).source ∧ D.S.chart a p ∈ ball x (r / 2) := by
  unfold chartBump at h
  split_ifs at h with hp
  · refine ⟨hp, ?_⟩
    by_contra hc
    exact h (bmp_zero hr hc)
  · exact absurd rfl h

theorem chartBump_smooth (hD : D.Admissible k δb δm) {a : D.A} {x : PlaneCoord} {r : ℝ}
    (hr : 0 < r) (hsub : closedBall x r ⊆ (D.S.chart a).target) (c : D.A) {z : PlaneCoord}
    (hz : z ∈ (D.S.chart c).target) :
    ContDiffAt ℝ ∞ (fun z => chartBump D a x r ((D.S.chart c).symm z)) z := by
  have hs2 : closedBall x (r / 2) ⊆ (D.S.chart a).target :=
    (closedBall_subset_closedBall (by linarith)).trans hsub
  by_cases hp : (D.S.chart c).symm z ∈ (D.S.chart a).symm '' closedBall x (r / 2)
  · obtain ⟨y, hy, hyp⟩ := hp
    have hzc : z ∈ D.S.overlap c a :=
      mem_overlap.2 ⟨hz, hyp ▸ (D.S.chart a).map_target (hs2 hy)⟩
    have heq : ∀ z' ∈ D.S.overlap c a,
        chartBump D a x r ((D.S.chart c).symm z') = bmp x r (D.S.change c a z') := by
      intro z' hz'
      unfold chartBump
      rw [if_pos (mem_overlap.1 hz').2]
      rfl
    refine ContDiffAt.congr_of_eventuallyEq ?_
      (Filter.eventuallyEq_of_mem ((hD.openOverlaps c a).mem_nhds hzc) heq)
    refine contDiffAt_infty.2 fun m => ?_
    exact (contDiff_infty.1 (bmp_contDiff x r) m).contDiffAt.comp z
      ((hD.smoothAtlas m c a).contDiffAt ((hD.openOverlaps c a).mem_nhds hzc))
  · have ho := open_away hD a c (isCompact_closedBall x (r / 2)) hs2
    refine (contDiffAt_const (c := (0:ℝ))).congr_of_eventuallyEq ?_
    filter_upwards [ho.mem_nhds ⟨hz, hp⟩] with z' hz'
    by_contra hne
    obtain ⟨h1, h2⟩ := chartBump_support hr hne
    exact hz'.2 ⟨_, ball_subset_closedBall h2, (D.S.chart a).left_inv h1⟩

/-! ### Discs covering the compact part -/

theorem core_balls (hD : D.Admissible k δb δm) {w ε : D.E → ℝ}
    (hg : ∀ e, Gluing D e (w e) (ε e))
    (hfr : ∀ e, frontier (D.endData e).excised ⊆
      (D.endData e).change '' (D.endData e).region.levelSet (w e)) :
    ∃ (n : ℕ) (a : Fin n → D.A) (x : Fin n → PlaneCoord) (r : Fin n → ℝ),
      (∀ j, 0 < r j) ∧ (∀ j, closedBall (x j) (r j) ⊆ D.puncturedCore (a j)) ∧
      (∀ j, ∀ y ∈ closedBall (x j) (r j), ∀ e,
        (D.S.chart (a j)).symm y ∉ capSupp D e (w e) (3 * w e / 4)) ∧
      (∀ j, ∀ f : PlaneCoord → ι → ℝ,
        (∀ i, Memℒp (fun y => f y i) 2 (volume.restrict (ball (x j) (r j)))) →
        ∃ u : PlaneCoord → ι → ℝ,
          (∀ i, Memℒp (fun y => u y i) 2 (volume.restrict (ball (x j) (r j)))) ∧
          (D.op (a j)).WeakEquation (ball (x j) (r j)) u f ∧ ∀ i,
            (eLpNorm (fun y => u y i) 2 (volume.restrict (ball (x j) (r j)))).toReal ≤
              ∑ l, (eLpNorm (fun y => f y l) 2 (volume.restrict (ball (x j) (r j)))).toReal) ∧
      ∀ p : D.Surf, (∀ e, p ∉ capOne D e (w e) (ε e)) →
        ∃ j, p ∈ (D.S.chart (a j)).source ∧ D.S.chart (a j) p ∈ ball (x j) (r j / 4) := by
  letI := gluedTopology D.S
  haveI := t2Space_glued D.S hD.openOverlaps hD.smoothAtlas hD.separatedAtlas
  haveI := compactSpace_glued D.S
  set F : Set D.Surf := ⋃ e, capSupp D e (w e) (3 * w e / 4) with hF
  have hFc : IsClosed F := by
    refine (isCompact_iUnion fun e => capSupp_compact e (hg e) ?_).isClosed
    linarith [(hg e).w_pos, (hg e).ε_pos]
  have hFO : ∀ p ∈ F, ∃ e, p ∈ capOne D e (w e) (ε e) := by
    intro p hp
    obtain ⟨e, x, hx, rfl⟩ := mem_iUnion.1 hp
    have hw := (hg e).w_pos
    have hε := (hg e).ε_pos
    refine ⟨e, x, ?_, rfl⟩
    rcases hx with hx | ⟨y, hy, rfl⟩
    · by_cases hi : x ∈ interior (D.endData e).excised
      · exact Or.inl hi
      · obtain ⟨y, hy, rfl⟩ := hfr e ⟨subset_closure hx, hi⟩
        have hyw : (D.endData e).region.distance y = w e := hy
        exact Or.inr ⟨y, ⟨by rw [hyw]; linarith, by rw [hyw]; linarith⟩, rfl⟩
    · exact Or.inr ⟨y, ⟨by linarith [hy.1], by linarith [hy.2]⟩, rfl⟩
  set Z : Set D.Surf := (⋃ e, capOne D e (w e) (ε e))ᶜ with hZ
  have hZc : IsCompact Z :=
    (isOpen_iUnion fun e => capOne_open hD e (hg e)).isClosed_compl.isCompact
  have hex : ∀ p : Z, ∃ (a : D.A) (x : PlaneCoord) (r : ℝ), 0 < r ∧
      (closedBall x r ⊆ D.puncturedCore a) ∧
      (∀ y ∈ closedBall x r, ∀ e, (D.S.chart a).symm y ∉ capSupp D e (w e) (3 * w e / 4)) ∧
      (∀ f : PlaneCoord → ι → ℝ,
        (∀ i, Memℒp (fun y => f y i) 2 (volume.restrict (ball x r))) →
        ∃ u : PlaneCoord → ι → ℝ, (∀ i, Memℒp (fun y => u y i) 2 (volume.restrict (ball x r))) ∧
          (D.op a).WeakEquation (ball x r) u f ∧ ∀ i,
            (eLpNorm (fun y => u y i) 2 (volume.restrict (ball x r))).toReal ≤
              ∑ l, (eLpNorm (fun y => f y l) 2 (volume.restrict (ball x r))).toReal) ∧
      (p : D.Surf) ∈ (D.S.chart a).source ∧ D.S.chart a p = x := by
    intro p
    obtain ⟨a, ha, hc⟩ := D.S.core_cover (p : D.Surf)
    set U : Set PlaneCoord := D.S.core a ∩
      ((D.S.chart a).target ∩ (D.S.chart a).symm ⁻¹' Fᶜ) with hU
    have hUo : IsOpen U := (D.S.isOpen_core a).inter
      ((continuousOn_chart_symm D.S a).isOpen_inter_preimage (D.S.isOpen_target a)
        hFc.isOpen_compl)
    have hxU : D.S.chart a p ∈ U := by
      refine ⟨hc, (D.S.chart a).map_source ha, ?_⟩
      show (D.S.chart a).symm (D.S.chart a p) ∉ F
      rw [(D.S.chart a).left_inv ha]
      intro h
      obtain ⟨e, he⟩ := hFO _ h
      exact p.2 (mem_iUnion.2 ⟨e, he⟩)
    obtain ⟨r, hr, -, hsub, hsolve⟩ := local_solve (D := D.op a) hUo
      (ImplicitAtlas.Impl.Full.EL.CylindricalFredholm.Bounded.smoothElliptic_mono
        (hD.core_elliptic a) fun y hy => hy.2.1) hxU one_pos
    refine ⟨a, D.S.chart a p, r, hr, fun y hy => ?_, fun y hy e h => ?_, hsolve, ha, rfl⟩
    · refine ⟨(hsub hy).1, fun h => (hsub hy).2.2 ?_⟩
      obtain ⟨e, x, hx, hxy⟩ := mem_iUnion.1 h
      exact mem_iUnion.2 ⟨e, x, Or.inl hx, hxy⟩
    · exact (hsub hy).2.2 (mem_iUnion.2 ⟨e, h⟩)
  choose a x r hr hcore hav hsolve hsrc hx using hex
  set N : Z → Set D.Surf := fun p =>
    (D.S.chart (a p)).source ∩ D.S.chart (a p) ⁻¹' ball (x p) (r p / 4) with hN
  have hNo : ∀ p, IsOpen (N p) := fun p =>
    isOpen_chart_preimage D.S hD.openOverlaps hD.smoothAtlas _ _ isOpen_ball
  have hcov : Z ⊆ ⋃ p, N p := by
    intro q hq
    refine mem_iUnion.2 ⟨⟨q, hq⟩, hsrc _, ?_⟩
    show D.S.chart (a ⟨q, hq⟩) q ∈ ball (x ⟨q, hq⟩) (r ⟨q, hq⟩ / 4)
    rw [← hx ⟨q, hq⟩]
    exact mem_ball_self (by linarith [hr ⟨q, hq⟩])
  obtain ⟨t, ht⟩ := hZc.elim_finite_subcover N hNo hcov
  set en := t.equivFin.symm with hen
  refine ⟨t.card, fun j => a (en j), fun j => x (en j), fun j => r (en j), fun j => hr _,
    fun j => hcore _, fun j => hav _, fun j => hsolve _, fun p hp => ?_⟩
  have hpZ : p ∈ Z := fun h => by
    obtain ⟨e, he⟩ := mem_iUnion.1 h
    exact hp e he
  obtain ⟨q, hq⟩ := mem_iUnion.1 (ht hpZ)
  obtain ⟨hqt, hpq⟩ := mem_iUnion.1 hq
  refine ⟨t.equivFin ⟨q, hqt⟩, ?_⟩
  have e1 : en (t.equivFin ⟨q, hqt⟩) = ⟨q, hqt⟩ := t.equivFin.symm_apply_apply _
  show p ∈ (D.S.chart (a (en (t.equivFin ⟨q, hqt⟩)))).source ∧
    D.S.chart (a (en (t.equivFin ⟨q, hqt⟩))) p ∈
      ball (x (en (t.equivFin ⟨q, hqt⟩))) (r (en (t.equivFin ⟨q, hqt⟩)) / 4)
  rw [e1]
  exact hpq

/-! ### Discs covering a bounded piece of an end -/

theorem mid_balls (hD : D.Admissible k δb δm) (e : D.E) {w ε : ℝ} (hg : Gluing D e w ε) (T : ℝ) :
    ∃ (n : ℕ) (x : Fin n → PlaneCoord) (r : Fin n → ℝ),
      (∀ l, 0 < r l) ∧ (∀ l, r l ≤ 1 / 8) ∧ (∀ l, r l ≤ ε / 8) ∧
      (∀ l, closedBall (x l) (r l) ⊆ {y | w / 8 < (D.endData e).region.distance y}) ∧
      (∀ l, (D.endData e).region.distance (x l) ≤ w + ε / 4 →
        ∃ τ, BallChart D e (x l) (r l) τ ∧
          ball (x l) (r l) ⊆ (D.endData e).region.extCollarStrip w ε) ∧
      (∀ l, ∀ f : PlaneCoord → ι → ℝ,
        (∀ i, Memℒp (fun y => f y i) 2 (volume.restrict (ball (x l) (r l)))) →
        ∃ u : PlaneCoord → ι → ℝ,
          (∀ i, Memℒp (fun y => u y i) 2 (volume.restrict (ball (x l) (r l)))) ∧
          (D.endData e).op.WeakEquation (ball (x l) (r l)) u f ∧ ∀ i,
            (eLpNorm (fun y => u y i) 2 (volume.restrict (ball (x l) (r l)))).toReal ≤
              ∑ j, (eLpNorm (fun y => f y j) 2 (volume.restrict (ball (x l) (r l)))).toReal) ∧
      ∀ y, w / 4 ≤ (D.endData e).region.distance y → (D.endData e).region.distance y ≤ T + 1 →
        ∃ l, ∃ m : ℤ, y + (m : ℝ) • planeDir 0 ∈ ball (x l) (r l / 4) := by
  have hw := hg.w_pos
  have hε := hg.ε_pos
  set W : Set PlaneCoord := {y | (w / 4 ≤ (D.endData e).region.distance y ∧
    (D.endData e).region.distance y ≤ T + 1) ∧ 0 ≤ y 0 ∧ y 0 ≤ 1} with hW
  have hWc : IsCompact W := band_compact e _ _
  have dc := (contDiff_distance (D := D) e).continuous
  set U : Set PlaneCoord := {y | w / 8 < (D.endData e).region.distance y} with hU
  have hUo : IsOpen U := isOpen_lt continuous_const dc
  have hUs : U ⊆ (D.endData e).region.strip := by
    intro y hy
    rw [strip_eq]
    exact lt_trans (by linarith : (0:ℝ) < w / 8) hy
  have hell : (D.endData e).op.SmoothEllipticOn U :=
    ImplicitAtlas.Impl.Full.EL.CylindricalFredholm.Bounded.smoothElliptic_mono
      (ImplicitAtlas.Impl.Full.EL.CylindricalFredholm.Bounded.end_smooth hD e) hUs
  have hex : ∀ p : W, ∃ r : ℝ, 0 < r ∧ r ≤ 1 / 8 ∧ r ≤ ε / 8 ∧ closedBall (p : PlaneCoord) r ⊆ U ∧
      ((D.endData e).region.distance p ≤ w + ε / 4 →
        ∃ τ, BallChart D e p r τ ∧ ball (p : PlaneCoord) r ⊆ (D.endData e).region.extCollarStrip w ε) ∧
      (∀ f : PlaneCoord → ι → ℝ,
        (∀ i, Memℒp (fun y => f y i) 2 (volume.restrict (ball (p : PlaneCoord) r))) →
        ∃ u : PlaneCoord → ι → ℝ,
          (∀ i, Memℒp (fun y => u y i) 2 (volume.restrict (ball (p : PlaneCoord) r))) ∧
          (D.endData e).op.WeakEquation (ball (p : PlaneCoord) r) u f ∧ ∀ i,
            (eLpNorm (fun y => u y i) 2 (volume.restrict (ball (p : PlaneCoord) r))).toReal ≤
              ∑ j, (eLpNorm (fun y => f y j) 2
                (volume.restrict (ball (p : PlaneCoord) r))).toReal) := by
    intro p
    have hpU : (p : PlaneCoord) ∈ U :=
      lt_of_lt_of_le (by linarith : w / 8 < w / 4) p.2.1.1
    have hch : ∃ r₁ : ℝ, 0 < r₁ ∧ ∃ τ : PlaneCoord → PlaneCoord,
        (D.endData e).region.distance p ≤ w + ε / 4 → ∀ r ≤ r₁, BallChart D e p r τ ∧
          ball (p : PlaneCoord) r ⊆ (D.endData e).region.extCollarStrip w ε := by
      by_cases h : (D.endData e).region.distance p ≤ w + ε / 4
      · have hpe : (p : PlaneCoord) ∈ (D.endData e).region.extCollarStrip w ε :=
          ⟨lt_of_lt_of_le (by linarith : -ε < w / 4) p.2.1.1, by linarith⟩
        obtain ⟨r₁, hr₁, τ, h1⟩ := exists_ballChart e hg hpe
        exact ⟨r₁, hr₁, τ, fun _ => h1⟩
      · exact ⟨1, one_pos, id, fun h' => absurd h' h⟩
    obtain ⟨r₁, hr₁, τ, h1⟩ := hch
    have hR : 0 < min (min (1 / 8 : ℝ) (ε / 8)) r₁ :=
      lt_min (lt_min (by norm_num) (by linarith)) hr₁
    obtain ⟨r, hr, hrR, hsub, hsolve⟩ := local_solve (D := (D.endData e).op) hUo hell hpU hR
    have h2 := hrR.trans (min_le_left _ _)
    refine ⟨r, hr, h2.trans (min_le_left _ _), h2.trans (min_le_right _ _), hsub, fun h => ?_,
      hsolve⟩
    exact ⟨τ, h1 h r (hrR.trans (min_le_right _ _))⟩
  choose r hr h8 hε8 hsub hbc hsolve using hex
  have hcov : W ⊆ ⋃ p : W, ball (p : PlaneCoord) (r p / 4) := fun q hq =>
    mem_iUnion.2 ⟨⟨q, hq⟩, mem_ball_self (by linarith [hr ⟨q, hq⟩])⟩
  obtain ⟨t, ht⟩ := hWc.elim_finite_subcover _ (fun _ => isOpen_ball) hcov
  set en := t.equivFin.symm with hen
  refine ⟨t.card, fun l => (en l : W), fun l => r (en l), fun l => hr _, fun l => h8 _,
    fun l => hε8 _, fun l => hsub _, fun l => hbc _, fun l => hsolve _, fun y h1 h2 => ?_⟩
  have hfy : fold y ∈ W := by
    refine ⟨?_, fold_coord y⟩
    rw [fold_distance]
    exact ⟨h1, h2⟩
  obtain ⟨q, hq⟩ := mem_iUnion.1 (ht hfy)
  obtain ⟨hqt, hyq⟩ := mem_iUnion.1 hq
  refine ⟨t.equivFin ⟨q, hqt⟩, -⌊y 0⌋, ?_⟩
  have e1 : en (t.equivFin ⟨q, hqt⟩) = ⟨q, hqt⟩ := t.equivFin.symm_apply_apply _
  show y + ((-⌊y 0⌋ : ℤ) : ℝ) • planeDir 0 ∈
    ball ((en (t.equivFin ⟨q, hqt⟩) : W) : PlaneCoord) (r (en (t.equivFin ⟨q, hqt⟩)) / 4)
  rw [e1, ← fold_eq]
  exact hyq

end ImplicitAtlas.Impl.Full.EL.CylindricalFredholm.Cokernel
end
