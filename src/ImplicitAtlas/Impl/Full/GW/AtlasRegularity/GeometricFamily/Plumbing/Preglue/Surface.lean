import ImplicitAtlas.Impl.Full.GW.AtlasRegularity.GeometricFamily.Plumbing.Preglue.Local

/-! The neck formula on the product coordinates of a plumbing annulus, and two
facts about a normalization: it is open at regular points, and near the node
each of its lifts sees only one coordinate axis. -/
noncomputable section
open scoped Manifold ContDiff Topology
open Set Filter
open ImplicitAtlas.Full ImplicitAtlas.Full.GW ImplicitAtlas.Full.GW.AtlasFamily
open ImplicitAtlas.Full.AN ImplicitAtlas.Full.EL ImplicitAtlas.Full.DM

namespace ImplicitAtlas.Impl.Full.GW.AtlasRegularity.GeometricFamily.Plumbing.Preglue.Basic

set_option maxHeartbeats 1000000

theorem contDiff_inc (b : Bool) : ContDiff ℝ ∞ (inc b) := by
  cases b
  · exact contDiff_const.prod contDiff_id
  · exact contDiff_id.prod contDiff_const

section Neck
variable {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V]

/-- The pregluing of the two branch functions, written on both coordinates. -/
def necked (a : ℂ) (L : Bool → ℂ → V) (w : ℂ × ℂ) : V :=
  if a = 0 then L true w.1 + L false w.2
  else Real.smoothTransition (length a - -Real.log ‖w.1‖) • L true w.1 +
    Real.smoothTransition (length a - -Real.log ‖w.2‖) • L false w.2

variable (L : Bool → ℂ → V) (h0 : ∀ b, L b 0 = 0)
include h0

theorem necked_origin (a : ℂ) : necked a L 0 = 0 := by
  simp [necked, h0]

theorem necked_zero_inc (b : Bool) (t : ℂ) : necked 0 L (inc b t) = L b t := by
  cases b <;> simp [necked, inc, h0]

theorem log_add_of_mul {a : ℂ} (ha : a ≠ 0) {w : ℂ × ℂ} (hw : w.1 * w.2 = a) :
    -Real.log ‖w.1‖ + -Real.log ‖w.2‖ = 6 * length a := by
  obtain ⟨h1, h2⟩ := mul_ne_zero_iff.mp (hw.symm ▸ ha)
  have h : Real.log ‖a‖ = Real.log ‖w.1‖ + Real.log ‖w.2‖ := by
    rw [← hw, norm_mul, Real.log_mul (norm_ne_zero_iff.mpr h1) (norm_ne_zero_iff.mpr h2)]
  unfold length
  linarith

theorem necked_branch (a : ℂ) (hlen : a ≠ 0 → 4 < length a) (w : ℂ × ℂ) (hw : w.1 * w.2 = a) :
    ∃ b, ∃ τ ∈ Icc (0:ℝ) 1, necked a L w = τ • L b (cmp b w) := by
  by_cases ha : a = 0
  · rcases mul_eq_zero.mp (hw.trans ha) with h | h
    · refine ⟨false, 1, ⟨zero_le_one, le_rfl⟩, ?_⟩
      simp [necked, ha, cmp, h, h0]
    · refine ⟨true, 1, ⟨zero_le_one, le_rfl⟩, ?_⟩
      simp [necked, ha, cmp, h, h0]
  · have hs := log_add_of_mul L h0 ha hw
    have : length a - -Real.log ‖w.1‖ ≤ 0 ∨ length a - -Real.log ‖w.2‖ ≤ 0 := by
      by_contra h
      push_neg at h
      linarith [hlen ha, h.1, h.2]
    rcases this with h | h
    · refine ⟨false, _, ⟨Real.smoothTransition.nonneg (length a - -Real.log ‖w.2‖),
        Real.smoothTransition.le_one _⟩, ?_⟩
      simp only [necked, if_neg ha]
      rw [Real.smoothTransition.zero_of_nonpos h, zero_smul, zero_add]
      rfl
    · refine ⟨true, _, ⟨Real.smoothTransition.nonneg (length a - -Real.log ‖w.1‖),
        Real.smoothTransition.le_one _⟩, ?_⟩
      simp only [necked, if_neg ha]
      rw [Real.smoothTransition.zero_of_nonpos h, zero_smul, add_zero]
      rfl

theorem necked_strong (a : ℂ) (hlen : a ≠ 0 → 4 < length a) (w : ℂ × ℂ) (hw : w.1 * w.2 = a)
    (b : Bool) (hne : cmp b w ≠ 0) (hs : -Real.log ‖cmp b w‖ < 1) :
    necked a L w = L b (cmp b w) := by
  by_cases ha : a = 0
  · have hz : cmp (!b) w = 0 := by
      cases b
      · exact (mul_eq_zero.mp (hw.trans ha)).resolve_right hne
      · exact (mul_eq_zero.mp (hw.trans ha)).resolve_left hne
    have e : w = inc b (cmp b w) := (inc_cmp hz).symm
    conv_lhs => rw [e, ha]
    exact necked_zero_inc L h0 b _
  · have hl := hlen ha
    have h2 := log_add_of_mul L h0 ha hw
    cases b
    · change -Real.log ‖w.2‖ < 1 at hs
      change necked a L w = L false w.2
      simp only [necked, if_neg ha]
      rw [Real.smoothTransition.one_of_one_le (x := length a - -Real.log ‖w.2‖) (by linarith),
        Real.smoothTransition.zero_of_nonpos (x := length a - -Real.log ‖w.1‖) (by linarith),
        zero_smul, one_smul, zero_add]
    · change -Real.log ‖w.1‖ < 1 at hs
      change necked a L w = L true w.1
      simp only [necked, if_neg ha]
      rw [Real.smoothTransition.one_of_one_le (x := length a - -Real.log ‖w.1‖) (by linarith),
        Real.smoothTransition.zero_of_nonpos (x := length a - -Real.log ‖w.2‖) (by linarith),
        zero_smul, one_smul, add_zero]

omit h0 in
theorem necked_contDiffAt (hL : ∀ b, ContDiffOn ℝ ∞ (L b) (Metric.ball 0 2)) (a : ℂ)
    (w : ℂ × ℂ) (h1 : ‖w.1‖ < 2) (h2 : ‖w.2‖ < 2) (hne : a ≠ 0 → w.1 ≠ 0 ∧ w.2 ≠ 0) :
    ContDiffAt ℝ ∞ (necked a L) w := by
  have hL1 : ContDiffAt ℝ ∞ (fun w : ℂ × ℂ => L true w.1) w :=
    ContDiffAt.comp w ((hL true).contDiffAt
      (Metric.isOpen_ball.mem_nhds (mem_ball_zero_iff.mpr h1))) contDiffAt_fst
  have hL2 : ContDiffAt ℝ ∞ (fun w : ℂ × ℂ => L false w.2) w :=
    ContDiffAt.comp w ((hL false).contDiffAt
      (Metric.isOpen_ball.mem_nhds (mem_ball_zero_iff.mpr h2))) contDiffAt_snd
  by_cases ha : a = 0
  · have e : necked a L = fun w => L true w.1 + L false w.2 := by
      funext w; simp [necked, ha]
    rw [e]
    exact hL1.add hL2
  · have e : necked a L = fun w => Real.smoothTransition (length a - -Real.log ‖w.1‖) • L true w.1 +
        Real.smoothTransition (length a - -Real.log ‖w.2‖) • L false w.2 := by
      funext w; simp [necked, ha]
    rw [e]
    have c1 : ContDiffAt ℝ ∞ (fun w : ℂ × ℂ => length a - -Real.log ‖w.1‖) w :=
      contDiffAt_const.sub ((contDiffAt_fst.norm ℝ (hne ha).1).log
        (norm_ne_zero_iff.mpr (hne ha).1)).neg
    have c2 : ContDiffAt ℝ ∞ (fun w : ℂ × ℂ => length a - -Real.log ‖w.2‖) w :=
      contDiffAt_const.sub ((contDiffAt_snd.norm ℝ (hne ha).2).log
        (norm_ne_zero_iff.mpr (hne ha).2)).neg
    exact (((Real.smoothTransition.contDiff.contDiffAt).comp w c1).smul hL1).add
      (((Real.smoothTransition.contDiff.contDiffAt).comp w c2).smul hL2)

omit h0 in
theorem necked_collar {a : ℂ} (ha : a ≠ 0) (b : Bool) (y : PlaneCoord) :
    necked a L (box a b y) =
      Real.smoothTransition (length a - y 1) • L b (disc y) +
        Real.smoothTransition (length a - (6 * length a - y 1)) • L (!b) (a / disc y) := by
  have h1 : -Real.log ‖disc y‖ = y 1 := by rw [norm_disc, Real.log_exp, neg_neg]
  have h2 : -Real.log ‖a / disc y‖ = 6 * length a - y 1 := by
    rw [norm_div, Real.log_div (norm_ne_zero_iff.mpr ha) (norm_ne_zero_iff.mpr (disc_ne y)),
      norm_disc, Real.log_exp]
    unfold length
    ring
  cases b
  · simp only [necked, if_neg ha, box, Bool.false_eq_true, if_false, h1, h2, Bool.not_false]
    exact add_comm _ _
  · simp only [necked, if_neg ha, box, if_true, h1, h2, Bool.not_true]
end Neck

theorem box_eq {a : ℂ} {b : Bool} {w : ℂ × ℂ} {y : PlaneCoord} (hw : w.1 * w.2 = a)
    (hy : disc y = cmp b w) : box a b y = w := by
  have hd := disc_ne y
  cases b
  · change disc y = w.2 at hy
    change (a / disc y, disc y) = w
    rw [← hw, ← hy, mul_div_cancel_right₀ _ hd, hy]
  · change disc y = w.1 at hy
    change (disc y, a / disc y) = w
    rw [← hw, ← hy, mul_div_cancel_left₀ _ hd, hy]

theorem box_mem {a : ℂ} (b : Bool) {y : PlaneCoord} (hy : valid a (y 1)) :
    box a b y ∈ ann a (5/4) := by
  have hd := disc_ne y
  have h1 : ‖disc y‖ < 5/4 := by
    rw [norm_disc]
    have : Real.exp (-(y 1)) ≤ 1 := Real.exp_le_one_iff.mpr (by linarith [hy.1])
    linarith
  have h2 : ‖a / disc y‖ < 5/4 := by
    by_cases ha : a = 0
    · simp only [ha, zero_div, norm_zero]; norm_num
    · have h : y 1 ≤ 6 * length a := hy.2.resolve_left ha
      have h3 : ‖a‖ ≤ Real.exp (-(y 1)) := by
        rw [← Real.log_le_iff_le_exp (norm_pos_iff.mpr ha)]
        unfold length at h
        linarith
      have h4 : ‖a / disc y‖ ≤ 1 := by
        rw [norm_div, norm_disc, div_le_one (Real.exp_pos _)]
        exact h3
      linarith
  cases b
  · exact ⟨div_mul_cancel₀ a hd, h2, h1⟩
  · exact ⟨mul_div_cancel₀ a hd, h1, h2⟩

theorem ann_mono {a : ℂ} {r s : ℝ} (h : r ≤ s) {w : ℂ × ℂ} (hw : w ∈ ann a r) : w ∈ ann a s :=
  ⟨hw.1, lt_of_lt_of_le hw.2.1 h, lt_of_lt_of_le hw.2.2 h⟩

theorem cmp_norm_lt {a : ℂ} {r : ℝ} {w : ℂ × ℂ} (hw : w ∈ ann a r) (b : Bool) :
    ‖cmp b w‖ < r := by
  cases b
  · exact hw.2.2
  · exact hw.2.1

theorem plane_eta (y : PlaneCoord) : plane (y 1) (y 0) = y := by
  ext i
  fin_cases i <;> rfl

/-- A surjection from a compact space is open at a point with a single lift. -/
theorem image_mem_nhds_of_unique {K F : Type} [TopologicalSpace K] [CompactSpace K]
    [TopologicalSpace F] [T2Space F] {f : K → F} (hf : Continuous f)
    (hs : Function.Surjective f) {x : K} (hu : ∀ z, f z = f x → z = x) {U : Set K}
    (hU : U ∈ 𝓝 x) : f '' U ∈ 𝓝 (f x) := by
  obtain ⟨W, hWU, hW, hxW⟩ := mem_nhds_iff.mp hU
  have hc : IsClosed (f '' Wᶜ) := (hW.isClosed_compl.isCompact.image hf).isClosed
  have hx : f x ∉ f '' Wᶜ := by
    rintro ⟨z, hz, h⟩
    exact hz (hu z h ▸ hxW)
  filter_upwards [hc.isOpen_compl.mem_nhds hx] with p hp
  obtain ⟨z, rfl⟩ := hs p
  exact ⟨z, hWU (by_contra fun h => hp ⟨z, h, rfl⟩), rfl⟩

/-- Every point of the two axes has a lift near which only its own axis is
seen. At the node this uses compactness and a connected punctured disk. -/
theorem one_axis {K F : Type} [TopologicalSpace K] [CompactSpace K] [T2Space K]
    [ChartedSpace ℂ K] [TopologicalSpace F] [T2Space F]
    (ν : K → F) (hν : Continuous ν) (hsurj : Function.Surjective ν)
    (P : ℂ × ℂ → F) (g : F → ℂ × ℂ) (hQ : IsOpen (P '' ann 0 2))
    (hg : ContinuousOn g (P '' ann 0 2)) (hgP : ∀ w ∈ ann 0 2, g (P w) = w)
    (hP : ContinuousOn P (ann 0 2)) (hfib : (ν ⁻¹' {P 0}).Finite)
    (b : Bool) (t : ℂ) (ht : ‖t‖ < 2) :
    ∃ ζ, ν ζ = P (inc b t) ∧ ∀ᶠ z in 𝓝 ζ, cmp (!b) (g (ν z)) = 0 := by
  set O : Set K := ν ⁻¹' (P '' ann 0 2) with hOdef
  have hO : IsOpen O := hQ.preimage hν
  have hgν : ContinuousOn (fun z => g (ν z)) O := hg.comp hν.continuousOn (fun _ h => h)
  have hprod : ∀ z ∈ O, (g (ν z)).1 * (g (ν z)).2 = 0 := by
    rintro z ⟨w, hw, e⟩
    rw [← e, hgP w hw]
    exact hw.1
  have hback : ∀ z ∈ O, P (g (ν z)) = ν z := by
    rintro z ⟨w, hw, e⟩
    rw [← e, hgP w hw]
  have hother : ∀ z ∈ O, cmp b (g (ν z)) ≠ 0 → cmp (!b) (g (ν z)) = 0 := by
    intro z hz h
    cases b
    · exact (mul_eq_zero.mp (hprod z hz)).resolve_right h
    · exact (mul_eq_zero.mp (hprod z hz)).resolve_left h
  by_cases ht0 : t = 0
  swap
  · obtain ⟨ζ, hζ⟩ := hsurj (P (inc b t))
    have hm : inc b t ∈ ann 0 2 := inc_mem ht
    have hζO : ζ ∈ O := ⟨_, hm, hζ.symm⟩
    refine ⟨ζ, hζ, ?_⟩
    have h1 : cmp b (g (ν ζ)) ≠ 0 := by rw [hζ, hgP _ hm, cmp_inc]; exact ht0
    have h2 : ContinuousAt (fun z => cmp b (g (ν z))) ζ :=
      (contDiff_cmp b).continuous.continuousAt.comp (hgν.continuousAt (hO.mem_nhds hζO))
    filter_upwards [h2.eventually_ne h1, hO.mem_nhds hζO] with z hz hzO
    exact hother z hzO hz
  · subst ht0
    rw [inc_zero]
    set s : ℕ → ℂ := fun n => ((1 / ((n:ℝ) + 1) : ℝ) : ℂ) with hs
    have hsn : ∀ n, ‖s n‖ < 2 := by
      intro n
      have h1 : 1 / ((n:ℝ) + 1) ≤ 1 := by
        rw [div_le_one (by positivity)]
        have : (0:ℝ) ≤ n := Nat.cast_nonneg n
        linarith
      simp only [hs, Complex.norm_real, Real.norm_of_nonneg
        (show (0:ℝ) ≤ 1 / ((n:ℝ) + 1) by positivity)]
      linarith
    have hsne : ∀ n, s n ≠ 0 := by
      intro n
      have h : (0:ℝ) < 1 / ((n:ℝ) + 1) := by positivity
      simp only [hs]
      exact_mod_cast h.ne'
    have hs0 : Tendsto s atTop (𝓝 0) := by
      have h : Tendsto (fun n : ℕ => (1 / ((n:ℝ) + 1) : ℝ)) atTop (𝓝 0) :=
        tendsto_one_div_add_atTop_nhds_zero_nat
      have := (Complex.continuous_ofReal.tendsto 0).comp h
      simpa [Function.comp_def, hs] using this
    choose z hz using fun n => hsurj (P (inc b (s n)))
    set 𝒰 : Ultrafilter ℕ := Ultrafilter.of atTop with h𝒰
    have h𝒰le : (𝒰 : Filter ℕ) ≤ atTop := Ultrafilter.of_le atTop
    obtain ⟨ζ, _, hζ⟩ := isCompact_univ.ultrafilter_le_nhds (Ultrafilter.map z 𝒰) (by simp)
    have hz𝒰 : Tendsto z 𝒰 (𝓝 ζ) := hζ
    have h00 : (0 : ℂ × ℂ) ∈ ann 0 2 := by
      rw [← inc_zero b]; exact inc_mem (by simp)
    have hlim : Tendsto (fun n => P (inc b (s n))) atTop (𝓝 (P 0)) := by
      have h1 : Tendsto (fun n => inc b (s n)) atTop (𝓝[ann 0 2] 0) := by
        refine tendsto_nhdsWithin_iff.mpr ⟨?_, Eventually.of_forall fun n => inc_mem (hsn n)⟩
        have := ((contDiff_inc b).continuous.tendsto 0).comp hs0
        rwa [inc_zero] at this
      exact (hP 0 h00).tendsto.comp h1
    have hνζ : ν ζ = P 0 := by
      have h1 : Tendsto (fun n => ν (z n)) 𝒰 (𝓝 (ν ζ)) := (hν.tendsto ζ).comp hz𝒰
      have h2 : Tendsto (fun n => ν (z n)) 𝒰 (𝓝 (P 0)) := by
        have : (fun n => ν (z n)) = fun n => P (inc b (s n)) := funext hz
        rw [this]
        exact hlim.mono_left h𝒰le
      exact tendsto_nhds_unique h1 h2
    have hζO : ζ ∈ O := ⟨0, h00, hνζ.symm⟩
    have hgζ : g (ν ζ) = 0 := by rw [hνζ, hgP 0 h00]
    refine ⟨ζ, hνζ, ?_⟩
    set e := chartAt ℂ ζ with he
    set O' : Set K := O ∩ (ν ⁻¹' {P 0} \ {ζ})ᶜ with hO'def
    have hO' : IsOpen O' := hO.inter (hfib.diff.isClosed.isOpen_compl)
    have hζO' : ζ ∈ O' := ⟨hζO, fun h => h.2 rfl⟩
    have hsrc : ζ ∈ e.source := mem_chart_source ℂ ζ
    have htar : e ζ ∈ e.target := e.map_source hsrc
    have hnb : e.target ∩ e.symm ⁻¹' O' ∈ 𝓝 (e ζ) := by
      refine (e.isOpen_inter_preimage_symm hO').mem_nhds ⟨htar, ?_⟩
      change e.symm (e ζ) ∈ O'
      rw [e.left_inv hsrc]
      exact hζO'
    obtain ⟨r, hr, hball⟩ := Metric.mem_nhds_iff.mp hnb
    set C : Set K := e.symm '' (Metric.ball (e ζ) r \ {e ζ}) with hC
    have hCc : IsPreconnected C :=
      (punctured_connected (e ζ) hr).image _
        (e.continuousOn_symm.mono (fun x hx => (hball hx.1).1))
    have hCO : ∀ x ∈ C, x ∈ O ∧ g (ν x) ≠ 0 := by
      rintro x ⟨y, hy, rfl⟩
      have h1 := hball hy.1
      have h2 : e.symm y ∈ O' := h1.2
      refine ⟨h2.1, fun h => ?_⟩
      have h3 : ν (e.symm y) = P 0 := by
        rw [← hback _ h2.1, h]
      have h4 : e.symm y ≠ ζ := by
        intro h5
        apply hy.2
        rw [mem_singleton_iff, ← h5, e.right_inv h1.1]
      exact h2.2 ⟨h3, h4⟩
    set Ab : Bool → Set K := fun c => O ∩ (fun x => cmp c (g (ν x))) ⁻¹' {0}ᶜ with hAb
    have hAo : ∀ c, IsOpen (Ab c) := fun c =>
      ((contDiff_cmp c).continuous.comp_continuousOn hgν).isOpen_inter_preimage hO
        isOpen_compl_singleton
    have hAd : Disjoint (Ab b) (Ab (!b)) := by
      rw [Set.disjoint_left]
      rintro x ⟨hx, h1⟩ ⟨_, h2⟩
      exact h2 (hother x hx h1)
    have hCsub : C ⊆ Ab b ∪ Ab (!b) := by
      intro x hx
      obtain ⟨hxO, hne⟩ := hCO x hx
      by_cases h1 : cmp b (g (ν x)) = 0
      · refine Or.inr ⟨hxO, fun h2 => hne ?_⟩
        cases b
        · exact Prod.ext h2 h1
        · exact Prod.ext h1 h2
      · exact Or.inl ⟨hxO, h1⟩
    have hW : e.symm '' Metric.ball (e ζ) r ∈ 𝓝 ζ := by
      have h1 : IsOpen (e.symm '' Metric.ball (e ζ) r) :=
        e.symm.isOpen_image_of_subset_source Metric.isOpen_ball (fun x hx => (hball hx).1)
      exact h1.mem_nhds ⟨e ζ, Metric.mem_ball_self hr, e.left_inv hsrc⟩
    have hWC : ∀ x ∈ e.symm '' Metric.ball (e ζ) r, x ≠ ζ → x ∈ C := by
      rintro x ⟨y, hy, rfl⟩ hne
      refine ⟨y, ⟨hy, fun h => hne ?_⟩, rfl⟩
      rw [mem_singleton_iff] at h
      rw [h, e.left_inv hsrc]
    have hCb : C ⊆ Ab b := by
      refine (hCc.subset_or_subset (hAo b) (hAo (!b)) hAd hCsub).resolve_right ?_
      intro hsub
      obtain ⟨n, hn⟩ := (hz𝒰.eventually hW).exists
      have hgz : g (ν (z n)) = inc b (s n) := by rw [hz n, hgP _ (inc_mem (hsn n))]
      have hne : z n ≠ ζ := by
        intro h
        rw [h, hgζ] at hgz
        exact hsne n (by rw [← cmp_inc b (s n), ← hgz]; cases b <;> rfl)
      have h1 := hsub (hWC _ hn hne)
      apply h1.2
      change cmp (!b) (g (ν (z n))) = 0
      rw [hgz, cmp_not_inc]
    filter_upwards [hW] with x hx
    by_cases hxz : x = ζ
    · rw [hxz, hgζ]
      cases b <;> rfl
    · have h1 := hCb (hWC x hx hxz)
      exact hother x h1.1 h1.2

end ImplicitAtlas.Impl.Full.GW.AtlasRegularity.GeometricFamily.Plumbing.Preglue.Basic
