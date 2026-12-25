import Mathlib

/-!
# The parameter interval of a rigid broken line

A monotone curve from `(0, 0)` to `(1, 1)` in the square, described by the relation
`s·b·(1-w) = (1-s)·w·(1-b)`, depending on a parameter `b ∈ [0, 1]`.  For `0 < b < 1` it is the
graph of a translation in logit coordinates; for `b = 0, 1` it is a corner of the square.
-/

noncomputable section
open Set Filter Topology
open scoped NNReal

namespace ImplicitAtlas.Impl.Full.MC.BrokenPairAtlas.Product

def logit (s : ℝ) : ℝ := Real.log s - Real.log (1 - s)

def lg (t : ℝ) : ℝ := Real.exp t / (1 + Real.exp t)

theorem one_add_exp_pos (t : ℝ) : 0 < 1 + Real.exp t := by
  have := Real.exp_pos t
  linarith

theorem lg_pos (t : ℝ) : 0 < lg t := div_pos (Real.exp_pos t) (one_add_exp_pos t)

theorem lg_lt_one (t : ℝ) : lg t < 1 := by
  unfold lg
  rw [div_lt_one (one_add_exp_pos t)]
  linarith

theorem one_sub_lg (t : ℝ) : 1 - lg t = 1 / (1 + Real.exp t) := by
  unfold lg
  have := (one_add_exp_pos t).ne'
  field_simp

theorem logit_lg (t : ℝ) : logit (lg t) = t := by
  have h := (one_add_exp_pos t).ne'
  have e := (Real.exp_pos t).ne'
  rw [logit, one_sub_lg]
  unfold lg
  rw [Real.log_div e h, Real.log_div one_ne_zero h, Real.log_one, Real.log_exp]
  ring

theorem exp_logit {s : ℝ} (h0 : 0 < s) (h1 : s < 1) : Real.exp (logit s) = s / (1 - s) := by
  rw [logit, Real.exp_sub, Real.exp_log h0, Real.exp_log (by linarith)]

theorem lg_logit {s : ℝ} (h0 : 0 < s) (h1 : s < 1) : lg (logit s) = s := by
  have h : (1 - s) ≠ 0 := by linarith
  unfold lg
  rw [exp_logit h0 h1]
  field_simp

/-- A line with limits at both ends extends to the closed unit interval. -/
theorem compactify {Y : Type} [TopologicalSpace Y] [T2Space Y] [RegularSpace Y] (g : ℝ → Y)
    (hg : Continuous g) {a b : Y} (ha : Tendsto g atBot (𝓝 a)) (hb : Tendsto g atTop (𝓝 b)) :
    ∃ G : unitInterval → Y, Continuous G ∧ (∀ s : unitInterval, (s : ℝ) = 0 → G s = a) ∧
      (∀ s : unitInterval, (s : ℝ) = 1 → G s = b) ∧
      ∀ s : unitInterval, 0 < (s : ℝ) → (s : ℝ) < 1 → G s = g (logit s) := by
  have hc : ContinuousOn (fun s => g (logit s)) (Ioo (0 : ℝ) 1) := by
    refine hg.comp_continuousOn (ContinuousOn.sub ?_ ?_)
    · exact Real.continuousOn_log.mono fun s hs => (ne_of_gt hs.1)
    · refine Real.continuousOn_log.comp (continuousOn_const.sub continuousOn_id) fun s hs => ?_
      have : (0 : ℝ) < 1 - s := by linarith [hs.2]
      exact ne_of_gt this
  have hlog0 : Tendsto Real.log (𝓝[>] (0 : ℝ)) atBot :=
    Real.tendsto_log_nhdsWithin_zero.mono_left
      (nhdsWithin_mono _ fun s (hs : 0 < s) => ne_of_gt hs)
  have hsub1 : Tendsto (fun s : ℝ => Real.log (1 - s)) (𝓝 0) (𝓝 0) := by
    have h : ContinuousAt (fun s : ℝ => Real.log (1 - s)) 0 :=
      (continuousAt_const.sub continuousAt_id).log (by norm_num)
    simpa using h.tendsto
  have hleft : Tendsto logit (𝓝[>] (0 : ℝ)) atBot := by
    have h := hlog0.atBot_add ((hsub1.mono_left nhdsWithin_le_nhds).neg)
    refine h.congr fun s => ?_
    unfold logit
    ring
  have hright : Tendsto logit (𝓝[<] (1 : ℝ)) atTop := by
    have h1 : Tendsto (fun s : ℝ => 1 - s) (𝓝[<] (1 : ℝ)) (𝓝[>] (0 : ℝ)) := by
      refine tendsto_nhdsWithin_iff.2 ⟨?_, ?_⟩
      · have h : Tendsto (fun s : ℝ => 1 - s) (𝓝 1) (𝓝 (1 - 1)) :=
          tendsto_const_nhds.sub tendsto_id
        rw [sub_self] at h
        exact h.mono_left nhdsWithin_le_nhds
      · filter_upwards [self_mem_nhdsWithin] with s (hs : s < 1)
        show 0 < 1 - s
        linarith
    have h2 : Tendsto (fun s : ℝ => -Real.log (1 - s)) (𝓝[<] (1 : ℝ)) atTop :=
      tendsto_neg_atBot_atTop.comp (hlog0.comp h1)
    have h3 : Tendsto Real.log (𝓝[<] (1 : ℝ)) (𝓝 0) := by
      have h := (Real.continuousAt_log (one_ne_zero)).tendsto
      rw [Real.log_one] at h
      exact h.mono_left nhdsWithin_le_nhds
    refine (h3.add_atTop h2).congr fun s => ?_
    unfold logit
    ring
  set G0 := extendFrom (Ioo (0 : ℝ) 1) (fun s => g (logit s)) with hG0
  have hlim0 : Tendsto (fun s => g (logit s)) (𝓝[>] (0 : ℝ)) (𝓝 a) := ha.comp hleft
  have hlim1 : Tendsto (fun s => g (logit s)) (𝓝[<] (1 : ℝ)) (𝓝 b) := hb.comp hright
  have hcont : ContinuousOn G0 (Icc (0 : ℝ) 1) :=
    continuousOn_Icc_extendFrom_Ioo zero_ne_one hc hlim0 hlim1
  refine ⟨fun s => G0 s, continuousOn_iff_continuous_restrict.1 hcont, ?_, ?_, ?_⟩
  · intro s hs
    show G0 s = a
    rw [hs]
    exact eq_lim_at_left_extendFrom_Ioo zero_lt_one hlim0
  · intro s hs
    show G0 s = b
    rw [hs]
    exact eq_lim_at_right_extendFrom_Ioo zero_lt_one hlim1
  · intro s h0 h1
    exact extendFrom_extends hc s ⟨h0, h1⟩

/-- The relation cutting out the curve with parameter `b`. -/
def Rel (b s w : unitInterval) : Prop :=
  (s : ℝ) * b * (1 - (w : ℝ)) = (1 - (s : ℝ)) * w * (1 - (b : ℝ))

theorem isClosed_rel :
    IsClosed {z : unitInterval × unitInterval × unitInterval | Rel z.1 z.2.1 z.2.2} := by
  have c1 : Continuous fun z : unitInterval × unitInterval × unitInterval => (z.1 : ℝ) :=
    continuous_subtype_val.comp continuous_fst
  have c2 : Continuous fun z : unitInterval × unitInterval × unitInterval => (z.2.1 : ℝ) :=
    continuous_subtype_val.comp (continuous_fst.comp continuous_snd)
  have c3 : Continuous fun z : unitInterval × unitInterval × unitInterval => (z.2.2 : ℝ) :=
    continuous_subtype_val.comp (continuous_snd.comp continuous_snd)
  exact isClosed_eq ((c2.mul c1).mul (continuous_const.sub c3))
    (((continuous_const.sub c2).mul c3).mul (continuous_const.sub c1))

/-- Solutions of the relation can be followed continuously in the parameter. -/
theorem rel_lift (b0 s0 w0 : unitInterval) (h : Rel b0 s0 w0) :
    ∃ g : unitInterval → unitInterval × unitInterval, ContinuousAt g b0 ∧ g b0 = (s0, w0) ∧
      ∀ᶠ b in 𝓝 b0, Rel b (g b).1 (g b).2 := by
  unfold Rel at h
  have hb0 := b0.2.1
  have hb1 := b0.2.2
  have hs0 := s0.2.1
  have hs1 := s0.2.2
  have hw0 := w0.2.1
  have hw1 := w0.2.2
  have cv : Continuous fun b : unitInterval => (b : ℝ) := continuous_subtype_val
  have cp : Continuous (projIcc (0 : ℝ) 1 zero_le_one) := continuous_projIcc
  have hproj : ∀ (y : ℝ) (z : unitInterval), y = z → projIcc (0 : ℝ) 1 zero_le_one y = z := by
    intro y z e
    subst e
    exact projIcc_val zero_le_one z
  have hmem : ∀ y : ℝ, 0 ≤ y → y ≤ 1 → ((projIcc (0 : ℝ) 1 zero_le_one y : unitInterval) : ℝ) = y := by
    intro y h1 h2
    rw [projIcc_of_mem zero_le_one ⟨h1, h2⟩]
  by_cases h1 : (s0 : ℝ) * b0 + (1 - s0) * (1 - b0) ≠ 0
  · let D : unitInterval → ℝ := fun b => (s0 : ℝ) * b + (1 - s0) * (1 - b)
    have cD : Continuous D :=
      (continuous_const.mul cv).add (continuous_const.mul (continuous_const.sub cv))
    refine ⟨fun b => (s0, projIcc 0 1 zero_le_one ((s0 : ℝ) * b / D b)), ?_, ?_, ?_⟩
    · exact continuousAt_const.prod (cp.continuousAt.comp
        ((continuous_const.mul cv).continuousAt.div cD.continuousAt h1))
    · refine Prod.ext rfl (hproj _ _ ?_)
      have h1' : D b0 ≠ 0 := h1
      rw [div_eq_iff h1']
      show (s0 : ℝ) * b0 = w0 * ((s0 : ℝ) * b0 + (1 - s0) * (1 - b0))
      linear_combination h
    · filter_upwards [cD.continuousAt.eventually_ne h1] with b hb
      have hbl := b.2.1
      have hbu := b.2.2
      have hA : 0 ≤ (s0 : ℝ) * b := mul_nonneg hs0 hbl
      have hB : 0 ≤ (1 - (s0 : ℝ)) * (1 - b) := mul_nonneg (by linarith) (by linarith)
      have hpos : 0 < D b := lt_of_le_of_ne (add_nonneg hA hB) (Ne.symm hb)
      have hv : ((projIcc (0 : ℝ) 1 zero_le_one ((s0 : ℝ) * b / D b) : unitInterval) : ℝ) =
          (s0 : ℝ) * b / D b :=
        hmem _ (div_nonneg hA hpos.le) ((div_le_one hpos).2 (le_add_of_nonneg_right hB))
      unfold Rel
      rw [hv]
      have hne : D b ≠ 0 := hb
      field_simp
      simp only [D]
      ring
  by_cases h2 : (w0 : ℝ) * (1 - b0) + (1 - w0) * b0 ≠ 0
  · let D : unitInterval → ℝ := fun b => (w0 : ℝ) * (1 - b) + (1 - w0) * b
    have cD : Continuous D :=
      (continuous_const.mul (continuous_const.sub cv)).add (continuous_const.mul cv)
    refine ⟨fun b => (projIcc 0 1 zero_le_one ((w0 : ℝ) * (1 - b) / D b), w0), ?_, ?_, ?_⟩
    · exact (cp.continuousAt.comp ((continuous_const.mul
        (continuous_const.sub cv)).continuousAt.div cD.continuousAt h2)).prod continuousAt_const
    · refine Prod.ext (hproj _ _ ?_) rfl
      have h2' : D b0 ≠ 0 := h2
      rw [div_eq_iff h2']
      show (w0 : ℝ) * (1 - b0) = s0 * ((w0 : ℝ) * (1 - b0) + (1 - w0) * b0)
      linear_combination -h
    · filter_upwards [cD.continuousAt.eventually_ne h2] with b hb
      have hbl := b.2.1
      have hbu := b.2.2
      have hA : 0 ≤ (w0 : ℝ) * (1 - b) := mul_nonneg hw0 (by linarith)
      have hB : 0 ≤ (1 - (w0 : ℝ)) * b := mul_nonneg (by linarith) hbl
      have hpos : 0 < D b := lt_of_le_of_ne (add_nonneg hA hB) (Ne.symm hb)
      have hv : ((projIcc (0 : ℝ) 1 zero_le_one ((w0 : ℝ) * (1 - b) / D b) : unitInterval) : ℝ) =
          (w0 : ℝ) * (1 - b) / D b :=
        hmem _ (div_nonneg hA hpos.le) ((div_le_one hpos).2 (le_add_of_nonneg_right hB))
      unfold Rel
      rw [hv]
      have hne : D b ≠ 0 := hb
      field_simp
      simp only [D]
      ring
  -- the two corners
  push_neg at h1 h2
  have hA : 0 ≤ (s0 : ℝ) * b0 := mul_nonneg hs0 hb0
  have hB : 0 ≤ (1 - (s0 : ℝ)) * (1 - b0) := mul_nonneg (by linarith) (by linarith)
  have hC : 0 ≤ (w0 : ℝ) * (1 - b0) := mul_nonneg hw0 (by linarith)
  have hD : 0 ≤ (1 - (w0 : ℝ)) * b0 := mul_nonneg (by linarith) hb0
  have eA : (s0 : ℝ) * b0 = 0 := by linarith
  have eB : (1 - (s0 : ℝ)) * (1 - b0) = 0 := by linarith
  have eC : (w0 : ℝ) * (1 - b0) = 0 := by linarith
  have eD : (1 - (w0 : ℝ)) * b0 = 0 := by linarith
  have hcorner : ((b0 : ℝ) = 0 ∧ (s0 : ℝ) = 1 ∧ (w0 : ℝ) = 0) ∨
      ((b0 : ℝ) = 1 ∧ (s0 : ℝ) = 0 ∧ (w0 : ℝ) = 1) := by
    by_cases hz : (b0 : ℝ) = 0
    · refine Or.inl ⟨hz, ?_, ?_⟩
      · rw [hz, sub_zero, mul_one] at eB
        linarith
      · rwa [hz, sub_zero, mul_one] at eC
    · have es : (s0 : ℝ) = 0 := (mul_eq_zero.1 eA).resolve_right hz
      rw [es, sub_zero, one_mul] at eB
      have eb : (b0 : ℝ) = 1 := by linarith
      rw [eb, mul_one] at eD
      exact Or.inr ⟨eb, es, by linarith⟩
  let D : unitInterval → ℝ := fun b => Real.sqrt b + Real.sqrt (1 - b)
  have hDpos : ∀ b : unitInterval, 0 < D b := by
    intro b
    by_cases hz : (b : ℝ) = 0
    · simp [D, hz]
    · have : 0 < Real.sqrt b := Real.sqrt_pos.2 (lt_of_le_of_ne b.2.1 (Ne.symm hz))
      have := Real.sqrt_nonneg (1 - (b : ℝ))
      simp only [D]
      linarith
  have cD : Continuous D :=
    (Real.continuous_sqrt.comp cv).add (Real.continuous_sqrt.comp (continuous_const.sub cv))
  let w : unitInterval → ℝ := fun b => Real.sqrt b / D b
  have cw : Continuous w := (Real.continuous_sqrt.comp cv).div cD fun b => (hDpos b).ne'
  have hw : ∀ b : unitInterval, 0 ≤ w b ∧ w b ≤ 1 := by
    intro b
    refine ⟨div_nonneg (Real.sqrt_nonneg _) (hDpos b).le, (div_le_one (hDpos b)).2 ?_⟩
    exact le_add_of_nonneg_right (Real.sqrt_nonneg _)
  refine ⟨fun b => (projIcc 0 1 zero_le_one (1 - w b), projIcc 0 1 zero_le_one (w b)),
    ?_, ?_, ?_⟩
  · exact (cp.comp (continuous_const.sub cw)).continuousAt.prod (cp.comp cw).continuousAt
  · have hw0' : w b0 = w0 ∧ 1 - w b0 = s0 := by
      rcases hcorner with ⟨eb, es, ew⟩ | ⟨eb, es, ew⟩
      · have : w b0 = 0 := by simp [w, eb]
        rw [this, ew, es]
        norm_num
      · have : w b0 = 1 := by simp [w, D, eb]
        rw [this, ew, es]
        norm_num
    exact Prod.ext (hproj _ _ hw0'.2) (hproj _ _ hw0'.1)
  · refine Eventually.of_forall fun b => ?_
    have h1 := hw b
    have e1 := hmem (1 - w b) (by linarith) (by linarith)
    have e2 := hmem (w b) h1.1 h1.2
    unfold Rel
    rw [e1, e2]
    have hbl := b.2.1
    have hbu := b.2.2
    have hx : Real.sqrt b * Real.sqrt b = b := Real.mul_self_sqrt hbl
    have hy : Real.sqrt (1 - b) * Real.sqrt (1 - b) = 1 - b := Real.mul_self_sqrt (by linarith)
    have hne := (hDpos b).ne'
    have key : 1 - w b = Real.sqrt (1 - b) / D b := by
      simp only [w]
      rw [eq_div_iff hne, sub_mul, one_mul, div_mul_cancel₀ _ hne]
      simp only [D]
      ring
    rw [key]
    simp only [w]
    field_simp
    linear_combination (Real.sqrt (1 - b) * Real.sqrt (1 - b)) * (-hx) * D b ^ 0 +
      (Real.sqrt b * Real.sqrt b) * hy

/-- The image of the curve with parameter `b` under `ev`. -/
def fam {Y : Type} (ev : unitInterval × unitInterval → Y) (b : unitInterval) : Set Y :=
  ev '' {z | Rel b z.1 z.2}

theorem mem_fam {Y : Type} {ev : unitInterval × unitInterval → Y} {b : unitInterval} {y : Y} :
    y ∈ fam ev b ↔ ∃ s w, Rel b s w ∧ ev (s, w) = y := by
  constructor
  · rintro ⟨z, hz, rfl⟩
    exact ⟨z.1, z.2, hz, rfl⟩
  · rintro ⟨s, w, h, rfl⟩
    exact ⟨(s, w), h, rfl⟩

/-- The family of images is continuous for the Vietoris topology. -/
theorem continuous_fam {Y : Type} [TopologicalSpace Y] (ev : unitInterval × unitInterval → Y)
    (hev : Continuous ev) :
    Continuous[_, TopologicalSpace.generateFrom
      {S | ∃ U : Set Y, IsOpen U ∧ (S = {K | K ⊆ U} ∨ S = {K | K ∩ U ≠ ∅})}] (fam ev) := by
  refine continuous_generateFrom_iff.2 ?_
  rintro S ⟨U, hU, rfl | rfl⟩
  · have hcl : IsClosed ((fun z : unitInterval × unitInterval × unitInterval => z.1) ''
        ({z | Rel z.1 z.2.1 z.2.2} ∩ (fun z => ev z.2) ⁻¹' Uᶜ)) :=
      ((isClosed_rel.inter (hU.isClosed_compl.preimage (hev.comp continuous_snd))).isCompact.image
        continuous_fst).isClosed
    have e : fam ev ⁻¹' {K | K ⊆ U} =
        ((fun z : unitInterval × unitInterval × unitInterval => z.1) ''
          ({z | Rel z.1 z.2.1 z.2.2} ∩ (fun z => ev z.2) ⁻¹' Uᶜ))ᶜ := by
      ext b
      constructor
      · rintro h ⟨z, ⟨hr, hz⟩, rfl⟩
        exact hz (h ⟨z.2, hr, rfl⟩)
      · rintro h _ ⟨z, hz, rfl⟩
        by_contra hn
        exact h ⟨(b, z), ⟨hz, hn⟩, rfl⟩
    rw [e]
    exact hcl.isOpen_compl
  · refine isOpen_iff_mem_nhds.2 fun b0 hb0 => ?_
    obtain ⟨y, hy, hyU⟩ := nonempty_iff_ne_empty.2 hb0
    obtain ⟨s0, w0, hr, rfl⟩ := mem_fam.1 hy
    obtain ⟨g, hg, hg0, hgr⟩ := rel_lift b0 s0 w0 hr
    have hev' : ∀ᶠ b in 𝓝 b0, ev (g b) ∈ U := by
      refine (hev.continuousAt.comp hg).preimage_mem_nhds (hU.mem_nhds ?_)
      show ev (g b0) ∈ U
      rw [hg0]
      exact hyU
    filter_upwards [hgr, hev'] with b h1 h2
    refine nonempty_iff_ne_empty.1 ⟨ev (g b), mem_fam.2 ⟨(g b).1, (g b).2, h1, rfl⟩, h2⟩

def half : unitInterval := ⟨1 / 2, by norm_num, by norm_num⟩

theorem rel_half (b s : unitInterval) : Rel b s half ↔ (s : ℝ) = 1 - b := by
  unfold Rel half
  constructor
  · intro h
    change (s : ℝ) * b * (1 - 1 / 2) = (1 - s) * (1 / 2) * (1 - b) at h
    linear_combination 2 * h
  · intro h
    change (s : ℝ) * b * (1 - 1 / 2) = (1 - s) * (1 / 2) * (1 - b)
    rw [h]
    ring

/-- The half line as the part `b < 1` of the interval. -/
def ratio (r : ℝ≥0) : unitInterval :=
  ⟨(r : ℝ) / (1 + r), div_nonneg r.2 (by positivity),
    (div_le_one (by positivity)).2 (by linarith [r.2])⟩

theorem ratio_lt_one (r : ℝ≥0) : (ratio r : ℝ) < 1 := by
  show (r : ℝ) / (1 + r) < 1
  rw [div_lt_one (by positivity)]
  linarith

theorem ratio_eq_zero (r : ℝ≥0) : (ratio r : ℝ) = 0 ↔ r = 0 := by
  show (r : ℝ) / (1 + r) = 0 ↔ r = 0
  have : (1 + (r : ℝ)) ≠ 0 := by positivity
  rw [div_eq_zero_iff, or_iff_left this, NNReal.coe_eq_zero]

theorem exists_ratio (b : unitInterval) (hb : (b : ℝ) < 1) : ∃ r, ratio r = b := by
  have h : 0 < 1 - (b : ℝ) := by linarith
  refine ⟨⟨(b : ℝ) / (1 - b), div_nonneg b.2.1 h.le⟩, Subtype.ext ?_⟩
  show (b : ℝ) / (1 - b) / (1 + (b : ℝ) / (1 - b)) = b
  have h' := h.ne'
  have e : 1 + (b : ℝ) / (1 - b) = 1 / (1 - b) := by
    field_simp
  rw [e]
  field_simp

theorem isOpenEmbedding_ratio : Topology.IsOpenEmbedding ratio := by
  have hopen : IsOpen {b : unitInterval | (b : ℝ) < 1} :=
    isOpen_lt continuous_subtype_val continuous_const
  let e : ℝ≥0 ≃ₜ {b : unitInterval // (b : ℝ) < 1} :=
    { toFun := fun r => ⟨ratio r, ratio_lt_one r⟩
      invFun := fun b => ((b.1 : ℝ) / (1 - (b.1 : ℝ))).toNNReal
      left_inv := fun r => by
        have h1 : (1 + (r : ℝ)) ≠ 0 := by positivity
        have h2 : (r : ℝ) / (1 + r) / (1 - r / (1 + r)) = r := by
          have h3 : 1 - (r : ℝ) / (1 + r) = 1 / (1 + r) := by
            field_simp
          rw [h3]
          field_simp
        change ((r : ℝ) / (1 + r) / (1 - r / (1 + r))).toNNReal = r
        rw [h2, Real.toNNReal_coe]
      right_inv := fun b => by
        have h : 0 < 1 - (b.1 : ℝ) := by linarith [b.2]
        have h0 : 0 ≤ (b.1 : ℝ) / (1 - b.1) := div_nonneg b.1.2.1 h.le
        refine Subtype.ext (Subtype.ext ?_)
        show (((b.1 : ℝ) / (1 - (b.1 : ℝ))).toNNReal : ℝ) /
          (1 + (((b.1 : ℝ) / (1 - (b.1 : ℝ))).toNNReal : ℝ)) = b.1
        rw [Real.coe_toNNReal _ h0]
        have h' := h.ne'
        have e : 1 + (b.1 : ℝ) / (1 - b.1) = 1 / (1 - b.1) := by
          field_simp
        rw [e]
        field_simp
      continuous_toFun := by
        refine Continuous.subtype_mk (Continuous.subtype_mk ?_ _) _
        exact NNReal.continuous_coe.div (continuous_const.add NNReal.continuous_coe)
          fun r => by positivity
      continuous_invFun := by
        have c : Continuous fun b : {b : unitInterval // (b : ℝ) < 1} => (b.1 : ℝ) :=
          continuous_subtype_val.comp continuous_subtype_val
        refine continuous_real_toNNReal.comp (c.div (continuous_const.sub c) fun b => ?_)
        have : 0 < 1 - (b.1 : ℝ) := by linarith [b.2]
        exact this.ne' }
  exact hopen.isOpenEmbedding_subtypeVal.comp e.isOpenEmbedding

end ImplicitAtlas.Impl.Full.MC.BrokenPairAtlas.Product

end
