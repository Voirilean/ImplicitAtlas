import ImplicitAtlas.Impl.Full.XP.Completion.HamiltonianFloer.TrajCompactLimitGraphTarget.MorseFlow

/-!
# General-period smooth circle `CircleL L`, torus parameter space `TParam n`, and periodic cutoff `psi`

Generalizes `TimeCircle` (`AddCircle 1`) to any positive period `L > 0`, giving:
- `CircleL L` as a compact Hausdorff smooth 1-manifold with `tangentCoordChange = id`;
- `psi : CircleL 4 → ℝ` smooth with `psi (CircleL.proj s) = s` for `|s| ≤ 1`;
- `TParam n := Fin n → CircleL 1` as a compact Hausdorff smooth `n`-manifold with
  `tangentCoordChange = id` and smooth surjection `paramMap n : TParam n → AN.FloerSimplex n`.
-/

noncomputable section

open scoped Classical Manifold Topology ContDiff
open Set Filter

namespace ImplicitAtlas.Impl.Full.XP.Completion.HamiltonianFloer.TrajCompactLimitGraphTarget

open ImplicitAtlas.Full ImplicitAtlas.Full.HF

/-- Wrapper around `AddCircle L` equipping it with a smooth 1-manifold structure whose transition
maps are local translations (so `tangentCoordChange = id`). -/
@[ext]
structure CircleL (L : ℝ) where
  val : AddCircle L

namespace CircleL

variable {L : ℝ}

instance : TopologicalSpace (CircleL L) :=
  TopologicalSpace.induced CircleL.val inferInstance

/-- Homeomorphism between `CircleL L` and `AddCircle L`. -/
def toAddCircleHomeo (L : ℝ) : CircleL L ≃ₜ AddCircle L where
  toFun := CircleL.val
  invFun := CircleL.mk
  left_inv := fun ⟨_⟩ => rfl
  right_inv := fun _ => rfl
  continuous_toFun := continuous_induced_dom
  continuous_invFun := continuous_induced_rng.mpr continuous_id

instance [Fact (0 < L)] : CompactSpace (CircleL L) :=
  (toAddCircleHomeo L).symm.compactSpace

/-- Quotient projection `ℝ → CircleL L`. -/
def proj (t : ℝ) : CircleL L :=
  ⟨(t : AddCircle L)⟩

theorem continuous_proj : Continuous (proj (L := L)) :=
  (toAddCircleHomeo L).symm.continuous.comp (QuotientAddGroup.continuous_mk)

theorem isOpenMap_proj : IsOpenMap (proj (L := L)) :=
  (toAddCircleHomeo L).symm.isOpenMap.comp QuotientAddGroup.isOpenMap_coe

/-- If `s₁, s₂ ∈ [a, a + L)` and `proj s₁ = proj s₂`, then `s₁ = s₂`. -/
theorem proj_injective_on_Ico [Fact (0 < L)] {a s₁ s₂ : ℝ}
    (h1 : s₁ ∈ Ico a (a + L)) (h2 : s₂ ∈ Ico a (a + L))
    (heq : (proj s₁ : CircleL L) = proj s₂) : s₁ = s₂ := by
  have hval : ((s₁ : AddCircle L) : AddCircle L) = (s₂ : AddCircle L) := congrArg CircleL.val heq
  have h1' : (AddCircle.equivIco L a (s₁ : AddCircle L)).val = s₁ :=
    congrArg Subtype.val ((AddCircle.equivIco L a).apply_symm_apply ⟨s₁, h1⟩)
  have h2' : (AddCircle.equivIco L a (s₂ : AddCircle L)).val = s₂ :=
    congrArg Subtype.val ((AddCircle.equivIco L a).apply_symm_apply ⟨s₂, h2⟩)
  rw [← h1', hval, h2']

private theorem isOpen_ne_proj [hL : Fact (0 < L)] (a : ℝ) :
    IsOpen {θ : CircleL L | θ.val ≠ (a : AddCircle L)} := by
  have hset : {θ : CircleL L | θ.val ≠ (a : AddCircle L)} = proj '' Ioo a (a + L) := by
    ext θ
    constructor
    · intro hθ
      set t := (AddCircle.equivIco L a θ.val).val
      have hmem := (AddCircle.equivIco L a θ.val).property
      have hlt : a < t := lt_of_le_of_ne hmem.1 fun heq => hθ <| by
        have hsym := (AddCircle.equivIco L a).symm_apply_apply θ.val
        change (t : AddCircle L) = θ.val at hsym
        rw [← heq] at hsym
        exact hsym.symm
      refine ⟨t, ⟨hlt, hmem.2⟩, ?_⟩
      ext
      exact (AddCircle.equivIco L a).symm_apply_apply θ.val
    · rintro ⟨t, ht, rfl⟩
      change (t : AddCircle L) ≠ (a : AddCircle L)
      intro heq
      have ht' : t ∈ Ico a (a + L) := Ioo_subset_Ico_self ht
      have ha' : a ∈ Ico a (a + L) := ⟨le_rfl, by linarith [hL.out]⟩
      have h1 : AddCircle.equivIco L a (t : AddCircle L) = ⟨t, ht'⟩ :=
        (AddCircle.equivIco L a).apply_symm_apply ⟨t, ht'⟩
      have h2 : AddCircle.equivIco L a (a : AddCircle L) = ⟨a, ha'⟩ :=
        (AddCircle.equivIco L a).apply_symm_apply ⟨a, ha'⟩
      rw [heq, h2] at h1
      exact ht.1.ne (congrArg Subtype.val h1)
  rw [hset]
  exact isOpenMap_proj _ isOpen_Ioo

/-- Open chart `(a, a + L) ≃ CircleL L \ {proj a}`. -/
def chartIoo [hL : Fact (0 < L)] (a : ℝ) : PartialHomeomorph (CircleL L) ℝ where
  toFun θ := (AddCircle.equivIco L a θ.val).val
  invFun := proj
  source := {θ : CircleL L | θ.val ≠ (a : AddCircle L)}
  target := Ioo a (a + L)
  map_source' θ hθ := by
    have hmem := (AddCircle.equivIco L a θ.val).property
    refine ⟨lt_of_le_of_ne hmem.1 ?_, hmem.2⟩
    intro heq
    dsimp only at heq
    apply hθ
    have hsym := (AddCircle.equivIco L a).symm_apply_apply θ.val
    change ((AddCircle.equivIco L a θ.val).val : AddCircle L) = θ.val at hsym
    rw [← heq] at hsym
    exact hsym.symm
  map_target' t ht := by
    change (t : AddCircle L) ≠ (a : AddCircle L)
    intro heq
    have ht' : t ∈ Ico a (a + L) := Ioo_subset_Ico_self ht
    have ha' : a ∈ Ico a (a + L) := ⟨le_rfl, by linarith [hL.out]⟩
    have h1 : AddCircle.equivIco L a (t : AddCircle L) = ⟨t, ht'⟩ :=
      (AddCircle.equivIco L a).apply_symm_apply ⟨t, ht'⟩
    have h2 : AddCircle.equivIco L a (a : AddCircle L) = ⟨a, ha'⟩ :=
      (AddCircle.equivIco L a).apply_symm_apply ⟨a, ha'⟩
    rw [heq, h2] at h1
    exact ht.1.ne (congrArg Subtype.val h1)
  left_inv' θ _ := by
    ext
    exact (AddCircle.equivIco L a).symm_apply_apply θ.val
  right_inv' t ht := by
    have ht' : t ∈ Ico a (a + L) := Ioo_subset_Ico_self ht
    exact congrArg Subtype.val ((AddCircle.equivIco L a).apply_symm_apply ⟨t, ht'⟩)
  open_source := isOpen_ne_proj a
  open_target := isOpen_Ioo
  continuousOn_toFun := by
    rw [continuousOn_open_iff (isOpen_ne_proj a)]
    intro U hU
    have hset :
        {θ : CircleL L | θ.val ≠ (a : AddCircle L)} ∩
          (fun θ : CircleL L => (AddCircle.equivIco L a θ.val).val) ⁻¹' U =
        proj '' (U ∩ Ioo a (a + L)) := by
      ext θ
      constructor
      · rintro ⟨hθ, hUθ⟩
        set t := (AddCircle.equivIco L a θ.val).val
        have hmem := (AddCircle.equivIco L a θ.val).property
        have hlt : a < t := lt_of_le_of_ne hmem.1 fun heq => hθ <| by
          have hsym := (AddCircle.equivIco L a).symm_apply_apply θ.val
          change (t : AddCircle L) = θ.val at hsym
          rw [← heq] at hsym
          exact hsym.symm
        refine ⟨t, ⟨hUθ, hlt, hmem.2⟩, ?_⟩
        ext
        exact (AddCircle.equivIco L a).symm_apply_apply θ.val
      · rintro ⟨t, ⟨htU, hta, htb⟩, rfl⟩
        have ht' : t ∈ Ico a (a + L) := ⟨hta.le, htb⟩
        have hval : (AddCircle.equivIco L a (t : AddCircle L)).val = t :=
          congrArg Subtype.val ((AddCircle.equivIco L a).apply_symm_apply ⟨t, ht'⟩)
        refine ⟨?_, ?_⟩
        · intro heq
          change (t : AddCircle L) = (a : AddCircle L) at heq
          have ha' : a ∈ Ico a (a + L) := ⟨le_rfl, by linarith [hL.out]⟩
          have h2 : (AddCircle.equivIco L a (a : AddCircle L)).val = a :=
            congrArg Subtype.val ((AddCircle.equivIco L a).apply_symm_apply ⟨a, ha'⟩)
          rw [heq, h2] at hval
          exact hta.ne hval
        · simpa [Set.mem_preimage, proj, hval] using htU
    rw [hset]
    exact isOpenMap_proj _ (hU.inter isOpen_Ioo)
  continuousOn_invFun := continuous_proj.continuousOn

instance [hL : Fact (0 < L)] : T2Space (CircleL L) where
  t2 x y hxy := by
    set sx := (AddCircle.equivIco L 0 x.val).val
    set sy := (AddCircle.equivIco L 0 y.val).val
    have hx_mem : sx ∈ Ico 0 (0 + L) := (AddCircle.equivIco L 0 x.val).property
    have hy_mem : sy ∈ Ico 0 (0 + L) := (AddCircle.equivIco L 0 y.val).property
    have hx_eq : proj sx = x := by ext; exact (AddCircle.equivIco L 0).symm_apply_apply x.val
    have hy_eq : proj sy = y := by ext; exact (AddCircle.equivIco L 0).symm_apply_apply y.val
    have hpick : ∃ a : ℝ, x ∈ (chartIoo (L := L) a).source ∧ y ∈ (chartIoo (L := L) a).source := by
      have hne_proj : ∀ a ∈ Ico 0 (0 + L), ∀ s ∈ Ico 0 (0 + L), a ≠ s →
          (proj s : CircleL L) ∈ (chartIoo (L := L) a).source := by
        intro a ha s hs hne heq
        exact hne (proj_injective_on_Ico ha hs (CircleL.ext heq.symm))
      by_cases h1 : sx ≠ L / 4 ∧ sy ≠ L / 4
      · refine ⟨L / 4, ?_, ?_⟩
        · rw [← hx_eq]; exact hne_proj _ ⟨by linarith [hL.out], by linarith [hL.out]⟩ sx hx_mem h1.1.symm
        · rw [← hy_eq]; exact hne_proj _ ⟨by linarith [hL.out], by linarith [hL.out]⟩ sy hy_mem h1.2.symm
      · by_cases h2 : sx ≠ L / 2 ∧ sy ≠ L / 2
        · refine ⟨L / 2, ?_, ?_⟩
          · rw [← hx_eq]; exact hne_proj _ ⟨by linarith [hL.out], by linarith [hL.out]⟩ sx hx_mem h2.1.symm
          · rw [← hy_eq]; exact hne_proj _ ⟨by linarith [hL.out], by linarith [hL.out]⟩ sy hy_mem h2.2.symm
        · refine ⟨3 * L / 4, ?_, ?_⟩
          · have hne3 : sx ≠ 3 * L / 4 := by
              intro h; push_neg at h1 h2
              have : sy = L / 4 := h1 (by linarith [hL.out])
              have : sy = L / 2 := h2 (by linarith [hL.out])
              linarith [hL.out]
            rw [← hx_eq]; exact hne_proj _ ⟨by linarith [hL.out], by linarith [hL.out]⟩ sx hx_mem hne3.symm
          · have hne3 : sy ≠ 3 * L / 4 := by
              intro h; push_neg at h1 h2
              have hsx : sx = L / 4 ∨ sx ≠ L / 4 := eq_or_ne _ _
              rcases hsx with h1' | h1'
              · have hsx2 : sx = L / 2 ∨ sx ≠ L / 2 := eq_or_ne _ _
                rcases hsx2 with h2' | h2'
                · linarith [hL.out]
                · have := h2 h2'; linarith [hL.out]
              · have := h1 h1'; linarith [hL.out]
            rw [← hy_eq]; exact hne_proj _ ⟨by linarith [hL.out], by linarith [hL.out]⟩ sy hy_mem hne3.symm
    obtain ⟨a, hxa, hya⟩ := hpick
    set ux := chartIoo (L := L) a x
    set uy := chartIoo (L := L) a y
    have hne : ux ≠ uy := by
      intro heq
      apply hxy
      have := congrArg (chartIoo (L := L) a).symm heq
      rwa [(chartIoo a).left_inv hxa, (chartIoo a).left_inv hya] at this
    set r := |ux - uy| / 2
    have hr : 0 < r := half_pos (abs_pos.mpr (sub_ne_zero.mpr hne))
    refine ⟨(chartIoo a).source ∩ chartIoo a ⁻¹' Metric.ball ux r,
      (chartIoo a).source ∩ chartIoo a ⁻¹' Metric.ball uy r,
      (chartIoo a).continuousOn_toFun.isOpen_inter_preimage (chartIoo a).open_source Metric.isOpen_ball,
      (chartIoo a).continuousOn_toFun.isOpen_inter_preimage (chartIoo a).open_source Metric.isOpen_ball,
      ⟨hxa, Metric.mem_ball_self hr⟩, ⟨hya, Metric.mem_ball_self hr⟩, ?_⟩
    rw [Set.disjoint_left]
    rintro z ⟨_, hzU⟩ ⟨_, hzV⟩
    have h1 : |chartIoo (L := L) a z - ux| < r := by simpa [Real.dist_eq] using hzU
    have h2 : |chartIoo (L := L) a z - uy| < r := by simpa [Real.dist_eq] using hzV
    have htri : |ux - uy| ≤ |chartIoo (L := L) a z - ux| + |chartIoo (L := L) a z - uy| := by
      calc |ux - uy| = |(ux - chartIoo (L := L) a z) + (chartIoo (L := L) a z - uy)| := by ring_nf
        _ ≤ |ux - chartIoo (L := L) a z| + |chartIoo (L := L) a z - uy| := abs_add_le _ _
        _ = |chartIoo (L := L) a z - ux| + |chartIoo (L := L) a z - uy| := by rw [abs_sub_comm]
    have hr2 : r + r = |ux - uy| := by dsimp [r]; ring
    linarith

theorem chartIoo_proj_eventuallyEq [Fact (0 < L)] (a t₀ : ℝ)
    (hmem : (proj t₀ : CircleL L) ∈ (chartIoo a).source) :
    ∃ k : ℝ, (k : AddCircle L) = 0 ∧
      (fun t => chartIoo (L := L) a (proj t)) =ᶠ[𝓝 t₀] (fun t => t + k) := by
  set s₀ := chartIoo (L := L) a (proj t₀)
  set k := s₀ - t₀
  have hs₀ : s₀ ∈ Ioo a (a + L) := (chartIoo a).map_source hmem
  have hproj_eq : (s₀ : AddCircle L) = (t₀ : AddCircle L) :=
    congrArg CircleL.val ((chartIoo a).left_inv hmem)
  have hk0 : (k : AddCircle L) = 0 := by
    change ((s₀ - t₀ : ℝ) : AddCircle L) = 0
    rw [QuotientAddGroup.mk_sub, hproj_eq, sub_self]
  refine ⟨k, hk0, ?_⟩
  have hopen : IsOpen ((fun t : ℝ => t + k) ⁻¹' Ioo a (a + L)) :=
    isOpen_Ioo.preimage (continuous_id.add continuous_const)
  have ht₀ : t₀ ∈ (fun t : ℝ => t + k) ⁻¹' Ioo a (a + L) := by
    change t₀ + (s₀ - t₀) ∈ Ioo a (a + L)
    rwa [add_sub_cancel]
  filter_upwards [hopen.mem_nhds ht₀] with t ht
  have heq : (proj t : CircleL L) = proj (t + k) := by
    ext
    change (t : AddCircle L) = ((t + k : ℝ) : AddCircle L)
    rw [QuotientAddGroup.mk_add, hk0, add_zero]
  rw [heq]
  exact (chartIoo a).right_inv ht

theorem chartIoo_transition_eventuallyEq [Fact (0 < L)] (a b t₀ : ℝ)
    (ht₀ : t₀ ∈ ((chartIoo (L := L) a).symm.trans (chartIoo b)).source) :
    ∃ k : ℝ, (fun t => chartIoo (L := L) b ((chartIoo a).symm t)) =ᶠ[𝓝 t₀] (fun t => t + k) := by
  have hmem : (proj t₀ : CircleL L) ∈ (chartIoo b).source := ht₀.2
  obtain ⟨k, _, hev⟩ := chartIoo_proj_eventuallyEq b t₀ hmem
  exact ⟨k, hev⟩

theorem chartIoo_mem_contDiffGroupoid [Fact (0 < L)] (a b : ℝ) :
    (chartIoo (L := L) a).symm.trans (chartIoo b) ∈ contDiffGroupoid ∞ 𝓘(ℝ, ℝ) := by
  constructor
  · intro t₀ ht₀
    obtain ⟨k, hev⟩ := chartIoo_transition_eventuallyEq a b t₀ ht₀.1
    exact (((contDiff_id.add contDiff_const).contDiffAt).congr_of_eventuallyEq hev).contDiffWithinAt
  · intro t₀ ht₀
    obtain ⟨k, hev⟩ := chartIoo_transition_eventuallyEq b a t₀ ht₀.1
    exact (((contDiff_id.add contDiff_const).contDiffAt).congr_of_eventuallyEq hev).contDiffWithinAt

instance [hL : Fact (0 < L)] : ChartedSpace ℝ (CircleL L) where
  atlas := {chartIoo (-L / 2), chartIoo 0}
  chartAt θ := if θ.val = (0 : AddCircle L) then chartIoo (-L / 2) else chartIoo 0
  mem_chart_source θ := by
    by_cases h0 : θ.val = (0 : AddCircle L)
    · simp only [if_pos h0]
      change θ.val ≠ ((-L / 2 : ℝ) : AddCircle L)
      rw [h0]
      intro heq
      have h0mem : (0 : ℝ) ∈ Ico (-L / 2) (-L / 2 + L) := ⟨by linarith [hL.out], by linarith [hL.out]⟩
      have hm : (-L / 2 : ℝ) ∈ Ico (-L / 2) (-L / 2 + L) := ⟨le_rfl, by linarith [hL.out]⟩
      have h1 : AddCircle.equivIco L (-L / 2) ((0 : ℝ) : AddCircle L) = ⟨0, h0mem⟩ :=
        (AddCircle.equivIco L (-L / 2)).apply_symm_apply ⟨0, h0mem⟩
      have h2 : AddCircle.equivIco L (-L / 2) ((-L / 2 : ℝ) : AddCircle L) = ⟨-L / 2, hm⟩ :=
        (AddCircle.equivIco L (-L / 2)).apply_symm_apply ⟨-L / 2, hm⟩
      have h0' : ((0 : ℝ) : AddCircle L) = (0 : AddCircle L) := rfl
      rw [h0', heq] at h1
      rw [h2] at h1
      have hval : (-L / 2 : ℝ) = 0 := congrArg Subtype.val h1
      linarith [hL.out]
    · simp only [if_neg h0]
      exact h0
  chart_mem_atlas θ := by
    by_cases h0 : θ.val = (0 : AddCircle L) <;> simp [h0]

instance [Fact (0 < L)] : IsManifold 𝓘(ℝ, ℝ) ∞ (CircleL L) where
  compatible := by
    rintro e₁ e₂ he₁ he₂
    simp only [atlas, mem_insert_iff, mem_singleton_iff] at he₁ he₂
    rcases he₁ with rfl | rfl <;> rcases he₂ with rfl | rfl <;>
      exact chartIoo_mem_contDiffGroupoid _ _

theorem chartAt_eq_chartIoo [Fact (0 < L)] (θ : CircleL L) :
    ∃ a : ℝ, chartAt ℝ θ = chartIoo a := by
  by_cases h0 : θ.val = (0 : AddCircle L)
  · refine ⟨-L / 2, ?_⟩
    change (if θ.val = (0 : AddCircle L) then chartIoo (-L / 2) else chartIoo 0) = _
    simp [h0]
  · refine ⟨0, ?_⟩
    change (if θ.val = (0 : AddCircle L) then chartIoo (-L / 2) else chartIoo 0) = _
    simp [h0]

theorem extChartAt_symm_eq_proj [Fact (0 < L)] (θ : CircleL L) (t : ℝ) :
    (extChartAt 𝓘(ℝ, ℝ) θ).symm t = proj t := by
  obtain ⟨a, ha⟩ := chartAt_eq_chartIoo θ
  simp only [extChartAt, ha, PartialHomeomorph.extend_coe_symm, modelWithCornersSelf_coe_symm,
    Function.comp_def, id_eq]
  rfl

theorem tangentCoordChange_eq_id [Fact (0 < L)] (θ₁ θ₂ θ : CircleL L)
    (h1 : θ ∈ (chartAt ℝ θ₁).source) (h2 : θ ∈ (chartAt ℝ θ₂).source) :
    tangentCoordChange 𝓘(ℝ, ℝ) θ₁ θ₂ θ = ContinuousLinearMap.id ℝ ℝ := by
  obtain ⟨a, ha⟩ := chartAt_eq_chartIoo θ₁
  obtain ⟨b, hb⟩ := chartAt_eq_chartIoo θ₂
  have hmem : extChartAt 𝓘(ℝ, ℝ) θ₁ θ ∈ ((chartIoo (L := L) a).symm.trans (chartIoo b)).source := by
    refine ⟨?_, ?_⟩
    · simp only [extChartAt, ha, PartialHomeomorph.extend_coe, modelWithCornersSelf_coe,
        Function.comp_def, id_eq]
      exact (chartIoo a).map_source (by rwa [← ha])
    · change proj (extChartAt 𝓘(ℝ, ℝ) θ₁ θ) ∈ (chartIoo b).source
      have hleft : (extChartAt 𝓘(ℝ, ℝ) θ₁).symm (extChartAt 𝓘(ℝ, ℝ) θ₁ θ) = θ :=
        (extChartAt 𝓘(ℝ, ℝ) θ₁).left_inv (by rwa [extChartAt_source])
      rw [extChartAt_symm_eq_proj] at hleft
      rw [hleft, ← hb]
      exact h2
  obtain ⟨k, hev⟩ := chartIoo_transition_eventuallyEq a b (extChartAt 𝓘(ℝ, ℝ) θ₁ θ) hmem
  have hfun : (extChartAt 𝓘(ℝ, ℝ) θ₂ ∘ (extChartAt 𝓘(ℝ, ℝ) θ₁).symm) =
      fun t => chartIoo (L := L) b ((chartIoo (L := L) a).symm t) := by
    ext t
    simp only [extChartAt, ha, hb, Function.comp_def, PartialHomeomorph.extend_coe,
      PartialHomeomorph.extend_coe_symm, modelWithCornersSelf_coe, modelWithCornersSelf_coe_symm,
      id_eq]
  rw [tangentCoordChange_def, hfun, ModelWithCorners.range_eq_univ, fderivWithin_univ]
  rw [hev.fderiv_eq]
  exact ((hasFDerivAt_id _).add (hasFDerivAt_const k _)).fderiv.trans (by simp)

theorem contMDiff_proj [Fact (0 < L)] : ContMDiff 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) ∞ (proj (L := L)) := by
  intro t₀
  rw [contMDiffAt_iff]
  refine ⟨continuous_proj.continuousAt, ?_⟩
  obtain ⟨a, ha⟩ := chartAt_eq_chartIoo (proj (L := L) t₀)
  have hmem : (proj t₀ : CircleL L) ∈ (chartIoo a).source := by
    rw [← ha]; exact mem_chart_source ℝ (proj t₀)
  obtain ⟨k, _, hev⟩ := chartIoo_proj_eventuallyEq a t₀ hmem
  have hfun : (extChartAt 𝓘(ℝ, ℝ) (proj (L := L) t₀) ∘ proj ∘ (extChartAt 𝓘(ℝ, ℝ) t₀).symm) =
      fun t => chartIoo (L := L) a (proj t) := by
    ext t
    simp only [extChartAt, ha, chartAt_self_eq, Function.comp_def, PartialHomeomorph.extend_coe,
      PartialHomeomorph.extend_coe_symm, modelWithCornersSelf_coe, modelWithCornersSelf_coe_symm,
      PartialHomeomorph.refl_symm, PartialHomeomorph.refl_apply, id_eq]
  rw [hfun, ModelWithCorners.range_eq_univ, contDiffWithinAt_univ]
  exact ((contDiff_id.add contDiff_const).contDiffAt).congr_of_eventuallyEq hev

theorem hasMFDerivAt_proj [Fact (0 < L)] (t₀ : ℝ) :
    HasMFDerivAt 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) (proj (L := L)) t₀ (ContinuousLinearMap.id ℝ ℝ) := by
  refine ⟨continuous_proj.continuousAt, ?_⟩
  obtain ⟨a, ha⟩ := chartAt_eq_chartIoo (proj (L := L) t₀)
  have hmem : (proj t₀ : CircleL L) ∈ (chartIoo a).source := by
    rw [← ha]; exact mem_chart_source ℝ (proj t₀)
  obtain ⟨k, _, hev⟩ := chartIoo_proj_eventuallyEq a t₀ hmem
  have hfun : (writtenInExtChartAt 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) t₀ (proj (L := L))) =
      fun t => chartIoo (L := L) a (proj t) := by
    ext t
    simp only [writtenInExtChartAt, extChartAt, ha, chartAt_self_eq, Function.comp_def,
      PartialHomeomorph.extend_coe, PartialHomeomorph.extend_coe_symm, modelWithCornersSelf_coe,
      modelWithCornersSelf_coe_symm, PartialHomeomorph.refl_symm, PartialHomeomorph.refl_apply,
      id_eq]
  rw [hfun, ModelWithCorners.range_eq_univ, hasFDerivWithinAt_univ]
  have hderiv : HasFDerivAt (fun t : ℝ => t + k) (ContinuousLinearMap.id ℝ ℝ) t₀ := by
    simpa using (hasFDerivAt_id t₀).add (hasFDerivAt_const k t₀)
  exact hderiv.congr_of_eventuallyEq hev

theorem mfderiv_extChartAt_symm [Fact (0 < L)] (θ : CircleL L) (y : ℝ)
    (hy : y ∈ (extChartAt 𝓘(ℝ, ℝ) θ).target) :
    mfderivWithin 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) (extChartAt 𝓘(ℝ, ℝ) θ).symm (extChartAt 𝓘(ℝ, ℝ) θ).target y =
      ContinuousLinearMap.id ℝ ℝ := by
  have hfun : (fun t => (extChartAt 𝓘(ℝ, ℝ) θ).symm t) = proj :=
    funext (extChartAt_symm_eq_proj θ)
  have hopen : IsOpen (extChartAt 𝓘(ℝ, ℝ) θ).target := isOpen_extChartAt_target θ
  change mfderivWithin 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) (fun t => (extChartAt 𝓘(ℝ, ℝ) θ).symm t)
    (extChartAt 𝓘(ℝ, ℝ) θ).target y = _
  rw [hfun]
  exact (hasMFDerivAt_proj y).hasMFDerivWithinAt.mfderivWithin (hopen.uniqueMDiffWithinAt hy)

end CircleL

/-! ### Period facts for `2π`, `4`, and `1` -/

instance fact_two_pi_pos : Fact (0 < (2 * Real.pi : ℝ)) := ⟨by positivity⟩
instance fact_four_pos : Fact (0 < (4 : ℝ)) := ⟨by norm_num⟩
instance fact_one_pos : Fact (0 < (1 : ℝ)) := ⟨by norm_num⟩

/-! ### Smooth 4-periodic cutoff `psi : CircleL 4 → ℝ` with `psi (proj s) = s` on `[-1, 1]` -/

private def cutoffBump : ContDiffBump (0 : ℝ) where
  rIn := 1
  rOut := 3 / 2
  rIn_pos := by norm_num
  rIn_lt_rOut := by norm_num

private def cutoffBase (x : ℝ) : ℝ := cutoffBump x * x

private theorem contDiff_cutoffBase : ContDiff ℝ ∞ cutoffBase :=
  cutoffBump.contDiff.mul contDiff_id

private theorem cutoffBase_eq_id {x : ℝ} (hx : |x| ≤ 1) : cutoffBase x = x := by
  unfold cutoffBase
  have h1 : cutoffBump x = 1 := cutoffBump.one_of_mem_closedBall (by simpa [cutoffBump, Real.dist_eq] using hx)
  rw [h1, one_mul]

private theorem cutoffBase_eq_zero {x : ℝ} (hx : 3 / 2 ≤ |x|) : cutoffBase x = 0 := by
  unfold cutoffBase
  have h0 : cutoffBump x = 0 := by
    apply cutoffBump.zero_of_le_dist
    simpa [cutoffBump, Real.dist_eq] using hx
  rw [h0, zero_mul]

/-- Smooth function `psi : CircleL 4 → ℝ` satisfying `psi (CircleL.proj s) = s` for `|s| ≤ 1`. -/
def psi (c : CircleL 4) : ℝ :=
  cutoffBase (AddCircle.equivIco (4 : ℝ) (-2) c.val).val

theorem psi_proj_eq {s : ℝ} (hs : |s| ≤ 1) : psi (CircleL.proj s) = s := by
  unfold psi
  have hmem : s ∈ Ico (-2 : ℝ) (-2 + 4) := by
    have := abs_le.mp hs
    exact ⟨by linarith, by linarith⟩
  have hval : (AddCircle.equivIco (4 : ℝ) (-2) (s : AddCircle (4 : ℝ))).val = s :=
    congrArg Subtype.val ((AddCircle.equivIco (4 : ℝ) (-2)).apply_symm_apply ⟨s, hmem⟩)
  change cutoffBase (AddCircle.equivIco (4 : ℝ) (-2) (s : AddCircle (4 : ℝ))).val = s
  rw [hval]
  exact cutoffBase_eq_id hs

theorem contDiff_psi_comp_proj : ContDiff ℝ ∞ (fun t : ℝ => psi (CircleL.proj t)) := by
  rw [contDiff_iff_contDiffAt]
  intro t₀
  set r₀ := (AddCircle.equivIco (4 : ℝ) (-2) (t₀ : AddCircle (4 : ℝ))).val
  have hr₀ : r₀ ∈ Ico (-2 : ℝ) (-2 + 4) := (AddCircle.equivIco (4 : ℝ) (-2) (t₀ : AddCircle (4 : ℝ))).property
  have hr₀1 : -2 ≤ r₀ := hr₀.1
  have hr₀2 : r₀ < 2 := by linarith [hr₀.2]
  have hproj : (r₀ : AddCircle (4 : ℝ)) = (t₀ : AddCircle (4 : ℝ)) :=
    (AddCircle.equivIco (4 : ℝ) (-2)).symm_apply_apply (t₀ : AddCircle (4 : ℝ))
  set k := r₀ - t₀
  have hk0 : (k : AddCircle (4 : ℝ)) = 0 := by
    change ((r₀ - t₀ : ℝ) : AddCircle (4 : ℝ)) = 0
    rw [QuotientAddGroup.mk_sub, hproj, sub_self]
  have hshift : ∀ t : ℝ, psi (CircleL.proj t) = psi (CircleL.proj (t + k)) := by
    intro t
    congr 1
    ext
    change (t : AddCircle (4 : ℝ)) = ((t + k : ℝ) : AddCircle (4 : ℝ))
    rw [QuotientAddGroup.mk_add, hk0, add_zero]
  by_cases hmid : -7 / 4 < r₀ ∧ r₀ < 7 / 4
  · have hopen : IsOpen ((fun t : ℝ => t + k) ⁻¹' Ioo (-7 / 4 : ℝ) (7 / 4)) :=
      isOpen_Ioo.preimage (continuous_id.add continuous_const)
    have ht₀ : t₀ ∈ (fun t : ℝ => t + k) ⁻¹' Ioo (-7 / 4 : ℝ) (7 / 4) := by
      change t₀ + (r₀ - t₀) ∈ Ioo (-7 / 4 : ℝ) (7 / 4)
      rw [add_sub_cancel]
      exact hmid
    have hev : (fun t : ℝ => psi (CircleL.proj t)) =ᶠ[𝓝 t₀] (fun t : ℝ => cutoffBase (t + k)) := by
      filter_upwards [hopen.mem_nhds ht₀] with t ht
      rw [hshift t]
      have ht1 : (-7 : ℝ) / 4 < t + k := ht.1
      have ht2 : t + k < (7 : ℝ) / 4 := ht.2
      unfold psi
      have hmem : t + k ∈ Ico (-2 : ℝ) (-2 + 4) :=
        ⟨le_of_lt (lt_trans (by norm_num) ht1), lt_trans ht2 (by norm_num)⟩
      have hval : (AddCircle.equivIco (4 : ℝ) (-2) ((t + k : ℝ) : AddCircle (4 : ℝ))).val = t + k :=
        congrArg Subtype.val ((AddCircle.equivIco (4 : ℝ) (-2)).apply_symm_apply ⟨t + k, hmem⟩)
      change cutoffBase (AddCircle.equivIco (4 : ℝ) (-2) ((t + k : ℝ) : AddCircle (4 : ℝ))).val = _
      rw [hval]
    exact ((contDiff_cutoffBase.comp (contDiff_id.add contDiff_const)).contDiffAt).congr_of_eventuallyEq hev
  · have h4per : ((4 : ℝ) : AddCircle (4 : ℝ)) = 0 := AddCircle.coe_period (4 : ℝ)
    have hev : (fun t : ℝ => psi (CircleL.proj t)) =ᶠ[𝓝 t₀] (fun _ => (0 : ℝ)) := by
      have hball : Metric.ball t₀ (1 / 8) ∈ 𝓝 t₀ := Metric.ball_mem_nhds t₀ (by norm_num)
      filter_upwards [hball] with t ht
      rw [hshift t]
      have hdist : |t + k - r₀| < 1 / 8 := by
        have h1 : |t - t₀| < 1 / 8 := by simpa [Real.dist_eq] using ht
        have h2 : t + k - r₀ = t - t₀ := by dsimp [k]; ring
        rwa [h2]
      have hd1 : -(1 / 8 : ℝ) < t + k - r₀ := (abs_lt.mp hdist).1
      have hd2 : t + k - r₀ < 1 / 8 := (abs_lt.mp hdist).2
      unfold psi
      change cutoffBase (AddCircle.equivIco (4 : ℝ) (-2) ((t + k : ℝ) : AddCircle (4 : ℝ))).val = 0
      apply cutoffBase_eq_zero
      have htk_range : r₀ ≤ (-7 : ℝ) / 4 ∨ (7 : ℝ) / 4 ≤ r₀ := by
        by_contra h
        push_neg at h
        exact hmid ⟨h.1, h.2⟩
      rcases htk_range with hlo | hhi
      · have htk_ub : t + k < -(13 : ℝ) / 8 := by
          have h1 : t + k < r₀ + 1 / 8 := sub_lt_iff_lt_add'.mp hd2
          have h2 : r₀ + (1 : ℝ) / 8 ≤ (-7 : ℝ) / 4 + 1 / 8 := add_le_add_right hlo _
          have h3 : (-7 : ℝ) / 4 + 1 / 8 = -(13 : ℝ) / 8 := by norm_num
          linarith
        have htk_lb : -(17 : ℝ) / 8 < t + k := by
          have h1 : r₀ - 1 / 8 < t + k := by linarith
          have h2 : (-2 : ℝ) - 1 / 8 = -(17 : ℝ) / 8 := by norm_num
          linarith
        by_cases hge : -2 ≤ t + k
        · have hmem : t + k ∈ Ico (-2 : ℝ) (-2 + 4) :=
            ⟨hge, lt_trans htk_ub (by norm_num)⟩
          have hval : (AddCircle.equivIco (4 : ℝ) (-2) ((t + k : ℝ) : AddCircle (4 : ℝ))).val = t + k :=
            congrArg Subtype.val ((AddCircle.equivIco (4 : ℝ) (-2)).apply_symm_apply ⟨t + k, hmem⟩)
          rw [hval, abs_of_nonpos (le_of_lt (lt_trans htk_ub (by norm_num)))]
          have : (3 : ℝ) / 2 ≤ 13 / 8 := by norm_num
          linarith
        · have hlt2 : t + k < -2 := not_le.mp hge
          have hmem : t + k + 4 ∈ Ico (-2 : ℝ) (-2 + 4) :=
            ⟨le_of_lt (lt_of_le_of_lt (by norm_num : (-2 : ℝ) ≤ -(17 : ℝ) / 8 + 4)
                (add_lt_add_right htk_lb 4)),
             by linarith⟩
          have heq4 : ((t + k : ℝ) : AddCircle (4 : ℝ)) = ((t + k + 4 : ℝ) : AddCircle (4 : ℝ)) := by
            symm
            rw [QuotientAddGroup.mk_add, h4per, add_zero]
          have hval : (AddCircle.equivIco (4 : ℝ) (-2) ((t + k : ℝ) : AddCircle (4 : ℝ))).val = t + k + 4 := by
            rw [heq4]
            exact congrArg Subtype.val ((AddCircle.equivIco (4 : ℝ) (-2)).apply_symm_apply ⟨t + k + 4, hmem⟩)
          have hnonneg : 0 ≤ t + k + 4 :=
            le_of_lt (lt_of_le_of_lt (by norm_num : (0 : ℝ) ≤ -(17 : ℝ) / 8 + 4)
              (add_lt_add_right htk_lb 4))
          rw [hval, abs_of_nonneg hnonneg]
          exact le_of_lt (lt_of_le_of_lt (by norm_num : (3 : ℝ) / 2 ≤ -(17 : ℝ) / 8 + 4)
            (add_lt_add_right htk_lb 4))
      · have htk_lb : (13 : ℝ) / 8 < t + k := by
          have h1 : r₀ - 1 / 8 < t + k := by linarith
          have h2 : (7 : ℝ) / 4 - 1 / 8 = (13 : ℝ) / 8 := by norm_num
          linarith
        have htk_ub : t + k < (17 : ℝ) / 8 := by
          have h1 : t + k < r₀ + 1 / 8 := sub_lt_iff_lt_add'.mp hd2
          have h2 : (2 : ℝ) + 1 / 8 = (17 : ℝ) / 8 := by norm_num
          linarith
        by_cases hlt : t + k < 2
        · have hmem : t + k ∈ Ico (-2 : ℝ) (-2 + 4) :=
            ⟨le_of_lt (lt_trans (by norm_num) htk_lb), by linarith⟩
          have hval : (AddCircle.equivIco (4 : ℝ) (-2) ((t + k : ℝ) : AddCircle (4 : ℝ))).val = t + k :=
            congrArg Subtype.val ((AddCircle.equivIco (4 : ℝ) (-2)).apply_symm_apply ⟨t + k, hmem⟩)
          rw [hval, abs_of_nonneg (le_of_lt (lt_trans (by norm_num) htk_lb))]
          exact le_of_lt (lt_of_le_of_lt (by norm_num : (3 : ℝ) / 2 ≤ (13 : ℝ) / 8) htk_lb)
        · have hge2 : 2 ≤ t + k := not_lt.mp hlt
          have hmem : t + k - 4 ∈ Ico (-2 : ℝ) (-2 + 4) :=
            ⟨by linarith,
             lt_trans (sub_lt_sub_right htk_ub 4) (by norm_num : (17 : ℝ) / 8 - 4 < -2 + 4)⟩
          have heq4 : ((t + k : ℝ) : AddCircle (4 : ℝ)) = ((t + k - 4 : ℝ) : AddCircle (4 : ℝ)) := by
            symm
            rw [QuotientAddGroup.mk_sub, h4per, sub_zero]
          have hval : (AddCircle.equivIco (4 : ℝ) (-2) ((t + k : ℝ) : AddCircle (4 : ℝ))).val = t + k - 4 := by
            rw [heq4]
            exact congrArg Subtype.val ((AddCircle.equivIco (4 : ℝ) (-2)).apply_symm_apply ⟨t + k - 4, hmem⟩)
          have hnonpos : t + k - 4 ≤ 0 :=
            le_of_lt (lt_of_lt_of_le (sub_lt_sub_right htk_ub 4) (by norm_num : (17 : ℝ) / 8 - 4 ≤ 0))
          rw [hval, abs_of_nonpos hnonpos]
          have hsub : 4 - (17 : ℝ) / 8 < -(t + k - 4) := by linarith
          exact le_of_lt (lt_of_le_of_lt (by norm_num : (3 : ℝ) / 2 ≤ 4 - (17 : ℝ) / 8) hsub)
    exact contDiffAt_const.congr_of_eventuallyEq hev

theorem contMDiff_psi : ContMDiff 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) ∞ psi := by
  intro c
  rw [contMDiffAt_iff]
  have hfun : (extChartAt 𝓘(ℝ, ℝ) (psi c) ∘ psi ∘ (extChartAt 𝓘(ℝ, ℝ) c).symm) =
      fun t : ℝ => psi (CircleL.proj t) := by
    ext t
    simp only [Function.comp_def, CircleL.extChartAt_symm_eq_proj, extChartAt_self_apply,
      modelWithCornersSelf_coe, id_eq]
  have hcont : ContinuousAt psi c := by
    have hcomp : ContinuousAt (fun t : ℝ => psi (CircleL.proj t)) (extChartAt 𝓘(ℝ, ℝ) c c) :=
      contDiff_psi_comp_proj.continuous.continuousAt
    have h1 := hcomp.comp (continuousAt_extChartAt (I := 𝓘(ℝ, ℝ)) c)
    refine h1.congr ?_
    filter_upwards [(isOpen_extChartAt_source (I := 𝓘(ℝ, ℝ)) c).mem_nhds
        (mem_extChartAt_source (I := 𝓘(ℝ, ℝ)) c)] with y hy
    dsimp only [Function.comp_def]
    rw [← CircleL.extChartAt_symm_eq_proj c, (extChartAt 𝓘(ℝ, ℝ) c).left_inv hy]
  refine ⟨hcont, ?_⟩
  rw [hfun]
  exact contDiff_psi_comp_proj.contDiffAt.contDiffWithinAt

/-! ### Torus parameter space `TParam n := Fin n → CircleL 1` as a smooth `n`-manifold -/

abbrev TParam (n : ℕ) : Type := Fin n → CircleL 1

namespace TParam

/-- Componentwise chart `∏_k chartIoo (a k)` on `TParam n = Fin n → CircleL 1`. -/
def chartPi {n : ℕ} (a : Fin n → ℝ) : PartialHomeomorph (TParam n) (Fin n → ℝ) where
  toFun θ k := CircleL.chartIoo (a k) (θ k)
  invFun α k := CircleL.proj (α k)
  source := Set.univ.pi fun k => (CircleL.chartIoo (L := 1) (a k)).source
  target := Set.univ.pi fun k => (CircleL.chartIoo (L := 1) (a k)).target
  map_source' θ hθ k _ := (CircleL.chartIoo (a k)).map_source (hθ k trivial)
  map_target' α hα k _ := (CircleL.chartIoo (a k)).map_target (hα k trivial)
  left_inv' θ hθ := funext fun k => (CircleL.chartIoo (a k)).left_inv (hθ k trivial)
  right_inv' α hα := funext fun k => (CircleL.chartIoo (a k)).right_inv (hα k trivial)
  open_source := isOpen_set_pi finite_univ fun k _ => (CircleL.chartIoo (a k)).open_source
  open_target := isOpen_set_pi finite_univ fun k _ => (CircleL.chartIoo (a k)).open_target
  continuousOn_toFun := by
    rw [continuousOn_pi]
    intro k
    exact (CircleL.chartIoo (a k)).continuousOn_toFun.comp (continuous_apply k).continuousOn
      (fun θ hθ => hθ k trivial)
  continuousOn_invFun := by
    rw [continuousOn_pi]
    intro k
    exact (CircleL.continuous_proj.comp (continuous_apply k)).continuousOn

theorem chartPi_transition_eventuallyEq {n : ℕ} (a b : Fin n → ℝ) (α₀ : Fin n → ℝ)
    (hα₀ : α₀ ∈ ((chartPi a).symm.trans (chartPi b)).source) :
    ∃ v : Fin n → ℝ,
      (fun α => chartPi b ((chartPi a).symm α)) =ᶠ[𝓝 α₀] (fun α => α + v) := by
  have hk : ∀ k : Fin n, ∃ c : ℝ,
      (fun t => CircleL.chartIoo (L := 1) (b k) ((CircleL.chartIoo (a k)).symm t)) =ᶠ[𝓝 (α₀ k)]
        (fun t => t + c) := by
    intro k
    exact CircleL.chartIoo_transition_eventuallyEq (a k) (b k) (α₀ k)
      ⟨hα₀.1 k trivial, hα₀.2 k trivial⟩
  choose v hv using hk
  refine ⟨v, ?_⟩
  have hpi : ∀ k : Fin n, ∀ᶠ α in 𝓝 α₀,
      CircleL.chartIoo (L := 1) (b k) ((CircleL.chartIoo (a k)).symm (α k)) = α k + v k :=
    fun k => (continuous_apply k).continuousAt.eventually (hv k)
  rw [← Filter.eventually_all] at hpi
  filter_upwards [hpi] with α hα
  funext k
  exact hα k

theorem chartPi_mem_contDiffGroupoid {n : ℕ} (a b : Fin n → ℝ) :
    (chartPi a).symm.trans (chartPi b) ∈ contDiffGroupoid ∞ 𝓘(ℝ, Fin n → ℝ) := by
  constructor
  · intro α₀ hα₀
    obtain ⟨v, hev⟩ := chartPi_transition_eventuallyEq a b α₀ hα₀.1
    exact (((contDiff_id.add contDiff_const).contDiffAt).congr_of_eventuallyEq hev).contDiffWithinAt
  · intro α₀ hα₀
    obtain ⟨v, hev⟩ := chartPi_transition_eventuallyEq b a α₀ hα₀.1
    exact (((contDiff_id.add contDiff_const).contDiffAt).congr_of_eventuallyEq hev).contDiffWithinAt

instance instChartedSpace (n : ℕ) : ChartedSpace (Fin n → ℝ) (TParam n) where
  atlas := Set.range (chartPi (n := n))
  chartAt θ := chartPi (fun k => if (θ k).val = (0 : AddCircle (1 : ℝ)) then -1 / 2 else 0)
  mem_chart_source θ k _ := by
    by_cases h0 : (θ k).val = (0 : AddCircle (1 : ℝ))
    · simp only [if_pos h0]
      have hsrc := mem_chart_source ℝ (θ k)
      change θ k ∈ (if (θ k).val = (0 : AddCircle (1 : ℝ)) then CircleL.chartIoo (-1 / 2) else CircleL.chartIoo 0).source at hsrc
      simpa [h0] using hsrc
    · simp only [if_neg h0]
      exact h0
  chart_mem_atlas θ := ⟨_, rfl⟩

instance instIsManifold (n : ℕ) : IsManifold 𝓘(ℝ, Fin n → ℝ) ∞ (TParam n) where
  compatible := by
    rintro _ _ ⟨a, rfl⟩ ⟨b, rfl⟩
    exact chartPi_mem_contDiffGroupoid a b

theorem chartAt_eq_chartPi {n : ℕ} (θ : TParam n) :
    ∃ a : Fin n → ℝ, chartAt (Fin n → ℝ) θ = chartPi a :=
  ⟨_, rfl⟩

theorem extChartAt_symm_eq_proj {n : ℕ} (θ : TParam n) (α : Fin n → ℝ) :
    (extChartAt 𝓘(ℝ, Fin n → ℝ) θ).symm α = fun k => CircleL.proj (α k) := by
  obtain ⟨a, ha⟩ := chartAt_eq_chartPi θ
  simp only [extChartAt, ha, PartialHomeomorph.extend_coe_symm, modelWithCornersSelf_coe_symm,
    Function.comp_def, id_eq]
  rfl

theorem hasMFDerivAt_projPi {n : ℕ} (α₀ : Fin n → ℝ) :
    HasMFDerivAt 𝓘(ℝ, Fin n → ℝ) 𝓘(ℝ, Fin n → ℝ)
      (fun α : Fin n → ℝ => (fun k => CircleL.proj (α k) : TParam n)) α₀
      (ContinuousLinearMap.id ℝ (Fin n → ℝ)) := by
  have hcont : Continuous (fun α : Fin n → ℝ => (fun k => CircleL.proj (α k) : TParam n)) :=
    continuous_pi fun k => CircleL.continuous_proj.comp (continuous_apply k)
  refine ⟨hcont.continuousAt, ?_⟩
  set θ₀ : TParam n := fun k => CircleL.proj (α₀ k)
  obtain ⟨a, ha⟩ := chartAt_eq_chartPi θ₀
  have hmem : ∀ k : Fin n, (CircleL.proj (α₀ k) : CircleL 1) ∈ (CircleL.chartIoo (a k)).source := by
    have hsrc : θ₀ ∈ (chartPi a).source := by rw [← ha]; exact mem_chart_source _ θ₀
    intro k; exact hsrc k trivial
  have hk : ∀ k : Fin n, ∃ c : ℝ,
      (fun t => CircleL.chartIoo (L := 1) (a k) (CircleL.proj t)) =ᶠ[𝓝 (α₀ k)] (fun t => t + c) := by
    intro k
    obtain ⟨c, _, hc⟩ := CircleL.chartIoo_proj_eventuallyEq (a k) (α₀ k) (hmem k)
    exact ⟨c, hc⟩
  choose v hv using hk
  have hev : (fun α : Fin n → ℝ => chartPi a (fun k => CircleL.proj (α k))) =ᶠ[𝓝 α₀] (fun α => α + v) := by
    have hpi : ∀ k : Fin n, ∀ᶠ α in 𝓝 α₀,
        CircleL.chartIoo (L := 1) (a k) (CircleL.proj (α k)) = α k + v k :=
      fun k => (continuous_apply k).continuousAt.eventually (hv k)
    rw [← Filter.eventually_all] at hpi
    filter_upwards [hpi] with α hα
    funext k; exact hα k
  have ha' : chartAt (Fin n → ℝ) (fun k => CircleL.proj (α₀ k) : TParam n) = chartPi a := ha
  have hfun :
      (writtenInExtChartAt 𝓘(ℝ, Fin n → ℝ) 𝓘(ℝ, Fin n → ℝ) α₀
        (fun α : Fin n → ℝ => (fun k => CircleL.proj (α k) : TParam n))) =
      fun α : Fin n → ℝ => chartPi a (fun k => CircleL.proj (α k)) := by
    ext α k
    simp only [writtenInExtChartAt, extChartAt, ha', chartAt_self_eq, Function.comp_def,
      PartialHomeomorph.extend_coe, PartialHomeomorph.extend_coe_symm, modelWithCornersSelf_coe,
      modelWithCornersSelf_coe_symm, PartialHomeomorph.refl_symm, PartialHomeomorph.refl_apply,
      id_eq]
  rw [hfun, ModelWithCorners.range_eq_univ, hasFDerivWithinAt_univ]
  have hderiv : HasFDerivAt (fun α : Fin n → ℝ => α + v) (ContinuousLinearMap.id ℝ (Fin n → ℝ)) α₀ := by
    have h1 := (hasFDerivAt_id (𝕜 := ℝ) α₀).add (hasFDerivAt_const v α₀)
    rwa [add_zero] at h1
  exact hderiv.congr_of_eventuallyEq hev

theorem mfderiv_extChartAt_symm {n : ℕ} (θ : TParam n) (α : Fin n → ℝ)
    (hα : α ∈ (extChartAt 𝓘(ℝ, Fin n → ℝ) θ).target) :
    mfderivWithin 𝓘(ℝ, Fin n → ℝ) 𝓘(ℝ, Fin n → ℝ) (extChartAt 𝓘(ℝ, Fin n → ℝ) θ).symm
      (extChartAt 𝓘(ℝ, Fin n → ℝ) θ).target α =
      ContinuousLinearMap.id ℝ (Fin n → ℝ) := by
  have hfun : (fun β => (extChartAt 𝓘(ℝ, Fin n → ℝ) θ).symm β) =
      fun β => fun k => CircleL.proj (β k) := funext (extChartAt_symm_eq_proj θ)
  have hopen : IsOpen (extChartAt 𝓘(ℝ, Fin n → ℝ) θ).target := isOpen_extChartAt_target θ
  change mfderivWithin 𝓘(ℝ, Fin n → ℝ) 𝓘(ℝ, Fin n → ℝ)
    (fun β => (extChartAt 𝓘(ℝ, Fin n → ℝ) θ).symm β)
    (extChartAt 𝓘(ℝ, Fin n → ℝ) θ).target α = _
  rw [hfun]
  exact (hasMFDerivAt_projPi α).hasMFDerivWithinAt.mfderivWithin (hopen.uniqueMDiffWithinAt hα)

end TParam

/-- Smooth surjection `TParam n → AN.FloerSimplex n` descending `simplexParam n`. -/
def paramMap (n : ℕ) (θ : TParam n) : AN.FloerSimplex n :=
  simplexParam n (fun k => (AddCircle.equivIco (1 : ℝ) 0 (θ k).val).val)

theorem paramMap_proj (n : ℕ) (α : Fin n → ℝ) :
    paramMap n (fun k => CircleL.proj (α k)) = simplexParam n α := by
  apply Subtype.ext
  unfold paramMap simplexParam
  dsimp only
  apply simplexParamVal_periodic
  intro k
  set r := (AddCircle.equivIco (1 : ℝ) 0 ((α k : ℝ) : AddCircle (1 : ℝ))).val
  have hq : (r : AddCircle (1 : ℝ)) = (α k : AddCircle (1 : ℝ)) :=
    (AddCircle.equivIco (1 : ℝ) 0).symm_apply_apply (α k : AddCircle (1 : ℝ))
  have hsub : ((r - α k : ℝ) : AddCircle (1 : ℝ)) = 0 := by
    rw [QuotientAddGroup.mk_sub, hq, sub_self]
  rw [QuotientAddGroup.eq_zero_iff] at hsub
  obtain ⟨m, hm⟩ := hsub
  refine ⟨m, ?_⟩
  have hm' : (m : ℝ) * 1 = r - α k := by simpa [zsmul_eq_mul] using hm
  change r = α k + m
  linarith

theorem paramMap_surjective (n : ℕ) : Function.Surjective (paramMap n) := by
  intro p
  obtain ⟨α, hα⟩ := simplexParam_surjective n p
  exact ⟨fun k => CircleL.proj (α k), (paramMap_proj n α).trans hα⟩

theorem contMDiff_paramMap_val (n : ℕ) :
    ContMDiff 𝓘(ℝ, Fin n → ℝ) 𝓘(ℝ, Fin n → ℝ) ∞ (fun θ : TParam n => (paramMap n θ).val) := by
  intro θ
  rw [contMDiffAt_iff]
  have hfun :
      (extChartAt 𝓘(ℝ, Fin n → ℝ) (paramMap n θ).val ∘ (fun θ' => (paramMap n θ').val) ∘
        (extChartAt 𝓘(ℝ, Fin n → ℝ) θ).symm) = simplexParamVal n := by
    ext α j
    simp only [Function.comp_def, extChartAt_self_apply, modelWithCornersSelf_coe, id_eq]
    rw [TParam.extChartAt_symm_eq_proj, paramMap_proj]
    rfl
  have hcont : ContinuousAt (fun θ' : TParam n => (paramMap n θ').val) θ := by
    have hcomp : ContinuousAt (simplexParamVal n) (extChartAt 𝓘(ℝ, Fin n → ℝ) θ θ) :=
      (contDiff_simplexParamVal n).continuous.continuousAt
    have h1 := hcomp.comp (continuousAt_extChartAt (I := 𝓘(ℝ, Fin n → ℝ)) θ)
    refine h1.congr ?_
    filter_upwards [(isOpen_extChartAt_source (I := 𝓘(ℝ, Fin n → ℝ)) θ).mem_nhds
        (mem_extChartAt_source (I := 𝓘(ℝ, Fin n → ℝ)) θ)] with y hy
    have hsym := (extChartAt 𝓘(ℝ, Fin n → ℝ) θ).left_inv hy
    rw [TParam.extChartAt_symm_eq_proj] at hsym
    conv_rhs => rw [← hsym]
    rw [paramMap_proj]
    rfl
  refine ⟨hcont, ?_⟩
  rw [hfun]
  exact ((contDiff_simplexParamVal n).of_le le_top).contDiffAt.contDiffWithinAt

theorem continuous_paramMap (n : ℕ) : Continuous (paramMap n) :=
  continuous_induced_rng.mpr (contMDiff_paramMap_val n).continuous

/-- Combined smooth map `(s_bar, θ) ↦ morseFlow n (psi s_bar) (paramMap n θ)` into `FloerSimplex n`. -/
def morseFlowParam (n : ℕ) (q : CircleL 4 × TParam n) : AN.FloerSimplex n :=
  morseFlow n (psi q.1) (paramMap n q.2)

theorem contMDiff_morseFlowParam_val (n : ℕ) :
    ContMDiff (𝓘(ℝ, ℝ).prod 𝓘(ℝ, Fin n → ℝ)) 𝓘(ℝ, Fin n → ℝ) ∞
      (fun q : CircleL 4 × TParam n => (morseFlowParam n q).val) := by
  intro q
  rw [contMDiffAt_iff]
  have hcd : ContDiff ℝ ∞
      (fun p : ℝ × (Fin n → ℝ) => (morseFlow n (psi (CircleL.proj p.1)) (simplexParam n p.2)).val) :=
    ((contDiff_morseFlow_simplexParam n).of_le le_top).comp
      ((contDiff_psi_comp_proj.comp contDiff_fst).prod contDiff_snd)
  have hsym : ∀ p : ℝ × (Fin n → ℝ),
      (extChartAt (𝓘(ℝ, ℝ).prod 𝓘(ℝ, Fin n → ℝ)) q).symm p =
        (CircleL.proj p.1, fun k => CircleL.proj (p.2 k)) := by
    intro p
    exact Prod.ext (CircleL.extChartAt_symm_eq_proj q.1 p.1) (TParam.extChartAt_symm_eq_proj q.2 p.2)
  have hfun :
      (extChartAt 𝓘(ℝ, Fin n → ℝ) (morseFlowParam n q).val ∘
        (fun q' => (morseFlowParam n q').val) ∘
        (extChartAt (𝓘(ℝ, ℝ).prod 𝓘(ℝ, Fin n → ℝ)) q).symm) =
      fun p : ℝ × (Fin n → ℝ) => (morseFlow n (psi (CircleL.proj p.1)) (simplexParam n p.2)).val := by
    ext p j
    simp only [Function.comp_def, extChartAt_self_apply, modelWithCornersSelf_coe, id_eq, hsym,
      morseFlowParam, paramMap_proj]
  have hcont : ContinuousAt (fun q' : CircleL 4 × TParam n => (morseFlowParam n q').val) q := by
    have hcomp := hcd.continuous.continuousAt.comp
      (continuousAt_extChartAt (I := 𝓘(ℝ, ℝ).prod 𝓘(ℝ, Fin n → ℝ)) q)
    refine hcomp.congr ?_
    filter_upwards [(isOpen_extChartAt_source (I := 𝓘(ℝ, ℝ).prod 𝓘(ℝ, Fin n → ℝ)) q).mem_nhds
        (mem_extChartAt_source (I := 𝓘(ℝ, ℝ).prod 𝓘(ℝ, Fin n → ℝ)) q)] with y hy
    have hleft := (extChartAt (𝓘(ℝ, ℝ).prod 𝓘(ℝ, Fin n → ℝ)) q).left_inv hy
    rw [hsym] at hleft
    conv_rhs => rw [← hleft]
    simp only [morseFlowParam, paramMap_proj]
    rfl
  refine ⟨hcont, ?_⟩
  rw [hfun]
  exact hcd.contDiffAt.contDiffWithinAt

end ImplicitAtlas.Impl.Full.XP.Completion.HamiltonianFloer.TrajCompactLimitGraphTarget
end
