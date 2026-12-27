import ImplicitAtlas.Impl.Full.GW.GromovBubbling.ClassCollapseRetract.SmoothChart

/-! Sequential gluing of a smooth-chart projection onto an existing partial retraction onto the
central fibre, plus properness-based base neighborhood extraction. -/
noncomputable section
open scoped Manifold ContDiff Topology

namespace ImplicitAtlas.Impl.Full.GW.GromovBubbling.ClassCollapseRetract

open ImplicitAtlas.Full ImplicitAtlas.Full.DM ImplicitAtlas.Full.AN

/-- Every open neighborhood `B0` of `b₀` in `P.B` contains an open neighborhood `B1` of `b₀`
whose closure is compact and contained in `B0`. -/
theorem exists_compact_base_nhds {g m : ℕ} (P : DM.CurvePatch g m) (b₀ : P.B)
    (B0 : Set P.B) (hB0 : IsOpen B0) (hb₀ : b₀ ∈ B0) :
    ∃ B1 : Set P.B, IsOpen B1 ∧ b₀ ∈ B1 ∧ IsCompact (closure B1) ∧ closure B1 ⊆ B0 := by
  haveI : T2Space P.B := P.geom.base_hausdorff
  set χB := chartAt (BaseModel g m) b₀
  set U : Set (BaseModel g m) := χB.target ∩ χB.symm ⁻¹' B0
  have hU_open : IsOpen U := χB.continuousOn_symm.isOpen_inter_preimage χB.open_target hB0
  have hU_mem : χB b₀ ∈ U := by
    refine ⟨mem_chart_target _ b₀, ?_⟩
    show χB.symm (χB b₀) ∈ B0
    rw [χB.left_inv (mem_chart_source _ b₀)]
    exact hb₀
  obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.1 hU_open (χB b₀) hU_mem
  have hcl_sub : Metric.closedBall (χB b₀) (ε / 2) ⊆ U :=
    (Metric.closedBall_subset_ball (half_lt_self hε)).trans hball
  set K : Set P.B := χB.symm '' Metric.closedBall (χB b₀) (ε / 2)
  have hK_comp : IsCompact K :=
    (isCompact_closedBall (χB b₀) (ε / 2)).image_of_continuousOn
      (χB.continuousOn_symm.mono (fun _ h => (hcl_sub h).1))
  have hK_sub : K ⊆ B0 := by
    rintro _ ⟨x, hx, rfl⟩
    exact (hcl_sub hx).2
  set B1 : Set P.B := χB.source ∩ χB ⁻¹' Metric.ball (χB b₀) (ε / 2)
  have hB1_open : IsOpen B1 :=
    χB.continuousOn.isOpen_inter_preimage χB.open_source Metric.isOpen_ball
  have hb1 : b₀ ∈ B1 := ⟨mem_chart_source _ b₀, Metric.mem_ball_self (half_pos hε)⟩
  have hB1_K : B1 ⊆ K := by
    intro b hb
    refine ⟨χB b, Metric.ball_subset_closedBall hb.2, χB.left_inv hb.1⟩
  have hcl_K : closure B1 ⊆ K := closure_minimal hB1_K hK_comp.isClosed
  exact ⟨B1, hB1_open, hb1, hK_comp.of_isClosed_subset isClosed_closure hcl_K, hcl_K.trans hK_sub⟩

/-- By properness of `P.F.proj`, any open neighborhood `Ω` of the central fibre `P.F.fibre b₀`
contains `P.F.proj ⁻¹' V` for some open neighborhood `V` of `b₀`. -/
theorem proper_fibre_nhds {g m : ℕ} (P : DM.CurvePatch g m) (b₀ : P.B)
    (Ω : Set P.T) (hΩ : IsOpen Ω) (hF : P.F.fibre b₀ ⊆ Ω) :
    ∃ V : Set P.B, IsOpen V ∧ b₀ ∈ V ∧ P.F.proj ⁻¹' V ⊆ Ω := by
  haveI : T2Space P.B := P.geom.base_hausdorff
  obtain ⟨B1, hB1_open, hb1, hK_comp, -⟩ :=
    exists_compact_base_nhds P b₀ Set.univ isOpen_univ trivial
  have hpre_comp : IsCompact (P.F.proj ⁻¹' closure B1) := P.proper (closure B1) hK_comp
  have hbad_comp : IsCompact ((P.F.proj ⁻¹' closure B1) \ Ω) := hpre_comp.diff hΩ
  set Z : Set P.B := P.F.proj '' ((P.F.proj ⁻¹' closure B1) \ Ω)
  have hZ_closed : IsClosed Z := (hbad_comp.image P.F.proj_continuous).isClosed
  have hb0_not_Z : b₀ ∉ Z := by
    rintro ⟨y, ⟨-, hyΩ⟩, hyb⟩
    exact hyΩ (hF hyb)
  refine ⟨B1 \ Z, hB1_open.sdiff hZ_closed, ⟨hb1, hb0_not_Z⟩, ?_⟩
  intro y ⟨hyB1, hyZ⟩
  by_contra hyΩ
  exact hyZ ⟨y, ⟨subset_closure hyB1, hyΩ⟩, rfl⟩

/-- Glue the local projection of one `SmoothChart` `C` onto an existing partial retraction
`(Ω, r)` onto the central fibre `F_{b₀}`, extending coverage on `F_{b₀}` by
`C.Φ b₀ '' Metric.closedBall 0 (C.r / 2)` while leaving `r` and preimages of points outside `C.W`
unchanged. -/
theorem glue_smooth_chart {g m : ℕ} (P : DM.CurvePatch g m) (b₀ : P.B)
    (Ω : Set P.T) (hΩ : IsOpen Ω) (r : P.T → P.T)
    (hr_cont : ContinuousOn r Ω)
    (hr_fib : ∀ y ∈ Ω, P.F.proj (r y) = b₀)
    (hr_id : ∀ x ∈ Ω, P.F.proj x = b₀ → r x = x)
    (C : SmoothChart P b₀) :
    ∃ (Ω' : Set P.T) (r' : P.T → P.T),
      IsOpen Ω' ∧
      (Ω ∩ P.F.fibre b₀) ∪ (C.Φ b₀ '' Metric.closedBall 0 (C.r / 2)) ⊆ Ω' ∧
      ContinuousOn r' Ω' ∧
      (∀ y ∈ Ω', P.F.proj (r' y) = b₀) ∧
      (∀ x ∈ Ω', P.F.proj x = b₀ → r' x = x) ∧
      (∀ y ∈ Ω', y ∉ C.W → y ∈ Ω ∧ r' y = r y) ∧
      (∀ y ∈ Ω', r' y ∉ C.W → y ∈ Ω ∧ r' y = r y) := by
  classical
  haveI : T2Space P.T := P.geom.total_hausdorff
  set K_ball : Set ℂ := Metric.closedBall (0 : ℂ) (C.r / 2)
  have hK_ball_sub : K_ball ⊆ Metric.ball (0 : ℂ) C.r :=
    Metric.closedBall_subset_ball (half_lt_self C.hr)
  set F₁ : Set ℂ := K_ball ∩ (C.Φ b₀) ⁻¹' Ωᶜ
  by_cases hF₁_empty : F₁ = ∅
  · -- `C.Φ b₀ '' K_ball` is already covered by `Ω`; nothing to modify!
    refine ⟨Ω, r, hΩ, ?_, hr_cont, hr_fib, hr_id, fun _ hy _ => ⟨hy, rfl⟩, fun _ hy _ => ⟨hy, rfl⟩⟩
    rintro p (⟨hpΩ, -⟩ | ⟨t, ht, rfl⟩)
    · exact hpΩ
    · by_contra hnot
      have : t ∈ F₁ := ⟨ht, hnot⟩
      rw [hF₁_empty] at this
      exact this
  · have hF₁_ne : F₁.Nonempty := Set.nonempty_iff_ne_empty.mpr hF₁_empty
    have hΦ0_cont : ContinuousOn (C.Φ b₀) K_ball := by
      have h1 : ContinuousOn (fun t : ℂ => (b₀, t)) K_ball :=
        continuousOn_const.prod continuousOn_id
      exact C.hΦ_cont.comp h1 (fun t ht => ⟨C.hb₀, hK_ball_sub ht⟩)
    have hF₁_closed : IsClosed F₁ :=
      hΦ0_cont.preimage_isClosed_of_isClosed (isCompact_closedBall (0 : ℂ) (C.r / 2)).isClosed
        hΩ.isClosed_compl
    have hF₁_comp : IsCompact F₁ :=
      (isCompact_closedBall (0 : ℂ) (C.r / 2)).of_isClosed_subset hF₁_closed Set.inter_subset_left
    set δ : ℝ := C.r / 10
    have hδ : 0 < δ := div_pos C.hr (by norm_num)
    have hdist_bound : ∀ t : ℂ, Metric.infDist t F₁ ≤ 2 * δ →
        t ∈ Metric.closedBall (0 : ℂ) (3 * C.r / 4) := by
      intro t ht
      obtain ⟨s, hsF₁, hts⟩ := hF₁_comp.exists_infDist_eq_dist hF₁_ne t
      have hs_norm : ‖s‖ ≤ C.r / 2 := by
        simpa [K_ball, Metric.mem_closedBall, dist_zero_right] using hsF₁.1
      have hdist_ts : ‖t - s‖ ≤ 2 * δ := by
        rw [← dist_eq_norm, ← hts]; exact ht
      rw [Metric.mem_closedBall, dist_zero_right]
      calc ‖t‖ = ‖(t - s) + s‖ := by rw [sub_add_cancel]
        _ ≤ ‖t - s‖ + ‖s‖ := norm_add_le _ _
        _ ≤ 2 * δ + C.r / 2 := add_le_add hdist_ts hs_norm
        _ ≤ 3 * C.r / 4 := by dsimp [δ]; linarith [C.hr]
    set χ : ℂ → ℝ := fun t => max 0 (min 1 (2 - Metric.infDist t F₁ / δ))
    have hχ_cont : Continuous χ :=
      continuous_const.max (continuous_const.min
        (continuous_const.sub ((Metric.continuous_infDist_pt F₁).div_const δ)))
    have hχ_nonneg : ∀ t, 0 ≤ χ t := fun _ => le_max_left _ _
    have hχ_le_one : ∀ t, χ t ≤ 1 := fun _ => max_le (by norm_num) (min_le_left _ _)
    have hχ_one : ∀ t, Metric.infDist t F₁ < δ → χ t = 1 := by
      intro t ht
      have h1 : 1 ≤ 2 - Metric.infDist t F₁ / δ := by
        have : Metric.infDist t F₁ / δ < 1 := (div_lt_one hδ).mpr ht
        linarith
      simp [χ, min_eq_left h1]
    have hχ_zero : ∀ t, 2 * δ < Metric.infDist t F₁ → χ t = 0 := by
      intro t ht
      have h1 : 2 - Metric.infDist t F₁ / δ ≤ 0 := by
        have : 2 < Metric.infDist t F₁ / δ := (lt_div_iff₀ hδ).mpr ht
        linarith
      have h2 : min 1 (2 - Metric.infDist t F₁ / δ) ≤ 0 := (min_le_right _ _).trans h1
      simp [χ, max_eq_left h2]
    obtain ⟨B1, hB1_open, hb1, hKB_comp, hKB_sub⟩ :=
      exists_compact_base_nhds P b₀ C.B0 C.hB0 C.hb₀
    set S_col : Set ℂ :=
      Metric.closedBall (0 : ℂ) (3 * C.r / 4) ∩ {t | Metric.infDist t F₁ ≤ 2 * δ}
    have hS_col_closed : IsClosed S_col :=
      (isCompact_closedBall (0 : ℂ) (3 * C.r / 4)).isClosed.inter
        (isClosed_le (Metric.continuous_infDist_pt F₁) continuous_const)
    have hS_col_comp : IsCompact S_col :=
      (isCompact_closedBall (0 : ℂ) (3 * C.r / 4)).of_isClosed_subset hS_col_closed
        Set.inter_subset_left
    have hS_col_ball : S_col ⊆ Metric.ball (0 : ℂ) C.r := fun t ht =>
      Metric.closedBall_subset_ball (by linarith [C.hr]) ht.1
    set L : Set P.T := (fun q : P.B × ℂ => C.Φ q.1 q.2) '' (closure B1 ×ˢ S_col)
    have hL_comp : IsCompact L :=
      (hKB_comp.prod hS_col_comp).image_of_continuousOn
        (C.hΦ_cont.mono (Set.prod_mono hKB_sub hS_col_ball))
    have hL_closed : IsClosed L := hL_comp.isClosed
    have hL_sub_W : L ⊆ C.W := by
      rintro _ ⟨⟨b, t⟩, ⟨hb, ht⟩, rfl⟩
      exact C.hΦ_mem b (hKB_sub hb) t (hS_col_ball ht)
    -- Three open pieces covering the new domain
    set A1 : Set P.T :=
      C.W ∩ P.F.proj ⁻¹' B1 ∩ C.τ ⁻¹' {t | Metric.infDist t F₁ < δ}
    set A2 : Set P.T := (Ω ∩ P.F.proj ⁻¹' B1) \ L
    set A3 : Set P.T := Ω ∩ C.W ∩ P.F.proj ⁻¹' B1 ∩ r ⁻¹' C.W
    have hA1_open : IsOpen A1 := by
      have h1 : IsOpen (C.W ∩ C.τ ⁻¹' {t | Metric.infDist t F₁ < δ}) :=
        C.hτ_hol.continuousOn.isOpen_inter_preimage C.hW
          (isOpen_lt (Metric.continuous_infDist_pt F₁) continuous_const)
      have heq : A1 = (C.W ∩ C.τ ⁻¹' {t | Metric.infDist t F₁ < δ}) ∩ P.F.proj ⁻¹' B1 := by
        ext y; simp only [A1, Set.mem_inter_iff]; tauto
      rw [heq]
      exact h1.inter (hB1_open.preimage P.F.proj_continuous)
    have hA2_open : IsOpen A2 :=
      (hΩ.inter (hB1_open.preimage P.F.proj_continuous)).sdiff hL_closed
    have hA3_open : IsOpen A3 := by
      have h1 : IsOpen (Ω ∩ r ⁻¹' C.W) := hr_cont.isOpen_inter_preimage hΩ C.hW
      have heq : A3 = (Ω ∩ r ⁻¹' C.W) ∩ C.W ∩ P.F.proj ⁻¹' B1 := by
        ext y; simp only [A3, Set.mem_inter_iff]; tauto
      rw [heq]
      exact (h1.inter C.hW).inter (hB1_open.preimage P.F.proj_continuous)
    have hA1_disj_A2 : Disjoint A1 A2 := by
      rw [Set.disjoint_left]
      intro y hy1 hy2
      apply hy2.2
      refine ⟨(P.F.proj y, C.τ y), ⟨subset_closure hy1.1.2, ?_⟩, C.hW_inv y hy1.1.1⟩
      have hlt1 : Metric.infDist (C.τ y) F₁ < δ := hy1.2
      have hlt : Metric.infDist (C.τ y) F₁ ≤ 2 * δ := by linarith
      exact ⟨hdist_bound (C.τ y) hlt, hlt⟩
    set Ω' : Set P.T := A1 ∪ A2 ∪ A3
    have hΩ'_open : IsOpen Ω' := (hA1_open.union hA2_open).union hA3_open
    set blend : P.T → ℂ := fun y =>
      (1 - χ (C.τ y)) • C.τ (r y) + χ (C.τ y) • C.τ y
    set r' : P.T → P.T := fun y =>
      if y ∈ A3 then C.Φ b₀ (blend y)
      else if y ∈ A1 then C.Φ b₀ (C.τ y)
      else r y
    have hblend_ball : ∀ y ∈ A3, blend y ∈ Metric.ball (0 : ℂ) C.r := by
      intro y hy
      exact (convex_ball (0 : ℂ) C.r) (C.hW_τ (r y) hy.2) (C.hW_τ y hy.1.1.2)
        (sub_nonneg.mpr (hχ_le_one _)) (hχ_nonneg _) (sub_add_cancel _ _)
    have hr'_eq_A3 : ∀ y ∈ A3, r' y = C.Φ b₀ (blend y) := fun y hy => if_pos hy
    have hr'_eq_A1 : ∀ y ∈ A1, r' y = C.Φ b₀ (C.τ y) := by
      intro y hy
      by_cases hy3 : y ∈ A3
      · rw [hr'_eq_A3 y hy3]
        simp only [blend, hχ_one (C.τ y) hy.2, sub_self, zero_smul, one_smul, zero_add]
      · simp only [r', if_neg hy3, if_pos hy]
    have hr'_eq_A2 : ∀ y ∈ A2, r' y = r y := by
      intro y hy
      have hy1 : y ∉ A1 := fun h => Set.disjoint_left.mp hA1_disj_A2 h hy
      by_cases hy3 : y ∈ A3
      · rw [hr'_eq_A3 y hy3]
        have hgt : 2 * δ < Metric.infDist (C.τ y) F₁ := by
          by_contra hle
          push_neg at hle
          apply hy.2
          refine ⟨(P.F.proj y, C.τ y), ⟨subset_closure hy.1.2, hdist_bound _ hle, hle⟩,
            C.hW_inv y hy3.1.1.2⟩
        simp only [blend, hχ_zero (C.τ y) hgt, sub_zero, one_smul, zero_smul, add_zero]
        have hproj_ry : P.F.proj (r y) = b₀ := hr_fib y hy.1.1
        have hinv := C.hW_inv (r y) hy3.2
        rwa [hproj_ry] at hinv
      · simp only [r', if_neg hy3, if_neg hy1]
    have hr'_cont_A1 : ContinuousOn r' A1 := by
      have h1 : ContinuousOn (fun y => C.Φ b₀ (C.τ y)) A1 := by
        have hτ : ContinuousOn C.τ A1 := C.hτ_hol.continuousOn.mono (fun _ h => h.1.1)
        exact C.hΦ_cont.comp (continuousOn_const.prod hτ)
          (fun y hy => ⟨C.hb₀, C.hW_τ y hy.1.1⟩)
      exact h1.congr hr'_eq_A1
    have hr'_cont_A2 : ContinuousOn r' A2 :=
      (hr_cont.mono (fun _ h => h.1.1)).congr hr'_eq_A2
    have hr'_cont_A3 : ContinuousOn r' A3 := by
      have hτ_y : ContinuousOn C.τ A3 := C.hτ_hol.continuousOn.mono (fun _ h => h.1.1.2)
      have hτ_ry : ContinuousOn (fun y => C.τ (r y)) A3 :=
        C.hτ_hol.continuousOn.comp (hr_cont.mono (fun _ h => h.1.1.1)) (fun _ h => h.2)
      have hχ_y : ContinuousOn (fun y => χ (C.τ y)) A3 := hχ_cont.comp_continuousOn hτ_y
      have hbl : ContinuousOn blend A3 :=
        ((continuousOn_const.sub hχ_y).smul hτ_ry).add (hχ_y.smul hτ_y)
      have h1 : ContinuousOn (fun y => C.Φ b₀ (blend y)) A3 :=
        C.hΦ_cont.comp (continuousOn_const.prod hbl) (fun y hy => ⟨C.hb₀, hblend_ball y hy⟩)
      exact h1.congr hr'_eq_A3
    have hr'_cont : ContinuousOn r' Ω' := by
      rw [continuousOn_iff_continuous_restrict]
      -- Easier: check `ContinuousWithinAt` at each point of `Ω' = A1 ∪ A2 ∪ A3` via openness!
      rw [← continuousOn_iff_continuous_restrict]
      intro y hy
      rcases hy with (hy1 | hy2) | hy3
      · exact (hr'_cont_A1.continuousAt (hA1_open.mem_nhds hy1)).continuousWithinAt
      · exact (hr'_cont_A2.continuousAt (hA2_open.mem_nhds hy2)).continuousWithinAt
      · exact (hr'_cont_A3.continuousAt (hA3_open.mem_nhds hy3)).continuousWithinAt
    refine ⟨Ω', r', hΩ'_open, ?_, hr'_cont, ?_, ?_, ?_, ?_⟩
    · -- Coverage: `(Ω ∩ F₀) ∪ (C.Φ b₀ '' K_ball) ⊆ Ω'`
      rintro p (⟨hpΩ, hpF⟩ | ⟨t, ht, rfl⟩)
      · by_cases hpW : p ∈ C.W
        · refine Or.inr ⟨⟨⟨hpΩ, hpW⟩, by show P.F.proj p ∈ B1; rw [hpF]; exact hb1⟩, ?_⟩
          show r p ∈ C.W
          rw [hr_id p hpΩ hpF]
          exact hpW
        · refine Or.inl (Or.inr ⟨⟨hpΩ, by show P.F.proj p ∈ B1; rw [hpF]; exact hb1⟩,
            fun hpL => hpW (hL_sub_W hpL)⟩)
      · by_cases hpΩ : C.Φ b₀ t ∈ Ω
        · have hpW : C.Φ b₀ t ∈ C.W := C.hΦ_mem b₀ C.hb₀ t (hK_ball_sub ht)
          have hpF : P.F.proj (C.Φ b₀ t) = b₀ := C.hΦ_proj b₀ C.hb₀ t (hK_ball_sub ht)
          refine Or.inr ⟨⟨⟨hpΩ, hpW⟩, by show P.F.proj (C.Φ b₀ t) ∈ B1; rw [hpF]; exact hb1⟩, ?_⟩
          show r (C.Φ b₀ t) ∈ C.W
          rw [hr_id _ hpΩ hpF]
          exact hpW
        · refine Or.inl (Or.inl ⟨⟨C.hΦ_mem b₀ C.hb₀ t (hK_ball_sub ht), ?_⟩, ?_⟩)
          · show P.F.proj (C.Φ b₀ t) ∈ B1
            rw [C.hΦ_proj b₀ C.hb₀ t (hK_ball_sub ht)]; exact hb1
          · show Metric.infDist (C.τ (C.Φ b₀ t)) F₁ < δ
            have htF₁ : t ∈ F₁ := ⟨ht, hpΩ⟩
            rw [C.hΦ_τ b₀ C.hb₀ t (hK_ball_sub ht), Metric.infDist_zero_of_mem htF₁]
            exact hδ
    · -- Maps into `F_{b₀}`
      intro y hy
      rcases hy with (hy1 | hy2) | hy3
      · rw [hr'_eq_A1 y hy1]; exact C.hΦ_proj b₀ C.hb₀ (C.τ y) (C.hW_τ y hy1.1.1)
      · rw [hr'_eq_A2 y hy2]; exact hr_fib y hy2.1.1
      · rw [hr'_eq_A3 y hy3]; exact C.hΦ_proj b₀ C.hb₀ (blend y) (hblend_ball y hy3)
    · -- Identity on `F_{b₀} ∩ Ω'`
      intro x hx hxF
      rcases hx with (hx1 | hx2) | hx3
      · rw [hr'_eq_A1 x hx1]
        have hinv := C.hW_inv x hx1.1.1
        rwa [hxF] at hinv
      · rw [hr'_eq_A2 x hx2]; exact hr_id x hx2.1.1 hxF
      · rw [hr'_eq_A3 x hx3]
        have hrx : r x = x := hr_id x hx3.1.1.1 hxF
        have hbl : blend x = C.τ x := by
          simp only [blend, hrx, ← add_smul, sub_add_cancel, one_smul]
        rw [hbl]
        have hinv := C.hW_inv x hx3.1.1.2
        rwa [hxF] at hinv
    · -- Unchanged for `y ∉ C.W`
      intro y hy hyW
      rcases hy with (hy1 | hy2) | hy3
      · exact absurd hy1.1.1 hyW
      · exact ⟨hy2.1.1, hr'_eq_A2 y hy2⟩
      · exact absurd hy3.1.1.2 hyW
    · -- Preimages of points outside `C.W` unchanged
      intro y hy hryW
      rcases hy with (hy1 | hy2) | hy3
      · rw [hr'_eq_A1 y hy1] at hryW
        exact absurd (C.hΦ_mem b₀ C.hb₀ (C.τ y) (C.hW_τ y hy1.1.1)) hryW
      · exact ⟨hy2.1.1, hr'_eq_A2 y hy2⟩
      · rw [hr'_eq_A3 y hy3] at hryW
        exact absurd (C.hΦ_mem b₀ C.hb₀ (blend y) (hblend_ball y hy3)) hryW

end ImplicitAtlas.Impl.Full.GW.GromovBubbling.ClassCollapseRetract
end
