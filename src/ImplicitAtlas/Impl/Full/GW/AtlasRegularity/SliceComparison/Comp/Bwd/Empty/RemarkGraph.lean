import ImplicitAtlas.Impl.Full.GW.GromovBubbling.ClassBiholo.Basic
import ImplicitAtlas.Impl.Full.GW.AtlasRegularity.SliceComparison.Comp.Bwd.Empty.Remark
import ImplicitAtlas.Impl.Full.GW.AtlasRegularity.SliceComparison.Comp.Bwd.Empty.GromovLift

/-!
# Remarking Graph Closeness and Empty-Index Slice Solution Construction

Provides three modular helpers for `LocalSurj`:
1. `remark_graph_close`: compact-cover Hausdorff continuity of graphs transported along a
   continuous local remarking `F_rem : PatchLabels Q r × Q.T → P.T`;
2. `solutions_nhds_basis`: when `IsEmpty ι`, any open neighborhood of `t` in `S.Solutions`
   contains a basic `(U_B, δ)` base-and-Hausdorff-graph neighborhood;
3. `build_solution_from_remark`: constructs `t' : S.Solutions` with
   `S.Same t' ((emptyEquiv.symm) b.classOf)` from a rigidified lift `(q, b, κ)` and remarking
   isomorphism `i`.
-/

noncomputable section
open Set Filter Metric
open scoped Topology Manifold ContDiff Classical
open ImplicitAtlas.Full ImplicitAtlas.Full.DM ImplicitAtlas.Full.GW ImplicitAtlas.Full.GW.Vertical
open ImplicitAtlas.Impl.Full.XP.Completion.CurveFamilies
open ImplicitAtlas.Impl.Full.GW.AtlasRegularity.SliceComparison.Comp.Bwd.Empty.ChartPDE
open ImplicitAtlas.Impl.Full.GW.AtlasRegularity.SliceComparison.Comp.Bwd.Empty.GromovLift

namespace ImplicitAtlas.Impl.Full.GW.AtlasRegularity.SliceComparison.Comp.Bwd.Empty.RemarkGraph

section MetricCover

variable {X : Type} [TopologicalSpace X]

set_option maxHeartbeats 1200000 in
/-- Continuity of graph transport along a continuous local remarking `F_rem`:
graphs close to `u₀` in `gm` transport to graphs close to `F_rem(⟨q₀, y₀⟩, ·)` in `pm`. -/
theorem remark_graph_close {g n ℓ r : ℕ}
    (Q : CurvePatch g (n + ℓ)) (P : CurvePatch g (n + r))
    (gm : AN.GraphMetric Q.T X) (pm : AN.GraphMetric P.T X)
    (U_rem : Set (PatchLabels Q r)) (F_rem : PatchLabels Q r × Q.T → P.T)
    (hU_open : @IsOpen (PatchLabels Q r) (Label.labelTop Q r) U_rem)
    (hF_cont : @ContinuousOn (PatchLabels Q r × Q.T) P.T
      (@instTopologicalSpaceProd (PatchLabels Q r) Q.T (Label.labelTop Q r) _) _
      F_rem (Label.domain (P := Q) U_rem))
    (q₀ : Q.B) (y₀ : Fin r → (Q.obj q₀).val.curve.C)
    (hz₀ : (⟨q₀, y₀⟩ : PatchLabels Q r) ∈ U_rem)
    (u₀ : Q.F.fibre q₀ → X) (hu₀_cont : Continuous u₀)
    {δ_P : ℝ} (hδ_P : 0 < δ_P) :
    ∃ (U_Q : Set Q.B) (W_j : Fin r → Set Q.T) (δ_Q : ℝ),
      IsOpen U_Q ∧ q₀ ∈ U_Q ∧
      (∀ j, IsOpen (W_j j) ∧ (Q.realise q₀ (y₀ j)).val ∈ W_j j) ∧
      0 < δ_Q ∧
      ∀ (q : Q.B), q ∈ U_Q → ∀ (y : Fin r → (Q.obj q).val.curve.C),
        (∀ j, (Q.realise q (y j)).val ∈ W_j j) →
        (⟨q, y⟩ : PatchLabels Q r) ∈ U_rem ∧
        ∀ (u : Q.F.fibre q → X),
          gm.hausdorffEdist (Set.range fun w : Q.F.fibre q => (w.1, u w))
            (Set.range fun w : Q.F.fibre q₀ => (w.1, u₀ w)) < ENNReal.ofReal δ_Q →
          pm.hausdorffEdist
            (Set.range fun w : Q.F.fibre q => (F_rem (⟨q, y⟩, w.1), u w))
            (Set.range fun w : Q.F.fibre q₀ => (F_rem (⟨q₀, y₀⟩, w.1), u₀ w)) <
            ENNReal.ofReal δ_P := by
  letI : TopologicalSpace (PatchLabels Q r) := Label.labelTop Q r
  let z₀ : PatchLabels Q r := ⟨q₀, y₀⟩
  have unpack_label : ∀ V : Set (PatchLabels Q r), IsOpen V → z₀ ∈ V →
      ∃ (U_B : Set Q.B) (W : Fin r → Set Q.T),
        IsOpen U_B ∧ q₀ ∈ U_B ∧
        (∀ j, IsOpen (W j) ∧ (Q.realise q₀ (y₀ j)).val ∈ W j) ∧
        ∀ (q : Q.B) (y : Fin r → (Q.obj q).val.curve.C),
          q ∈ U_B → (∀ j, (Q.realise q (y j)).val ∈ W j) → (⟨q, y⟩ : PatchLabels Q r) ∈ V := by
    intro V hV hzV
    obtain ⟨S_prod, hS_open, hS_eq⟩ := isOpen_induced_iff.mp hV
    have hmem : (q₀, fun j => (Q.realise q₀ (y₀ j)).val) ∈ S_prod := by
      rw [← hS_eq] at hzV; exact hzV
    obtain ⟨U_B, W_pi, hUB_open, hWpi_open, hq₀_UB, hy₀_Wpi, hsub⟩ :=
      isOpen_prod_iff.mp hS_open _ _ hmem
    obtain ⟨I, u, hu, hI_sub⟩ := isOpen_pi_iff.mp hWpi_open _ hy₀_Wpi
    refine ⟨U_B, fun j => if j ∈ I then u j else Set.univ, hUB_open, hq₀_UB, ?_, ?_⟩
    · intro j
      by_cases hj : j ∈ I
      · simp only [if_pos hj]; exact hu j hj
      · simp only [if_neg hj]; exact ⟨isOpen_univ, mem_univ _⟩
    · intro q y hq hy
      rw [← hS_eq]
      refine hsub ⟨hq, hI_sub fun j hj => ?_⟩
      have h := hy j
      dsimp only at h
      rw [if_pos (Finset.mem_coe.mp hj)] at h
      exact h
  have hlocal : ∀ p : Q.F.fibre q₀,
      ∃ (U_B : Set Q.B) (W : Fin r → Set Q.T) (rad : ℝ),
        IsOpen U_B ∧ q₀ ∈ U_B ∧
        (∀ j, IsOpen (W j) ∧ (Q.realise q₀ (y₀ j)).val ∈ W j) ∧
        0 < rad ∧
        (∀ (q : Q.B) (y : Fin r → (Q.obj q).val.curve.C),
          q ∈ U_B → (∀ j, (Q.realise q (y j)).val ∈ W j) → (⟨q, y⟩ : PatchLabels Q r) ∈ U_rem) ∧
        ∀ (q : Q.B) (y : Fin r → (Q.obj q).val.curve.C),
          q ∈ U_B → (∀ j, (Q.realise q (y j)).val ∈ W j) →
          ∀ (pt : Q.T) (x : X), Q.F.proj pt = q →
            @dist _ gm.metric.toDist (pt, x) (p.1, u₀ p) < rad →
            @dist _ pm.metric.toDist (F_rem (⟨q, y⟩, pt), x) (F_rem (z₀, p.1), u₀ p) < δ_P / 4 := by
    intro p
    have hball_P : @IsOpen (P.T × X) inferInstance
        (@Metric.ball (P.T × X) pm.metric.toPseudoMetricSpace (F_rem (z₀, p.1), u₀ p) (δ_P / 4)) := by
      rw [← pm.compatible]
      exact @Metric.isOpen_ball (P.T × X) pm.metric.toPseudoMetricSpace _ _
    have hcenter_P : (F_rem (z₀, p.1), u₀ p) ∈
        @Metric.ball (P.T × X) pm.metric.toPseudoMetricSpace (F_rem (z₀, p.1), u₀ p) (δ_P / 4) :=
      @Metric.mem_ball_self (P.T × X) pm.metric.toPseudoMetricSpace _ _ (by linarith)
    obtain ⟨V_P, V_X, hVP_open, hVX_open, hFp_VP, hu₀p_VX, hVPX_sub⟩ :=
      isOpen_prod_iff.mp hball_P (F_rem (z₀, p.1)) (u₀ p) hcenter_P
    have hmem_dom : (z₀, p.1) ∈ Label.domain (P := Q) U_rem := ⟨hz₀, p.2⟩
    have hpre : F_rem ⁻¹' V_P ∈ 𝓝[Label.domain (P := Q) U_rem] (z₀, p.1) :=
      hF_cont (z₀, p.1) hmem_dom (hVP_open.mem_nhds hFp_VP)
    obtain ⟨N, hN_nhds, hN_sub⟩ := mem_nhdsWithin_iff_exists_mem_nhds_inter.mp hpre
    obtain ⟨V_L, hVL_nhds, V_T, hVT_nhds, hVLT_sub⟩ := mem_nhds_prod_iff.mp hN_nhds
    have hVL'_open : IsOpen (interior V_L ∩ U_rem) := isOpen_interior.inter hU_open
    have hz₀_VL' : z₀ ∈ interior V_L ∩ U_rem := ⟨mem_interior_iff_mem_nhds.mpr hVL_nhds, hz₀⟩
    obtain ⟨U_B, W, hUB_open, hq₀_UB, hW_prop, hUW_sub⟩ := unpack_label _ hVL'_open hz₀_VL'
    have hVTX_open : @IsOpen (Q.T × X) gm.metric.toUniformSpace.toTopologicalSpace
        (interior V_T ×ˢ V_X) := by
      rw [gm.compatible]
      exact isOpen_interior.prod hVX_open
    have hp_VTX : (p.1, u₀ p) ∈ interior V_T ×ˢ V_X :=
      ⟨mem_interior_iff_mem_nhds.mpr hVT_nhds, hu₀p_VX⟩
    obtain ⟨rad, hrad_pos, hrad_sub⟩ :=
      (@Metric.isOpen_iff (Q.T × X) gm.metric.toPseudoMetricSpace _).mp hVTX_open _ hp_VTX
    refine ⟨U_B, W, rad, hUB_open, hq₀_UB, hW_prop, hrad_pos,
      fun q y hq hy => (hUW_sub q y hq hy).2, ?_⟩
    intro q y hq hy pt x hpt hdist
    have hqy_mem := hUW_sub q y hq hy
    have hptx : (pt, x) ∈ interior V_T ×ˢ V_X := hrad_sub hdist
    have hdom_mem : ((⟨q, y⟩ : PatchLabels Q r), pt) ∈ Label.domain (P := Q) U_rem :=
      ⟨hqy_mem.2, hpt⟩
    have hN_mem : ((⟨q, y⟩ : PatchLabels Q r), pt) ∈ N :=
      hVLT_sub ⟨interior_subset hqy_mem.1, interior_subset hptx.1⟩
    have hFp : F_rem (⟨q, y⟩, pt) ∈ V_P := hN_sub ⟨hN_mem, hdom_mem⟩
    exact hVPX_sub ⟨hFp, hptx.2⟩
  choose U_Bp Wp radp hUBp_open hq₀_UBp hWp_prop hradp_pos hUrem_p hdist_p using hlocal
  obtain ⟨U_B₀, W₀, hUB₀_open, hq₀_UB₀, hW₀_prop, hUW₀_sub⟩ := unpack_label U_rem hU_open hz₀
  haveI : CompactSpace (Q.F.fibre q₀) := by
    haveI : CompactSpace (Q.geom.norm q₀).surface.carrier := (Q.geom.norm q₀).surface.compact
    rw [← isCompact_univ_iff, ← (Q.geom.norm q₀).onto.range_eq]
    exact isCompact_range (Q.geom.norm q₀).continuous
  let O : Q.F.fibre q₀ → Set (Q.F.fibre q₀) := fun p =>
    {p' | @dist _ gm.metric.toDist (p'.1, u₀ p') (p.1, u₀ p) < radp p / 2}
  have hO_open : ∀ p, IsOpen (O p) := fun p => by
    have hball : @IsOpen (Q.T × X) inferInstance
        (@Metric.ball (Q.T × X) gm.metric.toPseudoMetricSpace (p.1, u₀ p) (radp p / 2)) := by
      rw [← gm.compatible]
      exact @Metric.isOpen_ball (Q.T × X) gm.metric.toPseudoMetricSpace _ _
    exact hball.preimage (continuous_subtype_val.prod_mk hu₀_cont)
  obtain ⟨t, ht_cov⟩ := isCompact_univ.elim_finite_subcover O hO_open
    (fun p _ => mem_iUnion.mpr ⟨p, by
      show @dist _ gm.metric.toDist (p.1, u₀ p) (p.1, u₀ p) < radp p / 2
      rw [@dist_self _ gm.metric.toPseudoMetricSpace]
      exact half_pos (hradp_pos p)⟩)
  let U_Q : Set Q.B := U_B₀ ∩ ⋂ p ∈ t, U_Bp p
  let W_j : Fin r → Set Q.T := fun j => W₀ j ∩ ⋂ p ∈ t, Wp p j
  let δ_Q : ℝ := if ht : t.Nonempty then t.inf' ht (fun p => radp p / 2) else 1
  have hUQ_open : IsOpen U_Q :=
    hUB₀_open.inter (isOpen_biInter_finset fun p _ => hUBp_open p)
  have hq₀_UQ : q₀ ∈ U_Q := ⟨hq₀_UB₀, mem_iInter₂.mpr fun p _ => hq₀_UBp p⟩
  have hWj_prop : ∀ j, IsOpen (W_j j) ∧ (Q.realise q₀ (y₀ j)).val ∈ W_j j := fun j =>
    ⟨(hW₀_prop j).1.inter (isOpen_biInter_finset fun p _ => (hWp_prop p j).1),
     ⟨(hW₀_prop j).2, mem_iInter₂.mpr fun p _ => (hWp_prop p j).2⟩⟩
  have hδQ_pos : 0 < δ_Q := by
    dsimp only [δ_Q]
    split_ifs with ht
    · exact (Finset.lt_inf'_iff ht).mpr fun p _ => half_pos (hradp_pos p)
    · norm_num
  refine ⟨U_Q, W_j, δ_Q, hUQ_open, hq₀_UQ, hWj_prop, hδQ_pos, ?_⟩
  intro q hq y hy
  refine ⟨hUW₀_sub q y hq.1 (fun j => (hy j).1), fun u hhd => ?_⟩
  by_cases ht : t.Nonempty
  · have hδQ_le : ∀ p ∈ t, δ_Q ≤ radp p / 2 := fun p hp => by
      dsimp only [δ_Q]; rw [dif_pos ht]; exact Finset.inf'_le _ hp
    have hhd_le : pm.hausdorffEdist
        (Set.range fun w : Q.F.fibre q => (F_rem (⟨q, y⟩, w.1), u w))
        (Set.range fun w : Q.F.fibre q₀ => (F_rem (z₀, w.1), u₀ w)) ≤
        ENNReal.ofReal (δ_P / 2) := by
      letI : MetricSpace (P.T × X) := pm.metric
      unfold AN.GraphMetric.hausdorffEdist
      refine EMetric.hausdorffEdist_le_of_infEdist ?_ ?_
      · rintro _ ⟨w, rfl⟩
        have hdw_ex : ∃ w₀ : Q.F.fibre q₀,
            @dist _ gm.metric.toDist (w.1, u w) (w₀.1, u₀ w₀) < δ_Q := by
          letI : MetricSpace (Q.T × X) := gm.metric
          have hmem_w : (w.1, u w) ∈ Set.range (fun w : Q.F.fibre q => (w.1, u w)) := ⟨w, rfl⟩
          have hinf : EMetric.infEdist (w.1, u w)
              (Set.range fun w₀ : Q.F.fibre q₀ => (w₀.1, u₀ w₀)) < ENNReal.ofReal δ_Q :=
            lt_of_le_of_lt (EMetric.infEdist_le_hausdorffEdist_of_mem hmem_w) hhd
          obtain ⟨_, ⟨w₀, rfl⟩, hed⟩ := EMetric.infEdist_lt_iff.mp hinf
          rw [edist_dist] at hed
          exact ⟨w₀, (ENNReal.ofReal_lt_ofReal_iff hδQ_pos).mp hed⟩
        obtain ⟨w₀, hdw⟩ := hdw_ex
        obtain ⟨p, hp_t, hw₀_p⟩ := mem_iUnion₂.mp (ht_cov (mem_univ w₀))
        have hwp : @dist _ gm.metric.toDist (w.1, u w) (p.1, u₀ p) < radp p := by
          calc @dist _ gm.metric.toDist (w.1, u w) (p.1, u₀ p)
              ≤ @dist _ gm.metric.toDist (w.1, u w) (w₀.1, u₀ w₀) +
                @dist _ gm.metric.toDist (w₀.1, u₀ w₀) (p.1, u₀ p) :=
                @dist_triangle _ gm.metric.toPseudoMetricSpace _ _ _
            _ < δ_Q + radp p / 2 := add_lt_add hdw hw₀_p
            _ ≤ radp p / 2 + radp p / 2 := add_le_add_right (hδQ_le p hp_t) _
            _ = radp p := add_halves _
        have hpm := hdist_p p q y (mem_iInter₂.mp hq.2 p hp_t)
          (fun j => mem_iInter₂.mp (hy j).2 p hp_t) w.1 (u w) w.2 hwp
        refine le_trans (EMetric.infEdist_le_edist_of_mem ⟨p, rfl⟩) ?_
        rw [edist_dist]
        exact ENNReal.ofReal_le_ofReal (by linarith)
      · rintro _ ⟨w₀, rfl⟩
        have hdw_ex : ∃ w : Q.F.fibre q,
            @dist _ gm.metric.toDist (w₀.1, u₀ w₀) (w.1, u w) < δ_Q := by
          letI : MetricSpace (Q.T × X) := gm.metric
          have hsymm : EMetric.hausdorffEdist
              (Set.range fun w₀ : Q.F.fibre q₀ => (w₀.1, u₀ w₀))
              (Set.range fun w : Q.F.fibre q => (w.1, u w)) < ENNReal.ofReal δ_Q := by
            rw [EMetric.hausdorffEdist_comm]; exact hhd
          have hmem_w₀ : (w₀.1, u₀ w₀) ∈ Set.range (fun w₀ : Q.F.fibre q₀ => (w₀.1, u₀ w₀)) := ⟨w₀, rfl⟩
          have hinf : EMetric.infEdist (w₀.1, u₀ w₀)
              (Set.range fun w : Q.F.fibre q => (w.1, u w)) < ENNReal.ofReal δ_Q :=
            lt_of_le_of_lt (EMetric.infEdist_le_hausdorffEdist_of_mem hmem_w₀) hsymm
          obtain ⟨_, ⟨w, rfl⟩, hed⟩ := EMetric.infEdist_lt_iff.mp hinf
          rw [edist_dist] at hed
          exact ⟨w, (ENNReal.ofReal_lt_ofReal_iff hδQ_pos).mp hed⟩
        obtain ⟨w, hdw⟩ := hdw_ex
        obtain ⟨p, hp_t, hw₀_p⟩ := mem_iUnion₂.mp (ht_cov (mem_univ w₀))
        have hwp : @dist _ gm.metric.toDist (w.1, u w) (p.1, u₀ p) < radp p := by
          calc @dist _ gm.metric.toDist (w.1, u w) (p.1, u₀ p)
              ≤ @dist _ gm.metric.toDist (w.1, u w) (w₀.1, u₀ w₀) +
                @dist _ gm.metric.toDist (w₀.1, u₀ w₀) (p.1, u₀ p) :=
                @dist_triangle _ gm.metric.toPseudoMetricSpace _ _ _
            _ = @dist _ gm.metric.toDist (w₀.1, u₀ w₀) (w.1, u w) +
                @dist _ gm.metric.toDist (w₀.1, u₀ w₀) (p.1, u₀ p) := by
                rw [@dist_comm _ gm.metric.toPseudoMetricSpace (w.1, u w)]
            _ < δ_Q + radp p / 2 := add_lt_add hdw hw₀_p
            _ ≤ radp p / 2 + radp p / 2 := add_le_add_right (hδQ_le p hp_t) _
            _ = radp p := add_halves _
        have hpm_w := hdist_p p q y (mem_iInter₂.mp hq.2 p hp_t)
          (fun j => mem_iInter₂.mp (hy j).2 p hp_t) w.1 (u w) w.2 hwp
        have hpm_0 := hdist_p p q₀ y₀ (hq₀_UBp p) (fun j => (hWp_prop p j).2)
          w₀.1 (u₀ w₀) w₀.2 (lt_trans hw₀_p (half_lt_self (hradp_pos p)))
        refine le_trans (EMetric.infEdist_le_edist_of_mem ⟨w, rfl⟩) ?_
        rw [edist_dist]
        have htri : dist (F_rem (z₀, w₀.1), u₀ w₀) (F_rem (⟨q, y⟩, w.1), u w) < δ_P / 2 := by
          calc dist (F_rem (z₀, w₀.1), u₀ w₀) (F_rem (⟨q, y⟩, w.1), u w)
              ≤ dist (F_rem (z₀, w₀.1), u₀ w₀) (F_rem (z₀, p.1), u₀ p) +
                dist (F_rem (z₀, p.1), u₀ p) (F_rem (⟨q, y⟩, w.1), u w) := dist_triangle _ _ _
            _ = dist (F_rem (z₀, w₀.1), u₀ w₀) (F_rem (z₀, p.1), u₀ p) +
                dist (F_rem (⟨q, y⟩, w.1), u w) (F_rem (z₀, p.1), u₀ p) := by
                rw [dist_comm (F_rem (z₀, p.1), u₀ p)]
            _ < δ_P / 4 + δ_P / 4 := add_lt_add hpm_0 hpm_w
            _ = δ_P / 2 := by ring
        exact ENNReal.ofReal_le_ofReal htri.le
    exact lt_of_le_of_lt hhd_le ((ENNReal.ofReal_lt_ofReal_iff hδ_P).mpr (half_lt_self hδ_P))
  · have hempty₀ : IsEmpty (Q.F.fibre q₀) := ⟨fun w => by
      obtain ⟨p, hp, _⟩ := mem_iUnion₂.mp (ht_cov (mem_univ w))
      exact ht ⟨p, hp⟩⟩
    have hemptyq : IsEmpty (Q.F.fibre q) := ⟨fun w => by
      letI : MetricSpace (Q.T × X) := gm.metric
      have hr₀ : (Set.range fun w₀ : Q.F.fibre q₀ => (w₀.1, u₀ w₀)) = ∅ := Set.range_eq_empty _
      have hrq : (Set.range fun w' : Q.F.fibre q => (w'.1, u w')).Nonempty := ⟨_, ⟨w, rfl⟩⟩
      change EMetric.hausdorffEdist (Set.range fun w' : Q.F.fibre q => (w'.1, u w'))
        (Set.range fun w₀ : Q.F.fibre q₀ => (w₀.1, u₀ w₀)) < ENNReal.ofReal δ_Q at hhd
      rw [hr₀, EMetric.hausdorffEdist_empty hrq] at hhd
      exact not_lt_of_ge le_top hhd⟩
    have hr₀ : (Set.range fun w₀ : Q.F.fibre q₀ => (F_rem (z₀, w₀.1), u₀ w₀)) = ∅ :=
      Set.range_eq_empty _
    have hrq : (Set.range fun w : Q.F.fibre q => (F_rem (⟨q, y⟩, w.1), u w)) = ∅ :=
      Set.range_eq_empty _
    letI : MetricSpace (P.T × X) := pm.metric
    change EMetric.hausdorffEdist (Set.range fun w : Q.F.fibre q => (F_rem (⟨q, y⟩, w.1), u w))
      (Set.range fun w₀ : Q.F.fibre q₀ => (F_rem (z₀, w₀.1), u₀ w₀)) < ENNReal.ofReal δ_P
    rw [hr₀, hrq, EMetric.hausdorffEdist_self]
    exact ENNReal.ofReal_pos.mpr hδ_P

end MetricCover

section EmptySliceSolutions

variable {g n : ℕ} {E X : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace X] [ChartedSpace E X] {M : ClosedSymplectic E X}
  {atlas : ThickeningAtlas} {J : TameJ M} {β : H₂ X}
  {ι : Type} [Fintype ι] [IsEmpty ι] {α : ι → ThickeningDatum g n atlas J}

/-- When `IsEmpty ι`, any open neighborhood of `t` in `S.Solutions` contains a basic
`(U_B, δ)` base-and-Hausdorff-graph neighborhood. -/
theorem solutions_nhds_basis {a : ThickenedMap J β α} (S : Slice a)
    (t : S.Solutions) (U : Set S.Solutions) (hU : IsOpen U) (ht : t ∈ U) :
    ∃ (U_B : Set S.P.B) (δ : ℝ), IsOpen U_B ∧ t.val.base ∈ U_B ∧ 0 < δ ∧
      ∀ t' : S.Solutions, t'.val.base ∈ U_B →
        S.metric.hausdorffEdist t'.val.graph t.val.graph < ENNReal.ofReal δ → t' ∈ U := by
  obtain ⟨U₀, hU₀_open, hU₀_eq⟩ := isOpen_induced_iff.mp hU
  have ht₀ : t.val ∈ U₀ := by rw [← hU₀_eq] at ht; exact ht
  have hnhds0 : U₀ ∈ 𝓝 t.val := hU₀_open.mem_nhds ht₀
  let τ₁ : TopologicalSpace (AN.GWTuple S.input) :=
    TopologicalSpace.induced AN.GWTuple.base inferInstance
  let τ₂ : TopologicalSpace (AN.GWTuple S.input) :=
    TopologicalSpace.induced AN.GWTuple.graph S.metric.hausdorffTopology
  let τ₃ : TopologicalSpace (AN.GWTuple S.input) :=
    TopologicalSpace.induced (fun x : AN.GWTuple S.input => fun i => (x.pts i).1) inferInstance
  let τ₄ : TopologicalSpace (AN.GWTuple S.input) :=
    TopologicalSpace.induced AN.GWTuple.param inferInstance
  have hnhds : U₀ ∈ @nhds _ τ₁ t.val ⊓ @nhds _ τ₂ t.val ⊓ @nhds _ τ₃ t.val ⊓ @nhds _ τ₄ t.val := by
    have h1 : @nhds _ (τ₁ ⊓ τ₂ ⊓ τ₃ ⊓ τ₄) t.val =
        @nhds _ τ₁ t.val ⊓ @nhds _ τ₂ t.val ⊓ @nhds _ τ₃ t.val ⊓ @nhds _ τ₄ t.val := by
      rw [@nhds_inf _ (τ₁ ⊓ τ₂ ⊓ τ₃) τ₄, @nhds_inf _ (τ₁ ⊓ τ₂) τ₃, @nhds_inf _ τ₁ τ₂]
    rw [← h1]
    exact hnhds0
  obtain ⟨A₁₂₃, hA₁₂₃, A₄, hA₄, hsub₄⟩ := Filter.mem_inf_iff.mp hnhds
  obtain ⟨A₁₂, hA₁₂, A₃, hA₃, hsub₃⟩ := Filter.mem_inf_iff.mp hA₁₂₃
  obtain ⟨A₁, hA₁, A₂, hA₂, hsub₂⟩ := Filter.mem_inf_iff.mp hA₁₂
  rw [nhds_induced] at hA₁ hA₃ hA₄
  rw [@nhds_induced _ _ S.metric.hausdorffTopology] at hA₂
  obtain ⟨V₁, hV₁, hV₁_sub⟩ := Filter.mem_comap.mp hA₁
  obtain ⟨V₂, hV₂, hV₂_sub⟩ := Filter.mem_comap.mp hA₂
  obtain ⟨V₃, hV₃, hV₃_sub⟩ := Filter.mem_comap.mp hA₃
  obtain ⟨V₄, hV₄, hV₄_sub⟩ := Filter.mem_comap.mp hA₄
  obtain ⟨ε, hε_pos, hε_sub⟩ :=
    (@EMetric.mem_nhds_iff (Set (S.P.T × X)) S.metric.setPseudoEMetric _ _).mp hV₂
  obtain ⟨δ, _, hδ_lo, hδ_hi⟩ := ENNReal.lt_iff_exists_real_btwn.mp hε_pos
  have hδ_pos : 0 < δ := ENNReal.ofReal_pos.mp hδ_lo
  refine ⟨interior V₁, δ, isOpen_interior, mem_interior_iff_mem_nhds.mpr hV₁, hδ_pos, ?_⟩
  intro t' ht'_B ht'_G
  rw [← hU₀_eq]
  change t'.val ∈ U₀
  rw [hsub₄, hsub₃, hsub₂]
  have h1 : t'.val.base ∈ V₁ := interior_subset ht'_B
  refine ⟨⟨⟨hV₁_sub h1, ?_⟩, ?_⟩, ?_⟩
  · refine hV₂_sub (hε_sub ?_)
    exact lt_trans ht'_G hδ_hi
  · refine hV₃_sub ?_
    change (fun i => (t'.val.pts i).1) ∈ V₃
    have heq : (fun i => (t'.val.pts i).1) = (fun i => (t.val.pts i).1) := by
      funext i
      have hzero : (∑ j : ι, (α j).r) = 0 := Finset.sum_of_isEmpty _
      exact (Nat.not_lt_zero i.val (hzero ▸ i.isLt)).elim
    rw [heq]
    exact mem_of_mem_nhds hV₃
  · refine hV₄_sub ?_
    change t'.val.param ∈ V₄
    have heq : t'.val.param = t.val.param := by
      apply S.coeff.injective
      funext i; exact isEmptyElim i
    rw [heq]
    exact mem_of_mem_nhds hV₄

/-- Construct an `S.Solutions` element from a rigidified lift `(q, b, κ)` and a local
remarking isomorphism `i`, showing `S.Same t' ((emptyEquiv.symm) b.classOf)`. -/
theorem build_solution_from_remark {a : ThickenedMap J β α} (S : Slice a)
    (hAssem : S.Assembled) {ℓ : ℕ} (Q : CurvePatch g (n + ℓ)) (q : Q.B)
    (b : StableMap J β g n)
    (κ : MarkedCurve.Iso b.domain (dropAux (n := n) (r := ℓ) (Q.obj q).val))
    (y : Fin S.stab.ℓ → (Q.obj q).val.curve.C)
    (hy_leg : Label.valid (n := n) (ℓ := ℓ) (P := Q) ⟨q, y⟩)
    (s' : S.P.B)
    (i : MarkedCurve.Iso (Label.marked (n := n) (ℓ := ℓ) (P := Q) ⟨q, y⟩ hy_leg)
      (S.P.obj s').val)
    (hy_div : ∀ j : Fin S.stab.ℓ, b.u (κ.hom.symm (y j)) ∈ S.stab.D.interior) :
    ∃ t' : S.Solutions,
      t'.val.base = s' ∧
      t'.val.graph = Set.range (fun w : Q.F.fibre q =>
        ((S.P.realise s' (i.hom ((Q.realise q).symm w))).val,
         b.u (κ.hom.symm ((Q.realise q).symm w)))) ∧
      S.Same t' ((emptyEquiv (J := J) (β := β) (α := α)).symm b.classOf) := by
  let e : MarkedCurve.Iso b.domain (dropAux (n := n) (r := S.stab.ℓ) (S.P.obj s').val) :=
    { hom := κ.hom.trans i.hom
      lift := κ.lift.trans i.lift
      hom_ν := fun z => by
        change i.hom (κ.hom (b.domain.curve.ν z)) = (S.P.obj s').val.curve.ν (i.lift (κ.lift z))
        rw [κ.hom_ν z]
        exact i.hom_ν (κ.lift z)
      hom_mark := fun k => by
        change i.hom (κ.hom (b.domain.mark k)) = (S.P.obj s').val.mark (Fin.castAdd S.stab.ℓ k)
        have hk1 : κ.hom (b.domain.mark k) = (Q.obj q).val.mark (Fin.castAdd ℓ k) :=
          κ.hom_mark k
        have hk2 : (Label.marked (n := n) (ℓ := ℓ) (P := Q) ⟨q, y⟩ hy_leg).mark
            (Fin.castAdd S.stab.ℓ k) = (Q.obj q).val.mark (Fin.castAdd ℓ k) := by
          have hfin : Fin.castAdd S.stab.ℓ k =
              finSumFinEquiv (Sum.inl k : Fin n ⊕ Fin S.stab.ℓ) := by simp
          rw [hfin]
          exact remarkCurve_old (n := n) (ℓ := ℓ) (Q.obj q).val y hy_leg k
        rw [hk1, ← hk2]
        exact i.hom_mark (Fin.castAdd S.stab.ℓ k) }
  let u_S : S.P.F.fibre s' → X := fun p => b.u (e.hom.symm ((S.P.realise s').symm p))
  let tup : AN.GWTuple S.input :=
    { base := s'
      map := u_S
      pts := fun k =>
        (Nat.not_lt_zero k.val (by simpa [Finset.sum_of_isEmpty] using k.isLt)).elim
      param := 0 }
  have hhol := jhol_transport S.P s' b e
  have hpts_vac : ∀ k : Fin (∑ i : ι, (α i).r), False := fun k =>
    Nat.not_lt_zero k.val (by simpa [Finset.sum_of_isEmpty] using k.isLt)
  have hpush : (S.P.geom.norm s').surface.PushesFundamentalClass
      (fun z => u_S ((S.P.geom.norm s').ν z)) β := by
    let Φ : b.domain.curve.surface.carrier ≃ₘ^ω⟮𝓘(ℂ, ℂ), 𝓘(ℂ, ℂ)⟯
        (S.P.geom.norm s').surface.carrier := e.lift.trans (S.P.norm s')
    have hnorm : ∀ z, u_S ((S.P.geom.norm s').ν z) = b.u (b.domain.curve.ν (Φ.symm z)) := by
      intro z
      have h1 : e.hom (b.domain.curve.ν (Φ.symm z)) =
          (S.P.obj s').val.curve.ν (e.lift (Φ.symm z)) := e.hom_ν (Φ.symm z)
      have h2 : S.P.norm s' (e.lift (Φ.symm z)) = z := Φ.apply_symm_apply z
      have h3 : (S.P.geom.norm s').ν z = S.P.realise s' (e.hom (b.domain.curve.ν (Φ.symm z))) := by
        rw [h1, S.P.descent s', h2]
      rw [h3]
      dsimp only [u_S]
      rw [Homeomorph.symm_apply_apply, Equiv.symm_apply_apply]
    obtain ⟨hf, c, hc, hβ⟩ := b.represents
    have hfun : (fun z => u_S ((S.P.geom.norm s').ν z)) = (b.u ∘ b.domain.curve.ν) ∘ Φ.symm :=
      funext hnorm
    have hcont : Continuous (fun z => u_S ((S.P.geom.norm s').ν z)) := by
      rw [hfun]; exact hf.comp Φ.symm.continuous
    let Φc : C(b.domain.curve.surface.carrier, (S.P.geom.norm s').surface.carrier) :=
      ⟨Φ, Φ.continuous⟩
    refine ⟨hcont, AN.SingHom.homologyMap Φc 2 c,
      ImplicitAtlas.Impl.Full.GW.GromovBubbling.ClassBiholo.Basic.proved
        b.domain.curve.surface (S.P.geom.norm s').surface Φ hc, ?_⟩
    let gmap : C((S.P.geom.norm s').surface.carrier, X) := ⟨_, hcont⟩
    have hcomp : gmap.comp Φc = ⟨b.u ∘ b.domain.curve.ν, hf⟩ := by
      ext z
      show u_S ((S.P.geom.norm s').ν (Φ z)) = b.u (b.domain.curve.ν z)
      rw [hnorm (Φ z)]
      exact congrArg (b.u ∘ b.domain.curve.ν) (Φ.symm_apply_apply z)
    have hpush_ch : ∀ ch : AN.SingHom.Simplex 2 b.domain.curve.surface.carrier →₀ ℤ,
        AN.SingHom.pushChain gmap 2 (AN.SingHom.pushChain Φc 2 ch) =
          AN.SingHom.pushChain (gmap.comp Φc) 2 ch := fun ch => by
      induction ch using Finsupp.induction_linear with
      | h0 => simp only [map_zero]
      | hadd x y hx hy => simp only [map_add, hx, hy]
      | hsingle σ m =>
        rw [AN.SingHom.pushChain_single, AN.SingHom.pushChain_single, AN.SingHom.pushChain_single,
          ContinuousMap.comp_assoc]
    have hmap_comp :
        AN.SingHom.homologyMap gmap 2 (AN.SingHom.homologyMap Φc 2 c) =
          AN.SingHom.homologyMap (gmap.comp Φc) 2 c := by
      obtain ⟨⟨ch, hch⟩, rfl⟩ := Submodule.Quotient.mk_surjective _ c
      exact congrArg (Submodule.Quotient.mk (p := _)) (Subtype.ext (hpush_ch ch))
    rw [hmap_comp, hcomp, hβ]
  have hmod : tup.IsModuliPoint S.input := by
    refine ⟨fun k => (hpts_vac k).elim, hhol.1, hpush, ?_,
      fun k => (hpts_vac k).elim, fun k => (hpts_vac k).elim, ?_⟩
    · intro j
      have hmark_eq : (⟨S.P.F.mark (Fin.natAdd n j) s', S.P.F.mark_section _ _⟩ : S.P.F.fibre s') =
          S.P.realise s' (i.hom (y j)) := by
        apply Subtype.ext
        have hy_m : (Label.marked (n := n) (ℓ := ℓ) (P := Q) ⟨q, y⟩ hy_leg).mark
            (Fin.natAdd n j) = y j := by
          change Sum.elim (dropAux (n := n) (Q.obj q).val).mark y
            (finSumFinEquiv.symm (Fin.natAdd n j)) = y j
          have hfin : finSumFinEquiv.symm (Fin.natAdd n j) = Sum.inr j := by
            apply finSumFinEquiv.injective; simp
          rw [hfin]; rfl
        rw [← hy_m, i.hom_mark (Fin.natAdd n j), S.P.mark s' (Fin.natAdd n j)]
      change u_S ⟨S.P.F.mark (Fin.natAdd n j) s', S.P.F.mark_section _ _⟩ ∈ S.stab.D.interior
      rw [hmark_eq]
      dsimp only [u_S, e]
      rw [Homeomorph.symm_apply_apply, Equiv.symm_trans_apply]
      erw [i.hom.symm_apply_apply]
      exact hy_div j
    · obtain ⟨χ, _, _, hχeq⟩ := hAssem
      intro z v
      have hlam : S.input.perturbation.pullback tup.param s'
          (fun k => (tup.pts k).1) (fun k => ⟨(hpts_vac k).elim, (tup.pts k).2⟩) z
          (u_S ((S.P.geom.norm s').ν z)) v = 0 := by
        change S.lam.pullback tup.param s' _ _ z _ v = 0
        rw [hχeq]
        have hsum : S.sum (fun k => (tup.pts k).1) tup.param s' z
            (u_S ((S.P.geom.norm s').ν z)) v = 0 := by
          unfold Slice.sum; exact Finset.sum_of_isEmpty _
        rw [hsum, smul_zero]
      dsimp only [AN.gwResidual, Slice.input]
      change AN.antilinearPart _ _ _ _ + S.lam.pullback _ _ _ _ _ _ _ = 0
      have hlam' : S.lam.pullback tup.param s' (fun k => (tup.pts k).1)
          (fun k => ⟨(hpts_vac k).elim, (tup.pts k).2⟩) z
          (u_S ((S.P.geom.norm s').ν z)) v = 0 := hlam
      rw [hlam', add_zero]
      exact hhol.2 z v
  let t' : S.Solutions := ⟨tup, hmod⟩
  refine ⟨t', rfl, ?_, ?_⟩
  · ext ⟨pt, x⟩
    constructor
    · rintro ⟨p, hp⟩
      let w : Q.F.fibre q := Q.realise q (i.hom.symm ((S.P.realise s').symm p))
      refine ⟨w, ?_⟩
      dsimp only
      have hw : (Q.realise q).symm w = i.hom.symm ((S.P.realise s').symm p) :=
        Homeomorph.symm_apply_apply _ _
      rw [hw, Equiv.apply_symm_apply, Homeomorph.apply_symm_apply]
      exact hp
    · rintro ⟨w, hw⟩
      refine ⟨S.P.realise s' (i.hom ((Q.realise q).symm w)), ?_⟩
      dsimp only [t', tup, u_S, e] at hw ⊢
      rw [Homeomorph.symm_apply_apply, Equiv.symm_trans_apply]
      erw [i.hom.symm_apply_apply]
      exact hw
  · refine ⟨stableToEmpty (J := J) (β := β) (α := α) b, rfl, e,
      by funext k; exact isEmptyElim k, fun z => ?_, fun k => isEmptyElim k, fun k => isEmptyElim k⟩
    dsimp only [t', tup, u_S, stableToEmpty]
    rw [Homeomorph.symm_apply_apply, Equiv.symm_apply_apply]

end EmptySliceSolutions

end ImplicitAtlas.Impl.Full.GW.AtlasRegularity.SliceComparison.Comp.Bwd.Empty.RemarkGraph
end
