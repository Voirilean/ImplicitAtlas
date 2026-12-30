import ImplicitAtlas.Impl.Full.XP.TerminalAnalysis.RecoveredCurveFamilies.Charts.Compat.ProjOpen.Basic

/-! Pardon §9.1 and (B.1.3), the projection on coarse spaces is open.
Only the given real nodal geometry is used. -/
noncomputable section
open scoped Manifold ContDiff Topology
open Filter Set
open ImplicitAtlas.Full ImplicitAtlas.Full.GW ImplicitAtlas.Full.DM
open ImplicitAtlas.Impl.Full.XP.TerminalAnalysis.RecoveredCurveFamilies.Charts.Compat.ProjOpen.Basic
namespace ImplicitAtlas.Impl.Full.XP.Completion.CurveFamilies
variable {g n : ℕ}

/-- Adaptation of Compat.ProjOpen.Basic.proj_isOpenMap to a patch, which
does not require holomorphic normalization as a hypothesis. -/
theorem patch_open (Q : CurvePatch g n) :
    IsOpenMap Q.F.proj := by
  refine isOpenMap_iff_nhds_le.mpr fun c => ?_
  by_cases hc : c ∈ Q.F.smoothLocus 𝓘(ℝ, ImplicitAtlas.Full.DM.BaseModel g n)
      𝓘(ℝ, ImplicitAtlas.Full.DM.TotalModel g n)
  · exact (map_nhds_eq_of_surjective_mfderiv Q.geom.projection c hc).ge
  · obtain ⟨k, a, b, hca, ha0, hm, -, -, -, -, heq⟩ := Q.geom.nodes c hc
    intro s hs
    have hbp : Q.F.proj c ∈ b.source := hm hca
    have hb0 : b (Q.F.proj c) = 0 := by
      rw [heq c hca, ha0]
      simp
    have hU : a '' (Q.F.proj ⁻¹' s ∩ a.source) ∈ 𝓝 (0 : ℂ × ℂ × (Fin k → ℂ)) := by
      rw [← ha0, ← a.map_nhds_eq hca]
      exact Filter.image_mem_map (Filter.inter_mem hs (a.open_source.mem_nhds hca))
    obtain ⟨ε, hε, hball⟩ := Metric.mem_nhds_iff.mp hU
    have hN : b.symm ⁻¹' s ∈ 𝓝 (b (Q.F.proj c)) := by
      rw [hb0]
      refine Metric.mem_nhds_iff.mpr ⟨min (ε / 2) ((ε / 2) ^ 2),
        lt_min (by positivity) (by positivity), fun z hz => ?_⟩
      rw [mem_ball_zero_iff, lt_min_iff] at hz
      have h1 : ‖z.1‖ < (ε / 2) ^ 2 := lt_of_le_of_lt (norm_fst_le z) hz.2
      have h2 : ‖z.2‖ < ε / 2 := lt_of_le_of_lt (norm_snd_le z) hz.1
      obtain ⟨x, hx⟩ := IsAlgClosed.exists_pow_nat_eq z.1 (n := 2) (by norm_num)
      have hxn : ‖x‖ < ε / 2 := by
        have h : ‖x‖ ^ 2 < (ε / 2) ^ 2 := by
          rw [← norm_pow, hx]
          exact h1
        nlinarith [norm_nonneg x]
      have hmem : ((x, x, z.2) : ℂ × ℂ × (Fin k → ℂ)) ∈ Metric.ball 0 ε := by
        rw [mem_ball_zero_iff, Prod.norm_def, Prod.norm_def]
        exact max_lt (show ‖x‖ < ε by linarith)
          (max_lt (show ‖x‖ < ε by linarith) (show ‖z.2‖ < ε by linarith))
      obtain ⟨y, ⟨hys, hya⟩, hay⟩ := hball hmem
      have hbz : b (Q.F.proj y) = z := by
        rw [heq y hya, hay]
        exact Prod.ext (show x * x = z.1 by rw [← hx, sq]) rfl
      change b.symm z ∈ s
      rw [← hbz, b.left_inv (hm hya)]
      exact hys
    have h := b.symm.map_nhds_eq (b.map_source hbp)
    rw [b.left_inv hbp] at h
    rw [← h]
    exact hN

theorem total_realise (P : CurvePatch g n) (b : P.B) (x : (P.obj b).val.curve.C) :
    P.total (P.realise b x).val =
      Quotient.mk (UniversalCurve.setoid (markedRelation g n)) ⟨P.obj b, x⟩ := by
  have h : ∀ z : P.F.fibre b, P.total z.val =
      Quotient.mk (UniversalCurve.setoid (markedRelation g n)) ⟨P.obj b, (P.realise b).symm z⟩ := by
    rintro ⟨z, hz⟩
    change P.F.proj z = b at hz
    subst b
    rfl
  rw [h, Homeomorph.symm_apply_apply]

theorem cover_total {P : CurvePatch g n} {z : PointedClasses g n}
    (h : UniversalCurve.coarseProjQuot (markedRelation g n) z ∈ Set.range P.base) :
    z ∈ Set.range P.total := by
  obtain ⟨⟨a, x⟩, rfl⟩ := Quotient.exists_rep z
  obtain ⟨b, hb⟩ := h
  obtain ⟨e, he, hm⟩ := (DMcoarsePoint_eq (markedRelation g n) a (P.obj b)).mp hb.symm
  refine ⟨(P.realise b (e x)).val, ?_⟩
  rw [total_realise]
  exact (Quotient.sound (s := UniversalCurve.setoid (markedRelation g n))
    (a := ⟨a, x⟩) (b := ⟨P.obj b, e x⟩) ⟨e, he, hm, rfl⟩).symm

theorem projection_open {D : CurveMetrics} {A : StableClasses g n → CurvePatch g n}
    (ha : atlasComparison D A) :
    letI := D.points g n
    letI := D.curves g n
    IsOpenMap (UniversalCurve.coarseProjQuot (markedRelation g n)) := by
  letI := D.points g n
  letI := D.curves g n
  intro U hU
  refine isOpen_iff_mem_nhds.mpr ?_
  rintro _ ⟨z, hz, rfl⟩
  let x := UniversalCurve.coarseProjQuot (markedRelation g n) z
  let P := A x
  obtain ⟨hb, hP⟩ := ha.2.2.2.2.2.1 x
  obtain ⟨w, hw⟩ := cover_total (P := P) (z := z) hb
  have ho := hP.2.1 _ (patch_open P _ (hU.preimage hP.2.2.1))
  refine mem_of_superset (ho.mem_nhds ⟨P.F.proj w, ⟨w, show P.total w ∈ U by rwa [hw], rfl⟩, ?_⟩) ?_
  · rw [← P.over w, hw]
  · rintro _ ⟨b, ⟨u, hu, rfl⟩, rfl⟩
    exact ⟨P.total u, hu, P.over u⟩

end ImplicitAtlas.Impl.Full.XP.Completion.CurveFamilies
