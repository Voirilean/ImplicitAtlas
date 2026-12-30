import ImplicitAtlas.Impl.Full.XP.TerminalAnalysis.RecoveredCurveFamilies.Charts.Compat.ProjOpen.Basic
import ImplicitAtlas.Specs.Full.DM.GromovBasis
import ImplicitAtlas.Specs.Full.GW.StableMaps

/-! Projection to the coarse moduli space, including nodal fibres.
The chart argument adapts Compat.ProjOpen.Basic to a bare CurvePatch.
Point evaluation follows the representative computation of ChoiceAddMark. -/
noncomputable section
open scoped Manifold ContDiff Topology
open Set Filter Metric
open ImplicitAtlas.Impl.Full.XP.TerminalAnalysis.RecoveredCurveFamilies.Charts.Compat.ProjOpen.Basic
open ImplicitAtlas.Full ImplicitAtlas.Full.GW ImplicitAtlas.Full.DM
namespace ImplicitAtlas.Impl.Full.XP.Completion.CurveFamilies

theorem total_realise {g m : ℕ} (P : CurvePatch g m) (b : P.B)
    (x : (P.obj b).val.curve.C) :
    P.total (P.realise b x).val = intoUniversal (P.obj b) x := by
  have h : ∀ (b' : P.B) (_ : b' = b) (q : P.F.fibre b') (_ : q.val = (P.realise b x).val),
      Quotient.mk (UniversalCurve.setoid (markedRelation g m))
        ⟨P.obj b', (P.realise b').symm q⟩ = intoUniversal (P.obj b) x := by
    intro b' hb q hq
    subst hb
    have hq' : q = P.realise b' x := Subtype.ext hq
    rw [hq', (P.realise b').symm_apply_apply]
    rfl
  exact h (P.F.proj (P.realise b x).val) (P.realise b x).property ⟨(P.realise b x).val, rfl⟩ rfl

theorem patch_open {g n : ℕ} (Q : CurvePatch g n) :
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

variable {g n : ℕ}

private theorem lift_projection (P : CurvePatch g n) (b : P.B) {z : PointedClasses g n}
    (h : P.base b = UniversalCurve.coarseProjQuot (markedRelation g n) z) :
    ∃ w, P.F.proj w = b ∧ P.total w = z := by
  obtain ⟨⟨a, x⟩, rfl⟩ := Quotient.exists_rep z
  obtain ⟨e, he, hm⟩ := (DMcoarsePoint_eq (markedRelation g n) a (P.obj b)).mp h.symm
  refine ⟨(P.realise b (e x)).val, (P.realise b (e x)).property, ?_⟩
  rw [total_realise]
  exact (Quotient.sound (s := UniversalCurve.setoid (markedRelation g n))
    (a := ⟨a, x⟩) (b := ⟨P.obj b, e x⟩) ⟨e, he, hm, rfl⟩).symm

theorem projection_open {D : CurveMetrics} {P : StableClasses g n → CurvePatch g n}
    (ha : atlasComparison D P) :
    letI := D.curves g n
    letI := D.points g n
    IsOpenMap (UniversalCurve.coarseProjQuot (markedRelation g n)) := by
  letI := D.curves g n
  letI := D.points g n
  intro U hU
  apply isOpen_iff_mem_nhds.mpr
  rintro _ ⟨z,hz,rfl⟩
  let π := UniversalCurve.coarseProjQuot (markedRelation g n)
  let Q := P (π z)
  obtain ⟨⟨b,hb⟩,ht⟩ := ha.2.2.2.2.2.1 (π z)
  obtain ⟨w,hw,hwz⟩ := lift_projection Q b (z := z) hb
  have hT : Q.total ⁻¹' U ∈ 𝓝 w := ht.2.2.1.continuousAt
    (hU.mem_nhds (show Q.total w ∈ U by rwa [hwz]))
  have h := ht.2.1.image_mem_nhds ((patch_open Q).image_mem_nhds hT)
  change Q.base '' (Q.F.proj '' (Q.total ⁻¹' U)) ∈ 𝓝 (Q.base (Q.F.proj w)) at h
  rw [hw,show Q.base b = π z from hb] at h
  apply mem_of_superset h
  rintro _ ⟨_,⟨q,hq,rfl⟩,rfl⟩
  exact ⟨Q.total q,hq,rfl⟩

end ImplicitAtlas.Impl.Full.XP.Completion.CurveFamilies
