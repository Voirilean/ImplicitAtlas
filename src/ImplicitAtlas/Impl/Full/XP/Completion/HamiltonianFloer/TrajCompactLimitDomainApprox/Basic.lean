import ImplicitAtlas.Specs.Full.HF.TrajCompactLimitDomainSplit
import ImplicitAtlas.Impl.Full.XP.TerminalAnalysis.RecoveredCurveFamilies.Charts.Compat.ProjOpen.Basic

/-!
# Universal-curve marked-section convergence and fibre approximation (`XT3_HF_TRAJ_COMPACT_LIMIT_DOMAIN_APPROX`)

Pardon, arXiv:1309.2370v6, §§B.9, C.9; Deligne–Mumford 1969, §1 Lemma (1.4).

Given a genus-0 universal curve package `Genus0DMData C A` and a convergent sequence
`seq m → lim` in `C.curves 0 (2 + r)` (`0 < r`), lifts the sequence into the local nodal curve
patch `P := A 0 (2 + r) hsr [lim]` via openness of `P.base`, then proves:
1. Marked-section convergence `GW.intoUniversal (seq m) ((seq m).val.mark a) → GW.intoUniversal lim (lim.val.mark a)`
   by continuity of `P.total ∘ P.F.mark a`.
2. Fibre approximation: for every `z : lim.val.curve.C`, openness of `P.F.proj` (submersion on
   `P.F.smoothLocus` and `(x, y, s) ↦ (x * y, s)` at nodes via complex square roots) lifts the
   base sequence to `w m → w0` in `P.T` with `P.F.proj (w m) = b m`, yielding points
   `p m : (seq m).val.curve.C` with `GW.intoUniversal (seq m) (p m) → GW.intoUniversal lim z`.
-/

noncomputable section

open scoped Classical Manifold Topology ContDiff
open Filter

namespace ImplicitAtlas.Impl.Full.XP.Completion.HamiltonianFloer.TrajCompactLimitDomainApprox.Basic

open ImplicitAtlas.Full ImplicitAtlas.Full.HF ImplicitAtlas.Full.HF.TrajectoriesSplit
open ImplicitAtlas.Full.HF.TrajCompactLimitDomainSplit
open ImplicitAtlas.Impl.Full.XP.TerminalAnalysis.RecoveredCurveFamilies.Charts.Compat.ProjOpen.Basic

private lemma intoUniversal_iso {g m : ℕ} {A B : DM.StableMarked g m}
    (e : GW.MarkedCurve.Iso A.val B.val) (x : A.val.curve.C) :
    GW.intoUniversal A x = GW.intoUniversal B (e.hom x) :=
  Quotient.sound (s := DM.UniversalCurve.setoid (DM.markedRelation g m))
    ⟨e.hom, ⟨e, rfl⟩, e.hom_mark, rfl⟩

private lemma total_realise_aux {g m : ℕ} (P : DM.CurvePatch g m) {b : P.B}
    {w : P.T} (hw : P.F.proj w = b) (x : (P.obj b).val.curve.C)
    (hx : (P.realise b x).val = w) :
    P.total w = GW.intoUniversal (P.obj b) x := by
  subst hw
  unfold DM.CurvePatch.total GW.intoUniversal
  have hsub : (⟨w, rfl⟩ : P.F.fibre (P.F.proj w)) = P.realise (P.F.proj w) x :=
    Subtype.ext hx.symm
  rw [hsub, Homeomorph.symm_apply_apply]

private lemma total_realise {g m : ℕ} (P : DM.CurvePatch g m) (b : P.B)
    (x : (P.obj b).val.curve.C) :
    P.total (P.realise b x).val = GW.intoUniversal (P.obj b) x :=
  total_realise_aux P (P.realise b x).property x rfl

/-- Deligne–Mumford 1969 §1, Lemma (1.4): the family projection `P.F.proj : P.T → P.B` of any
`DM.CurvePatch` is an open map. -/
private theorem curvePatch_proj_isOpenMap {g n : ℕ} (P : DM.CurvePatch g n) :
    IsOpenMap P.F.proj := by
  refine isOpenMap_iff_nhds_le.mpr fun c => ?_
  by_cases hc : c ∈ P.F.smoothLocus 𝓘(ℝ, DM.BaseModel g n) 𝓘(ℝ, DM.TotalModel g n)
  · exact (map_nhds_eq_of_surjective_mfderiv P.geom.projection c hc).ge
  · obtain ⟨k, a, b, hca, ha0, hm, -, -, -, -, heq⟩ := P.geom.nodes c hc
    intro s hs
    have hbp : P.F.proj c ∈ b.source := hm hca
    have hb0 : b (P.F.proj c) = 0 := by
      rw [heq c hca, ha0]
      simp
    have hU : a '' (P.F.proj ⁻¹' s ∩ a.source) ∈ 𝓝 (0 : ℂ × ℂ × (Fin k → ℂ)) := by
      rw [← ha0, ← a.map_nhds_eq hca]
      exact Filter.image_mem_map (Filter.inter_mem hs (a.open_source.mem_nhds hca))
    obtain ⟨ε, hε, hball⟩ := Metric.mem_nhds_iff.mp hU
    have hN : b.symm ⁻¹' s ∈ 𝓝 (b (P.F.proj c)) := by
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
      have hbz : b (P.F.proj y) = z := by
        rw [heq y hya, hay]
        exact Prod.ext (show x * x = z.1 by rw [← hx, sq]) rfl
      change b.symm z ∈ s
      rw [← hbz, b.left_inv (hm hya)]
      exact hys
    have h := b.symm.map_nhds_eq (b.map_source hbp)
    rw [b.left_inv hbp] at h
    rw [← h]
    exact hN

private lemma exists_lift_of_isOpenMap {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    {f : X → Y} (hf : IsOpenMap f) {x0 : X} [(𝓝 x0).IsCountablyGenerated]
    {y : ℕ → Y} (hy_conv : Tendsto y atTop (𝓝 (f x0))) :
    ∃ x : ℕ → X, Tendsto x atTop (𝓝 x0) ∧ ∀ᶠ m in atTop, f (x m) = y m := by
  obtain ⟨V, hV⟩ := (𝓝 x0).exists_antitone_basis
  have hy : ∀ k, ∀ᶠ m in atTop, y m ∈ f '' V k := by
    intro k
    exact hy_conv.eventually (hf.image_mem_nhds (hV.toHasBasis.mem_of_mem trivial))
  let μ : ℕ → ℕ := fun m => Nat.findGreatest (fun k => y m ∈ f '' V k) m
  let x : ℕ → X := fun m => if h : y m ∈ f '' V (μ m) then h.choose else x0
  have hx : ∀ k, ∀ᶠ m in atTop, x m ∈ V k ∧ f (x m) = y m := by
    intro k
    filter_upwards [hy k, eventually_ge_atTop k] with m hm hkm
    have h1 : k ≤ μ m := Nat.le_findGreatest hkm hm
    have h2 : y m ∈ f '' V (μ m) :=
      Nat.findGreatest_spec (P := fun k => y m ∈ f '' V k) hkm hm
    have h3 : x m = h2.choose := dif_pos h2
    rw [h3]
    exact ⟨hV.antitone h1 h2.choose_spec.1, h2.choose_spec.2⟩
  refine ⟨x, ?_, (hx 0).mono fun _ h => h.2⟩
  exact hV.toHasBasis.tendsto_right_iff.2 fun k _ => (hx k).mono fun _ h => h.1

/-- Proof of `TrajCompactLimitDomainApproxStep` (`XT3_HF_TRAJ_COMPACT_LIMIT_DOMAIN_APPROX`). -/
theorem proved : TrajCompactLimitDomainApproxStep := by
  intro C A hDM _hCF r hr seq lim hconv
  have hsr : DM.stableRange 0 (2 + r) := by
    unfold DM.stableRange
    omega
  letI := C.curves 0 (2 + r)
  letI := C.points 0 (2 + r)
  obtain ⟨-, -, -, -, -, hx, -, -⟩ := hDM.atlas r hsr
  have hx' := hx (DM.DMcoarsePoint (DM.markedRelation 0 (2 + r)) lim)
  generalize A 0 (2 + r) hsr (DM.DMcoarsePoint (DM.markedRelation 0 (2 + r)) lim) = P at hx'
  obtain ⟨⟨b0, hb0⟩, -, hbo, htc, -⟩ := hx'
  have he0 : Nonempty (GW.MarkedCurve.Iso (P.obj b0).val lim.val) := by
    obtain ⟨f, hf, -⟩ := (DM.DMcoarsePoint_eq _ (P.obj b0) lim).1
      (show DM.DMcoarsePoint (DM.markedRelation 0 (2 + r)) (P.obj b0) = _ from hb0)
    obtain ⟨e, -⟩ := (DM.iso_mem_iff).1 hf
    exact ⟨e⟩
  obtain ⟨e0⟩ := he0
  haveI : (𝓝 b0).IsCountablyGenerated := by
    rw [← (chartAt (DM.BaseModel 0 (2 + r)) b0).symm_map_nhds_eq (mem_chart_source _ b0)]
    haveI : (𝓝 (chartAt (DM.BaseModel 0 (2 + r)) b0 b0)).IsCountablyGenerated := by
      change (𝓝 (chartAt (Fin (3 * 0 + (2 + r) - 3) → ℂ) b0 b0)).IsCountablyGenerated
      exact Metric.nhds_basis_ball_inv_nat_succ.isCountablyGenerated
    exact Filter.map.isCountablyGenerated _ _
  have hconv_b0 : Tendsto (fun m => DM.DMcoarsePoint (DM.markedRelation 0 (2 + r)) (seq m))
      atTop (𝓝 (P.base b0)) := by
    rwa [hb0]
  obtain ⟨b, hb_tend, hb_eq⟩ := exists_lift_of_isOpenMap hbo hconv_b0
  have hb_iso : ∀ᶠ m in atTop, Nonempty (GW.MarkedCurve.Iso (P.obj (b m)).val (seq m).val) := by
    refine hb_eq.mono fun m hm => ?_
    obtain ⟨f, hf, -⟩ := (DM.DMcoarsePoint_eq _ (P.obj (b m)) (seq m)).1
      (show DM.DMcoarsePoint (DM.markedRelation 0 (2 + r)) (P.obj (b m)) = _ from hm)
    obtain ⟨e, -⟩ := (DM.iso_mem_iff).1 hf
    exact ⟨e⟩
  constructor
  · intro a
    have ht : Tendsto (fun m => P.total (P.F.mark a (b m))) atTop (𝓝 (P.total (P.F.mark a b0))) :=
      (htc.comp (P.F.mark_continuous a)).continuousAt.tendsto.comp hb_tend
    have hlim_a : P.total (P.F.mark a b0) = GW.intoUniversal lim (lim.val.mark a) := by
      rw [← P.mark b0 a, total_realise, intoUniversal_iso e0, e0.hom_mark a]
    rw [hlim_a] at ht
    refine ht.congr' ?_
    refine hb_iso.mono fun m ⟨em⟩ => ?_
    dsimp only
    rw [← P.mark (b m) a, total_realise, intoUniversal_iso em, em.hom_mark a]
  · intro z
    let z0 : (P.obj b0).val.curve.C := e0.hom.symm z
    let w0 : P.T := (P.realise b0 z0).val
    have hw0_proj : P.F.proj w0 = b0 := (P.realise b0 z0).property
    have hw0_tot : P.total w0 = GW.intoUniversal lim z := by
      dsimp [w0, z0]
      rw [total_realise, intoUniversal_iso e0, e0.hom.apply_symm_apply]
    haveI : (𝓝 w0).IsCountablyGenerated := by
      rw [← (chartAt (DM.TotalModel 0 (2 + r)) w0).symm_map_nhds_eq (mem_chart_source _ w0)]
      haveI : (𝓝 (chartAt (DM.TotalModel 0 (2 + r)) w0 w0)).IsCountablyGenerated := by
        change (𝓝 (chartAt (Fin (3 * 0 + (2 + r) - 3 + 1) → ℂ) w0 w0)).IsCountablyGenerated
        exact Metric.nhds_basis_ball_inv_nat_succ.isCountablyGenerated
      exact Filter.map.isCountablyGenerated _ _
    have hb_tend_w0 : Tendsto b atTop (𝓝 (P.F.proj w0)) := by
      rwa [hw0_proj]
    obtain ⟨w, hw_tend, hw_proj⟩ :=
      exists_lift_of_isOpenMap (curvePatch_proj_isOpenMap P) hb_tend_w0
    let p : ∀ m : ℕ, (seq m).val.curve.C := fun m =>
      if h : P.F.proj (w m) = b m ∧ Nonempty (GW.MarkedCurve.Iso (P.obj (b m)).val (seq m).val)
      then h.2.some.hom ((P.realise (b m)).symm ⟨w m, h.1⟩)
      else (seq m).val.mark ⟨0, by omega⟩
    refine ⟨p, ?_⟩
    have hwt : Tendsto (fun m => P.total (w m)) atTop (𝓝 (GW.intoUniversal lim z)) := by
      rw [← hw0_tot]
      exact htc.continuousAt.tendsto.comp hw_tend
    refine hwt.congr' ?_
    filter_upwards [hw_proj, hb_iso] with m hproj hiso
    have hcond : P.F.proj (w m) = b m ∧
        Nonempty (GW.MarkedCurve.Iso (P.obj (b m)).val (seq m).val) := ⟨hproj, hiso⟩
    have hp_eq : p m = hcond.2.some.hom ((P.realise (b m)).symm ⟨w m, hcond.1⟩) :=
      dif_pos hcond
    rw [hp_eq, ← intoUniversal_iso hcond.2.some]
    exact total_realise_aux P hcond.1 ((P.realise (b m)).symm ⟨w m, hcond.1⟩)
      (congrArg Subtype.val ((P.realise (b m)).apply_symm_apply ⟨w m, hcond.1⟩))

end ImplicitAtlas.Impl.Full.XP.Completion.HamiltonianFloer.TrajCompactLimitDomainApprox.Basic
end
