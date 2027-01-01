import ImplicitAtlas.Impl.Full.GW.AtlasRegularity.GeometricFamily.Fredholm.NearbyIndex.Formula.Compare.FormExtNeckInv

/-!
# Continuity of weighted `(0,1)`-forms on neck/end annuli

Expresses `w.form p η (chartMap B a y) (chartDir B a y)` locally via `g.neckForm` inside
`g.c.middle p (Real.exp (-1 / 4))` using `exists_neck_chart_inv` to prove continuity in `I.TX`.
All accesses to `B : BundleData` use named projections only.
-/

noncomputable section

open scoped Manifold ContDiff Topology
open Set Filter
open ImplicitAtlas.Full ImplicitAtlas.Full.AN ImplicitAtlas.Full.EL ImplicitAtlas.Full.DM
open ImplicitAtlas.Full.GW ImplicitAtlas.Full.GW.AtlasFamily
open ImplicitAtlas.Full.GW.AtlasFamily.FredholmParts.Index.FormulaParts
open ImplicitAtlas.Impl.Full.GW.AtlasRegularity.GeometricFamily.Residual.Diff.Core.Formula
open ImplicitAtlas.Impl.Full.GW.AtlasRegularity.GeometricFamily.Residual.Diff.Pointwise

namespace ImplicitAtlas.Impl.Full.GW.AtlasRegularity.GeometricFamily.Fredholm.NearbyIndex.Formula.Compare

set_option maxHeartbeats 1600000

/-- Continuity of `y ↦ ⟨baseMap B a y, w.form p η (chartMap B a y) (chartDir B a y)⟩` at a
regular point lying in `g.c.middle p (Real.exp (-1 / 4))`. -/
lemma form_tx_continuousAt_neck {I : Context} {g : G I} {w : W g}
    (hg : g.Good) {p : g.D.P} (hp : p ∈ g.D.Ω) (hsp : w.SpacesAt p)
    (B : BundleData I g p) (η : (w.f p).H) (a : B.A)
    {y₀ : PlaneCoord} (hy₀ : y₀ ∈ (B.bundle.S.chart a).target)
    (hreg₀ : (point g p ((B.bundle.S.chart a).symm y₀)).val ∈ g.D.reg)
    (hmid : point g p ((B.bundle.S.chart a).symm y₀) ∈ g.c.middle p (Real.exp (-1 / 4))) :
    letI := I.J.ac.manifold
    ContinuousAt (fun y => (⟨baseMap B a y,
      w.form p η (chartMap B a y) (chartDir B a y)⟩ : I.TX)) y₀ := by
  letI := I.J.ac.manifold
  letI : FiniteDimensional ℝ I.V := I.J.ac.finite
  obtain ⟨hlin_all, _, _, -, hneck_sq, -⟩ := hsp.2.2.2.1 η
  obtain ⟨j, b, ψ, hb_of_ne, hψ_cd, hval_y₀, hcyl_ev⟩ :=
    exists_neck_chart_inv hg hp B a hy₀ hreg₀ hmid
  have hdir_ev : ∀ᶠ y in 𝓝 y₀,
      chartDir B a y =
        (fderiv ℝ ψ y (planeDir 0)) 0 • g.deriv p (g.c.cyl p j b) (ψ y) (planeDir 0) +
        (fderiv ℝ ψ y (planeDir 0)) 1 • g.deriv p (g.c.cyl p j b) (ψ y) (planeDir 1) := by
    have hwide_open : IsOpen (wide (p.1 j)) := by
      unfold wide
      refine (isOpen_Ioi.preimage (continuous_apply 1)).inter ?_
      by_cases ha : p.1 j = 0
      · simp only [ha, true_or]; exact isOpen_univ
      · simpa [ha] using isOpen_Iio.preimage (continuous_apply 1)
    filter_upwards [eventually_eventually_nhds.mpr hcyl_ev,
      (hψ_cd.of_le (by norm_num : (1 : WithTop ℕ∞) ≤ ∞)).eventually (by decide)]
      with y hy hψ_d
    have hcm_eq : chartMap B a =ᶠ[𝓝 y] g.c.cyl p j b ∘ ψ := hy.mono fun u hu => hu.2.2
    have hc_md : MDifferentiableAt 𝓘(ℝ, PlaneCoord) 𝓘(ℝ, ℂ) (g.c.cyl p j b) (ψ y) :=
      (((((hg.2.2.1.2 p hp).2.2 j).2.2.2 b).1).contMDiffAt
        (hwide_open.mem_nhds hy.self_of_nhds.2.1)).mdifferentiableAt (by simp)
    unfold chartDir
    rw [hcm_eq.mfderiv_eq, mfderiv_comp y hc_md (hψ_d.differentiableAt (by norm_num)).mdifferentiableAt]
    let L : PlaneCoord →L[ℝ] ℂ := mfderiv 𝓘(ℝ, PlaneCoord) 𝓘(ℝ, ℂ) (g.c.cyl p j b) (ψ y)
    change L (mfderiv 𝓘(ℝ, PlaneCoord) 𝓘(ℝ, PlaneCoord) ψ y (planeDir 0)) = _
    rw [mfderiv_eq_fderiv]
    exact (congrArg L (planeCoord_decomp_aux (fderiv ℝ ψ y (planeDir 0)))).trans
      (by rw [map_add, map_smul, map_smul]; rfl)
  have hnf_cont : ContinuousOn (g.neckForm p (w.form p η) j b) {y | valid (p.1 j) (y 1)} := by
    have hns := hneck_sq j
    unfold CylSq at hns
    by_cases ha : p.1 j = 0
    · rw [if_pos ha] at hns
      rcases hns with ⟨_, _, hx, hy, -⟩
      cases b; exact hy.1; exact hx.1
    · rw [if_neg ha] at hns
      rcases hns with ⟨_, hc⟩
      rw [hb_of_ne ha]; exact hc.1
  have hvalid_open_nhds : {y : PlaneCoord | valid (p.1 j) (y 1)} ∈ 𝓝 (ψ y₀) := by
    have hopen : IsOpen {y : PlaneCoord | 0 < y 1 ∧ (p.1 j = 0 ∨ y 1 < 6 * length (p.1 j))} := by
      refine (isOpen_Ioi.preimage (continuous_apply 1)).inter ?_
      by_cases ha : p.1 j = 0
      · simp only [ha, true_or]; exact isOpen_univ
      · simpa [ha] using isOpen_Iio.preimage (continuous_apply 1)
    exact Filter.mem_of_superset (hopen.mem_nhds hval_y₀)
      fun y hy => ⟨le_of_lt hy.1, hy.2.imp id le_of_lt⟩
  have hnf_at : ContinuousAt (g.neckForm p (w.form p η) j b) (ψ y₀) :=
    hnf_cont.continuousAt hvalid_open_nhds
  let vvec : PlaneCoord → I.V := fun y =>
    (g.nodeFrame j).symm
      ((fderiv ℝ ψ y (planeDir 0)) 0 • (fun k => g.neckForm p (w.form p η) j b (ψ y) (0, k)) +
       (fderiv ℝ ψ y (planeDir 0)) 1 • (fun k => g.neckForm p (w.form p η) j b (ψ y) (1, k)))
  have hvec_cont : ContinuousAt vvec y₀ := by
    have hfd : ContinuousAt (fun y => fderiv ℝ ψ y (planeDir 0)) y₀ :=
      (ContinuousLinearMap.apply ℝ PlaneCoord (planeDir 0)).continuous.continuousAt.comp
        ((hψ_cd.fderiv_right (m := 0) (by simp)).continuousAt)
    have hlin_c : ContinuousAt
        (fun y => (fderiv ℝ ψ y (planeDir 0)) 0 • (fun k => g.neckForm p (w.form p η) j b (ψ y) (0, k)) +
          (fderiv ℝ ψ y (planeDir 0)) 1 • (fun k => g.neckForm p (w.form p η) j b (ψ y) (1, k))) y₀ :=
      (((continuous_apply 0).continuousAt.comp hfd).smul
        (continuousAt_pi.mpr fun k => (continuous_apply (0, k)).continuousAt.comp
          (hnf_at.comp hψ_cd.continuousAt))).add
        (((continuous_apply 1).continuousAt.comp hfd).smul
        (continuousAt_pi.mpr fun k => (continuous_apply (1, k)).continuousAt.comp
          (hnf_at.comp hψ_cd.continuousAt)))
    exact (g.nodeFrame j).symm.toContinuousLinearEquiv.continuous.continuousAt.comp hlin_c
  have hpre_j := ((hg.2.2.2.2.1.2.2 p hp).2.2.2 j).2 b (ψ y₀) (hcyl_ev.self_of_nhds.1)
  have hbase_y₀ : baseMap B a y₀ = g.u p (g.c.endPt p j b (ψ y₀)) := by
    show g.u p (point g p ((B.bundle.S.chart a).symm y₀)) = _
    rw [point_eq_norm_ν, show toRiem g p ((B.bundle.S.chart a).symm y₀) = g.c.cyl p j b (ψ y₀) from
      hcyl_ev.self_of_nhds.2.2]
  have htgt_y₀ : (g.node j, baseMap B a y₀) ∈ g.tube.target := by
    rw [hbase_y₀, hpre_j.1]
    exact (hg.2.2.2.1.2.2.2.2.2.2.1 _ hpre_j.2.1).1
  have hpt_cont : ContinuousAt
      (fun y => (⟨baseMap B a y, g.tube.pt (g.node j) (baseMap B a y) (vvec y)⟩ : I.TX)) y₀ := by
    have hproj_cont : Continuous (fun t : I.TX => t.1) :=
      FiberBundle.continuous_proj I.V (TangentSpace 𝓘(ℝ, I.V))
    have hopen : IsOpen {t : I.TX × I.X | (t.1.1, t.2) ∈ g.tube.target} :=
      hg.2.2.2.1.2.1.preimage ((hproj_cont.comp continuous_fst).prod_mk continuous_snd)
    have hpt_at : ContinuousAt (fun t : I.TX × I.X => (⟨t.2, g.tube.pt t.1.1 t.2 t.1.2⟩ : I.TX))
        (⟨g.node j, vvec y₀⟩, baseMap B a y₀) :=
      (hg.2.2.2.1.2.2.2.2.1.contMDiffAt (hopen.mem_nhds htgt_y₀)).continuousAt
    have hsec : ContinuousAt (fun y => (⟨g.node j, vvec y⟩ : I.TX)) y₀ := by
      rw [FiberBundle.continuousAt_totalSpace]
      refine ⟨continuousAt_const, ?_⟩
      have heq : (fun y => ((trivializationAt I.V (TangentSpace 𝓘(ℝ, I.V)) (g.node j))
          (⟨g.node j, vvec y⟩ : I.TX)).2) = vvec := funext fun y =>
        (tangentBundleCore 𝓘(ℝ, I.V) I.X).coordChange_self (achart I.V (g.node j)) (g.node j)
          (mem_chart_source I.V (g.node j)) _
      rw [heq]; exact hvec_cont
    exact ContinuousAt.comp (f := fun y : PlaneCoord => ((⟨g.node j, vvec y⟩ : I.TX), baseMap B a y))
      hpt_at (hsec.prod (baseMap_contMDiffAt B a hy₀).continuousAt)
  refine hpt_cont.congr ?_
  filter_upwards [hcyl_ev, hdir_ev] with y ⟨hval, _, hcm⟩ hdir
  have hpre := ((hg.2.2.2.2.1.2.2 p hp).2.2.2 j).2 b (ψ y) hval
  have hbase_y : baseMap B a y = g.u p (g.c.endPt p j b (ψ y)) := by
    show g.u p (point g p ((B.bundle.S.chart a).symm y)) = _
    rw [point_eq_norm_ν, show toRiem g p ((B.bundle.S.chart a).symm y) = g.c.cyl p j b (ψ y) from hcm]
  have htgt_y : (g.node j, g.u p (g.c.endPt p j b (ψ y))) ∈ g.tube.target := by
    rw [hpre.1]; exact (hg.2.2.2.1.2.2.2.2.2.2.1 _ hpre.2.1).1
  have hsym := hg.2.2.2.1.2.2.2.2.2.2.2 _ _ htgt_y
  obtain ⟨l, hl⟩ := (hlin_all (g.c.cyl p j b (ψ y))).1
  have hval_eq : g.tube.pt (g.node j) (baseMap B a y) (vvec y) =
      w.form p η (chartMap B a y) (chartDir B a y) := by
    rw [hbase_y, hcm, hdir, hl, map_add, map_smul, map_smul]
    dsimp only [vvec]
    rw [map_add, map_smul, map_smul, map_add, map_smul, map_smul, ← hl]
    congr 2 <;> simp only [G.neckForm, G.anchored, LinearEquiv.symm_apply_apply] <;>
      exact ((hg.2.2.2.1.2.2.2.2.2.2.2 _ _ hsym.1).2.2.2 _).1
  exact Bundle.TotalSpace.ext rfl (heq_of_eq hval_eq)

end ImplicitAtlas.Impl.Full.GW.AtlasRegularity.GeometricFamily.Fredholm.NearbyIndex.Formula.Compare
