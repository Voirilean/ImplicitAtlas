import ImplicitAtlas.Impl.Full.GW.AtlasRegularity.GeometricFamily.Fredholm.NearbyIndex.Formula.Compare.DbarDeriv

/-!
# Agreement of `dbarCoord` with the `antilinearPart` of `w.ResidueAt`
-/

noncomputable section

open scoped Manifold ContDiff Topology
open Set Filter
open ImplicitAtlas.Full ImplicitAtlas.Full.AN ImplicitAtlas.Full.EL ImplicitAtlas.Full.DM
open ImplicitAtlas.Full.GW ImplicitAtlas.Full.GW.AtlasFamily
open ImplicitAtlas.Full.GW.AtlasFamily.FredholmParts.Index.FormulaParts
open ImplicitAtlas.Impl.Full.GW.AtlasRegularity.GeometricFamily.Residual.Diff.Core.Formula

namespace ImplicitAtlas.Impl.Full.GW.AtlasRegularity.GeometricFamily.Fredholm.NearbyIndex.Formula.Compare

set_option maxHeartbeats 1600000

/-- At any regular point `y ∈ (chart a).target` where `localFld w B ξ a` is differentiable,
`dbarCoord B a` agrees with the `antilinearPart` of `w.ResidueAt p (s • ξ)` in frame `B.e`. -/
lemma dbarCoord_eq_antilinearPart {I : Context} {g : G I} {w : W g}
    (hg : g.Good) {p : g.D.P} (B : BundleData I g p) (hS : SmoothFrame B) (a : B.A)
    {ξ : (w.f p).X} {s : ℝ} (hs_dom : s • ξ ∈ w.dom p)
    {y : PlaneCoord} (hy : y ∈ (B.bundle.S.chart a).target)
    (hdiff : DifferentiableAt ℝ (localFld w B ξ a) y) :
    dbarCoord B a y (s • localFld w B ξ a y) (s • fderiv ℝ (localFld w B ξ a) y) =
      (B.e a ((B.bundle.S.chart a).symm y)).symm
        (g.tube.pt ((w.tuple p (s • ξ)).map (point g p ((B.bundle.S.chart a).symm y)))
          (baseMap B a y)
          (antilinearPart ((g.D.norm p).surface.j (chartMap B a y))
            (⇑(I.J.ac.endo ((w.tuple p (s • ξ)).map (point g p ((B.bundle.S.chart a).symm y)))))
            (⇑(mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, I.V)
              (fun l => (w.tuple p (s • ξ)).map ((g.D.norm p).ν l)) (chartMap B a y)))
            (chartDir B a y))) := by
  letI := I.J.ac.manifold
  have hfld_val : ∀ u : PlaneCoord,
      B.e a ((B.bundle.S.chart a).symm u) (s • localFld w B ξ a u) =
        w.fld p (s • ξ) (point g p ((B.bundle.S.chart a).symm u)) := fun u => by
    rw [map_smul, localFld, ContinuousLinearEquiv.apply_symm_apply, map_smul, Pi.smul_apply]
  have hmap_eq : ∀ u : PlaneCoord,
      (w.tuple p (s • ξ)).map ((g.D.norm p).ν (chartMap B a u)) =
        expChart B a (u, s • localFld w B ξ a u) := by
    intro u
    change g.tube.exp (g.u p ((g.D.norm p).ν (toRiem g p ((B.bundle.S.chart a).symm u))))
        (w.fld p (s • ξ) ((g.D.norm p).ν (toRiem g p ((B.bundle.S.chart a).symm u)))) =
      g.tube.exp (baseMap B a u) (B.e a ((B.bundle.S.chart a).symm u) (s • localFld w B ξ a u))
    rw [show (g.D.norm p).ν (toRiem g p ((B.bundle.S.chart a).symm u)) =
        point g p ((B.bundle.S.chart a).symm u) from
      (point_eq_norm_ν g p ((B.bundle.S.chart a).symm u)).symm, hfld_val u]
    rfl
  have hsrc : frameTX B a (y, s • localFld w B ξ a y) ∈ g.tube.source := by
    have hdom := hs_dom.2.2.1 (point g p ((B.bundle.S.chart a).symm y))
    change (⟨baseMap B a y, B.e a ((B.bundle.S.chart a).symm y) (s • localFld w B ξ a y)⟩ : I.TX) ∈ g.tube.source
    rw [hfld_val y]; exact hdom
  have hexp_md : MDifferentiableAt 𝓘(ℝ, PlaneCoord × I.R) 𝓘(ℝ, I.V) (expChart B a)
      (y, s • localFld w B ξ a y) :=
    (expChart_contMDiffAt hg B hS a hy hsrc).mdifferentiableAt (by simp)
  have hpair_md : MDifferentiableAt 𝓘(ℝ, PlaneCoord) 𝓘(ℝ, PlaneCoord × I.R)
      (fun u => (u, s • localFld w B ξ a u)) y :=
    (differentiableAt_id.prod (hdiff.const_smul s)).mdifferentiableAt
  have hcm_md : MDifferentiableAt 𝓘(ℝ, PlaneCoord) 𝓘(ℝ, ℂ) (chartMap B a) y :=
    ((chartMap_contMDiffOn B a).contMDiffAt ((B.bundle.S.isOpen_target a).mem_nhds hy)).mdifferentiableAt
      (by simp)
  let ginv : g.D.Riem p → PlaneCoord :=
    fun r => B.bundle.S.chart a ((g.D.S.P.norm (g.D.base p)).symm r)
  have hmem : (B.bundle.S.chart a).symm y ∈ (B.bundle.S.chart a).source :=
    (B.bundle.S.chart a).map_target hy
  have hginv_md : MDifferentiableAt 𝓘(ℝ, ℂ) 𝓘(ℝ, PlaneCoord) ginv (chartMap B a y) := by
    have hhol : ContMDiffAt 𝓘(ℂ, ℂ) 𝓘(ℂ, ℂ) ω
        (fun z : (fibCurve g p).N => planeToComplex (B.bundle.S.chart a z))
        ((B.bundle.S.chart a).symm y) :=
      (B.chart_holo a).2.1.contMDiffAt ((B.chart_holo a).1.mem_nhds hmem)
    have hreal : ContMDiffAt 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) ∞
        (fun z : (fibCurve g p).N => planeToComplex (B.bundle.S.chart a z))
        ((B.bundle.S.chart a).symm y) := by
      rw [contMDiffAt_iff] at hhol ⊢
      exact ⟨hhol.1, (((hhol.2.contDiffAt (by simp)).restrict_scalars ℝ).of_le le_top).contDiffWithinAt⟩
    have hch : ContMDiffAt 𝓘(ℝ, ℂ) 𝓘(ℝ, PlaneCoord) ∞ (B.bundle.S.chart a)
        ((g.D.S.P.norm (g.D.base p)).symm (chartMap B a y)) := by
      have hc := planeToComplex.symm.contDiff.contDiffAt.contMDiffAt.comp
        ((B.bundle.S.chart a).symm y) hreal
      have heq : (⇑planeToComplex.symm ∘ fun z => planeToComplex (B.bundle.S.chart a z)) =
          B.bundle.S.chart a := funext fun z => by simp
      rw [heq] at hc
      simpa [chartMap, toRiem] using hc
    have hns : ContMDiffAt 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) ∞ (g.D.S.P.norm (g.D.base p)).symm (chartMap B a y) :=
      (contMDiff_real_of_complex (g.D.S.P.norm (g.D.base p)).symm.contMDiff).contMDiffAt
    exact (hch.comp (chartMap B a y) hns).mdifferentiableAt (by simp)
  have htmap_md : MDifferentiableAt 𝓘(ℝ, ℂ) 𝓘(ℝ, I.V)
      (fun l => (w.tuple p (s • ξ)).map ((g.D.norm p).ν l)) (chartMap B a y) := by
    have hopen : IsOpen ((g.D.S.P.norm (g.D.base p)).symm ⁻¹' (B.bundle.S.chart a).source) :=
      (B.chart_holo a).1.preimage (g.D.S.P.norm (g.D.base p)).symm.continuous
    have hmem_r : chartMap B a y ∈ (g.D.S.P.norm (g.D.base p)).symm ⁻¹' (B.bundle.S.chart a).source := by
      simpa [chartMap, toRiem] using hmem
    have hcomp_ev : (fun l => (w.tuple p (s • ξ)).map ((g.D.norm p).ν l)) =ᶠ[𝓝 (chartMap B a y)]
        (fun l => expChart B a (ginv l, s • localFld w B ξ a (ginv l))) := by
      filter_upwards [hopen.mem_nhds hmem_r] with l hl
      have hcm_ginv : chartMap B a (ginv l) = l := by
        simp only [chartMap, toRiem, ginv]
        rw [(B.bundle.S.chart a).left_inv hl, (g.D.S.P.norm (g.D.base p)).apply_symm_apply]
      have := hmap_eq (ginv l)
      rwa [hcm_ginv] at this
    have hginv_y : ginv (chartMap B a y) = y := by
      simp only [ginv, chartMap, toRiem, (g.D.S.P.norm (g.D.base p)).symm_apply_apply,
        (B.bundle.S.chart a).right_inv hy]
    have hinner : MDifferentiableAt 𝓘(ℝ, PlaneCoord) 𝓘(ℝ, I.V)
        (expChart B a ∘ fun u => (u, s • localFld w B ξ a u)) (ginv (chartMap B a y)) := by
      rw [hginv_y]; exact hexp_md.comp y hpair_md
    exact (hinner.comp (chartMap B a y) hginv_md).congr_of_eventuallyEq hcomp_ev
  have hder_dir : ∀ dir : PlaneCoord,
      mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, I.V) (fun l => (w.tuple p (s • ξ)).map ((g.D.norm p).ν l))
          (chartMap B a y) (mfderiv 𝓘(ℝ, PlaneCoord) 𝓘(ℝ, ℂ) (chartMap B a) y dir) =
        ((dExpChart B a y (s • localFld w B ξ a y) (s • fderiv ℝ (localFld w B ξ a) y) dir).2 : I.V) := by
    intro dir
    have h1 := mfderiv_comp y htmap_md hcm_md
    have h2 := mfderiv_comp y hexp_md hpair_md
    have hfun : (fun l => (w.tuple p (s • ξ)).map ((g.D.norm p).ν l)) ∘ chartMap B a =
        expChart B a ∘ (fun u => (u, s • localFld w B ξ a u)) := funext hmap_eq
    rw [hfun] at h1
    have hcomp := congrArg (fun L => L dir) (h1.symm.trans h2)
    change mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, I.V) (fun l => (w.tuple p (s • ξ)).map ((g.D.norm p).ν l))
        (chartMap B a y) (mfderiv 𝓘(ℝ, PlaneCoord) 𝓘(ℝ, ℂ) (chartMap B a) y dir) =
      mfderiv 𝓘(ℝ, PlaneCoord × I.R) 𝓘(ℝ, I.V) (expChart B a) (y, s • localFld w B ξ a y)
        (mfderiv 𝓘(ℝ, PlaneCoord) 𝓘(ℝ, PlaneCoord × I.R) (fun u => (u, s • localFld w B ξ a u)) y dir) at hcomp
    rw [hcomp]
    have hpair_d : mfderiv 𝓘(ℝ, PlaneCoord) 𝓘(ℝ, PlaneCoord × I.R)
        (fun u => (u, s • localFld w B ξ a u)) y dir =
        (dir, (s • fderiv ℝ (localFld w B ξ a) y) dir) := by
      have hfd : HasFDerivAt (fun u : PlaneCoord => (u, s • localFld w B ξ a u))
          ((ContinuousLinearMap.id ℝ PlaneCoord).prod (s • fderiv ℝ (localFld w B ξ a) y)) y :=
        (hasFDerivAt_id y).prod (hdiff.hasFDerivAt.const_smul s)
      rw [mfderiv_eq_fderiv, hfd.fderiv]; rfl
    rw [hpair_d]; rfl
  have hpt_eq : (w.tuple p (s • ξ)).map (point g p ((B.bundle.S.chart a).symm y)) =
      expChart B a (y, s • localFld w B ξ a y) := by
    rw [point_eq_norm_ν]; exact hmap_eq y
  rw [hpt_eq]
  simp only [dbarCoord, antilinearPart]
  have hd0 := hder_dir (planeDir 0)
  have hd1 := hder_dir (planeDir 1)
  rw [chartMap_mfderiv_j B a hy] at hd1
  change (B.e a ((B.bundle.S.chart a).symm y)).symm (g.tube.pt _ _ ((1 / 2 : ℝ) • _)) =
    (B.e a ((B.bundle.S.chart a).symm y)).symm (g.tube.pt _ _ ((1 / 2 : ℝ) • _))
  congr 3
  rw [← hd0, ← hd1]
  rfl

end ImplicitAtlas.Impl.Full.GW.AtlasRegularity.GeometricFamily.Fredholm.NearbyIndex.Formula.Compare
end
