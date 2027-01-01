import ImplicitAtlas.Impl.Full.GW.AtlasRegularity.GeometricFamily.Fredholm.NearbyIndex.Formula.Compare.DbarSmooth

/-!
# Directional derivative of `dbarCoord` at `s = 0`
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

/-- Directional derivative of `s ↦ dbarCoord B a y (s • v) (s • L)` at `s = 0`. -/
theorem hasDerivAt_dbarCoord {I : Context} {g : G I} (hg : g.Good) {p : g.D.P}
    (B : BundleData I g p) (hS : SmoothFrame B) (a : B.A)
    {y : PlaneCoord} (hy : y ∈ (B.bundle.S.chart a).target)
    (v : I.R) (L : PlaneCoord →L[ℝ] I.R) :
    HasDerivAt (fun s : ℝ => dbarCoord B a y (s • v) (s • L))
      ((1 / 2 : ℝ) • (L (planeDir 0) + (B.bundle.J.J a y).mulVec (L (planeDir 1))) +
        (Z_dbar_raw B a y).mulVec v) 0 := by
  letI := I.J.ac.manifold
  have htube := hg.2.2.2.1
  let Ψ : I.R × (PlaneCoord →L[ℝ] I.R) → I.R := fun q => dbarCoord B a y q.1 q.2
  have hΨ_diff : DifferentiableAt ℝ Ψ ((0 : I.R), (0 : PlaneCoord →L[ℝ] I.R)) :=
    ((dbarCoord_contDiffAt hg B hS a hy 0).comp ((0 : I.R), (0 : PlaneCoord →L[ℝ] I.R))
      (contDiffAt_const.prod contDiffAt_id)).differentiableAt (by simp)
  have hcurve : HasDerivAt (fun s : ℝ => (s • v, s • L)) (v, L) 0 := by
    simpa using ((hasDerivAt_id (0 : ℝ)).smul_const v).prod ((hasDerivAt_id (0 : ℝ)).smul_const L)
  have hchain : HasDerivAt (fun s : ℝ => Ψ (s • v, s • L))
      (fderiv ℝ Ψ ((0 : I.R), (0 : PlaneCoord →L[ℝ] I.R)) (v, L)) 0 := by
    have h0 : ((0 : ℝ) • v, (0 : ℝ) • L) = ((0 : I.R), (0 : PlaneCoord →L[ℝ] I.R)) := by simp
    have h := HasFDerivAt.comp_hasDerivAt 0 (h0.symm ▸ hΨ_diff.hasFDerivAt) hcurve
    rw [h0] at h; exact h
  have hsplit : fderiv ℝ Ψ ((0 : I.R), (0 : PlaneCoord →L[ℝ] I.R)) (v, L) =
      fderiv ℝ Ψ ((0 : I.R), (0 : PlaneCoord →L[ℝ] I.R)) (0, L) +
      fderiv ℝ Ψ ((0 : I.R), (0 : PlaneCoord →L[ℝ] I.R)) (v, 0) := by
    rw [← map_add]; congr 1; ext <;> simp
  have hv_term : fderiv ℝ Ψ ((0 : I.R), (0 : PlaneCoord →L[ℝ] I.R)) (v, 0) =
      (Z_dbar_raw B a y).mulVec v := by
    have hinl : HasFDerivAt (fun u : I.R => (u, (0 : PlaneCoord →L[ℝ] I.R)))
        (ContinuousLinearMap.inl ℝ I.R (PlaneCoord →L[ℝ] I.R)) (0 : I.R) :=
      (ContinuousLinearMap.inl ℝ I.R (PlaneCoord →L[ℝ] I.R)).hasFDerivAt
    have h1 : HasFDerivAt (Ψ ∘ fun u : I.R => (u, (0 : PlaneCoord →L[ℝ] I.R)))
        ((fderiv ℝ Ψ ((0 : I.R), (0 : PlaneCoord →L[ℝ] I.R))).comp
          (ContinuousLinearMap.inl ℝ I.R (PlaneCoord →L[ℝ] I.R))) (0 : I.R) :=
      HasFDerivAt.comp (0 : I.R) hΨ_diff.hasFDerivAt hinl
    rw [Z_dbar_raw_mulVec,
      show (fun u : I.R => dbarCoord B a y u 0) = (Ψ ∘ fun u : I.R => (u, (0 : PlaneCoord →L[ℝ] I.R))) from rfl,
      h1.fderiv]; rfl
  have hL_term : fderiv ℝ Ψ ((0 : I.R), (0 : PlaneCoord →L[ℝ] I.R)) (0, L) =
      (1 / 2 : ℝ) • (L (planeDir 0) + (B.bundle.J.J a y).mulVec (L (planeDir 1))) := by
    have hL_curve : HasDerivAt (fun s : ℝ => ((0 : I.R), s • L)) ((0 : I.R), L) 0 :=
      (hasDerivAt_const (0 : ℝ) (0 : I.R)).prod (by simpa using (hasDerivAt_id (0 : ℝ)).smul_const L)
    have hL_deriv : HasDerivAt (fun s : ℝ => Ψ (0, s • L))
        (fderiv ℝ Ψ ((0 : I.R), (0 : PlaneCoord →L[ℝ] I.R)) (0, L)) 0 := by
      have h0 : ((0 : I.R), (0 : ℝ) • L) = ((0 : I.R), (0 : PlaneCoord →L[ℝ] I.R)) := by simp
      have h := HasFDerivAt.comp_hasDerivAt 0 (h0.symm ▸ hΨ_diff.hasFDerivAt) hL_curve
      rw [h0] at h; exact h
    set z := (B.bundle.S.chart a).symm y
    have hz : z ∈ (B.bundle.S.chart a).source := (B.bundle.S.chart a).map_target hy
    have hcz : B.bundle.S.chart a z = y := (B.bundle.S.chart a).right_inv hy
    have hsrc₀ : frameTX B a (y, 0) ∈ g.tube.source := by
      simpa [frameTX] using (htube.2.2.2.2.2.1 (baseMap B a y)).1
    have hexp_md : MDifferentiableAt 𝓘(ℝ, PlaneCoord × I.R) 𝓘(ℝ, I.V) (expChart B a) (y, 0) :=
      (expChart_contMDiffAt hg B hS a hy hsrc₀).mdifferentiableAt (by simp)
    have h0v : ∀ w : I.R,
        mfderiv 𝓘(ℝ, PlaneCoord × I.R) 𝓘(ℝ, I.V) (expChart B a) (y, 0) (0, w) = B.e a z w := by
      intro w
      let ι : I.R → PlaneCoord × I.R := fun u => (y, u)
      have hι : MDifferentiableAt 𝓘(ℝ, I.R) 𝓘(ℝ, PlaneCoord × I.R) ι 0 :=
        ((contDiffAt_const (n := ∞)).prod contDiffAt_id).contMDiffAt.mdifferentiableAt (by simp)
      have hcomp1 : mfderiv 𝓘(ℝ, I.R) 𝓘(ℝ, I.V) (expChart B a ∘ ι) 0 w =
          mfderiv 𝓘(ℝ, PlaneCoord × I.R) 𝓘(ℝ, I.V) (expChart B a) (y, 0) (0, w) := by
        rw [mfderiv_comp 0 hexp_md hι]
        have hdi : mfderiv 𝓘(ℝ, I.R) 𝓘(ℝ, PlaneCoord × I.R) ι 0 w = (0, w) := by
          have hinr : HasFDerivAt ι ((0 : I.R →L[ℝ] PlaneCoord).prod (ContinuousLinearMap.id ℝ I.R)) (0 : I.R) :=
            (hasFDerivAt_const y (0 : I.R)).prod (hasFDerivAt_id (0 : I.R))
          rw [mfderiv_eq_fderiv, hinr.fderiv]; rfl
        change (mfderiv 𝓘(ℝ, PlaneCoord × I.R) 𝓘(ℝ, I.V) (expChart B a) (y, 0))
          (mfderiv 𝓘(ℝ, I.R) 𝓘(ℝ, PlaneCoord × I.R) ι 0 w) = _
        rw [hdi]
      rw [← hcomp1]
      let E : I.R →L[ℝ] I.V := (B.e a z).toContinuousLinearMap
      let expX : I.V → I.X := fun u => g.tube.exp (baseMap B a y) u
      have hfn : expChart B a ∘ ι = expX ∘ ⇑E := rfl
      rw [hfn]
      have hexp_x : MDifferentiableAt 𝓘(ℝ, I.V) 𝓘(ℝ, I.V) expX (0 : I.V) := by
        have h1 : ContMDiffAt 𝓘(ℝ, I.V) 𝓘(ℝ, I.V).tangent ∞
            (fun u : I.V => (⟨baseMap B a y, u⟩ : I.TX)) (0 : I.V) :=
          contMDiffAt_tangentBundle_const_base (contDiffAt_id (x := (0 : I.V)))
        have h2 : ContMDiffAt 𝓘(ℝ, I.V).tangent 𝓘(ℝ, I.V) ∞
            (fun t : I.TX => g.tube.exp t.1 t.2) ⟨baseMap B a y, (0 : I.V)⟩ :=
          htube.2.2.1.contMDiffAt (htube.1.mem_nhds (htube.2.2.2.2.2.1 (baseMap B a y)).1)
        have h21 : ContMDiffAt 𝓘(ℝ, I.V) 𝓘(ℝ, I.V) ∞
            ((fun t : I.TX => g.tube.exp t.1 t.2) ∘ fun u : I.V => (⟨baseMap B a y, u⟩ : I.TX)) (0 : I.V) :=
          h2.comp (0 : I.V) h1
        exact h21.mdifferentiableAt (by simp)
      have hmc := mfderiv_comp (I := 𝓘(ℝ, I.R)) (I' := 𝓘(ℝ, I.V)) (I'' := 𝓘(ℝ, I.V))
        (g := expX) (f := (⇑E : I.R → I.V)) (0 : I.R)
        (by rw [map_zero]; exact hexp_x) E.differentiableAt.mdifferentiableAt
      rw [hmc]
      change (mfderiv 𝓘(ℝ, I.V) 𝓘(ℝ, I.V) expX (E 0))
        (mfderiv 𝓘(ℝ, I.R) 𝓘(ℝ, I.V) E 0 w) = E w
      rw [map_zero, mfderiv_eq_fderiv, E.fderiv]
      exact (htube.2.2.2.2.2.1 (baseMap B a y)).2.2.1 (E w)
    have haff : ∀ s : ℝ, Ψ (0, s • L) = Ψ (0, 0) +
        s • ((1 / 2 : ℝ) • (L (planeDir 0) + (B.bundle.J.J a y).mulVec (L (planeDir 1)))) := by
      intro s
      have hexp0 : expChart B a (y, 0) = baseMap B a y := by
        simpa [expChart] using (htube.2.2.2.2.2.1 (baseMap B a y)).2.1
      have hpt0 : ∀ w : I.V, g.tube.pt (expChart B a (y, 0)) (baseMap B a y) w = w := fun w => by
        rw [hexp0]; exact (htube.2.2.2.2.2.1 (baseMap B a y)).2.2.2 w
      have hd_split : ∀ dir : PlaneCoord,
          let a1 : I.V := (dExpChart B a y 0 (s • L) dir).2
          let a0 : I.V := (dExpChart B a y 0 0 dir).2
          let ev : I.V := B.e a z (L dir)
          a1 = a0 + s • ev := by
        intro dir
        have hvec : ((dir, (s • L) dir) : PlaneCoord × I.R) =
            (dir, (0 : I.R)) + s • ((0 : PlaneCoord), L dir) := by
          ext <;> simp
        let M : (PlaneCoord × I.R) →L[ℝ] I.V :=
          mfderiv 𝓘(ℝ, PlaneCoord × I.R) 𝓘(ℝ, I.V) (expChart B a) (y, 0)
        let ev : I.V := B.e a z (L dir)
        change M (dir, (s • L) dir) = M (dir, (0 : I.R)) + s • ev
        rw [hvec, map_add, map_smul]
        exact congrArg (fun u => M (dir, (0 : I.R)) + s • u) (h0v (L dir))
      have hJ : (B.e a z).symm (I.J.ac.endo (baseMap B a y) (B.e a z (L (planeDir 1)))) =
          (B.bundle.J.J a y).mulVec (L (planeDir 1)) := by
        have h1 := B.e_J a z hz (L (planeDir 1))
        rw [hcz] at h1
        change (B.e a z).symm (I.J.ac.endo (fibMap g p ((fibCurve g p).ν z)) (B.e a z (L (planeDir 1)))) = _
        rw [← h1, ContinuousLinearEquiv.symm_apply_apply]
      dsimp only [Ψ, dbarCoord]
      rw [hpt0 _, hpt0 _, hd_split (planeDir 0), hd_split (planeDir 1), hexp0]
      let a0 : I.V := (dExpChart B a y 0 0 (planeDir 0)).2
      let a1 : I.V := (dExpChart B a y 0 0 (planeDir 1)).2
      let e0 : I.V := B.e a z (L (planeDir 0))
      let e1 : I.V := B.e a z (L (planeDir 1))
      let J0 : I.V →L[ℝ] I.V := I.J.ac.endo (baseMap B a y)
      change (B.e a z).symm ((1 / 2 : ℝ) • (a0 + s • e0 + J0 (a1 + s • e1))) =
        (B.e a z).symm ((1 / 2 : ℝ) • (a0 + J0 a1)) +
        s • ((1 / 2 : ℝ) • (L (planeDir 0) + (B.bundle.J.J a y).mulVec (L (planeDir 1))))
      have hJe1 : (B.e a z).symm (J0 e1) = (B.bundle.J.J a y).mulVec (L (planeDir 1)) := hJ
      have he0 : (B.e a z).symm e0 = L (planeDir 0) := ContinuousLinearEquiv.symm_apply_apply _ _
      simp only [map_add, map_smul, he0, hJe1]
      module
    have haff_deriv : HasDerivAt (fun s : ℝ => Ψ (0, s • L))
        ((1 / 2 : ℝ) • (L (planeDir 0) + (B.bundle.J.J a y).mulVec (L (planeDir 1)))) 0 := by
      rw [show (fun s : ℝ => Ψ (0, s • L)) = fun s => Ψ (0, 0) +
          s • ((1 / 2 : ℝ) • (L (planeDir 0) + (B.bundle.J.J a y).mulVec (L (planeDir 1)))) from
        funext haff]
      simpa using (hasDerivAt_const (0 : ℝ) (Ψ (0, 0))).add
        ((hasDerivAt_id (0 : ℝ)).smul_const
          ((1 / 2 : ℝ) • (L (planeDir 0) + (B.bundle.J.J a y).mulVec (L (planeDir 1)))))
    exact hL_deriv.unique haff_deriv
  rw [hsplit, hL_term, hv_term] at hchain
  exact hchain


end ImplicitAtlas.Impl.Full.GW.AtlasRegularity.GeometricFamily.Fredholm.NearbyIndex.Formula.Compare
end
