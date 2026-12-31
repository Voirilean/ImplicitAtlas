import ImplicitAtlas.Impl.Full.GW.AtlasRegularity.GeometricFamily.Fibres.Residual.Cylinders.VanishingLambda
import ImplicitAtlas.Impl.Full.GW.AtlasRegularity.GeometricFamily.Residual.Diff.Pointwise.TangentLift

/-!
# Pointwise Algebraic Formula for the Cylindrical Residual

Proves `neckForm_raw_eq_evalNeckExpr`: at every `y` with `valid (p.1 j) (y 1)`,
`g.neckForm p (raw S p t x) j b y = evalNeckExpr g j (u₀ y) (du₀ 0) (du₀ 1) (ξ_x y) (dξ_x 0) (dξ_x 1)`.
-/

noncomputable section

open scoped Manifold ContDiff Topology
open Set Filter
open ImplicitAtlas.Full ImplicitAtlas.Full.GW ImplicitAtlas.Full.GW.AtlasFamily
open ImplicitAtlas.Full.GW.AtlasFamilyFibres ImplicitAtlas.Full.GW.AtlasFamilyFibresResidual
open ImplicitAtlas.Full.GW.AtlasFamilyFibresPieces
open ImplicitAtlas.Full.AN ImplicitAtlas.Full.EL
open ImplicitAtlas.Impl.Full.GW.AtlasRegularity.GeometricFamily.Fibres.Cover
open ImplicitAtlas.Impl.Full.GW.AtlasRegularity.GeometricFamily.Residual.Diff.Pointwise

namespace ImplicitAtlas.Impl.Full.GW.AtlasRegularity.GeometricFamily.Fibres.Residual.Cylinders

set_option maxHeartbeats 2500000

/-- Exact algebraic formula for `g.neckForm p (raw S p t x) j b y` at any `y` with
`valid (p.1 j) (y 1)`, given a local smooth base representation `u₀` and differentiability of
`ξ_x` at `y`. -/
theorem neckForm_raw_eq_evalNeckExpr {I : Context} {g : G I} {S : FiberSpaces g}
    {p : g.D.P} {t : Picks S p} {R : ℝ}
    (hg : g.Good) (hp : p ∈ g.D.Ω) (hW : Window S p t R)
    {x : S.X p} (hx : ‖x‖ < R) (j : Fin g.D.N) (b : Bool) {y : PlaneCoord}
    (hy : valid (p.1 j) (y 1)) {u₀ : PlaneCoord → I.R}
    (hu₀_diff : DifferentiableAt ℝ u₀ y)
    (hu₀_eq : ∀ᶠ z in 𝓝 y,
      g.u p (g.c.endPt p j b z) = g.tube.exp (g.node j) ((g.nodeFrame j).symm (u₀ z)) ∧
      (⟨g.node j, (g.nodeFrame j).symm (u₀ z)⟩ : I.TX) ∈ g.tube.source)
    (hξ_diff : DifferentiableAt ℝ (g.neckField p (S.fld p x) j b) y) :
    g.neckForm p (raw S p t x) j b y =
      evalNeckExpr g j (u₀ y)
        (fderiv ℝ u₀ y (planeDir 0)) (fderiv ℝ u₀ y (planeDir 1))
        (g.neckField p (S.fld p x) j b y)
        (fderiv ℝ (g.neckField p (S.fld p x) j b) y (planeDir 0))
        (fderiv ℝ (g.neckField p (S.fld p x) j b) y (planeDir 1)) := by
  letI := I.J.ac.manifold
  have htube := hg.2.2.2.1
  have hdom_x := (hW.1 x hx).1
  have hpts_reg := (hW.1 x hx).2.1
  have hyw : y ∈ wide (p.1 j) := Cover.valid_mem_wide hy
  have hcyl_sm := (((hg.2.2.1.2 p hp).2.2 j).2.2.2 b).1
  have hcyl_pr := (((hg.2.2.1.2 p hp).2.2 j).2.2.2 b).2 y hyw
  have hq_reg : (g.c.endPt p j b y).val ∈ g.D.reg := hcyl_pr.2.1
  set ξ_x : PlaneCoord → I.R := g.neckField p (S.fld p x) j b
  have hq_in_dom : ∀ᶠ z in 𝓝 y,
      (u₀ z, ξ_x z) ∈ nodeDom g j ∧
      (moving S p t x).map (g.c.endPt p j b z) = nodeMap g j (u₀ z, ξ_x z) := by
    filter_upwards [hu₀_eq] with z ⟨huz, hsrcz⟩
    have hpt_inv : g.tube.pt (g.node j) (g.u p (g.c.endPt p j b z))
        ((g.nodeFrame j).symm (ξ_x z)) = S.fld p x (g.c.endPt p j b z) := by
      have htgt : (g.node j, g.u p (g.c.endPt p j b z)) ∈ g.tube.target := by
        rw [huz]; exact (htube.2.2.2.2.2.2.1 _ hsrcz).1
      have htgt' : (g.u p (g.c.endPt p j b z), g.node j) ∈ g.tube.target :=
        (htube.2.2.2.2.2.2.2 _ _ htgt).1
      change g.tube.pt (g.node j) (g.u p (g.c.endPt p j b z))
        ((g.nodeFrame j).symm (g.nodeFrame j
          (g.tube.pt (g.u p (g.c.endPt p j b z)) (g.node j)
            (S.fld p x (g.c.endPt p j b z))))) = _
      rw [LinearEquiv.symm_apply_apply]
      exact ((htube.2.2.2.2.2.2.2 _ _ htgt').2.2.2 _).1
    have hfld_src : (⟨g.u p (g.c.endPt p j b z), S.fld p x (g.c.endPt p j b z)⟩ : I.TX) ∈
        g.tube.source := hdom_x.2.2.1 (g.c.endPt p j b z)
    refine ⟨⟨hsrcz, ?_⟩, ?_⟩
    · rw [← huz, hpt_inv]; exact hfld_src
    · show g.tube.exp (g.u p (g.c.endPt p j b z)) (S.fld p x (g.c.endPt p j b z)) =
        g.tube.exp (g.tube.exp (g.node j) ((g.nodeFrame j).symm (u₀ z)))
          (g.tube.pt (g.node j) (g.tube.exp (g.node j) ((g.nodeFrame j).symm (u₀ z)))
            ((g.nodeFrame j).symm (ξ_x z)))
      rw [← huz, hpt_inv]
  have hy_dom : (u₀ y, ξ_x y) ∈ nodeDom g j := (hq_in_dom.self_of_nhds).1
  have hy_map : (moving S p t x).map (g.c.endPt p j b y) = nodeMap g j (u₀ y, ξ_x y) :=
    (hq_in_dom.self_of_nhds).2
  have huy : g.u p (g.c.endPt p j b y) = g.tube.exp (g.node j) ((g.nodeFrame j).symm (u₀ y)) :=
    (hu₀_eq.self_of_nhds).1
  let F : g.D.Riem p → I.X := fun l => (moving S p t x).map ((g.D.norm p).ν l)
  obtain ⟨ψ, hψ_md, hψ_y, hψ_inv⟩ :=
    exists_local_inverse_chart (wide_isOpen (p.1 j)) hyw hcyl_sm hcyl_pr.2.2.1
  have hnm_md : MDifferentiableAt 𝓘(ℝ, I.R × I.R) 𝓘(ℝ, I.V) (nodeMap g j) (u₀ y, ξ_x y) :=
    ((nodeMap_contMDiffOn hg j).contMDiffAt
      ((nodeDom_isOpen hg j).mem_nhds hy_dom)).mdifferentiableAt (by simp)
  have hpair_diff : DifferentiableAt ℝ (fun z => (u₀ z, ξ_x z)) y := hu₀_diff.prod hξ_diff
  have hpair_md : MDifferentiableAt 𝓘(ℝ, PlaneCoord) 𝓘(ℝ, I.R × I.R) (fun z => (u₀ z, ξ_x z)) y :=
    hpair_diff.mdifferentiableAt
  have hFcyl_eq : (F ∘ g.c.cyl p j b) =ᶠ[𝓝 y] (nodeMap g j ∘ fun z => (u₀ z, ξ_x z)) :=
    hq_in_dom.mono fun _ hz => hz.2
  have hF_eq : F =ᶠ[𝓝 (g.c.cyl p j b y)] ((nodeMap g j ∘ fun z => (u₀ z, ξ_x z)) ∘ ψ) := by
    have h1 : ∀ᶠ z in 𝓝 (g.c.cyl p j b y),
        F (g.c.cyl p j b (ψ z)) = nodeMap g j (u₀ (ψ z), ξ_x (ψ z)) :=
      hψ_md.continuousAt.eventually
        (p := fun w => F (g.c.cyl p j b w) = nodeMap g j (u₀ w, ξ_x w))
        (by rw [hψ_y]; exact hFcyl_eq)
    filter_upwards [h1, hψ_inv] with z hz1 hz2
    simpa [Function.comp_apply, hz2] using hz1
  have hF_md : MDifferentiableAt 𝓘(ℝ, ℂ) 𝓘(ℝ, I.V) F (g.c.cyl p j b y) := by
    have h1 : MDifferentiableAt 𝓘(ℝ, PlaneCoord) 𝓘(ℝ, I.V)
        (nodeMap g j ∘ fun z => (u₀ z, ξ_x z)) (ψ (g.c.cyl p j b y)) := by
      rw [hψ_y]; exact hnm_md.comp y hpair_md
    exact (h1.comp (g.c.cyl p j b y) hψ_md).congr_of_eventuallyEq hF_eq
  have hcyl_md : MDifferentiableAt 𝓘(ℝ, PlaneCoord) 𝓘(ℝ, ℂ) (g.c.cyl p j b) y :=
    (hcyl_sm.contMDiffAt ((wide_isOpen (p.1 j)).mem_nhds hyw)).mdifferentiableAt (by simp)
  have hderiv_dir : ∀ d : Fin 2,
      mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, I.V) F (g.c.cyl p j b y) (g.deriv p (g.c.cyl p j b) y (planeDir d)) =
        mfderiv 𝓘(ℝ, I.R × I.R) 𝓘(ℝ, I.V) (nodeMap g j) (u₀ y, ξ_x y)
          (fderiv ℝ u₀ y (planeDir d), fderiv ℝ ξ_x y (planeDir d)) := by
    intro d
    change (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, I.V) F (g.c.cyl p j b y)).comp
      (mfderiv 𝓘(ℝ, PlaneCoord) 𝓘(ℝ, ℂ) (g.c.cyl p j b) y) (planeDir d) = _
    rw [← mfderiv_comp y hF_md hcyl_md, hFcyl_eq.mfderiv_eq,
      mfderiv_comp y hnm_md hpair_md]
    change mfderiv 𝓘(ℝ, I.R × I.R) 𝓘(ℝ, I.V) (nodeMap g j) (u₀ y, ξ_x y)
      (mfderiv 𝓘(ℝ, PlaneCoord) 𝓘(ℝ, I.R × I.R) (fun z => (u₀ z, ξ_x z)) y (planeDir d)) = _
    rw [mfderiv_eq_fderiv]
    congr 1
    rw [(hu₀_diff.hasFDerivAt.prod hξ_diff.hasFDerivAt).fderiv]
    rfl
  have htgt1 : (nodeMap g j (u₀ y, ξ_x y), g.u p (g.c.endPt p j b y)) ∈ g.tube.target := by
    rw [huy]; exact (htube.2.2.2.2.2.2.2 _ _ (htube.2.2.2.2.2.2.1 _ hy_dom.2).1).1
  have htgt2 : (g.u p (g.c.endPt p j b y), g.node j) ∈ g.tube.target := by
    rw [huy]; exact (htube.2.2.2.2.2.2.2 _ _ (htube.2.2.2.2.2.2.1 _ hy_dom.1).1).1
  have hpt_J : ∀ w : I.V,
      g.anchored p j b y
        (g.tube.pt ((moving S p t x).map (g.c.endPt p j b y)) (g.u p (g.c.endPt p j b y))
          (I.J.ac.endo ((moving S p t x).map (g.c.endPt p j b y)) w)) =
      g.nodeFrame j (I.J.ac.endo (g.node j)
        (g.tube.pt (g.u p (g.c.endPt p j b y)) (g.node j)
          (g.tube.pt ((moving S p t x).map (g.c.endPt p j b y)) (g.u p (g.c.endPt p j b y)) w))) := by
    intro w
    unfold G.anchored
    rw [hy_map, ((htube.2.2.2.2.2.2.2 _ _ htgt1).2.2.2 w).2,
      ((htube.2.2.2.2.2.2.2 _ _ htgt2).2.2.2 _).2]
  have hpt_dir : ∀ d : Fin 2, ∀ r : Component I,
      g.anchored p j b y
        (g.tube.pt ((moving S p t x).map (g.c.endPt p j b y)) (g.u p (g.c.endPt p j b y))
          (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, I.V) F (g.c.cyl p j b y)
            (g.deriv p (g.c.cyl p j b) y (planeDir d)))) r =
      evalDir g j (u₀ y, ξ_x y) (fderiv ℝ u₀ y (planeDir d)) (fderiv ℝ ξ_x y (planeDir d)) r := by
    intro d r
    rw [hderiv_dir d]
    have heq : g.anchored p j b y
        (g.tube.pt ((moving S p t x).map (g.c.endPt p j b y)) (g.u p (g.c.endPt p j b y))
          (mfderiv 𝓘(ℝ, I.R × I.R) 𝓘(ℝ, I.V) (nodeMap g j) (u₀ y, ξ_x y)
            (fderiv ℝ u₀ y (planeDir d), fderiv ℝ ξ_x y (planeDir d)))) =
        nodeCoeff g j (fderiv ℝ u₀ y (planeDir d), fderiv ℝ ξ_x y (planeDir d)) (u₀ y, ξ_x y) := by
      unfold G.anchored nodeCoeff
      rw [huy, hy_map]
    rw [heq, nodeCoeff_eq_sum]
    rfl
  have hpi : (2 * Real.pi : ℝ) ≠ 0 := by positivity
  have hj1 : (g.D.norm p).surface.j (g.c.cyl p j b y)
      (g.deriv p (g.c.cyl p j b) y (planeDir 1)) =
      (2 * Real.pi)⁻¹ • g.deriv p (g.c.cyl p j b) y (planeDir 0) := by
    have h0 := hcyl_pr.2.2.2.1
    change g.deriv p (g.c.cyl p j b) y (planeDir 0) =
      (2 * Real.pi) • (g.D.norm p).surface.j (g.c.cyl p j b y)
        (g.deriv p (g.c.cyl p j b) y (planeDir 1)) at h0
    rw [h0, smul_smul, inv_mul_cancel₀ hpi, one_smul]
  have hj0 : (g.D.norm p).surface.j (g.c.cyl p j b y)
      (g.deriv p (g.c.cyl p j b) y (planeDir 0)) =
      -(2 * Real.pi) • g.deriv p (g.c.cyl p j b) y (planeDir 1) := by
    have h0 := hcyl_pr.2.2.2.1
    change g.deriv p (g.c.cyl p j b) y (planeDir 0) =
      (2 * Real.pi) • (g.D.norm p).surface.j (g.c.cyl p j b y)
        (g.deriv p (g.c.cyl p j b) y (planeDir 1)) at h0
    rw [h0]
    change Complex.I * ((2 * Real.pi : ℝ) •
      (Complex.I * g.deriv p (g.c.cyl p j b) y (planeDir 1))) = _
    rw [Algebra.mul_smul_comm, ← mul_assoc, Complex.I_mul_I, neg_one_mul, smul_neg, neg_smul]
  ext ⟨d, r⟩
  simp only [G.neckForm, raw, dif_pos hpts_reg, if_pos hq_reg, GWTuple.residualSection, gwResidual,
    antilinearPart]
  have hlam : ∀ w : ℂ, g.D.S.lam.pullback (moving S p t x).param (g.D.base p)
      (fun i => (t x i).val) (fun i => ⟨hpts_reg i, (t x i).property⟩)
      (g.c.cyl p j b y) ((moving S p t x).map (g.c.endPt p j b y)) w = 0 := fun w =>
    lam_pullback_eq_zero_on_valid hg hp j b hy _ (t x) hpts_reg _ w
  change g.anchored p j b y (g.tube.pt ((moving S p t x).map (g.c.endPt p j b y))
      (g.u p (g.c.endPt p j b y))
      ((1 / 2 : ℝ) • (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, I.V) F (g.c.cyl p j b y)
          (g.deriv p (g.c.cyl p j b) y (planeDir d)) +
        I.J.ac.endo ((moving S p t x).map (g.c.endPt p j b y))
          (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, I.V) F (g.c.cyl p j b y)
            ((g.D.norm p).surface.j (g.c.cyl p j b y)
              (g.deriv p (g.c.cyl p j b) y (planeDir d))))) +
        g.D.S.lam.pullback (moving S p t x).param (g.D.base p)
          (fun i => (t x i).val) (fun i => ⟨hpts_reg i, (t x i).property⟩)
          (g.c.cyl p j b y) ((moving S p t x).map (g.c.endPt p j b y))
          (g.deriv p (g.c.cyl p j b) y (planeDir d)))) r = _
  rw [hlam, add_zero]
  fin_cases d
  · simp only [Fin.zero_eta, Fin.isValue, hj0, evalNeckExpr, map_smul, map_add, map_neg,
      neg_smul, Pi.smul_apply, Pi.add_apply, Pi.neg_apply, smul_eq_mul, G.anchored]
    have h1 := hpt_dir 0 r
    have hJ1 := hpt_J (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, I.V) F (g.c.cyl p j b y)
      (g.deriv p (g.c.cyl p j b) y (planeDir 1)))
    have hJ1r := congrFun hJ1 r
    rw [J0Mat_mul] at hJ1r
    have hJ1' : g.nodeFrame j (g.tube.pt (g.u p (g.c.endPt p j b y)) (g.node j)
        (g.tube.pt ((moving S p t x).map (g.c.endPt p j b y)) (g.u p (g.c.endPt p j b y))
          (I.J.ac.endo ((moving S p t x).map (g.c.endPt p j b y))
            (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, I.V) F (g.c.cyl p j b y)
              (g.deriv p (g.c.cyl p j b) y (planeDir 1)))))) r =
        ∑ c : Component I, J0Mat g j r c *
          evalDir g j (u₀ y, ξ_x y) (fderiv ℝ u₀ y (planeDir 1)) (fderiv ℝ ξ_x y (planeDir 1)) c := by
      change g.anchored p j b y _ r = _
      rw [hJ1r]
      refine Finset.sum_congr rfl fun c _ => ?_
      rw [← hpt_dir 1 c]; rfl
    change (1 / 2 : ℝ) * (g.anchored p j b y
        (g.tube.pt ((moving S p t x).map (g.c.endPt p j b y)) (g.u p (g.c.endPt p j b y))
          (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, I.V) F (g.c.cyl p j b y)
            (g.deriv p (g.c.cyl p j b) y (planeDir 0)))) r +
      -(2 * Real.pi * g.nodeFrame j (g.tube.pt (g.u p (g.c.endPt p j b y)) (g.node j)
        (g.tube.pt ((moving S p t x).map (g.c.endPt p j b y)) (g.u p (g.c.endPt p j b y))
          (I.J.ac.endo ((moving S p t x).map (g.c.endPt p j b y))
            (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, I.V) F (g.c.cyl p j b y)
              (g.deriv p (g.c.cyl p j b) y (planeDir 1)))))) r)) = _
    rw [h1, hJ1']; ring
  · simp only [Fin.mk_one, Fin.isValue, hj1, evalNeckExpr, map_smul, map_add,
      Pi.smul_apply, Pi.add_apply, smul_eq_mul, G.anchored]
    have h1 := hpt_dir 1 r
    have hJ0 := hpt_J (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, I.V) F (g.c.cyl p j b y)
      (g.deriv p (g.c.cyl p j b) y (planeDir 0)))
    have hJ0r := congrFun hJ0 r
    rw [J0Mat_mul] at hJ0r
    have hJ0' : g.nodeFrame j (g.tube.pt (g.u p (g.c.endPt p j b y)) (g.node j)
        (g.tube.pt ((moving S p t x).map (g.c.endPt p j b y)) (g.u p (g.c.endPt p j b y))
          (I.J.ac.endo ((moving S p t x).map (g.c.endPt p j b y))
            (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, I.V) F (g.c.cyl p j b y)
              (g.deriv p (g.c.cyl p j b) y (planeDir 0)))))) r =
        ∑ c : Component I, J0Mat g j r c *
          evalDir g j (u₀ y, ξ_x y) (fderiv ℝ u₀ y (planeDir 0)) (fderiv ℝ ξ_x y (planeDir 0)) c := by
      change g.anchored p j b y _ r = _
      rw [hJ0r]
      refine Finset.sum_congr rfl fun c _ => ?_
      rw [← hpt_dir 0 c]; rfl
    change (1 / 2 : ℝ) * (g.anchored p j b y
        (g.tube.pt ((moving S p t x).map (g.c.endPt p j b y)) (g.u p (g.c.endPt p j b y))
          (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, I.V) F (g.c.cyl p j b y)
            (g.deriv p (g.c.cyl p j b) y (planeDir 1)))) r +
      (2 * Real.pi)⁻¹ * g.nodeFrame j (g.tube.pt (g.u p (g.c.endPt p j b y)) (g.node j)
        (g.tube.pt ((moving S p t x).map (g.c.endPt p j b y)) (g.u p (g.c.endPt p j b y))
          (I.J.ac.endo ((moving S p t x).map (g.c.endPt p j b y))
            (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, I.V) F (g.c.cyl p j b y)
              (g.deriv p (g.c.cyl p j b) y (planeDir 0)))))) r) = _
    rw [h1, hJ0']

end ImplicitAtlas.Impl.Full.GW.AtlasRegularity.GeometricFamily.Fibres.Residual.Cylinders
