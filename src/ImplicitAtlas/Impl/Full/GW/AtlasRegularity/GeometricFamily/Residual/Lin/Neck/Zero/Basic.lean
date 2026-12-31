import Mathlib
import ImplicitAtlas.Specs.Full.GW.AtlasFamilyLinearNeck
import ImplicitAtlas.Impl.Full.AN.LocalEquations.Basic
import ImplicitAtlas.Impl.Full.GW.AtlasRegularity.GeometricFamily.Residual.Lin.Core.Center
import ImplicitAtlas.Impl.Full.GW.AtlasRegularity.GeometricFamily.Residual.Zero.Neck
import ImplicitAtlas.Impl.Full.GW.AtlasRegularity.GeometricFamily.Residual.Small.WeakJetUnique
import ImplicitAtlas.Impl.Full.GW.AtlasRegularity.GeometricFamily.Residual.Diff.Pointwise.SobolevC2
import ImplicitAtlas.Impl.Full.GW.AtlasRegularity.GeometricFamily.Residual.Diff.Pointwise.TangentLift
import ImplicitAtlas.Impl.Full.GW.AtlasRegularity.GeometricFamily.Fibres.Insert.Geometry

/-!
# Pardon (B.6.3) · Vanishing of Linearized Residual on Retained Nodes

Proves `ImplicitAtlas.Full.GW.AtlasFamilyLinearNeck.RetainedNodeZero`: when a node `j`
is retained (`p.1 j = 0`), the preglued map `g.u p` and preglued kernel field `w.pre p x`
coincide with the central fibre `p = 0` on both open cylinder ends `{y | 0 < y 1}`.
Since `lam.pullback` vanishes on `g.c.middle p 1`, the nonlinear residual along the line
`t ↦ t • w.pre p x` agrees with that along `t ↦ t • x.val` at `p = 0` on the ends.
Differentiating at `t = 0` and using `(w.f 0).D x.val = 0` shows `kernelDefect w p x`
vanishes identically on both ends, whence the `CylSq` contribution is `0`.
-/

noncomputable section

set_option autoImplicit false
set_option maxHeartbeats 2000000
set_option maxRecDepth 4000

open scoped Manifold ContDiff Topology
open Set Filter MeasureTheory
open ImplicitAtlas.Full ImplicitAtlas.Full.GW ImplicitAtlas.Full.GW.AtlasFamily
open ImplicitAtlas.Full.GW.AtlasFamilyResidual ImplicitAtlas.Full.GW.AtlasFamilyLinearNeck
open ImplicitAtlas.Full.AN ImplicitAtlas.Full.EL
open ImplicitAtlas.Impl.Full.GW.AtlasRegularity.GeometricFamily.Residual.Lin.Core
open ImplicitAtlas.Impl.Full.GW.AtlasRegularity.GeometricFamily.Residual.Zero.Neck
open ImplicitAtlas.Impl.Full.GW.AtlasRegularity.GeometricFamily.Residual.Small
open ImplicitAtlas.Impl.Full.GW.AtlasRegularity.GeometricFamily.Residual.Diff.Pointwise
open ImplicitAtlas.Impl.Full.GW.AtlasRegularity.GeometricFamily.Fibres.Insert

namespace ImplicitAtlas.Impl.Full.GW.AtlasRegularity.GeometricFamily.Residual.Lin.Neck.Zero.Basic

local instance modTop (I : Context) : TopologicalSpace I.Mod := I.τ I.B
local instance zTop (I : Context) : TopologicalSpace I.Z :=
  paramTopology (FinFam I.data (I.B \ I.A))

/-! ### 1. Zero function has zero `HasPieceNormSq` -/

private lemma hasPieceNormSq_zero {ι : Type} [Fintype ι] (r : CylinderRegion)
    (k : ℕ) (δ : ℝ) : HasPieceNormSq r 0 k δ 0 (0 : PlaneCoord → ι → ℝ) 0 := by
  let J : List (Fin 2) → PlaneCoord → ι → ℝ := fun _ _ _ => 0
  have hpj : ∀ x j, pieceJets 0 (0 : PlaneCoord → ι → ℝ) J x j = 0 := fun x j => by
    cases j <;> simp [pieceJets, J, frameNormSq, covTensorNormSq]
  refine ⟨J, ?_, ?_, ?_⟩
  · intro w hw
    clear hw
    induction w with
    | nil => exact EventuallyEq.rfl
    | cons d w ih =>
      refine ⟨J w, ih, (chartWeakCovDeriv_zero_iff _ _ _).mpr fun i => ?_⟩
      exact ⟨integrableOn_zero.locallyIntegrableOn, integrableOn_zero.locallyIntegrableOn,
        fun φ _ => by simp [J]⟩
  · unfold weightedFinite
    simp [weightedIntegrand, hpj, integrable_zero]
  · simp [frameNormSq, weightedIntegral, hpj]

/-! ### 2. Integer-shift periodicity of `g.c.cyl` and `g.neckForm` on retained ends -/

private lemma disc_add_int_dir0 (y : PlaneCoord) (m : ℤ) :
    disc (y + (m : ℝ) • planeDir 0) = disc y := by
  rw [disc_eq_exp, disc_eq_exp]
  have h0 : (y + (m : ℝ) • planeDir 0) 0 = y 0 + (m : ℝ) := by
    simp [planeDir, EuclideanSpace.single_apply]
  have h1 : (y + (m : ℝ) • planeDir 0) 1 = y 1 := by
    simp [planeDir, EuclideanSpace.single_apply]
  rw [h0, h1]
  have hexp : (-(y 1 : ℂ) + -(2 * Real.pi * ((y 0 + (m : ℝ) : ℝ) : ℂ)) * Complex.I) =
      (-(y 1 : ℂ) + -(2 * Real.pi * (y 0 : ℂ)) * Complex.I) +
        ((-m : ℤ) : ℂ) * (2 * Real.pi * Complex.I) := by
    push_cast; ring
  rw [hexp, Complex.exp_add, Complex.exp_int_mul_two_pi_mul_I, mul_one]

private lemma cyl_add_int_dir0 {I : Context} {g : G I} (hg : g.Good)
    {p : g.D.P} (hp : p ∈ g.D.Ω) {j : Fin g.D.N} (ha : p.1 j = 0) (d : Bool)
    {y : PlaneCoord} (hy : y ∈ wide (p.1 j)) (m : ℤ) :
    g.c.cyl p j d (y + (m : ℝ) • planeDir 0) = g.c.cyl p j d y := by
  have hy_m : y + (m : ℝ) • planeDir 0 ∈ wide (p.1 j) := by
    have h1 : (y + (m : ℝ) • planeDir 0) 1 = y 1 := by
      simp [planeDir, EuclideanSpace.single_apply]
    exact ⟨by rw [h1]; exact hy.1, Or.inl ha⟩
  have hN := ((hg.2.2.1.2 p hp).2.2 j).2.2.2 d
  have h1 := (hN.2 y hy).1
  have h2 := (hN.2 (y + (m : ℝ) • planeDir 0) hy_m).1
  have hreg := (hN.2 y hy).2.1
  have hbox : box (p.1 j) d (y + (m : ℝ) • planeDir 0) = box (p.1 j) d y := by
    simp only [box, ha, zero_div, disc_add_int_dir0]
  have hend : g.c.endPt p j d (y + (m : ℝ) • planeDir 0) = g.c.endPt p j d y := by
    rw [h2, h1, hbox]
  have hreg2 : ((g.D.norm p).ν (g.c.cyl p j d (y + (m : ℝ) • planeDir 0))).val ∈ g.D.reg := by
    change (g.c.endPt p j d (y + (m : ℝ) • planeDir 0)).val ∈ g.D.reg
    rw [hend]
    exact hreg
  exact (g.D.norm p).unique_lift _ _ hreg2 hend

private lemma neckForm_add_int_dir0 {I : Context} {g : G I} (hg : g.Good)
    {p : g.D.P} (hp : p ∈ g.D.Ω) {j : Fin g.D.N} (ha : p.1 j = 0) (d : Bool)
    (h : g.Form p) {y : PlaneCoord} (hy : y ∈ wide (p.1 j)) (m : ℤ)
    (l : Fin 2 × G.UnitFrame (I := I)) :
    g.neckForm p h j d (y + (m : ℝ) • planeDir 0) l = g.neckForm p h j d y l := by
  have hcyl_eq : g.c.cyl p j d (y + (m : ℝ) • planeDir 0) = g.c.cyl p j d y :=
    cyl_add_int_dir0 hg hp ha d hy m
  have hend_eq : g.c.endPt p j d (y + (m : ℝ) • planeDir 0) = g.c.endPt p j d y := by
    simp only [Cover.endPt, hcyl_eq]
  have hderiv_eq : g.deriv p (g.c.cyl p j d) (y + (m : ℝ) • planeDir 0) (planeDir l.1) =
      g.deriv p (g.c.cyl p j d) y (planeDir l.1) := by
    have hloc : (fun z => g.c.cyl p j d (z + (m : ℝ) • planeDir 0)) =ᶠ[𝓝 y] g.c.cyl p j d := by
      filter_upwards [(wide_open (p.1 j)).mem_nhds hy] with z hz
      exact cyl_add_int_dir0 hg hp ha d hz m
    have hsm := (((hg.2.2.1.2 p hp).2.2 j).2.2.2 d).1
    have hy_m : y + (m : ℝ) • planeDir 0 ∈ wide (p.1 j) := by
      have h1 : (y + (m : ℝ) • planeDir 0) 1 = y 1 := by
        simp [planeDir, EuclideanSpace.single_apply]
      exact ⟨by rw [h1]; exact hy.1, Or.inl ha⟩
    have hmd_cyl : MDifferentiableAt 𝓘(ℝ, PlaneCoord) 𝓘(ℝ, ℂ) (g.c.cyl p j d)
        (y + (m : ℝ) • planeDir 0) :=
      (hsm.contMDiffAt ((wide_open (p.1 j)).mem_nhds hy_m)).mdifferentiableAt (by simp)
    have hmd_add : MDifferentiableAt 𝓘(ℝ, PlaneCoord) 𝓘(ℝ, PlaneCoord)
        (fun z => z + (m : ℝ) • planeDir 0) y :=
      (differentiableAt_id.add (differentiableAt_const _)).mdifferentiableAt
    have hcomp := mfderiv_comp y hmd_cyl hmd_add
    have hadd_deriv : mfderiv 𝓘(ℝ, PlaneCoord) 𝓘(ℝ, PlaneCoord)
        (fun z => z + (m : ℝ) • planeDir 0) y = ContinuousLinearMap.id ℝ PlaneCoord := by
      rw [mfderiv_eq_fderiv]
      exact ((hasFDerivAt_id y).add_const _).fderiv
    have heq : mfderiv 𝓘(ℝ, PlaneCoord) 𝓘(ℝ, ℂ)
        (g.c.cyl p j d ∘ fun z => z + (m : ℝ) • planeDir 0) y =
        mfderiv 𝓘(ℝ, PlaneCoord) 𝓘(ℝ, ℂ) (g.c.cyl p j d) y := hloc.mfderiv_eq
    have heq' := DFunLike.congr_fun heq (planeDir l.1)
    rw [hcomp] at heq'
    simpa [ContinuousLinearMap.comp_apply, hadd_deriv] using heq'
  unfold G.neckForm G.anchored
  rw [hend_eq, hcyl_eq, hderiv_eq]

/-! ### 3. Local differentiability of `(w.tuple p ξ).map ∘ ν` on a retained end -/

private lemma tuple_map_mdifferentiableAt_end {I : Context} {g : G I} {w : W g}
    (hg : g.Good) {p : g.D.P} (hp : p ∈ g.D.Ω) (hSp : w.SpacesAt p)
    {j : Fin g.D.N} (ha : p.1 j = 0) {ξ : (w.f p).X} (hξ_dom : ξ ∈ w.dom p)
    (d : Bool) {y₀ : PlaneCoord} (hy₀ : y₀ ∈ PieceKind.bubbleEnd.region.strip)
    (hy0_lo : 0 ≤ y₀ 0) (hy0_hi : y₀ 0 < 1) :
    letI := I.J.ac.manifold
    MDifferentiableAt 𝓘(ℝ, ℂ) 𝓘(ℝ, I.V)
      (fun l => (w.tuple p ξ).map ((g.D.norm p).ν l)) (g.c.cyl p j d y₀) := by
  letI := I.J.ac.manifold
  have hk6 : 6 ≤ g.D.k := hg.1.2.2.2.2.2.2.2.2.1
  have hδ_pos : 0 < g.D.δ := hg.1.2.2.2.2.2.2.2.2.2.1
  have hy_pos : 0 < y₀ 1 := by
    simpa [PieceKind.region, CylinderRegion.strip] using hy₀
  have hy_wide : y₀ ∈ wide (p.1 j) := ⟨by linarith, Or.inl ha⟩
  have hy_val : valid (p.1 j) (y₀ 1) := ⟨le_of_lt hy_pos, Or.inl ha⟩
  have hNA_j := (hg.2.2.1.2 p hp).2.2 j
  have hcyl_smooth := (hNA_j.2.2.2 d).1
  have hcyl_bij := ((hNA_j.2.2.2 d).2 y₀ hy_wide).2.2.1
  obtain ⟨ψ, hψ_md, hψ_eq, hφψ⟩ :=
    exists_local_inverse_chart (wide_open (p.1 j)) hy_wide hcyl_smooth hcyl_bij
  have hPreg_p := hg.2.2.2.2.1.2.2 p hp
  have hu_cyl_cd : ContMDiffOn 𝓘(ℝ, PlaneCoord) 𝓘(ℝ, I.V) ∞
      (fun y => g.u p (g.c.endPt p j d y)) (wide (p.1 j)) := fun y hy =>
    ((hPreg_p.1 (g.c.cyl p j d y)).comp y
      (hcyl_smooth.contMDiffAt ((wide_open (p.1 j)).mem_nhds hy))).contMDiffWithinAt
  have hpt_node_tgt : ∀ y, valid (p.1 j) (y 1) →
      (g.node j, g.u p (g.c.endPt p j d y)) ∈ g.tube.target := fun y hy => by
    have hpr := (hPreg_p.2.2.2 j).2 d y hy
    have ht := hg.2.2.2.1.2.2.2.2.2.2.1 ⟨g.node j, g.flat p j d (y 1, y 0)⟩ hpr.2.1
    simpa [← hpr.1] using ht.1
  have hpt_cancel : ∀ y, valid (p.1 j) (y 1) → ∀ v : I.V,
      g.tube.pt (g.node j) (g.u p (g.c.endPt p j d y))
        ((g.nodeFrame j).symm (g.anchored p j d y v)) = v := fun y hy v => by
    simp only [G.anchored, LinearEquiv.symm_apply_apply]
    have htgt := (hg.2.2.2.1.2.2.2.2.2.2.2 _ _ (hpt_node_tgt y hy)).1
    exact (hg.2.2.2.1.2.2.2.2.2.2.2 _ _ htgt).2.2.2 v |>.1
  let F_vec : PlaneCoord → I.R := g.neckField p (w.fld p ξ) j d
  let lift_n : PlaneCoord × I.R → I.TX := fun t =>
    ⟨g.u p (g.c.endPt p j d t.1),
      g.tube.pt (g.node j) (g.u p (g.c.endPt p j d t.1)) ((g.nodeFrame j).symm t.2)⟩
  let Ψ : PlaneCoord × I.R → I.X := fun t => g.tube.exp (lift_n t).1 (lift_n t).2
  have hstrip_open : IsOpen PieceKind.bubbleEnd.region.strip := CylinderRegion.isOpen_strip _
  have hstrip_valid : ∀ y ∈ PieceKind.bubbleEnd.region.strip, valid (p.1 j) (y 1) := fun y hy =>
    ⟨le_of_lt (by simpa [PieceKind.region, CylinderRegion.strip] using hy), Or.inl ha⟩
  have hlift_cd : ContMDiffOn 𝓘(ℝ, PlaneCoord × I.R) 𝓘(ℝ, I.V).tangent ∞ lift_n
      (PieceKind.bubbleEnd.region.strip ×ˢ univ) := by
    have h1 : ContMDiffOn 𝓘(ℝ, PlaneCoord × I.R) (𝓘(ℝ, I.V).tangent.prod 𝓘(ℝ, I.V)) ∞
        (fun t : PlaneCoord × I.R =>
          ((⟨g.node j, (g.nodeFrame j).symm t.2⟩ : I.TX), g.u p (g.c.endPt p j d t.1)))
        (PieceKind.bubbleEnd.region.strip ×ˢ univ) := by
      have hcomp1 : ContMDiff 𝓘(ℝ, PlaneCoord × I.R) 𝓘(ℝ, I.V).tangent ∞
          (fun t : PlaneCoord × I.R => (⟨g.node j, (g.nodeFrame j).symm t.2⟩ : I.TX)) :=
        (contMDiff_tangent_const_base_clm (g.node j)
          (g.nodeFrame j).symm.toContinuousLinearMap).comp
          (ContinuousLinearMap.snd ℝ PlaneCoord I.R).contDiff.contMDiff
      refine hcomp1.contMDiffOn.prod_mk ?_
      have hsub_w : PieceKind.bubbleEnd.region.strip ⊆ wide (p.1 j) := fun y hy =>
        ⟨by linarith [(hstrip_valid y hy).1], Or.inl ha⟩
      exact (hu_cyl_cd.mono hsub_w).comp
        (ContinuousLinearMap.fst ℝ PlaneCoord I.R).contDiff.contMDiff.contMDiffOn fun t ht => ht.1
    exact hg.2.2.2.1.2.2.2.2.1.comp h1 fun t ht => hpt_node_tgt t.1 (hstrip_valid t.1 ht.1)
  let UΨ : Set (PlaneCoord × I.R) :=
    (PieceKind.bubbleEnd.region.strip ×ˢ univ) ∩ (lift_n ⁻¹' g.tube.source)
  have hUΨ_open : IsOpen UΨ :=
    hlift_cd.continuousOn.isOpen_inter_preimage (hstrip_open.prod isOpen_univ) hg.2.2.2.1.1
  have hmemΨ : (y₀, F_vec y₀) ∈ UΨ := by
    refine ⟨⟨hy₀, mem_univ _⟩, ?_⟩
    change (⟨g.u p (g.c.endPt p j d y₀),
      g.tube.pt (g.node j) (g.u p (g.c.endPt p j d y₀))
        ((g.nodeFrame j).symm (F_vec y₀))⟩ : I.TX) ∈ g.tube.source
    simp only [F_vec, G.neckField]
    rw [hpt_cancel y₀ hy_val]
    exact hξ_dom.2.2.1 (g.c.endPt p j d y₀)
  have hΨ_md : MDifferentiableAt 𝓘(ℝ, PlaneCoord × I.R) 𝓘(ℝ, I.V) Ψ (y₀, F_vec y₀) :=
    ((hg.2.2.2.1.2.2.1.comp (hlift_cd.mono inter_subset_left) fun t ht => ht.2).contMDiffAt
      (hUΨ_open.mem_nhds hmemΨ)).mdifferentiableAt (by simp)
  have hF_diff : DifferentiableAt ℝ F_vec y₀ := by
    rcases (hSp.2.2.1 ξ).2 with ⟨_, _, _, hCyl, _⟩
    have hj_cyl := hCyl j
    unfold CylSq at hj_cyl
    simp only [ha, ↓reduceIte] at hj_cyl
    rcases hj_cyl with ⟨_, _, ht_p, hf_p, _⟩
    have hsub0 : PieceKind.bubbleEnd.region.strip ⊆ {y : PlaneCoord | valid 0 (y 1)} :=
      fun y hy => ⟨le_of_lt (by simpa [PieceKind.region, CylinderRegion.strip] using hy), Or.inl rfl⟩
    have hcd2 : ContDiffAt ℝ 2 F_vec y₀ := by
      cases d
      · exact pieceNormSq_contDiffAt (by omega) (le_of_lt hδ_pos)
          (hf_p.1.mono hsub0) hf_p.2.1 hf_p.2.2.2 hy₀ hy0_lo hy0_hi
      · exact pieceNormSq_contDiffAt (by omega) (le_of_lt hδ_pos)
          (ht_p.1.mono hsub0) ht_p.2.1 ht_p.2.2.2 hy₀ hy0_lo hy0_hi
    exact hcd2.differentiableAt (by norm_num)
  have hmatch : ∀ᶠ y in 𝓝 y₀,
      (w.tuple p ξ).map ((g.D.norm p).ν (g.c.cyl p j d y)) = Ψ (y, F_vec y) := by
    filter_upwards [hstrip_open.mem_nhds hy₀] with y hy
    simp only [Ψ, lift_n, F_vec, W.tuple, G.neckField]
    rw [hpt_cancel y (hstrip_valid y hy)]
  have hloc : (fun z => (w.tuple p ξ).map ((g.D.norm p).ν z)) =ᶠ[𝓝 (g.c.cyl p j d y₀)]
      (fun z => Ψ (ψ z, F_vec (ψ z))) := by
    have h1 : ∀ᶠ z in 𝓝 (g.c.cyl p j d y₀),
        (w.tuple p ξ).map ((g.D.norm p).ν (g.c.cyl p j d (ψ z))) = Ψ (ψ z, F_vec (ψ z)) :=
      hψ_md.continuousAt.eventually (by rwa [hψ_eq])
    filter_upwards [h1, hφψ] with z hz1 hz2
    rwa [hz2] at hz1
  have h_inner : MDifferentiableAt 𝓘(ℝ, ℂ) 𝓘(ℝ, PlaneCoord × I.R)
      (fun z => (ψ z, F_vec (ψ z))) (g.c.cyl p j d y₀) := by
    rw [mdifferentiableAt_iff]
    have hψ_w : DifferentiableAt ℝ (ψ ∘ (extChartAt 𝓘(ℝ, ℂ) (g.c.cyl p j d y₀)).symm)
        (extChartAt 𝓘(ℝ, ℂ) (g.c.cyl p j d y₀) (g.c.cyl p j d y₀)) := by
      have h := hψ_md.differentiableWithinAt_writtenInExtChartAt
      simpa [writtenInExtChartAt, extChartAt_model_space_eq_id, range_id,
        differentiableWithinAt_univ] using h
    have hF_w : DifferentiableAt ℝ (F_vec ∘ ψ ∘ (extChartAt 𝓘(ℝ, ℂ) (g.c.cyl p j d y₀)).symm)
        (extChartAt 𝓘(ℝ, ℂ) (g.c.cyl p j d y₀) (g.c.cyl p j d y₀)) := by
      have hFy' : DifferentiableAt ℝ F_vec
          ((ψ ∘ (extChartAt 𝓘(ℝ, ℂ) (g.c.cyl p j d y₀)).symm)
            (extChartAt 𝓘(ℝ, ℂ) (g.c.cyl p j d y₀) (g.c.cyl p j d y₀))) := by
        simp only [Function.comp_apply, PartialEquiv.left_inv _ (mem_extChartAt_source _), hψ_eq]
        exact hF_diff
      exact hFy'.comp _ hψ_w
    refine ⟨hψ_md.continuousAt.prod (by
        have hFc : ContinuousAt F_vec (ψ (g.c.cyl p j d y₀)) := by
          rw [hψ_eq]; exact hF_diff.continuousAt
        exact ContinuousAt.comp (g := F_vec) (f := ψ) hFc hψ_md.continuousAt), ?_⟩
    simpa [writtenInExtChartAt, extChartAt_model_space_eq_id, range_id] using
      (hψ_w.prod hF_w).differentiableWithinAt
  have h_rhs : MDifferentiableAt 𝓘(ℝ, ℂ) 𝓘(ℝ, I.V)
      (fun z => Ψ (ψ z, F_vec (ψ z))) (g.c.cyl p j d y₀) := by
    have hΨ0 : MDifferentiableAt 𝓘(ℝ, PlaneCoord × I.R) 𝓘(ℝ, I.V) Ψ
        (ψ (g.c.cyl p j d y₀), F_vec (ψ (g.c.cyl p j d y₀))) := by
      rwa [hψ_eq]
    exact hΨ0.comp (g.c.cyl p j d y₀) h_inner
  exact h_rhs.congr_of_eventuallyEq hloc

/-! ### 4. Pointwise equality of nonlinear residuals along the line `t ↦ t • w.pre p x` -/

private lemma u_eq_central_on_end {I : Context} {g : G I} (hg : g.Good)
    {p : g.D.P} (hp : p ∈ g.D.Ω) {j : Fin g.D.N} (ha : p.1 j = 0)
    (d : Bool) {y : PlaneCoord} (hy : 0 < y 1) :
    g.u p (g.c.endPt p j d y) = g.u 0 (g.c.endPt 0 j d y) := by
  have h0 : (0 : g.D.P) ∈ g.D.Ω := mem_of_mem_nhds (omega_nhds hg)
  have hp_eq := ((hg.2.2.2.2.1.2.2 p hp).2.2.2 j).2 d y ⟨le_of_lt hy, Or.inl ha⟩ |>.1
  have h0_eq := ((hg.2.2.2.2.1.2.2 0 h0).2.2.2 j).2 d y ⟨le_of_lt hy, Or.inl rfl⟩ |>.1
  have hflat : g.flat p j d (y 1, y 0) = g.flat 0 j d (y 1, y 0) := by
    simp only [G.flat, ha, Prod.fst_zero, Pi.zero_apply, ↓reduceIte]
  rw [hp_eq, h0_eq, hflat]

private lemma tuple_map_eq_central_on_end {I : Context} {g : G I} {w : W g}
    (hg : g.Good) {p : g.D.P} (hp : p ∈ g.D.Ω) {j : Fin g.D.N} (ha : p.1 j = 0)
    {x : w.K} (hins : w.Insert p true x.val (w.pre p x))
    (d : Bool) (t : ℝ) {y : PlaneCoord} (hy : 0 < y 1) :
    (w.tuple p (t • w.pre p x)).map (g.c.endPt p j d y) =
      (w.tuple 0 (t • x.val)).map (g.c.endPt 0 j d y) := by
  have hu := u_eq_central_on_end hg hp ha d hy
  have hfld : w.fld p (w.pre p x) (g.c.endPt p j d y) =
      w.fld 0 x.val (g.c.endPt 0 j d y) := by
    have h := (hins.2.2 j).2 d y ⟨le_of_lt hy, Or.inl ha⟩
    simpa only [ha, ↓reduceIte, plane_eta] using h
  simp only [W.tuple, _root_.map_smul, Pi.smul_apply, hu, hfld]

private lemma neckForm_eq_central_at_t {I : Context} {g : G I} {w : W g}
    (hg : g.Good) {p : g.D.P} (hp : p ∈ g.D.Ω)
    (hSp_p : w.SpacesAt p) (hSp_0 : w.SpacesAt 0)
    {j : Fin g.D.N} (ha : p.1 j = 0)
    {x : w.K} (hins : w.Insert p true x.val (w.pre p x))
    (d : Bool) {y₀ : PlaneCoord} (hy₀ : y₀ ∈ PieceKind.bubbleEnd.region.strip)
    (hy0_lo : 0 ≤ y₀ 0) (hy0_hi : y₀ 0 < 1) {t : ℝ}
    (hdom_p : t • w.pre p x ∈ w.dom p) (hres_p : w.ResidueAt p (t • w.pre p x) ((w.f p).F (t • w.pre p x)))
    (hdom_0 : t • x.val ∈ w.dom 0) (hres_0 : w.ResidueAt 0 (t • x.val) ((w.f 0).F (t • x.val)))
    (l : Fin 2 × G.UnitFrame (I := I)) :
    g.neckForm p (w.form p ((w.f p).F (t • w.pre p x))) j d y₀ l =
      g.neckForm 0 (w.form 0 ((w.f 0).F (t • x.val))) j d y₀ l := by
  letI := I.J.ac.manifold
  have h0 : (0 : g.D.P) ∈ g.D.Ω := mem_of_mem_nhds (omega_nhds hg)
  have hy_pos : 0 < y₀ 1 := by
    simpa [PieceKind.region, CylinderRegion.strip] using hy₀
  have hwide_p : y₀ ∈ wide (p.1 j) := ⟨by linarith, Or.inl ha⟩
  have hwide_0 : y₀ ∈ wide ((0 : g.D.P).1 j) := ⟨by linarith, Or.inl rfl⟩
  have hNp := (((hg.2.2.1.2 p hp).2.2 j).2.2.2 d).2 y₀ hwide_p
  have hN0 := (((hg.2.2.1.2 0 h0).2.2 j).2.2.2 d).2 y₀ hwide_0
  have hsmp := (((hg.2.2.1.2 p hp).2.2 j).2.2.2 d).1
  have hsm0 := (((hg.2.2.1.2 0 h0).2.2 j).2.2.2 d).1
  have hcyl_p : MDifferentiableAt 𝓘(ℝ, PlaneCoord) 𝓘(ℝ, ℂ) (g.c.cyl p j d) y₀ :=
    (hsmp.contMDiffAt ((wide_open _).mem_nhds hwide_p)).mdifferentiableAt (by simp)
  have hcyl_0 : MDifferentiableAt 𝓘(ℝ, PlaneCoord) 𝓘(ℝ, ℂ) (g.c.cyl 0 j d) y₀ :=
    (hsm0.contMDiffAt ((wide_open _).mem_nhds hwide_0)).mdifferentiableAt (by simp)
  have hu_p_md := tuple_map_mdifferentiableAt_end hg hp hSp_p ha hdom_p d hy₀ hy0_lo hy0_hi
  have hu_0_md := tuple_map_mdifferentiableAt_end hg h0 hSp_0 (j := j) rfl hdom_0 d hy₀ hy0_lo hy0_hi
  have hloc_eq : (fun y => (w.tuple p (t • w.pre p x)).map ((g.D.norm p).ν (g.c.cyl p j d y))) =ᶠ[𝓝 y₀]
      (fun y => (w.tuple 0 (t • x.val)).map ((g.D.norm 0).ν (g.c.cyl 0 j d y))) := by
    filter_upwards [(CylinderRegion.isOpen_strip _).mem_nhds hy₀] with y hy
    have hy' : 0 < y 1 := by simpa [PieceKind.region, CylinderRegion.strip] using hy
    exact tuple_map_eq_central_on_end hg hp ha hins d t hy'
  have hdu_eq : ∀ e : PlaneCoord,
      mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, I.V)
        (fun z => (w.tuple p (t • w.pre p x)).map ((g.D.norm p).ν z)) (g.c.cyl p j d y₀)
        (g.deriv p (g.c.cyl p j d) y₀ e) =
      mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, I.V)
        (fun z => (w.tuple 0 (t • x.val)).map ((g.D.norm 0).ν z)) (g.c.cyl 0 j d y₀)
        (g.deriv 0 (g.c.cyl 0 j d) y₀ e) := fun e => by
    have hc_p := mfderiv_comp y₀ hu_p_md hcyl_p
    have hc_0 := mfderiv_comp y₀ hu_0_md hcyl_0
    have hmf := hloc_eq.mfderiv_eq (I := 𝓘(ℝ, PlaneCoord)) (I' := 𝓘(ℝ, I.V))
    change (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, I.V) _ (g.c.cyl p j d y₀)).comp
        (mfderiv 𝓘(ℝ, PlaneCoord) 𝓘(ℝ, ℂ) (g.c.cyl p j d) y₀) e =
      (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, I.V) _ (g.c.cyl 0 j d y₀)).comp
        (mfderiv 𝓘(ℝ, PlaneCoord) 𝓘(ℝ, ℂ) (g.c.cyl 0 j d) y₀) e
    rw [← hc_p, ← hc_0]
    exact DFunLike.congr_fun hmf e
  have h2π : (2 * Real.pi : ℝ) ≠ 0 := by positivity
  have hrel_p : (g.D.norm p).surface.j (g.c.cyl p j d y₀)
      (g.deriv p (g.c.cyl p j d) y₀ (planeDir l.1)) =
      cst l.1 • g.deriv p (g.c.cyl p j d) y₀ (planeDir (1 - l.1)) := by
    have hd0 : g.deriv p (g.c.cyl p j d) y₀ (planeDir 0) =
        (2 * Real.pi) • (Complex.I * g.deriv p (g.c.cyl p j d) y₀ (planeDir 1)) := hNp.2.2.2.1
    rcases (by omega : l.1 = 0 ∨ l.1 = 1) with h | h <;> rw [h]
    · show Complex.I * g.deriv p (g.c.cyl p j d) y₀ (planeDir 0) =
        (-(2 * Real.pi)) • g.deriv p (g.c.cyl p j d) y₀ (planeDir 1)
      rw [hd0]
      simp only [Complex.real_smul]
      push_cast
      ring_nf
      rw [Complex.I_sq]
      ring
    · show Complex.I * g.deriv p (g.c.cyl p j d) y₀ (planeDir 1) =
        (2 * Real.pi)⁻¹ • g.deriv p (g.c.cyl p j d) y₀ (planeDir 0)
      rw [hd0, inv_smul_smul₀ h2π]
  have hrel_0 : (g.D.norm 0).surface.j (g.c.cyl 0 j d y₀)
      (g.deriv 0 (g.c.cyl 0 j d) y₀ (planeDir l.1)) =
      cst l.1 • g.deriv 0 (g.c.cyl 0 j d) y₀ (planeDir (1 - l.1)) := by
    have hd0 : g.deriv 0 (g.c.cyl 0 j d) y₀ (planeDir 0) =
        (2 * Real.pi) • (Complex.I * g.deriv 0 (g.c.cyl 0 j d) y₀ (planeDir 1)) := hN0.2.2.2.1
    rcases (by omega : l.1 = 0 ∨ l.1 = 1) with h | h <;> rw [h]
    · show Complex.I * g.deriv 0 (g.c.cyl 0 j d) y₀ (planeDir 0) =
        (-(2 * Real.pi)) • g.deriv 0 (g.c.cyl 0 j d) y₀ (planeDir 1)
      rw [hd0]
      simp only [Complex.real_smul]
      push_cast
      ring_nf
      rw [Complex.I_sq]
      ring
    · show Complex.I * g.deriv 0 (g.c.cyl 0 j d) y₀ (planeDir 1) =
        (2 * Real.pi)⁻¹ • g.deriv 0 (g.c.cyl 0 j d) y₀ (planeDir 0)
      rw [hd0, inv_smul_smul₀ h2π]
  have hmid_p : (g.D.norm p).ν (g.c.cyl p j d y₀) ∈ g.c.middle p 1 := by
    refine (endPt_mem_middle_iff hg hp j d hwide_p one_le_two).mpr ?_
    have h := (box_mem_ann_exp_neg (a := p.1 j) (b := d) (y := y₀) (r := 0)).mpr ⟨hy_pos, Or.inl ha⟩
    rwa [neg_zero, Real.exp_zero] at h
  have hmid_0 : (g.D.norm 0).ν (g.c.cyl 0 j d y₀) ∈ g.c.middle 0 1 := by
    refine (endPt_mem_middle_iff hg h0 j d hwide_0 one_le_two).mpr ?_
    have h := (box_mem_ann_exp_neg (a := (0 : g.D.P).1 j) (b := d) (y := y₀) (r := 0)).mpr
      ⟨hy_pos, Or.inl rfl⟩
    rwa [neg_zero, Real.exp_zero] at h
  have hu_eq := u_eq_central_on_end hg hp ha d hy_pos
  have htmap_eq := tuple_map_eq_central_on_end hg hp ha hins d t hy_pos
  obtain ⟨_, _, hform_p⟩ := hres_p
  obtain ⟨_, _, hform_0⟩ := hres_0
  have hfp := hform_p (g.c.cyl p j d y₀) hNp.2.1 (g.deriv p (g.c.cyl p j d) y₀ (planeDir l.1))
  have hf0 := hform_0 (g.c.cyl 0 j d y₀) hN0.2.1 (g.deriv 0 (g.c.cyl 0 j d) y₀ (planeDir l.1))
  rw [ImplicitAtlas.Impl.Full.AN.LocalEquations.gwResidual_apply, hrel_p,
    ContinuousLinearMap.map_smul, pullback_zero hg hp hmid_p] at hfp
  rw [ImplicitAtlas.Impl.Full.AN.LocalEquations.gwResidual_apply, hrel_0,
    ContinuousLinearMap.map_smul, pullback_zero hg h0 hmid_0] at hf0
  have hform_eq : w.form p ((w.f p).F (t • w.pre p x)) (g.c.cyl p j d y₀)
      (g.deriv p (g.c.cyl p j d) y₀ (planeDir l.1)) =
      w.form 0 ((w.f 0).F (t • x.val)) (g.c.cyl 0 j d y₀)
        (g.deriv 0 (g.c.cyl 0 j d) y₀ (planeDir l.1)) := by
    have hu_eq' : g.u p ((g.D.norm p).ν (g.c.cyl p j d y₀)) =
        g.u 0 ((g.D.norm 0).ν (g.c.cyl 0 j d y₀)) := hu_eq
    have htmap_eq' : (w.tuple p (t • w.pre p x)).map ((g.D.norm p).ν (g.c.cyl p j d y₀)) =
        (w.tuple 0 (t • x.val)).map ((g.D.norm 0).ν (g.c.cyl 0 j d y₀)) := htmap_eq
    rw [hfp, hf0, hdu_eq (planeDir l.1), hdu_eq (planeDir (1 - l.1)), hu_eq', htmap_eq']
  unfold G.neckForm G.anchored
  rw [hu_eq, hform_eq]

/-! ### 5. Main theorem: `RetainedNodeZero` -/

/-- When node `j` is retained (`p.1 j = 0`), the linearized residual of a preglued kernel
vector vanishes on both open cylinder ends, so its `CylSq` contribution is `0`. -/
theorem proved : RetainedNodeZero := by
  intro I g w σ hg hw _ x j
  letI : FiniteDimensional ℝ I.V := I.J.ac.finite
  have h0 : (0 : g.D.P) ∈ g.D.Ω := mem_of_mem_nhds (omega_nhds hg)
  have hgood0 := hw.2.2.2.2.2.self_of_nhds
  have hSp_0 := hgood0.1
  have hEq_0 := hgood0.2.1
  have hline_0 := (line_domains hw).self_of_nhds x.val
  filter_upwards [omega_nhds hg, hw.2.2.2.2.2, line_domains hw] with p hp hgood_p hline_p ha b hb
  have hSp_p := hgood_p.1
  have hEq_p := hgood_p.2.1
  have hins := hgood_p.2.2.1 x
  have hzero_end : ∀ d : Bool,
      EqOn (g.neckForm p (kernelDefect w p x) j d) 0 PieceKind.bubbleEnd.region.strip := by
    intro d y hy
    funext l
    let m : ℤ := Int.floor (y 0)
    let y₀ : PlaneCoord := y + (-m : ℤ) • planeDir 0
    have hy₀0 : y₀ 0 = y 0 - (m : ℝ) := by
      simp [y₀, planeDir, EuclideanSpace.single_apply, sub_eq_add_neg]
    have hy₀1 : y₀ 1 = y 1 := by
      simp [y₀, planeDir, EuclideanSpace.single_apply]
    have hy0_lo : 0 ≤ y₀ 0 := by
      rw [hy₀0]; linarith [Int.floor_le (y 0)]
    have hy0_hi : y₀ 0 < 1 := by
      rw [hy₀0]; linarith [Int.lt_floor_add_one (y 0)]
    have hy₀_strip : y₀ ∈ PieceKind.bubbleEnd.region.strip := by
      simpa [PieceKind.region, CylinderRegion.strip, hy₀1] using hy
    have hy₀_wide : y₀ ∈ wide (p.1 j) :=
      ⟨by linarith [show 0 < y₀ 1 by simpa [PieceKind.region, CylinderRegion.strip] using hy₀_strip],
        Or.inl ha⟩
    have hy_eq : y = y₀ + (m : ℝ) • planeDir 0 := by
      ext k; fin_cases k <;> simp [y₀, planeDir, EuclideanSpace.single_apply]
    rw [hy_eq, neckForm_add_int_dir0 hg hp ha d _ hy₀_wide m l]
    have hreg_p := ((((hg.2.2.1.2 p hp).2.2 j).2.2.2 d).2 y₀ hy₀_wide).2.1
    have hreg_0 := ((((hg.2.2.1.2 0 h0).2.2 j).2.2.2 d).2 y₀
      ⟨by linarith [show 0 < y₀ 1 by simpa [PieceKind.region, CylinderRegion.strip] using hy₀_strip],
        Or.inl rfl⟩).2.1
    let Lp : I.V →L[ℝ] ℝ := (ContinuousLinearMap.proj l.2).comp
      ((g.nodeFrame j).toLinearMap.comp
        (g.tube.pt (g.u p (g.c.endPt p j d y₀)) (g.node j)).toLinearMap).toContinuousLinearMap
    let L0 : I.V →L[ℝ] ℝ := (ContinuousLinearMap.proj l.2).comp
      ((g.nodeFrame j).toLinearMap.comp
        (g.tube.pt (g.u 0 (g.c.endPt 0 j d y₀)) (g.node j)).toLinearMap).toContinuousLinearMap
    have hd_p : HasDerivAt
        (fun t : ℝ => g.neckForm p (w.form p ((w.f p).F (t • w.pre p x))) j d y₀ l)
        (g.neckForm p (kernelDefect w p x) j d y₀ l) 0 :=
      Lp.hasFDerivAt.comp_hasDerivAt 0
        (hEq_p.2.2.2 (w.pre p x) (g.c.cyl p j d y₀) hreg_p
          (g.deriv p (g.c.cyl p j d) y₀ (planeDir l.1)))
    have hd_0 : HasDerivAt
        (fun t : ℝ => g.neckForm 0 (w.form 0 ((w.f 0).F (t • x.val))) j d y₀ l)
        (g.neckForm 0 (w.form 0 ((w.f 0).D x.val)) j d y₀ l) 0 :=
      L0.hasFDerivAt.comp_hasDerivAt 0
        (hEq_0.2.2.2 x.val (g.c.cyl 0 j d y₀) hreg_0
          (g.deriv 0 (g.c.cyl 0 j d) y₀ (planeDir l.1)))
    have hev : (fun t : ℝ => g.neckForm p (w.form p ((w.f p).F (t • w.pre p x))) j d y₀ l) =ᶠ[𝓝 0]
        (fun t : ℝ => g.neckForm 0 (w.form 0 ((w.f 0).F (t • x.val))) j d y₀ l) := by
      filter_upwards [hline_p (w.pre p x), hline_0] with t htp ht0
      exact neckForm_eq_central_at_t hg hp hSp_p hSp_0 ha hins d hy₀_strip hy0_lo hy0_hi
        htp.1 htp.2 ht0.1 ht0.2 l
    have heq := (hd_p.congr_of_eventuallyEq hev.symm).unique hd_0
    have hkx : (w.f 0).D x.val = 0 := x.property
    rw [heq, hkx, map_zero]
    simp [G.neckForm, G.anchored]
  unfold CylSq at hb
  rw [if_pos ha] at hb
  rcases hb with ⟨x', y', hx', hy', rfl⟩
  have hx0 : x' = 0 :=
    hasPieceNormSq_bubbleEnd_unique_of_eqOn (hzero_end true) hx'.2.2.2
      (hasPieceNormSq_zero PieceKind.bubbleEnd.region (g.D.k - 1) g.D.δ)
  have hy0 : y' = 0 :=
    hasPieceNormSq_bubbleEnd_unique_of_eqOn (hzero_end false) hy'.2.2.2
      (hasPieceNormSq_zero PieceKind.bubbleEnd.region (g.D.k - 1) g.D.δ)
  rw [hx0, hy0, add_zero]

end ImplicitAtlas.Impl.Full.GW.AtlasRegularity.GeometricFamily.Residual.Lin.Neck.Zero.Basic
