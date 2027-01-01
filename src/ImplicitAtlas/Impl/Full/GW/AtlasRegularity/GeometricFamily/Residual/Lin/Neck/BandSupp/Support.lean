import Mathlib
import ImplicitAtlas.Specs.Full.GW.AtlasFamilyLinearNeckV2
import ImplicitAtlas.Impl.Full.GW.AtlasRegularity.GeometricFamily.Residual.Lin.Core.Center
import ImplicitAtlas.Impl.Full.GW.AtlasRegularity.GeometricFamily.Residual.Zero.Neck
import ImplicitAtlas.Impl.Full.GW.AtlasRegularity.GeometricFamily.Residual.Small.WeakJetUnique
import ImplicitAtlas.Impl.Full.GW.AtlasRegularity.GeometricFamily.Residual.Diff.Pointwise.SobolevC2
import ImplicitAtlas.Impl.Full.GW.AtlasRegularity.GeometricFamily.Residual.Diff.Pointwise.TangentLift
import ImplicitAtlas.Impl.Full.GW.AtlasRegularity.GeometricFamily.Fibres.Insert.Geometry

/-!
# Support and Regularity Helpers for `FiniteNeckBandSupport`

Provides:
1. Locality of weak covariant jets with zero connection on open subsets.
2. Almost-everywhere membership of `(PieceKind.bubbleNeck S).region.strip` in its period.
3. Integer-shift periodicity of `g.c.cyl` and `g.neckForm` for arbitrary `p ∈ g.D.Ω`.
4. Local `MDifferentiableAt` of `(w.tuple p ξ).map ∘ ν` on smoothed necks and retained ends.
-/

noncomputable section

set_option autoImplicit false
set_option maxHeartbeats 2000000
set_option maxRecDepth 4000

open scoped Manifold ContDiff Topology
open Set Filter MeasureTheory
open ImplicitAtlas.Full ImplicitAtlas.Full.GW ImplicitAtlas.Full.GW.AtlasFamily
open ImplicitAtlas.Full.GW.AtlasFamilyResidual ImplicitAtlas.Full.GW.AtlasFamilyLinearNeckV2
open ImplicitAtlas.Full.AN ImplicitAtlas.Full.EL
open ImplicitAtlas.Impl.Full.GW.AtlasRegularity.GeometricFamily.Residual.Lin.Core
open ImplicitAtlas.Impl.Full.GW.AtlasRegularity.GeometricFamily.Residual.Zero.Neck
open ImplicitAtlas.Impl.Full.GW.AtlasRegularity.GeometricFamily.Residual.Small
open ImplicitAtlas.Impl.Full.GW.AtlasRegularity.GeometricFamily.Residual.Diff.Pointwise
open ImplicitAtlas.Impl.Full.GW.AtlasRegularity.GeometricFamily.Fibres.Insert

namespace ImplicitAtlas.Impl.Full.GW.AtlasRegularity.GeometricFamily.Residual.Lin.Neck.BandSupp

local instance modTop (I : Context) : TopologicalSpace I.Mod := I.τ I.B
local instance zTop (I : Context) : TopologicalSpace I.Z :=
  paramTopology (FinFam I.data (I.B \ I.A))

/-! ### 1. Locality of weak covariant jets with zero connection -/

lemma chartWeakDeriv_mono {U V : Set PlaneCoord} (hV : IsOpen V) (hUV : U ⊆ V)
    {v : PlaneCoord} {f g : PlaneCoord → ℝ} (h : chartWeakDeriv V v f g) :
    chartWeakDeriv U v f g := by
  refine ⟨h.1.mono_set hUV, h.2.1.mono_set hUV, fun φ hφ => ?_⟩
  have hφV : IsChartTestFunction V φ := ⟨hφ.1, hφ.2.1, hφ.2.2.trans hUV⟩
  have hzero_on : ∀ x ∈ V \ U, φ =ᶠ[𝓝 x] (fun _ => (0 : ℝ)) := fun x hx => by
    filter_upwards [(isClosed_tsupport φ).isOpen_compl.mem_nhds
      (fun hmem => hx.2 (hφ.2.2 hmem))] with y hy
    by_contra hne; exact hy (subset_tsupport φ hne)
  have hL : (∫ x in U, f x * (fderiv ℝ φ x) v) = ∫ x in V, f x * (fderiv ℝ φ x) v :=
    (setIntegral_eq_of_subset_of_ae_diff_eq_zero hV.measurableSet.nullMeasurableSet hUV
      (Eventually.of_forall fun x hx => by
        simp [(hzero_on x hx).fderiv_eq, fderiv_const_apply (0 : ℝ)])).symm
  have hR : (∫ x in U, g x * φ x) = ∫ x in V, g x * φ x :=
    (setIntegral_eq_of_subset_of_ae_diff_eq_zero hV.measurableSet.nullMeasurableSet hUV
      (Eventually.of_forall fun x hx => by simp [(hzero_on x hx).eq_of_nhds])).symm
  rw [hL, hR, h.2.2 φ hφV]

lemma chartWeakCovWord_zero_mono {ι : Type} [Fintype ι] {U V : Set PlaneCoord}
    (hV : IsOpen V) (hUV : U ⊆ V) :
    ∀ (w : List (Fin 2)) {f g : PlaneCoord → ι → ℝ},
      chartWeakCovWord V 0 w f g → chartWeakCovWord U 0 w f g
  | [], _, _, h => ae_restrict_of_ae_restrict_of_subset hUV h
  | _ :: w, _, _, ⟨h, hw, ⟨k, hk, hgk⟩⟩ =>
    ⟨h, chartWeakCovWord_zero_mono hV hUV w hw,
      ⟨k, fun i => chartWeakDeriv_mono hV hUV (hk i),
        ae_restrict_of_ae_restrict_of_subset hUV hgk⟩⟩

lemma chartWeakCovWord_zero_of_zero {ι : Type} [Fintype ι] (U : Set PlaneCoord) :
    ∀ w : List (Fin 2), chartWeakCovWord U 0 w (0 : PlaneCoord → ι → ℝ) 0
  | [] => EventuallyEq.rfl
  | _ :: w =>
    ⟨0, chartWeakCovWord_zero_of_zero U w,
      ⟨0, fun _ => ⟨integrableOn_zero.locallyIntegrableOn, integrableOn_zero.locallyIntegrableOn,
        fun _ _ => by simp⟩,
        Eventually.of_forall fun _ => by simp⟩⟩

lemma hasCovJet_zero_of_eqOn {ι : Type} [Fintype ι] {U V : Set PlaneCoord}
    (hU : IsOpen U) (hV : IsOpen V) (hUV : U ⊆ V) {k : ℕ}
    {f : PlaneCoord → ι → ℝ} {G : List (Fin 2) → PlaneCoord → ι → ℝ}
    (hf : EqOn f 0 U) (hG : HasCovJet V 0 k f G) :
    ∀ w : List (Fin 2), w.length ≤ k → G w =ᵐ[volume.restrict U] 0 := fun w hw =>
  Small.chartWeakCovWord_zero_ae_unique hU w
    ((ae_restrict_iff' hU.measurableSet).mpr (Eventually.of_forall hf))
    (chartWeakCovWord_zero_mono hV hUV w (hG w hw)) (chartWeakCovWord_zero_of_zero U w)

/-! ### 2. `bubbleNeck` period a.e. membership in strip -/

lemma bubbleNeck_period_measurableSet (S : ℝ) :
    MeasurableSet (PieceKind.bubbleNeck S).region.period := by
  have h0 : Measurable (fun x : PlaneCoord => x 0) := (EuclideanSpace.proj (0 : Fin 2) : PlaneCoord →L[ℝ] ℝ).measurable
  have h1 : Measurable (fun x : PlaneCoord => x 1) := (EuclideanSpace.proj (1 : Fin 2) : PlaneCoord →L[ℝ] ℝ).measurable
  exact (measurableSet_le measurable_const h0).inter
    ((measurableSet_lt h0 measurable_const).inter
      ((measurableSet_le measurable_const h1).inter (measurableSet_le h1 measurable_const)))

lemma bubbleNeck_period_ae_mem_strip (S : ℝ) :
    ∀ᵐ x ∂(volume.restrict (PieceKind.bubbleNeck S).region.period),
      x ∈ (PieceKind.bubbleNeck S).region.strip := by
  rw [ae_restrict_iff' (bubbleNeck_period_measurableSet S)]
  have hne0 : ∀ᵐ x : PlaneCoord ∂volume, x 1 ≠ 0 := by rw [ae_iff]; simpa using Small.volume_coord1_eq_zero 0
  have hne6 : ∀ᵐ x : PlaneCoord ∂volume, x 1 ≠ 6 * S := by rw [ae_iff]; simpa using Small.volume_coord1_eq_zero (6 * S)
  filter_upwards [hne0, hne6] with x hx0 hx6 hmem
  exact ⟨lt_of_le_of_ne hmem.2.2.1 (Ne.symm hx0), lt_of_le_of_ne hmem.2.2.2 hx6⟩

/-! ### 3. Integer-shift periodicity of `g.c.cyl` and `g.neckForm` -/

lemma disc_add_int_dir0 (y : PlaneCoord) (m : ℤ) :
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

lemma cyl_add_int_dir0 {I : Context} {g : G I} (hg : g.Good)
    {p : g.D.P} (hp : p ∈ g.D.Ω) (j : Fin g.D.N) (d : Bool)
    {y : PlaneCoord} (hy : y ∈ wide (p.1 j)) (m : ℤ) :
    g.c.cyl p j d (y + (m : ℝ) • planeDir 0) = g.c.cyl p j d y := by
  have h1_eq : (y + (m : ℝ) • planeDir 0) 1 = y 1 := by
    simp [planeDir, EuclideanSpace.single_apply]
  have hy_m : y + (m : ℝ) • planeDir 0 ∈ wide (p.1 j) :=
    ⟨by rw [h1_eq]; exact hy.1, by rw [h1_eq]; exact hy.2⟩
  have hN := ((hg.2.2.1.2 p hp).2.2 j).2.2.2 d
  have h1 := (hN.2 y hy).1
  have h2 := (hN.2 (y + (m : ℝ) • planeDir 0) hy_m).1
  have hreg := (hN.2 y hy).2.1
  have hbox : box (p.1 j) d (y + (m : ℝ) • planeDir 0) = box (p.1 j) d y := by
    simp only [box, disc_add_int_dir0]
  have hend : g.c.endPt p j d (y + (m : ℝ) • planeDir 0) = g.c.endPt p j d y := by
    rw [h2, h1, hbox]
  have hreg2 : ((g.D.norm p).ν (g.c.cyl p j d (y + (m : ℝ) • planeDir 0))).val ∈ g.D.reg := by
    change (g.c.endPt p j d (y + (m : ℝ) • planeDir 0)).val ∈ g.D.reg
    rw [hend]; exact hreg
  exact (g.D.norm p).unique_lift _ _ hreg2 hend

lemma neckForm_add_int_dir0 {I : Context} {g : G I} (hg : g.Good)
    {p : g.D.P} (hp : p ∈ g.D.Ω) (j : Fin g.D.N) (d : Bool)
    (h : g.Form p) {y : PlaneCoord} (hy : y ∈ wide (p.1 j)) (m : ℤ)
    (l : Fin 2 × G.UnitFrame (I := I)) :
    g.neckForm p h j d (y + (m : ℝ) • planeDir 0) l = g.neckForm p h j d y l := by
  have hcyl_eq := cyl_add_int_dir0 hg hp j d hy m
  have hend_eq : g.c.endPt p j d (y + (m : ℝ) • planeDir 0) = g.c.endPt p j d y := by
    simp only [Cover.endPt, hcyl_eq]
  have h1_eq : (y + (m : ℝ) • planeDir 0) 1 = y 1 := by
    simp [planeDir, EuclideanSpace.single_apply]
  have hy_m : y + (m : ℝ) • planeDir 0 ∈ wide (p.1 j) :=
    ⟨by rw [h1_eq]; exact hy.1, by rw [h1_eq]; exact hy.2⟩
  have hderiv_eq : g.deriv p (g.c.cyl p j d) (y + (m : ℝ) • planeDir 0) (planeDir l.1) =
      g.deriv p (g.c.cyl p j d) y (planeDir l.1) := by
    have hloc : (fun z => g.c.cyl p j d (z + (m : ℝ) • planeDir 0)) =ᶠ[𝓝 y] g.c.cyl p j d := by
      filter_upwards [(wide_open (p.1 j)).mem_nhds hy] with z hz
      exact cyl_add_int_dir0 hg hp j d hz m
    have hsm := (((hg.2.2.1.2 p hp).2.2 j).2.2.2 d).1
    have hmd_cyl : MDifferentiableAt 𝓘(ℝ, PlaneCoord) 𝓘(ℝ, ℂ) (g.c.cyl p j d)
        (y + (m : ℝ) • planeDir 0) :=
      (hsm.contMDiffAt ((wide_open (p.1 j)).mem_nhds hy_m)).mdifferentiableAt (by simp)
    have hmd_add : MDifferentiableAt 𝓘(ℝ, PlaneCoord) 𝓘(ℝ, PlaneCoord)
        (fun z => z + (m : ℝ) • planeDir 0) y :=
      (differentiableAt_id.add (differentiableAt_const _)).mdifferentiableAt
    have hcomp := mfderiv_comp y hmd_cyl hmd_add
    have hadd_deriv : mfderiv 𝓘(ℝ, PlaneCoord) 𝓘(ℝ, PlaneCoord)
        (fun z => z + (m : ℝ) • planeDir 0) y = ContinuousLinearMap.id ℝ PlaneCoord := by
      rw [mfderiv_eq_fderiv]; exact ((hasFDerivAt_id y).add_const _).fderiv
    have heq := DFunLike.congr_fun
      (hloc.mfderiv_eq (I := 𝓘(ℝ, PlaneCoord)) (I' := 𝓘(ℝ, ℂ))) (planeDir l.1)
    rw [show mfderiv 𝓘(ℝ, PlaneCoord) 𝓘(ℝ, ℂ)
        (fun z => g.c.cyl p j d (z + (m : ℝ) • planeDir 0)) y =
        (mfderiv 𝓘(ℝ, PlaneCoord) 𝓘(ℝ, ℂ) (g.c.cyl p j d) (y + (m : ℝ) • planeDir 0)).comp
          (mfderiv 𝓘(ℝ, PlaneCoord) 𝓘(ℝ, PlaneCoord)
            (fun z => z + (m : ℝ) • planeDir 0) y) from hcomp] at heq
    simpa [ContinuousLinearMap.comp_apply, hadd_deriv] using heq
  unfold G.neckForm G.anchored
  rw [hend_eq, hcyl_eq, hderiv_eq]

/-! ### 4. Local differentiability of `(w.tuple p ξ).map ∘ ν` on cylinder pieces -/

lemma tuple_map_mdifferentiableAt_piece {I : Context} {g : G I} {w : W g}
    (hg : g.Good) {p : g.D.P} (hp : p ∈ g.D.Ω)
    {j : Fin g.D.N} {ξ : (w.f p).X} (hξ_dom : ξ ∈ w.dom p)
    (d : Bool) {r : CylinderRegion}
    (hstrip_valid : ∀ y ∈ r.strip, valid (p.1 j) (y 1))
    (hstrip_wide : ∀ y ∈ r.strip, y ∈ wide (p.1 j))
    {y₀ : PlaneCoord} (hy₀ : y₀ ∈ r.strip)
    (hF_diff : DifferentiableAt ℝ (g.neckField p (w.fld p ξ) j d) y₀) :
    letI := I.J.ac.manifold
    MDifferentiableAt 𝓘(ℝ, ℂ) 𝓘(ℝ, I.V)
      (fun l => (w.tuple p ξ).map ((g.D.norm p).ν l)) (g.c.cyl p j d y₀) := by
  letI := I.J.ac.manifold
  have hy_wide : y₀ ∈ wide (p.1 j) := hstrip_wide y₀ hy₀
  have hy_val : valid (p.1 j) (y₀ 1) := hstrip_valid y₀ hy₀
  have hNA_j := (hg.2.2.1.2 p hp).2.2 j
  have hcyl_smooth := (hNA_j.2.2.2 d).1
  obtain ⟨ψ, hψ_md, hψ_eq, hφψ⟩ :=
    exists_local_inverse_chart (wide_open (p.1 j)) hy_wide hcyl_smooth
      ((hNA_j.2.2.2 d).2 y₀ hy_wide).2.2.1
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
  have hstrip_open : IsOpen r.strip := CylinderRegion.isOpen_strip _
  have hlift_cd : ContMDiffOn 𝓘(ℝ, PlaneCoord × I.R) 𝓘(ℝ, I.V).tangent ∞ lift_n
      (r.strip ×ˢ univ) := by
    have h1 : ContMDiffOn 𝓘(ℝ, PlaneCoord × I.R) (𝓘(ℝ, I.V).tangent.prod 𝓘(ℝ, I.V)) ∞
        (fun t : PlaneCoord × I.R =>
          ((⟨g.node j, (g.nodeFrame j).symm t.2⟩ : I.TX), g.u p (g.c.endPt p j d t.1)))
        (r.strip ×ˢ univ) := by
      have hcomp1 : ContMDiff 𝓘(ℝ, PlaneCoord × I.R) 𝓘(ℝ, I.V).tangent ∞
          (fun t : PlaneCoord × I.R => (⟨g.node j, (g.nodeFrame j).symm t.2⟩ : I.TX)) :=
        (contMDiff_tangent_const_base_clm (g.node j)
          (g.nodeFrame j).symm.toContinuousLinearMap).comp
          (ContinuousLinearMap.snd ℝ PlaneCoord I.R).contDiff.contMDiff
      exact hcomp1.contMDiffOn.prod_mk ((hu_cyl_cd.mono hstrip_wide).comp
        (ContinuousLinearMap.fst ℝ PlaneCoord I.R).contDiff.contMDiff.contMDiffOn fun t ht => ht.1)
    exact hg.2.2.2.1.2.2.2.2.1.comp h1 fun t ht => hpt_node_tgt t.1 (hstrip_valid t.1 ht.1)
  let UΨ : Set (PlaneCoord × I.R) := (r.strip ×ˢ univ) ∩ (lift_n ⁻¹' g.tube.source)
  have hUΨ_open : IsOpen UΨ :=
    hlift_cd.continuousOn.isOpen_inter_preimage (hstrip_open.prod isOpen_univ) hg.2.2.2.1.1
  have hmemΨ : (y₀, F_vec y₀) ∈ UΨ := by
    refine ⟨⟨hy₀, mem_univ _⟩, ?_⟩
    change (⟨g.u p (g.c.endPt p j d y₀),
      g.tube.pt (g.node j) (g.u p (g.c.endPt p j d y₀))
        ((g.nodeFrame j).symm (F_vec y₀))⟩ : I.TX) ∈ g.tube.source
    simp only [F_vec, G.neckField]; rw [hpt_cancel y₀ hy_val]; exact hξ_dom.2.2.1 _
  have hΨ_md : MDifferentiableAt 𝓘(ℝ, PlaneCoord × I.R) 𝓘(ℝ, I.V) Ψ (y₀, F_vec y₀) :=
    ((hg.2.2.2.1.2.2.1.comp (hlift_cd.mono inter_subset_left) fun t ht => ht.2).contMDiffAt
      (hUΨ_open.mem_nhds hmemΨ)).mdifferentiableAt (by simp)
  have hmatch : ∀ᶠ y in 𝓝 y₀,
      (w.tuple p ξ).map ((g.D.norm p).ν (g.c.cyl p j d y)) = Ψ (y, F_vec y) := by
    filter_upwards [hstrip_open.mem_nhds hy₀] with y hy
    simp only [Ψ, lift_n, F_vec, W.tuple, G.neckField]; rw [hpt_cancel y (hstrip_valid y hy)]
  have hloc : (fun z => (w.tuple p ξ).map ((g.D.norm p).ν z)) =ᶠ[𝓝 (g.c.cyl p j d y₀)]
      (fun z => Ψ (ψ z, F_vec (ψ z))) := by
    have h1 := hψ_md.continuousAt.eventually (by rwa [hψ_eq] : ∀ᶠ y in 𝓝 (ψ (g.c.cyl p j d y₀)), _)
    filter_upwards [h1, hφψ] with z hz1 hz2; rwa [hz2] at hz1
  have h_inner : MDifferentiableAt 𝓘(ℝ, ℂ) 𝓘(ℝ, PlaneCoord × I.R)
      (fun z => (ψ z, F_vec (ψ z))) (g.c.cyl p j d y₀) := by
    rw [mdifferentiableAt_iff]
    have hψ_w : DifferentiableAt ℝ (ψ ∘ (extChartAt 𝓘(ℝ, ℂ) (g.c.cyl p j d y₀)).symm)
        (extChartAt 𝓘(ℝ, ℂ) (g.c.cyl p j d y₀) (g.c.cyl p j d y₀)) := by
      simpa [writtenInExtChartAt, extChartAt_model_space_eq_id, range_id,
        differentiableWithinAt_univ] using hψ_md.differentiableWithinAt_writtenInExtChartAt
    have hF_w : DifferentiableAt ℝ (F_vec ∘ ψ ∘ (extChartAt 𝓘(ℝ, ℂ) (g.c.cyl p j d y₀)).symm)
        (extChartAt 𝓘(ℝ, ℂ) (g.c.cyl p j d y₀) (g.c.cyl p j d y₀)) := by
      have hFy' : DifferentiableAt ℝ F_vec
          ((ψ ∘ (extChartAt 𝓘(ℝ, ℂ) (g.c.cyl p j d y₀)).symm)
            (extChartAt 𝓘(ℝ, ℂ) (g.c.cyl p j d y₀) (g.c.cyl p j d y₀))) := by
        simp only [Function.comp_apply, PartialEquiv.left_inv _ (mem_extChartAt_source _), hψ_eq]
        exact hF_diff
      exact hFy'.comp _ hψ_w
    refine ⟨hψ_md.continuousAt.prod (by
        have hFc : ContinuousAt F_vec (ψ (g.c.cyl p j d y₀)) := by rw [hψ_eq]; exact hF_diff.continuousAt
        exact ContinuousAt.comp (g := F_vec) (f := ψ) hFc hψ_md.continuousAt), ?_⟩
    simpa [writtenInExtChartAt, extChartAt_model_space_eq_id, range_id] using
      (hψ_w.prod hF_w).differentiableWithinAt
  have h_rhs : MDifferentiableAt 𝓘(ℝ, ℂ) 𝓘(ℝ, I.V)
      (fun z => Ψ (ψ z, F_vec (ψ z))) (g.c.cyl p j d y₀) :=
    (by rwa [hψ_eq] : MDifferentiableAt 𝓘(ℝ, PlaneCoord × I.R) 𝓘(ℝ, I.V) Ψ _).comp _ h_inner
  exact h_rhs.congr_of_eventuallyEq hloc

lemma tuple_map_mdifferentiableAt_neck {I : Context} {g : G I} {w : W g}
    (hg : g.Good) {p : g.D.P} (hp : p ∈ g.D.Ω) (hSp : w.SpacesAt p)
    {j : Fin g.D.N} (ha : p.1 j ≠ 0) {ξ : (w.f p).X} (hξ_dom : ξ ∈ w.dom p)
    {y₀ : PlaneCoord} (hy₀ : y₀ ∈ (PieceKind.bubbleNeck (length (p.1 j))).region.strip)
    (hy0_lo : 0 ≤ y₀ 0) (hy0_hi : y₀ 0 < 1) :
    letI := I.J.ac.manifold
    MDifferentiableAt 𝓘(ℝ, ℂ) 𝓘(ℝ, I.V)
      (fun l => (w.tuple p ξ).map ((g.D.norm p).ν l)) (g.c.cyl p j true y₀) := by
  have hk6 : 6 ≤ g.D.k := hg.1.2.2.2.2.2.2.2.2.1
  have hδ_pos : 0 < g.D.δ := hg.1.2.2.2.2.2.2.2.2.2.1
  have hsub_val : ∀ y ∈ (PieceKind.bubbleNeck (length (p.1 j))).region.strip,
      valid (p.1 j) (y 1) := fun y hy => by
    have h : 0 < y 1 ∧ y 1 < 6 * length (p.1 j) := by
      simpa [PieceKind.region, CylinderRegion.strip] using hy
    exact ⟨le_of_lt h.1, Or.inr (le_of_lt h.2)⟩
  have hsub_wide : ∀ y ∈ (PieceKind.bubbleNeck (length (p.1 j))).region.strip,
      y ∈ wide (p.1 j) := fun y hy => by
    have h : 0 < y 1 ∧ y 1 < 6 * length (p.1 j) := by
      simpa [PieceKind.region, CylinderRegion.strip] using hy
    exact ⟨by linarith, Or.inr (by linarith)⟩
  have hF_diff : DifferentiableAt ℝ (g.neckField p (w.fld p ξ) j true) y₀ := by
    rcases (hSp.2.2.1 ξ).2 with ⟨_, _, _, hCyl, _⟩
    have hj_cyl := hCyl j
    unfold CylSq at hj_cyl; simp only [ha, ↓reduceIte] at hj_cyl
    rcases hj_cyl with ⟨_, ht_p⟩
    exact (pieceNormSq_contDiffAt (by omega) (le_of_lt hδ_pos)
      (ht_p.1.mono hsub_val) ht_p.2.1 ht_p.2.2.2 hy₀ hy0_lo hy0_hi).differentiableAt (by norm_num)
  exact tuple_map_mdifferentiableAt_piece hg hp hξ_dom true hsub_val hsub_wide hy₀ hF_diff

lemma tuple_map_mdifferentiableAt_end {I : Context} {g : G I} {w : W g}
    (hg : g.Good) (hSp_0 : w.SpacesAt 0) {j : Fin g.D.N}
    {ξ : (w.f 0).X} (hξ_dom : ξ ∈ w.dom 0) (d : Bool)
    {y₀ : PlaneCoord} (hy₀ : y₀ ∈ PieceKind.bubbleEnd.region.strip)
    (hy0_lo : 0 ≤ y₀ 0) (hy0_hi : y₀ 0 < 1) :
    letI := I.J.ac.manifold
    MDifferentiableAt 𝓘(ℝ, ℂ) 𝓘(ℝ, I.V)
      (fun l => (w.tuple 0 ξ).map ((g.D.norm 0).ν l)) (g.c.cyl 0 j d y₀) := by
  have h0 : (0 : g.D.P) ∈ g.D.Ω := mem_of_mem_nhds (omega_nhds hg)
  have hk6 : 6 ≤ g.D.k := hg.1.2.2.2.2.2.2.2.2.1
  have hδ_pos : 0 < g.D.δ := hg.1.2.2.2.2.2.2.2.2.2.1
  have hsub_val : ∀ y ∈ PieceKind.bubbleEnd.region.strip, valid ((0 : g.D.P).1 j) (y 1) :=
    fun y hy => ⟨le_of_lt (by simpa [PieceKind.region, CylinderRegion.strip] using hy), Or.inl rfl⟩
  have hsub_wide : ∀ y ∈ PieceKind.bubbleEnd.region.strip, y ∈ wide ((0 : g.D.P).1 j) :=
    fun y hy => ⟨by linarith [(hsub_val y hy).1], Or.inl rfl⟩
  have hF_diff : DifferentiableAt ℝ (g.neckField 0 (w.fld 0 ξ) j d) y₀ := by
    rcases (hSp_0.2.2.1 ξ).2 with ⟨_, _, _, hCyl, _⟩
    have hj_cyl := hCyl j
    unfold CylSq at hj_cyl; simp only [Prod.fst_zero, Pi.zero_apply, ↓reduceIte] at hj_cyl
    rcases hj_cyl with ⟨_, _, ht_p, hf_p, _⟩
    cases d
    · exact (pieceNormSq_contDiffAt (by omega) (le_of_lt hδ_pos)
        (hf_p.1.mono hsub_val) hf_p.2.1 hf_p.2.2.2 hy₀ hy0_lo hy0_hi).differentiableAt (by norm_num)
    · exact (pieceNormSq_contDiffAt (by omega) (le_of_lt hδ_pos)
        (ht_p.1.mono hsub_val) ht_p.2.1 ht_p.2.2.2 hy₀ hy0_lo hy0_hi).differentiableAt (by norm_num)
  exact tuple_map_mdifferentiableAt_piece hg h0 hξ_dom d hsub_val hsub_wide hy₀ hF_diff

end ImplicitAtlas.Impl.Full.GW.AtlasRegularity.GeometricFamily.Residual.Lin.Neck.BandSupp
