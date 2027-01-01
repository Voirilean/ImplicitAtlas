import Mathlib
import ImplicitAtlas.Specs.Full.GW.AtlasFamilyLinearNeckV2
import ImplicitAtlas.Impl.Full.GW.AtlasRegularity.GeometricFamily.Residual.Lin.Neck.BandSupp.Right

/-!
# Pardon (B.6.3) · Vanishing of Linearized Residual and Covariant Jets Outside Transition Bands

Proves `ImplicitAtlas.Full.GW.AtlasFamilyLinearNeckV2.FiniteNeckBandSupport`: on smoothed
necks (`p.1 j ≠ 0`, `S = length (p.1 j)`), the linearized residual `f` of a preglued kernel
vector and all its covariant jets up to order `g.D.k - 1` vanish almost everywhere outside
`transitionBands S = [S - 1, S + 1] ∪ [5S - 1, 5S + 1]`.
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

namespace ImplicitAtlas.Impl.Full.GW.AtlasRegularity.GeometricFamily.Residual.Lin.Neck.BandSupp.Basic

local instance modTop (I : Context) : TopologicalSpace I.Mod := I.τ I.B
local instance zTop (I : Context) : TopologicalSpace I.Z :=
  paramTopology (FinFam I.data (I.B \ I.A))

/-- On smoothed necks (`p.1 j ≠ 0`), the linearized residual of a preglued kernel vector and
all its covariant jets up to order `g.D.k - 1` vanish a.e. outside `transitionBands S`. -/
theorem proved : FiniteNeckBandSupport := by
  intro I g w _ hg hw _ x j
  letI : FiniteDimensional ℝ I.V := I.J.ac.finite
  have h0 : (0 : g.D.P) ∈ g.D.Ω := mem_of_mem_nhds (omega_nhds hg)
  have hgood0 := hw.2.2.2.2.2.self_of_nhds
  have hSp_0 := hgood0.1
  have hEq_0 := hgood0.2.1
  have hline_0 := (line_domains hw).self_of_nhds x.val
  have hxD : (w.f 0).D x.val = 0 := by
    rw [← hEq_0.2.2.1.fderiv]
    exact x.property
  filter_upwards [omega_nhds hg, hw.2.2.2.2.2, line_domains hw] with p hp hgood_p hline_p ha
  intro S f G hG
  have hSp_p := hgood_p.1
  have hEq_p := hgood_p.2.1
  have hins := hgood_p.2.2.1 x
  let U : Set PlaneCoord :=
    (PieceKind.bubbleNeck S).region.strip ∩ {y : PlaneCoord | y 1 ∉ transitionBands S}
  have hU_open : IsOpen U := by
    refine (CylinderRegion.isOpen_strip _).inter ?_
    exact (isClosed_Icc.union isClosed_Icc).isOpen_compl.preimage coord1_cont
  have hf_zero_U : EqOn f 0 U := by
    intro y ⟨hy_strip, hy_out⟩
    funext l
    let m : ℤ := Int.floor (y 0)
    let y₀ : PlaneCoord := y + (-m : ℤ) • planeDir 0
    have hy₀0 : y₀ 0 = y 0 - (m : ℝ) := by
      simp [y₀, planeDir, EuclideanSpace.single_apply, sub_eq_add_neg]
    have hy₀1 : y₀ 1 = y 1 := by simp [y₀, planeDir, EuclideanSpace.single_apply]
    have hy0_lo : 0 ≤ y₀ 0 := by rw [hy₀0]; linarith [Int.floor_le (y 0)]
    have hy0_hi : y₀ 0 < 1 := by rw [hy₀0]; linarith [Int.lt_floor_add_one (y 0)]
    have hy₀_strip : 0 < y₀ 1 ∧ y₀ 1 < 6 * S := by
      simpa [PieceKind.region, CylinderRegion.strip, hy₀1] using hy_strip
    have hy₀_wide : y₀ ∈ wide (p.1 j) := ⟨by linarith [hy₀_strip.1], Or.inr (by linarith [hy₀_strip.2])⟩
    have hy_eq : y = y₀ + (m : ℝ) • planeDir 0 := by
      ext k; fin_cases k <;> simp [y₀, planeDir, EuclideanSpace.single_apply]
    change g.neckForm p (kernelDefect w p x) j true y l = 0
    rw [hy_eq, neckForm_add_int_dir0 hg hp j true _ hy₀_wide m l]
    have hreg_p := ((((hg.2.2.1.2 p hp).2.2 j).2.2.2 true).2 y₀ hy₀_wide).2.1
    let Lp : I.V →L[ℝ] ℝ := (ContinuousLinearMap.proj l.2).comp
      ((g.nodeFrame j).toLinearMap.comp
        (g.tube.pt (g.u p (g.c.endPt p j true y₀)) (g.node j)).toLinearMap).toContinuousLinearMap
    have hd_p : HasDerivAt
        (fun t : ℝ => g.neckForm p (w.form p ((w.f p).F (t • w.pre p x))) j true y₀ l)
        (g.neckForm p (kernelDefect w p x) j true y₀ l) 0 :=
      Lp.hasFDerivAt.comp_hasDerivAt 0
        (hEq_p.2.2.2 (w.pre p x) (g.c.cyl p j true y₀) hreg_p
          (g.deriv p (g.c.cyl p j true) y₀ (planeDir l.1)))
    have hcases : y₀ 1 < S - 1 ∨ (S + 1 < y₀ 1 ∧ y₀ 1 < 5 * S - 1) ∨ 5 * S + 1 < y₀ 1 := by
      have hout : ¬((S - 1 ≤ y₀ 1 ∧ y₀ 1 ≤ S + 1) ∨ (5 * S - 1 ≤ y₀ 1 ∧ y₀ 1 ≤ 5 * S + 1)) := by
        simpa [transitionBands, hy₀1] using hy_out
      by_cases h1 : y₀ 1 < S - 1
      · exact Or.inl h1
      · by_cases h2 : y₀ 1 < 5 * S - 1
        · refine Or.inr (Or.inl ⟨?_, h2⟩)
          by_contra h
          exact (not_or.mp hout).1 ⟨by linarith, by linarith⟩
        · refine Or.inr (Or.inr ?_)
          by_contra h
          exact (not_or.mp hout).2 ⟨by linarith, by linarith⟩
    rcases hcases with hlt | ⟨hlo, hhi⟩ | hgt
    · have hreg_0 := ((((hg.2.2.1.2 0 h0).2.2 j).2.2.2 true).2 y₀
        ⟨by linarith [hy₀_strip.1], Or.inl rfl⟩).2.1
      let L0 : I.V →L[ℝ] ℝ := (ContinuousLinearMap.proj l.2).comp
        ((g.nodeFrame j).toLinearMap.comp
          (g.tube.pt (g.u 0 (g.c.endPt 0 j true y₀)) (g.node j)).toLinearMap).toContinuousLinearMap
      have hd_0 : HasDerivAt
          (fun t : ℝ => g.neckForm 0 (w.form 0 ((w.f 0).F (t • x.val))) j true y₀ l)
          (g.neckForm 0 (w.form 0 ((w.f 0).D x.val)) j true y₀ l) 0 :=
        L0.hasFDerivAt.comp_hasDerivAt 0
          (hEq_0.2.2.2 x.val (g.c.cyl 0 j true y₀) hreg_0
            (g.deriv 0 (g.c.cyl 0 j true) y₀ (planeDir l.1)))
      have hev : (fun t : ℝ => g.neckForm p (w.form p ((w.f p).F (t • w.pre p x))) j true y₀ l) =ᶠ[𝓝 0]
          (fun t : ℝ => g.neckForm 0 (w.form 0 ((w.f 0).F (t • x.val))) j true y₀ l) := by
        filter_upwards [hline_p (w.pre p x), hline_0] with t htp ht0
        exact neckForm_eq_central_left_at_t hg hp hSp_p hSp_0 ha hins hy₀_strip.1 hlt hy0_lo hy0_hi
          htp.1 htp.2 ht0.1 ht0.2 l
      have heq := (hd_p.congr_of_eventuallyEq hev.symm).unique hd_0
      rw [heq, hxD, map_zero]; simp [AtlasFamily.G.neckForm, AtlasFamily.G.anchored]
    · have hev : (fun t : ℝ => g.neckForm p (w.form p ((w.f p).F (t • w.pre p x))) j true y₀ l) =ᶠ[𝓝 0]
          (fun _ : ℝ => (0 : ℝ)) := by
        filter_upwards [hline_p (w.pre p x)] with t htp
        exact neckForm_zero_mid_at_t hg hp hSp_p ha hins hlo hhi hy0_lo hy0_hi htp.1 htp.2 l
      exact (hd_p.congr_of_eventuallyEq hev.symm).unique (hasDerivAt_const 0 (0 : ℝ))
    · let s₀ : PlaneCoord := seam (p.1 j) y₀
      have hs₀1 : s₀ 1 = 6 * S - y₀ 1 := by simp [s₀, seam, plane, S]
      have hreg_0 := ((((hg.2.2.1.2 0 h0).2.2 j).2.2.2 false).2 s₀
        ⟨by linarith [hy₀_strip.2], Or.inl rfl⟩).2.1
      let L0 : I.V →L[ℝ] ℝ := (ContinuousLinearMap.proj l.2).comp
        ((g.nodeFrame j).toLinearMap.comp
          (g.tube.pt (g.u 0 (g.c.endPt 0 j false s₀)) (g.node j)).toLinearMap).toContinuousLinearMap
      have hd_0 : HasDerivAt
          (fun t : ℝ => -g.neckForm 0 (w.form 0 ((w.f 0).F (t • x.val))) j false s₀ l)
          (-g.neckForm 0 (w.form 0 ((w.f 0).D x.val)) j false s₀ l) 0 :=
        (L0.hasFDerivAt.comp_hasDerivAt 0
          (hEq_0.2.2.2 x.val (g.c.cyl 0 j false s₀) hreg_0
            (g.deriv 0 (g.c.cyl 0 j false) s₀ (planeDir l.1)))).neg
      have hev : (fun t : ℝ => g.neckForm p (w.form p ((w.f p).F (t • w.pre p x))) j true y₀ l) =ᶠ[𝓝 0]
          (fun t : ℝ => -g.neckForm 0 (w.form 0 ((w.f 0).F (t • x.val))) j false s₀ l) := by
        filter_upwards [hline_p (w.pre p x), hline_0] with t htp ht0
        exact neckForm_eq_neg_central_right_at_t hg hp hSp_p hSp_0 ha hins hgt hy₀_strip.2
          hy0_lo hy0_hi htp.1 htp.2 ht0.1 ht0.2 l
      have heq := (hd_p.congr_of_eventuallyEq hev.symm).unique hd_0
      rw [heq, hxD, map_zero]; simp [AtlasFamily.G.neckForm, AtlasFamily.G.anchored]
  have hG_zero_U : ∀ w : List (Fin 2), w.length ≤ g.D.k - 1 → G w =ᵐ[volume.restrict U] 0 :=
    hasCovJet_zero_of_eqOn hU_open (CylinderRegion.isOpen_strip _) inter_subset_left hf_zero_U hG
  have hG_all_U : ∀ᵐ y ∂(volume.restrict U),
      ∀ w : List (Fin 2), w.length ≤ g.D.k - 1 → G w y = 0 :=
    (ae_ball_iff (Set.to_countable _)).mpr fun w hw => hG_zero_U w hw
  have hG_ae_per : ∀ᵐ y ∂(volume.restrict (PieceKind.bubbleNeck S).region.period),
      y ∈ U → ∀ w : List (Fin 2), w.length ≤ g.D.k - 1 → G w y = 0 :=
    ae_restrict_of_ae ((ae_restrict_iff' hU_open.measurableSet).mp hG_all_U)
  filter_upwards [bubbleNeck_period_ae_mem_strip S, hG_ae_per] with y hy_strip hy_G hy_out
  exact ⟨hf_zero_U ⟨hy_strip, hy_out⟩, hy_G ⟨hy_strip, hy_out⟩⟩

end ImplicitAtlas.Impl.Full.GW.AtlasRegularity.GeometricFamily.Residual.Lin.Neck.BandSupp.Basic
