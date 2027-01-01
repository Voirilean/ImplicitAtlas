import ImplicitAtlas.Impl.Full.GW.AtlasRegularity.GeometricFamily.Fredholm.Stabilization.Iso
import ImplicitAtlas.Impl.Full.GW.AtlasRegularity.GeometricFamily.Decode.Regular.NodeCoord
import ImplicitAtlas.Impl.Full.GW.AtlasRegularity.GeometricFamily.Fibres.Cover.Covers
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.ContDiff

/-!
# Nodal locus finiteness and local smooth charts on regular points

Defines `nodeSet H i' e`, constructs local smooth inverse charts (`regular_local_cover`) around
every regular point of `g.D.Riem p`, and proves `nodeSet_finite`.
-/

noncomputable section

set_option maxHeartbeats 1500000
set_option synthInstance.maxHeartbeats 80000

open scoped Manifold ContDiff Topology
open ImplicitAtlas.Full ImplicitAtlas.Full.GW ImplicitAtlas.Full.GW.Vertical
open ImplicitAtlas.Full.GW.AtlasFamily ImplicitAtlas.Full.AN ImplicitAtlas.Full.EL
open ImplicitAtlas.Full.DM
open ImplicitAtlas.Impl.Full.GW.AtlasRegularity.GeometricFamily.Decode.Regular
open ImplicitAtlas.Impl.Full.GW.AtlasRegularity.GeometricFamily.Fibres.Cover
open Set Filter Topology Metric

namespace ImplicitAtlas.Impl.Full.GW.AtlasRegularity.GeometricFamily.Fredholm.Stabilization

section VelNode

variable {I : Context} {g : G I} {p : g.D.P}
  {a : StableThickened I.J I.β (FinFam I.data I.B)}

/-- The nodal subset of `H.core i'`, consisting of points mapping to singular points of `g.D.C p`. -/
def nodeSet (H : Cover a.val) (i' : Fin H.count)
    (e : MarkedCurve.Iso a.val.domain
      (dropAux (n := I.n) (r := g.D.S.stab.ℓ) (g.D.S.P.obj (g.D.base p)).val)) :
    Set PlaneCoord :=
  {x ∈ H.core i' | ((g.D.norm p).ν (normIso (g := g) (p := p) e ((H.coord i').symm x))).val ∉ g.D.reg}

lemma smoothLocalInverse_plane_complex (f : PlaneCoord → ℂ) (a₀ : PlaneCoord)
    (C : PlaneCoord ≃L[ℝ] ℂ) (hd : HasFDerivAt f (C : PlaneCoord →L[ℝ] ℂ) a₀)
    (hsm : ∀ᶠ z in 𝓝 a₀, ContDiffAt ℝ ∞ f z) (U : Set PlaneCoord) (hU : U ∈ 𝓝 a₀) :
    ∃ e : PartialHomeomorph PlaneCoord ℂ, a₀ ∈ e.source ∧ e.source ⊆ U ∧
      (⇑e = f) ∧ ContDiffOn ℝ ∞ e.symm e.target := by
  have hfa := hsm.self_of_nhds
  have hstrict : HasStrictFDerivAt f (C : PlaneCoord →L[ℝ] ℂ) a₀ := by
    have h := hfa.hasStrictFDerivAt (by norm_num); rwa [hd.fderiv] at h
  let e := hstrict.toPartialHomeomorph f
  have he : ⇑e = f := hstrict.toPartialHomeomorph_coe
  have ha : a₀ ∈ e.source := hstrict.mem_toPartialHomeomorph_source
  have hc : ContinuousAt (fderiv ℝ f) a₀ := (hfa.fderiv_right (m := 0) (by norm_num)).continuousAt
  have hi : ∀ᶠ z in 𝓝 a₀, Function.Injective (fderiv ℝ f z) :=
    hc.preimage_mem_nhds ((ContinuousLinearMap.isOpen_injective (𝕜 := ℝ)).mem_nhds
      (show Function.Injective (fderiv ℝ f a₀) by rw [hd.fderiv]; exact C.injective))
  obtain ⟨W, hW, hWo, haW⟩ := _root_.mem_nhds_iff.mp (show
      {z | ContDiffAt ℝ ∞ f z ∧ Function.Injective (fderiv ℝ f z) ∧ z ∈ U} ∈ 𝓝 a₀ from
    Filter.inter_mem hsm (Filter.inter_mem hi hU))
  let r := e.restrOpen W hWo
  have hr : r.source = e.source ∩ W := e.restrOpen_source W hWo
  have hfin : Module.finrank ℝ PlaneCoord = Module.finrank ℝ ℂ := by
    simp [PlaneCoord, Complex.finrank_real_complex]
  refine ⟨r, by rw [hr]; exact ⟨ha, haW⟩, fun z hz => (hW (show z ∈ W from (hr ▸ hz).2)).2.2,
    he, fun y hy => ?_⟩
  have hz : r.symm y ∈ r.source := r.map_target hy
  have hw : r.symm y ∈ W := (hr ▸ hz).2
  obtain ⟨hs, hi', _⟩ := hW hw
  have hsurj : Function.Surjective (fderiv ℝ f (r.symm y)).toLinearMap :=
    (LinearMap.injective_iff_surjective_of_finrank_eq_finrank hfin).mp hi'
  let D : PlaneCoord ≃L[ℝ] ℂ := (LinearEquiv.ofBijective (fderiv ℝ f (r.symm y)).toLinearMap
    ⟨hi', hsurj⟩).toContinuousLinearEquiv
  have hD_eq : (D : PlaneCoord →L[ℝ] ℂ) = fderiv ℝ f (r.symm y) := by ext v; rfl
  have hD : HasFDerivAt f (D : PlaneCoord →L[ℝ] ℂ) (r.symm y) := by
    rw [hD_eq]; exact (hs.differentiableAt (by norm_num)).hasFDerivAt
  exact (r.contDiffAt_symm hy (he ▸ hD) (he ▸ hs)).contDiffWithinAt

/-- Every regular point `z₀ : g.D.Riem p` admits either a local smooth core-disk chart or a local
smooth cylinder chart with `p.1 j = 0 ∨ b = true` and `valid (p.1 j) (y 1)`. -/
lemma regular_local_cover (hg : g.Good) (hp : p ∈ g.D.Ω) {z₀ : g.D.Riem p}
    (hreg : ((g.D.norm p).ν z₀).val ∈ g.D.reg) :
    (∃ (i : Fin g.c.m) (ψ : g.D.Riem p → PlaneCoord),
      ψ z₀ ∈ disk 1 ∧ ContMDiffAt 𝓘(ℝ, ℂ) 𝓘(ℝ, PlaneCoord) ∞ ψ z₀ ∧
      ∀ᶠ z in 𝓝 z₀, ψ z ∈ disk 1 ∧ g.c.patch p i (ψ z) = z) ∨
    (∃ (j : Fin g.D.N) (b : Bool) (ψ : g.D.Riem p → PlaneCoord),
      (p.1 j = 0 ∨ b = true) ∧ valid (p.1 j) (ψ z₀ 1) ∧
      ContMDiffAt 𝓘(ℝ, ℂ) 𝓘(ℝ, PlaneCoord) ∞ ψ z₀ ∧
      ∀ᶠ z in 𝓝 z₀, ψ z ∈ wide (p.1 j) ∧ g.c.cyl p j b (ψ z) = z) := by
  haveI : IsManifold 𝓘(ℝ, ℂ) ∞ (g.D.Riem p) := (g.D.norm p).surface.smooth
  set q₀ := (g.D.norm p).ν z₀
  by_cases hmid : q₀ ∈ g.c.middle p 1
  · right
    obtain ⟨j, b, y₀, hb, hy₀_val, hcyl_eq⟩ :
        ∃ (j : Fin g.D.N) (b : Bool) (y₀ : PlaneCoord),
          (p.1 j = 0 ∨ b = true) ∧ valid (p.1 j) (y₀ 1) ∧ g.c.cyl p j b y₀ = z₀ := by
      rcases hmid with ⟨j, w_pt, ⟨hwmul, hw1, hw2⟩, hwq⟩
      have hne : w_pt.1 ≠ 0 ∨ w_pt.2 ≠ 0 := by
        by_contra hall; push_neg at hall
        have ha0 : p.1 j = 0 := by rw [← hwmul, hall.1, zero_mul]
        exact (((hg.2.2.1.2 p hp).1 q₀).mpr ⟨j, ha0, by rw [← hwq]; congr 1; exact Prod.ext hall.1 hall.2⟩) hreg
      by_cases ha : p.1 j = 0
      · rcases hne with h1 | h2
        · have hlog : Real.log ‖w_pt.1‖ < 0 := Real.log_neg (norm_pos_iff.mpr h1) hw1
          set y₀ := invDisc w_pt.1
          have hy₀1 : y₀ 1 = -Real.log ‖w_pt.1‖ := invDisc_one w_pt.1
          have hy_val : valid (p.1 j) (y₀ 1) := ⟨by linarith, Or.inl ha⟩
          have hw20 : w_pt.2 = 0 := (mul_eq_zero.mp (ha ▸ hwmul)).resolve_left h1
          have hbox : box (p.1 j) true y₀ = w_pt :=
            Prod.ext (by simp [box, y₀, disc_invDisc h1]) (by simp [box, ha, hw20])
          have hend : g.c.endPt p j true y₀ = q₀ := by
            rw [((((hg.2.2.1.2 p hp).2.2 j).2.2.2 true).2 y₀ ⟨by linarith [hy_val.1], Or.inl ha⟩).1, hbox, hwq]
          exact ⟨j, true, y₀, Or.inl ha, hy_val, (g.D.norm p).unique_lift _ _
            (by change (g.c.endPt p j true y₀).val ∈ g.D.reg; rw [hend]; exact hreg) hend⟩
        · have hlog : Real.log ‖w_pt.2‖ < 0 := Real.log_neg (norm_pos_iff.mpr h2) hw2
          set y₀ := invDisc w_pt.2
          have hy₀1 : y₀ 1 = -Real.log ‖w_pt.2‖ := invDisc_one w_pt.2
          have hy_val : valid (p.1 j) (y₀ 1) := ⟨by linarith, Or.inl ha⟩
          have hw10 : w_pt.1 = 0 := (mul_eq_zero.mp (ha ▸ hwmul)).resolve_right h2
          have hbox : box (p.1 j) false y₀ = w_pt :=
            Prod.ext (by simp [box, ha, hw10]) (by simp [box, y₀, disc_invDisc h2])
          have hend : g.c.endPt p j false y₀ = q₀ := by
            rw [((((hg.2.2.1.2 p hp).2.2 j).2.2.2 false).2 y₀ ⟨by linarith [hy_val.1], Or.inl ha⟩).1, hbox, hwq]
          exact ⟨j, false, y₀, Or.inl ha, hy_val, (g.D.norm p).unique_lift _ _
            (by change (g.c.endPt p j false y₀).val ∈ g.D.reg; rw [hend]; exact hreg) hend⟩
      · have h1 : w_pt.1 ≠ 0 := fun h => ha (by rw [← hwmul, h, zero_mul])
        have h2 : w_pt.2 ≠ 0 := fun h => ha (by rw [← hwmul, h, mul_zero])
        have hlog1 : Real.log ‖w_pt.1‖ < 0 := Real.log_neg (norm_pos_iff.mpr h1) hw1
        have ha_lt : ‖p.1 j‖ < ‖w_pt.1‖ := by
          have : ‖p.1 j‖ = ‖w_pt.1‖ * ‖w_pt.2‖ := by rw [← hwmul, norm_mul]
          have hw1_pos : 0 < ‖w_pt.1‖ := norm_pos_iff.mpr h1
          rw [this]; nlinarith
        have hlog_a : Real.log ‖p.1 j‖ < Real.log ‖w_pt.1‖ := Real.log_lt_log (norm_pos_iff.mpr ha) ha_lt
        set y₀ := invDisc w_pt.1
        have hy₀1 : y₀ 1 = -Real.log ‖w_pt.1‖ := invDisc_one w_pt.1
        have hy_val : valid (p.1 j) (y₀ 1) := ⟨by linarith, Or.inr (by rw [hy₀1, length]; linarith)⟩
        have hbox : box (p.1 j) true y₀ = w_pt := Prod.ext (by simp [box, y₀, disc_invDisc h1])
          (by simp [box, y₀, disc_invDisc h1, show p.1 j / w_pt.1 = w_pt.2 by rw [← hwmul, mul_div_cancel_left₀ _ h1]])
        have hy_wide : y₀ ∈ wide (p.1 j) := ⟨by linarith [hy_val.1], Or.inr (by linarith [hy_val.2.resolve_left ha])⟩
        have hend : g.c.endPt p j true y₀ = q₀ := by
          rw [((((hg.2.2.1.2 p hp).2.2 j).2.2.2 true).2 y₀ hy_wide).1, hbox, hwq]
        exact ⟨j, true, y₀, Or.inr rfl, hy_val, (g.D.norm p).unique_lift _ _
          (by change (g.c.endPt p j true y₀).val ∈ g.D.reg; rw [hend]; exact hreg) hend⟩
    have hy₀_wide : y₀ ∈ wide (p.1 j) := by
      refine ⟨by linarith [hy₀_val.1], ?_⟩
      rcases hy₀_val.2 with h0 | hle
      · exact Or.inl h0
      · exact Or.inr (by linarith)
    have hwide_open : IsOpen (wide (p.1 j)) := by
      have h1 : IsOpen {y : PlaneCoord | -(1 : ℝ) / 4 < y 1} :=
        isOpen_lt continuous_const (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).continuous
      by_cases ha : p.1 j = 0
      · simpa [wide, ha] using h1
      · simpa [wide, ha] using h1.inter (isOpen_lt (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).continuous continuous_const)
    let φ := extChartAt 𝓘(ℝ, ℂ) z₀
    have hcyl_sm : ContMDiffOn 𝓘(ℝ, PlaneCoord) 𝓘(ℝ, ℂ) ∞ (g.c.cyl p j b) (wide (p.1 j)) :=
      (((hg.2.2.1.2 p hp).2.2 j).2.2.2 b).1
    have hcyl_bij : Function.Bijective (mfderiv 𝓘(ℝ, PlaneCoord) 𝓘(ℝ, ℂ) (g.c.cyl p j b) y₀) :=
      ((((hg.2.2.1.2 p hp).2.2 j).2.2.2 b).2 y₀ hy₀_wide).2.2.1
    let f_loc : PlaneCoord → ℂ := fun y => φ (g.c.cyl p j b y)
    have hpre_src : (g.c.cyl p j b) ⁻¹' φ.source ∈ 𝓝 y₀ :=
      (hcyl_sm.continuousOn.continuousAt (hwide_open.mem_nhds hy₀_wide)).preimage_mem_nhds
        ((isOpen_extChartAt_source z₀).mem_nhds (by rw [hcyl_eq]; exact mem_extChartAt_source z₀))
    have hf_sm : ∀ᶠ y in 𝓝 y₀, ContDiffAt ℝ ∞ f_loc y := by
      filter_upwards [hwide_open.mem_nhds hy₀_wide, hpre_src] with y hy_w hy_src
      have hy_src' : g.c.cyl p j b y ∈ (chartAt ℂ z₀).source := by
        simpa [φ, extChartAt_source] using hy_src
      exact ((contMDiffOn_extChartAt (I := 𝓘(ℝ, ℂ)) (x := z₀)).contMDiffAt
        ((chartAt ℂ z₀).open_source.mem_nhds hy_src')).comp y
        (hcyl_sm.contMDiffAt (hwide_open.mem_nhds hy_w)) |>.contDiffAt
    have hf_bij : Function.Bijective (fderiv ℝ f_loc y₀) := by
      have h1 : fderiv ℝ f_loc y₀ = mfderiv 𝓘(ℝ, PlaneCoord) 𝓘(ℝ, ℂ) (g.c.cyl p j b) y₀ := by
        have hmd := (hcyl_sm.contMDiffAt (hwide_open.mem_nhds hy₀_wide)).mdifferentiableAt (by simp)
        have hhas := hmd.hasMFDerivAt
        have hfd : HasFDerivAt (writtenInExtChartAt 𝓘(ℝ, PlaneCoord) 𝓘(ℝ, ℂ) y₀ (g.c.cyl p j b))
            (mfderiv 𝓘(ℝ, PlaneCoord) 𝓘(ℝ, ℂ) (g.c.cyl p j b) y₀) y₀ :=
          hasFDerivWithinAt_univ.mp (by simpa [modelWithCornersSelf_coe] using hhas.2)
        simpa [f_loc, writtenInExtChartAt, φ, hcyl_eq, extChartAt_self_apply] using hfd.fderiv
      rw [h1]; exact hcyl_bij
    let C : PlaneCoord ≃L[ℝ] ℂ :=
      (LinearEquiv.ofBijective (fderiv ℝ f_loc y₀).toLinearMap hf_bij).toContinuousLinearEquiv
    have hC_eq : (C : PlaneCoord →L[ℝ] ℂ) = fderiv ℝ f_loc y₀ := by ext v; rfl
    have hhd : HasFDerivAt f_loc (C : PlaneCoord →L[ℝ] ℂ) y₀ := by
      rw [hC_eq]; exact (hf_sm.self_of_nhds.differentiableAt (by simp)).hasFDerivAt
    obtain ⟨loc, hy₀_loc, hloc_sub, hloc_coe, hloc_symm⟩ :=
      smoothLocalInverse_plane_complex f_loc y₀ C hhd hf_sm
        (wide (p.1 j) ∩ (g.c.cyl p j b) ⁻¹' φ.source)
        (Filter.inter_mem (hwide_open.mem_nhds hy₀_wide) hpre_src)
    let ψ : g.D.Riem p → PlaneCoord := fun z => loc.symm (φ z)
    have hφz₀_tgt : φ z₀ ∈ loc.target := by
      have := loc.map_source hy₀_loc; rwa [hloc_coe, show f_loc y₀ = φ z₀ by simp [f_loc, hcyl_eq]] at this
    have hψz₀ : ψ z₀ = y₀ := by
      have := loc.left_inv hy₀_loc; rwa [hloc_coe, show f_loc y₀ = φ z₀ by simp [f_loc, hcyl_eq]] at this
    refine ⟨j, b, ψ, hb, by rwa [hψz₀], ?_, ?_⟩
    · exact (hloc_symm.contDiffAt (loc.open_target.mem_nhds hφz₀_tgt)).contMDiffAt.comp z₀
        (contMDiffAt_extChartAt (I := 𝓘(ℝ, ℂ)))
    · have hnhds : φ ⁻¹' loc.target ∩ φ.source ∈ 𝓝 z₀ :=
        Filter.inter_mem
          ((continuousAt_extChartAt z₀).preimage_mem_nhds (loc.open_target.mem_nhds hφz₀_tgt))
          ((isOpen_extChartAt_source z₀).mem_nhds (mem_extChartAt_source z₀))
      filter_upwards [hnhds] with z ⟨hz_tgt, hz_src⟩
      have hψ_src : ψ z ∈ loc.source := loc.map_target hz_tgt
      have hmem := hloc_sub hψ_src
      refine ⟨hmem.1, ?_⟩
      have h1 : φ (g.c.cyl p j b (ψ z)) = φ z := by
        have := loc.right_inv hz_tgt; rwa [hloc_coe] at this
      exact (φ.injOn hmem.2 hz_src) h1
  · left
    have hnot_mid' : q₀ ∉ g.c.middle p (Real.exp (-1 / 4)) := by
      intro h; apply hmid
      rcases h with ⟨j, w_pt, ⟨hmul, h1, h2⟩, hq⟩
      have hexp : Real.exp (-(1 : ℝ) / 4) < 1 := Real.exp_lt_one_iff.mpr (by norm_num)
      exact ⟨j, w_pt, ⟨hmul, h1.trans hexp, h2.trans hexp⟩, hq⟩
    obtain ⟨i, y₀, hy₀_d1, hy₀_pos⟩ := (hg.2.1.2 p hp).2.1 hnot_mid'
    have hpatch_eq : g.c.patch p i y₀ = z₀ :=
      (g.D.norm p).unique_lift _ _ (by change (g.c.pos p i y₀).val ∈ g.D.reg; rw [hy₀_pos]; exact hreg) hy₀_pos
    have hy₀_d2 : y₀ ∈ disk 2 := by
      simp only [disk, mem_ball_zero_iff] at hy₀_d1 ⊢; linarith
    let φ := extChartAt 𝓘(ℝ, ℂ) z₀
    have hpatch_sm : ContMDiffOn 𝓘(ℝ, PlaneCoord) 𝓘(ℝ, ℂ) ∞ (g.c.patch p i) (disk 2) :=
      ((hg.2.1.2 p hp).2.2.2.1 i).1
    have hpatch_bij : Function.Bijective (mfderiv 𝓘(ℝ, PlaneCoord) 𝓘(ℝ, ℂ) (g.c.patch p i) y₀) :=
      (((hg.2.1.2 p hp).2.2.2.1 i).2 y₀ hy₀_d2).2
    let f_loc : PlaneCoord → ℂ := fun y => φ (g.c.patch p i y)
    have hpre_src : (g.c.patch p i) ⁻¹' φ.source ∈ 𝓝 y₀ :=
      (hpatch_sm.continuousOn.continuousAt (isOpen_ball.mem_nhds hy₀_d2)).preimage_mem_nhds
        ((isOpen_extChartAt_source z₀).mem_nhds (by rw [hpatch_eq]; exact mem_extChartAt_source z₀))
    have hf_sm : ∀ᶠ y in 𝓝 y₀, ContDiffAt ℝ ∞ f_loc y := by
      filter_upwards [isOpen_ball.mem_nhds hy₀_d2, hpre_src] with y hy_d2 hy_src
      have hy_src' : g.c.patch p i y ∈ (chartAt ℂ z₀).source := by
        simpa [φ, extChartAt_source] using hy_src
      exact ((contMDiffOn_extChartAt (I := 𝓘(ℝ, ℂ)) (x := z₀)).contMDiffAt
        ((chartAt ℂ z₀).open_source.mem_nhds hy_src')).comp y
        (hpatch_sm.contMDiffAt (isOpen_ball.mem_nhds hy_d2)) |>.contDiffAt
    have hf_bij : Function.Bijective (fderiv ℝ f_loc y₀) := by
      have h1 : fderiv ℝ f_loc y₀ = mfderiv 𝓘(ℝ, PlaneCoord) 𝓘(ℝ, ℂ) (g.c.patch p i) y₀ := by
        have hmd := (hpatch_sm.contMDiffAt (isOpen_ball.mem_nhds hy₀_d2)).mdifferentiableAt (by simp)
        have hhas := hmd.hasMFDerivAt
        have hfd : HasFDerivAt (writtenInExtChartAt 𝓘(ℝ, PlaneCoord) 𝓘(ℝ, ℂ) y₀ (g.c.patch p i))
            (mfderiv 𝓘(ℝ, PlaneCoord) 𝓘(ℝ, ℂ) (g.c.patch p i) y₀) y₀ :=
          hasFDerivWithinAt_univ.mp (by simpa [modelWithCornersSelf_coe] using hhas.2)
        simpa [f_loc, writtenInExtChartAt, φ, hpatch_eq, extChartAt_self_apply] using hfd.fderiv
      rw [h1]; exact hpatch_bij
    let C : PlaneCoord ≃L[ℝ] ℂ :=
      (LinearEquiv.ofBijective (fderiv ℝ f_loc y₀).toLinearMap hf_bij).toContinuousLinearEquiv
    have hC_eq : (C : PlaneCoord →L[ℝ] ℂ) = fderiv ℝ f_loc y₀ := by ext v; rfl
    have hhd : HasFDerivAt f_loc (C : PlaneCoord →L[ℝ] ℂ) y₀ := by
      rw [hC_eq]; exact (hf_sm.self_of_nhds.differentiableAt (by simp)).hasFDerivAt
    obtain ⟨loc, hy₀_loc, hloc_sub, hloc_coe, hloc_symm⟩ :=
      smoothLocalInverse_plane_complex f_loc y₀ C hhd hf_sm
        (disk 1 ∩ (g.c.patch p i) ⁻¹' φ.source)
        (Filter.inter_mem (isOpen_ball.mem_nhds hy₀_d1) hpre_src)
    let ψ : g.D.Riem p → PlaneCoord := fun z => loc.symm (φ z)
    have hφz₀_tgt : φ z₀ ∈ loc.target := by
      have := loc.map_source hy₀_loc; rwa [hloc_coe, show f_loc y₀ = φ z₀ by simp [f_loc, hpatch_eq]] at this
    have hψz₀ : ψ z₀ = y₀ := by
      have := loc.left_inv hy₀_loc; rwa [hloc_coe, show f_loc y₀ = φ z₀ by simp [f_loc, hpatch_eq]] at this
    refine ⟨i, ψ, by rwa [hψz₀], ?_, ?_⟩
    · exact (hloc_symm.contDiffAt (loc.open_target.mem_nhds hφz₀_tgt)).contMDiffAt.comp z₀
        (contMDiffAt_extChartAt (I := 𝓘(ℝ, ℂ)))
    · have hnhds : φ ⁻¹' loc.target ∩ φ.source ∈ 𝓝 z₀ :=
        Filter.inter_mem
          ((continuousAt_extChartAt z₀).preimage_mem_nhds (loc.open_target.mem_nhds hφz₀_tgt))
          ((isOpen_extChartAt_source z₀).mem_nhds (mem_extChartAt_source z₀))
      filter_upwards [hnhds] with z ⟨hz_tgt, hz_src⟩
      have hψ_src : ψ z ∈ loc.source := loc.map_target hz_tgt
      have hmem := hloc_sub hψ_src
      refine ⟨hmem.1, ?_⟩
      have h1 : φ (g.c.patch p i (ψ z)) = φ z := by
        have := loc.right_inv hz_tgt; rwa [hloc_coe] at this
      exact (φ.injOn hmem.2 hz_src) h1

/-- The nodal subset `nodeSet H i' e` of any ordinary cover core `H.core i'` is finite. -/
theorem nodeSet_finite (hg : g.Good) (hp : p ∈ g.D.Ω) (H : Cover a.val) (i' : Fin H.count)
    (e : MarkedCurve.Iso a.val.domain
      (dropAux (n := I.n) (r := g.D.S.stab.ℓ) (g.D.S.P.obj (g.D.base p)).val)) :
    (nodeSet (g := g) (p := p) H i' e).Finite := by
  haveI : IsManifold 𝓘(ℝ, ℂ) ∞ (g.D.Riem p) := (g.D.norm p).surface.smooth
  haveI : IsManifold 𝓘(ℝ, ℂ) ∞ a.val.domain.curve.N := a.val.domain.curve.surface.smooth
  let z_of : PlaneCoord → g.D.Riem p := fun x => normIso (g := g) (p := p) e ((H.coord i').symm x)
  have hz_cont : ContinuousOn z_of (H.coord i').target :=
    (contMDiff_normIso_real (g := g) (p := p) e).continuous.comp_continuousOn (H.coord i').continuousOn_symm
  have hloc : ∀ x₀ : closure (H.core i'), ∃ U : Set PlaneCoord,
      IsOpen U ∧ x₀.1 ∈ U ∧ (U ∩ nodeSet (g := g) (p := p) H i' e).Finite := by
    rintro ⟨x₀, hx₀⟩
    have hx₀_tgt : x₀ ∈ (H.coord i').target := (H.compact i').2 hx₀
    by_cases hreg : ((g.D.norm p).ν (z_of x₀)).val ∈ g.D.reg
    · rcases regular_local_cover hg hp hreg with ⟨i, ψ, _, _, hψ⟩ | ⟨j, b, ψ, _, _, _, hψ⟩
      · have hreg_nhds : ∀ᶠ z in 𝓝 (z_of x₀), ((g.D.norm p).ν z).val ∈ g.D.reg := by
          filter_upwards [hψ] with z ⟨hzd1, hzeq⟩
          rw [← hzeq]
          have hzd2 : ψ z ∈ disk 2 := by simp only [disk, mem_ball_zero_iff] at hzd1 ⊢; linarith
          exact (((hg.2.1.2 p hp).2.2.2.1 i).2 (ψ z) hzd2).1
        have hx_nhds : ∀ᶠ x in 𝓝 x₀, ((g.D.norm p).ν (z_of x)).val ∈ g.D.reg :=
          (hz_cont.continuousAt ((H.coord i').open_target.mem_nhds hx₀_tgt)).eventually hreg_nhds
        obtain ⟨U, hU_sub, hU_open, hx₀U⟩ := _root_.mem_nhds_iff.mp hx_nhds
        exact ⟨U, hU_open, hx₀U, (Set.finite_empty).subset fun x hx => False.elim (hx.2.2 (hU_sub hx.1))⟩
      · have hreg_nhds : ∀ᶠ z in 𝓝 (z_of x₀), ((g.D.norm p).ν z).val ∈ g.D.reg := by
          filter_upwards [hψ] with z ⟨hzw, hzeq⟩
          rw [← hzeq]
          exact ((((hg.2.2.1.2 p hp).2.2 j).2.2.2 b).2 (ψ z) hzw).2.1
        have hx_nhds : ∀ᶠ x in 𝓝 x₀, ((g.D.norm p).ν (z_of x)).val ∈ g.D.reg :=
          (hz_cont.continuousAt ((H.coord i').open_target.mem_nhds hx₀_tgt)).eventually hreg_nhds
        obtain ⟨U, hU_sub, hU_open, hx₀U⟩ := _root_.mem_nhds_iff.mp hx_nhds
        exact ⟨U, hU_open, hx₀U, (Set.finite_empty).subset fun x hx => False.elim (hx.2.2 (hU_sub hx.1))⟩
    · obtain ⟨d⟩ := exists_nodeCoordData hg hp hreg
      let φ := extChartAt 𝓘(ℝ, ℂ) (z_of x₀)
      have hz_nhds : ∀ᶠ z in 𝓝 (z_of x₀), z ∈ φ.source ∧ φ z - φ (z_of x₀) ∈ ball 0 d.ρ := by
        have h1 : φ.source ∈ 𝓝 (z_of x₀) := (isOpen_extChartAt_source _).mem_nhds (mem_extChartAt_source _)
        have h2 : (fun z => φ z - φ (z_of x₀)) ⁻¹' ball 0 d.ρ ∈ 𝓝 (z_of x₀) :=
          ((continuousAt_extChartAt _).sub continuousAt_const).preimage_mem_nhds
            (isOpen_ball.mem_nhds (by rw [mem_ball_zero_iff, sub_self, norm_zero]; exact d.hρ_pos))
        exact Filter.inter_mem h1 h2
      have hx_nhds : ∀ᶠ x in 𝓝 x₀, x ∈ (H.coord i').target ∧
          z_of x ∈ φ.source ∧ φ (z_of x) - φ (z_of x₀) ∈ ball 0 d.ρ :=
        Filter.inter_mem ((H.coord i').open_target.mem_nhds hx₀_tgt)
          ((hz_cont.continuousAt ((H.coord i').open_target.mem_nhds hx₀_tgt)).eventually hz_nhds)
      obtain ⟨U, hU_sub, hU_open, hx₀U⟩ := _root_.mem_nhds_iff.mp hx_nhds
      refine ⟨U, hU_open, hx₀U, (Set.finite_singleton x₀).subset fun x ⟨hxU, hxN⟩ => ?_⟩
      obtain ⟨hx_tgt, hzx_src, hzx_ball⟩ := hU_sub hxU
      by_contra hne
      have hzx_ne : z_of x ≠ z_of x₀ := fun heq => hne <| by
        have h1 := (normIso (g := g) (p := p) e).injective heq
        exact (H.coord i').symm.injOn hx_tgt hx₀_tgt h1
      have hw_ne : φ (z_of x) - φ (z_of x₀) ≠ 0 := fun h0 => hzx_ne <|
        φ.injOn hzx_src (mem_extChartAt_source _) (sub_eq_zero.mp h0)
      have hreg_x := d.hreg (φ (z_of x) - φ (z_of x₀)) ⟨hzx_ball, hw_ne⟩
      rw [sub_add_cancel, φ.left_inv hzx_src] at hreg_x
      exact hxN.2 hreg_x
  choose U hU_open hx₀U hU_fin using hloc
  obtain ⟨t, ht⟩ := (H.compact i').1.elim_finite_subcover U hU_open
    (fun x hx => Set.mem_iUnion.mpr ⟨⟨x, hx⟩, hx₀U ⟨x, hx⟩⟩)
  refine (t.finite_toSet.biUnion fun x _ => hU_fin x).subset fun y hy => ?_
  obtain ⟨x, hx_t, hyU⟩ := Set.mem_iUnion₂.mp (ht (subset_closure hy.1))
  exact Set.mem_iUnion₂.mpr ⟨x, hx_t, hyU, hy⟩

end VelNode

end ImplicitAtlas.Impl.Full.GW.AtlasRegularity.GeometricFamily.Fredholm.Stabilization
