import ImplicitAtlas.Specs.Full.GW.AtlasFamilyTwoPaths
import ImplicitAtlas.Impl.Full.GW.AtlasRegularity.GeometricFamily.Fibres.Insert.Basic
import ImplicitAtlas.Impl.Full.GW.AtlasRegularity.GeometricFamily.Plumbing.Preglue.Local

/-!
# Smooth Core Multiplier Matrix for `w.back` (Pardon B.7.3)

Defines the `p`-independent core multiplier matrix `coreBackMat g i` on `disk 2` and proves
that its entries are `C^∞` on `disk 2`.
-/

noncomputable section
open scoped Manifold ContDiff Matrix
open ImplicitAtlas.Full ImplicitAtlas.Full.GW ImplicitAtlas.Full.GW.Vertical
open ImplicitAtlas.Full.GW.AtlasRegularityStages ImplicitAtlas.Full.GW.AtlasFamily
open ImplicitAtlas.Impl.Full.GW.AtlasRegularity.GeometricFamily.Fibres.Insert
open ImplicitAtlas.Impl.Full.GW.AtlasRegularity.GeometricFamily.Plumbing.Preglue.Basic
open Set Topology Filter MeasureTheory AN EL DM

namespace ImplicitAtlas.Impl.Full.GW.AtlasRegularity.GeometricFamily.TwoPaths.Back

section CoreSmooth

variable {I : Context} (g : G I)

open Classical in
/-- The unique tangent direction `u` at `z` satisfying `d u = I * d (planeDir l)` for
the central disk patch `g.c.patch 0 i`. -/
def coreJ0 (i : Fin g.c.m) (z : PlaneCoord) (l : Fin 2) : PlaneCoord :=
  let d : PlaneCoord →L[ℝ] ℂ := mfderiv 𝓘(ℝ, PlaneCoord) 𝓘(ℝ, ℂ) (g.c.patch 0 i) z
  if h : Function.Bijective d then
    (LinearEquiv.ofBijective d.toLinearMap h).symm (Complex.I * d (planeDir l))
  else 0

theorem coreJ0_spec (hg : g.Good) (i : Fin g.c.m) {z : PlaneCoord} (hz : z ∈ disk 2) (l : Fin 2) :
    g.deriv 0 (g.c.patch 0 i) z (coreJ0 g i z l) =
      Complex.I * g.deriv 0 (g.c.patch 0 i) z (planeDir l) := by
  have hp0 : (0 : g.D.P) ∈ g.D.Ω := hg.1.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  let d : PlaneCoord →L[ℝ] ℂ := mfderiv 𝓘(ℝ, PlaneCoord) 𝓘(ℝ, ℂ) (g.c.patch 0 i) z
  have hbij : Function.Bijective d := (((hg.2.1.2 0 hp0).2.2.2.1 i).2 z hz).2
  change d (coreJ0 g i z l) = Complex.I * d (planeDir l)
  unfold coreJ0
  dsimp only
  rw [dif_pos hbij]
  exact (LinearEquiv.ofBijective d.toLinearMap hbij).apply_symm_apply _

/-- Matrix entries of `I.J.ac.endo (g.u 0 (g.c.pos 0 i z))` in the moving frame `g.frame i z`. -/
def coreFrameJ (i : Fin g.c.m) (z : PlaneCoord)
    (c r : G.UnitFrame (I := I)) : ℝ :=
  g.frame i z (I.J.ac.endo (g.u 0 (g.c.pos 0 i z))
    ((g.frame i z).symm (Pi.single c 1))) r

/-- The `p`-independent multiplier matrix relating `g.coreForm 0 (back p h) i` to
`g.coreForm p h i` on `disk 2`. -/
def coreBackMat (i : Fin g.c.m) (z : PlaneCoord)
    (r c : Fin 2 × G.UnitFrame (I := I)) : ℝ :=
  (if r.1 = c.1 ∧ r.2 = c.2 then (1 / 2 : ℝ) else 0) +
    (1 / 2 : ℝ) * coreJ0 g i z r.1 c.1 * coreFrameJ g i z c.2 r.2

set_option maxHeartbeats 800000 in
/-- Smoothness of `coreJ0 g i · l` on `disk 2`, using holomorphic chart transitions on
`(g.D.norm 0).surface`. -/
theorem contDiffOn_coreJ0 (hg : g.Good) (i : Fin g.c.m) (l : Fin 2) :
    ContDiffOn ℝ ∞ (fun z => coreJ0 g i z l) (disk 2) := by
  have hp0 : (0 : g.D.P) ∈ g.D.Ω := hg.1.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have hpatch : ContMDiffOn 𝓘(ℝ, PlaneCoord) 𝓘(ℝ, ℂ) ∞ (g.c.patch 0 i) (disk 2) :=
    ((hg.2.1.2 0 hp0).2.2.2.1 i).1
  have hbij_all : ∀ z ∈ disk 2,
      Function.Bijective (mfderiv 𝓘(ℝ, PlaneCoord) 𝓘(ℝ, ℂ) (g.c.patch 0 i) z) :=
    fun z hz => (((hg.2.1.2 0 hp0).2.2.2.1 i).2 z hz).2
  haveI : IsManifold 𝓘(ℝ, ℂ) ∞ (g.D.Riem 0) := (g.D.norm 0).surface.smooth
  haveI : IsManifold 𝓘(ℂ, ℂ) ω (g.D.Riem 0) := (g.D.norm 0).surface.analytic
  intro z₀ hz₀
  set q₀ := g.c.patch 0 i z₀
  have hq₀ : q₀ ∈ (chartAt ℂ q₀).source := mem_chart_source ℂ q₀
  let ψ₁ : PlaneCoord → ℂ := fun z => chartAt ℂ q₀ (g.c.patch 0 i z)
  have hψ₁_at : ContMDiffAt 𝓘(ℝ, PlaneCoord) 𝓘(ℝ, ℂ) ∞ ψ₁ z₀ := by
    have h1 : ContMDiffAt 𝓘(ℝ, PlaneCoord) 𝓘(ℝ, ℂ) ∞ (g.c.patch 0 i) z₀ :=
      hpatch.contMDiffAt (Metric.isOpen_ball.mem_nhds hz₀)
    have h2 : ContMDiffAt 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) ∞ (chartAt ℂ q₀) q₀ :=
      (contMDiffOn_chart (n := ∞) (H := ℂ) (x := q₀)).contMDiffAt
        ((chartAt ℂ q₀).open_source.mem_nhds hq₀)
    exact h2.comp z₀ h1
  have hψ₁_cd : ContDiffAt ℝ ∞ ψ₁ z₀ := contMDiffAt_iff_contDiffAt.mp hψ₁_at
  have hchart_at : mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) (chartAt ℂ q₀) q₀ = ContinuousLinearMap.id ℝ ℂ := by
    have hmd : MDifferentiableAt 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) (chartAt ℂ q₀) q₀ :=
      (contMDiffOn_chart (n := ∞) (H := ℂ) (x := q₀)).mdifferentiableOn
        (by exact_mod_cast le_top) q₀ hq₀ |>.mdifferentiableAt
        ((chartAt ℂ q₀).open_source.mem_nhds hq₀)
    have hcomp : writtenInExtChartAt 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) q₀ (chartAt ℂ q₀) =ᶠ[𝓝 (extChartAt 𝓘(ℝ, ℂ) q₀ q₀)] id := by
      filter_upwards [(isOpen_extChartAt_target (I := 𝓘(ℝ, ℂ)) q₀).mem_nhds (mem_extChartAt_target q₀)] with w hw
      simp only [writtenInExtChartAt, Function.comp_apply, id_eq, extChartAt_coe,
        extChartAt_coe_symm, modelWithCornersSelf_coe, modelWithCornersSelf_coe_symm,
        chartAt_self_eq, PartialHomeomorph.refl_apply]
      exact (chartAt ℂ q₀).right_inv (by simpa [extChartAt] using hw)
    rw [mfderiv, if_pos hmd]
    have h1 := hcomp.fderiv_eq (𝕜 := ℝ)
    simp only [modelWithCornersSelf_coe, Set.range_id, fderivWithin_univ]
    rw [h1, fderiv_id]
  have hψ₁_bij : Function.Bijective (mfderiv 𝓘(ℝ, PlaneCoord) 𝓘(ℝ, ℂ) ψ₁ z₀) := by
    have h1 : MDifferentiableAt 𝓘(ℝ, PlaneCoord) 𝓘(ℝ, ℂ) (g.c.patch 0 i) z₀ :=
      (hpatch.contMDiffAt (Metric.isOpen_ball.mem_nhds hz₀)).mdifferentiableAt (by exact_mod_cast le_top)
    have h2 : MDifferentiableAt 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) (chartAt ℂ q₀) q₀ :=
      (contMDiffOn_chart (n := ∞) (H := ℂ) (x := q₀)).mdifferentiableOn
        (by exact_mod_cast le_top) q₀ hq₀ |>.mdifferentiableAt
        ((chartAt ℂ q₀).open_source.mem_nhds hq₀)
    have hmc : mfderiv 𝓘(ℝ, PlaneCoord) 𝓘(ℝ, ℂ) ψ₁ z₀ =
        (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) (chartAt ℂ q₀) q₀).comp
          (mfderiv 𝓘(ℝ, PlaneCoord) 𝓘(ℝ, ℂ) (g.c.patch 0 i) z₀) :=
      mfderiv_comp z₀ h2 h1
    rw [hmc, hchart_at]
    simpa [ContinuousLinearMap.coe_comp', ContinuousLinearMap.coe_id'] using hbij_all z₀ hz₀
  obtain ⟨U, hU_open, hz₀U, hU_sub⟩ :
      ∃ U : Set PlaneCoord, IsOpen U ∧ z₀ ∈ U ∧
        U ⊆ disk 2 ∩ (g.c.patch 0 i) ⁻¹' (chartAt ℂ q₀).source := by
    have hmem : disk 2 ∩ (g.c.patch 0 i) ⁻¹' (chartAt ℂ q₀).source ∈ 𝓝 z₀ :=
      Filter.inter_mem (Metric.isOpen_ball.mem_nhds hz₀)
        ((hpatch.contMDiffAt (Metric.isOpen_ball.mem_nhds hz₀)).continuousAt.preimage_mem_nhds
          ((chartAt ℂ q₀).open_source.mem_nhds hq₀))
    obtain ⟨U, hUs, hUo, hzU⟩ := mem_nhds_iff.mp hmem
    exact ⟨U, hUo, hzU, hUs⟩
  have hψ₁_on : ContMDiffOn 𝓘(ℝ, PlaneCoord) 𝓘(ℝ, ℂ) ∞ ψ₁ U :=
    (contMDiffOn_chart (n := ∞) (H := ℂ) (x := q₀)).comp (hpatch.mono (fun z hz => (hU_sub hz).1))
      (fun z hz => (hU_sub hz).2)
  obtain ⟨ψ₂, hψ₂_md, _, _, hψ₂_left⟩ :=
    local_inverse (E := PlaneCoord) (F := ℂ) hU_open hz₀U hψ₁_on hψ₁_bij
  have hψ₂_cd : ContDiffAt ℝ ∞ ψ₂ (ψ₁ z₀) := contMDiffAt_iff_contDiffAt.mp hψ₂_md
  have hcd_rhs : ContDiffAt ℝ ∞
      (fun z => fderiv ℝ ψ₂ (ψ₁ z) (Complex.I * fderiv ℝ ψ₁ z (planeDir l))) z₀ := by
    have hA : ContDiffAt ℝ ∞ (fun z => fderiv ℝ ψ₂ (ψ₁ z)) z₀ :=
      (hψ₂_cd.fderiv_right le_rfl).comp z₀ hψ₁_cd
    have hB : ContDiffAt ℝ ∞ (fun z => Complex.I * fderiv ℝ ψ₁ z (planeDir l)) z₀ :=
      contDiffAt_const.mul ((hψ₁_cd.fderiv_right le_rfl).clm_apply contDiffAt_const)
    exact hA.clm_apply hB
  refine (hcd_rhs.congr_of_eventuallyEq ?_).contDiffWithinAt
  have hψ₂_ev : ∀ᶠ z in 𝓝 z₀, fderiv ℝ ψ₂ (ψ₁ z) ∘L fderiv ℝ ψ₁ z = ContinuousLinearMap.id ℝ PlaneCoord := by
    have hopen : ∀ᶠ z in 𝓝 z₀, ψ₂ ∘ ψ₁ =ᶠ[𝓝 z] id := eventually_eventually_nhds.mpr hψ₂_left
    have h1_le : (1 : WithTop ℕ∞) ≤ ∞ := by exact_mod_cast le_top
    have h1_ne : (1 : WithTop ℕ∞) ≠ ∞ := by decide
    have hd1 : ∀ᶠ z in 𝓝 z₀, DifferentiableAt ℝ ψ₁ z :=
      ((hψ₁_cd.of_le h1_le).eventually h1_ne).mono fun z hz => hz.differentiableAt le_rfl
    have hd2 : ∀ᶠ z in 𝓝 z₀, DifferentiableAt ℝ ψ₂ (ψ₁ z) :=
      hψ₁_cd.continuousAt.eventually
        (((hψ₂_cd.of_le h1_le).eventually h1_ne).mono fun w hw => hw.differentiableAt le_rfl)
    filter_upwards [hopen, hd1, hd2] with z hloc h1 h2
    have hfeq := hloc.fderiv_eq (𝕜 := ℝ)
    rw [fderiv_comp z h2 h1, fderiv_id] at hfeq
    exact hfeq
  filter_upwards [hU_open.mem_nhds hz₀U, hψ₂_ev] with z hzU hlinv
  have hz2 : z ∈ disk 2 := (hU_sub hzU).1
  have hqz : g.c.patch 0 i z ∈ (chartAt ℂ q₀).source := (hU_sub hzU).2
  set q := g.c.patch 0 i z
  have hmd_p : MDifferentiableAt 𝓘(ℝ, PlaneCoord) 𝓘(ℝ, ℂ) (g.c.patch 0 i) z :=
    (hpatch.contMDiffAt (Metric.isOpen_ball.mem_nhds hz2)).mdifferentiableAt (by exact_mod_cast le_top)
  have hmd_c : MDifferentiableAt 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) (chartAt ℂ q₀) q :=
    (contMDiffOn_chart (n := ∞) (H := ℂ) (x := q₀)).mdifferentiableOn
      (by exact_mod_cast le_top) q hqz |>.mdifferentiableAt
      ((chartAt ℂ q₀).open_source.mem_nhds hqz)
  have hfderiv_ψ₁ : fderiv ℝ ψ₁ z =
      (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) (chartAt ℂ q₀) q).comp
        (mfderiv 𝓘(ℝ, PlaneCoord) 𝓘(ℝ, ℂ) (g.c.patch 0 i) z) := by
    rw [← mfderiv_eq_fderiv]
    exact mfderiv_comp z hmd_c hmd_p
  let Dc : ℂ →L[ℝ] ℂ := mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) (chartAt ℂ q₀) q
  have hchart_I : ∀ v : ℂ, Dc (Complex.I * v) = Complex.I * Dc v := by
    intro v
    have htrans_c : ContDiffAt ℂ ω (chartAt ℂ q₀ ∘ (chartAt ℂ q).symm) (chartAt ℂ q q) := by
      have hsymm : ContMDiffAt 𝓘(ℂ, ℂ) 𝓘(ℂ, ℂ) ω (chartAt ℂ q).symm (chartAt ℂ q q) :=
        (contMDiffOn_chart_symm (I := 𝓘(ℂ, ℂ)) (n := ω) (x := q)).contMDiffAt
          ((chartAt ℂ q).open_target.mem_nhds ((chartAt ℂ q).map_source (mem_chart_source ℂ q)))
      have hch : ContMDiffAt 𝓘(ℂ, ℂ) 𝓘(ℂ, ℂ) ω (chartAt ℂ q₀) ((chartAt ℂ q).symm (chartAt ℂ q q)) := by
        rw [(chartAt ℂ q).left_inv (mem_chart_source ℂ q)]
        exact (contMDiffOn_chart (I := 𝓘(ℂ, ℂ)) (n := ω) (x := q₀)).contMDiffAt
          ((chartAt ℂ q₀).open_source.mem_nhds hqz)
      exact contMDiffAt_iff_contDiffAt.mp (hch.comp (chartAt ℂ q q) hsymm)
    have hdiff_c : DifferentiableAt ℂ (chartAt ℂ q₀ ∘ (chartAt ℂ q).symm) (chartAt ℂ q q) :=
      htrans_c.differentiableAt (by exact_mod_cast le_top)
    have hfr : fderiv ℝ (chartAt ℂ q₀ ∘ (chartAt ℂ q).symm) (chartAt ℂ q q) =
        (fderiv ℂ (chartAt ℂ q₀ ∘ (chartAt ℂ q).symm) (chartAt ℂ q q)).restrictScalars ℝ :=
      (hdiff_c.hasFDerivAt.restrictScalars ℝ).fderiv
    have hmf : Dc = fderiv ℝ (chartAt ℂ q₀ ∘ (chartAt ℂ q).symm) (chartAt ℂ q q) := by
      dsimp only [Dc]
      rw [mfderiv, if_pos hmd_c]
      simp only [modelWithCornersSelf_coe, Set.range_id, fderivWithin_univ]
      rfl
    rw [hmf, hfr]
    simpa [smul_eq_mul] using
      (fderiv ℂ (chartAt ℂ q₀ ∘ (chartAt ℂ q).symm) (chartAt ℂ q q)).map_smul Complex.I v
  have h1 : fderiv ℝ ψ₁ z (coreJ0 g i z l) = Complex.I * fderiv ℝ ψ₁ z (planeDir l) := by
    let Dp : PlaneCoord →L[ℝ] ℂ := mfderiv 𝓘(ℝ, PlaneCoord) 𝓘(ℝ, ℂ) (g.c.patch 0 i) z
    have hcomp_app : ∀ w : PlaneCoord, fderiv ℝ ψ₁ z w = Dc (Dp w) := fun w => by
      rw [hfderiv_ψ₁]; rfl
    have hspec : Dp (coreJ0 g i z l) = Complex.I * Dp (planeDir l) :=
      coreJ0_spec g hg i hz2 l
    rw [hcomp_app, hcomp_app, hspec, hchart_I]
  have h2 := congrArg (fun L : PlaneCoord →L[ℝ] PlaneCoord => L (coreJ0 g i z l)) hlinv
  simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.id_apply] at h2
  rw [← h2, h1]

set_option maxHeartbeats 800000 in
/-- Smoothness of `coreFrameJ g i · c r` on `disk 2`, using `g.tube.pt` commutation with
`I.J.ac.endo` and Cramer's rule in the local frame `g.frame i z₀`. -/
theorem contDiffOn_coreFrameJ (hg : g.Good) (i : Fin g.c.m)
    (c r : G.UnitFrame (I := I)) :
    ContDiffOn ℝ ∞ (fun z => coreFrameJ g i z c r) (disk 2) := by
  letI := I.J.ac.manifold
  haveI : FiniteDimensional ℝ I.V := I.J.ac.finite
  have hp0 : (0 : g.D.P) ∈ g.D.Ω := hg.1.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have hu0 : ContMDiffOn 𝓘(ℝ, PlaneCoord) 𝓘(ℝ, I.V) ∞
      (fun z => g.u 0 (g.c.pos 0 i z)) (disk 2) :=
    (hg.2.2.2.2.1.2.2 0 hp0).1.comp_contMDiffOn ((hg.2.1.2 0 hp0).2.2.2.1 i).1
  have hfr_sm : ContMDiffOn 𝓘(ℝ, PlaneCoord × I.R) 𝓘(ℝ, I.V).tangent ∞
      (fun t : PlaneCoord × I.R =>
        (⟨g.u 0 (g.c.pos 0 i t.1), (g.frame i t.1).symm t.2⟩ : I.TX))
      (disk 2 ×ˢ univ) := hg.2.2.2.2.1.2.1 i
  have hpt_sm : ContMDiffOn (𝓘(ℝ, I.V).tangent.prod 𝓘(ℝ, I.V)) 𝓘(ℝ, I.V).tangent ∞
      (fun t : I.TX × I.X => (⟨t.2, g.tube.pt t.1.1 t.2 t.1.2⟩ : I.TX))
      {t | (t.1.1, t.2) ∈ g.tube.target} := hg.2.2.2.1.2.2.2.2.1
  have hTt : IsOpen g.tube.target := hg.2.2.2.1.2.1
  intro z₀ hz₀
  set x₀ : I.X := g.u 0 (g.c.pos 0 i z₀)
  have hdiag : (x₀, x₀) ∈ g.tube.target := by
    have h1 := (hg.2.2.2.1.2.2.2.2.2.2.1 ⟨x₀, 0⟩ (hg.2.2.2.1.2.2.2.2.2.1 x₀).1).1
    simpa [(hg.2.2.2.1.2.2.2.2.2.1 x₀).2.1] using h1
  have hu0_at : ContMDiffAt 𝓘(ℝ, PlaneCoord) 𝓘(ℝ, I.V) ∞
      (fun z => g.u 0 (g.c.pos 0 i z)) z₀ := hu0.contMDiffAt (Metric.isOpen_ball.mem_nhds hz₀)
  have hmem_tgt : ∀ᶠ z in 𝓝 z₀, (g.u 0 (g.c.pos 0 i z), x₀) ∈ g.tube.target := by
    have hcont : ContinuousAt (fun z => (g.u 0 (g.c.pos 0 i z), x₀)) z₀ :=
      hu0_at.continuousAt.prod continuousAt_const
    exact hcont.preimage_mem_nhds (hTt.mem_nhds hdiag)
  obtain ⟨U, hU_sub, hU_open, hz₀U⟩ := mem_nhds_iff.mp
    (Filter.inter_mem (Metric.isOpen_ball.mem_nhds hz₀) hmem_tgt)
  let vVec : G.UnitFrame (I := I) → PlaneCoord → I.V := fun k z =>
    g.tube.pt (g.u 0 (g.c.pos 0 i z)) x₀ ((g.frame i z).symm (Pi.single k 1))
  have hvVec_cd : ∀ k, ContDiffAt ℝ ∞ (vVec k) z₀ := by
    intro k
    have hsec : ContMDiffOn 𝓘(ℝ, PlaneCoord) 𝓘(ℝ, I.V).tangent ∞
        (fun z => (⟨g.u 0 (g.c.pos 0 i z), (g.frame i z).symm (Pi.single k 1)⟩ : I.TX)) U := by
      have hpair : ContMDiffOn 𝓘(ℝ, PlaneCoord) 𝓘(ℝ, PlaneCoord × I.R) ∞
          (fun z => (z, (Pi.single k 1 : I.R))) U :=
        contMDiffOn_iff_contDiffOn.mpr (contDiffOn_id.prod contDiffOn_const)
      exact hfr_sm.comp hpair (fun z hz => ⟨(hU_sub hz).1, trivial⟩)
    have htr : ContMDiffOn 𝓘(ℝ, PlaneCoord) 𝓘(ℝ, I.V).tangent ∞
        (fun z => (⟨x₀, vVec k z⟩ : I.TX)) U :=
      hpt_sm.comp (hsec.prod_mk contMDiffOn_const) (fun z hz => (hU_sub hz).2)
    exact contMDiffAt_iff_contDiffAt.mp
      ((fibre_iff x₀ (vVec k) z₀).mp (htr.contMDiffAt (hU_open.mem_nhds hz₀U)))
  let M : PlaneCoord → Matrix (G.UnitFrame (I := I)) (G.UnitFrame (I := I)) ℝ :=
    fun z r' k => g.frame i z₀ (vVec k z) r'
  have hM_cd : ∀ r' k, ContDiffAt ℝ ∞ (fun z => M z r' k) z₀ := fun r' k =>
    (contDiffAt_pi.mp
      ((g.frame i z₀).toContinuousLinearMap.contDiff.contDiffAt.comp z₀ (hvVec_cd k))) r'
  have hM_z0 : M z₀ = 1 := by
    ext r' k
    dsimp only [M, vVec]
    change g.frame i z₀ (g.tube.pt x₀ x₀ ((g.frame i z₀).symm (Pi.single k 1))) r' = _
    rw [(hg.2.2.2.1.2.2.2.2.2.1 x₀).2.2.2]
    simp [LinearEquiv.apply_symm_apply, Matrix.one_apply, Pi.single_apply, eq_comm]
  have hfinset_prod : ∀ (s : Finset (G.UnitFrame (I := I))) (F : G.UnitFrame (I := I) → PlaneCoord → ℝ),
      (∀ a ∈ s, ContDiffAt ℝ ∞ (F a) z₀) → ContDiffAt ℝ ∞ (fun z => ∏ a ∈ s, F a z) z₀ := by
    intro s F hF
    classical
    induction s using Finset.induction_on with
    | empty => simpa using (contDiffAt_const (c := (1 : ℝ)))
    | @insert a s ha ih =>
      have h1 : (fun z => ∏ b ∈ insert a s, F b z) = fun z => F a z * ∏ b ∈ s, F b z := by
        ext z; exact Finset.prod_insert ha
      rw [h1]
      exact (hF a (Finset.mem_insert_self a s)).mul
        (ih fun b hb => hF b (Finset.mem_insert_of_mem hb))
  have hdet_cd : ContDiffAt ℝ ∞ (fun z => (M z).det) z₀ := by
    have hsum : (fun z => (M z).det) =
        fun z => ∑ σ : Equiv.Perm (G.UnitFrame (I := I)),
          ((Equiv.Perm.sign σ : ℤ) : ℝ) * ∏ k, M z (σ k) k := by
      ext z; simp [Matrix.det_apply, Units.smul_def, zsmul_eq_mul]
    rw [hsum]
    exact ContDiffAt.sum fun σ _ =>
      contDiffAt_const.mul (hfinset_prod Finset.univ (fun k z => M z (σ k) k) fun k _ => hM_cd (σ k) k)
  have hdet_z0 : (M z₀).det ≠ 0 := by rw [hM_z0, Matrix.det_one]; norm_num
  have hadj_cd : ∀ r' k, ContDiffAt ℝ ∞ (fun z => (M z).adjugate r' k) z₀ := by
    intro r' k
    have hsum : (fun z => (M z).adjugate r' k) =
        fun z => ∑ σ : Equiv.Perm (G.UnitFrame (I := I)),
          ((Equiv.Perm.sign σ : ℤ) : ℝ) * ∏ j, Matrix.updateRow (M z) k (Pi.single r' 1) (σ j) j := by
      ext z; simp [Matrix.adjugate_apply, Matrix.det_apply, Units.smul_def, zsmul_eq_mul]
    rw [hsum]
    refine ContDiffAt.sum fun σ _ =>
      contDiffAt_const.mul (hfinset_prod Finset.univ
        (fun j z => Matrix.updateRow (M z) k (Pi.single r' 1) (σ j) j) fun j _ => ?_)
    by_cases h : σ j = k
    · simp only [Matrix.updateRow_apply, h, ↓reduceIte]; exact contDiffAt_const
    · simp only [Matrix.updateRow_apply, h, ↓reduceIte]; exact hM_cd (σ j) j
  let Jx₀ : I.V →L[ℝ] I.V := I.J.ac.endo x₀
  let wVec : PlaneCoord → I.R := fun z => g.frame i z₀ (Jx₀ (vVec c z))
  have hwVec_cd : ∀ k, ContDiffAt ℝ ∞ (fun z => wVec z k) z₀ := fun k =>
    (contDiffAt_pi.mp
      (((g.frame i z₀).toContinuousLinearMap.comp Jx₀).contDiff.contDiffAt.comp z₀
        (hvVec_cd c))) k
  have hrhs_cd : ContDiffAt ℝ ∞
      (fun z => (M z).det⁻¹ * ∑ k, (M z).adjugate r k * wVec z k) z₀ :=
    (hdet_cd.inv hdet_z0).mul (ContDiffAt.sum fun k _ => (hadj_cd r k).mul (hwVec_cd k))
  refine (hrhs_cd.congr_of_eventuallyEq ?_).contDiffWithinAt
  have hdet_ne : ∀ᶠ z in 𝓝 z₀, (M z).det ≠ 0 :=
    hdet_cd.continuousAt.eventually_ne hdet_z0
  filter_upwards [hmem_tgt, hdet_ne] with z htz hdz
  have hmul : (M z).mulVec (fun k => coreFrameJ g i z c k) = wVec z := by
    have hsum_v : ∑ k : G.UnitFrame (I := I), coreFrameJ g i z c k • vVec k z =
        g.tube.pt (g.u 0 (g.c.pos 0 i z)) x₀
          ((g.frame i z).symm (fun k => coreFrameJ g i z c k)) := by
      dsimp only [vVec]
      simp_rw [← _root_.map_smul]
      rw [← map_sum, ← map_sum]
      congr 2; ext k; simp [Finset.sum_apply, Pi.single_apply]
    have hcomm := ((hg.2.2.2.1.2.2.2.2.2.2.2 _ _ htz).2.2.2
      ((g.frame i z).symm (Pi.single c 1))).2
    have hcore_eq : (fun k => coreFrameJ g i z c k) =
        g.frame i z (I.J.ac.endo (g.u 0 (g.c.pos 0 i z)) ((g.frame i z).symm (Pi.single c 1))) := rfl
    ext r'
    simp only [Matrix.mulVec, dotProduct, M, wVec]
    have h1 : ∑ k, g.frame i z₀ (vVec k z) r' * coreFrameJ g i z c k =
        g.frame i z₀ (∑ k, coreFrameJ g i z c k • vVec k z) r' := by
      rw [map_sum, Finset.sum_apply]
      refine Finset.sum_congr rfl fun k _ => ?_
      rw [_root_.map_smul, Pi.smul_apply, smul_eq_mul, mul_comm]
    rw [h1, hsum_v, hcore_eq, LinearEquiv.symm_apply_apply, hcomm]; rfl
  have hinv_eq : (M z).det⁻¹ • (M z).adjugate * M z = 1 := by
    rw [Matrix.smul_mul, Matrix.adjugate_mul, smul_smul, inv_mul_cancel₀ hdz, one_smul]
  have hvec := congrArg (fun A => A.mulVec (fun k => coreFrameJ g i z c k)) hinv_eq
  dsimp only at hvec
  rw [Matrix.one_mulVec, ← Matrix.mulVec_mulVec, hmul] at hvec
  have hr_eq := congrFun hvec r
  simpa [Matrix.mulVec, dotProduct, Matrix.smul_apply, smul_eq_mul, Finset.mul_sum, mul_assoc] using hr_eq.symm

theorem contDiffOn_coreBackMat (hg : g.Good) (i : Fin g.c.m)
    (r c : Fin 2 × G.UnitFrame (I := I)) :
    ContDiffOn ℝ ∞ (fun z => coreBackMat g i z r c) (disk 2) := by
  unfold coreBackMat
  have hJ0 : ContDiffOn ℝ ∞ (fun z => coreJ0 g i z r.1 c.1) (disk 2) :=
    (ContinuousLinearMap.contDiff (EuclideanSpace.proj (𝕜 := ℝ) c.1)).comp_contDiffOn
      (contDiffOn_coreJ0 g hg i r.1)
  exact contDiffOn_const.add ((contDiffOn_const.mul hJ0).mul (contDiffOn_coreFrameJ g hg i c.2 r.2))

end CoreSmooth

end ImplicitAtlas.Impl.Full.GW.AtlasRegularity.GeometricFamily.TwoPaths.Back
