import ImplicitAtlas.Impl.Full.GW.AtlasRegularity.GeometricFamily.TwoPaths.NeckDefect.Linearization.FieldReg
import ImplicitAtlas.Impl.Full.GW.AtlasRegularity.GeometricFamily.TwoPaths.NeckDefect.Linearization.NodeMap
import ImplicitAtlas.Impl.Full.GW.AtlasRegularity.GeometricFamily.Residual.Zero.Neck

/-! Reading `ResidueAt` into cylinder coordinates and differentiating at `s = 0`. -/

set_option maxHeartbeats 1500000

noncomputable section
open scoped Manifold ContDiff Topology
open ImplicitAtlas.Full ImplicitAtlas.Full.GW ImplicitAtlas.Full.GW.Vertical
open ImplicitAtlas.Full.GW.AtlasRegularityStages ImplicitAtlas.Full.GW.AtlasFamily
open ImplicitAtlas.Full.GW.AtlasFamilyNeck
open ImplicitAtlas.Impl.Full.GW.AtlasRegularity.GeometricFamily.Fibres.Insert
open ImplicitAtlas.Impl.Full.GW.AtlasRegularity.GeometricFamily.Residual.Zero.Neck
open ImplicitAtlas.Impl.Full.GW.AtlasRegularity.GeometricFamily.Residual.Zero.NeckGeom
open Set Filter AN EL DM

namespace ImplicitAtlas.Impl.Full.GW.AtlasRegularity.GeometricFamily.TwoPaths.NeckDefect.Linearization

variable {I : Context} {g : G I}

local instance vfin_cyl (I : Context) : FiniteDimensional ℝ I.V := I.J.ac.finite
local instance xmfd_cyl (I : Context) : IsManifold 𝓘(ℝ, I.V) ∞ I.X := I.J.ac.manifold

/-- A local differentiable inverse for `g.c.cyl p j b` near any point of `wide (p.1 j)`. -/
theorem exists_cyl_inverse (hg : g.Good) {p : g.D.P} (hp : p ∈ g.D.Ω)
    (j : Fin g.D.N) (b : Bool) {y : PlaneCoord} (hy : y ∈ wide (p.1 j)) :
    ∃ ψ : g.D.Riem p → PlaneCoord,
      MDifferentiableAt 𝓘(ℝ, ℂ) 𝓘(ℝ, PlaneCoord) ψ (g.c.cyl p j b y) ∧
      ψ (g.c.cyl p j b y) = y ∧
      ∀ᶠ x in 𝓝 (g.c.cyl p j b y), g.c.cyl p j b (ψ x) = x := by
  let z₀ := g.c.cyl p j b y
  let φ := extChartAt 𝓘(ℝ, ℂ) z₀
  have hsm : ContMDiffOn 𝓘(ℝ, PlaneCoord) 𝓘(ℝ, ℂ) ∞ (g.c.cyl p j b) (wide (p.1 j)) :=
    (((hg.2.2.1.2 p hp).2.2 j).2.2.2 b).1
  have hcdm : ContMDiffAt 𝓘(ℝ, PlaneCoord) 𝓘(ℝ, ℂ) ∞ (g.c.cyl p j b) y :=
    hsm.contMDiffAt ((wide_open (p.1 j)).mem_nhds hy)
  have hbij : Function.Bijective (mfderiv 𝓘(ℝ, PlaneCoord) 𝓘(ℝ, ℂ) (g.c.cyl p j b) y) :=
    ((((hg.2.2.1.2 p hp).2.2 j).2.2.2 b).2 y hy).2.2.1
  have hG_cd : ContDiffAt ℝ ∞ (φ ∘ g.c.cyl p j b) y := by
    have h := (contMDiffAt_iff.mp hcdm).2
    simpa [Function.comp_def, φ] using h
  have hG_strict : HasStrictFDerivAt (φ ∘ g.c.cyl p j b)
      (fderiv ℝ (φ ∘ g.c.cyl p j b) y) y :=
    (hG_cd.hasStrictFDerivAt (by simp))
  have hfderiv_eq : fderiv ℝ (φ ∘ g.c.cyl p j b) y =
      mfderiv 𝓘(ℝ, PlaneCoord) 𝓘(ℝ, ℂ) (g.c.cyl p j b) y := by
    have hmd := hcdm.mdifferentiableAt (by simp)
    have hfd : HasFDerivAt (φ ∘ g.c.cyl p j b)
        (mfderiv 𝓘(ℝ, PlaneCoord) 𝓘(ℝ, ℂ) (g.c.cyl p j b) y) y := by
      simpa [writtenInExtChartAt, Function.comp_def, φ, hasFDerivWithinAt_univ] using
        hmd.hasMFDerivAt.2
    exact hfd.fderiv
  let L0 : PlaneCoord →L[ℝ] ℂ := mfderiv 𝓘(ℝ, PlaneCoord) 𝓘(ℝ, ℂ) (g.c.cyl p j b) y
  let e0 : PlaneCoord ≃ₗ[ℝ] ℂ := LinearEquiv.ofBijective L0.toLinearMap hbij
  let e : PlaneCoord ≃L[ℝ] ℂ :=
    { e0 with
      continuous_toFun := L0.continuous
      continuous_invFun := e0.symm.toLinearMap.continuous_of_finiteDimensional }
  have he : (e : PlaneCoord →L[ℝ] ℂ) = fderiv ℝ (φ ∘ g.c.cyl p j b) y := by
    rw [hfderiv_eq]; ext v; rfl
  have hstrict_e : HasStrictFDerivAt (φ ∘ g.c.cyl p j b) (e : PlaneCoord →L[ℝ] ℂ) y :=
    he ▸ hG_strict
  let invG : ℂ → PlaneCoord := hstrict_e.localInverse (φ ∘ g.c.cyl p j b) e y
  let ψ : g.D.Riem p → PlaneCoord := invG ∘ φ
  have hinv_diff : DifferentiableAt ℝ invG (φ z₀) :=
    hstrict_e.to_localInverse.differentiableAt
  have hinv_y : invG (φ z₀) = y := hstrict_e.localInverse_apply_image
  have hψ_mdiff : MDifferentiableAt 𝓘(ℝ, ℂ) 𝓘(ℝ, PlaneCoord) ψ z₀ := by
    rw [mdifferentiableAt_iff]
    refine ⟨?_, ?_⟩
    · exact hinv_diff.continuousAt.comp (continuousAt_extChartAt (I := 𝓘(ℝ, ℂ)) z₀)
    · have hev : writtenInExtChartAt 𝓘(ℝ, ℂ) 𝓘(ℝ, PlaneCoord) z₀ ψ =ᶠ[𝓝 (φ z₀)] invG := by
        filter_upwards [extChartAt_target_mem_nhds (I := 𝓘(ℝ, ℂ)) z₀] with w hw
        simp only [writtenInExtChartAt, Function.comp_apply, ψ, φ, extChartAt_model_space_eq_id,
          PartialEquiv.refl_coe, id_eq]
        rw [φ.right_inv hw]
      exact (hinv_diff.congr_of_eventuallyEq hev).differentiableWithinAt
  refine ⟨ψ, hψ_mdiff, hinv_y, ?_⟩
  have hright : ∀ᶠ w in 𝓝 (φ z₀), φ (g.c.cyl p j b (invG w)) = w :=
    hstrict_e.eventually_right_inverse
  have hsrc1 : ∀ᶠ x in 𝓝 z₀, x ∈ φ.source := extChartAt_source_mem_nhds (I := 𝓘(ℝ, ℂ)) z₀
  have hcont_φ : ContinuousAt φ z₀ := continuousAt_extChartAt (I := 𝓘(ℝ, ℂ)) z₀
  have hright_x : ∀ᶠ x in 𝓝 z₀, φ (g.c.cyl p j b (ψ x)) = φ x :=
    hcont_φ.eventually hright
  have hsrc2 : ∀ᶠ x in 𝓝 z₀, g.c.cyl p j b (ψ x) ∈ φ.source := by
    have hψz : ψ z₀ = y := hinv_y
    have hcomp_c : ContinuousAt (fun x => g.c.cyl p j b (ψ x)) z₀ := by
      have hc1 : ContinuousAt (g.c.cyl p j b) y := hcdm.continuousAt
      rw [← hψz] at hc1
      exact hc1.comp hψ_mdiff.continuousAt
    have hcyl_z : g.c.cyl p j b (ψ z₀) = z₀ := by simp [hψz, z₀]
    exact hcomp_c.eventually (by dsimp only; rw [hcyl_z]; exact hsrc1)
  filter_upwards [hsrc1, hsrc2, hright_x] with x hx1 hx2 hreq
  exact φ.injOn hx2 hx1 hreq

/-- A map on `g.D.Riem p` is differentiable at `g.c.cyl p j b y` when its cylinder pullback is. -/
theorem mdifferentiableAt_of_cyl (hg : g.Good) {p : g.D.P} (hp : p ∈ g.D.Ω)
    (j : Fin g.D.N) (b : Bool) {y : PlaneCoord} (hy : y ∈ wide (p.1 j))
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {H : Type*} [TopologicalSpace H] {IN : ModelWithCorners ℝ E H}
    {M : Type*} [TopologicalSpace M] [ChartedSpace H M] {f : g.D.Riem p → M}
    (hf : MDifferentiableAt 𝓘(ℝ, PlaneCoord) IN (f ∘ g.c.cyl p j b) y) :
    MDifferentiableAt 𝓘(ℝ, ℂ) IN f (g.c.cyl p j b y) ∧
      ∀ e : PlaneCoord,
        mfderiv 𝓘(ℝ, ℂ) IN f (g.c.cyl p j b y) (g.deriv p (g.c.cyl p j b) y e) =
          mfderiv 𝓘(ℝ, PlaneCoord) IN (f ∘ g.c.cyl p j b) y e := by
  obtain ⟨ψ, hψd, hψy, hψ⟩ := exists_cyl_inverse hg hp j b hy
  have hcomp : MDifferentiableAt 𝓘(ℝ, ℂ) IN ((f ∘ g.c.cyl p j b) ∘ ψ) (g.c.cyl p j b y) := by
    refine MDifferentiableAt.comp (g.c.cyl p j b y) ?_ hψd
    rwa [hψy]
  have hev : f =ᶠ[𝓝 (g.c.cyl p j b y)] (f ∘ g.c.cyl p j b) ∘ ψ := by
    filter_upwards [hψ] with x hx
    simp only [Function.comp_apply, hx]
  have hfd : MDifferentiableAt 𝓘(ℝ, ℂ) IN f (g.c.cyl p j b y) :=
    hcomp.congr_of_eventuallyEq hev
  have hcyl_d : MDifferentiableAt 𝓘(ℝ, PlaneCoord) 𝓘(ℝ, ℂ) (g.c.cyl p j b) y :=
    ((((hg.2.2.1.2 p hp).2.2 j).2.2.2 b).1.contMDiffAt
      ((wide_open (p.1 j)).mem_nhds hy)).mdifferentiableAt (by simp)
  refine ⟨hfd, fun e => ?_⟩
  have h := hfd.hasMFDerivAt.comp y hcyl_d.hasMFDerivAt
  have h' := hasMFDerivAt_unique h hf.hasMFDerivAt
  exact DFunLike.congr_fun h' e

/-- Pointwise linearization formula on `interior (p.1 j)` for any fixed `p ∈ g.D.Ω` and `ξ`. -/
theorem neckForm_linearization (hg : g.Good) (w : W g) {p : g.D.P} (hp : p ∈ g.D.Ω)
    (ξ : (w.f p).X) (j : Fin g.D.N) (b : Bool) {y : PlaneCoord} (hy : y ∈ interior (p.1 j))
    (hres : ∀ᶠ s in 𝓝 (0 : ℝ), w.ResidueAt p (s • ξ) ((w.f p).F (s • ξ)))
    (hder : ∀ v : ℂ,
      HasDerivAt (fun s : ℝ => w.form p ((w.f p).F (s • ξ)) (g.c.cyl p j b y) v)
        (w.form p ((w.f p).D ξ) (g.c.cyl p j b y) v) 0)
    (hf_diff : DifferentiableAt ℝ (g.neckField p (w.fld p ξ) j b) y)
    (hx_diff : DifferentiableAt ℝ (position g p j b) y) :
    g.neckForm p (w.form p ((w.f p).D ξ)) j b y =
      symbol g j (fderiv ℝ (g.neckField p (w.fld p ξ) j b) y) +
        neckR g j (position g p j b y, fderiv ℝ (position g p j b) y)
          (g.neckField p (w.fld p ξ) j b y) := by
  set f := g.neckField p (w.fld p ξ) j b
  set x := position g p j b
  have hwide : y ∈ wide (p.1 j) := interior_subset_wide hy
  have hvalid : valid (p.1 j) (y 1) := interior_subset_valid hy
  have hP := ((hg.2.2.2.2.1.2.2 p hp).2.2.2 j).2 b y hvalid
  have hXdom : x y ∈ expDom g (g.node j) := hP.2.1
  have hu_eq : g.u p (g.c.endPt p j b y) = neckX g j (x y) := hP.1
  have hnode := (hg.2.2.1.2 p hp).2.2 j
  have hN := (hnode.2.2.2 b).2 y hwide
  have hreg : ((g.D.norm p).ν (g.c.cyl p j b y)).val ∈ g.D.reg := hN.2.1
  have hmid : (g.D.norm p).ν (g.c.cyl p j b y) ∈ g.c.middle p 1 := by
    refine (endPt_mem_middle_iff hg hp j b hwide one_le_two).mpr ?_
    have h := (box_mem_ann_exp_neg (a := p.1 j) (b := b) (y := y) (r := 0)).mpr
      ⟨hy.1, hy.2.imp_right (fun h => by linarith)⟩
    rwa [neg_zero, Real.exp_zero] at h
  have hd0 : g.deriv p (g.c.cyl p j b) y (planeDir 0) =
      (2 * Real.pi) • (Complex.I * g.deriv p (g.c.cyl p j b) y (planeDir 1)) := hN.2.2.2.1
  have h2π : (2 * Real.pi : ℝ) ≠ 0 := by positivity
  have hrel : ∀ a : Fin 2, (g.D.norm p).surface.j (g.c.cyl p j b y)
      (g.deriv p (g.c.cyl p j b) y (planeDir a)) =
      g.deriv p (g.c.cyl p j b) y (companionDir a) := by
    rw [Fin.forall_fin_two]
    constructor
    · change Complex.I * g.deriv p (g.c.cyl p j b) y (planeDir 0) =
        mfderiv 𝓘(ℝ, PlaneCoord) 𝓘(ℝ, ℂ) (g.c.cyl p j b) y ((-(2 * Real.pi)) • planeDir 1)
      rw [map_smul, hd0, mul_smul_comm, ← mul_assoc, Complex.I_mul_I,
        neg_one_mul, smul_neg, neg_smul]
      rfl
    · change Complex.I * g.deriv p (g.c.cyl p j b) y (planeDir 1) =
        mfderiv 𝓘(ℝ, PlaneCoord) 𝓘(ℝ, ℂ) (g.c.cyl p j b) y ((2 * Real.pi)⁻¹ • planeDir 0)
      rw [map_smul]
      change Complex.I * g.deriv p (g.c.cyl p j b) y (planeDir 1) =
        (2 * Real.pi)⁻¹ • g.deriv p (g.c.cyl p j b) y (planeDir 0)
      rw [hd0, inv_smul_smul₀ h2π]
  have hsm_tend : Tendsto (fun s : ℝ => ((x y, s • f y) : I.V × I.R)) (𝓝 0) (𝓝 (x y, 0)) := by
    have hc : Continuous (fun s : ℝ => ((x y, s • f y) : I.V × I.R)) :=
      continuous_const.prod_mk (continuous_id.smul continuous_const)
    have ht := hc.tendsto 0
    rwa [zero_smul] at ht
  have hdom_ev : ∀ᶠ s in 𝓝 (0 : ℝ), ((x y, s • f y) : I.V × I.R) ∈ neckDom g j :=
    hsm_tend.eventually ((isOpen_neckDom hg j).mem_nhds (mem_neckDom_zero hg j hXdom))
  -- Identify `tuple p (s • ξ).map ∘ endPt p j b` with `neckH g j (x z, s • f z)` on `interior (p.1 j)`
  have htuple_eq : ∀ (s : ℝ) (z : PlaneCoord), z ∈ interior (p.1 j) →
      (w.tuple p (s • ξ)).map (g.c.endPt p j b z) = neckH g j (x z, s • f z) := by
    intro s z hz
    have hPz := ((hg.2.2.2.2.1.2.2 p hp).2.2.2 j).2 b z (interior_subset_valid hz)
    have htz := (neckX_target hg j hPz.2.1).2
    have hpt_inv := ((hg.2.2.2.1.2.2.2.2.2.2.2 _ _ htz).2.2.2
      (w.fld p ξ (g.c.endPt p j b z))).1
    change g.tube.exp (g.u p (g.c.endPt p j b z)) (w.fld p (s • ξ) (g.c.endPt p j b z)) =
      g.tube.exp (neckX g j (x z))
        (g.tube.pt (g.node j) (neckX g j (x z)) ((g.nodeFrame j).symm (s • f z)))
    have hfld_smul : w.fld p (s • ξ) (g.c.endPt p j b z) = s • w.fld p ξ (g.c.endPt p j b z) := by
      rw [map_smul]; rfl
    rw [hfld_smul, hPz.1, map_smul, map_smul]
    congr 2
    change w.fld p ξ (g.c.endPt p j b z) =
      g.tube.pt (g.node j) (neckX g j (x z))
        ((g.nodeFrame j).symm (g.nodeFrame j (g.tube.pt (g.u p (g.c.endPt p j b z)) (g.node j)
          (w.fld p ξ (g.c.endPt p j b z)))))
    rw [LinearEquiv.symm_apply_apply, hPz.1]
    exact hpt_inv.symm
  -- Express `g.neckForm p (w.form p ((w.f p).F (s • ξ))) j b y` for `s` near `0`
  let K : Fin 2 → ℝ → I.R := fun a s =>
    (1 / 2 : ℝ) •
      (neckU g j (x y, s • f y) (fderiv ℝ x y (planeDir a), s • fderiv ℝ f y (planeDir a)) +
        neckJ g j (neckU g j (x y, s • f y)
          (fderiv ℝ x y (companionDir a), s • fderiv ℝ f y (companionDir a))))
  have heq_K : ∀ a : Fin 2,
      (fun s : ℝ => g.anchored p j b y
        (w.form p ((w.f p).F (s • ξ)) (g.c.cyl p j b y)
          (g.deriv p (g.c.cyl p j b) y (planeDir a)))) =ᶠ[𝓝 0] K a := by
    intro a
    filter_upwards [hres, hdom_ev] with s hs hsdom
    obtain ⟨hx_reg, _, hform⟩ := hs
    have h1 := hform (g.c.cyl p j b y) hreg (g.deriv p (g.c.cyl p j b) y (planeDir a))
    let Fmap : g.D.Riem p → I.X := fun l => (w.tuple p (s • ξ)).map ((g.D.norm p).ν l)
    have hFev : Fmap ∘ g.c.cyl p j b =ᶠ[𝓝 y] fun z => neckH g j (x z, s • f z) := by
      filter_upwards [(isOpen_interior (p.1 j)).mem_nhds hy] with z hz
      exact htuple_eq s z hz
    have hmk : HasFDerivAt (fun z : PlaneCoord => ((x z, s • f z) : I.V × I.R))
        ((fderiv ℝ x y).prod (s • fderiv ℝ f y)) y :=
      hx_diff.hasFDerivAt.prod (hf_diff.hasFDerivAt.const_smul s)
    have hHd : MDifferentiableAt 𝓘(ℝ, I.V × I.R) 𝓘(ℝ, I.V) (neckH g j) (x y, s • f y) :=
      mdifferentiableAt_neckH hg j hsdom
    have hcomp_d : MDifferentiableAt 𝓘(ℝ, PlaneCoord) 𝓘(ℝ, I.V)
        (fun z => neckH g j (x z, s • f z)) y :=
      hHd.comp y hmk.differentiableAt.mdifferentiableAt
    have hFd : MDifferentiableAt 𝓘(ℝ, PlaneCoord) 𝓘(ℝ, I.V) (Fmap ∘ g.c.cyl p j b) y :=
      hcomp_d.congr_of_eventuallyEq hFev
    have hdu : ∀ e : PlaneCoord,
        mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, I.V) Fmap (g.c.cyl p j b y) (g.deriv p (g.c.cyl p j b) y e) =
          mfderiv 𝓘(ℝ, I.V × I.R) 𝓘(ℝ, I.V) (neckH g j) (x y, s • f y)
            (fderiv ℝ x y e, s • fderiv ℝ f y e) := by
      intro e
      rw [(mdifferentiableAt_of_cyl hg hp j b hwide hFd).2 e, hFev.mfderiv_eq]
      have hc := mfderiv_comp y (g := neckH g j) hHd hmk.differentiableAt.mdifferentiableAt
      rw [mfderiv_eq_fderiv, hmk.fderiv] at hc
      exact DFunLike.congr_fun hc e
    have hHy : (w.tuple p (s • ξ)).map (g.c.endPt p j b y) = neckH g j (x y, s • f y) :=
      htuple_eq s y hy
    have hJ1 := fun v => ((hg.2.2.2.1.2.2.2.2.2.2.2 _ _ (neckH_target hg j hsdom).2).2.2.2 v).2
    have hJ2 := fun v => ((hg.2.2.2.1.2.2.2.2.2.2.2 _ _ (neckX_target hg j hXdom).2).2.2.2 v).2
    have htrans_J : ∀ v : I.V,
        g.nodeFrame j (g.tube.pt (neckX g j (x y)) (g.node j)
          (g.tube.pt (neckH g j (x y, s • f y)) (neckX g j (x y))
            (I.J.ac.endo (neckH g j (x y, s • f y)) v))) =
        neckJ g j (g.nodeFrame j (g.tube.pt (neckX g j (x y)) (g.node j)
          (g.tube.pt (neckH g j (x y, s • f y)) (neckX g j (x y)) v))) := by
      intro v
      rw [hJ1 v, hJ2]
      change g.nodeFrame j (I.J.ac.endo (g.node j) _) =
        g.nodeFrame j (I.J.ac.endo (g.node j) ((g.nodeFrame j).symm (g.nodeFrame j _)))
      rw [LinearEquiv.symm_apply_apply]
    have hlam0 := pullback_zero hg hp hmid
      (e := (w.tuple p (s • ξ)).param)
      (t := fun i => (w.pts p (s • ξ) i).val)
      (ht := fun i => ⟨hx_reg i, (w.pts p (s • ξ) i).property⟩)
      (x := (w.tuple p (s • ξ)).map (g.c.endPt p j b y))
      (v := g.deriv p (g.c.cyl p j b) y (planeDir a))
    rw [h1]
    unfold G.anchored
    rw [ImplicitAtlas.Impl.Full.AN.LocalEquations.gwResidual_apply, hlam0, add_zero, hrel a,
      hdu (planeDir a), hdu (companionDir a), hHy, hu_eq, map_smul, map_smul, map_add, map_add,
      map_smul, map_add, htrans_J]
    rfl
  -- Differentiate `K a` at `s = 0`
  have hK_deriv : ∀ a : Fin 2, HasDerivAt (K a)
      ((1 / 2 : ℝ) •
        ((fderiv ℝ f y (planeDir a) + neckA g j (x y) (fderiv ℝ x y (planeDir a)) (f y)) +
          neckJ g j (fderiv ℝ f y (companionDir a) +
            neckA g j (x y) (fderiv ℝ x y (companionDir a)) (f y)))) 0 := by
    intro a
    have hpart : ∀ e : PlaneCoord,
        HasDerivAt (fun s : ℝ =>
          neckU g j (x y, s • f y) (fderiv ℝ x y e, s • fderiv ℝ f y e))
          (fderiv ℝ f y e + neckA g j (x y) (fderiv ℝ x y e) (f y)) 0 := by
      intro e
      have hsplit : (fun s : ℝ =>
            neckU g j (x y, s • f y) (fderiv ℝ x y e, s • fderiv ℝ f y e)) =
          fun s : ℝ => neckU g j (x y, s • f y) (fderiv ℝ x y e, 0) +
            s • neckU g j (x y, s • f y) (0, fderiv ℝ f y e) := by
        funext s; exact neckU_split g j _ _ _ _
      rw [hsplit]
      have hU_diff1 : DifferentiableAt ℝ (fun z : I.R => neckU g j (x y, z) (fderiv ℝ x y e, 0)) 0 := by
        have hcd := (contDiffOn_neckU hg j).contDiffAt (x := ((x y, 0), (fderiv ℝ x y e, 0)))
          (((isOpen_neckDom hg j).prod isOpen_univ).mem_nhds ⟨mem_neckDom_zero hg j hXdom, mem_univ _⟩)
        have hd : DifferentiableAt ℝ (fun q : (I.V × I.R) × (I.V × I.R) => neckU g j q.1 q.2)
            ((x y, 0), (fderiv ℝ x y e, 0)) := hcd.differentiableAt (by simp)
        have harg : DifferentiableAt ℝ
            (fun z : I.R => (((x y, z), (fderiv ℝ x y e, (0 : I.R))) : (I.V × I.R) × (I.V × I.R))) 0 :=
          ((differentiableAt_const (x y)).prod differentiableAt_id).prod (differentiableAt_const _)
        change DifferentiableAt ℝ ((fun q : (I.V × I.R) × (I.V × I.R) => neckU g j q.1 q.2) ∘
          (fun z : I.R => ((x y, z), (fderiv ℝ x y e, (0 : I.R))))) 0
        exact hd.comp (0 : I.R) harg
      have hd1 : HasDerivAt (fun s : ℝ => neckU g j (x y, s • f y) (fderiv ℝ x y e, 0))
          (neckA g j (x y) (fderiv ℝ x y e) (f y)) 0 := by
        have hs : HasDerivAt (fun s : ℝ => s • f y) (f y) 0 := by
          simpa using (hasDerivAt_id (0 : ℝ)).smul_const (f y)
        have hU' : HasFDerivAt (fun z : I.R => neckU g j (x y, z) (fderiv ℝ x y e, 0))
            (neckA g j (x y) (fderiv ℝ x y e)) ((0 : ℝ) • f y) := by
          rw [zero_smul]; exact hU_diff1.hasFDerivAt
        exact hU'.comp_hasDerivAt 0 hs
      have hU_cont2 : ContinuousAt (fun s : ℝ => neckU g j (x y, s • f y) (0, fderiv ℝ f y e)) 0 := by
        have hcd := (contDiffOn_neckU hg j).contDiffAt (x := ((x y, 0), (0, fderiv ℝ f y e)))
          (((isOpen_neckDom hg j).prod isOpen_univ).mem_nhds ⟨mem_neckDom_zero hg j hXdom, mem_univ _⟩)
        have hc1 : ContinuousAt (fun q : (I.V × I.R) × (I.V × I.R) => neckU g j q.1 q.2)
            ((x y, (0 : ℝ) • f y), ((0 : I.V), fderiv ℝ f y e)) := by
          rw [zero_smul]; exact hcd.continuousAt
        have hc2 : ContinuousAt (fun s : ℝ => (((x y, s • f y), ((0 : I.V), fderiv ℝ f y e)) :
            (I.V × I.R) × (I.V × I.R))) 0 :=
          ((continuous_const.prod_mk (continuous_id.smul continuous_const)).prod_mk
            continuous_const).continuousAt
        exact ContinuousAt.comp
          (f := fun s : ℝ => (((x y, s • f y), ((0 : I.V), fderiv ℝ f y e)) : (I.V × I.R) × (I.V × I.R)))
          (g := fun q : (I.V × I.R) × (I.V × I.R) => neckU g j q.1 q.2) hc1 hc2
      have hd2 : HasDerivAt (fun s : ℝ => s • neckU g j (x y, s • f y) (0, fderiv ℝ f y e))
          (fderiv ℝ f y e) 0 := by
        rw [hasDerivAt_iff_tendsto_slope_zero]
        have hslope : (fun t : ℝ => t⁻¹ • ((0 + t) • neckU g j (x y, (0 + t) • f y) (0, fderiv ℝ f y e) -
            (0 : ℝ) • neckU g j (x y, (0 : ℝ) • f y) (0, fderiv ℝ f y e))) =ᶠ[𝓝[≠] 0]
            fun t : ℝ => neckU g j (x y, t • f y) (0, fderiv ℝ f y e) := by
          filter_upwards [self_mem_nhdsWithin] with t ht
          rw [zero_add, zero_smul, sub_zero, inv_smul_smul₀ ht]
        have htend : Tendsto (fun t : ℝ => neckU g j (x y, t • f y) (0, fderiv ℝ f y e))
            (𝓝[≠] 0) (𝓝 (fderiv ℝ f y e)) := by
          have h1 := hU_cont2.tendsto.mono_left (nhdsWithin_le_nhds (s := {(0 : ℝ)}ᶜ))
          have hval : neckU g j (x y, (0 : ℝ) • f y) (0, fderiv ℝ f y e) = fderiv ℝ f y e := by
            rw [zero_smul, neckU_vertical_zero hg j hXdom]
          rwa [hval] at h1
        exact htend.congr' hslope.symm
      rw [add_comm]; exact hd1.add hd2
    exact ((hpart (planeDir a)).add ((neckJ g j).hasFDerivAt.comp_hasDerivAt 0
      (hpart (companionDir a)))).const_smul (1 / 2 : ℝ)
  ext ⟨a, i⟩
  have hLHS_deriv : HasDerivAt (fun s : ℝ => g.anchored p j b y
      (w.form p ((w.f p).F (s • ξ)) (g.c.cyl p j b y) (g.deriv p (g.c.cyl p j b) y (planeDir a))))
      (g.anchored p j b y (w.form p ((w.f p).D ξ) (g.c.cyl p j b y)
        (g.deriv p (g.c.cyl p j b) y (planeDir a)))) 0 :=
    (anchCLM g p j b y).hasFDerivAt.comp_hasDerivAt 0
      (hder (g.deriv p (g.c.cyl p j b) y (planeDir a)))
  have heq_val := (hLHS_deriv.congr_of_eventuallyEq (heq_K a).symm).unique (hK_deriv a)
  have hneckJ : ∀ v : I.R, neckJ g j v = g.nodeFrame j (I.J.ac.endo (g.node j) ((g.nodeFrame j).symm v)) :=
    fun _ => rfl
  show (g.anchored p j b y (w.form p ((w.f p).D ξ) (g.c.cyl p j b y)
      (g.deriv p (g.c.cyl p j b) y (planeDir a)))) i =
    symbol g j (fderiv ℝ f y) (a, i) + neckR g j (x y, fderiv ℝ x y) (f y) (a, i)
  rw [heq_val]
  simp only [symbol, neckR_apply, companionDir, hneckJ, Pi.smul_apply, Pi.add_apply, smul_eq_mul, map_add]
  ring

end ImplicitAtlas.Impl.Full.GW.AtlasRegularity.GeometricFamily.TwoPaths.NeckDefect.Linearization
