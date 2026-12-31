import ImplicitAtlas.Impl.Full.GW.AtlasRegularity.GeometricFamily.Residual.Lin.Neck.BandDecay.Small
import ImplicitAtlas.Impl.Full.GW.AtlasRegularity.GeometricFamily.Residual.Zero.NeckBound
import ImplicitAtlas.Impl.Full.GW.AtlasRegularity.GeometricFamily.Residual.Diff.Pointwise.TangentLift

/-!
Matching the linearized residual `g.neckForm p (kernelDefect w p x) j true` on both
transition bands (`0 < y 1 < 5S - 1` and `S + 1 < y 1 < 6S`) with the smooth shifted
model `Lb` from `BandDecay.Small`.
-/

noncomputable section

set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxRecDepth 4000

open scoped Manifold ContDiff Topology
open Set Filter MeasureTheory
open ImplicitAtlas.Full ImplicitAtlas.Full.GW ImplicitAtlas.Full.GW.Vertical
open ImplicitAtlas.Full.GW.AtlasRegularityStages
open ImplicitAtlas.Full.GW.AtlasFamily ImplicitAtlas.Full.GW.AtlasFamilyResidual
open ImplicitAtlas.Full.GW.AtlasFamilyLinearNeck ImplicitAtlas.Full.GW.AtlasFamilyLinearNeckV2
open ImplicitAtlas.Full.AN ImplicitAtlas.Full.EL ImplicitAtlas.Full.DM
open ImplicitAtlas.Impl.Full.GW.AtlasRegularity.GeometricFamily.Residual.Lin.Core
open ImplicitAtlas.Impl.Full.GW.AtlasRegularity.GeometricFamily.Residual.Diff.Pointwise
open ImplicitAtlas.Impl.Full.GW.AtlasRegularity.GeometricFamily.Residual.Zero.NeckGeom
open ImplicitAtlas.Impl.Full.GW.AtlasRegularity.GeometricFamily.Residual.Zero.Neck
open ImplicitAtlas.Impl.Full.GW.AtlasRegularity.GeometricFamily.Residual.Zero.NeckBound
open ImplicitAtlas.Impl.Full.GW.AtlasRegularity.GeometricFamily.Residual.Zero.Analytic
open ImplicitAtlas.Impl.Full.GW.AtlasRegularity.GeometricFamily.Plumbing
open ImplicitAtlas.Impl.Full.GW.AtlasRegularity.GeometricFamily.Fibres.Insert
open ImplicitAtlas.Impl.Full.GW.AtlasRegularity.GeometricFamily.Residual.Lin.Neck.BandDecay.Model
open ImplicitAtlas.Impl.Full.GW.AtlasRegularity.GeometricFamily.Residual.Lin.Neck.BandDecay.Small

namespace ImplicitAtlas.Impl.Full.GW.AtlasRegularity.GeometricFamily.Residual.Lin.Neck.BandDecay.Match

variable {I : Context} {g : G I} {w : W g}

/-! ### 1. General nonlinear neck form formula at arbitrary `ξ` -/

theorem neck_eq_at (hg : g.Good) {p : g.D.P} (hp : p ∈ g.D.Ω)
    {ξ : (w.f p).X} (hr : w.ResidueAt p ξ ((w.f p).F ξ))
    (j : Fin g.D.N) (b : Bool) {y : PlaneCoord}
    (hy : 0 < y 1) (hy' : p.1 j = 0 ∨ y 1 < 6 * length (p.1 j))
    {u0 : I.V} (hu0 : g.u p (g.c.endPt p j b y) = g.tube.exp (g.node j) u0)
    {V : PlaneCoord → I.V}
    (hV : (fun y' => (w.tuple p ξ).map (g.c.endPt p j b y')) =ᶠ[𝓝 y]
      fun y' => g.tube.exp (g.node j) (V y'))
    (hVd : DifferentiableAt ℝ V y) (hVm : V y ∈ expDom g (g.node j))
    (a : Fin 2) (i : Fin (Module.finrank ℝ I.V)) :
    g.neckForm p (w.form p ((w.f p).F ξ)) j b y (a, i) =
      nform2 g j (cst a) i (u0, V y, fderiv ℝ V y (planeDir a), fderiv ℝ V y (planeDir (1 - a))) := by
  letI := I.J.ac.manifold
  have hwide : y ∈ wide (p.1 j) := ⟨by linarith, hy'.imp id (fun h => by linarith)⟩
  have hnode := (hg.2.2.1.2 p hp).2.2 j
  have hN := (hnode.2.2.2 b).2 y hwide
  have hsm := (hnode.2.2.2 b).1
  have hcyl : MDifferentiableAt 𝓘(ℝ, PlaneCoord) 𝓘(ℝ, ℂ) (g.c.cyl p j b) y :=
    (hsm.contMDiffAt ((wide_open _).mem_nhds hwide)).mdifferentiableAt (by exact_mod_cast le_top)
  have hreg : ((g.D.norm p).ν (g.c.cyl p j b y)).val ∈ g.D.reg := hN.2.1
  have hd0 : g.deriv p (g.c.cyl p j b) y (planeDir 0) =
      (2 * Real.pi) • (Complex.I * g.deriv p (g.c.cyl p j b) y (planeDir 1)) := hN.2.2.2.1
  have h2π : (2 * Real.pi : ℝ) ≠ 0 := by positivity
  have hrel : ∀ a : Fin 2, Complex.I * g.deriv p (g.c.cyl p j b) y (planeDir a) =
      cst a • g.deriv p (g.c.cyl p j b) y (planeDir (1 - a)) := by
    rw [Fin.forall_fin_two]
    constructor
    · show Complex.I * g.deriv p (g.c.cyl p j b) y (planeDir 0) =
        (-(2 * Real.pi)) • g.deriv p (g.c.cyl p j b) y (planeDir 1)
      rw [hd0, mul_smul_comm, ← mul_assoc, Complex.I_mul_I, neg_one_mul, smul_neg, neg_smul]
    · show Complex.I * g.deriv p (g.c.cyl p j b) y (planeDir 1) =
        (2 * Real.pi)⁻¹ • g.deriv p (g.c.cyl p j b) y (planeDir 0)
      rw [hd0, inv_smul_smul₀ h2π]
  have hmid : g.c.endPt p j b y ∈ g.c.middle p 1 := by
    refine (endPt_mem_middle_iff hg hp j b hwide one_le_two).mpr ?_
    have h := (box_mem_ann_exp_neg (a := p.1 j) (b := b) (y := y) (r := 0)).mpr
      ⟨hy, hy'.imp_right (fun h => by linarith)⟩
    rwa [neg_zero, Real.exp_zero] at h
  have hmid' : (g.D.norm p).ν (g.c.cyl p j b y) ∈ g.c.middle p 1 := hmid
  have hexp : MDifferentiableAt 𝓘(ℝ, I.V) 𝓘(ℝ, I.V) (g.tube.exp (g.node j)) (V y) :=
    ((exp_smooth hg (g.node j)).contMDiffAt
      ((expDom_open hg _).mem_nhds hVm)).mdifferentiableAt (by exact_mod_cast le_top)
  obtain ⟨ψ, hψ_md, hψ_eq, hφψ⟩ :=
    exists_local_inverse_chart (wide_open (p.1 j)) hwide hsm hN.2.2.1
  have hU_md : MDifferentiableAt 𝓘(ℝ, ℂ) 𝓘(ℝ, I.V)
      (fun l => (w.tuple p ξ).map ((g.D.norm p).ν l)) (g.c.cyl p j b y) := by
    have hloc : (fun z => (w.tuple p ξ).map ((g.D.norm p).ν z)) =ᶠ[𝓝 (g.c.cyl p j b y)]
        (fun z => g.tube.exp (g.node j) (V (ψ z))) := by
      have h1 : ∀ᶠ z in 𝓝 (g.c.cyl p j b y),
          (w.tuple p ξ).map (g.c.endPt p j b (ψ z)) = g.tube.exp (g.node j) (V (ψ z)) :=
        hψ_md.continuousAt.eventually (by rwa [hψ_eq])
      filter_upwards [h1, hφψ] with z hz1 hz2
      rwa [Cover.endPt, hz2] at hz1
    have hcomp : MDifferentiableAt 𝓘(ℝ, ℂ) 𝓘(ℝ, I.V)
        (fun z => g.tube.exp (g.node j) (V (ψ z))) (g.c.cyl p j b y) := by
      have h1 : MDifferentiableAt 𝓘(ℝ, PlaneCoord) 𝓘(ℝ, I.V)
          (fun y' => g.tube.exp (g.node j) (V y')) (ψ (g.c.cyl p j b y)) := by
        rw [hψ_eq]
        exact hexp.comp y hVd.mdifferentiableAt
      exact h1.comp (g.c.cyl p j b y) hψ_md
    exact hcomp.congr_of_eventuallyEq hloc
  have hchain : ∀ e : PlaneCoord,
      mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, I.V) (fun l => (w.tuple p ξ).map ((g.D.norm p).ν l)) (g.c.cyl p j b y)
        (g.deriv p (g.c.cyl p j b) y e) =
      mfderiv 𝓘(ℝ, I.V) 𝓘(ℝ, I.V) (g.tube.exp (g.node j)) (V y) (fderiv ℝ V y e) := by
    intro e
    have hc1 := mfderiv_comp y hU_md hcyl
    have hc2 := mfderiv_comp y hexp hVd.mdifferentiableAt
    have h2 : mfderiv 𝓘(ℝ, PlaneCoord) 𝓘(ℝ, I.V)
          ((fun l => (w.tuple p ξ).map ((g.D.norm p).ν l)) ∘ g.c.cyl p j b) y =
        mfderiv 𝓘(ℝ, PlaneCoord) 𝓘(ℝ, I.V) (g.tube.exp (g.node j) ∘ V) y := hV.mfderiv_eq
    rw [hc1, hc2, mfderiv_eq_fderiv] at h2
    exact DFunLike.congr_fun h2 e
  obtain ⟨A, hA⟩ : ∃ A : I.V, A = mfderiv 𝓘(ℝ, I.V) 𝓘(ℝ, I.V) (g.tube.exp (g.node j)) (V y)
      (fderiv ℝ V y (planeDir a)) := ⟨_, rfl⟩
  obtain ⟨B, hB⟩ : ∃ B : I.V, B = mfderiv 𝓘(ℝ, I.V) 𝓘(ℝ, I.V) (g.tube.exp (g.node j)) (V y)
      (fderiv ℝ V y (planeDir (1 - a))) := ⟨_, rfl⟩
  have htx : (w.tuple p ξ).map (g.c.endPt p j b y) = g.tube.exp (g.node j) (V y) := hV.eq_of_nhds
  let E : I.V →L[ℝ] I.V := I.J.ac.endo (g.tube.exp (g.node j) (V y))
  have hj : (g.D.norm p).surface.j (g.c.cyl p j b y)
      (g.deriv p (g.c.cyl p j b) y (planeDir a)) =
      cst a • g.deriv p (g.c.cyl p j b) y (planeDir (1 - a)) := hrel a
  have h3 : mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, I.V) (fun l => (w.tuple p ξ).map ((g.D.norm p).ν l)) (g.c.cyl p j b y)
      ((g.D.norm p).surface.j (g.c.cyl p j b y)
        (g.deriv p (g.c.cyl p j b) y (planeDir a))) = cst a • B := by
    rw [hj, hB, ← hchain]
    exact ContinuousLinearMap.map_smul _ _ _
  obtain ⟨_, _, hform⟩ := hr
  have h1 := hform (g.c.cyl p j b y) hreg (g.deriv p (g.c.cyl p j b) y (planeDir a))
  have hform' : w.form p ((w.f p).F ξ) (g.c.cyl p j b y)
        (g.deriv p (g.c.cyl p j b) y (planeDir a)) =
      g.tube.pt (g.tube.exp (g.node j) (V y)) (g.tube.exp (g.node j) u0)
        ((1/2:ℝ) • (A + cst a • E B)) := by
    try dsimp only at h1
    rw [h1, ImplicitAtlas.Impl.Full.AN.LocalEquations.gwResidual_apply,
      pullback_zero hg hp hmid', add_zero, (hchain _).trans hA.symm, h3, htx, hu0,
      ContinuousLinearMap.map_smul]
    rfl
  have htar1 := (hg.2.2.2.1.2.2.2.2.2.2.1 ⟨g.node j, V y⟩ hVm).1
  have htar2 := (hg.2.2.2.1.2.2.2.2.2.2.2 _ _ htar1).1
  have hJ := fun v => ((hg.2.2.2.1.2.2.2.2.2.2.2 _ _ htar2).2.2.2 v).2
  have hpt_inv := fun v => ((hg.2.2.2.1.2.2.2.2.2.2.2 _ _ htar2).2.2.2 v).1
  have e1 : g.tube.pt (g.tube.exp (g.node j) (V y)) (g.node j) A =
      tubeD g (g.node j) (V y, fderiv ℝ V y (planeDir a)) := by
    rw [hA]; rfl
  have e2 : g.tube.pt (g.tube.exp (g.node j) (V y)) (g.node j) (E B) =
      endoL g j (tubeD g (g.node j) (V y, fderiv ℝ V y (planeDir (1 - a)))) := by
    change g.tube.pt (g.tube.exp (g.node j) (V y)) (g.node j)
      (I.J.ac.endo (g.tube.exp (g.node j) (V y)) B) = _
    rw [hB]
    exact hJ _
  let X : I.V := (1/2:ℝ) • (tubeD g (g.node j) (V y, fderiv ℝ V y (planeDir a)) +
    cst a • endoL g j (tubeD g (g.node j) (V y, fderiv ℝ V y (planeDir (1 - a)))))
  have hX : g.tube.pt (g.node j) (g.tube.exp (g.node j) (V y)) X =
      (1/2:ℝ) • (A + cst a • E B) := by
    have hX0 : X = g.tube.pt (g.tube.exp (g.node j) (V y)) (g.node j)
        ((1/2:ℝ) • (A + cst a • E B)) := by
      simp only [X, ← e1, ← e2, _root_.map_smul, _root_.map_add]
    rw [hX0]
    exact hpt_inv _
  unfold G.neckForm G.anchored nform2 ptLoop frameL
  dsimp only
  rw [hform', hu0, ← hX]
  rfl

/-! ### 2. Matching `w.fld p (w.pre p x)` with `ξb` on left and right windows -/

private lemma endPt_zero_eq_pair (hg : g.Good) (j : Fin g.D.N) (b : Bool)
    {y : PlaneCoord} (hy : 0 < y 1) :
    g.c.endPt 0 j b y = g.c.pair 0 j (AtlasFamilyLinearNeck.inc b (disc y)) := by
  have h0 : (0 : g.D.P) ∈ g.D.Ω := mem_of_mem_nhds (omega_nhds hg)
  have hwide : y ∈ wide ((0 : g.D.P).1 j) := ⟨by linarith, Or.inl rfl⟩
  have h := ((((hg.2.2.1.2 0 h0).2.2 j).2.2.2 b).2 y hwide).1
  have hbox : box ((0 : g.D.P).1 j) b y = AtlasFamilyLinearNeck.inc b (disc y) := by
    cases b <;> simp [box, AtlasFamilyLinearNeck.inc]
  rw [hbox] at h
  exact h

private lemma ptVia_branch_field (hg : g.Good) {x : w.K} (j : Fin g.D.N) (b : Bool)
    {y : PlaneCoord} (hy : 0 < y 1) {U : I.V} :
    ptVia g (g.node j) (branch g j b (disc y), U, fieldBranch g w x j b (disc y)) =
      g.tube.pt (g.tube.exp (g.node j) (branch g j b (disc y))) (g.tube.exp (g.node j) U)
        (w.fld 0 x.val (g.c.endPt 0 j b y)) := by
  have h0 : (0 : g.D.P) ∈ g.D.Ω := mem_of_mem_nhds (omega_nhds hg)
  have hval : valid ((0 : g.D.P).1 j) (y 1) := ⟨hy.le, Or.inl rfl⟩
  have hpr := ((hg.2.2.2.2.1.2.2 0 h0).2.2.2 j).2 b y hval
  have hflat : g.flat 0 j b (y 1, y 0) = branch g j b (disc y) := by
    rw [flat_eq_old_left (g := g) (p := 0) (j := j) (Or.inl rfl),
      old_eq_branch hg j b (by linarith : -1/4 < y 1)]
  have hu0 : g.tube.exp (g.node j) (branch g j b (disc y)) = g.u 0 (g.c.endPt 0 j b y) := by
    rw [← hflat, ← hpr.1]
  have hdom : branch g j b (disc y) ∈ expDom g (g.node j) := by
    rw [← hflat]; exact hpr.2.1
  have htar1 := (hg.2.2.2.1.2.2.2.2.2.2.1 ⟨g.node j, branch g j b (disc y)⟩ hdom).1
  have htar2 := (hg.2.2.2.1.2.2.2.2.2.2.2 _ _ htar1).1
  have hcancel := ((hg.2.2.2.1.2.2.2.2.2.2.2 _ _ htar2).2.2.2
    (w.fld 0 x.val (g.c.endPt 0 j b y))).1
  unfold ptVia fieldBranch
  dsimp only
  rw [← endPt_zero_eq_pair hg j b hy, ← hu0, hcancel]

private lemma exp_neg_mul_disc (S : ℝ) (y : PlaneCoord) :
    ((Real.exp (-S) : ℝ) : ℂ) * disc (y - plane S 0) = disc y := by
  rw [disc_eq_exp, disc_eq_exp]
  have h0 : (y - plane S 0) 0 = y 0 := by simp [plane]
  have h1 : (y - plane S 0) 1 = y 1 - S := by simp [plane]
  rw [h0, h1, Complex.ofReal_exp, ← Complex.exp_add]
  congr 1; push_cast; ring

theorem fld_left (hg : g.Good) {p : g.D.P} (hp : p ∈ g.D.Ω) {x : w.K}
    (hins : w.Insert p true x.val (w.pre p x)) {j : Fin g.D.N} (ha : p.1 j ≠ 0)
    {y : PlaneCoord} (h0 : 0 < y 1) (h5 : y 1 < 5 * length (p.1 j) - 1) :
    w.fld p (w.pre p x) (g.c.endPt p j true y) =
      ξb g w x j true (Real.exp (-length (p.1 j)), y - plane (length (p.1 j)) 0) := by
  set S := length (p.1 j)
  have hS : 4 < S := ((hg.2.2.1.2 p hp).2.2 j).1 ha
  have hval : valid (p.1 j) (y 1) := ⟨h0.le, Or.inr (by linarith)⟩
  have hins_y := (hins.2.2 j).2 true y hval
  simp only [ha, ↓reduceIte] at hins_y
  rw [hins_y]
  have hpy : plane (y 1) (y 0) = y := by ext k; fin_cases k <;> simp [plane]
  have hdisc : ((Real.exp (-S) : ℝ) : ℂ) * disc (y - plane S 0) = disc y := exp_neg_mul_disc S y
  have hvb : vb g j true (Real.exp (-S), y - plane S 0) = Wb g j S true y :=
    (congrFun (Wb_eq_vb g j S true) y).symm
  have hflat : g.flat p j true (y 1, y 0) = Wb g j S true y := by
    rw [flat_window ha true (show (y 1, y 0).1 ≤ 5 * S by dsimp; linarith),
      old_eq_branch hg j true (by linarith : -1/4 < y 1)]
    rfl
  have hold : g.old j true (y 1, y 0) = branch g j true (disc y) :=
    old_eq_branch hg j true (by linarith : -1/4 < y 1)
  have hz1 : (y - plane S 0) 1 = y 1 - S := by simp [plane]
  unfold pregluedBubbleField ξb
  dsimp only
  rw [hpy, hdisc, hvb, hflat, hold, hz1, ptVia_branch_field hg j true h0]
  split_ifs with h1 h2 h3 h4
  · have hχ0 : g.blend.χ (y 1 - S) = 0 := g.blend.zero_of_nonpos _ (by linarith)
    have hχ1 : g.blend.χ (S - y 1) = 1 := g.blend.one_of_one_le _ (by linarith)
    have hWb : Wb g j S true y = branch g j true (disc y) := by
      unfold Wb; rw [hχ1, one_smul]
    rw [hχ0, hWb, sub_zero, one_smul, zero_smul, add_zero,
      (hg.2.2.2.1.2.2.2.2.2.1 _).2.2.2]
  · have hχ0 : g.blend.χ (y 1 - S) = 0 := g.blend.zero_of_nonpos _ (by linarith)
    rw [hχ0, sub_zero, one_smul, zero_smul, add_zero]
    rfl
  · rfl
  · have hχ1 : g.blend.χ (y 1 - S) = 1 := g.blend.one_of_one_le _ (by linarith)
    rw [hχ1, sub_self, zero_smul, one_smul, zero_add]
  all_goals linarith

theorem fld_right (hg : g.Good) {p : g.D.P} (hp : p ∈ g.D.Ω) {x : w.K}
    (hins : w.Insert p true x.val (w.pre p x)) {j : Fin g.D.N} (ha : p.1 j ≠ 0)
    {y : PlaneCoord} (h1 : length (p.1 j) + 1 < y 1) (h6 : y 1 < 6 * length (p.1 j)) :
    w.fld p (w.pre p x) (g.c.endPt p j true y) =
      ξb g w x j false (Real.exp (-length (p.1 j)),
        plane (5 * length (p.1 j)) (twist (p.1 j)) - y) := by
  set S := length (p.1 j)
  set θ := twist (p.1 j)
  set y' := seam (p.1 j) y
  have hS : 4 < S := ((hg.2.2.1.2 p hp).2.2 j).1 ha
  have hval : valid (p.1 j) (y 1) := ⟨by linarith, Or.inr h6.le⟩
  have hins_y := (hins.2.2 j).2 true y hval
  simp only [ha, ↓reduceIte] at hins_y
  rw [hins_y]
  have hy'1 : y' 1 = 6 * S - y 1 := by simp [y', seam, plane, S]
  have hy'0 : 0 < y' 1 := by linarith
  have hseam : y' - plane S 0 = plane (5 * S) θ - y := seam_shift (p.1 j) y
  rw [← hseam]
  have hbq : bubbleSeamPoint S θ (y 1, y 0) = (y' 1, y' 0) := by
    simp [bubbleSeamPoint, bubbleSeam, y', seam, plane, S, θ]
  have hpy' : plane (y' 1) (y' 0) = y' := by ext k; fin_cases k <;> simp [plane]
  have hdisc : ((Real.exp (-S) : ℝ) : ℂ) * disc (y' - plane S 0) = disc y' := exp_neg_mul_disc S y'
  have hvb : vb g j false (Real.exp (-S), y' - plane S 0) = Wb g j S false y' :=
    (congrFun (Wb_eq_vb g j S false) y').symm
  have hflat : g.flat p j true (y 1, y 0) = Wb g j S false y' := by
    have hs := flat_seam (g := g) ha hS true (y 1, y 0)
    rw [← hs, hbq]
    simp only [Bool.not_true]
    rw [flat_window ha false (show y' 1 ≤ 5 * S by linarith),
      old_eq_branch hg j false (by linarith : -1/4 < y' 1)]
    rfl
  have hold : g.old j false (y' 1, y' 0) = branch g j false (disc y') :=
    old_eq_branch hg j false (by linarith : -1/4 < y' 1)
  have hz1 : (y' - plane S 0) 1 = y' 1 - S := by simp [plane]
  unfold pregluedBubbleField ξb
  dsimp only
  simp only [Bool.not_true]
  rw [hbq, hpy', hdisc, hvb, hflat, hold, hz1, ptVia_branch_field hg j false hy'0]
  split_ifs with c1 c2 c3 c4 c5 c6
  · linarith
  · linarith
  · linarith
  · have hχ1 : g.blend.χ (y' 1 - S) = 1 := g.blend.one_of_one_le _ (by linarith)
    rw [hχ1, sub_self, zero_smul, one_smul, zero_add]
  · rfl
  · have hχ0 : g.blend.χ (y' 1 - S) = 0 := g.blend.zero_of_nonpos _ (by linarith)
    rw [hχ0, sub_zero, one_smul, zero_smul, add_zero]
    rfl
  · have hχ0 : g.blend.χ (y' 1 - S) = 0 := g.blend.zero_of_nonpos _ (by linarith)
    have hχ1 : g.blend.χ (S - y' 1) = 1 := g.blend.one_of_one_le _ (by linarith)
    have hWb : Wb g j S false y' = branch g j false (disc y') := by
      unfold Wb; rw [hχ1, one_smul]
    rw [hχ0, hWb, sub_zero, one_smul, zero_smul, add_zero,
      (hg.2.2.2.1.2.2.2.2.2.1 _).2.2.2]

/-! ### 3. Matching `g.neckForm p (kernelDefect w p x) j true` with `± Lb` -/

theorem lin_left (hg : g.Good) {x : w.K} {j : Fin g.D.N}
    (hSmooth : NodeBranchSmoothAt g w x j)
    {p : g.D.P} (hp : p ∈ g.D.Ω) (hEq : w.EquationAt p)
    (hins : w.Insert p true x.val (w.pre p x))
    (hline : ∀ᶠ t in 𝓝 (0 : ℝ), t • w.pre p x ∈ w.dom p ∧
      w.ResidueAt p (t • w.pre p x) ((w.f p).F (t • w.pre p x)))
    (ha : p.1 j ≠ 0) {y : PlaneCoord}
    (h0 : 0 < y 1) (h5 : y 1 < 5 * length (p.1 j) - 1)
    (hmem : (Real.exp (-length (p.1 j)), y - plane (length (p.1 j)) 0) ∈ ldom g w x j true)
    (a : Fin 2) (i : Fin (Module.finrank ℝ I.V)) :
    g.neckForm p (kernelDefect w p x) j true y (a, i) =
      Lb g w x j true a (cst a) i (Real.exp (-length (p.1 j)), y - plane (length (p.1 j)) 0) := by
  letI : FiniteDimensional ℝ I.V := I.J.ac.finite
  set S := length (p.1 j)
  set ε := Real.exp (-S)
  set z := y - plane S 0
  have hS : 4 < S := ((hg.2.2.1.2 p hp).2.2 j).1 ha
  have hwide : y ∈ wide (p.1 j) := ⟨by linarith, Or.inr (by linarith)⟩
  have hreg : ((g.D.norm p).ν (g.c.cyl p j true y)).val ∈ g.D.reg :=
    ((((hg.2.2.1.2 p hp).2.2 j).2.2.2 true).2 y hwide).2.1
  let Lp : I.V →L[ℝ] ℝ := (ContinuousLinearMap.proj i).comp
    ((g.nodeFrame j).toLinearMap.comp
      (g.tube.pt (g.u p (g.c.endPt p j true y)) (g.node j)).toLinearMap).toContinuousLinearMap
  have hd_left : HasDerivAt
      (fun t : ℝ => g.neckForm p (w.form p ((w.f p).F (t • w.pre p x))) j true y (a, i))
      (g.neckForm p (kernelDefect w p x) j true y (a, i)) 0 :=
    Lp.hasFDerivAt.comp_hasDerivAt 0
      (hEq.2.2.2 (w.pre p x) (g.c.cyl p j true y) hreg
        (g.deriv p (g.c.cyl p j true) y (planeDir a)))
  have hΩ := tdom_open hg hSmooth true
  have hd_Nb : DifferentiableAt ℝ (Nb g w x j true a (cst a) i) ((ε, 0), z) :=
    ((Nb_smooth hg hSmooth true a (cst a) i).contDiffAt (hΩ.mem_nhds hmem)).differentiableAt (by simp)
  have hd_right : HasDerivAt (fun t : ℝ => Nb g w x j true a (cst a) i ((ε, t), z))
      (Lb g w x j true a (cst a) i (ε, z)) 0 := by
    have hmap : HasDerivAt (fun t : ℝ => ((ε, t), z)) (((0 : ℝ), (1 : ℝ)), (0 : PlaneCoord)) 0 :=
      ((hasDerivAt_const (0 : ℝ) ε).prod (hasDerivAt_id (0 : ℝ))).prod (hasDerivAt_const (0 : ℝ) z)
    simpa [Lb] using hd_Nb.hasFDerivAt.comp_hasDerivAt 0 hmap
  have ht_nhds : ∀ᶠ t in 𝓝 (0 : ℝ), ((ε, t), z) ∈ tdom g w x j true := by
    have hcont : Continuous (fun t : ℝ => ((ε, t), z)) :=
      (continuous_const.prod_mk continuous_id).prod_mk continuous_const
    exact hcont.continuousAt.preimage_mem_nhds (hΩ.mem_nhds hmem)
  have hev : (fun t : ℝ => g.neckForm p (w.form p ((w.f p).F (t • w.pre p x))) j true y (a, i)) =ᶠ[𝓝 0]
      (fun t : ℝ => Nb g w x j true a (cst a) i ((ε, t), z)) := by
    filter_upwards [hline, ht_nhds] with t ht htmem
    have hwin_y := window hg hp ha true h0 (by linarith)
    have hu0 : g.u p (g.c.endPt p j true y) = g.tube.exp (g.node j) (vb g j true (ε, z)) := by
      rw [hwin_y.1, congrFun (Wb_eq_vb g j S true) y]
    let V : PlaneCoord → I.V := fun y' => vt g w x j true ((ε, t), y' - plane S 0)
    have hV_eq : (fun y' => (w.tuple p (t • w.pre p x)).map (g.c.endPt p j true y')) =ᶠ[𝓝 y]
        fun y' => g.tube.exp (g.node j) (V y') := by
      have hopen1 : IsOpen {y' : PlaneCoord | 0 < y' 1 ∧ y' 1 < 5 * S - 1} :=
        (isOpen_lt continuous_const coord1_cont).inter (isOpen_lt coord1_cont continuous_const)
      have hcont_y : Continuous (fun y' : PlaneCoord => ((ε, t), y' - plane S 0)) :=
        continuous_const.prod_mk (continuous_id.sub continuous_const)
      filter_upwards [hopen1.mem_nhds ⟨h0, h5⟩,
        hcont_y.continuousAt.preimage_mem_nhds (hΩ.mem_nhds htmem)] with y' hy' hy'mem
      have hw' := window hg hp ha true hy'.1 (by linarith [hy'.2])
      have hf' := fld_left hg hp hins ha hy'.1 hy'.2
      have htar : (g.node j, g.tube.exp (g.tube.exp (g.node j) (vb g j true (ε, y' - plane S 0)))
          (t • ξb g w x j true (ε, y' - plane S 0))) ∈ g.tube.target := hy'mem.2.2.1
      have hlog := (hg.2.2.2.1.2.2.2.2.2.2.2 _ _ htar).2.2.1
      show g.tube.exp (g.u p (g.c.endPt p j true y'))
          (w.fld p (t • w.pre p x) (g.c.endPt p j true y')) =
        g.tube.exp (g.node j) (vt g w x j true ((ε, t), y' - plane S 0))
      rw [_root_.map_smul, Pi.smul_apply, hw'.1, congrFun (Wb_eq_vb g j S true) y', hf', vt]
      exact hlog.symm
    have hV_diff : DifferentiableAt ℝ V y := by
      have hvt_d := ((vt_smooth hg hSmooth true).contDiffAt (hΩ.mem_nhds htmem)).differentiableAt
        (by simp)
      have hmap : DifferentiableAt ℝ (fun y' : PlaneCoord => ((ε, t), y' - plane S 0)) y :=
        (differentiableAt_const _).prod (differentiableAt_id.sub (differentiableAt_const _))
      exact DifferentiableAt.comp (g := vt g w x j true)
        (f := fun y' : PlaneCoord => ((ε, t), y' - plane S 0)) y hvt_d hmap
    have hfd : ∀ k : Fin 2, fderiv ℝ V y (planeDir k) =
        fderiv ℝ (fun z' => vt g w x j true ((ε, t), z')) z (planeDir k) := by
      intro k
      have h1 : fderiv ℝ V y = fderiv ℝ (fun z' => vt g w x j true ((ε, t), z')) z := by
        show fderiv ℝ (fun y' => vt g w x j true ((ε, t), y' - plane S 0)) y = _
        simp only [sub_eq_add_neg]
        exact fderiv_comp_add_right (f := fun z' => vt g w x j true ((ε, t), z')) (-plane S 0)
      rw [h1]
    rw [neck_eq_at hg hp ht.2 j true h0 (Or.inr (by linarith)) hu0 hV_eq hV_diff htmem.2.2.2.1 a i,
      hfd a, hfd (1 - a)]
    rfl
  exact (hd_left.congr_of_eventuallyEq hev.symm).unique hd_right

theorem lin_right (hg : g.Good) {x : w.K} {j : Fin g.D.N}
    (hSmooth : NodeBranchSmoothAt g w x j)
    {p : g.D.P} (hp : p ∈ g.D.Ω) (hEq : w.EquationAt p)
    (hins : w.Insert p true x.val (w.pre p x))
    (hline : ∀ᶠ t in 𝓝 (0 : ℝ), t • w.pre p x ∈ w.dom p ∧
      w.ResidueAt p (t • w.pre p x) ((w.f p).F (t • w.pre p x)))
    (ha : p.1 j ≠ 0) {y : PlaneCoord}
    (h1 : length (p.1 j) + 1 < y 1) (h6 : y 1 < 6 * length (p.1 j))
    (hmem : (Real.exp (-length (p.1 j)),
      plane (5 * length (p.1 j)) (twist (p.1 j)) - y) ∈ ldom g w x j false)
    (a : Fin 2) (i : Fin (Module.finrank ℝ I.V)) :
    g.neckForm p (kernelDefect w p x) j true y (a, i) =
      -Lb g w x j false a (cst a) i
        (Real.exp (-length (p.1 j)), plane (5 * length (p.1 j)) (twist (p.1 j)) - y) := by
  letI : FiniteDimensional ℝ I.V := I.J.ac.finite
  set S := length (p.1 j)
  set θ := twist (p.1 j)
  set ε := Real.exp (-S)
  set d := plane (5 * S) θ
  set z := d - y
  have hS : 4 < S := ((hg.2.2.1.2 p hp).2.2 j).1 ha
  have hwide : y ∈ wide (p.1 j) := ⟨by linarith, Or.inr (by linarith)⟩
  have hreg : ((g.D.norm p).ν (g.c.cyl p j true y)).val ∈ g.D.reg :=
    ((((hg.2.2.1.2 p hp).2.2 j).2.2.2 true).2 y hwide).2.1
  let Lp : I.V →L[ℝ] ℝ := (ContinuousLinearMap.proj i).comp
    ((g.nodeFrame j).toLinearMap.comp
      (g.tube.pt (g.u p (g.c.endPt p j true y)) (g.node j)).toLinearMap).toContinuousLinearMap
  have hd_left : HasDerivAt
      (fun t : ℝ => g.neckForm p (w.form p ((w.f p).F (t • w.pre p x))) j true y (a, i))
      (g.neckForm p (kernelDefect w p x) j true y (a, i)) 0 :=
    Lp.hasFDerivAt.comp_hasDerivAt 0
      (hEq.2.2.2 (w.pre p x) (g.c.cyl p j true y) hreg
        (g.deriv p (g.c.cyl p j true) y (planeDir a)))
  have hΩ := tdom_open hg hSmooth false
  have hd_Nb : DifferentiableAt ℝ (Nb g w x j false a (cst a) i) ((ε, 0), z) :=
    ((Nb_smooth hg hSmooth false a (cst a) i).contDiffAt (hΩ.mem_nhds hmem)).differentiableAt
      (by simp)
  have hd_right : HasDerivAt (fun t : ℝ => -Nb g w x j false a (cst a) i ((ε, t), z))
      (-Lb g w x j false a (cst a) i (ε, z)) 0 := by
    have hmap : HasDerivAt (fun t : ℝ => ((ε, t), z)) (((0 : ℝ), (1 : ℝ)), (0 : PlaneCoord)) 0 :=
      ((hasDerivAt_const (0 : ℝ) ε).prod (hasDerivAt_id (0 : ℝ))).prod (hasDerivAt_const (0 : ℝ) z)
    simpa [Lb] using (hd_Nb.hasFDerivAt.comp_hasDerivAt 0 hmap).neg
  have ht_nhds : ∀ᶠ t in 𝓝 (0 : ℝ), ((ε, t), z) ∈ tdom g w x j false := by
    have hcont : Continuous (fun t : ℝ => ((ε, t), z)) :=
      (continuous_const.prod_mk continuous_id).prod_mk continuous_const
    exact hcont.continuousAt.preimage_mem_nhds (hΩ.mem_nhds hmem)
  have hev : (fun t : ℝ => g.neckForm p (w.form p ((w.f p).F (t • w.pre p x))) j true y (a, i)) =ᶠ[𝓝 0]
      (fun t : ℝ => -Nb g w x j false a (cst a) i ((ε, t), z)) := by
    filter_upwards [hline, ht_nhds] with t ht htmem
    have hwin_y := window2 hg hp ha (by linarith) h6
    have hu0 : g.u p (g.c.endPt p j true y) = g.tube.exp (g.node j) (vb g j false (ε, z)) := by
      rw [hwin_y.1, congrFun (Wb_eq_vb g j S false) (seam (p.1 j) y), seam_shift]
    let V : PlaneCoord → I.V := fun y' => vt g w x j false ((ε, t), d - y')
    have hV_eq : (fun y' => (w.tuple p (t • w.pre p x)).map (g.c.endPt p j true y')) =ᶠ[𝓝 y]
        fun y' => g.tube.exp (g.node j) (V y') := by
      have hopen1 : IsOpen {y' : PlaneCoord | S + 1 < y' 1 ∧ y' 1 < 6 * S} :=
        (isOpen_lt continuous_const coord1_cont).inter (isOpen_lt coord1_cont continuous_const)
      have hcont_y : Continuous (fun y' : PlaneCoord => ((ε, t), d - y')) :=
        continuous_const.prod_mk (continuous_const.sub continuous_id)
      filter_upwards [hopen1.mem_nhds ⟨h1, h6⟩,
        hcont_y.continuousAt.preimage_mem_nhds (hΩ.mem_nhds htmem)] with y' hy' hy'mem
      have hw' := window2 hg hp ha (by linarith [hy'.1]) hy'.2
      have hf' := fld_right hg hp hins ha hy'.1 hy'.2
      have htar : (g.node j, g.tube.exp (g.tube.exp (g.node j) (vb g j false (ε, d - y')))
          (t • ξb g w x j false (ε, d - y'))) ∈ g.tube.target := hy'mem.2.2.1
      have hlog := (hg.2.2.2.1.2.2.2.2.2.2.2 _ _ htar).2.2.1
      show g.tube.exp (g.u p (g.c.endPt p j true y'))
          (w.fld p (t • w.pre p x) (g.c.endPt p j true y')) =
        g.tube.exp (g.node j) (vt g w x j false ((ε, t), d - y'))
      rw [_root_.map_smul, Pi.smul_apply, hw'.1,
        congrFun (Wb_eq_vb g j S false) (seam (p.1 j) y'), seam_shift, hf', vt]
      exact hlog.symm
    have hV_diff : DifferentiableAt ℝ V y := by
      have hvt_d := ((vt_smooth hg hSmooth false).contDiffAt (hΩ.mem_nhds htmem)).differentiableAt
        (by simp)
      have hmap : DifferentiableAt ℝ (fun y' : PlaneCoord => ((ε, t), d - y')) y :=
        (differentiableAt_const _).prod ((differentiableAt_const _).sub differentiableAt_id)
      exact DifferentiableAt.comp (g := vt g w x j false)
        (f := fun y' : PlaneCoord => ((ε, t), d - y')) y hvt_d hmap
    have hfd : ∀ k : Fin 2, fderiv ℝ V y (planeDir k) =
        -fderiv ℝ (fun z' => vt g w x j false ((ε, t), z')) z (planeDir k) := by
      intro k
      have hvt_y : DifferentiableAt ℝ (fun z' => vt g w x j false ((ε, t), z')) z :=
        DifferentiableAt.comp (g := vt g w x j false)
          (f := fun z' : PlaneCoord => ((ε, t), z')) z
          (((vt_smooth hg hSmooth false).contDiffAt (hΩ.mem_nhds htmem)).differentiableAt (by simp))
          ((differentiableAt_const _).prod differentiableAt_id)
      have hsub : HasFDerivAt (fun y' : PlaneCoord => d - y')
          (-(ContinuousLinearMap.id ℝ PlaneCoord)) y := by
        simpa using (hasFDerivAt_const (𝕜 := ℝ) d y).sub (hasFDerivAt_id (𝕜 := ℝ) y)
      have hcomp := hvt_y.hasFDerivAt.comp y hsub
      have hfV : fderiv ℝ V y =
          (fderiv ℝ (fun z' => vt g w x j false ((ε, t), z')) z).comp
            (-(ContinuousLinearMap.id ℝ PlaneCoord)) := hcomp.fderiv
      rw [hfV, ContinuousLinearMap.comp_apply, ContinuousLinearMap.neg_apply,
        ContinuousLinearMap.id_apply, map_neg]
    rw [neck_eq_at hg hp ht.2 j true (by linarith) (Or.inr h6) hu0 hV_eq hV_diff htmem.2.2.2.1 a i,
      hfd a, hfd (1 - a), nform2_neg]
    rfl
  exact (hd_left.congr_of_eventuallyEq hev.symm).unique hd_right

end ImplicitAtlas.Impl.Full.GW.AtlasRegularity.GeometricFamily.Residual.Lin.Neck.BandDecay.Match
end
