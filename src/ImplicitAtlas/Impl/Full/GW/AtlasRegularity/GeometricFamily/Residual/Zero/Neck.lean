import ImplicitAtlas.Impl.Full.AN.LocalEquations.Basic
import ImplicitAtlas.Impl.Full.GW.AtlasRegularity.GeometricFamily.Residual.Zero.NeckGeom
import ImplicitAtlas.Impl.Full.GW.AtlasRegularity.GeometricFamily.Residual.Zero.Analytic
import ImplicitAtlas.Impl.Full.GW.AtlasRegularity.GeometricFamily.Fibres.Insert.Geometry

/-!
The neck part of the residual of the preglued map (Pardon, Lemma B.6.1): in the window
`0 < s < 5S` the form on the neck is the Cauchy-Riemann operator of the flattened branch,
and by the seam symmetry the other side is its reflection.
-/

noncomputable section
open scoped Manifold ContDiff Topology
open Set Filter MeasureTheory
open ImplicitAtlas.Full ImplicitAtlas.Full.GW ImplicitAtlas.Full.GW.Vertical
open ImplicitAtlas.Full.GW.AtlasRegularityStages
open ImplicitAtlas.Full.GW.AtlasFamily ImplicitAtlas.Full.GW.AtlasFamilyResidual
open ImplicitAtlas.Full.AN ImplicitAtlas.Full.EL ImplicitAtlas.Full.DM
open ImplicitAtlas.Impl.Full.GW.AtlasRegularity.GeometricFamily.Residual.Lin.Core
open ImplicitAtlas.Impl.Full.GW.AtlasRegularity.GeometricFamily.Plumbing
open ImplicitAtlas.Impl.Full.GW.AtlasRegularity.GeometricFamily.Fibres.Insert

namespace ImplicitAtlas.Impl.Full.GW.AtlasRegularity.GeometricFamily.Residual.Zero.Neck

open ImplicitAtlas.Impl.Full.GW.AtlasRegularity.GeometricFamily.Residual.Zero.NeckGeom
open ImplicitAtlas.Impl.Full.GW.AtlasRegularity.GeometricFamily.Residual.Zero.Analytic

set_option maxHeartbeats 4000000
set_option maxRecDepth 4000

local instance modTop (I : Context) : TopologicalSpace I.Mod := I.τ I.B
local instance zTop (I : Context) : TopologicalSpace I.Z := paramTopology (FinFam I.data (I.B \ I.A))

variable {I : Context} {g : G I} {w : W g}

/-- The constant relating `i ∂_a` to `∂_{1-a}` for cylinder coordinates on a neck. -/
def cst (a : Fin 2) : ℝ := if a = 0 then -(2 * Real.pi) else (2 * Real.pi)⁻¹

theorem coord1_cont : Continuous (fun y : PlaneCoord => y 1) :=
  (EuclideanSpace.proj (1 : Fin 2) : PlaneCoord →L[ℝ] ℝ).continuous

theorem wide_open (a : ℂ) : IsOpen (wide a) := by
  by_cases ha : a = 0
  · have h : wide a = {y : PlaneCoord | -1/4 < y 1} := by
      ext y
      simp [wide, ha]
    rw [h]
    exact isOpen_lt continuous_const coord1_cont
  · have h : wide a = {y : PlaneCoord | -1/4 < y 1} ∩ {y | y 1 < 6 * length a + 1/4} := by
      ext y
      simp [wide, ha]
    rw [h]
    exact (isOpen_lt continuous_const coord1_cont).inter (isOpen_lt coord1_cont continuous_const)

theorem disc_smooth : ContDiff ℝ ∞ disc := by
  rw [show disc = fun y => Complex.exp ((-(y 1) : ℂ) + (-(2 * Real.pi * y 0) : ℂ) * Complex.I)
    from funext disc_eq_exp]
  have h : ∀ i : Fin 2, ContDiff ℝ ∞ (fun y : PlaneCoord => ((y i : ℝ) : ℂ)) := fun i =>
    Complex.ofRealCLM.contDiff.comp (EuclideanSpace.proj i : PlaneCoord →L[ℝ] ℝ).contDiff
  exact ((h 1).neg.add ((contDiff_const.mul (h 0)).neg.mul contDiff_const)).cexp

theorem pullback_zero (hg : g.Good) {p : g.D.P} (hp : p ∈ g.D.Ω) {z : g.D.Riem p}
    (hmid : (g.D.norm p).ν z ∈ g.c.middle p 1) {e t ht x v} :
    g.D.S.lam.pullback e (g.D.base p) t ht z x v = 0 := by
  unfold NodalPerturbation.pullback
  dsimp only
  split_ifs with hc
  · rcases (hg.2.2.2.2.2.2 p hp).2.1 e ⟨(t, ((g.D.norm p).ν z).val), ⟨hc, fun i => ⟨(ht i).1,
      (ht i).2.trans ((g.D.norm p).ν z).property.symm⟩⟩⟩ x with h | h
    · rw [h]
      rfl
    · exact absurd ⟨_, hmid, rfl⟩ h
  · rfl

/-- On the neck, away from the two ends, the form of the zero section is the normalized
Cauchy-Riemann operator of any local coordinate expression of the preglued map. -/
theorem neck_eq (hg : g.Good) {p : g.D.P} (hp : p ∈ g.D.Ω)
    (hr : w.ResidueAt p 0 ((w.f p).F 0)) (j : Fin g.D.N) (b : Bool) {y : PlaneCoord}
    (hy : 0 < y 1) (hy' : p.1 j = 0 ∨ y 1 < 6 * length (p.1 j)) {V : PlaneCoord → I.V}
    (hV : (fun y' => g.u p (g.c.endPt p j b y')) =ᶠ[𝓝 y] fun y' => g.tube.exp (g.node j) (V y'))
    (hVd : DifferentiableAt ℝ V y) (hVm : V y ∈ expDom g (g.node j)) (a : Fin 2)
    (i : Fin (Module.finrank ℝ I.V)) :
    g.neckForm p (w.form p ((w.f p).F 0)) j b y (a,i) =
      nform g j (cst a) i (V y, fderiv ℝ V y (planeDir a), fderiv ℝ V y (planeDir (1 - a))) := by
  letI := I.J.ac.manifold
  have hwide : y ∈ wide (p.1 j) := ⟨by linarith, hy'.imp id (fun h => by linarith)⟩
  have hnode := (hg.2.2.1.2 p hp).2.2 j
  have hN := (hnode.2.2.2 b).2 y hwide
  have hsm := (hnode.2.2.2 b).1
  have hcyl : MDifferentiableAt 𝓘(ℝ,PlaneCoord) 𝓘(ℝ,ℂ) (g.c.cyl p j b) y :=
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
  have hU := (hg.2.2.2.2.1.2.2 p hp).1
  have hexp : MDifferentiableAt 𝓘(ℝ,I.V) 𝓘(ℝ,I.V) (g.tube.exp (g.node j)) (V y) :=
    ((exp_smooth hg (g.node j)).contMDiffAt
      ((expDom_open hg _).mem_nhds hVm)).mdifferentiableAt (by exact_mod_cast le_top)
  have hchain : ∀ e : PlaneCoord,
      mfderiv 𝓘(ℝ,ℂ) 𝓘(ℝ,I.V) (fun l => g.u p ((g.D.norm p).ν l)) (g.c.cyl p j b y)
        (g.deriv p (g.c.cyl p j b) y e) =
      mfderiv 𝓘(ℝ,I.V) 𝓘(ℝ,I.V) (g.tube.exp (g.node j)) (V y) (fderiv ℝ V y e) := by
    intro e
    have hc1 := mfderiv_comp y
      ((hU.contMDiffAt (x := g.c.cyl p j b y)).mdifferentiableAt (by exact_mod_cast le_top)) hcyl
    have hc2 := mfderiv_comp y hexp hVd.mdifferentiableAt
    have h2 : mfderiv 𝓘(ℝ,PlaneCoord) 𝓘(ℝ,I.V)
          ((g.u p ∘ (g.D.norm p).ν) ∘ g.c.cyl p j b) y =
        mfderiv 𝓘(ℝ,PlaneCoord) 𝓘(ℝ,I.V) (g.tube.exp (g.node j) ∘ V) y := hV.mfderiv_eq
    rw [hc1, hc2, mfderiv_eq_fderiv] at h2
    exact DFunLike.congr_fun h2 e
  obtain ⟨A, hA⟩ : ∃ A : I.V, A = mfderiv 𝓘(ℝ,I.V) 𝓘(ℝ,I.V) (g.tube.exp (g.node j)) (V y)
      (fderiv ℝ V y (planeDir a)) := ⟨_, rfl⟩
  obtain ⟨B, hB⟩ : ∃ B : I.V, B = mfderiv 𝓘(ℝ,I.V) 𝓘(ℝ,I.V) (g.tube.exp (g.node j)) (V y)
      (fderiv ℝ V y (planeDir (1 - a))) := ⟨_, rfl⟩
  let E : I.V →L[ℝ] I.V := I.J.ac.endo (g.u p (g.c.endPt p j b y))
  have hj : (g.D.norm p).surface.j (g.c.cyl p j b y)
      (g.deriv p (g.c.cyl p j b) y (planeDir a)) =
      cst a • g.deriv p (g.c.cyl p j b) y (planeDir (1 - a)) := hrel a
  have h3 : mfderiv 𝓘(ℝ,ℂ) 𝓘(ℝ,I.V) (fun l => g.u p ((g.D.norm p).ν l)) (g.c.cyl p j b y)
      ((g.D.norm p).surface.j (g.c.cyl p j b y)
        (g.deriv p (g.c.cyl p j b) y (planeDir a))) = cst a • B := by
    rw [hj, hB, ← hchain]
    exact ContinuousLinearMap.map_smul _ _ _
  have key : ∀ (P Q L : I.V), P = A → Q = cst a • B → L = 0 →
      g.tube.pt (g.u p (g.c.endPt p j b y)) (g.u p (g.c.endPt p j b y))
        ((1/2:ℝ) • (P + E Q) + L) =
      (1/2:ℝ) • (A + cst a • E B) := by
    intro P Q L hP hQ hL
    rw [hP, hQ, hL, add_zero, (hg.2.2.2.1.2.2.2.2.2.1 (g.u p (g.c.endPt p j b y))).2.2.2,
      E.map_smul]
  have ht : (w.tuple p 0).map = g.u p := by
    funext q
    show g.tube.exp (g.u p q) (w.fld p 0 q) = g.u p q
    rw [map_zero, Pi.zero_apply]
    exact (hg.2.2.2.1.2.2.2.2.2.1 (g.u p q)).2.1
  obtain ⟨hx, _, hform⟩ := hr
  have h1 := hform (g.c.cyl p j b y) hreg (g.deriv p (g.c.cyl p j b) y (planeDir a))
  have hform' : w.form p ((w.f p).F 0) (g.c.cyl p j b y)
        (g.deriv p (g.c.cyl p j b) y (planeDir a)) =
      (1/2:ℝ) • (A + cst a • E B) := by
    try dsimp only at h1
    rw [h1, ImplicitAtlas.Impl.Full.AN.LocalEquations.gwResidual_apply, ht]
    exact key _ _ _ ((hchain _).trans hA.symm) h3 (pullback_zero hg hp hmid')
  have hx' : g.u p (g.c.endPt p j b y) = g.tube.exp (g.node j) (V y) := hV.eq_of_nhds
  have htar1 := (hg.2.2.2.1.2.2.2.2.2.2.1 ⟨g.node j, V y⟩ hVm).1
  have htar2 := (hg.2.2.2.1.2.2.2.2.2.2.2 _ _ htar1).1
  have hJ := fun v => ((hg.2.2.2.1.2.2.2.2.2.2.2 _ _ htar2).2.2.2 v).2
  have e1 : g.tube.pt (g.u p (g.c.endPt p j b y)) (g.node j) A =
      tubeD g (g.node j) (V y, fderiv ℝ V y (planeDir a)) := by
    rw [hx', hA]
    rfl
  have e2 : g.tube.pt (g.u p (g.c.endPt p j b y)) (g.node j) (E B) =
      endoL g j (tubeD g (g.node j) (V y, fderiv ℝ V y (planeDir (1 - a)))) := by
    change g.tube.pt (g.u p (g.c.endPt p j b y)) (g.node j)
      (I.J.ac.endo (g.u p (g.c.endPt p j b y)) B) = _
    rw [hx', hB]
    exact hJ _
  have e3 : g.tube.pt (g.u p (g.c.endPt p j b y)) (g.node j)
        (w.form p ((w.f p).F 0) (g.c.cyl p j b y) (g.deriv p (g.c.cyl p j b) y (planeDir a))) =
      (1/2:ℝ) • (tubeD g (g.node j) (V y, fderiv ℝ V y (planeDir a)) +
        cst a • endoL g j (tubeD g (g.node j) (V y, fderiv ℝ V y (planeDir (1 - a))))) := by
    rw [hform', ← e1, ← e2, _root_.map_smul, _root_.map_add, _root_.map_smul]
  exact congrArg (fun v => g.nodeFrame j v i) e3

/-- The Cauchy-Riemann expression of a field near a node, in normalized coordinates. -/
def Rop (g : G I) (j : Fin g.D.N) (c : ℝ) (i : Fin (Module.finrank ℝ I.V)) (a : Fin 2)
    (V : PlaneCoord → I.V) (y : PlaneCoord) : ℝ :=
  nform g j c i (V y, fderiv ℝ V y (planeDir a), fderiv ℝ V y (planeDir (1 - a)))

/-- The flattened branch on the neck of length parameter `S`. -/
def Wb (g : G I) (j : Fin g.D.N) (S : ℝ) (b : Bool) (y : PlaneCoord) : I.V :=
  g.blend.χ (S - y 1) • branch g j b (disc y)

theorem branch_disc_smooth (hg : g.Good) (j : Fin g.D.N) (b : Bool) {y : PlaneCoord}
    (hy : 0 < y 1) : ContDiffAt ℝ ∞ (fun y => branch g j b (disc y)) y := by
  have hn : ‖disc y‖ < 1 := by
    rw [norm_disc]
    exact Real.exp_lt_one_iff.mpr (by linarith)
  exact (branch_smooth hg j b hn).comp y disc_smooth.contDiffAt

theorem Wb_smooth (hg : g.Good) (j : Fin g.D.N) (S : ℝ) (b : Bool) :
    ContDiffOn ℝ ∞ (Wb g j S b) {y : PlaneCoord | 0 < y 1} := by
  intro y hy
  refine ContDiffAt.contDiffWithinAt ?_
  have h1 : ContDiffAt ℝ ∞ (fun y : PlaneCoord => g.blend.χ (S - y 1)) y :=
    (g.blend.smooth.comp (contDiff_const.sub
      (EuclideanSpace.proj (1:Fin 2) : PlaneCoord →L[ℝ] ℝ).contDiff)).contDiffAt
  exact h1.smul (branch_disc_smooth hg j b hy)

theorem Wb_diff (hg : g.Good) (j : Fin g.D.N) (S : ℝ) (b : Bool) {y : PlaneCoord}
    (hy : 0 < y 1) : DifferentiableAt ℝ (Wb g j S b) y :=
  ((Wb_smooth hg j S b).contDiffAt
    ((isOpen_lt continuous_const coord1_cont).mem_nhds hy)).differentiableAt
    (by exact_mod_cast le_top)

theorem flat_window {p : g.D.P} {j : Fin g.D.N} (ha : p.1 j ≠ 0) (b : Bool) {q : ℝ × ℝ}
    (h : q.1 ≤ 5 * length (p.1 j)) :
    g.flat p j b q = g.blend.χ (length (p.1 j) - q.1) • g.old j b q := by
  unfold G.flat
  simp only [ha, ↓reduceIte]
  rw [pregluedBubbleMap_eq_flattened_left h]
  split_ifs with h1 h2
  · rw [g.blend.one_of_one_le _ (by linarith), one_smul]
  · rfl
  · rw [g.blend.zero_of_nonpos _ (by linarith), zero_smul]

theorem window (hg : g.Good) {p : g.D.P} (hp : p ∈ g.D.Ω) {j : Fin g.D.N} (ha : p.1 j ≠ 0)
    (b : Bool) {y : PlaneCoord} (h0 : 0 < y 1) (h5 : y 1 < 5 * length (p.1 j)) :
    g.u p (g.c.endPt p j b y) = g.tube.exp (g.node j) (Wb g j (length (p.1 j)) b y) ∧
      Wb g j (length (p.1 j)) b y ∈ expDom g (g.node j) := by
  have hS : 4 < length (p.1 j) := ((hg.2.2.1.2 p hp).2.2 j).1 ha
  have hvalid : valid (p.1 j) (y 1) := ⟨h0.le, Or.inr (by linarith)⟩
  have h := ((hg.2.2.2.2.1.2.2 p hp).2.2.2 j).2 b y hvalid
  have hflat : g.flat p j b (y 1, y 0) = Wb g j (length (p.1 j)) b y := by
    rw [flat_window ha b (show (y 1, y 0).1 ≤ 5 * length (p.1 j) from h5.le),
      old_eq_branch hg j b (by linarith : -1/4 < y 1)]
    rfl
  rw [← hflat]
  exact ⟨h.1, h.2.1⟩

theorem window2 (hg : g.Good) {p : g.D.P} (hp : p ∈ g.D.Ω) {j : Fin g.D.N} (ha : p.1 j ≠ 0)
    {y : PlaneCoord} (h1 : length (p.1 j) ≤ y 1) (h6 : y 1 < 6 * length (p.1 j)) :
    g.u p (g.c.endPt p j true y) =
        g.tube.exp (g.node j) (Wb g j (length (p.1 j)) false (seam (p.1 j) y)) ∧
      Wb g j (length (p.1 j)) false (seam (p.1 j) y) ∈ expDom g (g.node j) := by
  have hS : 4 < length (p.1 j) := ((hg.2.2.1.2 p hp).2.2 j).1 ha
  have hvalid : valid (p.1 j) (y 1) := ⟨by linarith, Or.inr h6.le⟩
  have h := ((hg.2.2.2.2.1.2.2 p hp).2.2.2 j).2 true y hvalid
  have hflat : g.flat p j true (y 1, y 0) =
      Wb g j (length (p.1 j)) false (seam (p.1 j) y) := by
    have hs := flat_seam (g := g) ha hS true (y 1, y 0)
    have hq : bubbleSeamPoint (length (p.1 j)) (twist (p.1 j)) (y 1, y 0) =
        (seam (p.1 j) y 1, seam (p.1 j) y 0) := by
      rw [seam_apply_one, seam_apply_zero]
      rfl
    have h5 : seam (p.1 j) y 1 ≤ 5 * length (p.1 j) := by
      rw [seam_apply_one]
      linarith
    have h4 : -1/4 < seam (p.1 j) y 1 := by
      rw [seam_apply_one]
      linarith
    rw [← hs, hq, flat_window ha (!true)
      (show (seam (p.1 j) y 1, seam (p.1 j) y 0).1 ≤ 5 * length (p.1 j) from h5),
      old_eq_branch hg j (!true) h4]
    rfl
  rw [← hflat]
  exact ⟨h.1, h.2.1⟩

/-- The branches themselves are holomorphic: their Cauchy-Riemann expression vanishes. -/
theorem branch_flat (hg : g.Good) (hw : w.Good) (j : Fin g.D.N) (b : Bool) {y : PlaneCoord}
    (hy : 0 < y 1) (a : Fin 2) (i : Fin (Module.finrank ℝ I.V)) :
    Rop g j (cst a) i a (fun y' => branch g j b (disc y')) y = 0 := by
  have hp0 : (0 : g.D.P) ∈ g.D.Ω := mem_of_mem_nhds (omega_nhds hg)
  have hr : w.ResidueAt 0 0 ((w.f 0).F 0) := by
    have h := (((line_domains hw).self_of_nhds) 0).self_of_nhds.2
    rwa [zero_smul] at h
  have h0 : (w.f 0).F 0 = 0 := hw.2.1
  have hflat : ∀ y' : PlaneCoord, 0 < y' 1 →
      g.u 0 (g.c.endPt 0 j b y') = g.tube.exp (g.node j) (branch g j b (disc y')) ∧
      branch g j b (disc y') ∈ expDom g (g.node j) := by
    intro y' hy'
    have hvalid : valid ((0 : g.D.P).1 j) (y' 1) := ⟨hy'.le, Or.inl rfl⟩
    have h := ((hg.2.2.2.2.1.2.2 0 hp0).2.2.2 j).2 b y' hvalid
    have hf : g.flat 0 j b (y' 1, y' 0) = branch g j b (disc y') := by
      rw [flat_eq_old_left (g := g) (p := (0 : g.D.P)) (j := j) (Or.inl rfl),
        old_eq_branch hg j b (by linarith : -1/4 < y' 1)]
    rw [← hf]
    exact ⟨h.1, h.2.1⟩
  have hU : {y' : PlaneCoord | 0 < y' 1} ∈ 𝓝 y :=
    (isOpen_lt continuous_const coord1_cont).mem_nhds hy
  have hV : (fun y' => g.u 0 (g.c.endPt 0 j b y')) =ᶠ[𝓝 y]
      fun y' => g.tube.exp (g.node j) (branch g j b (disc y')) :=
    Filter.eventually_of_mem hU (fun y' hy' => (hflat y' hy').1)
  have hVd : DifferentiableAt ℝ (fun y' => branch g j b (disc y')) y :=
    (branch_disc_smooth hg j b hy).differentiableAt (by exact_mod_cast le_top)
  have h := neck_eq (w := w) hg hp0 hr j b hy (Or.inl rfl) hV hVd (hflat y hy).2 a i
  have hz : g.neckForm 0 (w.form 0 ((w.f 0).F 0)) j b y (a,i) = 0 := by
    rw [h0, map_zero]
    simp [G.neckForm, G.anchored]
  rw [hz] at h
  exact h.symm

theorem Rop_congr {j : Fin g.D.N} {c : ℝ} {i : Fin (Module.finrank ℝ I.V)} {a : Fin 2}
    {V V' : PlaneCoord → I.V} {y : PlaneCoord} (h : V =ᶠ[𝓝 y] V') :
    Rop g j c i a V y = Rop g j c i a V' y := by
  unfold Rop
  rw [h.fderiv_eq, h.eq_of_nhds]

theorem R_left (hg : g.Good) (hw : w.Good) (j : Fin g.D.N) (S : ℝ) (b : Bool) (a : Fin 2)
    (i : Fin (Module.finrank ℝ I.V)) {y : PlaneCoord} (h0 : 0 < y 1) (h1 : y 1 < S - 1) :
    Rop g j (cst a) i a (Wb g j S b) y = 0 := by
  have hev : Wb g j S b =ᶠ[𝓝 y] fun y' => branch g j b (disc y') := by
    refine Filter.eventually_of_mem ((isOpen_lt coord1_cont continuous_const).mem_nhds
      (show y ∈ {y' : PlaneCoord | y' 1 < S - 1} from h1)) ?_
    intro y' (hy' : y' 1 < S - 1)
    unfold Wb
    rw [g.blend.one_of_one_le _ (by linarith), one_smul]
  rw [Rop_congr hev]
  exact branch_flat hg hw j b h0 a i

theorem R_mid (j : Fin g.D.N) (S : ℝ) (b : Bool) (c : ℝ) (a : Fin 2)
    (i : Fin (Module.finrank ℝ I.V)) {y : PlaneCoord} (h : S < y 1) :
    Rop g j c i a (Wb g j S b) y = 0 := by
  have hev : Wb g j S b =ᶠ[𝓝 y] fun _ => (0 : I.V) := by
    refine Filter.eventually_of_mem ((isOpen_lt continuous_const coord1_cont).mem_nhds
      (show y ∈ {y' : PlaneCoord | S < y' 1} from h)) ?_
    intro y' (hy' : S < y' 1)
    unfold Wb
    rw [g.blend.zero_of_nonpos _ (by linarith), zero_smul]
  rw [Rop_congr hev]
  unfold Rop
  rw [fderiv_const_apply]
  exact nform_zero g j c i 0

theorem f_left (hg : g.Good) {p : g.D.P} (hp : p ∈ g.D.Ω)
    (hr : w.ResidueAt p 0 ((w.f p).F 0)) {j : Fin g.D.N} (ha : p.1 j ≠ 0) (a : Fin 2)
    (i : Fin (Module.finrank ℝ I.V)) {y : PlaneCoord} (h0 : 0 < y 1)
    (h5 : y 1 < 5 * length (p.1 j)) :
    g.neckForm p (w.form p ((w.f p).F 0)) j true y (a,i) =
      Rop g j (cst a) i a (Wb g j (length (p.1 j)) true) y := by
  have hS : 4 < length (p.1 j) := ((hg.2.2.1.2 p hp).2.2 j).1 ha
  have hU : {y' : PlaneCoord | 0 < y' 1 ∧ y' 1 < 5 * length (p.1 j)} ∈ 𝓝 y :=
    ((isOpen_lt continuous_const coord1_cont).inter
      (isOpen_lt coord1_cont continuous_const)).mem_nhds ⟨h0, h5⟩
  have hV : (fun y' => g.u p (g.c.endPt p j true y')) =ᶠ[𝓝 y]
      fun y' => g.tube.exp (g.node j) (Wb g j (length (p.1 j)) true y') :=
    Filter.eventually_of_mem hU (fun y' hy' => (window hg hp ha true hy'.1 hy'.2).1)
  exact neck_eq (w := w) hg hp hr j true h0 (Or.inr (by linarith)) hV
    (Wb_diff hg j _ true h0) (window hg hp ha true h0 h5).2 a i

theorem seam_eq_sub (a : ℂ) (y : PlaneCoord) :
    seam a y = (!₂[twist a, 6 * length a] : PlaneCoord) - y := by
  ext i
  fin_cases i <;> simp [seam, plane]

theorem f_right (hg : g.Good) {p : g.D.P} (hp : p ∈ g.D.Ω)
    (hr : w.ResidueAt p 0 ((w.f p).F 0)) {j : Fin g.D.N} (ha : p.1 j ≠ 0) (a : Fin 2)
    (i : Fin (Module.finrank ℝ I.V)) {y : PlaneCoord} (h1 : length (p.1 j) < y 1)
    (h6 : y 1 < 6 * length (p.1 j)) :
    g.neckForm p (w.form p ((w.f p).F 0)) j true y (a,i) =
      -Rop g j (cst a) i a (Wb g j (length (p.1 j)) false) (seam (p.1 j) y) := by
  have hS : 4 < length (p.1 j) := ((hg.2.2.1.2 p hp).2.2 j).1 ha
  have hU : {y' : PlaneCoord | length (p.1 j) < y' 1 ∧ y' 1 < 6 * length (p.1 j)} ∈ 𝓝 y :=
    ((isOpen_lt continuous_const coord1_cont).inter
      (isOpen_lt coord1_cont continuous_const)).mem_nhds ⟨h1, h6⟩
  have hV : (fun y' => g.u p (g.c.endPt p j true y')) =ᶠ[𝓝 y]
      fun y' => g.tube.exp (g.node j) (Wb g j (length (p.1 j)) false (seam (p.1 j) y')) :=
    Filter.eventually_of_mem hU (fun y' hy' => (window2 hg hp ha hy'.1.le hy'.2).1)
  have hpos : 0 < seam (p.1 j) y 1 := by
    rw [seam_apply_one]
    linarith
  have hWd := Wb_diff hg j (length (p.1 j)) false hpos
  have hfun : (fun y' => Wb g j (length (p.1 j)) false (seam (p.1 j) y')) =
      fun y' => Wb g j (length (p.1 j)) false
        ((!₂[twist (p.1 j), 6 * length (p.1 j)] : PlaneCoord) - y') := by
    funext y'
    rw [seam_eq_sub]
  rw [seam_eq_sub] at hWd
  have hfd : HasFDerivAt (fun y' => Wb g j (length (p.1 j)) false (seam (p.1 j) y'))
      ((fderiv ℝ (Wb g j (length (p.1 j)) false) (seam (p.1 j) y)).comp
        (-(ContinuousLinearMap.id ℝ PlaneCoord))) y := by
    rw [hfun, seam_eq_sub]
    exact hWd.hasFDerivAt.comp y ((hasFDerivAt_id y).const_sub _)
  have hd : ∀ e : PlaneCoord,
      fderiv ℝ (fun y' => Wb g j (length (p.1 j)) false (seam (p.1 j) y')) y e =
        -(fderiv ℝ (Wb g j (length (p.1 j)) false) (seam (p.1 j) y) e) := by
    intro e
    rw [hfd.fderiv]
    exact map_neg (fderiv ℝ (Wb g j (length (p.1 j)) false) (seam (p.1 j) y)) e
  have h := neck_eq (w := w) hg hp hr j true (by linarith : 0 < y 1) (Or.inr h6) hV
    hfd.differentiableAt (window2 hg hp ha h1.le h6).2 a i
  rw [h, hd, hd]
  exact nform_neg g j (cst a) i _ _ _

end ImplicitAtlas.Impl.Full.GW.AtlasRegularity.GeometricFamily.Residual.Zero.Neck
