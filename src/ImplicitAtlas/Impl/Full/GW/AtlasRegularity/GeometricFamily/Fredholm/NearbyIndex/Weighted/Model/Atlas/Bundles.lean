import Mathlib
import ImplicitAtlas.Impl.Full.GW.AtlasRegularity.GeometricFamily.Fredholm.NearbyIndex.Weighted.Model.Atlas.ChartSys
import ImplicitAtlas.Impl.Full.GW.AtlasRegularity.GeometricFamily.TwoPaths.CoreDefect.Fibre

/-!
# Source and target bundle cocycles on `g.D.Riem p`

Constructs the local trivializations `modelSrcTriv`, `modelTgtTriv`, the tangent direction
`modelTgtVec`, and the smooth `BundleCocycle`s `modelSrcCocycle` and `modelTgtCocycle` on
`modelChartSystem hg hp`.
-/

noncomputable section
open scoped Manifold ContDiff Topology
open ImplicitAtlas.Full ImplicitAtlas.Full.GW ImplicitAtlas.Full.GW.AtlasFamily
open ImplicitAtlas.Full.GW.AtlasFamily.FredholmParts.Index.Weighted.Model
open ImplicitAtlas.Full.AN ImplicitAtlas.Full.EL
open ImplicitAtlas.Impl.Full.GW.AtlasRegularity.GeometricFamily.TwoPaths.CoreDefect
open Set Metric Topology Filter

namespace ImplicitAtlas.Impl.Full.GW.AtlasRegularity.GeometricFamily.Fredholm.NearbyIndex.Weighted.Model.Atlas

set_option maxHeartbeats 4000000
set_option maxRecDepth 4000

/-- Local trivialization of the source bundle `u^* TX` in each chart of `modelChartSystem`. -/
def modelSrcTriv {I : Context} {g : G I} (hg : g.Good) {p : g.D.P} (hp : p ∈ g.D.Ω) :
    ModelChart g p → g.D.Riem p → I.V ≃ₗ[ℝ] I.R
  | .inl i, x => g.frame i ((modelChart hg hp (.inl i)) x)
  | .inr (.inl e), x =>
      (g.tube.pt (g.u p ((g.D.norm p).ν x)) (g.node e.1.1)).trans (g.nodeFrame e.1.1)
  | .inr (.inr j), x =>
      (g.tube.pt (g.u p ((g.D.norm p).ν x)) (g.node j.1)).trans (g.nodeFrame j.1)

/-- Local trivialization of the target bundle `Ω^{0,1} ⊗ u^* TX` (same frame on `I.V`). -/
def modelTgtTriv {I : Context} {g : G I} (hg : g.Good) {p : g.D.P} (hp : p ∈ g.D.Ω) :
    ModelChart g p → g.D.Riem p → I.V ≃ₗ[ℝ] I.R :=
  modelSrcTriv hg hp

/-- Reference tangent vector `d(chart.symm)(∂₀)` in `T_x (g.D.Riem p) ≅ ℂ`. -/
def modelTgtVec {I : Context} {g : G I} (hg : g.Good) {p : g.D.P} (hp : p ∈ g.D.Ω)
    (a : ModelChart g p) (x : g.D.Riem p) : ℂ :=
  g.deriv p (fun y => (modelChart hg hp a).symm y) (modelChart hg hp a x) (planeDir 0)

lemma modelChart_symm_bijective_mfderiv {I : Context} {g : G I} (hg : g.Good) {p : g.D.P}
    (hp : p ∈ g.D.Ω) (a : ModelChart g p) {y : PlaneCoord}
    (hy : y ∈ (modelChart hg hp a).target) :
    Function.Bijective (mfderiv 𝓘(ℝ, PlaneCoord) 𝓘(ℝ, ℂ) (modelChart hg hp a).symm y) := by
  rcases a with i | e | j
  · exact ((hg.2.1.2 p hp).2.2.2.1 i |>.2 y hy).2
  · exact nodeDiscMap_bijective_mfderiv hg hp e hy
  · exact neckAnnulusMap_bijective_mfderiv hg hp j hy

lemma modelTgtVec_ne_zero {I : Context} {g : G I} (hg : g.Good) {p : g.D.P} (hp : p ∈ g.D.Ω)
    (a : ModelChart g p) {x : g.D.Riem p} (hx : x ∈ (modelChart hg hp a).source) :
    modelTgtVec hg hp a x ≠ 0 := by
  have hy : modelChart hg hp a x ∈ (modelChart hg hp a).target :=
    (modelChart hg hp a).map_source hx
  have hbij := modelChart_symm_bijective_mfderiv hg hp a hy
  intro h0
  have hdir_ne : (planeDir 0 : PlaneCoord) ≠ 0 := by
    intro h
    have := congrArg (fun v : PlaneCoord => v 0) h
    simp [planeDir, EuclideanSpace.single_apply] at this
  have h0' : mfderiv 𝓘(ℝ, PlaneCoord) 𝓘(ℝ, ℂ) (modelChart hg hp a).symm
      (modelChart hg hp a x) (planeDir 0) =
      mfderiv 𝓘(ℝ, PlaneCoord) 𝓘(ℝ, ℂ) (modelChart hg hp a).symm
      (modelChart hg hp a x) 0 := by
    rw [map_zero]; exact h0
  exact hdir_ne (hbij.1 h0')

/-- Complex ratio `tgtVec b x / tgtVec a x` between reference tangent vectors. -/
def modelTgtRatio {I : Context} {g : G I} (hg : g.Good) {p : g.D.P} (hp : p ∈ g.D.Ω)
    (a b : ModelChart g p) (x : g.D.Riem p) : ℂ :=
  modelTgtVec hg hp b x / modelTgtVec hg hp a x

/-- `ℝ`-linear action of `c ∈ ℂ` on `T_x X` via `c ↦ c.re • id - c.im • J_x`. -/
def complexEndo (I : Context) (x : I.X) (c : ℂ) : I.V →ₗ[ℝ] I.V :=
  c.re • LinearMap.id - c.im • (I.J.ac.endo x).toLinearMap

lemma complexEndo_apply (I : Context) (x : I.X) (c : ℂ) (v : I.V) :
    complexEndo I x c v = c.re • v - c.im • (show I.V from I.J.ac.endo x v) := rfl

lemma complexEndo_one (I : Context) (x : I.X) :
    complexEndo I x 1 = LinearMap.id := by
  ext v; simp [complexEndo_apply]

lemma complexEndo_mul (I : Context) (x : I.X) (c₂ c₁ : ℂ) :
    (complexEndo I x c₂).comp (complexEndo I x c₁) = complexEndo I x (c₂ * c₁) := by
  ext v
  simp only [LinearMap.comp_apply, complexEndo_apply,
    map_sub, map_smul, I.J.ac.sq,
    Complex.mul_re, Complex.mul_im, smul_add, smul_sub, sub_smul, smul_neg, sub_neg_eq_add,
    smul_smul, add_smul]
  module

lemma complexEndo_antilinear (I : Context) (x : I.X) (h : ℂ →ₗ[ℝ] I.V)
    (hanti : ∀ v : ℂ, h (Complex.I * v) = -I.J.ac.endo x (h v)) (c v : ℂ) :
    h (c * v) = complexEndo I x c (h v) := by
  have hc : c * v = c.re • v + c.im • (Complex.I * v) := by
    apply Complex.ext <;> (simp [Complex.real_smul]; try ring)
  rw [hc, map_add, map_smul, map_smul, hanti v, smul_neg, ← sub_eq_add_neg]
  rfl

/-- Source bundle transition matrix `trans a b x` between charts `a` and `b`. -/
def modelSrcTrans {I : Context} {g : G I} (hg : g.Good) {p : g.D.P} (hp : p ∈ g.D.Ω)
    (a b : ModelChart g p) (x : g.D.Riem p) :
    Matrix (G.UnitFrame (I := I)) (G.UnitFrame (I := I)) ℝ :=
  LinearMap.toMatrix' ((modelSrcTriv hg hp b x).toLinearMap.comp (modelSrcTriv hg hp a x).symm.toLinearMap)

/-- Target bundle transition matrix `trans a b x` between charts `a` and `b`. -/
def modelTgtTrans {I : Context} {g : G I} (hg : g.Good) {p : g.D.P} (hp : p ∈ g.D.Ω)
    (a b : ModelChart g p) (x : g.D.Riem p) :
    Matrix (G.UnitFrame (I := I)) (G.UnitFrame (I := I)) ℝ :=
  LinearMap.toMatrix'
    ((modelSrcTriv hg hp b x).toLinearMap.comp
      ((complexEndo I (g.u p ((g.D.norm p).ν x)) (modelTgtRatio hg hp a b x)).comp
        (modelSrcTriv hg hp a x).symm.toLinearMap))

lemma modelSrcTrans_self {I : Context} {g : G I} (hg : g.Good) {p : g.D.P} (hp : p ∈ g.D.Ω)
    (a : ModelChart g p) (x : g.D.Riem p) :
    modelSrcTrans hg hp a a x = 1 := by
  unfold modelSrcTrans
  have : (modelSrcTriv hg hp a x).toLinearMap.comp (modelSrcTriv hg hp a x).symm.toLinearMap =
      LinearMap.id := by
    ext v; simp
  rw [this, LinearMap.toMatrix'_id]

lemma modelSrcTrans_comp {I : Context} {g : G I} (hg : g.Good) {p : g.D.P} (hp : p ∈ g.D.Ω)
    (a b c : ModelChart g p) (x : g.D.Riem p) :
    modelSrcTrans hg hp b c x * modelSrcTrans hg hp a b x = modelSrcTrans hg hp a c x := by
  unfold modelSrcTrans
  rw [← LinearMap.toMatrix'_comp]
  congr 1
  ext v; simp

lemma modelSrcTriv_trans {I : Context} {g : G I} (hg : g.Good) {p : g.D.P} (hp : p ∈ g.D.Ω)
    (a b : ModelChart g p) (x : g.D.Riem p) (v : I.V) :
    modelSrcTriv hg hp b x v = (modelSrcTrans hg hp a b x).mulVec (modelSrcTriv hg hp a x v) := by
  unfold modelSrcTrans
  rw [← Matrix.toLin'_apply, Matrix.toLin'_toMatrix']
  simp

lemma modelTgtTrans_self {I : Context} {g : G I} (hg : g.Good) {p : g.D.P} (hp : p ∈ g.D.Ω)
    (a : ModelChart g p) {x : g.D.Riem p} (hx : x ∈ (modelChart hg hp a).source) :
    modelTgtTrans hg hp a a x = 1 := by
  unfold modelTgtTrans
  have hrat : modelTgtRatio hg hp a a x = 1 := div_self (modelTgtVec_ne_zero hg hp a hx)
  rw [hrat, complexEndo_one]
  have : (modelSrcTriv hg hp a x).toLinearMap.comp
      (LinearMap.id.comp (modelSrcTriv hg hp a x).symm.toLinearMap) = LinearMap.id := by
    ext v; simp
  rw [this, LinearMap.toMatrix'_id]

lemma modelTgtTrans_comp {I : Context} {g : G I} (hg : g.Good) {p : g.D.P} (hp : p ∈ g.D.Ω)
    (a b c : ModelChart g p) {x : g.D.Riem p}
    (ha : x ∈ (modelChart hg hp a).source)
    (hb : x ∈ (modelChart hg hp b).source) :
    modelTgtTrans hg hp b c x * modelTgtTrans hg hp a b x = modelTgtTrans hg hp a c x := by
  unfold modelTgtTrans
  rw [← LinearMap.toMatrix'_comp]
  congr 1
  have hrat : modelTgtRatio hg hp b c x * modelTgtRatio hg hp a b x =
      modelTgtRatio hg hp a c x := by
    unfold modelTgtRatio
    have hne_a := modelTgtVec_ne_zero hg hp a ha
    have hne_b := modelTgtVec_ne_zero hg hp b hb
    field_simp
  apply LinearMap.ext
  intro v
  simp only [LinearMap.comp_apply, LinearEquiv.coe_toLinearMap, LinearEquiv.symm_apply_apply]
  have hmul := congrArg (fun L : I.V →ₗ[ℝ] I.V => L ((modelSrcTriv hg hp a x).symm v))
    (complexEndo_mul I (g.u p ((g.D.norm p).ν x))
      (modelTgtRatio hg hp b c x) (modelTgtRatio hg hp a b x))
  rw [hrat] at hmul
  exact congrArg (modelSrcTriv hg hp c x) hmul

lemma modelTgtTriv_trans {I : Context} {g : G I} (hg : g.Good) {p : g.D.P} (hp : p ∈ g.D.Ω)
    (a b : ModelChart g p) {x : g.D.Riem p}
    (ha : x ∈ (modelChart hg hp a).source)
    (h : ℂ →ₗ[ℝ] I.V)
    (hanti : ∀ v : ℂ, h (Complex.I * v) = -I.J.ac.endo (g.u p ((g.D.norm p).ν x)) (h v)) :
    modelTgtTriv hg hp b x (h (modelTgtVec hg hp b x)) =
      (modelTgtTrans hg hp a b x).mulVec (modelTgtTriv hg hp a x (h (modelTgtVec hg hp a x))) := by
  unfold modelTgtTrans modelTgtTriv
  rw [← Matrix.toLin'_apply, Matrix.toLin'_toMatrix']
  simp only [LinearMap.comp_apply, LinearEquiv.coe_toLinearMap, LinearEquiv.symm_apply_apply]
  have hvec : modelTgtVec hg hp b x = modelTgtRatio hg hp a b x * modelTgtVec hg hp a x := by
    unfold modelTgtRatio
    exact (div_mul_cancel₀ _ (modelTgtVec_ne_zero hg hp a ha)).symm
  rw [hvec, complexEndo_antilinear I _ h hanti]

/-! ### Tube target membership and smoothness of `modelSrcTriv` -/

lemma nodeDiscMap_tube_target {I : Context} {g : G I} (hg : g.Good) {p : g.D.P} (hp : p ∈ g.D.Ω)
    (e : NodeEnd g p) {z : PlaneCoord} (hz : z ∈ disk 1) :
    (g.u p ((g.D.norm p).ν (nodeDiscMap hg hp e z)), g.node e.1.1) ∈ g.tube.target ∧
    (g.node e.1.1, g.u p ((g.D.norm p).ν (nodeDiscMap hg hp e z))) ∈ g.tube.target := by
  have htube := hg.2.2.2.1
  have hpre := hg.2.2.2.2.1.2.2 p hp
  by_cases hz0 : z = 0
  · subst hz0
    have hu : g.u p ((g.D.norm p).ν (nodeDiscMap hg hp e 0)) = g.node e.1.1 := by
      rw [nodeDiscMap_zero_nu, (hpre.2.2.2 e.1.1).1 e.2]
    rw [hu]
    have h0 := htube.2.2.2.2.2.1 (g.node e.1.1)
    have hmem : (g.node e.1.1, g.tube.exp (g.node e.1.1) 0) ∈ g.tube.target :=
      (htube.2.2.2.2.2.2.1 _ h0.1).1
    rw [h0.2.1] at hmem
    exact ⟨hmem, hmem⟩
  · have hpos : 0 < ‖z‖ := norm_pos_iff.mpr hz0
    have hlt : ‖z‖ < 1 := by simpa [disk, Metric.mem_ball] using hz
    let y : PlaneCoord := plane (-Real.log ‖planeToC z‖) (-Complex.arg (planeToC z) / (2 * Real.pi))
    have hy1 : 0 < y 1 := by
      simp only [y, plane, Matrix.cons_val_one, Matrix.head_cons, norm_planeToC]
      exact neg_pos.mpr (Real.log_neg hpos hlt)
    have hdisc : endToDisc y = z := by
      have hne : planeToC z ≠ 0 := norm_pos_iff.mp (by rw [norm_planeToC]; exact hpos)
      simpa [y] using (endToDisc_plane_log_arg hne).trans (planeToC.symm_apply_apply z)
    have hmap : nodeDiscMap hg hp e z = g.c.cyl p e.1.1 e.1.2 y := by
      rw [← hdisc, nodeDiscMap_endToDisc hg hp e hy1]
    rw [hmap]
    have hval : valid (p.1 e.1.1) (y 1) := ⟨hy1.le, Or.inl e.2⟩
    have hfl := (hpre.2.2.2 e.1.1).2 e.1.2 y hval
    have h1 : (g.node e.1.1, g.u p (g.c.endPt p e.1.1 e.1.2 y)) ∈ g.tube.target := by
      rw [hfl.1]
      exact (htube.2.2.2.2.2.2.1 _ hfl.2.1).1
    exact ⟨(htube.2.2.2.2.2.2.2 _ _ h1).1, h1⟩

lemma neckAnnulusMap_tube_target {I : Context} {g : G I} (hg : g.Good) {p : g.D.P} (hp : p ∈ g.D.Ω)
    (j : {j : Fin g.D.N // p.1 j ≠ 0}) {z : PlaneCoord} (hz : z ∈ neckTarget g p j) :
    (g.u p ((g.D.norm p).ν (neckAnnulusMap g p j z)), g.node j.1) ∈ g.tube.target ∧
    (g.node j.1, g.u p ((g.D.norm p).ν (neckAnnulusMap g p j z))) ∈ g.tube.target := by
  have htube := hg.2.2.2.1
  have hpre := hg.2.2.2.2.1.2.2 p hp
  have ha_pos : 0 < ‖p.1 j.1‖ := norm_pos_iff.mpr j.2
  have hz_pos : 0 < ‖z‖ := lt_trans ha_pos hz.1
  let y : PlaneCoord := plane (-Real.log ‖planeToC z‖) (-Complex.arg (planeToC z) / (2 * Real.pi))
  have hy1_pos : 0 < y 1 := by
    simp only [y, plane, norm_planeToC]
    change 0 < -Real.log ‖z‖
    exact neg_pos.mpr (Real.log_neg hz_pos hz.2)
  have hy1_lt : y 1 < 6 * length (p.1 j.1) := by
    simp only [y, plane, length, norm_planeToC]
    change -Real.log ‖z‖ < 6 * (-Real.log ‖p.1 j.1‖ / 6)
    have : Real.log ‖p.1 j.1‖ < Real.log ‖z‖ := Real.log_lt_log ha_pos hz.1
    linarith
  have hval : valid (p.1 j.1) (y 1) := ⟨hy1_pos.le, Or.inr hy1_lt.le⟩
  have hfl := (hpre.2.2.2 j.1).2 true y hval
  have h1 : (g.node j.1, g.u p (g.c.endPt p j.1 true y)) ∈ g.tube.target := by
    rw [hfl.1]
    exact (htube.2.2.2.2.2.2.1 _ hfl.2.1).1
  exact ⟨(htube.2.2.2.2.2.2.2 _ _ h1).1, h1⟩

lemma contMDiffOn_modelU {I : Context} {g : G I} (hg : g.Good) {p : g.D.P} (hp : p ∈ g.D.Ω)
    (a : ModelChart g p) :
    letI := I.J.ac.manifold
    ContMDiffOn 𝓘(ℝ, PlaneCoord) 𝓘(ℝ, I.V) ∞
      (fun y => g.u p ((g.D.norm p).ν ((modelChart hg hp a).symm y)))
      (modelChart hg hp a).target := by
  letI := I.J.ac.manifold
  have hu : ContMDiff 𝓘(ℝ, ℂ) 𝓘(ℝ, I.V) ∞ (fun x : g.D.Riem p => g.u p ((g.D.norm p).ν x)) :=
    (hg.2.2.2.2.1.2.2 p hp).1
  exact hu.comp_contMDiffOn (modelChart_contMDiffOn_symm hg hp a)

lemma contMDiffOn_srcTriv_symm {I : Context} {g : G I} (hg : g.Good) {p : g.D.P} (hp : p ∈ g.D.Ω)
    (a : ModelChart g p) (v : I.R) :
    letI := I.J.ac.manifold
    ContMDiffOn 𝓘(ℝ, PlaneCoord) 𝓘(ℝ, I.V).tangent ∞
      (fun y => (⟨g.u p ((g.D.norm p).ν ((modelChart hg hp a).symm y)),
        (modelSrcTriv hg hp a ((modelChart hg hp a).symm y)).symm v⟩ : I.TX))
      (modelChart hg hp a).target := by
  letI := I.J.ac.manifold
  have htube := hg.2.2.2.1
  have hpre := hg.2.2.2.2.1
  rcases a with i | e | j
  · have hsec := hpre.2.1 i
    have hprod : ContMDiffOn 𝓘(ℝ, PlaneCoord) 𝓘(ℝ, PlaneCoord × I.R) ∞
        (fun y : PlaneCoord => (y, v)) (disk 2) :=
      (contDiffOn_id.prod contDiffOn_const).contMDiffOn
    have hcomp := hsec.comp hprod (fun y hy => ⟨hy, mem_univ _⟩)
    refine hcomp.congr fun y hy => ?_
    have hu_eq : g.u p (g.c.pos p i y) = g.u 0 (g.c.pos 0 i y) := (hpre.2.2 p hp).2.1 i y hy
    have hrinv : (coreDiskChart hg hp i) (g.c.patch p i y) = y :=
      (coreDiskChart hg hp i).right_inv hy
    change (⟨g.u p (g.c.pos p i y), (g.frame i ((coreDiskChart hg hp i) (g.c.patch p i y))).symm v⟩ : I.TX) =
      (⟨g.u 0 (g.c.pos 0 i y), (g.frame i y).symm v⟩ : I.TX)
    rw [hu_eq, hrinv]
  · have hpt_sm := htube.2.2.2.2.1
    have hconst : ContMDiffOn 𝓘(ℝ, PlaneCoord) 𝓘(ℝ, I.V).tangent ∞
        (fun _ : PlaneCoord => (⟨g.node e.1.1, (g.nodeFrame e.1.1).symm v⟩ : I.TX)) (disk 1) :=
      contMDiffOn_const
    have hu_sm := contMDiffOn_modelU hg hp (.inr (.inl e))
    have hpair : ContMDiffOn 𝓘(ℝ, PlaneCoord) (𝓘(ℝ, I.V).tangent.prod 𝓘(ℝ, I.V)) ∞
        (fun y => ((⟨g.node e.1.1, (g.nodeFrame e.1.1).symm v⟩ : I.TX),
          g.u p ((g.D.norm p).ν (nodeDiscMap hg hp e y)))) (disk 1) :=
      hconst.prod_mk hu_sm
    have hcomp := hpt_sm.comp hpair (fun y hy => (nodeDiscMap_tube_target hg hp e hy).2)
    refine hcomp.congr fun y hy => ?_
    have hinv_pt : (g.tube.pt (g.u p ((g.D.norm p).ν (nodeDiscMap hg hp e y))) (g.node e.1.1)).symm
        ((g.nodeFrame e.1.1).symm v) =
        g.tube.pt (g.node e.1.1) (g.u p ((g.D.norm p).ν (nodeDiscMap hg hp e y)))
          ((g.nodeFrame e.1.1).symm v) := by
      apply (g.tube.pt (g.u p ((g.D.norm p).ν (nodeDiscMap hg hp e y))) (g.node e.1.1)).injective
      rw [LinearEquiv.apply_symm_apply]
      exact ((htube.2.2.2.2.2.2.2 _ _ (nodeDiscMap_tube_target hg hp e hy).2).2.2.2 _).1.symm
    refine Bundle.TotalSpace.ext rfl (heq_of_eq ?_)
    change (g.tube.pt (g.u p ((g.D.norm p).ν (nodeDiscMap hg hp e y))) (g.node e.1.1)).symm
        ((g.nodeFrame e.1.1).symm v) =
      g.tube.pt (g.node e.1.1) (g.u p ((g.D.norm p).ν (nodeDiscMap hg hp e y)))
        ((g.nodeFrame e.1.1).symm v)
    exact hinv_pt
  · have hpt_sm := htube.2.2.2.2.1
    have hconst : ContMDiffOn 𝓘(ℝ, PlaneCoord) 𝓘(ℝ, I.V).tangent ∞
        (fun _ : PlaneCoord => (⟨g.node j.1, (g.nodeFrame j.1).symm v⟩ : I.TX))
        (neckTarget g p j) :=
      contMDiffOn_const
    have hu_sm := contMDiffOn_modelU hg hp (.inr (.inr j))
    have hpair : ContMDiffOn 𝓘(ℝ, PlaneCoord) (𝓘(ℝ, I.V).tangent.prod 𝓘(ℝ, I.V)) ∞
        (fun y => ((⟨g.node j.1, (g.nodeFrame j.1).symm v⟩ : I.TX),
          g.u p ((g.D.norm p).ν (neckAnnulusMap g p j y)))) (neckTarget g p j) :=
      hconst.prod_mk hu_sm
    have hcomp := hpt_sm.comp hpair (fun y hy => (neckAnnulusMap_tube_target hg hp j hy).2)
    refine hcomp.congr fun y hy => ?_
    have hinv_pt : (g.tube.pt (g.u p ((g.D.norm p).ν (neckAnnulusMap g p j y))) (g.node j.1)).symm
        ((g.nodeFrame j.1).symm v) =
        g.tube.pt (g.node j.1) (g.u p ((g.D.norm p).ν (neckAnnulusMap g p j y)))
          ((g.nodeFrame j.1).symm v) := by
      apply (g.tube.pt (g.u p ((g.D.norm p).ν (neckAnnulusMap g p j y))) (g.node j.1)).injective
      rw [LinearEquiv.apply_symm_apply]
      exact ((htube.2.2.2.2.2.2.2 _ _ (neckAnnulusMap_tube_target hg hp j hy).2).2.2.2 _).1.symm
    refine Bundle.TotalSpace.ext rfl (heq_of_eq ?_)
    change (g.tube.pt (g.u p ((g.D.norm p).ν (neckAnnulusMap g p j y))) (g.node j.1)).symm
        ((g.nodeFrame j.1).symm v) =
      g.tube.pt (g.node j.1) (g.u p ((g.D.norm p).ν (neckAnnulusMap g p j y)))
        ((g.nodeFrame j.1).symm v)
    exact hinv_pt

lemma contDiffOn_srcTriv_snd {I : Context} {g : G I} (hg : g.Good) {p : g.D.P} (hp : p ∈ g.D.Ω)
    (b : ModelChart g p) {S : Set PlaneCoord} (hS : IsOpen S)
    {q : PlaneCoord → PlaneCoord} (hq : ContDiffOn ℝ ∞ q S)
    (hqm : MapsTo q S (modelChart hg hp b).target)
    {s : PlaneCoord → I.TX}
    (hs : letI := I.J.ac.manifold; ContMDiffOn 𝓘(ℝ, PlaneCoord) 𝓘(ℝ, I.V).tangent ∞ s S)
    (hb : ∀ y ∈ S, (s y).1 = g.u p ((g.D.norm p).ν ((modelChart hg hp b).symm (q y)))) :
    ContDiffOn ℝ ∞
      (fun y => modelSrcTriv hg hp b ((modelChart hg hp b).symm (q y)) (s y).2) S := by
  letI := I.J.ac.manifold
  have htube := hg.2.2.2.1
  have hpre := hg.2.2.2.2.1
  rcases b with i | e | j
  · have hfr := contDiffOn_frame_snd hg i hS hq hqm hs (fun y hy => by
      rw [hb y hy]; exact (hpre.2.2 p hp).2.1 i (q y) (hqm hy))
    refine hfr.congr fun y hy => ?_
    have hrinv : (coreDiskChart hg hp i) (g.c.patch p i (q y)) = q y :=
      (coreDiskChart hg hp i).right_inv (hqm hy)
    change g.frame i ((coreDiskChart hg hp i) (g.c.patch p i (q y))) (s y).2 = g.frame i (q y) (s y).2
    rw [hrinv]
  · have hpt_sm := htube.2.2.2.2.1
    have hpair : ContMDiffOn 𝓘(ℝ, PlaneCoord) (𝓘(ℝ, I.V).tangent.prod 𝓘(ℝ, I.V)) ∞
        (fun y => (s y, g.node e.1.1)) S := hs.prod_mk contMDiffOn_const
    have hcomp : ContMDiffOn 𝓘(ℝ, PlaneCoord) 𝓘(ℝ, I.V).tangent ∞
        (fun y => (⟨g.node e.1.1, g.tube.pt (s y).1 (g.node e.1.1) (s y).2⟩ : I.TX)) S :=
      hpt_sm.comp hpair (fun y hy => by
        show ((s y).1, g.node e.1.1) ∈ g.tube.target
        rw [hb y hy]; exact (nodeDiscMap_tube_target hg hp e (hqm hy)).1)
    let tr := trivializationAt I.V (TangentSpace 𝓘(ℝ, I.V) : I.X → Type _) (g.node e.1.1)
    have hx0 : g.node e.1.1 ∈ tr.baseSet := FiberBundle.mem_baseSet_trivializationAt' (g.node e.1.1)
    let L : I.V ≃L[ℝ] I.V := tr.continuousLinearEquivAt ℝ (g.node e.1.1) hx0
    have htr : ContDiffOn ℝ ∞
        (fun y => L (g.tube.pt (s y).1 (g.node e.1.1) (s y).2)) S := by
      simpa [L, tr] using contDiffOn_triv (g.node e.1.1) hcomp (fun _ _ => hx0)
    haveI : FiniteDimensional ℝ I.V := Module.Finite.equiv (g.nodeFrame e.1.1).symm
    have hlin : ContDiffOn ℝ ∞
        (fun y => g.nodeFrame e.1.1 (g.tube.pt (s y).1 (g.node e.1.1) (s y).2)) S :=
      (((LinearEquiv.toContinuousLinearEquiv (g.nodeFrame e.1.1)).toContinuousLinearMap.comp
        L.symm.toContinuousLinearMap).contDiff.comp_contDiffOn htr).congr (fun y _ => by simp)
    refine hlin.congr fun y hy => ?_
    change g.nodeFrame e.1.1 (g.tube.pt (g.u p ((g.D.norm p).ν (nodeDiscMap hg hp e (q y)))) (g.node e.1.1) (s y).2) = _
    rw [← show (s y).1 = g.u p ((g.D.norm p).ν (nodeDiscMap hg hp e (q y))) from hb y hy]
  · have hpt_sm := htube.2.2.2.2.1
    have hpair : ContMDiffOn 𝓘(ℝ, PlaneCoord) (𝓘(ℝ, I.V).tangent.prod 𝓘(ℝ, I.V)) ∞
        (fun y => (s y, g.node j.1)) S := hs.prod_mk contMDiffOn_const
    have hcomp : ContMDiffOn 𝓘(ℝ, PlaneCoord) 𝓘(ℝ, I.V).tangent ∞
        (fun y => (⟨g.node j.1, g.tube.pt (s y).1 (g.node j.1) (s y).2⟩ : I.TX)) S :=
      hpt_sm.comp hpair (fun y hy => by
        show ((s y).1, g.node j.1) ∈ g.tube.target
        rw [hb y hy]; exact (neckAnnulusMap_tube_target hg hp j (hqm hy)).1)
    let tr := trivializationAt I.V (TangentSpace 𝓘(ℝ, I.V) : I.X → Type _) (g.node j.1)
    have hx0 : g.node j.1 ∈ tr.baseSet := FiberBundle.mem_baseSet_trivializationAt' (g.node j.1)
    let L : I.V ≃L[ℝ] I.V := tr.continuousLinearEquivAt ℝ (g.node j.1) hx0
    have htr : ContDiffOn ℝ ∞
        (fun y => L (g.tube.pt (s y).1 (g.node j.1) (s y).2)) S := by
      simpa [L, tr] using contDiffOn_triv (g.node j.1) hcomp (fun _ _ => hx0)
    haveI : FiniteDimensional ℝ I.V := Module.Finite.equiv (g.nodeFrame j.1).symm
    have hlin : ContDiffOn ℝ ∞
        (fun y => g.nodeFrame j.1 (g.tube.pt (s y).1 (g.node j.1) (s y).2)) S :=
      (((LinearEquiv.toContinuousLinearEquiv (g.nodeFrame j.1)).toContinuousLinearMap.comp
        L.symm.toContinuousLinearMap).contDiff.comp_contDiffOn htr).congr (fun y _ => by simp)
    refine hlin.congr fun y hy => ?_
    change g.nodeFrame j.1 (g.tube.pt (g.u p ((g.D.norm p).ν (neckAnnulusMap g p j (q y)))) (g.node j.1) (s y).2) = _
    rw [← show (s y).1 = g.u p ((g.D.norm p).ν (neckAnnulusMap g p j (q y))) from hb y hy]

/-! ### Smoothness of `modelTgtRatio` -/

/-- On any Riemann surface `g.D.Riem p`, expressing the ratio of two chart derivatives in a fixed
holomorphic chart `e = chartAt ℂ x₀` cancels the holomorphic chart-change factor. -/
lemma contDiffOn_modelTgtRatio {I : Context} {g : G I} (hg : g.Good) {p : g.D.P} (hp : p ∈ g.D.Ω)
    (a b : ModelChart g p) :
    ContDiffOn ℝ ∞ (fun y => modelTgtRatio hg hp a b ((modelChart hg hp a).symm y))
      ((modelChartSystem hg hp).overlap a b) := by
  have hopen := modelChartSystem_hasOpenOverlaps hg hp a b
  intro y₀ hy₀
  suffices ContDiffAt ℝ ∞ (fun y => modelTgtRatio hg hp a b ((modelChart hg hp a).symm y)) y₀ from
    this.contDiffWithinAt
  let fa := (modelChart hg hp a).symm
  let fb := (modelChart hg hp b).symm
  let φ := (modelChartSystem hg hp).change a b
  let x₀ := fa y₀
  let e : PartialHomeomorph (g.D.Riem p) ℂ := chartAt ℂ x₀
  have hφ_sm : ContDiffOn ℝ ∞ φ ((modelChartSystem hg hp).overlap a b) := by
    have hcomp : ContMDiffOn 𝓘(ℝ, PlaneCoord) 𝓘(ℝ, PlaneCoord) ∞ φ
        ((modelChartSystem hg hp).overlap a b) :=
      (modelChart_contMDiffOn_toFun hg hp b).comp
        ((modelChart_contMDiffOn_symm hg hp a).mono (fun y hy => hy.1)) (fun y hy => hy.2)
    exact contMDiffOn_iff_contDiffOn.mp hcomp
  let U : Set PlaneCoord := (modelChartSystem hg hp).overlap a b ∩ fa ⁻¹' e.source
  have hU_open : IsOpen U :=
    ((modelChart_contMDiffOn_symm hg hp a).continuousOn.mono (fun y hy => hy.1)).isOpen_inter_preimage
      hopen e.open_source
  have hy₀U : y₀ ∈ U := ⟨hy₀, mem_chart_source ℂ x₀⟩
  have hfa_sm : ContDiffOn ℝ ∞ (e ∘ fa) U := by
    intro y hy
    have h1 := (modelChart_contMDiffOn_symm hg hp a).contMDiffAt
      ((modelChart_isOpen_target hg hp a).mem_nhds hy.1.1)
    have h2 : ContMDiffAt 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) ∞ e (fa y) :=
      (contMDiffOn_chart (I := 𝓘(ℝ, ℂ)) (x := x₀)).contMDiffAt (e.open_source.mem_nhds hy.2)
    have h3 : ContMDiffAt 𝓘(ℝ, PlaneCoord) 𝓘(ℝ, ℂ) ∞ (e ∘ fa) y := h2.comp y h1
    exact (contMDiffAt_iff_contDiffAt.mp h3).contDiffWithinAt
  have hfb_sm : ContDiffOn ℝ ∞ (e ∘ fb) ((modelChart hg hp b).target ∩ fb ⁻¹' e.source) := by
    intro z hz
    have h1 := (modelChart_contMDiffOn_symm hg hp b).contMDiffAt
      ((modelChart_isOpen_target hg hp b).mem_nhds hz.1)
    have h2 : ContMDiffAt 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) ∞ e (fb z) :=
      (contMDiffOn_chart (I := 𝓘(ℝ, ℂ)) (x := x₀)).contMDiffAt (e.open_source.mem_nhds hz.2)
    have h3 : ContMDiffAt 𝓘(ℝ, PlaneCoord) 𝓘(ℝ, ℂ) ∞ (e ∘ fb) z := h2.comp z h1
    exact (contMDiffAt_iff_contDiffAt.mp h3).contDiffWithinAt
  have hV_open : IsOpen ((modelChart hg hp b).target ∩ fb ⁻¹' e.source) :=
    (modelChart_contMDiffOn_symm hg hp b).continuousOn.isOpen_inter_preimage
      (modelChart_isOpen_target hg hp b) e.open_source
  let num : PlaneCoord → ℂ := fun y => fderiv ℝ (e ∘ fb) (φ y) (planeDir 0)
  let den : PlaneCoord → ℂ := fun y => fderiv ℝ (e ∘ fa) y (planeDir 0)
  have hden_sm : ContDiffAt ℝ ∞ den y₀ := by
    have hfd : ContDiffAt ℝ ∞ (fderiv ℝ (e ∘ fa)) y₀ :=
      (hfa_sm.contDiffAt (hU_open.mem_nhds hy₀U)).fderiv_right (m := ∞) (by simp)
    exact hfd.clm_apply contDiffAt_const
  have hnum_sm : ContDiffAt ℝ ∞ num y₀ := by
    have hφy₀_mem : φ y₀ ∈ (modelChart hg hp b).target ∩ fb ⁻¹' e.source := by
      refine ⟨(modelChart hg hp b).map_source hy₀.2, ?_⟩
      change fb ((modelChart hg hp b) (fa y₀)) ∈ e.source
      have hli : fb ((modelChart hg hp b) (fa y₀)) = x₀ := (modelChart hg hp b).left_inv hy₀.2
      rw [hli]
      exact mem_chart_source ℂ x₀
    have hfd : ContDiffAt ℝ ∞ (fderiv ℝ (e ∘ fb)) (φ y₀) :=
      (hfb_sm.contDiffAt (hV_open.mem_nhds hφy₀_mem)).fderiv_right (m := ∞) (by simp)
    have h1 := hfd.comp y₀ (hφ_sm.contDiffAt (hopen.mem_nhds hy₀))
    exact h1.clm_apply contDiffAt_const
  have heq : ∀ y ∈ U, modelTgtRatio hg hp a b (fa y) = num y / den y ∧ den y ≠ 0 := by
    intro y hy
    let x := fa y
    let e' : PartialHomeomorph (g.D.Riem p) ℂ := chartAt ℂ x
    have hx_e : x ∈ e.source := hy.2
    have hx_e' : x ∈ e'.source := mem_chart_source ℂ x
    have hch_holo : DifferentiableAt ℂ (e ∘ e'.symm) (e' x) := by
      have h1 : ContMDiffAt 𝓘(ℂ, ℂ) 𝓘(ℂ, ℂ) ω e'.symm (e' x) :=
        (contMDiffOn_chart_symm (I := 𝓘(ℂ, ℂ)) (x := x)).contMDiffAt
          (e'.open_target.mem_nhds (e'.map_source hx_e'))
      have h2 : ContMDiffAt 𝓘(ℂ, ℂ) 𝓘(ℂ, ℂ) ω e (e'.symm (e' x)) :=
        (contMDiffOn_chart (I := 𝓘(ℂ, ℂ)) (x := x₀)).contMDiffAt
          (e.open_source.mem_nhds (by rw [e'.left_inv hx_e']; exact hx_e))
      exact (contMDiffAt_iff_contDiffAt.mp (h2.comp (e' x) h1)).differentiableAt (by simp)
    have hch_inv : DifferentiableAt ℂ (e' ∘ e.symm) (e x) := by
      have h1 : ContMDiffAt 𝓘(ℂ, ℂ) 𝓘(ℂ, ℂ) ω e.symm (e x) :=
        (contMDiffOn_chart_symm (I := 𝓘(ℂ, ℂ)) (x := x₀)).contMDiffAt
          (e.open_target.mem_nhds (e.map_source hx_e))
      have h2 : ContMDiffAt 𝓘(ℂ, ℂ) 𝓘(ℂ, ℂ) ω e' (e.symm (e x)) :=
        (contMDiffOn_chart (I := 𝓘(ℂ, ℂ)) (x := x)).contMDiffAt
          (e'.open_source.mem_nhds (by rw [e.left_inv hx_e]; exact hx_e'))
      exact (contMDiffAt_iff_contDiffAt.mp (h2.comp (e x) h1)).differentiableAt (by simp)
    have hlam_ne : deriv (e ∘ e'.symm) (e' x) ≠ 0 := by
      have hcomp_id : ((e' ∘ e.symm) ∘ (e ∘ e'.symm)) =ᶠ[𝓝 (e' x)] id := by
        have hopen_t : IsOpen (e'.symm.trans e).source := (e'.symm.trans e).open_source
        have hmem : e' x ∈ (e'.symm.trans e).source :=
          ⟨e'.map_source hx_e', by change e'.symm (e' x) ∈ e.source; rw [e'.left_inv hx_e']; exact hx_e⟩
        filter_upwards [hopen_t.mem_nhds hmem] with w hw
        change e' (e.symm (e (e'.symm w))) = w
        have hw2 : e'.symm w ∈ e.source := hw.2
        rw [e.left_inv hw2, e'.right_inv hw.1]
      have h1 : deriv ((e' ∘ e.symm) ∘ (e ∘ e'.symm)) (e' x) = 1 := by
        rw [hcomp_id.deriv_eq, deriv_id]
      have h2 := deriv_comp (e' x) (by simpa [Function.comp_def, e'.left_inv hx_e'] using hch_inv)
        hch_holo
      intro h0
      rw [h0, mul_zero] at h2
      exact one_ne_zero (h1.symm.trans h2)
    have hrel_a : den y = deriv (e ∘ e'.symm) (e' x) * modelTgtVec hg hp a x := by
      have hmd_a : MDifferentiableAt 𝓘(ℝ, PlaneCoord) 𝓘(ℝ, ℂ) fa y :=
        ((modelChart_contMDiffOn_symm hg hp a).contMDiffAt
          ((modelChart_isOpen_target hg hp a).mem_nhds hy.1.1)).mdifferentiableAt (by simp)
      have hmf_a : mfderiv 𝓘(ℝ, PlaneCoord) 𝓘(ℝ, ℂ) fa y = fderiv ℝ (e' ∘ fa) y := by
        rw [hmd_a.mfderiv]
        simp [e', x, extChartAt, fderivWithin_univ, Function.comp_def]
      have hev : (e ∘ fa) =ᶠ[𝓝 y] ((e ∘ e'.symm) ∘ (e' ∘ fa)) := by
        have hcont_a : ContinuousAt fa y := hmd_a.continuousAt
        filter_upwards [hcont_a (e'.open_source.mem_nhds hx_e')] with w hw
        change e (fa w) = e (e'.symm (e' (fa w)))
        rw [e'.left_inv hw]
      have hda : DifferentiableAt ℝ (e' ∘ fa) y :=
        (((contMDiffOn_chart (I := 𝓘(ℝ, ℂ)) (x := x)).contMDiffAt
            (e'.open_source.mem_nhds hx_e')).comp y
          ((modelChart_contMDiffOn_symm hg hp a).contMDiffAt
            ((modelChart_isOpen_target hg hp a).mem_nhds hy.1.1)) |>
          contMDiffAt_iff_contDiffAt.mp).differentiableAt (WithTop.coe_le_coe.mpr le_top)
      have hch_r : HasFDerivAt (e ∘ e'.symm)
          ((ContinuousLinearMap.smulRight (1 : ℂ →L[ℂ] ℂ) (deriv (e ∘ e'.symm) (e' x))).restrictScalars ℝ)
          (e' x) :=
        (hch_holo.hasDerivAt.hasFDerivAt).restrictScalars ℝ
      have hcomp_fd := (hch_r.comp y hda.hasFDerivAt).fderiv
      have h1 : fderiv ℝ (e ∘ fa) y = fderiv ℝ ((e ∘ e'.symm) ∘ (e' ∘ fa)) y := hev.fderiv_eq
      dsimp only [den]
      rw [h1, hcomp_fd, ContinuousLinearMap.comp_apply]
      change (ContinuousLinearMap.smulRight (1 : ℂ →L[ℂ] ℂ) (deriv (e ∘ e'.symm) (e' x)))
        ((fderiv ℝ (e' ∘ fa) y) (planeDir 0)) = _
      simp only [ContinuousLinearMap.smulRight_apply, ContinuousLinearMap.one_apply, smul_eq_mul, mul_comm]
      have hrinv : (modelChart hg hp a) x = y := (modelChart hg hp a).right_inv hy.1.1
      congr 1
      change (fderiv ℝ (e' ∘ fa) y) (planeDir 0) =
        mfderiv 𝓘(ℝ, PlaneCoord) 𝓘(ℝ, ℂ) fa ((modelChart hg hp a) x) (planeDir 0)
      rw [hrinv, hmf_a]
      rfl
    have hrel_b : num y = deriv (e ∘ e'.symm) (e' x) * modelTgtVec hg hp b x := by
      have hz_tgt : φ y ∈ (modelChart hg hp b).target := (modelChart hg hp b).map_source hy.1.2
      have hfb_eq : fb (φ y) = x := (modelChart hg hp b).left_inv hy.1.2
      have hmd_b : MDifferentiableAt 𝓘(ℝ, PlaneCoord) 𝓘(ℝ, ℂ) fb (φ y) :=
        ((modelChart_contMDiffOn_symm hg hp b).contMDiffAt
          ((modelChart_isOpen_target hg hp b).mem_nhds hz_tgt)).mdifferentiableAt (by simp)
      have hmf_b : mfderiv 𝓘(ℝ, PlaneCoord) 𝓘(ℝ, ℂ) fb (φ y) = fderiv ℝ (e' ∘ fb) (φ y) := by
        rw [hmd_b.mfderiv]
        simp [e', x, hfb_eq, extChartAt, fderivWithin_univ, Function.comp_def]
      have hev : (e ∘ fb) =ᶠ[𝓝 (φ y)] ((e ∘ e'.symm) ∘ (e' ∘ fb)) := by
        have hcont_b : ContinuousAt fb (φ y) := hmd_b.continuousAt
        filter_upwards [hcont_b (e'.open_source.mem_nhds (hfb_eq ▸ hx_e'))] with w hw
        change e (fb w) = e (e'.symm (e' (fb w)))
        rw [e'.left_inv hw]
      have hdb : DifferentiableAt ℝ (e' ∘ fb) (φ y) :=
        (((contMDiffOn_chart (I := 𝓘(ℝ, ℂ)) (x := x)).contMDiffAt
            (e'.open_source.mem_nhds (hfb_eq ▸ hx_e'))).comp (φ y)
          ((modelChart_contMDiffOn_symm hg hp b).contMDiffAt
            ((modelChart_isOpen_target hg hp b).mem_nhds hz_tgt)) |>
          contMDiffAt_iff_contDiffAt.mp).differentiableAt (WithTop.coe_le_coe.mpr le_top)
      have hch_r : HasFDerivAt (e ∘ e'.symm)
          ((ContinuousLinearMap.smulRight (1 : ℂ →L[ℂ] ℂ) (deriv (e ∘ e'.symm) (e' x))).restrictScalars ℝ)
          (e' (fb (φ y))) := by
        rw [hfb_eq]; exact (hch_holo.hasDerivAt.hasFDerivAt).restrictScalars ℝ
      have hcomp_fd := (hch_r.comp (φ y) hdb.hasFDerivAt).fderiv
      have h1 : fderiv ℝ (e ∘ fb) (φ y) = fderiv ℝ ((e ∘ e'.symm) ∘ (e' ∘ fb)) (φ y) := hev.fderiv_eq
      dsimp only [num]
      rw [h1, hcomp_fd, ContinuousLinearMap.comp_apply]
      change (ContinuousLinearMap.smulRight (1 : ℂ →L[ℂ] ℂ) (deriv (e ∘ e'.symm) (e' x)))
        ((fderiv ℝ (e' ∘ fb) (φ y)) (planeDir 0)) = _
      simp only [ContinuousLinearMap.smulRight_apply, ContinuousLinearMap.one_apply, smul_eq_mul, mul_comm]
      congr 1
      exact (congrArg (fun L => L (planeDir 0)) hmf_b).symm
    have hvec_a_ne : modelTgtVec hg hp a x ≠ 0 :=
      modelTgtVec_ne_zero hg hp a ((modelChart hg hp a).map_target hy.1.1)
    have hden_ne : den y ≠ 0 := by rw [hrel_a]; exact mul_ne_zero hlam_ne hvec_a_ne
    refine ⟨?_, hden_ne⟩
    rw [hrel_a, hrel_b, mul_div_mul_left _ _ hlam_ne]
    rfl
  have hinv_sm : ContDiffAt ℝ ∞ (fun y => (den y)⁻¹) y₀ :=
    ((contDiffAt_inv ℝ (heq y₀ hy₀U).2 : ContDiffAt ℝ ∞ (Inv.inv : ℂ → ℂ) (den y₀))).comp y₀ hden_sm
  have hdiv_sm : ContDiffAt ℝ ∞ (fun y => num y / den y) y₀ := by
    simpa only [div_eq_mul_inv] using hnum_sm.mul hinv_sm
  refine hdiv_sm.congr_of_eventuallyEq ?_
  filter_upwards [hU_open.mem_nhds hy₀U] with y hy
  exact (heq y hy).1

/-! ### Assembling the smooth source and target `BundleCocycle`s -/

lemma modelSrcTrans_contDiffOn {I : Context} {g : G I} (hg : g.Good) {p : g.D.P} (hp : p ∈ g.D.Ω)
    (a b : ModelChart g p) :
    ContDiffOn ℝ ∞
      (fun y => fun r c => modelSrcTrans hg hp a b ((modelChart hg hp a).symm y) r c)
      ((modelChartSystem hg hp).overlap a b) := by
  letI := I.J.ac.manifold
  have hopen := modelChartSystem_hasOpenOverlaps hg hp a b
  have hφ_sm : ContDiffOn ℝ ∞ ((modelChartSystem hg hp).change a b)
      ((modelChartSystem hg hp).overlap a b) := by
    have hcomp : ContMDiffOn 𝓘(ℝ, PlaneCoord) 𝓘(ℝ, PlaneCoord) ∞
        ((modelChartSystem hg hp).change a b) ((modelChartSystem hg hp).overlap a b) :=
      (modelChart_contMDiffOn_toFun hg hp b).comp
        ((modelChart_contMDiffOn_symm hg hp a).mono (fun y hy => hy.1)) (fun y hy => hy.2)
    exact contMDiffOn_iff_contDiffOn.mp hcomp
  rw [contDiffOn_pi]
  intro r
  rw [contDiffOn_pi]
  intro c
  let e_c : I.R := Pi.single c (1 : ℝ)
  have hs := (contMDiffOn_srcTriv_symm hg hp a e_c).mono (fun y (hy : y ∈ (modelChartSystem hg hp).overlap a b) => hy.1)
  have hvec := contDiffOn_srcTriv_snd hg hp b hopen hφ_sm
    (fun y hy => (modelChart hg hp b).map_source hy.2) hs
    (fun y hy => by
      change g.u p ((g.D.norm p).ν ((modelChart hg hp a).symm y)) =
        g.u p ((g.D.norm p).ν ((modelChart hg hp b).symm ((modelChart hg hp b) ((modelChart hg hp a).symm y))))
      have hli : (modelChart hg hp b).symm ((modelChart hg hp b) ((modelChart hg hp a).symm y)) =
          (modelChart hg hp a).symm y := (modelChart hg hp b).left_inv hy.2
      rw [hli])
  have hcomp_r : ContDiffOn ℝ ∞ (fun y => (modelSrcTriv hg hp b
      ((modelChart hg hp b).symm ((modelChart hg hp b) ((modelChart hg hp a).symm y)))
      ((modelSrcTriv hg hp a ((modelChart hg hp a).symm y)).symm e_c)) r)
      ((modelChartSystem hg hp).overlap a b) :=
    (contDiff_apply ℝ ℝ r).comp_contDiffOn hvec
  refine hcomp_r.congr fun y hy => ?_
  have hli : (modelChart hg hp b).symm ((modelChart hg hp b) ((modelChart hg hp a).symm y)) =
      (modelChart hg hp a).symm y := (modelChart hg hp b).left_inv hy.2
  rw [hli]
  rfl

lemma modelTgtTrans_contDiffOn {I : Context} {g : G I} (hg : g.Good) {p : g.D.P} (hp : p ∈ g.D.Ω)
    (a b : ModelChart g p) :
    ContDiffOn ℝ ∞
      (fun y => fun r c => modelTgtTrans hg hp a b ((modelChart hg hp a).symm y) r c)
      ((modelChartSystem hg hp).overlap a b) := by
  letI := I.J.ac.manifold
  have hopen := modelChartSystem_hasOpenOverlaps hg hp a b
  have hφ_sm : ContDiffOn ℝ ∞ ((modelChartSystem hg hp).change a b)
      ((modelChartSystem hg hp).overlap a b) := by
    have hcomp : ContMDiffOn 𝓘(ℝ, PlaneCoord) 𝓘(ℝ, PlaneCoord) ∞
        ((modelChartSystem hg hp).change a b) ((modelChartSystem hg hp).overlap a b) :=
      (modelChart_contMDiffOn_toFun hg hp b).comp
        ((modelChart_contMDiffOn_symm hg hp a).mono (fun y hy => hy.1)) (fun y hy => hy.2)
    exact contMDiffOn_iff_contDiffOn.mp hcomp
  have hrat_sm := contDiffOn_modelTgtRatio hg hp a b
  have hre_sm : ContDiffOn ℝ ∞ (fun y => (modelTgtRatio hg hp a b ((modelChart hg hp a).symm y)).re)
      ((modelChartSystem hg hp).overlap a b) :=
    Complex.reCLM.contDiff.comp_contDiffOn hrat_sm
  have him_sm : ContDiffOn ℝ ∞ (fun y => (modelTgtRatio hg hp a b ((modelChart hg hp a).symm y)).im)
      ((modelChartSystem hg hp).overlap a b) :=
    Complex.imCLM.contDiff.comp_contDiffOn hrat_sm
  rw [contDiffOn_pi]
  intro r
  rw [contDiffOn_pi]
  intro c
  let e_c : I.R := Pi.single c (1 : ℝ)
  have hs := (contMDiffOn_srcTriv_symm hg hp a e_c).mono (fun y (hy : y ∈ (modelChartSystem hg hp).overlap a b) => hy.1)
  have hJs : ContMDiffOn 𝓘(ℝ, PlaneCoord) 𝓘(ℝ, I.V).tangent ∞
      (fun y => (⟨(g.u p ((g.D.norm p).ν ((modelChart hg hp a).symm y))),
        I.J.ac.endo (g.u p ((g.D.norm p).ν ((modelChart hg hp a).symm y)))
          ((modelSrcTriv hg hp a ((modelChart hg hp a).symm y)).symm e_c)⟩ : I.TX))
      ((modelChartSystem hg hp).overlap a b) :=
    I.J.smooth.comp_contMDiffOn hs
  have hv1 := contDiffOn_srcTriv_snd hg hp b hopen hφ_sm
    (fun y hy => (modelChart hg hp b).map_source hy.2) hs
    (fun y hy => by
      change g.u p ((g.D.norm p).ν ((modelChart hg hp a).symm y)) =
        g.u p ((g.D.norm p).ν ((modelChart hg hp b).symm ((modelChart hg hp b) ((modelChart hg hp a).symm y))))
      have hli : (modelChart hg hp b).symm ((modelChart hg hp b) ((modelChart hg hp a).symm y)) =
          (modelChart hg hp a).symm y := (modelChart hg hp b).left_inv hy.2
      rw [hli])
  have hv2 := contDiffOn_srcTriv_snd hg hp b hopen hφ_sm
    (fun y hy => (modelChart hg hp b).map_source hy.2) hJs
    (fun y hy => by
      change g.u p ((g.D.norm p).ν ((modelChart hg hp a).symm y)) =
        g.u p ((g.D.norm p).ν ((modelChart hg hp b).symm ((modelChart hg hp b) ((modelChart hg hp a).symm y))))
      have hli : (modelChart hg hp b).symm ((modelChart hg hp b) ((modelChart hg hp a).symm y)) =
          (modelChart hg hp a).symm y := (modelChart hg hp b).left_inv hy.2
      rw [hli])
  have hcomb : ContDiffOn ℝ ∞
      (fun y =>
        (modelTgtRatio hg hp a b ((modelChart hg hp a).symm y)).re *
          (modelSrcTriv hg hp b
            ((modelChart hg hp b).symm ((modelChart hg hp b) ((modelChart hg hp a).symm y)))
            ((modelSrcTriv hg hp a ((modelChart hg hp a).symm y)).symm e_c)) r -
        (modelTgtRatio hg hp a b ((modelChart hg hp a).symm y)).im *
          (modelSrcTriv hg hp b
            ((modelChart hg hp b).symm ((modelChart hg hp b) ((modelChart hg hp a).symm y)))
            (I.J.ac.endo (g.u p ((g.D.norm p).ν ((modelChart hg hp a).symm y)))
              ((modelSrcTriv hg hp a ((modelChart hg hp a).symm y)).symm e_c))) r)
      ((modelChartSystem hg hp).overlap a b) :=
    (hre_sm.mul ((contDiff_apply ℝ ℝ r).comp_contDiffOn hv1)).sub
      (him_sm.mul ((contDiff_apply ℝ ℝ r).comp_contDiffOn hv2))
  refine hcomb.congr fun y hy => ?_
  have hli : (modelChart hg hp b).symm ((modelChart hg hp b) ((modelChart hg hp a).symm y)) =
      (modelChart hg hp a).symm y := (modelChart hg hp b).left_inv hy.2
  rw [hli]
  change (modelSrcTriv hg hp b ((modelChart hg hp a).symm y)
    (complexEndo I (g.u p ((g.D.norm p).ν ((modelChart hg hp a).symm y)))
      (modelTgtRatio hg hp a b ((modelChart hg hp a).symm y))
      ((modelSrcTriv hg hp a ((modelChart hg hp a).symm y)).symm e_c))) r = _
  simp [complexEndo_apply, map_sub, map_smul]

/-- Smooth source `BundleCocycle` on `modelChartSystem hg hp`. -/
def modelSrcCocycle {I : Context} {g : G I} (hg : g.Good) {p : g.D.P} (hp : p ∈ g.D.Ω) :
    BundleCocycle (modelChartSystem hg hp) (G.UnitFrame (I := I)) where
  trans := modelSrcTrans hg hp
  trans_self a x _ := modelSrcTrans_self hg hp a x
  trans_comp a b c x _ _ _ := modelSrcTrans_comp hg hp a b c x
  contDiffOn_trans a b := (modelSrcTrans_contDiffOn hg hp a b).of_le (WithTop.coe_le_coe.mpr le_top)

/-- Smooth target `BundleCocycle` on `modelChartSystem hg hp`. -/
def modelTgtCocycle {I : Context} {g : G I} (hg : g.Good) {p : g.D.P} (hp : p ∈ g.D.Ω) :
    BundleCocycle (modelChartSystem hg hp) (G.UnitFrame (I := I)) where
  trans := modelTgtTrans hg hp
  trans_self a _ hx := modelTgtTrans_self hg hp a hx
  trans_comp a b c _ ha hb _ := modelTgtTrans_comp hg hp a b c ha hb
  contDiffOn_trans a b := (modelTgtTrans_contDiffOn hg hp a b).of_le (WithTop.coe_le_coe.mpr le_top)

lemma modelSrcCocycle_isSmooth {I : Context} {g : G I} (hg : g.Good) {p : g.D.P} (hp : p ∈ g.D.Ω) :
    (modelSrcCocycle hg hp).IsSmooth :=
  fun _ a b => (modelSrcTrans_contDiffOn hg hp a b).of_le (WithTop.coe_le_coe.mpr le_top)

lemma modelTgtCocycle_isSmooth {I : Context} {g : G I} (hg : g.Good) {p : g.D.P} (hp : p ∈ g.D.Ω) :
    (modelTgtCocycle hg hp).IsSmooth :=
  fun _ a b => (modelTgtTrans_contDiffOn hg hp a b).of_le (WithTop.coe_le_coe.mpr le_top)

end ImplicitAtlas.Impl.Full.GW.AtlasRegularity.GeometricFamily.Fredholm.NearbyIndex.Weighted.Model.Atlas
