import Mathlib
import ImplicitAtlas.Impl.Full.GW.AtlasRegularity.GeometricFamily.Fredholm.NearbyIndex.Weighted.Model.Spaces.TgtSurj.Collar
import ImplicitAtlas.Impl.Full.GW.AtlasRegularity.GeometricFamily.Fibres.Spaces.Target.Assemble.Basic

/-!
# Pointwise Reconstructed `(0,1)`-Form Section

Constructs the admissible section `reconstructedSec : Target.Assemble.Sec g p` from continuous
core representatives `coreRep` and periodic continuous end representatives `endRep`, and proves
exact pointwise readout on every punctured core and every cylindrical end strip.
-/

noncomputable section
open scoped Classical Manifold ContDiff Topology ENNReal BigOperators
open MeasureTheory Set Metric Topology Filter
open ImplicitAtlas.Full ImplicitAtlas.Full.GW ImplicitAtlas.Full.GW.AtlasFamily
open ImplicitAtlas.Full.GW.AtlasFamily.FredholmParts.Index.Weighted.Model
open ImplicitAtlas.Full.AN ImplicitAtlas.Full.EL
open ImplicitAtlas.Impl.Full.GW.AtlasRegularity.GeometricFamily.Fredholm.NearbyIndex.Weighted.Model.Atlas
open ImplicitAtlas.Impl.Full.GW.AtlasRegularity.GeometricFamily.Fredholm.NearbyIndex.Weighted.Model.Atlas.Basic
open ImplicitAtlas.Impl.Full.GW.AtlasRegularity.GeometricFamily.Fibres.Spaces.Target.Assemble

namespace ImplicitAtlas.Impl.Full.GW.AtlasRegularity.GeometricFamily.Fredholm.NearbyIndex.Weighted.Model.Spaces.TgtSurj

set_option maxHeartbeats 2000000
set_option maxRecDepth 2000

/-- Construct the unique `(j, J)`-antilinear map `ℂ →ₗ[ℝ] I.V` sending `v₀ ≠ 0` to `w₀`. -/
def mkAntilinear (I : Context) (x : I.X) (v₀ : ℂ) (w₀ : I.V) : ℂ →ₗ[ℝ] I.V where
  toFun v := complexEndo I x (v / v₀) w₀
  map_add' u v := by
    simp only [add_div, complexEndo_apply, Complex.add_re, Complex.add_im, add_smul]; abel
  map_smul' r v := by
    simp only [RingHom.id_apply, Complex.real_smul, mul_div_assoc, complexEndo_apply,
      Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero,
      Complex.mul_im, add_zero, smul_sub, smul_smul]

lemma mkAntilinear_self (I : Context) (x : I.X) {v₀ : ℂ} (hv₀ : v₀ ≠ 0) (w₀ : I.V) :
    mkAntilinear I x v₀ w₀ v₀ = w₀ := by
  change complexEndo I x (v₀ / v₀) w₀ = w₀; rw [div_self hv₀, complexEndo_one]; rfl

lemma mkAntilinear_anti (I : Context) (x : I.X) (v₀ : ℂ) (w₀ : I.V) (v : ℂ) :
    mkAntilinear I x v₀ w₀ (Complex.I * v) = -I.J.ac.endo x (mkAntilinear I x v₀ w₀ v) := by
  change complexEndo I x (Complex.I * v / v₀) w₀ = -I.J.ac.endo x (complexEndo I x (v / v₀) w₀)
  rw [mul_div_assoc, ← complexEndo_mul, LinearMap.comp_apply]; simp [complexEndo_apply]

lemma antilinear_eq_mkAntilinear (I : Context) (x : I.X) (l : ℂ →ₗ[ℝ] I.V)
    (hanti : ∀ v : ℂ, l (Complex.I * v) = -I.J.ac.endo x (l v))
    {v₀ : ℂ} (hv₀ : v₀ ≠ 0) : l = mkAntilinear I x v₀ (l v₀) := by
  apply LinearMap.ext; intro v
  have hv : v = (v / v₀) * v₀ := (div_mul_cancel₀ v hv₀).symm
  conv_lhs => rw [hv]
  exact complexEndo_antilinear I x l hanti (v / v₀) v₀

lemma endRep_intShift {I : Context} {S : Set PlaneCoord} {f : PlaneCoord → I.R}
    (hshift : ∀ z ∈ S, ∀ k : ℤ, z + (k : ℝ) • planeDir 0 ∈ S)
    (hper : ∀ y ∈ S, f (y + planeDir 0) = f y) {y : PlaneCoord} (hy : y ∈ S) (m : ℤ) :
    f (y + (m : ℝ) • planeDir 0) = f y := by
  induction m using Int.induction_on with
  | hz => simp
  | hp k ih =>
    have h1 : y + (((k : ℤ) + 1 : ℤ) : ℝ) • planeDir 0 =
        (y + ((k : ℤ) : ℝ) • planeDir 0) + planeDir 0 := by
      push_cast; rw [add_smul, one_smul, add_assoc]
    rw [h1, hper _ (hshift y hy k), ih]
  | hn k ih =>
    have h1 : (y + ((-(k : ℤ) - 1 : ℤ) : ℝ) • planeDir 0) + planeDir 0 =
        y + ((-(k : ℤ) : ℤ) : ℝ) • planeDir 0 := by
      push_cast; rw [sub_smul, one_smul, add_assoc, sub_add_cancel]
    have h2 := hper _ (hshift y hy (-(k : ℤ) - 1))
    rw [h1] at h2; exact h2.symm.trans ih

lemma cyl_add_intShift {I : Context} {g : G I} (hg : g.Good) {p : g.D.P} (hp : p ∈ g.D.Ω)
    (e : NodeEnd g p) {y : PlaneCoord} (hy : 0 < y 1) (m : ℤ) :
    g.c.cyl p e.1.1 e.1.2 (y + (m : ℝ) • planeDir 0) = g.c.cyl p e.1.1 e.1.2 y := by
  have hy' : 0 < (y + (m : ℝ) • planeDir 0) 1 := by
    simpa [planeDir, EuclideanSpace.single_apply] using hy
  rw [← nodeDiscMap_endToDisc hg hp e hy', ← nodeDiscMap_endToDisc hg hp e hy]
  congr 1; exact (endToDisc_eq_iff _ _).mpr ⟨m, rfl⟩

lemma deriv_cyl_add_intShift {I : Context} {g : G I} (hg : g.Good) {p : g.D.P} (hp : p ∈ g.D.Ω)
    (e : NodeEnd g p) {y : PlaneCoord} (hy : 0 < y 1) (m : ℤ) (v : PlaneCoord) :
    g.deriv p (g.c.cyl p e.1.1 e.1.2) (y + (m : ℝ) • planeDir 0) v =
      g.deriv p (g.c.cyl p e.1.1 e.1.2) y v := by
  let s : PlaneCoord := (m : ℝ) • planeDir 0
  have hopen : IsOpen {w : PlaneCoord | (0 : ℝ) < w 1} :=
    isOpen_lt continuous_const (EuclideanSpace.proj (1 : Fin 2) : PlaneCoord →L[ℝ] ℝ).continuous
  have hev : (fun w => g.c.cyl p e.1.1 e.1.2 (w + s)) =ᶠ[𝓝 y] g.c.cyl p e.1.1 e.1.2 := by
    filter_upwards [hopen.mem_nhds hy] with w hw; exact cyl_add_intShift hg hp e hw m
  have hwide : y + s ∈ wide (p.1 e.1.1) := by
    refine ⟨?_, Or.inl e.2⟩
    have : (y + s) 1 = y 1 := by simp [s, planeDir, EuclideanSpace.single_apply]
    linarith
  have hopen_wide : IsOpen (wide (p.1 e.1.1)) := by
    have : wide (p.1 e.1.1) = {w : PlaneCoord | -(1 : ℝ) / 4 < w 1} := by ext w; simp [wide, e.2]
    rw [this]; exact isOpen_lt continuous_const (EuclideanSpace.proj (1 : Fin 2) : PlaneCoord →L[ℝ] ℝ).continuous
  have hmd1 : MDifferentiableAt 𝓘(ℝ, PlaneCoord) 𝓘(ℝ, ℂ) (g.c.cyl p e.1.1 e.1.2) (y + s) :=
    (((hg.2.2.1.2 p hp).2.2 e.1.1).2.2.2 e.1.2 |>.1.contMDiffAt (hopen_wide.mem_nhds hwide)).mdifferentiableAt (by simp)
  have hmd2 : MDifferentiableAt 𝓘(ℝ, PlaneCoord) 𝓘(ℝ, PlaneCoord) (fun w => w + s) y :=
    ((hasFDerivAt_id y).add_const s).differentiableAt.mdifferentiableAt
  have hcomp := mfderiv_comp (I := 𝓘(ℝ, PlaneCoord)) (I' := 𝓘(ℝ, PlaneCoord)) (I'' := 𝓘(ℝ, ℂ)) y hmd1 hmd2
  have hmf_add : mfderiv 𝓘(ℝ, PlaneCoord) 𝓘(ℝ, PlaneCoord) (fun w => w + s) y = ContinuousLinearMap.id ℝ PlaneCoord := by
    rw [mfderiv_eq_fderiv]; exact ((hasFDerivAt_id y).add_const s).fderiv
  have hEqv := congrArg (fun L => L v) (hev.mfderiv_eq :
    mfderiv 𝓘(ℝ, PlaneCoord) 𝓘(ℝ, ℂ) (g.c.cyl p e.1.1 e.1.2 ∘ fun w => w + s) y =
      mfderiv 𝓘(ℝ, PlaneCoord) 𝓘(ℝ, ℂ) (g.c.cyl p e.1.1 e.1.2) y)
  change mfderiv 𝓘(ℝ, PlaneCoord) 𝓘(ℝ, ℂ) (g.c.cyl p e.1.1 e.1.2 ∘ fun w => w + s) y v =
    mfderiv 𝓘(ℝ, PlaneCoord) 𝓘(ℝ, ℂ) (g.c.cyl p e.1.1 e.1.2) y v at hEqv
  rw [hcomp, hmf_add] at hEqv; exact hEqv

lemma mem_endStrip_iff {I : Context} {g : G I} (hg : g.Good) {p : g.D.P} (hp : p ∈ g.D.Ω)
    (e : NodeEnd g p) (y : PlaneCoord) :
    y ∈ ((modelWeightedAtlasData hg hp).dummyData.endData e).region.strip ↔ 1 < y 1 := by
  change y ∈ (EndDirection.region EndDirection.positive 1).strip ↔ 1 < y 1
  simp [EndDirection.region, CylinderRegion.strip]

lemma mem_endCollar_iff {I : Context} {g : G I} (hg : g.Good) {p : g.D.P} (hp : p ∈ g.D.Ω)
    (e : NodeEnd g p) (y : PlaneCoord) :
    y ∈ ((modelWeightedAtlasData hg hp).dummyData.endData e).collar ↔ 1 < y 1 ∧ y 1 < 2 := by
  simp [WeightedAtlasData.dummyData, WeightedAtlasData.toData, modelWeightedAtlasData,
    modelEndGeom, WeightedEndGeom.toCylindricalEnd, EndDirection.region,
    CylinderRegion.collarStrip, CylinderRegion.distance, sub_pos]
  intro _; constructor <;> intro h <;> linarith

lemma cyl_mem_filledDiscSurf {I : Context} {g : G I} (hg : g.Good) {p : g.D.P} (hp : p ∈ g.D.Ω)
    (e : NodeEnd g p) {y : PlaneCoord}
    (hy : y ∈ ((modelWeightedAtlasData hg hp).dummyData.endData e).region.strip) :
    g.c.cyl p e.1.1 e.1.2 y ∈ ((modelWeightedAtlasData hg hp).dummyData.endData e).filledDiscSurf := by
  have hy1 : 1 < y 1 := (mem_endStrip_iff hg hp e y).mp hy
  refine ⟨endToDisc y, ?_, nodeDiscMap_endToDisc hg hp e (by linarith)⟩
  by_cases h2 : y 1 < 2
  · exact Or.inr ⟨y, (mem_endCollar_iff hg hp e y).mpr ⟨hy1, h2⟩, rfl⟩
  · push_neg at h2; refine Or.inl ?_
    change endToDisc y ∈ Metric.closedBall (0 : PlaneCoord) (Real.exp (-2))
    simp only [Metric.mem_closedBall, dist_zero_right, norm_endToDisc, Real.exp_le_exp]; linarith

lemma deriv_cyl_ne_zero {I : Context} {g : G I} (hg : g.Good) {p : g.D.P} (hp : p ∈ g.D.Ω)
    (e : NodeEnd g p) {y : PlaneCoord} (hy : 0 < y 1) :
    g.deriv p (g.c.cyl p e.1.1 e.1.2) y (planeDir 1) ≠ 0 := by
  have hwide : y ∈ wide (p.1 e.1.1) := ⟨by linarith, Or.inl e.2⟩
  have hbij := ((((hg.2.2.1.2 p hp).2.2 e.1.1).2.2.2 e.1.2).2 y hwide).2.2.1
  intro h0
  have hdir_ne : (planeDir 1 : PlaneCoord) ≠ 0 := fun h => by
    have := congrArg (fun v : PlaneCoord => v 1) h
    simp [planeDir, EuclideanSpace.single_apply] at this
  exact hdir_ne (hbij.1 (by rw [map_zero]; exact h0))

/-- Anchored trivialization at a node end as a `LinearEquiv`. -/
def endAnchoredEquiv {I : Context} {g : G I} (hg : g.Good) {p : g.D.P} (hp : p ∈ g.D.Ω)
    (e : NodeEnd g p) (z : g.D.Riem p) : I.V ≃ₗ[ℝ] I.R :=
  modelSrcTriv hg hp (.inr (.inl e)) z

/-- Reconstruct a global `(0,1)`-form section from core and end representatives. -/
def reconstructedSec {I : Context} {g : G I} (hg : g.Good) {p : g.D.P} (hp : p ∈ g.D.Ω)
    (coreRep : (modelWeightedAtlasData hg hp).A → PlaneCoord → I.R)
    (endRep : NodeEnd g p → PlaneCoord → I.R) : Sec g p := fun z =>
  let A := modelWeightedAtlasData hg hp; let D := A.dummyData
  @dite _ (((g.D.norm p).ν z).val ∈ g.D.reg) (Classical.propDecidable _) (fun _ =>
    @dite _ (∃ a : A.A, z ∈ (A.S.chart a).source ∧ A.S.chart a z ∈ D.puncturedCore a)
      (Classical.propDecidable _) (fun hcore =>
        let a := hcore.choose
        mkAntilinear I (g.u p ((g.D.norm p).ν z)) (A.tgtVec a z)
          ((A.tgtTriv a z).symm (coreRep a (A.S.chart a z))))
      (fun _ =>
        @dite _ (∃ (e : NodeEnd g p) (y : PlaneCoord),
            y ∈ (D.endData e).region.strip ∧ g.c.cyl p e.1.1 e.1.2 y = z)
          (Classical.propDecidable _) (fun hend =>
            let e := hend.choose; let y := hend.choose_spec.choose
            mkAntilinear I (g.u p ((g.D.norm p).ν z))
              (g.deriv p (g.c.cyl p e.1.1 e.1.2) y (planeDir 1))
              ((endAnchoredEquiv hg hp e z).symm (endRep e y)))
          (fun _ => 0)))
    (fun _ => 0)

lemma reconstructedSec_admiss {I : Context} {g : G I} (hg : g.Good) {p : g.D.P} (hp : p ∈ g.D.Ω)
    (coreRep : (modelWeightedAtlasData hg hp).A → PlaneCoord → I.R)
    (endRep : NodeEnd g p → PlaneCoord → I.R) (z : g.D.Riem p) :
    reconstructedSec hg hp coreRep endRep z ∈ admiss g p z := by
  classical
  let A := modelWeightedAtlasData hg hp; let D := A.dummyData
  unfold reconstructedSec; dsimp only
  by_cases hreg : ((g.D.norm p).ν z).val ∈ g.D.reg
  · rw [dif_pos hreg]
    by_cases hcore : ∃ a : A.A, z ∈ (A.S.chart a).source ∧ A.S.chart a z ∈ D.puncturedCore a
    · rw [dif_pos hcore]; exact ⟨fun hn => absurd hreg hn, mkAntilinear_anti _ _ _ _⟩
    · rw [dif_neg hcore]
      rcases Classical.em (∃ (e : NodeEnd g p) (y : PlaneCoord),
          y ∈ (D.endData e).region.strip ∧ g.c.cyl p e.1.1 e.1.2 y = z) with hend | hend
      · rw [@dif_pos _ (Classical.propDecidable _) hend]; exact ⟨fun hn => absurd hreg hn, mkAntilinear_anti _ _ _ _⟩
      · rw [@dif_neg _ (Classical.propDecidable _) hend]; exact ⟨fun _ => rfl, fun _ => by simp⟩
  · rw [dif_neg hreg]; exact ⟨fun _ => rfl, fun _ => by simp⟩

lemma reconstructedSec_core_readout {I : Context} {g : G I} (hg : g.Good) {p : g.D.P}
    (hp : p ∈ g.D.Ω)
    {coreRep : (modelWeightedAtlasData hg hp).A → PlaneCoord → I.R}
    {endRep : NodeEnd g p → PlaneCoord → I.R}
    (hcompat : ∀ (a b : (modelWeightedAtlasData hg hp).A) (y : PlaneCoord),
      y ∈ (modelWeightedAtlasData hg hp).dummyData.puncturedCore a →
      ((modelWeightedAtlasData hg hp).S.chart a).symm y ∈
        ((modelWeightedAtlasData hg hp).S.chart b).source →
      (modelWeightedAtlasData hg hp).S.chart b
        (((modelWeightedAtlasData hg hp).S.chart a).symm y) ∈
        (modelWeightedAtlasData hg hp).dummyData.puncturedCore b →
      coreRep b ((modelWeightedAtlasData hg hp).S.chart b
        (((modelWeightedAtlasData hg hp).S.chart a).symm y)) =
        ((modelWeightedAtlasData hg hp).tgt.trans a b
          (((modelWeightedAtlasData hg hp).S.chart a).symm y)).mulVec (coreRep a y))
    (a : (modelWeightedAtlasData hg hp).A) {y : PlaneCoord}
    (hy : y ∈ (modelWeightedAtlasData hg hp).dummyData.puncturedCore a) :
    let A := modelWeightedAtlasData hg hp; let z := (A.S.chart a).symm y
    A.tgtTriv a z (reconstructedSec hg hp coreRep endRep z (A.tgtVec a z)) = coreRep a y := by
  let A := modelWeightedAtlasData hg hp; let D := A.dummyData; let z := (A.S.chart a).symm y
  have hy_tgt : y ∈ (A.S.chart a).target := (A.S.relCompact_core a).2 (subset_closure hy.1)
  have hz_src : z ∈ (A.S.chart a).source := (A.S.chart a).map_target hy_tgt
  have hrinv : A.S.chart a z = y := (A.S.chart a).right_inv hy_tgt
  have hz_reg : ((g.D.norm p).ν z).val ∈ g.D.reg :=
    A.coreSurf_reg z (fun e he => hy.2 ⟨_, ⟨e, rfl⟩, he⟩)
  have hcore_ex : ∃ b : A.A, z ∈ (A.S.chart b).source ∧ A.S.chart b z ∈ D.puncturedCore b :=
    ⟨a, hz_src, by rwa [hrinv]⟩
  have hsec : reconstructedSec hg hp coreRep endRep z =
      mkAntilinear I (g.u p ((g.D.norm p).ν z)) (A.tgtVec hcore_ex.choose z)
        ((A.tgtTriv hcore_ex.choose z).symm (coreRep hcore_ex.choose (A.S.chart hcore_ex.choose z))) := by
    unfold reconstructedSec; dsimp only; rw [dif_pos hz_reg, dif_pos hcore_ex]
  let b := hcore_ex.choose
  have hb_src : z ∈ (A.S.chart b).source := hcore_ex.choose_spec.1
  have hb_pc : A.S.chart b z ∈ D.puncturedCore b := hcore_ex.choose_spec.2
  change A.tgtTriv a z (reconstructedSec hg hp coreRep endRep z (A.tgtVec a z)) = coreRep a y
  rw [hsec]
  have hanti := mkAntilinear_anti I (g.u p ((g.D.norm p).ν z)) (A.tgtVec b z)
    ((A.tgtTriv b z).symm (coreRep b (A.S.chart b z)))
  rw [A.tgtTriv_trans b a z hb_src hz_src _ hanti, mkAntilinear_self _ _ (A.tgtVec_ne b z hb_src),
    LinearEquiv.apply_symm_apply]
  have hli : (A.S.chart b).symm (A.S.chart b z) = z := (A.S.chart b).left_inv hb_src
  have hc := (hcompat b a (A.S.chart b z) hb_pc (by rwa [hli]) (by rwa [hli, hrinv])).symm
  dsimp only [A, z] at hli hrinv ⊢; rw [hli, hrinv] at hc; exact hc

lemma reconstructedSec_end_readout {I : Context} {g : G I} (hg : g.Good) {p : g.D.P}
    (hp : p ∈ g.D.Ω)
    {coreRep : (modelWeightedAtlasData hg hp).A → PlaneCoord → I.R}
    {endRep : NodeEnd g p → PlaneCoord → I.R}
    (hcompat : ∀ (a b : (modelWeightedAtlasData hg hp).A) (y : PlaneCoord),
      y ∈ (modelWeightedAtlasData hg hp).dummyData.puncturedCore a →
      ((modelWeightedAtlasData hg hp).S.chart a).symm y ∈
        ((modelWeightedAtlasData hg hp).S.chart b).source →
      (modelWeightedAtlasData hg hp).S.chart b
        (((modelWeightedAtlasData hg hp).S.chart a).symm y) ∈
        (modelWeightedAtlasData hg hp).dummyData.puncturedCore b →
      coreRep b ((modelWeightedAtlasData hg hp).S.chart b
        (((modelWeightedAtlasData hg hp).S.chart a).symm y)) =
        ((modelWeightedAtlasData hg hp).tgt.trans a b
          (((modelWeightedAtlasData hg hp).S.chart a).symm y)).mulVec (coreRep a y))
    (hend_per : ∀ e : NodeEnd g p, ∀ y ∈ ((modelWeightedAtlasData hg hp).dummyData.endData e).region.strip,
      endRep e (y + planeDir 0) = endRep e y)
    (hcollar : ∀ e : NodeEnd g p, ∀ y ∈ ((modelWeightedAtlasData hg hp).dummyData.endData e).collar,
      coreRep (.inr (.inl e)) (endToDisc y) = (nodeTgtFrame g e.1.1 y).mulVec (endRep e y))
    (e : NodeEnd g p) {y : PlaneCoord}
    (hy : y ∈ ((modelWeightedAtlasData hg hp).dummyData.endData e).region.strip) :
    g.anchored p e.1.1 e.1.2 y
      (reconstructedSec hg hp coreRep endRep (g.c.cyl p e.1.1 e.1.2 y)
        (g.deriv p (g.c.cyl p e.1.1 e.1.2) y (planeDir 1))) = endRep e y := by
  let A := modelWeightedAtlasData hg hp; let D := A.dummyData; let z := g.c.cyl p e.1.1 e.1.2 y
  have hy1 : 1 < y 1 := (mem_endStrip_iff hg hp e y).mp hy
  have hz_reg : ((g.D.norm p).ν z).val ∈ g.D.reg := A.end_strip_cover e y hy
  by_cases h2 : y 1 < 2
  · have hy_col : y ∈ (D.endData e).collar := (mem_endCollar_iff hg hp e y).mpr ⟨hy1, h2⟩
    have hpc : endToDisc y ∈ D.puncturedCore (.inr (.inl e)) :=
      endToDisc_mem_puncturedCore hg hp e hy_col
    have hcore_read := reconstructedSec_core_readout hg hp (endRep := endRep) hcompat (.inr (.inl e)) hpc
    dsimp only at hcore_read
    have hz_eq : (A.S.chart (.inr (.inl e))).symm (endToDisc y) = z :=
      nodeDiscMap_endToDisc hg hp e (by linarith)
    rw [hz_eq] at hcore_read
    have hframe := A.end_tgtFrame_eq e y hy_col (reconstructedSec hg hp coreRep endRep z)
      (reconstructedSec_admiss hg hp coreRep endRep z).2
    change (A.tgtTriv (.inr (.inl e)) z)
        (reconstructedSec hg hp coreRep endRep z (A.tgtVec (.inr (.inl e)) z)) =
      (nodeTgtFrame g e.1.1 y).mulVec
        (g.anchored p e.1.1 e.1.2 y (reconstructedSec hg hp coreRep endRep z
          (g.deriv p (g.c.cyl p e.1.1 e.1.2) y (planeDir 1)))) at hframe
    have hmul : (nodeTgtFrame g e.1.1 y).mulVec
        (g.anchored p e.1.1 e.1.2 y (reconstructedSec hg hp coreRep endRep z
          (g.deriv p (g.c.cyl p e.1.1 e.1.2) y (planeDir 1)))) =
        (nodeTgtFrame g e.1.1 y).mulVec (endRep e y) := by
      rw [← hframe, hcore_read, hcollar e y hy_col]
    simpa [Matrix.mulVec_mulVec, nodeTgtFrame_inv_mul] using
      congrArg (nodeTgtFrameInv g e.1.1 y).mulVec hmul
  · push_neg at h2
    have hz_exc : z ∈ D.excisedSurf := by
      refine ⟨_, ⟨e, rfl⟩, endToDisc y, ?_, nodeDiscMap_endToDisc hg hp e (by linarith)⟩
      change endToDisc y ∈ Metric.closedBall (0 : PlaneCoord) (Real.exp (-2))
      simp only [Metric.mem_closedBall, dist_zero_right, norm_endToDisc, Real.exp_le_exp]; linarith
    have hnot_core : ¬ ∃ a : A.A, z ∈ (A.S.chart a).source ∧ A.S.chart a z ∈ D.puncturedCore a := by
      rintro ⟨a, ha_src, ha_pc⟩; apply ha_pc.2
      change (A.S.chart a).symm (A.S.chart a z) ∈ D.excisedSurf; rwa [(A.S.chart a).left_inv ha_src]
    have hend_ex : ∃ (e' : NodeEnd g p) (y' : PlaneCoord),
        y' ∈ (D.endData e').region.strip ∧ g.c.cyl p e'.1.1 e'.1.2 y' = z := ⟨e, y, hy, rfl⟩
    have hsec : reconstructedSec hg hp coreRep endRep z =
        mkAntilinear I (g.u p ((g.D.norm p).ν z))
          (g.deriv p (g.c.cyl p hend_ex.choose.1.1 hend_ex.choose.1.2)
            hend_ex.choose_spec.choose (planeDir 1))
          ((endAnchoredEquiv hg hp hend_ex.choose z).symm
            (endRep hend_ex.choose hend_ex.choose_spec.choose)) := by
      unfold reconstructedSec; dsimp only
      rw [dif_pos hz_reg, dif_neg hnot_core, @dif_pos _ (Classical.propDecidable _) hend_ex]
    let e' := hend_ex.choose; let y' := hend_ex.choose_spec.choose
    have hy'_strip : y' ∈ (D.endData e').region.strip := hend_ex.choose_spec.choose_spec.1
    have hy'_eq : g.c.cyl p e'.1.1 e'.1.2 y' = z := hend_ex.choose_spec.choose_spec.2
    have he_eq : e' = e := by
      by_contra hne
      exact Set.disjoint_left.mp (A.ends_disjoint hne)
        (cyl_mem_filledDiscSurf hg hp e' hy'_strip)
        (by rw [hy'_eq]; exact cyl_mem_filledDiscSurf hg hp e hy)
    have hy'1 : 1 < y' 1 := (mem_endStrip_iff hg hp e' y').mp hy'_strip
    have hdisc_eq : endToDisc y' = endToDisc y := by
      have hmap : nodeDiscMap hg hp e (endToDisc y') = nodeDiscMap hg hp e (endToDisc y) := by
        rw [nodeDiscMap_endToDisc hg hp e (by linarith), nodeDiscMap_endToDisc hg hp e (by linarith)]
        have hcyl_eq : g.c.cyl p e.1.1 e.1.2 y' = g.c.cyl p e'.1.1 e'.1.2 y' := by rw [he_eq]
        rw [hcyl_eq]; exact hy'_eq
      have h1 : endToDisc y' ∈ disk 1 := by
        simp only [disk, Metric.mem_ball, dist_zero_right, norm_endToDisc]
        exact Real.exp_lt_one_iff.mpr (by linarith)
      have h2' : endToDisc y ∈ disk 1 := by
        simp only [disk, Metric.mem_ball, dist_zero_right, norm_endToDisc]
        exact Real.exp_lt_one_iff.mpr (by linarith)
      have := congrArg (nodeDiscChart hg hp e) hmap
      change (nodeDiscChart hg hp e) ((nodeDiscChart hg hp e).symm (endToDisc y')) =
        (nodeDiscChart hg hp e) ((nodeDiscChart hg hp e).symm (endToDisc y)) at this
      rwa [(nodeDiscChart hg hp e).right_inv h1, (nodeDiscChart hg hp e).right_inv h2'] at this
    obtain ⟨m, hm⟩ := (endToDisc_eq_iff y' y).mp hdisc_eq
    have hderiv_eq : g.deriv p (g.c.cyl p e.1.1 e.1.2) y' (planeDir 1) =
        g.deriv p (g.c.cyl p e.1.1 e.1.2) y (planeDir 1) := by
      rw [hm]; exact deriv_cyl_add_intShift hg hp e (by linarith) m (planeDir 1)
    have hshift_e : ∀ w ∈ (D.endData e).region.strip, ∀ k : ℤ,
        w + (k : ℝ) • planeDir 0 ∈ (D.endData e).region.strip := fun w hw k => by
      rw [mem_endStrip_iff hg hp e] at hw ⊢
      simpa [planeDir, EuclideanSpace.single_apply] using hw
    have hendRep_eq : endRep e y' = endRep e y := by
      rw [hm]; exact endRep_intShift hshift_e (hend_per e) hy m
    change endAnchoredEquiv hg hp e z
      (reconstructedSec hg hp coreRep endRep z
        (g.deriv p (g.c.cyl p e.1.1 e.1.2) y (planeDir 1))) = endRep e y
    rw [hsec]
    change endAnchoredEquiv hg hp e z
      (mkAntilinear I (g.u p ((g.D.norm p).ν z))
        (g.deriv p (g.c.cyl p e'.1.1 e'.1.2) y' (planeDir 1))
        ((endAnchoredEquiv hg hp e' z).symm (endRep e' y'))
        (g.deriv p (g.c.cyl p e.1.1 e.1.2) y (planeDir 1))) = endRep e y
    rw [he_eq, hderiv_eq, hendRep_eq,
      mkAntilinear_self _ _ (deriv_cyl_ne_zero hg hp e (by linarith)),
      LinearEquiv.apply_symm_apply]

end ImplicitAtlas.Impl.Full.GW.AtlasRegularity.GeometricFamily.Fredholm.NearbyIndex.Weighted.Model.Spaces.TgtSurj
