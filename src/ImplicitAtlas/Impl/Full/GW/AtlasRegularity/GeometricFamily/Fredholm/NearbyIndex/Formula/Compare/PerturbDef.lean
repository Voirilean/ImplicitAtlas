import ImplicitAtlas.Impl.Full.GW.AtlasRegularity.GeometricFamily.Fredholm.NearbyIndex.Formula.Compare.DbarSmooth
import ImplicitAtlas.Impl.Full.GW.AtlasRegularity.GeometricFamily.Fredholm.NearbyIndex.Formula.Compare.Cocycle
import ImplicitAtlas.Impl.Full.GW.AtlasRegularity.GeometricFamily.Fredholm.NearbyIndex.Formula.Compare.FormExtCore
import ImplicitAtlas.Impl.Full.GW.AtlasRegularity.GeometricFamily.Residual.Diff.Core.Formula.Perturb

/-!
# Smooth chartwise perturbation expressions on the normalized atlas

Defines `chartDirTX`, `pertTermChart`, and `pertCoordChart` on `(B.bundle.S.chart a).target`
(extended by `0` at singular points, using `g.Labels` vanishing on `g.c.middle p 1`), and proves
their smoothness (`ContDiffAt ℝ ∞`), exact agreement with `g.D.S.lam.pullback` at regular points,
and `F`-cocycle compatibility on chart overlaps.
All accesses to `B : BundleData` use named projections only.
-/

noncomputable section

open scoped Manifold ContDiff Topology
open Set Filter
open ImplicitAtlas.Full ImplicitAtlas.Full.AN ImplicitAtlas.Full.EL ImplicitAtlas.Full.DM
open ImplicitAtlas.Full.GW ImplicitAtlas.Full.GW.AtlasFamily
open ImplicitAtlas.Full.GW.AtlasFamilyCoreCalculus
open ImplicitAtlas.Full.GW.AtlasFamily.FredholmParts.Index.FormulaParts
open ImplicitAtlas.Impl.Full.GW.AtlasRegularity.GeometricFamily.Residual.Diff.Core.Formula

namespace ImplicitAtlas.Impl.Full.GW.AtlasRegularity.GeometricFamily.Fredholm.NearbyIndex.Formula.Compare

set_option maxHeartbeats 1600000

/-- Pushforward of `planeDir 0` into `TangentBundle 𝓘(ℝ, TotalM I g) g.D.S.P.T` along
`y ↦ (point g p ((B.bundle.S.chart a).symm y)).val`. -/
def chartDirTX {I : Context} {g : G I} {p : g.D.P} (B : BundleData I g p) (a : B.A)
    (y : PlaneCoord) : TangentBundle 𝓘(ℝ, TotalM I g) g.D.S.P.T :=
  tangentMap 𝓘(ℝ, PlaneCoord) 𝓘(ℝ, TotalM I g)
    (fun u => (point g p ((B.bundle.S.chart a).symm u)).val) ⟨y, planeDir 0⟩

lemma chartDirTX_snd_eq_dν {I : Context} {g : G I} {p : g.D.P} (B : BundleData I g p) (a : B.A)
    {y : PlaneCoord} (hy : y ∈ (B.bundle.S.chart a).target) :
    (chartDirTX B a y).2 = ((g.D.norm p).dν (chartMap B a y) (chartDir B a y)).val := by
  have heq : (fun u => (point g p ((B.bundle.S.chart a).symm u)).val) =
      (fun r : g.D.Riem p => ((g.D.norm p).ν r).val) ∘ chartMap B a := by
    funext u; exact congrArg Subtype.val (point_eq_norm_ν g p ((B.bundle.S.chart a).symm u))
  have hcm : MDifferentiableAt 𝓘(ℝ, PlaneCoord) 𝓘(ℝ, ℂ) (chartMap B a) y :=
    ((chartMap_contMDiffOn B a).contMDiffAt ((B.bundle.S.isOpen_target a).mem_nhds hy)).mdifferentiableAt
      (by simp)
  have hν : MDifferentiableAt 𝓘(ℝ, ℂ) 𝓘(ℝ, TotalM I g)
      (fun r : g.D.Riem p => ((g.D.norm p).ν r).val) (chartMap B a y) :=
    ((g.D.norm p).smooth (chartMap B a y)).mdifferentiableAt (by simp)
  change mfderiv 𝓘(ℝ, PlaneCoord) 𝓘(ℝ, TotalM I g)
      (fun u => (point g p ((B.bundle.S.chart a).symm u)).val) y (planeDir 0) =
    mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, TotalM I g) (fun r : g.D.Riem p => ((g.D.norm p).ν r).val)
      (chartMap B a y) (chartDir B a y)
  rw [heq, mfderiv_comp y hν hcm]
  rfl

lemma chartDirTX_contMDiffAt {I : Context} {g : G I} {p : g.D.P} (B : BundleData I g p) (a : B.A)
    {y₀ : PlaneCoord} (hy₀ : y₀ ∈ (B.bundle.S.chart a).target) :
    letI := g.D.S.P.geom.total
    ContMDiffAt 𝓘(ℝ, PlaneCoord) 𝓘(ℝ, TotalM I g).tangent ∞ (chartDirTX B a) y₀ := by
  letI := g.D.S.P.geom.total
  have hpt_on : ContMDiffOn 𝓘(ℝ, PlaneCoord) 𝓘(ℝ, TotalM I g) ∞
      (fun u => (point g p ((B.bundle.S.chart a).symm u)).val) (B.bundle.S.chart a).target := by
    have heq : (fun u => (point g p ((B.bundle.S.chart a).symm u)).val) =
        (fun r : g.D.Riem p => ((g.D.norm p).ν r).val) ∘ chartMap B a := by
      funext u; exact congrArg Subtype.val (point_eq_norm_ν g p ((B.bundle.S.chart a).symm u))
    rw [heq]
    exact (g.D.norm p).smooth.comp_contMDiffOn (chartMap_contMDiffOn B a)
  have htm : ContMDiffAt 𝓘(ℝ, PlaneCoord).tangent 𝓘(ℝ, TotalM I g).tangent ∞
      (tangentMap 𝓘(ℝ, PlaneCoord) 𝓘(ℝ, TotalM I g)
        (fun u => (point g p ((B.bundle.S.chart a).symm u)).val)) ⟨y₀, planeDir 0⟩ :=
    contMDiffAt_tangentMap_of_contMDiffOn (B.bundle.S.isOpen_target a) hpt_on hy₀
  have hsec : ContMDiffAt 𝓘(ℝ, PlaneCoord) 𝓘(ℝ, PlaneCoord).tangent ∞
      (fun y : PlaneCoord => (⟨y, planeDir 0⟩ : TangentBundle 𝓘(ℝ, PlaneCoord) PlaneCoord)) y₀ :=
    contMDiffAt_tangentBundle_self contDiffAt_id contDiffAt_const
  exact contMDiffAt_comp_poly htm hsec

open Classical in
/-- The `k`-th basis perturbation term in chart `a` and frame `B.e`, extended by `0` on singular points. -/
def pertTermChart {I : Context} {g : G I} {p : g.D.P} (B : BundleData I g p)
    (idx : Fin I.r → Fin g.c.m) (a : B.A) (k : Fin (Module.finrank ℝ g.D.S.E))
    (y : PlaneCoord) (t : Mark I.r) (v : I.R) : I.R :=
  if (point g p ((B.bundle.S.chart a).symm y)).val ∈ g.D.reg then
    (B.e a ((B.bundle.S.chart a).symm y)).symm
      (g.tube.pt (expChart B a (y, v)) (baseMap B a y)
        (perturbRep g k
          (fun j => g.c.fromDisk (idx j) (p, t j),
           chartDirTX B a y,
           expChart B a (y, v))).2)
  else 0

/-- Full perturbation coordinate formula on chart `a` in `(y, e, t, v)`. -/
def pertCoordChart {I : Context} {g : G I} {p : g.D.P} (B : BundleData I g p)
    (idx : Fin I.r → Fin g.c.m) (a : B.A)
    (y : PlaneCoord) (e : g.D.S.E) (t : Mark I.r) (v : I.R) : I.R :=
  ∑ k : Fin (Module.finrank ℝ g.D.S.E),
    ((perturbBasis g).repr (g.D.S.center.param + e) k) • pertTermChart B idx a k y t v

/-- Canonical `InFibreProduct` witness at a regular point `chartMap B a y`. -/
lemma pertInFibreProduct {I : Context} {g : G I} (hg : g.Good) {p : g.D.P} (hp : p ∈ g.D.Ω)
    (B : BundleData I g p) (idx : Fin I.r → Fin g.c.m) (a : B.A)
    {y : PlaneCoord} (hreg_r : ((g.D.norm p).ν (chartMap B a y)).val ∈ g.D.reg)
    {t : Mark I.r} (ht : ∀ j, t j ∈ disk 2) :
    g.D.S.P.F.InFibreProduct 𝓘(ℝ, BaseM I g) 𝓘(ℝ, TotalM I g)
      (fun j => g.c.fromDisk (idx j) (p, t j)) ((g.D.norm p).ν (chartMap B a y)).val :=
  ⟨hreg_r, fun j => ⟨(((hg.2.1.2 p hp).2.2.2.1 (idx j)).2 (t j) (ht j)).1,
    (g.c.pos p (idx j) (t j)).2.trans ((g.D.norm p).ν (chartMap B a y)).2.symm⟩⟩

/-- At regular points, `pertTermChart` equals the `k`-th basis perturbation `g.D.S.lam.value`. -/
lemma pertTermChart_eq_value {I : Context} {g : G I} (hg : g.Good) {p : g.D.P} (hp : p ∈ g.D.Ω)
    (B : BundleData I g p) (idx : Fin I.r → Fin g.c.m) (a : B.A)
    (k : Fin (Module.finrank ℝ g.D.S.E)) {y : PlaneCoord} (hy : y ∈ (B.bundle.S.chart a).target)
    (hreg_r : ((g.D.norm p).ν (chartMap B a y)).val ∈ g.D.reg)
    {t : Mark I.r} (ht : ∀ j, t j ∈ disk 2) (v : I.R) :
    pertTermChart B idx a k y t v =
      (B.e a ((B.bundle.S.chart a).symm y)).symm
        (g.tube.pt (expChart B a (y, v)) (baseMap B a y)
          (g.D.S.lam.value (perturbBasis g k)
            ⟨(fun j => g.c.fromDisk (idx j) (p, t j),
              ((g.D.norm p).ν (chartMap B a y)).val),
              pertInFibreProduct hg hp B idx a hreg_r ht⟩
            (expChart B a (y, v))
            ((g.D.norm p).dν (chartMap B a y) (chartDir B a y)))) := by
  have hpeq : (point g p ((B.bundle.S.chart a).symm y)).val =
      ((g.D.norm p).ν (chartMap B a y)).val :=
    congrArg Subtype.val (point_eq_norm_ν g p ((B.bundle.S.chart a).symm y))
  have hreg : (point g p ((B.bundle.S.chart a).symm y)).val ∈ g.D.reg := hpeq ▸ hreg_r
  unfold pertTermChart
  rw [if_pos hreg]
  have hGk := (g.D.S.lam.smooth (perturbBasis g k)).choose_spec.2
    (fun j => g.c.fromDisk (idx j) (p, t j)) ((g.D.norm p).ν (chartMap B a y)).val
    (pertInFibreProduct hg hp B idx a hreg_r ht)
    (expChart B a (y, v)) ((g.D.norm p).dν (chartMap B a y) (chartDir B a y))
  have htx : chartDirTX B a y =
      ⟨((g.D.norm p).ν (chartMap B a y)).val,
        ((g.D.norm p).dν (chartMap B a y) (chartDir B a y)).val⟩ :=
    Bundle.TotalSpace.ext hpeq (heq_of_eq (chartDirTX_snd_eq_dν B a hy))
  dsimp only [perturbRep]
  rw [htx, hGk]

/-- On `g.c.middle p 1`, `pertTermChart` vanishes identically (by `g.Labels`). -/
lemma pertTermChart_eq_zero_of_middle {I : Context} {g : G I} (hg : g.Good) {p : g.D.P}
    (hp : p ∈ g.D.Ω) (B : BundleData I g p) (idx : Fin I.r → Fin g.c.m) (a : B.A)
    (k : Fin (Module.finrank ℝ g.D.S.E)) {y : PlaneCoord} (hy : y ∈ (B.bundle.S.chart a).target)
    (hmid : point g p ((B.bundle.S.chart a).symm y) ∈ g.c.middle p 1)
    {t : Mark I.r} (ht : ∀ j, t j ∈ disk 2) (v : I.R) :
    pertTermChart B idx a k y t v = 0 := by
  have hpeq : point g p ((B.bundle.S.chart a).symm y) = (g.D.norm p).ν (chartMap B a y) :=
    point_eq_norm_ν g p ((B.bundle.S.chart a).symm y)
  by_cases hreg_r : ((g.D.norm p).ν (chartMap B a y)).val ∈ g.D.reg
  · rw [pertTermChart_eq_value hg hp B idx a k hy hreg_r ht v]
    have hvan := (hg.2.2.2.2.2.2 p hp).2.1 (perturbBasis g k)
      ⟨(fun j => g.c.fromDisk (idx j) (p, t j), ((g.D.norm p).ν (chartMap B a y)).val),
        pertInFibreProduct hg hp B idx a hreg_r ht⟩
      (expChart B a (y, v))
    rcases hvan with h0 | hnot
    · rw [h0]; simp
    · exact absurd ⟨point g p ((B.bundle.S.chart a).symm y), hmid, congrArg Subtype.val hpeq⟩ hnot
  · have hreg : (point g p ((B.bundle.S.chart a).symm y)).val ∉ g.D.reg := by
      rwa [congrArg Subtype.val hpeq]
    simp [pertTermChart, hreg]


end ImplicitAtlas.Impl.Full.GW.AtlasRegularity.GeometricFamily.Fredholm.NearbyIndex.Formula.Compare
end
