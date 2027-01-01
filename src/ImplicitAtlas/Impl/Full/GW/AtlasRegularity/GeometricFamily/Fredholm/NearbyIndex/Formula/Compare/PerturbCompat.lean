import ImplicitAtlas.Impl.Full.GW.AtlasRegularity.GeometricFamily.Fredholm.NearbyIndex.Formula.Compare.PerturbSmoothZ

/-!
# `F`-cocycle compatibility of `β_E` and `β_pt`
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

/-- `F`-cocycle compatibility of `pertTermChart B idx · k · t 0`. -/
lemma pertTermChart_compat_zero {I : Context} {g : G I} (hg : g.Good) {p : g.D.P} (hp : p ∈ g.D.Ω)
    (B : BundleData I g p) (idx : Fin I.r → Fin g.c.m) (k : Fin (Module.finrank ℝ g.D.S.E))
    {t : Mark I.r} (ht : ∀ j, t j ∈ disk 2) (a b : B.A) {y : PlaneCoord}
    (hy : y ∈ B.bundle.S.overlap a b) :
    pertTermChart B idx b k (B.bundle.S.change a b y) t 0 =
      (B.bundle.F.trans a b ((B.bundle.S.chart a).symm y)).mulVec
        (pertTermChart B idx a k y t 0) := by
  set z := (B.bundle.S.chart a).symm y
  set y' := B.bundle.S.change a b y
  have hy_a : y ∈ (B.bundle.S.chart a).target := hy.1
  have hz_b : z ∈ (B.bundle.S.chart b).source := hy.2
  have hy'_b : y' ∈ (B.bundle.S.chart b).target := (B.bundle.S.chart b).map_source hz_b
  have hsymm : (B.bundle.S.chart b).symm y' = z := (B.bundle.S.chart b).left_inv hz_b
  by_cases hreg_r : ((g.D.norm p).ν (chartMap B a y)).val ∈ g.D.reg
  · have hcm_eq : chartMap B b y' = chartMap B a y := by simp [chartMap, hsymm, z]
    have hreg_r' : ((g.D.norm p).ν (chartMap B b y')).val ∈ g.D.reg := by rwa [hcm_eq]
    rw [pertTermChart_eq_value hg hp B idx a k hy_a hreg_r ht 0,
      pertTermChart_eq_value hg hp B idx b k hy'_b hreg_r' ht 0]
    have hpt0_a : ∀ w : I.V, g.tube.pt (expChart B a (y, 0)) (baseMap B a y) w = w := fun w => by
      have h0 := hg.2.2.2.1.2.2.2.2.2.1 (baseMap B a y)
      have he : expChart B a (y, 0) = baseMap B a y := by simpa [expChart] using h0.2.1
      rw [he]; exact h0.2.2.2 w
    have hpt0_b : ∀ w : I.V, g.tube.pt (expChart B b (y', 0)) (baseMap B b y') w = w := fun w => by
      have h0 := hg.2.2.2.1.2.2.2.2.2.1 (baseMap B b y')
      have he : expChart B b (y', 0) = baseMap B b y' := by simpa [expChart] using h0.2.1
      rw [he]; exact h0.2.2.2 w
    simp only [hpt0_a, hpt0_b]
    have hbase_eq : baseMap B b y' = baseMap B a y := by simp [baseMap, hsymm, z]
    have hexp_a : expChart B a (y, 0) = baseMap B a y := by
      simpa [expChart] using (hg.2.2.2.1.2.2.2.2.2.1 (baseMap B a y)).2.1
    have hexp_b : expChart B b (y', 0) = baseMap B a y := by
      rw [← hbase_eq]; simpa [expChart] using (hg.2.2.2.1.2.2.2.2.2.1 (baseMap B b y')).2.1
    let dνL : ℂ →ₗ[ℝ] g.D.S.P.F.vertical 𝓘(ℝ, BaseM I g) 𝓘(ℝ, TotalM I g)
        ((g.D.norm p).ν (chartMap B a y)).val :=
      { toFun := fun v => (g.D.norm p).dν (chartMap B a y) v
        map_add' := fun u v => Subtype.ext (map_add _ u v)
        map_smul' := fun r u => Subtype.ext (map_smul _ r u) }
    let L0 : ℂ →ₗ[ℝ] TangentSpace 𝓘(ℝ, I.V) (baseMap B a y) :=
      (g.D.S.lam.value (perturbBasis g k)
        ⟨(fun j => g.c.fromDisk (idx j) (p, t j), ((g.D.norm p).ν (chartMap B a y)).val),
          pertInFibreProduct hg hp B idx a hreg_r ht⟩
        (baseMap B a y)).comp dνL
    let om : ℂ →ₗ[ℝ] I.V :=
      { toFun := fun v => L0 v
        map_add' := fun u v => map_add L0 u v
        map_smul' := fun r u => by simpa using map_smul L0 r u }
    have hanti : ∀ v : ℂ, om (Complex.I * v) = -(I.J.ac.endo (baseMap B a y) (om v)) := by
      intro v
      have hcomp := g.D.S.P.geom.compatible (g.D.base p) (chartMap B a y) hreg_r v
      have ha_lam := g.D.S.lam.antilinear (perturbBasis g k)
        ⟨(fun j => g.c.fromDisk (idx j) (p, t j), ((g.D.norm p).ν (chartMap B a y)).val),
          pertInFibreProduct hg hp B idx a hreg_r ht⟩
        (baseMap B a y) (dνL v)
      have hj_eq : (g.D.norm p).surface.j (chartMap B a y) v = Complex.I * v := by
        simp [NormalizingSurface.j]
      have hjv : dνL (Complex.I * v) =
          g.D.S.P.geom.j ((g.D.norm p).ν (chartMap B a y)).val hreg_r (dνL v) := by
        change (g.D.norm p).dν (chartMap B a y) (Complex.I * v) = _
        rw [← hj_eq]
        exact hcomp.symm
      let Lval := g.D.S.lam.value (perturbBasis g k)
        ⟨(fun j => g.c.fromDisk (idx j) (p, t j), ((g.D.norm p).ν (chartMap B a y)).val),
          pertInFibreProduct hg hp B idx a hreg_r ht⟩ (baseMap B a y)
      change Lval (dνL (Complex.I * v)) = -(I.J.ac.endo (baseMap B a y) (Lval (dνL v)))
      rw [hjv]; exact ha_lam
    have hcoc := antilinear_cocycle_F B a b hy om hanti
    have hval_r : ∀ (r₁ r₂ : g.D.Riem p)
        (h1 : g.D.S.P.F.InFibreProduct 𝓘(ℝ, BaseM I g) 𝓘(ℝ, TotalM I g)
          (fun j => g.c.fromDisk (idx j) (p, t j)) ((g.D.norm p).ν r₁).val)
        (h2 : g.D.S.P.F.InFibreProduct 𝓘(ℝ, BaseM I g) 𝓘(ℝ, TotalM I g)
          (fun j => g.c.fromDisk (idx j) (p, t j)) ((g.D.norm p).ν r₂).val)
        (x₁ x₂ : I.X) (v : ℂ), r₁ = r₂ → x₁ = x₂ →
        g.D.S.lam.value (perturbBasis g k)
          ⟨(fun j => g.c.fromDisk (idx j) (p, t j), ((g.D.norm p).ν r₁).val), h1⟩ x₁ ((g.D.norm p).dν r₁ v) =
        g.D.S.lam.value (perturbBasis g k)
          ⟨(fun j => g.c.fromDisk (idx j) (p, t j), ((g.D.norm p).ν r₂).val), h2⟩ x₂ ((g.D.norm p).dν r₂ v) := by
      rintro r _ h1 h2 x _ v rfl rfl; rfl
    have hL : (B.e b ((B.bundle.S.chart b).symm y')).symm
        (g.D.S.lam.value (perturbBasis g k)
          ⟨(fun j => g.c.fromDisk (idx j) (p, t j), ((g.D.norm p).ν (chartMap B b y')).val),
            pertInFibreProduct hg hp B idx b hreg_r' ht⟩
          (expChart B b (y', 0)) ((g.D.norm p).dν (chartMap B b y') (chartDir B b y'))) =
        (B.e b z).symm (om (chartDir B b y')) := by
      rw [hsymm, hval_r (chartMap B b y') (chartMap B a y) _
        (pertInFibreProduct hg hp B idx a hreg_r ht) (expChart B b (y', 0)) (baseMap B a y)
        (chartDir B b y') hcm_eq hexp_b]; rfl
    have hR : (B.e a z).symm
        (g.D.S.lam.value (perturbBasis g k)
          ⟨(fun j => g.c.fromDisk (idx j) (p, t j), ((g.D.norm p).ν (chartMap B a y)).val),
            pertInFibreProduct hg hp B idx a hreg_r ht⟩
          (expChart B a (y, 0)) ((g.D.norm p).dν (chartMap B a y) (chartDir B a y))) =
        (B.e a z).symm (om (chartDir B a y)) := by
      rw [hval_r (chartMap B a y) (chartMap B a y) _
        (pertInFibreProduct hg hp B idx a hreg_r ht) (expChart B a (y, 0)) (baseMap B a y)
        (chartDir B a y) rfl hexp_a]; rfl
    rw [hL, hR]; exact hcoc
  · have hreg : (point g p z).val ∉ g.D.reg := by
      rwa [congrArg Subtype.val (point_eq_norm_ν g p z)]
    have hreg' : (point g p ((B.bundle.S.chart b).symm y')).val ∉ g.D.reg := by rwa [hsymm]
    have hza_eq : (B.bundle.S.chart a).symm y = z := rfl
    simp only [pertTermChart, hza_eq, hreg, hreg', ↓reduceIte, Matrix.mulVec_zero]

lemma β_E_compat {I : Context} {g : G I} (hg : g.Good) {p : g.D.P} (hp : p ∈ g.D.Ω)
    (B : BundleData I g p) (idx : Fin I.r → Fin g.c.m) {t₀ : Mark I.r} (ht₀ : ∀ j, t₀ j ∈ disk 2)
    (k : Fin (Module.finrank ℝ g.D.S.E)) (a b : B.A) {y : PlaneCoord}
    (hy : y ∈ B.bundle.S.overlap a b) :
    β_E B idx t₀ k b (B.bundle.S.change a b y) =
      (B.bundle.F.trans a b ((B.bundle.S.chart a).symm y)).mulVec (β_E B idx t₀ k a y) :=
  pertTermChart_compat_zero hg hp B idx k ht₀ a b hy

lemma β_pt_compat {I : Context} {g : G I} (hg : g.Good) {p : g.D.P} (hp : p ∈ g.D.Ω)
    (B : BundleData I g p) (hS : SmoothFrame B) (idx : Fin I.r → Fin g.c.m)
    {t₀ : Mark I.r} (ht₀ : ∀ j, t₀ j ∈ disk 2) (j : Fin I.r) (c : Fin 2)
    (a b : B.A) {y : PlaneCoord} (hy : y ∈ B.bundle.S.overlap a b) :
    β_pt B idx t₀ j c b (B.bundle.S.change a b y) =
      (B.bundle.F.trans a b ((B.bundle.S.chart a).symm y)).mulVec (β_pt B idx t₀ j c a y) := by
  let Fmat : I.R →L[ℝ] I.R := (B.bundle.F.trans a b ((B.bundle.S.chart a).symm y)).mulVecLin.toContinuousLinearMap
  have hev : (fun t : Mark I.r => pertCoordChart B idx b (B.bundle.S.change a b y) 0 t 0) =ᶠ[𝓝 t₀]
      fun t => Fmat (pertCoordChart B idx a y 0 t 0) := by
    have hopen : ∀ᶠ t : Mark I.r in 𝓝 t₀, ∀ i, t i ∈ disk 2 := by
      rw [eventually_all]; intro i
      exact ((continuous_apply i).continuousAt).eventually (Metric.isOpen_ball.mem_nhds (ht₀ i))
    filter_upwards [hopen] with t ht
    simp only [pertCoordChart, Fmat, LinearMap.coe_toContinuousLinearMap', Matrix.mulVecLin_apply,
      map_sum, map_smul]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [pertTermChart_compat_zero hg hp B idx k ht a b hy]
  have hd_a : DifferentiableAt ℝ (fun t : Mark I.r => pertCoordChart B idx a y 0 t 0) t₀ :=
    ((pertCoordChart_contDiffAt hg hp B hS idx a hy.1 0 ht₀).comp t₀
      (contDiffAt_const.prod (contDiffAt_const.prod (contDiffAt_id.prod contDiffAt_const)))).differentiableAt
      (by simp)
  have hfd : fderiv ℝ (fun t : Mark I.r => pertCoordChart B idx b (B.bundle.S.change a b y) 0 t 0) t₀ =
      Fmat.comp (fderiv ℝ (fun t : Mark I.r => pertCoordChart B idx a y 0 t 0) t₀) := by
    rw [hev.fderiv_eq]
    exact (Fmat.hasFDerivAt.comp t₀ hd_a.hasFDerivAt).fderiv
  simpa [β_pt, Fmat] using congrArg (fun L => L (Pi.single j (planeDir c))) hfd


end ImplicitAtlas.Impl.Full.GW.AtlasRegularity.GeometricFamily.Fredholm.NearbyIndex.Formula.Compare
end
