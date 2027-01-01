import ImplicitAtlas.Impl.Full.GW.AtlasRegularity.GeometricFamily.Fredholm.NearbyIndex.Formula.Compare.PerturbSmoothZ

/-!
# Cocycle compatibility of the perturbation zero-order matrix `Z_pert`

Proves `(T, F)`-cocycle compatibility of `pertTermChart` for small `v` and differentiates at `v = 0`
to obtain `(T, F)`-cocycle compatibility of `Z_pert` on every chart overlap `B.bundle.S.overlap a b`.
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

set_option maxHeartbeats 1200000

/-- Parallel-transporting a `(j, J)`-antilinear map `L : ℂ →ₗ[ℝ] I.V` from `x` to `baseMap B a y`
preserves antilinearity and therefore satisfies the `F`-cocycle identity. -/
lemma pt_antilinear_cocycle_F {I : Context} {g : G I} (hg : g.Good) {p : g.D.P}
    (B : BundleData I g p) (a b : B.A) {y : PlaneCoord} (hy : y ∈ B.bundle.S.overlap a b)
    (x : I.X) (htgt : (x, baseMap B a y) ∈ g.tube.target)
    (L : ℂ →ₗ[ℝ] TangentSpace 𝓘(ℝ, I.V) x)
    (hanti : ∀ u : ℂ, L (Complex.I * u) = -(I.J.ac.endo x (L u))) :
    (B.e b ((B.bundle.S.chart a).symm y)).symm (g.tube.pt x (baseMap B a y) (L (chartDir B b (B.bundle.S.change a b y)))) =
      (B.bundle.F.trans a b ((B.bundle.S.chart a).symm y)).mulVec
        ((B.e a ((B.bundle.S.chart a).symm y)).symm (g.tube.pt x (baseMap B a y) (L (chartDir B a y)))) := by
  let om : ℂ →ₗ[ℝ] I.V :=
    { toFun := fun u => g.tube.pt x (baseMap B a y) (L u)
      map_add' := fun u₁ u₂ => by dsimp only; rw [map_add, map_add]
      map_smul' := fun r u => by dsimp only; rw [map_smul, map_smul]; rfl }
  have hom_anti : ∀ u : ℂ, om (Complex.I * u) = -(I.J.ac.endo (baseMap B a y) (om u)) := fun u => by
    change g.tube.pt x (baseMap B a y) (L (Complex.I * u)) =
      -(I.J.ac.endo (baseMap B a y) (g.tube.pt x (baseMap B a y) (L u)))
    rw [hanti u, map_neg, ((hg.2.2.2.1.2.2.2.2.2.2.2 _ _ htgt).2.2.2 (L u)).2]
  exact antilinear_cocycle_F B a b hy om hom_anti

/-- Pointwise `(T, F)`-cocycle compatibility of `pertTermChart` for `v` in the tube domain. -/
lemma pertTermChart_compat_v {I : Context} {g : G I} (hg : g.Good) {p : g.D.P} (hp : p ∈ g.D.Ω)
    (B : BundleData I g p) (idx : Fin I.r → Fin g.c.m) (k : Fin (Module.finrank ℝ g.D.S.E))
    {t₀ : Mark I.r} (ht₀ : ∀ j, t₀ j ∈ disk 2) (a b : B.A) {y : PlaneCoord}
    (hy : y ∈ B.bundle.S.overlap a b) {v : I.R} (hv_src : frameTX B a (y, v) ∈ g.tube.source) :
    pertTermChart B idx b k (B.bundle.S.change a b y) t₀
        ((B.bundle.T.trans a b ((B.bundle.S.chart a).symm y)).mulVec v) =
      (B.bundle.F.trans a b ((B.bundle.S.chart a).symm y)).mulVec
        (pertTermChart B idx a k y t₀ v) := by
  set z := (B.bundle.S.chart a).symm y
  set y' := B.bundle.S.change a b y
  set Tv := (B.bundle.T.trans a b z).mulVec v
  have hy_a : y ∈ (B.bundle.S.chart a).target := hy.1
  have hz_b : z ∈ (B.bundle.S.chart b).source := hy.2
  have hy'_b : y' ∈ (B.bundle.S.chart b).target := (B.bundle.S.chart b).map_source hz_b
  have hsymm : (B.bundle.S.chart b).symm y' = z := (B.bundle.S.chart b).left_inv hz_b
  have hbase_eq : baseMap B b y' = baseMap B a y := by simp [baseMap, hsymm, z]
  have hcm_eq : chartMap B b y' = chartMap B a y := by simp [chartMap, hsymm, z]
  have hexp_eq : expChart B b (y', Tv) = expChart B a (y, v) := by
    unfold expChart
    have hvec : (B.e b ((B.bundle.S.chart b).symm y') Tv : I.V) =
        (B.e a ((B.bundle.S.chart a).symm y) v : I.V) := e_trans_chart B a b hy v
    have hexp_congr : ∀ (x₁ x₂ : I.X) (w₁ : TangentSpace 𝓘(ℝ, I.V) x₁)
        (w₂ : TangentSpace 𝓘(ℝ, I.V) x₂), x₁ = x₂ → (w₁ : I.V) = (w₂ : I.V) →
        g.tube.exp x₁ w₁ = g.tube.exp x₂ w₂ := by
      rintro x₁ _ w₁ w₂ rfl hw; exact congrArg (g.tube.exp x₁) hw
    exact hexp_congr _ _ _ _ hbase_eq hvec
  have htgt : (expChart B a (y, v), baseMap B a y) ∈ g.tube.target :=
    (hg.2.2.2.1.2.2.2.2.2.2.2 _ _ (hg.2.2.2.1.2.2.2.2.2.2.1 _ hv_src).1).1
  by_cases hreg_r : ((g.D.norm p).ν (chartMap B a y)).val ∈ g.D.reg
  · have hreg_r' : ((g.D.norm p).ν (chartMap B b y')).val ∈ g.D.reg := by rwa [hcm_eq]
    rw [pertTermChart_eq_value hg hp B idx a k hy_a hreg_r ht₀ v,
      pertTermChart_eq_value hg hp B idx b k hy'_b hreg_r' ht₀ Tv]
    let dνL : ℂ →ₗ[ℝ] g.D.S.P.F.vertical 𝓘(ℝ, BaseM I g) 𝓘(ℝ, TotalM I g)
        ((g.D.norm p).ν (chartMap B a y)).val :=
      { toFun := fun u => (g.D.norm p).dν (chartMap B a y) u
        map_add' := fun u₁ u₂ => Subtype.ext (map_add _ u₁ u₂)
        map_smul' := fun r u => Subtype.ext (map_smul _ r u) }
    let L : ℂ →ₗ[ℝ] TangentSpace 𝓘(ℝ, I.V) (expChart B a (y, v)) :=
      (g.D.S.lam.value (perturbBasis g k)
        ⟨(fun j => g.c.fromDisk (idx j) (p, t₀ j), ((g.D.norm p).ν (chartMap B a y)).val),
          pertInFibreProduct hg hp B idx a hreg_r ht₀⟩
        (expChart B a (y, v))).comp dνL
    have hanti : ∀ u : ℂ, L (Complex.I * u) = -(I.J.ac.endo (expChart B a (y, v)) (L u)) := by
      intro u
      have hcomp := g.D.S.P.geom.compatible (g.D.base p) (chartMap B a y) hreg_r u
      have ha_lam := g.D.S.lam.antilinear (perturbBasis g k)
        ⟨(fun j => g.c.fromDisk (idx j) (p, t₀ j), ((g.D.norm p).ν (chartMap B a y)).val),
          pertInFibreProduct hg hp B idx a hreg_r ht₀⟩
        (expChart B a (y, v)) (dνL u)
      have hj_eq : (g.D.norm p).surface.j (chartMap B a y) u = Complex.I * u := by
        simp [NormalizingSurface.j]
      have hju : dνL (Complex.I * u) =
          g.D.S.P.geom.j ((g.D.norm p).ν (chartMap B a y)).val hreg_r (dνL u) := by
        change (g.D.norm p).dν (chartMap B a y) (Complex.I * u) = _
        rw [← hj_eq]; exact hcomp.symm
      let Lval := g.D.S.lam.value (perturbBasis g k)
        ⟨(fun j => g.c.fromDisk (idx j) (p, t₀ j), ((g.D.norm p).ν (chartMap B a y)).val),
          pertInFibreProduct hg hp B idx a hreg_r ht₀⟩ (expChart B a (y, v))
      change Lval (dνL (Complex.I * u)) = -(I.J.ac.endo (expChart B a (y, v)) (Lval (dνL u)))
      rw [hju]; exact ha_lam
    have hcoc := pt_antilinear_cocycle_F hg B a b hy (expChart B a (y, v)) htgt L hanti
    have hval_r : ∀ (r₁ r₂ : g.D.Riem p)
        (h1 : g.D.S.P.F.InFibreProduct 𝓘(ℝ, BaseM I g) 𝓘(ℝ, TotalM I g)
          (fun j => g.c.fromDisk (idx j) (p, t₀ j)) ((g.D.norm p).ν r₁).val)
        (h2 : g.D.S.P.F.InFibreProduct 𝓘(ℝ, BaseM I g) 𝓘(ℝ, TotalM I g)
          (fun j => g.c.fromDisk (idx j) (p, t₀ j)) ((g.D.norm p).ν r₂).val)
        (x₁ x₂ b₁ b₂ : I.X) (u : ℂ), r₁ = r₂ → x₁ = x₂ → b₁ = b₂ →
        (g.tube.pt x₁ b₁
          (g.D.S.lam.value (perturbBasis g k)
            ⟨(fun j => g.c.fromDisk (idx j) (p, t₀ j), ((g.D.norm p).ν r₁).val), h1⟩ x₁ ((g.D.norm p).dν r₁ u)) : I.V) =
        (g.tube.pt x₂ b₂
          (g.D.S.lam.value (perturbBasis g k)
            ⟨(fun j => g.c.fromDisk (idx j) (p, t₀ j), ((g.D.norm p).ν r₂).val), h2⟩ x₂ ((g.D.norm p).dν r₂ u)) : I.V) := by
      rintro r _ h1 h2 x _ b_ _ u rfl rfl rfl; rfl
    have hL : (B.e b ((B.bundle.S.chart b).symm y')).symm
        (g.tube.pt (expChart B b (y', Tv)) (baseMap B b y')
          (g.D.S.lam.value (perturbBasis g k)
            ⟨(fun j => g.c.fromDisk (idx j) (p, t₀ j), ((g.D.norm p).ν (chartMap B b y')).val),
              pertInFibreProduct hg hp B idx b hreg_r' ht₀⟩
            (expChart B b (y', Tv)) ((g.D.norm p).dν (chartMap B b y') (chartDir B b y')))) =
        (B.e b z).symm (g.tube.pt (expChart B a (y, v)) (baseMap B a y) (L (chartDir B b y'))) := by
      have harg := hval_r (chartMap B b y') (chartMap B a y)
        (pertInFibreProduct hg hp B idx b hreg_r' ht₀)
        (pertInFibreProduct hg hp B idx a hreg_r ht₀)
        (expChart B b (y', Tv)) (expChart B a (y, v))
        (baseMap B b y') (baseMap B a y) (chartDir B b y') hcm_eq hexp_eq hbase_eq
      have he_eq : ∀ (z₁ z₂ : (fibCurve g p).N)
          (w₁ : TangentSpace 𝓘(ℝ, I.V) (fibMap g p ((fibCurve g p).ν z₁)))
          (w₂ : TangentSpace 𝓘(ℝ, I.V) (fibMap g p ((fibCurve g p).ν z₂))),
          z₁ = z₂ → (w₁ : I.V) = (w₂ : I.V) → (B.e b z₁).symm w₁ = (B.e b z₂).symm w₂ := by
        rintro z₁ _ w₁ w₂ rfl hw; exact congrArg (B.e b z₁).symm hw
      exact he_eq _ _ _ _ hsymm harg
    rw [hL]; exact hcoc
  · have hreg : (point g p z).val ∉ g.D.reg := by
      rwa [congrArg Subtype.val (point_eq_norm_ν g p z)]
    have hreg' : (point g p ((B.bundle.S.chart b).symm y')).val ∉ g.D.reg := by rwa [hsymm]
    have hza_eq : (B.bundle.S.chart a).symm y = z := rfl
    simp only [pertTermChart, hza_eq, hreg, hreg', ↓reduceIte, Matrix.mulVec_zero]

/-- `Z_pert` satisfies `(T, F)`-cocycle compatibility on `B.bundle.S.overlap a b`. -/
lemma Z_pert_compat {I : Context} {g : G I} (hg : g.Good) {p : g.D.P} (hp : p ∈ g.D.Ω)
    (B : BundleData I g p) (hS : SmoothFrame B) (idx : Fin I.r → Fin g.c.m)
    {t₀ : Mark I.r} (ht₀ : ∀ j, t₀ j ∈ disk 2) (a b : B.A) {y : PlaneCoord}
    (hy : y ∈ B.bundle.S.overlap a b) :
    Z_pert B idx t₀ b (B.bundle.S.change a b y) * B.bundle.T.trans a b ((B.bundle.S.chart a).symm y) =
      B.bundle.F.trans a b ((B.bundle.S.chart a).symm y) * Z_pert B idx t₀ a y := by
  set z := (B.bundle.S.chart a).symm y
  set y' := B.bundle.S.change a b y
  have hy_a : y ∈ (B.bundle.S.chart a).target := hy.1
  have hy'_b : y' ∈ (B.bundle.S.chart b).target := (B.bundle.S.chart b).map_source hy.2
  let Tmat : I.R →L[ℝ] I.R := (B.bundle.T.trans a b z).mulVecLin.toContinuousLinearMap
  let Fmat : I.R →L[ℝ] I.R := (B.bundle.F.trans a b z).mulVecLin.toContinuousLinearMap
  have hsrc_ev : ∀ᶠ v : I.R in 𝓝 (0 : I.R), frameTX B a (y, v) ∈ g.tube.source := by
    letI := I.J.ac.manifold
    have hsrc₀ : frameTX B a (y, 0) ∈ g.tube.source := by
      simpa [frameTX] using (hg.2.2.2.1.2.2.2.2.2.1 (baseMap B a y)).1
    exact ((frameTX_contMDiffAt hg B hS a hy_a 0).comp (0 : I.R)
      (contDiffAt_const.prod contDiffAt_id).contMDiffAt).continuousAt.eventually
        (hg.2.2.2.1.1.mem_nhds hsrc₀)
  have hev_v : ∀ᶠ v : I.R in 𝓝 (0 : I.R),
      pertCoordChart B idx b y' 0 t₀ (Tmat v) = Fmat (pertCoordChart B idx a y 0 t₀ v) := by
    filter_upwards [hsrc_ev] with v hv_src
    simp only [pertCoordChart, Fmat, LinearMap.coe_toContinuousLinearMap', Matrix.mulVecLin_apply,
      map_sum, map_smul]
    refine Finset.sum_congr rfl fun k _ => congrArg _ (pertTermChart_compat_v hg hp B idx k ht₀ a b hy hv_src)
  have hd_a : DifferentiableAt ℝ (fun v : I.R => pertCoordChart B idx a y 0 t₀ v) 0 :=
    ((pertCoordChart_contDiffAt hg hp B hS idx a hy_a 0 ht₀).comp (0 : I.R)
      (g := fun q : PlaneCoord × g.D.S.E × Mark I.r × I.R => pertCoordChart B idx a q.1 q.2.1 q.2.2.1 q.2.2.2)
      (f := fun v : I.R => (y, (0 : g.D.S.E), t₀, v))
      (contDiffAt_const.prod (contDiffAt_const.prod (contDiffAt_const.prod contDiffAt_id)))).differentiableAt
      (by simp)
  have hd_b : DifferentiableAt ℝ (fun v : I.R => pertCoordChart B idx b y' 0 t₀ v) 0 :=
    ((pertCoordChart_contDiffAt hg hp B hS idx b hy'_b 0 ht₀).comp (0 : I.R)
      (g := fun q : PlaneCoord × g.D.S.E × Mark I.r × I.R => pertCoordChart B idx b q.1 q.2.1 q.2.2.1 q.2.2.2)
      (f := fun v : I.R => (y', (0 : g.D.S.E), t₀, v))
      (contDiffAt_const.prod (contDiffAt_const.prod (contDiffAt_const.prod contDiffAt_id)))).differentiableAt
      (by simp)
  have h1 : HasFDerivAt (fun v : I.R => pertCoordChart B idx b y' 0 t₀ (Tmat v))
      ((fderiv ℝ (fun v : I.R => pertCoordChart B idx b y' 0 t₀ v) 0).comp Tmat) 0 := by
    have h0 : Tmat 0 = 0 := map_zero Tmat
    have h := (h0.symm ▸ hd_b.hasFDerivAt).comp (0 : I.R) Tmat.hasFDerivAt
    rw [h0] at h; exact h
  have h2 : HasFDerivAt (fun v : I.R => Fmat (pertCoordChart B idx a y 0 t₀ v))
      (Fmat.comp (fderiv ℝ (fun v : I.R => pertCoordChart B idx a y 0 t₀ v) 0)) 0 :=
    Fmat.hasFDerivAt.comp (0 : I.R) hd_a.hasFDerivAt
  have heq_fd := (h1.congr_of_eventuallyEq (hev_v.mono fun _ h => h.symm)).unique h2
  ext i j
  have hv := congrFun (congrArg (fun L => L (Pi.single j 1)) heq_fd) i
  have hv' : (Z_pert B idx t₀ b y' * B.bundle.T.trans a b z).mulVec (Pi.single j 1) i =
      (B.bundle.F.trans a b z * Z_pert B idx t₀ a y).mulVec (Pi.single j 1) i := by
    rw [← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, Z_pert_mulVec, Z_pert_mulVec]
    exact hv
  simp only [Matrix.mulVec_single, Pi.smul_apply, op_smul_eq_smul, one_smul,
    Matrix.col_apply, Matrix.transpose_apply] at hv'
  exact hv'

end ImplicitAtlas.Impl.Full.GW.AtlasRegularity.GeometricFamily.Fredholm.NearbyIndex.Formula.Compare
