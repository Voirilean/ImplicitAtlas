import Mathlib
import ImplicitAtlas.Impl.Full.GW.AtlasRegularity.GeometricFamily.Fredholm.NearbyIndex.Weighted.Model.Operator.Chart.ModelP

/-!
# Smooth extension of the perturbation term across node preimages

Proves that the chart-frame perturbation map `phiPert` is `C^∞` on the entire open domain
`modelO hg hp a` — including across node preimages where `g.D.S.lam.zero_near_nodes` makes
`phiPert` vanish identically on an open neighbourhood — and extracts its smooth zero-order
linearisation matrix `pertB`.
-/

noncomputable section
open scoped Manifold ContDiff Topology
open ImplicitAtlas.Full ImplicitAtlas.Full.GW ImplicitAtlas.Full.GW.AtlasFamily
open ImplicitAtlas.Full.GW.AtlasFamily.FredholmParts.Index.Weighted.Model
open ImplicitAtlas.Full.AN ImplicitAtlas.Full.DM ImplicitAtlas.Full.EL
open ImplicitAtlas.Impl.Full.GW.AtlasRegularity.GeometricFamily.Fredholm.NearbyIndex.Weighted.Model.Atlas
open ImplicitAtlas.Impl.Full.GW.AtlasRegularity.GeometricFamily.Fredholm.NearbyIndex.Weighted.Model.Atlas.Basic
open Set Metric Topology Filter Bundle

namespace ImplicitAtlas.Impl.Full.GW.AtlasRegularity.GeometricFamily.Fredholm.NearbyIndex.Weighted.Model.Operator.Chart

set_option maxHeartbeats 4000000
set_option maxRecDepth 4000

variable {I : Context} {g : G I}

/-- Chart-frame perturbation term at `(y, σ) ∈ modelO hg hp a`, transported back to `modelU y`. -/
def phiPert (hg : g.Good) {p : g.D.P} (hp : p ∈ g.D.Ω)
    (e_param : g.D.S.E) (pts : Fin I.r → g.D.C p) (hx : ∀ i, (pts i).val ∈ g.D.reg)
    (a : ModelChart g p) (t : PlaneCoord × I.R) : I.R :=
  modelSrcTriv hg hp a ((modelChart hg hp a).symm t.1)
    (g.tube.pt (modelExp hg hp a t) (modelU hg hp a t.1)
      (g.D.S.lam.pullback e_param (g.D.base p) (fun i => (pts i).val)
        (fun i => ⟨hx i, (pts i).property⟩)
        ((modelChart hg hp a).symm t.1)
        (modelExp hg hp a t)
        (modelTgtVec hg hp a ((modelChart hg hp a).symm t.1))))

/-- Near any node preimage `y₀`, `phiPert` vanishes identically on an open neighbourhood in
`PlaneCoord × I.R` by `g.D.S.lam.zero_near_nodes`. -/
lemma phiPert_eventuallyEq_zero_of_not_reg (hg : g.Good) {p : g.D.P} (hp : p ∈ g.D.Ω)
    (e_param : g.D.S.E) (pts : Fin I.r → g.D.C p) (hx : ∀ i, (pts i).val ∈ g.D.reg)
    (a : ModelChart g p) {y₀ : PlaneCoord} (hy₀ : y₀ ∈ (modelChart hg hp a).target)
    (hnot : ((g.D.norm p).ν ((modelChart hg hp a).symm y₀)).val ∉ g.D.reg) (σ₀ : I.R) :
    phiPert hg hp e_param pts hx a =ᶠ[𝓝 (y₀, σ₀)] fun _ => (0 : I.R) := by
  obtain ⟨U_node, hU_open, hcompl_sub, hzero⟩ := g.D.S.lam.zero_near_nodes
  have hν_cont : ContinuousOn (fun y => ((g.D.norm p).ν ((modelChart hg hp a).symm y)).val)
      (modelChart hg hp a).target :=
    (continuous_subtype_val.comp (g.D.norm p).continuous).comp_continuousOn
      (modelChart_contMDiffOn_symm hg hp a).continuousOn
  let V : Set PlaneCoord :=
    (modelChart hg hp a).target ∩
      (fun y => ((g.D.norm p).ν ((modelChart hg hp a).symm y)).val) ⁻¹' U_node
  have hV_open : IsOpen V :=
    hν_cont.isOpen_inter_preimage (modelChart_isOpen_target hg hp a) hU_open
  filter_upwards [(hV_open.prod isOpen_univ).mem_nhds ⟨⟨hy₀, hcompl_sub hnot⟩, mem_univ _⟩] with t ht
  have hpull_zero :
      g.D.S.lam.pullback e_param (g.D.base p) (fun i => (pts i).val)
        (fun i => ⟨hx i, (pts i).property⟩)
        ((modelChart hg hp a).symm t.1) (modelExp hg hp a t)
        (modelTgtVec hg hp a ((modelChart hg hp a).symm t.1)) = 0 := by
    unfold NodalPerturbation.pullback
    dsimp only
    split_ifs with hc
    · have hz := hzero e_param
        ⟨(fun i => (pts i).val, ((g.D.norm p).ν ((modelChart hg hp a).symm t.1)).val),
          ⟨hc, fun i => ⟨hx i, (pts i).property.trans
            (show g.D.S.P.F.proj ((g.D.norm p).ν ((modelChart hg hp a).symm t.1)).val =
              g.D.base p from ((g.D.norm p).ν _).property).symm⟩⟩⟩
        ht.1.2 (modelExp hg hp a t)
      rw [hz]; rfl
    · rfl
  simp only [phiPert, hpull_zero, map_zero]

/-- At any regular point `(y₀, σ₀) ∈ modelO hg hp a`, `phiPert` is `C^∞`. -/
lemma contDiffAt_phiPert_of_reg (hg : g.Good) {p : g.D.P} (hp : p ∈ g.D.Ω)
    (e_param : g.D.S.E) (pts : Fin I.r → g.D.C p) (hx : ∀ i, (pts i).val ∈ g.D.reg)
    (a : ModelChart g p) {t₀ : PlaneCoord × I.R} (ht₀ : t₀ ∈ modelO hg hp a)
    (hreg : ((g.D.norm p).ν ((modelChart hg hp a).symm t₀.1)).val ∈ g.D.reg) :
    ContDiffAt ℝ ∞ (phiPert hg hp e_param pts hx a) t₀ := by
  letI := g.D.S.P.geom.total
  letI := I.J.ac.manifold
  let IB := 𝓘(ℝ, BaseModel I.g (I.n + g.D.S.stab.ℓ))
  let IC := 𝓘(ℝ, TotalModel I.g (I.n + g.D.S.stab.ℓ))
  obtain ⟨G_lam, hG_sm, hG_eq⟩ := g.D.S.lam.smooth e_param
  have hν_cont : ContinuousOn (fun y => ((g.D.norm p).ν ((modelChart hg hp a).symm y)).val)
      (modelChart hg hp a).target :=
    (continuous_subtype_val.comp (g.D.norm p).continuous).comp_continuousOn
      (modelChart_contMDiffOn_symm hg hp a).continuousOn
  let V : Set PlaneCoord :=
    (modelChart hg hp a).target ∩
      (fun y => ((g.D.norm p).ν ((modelChart hg hp a).symm y)).val) ⁻¹' g.D.reg
  have hV_open : IsOpen V :=
    hν_cont.isOpen_inter_preimage (modelChart_isOpen_target hg hp a) g.D.S.P.geom.open_smooth
  let W : Set (PlaneCoord × I.R) := modelO hg hp a ∩ (V ×ˢ univ)
  have hW_open : IsOpen W := (isOpen_modelO hg hp a).inter (hV_open.prod isOpen_univ)
  have ht₀W : t₀ ∈ W := ⟨ht₀, ⟨ht₀.1.1, hreg⟩, mem_univ _⟩
  let S_lam : Set ((Fin I.r → g.D.S.P.T) × TangentBundle IC g.D.S.P.T × I.X) :=
    {q | g.D.S.P.F.InFibreProduct IB IC q.1 q.2.1.proj ∧
      q.2.1.snd ∈ g.D.S.P.F.vertical IB IC q.2.1.proj}
  let φ : PlaneCoord × I.R → (Fin I.r → g.D.S.P.T) × TangentBundle IC g.D.S.P.T × I.X :=
    fun t => (fun i => (pts i).val,
      tangentMap 𝓘(ℝ, ℂ) IC (fun z => ((g.D.norm p).ν z).val)
        ⟨(modelChart hg hp a).symm t.1, modelTgtVec hg hp a ((modelChart hg hp a).symm t.1)⟩,
      modelExp hg hp a t)
  have hmaps : MapsTo φ W S_lam := fun t ht =>
    ⟨⟨ht.2.1.2, fun i => ⟨hx i, (pts i).property.trans
        (show g.D.S.P.F.proj ((g.D.norm p).ν ((modelChart hg hp a).symm t.1)).val = g.D.base p
          from ((g.D.norm p).ν _).property).symm⟩⟩,
      (g.D.norm p).vertical _ _⟩
  have hφ2 : ContMDiffOn 𝓘(ℝ, PlaneCoord × I.R) IC.tangent ∞
      (fun t => tangentMap 𝓘(ℝ, ℂ) IC (fun z => ((g.D.norm p).ν z).val)
        ⟨(modelChart hg hp a).symm t.1, modelTgtVec hg hp a ((modelChart hg hp a).symm t.1)⟩) W :=
    ((g.D.norm p).smooth.contMDiff_tangentMap (m := ∞) (by simp)).comp_contMDiffOn
      ((contMDiffOn_modelTgtVec hg hp a).comp contDiffOn_fst.contMDiffOn (fun _ ht => ht.1.1.1))
  have hφ_sm : ContMDiffOn 𝓘(ℝ, PlaneCoord × I.R)
      ((ModelWithCorners.pi (fun _ : Fin I.r => IC)).prod (IC.tangent.prod 𝓘(ℝ, I.V))) ∞ φ W :=
    contMDiffOn_const.prod_mk (hφ2.prod_mk ((contMDiffOn_modelExp hg hp a).mono inter_subset_left))
  have hG_comp : ContMDiffOn 𝓘(ℝ, PlaneCoord × I.R) 𝓘(ℝ, I.V).tangent ∞ (fun t => G_lam (φ t)) W :=
    hG_sm.comp hφ_sm hmaps
  have hG_proj : ∀ t ∈ W, (G_lam (φ t)).1 = modelExp hg hp a t := fun t ht => by
    have hm := hmaps ht
    exact congrArg Bundle.TotalSpace.proj
      (hG_eq (φ t).1 (φ t).2.1.1 hm.1 (φ t).2.2 ⟨(φ t).2.1.2, hm.2⟩)
  have hU_W : ContMDiffOn 𝓘(ℝ, PlaneCoord × I.R) 𝓘(ℝ, I.V) ∞
      (fun t => modelU hg hp a t.1) W :=
    (contMDiffOn_modelU hg hp a).comp contDiffOn_fst.contMDiffOn (fun _ ht => ht.1.1.1)
  have hpt_W : ContMDiffOn 𝓘(ℝ, PlaneCoord × I.R) 𝓘(ℝ, I.V).tangent ∞
      (fun t => (⟨modelU hg hp a t.1,
        g.tube.pt (G_lam (φ t)).1 (modelU hg hp a t.1) (G_lam (φ t)).2⟩ : I.TX)) W :=
    hg.2.2.2.1.2.2.2.2.1.comp (hG_comp.prod_mk hU_W) (fun t ht => by
      change ((G_lam (φ t)).1, modelU hg hp a t.1) ∈ g.tube.target
      rw [hG_proj t ht]; exact (target_modelExp hg hp a ht.1).2)
  have hcd : ContDiffOn ℝ ∞
      (fun t => modelSrcTriv hg hp a ((modelChart hg hp a).symm t.1)
        (g.tube.pt (G_lam (φ t)).1 (modelU hg hp a t.1) (G_lam (φ t)).2)) W :=
    contDiffOn_srcTriv_snd_gen hg hp a hW_open contDiffOn_fst
      (fun _ ht => ht.1.1.1) hpt_W (fun _ _ => rfl)
  refine (hcd.contDiffAt (hW_open.mem_nhds ht₀W)).congr_of_eventuallyEq ?_
  filter_upwards [hW_open.mem_nhds ht₀W] with t ht
  have hm := hmaps ht
  have hval := hG_eq (φ t).1 (φ t).2.1.1 hm.1 (φ t).2.2 ⟨(φ t).2.1.2, hm.2⟩
  have hsnd : (G_lam (φ t)).2 =
      g.D.S.lam.pullback e_param (g.D.base p) (fun i => (pts i).val)
        (fun i => ⟨hx i, (pts i).property⟩) ((modelChart hg hp a).symm t.1)
        (modelExp hg hp a t) (modelTgtVec hg hp a ((modelChart hg hp a).symm t.1)) := by
    have hpull :
        g.D.S.lam.pullback e_param (g.D.base p) (fun i => (pts i).val)
          (fun i => ⟨hx i, (pts i).property⟩) ((modelChart hg hp a).symm t.1)
          (modelExp hg hp a t) (modelTgtVec hg hp a ((modelChart hg hp a).symm t.1)) =
        g.D.S.lam.value e_param ⟨((φ t).1, (φ t).2.1.1), hm.1⟩ (φ t).2.2 ⟨(φ t).2.1.2, hm.2⟩ := by
      unfold NodalPerturbation.pullback
      dsimp only
      have hreg_t : ((g.D.norm p).ν ((modelChart hg hp a).symm t.1)).val ∈ g.D.reg := ht.2.1.2
      rw [dif_pos hreg_t]
      rfl
    rw [hpull]
    exact eq_of_heq (Bundle.TotalSpace.ext_iff.mp hval).2
  dsimp only [phiPert]
  rw [hG_proj t ht, hsnd]

/-- `phiPert` is `C^∞` on the entire open domain `modelO hg hp a`, including node preimages. -/
lemma contDiffOn_phiPert (hg : g.Good) {p : g.D.P} (hp : p ∈ g.D.Ω)
    (e_param : g.D.S.E) (pts : Fin I.r → g.D.C p) (hx : ∀ i, (pts i).val ∈ g.D.reg)
    (a : ModelChart g p) :
    ContDiffOn ℝ ∞ (phiPert hg hp e_param pts hx a) (modelO hg hp a) := by
  intro t₀ ht₀
  by_cases hreg : ((g.D.norm p).ν ((modelChart hg hp a).symm t₀.1)).val ∈ g.D.reg
  · exact (contDiffAt_phiPert_of_reg hg hp e_param pts hx a ht₀ hreg).contDiffWithinAt
  · exact (contDiffAt_const.congr_of_eventuallyEq
      (phiPert_eventuallyEq_zero_of_not_reg hg hp e_param pts hx a ht₀.1.1 hreg t₀.2)).contDiffWithinAt

/-- Zero-order matrix of the linearised perturbation at `y ∈ (modelChart hg hp a).target`. -/
def pertB (hg : g.Good) {p : g.D.P} (hp : p ∈ g.D.Ω)
    (e_param : g.D.S.E) (pts : Fin I.r → g.D.C p) (hx : ∀ i, (pts i).val ∈ g.D.reg)
    (a : ModelChart g p) (y : PlaneCoord) :
    Matrix (G.UnitFrame (I := I)) (G.UnitFrame (I := I)) ℝ :=
  LinearMap.toMatrix'
    (fderiv ℝ (fun σ : I.R => phiPert hg hp e_param pts hx a (y, σ)) 0).toLinearMap

lemma pertB_mulVec (hg : g.Good) {p : g.D.P} (hp : p ∈ g.D.Ω)
    (e_param : g.D.S.E) (pts : Fin I.r → g.D.C p) (hx : ∀ i, (pts i).val ∈ g.D.reg)
    (a : ModelChart g p) (y : PlaneCoord) (σ : I.R) :
    (pertB hg hp e_param pts hx a y).mulVec σ =
      fderiv ℝ (fun σ' : I.R => phiPert hg hp e_param pts hx a (y, σ')) 0 σ := by
  unfold pertB
  rw [← Matrix.toLin'_apply, Matrix.toLin'_toMatrix']
  rfl

lemma contDiffOn_pertB (hg : g.Good) {p : g.D.P} (hp : p ∈ g.D.Ω)
    (e_param : g.D.S.E) (pts : Fin I.r → g.D.C p) (hx : ∀ i, (pts i).val ∈ g.D.reg)
    (a : ModelChart g p) (r c : G.UnitFrame (I := I)) :
    ContDiffOn ℝ ∞ (fun y => pertB hg hp e_param pts hx a y r c) (modelChart hg hp a).target := by
  intro y₀ hy₀
  let e_c : I.R := Pi.single c (1 : ℝ)
  have hphi_on := contDiffOn_phiPert hg hp e_param pts hx a
  have hO_open := isOpen_modelO hg hp a
  have hfd_at : ContDiffAt ℝ ∞
      (fun y : PlaneCoord =>
        fderiv ℝ (phiPert hg hp e_param pts hx a) (y, (0 : I.R)) (0, e_c) r) y₀ := by
    have hfd := (hphi_on.contDiffAt (hO_open.mem_nhds (mem_modelO_zero hg hp a hy₀))).fderiv_right
      (m := ∞) (by simp)
    exact (contDiff_apply ℝ ℝ r).contDiffAt.comp y₀
      ((hfd.comp y₀ (contDiffAt_id.prod contDiffAt_const)).clm_apply contDiffAt_const)
  refine (hfd_at.congr_of_eventuallyEq ?_).contDiffWithinAt
  filter_upwards [(modelChart_isOpen_target hg hp a).mem_nhds hy₀] with y hy
  have hdiff : DifferentiableAt ℝ (phiPert hg hp e_param pts hx a) (y, (0 : I.R)) :=
    (hphi_on.contDiffAt (hO_open.mem_nhds (mem_modelO_zero hg hp a hy))).differentiableAt (by simp)
  have hι : HasFDerivAt (fun σ : I.R => ((y, σ) : PlaneCoord × I.R))
      ((0 : I.R →L[ℝ] PlaneCoord).prod (ContinuousLinearMap.id ℝ I.R)) 0 :=
    (hasFDerivAt_const y (0 : I.R)).prod (hasFDerivAt_id (0 : I.R))
  have hcomp := (hdiff.hasFDerivAt.comp (0 : I.R) hι).fderiv
  have h1 : (pertB hg hp e_param pts hx a y).mulVec e_c =
      fderiv ℝ (phiPert hg hp e_param pts hx a) (y, (0 : I.R)) (0, e_c) := by
    rw [pertB_mulVec]
    change fderiv ℝ (phiPert hg hp e_param pts hx a ∘ Prod.mk y) 0 e_c = _
    rw [hcomp]
    simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.prod_apply,
      ContinuousLinearMap.zero_apply, ContinuousLinearMap.id_apply]
  have h2 : (pertB hg hp e_param pts hx a y).mulVec e_c r = pertB hg hp e_param pts hx a y r c :=
    mulVec_single_apply _ r c
  rw [← h2, h1]

lemma hasDerivAt_phiPert (hg : g.Good) {p : g.D.P} (hp : p ∈ g.D.Ω)
    (e_param : g.D.S.E) (pts : Fin I.r → g.D.C p) (hx : ∀ i, (pts i).val ∈ g.D.reg)
    (a : ModelChart g p) {y : PlaneCoord} (hy : y ∈ (modelChart hg hp a).target) (σ : I.R) :
    HasDerivAt (fun s : ℝ => phiPert hg hp e_param pts hx a (y, s • σ))
      ((pertB hg hp e_param pts hx a y).mulVec σ) 0 := by
  have hdiff_pair : DifferentiableAt ℝ (phiPert hg hp e_param pts hx a) (y, (0 : I.R)) :=
    ((contDiffOn_phiPert hg hp e_param pts hx a).contDiffAt
      ((isOpen_modelO hg hp a).mem_nhds (mem_modelO_zero hg hp a hy))).differentiableAt (by simp)
  have hdiff_σ : DifferentiableAt ℝ (fun σ' : I.R => phiPert hg hp e_param pts hx a (y, σ')) 0 :=
    hdiff_pair.comp (0 : I.R) ((differentiableAt_const y).prod differentiableAt_id)
  have hray : HasDerivAt (fun s : ℝ => s • σ) σ 0 := by
    simpa using (hasDerivAt_id (0 : ℝ)).smul_const σ
  have hfd : HasFDerivAt (fun σ' : I.R => phiPert hg hp e_param pts hx a (y, σ'))
      (fderiv ℝ (fun σ' : I.R => phiPert hg hp e_param pts hx a (y, σ')) 0) ((0 : ℝ) • σ) := by
    rw [zero_smul]
    exact hdiff_σ.hasFDerivAt
  rw [pertB_mulVec]
  exact hfd.comp_hasDerivAt (0 : ℝ) hray

end ImplicitAtlas.Impl.Full.GW.AtlasRegularity.GeometricFamily.Fredholm.NearbyIndex.Weighted.Model.Operator.Chart
